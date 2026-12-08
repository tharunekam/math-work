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
def t570 := AffineClosure.negative t506 l506
def l570 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,-1]
def t571 := AffineClosure.positive t570 l570
def l571 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t572 := AffineClosure.positive t571 l571
def l572 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t573 := AffineClosure.positive t572 l572
def l573 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t574 := AffineClosure.positive t573 l573
def t575 := AffineClosure.negative t573 l573
def t576 := AffineClosure.negative t572 l572
def l576 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t577 := AffineClosure.positive t576 l576
def l577 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t578 := AffineClosure.positive t577 l577
def l578 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t579 := AffineClosure.positive t578 l578
def t580 := AffineClosure.negative t578 l578
def l580 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t581 := AffineClosure.positive t580 l580
def l581 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t582 := AffineClosure.positive t581 l581
def l582 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t583 := AffineClosure.positive t582 l582
def l583 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t584 := AffineClosure.positive t583 l583
def l584 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t585 := AffineClosure.positive t584 l584
def t586 := AffineClosure.negative t584 l584
def t587 := AffineClosure.negative t583 l583
def t588 := AffineClosure.negative t582 l582
def t589 := AffineClosure.negative t581 l581
def l589 : Linear 13 := ![-1,1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t590 := AffineClosure.positive t589 l589
def l590 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t591 := AffineClosure.positive t590 l590
def t592 := AffineClosure.negative t590 l590
def l592 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,-1]
def t593 := AffineClosure.positive t592 l592
def l593 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t594 := AffineClosure.positive t593 l593
def l594 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t595 := AffineClosure.positive t594 l594
def t596 := AffineClosure.negative t594 l594
def t597 := AffineClosure.negative t593 l593
def t598 := AffineClosure.negative t592 l592
def t599 := AffineClosure.negative t589 l589
def t600 := AffineClosure.negative t580 l580
def t601 := AffineClosure.negative t577 l577
def t602 := AffineClosure.negative t576 l576
def l602 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,1,-1,-1,-1,1]
def t603 := AffineClosure.positive t602 l602
def l603 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t604 := AffineClosure.positive t603 l603
def l604 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,-1,1]
def t605 := AffineClosure.positive t604 l604
def t606 := AffineClosure.negative t604 l604
def l606 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,-1,1,-1,-1,1]
def t607 := AffineClosure.positive t606 l606
def t608 := AffineClosure.negative t606 l606
def l608 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t609 := AffineClosure.positive t608 l608
def t610 := AffineClosure.negative t608 l608
def t611 := AffineClosure.negative t603 l603
def l611 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t612 := AffineClosure.positive t611 l611
def l612 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t613 := AffineClosure.positive t612 l612
def t614 := AffineClosure.negative t612 l612
def t615 := AffineClosure.negative t611 l611
def l615 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t616 := AffineClosure.positive t615 l615
def t617 := AffineClosure.negative t615 l615
def t618 := AffineClosure.negative t602 l602
def l618 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t619 := AffineClosure.positive t618 l618
def t620 := AffineClosure.negative t618 l618
def l620 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,-1,1,-1,-1,1]
def t621 := AffineClosure.positive t620 l620
def t622 := AffineClosure.negative t620 l620
def t623 := AffineClosure.negative t571 l571
def l623 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t624 := AffineClosure.positive t623 l623
def t625 := AffineClosure.negative t623 l623
def l625 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t626 := AffineClosure.positive t625 l625
def t627 := AffineClosure.negative t625 l625
def t628 := AffineClosure.negative t570 l570
def l628 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t629 := AffineClosure.positive t628 l628
def l629 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t630 := AffineClosure.positive t629 l629
def l630 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t631 := AffineClosure.positive t630 l630
def l631 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t632 := AffineClosure.positive t631 l631
def l632 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,-1,1,-1,-1,1]
def t633 := AffineClosure.positive t632 l632
def t634 := AffineClosure.negative t632 l632
def t635 := AffineClosure.negative t631 l631
def t636 := AffineClosure.negative t630 l630
def l636 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t637 := AffineClosure.positive t636 l636
def l637 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t638 := AffineClosure.positive t637 l637
def l638 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,-1,1,-1,-1,1]
def t639 := AffineClosure.positive t638 l638
def l639 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t640 := AffineClosure.positive t639 l639
def t641 := AffineClosure.negative t639 l639
def t642 := AffineClosure.negative t638 l638
def t643 := AffineClosure.negative t637 l637
def t644 := AffineClosure.negative t636 l636
def t645 := AffineClosure.negative t629 l629
def l645 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,-1,-1,1,-1]
def t646 := AffineClosure.positive t645 l645
def l646 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t647 := AffineClosure.positive t646 l646
def l647 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t648 := AffineClosure.positive t647 l647
def l648 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t649 := AffineClosure.positive t648 l648
def t650 := AffineClosure.negative t648 l648
def t651 := AffineClosure.negative t647 l647
def t652 := AffineClosure.negative t646 l646
def t653 := AffineClosure.negative t645 l645
def l653 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t654 := AffineClosure.positive t653 l653
def t655 := AffineClosure.negative t653 l653
def l655 : Linear 13 := ![-1,1,1,-1,-1,1,1,1,-1,1,-1,-1,1]
def t656 := AffineClosure.positive t655 l655
def l656 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t657 := AffineClosure.positive t656 l656
def l657 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t658 := AffineClosure.positive t657 l657
def t659 := AffineClosure.negative t657 l657
def t660 := AffineClosure.negative t656 l656
def t661 := AffineClosure.negative t655 l655
def t662 := AffineClosure.negative t628 l628
end W113Vega13.C00

namespace W113Vega13.C00.N574
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t574
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t574.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xed3dffa3c7cb8ea678,0x100100121100,[.raw 2 0x37df75f 30 0x12b02053a1e39503819351e33322e052d01280a1f0a160a142a0d01a019]⟩,⟨2,0x845cba9449476b2516,0x100100111200,[.raw 2 0x37df57f 19 0x12b02053905350533021f02180216040e0f0f]⟩,⟨2,0x1f2d63d62f1a928833e,0x1101211000,[.raw 2 0x3f5dd7f 12 0x13902030401350222020b06]⟩,⟨2,0x2b04db94de11cd3bce4,0x1102110000,[.raw 2 0x3f5f5ff 10 0x139020135020b020306]⟩,⟨2,0x4698b7890c62aca8bf2,0x20110101100,[.raw 2 0x3fd775f 12 0x13a0139012d060133020b04]⟩,⟨2,0x228264c3079897028ea,0x1201110000,[.raw 2 0x3f7d5ff 10 0x13902012d020c020106]⟩,⟨2,0x9e6884d177dced4c0a,0x1201111000,[.raw 2 0x3f7d57f 21 0x13902030401360135012f012d020c020b0201020f]⟩,⟨2,0x1af2587b5158613526c,0x10120101100,[.raw 2 0x3ddf75f 12 0x13a0139012d060138020b04]⟩,⟨2,0x9ab9b4ed3a0400441a,0x1110010200111,[.raw 2 0x15f7fd5 12 0x1350222020b060139020304]⟩,⟨2,0x22dc2ed50b3eabf3e0,0x1000200110100,[.raw 2 0x1fff5df 29 0x12f020a390f3823360f3001280127141f0a1d04190616040e6e035519]⟩,⟨2,0x1f866bb2d81a9430c28,0x1000200111100,[.raw 2 0x1fff55f 23 0x12c020a392336012801270e1f0a1d061b0a19040e5513]⟩,⟨2,0x1b3e629431579d8fd3e,0x1020010101110,[.raw 2 0x1ff7757 12 0x13a0201390133012d020b08]⟩,⟨2,0x46c7ecafc684348e484,0x1000100210100,[.raw 2 0x1fdfddf 32 0x12f020a390f3823360f300128012701aa23141f0a1d04190616040e6e03551b]⟩,⟨2,0x2fbb6d69741058d6618,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0xb517ddd0f545d20be,0x1001010121001,[.raw 2 0x1f7777d 12 0x13102030401340133012b06]⟩,⟨2,0xe0bcfc8aad4420559c,0x110101020110,[.raw 2 0x35ddfd7 12 0x1340133012b060131020304]⟩,⟨2,0x6e902100e657c2a9f8,0x101101210001,[.raw 2 0x375ddfd 23 0xa390a2d052b0a23021d021902130212020e0f13013a02]⟩,⟨2,0xf5c16bec4ea0066a42,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0x67fc808c2b0a75d76e,0x1110010021111,[.raw 2 0x15f7f55 16 0x13a01380133012d012b020b0c013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t574.length) := [(0x32fbb986668b571644c,3,26),(0xf728601c0dcf72558e8,3,33),(0x44941d46f60733c1b38,3,38),(0xcd2220786b414bf328,3,41),(0x1337293c16732f07e24,13,13),(0x168e813cc0e748afab4,13,29),(0xf6cb7aa9b0dad712da,13,49),(0x4da104a44216e60f556,13,51),(0x3152c0fc2603de2596,13,56),(0x1c179f9155a8840ab38,14,14),(0x12f1771b4cca0720a04,14,29),(0x3c6ece2f094854b20a,14,39),(0x64bce86df038a21e2e2,16,58),(0xaa0327d64c2f33d5052,18,56),(0x3102f2eb06d51c27ec,18,58),(0x72ab29e6be0ea179fd0,19,43),(0x1b59d50d243a3df4b62,19,45),(0x24cd16d2789ba8fbc56,19,58),(0x1882665802242e4d0b4,21,54),(0x73d40d424e9e7b3e4e,21,57),(0x54512c59b74d4eb970,22,31),(0x2da9716554bb5b18ede,22,43),(0x1cfad0703dd20fff7d6,22,55),(0x24c5d4134174dabf63c,23,58),(0x217c1c7ba444131ee8,24,29),(0x2db024030c112646a9f4,24,35),(0xc04e95a03b9129c4,25,45),(0x7f92eeaba56105527ac,25,54),(0x43d2650cd58af7d95e6,25,56),(0x5f9d2f375ee1342a9ea,25,58),(0x29725ec17e4b5763542,26,43),(0x2167effb6c64579682e,26,54),(0x565177c204cd745bd6,28,43),(0x75e4c186dbd972ca60,28,45),(0x141ea8e6a7bc83b390c,29,29),(0x243d6b84c89c6dbc358,29,45),(0x4275d563d875f773d66,30,54),(0x3195273da222fba0f1e,30,57),(0x3ef226e4599b76fbd30,31,31),(0x93eab35b938db64a064,31,47),(0x74bbc6f7bfe3b73602,31,55),(0x1bdc14fb65f0664e506,31,58),(0x524eae4730c2dc92c28,32,54),(0x1be85216e191493cd6a,32,57),(0xa801a645b2cca9d28c,35,39),(0xbda63de25d22625b82c,36,46),(0xf730ad20bf5f108546,36,47),(0xf13810f832331421c8,36,58),(0xeffccf2f30085a6171,39,43),(0x1480330d8819c7570d8,39,53),(0x5ea1d89a7f60bfb5bf,39,55),(0x88a6cf2e00e6c3d7bb,39,57),(0x8f4c1dc34c7ffa6ad4,40,43),(0x60f449c1d6bd8ab7da,40,45),(0x25edb643bcb96d7a30,40,46),(0xd359beb6cebb1e965a,40,56),(0x49189d2a3a2e56d379,40,57),(0x1307124fe8de15e796b,41,43),(0x4130441d2131e3b057,41,45),(0xcb98010202f2bf3ab8,41,58),(0xdd54616ede701567d1,42,55),(0x1a4b77e002de252edcc2,44,44),(0x7bbb4549772db3f25bc,44,51),(0x272a52296d2921124bf,44,53),(0x42118f361e8751cd941,45,50),(0xc42acb9b604cb87d17,45,57),(0x584dfeb4616ab550cf5,46,50),(0xc5ded83d996050603a1,46,54),(0x41b71dc59c7d33d77a7,49,49),(0x3cbcce47383ae579484,49,56),(0xd857b88133ad2fdce4,51,51),(0xedc739153ea6d593bca,51,56),(0x1d03aaf8917f48bae30d,57,57)]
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
theorem conclusion : AffineWireTree.Solves t574 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N574

namespace W113Vega13.C00.N575
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t575
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t575.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1b2b5,0x100100111200,[.raw 2 0x37df57f 19 0x12b02053905350533021f02180216040e0f0f]⟩,⟨2,57109,0x100100121100,[.raw 2 0x37df75f 32 0x12b02323901fa3819364b354b3301af2e03280227141f1e160a14640d03a919]⟩,⟨2,0x2a35d,0x1102110000,[.raw 2 0x3f5f5ff 10 0x139020135020b020306]⟩,⟨2,87450,0x1102111000,[.raw 2 0x3f5f57f 10 0x1390203040135020b04]⟩,⟨2,0x3478c,0x1000200111100,[.raw 2 0x1fff55f 23 0x12c020a392336012801270e1f0a1d061b0a19040e5513]⟩,⟨2,70281,0x1201110000,[.raw 2 0x3f7d5ff 10 0x13902012d020c020106]⟩,⟨2,6608,0x1201111000,[.raw 2 0x3f7d57f 21 0x13902030401360135012f012d020c020b0201020f]⟩,⟨2,10497,0x110100121100,[.raw 2 0x35df75f 30 0x4b33192f7d2e642d01c82b01280427019623141d0a101e0d01fa17013802]⟩,⟨2,75335,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,14298,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,4676,0x110101020110,[.raw 2 0x35ddfd7 12 0x1340133012b060131020304]⟩,⟨2,68284,0x101201011001,[.raw 2 0x377dd7d 25 0x13a0203040a3905380a360f350a2f052e0a23021408101913]⟩,⟨2,74741,0x1010210100110,[.raw 2 0x1df77d7 25 0xa3905380a360f350a2f052e0a23021408101913013a020304]⟩,⟨2,31620,0x1001011020011,[.raw 2 0x1f75ff5 30 0x138024b33192f7d2e642d01c82b01280427019623141d0a101e0d01fa17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t575.length) := [(6584,0,0),(13469,0,1),(14617,0,2),(13745,0,3),(12530,0,4),(13926,0,5),(13707,0,6),(14614,0,7),(14285,0,8),(13625,0,9),(12327,0,10),(12732,0,11),(14537,0,12),(7458,1,1),(13208,1,2),(13671,1,3),(15275,1,4),(13059,1,5),(13916,1,6),(13215,1,7),(14618,1,8),(11738,1,9),(14006,1,10),(13775,1,11),(14508,1,12),(11453,1,39),(7247,2,2),(13664,2,3),(12463,2,4),(12686,2,5),(15264,2,6),(13015,2,7),(13183,2,8),(14540,2,9),(13318,2,10),(14617,2,11),(12548,2,12),(6813,3,3),(13735,3,4),(13666,3,5),(13720,3,6),(13701,3,7),(13691,3,8),(13693,3,9),(13693,3,10),(13712,3,11),(13702,3,12),(28803,3,23),(0x32fe9,3,29),(0x38fdd,3,33),(45946,3,40),(33678,3,41),(0x2fbd73,3,46),(0xb75d5,3,49),(0x4ec75,3,51),(0x7ef32,3,53),(0xc4d2a,3,56),(6696,4,4),(13977,4,5),(13299,4,6),(16662,4,7),(14714,4,8),(13875,4,9),(12257,4,10),(12914,4,11),(14883,4,12),(7393,5,5),(12341,5,6),(13817,5,7),(12495,5,8),(15266,5,9),(15017,5,10),(13702,5,11),(12954,5,12),(7739,6,6),(12317,6,7),(14894,6,8),(11742,6,9),(13078,6,10),(14269,6,11),(13606,6,12),(5822,7,7),(12108,7,8),(13441,7,9),(15165,7,10),(14326,7,11),(14279,7,12),(6964,8,8),(12937,8,9),(14728,8,10),(14255,8,11),(13439,8,12),(6909,9,9),(13932,9,10),(12967,9,11),(13824,9,12),(7163,10,10),(12717,10,11),(13194,10,12),(6851,11,11),(14211,11,12),(6966,12,12),(0xcedcb,12,56),(0x1dcae,13,36),(0x4897d,13,58),(0x30df8,16,47),(0x318ef,18,56),(0x36f51,22,57),(0x1123a7,24,35),(0x35191,25,57),(0x59c78,29,57),(0x32269,31,54),(0x20fbfd,35,46),(0x67db3,35,47),(0x59e91,35,51),(0x29f1fe,35,54),(0xe9a5d,35,55),(0x18be21,35,56),(0x23b2f7,35,57),(0x7a1cd,36,36),(0xa6d7a,36,43),(0x18e716,36,44),(0x42624,36,45),(0x281ab2,36,46),(0x2b830,36,47),(0x113328,36,52),(0x242715,36,56),(22168,39,43),(49187,39,46),(7117,39,53),(12804,39,55),(20637,39,56),(21226,40,43),(4287,40,45),(968,40,56),(0x14526b,43,50),(0x1bd16,43,51),(0x276c8,43,54),(0x7c812,43,58),(37708,44,45),(0x7fc56,44,49),(30278,45,45),(0xce3bf,45,54),(0xf3ccd,45,57),(0x394a8,45,58),(0x593f1,46,50),(0x89477,46,54),(0xf4f5e,46,58),(49218,49,49),(0x7699b,49,51),(0x4b98d,49,57),(0x5cf46,50,56),(0x5184d,51,57),(0xe52b0,53,54),(3326,54,55),(0xd4132,54,56),(0xda3a2,54,57),(0x10c346,57,57),(82882,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1666,![1,0,4,0,-2,-1,1,-2,0,2,-2,-1,-2]),(173,![0,3,-5,0,-21,3,1,40,29,-12,-19,-22,-8]),(31,![12,22,0,0,22,-36,25,6,-2,-14,-40,17,28]),(1920,![15,17,-19,0,-5,-12,2,7,6,17,4,32,-40]),(455,![40,-13,-23,0,13,-2,-20,16,-24,36,-11,-27,10]),(1282,![16,-23,40,0,-36,-19,35,-25,0,2,-15,6,-18]),(767,![37,-12,-12,0,40,-14,-3,-38,-21,-4,23,11,-11]),(51,![6,34,-14,0,5,-26,28,-5,40,-34,6,-13,-2]),(81,![22,16,-29,0,-8,-20,22,22,-16,40,-10,0,-3])]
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
theorem conclusion : AffineWireTree.Solves t575 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N575

namespace W113Vega13.C00.N579
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t579
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t579.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xc251790629461c3030580,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02013b020904]⟩,⟨2,0x335461c739e8a938777b80,0x101102111000,[.raw 2 0x375f57f 6 0x13002013502]⟩,⟨2,0x4706bf881079182b657180,0x110120101100,[.raw 2 0x35df75f 27 0x643c193a1939193619341931322d0128042764230a0d6417013802]⟩,⟨2,0x1ee9fdb2c13ad704647900,0x100111200,[.raw 2 0x3fdf57f 22 0x13c02022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x32e86d62f7acbf2236fa80,0x200111100,[.raw 2 0x3fff55f 30 0x13c0237394b381e360a350f32282f022a032804270e1f1e1d0412018c19]⟩,⟨2,0xf316e68618683eb7e0680,0x1001010121110,[.raw 2 0x1f77757 29 0x323c0f3914380a37053605330531052b022714230a1a0e0d2d19013a02]⟩,⟨2,0xd95cb7dba8161a85a00,0x1001100111200,[.raw 2 0x1f5f57f 8 0x137020c04013b02]⟩,⟨2,0x35f23ee0227f65f1f1a280,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0x81356a3615860262ff80,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202013b02]⟩,⟨2,0xe22d0a23abf08907b9e00,0x120110101100,[.raw 2 0x37d775f 27 0x643c193a1939193619341931322d0128042764230a0d6417013302]⟩,⟨2,0x44accea65a62212dd12d80,0x110101020001,[.raw 2 0x35ddffd 29 0x13a02323c0f3914380a37053605330531052b022714230a1a0e0d2d19]⟩,⟨2,0xf12bc7fa9103d2af4de80,0x110121000110,[.raw 2 0x35ddfd7 8 0x134020131020304]⟩,⟨2,0x20889f8a4d70acccc1c00,0x110121100,[.raw 2 0x3fd775f 10 0x13c0207040133020b04]⟩,⟨2,0x33257534b92653926ca080,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x2915447f22ab6f89e47500,0x1010010200111,[.raw 2 0x1df7fd5 8 0x135022204013002]⟩,⟨2,0xea0380dc6bd8a5c4d5a80,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t579.length) := [(0x30a0912f07c70e3dfec80,3,38),(0x2408555c7374c58e5cf980,3,40),(0x129e55c2ced4840ad53e00,3,41),(0x1f8c57c3670dbe3f14800,13,18),(0x4d3491f0c0f421dbe86000,13,50),(0x5a63323e16d3dc9f6bf00,13,57),(0x5c0f4f42fdcee4d2704f00,14,51),(0xe5f8615241a00f46be400,14,54),(0x5b69c5af499db5a820d300,14,57),(0x15cd2bf76c31a04ccbf800,15,54),(0x1f0e1be59a5e4361f81800,16,44),(0xfd23d152dd530d4b51800,16,57),(0x59a7ff20501b6a82c09580,18,43),(0x660ba1283659c880dab600,18,57),(0x157d58eda45d7f2655fe80,18,58),(0xad45a31e7c8bca602d7200,18,60),(0x1aac8a0dc5b77facc31600,19,29),(0xee881d8144ad337127ad6,19,39),(0x32c741a0a999b8d0380380,19,56),(0x7ca4c7887823abb5ba5180,19,57),(0x3c240fe2f23aec89132400,19,60),(0x16721d8f45451f76adf980,21,54),(0x78fa2a83a300e753cf7600,22,49),(0x667b1d8b55459685b6f80,22,51),(0x2ee88d3995bafce142600,22,53),(0x719b39a777ca510db6d580,22,54),(0x37e0410a124834362a80,22,56),(0x53ee7acd55f632c9bdc180,23,51),(0x9a1cd8332657eedbda600,24,35),(0x4571d1699a67f5ca464880,24,57),(0x432b4aad68258b01d5e0,25,39),(0x28d3bcda899cc469912e80,25,51),(0xa15555236d3a6bce0c1880,25,56),(0x10db924bfadbbbad94c1e00,26,60),(0x21266c94fda4f327e8fb6,27,39),(0x279d4383bfaa6a6046fa80,28,58),(0x2c8e7edf9e190bc3ed6800,28,60),(0x33863edcecf18e7cdbba00,29,57),(0xb4ecb15366dc617ebb1d80,29,58),(0x12f849be5141a3e9c53180,30,58),(0xb5186dd2a0d32cc985ef80,30,60),(0xf801a6a819ba0eab72516,31,39),(0x8cba2ade257060499d780,31,47),(0x67dd45cb4209261d916d80,31,57),(0x756d1ed7876d2e77c05f80,31,58),(0x3b6c12e5223051ca676c00,32,36),(0x4abb21623aa403f247456,32,39),(0x11096f2b220e700ac39100,32,54),(0x42edfc21fc2a63cc633a80,33,47),(0x9edaf0fa68c91685994700,33,57),(0xbf33afe6a4730f0948e680,35,45),(0x6de3254e5acbb2fef16480,35,50),(0x10b21bd5a4d8d8879df580,35,54),(0x52240a8d31d94c9dd649280,35,56),(0x15c65ff2bc8da381662b80,36,38),(0x10d710d0dd575272cb56f,38,39),(0xd43a781a642ebe86dc900,38,50),(0x2aaa02137dbc65686dc80,38,54),(0x2e14ed3c66a3239882f,39,41),(0xd446665a518705856ac1,39,42),(0x9d9d044e4fbbf65a23bb0,39,43),(0xb5b76b34ace45f70c0db9,39,48),(0x4ba2b61bca9e947b1359,39,52),(0x65c6073853daf7377db59,39,58),(0x15784639c21022acf70400,39,59),(0x2436f5efa22b6e8810540,40,58),(0x151f636907223cc1912d00,41,60),(0xdc9e1ebcb7e1dfccf3100,42,51),(0xbd008e5c2b03b9a2f89c0,42,60),(0x18ce7aa7b0138583c74400,46,50),(0x448890cf4faca8008e7840,51,51),(0xc585b6e654b5a8ec20d2c0,53,53),(0x12fda892b83876ec19c3d80,53,54),(0xa1b1ff33a6ee2f8cb06bc0,54,59),(0xac747ee519291844edafc0,57,57),(0x16a73793e273bcd8b68ce80,58,58)]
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
theorem conclusion : AffineWireTree.Solves t579 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N579

namespace W113Vega13.C00.N585
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t585
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t585.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x258f5,0x100100111200,[.raw 2 0x37df57f 29 0x12b02193e193b32387d37193601af353233022803271416280e01fa17]⟩,⟨2,39033,0x100100121100,[.raw 2 0x37df75f 33 0x12b02323b0390384b364b3501963301fa2e0528042701260a1e1e16500d04a619]⟩,⟨2,20672,0x1000100120100,[.raw 2 0x1fdf7df 10 0x12f02013d0207020306]⟩,⟨2,39115,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013d020704]⟩,⟨2,0x1ebc0,0x110101010002,[.raw 2 0x35dddff 8 0x13a020141020304]⟩,⟨2,0x22828,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,17767,0x110101020110,[.raw 2 0x35ddfd7 12 0x1340133012b060131020304]⟩,⟨2,13365,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,6211,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013c02]⟩,⟨2,0x30437,0x1101001020011,[.raw 2 0x177dff5 8 0x14002012e020704]⟩,⟨2,1747,0x1101001021011,[.raw 2 0x177df75 10 0x13f0201340131012e06]⟩,⟨2,39338,0x1001010101112,[.raw 2 0x1f77757 8 0x141020304013a02]⟩,⟨2,7611,0x1001010100112,[.raw 2 0x1f777d7 8 0x14102013a020304]⟩,⟨2,54726,0x101201010001,[.raw 2 0x377ddfd 19 0x13e020535052e0a240219041404100a03140f]⟩,⟨2,387,0x1001011020011,[.raw 2 0x1f75ff5 32 0x1380201c83d7d3a7d3903902e03902b0227082601fa221e1c3c101e0e06a017]⟩,⟨2,53248,0x110121000110,[.raw 2 0x35ddfd7 8 0x134020131020304]⟩,⟨2,1352,0x110011000211,[.raw 2 0x35f5ff5 31 0x13b02193f4b3901c8374b336432642f192c042701261e1814110a0e02f719]⟩,⟨2,86656,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t585.length) := [(10495,0,0),(19089,0,1),(19229,0,2),(19298,0,3),(20759,0,4),(19023,0,5),(19421,0,6),(19459,0,7),(19562,0,8),(18945,0,9),(19654,0,10),(19486,0,11),(18879,0,12),(9931,1,1),(19448,1,2),(19830,1,3),(19528,1,4),(19918,1,5),(19516,1,6),(20018,1,7),(19799,1,8),(19330,1,9),(19211,1,10),(20173,1,11),(20052,1,12),(0xa9da1,1,64),(9747,2,2),(19763,2,3),(19206,2,4),(19785,2,5),(19910,2,6),(20102,2,7),(19968,2,8),(19092,2,9),(20361,2,10),(19665,2,11),(19466,2,12),(9841,3,3),(19228,3,4),(19689,3,5),(19770,3,6),(19761,3,7),(19669,3,8),(19722,3,9),(19751,3,10),(19749,3,11),(19697,3,12),(0x837a2,3,15),(0x4155a,3,22),(24159,3,24),(22693,3,26),(0xb5ea9,3,28),(10646,4,4),(19617,4,5),(18828,4,6),(18916,4,7),(18920,4,8),(19596,4,9),(18635,4,10),(19015,4,11),(20028,4,12),(10178,5,5),(19380,5,6),(19241,5,7),(19199,5,8),(20103,5,9),(19435,5,10),(18967,5,11),(20725,5,12),(10017,6,6),(19966,6,7),(19963,6,8),(19962,6,9),(20041,6,10),(19951,6,11),(19038,6,12),(9929,7,7),(19936,7,8),(19188,7,9),(19839,7,10),(20437,7,11),(19242,7,12),(9946,8,8),(19716,8,9),(19814,8,10),(20178,8,11),(19014,8,12),(10878,9,9),(19229,9,10),(18989,9,11),(20010,9,12),(10608,10,10),(19202,10,11),(18905,10,12),(10664,11,11),(18957,11,12),(10677,12,12),(0x24add,24,35),(0x18857,24,49),(21736,25,39),(14373,25,55),(55952,25,64),(19987,29,62),(11863,31,39),(0xcb08a,32,36),(18780,32,54),(54219,35,38),(26501,35,39),(0x226658,35,46),(0xc29e6,35,51),(54341,35,52),(0x1c3947,35,55),(0x2b5758,35,56),(0x151254,35,61),(70273,36,38),(0x35c3e,36,55),(0x12562e,36,61),(8752,38,50),(6731,38,54),(1988,39,39),(0x1bca5,39,46),(1027,39,51),(38206,39,53),(25360,39,54),(60528,39,55),(7737,39,58),(6422,39,59),(14528,40,55),(0x74b62,43,44),(0x49b68,43,63),(0x21690,43,64),(84642,44,45),(0x201e8f,44,46),(52545,44,49),(0xa6c7b,44,54),(0x69e5f,44,55),(0x982e2,44,56),(0x44b74,44,57),(0x551e8,45,46),(0x1d883,45,47),(66043,45,53),(0x4466f,45,58),(0x15c9d1,46,49),(0x7b25f,46,50),(0x27a1b2,46,62),(17122,47,47),(23163,47,57),(0xb185b,48,62),(0x199766,50,56),(0x998d6,51,54),(0x1007bc,52,62),(0x19216,53,54),(0x89b3b,54,58),(0x7ce8f,54,62),(0x9cd3e,55,58),(39289,55,63),(0x16808e,56,62),(0x1afd7,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1445,![13,18,40,0,-13,-13,-6,-22,-14,10,-11,0,-2]),(42835,![0,3,-1,0,1,0,-1,1,0,-3,-4,4,1]),(316,![3,-26,7,0,-11,3,12,-12,1,26,40,-40,-15]),(1225,![9,-28,16,0,-4,10,-31,40,-18,10,-12,-1,-11]),(632,![13,-2,11,0,-20,-27,14,18,16,-27,22,27,-40]),(479,![1,3,13,0,1,11,-12,1,-11,-40,21,-15,16])]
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
theorem conclusion : AffineWireTree.Solves t585 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N585

namespace W113Vega13.C00.N586
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t586
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t586.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x408c2544d1d056a5261d8904,0x101201010001,[.raw 2 0x377ddfd 25 0x13e0205410535052e052c0a24021f04190216061406101e15]⟩,⟨2,0x39298f3b704d17289415a68,0x101101010002,[.raw 2 0x375ddff 25 0x13e0205410f390535052e052c28241e23021f04190e162d15]⟩,⟨2,0x1fdcfdee764b6fb0734cf69c,0x101101210000,[.raw 2 0x375ddff 53 0x7341054001be3e053d3c37463619340a315a2f282b07270298232c1901eb1b05410f390535052e052c28241e23021f04190e162d15]⟩,⟨2,0x901fe7d75ef166d0d81f92d8,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x61d346dde01c97149ef84fe4,0x120101011000,[.raw 2 0x37ddd7f 27 0x14102193d0f3b0a360f31192f012a041a141608150614040f5517]⟩,⟨2,0x228b24f3890980af4ec8b5c8,0x100100121100,[.raw 2 0x37df75f 30 0x12b021e416e38053619350533372e0128081d0a160c150a14200d01a519]⟩,⟨2,0x181d147b924b386c819ff0c4,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202013b02]⟩,⟨2,0x1ff18032f1726a966dfa4330,0x110101020110,[.raw 2 0x35ddfd7 37 0x5a410540019b3d0f3b05390f3701a034053301a52f03271c211c1a1e0101fa1b0131020304]⟩,⟨2,0x118833b40869ce2f6fc01268,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013c02]⟩,⟨2,0x4287777d7e640c91a84af3c,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013c02]⟩,⟨2,0x7231b2cccfdab75572c5934,0x110101020100,[.raw 2 0x35ddfdf 32 0x2ac4102933b019637193102932f01270426321d3c0e03901301380222020306]⟩,⟨2,0x1efb75f362a00e5271b9d798,0x1000200110100,[.raw 2 0x1fff5df 39 0x12f0203a94101963f7d3e02c53804d83603db300728122702f21f461d32193c1702ac160adf1b]⟩,⟨2,0x1c8c5f3e32b9e7ff9695c7ec,0x110011000211,[.raw 2 0x35f5ff5 31 0x13b02193f4b3901c8374b336432642f192c042701261e1814110a0e02f719]⟩,⟨2,0x21e3c6b3c17092d8410b8e30,0x110011000112,[.raw 2 0x35f5fd7 6 0x13b02013202]⟩,⟨2,0xd450a78c6bc65678da0c6cc,0x110211000110,[.raw 2 0x35f5fd7 6 0x13402013202]⟩,⟨2,0xb784914ba71e23c5889ac04,0x110011001211,[.raw 2 0x35f5f75 35 0x13b02030419407837143614331932323101af2f032701260e1d021802161e0e01e11b]⟩,⟨2,0x2a15488764e27b31c0af13ec,0x1101001020011,[.raw 2 0x177dff5 8 0x14002012e020704]⟩,⟨2,0x1ceab2852836e27da5451bb0,0x101101020001,[.raw 2 0x375dffd 27 0x13e0223411939233805360f34142f142e5023081a0a1402102d17]⟩,⟨2,0x2ac2b31c596080a0a549707c,0x110201011000,[.raw 2 0x35fdd7f 27 0x14102193e05390f361e2f052c052b0127081f021a0a190c161e17]⟩,⟨2,0x1af64f8284ab3d872d50003c,0x1001010120111,[.raw 2 0x1f777d5 31 0x2c53d643b01e13401e13103a92f0d2a08290426281b03fe1a099715014102]⟩,⟨2,0x38c9ee26d4ce409af4fc154,0x1001011020011,[.raw 2 0x1f75ff5 23 0x138020541053d0f2e0f2b0a22021c0210020f040e1e13]⟩,⟨2,0x2bd21a211e38bab9b6f5644,0x1110010001211,[.raw 2 0x15f7f75 27 0x139021441193e0f3b2d3705360f35142f01271423081904152817]⟩,⟨2,0x11610ed78b1d32788fb5d3b8,0x10110121100,[.raw 2 0x3dd775f 8 0x12e020704014002]⟩,⟨2,0x77240772ba887c07d3aaf50,0x1010010200111,[.raw 2 0x1df7fd5 8 0x135022204013002]⟩,⟨2,0x53598098c868b51cda757f8,0x1010010021111,[.raw 2 0x1df7f55 38 0x1390138012e067341054001be3e053d3c37463619340a315a2f282b07270298232c1901eb1b]⟩,⟨2,0xe188d2a9b5e7a3560fd351c,0x1010010121110,[.raw 2 0x1df7757 27 0x23411939233805360f34142f142e5023081a0a1402102d17013e02]⟩,⟨2,0x43aba106d37d6215b5f4640,0x1010110021110,[.raw 2 0x1dd7f57 27 0x374123392d380a361434232f142e021f0c1a10143c15013e022304]⟩,⟨2,0xb1529eee77b815f6f197ff8,0x1010010101112,[.raw 2 0x1df7757 25 0x5410f390535052e052c28241e23021f04190e162d15013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t586.length) := [(0x2040908f44391b18365ae30,13,25),(0xbac1737e61d9867af25850,13,63),(0x19c2c1df4f4cba4cd9ee0030,14,22),(0xba1e47f7d2dfa485b9ef3388,15,44),(0x22d917e7422abb718bf006c0,16,16),(0x3fd092766393d1ddd9444320,16,31),(0xea6758c33e1f89c5ed72728,16,43),(0x6bfbac89cff3d7fca5e42c18,16,44),(0x3417eba82b5c7ffdf5cc2aec,17,43),(0x1b7d483f4020070bcd7102e0,19,43),(0xa9749af32af803a8e787e70,19,47),(0xf2562194affe4f90823add50,19,64),(0x61c4a0260bf4d8d05a8e12c,20,39),(0xe67c2157f1589e2c3a22148,21,29),(0xbdd443e486b12c322ea9fea,21,39),(0xa61a3d5a4f91335143764458,21,54),(0x1fadd06b795e1bb32bec2f18,22,22),(0x2091ad1ac03d5e0abe4d89a8,22,24),(0x47de93e6b032b3ab2161ef64,22,56),(0x2d326a096ad58e9b5a0deed0,23,34),(0x7c84ce080ae4784bdd29ba90,23,49),(0x686d17467ca43bda7bc18140,24,34),(0xdc28c5da8468133da5304e8,24,47),(0x27f02cdf409fd5eb03a3bf10,24,50),(0x233c60b206d7e0d8fe14f5a,25,39),(0x8b43523654a112df34e4fac,25,41),(0xbd72fd8ab5ccc271780aec8,26,47),(0x97f16c492447a5105bb6ed4,28,62),(0x97af0330e283c3d5ef302d4c,28,65),(0x3b964f431f15276e4975a8c,29,39),(0x833689ac9f029bc1fbc1c66,30,39),(0x4535a7434e0a1bc3015e98fc,30,47),(0x7c700851f1bc8af4bbfd77c8,31,54),(0x25f98b3eaed7b7e1f332a7d8,31,57),(0x1dbd99521f441d8ba8a1de18,31,61),(0x5a2c463cac57b16758773e44,33,64),(0x47c1df9e84a0d9ed5c85ede8,33,65),(0x31886ea80677bdd1bc4bd238,35,38),(0x147b93b518e5a5a8ea3acbb2,35,39),(0xae2874358893264a1cdc144,35,41),(0x174f934efc580090647ba934,36,38),(0xdafbe3485e0fff370ce1984,38,50),(0x259b48653f50240c526ed04,38,55),(0x33d25629f5d7327b3bd033,39,39),(0x29f2b629b92a83e2152ba5b,39,46),(0x184ce98c3b43cbbb9c67469d,39,47),(0x77702b7a1904fd34b26dd50,39,54),(0x1944278ded85cebfc7e0b47,39,55),(0x1484eba7eca3440fcfc54d6c,40,54),(0xa58e830f556fb5f00ac1ec6,40,55),(0xffee1c9fc600489c9f88612,40,56),(0x11722947ee9ac9f28a3cc0c,40,62),(0x1926282e9200f3249a531fd0,40,65),(0x1b818285a5ccd1a540db27d8,41,44),(0x124ac153fd1400d2a766dfc,41,53),(0x54a544f03e9a244ca36268,41,62),(0x98ac6c64dcf4afd8916e1b6,41,63),(0x4cb091f05eab48e689de66a,42,52),(0x13ba5e67d41242d786de335a,42,53),(0x12353ec95a8801570837e2a8,42,55),(0x2391ed453fd7aa653c50b1c6,42,59),(0xb359dcefb96e39eb417900,42,62),(0x2662b3dd2a43ff7fb6ad487e,42,65),(0xd953a2a9ad35f180c183094c,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t586 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N586

namespace W113Vega13.C00.N587
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t587
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t587.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x18f3dc61a85a1ab3bd96dc,0x100100121100,[.raw 2 0x37df75f 23 0x12b020a4014380f330a2e021f0217021502140c0d2d13]⟩,⟨2,0x148fae20daea89831a398c,0x100100111200,[.raw 2 0x37df57f 28 0x12b021940053e19382d3746352d330127081b08170a16240e01a017]⟩,⟨2,0x8428256b948db4da5dd64,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013c02]⟩,⟨2,0x205a1b0a9c41cdd9946360,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020f400f3d0a3b0a3805360a30052b021a080d1e13]⟩,⟨2,0xcd1b173186630cb7501aa,0x10110201100,[.raw 2 0x3dd7f5f 28 0x14002233f0a3d0a2f0a2b78230220021a041924130a0e060d018717]⟩,⟨2,0x8dbced865a7a20c8a310a,0x10210101100,[.raw 2 0x3df775f 35 0x1400201d73f323e01a538643602892f04272e1f481d06181a132e121a101a0e03bd1b]⟩,⟨2,0xd2281682641f15f964562,0x10110120100,[.raw 2 0x3dd77df 10 0x1340131012e06013f02]⟩,⟨2,0xd004a10de520e64e01bf0,0x110101020110,[.raw 2 0x35ddfd7 12 0x1340133012b060131020304]⟩,⟨2,0x253fff249d5ba65e30def6,0x1121001010011,[.raw 2 0x177ddf5 27 0x643f01e13d193c193964337d2f042801271e101e0e02c515014002]⟩,⟨2,0x928d844f787c2ec7029c4,0x2101001011011,[.raw 2 0x377dd75 10 0x13f020140013c012f06]⟩,⟨2,0x430ff9691854618e15906,0x1101001021011,[.raw 2 0x177df75 10 0x13f0201340131012e06]⟩,⟨2,0x2e1e20e01ce16e860e5838,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x112a1fb7a5274694186b02,0x101201010001,[.raw 2 0x377ddfd 19 0x13e0205400533052c021f0219021404100f0f]⟩,⟨2,0x2cb7abe61e3cf3e402346,0x1000110121100,[.raw 2 0x1fd775f 29 0x324019394b38192f282c322b01280127061f06190618060f6919013d02]⟩,⟨2,0x45b11a379f9a48939ae,0x101101010002,[.raw 2 0x375ddff 21 0x13e020a390535052e1e241423021908160a031e11]⟩,⟨2,0xad261f7e4add96162f6a6,0x1020110100100,[.raw 2 0x1fd77df 12 0x140013c012f06013d020304]⟩,⟨2,0x162c1cd9a6459e886e1eae,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202013b02]⟩,⟨2,0x3c064bb7f100b18026486,0x1010210101110,[.raw 2 0x1df7757 19 0x5400533052c021f0219021404100f0f013e02]⟩,⟨2,0x4c6e3e5e00cffceabacf4,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0x1637dd7953dff4795a8aea,0x1010010101112,[.raw 2 0x1df7757 21 0xa390535052e1e241423021908160a031e11013e02]⟩,⟨2,0x20521ad1ec312523cc068,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0xd5b81f83601490e284090,0x1010010200111,[.raw 2 0x1df7fd5 8 0x135022204013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t587.length) := [(0x16f3ea1ca26d63f2a2f18a,1,39),(0x76a5f92d5e5f4207f3ea4,3,41),(0x670a87425bb168864d7e48,13,49),(0xf3d4957551f1141b5998e,13,51),(0x19d0a1c37b4a5d11e24b1c,13,58),(0x8bc71c972e45bf74aa46f6,13,63),(0xa7aa3a3753ce8d338a22c,16,44),(0x342f5c8206d29f58ba4a06,17,47),(0x43c4e0acc2fc749d835204,18,43),(0xdd4fd2de9d9b5dd9211a2,18,44),(0x8541e4a7742677c71ceb2,18,55),(0xe424cf11ec8ca520e62a2,18,56),(0x85b905924743563a7d6b0c,18,63),(0x10268445f9bee3e67e36a4,22,44),(0x6c4a6fbfa084981078c630,22,53),(0x2f154d0490504fed5db322,22,55),(0x3813d640784b380b48a42c,22,63),(0x97663ff97e7988596b9c,23,43),(0xf194a53d5d2da921b6de10,24,35),(0x755fbec25404c78d5c504,24,51),(0x12792aa0cdbf81286ccd88,25,35),(0x4696d1d8ac075268a8564,25,39),(0x21cce215cef8dfe8f006ec,26,44),(0x7ea7ec12da3090dc748036,26,47),(0x74f834e756b61495f1398,26,63),(0x3d88720e002b8565f702cc,28,64),(0x3f95301b5c8773d6c0e2e,29,45),(0x2954b2b65415e3b17d7040,29,51),(0x6108b6bb4501fa1655d7d6,29,62),(0x3caa380e710de562308308,30,35),(0xa1b1f23919054efb3b848,31,31),(0x321b5378ca490099a2f70,31,39),(0xf8793aabfb34e726712dc,31,55),(0x4cee3289eb5fc59ef40794,31,59),(0x174fae9bb634069cfee99c,32,44),(0x4340a897fd6e2ca0f9199a,33,47),(0x739fd3a239a3709003612,33,55),(0x7705869e110d2de1edc5a,35,38),(0x594c977a98bfbecca9448,35,39),(0x2f51f0e86daf2a60a4e2418,35,56),(0x30e548a623c2e86066cb8,38,62),(0x230bca8e75e5e2da298b7,38,63),(0x253579b0d4424fb1603d,39,39),(0xd72b7a771511204ec038a,39,53),(0x10c38afcce02b6db34c0ae,39,55),(0x82e77454e4b012efbd8b5,40,43),(0x8509dbd7485b100936e44,40,56),(0x4c2382fca91caf9be3fc9,40,63),(0x160691fb038876932e5ac1,40,64),(0x1fa18b229dead3d6e72ef,41,64),(0x5fc98ec0166aba22afb15,42,47),(0x668f37d8cd0deec0afdaf,42,55),(0xcab746a81d9d4bd306fef,43,44),(0x51793d835d4569f302cae8,44,44),(0x97c8895137918e1d446303,45,55),(0x23aa204ded6d10220aa532,46,46),(0xe95e64ba344df527f4b4,48,48),(0x17a00df09e8afe75d0177e,49,49),(0x564e2e4321532059b3e841,49,56),(0x524cabbc4d3f6a0cd1999e,49,58),(0xbd0d850ae596672fd2aca9,50,55),(0x157c5ce8c65c91f02753cde,50,56),(0x312aa25fcd7f9384b2deba,51,51),(0x588f0f9198090678a66adc,51,54),(0x721e7cbcaae91bee617d22,51,62),(0x5fae370c4afe20087963bf,53,54),(0x355c1bbbbbb2b77cd9af7,54,64),(0x4af55934bd4082fc22376,55,55),(0xc7a9c8bd8d642f33098fa7,56,62),(0x888d23de0543c2d14c7ce7,57,57)]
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
theorem conclusion : AffineWireTree.Solves t587 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N587

namespace W113Vega13.C00.N588
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t588
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t588.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x22e01,0x100100111200,[.raw 2 0x37df57f 33 0x12b024b3f193e643801af3701c835019633012804271e1f14172816780e03f419]⟩,⟨2,64602,0x20110100100,[.raw 2 0x3fd77df 10 0x13f0201390133013006]⟩,⟨2,49912,0x10210100100,[.raw 2 0x3df77df 12 0x13f02013e020c0203020108]⟩,⟨2,77710,0x10120100100,[.raw 2 0x3ddf7df 10 0x13f0201390138013006]⟩,⟨2,86988,0x10120101100,[.raw 2 0x3ddf75f 12 0x13f020304013c0138012b06]⟩,⟨2,18341,0x10110200100,[.raw 2 0x3dd7fdf 14 0x13f02013e0223020c020302010a]⟩,⟨2,15591,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13f020304013e0223020c020108]⟩,⟨2,76949,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013d020704]⟩,⟨2,47352,0x1000200111100,[.raw 2 0x1fff55f 33 0x12c02323f4b3e193d193c193801c836062809275a1f461d281b46190a1604bf1b]⟩,⟨2,12360,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013c02]⟩,⟨2,6710,0x110101020110,[.raw 2 0x35ddfd7 12 0x13d0134012c060131020304]⟩,⟨2,20103,0x110101021110,[.raw 2 0x35ddf57 12 0x13d0134012c020308013102]⟩,⟨2,0x1badc,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,10452,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,1840,0x1001010120001,[.raw 2 0x1f777fd 12 0x13102013d0134012c020308]⟩,⟨2,16158,0x1001010121001,[.raw 2 0x1f7777d 12 0x131020304013d0134012c06]⟩,⟨2,23436,0x1000100210100,[.raw 2 0x1fdfddf 37 0x12f02323f643e01e13d0293364b3007280d2708cc2301a01f141c6e19321607b60305d51b]⟩,⟨2,4811,0x1101001210011,[.raw 2 0x177ddf5 14 0x13e0223020c020108013f020304]⟩,⟨2,45839,0x1101201010011,[.raw 2 0x177ddf5 12 0x13e020c020106013f020304]⟩,⟨2,50076,0x101201010001,[.raw 2 0x377ddfd 19 0x13e020535052e0a240219041404100a03140f]⟩,⟨2,7145,0x101101010002,[.raw 2 0x375ddff 21 0x13e020a390535052e1e241423021908160a031e11]⟩,⟨2,47806,0x1010010200111,[.raw 2 0x1df7fd5 8 0x135022204013002]⟩,⟨2,59595,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t588.length) := [(14580,0,0),(30681,0,1),(30567,0,2),(30626,0,3),(29411,0,4),(30367,0,5),(30277,0,6),(30363,0,7),(30251,0,8),(30416,0,9),(30899,0,10),(30497,0,11),(30798,0,12),(15106,1,1),(29830,1,2),(30165,1,3),(31068,1,4),(30092,1,5),(29910,1,6),(30024,1,7),(30098,1,8),(29815,1,9),(30384,1,10),(29996,1,11),(29959,1,12),(59359,1,39),(40082,1,47),(0x29a9c,1,56),(0x9f35c,1,57),(15193,2,2),(30107,2,3),(30704,2,4),(29812,2,5),(29854,2,6),(30274,2,7),(29612,2,8),(30477,2,9),(29684,2,10),(30798,2,11),(30781,2,12),(15046,3,3),(30599,3,4),(30072,3,5),(30143,3,6),(30127,3,7),(30080,3,8),(30112,3,9),(30116,3,10),(30124,3,11),(30094,3,12),(0x121570,3,15),(0x4e271,3,26),(0xd3c2b,3,34),(14680,4,4),(30344,4,5),(30408,4,6),(30060,4,7),(30308,4,8),(30187,4,9),(30996,4,10),(30356,4,11),(30587,4,12),(0x42bac,4,44),(0xf6ae7,4,62),(15227,5,5),(30360,5,6),(30330,5,7),(30540,5,8),(30037,5,9),(30228,5,10),(29818,5,11),(29635,5,12),(15129,6,6),(30422,6,7),(30414,6,8),(30189,6,9),(30156,6,10),(29922,6,11),(29887,6,12),(15128,7,7),(30480,7,8),(30313,7,9),(29822,7,10),(30134,7,11),(30023,7,12),(15307,8,8),(30065,8,9),(30310,8,10),(29652,8,11),(29543,8,12),(15277,9,9),(29721,9,10),(30493,9,11),(30462,9,12),(15289,10,10),(29464,10,11),(29659,10,12),(15613,11,11),(30851,11,12),(15439,12,12),(0x3cd60,16,44),(0x32867,19,44),(19797,20,44),(0x2b004,20,47),(18324,20,62),(0x1d1b0,22,53),(0x902ec,24,35),(72260,24,47),(0x21104,25,47),(7045,26,44),(0x242e1,26,62),(6510,29,39),(33567,29,47),(64886,29,55),(75187,29,56),(14331,29,62),(16510,31,39),(45047,31,55),(0x332f5,32,44),(75647,32,62),(85881,33,44),(0x2dc43,33,62),(0x1de3a,35,39),(0x2f62ad,35,43),(0x277b5,35,45),(0x5d1943,35,56),(0x10f753,36,55),(141,39,39),(21572,39,51),(37252,39,53),(74545,39,55),(65225,43,49),(0x95845,43,50),(0xa6176,43,63),(58689,45,55),(0x21610,46,62),(53613,47,47),(0x24aa9,50,52),(0xea189,50,55),(0x107301,50,56),(12280,50,59),(0x44fc8,50,61),(0x42c2c,51,55),(0x6a28c,51,57),(0x36140,51,62),(61148,52,62),(0x3bed6,53,54),(0x76ff7,53,57),(0x2b81e,54,55),(0x287e3,54,59),(0x4fbea,54,61),(72210,55,63),(0x291c3,56,62),(760,57,59),(0x7bb90,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(666,![23,27,40,0,-33,1,25,-36,15,-6,-11,-9,-9]),(774,![1,9,-29,0,8,16,9,-2,23,-20,26,-40,-36]),(927,![33,18,2,0,40,-23,-19,-28,-25,-18,18,-2,9]),(803,![17,-23,2,0,-5,-13,7,3,-5,27,6,-40,18])]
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
theorem conclusion : AffineWireTree.Solves t588 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N588

namespace W113Vega13.C00.N591
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t591
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t591.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1b7a9,0x1010010200111,[.raw 2 0x1df7fd5 8 0x135022204013002]⟩,⟨2,0x1fb97,0x100100121100,[.raw 2 0x37df75f 27 0x12b02193e643b01e13819367d33642e042801261e141e0d02c515]⟩,⟨2,13265,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013d020704]⟩,⟨2,0x1ce7f,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02013b020904]⟩,⟨2,27472,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013c02]⟩,⟨2,908,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0x1cb4f,0x110210000110,[.raw 2 0x35f7fd7 10 0x1400201350132013006]⟩,⟨2,18150,0x1001010121110,[.raw 2 0x1f77757 25 0x193e053d05391e3819370531192b0127061a060d2d15013a02]⟩,⟨2,26853,0x1021010101110,[.raw 2 0x1f77757 27 0x540193e053d143705330a3101270616020e040d14032d17013a02]⟩,⟨2,0x1fe8d,0x120101010001,[.raw 2 0x37dddfd 27 0x13a020540193e053d143705330a3101270616020e040d14032d17]⟩,⟨2,20694,0x101102111000,[.raw 2 0x375f57f 6 0x13002013502]⟩,⟨2,19863,0x110101021110,[.raw 2 0x35ddf57 12 0x13d0134012c020308013102]⟩,⟨2,0x21e1c,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,18782,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202013b02]⟩,⟨2,70208,0x1110010001121,[.raw 2 0x15f7f5d 6 0x13902013f02]⟩,⟨2,35845,0x1010012000111,[.raw 2 0x1df7fd5 6 0x13502013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t591.length) := [(2149,0,0),(6065,0,1),(5869,0,2),(3436,0,3),(4853,0,4),(5705,0,5),(3317,0,6),(5815,0,7),(4110,0,8),(5310,0,9),(4627,0,10),(3983,0,11),(5415,0,12),(1653,1,1),(4028,1,2),(6317,1,3),(6282,1,4),(4764,1,5),(5418,1,6),(4164,1,7),(6133,1,8),(4131,1,9),(5146,1,10),(5096,1,11),(3912,1,12),(0x154139,1,64),(1335,2,2),(5543,2,3),(6118,2,4),(5036,2,5),(6120,2,6),(5922,2,7),(5427,2,8),(4315,2,9),(5436,2,10),(4818,2,11),(3340,2,12),(2172,3,3),(3741,3,4),(6235,3,5),(3967,3,6),(6659,3,7),(4080,3,8),(5900,3,9),(5005,3,10),(3869,3,11),(0x3a357f,3,12),(12176,3,40),(0x7692a,3,44),(0x5005f5,3,47),(0x77c76,3,50),(0x108b9b,3,51),(0xc0200,3,57),(0xaf505,3,58),(2070,4,4),(5234,4,5),(4054,4,6),(5166,4,7),(3553,4,8),(6499,4,9),(4770,4,10),(4180,4,11),(5862,4,12),(1891,5,5),(6394,5,6),(3340,5,7),(5289,5,8),(5463,5,9),(4436,5,10),(6320,5,11),(5964,5,12),(1530,6,6),(6116,6,7),(5057,6,8),(4513,6,9),(5632,6,10),(4236,6,11),(4656,6,12),(1065,7,7),(6035,7,8),(5035,7,9),(4726,7,10),(7168,7,11),(5734,7,12),(2236,8,8),(5272,8,9),(5509,8,10),(5047,8,11),(5245,8,12),(2103,9,9),(4463,9,10),(4439,9,11),(4809,9,12),(2323,10,10),(5724,10,11),(5800,10,12),(1688,11,11),(4226,11,12),(1467,12,12),(0x2e2e8,14,62),(0x24ed0,22,62),(0x4fa4a,25,62),(68518,26,62),(0x6fe86,31,62),(0x5c6fe,31,64),(0x18d95,35,39),(0x3726d8,35,44),(0x8059a,35,47),(0xb12fe,35,49),(0x331b8,35,50),(0x35091f,35,51),(0x8a419,35,55),(0x114efe,35,64),(51028,36,38),(0x26284f,36,51),(0x437f5,36,55),(22919,38,50),(16741,38,63),(1261,39,39),(43881,39,53),(92696,39,55),(6448,39,56),(23244,39,59),(4835,39,62),(25417,39,64),(0x36d2a,43,47),(38433,43,58),(0x3555a,43,64),(0xb9645,45,62),(50752,46,50),(0x6f809,47,55),(0x103759,47,56),(61209,47,59),(67148,47,63),(0x17cf84,47,64),(43400,49,51),(0x1b6fd,49,58),(0x34960,49,63),(0x84b89,50,55),(0xb4d30,50,56),(0x1a3e4,50,58),(0xafc04,50,64),(0x7294c,51,54),(0x6553a,53,54),(12662,53,57),(0x4ef97,54,55),(0x68ab6,54,62),(96219,54,64),(0xbfcfc,55,58),(0x2e90d,55,62),(0x52d50,56,60),(0x21002,56,62),(0x26b88,58,63),(0x51c4f,63,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(235,![14,-33,-6,-1,-14,11,-2,14,15,-2,26,-40,-30]),(98,![8,-3,40,-4,-36,-6,3,-37,-1,24,16,-1,10]),(239,![37,-29,3,17,28,-24,4,-39,15,-40,9,31,-18]),(0x51ad1,![2,2,-1,-4,1,-2,0,0,-1,0,1,-1,1]),(1205,![22,32,-14,27,-35,-35,9,38,-19,14,34,40,-36]),(715,![11,-19,-35,-3,24,22,-11,28,2,-18,12,-28,-40]),(333,![31,11,6,7,11,-25,-40,1,-7,-4,9,2,4]),(173,![22,14,-6,-27,9,-13,30,27,-18,-29,-23,-27,40]),(760,![5,-7,14,-25,-14,-15,11,-4,18,-40,23,21,-16]),(404,![33,-24,-29,32,27,-27,40,-28,15,3,-11,18,-3]),(429,![21,37,-30,-3,-38,-17,32,32,-40,39,35,23,-28])]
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
theorem conclusion : AffineWireTree.Solves t591 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N591

namespace W113Vega13.C00.N595
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t595
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t595.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,75209,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013d020704]⟩,⟨2,0x42f70,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013c02]⟩,⟨2,0x219f0,0x1110010001112,[.raw 2 0x15f7f57 10 0x139020143013f013106]⟩,⟨2,20018,0x1001010121110,[.raw 2 0x1f77757 25 0x193e143d05391e380a370531192b0127061a06182d15013a02]⟩,⟨2,46937,0x1010010200111,[.raw 2 0x1df7fd5 8 0x135022204013002]⟩,⟨2,0x2024e,0x120101010001,[.raw 2 0x37dddfd 27 0x13a02233e0f3d0f37053605330a31012704180416040e14033217]⟩,⟨2,27713,0x101101211000,[.raw 2 0x375dd7f 8 0x130020135022204]⟩,⟨2,60659,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,26436,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013d02]⟩,⟨2,74143,0x110112000110,[.raw 2 0x35d7fd7 6 0x13402014002]⟩,⟨2,36542,0x110110200110,[.raw 2 0x35d7fd7 21 0x3c41373e2336053401290c1e081b02155a11014002]⟩,⟨2,34521,0x1101110002,[.raw 2 0x3f5d5ff 10 0x143013f013106013902]⟩,⟨2,54159,0x1001001211001,[.raw 2 0x1f7dd7d 21 0x140023c41373e2336053401290c1e081b02155a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t595.length) := [(3746,0,0),(5929,0,1),(3689,0,2),(5489,0,3),(7408,0,4),(4434,0,5),(6113,0,6),(5217,0,7),(5275,0,8),(5835,0,9),(5342,0,10),(6152,0,11),(4710,0,12),(2520,1,1),(6660,1,2),(5508,1,3),(4447,1,4),(5243,1,5),(5604,1,6),(5828,1,7),(5562,1,8),(6044,1,9),(5863,1,10),(5703,1,11),(5465,1,12),(2757,2,2),(5436,2,3),(6047,2,4),(7034,2,5),(4778,2,6),(5608,2,7),(5897,2,8),(4314,2,9),(5795,2,10),(5785,2,11),(5875,2,12),(3022,3,3),(5329,3,4),(5492,3,5),(6142,3,6),(5676,3,7),(5727,3,8),(6156,3,9),(5473,3,10),(5431,3,11),(5999,3,12),(0x1db8a,3,38),(1825,3,40),(0xd0fab,3,43),(0x1c1095,3,47),(16846,3,51),(0x32d01,3,57),(0x168ad2,3,58),(0x203d06,3,62),(0x2d194a,3,65),(2985,4,4),(4786,4,5),(5545,4,6),(5431,4,7),(5117,4,8),(5973,4,9),(5220,4,10),(4926,4,11),(5472,4,12),(3273,5,5),(4907,5,6),(5807,5,7),(5731,5,8),(5085,5,9),(5662,5,10),(4964,5,11),(6294,5,12),(3317,6,6),(5620,6,7),(5672,6,8),(6602,6,9),(5505,6,10),(5821,6,11),(5629,6,12),(2833,7,7),(5708,7,8),(5550,7,9),(5689,7,10),(5679,7,11),(5649,7,12),(2846,8,8),(5734,8,9),(5699,8,10),(5573,8,11),(5821,8,12),(3182,9,9),(5483,9,10),(5959,9,11),(5607,9,12),(2963,10,10),(6080,10,11),(5232,10,12),(3234,11,11),(4750,11,12),(3326,12,12),(0xb6af3,13,35),(68270,13,63),(37252,25,62),(0xbd952,31,62),(0x279eb,32,54),(0xa6636,35,48),(0x100776,35,51),(0x2eaf2,35,54),(0xf9738,35,55),(0x90723,35,58),(0x8c21f,35,61),(2698,36,38),(0x4010b0,36,55),(0x23c56b,36,56),(0x203449,36,58),(0xb2a66,36,61),(0xf1981,36,65),(8240,38,54),(9888,38,63),(861,39,39),(28696,39,43),(76844,39,55),(70734,39,59),(54606,39,62),(34685,39,63),(9867,39,65),(31193,39,67),(1049,43,51),(0x61bde,43,58),(0x3a964,43,62),(41212,45,47),(0x4edbb,45,62),(0x35607,46,54),(0xa6ba7,47,48),(0x80f09,47,55),(0x93bc7,47,59),(0x22d01,47,63),(0x41f96,48,63),(0x4c78a,48,64),(56876,49,58),(0x949b4,49,63),(0x38e93,49,64),(16590,49,67),(0x107220,54,55),(0x6a106,54,56),(0x250b4,54,59),(0xb4363,54,61),(0x1fd3bc,54,62),(0xd8b2d,54,65),(0x217fb,55,64),(0x1258c0,56,62),(21500,56,63),(40690,57,57),(0x1b04a,57,59),(31815,57,61),(0x70555,57,62),(0x79dca,57,67),(0x6e999,58,58),(0xf0237,58,63),(0x2fc8e,60,65),(0x1bbd40,62,64),(84896,63,65),(0x5e60f,64,65),(0x37c8d,65,67)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(62151,![0,4,3,0,0,-1,0,-4,-2,1,-3,3,3]),(451,![23,-32,40,-3,-34,-15,0,5,-5,17,1,-12,1]),(766,![5,12,12,-22,-10,-6,-18,2,-3,-17,23,37,-40]),(94669,![0,2,-1,-4,-1,0,0,2,-1,2,0,-2,1]),(4635,![40,2,-37,11,7,-39,35,-2,-3,34,0,20,-18])]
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
theorem conclusion : AffineWireTree.Solves t595 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N595

namespace W113Vega13.C00.N596
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t596
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t596.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x284bca2edd26682adbc,0x1000100111200,[.raw 2 0x1fdf57f 31 0x12c020540143d2d3b0a38193705360a3105300a2d0127021b0216080e3c1b]⟩,⟨2,0x6e615c02799ff57574,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013c02]⟩,⟨2,0x741f24514788b5f80,0x1001010121110,[.raw 2 0x1f77757 36 0x1e14302de3e01af3d01af39048d3802de3702de2b10270926142101b41a07cf17013a02]⟩,⟨2,0x1fc6f88b92f1a5e1404,0x120101010001,[.raw 2 0x37dddfd 30 0x13a023243643e323d32371933192d042701260a1828160a0e320301e119]⟩,⟨2,0x87a686bf1f5630df12,0x1010010200111,[.raw 2 0x1df7fd5 8 0x135022204013002]⟩,⟨2,0xac1edff7d05e3f52c0,0x110112000110,[.raw 2 0x35d7fd7 6 0x13402014002]⟩,⟨2,0x971f80bef4993d8f1e,0x1001100110002,[.raw 2 0x1f5f5ff 12 0x1400136012f06013b020304]⟩,⟨2,0x5b3df87ce9f6c84ea8,0x101102111000,[.raw 2 0x375f57f 6 0x13002013502]⟩,⟨2,0x68c451b50b857d11b2,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020142020304]⟩,⟨2,0x8df190f880c4d8b80e,0x1110010001121,[.raw 2 0x15f7f5d 6 0x13902013f02]⟩,⟨2,0x19ac11139e8f414e0dc,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0xccfad5d178c3985fb0,0x1021010101110,[.raw 2 0x1f77757 30 0x3243643e323d32371933192d042701260a1828160a0e320301e119013a02]⟩,⟨2,0x3cb60e75a86bfb7468,0x1001001211001,[.raw 2 0x1f7dd7d 31 0x14002194303db4103c23e193b0293361934192e022a0829641e461b05ee17]⟩,⟨2,0x70ec327794e4f4aac4,0x1010012000111,[.raw 2 0x1df7fd5 6 0x13502013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t596.length) := [(0x1d9eb77984e459d403b4,3,36),(0x74cfd117268f409d62a,3,48),(0x4ce51c9c4ca86298d90,3,63),(0xc6a7afa0a07ffbc159a,3,64),(0x2fac3b1a53f2c06bf2,14,39),(0x1df96c21eede444914a,14,57),(0x2f3ccdd2f239c9d4506,14,64),(0xcdc36705a6a41e2cee,16,67),(0xf7d350cafd06ef82d4,17,67),(0x1a12f0f479d3208c1e8,18,67),(0x36a53e7c44b69c4cb3e,19,67),(0x8cb836d4c205fd11a6,20,67),(0xc51948f9a0157974b8,22,67),(0xf9c1753e4efaaeeaf8,23,62),(0x35d1c57f99cc139f5a4,24,35),(0x3ee08fd9f0f8792b16a,28,67),(0x1412c7746dbf06c7246,32,47),(0x225282d87a5ac2823d6,32,54),(0x33c80e22225819378a,35,38),(0xc72605f9147426dff6,35,39),(0xb5e30047535911b8c7e,35,51),(0x15ef931ae87a1d82fbc,36,38),(0xf17e4f6b2933b37723c,36,51),(0x634dda9285097192cac,36,56),(0x951fbc0e4dfa527a2,36,62),(0x3856a0483bd56e239d,38,54),(0xb2b41f293b692c3c6a,38,64),(0x6d23a429cf3eac323,39,39),(0xcfa60cbbbf4f88ffa,39,43),(0x165d43d18bb0156285e,39,55),(0x2e728e97ad50cd351c,39,57),(0xa4b2e27953cf9d6ce5,39,59),(0x5447ac326ddfc9608c,39,62),(0x332e9b57a31011046,39,63),(0xb6e4be86d75daa30c,39,64),(0x61811af7847a5c4086,39,65),(0x1dc24edcc86ab64ec6,39,66),(0x4f6c9f829bfe1d1d692,43,43),(0x12fa57e22fc4e0042065,43,44),(0x1325c5380221707dbfad,43,58),(0x8c9bdce07dab0ea0948,43,64),(0x450b861f0fdb7effa2d,44,44),(0x570ef8a7011753e6a70,44,62),(0x9100c77bce4569057b,44,63),(0x4189b31bb7b5bfa9c47,44,64),(0x13d7078615f87aebd7e,45,58),(0x85aef5bb30434cd1862,45,62),(0x19ed2ae1407ffc96c42,45,63),(0xffdc5a95296fa72ed3,46,54),(0xc0ec8098b9b26ca2d1a,47,55),(0xd14d619dd8c7be9476e,47,56),(0xb5bceeac89faff89b15,47,59),(0x68f1e1f7f945cf29d86,47,61),(0x434fa4d27f8a6224470,47,62),(0x7acb6f2e2b3adf0a45f,47,67),(0x5b59578b285f17a8d7d,49,55),(0x657ef1bba25cec13222,49,62),(0x178c92b482bc49fd0cf,50,67),(0x19ed2ae1407ffc96c42,51,66),(0x62058031f788fbdc42,53,53),(0xa421e51ecebe60e2f38,54,55),(0x7327c85eeeb8ca21785,54,59),(0x8a14473d70ed80ddd6d,55,58),(0xbc33e72ab250572e66,55,64),(0x184da865cd50044c7e9,55,67),(0x2a9656b078e4d82eff1,56,57),(0x6adc538bfd4561b5502,57,57),(0x696dbeeac8b948777cc,57,61),(0x3dd07bc45e96c3e59be,57,64),(0x3b7cbe645a045cf6efb,57,65),(0x4a25c2bcf12cdca755a,58,58),(0x6899cdfa40c1087e115,58,63),(0xd3a846c973f654c5364,61,64),(0x146d21bf9504a95318d,62,62),(0x14abb083733c73e306e,62,63),(0x42780c0c6e7a983777c,64,64),(0x59c4f0710830be7fb3,65,67),(0x3ec9ff48a0be82903ad,67,67)]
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
theorem conclusion : AffineWireTree.Solves t596 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N596

namespace W113Vega13.C00.N597
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t597
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t597.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x24762cbec09497b99dfdde4,0x1001200110001,[.raw 2 0x1f7f5fd 12 0x1400136012f060134020304]⟩,⟨2,0x19a0f93222f8185da16506e,0x1001001111002,[.raw 2 0x1f7d57f 21 0x1400219410a3923361435052f052e081f021a3211]⟩,⟨2,0x20ce10e6a15b65e4e8fbbec,0x100100121100,[.raw 2 0x37df75f 28 0x12b021e424b381e351933322e01280a1f0c1d0a150a141e0d019b17]⟩,⟨2,0x4e5be00390439411211db46,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x110cddbd1335ab0ab648720,0x200100110100,[.raw 2 0x3fdf5df 8 0x14102013c020304]⟩,⟨2,0x588d68f88edae9ee81ca20,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013c02]⟩,⟨2,0x21e1b5e4a5cf1213e5e5fd8,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013c02]⟩,⟨2,0x120a6ac3dd566aa50b64e8,0x1001020111000,[.raw 2 0x1f7f57f 28 0x14202029341029335042a0b29282102841f01961b2819280f088113]⟩,⟨2,0x25f2c8232244510306073fe,0x1001010121000,[.raw 2 0x1f7777f 24 0x1420237410535322f02295221021d141b1415140d01d213]⟩,⟨2,0x1866a093761736c60997af4,0x1001010121110,[.raw 2 0x1f77757 30 0x5a423741143e0a3d0a391e3814372334233304271221321a019b19013a02]⟩,⟨2,0x13098caa393d0abe8fd4b8,0x1010010200111,[.raw 2 0x1df7fd5 8 0x135022204013002]⟩,⟨2,0xea3b28c309eac23126d820,0x1000200110100,[.raw 2 0x1fff5df 26 0x12f0201af4201af4001af3604280b2701b41f6e1d281a03c211]⟩,⟨2,0x209612e249aab91c7fd6bec,0x1020010101110,[.raw 2 0x1ff7757 26 0x13e021942194001c83a019637193604280127321d3c0e02ac13]⟩,⟨2,0x1c837f06d5db7853ad2162e,0x1020110101100,[.raw 2 0x1fd775f 27 0xf4205400a3f0f3e0f3a0a3505320f2f192d012702161e17013d02]⟩,⟨2,0x32f39030c93b61125b0c660,0x1010010201110,[.raw 2 0x1df7f57 30 0x13e02018c41019640323a4b364b30022a0a1f061c1a1b1a19061201e617]⟩,⟨2,0x549ce9a4b82b18ee05d392c,0x120101010001,[.raw 2 0x37dddfd 30 0x13a0201af4203c23e02933d01af370b270426281a6e166e14460e07e815]⟩,⟨2,0xc31efb79663c50c37c2c8,0x1001010120110,[.raw 2 0x1f777d7 27 0xa420f41053f053e053805340533041a0214040e1415013a020304]⟩,⟨2,0x47e4a7be5dfeb1be49b240,0x1101110020,[.raw 2 0x3f5d5ff 6 0x13f02013902]⟩,⟨2,0x180f9ee9b595cf48968a148,0x101102111000,[.raw 2 0x375f57f 6 0x13002013502]⟩,⟨2,0x1369be4e8afe35f6c55b8f6,0x110011000112,[.raw 2 0x35f5fd7 6 0x13b02013202]⟩,⟨2,0x10b7f4f62d49fa1e6a0b9a2,0x1110010001121,[.raw 2 0x15f7f5d 6 0x13902013f02]⟩,⟨2,0xcc467955701655f2ef91b4,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,0x2306ddad775e26b589074a,0x1001021110010,[.raw 2 0x1f7d5f7 27 0x194219410f3f193e0a3d0a3a3238022706201019020d5017012d02]⟩,⟨2,0x21e44172f4d6656572a2c2,0x1001001121001,[.raw 2 0x1f7d77d 25 0x1400214420f4114390a3805361e34052f0f2e081d021a1e15]⟩,⟨2,0x34e1473e9829cc66565cbc,0x1101210010,[.raw 2 0x3f5ddf7 31 0x13f0201fa4005ee3903a92f05a32d082a1128072703260cc023140e099715]⟩,⟨2,0x10892b5adaac1066c04230,0x110110200110,[.raw 2 0x35d7fd7 21 0x3c41373e2336053401290c1e081b02155a11014002]⟩,⟨2,0x4d898661d26ea63861b99c,0x110112000110,[.raw 2 0x35d7fd7 6 0x13402014002]⟩,⟨2,0x95cf7791be3835049ffc60,0x1001021010011,[.raw 2 0x1f7ddf5 36 0x1380201964201af41323e643a32364b317d2e03902d01280e2701fa233222501e058a1b]⟩,⟨2,0x18cd95df4265e80af22786,0x1010012000111,[.raw 2 0x1df7fd5 6 0x13502013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t597.length) := [(0x19c43a509cf53ae64dcc970,3,40),(0x13d98c72f0b9c6e829c061a,13,64),(0x40dbb8f58439157f09bce0,14,14),(0x1a02173dca74eb760838f30,14,19),(0x57710b22454b369e14a5c2,14,42),(0x3b38cbfb3a37af591c46074,14,54),(0xc9468473af49e7dad91e5ee,14,57),(0xddc02e7b94e671eb299a32c,16,44),(0x11b5015d45890509b06bbe0,17,18),(0x13eddf414331a39e9727536,17,43),(0x523cb2ea1ccf80c33d557d2,17,64),(0x2a52422422613ce821c2478,17,65),(0x39dfee30cabf279c88ccf56,18,43),(0x372bc7130edbc1ce8119382,18,44),(0x4bdae7507ce8c98911a57ee,18,57),(0x8471d33bbca2b6d0f53f552,19,47),(0x9c4edf1c82166852810dac8,19,56),(0x10e9d1974e59b35c3a000a,19,57),(0x605039e9c1e363fbd96c8c4,20,62),(0x2a12d08a9c613df15f9d2,22,39),(0x5d2733b38856e455eafb6e8,23,66),(0x72f62fc912c86d7cb533dec,24,35),(0x32a15e1f62579cc24ce7de0,24,65),(0xa61b5708e24f54d0a033e,25,39),(0x2981fe067cc57c33a76719e,25,51),(0x621e36cdf318c7972769016,26,47),(0x3ba7f85fc555e83c6dc9b38,26,57),(0x99a68d824acdb6d66329ad2,26,66),(0xe17398996ee141c9c40418,28,65),(0x32b3427c9d155b9a5aa10e8,29,29),(0x21d190b4d88e58dae53ed88,29,65),(0x22627a2cce619eb9dc18836,30,47),(0x113546dbefe3f644b98c6a,31,38),(0x1677828ab4b1e3123be934,31,39),(0xaac88ac4baafb8a606e8ac,31,58),(0x345da399619d56341f4a39a,32,45),(0x1d5cf973004d07232eb74d0,32,50),(0x2f58c2fe2cbb4b6281146c6,32,58),(0x6ae5b94c048ef078fec9ee,33,47),(0xac938db795a4a557950300,33,65),(0xb00ff5d5cf30ce6d4e1d36,36,38),(0xa122a5ad7d6af336c8a3b5,38,43),(0xeda1a6ff9232d5b678f0fa,38,54),(0xb5e36909524ac425081348,38,63),(0x18d46464052a41cbf85f885,38,64),(0xefa700416b0c18f4957ed,39,39),(0x7a4780bddc63fab2d886c,39,42),(0xf96387cf87273039f5a96b,39,45),(0x4eb36426a7780ab64c4646,39,53),(0x235e26b86f54bec248cad3,39,55),(0x191b1f582990aba10338fc6,39,59),(0x1f544bc5c5323bf7cb60849,39,62),(0x101043eb568cfc8a25499d3,39,63),(0x126f021300aa6a7d54124ee,39,65),(0x10634fa8de6e01b43c59461,40,66),(0x1d959122c48f73703bfe95,41,63),(0x815d2e5c487a6365aee314,41,66),(0x2186bb5798164f304a175b,42,47),(0x12131d3e742cb694ada3e2,42,53),(0x200e7f1e139e7c4d0953390,42,55),(0xbda7be7e82b34a68828468,42,56),(0x10f2aed15f95b7cbeef92f0,42,66),(0x5edda1110ba6d5a88735448,57,57)]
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
theorem conclusion : AffineWireTree.Solves t597 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N597

namespace W113Vega13.C00.N598
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t598
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t598.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1af02,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013d020704]⟩,⟨2,0x30f81,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013c02]⟩,⟨2,35992,0x1001010121110,[.raw 2 0x1f77757 25 0x193e053d05391e3819370531192b0127061a060d2d15013a02]⟩,⟨2,13137,0x110012000111,[.raw 2 0x35f7fd5 10 0x13b0201410130012f06]⟩,⟨2,13377,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013d02]⟩,⟨2,0x23064,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1410130012f06013b02]⟩,⟨2,0x1f632,0x120101010001,[.raw 2 0x37dddfd 30 0x13a020a41553e0f3d0a394b3705360533143103271016040e100d018c19]⟩,⟨2,83894,0x1010010200111,[.raw 2 0x1df7fd5 8 0x135022204013002]⟩,⟨2,97,0x1021010101110,[.raw 2 0x1f77757 30 0xa41553e0f3d0a394b3705360533143103271016040e100d018c19013a02]⟩,⟨2,32136,0x2111011000011,[.raw 2 0x3575ff5 6 0x13c02012c02]⟩,⟨2,30628,0x1010010201110,[.raw 2 0x1df7f57 14 0x13e020140013b01360130012f0a]⟩,⟨2,73674,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,94945,0x110110200110,[.raw 2 0x35d7fd7 8 0x134022204014002]⟩,⟨2,39184,0x110112000110,[.raw 2 0x35d7fd7 6 0x13402014002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t598.length) := [(373,0,0),(1218,0,1),(1090,0,2),(898,0,3),(722,0,4),(981,0,5),(1013,0,6),(1146,0,7),(1077,0,8),(936,0,9),(1089,0,10),(992,0,11),(980,0,12),(829,1,1),(1032,1,2),(392,1,3),(1258,1,4),(679,1,5),(919,1,6),(1234,1,7),(919,1,8),(466,1,9),(867,1,10),(990,1,11),(714,1,12),(0x131e6d,1,62),(549,2,2),(886,2,3),(976,2,4),(877,2,5),(991,2,6),(1044,2,7),(949,2,8),(878,2,9),(933,2,10),(870,2,11),(802,2,12),(794,3,3),(824,3,4),(1075,3,5),(1073,3,6),(750,3,7),(1043,3,8),(1232,3,9),(1079,3,10),(1080,3,11),(1200,3,12),(0x31162e,3,47),(0x2f3bbd,3,48),(0x20b4c8,3,49),(0x4b2b3,3,64),(543,4,4),(1042,4,5),(899,4,6),(1040,4,7),(982,4,8),(862,4,9),(935,4,10),(1048,4,11),(1052,4,12),(570,5,5),(882,5,6),(808,5,7),(888,5,8),(1278,5,9),(954,5,10),(915,5,11),(1038,5,12),(563,6,6),(983,6,7),(1044,6,8),(901,6,9),(1040,6,10),(1035,6,11),(987,6,12),(543,7,7),(970,7,8),(748,7,9),(939,7,10),(942,7,11),(824,7,12),(479,8,8),(934,8,9),(974,8,10),(951,8,11),(966,8,12),(750,9,9),(997,9,10),(916,9,11),(1144,9,12),(502,10,10),(997,10,11),(1035,10,12),(540,11,11),(1092,11,12),(593,12,12),(0xd9467,13,35),(76602,13,65),(44120,18,43),(0x3061f,22,62),(0x5833d,24,35),(0x1c68e,24,47),(13182,25,62),(0xbe579,31,62),(44948,35,38),(80353,35,39),(0xdda22,35,44),(0x97bcf,35,51),(0x49116,35,65),(30441,36,38),(0x1216cc,36,43),(0xe4e7c,36,46),(0x2da638,36,55),(0xb877a,36,56),(0xcceb5,36,58),(0xe8e1c,36,61),(19455,38,54),(7698,38,63),(3735,38,64),(1562,39,39),(32138,39,43),(2046,39,44),(42587,39,47),(70299,39,55),(15450,39,56),(33378,39,59),(13086,39,62),(13009,42,43),(0xa7e65,43,50),(0x3a816,43,54),(0x62f59,43,58),(0x564fb,43,63),(67201,44,47),(0x42d56,44,48),(0x7da0c,44,49),(0x88f85,44,64),(0x2b8a1,45,54),(0x63249,45,55),(0x30c27,46,54),(0x3c11f,47,56),(0x11172d,47,62),(15030,48,63),(0x99850,48,65),(0x28696,49,49),(0x6e112,49,63),(0x80d40,49,64),(0x1e94d,49,65),(0x6251a,50,62),(0x2af3a,52,54),(0x6e21f,54,56),(0x1e723,54,58),(0x81878,54,59),(0x9d44c,54,61),(0x10e517,54,62),(0x25c31,56,63),(0x3f80f,57,57),(0x485f2,57,62),(0x21d96,58,58),(0x45659,58,63),(16499,62,64),(0x70956,62,65),(0x89c3d,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(681,![15,-17,37,-8,-34,1,10,8,10,6,-5,-36,-40]),(65533,![0,2,4,0,-2,-1,1,-3,-1,1,-2,2,2]),(363,![10,40,6,-35,18,-18,-1,15,-2,-34,-7,-1,-18]),(40186,![0,0,0,4,-2,-3,4,1,2,-4,2,2,0]),(624,![3,-1,5,40,-20,-35,35,8,20,-39,18,19,5]),(22021,![3,-1,-1,2,2,-2,1,2,0,0,-4,-4,4])]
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
theorem conclusion : AffineWireTree.Solves t598 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N598

namespace W113Vega13.C00.N599
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t599
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t599.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xbad6f8,0x1001010121110,[.raw 2 0x1f77757 25 0x193e143d05391e380a370531192b0127061a06182d15013a02]⟩,⟨2,0xc3f260b,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02013c013b013706]⟩,⟨2,0x27f492e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013d020704]⟩,⟨2,0x7fa48b1,0x1020010101110,[.raw 2 0x1ff7757 10 0x13e02013c013a013706]⟩,⟨2,0x7eed9f2,0x120101010001,[.raw 2 0x37dddfd 28 0x13a020a3f4b3e373d0a381937053605330a31032710181416018217]⟩,⟨2,0x3e9a0bd,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013c02]⟩,⟨2,0x6e1a4d0,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0x816c982,0x1010010200111,[.raw 2 0x1df7fd5 8 0x135022204013002]⟩,⟨2,0x92995c1,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,72699,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0x2ba061,0x1001011020011,[.raw 2 0x1f75ff5 28 0x13802193f193d322e462b012632221220121d08160a10080f01a517]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t599.length) := [(0x380d7,0,0),(0x70226,0,1),(0x703ab,0,2),(0x7052c,0,3),(0x702ec,0,4),(0x704bb,0,5),(0x7030b,0,6),(0x705e1,0,7),(0x70224,0,8),(0x70438,0,9),(0x702a4,0,10),(0x706c8,0,11),(0x708a1,0,12),(0x3816c,1,1),(0x6feaf,1,2),(0x7019c,1,3),(0x70896,1,4),(0x7057f,1,5),(0x707a9,1,6),(0x703ef,1,7),(0x705fe,1,8),(0x7098c,1,9),(0x6fe24,1,10),(0x70052,1,11),(0x7024b,1,12),(0x29071e1,1,39),(0x7499f75e,1,56),(0x1b9e0f21,1,62),(0xbe2282dd,1,63),(0x3829f,2,2),(0x706f3,2,3),(0x70517,2,4),(0x7037d,2,5),(0x6ff34,2,6),(0x705ca,2,7),(0x6ff1c,2,8),(0x70453,2,9),(0x700c1,2,10),(0x70975,2,11),(0x70c12,2,12),(0x38268,3,3),(0x701e0,3,4),(0x7034c,3,5),(0x6ffe1,3,6),(0x70569,3,7),(0x70179,3,8),(0x70192,3,9),(0x70564,3,10),(0x703ee,3,11),(0x70655,3,12),(0x7e3165d,3,39),(0x121ad379,3,45),(0x39c4a1f2,3,47),(0x83d019ae,3,48),(0xcbb874c9,3,49),(0x1f0570b7,3,52),(0x549d8544,3,55),(0xe6f3fdee,3,58),(0x35f5c82d,3,59),(0x47615549,3,63),(0x38052,4,4),(0x70307,4,5),(0x706e5,4,6),(0x702f7,4,7),(0x7085a,4,8),(0x70384,4,9),(0x7067e,4,10),(0x6feec,4,11),(0x6fd91,4,12),(0x381ea,5,5),(0x7040e,5,6),(0x700e5,5,7),(0x705a8,5,8),(0x702c7,5,9),(0x7073f,5,10),(0x7033d,5,11),(0x6fe59,5,12),(0x384f5,6,6),(0x70476,6,7),(0x70773,6,8),(0x70417,6,9),(0x700fd,6,10),(0x6fe6d,6,11),(0x70076,6,12),(0x38264,7,7),(0x70278,7,8),(0x70185,7,9),(0x7036d,7,10),(0x704af,7,11),(0x706dc,7,12),(0x380cf,8,8),(0x70644,8,9),(0x7004e,8,10),(0x70568,8,11),(0x705ae,8,12),(0x37f81,9,9),(0x706f0,9,10),(0x703f0,9,11),(0x6ff49,9,12),(0x380fe,10,10),(0x70872,10,11),(0x70761,10,12),(0x37e76,11,11),(0x6fe87,11,12),(0x38168,12,12),(0x1185f6b,18,43),(0xa98df35,22,63),(0x55976ff,25,43),(0xf265c18,25,61),(0xd33702a,25,62),(0x33624fe,25,63),(0x801b19,26,39),(0x1bdbf673,29,35),(0x8875cd,31,39),(0xfbd95f8,31,62),(0x1281313d,31,63),(0x42ee4a4,32,54),(0x56b55ab,35,39),(0x58f064c9,35,43),(0x2922b1e8,35,47),(0x1e7f03c8,35,52),(0x55b4eff,35,55),(0xb77ffa95,35,56),(0xa33d4070,35,62),(0x551fee79,35,63),(0xcbf5aa94,36,52),(0x6e064a90,36,55),(0x40199f05,36,56),(0x846bd48e,36,61),(0x142496cd,36,62),(0x479ecf,39,39),(0x2055359,39,43),(0x385f551,39,55),(0x1333a5d,39,56),(0x6ccfdae,39,59),(0xf99f57,40,43),(0x2b3ef8,42,62),(0x5a36596e,43,47),(0x120e331e,43,48),(0x4773499,43,49),(0x2b39f96c,43,50),(0x2ec29a4,43,51),(0x19524f30,43,58),(0x6c89102,44,47),(0x57434813,44,48),(0x17e4fcbb,44,63),(0x37ee46f8,47,56),(0x5dff7330,47,62),(0x355af459,50,52),(0x2a4ae792,50,55),(0x65ca4fb3,50,56),(0x8f0e72d7,50,62),(0x28643031,50,63),(0x6cf4981,52,54),(0x17c9bfe1,53,62),(0x30bfdaa3,54,55),(0xfddfb4c,54,56),(0x11af82ef,54,59),(0x122a4b94,54,61),(0x11684801,54,62),(0x191b8939,57,62),(0x1a71d7b9,57,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x19661,![15,-10,29,0,-24,-1,-13,-13,6,22,24,-37,-40]),(0xd3821,![5,40,40,-6,-3,-25,-11,-26,-5,4,2,10,-8]),(21531,![12,-36,34,25,-24,-8,-40,18,-21,-11,11,13,33]),(0x9449fb,![0,4,1,0,1,-2,2,-1,-1,-2,0,2,1]),(0x35ac5,![0,40,10,-4,5,-15,18,-14,-10,-18,-4,22,12]),(0x6494a,![10,17,23,-5,-25,-12,-11,1,30,-35,31,-24,-40]),(0x63be3,![17,40,20,-1,-13,-31,8,-21,6,-14,25,2,-21]),(0x7ab4e,![1,-25,2,1,-12,23,-31,-18,4,18,31,-6,-40]),(0x7af78,![6,-22,-14,40,5,-21,26,-18,31,20,-17,32,-17])]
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
theorem conclusion : AffineWireTree.Solves t599 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N599

namespace W113Vega13.C00.N600
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t600.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x17b287359047ed3eb0,0x100100121100,[.raw 2 0x37df75f 33 0x12b02323b0390384b364b3501963301fa2e0528042701260a1e1e16500d04a619]⟩,⟨2,0x1094b23310efdbc23c,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013c013b0137020308]⟩,⟨2,0xa3d5e9db711e1bdfc,0x1001210101110,[.raw 2 0x1f77757 27 0x193d05390a380f3705360127041d041a0216021314012317013a02]⟩,⟨2,0x2a1478ebc2e018ab90,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013c02]⟩,⟨2,0x19b0e4336db94963ee,0x2000110101100,[.raw 2 0x3fd775f 10 0x13d02013c0133012b06]⟩,⟨2,0x3cc001ee368f39257a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0x129e252959869f1430,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13d0133013006013b02]⟩,⟨2,0x4392167d4f8c67140,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,0xf7ac6ce8e48a668d0,0x101102111000,[.raw 2 0x375f57f 6 0x13002013502]⟩,⟨2,0x1d0e9f2c66d8834ffc,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x574b76daf99d41618,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0x1448d2ccb6763e018c,0x110201010001,[.raw 2 0x35fddfd 27 0x13a02193d05390a380f3705360127041d041a0216021314012317]⟩,⟨2,0x1edb7178ec5c23f0c8,0x1010010200111,[.raw 2 0x1df7fd5 8 0x135022204013002]⟩,⟨2,0x14181b26c08ff672,0x110012000111,[.raw 2 0x35f7fd5 10 0x13b02013d0133013006]⟩,⟨2,0x3d6f3b36b87b2879c,0x110201010011,[.raw 2 0x35fddf5 12 0x13a020104013d013c013706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t600.length) := [(0x2f34dccd8f1f6db3554,1,1),(0x1b3239f2d312be01a4,1,16),(0xc138b92a4dee158a0,1,25),(0x2a350e01021b4edfb4,1,30),(0x9b76f92c2e6b465b5a,1,46),(0x6974754fdfef82c5cc,3,18),(0xc6f8986473ce681d94,3,25),(0x8946b061fa313ce50c,3,33),(0x180b70bf25b65cc9c4,3,38),(0x7010db0bc34260622,3,40),(0x15317d4cb52a4df224,3,41),(0x85792793148db80604,13,35),(0x45031fbc68a418b36,14,39),(0xa4dab3d954b44fee60,15,35),(0xa1280c459416f503a0,15,61),(0x12512e8546825fa39a,16,51),(0x53191b390acd00c4e8,16,55),(0x64b8ec8850cd17eaf2,17,43),(0x8731d958eadeba590,18,43),(0x468917971d52cadfee,18,51),(0x6af8a8fdd7565e118,19,43),(0x9611d599a826029974,20,35),(0x52025de6f343374dce,20,61),(0x8cb0e6b70aa8c2388,21,61),(0x7bafc7bc4ee96a5d00,22,35),(0x40ea607707af0a9a2e,22,46),(0x126a625af569e2cef6,22,53),(0x87afa464d3ac331ec,22,55),(0x2f88d1fc510a0d99b8,23,43),(0x43c535c998bf8bb888,24,35),(0x2a046d19d48dd844e4,24,43),(0xedabf70560e350cfa,24,61),(0x77041af11547073346,25,44),(0x9348ef5d548be7ad2,26,44),(0x3fb96894c0d2846122,26,51),(0x53063fac361479cfb8,27,35),(0x32ce5ae258d9b9972,27,61),(0xfce7bb966e9aba204,29,29),(0x1106a3cb6f483f5308,29,31),(0x13b4a2c026e5c0ccfc2,29,46),(0x2aad217627be66ccb8,29,55),(0xf338d1aa082a10060a,29,59),(0x41b1b4d6c5def871a4,30,61),(0x9c23ea959098e2684,31,31),(0x9323f3838ee99f5230,31,35),(0x8269fb59e130fedc8,31,53),(0x22383069a40889fda0,31,55),(0xa7e0b892d86fc6aaae,31,61),(0x2f0bafee8afd6023fc,33,61),(0x1ae5b05c3b5065e47e,35,38),(0x1150cc07f3c49defc,35,40),(0xdfca10b852303ece0,35,41),(0xa0155d750bf4d86ca,38,61),(0x5cf68ef025699a3d,39,39),(0x1cc2bb4f931a80c5e,39,43),(0xbebb7ade62c29a08,39,47),(0x5a39bda233a6fa1ef,39,51),(0xd7b0e5bc407d57965,39,55),(0x17973f80434f1ca78b,39,56),(0x28eb716321840f535,39,57),(0x482038da86d9e0da4,39,59),(0x6905496015abdfa3e,42,55),(0x3f530920c2b522940b,43,48),(0x3a0a3678bc68d4ec53,43,56),(0x4092301720b1f37889,44,44),(0x3af203904d141ce982,45,55),(0x82655ee5622e534898,46,50),(0xe840e57e10123522df,46,61),(0xc1e181400240bab1,48,48),(0x20b616faba2de833dc0,49,56),(0x59018c9902da7dfbec,50,56),(0xcf1213a7ed8c6ca478,53,59),(0x12246639dcb5bbf5fe,54,55),(0x6eae0fea9dad724d6,55,57),(0x1ceb99bfd00d8785e,56,56),(0x45458dd33c40d4713d,56,57),(0x122220bf3f687e1fe7f,57,57)]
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
theorem conclusion : AffineWireTree.Solves t600 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N600

namespace W113Vega13.C00.N601
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t601
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t601.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xe5937931ff6f2c9b394da50,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020904]⟩,⟨2,0xd40e0b7f326d9e38757b4e0,0x100100121100,[.raw 2 0x37df75f 31 0x12b0201c838323632354b337d2e02280227012632230a1f0a16280d029319]⟩,⟨2,0x27f9a8e128be6fcd71457cc,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013b01360135022302060a]⟩,⟨2,0x151cc8385e882e448c01cdbe,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x100ab5e5bc09658bf7216826,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201360206020306]⟩,⟨2,0xb4d278df656745474b16b82,0x2001100111000,[.raw 2 0x3f5f57f 8 0x13b020135020b04]⟩,⟨2,0x145839d848447c6306048f1c,0x1001200111000,[.raw 2 0x1f7f57f 27 0x13b02053a05360a3532342d2d0a2b022a1221041f021b14197317]⟩,⟨2,0x89668d5a75059bb77d4c0ae,0x1001100211000,[.raw 2 0x1f5fd7f 30 0x13b02053a05360a3532342d2d0a2b022a01e6231221041f021b14197319]⟩,⟨2,0x9ff1e363bb5151e6f026f34,0x1001010121110,[.raw 2 0x1f77757 16 0x13b013901380137013402230c013a02]⟩,⟨2,0x515864261611b0d5093b944,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0x953532d9986255c93d80830,0x110120101100,[.raw 2 0x35df75f 12 0x13b0134012d022308013802]⟩,⟨2,0x65a5be58f84643beb0c2b1e,0x101102111000,[.raw 2 0x375f57f 6 0x13002013502]⟩,⟨2,0xd729ebcd9fa3314065d992,0x110121000110,[.raw 2 0x35ddfd7 8 0x134020131020304]⟩,⟨2,0x5052962484d16f5263895fc,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0x13779ad6b4c88066d145416,0x1001201111000,[.raw 2 0x1f7d57f 12 0x13b02060401360135012b06]⟩,⟨2,0x7da27214e3f744de49ae4e,0x1011011000211,[.raw 2 0x1d75ff5 8 0x135020904012b02]⟩,⟨2,0xd20c93a4db5ce6ddc0d7f30,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,0x38a39ca463d3f66181c9300,0x10100121100,[.raw 2 0x3ddf75f 8 0x12e020138020b04]⟩,⟨2,0x105dd466a98f17e50418cb16,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x13802013b0134012d022308]⟩,⟨2,0x16a917cd49588ce969354a,0x1011211000011,[.raw 2 0x1d75ff5 12 0x13b01360135020608012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t601.length) := [(0x7d4771bd643ffe71f204736,3,41),(0x4ecdf39f9385d8e4520a540,3,42),(0x6c36a2d12af6ab095f580ec,13,29),(0x627e179485fa734cfecee20,13,35),(0xc90ca7ecc15b1be5e37418c,13,57),(0x442bf1861548d04f2f742a4,14,14),(0x7fad85d941196ba80245bd0,14,29),(0xbe82642aed312a6f76ef2,14,43),(0xab9de9bd5ae8c9eb9925494,15,57),(0x363cfe903e121cfc7175222c,15,59),(0x89b8901121fe1833199d612,16,53),(0x15e43e54a68a4f4f2ed21bfa,16,55),(0x225667e72784664e180fae16,17,43),(0x38d688916f01bf24a5069c9e,17,57),(0x266f7be0a70f50ce2f5bdb4,18,32),(0x82f0f87c9993b1f3face494,18,43),(0x2b0f0ef05e1c0a89038b00fc,18,56),(0x15d9409e640f5d5efc8d3fc,18,58),(0xdeac98143a3c86a9adf0f1e,19,46),(0x102ede348a252d2c7ec3ce3a,19,51),(0x87b8b0eb0f7349f1fc5ac714,20,35),(0xbee5ef990bfdfb304a5ee5e,22,47),(0x214a8e09618346a80199912,22,53),(0x1fddd19a4c861a8e94387a4c,24,35),(0x11d1738d3f055cf08e5961b4,24,54),(0xe2e84281d7e40b8573c37d0,25,25),(0x91848b020b159e7fcfd4c2c,25,46),(0x1f38c7151e75df5dbf9925e,25,55),(0x164b4c49ae19bb4b2ab9179e,25,56),(0x971ef2aacdb43b0c50d5ce2,26,49),(0x2dafcde1d71d0f6d8575a11a,26,59),(0x1f862a5d874ef46b8250a38,27,35),(0x103c7a7194cb13a1ee39a774,28,56),(0x4c42c0e3be09c1fda33abe8,29,29),(0x11bc48f7464a12bce8b42b88,29,32),(0x22af05db0fd755bd1855906,29,39),(0x2e3bee2089eced1e4aec6fcc,30,31),(0x13a3547b02add4fb5b2a8db8,31,45),(0x3cc1fcfc9805108cfe267ab0,31,46),(0x5c0fee790b46c4453faf082,32,51),(0x58124a1175bad74f764a6670,33,35),(0x8f5d62431b822612b365024,33,43),(0x1108f09a5a91936aa3600f7c,33,44),(0xf2127a6dad2d9848cd81d5a,33,47),(0xdc312d9c6747a62e838a7da,33,58),(0x1cd8f31c6fc6040da876ae4a,33,59),(0x136f657ad73a8223dbe94b70,35,38),(0x8ec67f0c0a1f0480121cf16,35,39),(0xb022afefc5dea115fb1d5d8e,35,56),(0x2a3f0775c352ec9f7c85f52,36,38),(0x5b2d336309068ce17843fc,38,47),(0x2243bdec0132ae7d29909a,38,54),(0x9a617afe27e9865bac46eaf,38,59),(0x30c148161849e04aadb13f,39,39),(0x663bc334e8b335fd4e13292,39,47),(0x24e87dfff243970a33af6e6,39,52),(0x5e357ae51bc38ffa71a70ac,39,53),(0x203e206a54245cd22dbf66d,39,54),(0x205c43bfb7331e9a3d2da77,39,55),(0xc3ae6b4f6f582a054003c5,40,45),(0x1fb48558f5b69a0c3f5edeb,40,56),(0x4b6f476c6a384465b065958,40,58),(0x4884c1e4ae4162105e6add6,40,59),(0xe9fd9c14966b6793c9ef0b,41,55),(0xaa1ab61252782d571e9b0,42,52),(0x7322c1da86a47470c563e7c,42,55),(0x2b0658a26ff1cca3aad41757,44,44),(0x2384db31b3a608599858aea4,45,45),(0x6be2abfe2c22d483e2e8a4c7,46,50),(0x2739b0d006422f32d26332fc,51,51),(0x254e40564c55ab111465a00f,52,54),(0x861a8e87a51d8bdbfba9676c,57,57)]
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
theorem conclusion : AffineWireTree.Solves t601 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N601

namespace W113Vega13.C00.N605
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t605
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t605.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,42633,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020904]⟩,⟨2,48512,0x100100121100,[.raw 2 0x37df75f 29 0x12b02323c01c83832367d334b2e0228032632231e1f0a16140d029317]⟩,⟨2,5276,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201360206020306]⟩,⟨2,0x48e0b,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020136020604]⟩,⟨2,0x2ac22,0x110120101100,[.raw 2 0x35df75f 10 0x13c0130012d06013802]⟩,⟨2,42904,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,26626,0x1020010100110,[.raw 2 0x1ff77d7 10 0x13c0201330130012d06]⟩,⟨2,69470,0x1010010200110,[.raw 2 0x1df7fd7 19 0x13c020537053105300a23041f021d04120f0f]⟩,⟨2,43265,0x1001201111000,[.raw 2 0x1f7d57f 14 0x13d013801300601360135012b06]⟩,⟨2,0x27be6,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,35961,0x110210000111,[.raw 2 0x35f7fd5 14 0x1360135012b06013d0138013006]⟩,⟨2,8133,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13802013c0130012d06]⟩,⟨2,40784,0x1010012000111,[.raw 2 0x1df7fd5 6 0x13502013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t605.length) := [(2196,0,0),(3453,0,1),(3557,0,2),(4503,0,3),(4699,0,4),(3796,0,5),(3969,0,6),(3716,0,7),(3969,0,8),(3724,0,9),(3612,0,10),(3350,0,11),(4408,0,12),(2333,1,1),(4344,1,2),(3236,1,3),(2816,1,4),(4421,1,5),(3546,1,6),(4609,1,7),(3814,1,8),(4333,1,9),(4003,1,10),(3815,1,11),(3133,1,12),(2642,2,2),(3357,2,3),(2624,2,4),(3173,2,5),(4644,2,6),(3773,2,7),(3852,2,8),(3749,2,9),(4149,2,10),(5575,2,11),(3777,2,12),(2424,3,3),(4961,3,4),(3470,3,5),(4572,3,6),(3252,3,7),(4289,3,8),(3573,3,9),(3824,3,10),(0x459dfe,3,11),(4452,3,12),(0xa5dee,3,14),(4309,3,15),(0x5abeb6,3,34),(44864,3,38),(28870,3,42),(0x4f4be,3,47),(69731,3,51),(26775,3,54),(87289,3,60),(3050,4,4),(3901,4,5),(3532,4,6),(3323,4,7),(3856,4,8),(3545,4,9),(3503,4,10),(3189,4,11),(5029,4,12),(2029,5,5),(3759,5,6),(4106,5,7),(4001,5,8),(4134,5,9),(4660,5,10),(4406,5,11),(2884,5,12),(2324,6,6),(3715,6,7),(4290,6,8),(3773,6,9),(3441,6,10),(2857,6,11),(4557,6,12),(2157,7,7),(3925,7,8),(4186,7,9),(4426,7,10),(4312,7,11),(2854,7,12),(2110,8,8),(3983,8,9),(3829,8,10),(2945,8,11),(3933,8,12),(2057,9,9),(4234,9,10),(3974,9,11),(3276,9,12),(1755,10,10),(2836,10,11),(4020,10,12),(19187,10,58),(2271,11,11),(5232,11,12),(2377,12,12),(0x1ca7b,13,58),(0x30bcd,14,61),(0x272b2,16,58),(0x21b58,18,43),(0x246bb,18,45),(0x3c319,18,52),(0x5ea0f,18,55),(0x2a000,23,58),(0x573e3,25,43),(95973,25,55),(53254,29,45),(0x1b74b,29,59),(6726,31,31),(1110,31,39),(0x23064,31,45),(0x50d0d,31,52),(0x1e099,31,58),(0x3a66c,32,54),(70037,32,61),(0x3137c,33,58),(0x62227,35,44),(0x8a33c,35,45),(0x248eb0,35,52),(0x97f37,35,55),(0x4f7bda,35,56),(0x2e4bef,35,61),(0xbb0fd,36,45),(0xf178d,36,52),(0x27876,36,55),(23039,38,61),(54210,39,55),(26189,39,61),(4147,40,58),(0x64327,43,49),(0x2122b,43,57),(0x23834a,43,61),(0xb9584,45,54),(0x2e234,45,58),(0x95b7e,46,54),(0xec9b2,47,61),(0x37c4a,48,60),(0x96a25,49,56),(0x53df4,50,58),(0x87eef,51,54),(0x3939d,51,56),(0x1a688,51,59),(0x7f218,52,54),(0xf20fc,53,54),(0xcdda0,53,58),(0xaf54f,53,61),(0x10715a,54,55),(2638,55,59),(0x7facb,56,56),(0x15311f,56,60),(0x171c0a,56,61),(92250,57,58),(0xae7a1,57,61),(90087,58,59),(0x1ae7a,58,61),(0xd34fb,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(73704,![1,-2,0,0,-2,1,2,2,0,1,1,-4,-4]),(2032,![22,-28,-20,40,38,-17,27,-25,16,-13,-5,-31,23]),(621,![10,12,-21,-3,2,-29,31,-14,15,-6,36,40,-39]),(810,![2,-18,23,1,13,-12,-7,-14,-16,-12,-18,33,40]),(1957,![8,-10,-35,2,40,17,-32,2,-11,3,-4,-12,7]),(873,![40,19,-7,0,-3,-33,-5,30,-18,8,1,10,-1]),(18043,![1,0,-1,4,-1,-1,0,-2,0,1,3,-2,3])]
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
theorem conclusion : AffineWireTree.Solves t605 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N605

namespace W113Vega13.C00.N607
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t607
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t607.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4a085,0x1000100121100,[.raw 2 0x1fdf75f 30 0x12c027d3d0f3c0a351e333c2e282d0128022732230e1d0416120d018719]⟩,⟨2,20495,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c02013e0136013406]⟩,⟨2,0x2c25e,0x1001010101210,[.raw 2 0x1f77777 21 0x13a02053e053d05350a2f0a2d0420041d020e0f11]⟩,⟨2,0x1c6f8,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,3731,0x1010010200111,[.raw 2 0x1df7fd5 8 0x13c020004013002]⟩,⟨2,83022,0x110120101100,[.raw 2 0x35df75f 10 0x13c0130012d06013802]⟩,⟨2,51672,0x101102111000,[.raw 2 0x375f57f 6 0x13002013502]⟩,⟨2,35550,0x1020010100110,[.raw 2 0x1ff77d7 10 0x13c0201330130012d06]⟩,⟨2,53272,0x121101011001,[.raw 2 0x375dd7d 10 0x1330130012d06013c02]⟩,⟨2,8827,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13802013c0130012d06]⟩,⟨2,93673,0x110112000110,[.raw 2 0x35d7fd7 6 0x13402013e02]⟩,⟨2,35300,0x111011020011,[.raw 2 0x3575ff5 30 0x7d3d0f3c0a351e333c2e282d0128022732230e1d0416120d018719012c02]⟩,⟨2,13920,0x1011011000211,[.raw 2 0x1d75ff5 29 0x53e053d05381437233514330a310a2d0127041b0216060e3719012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t607.length) := [(2131,0,0),(2249,0,1),(3175,0,2),(5117,0,3),(4893,0,4),(4530,0,5),(2051,0,6),(3746,0,7),(3141,0,8),(4503,0,9),(3333,0,10),(2332,0,11),(3856,0,12),(1538,1,1),(3378,1,2),(3238,1,3),(3386,1,4),(4357,1,5),(3878,1,6),(4211,1,7),(4460,1,8),(3430,1,9),(3994,1,10),(3865,1,11),(3527,1,12),(818,2,2),(3766,2,3),(5322,2,4),(3417,2,5),(3346,2,6),(3771,2,7),(3496,2,8),(3234,2,9),(5506,2,10),(4615,2,11),(3421,2,12),(2111,3,3),(4051,3,4),(3158,3,5),(3662,3,6),(2831,3,7),(3541,3,8),(3928,3,9),(3394,3,10),(3199,3,11),(3295,3,12),(0x8d06b,3,14),(0x21e0e,3,32),(28986,3,38),(0x88fbc,3,48),(0x7a470,3,61),(1304,4,4),(3879,4,5),(3350,4,6),(3123,4,7),(3536,4,8),(4558,4,9),(2048,4,10),(2283,4,11),(3753,4,12),(1324,5,5),(4507,5,6),(3314,5,7),(3861,5,8),(3025,5,9),(3603,5,10),(3978,5,11),(3002,5,12),(1295,6,6),(4605,6,7),(2994,6,8),(4292,6,9),(4380,6,10),(3993,6,11),(4523,6,12),(2004,7,7),(4529,7,8),(3129,7,9),(2985,7,10),(3470,7,11),(2740,7,12),(1568,8,8),(4028,8,9),(3514,8,10),(3445,8,11),(3693,8,12),(1356,9,9),(3502,9,10),(3807,9,11),(3095,9,12),(1476,10,10),(4253,10,11),(4729,10,12),(2176,11,11),(4714,11,12),(1976,12,12),(0x3698a,14,36),(0x29595,14,44),(0x8e69f,14,60),(0x2300a,16,45),(30986,22,45),(3897,29,60),(78911,30,45),(0x43c98,31,45),(0x2f0c7,31,47),(0xc11f6,32,36),(0x3f924,32,54),(98143,35,39),(54945,35,40),(0x21c555,35,44),(0xb53af,35,47),(0x50b97,35,51),(0xf2229,35,59),(72768,36,38),(0x14d393,36,45),(0x166beb,36,51),(0x946e7,36,53),(0x15d7a0,36,55),(28157,38,54),(4839,38,58),(46165,38,62),(13803,39,43),(11191,39,45),(46626,39,53),(73211,39,55),(13426,39,58),(14457,39,61),(1102,40,43),(9857,40,55),(1820,42,45),(0xb3990,43,45),(0x1ac308,43,47),(0x855fd,43,62),(0x57f10,44,45),(82511,45,45),(0x6aafc,45,58),(0xaa6f7,45,60),(0x6c970,45,62),(0x218eb,46,49),(86594,46,54),(0x1eef5,46,62),(0xe9f3f,47,53),(0xfa95a,47,55),(0xd1e51,47,58),(0x66e37,48,60),(0xa81b4,49,51),(0x18dea,50,61),(1146,51,57),(0x2e6d1,51,58),(0x866a5,51,62),(19698,52,62),(0x34b3e,53,54),(0x4b4cd,53,62),(0xd595e,54,61),(0xa4fbd,55,62),(0xd1d90,56,60),(45045,57,62),(98763,60,62),(0x10c6bd,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(206,![10,3,17,-3,-24,4,13,2,16,8,-6,-40,-24]),(318,![14,10,40,3,-24,-11,12,-28,-9,-3,-28,23,23]),(126,![18,-19,5,40,17,10,-30,-11,-17,25,-14,-20,5]),(531,![7,7,-28,-9,14,5,-13,36,15,9,-13,-35,-40]),(454,![19,12,-16,17,40,-16,-14,6,-27,-23,-2,9,12]),(552,![14,-6,-14,-23,10,-22,40,-13,31,-38,7,19,-23]),(409,![14,8,40,-7,-32,-6,20,-10,4,-3,-23,-17,4]),(1038,![7,7,-6,-17,-14,10,-34,35,1,40,-13,-29,-20]),(1616,![40,-12,-3,11,23,-7,-8,-8,-13,-4,-10,-18,6]),(343,![24,40,-19,-25,1,-33,17,2,-2,-5,15,6,-24])]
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
theorem conclusion : AffineWireTree.Solves t607 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N607

namespace W113Vega13.C00.N609
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t609
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t609.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1bec6adfadc20b381bc5b4,0x110010001211,[.raw 2 0x35f7f75 38 0x13f02643804a63704a63502f73308cc300a942f0b270426501b6e1750150a1101fa0e0bdc1b]⟩,⟨2,0x726623e0b8ea981eb54a0,0x1010012000111,[.raw 2 0x1df7fd5 6 0x13502013002]⟩,⟨2,0x5e5285f528611f29e79a2,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020904]⟩,⟨2,0x7ad2b28846891bb185c4e,0x100100121100,[.raw 2 0x37df75f 37 0x12b02323f02933d323c02f738193601fa35193402f73302932e0d2802266414500d079d1b]⟩,⟨2,0x10f62f5dc39df5a51b0cca,0x1000100121100,[.raw 2 0x1fdf75f 30 0x12c027d3f02c53d323c323301962e052803270226321d1e15280d039017]⟩,⟨2,0xcbff3620e514dcc66f76,0x101102111000,[.raw 2 0x375f57f 6 0x13002013502]⟩,⟨2,0x886e77029d0f34137d672,0x1010010200110,[.raw 2 0x1df7fd7 21 0x13c0205370530052d0a23021f021d021904120f11]⟩,⟨2,0xb71f7be874012677ff5d4,0x1020010100110,[.raw 2 0x1ff77d7 10 0x13c0201330130012d06]⟩,⟨2,0x95b38cb7dee28cd6f689e,0x110120101100,[.raw 2 0x35df75f 10 0x13c0130012d06013802]⟩,⟨2,0xb8f99644c26c8a348e294,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x8a49041a8deb7e2e1b900,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,0x4e41ff9a1f6372e245720,0x121101011001,[.raw 2 0x375dd7d 10 0x1330130012d06013c02]⟩,⟨2,0x2fe7518686b0fa78863b4,0x110101021110,[.raw 2 0x35ddf57 14 0x13f013401330130012c0a013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t609.length) := [(0x17f5ee114aff2154fefbe2,3,38),(0x1a40166654303ea4f176f4,13,51),(0x20a74e3ba8db6c2e128ac,14,39),(0x1c63babfa275106504ec8c,14,44),(0x2addaf2118b59abac2550,14,58),(0x6d2581ca4edeb1b03c208,15,58),(0x20d67fd9148d1ea7b5506,16,47),(0x58bfc210ed911fd0f2f4e,16,58),(0x2fef39da063f1ce3f0f47e,17,47),(0x78c7fa91315a74b1e6e50,17,58),(0x68f15414ebd678f754920,17,63),(0x6c8d5204fe148692db5e,18,39),(0x440deba932bd6be938727e,18,63),(0x2fad53cb6880417cdaa00,19,47),(0x132e38b51ea8a448b40806,19,51),(0x50a09dad85517fbf0254c,19,62),(0x62b3d320f90ebb594eada,20,55),(0x25c58162f2161b9f82d894,20,60),(0x113dab1529fd7ca74a54c,21,59),(0x124e19ca0275d428d3512c,22,53),(0x693f66930bd35f0368978,22,56),(0x3a4c45f71fdbf63db47e8e,22,62),(0x2c0da23987676a2e5f180,23,46),(0xa3f22f716b81be6de83be,23,49),(0x13ac124d9ec634312c7678,23,53),(0x9eb4e8ed7c8f0a3c216f2,23,54),(0x5dc676b3378749910c3c2,23,55),(0xa181523166217cb8fa060,23,59),(0x12c03f7961c55491a45360,24,35),(0x1048fcc793382ee0d12c32,24,60),(0x180c5bc849729ccb21552c,25,47),(0x960565520a18aa228f61e,25,49),(0x1b61d50a39afb5f5ea261c,25,59),(0x85c62f3cbdf8f06e4cb80,25,60),(0x102e8aff33e03ae88768ba,26,51),(0x6d2581ca4edeb1b03c208,26,58),(0x100f255bb5ad1d74cf5f82,28,62),(0x896c6788e8b3db4e961c,29,29),(0x1631a83ceee3d789f5c46,29,38),(0x1825565388ad0130696ec,29,48),(0x1bfda297cd6188ea06d4c,29,61),(0x1605531a9dfcd4d7f00260,29,62),(0x55419d9abc73c741bd166,30,62),(0x57c40cfb882bc2b35c52,31,39),(0x124cbe6468c8c61eb3f0c8,31,45),(0x2a977e3ff051107d96047a,31,62),(0x6b5ec886550e066a45924,33,62),(0x46596caf92daffe79d60,35,39),(0x25dca67b78d076c640cea,38,50),(0x7f9679007a422bb4f07,39,39),(0x32e0de9d86dbad8448db3,39,43),(0x85b934825ec3d00aea6df,39,47),(0xdbf36004b808e22174ac9,39,48),(0xa367da0490ce089211b0f,39,53),(0x18a47c8956dd517ffd823,39,55),(0x1c2258e9046d6203e7075,39,58),(0x55226e5950fae9e38e00,40,53),(0x29a65c04a4411cb63ee20,40,55),(0xe156d12552bd75c77289,41,51),(0x1d99e141c0737815f061d,42,56),(0x297e6431daea61f3188cd,42,62),(0x83b3760502f820d659d63,43,44),(0xcf374e2b6afc98ef34171c,43,47),(0x4fae2bb166903319c1e184,43,51),(0x15ef5b89ee744a169bfc1e,44,63),(0x25deb78803a8eb720f1399,46,54),(0x33d1330d44d9bea91d8609,46,55),(0x4d987caeb6d0d485a00cab,46,59),(0x6204c3942f3c4fc9bdeb27,47,57),(0x15f63151c94ec592904cd8,49,59),(0x5dc7e18328b675996a9438,50,61),(0x12631931c8e186b61c9f33,51,61),(0x78d9a8c703609ca6f2f1c,51,63),(0x706a1bb1a36d5dc00324f7,53,60),(0x220b1c7c28738f70a187c,54,55),(0x211ecabe49b105f818cf15,55,55),(0x1c73b81231339d7bddf617,57,57),(0x36f7fe91c37e56b0e5b9fd,57,63),(0x2d00041bb319e38c06caa,59,60)]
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
theorem conclusion : AffineWireTree.Solves t609 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N609

namespace W113Vega13.C00.N610
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t610
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t610.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x67c127f34ee349dea7ce,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020904]⟩,⟨2,0x37ad4d1ef09ca15f7f92,0x100100121100,[.raw 2 0x37df75f 29 0x12b02323d01963819364b354b337d2e032802270a160a14280d029317]⟩,⟨2,0xcf5366c8149dd0b598c8,0x1000100121100,[.raw 2 0x1fdf75f 35 0x12c0203a93d4b3c7d3301c82e7d2d042806270196230a1f281d0a160a0e320d03c21b]⟩,⟨2,0x50001703e9cd359bc36,0x1010010200111,[.raw 2 0x1df7fd5 8 0x13c020004013002]⟩,⟨2,0x163f6905d26a9436e66e,0x110210000111,[.raw 2 0x35f7fd5 12 0x1360135012b06013f020304]⟩,⟨2,0x347fb9e354de2a38be4c,0x1001201111000,[.raw 2 0x1f7d57f 12 0x13f02030401360135012b06]⟩,⟨2,0x406759d3dd4f20c6646,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201360135013006]⟩,⟨2,0xdbd370a6eae1dcf516da,0x2110010001111,[.raw 2 0x35f7f55 6 0x13902013f02]⟩,⟨2,0x40d55aec83f2191d6e4,0x101102111000,[.raw 2 0x375f57f 6 0x13002013502]⟩,⟨2,0xe90a47b0240cc287ecf2,0x1020010100110,[.raw 2 0x1ff77d7 10 0x13c0201330130012d06]⟩,⟨2,0xd8481ab920f67f8c0908,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x24eeae52c5a63cb9ee2e,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,0x16d48e24a290edb2e350,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,0xf4ade09b6552a1b4c60,0x121101011001,[.raw 2 0x375dd7d 10 0x1330130012d06013c02]⟩,⟨2,0x186f98675bc10c62a8d0,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13802013c0130012d06]⟩,⟨2,0xddd7c39bd25cf87a1fc,0x1010012000111,[.raw 2 0x1df7fd5 6 0x13502013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t610.length) := [(0x9bf8f7457ac6bd638b86,3,38),(0x8813a332dbbc0d650bc8,13,35),(0x61b7473f1a351edee8c6,13,43),(0x5d936bdffe52d3880598,14,47),(0x7f073b7699a575319f7e,16,62),(0x64d76fb85fc1a8f96900,17,47),(0x928788b08ca3995cea5a,17,58),(0xe3e86dba4b643fb1d27e,18,58),(0x181709af03d8ee334c6ae,18,62),(0x2243f370f2b361cc584,19,51),(0x141c837cbb95b124c204a,22,60),(0x1740e1386b9de43ffdd38,22,62),(0x674aff2324c92107088a,25,49),(0x5edb8c3821e33328a67c,25,51),(0xa27fb3a34e8c0a9a1e02,25,56),(0x6ae2e251c1cf8bdd54b6,25,59),(0x1c1dd28348186f697a7ba,25,60),(0x5ef52c1d5e3b16ffd4b0,28,62),(0x9db06d73a82f6d8f7d8,29,38),(0x149a1ee067fc63069111a,29,51),(0x126921c7e3a8f3c6961da,30,62),(0x1954c8cf615ea97ff88b0,31,45),(0x8fd23cd5969f828747c2,31,62),(0x21ea4728b5c094368be86,31,63),(0x10530648cf529d925fff6,32,58),(0x2dc4fca8983ea493a11c,34,51),(0x3e5de36ac59f02884ffe,35,38),(0x1495419d2426449d820a,35,39),(0x39686c9d9301e54a3140,35,40),(0xa8361265216f5a4d21b72,35,44),(0x51e97c0e235edad1308b0,35,57),(0x83fd47d4d3401d3d3140,36,49),(0x22353edea88239318e652,36,53),(0x53dfbf254447dc70fd9,38,43),(0x2a9646fa0f0bb3218921,38,50),(0x18d554b3748b39d1c2b4,38,58),(0x251f0489cb20de322c58,39,43),(0x5dc3e82f54df22cda4ad,39,53),(0x2c95cc52b97e622e1e10,39,55),(0x2ef4ec2ff49cb0d129c2,39,58),(0xb9fe2befcfda81ba1ce,40,62),(0x31a0b12b7f87161184c,41,62),(0x1e080a3f3e489fc4502a,42,58),(0x1178331229cdf0a5e84f,42,62),(0xd152146bca836c493b18,43,43),(0x6de44ee1b843715dc7144,43,47),(0x5e5c67dc0ae0db7973dbd,43,51),(0x143871854c73df9546af0,43,57),(0x2bccc4222d7852f000ed4,45,46),(0xa6c2bdabaa9dfad9a9a2,46,46),(0xc896f424df8e7c9cbc43,46,49),(0x2e52c2523f3128f5aca84,46,54),(0x83962e343a7a42abe532,46,55),(0x103778000fb97f7a7e6b7,46,59),(0x2b865fea5921ec18bc059,47,47),(0x489dfbcaafb5b0778868c,47,58),(0x1d3d39b50cf61a363a2db,49,50),(0x1da049de5ab45309d2d47,49,51),(0x221ef49217ef68f833060,49,59),(0x15cfc6e7f5e660d2540fd,49,60),(0x22af6a367c60ca184d58a,50,55),(0x6007e9d4fea4bb5034fd7,50,56),(0xd3a1507efeae636e5c67,50,61),(0x3b5ee38618069dc707bc0,51,57),(0xe2c5854839b3d33c3a52,51,58),(0x84216c8f840c1c00f4d0,51,61),(0xd0db6b258763fe33d0c0,53,53),(0xb4b9efb88787487f611a,53,59),(0x1405dd19a9ac519accac7,53,60),(0x61548202b97158f97206c,53,63),(0xa1f78d4299745ee5f5d5,54,56),(0x24987dd9e897bb56bf558,54,61),(0x1a522a81f9aec18275481,55,59),(0x714cb7ea11ef1c01cd90,56,60),(0x5cb614efffc95f8f5e2c0,57,57),(0x1fa8f5207d4ecd81632e2,57,62)]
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
theorem conclusion : AffineWireTree.Solves t610 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N610

namespace W113Vega13.C00.N613
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t613
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t613.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x182d8c9462d3b3838a632,0x1001010100210,[.raw 2 0x1f777f7 23 0x13d02193e053c053505331e2d052b0126142102203c13]⟩,⟨2,0x1802203a38a71445ac406,0x1002010100110,[.raw 2 0x1ff77d7 27 0x13d0201c83c6433642e642d0128042732230a1d141c1e0d029315]⟩,⟨2,0x1304edcac2a0dd9e23bb8,0x100100121100,[.raw 2 0x37df75f 31 0x12b0201c838323632354b337d2e02280227012632230a1f0a16280d029319]⟩,⟨2,0x1a6f1a883aed445faab66,0x1000100111200,[.raw 2 0x1fdf57f 16 0x12c02013d013c01340133012d02230c]⟩,⟨2,0x13ea6c3ff9b70f270010e,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x3f83a583b8436b53bf80,0x1010210100110,[.raw 2 0x1df77d7 37 0x2c53d193b01af360293354b333231642f02c52e0729082703f4243223501005a31b013c02]⟩,⟨2,0x232c0424f5f1a8bc0f54,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13e020134020304]⟩,⟨2,0x1241efdb68d68d6c96d86,0x1110010001211,[.raw 2 0x15f7f75 10 0x13902013e0137013406]⟩,⟨2,0x107d13cb78828d3be2790,0x1001011020011,[.raw 2 0x1f75ff5 30 0x1380264391936192f7d2e7d2b012801270326642332221420281d029319]⟩,⟨2,0xd4c402f6bfbc1ef468ac,0x112101011001,[.raw 2 0x35ddd7d 27 0x1c83c6433642e642d0128042732230a1d141c1e0d029315013d02]⟩,⟨2,0xa3f97f0c236a47d8ecf0,0x110110201110,[.raw 2 0x35d7f57 25 0x53a053919360f2e0f2b0a23101e041a0810020d4115013e02]⟩,⟨2,0x7d28a802bec632f6c78e,0x1101110200,[.raw 2 0x3f5d5ff 10 0x13e0137013406013902]⟩,⟨2,0x2c17689c6a27e2d03e16,0x110112001110,[.raw 2 0x35d7f57 8 0x134020304013e02]⟩,⟨2,0x2a81d8ba347ef0267fcc,0x110112000110,[.raw 2 0x35d7fd7 8 0x13402013e020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t613.length) := [(0x15271568e6d8866dfe048,3,38),(0x161429f2bfdeb08c3b98,3,54),(0x51f79c99af87cd10856f8,11,60),(0x86d7757bec69a7ec14ac,13,29),(0x3b03772f97e826f46a470,13,36),(0x359970653f80a5d6aab0a,13,50),(0x11d2816025e9854a1249a,13,54),(0x1764ade70b87bdee7489c,13,58),(0x2977c5d6af9e4d193bc6c,13,62),(0x20a74271b8859afa38d48,14,36),(0x12647bc75949cdb8fe8ca,14,62),(0x904f6f0fce8452d7e25a,15,58),(0x49ea3a77879456b5cbcd8,16,51),(0x40e8be690772007a45624,16,60),(0xb97dc6c92aa2be6aee8,16,61),(0xa2b5d4cfd0b40fb9e8c6,20,61),(0x25e19cb835802fdd8376,22,45),(0x1e1b4a4ba8bc0880f404e,24,54),(0x124a32df1a1d8801c08a8,24,58),(0xeb972761f777887952da,24,61),(0x1ddd62594c3bf397e9aba,25,47),(0x5eb50ec4d11bf1914392,26,47),(0xb6a545725fabfe4d7d2,29,39),(0x1988929ca2c68fa2c9ba,29,57),(0x14bae53f72c70a21662ca,29,59),(0x2b10eba0873633eb5402,32,39),(0x26ed597765a164edbbe0c,32,47),(0x1b5ed1e6cc64866adbb56,33,47),(0x7fbf2cc46a862b60d9362,34,45),(0xdc5173b298dd5bdb7ccc,35,38),(0xb40ef899d0410a63ae18,35,39),(0x221ef8964c39283d924aa4,35,45),(0xae6285f7983ed598e8afc,35,47),(0x58429d072c01a8b117306,35,51),(0x3883071ecfbc07e1ec742,35,53),(0x1218a88bed2e1f093be64,36,38),(0x2b3cecc41f85533f579176,36,45),(0x16917b2a43e5a19f87566,36,52),(0x1004bac53a0862669a0250,36,53),(0x998559575ac49851dbc44,36,56),(0x430f4250548196717478,38,54),(0x31598d6b568728565eda,38,58),(0x5df4c0f37e3a7fc171f1,38,62),(0xdd6e7d0e10d0aa0657,39,39),(0x11af30d438f2b3682d07,39,43),(0x9cf596617ea21e6714ab,39,45),(0x6fd6dc653be3b92e5561,39,52),(0x40ee222f3318d29cd274,39,55),(0x276b2a6903aacb607706,39,60),(0x5c5d89f9ee761f6c4a46,39,61),(0xabb709e8e38a32171097,40,46),(0x26d8b1b604e30d35070d,40,48),(0x1ea79f29be91d0220556,40,60),(0x8015930cf9f2db13835cf,43,44),(0xd334beee5735702d9eeeb,43,47),(0x42b5786b6e603e84b0483,43,51),(0x80aaa4c54e32908dc399,43,57),(0x19b9aa1e969c57fc6d907,43,60),(0x39361d15432989e2da2a8,44,47),(0x2e8388c0d63c9de0a2e4f,45,45),(0x13b2c1e0a59fa6e8613fe,45,54),(0x2adc32ce04e356706d793,46,47),(0x1557cc0322d25162678b5,46,59),(0x33c02cdd46db4c25d9b6b,47,58),(0x2dc295fb6df1e3de0c5eb,49,49),(0x6ad8e559c93b9c641e662,49,58),(0x4fbe48e961bee78c4adb0,49,59),(0x688addbd2b0ab5c906fbb,51,54),(0xaa4cd67a2a6758f1e0159,51,59),(0xbdd331a979d5e54b0458c,53,61),(0x111d875e3ffd4148480a5,55,59),(0x9322f4cac1223fd70e540,57,57),(0x58be781307b59b0c3548d,58,59),(0x14591693719adb1a4150,58,61),(0x321babf3236b88fa65668,59,59),(0x4e40beca275e6a75db33,59,61),(0x9be5d66c66c47fbddf5bb,61,61),(0x4c40944ef81c07c0d8fe9,62,62)]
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
theorem conclusion : AffineWireTree.Solves t613 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N613

namespace W113Vega13.C00.N614
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t614
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t614.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1ee1f,0x100100121100,[.raw 2 0x37df75f 31 0x12b02193e01e138193619354b347d33642e0428012632231e161e0d02c519]⟩,⟨2,30008,0x100100111200,[.raw 2 0x37df57f 29 0x12b02053c0a381437233514330a310a2d01270a23041b0216060e3719]⟩,⟨2,0x1b631,0x1001010200110,[.raw 2 0x1f77fd7 29 0x13d020a3c05390533052e01284624462306210220021f021d0a1c3c19]⟩,⟨2,18688,0x1001010100120,[.raw 2 0x1f777df 14 0x13d02013e013c0133022402230a]⟩,⟨2,0x212d1,0x1002010100110,[.raw 2 0x1ff77d7 30 0x13d024b3e01c83c01af33192e642d01280127032632230a1d321c02de17]⟩,⟨2,58131,0x1000100111200,[.raw 2 0x1fdf57f 16 0x12c02013d013c01340133012d02230c]⟩,⟨2,37837,0x1000100121100,[.raw 2 0x1fdf75f 16 0x12c02013e013c01340133013102230c]⟩,⟨2,62929,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,4815,0x1000110100120,[.raw 2 0x1fd77df 14 0x13d022404013e013c0133022308]⟩,⟨2,0x200e2,0x102101111000,[.raw 2 0x37dd57f 10 0x13002013d0133012d06]⟩,⟨2,35452,0x1010210100110,[.raw 2 0x1df77d7 37 0x2c53d193b01af360293354b333231642f02c52e0729082703f4243223501005a31b013c02]⟩,⟨2,0x1a322,0x110120001110,[.raw 2 0x35dff57 10 0x13e0201350131013006]⟩,⟨2,5906,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,57286,0x110101011021,[.raw 2 0x35ddd7d 14 0x13e013c0133022402230a013d02]⟩,⟨2,61489,0x111011000211,[.raw 2 0x3575ff5 16 0x13d013c01340133012d02230c012c02]⟩,⟨2,14303,0x111011020011,[.raw 2 0x3575ff5 16 0x13e013c01340133013102230c012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t614.length) := [(8471,0,0),(16861,0,1),(15427,0,2),(17448,0,3),(17858,0,4),(16512,0,5),(16793,0,6),(16878,0,7),(16392,0,8),(17100,0,9),(16751,0,10),(17710,0,11),(16557,0,12),(8378,1,1),(17406,1,2),(16115,1,3),(16325,1,4),(16865,1,5),(16442,1,6),(16841,1,7),(17033,1,8),(16595,1,9),(16826,1,10),(15811,1,11),(16696,1,12),(7869,2,2),(16142,2,3),(17477,2,4),(17087,2,5),(15368,2,6),(18053,2,7),(17219,2,8),(17287,2,9),(16992,2,10),(16333,2,11),(16734,2,12),(8904,3,3),(16896,3,4),(16675,3,5),(17581,3,6),(16504,3,7),(16471,3,8),(17208,3,9),(16979,3,10),(17400,3,11),(16523,3,12),(0x7edc3,3,13),(83311,3,38),(0x4714d,3,43),(0x11e98d,3,47),(0x8e2de,3,48),(0x1d49dc,3,49),(0xfc253,3,62),(7899,4,4),(16802,4,5),(17385,4,6),(16188,4,7),(16808,4,8),(16598,4,9),(16953,4,10),(16140,4,11),(16339,4,12),(8350,5,5),(16867,5,6),(16658,5,7),(16662,5,8),(16548,5,9),(16543,5,10),(17134,5,11),(17131,5,12),(8396,6,6),(17237,6,7),(16723,6,8),(17581,6,9),(17148,6,10),(17133,6,11),(16284,6,12),(8066,7,7),(16624,7,8),(16100,7,9),(16429,7,10),(16894,7,11),(17295,7,12),(8363,8,8),(16394,8,9),(16495,8,10),(17066,8,11),(17227,8,12),(8233,9,9),(16525,9,10),(17524,9,11),(17133,9,12),(8243,10,10),(17489,10,11),(17168,10,12),(7915,11,11),(15803,11,12),(8165,12,12),(36464,22,59),(1253,32,39),(442,32,57),(31743,35,38),(33587,35,39),(0x570132,35,45),(0x2c2802,35,47),(0x2cf0d7,35,51),(0x5438c,35,53),(0x20afd9,35,58),(0x22c7cc,35,59),(0x2ad35,35,61),(0x657e0,35,62),(0x358b0,36,38),(0xfec34,36,45),(0x140c72,36,46),(0x18ec6f,36,47),(0xcd88b,36,51),(0x34a6a7,36,53),(0x359b9e,36,60),(0x345bc7,36,62),(1411,38,39),(575,39,43),(15969,39,45),(14374,39,46),(3414,39,55),(15183,39,60),(29632,39,62),(133,40,45),(15376,40,46),(13174,40,49),(30861,40,51),(10987,40,53),(53683,40,60),(0x155524,43,44),(0x387ad,43,60),(67427,45,57),(59504,45,59),(0x3f0d3,45,62),(0xebb59,46,49),(66104,46,54),(0x65b9b,47,57),(0x2ad4f,47,58),(0x66cbe,47,60),(0x51537,49,49),(57434,49,50),(0x55e1a,49,53),(0x31bba,49,59),(0x273c1,50,56),(0x52a30,50,59),(0xc4e7b,50,62),(0x38f4b,51,51),(0x8e1e7,51,57),(0xa27ce,51,59),(0x5ffb2,53,57),(0x14fec9,53,61),(84558,54,56),(0x5aea5,54,59),(0x811e6,57,60),(0x1058a6,57,62),(0x35ce0,59,61),(0x2516d,60,60),(0xdcfbf,60,62),(0x70609,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1086,![19,-18,3,0,-25,11,-1,5,14,12,17,-40,-24]),(696,![20,-6,40,-2,-21,-6,24,-28,-7,-21,-10,3,11]),(38287,![1,2,-1,-4,-2,-1,2,1,-3,3,2,0,1]),(1041,![29,-22,-28,40,8,-4,30,-10,-13,17,7,24,-12])]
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
theorem conclusion : AffineWireTree.Solves t614 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N614

namespace W113Vega13.C00.N616
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t616
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t616.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x23da6,0x100100121100,[.raw 2 0x37df75f 31 0x12b0201c838323632354b337d2e02280227012632230a1f0a16280d029319]⟩,⟨2,10793,0x100100111200,[.raw 2 0x37df57f 29 0x12b02053c0a381437233514330a310a2d01270a23041b0216060e3719]⟩,⟨2,86197,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x1e6e2,0x1000200111100,[.raw 2 0x1fff55f 30 0x12c02193e323c19377d3632353234022803273223141f141d141901c819]⟩,⟨2,0x2b46b,0x1001010102110,[.raw 2 0x1f777d7 6 0x13a02013d02]⟩,⟨2,29180,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x13e02053a053919360f2e0f2b0a23101e041a0810020d4115]⟩,⟨2,82210,0x110101012001,[.raw 2 0x35dddfd 6 0x13d02013a02]⟩,⟨2,91285,0x1110010001211,[.raw 2 0x15f7f75 10 0x13902013e0137013406]⟩,⟨2,27413,0x1010210100110,[.raw 2 0x1df77d7 34 0x283b373a018c365f35193428337d2f462e032746240182230619141001cd1b013c02]⟩,⟨2,46660,0x101102111000,[.raw 2 0x375f57f 6 0x13002013502]⟩,⟨2,57926,0x1001011020011,[.raw 2 0x1f75ff5 30 0x1380264391936192f7d2e7d2b012801270326642332221420281d029319]⟩,⟨2,5356,0x1101110200,[.raw 2 0x3f5d5ff 10 0x13e0137013406013902]⟩,⟨2,58820,0x110112001110,[.raw 2 0x35d7f57 8 0x134020304013e02]⟩,⟨2,33612,0x110110201110,[.raw 2 0x35d7f57 25 0x53a053919360f2e0f2b0a23101e041a0810020d4115013e02]⟩,⟨2,21792,0x1011011020011,[.raw 2 0x1d75ff5 31 0x1c838323632354b337d2e02280227012632230a1f0a16280d029319012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t616.length) := [(3664,0,0),(6651,0,1),(7419,0,2),(6373,0,3),(6189,0,4),(7030,0,5),(7565,0,6),(6798,0,7),(6834,0,8),(7000,0,9),(7131,0,10),(6997,0,11),(6602,0,12),(3635,1,1),(6484,1,2),(7064,1,3),(7856,1,4),(6529,1,5),(6794,1,6),(6507,1,7),(6983,1,8),(7069,1,9),(7064,1,10),(7264,1,11),(7887,1,12),(4218,2,2),(7210,2,3),(5236,2,4),(6772,2,5),(7362,2,6),(6609,2,7),(7016,2,8),(6691,2,9),(7324,2,10),(7846,2,11),(6031,2,12),(3870,3,3),(6556,3,4),(7026,3,5),(6894,3,6),(6915,3,7),(7143,3,8),(7230,3,9),(7024,3,10),(7598,3,11),(6627,3,12),(27589,3,38),(0x25bd6a,3,45),(0x236fd,3,47),(0x2c24e6,3,49),(4320,4,4),(6756,4,5),(6894,4,6),(6795,4,7),(6883,4,8),(7838,4,9),(6882,4,10),(6758,4,11),(8309,4,12),(3775,5,5),(7025,5,6),(7351,5,7),(6975,5,8),(6962,5,9),(6945,5,10),(6633,5,11),(6247,5,12),(3834,6,6),(7253,6,7),(6511,6,8),(6115,6,9),(6420,6,10),(5938,6,11),(7185,6,12),(3448,7,7),(7043,7,8),(7356,7,9),(7307,7,10),(7209,7,11),(6452,7,12),(3557,8,8),(7120,8,9),(7023,8,10),(7217,8,11),(6713,8,12),(3238,9,9),(6717,9,10),(6421,9,11),(7234,9,12),(3372,10,10),(6742,10,11),(6779,10,12),(3572,11,11),(6865,11,12),(4434,12,12),(49596,13,36),(0x250f6,13,54),(0xd3f0b,13,58),(0x2b931,13,62),(0x2bfe7,14,36),(0x3e257,24,35),(8680,29,39),(56986,34,47),(22524,35,38),(53588,35,39),(0x2aae26,35,45),(0x153803,35,47),(0x27bbe8,35,51),(0x5c80b,35,53),(0x696c0,35,56),(0x141326,35,60),(0x1ef15,36,38),(0x2275f3,36,45),(0xd6992,36,47),(0xe0175,36,51),(0xc431f,36,52),(0x98394,36,53),(35902,36,56),(20706,38,54),(26749,38,61),(20930,38,62),(37541,39,45),(36143,39,46),(11933,39,51),(17259,39,52),(2339,39,53),(68275,39,55),(611,39,57),(58949,39,58),(0x7ae1f,43,47),(0x3abe3,43,51),(0x4b110,43,58),(0x3baaf,44,49),(0x30c7e,45,45),(0x4f61d,45,54),(0x19049,45,57),(0x6c786,45,61),(0xac071,46,49),(0x4190d,46,57),(0x9c26a,47,50),(0x118cd3,47,58),(0xb9c2b,47,60),(67193,49,51),(40298,49,61),(0x31a20,49,62),(0xd70f2,51,54),(0xcad1b,51,59),(0x5e9d6,52,58),(0x4edd7,53,54),(6716,53,57),(0x157c5c,54,56),(0xb093d,54,58),(32582,55,59),(40466,56,62),(0x137ca0,58,58),(0xa8634,58,59),(65796,59,60),(0x19020,59,62),(0xb2a85,60,61),(29823,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(12,![23,-21,31,-8,-40,8,20,4,-5,-16,2,-6,-29]),(1744,![14,11,2,-31,-6,-3,-40,12,7,11,3,-1,-11]),(626,![17,0,13,9,19,-7,-15,11,-1,-40,-14,-29,14]),(1374,![11,20,38,4,-10,-40,-3,-23,-2,-19,-1,22,34]),(546,![7,7,12,-40,-29,5,30,-1,-3,-21,22,-5,-24]),(1315,![12,8,-25,-29,31,-6,23,-2,-15,-8,-9,-33,40]),(16,![9,32,16,-20,-11,-1,-40,32,-1,4,-24,-24,-6])]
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
theorem conclusion : AffineWireTree.Solves t616 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N616

namespace W113Vega13.C00.N617
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t617
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t617.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x712e066,0x100100111200,[.raw 2 0x37df57f 29 0x12b02053c0a381437233514330a310a2d01270a23041b0216060e3719]⟩,⟨2,0x5aab9f9,0x100100121100,[.raw 2 0x37df75f 31 0x12b02193e01e138193619354b347d33642e0428012632231e161e0d02c519]⟩,⟨2,0x4daada7,0x1000100121100,[.raw 2 0x1fdf75f 16 0x12c02013e013c01340133013102230c]⟩,⟨2,0xc6cad5c,0x1001010102110,[.raw 2 0x1f777d7 6 0x13a02013d02]⟩,⟨2,0x978590,0x101101211000,[.raw 2 0x375dd7f 8 0x130020135022204]⟩,⟨2,0x248e4a0,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x1173fc9,0x1010010200111,[.raw 2 0x1df7fd5 8 0x135022204013002]⟩,⟨2,0x3b6ab24,0x110101011002,[.raw 2 0x35ddd7f 16 0x13d02013c013a01360135012f02230c]⟩,⟨2,0x388204e,0x110101012001,[.raw 2 0x35dddfd 6 0x13d02013a02]⟩,⟨2,0x5b57017,0x101102111000,[.raw 2 0x375f57f 6 0x13002013502]⟩,⟨2,0x357f4a,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,0x1d6ecb,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0x981a3e5,0x110120001110,[.raw 2 0x35dff57 10 0x13e0201350131013006]⟩,⟨2,0x195f14,0x1010012000111,[.raw 2 0x1df7fd5 6 0x13502013002]⟩,⟨2,0x111194d,0x111011020011,[.raw 2 0x3575ff5 16 0x13e013c01340133013102230c012c02]⟩,⟨2,0x1aae4c1,0x1011011020011,[.raw 2 0x1d75ff5 31 0x193e01e138193619354b347d33642e0428012632231e161e0d02c519012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t617.length) := [(0x80543,0,0),(0x100f94,0,1),(0x101007,0,2),(0x100f3e,0,3),(0x100e1a,0,4),(0x100ed1,0,5),(0x101043,0,6),(0x101002,0,7),(0x100ed5,0,8),(0x100f64,0,9),(0x100f8e,0,10),(0x1011b3,0,11),(0x101190,0,12),(0x80743,1,1),(0x100edf,1,2),(0x100eec,1,3),(0x100afe,1,4),(0x100fcf,1,5),(0x10104f,1,6),(0x1010b0,1,7),(0x10100b,1,8),(0x100f28,1,9),(0x101122,1,10),(0x100b41,1,11),(0x100e3c,1,12),(0x8071c,2,2),(0x100e93,2,3),(0x100fc9,2,4),(0x100e8b,2,5),(0x100e7c,2,6),(0x100e71,2,7),(0x100e83,2,8),(0x100ec9,2,9),(0x100e57,2,10),(0x100ec0,2,11),(0x100e75,2,12),(0x807a7,3,3),(0x100fe6,3,4),(0x100eec,3,5),(0x100dd1,3,6),(0x100dca,3,7),(0x100f04,3,8),(0x100ecc,3,9),(0x100dd6,3,10),(0x100f91,3,11),(0x100df6,3,12),(0x1ab00842e,3,35),(0x6234d65,3,38),(0xdbcd677b,3,47),(0xd23a47a3,3,49),(0x4656cbc2,3,60),(0x80725,4,4),(0x1010b8,4,5),(0x100f55,4,6),(0x100fe4,4,7),(0x10108e,4,8),(0x100fa0,4,9),(0x10102c,4,10),(0x100c89,4,11),(0x100d86,4,12),(0x80725,5,5),(0x100dd2,5,6),(0x100d96,5,7),(0x100e44,5,8),(0x100ecc,5,9),(0x100d63,5,10),(0x101124,5,11),(0x100f0e,5,12),(0x8079c,6,6),(0x100ed5,6,7),(0x100ddc,6,8),(0x100e45,6,9),(0x100ec7,6,10),(0x100eb6,6,11),(0x100f93,6,12),(0x80753,7,7),(0x100d7c,7,8),(0x100e36,7,9),(0x100e5e,7,10),(0x100f91,7,11),(0x100ff0,7,12),(0x80727,8,8),(0x100ea0,8,9),(0x100d3b,8,10),(0x10111e,8,11),(0x100f00,8,12),(0x8076d,9,9),(0x100e38,9,10),(0x100f41,9,11),(0x100e78,9,12),(0x806e5,10,10),(0x101081,10,11),(0x101064,10,12),(0x80478,11,11),(0x100af5,11,12),(0x806fb,12,12),(0x10fb40b,13,58),(0x932c4db,14,58),(0x81f12da,18,53),(0x34ee771d,24,35),(0x8ab6995,25,49),(0x6528271,26,47),(0xb855ee4,29,58),(0x418ab2b,33,47),(0x1728fae,35,39),(0x10bcbc34,35,44),(0x36aa906a,35,45),(0x6d2fc921,35,46),(0x2e12ba78,35,51),(0x84df4de9,35,53),(0x34cafbe5,35,59),(0x4e72f5a1,35,60),(0x2f0894e3,35,61),(0x31e6fe5a,35,62),(0xa7e886a,36,38),(0x2773e452,36,45),(0x312076d7,36,46),(0x22026d3d,36,47),(0x65fbe8e7,36,51),(0x7d8864cc,36,53),(0x50b50a1e,36,55),(0xf1c6211b,36,62),(0x13e6d6,38,39),(0xf8368c,38,54),(0x5c3bbc,38,58),(0x1b29f9e,39,45),(0x2106dbe,39,46),(0x2b38427,39,51),(0x7d1c4d,39,53),(0x123f6f1,39,55),(0x28405ef,39,58),(0xd5a697,39,62),(0x7e3a48,40,61),(0x4c4f9ae3,43,47),(0x4a01804a,44,60),(0x17de19a4,45,47),(0x4f030b5a,45,61),(0x2b7fa7f0,46,49),(0xd09d4aa,47,47),(0x2bd47577,47,53),(0x515a830,47,57),(0x5fc7278,47,61),(0x1dd638f1,49,49),(0x51181c,49,50),(0x23a77038,49,51),(0x3bec1b15,49,58),(0xe702735,50,62),(0x17d5b058,51,57),(0x18da68d8,51,58),(0xbdb2636,51,59),(0x15c40c2b,51,60),(0x1c82d6b1,53,54),(0xf88fc89,53,57),(0x13d7d222,55,58),(0x85cbcc0,57,57),(0x1cb68118,57,60),(0x63dcaf74,57,62),(0x6f90bcf9,58,62),(0x32d32a69,59,60),(0x9782734,59,61),(0x24b68e7a,60,61),(0x7c924d30,60,62),(0x2b4c5227,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1237ca,![14,-23,1,3,-20,14,4,10,14,3,16,-40,-20]),(0x560625c,![2,-2,4,2,-2,0,2,-2,-1,-2,-1,1,2]),(0x7b5f8,![29,39,-10,-36,-16,-27,35,28,-31,-20,26,-29,40])]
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
theorem conclusion : AffineWireTree.Solves t617 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N617

namespace W113Vega13.C00.N619
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t619
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t619.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x87485dc5e96590d3d44a8,0x100100111200,[.raw 2 0x37df57f 27 0x12b02233b19380f3741350f3301270126061b0a170616020e5f17]⟩,⟨2,0x13029856286c0244a7345e,0x1011011000211,[.raw 2 0x1d75ff5 27 0x233b19380f3741350f3301270126061b0a170616020e5f17012b02]⟩,⟨2,0x18474aa3c86e1d872e5fd0,0x100100121100,[.raw 2 0x37df75f 25 0x12b02193c01c8384b346433642e042801271e161e0d029313]⟩,⟨2,0x18b4d1da7cf37ec677aef0,0x1001010101120,[.raw 2 0x1f7775f 12 0x13a02013c01330130022408]⟩,⟨2,0x2126fc862983dc139c403e,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c02323c643b193819370128012703261e1f1e1964067d15]⟩,⟨2,0x56104ebef198c82835964,0x1000100121100,[.raw 2 0x1fdf75f 26 0x12c0201e13c01c83819337d30642e012804271e1c1e0d01c813]⟩,⟨2,0x2ef02ffdad8da2a88abc4a,0x1001010101210,[.raw 2 0x1f77777 16 0x13a02013c01330130012f012d02060c]⟩,⟨2,0xff230c547e319b685d890,0x1001010110002,[.raw 2 0x1f775ff 12 0x13102013b02240206020308]⟩,⟨2,0x3984324ac09e59a9b5b84a,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x127beb10c1db71e537fc8e,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,0x1b26d63cda7f0577e5ba66,0x110100121100,[.raw 2 0x35df75f 21 0x53b0a2e0a2b0220021c0210020f020d1911013802]⟩,⟨2,0xb6180690d2b6952f0da44,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020604013c02]⟩,⟨2,0x8e2b7074a59b5e5bc3552,0x1000110121100,[.raw 2 0x1fd775f 12 0x12c020704013c0133013006]⟩,⟨2,0x31096b888120215cfa5508,0x1000110101120,[.raw 2 0x1fd775f 12 0x13a022404013c0133013006]⟩,⟨2,0x178d1f0f000180562ca8d0,0x1001011020011,[.raw 2 0x1f75ff5 21 0x13802053b0a2e0a2b0220021c0210020f020d1911]⟩,⟨2,0x2a38a09e458ba278b9d52e,0x1110010000211,[.raw 2 0x15f7ff5 10 0x13c020c040137020604]⟩,⟨2,0x10cc773b68d6245cfe8fcc,0x110101000112,[.raw 2 0x35ddfd7 12 0x13b02240206060131020304]⟩,⟨2,0xe49a6160bb6f2d633e786,0x110101001112,[.raw 2 0x35ddf57 12 0x13b02240206020308013102]⟩,⟨2,0x400381c995156a0a4398da,0x210010000111,[.raw 2 0x3df7fd5 8 0x13c020130020c04]⟩,⟨2,0x3bfa22a09deee872e269a,0x110010000112,[.raw 2 0x35f7fd7 8 0x13c020132020604]⟩,⟨2,0x3f7aa73d14a712f55c636,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13c020c04013002]⟩,⟨2,0x30ef27cbad6a22bcad50d4,0x110101010021,[.raw 2 0x35dddfd 12 0x13c01330130022408013a02]⟩,⟨2,0x19fdc9f8ce4af8cc4a34b4,0x111001020011,[.raw 2 0x357dff5 12 0x13c0133013006012c020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t619.length) := [(0x7e4af4531f2056ca67cf48,3,14),(0x1b87d087ff5f6df4dfb7da8,3,18),(0x8c728ff86fe28a6f9caee,3,40),(0x85571c7644bd59cd13e44c,13,18),(0x25e3f777206516d38597a,13,51),(0xe9465ca340d29f69e98ff8,13,59),(0xac1115e0422b46f92474,14,39),(0xdf8f8c917a78facea58f44,16,53),(0x48508ebbff42aca96a7ab8,17,36),(0x1bb4488f89c99507ddc31c,17,44),(0x25ddeea27b92078608dfce,17,51),(0x3c691d2323baff8685afe,18,39),(0x5754e2ccc627e60f0a657e,18,44),(0x191ab2e237bd3071b9546,21,39),(0x6fce74fcec9341e36efc8,21,46),(0xeeda9faaddc2625aaffb6,22,60),(0xceabaab258df442c36b958,23,36),(0x52c63026df80d54f71a8a,23,39),(0xaac637bb48f460cd4000,23,40),(0x360637e4959ca5ddc33fd0,23,46),(0x526ab449c38b12be0dcbf6,23,60),(0xaa22423f4749dda689d268,24,35),(0x4600cf559b1db4eddb2c6,25,40),(0x62fc346777bd897613f4fe,25,51),(0x7b13c3a635d32f334bb66c,25,56),(0xf809d5e340c41a0f412870,27,36),(0x1d3ced8ac25010873eb878,29,29),(0xf0987ff1ef3274688ca20e,29,47),(0x32decd912d6a2658c40c80,29,48),(0x7daaf9d4690fcbc5d616a8,31,36),(0x7b6e350595f08e94183b8,31,39),(0xd63061b17a3b1d586a0e,31,40),(0x234bb09e0d3bd72bbeac7c,32,47),(0x126c8e19a97da880c1fa9a,32,51),(0x30e6d25529162dac30ed70,32,59),(0x22b235fda46b6c65937ac6,35,38),(0x1bfe1ae6e7f45c7fcc650e,35,39),(0x19be8156a33862d4462572a,35,44),(0x3b8b569c6fdb92d5526986,36,38),(0xdcefdb7521c874fa43da,39,39),(0x104fb1c45cfca09138a787,39,48),(0xe355c005660a6cf8ae392,39,53),(0x2f91780c104ae00b0aa7d6,39,55),(0xda757b9c2a3b5be704dc4,39,58),(0x13df31bc24608b00b54a5f,39,59),(0x1161015b36f28abe9903d1,40,46),(0x443354e0a9d9bc114d5b4,40,48),(0xca03e7e785e9f096e427,40,54),(0x45e4188be410face7fc7e,40,55),(0x39dec465c16968125fdd63e,43,44),(0xf0dc157d4108148152aa64,43,59),(0x137ecc5f03de7ab3552dc21,44,44),(0x8cb92825e8392ea88387e,44,57),(0x94f8d6901f73ee4a52b2d0,45,46),(0x282a2e46c89f35f402c705,45,54),(0x18d9538dfc73b7f03b106e,46,49),(0x4d32924eaff610838cd80f,46,53),(0x8a47191a03cae6ef43cc,46,55),(0x15c12ffc9dd497649792d3e,47,48),(0x41d32123c43c05ce9cbe7b,47,51),(0x9245f9cddb9ec9faa6fdfe,47,58),(0x42c340244ae8eb94d86b93,47,59),(0x140ab4ef6ff18dd9a1de76,48,54),(0xd3881b42bc4676c1ec0c5d,49,49),(0x24ebf24645feab099b5dd3a,49,58),(0xebbad206d30943f7e4ceb4,52,59),(0x1ec002b479d8e11b4cd733,53,58),(0xa663e272d8bf261d25d4b6,57,57),(0x101942828d7f226984a333,58,58)]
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
theorem conclusion : AffineWireTree.Solves t619 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N619

namespace W113Vega13.C00.N621
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t621
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t621.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,85198,0x100100121100,[.raw 2 0x37df75f 29 0x12b02193b01c8381936323532337d2e032802270a1e0a16280d01fa17]⟩,⟨2,99181,0x1000100111200,[.raw 2 0x1fdf57f 33 0x12c0201963b01963819373234322d01280127032601fa231e1f1e1b640601fa19]⟩,⟨2,94658,0x110110200110,[.raw 2 0x35d7fd7 27 0x53b0f360f3405310a2f052e052b1423041e021904101e17013d02]⟩,⟨2,20774,0x1001010210001,[.raw 2 0x1f77dfd 16 0x13102013c013b01340224022302030c]⟩,⟨2,0x26df3,0x1001010110002,[.raw 2 0x1f775ff 12 0x13102013b02240206020308]⟩,⟨2,46744,0x1001010111002,[.raw 2 0x1f7757f 12 0x131020304013b0224020606]⟩,⟨2,0x1ac1b,0x1001011020011,[.raw 2 0x1f75ff5 21 0x13802053b0a2e0a2b0220021c0210020f020d1911]⟩,⟨2,87792,0x110112000110,[.raw 2 0x35d7fd7 6 0x13402013d02]⟩,⟨2,69341,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,14611,0x110101201110,[.raw 2 0x35ddf57 16 0x13c013b01340224022302030c013102]⟩,⟨2,59933,0x1001201111000,[.raw 2 0x1f7d57f 27 0x13c020f3b0a390f360f340f310a2f052e052b1424081f02192817]⟩,⟨2,69506,0x111011000211,[.raw 2 0x3575ff5 33 0x1963b01963819373234322d01280127032601fa231e1f1e1b640601fa19012c02]⟩,⟨2,83447,0x1011001020011,[.raw 2 0x1d7dff5 8 0x13302012b020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t621.length) := [(2990,0,0),(6262,0,1),(6278,0,2),(6058,0,3),(6482,0,4),(6365,0,5),(6259,0,6),(5909,0,7),(6150,0,8),(6137,0,9),(6377,0,10),(6358,0,11),(6517,0,12),(2777,1,1),(6204,1,2),(6508,1,3),(6252,1,4),(6551,1,5),(6315,1,6),(5965,1,7),(6406,1,8),(6455,1,9),(6565,1,10),(6138,1,11),(5809,1,12),(3205,2,2),(6284,2,3),(6268,2,4),(6293,2,5),(5489,2,6),(6939,2,7),(6157,2,8),(5376,2,9),(6257,2,10),(6762,2,11),(6363,2,12),(2949,3,3),(6400,3,4),(6319,3,5),(6527,3,6),(5847,3,7),(5983,3,8),(6286,3,9),(6397,3,10),(5834,3,11),(6523,3,12),(0x351a6,3,13),(54949,3,39),(0x2438f,3,44),(0x310a30,3,47),(0x124bd1,3,56),(0x28dc8e,3,57),(0x159aaf,3,59),(3038,4,4),(6035,4,5),(6595,4,6),(6249,4,7),(6382,4,8),(6497,4,9),(6241,4,10),(5914,4,11),(5897,4,12),(2959,5,5),(6294,5,6),(6426,5,7),(6480,5,8),(6309,5,9),(5732,5,10),(6339,5,11),(6278,5,12),(3246,6,6),(5772,6,7),(5887,6,8),(6944,6,9),(6476,6,10),(6633,6,11),(6516,6,12),(3053,7,7),(6488,7,8),(5505,7,9),(6188,7,10),(6397,7,11),(6240,7,12),(25996,7,39),(2925,8,8),(5983,8,9),(6507,8,10),(6236,8,11),(6510,8,12),(0x1e4c21,8,59),(3825,9,9),(6204,9,10),(6259,9,11),(6523,9,12),(2908,10,10),(6427,10,11),(6410,10,12),(2483,11,11),(5747,11,12),(0x140309,11,59),(2779,12,12),(85662,13,36),(7002,13,39),(0x58c61,13,59),(0x46d5e,13,60),(0x2f781,15,59),(0x35071,16,47),(0x83bf2,17,59),(7406,18,59),(0x51dc6,24,59),(0x4dcdf,24,61),(0x48bd8,25,51),(0xc96b1,29,36),(396,29,51),(0x5cf0b,29,59),(0x2cd0c,29,60),(0x25d41,32,60),(32870,33,59),(16529,35,39),(0x218a9,35,45),(0x1b92e3,35,51),(0x25d57,35,58),(0x36af3,36,38),(0xd81bc,36,45),(0x1c170,36,52),(0x190b2,36,54),(0x214c0a,36,56),(29805,38,60),(7571,38,61),(35953,39,43),(17442,39,45),(22055,39,46),(62689,39,52),(38241,39,56),(53882,39,58),(10064,40,46),(2389,40,47),(6984,40,54),(10506,40,55),(8556,40,59),(15959,40,60),(0x18965,43,44),(0xdb6d5,43,47),(0x81976,44,44),(0x20b67,44,54),(0x70530,45,46),(0x23f7d,45,48),(0x27807,45,59),(0x23d5b,45,60),(27492,46,46),(0x1bc4a,46,51),(0x24200,46,53),(0xcdcce,47,49),(2515,47,54),(0xf0081,48,60),(0x1763e3,49,58),(0x28ade,51,54),(0x3c5bb,51,58),(0x173f79,52,59),(0x157f88,53,54),(0xbb402,54,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(211,![9,-13,14,-3,-17,4,14,8,7,10,3,-40,-29]),(347,![9,19,16,10,-7,-40,25,-14,30,-7,-39,6,1]),(87,![9,39,-12,-11,-5,-8,-1,40,-21,7,-13,-20,16]),(1003,![24,-14,-22,40,-14,-6,-16,34,10,14,-6,28,-25]),(945,![1,3,-26,7,7,0,24,-20,-6,40,2,-3,4]),(820,![2,-12,19,-4,-12,-10,40,-3,9,9,-26,-13,-40]),(1621,![1,7,7,16,17,-26,24,-40,8,-28,9,17,13]),(549,![1,40,-6,-10,1,-10,7,6,5,-4,1,-29,4])]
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
theorem conclusion : AffineWireTree.Solves t621 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N621

namespace W113Vega13.C00.N622
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t622
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t622.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xc340d661637e81edbdeb6e,0x1001010111002,[.raw 2 0x1f7757f 12 0x131020304013b0224020606]⟩,⟨2,0x66e98e14f94a6fd8c4a66a,0x1001010210001,[.raw 2 0x1f77dfd 16 0x13102013c013b01340224022302030c]⟩,⟨2,0x3147380d540adf1893659a8,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x55cbe3894f76651bf9478,0x110100101120,[.raw 2 0x35df75f 16 0x13d013c013b0224022302030c013802]⟩,⟨2,0xa5184c599edb08ef0ccf1c,0x110100121100,[.raw 2 0x35df75f 21 0x53b0a2e0a2b0220021c0210020f020d1911013802]⟩,⟨2,0x896d8d9d3eaa727a50c0f6,0x110120101100,[.raw 2 0x35df75f 12 0x13d013c012d022308013802]⟩,⟨2,0x12e53778735384fc735a7d6,0x100100121100,[.raw 2 0x37df75f 29 0x12b02193b01c8381936323532337d2e032802270a1e0a16280d01fa17]⟩,⟨2,0x16f24716aeceaadcd25568e,0x110210000111,[.raw 2 0x35f7fd5 34 0x19b3d783b23394636018c31019b2f0f2d042946220e21018a1f061a03ae19013c02]⟩,⟨2,0x13fb51b823dbb51b5d3bfb0,0x112010000111,[.raw 2 0x35f7fd5 8 0x13b020704013c02]⟩,⟨2,0x7b05d0110343e5cc81e2ae,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c02193d143b2d380a300a2e012828230420041f021d020d14032319]⟩,⟨2,0xfe4bbdf3279b359df8066,0x110100120100,[.raw 2 0x35df7df 40 0x4a63d05a33b03903104a62f02932e02932b1829062801962303ae20320f1e0d0cd9190138020304]⟩,⟨2,0xe81db6562379682675c0a4,0x110210001110,[.raw 2 0x35f7f57 16 0x13d020304013c013b0131022402060a]⟩,⟨2,0x7cae03c57172c0c2a013e6,0x1002101111000,[.raw 2 0x1fdd57f 8 0x13c02013b020704]⟩,⟨2,0x524fc928ad344c96f53b44,0x1001201110001,[.raw 2 0x1f7d5fd 16 0x13c013b0131022402060a013d020304]⟩,⟨2,0xe01258f0e48a9c04e0852a,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x13802013d013c012d022308]⟩,⟨2,0x149dc4798b958b2f237ef6,0x1001011011021,[.raw 2 0x1f75d7d 16 0x138020304013d013c013b022402230a]⟩,⟨2,0xaf51931565b41d332bfed0,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201360206020306]⟩,⟨2,0x9b509dd50992ad1e4448f2,0x1001011020011,[.raw 2 0x1f75ff5 21 0x13802053b0a2e0a2b0220021c0210020f020d1911]⟩,⟨2,0xd6742182583312088ff446,0x110100100120,[.raw 2 0x35df7df 16 0x13d013c013b022402230a0138020304]⟩,⟨2,0x1b4f218fc4e73e771d1906,0x1001001111021,[.raw 2 0x1f7d57d 16 0x13c013b01380224022302030c013d02]⟩,⟨2,0x288c1036b8ba1cd9d656,0x1101011020011,[.raw 2 0x1775ff5 8 0x138020b04012e02]⟩,⟨2,0x10fdeab9f76520111b10ac0,0x110101020110,[.raw 2 0x35ddfd7 12 0x1340133012b060131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t622.length) := [(0x63389583772d9f209396f8,3,39),(0x3201a740fe787fe482478a,3,41),(0x70a180b6dafbd8f5b0b578,3,42),(0x92fafb8ec5fc954bda70a8,13,51),(0x5bec6b15f398b870218aed6,13,57),(0x4de06ff0ea6ec4335aed8de,14,59),(0x85aef0d68bf61c9b40e841a,15,44),(0x70311c4ce608721c378bf6a,15,59),(0xb547028526bdbfa3c68bd2,16,57),(0x13d277ce297b1e7f463ae30,17,47),(0x19bc120316d3624eae3ba72,17,51),(0x63a71cd390ddb36468f59a8,17,59),(0x7f8ae92d46e1b0a4217034,18,18),(0x45fb651e8f4d3df683ccdae,18,44),(0x1137254e4a28847ae8b2bb8,19,44),(0x110c0fdc7a4663421e4951a,19,51),(0x1f233cd5a25efe63e9f8664,20,35),(0x24935aeec59ee1de70a1afe,20,45),(0xae3f4b0bfe539b8c67903a,20,46),(0x75de56772132d8c49c4dee,20,53),(0x1d6a15684d2711409389f4,22,22),(0x23ce19d4e3560aec6d5c57a,22,49),(0x4832f8e76a211451f19313c,22,61),(0xb4f4e715d8ad06d65a6c2,23,39),(0x2f964c23dc4d51525b1366,23,53),(0x625f0559f38a46eea0575c0,24,35),(0x239beee95283bdaecdcdc1a,24,49),(0xe32d7f2e0cb8a7637ed8ec,25,25),(0xe98f323cccee66396110a,25,39),(0x65ed302e8495dd9e4bb372,25,49),(0x1bf33867e24eceaac5b180e,25,51),(0xe351dcb9b47e169d0847f8,26,51),(0x3d164130eb3045dc6d0b8e,26,59),(0xeaeefa46797660e39a4594,29,32),(0x15cca8864f514cec53894c,29,40),(0xf811e1dc578f6bee6de84,29,57),(0x1f79da509e78b7e78f2dde8,30,53),(0x2690e66296d37afea552f56,30,61),(0x2d0445fa9cc2a96e2555d8,31,39),(0xe3de2b362def01831a9f8,31,40),(0x3b7b5a537d1682d1810d764,31,45),(0x6f25ef59a3aa1a5bfd1578,32,39),(0x1aa41eae2cacc0592772dda,32,47),(0x17e045ba6b28d653bd91df2,32,51),(0x5eb3021d1285d4cc2dc476,32,54),(0x8ee2bdb2521b4aaf9b7e92,32,61),(0x6204c4f0ebd814b99b95188,33,59),(0x79dc1ded186f1454f7d54a,35,38),(0x4793cdb7e43933b0ed835e,35,39),(0x157f62186f891973fb74e92,36,38),(0x44a4b6bbeb10ac5f48eb0,38,40),(0x1d27c7c22cc2cb924e3c6d,38,47),(0x202904f2705afa923a6d74,38,50),(0x708274af216a92c2aad2c6,38,59),(0xa34b8a4bebf7c8123ea0a7,38,60),(0x278bb1d57c46ff1e252ffe,39,55),(0x363151ed3cfb162ce2a2cc,39,56),(0xcbb1b410b6ee608d862646,39,58),(0x414aa6c9264ec086ecf50,40,40),(0x2018c83899f6e6f553010f,40,45),(0x27084792364eaa220d070,40,46),(0x1580361ff9590e31daf67e,40,55),(0x845f958e22df03d6027e55,40,56),(0x71556f0474cbc089c0bfb,40,60),(0x5f2703a7ca3e3bae0b6fa7,41,51),(0x8dbe5e7fd1bdba3852830a,41,59),(0x30eea78681eb7e27a92931,42,59),(0x94f023e96b6e6f3c6663cd,42,60),(0x17f27969cb0a4e66397ff07,42,61),(0x39563be0716fcd2ea00542d,57,57)]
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
theorem conclusion : AffineWireTree.Solves t622 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N622

namespace W113Vega13.C00.N624
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t624
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t624.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xde6421d,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020904]⟩,⟨2,0x8685c96,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020136020604]⟩,⟨2,0x1de71af,0x1010010200111,[.raw 2 0x1df7fd5 8 0x135022204013002]⟩,⟨2,0x3473b72,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201360206020306]⟩,⟨2,0x3ca67fb,0x110121000110,[.raw 2 0x35ddfd7 8 0x134020131020304]⟩,⟨2,0xcca6311,0x110120001110,[.raw 2 0x35dff57 8 0x139020131020604]⟩,⟨2,0xc37418,0x110100201100,[.raw 2 0x35dff5f 22 0x13802012a01290128012701261421141a461901af11]⟩,⟨2,0x8aa48d4,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020139020604]⟩,⟨2,0x2b00ccd,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,0x373e966,0x120100101100,[.raw 2 0x37df75f 8 0x138020133020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t624.length) := [(0x3bd65,0,0),(0x7782f,0,1),(0x7791e,0,2),(0x4b10a8c0,0,3),(0x77ccd,0,4),(0x776b8,0,5),(0x76e6c,0,6),(0x77741,0,7),(0x774d4,0,8),(0x76eea,0,9),(0x77751,0,10),(0x7764c,0,11),(0x77c01,0,12),(0x8676fd40,0,51),(0x3bb6e,1,1),(0x77963,1,2),(0x77789,1,3),(0x77438,1,4),(0x776af,1,5),(0x779e1,1,6),(0x7764c,1,7),(0x77879,1,8),(0x779bd,1,9),(0x7767a,1,10),(0x777bb,1,11),(0x7774a,1,12),(0x22b5542,1,38),(0x3bdf8,2,2),(0x77760,2,3),(0x77961,2,4),(0x7763c,2,5),(0x770d2,2,6),(0x7761f,2,7),(0x77484,2,8),(0x77206,2,9),(0x775df,2,10),(0x77774,2,11),(0x77e65,2,12),(0x3bba1,3,3),(0x7775f,3,4),(0x77733,3,5),(0x77739,3,6),(0x77771,3,7),(0x77758,3,8),(0x77754,3,9),(0x77766,3,10),(0x77755,3,11),(0x7776d,3,12),(0xa482c80,3,23),(0x10d09cbd,3,26),(0x37f6538b,3,35),(0x8b4dcb0,3,38),(0x356f1269,3,43),(0x544c6e99,3,44),(0x3fd2af0a,3,45),(0x508cb323,3,47),(0x2eca37b9,3,49),(0x3ba2e,4,4),(0x7760b,4,5),(0x777fb,4,6),(0x77888,4,7),(0x77821,4,8),(0x77721,4,9),(0x778da,4,10),(0x7742f,4,11),(0x77612,4,12),(0x3bad1,5,5),(0x77e50,5,6),(0x7756b,5,7),(0x77c5a,5,8),(0x77a00,5,9),(0x7761f,5,10),(0x778b6,5,11),(0x77385,5,12),(0x3be68,6,6),(0x779bf,6,7),(0x77512,6,8),(0x77aec,6,9),(0x77915,6,10),(0x776dc,6,11),(0x77265,6,12),(0x3bb7b,7,7),(0x77b8f,7,8),(0x775fd,7,9),(0x777b2,7,10),(0x7768d,7,11),(0x7758c,7,12),(0x3b94b,8,8),(0x7770c,8,9),(0x77a55,8,10),(0x773c2,8,11),(0x7761b,8,12),(0x3c0f5,9,9),(0x77595,9,10),(0x77f7e,9,11),(0x77479,9,12),(0x3bc0c,10,10),(0x77599,10,11),(0x7754c,10,12),(0x3beaf,11,11),(0x7786d,11,12),(0x3bf81,12,12),(0x2b10e57b,12,55),(0x356b00a,13,47),(0xe70ba0,14,39),(0x2711fb9,14,47),(0xae5906e,14,50),(0x5744c8c,14,51),(0x99fe2d0,14,54),(0x16bb35a0,14,57),(0x1b29dfa5,17,56),(0x240dab42,18,51),(0x84428cc,18,55),(0x39c8536f,18,57),(0x3db8c40,19,57),(0x1a352d82,24,56),(0x3c0697d,25,51),(0x1b0dc93e,25,55),(0x1fe292,29,38),(0x4dbf9f7,29,51),(0x1483e13,29,53),(0x224a7e67,29,56),(0x1546d894,29,57),(0xc7973e7,31,56),(0x2ba798,32,39),(0xf065c38,32,50),(0x16fb761,32,51),(0x5fdf01e,32,54),(0x732e34,33,51),(0x17aa583,35,39),(0x53f25222,35,44),(0x81fbab3c,35,51),(0x5ead1635,35,57),(0x30dc2e,36,38),(0x439a6f71,36,53),(0x441e1220,36,55),(0x11bc9e58,36,56),(0x1bc6867,38,50),(0x17fa3d7,39,43),(50571,39,52),(0x6c3e7a8,39,53),(0x2b801e5,39,55),(0xc78874,39,56),(0x535a7c,39,57),(0xa1edea8,43,51),(0x4c850965,44,49),(0x5148b7d8,44,56),(0xedf2144,47,51),(0x183f6ddd,49,51),(0x8075c4f,50,53),(0x1d12b61,51,55),(0x4039149a,52,56),(0x226e897f,53,54),(0x82667c6,53,55),(0x4d55d51a,54,55),(0x327406eb,54,57),(0x3974e16c,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(75188,![10,20,20,0,-4,-6,-16,-24,-14,5,-24,40,23]),(0x40e19,![25,-30,29,0,-22,-40,35,-10,37,9,-10,-4,6]),(39253,![39,-12,7,1,19,-14,-39,6,-1,-40,6,-17,11]),(0x8cd5f5a,![1,4,0,1,-3,-4,0,3,0,-1,4,2,-2]),(0x38f90,![8,-6,28,0,-2,-36,-11,-20,11,8,-20,33,40]),(0xe1d2f,![27,-10,11,0,-32,-2,40,0,-5,-7,0,6,-8]),(0xe4a5b,![32,1,24,0,-18,5,-40,11,-26,0,11,-22,5]),(0x4b16dd5,![4,-2,-2,0,2,-2,-2,0,1,-1,0,2,-3]),(0xc6d39,![16,-17,-5,0,-25,26,1,25,-18,11,25,-40,-23]),(0x23a13,![30,-13,6,0,-24,-25,33,-8,40,7,-8,-2,-13]),(0x26458,![11,4,28,0,-1,-6,-3,0,0,-40,0,-28,23]),(0x4fed2,![30,-8,26,0,-30,-40,27,-34,33,21,-20,39,6]),(0x122b01,![22,11,23,0,-40,9,3,19,-34,8,8,-9,-3]),(0x169b33,![8,15,29,0,7,-24,-23,-1,3,-40,5,-9,26])]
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
theorem conclusion : AffineWireTree.Solves t624 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N624

namespace W113Vega13.C00.N626
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t626
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t626.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x125481cd784a2c3ba2,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020904]⟩,⟨2,0x38a30ec7894a4cfec,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020704]⟩,⟨2,0x60547f9919a7e3e0c,0x110110200100,[.raw 2 0x35d7fdf 14 0x138013401310601390203020106]⟩,⟨2,0x1f2703990b065566a,0x110121000110,[.raw 2 0x35ddfd7 8 0x134020131020304]⟩,⟨2,0x12b810c7a9c1e15cf4,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201360206020306]⟩,⟨2,0x15f89d0afe11fd0c94,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201380206020106]⟩,⟨2,0x11409605f125e30482,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x2279b0680fef3ca308,0x120100101100,[.raw 2 0x37df75f 8 0x138020133020704]⟩,⟨2,0x7011bdfc9755c6c36,0x1001200111000,[.raw 2 0x1f7f57f 23 0x13a0205351934192d052b012a0821021f021d0a193713]⟩,⟨2,0x15bbdc0c3dcb26509e,0x2001100111000,[.raw 2 0x3f5f57f 8 0x13a020135020b04]⟩,⟨2,0xaabaf20c79bad943e,0x110112000110,[.raw 2 0x35d7fd7 8 0x134020139020304]⟩,⟨2,0x19de9ec3bedb4390a,0x110112001110,[.raw 2 0x35d7f57 8 0x134020304013902]⟩,⟨2,0x131ea86c81513b2694,0x1000100210100,[.raw 2 0x1fdfddf 12 0x12f02013602230206020308]⟩,⟨2,0x4f1a1e66057bf13ce,0x1001010210011,[.raw 2 0x1f77df5 10 0x1310201040138020604]⟩,⟨2,0xcf18f5197a455aa9e,0x1100111200,[.raw 2 0x3f5f57f 8 0x137020135020b04]⟩,⟨2,0x768bae3f22d184970,0x110101020110,[.raw 2 0x35ddfd7 12 0x1340133012b060131020304]⟩,⟨2,0xebb89581bdd38640,0x1021011010011,[.raw 2 0x1f75df5 8 0x133020704013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t626.length) := [(0x327c18800c71c9a58,1,39),(0xb7f073fe0b6de450,3,15),(0x31ddeb08e52951a560,3,16),(0x3e8ec92bce2558ca18,3,19),(0x4f7a603d16ef4f348c,3,33),(0x4a78e8d81e9dd34b0,3,38),(0x373527aa456c7996,3,41),(0x42d574d686cf3532c,13,13),(0x7864a0d74e97c8f60,13,33),(0x88a2984483646eeca,13,45),(0x34c658fe4f70984146,13,51),(0x1da17dded4c80d3b2c,14,14),(0x34c658fe4f70984146,14,43),(0x19fa4707962bebe00,15,58),(0x3561c3184dbc8cc946,16,43),(0x2a7b2af94acba508b8,16,51),(0xa9ca59d7deab84abe,17,43),(0x11553c5cd3d4ae9668,18,51),(0x2b883296200e3e904a,22,53),(0xb5529ccd971194460,23,25),(0x16583ed21ca713090,23,58),(0x25ed553b29ba9e74ec,24,35),(0x122a6580ec64ac72ea,24,54),(0x840114cc261d0a21d0,24,56),(0x8f5fbd8368cd479f8,24,57),(0x2a6a450f5ba6402028,25,31),(0x4a900bc344d6e47dec,25,46),(0x166e20ec5e7d816bc8,25,52),(0x582e3d0a1bed75a25c,25,55),(0x453674b8d50f03c39c,25,58),(0x5463187ff44517640,26,26),(0x20629f85aa11788c6,26,43),(0x3dead9602d059ba426,26,58),(0x24f695fad360195de,28,46),(0x61363b317b990e5c4,28,55),(0xc46855996b13cbaa8,29,29),(0x132bd5f390df51432,29,38),(0x1e48dff6efb4d0764a,29,46),(0x1d397406d81710cf3c,29,55),(0x572396691e1c12b10,30,31),(0x4e313bd7f8514dddc,30,55),(0x1931c2dfc473504aa4,31,31),(0x27dc5dbdecccf0f82,31,38),(0x162ac518c2d50f3e,31,40),(0x41b1940c6100a70eb4,31,46),(0xc4a9f808a520fae12,31,52),(0xffabc6c969465eb0a,32,56),(0xb88adabe38befbb66,32,57),(0x28a3ddf6d9df5fb82e,32,58),(0x285ef79053ffbb14c8,33,43),(0x349a97209ed5c2133e,33,56),(0x2df01e03e4a7e26262,33,58),(0x15ade0b7249d28644c,35,39),(0x8e8d0978d1e961a18,35,47),(0xce00e235e221c1fd0,38,58),(0x97b35a9d5aedab54b,39,52),(0x7f25877f77f637bb2,39,53),(0x5c600c9003b5627c5,39,55),(0x5185e9275be1d6aa9,39,56),(0xc54ab8e887771738,40,58),(0xb8ca6d3bc9dd372c,42,53),(0x3537ed47931468756,42,55),(0x5c070598f95ab4ab90,43,51),(0x4b08c23be2d54b0fc3,44,44),(0x807b6fc016cb651a4,44,58),(0x453447babf08bd666b,45,45),(0x159352b6143f8c0f28,45,49),(0x174ad1407e4be8f2,46,54),(0xaf922d0c187f7c6e34,46,56),(0x3607e3c09ee4fe6685,46,57),(0x394d57fc22288345e9,47,57),(0x91eec36e4279cc4e94,52,56),(0x8218582d816e84c14f,54,55),(0x19ae5a1187dc903a75,55,55),(0x30cbe17053d00d61f1,55,56)]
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
theorem conclusion : AffineWireTree.Solves t626 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N626

namespace W113Vega13.C00.N627
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t627
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t627.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,73317,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12f02013a0209020306]⟩,⟨2,0x23a99,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c02013a020904]⟩,⟨2,0x1947e,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201360206020306]⟩,⟨2,75790,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020136020604]⟩,⟨2,26787,0x110110201110,[.raw 2 0x35d7f57 23 0xa360534052e052b0a23041e021a04100a031913013902]⟩,⟨2,0x24610,0x110110200100,[.raw 2 0x35d7fdf 14 0x138013401310601390203020106]⟩,⟨2,37011,0x110110201100,[.raw 2 0x35d7f5f 10 0x1380207040139020104]⟩,⟨2,52039,0x110112000110,[.raw 2 0x35d7fd7 8 0x134020139020304]⟩,⟨2,49380,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,53359,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201380206020106]⟩,⟨2,26064,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020704]⟩,⟨2,63988,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,4450,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,22810,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x139020134020304]⟩,⟨2,41382,0x1001100110002,[.raw 2 0x1f5f5ff 15 0x13901360132012f0209013a020304]⟩,⟨2,12868,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202013a02]⟩,⟨2,45522,0x110101020110,[.raw 2 0x35ddfd7 12 0x1340133012b060131020304]⟩,⟨2,16600,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t627.length) := [(900,0,0),(3133,0,1),(4787,0,2),(3506,0,3),(1531,0,4),(3248,0,5),(5429,0,6),(3052,0,7),(4535,0,8),(4181,0,9),(2427,0,10),(2962,0,11),(2470,0,12),(2195,1,1),(3952,1,2),(3319,1,3),(3520,1,4),(3113,1,5),(3640,1,6),(2971,1,7),(3116,1,8),(1678,1,9),(3188,1,10),(2581,1,11),(2529,1,12),(2672,2,2),(3061,2,3),(2544,2,4),(1675,2,5),(5386,2,6),(1809,2,7),(4390,2,8),(2852,2,9),(1786,2,10),(2119,2,11),(1311,2,12),(1550,3,3),(3303,3,4),(3128,3,5),(3119,3,6),(3088,3,7),(3115,3,8),(3105,3,9),(3053,3,10),(3076,3,11),(3118,3,12),(61691,3,38),(1091,4,4),(4027,4,5),(2636,4,6),(5227,4,7),(2262,4,8),(3436,4,9),(4344,4,10),(4553,4,11),(3691,4,12),(1575,5,5),(2497,5,6),(3176,5,7),(3115,5,8),(2979,5,9),(3441,5,10),(4162,5,11),(3762,5,12),(1946,6,6),(3125,6,7),(3026,6,8),(1506,6,9),(3014,6,10),(753,6,11),(1795,6,12),(828,7,7),(3647,7,8),(3491,7,9),(2795,7,10),(3520,7,11),(3256,7,12),(1318,8,8),(2894,8,9),(3394,8,10),(1637,8,11),(2723,8,12),(1586,9,9),(3216,9,10),(3391,9,11),(4791,9,12),(1436,10,10),(4311,10,11),(3537,10,12),(1358,11,11),(4600,11,12),(2130,12,12),(0x1afaee,12,56),(0x5c349,13,47),(40145,13,51),(0x4d192,13,56),(5876,14,39),(46556,14,54),(0x30de3,14,56),(67440,15,51),(0x56ec0,16,51),(32599,16,56),(0x1da1a,17,51),(0x436c3,17,56),(0x336fa,18,51),(51706,19,51),(39097,24,51),(0x3b0ee,24,56),(13742,25,55),(58302,29,36),(0x69ed7,29,56),(0x1875e,32,36),(0x56dc1,32,54),(36229,33,56),(69977,35,39),(0x32d666,35,44),(0x6bb9f,35,47),(20691,36,38),(0x5cdc1,36,52),(0x2fe9d1,36,55),(0x3594f,37,51),(518,38,39),(1156,38,44),(0x18d47,39,43),(12465,39,46),(22620,39,47),(40073,39,53),(36663,39,55),(43984,39,58),(0x5521a,43,44),(0x40476,43,47),(0x408bb,43,51),(0x24450,43,54),(0x11173a,43,56),(46718,44,44),(0x51ad3,44,48),(1595,45,53),(0x146fdb,45,56),(21265,46,47),(0x3213c,47,47),(0x2de64,47,51),(0x585fe,48,51),(0x25215,48,54),(0xdc867,50,55),(0x100ca1,51,52),(51935,51,54),(0x1c3691,52,56),(0x3d697,53,53),(0xc5286,54,55),(0x125128,54,58),(0x9e0df,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35806,![1,2,2,0,0,-1,-1,-3,-1,1,-3,4,2]),(91,![32,-14,40,0,-32,-11,25,-7,15,11,-15,-36,-22]),(5199,![0,4,1,0,0,3,-3,0,-3,1,0,-2,-2]),(293,![40,-11,8,0,-19,-11,-36,33,-21,-25,18,4,16]),(752,![28,-9,-9,0,40,-11,-14,-33,-1,0,6,-20,0]),(173,![15,-6,40,0,-15,-30,-10,-12,-2,18,-12,11,17]),(328,![4,38,28,0,1,-16,40,-13,12,-33,-13,-11,-37]),(0x1b57e,![1,2,4,0,-1,-2,-1,-1,0,0,-1,0,0]),(369,![7,-15,18,0,-12,18,-29,19,-26,7,19,-40,12]),(375,![14,-8,-3,0,-17,15,17,-7,-4,36,-7,-6,-40]),(36857,![3,-1,4,0,-3,-3,2,-1,-1,-2,-1,2,3]),(1416,![2,-1,-14,0,0,1,40,-14,17,-2,-14,9,-25]),(3867,![9,-21,-1,0,40,4,-9,-19,5,-31,-19,-9,10])]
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
theorem conclusion : AffineWireTree.Solves t627 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N627

namespace W113Vega13.C00.N633
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t633
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t633.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,22279,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c02013a01330130020708]⟩,⟨2,2996,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201360206020306]⟩,⟨2,75533,0x100100111200,[.raw 2 0x37df57f 10 0x12b02013b0134013306]⟩,⟨2,0x2dd5a,0x111001020011,[.raw 2 0x357dff5 23 0x13a01330130060a37052e052c052b021f021906180f0f]⟩,⟨2,0x22671,0x1000110121100,[.raw 2 0x1fd775f 23 0xa37052e052c052b021f021906180f0f013a0133013006]⟩,⟨2,61294,0x110110200110,[.raw 2 0x35d7fd7 37 0x3a93a01963601af2f01af2e01e12b012a0a290e275a1e0a1d46190a18141404f11b013c02]⟩,⟨2,0x3bbf8,0x110010000211,[.raw 2 0x35f7ff5 10 0x13a02012c0209020606]⟩,⟨2,3059,0x120010000111,[.raw 2 0x37f7fd5 19 0x13a024b331930322e192c022803270a17640f]⟩,⟨2,58191,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x1b0b8,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,35804,0x110101010012,[.raw 2 0x35dddf7 19 0xa37052e052b0a240221061d0219140f013b02]⟩,⟨2,56690,0x1001001211001,[.raw 2 0x1f7dd7d 37 0x13c0203a93a01963601af2f01af2e01e12b012a0a290e275a1e0a1d46190a18141404f11b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t633.length) := [(730,0,0),(287,0,1),(743,0,2),(625,0,3),(1666,0,4),(480,0,5),(748,0,6),(741,0,7),(760,0,8),(790,0,9),(816,0,10),(742,0,11),(576,0,12),(829,1,1),(772,1,2),(1005,1,3),(349,1,4),(1181,1,5),(957,1,6),(462,1,7),(637,1,8),(1483,1,9),(1051,1,10),(1401,1,11),(937,1,12),(7777,1,38),(0x1c154,1,45),(0x74d98,1,46),(61770,1,51),(0x18c33b,1,60),(526,2,2),(909,2,3),(556,2,4),(796,2,5),(819,2,6),(1133,2,7),(1043,2,8),(752,2,9),(680,2,10),(642,2,11),(998,2,12),(466,3,3),(548,3,4),(956,3,5),(893,3,6),(928,3,7),(885,3,8),(898,3,9),(857,3,10),(878,3,11),(932,3,12),(99265,3,18),(98328,3,32),(10190,3,40),(1043,4,4),(520,4,5),(626,4,6),(389,4,7),(597,4,8),(582,4,9),(819,4,10),(893,4,11),(516,4,12),(597,5,5),(912,5,6),(727,5,7),(769,5,8),(898,5,9),(1035,5,10),(1061,5,11),(888,5,12),(494,6,6),(957,6,7),(826,6,8),(1052,6,9),(890,6,10),(754,6,11),(718,6,12),(851,7,7),(1156,7,8),(875,7,9),(652,7,10),(216,7,11),(757,7,12),(562,8,8),(453,8,9),(723,8,10),(621,8,11),(1085,8,12),(1100,9,9),(771,9,10),(801,9,11),(272,9,12),(505,10,10),(968,10,11),(779,10,12),(676,11,11),(1061,11,12),(741,12,12),(6054,12,39),(0xb5b23,12,57),(0x1611cb,12,58),(0x5cffa,13,58),(0xb06c6,13,60),(6556,14,39),(87505,14,47),(0x2b250,16,57),(0x276ee,16,58),(916,17,39),(0x40d5b,17,44),(6711,19,57),(6513,20,39),(0x256af,20,58),(0x2702f,24,25),(27967,24,44),(0x4515e,24,47),(0x69fa0,24,60),(11093,25,39),(5838,26,39),(33682,26,58),(83619,27,47),(0x4a907,29,29),(0x42954,29,35),(20965,29,39),(0x1dc0e,29,44),(0x26f93,29,47),(0x60f7a,29,55),(0x1b566,29,57),(19235,29,60),(11167,30,39),(77114,32,55),(0x1a2d8,33,58),(0x55d8d,34,46),(0x1b8c5,34,48),(0x1635a2,35,51),(31388,36,38),(0x13ac61,36,48),(0x1e5c8f,36,51),(0x5d8c5,36,57),(0x2cc9dd,36,58),(1113,38,39),(61644,38,44),(404,39,39),(39139,39,51),(99583,39,52),(0x303a9,43,54),(71172,44,45),(0xdcc86,44,48),(41369,45,55),(0x689b1,46,48),(99913,46,54),(0x5b90f,46,55),(0x2bb84,46,60),(66533,47,54),(0x23550,47,57),(0x4abff,50,51),(0xaf3ff,50,52),(0x99c13,51,54),(37848,51,55),(0x513b3,51,60),(0x9e0d6,52,58),(0x13a7ad,52,60),(0x8f7ea,53,58),(0x81843,54,58),(0xfc160,55,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(155,![6,11,19,0,-5,-21,-22,14,3,21,-40,-6,28]),(1462,![3,17,-6,0,2,2,5,-5,-16,40,1,2,-22]),(679,![9,-28,19,0,-13,-28,9,40,21,10,-14,-35,-9]),(566,![0,0,0,0,0,3,-2,3,-4,2,-2,-1,1]),(1370,![1,-23,3,0,-6,5,5,40,3,2,-1,-31,-21])]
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
theorem conclusion : AffineWireTree.Solves t633 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N633

namespace W113Vega13.C00.N634
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t634
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t634.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x49364435398174a1b0,0x110010000112,[.raw 2 0x35f7fd7 8 0x13a020132020604]⟩,⟨2,0x7e9484e12dd6d3f90,0x110010000211,[.raw 2 0x35f7ff5 10 0x13a02012c0209020606]⟩,⟨2,0x6fe8e0d5b3bda732e,0x210010000111,[.raw 2 0x3df7fd5 8 0x13a020130020c04]⟩,⟨2,0x4ca61745cd879f67e,0x210010001111,[.raw 2 0x3df7f55 12 0x1390201370130012f020908]⟩,⟨2,0x11991ec57c3d96bb54,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13a020c04013002]⟩,⟨2,0x167c7a556fd764e4c5,0x110101020110,[.raw 2 0x35ddfd7 12 0x1340133012b060131020304]⟩,⟨2,0x128575534bf44a31b1,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,0x2ff48678fed3b4bc66,0x1010010200111,[.raw 2 0x1df7fd5 30 0x3c3a50375f2f2d2e012a0a240a23081f061e061c1819301601a519013002]⟩,⟨2,0xd0527830abdef786,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020704]⟩,⟨2,0x2527d506ff53500ad4,0x1000110121100,[.raw 2 0x1fd775f 23 0xa37052e052c052b021f021906180f0f013a0133013006]⟩,⟨2,0x1bbed8256acb4da19e,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0x1022779f46963b61da,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020904]⟩,⟨2,0xe5d3ce7f243e45388,0x100101111200,[.raw 2 0x37dd57f 12 0x12b020604013c013b013306]⟩,⟨2,0x207d3960ed2a191ff6,0x102101111000,[.raw 2 0x37dd57f 10 0x13002013c013b013306]⟩,⟨2,0x1cbcf6243bd8bf7dc5,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x443e5e675d443756f7,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,0x1e3d6ee3ec84e57f03,0x111001020011,[.raw 2 0x357dff5 23 0x13a01330130060a37052e052c052b021f021906180f0f]⟩,⟨2,0xe3750ae0718700b9,0x111001021011,[.raw 2 0x357df75 25 0x1390133013006053c053705310a2f0220021f021904180f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t634.length) := [(0x3bced8d24f4070aba,1,38),(0xe17f56f71b19b8bec,1,39),(0x68e909175e9b4dbdba,1,43),(0x1357c32dd4c16ece24,2,39),(0x390e9525ed4d60626c,3,40),(0x14a7ecb49f3c8e344f,3,41),(0x136f561bfdfd2a2ef9,3,42),(0x71aaef55e8af325dd0,13,35),(0x3efaf4d437a9b541fc,13,44),(0x838683de40a0772674,13,47),(0x3d8ae561a35c8bc18,16,51),(0x1d5f94aef8c4354210,16,58),(0xe7a739b804a490a82e,17,44),(0x1f47ecb18ce78adf26,18,55),(0x78c670c53b10d9b96,19,44),(0xde96fbbf5cbb62163e,19,51),(0x2b8cac8cea5ee203a8,19,55),(0x3b5b20096397f67da8,20,46),(0x5dd2a71a835748e974,21,60),(0x252bb741c6c1ded0ba,22,51),(0x46851375f0a1361708,22,60),(0x259bfe3f80902a8ea0,25,35),(0x8c52f9e4372562876,25,39),(0x75da112f0e871f66cc,25,44),(0x58a88d5422aa1e79fe,25,46),(0xcb13e3c69a8ea9d4a6,25,49),(0x2baa07eaf1e2d41556,25,59),(0x10d279da9d7a275bc4,26,35),(0x411ffe7089f5a68b7e,26,44),(0xd88a4210e7131d55b4,26,51),(0xa93c607fffaf9278ac,26,57),(0x23d3c43be5209a7dc0,29,29),(0xc2b68debc5e14a401c,29,47),(0x10c56ba9128e461fece,29,48),(0xb6c51b12b2ecae1c50,29,51),(0x26f0e7804b40a564ae,29,55),(0x12d944b16b41447cae2,29,60),(0xf55e96d063a25aef8,30,51),(0x20b981a9a72f83154,31,46),(0x45c40148f8e2732362,31,55),(0x198b3cb2bd1d668a064,31,60),(0x9b020a9b45d4bb16b2,32,51),(0x487ff8f32a8f558fc0,32,54),(0xcaa5d04ad4b286a732,33,55),(0x1d01f16da6c401d2b6,33,60),(0x12020f9aa2309425e52,35,51),(0x3eba62a0fa45ee0e2a6,35,60),(0x5d7c171fdb7d910da,36,40),(0x897499657da67fcb5c,36,46),(0x53810056d9d2f6217,38,50),(0x17683876168e39204,39,39),(0x3d79bbb5ec115b9e98,39,43),(0x1b6703c57cc1230ad,39,46),(0xd21f1c55921239cf,39,47),(0x613eeab87ba32358,39,48),(0x2eb9e653167ba32a06,39,51),(0x136ef7537865b8451c,39,52),(0x16224909fb7966fc07,39,56),(0x12e021d3ccead27f46,39,58),(0x359fa27497f1be9801a,43,43),(0x309111e2b03d9203f76,43,57),(0x10c5efab6a493a43710,46,46),(0xc25d17466028df7efa,46,53),(0x3591f41035c75cece3,47,57),(0x2335d68deaa5cd0ad50,47,60),(0x358e6dc4fb6a659ea4,49,53),(0xaf8d119e73c62b528d,49,59),(0x4c08395823be88140,50,55),(0x2818bac4fe3606b4348,51,57),(0x42a3f7cf5b8719cde5c,51,58),(0x5aa7b6ae8270074d60,53,54),(0x76b239fe97d4cf6e3a,55,57),(0x14e24fc63b7432ca82a,58,60),(0x4d74d9e7de882cd4a50,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t634 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N634

namespace W113Vega13.C00.N635
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t635
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t635.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4e8a30ff613508dddfb6c,0x210010000111,[.raw 2 0x3df7fd5 8 0x13a020130020c04]⟩,⟨2,0x2062b8f91cc879af44a6e,0x210010001111,[.raw 2 0x3df7f55 12 0x1390201370130012f020908]⟩,⟨2,0x400cc1e753085ee44a9e0,0x1201101110000,[.raw 2 0x1f5d5ff 12 0x1370130012f020908013902]⟩,⟨2,0x4d2c632e366c0177a116e,0x1010010200111,[.raw 2 0x1df7fd5 30 0x3c3a50375f2f2d2e012a0a240a23081f061e061c1819301601a519013002]⟩,⟨2,0x9554e791db83206735990,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020904]⟩,⟨2,0x6b1cff6bb0e71446c0392,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13a020c04013002]⟩,⟨2,0x3cc619c5efefe0bec7bb2,0x110101020110,[.raw 2 0x35ddfd7 10 0x13b0202040131020304]⟩,⟨2,0x6790eb44f5da237a867a4,0x110101021110,[.raw 2 0x35ddf57 10 0x13b0203020206013102]⟩,⟨2,0x3fb031415cd0f3d273f68,0x101101211000,[.raw 2 0x375dd7f 30 0x130023c3a50375f2f2d2e012a0a240a23081f061e061c1819301601a519]⟩,⟨2,0x406a3e42f4a49025e31b4,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x1d776a431b941789d1276,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,0x121dafac927e47a96f7a6,0x110121000110,[.raw 2 0x35ddfd7 8 0x134020131020304]⟩,⟨2,0x46316c78f4e06ba011e66,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0x5e83d618901188d905bc,0x1001010121101,[.raw 2 0x1f7775d 10 0x1310203020206013b02]⟩,⟨2,0x1535d915b885230ba3e4e,0x111001020011,[.raw 2 0x357dff5 23 0x13a013301300605390537052c0a240220021906180f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t635.length) := [(0x36283dcb8a2346c51a150,1,39),(0xd8f003a33032bbf7d9b9e,2,39),(0x27258b7455563b35af25e,3,40),(0x78d07d958887a7dd733ec,13,35),(0x578e6a66c50c73e0b00e,13,44),(0x3bce4ccb4b4e60d407a30,13,47),(0x1041b3c2f141f56e43e87e,13,57),(0x38e7ff4198f7952ad267a,14,44),(0xc0c6a4fac20982959c148,14,51),(0x103ad38dd90686d1836966,14,59),(0x8d5f436db152dd61a423c,15,57),(0xd7c066ea462895162d4de,16,44),(0x19f47e5d9cc0687faba16,16,47),(0xa4e5d40fc6c7397975eb8,16,57),(0x108a7bfb97648eb2b924,17,29),(0xeb4b877461ea331a3f85a,17,44),(0x67fd86379f1ba15d298e2,17,50),(0x77cef9d46397b86ccf15e,17,57),(0x22204c0d6feb64b603194,18,44),(0x2394072d74b2c2582aa8e,18,59),(0x136e577d89a5f767622d86,19,44),(0xe43736f323d0561c16a42,19,51),(0x4be06f0c0c8021475677e,19,59),(0xf1618e7d7264ba5ff15ae,20,46),(0x1576669f171f725e126a2c,20,53),(0x109967469833d81965c10a,20,58),(0x9a14ecffadecde5884e1e,21,54),(0x1b72f8253dfaacf00213fa,21,59),(0x87920e1a850e42c2a19ac,23,46),(0x2d17a768e1dc73c49f0f6,23,54),(0x2eccf4ce4927d7a839418,24,35),(0x27e6c8bf3a3e64cbd3ff6,24,46),(0x6fa459249cc8f63dadd06,24,47),(0x3ed9d6f74cbc4d19836b6,24,50),(0x51de1af897c8dcbf0cb8,25,40),(0x3e991a938a1bad3adec34,25,46),(0xb98544669a76431ce0984,25,49),(0x97bed2005163c13786002,25,55),(0xd91fa26a100f99febb9f0,26,35),(0x530333bfd6f2ef461c3ba,26,47),(0x14b998666b303c353c1390,26,51),(0x1b6b93ef1dba03b94056c0,26,58),(0x7f0d1acf1ec0996b037e,27,39),(0x13e6a7a3b9f00831043c0,29,29),(0x69e24b2fa68c296c951d4,29,32),(0x14770af06d8ba791ef88d8,29,35),(0x9d555c18a40c91fe4a1fc,29,43),(0x155fccf9273e7f99db9a0c,29,48),(0x17b8527cf61da748c29fd2,31,45),(0x7f850a6ce58738ba1f46a,31,46),(0xf4caa2b15d26dd33957f6,31,47),(0x3a6b7d8dcb52e4b7e875e,31,54),(0xad7683906b4a297fb798a,31,55),(0xe903f8bd7aa25eaecaae4,32,59),(0x8386c4a360c85731a8498,33,51),(0x193a2081fc553bd424c2bc,33,58),(0x1d7ea7bcee2a05c0cec528,33,59),(0x347bbe3503f2fb43ab986,35,39),(0xbb89897f4f8c62337494,36,40),(0x13bf22ce2abd9ec0844f8,38,50),(0x1e9d628c6e347e968254,39,39),(0x39d33fc7b69e1119bd919,39,43),(0xe25fbcb62e6eb22322a6,39,47),(0x3aa6074f2ef3ed1172ad5,39,48),(0x3ec0db261becd91c21896,39,51),(0x2f40f78b463cfaff65ff7,39,56),(0x10f23bc238426cab3122a,39,58),(0xad04728cd4cd2c48c4aa,40,50),(0x6472388b591dc3188f10,41,58),(0xa4fe8a0c5d727f05a4db,42,59),(0x18910fff164ef51640d309,43,43),(0x5b113216e52b28974ff3a,43,50),(0x1dc4a5bcbea2dcf5d7696e,46,46),(0x9f0e9a780780a22a62259,46,54),(0x11577c6f9d01df56e6588d,51,58),(0x17f5680abd99b47d08ef2c,53,54),(0x8aa31d8cd9bd2811a8ddd,55,55)]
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
theorem conclusion : AffineWireTree.Solves t635 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N635

namespace W113Vega13.C00.N640
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t640.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,86662,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020904]⟩,⟨2,45662,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020904]⟩,⟨2,0x1a427,0x110101001112,[.raw 2 0x35ddf57 6 0x13b02013102]⟩,⟨2,13670,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x23990,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,0x26318,0x1000110121100,[.raw 2 0x1fd775f 19 0x5390537052c0a240220021906180f0f013e02]⟩,⟨2,80886,0x1001001211001,[.raw 2 0x1f7dd7d 8 0x13d020134022204]⟩,⟨2,0x2a874,0x2110010000111,[.raw 2 0x35f7fd5 39 0x643e01c83c0b913904d83702ac367d3301e1310af82f082811271e1601f00e1e0d0cc01b013a02]⟩,⟨2,25796,0x1101001021011,[.raw 2 0x177df75 10 0x13c0201340131012e06]⟩,⟨2,6216,0x1210010000111,[.raw 2 0x1df7fd5 39 0x643e01c83c0b913904d83702ac367d3301e1310af82f082811271e1601f00e1e0d0cc01b013002]⟩,⟨2,11218,0x1010010200111,[.raw 2 0x1df7fd5 28 0x3c393c3719361e35552f372e022a1e2446231619201601a517013002]⟩,⟨2,0x239e1,0x111001020011,[.raw 2 0x357dff5 19 0x13e0205390537052c0a240220021906180f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t640.length) := [(1738,0,0),(1746,0,1),(1710,0,2),(1240,0,3),(3314,0,4),(1835,0,5),(2068,0,6),(1984,0,7),(1574,0,8),(1513,0,9),(2019,0,10),(1585,0,11),(2092,0,12),(2046,1,1),(2730,1,2),(2432,1,3),(2082,1,4),(2321,1,5),(1164,1,6),(1620,1,7),(1296,1,8),(3875,1,9),(689,1,10),(2909,1,11),(2920,1,12),(0x7ff98,1,45),(0xb75d9,1,61),(0xd0740,1,62),(1343,2,2),(2386,2,3),(1850,2,4),(2102,2,5),(2220,2,6),(1850,2,7),(2355,2,8),(2693,2,9),(1845,2,10),(2455,2,11),(1990,2,12),(1446,3,3),(2380,3,4),(2716,3,5),(2360,3,6),(1084,3,7),(2381,3,8),(2201,3,9),(2867,3,10),(2745,3,11),(1186,3,12),(1977,4,4),(2006,4,5),(1488,4,6),(1292,4,7),(1711,4,8),(2163,4,9),(1273,4,10),(1945,4,11),(1694,4,12),(1289,5,5),(1475,5,6),(2608,5,7),(2023,5,8),(2821,5,9),(1964,5,10),(2030,5,11),(2398,5,12),(1653,6,6),(2438,6,7),(3400,6,8),(1191,6,9),(2757,6,10),(2183,6,11),(1924,6,12),(1637,7,7),(1923,7,8),(1689,7,9),(3411,7,10),(1481,7,11),(2428,7,12),(0x2d14d,7,47),(1633,8,8),(1205,8,9),(3279,8,10),(2309,8,11),(1155,8,12),(1894,9,9),(1360,9,10),(2578,9,11),(2333,9,12),(0x195d1,9,36),(68925,9,39),(0x2c03c1,9,47),(1338,10,10),(1850,10,11),(2167,10,12),(1472,11,11),(2481,11,12),(1721,12,12),(0x55671,13,47),(12617,13,57),(0x3e1f2,13,61),(12819,14,44),(4300,14,54),(0x221c0,14,58),(0xb2cde,15,57),(0x763db,16,47),(18637,20,48),(0x4f0c7,24,35),(0x80332,24,61),(21304,25,39),(10326,27,39),(0x274df,27,47),(0x1cce9,29,29),(53879,29,54),(0x9b033,29,57),(0x448d7,29,61),(0x2bf3c,30,47),(32864,31,47),(0x18c12,32,57),(0x23504,34,62),(0x256134,35,51),(0x1599b9,35,60),(0xdeac0,35,62),(40977,36,38),(0x23575,36,45),(0xd62f0,36,62),(29867,38,47),(27355,38,57),(2000,39,39),(36978,39,46),(71315,39,52),(16847,39,53),(36259,39,54),(30342,39,56),(0x1c111,39,57),(14841,39,62),(0x3928b,43,46),(0x50c78,44,48),(0x461ca,45,55),(0x2acbb,46,48),(0x37055,46,54),(1116,46,55),(0x4a651,46,59),(62398,46,60),(0x52777,46,61),(0x1a099,47,48),(0x5b2e5,47,52),(0x388fc,47,54),(0x3259c,47,57),(0x1113e2,48,58),(0xd3c44,51,54),(0x30cc0,51,55),(0xd12b5,51,61),(0x74d55,52,54),(0x2abc6,52,57),(0x1db04a,52,61),(0xe39ec,54,56),(0x15c05d,54,62),(0xdb503,55,57),(0x11a59a,55,61),(0xd7a87,55,62),(0xa0f0f,57,57),(0x4b7a2,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(41569,![1,0,3,0,-1,-3,2,1,2,1,-1,-4,-2]),(84,![1,-40,-17,3,-6,1,21,13,17,-38,34,-5,-6]),(2169,![4,-12,-9,-3,-6,20,-22,40,-14,13,-3,-24,3]),(296,![9,-36,13,-17,-18,-26,38,22,40,-25,15,-26,-28]),(1119,![8,22,11,6,-1,-40,-1,-28,27,12,-1,-2,19]),(923,![11,-16,-1,30,-7,-7,-20,39,13,18,-40,-13,12]),(398,![12,6,-7,-37,-16,-9,3,19,-17,-9,0,-3,40])]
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
theorem conclusion : AffineWireTree.Solves t640 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N640

namespace W113Vega13.C00.N641
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t641
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t641.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xa50c7a65b75614aecf9f394,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020138020904]⟩,⟨2,0x2ecc7800212df878d72a80cc,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020904]⟩,⟨2,0x146fcf5b76125f7d26a4e428,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020704]⟩,⟨2,0x285818c6c3ac771cc69f1da0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b020137020904]⟩,⟨2,0x381724608cccb97712ab0318,0x1001010110002,[.raw 2 0x1f775ff 6 0x13102013b02]⟩,⟨2,0x129f01134bbe92be53bd5c80,0x110101001112,[.raw 2 0x35ddf57 6 0x13b02013102]⟩,⟨2,0x1e8dba730c8e052bb727f9b4,0x110201010011,[.raw 2 0x35fddf5 21 0xa37052e052b0a240221061d0219140f013e020904]⟩,⟨2,0x5cbe37a9ed7a506d0263636,0x1101001021011,[.raw 2 0x177df75 10 0x13c0201340131012e06]⟩,⟨2,0x4795e196dff3805f34eece64,0x1000210101100,[.raw 2 0x1ff775f 22 0x13e02012a01290128012701261421461d141a01af11]⟩,⟨2,0x29457c612dcbb35078a53bbc,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13e02012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x24da02e72b681306c9dad90,0x1001210101100,[.raw 2 0x1f7775f 21 0x13e0209040a37052e052b0a240221061d0219140f]⟩,⟨2,0x1517392d92ebac0d7bbf18,0x110101021110,[.raw 2 0x35ddf57 10 0x13c0134012e06013102]⟩,⟨2,0x7245db1de8b01ffd93e7f4,0x111001010211,[.raw 2 0x357ddf5 12 0x1380133012b020908013e02]⟩,⟨2,0x412babd82c48d2d1372a454,0x111021010011,[.raw 2 0x357ddf5 14 0x13901340133013101300a013e02]⟩,⟨2,0xe35ebcd740860748663af18,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013e02]⟩,⟨2,0xdbcc7ee7315ff95a0796d34,0x2111001010011,[.raw 2 0x357ddf5 38 0x2933c0293391937029333193102de2f08280927032602de2301961d320e280d04f11b013e02]⟩,⟨2,0x22f90e5a20f671d1816698d2,0x210010001111,[.raw 2 0x3df7f55 28 0x13902193c4b374b3101963001962f012804271e1d0a11140e01c815]⟩,⟨2,0xdbee862727c20fb88b83954,0x110020001111,[.raw 2 0x35fff55 10 0x13902013a0134013106]⟩,⟨2,0x204baea737caa7e3f9252a94,0x1010010200111,[.raw 2 0x1df7fd5 30 0xf3e3c393c370a360f35462f372e022a2823061d16191a16018719013002]⟩,⟨2,0xb0a828ef0c3e0100e7892e8,0x1010010001112,[.raw 2 0x1df7f57 18 0x13e0139013306013d013801360130012f0a]⟩,⟨2,0x1360f4313466148a4ad6e602,0x1001001211001,[.raw 2 0x1f7dd7d 8 0x13d020134022204]⟩,⟨2,0x1c705c22b7fa7f733db9be1c,0x1010020001111,[.raw 2 0x1dfff55 14 0x13e013901330601340131013006]⟩,⟨2,0x3b7c743dcf5fb3240168706,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0xdc37651012a60d26df1f64e,0x1011010200011,[.raw 2 0x1d77ff5 16 0x13e0136013302230801350130012b06]⟩,⟨2,0x2931260a49eca0fd8d8020e,0x1011011200011,[.raw 2 0x1d75ff5 29 0x53e143d0a3714360f3505310f2e01271423041d061902152319012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t641.length) := [(0xa46ff9ab38becdc016b3b3c,1,42),(0x1f7a21b38626d264d92b7290,2,39),(0x9b45c3e5a302003193dbce56,13,57),(0x257ff3d6e0902c5c7926f466,13,60),(0xa6d48b1a1ad9bf7fde3c8af6,13,61),(0x8c8f2de67c7ab933580005a,14,39),(0x49ecd430dab745f157bdebe0,14,55),(0x76bb954c291ba816908a078,14,57),(0xede58579b416e7ab0715c4c,14,60),(0xc5f695c9286e65b1e44ae4fe,15,57),(0xdb2e03bfe8c61c3a0e0d576,16,47),(0xfcdf7f0188b2f885c253514,17,29),(0x564ef65ed4bab414e099a024,17,43),(0x176d51466658823b4785a2c,18,60),(0xa5084fe50dc0a91f2407182a,19,47),(0x2a669cffa47eda9d5554025e,19,60),(0xc4e2ba1887c543dc83c004c,20,22),(0x301371c080b4856cad66fe78,20,46),(0xc978ba5433efbc9c8d13244,21,29),(0x1930d85833365fa5d6c24704,22,25),(0x8c39518c82cc860d83eadc88,24,35),(0x9e354fcf5cfd77580e2baf2,24,39),(0x2b8965e06cad94a72bf167c,24,42),(0x493093f3adb4c1aaa91b917a,24,47),(0xf84ed4c32474d9a3d6d6a48,25,25),(0x673a82b8d89814a0c7f9268,25,40),(0x78cc94e04c73ead07dc04cc,25,42),(0x9e8e06c18d3f3bd56b2e0a2,25,50),(0x3746ab98279901bca62a940,25,54),(0x61ea59bee96b2fe3dcc54e4c,26,35),(0x53cdf338d79b81749b2a808,26,47),(0x21bdfd0efc958ab4533ef0c,26,55),(0x2731c09bae4043d260ab6a84,27,29),(0xe18b54ea5dcece38678324,27,39),(0x4ca17e09b0fd9ce94d2d4fa4,28,29),(0xa4e586c51fd4a3979fe9b6,28,46),(0x1e8e5c818202ec3b36fea2a,28,51),(0x332e27c1851fe6dd839a21bc,29,29),(0x1e7c13d91560a54c2c53be00,29,32),(0x3abd2347b5c3f9d5af3355e,29,42),(0x4aa84a5b09bdc72fc4fdb310,30,46),(0x31996358415f99cf99aa8848,30,51),(0x94966376c6c7ff46746218,32,33),(0x112289a90246491c8972e348,33,35),(0x3399f664c5d6acf69d952364,35,41),(0x1936f76d2e8123295fcfca5,38,43),(0x112d390ebc2ba64ee0cd9dd8,38,48),(0x486689eef0d13a1ad3a40cb,38,57),(0x1997f4123f64cd2f7d61e529,38,61),(0x18bfab57b528185e5edfd67f,38,62),(0x58de119ca5446ede8d1927,39,39),(0xfa13bea728df6be6a65fcfb,39,43),(0x6472a38ba7eaa937de38fb,39,47),(0x38ef5f5f1b34073643c0218,39,52),(0x12f47e89cedf4797c541a5c0,39,56),(0x76d860aca4c38e8db23d1dd,40,46),(0x16d7e4778f9d5b17e85e407,40,47),(0xa5bc571e5f7192d3cee0d7,40,52),(0x89a42d5b7f4e64bca0d3ed7,40,57),(0x111104a2a5e975b210ed68c8,40,62),(0xb47d4e99dbb84973b7e5e2,41,47),(0x8ecfaae33f447d998359c8f,42,46),(0xb502328266e5d78454029b8,42,51),(0x1534c36fe47c24d1be006d96,42,57),(0x89078bd5a955402c55a74c3b,53,57),(0x2bb2a23dc44d594cc86fb213,55,60),(0x556381a4cbddb5858035befe,60,60)]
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
theorem conclusion : AffineWireTree.Solves t641 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N641

namespace W113Vega13.C00.N642
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t642
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t642.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3075ac149ef2353e0de712,0x2110010000111,[.raw 2 0x35f7fd5 35 0x4b3c04bf3901e13764364b336431048d2f0328072732220a1d640e0a0d04f11b013a02]⟩,⟨2,0x5d89664f31dd4e9e44ad0e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13802013a02]⟩,⟨2,0x6795fcb29dc9c18b192424,0x1010010200111,[.raw 2 0x1df7fd5 28 0x3c393c3719361e35552f372e022a1e2446231619201601a517013002]⟩,⟨2,0x475b453c2cd8cfc54c3efc,0x1210010000111,[.raw 2 0x1df7fd5 35 0x4b3c04bf3901e13764364b336431048d2f0328072732220a1d640e0a0d04f11b013002]⟩,⟨2,0x3c7e3a22adc5cfe869da34,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02013d013901380233013102300207020f]⟩,⟨2,0x1f2cf80c7cc06bfd260a32,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020704]⟩,⟨2,0x1f4f56eb6620f55ce99c2,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020904]⟩,⟨2,0x7cd7312bb8b1466bf1851a,0x1001020111001,[.raw 2 0x1f7f57d 10 0x13a0139013106013402]⟩,⟨2,0x1647387670ed3150bf4664,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13102013a0139013406]⟩,⟨2,0x7a795610956a43db8303d6,0x110101001112,[.raw 2 0x35ddf57 6 0x13b02013102]⟩,⟨2,0xcf9f17a20bea169d93878,0x1000110120100,[.raw 2 0x1fd77df 25 0x53d053705310a2f0220021f021904180f1101390133013006]⟩,⟨2,0xf5fb0fb5e00eda1551c4e,0x1101001021011,[.raw 2 0x177df75 10 0x13c0201340131012e06]⟩,⟨2,0x224a71575aefe51fdb0af8,0x1001201111001,[.raw 2 0x1f7d57d 10 0x13a0138013206013d02]⟩,⟨2,0x32bf9173c3e8ab25dc5184,0x111001021011,[.raw 2 0x357df75 25 0x1390133013006053d053705310a2f0220021f021904180f11]⟩,⟨2,0x30abd85a9ff679b855f4aa,0x101101211000,[.raw 2 0x375dd7f 28 0x130023c393c3719361e35552f372e022a1e2446231619201601a517]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t642.length) := [(0x4056dbc5f725d11fb35a1a,2,39),(0x1e3e126c019042ae460a3b8,13,35),(0x43276403b9d1f6f988452,13,47),(0x12acbfc0c8e7c5df4f42ce,13,51),(0x19827064e2edfae1dde0104,13,57),(0xe4a94e362f84282e71b2dc,15,47),(0x168168fb729ef96f8f16020,15,57),(0x26fbde81becf5851223b254,16,57),(0x4006675c1bf058e04d1706,17,47),(0x7bbf971f1014ec459b242a,17,61),(0x94513eaa9297b5282716dc,18,61),(0x8723654997ba2f87e80230,19,47),(0x1971010abb2df1815dc838,19,51),(0x7b17f46358d7a75af6cef4,20,46),(0x8801c7ae028f5cbf33786a,20,57),(0x1fcd9b258fbd1994b9858b0,21,61),(0x198b4977426cca740db058,22,46),(0x1038e0f8259a39b2a899cca,22,51),(0xac9bb3589a4c6c8ba41306,22,61),(0x2b79198c55e7b1f8318f8,23,46),(0x993767aaf42566845451e,23,54),(0x11586fabaf1c0108a932660,23,55),(0x2ae9072d086822446d9498,24,46),(0xa98798438e068cd416f9ec,24,47),(0x1c66f3f77fc40c3d5bc1ea,25,39),(0x28662023a264cfa6d67046,25,45),(0xcc40090bc57b330d4635d2,25,46),(0x97117f1ddba2a703a7e6a8,25,47),(0x2502dc74a4f07019654cafc,25,49),(0x8050682ce739460b297264,25,51),(0xa45bd63f2d66b4fde43ac,25,54),(0x6bd8ea7c3c8ac5890bde72,25,55),(0x84e62b4f6b0ea925550748,26,35),(0x2cbb6cbb7d65f4147982a8,26,47),(0x1348d73be4fe5ce8f3d6a2a,26,51),(0x166ac0afaa931775dde7ec0,27,61),(0x5b6b1772d9043b6ac2d714,29,35),(0x370d376d984e3bcd72d52,29,40),(0x20aafd5d685e11b8a64cb50,29,48),(0x58eeab43ef6cd926e65dba,29,49),(0xb42cef4676edd8346475c0,29,55),(0x10db77baee78f326a75f72,30,46),(0x63cf3b1b71f72631d7a966,30,47),(0xe22e91005946d1136896c,31,47),(0xc9a4c8dd91601b83bd902a,31,55),(0x93086743814483cb22f64,32,35),(0x12d31fcf0338daa659fec46,33,51),(0x72d3f8fd21023fc6a7716,35,38),(0x1b73e1a3535a27836394ca,35,39),(0xecef824b79e3c92a4fa08c,35,48),(0x1027ac5e2ec899c0bc09efc,36,45),(0x6d95a6d1c2b2176e086ec,38,47),(0xbc969523a26001c618066,38,50),(0x18ab0f4f4a8acd7bf1b29,39,39),(0xd8ad585edf006798d3fc2,39,43),(0xd4f312a6bd0e497eddafb,39,44),(0x28c31fb2368caa975f493b,39,47),(0x3fbe1b71fe89b4206f934e,39,48),(0x1ff381a96e8b88775d9769,39,53),(0xc30f0b6e248ee70510012,39,60),(0x4d31cb67420169ee2d971,40,46),(0xb0e9b706616482dd25fd7,40,58),(0x1cdcc8c696fde9d4a4565f,41,51),(0x212747fbea8c87721205f2,42,51),(0x107286aecaff8347fab9f62,43,43),(0x327391d68bd449f065fbc35,45,58),(0x17a7f9f7b17de0a4da4f3db,45,61),(0x11ffd21ad0cf7e6061c55ce,46,46),(0x472373d0a543dbe7008f79a,47,60),(0xd6533ee027420486a76704,49,49),(0xe99d5a8a9c5af02bb3e37f,49,54),(0x1a012ed154378d1d2d1312c,50,55),(0x1195b3202581d040dc14dca,51,55),(0x24a4da619224410cc718e63,53,54),(0x32540399b6afa9238d8ca3,55,55),(0x2664d61f21bee63b899f1b2,59,61),(0x18b309bbe36a18598abef34,60,60)]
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
theorem conclusion : AffineWireTree.Solves t642 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N642

namespace W113Vega13.C00.N643
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t643
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t643.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x89f70781c224b588,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020904]⟩,⟨2,0xbdb3e414bee6c1b8,0x2000100110100,[.raw 2 0x3fdf5df 10 0x12f0201370209020306]⟩,⟨2,0x119f35b4fe0759c1e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020904]⟩,⟨2,0x2c82d57209a80b744,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020138020904]⟩,⟨2,0x35873da2f42f6a922,0x110101001112,[.raw 2 0x35ddf57 6 0x13b02013102]⟩,⟨2,0x8c58167ece282c70,0x100100121100,[.raw 2 0x37df75f 19 0x12b02053c0a33021f02190218040d0a030f0f]⟩,⟨2,0x3181c8462d225c10,0x110121000110,[.raw 2 0x35ddfd7 8 0x134020131020304]⟩,⟨2,0x12d4da187ff25c514,0x1001010110002,[.raw 2 0x1f775ff 6 0x13102013b02]⟩,⟨2,0x73f4f2e20c0b349c,0x1001010120001,[.raw 2 0x1f777fd 12 0x1310201340133012b020308]⟩,⟨2,0x11ec7cf6986b50008,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,0x2ddedab6b95c5e51e,0x210010001111,[.raw 2 0x3df7f55 12 0x1390201370130012f020908]⟩,⟨2,0xb23e6ada5c871298,0x120010001111,[.raw 2 0x37f7f55 33 0x1390202933c02933a03db3302932f052906280b2708260196233c1d321c05ee17]⟩,⟨2,0xbd40ef5124b15c5a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13802013a02]⟩,⟨2,0x45eee36a7d01b99c,0x2110010000111,[.raw 2 0x35f7fd5 12 0x1390137012f020908013a02]⟩,⟨2,0x36446075a5a9b4e2c,0x20110101100,[.raw 2 0x3fd775f 10 0x13c0203040133020b04]⟩,⟨2,0x12605aa6a1a6ee80a,0x1010010200111,[.raw 2 0x1df7fd5 38 0x5bc3c058a390881370a942f0b2a0929058a2301f021141d028419058a16141311e319013002]⟩,⟨2,0x3de879af620a91da,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0x117c0fde41e13b1ca,0x1121001011011,[.raw 2 0x177dd75 12 0x13901330130020c08013c02]⟩,⟨2,0x1b94f4098ef64b5bc,0x1020110100100,[.raw 2 0x1fd77df 40 0x4f13c03903732357d3305a32f01af2d0b280c270226321846163c14140e08e51b01390133013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t643.length) := [(0x31573f2b2f7de8180,1,14),(0x454ccf4e19985939c,1,21),(0x3e8ef1bbe235e2710,1,22),(0x85f750cb860f4a090,1,59),(0x13c05a86ed7328e798,2,29),(0x6ccf16cabb267b1b0,2,39),(0x15ee66ce422fbd2e0a,2,55),(0x45bd19f2748251c9a,3,38),(0x2b30eb8eabe042ee,3,39),(0x567f3750ccd16c20,6,39),(0xf796a078f6d22b46,9,39),(0x29f84f316057b720,13,35),(0x40619ca412a692d10,13,50),(0x85038e9abb7f4b5e0,13,51),(0x36c1d3221cde97bd8,14,57),(0x1242daa674ff3a08,15,47),(0x405f131624e59c608,15,57),(0x2d91d0ca831d35688,17,29),(0x91670687d8e652148,17,47),(0x42a0a20beba052cca,19,47),(0x40e16ef159c6e4410,20,47),(0x8b9bd1bd8e285cc2,21,55),(0x27d26faf56c386f3c,22,47),(0x36d1c59fd4ecb2b0e,22,57),(0x2994d7784204ead5e,22,60),(0xe8f1246116b502ac,23,29),(0x23063996f1fe0f7104,24,35),(0x30575d6c0bb1916a0,24,50),(0x6a90963ee82beb2b0,24,51),(0x104d170ceb2b15af44,25,35),(0x91398593141fcf00,25,50),(0x764885649fb097d6c,25,60),(0x50dca4b441c6aba,26,39),(0x5f141a0ddcdeac9da,26,47),(0x84acc5d1772461a44,26,57),(0xc94fd7fbcc7fd6dc,27,29),(0xb61c169d985255ec,28,29),(0x19f3e4bc2a5b8aadc,28,48),(0x20db716bb8bbc542,28,60),(0x2a009572e3eea9364,29,33),(0x7ec858186189707e,29,51),(0x541c29b02c2cf17a,29,53),(0x47958f57f21260d56,29,59),(0x4ae0e2c46b4f49268,30,60),(0x2e6255b082cce9328,31,57),(0x2305fdf1774a6bc86,32,44),(0xd88b04ab062fefeb8,33,44),(0x3c704ff484c170bb6,33,57),(0x571fe2fbb6ea93494,34,43),(0x12115f882dd5b0b04,35,41),(0xe4fbc9af0975d8f26,35,52),(0x3037b9c14b0cf5c2c6,35,55),(0xd82a256226e3d7fa,38,44),(0x121592310afd9a275,38,57),(0x13cf8319670d9f5,39,39),(0x7d4d51326a297201,39,48),(0x534bd61b3a239ed,39,58),(0x6dac6afe397ca1a2,39,59),(0x2ccc1d004a9e961b,40,58),(0x2235c0dabae98964,41,58),(0x1718c5e1154bea5b,42,57),(0x345dd15fd0550eef5,43,46),(0xec6e75d88d7311a8,43,50),(0x1901438e7b9ab01b0,46,50),(0x7074dfecaa6cbba62,48,60),(0x546ccb6f81c9f4bbd,49,51),(0xa001c84cb4e427646,50,60),(0x95daff8a0609f7940,51,54),(0x38cdef02277e84182,51,55),(0x8c67f9c6aa5ede743,53,55),(0xae375fccefbfb01e6,54,56),(0x11e6bb352ede3a03ae,59,60),(0x1229303c2ba5c24c69,60,60)]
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
theorem conclusion : AffineWireTree.Solves t643 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N643

namespace W113Vega13.C00.N644
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t644
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t644.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xcdd09b70cf1dfe5832ddd8a,0x1021101110000,[.raw 2 0x1f5d5ff 30 0x643b4b3a4b354b334b2f4b2e022a032805270a20281d141c01e119013902]⟩,⟨2,0x71026405c30f52980abff00,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0xbf7ee7c3f2db51d3d8db4,0x120010001111,[.raw 2 0x37f7f55 30 0x13902643b4b3a4b354b334b2f4b2e022a032805270a20281d141c01e119]⟩,⟨2,0x8ec1b1ae7f0c383aa843934,0x210010001111,[.raw 2 0x3df7f55 26 0x13902643b64376430642f022a01290227281d14123211029315]⟩,⟨2,0x4f12e1dcdb85cab40adb2c6,0x2110010000111,[.raw 2 0x35f7fd5 21 0x53b14390a3705320f2f021d0210060e1911013a02]⟩,⟨2,0xd4a0ee630e43a44294f1e02,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0xaeff9dbc277d80acb24d048,0x1010010200111,[.raw 2 0x1df7fd5 28 0x3c393c3719361e35552f372e022a1e2446231619201601a517013002]⟩,⟨2,0x123b18632152ddd5c7136ebc,0x1001010121100,[.raw 2 0x1f7775f 23 0x13b02030202060a37052e052b0a240221061d0219140f]⟩,⟨2,0xc0a2bd6dc9a35179c59fac4,0x1210010000111,[.raw 2 0x1df7fd5 21 0x53b14390a3705320f2f021d0210060e1911013002]⟩,⟨2,0x437856c1b9b38e207bc8c4c,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b02053b053a14370a3605330a300216080e0a032313]⟩,⟨2,0x957104719043044991046bc,0x2000100111100,[.raw 2 0x3fdf55f 23 0x12c02053b053a14370a3605330a300216080e0a032313]⟩,⟨2,0xabd752910e6b0df1f196506,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020904]⟩,⟨2,0x14300ee17d0d381d762064a,0x1001010120100,[.raw 2 0x1f777df 23 0x13b0202040a37052e052b0a240221061d021928031411]⟩,⟨2,0x4db3034cb27483b7b50962e,0x110121000111,[.raw 2 0x35ddfd5 30 0x2933802932f042a0b29282102841f01961b2819280f088113013b020304]⟩,⟨2,0xe972bf3350d02620175582,0x1200101110000,[.raw 2 0x1fdd5ff 12 0x1370130012f060139020904]⟩,⟨2,0x67828e75583f20d28eceb6a,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013b02]⟩,⟨2,0x7254e76640b2a098fc4a324,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013b02]⟩,⟨2,0x36ed4190034837ac285021a,0x110101020111,[.raw 2 0x35ddfd5 28 0x1e38372f012a01292a210a200c1d0a1b0a1a0a0d018715013b020304]⟩,⟨2,0x251d80d17409c30ceee2eb6,0x1001010120010,[.raw 2 0x1f777f7 16 0x13b020104013801330130012d012c0a]⟩,⟨2,0xcfbbd011afacfbcb29951e,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,0x5afca822ba197ee97e32906,0x110101020011,[.raw 2 0x35ddff5 23 0xa37052e052b0a240221061d0219140f013b0203020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t644.length) := [(0x280b8c1bd601b2a99586944,3,40),(0xf40f0113e1794a6be52551c,13,22),(0xa79fc74411edf4dae8a67a6,13,51),(0x5071e0b356312a4ebe315a0,13,55),(0x2bfd0b217079e260c8500d48,13,57),(0x3b1eef8cf834cf9dbfc9d4e,14,55),(0x108a0499435642057840bec4,14,57),(0x21dfb80211725f8f1ad68d94,15,44),(0x18b5e6950499cf5843647dde,16,57),(0x4afd0e573fc9f86c549cff2,17,39),(0x27f67fed19df761f70b1de08,17,43),(0xbe2b18e8fb8a50f0a1f3670,17,47),(0x1ab50bb3d5442a1413c32040,17,59),(0x4b4dfec1f3e3c4f647899e8,18,18),(0x4df384f2f863cf4f98b5988,18,55),(0x4a3b01a2e8138619ddc5d6c,19,19),(0xbfe02ab85aeca58d94c59a8,19,29),(0x2682a54dee51a4a129ab946,19,43),(0xd1cbda998efcb324cf017a8,19,44),(0x3b1e8b6e6c22a38b44949a94,19,51),(0x7e2f0983e174562b42537f6,19,55),(0x1f421ea4d6ab104b44b3a88,20,21),(0x66a1427f2c4b96c38938304,20,22),(0x1223ee9dca8f03bd6d08c538,20,46),(0x1b4a4f36508d01bc7be8da6,21,39),(0xcb8ec0424df07280e2af0c,21,46),(0x83755dbd0032952f5135c3a,22,53),(0x2daa7c69f823ed08895e5ac,23,46),(0x3b096d5582ece311541f9d38,23,59),(0x25aaf65542320bc77ab294a8,24,35),(0x24b0731aaabad0813ddb680,25,29),(0x15e282477113911cbae1b5a,25,39),(0x1bc6d6250f9c4fd354ec31b8,26,35),(0xa9501b9c9c0e8d046fa660,26,39),(0x9014f9f4dd573edb2b8a972,26,44),(0x29b04b20c161200880ffab20,26,47),(0x1c45148150eb3c1b4531f194,26,55),(0x22eb4582b551e53978919c1c,26,59),(0x2b2495dcb019ab4a901e8f6,27,39),(0x70c46907f230980f925cc8,27,46),(0x2d26350d3bef349852984c36,27,59),(0xa7eb7e77362c7234a265880,28,29),(0x6cdeff6e320649502e0ca4e,28,59),(0x1dbd543d8abe9ebbd99a904,29,29),(0x21ffa3aec6af6d25377a5914,29,32),(0x1a11c9c7f122553c44373ca,29,42),(0x7632a5096183bc88577214,30,31),(0x3e156cd69305e6f3be0688bc,30,46),(0x10112181dc89d118a0c9a9a0,31,31),(0x2045053b93ad8caad680e7c,31,39),(0x12d410eae2673f9476eb0e2,31,40),(0x7d1e767d3c167747c09b814,31,53),(0x13c0abd702e147cc8d516efe,33,47),(0x1c55357bea6fe25789f5efca,33,55),(0x735171ceb6601c94a160c8e,35,41),(0xc49f8ef250fb321ff5df6c8,36,42),(0x142270d1b7987b61e2a8a56,38,47),(0x4fbd6fe45de13ed707cbb39,38,50),(0x1d8b303723b62dd2709b500,38,59),(0x282552b58cd7af02173070,39,39),(0x2dd9e8df544070019958713,39,43),(0x61000fe329b63643e692f06,39,47),(0xad8175ceada3ae23437fb19,39,56),(0x1753eb8dbfc3f841e4675cb,40,53),(0x16094e0817f4e59456f9ee1,40,58),(0xec17f639f6b9334064b853,41,44),(0x124b3242ef8332e7849a44b,41,50),(0x1721e5c1cb1f44632da21b2,41,51),(0x3e6f3969d4427b3afdba3ea,42,51),(0x6075256ebfd41067f60bb4b,42,57),(0x61c7b654725c35d90d6f17a,42,59)]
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
theorem conclusion : AffineWireTree.Solves t644 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N644

namespace W113Vega13.C00.N649
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t649
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t649.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x21178,0x100100111200,[.raw 2 0x37df57f 29 0x12b02193d1e3c0539143819350f33052e01270a230219061804153c19]⟩,⟨2,32763,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013b020704]⟩,⟨2,0x1cf3a,0x2000100111100,[.raw 2 0x3fdf55f 41 0x12c0204d83d02ac3b09c93702c53602ac3304bf31012831270a190182160a1202840e018c0d13dd1b]⟩,⟨2,33679,0x110101021110,[.raw 2 0x35ddf57 12 0x13b0134012c020308013102]⟩,⟨2,0x2858a,0x111001020011,[.raw 2 0x357dff5 19 0x13b020a37052e052c052b021f021906180f0f]⟩,⟨2,32967,0x100101111200,[.raw 2 0x37dd57f 10 0x1380130012c06013c02]⟩,⟨2,41191,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x19fc1,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,45979,0x2110010000111,[.raw 2 0x35f7fd5 12 0x13c0137012b060139020304]⟩,⟨2,41209,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0x1ae91,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13c0137012b06013002]⟩,⟨2,23460,0x110012001111,[.raw 2 0x35f7f55 8 0x138020304013902]⟩,⟨2,19387,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13c0201380130012c06]⟩,⟨2,1835,0x1010210100110,[.raw 2 0x1df77d7 21 0x53c0a3705360f2f052e041e021904141411013d02]⟩,⟨2,91483,0x101201011001,[.raw 2 0x377dd7d 21 0x13d02053c0a3705360f2f052e041e021904141411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t649.length) := [(1035,0,0),(3030,0,1),(3086,0,2),(2586,0,3),(2286,0,4),(2648,0,5),(2862,0,6),(2233,0,7),(2866,0,8),(3052,0,9),(2448,0,10),(2606,0,11),(2295,0,12),(948,1,1),(2560,1,2),(2600,1,3),(2806,1,4),(2302,1,5),(2156,1,6),(2949,1,7),(2736,1,8),(2500,1,9),(2304,1,10),(2702,1,11),(2575,1,12),(881,2,2),(2576,2,3),(3034,2,4),(2869,2,5),(2700,2,6),(2635,2,7),(1943,2,8),(2222,2,9),(3278,2,10),(2364,2,11),(2715,2,12),(1292,3,3),(2596,3,4),(2601,3,5),(2616,3,6),(2587,3,7),(2603,3,8),(2610,3,9),(2588,3,10),(2580,3,11),(0x287bcf,3,12),(0x98fd2,3,13),(69410,3,26),(38293,3,39),(0x61ee57,3,43),(0x69caf,3,49),(0xc50eb,3,50),(0x1b6048,3,54),(0x2294d7,3,55),(0x32de3,3,61),(1139,4,4),(2443,4,5),(2702,4,6),(2521,4,7),(2921,4,8),(2678,4,9),(2372,4,10),(2610,4,11),(2671,4,12),(1088,5,5),(2474,5,6),(2866,5,7),(2996,5,8),(2429,5,9),(2238,5,10),(2644,5,11),(2892,5,12),(1010,6,6),(2935,6,7),(2584,6,8),(2400,6,9),(2274,6,10),(2900,6,11),(2605,6,12),(1038,7,7),(2508,7,8),(3047,7,9),(2751,7,10),(2629,7,11),(2270,7,12),(881,8,8),(2101,8,9),(3360,8,10),(2694,8,11),(2780,8,12),(731,9,9),(3072,9,10),(2790,9,11),(3401,9,12),(817,10,10),(2680,10,11),(2305,10,12),(1062,11,11),(2647,11,12),(956,12,12),(0x1e4f3,15,58),(44108,19,58),(0x2011c,21,58),(0x45516,22,59),(0x187bb1,24,35),(0x5bc90,24,44),(0x291c0,24,45),(0x1abc2,24,47),(0x3efd4,24,50),(0x190b6,25,58),(0x19a8d,25,61),(0x221fa,26,55),(0x56ec0,29,58),(0x4d51e,32,58),(0xed13c,34,58),(31979,35,39),(0xa87a0,35,46),(0x2096bf,35,51),(0xca6bf,35,52),(0x5c06b,35,54),(0x82449,35,55),(0x74ea7,35,57),(38629,38,58),(55727,39,46),(57015,39,52),(52525,39,53),(43734,39,56),(20349,39,59),(0xbeae3,43,46),(0x6fde0,43,47),(0x2635f9,43,55),(0x4eae1,43,58),(0x31b4f,43,60),(0x39f71,44,61),(0x48449,45,46),(92154,45,51),(0x60841,45,52),(0x59f38,45,59),(0x78147,46,46),(0x6e7ce,46,48),(0x2dee5,46,55),(0xd4e7e,46,56),(30533,46,58),(30413,46,59),(0x37d81,46,61),(0x21955,47,58),(0x203e5,49,58),(0xa9550,50,51),(0x127fe6,50,52),(0x326b4,51,54),(0x8f65b,51,55),(0x2e259,51,61),(78374,52,54),(0x81909,53,54),(0xc9537,53,55),(5873,53,61),(0x5b8c7,55,55),(0xfeb16,55,56),(0x6a39a,55,60),(0x11e0fd,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(608,![33,-40,-13,0,17,-15,-30,23,-15,-36,6,19,17]),(1142,![7,7,-36,0,24,34,3,-16,-40,7,34,0,-22]),(982,![29,-29,-29,0,19,-5,-2,32,16,5,-14,-40,3]),(413,![9,2,7,0,1,7,-40,27,-10,-31,-27,26,5]),(53486,![3,0,0,0,1,-2,-2,0,-2,1,4,1,-4]),(718,![11,18,-24,0,0,1,16,5,-25,-40,36,-9,34])]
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
theorem conclusion : AffineWireTree.Solves t649 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N649

namespace W113Vega13.C00.N650
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t650
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t650.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x2dbbd96f0cf670c1a569b2,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12f02013c01380130020308]⟩,⟨2,0x43b9e9cf3e0868ed0d0760,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013b020704]⟩,⟨2,0x2b85ec18c4487f0dc1c602,0x100100111200,[.raw 2 0x37df57f 8 0x12b02013c020604]⟩,⟨2,0x95c0cbc146763e31afedea,0x110012000111,[.raw 2 0x35f7fd5 8 0x138020139020304]⟩,⟨2,0x1efae859a12f522705eade,0x110012001111,[.raw 2 0x35f7f55 8 0x138020304013902]⟩,⟨2,0x5cca85918583f88fc702b2,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13c0137012b06013002]⟩,⟨2,0x241666caec8b068a87c1ee,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b02013c0137013006]⟩,⟨2,0x1c50d25fe978ce1208fb598,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12c02013c0137013006]⟩,⟨2,0x5458b44c94015b89c141ae,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13c02013002]⟩,⟨2,0x6d4538022ad08e86a0ec0a,0x1011010001211,[.raw 2 0x1d77f75 12 0x13c02030401390138012b06]⟩,⟨2,0x4c1aacafe3ca3670a5358e,0x1010010200111,[.raw 2 0x1df7fd5 23 0xa3d0a3a05370531052f052d0220061602151413013002]⟩,⟨2,0x18c6c9700de5f964295cee,0x100101110200,[.raw 2 0x37dd5ff 12 0x1390138012b06013c020304]⟩,⟨2,0x3623053d5bb37fe5f03d12,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x139020138020304]⟩,⟨2,0x1d7bdc468203e35ea74408,0x110101020110,[.raw 2 0x35ddfd7 12 0x13b0134012c060131020304]⟩,⟨2,0x718d0cf5d07a7556728404,0x110101021110,[.raw 2 0x35ddf57 12 0x13b0134012c020308013102]⟩,⟨2,0x4a7268ce5b83dae2e56584,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013c02]⟩,⟨2,0x238df4f6914844267f31ac,0x110121000110,[.raw 2 0x35ddfd7 8 0x134020131020304]⟩,⟨2,0x3164ca3f774d0183fb3216,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x59894f35ae3c1e384a846a,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,0xca6f3aaf9697092b7de2,0x121101010001,[.raw 2 0x375ddfd 12 0x13b0139012d06013d020304]⟩,⟨2,0xbe3d3b62013ada13389ec,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0xb2295c5e8f6ee913e8df42,0x121001010011,[.raw 2 0x377ddf5 12 0x13b02013d0139012d020308]⟩,⟨2,0x304c3bfb2c8ba0e10e9c0e,0x1020110100100,[.raw 2 0x1fd77df 12 0x13d0139012d06013b020304]⟩,⟨2,0x18be09692ac014bcdc5188,0x111001020011,[.raw 2 0x357dff5 19 0x13b020a37052e052c052b021f021906180f0f]⟩,⟨2,0x9709d556f92481cfd3cc48,0x101101210001,[.raw 2 0x375ddfd 18 0x13c013a01390130012d02230c013d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t650.length) := [(0x275d0a51255f35619fe57a,2,39),(0x30f2753d98b946addbaa864,3,13),(0x2c49d8021b173d5053eab10,3,16),(0x5a20ac5360f949add56e18,3,26),(0x5251c36e9c513c78d492cc,3,40),(0xe0cdca591ecd01a41e3ed8,3,41),(0x736b6736d464721d612a23c,13,35),(0x14a3e08376bb11be9fc5eb4,13,55),(0x140db4a8fefbdbd60c64e32,14,58),(0x5f5d1f73582fc56d2d5762,15,58),(0xecc7342cc30edb7c7d012e,16,43),(0xcfb8c218189ab8754ecf84,16,58),(0xf50f945aabac0c5de929fa,19,58),(0x1799fe30e4af91e537e99ee,21,61),(0x1ba0b57ac46dbab8def0f3a,22,61),(0xbd575f5b2d0c99bbe8f0ae,23,61),(0x30324558d7508705369d590,24,35),(0x505f9a1619b37445fae51a,24,50),(0x17922fadce2ea3a0cd641be,24,54),(0x402fa34352461b241e843e,24,55),(0xc599a9f5e873225ce7160,25,29),(0x1d76461ebeedd01a295ad44,25,54),(0xa25c9e3129bf3605b74d26,25,57),(0x182724ca07707b7d626dc8,26,59),(0x4f52085b88de9ce9fb4850,28,58),(0x2b8559005967bdf7568b688,29,35),(0x40f22a38d9b195e5944cdac,30,46),(0x2476865b7f61c943ea470c,31,31),(0x15ab362b2c91f92924a4de,31,56),(0x11df8a7fc5a3b586b913844,32,45),(0x14430e4fb1e6d97ae38c980,32,58),(0x32d46db46087970423f2b0,33,58),(0x7bfc0cfd508e7e97d01872,35,39),(0x268686a5cf492cc361496e,38,55),(0x39d3c0b24ae8a6298fe932,38,58),(0x3f42657acf209c9810726,39,39),(0x2998d2f0e26e68d95592f9,39,43),(0x314323a5f4ec8dcd08623e,39,47),(0x79d0b7da70870e21eb4cf5,39,56),(0x44f9b870267b8d43fe6332,39,60),(0x23ee10d0a35b73aa1d682e,40,46),(0x2e3c0e2396c255e940cda4,40,49),(0x61f82eab19d76fbd53ca74,41,58),(0x1b9bd3b5ba17cf3f9c1e38,42,58),(0x87ccec15c1de31be96394b3,43,44),(0x25ae504009b6ebfe305d4f,43,50),(0x6aeb39fe52c5b97f99751ec,43,55),(0x3afb869b0085b062dd0bb2,45,45),(0xb6eaeb82fd81c336050f26,45,52),(0x17c47d2e5ad27b09be59f18,45,53),(0x1980e2f8dcc37b325131f14,46,46),(0x83633b03420b17950fa2a16,46,54),(0x40086714bcf64cec9575d82,46,57),(0x1ab4102f8f59d82fdf8263e,46,61),(0x5769cbf20ef1f32c6665c6f,47,61),(0x48cc9ee6e33e0023a8ab5a8,48,57),(0x31ae4fa5abc20f04a35ce7d,49,49),(0x329f4ec730df66452e81412,49,55),(0x91746ade296a085dc16e5a,53,54),(0x4458427ad50f275663af90f,53,55),(0x26e01d6e0f8463cd8113c49,53,61),(0x7792683e23606581e2ceb05,54,56),(0x154ce678e739eb5f8efea4a,55,56),(0x287621e0bdb3160e7bd6f18,57,57),(0x407d591893699e2c6fba935,59,59),(0x25d343e5e009289a3ba6e5a,59,60),(0x2c10f3609a7cb9cda962f74,60,60)]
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
theorem conclusion : AffineWireTree.Solves t650 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N650

namespace W113Vega13.C00.N651
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t651
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t651.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xac78b700f02a3f063608,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020904]⟩,⟨2,0x3678a87ac56a13163bc,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12f0201380209020306]⟩,⟨2,0x697604de82cdd16b068,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304013802]⟩,⟨2,0x247661a2d1f2d0918532,0x100102111000,[.raw 2 0x37df57f 8 0x13c020135020904]⟩,⟨2,0x38730ead18d36cebc5ce,0x100101211000,[.raw 2 0x37ddd7f 27 0x13c02193b0f380a360f31192f012a041a141608150614040f5517]⟩,⟨2,0x27d056870981bd491aa0,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x139020138020304]⟩,⟨2,0x301e5befd08c4ec5fdd0,0x110101020110,[.raw 2 0x35ddfd7 12 0x1340133012b060131020304]⟩,⟨2,0x2bccc3e51f5c5fcd2258,0x100201010011,[.raw 2 0x37fddf5 26 0x13a024b3919331931192e642d032702260a181e16141401af15]⟩,⟨2,0x450053b31a076ca5784,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x5b79e65fc2c9dd03df0,0x110012000111,[.raw 2 0x35f7fd5 8 0x138020139020304]⟩,⟨2,0x3431fa4e0cfb473246c,0x1011012000111,[.raw 2 0x1d77fd5 8 0x135020904013c02]⟩,⟨2,0x16d54fcd1bce92c75e38,0x1011010200111,[.raw 2 0x1d77fd5 27 0x193b0f380a360f31192f012a041a141608150614040f5517013c02]⟩,⟨2,0x289f89e259565e7de204,0x111001020011,[.raw 2 0x357dff5 19 0x13b020a37052e052c052b021f021906180f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t651.length) := [(0x126ee82cb9880103ba528,3,13),(0x75b131cf7d817fabb048,3,15),(0x35afba1e7713d04bec90,3,16),(0xc02e0b01f91a160dce40,3,19),(0x1dd7610e549cf6be85d8,3,26),(0xeb27d36438de12b5e40,3,41),(0x35cc036ba2c4d986fa2c,9,39),(0x25ae6b9cdf4a0a392758,13,51),(0x59f4a897f2260fcb0794,13,55),(0x279ea6b71ff2a4b6832c,13,60),(0x2db10a4c2228f5701eec,14,55),(0x4b7b522dd7d11dfeb19c,15,60),(0xbd477925ed396f3d3f8,16,35),(0xa5949838972f14566a4,16,43),(0x11e575b84f27544a4f6c,16,44),(0xe823913012d3ed0f874,18,43),(0x10352cc40696431e6dae0,20,35),(0x15a3bea3b74c586b3628,20,46),(0x191863dd58dfa31009c0,21,54),(0x5e9cc1aca440ddc662f0,21,58),(0x87922a19e9a8313f7de0,22,44),(0x31c91e9974f8e8c7a19c,22,58),(0xf0cee4c7b40829add368,24,45),(0x2b20344ff044a3e76b28,24,50),(0x36e11c6c73fe6fbc1808,24,54),(0xe0d404ba5d4e8f34056c,24,57),(0x10d5b97146a831a9fdeaa,24,60),(0x511d924536ec7e2acb04,25,57),(0x2cf353ef671c2fe04668,26,50),(0xb24d82d529cca6c76de4,26,54),(0x55e9f931059145786fcc,26,60),(0x565bef0166363b5ef838,28,58),(0x9977683f790534f3a35c,29,46),(0xe044d53ce29a03726fc,30,58),(0x6fe2be8942ed1bd9d6dc,31,46),(0x75745d148f803148b24,31,58),(0x24b14026ad3e36448b68,32,54),(0x8c9c89eadfca94221ad2,33,60),(0x1dc25b32bf928bb9c5bc0,34,51),(0x7c79205700d6a5a34c8,35,39),(0x43c0897eea69005c686c,35,51),(0x1486540818e8b201adb14,36,46),(0xa6c1c1f741aaf834eca,38,55),(0x15c2ee8769abd72b892,38,60),(0x1bb9d3605d1e861ba6d6,39,47),(0x149bd4e4975906f56bb6,39,56),(0x72a5db15c43ada9b8b0,39,59),(0x43f085c4c495c9642c6,40,46),(0x42bf248db2022c96016,40,47),(0x615be21ca4643aaa95c,40,49),(0x16782b6e0eb5e881f630,40,60),(0x795745df433528a4f55,41,60),(0x15b9a78b13ffb043705c,42,46),(0x96b178fdbb1927f844,42,47),(0xd7972a3f904a2faf28e,42,58),(0x5a7e50c208af7c1eae86,43,43),(0x1022dc4ec966ba28f27f4,43,50),(0x112955f3c11929c0c07cc,43,55),(0xb9391dc8d5298c561116,43,58),(0x3183cc23621a7a590f38,45,45),(0x1114da3eafb875fe37a8,45,52),(0x851e6a4ee1fc96a2b24c,45,53),(0xf01c2690b060c49e74a8,46,46),(0x71aa2497fa1b3954c64,46,50),(0x154a22ecb11a7bc5b34e0,46,54),(0xce9d6a228b43daa84c9a,46,57),(0xedaadbdb4c5974f05c3e,47,47),(0xa3dacce9fecdf1a27882,47,53),(0x1a0ecfa043b9b38a5831c,49,49),(0xd9686f8c743d4c7d48f8,49,51),(0x9cab21c37d3c779b45de,49,55),(0x1051d5d934e54949b6568,51,59),(0x7a2917fb901ad16b019c,53,53),(0x38e61cc89f13526242f2,53,54),(0x15b4427233f07d910ccfe,54,56),(0x218636fcd990264629b38,55,59),(0x16f9da27c01e4f84d90a2,58,58),(0x18dd258896f12c0d4140,59,59),(0x1000e12cae38fdbc012a1,60,60)]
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
theorem conclusion : AffineWireTree.Solves t651 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N651

namespace W113Vega13.C00.N652
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t652
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t652.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,74573,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020704]⟩,⟨2,78933,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020904]⟩,⟨2,0x5382c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020904]⟩,⟨2,84781,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12f0201380209020306]⟩,⟨2,27445,0x110101020110,[.raw 2 0x35ddfd7 12 0x1340133012b060131020304]⟩,⟨2,40025,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,13326,0x1001210101100,[.raw 2 0x1f7775f 19 0x13b0209041e3a1e371e2e01290a210c1d550d]⟩,⟨2,29349,0x2000110101100,[.raw 2 0x3fd775f 8 0x13b020133020b04]⟩,⟨2,19647,0x101101211000,[.raw 2 0x375dd7f 33 0x130021e3b1e3a01873801a537233601aa2f6e2e012a14235a222019641602ca19]⟩,⟨2,16710,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,3742,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x139020138020304]⟩,⟨2,842,0x110012000111,[.raw 2 0x35f7fd5 10 0x13802013b0133013006]⟩,⟨2,0x20d8c,0x1010010200111,[.raw 2 0x1df7fd5 33 0x1e3b1e3a01873801a537233601aa2f6e2e012a14235a222019641602ca19013002]⟩,⟨2,84635,0x111001010211,[.raw 2 0x357ddf5 12 0x1380133012b020908013b02]⟩,⟨2,49392,0x110201010011,[.raw 2 0x35fddf5 19 0x1e3a1e371e2e01290a210c1d550d013b020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t652.length) := [(7263,0,0),(14699,0,1),(14783,0,2),(14611,0,3),(14230,0,4),(14588,0,5),(14905,0,6),(14585,0,7),(14602,0,8),(14511,0,9),(14701,0,10),(14731,0,11),(14431,0,12),(7792,1,1),(15632,1,2),(14581,1,3),(13427,1,4),(14723,1,5),(14982,1,6),(13986,1,7),(14719,1,8),(14572,1,9),(14762,1,10),(14596,1,11),(14252,1,12),(7805,2,2),(14550,2,3),(13598,2,4),(14730,2,5),(14732,2,6),(13866,2,7),(14759,2,8),(14655,2,9),(14672,2,10),(14488,2,11),(14286,2,12),(7269,3,3),(14618,3,4),(14578,3,5),(14614,3,6),(14560,3,7),(14602,3,8),(14653,3,9),(14589,3,10),(14582,3,11),(14562,3,12),(0x9bf1b,3,15),(66473,3,21),(0x114314,3,26),(0x29fa9,3,28),(0x267a2,3,32),(0xe17fc,3,33),(0x47bb5,3,35),(99317,3,41),(0xa971b,3,46),(0x959b0,3,49),(0x22c9f,3,55),(0x1bb48f,3,56),(7677,4,4),(14403,4,5),(14777,4,6),(15442,4,7),(14430,4,8),(14411,4,9),(14611,4,10),(14903,4,11),(14736,4,12),(7317,5,5),(14650,5,6),(14468,5,7),(14633,5,8),(14593,5,9),(14612,5,10),(14559,5,11),(14558,5,12),(6998,6,6),(14280,6,7),(14608,6,8),(14772,6,9),(14438,6,10),(14260,6,11),(14744,6,12),(7457,7,7),(14503,7,8),(14625,7,9),(14454,7,10),(14564,7,11),(14786,7,12),(7308,8,8),(14578,8,9),(14604,8,10),(14555,8,11),(14559,8,12),(7246,9,9),(14672,9,10),(14694,9,11),(14535,9,12),(7260,10,10),(14492,10,11),(14620,10,12),(7212,11,11),(14716,11,12),(7303,12,12),(0x1bc673,13,35),(0x4c05e,13,58),(0x263c1,15,59),(0x87493,22,35),(21959,22,45),(0x3b2b9,22,55),(0x2faac,22,56),(0x26117,24,29),(0x138e7d,24,35),(75461,24,59),(79746,25,29),(0x35101,25,35),(0x3c6d8,25,50),(0x8342c,26,29),(0x7f3fa,26,35),(0x43134,26,55),(0x164578,26,59),(0x29cbd,27,59),(0x29f5c0,29,46),(0x219cd1,29,56),(0x1f8d8,29,58),(56671,30,59),(55493,32,59),(0xed3b7,35,35),(0x555e75,35,46),(27077,35,49),(0x2ba1e6,35,53),(0x3586bd,35,56),(9289,39,45),(814,39,49),(51572,39,56),(0x838d3,43,43),(0x806fa,43,58),(0x8ad27,44,55),(47092,45,46),(0x87534,45,56),(0x494ab,46,50),(0x989d1,46,51),(0x68f6b,46,54),(0x61cc4,46,55),(0xd1a58,46,58),(0x5dea4f,46,59),(19137,47,54),(0x4d1d0,47,59),(0x70e79,48,48),(0xc2355,48,57),(0x486d9,48,58),(0x609b9,49,54),(0xb1323,49,58),(0x47be5,49,59),(0x1bf89,51,51),(0xbeafd,51,54),(0x6a005,51,55),(0x16b811,52,59),(0x56a14,54,58),(0xae4bc,55,56),(0x17e032,55,58),(0x1f76fd,56,59),(9620,57,57),(0x9b003,57,58),(0x1eec0,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1652,![7,40,39,0,-39,6,6,-26,6,2,4,-4,-10]),(606,![27,-4,16,0,2,-17,-17,12,-17,-40,23,2,-3]),(200,![18,16,-1,0,23,2,-40,-16,2,13,-12,-19,12])]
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
theorem conclusion : AffineWireTree.Solves t652 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N652

namespace W113Vega13.C00.N654
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t654
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t654.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x2effe79ed169861b3561088,0x1001010101120,[.raw 2 0x1f7775f 19 0x13b020a37052e052b0a240221061d0219140f]⟩,⟨2,0xf23338740305a068ef53f8,0x1001010101210,[.raw 2 0x1f77777 14 0x13b02013801330130012f012d0a]⟩,⟨2,0x11f39fadaf13c333d037120,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b02013b013a013906370336023301310330020e04030a15]⟩,⟨2,0x1a8635c5e2ed6d254d99dc0,0x2000100111100,[.raw 2 0x3fdf55f 25 0x12c02013b013a013906370336023301310330020e04030a15]⟩,⟨2,0x88249e273d41b61e6690a8,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020904]⟩,⟨2,0x86dc71565bc0639fccbd9a,0x110101010021,[.raw 2 0x35dddfd 19 0xa37052e052b0a240221061d0219140f013b02]⟩,⟨2,0xe4d0661c637454ae11c036,0x1000100210100,[.raw 2 0x1fdfddf 25 0x12f02053a053705360a301423041f021d021902160a030f15]⟩,⟨2,0x3b1556357da70251c03f2,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202013802]⟩,⟨2,0xf6f50acaa1c16d5ab2d93e,0x110012000111,[.raw 2 0x35f7fd5 8 0x138020139020304]⟩,⟨2,0x1b450ea5963d989eadfceca,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x3c7bc6b23ad717141ee84c,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,0x1611ccbcae0e5fdcce451a,0x2110010001111,[.raw 2 0x35f7f55 14 0x13b01370133012d012b0a013902]⟩,⟨2,0x44795d410de74cca6d3832,0x1001210101100,[.raw 2 0x1f7775f 23 0x13b0139012d060a37052e052b0a240221061d0219140f]⟩,⟨2,0xd9e14caac1937e8112b32,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0x45d8c0c849fb457eacfdce,0x1001201110000,[.raw 2 0x1f7d5ff 25 0x139020a3b0a370f36052e0a2d052c052b0421041f021a1e15]⟩,⟨2,0xfb30f452abe3f22e5bd0fe,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x139020138020304]⟩,⟨2,0x3edc991dcbda5a5032fd4,0x110101020110,[.raw 2 0x35ddfd7 12 0x1340133012b060131020304]⟩,⟨2,0xd2a6e9f52f65e1a976baae,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,0x1200e23da98e025ce9ace0,0x110201010011,[.raw 2 0x35fddf5 23 0xa37052e052b0a240221061d0219140f013b0139012d06]⟩,⟨2,0x3b5aa68031d304dbfbfc2,0x1010010200111,[.raw 2 0x1df7fd5 8 0x135022204013002]⟩,⟨2,0x8a25506702e8d7bcac71b2,0x1010012000111,[.raw 2 0x1df7fd5 6 0x13502013002]⟩,⟨2,0x989608088dc4705f16280,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13901360135022302030a012b02]⟩,⟨2,0xcd71e72cc54c70b43c25d0,0x110101210001,[.raw 2 0x35dddfd 27 0x539053805370531052f052d142414230220041d041c1417013b02]⟩,⟨2,0xb976db6ce27c8a20175c02,0x1011211000011,[.raw 2 0x1d75ff5 12 0x13901360135020308012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t654.length) := [(0x1034ab563ef3f5792a4d8e8,3,40),(0x431707844f6d13a956b644,13,18),(0x1156cf1f25610e7fb3df6b0,13,50),(0x150ff2ca5b238c2e17224ca,13,54),(0x1b1b86e10a37e82c164b57c,14,54),(0x9fdd53c3f63b33a45768452,14,55),(0xa382d56cf8e76149e2a38,15,45),(0xda57ac284f2f69d28a82f4,16,24),(0x1d228e7a9cbb7198f82db6,16,43),(0x2a2400ddf8668b94032a87e,16,44),(0x2b3bb681b8e881412dd424e,17,43),(0x3d5dfcdfc8958bea1152a,17,55),(0x4705dfdbad730927c6d46,18,51),(0x8de7a0c2bd35e34d94d12e,19,47),(0x1d51543af974c8cd4c9739e,19,51),(0xaee00f0b567aada52e140e,20,47),(0xcc87e0e15c5ed43d931fb4,20,56),(0x107bf632edd94c126aa1c,22,26),(0x97fa8fe38085020921b620,22,43),(0x6aaf8016c98e9b6952efaa0,22,59),(0x96870d4a92de7ca9e5bc50,23,25),(0x3965c69754130c149b44d2,23,49),(0x16351044ee33e1e6a39ede8,24,25),(0xab4940253fa998c46bd0f8,24,30),(0x6311a57a365f5a2770c97cc,24,34),(0x903f192598723cba8421dc,25,29),(0x17fab3a76485dff79b96580,25,49),(0x8de3b4e1192ad3bfd39abc,25,50),(0x101a47ad9c8e0dce89668b4,25,54),(0x21d84564f7296770ebc8cd4,26,49),(0x6eea0c589385669aba71cae,26,55),(0x259942a2f800e9e6d488d82,27,52),(0x7a013dc2e0ca4711d1036,27,54),(0x1002361ffd72bb26a0d8e5a,27,55),(0x69ff20e946e76af6719f40,29,29),(0x350395ca811b209e46d3be,29,41),(0x1ce969f3fab7ff788da800e,29,52),(0xbfbecf6b486431b1211b70,29,56),(0x19a19b960f89ba0eb3ece4e,30,45),(0xcd6b44285b34511eef656a,30,46),(0x4f09558b5d992a190eebec,30,58),(0x47d1b99c18a52801302d9de,31,45),(0x4e8b0ecfdf7b34fd2607c18,31,46),(0x270f9e5ecc3c65704985af6,31,53),(0x78628d087cfc6340dd7d08,32,44),(0x122ee410272405e1c7e5068,32,46),(0x1a2b9af5d3472a7f285fb96,33,47),(0x5f2a4189cdb683dc9e57d3c,33,55),(0x137615bf85ee99161ecdf3e,35,38),(0x756494bdccb976fce4daf6,36,38),(0x261b9807214d5b26472d60,38,46),(0xd406cdee73914d7a32b32c,38,50),(0x42608d994399f3be36d0ce,38,54),(0xae9eba4558d6eab982b582,38,55),(0xc641ffd49a1904fdf290f,39,47),(0x6ef70cd494eb699a339385,39,48),(0x10e6ebc84a22a7aaeacb1be,39,56),(0xa2b3fb8f08575debae8ec1,39,57),(0x49976872f817aba5588069,39,58),(0x977e398437311b2cf0b3bc,39,59),(0x227fea1fedf76195540c78,40,46),(0x5dca45b6a861561d144893,40,49),(0x176e19fdde3360b92ef8dd,40,51),(0x6b8401636ade8e25f5ea3e,42,46),(0x55009df80814cfd9f79ab,42,52),(0x13eede39ae524d212e4af,42,56),(0xd3e4f8a9f8311083f340e,42,59),(0x8c574daa46608374e4c896,54,56)]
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
theorem conclusion : AffineWireTree.Solves t654 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N654

namespace W113Vega13.C00.N658
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t658
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t658.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,60679,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020138020904]⟩,⟨2,0x2af91,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020904]⟩,⟨2,1691,0x1000200111100,[.raw 2 0x1fff55f 23 0x12c02053a053905370a360530041f021d021b02191413]⟩,⟨2,31057,0x1001010121100,[.raw 2 0x1f7775f 19 0x13e020a37052e052b0a240221061d0219140f]⟩,⟨2,91175,0x1001010121110,[.raw 2 0x1f77757 8 0x13e020104013b02]⟩,⟨2,34713,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b020137020904]⟩,⟨2,10364,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013901360135022302030a]⟩,⟨2,4050,0x100100121100,[.raw 2 0x37df75f 8 0x12b020133020704]⟩,⟨2,0x23454,0x110101001112,[.raw 2 0x35ddf57 6 0x13d02013102]⟩,⟨2,0x2753c,0x120101010001,[.raw 2 0x37dddfd 8 0x13b02013a020104]⟩,⟨2,30508,0x1001010110002,[.raw 2 0x1f775ff 6 0x13102013d02]⟩,⟨2,0x1beac,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,17460,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,58598,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304013802]⟩,⟨2,6550,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,41601,0x1021010101110,[.raw 2 0x1f77757 8 0x13a020104013b02]⟩,⟨2,15637,0x101101211000,[.raw 2 0x375dd7f 23 0x130020a380a3705360f2f052e0a240a23021908161913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t658.length) := [(865,0,0),(2814,0,1),(2423,0,2),(2799,0,3),(2150,0,4),(3026,0,5),(2943,0,6),(2183,0,7),(2857,0,8),(3017,0,9),(3034,0,10),(3068,0,11),(3020,0,12),(1772,1,1),(3203,1,2),(2635,1,3),(2724,1,4),(2536,1,5),(2495,1,6),(1567,1,7),(2035,1,8),(3131,1,9),(2576,1,10),(3090,1,11),(2990,1,12),(0x7ce5a,1,14),(0xa7c32,1,47),(0x70f78,1,58),(836,2,2),(2590,2,3),(3199,2,4),(3197,2,5),(2774,2,6),(520,2,7),(2290,2,8),(3238,2,9),(3405,2,10),(3205,2,11),(3401,2,12),(0x6d8e7,3,3),(2814,3,4),(2602,3,5),(2606,3,6),(2602,3,7),(2578,3,8),(2587,3,9),(2625,3,10),(2581,3,11),(2622,3,12),(0xa171b,3,31),(0xd5226,3,43),(0x230307,3,44),(0x1e6065,3,45),(0xbfecb,3,53),(0x35af8d,3,59),(0x5675a,3,61),(990,4,4),(2600,4,5),(2713,4,6),(3101,4,7),(2743,4,8),(2797,4,9),(2472,4,10),(2786,4,11),(2676,4,12),(1148,5,5),(2479,5,6),(3419,5,7),(2591,5,8),(2397,5,9),(2212,5,10),(2384,5,11),(2330,5,12),(1264,6,6),(3042,6,7),(2626,6,8),(2440,6,9),(2447,6,10),(2411,6,11),(2435,6,12),(1183,7,7),(3420,7,8),(2278,7,9),(3739,7,10),(2253,7,11),(2707,7,12),(1472,8,8),(2250,8,9),(2591,8,10),(2203,8,11),(2327,8,12),(1387,9,9),(2365,9,10),(2805,9,11),(2643,9,12),(16759,9,55),(986,10,10),(2366,10,11),(2230,10,12),(1394,11,11),(2676,11,12),(1265,12,12),(63446,13,35),(0x2da2a,17,55),(0x53d61,18,43),(0x2f535,18,55),(2578,20,39),(0x290dc,20,43),(89543,22,43),(58085,23,43),(16413,24,39),(0x4b3a5,24,55),(0x1c30a,25,51),(20942,25,58),(24354,26,39),(0x2b75b,28,55),(2804,30,39),(66041,30,47),(14041,31,39),(7025,31,43),(0x19f4e,32,54),(0x65dd1,33,43),(0x5d3d5,35,48),(0x3a501,35,51),(0xb6249,35,54),(0x13aee3,35,55),(0x35eb74,35,62),(0x8514a,36,46),(977,39,39),(26001,39,43),(25648,39,53),(11599,39,56),(55150,39,58),(10605,39,60),(59417,39,61),(11744,39,62),(41089,40,43),(27810,40,55),(0x94fe2,43,44),(0x1d92f,43,61),(0x890ab,46,48),(0xb07bd,46,50),(0xeb778,46,57),(1396,46,61),(0x86097,47,52),(0x647ab,48,48),(0x7d8c5,48,51),(0xe3435,48,54),(0xd6404,48,55),(0x1be0f5,48,57),(0x6d269,48,58),(0x15e2aa,50,51),(0x60b89,50,52),(0x27d88e,50,62),(0x23d51,51,54),(0x1d3815,51,55),(0x2ca99,54,56),(0x57552,54,58),(0x5e222,55,58),(0x77d5b,55,62),(0x1bdd9,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(371,![7,36,29,0,2,-6,-7,-40,-25,20,-8,20,13]),(1536,![11,-18,26,0,-18,-11,-1,-21,2,-14,40,-14,-12]),(294,![12,4,40,1,-12,-18,-8,37,-5,-6,-26,-6,-13])]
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
theorem conclusion : AffineWireTree.Solves t658 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N658

namespace W113Vega13.C00.N659
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t659
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t659.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x714c9c50ec7bd37b825156,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020904]⟩,⟨2,0x1647d6ce324f84dfeb65e8,0x1000200110100,[.raw 2 0x1fff5df 23 0x12f02053c053a053714360a330f30081f02171e031e13]⟩,⟨2,0x4de1b09f9173cd70e4a486,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b020137020904]⟩,⟨2,0x651795b1464c23fca4bac,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x12f0201380209020306]⟩,⟨2,0xb8ac9ac7a8873ef146974,0x100200111100,[.raw 2 0x37ff55f 23 0x12b020f3e053c053a053705360a33021f061802170f13]⟩,⟨2,0x1ceb9c4cade1ab8a38440e,0x110201000011,[.raw 2 0x35fdff5 22 0x13e02012a01290128012701261421141a461801af11]⟩,⟨2,0x2d4d68b186385419a1c10e,0x110201010001,[.raw 2 0x35fddfd 12 0x13b02013c0136012c020308]⟩,⟨2,0x11c63e3601926f519d954a,0x2111011000011,[.raw 2 0x3575ff5 8 0x137020904012c02]⟩,⟨2,0xfa3eaaeac7842e6854fea,0x110101001112,[.raw 2 0x35ddf57 6 0x13d02013102]⟩,⟨2,0x38a8dd4a8c79e729ba8fb8,0x120101010001,[.raw 2 0x37dddfd 8 0x13b02013a020104]⟩,⟨2,0x2eabb7323c1bd9800bcf0a,0x110101001012,[.raw 2 0x35ddf77 10 0x13e0203040131020204]⟩,⟨2,0x22e90b26ee5a11ea94ce6,0x1021010110100,[.raw 2 0x1f775df 16 0x13a013401330131012b0a013e020304]⟩,⟨2,0x43300c56b3dad8c5fb48e,0x1001210110100,[.raw 2 0x1f775df 38 0x1af3c01af3601af3402de3105d52f08291626461d01961b01961a02a2180baa17013e020304]⟩,⟨2,0x21d98c31d77e709fed57dc,0x1001210100110,[.raw 2 0x1f777d7 12 0x13c0136012c06013b020304]⟩,⟨2,0x161d1f7c799acb3a2c8236,0x110101020110,[.raw 2 0x35ddfd7 12 0x1340133012b060131020304]⟩,⟨2,0x10a09f48f9a4388edb9090,0x1001010211001,[.raw 2 0x1f77d7d 34 0x131020304463e143c2338552f322b0427642306210820141e221d08160c1501aa1b]⟩,⟨2,0x22143b9d010a022b2e87a8,0x1001010110002,[.raw 2 0x1f775ff 6 0x13102013d02]⟩,⟨2,0x18714201111fa8bfeba356,0x1001010111002,[.raw 2 0x1f7757f 10 0x131020304013e020204]⟩,⟨2,0xee6b0b6dc6f55329e4cc6,0x110012000111,[.raw 2 0x35f7fd5 8 0x138020139020304]⟩,⟨2,0x1b14624b8de300e114b632,0x1011211000011,[.raw 2 0x1d75ff5 23 0xf3e053c053a053705360a33021f061802170f13012b02]⟩,⟨2,0xa999fe9180e96dbe9cdd2,0x1011011200011,[.raw 2 0x1d75ff5 26 0x463e2d3a19330129022801270a1e26191416141501aa15012b02]⟩,⟨2,0x260efcfe64a76b6fc1a68,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x51283b1ab5c0633577a50,0x1010010200111,[.raw 2 0x1df7fd5 23 0x53e0a38053705310a2f052e0219061602101413013002]⟩,⟨2,0x148248d9ae873939035a0,0x1010012000111,[.raw 2 0x1df7fd5 6 0x13502013002]⟩,⟨2,0x19b32a9e5a67620d4e4b40,0x110100201100,[.raw 2 0x35dff5f 26 0x13e013a012b06012a01290128012701261421141a461901af11]⟩,⟨2,0x2d4c78435f8874ee5faa2a,0x110101200100,[.raw 2 0x35ddfdf 18 0x13e013c013b013a012b0a01310203020106]⟩,⟨2,0x5eadc3dceade5b1f1d0b0,0x110110200100,[.raw 2 0x35d7fdf 24 0x13e013a01340131012b0a013e013c01330131012b04030c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t659.length) := [(0xc83600e51586fb8a079ac,3,38),(0x3092b2d1d2912629ec1562,3,39),(0x2735e73b74e4d78a9dfa9a,3,40),(0x1c509345f92108906c9b18,13,13),(0x2092818e81d754e2cbd128,13,18),(0x1ad8a0d44b71aa5a197722,13,51),(0x431d221bdaaaa131444ee,13,55),(0x61af65696cf98d3a793d54,14,14),(0x2a9389a1c5fb48c8e45cc,14,39),(0x6e3d6971b00adb78da1cd2,14,55),(0x6c0684cf672b43aa1d55a0,15,44),(0x88a70bb2f5c98e20fd429a,17,43),(0x9c963fb9aec96974cb408,17,44),(0x65dca5776e1f1e0470c72c,18,51),(0x250497b377a6992f5ae4d8,19,43),(0x4efd80404f7cee90d209a8,22,56),(0x68db416d1c408005f0864,22,58),(0x3b5fe92f50ae64a85d182a,23,46),(0x192ea8035f6d895d226e3c,23,48),(0x1bc26e5ca8c64c4e6c7700,24,24),(0xcc2fd36249aeb17797dfa,24,39),(0x38a5f1d1265d1030396e2,24,40),(0x16e6821b8202a0cd133e76,24,57),(0x2a348ae73ff570bab3253c,25,25),(0x2d4917be1673bb2b842c4c,25,29),(0x90e134a52a6ba5ef6218,25,40),(0x758526f78c259b8fd4e9f0,25,49),(0x3e29a4592bf933c920fd6e,25,57),(0x9bd07703140f0ee337e82,26,39),(0x23dc12b21b29b3ccdd9e5e,26,55),(0x8ec04ada31c6ce6c908c4a,27,62),(0x82b641d9a2f65e7b4a9d0,29,31),(0x9c963fb9aec96974cb408,29,48),(0x549200f8f38cd7ba8448e0,29,52),(0x4aef4b3d6ad2a31a695bc8,30,46),(0x4bc0793939d05b0f83409a,31,58),(0x384bc3c71b14e76f8ddbba,32,59),(0x7a1cd44846be45b410ae7a,32,62),(0x65596b9fc5fb56e299d8a,33,55),(0x1658e030524635935aaa060,33,62),(0x1946e12274db0df9707bbd,38,43),(0x30eadc93ed6a25a1a339,38,44),(0x6b349e1286d3d01cc98aa,38,45),(0xff7a1094f1002c7264f87,38,48),(0xa4d65691396add4191aa2,38,49),(0x1a3d51053b58516112dcfe,38,58),(0x4608a6eeda9e54fa2daa9e,38,62),(0x30b1156d7306b9785e83,39,39),(0x10a9569e165600b032c89d,39,43),(0x1ef021863f7b50f0036db4,39,51),(0x259f7d9cc07516830990e4,39,52),(0xc29525747149c7659cfd9,39,60),(0x621a3e90362b6e270ff4f,40,46),(0x90611e2e2b28811d6d0a8,40,48),(0x2dc94d31d9851317bca58,40,49),(0x13f4c26cc645e268c4d84c,40,56),(0x18ba9f5931d37f9ab2ff8,40,59),(0x39a4c871ff64646a3f75f,41,47),(0xd504a18a88ae6c288dcf3,42,43),(0x82aa8b18dc727a8d73fbe,42,46),(0x95ad90d0cce87c65a168f,42,56),(0x1631ee550360ab17853c14,42,58),(0x9bcd718236ce746b2d4eb,42,60),(0x4d1f60c2312105d485bdce,54,60),(0xb9a6865fa1b462625f857d,57,57)]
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
theorem conclusion : AffineWireTree.Solves t659 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N659

namespace W113Vega13.C00.N660
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t660
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t660.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x14fd7aa7d60554dfc1b51363,0x1001010120110,[.raw 2 0x1f777d7 31 0x1e3d0a3c0f340a33052f052e142b021d0a1a0214060e1e012d19013b020304]⟩,⟨2,0x9ca068bc5b92e442aea37eee,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x139020138020304]⟩,⟨2,0x1236023bdb3f68c9cc208ba82,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,0xe3c18f8b1f47b45392b5e66,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x3fec0bc67ed840ed935e6642,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0x1170457f6b7fb2ce308de47d0,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13d02012a01290128012701261421461f141a01af11]⟩,⟨2,0x491abe23cf207ae96bbcc0f5,0x1001010120000,[.raw 2 0x1f777ff 20 0x13d02012a01290128012701265a21141a01af0f]⟩,⟨2,0x874556d8412e6419a279787d,0x1001010120100,[.raw 2 0x1f777df 23 0x13d0202040a37052e052b0a240221061d021928031411]⟩,⟨2,0xe61ea1afee1049f87cbe77b,0x1001010120010,[.raw 2 0x1f777f7 12 0x13d020104013b0203020206]⟩,⟨2,0x1bf4737bd9be7008f7d8cc98,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c021e3d053a1e380a30052e061f021e0e1d021c061a0a0d1e033219]⟩,⟨2,0x80566fd6577f49b2c9a3bbb4,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b02053d053c053a19370f360a330a300212080e14032d15]⟩,⟨2,0x2c2ec0912c40a72f89c78c14,0x2000100111100,[.raw 2 0x3fdf55f 25 0x12c02053d053c053a19370f360a330a300212080e14032d15]⟩,⟨2,0x2e6495261f7c1015be4362bd6,0x120101010001,[.raw 2 0x37dddfd 8 0x13b02013a020104]⟩,⟨2,0xd388b5790e0005219249b9a,0x110121000111,[.raw 2 0x35ddfd5 30 0x2933802932f042a0b29282102841f01961b2819280f088113013d020304]⟩,⟨2,0x18e203aca209679f53be10c6,0x101102111000,[.raw 2 0x375f57f 6 0x13002013502]⟩,⟨2,0xc77b91e04a6b8b384e6607f6,0x1001201110000,[.raw 2 0x1f7d5ff 8 0x13902012d020104]⟩,⟨2,0xfe92109529b20876d406a778,0x1010010200111,[.raw 2 0x1df7fd5 23 0xa380a3705360f2f052e0a240a23021908161913013002]⟩,⟨2,0x4ccde06fd1e29bc4f230b0ca,0x1021010101100,[.raw 2 0x1f7775f 19 0x13a020a37052e052b0a240221061d0219140f]⟩,⟨2,0x47ec549b26c6f0ddca37521c,0x110021000111,[.raw 2 0x35fdfd5 29 0x1380201be3d193619320227019624241d2e181a17101002fc03029815]⟩,⟨2,0xc6a9416f7d1b0218d938b9ec,0x110012001111,[.raw 2 0x35f7f55 8 0x138020304013902]⟩,⟨2,0x8dbfc25b6ee52e7f14213e6a,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,0x1f33da762dcf6f6aa5aaf6a2,0x110201011001,[.raw 2 0x35fdd7d 12 0x13b020304013c0136012c06]⟩,⟨2,0x76e3fa5bc56df0b9a562e466,0x100200111100,[.raw 2 0x37ff55f 12 0x12b02013901360135020308]⟩,⟨2,0x23a01362cad720ab04d8cae2,0x1010012000111,[.raw 2 0x1df7fd5 6 0x13502013002]⟩,⟨2,0x1464e31c8ce4191c30378a44,0x110120001101,[.raw 2 0x35dff5d 29 0x12d02193d0a3c05370a340a330a30052c0221021e0619140314012319]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t660.length) := [(0xbab6c65c6547c2ab36b69cf8,1,42),(0x1393a86f5b59afe3533a8590,3,40),(0x1a0280b80038ac77946dd7c4,3,42),(0x1b2d360da48d953a7f0c9e73c,13,18),(0xffac9da1a5d28064e7d5e9a0,14,14),(0x68aa587f43235c5a13274dfc,14,22),(0xe97c742b13331066781de6d4,14,54),(0x92503a16950e77e4da26a2a6,14,55),(0x8667ee50e9a56736617f275c,16,22),(0x65f86f8ec0747d8cf115b354,16,43),(0x108494582613f2429489738f8,16,44),(0x879bebe6fceae4251766f4a0,17,18),(0x21a8dc198ff9702677f953d9e,17,43),(0xe9d4b470c888bd8af7e3a998,18,51),(0x18e214d2fe6eca6c4a3d7c43a,18,61),(0xe028580f97264716fe7f4c4,19,26),(0x290d58d5be6a6dfb14a491ac8,19,43),(0x244a25031dab3e92b6c9f67d8,19,44),(0x2718ac6b9d597a285de3ccc68,19,51),(0xf14dc228efb4076501cf966c,19,61),(0xa8831df69b95c8e8be6f3416,20,47),(0xef2046f26cd3c5922f2732f4,22,22),(0x67067daf4e15e28f2d8b4be,22,42),(0x35a9bba08d4615ab08d1b0d2,22,55),(0x54ff4b95b410b7d71e324eb90,23,61),(0x2eaf6f0876019130e70648fb8,24,35),(0x12e3a7c4631d53e99939c9fc0,25,29),(0x29efa812d0ad800e0c315924,26,26),(0x1d363c55a9463e8496943c4f2,26,43),(0x8ddb7499286a38f7d48264d2,26,47),(0x4a12989a85ebbb38f91504458,26,55),(0x1b72a500c4f05b3046716b414,26,61),(0x5c965b5dc020abca1c7e784e,27,55),(0x2922f83bba2112ff80e1580,29,29),(0x130f58a1808866c4165e3e034,29,32),(0x17cb3f82ba0c93d1f88c1742,29,41),(0xa44e5971cf0f55238ade842,29,59),(0xe1fe2f03b2e1df0b24d0ef4c,30,31),(0x2398047f55b50926e6bdbc93a,30,45),(0x9ebade52224261108d678a16,30,46),(0x3ba8e61086697540643439bc,31,31),(0x191afedb974fb190ebfa82dc,31,39),(0x16e24089af984bc2d26521f1a,32,50),(0x23064dc26f9dfb1b97c3e3ea,32,57),(0x5b8d705f951e787a087dabec,33,47),(0x38d2a41bc65766ac4cb83854e,33,55),(0xa3ead073d8745c930fb905e,35,38),(0xb1e7d1372c65d9dd80352a2,35,42),(0x3f9154216226f63623042aa8,38,43),(0x2b99caea5fdbcafb03bf2596,38,50),(0x45f9f520a81291d8bdbd652,39,39),(0x4efe0269648944cca218fb7,39,42),(0x1a2ce4f96a6e3f6eecac3657,39,44),(0x3b2bf6b7b3120b88ce87df15,39,46),(0x4caaac3a6058d0b7e0710d9,39,47),(0x1be59391f15864c4816cd30e,39,48),(0xf51a7b6a65c498a55a2e68b,39,50),(0x55f7cc334174aaa163ae7f6,39,57),(0x5f5ab2c9f5fc233e3d8fc763,39,60),(0x2f608379881597f322d87caa,40,55),(0x3b326fc77eb339fc5ba29f5,40,59),(0x1adf0bca6e6417127fdc5e1f,41,47),(0xa0cec77d5dd633a08beab3f,42,46),(0x23484b49f6acefe577dfa381,42,51),(0x2faeb903ab04fed2c506e276,42,56),(0x8053efd24d35e4ba237e8e30,42,61),(0x4d000b5a431e3167092f4d5a,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t660 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N660

namespace W113Vega13.C00.N661
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t661
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t661.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xf6ec94c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020904]⟩,⟨2,0x2195bff,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020138020904]⟩,⟨2,0xaf9785,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020904]⟩,⟨2,0xcad2a70,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,0xc3e5b5,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013802]⟩,⟨2,0x582b96c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304013802]⟩,⟨2,0x40b1942,0x110121001110,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0x1b3868b,0x120101010001,[.raw 2 0x37dddfd 8 0x13b02013a020104]⟩,⟨2,0x1b71e3b,0x110012000111,[.raw 2 0x35f7fd5 8 0x138020139020304]⟩,⟨2,0x44c30ad,0x110012001111,[.raw 2 0x35f7f55 8 0x138020304013902]⟩,⟨2,0x419ab22,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x2e71bcd,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩,⟨2,0x3ac8dfc,0x1021010101110,[.raw 2 0x1f77757 8 0x13a020104013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t661.length) := [(0x5fb45,0,0),(0xbf31f,0,1),(0xbf1b2,0,2),(0xbf3b6,0,3),(0xbf5a9,0,4),(0xbf218,0,5),(0xbf47f,0,6),(0xbf226,0,7),(0xbf218,0,8),(0xbf3f9,0,9),(0xbf464,0,10),(0xbf38c,0,11),(0xbf2ea,0,12),(0x5f9e5,1,1),(0xbf43c,1,2),(0x4ac98655,1,3),(0xbf30a,1,4),(0xbf3cd,1,5),(0xbf3eb,1,6),(0xbf3a7,1,7),(0xbf3a3,1,8),(0xbf3b2,1,9),(0xbf3c0,1,10),(0xbf38e,1,11),(0xbf36b,1,12),(0x2db217e1,1,14),(0x2e4485fb,1,32),(0x14c3bb6ee,1,43),(0x55eedf1,1,48),(0x12db121a8,1,51),(0x3aba4474,1,52),(0x8ce19eeb,1,56),(0x4ca80437,1,58),(0x5fbe8,2,2),(0xbf39e,2,3),(0xbf31f,2,4),(0xbf3cc,2,5),(0xbf4f5,2,6),(0xbefa2,2,7),(0xbf334,2,8),(0xbf353,2,9),(0xbf53c,2,10),(0xbf304,2,11),(0xbf43e,2,12),(0xe039cb1,2,39),(0x4080a8cf,2,60),(0xb51dccb4,3,3),(0xbf3bb,3,4),(0xbf371,3,5),(0xbf375,3,6),(0xbf39a,3,7),(0xbf395,3,8),(0xbf387,3,9),(0xbf39c,3,10),(0xbf39c,3,11),(0xbf372,3,12),(0x998d02a,3,39),(0x1afbcdda,3,43),(0xcb434f58,3,44),(0x194d19f77,3,49),(0x9402c80d,3,54),(0x104ff5f23,3,55),(0x516a92b3,3,58),(0x658234a9,3,60),(0x5fad6,4,4),(0xbf342,4,5),(0xbf144,4,6),(0xbf3af,4,7),(0xbf3ea,4,8),(0xbf262,4,9),(0xbf283,4,10),(0xbf2eb,4,11),(0xbf2bf,4,12),(0x5fa53,5,5),(0xbf2b5,5,6),(0xbf49e,5,7),(0xbf508,5,8),(0xbf325,5,9),(0xbf284,5,10),(0xbf322,5,11),(0xbf382,5,12),(0x5f9ea,6,6),(0xbf479,6,7),(0xbf20b,6,8),(0xbf430,6,9),(0xbf4ff,6,10),(0xbf471,6,11),(0xbf2f7,6,12),(0x126784c5e,6,60),(0x5f91c,7,7),(0xbf240,7,8),(0xbf59b,7,9),(0xbf450,7,10),(0xbf4fe,7,11),(0xbf7c6,7,12),(0x5fa01,8,8),(0xbf3bf,8,9),(0xbf37a,8,10),(0xbf3ac,8,11),(0xbf604,8,12),(0x5f9f0,9,9),(0xbf391,9,10),(0xbf3c3,9,11),(0xbf1ef,9,12),(0x5fa30,10,10),(0xbf368,10,11),(0xbf14e,10,12),(0x5fa23,11,11),(0xbf34e,11,12),(0x5f890,12,12),(0x3beab222,13,35),(0x6614919,14,35),(0xd99c287,17,60),(0xc1e3ef,22,43),(0x1e9f470a,24,35),(0x5ef238,24,39),(0x730938f,24,47),(0xaf733d,24,57),(0x121a62b4,24,60),(0x396704c5,25,57),(0x133d68,26,39),(0x45bbe81,29,52),(0x18e7ca30,31,43),(0x175691a8,31,46),(0x86ee693,31,51),(0x1270bf9d,31,52),(0x546ef1,35,39),(0x15f1e2b4,35,43),(0x469ce8ab,35,48),(0x2bc14764,35,51),(0x2691b78f,35,52),(0xc4f9ece,35,58),(0xfedcfaf,36,43),(0x2ce18126,36,46),(0xb7c880e,36,51),(0x320b752,39,44),(0x4f86a6e,39,46),(0x5e59a3f,39,48),(0x50f1615,39,51),(0xda2665,39,53),(0x59f8367,39,56),(0x121561c7,43,46),(0x6ec3f26d,43,50),(0x511675d,43,60),(0x21919bd8,46,47),(0x205144bc,46,60),(0x1b1023f1,47,48),(0x9a744e6,47,57),(0x30180d70,47,60),(0x69c264b,48,51),(0xf4e4004,48,57),(0x6c99a29c,48,60),(0x1038793a,50,51),(0x3c652892,50,58),(0x3eaaefd,51,55),(0x4d8f99db,51,60),(0x4a9347bb,52,60),(0x10873ce7,57,57),(0x2660b534,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x19338ba,![1,1,3,0,0,-2,-2,-4,-3,2,0,4,4]),(0x47eda,![7,10,37,0,-6,-4,20,-30,-1,10,26,-23,-40]),(0x58ee30,![40,-12,-18,0,33,-19,-12,-12,-5,-11,2,-6,-11]),(0xa51518,![1,0,4,0,-1,-2,2,-2,-1,-1,2,0,-1]),(0xd08b3,![7,0,40,0,-6,-16,16,-21,-15,-10,15,1,-6]),(0xbfeef,![14,0,10,0,-16,0,-40,11,-18,-1,5,11,16]),(0xd10ff,![8,0,18,0,-11,-8,-5,40,17,-14,-14,-7,-40]),(72866,![33,0,-40,0,-25,-27,40,30,-38,31,24,25,-15])]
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
theorem conclusion : AffineWireTree.Solves t661 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N661

namespace W113Vega13.C00.N662
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t662
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t662.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x284bccb48,0x1001200111000,[.raw 2 0x1f7f57f 24 0x138027d35193419317d2b012a04293c1f0a1d281b029313]⟩,⟨2,0x769789050,0x2001100111000,[.raw 2 0x3f5f57f 33 0x1380201eb3701b93501a02b022a14210a200a1f141a0a190a11140f5e0e03d619]⟩,⟨2,0x1d70922050,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020137020904]⟩,⟨2,0x153a3e348,0x110101020110,[.raw 2 0x35ddfd7 12 0x1340133012b060131020304]⟩,⟨2,0x2fc964408,0x110101021110,[.raw 2 0x35ddf57 12 0x1340133012b020308013102]⟩,⟨2,0x5cb0ee2e0,0x110211000111,[.raw 2 0x35f5fd5 24 0x7d35193419317d2b012a04293c1f0a1d281b029313013802]⟩,⟨2,0x1099416f0,0x2110011000111,[.raw 2 0x35f5fd5 33 0x1eb3701b93501a02b022a14210a200a1f141a0a190a11140f5e0e03d619013802]⟩,⟨2,0x91fefac68,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020134020304]⟩,⟨2,0x383c6affc,0x1001020111001,[.raw 2 0x1f7f57d 8 0x131020304013402]⟩,⟨2,0x2181fb7fc,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13202013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t662.length) := [(0x7825ba5390,1,9),(0x1bd4cf0d60,2,22),(0x3fdbd6ef0,2,39),(0xa8b31b0d8,3,18),(0x33d1d1b488,3,22),(0x1215e36ee0,3,26),(0x1c40434318,3,28),(0xb3ef2ed8,3,33),(0x92a5d44c,3,40),(0x2b6490a2c,3,41),(0x1f015b68d0,3,49),(0x6bb692481c,3,50),(0x1b99d43053c,3,55),(0x944315a6a8,6,56),(0xbf02005c0,9,22),(0x2b3e28bf0,13,29),(0x83701ca220,13,35),(0xe52a2db30,13,45),(0x19c58717a0,13,55),(0x14440fda0,14,22),(0x1c04819be0,14,35),(0xb75e67898,14,51),(0x12ab93a590,19,43),(0x2493044d60,22,43),(0x1365fd47d8,22,51),(0x143d329ffa,22,52),(0x1545b6a30,23,46),(0xaf1aae240,24,29),(0x49e2b7f10,24,31),(0x4747cf8a80,24,35),(0xbac5b24c8,24,54),(0x10c7b0ccc8,24,55),(0x5c22ed7ed8,24,56),(0xc99e078d0,25,25),(0x77e4723d0,25,29),(0xd16d7efc0,25,31),(0x596d0ef58,25,43),(0x1f80b12e08,25,46),(0x1545b6a30,25,48),(0x2fda9efed0,25,55),(0xe18309118,28,43),(0x73188bcd0,29,32),(0x3e952e5ad0,29,35),(0x6ba3d1e20,29,43),(0x6bd0a4628,29,48),(0x2db3d4f770,29,51),(0x20b1b237da,29,52),(0x221c8399e0,30,43),(0x87248e926,30,46),(0x334576f2d2,31,46),(0x2d1411344c,31,52),(0x7645102c8,33,43),(0x2ebcfe58,35,38),(0x11c6f600d0,35,39),(0x791ca99c42,35,46),(0x89b1d9ec58,35,51),(0x136b5da57e,35,52),(0x94439ccf70,36,46),(0xf5e974b4,39,43),(0x238d6eca7,39,52),(0x49a8a6b5c,39,53),(0x99e9067c,41,43),(0x27563c508c,43,50),(0xa3e0416ac,43,51),(0x70c870ec00,43,55),(0x716a3f8b68,43,56),(0x3205546014,45,51),(0x1b07f81575,45,52),(0x2cd2c9d2dc,46,49),(0xa44c5f334,46,55),(0x67f1bcb615,46,56),(0x10d899af64,48,55),(0x4c4e084950,48,56),(0x33935e605c,49,49),(0x681a48698,51,51),(0xb06fcac90,51,54),(0x7488837960,51,55),(0xd2cceb7220,51,56),(0x351d85b77,52,54),(0xa93b3be2fc,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t662 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N662

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve662 : AffineWireTree.Solves t662 goal := N662.conclusion
theorem solve661 : AffineWireTree.Solves t661 goal := N661.conclusion
theorem solve660 : AffineWireTree.Solves t660 goal := N660.conclusion
theorem solve659 : AffineWireTree.Solves t659 goal := N659.conclusion
theorem solve658 : AffineWireTree.Solves t658 goal := N658.conclusion
theorem solve657 : AffineWireTree.Solves t657 goal := AffineWireTree.combine t657 l657 goal solve658 solve659
theorem solve656 : AffineWireTree.Solves t656 goal := AffineWireTree.combine t656 l656 goal solve657 solve660
theorem solve655 : AffineWireTree.Solves t655 goal := AffineWireTree.combine t655 l655 goal solve656 solve661
theorem solve654 : AffineWireTree.Solves t654 goal := N654.conclusion
theorem solve653 : AffineWireTree.Solves t653 goal := AffineWireTree.combine t653 l653 goal solve654 solve655
theorem solve652 : AffineWireTree.Solves t652 goal := N652.conclusion
theorem solve651 : AffineWireTree.Solves t651 goal := N651.conclusion
theorem solve650 : AffineWireTree.Solves t650 goal := N650.conclusion
theorem solve649 : AffineWireTree.Solves t649 goal := N649.conclusion
theorem solve648 : AffineWireTree.Solves t648 goal := AffineWireTree.combine t648 l648 goal solve649 solve650
theorem solve647 : AffineWireTree.Solves t647 goal := AffineWireTree.combine t647 l647 goal solve648 solve651
theorem solve646 : AffineWireTree.Solves t646 goal := AffineWireTree.combine t646 l646 goal solve647 solve652
theorem solve645 : AffineWireTree.Solves t645 goal := AffineWireTree.combine t645 l645 goal solve646 solve653
theorem solve644 : AffineWireTree.Solves t644 goal := N644.conclusion
theorem solve643 : AffineWireTree.Solves t643 goal := N643.conclusion
theorem solve642 : AffineWireTree.Solves t642 goal := N642.conclusion
theorem solve641 : AffineWireTree.Solves t641 goal := N641.conclusion
theorem solve640 : AffineWireTree.Solves t640 goal := N640.conclusion
theorem solve639 : AffineWireTree.Solves t639 goal := AffineWireTree.combine t639 l639 goal solve640 solve641
theorem solve638 : AffineWireTree.Solves t638 goal := AffineWireTree.combine t638 l638 goal solve639 solve642
theorem solve637 : AffineWireTree.Solves t637 goal := AffineWireTree.combine t637 l637 goal solve638 solve643
theorem solve636 : AffineWireTree.Solves t636 goal := AffineWireTree.combine t636 l636 goal solve637 solve644
theorem solve635 : AffineWireTree.Solves t635 goal := N635.conclusion
theorem solve634 : AffineWireTree.Solves t634 goal := N634.conclusion
theorem solve633 : AffineWireTree.Solves t633 goal := N633.conclusion
theorem solve632 : AffineWireTree.Solves t632 goal := AffineWireTree.combine t632 l632 goal solve633 solve634
theorem solve631 : AffineWireTree.Solves t631 goal := AffineWireTree.combine t631 l631 goal solve632 solve635
theorem solve630 : AffineWireTree.Solves t630 goal := AffineWireTree.combine t630 l630 goal solve631 solve636
theorem solve629 : AffineWireTree.Solves t629 goal := AffineWireTree.combine t629 l629 goal solve630 solve645
theorem solve628 : AffineWireTree.Solves t628 goal := AffineWireTree.combine t628 l628 goal solve629 solve662
theorem solve627 : AffineWireTree.Solves t627 goal := N627.conclusion
theorem solve626 : AffineWireTree.Solves t626 goal := N626.conclusion
theorem solve625 : AffineWireTree.Solves t625 goal := AffineWireTree.combine t625 l625 goal solve626 solve627
theorem solve624 : AffineWireTree.Solves t624 goal := N624.conclusion
theorem solve623 : AffineWireTree.Solves t623 goal := AffineWireTree.combine t623 l623 goal solve624 solve625
theorem solve622 : AffineWireTree.Solves t622 goal := N622.conclusion
theorem solve621 : AffineWireTree.Solves t621 goal := N621.conclusion
theorem solve620 : AffineWireTree.Solves t620 goal := AffineWireTree.combine t620 l620 goal solve621 solve622
theorem solve619 : AffineWireTree.Solves t619 goal := N619.conclusion
theorem solve618 : AffineWireTree.Solves t618 goal := AffineWireTree.combine t618 l618 goal solve619 solve620
theorem solve617 : AffineWireTree.Solves t617 goal := N617.conclusion
theorem solve616 : AffineWireTree.Solves t616 goal := N616.conclusion
theorem solve615 : AffineWireTree.Solves t615 goal := AffineWireTree.combine t615 l615 goal solve616 solve617
theorem solve614 : AffineWireTree.Solves t614 goal := N614.conclusion
theorem solve613 : AffineWireTree.Solves t613 goal := N613.conclusion
theorem solve612 : AffineWireTree.Solves t612 goal := AffineWireTree.combine t612 l612 goal solve613 solve614
theorem solve611 : AffineWireTree.Solves t611 goal := AffineWireTree.combine t611 l611 goal solve612 solve615
theorem solve610 : AffineWireTree.Solves t610 goal := N610.conclusion
theorem solve609 : AffineWireTree.Solves t609 goal := N609.conclusion
theorem solve608 : AffineWireTree.Solves t608 goal := AffineWireTree.combine t608 l608 goal solve609 solve610
theorem solve607 : AffineWireTree.Solves t607 goal := N607.conclusion
theorem solve606 : AffineWireTree.Solves t606 goal := AffineWireTree.combine t606 l606 goal solve607 solve608
theorem solve605 : AffineWireTree.Solves t605 goal := N605.conclusion
theorem solve604 : AffineWireTree.Solves t604 goal := AffineWireTree.combine t604 l604 goal solve605 solve606
theorem solve603 : AffineWireTree.Solves t603 goal := AffineWireTree.combine t603 l603 goal solve604 solve611
theorem solve602 : AffineWireTree.Solves t602 goal := AffineWireTree.combine t602 l602 goal solve603 solve618
theorem solve601 : AffineWireTree.Solves t601 goal := N601.conclusion
theorem solve600 : AffineWireTree.Solves t600 goal := N600.conclusion
theorem solve599 : AffineWireTree.Solves t599 goal := N599.conclusion
theorem solve598 : AffineWireTree.Solves t598 goal := N598.conclusion
theorem solve597 : AffineWireTree.Solves t597 goal := N597.conclusion
theorem solve596 : AffineWireTree.Solves t596 goal := N596.conclusion
theorem solve595 : AffineWireTree.Solves t595 goal := N595.conclusion
theorem solve594 : AffineWireTree.Solves t594 goal := AffineWireTree.combine t594 l594 goal solve595 solve596
theorem solve593 : AffineWireTree.Solves t593 goal := AffineWireTree.combine t593 l593 goal solve594 solve597
theorem solve592 : AffineWireTree.Solves t592 goal := AffineWireTree.combine t592 l592 goal solve593 solve598
theorem solve591 : AffineWireTree.Solves t591 goal := N591.conclusion
theorem solve590 : AffineWireTree.Solves t590 goal := AffineWireTree.combine t590 l590 goal solve591 solve592
theorem solve589 : AffineWireTree.Solves t589 goal := AffineWireTree.combine t589 l589 goal solve590 solve599
theorem solve588 : AffineWireTree.Solves t588 goal := N588.conclusion
theorem solve587 : AffineWireTree.Solves t587 goal := N587.conclusion
theorem solve586 : AffineWireTree.Solves t586 goal := N586.conclusion
theorem solve585 : AffineWireTree.Solves t585 goal := N585.conclusion
theorem solve584 : AffineWireTree.Solves t584 goal := AffineWireTree.combine t584 l584 goal solve585 solve586
theorem solve583 : AffineWireTree.Solves t583 goal := AffineWireTree.combine t583 l583 goal solve584 solve587
theorem solve582 : AffineWireTree.Solves t582 goal := AffineWireTree.combine t582 l582 goal solve583 solve588
theorem solve581 : AffineWireTree.Solves t581 goal := AffineWireTree.combine t581 l581 goal solve582 solve589
theorem solve580 : AffineWireTree.Solves t580 goal := AffineWireTree.combine t580 l580 goal solve581 solve600
theorem solve579 : AffineWireTree.Solves t579 goal := N579.conclusion
theorem solve578 : AffineWireTree.Solves t578 goal := AffineWireTree.combine t578 l578 goal solve579 solve580
theorem solve577 : AffineWireTree.Solves t577 goal := AffineWireTree.combine t577 l577 goal solve578 solve601
theorem solve576 : AffineWireTree.Solves t576 goal := AffineWireTree.combine t576 l576 goal solve577 solve602
theorem solve575 : AffineWireTree.Solves t575 goal := N575.conclusion
theorem solve574 : AffineWireTree.Solves t574 goal := N574.conclusion
theorem solve573 : AffineWireTree.Solves t573 goal := AffineWireTree.combine t573 l573 goal solve574 solve575
theorem solve572 : AffineWireTree.Solves t572 goal := AffineWireTree.combine t572 l572 goal solve573 solve576
theorem solve571 : AffineWireTree.Solves t571 goal := AffineWireTree.combine t571 l571 goal solve572 solve623
theorem solve570 : AffineWireTree.Solves t570 goal := AffineWireTree.combine t570 l570 goal solve571 solve628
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
    have v570 : Valid t570 x := by
      refine push_valid 38 t506 ⟨negLinear l506, true⟩ x v506 ?_
      change 0 < evalLinear (negLinear l506) x
      rw [evalLinear_neg, e506]
      exact neg_pos.mpr (hneg 4220 (by decide))
    exact solve570 x (fun j => hw.nonneg _) (weights_mass w hw) v570
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
