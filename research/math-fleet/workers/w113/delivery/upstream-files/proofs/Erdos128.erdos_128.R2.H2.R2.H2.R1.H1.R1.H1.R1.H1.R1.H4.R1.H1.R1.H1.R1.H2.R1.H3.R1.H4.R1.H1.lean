import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
def t704 := AffineClosure.negative t484 l484
def l704 : Linear 13 := ![1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1,1]
def t894 := AffineClosure.negative t704 l704
def l894 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t895 := AffineClosure.positive t894 l894
def l895 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t896 := AffineClosure.positive t895 l895
def l896 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t897 := AffineClosure.positive t896 l896
def l897 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t898 := AffineClosure.positive t897 l897
def l898 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t899 := AffineClosure.positive t898 l898
def t900 := AffineClosure.negative t898 l898
def t901 := AffineClosure.negative t897 l897
def l901 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t902 := AffineClosure.positive t901 l901
def l902 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t903 := AffineClosure.positive t902 l902
def l903 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,-1]
def t904 := AffineClosure.positive t903 l903
def l904 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t905 := AffineClosure.positive t904 l904
def l905 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t906 := AffineClosure.positive t905 l905
def t907 := AffineClosure.negative t905 l905
def t908 := AffineClosure.negative t904 l904
def l908 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t909 := AffineClosure.positive t908 l908
def t910 := AffineClosure.negative t908 l908
def t911 := AffineClosure.negative t903 l903
def l911 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t912 := AffineClosure.positive t911 l911
def t913 := AffineClosure.negative t911 l911
def t914 := AffineClosure.negative t902 l902
def t915 := AffineClosure.negative t901 l901
def l915 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t916 := AffineClosure.positive t915 l915
def l916 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t917 := AffineClosure.positive t916 l916
def l917 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t918 := AffineClosure.positive t917 l917
def t919 := AffineClosure.negative t917 l917
def t920 := AffineClosure.negative t916 l916
def l920 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t921 := AffineClosure.positive t920 l920
def t922 := AffineClosure.negative t920 l920
def t923 := AffineClosure.negative t915 l915
def l923 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t924 := AffineClosure.positive t923 l923
def t925 := AffineClosure.negative t923 l923
def t926 := AffineClosure.negative t896 l896
def l926 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t927 := AffineClosure.positive t926 l926
def l927 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,-1,1,1,-1,1]
def t928 := AffineClosure.positive t927 l927
def t929 := AffineClosure.negative t927 l927
def l929 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t930 := AffineClosure.positive t929 l929
def t931 := AffineClosure.negative t929 l929
def t932 := AffineClosure.negative t926 l926
def l932 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,1]
def t933 := AffineClosure.positive t932 l932
def l933 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,-1,1,1,-1,1]
def t934 := AffineClosure.positive t933 l933
def t935 := AffineClosure.negative t933 l933
def l935 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t936 := AffineClosure.positive t935 l935
def t937 := AffineClosure.negative t935 l935
def l937 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,1,1,1,-1]
def t938 := AffineClosure.positive t937 l937
def l938 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,1,-1,-1,-1,-1]
def t939 := AffineClosure.positive t938 l938
def l939 : Linear 13 := ![-1,-1,1,-1,-1,1,1,1,1,-1,-1,-1,1]
def t940 := AffineClosure.positive t939 l939
def t941 := AffineClosure.negative t939 l939
def t942 := AffineClosure.negative t938 l938
def t943 := AffineClosure.negative t937 l937
def t944 := AffineClosure.negative t932 l932
def l944 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t945 := AffineClosure.positive t944 l944
def l945 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t946 := AffineClosure.positive t945 l945
def t947 := AffineClosure.negative t945 l945
def t948 := AffineClosure.negative t944 l944
def l948 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,-1]
def t949 := AffineClosure.positive t948 l948
def l949 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t950 := AffineClosure.positive t949 l949
def l950 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,1]
def t951 := AffineClosure.positive t950 l950
def t952 := AffineClosure.negative t950 l950
def t953 := AffineClosure.negative t949 l949
def l953 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t954 := AffineClosure.positive t953 l953
def t955 := AffineClosure.negative t953 l953
def t956 := AffineClosure.negative t948 l948
def l956 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1]
def t957 := AffineClosure.positive t956 l956
def t958 := AffineClosure.negative t956 l956
def t959 := AffineClosure.negative t895 l895
def l959 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t960 := AffineClosure.positive t959 l959
def l960 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t961 := AffineClosure.positive t960 l960
def l961 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t962 := AffineClosure.positive t961 l961
def l962 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t963 := AffineClosure.positive t962 l962
def l963 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t964 := AffineClosure.positive t963 l963
def l964 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t965 := AffineClosure.positive t964 l964
def t966 := AffineClosure.negative t964 l964
def t967 := AffineClosure.negative t963 l963
def l967 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t968 := AffineClosure.positive t967 l967
def t969 := AffineClosure.negative t967 l967
def t970 := AffineClosure.negative t962 l962
def l970 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t971 := AffineClosure.positive t970 l970
def l971 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t972 := AffineClosure.positive t971 l971
def t973 := AffineClosure.negative t971 l971
def t974 := AffineClosure.negative t970 l970
def t975 := AffineClosure.negative t961 l961
def t976 := AffineClosure.negative t960 l960
def l976 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t977 := AffineClosure.positive t976 l976
def l977 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t978 := AffineClosure.positive t977 l977
def t979 := AffineClosure.negative t977 l977
def t980 := AffineClosure.negative t976 l976
def l980 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t981 := AffineClosure.positive t980 l980
def t982 := AffineClosure.negative t980 l980
def t983 := AffineClosure.negative t959 l959
def l983 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t984 := AffineClosure.positive t983 l983
def l984 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t985 := AffineClosure.positive t984 l984
def t986 := AffineClosure.negative t984 l984
def l986 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t987 := AffineClosure.positive t986 l986
def t988 := AffineClosure.negative t986 l986
def t989 := AffineClosure.negative t983 l983
def l989 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t990 := AffineClosure.positive t989 l989
def t991 := AffineClosure.negative t989 l989
end W113Vega13.C00

namespace W113Vega13.C00.N899
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t899
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t899.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x1684f7802272b6b3de,0x100101211000,[.raw 2 0x37ddd7f 29 0x13902233623310a2f192e022a14220e1d041b0a1a121604150e0e7319]⟩,⟨2,0x53d640aa55c230f66,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c020a38052f0a23041f041d020e050d]⟩,⟨2,0x8b64591a8a6745128,0x1001020111000,[.raw 2 0x1f7f57f 17 0x138020533052f041f021d0215020d0a0d]⟩,⟨2,0xa71ec6556a815f7f8,0x1001010121000,[.raw 2 0x1f7777f 21 0x138023c2f01293c232c21021f021d161b0c0d7311]⟩,⟨2,0x6525ef96acca6e0cc,0x110101021001,[.raw 2 0x35ddf7d 27 0x13502053805370a36053405330531052f041d021b0219020e0a17]⟩,⟨2,0xb580293fddd19c06,0x110121000111,[.raw 2 0x35ddfd5 17 0x533052f041f021d0215020d0a0d013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t899.length) := [(0x8eb8afe4083ba62128,3,16),(0x3c39e986c65de39b3a,11,52),(0x99b1431b388c99ebc,12,13),(0x1d0c312433be044b5e,12,52),(0x28bbc40cbc5cf94fe8,12,53),(0x368f4ba188ebce46,13,39),(0x1674d95b89c1fd7662,13,50),(0x1acc1105d999a06f34,13,56),(0x11760343c5db2dda4c,13,57),(0x84ee2c6b2e8c267d0,14,18),(0xef7a7e8ba7a33718,14,25),(0x9fdf84889420a330,14,39),(0x29cbffb67de81e8202,14,53),(0x8f66b6f011d7b6b6c,14,57),(0x6712f492371fdfbae,16,52),(0x740ec4bce457eb02e,16,53),(0x58838072e17586080,16,55),(0x5b9cb100edbea17a6,17,56),(0xd271d00cde0a8df4,18,29),(0xc66972e8d73ab0d4a,18,47),(0x99ebb0ab761ca176a,18,52),(0x269bc6eee1b911edc,19,29),(0x11cb8b505c20843142,19,52),(0xac8d2b1f85ea8a134,19,56),(0x2adc2cccee9831c54,20,29),(0x268c918293105bca6,20,54),(0x47f0e9bc834d80638,21,29),(0x169c14f2bf2cc4663e,21,47),(0x62a8c2289453cda2c,22,22),(0xb2293076636b95924,22,29),(0xb5f2e634e9da9aeb0,22,36),(0x3f16de297c8a55082,22,47),(0xe0bae9fa5955fa288,22,54),(0x147a6e789178f7218,23,29),(0xfd4d9dc025b7683e,23,47),(0x8e525dbec8294c736,23,51),(0x3045e7879e39d2598,25,25),(0x1901f3a519508c0da,25,39),(0x22966b2d16248c9c,25,42),(0x6fd755f86b49a55b0,25,47),(0x3da004217cc64eb06,25,51),(0x2827503c2b353e922,25,56),(0x36c16082d27a89bca,26,47),(0xb1a21e76d60706f24,26,50),(0x895d5a06177eec342,26,56),(0xb9d455a6a3488fc6,27,39),(0x5fa53c5675b7fe50a,27,50),(0x26b11ec30798a90fc,28,29),(0x9cf001d78c40eae2e,28,47),(0xf4061382c5b206a00,29,33),(0x19c7623bbec12275c,29,39),(0xbf4a307a1bd9655a,29,40),(0x79d5545f608c94bc,29,42),(0xec4fc08e05b3dffd6,29,50),(0x61ed29ca823b1dbb8,29,54),(0x117e00866af10ac680,30,56),(0x3ce8e7c423003ea2c,31,34),(0x409bc420dc6cdae4,32,39),(0x1b17b7c9e9b128838c,33,47),(0xa6623e285e1e5747c,35,36),(0x300b861f2eb2ef501c,35,50),(0x356089e009a603b7e,36,42),(0x23d5c3d5f72d7b219c,36,55),(0x169dfb21f588e88dd,37,39),(0xe2292474ac0b6f52,38,56),(0x23be11ad77902c1cf,39,45),(0x5c0da0524de1d1ca5,39,47),(0x6e5811dcf7ad2580,39,49),(0x1c2a61c1e87661bbb,39,51),(0x17962680d722b9a39,39,57),(0x1a5e968b01675612ee,45,50),(0x285f2d6352f430aa7a,45,54),(0xd2a84af2ec81be57e,45,55),(0x504a2962b0d8a02887,46,50),(0x207ccae995885d3e4f,47,55),(0x6609edb973b349e295,49,50),(0x1604e910558c313d23,50,51),(0x29be635f6ec499b09b,50,54),(0xd0290da10f6da12a0,51,51),(0x25fb1cadc62a22e30f,52,55),(0x1867bfa94776120d0d,52,57),(0xfad7873d6de4553db,53,53),(0x7c6ed73b46f9680e,53,55),(0x8a85cb741931190790,53,57),(0x18b55ecd234bbf4e98,54,54),(0x290aaaa6c00bd11541,57,57)]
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
theorem conclusion : AffineWireTree.Solves t899 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N899

namespace W113Vega13.C00.N900
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t900
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t900.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3b81859be1bef0bb20,0x1001010120110,[.raw 2 0x1f777d7 27 0x53905380f370f3605340f330a2f061d041b0619040d1417013502]⟩,⟨2,0x19a78a62e5458299b0,0x100101111200,[.raw 2 0x37dd57f 27 0x53705350a340a33052f0a230420021b021902120a061917013902]⟩,⟨2,0x8a48f9a50058facf10,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013902]⟩,⟨2,0xebcaefd46d073ec20,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c020a38052f0a23041f041d020e050d]⟩,⟨2,0xa24e2c10f0e0792d0,0x1001010120001,[.raw 2 0x1f777fd 23 0x131020536053523341e2e01270821021d020e0a0d3c13]⟩,⟨2,0x1ab62c14c20b93ad4e,0x1001020111000,[.raw 2 0x1f7f57f 17 0x138020533052f041f021d0215020d0a0d]⟩,⟨2,0x34ada8aa06a357f682,0x1001010121000,[.raw 2 0x1f7777f 21 0x138023c2f01293c232c21021f021d161b0c0d7311]⟩,⟨2,0x6c2dd23755bd3d840,0x110101021001,[.raw 2 0x35ddf7d 27 0x13502053905380f370f3605340f330a2f061d041b0619040d1417]⟩,⟨2,0x95c032a011a041b60,0x110101021110,[.raw 2 0x35ddf57 23 0x536053523341e2e01270821021d020e0a0d3c13013102]⟩,⟨2,0x29145ec7cdfcaf9be0,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1390224022306013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t900.length) := [(0x5c248fcd1bcfaed6c0,3,16),(0x56b37b0fea8a91730,6,39),(0x2ef696a0ddc451581b0,11,52),(0xa9405f6a5d2b8721c0,12,18),(0xc23cfff75efdd5aae0,12,52),(0xd6fb3af44b7f68bb0,14,39),(0x72f10494932857066c,15,56),(0x4cc260fb30777a2f70,16,52),(0x1d14cd9f48ba144906,16,56),(0x30e1dd58fb9b235f70,17,47),(0x1e2af8092fbbd9970e,17,56),(0x14bdd99e5676ff7d5c0,18,36),(0xe39e252ddf80cd79b0,18,53),(0x16d32854d001d159e8e,18,56),(0xcfc4d247d78cfbb5e0,19,52),(0x720a4e5ee54afa42f0,19,53),(0x868ec832acd35c6f8,19,56),(0x2ca9e4f2d8a5455b60,20,51),(0x852058a114c54c97c0,20,54),(0x4260d2ad717b719480,21,29),(0x12dbdfaa083817668d0,21,47),(0x1422cdc64fbc687140,22,36),(0x6d46d6e78281930b90,22,57),(0xf18e29b6dbdf014c0,23,25),(0x21203ab9b8cf180a20,23,29),(0x2c11357f10eec887a0,23,36),(0x1ad75f723738eb4d0,23,39),(0x988c1532d0845cc0,23,42),(0x62a9e5bf3d575835e0,23,47),(0x322b8fa7cf8a0b1050,23,51),(0x40af8f4f57b04d57c0,25,25),(0x2d955f1a6067d65f20,25,29),(0xd5286ea950111b040,25,39),(0x95498d231e098e7ef0,25,51),(0x87393ad11cf177fdd2,25,56),(0x25635cfa114be6cfee0,25,57),(0x5a2042cd1bb5592670,26,47),(0x43898426ae0ee770c8,26,56),(0x7e98f3d8ddadc4c50,27,39),(0x3a1a5d8e58da83b3a0,27,47),(0x11632b3bb27bc66480,28,29),(0x8e986d7938addab260,28,36),(0xa937b32ccc6b7cc60,28,47),(0x1e21f3a650f1ee5fe0,29,32),(0xded8a1a2aa85541c0,29,39),(0x73bbb831aa99d7bdd0,29,46),(0x108e1b3f1448b8320b0,29,50),(0x1969a654c9bc1f1720,29,53),(0x399f5d03c15d08ecd0,29,55),(0x953e45fe2e7406bd90,30,51),(0xe26b0d20961cafa32e,30,56),(0x12ad96f6094d64901c0,31,35),(0x2e4c6e234184cc5980,31,36),(0xaa01ae85be90100c0,32,47),(0xb765cbd55f55656a80,33,36),(0x1319ae0b91463ad7300,34,50),(0x2d71b7c4c8f499e64c0,35,50),(0x336005f45e1109c0840,35,57),(0x7b9ef9d2b23ff00450,36,50),(0x1393c3ab6417ebe1a0,39,47),(0x1c677de6f0f0a791c0,39,51),(0x60750514ce08c89e0,39,52),(0xf7808fbe946e4a550,39,53),(0x45628e0f9e2c11a98,42,50),(0x1f5ea04e04f05ded8,42,57),(0x8e3fd2d337ac239fa8,44,51),(0x5bc85d2b99e7878420,44,54),(0x25e480a77c663d2a38,46,51),(0x130d8b1cc6a08db25b8,46,54),(0x4d32d3c261817056b8,47,48),(0xaa49de4919c57b68a8,47,52),(0xa10e41d7faa335d560,47,55),(0x219ad4ccd965c89129d,48,56),(0x2446d54bfc2711b2758,50,51),(0x13480c1cdeaa9758210,50,54),(0x70d3ad15cc183a4a8,51,54),(0x6a626ffda01304b878,51,56),(0xbdbb48e17f1bb22e68,52,52),(0x61fb849165cf672b01,52,56),(0xe2afcf1c1100b6fd70,54,54),(0x23d59e814fb5712c08,54,55),(0xb042c5ce0c9a4cfaa8,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t900 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N900

namespace W113Vega13.C00.N906
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t906
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t906.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x16987f16c88f513aa56e0a,0x100121100,[.raw 2 0x3fdf75f 22 0x1390202290128012701261421141a0a0e3c0d01af11]⟩,⟨2,0x15bfacb5623a24a32c5ee8,0x100111200,[.raw 2 0x3fdf57f 22 0x13902012a01290128012701261421141a460e01af11]⟩,⟨2,0xc835300e1a2e0dbb14a8a,0x110101020001,[.raw 2 0x35ddffd 25 0x13c02053a0f3705360a340a33021d041a04190414060d1915]⟩,⟨2,0x187a7ac1866e5d9dbe763e,0x120101010001,[.raw 2 0x37dddfd 8 0x13c020136020904]⟩,⟨2,0x18dbd8c0c6397bc643c16c,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304013102]⟩,⟨2,0x104adc10028ba77f1ba8e0,0x110101000112,[.raw 2 0x35ddfd7 8 0x138020131020304]⟩,⟨2,0x2a0bed37c09538b377b90,0x1001010120001,[.raw 2 0x1f777fd 21 0x131021e3605352334052e012608210c1d020e3c11]⟩,⟨2,0x14f6a68610696171bfcd2,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020138020304]⟩,⟨2,0xc4fa42cd8225027b66dce,0x110101200110,[.raw 2 0x35ddfd7 36 0x1af3d04a63b058a38643609291a2707e82328206e1e6e1d2813140d09b0190131020304]⟩,⟨2,0xcf56723a7ac4327f3ab74,0x101101211000,[.raw 2 0x375dd7f 10 0x1300201380136013106]⟩,⟨2,0x1157ce69cae16ffd5daec,0x1001010121110,[.raw 2 0x1f77757 25 0x53a0f3705360a340a33021d041a04190414060d1915013c02]⟩,⟨2,0x163ace23a92c18cd8930de,0x1021010101110,[.raw 2 0x1f77757 8 0x136020904013c02]⟩,⟨2,0x192b841d2352849535675c,0x1001010121100,[.raw 2 0x1f7775f 21 0x53a0f370533021f02190218040d0f0f013c020104]⟩,⟨2,0xe25b18328d940ff064154,0x100110201100,[.raw 2 0x37d7f5f 19 0x13302053c05370a36041d0219021502120a0f]⟩,⟨2,0x1949b0911c910e5273a05c,0x1010010201110,[.raw 2 0x1df7f57 19 0x13602053b0533021d021c02190212020e0a0f]⟩,⟨2,0xafc2f730c56f021b5522,0x1020010101110,[.raw 2 0x1ff7757 8 0x13602013c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t906.length) := [(0x5d8b4538493ee149d30a4,3,38),(0x3637716aee00085b82087a,3,40),(0xdc027201dc30851f72548,3,42),(0x218420434f3c9e0a2e38c,6,16),(0x6eb69ef2b5589e5ac804ac,6,50),(0x2297c3c0601a44c5bbd5b0,13,25),(0x3ccde44f3b74aafb6498,13,29),(0x1d625f599ee4ff55f901e4,13,35),(0x5e86fa4283d906d032a4,13,39),(0x3033c6df38b2e9d2af170,14,19),(0x11339bd583fc0bab803314,14,22),(0x1879b17387e17379774c84,14,29),(0x77acff45c95559cce78e0,14,39),(0x6c691ebaf3ca9f6d6e6534,14,50),(0x4f8e911063c6a3083ec45c,14,51),(0x34e1b7b2bee52f6cba09e4,14,56),(0x23bdd370aba9e89952f5b0,15,51),(0x8c034a1f6e84170b96a2e,16,53),(0x1f20bb4a38e06bec849606,16,55),(0x3b8a47c54ee130366f6cce,16,61),(0x6bc92aa7d195e8eef9637a,17,51),(0x3f826dc6822940fcaa1c0,17,54),(0x17b8ff2e71f7cee8fc57a0,18,25),(0x1ff53d69bb365aa276ba60,18,51),(0x49b0300f8c27d85fe077a,18,54),(0xb477effd0be7aedec85a6,18,59),(0x5e0c7b0b805f67b451e90,19,25),(0x34d537f016a743ed5a8b08,19,55),(0xff0c561ca16745e84000,19,59),(0x26f18ca7a7a842500da5c,20,39),(0x3c5b111059d35402d616fe,20,59),(0x619bbb12d6f8977237dec2,22,54),(0x1af6f6511f990747138cd2,22,58),(0x294b7c5a48e8555906ef6,23,39),(0x3f25faa0df289f4015e7c,23,54),(0x1e0632d8424ca0de9411cc,23,59),(0x4e185c96b53a8a2731207c,23,60),(0x3160d953a65941588c65c4,24,35),(0x2434003c279b8f3cd3f7e8,24,61),(0x4d901f959ce8f9598c8bc,25,39),(0x197e96d78bc15a23ad38f8,25,47),(0x306032ff40fdc4bd9af1d6,25,49),(0xf27f37f36059f98ff75e,25,55),(0x1bfd6d92126f67aca1c2d8,26,51),(0x36a1d90c67dae04d7ad55e,27,54),(0x3cb6f4153ee38b6a8674e,28,54),(0x25239a8f88f90dc431b7e6,28,59),(0x21f59182601b048e0b8658,28,60),(0x5570b72098745009a189e,29,39),(0x145b717c438f1a106a6648,29,52),(0x11fd9c0663f281964b652,29,55),(0xa033334492b0bcb177febe,29,60),(0xfe83546d01d9746033132,30,59),(0x47795d9e415efded649180,31,35),(0x8f376943c8db95e7a7414,31,54),(0x8f1770d7a25554cb9bbe8,31,55),(0xadb09bb1dfa9e437bf454,32,51),(0x3258a99909a0471703de98,33,51),(0x2c33c734e62b8225a9a82a,33,54),(0x2af42c041923bc8e74e6c8,33,59),(0xab2f6e8b2a809deedc86f4,33,61),(0xe6b9581bfee23c3ff6da8,36,38),(0xe7e3a75fbdd9436e07ec,39,39),(0x303ed6a4fc099465a5502,39,47),(0x98cedb33743aaa8613b8b,39,49),(0x1fd40c49a6d08b6a9f063,39,55),(0x36d08d07f4cfab08f9ddf,39,59),(0xb8015f64bcbe3d87a5cae,39,60),(0x14f746dc7a5164952a71b,40,53),(0x15836cd3ec8c370364f6e,42,51),(0x5a1aecd313a3a34d4a66d1,45,51),(0x802a327c95c26246aa7a6c,50,55),(0x260e41604d770bc67887a2,52,61),(0x3680bf47a70fdfb7c8a021,57,59),(0xf90fc3ebd6c1d297a33c0,58,58),(0x5cc8666f1e7b19c972fd4,61,61)]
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
theorem conclusion : AffineWireTree.Solves t906 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N906

namespace W113Vega13.C00.N907
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t907
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t907.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x19fba,0x1000100111200,[.raw 2 0x1fdf57f 17 0x12c02053d0537021f021e021d040e0a0d]⟩,⟨2,50414,0x1000100110200,[.raw 2 0x1fdf5ff 27 0x12f02323d5a370f30022732233e1f141d0616140e100d46037317]⟩,⟨2,0x42879,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c02053d0537021f021e021d040d0a0d]⟩,⟨2,67950,0x110101200110,[.raw 2 0x35ddfd7 37 0x7d3c04d83b079d3802ac360196340d292a2709b02346203c1e781d3c130bf5190131020304]⟩,⟨2,59603,0x110101201110,[.raw 2 0x35ddf57 30 0x3739373837360a350a3404276e230a21041f0e1e161d1212019119013102]⟩,⟨2,42163,0x110101000112,[.raw 2 0x35ddfd7 8 0x138020131020304]⟩,⟨2,0x23760,0x101101210001,[.raw 2 0x375ddfd 30 0x783d0a3c0a3b14382d341e30042a1220121d04132c12040e01c319013602]⟩,⟨2,53174,0x1021010101110,[.raw 2 0x1f77757 31 0x7d3d4b3a01c83701fa367d340d270226321d0196163214500d05bc17013c02]⟩,⟨2,13447,0x1001010121100,[.raw 2 0x1f7775f 21 0x53a0f370533021f02190218040d0f0f013c020104]⟩,⟨2,0x2e28c,0x1020010101110,[.raw 2 0x1ff7757 27 0x13602193d01963c7d37192d032802273c1d1e1b0a170a0e01fa15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t907.length) := [(930,0,0),(968,0,1),(1353,0,2),(1464,0,3),(457,0,4),(2145,0,5),(2108,0,6),(1547,0,7),(1431,0,8),(1496,0,9),(1552,0,10),(676,0,11),(1241,0,12),(0x9371e,0,51),(866,1,1),(1459,1,2),(1408,1,3),(2057,1,4),(873,1,5),(856,1,6),(1311,1,7),(1413,1,8),(1346,1,9),(1278,1,10),(1946,1,11),(1609,1,12),(0xe384c,1,54),(674,2,2),(1378,2,3),(1655,2,4),(1239,2,5),(1281,2,6),(1384,2,7),(1346,2,8),(1386,2,9),(1341,2,10),(1515,2,11),(1419,2,12),(687,3,3),(1440,3,4),(1377,3,5),(1392,3,6),(1389,3,7),(1405,3,8),(1372,3,9),(1382,3,10),(1374,3,11),(1354,3,12),(0x12593b,3,13),(0x23a0f2,3,45),(0x6ff6b,3,47),(0xda803,3,59),(0x354266,3,61),(988,4,4),(661,4,5),(835,4,6),(1345,4,7),(1371,4,8),(1378,4,9),(1387,4,10),(2369,4,11),(1889,4,12),(1047,5,5),(2049,5,6),(1493,5,7),(1431,5,8),(1453,5,9),(1501,5,10),(591,5,11),(1030,5,12),(935,6,6),(1479,6,7),(1373,6,8),(1442,6,9),(1404,6,10),(574,6,11),(1077,6,12),(0x1ddc4c,6,35),(55422,6,39),(0x3d9ed3,6,50),(698,7,7),(1412,7,8),(1400,7,9),(1409,7,10),(1277,7,11),(1313,7,12),(693,8,8),(1436,8,9),(1371,8,10),(1329,8,11),(1402,8,12),(693,9,9),(1404,9,10),(1332,9,11),(1324,9,12),(672,10,10),(1242,10,11),(1339,10,12),(1122,11,11),(1747,11,12),(740,12,12),(0xe8458,12,18),(0x3781dc,12,35),(0x123320,12,52),(0x362e66,12,54),(0x792ac,13,57),(0x697e6,14,35),(0x1c799b,14,36),(12861,14,39),(0x395be,14,50),(58036,16,54),(23588,16,59),(0x91564,18,51),(0x5e013,18,52),(0x724f5,18,55),(41330,19,55),(0x266f7,20,59),(0x53889,21,51),(8052,24,57),(0x41b1c,25,60),(49945,29,31),(13439,29,39),(0x20bd0,29,53),(0x389a8,29,59),(0x67d84,29,60),(38687,31,39),(83262,31,50),(25207,31,51),(5142,31,56),(0x9c9af,31,60),(0x4928f,35,58),(0x200c2,36,45),(0x80b6d,36,51),(0x546092,36,52),(0x191413,36,54),(0x21ab95,36,55),(0x49ab06,36,60),(0x609eb1,36,61),(1555,39,39),(0x1cf48,39,52),(98893,39,54),(77674,39,58),(6630,39,59),(82878,39,60),(52871,39,61),(0x20dd31,44,54),(18145,44,59),(0x4dad9,45,51),(0xc5fd2,45,54),(669,45,56),(0x125168,45,57),(0x5cb34,47,51),(0x72f4e,47,54),(0x7ad6e,49,51),(0x1298d0,50,58),(0x309aa,51,51),(0x33046,51,56),(0x909dd,51,60),(78374,52,52),(0x58fa6,52,54),(0x90bb5,52,56),(0x52378,52,60),(0xd70d8,53,53),(0x22bf8,54,54),(0x689f0,54,56),(0x5a457,55,57),(95584,55,59),(27881,56,60),(0x152618,57,57),(0x8e67c,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x37654,![2,0,4,0,-2,-2,0,-2,0,0,0,1,0]),(223,![34,-26,-7,0,-37,35,31,5,1,3,4,-40,-16])]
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
theorem conclusion : AffineWireTree.Solves t907 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N907

namespace W113Vega13.C00.N909
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t909
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t909.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x395e4,0x100121100,[.raw 2 0x3fdf75f 22 0x1390202290128012701261421141a0a0e3c0d01af11]⟩,⟨2,33364,0x100111200,[.raw 2 0x3fdf57f 22 0x13902012a01290128012701261421141a460e01af11]⟩,⟨2,40309,0x110101021001,[.raw 2 0x35ddf7d 15 0x13502053c1e3b01270a1a0c0d1e0b]⟩,⟨2,67739,0x120101011001,[.raw 2 0x37ddd7d 27 0x13502053c143b053a053714360f310127081d0416060e040d2317]⟩,⟨2,15347,0x110101011002,[.raw 2 0x35ddd7f 10 0x13502013c0138013106]⟩,⟨2,74885,0x110101012001,[.raw 2 0x35dddfd 6 0x13502013c02]⟩,⟨2,85656,0x110101201110,[.raw 2 0x35ddf57 27 0x233d28391438053601275023021f141e101d061608125f17013102]⟩,⟨2,0x1dcc9,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304013102]⟩,⟨2,0x1b58a,0x1001210100110,[.raw 2 0x1f777d7 25 0x283c143b0532143101273c240a1d021b0218080e2815013502]⟩,⟨2,58477,0x1021010100110,[.raw 2 0x1f777d7 27 0x53c143b053a053714360f310127081d0416060e040d2317013502]⟩,⟨2,19868,0x101101210001,[.raw 2 0x375ddfd 19 0x53b0533021d021c02190212020e0a0f013602]⟩,⟨2,0x2108b,0x1010010201110,[.raw 2 0x1df7f57 19 0x13602053b0533021d021c02190212020e0a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t909.length) := [(741,0,0),(2329,0,1),(2308,0,2),(2887,0,3),(1475,0,4),(2812,0,5),(2846,0,6),(2895,0,7),(2856,0,8),(2870,0,9),(2928,0,10),(2926,0,11),(2836,0,12),(0x18b643,0,51),(1250,1,1),(2579,1,2),(2476,1,3),(2322,1,4),(2447,1,5),(2435,1,6),(2408,1,7),(2491,1,8),(2385,1,9),(2443,1,10),(2447,1,11),(2439,1,12),(1297,2,2),(2381,2,3),(2307,2,4),(2471,2,5),(2523,2,6),(2419,2,7),(2419,2,8),(2362,2,9),(2392,2,10),(2460,2,11),(2458,2,12),(986,3,3),(2820,3,4),(2497,3,5),(2652,3,6),(2310,3,7),(2191,3,8),(2063,3,9),(2025,3,10),(2327,3,11),(2395,3,12),(0x1ad680,3,47),(0x597f8d,3,54),(0x2dbef8,3,59),(680,4,4),(2864,4,5),(3039,4,6),(2888,4,7),(2886,4,8),(2815,4,9),(2909,4,10),(3003,4,11),(2871,4,12),(0x69227,4,51),(1075,5,5),(1989,5,6),(2285,5,7),(2326,5,8),(2514,5,9),(2438,5,10),(2176,5,11),(2234,5,12),(827,6,6),(2272,6,7),(2284,6,8),(2638,6,9),(2520,6,10),(2040,6,11),(2161,6,12),(0x1e3ee7,6,29),(0x31100,6,36),(1140,7,7),(2297,7,8),(2317,7,9),(2299,7,10),(2259,7,11),(2283,7,12),(1113,8,8),(2268,8,9),(2178,8,10),(2218,8,11),(2304,8,12),(1043,9,9),(2070,9,10),(2382,9,11),(2396,9,12),(1023,10,10),(2290,10,11),(2346,10,12),(1061,11,11),(2232,11,12),(1141,12,12),(63364,12,39),(0x37f88,13,29),(0x4f59d,13,35),(0x221e0e,13,36),(8534,13,39),(62705,13,53),(0x19340b,13,60),(69454,14,29),(0x1a7f99,14,35),(0x1aeeac,14,36),(0x551b5,14,50),(25799,14,56),(30756,15,51),(0x1e5c3,16,53),(0x5c50d,17,51),(0x26fc7,17,61),(15019,19,51),(51609,19,61),(4140,20,39),(46699,20,61),(8769,21,51),(0x1d222,23,51),(3451,24,39),(0x4f876,24,51),(25644,25,40),(0x8aa51,25,47),(0x415d3,25,49),(97860,25,53),(83737,25,59),(0x24150,26,51),(0x3b25c,27,61),(0x404f8,28,51),(0x221f2,29,52),(0x3f564,29,54),(0x21d0e,29,55),(0x43d02,31,54),(21281,32,61),(0x63e52,33,51),(0x8787a,33,61),(0x9f275,35,55),(0x6793c,35,58),(0x1d3c6c,35,59),(86757,36,39),(0x128b10,36,55),(0x43ca30,36,59),(2166,39,39),(1604,39,40),(10946,39,45),(34176,39,49),(41591,39,58),(85407,39,60),(0x1967e,40,53),(0x2d0ed,44,51),(0x2e8a1,45,54),(0xd19b0,47,60),(0x77715,47,61),(0x2478c,50,51),(0x12a0bc,50,55),(0x520dd,50,58),(0x5e1fd,50,59),(0xf8b7c,53,53),(0x61e1e,54,54),(0x37240,54,58),(0x33060,55,56),(0xfe053,56,58),(0x1a18e,56,61),(0x6a352,57,59),(0xf3cc1,58,59),(35323,59,60),(0xa4f80,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(6430,![4,-3,3,-1,-4,0,1,-2,1,1,1,-2,-1]),(1168,![4,-3,-7,-27,-5,22,40,2,-4,-25,-22,12,10])]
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
theorem conclusion : AffineWireTree.Solves t909 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N909

namespace W113Vega13.C00.N910
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t910
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t910.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3d559,0x1000100111200,[.raw 2 0x1fdf57f 17 0x12c02053d053c0220021f021d040e0a0d]⟩,⟨2,0x32633,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c02053d0537021f021e021d040d0a0d]⟩,⟨2,0x2621b,0x110101201110,[.raw 2 0x35ddf57 30 0x3739373837360a350a3404276e230a21041f0e1e161d1212019119013102]⟩,⟨2,0x24509,0x101101210001,[.raw 2 0x375ddfd 29 0x1e3d053b05380a3405330530012a0620081d02190e12020e3719013602]⟩,⟨2,32640,0x1001010120110,[.raw 2 0x1f777d7 15 0x53c1e3b01270a1a0c0d1e0b013502]⟩,⟨2,147,0x1001210100110,[.raw 2 0x1f777d7 25 0x283c143b0532143101273c240a1d021b0218080e2815013502]⟩,⟨2,6923,0x121101010001,[.raw 2 0x375ddfd 26 0x193d4b3b32374b35192d032802273c1d0a17280e01af15013602]⟩,⟨2,0x30471,0x1020010101110,[.raw 2 0x1ff7757 26 0x13602193d4b3b32374b35192d032802273c1d0a17280e01af15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t910.length) := [(1756,0,0),(3794,0,1),(3034,0,2),(2540,0,3),(4001,0,4),(2099,0,5),(3276,0,6),(1211,0,7),(3161,0,8),(3454,0,9),(4071,0,10),(923,0,11),(1895,0,12),(1169,1,1),(3512,1,2),(3210,1,3),(2317,1,4),(3031,1,5),(2196,1,6),(4073,1,7),(2731,1,8),(2394,1,9),(2355,1,10),(4165,1,11),(3027,1,12),(2426,2,2),(3013,2,3),(2059,2,4),(1827,2,5),(2482,2,6),(2299,2,7),(3138,2,8),(2987,2,9),(3513,2,10),(3515,2,11),(2961,2,12),(1743,3,3),(2979,3,4),(3026,3,5),(2854,3,6),(2900,3,7),(3165,3,8),(3225,3,9),(3012,3,10),(0x48ca7a,3,11),(3262,3,12),(0xbe80d,3,14),(0x5a00f,3,15),(0x50d8a,3,54),(2754,4,4),(2839,4,5),(2265,4,6),(2756,4,7),(2271,4,8),(2419,4,9),(1770,4,10),(3244,4,11),(3864,4,12),(1982,5,5),(3975,5,6),(3172,5,7),(3283,5,8),(3438,5,9),(3228,5,10),(2256,5,11),(2889,5,12),(1622,6,6),(4261,6,7),(2761,6,8),(2634,6,9),(2401,6,10),(3711,6,11),(3071,6,12),(0x4e3513,6,50),(0x1fb761,6,51),(1083,7,7),(3746,7,8),(4009,7,9),(4270,7,10),(1598,7,11),(2448,7,12),(0x243820,7,53),(0x113ef2,7,59),(1494,8,8),(2830,8,9),(2770,8,10),(3384,8,11),(2881,8,12),(1317,9,9),(2481,9,10),(3585,9,11),(2977,9,12),(1316,10,10),(3654,10,11),(2444,10,12),(1726,11,11),(4022,11,12),(2353,12,12),(0x8663d3,12,35),(0x1e77e9,13,36),(1116,13,39),(0x626b4,13,53),(0x1689c4,13,60),(59038,14,18),(0x4462f,14,35),(0x166666,14,36),(38153,14,39),(0x40acf,14,60),(0x41eb7,16,53),(0x1b1c3,16,54),(51727,16,57),(0x796f1,16,59),(30173,17,53),(2335,18,47),(0x40d38,18,52),(97368,18,55),(73246,19,53),(44266,20,51),(81,21,39),(0x3265f,23,53),(0x2a4db,23,59),(6055,24,53),(59944,24,59),(1154,25,39),(0x4b45c,25,59),(47704,29,36),(2328,29,39),(0x1e12b,29,51),(0x86b75,29,53),(0x2c3a9,29,54),(34552,30,59),(0xc239e,31,35),(45643,31,39),(15177,35,39),(0x125aa3,36,45),(0x291e61,36,52),(0x55256,36,54),(0x434db,36,55),(0x1f565f,36,61),(44113,38,53),(4272,39,39),(0x1b134,39,52),(0x21767,39,54),(29923,39,59),(0x1c50a,39,61),(0x267851,44,54),(0x1c5bf,45,54),(0x961e4,45,60),(0x9de97,47,57),(0xa231a,47,60),(0x1fe050,49,60),(0x1cc7fe,50,51),(0x4da46,50,52),(0xfe4ef,50,55),(0x147e39,50,58),(0x4361a,51,55),(0x7f7ed,51,56),(0xecd2f,51,57),(0x9a7c0,51,58),(86061,52,54),(0x97e7f,52,56),(0x28654,52,57),(0x9b400,52,59),(0x48b82,54,54),(0x867cb,54,57),(0x34505,55,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(34475,![2,0,4,0,-2,-1,0,-2,0,0,0,0,0]),(809,![23,1,40,0,-22,-13,-2,-25,-2,-3,2,3,2]),(65,![29,-29,-13,-4,-33,40,31,6,-3,0,5,-36,-13]),(704,![3,7,40,0,2,-30,-16,-23,-4,-6,0,23,20]),(1320,![21,7,22,-4,-33,-11,-8,6,6,1,20,-17,-40]),(981,![40,-31,2,3,-8,11,-23,38,-15,-23,-29,29,1]),(1683,![12,0,-1,40,20,-3,-32,-5,3,7,-7,-35,4])]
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
theorem conclusion : AffineWireTree.Solves t910 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N910

namespace W113Vega13.C00.N912
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t912
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t912.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x6f96f8074a21c90af312,0x20110101100,[.raw 2 0x3fd775f 19 0x13a02053c053705360535041d0219040e0a0f]⟩,⟨2,0x7098b2dd9765a5284ace,0x1001010111200,[.raw 2 0x1f7757f 19 0x53a0f370533021f02190218040d0f0f013802]⟩,⟨2,0x3517bd2e5eb4b5f9c94a,0x110101001112,[.raw 2 0x35ddf57 10 0x13b0139013806013102]⟩,⟨2,0x3c1a6589276fc7b9d07c,0x110101201110,[.raw 2 0x35ddf57 33 0xa3c4b39413837360a3506270196231621081f0e1e1a1d0419121201b91b013102]⟩,⟨2,0x12221ea6c78d800764570,0x200111100,[.raw 2 0x3fff55f 23 0x13902143b0532143101273c240a1d021b0218080e2813]⟩,⟨2,0x34bbc094640e979912a0,0x1001010110002,[.raw 2 0x1f775ff 10 0x13102013b0139013806]⟩,⟨2,0x33d59ebacda9bf60f2ae,0x110101000112,[.raw 2 0x35ddfd7 10 0x13802013b0139013106]⟩,⟨2,0x4912bc3ae03d7fa42c8,0x1001010120001,[.raw 2 0x1f777fd 23 0x131020536053523341e2e01270821021d020e0a0d3c13]⟩,⟨2,0x4898ad45a78c6a5a4a02,0x1100100211000,[.raw 2 0x17dfd7f 21 0x13c02053a05370a23021f021d021b021902150a11]⟩,⟨2,0x3045719e290ab8c39ada,0x110101000211,[.raw 2 0x35ddff5 19 0x13802053a0f370533021f02190218040d0f0f]⟩,⟨2,0x536b780b49b35d2dcfb6,0x101101210001,[.raw 2 0x375ddfd 10 0x1380131013006013602]⟩,⟨2,0x497d8b3311345ec95896,0x1121001010011,[.raw 2 0x177ddf5 19 0x53c053705360535041d0219040e0a0f013a02]⟩,⟨2,0x47a314079ba24c125b5c,0x1010010201110,[.raw 2 0x1df7f57 10 0x1360201380131013006]⟩,⟨2,0x2d6f739c8e2a21fbbf9a,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1380136013106013002]⟩,⟨2,0x4310532ef44cf5ab1dd0,0x1100100121000,[.raw 2 0x17df77f 21 0x13c02053a05390537021f021d0219020e020d0511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t912.length) := [(0x48b4938c3389b4dfac26,3,38),(0x6337312f3dae42a0f9c8,6,39),(0x3c2b75b06338dc7b1a,6,42),(0x551fa0bfa990d67130dc,13,29),(0x7b62eb54f30cd4b51e2,13,39),(0x21efbb2fe27458bda1b30,13,59),(0x13c92cb27f73279444b0,14,31),(0x56684185dced265b8f8,14,39),(0x4624ef61fdcc03aa2ce,14,42),(0x1946d6ad6a7ea3e23ca02,14,50),(0x3620259eee04762cf924,14,60),(0x10b08c157ec072e5ad954,15,59),(0x323ff177afb296103384,16,55),(0x185ac460ae4b8c00a73a,16,57),(0x2f8b7af2a1e82d9d6068,18,23),(0xf7854c81936cf90c29c6,18,53),(0x53d2c0f26c0cd61e005e,19,55),(0xbd8c12b343144619898c,20,53),(0x11c36651c2dca1f84805a,20,54),(0x16e834bad8592b84edd80,20,55),(0x1eadf478d66aaa37c1c8,20,58),(0x3b2a0ed49db35aeabee4,21,25),(0x4975fb549ab4b18a32d8,21,29),(0x6f3c759f3e050c61f8cc,21,36),(0x4a632279fcef8da89a26,21,58),(0x5e1d82af1edb968a9ccc,22,31),(0x777eacb43d978faf0bca,22,57),(0x517795e5da8c2359898,23,28),(0x1d4b5f5cc5a1add36240,23,29),(0x2d066f00077d1cba0c8c,23,53),(0xf36bc39df6213c92c7e,23,55),(0x243d9231681818d3fd5d4,24,35),(0x81f33adde0edbd64ec30,24,55),(0x14da3e0f7e99648a4748,25,25),(0x1c51c9ba3e4be040a1bc,25,28),(0x45ba2cc0736d6e5e48f4,25,29),(0x7fa83b0703e8313a9f80,25,35),(0xdf78aeb0cc96236d710,25,39),(0x10b1432ab220ee037756,25,40),(0x33e67ea4d682c4c9380,25,42),(0xd1532356910b71bdf130,25,49),(0xc1d35b546aaf694c564e,26,59),(0x20be9f7d8b65411575e2,27,39),(0x521507ecbd54db1173b4,29,33),(0x1969c16ef14463886a96,29,38),(0x3c2240b526f748e03fa2,29,44),(0x9ec2edf2e196d6aa9bdc,29,53),(0x14fc0c0b2da14297a186c,29,54),(0x1a68fb67c077b85feda4,31,32),(0x1eb257d54abe5edccde78,31,35),(0x9b43de9a817ea90ae7e,31,39),(0xb6754bdd7c19efb305d0,31,53),(0x310be449553d44859fea4,31,56),(0x58e796db402b84aa986a,32,51),(0x5de15ff47b1ab33c3d36,32,60),(0x1d967a31ebdda1f2dad0,33,59),(0x42c24fb10acff54bd4a,38,50),(0xb8fd128b8cd4284b30b,38,59),(0xfa6400ba7aacc72cd04,38,60),(0x2037b328e39d086dd0b4,39,47),(0x75578f64ca2d2df0871,39,52),(0x17adea0a284257e5feea,39,57),(0x197dc28121f955f6adab,39,58),(0x1f8e6846fa6a26017b7d,40,51),(0x8c6f46e6c641fe8102b,40,53),(0x277423431e55cbe86296,40,57),(0x16c0744f82f4f0960197,40,58),(0xb7cde3edb936398469,41,55),(0x1f8f92bbf72286001b42,41,57),(0x8c75e1f55334fa58b4f,42,57),(0xf08a37a763df7db551d3,47,56),(0x18b5c619aa2bbf081e4b,48,51),(0x197599554fd7b84cd3686,51,51),(0x14ebb01f0f306f9b95c8,52,59),(0x2cce908945986dce59ef5,52,60),(0x3ddb78384029c9de1dc23,54,54),(0x12db8d44b4b7304bc9be2,58,58)]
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
theorem conclusion : AffineWireTree.Solves t912 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N912

namespace W113Vega13.C00.N913
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t913
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t913.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0xc1274df,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c02323c0a3b1933192b1423021e0a1d021c021a120e060d5017]⟩,⟨2,0xfe839f5,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c02143c0f3b0a3a2339193305301e23021f0e1d021a02191e0d3c19]⟩,⟨2,0x9d5a8bd,0x110101201110,[.raw 2 0x35ddf57 30 0x3739373837360a350a3404276e230a21041f0e1e161d1212019119013102]⟩,⟨2,0x80e2bcd,0x101101210001,[.raw 2 0x375ddfd 10 0x1380131013006013602]⟩,⟨2,0xdbc46a2,0x1010010201110,[.raw 2 0x1df7f57 10 0x1360201380131013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t913.length) := [(0x26c51,0,0),(0x4d883,0,1),(0x4d78e,0,2),(0x4daa0,0,3),(0x4d96d,0,4),(0x4da3a,0,5),(0x4da37,0,6),(0x4d9ea,0,7),(0x4da7f,0,8),(0x4d9ee,0,9),(0x4db01,0,10),(0x4d918,0,11),(0x4d847,0,12),(0x26db7,1,1),(0x4dcb5,1,2),(0x4d6fd,1,3),(0x4d93a,1,4),(0x4d915,1,5),(0x4d91e,1,6),(0x4d919,1,7),(0x4d906,1,8),(0x4d865,1,9),(0x4d746,1,10),(0x4daa7,1,11),(0x4db94,1,12),(0x26e8a,2,2),(0x4d58c,2,3),(0x4d975,2,4),(0x4d98e,2,5),(0x4d949,2,6),(0x4d950,2,7),(0x4d8a9,2,8),(0x4d7b2,2,9),(0x4d6e5,2,10),(0x4da82,2,11),(0x4dce3,2,12),(0x26e07,3,3),(0x4d997,3,4),(0x4da03,3,5),(0x4d9fd,3,6),(0x4da9e,3,7),(0x4da6e,3,8),(0x4db68,3,9),(0x4db71,3,10),(0x4d934,3,11),(0x4d6d3,3,12),(0x44bdd1fd,3,45),(0x26cb3,4,4),(0x4d958,4,5),(0x4d9a2,4,6),(0x4d94d,4,7),(0x4da0d,4,8),(0x4d98d,4,9),(0x4d9c0,4,10),(0x4d9df,4,11),(0x4d918,4,12),(0x26cb4,5,5),(0x4d9ab,5,6),(0x4d93a,5,7),(0x4d975,5,8),(0x4d9aa,5,9),(0x4d9c5,5,10),(0x4d94a,5,11),(0x4d92d,5,12),(0x26cda,6,6),(0x4d983,6,7),(0x4d920,6,8),(0x4d9a7,6,9),(0x4d99a,6,10),(0x4d911,6,11),(0x4d966,6,12),(0xed0abc6a,6,50),(0x26cb1,7,7),(0x4d9ad,7,8),(0x4d9e0,7,9),(0x4da81,7,10),(0x4d94a,7,11),(0x4d8c1,7,12),(0x15d6bc24,7,57),(0x26c8b,8,8),(0x4d9df,8,9),(0x4da08,8,10),(0x4d8ed,8,11),(0x4d95e,8,12),(0x26d2a,9,9),(0x4db3d,9,10),(0x4d8c4,9,11),(0x4d80b,9,12),(0x26ccb,10,10),(0x4d9c9,10,11),(0x4d77a,10,12),(0x26c85,11,11),(0x4da61,11,12),(0x26dc3,12,12),(0xba68b146,12,35),(0x605603ee,12,51),(0xa93ab7b8,13,36),(0x273b1be,13,39),(0x15644d36,13,57),(0x3afe1011,13,59),(0x15107b,14,35),(0x1b1c4c,14,39),(0x2ac77ad9,14,50),(0x7b9d2a9,14,56),(0x2f0f03ab,16,57),(0x98e8a2d,18,52),(0x29934b57,18,53),(0xaeedb6a,18,55),(0x74cba4,18,60),(0x9e44d69,20,54),(0x6f58653,20,57),(0xc60e8,23,53),(0x452a344,24,54),(0x23e05062,24,57),(0x4405c18,25,53),(0x18d12bc,29,31),(0x1ff2d5f6,29,36),(0x2291392,29,51),(0x121de5e6,29,53),(0x129614b9,29,54),(0x33f27de5,29,57),(0x3c01262,29,58),(0x38de674e,29,59),(0xe1f4dab,31,53),(0xb2168e4,31,56),(0x5e33c73a,35,36),(0x3298dc2,35,39),(0x28da2042,35,45),(0x360a95a7,35,47),(0x5592bff6,35,52),(0x273c941,35,60),(0xf34e344,36,48),(0x3df411fc,36,51),(0xd280d34,36,55),(0x15e31365,36,57),(0x5a1f6af1,36,60),(0x5311025,39,51),(0x4acd842,39,52),(0x166ba69,39,53),(0x31e178e,39,54),(0x2dbe284,39,56),(0x4c657df,39,60),(0x12ede6a,41,57),(0x460fabbf,44,51),(0x10c0c0b7,45,51),(0xea06faf,45,54),(0x18446897,45,57),(0x11cf4dc33,47,57),(0x9b59772f,47,59),(0x54e5ca2b,49,57),(0x2e32bb03,49,59),(0x601a9dbf,50,51),(0x511eb24,50,53),(0x2e2e7471,50,55),(0x10417f24,50,58),(0x197415c8,50,60),(0x7ae12ec6,51,53),(0x5b872398,51,54),(0x346daa29,51,56),(0x4258b710,51,59),(0x42222dcf,51,60),(0x54893514,52,53),(0x141b118b,52,54),(0x48e10ba,52,56),(0x192ac7f5,53,59),(0x238f3a9a,53,60),(0x6fa89095,54,59),(0x92f4d24c,55,59),(0x4ad4b272,57,58),(0x61c6fe73,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xb98f6,![19,-1,40,-1,-16,-16,3,-21,-3,-2,-11,13,5]),(0x4f4ec3,![8,-24,-13,-11,-6,9,8,13,13,18,-40,26,-11]),(0x1f0457,![40,-5,-9,12,25,-6,-22,6,-27,5,-15,-14,10]),(0x75b0d,![21,-24,11,-7,-19,17,40,-14,-3,-1,-15,-5,-3]),(0xc848f,![3,19,32,10,-26,-19,5,-13,2,-9,40,-13,-34]),(0x97ddd88,![1,-3,-4,3,0,1,0,1,1,2,2,-1,-3]),(0x2d87d,![12,-25,-40,30,3,5,3,10,7,18,21,-8,-27])]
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
theorem conclusion : AffineWireTree.Solves t913 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N913

namespace W113Vega13.C00.N914
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t914
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t914.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xd69f2ac89f29efbe88,0x210110101100,[.raw 2 0x3dd775f 8 0x133020a04013a02]⟩,⟨2,0x33cc04c0104e47b210,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013802]⟩,⟨2,0x47c5d207fd98c7f740,0x1001010111200,[.raw 2 0x1f7757f 8 0x137020704013802]⟩,⟨2,0xd3fdf08cbda513cdbc,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13a020133020a04]⟩,⟨2,0x11e50e819f35c4f2b64,0x100111200,[.raw 2 0x3fdf57f 22 0x13902012a01290128012701261421141a460e01af11]⟩,⟨2,0x6b5b8ddd41e669d1d8,0x101101211000,[.raw 2 0x375dd7f 10 0x1300201380136013106]⟩,⟨2,0xaf8b5b41a27fc25908,0x101101210001,[.raw 2 0x375ddfd 10 0x1380131013006013602]⟩,⟨2,0x1855d8c06dc11c395b0,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304013102]⟩,⟨2,0x111bdbb790e591eb4e8,0x100211100,[.raw 2 0x3fdfd5f 28 0x1390201963a032a0b2906280527039023321f0a1e3c161e0e03a915]⟩,⟨2,0x2e37e39b3286060408,0x110101000112,[.raw 2 0x35ddfd7 8 0x138020131020304]⟩,⟨2,0x1100685768d3b93b954,0x1010010201110,[.raw 2 0x1df7f57 10 0x1360201380131013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t914.length) := [(0x17e1344de33810a8984,3,55),(0x7b4309679fb872b34d0,6,29),(0x1aaa43c3463adb5ec4,6,42),(0x94ea06c57a3e3814a0,13,22),(0x123fef57830fba4f2e,13,39),(0x170932255fac28fd678,13,53),(0x4fad6565b89047d9e10,13,54),(0x1ac06c56f7143aff648,14,29),(0x5f85ab2848b351b7a6,14,39),(0x532d9a36426e18fc598,14,50),(0x230b9b2d6c2092beecc,14,51),(0x3bbbac3c0e92d7f750,14,56),(0x9902f1d919d674194,16,39),(0x539bc161f336ac98d8,16,45),(0xa0fd9f7fb5c144c778,16,54),(0x47664ed40e46a20e96c,16,57),(0x7149bb383c0876eb28,16,58),(0x5b2f990f5f462f3aa4,17,57),(0x10f8d3fb61bf11fd074,18,51),(0x153c7b7e123e4e07c62,18,53),(0x8d17e16773daacab4,19,39),(0xff11bab4041ee71e98,19,57),(0x25e3fd3a8315d4633a,20,39),(0x2483ec4cac223f8a8e2,20,53),(0x22e6017a1fc20ecc6cc,20,54),(0x406a089cd77533eab94,20,57),(0x6eaf54294600f78988,21,29),(0x3898bcdd2c10eb7ed4,21,51),(0x1432eb2bf4790695264,22,45),(0x23ea6e84ec66694073c,22,55),(0x31e403ccc2dc0d62c68,23,35),(0x202fbfb545f2d7a3ce,23,39),(0x1fba1ff0dd02f694ab4,23,53),(0x1235e3d25e2e6818220,24,35),(0x3006b206b44bb7e0e60,24,53),(0x20e057ccd3358cffd38,25,35),(0x2f46abb0c27f5d0a9e,25,39),(0x3cb98e0f8240b1bd8,25,40),(0x5811f71ed6c623e69fc,25,49),(0xf73a4034c97b14c120,25,51),(0x10f68c12ac3b52fabe,26,39),(0x9a40596ee88cc95f14,26,45),(0x186079d1f865782a61c,26,53),(0x104ba6f1313fc0b7dc,29,38),(0xeff198b8dc5c32ae8,29,40),(0x2b0eb0d7cb4c973ae64,29,53),(0x417c827a4a8c55b82a4,29,54),(0x381a38a7e0c716d0890,31,35),(0x236da94626d1f8f580,31,39),(0x1aeee23d02baa7f8c4,31,42),(0x47f029af26c68ecebd0,31,45),(0x274a632fc1f6e488274,31,47),(0x154b9f91e6856acc23c,31,55),(0x347b02aacf428b0aac4,31,56),(0x383673eb651b9b0816c,32,51),(0x153cad86ba9eb128a74,32,57),(0xf2ef5cc997de5a196c,33,57),(0x2d0a7817480a34480d8,35,51),(0x23c2ed54a2e83a89a38,36,47),(0x3fe79832ae64a193ed,39,44),(0x3b7553b6f97e92bf9d,39,47),(0x3057d718b11e327d3b,39,52),(0x23c74dd7acb16083b2,39,58),(0x7010cfbfc78f501452,40,51),(0x8cfa55b031b251aea2,40,53),(0xe584be599b78de58a,42,57),(0x70fd9777cb6e4ce55c,44,58),(0x971a8a492d331c31540,45,54),(0x9a1f7254238eba89a48,45,58),(0x6202751a302272f8cba,47,50),(0x6d4f460cd8ea4f5ee58,47,58),(0x148286c71c5ad13f511,50,53),(0x2c7d0b06391b82ed0ee,50,55),(0x25d58f098259087d95c,50,58),(0x2268a153805d55121c6,51,51),(0x88a33829ea9669c48c4,52,53),(0x4e520ef496db10f7a,52,54),(0x78ae2e9b748486486d2,54,54),(0xc6e47ee3f83cb7e010,54,58),(0x402ad56936c8cadf890,56,58),(0xaa5a104fcb1efbf2e6e,58,58)]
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
theorem conclusion : AffineWireTree.Solves t914 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N914

namespace W113Vega13.C00.N918
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t918
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t918.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,87726,0x1001010102110,[.raw 2 0x1f777d7 6 0x13a02013502]⟩,⟨2,27906,0x120101011001,[.raw 2 0x37ddd7d 8 0x13502013b020904]⟩,⟨2,50609,0x110101012001,[.raw 2 0x35dddfd 6 0x13502013a02]⟩,⟨2,24975,0x110101201110,[.raw 2 0x35ddf57 10 0x1380136013006013102]⟩,⟨2,66975,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013802]⟩,⟨2,0x21c06,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304013102]⟩,⟨2,0x1e379,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013902]⟩,⟨2,0x2bb4e,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013902]⟩,⟨2,0x225f5,0x1020010100110,[.raw 2 0x1ff77d7 8 0x13b020135020904]⟩,⟨2,0x22f39,0x1010010201110,[.raw 2 0x1df7f57 10 0x1360201380131013006]⟩,⟨2,16823,0x101101211000,[.raw 2 0x375dd7f 10 0x1300201380136013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t918.length) := [(7801,0,0),(14982,0,1),(15682,0,2),(15542,0,3),(15016,0,4),(15886,0,5),(15901,0,6),(15692,0,7),(15193,0,8),(15475,0,9),(15444,0,10),(15370,0,11),(15650,0,12),(7754,1,1),(15402,1,2),(15926,1,3),(15776,1,4),(15326,1,5),(15371,1,6),(15728,1,7),(15087,1,8),(15677,1,9),(15094,1,10),(16404,1,11),(15932,1,12),(7847,2,2),(15688,2,3),(15395,2,4),(15535,2,5),(15657,2,6),(15564,2,7),(15068,2,8),(15363,2,9),(15632,2,10),(15602,2,11),(15593,2,12),(7814,3,3),(15543,3,4),(15171,3,5),(15189,3,6),(15408,3,7),(15394,3,8),(15297,3,9),(16032,3,10),(15430,3,11),(15505,3,12),(0x181cde,3,47),(0xa11ab,3,52),(7811,4,4),(15271,4,5),(14987,4,6),(15557,4,7),(15797,4,8),(15545,4,9),(15530,4,10),(15622,4,11),(15605,4,12),(7894,5,5),(15865,5,6),(15365,5,7),(15792,5,8),(15499,5,9),(15542,5,10),(15010,5,11),(15180,5,12),(7996,6,6),(15387,6,7),(15788,6,8),(15448,6,9),(15847,6,10),(14815,6,11),(15183,6,12),(0x736d4,6,36),(53218,6,50),(0x336f39,6,51),(0x2c4d13,6,53),(0x1fa9df,6,57),(7695,7,7),(15570,7,8),(15419,7,9),(15780,7,10),(15228,7,11),(15371,7,12),(7918,8,8),(15888,8,9),(14529,8,10),(16085,8,11),(15532,8,12),(7809,9,9),(15453,9,10),(15331,9,11),(15351,9,12),(7627,10,10),(16262,10,11),(15988,10,12),(7506,11,11),(15234,11,12),(7705,12,12),(4472,14,35),(0x8135e,14,36),(0x31ba8,14,51),(91604,14,53),(0x2b098,14,56),(0x6f7e5,14,57),(0xe8e6a,14,58),(21992,20,39),(0x3c421,23,51),(3030,24,39),(81726,24,50),(0x1b5c9,24,53),(22533,25,39),(0x637e4,25,47),(0x4ac3b,25,49),(1380,26,39),(2376,27,39),(0x47cf4,27,53),(0x443bb,29,31),(0x1a1a5,29,36),(934,29,39),(0x5c4af,29,45),(0x1dc65,29,47),(0x2fbb3,29,58),(0xa37d2,29,60),(188,30,39),(29851,31,47),(3298,31,52),(26739,31,53),(0x54223,31,59),(17479,33,39),(0x4fdd3,35,45),(0x1783be,35,60),(6386,36,38),(0x156b1c,36,52),(0xfd084,36,55),(0x35e24f,36,60),(10188,38,50),(53563,39,46),(32975,39,47),(50691,39,51),(22006,39,52),(2458,39,58),(935,40,51),(0x133506,45,51),(0x297808,45,53),(0xe26a2,45,54),(0x11fcff,45,56),(0x29d59b,45,58),(0x4e318,47,50),(0x112a7a,47,51),(50673,47,53),(0x23524b,47,56),(0x109b6e,49,51),(24927,50,55),(0x163af5,50,60),(0x7aef4,51,51),(0xe359a,51,55),(0x2f830,52,52),(0xc6ca9,52,57),(0xc67ea,52,58),(0xad6f6,53,60),(0x14b98b,54,60),(0xadea9,55,58),(0x30629,57,57),(0xb5ed6,57,59),(0x4bf05,57,60),(0x134eba,58,59),(74010,59,59),(0x95bc5,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(412,![26,-30,6,-16,-28,31,40,0,2,0,-3,-26,-12]),(752,![6,30,8,-13,-10,-9,-18,-12,29,-8,38,-40,-18]),(141,![14,1,20,17,-10,-8,2,4,-40,-17,28,-1,11])]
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
theorem conclusion : AffineWireTree.Solves t918 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N918

namespace W113Vega13.C00.N919
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t919
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t919.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x6d6e526396579589861c,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013902]⟩,⟨2,0x11c8541427f093248e758,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013902]⟩,⟨2,0x76f6d13fc71aec325af8,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013802]⟩,⟨2,0x8adb96b855575ba9b164,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f02013c0207020306]⟩,⟨2,0xa023cc7f441f97d7ad60,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304013102]⟩,⟨2,0x220737de98e57d58fc88,0x210101011001,[.raw 2 0x3dddd7d 18 0x13502013c013b013901370134013301310e]⟩,⟨2,0x3090846bf4e6ffb6c498,0x1001010120110,[.raw 2 0x1f777d7 27 0xa3b053a053705340531052b021d021b02190218020d0f17013502]⟩,⟨2,0x208fc16e44473f3edf0,0x1001210100110,[.raw 2 0x1f777d7 25 0xf3c053b0f3a05330a2f0a24021b02190418020d1415013502]⟩,⟨2,0xa53c08923738e388f804,0x1001010210001,[.raw 2 0x1f77dfd 25 0x131020f3c053805370a360534052c0a230220061e02121915]⟩,⟨2,0x11b8ae779ccc5bca364,0x1001010211001,[.raw 2 0x1f77d7d 29 0x131020304233c1e3b193805340533052f142b01270a230c200a193c17]⟩,⟨2,0x3dc4c436379e5978dda0,0x1001010201110,[.raw 2 0x1f77f57 29 0x13a02143c0f3b19382d350f331e310f2f01291e230c20041c06194619]⟩,⟨2,0x3fb6a3da45f8d5c8e884,0x110100201100,[.raw 2 0x35dff5f 30 0x13c013b0137013501330a012a01290128012701261421141a461901af11]⟩,⟨2,0x71dec7d080d251b1b77c,0x110101000112,[.raw 2 0x35ddfd7 8 0x138020131020304]⟩,⟨2,0x65056821191fc313cfc8,0x1010010101120,[.raw 2 0x1df775f 10 0x13602013c0134013106]⟩,⟨2,0x7dfcb0b25e3eacc4e3d0,0x210100101100,[.raw 2 0x3ddf75f 18 0x13c013b0137013501330a01390134013106]⟩,⟨2,0x783f13b52c070e6448,0x1001010111200,[.raw 2 0x1f7757f 8 0x137020704013802]⟩,⟨2,0xb5913d73cf0b3536620,0x110101000211,[.raw 2 0x35ddff5 8 0x138020137020704]⟩,⟨2,0x281afc6075a7b3056fc,0x20100111100,[.raw 2 0x3fdf55f 6 0x12e02013902]⟩,⟨2,0x1d45159345b778f4d6cc,0x1001010120001,[.raw 2 0x1f777fd 23 0x131020536053523341e2e01270821021d020e0a0d3c13]⟩,⟨2,0x1d9764749a043e657d80,0x110101200110,[.raw 2 0x35ddfd7 29 0x233c1e3b193805340533052f142b01270a230c200a193c170131020304]⟩,⟨2,0xa71a2761e3dae111b670,0x110101210001,[.raw 2 0x35dddfd 29 0x143c0f3b19382d350f331e310f2f01291e230c20041c06194619013a02]⟩,⟨2,0x2eb7764d7c15de057e44,0x1211011000011,[.raw 2 0x1d75ff5 6 0x13902012b02]⟩,⟨2,0x4b55737fe84916042cbc,0x1010010100210,[.raw 2 0x1df77f7 16 0x13b02013c013701340131012d02060c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t919.length) := [(0x4e204db487149365f848,7,39),(0x66175ff1dbf687527000,13,18),(0x81207b8e83a85e118d80,13,55),(0x2ec9c26835d0a4635e37c,13,57),(0xdf004b1d228f6d4bb3a8,14,14),(0x33a697d29b1025a09f00,14,16),(0x1e4c794349817bdea798,14,18),(0xc08900b5ef82bef7644,15,51),(0xc1abff30b9383515e9a0,16,31),(0xd5ce960b130279bad338,16,45),(0x242f4ab04b8ecf37419e0,16,52),(0x3884801b749aef8b57430,16,55),(0x14ab9205dc3848abaf9a0,17,47),(0xd25d7ca588593c5439c,18,55),(0xce396355612b757eec4,19,47),(0xe6a784389fc0251ab35c,19,52),(0x360c37856e67ab5f0da4,19,55),(0xca3178e3beb3a182d68,20,59),(0x7be296cfa72b0712dd8,21,60),(0x12bc3e5ec534225d924fc,22,45),(0x123395523c4a2f98a6b28,22,51),(0x2feeb95ce8f79a578a64,22,59),(0x4bc6afe1f0e185f13208,24,25),(0xcf972f8519609195340,24,39),(0x747d640047bd23f96018,24,47),(0x251738785e5a361a8070,25,25),(0x22e2773b2b12195d177c,25,39),(0x15c4e302031d1bb08e20,25,40),(0x1132cc6ef903bcb37015c,25,49),(0x31e5dc335dc2f2fdc5fc,26,51),(0x10a2ab942ea6b715fd900,26,55),(0x1443a20579a7d0fef012,27,39),(0x2b649f199aab4ca5076f4,27,60),(0x7517eb8324b03222173c,30,51),(0x23b01f39809cfde85778,31,31),(0x16d5b8b5156867a5404,31,42),(0x4d2af223e3f79c324b68,31,45),(0x3856c676ae3c4cb5cb80,31,56),(0x9c6a5d5f8875b9e92bec,31,60),(0x4816fd710865c8cb50d0,32,60),(0x18c85d35042bb08ef6d4c,33,47),(0x2810178704b114c261e3c,33,53),(0x1693c0801b4850aca618,33,57),(0x17d0bfefc661b401ac858,33,60),(0x414376acadceacbf6d20,35,40),(0x6fc0a4e8eb1abf86ea4c,36,38),(0x18610f7e0635c66a0f1,38,39),(0x270e2af5d26a963b942a,38,44),(0x4b8efedca18f0223d366,38,51),(0xa0b15e89400946fc2546,38,53),(0xa1c8ca8d1e94028f4d6,38,54),(0x4b9d63446e4d785c63f8,38,58),(0xc61836f71bee30e17eda,38,60),(0x44023165cad3109ff43a,39,46),(0x1de5d65dcd171d3a1e05,39,52),(0x333e99ac6de6b6af0f1f,39,55),(0x17491ae7242737742248,39,58),(0x3ec4c6f06823d2df293d,39,59),(0x1942760152a9de01f628,40,49),(0x40556396a7179de52da6,40,51),(0x6c9935b0abcb8dc2a11e,40,53),(0x49e3af41371edc55d23c,40,55),(0x31e3032381c8da5d2978,40,59),(0xd17a39327c55dc0530,41,51),(0x646642973f60c6c43d2,42,45),(0x4aff7fa43da55fb7d29c,42,47),(0x2d709c26c58d4c367afe,42,51),(0x398c21a1a46f4e8adf6e,42,53),(0x105c89b7e4eddddfbdae,42,59)]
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
theorem conclusion : AffineWireTree.Solves t919 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N919

namespace W113Vega13.C00.N921
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t921
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t921.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x249fdcee2a47e37ca91ea4,0x1000210101100,[.raw 2 0x1ff775f 22 0x13c02012a01290128012701261421461d141a01af11]⟩,⟨2,0x4b22a98f747135484667c,0x1001010102110,[.raw 2 0x1f777d7 6 0x13a02013502]⟩,⟨2,0x1396245f4c79b67f92b8b8,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013902]⟩,⟨2,0x1272de64f5b467533275c6,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013902]⟩,⟨2,0x109bb4216b4b2748d07d96,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13c02012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x739249efce3493f373f4,0x110101012001,[.raw 2 0x35dddfd 6 0x13502013a02]⟩,⟨2,0xc9d3bde24a8cf523482be,0x110101011002,[.raw 2 0x35ddd7f 10 0x13502013a0138013106]⟩,⟨2,0x5d2cea341957802bc4d78,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1310201380136013006]⟩,⟨2,0x6c76472a566b163611cc6,0x1001210100110,[.raw 2 0x1f777d7 35 0x1af3c02933a19361933193101962f012a032901275a1d321b0a190a0d02ac1b013502]⟩,⟨2,0x192227788660a8125a2180,0x1001010120001,[.raw 2 0x1f777fd 23 0x131020536053523341e2e01270821021d020e0a0d3c13]⟩,⟨2,0xd1263ca483733e67d56ea,0x1001010100112,[.raw 2 0x1f777d7 10 0x13a0138013106013502]⟩,⟨2,0x139663458421e9fe1366a,0x1001010201110,[.raw 2 0x1f77f57 29 0x13a020f38143505330f31052f052e0a25142428230220061d02192319]⟩,⟨2,0x64b882662dd19f27e6ca,0x20100111100,[.raw 2 0x3fdf55f 6 0x12e02013902]⟩,⟨2,0x40225f2f20d49b9eb712c,0x110101001112,[.raw 2 0x35ddf57 10 0x13b0138013606013102]⟩,⟨2,0xa5437077607d0e1f3fbc,0x110101000112,[.raw 2 0x35ddfd7 10 0x13802013b0136013106]⟩,⟨2,0x97c99beec7cfaa5ce134,0x101101211000,[.raw 2 0x375dd7f 10 0x1300201380136013106]⟩,⟨2,0x29be9a00983895b137bd2,0x110101000211,[.raw 2 0x35ddff5 8 0x138020137020704]⟩,⟨2,0x101dd96b4ad2eb549601c,0x100210101100,[.raw 2 0x37f775f 19 0x133020a3c053705360535061d0219020e050f]⟩,⟨2,0x230efa6ecee6c03a60da6,0x101101210001,[.raw 2 0x375ddfd 28 0x5a3b28331931282f0a2b032a50230a201a1d0a1c1419018c17013602]⟩,⟨2,0xc2b9e5fddafc6be5d1bc6,0x2010010101110,[.raw 2 0x3df7757 10 0x13602013b0139012f06]⟩,⟨2,0x1c6dbac27090cf8b98ebe,0x1010010100112,[.raw 2 0x1df77d7 10 0x1380136013106013b02]⟩,⟨2,0x835a044c5d8d69b298b7c,0x2001010101110,[.raw 2 0x3f77757 10 0x13a0201390135012f06]⟩,⟨2,0xa1d47993161c81efe430,0x1011201010011,[.raw 2 0x1d7ddf5 19 0xa3c053705360535061d0219020e050f013302]⟩,⟨2,0x43807c5f99a94f5bdf48e,0x1121011000011,[.raw 2 0x1775ff5 6 0x13902012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t921.length) := [(0x1d9206cacafc3fccb3e530,3,38),(0x3a0e7afbe328ed89686a86,13,57),(0x1a70744423d3475c40c5e4,14,14),(0xd1dca602b31b81500042c,14,16),(0x9aa226ab2b3e000e73b00,14,18),(0x432594d7df9b754bfc704,14,19),(0xb1a0f32c1d75aaa6d43f4,14,25),(0xe15f1887c59df7d8c7f0,14,31),(0x24d468d64a7cc745e90b2,14,39),(0x14bb96fe2f22cff012dac8,14,54),(0x192d1cff2da3813aa33e8e,15,54),(0x209e0a0ee3f8c73a88c6a,15,60),(0x111115fc3208e07e9a9e1c,16,31),(0x576c364e1a823b3017c64,16,52),(0x224ffe0d7759da52ae9388,16,55),(0x2ff735099225d16c65422,16,60),(0x6d92c221c6337960a5944,18,31),(0x13b6599a4bfb5d87a1c22a,18,45),(0x3ab7b27ff41c6471e98fd0,18,52),(0x2d07c240f9c3e092d9f6d0,19,55),(0x32f643e21fee2c95a4f8c,21,29),(0x66c0178aac0a977fc4220,22,22),(0x990f1b6a514df8a72e26c,22,31),(0xb5ba0b1463f069dcdca6c,23,55),(0x3fd28b5ae06636a01c18c4,24,35),(0xfe39b8e54ca1b9197f28,24,39),(0x39b5bee81f9c89b88f928,25,41),(0x3df192581c186e20a51fc,25,42),(0x3f8788832b89478a61810,25,49),(0x562ebed61d1e712f90948,26,26),(0x29e02c7049c48a3e80278,26,35),(0x646158d34f229a1f81f84,26,51),(0x854d9749f8d7c7482c300,26,55),(0x3577d2a024b55f721964c,27,29),(0x2c41faf6b63365c560da,27,42),(0x39d275eba3757980296758,29,29),(0x280851997df97867b1421c,29,32),(0x529c1773d2e284c185b1e,29,38),(0x6810a2dbf35fa03b79ffc,29,39),(0x1faac06789fdfdaf70dd0,29,40),(0x14a2295bba2b676bdfc502,29,46),(0x2415a1511e4cb6a87f39c,31,42),(0x3abd6820cbb5d64cd575b2,32,56),(0x42ae01a56d9cc06aa5b2e4,33,44),(0x4e3377d304f30e5e218b4,33,54),(0x2d5c106dcdb6ffce83271e,35,38),(0x2884820fb39715816b2e,38,50),(0x22ff413d5583617f254bd,38,57),(0x2c3f824980f315e3eb67d,38,58),(0x146c298422bd64279b561,38,59),(0x1e7cf4e5c37df210cdb725,38,60),(0x43e4a90d46231033a3a,39,39),(0x43d8b8dbd1eb4268eddbe,39,46),(0x415bae020070b4931d57d,39,47),(0x29c71109405af0d68ea04,39,54),(0x19ae7bfd0f364dd271579,39,55),(0x1439d300719c87f7d9482,40,45),(0x3248d54f770bf2f44ae9d,40,49),(0x6811a9932f8e0c5e63c7f,40,53),(0x8aa3ce04345be04945816,41,51),(0xee00a642bc5b249aeb12d,41,55),(0x471cc2907776d0fc71af8,41,60),(0x2d5b29f57df300d7253be,42,46),(0x247e77f2e1d3a53980f8d,42,47),(0x6212ecd111e7abd169920,42,51),(0x2dcbecaff85533803bdcf,42,55),(0xa4a3e05f7f513103332b,42,56)]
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
theorem conclusion : AffineWireTree.Solves t921 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N921

namespace W113Vega13.C00.N922
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t922
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t922.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,24003,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013c020704]⟩,⟨2,0x24b09,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013902]⟩,⟨2,0x1ade1,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013902]⟩,⟨2,0x2fef1,0x110101001112,[.raw 2 0x35ddf57 10 0x13b0138013606013102]⟩,⟨2,0x2f841,0x1001010101120,[.raw 2 0x1f7775f 8 0x13a02013c022404]⟩,⟨2,0x1d28d,0x1000110121100,[.raw 2 0x1fd775f 23 0x53605350533052f052c021f02190418020d0f13013c02]⟩,⟨2,59399,0x101101012001,[.raw 2 0x375ddfd 6 0x13b02013602]⟩,⟨2,0x239cc,0x1010010201110,[.raw 2 0x1df7f57 28 0x136025a3b28331931282f0a2b032a50230a201a1d0a1c1419018c17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t922.length) := [(3303,0,0),(7046,0,1),(6816,0,2),(6504,0,3),(6745,0,4),(6090,0,5),(6279,0,6),(6583,0,7),(6580,0,8),(6661,0,9),(6598,0,10),(6823,0,11),(6547,0,12),(3001,1,1),(6830,1,2),(6326,1,3),(6405,1,4),(6874,1,5),(7139,1,6),(6695,1,7),(6026,1,8),(6261,1,9),(6514,1,10),(6923,1,11),(7085,1,12),(3620,2,2),(6633,2,3),(6521,2,4),(6230,2,5),(6561,2,6),(6145,2,7),(6555,2,8),(6504,2,9),(6526,2,10),(6721,2,11),(6481,2,12),(3274,3,3),(6555,3,4),(6719,3,5),(6697,3,6),(6681,3,7),(6346,3,8),(6444,3,9),(6586,3,10),(7011,3,11),(6995,3,12),(68145,3,13),(3103,4,4),(6913,4,5),(7050,4,6),(6874,4,7),(6623,4,8),(6720,4,9),(6685,4,10),(6280,4,11),(6538,4,12),(3225,5,5),(6098,5,6),(6693,5,7),(6762,5,8),(6727,5,9),(6648,5,10),(6821,5,11),(6637,5,12),(2951,6,6),(6412,6,7),(6846,6,8),(6690,6,9),(6593,6,10),(6722,6,11),(6402,6,12),(0x4570f7,6,35),(0x18221b,6,36),(80440,6,39),(0x319176,6,50),(0x8f9e9,6,57),(3299,7,7),(6853,7,8),(6722,7,9),(6607,7,10),(6206,7,11),(6300,7,12),(26250,7,39),(0x22376f,7,53),(0xacaa4,7,54),(3016,8,8),(6295,8,9),(6601,8,10),(7444,8,11),(7414,8,12),(3192,9,9),(6584,9,10),(6999,9,11),(6987,9,12),(0xd0f9b,9,51),(3296,10,10),(6593,10,11),(6625,10,12),(2484,11,11),(5426,11,12),(2823,12,12),(0x63684,13,54),(0x44a95,13,57),(60717,13,58),(0x10378e,14,36),(8751,14,39),(0xc4a68,14,58),(0x5d183,14,59),(0x1acb1,17,51),(0x200d1,18,51),(0x38355,21,51),(0x2c254,23,51),(0x4d0ec,24,51),(0x4952e,24,53),(4701,25,39),(0x1e702,25,47),(0x42ff5,25,49),(46804,25,51),(0x1cf07,25,57),(0x20bd1,26,51),(9925,27,39),(0x445b3,29,47),(0x59898,29,55),(0x8c965,31,36),(30450,31,39),(0x2e7b7,31,47),(0x11f279,32,36),(0x12641f,35,45),(0x7c108,35,47),(0x47ad6,35,49),(0x1f30b8,35,55),(10509,36,38),(0xd9258,36,46),(0x16ec51,36,47),(0x123dbc,36,52),(0x1beac1,36,55),(6015,38,50),(1461,38,58),(64226,39,46),(7038,39,52),(79053,39,55),(13564,39,60),(0x8730c,45,50),(0x194801,45,53),(0x1e85e7,45,54),(0x14b607,45,56),(0x609d6,46,54),(0x209db,47,52),(0xa642f,47,54),(0x583c4,47,56),(0x201478,47,58),(58463,49,53),(0x52993,49,54),(0x69650,50,51),(0x1681cb,50,55),(0xc9a20,51,51),(0x741e2,51,55),(0x1507b7,51,58),(56854,51,59),(0x77224,52,53),(0x6d726,52,54),(0x3e6dd,52,56),(0xa78db,52,57),(0x15a1aa,53,55),(0x139f72,53,58),(0x854bd,54,54),(0x4e76a,54,55),(0x2ecb6b,54,58),(0xfefb4,54,60),(0x7638d,55,58),(24372,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(77,![26,-30,5,-2,-25,31,40,3,-6,-4,-1,-29,-3]),(1369,![13,9,40,0,-12,-18,4,-21,-4,-4,-4,6,-3]),(883,![2,-20,1,-13,3,2,8,10,-27,-14,-1,40,34])]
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
theorem conclusion : AffineWireTree.Solves t922 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N922

namespace W113Vega13.C00.N924
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t924
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t924.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xcc745ab06a87b890bdc0e,0x2000110101100,[.raw 2 0x3fd775f 12 0x13b02013a01390137020108]⟩,⟨2,0x175ae372a07e4cafd74000,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x507144423d0958b15a256,0x1001010121100,[.raw 2 0x1f7775f 10 0x137020704013a020104]⟩,⟨2,0x4489cd47876902b27417a,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020138020304]⟩,⟨2,0x104b2ef7c880fde2dad800,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13b02012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x249e9b8063c56f21169cfa,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013902]⟩,⟨2,0xdfe671ea7acebd8fe7626,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013902]⟩,⟨2,0x90835bbb05fb41f81a9c6,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304013102]⟩,⟨2,0x1b63f88838004d0887798,0x110201010001,[.raw 2 0x35fddfd 23 0x13a020a3b0539053705340533041d0219021602140a13]⟩,⟨2,0x1d8123247af5b9afcc79e,0x110201011001,[.raw 2 0x35fdd7d 19 0x135020a3b053705360533061d0219020e050f]⟩,⟨2,0x16ebdb5dcb423620c8c720,0x120101010001,[.raw 2 0x37dddfd 8 0x13a020136020904]⟩,⟨2,0x1e178b3c3c57c9e2998774,0x1001010120001,[.raw 2 0x1f777fd 23 0x131020536053523341e2e01270821021d020e0a0d3c13]⟩,⟨2,0xd48fa5423cd21ff1aaa5c,0x1001210100110,[.raw 2 0x1f777d7 19 0xa3b053705360533061d0219020e050f013502]⟩,⟨2,0x1d4692455cafe64d2ef60,0x1020010101110,[.raw 2 0x1ff7757 8 0x13602013a020904]⟩,⟨2,0x8dc0d2273388b245f1ad0,0x101101210001,[.raw 2 0x375ddfd 10 0x1380131013006013602]⟩,⟨2,0xc2d3afc29d93213a12bc,0x1010010201110,[.raw 2 0x1df7f57 10 0x1360201380131013006]⟩,⟨2,0x8018667268a47bed124e8,0x110101000211,[.raw 2 0x35ddff5 8 0x138020137020704]⟩,⟨2,0xe85d7a62f0d89f2e6856e,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1380136013106013002]⟩,⟨2,0x9fdc4a06b37169e81810c,0x1010010101210,[.raw 2 0x1df7777 21 0x13602053b053a0a370533021f041d0219020e0511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t924.length) := [(0x18b339caa7bef953a2584a,3,38),(0x90c660b9308d457ec49f8,13,14),(0xfc7cd054ea616e8ec861c,13,18),(0x4a5b03e370ce683a0a86d8,13,57),(0x1223a27361fb089149484,14,16),(0x46bdc0f229bba59243704,14,18),(0x27b8ecf8ad0baf9528780,14,22),(0x7d0add277a8219ef1d5c8,14,26),(0xdc573375b2401963a1e68,14,31),(0x5073e3bd83d83de230ea8a,14,57),(0x23a3583607d355947acc12,16,52),(0x20286d44697ad049c305c6,16,54),(0x37aeaf19e58854ab7c64c,16,55),(0x1645dfa3f569bb77cb5b8,18,25),(0x7369430c69c2244e65e8,18,26),(0x1eed698a9c195695f6cc68,18,31),(0xf20e008987b0069d66678,18,32),(0x4be6f2549a46f6dd4801b4,18,52),(0x54b0d5565528f844bfeb54,19,55),(0x71f96118ee5bda3cc8f8c,21,29),(0x11ed100225aaedb215cbac,22,22),(0x113d9332f6175e5404a004,22,31),(0x5ab22c40e9e72ad66e694,23,35),(0x5177ead6ea84f56e463800,24,35),(0x10e5eebf011092cb7b7d4,24,39),(0x1583f1e8157dad6e4c5e0,25,39),(0x3feac5bea75efef403a6,25,40),(0x4ccf624c3f2556e53850c,25,41),(0x1ca382897843420ff6f6,25,42),(0x1089ff0ecb3f3cd7b5d404,26,35),(0x1be3cb9bea137f4dfd383e,26,51),(0x273049265e31e9b4e0eb20,26,55),(0x4bab1c96eeb8ed7af292c,27,39),(0x5ab22c40e9e72ad66e694,28,51),(0x3e6c19a12f1d63025bc4c8,28,58),(0x2581a0ac28c7dc72398fa4,29,29),(0x1d930eec2a2c52d08ddc98,29,32),(0x4e0de089ee6ab3efceb00,29,38),(0x3a1ff0d42da9eb24fb7b0,29,39),(0xbaa63b5f85b8c7670ba6,29,40),(0x51bee3614153d7f51ea6,29,42),(0x225617c8a31b0461b73ea6,29,46),(0x20270d516e950e5b311998,31,35),(0x75f4d7bcee99fcdd6ec50,31,55),(0xceeed2b448c3ffdc9f50,32,52),(0x305df1ece64245a289f2b0,32,56),(0x5d236f1f4beb47a8f93cc,33,35),(0xb74b6409a07460190506a,33,44),(0xc5f0c0e0c4ae35ec0b3f4,33,47),(0x24134db048a480abcedc10,33,54),(0x17bfef3852f0d6c0ff8e60,33,56),(0x1e3477ace604a25a246f90,35,38),(0x848237195b704f0f88b4,35,40),(0x34f8720f79a287dafb52c,35,41),(0x29642f00d2eda7895c64e,38,51),(0x15197c67a977d56ad7703a,38,59),(0x1ba3741f96559d3090e4,39,39),(0x5941ff0aad45018067e21,39,46),(0x24efc03750f57a68cf906,39,47),(0xcb52e098da3b145eb14b6,39,55),(0x642ef0c1d64eb441b67a0,39,59),(0x3feab01cd105d348d2f0c,40,49),(0x3d2bb4c7fc79cd6e79297,40,51),(0x11af703c8a6ee96490dc1,40,53),(0x74ad5e21f0f4a0c150f57,40,55),(0x832c93d7f26c8740f7ce6,41,51),(0x6e082befe9ba29eca5464,41,55),(0x36b329cc28110abc124d7,41,59),(0x27df71694ac6ee59506c3,42,51),(0x42495cc4920c28b1f3384,42,52),(0x2669b6a17682876efa574,42,54),(0x4b6f65e9504ef78aeddfc,42,59)]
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
theorem conclusion : AffineWireTree.Solves t924 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N924

namespace W113Vega13.C00.N925
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t925
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t925.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2a33f169c60d7814,0x120101010001,[.raw 2 0x37dddfd 8 0x13a020136020904]⟩,⟨2,0x8fbfa423955f6b4e94,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304013102]⟩,⟨2,0x13785acab60e59928a,0x110101201110,[.raw 2 0x35ddf57 10 0x1380136013006013102]⟩,⟨2,0x64ada1ec85d1287754,0x1000110121100,[.raw 2 0x1fd775f 21 0x53a053605330a2c021f02190418020d0f11013b02]⟩,⟨2,0x639b24091b7639798,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013802]⟩,⟨2,0x4e1c41d35ebdfba9a,0x1001010111200,[.raw 2 0x1f7757f 8 0x137020704013802]⟩,⟨2,0x179296046ad4148952,0x1001010121110,[.raw 2 0x1f77757 25 0x53b0537053605340533021a021902180214020d0f15013a02]⟩,⟨2,0x6b34a75ec2c10958b0,0x1021010101110,[.raw 2 0x1f77757 8 0x136020904013a02]⟩,⟨2,0x4978edfa57ab164524,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013902]⟩,⟨2,0x3fda02b19f7509b2ac,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013902]⟩,⟨2,0xe2d91be1ad2995246,0x1001010120001,[.raw 2 0x1f777fd 23 0x131020536053523341e2e01270821021d020e0a0d3c13]⟩,⟨2,0x15c95a183e1766f6f6,0x101101210001,[.raw 2 0x375ddfd 10 0x1380131013006013602]⟩,⟨2,0x26b2c88d7a5c07fe58,0x121101010001,[.raw 2 0x375ddfd 8 0x13a020904013602]⟩,⟨2,0x3d9f9bb026300ca88,0x1020010101110,[.raw 2 0x1ff7757 8 0x13602013a020904]⟩,⟨2,0x4e46615f261bd94536,0x1010010201110,[.raw 2 0x1df7f57 10 0x1360201380131013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t925.length) := [(0x90177fa919dfc5b3c6,3,38),(0xb56d92191fdb85ac4,3,40),(0x161fd48432b39c0d42e,3,45),(0x1b21db97f12c26a66,6,39),(0x3b3f3c5283ac5dae6e6,6,50),(0x1264662378c01cfc8,13,57),(0x2bfbe63fb1b73c7f24,14,18),(0x4c64486a2ac2c392a,14,39),(0xd535170f4b440c50ce,14,50),(0xf20067fb2a4562236e,14,51),(0x19757fbc6b9417adc8c,14,54),(0xf1c3e5923c493e1418,14,57),(0xccf40f8a57d74c419c,15,51),(0x92c9663c312019c3aa,15,54),(0x2a16f1798b1d66ff22,16,52),(0x8340b9a5bdfb6d1bcc,16,54),(0x14ec94bf95883b6c9f4,16,55),(0xa12c685e838557a20e,17,51),(0x9c9babb55bf76a05d0,18,51),(0x29b214420a50eaf830,18,55),(0xcbb8a0dada5b0cd43e,19,55),(0xa3f7eb9a32612d9f8,21,39),(0x999bcf8eff755c30ec,22,47),(0x2051f9185532043fac,22,54),(0x9d2434ccf7da402820,23,35),(0x12a89a9b7e3f5ecc814,23,51),(0x38b7fceeb31cade8a4,23,58),(0x1990d9dbee13d61b20,25,25),(0x157cdf8cb46b86a5d8,25,35),(0xdb1cafae948f9d852,25,39),(0x123bd816caa4c3a4708,25,47),(0xd63045fab16bb8adda,25,49),(0x2ed53e82153679a60c,25,51),(0x1624beed292e46f10c,25,55),(0x13eba5ac4057659e586,25,57),(0xbb2423ebaac9ec3b6a,25,58),(0x9e3df468573f1fb7b8,26,54),(0xb55713990c853afb6,27,39),(0x6882c4514107881a6,29,39),(0x414a54777f605af316,29,47),(0xa5fdc319de098d0d48,29,58),(0x34e52b94117f7efb70,30,47),(0xb7c4d90a891a67fe04,31,44),(0x11a81895977ba45a428,31,50),(0x9941e30e7e967deaba,31,51),(0x9f6656c62dc018004,31,53),(0xea8c5801705077e1f6,31,54),(0x12c78542c3d3d658d12,31,56),(0x6d22aac3ed7f399b4c,32,36),(0x5371e10d4278af3fb6,33,54),(0x17e134822c9e313a844,35,49),(0x2cd0e454f5eb529334,36,38),(0x186e08d7c1a054784fc,36,46),(0x5b32963bbad6a5f41a,36,52),(0xa889d6a5ce5a863148,36,55),(0x6d315db43544debc,39,39),(0x29d876d6b25678e9a9,39,46),(0x159f4183febccabf59,39,47),(0x9d006505be3079bde,39,52),(0x1b3fbc79f8dabbdff,39,54),(0x49f410e99853f61bb,39,55),(0xaf4315f2ee82c2e40,42,51),(0xcfd3226cacd2175eb,42,55),(0xec0cb8a6a819618f13,45,54),(0x28980befcf1870c83fc,45,56),(0x29e14571d1e90b4a23,47,51),(0x28a45f8fbcfb1c7a496,47,52),(0x14587119f5a8f4d2507,47,56),(0xb49fbf3e5d1f9df71e,48,58),(0x3b251120ab2f471682e,50,55),(0x1247fe872dabc232377,50,58),(0xbf41cc188358c745c2,51,51),(0xb841ba4d5d72ece78b,52,52),(0x2b6575e2c36ec9fbe39,52,56),(0x5236c5cd18426766359,52,57),(0x1a277a11874e4e837f7,53,53),(0x2d4dd68b18c9a24b963,57,57)]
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
theorem conclusion : AffineWireTree.Solves t925 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N925

namespace W113Vega13.C00.N928
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t928.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x1137c0a2,0x120101011001,[.raw 2 0x37ddd7d 8 0x135020139020104]⟩,⟨2,0x2bab3d9,0x1000200110100,[.raw 2 0x1fff5df 10 0x12f0201370209020306]⟩,⟨2,0x10506bdb,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020137020904]⟩,⟨2,0x490efd7,0x1021010100110,[.raw 2 0x1f777d7 8 0x139020104013502]⟩,⟨2,0xdd499c0,0x100101211000,[.raw 2 0x37ddd7f 29 0x13802233623310a2f192e022a14220e1d041b0a1a121604150e0e7319]⟩,⟨2,0x4f26013,0x110121001110,[.raw 2 0x35ddf57 12 0x13901370134020308013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t928.length) := [(0x30c73,0,0),(0x6198a,0,1),(0x61949,0,2),(0x61a10,0,3),(0x61982,0,4),(0x61945,0,5),(0x61a13,0,6),(0x618be,0,7),(0x6197c,0,8),(0x618e9,0,9),(0x6195f,0,10),(0x61962,0,11),(0x61936,0,12),(0x30ca0,1,1),(0x6194d,1,2),(0x61935,1,3),(0x61980,1,4),(0x61951,1,5),(0x618f9,1,6),(0x61973,1,7),(0x6194b,1,8),(0x61969,1,9),(0x6194d,1,10),(0x6195a,1,11),(0x61947,1,12),(0x1a98d3d9,1,49),(0x30ca9,2,2),(0x6193b,2,3),(0x6191b,2,4),(0x6195e,2,5),(0x61948,2,6),(0x61975,2,7),(0x6196e,2,8),(0x6196a,2,9),(0x6195e,2,10),(0x6195e,2,11),(0x61968,2,12),(0x30c5a,3,3),(0x61946,3,4),(0x6195e,3,5),(0x618cb,3,6),(0x619d9,3,7),(0x61932,3,8),(0x619b1,3,9),(0x61928,3,10),(0x61946,3,11),(0x61946,3,12),(0x9d67db48,3,13),(0x415364cd,3,16),(0xba861e57,3,29),(0xc059782,3,47),(0x4e3a9418,3,49),(0x2366fb05d,3,51),(0x30cb8,4,4),(0x6194c,4,5),(0x61961,4,6),(0x6194a,4,7),(0x6192d,4,8),(0x6194d,4,9),(0x61947,4,10),(0x6194a,4,11),(0x61958,4,12),(0x30cae,5,5),(0x6195c,5,6),(0x6195a,5,7),(0x6194f,5,8),(0x61958,5,9),(0x61964,5,10),(0x6196e,5,11),(0x61991,5,12),(0x30c3f,6,6),(0x61a17,6,7),(0x6193b,6,8),(0x619dc,6,9),(0x61900,6,10),(0x618eb,6,11),(0x6191b,6,12),(0x30339a,6,39),(0xe119b9f,6,47),(0x3932ef08,6,51),(0x30c64,7,7),(0x61975,7,8),(0x618ff,7,9),(0x61980,7,10),(0x61961,7,11),(0x61952,7,12),(0x30c9f,8,8),(0x6195d,8,9),(0x6194a,8,10),(0x61934,8,11),(0x61944,8,12),(0x30c83,9,9),(0x6196c,9,10),(0x6195f,9,11),(0x61951,9,12),(0x30cae,10,10),(0x6196b,10,11),(0x61942,10,12),(0x30cac,11,11),(0x61961,11,12),(0x28386063,11,49),(0x30cc7,12,12),(0x144815c6,12,43),(0x14da0cb4b,12,52),(0x4b88ba23,12,53),(0x41eebe84,12,54),(0x3249c86a,12,56),(0x333a6cd,13,18),(0x9fbd4fb,13,50),(0x13e1645f,13,53),(0x87cb51f,13,56),(0x3696406,14,14),(0x84f933e,14,29),(0xbb3aa71,14,35),(0x1053a90,14,39),(0x1ab6f5a5,14,47),(0x16e662bf,14,49),(0x1f5c74af,14,56),(0x5022d69,14,57),(0x497dbd,17,51),(0x2d1479c,18,29),(0x1e3fd563,18,47),(0x73567a4,18,49),(0x682785,18,51),(0x1ca7954,22,51),(0xa419bc5,23,29),(0x19c9b0f,23,57),(0xc6a4a92,24,50),(0x26d44937,24,56),(0x6d224de,25,29),(0x58ab68,25,39),(0x214cbd,25,47),(0xfb869c3,25,49),(0x208dc924,25,55),(0x2fa29ba,25,57),(0x143b7dce,29,29),(0x166e7808,29,31),(0x2a7f86c,29,45),(0x263d7f07,29,51),(0x41bfa80,29,52),(0xed7f89f,29,55),(0x343629f3,29,56),(0x257b320e,31,51),(0x3c4583d,35,39),(0x38c60f1,35,49),(0x58e1c9b8,35,55),(0xbd0b96,39,47),(0x13149e5,39,51),(0x44508ee,39,52),(0x5d97998,39,57),(0xe496daa,44,51),(0x10af15a8,45,54),(0x5e03862,46,55),(0x13c93fea,47,55),(0x270f15ac,47,56),(0x223b98dc,47,57),(0xcf185f4,48,51),(0x16e9a01a,49,52),(0x40ba914d,49,56),(0x889ca655,50,54),(0x59e9594c,50,57),(0x1705dd61,51,56),(0xb15a4b3,51,57),(0xbb064aac,52,55),(0x387a5dc2,52,56),(0x12032f,53,53),(0x37d8c88e,53,56),(0x80aef8c,54,54),(0x4c6103ce,55,55),(0x2a7a4979,55,56),(0x12571f023,55,57),(0x4d1b0511,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1b39a8a,![2,1,2,-3,-4,4,2,-3,-3,0,-2,1,-1]),(85479,![4,18,-7,10,12,12,-40,-18,-16,-11,18,40,20]),(0xdf13dd5,![2,-1,0,-1,1,-1,1,1,-1,-4,0,1,0]),(0xef9f6,![31,-10,-7,-34,0,4,-40,34,-2,26,-12,-3,-4])]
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
theorem conclusion : AffineWireTree.Solves t928 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N928

namespace W113Vega13.C00.N930
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t930
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t930.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x4cc71,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020137020904]⟩,⟨2,0x39872,0x120101010001,[.raw 2 0x37dddfd 8 0x13a020136020904]⟩,⟨2,0x3be81,0x100101211000,[.raw 2 0x37ddd7f 29 0x13802233623310a2f192e022a14220e1d041b0a1a121604150e0e7319]⟩,⟨2,0x1e401,0x1001010121110,[.raw 2 0x1f77757 12 0x13601340131020908013a02]⟩,⟨2,80603,0x110101021110,[.raw 2 0x35ddf57 23 0x536053523341e2e01270821021d020e0a0d3c13013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t930.length) := [(14661,0,0),(30350,0,1),(31300,0,2),(31167,0,3),(30142,0,4),(31578,0,5),(31715,0,6),(31466,0,7),(31355,0,8),(31623,0,9),(32029,0,10),(31645,0,11),(31696,0,12),(14639,1,1),(29958,1,2),(30961,1,3),(30880,1,4),(32374,1,5),(31285,1,6),(31870,1,7),(31313,1,8),(32141,1,9),(31349,1,10),(30615,1,11),(31484,1,12),(15211,2,2),(30763,2,3),(31522,2,4),(31531,2,5),(30724,2,6),(31024,2,7),(30935,2,8),(31165,2,9),(31029,2,10),(31163,2,11),(31202,2,12),(15368,3,3),(31133,3,4),(31128,3,5),(31025,3,6),(31101,3,7),(31048,3,8),(30788,3,9),(31152,3,10),(0x5dda2c,3,11),(30751,3,12),(0x2eb78a,3,34),(0xa2c6c,3,45),(0x4ee17,3,47),(0x2b72b4,3,49),(0x26a259,3,51),(0x4a468,3,57),(15323,4,4),(31081,4,5),(31370,4,6),(31172,4,7),(31133,4,8),(31409,4,9),(31615,4,10),(31447,4,11),(31224,4,12),(15124,5,5),(31132,5,6),(30755,5,7),(30964,5,8),(30308,5,9),(30799,5,10),(30905,5,11),(30647,5,12),(15334,6,6),(31290,6,7),(31093,6,8),(31249,6,9),(30474,6,10),(30508,6,11),(30398,6,12),(0x137869,6,51),(15658,7,7),(31103,7,8),(30759,7,9),(30795,7,10),(30353,7,11),(30482,7,12),(15509,8,8),(30980,8,9),(30888,8,10),(30696,8,11),(30843,8,12),(14805,9,9),(30962,9,10),(31044,9,11),(30555,9,12),(4006,9,39),(0x204938,9,55),(15127,10,10),(30676,10,11),(30823,10,12),(15636,11,11),(31705,11,12),(15388,12,12),(0x11e166,12,24),(0x2d07fe,12,35),(0x2081c,12,46),(80306,12,52),(29038,13,23),(7701,13,39),(6478,13,49),(76317,13,50),(77828,13,55),(0x4141b,13,56),(0x71fe5,13,57),(0x389cb,13,58),(0x247e6,14,29),(6408,14,39),(60513,14,49),(0x6d511,14,51),(0x7499c,14,54),(33471,14,55),(0x1ad4e,14,56),(8224,22,54),(46960,24,29),(0x394e1,24,34),(37894,24,39),(73303,24,49),(28870,24,51),(6040,29,38),(49192,29,45),(16587,31,51),(43155,31,54),(0x1cf0d,35,39),(0x1d868,35,47),(0xba315,35,50),(0xc068c,35,55),(0x9eafa,35,57),(566,38,39),(33780,38,49),(12909,38,55),(11371,38,56),(57347,38,57),(12379,38,58),(49798,39,46),(0x1e3ff,39,52),(4690,39,54),(0x4e160,43,44),(58926,43,47),(0x8b724,44,54),(0x624c8,45,46),(0x6a000,45,54),(0x7d34d,46,50),(0x7b3c7,46,55),(0x56a21,46,57),(91525,47,54),(0x6d287,47,56),(0x1b36c,48,49),(0x12348a,48,58),(0x125d82,49,49),(0x197f24,49,52),(0x6de90,49,56),(0x1d1df,50,52),(0x5124d,50,54),(0x42673,51,51),(57130,51,52),(0x21821,52,55),(0x18d46d,52,57),(0x9b626,52,58),(0x4ddf1,54,57),(84019,56,56),(0x12c463,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(376,![5,-20,15,4,8,-10,-13,-35,-14,-11,1,28,40]),(1049,![33,-2,-14,-6,40,-4,-20,-3,1,-30,-27,-6,-21]),(423,![3,-40,-16,5,10,23,-12,8,0,34,-11,-12,10]),(54202,![0,2,-1,-1,-2,1,-1,2,1,2,0,0,-4]),(2591,![4,-18,10,12,16,-10,7,-22,-10,-16,-1,-1,40]),(52478,![2,-1,-1,4,0,0,-2,-1,0,2,4,-1,-1]),(948,![5,-25,-13,18,21,-1,10,-18,19,8,-40,29,-27]),(701,![22,40,24,15,0,-23,-13,-12,-4,3,-24,-9,-6])]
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
theorem conclusion : AffineWireTree.Solves t930 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N930

namespace W113Vega13.C00.N931
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t931
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t931.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,36273,0x110101010021,[.raw 2 0x35dddfd 23 0x5390a37053605350a2f0a230221061d020d1913013a02]⟩,⟨2,0x2e732,0x110101012001,[.raw 2 0x35dddfd 6 0x13502013a02]⟩,⟨2,80515,0x1000200110100,[.raw 2 0x1fff5df 12 0x12f02013a01370135020908]⟩,⟨2,0x3d9b1,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020137020904]⟩,⟨2,0x25bae,0x1001010101120,[.raw 2 0x1f7775f 23 0x13a0205390a37053605350a2f0a230221061d020d1913]⟩,⟨2,0x3ad63,0x100101211000,[.raw 2 0x37ddd7f 29 0x13802233623310a2f192e022a14220e1d041b0a1a121604150e0e7319]⟩,⟨2,45079,0x110101021110,[.raw 2 0x35ddf57 23 0x536053523341e2e01270821021d020e0a0d3c13013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t931.length) := [(8516,0,0),(17721,0,1),(18189,0,2),(18514,0,3),(18222,0,4),(18785,0,5),(18451,0,6),(18051,0,7),(18587,0,8),(18122,0,9),(17582,0,10),(18536,0,11),(18148,0,12),(9197,1,1),(18146,1,2),(18343,1,3),(17907,1,4),(18404,1,5),(18164,1,6),(18098,1,7),(18320,1,8),(18313,1,9),(17949,1,10),(18231,1,11),(18085,1,12),(9113,2,2),(18272,2,3),(18412,2,4),(18191,2,5),(18080,2,6),(17900,2,7),(18047,2,8),(17927,2,9),(17883,2,10),(18125,2,11),(18267,2,12),(9788,3,3),(18471,3,4),(17761,3,5),(17211,3,6),(17472,3,7),(17974,3,8),(18944,3,9),(18830,3,10),(17456,3,11),(18495,3,12),(0x1cec08,3,45),(0x44561e,3,47),(0x33432b,3,51),(0xb56d2,3,54),(9076,4,4),(17856,4,5),(17957,4,6),(18266,4,7),(17955,4,8),(18450,4,9),(18866,4,10),(17958,4,11),(18567,4,12),(8849,5,5),(18108,5,6),(18405,5,7),(17913,5,8),(18207,5,9),(18803,5,10),(17943,5,11),(18202,5,12),(9285,6,6),(18538,6,7),(18030,6,8),(17601,6,9),(17993,6,10),(18377,6,11),(18013,6,12),(0x9b7a4,6,29),(0x92125,6,55),(9128,7,7),(18331,7,8),(17701,7,9),(17419,7,10),(18489,7,11),(17707,7,12),(9023,8,8),(18355,8,9),(18493,8,10),(17989,8,11),(18020,8,12),(9405,9,9),(18058,9,10),(17834,9,11),(17798,9,12),(0x7cc3a,9,51),(0x40ccb,9,55),(0x13d442,9,56),(8516,10,10),(18210,10,11),(17736,10,12),(9145,11,11),(18124,11,12),(0x30baa,11,24),(0x71c62,11,53),(0x1fd3ae,11,58),(9219,12,12),(2716,12,24),(94198,12,38),(0x91d4d,12,46),(0x51392,12,49),(0x52af3,12,52),(80335,13,49),(71420,13,50),(54521,13,53),(0xda1b6,13,57),(0xa544f,13,58),(0x1d0a5,14,29),(20876,14,45),(0x75fe7,14,47),(0x12581f,14,53),(0x2bf04,14,55),(0x7b971,14,56),(91035,20,49),(0x218f9,22,45),(0x1e0f8,23,49),(33759,23,56),(0x267a4,24,29),(59898,24,34),(0x503a4,24,56),(62937,25,45),(0x1c5d2,25,53),(0x20f67,27,55),(0x24135,29,45),(35131,29,49),(26266,29,52),(0x5d070,29,55),(0x435ec,31,45),(61149,35,39),(33295,35,40),(0x811d6,35,45),(0xfcb39,35,50),(2570,38,39),(18547,38,49),(655,38,50),(44619,38,55),(23913,39,46),(54878,39,52),(28196,40,46),(78368,40,49),(9851,40,52),(1995,40,53),(3532,41,53),(6232,43,57),(0x13e48d,44,47),(0x195bc,44,49),(0x9818e,45,58),(0x4a194,46,50),(0x191e64,46,55),(0x8384c,46,57),(60708,47,53),(0x23c7e,47,56),(0xc24eb,49,52),(0x5094d,49,55),(0x58d50,49,56),(0x7c608,50,52),(0x8ee48,50,54),(0x1c712,51,57),(0xda720,52,55),(0x1320df,52,56),(0xabbb1,53,53),(0x27c24c,53,56),(0x14ba9a,54,58),(0x9d0b3,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(380,![14,-8,17,-14,-6,13,14,-9,-18,-40,16,-21,12]),(1962,![2,-8,20,7,11,-8,3,-9,-18,-31,-6,7,40]),(0x201cc,![0,0,0,4,1,0,-2,-2,0,2,1,-2,1]),(1829,![1,-3,-3,-40,-9,2,23,19,1,-21,-10,16,-7]),(1189,![25,9,7,-11,-19,-23,-3,16,-13,8,40,-9,12])]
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
theorem conclusion : AffineWireTree.Solves t931 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N931

namespace W113Vega13.C00.N934
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t934
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t934.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2ff4c,0x120101011001,[.raw 2 0x37ddd7d 8 0x13502013a020104]⟩,⟨2,0x303d2,0x1021010100110,[.raw 2 0x1f777d7 8 0x13a020104013502]⟩,⟨2,0x2bed8,0x110121001110,[.raw 2 0x35ddf57 12 0x13a01370134020308013102]⟩,⟨2,0x18879,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201380137013006]⟩,⟨2,43740,0x110101021110,[.raw 2 0x35ddf57 25 0x538053605352334192e012708210220021d0a0d3c15013102]⟩,⟨2,0x1de11,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,1534,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802013002]⟩,⟨2,43711,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013802]⟩,⟨2,12961,0x1010010200111,[.raw 2 0x1df7fd5 29 0xa390a3819370a360531142f052e052d1e23021a021906162819013002]⟩,⟨2,0x18b86,0x100110201100,[.raw 2 0x37d7f5f 29 0x133020f3a143914360a350a320a300a2e0c1d0e19021602110a032319]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t934.length) := [(5821,0,0),(14307,0,1),(13678,0,2),(12439,0,3),(10779,0,4),(12983,0,5),(13381,0,6),(12024,0,7),(13127,0,8),(13028,0,9),(12037,0,10),(13720,0,11),(13469,0,12),(6373,1,1),(12066,1,2),(12525,1,3),(12926,1,4),(13874,1,5),(11588,1,6),(13150,1,7),(11923,1,8),(13545,1,9),(10898,1,10),(11881,1,11),(12255,1,12),(6056,2,2),(12893,2,3),(13791,2,4),(13035,2,5),(12263,2,6),(13077,2,7),(11862,2,8),(12596,2,9),(11846,2,10),(12257,2,11),(12058,2,12),(6212,3,3),(12354,3,4),(12167,3,5),(12546,3,6),(12605,3,7),(13051,3,8),(12467,3,9),(13697,3,10),(12590,3,11),(12894,3,12),(0x1fcf8d,3,13),(68164,3,29),(0x22c90d,3,47),(0x426892,3,51),(0x17349c,3,54),(5308,4,4),(11860,4,5),(12924,4,6),(12619,4,7),(13746,4,8),(12469,4,9),(15164,4,10),(13129,4,11),(13698,4,12),(6604,5,5),(12804,5,6),(12073,5,7),(12430,5,8),(13503,5,9),(11232,5,10),(13131,5,11),(13180,5,12),(5797,6,6),(13461,6,7),(12332,6,8),(12855,6,9),(13458,6,10),(11773,6,11),(12506,6,12),(0xe85f8,6,29),(6605,6,39),(0x239f33,6,47),(0x24c15a,6,54),(0x20a6c1,6,55),(0x96f51,6,57),(5985,7,7),(13033,7,8),(12224,7,9),(12846,7,10),(13301,7,11),(12893,7,12),(6445,8,8),(12271,8,9),(13111,8,10),(11910,8,11),(11932,8,12),(6870,9,9),(10773,9,10),(12972,9,11),(12915,9,12),(98049,9,39),(7224,10,10),(12445,10,11),(11529,10,12),(6009,11,11),(12398,11,12),(6089,12,12),(0xe5bea,12,52),(0x2503e,12,57),(18002,13,51),(22784,13,52),(77930,14,51),(24772,15,47),(34872,16,47),(0xac0e9,16,52),(0x3dd14,17,47),(54570,18,47),(11502,21,39),(49425,21,47),(32521,23,29),(0x1e32d,23,35),(80250,25,57),(7634,27,39),(0x3002e,29,31),(1037,29,39),(57347,29,45),(0x756d2,29,52),(0x6580b,29,53),(91465,29,56),(45924,29,58),(1380,32,47),(32141,33,47),(0x2ccc5,33,51),(73396,34,56),(0x4e7ba,34,58),(0x3f206,35,44),(89258,35,47),(0x23659d,35,56),(0x62a2e,35,58),(33150,38,51),(961,39,39),(20022,39,48),(5200,39,52),(44413,39,58),(35023,40,52),(0x2795c,44,54),(0x9ba9f,45,51),(0xc7e97,45,54),(0x3b0bc,46,51),(63181,47,57),(58520,49,56),(0xd4899,50,54),(0x1fd483,50,58),(0x8ab92,51,52),(0x7758b,51,53),(96796,51,56),(0x94f4d,51,57),(0xb58d8,52,53),(0x404d2,52,55),(0xd83fc,52,57),(0xf58de,53,53),(0x2af8a,53,54),(0x5944b,54,57),(0x115ace,54,58),(0x19df6,55,56),(0xa74dc,55,57),(0x22cb20,55,58),(0xd044f,56,57),(94859,57,57),(0xc10ed,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(132,![25,32,2,-11,-23,22,-14,-4,-2,20,-40,-5,4]),(263,![22,5,40,-24,-26,-17,-9,-3,-22,-35,19,16,15]),(0x2032f,![0,0,1,4,1,-2,-3,-2,1,2,0,1,2]),(452,![5,10,7,-8,-13,25,1,-3,-25,31,-40,13,14]),(385,![20,-10,8,-18,-32,7,-40,20,-4,13,27,-22,12]),(581,![25,-29,-32,16,40,17,-16,22,-17,6,-19,-24,-25])]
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
theorem conclusion : AffineWireTree.Solves t934 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N934

namespace W113Vega13.C00.N936
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t936
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t936.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x80f0e840f35d3df0,0x1000200110100,[.raw 2 0x1fff5df 12 0x12f02013801370130020308]⟩,⟨2,0x8fb617ce455e53ee,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201380137013006]⟩,⟨2,0xd2b55eabeb70798c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802013002]⟩,⟨2,0xb91b6d227811443a,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x1e8628e8d2ede80a,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013802]⟩,⟨2,0x7a6d3d7a6440b36c,0x110101021110,[.raw 2 0x35ddf57 25 0x538053605352334192e012708210220021d0a0d3c15013102]⟩,⟨2,0x70fafe663f2645c2,0x110101201110,[.raw 2 0x35ddf57 36 0x3903a01af397d3302de2e322b022a172702de231420141e461d1416461504f11b013102]⟩,⟨2,0xae3779ff2010e5c2,0x1001010210001,[.raw 2 0x1f77dfd 36 0x1310203903a01af397d3302de2e322b022a172702de231420141e461d1416461504f11b]⟩,⟨2,0xa372f49f103eca24,0x1001010120001,[.raw 2 0x1f777fd 25 0x131020538053605352334192e012708210220021d0a0d3c15]⟩,⟨2,0x2147351057cf02194,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0xce72da32c0a14de6,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013802]⟩,⟨2,0x53f621ade7059864,0x1010010200111,[.raw 2 0x1df7fd5 29 0xf390a3819370a3605330a310f2f0a2e1423021a021906162819013002]⟩,⟨2,0xecf3ad5be843b04,0x101101211000,[.raw 2 0x375dd7f 29 0x130020f390a3819370a3605330a310f2f0a2e1423021a021906162819]⟩,⟨2,0x215ddd1138cd1272,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t936.length) := [(0x6e9cbe13f40f84dc4,3,13),(0x2ae4d6af0c3493a50,3,15),(0x21b7af44b9b3e18a4,3,24),(0x4824150b83df73024,3,26),(0x9163ac7cd01048bc,3,40),(0x65b9dfa735c6e078,3,41),(0x137eb95fec05062088,3,43),(0x35d6bd2d2c05ffbc2,3,50),(0x646b77011c8aeb87c,3,58),(0x7825074f87247b724,6,29),(0x7290fb316e36ec20,6,39),(0x85b342ca049c49e3a,6,54),(0x64e22eca7b32e8970,13,35),(0x226ade1930afcbd36,13,44),(0x1ae0f19a9f416107c,13,48),(0x25d4ae24843a152da,13,57),(0x261967a90dfc30796,14,59),(0xee423f4d8b874d00,16,52),(0x67b593c1a77d66c8c,20,35),(0x1b8c977a4317c4e14,21,54),(0x1a2b533ad38395da6,21,59),(0x2efc7e8140b0a639e,22,46),(0x2c6abf71e7ba398b8,22,56),(0x2bca6c74f5443aa0,22,59),(0x860316f2b6bb410a,23,51),(0x20de606957d8bb064,24,35),(0x277a89e44a7535b0e,24,51),(0x2e56ba2ddb6967f0,25,29),(0x45e2bef88cd5d0f1a,25,59),(0x169755419a61b149c,27,29),(0xb744c7f6aad43500,29,31),(0x4c2b658aafad9cd28,29,35),(0x875f4caf23b61bd48,29,46),(0x4db1c24e91b1394b0,29,48),(0x34bb3cb2d5f95a42,31,55),(0xa4c1cc0e624dbd7e,31,56),(0x433b7cd2ba6b64e8,32,54),(0xbb8cfa67cea61bd76,34,52),(0x13bac7af0764e4da,35,38),(0x3c37cc3a840fa4e0,35,39),(0x2e4e7e99332a9020,35,40),(0x380841dfba98630,35,41),(0x6be62491ff021f2ac,35,55),(0xa00cff208558ca6,38,51),(0x1f0685919cbe2d81,38,57),(0x81a7158307585f3d,38,59),(0x36061123ba0ce94d,39,46),(0x189654a641db0827,39,48),(0x321b4a529e5e7ae1,39,51),(0x85bca3224ba5afea,39,52),(0x811359a780524bfb,39,56),(0x30b609873fd4934,40,51),(0x1ad29e26f0268cf3,40,52),(0x7f217f3b3aff7f78,40,59),(0x14f07b95ec8d42299,43,44),(0x2be665c8ef5016a96,43,52),(0xaabe10e0cb72a2583,44,44),(0x14f07b95ec8d42299,45,45),(0xad22a27de50e869f,45,46),(0xa26715f0c5e11a83,45,53),(0x2f1ceace22304063,46,51),(0x87e35b8c7b577f00a,46,54),(0x15efd88a67118c99d,46,55),(0x1a523504994629ab0,46,57),(0xd16aa193ae3af596,47,57),(0x2453684eb024ff7eb,48,48),(0x5936a441958932de5,49,49),(0x33d24c09a0424a3b,49,59),(0x490cccc9a82ab2e8,50,52),(0x58b8cfa8ec42580d0,51,53),(0x8a7afa0b2fc483947,51,54),(0x55cbe4c51d2c0a009,51,59),(0x679a7fc654970e62b,52,57),(0x45d9a5fda94b855bd,54,57),(0x1d9de028d169e0c5a,54,59),(0x341fb6c9272aedce0,55,56),(0x1effa6373a15e7cbb,56,56),(0x36c6baf62a7a1eb88,56,57)]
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
theorem conclusion : AffineWireTree.Solves t936 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N936

namespace W113Vega13.C00.N940
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t940
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t940.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xd38ae3e,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c02013b01380133020608]⟩,⟨2,0x3941a7f,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013b020704]⟩,⟨2,0x86f0c1a,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x86987a4,0x110101021110,[.raw 2 0x35ddf57 27 0x53c0539053605354634412e02271021021f021d180d7d17013102]⟩,⟨2,0x2681d1d,0x1010010201110,[.raw 2 0x1df7f57 12 0x13602013e023b0133013208]⟩,⟨2,0x900e602,0x101101210001,[.raw 2 0x375ddfd 12 0x13e023b0133013208013602]⟩,⟨2,0x767d1b,0x1001010210001,[.raw 2 0x1f77dfd 21 0x13102193c4b3a19394b2e022a032764230a1e7d11]⟩,⟨2,0xc9a3f3,0x1001010120001,[.raw 2 0x1f777fd 27 0x13102053c0539053605354634412e02271021021f021d180d7d17]⟩,⟨2,0x5e657ae,0x1000110121100,[.raw 2 0x1fd775f 29 0xa3e053d0a3a0f36053505340f310f2c041f0a18040f020d3219013b02]⟩,⟨2,0x46d5d,0x100101111200,[.raw 2 0x37dd57f 19 0x13e013501340130012b02230202030f013802]⟩,⟨2,0x761844c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t940.length) := [(0xf3286,0,0),(0x1e6027,0,1),(0x1e61ce,0,2),(0x1e61f0,0,3),(0x1e61ea,0,4),(0x1e63ad,0,5),(0x1e648c,0,6),(0x1e6485,0,7),(0x1e6477,0,8),(0x1e6615,0,9),(0x1e6082,0,10),(0x1e6425,0,11),(0x1e624e,0,12),(0xf36df,1,1),(0x1e687d,1,2),(0x1e6665,1,3),(0x1e6231,1,4),(0x1e5e54,1,5),(0x1e61f5,1,6),(0x1e5f04,1,7),(0x1e6238,1,8),(0x1e5fe4,1,9),(0x1e6ac7,1,10),(0x1e61b8,1,11),(0x1e62c3,1,12),(0xf33e7,2,2),(0x1e6376,2,3),(0x1e61b8,2,4),(0x1e6015,2,5),(0x1e6176,2,6),(0x1e607d,2,7),(0x1e6453,2,8),(0x1e6181,2,9),(0x1e675e,2,10),(0x1e6237,2,11),(0x1e6108,2,12),(0xf3525,3,3),(0x1e656c,3,4),(0x1e6339,3,5),(0x1e616e,3,6),(0x1e61c3,3,7),(0x1e5ec9,3,8),(0x1e610f,3,9),(0x1e6686,3,10),(0x1e620d,3,11),(0x1e674e,3,12),(0x449ae24e,3,29),(0xbb99a20,3,40),(0xbcd5e7a1,3,47),(0x5c1037ce,3,49),(0x876978d4,3,50),(0xfcf192ca,3,51),(0x3fb61be6,3,54),(0x45f58100,3,57),(0xf3413,4,4),(0x1e65a9,4,5),(0x1e6134,4,6),(0x1e62a7,4,7),(0x1e5ffd,4,8),(0x1e5ead,4,9),(0x1e616e,4,10),(0x1e6359,4,11),(0x1e6764,4,12),(0xf334f,5,5),(0x1e62e3,5,6),(0x1e650e,5,7),(0x1e61f8,5,8),(0x1e62f2,5,9),(0x1e6069,5,10),(0x1e6352,5,11),(0x1e655b,5,12),(0xf333f,6,6),(0x1e649d,6,7),(0x1e6427,6,8),(0x1e6693,6,9),(0x1e60a4,6,10),(0x1e64d5,6,11),(0x1e6284,6,12),(0x239de9,6,39),(0x1ffa89a2,6,50),(0xf32ca,7,7),(0x1e63e4,7,8),(0x1e65fe,7,9),(0x1e6147,7,10),(0x1e6350,7,11),(0x1e62f1,7,12),(0xf337a,8,8),(0x1e6618,8,9),(0x1e62d1,8,10),(0x1e633a,8,11),(0x1e5ec3,8,12),(0xf34e4,9,9),(0x1e6045,9,10),(0x1e64a8,9,11),(0x1e5fff,9,12),(0xf374a,10,10),(0x1e5f1d,10,11),(0x1e61d8,10,12),(0xf32a1,11,11),(0x1e63bf,11,12),(0xf345c,12,12),(0xb1efb29,13,51),(0xfd2d21,14,39),(0x9d14e4d,14,53),(0x1164cb33,14,58),(0x7f554a7,16,53),(0x3ad9369,24,51),(0x396373c,25,51),(0xb45d4d1,26,53),(0xd188f19,27,53),(0x24d584f5,29,53),(0x6b62206,29,62),(0xac6189,31,39),(0x756db35,35,39),(0x2fe376e7,35,47),(0x7b75b5c5,35,50),(0x8e759a50,35,55),(0x33b41542,35,56),(0x17d887b,38,47),(0xf4dd22,38,54),(0x187de8b,38,58),(0x43a0ca7,39,52),(0x3225b34,39,59),(0x4fb4dda,39,61),(0x10b0c67c,43,53),(0x2309f2b6,46,54),(0xc000c14,46,55),(0x436c2db,46,56),(0x11538164,47,52),(0x6eed9b7c,47,59),(0x5fecb30c,47,61),(0x3063fa,49,62),(0x5aa46da2,50,52),(0x286618cd,50,61),(0x16b88dfc,50,62),(0x34528ead,51,52),(0x47fdc364,51,53),(0x572413ff,51,56),(0x34db1fc0,51,61),(0x174ff068,51,62),(0x26e37a82,52,53),(0x71166058,52,54),(0x517310b,52,55),(0xe8a36fc,52,58),(0x3a61c15,53,56),(0xac694bc,53,57),(0x2008e5b9,53,58),(0x10ff7513,53,59),(0x1cdef830,53,61),(0x7bc6b08,54,54),(0x5d651847,54,56),(0x37a9d8cf,54,60),(0x1bb51cf6,54,61),(0x1545a91f,55,62),(0x1a3d3427,56,57),(0xcbed859,57,62),(0x8f6e74f5,58,59),(0x4dd0ba5a,58,61),(0xa706ae2,58,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xf33e9,![13,0,-19,-18,-27,-8,40,14,6,31,-12,14,-3]),(0x66267,![19,1,-15,23,10,-6,-1,-13,-29,40,29,-22,22]),(0x4556e49,![1,2,3,-1,-4,-2,-1,0,2,2,4,-1,-4]),(0x2832e,![10,17,27,-14,-37,-22,-7,-4,24,20,40,-15,-37]),(0x9ab36e3,![1,-4,-2,0,2,2,0,1,-1,0,-2,0,2]),(0x7427d,![13,-40,-23,3,16,23,-3,11,-14,3,-21,2,22]),(0x2782b95,![2,-1,4,0,-2,-3,1,-2,0,-1,-3,3,3]),(0x108259,![16,10,-21,-19,-2,-11,19,-2,0,40,-16,6,-12]),(0xd0fad,![6,11,-4,40,-6,-5,2,-2,-18,19,12,-3,14]),(0x16640b,![2,-1,-32,13,40,24,-12,4,-18,-10,-30,-6,4]),(0x1377ad,![5,19,21,-3,4,-21,2,-24,-3,-8,-40,28,6]),(0x7af2b,![17,-40,-12,-24,-15,8,13,17,23,34,-40,12,-21])]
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
theorem conclusion : AffineWireTree.Solves t940 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N940

namespace W113Vega13.C00.N941
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t941
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t941.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2d80b524215929829bfd6da,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013b020704]⟩,⟨2,0xc3173378a8825444e42dc7e,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c02013b01380133020608]⟩,⟨2,0x6404efc238763f72b986a44,0x110101021110,[.raw 2 0x35ddf57 27 0x53c0539053605354634412e02271021021f021d180d7d17013102]⟩,⟨2,0x73f8b7adebdd714dbe7f652,0x110101021001,[.raw 2 0x35ddf7d 32 0x13502783e553d0a381e36233405335a2f04272823021a32191a18280e01a51b]⟩,⟨2,0x62853a83279ebc9409a5b0c,0x110101201110,[.raw 2 0x35ddf57 21 0x193c4b3a19394b2e022a032764230a1e7d11013102]⟩,⟨2,0xa41b987a8e4ef21d44b06ea,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x558fbf9fa5b356870da36be,0x1001010120110,[.raw 2 0x1f777d7 32 0x783e553d0a381e36233405335a2f04272823021a32191a18280e01a51b013502]⟩,⟨2,0xbcaecb369df6913bc76338,0x110101200110,[.raw 2 0x35ddfd7 14 0x13c0137012f0223080131020304]⟩,⟨2,0x225ae84fa7bbcc8c6e89aa,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013802]⟩,⟨2,0x1553bb5c91eeadd8567ead0,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013802]⟩,⟨2,0x76974281f428ce95afd7bc4,0x1001010210001,[.raw 2 0x1f77dfd 21 0x13102193c4b3a19394b2e022a032764230a1e7d11]⟩,⟨2,0x1adcd30a0f2079905f96eb6,0x1110001000211,[.raw 2 0x15fdff5 10 0x13902013d0209020306]⟩,⟨2,0x382c97d6d101afe8e6b4daa,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t941.length) := [(0x1177c226a93b566ad8745c58,3,16),(0x6041de8c789e4b10cc77550,3,39),(0x4b26514ee8fcc9057da1d9a,3,41),(0x4c33b5d92fa5ad1603326c20,3,62),(0x8823b5218970568cb8b4e5c,6,39),(0x8bbdbcdf135650b7c6ec6e4,13,51),(0x8ed0341a73e6eb0db9867e,14,39),(0xa70aba3b228c4d742dd0b2a,14,57),(0x12710291a798c4f038fd544a,14,58),(0xfc901d871a27182a657d12,16,54),(0xdb87d4969bbd498393ce670,17,62),(0x101b2e3b51d9bf36e73815ec,20,35),(0x2d17a8dcaca663f8b0e7c,21,29),(0x268b9d0d8d0e587214e209b0,21,47),(0x422037d76e6d15b0f44d6ea,21,55),(0x1eb0fe2a0ac652bac4dc8562,22,56),(0x7985a5665e25b9a5624ec3c,23,47),(0x6cab55c32857b39bc588034,23,49),(0x1f693185828e75d12753336,23,51),(0x8727685a41cbb77a104bf3a,23,62),(0x56ec0e1b6978a7f8295d256,24,44),(0x3580387856c280639c41d2dc,24,51),(0x1e1994a332f0037fa1b4864,25,25),(0x9fec4a26a8c4d85248c24e,25,39),(0xec789af18b1fd6691c51ae2,25,47),(0xae7012679680007f58a186,25,50),(0x1ed6f78374387890b055a678,25,58),(0x3d3be9f118e5f06cdce9ffc,27,55),(0x1c453c3a180d1d643dcca04,29,31),(0x7dbab5139b0b148848d0d40,29,60),(0x1b8136b2ce104fd51cac656,31,39),(0x879f909d74dd30ec00b0166,31,51),(0x44af32323ef7f27dd3c7646,31,55),(0x48e56275b9d19d1de781770,31,57),(0xabe9b502aedb21d8d539f2e,32,47),(0x111aaefe4ae827c1a8afa22e,32,53),(0x11142a2328624140597f67a,32,54),(0x1a4bbe9e9aa85bf2625a5698,32,55),(0x4d96cb02f6cd89c99104b2c,33,54),(0x110acfeb3c5eaee8f418fc9c,33,62),(0x531cc19708b511bc5a3f4d6,35,39),(0x177f6cfcf4fbf497b7de2684,35,56),(0x10c67b6d82dba42d6b4cc146,35,58),(0x3d181e9feab742762f7a19,38,39),(0xaaf61c0442798425f72345,38,44),(0x34a05aef48014e567331823,38,47),(0x3ddfd8615feb869afdd5180,38,50),(0xd5f498a366f9047ebf6c4e,38,54),(0x4ed45a8daa1b898dc38727,38,57),(0x312c1c4c29ecdf3c9904bbe,38,58),(0xb9b146205a1279da5cc942,38,62),(0x3ed24b4fb827f439ca81cb1,39,52),(0x29045e58e27542f1b9e4596,39,54),(0x2ed43e0c0a66b4a4282ac3f,39,56),(0x626df745ba6b274935adf38,39,59),(0x3317d6d32582f161755fbe9,39,60),(0x489dbba63ed7c20c3f586a3,39,61),(0x1b5bc99ad1962efab0c72fa,40,53),(0x41cf5d215f58464aa7142b,42,56),(0x1f87b107fc1615a8064e4423,43,54),(0x4a90bf4c958ed07708d4ff7a,44,62),(0x1e19d39bbaf47a8cdf8b008c,45,57),(0x2ae0d6441ac7d31611e526f5,46,46),(0xc8d03e70eb1dbaacd0100cf,46,55),(0xa9dae296d77cfab997e0144e,47,52),(0x339e1efd4799cc59f7dada8,47,54),(0xc188fb4656e7033e2c2d3b0,50,52),(0x1677dfc2e2c078a08687f20d,51,52),(0x2365275c02aa4847a609be62,51,56),(0x1fa341dd6fad5d9e4f2a9f64,52,54),(0x2fd6c466d0c340dc309b3242,52,57),(0x110929d17b416a436ebe7d67,52,58),(0x6d9cfc4152b0efb58fdde79b,52,62),(0xd552542ea4cea4a542b0928,53,62),(0x22f5aecca851c109ce729e5e,54,57),(0x174e69063b331cd84ecd88c3,55,59),(0x444141ab289a17593c3e275e,55,60),(0x41f92c551a90467fc76ece23,58,61),(0xe4499fb36c855b5e58659a7,62,62)]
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
theorem conclusion : AffineWireTree.Solves t941 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N941

namespace W113Vega13.C00.N942
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t942
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t942.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x225a430a955b6c7cbb325a,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c02013b01380133020608]⟩,⟨2,0x52a8c2647b439fe6380a6,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013b020704]⟩,⟨2,0x2c46ae15ec2935e078b0ec,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c02013c0137013106]⟩,⟨2,0x2ad54a8c4e5eae0cb92092,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12f02013d020704]⟩,⟨2,0x47e91943de41166daa98e0,0x1001010210001,[.raw 2 0x1f77dfd 21 0x13102193c4b3a19394b2e022a032764230a1e7d11]⟩,⟨2,0x3a5a518251542668eb4be0,0x110101021110,[.raw 2 0x35ddf57 27 0x53c05393736053546340f2e02261021021f161d040d7d17013102]⟩,⟨2,0x16d76211c6b155f181a382,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802013002]⟩,⟨2,0x14c0a1d483e55a654e7ea,0x1000110121100,[.raw 2 0x1fd775f 23 0x53605350533052f052c021f02190418020d0f13013b02]⟩,⟨2,0x12f8d54b4c10148f598bee,0x111001020011,[.raw 2 0x357dff5 23 0x13b02053605350533052f052c021f02190418020d0f13]⟩,⟨2,0x6818ff953254190dab708,0x1200110101100,[.raw 2 0x1fd775f 8 0x133020c04013b02]⟩,⟨2,0x5eaab50b87a9585d87ba8,0x211001010011,[.raw 2 0x3d7ddf5 8 0x13b020133020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t942.length) := [(0x4a6857f2e5fc67e35616fe,6,39),(0x37b88f872fc87dc1891dc,6,40),(0xcb73a7ee2832ef7faba938,13,35),(0x126af399d72c4dd1345ff8,13,46),(0x98e4d28dabf8f21fb6b04,13,47),(0xf201fb8bb036b5871fe6,13,51),(0x5f96e2e00c397895e6febc,13,58),(0x66d1a3afc4cb9e8e8bf986,13,61),(0x3f19ec027638c56db3bf04,14,47),(0x278d16593a8b630c9c29e,14,55),(0x1f5734e52fc6514feff76e,14,61),(0x32a8f07dba90ca54c2e80a,15,47),(0x2b3c4fa9c1185c983a96be,15,61),(0xaebb0022465d85c359c7b0,16,35),(0x108a0aeafdd75184f6e6dc,16,46),(0x11a2cf534604563a739892,17,46),(0x3fa618baf9e939198f4e9c,17,47),(0x158fdebaa9063b231d3174,20,32),(0x34afa454ac3709b207e49c,20,35),(0x67537d4d81d3069cbc9846,20,46),(0x40afa052b96979d81836e,20,51),(0xd1ec0de65eea8271e9b20,21,24),(0x28ad1faaac186dac695edc,21,29),(0x6a52314fd8b7c03ff5820,22,45),(0x3b3e749915cb17b2b5e91a,22,56),(0x11675d23b64184919ab414e,23,49),(0xc9e2e1eb5233cf487735e,23,51),(0x3105d54cc5c10e866ac0c4,23,53),(0x715b951a26bfc25fadc2b0,24,51),(0x16b4a4e870564a5a4f6988,25,29),(0x6a359f50a76114ad25234,25,39),(0x1f31bad00dc3ff4fc78ce,25,40),(0x1169d6609260c79d450a10,25,55),(0x54f863243e15ab74e57d90,26,47),(0x614e445d8d6142c61d6afc,26,51),(0xeed1a7bd2c613fb0c6c8f4,26,61),(0x54abd8e16af043fb96b716,27,51),(0x26cb80fe107604fd005e7a,27,55),(0x89bdfa903a31ecf7e6398,29,29),(0x6ea37cafdb630062d7a34,29,30),(0x7956bd3e499b923212fb4,29,31),(0x5300061bf7598aaad9a058,29,46),(0x8b33c76fc13123e31724c,29,59),(0x6a676abb541433a1252198,29,60),(0x4b5c2133db153da8a435b2,31,51),(0xc4cea5801707fc490aeda8,31,56),(0x47c649ed73eb39add28788,32,54),(0x7cf106e0a5f4ddb480d414,32,55),(0x84340591e818bf3371d9ee,32,58),(0xd120f087d9bf397ea9c7a,32,61),(0x23ce98750b5006a969b742,33,46),(0x7be1f04580d6c2494898,33,47),(0x2703c598471c268114c56a,34,52),(0x10d52788d40bf9b78e9eab,38,46),(0xd4c79481aba9d082cd027,38,47),(0xaed935d7c310183c1f956,38,51),(0x79ceb6ae0a867a091866b,38,55),(0x2035d9c6b5684cf11026ea,38,61),(0x2b83e9940ef9270f5daf,39,39),(0x8a4e12cda9eeec65a3018,39,46),(0x1c96374d13ecb60a966165,39,51),(0x119e05e002208f0a33178c,39,52),(0xab80599ff5187abc4b879,39,54),(0x16d9584eb06bf5005374b7,39,56),(0x199bc2cf358f478730aa1d,39,59),(0x21a04febf7b59846a3b31,39,60),(0xa2090c639c3ffe7b4d933,40,51),(0x30b0387845c972c26604b,41,51),(0x2945d936e7ca1082e710d,42,56),(0x501af48d82b98202f3a3bf,43,58),(0x1f8b734cc4d8186352a06b,45,45),(0x23961021830b5dc95d0886,45,50),(0x75c39c0c4dc1aa5ae291bd,45,61),(0x809777b441499697f399f7,47,52),(0x1311c76f4afc31e3d71cb3,47,57),(0x10f8ba8b55b905fb5847899,50,52),(0x92d11012ae18c8e2d8a556,52,54),(0x7edc96b33f7b97c57b28c1,52,55),(0xdd736ca7dccd471ab7dc22,54,57),(0x25f508a9b55451aa38814b,55,59),(0xb8a14a76e498b87f6be970,58,59)]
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
theorem conclusion : AffineWireTree.Solves t942 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N942

namespace W113Vega13.C00.N943
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t943
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t943.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xbc41786,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c02013b01380133020608]⟩,⟨2,0x7a147ec,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201380137013006]⟩,⟨2,0x131213d3,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802013002]⟩,⟨2,0x15536cb,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013802]⟩,⟨2,0x26c14c4,0x110101021110,[.raw 2 0x35ddf57 30 0x53b0539053805360a355f34552e03271621021f021d1e0d01a519013102]⟩,⟨2,0x8af2cfe,0x1001010120001,[.raw 2 0x1f777fd 30 0x13102053b0539053805360a355f34552e03271621021f021d1e0d01a519]⟩,⟨2,0x4466d0d,0x1000110121100,[.raw 2 0x1fd775f 21 0x53c05360534052f021f04180217020f1411013b02]⟩,⟨2,0x68571e,0x111001021011,[.raw 2 0x357df75 34 0x13b02030402933c4b384b37643402ac2f192e02270326321e281b5a181e0d03db19]⟩,⟨2,0x4041a02,0x111001020011,[.raw 2 0x357dff5 21 0x13b02053c05360534052f021f04180217020f1411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t943.length) := [(0x618bd,0,0),(0xc2b62,0,1),(0xc2d37,0,2),(0xc2c7c,0,3),(0xc25f8,0,4),(0xc2596,0,5),(0xc2c39,0,6),(0xc307a,0,7),(0xc2936,0,8),(0xc23f1,0,9),(0xc2c68,0,10),(0xc2fe8,0,11),(0xc2b2e,0,12),(0x174cab7,0,39),(0x61695,1,1),(0xc2cdb,1,2),(0xc2e22,1,3),(0xc2b7a,1,4),(0xc28f6,1,5),(0xc2bb5,1,6),(0xc2a90,1,7),(0xc27ae,1,8),(0xc2d05,1,9),(0xc2716,1,10),(0xc2b46,1,11),(0xc2ff4,1,12),(0x61197,2,2),(0xc2d1d,2,3),(0xc2c6b,2,4),(0xc2c4d,2,5),(0xc2b60,2,6),(0xc2d41,2,7),(0xc3021,2,8),(0xc3000,2,9),(0xc2955,2,10),(0xc29cd,2,11),(0xc2757,2,12),(0x335cfd2,2,39),(0xfa3ef03,2,60),(0x61638,3,3),(0xc29fa,3,4),(0xc2974,3,5),(0xc2a52,3,6),(0xc2cd3,3,7),(0xc2880,3,8),(0xc2792,3,9),(0xc2c53,3,10),(0xc2b56,3,11),(0xc2afb,3,12),(0xf5da3111,3,22),(0x365c167,3,24),(0x10a0c331,3,25),(0x16ddffc95,3,35),(0x205cc00,3,39),(0xed1b42e1,3,44),(0x214ed9a6,3,47),(0x2014457a,3,49),(0x82931ebd,3,51),(0xb3e6335d,3,56),(0x1de9fca3,3,60),(0x616ab,4,4),(0xc2e66,4,5),(0xc29ab,4,6),(0xc281e,4,7),(0xc2b8e,4,8),(0xc2fe7,4,9),(0xc2b90,4,10),(0xc272e,4,11),(0xc2b9e,4,12),(0x6172e,5,5),(0xc2bcb,5,6),(0xc254c,5,7),(0xc2988,5,8),(0xc2d43,5,9),(0xc2b82,5,10),(0xc29e2,5,11),(0xc2d10,5,12),(0x61403,6,6),(0xc2e8b,6,7),(0xc2df9,6,8),(0xc2b34,6,9),(0xc2cc5,6,10),(0xc28b3,6,11),(0xc2837,6,12),(0x8eba98a,6,39),(0x1495694a,6,51),(0x325eb894,6,54),(0xf4610d2c,6,56),(0xb7587655,6,58),(0x6164c,7,7),(0xc2644,7,8),(0xc231d,7,9),(0xc2a9a,7,10),(0xc3228,7,11),(0xc2df6,7,12),(0x61306,8,8),(0xc269d,8,9),(0xc2a46,8,10),(0xc2fbe,8,11),(0xc305c,8,12),(0x61678,9,9),(0xc2851,9,10),(0xc2953,9,11),(0xc2fed,9,12),(0x63549fb,9,39),(0x61747,10,10),(0xc2d0c,10,11),(0xc29c8,10,12),(0x61540,11,11),(0xc268a,11,12),(0x61381,12,12),(0x1f77193f,14,54),(0x234b2e0e,18,60),(0x3e05756a,22,29),(0x4ca53a2,22,46),(0xca031b1,22,53),(0x9ca605b,22,56),(0x3c48d147,22,60),(0x98921ca,23,60),(0xf80d74,24,50),(0x987bbe5,24,60),(0x54e9866,25,44),(0x620041b,25,58),(0x37135fd,26,39),(0x3c3466b6,26,60),(0x88c1cb,27,39),(0x8472c83,28,60),(0x2487bde,29,46),(0x916f4e,32,54),(0x191ce624,35,39),(0x652e8fc9,35,46),(0x13d872bfc,35,56),(0xcedf1ad5,35,60),(0x354b3c,38,54),(0x349182a,38,58),(0x13e5616,39,46),(0x5d05fa9,39,51),(0x3f00218,39,56),(0x2aaa121,39,58),(0x27429370,43,60),(0x942c75f,44,51),(0x2fb0cc7e,44,56),(0x7b6925c,45,54),(0xdb9c5f1,45,60),(0x14199c72,46,51),(0x349ecbc,46,54),(0x18e036b5,46,55),(0x2587f829,46,56),(0x1da07df2,47,52),(0x40bf45a6,47,54),(0x219be0fb,47,59),(0x163278ad,49,60),(0xbbf3e0f5,50,52),(0x70848f1d,51,56),(0x78b02e6,51,57),(0x80303133,51,58),(0x409ce7,51,60),(0x59c09362,52,54),(0x1ee74222,52,57),(0x21d8706b,52,58),(0x42d27bc8,53,54),(0x1086b6a2,54,57),(0x930de56,55,55),(0x6c6e1a77,56,56),(0x3a9f0fb7,56,57),(0xfe4d1401,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(72585,![5,11,3,0,-8,-14,2,5,7,24,-40,5,23]),(0x4ac290,![2,-9,-40,0,19,4,29,-19,7,3,-10,20,-8]),(0x559f4,![5,17,-36,0,2,19,-21,23,40,28,8,-27,-39]),(0x4790b,![37,-24,-6,-5,-31,-19,10,34,19,-40,16,29,-21]),(0xb1fb6,![17,-12,-12,-5,-16,3,-5,34,40,-7,17,-13,-37]),(0x210ac5,![10,-13,-18,22,-7,-6,5,10,15,40,-28,1,18]),(0x5915a,![40,31,16,36,-26,-37,-5,38,-29,-29,-3,11,12])]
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
theorem conclusion : AffineWireTree.Solves t943 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N943

namespace W113Vega13.C00.N946
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t946
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t946.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x34d31eddeef4e14f93518e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x36b739f9eb72b9f01c7382,0x1000120101100,[.raw 2 0x1fdf75f 19 0x13b02053a05390a23021f021d020e040d0a0f]⟩,⟨2,0x4bd2cfd11fb2297c0a49ac,0x100111200,[.raw 2 0x3fdf57f 22 0x13a02022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x4150bd6a7ddbeff41cfc8,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013802]⟩,⟨2,0x352fde2a655b8cae1e32dc,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13b02012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x100db508d0c4bfb435e53c,0x101101211000,[.raw 2 0x375dd7f 17 0x13002013801370136012f02230200020d]⟩,⟨2,0x2052c13143b077a8992162,0x1001010120110,[.raw 2 0x1f777d7 29 0x19392d382834053314311e2f01274623021d0219080d0a013219013502]⟩,⟨2,0x1bb28c6d244d6ada195ca2,0x1010010201110,[.raw 2 0x1df7f57 23 0x13602053b053a053305310a23061d0212020e0a060a13]⟩,⟨2,0x81707693600ca8b9466d4,0x110101021001,[.raw 2 0x35ddf7d 29 0x1350219392d382834053314311e2f01274623021d0219080d0a013219]⟩,⟨2,0x5a00488bd96f9f6d1eb5f2,0x200111100,[.raw 2 0x3fff55f 24 0x13a024b3b4b38193702290327141f1e1d1e121e0d019613]⟩,⟨2,0xe7199f9257d691dfac03a,0x100101111200,[.raw 2 0x37dd57f 19 0x53a05340533042002190212020e0f0f013802]⟩,⟨2,0x2341e51150b3eb43a5058a,0x1001010120001,[.raw 2 0x1f777fd 25 0x131020538053605352334192e012708210220021d0a0d3c15]⟩,⟨2,0x4ef64f231377cf7aac21a,0x110101021110,[.raw 2 0x35ddf57 25 0x538053605352334192e012708210220021d0a0d3c15013102]⟩,⟨2,0x1ba6d2faf57b8690510384,0x101101210001,[.raw 2 0x375ddfd 23 0x53b053a053305310a23061d0212020e0a060a13013602]⟩,⟨2,0x27c9982c9dfa9ed1971954,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802013002]⟩,⟨2,0x19d4dd8ff4ab1cdb9c063c,0x1010210000111,[.raw 2 0x1df7fd5 8 0x138022404013002]⟩,⟨2,0x67d7aad007fb6b6ff7272,0x10210000111,[.raw 2 0x3df7fd5 12 0x13a01380137060130020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t946.length) := [(0x45c4510b5a0253986357dc,3,38),(0x1e675ff3f97752b7fd8226,3,40),(0x1040c43845df0e0cc4716a,3,41),(0xd47875ee3c979e6d7a1d4,13,22),(0xc54746411cf7094822188,13,25),(0x56050abfe4797e9b55530,13,39),(0xf3895883f40bf6aaf285a,13,51),(0x325c39283b337f87f8dc24,14,14),(0x17daf5d8acd16b59896f44,14,18),(0x1d693ad414502aaf0e8fd4,14,22),(0x12a3e7b871fc2f23f08130,14,39),(0x1b86b2211409ab2462040,14,42),(0x203e50a611a8c716ac981e,14,55),(0x30238a3778cc95b0b3de54,16,26),(0x142714376f1bb8a5b010e8,16,31),(0x15785e6faf9f6db2be38a2,16,52),(0x89775e268f596f78f833d2,16,54),(0x3b76832ce52d71e4c88c8,17,18),(0x87a9589d4c83b1a7a2e90,17,59),(0x2c6154e9337f0c0f4066c4,18,18),(0x8f7d4134a7916a8daa09c,18,31),(0x4030390a6b9baf2c9d48f6,18,51),(0x6b897cfef573a582e86a46,18,52),(0x3ec972fe955a5846d9168,19,31),(0x33cd27b9c60a0dcef31432,19,52),(0x346911a8356eb9dd712a68,20,54),(0xce76154dfb8eb03fe44d88,20,58),(0x206c83f81ff65ff244232c,21,29),(0x38cc5a02e3beedd2913d94,22,22),(0x3a19783b76675c66fd3d18,22,31),(0x262ff10c578c23d12885d0,22,56),(0x86d2a83cc2c8594465bb68,23,35),(0x2134c0a01f7735ddea03ac,24,25),(0x2f5b4d8f794bbfc50dfdd4,25,26),(0x2da57942a70776b7d49fc,25,39),(0x70eba314c8631aacbb88,25,41),(0x2f4ff946c6bd69f296a88,25,42),(0x9b19c4aec747fbad059f2,26,52),(0x7788b85994448ce1aa9656,26,54),(0x29e71d00c0fd1283bdfbb4,27,35),(0x59041b849ebe54d7421450,28,29),(0x651aafd59f3d420067ff60,29,32),(0xc67934d524baf80fea48,29,38),(0xcdcec6d4e9ddded0eec78,29,39),(0x4ede31e8f07890ab869f1a,29,46),(0x18a57965ead85405e0a4fc,29,57),(0x677e71aeee18042131024,31,33),(0x4b3d1a590558531e7a02e,31,42),(0xdce867fd5d6618e651eb2,31,43),(0x162de518feba5e0e7d4058,32,53),(0x9d988a6078531a1de75d0,32,58),(0x5e9597d673719e6a53f3c2,32,59),(0x762fed3e2cb71664368ce4,33,54),(0x2ccd0392fc254a517c56a8,33,58),(0x54528086f7d96c1a97aeea,35,38),(0x1fdcd78e365b3662e018ac,35,41),(0x1b6b9e3d37d62e7f33c8,38,39),(0x9f4c643a92093132fb480,38,55),(0x50b147867b2a671fc1b19,38,58),(0x225c6e138a5a443513a4fd,38,59),(0xab4b4bf49827d03384bb,39,39),(0x6eb24d9ae04b2cf1fa8e0,39,47),(0x10ab5b52c322e976bd10,39,49),(0x4fae344f215123a778c71,39,56),(0x43b39f4ccc592330663ad,39,57),(0x27873bd1424e09aa4e6349,39,58),(0x26ef52e86b9da20ba4d,40,48),(0x82a365bf7478aa222b0de,40,49),(0x257b2352b09c0732fb0fd,40,51),(0x9f4ab2af7a03d69ff3c7e,41,56),(0x16b14a79fcc0c7513e35c,41,57),(0x606f276ad2c1624e6e9af,42,58),(0x1698b60087a9e749d7f7b3,42,59),(0x15920c818badee1d54ac66,57,57)]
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
theorem conclusion : AffineWireTree.Solves t946 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N946

namespace W113Vega13.C00.N947
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t947
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t947.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x229af,0x1000110121100,[.raw 2 0x1fd775f 23 0x53a05360533052f052c021f02180217040d0f13013b02]⟩,⟨2,57604,0x100121100,[.raw 2 0x3fdf75f 22 0x13a02012a01290128012701261421141a460d01af11]⟩,⟨2,76027,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x1bc9a,0x120101011001,[.raw 2 0x37ddd7d 23 0x135020f3b0f39193805370a36142f01271e23020e2313]⟩,⟨2,0x398e5,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013802]⟩,⟨2,0x38297,0x1021010100110,[.raw 2 0x1f777d7 23 0xf3b0f39193805370a36142f01271e23020e2313013502]⟩,⟨2,0x2367c,0x110101021110,[.raw 2 0x35ddf57 25 0x538053605352334192e012708210220021d0a0d3c15013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t947.length) := [(2405,0,0),(5291,0,1),(4496,0,2),(5292,0,3),(5934,0,4),(5437,0,5),(4947,0,6),(5272,0,7),(5389,0,8),(5329,0,9),(5538,0,10),(5715,0,11),(5317,0,12),(2695,1,1),(5253,1,2),(5254,1,3),(5313,1,4),(5296,1,5),(5288,1,6),(5299,1,7),(5250,1,8),(5378,1,9),(5311,1,10),(5350,1,11),(5304,1,12),(22855,1,39),(2049,2,2),(5338,2,3),(6078,2,4),(5423,2,5),(4809,2,6),(5356,2,7),(5495,2,8),(5371,2,9),(5858,2,10),(6127,2,11),(5366,2,12),(2677,3,3),(5252,3,4),(5331,3,5),(5301,3,6),(5304,3,7),(5324,3,8),(5335,3,9),(5281,3,10),(5316,3,11),(5326,3,12),(0x2de006,3,13),(0x18bbd,3,16),(1391,3,29),(0x2814b6,3,47),(0x2cdf65,3,51),(0xb6ca4,3,54),(0x1b4767,3,59),(2443,4,4),(5209,4,5),(5635,4,6),(5248,4,7),(5187,4,8),(5181,4,9),(4910,4,10),(4711,4,11),(5211,4,12),(2680,5,5),(5318,5,6),(5291,5,7),(5224,5,8),(5456,5,9),(5079,5,10),(5206,5,11),(5310,5,12),(2525,6,6),(5337,6,7),(5414,6,8),(5282,6,9),(5573,6,10),(5674,6,11),(5316,6,12),(0x53cc14,6,47),(0x531e0,6,50),(89913,6,56),(2652,7,7),(5303,7,8),(5321,7,9),(5322,7,10),(5305,7,11),(5319,7,12),(2676,8,8),(5176,8,9),(5349,8,10),(5230,8,11),(5294,8,12),(2797,9,9),(5003,9,10),(5282,9,11),(5326,9,12),(2724,10,10),(5021,10,11),(5279,10,12),(2438,11,11),(5274,11,12),(0xcad38,11,52),(0x12cf34,12,12),(0x129b9f,12,13),(0x6dd2e,12,14),(0x27cbbf,12,35),(0x40d270,12,43),(0xa7007,12,49),(0x1e357,12,52),(0x40387b,12,59),(21186,13,39),(0x3c979,13,51),(0x28c20,13,52),(0x7e2b0,13,55),(3920,14,39),(0x63e9a,14,47),(93171,14,50),(86666,14,51),(0x67dfb,14,54),(0x1183ca,14,55),(82243,15,51),(24593,16,52),(0x1207fb,16,58),(0x20192,17,51),(0x33ceb,18,54),(0x6308e,18,57),(9802,19,39),(41817,20,39),(3152,21,39),(0x2685e,23,47),(0x6ff0e,23,51),(86280,23,54),(75487,24,51),(38,25,39),(0x98726,25,47),(0x5fadd,25,56),(0x8e970,25,57),(1149,29,39),(0x23ad7,29,52),(0x5afab,29,53),(0x121e5c,29,58),(0x692ed,31,54),(4332,33,39),(0x1049d3,35,55),(0x1a1f96,35,56),(0xd3d55,35,57),(4987,36,39),(23812,38,51),(22635,38,55),(4505,39,47),(22379,39,56),(7461,40,55),(0xd78fd,44,47),(0x11e4c8,44,51),(98590,45,54),(0x1f8fc1,45,58),(0xda697,47,56),(40675,48,52),(0x906f9,51,51),(0x6daa2,51,52),(36142,51,53),(0x81e0d,52,52),(0x1473e8,52,53),(0x14772c,53,55),(0xe8e1f,53,57),(0xc8dfb,53,58),(0x9fbe1,54,56),(0x23e71e,54,58),(0x53856,55,55),(0x32dcc,57,58),(85871,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(683,![27,2,40,-2,-27,-6,18,-1,-6,-3,-15,-26,-2]),(617,![1,9,-6,2,1,22,-9,-2,-16,40,-40,2,2]),(0x2a2cc,![1,-2,0,4,0,0,-1,1,-1,0,1,-1,4])]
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
theorem conclusion : AffineWireTree.Solves t947 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N947

namespace W113Vega13.C00.N951
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t951
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t951.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4e4a0dad1cecb8c1038,0x110020000111,[.raw 2 0x35fffd5 12 0x13c02013b023a0139012c08]⟩,⟨2,0xde042582d7705d9f788,0x110010000112,[.raw 2 0x35f7fd7 10 0x13c02013b013a013206]⟩,⟨2,0x1f0db2f14081dc1e9f50,0x210010000111,[.raw 2 0x3df7fd5 10 0x13c02013a0130012c06]⟩,⟨2,0x315b80b2e7c4e1b76490,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020a3c0a3b0a3905300a23021f041d0216020e0a0d1915]⟩,⟨2,0x836e33798cfc0e4f890,0x201101111000,[.raw 2 0x3f5d57f 10 0x13002013c013a012c06]⟩,⟨2,0x16d655ac7da9d8691e20,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13c013a012c06013002]⟩,⟨2,0x1097f3e1a40476d68de0,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013802]⟩,⟨2,0x641833ec44599cb97e0,0x1201101110000,[.raw 2 0x1f5d5ff 12 0x13a0130012f06013c020304]⟩,⟨2,0x246fc0b2a25018a12e0,0x110101021001,[.raw 2 0x35ddf7d 29 0x13502053c14391e381e340f31192f01273223021d021a0219060d2819]⟩,⟨2,0xb54c55a2c87349baf20,0x110101021110,[.raw 2 0x35ddf57 21 0x5381e36053523340126082102200c1d3c11013102]⟩,⟨2,0x16cb1aac08f54788e760,0x1001010120110,[.raw 2 0x1f777d7 29 0x53c14391e381e340f31192f01273223021d021a0219060d2819013502]⟩,⟨2,0x11dbf6c594bdaf02e710,0x210010001111,[.raw 2 0x3df7f55 12 0x13c020304013a0130012f06]⟩,⟨2,0xd36c513e6de1f039b38,0x1001101111002,[.raw 2 0x1f5d57f 10 0x13b013a013206013c02]⟩,⟨2,0x436f13ea464761fd1c0,0x1001010121001,[.raw 2 0x1f7777d 30 0x131020304643c643b4b3619354b34642f03270226461d0a0e1e0d01c817]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t951.length) := [(0x9052d008f0b9a6088c90,1,13),(0x55721ead3ac3b7905080,3,61),(0x1d97290ca514bbb207c8,13,52),(0xf32c3ef09edf099f4d0,13,55),(0xa81102617efcfadc3a,14,54),(0x83f151331bf3c899ada,15,54),(0x797a4371719e4cbb580,17,29),(0x38d32e5b9ecf217c0338,20,47),(0x3af846154595cf02eae8,20,60),(0x6697abe14c358cb41d8,21,47),(0x30be3a956bb2440b0b0,21,54),(0x15cdc2b51e6b10034d92,22,54),(0x7ec65e77ab82f3413128,22,57),(0x5cea0b3aa51e99785070,22,61),(0x105b4026a2756ec6e82a,24,54),(0x164a9216ce13a77d6120,25,25),(0x1070eb5039d737a35700,25,29),(0x8b192bf718de5b0d68c0,25,56),(0x3a3e3afc8ecada1fe328,25,57),(0x25072951e23cd47d7590,25,60),(0x254c5fbe19b3c14e0020,26,29),(0x539698832e2eae4ba6e8,26,47),(0x8c780059ccc31a3617b8,26,54),(0x7d7c1579b62c9aa0ea0,26,57),(0x26ed884dfd8ee17787f8,26,60),(0x2653e359733ec88926d8,27,47),(0x682df1c92f97dcae3e82,27,54),(0x25699cb12b5c2ac79b18,27,57),(0x4ceb6648a530ca86cae0,28,29),(0x28df0ba7b79a4930fee8,28,57),(0x91bf50287260d2fea0,29,30),(0x5ca51d67528bf147080,29,32),(0x167b75a77e29cbf720,29,38),(0x5dd6be63235bd4eb1e8,29,39),(0x82a4675ab2243e1f38,29,42),(0x2d9110b62454805e5690,29,48),(0x1de6055bbc9313e376b0,29,59),(0x9b46ff9363ae9b45678,30,57),(0x587b40d94e1606bd9270,31,57),(0x1b054c442b1b55de1308,32,47),(0x19b708436f61ab17ec68,33,47),(0x6863aa753f20fad90f8a,33,54),(0x296cb1b780409bc35b30,35,39),(0x139dacff6b5cebb6977a8,35,44),(0x75f4d5a643743c979390,35,50),(0x3e95fada52db52ccb5d0,35,53),(0xee24cf4958dd31daa988,35,61),(0x5719158a8ead7f4068f,38,54),(0x654fe99dd6d35b6c88,39,39),(0x68c349d04ca181565e4,39,43),(0x248c6123f3d2e469998,39,47),(0x205bcadd3d99baeadac,39,50),(0xf3dd4e1a588c40c6458,39,52),(0x19f3a035c0bc2d3d5350,39,56),(0x136002f508216f49ec98,39,59),(0x1d89d106e10ebf05fb8,39,60),(0xbffbb979265697ffbe1,40,54),(0xc2b7471dee37addc34,42,57),(0x8eeac966aca4330bc38,43,43),(0xc366cb02c8f529a6218,43,44),(0x195abf3261e750af75b3,45,54),(0x43de193b98232e50fb8,46,61),(0x9ba25426dd6917d64860,47,52),(0xbd5a1e754506fe638878,47,59),(0xda9b545486de313c8358,48,50),(0x8d976188d02c8d9cd440,48,61),(0xc4cbbc7402d03ec81e50,50,61),(0x7ccb93c8aea44f780388,52,52),(0x58c0660d607866bac43c,52,60),(0x3144771ac8296b259590,53,53),(0x316a2c21359fe10d1f48,53,55),(0x6a80a456ca0bdd1c369b,54,56),(0xa9236ce27a859b8740d0,55,55),(0x4eb0d5e9a4f62a48ef98,55,56),(0x7ed1e4bdc066f6475520,55,59),(0x4b03fae6e92abafb9cb8,57,57),(0xb1c1ea937265fee66d38,57,59),(0x57b0457016be9901564,60,60)]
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
theorem conclusion : AffineWireTree.Solves t951 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N951

namespace W113Vega13.C00.N952
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t952
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t952.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x23e4c74eea50b288882c7a,0x110010000112,[.raw 2 0x35f7fd7 10 0x13c02013b013a013206]⟩,⟨2,0x274a74a3e259cab5903f1c,0x110020000111,[.raw 2 0x35fffd5 12 0x13c02013b023a0139012c08]⟩,⟨2,0x1605f682b3e881a05912b4,0x210010000111,[.raw 2 0x3df7fd5 10 0x13c02013a0130012c06]⟩,⟨2,0x9eb0bed09aa7fc74cf624,0x100100111200,[.raw 2 0x37df57f 10 0x12b02013b013a013806]⟩,⟨2,0x1543d65b595fc1c733a456,0x100100110200,[.raw 2 0x37df5ff 16 0x13c0130012f06013b013a0138020308]⟩,⟨2,0x408309c870cfd77990ac0,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013802]⟩,⟨2,0x2dfc961f9c60cae2ce52cc,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013a02]⟩,⟨2,0x289129d3a6b1a5a54b008c,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013a02]⟩,⟨2,0xb62242fde27d8f699071e,0x1100100110200,[.raw 2 0x17df5ff 16 0x13a012f012b06013d013b013a020308]⟩,⟨2,0x4dbfc6703900b09fa3d90,0x201101111000,[.raw 2 0x3f5d57f 10 0x13002013c013a012c06]⟩,⟨2,0xf3ca57a1fbecd0ce0b2f8,0x1000200110100,[.raw 2 0x1fff5df 25 0x12f02053d2d3a2d39053701271a1f121d08160a123c035f15]⟩,⟨2,0x14a4fc0ca82bbfc467d850,0x120101011001,[.raw 2 0x37ddd7d 25 0x135020f3d0a3605310f2f01271423041d02180216040d1e15]⟩,⟨2,0xe48fedb4a8779569c7f20,0x1201101110000,[.raw 2 0x1f5d5ff 12 0x13a0130012f06013c020304]⟩,⟨2,0x5a32c326ad939891db3c6,0x110201011001,[.raw 2 0x35fdd7d 29 0x135020a3d0f3c0a392838053714341e331e32282f0327081d12194119]⟩,⟨2,0x816897c84e1f5d2a72364,0x110101020110,[.raw 2 0x35ddfd7 33 0x143d0a3c0a3b0a370f3605352334282f01270c200e1d020e0e0d461b0131020304]⟩,⟨2,0x14b2b0cac4572f88a90f90,0x1001010120110,[.raw 2 0x1f777d7 27 0xf3d0539053614341431142f01271423021d041a060d1e17013502]⟩,⟨2,0x27120075e8107a273c7366,0x1001010120001,[.raw 2 0x1f777fd 21 0x1310205381e36053523340126082102200c1d3c11]⟩,⟨2,0x3e1f47d664d1ec0fa07f0,0x121101010001,[.raw 2 0x375ddfd 14 0x13d013a01350130012f0a013602]⟩,⟨2,0xf6ddfd8d6bf7beac02bb4,0x101101210001,[.raw 2 0x375ddfd 27 0x53d053b0537053305310530052f0a23041d0412020e0f17013602]⟩,⟨2,0x26031938845320036eabde,0x1020010101110,[.raw 2 0x1ff7757 14 0x13602013d013a01350130012f0a]⟩,⟨2,0x205a0d28f32abbe607259a,0x1010010201110,[.raw 2 0x1df7f57 27 0x13602053d053b0537053305310530052f0a23041d0412020e0f17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t952.length) := [(0xf78d0714ee63f1aa1f948,3,38),(0x5263ab8944114e3369750,3,39),(0x12eaa1f5304b67a2546ba8,3,40),(0x56e8fbb7add5d35dded6c,3,41),(0x1a51ae30ec5aef6ce79530,13,19),(0x59f905ae4ec37784b248,13,39),(0x26b2280b57e2b57c9bcf3a,13,58),(0xd4e00d61265143652a2aa,14,39),(0x90baf16ddf456f19384a16,14,60),(0x17e845ecadafc07862c168,15,54),(0x85254e897f8b0507a42c18,16,44),(0x871b12a0a05cef1abadda6,16,52),(0x1210a4e010d44838f96a2a,16,54),(0x3fb2cffb26ab64d57c542,17,39),(0xfdebcbd268c29c7e3036c,18,18),(0x2d33416c7428b695d5e9c6,19,47),(0x266fc992ac5bd809633ce8,19,52),(0xb4f3f2ac0819c9ecc706d0,20,54),(0x335e9684693fbdca4e06d2,21,55),(0x1c42decd2f622c1f678b4,22,39),(0x3e94c19a42f094df2fe76c,23,25),(0x2a55d39580df125a73fea,23,54),(0x31f4764567b6a76bbec66c,23,57),(0x291555d267f84ff135cfc,25,25),(0x5dc6a18758dca6afead052,25,47),(0x72a87d2fe612558ebedc4c,25,56),(0x1acf835105dcbf40bc00a2,26,60),(0x115f3ecec6e581aa6bb88,28,51),(0x3aa254fa4919492439a872,28,53),(0x85f0bef9c00a6604bd8bc,28,57),(0x1c8978fd31cf783c80afa8,29,29),(0x2936e2a2b702e304db760,29,38),(0x353cf1a8742130bfea0b8,29,39),(0x4c70640e2bd40219711e3a,29,52),(0x27d2d0e2af180d715d4960,29,53),(0x5563954cf16a008fc434d0,30,47),(0xced41a8a818ba01d5d2d8,30,57),(0x2f9573948acbd9c1d4fa30,30,61),(0x2f67dbcc472dd53bb6daf4,31,55),(0x19f1264e13591cec2ba9f4,31,60),(0x17a853da6f6a1d1a7cb484,31,61),(0x3171d1514dcdcf234217e6,32,47),(0x19c8ac3460a99683a4f362,32,51),(0x1753e452845c35e2c4988,32,59),(0xd24e2d32bdf3d1a9c4b1e,35,38),(0x10174c753f33590e864b2a,35,39),(0xe7ae3923ecfec3751da39,38,50),(0xe3aa53deb7d84924c526,38,51),(0xa68b5fff5bb9c5fab7d38,38,55),(0xd1e402d4ad95fcdafce6,39,52),(0x21c37783f55b93731d91,39,54),(0x165e6e6c1fc98b5891980a,39,56),(0x2487bc3a713b89fcb732bd,39,59),(0x777084f237fd5d90e6cd0,39,61),(0x2d409ea0de9ecc79404d2,40,54),(0x5ea91f52e6af2da82d628,40,55),(0x38ce0fff77553508a511b,40,59),(0x222c0d6887b00ab5a7b87,40,61),(0x353ebb93c42313f9c19,41,44),(0x87596759e01145024f2ab,41,52),(0x108f6f9934d8b9208dc4f5,41,54),(0x66f5eac8db16af1e4560d,41,57),(0x79f391333cf776a2d91fa,42,47),(0x38aa976b5d3b8391e2958,42,51),(0x103ccc6225bc7fe45d6e6d,42,57),(0x9e116f2aa0f039c9b0d2d5,46,57),(0xf710c0c5595d56a181785,46,59),(0x7200f82073b53474fb6eb0,55,61),(0x89ceb18315b4abfb6ac35a,57,57),(0x137f86495d417f0c2b1556,57,59),(0x53f4a2763a65c43066a954,59,59)]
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
theorem conclusion : AffineWireTree.Solves t952 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N952

namespace W113Vega13.C00.N954
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t954
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t954.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x13f016d325dd2e0dfbfd902,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013a02]⟩,⟨2,0x5200fb069f4dc130556cff2,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013a02]⟩,⟨2,0x18f48b0a93f503b35606d84,0x110101012001,[.raw 2 0x35dddfd 6 0x13502013d02]⟩,⟨2,0x34d54373b3f597716985d1c,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013802]⟩,⟨2,0x45f1ae58f7bcdfa8d1d50a,0x110101021001,[.raw 2 0x35ddf7d 29 0x13502233d1e391e381934322f052b4623021e021d061b0219120d4119]⟩,⟨2,0x4d7c55aba32e997073ba10,0x1001201111000,[.raw 2 0x1f7d57f 10 0x13c0201380137012b06]⟩,⟨2,0x77625fa22bb05c1a3a6774,0x1001101211000,[.raw 2 0x1f5dd7f 12 0x13c0201380137012b022308]⟩,⟨2,0x5e67f99bb2f45065d43c0a,0x1001010120001,[.raw 2 0x1f777fd 21 0x1310205381e36053523340126082102200c1d3c11]⟩,⟨2,0x3079da3cf604364e8bb0a76,0x1001010201110,[.raw 2 0x1f77f57 33 0x13d0203c23703c23502933103c22f0b2a042907842328216e20461d6e1c07e817]⟩,⟨2,0x2ab21cccafbd71526ea7808,0x1001010102110,[.raw 2 0x1f777d7 6 0x13d02013502]⟩,⟨2,0x1f5b3247c07b6e610d1d2ce,0x1001010120110,[.raw 2 0x1f777d7 29 0x233d1e391e381934322f052b4623021e021d061b0219120d4119013502]⟩,⟨2,0x151418fc4725599f58e0aae,0x100210101100,[.raw 2 0x37f775f 27 0x133020f3c053a0f38053705360535052f052c0221061d02191417]⟩,⟨2,0x22ffa54cd57b6cf0b59df8a,0x110101021110,[.raw 2 0x35ddf57 21 0x5381e36053523340126082102200c1d3c11013102]⟩,⟨2,0x19151701ddcf5082ea6a412,0x110010200111,[.raw 2 0x35f7fd5 12 0x1380137012b022308013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t954.length) := [(0xee02b534528fa2ceab1406,9,39),(0x140a2d17f4ecc72dd01e87a,13,50),(0x269a42c3add27b1925ad86c,13,52),(0x4041c6f07de25a0a7c679c4,13,55),(0xdd0993a65a627eff776e248,13,58),(0x157603df63bdc8a58d396940,13,61),(0x7727d72872ba78b4752941e,14,53),(0x19c39d39e9ddd788611a6c0,14,54),(0x11ac78a3af68fccbb7ecef38,14,55),(0x90269360f0a20b19caa5c30,16,43),(0xb1b1b0bd2c4f96a40c23188,16,52),(0xda4837f0d9ba73594a62e2,16,53),(0x14cb61c967ce542180a2eb8,18,51),(0x45c213595ab8f279cdd608,19,57),(0x70d1d5317a807a81daf170,20,47),(0x28b282b9b83b0a676980152,21,47),(0x7e615e8ba4b84f4a208c20e,22,47),(0x9269b42b817f80ec0ab819c,22,54),(0x1b488c71ccd7ca38106c5c0,22,56),(0x1b0201687cb30158098a96c,23,35),(0xb91296269187864a06dbdee,23,47),(0x1de5ece84fe7936ac6f9da6,24,51),(0x3581959ee0303c51972ca9e,24,54),(0x141953db219f3f890b7c10a,24,61),(0x594cc20f35396b0134761ac,25,49),(0x4ca31b6dfab716b31881bb6,25,57),(0x1f1a988500305a599afd9dc,26,51),(0x4ab06fa386a642d28a5854,26,54),(0x2830b227be57d12d9d0a3b8,27,54),(0x8dc63bb81dca670bfda884,27,55),(0x1b372744857bf691ec18d92,28,47),(0x2a6c720dc83d52bea8c154,29,29),(0x11d8229aa7257f5e8381f4,30,47),(0xffdf6f3b63493222bfd7a,31,47),(0x89777462b7c6124a3f120ba,31,51),(0x1aa3059cad45ee1f614e69e,32,53),(0x67ecb64a19cf348df49f110,33,47),(0x2b74e21f6ed0637af9ef93a,33,54),(0x5cd813b75a583530ea65326,34,45),(0x9404f73ff36b5011e864fa,35,38),(0x1ce57507eff8b99fbd15622,35,39),(0x1fd6eda78d0090ee8424a58,35,40),(0x2280b0394df1f616d07b4a54,35,45),(0x38ea02da3a005f9b8733c00e,35,56),(0xde76934389035dcfe6f097,38,47),(0x3b8619ac97c08f872f6f38,38,50),(0x7599b2db6feca6f278e79,38,54),(0xc0a5dac1f3662c122738b0,38,55),(0xad6bc691f60b614102a561,38,60),(0x68786530abd5bb0c2605c,39,39),(0x1acbfae2897ef41457882b,39,46),(0xc7f3374ffa440f9e47864e,39,47),(0x16101ba6f6fd1ac0df95732,39,56),(0x10d1d6e828db4d7434724f0,39,57),(0x5d6ad4515ecc7327ed6ca7,39,59),(0x45bd5cf5f982cc642cb184,39,61),(0xf45d8fb276548d6019867e,40,51),(0x32654710f79c379d5369b15,40,53),(0x1534ab2e130a529ccc60963,43,50),(0xace78f27788ae9049fa141f,45,50),(0x12acd0451e259aa971ea6eb,45,53),(0xc42f539c826201a4b384b3a,45,54),(0x1f8136d5f9b85cfe5097efe,45,55),(0x13653755ebac079086f84e52,46,55),(0x1deccccc4cbc3c94fa775e7,47,59),(0xa801d246954d99bdb638b9,49,50),(0x4f2f58d87a44a2cb14ac571,49,57),(0x27052b181ce37d2f091b024,50,51),(0xcfaa924aff1834e3d4e9e38,50,57),(0x515a5f66bb5853204650836,52,52),(0x48d33803690ae7795392a48,52,55),(0x9fbba6534698f25ff057c7a,53,53),(0x5cd555bec6c783bb5b45c76,54,56),(0x1fd07ed6fd9df076f8dcedb7,55,56),(0x10683cd230c74047be960f30,55,57),(0x21b3bd02d58b007bd02dc6b0,55,59),(0x97f1430147597f0c5cec2ec,57,57),(0x81b25499c179f1f4a9acbc3,57,61)]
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
theorem conclusion : AffineWireTree.Solves t954 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N954

namespace W113Vega13.C00.N955
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t955
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t955.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xcf98228f833b757b8412,0x100100111200,[.raw 2 0x37df57f 10 0x12b02013b013a013806]⟩,⟨2,0x3e4bc7d43a83b1f2d7054,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013a02]⟩,⟨2,0x17640397adc0558390ca8,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013a02]⟩,⟨2,0x39f146f8b52e5a8b269a2,0x120101010001,[.raw 2 0x37dddfd 10 0x13d0201380136013006]⟩,⟨2,0x19a2957d690035821534c,0x1001210101100,[.raw 2 0x1f7775f 12 0x13c0138013306013d020104]⟩,⟨2,0x30fd33edc896fd9609aac,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013802]⟩,⟨2,0xc12ec83ffa51ddf5bf4c,0x1001010121110,[.raw 2 0x1f77757 29 0x193923380536283405320f31142c01273c23041a080d0a033219013d02]⟩,⟨2,0x13aba49d30771a44c69a4,0x1001210101110,[.raw 2 0x1f77757 12 0x13c01380133020108013d02]⟩,⟨2,0x85658e94d2cf7bb33962,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802013002]⟩,⟨2,0x10f3d1fee62ad212417e6,0x110101021110,[.raw 2 0x35ddf57 21 0x5381e36053523340126082102200c1d3c11013102]⟩,⟨2,0x2330887be58ba986fa05a,0x110210000111,[.raw 2 0x35f7fd5 10 0x1380137012b06013c02]⟩,⟨2,0x21f071ddd8834d4edf072,0x1020010101110,[.raw 2 0x1ff7757 10 0x13602013d0138013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t955.length) := [(0x892c0a07d161d32d418ac,3,13),(0x1662ea3974f3fc901e70c,3,18),(0x487ab0a1c0379251cfd6e,3,40),(0x1410fc672b5c0c8a9ebc4,13,18),(0x2719bdcd83d8bb3a59340,13,25),(0x120d9d98ee7e26c5ae3cc,13,44),(0xa537c777adacf0b6f000,13,51),(0x2fed360cd764141059686,13,52),(0x140b09629432f5d1523a0,13,55),(0x6d8c4bcc32f4c61f8d6b6,13,58),(0x1d30f3a087488a46c7e34,15,54),(0x7aa964cdeff634694341a,16,52),(0x4965e016c17c7fa1493cc,18,44),(0x1f614a3c60abb827dab90,18,52),(0x4462539ff882c74f0db16,19,52),(0x2d710d0b687f410fa705a,21,54),(0x40c91610706200bc5a694,22,47),(0x2e1edd94a2525ef38696a,22,54),(0xf341c76cb753a5dcaf0e,22,56),(0x2d0a2fb2ae6313aeb788,23,51),(0xc16f41ff6b3acd40db1c,23,54),(0x8601fc2be57845fae909a,24,51),(0x1babf566c573b24784a98,24,54),(0x11d3f4c762f0c255bbcb2,25,45),(0xb4c69ede9cbdae1daa54,25,47),(0x593da021edddb260562ca,25,49),(0x71df709537d18735ac2ac,25,56),(0x80fd28ada6dc14a1b8aa,26,47),(0xa711e32da28755c2c52c2,26,51),(0x79aff3b7040def1b7a24c,26,54),(0x8e9c01d69a189b5e24cb6,29,57),(0x3d0f9404337b667eb36be,29,61),(0x5128e0b5b32fee20bf20,31,35),(0x2644db845918761d8830e,31,51),(0x2a0f4e2d52e4a2ac9250,31,52),(0x4ec45a6f8ba64b79599ba,31,56),(0xb0e861ddcb32cf1405d6,32,47),(0x42c9620ce0b04820255d4,33,54),(0xf46ec653b6a3ba420418,35,39),(0x14ae62a9062ec3a81b5dcc,35,45),(0x21fd803289630368e7d446,35,50),(0x18a5924e0e0aaf8ed15ebc,35,55),(0xf31d4a38971d0b3e11,38,47),(0x3583772b523bf8044dbd,38,50),(0x1145411dedb2088debb0,38,51),(0x4a4e1a63d4064d1e1129,38,55),(0xbddf5a546c06c35c3492,38,60),(0x88c2256a97634858749,39,39),(0x4b0d9fa7368af239c295,39,47),(0xa36a53b8730c795ff49e,39,51),(0x149a22019cabeba7a624f,39,56),(0x78ef779aeffd6ea52b2b,39,59),(0xb3ef13e621a4ef7646fe,40,51),(0x33273f59bfff2543e951,40,54),(0x9eb9595e5e3e8965e0e6,41,51),(0x6ac7457f810de1ed525c,42,54),(0xafcfea8a88b4a88b14274,43,44),(0x2129f22034b8e3347221a,43,50),(0x1b0ff4fc139df8c31e84d3,43,53),(0x71a3dc694a0f71a3bbb2e,45,54),(0x8d20bd662d376c649819b,45,55),(0x5c0399aa427615d11fceb,46,47),(0x181bf31800bc705c9d83e8,46,55),(0x6e199a517ba6e9448bcea,47,54),(0x7c88a63516d2cb6bb49f5,47,57),(0x14b854e822d4b9effa6702,47,60),(0xc367a635d83c5ad726d24,49,55),(0x47df1e5df93e70a96d2d7,50,57),(0x46dac5a681710074da954,51,52),(0x81667e7a17fb1966f0aaf,52,52),(0x138f4efbe7b60aa6dfa895,52,55),(0x63c10deff7459794e16aa,53,61),(0x3808a3720e892ea671d37,55,56),(0xe3b8c3fabd189853f678a,55,59),(0x2acd34fe6bd138133acd8,55,61),(0x92c358eda224a64bcf53,57,57),(0x8d2a323c3ecf210dc9457,57,60),(0x2327f1055580f8d588e1a,59,59),(0x10738a610d18681419477,60,60),(0x29429c975433005891265,61,61)]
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
theorem conclusion : AffineWireTree.Solves t955 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N955

namespace W113Vega13.C00.N957
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t957
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t957.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xcce06b770c6fa1d3aeeefe,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020604]⟩,⟨2,0x1c6dd7a5e17da6dc78f956c,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013802]⟩,⟨2,0x79910cef6e01f25ddfc52,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c02053c053b0a3905380a350a341423021d0219040e020d0f17]⟩,⟨2,0x34328b5ccaa8a59309c3a74,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013a02]⟩,⟨2,0x1c75b55bb55d61ff41fa49e,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013a02]⟩,⟨2,0x1bae93ca9aad5e951fa8d30,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013802]⟩,⟨2,0x82b10a58f194bbe3b5c2b6,0x1000200111100,[.raw 2 0x1fff55f 10 0x12c0201380137013006]⟩,⟨2,0x267cbe1c5f36f9d439e9aaa,0x1000100210100,[.raw 2 0x1fdfddf 23 0x12f020a3a053905370a301e23041f021d04160a031413]⟩,⟨2,0xcdcd58f16ae051ed9faaae,0x110101020110,[.raw 2 0x35ddfd7 23 0x53c05360a34052f0220041d020e020d0f110131020304]⟩,⟨2,0x24a256881eab6f4a70993d8,0x110101021001,[.raw 2 0x35ddf7d 27 0x13502053b233937382334232f142b012746230a19020e0a0d3c17]⟩,⟨2,0x3656a544813c99a84938c10,0x110121000110,[.raw 2 0x35ddfd7 12 0x13c013a0134060131020304]⟩,⟨2,0x58fb3857bbd9b61367e344,0x110121001110,[.raw 2 0x35ddf57 12 0x13c013a0134020308013102]⟩,⟨2,0x1b80184dc87f4d3530b1c64,0x1001010120110,[.raw 2 0x1f777d7 27 0x53b233937382334232f142b012746230a19020e0a0d3c17013502]⟩,⟨2,0x27d56553f584730c7589be6,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802013002]⟩,⟨2,0x41bb3b9f30428860a9d9c42,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13102013c013a0134020308]⟩,⟨2,0x2f68bfd89cc648a97006a18,0x10210100100,[.raw 2 0x3df77df 10 0x13c02013a0134013206]⟩,⟨2,0x9ca1f44aac97122eef71c4,0x10120101100,[.raw 2 0x3ddf75f 12 0x13c020304013a0134013106]⟩,⟨2,0xcb62ebeae3ba0b95da5d06,0x110120000110,[.raw 2 0x35dffd7 14 0x13c013b01340601310206020306]⟩,⟨2,0x80d51ebdaf1a7e0e1ef0ae,0x1101201011011,[.raw 2 0x177dd75 10 0x13a0134013206013c02]⟩,⟨2,0x1258b114738ef2b4b45d118,0x1101001210011,[.raw 2 0x177ddf5 25 0x53b0534052c1423021d021902130212020e0f13013c020304]⟩,⟨2,0x3473727c1bf8663029f8600,0x1010010200111,[.raw 2 0x1df7fd5 25 0x53b0a380a3705360535142f1e23041f021904161915013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t957.length) := [(0x3d45190e1e1152575af0,2,39),(0x357d751cdfafcbc3667b2e,6,39),(0x6a656b08a3075e23a8eeb20,13,35),(0x1f02e7a3e2892fc8bf564c,14,25),(0x1488d476efae6fc24c66dc8,14,29),(0x604e21e5a0303885bcd7e4,14,39),(0x10314943dc621bf451c3ad3e,14,55),(0x4615a6968affc6e8be22a74,14,59),(0x2e3649284d9d5e006b0b588,15,44),(0x499ee12b689adab65210b8,17,39),(0x15c234249a3472e063b6016,17,44),(0x20530dafb26f83670a875e0,17,52),(0x1768fb91e63b49a0ff1ef64,18,52),(0xac1d1045825d8ef8dd3d540,19,52),(0x2d32a22d3056b797d5a5aac,20,60),(0x2d12333fd5ec04adf792a40,21,29),(0x16429cff1868138fa0f082,21,39),(0x1410f9fff293ec753fd3d7e,21,59),(0x2c6309834e00fb48b20d956,22,52),(0x475bad41c79739e30a8f7f6,22,54),(0xadd7b2b8a3d76e88659515a,22,56),(0xed5a8377d35eb01ea31da0,23,29),(0x3bdaf68f7914ddd82109d7e,23,47),(0x829571dc353fc377ba3784,23,59),(0xdce70919d2490559b26acc,23,60),(0xf7de616fd6f701e7618d714,24,35),(0x24b6e4560ba0d1b7d314f40,25,25),(0x7045c9ef9a9ae4792a3ec38,25,35),(0x1732aabac4a2e741d3de586,25,49),(0x3eea43d7f7be34325eeceea,25,57),(0x873a90171a361372a0106b4,26,47),(0x1095b698bf23e0e2e091434,26,52),(0x96ec89bc35b810fa25b353c,26,54),(0xca521119de31aaa44376446,26,59),(0x358fb807c50454e85fd2b8,27,39),(0x9a06a8387899e27ee0ecace,28,44),(0x57619a2a87567d00f4e1334,28,57),(0x2707fec89c8314e20aa67a4,28,59),(0x1f58b8b43ec5f48ee0b4a8,29,29),(0xef60a3dffe62c7d861fc80,29,31),(0x85fa09cf8e5dec8e00278,29,40),(0xb4fb4a0879ce32b9b8b92,29,42),(0xc2bccfc1be579959f04c328,29,53),(0x47f18245c5de6ebd2aef29e,31,54),(0x2131f310f6adcf95e9f8602,31,56),(0x563eb5ee8b60c76ede605c4,31,60),(0x82b748f795e7ba620fafb58,32,36),(0xb1bf9c06184d7186b3507a6,32,55),(0x51316b310dc25c29c0c2256,33,54),(0xb22a9a942ee79d752efca04,33,59),(0xd6ae3f376dd759096b07d,38,47),(0x3412fe61cac96bbaabec83,38,50),(0x2f8429ffde6d5d926a1cc9,38,51),(0x540601941dce2d6c7e1691,39,48),(0x6c7f267fd5fac615526d1b,39,51),(0x14777a4757f69127bf460f0,39,52),(0xbaf3410f1a6e15705aa2c3,39,60),(0x1baab8b8a09a52e94d96a9,40,53),(0x54947f562499d6f3911724,40,57),(0x67f57a6f3da76077af1c8f,40,59),(0xae8283d105c11ab9b37da8,42,47),(0x11ac02aca7d359f3ed52251,42,52),(0xd84bf8407d119ddf2ddff2,42,56),(0xfcdeefea002ac72e04075a5,43,52),(0x40ab09ec43ffa87daf3381a,43,57),(0x57aa203b9dd68f4db22c30b,45,54),(0x11f302ce6d7b90772e4beb1,46,55),(0x5d070799c38c833afb01446,51,57),(0x5fd480d9311bfe0c7e523f5,53,53),(0x8cf0942d2d55f1fbd8b9df6,57,57),(0x123644936865fea8ded8bfb1,60,60)]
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
theorem conclusion : AffineWireTree.Solves t957 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N957

namespace W113Vega13.C00.N958
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t958
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t958.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1ed65,0x102101111000,[.raw 2 0x37dd57f 6 0x13002013802]⟩,⟨2,43591,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013802]⟩,⟨2,96464,0x1001010120001,[.raw 2 0x1f777fd 25 0x131020538053605352334192e012708210220021d0a0d3c15]⟩,⟨2,0x34d1d,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013a02]⟩,⟨2,0x1f7ec,0x110101021001,[.raw 2 0x35ddf7d 27 0x13502053b233937382334232f142b012746230a19020e0a0d3c17]⟩,⟨2,0x18bad,0x1001010120110,[.raw 2 0x1f777d7 27 0x53b233937382334232f142b012746230a19020e0a0d3c17013502]⟩,⟨2,0x23fc4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802013002]⟩,⟨2,0x2214a,0x110101021110,[.raw 2 0x35ddf57 25 0x538053605352334192e012708210220021d0a0d3c15013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t958.length) := [(3152,0,0),(6090,0,1),(5705,0,2),(5862,0,3),(6125,0,4),(5916,0,5),(5925,0,6),(5968,0,7),(5814,0,8),(6034,0,9),(5867,0,10),(5881,0,11),(5985,0,12),(2455,1,1),(4721,1,2),(6810,1,3),(6299,1,4),(6252,1,5),(5985,1,6),(5424,1,7),(5906,1,8),(5276,1,9),(6543,1,10),(6949,1,11),(6925,1,12),(0x1bb627,1,52),(2311,2,2),(7057,2,3),(6016,2,4),(6511,2,5),(6100,2,6),(5525,2,7),(6001,2,8),(5237,2,9),(6634,2,10),(7224,2,11),(7238,2,12),(60561,2,39),(2632,3,3),(5671,3,4),(5687,3,5),(5975,3,6),(6396,3,7),(5987,3,8),(6444,3,9),(5457,3,10),(5223,3,11),(5173,3,12),(0x4a3ceb,3,35),(0xbc8e4,3,47),(0x30214,3,51),(0x3b642d,3,53),(0x436aa1,3,59),(2974,4,4),(5903,4,5),(5956,4,6),(6151,4,7),(5849,4,8),(6179,4,9),(5788,4,10),(5686,4,11),(5810,4,12),(2894,5,5),(5875,5,6),(6020,5,7),(6066,5,8),(6188,5,9),(5917,5,10),(5557,5,11),(5513,5,12),(2926,6,6),(5805,6,7),(6085,6,8),(5995,6,9),(6186,6,10),(5858,6,11),(5788,6,12),(61922,6,54),(0x1e802,6,55),(2775,7,7),(6086,7,8),(5698,7,9),(6477,7,10),(6277,7,11),(6249,7,12),(2971,8,8),(5904,8,9),(5839,8,10),(6083,8,11),(6083,8,12),(2753,9,9),(6191,9,10),(6555,9,11),(6557,9,12),(0x75616,9,54),(2588,10,10),(5614,10,11),(5558,10,12),(2523,11,11),(4942,11,12),(2422,12,12),(0x354fa,12,51),(95613,13,50),(5956,13,60),(0x6469d,14,55),(79820,14,60),(0x5d303,17,47),(23566,18,47),(0x32fef,18,57),(70580,20,47),(12511,21,47),(55098,21,54),(0x3faf8,21,59),(23896,22,52),(0x18f00,22,59),(0x6185b,23,47),(11971,24,39),(0x57877,24,51),(0x252c7,25,25),(3080,25,39),(0x7f9d7,25,57),(0x8d309,25,59),(14212,26,39),(0x54787,27,54),(62265,28,47),(4660,29,39),(0x5db08,29,52),(0x78947,29,53),(8721,30,39),(0x75e60,31,47),(7071,32,39),(0xb4017,32,55),(2597,33,39),(90350,33,47),(0x9866c,35,36),(0x22b2b4,35,44),(0x4664c,35,52),(0xc22ee,35,53),(74007,35,56),(0xd2fa8,35,59),(33990,38,55),(49934,38,60),(20599,39,46),(23572,39,48),(16036,39,52),(14179,39,57),(0x95aae,44,47),(0x413c6,44,53),(0x720c2,44,57),(0x1198f9,46,54),(0x8a0ff,47,52),(0x44d30,48,57),(0xd1d40,50,52),(0xbb411,50,53),(0x47475,50,54),(0xbf763,50,57),(0x61cf8,50,59),(0xbf300,51,52),(0x87b72,51,53),(0x8358f,51,54),(0x5cb0f,51,56),(0x135201,51,57),(0xe6676,51,59),(0x5d8d5,51,60),(0x143b37,52,54),(0x60366,52,59),(0xf4031,52,60),(0x119155,53,57),(0x12cbd6,54,56),(12624,55,56),(86932,57,57),(0x54a4d,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(791,![1,34,40,-28,-6,-13,-2,14,1,20,-19,-32,-34]),(1542,![2,3,-7,-9,-1,12,19,24,-17,-7,-40,11,14])]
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
theorem conclusion : AffineWireTree.Solves t958 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N958

namespace W113Vega13.C00.N965
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t965
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t965.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1bd683cf414e8936681c6ea,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020704]⟩,⟨2,0xe7d6115ad498d594b0d536,0x100101011002,[.raw 2 0x37ddd7f 30 0x13c02233a233823310a2f192e022a1422041b0a1a121612150e14019619]⟩,⟨2,0x14e0f7f86fc4906c6300210,0x100201011001,[.raw 2 0x37fdd7d 31 0x13c020f3a053914380f31282f0a2e01290127021e0e1b0419021520145f1b]⟩,⟨2,0x10f47575b1e0e82189e82fe,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x137020133020a04]⟩,⟨2,0x12a78dbac8615090339b524,0x211001010011,[.raw 2 0x3d7ddf5 30 0x1380201af3c02c53a02c533643101fa2c032811271e191e181e1204bf15]⟩,⟨2,0x1033a20a030279a33a9898,0x210110101100,[.raw 2 0x3dd775f 8 0x133020a04013702]⟩,⟨2,0x7b492d98615ddd25320f04,0x110101021110,[.raw 2 0x35ddf57 8 0x134020a04013102]⟩,⟨2,0xb3623a0d827e97390c1faa,0x200101011001,[.raw 2 0x3fddd7d 32 0x13c0201913a5a3901c83837333731502f01290a27502364220a1b161401fa19]⟩,⟨2,0x58e4989e80820d14ddbe7a,0x1200110101100,[.raw 2 0x1fd775f 30 0x1af3c02c53a02c533643101fa2c032811271e191e181e1204bf15013802]⟩,⟨2,0x17814d8d03e873da187ca04,0x1001010210001,[.raw 2 0x1f77dfd 25 0x131020a3c0a2f052e01271e230221041f041d02160a011415]⟩,⟨2,0x131303e61a31fc1d28458c4,0x1001010121100,[.raw 2 0x1f7775f 8 0x139020138022404]⟩,⟨2,0x6af8c014ff2bc73d3a141c,0x10100121100,[.raw 2 0x3ddf75f 17 0x12e020a370533021f02190218040d0f0d]⟩,⟨2,0xbe298707d4a56370810c6c,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13a02013b02]⟩,⟨2,0x24606c564a30305f76f10a,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13a02013002]⟩,⟨2,0x67a8a046e43b3690132c24,0x10100211100,[.raw 2 0x3ddfd5f 36 0x12e0202c53c01af3a01e13701e1337d31082a0228142702de23461d01a019501604bf19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t965.length) := [(0x35aba2c36210031eea8a550,13,22),(0x5be968082a9aec3c6bf366,13,39),(0x169acc16bfd98055c624a6,13,40),(0x88cae544f5b2bcf4d54008,13,60),(0x2598d138ad9a0122c7b75c,14,14),(0x3b116bad8774f30d37e5e4,14,21),(0x55b9896e7a3df0b3b64eb0,14,25),(0x5179f2c4cbb61477f28d8,14,40),(0x6bedcd80f30ffb29fb9aa,14,42),(0x5e182aeaf29a73eb7934b6,14,47),(0x11c0442de01e3ff35788294,14,58),(0x1bb03839008c0848354fb4c,15,35),(0x46016a46967e36a0dc2790,15,58),(0x429c7cdafe28ddce926f92c,15,60),(0x4ed38397ec180c4c0eefdb4,16,35),(0xda6b073b5b3ad39f23b932,16,44),(0x2a5a9dfea165cf35033bd1e,16,58),(0xbf9bb82db5abc5b966a4e6,17,47),(0x11538ce3dfef7f2e4e3dae,17,51),(0x10b62f903f07f63c0a1374,17,58),(0x3667922731cd6463b2d7188,18,52),(0xabeac93be33bec260dae80,18,56),(0x28d98009ad7753342c10f0e,18,57),(0x7aa219d4a6efe4323c7554,18,58),(0x4516abea29e3a6b21dc78c,20,39),(0x42ae1d49fc0cf1777de2bc,21,25),(0x4eb5a0276541b011391fc8,21,27),(0x5aaacaecb1da12f253840,21,38),(0x366bc5ee4fe59c1c68a38b6,21,47),(0xa8e2f6bd5027400c8bd00,22,38),(0xa5ec9a187ede0b602b8474,22,43),(0x8dc954d0338c51e88cca46,22,51),(0xc1d55ec93f48d62fd3c514,22,52),(0xecaca5f061d98d3de47006,22,57),(0x3bb8f8a508e4f51efb6fcb8,23,49),(0x11084182b6449a028b2e39c,23,51),(0xeaf7d25f3c4b5c3bc3e18,24,39),(0x7b954329f69d37e62bcf48,25,25),(0xf9083824f560cbb5743458,25,27),(0x5b3f7345131a7943da8c44,25,39),(0x2ef04d3ae1b637d54dff57a,25,49),(0x328ece61d87e194bf0b4422,25,54),(0x218accd5a7cb47c4a1ef258,26,35),(0x38a23411058c7b3d6f568a4,26,44),(0x5bb0108e361ad216031d1a,26,47),(0xd86e89f64a0f92d0f10016,26,51),(0x1126ef4fd6327c4ce52bf56,26,60),(0x22a116a60048ee04dd8d1a,27,39),(0x1ccc0559770171c0485442c,27,60),(0x5a1a61eca9a8eb4ac5caec,28,51),(0x1cd0c6d7dd185c11bd4f090,29,29),(0x1e9a54ea0db76c4000eaf2,29,39),(0x1d38ea17ebd4b72eb89034c,29,59),(0x30763cab7fe2becadd1ffe,30,39),(0x196fa92ee323e05ee49ec2e,30,46),(0x5ca31255b36f9f19b40828,31,32),(0x104b22228c84f5189cd140,31,38),(0xa211c62b6c7c377ff3e40,31,40),(0x25439338969a8410e927cde,31,51),(0x4d4c39bc22898631821534,32,46),(0x165abf203a09bdbfbcded8c,33,35),(0x210c36f1d248c679d5ecb7c,33,47),(0x45018cd3b42ba6891ff3e,33,51),(0x7a7398780720cbc305d8da,35,41),(0xc18712e9393b4113612cbe,35,42),(0x9aa4367cf2574a35e84273,38,47),(0x20abe18fa76b1ac0704aec,38,51),(0x89d8043f24f806d554d87f,39,46),(0x371596ba7cf92ee90941ca,39,47),(0x43a73baa96ac57c995fef9,39,51),(0x72543feb80b491e25a4ffb,39,52),(0x3bf48887890a9b3a635c0,40,51),(0x49f659886ce3315ce237ae,40,56),(0xb672a7483dd35421a28e89,41,60),(0x165211c6dfd4a02f2ff0c,42,47),(0x59eef870918e327449c05,42,56),(0x6833dc05ffed8f7abee9e9c,55,55)]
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
theorem conclusion : AffineWireTree.Solves t965 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N965

namespace W113Vega13.C00.N966
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t966
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t966.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x15956365deb2b2dc88056,0x120101011001,[.raw 2 0x37ddd7d 6 0x13502013c02]⟩,⟨2,0x3e9f42ed1ea97659c0b2a,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020704]⟩,⟨2,0x14b9821ff4bde8d7095e6,0x110101021110,[.raw 2 0x35ddf57 10 0x13c0135013406013102]⟩,⟨2,0x6938dd7945505f4f5f04,0x210110101100,[.raw 2 0x3dd775f 10 0x13c0135013306013702]⟩,⟨2,0x2396ba75c234b908c5fce,0x1001010120110,[.raw 2 0x1f777d7 10 0x13c0134013106013502]⟩,⟨2,0x51a93da29fc9441b21e,0x100101211001,[.raw 2 0x37ddd7d 12 0x13602240223020308013c02]⟩,⟨2,0x30337ffaf9b8a21aa6836,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x13702013c0135013306]⟩,⟨2,0x18623ca85fd6f2432b59a,0x1001010120001,[.raw 2 0x1f777fd 10 0x13102013c0135013406]⟩,⟨2,0x16e3de26ad4560a9cf50c,0x201101111000,[.raw 2 0x3f5d57f 6 0x13002013a02]⟩,⟨2,0xc6c6fcd18be680ff4138,0x1001010121100,[.raw 2 0x1f7775f 8 0x139020138022404]⟩,⟨2,0xc9f8710cfba1636cf656,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13b02013a02]⟩,⟨2,0x541b08333198b114f03e,0x1021010100110,[.raw 2 0x1f777d7 6 0x13c02013502]⟩,⟨2,0x13ef98c2c758324f5096a,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13a02013b02]⟩,⟨2,0x1817ddd98c9301427b3a,0x10110121100,[.raw 2 0x3dd775f 8 0x12e020704013702]⟩,⟨2,0x2da1fd953928678b3672,0x100101210001,[.raw 2 0x37dddfd 12 0x1360224022306013c020304]⟩,⟨2,0x188aab6f7ab4b5a51fde,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13a02013002]⟩,⟨2,0xfff94c7845a9a9f9b81e,0x101201010001,[.raw 2 0x377ddfd 10 0x13602013c0224020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t966.length) := [(0xf6856133803254eb4ef58,3,13),(0x1ed3b75b80cff072f7734,3,16),(0x21a82a1968636db7d921c,3,24),(0x15a9ba6edd0be305e101fe,3,47),(0x1309d350387bc4375ad9a4,3,55),(0xc430b6b4a0d5c74ed538,3,57),(0x2bc2761f8b43dd413fdaf6,3,58),(0x3be5e7266ac8caac6a9bc,6,25),(0x27cc36ea8f5f33cce9a6c,6,29),(0xcd4a860c06e1961704200,7,25),(0x1e71602713dbf0e970e1e,13,53),(0xde1a6fe7847bedd7e33b2,14,47),(0x5fbb93f5672e84067e044,15,35),(0x960c5d0ede3342565c68,18,46),(0x26dacb6fc8d6c08306c,20,39),(0xc071ee28973fd81fd1278,22,35),(0x23fa5e698bf2ff33e2cc,22,39),(0x9196a5737f9c76b9a6e0e,22,52),(0x5b1a1de4739d064ea6504,22,57),(0x3649269e032ba750dca04,24,35),(0x6d8593e7f3feb513814,25,25),(0x18f774a7f51aa1a6fba48,25,27),(0x5502e0474bf34b820e24,25,31),(0xa092494bfc25a2ec01d4,25,39),(0x4cc75fd5b4700d14e0602,25,49),(0x2663bfabf925789716ade,25,51),(0x908496e8c21b914f24dda,25,54),(0x19bd1d2396ec157479f4,27,39),(0x648dc9212594bd42b130,29,31),(0xad40c0927f9674349e660,29,35),(0x2c28c6397525f16a3024,29,39),(0x447b6a3e2c926b0629c28,29,54),(0x3802658bf929160c79fc,30,51),(0x4b1c5a78e0a4927d4dec,31,39),(0x51331b17d6d006578d8e,31,46),(0xeabcd6c4bbf194e19332,31,47),(0x34e8f8a2dd4ab98c894d2,31,51),(0x199bf482cc18c7706de40,32,47),(0x57a615d91aec1590ff5fc,32,51),(0x5b2bae0d5c68580326cc,35,38),(0x29ef80780695ed8e85f0a,35,43),(0x6db223322e84d0edfccba,35,46),(0x12b5a922e6d3b062a180ea,35,47),(0x1507b153a286f4e573db4,35,49),(0xa736d4f848f99acecba,35,50),(0x41f4f8c7760f05e6a04c,36,38),(0x2cf2638efd854bba3c925a,36,46),(0xe7c258e5fcbbc31eedc3c,36,57),(0x49ee05830b4c5e30304c,38,51),(0x18433bb3119b1904c8a0,39,46),(0xa28f836f59f0d3dceb1c,39,52),(0xed7d6dbac5914676009e,39,56),(0x98c8d04ba9adb937ed10,39,60),(0x4d3ae91eed49d374a04b,40,49),(0x343ebfa8430bea3b0489,42,46),(0x82f72aa1134f37a83c374,44,44),(0x183f37d4a3d24fa22c58f,44,51),(0x16e117c78050f3840cac9,44,57),(0x822fe62e1f2ee467cf4df,46,54),(0xe9c008dd9c4991b59b407,46,59),(0x1935b7089d7179489aa333,47,52),(0x9c775f94a49765f0caea,47,54),(0xb060f0a82fbbccbb981b1,49,49),(0x1338b35bb103932264e0,50,56),(0xc17f007d5e0be727e13ac,51,51),(0x41d4cbdc2e8403821e76b,51,52),(0xe5e5a386179f414c1ecc3,51,53),(0x24ca5e7288c9d591658fa,52,54),(0xb50ffeb770d4dcefd1915,53,53),(0x202e1d2240a2ff529926a5,53,56),(0xe54dfd40b2c2cac7e74fe,54,59),(0x117f23e7e16dc0d0e0fa52,55,55),(0xbf16619003b0c9cdd415d,57,59),(0xd4e3344d4bb92626203f6,58,58),(0x1308546bb64d357507dc1,59,59)]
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
theorem conclusion : AffineWireTree.Solves t966 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N966

namespace W113Vega13.C00.N968
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t968
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t968.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,3907,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02013b0209020606]⟩,⟨2,0x31b11,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020704]⟩,⟨2,0x2d708,0x110101021110,[.raw 2 0x35ddf57 8 0x134020a04013102]⟩,⟨2,0x2dc6a,0x1201001010011,[.raw 2 0x1f7ddf5 20 0x13702643b6433192e042801271e201e1401c80f]⟩,⟨2,35244,0x1001010120001,[.raw 2 0x1f777fd 8 0x131020134020a04]⟩,⟨2,32341,0x1101001020011,[.raw 2 0x177dff5 8 0x13702012e020704]⟩,⟨2,25565,0x101201010001,[.raw 2 0x377ddfd 8 0x13602013c020a04]⟩,⟨2,0x2869d,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020604013b02]⟩,⟨2,0x191d4,0x1010210101110,[.raw 2 0x1df7757 8 0x13c020a04013602]⟩,⟨2,22538,0x210010000111,[.raw 2 0x3df7fd5 20 0x13b0219376430642c012804271e121e0d01c80f]⟩,⟨2,20606,0x110010000112,[.raw 2 0x35f7fd7 8 0x13b020132020604]⟩,⟨2,14243,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13a02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t968.length) := [(4236,0,0),(8582,0,1),(8607,0,2),(8617,0,3),(8560,0,4),(8444,0,5),(8420,0,6),(8566,0,7),(8456,0,8),(8433,0,9),(8864,0,10),(8574,0,11),(8682,0,12),(3835,1,1),(8385,1,2),(8675,1,3),(8764,1,4),(8708,1,5),(8686,1,6),(8618,1,7),(8350,1,8),(9003,1,9),(9058,1,10),(8186,1,11),(8796,1,12),(4341,2,2),(8600,2,3),(8707,2,4),(8432,2,5),(8693,2,6),(8197,2,7),(8232,2,8),(9020,2,9),(8765,2,10),(8351,2,11),(8989,2,12),(4242,3,3),(8539,3,4),(8572,3,5),(8569,3,6),(8427,3,7),(8618,3,8),(8490,3,9),(8331,3,10),(8557,3,11),(8315,3,12),(0xa1018,3,22),(0x23a372,3,34),(0x2c80e,3,39),(0x3f0b2,3,40),(0x13526f,3,44),(0x7d2e9,3,46),(0xe87b8,3,47),(0x163346,3,50),(0x1ddebb,3,58),(4021,4,4),(8669,4,5),(8694,4,6),(8674,4,7),(8743,4,8),(8743,4,9),(7968,4,10),(8650,4,11),(8340,4,12),(4139,5,5),(8408,5,6),(8605,5,7),(8312,5,8),(8402,5,9),(8734,5,10),(8636,5,11),(9185,5,12),(4280,6,6),(8254,6,7),(8388,6,8),(8575,6,9),(8842,6,10),(8536,6,11),(8726,6,12),(0x1ca72a,6,29),(0x143594,6,46),(0x281443,6,51),(0x10d10e,6,60),(4408,7,7),(8849,7,8),(7893,7,9),(8618,7,10),(8698,7,11),(7938,7,12),(4139,8,8),(8460,8,9),(8860,8,10),(8534,8,11),(9381,8,12),(4108,9,9),(8893,9,10),(8687,9,11),(8069,9,12),(3363,10,10),(8636,10,11),(8232,10,12),(4186,11,11),(8644,11,12),(2976,12,12),(36645,14,60),(0x7388c,20,47),(6138,20,53),(4430,22,39),(0x2a1ac,22,44),(0x42cc5,22,52),(0x27dd0,22,55),(92333,22,56),(0x7a941,24,35),(20066,24,47),(0x32cc1,24,53),(7434,25,39),(8634,25,40),(26598,25,47),(0x1c731,25,51),(0x82ed8,25,53),(0x10b4ae,29,35),(28213,29,39),(0x267e2,29,53),(9579,31,39),(0x9bd53,31,46),(0x3722d,35,39),(0x1e3551,35,44),(0x315a51,35,49),(88276,35,51),(90590,35,55),(0x65954,35,59),(0x9f2d7,35,60),(9865,38,60),(75686,39,46),(54662,39,52),(36877,39,54),(77441,39,59),(25701,39,60),(0x151fec,44,44),(0xb1bce,44,46),(0x26907,44,49),(0x370e3,44,50),(0x1ace1,44,51),(0x2b6bf,44,57),(0x23cfd1,44,59),(0x22f79,46,50),(0x8dd24,46,51),(0x198b46,46,53),(0x14e074,46,54),(0x12d858,47,48),(83097,47,51),(0xe36fe,50,54),(0x3a362,50,57),(0x15a0f9,51,53),(0x65504,52,53),(40095,52,59),(0x17127e,53,56),(0xe7395,53,59),(0xaddb4,54,54),(0x4c5e1,55,59),(33984,57,60),(0x1391f4,59,59),(0x3aeb6,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(31254,![1,-2,-1,0,-2,2,1,2,2,1,-3,0,-4]),(723,![9,-17,-9,-4,-17,24,7,19,24,6,-35,-4,-40]),(246,![1,40,23,-6,-4,-6,2,-29,4,-10,-15,10,-24]),(2008,![3,-30,-29,0,-4,13,-7,40,13,-7,-7,-3,-5]),(343,![24,-5,-38,0,25,3,-14,-24,3,40,23,-31,19]),(0x1b9b6,![3,-2,-2,0,3,-1,1,-3,-1,-2,-3,4,0]),(1246,![3,11,-3,0,-12,-7,3,12,-7,16,-35,1,40])]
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
theorem conclusion : AffineWireTree.Solves t968 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N968

namespace W113Vega13.C00.N969
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t969
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t969.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x5d3771ea570d3837496d16,0x110101020001,[.raw 2 0x35ddffd 10 0x13c0224040139020104]⟩,⟨2,0x3298cd1d95bf8118db3e32,0x1201001010011,[.raw 2 0x1f7ddf5 20 0x13702643b6433192e042801271e201e1401c80f]⟩,⟨2,0x12fc48a7b797af53980d18,0x1201001011011,[.raw 2 0x1f7dd75 33 0x1370203045f3c783b5a3350312d2f5a2e0727192501a024061d061b0c1901b419]⟩,⟨2,0x322de3fdeabfb76208b7f8,0x110101021110,[.raw 2 0x35ddf57 8 0x134020a04013102]⟩,⟨2,0x4e4fddfaa9d719a5fdea6,0x1101001020011,[.raw 2 0x177dff5 8 0x13702012e020704]⟩,⟨2,0x1deb352e36d8642c887e56,0x1000100120100,[.raw 2 0x1fdf7df 10 0x12f0201380207020306]⟩,⟨2,0x176926fd962bdb93c9dd32,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x12f020904013b0206020306]⟩,⟨2,0x30d5cc5d5fbaa7491b5e64,0x1001010121110,[.raw 2 0x1f77757 10 0x139020104013c022404]⟩,⟨2,0xaddd37165c88afee81a36,0x1201101110000,[.raw 2 0x1f5d5ff 35 0x643c01c8373236323301963002ac2f042906280c27032614191e13048d19013b020304]⟩,⟨2,0x106d76c1be19be9e1438dc,0x1001101111002,[.raw 2 0x1f5d57f 8 0x132020604013b02]⟩,⟨2,0x7d0a62ee55de2d084b96e,0x1201101111000,[.raw 2 0x1f5d57f 20 0x19376430642c012804271e121e0d01c80f013b02]⟩,⟨2,0xfc574aad8b0860f5fed36,0x210110100100,[.raw 2 0x3dd77df 33 0x5f3c783b5a3350312d2f5a2e0727192501a024061d061b0c1901b4190137020304]⟩,⟨2,0x1799bce7224a80b27403e8,0x210110101100,[.raw 2 0x3dd775f 20 0x643b6433192e042801271e201e1401c80f013702]⟩,⟨2,0x2674a5f07a0e5a7e93313a,0x210010000111,[.raw 2 0x3df7fd5 20 0x13b0219376430642c012804271e121e0d01c80f]⟩,⟨2,0x9fa9c7bbefd293b3cf02c,0x10110121100,[.raw 2 0x3dd775f 8 0x12e020704013702]⟩,⟨2,0x246528e898470416506114,0x1000100210100,[.raw 2 0x1fdfddf 29 0x12f02193c193b323302280327019623141f281d1e19141601c8037d17]⟩,⟨2,0x3888e7b3228fb9f7eb284,0x1001100111002,[.raw 2 0x1f5f57f 8 0x13202013b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t969.length) := [(0x20d50ffa6a7e7e79c5e6a4,3,40),(0x1ecc9d5dc294561d5b042c,3,42),(0x1771b7363c6ee11024e70b8,6,29),(0x32868e3f50e108403dcc68,13,22),(0x1f8518c4e4d427917064a,15,44),(0x1d7946b8ca1c93e0d0fc0,16,21),(0xe18746ba123813d8e7130,16,47),(0x1a8d5f46bfedd0715d2112,16,54),(0x3c3b0f690a875f91262eca,17,44),(0xb5fb59e4a28128dda41cc,17,51),(0x35e7e2570f3f7539dcf42,19,39),(0x2eb98ceb9ac005676516b6,19,60),(0x27c56e22deac0f52d3ff6c,20,25),(0x511f56ca2194c991c4282,20,39),(0x178566b681f564cf6c213a,21,59),(0x16c9b7356344b16cac9f44,22,44),(0x40fd71816103c9e91b88e,22,47),(0x29e2d11d26640543db1b4a,22,52),(0xfa22aa09ff800955254c16,22,55),(0x23343de5900978c49d3ff4,23,25),(0x654d6ab4b661420fe34d20,23,35),(0x3a99bf7422c5db9daf1acc,23,60),(0x2be3720382b7d73fc230c8,24,25),(0x1b82e966c362b45b14548c,24,35),(0x33cfdd10c550e49e358984,25,25),(0x6ddffd418b1f3075458b84,25,27),(0x11e4ba6a22db4cf2376290,25,31),(0x1808ecafb047d1d146944,25,39),(0x10d9984d01275edb547c552,25,51),(0x2fe40beb2fab5fb3303ba,26,39),(0x11c5221bb74745e274bd20e,26,44),(0xa2471dfe8fbc29dd91da76,26,51),(0xbadbbab1c1f57828cef1c,27,39),(0x2a534a2753641877619be0,28,36),(0x4e15b00be294126e0a6812,28,46),(0x1800a9a361a561406ff0d2,28,51),(0x3acfc88511f032660a170,29,39),(0x6c64af083f15e7128cbb36,29,47),(0xc89cf7b63188947fd710d6,29,54),(0x1b7a6f3685eebfcb376b4,30,39),(0x35bd08671844b414d93244,30,51),(0x288dd80b4de2131fe4a830,31,35),(0x39b512e4c79a8dbd9fd6a,31,39),(0xe64e522cbcd0970194f55a,31,46),(0x199ea799b2aa944e70b99fc,31,59),(0xae71803719b39a97627e70,32,36),(0x151acd7811d5668dac64e4,32,46),(0x8e17d68fc8ffbf9442e4,32,47),(0xaea4fa082408aad8609c2,33,39),(0xc967571b03bcb2103124c,35,40),(0xc619db226c47bbb3ab76,35,41),(0x1d6a724ec6b56ebe1b5444,35,42),(0xd09d150c7566f4ac23c6e,36,60),(0x215008bef6774481205,38,44),(0xb1eb11bb7e1056d0b4148,38,51),(0x1deb0bba65245ce52bb,39,41),(0x1eddc358ba23c301616d,39,42),(0x1250b8ef30aeba7a6b3bfd,39,47),(0x3e3f0cea6496546af4690,39,52),(0x66cc126b24aa6adffe32,40,50),(0xd2168c0b62d2444ebe26,40,51),(0x117c502751e400fa76a706,40,53),(0xec5296cf610cfd4e33603,41,60),(0x143bfa947f58c6af40aeb6,42,46),(0xa5751b9c8642283bc6d514,43,47),(0x3767a8fe2905e5de30691e,44,56),(0xab01ae22a783c8b8123f93,46,53),(0xb5833cd7906f7a4aa407fb,46,54),(0x5a93bf335b0f0193fbdae4,47,56),(0x113371d3b172bee58b6fd,48,54),(0x99aa6d995824d68e775d8,50,60),(0xc87703ed0c8ab065edf7a0,51,51),(0x573112bc59d7f9e4a9ce20,52,52),(0x5c1a7f297b25cabf1a24fe,53,53),(0x2cf2300f1e7a81d920ca356,55,55)]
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
theorem conclusion : AffineWireTree.Solves t969 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N969

namespace W113Vega13.C00.N972
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t972
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t972.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x98e9f03cdbfc8f40cfde58,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13c020533052f041f021d0215020d0a0d]⟩,⟨2,0x2c7f766d384e29e7419ab6,0x210110101100,[.raw 2 0x3dd775f 8 0x133020a04013702]⟩,⟨2,0x1be77cb755609e5af90994,0x100111200,[.raw 2 0x3fdf57f 22 0x13b02022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x3289052525eea6952283ba,0x10110121100,[.raw 2 0x3dd775f 8 0x12e020704013702]⟩,⟨2,0x761a098fdf414890b84016,0x1001010210001,[.raw 2 0x1f77dfd 27 0x131020a3b05370535052f01270a241e230221041f041d02161417]⟩,⟨2,0x67f80f9953dc58beade18e,0x110101021110,[.raw 2 0x35ddf57 8 0x134020a04013102]⟩,⟨2,0x12cb90feb75951622f0a5bc,0x200111100,[.raw 2 0x3fff55f 28 0x13b02323c19374b31012804270196241e1f1e1d0a161e0e0a0d7d17]⟩,⟨2,0x52754cb1d45d1f8868ca00,0x1200110101100,[.raw 2 0x1fd775f 8 0x133020c04013802]⟩,⟨2,0x6002544044684fc09760fe,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x137020133020a04]⟩,⟨2,0x16b0f00913a06a00c091ce,0x1101001020011,[.raw 2 0x177dff5 8 0x13702012e020704]⟩,⟨2,0xd692e32de07aee79c04bc4,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x13c020533052f1423041f021d0215020d0a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t972.length) := [(0x2c1a632fd6e07ad0f561b8,13,18),(0x2eb39c82d3fef5df2eb470,13,39),(0xc447fb412ce09cf216008,13,42),(0x71ba91678478ec154a3c00,13,53),(0xfe527880a58bdb636c1c8,13,55),(0x1b781717dc0f06cf5e34d0,14,14),(0x13c8d9597ce437b74e6ac54,14,22),(0x4438817ad29244cdae61b4,14,29),(0x32f586afb08fd5cd8233c,14,40),(0xfa64e363c5e3056185a68,14,42),(0x43602bb5d06a5fd929419c,15,22),(0x22d6294bd814f4cebf2ba1a,15,53),(0x33e673ee9f1e107bc8d76c,16,16),(0x17184b1ad424615cfabaf4,16,18),(0x72ce723d8d7f6884169d5c,16,22),(0x2c2caf6bb08d112c2b5f90,16,25),(0x15e5eee436a9edd60b1ff8,16,31),(0x18a7eaa04061e069db7f54,16,33),(0x31502fe28c62648acffeba,16,55),(0x4e257207cb1c90fc612724,17,22),(0x79efaa90aefb08b0197cd0,17,35),(0xaf7852b4faec7500d779cc,17,60),(0x44eefd656bf6c21b3cf358,18,44),(0x767c8634a036371d8a45de,19,55),(0xb1c65021226263b7499650,21,29),(0x6dba706d222c98f2cdb894,22,23),(0x188766e41a395ffff779dc,22,25),(0x10f041e3e787e20b2f01b0,22,26),(0x2e257d0da522063520a900,22,33),(0xa4f7267d75e19e6f980fd0,22,44),(0x3363db7e5de12b25033484,23,51),(0x2fc18434a80842c437bd720,24,35),(0x58e7a9f89509ae24a3ba8,25,39),(0x21d181929c5b42f5def888,25,40),(0x99edff6fe0e35ae36e042,25,42),(0x213ab9bd17ec69a3335ca,25,60),(0x371fc130b6b50e14ea0c528,26,35),(0x312f60e40449244c8cea4bc,26,36),(0xae4a9d85c0eaca6840baa,26,47),(0x5774a193b28365f77bd538,26,53),(0x793d13d0820b477763f588,28,47),(0xa182fa2ed73a4b2b30b864,29,29),(0x60fda9739b3c392c4ff7a0,29,32),(0x18bf287cf508464521a01a0,30,31),(0x248d2af2d75635f3e02182,30,51),(0xfbdc38944e816753a55494,30,59),(0xa36f65630bea1da56fd058,31,32),(0x4cc050ed3d2976eb37526,31,41),(0xf60c68a9280f6eb3f4df6,31,42),(0xea3aecb8335a3723cdac,31,51),(0x179002805068e9360c580c,32,60),(0x27e900b0bb850cda8bcbab4,33,35),(0xbf81edf0cc00fed8c4f6,33,39),(0x121de8a3ff6229c7d2eb992,33,53),(0x15a3ceaf1121149292c4cdc,33,60),(0x2ab779a1199687ed2dec0a,35,38),(0x98f355c14c4d719a30a3a6,35,39),(0x608c7c8c040ad087441126,35,41),(0x1b003b8e152b0abd639f6a,36,38),(0x16eb950d010847bb7df252,38,51),(0xedfb600c6458cff170f60,38,53),(0xb3e8545080094388e899,38,58),(0x18383fb4f904b97ab90c32,38,60),(0x2f22d23b42930e9014527,39,39),(0x2bb8abcd6e6c5cb7d34680,39,46),(0x64120203d5ad466562e8eb,39,47),(0x3c7fe66c5662772f591ff,39,53),(0x2d7db235b1de473f6048cb,39,56),(0x11b21c5810b8bef36b6d78,40,45),(0x1044fbf1c378069e69ed6c,40,49),(0x4de830932e1f0a3078817,40,51),(0x12859728d82969e017c363,41,53),(0x5aa654c12d1dcfd8feb,41,58),(0x30d4b813a06e01a5c069f9,41,59),(0x6ce74cf49472e0afca7b,42,45),(0x35fe67f9a09e7f965f2e32,42,51),(0x3afbf46d347cc352af415,42,56),(0x19e7b713a6f139fd6e182e,42,58),(0x4b3b967247b64b84095170,42,59),(0x5030988997a8b02aefd62b,51,51),(0x2e7b2e0f3e769727cc51e60,55,55)]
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
theorem conclusion : AffineWireTree.Solves t972 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N972

namespace W113Vega13.C00.N973
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t973
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t973.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1250311314270639bacb8,0x210110101100,[.raw 2 0x3dd775f 8 0x133020a04013702]⟩,⟨2,0x3af3fd693ab22a2ee3c80,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020704]⟩,⟨2,0xb42956d796f2e4c0b2b20,0x1102111000,[.raw 2 0x3f5f57f 8 0x13a02013c020c04]⟩,⟨2,0x22c38b2f6a000b250eb1a,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c020a3c053a05390a380533041b0216040e1911]⟩,⟨2,0x4e40fdb724668a6ac31ae,0x100121100,[.raw 2 0x3fdf75f 22 0x13b02012a01290128012701261421141a460d01af11]⟩,⟨2,0x7862ebd58ff5884ee67a,0x100111200,[.raw 2 0x3fdf57f 22 0x13b02022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x2fa31daf67d69162ab1e0,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013c02]⟩,⟨2,0x4e196a0286bd8ea5671aa,0x110101021110,[.raw 2 0x35ddf57 8 0x134020a04013102]⟩,⟨2,0x701d334dc371a9e953b0c,0x1200110101100,[.raw 2 0x1fd775f 8 0x133020c04013802]⟩,⟨2,0xbc58e1caf437c6c503406,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x137020133020a04]⟩,⟨2,0x3f68dad9164f61a0750e4,0x1101001020011,[.raw 2 0x177dff5 8 0x13702012e020704]⟩,⟨2,0x283fb01948b3ec706386e,0x110101201110,[.raw 2 0x35ddf57 33 0x4b3c02ac3b7d377d35022a172702de2404a6233c21141f461d321603c219013102]⟩,⟨2,0x536d00b4b1215663350dc,0x1101121000,[.raw 2 0x3f5d77f 21 0x13a02053c0a3b0537052f052d02160210060d0a11]⟩,⟨2,0xa9497400679c93ed087e,0x1001010120001,[.raw 2 0x1f777fd 8 0x131020134020a04]⟩,⟨2,0x3551684fabe5d359d316,0x110101020011,[.raw 2 0x35ddff5 8 0x138022404013902]⟩,⟨2,0x2bdd0251436c6f23fa5ca,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13202013c02]⟩,⟨2,0x30164632c48d22b7dd0a,0x1110010200111,[.raw 2 0x15f7fd5 27 0xa3c053705350531052f0a240a23142202160410040e1417013a02]⟩,⟨2,0x3a9f3562f6424a7296d7c,0x100211100,[.raw 2 0x3fdfd5f 27 0x13b027d3c6437012a07290628062701c8230a1f3c16141302c515]⟩,⟨2,0x120cfe0df22f6525c0086,0x1110010020111,[.raw 2 0x15f7fd5 21 0x53c0a3b0537052f052d02160210060d0a11013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t973.length) := [(0xb99e69e51108f06e70a92,3,40),(0x24154a9a441b7a3a9ec00,10,39),(0x25e5bf877d5a5eac841cc,14,14),(0x31f112957991417f45092,14,47),(0x128820bca9ed912726cbbe,15,53),(0x53666fec9c502113422d4,16,16),(0x2fc25a3dcee56cdce6348,16,18),(0x6fc6fe485b8a769a672a4,16,22),(0x12fafbde29ada8e7d91896,16,44),(0xdef2b65d86fb6a6dd8b5e,16,53),(0x2ef29cd2c4298d0a926d8,17,22),(0xe8ecec1ea174acea68748,18,34),(0x174f33b8486011545474cc,18,59),(0x3e6137b0e2ad81b48aeb4,19,22),(0x6c9ecfa7e3d515032d178,19,55),(0x498a717b4a4b5127b9bbc,20,21),(0x24e981cedf77effaedff1c,20,35),(0xa368939eb43145bc661e0,20,53),(0x9dfca77956c30d5b9e348,21,29),(0x2298c4a0c2c9524ca668,21,39),(0x6f24b1e7448d13827a28,21,54),(0x5fcec5a1eb1c586e8d414,22,26),(0x6479453d7aeb8d7791610,22,52),(0x6cfcf7c7c3c8f42b6fc5e,22,55),(0x22b7c49189a84d36a46e84,24,35),(0x23553b83b8135ed1772562,24,47),(0x103540d0f3124752855ba,25,39),(0xff13e921284ef4fd7296,25,40),(0x120ff4cece94aa5696d2,25,42),(0xfd35cae3bf93016df7b4,25,45),(0x27e5f574678adf5536940,25,50),(0xb1a5c5316d6307bfd0e2c,25,51),(0x2deddd9f041b29c389cde,25,54),(0x7aa40954c4f8aebae0a12,26,47),(0x7ebc1dc265232c8123de2,26,50),(0x3a39a96bd9f1b8905b6ec,26,53),(0x37f2d99fde1173352ad14,27,47),(0x35d416256c0ae11692bdba,28,59),(0x1f0b16471be227ac39130,29,29),(0x371695c9de0e86c0024898,29,35),(0xf5d7bbdc936ea5edec26,29,39),(0x9bd4637d4ae5a608e62a,29,42),(0x37025cca125d0e07f54c4c,29,53),(0x14c1f49f92880d40030e94,29,55),(0x1ab94cc0c7f18067879b0,29,56),(0xedf24e181ee87a49a98c8,30,36),(0x420ece3bdc8fe6e8a5cb2,30,45),(0x25f53d167dc954678a4a96,30,51),(0xad874dea0f6d9c59a42e2,30,59),(0x179100bd5dc3bef811af50,31,36),(0x101aef85f1a51d16b2c18a,31,46),(0xba51f5ae4d1840b4fdce,32,45),(0x1e31acaa5058a39426d22,32,50),(0x75f8fb0f9d9f65fcdbb64,33,53),(0xf8892a7eac945d6c9dfe,36,42),(0x11901fc61f0afe069dae8,38,53),(0x9318ddad757edee6968,39,39),(0x98d8fef7ed6b53a3e1ec,39,46),(0xb2167e72d1a255e2d352,39,47),(0x4493ad7fa433a8ad3220c,39,56),(0x335f290eaa220a37b10d,39,58),(0x5123e9351311223aad499,40,49),(0x7acf8ee442aad6166288,40,51),(0x2496a5bc62d56596a9a0,40,59),(0x199d3458d1218412bf4fb,40,60),(0x4d7a041aa9c6d5702638,41,51),(0xf8b3590109aa07ec371a,41,53),(0x1e2da84ca2013af8e7943,41,58),(0x5c41d1505081be9ed545,41,59),(0x281c112d0292d4a3c415,42,47),(0x1f45af3add079159550eb,42,60),(0x112f9fd80430d00ebe3efa,45,60),(0x1ed22f829c84dfb8e23d1f,55,55)]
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
theorem conclusion : AffineWireTree.Solves t973 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N973

namespace W113Vega13.C00.N974
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t974
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t974.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x33cfd,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020704]⟩,⟨2,0x271a6,0x210110101100,[.raw 2 0x3dd775f 10 0x13b0133012e06013702]⟩,⟨2,76675,0x110101021110,[.raw 2 0x35ddf57 10 0x13b0134012e06013102]⟩,⟨2,57533,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013b02]⟩,⟨2,0x1cec4,0x1101211000,[.raw 2 0x3f5dd7f 14 0x13a02013b012f012d022302010a]⟩,⟨2,21580,0x1001010121100,[.raw 2 0x1f7775f 8 0x139020138022404]⟩,⟨2,0x1e9dd,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x13702013b0133012e06]⟩,⟨2,80624,0x110101020011,[.raw 2 0x35ddff5 8 0x138022404013902]⟩,⟨2,0x23f80,0x1201111000,[.raw 2 0x3f7d57f 12 0x13a02013b012f012d020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t974.length) := [(15217,0,0),(30277,0,1),(30413,0,2),(30425,0,3),(30473,0,4),(30354,0,5),(30426,0,6),(30412,0,7),(30436,0,8),(30531,0,9),(30392,0,10),(30379,0,11),(30500,0,12),(14495,1,1),(30744,1,2),(31046,1,3),(30742,1,4),(29881,1,5),(30665,1,6),(30717,1,7),(29951,1,8),(31310,1,9),(30065,1,10),(30176,1,11),(30981,1,12),(0x41c0b,1,22),(0x32cbb7,1,35),(0x170b18,1,53),(15225,2,2),(30360,2,3),(30303,2,4),(30566,2,5),(30345,2,6),(30439,2,7),(30517,2,8),(30253,2,9),(30557,2,10),(30430,2,11),(30414,2,12),(15116,3,3),(30215,3,4),(30662,3,5),(30345,3,6),(30379,3,7),(30619,3,8),(30087,3,9),(30639,3,10),(30546,3,11),(30272,3,12),(49108,3,36),(0x36dcc4,3,45),(0x211f47,3,47),(0x9c159,3,49),(15208,4,4),(30553,4,5),(30372,4,6),(30293,4,7),(30551,4,8),(30234,4,9),(30468,4,10),(30505,4,11),(30275,4,12),(15122,5,5),(30534,5,6),(30541,5,7),(30234,5,8),(30746,5,9),(30262,5,10),(30370,5,11),(30595,5,12),(15208,6,6),(30367,6,7),(30537,6,8),(30254,6,9),(30481,6,10),(30502,6,11),(30310,6,12),(0x2b150,6,51),(15216,7,7),(30503,7,8),(30312,7,9),(30522,7,10),(30446,7,11),(30373,7,12),(0xbf530,7,45),(0xc6d14,7,51),(0x4fa4c,7,58),(15126,8,8),(30720,8,9),(30303,8,10),(30365,8,11),(30579,8,12),(14924,9,9),(30689,9,10),(30556,9,11),(30096,9,12),(15187,10,10),(30330,10,11),(30630,10,12),(0x273c59,10,45),(15233,11,11),(30448,11,12),(15148,12,12),(23349,13,22),(0x66a8c,14,47),(0x5daae,14,58),(17693,16,22),(0x115a91,20,35),(10764,22,22),(0x3681d,22,44),(0x69453,22,45),(0x66cef,22,47),(0x67d2b,22,52),(0x47ffc,22,55),(0x2e3c8,24,35),(14846,25,39),(0x21a39,25,51),(0x57ee3,26,35),(64308,27,58),(0x19113,29,31),(0x2903f,29,35),(2975,29,39),(0x1d4f3,31,34),(12904,31,39),(0x46ba3,31,51),(85923,32,47),(0x1c443,33,47),(0x28a5e4,34,35),(88652,35,44),(0x3b2b73,35,45),(0x3d9cc,35,47),(0xe1d6d,35,49),(0x35855,35,55),(52468,35,57),(0x2fe6ed,36,45),(0x381792,36,46),(0x650af,36,52),(0x29bd0,36,56),(61928,39,46),(11852,39,47),(34050,39,52),(52459,39,56),(10434,40,49),(7581,42,46),(0x2cb11,43,47),(45831,44,45),(0xc0673,44,47),(0x2ee51,45,45),(0x2304a,45,46),(0x91682,46,49),(0xe1c75,46,58),(0xa946f,47,51),(0xc65cf,47,52),(0x14c9a4,47,54),(0x7d263,49,49),(0x12806f,49,53),(0xe8ffe,49,58),(0x2eeba,50,52),(0xa8fdb,51,51),(80399,51,52),(0x20db0,51,53),(0x388b3,51,57),(0x7f4b7,51,58),(0x17017f,52,53),(0x1b232b,53,56),(0x28b40,53,57),(0x499ce,55,55),(0xa239a,56,58),(0xa7426,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(55227,![0,1,-1,3,2,-1,-3,-2,-2,-2,0,4,4]),(90939,![1,1,3,0,-1,-1,-1,-4,0,3,-1,1,-1]),(1116,![4,40,-8,-16,-9,15,-7,-7,13,-24,11,6,-14]),(354,![12,22,21,4,-19,-15,-13,7,1,6,25,-37,40])]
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
theorem conclusion : AffineWireTree.Solves t974 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N974

namespace W113Vega13.C00.N975
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t975
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t975.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1d45b11c98fa05d7ff1658,0x1000100120100,[.raw 2 0x1fdf7df 10 0x12f0201380207020306]⟩,⟨2,0x16cff050dfda554d47c6f4,0x1000200110100,[.raw 2 0x1fff5df 12 0x12f02013902090207020308]⟩,⟨2,0xbe210a059ce1d84a1b36,0x111011020011,[.raw 2 0x3575ff5 8 0x138020704012c02]⟩,⟨2,0x931dbd863b69c7ee9c112,0x111001020011,[.raw 2 0x357dff5 8 0x13802012c020704]⟩,⟨2,0x2f5efda595f7d9f7d1106,0x111001021011,[.raw 2 0x357df75 10 0x138020304012f020704]⟩,⟨2,0x30cea00e3aaba0b3dc716,0x1000100210100,[.raw 2 0x1fdfddf 35 0x12f024b3901c838193664337d31322e02280827019623321f28191e1602de0301e11b]⟩,⟨2,0x73fd084174a792de59568,0x1101001020011,[.raw 2 0x177dff5 8 0x13702012e020704]⟩,⟨2,0x6c944e85edd5c3f231b56,0x1201001010011,[.raw 2 0x1f7ddf5 28 0x137024b3902c5334b3102c52e01fa2d02290d2701fa23500d04bf13]⟩,⟨2,0x3a4453bacc9a8b2c5cf52,0x110101000112,[.raw 2 0x35ddfd7 27 0xf39053605340533052f052e022102160215040e14150131020304]⟩,⟨2,0x51b361f46af94cd69e876,0x110101200110,[.raw 2 0x35ddfd7 29 0x3239323805340a33322f052e232b02270a23101e12155f170131020304]⟩,⟨2,0x142a3985ae85252a8a8ae2,0x110101001112,[.raw 2 0x35ddf57 23 0xa3905360534052c0220021f0416020e0a030f13013102]⟩,⟨2,0x8c2b9837302a945c61670,0x1001200110100,[.raw 2 0x1f7f5df 12 0x12f02090401390207020306]⟩,⟨2,0x6270ee1eaa6b4acf6e400,0x1001200111100,[.raw 2 0x1f7f55f 10 0x12c0209040139020704]⟩,⟨2,0x121edda0dd8b33edeabb2,0x1001010110102,[.raw 2 0x1f775df 25 0x5360534053314310a2e052c021a0215060e14130139020304]⟩,⟨2,0x30fef90bcb57d82638dfa,0x1001210110100,[.raw 2 0x1f775df 35 0x1af3802de3104f12f042907270426461e01b41b281a02c018460d08b3170139020304]⟩,⟨2,0x75c4f94b145890ef47808,0x10100121100,[.raw 2 0x3ddf75f 17 0x12e020a370533021f02190218040d0f0d]⟩,⟨2,0x205ddaacaa67c4b0acee6e,0x1001010110002,[.raw 2 0x1f775ff 23 0x131020a3905360534052c0220021f0416020e0a030f13]⟩,⟨2,0x666d63c8d4a609c33d9f8,0x211001010011,[.raw 2 0x3d7ddf5 8 0x138020133020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t975.length) := [(0x93e6dfa953406c0af5f9c,3,41),(0x2a87d52e106c068d472,6,39),(0xa7f3dfd680a426a537a4e,7,39),(0x1835c4aa0ce72774221f90,13,35),(0x2165ad3625b5002931e70,13,40),(0xd9e17f10ae2b2b269335c,13,53),(0xbe1a729da7af1253cd60e,13,54),(0x357de8e7beca1342088f7e,13,57),(0x3025940c003bf35a10700,14,14),(0x38df43f184e258e7ecb9dc,14,22),(0x67b84265cbd440dfdf6be,14,39),(0xa1c0939c547b61f079734,14,43),(0x7362ccbf952e8d2bb94356,14,44),(0x75c0817540cb83a44160ac,14,47),(0x1c2570b8943a18f622ea8c,14,51),(0x73398859dce9ca068123bc,16,35),(0x16ae68a14e119f7c71f80,19,56),(0x8554beaf33e7d3c49cd78,20,46),(0x18ccfd9b539aca8d16602e,20,54),(0x237ed53ca3e0769b3e6bc,21,22),(0x40f5e6b3ae4ae1843dd94,21,24),(0x13373eb2a18c5b0d48c91c,22,24),(0x20f489818bd0f7079448b6,22,52),(0x2600376d7cb52071f355dc,23,46),(0x14997e3f2f19910ee3bac2,23,51),(0x1767c66e6df1f549e16836,23,56),(0x32dd20f1c246aeb5d8fc7c,24,35),(0x60947601f8435ec443546,24,39),(0xd845f717cd9595909f40,24,40),(0x18ccd2737e2ccdd7a6bc12,24,51),(0x5dd6fec1cfa78d109a953e,24,54),(0x1024f565a9bfad7c2c56,24,57),(0x75151152ff070ccd7f7aa,25,39),(0x7dfee28bd1bfe4b4d7b48a,25,49),(0x421a180a6cc14a941f4678,25,54),(0x8bd81ca1df492403e6ed4,25,57),(0x3c5bfbfdac33ff86cafc4,26,54),(0x1e399f144ea7cc888f0b96,26,57),(0x240fd2e575417ee57d478e,27,54),(0x84fecdd23418b5adb986fa,27,57),(0x193494fb1a7a76ffedf254,29,56),(0x1b962a3a564029fc8c5014,30,54),(0xf27265d87f74db4020cd4,30,57),(0x1b01e24bda609256f6b08,31,31),(0xc43e123a3748e57cd89b0,31,45),(0x2e428d2d78d02145f7d9f8,31,51),(0x3b36cba6a74127bbc2ea2a,31,57),(0x196b9c23d243ed378d2e88,35,41),(0x29c2b34bf0554d8d3cc,38,39),(0x1791a00a9929d83d3247f,38,44),(0x1d3c3dea48299bccbec61,38,45),(0x10c34738ec84d1eca235e,38,47),(0x22b1cfa557eaa294d0e4f,38,51),(0x2db7955eb096773c04e65,38,53),(0xaa0a5c6fd4bb822ffbbea,38,57),(0xe3d99756f4395de3cde,39,39),(0xcff214c47140531a6c4b6,39,46),(0x12645b7b958da5a819bc2,39,51),(0x6066dd4c11340f1c776a8,39,52),(0x72834eb00af2458b81034,39,56),(0x39171a1fee6e9189bbeac,40,49),(0x3312ace36b6e0d238545a,40,52),(0x126b8a5d6cffcccb1e2c0,41,54),(0x1d7ff6ace1d6e2cf12957,42,46),(0x120c62e6268d9bc8572ae,42,51),(0xc0ec64ca0a10d15416a77f,43,44),(0x4e36a9eb25ad05b90248a,43,55),(0x639cfb3b29e668fa528f41,44,44),(0xb6b6fd527960152491fc64,46,50),(0x3624a51e70b821f047c5f3,46,57),(0x7064b2fb430e922eaabb90,47,47),(0x337fbb9df5bfeaa53952e5,51,51),(0x8210809ad482ab85659529,52,57),(0x914fc5371e37f2c274276c,55,55)]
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
theorem conclusion : AffineWireTree.Solves t975 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N975

namespace W113Vega13.C00.N978
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t978
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t978.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2e5a7,0x1000100120100,[.raw 2 0x1fdf7df 8 0x12f02013a020704]⟩,⟨2,83218,0x2000110101100,[.raw 2 0x3fd775f 8 0x138020137020a04]⟩,⟨2,72526,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x24dc6,0x110101010200,[.raw 2 0x35dddff 19 0x1390205380537053605340533021908160f0f]⟩,⟨2,0x219d5,0x101201010001,[.raw 2 0x377ddfd 10 0x136020138020a020106]⟩,⟨2,7177,0x110101021100,[.raw 2 0x35ddf5f 12 0x13a01390138060131020104]⟩,⟨2,54550,0x10110121100,[.raw 2 0x3dd775f 8 0x12e020704013702]⟩,⟨2,0x2450c,0x1001010120001,[.raw 2 0x1f777fd 8 0x131020134020a04]⟩,⟨2,19284,0x1001010121001,[.raw 2 0x1f7777d 12 0x13a01380131060139020104]⟩,⟨2,27414,0x2101001010011,[.raw 2 0x377ddf5 8 0x137020138020a04]⟩,⟨2,79550,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x137020133020a04]⟩,⟨2,29005,0x1010210101110,[.raw 2 0x1df7757 10 0x138020a020106013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t978.length) := [(7381,0,0),(16098,0,1),(14418,0,2),(16572,0,3),(16359,0,4),(15936,0,5),(15231,0,6),(15197,0,7),(15801,0,8),(16114,0,9),(15221,0,10),(15199,0,11),(15526,0,12),(7564,1,1),(16172,1,2),(14198,1,3),(14745,1,4),(15202,1,5),(15781,1,6),(16731,1,7),(15265,1,8),(14674,1,9),(15663,1,10),(16297,1,11),(15248,1,12),(6825,2,2),(17288,2,3),(16867,2,4),(16298,2,5),(14931,2,6),(14883,2,7),(16349,2,8),(16900,2,9),(14927,2,10),(14701,2,11),(15034,2,12),(6530,3,3),(14013,3,4),(15208,3,5),(16309,3,6),(17035,3,7),(15277,3,8),(14978,3,9),(16137,3,10),(15971,3,11),(15018,3,12),(0xc34d4,3,45),(0xd3302,3,55),(7355,4,4),(15381,4,5),(16084,4,6),(15958,4,7),(15228,4,8),(15271,4,9),(15938,4,10),(15634,4,11),(15485,4,12),(7349,5,5),(16005,5,6),(16127,5,7),(14740,5,8),(14474,5,9),(16286,5,10),(15966,5,11),(16572,5,12),(7644,6,6),(14714,6,7),(16076,6,8),(16455,6,9),(15210,6,10),(14998,6,11),(15153,6,12),(79639,6,39),(0xd0ec8,6,49),(6945,7,7),(16090,7,8),(16123,7,9),(14772,7,10),(15374,7,11),(15577,7,12),(7383,8,8),(14529,8,9),(16333,8,10),(16001,8,11),(16577,8,12),(7297,9,9),(16903,9,10),(15597,9,11),(16912,9,12),(7544,10,10),(14730,10,11),(14755,10,12),(7999,11,11),(14933,11,12),(6875,12,12),(0x15c5cb,13,35),(0xe374c,13,56),(27966,14,22),(0x2ca76,14,47),(0x4f166,14,55),(41771,15,56),(0x33086,16,35),(0x443d0,20,35),(0x188e0,20,56),(6158,21,39),(0x420a6,21,46),(0x1a9ee,21,51),(40174,21,54),(0x1c8be,22,46),(15518,22,51),(0x7222f,22,54),(0x31fd2,22,57),(0x5487c,24,35),(11966,24,47),(0x54e85,24,54),(64184,24,56),(0x38c93,25,35),(11548,25,39),(8039,25,47),(0x8f296,25,53),(0x65766,25,54),(30023,25,55),(98928,26,56),(8198,29,46),(0x4ebfc,29,51),(0x609d3,29,52),(0x75ef6,29,57),(0xb079e,29,58),(10630,31,39),(29739,31,45),(0x434b8,31,51),(48724,35,38),(29239,35,41),(0x12b7ff,35,43),(0x27c7a,35,46),(0x82cda,35,47),(0x12e44f,35,51),(0x2351fa,35,52),(0x6fc62,35,57),(38990,39,46),(58409,39,52),(0x1c9dde,43,56),(0x1c911,45,52),(0x861a8,45,56),(0x2bf59,46,46),(0x6eed3,46,54),(0xffef0,46,56),(0x1c7fb9,47,52),(0x4d93e,47,54),(0xbcdca,47,57),(14510,47,58),(66523,49,53),(0x79a08,49,55),(0x142710,51,53),(0x63ee6,51,55),(0x810da,52,53),(0x2d95c,52,54),(0x1b372,52,55),(0x4f294,52,56),(0x1da841,53,57),(0x1d9528,53,58),(0xcaffe,54,54),(0xa252d,54,57),(0x11393f,55,58),(0x6978c,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1477,![17,12,27,0,-16,4,-7,-40,4,1,-7,2,5]),(274,![2,29,-15,-5,-10,0,-19,11,0,-34,-27,40,-11]),(840,![8,-13,3,-31,-15,18,-3,10,18,20,-14,-5,-40]),(386,![22,-23,40,-40,-25,-22,20,29,-22,-31,23,15,16]),(366,![40,-8,-9,8,6,-9,-9,11,-9,6,-23,-12,9])]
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
theorem conclusion : AffineWireTree.Solves t978 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N978

namespace W113Vega13.C00.N979
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t979
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t979.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x13caa4d1a398432,0x110201011001,[.raw 2 0x35fdd7d 10 0x13502013a0209020106]⟩,⟨2,0x37f4611078aa30,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x3b333f8ee81c1c,0x1001210100110,[.raw 2 0x1f777d7 10 0x13a0209020106013502]⟩,⟨2,0xf0fc9703ff708e,0x1001010120001,[.raw 2 0x1f777fd 8 0x131020134020a04]⟩,⟨2,0x9f8e9a1cc3c26a,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x137020133020a04]⟩,⟨2,0x93d533f2a64fd4,0x2101001010011,[.raw 2 0x377ddf5 8 0x137020138020a04]⟩,⟨2,0x383f46672a1772,0x1101001020011,[.raw 2 0x177dff5 8 0x13702012e020704]⟩,⟨2,0x4356827c3b10e2,0x10100111200,[.raw 2 0x3ddf57f 21 0x12e020538053705360534053302190216060e0f11]⟩,⟨2,0x419cdbd7979454,0x110101020100,[.raw 2 0x35ddfdf 10 0x1390201310203020106]⟩,⟨2,0x7d8691c77c4550,0x110101010200,[.raw 2 0x35dddff 19 0x1390205380537053605340533021908160f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t979.length) := [(0x59cda6a5752c1bc,3,29),(0x9e5ffbc26c73cc0,3,43),(0x122fbb20752528c,3,47),(0x167b6b60689d3e22,3,49),(0x2919a56a47f717c,6,29),(0x8bdbdfedc09e2,9,39),(0x489e4fb8962df8,13,14),(0x63b552069ea0f4,13,25),(0x5916bbadd3600d4,13,35),(0x4a8a1065e244ef8,13,54),(0x26f4cc3d9229a60,13,56),(0x25db52cb7c5b3d8,13,58),(0x2d6bd06bcaa6d4,14,14),(0x685dd164e917a8,14,22),(0xa36d962a52a0ec,14,29),(0x506fe57bf64aa,14,40),(0x8b96c86c5a24fc,14,49),(0x5b2f7e5a54c32a,14,53),(0x80fb6da15916e6,15,55),(0x17fef3919b4c202,16,55),(0x1f47ef93e8ecc4,20,39),(0xff6c64e445e8ee,21,57),(0xf711e680bea66,22,39),(0x7422feb6c7abb8,22,55),(0x4d24bd29f44504,24,24),(0x797932156c9fe6,24,56),(0xf96875b72c3dac,24,58),(0x1f9ad57f71ca7f8,25,35),(0x20d8faf8bcae62,25,39),(0x2080e647ec31c34,25,49),(0x13d975f4c751698,25,51),(0x38b6add05ee71b4,25,54),(0x415ed99051bcf6,26,54),(0x14589407225a13e,26,55),(0xa2ddcf2e254efe,27,58),(0x3ca125aacac1bc,29,31),(0x202cc2e9c535cf0,29,35),(0x1ef4180a5c8ba0,29,39),(0x16a7087329396f4,29,53),(0x379e14854b25f20,29,54),(0x1bf3d93d431bd32,29,56),(0x195259a3ff8d280,29,57),(0x344e154fe91eae8,30,35),(0xbd862160b4aaf8,30,58),(0x194fd562bb7a434,31,35),(0x12d221dcba9eb5e,31,45),(0x225104c56a6d054,31,57),(0x5303e980c2d51a,31,58),(0x1f457ff424ee82a,33,55),(0x9e99ef3d1b41110,35,51),(0x5adace7229b0a00,35,53),(0x7933a5b2cfba5f2,35,54),(0x143fe253287e2280,35,57),(0x190fdeecb54d4,38,58),(0x4c4faf20720e5,39,46),(0x583eb95838b494,39,52),(0x386b6db034463,40,52),(0x4d3bed4071e7e,43,52),(0x1088517e8aae6a3,43,55),(0x372343fd5bacb88,43,56),(0x112fa0e217fe29c,44,46),(0x54f7a21d955f9e6,44,57),(0xfd876110166c0e,45,45),(0x4797b4fe092229a,45,53),(0x10ced52b90cc13a,46,47),(0x4b72374e40f07cf,46,54),(0x30dc028144ab1ba,49,54),(0x48ec271e7b6fed7,49,56),(0xe96e9b7266c36,50,57),(0x21c730d2f0e4c6e,51,51),(0x1448d2bc66be9f4,51,52),(0x571ddd9243af0a,51,53),(0x696ed9191bae89,51,54),(0x2a62504312981fc,51,56),(0x17bbbcba234fbce,52,53),(0x497bdeaf72fb368,52,54),(0x1e237599868043b,52,55),(0x591f79ae007a03,52,57),(0x9a87fd8a0b31a2d,54,57),(0x1bfa6cdab417946,55,55),(0x471d6c5423008dc,56,57),(0xc0cdfa4005b085,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t979 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N979

namespace W113Vega13.C00.N981
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t981
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t981.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x61a33c95435233cf71c414,0x10100111200,[.raw 2 0x3ddf57f 25 0x12e0205390a380a370a360a340a33021a021902150e0e2315]⟩,⟨2,0x1b5f7e8ac4286b94d090ba,0x10100121100,[.raw 2 0x3ddf75f 17 0x12e020a370533021f02190218040d0f0d]⟩,⟨2,0x1021ea1f3c975f2ab98064,0x110201011001,[.raw 2 0x35fdd7d 21 0x13502053a05380533052f041d02190214020e0a11]⟩,⟨2,0x7bd97d35e3788aaa2eb000,0x1002010101110,[.raw 2 0x1ff7757 8 0x13a020136020a04]⟩,⟨2,0x1f138d3d5c4467737cace0,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x32b5524a284e87a0525e5e,0x2000110101100,[.raw 2 0x3fd775f 8 0x138020137020a04]⟩,⟨2,0x30b1f70e2fbe1f64826096,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13802012902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17]⟩,⟨2,0xd53923d76e66486ababc6,0x1001010101210,[.raw 2 0x1f77777 21 0x13a020a3605350a2f0a2e0a23041f040e020d0f11]⟩,⟨2,0x53101f1f1b02522e0a2f50,0x1001010120001,[.raw 2 0x1f777fd 8 0x131020134020a04]⟩,⟨2,0x7e497ae2c3cbb13912742,0x1001210100110,[.raw 2 0x1f777d7 21 0x53a05380533052f041d02190214020e0a11013502]⟩,⟨2,0x15bc1ceb76dc927292ebd6,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x137020133020a04]⟩,⟨2,0x689f71dc6a8ad273648e8,0x112101010001,[.raw 2 0x35dddfd 8 0x136020a04013a02]⟩,⟨2,0x1ce9b83019bf5b75c39fea,0x110101010102,[.raw 2 0x35ddddf 21 0xa3605350a2f0a2e0a23041f040e020d0f11013902]⟩,⟨2,0xb3c5ba0931306d1f80c5c,0x110101210100,[.raw 2 0x35ddddf 17 0x533052f0420021d0215020d0a0d013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t981.length) := [(0xf29a83f49810aeadbceca,6,39),(0x906e239f4baa58a9fbea,6,40),(0x10705af55cc19eaa811338,13,13),(0x72d644445a464c4ee4e2bc,13,35),(0x39a4664997e288236e3972,13,55),(0x29ddb27306e5289980f068,14,16),(0x75e1819c48c1e7a8629c0,14,18),(0x41a3ac4c0ec095beb02240,14,22),(0x1719c04dc3483ab266f9b8,14,31),(0x1c64d25379382a67ccdeec,14,32),(0x3da2727dbb19ce71d54500,14,33),(0xe7c88615b72198d818c0e,14,39),(0x3312b1da1bdbf19e5e1f6,14,42),(0x63c02a0c031a5a629aad38,14,57),(0x38f801c601b727d1c8a91a,15,44),(0x271c232dcd27de151f5b40,15,56),(0x8ae349ae3a24fa52985ab4,18,52),(0x48a87bea8e61bb9ee7d56e,19,58),(0xc0edfec1eb7cd20d84b7c0,22,53),(0x8142f8722c61ac99f44a4,22,54),(0x1307c1031db1d82269e51c,22,55),(0xa637288c75e8cc2ad7f388,22,56),(0x4db79d609e33c7e69f7904,24,46),(0x4ff14c4efdee4de386b24,25,25),(0x112c325784bbbf31b4a954,25,35),(0x57ec86ded08e105aa73a,25,38),(0xc986ba5836fd655f696d4,25,48),(0x284c4ef571bf8116e9b1d8,25,49),(0x2593d37e32ca4ead10ae88,25,51),(0x1395b18c28cce1a82b6d790,26,35),(0x388dd833100759aa6a6a16,26,51),(0xcba84768c4174270e42e8,26,52),(0x12b699b072bb7497bc34f8,26,54),(0x4f7a0354fd8d75de4f9218,26,55),(0x164f1cd0ef053cb30320c30,26,56),(0xdb41f8c6e952c6e428df06,26,58),(0x6e1b5ad519f384c4a771e,27,54),(0x50e2c750a4a3daa8f74aba,28,52),(0x1c516899dfc93f92e92574,28,54),(0x1c65eaf85daf4e23117cc,29,29),(0x495830f32eee29c213d2,29,38),(0x67b6c205c2e2d63455492,29,39),(0x11238de9d292f03e9639630,29,46),(0x28fb88a7fcab97df06e7ca,30,54),(0x79d6bcdba9aae402ddfd28,30,56),(0x7d1b6a8ca995530acc0e8,31,31),(0x18a5b7893ea66582970f24,31,32),(0xf64903c5d61c7329ac7310,31,35),(0x168d8aee66592479fc40f2,31,45),(0x15d20b3217ee2d01d5d154,31,51),(0x1653a7c1a32d5a85ee12c6,31,56),(0xaaf78ef01fdfd796c89eea,32,47),(0x7140574b539ac5189cadae,32,51),(0x438292b1865aecad48f078,32,52),(0x1050fd36905837ec693c978,33,44),(0x3a9cd5b2465b1e939dd660,35,38),(0x26d14b3be8c8d5d0f18458,35,40),(0x53fb9f45f113483e4c12,38,39),(0x5bff749c59030f77b08d,38,40),(0x5c5374c96fe74b798bc4a,38,47),(0x3f084e254ea415552b3dc,38,48),(0x764c929b94a6e9084988b,38,53),(0x176e60b3725c902113203a,38,56),(0x1e25ac4ccdd3f7d8282040,38,57),(0x63849d930e77bea00024,39,39),(0x1563fa08ef6be55960764a,39,46),(0xd55ce131a967e6e56e942,39,47),(0xd893573a21fb23a83bbf,39,52),(0x85d865e4ce8d49630021f,40,49),(0x10539f1bea2043820b366b,40,53),(0xa2454748bbdf6846579c9,40,56),(0x308e732a8b2838469e3688,41,54),(0x67aa69a1fdacf12257cf2,41,58),(0x11deaee9b5dbce51ee207,42,46),(0x6d38ad38bfc0c576ba764,42,54),(0x45f0f5dc49f0e76fe3347,42,56),(0x312a6da27c0bd82e9e89e7,47,47),(0x3eb74eeca3c8ae43c916b3,51,51)]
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
theorem conclusion : AffineWireTree.Solves t981 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N981

namespace W113Vega13.C00.N982
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t982
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t982.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x6081c6e0e0e2ed39ab1d6,0x110101010002,[.raw 2 0x35dddff 23 0x13a02053905380537053605340533021a061602151413]⟩,⟨2,0x3ba815f6445a0f0ade164,0x10100111200,[.raw 2 0x3ddf57f 25 0x12e0205390a380a370a360a340a33021a021902150e0e2315]⟩,⟨2,0x13675a069149e5173345a,0x2101001010011,[.raw 2 0x377ddf5 8 0x137020138020a04]⟩,⟨2,0x15403c93aebe02a5e64f4,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x137020133020a04]⟩,⟨2,0x30585d00d6d8300cc9136,0x2000110101100,[.raw 2 0x3fd775f 8 0x138020137020a04]⟩,⟨2,0xb1e326540e71d896bce2,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x324bfa5e978e96e6fb582,0x1001010101112,[.raw 2 0x1f77757 23 0x53905380537053605340533021a061602151413013a02]⟩,⟨2,0x146b213b8ceab96b062e,0x1001010120001,[.raw 2 0x1f777fd 8 0x131020134020a04]⟩,⟨2,0x1d902ca87649eef5618f4,0x110101210100,[.raw 2 0x35ddddf 29 0x193a02932f0429012602ac2301be200a1e0a1d641b320d048d15013902]⟩,⟨2,0x404a0c8e3ca39e8c13fe,0x1101011000211,[.raw 2 0x1775ff5 25 0x5390a380a370a360a340a33021a021902150e0e2315012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t982.length) := [(0x13bf8104af00200df9f94,3,21),(0x11ea17b7f83de2b48a9e98,3,26),(0xa940a4e7ba7102ef782c,3,40),(0x8d785ef79576a572ede,3,41),(0x7cf7f26d2f6e2f2e85e,3,42),(0x920077a9eecc4beac94,6,39),(0x20d9418220600e190fc52,13,51),(0x247033ad5f02728dff678,13,54),(0x2972692b2d4aef35c9838,14,14),(0x132e48ac98b21b5c243b0,14,16),(0x1ea95b60f7b600fef768,14,18),(0xb5ea88e7fecb5da05514,14,22),(0x6e210412f44b1c2cba00,14,28),(0x10058fbbe1692d847f28c,14,31),(0x24dba556d10b4e28e95d0,14,33),(0x139c370d2ea57c46a0f3f4,14,35),(0x8e59aa2ea08180f17694,14,39),(0x2c658bf88b07a826b7a,14,42),(0x8235214726638bef5a79c,14,57),(0x33df00eb32a95b779da,15,52),(0x162dd8933c406f28b3510,15,55),(0x7c895598ac86278d516ae,15,56),(0x24fae6fe9baa5e21d5794,17,52),(0x327cf38c654b87337a46e,17,55),(0x26de5d37d3f441689868c,18,35),(0x2eb9d7dd4dae954f4f7a8,18,52),(0x3ab1ae75077689bc05158,20,54),(0x2088a54e69da56ce34a70,20,56),(0x142355d625f0428f1804,21,39),(0x2285de9efdbaa26903036,21,54),(0x747c1b36a6e8cb737d1c,21,57),(0x6af7553e8aeedfcd6de44,22,56),(0x12aea625a720aca14e4ba,22,57),(0x8e1627178cfda93b5d58,25,25),(0x3a4039fd438f9c2ba626,25,38),(0x159585db87847b2d69d6,25,39),(0x404de0b808d9de46f1b98,25,48),(0x4302bc6e2c6512b015828,25,51),(0x1267c6ad06ebeb5f66b0e,25,57),(0x2c553f00d0bee3549794dc,26,35),(0x663c10cd4b9b1bc17a01e,26,52),(0x4211051514ea14fdee290,26,54),(0x15a6be23833101c3802a2,26,55),(0xcf320151a9badc5f603ac,26,56),(0x1222987495f1112cc7316,29,47),(0x3dc4b62d581e987ca58b8,29,56),(0x1602e6dfcc949167c7acc,30,52),(0x19f52a25b269899258d0e,30,56),(0x2358c8a4f9b043f73fb32,31,52),(0xd59870780b8560cfa8c6,31,53),(0xa42891924eca6c9d89d5a,32,51),(0x44358150882a2cd33ef14,32,53),(0x2e5f45f1b7c389c448a7e,32,54),(0x53607a8edcae30f55c12,32,56),(0x13cc444e46d90fa8f1e38,33,54),(0x215eacd5423e4f73ddbb8,33,56),(0x13e316e47aac1bc152c2c,35,39),(0x97503fe15d59c0e0e50c,35,40),(0x40a6bd4de8cafa277de6,35,42),(0x52f1352f79f7c86fa6b6,35,51),(0x2b78aaedec371fc8e84e,38,52),(0x5ff7792167b1a509359d,38,53),(0x5b9f80429ec2dd7fbb28,38,54),(0x43dded4a6c504cc81128,38,55),(0x9b31cfbec6c52ea74ecc,38,56),(0x78183ddef2f2f84a840f,38,57),(0x212a472116a0089cc397,38,58),(0xce325542f5a498a1e16,39,39),(0x1e59e5eda1a7dfac60858,39,46),(0x150a68fd6668b1b56f95c,39,58),(0xa4d98378505ce572bcbc,41,52),(0x1455777db43a29c187440,41,54),(0x611593c7459997281dd0,41,56),(0x112eb18f2356c9c148f0,43,55),(0xc0b2d9e3926691e97c6a,44,46),(0x6069fca712e1f52e2f7f7,46,54),(0x4ad7e21c04bf030ef08de,46,56),(0x1b646488cf20b67c07dd9,47,47),(0x70062fce3be9989d054fe,51,51),(0x534ac5f61367c1721f7cb,51,52),(0x2820a3c931d699e5fd35d,52,52),(0xbf00496baa154a479166b,58,58)]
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
theorem conclusion : AffineWireTree.Solves t982 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N982

namespace W113Vega13.C00.N985
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t985
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t985.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xcc57061,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020f3905370533021f02190218040d0f0f]⟩,⟨2,0x5e93739,0x1000100110200,[.raw 2 0x1fdf5ff 23 0x12f020a390a3705360534053302190216060e1e030f13]⟩,⟨2,0x1de78be,0x110101021110,[.raw 2 0x35ddf57 25 0x539053805352834232e01270621021f02160c0d4115013102]⟩,⟨2,0x7c45b0e,0x20110101100,[.raw 2 0x3fd775f 8 0x137020139020c04]⟩,⟨2,0x64f495,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1370201360223020c020108]⟩,⟨2,0x76ed63b,0x110101020110,[.raw 2 0x35ddfd7 23 0x19390a3814371434142f021e021b060d23110131020304]⟩,⟨2,0x4952f7c,0x10210101100,[.raw 2 0x3df775f 10 0x137020136020c020106]⟩,⟨2,0x64d5ad9,0x1001010120001,[.raw 2 0x1f777fd 25 0x131020539053805352834232e01270621021f02160c0d4115]⟩,⟨2,0x399e995,0x1101201010011,[.raw 2 0x177ddf5 10 0x136020c020106013702]⟩,⟨2,0x1eec619,0x1121001010011,[.raw 2 0x177ddf5 8 0x139020c04013702]⟩,⟨2,0x4f75fe3,0x1010210101110,[.raw 2 0x1df7757 27 0x5380a37052c0a240219021602140210020d0a030a011417013602]⟩,⟨2,0x212e9e4,0x101201010001,[.raw 2 0x377ddfd 27 0x1360205380a37052c0a240219021602140210020d0a030a011417]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t985.length) := [(66801,0,0),(0x20a52,0,1),(0x204bf,0,2),(0x20a6e,0,3),(0x20e30,0,4),(0x20b43,0,5),(0x20b5f,0,6),(0x21052,0,7),(0x20ad0,0,8),(0x20870,0,9),(0x207ca,0,10),(0x20899,0,11),(0x20a4e,0,12),(66915,1,1),(0x20ea5,1,2),(0x20ae4,1,3),(0x20740,1,4),(0x20bd3,1,5),(0x20b6f,1,6),(0x205b2,1,7),(0x20bf8,1,8),(0x20e44,1,9),(0x20c9e,1,10),(0x20ba9,1,11),(0x20b62,1,12),(0xaa77999d,1,35),(65985,2,2),(0x20af0,2,3),(0x20ffb,2,4),(0x20bfc,2,5),(0x20f4c,2,6),(0x20dc7,2,7),(0x20c37,2,8),(0x205d7,2,9),(0x209cd,2,10),(0x209b0,2,11),(0x205e7,2,12),(66956,3,3),(0x20a4f,3,4),(0x20ac8,3,5),(0x20ae6,3,6),(0x20ae7,3,7),(0x20b0f,3,8),(0x20ae0,3,9),(0x20b0b,3,10),(0x20af8,3,11),(0x20ae1,3,12),(0x5e0a413,3,24),(0x456a4b97,3,26),(0x280deff6,3,28),(0x17f5bf58,3,29),(0x49b313f,3,40),(0x2e1ecc43,3,43),(0x39362af3,3,49),(0x40f8c,3,51),(0x455602d5,3,54),(66377,4,4),(0x20a72,4,5),(0x20849,4,6),(0x2079a,4,7),(0x209dc,4,8),(0x20ded,4,9),(0x20bc0,4,10),(0x20cf5,4,11),(0x20f88,4,12),(66960,5,5),(0x20aba,5,6),(0x208be,5,7),(0x20b3f,5,8),(0x20cf1,5,9),(0x20b42,5,10),(0x20998,5,11),(0x209b5,5,12),(66698,6,6),(0x205d9,6,7),(0x20ac3,6,8),(0x20e1f,6,9),(0x20d1d,6,10),(0x20b9c,6,11),(0x20b09,6,12),(0xd51e9af,6,51),(67302,7,7),(0x208c5,7,8),(0x20ae6,7,9),(0x20972,7,10),(0x20d99,7,11),(0x21034,7,12),(0xb4b5e929,7,35),(66985,8,8),(0x20d08,8,9),(0x20b5b,8,10),(0x209a5,8,11),(0x209c2,8,12),(67549,9,9),(0x20b6a,9,10),(0x201b5,9,11),(0x206b0,9,12),(67260,10,10),(0x208fd,10,11),(0x209ec,10,12),(67713,11,11),(0x208c3,11,12),(66706,12,12),(0x5575067,14,36),(0x34cc37e3,14,50),(0xee81fa0,14,51),(0x22f32fae,14,56),(0x1e1c3ba,16,55),(0x1044d1a1,20,35),(0x12f14823,21,51),(0xf747a,22,39),(0xadcc918,22,52),(0x27d55b8e,22,56),(0x1e33a38a,23,35),(0x1965ccfd,24,35),(0x442cd30,24,56),(0x5b8b7a,25,39),(0x1f60d70,25,51),(0xd486877,25,54),(0x19b3815,29,52),(0x37624670,29,54),(0x2b2306a0,29,55),(0x6714b1,31,39),(0x2ae5c67,31,51),(0x1a6b00f8,31,55),(0xbb728cd,31,57),(0x426220d4,34,44),(0x1152b1f,34,54),(0x75cbfc33,35,36),(0x2550a6c,35,39),(0x17377da,35,41),(0x5680d7a7,35,51),(0x262c0618,35,52),(0x61281fc7,35,54),(0xb11a65,36,38),(0x78d5fab,36,52),(0xb2b634e,36,54),(0xb00913,39,47),(0x3046743,39,55),(0x83ba21c,44,50),(0x1e4ab92f,44,51),(0x9a3ed57,44,53),(0x309a7af5,44,54),(0x6ddbba25,44,55),(0xa84b78e,46,47),(0x1786103a,47,47),(0x1c22779e,47,50),(0x1ce80678,48,54),(0x669caf4a,50,52),(0x31a0c51b,50,54),(0x65e4705,51,51),(0x24d74302,51,52),(0x34615a53,51,54),(0x495c42a6,51,55),(0xbdc91fc5,52,56),(0xd17dcc4,53,54),(0x8ccfbc6,53,55),(0x3e6dc789,54,55),(0x111ddc20,55,55),(0x35eee6ee,55,56),(0x866ba6f7,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x364f6,![4,30,24,0,-8,12,-1,-35,12,29,-12,-14,-40]),(0x1a588d5,![1,-1,-2,0,2,0,1,-2,0,0,4,-3,0]),(0xde6e1,![24,4,40,0,-17,-3,-4,-19,-3,13,-3,-1,-7]),(0xc73e1d,![3,-3,0,0,-1,-1,-3,4,-1,-3,-3,3,2]),(0x3b54a,![33,-33,2,0,-12,-10,-26,40,-10,-25,-34,29,23]),(0x12a2e6,![16,-15,-13,0,-6,4,-4,14,4,39,0,-40,19]),(0xe63c8,![19,22,-15,0,-20,-18,7,37,-18,12,23,9,-40]),(0x256e8,![2,36,31,0,7,-3,-28,-38,-3,11,4,5,-40]),(37813,![28,-32,37,0,-40,-4,-26,-16,-4,28,5,20,40])]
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
theorem conclusion : AffineWireTree.Solves t985 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N985

namespace W113Vega13.C00.N987
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t987
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t987.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xdc05d84b2dcdd0cbc56,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x17e600590a2780b56cc,0x100121100,[.raw 2 0x3fdf75f 22 0x13a0202290128012701261421141a0a0e3c0d01af11]⟩,⟨2,0x3298db53f688b44998e,0x100111200,[.raw 2 0x3fdf57f 22 0x13a02012a01290128012701261421141a460e01af11]⟩,⟨2,0x8c5238811c8784f6d36,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13902012902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17]⟩,⟨2,0xa4c0009fa47d35adbe,0x10210101110,[.raw 2 0x3df7757 10 0x1370201040136020c04]⟩,⟨2,0x503e5f3b369abae11e,0x1101201010001,[.raw 2 0x177ddfd 10 0x136020c040137020104]⟩,⟨2,0xe8af86e440dca8836c,0x101201011011,[.raw 2 0x377dd75 14 0x136020302010601380137013106]⟩,⟨2,0x1adbe361c63faad7cb2,0x1010210100110,[.raw 2 0x1df77d7 14 0x138013701310201080136020304]⟩,⟨2,0x3dcdf946373354fa9e2,0x110101200100,[.raw 2 0x35ddfdf 16 0x1380137013602230801310203020106]⟩,⟨2,0xc0b9a8e2ef92bdf15e,0x110101200110,[.raw 2 0x35ddfd7 32 0x7d3a01963819371933042a012702ac230a1f1e1e3c1d0a1901fa170131020304]⟩,⟨2,0x213ca43b55a874d1f60,0x1001010210001,[.raw 2 0x1f77dfd 31 0x131026e3a37383735062701dc230a211c1f0a1e161d101610131e0101be19]⟩,⟨2,0x469aa40f5d74ab00ca,0x1001010120001,[.raw 2 0x1f777fd 27 0x131020a380f354134322e01270a23041f041d0616020e100d5517]⟩,⟨2,0x1b537713cb9b9d88722,0x1001010121001,[.raw 2 0x1f7777d 19 0x1310203040f3a0538021e021d020e040d0a0d]⟩,⟨2,0x1cee223cd9aeb98a7fe,0x101101020001,[.raw 2 0x375dffd 23 0x136020f3a0539053805370a230216080d0a030a010a13]⟩,⟨2,0x2780774652ba6adad7c,0x101201011001,[.raw 2 0x377dd7d 14 0x136020304013801370131020108]⟩,⟨2,0x7dd3dd1b11be5823c90,0x200111100,[.raw 2 0x3fff55f 17 0x13a020f390a23061d020e020d0a03050d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t987.length) := [(0x7d7c0c262c807c84684,3,26),(0x252d53653ffce286b58,3,30),(0x2e897bb1c447d03037e,3,38),(0x5d0d276173d9a38954c,3,41),(0x294003137b55a729d68,3,42),(0xe04186f7afda2e9304,13,25),(0x1cbd8ec5ec36f95b26,13,39),(0x414b2e05f3b268093d4,14,18),(0x144e3a0c94ff661a1a6,14,39),(0x6bb498dbbc8bf3f384,14,40),(0x1582cec56cd21e4882e,14,42),(0x5f031bae0936a83c14,16,16),(0x12509d5cc54d6486118,16,31),(0x14d0bae9cf99df39418,16,35),(0x4e35f9b53d5b9a17fa0,16,52),(0x542e384bdb84ef07d86,16,56),(0x39b65ab3795e0ad9bb8,17,22),(0xf5b7927f8e7c7e3784,17,29),(0x1a932199512606d52c4,17,35),(0x1e58cd0b55c1d766d62,17,50),(0xf6b49220b58ffb43f4,18,26),(0xbdba7d4c4ab22203ee2,18,52),(0x120847c4f2288c955736,19,58),(0x8e57c57eee79993a9a4,20,58),(0x7630d01f9e0f685551c,21,29),(0xed87c5331708a49632,21,51),(0x1e9a1e3869d67c9a364,21,54),(0x696d4899b2de8f2cfb8,22,26),(0x22cb84fad30d557d174,22,28),(0x3d988edf6406865500c,22,31),(0x369853717d49275b190,22,33),(0x2e92ddbd5921509f16,22,38),(0x7f0603d63a4484bd2,22,40),(0x11eae2d670a408eafd8,22,45),(0x18a1dfa1cbad27aa57e,23,58),(0x1dc61ef408fd484d1ecc,24,35),(0x4737527f8dc38184044,24,58),(0x8e84a9850dd1fc5a1e,25,39),(0x6fce0ead58efc00ad90,26,35),(0xe19fb1ec6f482c7b2ce,27,58),(0x3ca028ab0fb6e5154f8,28,29),(0x10bdad5b5dd7edb3d0ae,28,54),(0xe1392b44fed11400342,28,58),(0x17a52de66f90d26e96c0,29,29),(0x641101d741115ae374c,29,32),(0xd4ef2f26fdc040918,29,38),(0xd9cbef99410443889a,29,39),(0x2860bce5b5ce0295ffe,29,54),(0xf059dfdf38bf68ba1f2,29,58),(0x3c1f609c6ab9c44238,30,39),(0x17878f9d2ad44c53ff4,30,52),(0x24d842bb55702807f9c,31,33),(0xa68fd8db019d2681254,31,35),(0x7067a4e10fe5a3c412,31,43),(0x2e36b0e90eb5a3c5cea,31,51),(0x4e35f9b53d5b9a17fa0,32,45),(0xc825ad827dc0b999dac,32,56),(0x894ae8d44aa614ecb8,33,33),(0x2dd01bb61ec69f15f6b8,33,35),(0x763d59fac0d5716c16e,33,43),(0x3aeb4b1ac921f341888,33,53),(0x499ae7998abdcccbf08,35,38),(0x11afbf7fdb0e6ef4858,35,39),(0x168a180d6dbbf5b568a,35,40),(0xa35e015aef21d8eac24,35,41),(0x1a64fd1008fa18732cc,35,42),(0x1e5a46481de4338bd17,38,53),(0x2c87390703305649264,38,57),(0x863039dc08ba155be,39,39),(0x29991f1f2d0199c5134,39,46),(0xd16fa560420cbdd5ae,39,52),(0x7791c953b87c2dc1c9,39,55),(0x7132cb9181015a7c9b,39,58),(0x734be7e3c00e686989,41,56),(0x368350d7211b9df378f,41,57),(0x11fc5190009c604c977,42,54)]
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
theorem conclusion : AffineWireTree.Solves t987 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N987

namespace W113Vega13.C00.N988
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t988
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t988.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1a477ea091a2b052,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013a02]⟩,⟨2,0x1022149eb8bb2f55a,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013a02]⟩,⟨2,0x60980b81f358e38,0x1000200110100,[.raw 2 0x1fff5df 23 0x12f020a3a053705360533021f041d021902141e030f13]⟩,⟨2,0xd8c2db842b052374,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x1ba79cc5391cebe4,0x10210101100,[.raw 2 0x3df775f 19 0x13702013a013801360134013201310201020f]⟩,⟨2,0x7ab33ab983ca9d4,0x1001010120001,[.raw 2 0x1f777fd 27 0x131020a380f354134322e01270a23041f041d0616020e100d5517]⟩,⟨2,0x280452f2ee9f682e,0x110101200110,[.raw 2 0x35ddfd7 23 0xa390a380537053405331e23081d02150f110131020304]⟩,⟨2,0x2058a647177a6a04,0x1001010210001,[.raw 2 0x1f77dfd 30 0x13102143923381e3705361e3414320127018c230a1f141d02161e034119]⟩,⟨2,0x386b202adb2d16f8,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x13102013a0137013406]⟩,⟨2,0x1cf2ce1ed8a9a7d6,0x1010210100110,[.raw 2 0x1df77d7 14 0x138013701310201080136020304]⟩,⟨2,0x253076c3d9703c7a,0x101201010001,[.raw 2 0x377ddfd 27 0x136020a39053805370535052e0219021602140210020d14011417]⟩,⟨2,0x37b528e21420f84a,0x101201011001,[.raw 2 0x377dd7d 14 0x136020304013801370131020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t988.length) := [(0x15ee44a92e9774448,3,13),(0x9ce85b57770fa118,3,15),(0x25cb9e372c78e2e94,3,26),(0x191d408a9b9804738,3,33),(0x3f2180a0b1149946,3,38),(0x187534d9bb3ef310,3,41),(0x81edef68f28b0a64,6,29),(0x371ed309d2e466a0,9,29),(0x2c54a8b05b0c406,9,39),(0x3a81ff3a3c8afc82,13,53),(0x81b46696605c4798,14,22),(0x186b6c6b881c18d8,14,29),(0x1f244dc76fcad7e,14,51),(0x100cf2901cb3ccdd4,14,53),(0x107ddf3d0af17215e,14,56),(0x10a58c45b71b5ac6c,15,35),(0x8c08a081dcdcab02,15,57),(0x2672474047d56224,18,52),(0x16fab4edad6894c40,19,35),(0xd40a11f5b51ba4e,21,39),(0x852c622db8dad636,21,54),(0xa18586903f28e424,22,22),(0x684c8d54bd7e5da2,22,46),(0xef65debf37054ab2,22,52),(0x474b0d53e76c9c058,22,54),(0x45ecee4c15c99de8,22,56),(0x55d8e4ecc6d5b7f0,24,29),(0x38cc31dfacfa45534,24,35),(0x23c48dc12670e07e,24,53),(0x46165ef331c05ffb4,24,57),(0x833a1d5141de28b8,25,44),(0x42e93c90f04232b0,25,49),(0xc0b6b8a168cb0b44,26,35),(0x428e79dc88bc6768,26,57),(0x17840620243540d10,27,35),(0x2dd55d3662fcb4a,27,55),(0x30cae3efeb8fe2b4,28,54),(0x59ceb35dd8bfafccc,29,46),(0x38f82289246388d42,29,52),(0x198230c8a41ec540c,29,54),(0x10157eb75f5e4b85c,31,35),(0x1c7e2d70d1fc9dc4,31,46),(0x403833fd92fb3b6e,31,47),(0xd2b4cd767c7dbbf6,31,52),(0x20dd2d6b29c33d4e,31,54),(0x117cb7e576a5ab1a2,31,55),(0x16462b21f3106d61c,32,57),(0x4c51c150140d8c0e8,33,35),(0x86a1342aa987184e,33,54),(0x2b3047e17958bb49e,33,57),(0x31a98630f44c20a4,35,38),(0x28d794366e92020a,35,39),(0x43b9efa712fadbea,35,41),(0x695728d9c32aeea6,35,52),(0x2fa41d484ce72,39,39),(0x12c32f56e97e30cf,39,46),(0xc1f327978341cfc,39,47),(0x2226b04bb81a43f0,39,52),(0xf12c0dbb7b6e3d1,39,54),(0x176683f020fc5faf,39,55),(0x16caf491e8c34cb7,41,44),(0x8185230c5aec4c9,42,52),(0x11d6ab1910d667ce9,43,53),(0xb29073374c50f912,43,56),(0x526787c9ffe8e67,44,50),(0x1307d892b5f9cbea5,44,53),(0x2f8443e140bc9a9e,45,53),(0x13bc8599ff41e8389,45,57),(0x365e26d2dfa983335,46,50),(0x11a4fb0539a1d0d9,47,50),(0x298a5880a86a7f392,47,57),(0x1de692421f6525d7,49,53),(0x3489d35fafb01e66c,50,52),(0x14ceef5724e231787,51,52),(0x9580d613d85a6cba,51,56),(0x314606a0f5977abb,52,53),(0x287e7a6ca29bdb6bb,52,56),(0x8221762c06599ca2c,54,54),(0x1c1c2bfb4dae01d,55,55)]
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
theorem conclusion : AffineWireTree.Solves t988 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N988

namespace W113Vega13.C00.N990
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t990
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t990.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1f7b479,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c0205390538021e021d020e040d0a0d]⟩,⟨2,0x1111e7,0x100121100,[.raw 2 0x3fdf75f 22 0x13902012a01290128012701261421141a460d01af11]⟩,⟨2,0x8beded9,0x100111200,[.raw 2 0x3fdf57f 22 0x13902022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0xcbb7f74,0x1000100111200,[.raw 2 0x1fdf57f 15 0x12c0205390538021e021d060e0a0b]⟩,⟨2,0x5bc165f,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1370201360223020c020108]⟩,⟨2,0xdc95dee,0x10210101100,[.raw 2 0x3df775f 10 0x137020136020c020106]⟩,⟨2,0x6f23fc6,0x101201010001,[.raw 2 0x377ddfd 10 0x136020137020c020106]⟩,⟨2,0x56cc5f,0x1101201010001,[.raw 2 0x177ddfd 10 0x136020c040137020104]⟩,⟨2,0x4ff9511,0x110101021110,[.raw 2 0x35ddf57 8 0x134020a04013102]⟩,⟨2,0xcc65d1,0x10210101110,[.raw 2 0x3df7757 10 0x1370201040136020c04]⟩,⟨2,0x37d2a00,0x1010210101110,[.raw 2 0x1df7757 10 0x137020c020106013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t990.length) := [(0x1045ca,0,0),(0x208d9c,0,1),(0x208e59,0,2),(0x2094ed,0,3),(0x209182,0,4),(0x20964e,0,5),(0x2095af,0,6),(0x209d7e,0,7),(0x20954a,0,8),(0x20950e,0,9),(0x2096b6,0,10),(0x209321,0,11),(0x209500,0,12),(0x104b9a,1,1),(0x209497,1,2),(0x2093d7,1,3),(0x209b06,1,4),(0x208e5e,1,5),(0x20953f,1,6),(0x20930c,1,7),(0x208fb6,1,8),(0x208fb6,1,9),(0x209c2c,1,10),(0x20906f,1,11),(0x2093de,1,12),(0x112659a1,1,36),(0x2b855247,1,53),(0x104936,2,2),(0x2093cf,2,3),(0x209b39,2,4),(0x208f82,2,5),(0x2094e6,2,6),(0x20952d,2,7),(0x209039,2,8),(0x209038,2,9),(0x209af3,2,10),(0x20902a,2,11),(0x2093d3,2,12),(0x1049f9,3,3),(0x2094fc,3,4),(0x2093e1,3,5),(0x2093c4,3,6),(0x2093fd,3,7),(0x2093ce,3,8),(0x2093d8,3,9),(0x2093d7,3,10),(0x2093c2,3,11),(0x2093f0,3,12),(0x9ce20d2d,3,13),(0x2b441dce,3,16),(0x21daa3e8,3,22),(0x10c757e51,3,35),(0x5c18fae,3,39),(0xf05130ad,3,44),(0x5cf3d49f,3,45),(0xf86fc209,3,46),(0xd6ee1bfd,3,49),(0x2f2c4681,3,55),(0x35d79b35,3,56),(0x10470b,4,4),(0x2093be,4,5),(0x2095a2,4,6),(0x208e30,4,7),(0x209536,4,8),(0x209510,4,9),(0x20957a,4,10),(0x20975d,4,11),(0x209525,4,12),(0x104b73,5,5),(0x209309,5,6),(0x2098f2,5,7),(0x209569,5,8),(0x209588,5,9),(0x20907d,5,10),(0x2093b4,5,11),(0x2093ea,5,12),(0x1049e1,6,6),(0x20921f,6,7),(0x209370,6,8),(0x20934f,6,9),(0x209411,6,10),(0x2093db,6,11),(0x2093a5,6,12),(0xad8f18,6,18),(0xedb97e3,6,22),(0x8fbf4915,6,50),(0x104940,7,7),(0x2097cf,7,8),(0x2097dd,7,9),(0x208b1a,7,10),(0x2097c9,7,11),(0x2093f4,7,12),(0x104a3e,8,8),(0x20947c,8,9),(0x209270,8,10),(0x209323,8,11),(0x209385,8,12),(0x104a49,9,9),(0x209263,9,10),(0x20931a,9,11),(0x2093df,9,12),(0x104acd,10,10),(0x2094ed,10,11),(0x2093a6,10,12),(0x104903,11,11),(0x2093a1,11,12),(0x104a04,12,12),(0x1a40eca81,12,35),(0x59fbb65d,12,55),(0x7ed1f0a8,13,36),(0x49efbd,13,39),(0x222e1262,13,57),(0x2f1b39a,14,18),(0x5ced4e4,14,22),(0x3da913d,14,31),(0x11da933b,14,36),(0x1b6d123,14,39),(0xb2f9920,14,53),(0x89eee07,16,36),(0x1982c433,16,44),(0x30f17e2,18,52),(0x1ed94135,18,54),(65108,20,39),(0x72f32c8,20,53),(0x1bee9f4d,20,57),(23994,21,39),(0x447f8f2,21,54),(0x14b6ff0,22,31),(0xff860da,22,52),(0x21e18741,22,54),(0x35ff31,23,39),(0x39e0756,23,57),(0x253cc888,24,35),(0x3a99eb6,24,57),(0xcbd5df,25,25),(0x480e14ad,25,35),(0xa7f141,25,39),(0x6850d0b,25,51),(0xd46d8b5,25,57),(0x18f983,26,39),(0x5fb3361,26,57),(0x6a8b54,27,39),(0x10d84ca,27,57),(0xdb90d9,29,39),(0x129dc39c,29,57),(0x7356f62,31,31),(0x179b38d4,31,35),(0x1134939,31,39),(0x7f6084b,31,53),(0xd2124281,35,36),(0xc1660b97,35,51),(0x71bb33bc,35,52),(0x1fe5a4b1,35,54),(0x73e9c4e2,36,52),(0x112e60fd4,36,57),(0x3691d,39,39),(0x4c6d1c2,39,52),(0x269d0309,44,44),(0xf7ab03e,47,51),(0x15b8d67e,50,52),(0x41d6d55,51,53),(0x262a7a9b,51,55),(0x2e3aef0c,52,53),(0x4f09e25d,52,57),(0x5429beda,53,54),(0xc4d4e30,54,54),(0x8f554869,54,57),(0x6095a04c,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9c7568,![2,-3,1,0,-2,2,0,3,-1,-2,-4,3,0]),(0xbed42,![40,28,34,0,-28,9,-5,-40,12,12,-29,22,0]),(0x79c91,![22,-40,-28,0,-22,30,-7,34,19,19,-36,7,0])]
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
theorem conclusion : AffineWireTree.Solves t990 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N990

namespace W113Vega13.C00.N991
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t991
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t991.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x51a31c4,0x1000100111200,[.raw 2 0x1fdf57f 19 0x12c020538053705340a23021d021b060e0f0f]⟩,⟨2,0x445db12,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020538053705340a23021d021b060d0f0f]⟩,⟨2,0x8949593,0x10210101100,[.raw 2 0x3df775f 17 0x137020239013601340132012f0201020d]⟩,⟨2,0x157a8b5,0x10120101100,[.raw 2 0x3ddf75f 10 0x1370201390134013106]⟩,⟨2,0x689796a,0x10110201100,[.raw 2 0x3dd7f5f 19 0x137020239013601340132012f04230201020f]⟩,⟨2,0x7874a91,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013902]⟩,⟨2,0xc76b03,0x1000100120100,[.raw 2 0x1fdf7df 27 0x12f0241381e352d340f2e02271423081f081d0c16040e200d5517]⟩,⟨2,0x2c7b44b,0x1000100110200,[.raw 2 0x1fdf5ff 29 0x12f0237380f37053623340127142308200a1f0e1d0a16280e5a035f19]⟩,⟨2,0x172bac2,0x1010210100110,[.raw 2 0x1df77d7 14 0x1390137012f0201080136020304]⟩,⟨2,0x41f3b50,0x1010210101110,[.raw 2 0x1df7757 10 0x137020c020106013602]⟩,⟨2,0x1da4629,0x110101021110,[.raw 2 0x35ddf57 10 0x1390134012e06013102]⟩,⟨2,0x776c382,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1310201390137013406]⟩,⟨2,0x5f17795,0x101201010001,[.raw 2 0x377ddfd 10 0x136020137020c020106]⟩,⟨2,0x1da2448,0x110121001110,[.raw 2 0x35ddf57 10 0x1390137013406013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t991.length) := [(0x96724,0,0),(0x12cf51,0,1),(0x12cfcd,0,2),(0x12ceaf,0,3),(0x12cedc,0,4),(0x12cc8f,0,5),(0x12cff8,0,6),(0x12cbff,0,7),(0x12d22f,0,8),(0x12ce1e,0,9),(0x12cd68,0,10),(0x12d17d,0,11),(0x12cb65,0,12),(0x96a07,1,1),(0x12d13a,1,2),(0x12ceb0,1,3),(0x12cfc5,1,4),(0x12ce6a,1,5),(0x12cdfd,1,6),(0x12cdf2,1,7),(0x12c956,1,8),(0x12cc23,1,9),(0x12cd4d,1,10),(0x12cf7a,1,11),(0x12d366,1,12),(0x9694b,2,2),(0x12cecf,2,3),(0x12cddf,2,4),(0x12cbbe,2,5),(0x12cd07,2,6),(0x12cce6,2,7),(0x12d110,2,8),(0x12cb43,2,9),(0x12cba7,2,10),(0x12d282,2,11),(0x12cbb2,2,12),(0x96766,3,3),(0x12cebb,3,4),(0x12cee1,3,5),(0x12ceb2,3,6),(0x12cecd,3,7),(0x12ce78,3,8),(0x12cec7,3,9),(0x12ceaa,3,10),(0x12ce7c,3,11),(0x12ced5,3,12),(0x20bf3d18,3,13),(0x19c1c2b3,3,15),(0x6f03afb4,3,22),(0xfae5364,3,28),(0x1d6ba6a6,3,32),(0x448c86e4,3,37),(0x40e8de9e,3,45),(0x2209a29c,3,46),(0xdd22086f,3,49),(0x967d3,4,4),(0x12cf6a,4,5),(0x12cf16,4,6),(0x12cf53,4,7),(0x12cb2b,4,8),(0x12ce6e,4,9),(0x12cede,4,10),(0x12ce5c,4,11),(0x12d2c5,4,12),(0x96870,5,5),(0x12ce83,5,6),(0x12d00e,5,7),(0x12cd61,5,8),(0x12d059,5,9),(0x12ce45,5,10),(0x12ce79,5,11),(0x12d005,5,12),(0x9676b,6,6),(0x12cf03,6,7),(0x12cd99,6,8),(0x12cf40,6,9),(0x12cb08,6,10),(0x12d19a,6,11),(0x12d17d,6,12),(0x2687607,6,22),(0x172bc58d,6,34),(0x3b3543c,6,50),(0x1e03ccf6,6,51),(0x96747,7,7),(0x12d24e,7,8),(0x12d1b7,7,9),(0x12d581,7,10),(0x12c728,7,11),(0x12c9ee,7,12),(0x96840,8,8),(0x12cbb7,8,9),(0x12ce0d,8,10),(0x12d12d,8,11),(0x12cd9f,8,12),(0x966bf,9,9),(0x12c946,9,10),(0x12d58b,9,11),(0x12d40f,9,12),(0x96967,10,10),(0x12cd7f,10,11),(0x12d047,10,12),(0x96604,11,11),(0x12ca4a,11,12),(0x967e8,12,12),(0x21c59a75,12,35),(0x5c5c7bd4,12,55),(0x9da6f,13,39),(0x4e197e9,14,22),(0x3237b5b6,14,36),(0x12af059,14,39),(0xf8a8be1,14,50),(0x32c76bd,14,57),(0x127df20,16,55),(0x9a9e689,19,47),(0xa055358,20,47),(0x9e429fd,20,55),(0x352eb83,21,56),(0x397bdc,22,38),(0x802c9b,22,39),(0x11d5151,22,52),(0x28ef27c5,22,54),(0x9eb4cc2,22,56),(0x5253c392,24,35),(0xd828c29,24,47),(0x28c75ee2,25,35),(0x3f7ef9,25,39),(0xac642d,25,51),(0x60d909a,28,44),(0x192f8cc,31,39),(0xefbebf2c,35,36),(0x1ecc2ea,35,39),(0xbb83a54,35,49),(0x720043a9,35,51),(0x2dc618fb,35,52),(0x7c248928,35,54),(0xc99584f,35,57),(0x98fcd01,36,43),(0x4e50bc87,36,46),(0x83cbe0f3,36,52),(0x5b35b633,36,56),(0x9dda52,39,46),(0xc53316,39,47),(0x4edc92b,39,52),(0x11db48e,39,55),(0x3b8b3f,39,56),(0x13c9ee,40,44),(0x21156f7,41,44),(0x13ed5932,45,55),(0x263876b4,47,50),(0x1566491d,47,51),(0xb82156e,47,56),(0x73130c24,50,52),(0xd9db63e,50,54),(0xdd82984,50,56),(0x2751fb1e,52,53),(0xd71f9d7,52,55),(0x38a15a5d,53,54),(0x2834784,53,56),(0x35efb93a,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x84a0e,![13,12,40,0,-16,0,-6,-27,0,5,-25,24,-27]),(0x848ef,![19,0,23,0,-13,-1,-8,22,-36,-28,-3,12,40]),(0x3d6e1,![20,-27,10,0,-2,-31,21,-29,17,32,12,7,40]),(0x222d6,![12,8,38,0,-8,-1,26,-40,8,25,8,-20,-19]),(0xac966,![6,-9,-17,0,6,5,-20,9,-3,31,21,-40,7]),(0xac5a6,![14,24,9,0,10,-7,-1,-11,-32,-3,0,-2,40]),(0xcb411,![17,8,40,0,-11,-14,26,-36,14,2,-22,20,-15]),(0x14c185,![11,-3,28,0,-16,-20,-21,21,16,-40,32,-11,-20]),(0x1d8a91,![1,40,19,0,6,-1,-3,-2,-39,-21,0,-1,30])]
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
theorem conclusion : AffineWireTree.Solves t991 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N991

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve991 : AffineWireTree.Solves t991 goal := N991.conclusion
theorem solve990 : AffineWireTree.Solves t990 goal := N990.conclusion
theorem solve989 : AffineWireTree.Solves t989 goal := AffineWireTree.combine t989 l989 goal solve990 solve991
theorem solve988 : AffineWireTree.Solves t988 goal := N988.conclusion
theorem solve987 : AffineWireTree.Solves t987 goal := N987.conclusion
theorem solve986 : AffineWireTree.Solves t986 goal := AffineWireTree.combine t986 l986 goal solve987 solve988
theorem solve985 : AffineWireTree.Solves t985 goal := N985.conclusion
theorem solve984 : AffineWireTree.Solves t984 goal := AffineWireTree.combine t984 l984 goal solve985 solve986
theorem solve983 : AffineWireTree.Solves t983 goal := AffineWireTree.combine t983 l983 goal solve984 solve989
theorem solve982 : AffineWireTree.Solves t982 goal := N982.conclusion
theorem solve981 : AffineWireTree.Solves t981 goal := N981.conclusion
theorem solve980 : AffineWireTree.Solves t980 goal := AffineWireTree.combine t980 l980 goal solve981 solve982
theorem solve979 : AffineWireTree.Solves t979 goal := N979.conclusion
theorem solve978 : AffineWireTree.Solves t978 goal := N978.conclusion
theorem solve977 : AffineWireTree.Solves t977 goal := AffineWireTree.combine t977 l977 goal solve978 solve979
theorem solve976 : AffineWireTree.Solves t976 goal := AffineWireTree.combine t976 l976 goal solve977 solve980
theorem solve975 : AffineWireTree.Solves t975 goal := N975.conclusion
theorem solve974 : AffineWireTree.Solves t974 goal := N974.conclusion
theorem solve973 : AffineWireTree.Solves t973 goal := N973.conclusion
theorem solve972 : AffineWireTree.Solves t972 goal := N972.conclusion
theorem solve971 : AffineWireTree.Solves t971 goal := AffineWireTree.combine t971 l971 goal solve972 solve973
theorem solve970 : AffineWireTree.Solves t970 goal := AffineWireTree.combine t970 l970 goal solve971 solve974
theorem solve969 : AffineWireTree.Solves t969 goal := N969.conclusion
theorem solve968 : AffineWireTree.Solves t968 goal := N968.conclusion
theorem solve967 : AffineWireTree.Solves t967 goal := AffineWireTree.combine t967 l967 goal solve968 solve969
theorem solve966 : AffineWireTree.Solves t966 goal := N966.conclusion
theorem solve965 : AffineWireTree.Solves t965 goal := N965.conclusion
theorem solve964 : AffineWireTree.Solves t964 goal := AffineWireTree.combine t964 l964 goal solve965 solve966
theorem solve963 : AffineWireTree.Solves t963 goal := AffineWireTree.combine t963 l963 goal solve964 solve967
theorem solve962 : AffineWireTree.Solves t962 goal := AffineWireTree.combine t962 l962 goal solve963 solve970
theorem solve961 : AffineWireTree.Solves t961 goal := AffineWireTree.combine t961 l961 goal solve962 solve975
theorem solve960 : AffineWireTree.Solves t960 goal := AffineWireTree.combine t960 l960 goal solve961 solve976
theorem solve959 : AffineWireTree.Solves t959 goal := AffineWireTree.combine t959 l959 goal solve960 solve983
theorem solve958 : AffineWireTree.Solves t958 goal := N958.conclusion
theorem solve957 : AffineWireTree.Solves t957 goal := N957.conclusion
theorem solve956 : AffineWireTree.Solves t956 goal := AffineWireTree.combine t956 l956 goal solve957 solve958
theorem solve955 : AffineWireTree.Solves t955 goal := N955.conclusion
theorem solve954 : AffineWireTree.Solves t954 goal := N954.conclusion
theorem solve953 : AffineWireTree.Solves t953 goal := AffineWireTree.combine t953 l953 goal solve954 solve955
theorem solve952 : AffineWireTree.Solves t952 goal := N952.conclusion
theorem solve951 : AffineWireTree.Solves t951 goal := N951.conclusion
theorem solve950 : AffineWireTree.Solves t950 goal := AffineWireTree.combine t950 l950 goal solve951 solve952
theorem solve949 : AffineWireTree.Solves t949 goal := AffineWireTree.combine t949 l949 goal solve950 solve953
theorem solve948 : AffineWireTree.Solves t948 goal := AffineWireTree.combine t948 l948 goal solve949 solve956
theorem solve947 : AffineWireTree.Solves t947 goal := N947.conclusion
theorem solve946 : AffineWireTree.Solves t946 goal := N946.conclusion
theorem solve945 : AffineWireTree.Solves t945 goal := AffineWireTree.combine t945 l945 goal solve946 solve947
theorem solve944 : AffineWireTree.Solves t944 goal := AffineWireTree.combine t944 l944 goal solve945 solve948
theorem solve943 : AffineWireTree.Solves t943 goal := N943.conclusion
theorem solve942 : AffineWireTree.Solves t942 goal := N942.conclusion
theorem solve941 : AffineWireTree.Solves t941 goal := N941.conclusion
theorem solve940 : AffineWireTree.Solves t940 goal := N940.conclusion
theorem solve939 : AffineWireTree.Solves t939 goal := AffineWireTree.combine t939 l939 goal solve940 solve941
theorem solve938 : AffineWireTree.Solves t938 goal := AffineWireTree.combine t938 l938 goal solve939 solve942
theorem solve937 : AffineWireTree.Solves t937 goal := AffineWireTree.combine t937 l937 goal solve938 solve943
theorem solve936 : AffineWireTree.Solves t936 goal := N936.conclusion
theorem solve935 : AffineWireTree.Solves t935 goal := AffineWireTree.combine t935 l935 goal solve936 solve937
theorem solve934 : AffineWireTree.Solves t934 goal := N934.conclusion
theorem solve933 : AffineWireTree.Solves t933 goal := AffineWireTree.combine t933 l933 goal solve934 solve935
theorem solve932 : AffineWireTree.Solves t932 goal := AffineWireTree.combine t932 l932 goal solve933 solve944
theorem solve931 : AffineWireTree.Solves t931 goal := N931.conclusion
theorem solve930 : AffineWireTree.Solves t930 goal := N930.conclusion
theorem solve929 : AffineWireTree.Solves t929 goal := AffineWireTree.combine t929 l929 goal solve930 solve931
theorem solve928 : AffineWireTree.Solves t928 goal := N928.conclusion
theorem solve927 : AffineWireTree.Solves t927 goal := AffineWireTree.combine t927 l927 goal solve928 solve929
theorem solve926 : AffineWireTree.Solves t926 goal := AffineWireTree.combine t926 l926 goal solve927 solve932
theorem solve925 : AffineWireTree.Solves t925 goal := N925.conclusion
theorem solve924 : AffineWireTree.Solves t924 goal := N924.conclusion
theorem solve923 : AffineWireTree.Solves t923 goal := AffineWireTree.combine t923 l923 goal solve924 solve925
theorem solve922 : AffineWireTree.Solves t922 goal := N922.conclusion
theorem solve921 : AffineWireTree.Solves t921 goal := N921.conclusion
theorem solve920 : AffineWireTree.Solves t920 goal := AffineWireTree.combine t920 l920 goal solve921 solve922
theorem solve919 : AffineWireTree.Solves t919 goal := N919.conclusion
theorem solve918 : AffineWireTree.Solves t918 goal := N918.conclusion
theorem solve917 : AffineWireTree.Solves t917 goal := AffineWireTree.combine t917 l917 goal solve918 solve919
theorem solve916 : AffineWireTree.Solves t916 goal := AffineWireTree.combine t916 l916 goal solve917 solve920
theorem solve915 : AffineWireTree.Solves t915 goal := AffineWireTree.combine t915 l915 goal solve916 solve923
theorem solve914 : AffineWireTree.Solves t914 goal := N914.conclusion
theorem solve913 : AffineWireTree.Solves t913 goal := N913.conclusion
theorem solve912 : AffineWireTree.Solves t912 goal := N912.conclusion
theorem solve911 : AffineWireTree.Solves t911 goal := AffineWireTree.combine t911 l911 goal solve912 solve913
theorem solve910 : AffineWireTree.Solves t910 goal := N910.conclusion
theorem solve909 : AffineWireTree.Solves t909 goal := N909.conclusion
theorem solve908 : AffineWireTree.Solves t908 goal := AffineWireTree.combine t908 l908 goal solve909 solve910
theorem solve907 : AffineWireTree.Solves t907 goal := N907.conclusion
theorem solve906 : AffineWireTree.Solves t906 goal := N906.conclusion
theorem solve905 : AffineWireTree.Solves t905 goal := AffineWireTree.combine t905 l905 goal solve906 solve907
theorem solve904 : AffineWireTree.Solves t904 goal := AffineWireTree.combine t904 l904 goal solve905 solve908
theorem solve903 : AffineWireTree.Solves t903 goal := AffineWireTree.combine t903 l903 goal solve904 solve911
theorem solve902 : AffineWireTree.Solves t902 goal := AffineWireTree.combine t902 l902 goal solve903 solve914
theorem solve901 : AffineWireTree.Solves t901 goal := AffineWireTree.combine t901 l901 goal solve902 solve915
theorem solve900 : AffineWireTree.Solves t900 goal := N900.conclusion
theorem solve899 : AffineWireTree.Solves t899 goal := N899.conclusion
theorem solve898 : AffineWireTree.Solves t898 goal := AffineWireTree.combine t898 l898 goal solve899 solve900
theorem solve897 : AffineWireTree.Solves t897 goal := AffineWireTree.combine t897 l897 goal solve898 solve901
theorem solve896 : AffineWireTree.Solves t896 goal := AffineWireTree.combine t896 l896 goal solve897 solve926
theorem solve895 : AffineWireTree.Solves t895 goal := AffineWireTree.combine t895 l895 goal solve896 solve959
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
    have v704 : Valid t704 x := by
      refine push_valid 38 t484 ⟨negLinear l484, true⟩ x v484 ?_
      change 0 < evalLinear (negLinear l484) x
      rw [evalLinear_neg, e484]
      exact neg_pos.mpr (hneg 5715 (by decide))
    have e704 : evalLinear l704 x = signedMass w 5793 := eval_mask w 5793 l704 (by decide +kernel)
    have v894 : Valid t894 x := by
      refine push_valid 38 t704 ⟨negLinear l704, true⟩ x v704 ?_
      change 0 < evalLinear (negLinear l704) x
      rw [evalLinear_neg, e704]
      exact neg_pos.mpr (hneg 5793 (by decide))
    have e894 : evalLinear l894 x = signedMass w 3417 := eval_mask w 3417 l894 (by decide +kernel)
    have v895 : Valid t895 x := by
      refine push_valid 38 t894 ⟨l894, false⟩ x v894 ?_
      change 0 ≤ evalLinear l894 x
      rw [e894]
      exact hpos 3417 (by decide)
    exact solve895 x (fun j => hw.nonneg _) (weights_mass w hw) v895
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
