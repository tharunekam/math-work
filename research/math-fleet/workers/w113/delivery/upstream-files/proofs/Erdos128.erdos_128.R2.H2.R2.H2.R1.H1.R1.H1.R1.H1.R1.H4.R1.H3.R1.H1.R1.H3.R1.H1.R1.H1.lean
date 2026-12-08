import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
def t8832 := AffineClosure.negative t0 l0
def l8832 : Linear 13 := ![1,1,-1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t8833 := AffineClosure.positive t8832 l8832
def l8833 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8834 := AffineClosure.positive t8833 l8833
def l8834 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t8835 := AffineClosure.positive t8834 l8834
def l8835 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t9031 := AffineClosure.negative t8835 l8835
def l9031 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t9032 := AffineClosure.positive t9031 l9031
def l9032 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t9033 := AffineClosure.positive t9032 l9032
def l9033 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9034 := AffineClosure.positive t9033 l9033
def l9034 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t9035 := AffineClosure.positive t9034 l9034
def l9035 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9036 := AffineClosure.positive t9035 l9035
def l9036 : Linear 13 := ![-1,1,-1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t9037 := AffineClosure.positive t9036 l9036
def l9037 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,1,-1,1,-1,1]
def t9038 := AffineClosure.positive t9037 l9037
def l9038 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t9039 := AffineClosure.positive t9038 l9038
def l9039 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9040 := AffineClosure.positive t9039 l9039
def t9041 := AffineClosure.negative t9039 l9039
def l9041 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t9042 := AffineClosure.positive t9041 l9041
def t9043 := AffineClosure.negative t9041 l9041
def t9044 := AffineClosure.negative t9038 l9038
def l9044 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9045 := AffineClosure.positive t9044 l9044
def t9046 := AffineClosure.negative t9044 l9044
def l9046 : Linear 13 := ![1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t9047 := AffineClosure.positive t9046 l9046
def t9048 := AffineClosure.negative t9046 l9046
def t9049 := AffineClosure.negative t9037 l9037
def l9049 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t9050 := AffineClosure.positive t9049 l9049
def t9051 := AffineClosure.negative t9049 l9049
def l9051 : Linear 13 := ![1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t9052 := AffineClosure.positive t9051 l9051
def t9053 := AffineClosure.negative t9051 l9051
def t9054 := AffineClosure.negative t9036 l9036
def l9054 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t9055 := AffineClosure.positive t9054 l9054
def l9055 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t9056 := AffineClosure.positive t9055 l9055
def l9056 : Linear 13 := ![1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t9057 := AffineClosure.positive t9056 l9056
def l9057 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t9058 := AffineClosure.positive t9057 l9057
def l9058 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t9059 := AffineClosure.positive t9058 l9058
def l9059 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t9060 := AffineClosure.positive t9059 l9059
def t9061 := AffineClosure.negative t9059 l9059
def l9061 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t9062 := AffineClosure.positive t9061 l9061
def l9062 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t9063 := AffineClosure.positive t9062 l9062
def t9064 := AffineClosure.negative t9062 l9062
def t9065 := AffineClosure.negative t9061 l9061
def t9066 := AffineClosure.negative t9058 l9058
def l9066 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t9067 := AffineClosure.positive t9066 l9066
def t9068 := AffineClosure.negative t9066 l9066
def t9069 := AffineClosure.negative t9057 l9057
def l9069 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9070 := AffineClosure.positive t9069 l9069
def l9070 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9071 := AffineClosure.positive t9070 l9070
def t9072 := AffineClosure.negative t9070 l9070
def t9073 := AffineClosure.negative t9069 l9069
def l9073 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9074 := AffineClosure.positive t9073 l9073
def l9074 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t9075 := AffineClosure.positive t9074 l9074
def t9076 := AffineClosure.negative t9074 l9074
def t9077 := AffineClosure.negative t9073 l9073
def t9078 := AffineClosure.negative t9056 l9056
def t9079 := AffineClosure.negative t9055 l9055
def t9080 := AffineClosure.negative t9054 l9054
def l9080 : Linear 13 := ![1,1,1,1,-1,-1,-1,-1,-1,1,1,-1,1]
def t9081 := AffineClosure.positive t9080 l9080
def l9081 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t9082 := AffineClosure.positive t9081 l9081
def t9083 := AffineClosure.negative t9081 l9081
def t9084 := AffineClosure.negative t9080 l9080
def l9084 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9085 := AffineClosure.positive t9084 l9084
def t9086 := AffineClosure.negative t9084 l9084
def l9086 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,-1]
def t9087 := AffineClosure.positive t9086 l9086
def t9088 := AffineClosure.negative t9086 l9086
def t9089 := AffineClosure.negative t9035 l9035
def l9089 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,1,1,-1,-1,-1]
def t9090 := AffineClosure.positive t9089 l9089
def l9090 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t9091 := AffineClosure.positive t9090 l9090
def l9091 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9092 := AffineClosure.positive t9091 l9091
def t9093 := AffineClosure.negative t9091 l9091
def l9093 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t9094 := AffineClosure.positive t9093 l9093
def t9095 := AffineClosure.negative t9093 l9093
def t9096 := AffineClosure.negative t9090 l9090
def l9096 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t9097 := AffineClosure.positive t9096 l9096
def l9097 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t9098 := AffineClosure.positive t9097 l9097
def t9099 := AffineClosure.negative t9097 l9097
def t9100 := AffineClosure.negative t9096 l9096
def t9101 := AffineClosure.negative t9089 l9089
def l9101 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t9102 := AffineClosure.positive t9101 l9101
def t9103 := AffineClosure.negative t9101 l9101
end W113Vega13.C00

namespace W113Vega13.C00.N9040
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9040
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9040.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x30747,0x210010000111,[.raw 2 0x3df7fd5 35 0x1380201af3503a93301af30032911271e214620461d4619461301f01201f0110adf19]⟩,⟨2,0x2ef0a,0x1021010000111,[.raw 2 0x1f77fd5 21 0x1320205350533052b0a240a230620021d02120f11]⟩,⟨2,95677,0x110101002111,[.raw 2 0x35ddfd5 6 0x13702013302]⟩,⟨2,0x30af2,0x1001010121100,[.raw 2 0x1f7775f 21 0x1310209040538053014240a230221061d0219140f]⟩,⟨2,97099,0x110020000111,[.raw 2 0x35fffd5 29 0x1380205350f330a30052f012702210420041d08190a180e1714063c19]⟩,⟨2,0x1b8c0,0x110101020011,[.raw 2 0x35ddff5 21 0x538053014240a230221061d0219140f0131020904]⟩,⟨2,0x19735,0x120101111000,[.raw 2 0x37dd57f 21 0x5350533052b0a240a230620021d02120f11013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9040.length) := [(29823,0,0),(60487,0,1),(60820,0,2),(59264,0,3),(58794,0,4),(59569,0,5),(60531,0,6),(60518,0,7),(60200,0,8),(59744,0,9),(59740,0,10),(58917,0,11),(60644,0,12),(0x46219,0,43),(0x289a26,0,53),(29700,1,1),(59870,1,2),(60320,1,3),(60061,1,4),(59076,1,5),(59486,1,6),(59617,1,7),(60707,1,8),(59282,1,9),(59386,1,10),(59057,1,11),(61253,1,12),(0x39af4,1,18),(0x21030,1,46),(0xf071a,1,55),(0x1c0981,1,56),(29841,2,2),(59955,2,3),(59677,2,4),(60413,2,5),(58990,2,6),(59957,2,7),(58480,2,8),(59258,2,9),(59984,2,10),(60262,2,11),(59598,2,12),(56824,2,39),(0xbcab0,2,49),(29920,3,3),(59579,3,4),(60027,3,5),(60008,3,6),(59819,3,7),(59377,3,8),(60028,3,9),(59939,3,10),(60197,3,11),(59612,3,12),(30162,4,4),(60440,4,5),(59759,4,6),(59237,4,7),(59122,4,8),(60255,4,9),(60059,4,10),(61251,4,11),(58636,4,12),(30021,5,5),(59210,5,6),(60144,5,7),(60016,5,8),(58959,5,9),(59526,5,10),(59430,5,11),(59761,5,12),(30021,6,6),(59568,6,7),(60653,6,8),(60207,6,9),(59816,6,10),(59428,6,11),(60271,6,12),(0x116489,6,36),(0x3f5a9,6,50),(30272,7,7),(59468,7,8),(59438,7,9),(59934,7,10),(59298,7,11),(59859,7,12),(29492,8,8),(61295,8,9),(60470,8,10),(60744,8,11),(58674,8,12),(30116,9,9),(59620,9,10),(59287,9,11),(60269,9,12),(0xa7869,9,36),(29801,10,10),(59227,10,11),(60096,10,12),(29835,11,11),(60074,11,12),(30149,12,12),(0x31d62,14,50),(44029,17,19),(4216,17,50),(25285,18,25),(0x50d84,18,35),(0x89bb6,18,50),(59408,19,19),(0x696bf,20,36),(0x3d752,21,36),(0x2c05d,21,53),(20835,22,48),(11023,22,53),(0x1ca2c,24,35),(7222,24,39),(0x494cc,24,43),(0x9d0f3,24,49),(0x4dca6,24,53),(53965,25,29),(0x1b1dad,25,35),(0x421a3,25,36),(0x4aa82,25,43),(0x43702,25,44),(30706,25,48),(0x40265,25,54),(0x511ed,25,55),(0x429f3,26,35),(88306,26,43),(0x19d80,26,48),(0x403d6,28,35),(24782,28,36),(0x20d21,28,53),(0x239fc,29,29),(0x15067e,29,35),(0x13ad08,29,36),(0x3275c,29,43),(0x2b45a,29,44),(0x1ebb0,29,48),(41188,29,53),(0x1342a1,32,35),(0x133297,32,36),(86715,32,49),(0x2be02,32,53),(0x9f3b2,34,35),(0x3dfc0,34,43),(0xefa5e,34,51),(0x215ca4,35,36),(0xcda95,35,51),(0xc6a74,35,53),(0x4d54e0,35,55),(0x295e12,36,51),(0x32fd35,36,55),(118,39,42),(1314,39,49),(84208,39,50),(41900,39,56),(30105,42,49),(63846,43,50),(0x688cb,43,54),(0x7f671,43,56),(0xd6a90,44,56),(0x3d62a,46,49),(0x1a2457,48,55),(0x9f2e3,49,49),(0x11f376,49,56),(0x36529,51,51),(0xe162e,53,55),(41423,55,56),(0xca706,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(621,![3,-34,-9,-12,-14,18,7,35,17,7,12,-24,-40]),(1920,![40,-20,-29,12,5,0,-22,-9,-2,-5,4,7,4]),(368,![28,18,0,-3,-40,-11,15,16,4,4,4,-24,31]),(127,![9,26,-16,-11,-19,16,8,-2,-40,20,15,27,-26]),(106,![9,-2,35,0,-5,25,-29,24,-35,-40,-4,-5,3])]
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
theorem conclusion : AffineWireTree.Solves t9040 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9040

namespace W113Vega13.C00.N9042
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9042.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x4392d,0x1001020111000,[.raw 2 0x1f7f57f 21 0x133021931232e012a012946240a210a1f181b7811]⟩,⟨2,0x3ad76,0x1021010000111,[.raw 2 0x1f77fd5 21 0x1320205350533052b0a240a230620021d02120f11]⟩,⟨2,0x3c168,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013802]⟩,⟨2,12290,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,0x1ae25,0x110101002110,[.raw 2 0x35ddfd7 6 0x13902012d02]⟩,⟨2,0x1bc0f,0x120101111000,[.raw 2 0x37dd57f 21 0x5350533052b0a240a230620021d02120f11013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9042.length) := [(5343,0,0),(10066,0,1),(10205,0,2),(10003,0,3),(9437,0,4),(10005,0,5),(9888,0,6),(10203,0,7),(10003,0,8),(10493,0,9),(9684,0,10),(10372,0,11),(0xb6edd,0,12),(0xf0887,0,35),(0x5040b5,0,36),(0x151e03,0,48),(0x168554,0,53),(5249,1,1),(10267,1,2),(10291,1,3),(10545,1,4),(10092,1,5),(9572,1,6),(9547,1,7),(9752,1,8),(9971,1,9),(9856,1,10),(10632,1,11),(10235,1,12),(5197,2,2),(10304,2,3),(9985,2,4),(9582,2,5),(10191,2,6),(9721,2,7),(9921,2,8),(10135,2,9),(9856,2,10),(10571,2,11),(10606,2,12),(0x4b3bd,2,19),(0xec712,2,53),(5275,3,3),(10583,3,4),(9622,3,5),(10045,3,6),(9404,3,7),(9858,3,8),(9793,3,9),(9990,3,10),(10668,3,11),(10204,3,12),(5791,4,4),(10229,4,5),(9551,4,6),(9124,4,7),(9779,4,8),(9361,4,9),(10336,4,10),(10508,4,11),(9118,4,12),(5824,5,5),(8826,5,6),(10660,5,7),(10085,5,8),(10377,5,9),(9939,5,10),(9513,5,11),(9654,5,12),(5884,6,6),(10290,6,7),(10462,6,8),(9791,6,9),(10619,6,10),(9647,6,11),(9850,6,12),(5589,7,7),(10505,7,8),(10490,7,9),(10229,7,10),(9091,7,11),(9930,7,12),(5151,8,8),(10101,8,9),(10268,8,10),(9566,8,11),(9846,8,12),(5306,9,9),(9671,9,10),(10051,9,11),(10805,9,12),(5307,10,10),(9532,10,11),(9209,10,12),(5626,11,11),(10973,11,12),(0x382ca,11,25),(0x1c1b7b,11,50),(89841,11,57),(5943,12,12),(52629,14,25),(0x3d6da,18,29),(0x2d7be,18,34),(0x6742e,18,35),(0x3c1aa,18,36),(0x29365,19,46),(0x984de,19,50),(84547,21,53),(0x1b110,22,53),(0xa68da,24,34),(1459,24,35),(0x5926f,24,48),(59771,24,49),(0xbdeb3,25,34),(3515,25,42),(0x91883,25,46),(0x63be4,25,51),(0x1eb10,25,54),(0x31124,26,48),(0x3d28b,27,36),(0x741ef,27,50),(91244,28,35),(0x47977,28,36),(0x332b0,29,29),(16018,29,32),(69907,29,34),(0xbe5b4,29,35),(955,29,48),(0x10239a,29,49),(0x8d498,29,51),(0x50579,29,53),(0x11201d,29,56),(0x17741a,29,57),(22908,32,34),(0x98f5d,32,35),(0x90daf,32,36),(57692,32,53),(0x1283a9,33,35),(89208,34,36),(35814,34,40),(760,34,42),(0x29f874,34,46),(0x20f743,34,49),(0x821db,34,51),(0xc5849,35,36),(0x2391aa,35,52),(0x2e074,35,55),(0x108489,36,46),(0x253bdd,36,52),(29753,39,49),(15696,42,50),(0x209e6,42,56),(0x2050d,42,57),(47623,43,54),(63467,44,46),(0x587bc,46,50),(59653,46,56),(0x9a824,46,57),(0x47c1a,48,55),(0x18dcf3,49,49),(0xaec54,49,50),(0x17e029,49,51),(0x3f8de3,49,56),(0x56bdd9,49,57),(0x156a2e,50,50),(0x10d17e,50,52),(5460,50,53),(0xd5d39,51,54),(0x21a983,53,55),(0x7f044,53,56),(0xce022,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1055,![12,18,17,18,9,-16,-16,-30,-16,3,-20,40,34]),(1213,![40,-20,-21,16,8,-5,-5,3,-6,-14,6,-1,-3]),(696,![20,-10,3,-11,-40,0,5,21,6,23,-13,-4,33]),(3172,![3,7,-8,-7,7,38,-40,6,-5,9,-10,-2,-1])]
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
theorem conclusion : AffineWireTree.Solves t9042 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9042

namespace W113Vega13.C00.N9043
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9043
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9043.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3d31b,0x1021010000111,[.raw 2 0x1f77fd5 29 0x13202053905380f350530052b0a2414230c20021d021c021902122319]⟩,⟨2,0x3ab44,0x1001010121000,[.raw 2 0x1f7777f 23 0x1330205320531052e0a2402210220041d02130a020f13]⟩,⟨2,91270,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013802]⟩,⟨2,0x1b0e6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,35241,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1390201380134012f06]⟩,⟨2,0x24201,0x120101111000,[.raw 2 0x37dd57f 29 0x53905380f350530052b0a2414230c20021d021c021902122319013202]⟩,⟨2,4941,0x110120001110,[.raw 2 0x35dff57 10 0x1350202040139020604]⟩,⟨2,0x1cf7e,0x110101001112,[.raw 2 0x35ddf57 6 0x13702013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9043.length) := [(1022,0,0),(1792,0,1),(1711,0,2),(1856,0,3),(2424,0,4),(2263,0,5),(1696,0,6),(1827,0,7),(2133,0,8),(2387,0,9),(1918,0,10),(2213,0,11),(1847,0,12),(0x1cb2d5,0,53),(1022,1,1),(2077,1,2),(1712,1,3),(1505,1,4),(2154,1,5),(1547,1,6),(2332,1,7),(2234,1,8),(3082,1,9),(1743,1,10),(2072,1,11),(2594,1,12),(0x8c802,1,14),(0x41bbe,1,17),(0x3c1a5,1,32),(0x1b7a7,1,52),(0x90c93,1,55),(1210,2,2),(1894,2,3),(1519,2,4),(1536,2,5),(2278,2,6),(2452,2,7),(2160,2,8),(2657,2,9),(1819,2,10),(1594,2,11),(0x38c640,2,12),(0xf572e,2,49),(930,3,3),(2424,3,4),(2140,3,5),(1955,3,6),(1920,3,7),(2135,3,8),(2380,3,9),(1840,3,10),(1967,3,11),(2098,3,12),(0x173005,3,36),(1951,4,4),(2113,4,5),(2614,4,6),(1077,4,7),(1821,4,8),(441,4,9),(2356,4,10),(2053,4,11),(705,4,12),(1506,5,5),(1249,5,6),(1736,5,7),(1964,5,8),(1858,5,9),(2194,5,10),(2819,5,11),(1159,5,12),(1361,6,6),(2057,6,7),(2169,6,8),(2186,6,9),(1803,6,10),(1292,6,11),(2616,6,12),(1275,7,7),(2152,7,8),(2650,7,9),(1925,7,10),(1846,7,11),(2820,7,12),(961,8,8),(1784,8,9),(2135,8,10),(1993,8,11),(2051,8,12),(698,9,9),(2493,9,10),(2251,9,11),(2199,9,12),(909,10,10),(2011,10,11),(2110,10,12),(1299,11,11),(1565,11,12),(1546,12,12),(0xa448d,12,26),(0x2c929,17,36),(0x2ac34,17,50),(55179,18,29),(0x792c6,18,34),(3675,19,19),(0x1a077,19,29),(0x1dc38,19,34),(0x391de,19,50),(2382,19,52),(54773,19,55),(0x730a9,22,53),(0xd23c8,24,35),(0x6d541,24,36),(0x18a63,24,48),(0x8676e,24,53),(0x2f6e7,25,34),(0x8d37d,25,35),(0x20711,25,48),(0x353e4,25,53),(0x79b5c,25,57),(0x37518,27,36),(0x1dcb9,27,50),(0x2aac1,28,36),(0xacc23,29,35),(0x5d5c2,29,36),(15283,29,39),(46583,29,43),(6490,29,48),(45078,29,53),(0x79a49,29,55),(15955,29,56),(0x1ca63,30,35),(0x1023ec,31,35),(0x66d98,31,36),(0x65647,31,53),(0x50afa,32,35),(0x76e8a,32,36),(0x2f7ed,32,49),(0x2a0da,32,53),(0x22276,32,56),(74560,33,53),(0x26e15d,34,35),(13226,34,39),(83410,34,46),(0x1c597b,34,49),(49907,34,53),(0x1df885,34,55),(0x239e3c,35,36),(6969,35,55),(0x94910,36,55),(0x19c2f9,36,56),(26862,39,49),(5156,39,50),(10066,42,44),(10000,42,50),(0xebea6,43,57),(0x19a5f,44,46),(0xc5bac,44,57),(0x80e8f,46,56),(0x115442,48,55),(0x6901c,49,55),(0x5e240,50,50),(0xa26bb,50,52),(0x5c0f5,50,55),(0x2730e,53,54),(0x91bb9,53,57),(0x1071e0,56,57),(0x1aec7,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(42830,![0,3,2,1,3,-2,-2,-3,-2,-1,-2,4,4]),(86043,![4,-3,-4,2,-1,-2,0,1,-1,0,-1,1,3]),(3401,![8,-14,-21,4,40,19,-7,-23,-3,-20,3,11,-34]),(86,![8,18,-10,-4,-33,36,-40,5,-1,18,2,32,-12]),(1913,![15,22,10,15,-19,-4,13,4,-11,-40,17,5,-13])]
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
theorem conclusion : AffineWireTree.Solves t9043 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9043

namespace W113Vega13.C00.N9045
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9045
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9045.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x88ace993c,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xc73477a0,0x1001010120100,[.raw 2 0x1f777df 27 0x1370202040a350530052c0a240a230a21021d021c041902121e15]⟩,⟨2,0x67ae6fb7e,0x1001010121000,[.raw 2 0x1f7777f 17 0x133020538053704210220021b02130a0d]⟩,⟨2,0x129cc52cf,0x1001020111000,[.raw 2 0x1f7f57f 21 0x133021931232e012a012946240a210a1f181b7811]⟩,⟨2,0xee099b0c1,0x2010010000111,[.raw 2 0x3df7fd5 35 0x1380201af3503a93301af30032911271e214620461d4619461301f01201f0110adf19]⟩,⟨2,0x7ab87d22,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013702]⟩,⟨2,0x3d302f653,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013702]⟩,⟨2,0x39465e42d,0x110121001110,[.raw 2 0x35ddf57 10 0x12f0203040137020004]⟩,⟨2,0x3ef153397,0x2101101111000,[.raw 2 0x375d57f 35 0x1af3503a93301af30032911271e214620461d4619461301f01201f0110adf19013802]⟩,⟨2,0x205f346af,0x110101021011,[.raw 2 0x35ddf75 27 0xa350530052c0a240a230a21021d021c041902121e150137020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9045.length) := [(0x33b085d354,0,29),(0x4021cc9735,0,44),(0x1a768fd398,0,48),(0x4a3571b289,0,55),(0x1aa733eb6f,0,56),(0x18327d6460,1,17),(0x4c431bc8a,1,19),(0x1e00783afc,1,29),(0x11ad11d64f0,1,35),(0x1caf12275,1,39),(0x3e58e11d74,1,56),(0x757cbd1e0,2,29),(0x108a50a4c,2,32),(0x56c0905486,2,34),(0x41a36d5e4,2,39),(0x1f2489815c,2,53),(0xaab44613a6,3,34),(0x1553c1ea61c,3,36),(0x693b3cfc81,3,49),(0x7107fa6a9a,3,52),(0xc2e5e8a32,3,55),(0x27643e45d2,3,56),(0x18a3f300be,6,36),(0xa3ce8a710,17,17),(0x74ac0305e,17,19),(0x6ada7da2e,17,26),(0xa399011c,17,34),(0x224feff85,17,53),(0xca1553b8,18,18),(0xa0622f780,18,25),(0x87ef51f8c,18,31),(0x383e58c2a,18,33),(0xf51923bfe,18,36),(0xe25568b6d,18,52),(0xd60cc5f66,18,53),(0x3cfe3b7f,19,39),(0x276cb8013,19,43),(0xc890f579,19,44),(0xf9f3c0ba,20,20),(0x2032542fc,20,27),(0x4ed970026,20,34),(0x1f86237b2,20,35),(0x105012c22,21,27),(0x7d57aa17a,21,29),(0x5b245bc0a,22,29),(0xcebf2962e,22,32),(0x14c43e2a6e,22,35),(0xeebd22b1c,22,47),(0x31586123ec,22,55),(0x31108a1d94,22,56),(0x3dace0a44,24,32),(0xcf91adadc,26,35),(0xb64575e17,26,44),(0x26218de45,26,48),(0x276cb8013,26,53),(0x1d6770f3b2,26,55),(0x546b03fba,26,56),(0x9f1f2c6,27,27),(0x2a2fcac02,29,31),(0x5be9d31c2,29,33),(0xd2ad498ba,29,35),(0x31b9bdde,29,36),(0x1708d529c8,31,35),(0x29e1eaada,31,39),(0x2b0ab418,31,42),(0x5034e6e68,31,53),(0x1025c825e1,31,55),(0xe71fa89e2,31,56),(0xa41740cca,32,36),(0x6d2cf3dce,33,33),(0xe9181e76a,33,34),(0xec3bd200f,33,52),(0x10cbbb3510,33,56),(0xe8ee2bbb0,35,36)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t9045 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9045

namespace W113Vega13.C00.N9047
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9047
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9047.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x28189,0x1001010121000,[.raw 2 0x1f7777f 23 0x1330205320531052e0a2402210220041d02130a020f13]⟩,⟨2,0x1fbaf,0x110020001111,[.raw 2 0x35fff55 33 0x1340264370f2f0f2b012a012764240620141d0619141810170611018c06018c1b]⟩,⟨2,0x238a6,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013802]⟩,⟨2,0x21c97,0x1021010000111,[.raw 2 0x1f77fd5 25 0x1320205370a35052c052b0a240a230c20021d021904121915]⟩,⟨2,46405,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1320224022306013802]⟩,⟨2,0x20b02,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,66778,0x102101111000,[.raw 2 0x37dd57f 6 0x13802013202]⟩,⟨2,42034,0x120101111000,[.raw 2 0x37dd57f 25 0x5370a35052c052b0a240a230c20021d021904121915013202]⟩,⟨2,0x20678,0x110101021011,[.raw 2 0x35ddf75 27 0xa350530052c0a240a230a21021d021c041902121e150137020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9047.length) := [(28499,0,0),(56635,0,1),(56207,0,2),(55587,0,3),(56246,0,4),(55848,0,5),(55420,0,6),(55033,0,7),(55112,0,8),(55187,0,9),(56304,0,10),(56124,0,11),(55343,0,12),(0x7fee1,0,48),(28227,1,1),(55007,1,2),(55319,1,3),(54697,1,4),(56268,1,5),(55981,1,6),(56352,1,7),(55542,1,8),(55664,1,9),(55681,1,10),(56956,1,11),(54611,1,12),(35076,1,42),(0xca8dc,1,54),(27179,2,2),(55793,2,3),(55361,2,4),(55807,2,5),(56195,2,6),(56580,2,7),(55971,2,8),(55974,2,9),(55388,2,10),(56028,2,11),(0xe32d8,2,12),(0xb5c84,2,43),(28339,3,3),(56327,3,4),(55608,3,5),(55329,3,6),(55640,3,7),(55470,3,8),(55442,3,9),(56014,3,10),(55761,3,11),(55753,3,12),(0x3a14d,3,55),(28505,4,4),(55311,4,5),(55654,4,6),(55439,4,7),(55706,4,8),(55638,4,9),(55864,4,10),(54988,4,11),(56457,4,12),(28000,5,5),(55777,5,6),(55938,5,7),(55748,5,8),(55756,5,9),(55775,5,10),(56242,5,11),(55352,5,12),(28041,6,6),(55745,6,7),(56199,6,8),(56141,6,9),(55656,6,10),(55476,6,11),(56221,6,12),(27884,7,7),(55919,7,8),(55931,7,9),(55824,7,10),(55846,7,11),(55826,7,12),(28218,8,8),(56339,8,9),(55451,8,10),(55243,8,11),(56475,8,12),(28135,9,9),(55501,9,10),(55330,9,11),(56341,9,12),(27977,10,10),(56075,10,11),(55409,10,12),(28503,11,11),(54633,11,12),(28480,12,12),(0x689d2,12,33),(0x252b38,12,57),(0x2767a,17,49),(28151,18,19),(66407,18,25),(26857,18,29),(0x5005b,18,53),(0x4f98d,18,55),(20735,19,19),(54882,19,29),(0x2ce29,19,33),(6998,19,46),(0x2c71b,20,46),(57647,20,49),(0x39934,21,43),(12641,22,35),(0xb1946,22,36),(3086,22,53),(0x6a4a2,23,55),(0x3f247,25,35),(0x4e1a1,25,36),(29805,25,55),(0x3b4c6,26,35),(93390,27,36),(32285,27,43),(0x9db7d,29,35),(30951,29,43),(0x7af6c,29,44),(19858,29,46),(7871,29,48),(0x2f000,29,53),(0x24e64,31,35),(0x6330d,31,36),(0x3c7a9,31,48),(68978,32,35),(0x111b26,32,36),(0x26298,32,49),(0x6f25a,32,53),(0xfb7a8,33,35),(57778,33,48),(0x1dae6,33,53),(0xf1508,34,35),(0x70692,34,43),(8878,34,53),(0x1acaf3,35,52),(23007,35,54),(0xa5c70,35,55),(0x20afa,36,43),(0x2a501d,36,44),(0xe3229,36,51),(0x7d8e9,36,53),(0x637aa,36,55),(0x101e7a,36,56),(13519,39,46),(1407,39,49),(41868,39,57),(0x4b2e7,43,50),(0x20eb4,43,55),(0x77aec,44,46),(0x11486b,44,52),(0x112822,44,55),(50089,44,56),(0x36952,46,50),(183,48,56),(0x71e0b,48,57),(0x2fcd2,49,49),(0x578c4,50,50),(0x237ec,53,54),(0xd3296,53,57),(0x95355,55,56),(0x1fc51d,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1b1d5,![1,0,1,0,0,-3,0,0,0,0,-3,4,3]),(1496,![15,-23,-40,3,-8,0,9,19,3,3,-10,6,-8]),(791,![33,-15,-8,24,40,-13,-18,-22,-24,-24,18,-4,-3]),(568,![23,36,0,-5,-24,14,-9,2,-20,-16,9,39,-40]),(2126,![38,13,-2,-40,7,-3,18,-14,8,7,-2,-11,10])]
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
theorem conclusion : AffineWireTree.Solves t9047 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9047

namespace W113Vega13.C00.N9048
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9048
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9048.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x285c2e9293e0fa85d4,0x1001010121100,[.raw 2 0x1f7775f 25 0x13801320131060a3905340a240221021d0219021602130f11]⟩,⟨2,0x284d732a2ff56db72,0x110101021101,[.raw 2 0x35ddf5d 14 0x139020302020200080137020104]⟩,⟨2,0x746a4532c3a10b84,0x1001010120100,[.raw 2 0x1f777df 29 0x13702020405390f3505300a2c0a240a231021041c0619021302122d17]⟩,⟨2,0x8c42a3ac5f88fb69c,0x110101021100,[.raw 2 0x35ddf5f 32 0x139020302020678373c341e321e2c012978247822181d2e1a3019181302a717]⟩,⟨2,0x17787ac21b4c577b4e,0x110101021011,[.raw 2 0x35ddf75 29 0x5390f3505300a2c0a240a231021041c0619021302122d170137020204]⟩,⟨2,0x328055de33a486ffd8,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xfefabb0e26abacfa5e,0x210010001111,[.raw 2 0x3df7f55 22 0x1340264396437022a0128022732130a123211029311]⟩,⟨2,0x6af56a77797948f6d6,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013802]⟩,⟨2,0x33d45f0566c37ceebc,0x110101020011,[.raw 2 0x35ddff5 25 0xa3905340a240221021d0219021602130f1101380132013106]⟩,⟨2,0x26cb40301389e5d068,0x110101021000,[.raw 2 0x35ddf7f 31 0x13902030423370532052e012a0a240a220a21021d101a021902131e023219]⟩,⟨2,0x3db09e628dbbb41652,0x120101011000,[.raw 2 0x37ddd7f 23 0x1390203043c32012a012946220a200a1a0a160e157811]⟩,⟨2,0xa663b0e1dd538e7f6,0x1021010001011,[.raw 2 0x1f77f75 21 0x12c020a391431012a0a220c20081d021914022311]⟩,⟨2,0xf31efb8fbae80e07e,0x102101111000,[.raw 2 0x37dd57f 6 0x13802013202]⟩,⟨2,0x18e8a378cf7a415598,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13702012a01290128012701261421461f141a01af11]⟩,⟨2,0x58b8ba6f5996b2c0ac,0x1001020111000,[.raw 2 0x1f7f57f 21 0x133021931232e012a012946240a210a1f181b7811]⟩,⟨2,0x1085ece01e24dfb0c4,0x1001010120010,[.raw 2 0x1f777f7 14 0x137020104013902030202020008]⟩,⟨2,0x10767f7d26373328c8,0x1001010120011,[.raw 2 0x1f777f5 32 0x78373c341e321e2c012978247822181d2e1a3019181302a71701390203020206]⟩,⟨2,0x62a6f44133e755bb30,0x1021010100111,[.raw 2 0x1f777d5 23 0x3c32012a012946220a200a1a0a160e1578110139020304]⟩,⟨2,0x7a3337afbeb9f88b32,0x120101010000,[.raw 2 0x37dddff 22 0x13902012a01290128012701261421141a461601af11]⟩,⟨2,0x5b665b6d83cdf68a34,0x1201101110000,[.raw 2 0x1f5d5ff 22 0x64396437022a0128022732130a123211029311013402]⟩,⟨2,0x167e955e27c14921c4,0x120101110100,[.raw 2 0x37dd5df 21 0xa391431012a0a220c20081d021914022311012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9048.length) := [(0x149d2622535481196e,0,40),(0x202bae6f22900f2938,1,42),(0xfb07831e630c430d50,2,39),(0x20143df1f4ac943644,14,33),(0x146b199b6bd85432c4,16,17),(0x3886946b079574e810,17,17),(0x53c4803449cc620e20,17,19),(0x2608529faa180b4e,17,39),(0x7d55e03f8803e917b2,17,49),(0x82e72846a5f42d154,18,25),(0xb856fae6eb78e71440,18,35),(0xfb1dec91551c336f5e,18,44),(0x200b20856770b8c6fa,18,53),(0x115bf2b43fef17ed45e,18,55),(0xa5ef4f9527467ecd4e,18,57),(0xccf7208078e3fd9bf4,19,19),(0x75de1e5a7632a5490,19,21),(0x331560f1a67227d810,19,33),(0x10c26424e9c4a5748c4,19,50),(0x2d5b04e3887a8aaae8,20,35),(0xa857f39b213d9f36,20,42),(0xbf75be286a4d9d7a0,21,29),(0x7875042cba285b29c,22,23),(0x4fd097cd315c11472,22,39),(0x2c220643c197471c2a,22,42),(0xd6fbd5d2fc6d10e1f0,22,43),(0x116062bfac22ad987a0,22,53),(0x46524bede789c170e4,22,54),(0x17619daef206d01f9f8,22,55),(0x162b51ddcffb6292362,22,57),(0x339ab1854c5f212784,23,36),(0xb97023a5d8291bba8,23,54),(0x13cb5afc66c8412d90,24,34),(0xc505ada2b558a6ffe4,24,35),(0xa797fc8c366eed0bf8,24,36),(0x56f4cfaf7b3bfdd988,24,49),(0x1b7ead7ed04e01b8a2,24,53),(0xb6a8ee65839c550b58,25,27),(0x251d10c58123b58580,25,29),(0x500ab1e9cfae3ad5da,25,44),(0xc587040926920b203a,26,44),(0x2b591ec80381a32face,26,49),(0x6d3b283c4f55817c0,26,52),(0x61166b5b69e49dd9d8,26,57),(0x1c7e5810dd3d6f6fda,27,43),(0x1abe53b25773a475c30,28,36),(0x317a8b755fac997d76,28,44),(0xd5f29d92bb9d23ae18,28,56),(0xb9ae94042ef19fe54,29,35),(0x1181a11c14dd8f8bc,29,42),(0x1736e5290d336987d1a,31,46),(0x26111037ab764fcedc,31,52),(0x1eb4ba957c3756ea484,31,53),(0x121d537d638a2730934,31,54),(0x171b0916fc7a2f1e986,31,55),(0x11b8e5d5940554f7fe4,32,36),(0x9e17d86abb8fbd4e50,33,49),(0xa66ae807df9ba189f8,33,50),(0xa6eb1d24dc1ce0cffa,33,52),(0x23356d48664d2fc3686,33,57),(0x78bffb359cb029c0,36,38),(0x23b51adaf533786a9e,36,39),(0x2c4f52bf6baf33b82,39,56),(0x96804483bd8c3d9e,42,44),(0x66cae3cae29b87fb41,44,46),(0x142c508bf7e78ff141a,44,52),(0x11ba0faed57844a9e7c,53,56),(0x8306a917ca9d397b6b,55,56)]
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
theorem conclusion : AffineWireTree.Solves t9048 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9048

namespace W113Vega13.C00.N9050
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9050
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9050.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x58659,0x1021010000111,[.raw 2 0x1f77fd5 23 0x132020536053505330530052b14240a230620041c1913]⟩,⟨2,0x1d451,0x110021000111,[.raw 2 0x35fdfd5 31 0x12e027d3503a933012a042802ac243c1d0196183217321428130a12068717]⟩,⟨2,0x2102e,0x110101002111,[.raw 2 0x35ddfd5 6 0x13702013302]⟩,⟨2,0x2ffa8,0x1001020111000,[.raw 2 0x1f7f57f 21 0x133023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,71811,0x1001010121000,[.raw 2 0x1f7777f 23 0x1330205320531052e0a2402210220041d02130a020f13]⟩,⟨2,99757,0x120101111000,[.raw 2 0x37dd57f 23 0x536053505330530052b14240a230620041c1913013202]⟩,⟨2,14736,0x1010110001121,[.raw 2 0x1dd7f5d 23 0x143719320a31142c3c2402210418021702102d13013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9050.length) := [(4744,0,0),(9765,0,1),(9692,0,2),(9389,0,3),(9292,0,4),(9220,0,5),(9577,0,6),(9410,0,7),(9517,0,8),(9476,0,9),(9355,0,10),(9701,0,11),(0x4d2fa7,0,12),(0x3d4a24,0,44),(0x14a51b,0,48),(0x39077,0,53),(4482,1,1),(9093,1,2),(9783,1,3),(9596,1,4),(9780,1,5),(9526,1,6),(9271,1,7),(9315,1,8),(9311,1,9),(10048,1,10),(9340,1,11),(8734,1,12),(4569,2,2),(9658,2,3),(9519,2,4),(9753,2,5),(9524,2,6),(9378,2,7),(9347,2,8),(9372,2,9),(9895,2,10),(9275,2,11),(8990,2,12),(0x2ccc5d,2,36),(0x3701d,2,53),(4796,3,3),(9687,3,4),(9307,3,5),(9245,3,6),(9092,3,7),(9497,3,8),(9529,3,9),(9457,3,10),(9358,3,11),(9593,3,12),(4929,4,4),(9442,4,5),(9173,4,6),(9189,4,7),(9482,4,8),(9451,4,9),(9364,4,10),(9289,4,11),(9539,4,12),(4650,5,5),(9333,5,6),(9549,5,7),(9545,5,8),(9560,5,9),(9074,5,10),(9484,5,11),(9966,5,12),(4881,6,6),(9623,6,7),(9426,6,8),(9444,6,9),(9459,6,10),(9661,6,11),(9498,6,12),(0x4268b9,6,36),(5001,7,7),(9510,7,8),(9506,7,9),(9227,7,10),(9581,7,11),(9638,7,12),(4723,8,8),(9479,8,9),(9513,8,10),(9450,8,11),(9363,8,12),(4732,9,9),(9536,9,10),(9475,9,11),(9350,9,12),(4648,10,10),(9586,10,11),(9844,10,12),(4776,11,11),(9296,11,12),(4446,12,12),(5266,12,24),(0xbe968,12,25),(0x398c8,12,27),(72017,12,29),(15679,14,18),(8085,15,54),(0xd493c,17,50),(20484,17,54),(21894,18,18),(0x2702e,18,46),(0x1e8c3,18,51),(0x6b877,18,54),(0x18f36,19,50),(80419,19,54),(55366,21,36),(0x5036d,21,54),(0x460d3,22,35),(0x4b5df,22,36),(7734,22,53),(75535,22,54),(0xa84c8,24,34),(0xc93f4,24,35),(0x4f178,24,48),(0x8815a,24,53),(0xa2df1,25,34),(0x2c85b,25,44),(49440,25,54),(0x44e99,27,36),(0x27918,27,53),(0x154574,28,36),(0x415f5,28,54),(0x7f188,29,35),(1019,29,42),(0x9a3a8,29,44),(0x3a3a6,31,35),(36891,32,35),(0x12405d,32,36),(0x4f62f,32,49),(0xa3bb7,32,54),(0x2b6dc,33,35),(0x612a3,33,54),(0x1059df,34,49),(0xff4de,34,51),(0x31f88,34,52),(0x494e6a,35,36),(0x2d613c,35,52),(0xbfcc2,35,53),(0xd18ef,35,54),(0x2a4917,35,55),(19279,36,46),(0x40ae8,36,50),(0x484d74,36,55),(3697,39,46),(11155,39,49),(88733,39,50),(28086,42,52),(0xebf9e,44,46),(0x132902,44,49),(0x7e17a,44,50),(0x12343a,46,54),(0x1d031,46,55),(0xb214b,48,49),(0xda4fa,48,52),(0x2fced,48,54),(0x1143c1,48,55),(0x3b6ed,49,49),(0xaf8e2,49,55),(0x9ac04,50,50),(0x3b6c5,50,55),(0x3374c,52,53),(0x15479b,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(830,![0,2,2,0,0,-3,0,0,0,0,-4,4,4]),(26,![2,-6,-13,-30,-24,0,13,40,10,10,-23,13,19]),(3428,![40,19,-2,-7,-28,-20,23,-17,5,5,25,25,-20]),(2047,![15,-34,-24,15,9,22,3,-5,-9,-9,30,-9,-40]),(1564,![17,-2,-40,-13,-17,7,9,23,16,16,-10,-8,13]),(1557,![0,2,-14,15,27,4,-40,-13,14,14,-12,-11,7])]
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
theorem conclusion : AffineWireTree.Solves t9050 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9050

namespace W113Vega13.C00.N9052
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9052
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9052.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1e63a,0x110020001111,[.raw 2 0x35fff55 33 0x1340264370f2f0f2b012a012764240620141d0619141810170611018c06018c1b]⟩,⟨2,0x65bab,0x1021010000111,[.raw 2 0x1f77fd5 29 0x13202053705360a350530052c052b14240a230c20041c021902122319]⟩,⟨2,0x28902,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x24abe,0x1001010121000,[.raw 2 0x1f7777f 23 0x1330205370532052e0a2404210220021d02130a020f13]⟩,⟨2,71948,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013702]⟩,⟨2,54424,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013702]⟩,⟨2,16119,0x120101111000,[.raw 2 0x37dd57f 29 0x53705360a350530052c052b14240a230c20041c021902122319013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9052.length) := [(42506,0,0),(83827,0,1),(83688,0,2),(83550,0,3),(84069,0,4),(83701,0,5),(83219,0,6),(83447,0,7),(83385,0,8),(83429,0,9),(84493,0,10),(84435,0,11),(82744,0,12),(0xea8d2,0,36),(0xc0c18,0,43),(0x51aba7,0,44),(0xa2297,0,48),(0x53b361,0,54),(42200,1,1),(84450,1,2),(83156,1,3),(82806,1,4),(84209,1,5),(83770,1,6),(84097,1,7),(83799,1,8),(83755,1,9),(84512,1,10),(83944,1,11),(82928,1,12),(42275,2,2),(82983,2,3),(82713,2,4),(84441,2,5),(83761,2,6),(84241,2,7),(83825,2,8),(83824,2,9),(84432,2,10),(83653,2,11),(0x1d7d43,2,12),(6260,2,39),(0x111aea,2,44),(0x1805c9,2,54),(41836,3,3),(85017,3,4),(84658,3,5),(83727,3,6),(84116,3,7),(84073,3,8),(83952,3,9),(82350,3,10),(81865,3,11),(85798,3,12),(0x9be48,3,55),(42535,4,4),(83371,4,5),(84072,4,6),(83392,4,7),(83749,4,8),(83756,4,9),(83772,4,10),(83480,4,11),(83761,4,12),(41146,5,5),(83966,5,6),(83256,5,7),(83683,5,8),(83714,5,9),(84191,5,10),(85974,5,11),(83341,5,12),(41914,6,6),(83934,6,7),(84011,6,8),(84063,6,9),(82796,6,10),(83368,6,11),(85317,6,12),(0x418dc9,6,36),(41851,7,7),(83825,7,8),(83836,7,9),(83867,7,10),(84684,7,11),(83758,7,12),(41952,8,8),(83961,8,9),(83654,8,10),(83812,8,11),(84097,8,12),(41976,9,9),(83664,9,10),(83866,9,11),(84091,9,12),(41392,10,10),(84064,10,11),(85270,10,12),(40780,11,11),(83385,11,12),(40910,12,12),(44768,12,31),(0xc179a,12,33),(0x50b47a,12,56),(0x42a66,14,36),(0x69a3d,14,50),(0x6fc44,17,36),(0xc19b7,17,50),(0x3d146,17,54),(24260,18,25),(88229,18,29),(0x53225,18,46),(0x3dbbb,18,55),(0x285cb,19,50),(59941,21,43),(0x32805,21,54),(90566,22,54),(0x516bc,23,55),(0x61693,27,36),(0x30a62,27,44),(0x128317,28,36),(0x7d681,29,35),(8264,29,42),(0x28d44,29,43),(0x4b41c,29,44),(82909,29,54),(0x22e7c,31,34),(0x1b38bd,31,35),(0x74ab5,31,36),(14642,31,39),(228,31,42),(0xcc840,32,35),(0x103e3e,32,36),(0x61f7b,32,49),(0x35545,32,52),(0x2109d,32,53),(0x65750,32,54),(0xa4f47,33,36),(0x18ea4,33,48),(0x1cc1b,33,52),(0x1d5db,33,53),(0x318ae,34,46),(0x71e67,34,52),(0x1fcc2,34,53),(0x79803,34,54),(0xcddde,35,49),(0xe1331,35,55),(31038,36,38),(6005,36,42),(0x29adf8,36,50),(0xf3651,36,56),(10337,39,49),(22113,39,50),(26053,39,52),(15860,39,56),(6826,42,50),(10200,42,54),(0x1275d1,44,46),(0x207f0c,44,55),(0x8b5d5,48,56),(26492,49,49),(54762,49,55),(0xf185e,50,50),(0xd6964,50,54),(0x5b8a2,50,56),(0x3733f,51,55),(0xee8cd,53,56),(0xd33e2,54,54),(0x1bd4cb,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(897,![3,11,14,1,5,-26,-13,-12,-3,-3,-26,40,37]),(43533,![3,-3,-4,-2,-4,-1,3,3,3,3,-3,3,0]),(2418,![40,-9,-17,-3,25,-3,-17,-12,-10,-10,5,5,-12]),(187,![19,29,31,-40,-35,11,-18,7,-7,-7,18,22,-25]),(1225,![10,3,-2,-40,9,34,-18,12,1,1,-29,-37,39])]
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
theorem conclusion : AffineWireTree.Solves t9052 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9052

namespace W113Vega13.C00.N9053
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9053
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9053.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x235db54b1f3328e,0x210010001111,[.raw 2 0x3df7f55 22 0x1340264386437022a01290227281314123211029311]⟩,⟨2,0xfcc37f435360a,0x110101021001,[.raw 2 0x35ddf7d 34 0x138020302000632376e366e325031192f012a3c2414210a1a16180a140a1301a019]⟩,⟨2,0xf1c083ddd84ce4,0x120101011000,[.raw 2 0x37ddd7f 23 0x1380203043c32012a012946220a200a1a0a160e157811]⟩,⟨2,0xc760e115ac688,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x1560f01e4d7248,0x110101021101,[.raw 2 0x35ddf5d 14 0x138020302020200080137020104]⟩,⟨2,0x62b9d9d74fb4f6,0x120101010000,[.raw 2 0x37dddff 22 0x13802012a01290128012701261421141a461601af11]⟩,⟨2,0xc0471a53b17874,0x120101010001,[.raw 2 0x37dddfd 30 0x13802000464364b3264314b2c042701260a211e203c1632140a0d02c517]⟩,⟨2,0x1b7715f7f860ce6,0x1001020111000,[.raw 2 0x1f7f57f 21 0x133021931232e012a012946240a210a1f181b7811]⟩,⟨2,0x5c749e8ec192ee,0x1021010001011,[.raw 2 0x1f77f75 21 0x12c020a381437012a0a2208210c20021914022311]⟩,⟨2,0x1a2bc6b8bd4420,0x1001010120010,[.raw 2 0x1f777f7 14 0x137020104013802030202020008]⟩,⟨2,0x1a36c3736f341b0,0x1021010100111,[.raw 2 0x1f777d5 23 0x3c32012a012946220a200a1a0a160e1578110138020304]⟩,⟨2,0x1d5f75a170ab3c,0x1021010101110,[.raw 2 0x1f77757 30 0x64364b3264314b2c042701260a211e203c1632140a0d02c5170138020004]⟩,⟨2,0x7432f5df8fd78,0x1021010101111,[.raw 2 0x1f77755 22 0x12a01290128012701261421141a461601af11013802]⟩,⟨2,0x1e1db9ba74e41a,0x110101021011,[.raw 2 0x35ddf75 29 0x5380f3505300a2c0a240a231021041c0619021302122d170137020204]⟩,⟨2,0x65c4eca27a8e92,0x110101020011,[.raw 2 0x35ddff5 23 0xa3805340a240221021d0219021602130f110133020204]⟩,⟨2,0x13218f8f75210ac,0x1201101110000,[.raw 2 0x1f5d5ff 22 0x64386437022a01290227281314123211029311013402]⟩,⟨2,0xb59a8a60c1c092,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9053.length) := [(0x1a52bea0738db0,0,29),(0x278b2f0919c72aa,2,39),(0x2fd4133ea4f3288,12,17),(0x2386a81478d7d0,14,22),(0x1c846a1663f490,14,36),(0xbef9243cf97c3e,14,44),(0x1eaebb475fe0f4,14,50),(0x24b9178ed2a3524,17,19),(0x2725f9c200b0b18,17,36),(0x5bea21670d1e6,17,39),(0x3c8956f260b85a,17,49),(0x22933f3fec65772,17,54),(0xc305168b499a0c,17,56),(0x2ea37839ccf0f0,18,18),(0x26f7fe4b1766ed4,18,22),(0xb0336ea198edf8,18,25),(0x371012927fca5d8,18,34),(0x2c15241879e32,18,44),(0x1493efc34b378e2,18,55),(0x5e72857fe663814,18,56),(0xe8e13cfc045d7c,19,19),(0x2a842ae2b8338,19,33),(0x7aa4a28415ec9b8,19,50),(0xbc0bab2166d1d8,19,54),(0x5205ce312e64c,20,42),(0x173dbfe63dca11a,20,56),(0x4c0cc8ca6232d4,21,27),(0x2de96747d138f0,22,39),(0x7a095eb50030b8,22,42),(0x23805db5170fd5c,22,44),(0x6a964cef881a84a,22,55),(0x3045e5dd6736164,22,56),(0x18a67d742843f48,24,32),(0x92fb73db149492,24,55),(0x5e013c788cfe24,25,27),(0x19bdbce6519f6fc,25,29),(0x355bed69145a054,26,44),(0x6bea4edbfe5cd94,26,49),(0x1e343faec15bc0,27,36),(0x4bb44bb0836f7a,27,43),(0x1f724193e8de888,28,36),(0xfc69f76b75a7dc,29,54),(0x1243d88fbcf1188,31,31),(0x177adb836ec12a,31,42),(0x86d256ccd6869e,31,43),(0x15b026e0dbc90a6,31,44),(0x1bb29f0e788519e,31,46),(0x27ba9afa4aff084,31,53),(0x36380598cfbcddc,31,55),(0x2e1d4f703cb96f8,31,56),(0x143765e1a684df8,32,36),(0xc1d0f0cff2f406,32,54),(0x5f196dae156cd0,33,33),(0x2833af348162a0a,33,49),(0x405a583fcc0e976,33,52),(0x5f3ae0765de9b1c,33,56),(0x97eab6348fe2c,36,38),(0x67de3629c7c1f8,36,39),(0xc22bab978d9808,36,42),(0x7651fbadda306f,42,54),(0x24d64ec3a44c02,43,50),(0x1486efbd1e602f0,44,46),(0x2c87e1c613a3dd,44,50),(0x24d64ec3a44c02,44,52),(0x23a5849bfcf1b4,54,54),(0x13a160849a0375d,54,55),(0x2ace06aa21ad8f7,54,56)]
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
theorem conclusion : AffineWireTree.Solves t9053 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9053

namespace W113Vega13.C00.N9060
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9060
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9060.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x18015463181b2d0f09add178,0x1000100121100,[.raw 2 0x1fdf75f 17 0x13b020a3705360220021d0216040d0f0d]⟩,⟨2,0x21285b0aa792ef22f5d1da94,0x1001010121000,[.raw 2 0x1f7777f 17 0x13302053b1931052e012a0a210c1d1e0d]⟩,⟨2,0xc253d07718f2abc0ec97000,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x3763412c8538038f93ef3fbc,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x59d102ab7104bb961a061c0,0x1001010121100,[.raw 2 0x1f7775f 40 0x5390537053505340f330a3205310420041802111e15053b05340530052e14240a23081d02191411]⟩,⟨2,0x34101ad8609ff5c40060c524,0x1001010101120,[.raw 2 0x1f7775f 21 0x13902053b05340530052e14240a23081d02191411]⟩,⟨2,0x279661ffd2dbcd61f4329154,0x1000100211100,[.raw 2 0x1fdfd5f 33 0x13b0201e13701af36322e7d2c082a02280527642405bc230a1f5a1d1e12039019]⟩,⟨2,0x212ae788554125a304936c90,0x110021000111,[.raw 2 0x35fdfd5 33 0x12e0219384b377d3603db337d2c0429062704a624501d01aa180a133c12068719]⟩,⟨2,0x3e2fa9a1ef3f0fd09675ceda,0x20110101100,[.raw 2 0x3fd775f 23 0x136021e3b0a370f300f2c32230e1d02130c0e020d2813]⟩,⟨2,0xb3f8c2922689caf07169fee,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,0xbd4731fd0daad093b356a8c,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b020a3a05360534053305320a220620041d1411]⟩,⟨2,0x80f84bc1851fae6f2f32fc8,0x110101020111,[.raw 2 0x35ddfd5 17 0x53b1931052e012a0a210c1d1e0d013302]⟩,⟨2,0xf73ca7417bd60bd1f52412,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2e012a012946240a210a1f0e1b0a187811013302]⟩,⟨2,0x138b82695be5567bfebc79a,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x53068dc27241155eb064efc,0x111011020011,[.raw 2 0x3575ff5 17 0xa3705360220021d0216040d0f0d013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9060.length) := [(0x6146a03a60677dbe75fdb80c,13,44),(0x1a0f5a7e5aacdd7069401f08,14,14),(0x54f256143d03c4da01b1b9c,14,18),(0xaf9bb17cb6044edace2b418,14,19),(0x29a483ce72110181aeaea284,14,44),(0x45bd274213cd726926e74934,14,48),(0x91b2cc6f4a558776697bab6,14,52),(0x5662b959afa204997bafcf8,15,18),(0x151cd0518cbfd900bee051a4,15,44),(0x2b0a94e453ed5ce3e1261f8,16,18),(0xcac01bed143241a8ac684766,16,52),(0x55c82dfa305b5c913f07f7c0,16,53),(0x830cefefc01e15fae3a824,16,57),(0x2da1bb40bdf810491169e09c,17,19),(0xb352c39812d1e59916272c8,18,32),(0x153b6e496b4ea29672c860,18,42),(0x6ed65a99ef9f078fb5fef442,18,47),(0x7456e2d222bd240ff748d826,18,49),(0x200bc94c9b3e3bf3e64bb0a0,18,50),(0x186cc06bb000988719aa31c,19,32),(0x18e29ba9d1de449c9b6cf378,19,52),(0x3c16bb7a8050829bdc8e89d4,20,59),(0xf1471dde629ef74c39c53c4,22,25),(0x305f6e2fce5585f5e0bf7158,22,36),(0xca74b51061c81ce94df7260,22,55),(0x399ce36549953563079e1d10,23,35),(0xcb5fe704d24d8111366da1a,23,54),(0x45047fa2f4ea28fa7886470,24,29),(0x143e2955b1e6c529eeb6114b0,24,34),(0x21b44dfe3e23ccf1030b4740,24,44),(0x1592d22813192054f6a12cfc,24,51),(0x9bf3de90cdf27462ee49310,25,28),(0xbd7ec2dd32ed4d004fb4b74,25,32),(0x43a3158843f75c6059ce86ac,25,35),(0x9f87e138c57348a26b44e49c,25,44),(0x5227a33fa6bcf7f659e52f6,25,51),(0x23d7d37592db219007f6025a,25,57),(0x625a0d97b29a500c08e5af48,26,35),(0x4abff14b75612a242b182814,26,59),(0x3c798f9834728322d23c094,27,42),(0xebcf4e88d2d906bdcf243fc4,28,36),(0x495de4253b350100107761e,28,54),(0x1c424f1808c606975ae1ef6,28,55),(0x2e749a879059a79560c199f8,29,29),(0x31d036f93698301fd549e6e,29,40),(0x390a931794bb7de8e23e0ee,29,41),(0x75b409bce8eec445c477790,29,42),(0x5832ab21f32395970f33ecd0,30,35),(0x712f722266a0ffa645a3d37e,30,57),(0xf5cba3a1a86b16e180cc0338,31,35),(0xc3c28aa4020dedeffd6a86,31,39),(0x74dd9305147246bcd258e55c,33,36),(0x53808d1c2ef5a7606a548b98,33,44),(0x79fecfaef07dc57eb8145fac,33,48),(0x3d239f2b576cc8915c2356e,33,52),(0x29e9403f8ea26628a38ee0cc,35,38),(0x1420f8a0c236db71fb2b114,35,39),(0x4b64a5e5077ed2300d2b7a2,35,42),(0x9f53efdfd2adadb815130ce,36,38),(0xa72ee4964710fdc484c9942,36,39),(0x9836da524688f1f91b758d3,38,44),(0xd7bd511b4b90a0775ac39b,38,59),(0x67abe8a84a8c8d93e835a0,39,39),(0xd1259ebf6579bdf5d60ef,39,42),(0x664487d132256778d732f65,39,46),(0xe377a44a019afe080821a58,39,54),(0xa7fde94eb78234cdbfc1e10,39,59),(0xc79f8d205e5af4aa91d4720,40,51),(0x1afb6bf9ddaf5984e8dafc3,40,55),(0x128d1a4b0357d55d01be5b2,40,57),(0x7abd3f683efe91b87b74bde,41,51),(0x182c507984142d30bdb4ae3,41,53),(0xd4b8fdacd1befa2423427d3,41,57),(0x28d00b497f94b8430bbe510,42,53),(0x3d3a0a91bd7cb2ce9ba8880,42,54),(0x33c12f38638ed2b4dbb457e7,44,49),(0x76f8b414a9adb1581886e2d0,54,54)]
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
theorem conclusion : AffineWireTree.Solves t9060 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9060

namespace W113Vega13.C00.N9063
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9063.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x182b539a789793488107a14,0x211011000011,[.raw 2 0x3d75ff5 6 0x13b02013a02]⟩,⟨2,0xbf8098764906ef108e2e34c,0x1001010101120,[.raw 2 0x1f7775f 21 0x13902053d053a0530052e14240a23081d02191411]⟩,⟨2,0x8147ac9abec69115b1c34f4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013b02]⟩,⟨2,0x15fb41c914d58b7f52c22992,0x10010002111,[.raw 2 0x3df7fd5 29 0x13d02053c05371e330f3001270a240220021e061d06130e120c115019]⟩,⟨2,0xa0d8e40eedf8f80dbdfb38,0x1001010121000,[.raw 2 0x1f7777f 27 0x13302053c0a3a0a3505323731052f0a2e022a142418211e1d5017]⟩,⟨2,0x158d829b1b389deba9e1b56c,0x1001020111000,[.raw 2 0x1f7f57f 21 0x133023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x8e1619e22e5024cb5d39230,0x1000010121100,[.raw 2 0x1ff775f 22 0x13102012a01290128012701261421461d141a01af11]⟩,⟨2,0x1208d17873d57e5b69cebc2e,0x20010001111,[.raw 2 0x3ff7f55 33 0x13d024b3c643a7d3502c533193201e130102a0229022732223c2001821d02f719]⟩,⟨2,0x11c185ec61b0c9cd3b27914,0x111021000011,[.raw 2 0x357dff5 26 0x13b02018231012a01d22414210a193e180a170a100a0f029d13]⟩,⟨2,0x45c40181a581021f9f885f8,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b020a3a05360534053305320a220620041d1411]⟩,⟨2,0x5e34af0f2a88e0424148748,0x1100100121100,[.raw 2 0x17df75f 29 0x13a02233d0537053605350a330531052f0a2b01260220121d0c192d19]⟩,⟨2,0x1005ea4421eead8c63439008,0x10120101100,[.raw 2 0x3ddf75f 10 0x13602013a0137012b06]⟩,⟨2,0xa37a77bf285164fab1405d0,0x11011020011,[.raw 2 0x3d75ff5 29 0x233d0537053605350a330531052f0a2b01260220121d0c192d19013a02]⟩,⟨2,0xfabed333e792a261102ec58,0x120100111100,[.raw 2 0x37df55f 21 0xa3a05360534053305320a220620041d1411012b02]⟩,⟨2,0x72590e50035ea8e69376d3c,0x110101010021,[.raw 2 0x35dddfd 21 0x53d053a0530052e14240a23081d02191411013902]⟩,⟨2,0x2ad8864b71a8d17122e2e60,0x1011021000011,[.raw 2 0x1d7dff5 10 0x12b02013a0137013606]⟩,⟨2,0x596aaed815369478573ddb0,0x1101021010011,[.raw 2 0x177ddf5 10 0x13a0137012b06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9063.length) := [(0xcd635322ed17f2fdf35ce28,13,51),(0xd4502234bc2da88dc061038,14,14),(0x11ec76affc85eeaa7c16f8c,14,39),(0x1b4575a57a255dd9a3613f50,14,44),(0x682fc89fc9ba65867ccb3a8,14,48),(0x78e829077bcdc60399d4e98,14,52),(0x2f79c56b35c6962243e478bc,16,49),(0xdf97de6ddb28f2960dc1c10,17,32),(0x2757c401437685572147b868,17,35),(0x1148a303ab5d5b1cf5c23f0,17,39),(0x29d39e139554605b837d35c,18,38),(0x1c9e511e7017cc434987a2c,18,41),(0x62862d28aafb8b9c8373d8,18,42),(0x10b96700fc5a177b4efa7878,18,49),(0x6820f551ffb35f6f0cebcb8,19,24),(0xa30b8d246601efbab4eaac,19,38),(0x19230f34f3cad65d8d0df0c,19,42),(0x199f7d5bad8a64f8a4a49388,19,49),(0x159759f403711d84689a30c,19,53),(0x1da778cb4e6d8b6ba9fb3604,20,54),(0xabf5f40ce99b44bc63f9330,20,60),(0x124e1b35a51058e5baf98fa8,22,25),(0x7b523bab2a355f924161ef30,22,36),(0xd22c7420d779b459e348590,22,61),(0xcb737f59b41b39832640388,23,34),(0x2e8071ba5352616f0fb6890,24,29),(0x3e30b1ad206fffc9e10b0a78,24,34),(0x2759a93ac1f78f9543bc698,25,28),(0x4cc8cd1ee179c970c0bcd70,25,53),(0x53e78e557a599199a76453c8,26,35),(0x1430ae6b1c6bc85c3d628e1c,26,49),(0x81addd8f63c8ee1daef697c,26,51),(0xda7f306be969a195019e760,27,34),(0x21e75b937466a33ef2a7934,27,39),(0x326bbb59259a752e60fd270,27,60),(0x37c9656a38efbb3d96520ca0,28,36),(0x404db6db02d70eb6da86e18,28,54),(0xbbcb59558926528252d450,29,29),(0x48187071ddf87377d40b4a4,29,41),(0xf8ee8366658fa4d4160ae0,29,42),(0x10bc91ef9a9a3be397094b58,31,34),(0x15f849780e960f44787cef6c,31,54),(0xee0631c84f54e119170af9c,31,60),(0xac761b2ad85b45b38870fa8,31,61),(0x50f40c5bb0ebfa5b944bf8,32,39),(0x1b231d5b9cee55f66cf51f54,33,48),(0x4f614adf8aab2c63f7b1ba0,33,60),(0x1db7e437cc87f275e3c3654,35,38),(0x829f616b165d271f36880e8,36,38),(0x61c5ea2041a036e8be2e404,36,42),(0x11c76b1a0ab1fa37e3427c2,38,48),(0xa0f80b46887609c39460cca,38,51),(0x12508d1b20f7b509193b96,39,39),(0x2b45190aca853c4fecb288e,39,47),(0x2b9dd06d071cf58b056963a,39,50),(0x591527867897ce0dc7b88ec,39,53),(0x1bbca2fdac05631710a9970,39,54),(0x20cb84d0e773da7f6831aa1,39,61),(0x79c2c281bda65c10869100,40,51),(0x37d42ab6446561799b41c0,40,55),(0x3c41b6af04282e0d0b1f107,40,61),(0x5df086753b79e7fe50e912,41,53),(0x12e4a09a95933255385effe,41,55),(0x1485fe59eed8b07dad5c086,41,57),(0xf94533cce12f3eddae61ec,41,58),(0x78ed71596b389b1a8f74431,41,61),(0x1d34cb107cddd165b0a1e,42,42),(0x2a56e847d7196ec88ddd48a,42,54),(0x1155005c4f1c5816c511410,42,57),(0x25936bf77bd2fbe431ec659,42,61),(0x32285277212efb851d7be21c,43,44),(0x93aaee59d8c467a417ce60c,48,48),(0x255eced11fa2fca50420c682,52,52),(0xd92a56b9ca61be41d1074ba,54,54),(0x391cc38e5fd74922f9d758d6,55,59)]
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
theorem conclusion : AffineWireTree.Solves t9063 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9063

namespace W113Vega13.C00.N9064
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9064
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9064.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x636c6513ac54abb77937c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013b02]⟩,⟨2,0xca9a35830eb3b81215de2,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x24ea40b15e768a1097fb56,0x210010001111,[.raw 2 0x3df7f55 6 0x13402013d02]⟩,⟨2,0x6fbebbd48bcfcaff0048a,0x211011000011,[.raw 2 0x3d75ff5 6 0x13b02013a02]⟩,⟨2,0x4a1e39211698d8ec39d0,0x1000120111100,[.raw 2 0x1fdf55f 26 0x18231012a01d22414210a193e180a170a100a0f029d13013b02]⟩,⟨2,0x1bbc6dfa2f5372af5ef922,0x1001010121000,[.raw 2 0x1f7777f 27 0x13302053c0a3a0a3505323731052f0a2e022a142418211e1d5017]⟩,⟨2,0xbb5191e023e5ccfcc7e46,0x1001020111000,[.raw 2 0x1f7f57f 21 0x133023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x8750856c0a95197057c90,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,0x5c1bfafffcc52eb0709e,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2e012a012946240a210a1f0e1b0a187811013302]⟩,⟨2,0x65f364693fc966b72e682,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b020a3a05360534053305320a220620041d1411]⟩,⟨2,0x5c68ffdcadb488f1a31fa,0x1000010121100,[.raw 2 0x1ff775f 22 0x13102012a01290128012701261421461d141a01af11]⟩,⟨2,0xc1d45dcb814d0842cb9d4,0x10120101100,[.raw 2 0x3ddf75f 10 0x13602013a0137012b06]⟩,⟨2,0x6c6673faa227c42b8938c,0x10010201110,[.raw 2 0x3df7f57 8 0x13c02013d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9064.length) := [(0x38b9a777a9e78a53619fec,13,44),(0x1bf9ab4c262913fed02a,13,53),(0xa498bcdaa7818d6075274,13,60),(0xdd327447985cd5c7e4ba2,14,57),(0x1dc04804aee04d7da10e1c,15,60),(0x2fe98e57f22a8e49646f6,17,61),(0x5aeb6bf4692215f4f544c,18,25),(0x372f8b65c2c4e39c41f14,18,36),(0x4818fd8376556496cd0e,18,40),(0x21db5a31001f1350466f6,18,42),(0x26140c9cfe090793d5fda6,18,49),(0x47969d413e1c98ae21300,18,61),(0x9134a90e6cb34f282e1e8,19,29),(0x21270374555bef78c67e0,19,34),(0x1a2c77910d0bca1d69feca,19,58),(0x1de0a7a0f898d28a3ace8,20,29),(0x22213ac074825f31ff063e,20,60),(0x608b22ee26f51027f18ec,21,29),(0x145bd723dea8051c22bd9e,21,53),(0x96818d529e9d185bf58adc,22,36),(0x15fa1b33f2c41022a1baf6,22,50),(0xef5d9f2b06f1c1fb6956e,23,51),(0x9c4106b7f9da0c2c8c66,23,54),(0x3b13ade05beba2549de00c,24,34),(0x699bde458051c40677c34,24,57),(0x826a3acc60ec530e3b950,24,60),(0x3056db1c72cb03b2bb9be0,25,34),(0x18c971564d790363ac3e20,25,35),(0x1e81aa8269a816ad864bea,25,44),(0x3621419a604104c0c7775e,25,53),(0x25ed77084150cc404198d6,25,60),(0xa26cf260b054a7817863c,26,34),(0x1da7c7d886bb1ba1ae876,26,54),(0x12d7f0eaa8d6e4b2ceecbc,26,60),(0xe89a28251023a87d45cd4,28,36),(0x9e6140065b099b877bbb0,29,29),(0x2be8777b76e856618e774,29,42),(0x23fb77f49cad2a71e43a1a,29,53),(0x1ed2a12320c46de949ec32,29,56),(0x572e3d22f7305cf55f9d8,31,34),(0x4a719f13f1b384a0ff583c,31,54),(0x297b463e9189587dc89b4,31,59),(0x120aa8e2f732df8e145858,32,48),(0x198e2366ce51dfc54d75a,32,53),(0x58ec51d65b7c9df8ad9770,33,35),(0x3ee52795298f9a87520678,33,48),(0xa6ec57a3c52c60ad42098,33,50),(0x19880b064be9ec514ff616,33,60),(0x3d731cb039451a4feab16c,33,61),(0x2540a4737ade0de761bae,36,42),(0x63e417c11102de66bc6ec4,36,56),(0x1b3155e45757119d1eb1b,38,44),(0x28d67b22036c426c9366,38,53),(0x52f7a30a369555117b16d,38,57),(0x5f712711f8e50b455446,39,50),(0x7b42ed5a35448b5296b7e,39,53),(0x3822904d612fd3c879599,40,44),(0x1ed3822e61a085babeb74,40,52),(0x37440907751c5aad9c89a,40,54),(0x8889dafd267eb7952ec7,41,44),(0x151417769c4c0c545e506,41,53),(0x5686c1194db5f0f3c4c3,41,54),(0x3dee2a8f2c849df2bb883,42,52),(0x49304305a0a8fc8b3c1e3,42,57),(0x1b2e6cdbecb96e7e50f35,42,58),(0x5d855d9ebe2d6bed137a3,43,44),(0x4baa5390a7a1c71e98e2f3,44,46),(0x4739fa07c41b4596333de2,44,47),(0x8407021891bc9072d6aa5f,44,49),(0x61f8b32c9b5490fc1707cf,45,51),(0x547b4a1554b257b62ff61d,47,57),(0x46247eba0fca6d09595b70,47,60),(0x2d031a6b95b14aa1c24e6,48,48),(0x22fbbce508353bb538a6dc,48,53),(0x2e9f610ab66475be474b53,49,52),(0x2dbc536afef19b63fba1e8,50,57),(0x6793b49fc62c94b9ea4f21,52,55),(0x13bba7e3a1c39f27b6c291,53,53),(0x76778e2f1c34707d4fe662,58,58)]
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
theorem conclusion : AffineWireTree.Solves t9064 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9064

namespace W113Vega13.C00.N9065
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9065
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9065.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3b63ce837453b2086dfe62,0x1001010121000,[.raw 2 0x1f7777f 31 0x13302053a0a350a3223310a2f0a2e012a14240a2212210220141d0213411b]⟩,⟨2,0x7e3a7d1533326564ee1d6,0x1001020111000,[.raw 2 0x1f7f57f 21 0x133023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x27f5371ca257c61c67e072,0x1001010201110,[.raw 2 0x1f77f57 27 0x13902083c08360135013401310230022e012d0e241823041d0a17]⟩,⟨2,0x3bb259be246486e91e8322,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13a02013b02]⟩,⟨2,0xe20d4e4459a5f1fb71050,0x110021000111,[.raw 2 0x35fdfd5 33 0x12e0219384b377d3603db337d2c0428062704a624501d01aa1832131412068719]⟩,⟨2,0xc86926f8ef36988f79606,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2e012a012946240a210a1f0e1b0a187811013302]⟩,⟨2,0x32667604af861efeacee84,0x10210101100,[.raw 2 0x3df775f 8 0x13602013c020104]⟩,⟨2,0x255c10689144269f83cb88,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013a02]⟩,⟨2,0xdf97c886c56d25c95532,0x10120101100,[.raw 2 0x3ddf75f 27 0x136020f3c05390f3705340531053004190210020e020d0a011e17]⟩,⟨2,0xd5f656d7aaf69aabfe410,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13602013c0223020106]⟩,⟨2,0x19907ab70b91a84e93665e,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x12ac2ee42d22a0546dd368,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x5639f20b1c825a6ec540,0x1101001210011,[.raw 2 0x177ddf5 10 0x13c0223020106013602]⟩,⟨2,0x51774ee6e8ff99b5b3486,0x1101021010011,[.raw 2 0x177ddf5 27 0xf3c05390f3705340531053004190210020e020d0a011e17013602]⟩,⟨2,0x70686f8aaeecbb9633288,0x211011000011,[.raw 2 0x3d75ff5 6 0x13b02013a02]⟩,⟨2,0x32e1d912596ea1e57da9ac,0x1001020101110,[.raw 2 0x1f7f757 25 0x13902043c0436043301310130062e012d06240223021d0515]⟩,⟨2,0xc3630d2913326e5c4226,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b020a3a05360534053305320a220620041d1411]⟩,⟨2,0x7fc4bd4ed7a7484f6eae6,0x10210101110,[.raw 2 0x3df7757 8 0x136020104013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9065.length) := [(0x7a25b3366d0ff4933082dc,13,44),(0x19a9fdcea276250c591346,16,49),(0x10c182818f3e0c956e21d14,17,35),(0x226b247b1905af559655de8,17,36),(0x3d04d39e3f92bd7079456,17,46),(0x169f8fb02448feaf7a1218,18,32),(0x38101e07b1987ad851a968,18,46),(0x87e8e1a651fc8242d6a25c,18,49),(0x3861ffc6ff31b5c1afab0,18,53),(0x5cbf4c9c42d2d5956f2e0,18,60),(0x672626470d16d3c0ae178c,19,53),(0x7b520264074097eb2e95f6,19,60),(0x23711bfd453d48b96af590,20,36),(0x1883862ff515ee8963ecf8,21,53),(0x1f7990b66f668ba62d6b9a8,22,36),(0x5e44773d75eb8a42ee90aa,22,49),(0x65e641551ae2b7c7151aa8,23,35),(0x1e498f29c5b77e8255a9f4,24,29),(0xc19a611a890d4cc4d356c4,24,34),(0xba8d5f0dd3db35d17e8770,24,35),(0x30d7b61684b7abfc194b8c,24,36),(0x5597108e9bbe9fc7d81a8,25,32),(0x9a3895a26cd9661d4be70c,25,44),(0x3160fc14686210376778e8,25,51),(0x61adb6c8f4952af3c87a94,25,54),(0x2f8285cc54ac1a66cd3c3e,26,58),(0xacae68703eed8420efc7c,28,36),(0xbe64a0dbfdeb1ee3446156,28,60),(0x2c76189ca981af217e99ac,29,29),(0x7b0bc1ad89fb9c2271bb2,29,42),(0x37d14c0b8187cf737637a,29,44),(0x1f6d8a974611c3efddb27e,29,56),(0x603640d8233441b0e3992,29,57),(0x27377093c82ea55201996e,31,54),(0xc517be251980129dec2c0,32,35),(0xa6762f9b229aeeb34d5dae,32,43),(0x5be7b29bce4198c5e38424,32,46),(0x11d860bfc9451e05be6400,33,34),(0x190da51007ff12c6c3b4aa8,33,35),(0x145ac0af311781d918f8404,33,36),(0x4c97ed9a3a39b2cb8e2fca,33,44),(0x74f8738e7c8267f9db20a2,33,48),(0xa52e29c5c48fbc0d6e3382,35,49),(0x1222f9ebe486564dcc6fa7c,35,53),(0xb102e526a4907ed6b0ca4e,35,55),(0x7e4278fec080fcdfda6a,39,46),(0x15d23e2b10c848f34b305,39,47),(0x3f87e43ddf3f85cb02031,39,50),(0x2954d2dafc5e3bb0b861f,39,60),(0x1a862f54371e7c72e104c,40,49),(0xc1914ca4b52b0d399752b,40,52),(0x1d579be00ac9c2b6745d36,40,54),(0xc442c784891b339fd96d2,41,51),(0x9cc1de4aeb5b916879d23,42,52),(0x728dfc779ead50965a387,42,53),(0x1205ba3fbde7ad8e00ed56,42,57),(0x166f8c65e765936e4f3b8b,43,48),(0xdf8b985b469ce785fbbb57,43,53),(0x7df3f2917097f97ed75f98,44,46),(0xd5455c6b23131e738e1c0a,44,48),(0xbdb508cd1cfa4c9b0d24e0,44,49),(0x8249cffd514af0f7be49bb,44,50),(0x97348163e49cec0137dcb7,44,53),(0x28d5287fd96507b5524125,46,52),(0x827e2708e8c1a52b53c617,47,57),(0x216ecb70fa401a099e2fe4,48,48),(0xb783474051dde874445058,48,53),(0xa3954b10b1171b40808bbd,50,57),(0xfcf2546e6241dbaf8e5c15,51,51),(0x72b8947a3a2262833f4bb7,52,52),(0xb57bc02c06157694640c9b,54,54),(0x8cf4ff717dfc4664372b8,57,58),(0x182ffcebdc2fa7c3f6d1841,58,58),(0x550aea8f6daf9dc8a6e1a1,59,59)]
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
theorem conclusion : AffineWireTree.Solves t9065 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9065

namespace W113Vega13.C00.N9067
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9067
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9067.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x5d7f60f68f7634f1a7ef3190,0x1001010121000,[.raw 2 0x1f7777f 19 0x13302053b0535052e0a240421041d020f0f0f]⟩,⟨2,0x23ac869afdb6b5090f70d88e,0x11021000011,[.raw 2 0x3d7dff5 32 0x13a02323732346931012a01d2242a180a130a1214110a101e0f01dc0b028419]⟩,⟨2,0x453cd8cb2d7a7e4779d83d28,0x11012000011,[.raw 2 0x3d77ff5 23 0x13a020a3b05310530052e0a2402210220041202110f13]⟩,⟨2,0x364ae792c6780165d4dc9040,0x1001020111000,[.raw 2 0x1f7f57f 21 0x133023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x3de8c0e6b4a984d469800d2e,0x1001010100120,[.raw 2 0x1f777df 25 0x13b02053a0538053705340a301e2414230421061d1e031e15]⟩,⟨2,0xf9f5e9319c2445b20d3ef14,0x21011000011,[.raw 2 0x3f75ff5 31 0x13a02053b05350a34143205311e301424462202210620021d0811020f2d1b]⟩,⟨2,0x282d92dac4374797762a94dc,0x20110101100,[.raw 2 0x3fd775f 23 0x136020a3b0a350a340f30052c0a23061d0213020d1413]⟩,⟨2,0x29dc43c40a90ae7988e75e60,0x1000010121101,[.raw 2 0x1ff775d 28 0x13501340131012d0224020b053b053905330530052f0220081d0f0f]⟩,⟨2,0xfe6bc5ea64ce9a7a5fc6b8e,0x1120010001110,[.raw 2 0x17f7f57 25 0x13b0134013006053a0f360a3505300a22061d021902120f11]⟩,⟨2,0x3ed1d22d41e11369101148a0,0x120010001111,[.raw 2 0x37f7f55 23 0x134020f3b0a3a14360f35053319300a22061d04131413]⟩,⟨2,0x768c20a69a031395586cd03c,0x2001010100110,[.raw 2 0x3f777d7 8 0x13b020130020004]⟩,⟨2,0x25df6ee0ed4c30e1385c0fc0,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2e012a012946240a210a1f0e1b0a187811013302]⟩,⟨2,0xddc37add3a741b76809a1cc,0x1000010121100,[.raw 2 0x1ff775f 22 0x13102012a01290128012701261421461d141a01af11]⟩,⟨2,0xda2a543f66806e3474c8c4e,0x110101211001,[.raw 2 0x35ddd7d 34 0xa3a05350f340a300a2d022801aa24018c2314210620041d1e1c041201961b013b02]⟩,⟨2,0x28a966bbb0a2f0e3c09ad3e6,0x11010200011,[.raw 2 0x3d77ff5 25 0x13a0222040a3b05310530052e0a2402210220041202110f13]⟩,⟨2,0x113419e4d9ad3fde0e92ef54,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x98cbbaaac7b42213d38d564,0x110101011021,[.raw 2 0x35ddd7d 25 0x53a0538053705340a301e2414230421061d1e031e15013b02]⟩,⟨2,0x7a772d64f4d664ef7024d60,0x110121011001,[.raw 2 0x35ddd7d 31 0xa3a143714360a3514341431143001281e24061f0a1d021804122d1b013b02]⟩,⟨2,0x124dcf6adce1097737ea3c78,0x1100120111100,[.raw 2 0x17df55f 32 0x323732346931012a01d2242a180a130a1214110a101e0f01dc0b028419013a02]⟩,⟨2,0x11f3b667d19d1ac08f16f7d6,0x1021101110000,[.raw 2 0x1f5d5ff 23 0xf3b0a3a14360f35053319300a22061d04131413013402]⟩,⟨2,0x992e3be8a2dc80ae2f6a94,0x1101021010011,[.raw 2 0x177ddf5 25 0x53b193705320a310a30052c0a2404130212040e1e15013602]⟩,⟨2,0x71012819225a4741ea4bd9a,0x111101020010,[.raw 2 0x355dff7 28 0x53b053905330530052f0220081d0f0f013501340131012d0224020b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9067.length) := [(0xe88aeb2f63f9f8a4216db3c,13,18),(0xede8ca5249d6c4444b6f0488,13,44),(0x9771857f28b643b321429a0,14,19),(0x12f07280f508077478545dd4,15,33),(0x144c91707f31968e8fa9c7e4,15,56),(0x13c006c8565e55dbe9508184,16,24),(0x8ef863fb84169a55c79c3ed2,16,50),(0x1749dc8da55a2bad83d12a3c,16,52),(0x2cc221e25a7a8f88efb465e8,17,19),(0x6650734e563cf1e22a4520cc,17,48),(0xbfbd04af9cfee1d2df3edf2,18,38),(0x671637f8a106609896d08a,18,39),(0x64ab49f60a2c4e6cda33a6c,18,41),(0x7eaf4c347cf8a9045cd932a,18,42),(0x4babaad360c221c9b1d65120,19,29),(0x4387cf2402bc47d0ef636db8,20,36),(0x1c2ff52f425b02dedc9740ed0,22,36),(0xbc21c6b01a19ea4546de17f6,22,46),(0x2657e70183ead33be2bc86a,22,47),(0x1443dcd7724c612063567c92e,22,49),(0x966ffa931742b201fa3c50e,22,55),(0x83a70d00e40d4db228d5280,23,51),(0x2e62c5d7b1c34186d321e172,23,58),(0xa9412d58202df550be5522c,23,59),(0x13ec595064e9dda61193de3c,24,29),(0x895397508c2c1ba6cf5b2368,24,35),(0x1389ff0a4e55e3f02a7eb3fe8,24,51),(0x8f1eae1bcb73c4590ad87a46,25,50),(0x1f540c106c7b7d861e348d22,25,51),(0x2ac7361a1fbb8d275ad62028,25,53),(0x11d0eb073ae98aa30cca9170,26,49),(0x1fb88d381178bc9d0a58d9b0,27,35),(0x56393fc41dc23c84786831e,27,39),(0x2eb11af22e27e82f1387e2,28,55),(0x4498de95b547426dd25cfc,29,39),(0x58c55923df16545d571c71e,29,41),(0x219e98e1904ac7ad48be66c,29,42),(0x1a69631b2502addba13cbc62,31,54),(0x1d6c904645663d05dc46bec,32,32),(0x550ea8aae0f8ae63518cc68,32,42),(0x264a20475d2a03433c3b74,32,53),(0x1b15e71279ba0092e21f248,33,42),(0x20266135ca5c2ef8469548cb8,33,48),(0x2c4d31f4c0d8c084554161c,34,40),(0x73c5340ff5ac3978f6a4106,34,41),(0x580098fe51b36c4548075e06,35,38),(0x72207f2b2e714908be4a5370,36,38),(0x2091e9e5257098e35b1ec82a,36,42),(0x143f28994d8a35cce3f466ef,38,48),(0x203f6585bc1610572106aeaf,38,59),(0x906706b45ad0ba6ef6cb22,39,44),(0x7c4d14ca2d84c9987986b0b,39,48),(0x8f86a197c8e9f83d0d92f73,39,50),(0xd7a6b80e19a2d7e85c5ba77,39,58),(0xcb93a30a858557c8ae415cd,39,59),(0x122a8878f9decaad231603f8,40,51),(0xb8ffaec4a7a5cf52ffa707b,40,52),(0x10ed8e1ae3e84592aceb5bcf,40,54),(0x103cd5d2399f80f72e39d36f,40,58),(0x4f581303183ff072db78e2,40,59),(0x19d0b30fbfe8010d43594083,41,44),(0x40d03d23eb28685f6c863a3,41,52),(0x172d58ffd26c1df41aaf31c1,41,53),(0x50618632e186a21de5e49a3,41,54),(0x27fce3c9128092d1ac92b9,42,42),(0xaa83bd7a303c247c84390c9,42,52),(0x30b08e6488f96a5872be1d2,42,53),(0x6f38c2e975b699cb9e28cbf,42,54),(0x5eb97c2487bf8d13d9465756,54,54),(0x18997960a834a5b5e3f7b9934,58,58)]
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
theorem conclusion : AffineWireTree.Solves t9067 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9067

namespace W113Vega13.C00.N9068
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9068
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9068.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,45483,0x21011000011,[.raw 2 0x3f75ff5 23 0x13a020f3205310f300a2428220221042004110a0b1913]⟩,⟨2,0x2a1ed,0x11021000011,[.raw 2 0x3d7dff5 32 0x13a02323732346931012a01d2242a180a130a1214110a101e0f01dc0b028419]⟩,⟨2,0x44a21,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013b02]⟩,⟨2,60603,0x1001010121000,[.raw 2 0x1f7777f 23 0x1330205320531052e0a2402210220041d02130a020f13]⟩,⟨2,15415,0x1100120111100,[.raw 2 0x17df55f 32 0x323732346931012a01d2242a180a130a1214110a101e0f01dc0b028419013a02]⟩,⟨2,23696,0x1120100111100,[.raw 2 0x17df55f 23 0xf3205310f300a2428220221042004110a0b1913013a02]⟩,⟨2,91517,0x1001120111000,[.raw 2 0x1f5f57f 33 0x19384b377d3603db337d2c0429062704a624501d01aa180a133c12068719012e02]⟩,⟨2,80005,0x110021000111,[.raw 2 0x35fdfd5 33 0x12e0219384b377d3603db337d2c0429062704a624501d01aa180a133c12068719]⟩,⟨2,54630,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2e012a012946240a210a1f0e1b0a187811013302]⟩,⟨2,0x2ab9d,0x10120101100,[.raw 2 0x3ddf75f 8 0x136020137020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9068.length) := [(7438,0,0),(16589,0,1),(16151,0,2),(15626,0,3),(15521,0,4),(16294,0,5),(16237,0,6),(15628,0,7),(16428,0,8),(16323,0,9),(15458,0,10),(15222,0,11),(16022,0,12),(7552,1,1),(15547,1,2),(16060,1,3),(15782,1,4),(15931,1,5),(15516,1,6),(16196,1,7),(15849,1,8),(15845,1,9),(16113,1,10),(16125,1,11),(15724,1,12),(7832,2,2),(15882,2,3),(15906,2,4),(15905,2,5),(15456,2,6),(16077,2,7),(16053,2,8),(16015,2,9),(15910,2,10),(16044,2,11),(15820,2,12),(7823,3,3),(15761,3,4),(16108,3,5),(15643,3,6),(15923,3,7),(16260,3,8),(16293,3,9),(15635,3,10),(15657,3,11),(15917,3,12),(7536,4,4),(16625,4,5),(16158,4,6),(15897,4,7),(16395,4,8),(16322,4,9),(15627,4,10),(15183,4,11),(15899,4,12),(7612,5,5),(15823,5,6),(15828,5,7),(15240,5,8),(15323,5,9),(16196,5,10),(16510,5,11),(15891,5,12),(7267,6,6),(16333,6,7),(16473,6,8),(16416,6,9),(15711,6,10),(16215,6,11),(15772,6,12),(7831,7,7),(15748,7,8),(15718,7,9),(15907,7,10),(15783,7,11),(15940,7,12),(7430,8,8),(14983,8,9),(16412,8,10),(16528,8,11),(15894,8,12),(7553,9,9),(16348,9,10),(16355,9,11),(15879,9,12),(7804,10,10),(15563,10,11),(15924,10,12),(7601,11,11),(15933,11,12),(0x28c93,11,19),(0x155f42,11,34),(75438,11,49),(0x4c5bc,11,50),(0x1f170,11,57),(7936,12,12),(77473,12,14),(0x99456,12,17),(0x228e1b,12,29),(0xb4a8d,12,32),(0x7c8bc,12,47),(0x899be,12,48),(0xa8b66,12,50),(0x89004,12,52),(0xebdc6,14,35),(0x48976,14,44),(0x5a1d6,14,52),(0x355ba,14,53),(0x86b09,14,57),(92120,17,34),(0x127a3c,17,36),(0x768c0,17,49),(45451,18,18),(9723,18,29),(0x11ee4f,18,35),(61643,18,36),(98205,18,44),(10700,18,48),(25386,18,51),(21166,18,53),(62177,18,59),(15575,19,19),(0x6acd1,19,50),(6924,19,55),(0x30da1,19,57),(0x1e7a12,24,34),(0x4ef97,29,49),(0xc4154,29,57),(32418,33,49),(0x467272,34,36),(0x1c52be,34,49),(0x179ae7,34,52),(0xa84d8,34,55),(99253,35,49),(0x14a093,35,52),(0x16c5d3,35,53),(0x41b00c,36,44),(0x377aec,36,48),(0x3b1a86,36,52),(0x504cbf,36,53),(0x390aa4,36,54),(0x178124,36,57),(13864,42,48),(16272,42,52),(0x3b5c0,44,48),(0x1861ec,44,49),(0x11083b,44,51),(0x3a419,44,53),(0x3002a,44,54),(0x961a5,44,58),(11796,47,57),(0xbce4d,48,49),(0x3b704,48,50),(0x13a3a0,48,52),(0x867b5,48,53),(0x110fb9,49,49),(0x5cc5e,49,50),(0x1891f,49,52),(69729,49,56),(0xd7adc,49,57),(57235,50,52),(0x1007f3,50,57),(0x97b61,51,53),(0x8215d,52,52),(0x3b8f1,52,53),(0x499ba,53,58),(0x48c96,55,57),(0x1ed903,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(539,![24,-40,-8,14,-37,24,24,6,-6,-6,12,-13,-5]),(486,![19,-21,-16,-4,5,0,-40,16,14,14,-2,10,-5]),(524,![33,-10,-1,15,29,-31,5,0,-40,-34,22,34,-2]),(0x244bc,![0,0,0,0,1,1,0,-1,4,-4,-1,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t9068 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9068

namespace W113Vega13.C00.N9071
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9071
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9071.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x54983,0x210010000111,[.raw 2 0x3df7fd5 27 0x13b02053719330a3001270a240420041d06130a1208110a034117]⟩,⟨2,0x292bd,0x1001010121110,[.raw 2 0x1f77757 10 0x1330202020106013902]⟩,⟨2,21128,0x1001010121100,[.raw 2 0x1f7775f 21 0x133020204053b053014240a230221061d0219140f]⟩,⟨2,8117,0x110101020001,[.raw 2 0x35ddffd 10 0x1390201330202020106]⟩,⟨2,0x3d590,0x110101020011,[.raw 2 0x35ddff5 21 0x53b053014240a230221061d0219140f0133020204]⟩,⟨2,0x20e39,0x1001121111000,[.raw 2 0x1f5d57f 30 0x46331430142f03271e24082108200e1d1019161826173c0601a519013b02]⟩,⟨2,34252,0x10120101100,[.raw 2 0x3ddf75f 8 0x136020137020c04]⟩,⟨2,35375,0x1101021010011,[.raw 2 0x177ddf5 8 0x137020c04013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9071.length) := [(14272,0,0),(28883,0,1),(28888,0,2),(28867,0,3),(28810,0,4),(28902,0,5),(28587,0,6),(28776,0,7),(28725,0,8),(28866,0,9),(28546,0,10),(28876,0,11),(28991,0,12),(0x1311cd,1,1),(28559,1,2),(28760,1,3),(28453,1,4),(28761,1,5),(29240,1,6),(28851,1,7),(28910,1,8),(28607,1,9),(29237,1,10),(28517,1,11),(28480,1,12),(0x12dedc,1,25),(0x33622,1,39),(0x3fb9a,1,53),(0x3afc2a,1,59),(14319,2,2),(28749,2,3),(28660,2,4),(28739,2,5),(29023,2,6),(28818,2,7),(28816,2,8),(28630,2,9),(29030,2,10),(28582,2,11),(28563,2,12),(14372,3,3),(28853,3,4),(28696,3,5),(28752,3,6),(28741,3,7),(28746,3,8),(28722,3,9),(28761,3,10),(28751,3,11),(28718,3,12),(0x2efe0d,3,36),(0x98c42,3,48),(0x186d18,3,50),(14289,4,4),(28895,4,5),(29027,4,6),(28816,4,7),(28840,4,8),(28602,4,9),(29056,4,10),(28508,4,11),(28599,4,12),(14355,5,5),(28739,5,6),(28723,5,7),(28715,5,8),(28765,5,9),(28712,5,10),(28758,5,11),(28735,5,12),(14127,6,6),(28675,6,7),(28602,6,8),(28987,6,9),(28233,6,10),(29169,6,11),(29160,6,12),(14384,7,7),(28740,7,8),(28806,7,9),(28696,7,10),(28824,7,11),(28799,7,12),(14347,8,8),(28846,8,9),(28633,8,10),(28879,8,11),(28872,8,12),(14350,9,9),(29010,9,10),(28626,9,11),(28611,9,12),(14102,10,10),(29174,10,11),(29151,10,12),(14276,11,11),(28511,11,12),(14231,12,12),(0x13a118,18,35),(0x2444c,18,44),(0x1c386,18,48),(2168,21,39),(0x73630,25,44),(0x3da32,25,49),(0x5d94a,25,50),(0x5df22,25,53),(0x2db7f,25,54),(0x3952d,25,59),(0x27120,26,49),(62886,27,35),(0x2adbb,29,29),(0x1b78e3,29,35),(0x14e8c2,29,36),(34033,29,39),(0x36170,29,43),(0xaa27a,29,44),(0x137445,29,53),(0x83216,29,57),(0x725fb,31,35),(0x2a645,31,49),(12448,31,50),(0xe6fc2,32,36),(16159,32,39),(0x3b592,33,48),(6527,35,39),(36306,35,42),(0x39b5d,35,44),(0x2bc9f,35,50),(0x7e617,35,53),(0x1496af,35,56),(0x2f3e8f,35,58),(0x2f3fa,35,59),(17580,36,39),(0x328dc5,36,44),(0xee116,36,51),(0x218e81,36,53),(0x24330c,36,54),(0x2d545,36,58),(18510,39,43),(16713,39,47),(63737,39,49),(88494,39,50),(77552,39,53),(23637,39,54),(11494,39,59),(12231,42,54),(0x1be7c,43,53),(0x24405,43,54),(0x1da2b,43,56),(0x44a29,43,58),(0x86a79,43,59),(0x19089,44,44),(0x713ef,44,51),(0x5bf98,44,57),(0x5d1ce,44,58),(0xf59be,44,59),(97533,48,53),(0x9cceb,48,56),(0x22158b,49,53),(0x38dda,49,56),(0x5ec47,49,58),(0x111412,49,59),(0xd7d74,50,58),(0x139208,51,53),(0xea549,51,54),(0x1fd83,51,59),(0x425e6,53,53),(0x37143,54,58),(0x88099,54,59),(0xab03d,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1b685,![1,-1,-1,0,-1,1,-1,-4,0,-1,3,3,3]),(37941,![0,4,0,3,1,-1,4,-1,-3,-3,0,1,1]),(493,![16,-32,-20,0,-20,1,38,5,10,-17,40,-27,-28])]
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
theorem conclusion : AffineWireTree.Solves t9071 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9071

namespace W113Vega13.C00.N9072
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9072.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,89418,0x1001010121100,[.raw 2 0x1f7775f 10 0x1330202040139020104]⟩,⟨2,87272,0x1001020111000,[.raw 2 0x1f7f57f 21 0x133023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x48294,0x110101020001,[.raw 2 0x35ddffd 10 0x1390201330202020106]⟩,⟨2,0x27a15,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13b02012e02]⟩,⟨2,0x4137d,0x110010002111,[.raw 2 0x35f7fd5 6 0x13402013b02]⟩,⟨2,79832,0x10120101100,[.raw 2 0x3ddf75f 8 0x136020137020c04]⟩,⟨2,18449,0x1101021010011,[.raw 2 0x177ddf5 8 0x137020c04013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9072.length) := [(1925,0,0),(3396,0,1),(3647,0,2),(3492,0,3),(3750,0,4),(3717,0,5),(3839,0,6),(3396,0,7),(3883,0,8),(3205,0,9),(3747,0,10),(3646,0,11),(3256,0,12),(1992,1,1),(4270,1,2),(3983,1,3),(4244,1,4),(3540,1,5),(3253,1,6),(3565,1,7),(3484,1,8),(3515,1,9),(2758,1,10),(4212,1,11),(3824,1,12),(0x127ce3,1,19),(0xf6e4f,1,46),(0x58097,1,52),(0x18f566,1,55),(0xfeca8,1,58),(1840,2,2),(3795,2,3),(3780,2,4),(3226,2,5),(3264,2,6),(3798,2,7),(3131,2,8),(4328,2,9),(3274,2,10),(3882,2,11),(4141,2,12),(1929,3,3),(3811,3,4),(3481,3,5),(3389,3,6),(3713,3,7),(3389,3,8),(3930,3,9),(3267,3,10),(3859,3,11),(3976,3,12),(0x15ae9d,3,36),(1983,4,4),(3215,4,5),(3399,4,6),(3501,4,7),(3335,4,8),(4083,4,9),(3206,4,10),(4080,4,11),(3928,4,12),(1829,5,5),(3766,5,6),(3799,5,7),(3616,5,8),(3929,5,9),(4156,5,10),(3271,5,11),(3690,5,12),(1910,6,6),(3673,6,7),(3772,6,8),(3522,6,9),(4142,6,10),(3201,6,11),(3421,6,12),(1859,7,7),(3754,7,8),(3515,7,9),(3620,7,10),(3653,7,11),(3636,7,12),(1782,8,8),(3859,8,9),(4165,8,10),(3215,8,11),(3614,8,12),(1494,9,9),(2970,9,10),(4073,9,11),(3519,9,12),(2204,10,10),(3020,10,11),(3055,10,12),(2016,11,11),(4040,11,12),(1895,12,12),(8604,14,33),(89288,14,53),(0x5deea,17,35),(2699,17,39),(0xbfe57,18,35),(18912,18,48),(25028,19,29),(0x26797,19,32),(0x2a351,19,34),(0x5f79b,19,35),(0x1db22,19,44),(0x1f7e6,19,50),(7267,24,35),(6170,24,39),(61756,25,44),(8662,25,49),(0x2bb78,25,50),(57815,25,54),(0x2f856,26,49),(0x80d19,27,35),(0x3f655,29,35),(0x728e4,29,36),(31473,29,39),(0x631c3,29,44),(69579,29,48),(0x45679,29,53),(0xd4e63,29,57),(0x4adbc,29,58),(0x3b8f5,31,49),(0xd3dac,32,36),(9502,32,39),(2148,33,39),(29364,33,43),(66377,33,57),(0xbadfc,34,36),(0x187bb4,34,59),(0x98cdc,35,36),(0x1ee469,35,44),(0x50146,35,50),(0x8fbc2,35,55),(0xd9b80,35,56),(0x36bf1f,35,58),(65919,36,39),(0x4114fd,36,44),(0xc2357,36,51),(0x104b61,36,52),(0x54751,36,58),(10582,39,47),(6059,39,49),(64960,39,50),(74945,39,59),(19205,42,59),(54291,43,44),(0x47b0d,43,58),(0x52a46,44,55),(0x26866,44,57),(0xcde82,44,58),(0xbb09f,47,53),(0xd3dba,47,54),(0x7d656,47,59),(12622,48,53),(0x1b12c,48,56),(0x150372,48,58),(0x17accd,48,59),(0x817c1,49,56),(74504,49,58),(0x1293ba,49,59),(0x47cd3,50,55),(0xadf20,50,58),(0x1d178a,51,53),(0x1834c0,51,59),(0x95a8b,53,57),(0x6bd95,54,58),(0x9f041,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1c107,![1,0,0,0,0,1,-1,-4,0,-1,3,2,3]),(829,![10,-31,-24,-18,-24,15,21,1,17,-15,40,-30,-20]),(0x1e8bf,![1,0,2,-2,0,-1,4,-1,-2,0,0,1,1]),(1835,![20,18,-27,-9,-10,-21,-6,8,-22,40,16,-12,16])]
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
theorem conclusion : AffineWireTree.Solves t9072 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9072

namespace W113Vega13.C00.N9075
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9075
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9075.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2981edeea71bcd4c94660,0x20010001111,[.raw 2 0x3ff7f55 32 0x13c02323a19394b354b33193101af30072a02270626642301fa22501d02ac19]⟩,⟨2,0x195802528e78c21a79000,0x110010001121,[.raw 2 0x35f7f5d 6 0x13402013a02]⟩,⟨2,0x9ad901b53e86b75adc530,0x10010002111,[.raw 2 0x3df7fd5 27 0x13c02053719330a3001270a240420041d04130c1208110a014117]⟩,⟨2,0xd7910f728d18e5ccf3c9e,0x10010001112,[.raw 2 0x3df7f57 29 0x13c02193905370a350a33012a0a2204180a130c120211020f020e4119]⟩,⟨2,0x4984e8f5ee9d45f5b1ffc,0x1001010121000,[.raw 2 0x1f7777f 23 0x1330205390535053205310a2f0a220621021d02131413]⟩,⟨2,0xee1423a8d88d8b12f2648,0x1001020111000,[.raw 2 0x1f7f57f 21 0x133023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0xc20c5c7a1ed8a32c337e,0x1101101110002,[.raw 2 0x175d5ff 29 0x193905370a350a33012a0a2204180a130c120211020f020e4119013c02]⟩,⟨2,0x390258b0bcc72c9fc,0x1101101112000,[.raw 2 0x175d5ff 27 0x53719330a3001270a240420041d04130c1208110a014117013c02]⟩,⟨2,0x6b323137219531a0055ee,0x10120101100,[.raw 2 0x3ddf75f 8 0x136020137020c04]⟩,⟨2,0x84addbb059d7a38d910c,0x1100010121100,[.raw 2 0x17f775f 25 0x131020b04143c0f3a0a360a350530052b101d021802172313]⟩,⟨2,0xca94d5e8024dd9c0419bc,0x120101010001,[.raw 2 0x37dddfd 27 0x13902053c053b053305321431012714230a1d0616041402112317]⟩,⟨2,0x7cb7a992a0a9e7e54c60c,0x110101020001,[.raw 2 0x35ddffd 29 0x139020a3c053a0537053305321e3101270a220a1d081a04110a012319]⟩,⟨2,0x517a39cfc4afeb87f4558,0x1000020111100,[.raw 2 0x1fff55f 35 0x13102643903a93702933602932c0c2a02280b2702ac240a1f01821d3c1b321205ee19]⟩,⟨2,0x1de15ae06331678d5c18e,0x1101021010011,[.raw 2 0x177ddf5 8 0x137020c04013602]⟩,⟨2,0x12657859ae295ce291a40,0x1010120101100,[.raw 2 0x1ddf75f 8 0x136020c04013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9075.length) := [(0x63e60819d8674586eeb48,13,14),(0x1412dfe4ed672b26ca92c,13,18),(0xe3790a21125dd6f819d8,14,14),(0x414b144ae5a6409ffeb80,14,18),(0x2f04a29e4d56b78002968,14,25),(0x9769a6d47627f424d3f8,14,28),(0x222b02061f990692eca968,14,35),(0x5b2c47693749bb1e63a0,14,39),(0x12f1b15456ac699b7ee84,14,46),(0x50bd07c7d25b209f100fc,14,52),(0x4a83b7abb2e442c0edc08,16,18),(0x16eb15831453f01a0c190,17,29),(0x10820554648cdbefaf688,17,39),(0x1cce6c70ed85774568fe,17,41),(0xacc056323f13a0e791282,17,47),(0x2e652bde48734361814220,18,35),(0x24770edbe93fef06efac,18,42),(0x9a359a56d1d6edcf5cc48,18,43),(0x1a6927a36b29e5423bbcca,18,47),(0x1085f538e1d0b639393abc,18,49),(0x309e26f24b9a7b5b4b646,18,50),(0x2b41c944379cb5086e3122,18,51),(0x31b262008b84bbbad781d4,18,57),(0x1fe8f8d4011d65a40c116c,19,35),(0xd556ae37971ee99b97de,19,41),(0xee9e95f4892b8650a89a,19,42),(0x157700bc2d7529a85b2328,20,57),(0x15181b315a99957a76354,21,44),(0x73cd53ea932e7f36d93b8,23,35),(0x29118355be6eeafc57864,23,51),(0x599bf276b6888182e118,24,34),(0x2445a1aeeb26c75254f02,24,39),(0x3c8c2972b86fc2cbca1a,24,54),(0x96af016071ba2c39c4ffc,24,58),(0x9072bdac574a539c133e,25,42),(0x352ce9138370fe714af0c,25,55),(0xf2708165bb84654002c58,26,35),(0x240252fe24eb3d784258a0,26,49),(0x7deb9e4459bb3e6d0fac,26,51),(0x163fdbd8599a47cef7922,28,49),(0x436e95e60e511ca5d954,29,29),(0x1a51bb516c5dbdf175e4e,29,42),(0x6ebb201e61d1dcc2d22c2,29,53),(0x4ad627ad3b82a542141e,29,58),(0x2154fd439da2cc4cdfa88,30,51),(0x4445c020859e42f41baeac,31,35),(0x1f832ecd182d87b78acb4,31,39),(0x25352d068f1b1f50b4cf4c,31,60),(0x16e196f8e79a56edfa9d78,33,48),(0x12dd4529eb19630cdf016,34,42),(0xbd9c66617592eb016c04,35,42),(0x70680953b2aa8c7513526,35,55),(0x6e3cc934bf2f867f28c6,36,38),(0xbd61e1caeb19a049da56,38,48),(0x7cfa6ce1491c6e54ed42,38,51),(0x881a43925ee5f47542,38,58),(0x4ea1f1a8ae55646ae117,39,42),(0x5ee88b7c68769a48b737,39,48),(0x17d7d1bec4c44eba7bd33,39,49),(0x2139d9515db655d5acde,39,53),(0x27e0732f12132e29786e6,39,54),(0x157a90e02a1bc9d3edad8,39,57),(0x2009124ddcba03a47da1a,39,59),(0x548c8ddba655e45a690c,40,43),(0x5f7c73d0bfd36adabde9,40,48),(0x13282c3c24db0ef3a15e0,40,49),(0x170860808d3803a446d3f,40,51),(0x27452691db40c4fab61bb,40,57),(0x2271bcd2fe6c2472189b9,40,60),(0x384e79d67d15128cd5d6,41,51),(0x48268759d675c06e1ba,42,42),(0x2932b0c5cdf13dc43e2b3,42,44),(0x173967e3ccbd9319e7649,42,54),(0x2dee5bd363835cef19185,42,60),(0x1d48730f026a0454a2088,59,59),(0x31e8d9c213c9b1b4ada0f8,59,60)]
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
theorem conclusion : AffineWireTree.Solves t9075 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9075

namespace W113Vega13.C00.N9076
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9076
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9076.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x7ae1e4054f042587d69c,0x2010010001111,[.raw 2 0x3df7f55 6 0x13b02013c02]⟩,⟨2,0x148c4f160e8a257b7f78,0x210010001111,[.raw 2 0x3df7f55 6 0x13402013c02]⟩,⟨2,0x1feef8cfdd0f8a327c3a,0x110010001121,[.raw 2 0x35f7f5d 6 0x13402013a02]⟩,⟨2,0xf3e27dcfc60e4c86a52,0x1020010001111,[.raw 2 0x1ff7f55 19 0x13b020a3c0a3605330a230220061d020e0f0f]⟩,⟨2,0x11fd7874a5bc54efdc76,0x1001120111000,[.raw 2 0x1f5f57f 33 0x19384b377d3603db337d2c0428062704a624501d01aa1832131412068719012e02]⟩,⟨2,0x8379269917674cc34f92,0x1001020111000,[.raw 2 0x1f7f57f 21 0x133023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x214a318875b0a1a23f0e,0x1001010121100,[.raw 2 0x1f7775f 10 0x1330202040139020104]⟩,⟨2,0x2f2ec91b5b1b631fa222,0x1201101110000,[.raw 2 0x1f5d5ff 6 0x13c02013402]⟩,⟨2,0x7a7fde36699cd83fafa,0x110101020011,[.raw 2 0x35ddff5 10 0x1390201040133020204]⟩,⟨2,0x48659a2cba06bc6dc31e,0x10120101100,[.raw 2 0x3ddf75f 10 0x13602013c013b013706]⟩,⟨2,0x6c05262785d28fa31ed8,0x110101020001,[.raw 2 0x35ddffd 10 0x1390201330202020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9076.length) := [(0x73f4ce32ace57c9b9038,3,47),(0x7073fd6553b9a784299c,3,48),(0xa888bea5081e53fe62bac,3,49),(0xa36105e82e2495c0e470,3,51),(0xbe1bdfcb4c060b504839a,3,57),(0x35264a100729c2259ec,13,53),(0x754edb5aef2b810e21bc,14,35),(0x21deb6558c65f1d1bce,14,44),(0x6fe1d53e5add0eddd780,14,52),(0x31688958f61944f98196,14,53),(0x427ecc0795ef62ba2ee,17,39),(0x31cc53139c83b27a5116,17,48),(0xcee4d87bdce36813458a,17,49),(0x32721b00cf6ede0ad5de,17,51),(0xbe78039ee27534d0cfa4,17,58),(0x49820dc2dbdd2cc932e6,17,60),(0x1b9c7950fb2f6b0404724,18,35),(0x62b01cbbe5eda40cfc7a,18,57),(0x232347ea79d57cc0abcc,18,60),(0x1335d8c8c532b2881974,19,19),(0xbe4bb9304cdc71afe7ac,19,34),(0x5eb5bf74a793045b20ac,19,35),(0x1a6bfd453685dd0f96c,19,42),(0x40ec2ff365dfa10826fe,22,50),(0x10f070ef611a158f4b30,24,39),(0x4a189c4391b615cebcc,25,25),(0x405a7d0cc533e43acb48,25,35),(0x5226babeaa2ce45fc76,25,42),(0xf58bc483c688e9c922c,25,55),(0x1c0a558225d0c77d4bb34,26,51),(0x210e2ee225100f12000a,26,58),(0x378df3a2501ec00afe8,27,35),(0x1f892af3fed87537392,27,39),(0x277748fd317439508bd8,29,32),(0x5806b730ca30c4d1f96,29,39),(0x1d051190e81558eb202,29,42),(0x3931884c17dc3efd243a,29,53),(0x56a7827ac5d8386b487a,29,57),(0x73b7e7d67c364151cb0,29,59),(0x219301f886b400645c4d8,31,35),(0x16960829ba7a4c1bc7c2,31,39),(0xae1159af6a8169bb0f8,31,57),(0x2062aafffe6d052e2680,32,59),(0x4e41dce2d84a1900b4f6,33,50),(0x372a9011f5f6ff0d3a1e,33,57),(0x18ca5b5bf9e7d2a46f764,34,56),(0x2eae6cad51dd6a277ee02,35,50),(0x3facdab626f91ca1c142,35,53),(0x106dfcc80347eba73a4,36,39),(0x12fdf0ed572dd921f111c,36,54),(0x66a868350da43a5e60,39,39),(0xae7907af42672eb3932,39,44),(0xeef057c9f04ad79bff,39,47),(0x13ab6959e7630c9b4b45,39,52),(0x16ff72f760e2efd1a2a,39,55),(0x538818b1264ee5a122a,39,59),(0x59f1993f513c9825fe0,42,44),(0xe5c1a14ccb0bd58948,42,58),(0x17ef9e38f07f8fa5775a5,43,44),(0x422b44e356285a73156d,43,54),(0x5aa4c4adcd34278b4648,44,49),(0x49855c760077f45421004,44,57),(0x2495c62c7c837b22460dd,47,53),(0x63506825050bda11bee0,47,54),(0x1470de84a21e38437c181,47,56),(0xe0486bfb0e5dcff7c8f0,48,52),(0xb826ba6811cc851359ba,49,52),(0x7d549abbfa030c055320,49,56),(0x7b8b296a2c447c9f69c4,50,53),(0x33ac8a9ac0017e899906,50,56),(0x2c176fbb3511117353aa,50,58),(0x183ce3f4897741d42d098,51,53),(0x88630753c0342d56db6,51,55),(0x1cf19d0a64eb2084c1bb,52,58),(0x40ad7bf5caa056754565,53,57),(0x1541c895252600867b58f,53,60),(0x14448725382044419c986,54,54),(0x1f3bb91df954ed2dff439,54,57),(0x3f69f699df3b0c7ab58d,55,55),(0xc0ceee45e9245976bfe9,56,58),(0x9133b7e9f6e89983432c,59,59)]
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
theorem conclusion : AffineWireTree.Solves t9076 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9076

namespace W113Vega13.C00.N9077
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9077
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9077.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xc1f7d54d2c91f0f356,0x210010001111,[.raw 2 0x3df7f55 8 0x13402013b020c04]⟩,⟨2,0x13f4e08c4fb4bcf4494,0x110020001111,[.raw 2 0x35fff55 21 0x134020a3b193905310a2b01270a240a190c182311]⟩,⟨2,0x61ba061851ea5fd65ea,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013b02]⟩,⟨2,0x4e8a7ff71158be39450,0x1210010001111,[.raw 2 0x1df7f55 8 0x134020c04013b02]⟩,⟨2,0x242e35565fea1950c74,0x110010001112,[.raw 2 0x35f7f57 12 0x13402013b0135012c022408]⟩,⟨2,0xd84a41b4e78e37b65ec,0x1001020111000,[.raw 2 0x1f7f57f 21 0x133023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x3c7b288c543e85ab31e,0x110101020011,[.raw 2 0x35ddff5 10 0x1390201040133020204]⟩,⟨2,0x78057ccc9e5c0e788b8,0x1201101110000,[.raw 2 0x1f5d5ff 8 0x13b020c04013402]⟩,⟨2,0x2143aaaef790e4f85ee,0x1001010121100,[.raw 2 0x1f7775f 10 0x1330202040139020104]⟩,⟨2,0x9c30eb7691428d7a2b6,0x110101020001,[.raw 2 0x35ddffd 10 0x1390201330202020106]⟩,⟨2,0x27eaa0c422257ef9386,0x102101111000,[.raw 2 0x37dd57f 8 0x13b020304013202]⟩,⟨2,0x94fcec2132bf7bcc8c,0x1000120111100,[.raw 2 0x1fdf55f 30 0x18231012a01d22414210a193e180a170a100a0f029d13013b012e012c06]⟩,⟨2,0x10c5b243d96aa5daba6,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202013b020304]⟩,⟨2,0x5f4faf62504bcd714de,0x10120101100,[.raw 2 0x3ddf75f 8 0x136020137020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9077.length) := [(0x4dc86535a358ec384156,3,47),(0x160a23c0d7b0c082a332,3,48),(0x4694c961046fc614daee,3,49),(0x8c41366eb2f67093a12,13,44),(0x8993e83c0932093e96e,13,53),(0x102a374c497aa684173c,14,52),(0x603bf4b4a95e677b048,14,53),(0x6dcbeb29c3397e9e628,15,44),(0x285c8a2d10030ec9dd4,16,33),(0x16fed546e136328af2c,16,53),(0x1ce8e654bfca55806e,16,56),(0x9c73d8a4ec44fc763a,17,39),(0x20086d818415dbea04c,17,48),(0x16495e7a5c9d4dbcdd7c,17,49),(0xb78ca34a80ae1103756,17,59),(0x169ead9652abd653a368,18,35),(0x66c88f7d31bb9699f6a,18,48),(0x18a587c58a688366cd86,18,49),(0x3fd6a8fd902a5ef5e80,18,51),(0xdcfe25c8807d41e4f12,18,57),(0x98d8b56ad1511092b70,18,59),(0x3abb0c4e4392be82b00,19,19),(0x10ae976d82b90450cb1c,19,34),(0x1472ba18f88f3fa19688,19,35),(0x698fcf2e18935da30b6,19,58),(0x13750b0dcb4a22ada60,21,52),(0x2448f5a1f0bb64cbb794,22,36),(0x2440e3cbe1401ebba7c,23,59),(0xc69423e30f3ca455ee,24,39),(0xe8d236307d8dded54b0,24,58),(0x5cbce7ad2c1526f76dc,25,44),(0x25f224ac31ec0651ca5e,26,49),(0x29366bc0230977d18dbc,27,35),(0x2be61d76a710c5a51cc,29,29),(0x1374a49b909bf3720e4c,29,35),(0xb6fb9da69b7bcf68820,29,53),(0x2f0869a38ba153f7bce,29,54),(0xaf0e5c0fa43cfa429a,29,58),(0x3ce3e437b291c68727a,29,59),(0x2d18ec5b14be77eafc4,30,36),(0xf68bdbb2a16d589b1c,31,39),(0x5e38b5c2e9faa181412,31,43),(0x5bcc4b41811fa8ea422,31,46),(0x5084aefaf3819176aea,31,47),(0xbc9fdefeae1f6e3b30,31,49),(0x3d0c771195d72949d8c,32,36),(0x24677cc3e4b152ebfaa,32,44),(0xf324f84bb3d0fa9f4bc,33,48),(0x874c558c0cb3ae10044,33,57),(0xb8172b6ee7985fff020,34,56),(0x3d842f8494d359b8e2,35,42),(0x1c08990a09aa7f05f744,35,56),(0x5020139abe2cbb87b4e,36,39),(0x2b75383bc4bfcec9542,39,50),(0xa2cdf32ea4457d82fb,39,52),(0xe750ad43437c4c1c76,39,53),(0x43d2a406682ae9c002,39,55),(0x1847041900315070bfe,40,44),(0x5c313c375d52de7339,41,44),(0x99b35e5132f8c260b,42,53),(0xb2bf73a08ff7d2bc44,42,58),(0xc2883620f1c56f6fb8,42,59),(0x16396a7ad93940efb118,43,53),(0x1376687ec9cdd7ab1b4a,44,46),(0x5f81024454f0e37b912,44,53),(0x11d98ad4cf11b460d409,44,57),(0x85903a8af4bf6f74839,47,53),(0xa64c484faac7b993d3f,48,52),(0x181e59a06890b27add53,49,49),(0x10581cea9781ef7a917b,49,52),(0x2543b06ee1ce602b7049,50,53),(0x16fc942ff5c0db1e8043,50,58),(0x1bf6b795b7901f8915cc,51,53),(0x228dd3c8c57f3a1248bb,54,54),(0x3bc7898491194b7bd17e,54,57),(0xbbeae867b58e0132edd,56,57),(0x22a8214352220278c729,58,59),(0xa945b2d8fd34de84329,59,59)]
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
theorem conclusion : AffineWireTree.Solves t9077 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9077

namespace W113Vega13.C00.N9078
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9078
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9078.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xe216c7c68095f3cf044,0x110101020011,[.raw 2 0x35ddff5 34 0x5380531052c14240a230221061d02130f1105380a3305320220041a02180211140f]⟩,⟨2,0x2f7e93daaa10916ba5e,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x1b9f809f836f30c22010,0x110020001111,[.raw 2 0x35fff55 33 0x1340264384136233546331930282b032701b4242e1d32193a181a13101201c81b]⟩,⟨2,0x73dc391c83669b5edd2,0x120101010011,[.raw 2 0x37dddf5 38 0x5380531052c14240a230221061d02130f110f3805360a350533142c14220220041404111913]⟩,⟨2,0x1ee7eaa3df46132510a2,0x1021010101100,[.raw 2 0x1f7775f 38 0xf3805360a350533142c1422022004140411191305380531052c14240a230221061d02130f11]⟩,⟨2,0x54a308965274039d4ee,0x1021010001011,[.raw 2 0x1f77f75 25 0x12c020a3805351e31012a0a240a220e200e1d021402132815]⟩,⟨2,0x136aadf885cd07bc793c,0x110121000111,[.raw 2 0x35ddfd5 21 0x1931232e012a012946240a210a1f181b7811013302]⟩,⟨2,0x3159fc8d3779a8281a4,0x10120101100,[.raw 2 0x3ddf75f 8 0x136020137020c04]⟩,⟨2,0x28344cc7317ee53e34,0x1011020001011,[.raw 2 0x1d7ff75 19 0x12c020a3805370a3605310221021806130a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9078.length) := [(0x6e8c49b9ff3f6e48ec10,1,25),(0xfc05ad8bd11d0a032792,1,52),(0x9a2a11627d49b9839f06,3,48),(0x5ab846f69bd43abfc6f6,3,49),(0x2c97539b3cda4fcadb04,12,52),(0xbf82651ff892ea76a9c,14,44),(0xcd24428c6cb973d23c,16,44),(0xa85dd0661e32e849838,16,52),(0x1adde5b62d945241c190,16,53),(0x7ef466105e5229f2df0,17,17),(0x70e68a43ac4e4d9de230,17,34),(0x3592d2daa21e77b9e9c,17,39),(0xc2843325981a5147ace,17,50),(0xc946750f38f21dad912,17,52),(0x2f1ed39e483aad43630,18,35),(0x5a1a44a1ea96d912f8,18,39),(0x3706429628eb94d65ce,18,43),(0x8ac981a819ebd9e8578,18,44),(0x126d511f41c8324c927c,18,54),(0x142bc33bc63723954d36,18,56),(0x1d57b6c05ceceae93638,19,22),(0x2fc52015055e890a84,19,29),(0x2376a7e265aa46d3fe1c,19,31),(0x35e7585bda6af0c1553c,19,35),(0x134e394fd743387d66,19,42),(0x206cb1cf3812205eca5e,19,53),(0x1c9b7438d7e121fd5072,19,56),(0xbaa6bccf97497ff3db0,20,36),(0xebf7ce9916a37ca8c2,20,39),(0x2624a84a8f0de5a7cbae,20,56),(0x205f1de659e5fcfc232,22,39),(0x1e20fae16996ff70f84e,22,56),(0x263ee793beaedf8b419c,23,36),(0x1131d7bba48ac889d46a,23,44),(0x7305e636533440e94f0,24,24),(0x6c38f85814af3c8f32fc,24,36),(0xce1cda60f220e724678,24,54),(0x8e55906c7feb322dc84,25,29),(0x5e50cd42ad0ab3a9a04,25,31),(0xef06f3ccf773955e7c4,25,44),(0x16123199d1e3d2193ed2,25,53),(0x2600e4516b007bbee914,25,54),(0x104aa5d4026277e61dfa,26,44),(0x8e49249598ad5aac1f2,26,49),(0x236dab69d0881aa6ee7e,26,56),(0xf30e4d1c35be1a9f6a4,27,56),(0xe5de49f5479d527723c,29,29),(0xad4d82bfad1fca28fa8,29,31),(0x4b0a028ffa73586803c8,29,36),(0xa3ce99d1718159d3d4,29,42),(0x478c2fd519214da6788,29,54),(0x75cdf0c90d75b89ac4d0,31,35),(0x32fe87ed921be92715d0,31,48),(0x733eed8bec53b05b5722,31,56),(0x87e51fb37cb115ff478,32,36),(0xc0b4e12ba933622684c,33,33),(0xb0b4559764ec02e15f64,33,36),(0x461a01e03a6d4776e5cc,33,56),(0x1fd56a15a4f3a35ea50,34,39),(0x1ea6992b73c532d6182ce,34,52),(0x3718a80ad9844c833ea,35,52),(0xe0e2428ff410129dd6c,36,39),(0x8035ca0522d7496f586,36,48),(0x122c5ea4e6ad68514a8,39,44),(0x540a48f4547cb83f3e3,39,50),(0x17be56b1e3e9b97922e,39,54),(0xd80c7d8abf89794416,40,44),(0x1432052e76d823a69af,40,53),(0x2293e6fd91e4b23e7e7,41,53),(0xf5f0e4b2ed0ae660d8,42,44),(0x6975596b7dae90daefd4,43,54),(0x5c3a6ac6e2fb127af1ee,44,45),(0x69289f5ce55e8571997,44,55),(0x56120bf8b96150bf909b,48,52),(0x4b4c6b008e30e777e6f7,49,53),(0x18beaa9a3dc93bee8df7,50,50),(0x106d1b6556ecaf456f96,50,52),(0xb857413a7899fb9dde62,51,53),(0x4a4cd0239ce4bc429e38,51,54),(0x55c398253d4596e399b0,52,52),(0x2760d9245e775d8b241,53,56),(0x74e9adb9b179031cbcf6,54,54)]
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
theorem conclusion : AffineWireTree.Solves t9078 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9078

namespace W113Vega13.C00.N9079
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9079
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9079.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2807c,0x1001010121000,[.raw 2 0x1f7777f 25 0x1330205370a350a3423310a2f012a0a240c21121d02132d15]⟩,⟨2,0x21ff5,0x1001020111000,[.raw 2 0x1f7f57f 21 0x133023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x31119,0x120010001111,[.raw 2 0x37f7f55 35 0x13402039037323601af3501fa334b3001962f012704264b250a2001be1d6e1903c219]⟩,⟨2,73269,0x110021000111,[.raw 2 0x35fdfd5 32 0x12e024b360390334b2c0228032702de24141f3c1d0a1b6e1832130a12048d19]⟩,⟨2,0x20102,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2e012a012946240a210a1f0e1b0a187811013302]⟩,⟨2,23827,0x1000010121100,[.raw 2 0x1ff775f 22 0x13102012a01290128012701261421461d141a01af11]⟩,⟨2,0x3bb4f,0x1020010101100,[.raw 2 0x1ff775f 26 0x1370133012e06012a01290128012701261421461d141a01af11]⟩,⟨2,22814,0x120100111100,[.raw 2 0x37df55f 21 0x537053405310a220420041d02180a0b0f11012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9079.length) := [(19601,0,0),(38959,0,1),(38890,0,2),(39915,0,3),(39665,0,4),(39067,0,5),(39755,0,6),(39136,0,7),(38800,0,8),(38886,0,9),(39802,0,10),(39037,0,11),(39098,0,12),(19704,1,1),(39481,1,2),(39430,1,3),(39645,1,4),(39191,1,5),(39449,1,6),(38933,1,7),(39009,1,8),(39335,1,9),(39615,1,10),(0x2e8682,1,11),(39187,1,12),(0x1c453,1,32),(0x14fcce,1,46),(0xd6768,1,49),(19795,2,2),(39386,2,3),(39727,2,4),(39175,2,5),(39409,2,6),(38921,2,7),(38913,2,8),(39408,2,9),(39626,2,10),(39294,2,11),(39190,2,12),(19361,3,3),(38784,3,4),(39646,3,5),(38662,3,6),(40042,3,7),(40214,3,8),(39600,3,9),(38532,3,10),(0x270700,3,11),(39515,3,12),(0x8227c,3,29),(0x24f642,3,35),(0x65e57,3,36),(0x1264d4,3,46),(0x34c3cd,3,47),(0x298955,3,48),(0x406a6,3,51),(19572,4,4),(39495,4,5),(38336,4,6),(39781,4,7),(40130,4,8),(39773,4,9),(38487,4,10),(39356,4,11),(39511,4,12),(19599,5,5),(39827,5,6),(39011,5,7),(38850,5,8),(39093,5,9),(39824,5,10),(39349,5,11),(39183,5,12),(19446,6,6),(40047,6,7),(40564,6,8),(39633,6,9),(38509,6,10),(39618,6,11),(39563,6,12),(19415,7,7),(38249,7,8),(38838,7,9),(40077,7,10),(39134,7,11),(39264,7,12),(18964,8,8),(38616,8,9),(40552,8,10),(39424,8,11),(38894,8,12),(19627,9,9),(39858,9,10),(39253,9,11),(39264,9,12),(0x1090b8,9,29),(0x2160ac,9,47),(19113,10,10),(39540,10,11),(39750,10,12),(19727,11,11),(38995,11,12),(0x18b37c,11,53),(19611,12,12),(77475,14,53),(87011,14,55),(0x3949a,15,55),(48392,17,29),(0x4150d,17,35),(23264,17,47),(0x20e0d,17,49),(0x2736d,17,55),(0x1a357,18,25),(0x3568e,18,35),(0x1cc99,18,55),(23529,19,35),(0x195f0,19,49),(81789,19,52),(0x535b8,19,53),(0x19818,21,55),(0x247a1,23,55),(25406,24,47),(0x2f030,24,51),(0x27a99,25,25),(97451,25,44),(0x20769,25,46),(0x1934c,25,52),(0x3eef8,25,54),(0x1d72d,25,55),(17876,26,46),(0x2a993,26,47),(0xd57a1,26,51),(0x7e304,26,55),(6232,29,39),(82215,29,54),(34308,30,55),(0x382e6,31,55),(0x2c42a,32,55),(0x3cc09,33,35),(0xa4279,34,53),(20409,34,54),(63505,35,35),(0xa90fd,35,49),(0x1849a9,35,52),(0x8167a,35,53),(57890,36,39),(94531,36,44),(0x4a97f,36,51),(0xe2f0c,36,52),(3986,39,42),(8720,39,46),(8020,39,47),(75346,39,49),(6878,39,54),(15777,42,44),(34246,42,52),(11153,42,54),(10063,42,55),(0x5484b,44,46),(0x13c3af,44,51),(0x47ba0,44,53),(0x1114a3,47,53),(7307,48,52),(0x9632b,49,51),(0xa2e37,49,55),(0xa6f9f,51,52),(0x16e001,51,53),(0x154967,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1034,![30,-28,-40,13,-28,7,25,22,7,-25,1,-4,3]),(468,![16,7,9,15,-8,1,2,-18,-19,-4,-16,35,40]),(108,![14,9,10,-25,-26,15,-27,26,40,17,-33,5,11]),(250,![18,-7,-3,0,12,-8,-24,16,-29,11,-3,-40,27])]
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
theorem conclusion : AffineWireTree.Solves t9079 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9079

namespace W113Vega13.C00.N9082
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9082
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9082.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x81526a6a5fd2d08bb3a600,0x1001020111000,[.raw 2 0x1f7f57f 21 0x133021931232e012a012946240a210a1f181b7811]⟩,⟨2,0x828899b8f981a52c9c89d4,0x1001010121000,[.raw 2 0x1f7777f 29 0x1330205360a35053405321e310a2f012a14240a220e210220101d3219]⟩,⟨2,0x2757f8c7760fce254d093c,0x1001010121100,[.raw 2 0x1f7775f 42 0x5370a330f310a23021d041b02180211141105380536053405310530052e322414230221101d02192817]⟩,⟨2,0x15bf8dc7b29b88e630e9bc,0x110101020111,[.raw 2 0x35ddfd5 29 0x5360a35053405321e310a2f012a14240a220e210220101d3219013302]⟩,⟨2,0x2739effc2617333505c394,0x110121000111,[.raw 2 0x35ddfd5 21 0x1931232e012a012946240a210a1f181b7811013302]⟩,⟨2,0x874aeb770aa40bad3d93d8,0x110021000111,[.raw 2 0x35fdfd5 35 0x12e020784337d2c032a02290a2707842401fa22321f01b41d01fa183217321209b019]⟩,⟨2,0x6e3189bcc9e37b71143f04,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x980059405f6ae69662b7bc,0x1020010101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0xd86fe0bb4a3ce239a166c,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x4a87807d305091b1063b80,0x2101001010011,[.raw 2 0x377ddf5 33 0x136020687387d37052a0728032708fe2414201e1d1e1c321b018218461408b319]⟩,⟨2,0x1c620a5ae6c0e5cbdfd180,0x2010010101100,[.raw 2 0x3df775f 39 0x1380201e13718b5367d3001e12c1b2a0d2714da2402c01f04c41d05d0180298130182121cf419]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9082.length) := [(0x1ef1d464a6938e7d7a39f58,13,35),(0x913e73fe202f6f7891a338,14,34),(0x273d3a3bd29228c01bd474,15,55),(0x19e88662458e39c815841e0,16,35),(0x1370aec1fc0ded67ed23500,16,49),(0x1c82ab1198b87f0678eed4,16,52),(0x9cef7976dbace6cf1ac4b0,16,55),(0x2048f70eab1572dda8bb030,17,34),(0x3e0aeb6016439482b3268,17,39),(0xfe167af6c7c8e7f9bc2e8,17,49),(0x20d81eafd3d4a9b80aa7838,17,54),(0x316c4692c8491115d224f0,18,25),(0xccda0df908cea344053440,18,29),(0x9d9111f11858f3b59788c,18,32),(0x11158471bb7cf981cfe9d8c,18,35),(0x669836f19fecce8c6e1a900,18,36),(0x2433ca248612803e2d283b4,18,46),(0x18eb1875a10085d221f79c,18,47),(0x1b9a177e70d888e5c175214,18,49),(0x460f973603eb08adb643a2,18,54),(0x8baf52a8ef929347f0e810,18,56),(0x1bed5031de6880d3a2ade8,19,55),(0x188a83a43022061f87217e,20,55),(0x3e10533bcffabf3e29f9a0,22,56),(0x125795409b813022f95d0f4,23,51),(0x2e05a5f793fe2b2f435310,23,56),(0xbc33b0b8ad20cd7721ae28,24,24),(0xbd556d79046a18f59daf78,24,29),(0x3672f95aa02a524c0e6ff30,24,34),(0x23ce80155a6317ab5117eb8,24,56),(0x64c6e391eb82dd60bb44d0,25,35),(0x165deb4b957eed516cb2614,25,51),(0x1c82ab1198b87f0678eed4,25,52),(0x3c803e9c99c494f54e5c5c,26,54),(0xc9dad7b49a8f5552e1bf74,26,56),(0x7a6940ace4450168a28c58,27,29),(0x110360f756007fd2e1f7ac,27,42),(0x4eb3b161103283ed7a56c0,28,29),(0x7426de3e07f19723c87650,28,36),(0xa5c9b5c4c17591826c4794,28,54),(0x1b3f4d8e53576ab162870,29,29),(0x1158537a297a3d864dcf6c,29,53),(0x3194744b233dbda01a72e58,30,35),(0x31eb5c3793a41935015a2c0,30,36),(0x583f254cd8cd1dcbdfc738,30,52),(0x6349dafd93e78078a9c3ac,30,54),(0x2e7a76bb9370c6a033b940,31,35),(0x1ed5d45d9b5a349a54ed550,31,36),(0x1616a824af113a3b351090,31,39),(0x22b628bedf40aec72a4fbc,31,44),(0x7d188015bcb5a18fb35604,31,48),(0xa357fff72971a9ba6e435c,31,54),(0x6db96e8cb5c238513e4508,32,32),(0x7b2f507c90a770d88bf0ee,32,55),(0x169457d0b38933e3bc838cc,33,51),(0x12fb230b2f73a2d014b7294,33,55),(0x8d2d0a0f10bbd04a289c8,34,38),(0xdd34be12c720d2358bb7bc,34,49),(0x272b8940198d497feba7f4,36,39),(0x2878d74dd5b8dbd854bc9f0,36,44),(0xe5ee8b87fe495225b07eba,36,55),(0x77ce51d576fc27844ec4,39,39),(0xf3db13d11a5497f367c6,39,42),(0x413bce2afd0dec3e88cc4,39,46),(0xed2cfbc0e810e46c84fdc,39,47),(0x4d808bfe13c0ff809928a,39,49),(0x18080ce1570607274a350a,39,53),(0x14b991b7963901b861ebbc,40,51),(0x11797e39f2f6536806b55c,40,56),(0x48f128a905356b1e442f8,41,51),(0x3319cdfb61b1704270504f,41,55),(0x53716adbcf2c823b84ee,42,42),(0x1d76e001ea25ae655e7f74,42,51),(0x323cdf4411aa9b78acfaa,42,55),(0x2237266495a61f21adb65ae,46,52),(0x2bd2bb51a2ae306331fb6a,48,52),(0x5db9d329b9fd03b7816047,48,55),(0x2a006460e0950e29413ded6,49,55),(0x1182c36c448fb9709553276,52,54),(0x13863162dd10355728a2182,53,54),(0x46c9edad4fc5aad047e8de,53,55)]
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
theorem conclusion : AffineWireTree.Solves t9082 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9082

namespace W113Vega13.C00.N9083
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9083
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9083.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x1be0ce41,0x1001020111000,[.raw 2 0x1f7f57f 21 0x133021931232e012a012946240a210a1f181b7811]⟩,⟨2,0x1a0b69c,0x1001120111000,[.raw 2 0x1f5f57f 30 0x4b3801e133192c0328022701fa243222141d3c180a17141402de17012e02]⟩,⟨2,0xc879bc5,0x110021000111,[.raw 2 0x35fdfd5 30 0x12e024b3801e133192c0328022701fa243222141d3c180a17141402de17]⟩,⟨2,0xcf0608a,0x1010010101120,[.raw 2 0x1df775f 14 0x1370133012f022402230a013802]⟩,⟨2,0x292859f,0x111001020011,[.raw 2 0x357dff5 39 0x53705360a330a2e0a230220081d140f018231012a01d22414210a193e180a170a100a0f029d13]⟩,⟨2,0x20ec335,0x101101010021,[.raw 2 0x375ddfd 14 0x1380201370133012f022402230a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9083.length) := [(0x636f0,0,0),(0xc6fc8,0,1),(0xc6dbb,0,2),(0xc651b,0,3),(0xc682c,0,4),(0xc6b96,0,5),(0xc6c31,0,6),(0xc6ae9,0,7),(0xc6ba5,0,8),(0xc69f9,0,9),(0xc6909,0,10),(0xc69c7,0,11),(0xc6c71,0,12),(0x6353a,1,1),(0xc6957,1,2),(0xc69d7,1,3),(0xc6b88,1,4),(0xc6aa2,1,5),(0xc6b2d,1,6),(0xc6cc1,1,7),(0xc6aa9,1,8),(0xc68ff,1,9),(0xc6a11,1,10),(0xc69e1,1,11),(0xc6b39,1,12),(0x6354e,2,2),(0xc68ca,2,3),(0xc6ea5,2,4),(0xc6868,2,5),(0xc6acf,2,6),(0xc69b8,2,7),(0xc687b,2,8),(0xc6e1b,2,9),(0xc6aa6,2,10),(0xc6e4e,2,11),(0xc6818,2,12),(0x63907,3,3),(0xc6df7,3,4),(0xc6d49,3,5),(0xc68f5,3,6),(0xc68b8,3,7),(0xc6d53,3,8),(0xc69ce,3,9),(0xc6b5c,3,10),(0xc676a,3,11),(0xc6d06,3,12),(0x6af2f5e,3,34),(0x14736921f,3,36),(0x3a26411,3,42),(0x6fdd00f6,3,48),(0x276095f6,3,55),(0x6342d,4,4),(0xc6973,4,5),(0xc6b01,4,6),(0xc6bcb,4,7),(0xc697d,4,8),(0xc68ce,4,9),(0xc6c49,4,10),(0xc6eab,4,11),(0xc6b89,4,12),(0x2c38992c,4,55),(0x63651,5,5),(0xc6a46,5,6),(0xc6dc0,5,7),(0xc6c8a,5,8),(0xc68b6,5,9),(0xc6b27,5,10),(0xc67f5,5,11),(0xc6cbc,5,12),(0x635f3,6,6),(0xc6b05,6,7),(0xc6a54,6,8),(0xc6d4a,6,9),(0xc6b0c,6,10),(0xc6d02,6,11),(0xc69c2,6,12),(0x4ba4ee8c,6,35),(0x6350c,7,7),(0xc6db9,7,8),(0xc6c0b,7,9),(0xc68c2,7,10),(0xc6610,7,11),(0xc6d30,7,12),(0x6364a,8,8),(0xc68aa,8,9),(0xc6b38,8,10),(0xc680e,8,11),(0xc6cb4,8,12),(0x63738,9,9),(0xc6d94,9,10),(0xc7112,9,11),(0xc67d7,9,12),(0x1b05a0a5,9,55),(0x63699,10,10),(0xc6c66,10,11),(0xc68ba,10,12),(0x638b7,11,11),(0xc65f8,11,12),(0x3131cb02,11,55),(0x63726,12,12),(0x183770d7,13,55),(0x119fdfc5,16,35),(0x38dff6e0,17,36),(0x2662ad7,17,48),(0x2484780,17,54),(0x59638079,18,35),(0x310b6880,18,36),(0x1bac15,18,42),(0x15d11ea7,18,43),(0x90ef310,18,47),(0x6c60297,18,48),(0x2b931c86,18,49),(0xc68ab09,18,50),(0x46ef8bb,18,54),(0x126708bd,22,35),(0x5ae55b6d,24,34),(0xbbcd713,24,36),(0xa351bcd,24,48),(0x2aa5dd6b,24,51),(0xb29717d,24,54),(0xb3751d4,24,55),(0x2e7eb19a,25,35),(0x2537e200,25,51),(0x1223502,26,35),(0x1a10295,26,55),(0x2f12272,27,51),(0x3498059b,29,51),(0x15f4074c,30,35),(0x102c7c1e,30,55),(0x87a8ea9,31,34),(0xb6578a,32,34),(0x1a12707e,32,35),(0xd89cf4,32,39),(0x25e1e44,32,48),(0x2281260c,32,51),(0xb21bd4,32,54),(0x1a77b50,34,39),(0x6c27e743,34,51),(0x5af1d920,34,53),(0x31432fa2,34,56),(0x8958da5c,35,48),(0x2c785e11,35,49),(0x13bc0f95d,35,52),(0x2fba7795,35,54),(0x54dc973,36,39),(0x118da2f0e,36,52),(96378,39,40),(0x2a1e8b,39,42),(0x68cd2cf,39,46),(0x92c6d,39,48),(0x4a98a51,39,49),(0x314587,39,53),(0x20ca155,39,55),(0xdaee58,42,52),(0x5ad7925,42,56),(0x6732e5e2,47,51),(0x5e50b403,48,56),(0x92cdd702,49,51),(0x2bc42268,49,55),(0x648e4d8,49,56),(0x8de2d8a,51,52),(0x4b221f4f,51,55),(0x22e7c27c,51,56),(0x259c462,52,54),(0x1cd93133,52,55),(0x29e837cb,54,56),(0xb7f8af9,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3b618,![38,-31,-34,24,-40,7,10,35,7,-31,29,-18,6]),(0x25f7f,![15,13,-24,-35,-18,9,-8,12,9,40,-1,0,-4]),(0x5c9aa,![22,-5,-35,39,-30,-12,-10,40,-12,-18,16,37,-7]),(33606,![40,24,-18,-15,-4,8,2,13,8,-30,-29,-30,25]),(0x100eff,![19,7,-1,4,-17,-18,6,40,-18,-22,-9,10,6]),(0x4ff21,![3,1,39,-36,33,-29,12,-11,-29,28,-40,23,4]),(0x4c029,![3,-25,9,27,-35,-10,2,40,-10,-26,26,23,-3]),(0x107970,![2,-13,11,16,40,-27,1,-33,-27,-6,7,38,-26]),(0x1bb434,![10,10,11,-40,-24,-5,16,2,-5,32,8,29,-17])]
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
theorem conclusion : AffineWireTree.Solves t9083 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9083

namespace W113Vega13.C00.N9085
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9085
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9085.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2224a3ff3e76fa5af2,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x3b5671ef2cd9eeff68,0x2010010000111,[.raw 2 0x3df7fd5 30 0x138020f37053664331e3004270a240c2108200e1d121328121a1101e619]⟩,⟨2,0x132ded398eee17190e,0x1001010121100,[.raw 2 0x1f7775f 27 0x1310209040f380a3705360a340f305024322308211c1d04195515]⟩,⟨2,0x64b7dd7c3fd379714,0x1020010000111,[.raw 2 0x1ff7fd5 25 0x1380201e13302290b27022614215a205a1d6e1c141a03f413]⟩,⟨2,0x137154fa369f501546,0x110121000111,[.raw 2 0x35ddfd5 22 0x37383737032a1e211e1f1e1b0819080f01cd11013302]⟩,⟨2,0x1cfacbdc18bd15488a,0x1001020111000,[.raw 2 0x1f7f57f 22 0x1330237383737032a1e211e1f1e1b0819080f01cd11]⟩,⟨2,0xb74997acb2c8956b2,0x2101101111000,[.raw 2 0x375d57f 30 0xf37053664331e3004270a240c2108200e1d121328121a1101e619013802]⟩,⟨2,0x72698902e9f5de98,0x121101111000,[.raw 2 0x375d57f 25 0x1e13302290b27022614215a205a1d6e1c141a03f413013802]⟩,⟨2,0xffa33d7a7e3581268,0x110101020011,[.raw 2 0x35ddff5 27 0xf380a3705360a340f305024322308211c1d041955150131020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9085.length) := [(0x42a6960bb0728317d0,0,29),(0x18b4f479f55c15af6d4,0,51),(0x4c2fa457a815beee4,1,18),(0x43ed615ff130bb7984,1,32),(0x81a7c25fe259bda164,1,35),(0x105abeb462033dc050,1,39),(0x1c56cade0baabc5350,3,16),(0x5ba1686dca014930d8,3,33),(0x80dee5e979524a3b2,3,49),(0x637c86071e707573c,17,17),(0x2880c480d730cc330,17,24),(0x7b0d383d32f6de838,17,36),(0x16e1ce831354f47b6,17,39),(0x4048a2b46646659334,17,54),(0x4020f887d562b8dbac,17,56),(0x13dab4675a3ec94350,18,25),(0xa6878a89888b1a6bec,18,36),(0xeb8a7071183c01fc,18,51),(0x19d0da45dd14fd7be4,18,52),(0x3a2ce4d975438b9af6,18,54),(0x3268232ca5ad7566aa,18,55),(0x32b3099f6517766d98,19,35),(0x23d628a035bdc64c0,19,39),(0x68c349c288d028dbc4,20,35),(0xdacf020068fa26cb8,22,29),(0x1c80e609765b647040,22,32),(0x14676a07f5ebc5799c,22,35),(0x30bf2ea66adfbe118,22,36),(0x478b3695bb666005f2,22,51),(0x4e3f105c507351d8a4,22,55),(0x112389d667d7988278c,22,56),(0x1e85b650712f1d1f00,24,24),(0x2d0c69a6e66e111b8,24,39),(0x4bf04886946a7f669c,25,44),(0x1ecdb1d0259b5148dc,26,32),(0x396b82ad29dd185bb0,26,34),(0x47d3206352af56be90,26,35),(0x1627978a4758dcee8,26,36),(0xb3d84c08f3d6bbc3c,26,48),(0x5cedcab7d9c7bb405e,26,51),(0x75886889f954106128,26,54),(0x1d242f9171d401a30,27,39),(0x3f788b75af02a06c0,27,42),(0xa83181bb76a6e21ce,27,55),(0x121ff139a133aabbcc,28,36),(0x25eb54d8d10af2b254,29,29),(0x71a69e443b8170f834,29,34),(0x6986e3241dc5ca43bc,29,35),(0xaecb14b6a7f1968,29,42),(0x78ad8fef1ff855b528,29,44),(0x7ea19564e29617ecfe,29,53),(0x3406d69d577da61390,29,56),(0x62e04eaf636eca00a4,31,35),(0x64762c2c0e0f8aa16,31,39),(0xed0a603d361ba7da0,31,44),(0x2a8b1895059ad95b36,31,48),(0x1862d5c2865f7f1f18,31,54),(0xdc6b67cf708cf1136,31,55),(0x6637cae4eb0d3df22,32,53),(0x4234bfb773b92ec488,33,34),(0x4f5ee9d114f2659210,33,35),(0xb728a16f0a8eac8c74,33,36),(0x6dfbc74bdf39a5272,33,56),(0x6433906bf324019c2,34,38),(0xb1d43ee21a7e905f2,34,39),(0xc3d3030e7c8371f9f0,34,51),(0xa8af1e77811ad47e,36,39),(0x14d743fa13ce05a112e,36,44),(0x16be27f26cffb5171e,36,52),(0x8f055db1cf629b6402,36,54),(0x7f06c705147f3e103,39,53),(0xac443be70f1279196a,44,52),(0xbe66504f97bb5c860,44,55),(0x547919a96076634450,44,56),(0x14d5e631199a296a07,48,52),(0xe53caab6fdea079e8e,51,53),(0xb5f13f9367fda8b8f,52,54),(0x5890561e3eb55c255,52,56),(0x1b57cbacfb39ec3964,53,55),(0x3f7a09839001923808,53,56),(0xbb317954f4f0ac2f6,54,54)]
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
theorem conclusion : AffineWireTree.Solves t9085 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9085

namespace W113Vega13.C00.N9087
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9087
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9087.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x45e77,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013802]⟩,⟨2,11345,0x1001010121000,[.raw 2 0x1f7777f 29 0x1330205360a35053405321e310a2f012a14240a220e210220101d3219]⟩,⟨2,0x488c7,0x1001020111000,[.raw 2 0x1f7f57f 21 0x133021931232e012a012946240a210a1f181b7811]⟩,⟨2,82890,0x1101001020011,[.raw 2 0x177dff5 27 0x136020a390537053305320531052b14240a220620021d02180f17]⟩,⟨2,28876,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,11484,0x110121000111,[.raw 2 0x35ddfd5 21 0x1931232e012a012946240a210a1f181b7811013302]⟩,⟨2,0x2348a,0x102101111000,[.raw 2 0x37dd57f 6 0x13802013202]⟩,⟨2,30814,0x10110121100,[.raw 2 0x3dd775f 27 0xa390537053305320531052b14240a220620021d02180f17013602]⟩,⟨2,0x1a056,0x110101020011,[.raw 2 0x35ddff5 40 0x53605340a310530052e052b3c241e230221121d2d15053905330a310a23021d04180211020e1411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9087.length) := [(8802,0,0),(18385,0,1),(18398,0,2),(18094,0,3),(18145,0,4),(18133,0,5),(17995,0,6),(17773,0,7),(18221,0,8),(18183,0,9),(18609,0,10),(17927,0,11),(18419,0,12),(8860,1,1),(17516,1,2),(18716,1,3),(17472,1,4),(18217,1,5),(18549,1,6),(18948,1,7),(18218,1,8),(18199,1,9),(17619,1,10),(18951,1,11),(17340,1,12),(36860,1,42),(0x82c34,1,43),(8470,2,2),(19077,2,3),(17353,2,4),(18260,2,5),(18782,2,6),(19182,2,7),(18239,2,8),(18264,2,9),(17579,2,10),(19396,2,11),(16709,2,12),(8501,3,3),(19455,3,4),(17893,3,5),(17377,3,6),(16788,3,7),(17850,3,8),(17928,3,9),(18754,3,10),(16655,3,11),(19377,3,12),(0x2e6066,3,36),(54444,3,54),(8059,4,4),(18379,4,5),(19020,4,6),(19852,4,7),(18451,4,8),(18438,4,9),(17178,4,10),(19854,4,11),(16976,4,12),(9047,5,5),(18021,5,6),(17882,5,7),(18076,5,8),(18072,5,9),(18197,5,10),(17868,5,11),(18349,5,12),(8795,6,6),(17252,6,7),(17952,6,8),(17987,6,9),(18631,6,10),(17107,6,11),(18984,6,12),(8162,7,7),(17918,7,8),(17891,7,9),(19229,7,10),(16389,7,11),(19542,7,12),(9013,8,8),(18070,8,9),(18179,8,10),(17804,8,11),(18350,8,12),(9028,9,9),(18188,9,10),(17847,9,11),(18339,9,12),(8635,10,10),(19077,10,11),(17374,10,12),(8095,11,11),(19808,11,12),(8189,12,12),(0x44723,17,35),(3399,18,25),(0x11307f,18,36),(0x503b4,18,51),(0x1aa2c,18,54),(0x29a05,18,55),(61057,23,34),(2597,25,39),(0x60723,25,44),(62565,25,48),(58574,25,53),(0x1243d1,28,36),(0xe2749,29,35),(0x5ef1f,29,44),(62814,29,48),(0x6aa81,30,36),(0x98cda,32,34),(0x27ea0,32,50),(0x5b2f7,33,35),(0x2dc36c,34,35),(0x3974b0,34,36),(0x1e130d,34,43),(43234,34,49),(0x2cfac4,34,51),(0xeaff6,34,53),(42114,34,55),(0x22a5c,34,56),(0x1cd29c,34,57),(0x2e592d,35,36),(14989,35,42),(91875,35,50),(0x1bef97,35,52),(0xdc757,35,53),(0x16f0b2,35,54),(0x22932a,35,57),(0x2153a,36,39),(0x127ef9,36,48),(0x63299,36,49),(0x81818,36,51),(0x1d6ac3,36,52),(0x208a21,36,54),(0x83bb6,36,56),(104,39,39),(35853,39,46),(25452,39,52),(541,39,54),(19317,39,55),(18602,42,57),(0x2f600,43,50),(0xb2ab1,43,53),(0x1ada1,43,57),(0x100a37,44,46),(0x22b73,44,47),(0xdec7d,44,49),(0x25112,44,50),(20425,44,53),(0x43284,44,57),(23495,46,48),(0xc302b,47,53),(0x51f57,48,49),(0x15d850,48,57),(0x15424b,49,49),(0x792bc,49,50),(0x2e217,49,54),(0xa84a5,50,50),(67794,50,53),(47080,51,52),(0xe3deb,51,53),(0x1fa9ec,51,56),(0x3f785,53,54),(0x44ec8,54,54),(0x17e6eb,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(81,![12,-17,-15,24,-39,4,18,40,4,4,-30,34,-22]),(0x1b251,![2,0,-3,4,3,-2,0,-2,-2,-2,0,2,0]),(83215,![0,1,3,-3,2,0,-2,-2,0,0,0,-3,4]),(427,![2,13,34,-26,15,-5,-16,-20,-5,-5,3,-32,40]),(0x18eb1,![1,-3,2,-3,-1,-1,1,3,-1,-1,4,-3,-3]),(40937,![4,0,-3,0,3,0,-4,-1,0,0,1,-1,-2])]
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
theorem conclusion : AffineWireTree.Solves t9087 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9087

namespace W113Vega13.C00.N9088
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9088.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x98aafde6b3a74,0x1001020111000,[.raw 2 0x1f7f57f 21 0x133021931232e012a012946240a210a1f181b7811]⟩,⟨2,0x1d8a86866f270,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1390134013206013802]⟩,⟨2,0x3f7ac39a3a76a,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x2c72e758afa1c,0x1001010121100,[.raw 2 0x1f7775f 25 0x138013201310605390531052e052c14240a230221081d1411]⟩,⟨2,0x6213020b0235a,0x210010001111,[.raw 2 0x3df7f55 10 0x1340201390138013206]⟩,⟨2,0x76c0c69c50042,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013802]⟩,⟨2,0x858609df8797a,0x110101020011,[.raw 2 0x35ddff5 25 0x5390531052e052c14240a230221081d141101380132013106]⟩,⟨2,0x40cb75d5d22a6,0x102101111000,[.raw 2 0x37dd57f 6 0x13802013202]⟩,⟨2,0x1c52fce302bd0,0x1201101110000,[.raw 2 0x1f5d5ff 10 0x1390138013206013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9088.length) := [(0x19ad3d7dcdf308,1,32),(0x1d8a86866f270,1,39),(0x1208a7887532a4,1,54),(0x298383f0b7752a,1,57),(0x10ef9c6ce422e,2,39),(0x251de5a1775e42,3,49),(0x6e27cef588338,16,36),(0x597fe75d2f3dc,16,52),(0xabc8536a6a568,17,57),(0x159652b835e132,18,51),(0x8a56e9200df8,18,52),(0xa6b207125510a,18,57),(0x552f783666b10,19,35),(0x4153baacedec6,19,57),(0x1884423abafe,20,39),(0x64ed49790e514,22,29),(0x2d0fa8b98b894c,22,35),(0x817ce77d2aac2,22,43),(0x199b3a9ba14a2,22,44),(0x5fad5e0fcd13e,22,47),(0xf83525cc8bc84,22,49),(0x19008e54d1222e,22,50),(0x178e9a33d9966c,22,57),(0x7e48ec3b9d3ca,24,49),(0xc87220eb14ef0,24,51),(0x15c4a350d22f6c,25,34),(0x13ce3d65187110,25,44),(0x20faa1e355eb0,26,35),(0x6764d6d685088,26,49),(0x91de640ca72b6,26,57),(0x7136720da9da,27,39),(0x587388cc322e,27,42),(0x10196dc6ddef2,27,43),(0x2b73971caafe4,28,34),(0x1193cd82d10da4,28,36),(0x236f74602e538,28,44),(0x8073ccecac4ec,29,29),(0x1b7bfab42cfbdc,29,34),(0x338ac5f458f4d0,29,35),(0x1313d3358054b0,29,36),(0x1fc98b5dea1312,29,44),(0x18a3b6d3b60c60,29,53),(0x38d80dd19b506,30,52),(0x80a6368643d08,31,35),(0x741ff23cd4c5c,31,43),(0xcb49eb8f54dfe,31,46),(0x50e2ec303672c,31,57),(0x377153eb45a8c,32,33),(0xd8370a5d2a838,32,34),(0xccfd3c92cba18,32,36),(0xb20f8b1ad3b50,32,44),(0x2c4fc9c9a6ba8,32,52),(0x2223158a0e9b8,33,34),(0x53f0668c7ee0,33,35),(0xb196e134198da,33,44),(0x24963cb443962,33,54),(0xe930c983b6938,33,57),(0x3dacbca5285518,35,36),(0x3087230235eee,36,39),(0xaa27c4ad80fe,36,41),(0x66eaae0b39cb68,36,44),(0x11b12b3db77ef8,36,48),(0x13e267c8318988,36,52),(0x10496cb67efc8,39,50),(0xaf1a60a1b560f,43,53),(0x84ca9cf783de5,44,45),(0x496b3c53801e68,44,52),(0x1a610192404115,44,55),(0x1d1083445d7d7b,47,53),(0x28921d6325ff09,49,52),(0x2883c26e348389,49,53),(0x101e5393081b4f,50,50),(0x1e93b75a3fcb9a,50,53),(0xeb3f5b9b52b9e,51,52),(0x2755e2afec6715,51,53),(0x24829f45c0392,52,52),(0x181f7758b3cea3,52,56),(0xcb39b499e8942,53,57),(0x1714391906d678,54,54),(0x5c265465a801b,55,56),(0x1192cc069148dc,56,56),(0x104df7dda269c0,56,57)]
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
theorem conclusion : AffineWireTree.Solves t9088 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9088

namespace W113Vega13.C00.N9092
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9092
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9092.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xf46dda4fab627ad87efd0,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x11045fe1450b53742722ba,0x1001020111000,[.raw 2 0x1f7f57f 29 0x133021935192f5f2e032a0129018c241421141f1c1b0a1a0a0f028917]⟩,⟨2,0x176dd9178ade811e4fc4b8,0x1001010121000,[.raw 2 0x1f7777f 19 0x133020537052e02210220021d021802130a0f]⟩,⟨2,0x10efba3db70d52f7bded30,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x1ac5f83885448985363446,0x2010010000111,[.raw 2 0x3df7fd5 10 0x137020134020b020306]⟩,⟨2,0xb567d1cfeebdeea78380,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020304012e02]⟩,⟨2,0x1040f214d8176664022cc8,0x2101101110000,[.raw 2 0x375d5ff 10 0x134020b040137020304]⟩,⟨2,0x582020500e1ed0ea894fe,0x2110010001111,[.raw 2 0x35f7f55 8 0x136020304013402]⟩,⟨2,0x7616a38511b338b295024,0x110101020111,[.raw 2 0x35ddfd5 19 0x537052e02210220021d021802130a0f013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9092.length) := [(0x6ad51c6b4508dec43577e0,0,29),(0x13e6da65459059a376af6a8,0,51),(0x9c216813e420017ea65ec4,1,17),(0x192b1527949c92046b34e,1,39),(0x99874f0140823e461f6e,1,42),(0xb87b9aebc5e52fa639ab2,2,39),(0x3e4cea7afd89ae1bd50174,3,31),(0x17939064fbc5741e93aff0,3,32),(0x7064db8803b115b5414534,3,46),(0x10b57c491172c3730f2fa6c,3,48),(0x1a591f9134540badc60cd7e,3,49),(0x3761ca3b5eb89f658a0a6,9,53),(0x1b358e38c4480f6fd1b30,16,34),(0xc4cf79eb5714ce344b8fc,17,19),(0x7125573649dfcb594d75c,17,47),(0x231157b90c025457d4dd8,17,49),(0x15082daa76d6e9b4f6a30c,17,54),(0x56b584feac3a91ad9e1dc,18,19),(0x101af68a2905424241e282,18,35),(0x614f8c2dd630dd557c476,18,49),(0x1653e6d6790e9e9a34b43e,18,51),(0xa8d42783d9540aa9d1cf4,18,54),(0xed0cca45550c83196c39c,18,55),(0x43f345e23fdfd92798d98,19,19),(0x18d6a691f42b3dbf11cc24,19,29),(0x17c856ddc5042b029dd18,19,34),(0x1b6efd9086bd134d0624a,19,52),(0x42959d4a48a4d42814b988,20,34),(0x19d0c7afff54c7c6c05956,20,35),(0x5fd4a87373f5db9e11a6a,20,55),(0x21600577b8f45a521e9620,21,34),(0x2bbeadca6bbfa2c4ccd3ec,22,29),(0x3c6778909c02524597f08,22,34),(0x76d7351286986d7d9247f4,22,35),(0x344126ffd685976e14483c,22,36),(0x7061b9ac11e3f83982ec54,22,47),(0xb54f0289228d34f09aba4,22,49),(0x4820f7e221187bf885f2c8,22,51),(0x757c697c03751a7f8cbed4,22,55),(0x2989b45795351d78f32158,23,34),(0x2d40c33a803ed787444cd6,24,35),(0x7cb346e57d6eb35704b84,24,55),(0x41213282f5dad95ffe1a2,25,52),(0x4d175749eb86b93ea1660,26,29),(0x4e24646c0cfa052818764,26,32),(0x68abf561b6d6cf0d32d4,26,34),(0x34bf835f64e437b089aab4,26,35),(0xab5a070a750a6f04d3392,26,48),(0x47b0ee373cb1e9b45f23aa,26,51),(0x694ced916615346040c78,26,52),(0x20c6511fede0636c7273b0,26,55),(0x136d5be5cd30a2dc3f8902,27,35),(0x18153b069ec3d416f09a2,27,39),(0x125d9e6f74a98bde29374,29,29),(0x144dd24a39391017eb87ac,29,33),(0x63cf24a2f6b735a2045206,29,35),(0xbc31dc4bcb57dee543afa,29,52),(0x1882c2023494c65298eb1c,29,53),(0x3c2725f40c582a9b2b742c,29,55),(0x26594df8487e34b49e200,31,32),(0xde93e80b718880e8831a,31,39),(0x17b8519ed9a8b656d2b780,31,44),(0x813fcf5d57456c4891a90,32,33),(0x14169fed5db9fdc2b14c90,32,34),(0x577ec7570672c04335f004,33,34),(0x25190d9fc5ca99b7c3e20a,33,55),(0x28135e9a143230da75b1f8,34,36),(0xed22bbec40eab3ee0eb6,34,42),(0x27d9dbf2062cb088235c7c,34,55),(0xf662ec3c29a87dcf86979a,35,44),(0x2c14379a7eb18fa5f0a92,35,53),(0x717e596ecf628b8dc43aee,36,44),(0x4b2a78b26b41689b43f98,39,53),(0x4fcf1eb71074a7fae9b959,44,53),(0x61c4d5ef2ad009a5463995,44,55),(0x134d45867de7fc8bd38e10,51,53),(0x4b4b298aae6ab0df3b5021,52,52),(0x21c98c252b10215fed2828,52,53),(0x2061e32fa7d368273c4011,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x27d6b41a9b4a927c1010,![24,2,-40,5,-22,12,12,26,14,-24,-19,3,3]),(0xab08fa40142ed8228a8,![40,-26,-34,-30,17,-32,-19,10,-14,40,10,-20,-3]),(0x11942b6f6e485a497aa4,![29,37,15,-39,-24,-40,40,-13,-5,-21,35,22,-18])]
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
theorem conclusion : AffineWireTree.Solves t9092 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9092

namespace W113Vega13.C00.N9094
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9094
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9094.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,20590,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x5f454,0x1001020111000,[.raw 2 0x1f7f57f 29 0x133021935192f5f2e032a0129018c241421141f1c1b0a1a0a0f028917]⟩,⟨2,0x2287e,0x1001010121000,[.raw 2 0x1f7777f 25 0x133020a3805360a341e31142e012a0a240a221021101d3215]⟩,⟨2,49130,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020304012e02]⟩,⟨2,52477,0x2110010001111,[.raw 2 0x35f7f55 8 0x136020304013402]⟩,⟨2,0x255cb,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,82083,0x201101111000,[.raw 2 0x3f5d57f 6 0x13702013602]⟩,⟨2,14559,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13402012e020304]⟩,⟨2,70555,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013702]⟩,⟨2,25905,0x102101111000,[.raw 2 0x37dd57f 6 0x13702013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9094.length) := [(7775,0,0),(17482,0,1),(17335,0,2),(17622,0,3),(15804,0,4),(17210,0,5),(17241,0,6),(17150,0,7),(17253,0,8),(17307,0,9),(17494,0,10),(17611,0,11),(17524,0,12),(0x232829,0,34),(0x68ac0,0,36),(0x11a537,0,44),(8287,1,1),(16950,1,2),(16621,1,3),(17241,1,4),(16982,1,5),(16954,1,6),(17494,1,7),(16960,1,8),(17086,1,9),(16511,1,10),(16168,1,11),(16538,1,12),(51124,1,17),(0x1ac9a,1,18),(0x291d5,1,32),(0x165080,1,34),(0x135f65,1,35),(5465,1,39),(8480,1,42),(0x1443d0,1,54),(0x92db6,1,56),(8341,2,2),(17115,2,3),(17989,2,4),(16652,2,5),(16644,2,6),(16481,2,7),(16653,2,8),(16937,2,9),(16842,2,10),(17086,2,11),(17090,2,12),(8180,3,3),(16590,3,4),(17162,3,5),(17230,3,6),(17580,3,7),(17178,3,8),(16848,3,9),(16769,3,10),(16319,3,11),(16355,3,12),(0x22c8b9,3,36),(0x2c7631,3,48),(0x257b6f,3,49),(0x1887b8,3,54),(6759,4,4),(18081,4,5),(18139,4,6),(18270,4,7),(18135,4,8),(16972,4,9),(17718,4,10),(17115,4,11),(16650,4,12),(8298,5,5),(16618,5,6),(16513,5,7),(16579,5,8),(17014,5,9),(16799,5,10),(17052,5,11),(17226,5,12),(8283,6,6),(16484,6,7),(16559,6,8),(17000,6,9),(16773,6,10),(17009,6,11),(17190,6,12),(7628,7,7),(16489,7,8),(16532,7,9),(17473,7,10),(18447,7,11),(17733,7,12),(8279,8,8),(17017,8,9),(16784,8,10),(17005,8,11),(17196,8,12),(8303,9,9),(17230,9,10),(17449,9,11),(17005,9,12),(8173,10,10),(16001,10,11),(16597,10,12),(7527,11,11),(16103,11,12),(8177,12,12),(42154,15,35),(87217,18,36),(1761,18,48),(0x46d7c,18,54),(55807,19,29),(0x9dfd0,19,52),(0x586f0,20,35),(0x7ade5,22,34),(0x1f259,22,36),(36602,22,39),(0x5f7cd,23,34),(55595,24,35),(4962,26,39),(57320,28,34),(51280,29,29),(0x2aa02b,29,35),(0x12f1c6,29,44),(0x1887b,29,52),(0x1978e4,29,56),(0x4c4a0,31,34),(9773,31,39),(0x68616,32,36),(0x2cf36,32,44),(0x78a57,33,35),(0x23bc0,33,54),(5477,34,42),(73871,34,43),(0x41c33,34,44),(6900,34,52),(5603,34,53),(0x129c4f,34,55),(0x2c896e,35,45),(0xf656b,35,48),(0x35bd46,35,49),(0x24d24a,35,50),(0x1deac4,35,51),(0x41189,35,52),(0x2086ea,35,56),(0x25fba2,36,44),(0x333364,36,56),(112,39,39),(14551,39,49),(18756,39,50),(6472,39,53),(0x24b92,44,46),(0x2bfa37,44,49),(0x43e79,44,50),(0xd8e0a,44,52),(0x19e9fa,44,53),(0x14dd10,44,54),(0x4942d,48,56),(0x428d1,49,49),(0x2e47da,49,56),(0xabbe3,50,50),(0x267be,51,51),(0x1279b4,51,56),(0x2825a,52,52),(0x8bbde,52,53),(0x45bd2,52,55),(6770,52,56),(0x78e3c,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(666,![8,-15,11,-21,-31,13,13,40,13,5,-12,-36,-24]),(13228,![0,2,-2,-2,0,1,1,1,1,0,-4,2,2]),(0x33a2e,![2,1,-3,4,-1,0,0,2,0,-3,0,0,-1]),(757,![4,10,8,-10,-40,15,15,-14,15,-21,24,31,-2])]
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
theorem conclusion : AffineWireTree.Solves t9094 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9094

namespace W113Vega13.C00.N9095
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9095
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9095.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xe8b6645546465b8bb2,0x1001010121100,[.raw 2 0x1f7775f 27 0x137013201310605380536053105302824142304210e1d02192813]⟩,⟨2,0x7d6980be519d3bd5ba,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020304012e02]⟩,⟨2,0x1cad0c65b452274e3b8,0x1001020111000,[.raw 2 0x1f7f57f 29 0x133021935192f5f2e032a0129018c241421141f1c1b0a1a0a0f028917]⟩,⟨2,0xa3d45315987df43e2a,0x1001102111100,[.raw 2 0x1f5f55f 10 0x1340203020206013802]⟩,⟨2,0x18fcb80ff756f09ce88,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013702]⟩,⟨2,0x875b75a81ef0be1454,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x198cd78e0246fb8d18,0x101101211000,[.raw 2 0x375dd7f 10 0x1370201320224022306]⟩,⟨2,0xcd90b2e9d329cd750a,0x1021010000111,[.raw 2 0x1f77fd5 31 0x13202283814370f341e330530282c322414222c20041d021c08130210641b]⟩,⟨2,0x8b02d81a8f50ab61ca,0x201101111000,[.raw 2 0x3f5d57f 6 0x13702013602]⟩,⟨2,0x4096fc07fdd9b5aab0,0x102101111000,[.raw 2 0x37dd57f 6 0x13702013202]⟩,⟨2,0xf45ea777257503fc56,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13402012e020304]⟩,⟨2,0x1d01211e83507781c36,0x110101020011,[.raw 2 0x35ddff5 27 0x5380536053105302824142304210e1d0219281301370132013106]⟩,⟨2,0x9bf46bc0294fe3b3a6,0x110121000111,[.raw 2 0x35ddfd5 29 0x1935192f5f2e032a0129018c241421141f1c1b0a1a0a0f028917013302]⟩,⟨2,0xa5292e29918037e702,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9095.length) := [(0x83787bd063480be7a,0,39),(0x1abf83d79e369edb1700,0,51),(0x28f99ed9c28a24309b0,1,18),(0x68e45bfecdde4c5e74,1,32),(0xf97ba577a2e43a3198,2,39),(0x507b13d7fb65162007a,3,49),(0x71f5440ec765a79d94,16,22),(0x2c787fac193cb04c3ca,17,49),(0x231b17c07ae0e4db37a,17,56),(0xa96f8ae18e136c92c4,18,19),(0x3a91bd98a292bd05ae0,18,34),(0x1f91361dbf47b054180,18,51),(0x6187afaf70dcb4aab0,18,55),(0xd294b14884fdd7512a,18,56),(0x320f0f55248b5c1e3c,19,19),(0x9b3193e87e63189ae4,19,29),(0x27de8c46e1b0e2371ec,19,34),(0x7e3706dff12f7d08cc,19,35),(0x22af279926155f1708e,19,52),(0x400809ff62e8a0d75f4,20,34),(0xaac5bda9c9015c77e8,20,35),(0x3a04adab0adb34ef68,21,44),(0xedebc0c05609cd1ab8,22,29),(0x71783ee1722380da1c,22,32),(0x31bd995e1be88406580,22,34),(0x9db907e44a362617f4,22,36),(0xf430f3a3d43c11f850,22,48),(0x227e4ef46c1a6767f9e,22,49),(0x2a7addcb6d056878932,22,52),(0x413b9d66c72d29aff98,22,54),(0x5bd109d273bf11e10bc,22,56),(0x2938317a503fc20cfe4,24,35),(0x23d407bc0c2354d23ea,24,49),(0x50ff57aa6b7d1b1b8e,24,53),(0x14453b05cb6a21680b0,25,34),(0x32e6cc459a93ba8b2ae,25,44),(0x81f0b75af8fde0e11ac,26,35),(0x1c36fda94c3b5fa7a0e,26,48),(0x2d8b45a6f18490e4402,26,49),(0xf02587aea3d1455d46,26,54),(0xb4b889a81a8dc14822,27,56),(0xf256a17b0caeaea8f0,28,34),(0x1ae770e5b23685815d0,28,36),(0x130efd66a7725395934,29,29),(0xe9f56470ce2e3845648,29,35),(0x8a42ae3d5743c84058,29,52),(0x6a9aafc7fd2ddf1516c,29,56),(0x3954c974c83ec979af8,30,34),(0x4a9756861bc33d935f0,31,36),(0x139a0c41ee60571ae2,31,39),(0x55aac42fc19d75da250,31,56),(0x38142f2009554e6b9ac,32,34),(0xad3ea2f78c898e66d48,32,36),(0x1ae855bd8c95b7218aa,32,44),(0x1451d6a6495fcb0cef8,33,33),(0x6f4a923f15d9f66400c,33,34),(0x20d47e4be410ae2d534,33,36),(0xaa4cdd27e594f4ab6,33,39),(0x38b7f026411a47e541c,33,44),(0x266997a7f1209ca628e,33,48),(0xd3f2a734417a712af6,33,54),(0x12b7d680a12f17ef1e2,33,56),(0xce4be537becc40764aa,34,44),(0x21056d7f1f4f24fae42,34,55),(0x21888a059e190ba5a0e,35,44),(0x219d50058e0a06887e,36,39),(0x502b2df73ce10d353b0,36,44),(0x2749648a8452918d05,39,53),(0x1e46d52959edf9bb8f6,44,53),(0xc3aa4632415698e887,44,56),(0x3015d27d5c2feb425a1,49,55),(0x8b626d9208fc23c8008,50,50),(0x2cb969a31e35741d523,51,53),(0x4cb503ec8e1386bc3df,52,52),(0xbf15d4551d1b6c54ad,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xed092da94a3b5b7144,![0,1,0,1,1,-2,0,-2,-1,0,-2,4,4]),(0x19d824ee15f30442b64,![2,-2,-4,2,1,0,-1,0,0,-1,0,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t9095 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9095

namespace W113Vega13.C00.N9098
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9098
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9098.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x47e11,0x1001010121000,[.raw 2 0x1f7777f 19 0x13302053705310a2402210220041d020e0a0f]⟩,⟨2,0x3da66,0x1001102111000,[.raw 2 0x1f5f57f 25 0xa380f36193405310a30052c0221021f021604122815012e02]⟩,⟨2,0x218a6,0x1001020111000,[.raw 2 0x1f7f57f 28 0x1330219371935192f412e022a012950241421141f101b0a0f01cd17]⟩,⟨2,0x190de,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,38482,0x102101111000,[.raw 2 0x37dd57f 8 0x136020b04013202]⟩,⟨2,35975,0x120101111000,[.raw 2 0x37dd57f 12 0x1360130012e022208013202]⟩,⟨2,85892,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013402]⟩,⟨2,41698,0x1001020101110,[.raw 2 0x1f7f757 12 0x1380201350130012e022208]⟩,⟨2,11014,0x1110020101110,[.raw 2 0x15ff757 12 0x1380130012e022208013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9098.length) := [(3327,0,0),(6314,0,1),(5849,0,2),(6576,0,3),(6482,0,4),(6303,0,5),(6283,0,6),(6330,0,7),(6212,0,8),(6075,0,9),(6076,0,10),(6200,0,11),(6253,0,12),(3240,1,1),(6452,1,2),(6299,1,3),(6558,1,4),(6221,1,5),(6230,1,6),(5879,1,7),(6310,1,8),(6199,1,9),(6368,1,10),(6262,1,11),(6484,1,12),(3564,2,2),(5996,2,3),(6240,2,4),(6149,2,5),(6163,2,6),(5920,2,7),(6550,2,8),(6277,2,9),(6534,2,10),(6426,2,11),(6583,2,12),(3242,3,3),(6313,3,4),(6281,3,5),(6268,3,6),(6390,3,7),(6368,3,8),(6031,3,9),(6149,3,10),(6259,3,11),(6177,3,12),(0x220ef0,3,34),(0x2bbb63,3,36),(0x1922f8,3,48),(0x1e887b,3,49),(3795,4,4),(6253,4,5),(6214,4,6),(5031,4,7),(5654,4,8),(6419,4,9),(6682,4,10),(5990,4,11),(6470,4,12),(3155,5,5),(6307,5,6),(6395,5,7),(6221,5,8),(6367,5,9),(6280,5,10),(6272,5,11),(6182,5,12),(3166,6,6),(6410,6,7),(6218,6,8),(6398,6,9),(6285,6,10),(6295,6,11),(6205,6,12),(3925,7,7),(6667,7,8),(6248,7,9),(5625,7,10),(6597,7,11),(5883,7,12),(3541,8,8),(5723,8,9),(6144,8,10),(6532,8,11),(6386,8,12),(3497,9,9),(6365,9,10),(6293,9,11),(6187,9,12),(3392,10,10),(5990,10,11),(6450,10,12),(3269,11,11),(6334,11,12),(0x29428,11,49),(0x87a3d,11,56),(3233,12,12),(66053,12,56),(0x3a7d9,16,34),(0x2cf1d,17,29),(0x123028,17,35),(0xa1a86,17,36),(17887,17,47),(0x6995a,17,48),(60621,18,29),(0x35bca,18,35),(0x34296,18,48),(0x6cb7a,18,49),(47084,18,51),(0x4f07a,18,52),(0x1d33e,18,56),(0x68c7c,19,34),(0x7314e,22,34),(0x341c3,23,34),(0xcca86,24,35),(0x1bf86,24,46),(0x367ac,24,49),(0x107127,26,34),(0xc182f,28,34),(0x111b34,29,35),(0x8b1d0,29,50),(58339,29,52),(0x5c068,30,34),(0x1ccec,31,49),(69783,32,34),(0x6d43a,32,36),(62391,32,44),(0x2f0fc,32,46),(45561,32,47),(0x288c4,32,49),(0x69111,33,48),(39352,34,35),(0x214422,34,36),(0x28e8f9,34,48),(0x3c685,34,54),(0x41db9,35,44),(0x544d9,35,48),(0x1b983c,35,50),(0xcace1,35,51),(0xdc71b,35,54),(0x2bdc0f,36,44),(83424,36,49),(0x36be94,36,54),(0x9fed2,36,56),(58980,39,49),(41423,40,44),(12875,42,44),(0x1ab009,44,46),(0x9d043,44,48),(0x108308,44,49),(0x156db1,44,51),(0x407da,44,52),(0x1e172,46,50),(0x79519,46,54),(0x8ee70,47,50),(0xad4d2,47,54),(81735,48,54),(0x41478,48,56),(0xecbc6,49,49),(0x9aab6,49,51),(0x33b73,50,50),(0x9c28d,50,51),(0xf6982,50,52),(0x104359,50,56),(0xff404,51,52),(0xf9a10,51,54),(0xaef5e,52,52),(0x793f1,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(24327,![1,4,1,1,3,-1,-1,-4,-1,0,-2,1,3]),(74,![17,5,-6,9,-17,-3,-3,30,15,-10,-40,27,1]),(1450,![5,13,6,-1,37,-4,-4,-40,-15,3,11,-5,10]),(1514,![23,6,-18,21,3,-4,-4,-5,22,-40,1,-9,1]),(598,![19,-8,-40,10,13,6,6,11,-30,16,-8,-10,-16])]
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
theorem conclusion : AffineWireTree.Solves t9098 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9098

namespace W113Vega13.C00.N9099
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9099
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9099.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xb09981e176d76ed6724a059a,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1370136013006012e02]⟩,⟨2,0x2af5e6402b88195804a9dbe,0x1102111000,[.raw 2 0x3f5f57f 10 0x1360201370130012e06]⟩,⟨2,0x5634c3bbf300224c64294a68,0x1001010101112,[.raw 2 0x1f77757 8 0x137020304013802]⟩,⟨2,0xbf9a6139055287ebc1adeae,0x102101111000,[.raw 2 0x37dd57f 8 0x136020b04013202]⟩,⟨2,0x34f2d8a26e5b66e487094224,0x1001020111000,[.raw 2 0x1f7f57f 26 0x13302283841371935412f192e022a01291421241f0a0f01cd15]⟩,⟨2,0x3bf7ad259abd838820d9543e,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x1380137013306012f020304]⟩,⟨2,0xa09e58c15f0832b89ef5bcba,0x1001010121000,[.raw 2 0x1f7777f 23 0x133020538053705320531052f04210220021d02130f13]⟩,⟨2,0x10daf6fafd125200ce414bea,0x120101010001,[.raw 2 0x37dddfd 25 0x1380205360a321431052c01270a230a220221061d04161915]⟩,⟨2,0x378eb4481b7e1bafd8d8f452,0x110101020001,[.raw 2 0x35ddffd 10 0x1380201330202020106]⟩,⟨2,0x1038b7a3cc1b37de2551f30e,0x110101010002,[.raw 2 0x35dddff 8 0x138020137020304]⟩,⟨2,0x641f8d8b774fe5e00fe914ce,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013402]⟩,⟨2,0x358b73124b9bb2bfcb581504,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x288ac1532725bf15ae0cb76e,0x120101111000,[.raw 2 0x37dd57f 29 0x1e3819360a330a30052c282302210420041e021d08100a0b3219013202]⟩,⟨2,0x1204c254fec0b0ff9b2c4a9a,0x110101020011,[.raw 2 0x35ddff5 10 0x1380201040131020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9099.length) := [(0xbf7ba60ab7af82492195b6,1,42),(0x2e79cc80c879fb2b98092ded8,3,16),(0x1cfd15d3d2e7e5d7486719ac,11,22),(0x2ac7facae2d3fdf80ed8bae54,11,33),(0x127cb86df2dcdde2bf7e43f2,13,55),(0x4b73721e5a0dc774cbc8b418,14,29),(0x63bf9c274fbbdf7cce4b9edc,16,17),(0x183c7dd1ddd608bedfae0448,16,22),(0x293609736244b9e74ce32938,16,24),(0x291f584b342e1598c682c030,16,31),(0x49e418aa630ac52764009b44,16,32),(0xa0972782b516c49ae277be5c,16,34),(0x19efd2f695b18cb940376cde,16,54),(0x1b4f35a9afc58af91246358,17,19),(0x2a616971ef86bb4d203bf66bc,17,35),(0x147c9f195997e843f3c461048,17,36),(0x8004a9f30e1a9e3c0af246a6,17,48),(0x8391955276da922073964da2,17,52),(0x49d2b180c3092602eaa6a882,17,56),(0x15d1187503ae59bd2736278cc,18,35),(0x644501e07a6f8273e98c6b3a,18,48),(0xa7fb40666cce126ea49501dc,18,49),(0x157704cd13860d3878612ad66,18,51),(0xb8c83e4d87c3ac420942fe8,19,29),(0x1c752389e5b9d06675193bff8,19,34),(0x255716f25aae97ccb670e3de,19,49),(0xbac87c0d7f4203008fb2afa0,19,50),(0x5486ec0ef330c076b454f0de,19,56),(0xcae06fae1c0ff54957747120,20,49),(0x14b48ca72decb8dcd56bf5800,22,35),(0x6dc51065f1d2718d5df53614,22,51),(0x4b7d8122820df8aa945fc966,23,49),(0xca14d4d6e72b2e2fd72c46c4,23,51),(0x39499fdf17ff90147f120c16c,24,35),(0x9e1683f80b8b5f73df0e3f88,24,36),(0x971ac945ab37633c1c251f34,24,49),(0x9a836741ffc9aa65bfe08214,26,34),(0x8f390bd3b1fd4e510598b7ea,26,49),(0x10f1157d68266d504fe3ff0a,26,51),(0x738523665d0b39f943f68b44,28,34),(0x103a21057f9fb8d7c0a49080,28,35),(0xd92e858edccf0a487af0b910,29,34),(0x1370c6a6d29ea98036c07b178,29,35),(0x60e45e2877d3eb5258b394,29,42),(0x56233f9dddf745df7577c8bc,29,52),(0xfd4496362a2f79f10c0026cc,29,55),(0x1ad730e56f95a60f137919fe2,29,56),(0xf6ccc8d95bc2c382d6d7af4,30,34),(0x634ae1d18f956e0d7e2177e6,31,47),(0x120d2ab22ba1546f38516ad4,33,52),(0x5fc02b8e8c1346d7a142c8de,33,56),(0x2f1a38a657742c6843f43272,34,39),(0x210b8390095ad963b804c0e6,34,41),(0xc23ad29a9efb690f9449432,36,39),(0x824f2afdd3fd25e235a5fcc02,36,54),(0x67740a759b2108dfbf05aba,38,44),(0x22b4c15661f4acad7b5d429,39,44),(0x4720e12289d2765fedc24a8,39,46),(0x56f4317f8eea16d189bf103,39,47),(0x16aeb726395dd5c3dd9b72c8,39,50),(0x1147279bdff2622707749e73,39,56),(0x871ec3044feb2478df34c39,40,44),(0x160480bc095c69cea9c540f6,41,44),(0x1e6a71c044d2270b80407322,42,44),(0xd9861fd68da71d236313fd24,44,46),(0x69fd68f0c8ace9a67c3dd16c,44,47),(0x2b5b44edf09612a3dab2aea96,44,49),(0x110789662dba84fe7dee11de8,44,56),(0x10493e5ec24ceba27f009455d,47,54),(0x2360fc693f68c731ff473c687,47,55),(0xf3d8dced9fee2fefcedd3a47,48,52),(0x5c4e554e520e5c5db1b05af8,51,54),(0x67ea4be5d5ec0f76f86055c6,52,52),(0x2ce713923284db0d177951f65,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x88581c99959b3a5fc49210,![6,1,-16,32,-18,0,-4,5,40,-36,-9,-6,18]),(0x1157737f6617347d5739f30,![11,26,8,16,28,-5,-5,-40,-4,2,-11,10,29]),(0xe7c9b822ec8d3372d5f4a4c0,![2,0,-1,3,0,-1,-2,0,0,-4,3,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t9099 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9099

namespace W113Vega13.C00.N9100
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9100.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x330bf,0x1001010121000,[.raw 2 0x1f7777f 23 0x1330205320531052e0a2402210220041d02130a020f13]⟩,⟨2,0x285c2,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,90898,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020304012e02]⟩,⟨2,0x29eee,0x1102111000,[.raw 2 0x3f5f57f 8 0x13602012e020c04]⟩,⟨2,0x264d6,0x1001020111000,[.raw 2 0x1f7f57f 29 0x133021935192f5f2e032a0129018c241421141f1c1b0a1a0a0f028917]⟩,⟨2,13705,0x102101111000,[.raw 2 0x37dd57f 8 0x136020b04013202]⟩,⟨2,95309,0x120101011000,[.raw 2 0x37ddd7f 21 0x137023c32012a012946220a200a1a0a160e157811]⟩,⟨2,63175,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013402]⟩,⟨2,20413,0x110101021000,[.raw 2 0x35ddf7f 23 0x137020534053205310a2e0a22021d041a021802130f13]⟩,⟨2,13454,0x120100111100,[.raw 2 0x37df55f 10 0x1370222020206012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9100.length) := [(3458,0,0),(0x39837,0,1),(7527,0,2),(7398,0,3),(6853,0,4),(7153,0,5),(7083,0,6),(7392,0,7),(7109,0,8),(6949,0,9),(7211,0,10),(7489,0,11),(7130,0,12),(3449,1,1),(6700,1,2),(7045,1,3),(7089,1,4),(7281,1,5),(7306,1,6),(7232,1,7),(7366,1,8),(7260,1,9),(7010,1,10),(6865,1,11),(7161,1,12),(0x1bb09,1,17),(0x57a5a,1,18),(0x1588b3,1,34),(0x210cc,1,36),(55712,1,49),(0x261598,1,50),(0x388a9,1,55),(3029,2,2),(6838,2,3),(7496,2,4),(7431,2,5),(7446,2,6),(6805,2,7),(7615,2,8),(7575,2,9),(6735,2,10),(0xea6f6,2,11),(7512,2,12),(0x40a19,2,46),(3800,2,47),(3560,3,3),(7241,3,4),(7213,3,5),(7209,3,6),(7085,3,7),(7342,3,8),(7138,3,9),(6928,3,10),(7055,3,11),(7258,3,12),(0x63692,3,16),(0xa708bc,3,34),(0x479082,3,36),(0x7e28e,3,46),(0x118315,3,47),(0x3ebb5b,3,49),(0x43527,3,55),(3422,4,4),(7162,4,5),(7115,4,6),(7489,4,7),(7040,4,8),(7104,4,9),(7367,4,10),(7292,4,11),(6868,4,12),(3517,5,5),(7037,5,6),(7173,5,7),(6990,5,8),(7044,5,9),(7247,5,10),(7323,5,11),(7078,5,12),(3539,6,6),(7220,6,7),(7017,6,8),(7050,6,9),(7281,6,10),(7361,6,11),(7069,6,12),(3377,7,7),(7323,7,8),(7220,7,9),(6907,7,10),(7043,7,11),(7532,7,12),(3492,8,8),(6861,8,9),(7260,8,10),(7570,8,11),(7013,8,12),(3582,9,9),(7452,9,10),(7273,9,11),(6895,9,12),(3542,10,10),(6755,10,11),(7274,10,12),(3354,11,11),(7444,11,12),(52164,11,22),(0x14bf52,11,49),(0x3a5c5b,11,50),(3425,12,12),(0x1ad66b,12,34),(87726,16,31),(0x1e9bf,16,36),(20803,16,49),(0x1cf4b,17,19),(66107,17,29),(0x89299,17,35),(0x2ed2d,17,49),(84270,17,52),(0xc4687,17,55),(13027,18,29),(0x2ec08,18,44),(0x18cd2,18,55),(91589,19,29),(0x93367,19,34),(0x408ba,20,34),(0xee383,24,35),(0x1b174,24,36),(0x3e61f,24,49),(1736,25,34),(0x5a766,28,34),(0x11ed00,29,35),(11711,29,52),(0xa94d9,32,34),(0x986fb,33,55),(0xd486d,34,35),(0x1b82a4,34,36),(24199,34,41),(0x904d2,34,51),(0x17c796,34,54),(0x2cf0c4,35,44),(0x70b9b,35,51),(0x10dfdd,36,36),(0x1e4532,36,44),(0xc9ce9,36,54),(38626,36,55),(140,39,39),(14289,39,46),(6634,39,49),(44664,39,50),(10564,42,44),(0x30403,44,44),(0xc6716,44,49),(0x70a53,44,51),(0x130e9a,44,53),(0x20a9e7,44,55),(0xa5171,46,54),(0xb760d,47,54),(0x6e880,49,51),(0x70c65,49,54),(0x31859,49,55),(0x146779,50,50),(0x81b93,51,54),(0xf701f,52,52),(7027,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(750,![2,32,12,6,33,-10,-10,-40,-9,0,-4,11,32]),(7075,![3,1,-1,3,-2,0,0,2,2,-4,-3,3,2]),(126,![31,8,-10,26,-16,-1,-1,19,24,-40,-33,28,22]),(925,![14,-14,-40,-9,13,10,10,-14,18,14,-17,-28,17]),(44631,![1,-1,-1,-1,-2,1,1,-1,-1,2,1,4,1])]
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
theorem conclusion : AffineWireTree.Solves t9100 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9100

namespace W113Vega13.C00.N9102
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9102.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x3382b,0x1001020111000,[.raw 2 0x1f7f57f 21 0x133021931232e012a012946240a210a1f181b7811]⟩,⟨2,0x4f48c,0x1001010121000,[.raw 2 0x1f7777f 25 0x133020535053423310a2e012a14240c21141d1e020a003215]⟩,⟨2,0x337ab,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020134020304]⟩,⟨2,13199,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020304012e02]⟩,⟨2,0x215f0,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x19460,0x2001010100111,[.raw 2 0x3f777d5 6 0x13602013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9102.length) := [(1598,0,0),(4570,0,1),(4260,0,2),(3296,0,3),(4514,0,4),(3331,0,5),(3337,0,6),(3274,0,7),(3732,0,8),(4057,0,9),(4354,0,10),(2898,0,11),(3077,0,12),(0x4da42,0,44),(0x1e2b7,0,53),(2417,1,1),(3219,1,2),(3467,1,3),(3594,1,4),(3289,1,5),(3623,1,6),(2927,1,7),(4492,1,8),(3080,1,9),(3018,1,10),(4100,1,11),(4240,1,12),(1661,2,2),(4009,2,3),(2672,2,4),(3930,2,5),(4054,2,6),(4229,2,7),(4125,2,8),(3279,2,9),(2914,2,10),(4556,2,11),(4559,2,12),(1949,3,3),(4606,3,4),(3763,3,5),(3641,3,6),(3664,3,7),(3017,3,8),(4032,3,9),(4384,3,10),(3278,3,11),(3140,3,12),(0x2f60df,3,34),(0x47fa1b,3,48),(1520,4,4),(4537,4,5),(4491,4,6),(3894,4,7),(3613,4,8),(2886,4,9),(2614,4,10),(4248,4,11),(4015,4,12),(1868,5,5),(3611,5,6),(3714,5,7),(2972,5,8),(4174,5,9),(4452,5,10),(3491,5,11),(3258,5,12),(1753,6,6),(3573,6,7),(3232,6,8),(4116,6,9),(4403,6,10),(3357,6,11),(3287,6,12),(2092,7,7),(3318,7,8),(4280,7,9),(4374,7,10),(3680,7,11),(3634,7,12),(2368,8,8),(3700,8,9),(3764,8,10),(3601,8,11),(4058,8,12),(0xc63c2,8,53),(1809,9,9),(3202,9,10),(4416,9,11),(4187,9,12),(0x4bdec4,9,34),(0x20faa3,9,46),(0x28e912,9,50),(1475,10,10),(4512,10,11),(4249,10,12),(1481,11,11),(3047,11,12),(49990,11,32),(0x8ae5d,11,44),(1717,12,12),(38995,13,44),(0x1daf6,14,44),(39948,15,53),(18108,17,29),(0x7b043,17,34),(0x5ebb6,17,36),(0xa0809,17,46),(12997,17,52),(0x648c2,17,53),(0x2dac9,18,29),(0x5d5a4,18,34),(0x5285d,18,35),(0x2090c,18,36),(41530,18,48),(78085,18,51),(0xcf667,18,52),(0x33ea4,19,44),(0x2a363,19,53),(73846,21,53),(0x252d7,22,29),(0x1e439,22,34),(0x16ce8a,22,36),(0x1234a9,22,46),(7663,22,48),(0x1832c6,22,51),(71468,24,46),(0x44728,24,51),(0x226ca,24,53),(84856,28,29),(0x8398f,28,36),(0x18889,28,53),(0x2fa71,29,32),(0x927ab,29,50),(0x12f205,29,52),(24178,29,53),(0x7e5c3,32,36),(4139,32,42),(0x54c02,32,46),(72937,32,47),(0x1906e,32,48),(0x922df,32,51),(39836,32,52),(0x71dc5,32,53),(0x896b7,33,53),(0x107e3a,34,35),(0x7b736,34,44),(0x10f5be,34,50),(0xce4c5,34,54),(14559,35,39),(16492,35,42),(0x1aeb1,35,52),(0x2930b7,36,44),(37615,39,50),(52887,44,44),(0x144926,44,45),(0x1abf48,44,46),(0xeeb92,47,54),(72814,48,52),(0xb1454,48,54),(0x9a878,49,51),(91486,49,52),(0x134724,50,52),(0x148350,50,53),(18144,50,54),(0x172991,51,52),(0x94005,52,52),(0x11182b,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(861,![4,17,7,0,40,-18,-13,-26,-14,-3,-4,-7,2]),(135,![40,-11,-24,8,-3,8,4,-23,5,-22,-6,17,24]),(321,![13,0,-5,-7,40,-24,-16,-27,-19,6,2,22,11]),(4582,![3,1,-4,2,0,2,2,-1,-1,-3,-1,0,-1]),(158,![28,11,-40,23,2,20,19,-15,-7,-30,-13,3,-7]),(182,![33,-12,-40,22,-37,22,24,10,7,-28,-36,32,21]),(794,![19,14,-27,-6,40,-10,-7,-34,-38,17,-9,40,-5]),(318,![12,40,1,-22,-9,-23,-12,-22,39,-11,-12,1,13])]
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
theorem conclusion : AffineWireTree.Solves t9102 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9102

namespace W113Vega13.C00.N9103
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9103.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x20d835b70fd542,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020304012e02]⟩,⟨2,0x1c8c4584dbc64a,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0xdb3a945544f14,0x1001020111000,[.raw 2 0x1f7f57f 21 0x133021931232e012a012946240a210a1f181b7811]⟩,⟨2,0x289d8be74d822c,0x1001010121000,[.raw 2 0x1f7777f 25 0x133020535053423310a2e012a14240c21141d1e020a003215]⟩,⟨2,0xc138eb59a6322,0x110010201111,[.raw 2 0x35f7f55 10 0x12e0222020306013402]⟩,⟨2,0x26c7b8711e3e4,0x1021010000111,[.raw 2 0x1f77fd5 28 0x132026e3619350f3401281e240a2350221420101e101c141901af17]⟩,⟨2,0x37c2122af0ca6,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x1535406079f67c,0x1021010100111,[.raw 2 0x1f777d5 21 0x3c32012a012946220a200a1a0a160e157811013602]⟩,⟨2,0xbe72fb01bd5a,0x1000010121100,[.raw 2 0x1ff775f 22 0x13102012a01290128012701261421461d141a01af11]⟩,⟨2,0x43f918208f5c4,0x120101011000,[.raw 2 0x37ddd7f 21 0x136023c32012a012946220a200a1a0a160e157811]⟩,⟨2,0x16c9b163a785b0,0x110101020011,[.raw 2 0x35ddff5 23 0x53605350531052e1424081d02190a0014110131020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9103.length) := [(0xf3c848df8483f4,0,29),(0x148208b01892074,0,44),(0x99ec093cd3f0ec,1,50),(0x32138c3823452e,2,53),(0x588531cac2d18c,3,34),(0x3f7d5c268508f60,3,36),(0x908c2726c9350,3,42),(0x1f5f6f0d5352b54,3,46),(0x3bc69e67145c0d2,3,49),(0x2c4c8ef1b73d634,3,54),(0x4a7bda2bbaa59c,9,14),(0x18bb21506902fe0,9,46),(0x11ba4de470639c,11,22),(0x72016fc9ac3710,11,26),(0x9e049c8c1b9d8,17,46),(0x1402825c80c3ee,17,49),(0x14ab4d95ec58a4,17,50),(0xb22403cbe54e8,17,52),(0x32a275a47c6296,17,53),(0x75267ca170450,18,18),(0xa46aa3128f2f4,18,19),(0x10bffa183c5c,18,29),(0x605a076814e6a8,18,34),(0x8fdd4574cf9f0,18,44),(0x57885c90c28c16,18,51),(0xd34a456b7c4ce,18,52),(0x20b1da30d80a68,18,53),(0x5a7bd5a22e6514,19,35),(0x1f1c982b1945ca,19,50),(0x28e39a5fead746,19,52),(0x19b0a97ae65f62,19,53),(0x47e8eb2104050,20,34),(0x7743a6fdf9e70,21,53),(0xf7404f3afee18,22,34),(0xb4bdad482cd2e8,22,36),(0x5464910f188c0,22,42),(0x483cacf0c16b10,22,46),(0xee243de9df3c0e,22,51),(0x87709b1a3516c,22,53),(0x1446aca362b1be,22,54),(0x6669687b79294,23,34),(0x28e686d0094870,24,34),(0x2d6515821988c0,24,35),(0xd1212825c282c,24,49),(0x1aa1aa8013bd8e,24,51),(0xc0b050d515ca6,24,52),(0x2912a73241e9e2,26,50),(0xfea08cfcdf5ce,26,51),(0x1cae214a13b52,27,39),(0x1b8f3d7ce0c4aa,27,46),(0x2eb194a2fd9244,28,36),(0x17932b8e69013c,29,29),(0xbdb31804a3f24,29,33),(0x4c066ce2ecf7b0,29,35),(0x2443d0f16e1e94,29,50),(0x1ca7864ac8d8c4,29,52),(0x31faf94a263994,29,53),(0x3269ae690813a4,31,36),(0x2c847f83e553f4,31,54),(0x78dd10a7669384,32,34),(0x573e58e6a9e,32,52),(0x66655239f6bace,33,53),(0x9c6a0ab186994,33,54),(0xc8047bd5d0dc2,34,39),(0x3e1f9406dad368,34,44),(0x992cc86e5719f6,35,44),(0x9a79416ca5a232,35,50),(0x46473fb8101f82,36,44),(0xbb75bcf05ef40,36,54),(0x13e0b0fb010a9,39,50),(0x1857605b806c1,39,52),(0x7e7b44b9e7d9,42,53),(0x401a82380b3005,44,44),(0x6ff6ace6494ced,50,53),(0x64e957748cd1f,51,52),(0x8d9dad54521b6a,52,52),(0x2e844193d014c0,52,54),(0x23f998cb0c3f10,53,53)]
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
theorem conclusion : AffineWireTree.Solves t9103 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9103

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve9103 : AffineWireTree.Solves t9103 goal := N9103.conclusion
theorem solve9102 : AffineWireTree.Solves t9102 goal := N9102.conclusion
theorem solve9101 : AffineWireTree.Solves t9101 goal := AffineWireTree.combine t9101 l9101 goal solve9102 solve9103
theorem solve9100 : AffineWireTree.Solves t9100 goal := N9100.conclusion
theorem solve9099 : AffineWireTree.Solves t9099 goal := N9099.conclusion
theorem solve9098 : AffineWireTree.Solves t9098 goal := N9098.conclusion
theorem solve9097 : AffineWireTree.Solves t9097 goal := AffineWireTree.combine t9097 l9097 goal solve9098 solve9099
theorem solve9096 : AffineWireTree.Solves t9096 goal := AffineWireTree.combine t9096 l9096 goal solve9097 solve9100
theorem solve9095 : AffineWireTree.Solves t9095 goal := N9095.conclusion
theorem solve9094 : AffineWireTree.Solves t9094 goal := N9094.conclusion
theorem solve9093 : AffineWireTree.Solves t9093 goal := AffineWireTree.combine t9093 l9093 goal solve9094 solve9095
theorem solve9092 : AffineWireTree.Solves t9092 goal := N9092.conclusion
theorem solve9091 : AffineWireTree.Solves t9091 goal := AffineWireTree.combine t9091 l9091 goal solve9092 solve9093
theorem solve9090 : AffineWireTree.Solves t9090 goal := AffineWireTree.combine t9090 l9090 goal solve9091 solve9096
theorem solve9089 : AffineWireTree.Solves t9089 goal := AffineWireTree.combine t9089 l9089 goal solve9090 solve9101
theorem solve9088 : AffineWireTree.Solves t9088 goal := N9088.conclusion
theorem solve9087 : AffineWireTree.Solves t9087 goal := N9087.conclusion
theorem solve9086 : AffineWireTree.Solves t9086 goal := AffineWireTree.combine t9086 l9086 goal solve9087 solve9088
theorem solve9085 : AffineWireTree.Solves t9085 goal := N9085.conclusion
theorem solve9084 : AffineWireTree.Solves t9084 goal := AffineWireTree.combine t9084 l9084 goal solve9085 solve9086
theorem solve9083 : AffineWireTree.Solves t9083 goal := N9083.conclusion
theorem solve9082 : AffineWireTree.Solves t9082 goal := N9082.conclusion
theorem solve9081 : AffineWireTree.Solves t9081 goal := AffineWireTree.combine t9081 l9081 goal solve9082 solve9083
theorem solve9080 : AffineWireTree.Solves t9080 goal := AffineWireTree.combine t9080 l9080 goal solve9081 solve9084
theorem solve9079 : AffineWireTree.Solves t9079 goal := N9079.conclusion
theorem solve9078 : AffineWireTree.Solves t9078 goal := N9078.conclusion
theorem solve9077 : AffineWireTree.Solves t9077 goal := N9077.conclusion
theorem solve9076 : AffineWireTree.Solves t9076 goal := N9076.conclusion
theorem solve9075 : AffineWireTree.Solves t9075 goal := N9075.conclusion
theorem solve9074 : AffineWireTree.Solves t9074 goal := AffineWireTree.combine t9074 l9074 goal solve9075 solve9076
theorem solve9073 : AffineWireTree.Solves t9073 goal := AffineWireTree.combine t9073 l9073 goal solve9074 solve9077
theorem solve9072 : AffineWireTree.Solves t9072 goal := N9072.conclusion
theorem solve9071 : AffineWireTree.Solves t9071 goal := N9071.conclusion
theorem solve9070 : AffineWireTree.Solves t9070 goal := AffineWireTree.combine t9070 l9070 goal solve9071 solve9072
theorem solve9069 : AffineWireTree.Solves t9069 goal := AffineWireTree.combine t9069 l9069 goal solve9070 solve9073
theorem solve9068 : AffineWireTree.Solves t9068 goal := N9068.conclusion
theorem solve9067 : AffineWireTree.Solves t9067 goal := N9067.conclusion
theorem solve9066 : AffineWireTree.Solves t9066 goal := AffineWireTree.combine t9066 l9066 goal solve9067 solve9068
theorem solve9065 : AffineWireTree.Solves t9065 goal := N9065.conclusion
theorem solve9064 : AffineWireTree.Solves t9064 goal := N9064.conclusion
theorem solve9063 : AffineWireTree.Solves t9063 goal := N9063.conclusion
theorem solve9062 : AffineWireTree.Solves t9062 goal := AffineWireTree.combine t9062 l9062 goal solve9063 solve9064
theorem solve9061 : AffineWireTree.Solves t9061 goal := AffineWireTree.combine t9061 l9061 goal solve9062 solve9065
theorem solve9060 : AffineWireTree.Solves t9060 goal := N9060.conclusion
theorem solve9059 : AffineWireTree.Solves t9059 goal := AffineWireTree.combine t9059 l9059 goal solve9060 solve9061
theorem solve9058 : AffineWireTree.Solves t9058 goal := AffineWireTree.combine t9058 l9058 goal solve9059 solve9066
theorem solve9057 : AffineWireTree.Solves t9057 goal := AffineWireTree.combine t9057 l9057 goal solve9058 solve9069
theorem solve9056 : AffineWireTree.Solves t9056 goal := AffineWireTree.combine t9056 l9056 goal solve9057 solve9078
theorem solve9055 : AffineWireTree.Solves t9055 goal := AffineWireTree.combine t9055 l9055 goal solve9056 solve9079
theorem solve9054 : AffineWireTree.Solves t9054 goal := AffineWireTree.combine t9054 l9054 goal solve9055 solve9080
theorem solve9053 : AffineWireTree.Solves t9053 goal := N9053.conclusion
theorem solve9052 : AffineWireTree.Solves t9052 goal := N9052.conclusion
theorem solve9051 : AffineWireTree.Solves t9051 goal := AffineWireTree.combine t9051 l9051 goal solve9052 solve9053
theorem solve9050 : AffineWireTree.Solves t9050 goal := N9050.conclusion
theorem solve9049 : AffineWireTree.Solves t9049 goal := AffineWireTree.combine t9049 l9049 goal solve9050 solve9051
theorem solve9048 : AffineWireTree.Solves t9048 goal := N9048.conclusion
theorem solve9047 : AffineWireTree.Solves t9047 goal := N9047.conclusion
theorem solve9046 : AffineWireTree.Solves t9046 goal := AffineWireTree.combine t9046 l9046 goal solve9047 solve9048
theorem solve9045 : AffineWireTree.Solves t9045 goal := N9045.conclusion
theorem solve9044 : AffineWireTree.Solves t9044 goal := AffineWireTree.combine t9044 l9044 goal solve9045 solve9046
theorem solve9043 : AffineWireTree.Solves t9043 goal := N9043.conclusion
theorem solve9042 : AffineWireTree.Solves t9042 goal := N9042.conclusion
theorem solve9041 : AffineWireTree.Solves t9041 goal := AffineWireTree.combine t9041 l9041 goal solve9042 solve9043
theorem solve9040 : AffineWireTree.Solves t9040 goal := N9040.conclusion
theorem solve9039 : AffineWireTree.Solves t9039 goal := AffineWireTree.combine t9039 l9039 goal solve9040 solve9041
theorem solve9038 : AffineWireTree.Solves t9038 goal := AffineWireTree.combine t9038 l9038 goal solve9039 solve9044
theorem solve9037 : AffineWireTree.Solves t9037 goal := AffineWireTree.combine t9037 l9037 goal solve9038 solve9049
theorem solve9036 : AffineWireTree.Solves t9036 goal := AffineWireTree.combine t9036 l9036 goal solve9037 solve9054
theorem solve9035 : AffineWireTree.Solves t9035 goal := AffineWireTree.combine t9035 l9035 goal solve9036 solve9089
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
    have v8832 : Valid t8832 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e8832 : evalLinear l8832 x = signedMass w 5771 := eval_mask w 5771 l8832 (by decide +kernel)
    have v8833 : Valid t8833 x := by
      refine push_valid 38 t8832 ⟨l8832, false⟩ x v8832 ?_
      change 0 ≤ evalLinear l8832 x
      rw [e8832]
      exact hpos 5771 (by decide)
    have e8833 : evalLinear l8833 x = signedMass w 4793 := eval_mask w 4793 l8833 (by decide +kernel)
    have v8834 : Valid t8834 x := by
      refine push_valid 38 t8833 ⟨l8833, false⟩ x v8833 ?_
      change 0 ≤ evalLinear l8833 x
      rw [e8833]
      exact hpos 4793 (by decide)
    have e8834 : evalLinear l8834 x = signedMass w 3271 := eval_mask w 3271 l8834 (by decide +kernel)
    have v8835 : Valid t8835 x := by
      refine push_valid 38 t8834 ⟨l8834, false⟩ x v8834 ?_
      change 0 ≤ evalLinear l8834 x
      rw [e8834]
      exact hpos 3271 (by decide)
    have e8835 : evalLinear l8835 x = signedMass w 4665 := eval_mask w 4665 l8835 (by decide +kernel)
    have v9031 : Valid t9031 x := by
      refine push_valid 38 t8835 ⟨negLinear l8835, true⟩ x v8835 ?_
      change 0 < evalLinear (negLinear l8835) x
      rw [evalLinear_neg, e8835]
      exact neg_pos.mpr (hneg 4665 (by decide))
    have e9031 : evalLinear l9031 x = signedMass w 7512 := eval_mask w 7512 l9031 (by decide +kernel)
    have v9032 : Valid t9032 x := by
      refine push_valid 38 t9031 ⟨l9031, false⟩ x v9031 ?_
      change 0 ≤ evalLinear l9031 x
      rw [e9031]
      exact hpos 7512 (by decide)
    have e9032 : evalLinear l9032 x = signedMass w 4284 := eval_mask w 4284 l9032 (by decide +kernel)
    have v9033 : Valid t9033 x := by
      refine push_valid 38 t9032 ⟨l9032, false⟩ x v9032 ?_
      change 0 ≤ evalLinear l9032 x
      rw [e9032]
      exact hpos 4284 (by decide)
    have e9033 : evalLinear l9033 x = signedMass w 5767 := eval_mask w 5767 l9033 (by decide +kernel)
    have v9034 : Valid t9034 x := by
      refine push_valid 38 t9033 ⟨l9033, false⟩ x v9033 ?_
      change 0 ≤ evalLinear l9033 x
      rw [e9033]
      exact hpos 5767 (by decide)
    have e9034 : evalLinear l9034 x = signedMass w 4792 := eval_mask w 4792 l9034 (by decide +kernel)
    have v9035 : Valid t9035 x := by
      refine push_valid 38 t9034 ⟨l9034, false⟩ x v9034 ?_
      change 0 ≤ evalLinear l9034 x
      rw [e9034]
      exact hpos 4792 (by decide)
    exact solve9035 x (fun j => hw.nonneg _) (weights_mass w hw) v9035
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
