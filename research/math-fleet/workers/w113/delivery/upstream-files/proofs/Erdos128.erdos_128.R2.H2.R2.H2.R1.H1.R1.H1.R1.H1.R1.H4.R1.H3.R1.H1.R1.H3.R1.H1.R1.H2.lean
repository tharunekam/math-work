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
def t9104 := AffineClosure.negative t9034 l9034
def l9104 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t9105 := AffineClosure.positive t9104 l9104
def l9105 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,1]
def t9106 := AffineClosure.positive t9105 l9105
def l9106 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9107 := AffineClosure.positive t9106 l9106
def l9107 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t9108 := AffineClosure.positive t9107 l9107
def l9108 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9109 := AffineClosure.positive t9108 l9108
def l9109 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t9110 := AffineClosure.positive t9109 l9109
def l9110 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,-1,1]
def t9111 := AffineClosure.positive t9110 l9110
def t9112 := AffineClosure.negative t9110 l9110
def l9112 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9113 := AffineClosure.positive t9112 l9112
def t9114 := AffineClosure.negative t9112 l9112
def t9115 := AffineClosure.negative t9109 l9109
def t9116 := AffineClosure.negative t9108 l9108
def t9117 := AffineClosure.negative t9107 l9107
def t9118 := AffineClosure.negative t9106 l9106
def l9118 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t9119 := AffineClosure.positive t9118 l9118
def l9119 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t9120 := AffineClosure.positive t9119 l9119
def t9121 := AffineClosure.negative t9119 l9119
def t9122 := AffineClosure.negative t9118 l9118
def l9122 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t9123 := AffineClosure.positive t9122 l9122
def l9123 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9124 := AffineClosure.positive t9123 l9123
def t9125 := AffineClosure.negative t9123 l9123
def t9126 := AffineClosure.negative t9122 l9122
def l9126 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t9127 := AffineClosure.positive t9126 l9126
def t9128 := AffineClosure.negative t9126 l9126
def t9129 := AffineClosure.negative t9105 l9105
def l9129 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t9130 := AffineClosure.positive t9129 l9129
def l9130 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t9131 := AffineClosure.positive t9130 l9130
def l9131 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9132 := AffineClosure.positive t9131 l9131
def t9133 := AffineClosure.negative t9131 l9131
def l9133 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9134 := AffineClosure.positive t9133 l9133
def l9134 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t9135 := AffineClosure.positive t9134 l9134
def l9135 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t9136 := AffineClosure.positive t9135 l9135
def t9137 := AffineClosure.negative t9135 l9135
def t9138 := AffineClosure.negative t9134 l9134
def t9139 := AffineClosure.negative t9133 l9133
def l9139 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1]
def t9140 := AffineClosure.positive t9139 l9139
def t9141 := AffineClosure.negative t9139 l9139
def t9142 := AffineClosure.negative t9130 l9130
def l9142 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t9143 := AffineClosure.positive t9142 l9142
def l9143 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9144 := AffineClosure.positive t9143 l9143
def t9145 := AffineClosure.negative t9143 l9143
def l9145 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t9146 := AffineClosure.positive t9145 l9145
def l9146 : Linear 13 := ![1,1,-1,1,1,-1,-1,1,-1,1,-1,-1,1]
def t9147 := AffineClosure.positive t9146 l9146
def l9147 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t9148 := AffineClosure.positive t9147 l9147
def t9149 := AffineClosure.negative t9147 l9147
def t9150 := AffineClosure.negative t9146 l9146
def t9151 := AffineClosure.negative t9145 l9145
def t9152 := AffineClosure.negative t9142 l9142
def l9152 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9153 := AffineClosure.positive t9152 l9152
def l9153 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t9154 := AffineClosure.positive t9153 l9153
def t9155 := AffineClosure.negative t9153 l9153
def t9156 := AffineClosure.negative t9152 l9152
def t9157 := AffineClosure.negative t9129 l9129
def l9157 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t9158 := AffineClosure.positive t9157 l9157
def l9158 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t9159 := AffineClosure.positive t9158 l9158
def l9159 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9160 := AffineClosure.positive t9159 l9159
def t9161 := AffineClosure.negative t9159 l9159
def l9161 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t9162 := AffineClosure.positive t9161 l9161
def t9163 := AffineClosure.negative t9161 l9161
def l9163 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t9164 := AffineClosure.positive t9163 l9163
def t9165 := AffineClosure.negative t9163 l9163
def t9166 := AffineClosure.negative t9158 l9158
def l9166 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9167 := AffineClosure.positive t9166 l9166
def t9168 := AffineClosure.negative t9166 l9166
def l9168 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t9169 := AffineClosure.positive t9168 l9168
def l9169 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t9170 := AffineClosure.positive t9169 l9169
def t9171 := AffineClosure.negative t9169 l9169
def l9171 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t9172 := AffineClosure.positive t9171 l9171
def t9173 := AffineClosure.negative t9171 l9171
def t9174 := AffineClosure.negative t9168 l9168
def l9174 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t9175 := AffineClosure.positive t9174 l9174
def t9176 := AffineClosure.negative t9174 l9174
def l9176 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t9177 := AffineClosure.positive t9176 l9176
def t9178 := AffineClosure.negative t9176 l9176
def t9179 := AffineClosure.negative t9157 l9157
def l9179 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t9180 := AffineClosure.positive t9179 l9179
def l9180 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t9181 := AffineClosure.positive t9180 l9180
def l9181 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9182 := AffineClosure.positive t9181 l9181
def l9182 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t9183 := AffineClosure.positive t9182 l9182
def t9184 := AffineClosure.negative t9182 l9182
def t9185 := AffineClosure.negative t9181 l9181
def t9186 := AffineClosure.negative t9180 l9180
def l9186 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t9187 := AffineClosure.positive t9186 l9186
def t9188 := AffineClosure.negative t9186 l9186
def t9189 := AffineClosure.negative t9179 l9179
def l9189 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9190 := AffineClosure.positive t9189 l9189
def l9190 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t9191 := AffineClosure.positive t9190 l9190
def t9192 := AffineClosure.negative t9190 l9190
def t9193 := AffineClosure.negative t9189 l9189
def t9194 := AffineClosure.negative t9104 l9104
def l9194 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9195 := AffineClosure.positive t9194 l9194
def l9195 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t9196 := AffineClosure.positive t9195 l9195
def l9196 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9197 := AffineClosure.positive t9196 l9196
def l9197 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9198 := AffineClosure.positive t9197 l9197
def t9199 := AffineClosure.negative t9197 l9197
def t9200 := AffineClosure.negative t9196 l9196
def t9201 := AffineClosure.negative t9195 l9195
def l9201 : Linear 13 := ![-1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t9202 := AffineClosure.positive t9201 l9201
def t9203 := AffineClosure.negative t9201 l9201
def l9203 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9204 := AffineClosure.positive t9203 l9203
def l9204 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9205 := AffineClosure.positive t9204 l9204
def t9206 := AffineClosure.negative t9204 l9204
def t9207 := AffineClosure.negative t9203 l9203
def t9208 := AffineClosure.negative t9194 l9194
end W113Vega13.C00

namespace W113Vega13.C00.N9111
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9111.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x292ef75c3a2fd3a5dc58,0x110010000112,[.raw 2 0x35f7fd7 19 0x13602053a0534021d0419021802120a030a0f]⟩,⟨2,0x11daeb324fbf7e6d7dc8,0x1001010121100,[.raw 2 0x1f7775f 21 0x1310209040536053014240a230221061d0219140f]⟩,⟨2,0x9be85e62cefa50c710,0x1000010111200,[.raw 2 0x1ff757f 21 0x13102323746330127121d081b08160a1212117311]⟩,⟨2,0xc068f87c1fdb2098148,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x350eca44ecf0d412070,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x70aed12c878bc9ab140,0x110101020011,[.raw 2 0x35ddff5 21 0x536053014240a230221061d0219140f0131020904]⟩,⟨2,0x10214d6897cbb5d3b940,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b0205360535052d0a220620021d02180f0f]⟩,⟨2,0x71e86d234a590961fc0,0x1001010110012,[.raw 2 0x1f775f7 19 0x5360535052d0a22021d061902180f0f013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9111.length) := [(0x750392b818986a752e0,16,25),(0x2ad7a12be0f9c65e8c68,16,35),(0x35026696b59d70b4440,17,25),(0x1a2070eaa4c82a635ec0,17,34),(0x33db10563e55a7b6ed4,17,39),(0x58bf62b642cf187390,17,53),(0x775643a055d226600ab8,17,54),(0x11d332e05897cad7fe30,18,25),(0x8dc647717bcb6e473c0,18,29),(0x54a96a3e9d8148fb1b80,18,34),(0x149e531279ef8513bdc,18,39),(0xd79477bc2766018b478,18,44),(0x1ad5ca0df1a02fc32358,18,48),(0xd30d02ac1212a051320,19,29),(0x17cdaccbaa633cbabfb0,19,35),(0x180c20dcacd08169ef40,19,48),(0xc8e1c14f1e36a1a5dc8,19,53),(0x19928ee5c57a057768b0,20,25),(0x229c2332a3d9854cbd70,20,54),(0xb422997cd87fd51ad40,21,34),(0x1d09d9087eab89526258,21,54),(0x13ae7387741d43d64980,22,25),(0x181ff7f11870bbe30688,23,44),(0x152f12bbbefd265e35e0,23,57),(0xe022195e93b164e9d30,24,24),(0x3b9ec1e1d6b33e9456c,24,39),(0xc3da3a327142d68b1b0,25,28),(0x30afd54f6d94cf2cfa0,25,39),(0x10d61f320760a98ba20,25,40),(0x1058567649e0e4c0dbb0,25,53),(0x10775be521df7f79ca90,26,44),(0x1c7ec90c3cffc46a7590,26,48),(0x1a78b775edd31e6aaf50,26,49),(0x2db55be8da68f9457ef0,26,54),(0x3590b81725c4762574,27,39),(0x261f9a294ebbac0ad88,27,44),(0x9d949f3fb1599e0d75e,28,29),(0x62a476a213b4abd5aa0,28,34),(0x7848e675e1fd8384870,28,44),(0x921b47de63eab66940,29,30),(0x2ad882460fa3731d7ee,29,31),(0x3acbc09c5d76f57f8b4,29,33),(0x3009fd060b817960279,29,39),(0xa568f76f709fe0e4a2,29,40),(0x159950b95d09fe7ba5e8,29,43),(0xd3d809026954e9d0e8,29,46),(0xdec67b3be7705b48403,29,48),(0x157260918d715448a270,29,51),(0x4589ac76e0057df5b1f8,30,35),(0xbc3463d3ea710721da0,30,48),(0x3088f7c164c61d1492f8,30,57),(0x36d711c8a17c46c82e8,30,58),(0x2b7181d5eb546229810,31,44),(0x1301f1d58fe4e8825530,32,34),(0x1e7d1eb6228bf5a567c0,32,35),(0x22e935d845521657b0f8,32,57),(0x1f5eb57cef7cb5b7c100,33,34),(0x3145bf4c112eb837d8e8,33,35),(0x27cdc4e4bb49ac107980,33,48),(0x1bfe2dfa7b12bd68e1b4,35,53),(0x20df3d4b022fc56f9a8,35,58),(0x192c2ddbcc5cf4090f8,36,40),(0x2f85d476c6846898d10,38,58),(0x5be91da89524d1b082e,39,43),(0x1c60e6ad2ad17f6bf76,39,51),(0x3fd5b67beb2a92743c0,39,52),(0x4adcf113a796cad455a,39,53),(0x2892215f7ed3d7343b8,39,55),(0x62b525756990fecb06,39,56),(0x11121269b53ac453c98,40,44),(0x7f997e545e57fe3adf4,40,58),(0x67bd09fff260ab5e718,41,55),(0x1fbf3e4a6d4d0932110,42,49),(0x388ede64f4623e7a7c,42,54),(0x931793afc42e95877c8,43,57),(0x21af32b56627f03dc32c,44,44),(0x646304ea6d4477dfb490,49,55),(0xf95d83415fa22fec034,51,54),(0x4eb58d91f0b6e56eb01c,52,57),(0x49a3f9f6e8270465bc8c,53,53),(0xa1c0be2411795e4a3b88,53,54),(0xe442bc6bfa451ed7ce74,54,55),(0x5c6bd62455bf2f2c0770,55,57),(0xb10cb64b06b012a5d40c,57,58)]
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
theorem conclusion : AffineWireTree.Solves t9111 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9111

namespace W113Vega13.C00.N9113
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9113.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xc5f63a0cc50cbdb2cfe889a,0x110020001110,[.raw 2 0x35fff57 23 0x13b02323419331931022a03283224141d321928187d13]⟩,⟨2,0x577f51465a1ba888688f84a,0x110101000211,[.raw 2 0x35ddff5 23 0x13302053b0a3705310530052d0a230219041804111413]⟩,⟨2,0x382195580b30a684157eaa0,0x110101000112,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,0x658bfc5794efe286576d864,0x11010000211,[.raw 2 0x3d77ff5 19 0x137020a330f310530021e021302120411140f]⟩,⟨2,0x2556d670d0548bfaabe636a,0x11010000112,[.raw 2 0x3d77fd7 25 0x13702053b053805310530052e282414230221021910122315]⟩,⟨2,0x54e280a95479274273d2454,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b0205360535052d0a220620021d02180f0f]⟩,⟨2,0x83386737a865ba8e3641c2,0x110101001102,[.raw 2 0x35ddf5f 21 0x13402053b0538052d0a22021d0419021802130f11]⟩,⟨2,0x2bd8439c000e87d2e6f6f62,0x110101020011,[.raw 2 0x35ddff5 36 0x536053014240a230221061d0219140f053b0a3705310530052d0a230219041804111413]⟩,⟨2,0x31accab55feaac79ff0ec44,0x1001010121100,[.raw 2 0x1f7775f 36 0x53b0a3705310530052d0a2302190418041114130536053014240a230221061d0219140f]⟩,⟨2,0xab5d7bc3e72a0e483eb3d0,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x42922174dfa6ac62a03d05e,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x36e4a7e6d062b359a738536,0x1000010121100,[.raw 2 0x1ff775f 22 0x13102012a01290128012701261421461d141a01af11]⟩,⟨2,0x6687bb2125f969ff30f05e,0x120100111100,[.raw 2 0x37df55f 19 0x5360535052d0a220620021d02180f0f012b02]⟩,⟨2,0x22df67bc39816f4e0e0c196,0x20010100111,[.raw 2 0x3ff77d5 12 0x13702240223060130020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9113.length) := [(0x5aed348d63c457f495c3f0a,3,40),(0x1d048b40cd9984cf8e64622,3,41),(0xd38acd63918c1b05c66024,13,34),(0x1b03ca39dc3de75c8e3c8e30,13,35),(0x150afa2dbbd5f5f80864ac92,13,53),(0x22ae584002a3985b61f4d6c,14,29),(0x6fecd7ee7c6f2901d12d180,14,59),(0x32b06eba5a48c4257e1128,15,53),(0xf6e366401dba4d5f13d6ec,15,59),(0xc68a18729387f7869053e5c,16,49),(0xa45ce546faa7dbe88aa64e,16,59),(0x2b5a525f5b31914a6f8884c,17,25),(0xceafcf2e1daecae7d85224,17,39),(0xe9eed95fd3f968d9cd87a60,17,59),(0x1b06fa4d8cc17802f2b5458,18,29),(0x3ea741a9d1a723562743c48,18,32),(0xdccd0ead99e9afdc77f2132,18,59),(0xe4b489850dd8b8ff52b484,19,25),(0xaeb63724b8e08a028d8236a,19,48),(0x3f72b680bfac1d451b74662,19,53),(0x27107379eaebbab540f7408,20,36),(0x5201bc8260c6ea78169f49c,20,47),(0x33cf27bef15eeb976c5cdb8,20,48),(0x7956bea78f620008e48ce28,20,49),(0x24e461e9303008b013b86d4,20,56),(0x5924184af949cca226603c0,21,25),(0x167698e18f2195efa875b1e8,21,36),(0x2e0034b79a1f789ae749a10,22,25),(0x8662c8a310caa88b4f25d38,22,54),(0x1db7a1bdfb0be358da70560,22,58),(0x19c468f397a19c217575b3c6,23,43),(0x7e91c80c4510461aa89c9f8,24,24),(0x4edba0117a8fc5a63d8b06c,24,25),(0x32859763e4640157237136,24,42),(0x39f272d2938af563ddb25ea,24,43),(0xa7ddc34ced3061dfbacb1b0,25,29),(0xc9c556a68b539903b0bf14,25,42),(0x254320d3b373b543e13acc68,26,35),(0x166feaaddda198b1b069c60,26,54),(0xed6a5740c57a8b24484dd82,26,59),(0xb2675f9a778e60454d84a0,27,29),(0xf193b1844f3c1528f626d6,27,55),(0x2e1d48e781e5b3858630b86,28,59),(0x693891b94ff390309093004,29,29),(0x2a24b8919b260f0a83a7520,29,31),(0x28ec6608c14a8bcd93118d8,29,33),(0x6e91f7e84bb0c95c2961cc,29,42),(0x7fedb57e6961112e0d917b8,30,32),(0x742564e0d96b8c412fdbd28,30,35),(0x379733dcc5e2aba4436f340,32,32),(0x1ebf419f84e8d930e5fff570,32,36),(0x84e858d9424ba137217af2c,33,34),(0xce192a336626a0310e605d4,33,35),(0x8fd30601c9e26a77d41d844,33,48),(0x1ce286b5529d457da448a8b8,33,56),(0x1b8518a3383521db74b9024,35,40),(0x41ea37cb72268aa3d254448,35,41),(0x3312f8c8e8f9978245aef9e,36,38),(0x34b6075e8ede97295b1fec6,36,40),(0x1bbcacc0312d779222216ae,36,42),(0x372c65f1eb7c2d90a51820,38,44),(0x69f4c9f107e4bf31ebf5db,38,55),(0x126ebf6c7575115edfeb50,39,42),(0x58da6c743e978e7eea6626,39,52),(0x18eebef21db011b3039b340,39,54),(0x3576688d75924e39969859,39,55),(0x4bd27992994a8628f689ae,39,56),(0x370208e78ce2b8be43798d,39,58),(0x160db68c8e7ae39741b1c20,40,44),(0x12e471ea56212473e82ecde,40,55),(0x139257a3e7b837bd4dc7f0,41,53),(0xf8e2d9df7b24362cd13089,42,44),(0x15b7d63f14b643345c8a55d,42,53),(0x2d710f6b175a4dfa64c2047,42,55),(0x11efe06c04da5d5a0f343a2,44,58),(0x136d5dc59e4f031ac2f55359,47,53),(0x225efcda9a49f590bc41dbd1,54,59),(0x108966cf7794790e68c092e0,59,59)]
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
theorem conclusion : AffineWireTree.Solves t9113 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9113

namespace W113Vega13.C00.N9114
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9114.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xa75e9aefaf93e9faaf56a,0x110010000112,[.raw 2 0x35f7fd7 8 0x13602013b020304]⟩,⟨2,0xda4e0231c5f2eaa0a193c,0x110210001110,[.raw 2 0x35f7f57 6 0x13902013b02]⟩,⟨2,0x1fedbe541f88036f6adf8,0x110101000211,[.raw 2 0x35ddff5 21 0x13302053a0a370a310530052c1423061804111911]⟩,⟨2,0xb5240a70b3f97bc499c68,0x110101000112,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,0x9ccd38d147017e125904a,0x1001010121100,[.raw 2 0x1f7775f 34 0x53a0a370a310530052c14230618041119110536053014240a230221061d0219140f]⟩,⟨2,0x20b69aeaa416d7013dea6,0x11010000211,[.raw 2 0x3d77ff5 19 0x137020a330f310530021e021302120411140f]⟩,⟨2,0x21be4c0452e028957eaba,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x4dcfa00c033356ac5cf32,0x110101020011,[.raw 2 0x35ddff5 34 0x536053014240a230221061d0219140f053a0a370a310530052c1423061804111911]⟩,⟨2,0xbaae39f9b3fc859b492c8,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b0205360535052d0a220620021d02180f0f]⟩,⟨2,0xb100bbc7616961e8e1c4,0x110101001102,[.raw 2 0x35ddf5f 21 0x1340205360531052c0a22021d0419021802130f11]⟩,⟨2,0x9ff5c81a3202731ff822,0x120100111100,[.raw 2 0x37df55f 19 0x5360535052d0a220620021d02180f0f012b02]⟩,⟨2,0x30ceea874ee6cd4a7779a,0x1001010110012,[.raw 2 0x1f775f7 21 0x5360531052c0a22021d0419021802130f11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9114.length) := [(0xe872f674402f4f9a7b82,3,40),(0x74cfcf181f082c856ff4,3,41),(0x6f98233a696bd7cb1af12a,3,48),(0x9745d95a4c6d84590124,13,25),(0x3d46ae953d4a0479e1a560,13,35),(0x5364c25613f953a2acf2,13,44),(0xd046c2cfd79cdc66ab30e,13,53),(0x2b9466894fe5bf2b7bc08,13,55),(0x324e782d8475f0ad2bb88,14,34),(0x131913240c2d031eb3b380,14,53),(0x1b56b3977eab1f761d520,18,29),(0x690fd8f8793090d3dfe00,18,43),(0x15cddf2a6aa919235fafb8,18,48),(0xa67e3cb808d05da3b2c7a,18,59),(0x5211923601b82a9842358,19,29),(0x3690ce4c2bb6c6a712a520,19,35),(0x2e3178e4b11a45c0c442,19,39),(0x153e185e67710b651b7458,19,53),(0x1bcae327f78f1cb1c3893a,20,48),(0xa4fbcc39a9974ab81530c,20,49),(0x1a60c7bddffe51d8861114,20,54),(0x4428f8cbea6b0646ac19c,20,58),(0x1f7fff21f4647e74d9650,21,35),(0x16242c537fba1100cc63e,24,39),(0x5553f61d7d5c798570392,24,43),(0x1348b14ffb1ca85c233a4c,24,55),(0xa0cd9b5cce667d24a1904,25,29),(0x9c24a119db67aee6f56f0,25,35),(0x36489a7274a914063ac6,25,38),(0x83cb1352cb9eb7776654,25,39),(0x1b68a7cfae11d84f7f848c,25,44),(0x54d17152d6482f49bbd56,25,58),(0x1826c398fb18809ddcff38,26,35),(0xaeccb5c7b5d11c8b61c2,26,39),(0x167a85a99cfd346b4e0e2c,26,49),(0x2400ba83176601689a4c48,26,54),(0x55481ad0d379e70324840,27,55),(0x16aa0fcd9b461a427ed3b8,28,35),(0x51f9617090ecb7635cdcc,29,29),(0x8ce8088783fc7134e4644,29,33),(0xb6a3a701f35a71bc5d1cc,29,48),(0xdc57fa9049f5ea3d1e722,29,52),(0x1301d67a07126f690d92f4,30,32),(0x1930feafed55f0007c5200,30,35),(0x38e99eeb43063e12a11a,30,39),(0x1fbdfcb12bdf983804724a,30,44),(0x29eab5fcd654e929ea88,31,39),(0x61d0b49dd25f2c18957c2,31,44),(0x12f5eace27b13ab43d796,31,53),(0xec8957d46dfde5a54cf74,31,55),(0x104728266b61fe2b20d0e0,32,34),(0x3c7dec81c2ecd133ca0eb8,32,36),(0x286ad920ec6f8a577cb1c,32,57),(0x12a4be1ca090eaae83def0,33,35),(0x639a0a569bf187b1d86ce,33,48),(0x46cf3ff8c364216e8de90,33,53),(0x2e2c494ee37d838822281a,33,54),(0x2daeb54957667ee065ec6,34,39),(0x5a55ec3041be8fa75dd46,34,52),(0x15e6351e3516865ee55d6,36,38),(0x4a9653ed491fd94312122,36,39),(0x117f19be0920ec0631e17c,36,48),(0x1f7dafde44f3d78cdeff7c,37,59),(0x78870be04e0d6bc5953d,38,55),(0x1c539b3bdd0224d5eecf,39,39),(0x3c8743c09779f732000ed,39,51),(0x35f02cbd89399a9863109,39,55),(0x42725aacd9b934a4e3959,39,58),(0x1d2c596ccc34fc15ca572,40,44),(0x1046bc3fb6eceb3ce695b,40,59),(0x10fa15785e4b99fa858,41,52),(0x3245875dfc9cb5952c53d,41,55),(0x1ed2c7beeaaa3d9bf127b,42,53),(0x14dae3b84a39602e36324,42,55),(0x217895f1582f638a32e3d5,44,44),(0x667b52aa89f13ee0d04cf,44,58),(0x240d8accfd03c706e9a622,47,53),(0x19a68af775009d8f77f7ec,47,55),(0x45c712e5e281f81b7cb514,49,57)]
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
theorem conclusion : AffineWireTree.Solves t9114 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9114

namespace W113Vega13.C00.N9115
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9115.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x347f729b88895e531aeca,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020304013902]⟩,⟨2,0x3b74bd4c9304bd9b15a22,0x1001010121100,[.raw 2 0x1f7775f 21 0x1310209040536053014240a230221061d0219140f]⟩,⟨2,0xdf9140947093fab86c54,0x1000010121100,[.raw 2 0x1ff775f 22 0x13102012a01290128012701261421461d141a01af11]⟩,⟨2,0x11bf9a3bb51b2a4f5f1f4,0x110101000112,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,0x1a5fb749f6dc31bf520a,0x110110200110,[.raw 2 0x35d7fd7 10 0x12f0222040139020304]⟩,⟨2,0x2b9172b3e6f472632c15c,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x384cc60c0ba779320eb40,0x120010000111,[.raw 2 0x37f7fd5 27 0x136023c3923302d2c01270a242020101d08190a18061714145f17]⟩,⟨2,0x4814417bc0c132dedc4e,0x10110001112,[.raw 2 0x3dd7f57 12 0x13702240203060139020b04]⟩,⟨2,0x26022874ebf5adf970e6,0x110101001102,[.raw 2 0x35ddf5f 21 0x1340205360531052c0a22021d0419021802130f11]⟩,⟨2,0xe63e2696185965d3a294,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13902012f020304]⟩,⟨2,0x11a02e0ca3487d2c94c88,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x1390205360a22041e021d021802100a030f0f]⟩,⟨2,0x221e5f4053090146638ac,0x110101020011,[.raw 2 0x35ddff5 21 0x536053014240a230221061d0219140f0131020904]⟩,⟨2,0xc6f631e48132ef129342,0x11010000112,[.raw 2 0x3d77fd7 27 0x137020a36053505340a310a3032241e230221021f061914123217]⟩,⟨2,0x11ccdef2d8b3c8bcf823e,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b020536053505310a220420021d021c02180f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9115.length) := [(0x5948a7868c4476a5af8e,1,38),(0xd5f80cef6daccab201b0,3,13),(0x51445a51d903f670c15e,3,38),(0x18e4efa5f531c49d8c926,3,41),(0x294e67c93ddbc537a445c,13,35),(0x34ba358631d198e42db24,13,53),(0x242cc822dd4e410bb4560,13,55),(0x1bcac0b0e801a942e2d7e,15,53),(0xc66a9afbc15a8628fa54,16,29),(0x133c3a2e8cae466f001ec,16,32),(0x275c9b8a4424c2474f378,16,53),(0x5f3ca560b4aa23217a4,17,39),(0x25415193f9fcb69ee6112,17,54),(0x4520afdf0dbdaaaf69996,18,48),(0x4eb2700a6125ea7cea88,18,56),(0x786210e4a6fbea51d54cc,19,29),(0x157b949c05fc8ab432b5d8,19,35),(0x83302ffdb3ad6f352211e,19,53),(0x80d5a3e7f0c6c211d8fc8,19,57),(0x2b9e08d6a67a8ecbd4eee,20,48),(0x6213d99d049fb9e98c990,20,54),(0x4eb2700a6125ea7cea88,21,44),(0x380268ee7ddba56f8f64c,22,29),(0x3edbc9b6c2922840a4a58,22,48),(0x630f4df2cc40a12e919d0,22,54),(0x51f7706bf98edd14c086,23,49),(0x27faca793a5f4947bfb90,24,24),(0xb4cfada74ea08a43b296,24,39),(0x529537056cfdd31d0296,24,40),(0x5e0d03b54b056122adec,24,42),(0x91c2caf8b570a1858c36,24,43),(0x259c2105a532e5b0a2e12,24,55),(0x2c7b60ae649be678cfc68,24,57),(0x1e4c9c5d684513575d90,25,39),(0x7d4ebfe29b03a1720fc8c,25,44),(0x1b4d6302d2e6f73c109e4,25,55),(0x9a0e32dc3dbfbf0afcfa,26,39),(0xd3466d55d697bb859a7e,26,48),(0x18c68934813f8b0614bf56,26,49),(0x683a1286f5c927d78ccea,26,54),(0x1d6303243d856eeae3da,27,39),(0x41c1fbe0986b1f8fef244,28,29),(0x291b1b2f693ee0cc20844,28,48),(0xbca801d10b260a8fffc6e,28,49),(0x15c7bf65282e381bd88,29,32),(0xd9343a7d8921373ffec4,29,34),(0xad81d17274581d7f68c4,29,35),(0x1424cb15e255810a3dd4,29,41),(0x68e874f4c721369574a,29,42),(0x49348d150eea2e76ef3cc,30,32),(0x39d4205ac84644e0a282,30,39),(0x72325fb3b4d433d537ede,30,44),(0x2f11410a1aa19a5b61f02,31,44),(0xd54039cb8accc39ab588,31,55),(0x1fde19e3f6df1ccd1902,32,39),(0x48777985fab798bf34d5e,33,44),(0x2e2adb59ece5d4e0f5012,33,48),(0x2afa7bcd0cfb245e4e9e6,33,49),(0x2b0745dd6e1e64c503e74,33,54),(0x20d820197589e88bfa32,34,40),(0xaafb84925b7c59616824,35,39),(0x16ef47a5706bb045f37ae,35,41),(0x172539b9f99c3371e20c6,36,38),(0x1c3866005a3b35eebb7a,38,44),(0x85c9ed0186f31b662e9,39,42),(0xd628da44697c0b549a89,39,46),(0x4fd158779321c0f5e91e,39,54),(0x4367e57bede1323bd739,39,57),(0x9c32cd8af6bdaa92f866,40,44),(0x5e7f34ac99c436e396a0,40,53),(0x3dcc63fa395ecbbf4287,40,57),(0x4adc836058f3d8c40d8f,41,44),(0x167fd65c4a1e5f4738b3,41,53),(0x711bd5784f145c2d1db1,41,55),(0x1bb724b2ab82e34205cf0,41,57),(0x4b5d4469b83dc40830ac,42,44),(0x279dee744259bc954379,42,53),(0x490aa03bd38616b13ebba,53,53)]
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
theorem conclusion : AffineWireTree.Solves t9115 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9115

namespace W113Vega13.C00.N9116
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9116.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x82304b3f153edd314607c2,0x110020000111,[.raw 2 0x35fffd5 19 0x1360205380530052b021e0219041802170f0f]⟩,⟨2,0x498dd431fabcc24f4e8c18c,0x210010000111,[.raw 2 0x3df7fd5 21 0x136020f380a350530052d05250419021204111e11]⟩,⟨2,0x2877d6d400a20eb807cd71a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013802]⟩,⟨2,0x1acc02c6107752be5410ee0,0x100102111100,[.raw 2 0x37df55f 10 0x1380133013106012b02]⟩,⟨2,0x576fb61b2107a60e2d67b4,0x110101000211,[.raw 2 0x35ddff5 21 0x1330205380a370f31052c0a2304180411020d1911]⟩,⟨2,0x18204ef3fe9e3a0407303ce,0x110101020011,[.raw 2 0x35ddff5 34 0x536053014240a230221061d0219140f05380a370f31052c0a2304180411020d1911]⟩,⟨2,0xd0d0fb4a240ef18637e320,0x110101001102,[.raw 2 0x35ddf5f 19 0x1340205360535052d0a22021d061902180f0f]⟩,⟨2,0x13bedf7a9887cd31f41bcca,0x1001010121100,[.raw 2 0x1f7775f 34 0x5380a370f31052c0a2304180411020d19110536053014240a230221061d0219140f]⟩,⟨2,0x17eb07eeb9a2b76305738b4,0x1110100001120,[.raw 2 0x15dff5f 27 0x1350223381e370a360531052c1e240a2302210420021f16192d17]⟩,⟨2,0x27f0fc042703143dd198c4,0x100120111100,[.raw 2 0x37df55f 25 0x28382d3614311e240221021e0a1802170213020f2d15012b02]⟩,⟨2,0xb93b77979365c2f2a65948,0x111021000011,[.raw 2 0x357dff5 30 0x1380136012b06018231012a01d22414210a193e180a170a100a0f029d13]⟩,⟨2,0x2360889fcfdf7a5fad842a,0x1000120111100,[.raw 2 0x1fdf55f 30 0x18231012a01d22414210a193e180a170a100a0f029d1301380136012b06]⟩,⟨2,0x2d4d207dc82c788c8ce4a22,0x1001010120011,[.raw 2 0x1f777f5 27 0x5360535052d0a22021d061902180f0f013801370133013101300a]⟩,⟨2,0x2b5c58ea7ae5d0e6810424,0x1111001020011,[.raw 2 0x157dff5 25 0x5350a31052b0a23061d0212020e0a0f013801370131022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9116.length) := [(0x234ef1b24caadd79bc34424,13,25),(0x591aa07af20f72d68ff8f20,13,35),(0x114b3e00006c9d54c476ed6,13,54),(0xa31a0c4f3ae327f91d0fbc,14,25),(0x14ffafc5ab7510b0113080a,14,53),(0x610f323e342b17e6edd3e4,17,39),(0x4575fd657038a0f57267c58,17,53),(0x647f9d4e2a6cecd3125c790,18,48),(0x41bfa97e8f9e2d751ab5fe,18,53),(0x90b1edbd016e9ebaea91fb8,18,56),(0xe0cede96c99f99dbb94840,19,25),(0x420e85adbc6cb1d25f2bd0,19,29),(0x1b340fd08553fe0399c20bc,19,53),(0x39b4ff63e01bd5fa705080a,19,56),(0x5f8e92af1869e312274873c,20,36),(0x485c1427a925cb447dc864,21,29),(0x4a7b0f84842d5e743bd19c0,21,36),(0xcd7c0862a7eeac8b220d84,21,47),(0x27b2f940a9a6b9259119f58,22,44),(0x1b47657c3bd5edef73797c4,22,56),(0xe12adad47ca0e0cc040278,23,49),(0x15e555a502a4eac6eca14e,24,39),(0x4ebce06a77a3a609588dd78,24,49),(0x154428e867883e2de2f410c,25,25),(0x2557989d58d67f016f29d8,25,39),(0x3f0c49e8f3f42dee850fc28,26,34),(0xc6c02774a375a3d204dae,26,39),(0x8ec62473978d2c845a263a,26,44),(0x4379f5ebc53471e115c445e,26,49),(0x2537d24c759ec8cc2c73b08,26,53),(0x5593f420c80c94be168250a,26,54),(0x825e437a44321371472e0a,27,53),(0xe66ef28e346741d3c3d0c,28,29),(0x827247e2920dc907e775a4,28,49),(0x59ec7bc90c064a79a337a0,29,29),(0x1405a63fd82941a33131ea,29,41),(0x264550086ee6c415278964,29,42),(0x50362fa13157702b016d48,30,30),(0x3c6e7abc5069e223215e944,30,34),(0x6f2bc6e4194150d0fafcfa,30,49),(0xde969e702fba9f31d2cc12,30,54),(0x40994183082507e37d05d28,31,34),(0x12db34b390ecbc9dfb5a664,31,35),(0x695916cc05531c6528142ec,31,44),(0x718170f7c62bd1505572a28,31,54),(0x22b211c58822595602253b6,31,55),(0x2dea63cf8331de576db01a0,32,32),(0x2c445d2cee3464c41cc3318,33,44),(0x5b08b4c84b20894292646cc,33,48),(0x2dc8cc02cb3fddbb9ccae30,33,53),(0xccc36e90db17ad16507d82,33,54),(0x8035f2cee5ca8b778b4dce,34,38),(0x31ca4edd566fc18fb95fe8,35,38),(0x11147fffe8c1043ce2253c4,35,41),(0x11addfc9e821263c1660e88,36,38),(0xc2046a7980f8b00f310dc4,36,40),(0xcdc5d8065b3d7fd064bd82,36,41),(0x4461cfadc483e354681e6c,38,49),(0x13b77b6114f8ee9208f11f1,38,55),(0x81bc607a95f4d1ae5d2d51,39,49),(0xae85f95d34035ff71fdb77,39,51),(0x3f5a4b7342eb65fb29e536,39,52),(0x31dfea179e8bc1af529c17,39,53),(0xbaa5094b42f064ffee80d5,39,55),(0x22d1af9ea2c31bf70084ec,40,55),(0x13045d609d1bf89d55e9c0e,41,44),(0x929ae51a8700fb65bf1209,41,51),(0x54b6a717490626983fc79e,41,54),(0xc40853f56b90cfcc028191,41,55),(0x44b95038caeeeda66149e4,41,56),(0x74deb575a419321d70c6fb,42,43),(0x7e619c4576d4870e1815d0,42,47),(0x337bc730537cacb152380a,42,48),(0x13171db58b7f7c6e425c861,42,49),(0xbe22a1acff6425d92e6fc,42,53),(0x22d4aaecb5644de2f66a20,42,55),(0xa405c5deee4620acc8a31b,42,56),(0x3a9057b3e45e5881d4c7a66,48,52)]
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
theorem conclusion : AffineWireTree.Solves t9116 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9116

namespace W113Vega13.C00.N9117
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9117.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x25a09a03af9fa313cf8,0x210010000111,[.raw 2 0x3df7fd5 8 0x136020137020904]⟩,⟨2,0xa39ad565917ffbb51e,0x110101000112,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,0x17d1b30b7cc3265eb9c,0x110101020011,[.raw 2 0x35ddff5 21 0x536053014240a230221061d0219140f0131020904]⟩,⟨2,0x146c312b05d2f69675c,0x1001010121100,[.raw 2 0x1f7775f 21 0x1310209040536053014240a230221061d0219140f]⟩,⟨2,0x3f1babd2e490a24bdc,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x11bfc811d722367728,0x1000010121100,[.raw 2 0x1ff775f 22 0x13102012a01290128012701261421461d141a01af11]⟩,⟨2,0x1f09e16e63c8ef9396,0x1000010111200,[.raw 2 0x1ff757f 8 0x131020133020904]⟩,⟨2,0x8da4b986e36761e2ee,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b0205360535052d0a220620021d02180f0f]⟩,⟨2,0x850fbaaea4d6e0f532,0x120100111100,[.raw 2 0x37df55f 19 0x5360535052d0a220620021d02180f0f012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9117.length) := [(0x9ce895764a431dec9a,2,39),(0x3be6cd78e012f140,17,39),(0x23e33bbdbb95a1090e,17,55),(0x257da58b6747ca6fa0c,18,35),(0xf4914a91aa16e0f0ba,18,43),(0x57999c9934f7e9c868,18,48),(0x5f919c47b6ab745522,18,55),(0x1648b976633c5590e0,19,29),(0x4a908a6da6daff6f384,19,35),(0xcc31032a2869764f46,19,48),(0x177065e198b094413dc,20,54),(0x115845155ca69b304b4,21,36),(0x34b51e6884fda415a8,22,36),(0x25cb999aecd88ece9b8,22,54),(0x2d38f4143b0c27ffd0c,22,55),(0x18d8701097b4459aefe,23,43),(0xdc89afdb96628af4cc,24,24),(0x1e2b04290cd20f0bdc,24,39),(0x8a6204c6d8f562fe8,24,42),(0x2d4392df289fac8a8f2,24,54),(0x1230e0a599b20d996d4,25,35),(0xd2487f6d79b68e45c,25,39),(0x3ea5a728150ded25814,25,44),(0x28e4300bf7d570edfe,25,51),(0x18e975cc147d0ebd176,25,53),(0x183514149b8001c5ac0,25,54),(0x46a2f4f1b253c2e7d54,26,35),(0x7e10c93f955bafe776,26,48),(0xb082d62315e2c38bae,26,49),(0x23ceedeb1cb8674364,26,54),(0x3191ab0d3a66ef01480,26,55),(0xe8829cf231ae19674,28,29),(0x68c00ab8c2442ee8dc,28,44),(0xffb74f7d54eec80128,29,29),(0xa514cbe09c1070db68,29,32),(0x2ea319099e1050af080,29,34),(0x41ec5b3c50815719070,29,35),(0x129b404701a3ccca336,29,43),(0x2ad0cd413d7bcce2894,29,44),(0xab303605e8af73b47f8,29,51),(0x149044f7c6808b0d2ec,29,53),(0x5eebd3867ac104e0fe4,29,55),(0xbc3832a92c4c1077c,30,30),(0xf122b4d1118a80d85c,30,32),(0x5cacaf6812afa280f7c,30,35),(0x62a3552a3a7675e41a,30,44),(0x444b8d52195e0ec7e8,31,35),(0x377adcd66eaf9f4fba0,31,36),(0x5905187fc9ffa21c4a,31,43),(0x22b30640e6aa111e9d8,31,44),(0xfae2a5e14c8de959c8,31,49),(0x3457db4679e4615e7aa,31,54),(0x24b9eb617c43fabd610,32,34),(0x83f2c68661d02e2ef80,32,36),(0x2ffb0b9bd3c886450ca,32,44),(0x5a70fee6f0e00c54784,33,35),(0x7e13bd28e177653e0e,33,44),(0x6994d6953ee1eb80ea,34,40),(0x768719153a6d7ef0ff8,34,43),(0xc757432878db5b138,35,40),(0x5428e5ef57acf3521ee,35,55),(0xdb0d5fc129ca7505,39,39),(0x14289f62ffda0737a8,39,43),(0x7e8864b293028dc1c,39,47),(0xc03ea527963343090,39,49),(0x5dc97f39472948048b,39,50),(0xab4feec93735833d24,39,51),(0x3637ba7ba949b26678,39,52),(0x2aa677daf9b73e7784,41,44),(0x21197c3fb381a755f,41,52),(0x12914f62180b24be81,42,43),(0x82bad4187c57cbce6f7,44,44),(0x6f125ce176f8975758c,44,51),(0x2d0e478f88fd34f74d2,44,54),(0x339a47f085a6cdf88d6,48,52),(0x8d922e969da2c539257,49,51),(0x3445b37a67b345542e7,49,52),(0x2852ff13b8cb3336395,49,54),(0x47eb7d8c8024aa32195,50,54),(0x3a07ff78c69744a2bfa,52,55),(0x2256a7e2bd629706300,53,53),(0x94cec9f706dd8a8e079,53,55),(0x559c25301c8a23b5e08,54,54)]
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
theorem conclusion : AffineWireTree.Solves t9117 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9117

namespace W113Vega13.C00.N9120
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9120.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,6120,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020904013302]⟩,⟨2,0x6cb53,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13802012e020904]⟩,⟨2,0x188dc,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x1aeb9,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013602]⟩,⟨2,0x2b6ea,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,50934,0x110101000112,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,2241,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013802]⟩,⟨2,47930,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,58773,0x2010010101110,[.raw 2 0x3df7757 12 0x138012f012c022308013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9120.length) := [(8692,0,0),(15847,0,1),(15693,0,2),(15630,0,3),(17317,0,4),(15749,0,5),(15717,0,6),(15798,0,7),(15619,0,8),(15733,0,9),(15658,0,10),(15672,0,11),(15759,0,12),(53318,0,44),(8038,1,1),(16141,1,2),(16066,1,3),(15776,1,4),(16111,1,5),(16124,1,6),(16116,1,7),(16166,1,8),(16124,1,9),(16171,1,10),(16127,1,11),(16133,1,12),(0x456ed,1,37),(8056,2,2),(16216,2,3),(15742,2,4),(16156,2,5),(16211,2,6),(16121,2,7),(16208,2,8),(16112,2,9),(16140,2,10),(16171,2,11),(16125,2,12),(8079,3,3),(15695,3,4),(16181,3,5),(16157,3,6),(16143,3,7),(16235,3,8),(16157,3,9),(16173,3,10),(16176,3,11),(16183,3,12),(0x336944,3,34),(0x3c2348,3,36),(0xb836c,3,43),(0x40b487,3,48),(8656,4,4),(15785,4,5),(15667,4,6),(15759,4,7),(15613,4,8),(15807,4,9),(15647,4,10),(15625,4,11),(15786,4,12),(0xaa159,4,44),(8070,5,5),(16136,5,6),(16147,5,7),(16161,5,8),(16162,5,9),(16158,5,10),(16160,5,11),(16139,5,12),(8074,6,6),(16158,6,7),(16150,6,8),(16158,6,9),(16186,6,10),(16166,6,11),(16166,6,12),(8059,7,7),(16175,7,8),(16149,7,9),(16149,7,10),(16174,7,11),(16142,7,12),(8077,8,8),(16181,8,9),(16184,8,10),(16171,8,11),(16191,8,12),(8075,9,9),(16149,9,10),(16157,9,11),(16140,9,12),(0x26500,9,25),(0x7a6898,9,34),(9005,9,36),(19977,9,39),(8096,10,10),(16212,10,11),(16174,10,12),(0x5e2fb,10,44),(8082,11,11),(16165,11,12),(0x84fe6,11,35),(0x14fdfd,11,43),(0x5a9c7,11,51),(0x24f742,11,56),(8061,12,12),(0xbe436,13,35),(0x18af0,13,44),(0x1ba69,14,53),(13287,18,29),(0x56614,18,49),(0x4eb7b,19,35),(0x81553,24,36),(30900,25,32),(0x2bcec,25,35),(11864,25,39),(0x457ae,25,44),(56871,25,52),(87221,26,34),(5698,26,39),(0x4588b,27,34),(7302,27,39),(0x138073,29,34),(0xd5dff,29,35),(0x19a2c1,29,36),(0x5ab62,29,44),(0x1cf8a,29,48),(0x962fe,29,53),(0x16989b,29,54),(0x7f880,29,55),(0x14d964,29,56),(0xa6db6,30,34),(0xa5394,32,34),(0x1a560,32,44),(0x66217,34,35),(54313,34,46),(0x2d4cff,34,49),(49335,35,41),(0xdcf01,35,44),(0x9716c,35,48),(0x6196d8,35,49),(0x28aa0d,35,53),(0x28112d,35,54),(0x1a4a35,35,55),(0x33cbe7,36,49),(2908,39,39),(18005,39,51),(55170,39,52),(4821,39,54),(17074,39,56),(864,41,44),(15724,42,46),(0x1b1aad,44,49),(0x64dbb,44,50),(0x1d2b3,44,55),(0x3e389,44,56),(0x1f96b,46,53),(72229,47,51),(0x9b496,47,52),(0x354b8,48,56),(0x1a0baf,49,53),(0x2eca24,49,54),(0x2bfff,49,55),(0x37b37f,49,56),(0x5d425,50,53),(0x23e53,52,53),(32674,53,53),(0x3fb30,53,55),(0x5a913,54,54),(0x5178d,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(45404,![0,2,2,0,1,-2,-1,-2,-2,1,-3,4,3]),(461,![13,-28,37,-40,-22,-8,-9,1,-8,13,13,-7,9])]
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
theorem conclusion : AffineWireTree.Solves t9120 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9120

namespace W113Vega13.C00.N9121
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9121.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x45e42,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013602]⟩,⟨2,0x3f746,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,20100,0x1001010121100,[.raw 2 0x1f7775f 23 0x1310209040538053505340a3114240a23081d02190f11]⟩,⟨2,11253,0x110101000211,[.raw 2 0x35ddff5 8 0x133020131020904]⟩,⟨2,0x23caa,0x110101020011,[.raw 2 0x35ddff5 23 0x538053505340a3114240a23081d02190f110131020904]⟩,⟨2,0x25559,0x1000120111100,[.raw 2 0x1fdf55f 26 0x18231012a01d22414210a193e180a170a100a0f029d13013802]⟩,⟨2,69632,0x111021000011,[.raw 2 0x357dff5 26 0x13802018231012a01d22414210a193e180a170a100a0f029d13]⟩,⟨2,53309,0x120100111100,[.raw 2 0x37df55f 21 0x538053505340a3114220420041d02180f11012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9121.length) := [(3117,0,0),(4331,0,1),(4619,0,2),(5574,0,3),(5572,0,4),(4454,0,5),(4511,0,6),(4372,0,7),(4477,0,8),(4871,0,9),(4440,0,10),(6155,0,11),(5431,0,12),(2621,1,1),(6308,1,2),(3785,1,3),(4195,1,4),(5088,1,5),(5129,1,6),(6005,1,7),(5075,1,8),(4979,1,9),(5395,1,10),(4322,1,11),(4600,1,12),(0x7f4c6,1,43),(2097,2,2),(5143,2,3),(6441,2,4),(5066,2,5),(5074,2,6),(4023,2,7),(5083,2,8),(4462,2,9),(6363,2,10),(4026,2,11),(3596,2,12),(0x16ee29,2,53),(2386,3,3),(4028,3,4),(5296,3,5),(5267,3,6),(4850,3,7),(5293,3,8),(5553,3,9),(3696,3,10),(6445,3,11),(6343,3,12),(0x3b63f7,3,35),(0xc6f37,3,43),(0x100b41,3,48),(2241,4,4),(4561,4,5),(4514,4,6),(5666,4,7),(4567,4,8),(4945,4,9),(4448,4,10),(5697,4,11),(5455,4,12),(2574,5,5),(5075,5,6),(5717,5,7),(5118,5,8),(5174,5,9),(5014,5,10),(4466,5,11),(5040,5,12),(2548,6,6),(5696,6,7),(5079,6,8),(5149,6,9),(5023,6,10),(4482,6,11),(5018,6,12),(1853,7,7),(5712,7,8),(4910,7,9),(5892,7,10),(4485,7,11),(4215,7,12),(2548,8,8),(5148,8,9),(5016,8,10),(4460,8,11),(5026,8,12),(2596,9,9),(4780,9,10),(4987,9,11),(5313,9,12),(2819,10,10),(4171,10,11),(4313,10,12),(2942,11,11),(5850,11,12),(2859,12,12),(0x2deb4,13,35),(0x100c86,17,35),(0x3231a,17,53),(0x7c20f,19,35),(0x31ae5,19,53),(0x62a62,20,34),(0x30caf,20,36),(0x55b5e,22,34),(0x62bab,22,36),(0x30c38,24,35),(83887,24,36),(0xcf9ad,25,35),(29551,25,44),(0x63206,25,49),(0x216f9,25,52),(47281,25,53),(0x185783,29,35),(0x1d1b86,29,36),(0x6b7b4,29,51),(0x1adcc,29,52),(0x86c15,29,53),(0x9dcda,29,54),(0x77a7d,29,55),(0x3fdcd,30,34),(0x61a10,31,49),(0x27a7d,32,34),(97495,32,53),(0xea882,33,34),(0x26bab,33,36),(6020,33,53),(0x2a1a84,34,36),(29929,34,40),(18398,34,41),(0x88c59,34,43),(0xdbfcb,34,44),(0x11081d,34,49),(75464,35,39),(0x31a0f8,35,45),(0x21782e,35,48),(0x1b8805,35,49),(0x11c4ee,35,56),(0x1effb5,36,44),(0x49214c,36,49),(0xbafc2,36,51),(0x2354f6,36,52),(0x31dddb,36,54),(34935,39,44),(18123,39,49),(13166,39,52),(0x129246,43,51),(0x5e811,44,44),(0x63f05,44,48),(0x209c27,44,49),(0xb0f20,44,54),(0xb5f3b,44,55),(0x332472,44,56),(0x84426,47,51),(0x79363,48,51),(0x3b1fe,48,52),(0x28666,48,53),(0x793c5,48,54),(0x21ba16,49,51),(0x11fefe,49,52),(0x2038cd,49,53),(0x10905c,49,56),(0x2cbc9,50,53),(0x210644,51,53),(0x608981,51,56),(64081,52,56),(0x3f98f,53,55),(0xc004d,54,55),(0x2a309,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(15,![36,-22,30,-40,6,-4,-4,-28,-4,-7,-25,25,36]),(2090,![8,11,-40,37,34,-2,-2,-29,-2,-5,2,-7,4]),(324,![24,3,27,-40,40,-16,-16,-28,-16,-18,2,6,3]),(207,![39,-28,-31,37,18,-10,-10,-29,-10,4,-36,39,40]),(449,![40,-10,35,-33,11,-21,-21,-6,-21,-21,12,23,-24]),(476,![2,-12,18,16,-16,-15,-15,40,-15,1,-13,-12,15])]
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
theorem conclusion : AffineWireTree.Solves t9121 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9121

namespace W113Vega13.C00.N9124
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9124.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x9c7ef7a4c0f56037bfc6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013602]⟩,⟨2,0x88503bca55c82d55b67e,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0xa376ff65d78beb2c2f76,0x1000010121100,[.raw 2 0x1ff775f 22 0x13102012a01290128012701261421461d141a01af11]⟩,⟨2,0x638ab65ea31e514d4084,0x110101000112,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,0x8527e6ae58cf9421743e,0x1000010111200,[.raw 2 0x1ff757f 8 0x131020133020904]⟩,⟨2,0x10a4cd8f688c3448e0546,0x1020010001110,[.raw 2 0x1ff7f57 27 0x1390232343231032a0228642332220a203c1d0a1c0a1914187d17]⟩,⟨2,0x31a7c61533c716559c34,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602012e02]⟩,⟨2,0x157c08cd10d84dbc3af2,0x110101000211,[.raw 2 0x35ddff5 8 0x133020131020904]⟩,⟨2,0x1bbc95c9a2e122b07416,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9124.length) := [(0x1d54bb08dadb5a7dd3fe,3,40),(0x130e3abc2fec1a319e50,3,41),(0xdaf1915e4b2cf4182670,11,21),(0xb3e9b168e7e34e9dc37c,11,26),(0xd9e1a66031760267842,13,53),(0xf826310ef2d6b2383350,13,57),(0x2b1db296dedf2851d24,14,19),(0x73dc177494cf62dcb674,14,46),(0x316770f9f666215ecf82,14,51),(0xfe31a25923b9c0144dc0,14,53),(0x1b3e2373f51b00bd2d91a,16,49),(0x166549abe264fd4ef2cac,17,34),(0x11ee987e6dae139c93944,17,35),(0x3ad61d9da4f2a5a57a0e,17,37),(0x280268e737bb4dc4fdd2,17,48),(0x106a3af8d383946b1996a,17,53),(0x7b141b8f4b2f3310e040,18,25),(0xa86f899518cb094bf860,18,29),(0x21aa09277ed294b5178e,18,40),(0x7e9b3598429836b5c61c,18,48),(0x1be92fcc2bb389e2db28,19,19),(0x114444354d24d9d72584,19,25),(0x52ec2a0e8e974373fa74,19,29),(0xb51156e49571e808013c,19,48),(0xa2042efb115e71453786,19,53),(0x8c92950e73e5e3857424,23,57),(0xee7fc4bb7051467ac028,24,35),(0x979841385f852bff6c8,24,39),(0x85127a96f8f04bc76fb8,24,53),(0x42dafcd4a443cd8d6ce8,24,57),(0x3288f2f21094b4ce8624,25,35),(0xb8cef76bbd0ea75dec0,25,42),(0x144bc78dda4d9b839f80c,25,43),(0x4d6b0bea82c85fa53cc4,25,44),(0xd743b02e7f433e2de4d4,25,53),(0x2d4bba14b7cc1c8196ba4,26,34),(0x510584725d913aaef7984,26,35),(0x22b5e40bb442c72e29d6,26,37),(0x348700120a9b923388c,26,42),(0x555664ffc6dcd06ed050,26,48),(0x17c95868251c9b120a952,26,49),(0xcd995d2b6c351501e8ce,26,57),(0x175894535a04a733bbbc,27,42),(0x1cd180050fd0230c8ee4,27,52),(0xbeec5655b77375822768,29,29),(0x8d8f2ce1d4d3d5909648,29,32),(0x305c494df9dabc76ce178,29,34),(0x27087d4e0d881335b8ed8,29,35),(0x1c64dcb05adfd23b103a,29,53),(0xe4fb2e97f4f1ab34bdd4,29,55),(0x65a44edd66e380df87d8,30,35),(0x21c726c042fcbafd98,31,42),(0xd607ef36a017999881cc,31,49),(0x44a03b3b307c43be47f4,32,34),(0xf4022e5a23c389465ad8,32,55),(0x27d2873c4bb064aabeaa,32,56),(0xc111ebc335af90616a6e,33,49),(0x821b0447e0995bfd6eb6,33,53),(0x804df36ff5127e7f2da,33,57),(0x2460912d1dd93f09f974,34,39),(0x1e1228dce71574968812,35,38),(0x2b9f82dd1f57e7d6c9a8,35,39),(0x60672ad8303b8d8c01e,35,41),(0xf104591993df682d764,39,49),(0x1b4ee47b1f52d9902eae,39,51),(0x8242109c4ca9a8dc608,39,54),(0xddcf61a05adb77756d1,40,44),(0x6db1c4ab2b737bdc272,40,45),(0x12d132fe09d873d53292,40,52),(0x141a703c2af44a6795a,40,54),(0x594955888d215bfa5ead,40,55),(0x6d18793bebd08509bbf,41,52),(0x29eac4bc2c2a2e5ae028,41,55),(0x52ee873cd9bbce3857c,41,57),(0x129e11814f98ca052ad,42,46),(0x3e8a0689e68d136e468e,42,56),(0x633c8af9ccd613545652,43,44),(0x8797b46d85f20f1a810,46,46),(0xb87236809c500302314b,48,53),(0x116ae15420df9acf9535f,48,54),(0x260c713d057ecc379569c,50,56),(0x4468f0ed0e40f02d37076,52,56),(0x3a44fe38bed9ea7842426,53,57)]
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
theorem conclusion : AffineWireTree.Solves t9124 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9124

namespace W113Vega13.C00.N9125
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9125.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x903d204e2bcaba8c53bbe,0x2100100111100,[.raw 2 0x37df55f 10 0x1390135013106012b02]⟩,⟨2,0x9afb23e0a8c88117cdb14,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013602]⟩,⟨2,0x2c066a1a27a6a4f6902c0,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020904013302]⟩,⟨2,0x45e0dcf5c7e9ffbda5dda,0x1010010001112,[.raw 2 0x1df7f57 10 0x1330131012c06013902]⟩,⟨2,0x9ebe4571a322f3f045286,0x1010010201110,[.raw 2 0x1df7f57 31 0x1a53705365a355a314630142b032a0a2414230a221c191c1601ff19013902]⟩,⟨2,0xbde90bed3658575831a36,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0xb26e1f15d33cc366832e0,0x1000010121100,[.raw 2 0x1ff775f 22 0x13102012a01290128012701261421461d141a01af11]⟩,⟨2,0x5dd2bbc11eb8094a355fc,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x5345177221f6d5d474394,0x110120001110,[.raw 2 0x35dff57 10 0x1380201390131012b06]⟩,⟨2,0x3ec25c5b13a4fa7688590,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12b0201390135013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9125.length) := [(0x203a60f66bdee1eb5677e,3,40),(0x25a822b2369111fc770b0,11,24),(0x1f7737e6f73198e38f57d2,13,53),(0x18b5c12ee8537388121f6a,13,55),(0x672f0935818e4bc602408,14,14),(0x9b28dd1a3043a909a55be,14,46),(0x7d3003c83fa341a48ba,14,53),(0x12ca7a81f53a555925cf6c,15,55),(0x1b4b647c719fe10f0bc7c,16,49),(0xe5ca09d8050240fb309c8,17,34),(0xbc05bc79857a6e14c3bd4,17,35),(0x39f375f0fc90cf3048,17,42),(0x10cef88a5b9d457d26baec,17,53),(0x21510f6809f08478df96a8,18,34),(0x105ba7fa1c24ef1ba0298c,18,48),(0xbd6034c9cb0d504f55db8,18,49),(0x4feee0983b2e326c39d04,19,53),(0x2777ed3644c03c0a0754,21,55),(0xca04e75accdc8e3fa4348,24,34),(0x1a044d3c25970a457b0260,24,35),(0x3aaff851eeeb58f032ea,24,39),(0xac574d46c91dee3011a4,24,42),(0xa4a5aaceb97731408e290,25,29),(0xc450bee69dcf0416838,25,32),(0x47c066fa98cfd397740f08,25,35),(0x3606354d5463e7711202b2,25,43),(0xf12881c846e6d3830ab20,25,50),(0x564c4d9ac371fbf1c9c86,25,52),(0x20e2c26038eae1b6b9c044,26,34),(0xf76def7bfa2a1a7695b1a,26,37),(0x1cbe58adcbb3102f3858c,26,48),(0x3464977a961cb923bddbe0,26,49),(0x15d7a66828ab48a7211bc2,26,53),(0xa15fa43cc79330829b88,27,42),(0x781bb88acc98ea92ea844,29,29),(0x9ecd6bf540c2595039600,29,34),(0x21cb431cc8d2e3e639c1e8,29,35),(0x11fac0e867e97cafebe,29,41),(0x99e6ef87c1fceaffc2fe6,29,44),(0x19594808ccfa6c417cabc2,29,48),(0x26eefe1b311953a97caca6,31,49),(0xe86602d26aeaf1dc05af8,32,44),(0x4a4026bf7cfbf25300896,32,55),(0xacd77a4ffbe86048e0c14,33,34),(0x1bf03fbd25ef859322bb90,33,35),(0xb7f02236e489c198a60e4,33,44),(0x1cae586cd842e235e43aa,33,49),(0xb0bbe14093079118bc3ea,33,53),(0x29859a072ae125f4d96356,34,56),(0x3a2c7dc7c5cc0b888f4f72,35,54),(0xf952c317ac6f1d5359188,36,52),(0x158bfe6ccb0c787fbbb9e,38,55),(0x23844b287d4c856a19fad,39,49),(0xce82870b2570c253007,39,51),(0x13f5c444fe2ac64a46a4a,39,57),(0xe07a52450e3443011f67,40,45),(0xe8edd0d5d22237a678c8,40,49),(0x2470565cfa95c469c802c,40,52),(0xb767bcbfc33128c96f68,40,54),(0x17443e109927a5d61defc,40,55),(0x4d09f941240241e926ce,40,57),(0x2db65cefd3d3d2bef8fe8,42,56),(0x7b232dc83540a8db77b30,43,52),(0x3ac2a92424e86f0b22ca1b,43,54),(0x65503b73fb1c733d7d7ae4,43,55),(0xc90ab0b43212ff282779,44,44),(0x2cb2bf3c5860211cf5d98c,44,45),(0xc0cd962892cd676c8c0ba,44,49),(0x2fa082e7ce0d17adfc83bd,44,50),(0x3e28cb0c06d3098d1e0d12,44,52),(0x8bb963272420968db797f,46,50),(0xd89229eb22cc2ef031c2a,46,52),(0x108171dc07573b3eb10c5d,47,51),(0x49ccc390f34dd10c1693e0,47,52),(0x4d30c48ba5c311883e4556,47,53),(0x247f875e063e52db5fdefc,48,54),(0x236c49c84040d901654954,48,55),(0x4f9bcef76e82b6ab90bbe,49,56),(0x2e068c7963c2ec2b2edb82,50,55),(0xbd7e70bde1e97890ffa5c,50,56),(0xc30984c56c557d7fa3a86,53,53),(0x59993e4e1838295207e3ec,55,55)]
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
theorem conclusion : AffineWireTree.Solves t9125 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9125

namespace W113Vega13.C00.N9127
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9127.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xb707c3d2f1cef023501a2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13902012e020904]⟩,⟨2,0x54798d4f35e8ef6d31aa8,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020904013302]⟩,⟨2,0x40734d71eceaaa3a67d66,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13902012b020b04]⟩,⟨2,0xcb6a35a7030107c59e528,0x1000010121100,[.raw 2 0x1ff775f 22 0x13102012a01290128012701261421461d141a01af11]⟩,⟨2,0x109e1e75533cd22989bd86,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x57c9b4712bb12c465f88e,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013902]⟩,⟨2,0x8aa67ed6d39011f29fdc8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013602]⟩,⟨2,0x7e54fba3ffd2829976118,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e020139020904]⟩,⟨2,0x3dcdea55b76c49944159e,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x763fc8f14dd29a511bcc,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xa052a9347b73e35b24262,0x2100100111100,[.raw 2 0x37df55f 8 0x139020b04012b02]⟩,⟨2,0x31b91e11da677452ab36a,0x110110201110,[.raw 2 0x35d7f57 21 0x5370a22021f021e021d021802100a0b0f11013802]⟩,⟨2,0x6167f993a5811bf383e50,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020304013802]⟩,⟨2,0x630a14433baeffecc94f0,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020139020b04]⟩,⟨2,0x26de1c9ec69dd49899be2,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602012e02]⟩,⟨2,0x55d8ea2c0d9671712de08,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13802012f020304]⟩,⟨2,0x6c900772497c614b11650,0x10110201110,[.raw 2 0x3dd7f57 21 0xa370a24011d011b0118011401120a0f0138020b04]⟩,⟨2,0xa733ec195d1fbd3092536,0x20010101110,[.raw 2 0x3ff7757 33 0x13702193964383234643219316430022a03283224461d1e180a0e01c80b01e11b]⟩,⟨2,0x1b7d4daad02b8916eb678,0x1100010121100,[.raw 2 0x17f775f 21 0x131020b04053905370534052b061d021902180a0f]⟩,⟨2,0x13b4724df979557f4aa04,0x1121101010001,[.raw 2 0x175ddfd 33 0x193964383234643219316430022a03283224461d1e180a0e01c80b01e11b013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9127.length) := [(0xc874e07e6feae1522587a,3,40),(0x72f1c37e87a3f3d96f62c,9,39),(0x2605f44e1af1a71479be64,11,17),(0x30a545e14ed758527a4298,11,18),(0x34099fc8a1d01221cbfa98,11,19),(0x5116395ea446aae0c71d0,11,42),(0x1dbe1b8e8edfc17c00deda,13,44),(0x1f7a3b5ebce242b89a9426,13,53),(0x2886c11b930697575d8252,13,55),(0x1ca1bac795dfb737091650,14,46),(0x11fee0c4041786d1b59c34,15,44),(0x2cd7f4e2a270d958d151c,15,53),(0x21721af8ad285081d41e46,16,49),(0x1378353476a37ec14a3ba8,17,53),(0x8de783adce33d7ef7a8bc,18,32),(0x258e771662dd173da70b4,18,34),(0x127e89bc2b7ef385645808,18,49),(0x1c2eac5fbfd34d9ca49858,19,29),(0x190e00961f514ecba2bf96,19,49),(0x1899340d77572c18eddc02,19,53),(0x1228745969750395f64062,20,55),(0x1b771c33b0f039139965fe,21,44),(0x7c18c263630bf2917a690,22,49),(0xe4d983b16d3b6ae9965c8,23,55),(0x6ed5e138d1276e5d73f118,24,34),(0x19f2b80f63b09b31f4f50,24,39),(0x261656d52c7f431e42cc8,24,55),(0x12f155cf61d0fbd1353774,24,57),(0xc09c6371af109ffaa78c,25,38),(0x17bbd8c967eb48c3f1ebd4,25,44),(0x5dc9554cd3542dcac2a090,25,56),(0x2b8955711e0c1590815650,26,34),(0xcbd5cb00edff7f21e9ec,26,44),(0x2861f5766080e4939a4e7c,26,49),(0x68305c3435796fe26e756,26,53),(0x11e26a73a845085476e80,27,42),(0x20b7aaf136cce5e5f731c,29,32),(0x26818c06103090d81096,29,40),(0x1722e3c58d2508709f870,29,41),(0x243f9a46d74f5e17613362,29,48),(0x17ecf66b916076dcca0fb6,29,54),(0x3adabb8e56b5e5ee21cd4e,30,55),(0x10ce8674dbb41220e0fd16,31,44),(0x8f350d38bca8951492824,31,46),(0x54369d640989d9e6d1576,31,50),(0x121257f2e5a1b5c09025ba,31,52),(0xcc91b0610e8f5d69d2b70,32,48),(0x85a98d9b378871dcd866a,32,53),(0x18a8a1fc42b456dcdb016c,33,34),(0x1839360fae07b5e1ba7f5a,33,44),(0x53d7b916623efc5d97ebe,33,48),(0x1d7413173d902f0e1c60c6,33,49),(0x73c9625fe2d9ec492b0a6,33,55),(0x20c2ef5fd0cd2f9d8b69e,36,38),(0x19a86a17bf450e991220b,38,44),(0x8072061ff4671b0858bf,38,55),(0x2bcb32f9bc0df86744992,39,46),(0x329e750484c6001740667,39,49),(0x5aff0ac6ae41304375957,39,56),(0x50740c5cebdaa511c468,40,44),(0x3aaba7f08c0f2a00ba038,40,45),(0x268a4640376e3f3b86b8,40,49),(0x9a377800eb2a94161e86,40,52),(0xf1b4fada3de0bf1e9515,40,55),(0x31db1fb4753a5818740ee,40,56),(0x38d7e62dc0b62dec28450,40,57),(0x262cd961ae92892bd4dea,41,52),(0x64d777b690f9abede9c3f,41,55),(0x1d0a75b51f11214b5bc18,41,56),(0xb3213c87475e0f18c1a6,42,47),(0x33f5ab3493f935dc9df96f,47,52),(0x11909e9506114c1eca8f85,48,56)]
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
theorem conclusion : AffineWireTree.Solves t9127 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9127

namespace W113Vega13.C00.N9128
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9128.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xfa811aae9e7f05e55caf0,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x652a8f0afd141e2d963e4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013602]⟩,⟨2,0x5179d45eac7467e2b5496,0x1000120111100,[.raw 2 0x1fdf55f 26 0x18231012a01d22414210a193e180a170a100a0f029d13013902]⟩,⟨2,0x1f6bdb7cefc0cb9a77ff2,0x1000102111100,[.raw 2 0x1fdf55f 10 0x1360133013106013902]⟩,⟨2,0x259ec96d242c5ecaf093c,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020904013302]⟩,⟨2,0x6a9b293e4c7b48a80d5e0,0x110101000211,[.raw 2 0x35ddff5 8 0x133020131020904]⟩,⟨2,0x3719eea488e7901f65bd6,0x1001010121100,[.raw 2 0x1f7775f 23 0x1310209040a39053805350a311e240a230221081d1411]⟩,⟨2,0xddd907f69bcfe43f80c9c,0x1000010121100,[.raw 2 0x1ff775f 22 0x13102012a01290128012701261421461d141a01af11]⟩,⟨2,0x4a1bcba10fba4c53eae52,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602012e02]⟩,⟨2,0x1a3d96d8604e6f40a3e6a,0x2000010111100,[.raw 2 0x3ff755f 31 0x131024b39643801af35192c4b2b042a01276424321d0a1b0a182812029319]⟩,⟨2,0x21fc20f2347d05eaa8db8,0x121011000011,[.raw 2 0x3775ff5 29 0x139021e380a3714350f320a310f2c28240a220e20061d0818020f2819]⟩,⟨2,0x5afa228ee719af56469b2,0x110101020011,[.raw 2 0x35ddff5 23 0xa39053805350a311e240a230221081d14110131020904]⟩,⟨2,0xb9f1fedab66bf19087c6,0x111021000011,[.raw 2 0x357dff5 26 0x13902018231012a01d22414210a193e180a170a100a0f029d13]⟩,⟨2,0xb7ec49151f7e148027602,0x111012000011,[.raw 2 0x3577ff5 10 0x1390201360133013106]⟩,⟨2,0x35d5a460005e60ae137b8,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x92785e117835ee167cc04,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020304013802]⟩,⟨2,0x2431d28ea6d287fbcb3d2,0x10110201110,[.raw 2 0x3dd7f57 21 0xa370a24011d011b0118011401120a0f0138020b04]⟩,⟨2,0x12766b3550c7b32564644,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13802012f020304]⟩,⟨2,0x869e98452b15083861fc,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x1380205370a22021f021e021d021802100a0b0f11]⟩,⟨2,0xbbf95b92b3023aa1541de,0x20010101110,[.raw 2 0x3ff7757 34 0x1370201af384b34019632019630022a032864245a1d32180a0f0a0e02ac0b02c519]⟩,⟨2,0x54e2bc0ede324ab833d7c,0x1120010001110,[.raw 2 0x17f7f57 44 0x13901350131060d8b380af83703f43401c8320e2a1f2808cc240196226e2005da1d141c6e1b03a4180cc01b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9128.length) := [(0xeade1f94c33b685b09638,3,40),(0x53522a141f5f772d9ef64,11,19),(0x496f3126b0d5eaf37de2c,13,44),(0x2a189a418fec0f1e0799a6,13,53),(0xaae8e3895d23d790ccd5a,13,56),(0x3715079a34b96baeaa4ec,14,25),(0x9533e777d271dd41ad95e,14,46),(0x26daacb7d9a4c4ffd3d12,14,57),(0x2a118f959d7692919e9ec,15,53),(0xefcbe892ce2a526c51fce,15,55),(0xf57d97ec2e1afdd34da46,16,49),(0xba51d8adf0f366ce7c054,17,56),(0x115a50e1ec478d430634f0,18,32),(0x50a9ee7105fed00148294,18,48),(0x5e4a664eceec3ccea88f8,18,49),(0x21db5b11478892589a20e4,19,35),(0x111dd684e851c527a8628,19,49),(0x30f8d8a428cbb73a006f9a,19,53),(0x21d165d3c80cc96dd19f56,19,56),(0x4029d43843ede16bd69e0e,22,49),(0x6ef8e0859e13a6aa14958,24,24),(0x106a77a03d731cfe4fbf8,24,39),(0x513741a8c8b64ec0c37e,24,40),(0x29d33193236981778f810,24,42),(0xb8a1c3b788d1232cb139e,24,56),(0x7c36a39a377d32c2a4714,25,29),(0x8dfd7f30a37f20e11182c,25,44),(0x2258df145a69eb047b439c,25,57),(0x2cbce634ca312f3d0fbe34,26,34),(0x1f53f96ad70ffedc1f1f8c,26,35),(0x24c60961381bac39323366,26,49),(0x113af294f4d6ad0b76d66,26,55),(0x391b1288ec4388348ab0,27,42),(0xe8add6eb6a0e6814f15b0,27,55),(0x559c841cd649440377624,27,57),(0x47b05ae886333c09410fc,28,29),(0x4fa06b073def0de140794,29,29),(0x1aabf7a11c849021ce7ae,29,41),(0x3268aac0933558be7c3e0,30,34),(0x1c4cf43c8aa68253849798,30,55),(0x859960c87d74bdd8fe72,31,42),(0x11d4864f681582317e5a08,31,46),(0x1e498e637562cef3af0cf0,31,50),(0xbb4c910960b53763ee784,31,52),(0x81c0b83308a465828b4ee,31,55),(0x528332027768a8d6c4e64,33,34),(0x12622671e9f6537493a4cc,33,48),(0xfbf565b7ea2c3902aa422,33,49),(0x35fe45f341954162352392,33,53),(0xbd2f2888c34c778142b8e,33,55),(0x146860adb985f9f59dd730,33,56),(0xbfa2eb14f11cfe534a2,34,38),(0x27d1b31c5cc2dab314890,34,39),(0x57db04ebbed79bbf2be84,36,38),(0x46c464b93271203e48262,36,40),(0x3b9f2bc0f0b2cb127f899,38,53),(0x22dd69040fdc898e562e5,38,55),(0x3f17de0e5b31126628fc1,39,49),(0x2a33eafdedcfab5f559dd,39,56),(0x18647da33f7d107df6aad,39,57),(0x319d736cc13b80fb64b36,40,45),(0x1e639793014ded153a8ce,40,55),(0x226d1b382ee3e7a11067a,41,52),(0x10fb365ddeb6f0f88b816,41,53),(0x5d7d7d537ad563a67e30f,41,55),(0x93d4a185ed463b6c03960,41,56),(0x1055efa492e0d8edfd7d5,42,52),(0x4d12687d9527b0a96416b,42,53),(0x6d2ebffd892723a2e0a90,42,57),(0x15c48135dfe104ed265c84,44,44)]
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
theorem conclusion : AffineWireTree.Solves t9128 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9128

namespace W113Vega13.C00.N9132
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9132.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,53483,0x110101000112,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,0x2b42c,0x1001010121100,[.raw 2 0x1f7775f 21 0x1310209040538053014240a230221061d0219140f]⟩,⟨2,0x66abc,0x110020000111,[.raw 2 0x35fffd5 25 0x138020f35143001270a24021e041d08190c1806171e033215]⟩,⟨2,0x4994f,0x110101020011,[.raw 2 0x35ddff5 21 0x538053014240a230221061d0219140f0131020904]⟩,⟨2,47389,0x110120001110,[.raw 2 0x35dff57 26 0x137024b367d354b313230032a012801260a2146191e1202ac15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9132.length) := [(890,0,0),(1835,0,1),(1702,0,2),(1747,0,3),(1662,0,4),(1797,0,5),(1838,0,6),(1780,0,7),(1825,0,8),(1781,0,9),(1808,0,10),(1765,0,11),(1773,0,12),(963,1,1),(1846,1,2),(1761,1,3),(1964,1,4),(1577,1,5),(1496,1,6),(1697,1,7),(1579,1,8),(1738,1,9),(1632,1,10),(2083,1,11),(1792,1,12),(0x875fdc,1,35),(0x2e4d70,1,36),(911,2,2),(1808,2,3),(1793,2,4),(1710,2,5),(1687,2,6),(1754,2,7),(1669,2,8),(1784,2,9),(1719,2,10),(1941,2,11),(1804,2,12),(883,3,3),(1811,3,4),(1750,3,5),(1735,3,6),(1743,3,7),(1757,3,8),(1765,3,9),(1747,3,10),(1805,3,11),(1765,3,12),(816,4,4),(1724,4,5),(1711,4,6),(1764,4,7),(1755,4,8),(1808,4,9),(1767,4,10),(2016,4,11),(1837,4,12),(947,5,5),(1936,5,6),(1814,5,7),(1912,5,8),(1761,5,9),(1832,5,10),(1454,5,11),(1726,5,12),(993,6,6),(1833,6,7),(1936,6,8),(1764,6,9),(1874,6,10),(1321,6,11),(1696,6,12),(890,7,7),(1842,7,8),(1759,7,9),(1793,7,10),(1655,7,11),(1740,7,12),(919,8,8),(1784,8,9),(1811,8,10),(1411,8,11),(1740,8,12),(882,9,9),(1755,9,10),(1747,9,11),(1759,9,12),(907,10,10),(1555,10,11),(1714,10,12),(1200,11,11),(1854,11,12),(0x38292,11,54),(894,12,12),(7465,16,39),(0x8851d,17,36),(2361,17,39),(0x6d208,17,43),(29077,17,48),(0x1cc5f,17,49),(20370,17,53),(0x5462b,17,56),(81066,18,29),(37585,18,32),(0x1f2258,18,35),(0x390ec,18,44),(42929,18,48),(70956,18,49),(0x39d9e,18,54),(767,19,29),(24423,19,32),(0x934b6,19,35),(0x21420,19,43),(10926,20,25),(25002,20,39),(0x3c428,20,48),(0x531ed,20,53),(68117,22,48),(8510,24,39),(0x5485b,25,32),(0xc27f8,25,43),(0x44fd3,25,44),(0x22f0b,25,51),(72005,29,29),(0x3923f,29,34),(0x9a34d,29,35),(0x8f9e8,29,36),(0x7fcc0,29,44),(0x2c98d,29,48),(0xbcacc,29,51),(0x1b2a9,29,54),(0x28c6e,29,56),(0x9500d,32,34),(0x1b886,32,36),(11478,32,39),(0x6174d,32,48),(0x7620e,32,53),(32567,33,39),(0x80c48,33,48),(0x261a40,34,48),(0xe4436,34,51),(0x1c03c,34,52),(0x115d35,34,56),(0x194b7e,35,35),(0x375e90,35,44),(0x50b5b4,35,51),(0x2326d2,35,55),(0x463bef,35,56),(0x429dee,36,44),(0x59092,36,49),(1074,39,47),(37678,39,49),(3341,39,50),(25197,39,51),(1627,39,52),(70755,39,54),(9621,39,55),(96761,43,44),(0x110e6b,44,44),(0x18dda2,44,48),(0x1655d7,44,53),(0x1e0660,44,56),(86549,48,48),(0x285dcd,48,51),(0x3c77e,48,52),(0x164b03,49,49),(0xdfc01,49,52),(0xf696a,49,53),(0x8c964,49,54),(0x1c43ec,51,55),(0x157bfd,51,56),(0x4285d,52,55),(0x1cc91,53,54),(0x9e823,54,55),(0x85420,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2456,![5,-22,-11,-3,-8,17,24,6,17,0,10,-40,-6]),(56870,![1,4,-1,4,0,-1,3,0,-1,-1,-1,-1,-1])]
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
theorem conclusion : AffineWireTree.Solves t9132 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9132

namespace W113Vega13.C00.N9136
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9136.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x29a927c3044e2323931d851e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,0x2557a3bf70a7856ac95c7298,0x110120001110,[.raw 2 0x35dff57 26 0x137024b36643532334b311930012a042850190a12141102ac15]⟩,⟨2,0x12483c0f251ccb048980e25c,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0xca0c441ef82fc51a00a5a8c,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020904013302]⟩,⟨2,0x110d5aedc21d40b38a8bb522,0x1000010121100,[.raw 2 0x1ff775f 22 0x13102012a01290128012701261421461d141a01af11]⟩,⟨2,0x21f1c0b979b7866915e3b4da,0x10010001112,[.raw 2 0x3df7f57 27 0x13b0223361435053005251e24082002181a130c120211280b5517]⟩,⟨2,0x142e7a839565ec417c290140,0x1120010001110,[.raw 2 0x17f7f57 29 0x13a020f3b32381e3623350f330f2b282450220e20141d021c04154619]⟩,⟨2,0x8efabab01c8d43aceb00a4e,0x1000010111200,[.raw 2 0x1ff757f 8 0x131020133020904]⟩,⟨2,0xddc33c37a45377d1fdf895e,0x1110020001110,[.raw 2 0x15fff57 30 0x13a027d3b04bf35082a022703f4241e1e01821d0182181e173212058a15]⟩,⟨2,0x172505745b96146634aba80a,0x1021010101100,[.raw 2 0x1f7775f 27 0x13801370136022308053905330531053014240a23081d02191411]⟩,⟨2,0x1a96542f731af1b96385e14,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x17937b168ee3345478413c78,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b02053a0534053114220420041d02180f0f]⟩,⟨2,0x1e0c99913fba55b1bf97f70,0x1001021110001,[.raw 2 0x1f7d5fd 26 0x4b36643532334b311930012a042850190a12141102ac15013702]⟩,⟨2,0xd5df2a8ecf11d03ca619534,0x110101020011,[.raw 2 0x35ddff5 23 0x53905330531053014240a23081d021914110131020904]⟩,⟨2,0x8f93c2804c6b60a382ef5fc,0x1021001110001,[.raw 2 0x1f7d5fd 25 0x53b0a380f3605300a241e230220041d021902130f15013702]⟩,⟨2,0x154eeb144cb5573d61d04f16,0x120100111100,[.raw 2 0x37df55f 19 0x53a0534053114220420041d02180f0f012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9136.length) := [(0x3f42727a11848686aa6decc6,14,58),(0x17d600256adbd0fd9f39bef4,15,34),(0x3d5ee4e5ed320e6f2dccf502,16,55),(0x18243701d6a29e755c99f184,16,58),(0x4f324a2132ff4e27be99df9c,17,34),(0x1d9a25c2024a3871a48ac28,17,39),(0x1e870cf4b185f4b12d5e948,17,41),(0x2b42d263db927fc3ad0b5a2e,17,58),(0x65572d5c31fd67b84d07a55c,18,48),(0x2c47f1ffc0345b08dbf0ad22,18,54),(0x24fd9d1ad35fff72fa5ced90,19,29),(0x3d49d76d8689bbbc371d70,19,35),(0x77cd8567446d96b424037f2,19,39),(0x143ca474969f8b60b0486642,20,47),(0x4b95bc7b67166ea4df90384e,20,49),(0x1aa51c160a1f7f178ed58438,21,25),(0x8b2bf0d664174f03ea3daf4,22,53),(0xc1520aea3ab1dd5e9df8420,24,36),(0x19eb8b81d10450d01436c5f0,24,54),(0x14105c7b03c4a0ea414c23a0,25,25),(0x16b58cc9610c96cd53f15dfa,25,51),(0x61d7b8d5a1fd5704de19fc52,25,54),(0xde913591c84b8a20655c84a,25,56),(0x6048600809682780a5adbff4,26,34),(0x11f18e268451d8eb7f9a6da08,26,35),(0x54d5e1c25a08213b4e2b2420,26,36),(0x934a75f732950b5727d7388,26,47),(0x4d0d73666efbfb4d410fa838,26,49),(0x1de9e76c5a58bcf1321a0a4c,26,54),(0x2e93ff1b3681b31ef758832,26,58),(0x1644e64f0b901f7170c61308,27,34),(0x37362e49840f09e9561a08b2,27,54),(0x1cd9daf8e3001c60620555dc,27,59),(0x11d73c2e6adea602bd2a21ac,28,34),(0x2154f9aaef85b03d2d0d2532,28,53),(0x115fae5ba85552a1f4759304,29,29),(0x672e693ca8c460b86fc3dd0,29,32),(0x56214aede286e962c7cb3608,29,35),(0x32c1d79c45a8dcd1821f214,29,41),(0x9215c2ad18187ef659edac,29,42),(0x10b93bd5764633b80c7516f8,30,32),(0x1ad51dd98a0b70d918975688,31,34),(0x302f5201b3b2280f58cc934c,31,54),(0xa045340fda7307117acf2362,31,59),(0x1ab25ae1f37831190e1497b8,32,32),(0x3eb215b52904aa9f11e27e8c,32,35),(0x23a36387216c20f851da7c18,32,53),(0x4afaf87c2e46b0f1ab014a0a,32,55),(0xcd4551cbb43a2b6d7e6521c,33,34),(0x1627f9ff9e3965cfcd363758,33,35),(0x90dd1ff75674ceae31ac400,33,36),(0x71f4735df949462506738c,33,47),(0x9bc44389b01c96fc0a293b4,33,49),(0x3c75ba5cc5a2aabee3460a86,33,58),(0x4cc3e7641955e908d03507e,34,38),(0xe9d68d95accaa1e9d5e286c,34,40),(0xc890e58f3c6ec3c6d93e660,34,41),(0x914711a3b475292662274a2,34,42),(0x209df4bfd6c0a7717bbe2,35,41),(0x11182f234ec54bad42091e22,38,59),(0x68278c2e99aad8fee41cd4,39,39),(0xa7c8fe8a0c48323794b4595,39,53),(0x11d1f021da52279d39a66998,39,54),(0x44ef9bb90393c2a20dcc000,39,56),(0x115e22f5b6c9a4afa936b6d,40,52),(0x10df4fc122072ea605d8bf13,40,56),(0xc79f93ed1fe2076de323a85,40,59),(0x1b36c39bd160298b978f708,41,56),(0xa19abb33f067371126d1eba,41,59),(0x8318d92853068395d9fc96f,42,55),(0x23f70accf2305165feaf03a,42,58),(0xc4c6f00d443021f80a6c21,42,59),(0x6eb3dcff6082e39625d9b0d5,44,54),(0x9d80eac72cebbdd707709321,47,51),(0x2028d0e94702292372e6919a,52,55),(0x5d39b6026514c12cfb6a49bc,53,56)]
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
theorem conclusion : AffineWireTree.Solves t9136 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9136

namespace W113Vega13.C00.N9137
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9137.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3d1c3,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902013802]⟩,⟨2,0x5b4a3,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,21460,0x1001010121100,[.raw 2 0x1f7775f 23 0x131020904053905330531053014240a23081d02191411]⟩,⟨2,3741,0x1001021110001,[.raw 2 0x1f7d5fd 26 0x4b36643532334b311930012a042850190a12141102ac15013702]⟩,⟨2,31997,0x110120001110,[.raw 2 0x35dff57 26 0x137024b36643532334b311930012a042850190a12141102ac15]⟩,⟨2,0x3996b,0x110101020011,[.raw 2 0x35ddff5 23 0x53905330531053014240a23081d021914110131020904]⟩,⟨2,15057,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b02053a0534053114220420041d02180f0f]⟩,⟨2,67633,0x1110020001110,[.raw 2 0x15fff57 19 0x13a020a350a24011d011b0118011401120a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9137.length) := [(2618,0,0),(3489,0,1),(3515,0,2),(3400,0,3),(5032,0,4),(3509,0,5),(3657,0,6),(3553,0,7),(3613,0,8),(3506,0,9),(3589,0,10),(3439,0,11),(3228,0,12),(1915,1,1),(4018,1,2),(3971,1,3),(3397,1,4),(4139,1,5),(4110,1,6),(4166,1,7),(4125,1,8),(4021,1,9),(3922,1,10),(3692,1,11),(3683,1,12),(71914,1,29),(0x27cbdc,1,36),(0x1cdde1,1,54),(0x537c0,1,58),(1982,2,2),(4015,2,3),(3625,2,4),(3902,2,5),(3829,2,6),(3886,2,7),(3839,2,8),(3923,2,9),(3944,2,10),(4094,2,11),(4199,2,12),(2011,3,3),(3436,3,4),(4033,3,5),(3978,3,6),(4035,3,7),(3978,3,8),(3976,3,9),(3961,3,10),(3963,3,11),(4012,3,12),(0x33e9be,3,35),(0x14a302,3,36),(0x1d8d8,3,48),(0xef7d6,3,58),(2342,4,4),(3722,4,5),(3894,4,6),(3815,4,7),(3842,4,8),(3583,4,9),(3613,4,10),(3203,4,11),(2902,4,12),(1894,5,5),(3732,5,6),(3724,5,7),(3776,5,8),(3919,5,9),(3975,5,10),(4315,5,11),(4448,5,12),(1844,6,6),(3620,6,7),(3728,6,8),(3900,6,9),(3943,6,10),(4295,6,11),(4423,6,12),(1824,7,7),(3686,7,8),(3917,7,9),(3964,7,10),(4392,7,11),(4587,7,12),(1852,8,8),(3909,8,9),(3942,8,10),(4251,8,11),(4426,8,12),(1993,9,9),(3943,9,10),(4056,9,11),(4156,9,12),(0x507df,9,36),(0x341af,9,54),(0x300008,9,58),(0x14d18c,9,59),(1961,10,10),(3906,10,11),(3907,10,12),(1705,11,11),(3321,11,12),(0x3869c0,11,35),(1623,12,12),(67980,17,54),(0x163f54,19,35),(17620,19,54),(37640,19,58),(0x5f779,20,59),(74301,22,36),(4642,24,39),(0x22dcc,24,54),(0x494aa,24,59),(0x120e0f,25,35),(0x2d1fd,29,29),(0xbf480,29,34),(0x1bbb21,29,35),(398,29,39),(53924,29,44),(0x1db549,29,51),(0x21146,29,56),(64540,29,58),(0x10b927,30,35),(0x69657,32,34),(0x205c61,34,35),(17919,34,39),(0x756fb,34,43),(0x32d9eb,34,44),(0x92855,34,48),(0x1d5012,34,52),(0x6e21a,34,53),(0x11ffde,34,54),(0x16c6c7,35,45),(0xd2488,35,48),(0x446eed,35,49),(0x4413a,35,53),(0x3050af,35,55),(0x10e720,35,56),(0x1f7cec,36,44),(0xf4a18,36,51),(0x2af358,36,55),(0x30108,36,56),(13,39,39),(21127,39,44),(16905,39,49),(24702,39,53),(36457,39,54),(25216,39,55),(1589,39,56),(0x1f0a09,43,51),(0xdca8f,44,44),(0xf0e6e,44,48),(0x3a2fa1,44,53),(0x288448,44,58),(0x87a35,47,51),(0xdae5f,47,56),(0xe35c0,48,52),(48618,48,55),(0x228335,48,56),(0x12726a,49,52),(0x248c07,51,53),(0x19d972,51,54),(0x53d2cd,51,58),(0xf493a,51,59),(0x5df1a,52,53),(42692,52,59),(0x136c04,53,54),(0x24702b,53,56),(0xe10e9,54,56),(0xfdab0,55,56),(0x4759b,55,59),(0x793d0,56,58),(0xf88ef,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1198,![10,15,-10,0,27,-22,-23,-28,-22,-7,1,32,40])]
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
theorem conclusion : AffineWireTree.Solves t9137 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9137

namespace W113Vega13.C00.N9138
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9138.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x599b2,0x1010010001112,[.raw 2 0x1df7f57 12 0x1330131012c06013a020b04]⟩,⟨2,0x2877e,0x110101020011,[.raw 2 0x35ddff5 23 0x53905330531053014240a23081d021914110131020904]⟩,⟨2,0x19e4d,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,34779,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020904013302]⟩,⟨2,93683,0x1001010121100,[.raw 2 0x1f7775f 23 0x131020904053905330531053014240a23081d02191411]⟩,⟨2,51153,0x100120111100,[.raw 2 0x37df55f 12 0x13a01370131020b08012b02]⟩,⟨2,0x1edca,0x110210001110,[.raw 2 0x35f7f57 29 0x13702233a19381e360a330a310a301e240a23041902160c1302124619]⟩,⟨2,55128,0x110120001110,[.raw 2 0x35dff57 26 0x137024b367d354b313230032a012801260a2146191e1202ac15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9138.length) := [(7620,0,0),(16201,0,1),(16397,0,2),(16076,0,3),(15277,0,4),(15972,0,5),(16394,0,6),(16292,0,7),(16137,0,8),(16042,0,9),(16345,0,10),(15741,0,11),(16331,0,12),(6800,1,1),(15518,1,2),(16015,1,3),(15276,1,4),(15894,1,5),(15291,1,6),(16755,1,7),(17355,1,8),(17099,1,9),(15860,1,10),(15356,1,11),(15356,1,12),(0x1b1e51,1,35),(0x22f97a,1,47),(0x1a1c9,1,51),(0x229bf9,1,54),(7368,2,2),(16703,2,3),(16342,2,4),(17077,2,5),(15466,2,6),(15853,2,7),(15903,2,8),(15897,2,9),(15852,2,10),(16338,2,11),(14564,2,12),(7627,3,3),(15997,3,4),(14993,3,5),(16089,3,6),(15916,3,7),(16053,3,8),(16118,3,9),(15853,3,10),(15705,3,11),(16859,3,12),(0xdcbf9,3,47),(0x3c6b32,3,48),(0x2ec48e,3,54),(7385,4,4),(15883,4,5),(15921,4,6),(16689,4,7),(16776,4,8),(16685,4,9),(16128,4,10),(15842,4,11),(16362,4,12),(7271,5,5),(16375,5,6),(16010,5,7),(16180,5,8),(16092,5,9),(16053,5,10),(15238,5,11),(17152,5,12),(7357,6,6),(16051,6,7),(16407,6,8),(16768,6,9),(14981,6,10),(17349,6,11),(15974,6,12),(7741,7,7),(15356,7,8),(15430,7,9),(15859,7,10),(16263,7,11),(15929,7,12),(7470,8,8),(15085,8,9),(16072,8,10),(16131,8,11),(15874,8,12),(7468,9,9),(16493,9,10),(15499,9,11),(15541,9,12),(0x13b634,9,36),(7502,10,10),(17286,10,11),(16440,10,12),(6733,11,11),(15472,11,12),(0xea152,11,29),(6980,12,12),(12618,14,39),(0x73f9b,16,35),(7589,16,39),(0x8e49a,17,36),(0x31c17,17,43),(0x1aef3,17,44),(0x42ba8,17,48),(0x53101,17,49),(76996,17,54),(0x71d6f,18,35),(62132,18,49),(43084,19,35),(0x1d12e,20,35),(21730,23,35),(0x6d1b6,24,35),(35687,24,39),(0xeabb1,24,49),(47632,25,29),(4951,25,39),(0xa89ab,29,34),(0x25a38d,29,35),(0x58b89,29,54),(0x1e9e7f,29,55),(0xefe7c,30,35),(0xe648e,31,35),(5623,31,39),(2087,32,39),(0x19842,32,53),(0x232d8,33,54),(0x8f3fa,34,49),(58180,34,53),(0x270b8,34,58),(0xb6d6c,35,45),(0x233008,35,58),(0x2e0668,36,55),(0x1244fd,36,56),(0x63ed2,36,58),(1836,39,39),(4284,39,45),(0x1f909,39,49),(19967,39,53),(63466,39,54),(57245,39,55),(0x21ead,39,57),(79578,43,51),(0x4a403,43,57),(0x26906,44,46),(0x66a55,44,49),(0x91d57,44,52),(0x13db12,44,53),(0x7368d,44,55),(0x1e1030,44,57),(0x7270a,46,51),(0x47e5d,48,52),(0x8f88a,48,55),(0x79b63,48,57),(0x1e7356,48,58),(0x14c36a,49,49),(0x90580,49,52),(0x8623f,49,54),(0x7b9d9d,49,57),(0x8b492,49,58),(0x1b8415,51,57),(0x1416f8,52,55),(81435,53,55),(0x111f6d,53,58),(0x19b0f3,54,57),(0x22efea,54,58),(0x4d6f0,55,55),(0xe7447,55,57),(0x238f24,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(953,![4,23,13,-11,6,-8,-17,-9,-8,6,-25,40,33]),(804,![8,-40,-25,13,-13,22,-37,12,24,29,-21,29,-17]),(756,![5,34,-30,26,22,40,-1,-17,-29,-25,0,24,-33])]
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
theorem conclusion : AffineWireTree.Solves t9138 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9138

namespace W113Vega13.C00.N9140
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9140
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9140.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x26b8388b49a507a3c0,0x2010010001111,[.raw 2 0x3df7f55 12 0x1330131012c060139020b04]⟩,⟨2,0x34244f8de9096a5c20,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013902]⟩,⟨2,0x4fd850af84c8d3848,0x110210001111,[.raw 2 0x35f7f55 10 0x1370133012d06013902]⟩,⟨2,0x4ba9ac5fb17e80cbd0,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x1afb1c358b6027a18,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020904013302]⟩,⟨2,0x223e512db443ff7084,0x110210001110,[.raw 2 0x35f7f57 21 0x137020f3a0f39053605350a2d04130412020f1e11]⟩,⟨2,0x187043c4425b1a99ac,0x110120001110,[.raw 2 0x35dff57 26 0x137024b367d354b313230032a012801260a2146191e1202ac15]⟩,⟨2,0xa03697dfa16297e98,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,0xcd94d8ad155c7b480,0x1000010121100,[.raw 2 0x1ff775f 22 0x13102012a01290128012701261421461d141a01af11]⟩,⟨2,0x28d5c86abf2936e170,0x1020010101110,[.raw 2 0x1ff7757 42 0x13a013902370131012c0423020c020f053905370f360f350a340a300a2202200e1d02180212140b2819]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9140.length) := [(0x55a13cff2868dabdd0,1,13),(0x13fa824bdba8ae9c540,1,14),(0xa401528fb104303bc0,11,17),(0x13648683db32637a920,11,26),(0x118958b79ee048c90,11,39),(0x2a56933fb6ebf44db8,13,49),(0xe4f14103bd9b8b4e48,13,58),(0x19f7f59f59e161a550,14,14),(0xe260e5d4e4e90c30,14,29),(0xad04c938f81bada94,14,55),(0xa61fbe3e357cbb2dc,15,44),(0x229cf02d093254efd0,16,34),(0x428ad2b921e623f990,16,58),(0x180b84371bacacc0a0,17,29),(0xe445f8713121e32ba0,17,48),(0x253f02ef7b737f537e,17,54),(0x1354424d326b1fa8d0,18,34),(0xa6b58eb17bbdd1634,18,54),(0x3dcaff87e8233adc98,18,57),(0x1c7460de39c8370fc0,19,19),(0x3d55fc9031d27b8670,20,49),(0x71c91714ae04ee2cd0,21,55),(0x3e389fb6504f1530d0,22,55),(0x84e51acbbeaf2c5b50,23,35),(0x2e77ae3b2bb2b75404,23,55),(0x6fee11f93ed6bb67b8,24,57),(0xb0d1c5d75b9976140,25,25),(0xc5a6a12e2e8fc25200,25,35),(0xac49cdecbb72887be0,25,49),(0x33e27c8f3003b1ed38,25,58),(0x2b0e30a3859b42d38e0,26,35),(0xb680b5e17a33b9858,26,48),(0x397a8ddc4ea425a830,26,49),(0x12f2fc44f51627e53ca,26,54),(0x160e731e242f36f9f1c,26,55),(0xda3fb4a8f707ca1720,26,57),(0x411275b1c5a4d8e8e0,28,49),(0x69fec27ea23fc77180,29,29),(0x21d9c74cfa963b2220,29,49),(0xb00f90862b7529d1d8,29,50),(0x6cf05299b5e764acf8,31,54),(0x1066f235b91507864ec,31,55),(0x2545144da70a254e00,31,57),(0x15f26aecc652242f98,32,44),(0x260fafbe9ae3a4bc40,32,52),(0x2921f74c070ec45920,33,35),(0x106f9831986829e8aa8,33,49),(0x616a52d9ccefa9f56,33,54),(0x6bf9c2fee55fc99fd4,33,55),(0x11fc35af4c66fca7f88,34,48),(0x981229a0224e8ff4f0,34,52),(0x1a91256c4396b0b3c0,34,58),(0x42d3529e30dee70ea8,35,38),(0x14c82efce1b849ba68,35,41),(0x7db669f832501c1984,36,44),(0x537f86aced09725b80,36,58),(0x23a31ae1199ad8bcc,38,49),(0x1b63e4f4a41c510f74,38,55),(0x822659c3eb51fe850,39,49),(0xbc5fdd3e713090fef,39,54),(0x462dee31ef1d1949c,39,57),(0x20314b1555ff8004fa,40,44),(0x5e0a06fb50d9d35d4,40,49),(0x58f247a10deb5eb06,41,44),(0x3187f21ac067b6b3a,42,55),(0x2f2b1844e68a1d600,42,57),(0x8d4ac8ad9aa1fa31b2,44,46),(0x2a1575bbab15a4944,44,47),(0x815909af2d5e2caa64,44,48),(0x1d5209043bff039b6a8,44,49),(0xbc2db2248c21d0d4f0,44,53),(0x7c1a007712adc8ca8,47,58),(0x169bb0a2d635e206df8,48,52),(0x20b4db363cd38864d0,49,56),(0x27a88fca6b902f147bc,52,53),(0x52aff6f2970bca477d,52,54),(0x5f46a21bc008419818,53,53),(0x125d512412dee9e1c70,53,56),(0x539c521706ee90421b,54,56),(0xdc4fa3cf021cb219fd,54,58),(0xfe98d49e8301a3bb98,57,58)]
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
theorem conclusion : AffineWireTree.Solves t9140 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9140

namespace W113Vega13.C00.N9141
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9141.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x3caa2,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x22609,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020904013302]⟩,⟨2,0x452fa,0x2010010001111,[.raw 2 0x3df7f55 12 0x1330131012c060139020b04]⟩,⟨2,30642,0x1020010101110,[.raw 2 0x1ff7757 29 0x139013701330131012c02230c053a0539053605350a34081d020f140f]⟩,⟨2,0x242f0,0x121101010001,[.raw 2 0x375ddfd 29 0x53a0539053605350a34081d020f140f0139013701330131012c02230c]⟩,⟨2,34842,0x110210001110,[.raw 2 0x35f7f57 10 0x1370201390133012d06]⟩,⟨2,0x1bbdd,0x110120001110,[.raw 2 0x35dff57 26 0x137024b367d354b313230032a012801260a2146191e1202ac15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9141.length) := [(7447,0,0),(15563,0,1),(17099,0,2),(14869,0,3),(14412,0,4),(15083,0,5),(15886,0,6),(16184,0,7),(15238,0,8),(16780,0,9),(15805,0,10),(16112,0,11),(16844,0,12),(7836,1,1),(15413,1,2),(15865,1,3),(15433,1,4),(16019,1,5),(15927,1,6),(16220,1,7),(15989,1,8),(15691,1,9),(14868,1,10),(16109,1,11),(15264,1,12),(0x9619b,1,29),(28718,1,36),(0x230a50,1,46),(0x126844,1,49),(0x167afb,1,54),(0x70f5e,1,58),(7017,2,2),(16606,2,3),(16487,2,4),(16197,2,5),(15487,2,6),(15101,2,7),(16144,2,8),(14185,2,9),(15865,2,10),(14716,2,11),(14869,2,12),(7531,3,3),(15461,3,4),(15321,3,5),(15745,3,6),(15901,3,7),(15276,3,8),(16625,3,9),(15543,3,10),(16140,3,11),(16031,3,12),(0x4d52ee,3,35),(0x253a91,3,48),(0x6df226,3,49),(0x2677dd,3,54),(0xaeccb,3,55),(0x5d2655,3,57),(0x3da9c5,3,58),(7150,4,4),(15685,4,5),(16506,4,6),(17466,4,7),(15818,4,8),(16822,4,9),(14511,4,10),(16700,4,11),(15016,4,12),(7776,5,5),(15577,5,6),(15669,5,7),(15530,5,8),(16140,5,9),(15527,5,10),(16186,5,11),(15973,5,12),(7609,6,6),(14797,6,7),(15548,6,8),(15308,6,9),(16356,6,10),(15299,6,11),(15781,6,12),(7040,7,7),(15645,7,8),(14758,7,9),(16510,7,10),(15291,7,11),(15568,7,12),(7732,8,8),(16147,8,9),(15490,8,10),(16119,8,11),(15953,8,12),(7071,9,9),(16191,9,10),(14830,9,11),(14816,9,12),(0x66758,9,29),(0x5a767,9,35),(0x1029cd,9,54),(0xfcff7,9,57),(7818,10,10),(15137,10,11),(15826,10,12),(7984,11,11),(14963,11,12),(8126,12,12),(22583,14,51),(88018,17,46),(0x3918a,18,35),(0x115252,22,35),(0x59f3d,25,34),(27031,25,39),(0x3504d,26,29),(0x45043,26,35),(0x5057b,26,47),(0x39556,26,48),(0x45ce7,26,54),(0x1ace1,26,55),(0xc3d22,26,57),(0x43e65,26,58),(19016,28,35),(0x52aee,29,34),(44210,29,44),(0x1135ca,31,35),(0x18eb0,32,44),(0xb72f6,34,44),(85807,34,46),(0x301c5a,34,49),(0x247d29,34,55),(49684,35,39),(0xa5519,35,44),(0x125385,35,45),(0xd17be,35,53),(0x6c598,35,54),(0x80968,35,58),(0x1d705,36,39),(0x190556,36,44),(8155,39,47),(42347,39,49),(26222,39,54),(0x188a4,39,55),(31026,39,57),(0x163f03,44,44),(0xa5d85,44,46),(0x172ae9,44,49),(0x16d6b8,44,51),(0xc86b8,44,52),(0x1892e1,44,53),(0x28269,44,54),(0x1d0c62,44,55),(0xed161,46,51),(0x4c419,46,57),(60108,47,51),(0xad07e,48,51),(0xe6f15,48,52),(0x12912a,49,49),(0x27cb87,49,51),(0xc01c0,49,53),(0x5beec,49,55),(0x71352,51,51),(49816,51,54),(0x606ca,51,55),(0x15489b,52,53),(0x32cc93,52,55),(0xa0870,52,57),(0x3d45d,53,54),(0x43047,53,57),(96692,55,56),(0x59a6d,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(915,![17,18,-6,-6,-15,12,-12,-6,12,-18,-26,28,40]),(354,![18,-24,-28,20,-36,18,26,40,18,-11,-28,-8,-25]),(651,![31,4,-36,21,34,10,-15,-30,10,-40,15,-20,-14]),(831,![27,-23,4,-5,-33,-11,6,-6,-11,-3,32,-38,40])]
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
theorem conclusion : AffineWireTree.Solves t9141 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9141

namespace W113Vega13.C00.N9144
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9144.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xb1f45ff2797098cd6704,0x1001010121100,[.raw 2 0x1f7775f 21 0x1310209040539053014240a230221061d0219140f]⟩,⟨2,0x1113add49889361899a4,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x22cb02d18204d4e53d60,0x110101000112,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,0x24f1a267f5f0811580f0,0x110020000111,[.raw 2 0x35fffd5 25 0x139020f35143001270a24021e041d08190c1806171e033215]⟩,⟨2,0x1673f439920bded1f90,0x110010000112,[.raw 2 0x35f7fd7 25 0x139020f3705340a24021d021802170214021214030a011415]⟩,⟨2,0x33995861db6936d9d4b8,0x110010001112,[.raw 2 0x35f7f57 34 0x13902030404bf3719357d34192c042a012703f4245a1d64181e172814321305a319]⟩,⟨2,0x28b54f64c3d7d874b624,0x1021010001011,[.raw 2 0x1f77f75 23 0x12c02323932376431032a022732243220321d0a187d13]⟩,⟨2,0x40f4b2e6e0387190ebd4,0x120010000111,[.raw 2 0x37f7fd5 27 0x139023c3723302d2c01270a242020101d08190a18061714145f17]⟩,⟨2,0x7e32a752203e8413e240,0x110101020011,[.raw 2 0x35ddff5 21 0x539053014240a230221061d0219140f0131020904]⟩,⟨2,0x1cb3ef7e814a59647694,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x2bdd70c7b36f20aab8a4,0x110101001102,[.raw 2 0x35ddf5f 21 0x1340205390531052c0a22021d0419021802130f11]⟩,⟨2,0x43f439ef559efd2de3dc,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13702012f020304]⟩,⟨2,0x155b17d74f86a39da9a8,0x110110201110,[.raw 2 0x35d7f57 19 0x5390a22041e021d021802100a030f0f013702]⟩,⟨2,0x1164c39403e161f0924,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020304013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9144.length) := [(0x6c5b1196a322abe4ca38,13,34),(0x39163623b2ef4a00f9ac,13,55),(0x68546525e72ea8c00f0,15,39),(0x9b6e00b970c7201487c0,16,29),(0x16776bb1eb86913cd6520,16,34),(0xefc1f220fbd9dad9b320,16,35),(0x99105cce899f83a13098,17,34),(0x101c733ce2e52068bff7c,17,56),(0x641cf11183439321add0,17,57),(0x297f53c0fa6be4ba3058,18,29),(0xb0fcca64379c085e548,18,35),(0xdaa80dc9e4269d3f3844,18,48),(0x153e68a0391dab81339ac,18,49),(0x820b05145102738a4e78,19,29),(0x45d237f502b8c58cb6d8,19,34),(0x1d488385d74f984e9bf38,19,35),(0x38a6280f409d7fb2bb8c,19,44),(0x72e53c658d4f28c9f424,19,55),(0xd04fd38ef03c9fe103d0,20,48),(0x7eafce561ddca9db8f98,20,53),(0xa5cb205caa226c432c,21,39),(0xf2f64a40120af6a3073c,22,48),(0x154335a851f0c5d791cec,22,57),(0x4f98733e2a5ac8a2ce48,23,49),(0x26a689f403e17c0b0c78,24,24),(0xb02fa64b87fd9e9fcb08,24,36),(0x175ae088bfdcf454540e,24,39),(0x46aa7494218fce347974,24,49),(0xc819c720645c6ebfc7e8,24,53),(0xb90292f98d41ad0b218c,24,54),(0x2075ee158a3e2af1bd28,24,55),(0xcadfc85fa86bba168b8,25,32),(0xdaf43bb47c80852fd5e,25,39),(0xd2a85929fc7c8b1014b0,25,44),(0x147e93900efee3e72528,25,52),(0xae0b8b11089b3dbedaa,26,39),(0x194547f1d7f42fcba675c,26,49),(0x17edb41c569617e35de04,26,55),(0x184319e56f682673e7f60,26,57),(0x36577d86e98b9771f54,27,44),(0x1ac12d85c810f8d93798,28,29),(0x6491bde9261f9b7fd748,28,44),(0x53f7ea880f767b647598,29,29),(0xe13d5572ede3de2c8c0,29,34),(0x703c5252e1ef026fa48,29,42),(0x3c60a0abc5f4dc5e588c,29,51),(0x3c1fc048422dc3a41fcc,29,55),(0x37db3a63d212adee5c08,30,32),(0xc64abb1163e2a2ddd8,30,39),(0x408e64eb7890d5549e00,30,44),(0xa1ee9b92be73baec63e,31,39),(0x959ae473a34a47b228d0,31,44),(0xd31f96eb77b524dbe61c,31,49),(0x5730602f82dc83b9b2a8,32,34),(0x66243e2db198f752c9b0,32,35),(0x15790f1e84b460bd92fa0,32,36),(0x33c4dfd84a8432d904c,32,39),(0x7adb803a31b3117d25b0,32,53),(0x58609513a449e1a95868,33,34),(0x94998dffb90201376fe0,33,35),(0xc25962e4c9afd6db192,33,39),(0x19b6af6ccbcf029fc50e8,33,48),(0x109be61581bc55f205248,33,57),(0x3b1890a6bb874b342a4c,34,48),(0x237333f9d20cf98eb09,39,42),(0x475518bb2e1aedd33be,39,46),(0x885707574e48455e406,39,49),(0xfad38a162869d75e2ad,39,57),(0x824fa5a03cfdcb37aaa,40,44),(0x174109d6ecd9d12b82cc,41,44),(0x384f41e57df15dbeb916,41,55),(0xd173dfb06569e91fdcc,42,44),(0x827bdb2d83474e72ab62,48,52),(0x8682eace61166a938eac,50,56),(0xaa2bb526d9e6d0babd76,52,53),(0x1176aae307dcdf1fed604,53,53),(0x55aa8bd796230e5af2fa,53,54),(0x1704fb28ef12ce68b9b2c,54,56)]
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
theorem conclusion : AffineWireTree.Solves t9144 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9144

namespace W113Vega13.C00.N9148
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9148
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9148.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x5dcbe4b631a4a7b705844,0x110101000211,[.raw 2 0x35ddff5 8 0x133020131020904]⟩,⟨2,0x7d76d411f7cb943c09d6c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,0x60230931afdcbc493453a,0x1001010121100,[.raw 2 0x1f7775f 17 0x1310209041e3c01293c240a210c1d550b]⟩,⟨2,0x5afd1cfb1cd9e4ceece90,0x110101000112,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,0x65f56a56688568fb12a66,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x33d1e65b3e494d9b93fb4,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020904013302]⟩,⟨2,0x47ebf1b4fe354c4bae060,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3c01293c240a210c1d550b0131020904]⟩,⟨2,0x1bbab0c36a1d7f6f0ab69c,0x110101020001,[.raw 2 0x35ddffd 10 0x13a0201310209020106]⟩,⟨2,0x76edf41cd4f517ab2bd10,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13c0138013206013902]⟩,⟨2,0x108c7b75050cbd1a747068,0x1000020111100,[.raw 2 0x1fff55f 30 0x1310201af3801af35322f01af2c022a03290527321f018c1d1e1b03a915]⟩,⟨2,0x645f3c90ac84c9b63bf0a,0x120001010011,[.raw 2 0x37fddf5 24 0x13c0232361934012a0328012714201e180a16321401c813]⟩,⟨2,0x7935da5fc289a0cc8164e,0x210001010011,[.raw 2 0x3dfddf5 8 0x13c020138020904]⟩,⟨2,0x12794b451b5806d40a13d2,0x2011010000111,[.raw 2 0x3d77fd5 10 0x13202013c0139013806]⟩,⟨2,0x37b7c047c46d44d703cba,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13702012f020304]⟩,⟨2,0x7fd8e0ac7060c7ea5d912,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13702012f0222020306]⟩,⟨2,0xd8fcf53a035172bda2e10,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x2b6181dc48b567a3d86f0,0x1001001110002,[.raw 2 0x1f7d5ff 12 0x13702013b0134012f022208]⟩,⟨2,0x74569955f9b1c8689ace,0x2100101111000,[.raw 2 0x37dd57f 10 0x13c0139013806013202]⟩,⟨2,0x384f3053e33de7095a628,0x110110001112,[.raw 2 0x35d7f57 12 0x13b0134012f022208013702]⟩,⟨2,0x6506df3454eba3d8acf26,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020304013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9148.length) := [(0x15b84dceab53133a210bca,14,60),(0x665c855ced39a6f2ffd60,16,34),(0xa9b728e2bc7e978302e0,16,54),(0xad0b206af24ec97dc8200,16,56),(0x1b509fbe74d334d53e7224,16,60),(0xe9b987de0c94a5b3b8214,17,19),(0x3dc5ab3c2c39b89d2ba402,17,56),(0x1be8d267a6b64a157f46c6,17,59),(0x11806d05c446c55d507d0,18,29),(0x3f7b566e1ddad7900576c2,18,60),(0x700f5f676c365c993567c,19,29),(0x27f01ceb27b45a97687f8,19,39),(0x2053c078c10f21366beba6,19,55),(0x6c4fd99e6edbc8e8c72ba,19,59),(0xa2f031f7e4955f6a20f2,20,39),(0x1e4bfef3e4b0f18b0bf1a2,20,54),(0x262a01e25c118c10345e02,20,56),(0x5a6678eab49bc690a45c6,22,44),(0x16ee3bedb817956e4d97a,22,56),(0x379d537fa67a3d0add0a62,22,60),(0xad96223e73e573af5ebde,23,53),(0x3b6284b4af9c4d6e72f1c,24,39),(0x19d7dc831fa2ce4155d8cc,24,55),(0x349f617beec37086d14f8,25,39),(0x1b60aff439b33681fbf594,25,53),(0x829d539d49a62d6ed691a,25,55),(0x18ab99834a38dd59be3ec2,25,59),(0x23c245157bc79325889050,26,35),(0xd05b60af6f628a89e290,26,39),(0x70dbb4125ae9806620fec,26,49),(0x6926e56f6e4fdb655b832e,26,56),(0x2fed29099a12c6d25f7c16,26,59),(0x493e63e357415b9af5e90e,26,60),(0x2baf676388e48995d2208,27,39),(0x8bda94a430e83588929c,29,42),(0xc154887b17b93e7e6ffe8,29,56),(0x25336b910ced408cd4e20,30,39),(0x3152f4544bc0c3f5d4d5c,31,39),(0x12baa425e6ebac14aa3442,31,44),(0x2a1516d98c4e073c27a36,31,47),(0x1aa6f436b3f1546b8a8472,31,49),(0x200ad172821e5992aa23be,31,54),(0x14496810256a7500a7de8,32,44),(0x663c914fd6a2e7d09b3d8,33,44),(0x1d03431cb419aff5c39cac,33,49),(0x184d2f0beb89948ce3bda,33,56),(0x4249741cb29745f2c0355c,33,60),(0x933f2b9ff292a021f8eaa,34,38),(0x5de0a3bc26f60136eaa7c,34,39),(0x4fb82e385c39530613a1c,34,41),(0x4f0b6a72312f28f1d21d4,34,42),(0x22e1395b4c786335481fc,36,40),(0x2d8b05306f56f5d0c4dc2,38,55),(0x3ee81333e702f7bcedadd,38,56),(0x14738916ca7b4ba01ca,39,42),(0x6c9328f5738010e9cea3e,39,51),(0x15ffb1e7f9243f8e52676,39,56),(0x63dde677245e0894a9b23,40,44),(0x448bb179819223e18d25c,40,52),(0xc66c4cab67e57ecba9fc,40,55),(0x4027b77b2ad1c98ad64c1,40,60),(0x1f9559e4860876524b20e,41,52),(0x15ca1b0d932f58ffadb15,41,55),(0x3a61da93103fce4ac7098,42,44),(0x66cdb98b9eac4137a44b0,42,54),(0x4d0775871abd4e0a802b,42,56),(0x9cb954e7fc4445d7ce31,42,59),(0xbd4934986a92112648514,42,60),(0xa4968ff9d4fe4539db4e46,47,52),(0x2918fbdbd7ecef08efedb5,48,52),(0x32b784285d8a2481a3ac4,53,53),(0x269d2431da0fca6c679dcf,57,57)]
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
theorem conclusion : AffineWireTree.Solves t9148 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9148

namespace W113Vega13.C00.N9149
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9149.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1df0b,0x1001010121100,[.raw 2 0x1f7775f 10 0x131020904013a020104]⟩,⟨2,0x52795,0x1001010101112,[.raw 2 0x1f77757 12 0x13c013b0133022308013a02]⟩,⟨2,39522,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x18f7a,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020904013302]⟩,⟨2,0x1bbef,0x110101020001,[.raw 2 0x35ddffd 10 0x13a0201310209020106]⟩,⟨2,13758,0x110101020011,[.raw 2 0x35ddff5 10 0x13a0201040131020904]⟩,⟨2,20439,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,76078,0x110201010001,[.raw 2 0x35fddfd 8 0x13a02013c020104]⟩,⟨2,71418,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020306013702]⟩,⟨2,0x1901a,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020304013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9149.length) := [(9268,0,0),(18599,0,1),(19045,0,2),(18762,0,3),(18300,0,4),(18513,0,5),(18525,0,6),(18515,0,7),(18341,0,8),(18387,0,9),(18173,0,10),(18046,0,11),(18287,0,12),(9344,1,1),(18712,1,2),(18481,1,3),(18233,1,4),(18470,1,5),(18786,1,6),(18624,1,7),(18514,1,8),(18380,1,9),(18420,1,10),(18497,1,11),(18476,1,12),(0x260578,1,35),(0x3752fb,1,54),(0x509b9,1,56),(0x37fbb0,1,59),(9470,2,2),(18491,2,3),(18351,2,4),(18360,2,5),(18864,2,6),(18612,2,7),(18406,2,8),(18088,2,9),(18170,2,10),(18251,2,11),(18230,2,12),(0x113473,2,49),(9212,3,3),(18740,3,4),(18485,3,5),(18445,3,6),(18533,3,7),(18511,3,8),(18343,3,9),(18485,3,10),(18422,3,11),(18375,3,12),(0x464a3f,3,49),(0x292d1,3,56),(9377,4,4),(18540,4,5),(18223,4,6),(18297,4,7),(18324,4,8),(18759,4,9),(18529,4,10),(18574,4,11),(18751,4,12),(9265,5,5),(18558,5,6),(18527,5,7),(18541,5,8),(18555,5,9),(18576,5,10),(18653,5,11),(18619,5,12),(9307,6,6),(18652,6,7),(18644,6,8),(18312,6,9),(18428,6,10),(18205,6,11),(18178,6,12),(9323,7,7),(18515,7,8),(18480,7,9),(18534,7,10),(18509,7,11),(18514,7,12),(9312,8,8),(18597,8,9),(18642,8,10),(18746,8,11),(18665,8,12),(9347,9,9),(18758,9,10),(18768,9,11),(18698,9,12),(0x29e28e,9,55),(0x345752,9,56),(9402,10,10),(18897,10,11),(18812,10,12),(9379,11,11),(18641,11,12),(0x97b65,11,36),(0x3b465b,11,44),(0x2fb48f,11,51),(9284,12,12),(11806,16,39),(0x1e962,17,25),(0x9924f,17,35),(0x2b03b,17,47),(0x67cbd,17,56),(81707,19,35),(85912,22,56),(18997,24,39),(9427,25,39),(0x48638,25,54),(0x4d7f7,25,59),(0xb78e9,26,35),(19335,26,39),(82498,26,56),(28097,29,39),(0x2f510,29,56),(0xc8ec0,30,35),(41557,30,39),(19767,31,39),(0x6fdba,32,56),(0x11badc,34,35),(0x18bdd,34,39),(0x2db5c9,34,49),(97786,34,52),(0x3377e,34,53),(0x263c5f,34,54),(0x392d5e,34,59),(0x170ff2,35,49),(0x1b6d31,35,51),(0x1f035a,35,53),(0x41848,35,55),(0x1f3daf,35,56),(0x407e0,35,60),(15883,36,39),(0x67f11,36,52),(0xb631b,36,54),(356,39,41),(16826,39,47),(97789,39,49),(0x1a401,39,50),(0x58377,44,48),(0x34c6e1,44,52),(0x9acef,44,53),(0xdbef6,44,54),(0xb33b9,44,55),(0x181b06,46,49),(0xd31e7,47,52),(0x74a7a,47,54),(0x217259,47,59),(0x2ab49,48,48),(0xbcc7c,48,55),(0x1c4e98,49,49),(0x36bb92,49,51),(0x1d2aa9,49,52),(0x331902,49,59),(0x227a51,49,60),(39418,50,59),(0x1bd99e,51,51),(0x11aa58,52,56),(0xe52f4,53,54),(25745,53,55),(0x6e270,55,57),(0x3810b,55,60),(0x44f16,56,57),(0x49dc8,56,60),(0x65ccd,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(61136,![0,4,3,-2,1,-1,-2,-2,-1,0,-1,2,3]),(736,![23,19,40,5,-27,-5,28,8,-5,-25,-26,-27,-23]),(115,![20,-13,-15,10,-11,-15,40,-8,-15,-2,-13,31,31])]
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
theorem conclusion : AffineWireTree.Solves t9149 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9149

namespace W113Vega13.C00.N9150
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9150
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9150.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x21558,0x1001010121100,[.raw 2 0x1f7775f 10 0x131020904013a020104]⟩,⟨2,78741,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020904013302]⟩,⟨2,0x18af5,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,81394,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,47099,0x110101000112,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,0x334b1,0x110101020001,[.raw 2 0x35ddffd 10 0x13a0201310209020106]⟩,⟨2,87991,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902012e02]⟩,⟨2,0x33ae0,0x1020010101110,[.raw 2 0x1ff7757 35 0x13b0131012c020108053a0a3814360f3505340a300220141d041c021802110a0b3719]⟩,⟨2,45353,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020306013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9150.length) := [(2136,0,0),(4214,0,1),(4003,0,2),(3990,0,3),(3971,0,4),(3805,0,5),(4128,0,6),(3784,0,7),(3930,0,8),(3914,0,9),(3983,0,10),(4024,0,11),(4154,0,12),(1882,1,1),(3853,1,2),(4344,1,3),(3939,1,4),(3933,1,5),(4658,1,6),(3510,1,7),(3920,1,8),(3662,1,9),(3995,1,10),(0x33a082,1,11),(4708,1,12),(0x3da0b4,1,49),(7974,1,54),(0x146e04,1,55),(1984,2,2),(4191,2,3),(3932,2,4),(4050,2,5),(4233,2,6),(3873,2,7),(4019,2,8),(3897,2,9),(4130,2,10),(4033,2,11),(4227,2,12),(1952,3,3),(4033,3,4),(4065,3,5),(3892,3,6),(4170,3,7),(4022,3,8),(3964,3,9),(3925,3,10),(4098,3,11),(4016,3,12),(0xd6580,3,48),(0x58bc8c,3,49),(0x84ef9,3,55),(0x318c63,3,56),(0x59885e,3,58),(1918,4,4),(3926,4,5),(4081,4,6),(4003,4,7),(4079,4,8),(4273,4,9),(4102,4,10),(4007,4,11),(3915,4,12),(2072,5,5),(3970,5,6),(4182,5,7),(4101,5,8),(4157,5,9),(4102,5,10),(4052,5,11),(3927,5,12),(2122,6,6),(3904,6,7),(3943,6,8),(3704,6,9),(3585,6,10),(4064,6,11),(4552,6,12),(0x86be4,6,44),(2109,7,7),(4127,7,8),(4364,7,9),(4305,7,10),(3972,7,11),(3696,7,12),(2030,8,8),(4120,8,9),(4077,8,10),(4023,8,11),(3906,8,12),(2249,9,9),(4057,9,10),(3910,9,11),(3514,9,12),(0x1ada80,9,56),(2142,10,10),(4133,10,11),(3507,10,12),(2027,11,11),(4054,11,12),(0x82018,11,26),(0x12fe84,11,51),(2472,12,12),(3303,15,39),(22529,16,39),(8034,17,25),(84291,17,35),(0x1cfeb,17,48),(0x236d5,17,55),(29361,17,56),(0xcfcec,18,35),(0x63d7c,18,44),(18,21,39),(2479,22,39),(0x3b306,22,44),(0x1b6b8,22,56),(0x8794d,24,35),(0x3243d,24,56),(21608,25,39),(0x2346f,25,44),(0x30a0e,25,52),(5740,25,54),(46992,26,35),(20732,26,39),(45586,26,44),(0x4fa66,26,49),(0x82f62,27,35),(83262,29,52),(95761,29,55),(764,30,39),(0x3768c,31,35),(4271,31,39),(63621,31,44),(6816,32,39),(0x2cd76,34,46),(0xa0701,34,48),(0x1d75b6,34,49),(0x13e59d,34,55),(0xb0d22,35,44),(0x20ce6,35,52),(0x15d66f,35,53),(0x4ec1c,35,54),(0x973a4,35,55),(0xa6def,35,56),(43325,36,39),(9080,39,46),(5444,39,49),(6451,39,56),(18068,44,44),(0x35fd1,44,45),(0x4e038,44,46),(0xdccd0,44,49),(35090,44,55),(0x6120c,46,54),(0xa4031,47,52),(0x8df93,47,54),(87544,48,52),(0x29ef6,48,57),(0x527f1,48,59),(0xd6e68,49,49),(0x18575a,49,51),(0x7c1fb,49,53),(0x2242a7,49,55),(0x1a7802,49,56),(90050,54,56),(56136,55,57),(0x9edf3,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(605,![11,38,11,-4,-3,-8,21,-17,-7,-27,-24,3,40]),(58246,![1,-2,-4,3,-1,2,2,-2,2,-2,0,-3,1]),(1652,![2,40,16,-15,3,-2,-8,7,-2,-9,-18,6,6]),(66787,![1,-2,4,-2,-2,-1,1,4,-1,0,-1,-2,-2]),(2466,![11,2,13,6,-17,-4,-12,-10,-4,-40,35,17,-13])]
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
theorem conclusion : AffineWireTree.Solves t9150 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9150

namespace W113Vega13.C00.N9151
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9151
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9151.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xd8ba05f6b031d60653b78d0,0x1002010101110,[.raw 2 0x1ff7757 25 0x13a020f3814360f3505340a30052d0420161d021c02113215]⟩,⟨2,0x52102b6e7b713e58e08405c,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x533957dec184309aff7099e,0x1001010111200,[.raw 2 0x1f7757f 25 0xa3a053605350f31052c0220041d021802110a0b1415013302]⟩,⟨2,0x2dc10ea2a7401c6b504c8f6,0x110110201110,[.raw 2 0x35d7f57 25 0x53a05380531052f052c14220220021f021e041d0f15013702]⟩,⟨2,0xe19938b863ea214f51df9e,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020304013702]⟩,⟨2,0xb7b288c8a02866e7c18ae0,0x110101010201,[.raw 2 0x35dddfd 29 0xa3805370f360f350f3428332d3105300220161d0211040f3219013a02]⟩,⟨2,0x511aecd2d44ad376ae5d370,0x112101010001,[.raw 2 0x35dddfd 25 0xf3814360f3505340a30052d0420161d021c02113215013a02]⟩,⟨2,0xa7965a223f2a7419b6f2ea,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,0x2e50445ab9a0b64d3956400,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x13702053a05380531052f052c14220220021f021e041d0f15]⟩,⟨2,0x28b22b16beccf977abf7fb6,0x1001001120001,[.raw 2 0x1f7d7fd 25 0x137020a3a0a3805341e310a2f0a2c0a220220021f101d0f15]⟩,⟨2,0x44ca3298c3568366816d434,0x1100120101100,[.raw 2 0x17df75f 23 0x13802053a0a3505330f31052f0a2c052b0220081d0f13]⟩,⟨2,0x743b1e8caf389d7a82533e,0x110110021110,[.raw 2 0x35d7f57 25 0xa3a0a3805341e310a2f0a2c0a220220021f101d0f15013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9151.length) := [(0x5f79beb6a3240ecb7c79e2,3,39),(0x310f492e98fdf5abfe1948,11,19),(0x78cfbf7753fa0a9fc6e8376,13,48),(0x25a1241c1380c04db111e68,14,48),(0x18e6d7521268ddd5710cf3a,14,49),(0x1be8c12c86adeb63806ec0bc,14,51),(0x27596375ed4f341297a78766,14,58),(0xa0c02904e291359a307b40,15,34),(0x147a759d17af24a51c54da0,16,29),(0x865e0dc747072f6528ba95e,16,54),(0x123dd37760f34d3bb97faa40,16,56),(0xda8b76271a56a20029e8ea,17,55),(0x1930627785fe381c30e2596,17,56),(0xe9e57310ae560d192e1fac,18,49),(0xda2327f802129b4a8f4969a,18,56),(0xe761cac1a257091e89afd90,19,29),(0x19cd6c36bc3718ae95a53d48,19,49),(0x1391d54873b84b36af3992a,19,54),(0x76a8cd8b47901923163f55a,22,44),(0xc0c0ee7e652e6dd6b6bd31c,22,49),(0xc37c73649f74f4f2bf93732,23,49),(0x11df41c9f5f088779d88e4f8,23,55),(0xa07f34575133936fc5620a4,24,34),(0x11e186d2ea09cad16d78914,24,39),(0x1887a4974c7efad5ff0ca4,24,56),(0x5ee7bdeae4814609fa5a128,25,48),(0x1c9baaf74899eab493a5ce8,25,52),(0xd8a85d05e27f66657ca0490,25,54),(0xeae720b1fe0fe91ce3e8444,25,58),(0x1fd4a3f72bbf1f35876f0328,26,49),(0x198537c64a3ea72e23c06ac,26,58),(0x63a7a4a2ef4f8f69b029582,27,48),(0x288ea676c7fabf83e220398,27,56),(0x5235b606122358605bd12d0,28,34),(0x76dee2cd99427ebac4b7257,28,48),(0x73b27dd1d04987bf8c1e30d,28,54),(0x1daf32ca088e20bf8ebab9d,28,55),(0xb26ee914209b342b73d70ed,28,56),(0x15d81c74d081084d8a2a41c,29,35),(0xeaec1656272d757fdd8932,29,39),(0x1ca5244231cbf6c6c4dda90,29,41),(0x74c1667b36cf361953bf20,29,42),(0x8f14e4ef5ba067393a034e,30,39),(0x3fb4023eb8b802527607c9a,30,44),(0x9be24ea394ae6bb7116af8,30,52),(0x33e6b4e5f6b26aeb1c8a900,30,54),(0x401176482dc5c2641594ad6,31,44),(0x7f63cb6dc414813d8c6db24,31,46),(0x128da3a5189a782bf58f52c,31,47),(0x4900eeed2fdbfde9b71563c,31,48),(0xa1527c737c0478ae61c9c10,32,36),(0x39b188c321aefb8b11bd9e,32,39),(0x8853443b63f67e3ebb7930,33,46),(0x1f439df2f94672512d7a42f6,33,49),(0x4ac09cb0c75545651b38550,33,56),(0x3a92e529f1bf3a153b275e8,34,38),(0x597626b2fa5a815d7f5ecc,34,42),(0x14722f25f069231d649c85e,35,38),(0x2f25a3cedcbaee33b45acdc,35,40),(0x1dd1f425eabe182dfc9a3e,36,38),(0x355e8fd8a176ea44faaf314,36,39),(0x22a7e8521eb989076e7db91a,36,52),(0xcbbbe834b65f8316928827,38,44),(0xa57fa83b7e09c9ccdbb26d,38,48),(0x21546cea4fb11f6425d716,38,55),(0x3d90b947cc1f5d2dfa892ed,39,49),(0x1cc1560622ee31b733e6cbe,39,53),(0x595f74546abb666bbdffff,39,58),(0x7d647aa36ac190c9249ae2,40,44),(0x7302290c751ea01157558b,40,48),(0x97eeff0ffe55112ca8747f,40,52),(0x381aa3ed45d7925744c7ae,40,53),(0xc2a099650cb91049770b10,41,52),(0x1c55f890300eba59f1d91d6,41,54),(0x25f2620f7a40422b5a73c1,42,56),(0x1163d52f569eca0dde8fe06f,43,52),(0x738daef123dda0c2d66eb27,44,53),(0x1ec1e8de348e69844703b273,53,53),(0x3d7f228786806009f4edbfe,53,57)]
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
theorem conclusion : AffineWireTree.Solves t9151 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9151

namespace W113Vega13.C00.N9154
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9154
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9154.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1e09a,0x1001010121100,[.raw 2 0x1f7775f 12 0x13102090401380224020b06]⟩,⟨2,0x4087e,0x111021000011,[.raw 2 0x357dff5 26 0x13a02018231012a01d22414210a193e180a170a100a0f029d13]⟩,⟨2,0x2244e,0x110101020011,[.raw 2 0x35ddff5 12 0x1380224020b060131020904]⟩,⟨2,43911,0x110101000211,[.raw 2 0x35ddff5 8 0x133020131020904]⟩,⟨2,0x2ce4e,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,91539,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020306013702]⟩,⟨2,21352,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13702012f020304]⟩,⟨2,60390,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020304013702]⟩,⟨2,71205,0x1021010001011,[.raw 2 0x1f77f75 21 0x12c020537053605310a2f0a220620021d02130f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9154.length) := [(1295,0,0),(102,0,1),(613,0,2),(562,0,3),(2261,0,4),(894,0,5),(573,0,6),(396,0,7),(1479,0,8),(1300,0,9),(655,0,10),(748,0,11),(1219,0,12),(872,1,1),(1337,1,2),(1966,1,3),(751,1,4),(1282,1,5),(1253,1,6),(1566,1,7),(839,1,8),(404,1,9),(1933,1,10),(0x535c6e,1,11),(563,1,12),(0x492ff6,1,35),(4446,1,39),(0x1c184b,1,48),(0x278070,1,54),(0xd50be,1,56),(0xfdcc4,1,57),(764,2,2),(1061,2,3),(310,2,4),(1221,2,5),(1452,2,6),(1567,2,7),(1197,2,8),(1612,2,9),(900,2,10),(1369,2,11),(1510,2,12),(440,3,3),(1027,3,4),(1217,3,5),(1967,3,6),(1168,3,7),(365,3,8),(1537,3,9),(1079,3,10),(1328,3,11),(1519,3,12),(0x339b79,3,35),(1223,4,4),(1029,4,5),(882,4,6),(235,4,7),(963,4,8),(430,4,9),(1350,4,10),(1213,4,11),(806,4,12),(580,5,5),(1199,5,6),(1238,5,7),(1020,5,8),(1049,5,9),(1179,5,10),(1152,5,11),(1169,5,12),(154,6,6),(1383,6,7),(1733,6,8),(38,6,9),(2008,6,10),(1183,6,11),(360,6,12),(838,7,7),(1147,7,8),(1556,7,9),(1099,7,10),(1176,7,11),(1253,7,12),(457,8,8),(2413,8,9),(170,8,10),(986,8,11),(1931,8,12),(528,9,9),(1213,9,10),(889,9,11),(584,9,12),(588,10,10),(1337,10,11),(1414,10,12),(429,11,11),(1051,11,12),(0xd0f94,11,35),(0xe7683,11,44),(0x3dfede,11,51),(0x29f07,11,52),(0xd609f,11,55),(351,12,12),(0xd74f5,17,36),(0x30b30,18,35),(92525,18,49),(0x3b000,19,56),(51345,19,57),(22143,24,49),(16339,24,57),(10813,25,39),(0x1989c,25,56),(0x2744e,26,57),(0x20d060,29,35),(0x78622,29,44),(70227,29,52),(10284,31,39),(16288,31,56),(0xa6fac,31,57),(0x645360,34,36),(74865,34,39),(0xd99d5,34,47),(0xbd83c,34,48),(0x4f02c3,34,49),(65393,34,55),(0x1a6923,34,57),(22736,34,58),(0x13d950,35,35),(21440,35,36),(24366,35,39),(0x6cea2,35,48),(0x1ba9db,35,51),(0x1a6d68,35,58),(0x1da85,36,39),(0x1c3799,36,48),(0xbd308,36,52),(0x6218e,36,54),(0x5ce5e9,36,56),(37305,39,49),(8977,39,57),(26275,39,58),(0x151b4e,44,47),(0xa031a,44,48),(0x1fd5aa,44,49),(0x9dcc5,44,54),(0x73d8a,44,55),(27405,44,57),(0x441d4,44,58),(0xf8cdc,47,52),(90009,48,51),(0x14402d,48,52),(0x1d8ee2,49,49),(0x1263ab,49,52),(0x78d3a,49,53),(0x4d6cd,49,54),(0x38a67,49,55),(0x34841,51,57),(0x31cb5,52,57),(0xc301e,52,58),(0x19a3c,53,57),(0x12ab4b,54,55),(0x4a30a,55,55),(0x1aeac,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1c6eb,![0,2,-3,1,1,0,1,-1,-1,-2,1,4,2]),(67412,![1,-1,-3,0,-1,0,-4,0,4,2,0,0,3]),(594,![4,-20,20,-20,-25,-2,-11,14,25,40,-26,-18,14]),(430,![30,-40,7,-2,18,0,-21,-19,21,-28,-1,2,1]),(1053,![16,9,-25,-9,40,-17,-6,-3,-14,20,-21,-7,18]),(426,![8,18,-26,14,5,1,20,-9,-20,-21,12,40,-5]),(988,![3,-17,6,26,2,0,-35,0,28,-40,23,2,-25]),(87,![6,40,0,-34,-11,2,-29,-9,30,9,3,26,3]),(1187,![40,-16,-24,-11,37,-12,-12,-20,3,7,-11,-7,-2])]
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
theorem conclusion : AffineWireTree.Solves t9154 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9154

namespace W113Vega13.C00.N9155
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9155.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1e876f96d25610ebe45d4c,0x1001010121100,[.raw 2 0x1f7775f 12 0x13102090401380224020b06]⟩,⟨2,0x40b9be147ad22023d65bb8,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x36388455940b1942859f44,0x1000100121100,[.raw 2 0x1fdf75f 31 0x13a027d3501c8317d2e7d2c03270226141e01961d141a140d01fa0b02ac17]⟩,⟨2,0x55ce29f9e970d6c5782c72,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13a02012b020b04]⟩,⟨2,0x48edb272172d907d7e7ac6,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x32c204fa8091ab5003934,0x110101000112,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,0x1336d0d0989061d9d81282,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020304013702]⟩,⟨2,0x425c20873d3d2a5d48bd78,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13702012f020304]⟩,⟨2,0x41a8085a80d8894ce18ee8,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e02013a020904]⟩,⟨2,0x20e8120fafa9c860809f66,0x110101020011,[.raw 2 0x35ddff5 12 0x1380224020b060131020904]⟩,⟨2,0x18f8015f45536fc959e8f8,0x110101000211,[.raw 2 0x35ddff5 8 0x133020131020904]⟩,⟨2,0x2cdbfac63e5c43b4f1f088,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b02013a020b04]⟩,⟨2,0x8e68f174463225c6487d0,0x111011020011,[.raw 2 0x3575ff5 31 0x7d3501c8317d2e7d2c03270226141e01961d141a140d01fa0b02ac17013a02]⟩,⟨2,0x11ece7d5349cc1e819f5c6,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013a02]⟩,⟨2,0x23372f0318b664ff10482c,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020306013702]⟩,⟨2,0x434a303b1db2abdaebca3a,0x1020110101100,[.raw 2 0x1fd775f 42 0x2933a323903903601af3501af3102de2c04281527089a2402de22018c20281e141406d21b0138020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9155.length) := [(0x1e5523bdb3f942349d468,1,39),(0x1f1066158c885cafea58a0,3,13),(0x4f51e9ce6d92ed246689b8,3,15),(0x1d50d1a10b459fc5fa7ef54,3,32),(0x12d3a1a19dcf71740d4b3a,3,41),(0xe4f0c9c4904efe47c2cafc,3,48),(0x98801dff5838a38e89366,9,39),(0x9b41a86ac8224216cadd24,11,17),(0x15ae6421066e2bfc0a1baa4,11,19),(0xed796fc209812f7e7954ec,11,26),(0x12d6687c647a57929ee7a38,11,33),(0x21b7e883980b087510ed758,13,35),(0x1213224d5c9d53b54f7896a,13,44),(0xad10653bdf33adb998cc3a,14,51),(0x36856765fa63a34b7bfc20,14,55),(0xb759c4d2a10db6bbe0f384,15,44),(0x27e24b57b5f3b72e4cc96c0,16,35),(0x8f4e37de57d18189d2504,17,19),(0x58d928495f70dca7c3db68,18,48),(0x66efefd4e0f85ccb5137be,18,49),(0x200925474455deea077f9e,18,55),(0x1a08d0be4d3e10351aeadc,18,57),(0x11ecf713d9e176f4c165f30,19,35),(0x1e502e0717cd81a6452710,19,54),(0xdfe5815039ab36fdc304,19,55),(0x886800dbbd5c69b80db796,19,58),(0xbf995cd4dd6ccc0db59b0,24,24),(0x2f8b37ebf741e147365da68,24,34),(0xc780f8cbc3e902f051d92,24,39),(0xdaf81e6d9352b7d92edf34,24,58),(0x74c5c14a018f5b39963f14,25,35),(0x418ecbf3b2ac5440b2386,25,39),(0x86dc46da6d70fe80dd8826,25,44),(0xd08ebb6b9f7f6f60d016bc,25,56),(0x526c1e674ee359a5675faa,26,49),(0x33887c98ee5f9e76ce2438,26,57),(0x347f4ddf8fbc63c232276,27,39),(0x2de677a3e91b6f737a2d50,28,49),(0x9d63cd5b3f0cf2923f9d5c,29,29),(0x1792e8be679e95241b5ff0,29,30),(0x17b6c4bc48c29ebb75b0c,29,48),(0x499633d9d7a91ff1c4e7ec,29,58),(0x6986a10b67ffa26d5417d0,30,34),(0x4cc8b8e8ed08c496e91c9c,30,35),(0xcacee4c77884b7e117ff66,30,56),(0xb0a07293153537b51bb640,31,35),(0x1289e80e6eee789f2c1c2b2,31,44),(0x1f43f18bcfe13c092216910,32,36),(0x550778ad35fcd6fd92d964,32,44),(0xf2d8810bf9dc2b3bc0e1e,32,53),(0x3ea7f7fb02d458498e063c,33,44),(0x19bba9ece79214854577e6,34,38),(0x106dfe036f6def87445718,34,41),(0x22a559c3fecdb0eee89ce6,35,39),(0xc0b7f813e0b2b7e0f712,35,41),(0x257ad8ef76e458df97d6162,35,48),(0x6de925d7f0b99cd472cb1a,36,56),(0xc7769157fb6b94baa35,39,39),(0x14e614642c9b83d280053e,39,47),(0x655c7dfcd248358861750,39,53),(0x45719875f058494511ad,39,56),(0x10e6f1617fea972c47f6e8,40,56),(0x504ceda4d40f3edcde575,42,54),(0x586a63f9fd9b6cb8f8996b,44,46),(0x2187c272475c8327e45765,44,47),(0x127c4bc679e7ea5d30cc9f5,44,49),(0x22caefb844cbaa2546ebf8,44,53),(0x3029e2c8226ac6574331847,47,52),(0x39d8aa630877a20c8a5b49,48,52),(0x7b19497c16a2aa98938a1d,51,57),(0x49eaee3a8ae13c82d8d898,52,53),(0x5fbdcfa0104f1a42369c2,52,57),(0xd6d065cc6ecf15d3174697,53,53),(0x11efc8aeb30a221322865f,54,54),(0x8d1a29debd20bfad1f4dc0,54,55),(0x108ba4ffb42db9084fc455d,55,55)]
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
theorem conclusion : AffineWireTree.Solves t9155 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9155

namespace W113Vega13.C00.N9156
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9156
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9156.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,54367,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020904013302]⟩,⟨2,0x2ffb4,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x35993,0x1010010002111,[.raw 2 0x1df7fd5 10 0x1330131012c06013902]⟩,⟨2,87432,0x110110201110,[.raw 2 0x35d7f57 10 0x12f0222020306013702]⟩,⟨2,1205,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13702012f020304]⟩,⟨2,69353,0x110112001110,[.raw 2 0x35d7f57 8 0x12f020304013702]⟩,⟨2,13203,0x1020110101100,[.raw 2 0x1fd775f 38 0x1938233701873623351e34733101872c092703f42401be2238201218041402b11b0138020b04]⟩,⟨2,0x24163,0x110101020011,[.raw 2 0x35ddff5 12 0x1380224020b060131020904]⟩,⟨2,49328,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,65203,0x1000110121100,[.raw 2 0x1fd775f 28 0x18231012a01d22414210a193e180a170a100a0f029d130138020b04]⟩,⟨2,40018,0x100102111100,[.raw 2 0x37df55f 10 0x1390133013106012b02]⟩,⟨2,56011,0x121001010011,[.raw 2 0x377ddf5 38 0x138020b041938233701873623351e34733101872c092703f42401be2238201218041402b11b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9156.length) := [(4002,0,0),(10280,0,1),(10453,0,2),(8902,0,3),(8329,0,4),(9434,0,5),(9617,0,6),(10164,0,7),(9859,0,8),(9942,0,9),(9742,0,10),(9247,0,11),(9339,0,12),(4815,1,1),(9243,1,2),(9366,1,3),(10081,1,4),(9299,1,5),(9305,1,6),(8898,1,7),(9124,1,8),(9166,1,9),(9028,1,10),(0x3497a1,1,11),(10217,1,12),(0x873af5,1,35),(6046,1,39),(0x32098,1,49),(57632,1,54),(4468,2,2),(9657,2,3),(10200,2,4),(9392,2,5),(9338,2,6),(8833,2,7),(9153,2,8),(9073,2,9),(9105,2,10),(9894,2,11),(9952,2,12),(4793,3,3),(9015,3,4),(9589,3,5),(9499,3,6),(9844,3,7),(9642,3,8),(9636,3,9),(9712,3,10),(9163,3,11),(9017,3,12),(4320,4,4),(9423,4,5),(9606,4,6),(9935,4,7),(9770,4,8),(9835,4,9),(9657,4,10),(9377,4,11),(9398,4,12),(4787,5,5),(9423,5,6),(9473,5,7),(9466,5,8),(9456,5,9),(9472,5,10),(9374,5,11),(9411,5,12),(4711,6,6),(9423,6,7),(9414,6,8),(9409,6,9),(9459,6,10),(9377,6,11),(9322,6,12),(4583,7,7),(9272,7,8),(9224,7,9),(9442,7,10),(9471,7,11),(9295,7,12),(4677,8,8),(9303,8,9),(9415,8,10),(9431,8,11),(9360,8,12),(4667,9,9),(9354,9,10),(9510,9,11),(9503,9,12),(4783,10,10),(9267,10,11),(9039,10,12),(4801,11,11),(9867,11,12),(12501,11,31),(0x27af21,11,34),(0x24007f,11,35),(76793,11,39),(0x208d35,11,49),(0x1ad29d,11,51),(0xd27fd,11,52),(0x8ebec,11,56),(5208,12,12),(0x94f08,16,44),(0x36f4c,17,47),(61198,18,44),(0x627ce,18,49),(6392,20,34),(0x41fa6,24,34),(0x2d133,24,35),(8028,24,39),(0x1a763,25,44),(8948,25,54),(981,26,39),(0x2c2f2,26,48),(0x5eddb,26,54),(26514,28,44),(0x2aac2,29,34),(0x9e114,29,35),(1529,29,51),(83713,29,56),(89177,30,44),(0x37edd,31,35),(0x7deac,31,49),(0xa6ee2,32,34),(24810,33,34),(0x6a9f0,34,34),(70633,34,39),(0x9c8a8,34,47),(0x1e75e0,34,52),(14872,34,54),(0x522e2,34,57),(0x348f82,35,36),(0x109404,35,44),(0x1c3964,35,49),(0x1d0035,35,53),(0x89001,35,57),(0x18f470,36,44),(0x1d86fa,36,49),(0x26466,36,52),(0xf7cd6,36,56),(0x1ec79,36,57),(65156,39,47),(89416,39,49),(43461,39,53),(34213,39,57),(3766,40,44),(0x1b291,43,44),(0x1f408,44,44),(0x1f028e,44,46),(0xae361,44,48),(0x4aec2,44,52),(0x22b3a6,47,51),(0x163c3f,47,52),(0x166921,48,51),(0x84528,48,52),(0x237519,48,57),(0x1a51aa,49,49),(0xd5456,49,52),(0x15f351,49,57),(86030,52,53),(0x22847,54,55),(96448,54,56),(0x1eda05,54,57),(0x2cb10,55,55),(0x174207,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1431,![5,30,16,-18,6,-6,-5,-12,-6,-2,-18,21,40]),(80276,![2,-4,0,-1,-4,1,2,0,2,1,-2,-1,3]),(672,![40,-20,-28,12,29,-2,-2,-21,-10,-14,-7,9,5])]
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
theorem conclusion : AffineWireTree.Solves t9156 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9156

namespace W113Vega13.C00.N9160
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9160.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x15af1fc23cb9d888db3fa,0x110101000211,[.raw 2 0x35ddff5 8 0x133020131020904]⟩,⟨2,0x4f517188279f322f5a20e,0x110101000112,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,0x12ce67d9e163da1caac78e,0x110101020001,[.raw 2 0x35ddffd 12 0x13802013601320131020908]⟩,⟨2,0x30834e00e0a301b921e94,0x1001010121110,[.raw 2 0x1f77757 12 0x13601320131020908013802]⟩,⟨2,0x12aea2e978f7df000131bc,0x110020000111,[.raw 2 0x35fffd5 22 0x139027d36193519307d2b012704263c183217029311]⟩,⟨2,0x843953f5d99fe306ab92c,0x1001010121100,[.raw 2 0x1f7775f 23 0x1310209040a3805360a330a31052c061d021902101411]⟩,⟨2,0x1c341cbd85f8f5661b9e,0x110101020011,[.raw 2 0x35ddff5 23 0xa3805360a330a31052c061d0219021014110131020904]⟩,⟨2,0x43bb2ef19dec729b83eb6,0x110101001102,[.raw 2 0x35ddf5f 21 0x1340205390531052c0a22021d0419021802130f11]⟩,⟨2,0x717e332195275e5b8d580,0x1011021000011,[.raw 2 0x1d7dff5 27 0x12b0246390f372836143505340f300420041c1c18021202114117]⟩,⟨2,0xcac1850cc36affd1be1e,0x100120111100,[.raw 2 0x37df55f 27 0x46390f372836143505340f300420041c1c18021202114117012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9160.length) := [(0x17b412110a77052204db56,13,51),(0xda400dada8729117d04dc,13,54),(0x12c243cb5725939e0e53ca,14,44),(0x8fab10d6015fbbddf958,16,35),(0xd06d9e1eb8ee78f6a4f08,16,44),(0x2bd03991277f1da9206e6,16,54),(0x78d3039cb98995830440,17,17),(0x1157fa211121af430aa8f8,17,19),(0x9bc4a684a761c07dc878,17,24),(0x10ba259e0f7daa8c199b8,17,29),(0xb8814933d0baf1192e62,17,39),(0x17fd124aa59c5a4c18dd14,17,49),(0x5e0fd4e2bd43b41a4de4b0,17,57),(0x4618ca6030adc2458f5b0,18,29),(0x3943505c86ae4849ab17c,18,34),(0x22ff4f68bd13f191f00004,18,35),(0x15ad631d8310a83721e33a,18,44),(0xbc909631056ff5632cd34,19,29),(0x9262569fa601573f188,19,39),(0x1c27c4296b403298e36e6,19,48),(0x11991d245699c1fb9a6e44,19,49),(0xcbd42813a58ca2e2438c6,19,57),(0x70bab37b32211d08d842,20,39),(0x122dbb31262d02f51684a2,20,43),(0x75ae222224c9989ff99e6,20,52),(0x8ee45e5e5d990ae67cb60,20,53),(0x474b92cb4d49a18e9c682,20,55),(0x26e5895e5221739fd24914,20,56),(0x1e7e8858fdf956b7331b9c,22,54),(0x70f3e4c2837d19dc20e24,22,57),(0x26c6813a5186413a10f4e,23,43),(0xb74289b8f5c20614761d8,24,24),(0x492a45cd67b864993affc,24,39),(0x66a7c070521bf5f368948,24,49),(0x8a9c02059af47bc764fc,25,39),(0x524401330cdeb3597ab6,26,39),(0x1ff9f29f52564801ca0c2c,26,49),(0x10d38464de020e0d19f0be,26,54),(0x3b9fbce6038010ad2014c,28,35),(0x7c40433a23e28d7d177fa,28,56),(0x4c2c07b4ec7d514ae1f4,29,39),(0x2f1d82ff92c6e584a288,29,42),(0x615d798fd589a8ed4dad6,29,55),(0x13e89b74c9c06b82e984f8,31,35),(0x666f6532d6272a7d4f58e,31,49),(0x18e78bbcf9bbccf635e1e0,32,36),(0xfdee1e52c5195d33e136,32,39),(0x14691ea68c78cdf37121c8,32,52),(0x4c0f3e002c021743e762c,32,53),(0xa71f5ad513f06a33202e,32,54),(0x15dfce775a19ab237009d6,32,56),(0x3acb93802e1b74fb29fe4,33,54),(0x296cb57e4d11478baf3c1e,34,48),(0xbafc0094fef87e4f360f8,34,52),(0xa34ecf09e64e7815de017e,34,57),(0x5fcf47046bf43aecc1fd2,35,40),(0x6ef9a622d531332e29060,35,42),(0x155ee9d7e8df11389908bc,35,57),(0x119e765efe187f35fca9f4,36,53),(0x2ed76febc80e98c628e,38,51),(0x35c859ed33334e47e10a,39,47),(0xe7a07b652f060a11cdd2,39,49),(0xaf7818cd3d59f817aff7d,39,51),(0x1b4f73fd0dbcb421517ef,39,54),(0xcc1af7baa2e1cbbf47fa,39,57),(0x183266a6779e197bf3de8,40,44),(0x19c942c95c98ddfcccfce,42,44),(0x8455abdf415e9db9833e,42,48),(0x192bd4c06a9e7a03de6768,43,43),(0x43f43d3315fe1df1aeceb1,43,53),(0x2ebc490f101daeea0e47c3,44,46),(0x20979e22651ad738b58396,44,48),(0x4f15dc5e7973f8934d1b1,44,52),(0x249ad95b3e145e3c0c0833,44,57),(0x1e7f4260e4d7e64dbc22e0,48,51),(0x25bc40d8f1a441117b8818,48,52),(0x112d1ede96c7de1b3d11,48,54),(0x1805d62df869c200127811,48,55),(0x64c941d74d21f6e84527d,49,51),(0x1e7f1c496271eca23177c8,50,55),(0x4a26721baa372f877cd87d,56,56),(0x974181ae33ab1083c445ca,57,57)]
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
theorem conclusion : AffineWireTree.Solves t9160 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9160

namespace W113Vega13.C00.N9162
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9162
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9162.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x723ae42f20deafcbc324,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020904013302]⟩,⟨2,0x1cb38ca4127042030e92,0x1001010121110,[.raw 2 0x1f77757 10 0x1310209020106013802]⟩,⟨2,0x1badbb84398d8eff1d084,0x110101020001,[.raw 2 0x35ddffd 10 0x1380201310209020106]⟩,⟨2,0x1103814bf570d4aa9f580,0x1001010121100,[.raw 2 0x1f7775f 23 0x1310209040a3805360a330a31052c061d021902101411]⟩,⟨2,0x146a2ffc0905fecf576b6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,0x10e3b967f7a17e32aac12,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0xb1f58592354b84402634,0x110101000112,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,0xc0d43c32834f6fc638b0,0x110101000211,[.raw 2 0x35ddff5 8 0x133020131020904]⟩,⟨2,0xc50b704bcb658e5cbac4,0x120100111100,[.raw 2 0x37df55f 19 0x53a0534053114220420041d02180f0f012b02]⟩,⟨2,0x3ececaf30139bc710fe4,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xcf5e161d50ca2a642a3e,0x1110020001110,[.raw 2 0x15fff57 32 0x13a02193601c83519340a2c022a01a0241e22201d0c1b24181217061401e619]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9162.length) := [(0x2f808328383d4fc32e188,1,55),(0xe91ad92bc4afa117991c,14,34),(0x525b76c3e532de96f7d8,16,35),(0xa2442caff42228da85e8,17,19),(0x354cd1bbba366beaf2c,17,34),(0x49f87efbbf158b6676eca,17,58),(0x83045fe6a57ad8e287128,18,35),(0xb94fdab6933fea415c82,18,54),(0x1871ab41adbc470970dec,19,29),(0xab3508b08ccf3e77f810,19,57),(0xf74827379ebeddd38bbc,20,53),(0x6f84ac83c159a187138e,20,55),(0x25aabeadd99552f19f638,22,35),(0x28db1dc7dbb5ad47aee6,24,39),(0x1aeaa545dc9a6edbb01b0,25,35),(0x780cf63f4f4cbce4adc8,25,44),(0x40faddd65f6731e5e9dea,25,51),(0x1bedf7aae8ce3b7c32102,26,55),(0x2e1531857e7f222fd58d8,26,58),(0x90c37287a3ac488e4d678,29,34),(0xd08ecdd80a30d1f1934,29,42),(0xe5cf2d84fee78a4d4f3a,29,48),(0x55f82a56313e932263f8,29,55),(0x20c62e223461772e2acd4,29,56),(0x202928539722522107822,29,58),(0x5e8f7743dd8067a96f6b8,31,35),(0x71c9712c07d6296fa0100,32,34),(0x23edbf09719b7bc1f0c84,32,56),(0x3d93d8782b08dd246de00,33,35),(0x68e97cfa048dd394e312,33,55),(0x7417fb4166ca37dc8f08,34,38),(0x54f3cea045a4e8f23ec6,34,39),(0xd273fdb78ef4a9a901766,34,49),(0x1d586661d23e6a5991610,34,58),(0x1eb7c0205c9d59805f2,35,40),(0x307a6fd90aacd239cc18,35,41),(0x8072f6c713348fde4f74c,35,44),(0xb8ec45eb62afa64430010,35,45),(0x4cf5c201af59a0b0c2154,35,54),(0x4fe812efb6763c179c26,36,39),(0xcb3173c8f7229314f4ac4,36,52),(0x3f9864bc25bad982986e,36,53),(0x1850d20d377deff7c06,39,39),(0x2417746bf425af169f0,39,42),(0x65049cff907dabc638af,39,47),(0x3f406d8bdf1cc2b27785,39,50),(0x5db4c4f502b416b444db,39,52),(0x38c792325e619c36d0d7,39,53),(0x1798059518eec4dedfc6,39,55),(0x4087fc370429f5fdbf50,39,56),(0x86decc1a1deeae109ce8e,43,44),(0x15e6ae3c2237d9c97c590,43,52),(0x55726ce2077f78b6b0bcc,44,44),(0x525803fa6895d750f382b,44,48),(0x392fe3b8090d11ce20021,44,49),(0x7409563b6c4f6adf5e811,44,53),(0x614fefdad10731ae41acb,44,54),(0x9fa472d5f2ea00d14fa9c,44,55),(0xa31c0936fa8f80b04d507,44,56),(0x2abe626d9c2dc0e3814d,46,51),(0x2135a57ff44848db1c0ca,47,51),(0x48545873fadf2bd5230d9,47,52),(0x1ca99eeed44dceeba595d,47,53),(0x1c69995478971d2762878,48,54),(0x503138e418270f1299350,49,53),(0x7097343c1a668c46ba1d7,49,54),(0x9de6d76ad41d7fea5a5c8,49,55),(0x39fa2cfc0a3d3c7bff814,50,55),(0x2dee2a7c8d0f08ef132bb,51,53),(0xbcbbbb6532cf99fc805ed,51,58),(0x233b83825a0e4e7b0dbb,52,54),(0x1217febc6036d86cfbc3a7,52,56),(0x738898f51b57f4c89c7c9,52,58),(0xe333df9614a4f9f0ebbf,53,53),(0x13b2f603fc96f4e1cb7d5,54,54),(0x69192fc34ca3cbcba522e,54,57),(0x404879eaffba585f1325e,54,58),(0x1cdf712a4a6984cbd76c7,55,57),(0xb9594b21dfc38d8e9e9f0,56,57),(0x7a2f9015e9d518dcf55b5,57,57),(0x27d1f130fd48d8414ba52,58,58)]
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
theorem conclusion : AffineWireTree.Solves t9162 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9162

namespace W113Vega13.C00.N9164
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9164
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9164.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4575fe257f60fe49d217582,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13b02012b020b04]⟩,⟨2,0x6867c4d1208210c1389138,0x1001010121110,[.raw 2 0x1f77757 10 0x1310209020106013802]⟩,⟨2,0x29e58b40f08c6675f6b06a,0x1000100121100,[.raw 2 0x1fdf75f 31 0x13b027d3501c8317d2e7d2c03270226141e01961d141a140d01fa0b02ac17]⟩,⟨2,0x72dbc07f5cdfb2f4c56620,0x1000010121100,[.raw 2 0x1ff775f 22 0x13102012a01290128012701261421461d141a01af11]⟩,⟨2,0xfa263aa0e699458363d7a2,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020904013302]⟩,⟨2,0x342818cb3429fe2806ad35c,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x13196fea41f7e29e9ca6d64,0x111011020011,[.raw 2 0x3575ff5 31 0x7d3501c8317d2e7d2c03270226141e01961d141a140d01fa0b02ac17013b02]⟩,⟨2,0x2709f1fdb7f180be5795c4e,0x110101020001,[.raw 2 0x35ddffd 10 0x1380201310209020106]⟩,⟨2,0x24423442600406cda17aec,0x120101010001,[.raw 2 0x37dddfd 14 0x13802013b012f012c022302090a]⟩,⟨2,0x1b25cc604fcfabac062aeb4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,0x9ab25173a515c804b5d918,0x1010010001112,[.raw 2 0x1df7f57 12 0x1330131012c06013a020b04]⟩,⟨2,0x3a6db31ca4bc41b846f096,0x2100100111100,[.raw 2 0x37df55f 8 0x13b020b04012b02]⟩,⟨2,0x5d3ddfb392da8f0efa756,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x2d428dfa5a8ad4d13e18a12,0x1020010101110,[.raw 2 0x1ff7757 14 0x13b012f012c0223080138020904]⟩,⟨2,0x3d0c8bbd5c1abde5fd69f0,0x1101210001,[.raw 2 0x3f5ddfd 14 0x13a02013b012f012c0223020b0a]⟩,⟨2,0x12f588d3b691d80c22e88f6,0x101101210001,[.raw 2 0x375ddfd 14 0x13a020b04013b012f012c022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9164.length) := [(0x2dd14e71277763db0f13b90,13,35),(0x14f6075f572f7cd578676de,13,52),(0x3e44c6f261d02978d79cef4,13,54),(0x3f70c8d228537ef0a09b970,14,14),(0xb036d24af3ab3d59aafd770,14,35),(0xcf718a58fe4996d0f325e,14,52),(0x1906bce38a1e5882f45fa68,15,55),(0x651e5d1eb149027a540b35e,16,49),(0x1f9ebab792b98653c6586ac,17,19),(0x261863fe7d850c04b481020,17,48),(0x4f5959918ef186e28a9862c,17,54),(0x1eef09208e32293748b91cc,17,59),(0x8c7be2300423a09db830c12,18,49),(0x1dc3c8a3e160181077f940,19,29),(0x214467030d8e31ac122318,19,44),(0x2cc36bd0b8543a1e60270,20,39),(0x3a40309c4ea0b5200984b92,20,47),(0x2c8c728c8a7f80304605006,20,49),(0x12e2571aa6e309085c2d592,21,44),(0x29f9606eb66aca7806edbd2,21,54),(0x57206be5de8bcfcd2e250c2,22,49),(0x1086c95050e727747060ec4,22,54),(0x3a61f2c68257deed97bf02,22,55),(0x507966dc4b7ccfea4955e0,23,35),(0x101df9e6181206c5f44d8ca,23,49),(0x439411b4d59dfd50cee8570,24,34),(0xb117d0cf91502c545af28,24,39),(0x18d1fbca72eb8f7ce541e0a,24,55),(0x5033bb86ecdecffc7e31d62,24,58),(0x236fa1a4ab48e37ecfaf36c,25,26),(0x537e0d5ecffdf5087995b0,25,29),(0x263afb8ed4848feebc330b6,25,44),(0xb2e543c70cacb2870b27f28,26,35),(0x272f4ee47303d247eec0f68,26,44),(0x43eb367e883e08c0e143706,26,55),(0x2c6446906fa7e43ea5d9066,27,47),(0x24a64ac95d3bf6ecff8876a,28,53),(0x147a5dbca25f32b89237ac8,29,29),(0x1a23fe8f80094f44f7b3dc,29,41),(0x1100b2dd67ae5968b8f6ee6,29,56),(0xc3ac442634f5ae6b67778e,30,53),(0x194859454619329ef4ec520,30,55),(0xe396bf77542abe3e3b47b4,31,46),(0xdcc079b1bc13ed0b4a8166,31,52),(0xb91587e497fd704c3846da,31,55),(0x7c33af66c609ea318d1fa,32,39),(0x72ad854f63f4e6544b9d98,32,44),(0x2b86020d04c1b386534ef2,32,53),(0x264fdc649467012a6919db0,32,55),(0x7eea09724842fe9d2d9804c,32,56),(0x74ac0a8de2dda24d6b07a24,33,44),(0x6d1ce08e36ebf726859b0a,33,48),(0x393f1eb82d8ff2eb495894c,33,55),(0x15b7b6f406adb39b1f33474,34,39),(0x41d84426af6fd2256eaadc,34,41),(0x2603bd24c7614d2d331a090,35,40),(0xeebf713cc924c19d2030a1,38,44),(0x73d42a29cf28fd01bdc3dc,38,52),(0x1ed5083cd46957a84c253b,38,53),(0x289b5da4edecbb1d214147,38,54),(0x6bc00b9fa430ab84bcd514,38,58),(0x674c7b1094d173db7e208,39,39),(0x42b405c0144a0cd6adc79b,39,47),(0x864b79a7663e6341b99d03,39,49),(0x9b9f8cda9250af517d4eda,39,50),(0xa47373ad95f3fd368aa4d9,39,53),(0xe28ecdc6554d11c92790bf,39,59),(0xf6c468dad6c8bf946af156,40,44),(0x43929b7e41121bdd26e260,40,52),(0x37cb113ae962e5ec04c61d,40,54),(0x6438f5e79849cb3f0ed4d3,41,44),(0x4a36fbc926a869483072e6,41,54),(0x2529c69d63e336e71c798e,42,46),(0x6925eed4df6e8f3d42d9c2e,48,54),(0x1ec6a8e1775c1a6c4277987,53,53),(0x120a2dac40399e1299df52a,54,59)]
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
theorem conclusion : AffineWireTree.Solves t9164 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9164

namespace W113Vega13.C00.N9165
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9165.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xa7d1c561ef5eb8eba3f5c,0x1010010001112,[.raw 2 0x1df7f57 12 0x1330131012c06013a020b04]⟩,⟨2,0x42fcb747645421d39e09c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,0xd101f935c45f4ca55e1e0,0x110101020001,[.raw 2 0x35ddffd 10 0x1380201310209020106]⟩,⟨2,0x1ac042205b1156b17d81c,0x110101020011,[.raw 2 0x35ddff5 23 0xa3805360a330a31052c061d0219021014110131020904]⟩,⟨2,0x105e5ad94bfc3465cf24c,0x111021000011,[.raw 2 0x357dff5 26 0x13b02018231012a01d22414210a193e180a170a100a0f029d13]⟩,⟨2,0x139dce0f00f236038a344,0x1001010121100,[.raw 2 0x1f7775f 23 0x1310209040a3805360a330a31052c061d021902101411]⟩,⟨2,0x35f2a567fe9b0e5166404,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020904013302]⟩,⟨2,0x8fdb1ba94faed1dcb5260,0x1000120111100,[.raw 2 0x1fdf55f 26 0x18231012a01d22414210a193e180a170a100a0f029d13013b02]⟩,⟨2,0xffe14e135a14a124730c,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9165.length) := [(0x33f1f6d6a807b3fb288b4,13,54),(0x4dc92e7e2e7b94af0827c,14,14),(0x819a21863c1a2211fa490,14,35),(0x1515dd9636f14855bb04c2,14,44),(0x593c9896bd52467dee1f4,14,54),(0xf694af4338da4fcd374e8,14,55),(0x7509d29934b53437e67ea,16,54),(0x27a24ba59147c458042f8,17,19),(0x20e6e33df4f20a7ba2360,17,48),(0x9f54a8dc41a40df1bf910,17,49),(0x1327858e2bc998c5338e4c,18,35),(0xa4183245c900b4d228520,18,44),(0x13790c3dd0a207d5c9a6c8,18,49),(0x498eddfe7fcc18056cd40,19,19),(0xd4446bfd00055a48dd70,19,29),(0x42f682304fb7fc2824a1e,19,54),(0x35c55d03f222bfe565b4c,21,54),(0x3066b7c77939303a61d4c8,24,36),(0x23838efc6c82faff6092c,24,39),(0x13924a0be27d8e4db6b70,25,25),(0x62df91fd957680def6530,25,49),(0x847f0cd1c9c21c48bd3b2,25,54),(0x2824a857e3fe0146722452,26,49),(0xa4e4d1ecc9b136c0d0a6,26,54),(0x3a26fad125961449048bc,28,44),(0xf10924eec489d7432ee38,29,34),(0x1974390141292d37ed5b84,29,55),(0x11e02eaa8602706feb6d00,29,57),(0x7cc977c272a23f3e82560,29,58),(0x1f1db9f6cdf20eaefb3780,30,34),(0x3d9f5f458de07e3d71df8,31,35),(0x11b2c04ccaa0214e0c83ec,31,44),(0x184739409d464d6a36a820,31,49),(0x28b2cbdec77d2072b398d8,32,36),(0x5b39611e6b84e43cf70,32,39),(0xa87b653ec1969db140640,32,44),(0x42114a670922765fc3d88,32,52),(0x188ee8f72e9efc197f9eea,32,56),(0x426d26c18d4aa28169a3a,33,44),(0x929d0629245a67a03d618,33,51),(0x212233b7bd2d77445e48c,33,54),(0x631ff16d265410b64b64,34,41),(0x25bafe0f660463e85c86e6,34,56),(0xfa836eb497e8d0f602014,34,58),(0xac9bf9c30ff8ef1da236,35,39),(0x2a85427d7b8eb9aa6fe54,35,40),(0x23ab2e515405477e13f86,35,42),(0xb9c18d959d921b3ca58ea,35,46),(0x4278c4be2f758094822b46,35,52),(0x428718b770a57c2fa75ae8,35,59),(0x20464fa09d4ffbfadd6,39,39),(0x369fc268aa8c94c11d7ce,39,46),(0x275f00c5631d04e22892,39,47),(0x173a84d87ddeb0f90a19,39,49),(0xbd9213f8f2ecd8b0b292,39,51),(0x2b5a24670a2eb1b1a94dc,39,52),(0x1a5fe1ab9a86c47cd0e99,39,54),(0x18e494c5718e722595c60,39,58),(0x3132ea6e0b20d3dc571a,40,44),(0xc3fb27874ed7c85ea9db,42,44),(0x64fc4d0eb79d8e81ee22,42,59),(0xd00345860f56b17b0c440,43,59),(0x6075373a1c681b3ee7bec,44,46),(0x24e4bf376e97a49326f0c8,44,52),(0xad127a1751f723e7971b2,44,53),(0x231fdecde6ea5b9ab5089a,44,56),(0x53b2ae49b5da9c349e0282,46,51),(0x15d4c94c300aceaff50eac,47,52),(0x7d41b75a4bf4687b0100a,47,58),(0x1e7fe760fcfbad177a73b4,48,52),(0x1ef488b0564e0fa6728449,48,54),(0x23b25c788894d9dd6825a2,49,52),(0x1a45f41f6330d250563428,49,55),(0x32de0631f5d42972457b4,49,58),(0x14a31a381de2f73e17ad9b,50,54),(0x11f374bb8bb0f98854021,51,51),(0x1a71c5d2081605258daf6,52,56),(0x2ef68900463af154b08e,53,58),(0x15378790f9e8898c1bdf7f,56,56),(0x2cf8f0827113bb5f5e741d,56,58),(0x1e8d03c79ade65ff97efb4,56,59),(0x11e1e21d7b73a5ca048088,58,59),(0x2fa276a017026b581f9d0,59,59)]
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
theorem conclusion : AffineWireTree.Solves t9165 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9165

namespace W113Vega13.C00.N9167
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9167.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6356e306111676bba0338f4,0x1001010101120,[.raw 2 0x1f7775f 19 0x138020539053014240a230221061d0219140f]⟩,⟨2,0x6537cde6d2cca3a36b1d332,0x110020000111,[.raw 2 0x35fffd5 22 0x139027d36193519307d2b012704263c183217029311]⟩,⟨2,0x45266ff15cd381ecf0c830,0x110101000211,[.raw 2 0x35ddff5 8 0x133020131020904]⟩,⟨2,0x11d42dc63038ff4c799f616,0x110101000112,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,0x2add49bb7e630508c8a6058,0x110101020011,[.raw 2 0x35ddff5 21 0x539053014240a230221061d0219140f0131020904]⟩,⟨2,0x38070eb65c5951821a6660,0x1001010201110,[.raw 2 0x1f77f57 12 0x13802013501330130022208]⟩,⟨2,0x20ecb7788674e7c1917a51c,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b020539053805340531053014220420041d02180f13]⟩,⟨2,0xa3ac71b1ede994bb388dd0,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x2b698fb0ba4b6a836f584a2,0x120100111100,[.raw 2 0x37df55f 23 0x539053805340531053014220420041d02180f13012b02]⟩,⟨2,0x13652179d9473dbaf9bdef4,0x110101210001,[.raw 2 0x35dddfd 12 0x13501330130022208013802]⟩,⟨2,0x1e7825eb466f3806789114,0x1001020101110,[.raw 2 0x1f7f757 30 0x1380205d53905d53505d53004290b280784242821461d6e1b6e1807e815]⟩,⟨2,0x1261495ba8cd99c9094845e,0x110101001102,[.raw 2 0x35ddf5f 21 0x1340205390531052c0a22021d0419021802130f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9167.length) := [(0x4b619e6703b18d440217d0,13,18),(0x10419d4b37271627a21c840,13,19),(0x28b19309a34b76af2970a1c,13,29),(0x4031370feb93fb54431abb0,13,57),(0x53f80c10b38852542a60fc,14,19),(0x5c7a952f8974cb93e8eeda4,14,34),(0x86e4f2a97faaa999144741c,14,48),(0x3bf977e539763eb99c88398,14,57),(0x1bacbbd13ce254dae406b20,15,57),(0x350356cce018b920e1a8f74,16,49),(0x2bcb9387c3c9ec9f05374c0,16,56),(0x6bea9cfee4edbad4858b7c,16,57),(0x3aa2e07bee12ebe85bb55e,17,41),(0x27b83881581301d3d95b17c,17,54),(0x17a759a26dc50ae1b9c1bc2,17,55),(0x265ca9be5d29ff2ee7d6a92,17,57),(0xa6c9ea2d2fe03cfb76ea2e4,18,35),(0x22a8fe8b5c065c697655782,18,48),(0x506c1190b1cdb08783eb228,18,49),(0x468a7e2fc0527cc104cad68,18,57),(0x3ce4346abf820b45fc310c,19,19),(0x6a2d83b51ddbf75e8556fa4,19,57),(0xb90eddb40d97d01a5f2d084,20,36),(0x21ab6b9d9109c18f2942460,20,49),(0x5b83a3e88abe365c915d470,20,53),(0x85e3bd912d7bcaea8eb94,21,39),(0x131f9a04707614cd8bdd5ca,21,52),(0xa05fe3bac3e4fc025956b54,22,35),(0x567580e221bc2693a7c3690,22,54),(0x680d332f6e81a492ec86d3a,22,55),(0x68126aa32e3304cf859932,22,57),(0x9474f8f4476cee21029f062,23,43),(0x4b0b9c35050a0cdde74f70,24,25),(0x6364300b32f5e3630365e8,24,32),(0x84a8c17a311eae9d7097714,24,36),(0x535bb70e90fd2789c49980,24,39),(0x4c18020bc5d8d2d027b5bbe,24,48),(0x6d8730a558e06bf34e6fe08,24,53),(0xc37f65d2d2f49cdff4657c,24,54),(0xed55638358b4c00d509984,25,44),(0x42de1c8300d483d6ca3eaac,26,35),(0x63116eab9b95561858b5dfc,26,49),(0x886f126eb2efe25df7a00c,26,57),(0x5ac0ee84f2b34234a87f126,27,48),(0x3a65d12d167e715aef6f22c,28,49),(0x170464f925d7118c8709740,29,29),(0x338903f1f22b6b63cc8cd2,29,41),(0x923ba8b00405ad434dd7ee,29,42),(0x273460bba207cf7f84c8380,30,32),(0x6b1f69c6adfc4336ac93ae0,31,35),(0x2ef7870dea77cbd8e1ee08,32,39),(0x16e0e26fc04ebf956453306,32,52),(0x26cce3b40cc5158da1e5500,32,53),(0x1040289a7f8531f08fa8c810,33,36),(0x956b961fc3865a2b993b9fa,33,48),(0xb5c254b7538aad4f667ab0,33,51),(0x8836f3719eebd7da627e40a,33,57),(0x189ec0cd79678e182d954e4,34,38),(0xd213474bc6e636ef65ebee,34,40),(0x34adf8c7de8fab049692c,35,40),(0x2acdcd730e783b6c8b607be,36,38),(0x1eed11512443ef160f1717,39,49),(0x19bc705f95d84ea81c0f984,39,50),(0x13b626267feb22f647269e4,39,51),(0x7b4fde22148fa194dce277,39,52),(0x57406bc2f3b44866f255e5,39,53),(0x114fd6129b2f731396123eb,39,56),(0x64715340a0de47160eddcd,40,44),(0x8358822948081471eec480,40,52),(0x45daf4bb9763c49ede61ae,41,50),(0x2c4377edc128b8b82565c7,41,52),(0x105618db774c2beec9ce98,41,56),(0x1dce8a2fc657d367dae2ed,42,43),(0x51f0857d3b3b92d973ec40,42,44),(0x39e1c5ae61e2e2a883d56,42,56),(0x99e240c152341e7b019eddc,43,43),(0x97e9c2d00b088c31ec4754a,44,44),(0xbbd5338960d1af9c177d53,50,54),(0x607d0f27ba3e44667bb205b,53,53),(0x22da95166a0004df2482003f,57,57)]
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
theorem conclusion : AffineWireTree.Solves t9167 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9167

namespace W113Vega13.C00.N9170
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9170.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x20dd78142052b83e611b718c,0x1001010101120,[.raw 2 0x1f7775f 23 0x13802053b0533053105300a240a220221061d02191413]⟩,⟨2,0x47a6a3c196fae76ae1087b4,0x1001010102110,[.raw 2 0x1f777d7 27 0x138020a3b053a0539053614340f310530052c0a22081d02181417]⟩,⟨2,0x11b7d17604628e2a7a21037c,0x1021010000111,[.raw 2 0x1f77fd5 25 0x13202193b0f3905360a30052c1e220c20021d021c04182815]⟩,⟨2,0x18276a7608272b22da345504,0x110101010021,[.raw 2 0x35dddfd 23 0x53b0533053105300a240a220221061d02191413013802]⟩,⟨2,0xa76ea5f787d6dceba92952,0x110101012001,[.raw 2 0x35dddfd 27 0xa3b053a0539053614340f310530052c0a22081d02181417013802]⟩,⟨2,0xa52439a449ffb43f3e33ac2,0x1011010000112,[.raw 2 0x1d77fd7 10 0x13202013a0136013406]⟩,⟨2,0x10df355e40a72e1d0684097e,0x110101210001,[.raw 2 0x35dddfd 31 0x413b01963a233978331e3001296e243223462230200c1d161c01cd19013802]⟩,⟨2,0x44187dec646e48c281625cc,0x111021000011,[.raw 2 0x357dff5 28 0x13b020904018231012a01d22414210a193e180a170a100a0f029d13]⟩,⟨2,0x1b4bffed08cb6dfe276c6b58,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,0x574da68435515a9b36111a2,0x110101020011,[.raw 2 0x35ddff5 25 0x53b0533053105300a240a220221061d021914130131020904]⟩,⟨2,0x1db1cdf98562cbc31a4021a8,0x1001010121100,[.raw 2 0x1f7775f 25 0x131020904053b0533053105300a240a220221061d02191413]⟩,⟨2,0xbf1428133e759511c3980ee,0x1001010210001,[.raw 2 0x1f77dfd 25 0x13a0205381e3605342333052c012714230c20061604144115]⟩,⟨2,0xbedc4e3891daaa29d6259ac,0x1001010110002,[.raw 2 0x1f775ff 27 0x13a02373837366e34018733372c01272a210a1f0a160a1202a715]⟩,⟨2,0x1dc9099e5669c97bd16d49c,0x1001010120001,[.raw 2 0x1f777fd 19 0x13a020a3805310530052f04210220041d0f0f]⟩,⟨2,0x4c74a1f42d505bb9482fef4,0x110021000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x4eb609e3a4d6e571032f04,0x110012000011,[.raw 2 0x35f7ff5 25 0x13b021439053805350a330a32053102210220021804111915]⟩,⟨2,0xd54a90c02c8355e0af0a4a4,0x110101211000,[.raw 2 0x35ddd7f 29 0x193b0f3905360a30052c1e220c20021d021c04182815013a0138013306]⟩,⟨2,0xc7b28fcfec5a81927a59920,0x120011000011,[.raw 2 0x37f5ff5 25 0x13b020a39053805340f320531053014220420041d02180f15]⟩,⟨2,0x24b2ef3824c7d78c8115efc,0x110101001112,[.raw 2 0x35ddf57 27 0x373837366e34018733372c01272a210a1f0a160a1202a715013a02]⟩,⟨2,0x388312046ee75c0ee00bf9a,0x110121001110,[.raw 2 0x35ddf57 21 0x53b0a380530052f0220041f021d02180f11013a02]⟩,⟨2,0x1ce8380674a62b76630c43c,0x1001012111000,[.raw 2 0x1f7757f 10 0x1380135013006013302]⟩,⟨2,0x98658cd48a29a1f98785d1e,0x100121111000,[.raw 2 0x37dd57f 15 0xf3b05360220061802120a0b013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9170.length) := [(0x6f6a64822c4c21574ceb188,13,19),(0x14f2198dff04dc241d048e5c,13,51),(0xfe7e9cb0874f19d0d3fc2e2,13,55),(0xba71cbcabc60c65ac837004,14,14),(0x25bde5571b09a78696894f0,14,19),(0x19de4bf54eb8d305d5a28368,15,51),(0xaa3d3acefb13b5e64375e7e,15,55),(0x1159d86f4ab0e5b928aa3f64,16,50),(0x22027fcb33cbe6a7437a3632,16,52),(0x1f4241cb01c18848bdca68f8,16,56),(0x36ff5db814d07dcad2185938,17,48),(0xc759fe07d9e02a9b9caf69c,17,49),(0x52b1a1a1a3d4f960d05baa14,18,35),(0xdbb26b6cdf6bbc1063f406a,18,44),(0x36cba1a550c1f4fe0fd424c6,18,48),(0xe0cd31fd46e20d446f26d8c,19,19),(0xe9a4e193a8e0f1cc1864fdc,19,26),(0x29e2ea7c3d378577728e3738,19,29),(0x2312aa0e944b4f8ffaa7d51c,20,36),(0x3c513354eba82df2b69998c,21,59),(0x226ea0fab241eacf02c8a596,22,44),(0xe91a2978462cc6203fbdc16,22,55),(0x466ed55b7ac6ddef0c531e56,22,59),(0x1547a759df6276bcc86ebcfc,23,34),(0x1547a759df6276bcc86ebcfc,23,44),(0x17f02e8ca09335f7d9ecad8,23,59),(0x2264bd2bc5f020cb145fda4,24,29),(0x140f2830af2b39c33c9602a,24,39),(0x5a64038af87d4d44252f3cd4,26,34),(0xb99324c51d7030bba26c7156,26,49),(0x244adeb9802e8031d14a94e2,26,55),(0xaa3d3acefb13b5e64375e7e,27,48),(0x3be5252953ccef4cb1ad26e,27,59),(0x119e7771b978434331dd60ee,28,58),(0x44ba966ae34e3fe35ad78ac,29,41),(0x2f88066400fb5f3bfe6c7f2,29,42),(0xa882c3c31876c7d5210c8c8,31,34),(0x1176b735f5449b591b77bbe,31,44),(0xa6d607d089583927bfc9246,31,50),(0x153c97932ceb572f8df8e780,32,32),(0x178360cf2a807a46c49d6f2,32,39),(0x1143bec74a25352200554104,32,52),(0x169dee8d63749bf7d1b2a3c8,32,55),(0x7f63b8516cd8f346d6dc774a,33,48),(0x1be787efd3b6f23996075d88,33,49),(0x2f45a28e60d2163e17c0ebaa,33,51),(0x3042e61821f09de3e4fe2d44,33,55),(0x802ed09f6eb95039ca2d9182,33,59),(0x4c828411771667db3e4f5c4,34,38),(0xc48f2aa70d29a03a4b723c6,34,39),(0x76c8a8f5ddfe2a421f55820,34,40),(0x1b1741735c545b32228a1622,36,38),(0x9a5154e2c1a2d2c46a52f74,38,59),(0x813a6036bfcf273845dc30,39,39),(0x1363d420258db854a65df6,39,42),(0x2a5754401a2bf2aaa7c7e6b,39,57),(0xaa66f94d6213646b796d337,39,58),(0x3243ca5cb3ebb7a20841197,40,52),(0x1e1c71ac419ab15dcba7e6d,40,57),(0xa6008924dc5af754baa8317,40,58),(0x57f1069c2a31a6085cec01b,40,59),(0x95c04adc08f896a47021f96,41,52),(0x550d156530ede7da7d14b23,41,57),(0x155cecaf76282ece064edb3,42,43),(0x1523ac695bccf5dd6ab6940,42,47),(0x12ab5d6b3fc3896e37e19273,42,49),(0x50af5982e8362a3278d5875,42,50),(0x46017be1eb8e0e35757e987,42,56),(0x414de1bc16a20242ed8eaae,42,59),(0xfea93502c7b42ae49138895,44,44)]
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
theorem conclusion : AffineWireTree.Solves t9170 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9170

namespace W113Vega13.C00.N9172
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9172.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1c8813b0c8ce25799674db14,0x1001010101120,[.raw 2 0x1f7775f 25 0x13802013a0136023302310130012e012c04240223021d0515]⟩,⟨2,0x4f7f4808488ebfacda96baa,0x1001010121100,[.raw 2 0x1f7775f 29 0x13c013b013506013a0136023302310130012e012c04240223021d0515]⟩,⟨2,0x15f1aa6e891513d473b7eb06,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,0x157ef9cb8ba27af93165d4a8,0x1001010111200,[.raw 2 0x1f7757f 10 0x13c013b013506013302]⟩,⟨2,0x5624a70d779e4207497e462,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13c013a013306013902]⟩,⟨2,0x873c8cb7570e7e40e659090,0x2110010001110,[.raw 2 0x35f7f57 10 0x13c02013a0139013306]⟩,⟨2,0x123e7fd5a8438e087ecb8658,0x110101010021,[.raw 2 0x35dddfd 25 0x13a0136023302310130012e012c04240223021d0515013802]⟩,⟨2,0x1535878b9f2724660132d406,0x1001010110002,[.raw 2 0x1f775ff 27 0x13a02373837366e34018733372c01272a210a1f0a160a1202a715]⟩,⟨2,0x9f11afa3524c7b1b956b5f0,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x13a020a3c053905380536053505340f2f052c0220041f021d02181919]⟩,⟨2,0xcbadac639f2fc7eada632d4,0x120100111100,[.raw 2 0x37df55f 19 0x53c0534053114220420041d02180f0f012b02]⟩,⟨2,0x157dda71e41e11a97a98f3e,0x100101111002,[.raw 2 0x37dd57f 10 0x13a0136013406013202]⟩,⟨2,0x14fffbd7ddd898f90808b04,0x110121001110,[.raw 2 0x35ddf57 29 0xa3c053905380536053505340f2f052c0220041f021d02181919013a02]⟩,⟨2,0x588d460d9b2b81ca1be0fd4,0x110101001112,[.raw 2 0x35ddf57 27 0x373837366e34018733372c01272a210a1f0a160a1202a715013a02]⟩,⟨2,0xfd2a3c4417881999d42aba,0x1100120101100,[.raw 2 0x17df75f 23 0x1370205380a3505330f31052f0a2c052b0220081d0f13]⟩,⟨2,0x4c9919fcbb2e3810c1d6f3e,0x110101210001,[.raw 2 0x35dddfd 30 0x553a2d340a300a2e012a0128052501d22401be231c202e1d019b17013802]⟩,⟨2,0x4bd634352a8539aafe136fa,0x1011010000112,[.raw 2 0x1d77fd7 10 0x13202013a0136013406]⟩,⟨2,0x8c071fc5409b57f954677ba,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b02053c0534053114220420041d02180f0f]⟩,⟨2,0x1fde57112dc6d949f50962,0x1110010001210,[.raw 2 0x15f7f77 10 0x13c02013b0135013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9172.length) := [(0x222bee6531d226b5ad24adfe,13,51),(0x29d7815b0e311bc95618cb0,13,52),(0xf49762c6e62b5e6814ab38,14,29),(0x1bd7d0520692dfce7387b9fc,14,60),(0x5708d6a67178e4ddc86f0d8,17,19),(0x33edcc8fc1e2bfc2e34c5a9e,17,48),(0x1ba4ff88aff77ddd371ac94e,18,48),(0x190f9d3c29d536f8d3e1547a,18,58),(0x8599f0e2d7e089ea56d01c8,19,19),(0xab20be7841b3679f6cbfa8c,19,29),(0x98055e312aca56bd03033c0,19,60),(0x3edda1c6d50c86f3b355b42,20,49),(0x39d8d246743b4626c674abea,22,55),(0x1deaec77b53efc6375d68072,23,43),(0x2d1d171a7e60bf49e3bf9090,24,36),(0x1d226c9a4050f257ff0692,24,43),(0xc787c27d78a293524dcc1cc,24,48),(0xbd7267c4b2ceb4e785c7f60,25,52),(0x114043d68e2368461756d7a8,25,57),(0x19ac94b1a750e97c721aebe0,25,59),(0x9ae02e06001bf928250a2dc,26,34),(0x8474f37a295f1836885efd3c,26,35),(0x567a1a9b4e877db6870c8f10,26,58),(0x28ff34566f23e816aa80241c,26,60),(0xdff283f6560c7b95f62596,27,43),(0xdc8bd8fc92cd73c14513f06,27,48),(0x91766fa567de2c3e6b2e2aa,27,60),(0x1a0f7bed22eb350f7e1cb41c,28,35),(0x2270efc8790875aa700854dc,28,49),(0x320187b92764a5328f1fe0c,28,58),(0x179e519279bc8a17149af990,29,29),(0x1252e4c1a8f671de6d54c3e,29,42),(0x1b67e2f3eedde9532d20ebc2,29,48),(0x53adaa704644009b4ada1d62,29,58),(0x1fd121ccb41e1e40ad3cc34c,30,34),(0xc0488ad4d734842559768a0,30,52),(0x1d3e794f2074cdbeefc230dc,31,36),(0x3471c873a54a96e1085abfca,31,52),(0x1cf07c101c9e1e7f39597c,32,32),(0x1a1afb2c7583cdd8064327c,32,54),(0x5accb11a66240b95f78489e,32,55),(0x4a6692482d4c0747e0200cb8,33,36),(0x6a893ddc5478bbce9a6737c,33,51),(0x4493db8791c302da1117704,33,55),(0x4f4ee161f263d50570e040c0,33,60),(0x16afcd7bdb695589dc11dd06,34,38),(0x6a2c12b1aa0b05f3287964,34,39),(0x1978a31b4a7bdae0b3af532,36,38),(0x203c55c98d29b799b85f1f5,38,51),(0x342eb97b8493f4d5d3b53b,39,39),(0x32cc769877435b061eb3b43,39,44),(0x16adbb23867a36cfeea71c4,39,49),(0x6e2177e52346a338d652ea4,39,53),(0x1e43b6da733587ab7300594,39,56),(0x2027440223415c1579f97ef,39,58),(0x3272dcdff705e091bfb52cd,40,44),(0x12562a27a2ea28b4d6fe0d4,40,58),(0x194922cfa71c6e16f33a756,41,52),(0x11310ca359716f684b5dd01,42,44),(0x73c32ef73e1d560c6039d2b,42,47),(0x10d25eaf0e6d1a49a7d43bf,42,49),(0x26d92858caf15b07c9d470a,42,50),(0x11aedf76628c60a4ab4e277,42,53),(0x376c6b19284337afccd7ba9,42,56),(0x26661a1057a7146536298d1,42,60),(0x4a6141905ab3833c3d88e0c2,43,44),(0x12f11fdb9d86c43fbaa8f214,47,50),(0x19ca1d79effb0f9ee652490f,47,52),(0x28a0b2a31f826e1ce041f0c4,48,52),(0x39639e085a01de176bdc94c,50,55),(0x14707cdbd91848389f6d7f7e,53,53),(0x739f4e9b6fa55cb072d5d171,54,59),(0x3339b429216c066cba211a6,57,57),(0x2bc06f8100f817311c3b5e81,60,60)]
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
theorem conclusion : AffineWireTree.Solves t9172 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9172

namespace W113Vega13.C00.N9173
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9173
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9173.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x964576d824b0fd8,0x1001010101120,[.raw 2 0x1f7775f 25 0x13802013a0136023302310130012e012c04240223021d0515]⟩,⟨2,0x2150c4877cf7380,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0xac20d8e058bd252,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020904013302]⟩,⟨2,0x171fb22b16ee230,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902012e02]⟩,⟨2,0x44513892bc7ba14,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13b02012e02]⟩,⟨2,0xf02818231e230b8,0x1110010001112,[.raw 2 0x15f7f57 12 0x1330131012c020b08013c02]⟩,⟨2,0xc8820bc4f5a9bc6,0x110101010021,[.raw 2 0x35dddfd 25 0x13a0136023302310130012e012c04240223021d0515013802]⟩,⟨2,0x11e01df8aa12d6,0x100101111002,[.raw 2 0x37dd57f 10 0x13a0136013406013202]⟩,⟨2,0x3c6a906c1e87b6c,0x1100120101100,[.raw 2 0x17df75f 25 0x13702053c053805350f31052f052e0a2c052b0220081d0f15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9173.length) := [(0x82e5fc0d665cb736,12,56),(0x197fd6932dfb207c,14,49),(0x2dad4937f0183e26,14,51),(0x87d44b703bfa4da,14,56),(0x14d8a2771982a738,16,49),(0xfe6db4f92436328,17,35),(0x11ad4cf628ef75a2,17,48),(0x1b2517a244c6f14,18,48),(0x19c413fb8c1fe9a,18,58),(0xafaa7a412b7b912,23,49),(0x42966197ac1bc8c,24,35),(0x10e887a4c54b6280,24,48),(0x2d597d850446bd0,25,49),(0x175e87f6d8d291c4,26,49),(0x619f39409d2633c,28,58),(0x18bc76656670560,29,39),(0x2fc8a62160ebb50c,29,48),(0x1a1bc2bbfc47774,29,50),(0x49a1de28ddfd457e,29,58),(0x27d01f159a8c52b4,31,49),(0x26f5959cbf3365f4,32,34),(0x431dd1cba09cfce,32,47),(0xf41c3be018e0534,33,48),(0x1d712edb582e75c,34,34),(0x334cf0f7e97ab5a,34,39),(0x2941347d180bcce4,34,44),(0x61ad7e8b7c4d3db2,34,47),(0x1beb8a9c573632da,34,53),(0x96d242bb1130444,35,44),(0x96a88077e7ef4998,35,45),(0x1085184d7a3625dc2,35,52),(0x487ea2cb0a4c8dd2,35,53),(0xfc2760d8e6fbd6d4,35,56),(0x37ecce48b2101b96,35,58),(0x3ea9db415cc4d252,35,59),(0x141c4146a7e4c302,35,60),(0x1dcc006417098b38,36,36),(0x418a007be729e260,36,43),(0x1a3e4ee9c0004348,36,47),(0x52e94cdaf7bfe914,36,52),(0x4e479b95ac092716,36,60),(0x216d6a3483d139,39,39),(0x4b84402ba0d7268,39,44),(0x31179024a18070c,39,47),(0x1b612a2611cd243,39,49),(0x2b8463225aa813f,39,53),(0x1523c4b838c85c1,39,60),(0xd9f2206a98fc0e,42,54),(0x3cb341673614665c,43,43),(0x4f73eb3e99bff3f7,43,49),(0x65f66e6f06ed8ba,43,54),(0xaa4833dd4a01849,44,44),(0x31e0f9a13764e99f,44,47),(0x1ed14570ba565a6c,44,49),(0x93e9c81e44928959,44,52),(0x58904e6b68906a09,44,58),(0x173315c245acba22,46,50),(0x1c1effb2c5e4095,46,52),(0x5876b90da15f3ead,47,52),(0x7f18e754886f24b0,47,60),(0x73f11bb7c7a9e6c4,48,49),(0x5250155d1142763f,48,52),(0x1e5e48e7172bb06f,48,53),(0x2880db5f40e32523,48,54),(0x5157003397d05b10,48,56),(0x3b8975d97802984c,48,60),(0x16f986dc6406013f,49,49),(0x3205f307e6473407,49,55),(0x11c51ce9a26b9f25,50,54),(0x100ba0a03d50ecf1,51,51),(0x4aed0dd560e254e3,51,54),(0x1bc2b2f32635f61,51,55),(0x17bb050108e77535,52,52),(0x4137edf9227b0719,52,55),(0x1146d625cc65aa20,52,58),(0x599f4deb9ef38ab,54,58),(0x1e62912372bbd689,55,56),(0x199b5bfff080dc51,55,59),(0xfccc134be8994bf,56,56),(0x3da7b10b69eb0bbc,56,58),(0x2cee607c067547e5,57,58),(0x227e1a6da885175b,58,59),(0x9570f2a1679431c4,58,60)]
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
theorem conclusion : AffineWireTree.Solves t9173 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9173

namespace W113Vega13.C00.N9175
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9175.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x984c769b9960f63f92df7546,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13b02012b020b04]⟩,⟨2,0x40a6f42748d8260f2e1aa9c8,0x1000100121100,[.raw 2 0x1fdf75f 27 0x13b0219381e353731322e142d1e2c01260a1e341d0a0d3c0b6917]⟩,⟨2,0x61ed2343202fbc543f1f7a2,0x1100100111200,[.raw 2 0x17df57f 12 0x13b020b04013a0135013206]⟩,⟨2,0x208877f47f5c35712bccf728,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020904013302]⟩,⟨2,0x11f0a93171664961c6167a94,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x749ef8ef895c09e3cf21159e,0x1100210101100,[.raw 2 0x17f775f 29 0x13702193b0a3a143505330532052f0f2c052b02200e1d021902141e19]⟩,⟨2,0xfcdee6ab12227a202d4aa32,0x111011002011,[.raw 2 0x3575ff5 12 0x13a0135012c020b08013b02]⟩,⟨2,0xa8c033b9874d95a3ba1be9e,0x111011020011,[.raw 2 0x3575ff5 27 0x19381e353731322e142d1e2c01260a1e341d0a0d3c0b6917013b02]⟩,⟨2,0x32f21d831acdf6ecb348d6a,0x111011200011,[.raw 2 0x3575ff5 40 0x2ac3606873506872e04f12c122a022904281f2707842307842201e61d501c058a0b0c8e1b013b02]⟩,⟨2,0x4b30994f7101d49adfdd7f4a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,0x214ec216a6656017e61b3610,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013a02]⟩,⟨2,0xd9d87320ed97f35d2381926,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x10bd73793b1068390cac63f0,0x100102111100,[.raw 2 0x37df55f 12 0x13b013a0135020b08012b02]⟩,⟨2,0x4377699881fe86caf8e83118,0x1001010201110,[.raw 2 0x1f77f57 12 0x13802013501330130022208]⟩,⟨2,0x23bf2201c467cfa69f2fe534,0x1011010000211,[.raw 2 0x1d77ff5 12 0x13202013b013a0135020b08]⟩,⟨2,0xf256ff020be94fa74ffd364,0x110101002110,[.raw 2 0x35ddfd7 6 0x13a02012d02]⟩,⟨2,0x28f32effa1c3e6c5077decd2,0x110102001110,[.raw 2 0x35dff57 25 0x13a020a3b0537193505320a30052b0a2204190212040e1e15]⟩,⟨2,0x4a21e32832be477fc228d2cc,0x1001012110001,[.raw 2 0x1f775fd 25 0xa3b0537193505320a30052b0a2204190212040e1e15013a02]⟩,⟨2,0x8d25ae3b3b93d6bb01f3e7c,0x1111010020011,[.raw 2 0x1577ff5 25 0x53705320a31052c0a22061d040d0a0b0f11013b013a013506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9175.length) := [(0x3c889b9e17271abc88f528b44,13,35),(0x11f07eef4eabe3ef6064a9b0c,13,44),(0x1122e4a5bf5bd576d6a0449c,13,48),(0x3148f1d15f74867f3a448d8c,14,14),(0x9cf64438c01ff79eef6a7dd8,14,44),(0x1345658b7bb9c3b11d4d4c690,14,55),(0x9b5e015860c63cfb7fdd9208,15,44),(0x605a558023ddf52596a8187e,15,52),(0x426c378db7f888d0415c1886,15,55),(0x164c88cc955ea34030bed614,16,52),(0x1ffd60de20b4d12f793365fc,17,19),(0x3ed627740a7aff63602bd3bc,17,48),(0x4a70d0489e87c55e8e84e96c,18,29),(0x99886640007c1b909f033e56,18,48),(0x94fea15c6dac360d570992e6,19,49),(0x645046cc6d9011d1af7c8906,19,56),(0x1fd0c85885609b66b79c8d034,20,34),(0xde8ae5eb17f2fc05bdc487ea,20,53),(0xdffd469b0a69928afda21dc4,22,36),(0x12798ab7ca01e7cad93156fe8,23,34),(0x44fc69df8fda83549d14464,23,53),(0x1156aeabf68949894d6da2f74,24,34),(0x153dd818d9ed20c8afa1ecbe0,24,36),(0x492e9f7412d93f9ff8b5ae10,24,55),(0x1ed3563aa60a0553b28bbe04,25,25),(0x4cd1603139416040cd052146,25,44),(0x4a45d23e60a40b46e84813c4,26,35),(0xf01f96c8ffbbfe5e3e872d66,26,44),(0xc7440a02808656cff91a3878,26,59),(0x201be82c356f34eae94665ec,27,36),(0x32ba572ca222f3bb5ec5138e,28,59),(0xd7fa4e38885c5e4c156fa574,29,29),(0xea126cec719dede426eaf0e,29,39),(0x365b8fb3eb2d56c62daa7b4,29,42),(0x3af0b8cf7b0083911e3ad682,29,53),(0x14dbc27bddacbdec968f9a658,31,36),(0xa9bd6db02fc8f17ad7b04908,31,44),(0x44bcf2bc7924b2308345ab96,31,46),(0x44c0de15397b6b65e6f4db6a,31,51),(0x379c2aa81ef483329c92ba7e,31,52),(0x3711f388c1a2f7b1d6387724,32,36),(0xfe9a67f8ce3babefe629fc8a,32,58),(0xb859ac262de859abc0042458,32,59),(0x1580dae067f4e3acbba3aada0,33,34),(0x102d8294b9a0fcbd33d856250,33,35),(0x33bac539da2a9f4e2d49e23a,33,44),(0x160537422233ac5bf7a44004,34,38),(0x76f7a7ca7a4831cc82ea032,34,40),(0x24b391e80ae71eba9bd3c9e,34,42),(0x2a142c0e6496a8710d3ee8b6,35,38),(0x106f671b87f5aa36b655cab4,35,39),(0x3942b8053093043b809d2d32,35,41),(0x32c416cfdb80ac4bf82c2552,36,38),(0x18654522efac161f100b0614,38,44),(0x35ac2c56cc755cb0787f0ae,38,55),(0x470d6740b1f9e3c884d97f,39,39),(0x131d5eb565058c4f6025cfac,39,49),(0x13c7714b8b0983b15764c338,39,50),(0x1cdcdba0df1b19d2a68567e7,39,53),(0xfb50a0b10e4e23bf6ca3f5d,39,56),(0x243a31c78363e6ab6070fdab,39,58),(0x1583edf04993c0f1b6d8e727,39,59),(0xd5d3c719b43eb3afa5ca739,40,44),(0x3400af57fcd759e9db3126e7,40,53),(0x17459ef17b08d91a059116df,40,59),(0x35956b844b7597ae514905d,41,53),(0x14c46408f27eee90856a250a,41,59),(0xdfb157825a917c3aae27260,42,49),(0x16dc13f4f6ded7df6795dfae,42,50),(0x147792d936f594a2d2a9ff4b,42,53),(0x41b9995f938e317f1a7ccb4,42,56),(0x9f0146445f9be233dc116e49,48,48),(0xc7ef9d6c4c6a1b68b5813d67,50,54)]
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
theorem conclusion : AffineWireTree.Solves t9175 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9175

namespace W113Vega13.C00.N9177
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9177.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xde94cb1dbfd04f0fb9afc,0x1001010101120,[.raw 2 0x1f7775f 29 0x13802053c0536053405330f310530052e052c28241423121d02192819]⟩,⟨2,0x4a9448b9fa8d6bdb5596e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,0x253a2f37bab0c373d2fbc,0x1001010121100,[.raw 2 0x1f7775f 31 0x131020904053c0536053405330f310530052e052c28241423121d02192819]⟩,⟨2,0xab209eeea38a8be9b6c16,0x1000120111100,[.raw 2 0x1fdf55f 26 0x18231012a01d22414210a193e180a170a100a0f029d13013b02]⟩,⟨2,0x71032ad582160bd5f3f2e,0x110101010021,[.raw 2 0x35dddfd 29 0x53c0536053405330f310530052e052c28241423121d02192819013802]⟩,⟨2,0x6a653570f0f94154ba952,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13c02013902]⟩,⟨2,0x46990dc7751a0e5e7171c,0x111021000011,[.raw 2 0x357dff5 26 0x13b02018231012a01d22414210a193e180a170a100a0f029d13]⟩,⟨2,0x654d9d5ee982c5dd9d58,0x1021010000111,[.raw 2 0x1f77fd5 12 0x13202013a01350130022208]⟩,⟨2,0x4e62840f5cfcccf362bb0,0x120101111000,[.raw 2 0x37dd57f 12 0x13a01350130022208013202]⟩,⟨2,0x17247c8df6dd2897ce1a0,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x395928de653cc1e2bdfe,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013a02]⟩,⟨2,0x2bc54695c8614327114aa,0x110101002110,[.raw 2 0x35ddfd7 6 0x13a02012d02]⟩,⟨2,0x577ca0653650f6bf563c,0x1100120101100,[.raw 2 0x17df75f 21 0x13702053a0a350f31052e052c052b081d02140f11]⟩,⟨2,0x152ca271d4dbc697927c8,0x110102001110,[.raw 2 0x35dff57 8 0x13a020135020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9177.length) := [(0x169bb44ff4975320a82e8c,14,35),(0xa7f9dbbfb58c2b7e51cce,14,48),(0x5065e50b1b1f3a36cf5ca,16,49),(0x612d9adf1bdb21aa72ec2,16,52),(0x307328bbd89bf105bd0a4,17,35),(0x193af89119e8ad9bac39a,17,48),(0x1af226ff98af87bccfb56,17,54),(0x916110499b9ca118cd18,18,18),(0x13b8f9ae23258628261784,18,35),(0x558006cd347775d7b4bf2,18,48),(0x4242cbf63ffcb43aeaef8,18,49),(0x2fb125b764a848a8b37a0,19,19),(0x2788a152798511e99c044,19,29),(0x7838636d9a6dc903aa3ce,19,48),(0x1787f13e3d8551991aab4,20,36),(0x57afeba0e82458b699494,20,53),(0x17a256c90ec4cb02f7f6b4,21,36),(0x1c4eab35f95fa93b104bfc,22,34),(0x74108b8faa38694cc305e,22,44),(0xfc709c107981e81d4a7c0,22,49),(0x189a4096ecedcb36c80c7e,22,55),(0x4344d4d1c33bace0e0af0,23,44),(0x549a5d6c39eca564afb5c,24,34),(0x813d42589b0504051ca658,24,36),(0x4ca6ff113ea242baba4a0,24,57),(0x8ece40b94b3470ddaed1a,25,44),(0x2b6757723d8e93a3875a00,26,35),(0x3bcf90958e631f69be158,26,48),(0x5c5d0ed74c3bb2bb983ce,26,49),(0xbf80bb088559392d92c90,28,34),(0xad1d427a18aa261ee906e,28,49),(0x67b48b6dec470ad8ccdf0,29,29),(0x1babfc15c9d6ab8eeef184,29,36),(0x8708bd997c0f42e207a4,29,42),(0x4c68c3fc372895ac7f3ac,29,48),(0x8423bace659fb7bd7d040,29,60),(0x5fdd2db513ef2592cb2c,30,52),(0x1de18a54d45661a019e5b4,31,35),(0x384e77a362234974248bc,31,44),(0x1847a76115ca0c67aa7ed4,32,36),(0x3ac5fb3590222b22a64ce,32,55),(0x4d598c9b1e4cabca9ee404,33,36),(0xa5ce34e6c994a3de52178,33,48),(0x10769ac0816206e1ff684e,33,49),(0x74a2ff88b37ea75e49304,33,60),(0x1803a10ac6045b1bed45e,34,38),(0x20f432c5c01fb694d4892,34,40),(0x5d0ca27afd6c3d6964838,35,39),(0x4094d7b47aedb811d1d60,36,38),(0xb6a9ca91d3ff3f810dd3,37,53),(0x6fabac718f33f1730e8d,39,49),(0x2eab1817c84d9c2171001,39,50),(0xd19176f69cee29a84fe6,39,52),(0xf4a778f6b47ccea18459,39,53),(0x182225ee01c6f0b8e9538,39,56),(0x26aabe8b61d7401bcaa53,39,58),(0x9fd851ab74aa9a73ae03,40,49),(0x99d0d137800b9fbb8330,41,49),(0x415627ca9b930040dbc7,41,50),(0xc9db3cef4ba874fc4386,42,53),(0x681cefe5fdb7a12de49b,42,58),(0x1181142b182e8004f8501,42,59),(0x14cd7f602585e12f3e5e86,43,43),(0x1c10d73358453eeecd57b,43,47),(0x114dac3780c502caaccd7b,43,53),(0x2de36efd47e1db361668f,44,44),(0x9eeeac4a3087d87b0b726,44,45),(0x1c87b1878283eb20ee5c2a,44,52),(0xaec4cba7b4822c7c967b9,46,60),(0x493d55c96a82d121875f7,47,51),(0x26abc498a5d1bc793faac,50,54),(0xf2cf1197b247673a8e66e,50,59),(0xd8834eeb68d066b5cbb33,51,58),(0x34e796f2afa46b3e48b167,52,59),(0x9800b64db0ee7ef323137,56,56),(0x2bbd1031f0f72f167fdd90,58,60),(0x8226cf03b0133f1d03b3d,59,60),(0x31497bfd871ecb1c9e4e6e,60,60)]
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
theorem conclusion : AffineWireTree.Solves t9177 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9177

namespace W113Vega13.C00.N9178
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9178.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x13e694fd639b7a49593e,0x1010010002111,[.raw 2 0x1df7fd5 12 0x1330131012c06013c020b04]⟩,⟨2,0x1496c8fa65dfed026cc2,0x1000120111100,[.raw 2 0x1fdf55f 26 0x18231012a01d22414210a193e180a170a100a0f029d13013b02]⟩,⟨2,0x3789f162fdbce9a1b6c,0x1100210101100,[.raw 2 0x17f775f 21 0x137020a3c053305320a31052b0a24081d02160f11]⟩,⟨2,0x7100751fc5df9336986,0x111021000011,[.raw 2 0x357dff5 26 0x13b02018231012a01d22414210a193e180a170a100a0f029d13]⟩,⟨2,0x97d8b86c72cdab554c,0x111012000011,[.raw 2 0x3577ff5 10 0x13b0201390133013106]⟩,⟨2,0x7a7b96ddb63fec9e67c,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020904013302]⟩,⟨2,0x1604d3a97ac27045b6a0,0x100102111100,[.raw 2 0x37df55f 12 0x13c01330131020b08012b02]⟩,⟨2,0x7dc113fa30c8ccfbe60,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,0x5498fead0f67f487d7a,0x110101002110,[.raw 2 0x35ddfd7 6 0x13a02012d02]⟩,⟨2,0x4815f7859ebb7b4aed8,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13202013c020b04]⟩,⟨2,0x19bcd38c5c9551a054,0x1112010000111,[.raw 2 0x15f7fd5 8 0x132020b04013c02]⟩,⟨2,0xf49685e08214ad99058,0x1001010201110,[.raw 2 0x1f77f57 12 0x13802013501330130022208]⟩,⟨2,0x7a49b470fef1396087a,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x241072f2a1da89b0a6e,0x1020100111100,[.raw 2 0x1fdf55f 16 0x13c013301320131013002220c013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9178.length) := [(0x1d10c9df46d55381273e,13,44),(0x118978f407db2562317a,14,55),(0x2637031880e22f0daeb6,14,58),(0x669f88ff0dfda717c64a,16,49),(0xac4ce6032d6c31fafb6,16,51),(0xfb5b31f844928338866,17,55),(0xc76b02ee08afe82f8c2,17,56),(0x11dc1b521fe78e85535e,17,58),(0x2d33c9c645f1d3546374,18,48),(0x442745f6f5dbd4c6f1b2,18,49),(0x7bc44382714521e0cbc,19,19),(0x6fe67c4f2fb1e975ac,19,29),(0x7e308e2ab4527b6649c,19,49),(0x2096427f4d37e5f1de24,19,56),(0x3292d9c772b344602dc4,20,34),(0x1cd9fcf86706e2fc920c,20,36),(0x86fae0c630d96d518ec,21,34),(0xa8c5c88f575dd072b7c,21,36),(0x229820242a2fdf645c70,22,34),(0x5f0722e511a2b9035404,22,36),(0x216c17284a368ea61982,22,49),(0x211c4026111c12e5ec7c,23,34),(0x30bdbacaf6af2fe83cc8,23,36),(0x5b88701c798cd5b48ce0,24,34),(0x54fbee80efc029e502b0,24,36),(0x292bacd7d0595e68ca20,24,60),(0x14bff31419e8defc6504,25,44),(0x53639bd79e598e20e58,26,44),(0x1509534b316ab7288c90,26,48),(0x494d42d7bd63bccc3218,27,34),(0xc0fa5ce4df74b4d626c,27,58),(0x69901d9880862e7d4e40,28,34),(0x59261ed5baba445fc4,29,39),(0x109905040d6c95d2150,29,42),(0x187b72b9b053d000fb24,29,43),(0x7e39613da3ac09a6518,29,44),(0x34518575da7239ef432a,29,48),(0x1ea73d50dc9241068e80,29,57),(0xabc906637a506fdbbf0,31,36),(0xc6f1dfa41a77faf7e44,31,44),(0xa774d0d234d35ef6bf0,32,34),(0x26e4d8762a3463b85f6c,32,49),(0x19450db3ac82bc7800e,32,58),(0x448e1e8474bc4fbb9cb6,32,60),(0xafd7cfb092e484c76a38,33,34),(0x83830eefbedcb9d0eff8,33,36),(0x7c7ebeafa04fe177dcc,33,44),(0xf7b7ba7b84d8ed9dd7e,33,48),(0x48f6da7d7c9654c04a50,33,49),(0x19086ac213269bab3ccc,33,58),(0x1ffd8fdfcbcbd9ea54e,34,38),(0x7a0d0e9baec448cdcc,35,40),(0x1ad768ff8b1c917a55d8,35,59),(0x49b977a92c87c44b14e0,36,50),(0x3a698dbe47fccf2248,38,60),(0x257ac39f0ad7e46339d,39,47),(0x3ccd6b56fb7216f7df0,39,49),(0x251679e2f43ad4a5b4f,39,59),(0x39c0ecbf5eac2ba8fe3,40,52),(0xd84003bc5361cd627e,40,60),(0x15abe5e7dd95f7172f6,41,49),(0xd7167f720dd46832f3,42,47),(0xf15cbb76fdb652e204,42,59),(0x4fdeb02334f6b278b993,43,53),(0x21c773d96f5c3fedd3b6,44,46),(0xfca41fabb2ba6c45597,47,50),(0x1b845c6452f0eafa4ff4,48,53),(0x27ed6cb77a456b923ba,48,54),(0x1f4dc0cd5af36d6a1b0a,50,54),(0x8518bdd8fa88036e0a7c,50,56),(0x73b10f4b65ac64b51792,51,51),(0x638841ad43f9a3d1cb6,52,52),(0x38f49282e679ba4da820,52,55),(0x7f6a69a6a9768282264c,52,59),(0x36037dae4086db307f34,55,60),(0x13e578fbcb57e9b06a9c,56,56),(0x5241dee4753381a90def,58,58),(0x1b556f9e7749875de07d,60,60)]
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
theorem conclusion : AffineWireTree.Solves t9178 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9178

namespace W113Vega13.C00.N9183
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9183.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2246fc608a72db0683cf43ba0,0x110011000211,[.raw 2 0x35f5ff5 6 0x12e02013802]⟩,⟨2,0x126074e40e04563f13b961f18,0x1120010001110,[.raw 2 0x17f7f57 19 0x139020138023701350134012502240222020f]⟩,⟨2,0x1d73dc0bad51de6ada1d33438,0x1110020001110,[.raw 2 0x15fff57 37 0x13902643b6436079d354b340c2a032705ee2401962201b41d0a1c281b01be186e1708e51b]⟩,⟨2,0x6930e6dcb5da0de23859bdf0,0x110101000211,[.raw 2 0x35ddff5 10 0x1330201390138013506]⟩,⟨2,0x185ba2b8192ce00f421ab7e20,0x110101000112,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,0xef32ef56d1e9649f6b0e3c18,0x1001010121100,[.raw 2 0x1f7775f 27 0x1390138013506053a053705310530052e1e240a23081d02131913]⟩,⟨2,0xfe6ceaa9d1e81d02351b1520,0x1000110121100,[.raw 2 0x1fd775f 28 0x18231012a01d22414210a193e180a170a100a0f029d130137020b04]⟩,⟨2,0x1f9fe2265418b950dc9e6568,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x197aa024f2aebe157c858e498,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b0205390534053114220420041d02180f0f]⟩,⟨2,0x20003f98fb239c20ff586280,0x111001020011,[.raw 2 0x357dff5 28 0x137020b04018231012a01d22414210a193e180a170a100a0f029d13]⟩,⟨2,0xc624dc490ec6001f00ee9cd8,0x120100111100,[.raw 2 0x37df55f 19 0x5390534053114220420041d02180f0f012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9183.length) := [(0x60f684ee50793f87463a5830,14,19),(0x60324522c198be2cd1db8ab0,14,44),(0x6a3ec55492f96315dccb69b02,15,59),(0x1ae5e9816cf76815895dcab28,17,57),(0x1128489bcc7e992d932fe0370,18,35),(0x10df5855dff6933f02a0f8ce8,18,43),(0x1480c261494d5c513bb302a80,18,44),(0xcd031f25fb2d7dbac335f8b0,19,19),(0x536599cb77d91a9a61ce8a620,19,35),(0xb77a6f8423d518bde1d45158,19,55),(0x5375e6fa7641bf265d1154ae0,19,57),(0x7df8cb516b7a9df8f2ae5c38,20,53),(0xe53c7aec3332d1fec9055f08,23,53),(0xc125918a8ff9a2fff5e55d10,24,24),(0x9f1160c20d9d822593a1be680,24,34),(0x62caa665d74b023fa48c75660,24,36),(0x4d174c86c065e22a8c62d68,24,39),(0x122aab1a31058f3ff2a965d30,25,25),(0x3557afd96282e01c044927340,25,34),(0x15b6ffe804cc85d627ac1b00,25,42),(0x1dde35ada7f8a5478840eef68,25,44),(0x126221b2e343c86f96c5ccdea,25,59),(0x6cd4e987a6a437397273f23b0,26,34),(0x7e4da905d7ca6116223fd7640,27,34),(0xf3f7452c4baff41ae1e9d330,27,36),(0x33b46407269ccbbc12f330df0,27,55),(0x60e80a71db4d00e03bcce390,29,32),(0x6e1fc92bed59e4748d4ad1150,29,34),(0x33d640842863e43b53b7e40,29,39),(0x1b9572ae2cb6e91a766f6cc70,29,48),(0x155795a17af904467c4101430,29,51),(0x138daa2f25ba7c9dcb4d80290,29,54),(0x22c3b9373fbae1de13e382220,29,55),(0x878697dd9c3ad56b271a82a0,30,34),(0x184f0c149845653358536b928,31,52),(0x283d464cd1d0fa9917f8751e0,31,55),(0x79fac32074b394efb6a53e10,32,32),(0xdb7ad3d55d14019103779c760,32,34),(0x134828460ce6afbe823af0b58,32,53),(0x43c692b22907f933bee8617c0,32,54),(0xbdd5254a11616361deae7b58,34,38),(0x5097ca1e636ad5cbdfc616a8,34,41),(0x4332588bccdb612cb97d27288,34,53),(0xb91edbb282798a563c04c3658,34,54),(0xaaa40e79573348d6ff6f2dc68,35,54),(0x119a88c754f8afe855d2ab2c50,35,58),(0x63ce49361a031ad29e13c860,36,42),(0x8f28b8ee15a7e05196254f808,36,47),(0x1b30913dad13fd5d46a9429cf0,36,53),(0x62038f7a45e143bf61f618,39,42),(0x85e683612e7357d287e8377c,39,47),(0x13e80bd21b8e1637002010a4,39,48),(0xd282952209cbeb04d72a5aa4,39,50),(0x6d415f23c83643a78deca0d8,39,52),(0xc3678c893986057e86b81108,39,53),(0x71686f28e691bdada9e43280,40,52),(0x1adc6f0ef3eef35d7f2b7e10,40,53),(0x37f993958b8f7996cf33ee74,40,55),(0x4cd569889d1d232f579b75a8,40,59),(0x146e679a3919de7bc207f280,41,55),(0x70b02024df35cce59c290427,41,59),(0x64b18506d2c2d4ba41167328,42,54),(0x313600c2c739a8f42e03e9a8,42,59),(0x1649ab64a54fa8e081a6535c8,44,44),(0x31706e8097b974c5c3bfcb170,46,52),(0xa6994fb0affa1c1729bff3834,46,59),(0x1453230edbf000df6be87f2e04,47,56),(0xa0796d91ac5ba8dff127d8730,48,54),(0x25a755890c3d3da9322c83ed4,49,56),(0x83c170145c456a05a9810157b,49,59),(0xf2d1adbbc954824d38bda9af8,51,51),(0x6abed62d0a8a9457689ec29c,51,57),(0x69b0ce16a630fb13bce9014b0,51,58),(0x6be9d67f39b7dcb47449e95c,52,52),(0x379efab6e8161840b30d224a8,52,53),(0x5f4dc88fff0648e39688bf1e8,52,54),(0xfea1214ed4d525a9be0410f80,53,55),(0x3ac7286b279277f9cf53315b8,54,55),(0x240dc942477a38ae605ce4d98,56,57),(0x4071c4c028d8cf27ce7761290,57,57),(0x4e83a91238e82cc2a086ea384,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t9183 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9183

namespace W113Vega13.C00.N9184
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9184.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x98730af,0x110011000211,[.raw 2 0x35f5ff5 6 0x12e02013802]⟩,⟨2,0x2f798f6,0x1110020001110,[.raw 2 0x15fff57 32 0x13902193601c83519340a2c022a01a0241e22201d0c1b24181217061401e619]⟩,⟨2,0x477fadb,0x1120010001110,[.raw 2 0x17f7f57 19 0x139020138023701350134012502240222020f]⟩,⟨2,0x50dbca3,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x233d596,0x110101000112,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,0xbc59eda,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x665661d,0x210010001111,[.raw 2 0x3df7f55 6 0x13a02013b02]⟩,⟨2,0x5082942,0x110101020011,[.raw 2 0x35ddff5 27 0x53a053705310530052e1e240a23081d0213191301390138013506]⟩,⟨2,0x49e36d5,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b0205390534053114220420041d02180f0f]⟩,⟨2,0x7910e3a,0x120100111100,[.raw 2 0x37df55f 19 0x5390534053114220420041d02180f0f012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9184.length) := [(0x42378,0,0),(0x843d9,0,1),(0x84260,0,2),(0x83fad,0,3),(0x840dc,0,4),(0x84291,0,5),(0x842b5,0,6),(0x84335,0,7),(0x841c7,0,8),(0x83fca,0,9),(0x841a1,0,10),(0x8445a,0,11),(0x84414,0,12),(0x422fe,1,1),(0x843c9,1,2),(0x83dd4,1,3),(0x83fb9,1,4),(0x842e0,1,5),(0x842dc,1,6),(0x84342,1,7),(0x842d2,1,8),(0x8425f,1,9),(0x841ae,1,10),(0x8453b,1,11),(0x84347,1,12),(0x421b2,2,2),(0x84161,2,3),(0x8410a,2,4),(0x842b0,2,5),(0x842b1,2,6),(0x84247,2,7),(0x84324,2,8),(0x842ea,2,9),(0x8430f,2,10),(0x84426,2,11),(0x841b0,2,12),(0x42511,3,3),(0x84603,3,4),(0x841f3,3,5),(0x841e4,3,6),(0x84048,3,7),(0x841c3,3,8),(0x84363,3,9),(0x84506,3,10),(0x84103,3,11),(0x83fe5,3,12),(0x42365,4,4),(0x841c5,4,5),(0x841b5,4,6),(0x84371,4,7),(0x841fd,4,8),(0x842ae,4,9),(0x84185,4,10),(0x83d50,4,11),(0x843d0,4,12),(0x1288c9838,4,34),(0x42159,5,5),(0x8429b,5,6),(0x842d3,5,7),(0x8438c,5,8),(0x842df,5,9),(0x842bb,5,10),(0x84234,5,11),(0x84236,5,12),(0x4214b,6,6),(0x842dc,6,7),(0x84390,6,8),(0x842ca,6,9),(0x842b1,6,10),(0x84238,6,11),(0x84239,6,12),(0x42236,7,7),(0x84265,7,8),(0x84197,7,9),(0x84012,7,10),(0x84007,7,11),(0x844d9,7,12),(0x42151,8,8),(0x842da,8,9),(0x84256,8,10),(0x842e9,8,11),(0x841e8,8,12),(0x42259,9,9),(0x84343,9,10),(0x84300,9,11),(0x84156,9,12),(0x4228e,10,10),(0x845e1,10,11),(0x83f91,10,12),(0x42546,11,11),(0x83fac,11,12),(0x4235a,12,12),(0x9bce520,18,55),(0x190a6ab5,19,55),(0x14c65b23,24,34),(0xc7d268f,27,34),(0x3eb103d,27,55),(0x51da323,28,34),(0xd395407,29,34),(0x23f3a49d,29,35),(0x3eb5af6,29,51),(0x11ac0cc1,29,55),(0x33f67a29,30,34),(0x54923fc,32,34),(0x54587b5,32,55),(0x3b2800c,33,34),(0x2004b7b,33,55),(0x1a7dbd2d,34,53),(0x23472656,34,54),(0xaca76676,34,56),(0xcea962f,34,58),(0x8f75de3,35,36),(0x30f93f5,35,44),(0x1df5a0b3,35,49),(0x8120a86a,35,53),(0x441ea5d6,35,54),(0x8910bd64,35,57),(0x5d3f3c,36,39),(0x63e7e2c7,36,44),(0x10a9a4ad,36,51),(0x52086c4a,36,53),(0x27717e44,36,55),(0x4c250c6,36,56),(0x7d9c3e2b,36,58),(0x166052e,37,44),(0x17845920,37,54),(0x200423b,39,49),(0x2879902,39,53),(0x2f31f29,42,44),(0x23ddcbcf,43,44),(0x216d1158,43,51),(0x21ede62f,44,47),(0x1e33f871,44,48),(0x2db41f6,44,49),(0x701c5914,44,53),(0x9c109c8f,44,57),(0x3086bc0c,44,59),(0xefe2743,46,55),(0x5ecdcbeb,47,51),(0x51767e6c,47,52),(0xf2d88aa,47,54),(0xec5e586,47,56),(0x453b89de,48,54),(0x4b73ba9d,48,56),(0x5b0c583,49,53),(0x37abb52a,49,54),(0x3cb83839,51,57),(0x69edf434,51,59),(0x2f7c85bd,52,53),(0x247d6e51,52,55),(0x517ab0ed,52,57),(0x356e05a9,52,59),(0x3607242,53,54),(0x1f77d960,53,55),(0x3443184f,53,56),(0x7ac24b4,54,55),(0xa7df390,54,57),(0x14993880,54,59),(0x33bc9319,55,58),(0x5238600c,56,57),(0x24c78366,56,59),(0x8751ce6,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x10de5e,![10,14,-2,-17,9,-6,-6,-17,-17,3,-19,40,29]),(0x507e3,![14,21,8,-40,-12,9,9,24,12,-13,-20,-18,5]),(0xb4dceb,![4,2,-1,-3,-1,0,0,1,-1,-2,-2,1,3]),(0x2227c,![40,15,-6,-34,-11,-3,-3,11,-8,-22,-15,8,35]),(0x1f4f68,![40,-30,-12,35,8,-3,-3,-7,-10,-33,10,6,-17]),(0x463f4,![7,13,10,-7,-30,3,3,-14,5,2,20,40,-21]),(0x44c0e,![15,3,-6,2,-15,-24,-24,9,40,9,17,-21,-2]),(0x245b626,![1,3,1,-4,-2,0,0,0,-1,1,-1,4,1]),(70626,![8,34,9,-40,-19,-3,-3,3,-8,9,-14,40,13]),(0x24e75,![2,14,13,21,34,-28,-28,2,-40,-40,1,23,-8])]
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
theorem conclusion : AffineWireTree.Solves t9184 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9184

namespace W113Vega13.C00.N9185
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9185
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9185.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x6f442a5fd6cea80caa5408,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e02013a020304]⟩,⟨2,0x146723a546887de00000440,0x1001010111200,[.raw 2 0x1f7757f 10 0x1390138013506013302]⟩,⟨2,0x206c74745a7fd0ac3d223a2,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x1e9e5f73b09d034865d5e6,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x49055d126703f3069e867e,0x2010010001111,[.raw 2 0x3df7f55 12 0x1330131012c06013a020b04]⟩,⟨2,0x24aed55b629d68d223860e4,0x110012001111,[.raw 2 0x35f7f55 23 0xf39053705360a350a340a23061f021a020e1913013a02]⟩,⟨2,0xdb1c7a8bf459313004c608,0x1001010121100,[.raw 2 0x1f7775f 25 0x1390138013506053905370531052e1e240a23081d02121411]⟩,⟨2,0x11d61842b68f4b9977fb746,0x110101000211,[.raw 2 0x35ddff5 10 0x1330201390138013506]⟩,⟨2,0x8cb43f4000497434dfb97c,0x110101000112,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,0x726fb1be961f251d9762a8,0x1000010121100,[.raw 2 0x1ff775f 22 0x13102012a01290128012701261421461d141a01af11]⟩,⟨2,0x9954ce12f9fde364ce6202,0x2110010001110,[.raw 2 0x35f7f57 10 0x13902013a0133012d06]⟩,⟨2,0x56cae163c978b0b7ceae92,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13a020304012e02]⟩,⟨2,0x71bdf127e810b804545b50,0x110101020011,[.raw 2 0x35ddff5 25 0x53905370531052e1e240a23081d0212141101390138013506]⟩,⟨2,0x112b049f0a51c4525156430,0x1020110101100,[.raw 2 0x1fd775f 18 0x13a01340131012f012c02220c0137020b04]⟩,⟨2,0x2746aa0a04f1414bf43c40,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b0205390534053114220420041d02180f0f]⟩,⟨2,0x12cfe295776a93f9d10f364,0x111001020011,[.raw 2 0x357dff5 28 0x137020b04018231012a01d22414210a193e180a170a100a0f029d13]⟩,⟨2,0x1e783429b4b0df8d76860a,0x1110010001210,[.raw 2 0x15f7f77 10 0x1390201380135013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9185.length) := [(0x97b5fcabaf11cedb34be74,13,35),(0x1a783e49d12ccba5f2bc83c,15,52),(0x217e1dceb6c944f9ba168b4,16,34),(0xf2f0b45d7b85dfb2a4c670,17,29),(0x888bbb4bde8da820827cfd8,17,34),(0x9bef450e8f78924bcd9cf8a,17,57),(0x1561c76a7969bbe04e575a,18,54),(0x74019cc7efa71567b9053be,18,58),(0x5527f1146f9026284863d0,19,19),(0x24b1d1ed911be14bffb7330,19,58),(0x204e1a726506a04d97555dc,22,49),(0x450875e30c07b4c625222ea,22,53),(0x9b519897e4b5a9ec6a506dc,22,57),(0x449e06c6ea35f72ba790214,23,35),(0x3c9c29ecee3eec2572f01b8,24,34),(0x33cad3c32ffca7067029470,24,53),(0x3ce886c77d3cafa5926c10,24,58),(0x25dea4884660121a56d5dd6,25,51),(0x65edf27ed8ed2e413bde7c0,26,34),(0x23888da710aac34e8a82888,26,35),(0x527f408411fa20162c90222,26,53),(0x5f1c51be957ceba4340daa4,26,57),(0x2a9ab4e49e714bd091eb408,28,34),(0x2002b0ae828461974523f8e,28,49),(0xeb5bf00ac5154c5addbdb4,29,29),(0x11638716b13fdda4d1f0274,29,34),(0x3905466baca4486a11f080c,29,35),(0x58157924db1e2cf9b6d679a,29,51),(0x4bedbb35f69f90b068fcd68,29,55),(0x17d6e77da298bed18818fd6,29,58),(0x1bc2a1691cec8b41a122ae6,30,44),(0x1bb4c1135daa4bd8c5e7d24,31,49),(0x5173e14683376ccad02e93c,31,52),(0xac595afdfbc348e3219e0a,31,53),(0xc6c5a0421402fe3660abca,32,44),(0x8e765ba0709c02e11ae874,32,54),(0x24101214b70ecc4c08b8402,32,56),(0x14c19c519a818b7742371c,32,57),(0x8a74f0d438a79c51bf71244,33,35),(0x7a0e97183e9164d8e67dde4,33,57),(0x692522ff6ae30d2c83ec6e,34,38),(0xbf3fbd19d9eee8bc826094,34,39),(0x20691f9c2312c5552c80a4,34,41),(0x75531719f1264e791cbfee,35,40),(0x172251719d50bc7171040b4,35,41),(0xd4d67af8db45e2ce0f3b6ea,35,54),(0x2c46a4dee7b6d9314cd4864,36,44),(0x648ed9aaf29e5aa139bff,38,56),(0x7fc7e6b4b3036b49c3ba,39,39),(0xc27bdd8bf76851a52ea73b,39,47),(0x801d92ea46b964a9854e71,39,49),(0x615955e9ac5ec7ada9ba8a,39,50),(0xaa76c92a39b78a40275d4f,39,53),(0x1cbfab138c95cbb338596c,39,57),(0x2916625cd3a7acd29a5a2d,39,58),(0xb52f49ba1331d791c11ed5,40,44),(0x41318418248e9ec8e1851d,40,49),(0x9d07def585635779fc0c75,40,52),(0x6910ab9368bcd270bf53ea,40,54),(0xb6753fdfd8c3cb5849207,40,55),(0xa2452dcd231389377513d0,41,44),(0x6015f0a015f2e9c0c0529c,41,51),(0xa4d2c4b8bc1d320ebd7d5,41,52),(0x304dde0cdb371595dc1c7,41,55),(0x342a95c44442a28210a13c,42,44),(0x94629c72a320477082636a,42,51),(0x14714f61c1ee419a63546f2,43,44),(0x10814564e0cd8c207251997,44,58),(0x674d9423604f68c13cfda11,47,52),(0x4501816717d70fd842ce6f6,48,54),(0x4e655302b1d52fa596e80bb,49,52),(0x595e7675a9d90b999afbde5,52,54),(0x6a44a0ee74002b93bb10941,56,58),(0xcde35ad29bdce72a07a012,57,57),(0x410e660f4514f4fbf826626,58,58)]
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
theorem conclusion : AffineWireTree.Solves t9185 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9185

namespace W113Vega13.C00.N9187
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9187.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xbfdf8d8d8ce9583cbdebc94e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13a02012b020b04]⟩,⟨2,0x1407f4c00e4667aa521b0ec,0x2100100111100,[.raw 2 0x37df55f 8 0x13a020b04012b02]⟩,⟨2,0x2886694dc016bc330b865e2,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904013a02]⟩,⟨2,0x2270214ca29d25c69156c65c,0x111011020011,[.raw 2 0x3575ff5 31 0x7d3501c8317d2e7d2c03270226141e01961d141a140d01fa0b02ac17013a02]⟩,⟨2,0x194ed2f903fed5e96980f05c,0x111211000011,[.raw 2 0x3575ff5 12 0x139012f012c020b08013a02]⟩,⟨2,0x1335fc039fed90e45c816706,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b02013a020b04]⟩,⟨2,0xf26ac9c5ad9591645d0f5cc,0x1010010001112,[.raw 2 0x1df7f57 12 0x1330131012c060139020b04]⟩,⟨2,0x69d9ca25238b6a8acf63f10e,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x1d8a8bec29a724aeae64e7b4,0x1100100121100,[.raw 2 0x17df75f 36 0x13a020b0401cd370182355031692f692c0129141f0a1e201d0a1a14180a0f140d02b61b]⟩,⟨2,0x46f4556d250ebebbd9448f92,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xf30affcbeadaaced28c6b40,0x101101210001,[.raw 2 0x375ddfd 14 0x139020b04013a012f012c022308]⟩,⟨2,0x81b4f4d3851acdb362bc458,0x1101210001,[.raw 2 0x3f5ddfd 14 0x13902013a012f012c0223020b0a]⟩,⟨2,0x5af320ffb83238d0836088e,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x21db1c0b71e9c6388d3bf9fa,0x1110010001112,[.raw 2 0x15f7f57 12 0x1330131012c020b08013902]⟩,⟨2,0x18b8e2a9922f8bf01f4e506,0x1010010201110,[.raw 2 0x1df7f57 14 0x13a012f012c0223080139020b04]⟩,⟨2,0x31ddb6ab93a56b87f57d328,0x1110010201110,[.raw 2 0x15f7f57 14 0x13a012f012c0223020b0a013902]⟩,⟨2,0x14aaeeea4899ffb13e5b9e78,0x1110210001110,[.raw 2 0x15f7f57 12 0x13a012f012c020b08013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9187.length) := [(0x1dbf73f00bb0d7801d6516a80,13,35),(0xf9f7273fe88713b83ee9398c,13,44),(0x80ff8efeacef3d40ed5d1b62,13,54),(0x51b0c2213c2da9230c60368c,14,14),(0x5c0662fba2c3b883a99b1d8,14,19),(0xe141ebac96407f8f5a6d2ec2,15,44),(0x89bb5f0c27fb7d7db82380ac,15,54),(0x11baad872ec4533e02a5c4cc,16,54),(0x51ac27b198ecfe449a3d7c0c,17,19),(0x2fb2bd2f82a71e83b3902c90,17,35),(0x47b651888f5f6a510357f302,17,48),(0xd7ffc5d4ad7b475d4affc46,17,58),(0xe5fe371c3d34674f6c2ad790,18,49),(0x182740c5f0f962c72f1c1a4,19,19),(0x97fb3c1f28f12e8cb7aac88e,22,49),(0x15f6e60810ca6c7a72401120,22,54),(0x2e171c47fd15724d11a90fd8,23,49),(0x164fbfaf70f4e8eba99ea120,23,58),(0x1351f537b73e4931c03aa9770,24,34),(0x221f03dc0f362ede71947fe08,24,36),(0xb252f1204e348a9bd3bc724,24,39),(0xbf4907d352d6094f6ce5c276,24,57),(0x2e2ca1a2ad3d1ec305106e16,24,58),(0x73fe720fabde71cc1c416b84,25,44),(0x9e6e3e25dbd5e6bd93c16d3a,25,55),(0xbbb749e5704d37d91e941120,26,35),(0x2cc0d3513ac687afebf075cc,26,43),(0x8f97d91e95c2f1f71a7d1d3a,26,44),(0x133535907920abcc1315d82,26,48),(0x19593a107b2b87149d97461c,26,54),(0x52e5abb29ceefa5a80d5ca80,27,34),(0xa36558c444cbc20d55ad9e6,27,42),(0x33ccd4170862e5a1bb395cee,27,57),(0x24893e92880d034665c0888,29,29),(0x168aabfdfcbbbe9206a85e6c,29,53),(0x60b05b709d7361c8437582c0,29,57),(0x239940afdf2236c2bb03670,30,30),(0xf629f2859a6638448b1cbf50,30,34),(0xd11baf1463bb7299a29de60c,30,44),(0x1996e1204980c52a05e6b8e0,31,35),(0x22d53a037d585fa2a4d56b08,31,36),(0x56925b27863475bc591f307c,31,44),(0x8992b655cce635bf2dcf9560,32,36),(0x6767705c063cd542013736a0,32,54),(0x35d8a58cc2c4618b40139954,33,44),(0x5c93a5c86d46703997cdf5c,33,48),(0x24be69798c4c8b69997d9f56,33,54),(0x28d152f6aedfa64cd8501822,34,38),(0x4c2b80ec488f18512e3d550,34,40),(0x206678bf6db4ae5462b18c58,34,41),(0xfcd8eaa06e23e5daa250270,35,38),(0x15fb09a6bed327af246549a8,38,44),(0xf822bac8d28a5be0dde186e,38,52),(0x321197317ccc145b61a4896,38,58),(0x16777102d77b0ed55eaef09,39,39),(0x15e743fea9d8e99442efc38d,39,46),(0x428dea17d94e023be1ae0b0,39,47),(0x2a29fa2188c284e4b9c98e60,39,49),(0x1a19114339af0de071608626,39,53),(0xaee119ae9f67c912d9cbda8,39,54),(0x1951d2faf959e4cc6da4a899,39,55),(0xb3ea4178f63d15436a70c57,39,58),(0x15d45c4323cf4e154296c3d8,40,49),(0x5387f2469e9d661c400583,40,52),(0x1360ffcc454780b01f8c5006,40,53),(0x64a7b748c5ef20c1285c86b,40,54),(0x1c1f2eddc8ad09af03f9d2cd,40,55),(0x4bd3c9927ae1e4168e538ca,41,52),(0x11a27d2d37bf6ba3df5ffeb2,41,54),(0x175044f034462c5db2ce4101,41,55),(0x1890035ff9261365c10ece4,42,52),(0x18425edcd7776fb610bebebfc,47,52),(0x1377824aba96b838db965db90,48,52),(0x1107b060222fc17a2d492b2a,48,54),(0xa481b89ea7f60cd7862ca250,49,58)]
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
theorem conclusion : AffineWireTree.Solves t9187 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9187

namespace W113Vega13.C00.N9188
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9188
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9188.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x305681f,0x112011000011,[.raw 2 0x35f5ff5 6 0x13a02013802]⟩,⟨2,0xa349c9c,0x111021000011,[.raw 2 0x357dff5 26 0x13a02018231012a01d22414210a193e180a170a100a0f029d13]⟩,⟨2,0x85578cb,0x110101020011,[.raw 2 0x35ddff5 14 0x1370224020b06013a0138013106]⟩,⟨2,0x6fd21c2,0x1000120111100,[.raw 2 0x1fdf55f 26 0x18231012a01d22414210a193e180a170a100a0f029d13013a02]⟩,⟨2,0x5c2a7ae,0x1001010111200,[.raw 2 0x1f7757f 10 0x13a0138013106013302]⟩,⟨2,0x12dc2ad8,0x1010010001112,[.raw 2 0x1df7f57 12 0x1330131012c060139020b04]⟩,⟨2,0x336bfd1,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x11f8d0c,0x1110010001112,[.raw 2 0x15f7f57 12 0x1330131012c020b08013902]⟩,⟨2,0x2190b56,0x100101111020,[.raw 2 0x37dd57f 6 0x13602013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9188.length) := [(0x2158b,0,0),(0x42a2e,0,1),(0x4299c,0,2),(0x42966,0,3),(0x42a73,0,4),(0x42924,0,5),(0x42978,0,6),(0x4285d,0,7),(0x42890,0,8),(0x42953,0,9),(0x428e6,0,10),(0x42b08,0,11),(0x42bc6,0,12),(0x214d5,1,1),(0x42b1c,1,2),(0x4286c,1,3),(0x427f7,1,4),(0x42a8e,1,5),(0x42c42,1,6),(0x429bf,1,7),(0x4275e,1,8),(0x42c01,1,9),(0x42750,1,10),(0x42ad8,1,11),(0x42c28,1,12),(0x214f2,2,2),(0x42902,2,3),(0x429f9,2,4),(0x42928,2,5),(0x429c8,2,6),(0x4297d,2,7),(0x42a86,2,8),(0x429f7,2,9),(0x42820,2,10),(0x4297e,2,11),(0x42bbc,2,12),(0x21417,3,3),(0x428e3,3,4),(0x429fc,3,5),(0x42b00,3,6),(0x42bd1,3,7),(0x42aec,3,8),(0x42b69,3,9),(0x42816,3,10),(0x42830,3,11),(0x42a1c,3,12),(0x21405,4,4),(0x42ab7,4,5),(0x42bd9,4,6),(0x42a7c,4,7),(0x42761,4,8),(0x42b76,4,9),(0x428b9,4,10),(0x42a73,4,11),(0x42a69,4,12),(0x2148f,5,5),(0x42869,5,6),(0x4296d,5,7),(0x42b85,5,8),(0x4287d,5,9),(0x42a63,5,10),(0x428f9,5,11),(0x428f2,5,12),(0x21385,6,6),(0x42765,6,7),(0x42b18,6,8),(0x4270a,6,9),(0x42aca,6,10),(0x42a5e,6,11),(0x42a34,6,12),(0x214cd,7,7),(0x42b1b,7,8),(0x4277a,7,9),(0x42d41,7,10),(0x428dd,7,11),(0x42601,7,12),(0x213d8,8,8),(0x42aca,8,9),(0x42bca,8,10),(0x429cf,8,11),(0x42670,8,12),(0x21369,9,9),(0x42bb8,9,10),(0x42a4b,9,11),(0x428e9,9,12),(0x21499,10,10),(0x42694,10,11),(0x4278a,10,12),(0x21552,11,11),(0x42da4,11,12),(0x71b23a3a,11,35),(0xf77f04d1,11,36),(0x5d6a7a72,11,44),(0x14fbc906,11,51),(0x21708,12,12),(0x835aced,14,44),(0x1324ee9,16,44),(0x8801b31,16,49),(0xfc48630,19,35),(0x12a179cb,20,49),(0x109e838a,22,49),(0x19dd611,24,39),(0x24b5120e,24,55),(0x970a193,25,43),(0xba26481,25,50),(0xbc70a6d,26,35),(0x94f9913,26,36),(0x6898245,26,43),(0x543319c8,29,35),(0x2e4b13e8,29,36),(0xcf7d57,31,39),(0xc9d2932,32,34),(0x1b82aa18,32,44),(0xef01fa1,33,49),(0x1653d9ee,34,34),(0x26ff4d21e,34,36),(0x3d62d76,34,39),(0x15492818,34,44),(0x161fe18,34,47),(0x7083200,34,48),(0x68ed6fac,34,53),(0xdb1ce8e2,34,54),(0x22bd62d0,34,55),(0x73b85e75,34,57),(0x883e07bd,35,46),(0x694729dd,35,50),(0xeeb13a2,35,54),(0x9cbee4c7,35,58),(0x12c7bf8c8,36,49),(0x1328cf7cf,36,52),(0xe5662db,36,54),(0x7c52dfff,36,55),(0xc77b5e1d,36,56),(0x11b2dafcf,36,58),(0x1383ff2,39,44),(0x28d3749,39,49),(0x4a13acb,39,51),(0x1262886,39,52),(0xc2b5ca,39,54),(0x8b083d70,43,54),(0x2937407e,43,57),(0x7ea37a0,44,46),(0x1b302189,44,47),(0x13b7a77,44,48),(0x6af25943,44,49),(0x9837a8d1,44,50),(0x8513ebe3,44,52),(0x25da4f89,44,58),(0x23f40d02,46,48),(0xd520e83,46,51),(0x6c5e2fce,47,51),(0x7d8be22,47,52),(0xaa2d9a0,47,55),(0x1d7b2643,48,52),(0x167a914,48,53),(0x626d240e,48,54),(0x3970d633,48,57),(0x30b09faa,48,58),(0x7da929ee,49,49),(0x41f439e5,49,51),(0x7cfbb831,49,52),(0x3f19259e,49,54),(0x60abc0e2,49,56),(0x4d1ec78f,51,51),(0x23890bd0,51,55),(0x3dbc2de,52,54),(0x40aa1f4f,52,55),(0x1f61e240,54,55),(0xf9bcf23,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x14a6cd,![15,18,10,-5,5,-6,6,-22,-17,0,-23,24,40]),(38995,![34,-40,-30,1,17,-8,-5,8,-4,-15,1,20,1]),(0xcc366,![4,-29,-2,-25,-27,16,38,30,-14,40,-28,-9,9]),(0x25e9af,![1,-10,19,20,-17,12,9,-9,-40,0,22,23,-18])]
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
theorem conclusion : AffineWireTree.Solves t9188 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9188

namespace W113Vega13.C00.N9191
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9191.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x7c33624dae07c77abc36063c,0x110021000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x8c6442aff32bf08089cebad8,0x110101020011,[.raw 2 0x35ddff5 30 0x3c381e371e333c311e30012978243c221621301d0c1301cd170131020904]⟩,⟨2,0xab87453c8c333b26bc4ce68,0x110101000211,[.raw 2 0x35ddff5 8 0x133020131020904]⟩,⟨2,0x1caf2a1103a05f60dd0d17e8,0x111001020011,[.raw 2 0x357dff5 28 0x137020b04018231012a01d22414210a193e180a170a100a0f029d13]⟩,⟨2,0x328823504e734f951840c148,0x1011020000111,[.raw 2 0x1d7ffd5 15 0x132020f3805360220061802120a0b]⟩,⟨2,0x899b62996dcb5971667b5800,0x120011000011,[.raw 2 0x37f5ff5 25 0x138020a37053405320530142202200418021402110a0c0f15]⟩,⟨2,0x78f350f6506875e5719f4b54,0x10020001111,[.raw 2 0x3dfff55 19 0x13a020a3805310525021d0418021302110a0f]⟩,⟨2,0xb5855f5e795a5d0beb195c0,0x1100110121100,[.raw 2 0x17d775f 19 0x5310524011f02180113010f0f0b0a0f013702]⟩,⟨2,0xef2baed529df6a3a7e2aaa0,0x11001020011,[.raw 2 0x3d7dff5 19 0x1370205310524011f02180113010f0f0b0a0f]⟩,⟨2,0x1281280d1f4775453c3bb3e0,0x100121111000,[.raw 2 0x37dd57f 15 0xf3805360220061802120a0b013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9191.length) := [(0xe1a6929620c918c6026701e8,13,35),(0x4b8af417fcba8173e0ed553e,13,48),(0x75d262288cfa51e625ca7aa8,13,51),(0x8e604bf320808e9e5c7ec0e0,14,19),(0xc2168c974dd8d636e1bdbc,14,39),(0x8f88bb38ad0efa608281970,14,48),(0x1a6547f46e26491e32c4d404,14,54),(0x2c1f3687b5db23d597ec2ab8,14,56),(0x170e1296f19d7a0ae32f233d0,16,51),(0x11ff18d2deb892c76796a8fc,16,54),(0x1b0ebe7e6799e1a77cdd1fb8,16,56),(0xa184f236cee21863e6759ed8,17,35),(0x4430feac791eaca58b835b4,17,39),(0x46a3d90cd536490dcfdc477a,17,48),(0x3a2945022bf1371f8c900678,17,56),(0x11149dd8ba5d104e5f064750,18,18),(0x250ba17081944621f18a7d00,18,35),(0x41724a960a8ff0522380e5aa,18,48),(0x31d3281c296dc783693675b0,19,19),(0x2bbebc3b1216c4df3825f648,19,29),(0x50a94f1fd7e2eba55825bb58,19,32),(0xeab895f363fe590c48d9c898,19,35),(0x21c96f96629b687bfadc5992,19,48),(0x361d7cfccf33c34ef9ba3f70,21,35),(0x3a225ff387f78a25238237d0,22,49),(0xb69c039a612a17884bb4f91c,22,56),(0x3c37f748ae6b823cdac02328,23,34),(0x1e1bfba45735c11e6d601194,23,55),(0xb38f3004f98767e15c564728,24,24),(0x1e50e74a602962f35a2d8338,24,36),(0x851f9dbe3e5ce652d45de4,24,42),(0x67d5d667999c4828582ce00,25,42),(0x12ca367a205a05701062c77f0,26,34),(0x65fcb1331dd20cc0e41182c4,26,48),(0x2393b8bfc8e01edd9d0d85b4,27,55),(0x27b01cd739246433ff63e00a,28,48),(0x41c64177044455662565a56,28,55),(0x753ad482deddfd3d26c57b8,29,39),(0x1ad6d4152a2559526305a990,29,51),(0x1252dfa1928aacdb776fbc378,30,34),(0x4da97cfaeeecf2499088c5e0,30,48),(0x710b7dc4af4614551df2007c,30,55),(0x100ec5898b6da90e2c6a4a268,31,34),(0xb86a3414652319811ab2f9b4,31,48),(0x4fdcf7795d6ea62ffc30468e,31,55),(0x1bc379a67bd66f69bbbe844,32,39),(0x8bdda7eb1e282bed3fcc86e8,32,51),(0x341a4064f1e2d15591c84508,32,54),(0x16b54d948a43492bf5274d780,33,35),(0x3da6b52efec9df1c698e786c,33,48),(0x3a4e68ae35661d0d123edc90,33,51),(0x149950e33d44ebce56d708240,33,55),(0xa8b6e81a824202e10e324ca4,33,56),(0x13292c46883af9d4bd6311d8,34,38),(0x26f2108d6f584f370848387c,34,40),(0x2d65bd3877e53afcc312dc44,34,41),(0x11e8482cbe1d21a73fab7230,35,39),(0xb4dc8318cebdf369dde980,35,41),(0x47748f9f3f88c147b9e938b8,36,38),(0x30474145b081da580f92620c,36,41),(0x5ef1f4094002f6c60d6b318,36,42),(0x389fceee8105e87ab5caac8,38,44),(0x16872a300aee794520aa718c,38,52),(0x5321f2ad080b3245851608,39,39),(0x6ac3b200e4de5810894388,39,42),(0x3569e6cb04b772a866f86f4,39,48),(0xc9a56059e6b332fb60ff97c,39,50),(0x13aace78020b0c4298aa386,39,51),(0xe302dd7c43f9ddd1f4fc982,39,52),(0x71122c09d3beec96cc8cae1,39,55),(0x470d95801f79e18baff2574,40,43),(0x90f4166d7a045838ad6bbe6,40,55),(0x13fb9b7685b29ab9a9e77a46,41,44),(0x399c342b5ef633266c69406,41,51),(0x8d5804bc4e20ea9981ef6ee,41,52),(0x1e74c5a16d4f74749fadbc42,41,55),(0x3ecf1f3763d729146b2fb8c,42,49),(0xb3f363d1c76fa0d62272774,42,54),(0xe4c656be258f12c7b7ec142,42,55),(0x1a99550b3856b133f8651b86,42,58),(0x42966d6c81e2b93f1e288268,44,53),(0x2a3f1e1df5a4b23b6b8dfee9,48,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t9191 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9191

namespace W113Vega13.C00.N9192
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9192.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x16bd616dfabd884e85e6350e,0x110021000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x1b29d9a59083868c04c2f9a4,0x210010001111,[.raw 2 0x3df7f55 6 0x13902013a02]⟩,⟨2,0xf3579edd76aff01c4b13d94,0x2010010001111,[.raw 2 0x3df7f55 10 0x1330131012c06013a02]⟩,⟨2,0x27a9afea023a196fb5f0847c,0x110101020011,[.raw 2 0x35ddff5 30 0x3c381e371e333c311e30012978243c221621301d0c1301cd170131020904]⟩,⟨2,0xbf14b4721bea3cf5363fe80,0x111001020011,[.raw 2 0x357dff5 28 0x137020b04018231012a01d22414210a193e180a170a100a0f029d13]⟩,⟨2,0x6894d7ffaf28ec2e91d3640,0x1011020000111,[.raw 2 0x1d7ffd5 15 0x132020f3805360220061802120a0b]⟩,⟨2,0x1a10aa4f8f8064611c67a92e,0x120011000011,[.raw 2 0x37f5ff5 25 0x138020a37053405320530142202200418021402110a0c0f15]⟩,⟨2,0x57ecc8b48d0bb501bb1b8c4,0x1001010121100,[.raw 2 0x1f7775f 30 0x1310209043c381e371e333c311e30012978243c221621301d0c1301cd17]⟩,⟨2,0x2f4888206c40e843ff3d498,0x100101111020,[.raw 2 0x37dd57f 6 0x13602013202]⟩,⟨2,0x3d565cab2d9dccf20cd1ba0,0x100121111000,[.raw 2 0x37dd57f 15 0xf3805360220061802120a0b013202]⟩,⟨2,0x5bc8c7e6ad9f4e66c926338,0x11001020011,[.raw 2 0x3d7dff5 19 0x1370205310524011f02180113010f0f0b0a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9192.length) := [(0xd1a122d40ccd3ef2c884998,13,35),(0xafe2659e6cf51d67d6c2070,13,49),(0x15b2f50b802cb49c8cc0e68c,13,51),(0xbf4f2209edb031f57af5d28,14,19),(0x50805ca56cbe418a03c95f64,16,51),(0xdab3686cc8c4b73067aebb0,16,57),(0x27a6a7e9b841742a461185f8,17,35),(0x38af38c511181387893ad3b4,17,58),(0x3813418b4f0094956a01a94,18,48),(0xae0f19b995fc864e497ca4c,18,58),(0x7fb07248777e6b06b80130,19,19),(0x1705cd7ac5d4a146b24f90e0,19,35),(0xa385a224db79c44d7c836e8,19,48),(0x3715b99469f77b9c9bb50d24,19,58),(0x29ba9660a7f8f04a08eed9be,20,56),(0x42c1f23786f9ae39e99575d8,23,34),(0x13b5c294f6f08ba9ee4fcf3c,23,55),(0xf5758edfe6d0a192ebd1d24,23,56),(0x41afebbf2b147d94e5f5f158,24,24),(0xf5758edfe6d0a192ebd1d24,24,53),(0x8f8fbe31f513cd6308c20dc,25,50),(0x12cb6f0b5d3bb4876444c280,26,34),(0x3191b2018b503db4801e4780,26,35),(0x18780f46da617da14559c370,26,48),(0x119df9b75b3ddc6ce16b988c,26,49),(0x46afbb910c2b895ccf32ef80,26,56),(0x127490eae6fb2430d45416b4,26,58),(0x6a50786b28ab101f2bbc30,27,39),(0x1a557f47e53c5befac293d94,27,49),(0x17236e82d7f32f83b6690f54,27,55),(0x33210c50d492c6bf5c02e40,28,55),(0xbc9243242ffa280a6cde88,29,39),(0x8e6b2ba1b160767d75c4738,29,52),(0x92685a394544613e8299324,29,54),(0x4222837efc62f3fe1a69c620,30,34),(0x57733c1ccbcb34c53361ac0,30,55),(0x51df7c49d2fb98460b6d9d4,31,48),(0xb6d0a50dc986b7c0b603b9c,31,50),(0x2ca7d13a7a0d888db538788,31,55),(0x3508cb2a37fa11dafc9ba70,31,56),(0xefda564546478a1ee0bb6c,32,39),(0x111062659932b030775e6548,32,54),(0x11a2390e69f6a637ba1e7618,33,34),(0x5cb426fabb99d77adae17008,33,35),(0x1a00238132e7400764cfe2f0,33,48),(0x23b8a0d22fda0ecef8e466d0,33,51),(0x575ecf2c3704897291c45d40,33,55),(0x216c8d53562243efcf77fd50,33,56),(0x284c1a88bfb015654c6e980,34,40),(0x141e723a5d2e680747f5d784,34,41),(0x10b4880e873993aaaa694970,36,38),(0x5480308fecf89003886af40,36,40),(0x73e571e359d3dbc2326332e,38,44),(0x35f5c230d1202d542dd4c7e,38,49),(0xc19268ad5fff2e839a3a014,38,52),(0x42acc9f191218bd4169fd8e,38,54),(0x2a3dfaec181e2b64f8d6e71,38,56),(0xdd928ecf1ab6f426d9544,39,39),(0x2339654f3966a440750184,39,42),(0x3b0a67f02b4b759c25a3354,39,50),(0x3770a214e58f682724a445c,39,51),(0x15a34ff2399bddd7cb393a4,39,52),(0x4b04ee4cf4f454b1d78d584,39,55),(0x1648352b66fc10e7e5a459c,39,58),(0x37634056ff1217f805c28c8,40,44),(0x2e1258d9aaa1128ba40c034,40,49),(0x23589f813c8f891c0e8b8eb,40,56),(0x68451f882fe34c2d85375d4,41,44),(0x150c74218bd10748e59cdc6,41,49),(0xbdb4813b04568c5a3f70ee0,41,51),(0x4818b04d22387b67eeec146,41,52),(0xaf4ebe7181f53b2a8d5bbd8,41,55),(0x494b732594b04d20e8fcf03,41,56),(0x2221d73f36a37ddb2a2fe60,42,44),(0x6a198236457a9e076c99b98,42,49),(0xc1ee9f6622b7eab1e097be,42,51),(0x3d6de32c6b08d952cf10d5e,42,54),(0x62ff418cda5bdf4f22c695a,42,55),(0x265a2ab2fad9ede9d8766f,42,56),(0x42afba249b9d2584934104,42,57),(0x4802d94ad4e7ab16b45df772,48,54)]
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
theorem conclusion : AffineWireTree.Solves t9192 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9192

namespace W113Vega13.C00.N9193
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9193.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xfe3def2598fffe54d9502a,0x110012000011,[.raw 2 0x35f7ff5 29 0x138024b3919372d34193102270e21121a0c180217021602150e116e19]⟩,⟨2,0x1ddf8eff04d5a409b55a208,0x110021000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0xec8e7e4b1c499cb00aae86,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013902]⟩,⟨2,0x24562bd7ae89c8ae841660a,0x2010010001111,[.raw 2 0x3df7f55 12 0x1330131012c060139020b04]⟩,⟨2,0x5ca29e7b2483a14be52128,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x14dd7ce9bc9ae9c8972e424,0x1021010000111,[.raw 2 0x1f77fd5 23 0x1320205390a3805360530052c0a220620021c02181413]⟩,⟨2,0x3b41cd1436a6c294a7c3e9e,0x110101020011,[.raw 2 0x35ddff5 30 0x3c381e371e333c311e30012978243c221621301d0c1301cd170131020904]⟩,⟨2,0x9a34f3644946c6279ce740,0x1021010001011,[.raw 2 0x1f77f75 23 0x12c0205390538053305310a220420021d0218020e0a13]⟩,⟨2,0xea4b8878d394aa37d40b6c,0x1001010121100,[.raw 2 0x1f7775f 30 0x1310209043c381e371e333c311e30012978243c221621301d0c1301cd17]⟩,⟨2,0x3393d3bd8c7f2473fa9d174,0x120011000011,[.raw 2 0x37f5ff5 29 0x138020f3928371434283228306e2204210a201418061608140c115519]⟩,⟨2,0xef1c83ce406ebd7d0f99a0,0x1020110101100,[.raw 2 0x1fd775f 18 0x13901340131012f012c02220c0137020b04]⟩,⟨2,0x12bbccc18f989d6142a8e9c,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13902012e020304]⟩,⟨2,0x15f2bee7d3222a46c0aca14,0x111001020011,[.raw 2 0x357dff5 28 0x137020b04018231012a01d22414210a193e180a170a100a0f029d13]⟩,⟨2,0xdd5bc36f68217792edce20,0x121001010011,[.raw 2 0x377ddf5 18 0x137020b04013901340131012f012c02220c]⟩,⟨2,0x14f7c29e2ad65c57bd9fbc,0x110102001101,[.raw 2 0x35dff5d 16 0x134020139013801360132013102090c]⟩,⟨2,0xccdfb145ec62f938512172,0x1001012111000,[.raw 2 0x1f7757f 23 0xa39143805370531052c0a230618041114030f13013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9193.length) := [(0x13e027cfbb39cfd3f21844,13,26),(0x12999e646c91cc48edadcfa,13,44),(0x7c9485f120ad99dba55ae8,14,14),(0x1e9250a39db42be8c65aefc,14,19),(0x1bf042e7cb906edf17d9600,14,26),(0x16e30c8892ea0c443722b6c,14,54),(0x13bb0b889a298d6bdb69118,15,49),(0xf7273636684f6764b6d938,15,51),(0x1a4ab379410111a524b4466,15,52),(0xd89fc4bdaf199b1e99e0d0,16,16),(0xa036135e462e34f01d9ee4,16,22),(0x2ff0ad5aa6d7e976be0bac,16,26),(0xa2e690f9b114e92c77e6386,16,51),(0x20679971fd8632f33a4c028,17,19),(0x24890212a62f2063a748a4,18,55),(0x1e9522047ca9eae7c2c1364,19,19),(0x195452b7b46c29277dde7cc,19,35),(0x2ebd29b1fddd7ac126b84a2,19,48),(0x242c0d01c5735eff0d9bc,20,22),(0xcca2afc176b7624cea7294,20,52),(0x361bbec596bd01f3ae86060,20,56),(0x1a25288edd2df25dd8a15a2,21,44),(0x95ac9dc1ca873f2ab95f584,23,34),(0x3fb54a93b72f3daeaaf6c8e,23,56),(0x27d17d8a39bb676aae3087e,23,57),(0x5328da5832e72b58c1b0488,24,24),(0x2b690119d98ed2efe1d210,24,42),(0x3ae89e6028fc0e6eab45654,24,53),(0x12bda99082c37ede67403c,25,55),(0xbfb119dd62fdb496c49b810,26,35),(0x38bc56211c6144ec8b090b4,26,48),(0x1be19267de2d31585c68586,26,49),(0x3b2a0e4cb1e09a671cfca42,26,50),(0x2ad5e3a0d74c4df33532cfc,27,56),(0x5a5193fd072782ec5bbc3a0,29,55),(0x61624ca4102b5a6f081ca40,30,34),(0xf0f984729f983f9ac1764c,31,32),(0x6c0704b9c4a41ceafdf2cfc,31,34),(0x5d494921b8a75389d450b22,31,44),(0x50f298e42ad572f5fae578,31,50),(0x51196bc69756d76f40b6032,31,55),(0x34448f9053fdaf14aa21572,32,52),(0x58a50f8477142190c87ff02,32,54),(0x44c2c916f26aa99b3b9f294,33,35),(0xafc7040ba710dae8a51c14,33,44),(0x34e8ae3c053b27577592932,33,51),(0x6efd4a440aabfab91ff734e,33,55),(0x8aa9aad11a032b0213fb3c0,33,56),(0x1605b7841bf2e192933292,34,39),(0x2ed6b19c8f7c0f942d94f4a,34,41),(0x1b87e5cf96474562169314,36,40),(0xd424bd74c223f898b18f85,38,44),(0xa2396cb39f669e132aa275,38,49),(0x1551fc1f2b274462de18a0b,38,51),(0xe6fb6261385a68fc554cc9,38,52),(0x88ddabc00ee7e8fa3e30a3,38,54),(0xad5f5c94c862f9ec0d5,39,39),(0x193351229325405b31ca68,39,49),(0x75528c0d0f3e1f8e25de86,39,50),(0x5fcfa1a62bce8543d5ecda,39,56),(0x86be2becba6475960af98c,39,57),(0xa14f63869e74536807f5ef,40,44),(0x1082ef61809bd9c3dbe72b5,40,49),(0x22c02b0321f9f799a974bf,40,54),(0x74390665bb477cc893592,40,55),(0x221c20136ff059218d47b6,40,56),(0x18b127936faad05aa5ee60,40,57),(0x4c437cc99571320c15916b,41,44),(0x9c5df519ad061cbdc77252,41,52),(0xe810e56d55c426cd4f14a1,41,55),(0x402ff9e9d3aa422f33ccb2,41,56),(0x29e6ceb938d95519cab368,42,49),(0xdd999037e7b1ef4cdf540c,42,55),(0xa31f3a0250cd6283c7d69f,42,56),(0x552b074c364b056dc2e0c6,42,57)]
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
theorem conclusion : AffineWireTree.Solves t9193 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9193

namespace W113Vega13.C00.N9198
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9198
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9198.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4a01a77fe158789255ac,0x110101000112,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,0x5178e315fd904c287f9c,0x1001010121100,[.raw 2 0x1f7775f 21 0x1310209040537053014240a230221061d0219140f]⟩,⟨2,0x3ddc6e9cb77546df5c8a,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x421f4b8fd3bca2b4775a,0x110101000211,[.raw 2 0x35ddff5 8 0x133020131020904]⟩,⟨2,0x20ef98755ace605ac9c0,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x795dd93d0345d0265424,0x1020010001110,[.raw 2 0x1ff7f57 32 0x1380201e1360e2a012901c822018c2001b41d01e61c0a1a0182195a1806a015]⟩,⟨2,0x2aed47994e854ba04c14,0x1000010121100,[.raw 2 0x1ff775f 22 0x13102012a01290128012701261421461d141a01af11]⟩,⟨2,0x89ae1dd8487ebb3b000,0x110101001121,[.raw 2 0x35ddf5d 8 0x133020304013402]⟩,⟨2,0x1d4d0216759b8d67de7a,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b02053805370a220420021d021802120a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9198.length) := [(0x14bae72b1af005dfcb648,3,32),(0xa712deaf3ff19e9de14,3,38),(0x38530df2f547604447c8,3,40),(0x98902cbcb5531ea281c,3,41),(0x257f725312e51abf19dc0,3,48),(0x1c656bdbfdca1b1d1e54,6,39),(0x40b79eaa0b7ad86d070,13,55),(0x1d31484335c7bfb7643e,13,56),(0x5b53b0cc618ba4fe2a8c,14,36),(0x7c64391c14d1990064f4,14,52),(0x50ad19218ba1c047371a,14,55),(0x5c25eb6d4f6c6428d1f6,14,56),(0x19c824f1da22a6ef414c,16,17),(0x6a5318dc1348a5169a64,16,35),(0x450a92cefcf9544172fa,16,56),(0x1d82aa3af4bec575e628,17,18),(0x8b1e01fecd95964ab0d4,17,19),(0x13ddb95a8ba470b56e04,17,24),(0x90daab04bd605cabe808,17,34),(0x2b231c7f9fd06705ed28,17,36),(0x9757d865df3a765d162e,17,55),(0xcd44a00d0b59d75af478,17,56),(0x4853506e5ba489cc1fd0,18,25),(0xe200dc6025461eabd476,18,46),(0x1058a670372abd2d39a,18,48),(0x8b0d085fca8c6e3f95e2,18,56),(0x48a8b9a0d7e6c865734,19,25),(0x330e3c53783e532b5950,19,29),(0x249d610c30de33fd2250,19,55),(0x104ce24b3cb87d680c76e,19,56),(0x28e7842c8da44389658,20,32),(0x18dd822842ebde1c63d2,22,49),(0x4617e5fb58bb2c01bec0,22,52),(0x7b4651be2a1798f56058,22,55),(0x65f3744f0e42b84e3c6,23,39),(0x57ccb084a8ef557e2f9c,24,24),(0x558841d6e0308dc99a98,24,32),(0xe7b5f618dbae3f7668a,24,39),(0x277d3b512d97881e3f92,24,54),(0xdb1138a0745268ec29b8,24,55),(0x3d1c9d6f3db8fb0f4b98,25,29),(0x9dc1521276d899e699e6,25,44),(0x18deacf5326287cf023e8,26,35),(0x3272db4d13b27bde2d12,26,49),(0x8a0929a3edc75ee369b6,26,52),(0xb60d92c87fa42542dea8,26,54),(0x59c7676887e113704f78,26,56),(0x7213c1584411d2175bc,27,39),(0x6c99bce7668fa0e03490,28,29),(0xd10d1a7c6737c6ca460,28,32),(0x2118150622f3c7d4bc00,29,29),(0x96a223e9967c09c0af28,29,34),(0x1695aba67240d8198b234,29,35),(0x59dbfb33e9bd6d4c94a,29,42),(0x1d61fe29ab11030556c,30,32),(0x27d23c51ecddda49a76f4,30,35),(0x1fb73dfa5cc14c569fe0,31,32),(0xb05cfb2cc8966bb3ea,31,42),(0x8a1232533e6c82e401c,31,48),(0x6e0c0926fb0d24666a26,31,51),(0x532b4c6c474c9800d76,31,53),(0x9e80fb34e965a48e6a0a,31,54),(0x51e9f43803cb290b006c,32,34),(0x291696fa32f98a272932,32,51),(0x7422f7c69aefaff00b88,33,35),(0x45628f26c1bb5dfb4d4c,33,51),(0x80a908d0b53b00c08a70,33,56),(0x214585be4f60244887c0,34,38),(0x25b5da6551b9cf37566c6,34,46),(0x8dc138487e7bd0c68e6,35,41),(0x2151888c61f773a06f064,35,52),(0x9b407e46c99c669f002,39,43),(0x136bc4e14b23ffd1660c,39,47),(0xeb4afee62ebd8bb4657,39,51),(0xed87ece7bea62b18b8e,39,54),(0x81a284711e41318af741,44,49),(0x2e63b187bd027315a2c2,44,52),(0x8125daa41fc33f0c65f5,44,54),(0x56b3a192911a8e1f6fee,47,51),(0x7421e43f3ee41e376a04,50,55),(0xd01ecfb636edaaf8e32a,51,51),(0x1cae34c68950408d09ccd,56,56)]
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
theorem conclusion : AffineWireTree.Solves t9198 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9198

namespace W113Vega13.C00.N9199
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9199.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3fda5,0x110101000112,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,0x289de,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x31537,0x1001010121100,[.raw 2 0x1f7775f 21 0x1310209040537053014240a230221061d0219140f]⟩,⟨2,12276,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020904013302]⟩,⟨2,14913,0x110101000211,[.raw 2 0x35ddff5 8 0x133020131020904]⟩,⟨2,73738,0x1021010001011,[.raw 2 0x1f77f75 19 0x12c02053805360a340a33052b082002180f0f]⟩,⟨2,8195,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x3fb46,0x1010010000112,[.raw 2 0x1df7fd7 8 0x135020138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9199.length) := [(35880,0,0),(71297,0,1),(70704,0,2),(71257,0,3),(72260,0,4),(71290,0,5),(71027,0,6),(71676,0,7),(70512,0,8),(71462,0,9),(71173,0,10),(68696,0,11),(72271,0,12),(35334,1,1),(69773,1,2),(71042,1,3),(70685,1,4),(72269,1,5),(71666,1,6),(72935,1,7),(70739,1,8),(71877,1,9),(72058,1,10),(70103,1,11),(70874,1,12),(35556,2,2),(71399,2,3),(70600,2,4),(71668,2,5),(71103,2,6),(72182,2,7),(72142,2,8),(71750,2,9),(70901,2,10),(72534,2,11),(71047,2,12),(35658,3,3),(71303,3,4),(71689,3,5),(71694,3,6),(70435,3,7),(71645,3,8),(70711,3,9),(72268,3,10),(72317,3,11),(69322,3,12),(0xc3a908,3,35),(0x1c924c,3,43),(0x6d2aa5,3,48),(0x82dc1,3,49),(0x168c28,3,52),(0xae2e4,3,54),(36148,4,4),(71277,4,5),(71314,4,6),(71246,4,7),(70938,4,8),(70858,4,9),(70845,4,10),(71064,4,11),(70943,4,12),(35598,5,5),(71851,5,6),(70257,5,7),(71149,5,8),(70456,5,9),(71272,5,10),(72253,5,11),(70910,5,12),(35955,6,6),(70762,6,7),(71110,6,8),(70769,6,9),(72077,6,10),(70956,6,11),(70425,6,12),(0x254841,6,34),(0x203b80,6,52),(35316,7,7),(70776,7,8),(71446,7,9),(71603,7,10),(70720,7,11),(71893,7,12),(36140,8,8),(71249,8,9),(70869,8,10),(72824,8,11),(71211,8,12),(35821,9,9),(70667,9,10),(71968,9,11),(72211,9,12),(0x2368c3,9,36),(0x2c1473,9,52),(0x180872,9,54),(34754,10,10),(72487,10,11),(72936,10,12),(34884,11,11),(71081,11,12),(34734,12,12),(0x9d47e,17,36),(11889,17,39),(0x4c0f4,17,51),(0xd6f1c,17,52),(0x7fc74,17,53),(84517,17,54),(0x77e26,17,55),(35806,18,25),(4964,18,39),(18335,18,52),(89867,18,56),(35955,20,52),(0x9a693,20,55),(3957,22,39),(0x197d1,22,52),(7626,23,39),(40923,24,39),(0x7f7ec,24,49),(0x3b356,25,44),(0x188e9,25,48),(0x36e86,25,52),(0x41c18,25,54),(59825,26,48),(0x2683e,26,54),(15589,27,39),(16906,29,29),(0x12c0e1,29,34),(3761,29,52),(11899,29,55),(0x890f5,29,56),(12557,31,39),(56134,31,44),(0x39559,32,34),(15464,32,39),(0x2f226,32,51),(78046,32,55),(0x3d35e,34,47),(0x1e3a76,34,49),(0x659d0,35,36),(40209,35,39),(0x167eeb,35,47),(77427,35,48),(0x48d61,35,49),(0x3eafac,35,52),(0x14d3e0,35,55),(0x2036d8,35,56),(490,39,39),(72072,39,51),(7223,39,54),(17786,39,56),(0x5644b,43,56),(0x5a2fb,44,46),(0x4bf2f,44,47),(0x15c553,44,52),(0x5a08f,44,55),(0x73d31,44,56),(0x872c0,47,51),(0x57133,47,53),(0x10024e,48,56),(16675,49,49),(0xc24dd,49,51),(0x26b96,51,52),(0xd866a,51,53),(0x172065,53,55),(0x2406d,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(728,![8,26,5,13,0,-15,9,-9,-9,-17,-40,32,35]),(943,![13,-31,-37,-1,-14,14,10,40,-2,4,-17,32,-8]),(53202,![0,2,-3,3,1,3,4,-1,-2,-3,1,-1,-2]),(45,![3,22,-27,28,8,28,40,-12,-24,-32,12,-12,-21]),(0x1e650,![0,1,-3,-1,-1,-2,4,-2,3,3,1,0,1]),(292,![31,29,-24,-29,-3,-13,-6,30,-36,13,2,-40,24]),(356,![40,9,2,-30,12,-20,-7,-19,-7,-11,11,31,-39])]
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
theorem conclusion : AffineWireTree.Solves t9199 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9199

namespace W113Vega13.C00.N9200
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9200.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,37260,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013702]⟩,⟨2,72750,0x2110010000111,[.raw 2 0x35f7fd5 8 0x136020104013702]⟩,⟨2,0x4d620,0x2010010000111,[.raw 2 0x3df7fd5 8 0x135020137020b04]⟩,⟨2,0x1f00b,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x18925,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020904013302]⟩,⟨2,0x339d7,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x1a685,0x110101000112,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,25819,0x110101000211,[.raw 2 0x35ddff5 8 0x133020131020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9200.length) := [(63113,0,0),(0x1e147,0,1),(0x1e0a0,0,2),(0x1e84b,0,3),(0x1ee18,0,4),(0x1e4ca,0,5),(0x1e56e,0,6),(0x1e619,0,7),(0x1e712,0,8),(0x1e5a1,0,9),(0x1e5de,0,10),(0x1e6a6,0,11),(0x1eac5,0,12),(53474,0,29),(63427,1,1),(0x1e9a8,1,2),(0x1ec93,1,3),(0x1e299,1,4),(0x1eb44,1,5),(0x1ea3d,1,6),(0x1e9c7,1,7),(0x1e80b,1,8),(0x1e502,1,9),(0x1e6a3,1,10),(0x1e3b7,1,11),(0x1e627,1,12),(63346,2,2),(0x1e650,2,3),(0x1e3fd,2,4),(0x1e873,2,5),(0x1e40e,2,6),(0x1e9a3,2,7),(0x1e853,2,8),(0x1ed0c,2,9),(0x1e8d9,2,10),(0x1e662,2,11),(0x1e634,2,12),(62908,3,3),(0x1e75e,3,4),(0x1e9af,3,5),(0x1ecfe,3,6),(0x1e479,3,7),(0x1e576,3,8),(0x1e196,3,9),(0x1eac8,3,10),(0x1e4bf,3,11),(0x1e2b8,3,12),(0x3f1e2,3,18),(0x3b7d5,3,34),(0xf4dbb,3,35),(0xaea19,3,36),(0xcf44b,3,48),(0x321f6e,3,49),(0xc8d7f,3,52),(63391,4,4),(0x1e56b,4,5),(0x1e6c4,4,6),(0x1e23a,4,7),(0x1e4a5,4,8),(0x1e5b0,4,9),(0x1eb42,4,10),(0x1e5a5,4,11),(0x1e51c,4,12),(62619,5,5),(0x1e8fc,5,6),(0x1e85c,5,7),(0x1e7b7,5,8),(0x1e604,5,9),(0x1e6fd,5,10),(0x1e5c8,5,11),(0x1e683,5,12),(62598,6,6),(0x1e963,6,7),(0x1e891,6,8),(0x1e3c2,6,9),(0x1e4e0,6,10),(0x1e455,6,11),(0x1e971,6,12),(62618,7,7),(0x1e837,7,8),(0x1e83e,7,9),(0x1e5a0,7,10),(0x1eb52,7,11),(0x1e7ed,7,12),(62447,8,8),(0x1e827,8,9),(0x1e6be,8,10),(0x1ea22,8,11),(0x1e7d8,8,12),(63215,9,9),(0x1e853,9,10),(0x1eac5,9,11),(0x1e751,9,12),(0x258150,9,34),(0x3814c,9,47),(0x478e60,9,52),(62932,10,10),(0x1e2b6,10,11),(0x1e508,10,12),(62857,11,11),(0x1ed33,11,12),(0x376cd,11,17),(0x19d0ac,11,35),(0x11e11b,11,51),(62576,12,12),(12347,17,36),(0x278c1,17,51),(0x1b0df,17,52),(89528,18,18),(2523,18,29),(0x763d9,18,52),(0x19545,22,29),(7882,22,47),(0x3a34d,22,52),(7036,24,29),(0x2114e,24,35),(34282,24,39),(0x85a97,24,52),(0x6f493,24,53),(96285,25,55),(75790,26,29),(0x7b83f,26,48),(0x2efed,26,52),(38262,26,54),(15057,27,39),(64529,27,53),(0x545ad,27,54),(0x1c41b,28,44),(0x56c73,29,34),(6085,29,35),(0x8d41d,29,45),(0x8623f,29,53),(0x2755a,31,35),(16608,31,39),(0x8549a,32,34),(1050,32,39),(0x94d50,32,51),(0x4ae59,32,53),(0x107004,34,35),(0x1160cc,34,44),(0x1718e7,34,46),(0x241599,34,49),(0xa126e,34,54),(2586,35,40),(0x48e160,35,44),(0x309368,35,47),(0x382df4,35,49),(0x3f6f4c,35,52),(0x305948,36,44),(99,39,39),(33064,39,49),(34519,39,51),(1627,40,44),(0x3df12,43,44),(0x43e27,44,44),(0x1ed58d,44,46),(0x866af,44,47),(0xf38ce,44,53),(63283,46,54),(0xcec29,46,55),(0x349b1,47,50),(0x1dd977,47,51),(0x99b92,49,49),(0x1eb40,50,54),(0x26fa26,51,52),(0x6ae06,51,54),(0x761af,53,53),(0x44166,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(56060,![1,-3,-2,-2,-2,2,1,4,2,0,1,-3,-3]),(38309,![1,1,-4,0,-2,1,3,2,1,-3,-4,2,3]),(415,![12,11,-35,3,-23,6,27,18,9,-28,-40,22,28]),(186,![40,-31,-36,7,40,-15,1,-21,-8,-18,11,-4,0]),(128,![10,-35,6,-40,-3,-17,-22,9,8,32,-13,34,21]),(1326,![28,14,14,-37,-22,4,40,-26,-17,-10,26,39,-34])]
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
theorem conclusion : AffineWireTree.Solves t9200 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9200

namespace W113Vega13.C00.N9202
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9202.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x204d5,0x110101000211,[.raw 2 0x35ddff5 8 0x133020131020904]⟩,⟨2,0x59a37,0x1020010000111,[.raw 2 0x1ff7fd5 23 0x1350214370a36052c0a220a20021d0c1c0618320b2d13]⟩,⟨2,0x37bad,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,97628,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x18b03,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020904013302]⟩,⟨2,73513,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9202.length) := [(42097,0,0),(83184,0,1),(83330,0,2),(82849,0,3),(84467,0,4),(82415,0,5),(83424,0,6),(82660,0,7),(83221,0,8),(82260,0,9),(83026,0,10),(82399,0,11),(82511,0,12),(41906,1,1),(83203,1,2),(83482,1,3),(82903,1,4),(83254,1,5),(83292,1,6),(83189,1,7),(83227,1,8),(83254,1,9),(82770,1,10),(83571,1,11),(84026,1,12),(41556,2,2),(83239,2,3),(83220,2,4),(83445,2,5),(82696,2,6),(83300,2,7),(83011,2,8),(83966,2,9),(82905,2,10),(83749,2,11),(83894,2,12),(41715,3,3),(82687,3,4),(83403,3,5),(83452,3,6),(83387,3,7),(83346,3,8),(83145,3,9),(83214,3,10),(0x161a4e,3,11),(83501,3,12),(0x856fd,3,29),(83692,3,48),(0x138661,3,49),(0x10f69d,3,55),(42312,4,4),(82553,4,5),(82988,4,6),(82708,4,7),(83059,4,8),(82847,4,9),(82771,4,10),(82721,4,11),(82859,4,12),(41700,5,5),(83700,5,6),(83445,5,7),(83519,5,8),(82997,5,9),(83746,5,10),(83043,5,11),(82835,5,12),(41407,6,6),(83450,6,7),(82945,6,8),(83693,6,9),(82978,6,10),(83792,6,11),(83812,6,12),(41720,7,7),(83347,7,8),(83186,7,9),(83657,7,10),(83155,7,11),(82952,7,12),(41531,8,8),(83601,8,9),(83153,8,10),(83590,8,11),(83549,8,12),(41540,9,9),(83836,9,10),(82869,9,11),(82685,9,12),(0x1bb45d,9,29),(79248,9,32),(0xa7434b,9,34),(0x205f9,9,36),(0x8418d,9,48),(0x285bea,9,55),(41704,10,10),(83607,10,11),(83332,10,12),(41515,11,11),(83006,11,12),(0x8232c,11,18),(0xf9967,11,22),(0x69f42,11,24),(0x2179c,11,26),(0x3a210,11,31),(0x3314f3,11,35),(0x758a8,11,49),(0x40e07f,11,51),(0x4e3ab,11,54),(41667,12,12),(0x652e8,17,36),(5203,17,47),(0x15f14e,17,49),(48347,17,51),(0x6cdac,17,52),(37352,18,19),(0x3db01,18,29),(0x1f3f8,18,46),(0x1a464,18,51),(0x3563c,18,52),(0x89a92,18,53),(0x21f8d,18,55),(0x20835,19,53),(79817,24,29),(13391,24,39),(0x22190,24,54),(0x2898f,25,44),(0x268ac,26,48),(48227,26,52),(0x6b0f2,26,55),(93303,27,34),(20380,27,39),(41654,28,54),(0x12e09f,29,35),(0x4f6cf,29,45),(19696,31,34),(0x984ab,31,35),(0x4ae0c,31,48),(63198,31,55),(0x81fb4,32,34),(0x4fbbf,32,54),(1546,34,39),(0x119c23,34,46),(0x23311,34,47),(0x4ace40,34,49),(0xff73d,34,54),(0x81b0c,35,44),(0x44c23,35,47),(0x84211,35,48),(0x24e911,35,49),(0x17e28b,35,52),(0x144a93,35,54),(0xd2366,35,55),(0x1f5466,36,44),(1085,39,39),(33351,39,46),(1002,40,54),(27691,44,44),(0x1cf9f,44,46),(0x2936dd,44,49),(0x3c352,44,52),(87258,44,55),(0x3055e,45,54),(0x351cb,46,54),(0x59801,48,51),(0xa5de2,50,52),(0x9867b,51,51),(0x1927af,51,55),(0xb027c,52,53),(0x171eff,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(958,![12,40,10,9,9,-20,6,-19,0,-17,-30,4,35]),(977,![9,12,-40,24,-25,25,19,16,-2,-35,0,-1,-3]),(6898,![1,2,-1,3,4,0,-3,-2,-3,-1,2,-1,-3]),(732,![7,22,-8,26,40,2,-26,-20,-30,-9,23,-11,-32]),(426,![39,-15,-37,0,12,24,-40,11,-24,38,-25,31,33])]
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
theorem conclusion : AffineWireTree.Solves t9202 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9202

namespace W113Vega13.C00.N9205
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9205
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9205.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xf40bec8af9ecb597af43c,0x110101000112,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,0xadb45be9519c29c8c2038,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x3636f9f6400098d5893cec,0x110010000121,[.raw 2 0x35f7fdd 31 0x13902018c364b35053414312d30142c01270819081410130c12121101a019]⟩,⟨2,0x17715520ed89064b4f4004,0x1001010121100,[.raw 2 0x1f7775f 21 0x1310209040539053014240a230221061d0219140f]⟩,⟨2,0x12401743a503af5cd2c664,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x58722a7797f0344ba8510,0x1011011000012,[.raw 2 0x1d75ff7 6 0x12b02013702]⟩,⟨2,0x38a490b07427f4356c9c18,0x1010010000121,[.raw 2 0x1df7fdd 8 0x135020136020b04]⟩,⟨2,0x6cfd5ea4c64cb3b71504,0x100100111102,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0xb227b3c49a6d8e29e7d8,0x111101000211,[.raw 2 0x355dff5 8 0x133020904013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9205.length) := [(0x1852cf45f148ac49399d4c,6,39),(0x606428c7af9f84b502b3c,9,39),(0x4c756b68f858430737a7b8,11,22),(0x34099f203d792153860740,13,35),(0x189fdd03d1bb7046b0994c,14,48),(0xb61b647be681f2e52bfb4,14,52),(0x2af5e4f52af87a3e1c2588,15,35),(0x3947a47173aba371c24898,15,54),(0x818720a8d6cc9aa6d75f8,16,18),(0x7ab72226737cd81ef2fc4,17,17),(0x12c205779133b5a8719bd8,17,19),(0x10a27bce09b3a92b89088,17,29),(0x1309a4a863157f4e6227d0,17,32),(0x442f73481bda334c93032,17,39),(0x21729455597c79605c6dc2,17,48),(0x5c97d69265778deec3b93a,17,52),(0x5237ba735d28fe64191284,17,57),(0x1ed2cc9b4bb6c76d17eba8,18,19),(0x30b0c5096e37c610f16a40,18,44),(0x38352fc73ff1d2e6208c0e,18,53),(0x15f2748c38441a5c111da8,18,56),(0x2b75ceaf07ad600c0b744,19,56),(0x5f2b19dd5109dd61c61e0,19,57),(0x5130468cfbdfdf1a652e88,20,57),(0xc7b6e17b14df32c557b58,21,24),(0x1f4c75dcd895b7548e3d60,21,52),(0x68b8b1643fb0e058e55618,21,54),(0x3450099fc3558ed320da98,21,57),(0x125f429e5d8a9330ce9778,22,47),(0x39af7b05005fed0c450f84,22,49),(0x4ce36f498e0aaf70d9b484,22,52),(0x437d7462f8742958696460,22,54),(0xa825b4d3c6cf56e68d7578,22,57),(0x1f2cb7862eced9198b870,23,23),(0x15cafa6feb56cd8e39b80,23,39),(0x10d7bf25b6b1055453ff0,23,40),(0x141e975328bacb6841bf20,24,24),(0x29b5981d0cdc78bf448f8,24,32),(0x390b568a4a0b40303711c,24,38),(0x3f2b69c261ee3ce606bb4,24,39),(0x387cb8db19944d204f6c,24,42),(0x1580d150fbf0f09df0313c,24,43),(0x22993a4b0d8357e547a7c0,25,44),(0x537424615897be6428c098,26,48),(0x1d3d795c953fced0ffc1a8,26,52),(0x20a05afb4e672976c5c300,26,54),(0x38435bf535a55c00e1c798,27,34),(0xb9f5ea4c032e89eef17a8,28,32),(0x4c445e25c0870745f4df4,28,40),(0x184dc461b77982e36e5320,29,29),(0xe64c190cc6e73aa8d50e0,29,32),(0xed19bcdea8baf385c198,29,42),(0xa094cc29c1638f2c9edd4,29,51),(0x1394104bdcdbe19a767608,29,57),(0x63b9a9235aa1ba7a85820,30,44),(0x15ad9b772e1f488d170ce8,30,54),(0x77ff62e36e269d0a8afe4,31,44),(0x20fe1c133f89cf9d88dc0c,31,48),(0x54ce284fab9bb4e54bcbbc,31,53),(0x1f66e1efca57db6fb8f6c,32,38),(0x383de03862588d9198cac,32,39),(0xadcac1d26f896934f624,32,54),(0x13bc57f41d051a6e009774,32,55),(0x3a7dd13cd9ec9d1e4261f0,32,56),(0x1955b6e7c78af99de8c230,33,35),(0x114c381764c8808337cc0,33,48),(0x35a4be34ccdaa5bc709884,33,52),(0x4bb1bf827183eaeb302608,33,54),(0x41a05de6658b930d9be8,34,38),(0x32461cfe5a28c98280798,35,40),(0x27cb80d08144e3dcffe86,38,51),(0x8b89d0f81eab4a6138d61,38,53),(0xe7dbf1d84b3e8c9b89cc,39,43),(0x3f89aade21474dd661f92,39,44),(0x141b5901fbb4a956938de,39,50),(0x10a76d00fc78151d264018,39,51),(0x73be318fb1fb4bb55c908,40,43),(0xa1b68436496446ffdff7d,40,53),(0xbc639c014a4c214fc497c,40,54),(0x3542ccd8b2f7d29377514,42,57),(0x62c077c31a3e49b94b5852,48,51),(0x997bab0b28d527fad26946,48,55),(0x4ce23d1d47479b20312e68,48,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t9205 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9205

namespace W113Vega13.C00.N9206
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9206.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2aba0deaaa5dd98157ad574,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013902]⟩,⟨2,0x26268d62c8997d8462e7d80,0x110010002111,[.raw 2 0x35f7fd5 6 0x13802013902]⟩,⟨2,0x8bf04b4b6a35d6d23250ef4,0x2010010000111,[.raw 2 0x3df7fd5 8 0x135020139020b04]⟩,⟨2,0x389020f3105cdd2a26c29d0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902012e02]⟩,⟨2,0x6fc22058d7ae36f8dd11b0,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020904013302]⟩,⟨2,0x284dfea77f70de2360c150c,0x110010001121,[.raw 2 0x35f7f5d 10 0x1380201390134013306]⟩,⟨2,0x8f32a822a2b00b7aaf9dc0,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0xdbfcb16c181d0ac3c1302e4,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xc67bf29b1af85d9a384114,0x110101000112,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,0x19dc7529b354f98689f5888,0x110101020011,[.raw 2 0x35ddff5 23 0x53805330531053014240a23081d021914110131020904]⟩,⟨2,0x7fdc513423d45a85c0066b0,0x1010010000121,[.raw 2 0x1df7fdd 8 0x135020136020b04]⟩,⟨2,0x4cc9d14d55e1b2f2559bd68,0x1000010121100,[.raw 2 0x1ff775f 22 0x13102012a01290128012701261421461d141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9206.length) := [(0x4b8e19d8b50a0967ad49378,13,53),(0x4b8e19d8b50a0967ad49378,15,53),(0x4531216c9a7cb28e329f630,16,54),(0x683979f7e48a92bf6a52ac8,16,56),(0x79d0dcc758fa0ecfeab80f0,17,17),(0xfcf800658e707241b58fc,17,39),(0xe2c6e65cf48d12fec0bc250,17,52),(0x5de6c34e67aecedea9e3508,18,19),(0x1ae29c0df26f7c85a08ceaa0,18,48),(0x1fa60076fd97137586c82054,18,52),(0x185512f422345eba53652df4,18,56),(0xcffcd543307654e3d58918,20,32),(0x2eb98a9b29410b7ac447be0,21,29),(0x13317d1c97fbaa6e1b5f028,21,52),(0x649b3f84b9dff2ec1dd804,21,56),(0x2431c8490a3dad04d8922a0,22,32),(0xd61a92b2ae5b9d9d190c820,22,47),(0x33d3daf4763d3a482291a94,22,49),(0x2f90e5785d9b4ee89ce1bdd4,22,52),(0x7eb6f09e443a0193e8ebcc4,22,56),(0x397d4925fcdfc204ebab928,23,36),(0x83e5c6b996ace8cae31d14,23,40),(0x7b2803711f21a436b6ca50,24,27),(0x5d63ac2275e64cd7eea68c0,24,32),(0x1c709e8bf6fc123436dd758,24,37),(0x7be1895b57d3e2e7a15034,24,38),(0x35d9bfb30a1f6ef8173bf4,24,39),(0x33e7f0570513f10e3d66ac,24,42),(0x85d7656a2ee0563bfcbfbd8,26,48),(0x1705c8a142346c9ed0ec0c60,26,52),(0x3b29e1c6bde7b1793c8b85c,26,53),(0x2af4c60737df2c781e6f088,27,34),(0x2ae68fc38d920d1f3659448,27,37),(0x2191b1b828abf65e03511c,27,40),(0x19983964d33f82b2d4cdd0,27,42),(0x36b38923348c9ad06823ed0,28,29),(0x3f09d50b4bd8dbc7fc0bc28,28,34),(0xbb2b96ddc86a037f32ac790,29,29),(0x27f335459e1186d605b83448,29,35),(0x3a6ead4b3ba709ee4c701c,29,42),(0x513d4c6099dc2d28f70ead4,29,50),(0x1557a98c93063e5fae93b10,29,51),(0x137093bc2e4860736b7b60a4,29,53),(0xa34bb8205f809fa21e1c6bc,29,55),(0x4b63d1fdac1fb9f6fdf5f48,30,35),(0x5959ba6cbc3fb7725baec4e,30,54),(0x64560e40ae5d0fdd9d3f238,31,36),(0x927a2e723bce392454e98cc,31,44),(0x3992ff809e04b49bf0f5b38,32,32),(0xd1eab3a347f9ceca6c0bc38,32,34),(0x14b6141cc2801513f2a0f664,32,44),(0x45a3c9132093c51b7f095cc,32,54),(0xb92b5ac94c85ee900be3d40,32,56),(0xf9e83ad7a7b754553772fa8,33,35),(0x1dcef0207059285382e8408,33,48),(0x10060b77d3f3523b500f6188,33,49),(0x1f2fc6f46733e783ed7ee84,33,52),(0x4e621bd7c9f9f9426cb6228,33,53),(0x7186e302fe7c471ae3b0fec,33,56),(0x5a106e7f5fe8a9e5dbae504,35,38),(0x14d1889f7874ac74fd26c72,38,53),(0x780d0ce5e090d3fcf8e08,39,39),(0x11b2870bf431433ea5b6384,39,46),(0x185b6beeba57d18d1b0cf62,39,47),(0x15d541e689b5e5593333d14,39,49),(0x3b1170d8c21296195cfb966,39,51),(0x5af9e6e029644bff60f5a0,39,55),(0x812de038657ae00d88f9f6,40,44),(0x18f8dcb0ca7d738a7e20586,40,53),(0x7d3cb699924a2360e2e5d1,40,54),(0xb6e03f919891c36a5f2119,41,54),(0x1910004a6bb8193c0542899c,44,53),(0x2405b448cf89845fd2ee3b8b,48,54),(0x179d3d333f71c380571b23b4,48,55),(0x895d2f4d632673615bf2ab8,48,56),(0xada89b203b7f5e8b40143e7,49,54),(0xd1d4b40be463ea4ab1812dc,52,55),(0x1c3e61a0f2bf9b3b32ba0e42,53,56),(0x47dc9b6f7c17b2862696772,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t9206 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9206

namespace W113Vega13.C00.N9207
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9207
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9207.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x763e8ed4474b02a45ec94a,0x2010010000111,[.raw 2 0x3df7fd5 10 0x135020138020b020306]⟩,⟨2,0x43fae38daaa283ebb2e7bc,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012e02]⟩,⟨2,0x185ddfdb20b547009d1d6,0x1001100111002,[.raw 2 0x1f5f57f 10 0x1380137012c06012e02]⟩,⟨2,0x8576216f6fc1e4593059b6,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x2bb5d2e519c223b759e246,0x2010010001111,[.raw 2 0x3df7f55 12 0x1330131012c060138020b04]⟩,⟨2,0x3b1ca4d4e412fa2202391c,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0xd9ad7c0217fe252fc374c,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020904013302]⟩,⟨2,0x215e4dc0b26418e08dd54a,0x1001200111001,[.raw 2 0x1f7f57d 10 0x1380137012c06012f02]⟩,⟨2,0x1d57a2616693f1f786e9f6,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013802]⟩,⟨2,0xaa941552f0bdcff49524e,0x110101000211,[.raw 2 0x35ddff5 8 0x133020131020904]⟩,⟨2,0x47bfc16d5fdbb36c67b254,0x1010010000121,[.raw 2 0x1df7fdd 8 0x135020136020b04]⟩,⟨2,0x61c8fcd8c6408e88b4b54a,0x1000010121100,[.raw 2 0x1ff775f 22 0x13102012a01290128012701261421461d141a01af11]⟩,⟨2,0xb2e50e51d54a04ec0bba4,0x110210001111,[.raw 2 0x35f7f55 10 0x137012f012c06013802]⟩,⟨2,0x7ed0cc5c85516e5b81a4c,0x111101020011,[.raw 2 0x355dff5 22 0x12a01290128012701261421461d141a01af11013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9207.length) := [(0xf12b50397ed3d2df229074,11,17),(0x8489202e80e3dbc5b710a8,13,53),(0x1c38d6e0bc7b606f0aaadc,14,17),(0xb535e6ce90cc7879c151fc,15,35),(0xa476d85ade40b100c66f00,15,44),(0xf96d8e1d08123e786155ce,16,49),(0x54790dbadda1cd921fd676,16,54),(0x54790dbadda1cd921fd676,16,55),(0x59b7c71affdbfc1947f31c,17,17),(0x42fb6b8defb8076a9d6218,17,48),(0xc35c1c8862fd1464e8da9e,17,52),(0x98f0b851b2e5df1ade3d90,17,53),(0x740ea9cc5fe23ca5af7cd4,18,18),(0xbd4d7e303a1f61a18ad34,18,25),(0x6eb494a4a792b4d28ea274,18,36),(0x695e292d88cfb3fe79c4f2,18,48),(0x26c3be40a7ad41b1acc6e02,18,52),(0x1f027b6bc6d1f33c1b77ba,19,52),(0xd794940e5b875ba24d9104,20,34),(0x680ad9b83e248ac5b22fc,20,35),(0x60c68841f80d8f1179c9d4,21,44),(0x5094dc1b6f21e1223b78bc,22,32),(0x45f74eeccf3ee6490c8d46,22,49),(0x21bc34646ec951b9d6db642,22,52),(0x2e18e7a3f2da54f92d6138,24,27),(0x4663a8019707868dfc97ec,24,32),(0xb5956f310daae9400e969c,24,35),(0x2a4148af5549e1cd35ad8,24,39),(0x5198bc4a0c92bd45518e,24,40),(0x65a8645ac2ff3f2665f5fa,24,56),(0x45a70b42bbcc74d16b77c8,26,35),(0xcb3025618f4204b1db812,26,48),(0xb1cc3393cceb662ced5c8e,26,49),(0xc1a0983da324a5e2205bb0,26,52),(0x1613c2cdefac80a3cdf30,27,27),(0x15ac555d880352b2e502400,27,34),(0x92624b94140b684edc396c,29,29),(0x8ae3c730caf65ca80f66e4,29,34),(0x407784b81bc32b71375e4c8,29,35),(0x22a6bc88988efaa938762c,29,50),(0xde24b4b447cb51fb191bfe,29,51),(0x1236cfd987592c617cc9cf2,29,53),(0x81bc91bb77869aa454669a,29,55),(0xa4dcc133d28fccbd06b568,29,56),(0x466655cd8f8126fcf07f04,30,35),(0x7a5fa30ec88abfea0001c,31,31),(0x1018856aefa6c438e77806c,31,36),(0x3d499a11540916bdea6a2,31,39),(0x62030a1bb7e38d5392e70,31,40),(0x13c94ca57c83cd9119f4f0,32,32),(0x1ae2c3c64233045b066178,32,34),(0x73c35e4d6d85ce085c815c,32,44),(0xf1da9117809fe5bc4cb142,32,49),(0x1784d97550df839500e810,32,53),(0x7aed022034caa4368266b2,32,54),(0x9dc66720274d4c493c38a4,33,35),(0xa9151e9a5f7d87fcc6674e,33,44),(0x3d1b66388db36ffbcec0ea,33,48),(0x6f04fbc3d2e1c3235b15fc,33,49),(0x30252ae9fbcf71c121259c,35,38),(0xf6129820ee078c3958999,38,53),(0x5cefed945a12432eb723,39,39),(0x177cfab3bc8166527a388c,39,46),(0x1779b0163426b317de71e7,39,47),(0xd98b46759cb5b0593d5c7,39,49),(0x120806f26a203b8c2589cd,39,51),(0x82b7113f031d5d762f502,39,54),(0xe04b350bc922d9b0f719c,40,44),(0x367b7918a468f06aa4f91,40,45),(0x41a55c90d3bb9e3110f53,40,49),(0x3285ef8b3a44d682f8524,40,54),(0x81993f603431d7136f517,41,44),(0x133a25a0668ac36b08e8a95,44,48),(0x24149d7c69b537d5189d1b1,44,53),(0x25f58d76e3310d931010fce,48,54),(0x32d4ba3bfcb7ec9b71442c2,48,55),(0x1541858adad59100b3d91d7,52,54),(0x79f91ef9ce0dee39484ebb,52,55)]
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
theorem conclusion : AffineWireTree.Solves t9207 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9207

namespace W113Vega13.C00.N9208
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9208.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x34db6,0x1010010002111,[.raw 2 0x1df7fd5 10 0x1330131012c06013502]⟩,⟨2,0x22cf7,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013502]⟩,⟨2,5916,0x101102111000,[.raw 2 0x375f57f 10 0x1350201330131012b06]⟩,⟨2,98765,0x110101000211,[.raw 2 0x35ddff5 10 0x1330201350132013106]⟩,⟨2,40372,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,42650,0x102101111000,[.raw 2 0x37dd57f 6 0x13502013202]⟩,⟨2,0x35de2,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x19a7c,0x1001010111200,[.raw 2 0x1f7757f 10 0x1350132013106013302]⟩,⟨2,0x1f1ff,0x100102111100,[.raw 2 0x37df55f 10 0x1350133013106012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9208.length) := [(1752,0,0),(3135,0,1),(3021,0,2),(3573,0,3),(3214,0,4),(3210,0,5),(2839,0,6),(3264,0,7),(2946,0,8),(2433,0,9),(3363,0,10),(2776,0,11),(3082,0,12),(1624,1,1),(3084,1,2),(3488,1,3),(2809,1,4),(3351,1,5),(3152,1,6),(3335,1,7),(3051,1,8),(2956,1,9),(3030,1,10),(3093,1,11),(3101,1,12),(0xccf72,1,49),(1637,2,2),(3142,2,3),(3075,2,4),(3397,2,5),(2905,2,6),(3275,2,7),(2838,2,8),(3494,2,9),(3080,2,10),(2970,2,11),(3039,2,12),(1697,3,3),(3171,3,4),(2830,3,5),(3234,3,6),(2825,3,7),(3276,3,8),(2186,3,9),(3286,3,10),(3328,3,11),(3143,3,12),(0x247a4a,3,36),(0x20ec0f,3,49),(1400,4,4),(3504,4,5),(3251,4,6),(3338,4,7),(3476,4,8),(3249,4,9),(3371,4,10),(2933,4,11),(2458,4,12),(1246,5,5),(3230,5,6),(2596,5,7),(3367,5,8),(2762,5,9),(3214,5,10),(3455,5,11),(3414,5,12),(1528,6,6),(3314,6,7),(2791,6,8),(3537,6,9),(2707,6,10),(3166,6,11),(3668,6,12),(1366,7,7),(3340,7,8),(2810,7,9),(3157,7,10),(3432,7,11),(3356,7,12),(1285,8,8),(3615,8,9),(2812,8,10),(2928,8,11),(3622,8,12),(2080,9,9),(2929,9,10),(3619,9,11),(3158,9,12),(1719,10,10),(2725,10,11),(2999,10,12),(1590,11,11),(3355,11,12),(76389,11,17),(65206,11,18),(6291,11,39),(1412,12,12),(74320,12,31),(5016,14,36),(0x3145f,14,44),(45421,17,46),(0x392f6,17,52),(0x93496,18,36),(88943,18,46),(0x5b04d,18,52),(52184,20,46),(0x4ff50,20,49),(73215,21,52),(0x7e34d,22,34),(49186,22,49),(0x7b484,22,52),(0x9d436,24,34),(26918,24,39),(0x23058,24,48),(0x36f03,24,52),(0x48023,25,34),(21185,25,36),(66161,25,44),(33603,25,49),(0x3e0cc,25,52),(0x87d3d,26,34),(0x88c92,26,48),(0x3a5e1,26,49),(0x4a70b,27,34),(0x7e561,29,34),(0x8fe3d,29,35),(0x1be87,29,36),(1462,29,39),(1236,29,42),(0x5569f,29,43),(0x479cd,29,44),(32364,29,48),(71532,29,52),(0x6c3bb,31,34),(0x9e94a,31,35),(15590,31,39),(84046,31,43),(0x269d5,31,48),(0xaea65,32,34),(0x1dc285,34,44),(0x1fde0a,34,49),(90047,34,52),(0x22f65a,34,53),(0x224b7,35,36),(0xbe1c1,35,49),(0x64d88,35,52),(0x28364b,36,44),(0xce8ea,36,46),(0x2c0e5,36,48),(0x2ae3d3,36,51),(0x29ede,36,53),(30926,39,46),(20445,39,49),(0x47014,43,44),(0xf4550,44,45),(0x14c823,44,46),(0x2e825,44,50),(0x11395a,46,51),(55719,47,51),(0x734b5,48,51),(0x1ac412,48,53),(0x98575,49,51),(0x2b709c,50,51),(0xdc7f5,50,52),(0x141387,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(48821,![1,1,0,1,-1,-1,1,1,0,0,-4,4,3]),(4863,![3,1,-3,1,3,0,1,-2,-1,-4,0,-1,0]),(53704,![4,-2,-1,-1,-1,-1,3,1,1,0,-4,1,4]),(455,![4,24,15,-2,35,-40,-12,-30,-16,-27,-1,13,36]),(243,![14,-29,2,-20,17,7,-23,-1,3,11,38,-31,-40]),(841,![17,-16,-40,1,-7,12,18,16,17,-8,-5,-5,2]),(2265,![21,11,-1,21,5,-5,-11,-4,-10,-40,11,-8,2]),(1437,![4,3,15,-18,-12,-22,26,-20,40,-21,13,21,-21])]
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
theorem conclusion : AffineWireTree.Solves t9208 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9208

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve9208 : AffineWireTree.Solves t9208 goal := N9208.conclusion
theorem solve9207 : AffineWireTree.Solves t9207 goal := N9207.conclusion
theorem solve9206 : AffineWireTree.Solves t9206 goal := N9206.conclusion
theorem solve9205 : AffineWireTree.Solves t9205 goal := N9205.conclusion
theorem solve9204 : AffineWireTree.Solves t9204 goal := AffineWireTree.combine t9204 l9204 goal solve9205 solve9206
theorem solve9203 : AffineWireTree.Solves t9203 goal := AffineWireTree.combine t9203 l9203 goal solve9204 solve9207
theorem solve9202 : AffineWireTree.Solves t9202 goal := N9202.conclusion
theorem solve9201 : AffineWireTree.Solves t9201 goal := AffineWireTree.combine t9201 l9201 goal solve9202 solve9203
theorem solve9200 : AffineWireTree.Solves t9200 goal := N9200.conclusion
theorem solve9199 : AffineWireTree.Solves t9199 goal := N9199.conclusion
theorem solve9198 : AffineWireTree.Solves t9198 goal := N9198.conclusion
theorem solve9197 : AffineWireTree.Solves t9197 goal := AffineWireTree.combine t9197 l9197 goal solve9198 solve9199
theorem solve9196 : AffineWireTree.Solves t9196 goal := AffineWireTree.combine t9196 l9196 goal solve9197 solve9200
theorem solve9195 : AffineWireTree.Solves t9195 goal := AffineWireTree.combine t9195 l9195 goal solve9196 solve9201
theorem solve9194 : AffineWireTree.Solves t9194 goal := AffineWireTree.combine t9194 l9194 goal solve9195 solve9208
theorem solve9193 : AffineWireTree.Solves t9193 goal := N9193.conclusion
theorem solve9192 : AffineWireTree.Solves t9192 goal := N9192.conclusion
theorem solve9191 : AffineWireTree.Solves t9191 goal := N9191.conclusion
theorem solve9190 : AffineWireTree.Solves t9190 goal := AffineWireTree.combine t9190 l9190 goal solve9191 solve9192
theorem solve9189 : AffineWireTree.Solves t9189 goal := AffineWireTree.combine t9189 l9189 goal solve9190 solve9193
theorem solve9188 : AffineWireTree.Solves t9188 goal := N9188.conclusion
theorem solve9187 : AffineWireTree.Solves t9187 goal := N9187.conclusion
theorem solve9186 : AffineWireTree.Solves t9186 goal := AffineWireTree.combine t9186 l9186 goal solve9187 solve9188
theorem solve9185 : AffineWireTree.Solves t9185 goal := N9185.conclusion
theorem solve9184 : AffineWireTree.Solves t9184 goal := N9184.conclusion
theorem solve9183 : AffineWireTree.Solves t9183 goal := N9183.conclusion
theorem solve9182 : AffineWireTree.Solves t9182 goal := AffineWireTree.combine t9182 l9182 goal solve9183 solve9184
theorem solve9181 : AffineWireTree.Solves t9181 goal := AffineWireTree.combine t9181 l9181 goal solve9182 solve9185
theorem solve9180 : AffineWireTree.Solves t9180 goal := AffineWireTree.combine t9180 l9180 goal solve9181 solve9186
theorem solve9179 : AffineWireTree.Solves t9179 goal := AffineWireTree.combine t9179 l9179 goal solve9180 solve9189
theorem solve9178 : AffineWireTree.Solves t9178 goal := N9178.conclusion
theorem solve9177 : AffineWireTree.Solves t9177 goal := N9177.conclusion
theorem solve9176 : AffineWireTree.Solves t9176 goal := AffineWireTree.combine t9176 l9176 goal solve9177 solve9178
theorem solve9175 : AffineWireTree.Solves t9175 goal := N9175.conclusion
theorem solve9174 : AffineWireTree.Solves t9174 goal := AffineWireTree.combine t9174 l9174 goal solve9175 solve9176
theorem solve9173 : AffineWireTree.Solves t9173 goal := N9173.conclusion
theorem solve9172 : AffineWireTree.Solves t9172 goal := N9172.conclusion
theorem solve9171 : AffineWireTree.Solves t9171 goal := AffineWireTree.combine t9171 l9171 goal solve9172 solve9173
theorem solve9170 : AffineWireTree.Solves t9170 goal := N9170.conclusion
theorem solve9169 : AffineWireTree.Solves t9169 goal := AffineWireTree.combine t9169 l9169 goal solve9170 solve9171
theorem solve9168 : AffineWireTree.Solves t9168 goal := AffineWireTree.combine t9168 l9168 goal solve9169 solve9174
theorem solve9167 : AffineWireTree.Solves t9167 goal := N9167.conclusion
theorem solve9166 : AffineWireTree.Solves t9166 goal := AffineWireTree.combine t9166 l9166 goal solve9167 solve9168
theorem solve9165 : AffineWireTree.Solves t9165 goal := N9165.conclusion
theorem solve9164 : AffineWireTree.Solves t9164 goal := N9164.conclusion
theorem solve9163 : AffineWireTree.Solves t9163 goal := AffineWireTree.combine t9163 l9163 goal solve9164 solve9165
theorem solve9162 : AffineWireTree.Solves t9162 goal := N9162.conclusion
theorem solve9161 : AffineWireTree.Solves t9161 goal := AffineWireTree.combine t9161 l9161 goal solve9162 solve9163
theorem solve9160 : AffineWireTree.Solves t9160 goal := N9160.conclusion
theorem solve9159 : AffineWireTree.Solves t9159 goal := AffineWireTree.combine t9159 l9159 goal solve9160 solve9161
theorem solve9158 : AffineWireTree.Solves t9158 goal := AffineWireTree.combine t9158 l9158 goal solve9159 solve9166
theorem solve9157 : AffineWireTree.Solves t9157 goal := AffineWireTree.combine t9157 l9157 goal solve9158 solve9179
theorem solve9156 : AffineWireTree.Solves t9156 goal := N9156.conclusion
theorem solve9155 : AffineWireTree.Solves t9155 goal := N9155.conclusion
theorem solve9154 : AffineWireTree.Solves t9154 goal := N9154.conclusion
theorem solve9153 : AffineWireTree.Solves t9153 goal := AffineWireTree.combine t9153 l9153 goal solve9154 solve9155
theorem solve9152 : AffineWireTree.Solves t9152 goal := AffineWireTree.combine t9152 l9152 goal solve9153 solve9156
theorem solve9151 : AffineWireTree.Solves t9151 goal := N9151.conclusion
theorem solve9150 : AffineWireTree.Solves t9150 goal := N9150.conclusion
theorem solve9149 : AffineWireTree.Solves t9149 goal := N9149.conclusion
theorem solve9148 : AffineWireTree.Solves t9148 goal := N9148.conclusion
theorem solve9147 : AffineWireTree.Solves t9147 goal := AffineWireTree.combine t9147 l9147 goal solve9148 solve9149
theorem solve9146 : AffineWireTree.Solves t9146 goal := AffineWireTree.combine t9146 l9146 goal solve9147 solve9150
theorem solve9145 : AffineWireTree.Solves t9145 goal := AffineWireTree.combine t9145 l9145 goal solve9146 solve9151
theorem solve9144 : AffineWireTree.Solves t9144 goal := N9144.conclusion
theorem solve9143 : AffineWireTree.Solves t9143 goal := AffineWireTree.combine t9143 l9143 goal solve9144 solve9145
theorem solve9142 : AffineWireTree.Solves t9142 goal := AffineWireTree.combine t9142 l9142 goal solve9143 solve9152
theorem solve9141 : AffineWireTree.Solves t9141 goal := N9141.conclusion
theorem solve9140 : AffineWireTree.Solves t9140 goal := N9140.conclusion
theorem solve9139 : AffineWireTree.Solves t9139 goal := AffineWireTree.combine t9139 l9139 goal solve9140 solve9141
theorem solve9138 : AffineWireTree.Solves t9138 goal := N9138.conclusion
theorem solve9137 : AffineWireTree.Solves t9137 goal := N9137.conclusion
theorem solve9136 : AffineWireTree.Solves t9136 goal := N9136.conclusion
theorem solve9135 : AffineWireTree.Solves t9135 goal := AffineWireTree.combine t9135 l9135 goal solve9136 solve9137
theorem solve9134 : AffineWireTree.Solves t9134 goal := AffineWireTree.combine t9134 l9134 goal solve9135 solve9138
theorem solve9133 : AffineWireTree.Solves t9133 goal := AffineWireTree.combine t9133 l9133 goal solve9134 solve9139
theorem solve9132 : AffineWireTree.Solves t9132 goal := N9132.conclusion
theorem solve9131 : AffineWireTree.Solves t9131 goal := AffineWireTree.combine t9131 l9131 goal solve9132 solve9133
theorem solve9130 : AffineWireTree.Solves t9130 goal := AffineWireTree.combine t9130 l9130 goal solve9131 solve9142
theorem solve9129 : AffineWireTree.Solves t9129 goal := AffineWireTree.combine t9129 l9129 goal solve9130 solve9157
theorem solve9128 : AffineWireTree.Solves t9128 goal := N9128.conclusion
theorem solve9127 : AffineWireTree.Solves t9127 goal := N9127.conclusion
theorem solve9126 : AffineWireTree.Solves t9126 goal := AffineWireTree.combine t9126 l9126 goal solve9127 solve9128
theorem solve9125 : AffineWireTree.Solves t9125 goal := N9125.conclusion
theorem solve9124 : AffineWireTree.Solves t9124 goal := N9124.conclusion
theorem solve9123 : AffineWireTree.Solves t9123 goal := AffineWireTree.combine t9123 l9123 goal solve9124 solve9125
theorem solve9122 : AffineWireTree.Solves t9122 goal := AffineWireTree.combine t9122 l9122 goal solve9123 solve9126
theorem solve9121 : AffineWireTree.Solves t9121 goal := N9121.conclusion
theorem solve9120 : AffineWireTree.Solves t9120 goal := N9120.conclusion
theorem solve9119 : AffineWireTree.Solves t9119 goal := AffineWireTree.combine t9119 l9119 goal solve9120 solve9121
theorem solve9118 : AffineWireTree.Solves t9118 goal := AffineWireTree.combine t9118 l9118 goal solve9119 solve9122
theorem solve9117 : AffineWireTree.Solves t9117 goal := N9117.conclusion
theorem solve9116 : AffineWireTree.Solves t9116 goal := N9116.conclusion
theorem solve9115 : AffineWireTree.Solves t9115 goal := N9115.conclusion
theorem solve9114 : AffineWireTree.Solves t9114 goal := N9114.conclusion
theorem solve9113 : AffineWireTree.Solves t9113 goal := N9113.conclusion
theorem solve9112 : AffineWireTree.Solves t9112 goal := AffineWireTree.combine t9112 l9112 goal solve9113 solve9114
theorem solve9111 : AffineWireTree.Solves t9111 goal := N9111.conclusion
theorem solve9110 : AffineWireTree.Solves t9110 goal := AffineWireTree.combine t9110 l9110 goal solve9111 solve9112
theorem solve9109 : AffineWireTree.Solves t9109 goal := AffineWireTree.combine t9109 l9109 goal solve9110 solve9115
theorem solve9108 : AffineWireTree.Solves t9108 goal := AffineWireTree.combine t9108 l9108 goal solve9109 solve9116
theorem solve9107 : AffineWireTree.Solves t9107 goal := AffineWireTree.combine t9107 l9107 goal solve9108 solve9117
theorem solve9106 : AffineWireTree.Solves t9106 goal := AffineWireTree.combine t9106 l9106 goal solve9107 solve9118
theorem solve9105 : AffineWireTree.Solves t9105 goal := AffineWireTree.combine t9105 l9105 goal solve9106 solve9129
theorem solve9104 : AffineWireTree.Solves t9104 goal := AffineWireTree.combine t9104 l9104 goal solve9105 solve9194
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
    have v9104 : Valid t9104 x := by
      refine push_valid 38 t9034 ⟨negLinear l9034, true⟩ x v9034 ?_
      change 0 < evalLinear (negLinear l9034) x
      rw [evalLinear_neg, e9034]
      exact neg_pos.mpr (hneg 4792 (by decide))
    exact solve9104 x (fun j => hw.nonneg _) (weights_mass w hw) v9104
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := W113Vega13.PhysicalCase.solution
