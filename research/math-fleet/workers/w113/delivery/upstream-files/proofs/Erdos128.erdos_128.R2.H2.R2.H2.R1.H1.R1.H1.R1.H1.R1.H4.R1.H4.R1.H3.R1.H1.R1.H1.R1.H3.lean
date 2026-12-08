import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
def t11714 := AffineClosure.negative t8832 l8832
def l11714 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t12104 := AffineClosure.negative t11714 l11714
def l12104 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t12105 := AffineClosure.positive t12104 l12104
def l12105 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t12106 := AffineClosure.positive t12105 l12105
def l12106 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t12107 := AffineClosure.positive t12106 l12106
def l12107 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t12108 := AffineClosure.positive t12107 l12107
def l12108 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t12109 := AffineClosure.positive t12108 l12108
def l12109 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t12649 := AffineClosure.negative t12109 l12109
def l12649 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t12650 := AffineClosure.positive t12649 l12649
def l12650 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12651 := AffineClosure.positive t12650 l12650
def l12651 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,-1,1,1]
def t12652 := AffineClosure.positive t12651 l12651
def l12652 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t12653 := AffineClosure.positive t12652 l12652
def l12653 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t12654 := AffineClosure.positive t12653 l12653
def l12654 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12655 := AffineClosure.positive t12654 l12654
def t12656 := AffineClosure.negative t12654 l12654
def t12657 := AffineClosure.negative t12653 l12653
def t12658 := AffineClosure.negative t12652 l12652
def t12659 := AffineClosure.negative t12651 l12651
def l12659 : Linear 13 := ![-1,1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t12660 := AffineClosure.positive t12659 l12659
def l12660 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t12661 := AffineClosure.positive t12660 l12660
def l12661 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t12662 := AffineClosure.positive t12661 l12661
def l12662 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t12663 := AffineClosure.positive t12662 l12662
def l12663 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t12664 := AffineClosure.positive t12663 l12663
def l12664 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t12665 := AffineClosure.positive t12664 l12664
def t12666 := AffineClosure.negative t12664 l12664
def t12667 := AffineClosure.negative t12663 l12663
def t12668 := AffineClosure.negative t12662 l12662
def t12669 := AffineClosure.negative t12661 l12661
def l12669 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t12670 := AffineClosure.positive t12669 l12669
def t12671 := AffineClosure.negative t12669 l12669
def t12672 := AffineClosure.negative t12660 l12660
def t12673 := AffineClosure.negative t12659 l12659
def l12673 : Linear 13 := ![-1,-1,1,-1,-1,-1,1,1,1,-1,1,1,-1]
def t12674 := AffineClosure.positive t12673 l12673
def l12674 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t12675 := AffineClosure.positive t12674 l12674
def l12675 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t12676 := AffineClosure.positive t12675 l12675
def l12676 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12677 := AffineClosure.positive t12676 l12676
def t12678 := AffineClosure.negative t12676 l12676
def l12678 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t12679 := AffineClosure.positive t12678 l12678
def l12679 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t12680 := AffineClosure.positive t12679 l12679
def t12681 := AffineClosure.negative t12679 l12679
def t12682 := AffineClosure.negative t12678 l12678
def l12682 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t12683 := AffineClosure.positive t12682 l12682
def l12683 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t12684 := AffineClosure.positive t12683 l12683
def t12685 := AffineClosure.negative t12683 l12683
def l12685 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t12686 := AffineClosure.positive t12685 l12685
def t12687 := AffineClosure.negative t12685 l12685
def t12688 := AffineClosure.negative t12682 l12682
def t12689 := AffineClosure.negative t12675 l12675
def l12689 : Linear 13 := ![-1,-1,1,1,1,-1,-1,1,1,-1,1,-1,-1]
def t12690 := AffineClosure.positive t12689 l12689
def l12690 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t12691 := AffineClosure.positive t12690 l12690
def l12691 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12692 := AffineClosure.positive t12691 l12691
def t12693 := AffineClosure.negative t12691 l12691
def t12694 := AffineClosure.negative t12690 l12690
def l12694 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t12695 := AffineClosure.positive t12694 l12694
def t12696 := AffineClosure.negative t12694 l12694
def t12697 := AffineClosure.negative t12689 l12689
def l12697 : Linear 13 := ![-1,1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t12698 := AffineClosure.positive t12697 l12697
def t12699 := AffineClosure.negative t12697 l12697
def t12700 := AffineClosure.negative t12674 l12674
def l12700 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12701 := AffineClosure.positive t12700 l12700
def t12702 := AffineClosure.negative t12700 l12700
def t12703 := AffineClosure.negative t12673 l12673
def l12703 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,1,1]
def t12704 := AffineClosure.positive t12703 l12703
def l12704 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t12705 := AffineClosure.positive t12704 l12704
def l12705 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12706 := AffineClosure.positive t12705 l12705
def t12707 := AffineClosure.negative t12705 l12705
def l12707 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t12708 := AffineClosure.positive t12707 l12707
def t12709 := AffineClosure.negative t12707 l12707
def t12710 := AffineClosure.negative t12704 l12704
def l12710 : Linear 13 := ![-1,1,1,-1,1,1,-1,1,-1,-1,-1,1,1]
def t12711 := AffineClosure.positive t12710 l12710
def l12711 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t12712 := AffineClosure.positive t12711 l12711
def t12713 := AffineClosure.negative t12711 l12711
def t12714 := AffineClosure.negative t12710 l12710
def t12715 := AffineClosure.negative t12703 l12703
def l12715 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t12716 := AffineClosure.positive t12715 l12715
def l12716 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t12717 := AffineClosure.positive t12716 l12716
def t12718 := AffineClosure.negative t12716 l12716
def t12719 := AffineClosure.negative t12715 l12715
def t12720 := AffineClosure.negative t12650 l12650
def l12720 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t12721 := AffineClosure.positive t12720 l12720
def t12722 := AffineClosure.negative t12720 l12720
def t12723 := AffineClosure.negative t12649 l12649
def l12723 : Linear 13 := ![-1,1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t12724 := AffineClosure.positive t12723 l12723
def l12724 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12725 := AffineClosure.positive t12724 l12724
def l12725 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t12726 := AffineClosure.positive t12725 l12725
def l12726 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t12727 := AffineClosure.positive t12726 l12726
def t12728 := AffineClosure.negative t12726 l12726
def l12728 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t12729 := AffineClosure.positive t12728 l12728
def t12730 := AffineClosure.negative t12728 l12728
def t12731 := AffineClosure.negative t12725 l12725
def t12732 := AffineClosure.negative t12724 l12724
def l12732 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t12733 := AffineClosure.positive t12732 l12732
def t12734 := AffineClosure.negative t12732 l12732
def t12735 := AffineClosure.negative t12723 l12723
end W113Vega13.C00

namespace W113Vega13.C00.N12655
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12655
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12655.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3f467bea,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x7c40bb24,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x21a4bec2,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x29b11548,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x6abea3e0,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0xb685130a,0x1001010121001,[.raw 2 0x1f7777d 27 0x139020f380f360a340a320a30052e052d0f2c052b08200c1d1e17]⟩,⟨2,0x4edbb918,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012c020304]⟩,⟨2,0x5f81b26,0x1011010001211,[.raw 2 0x1d77f75 8 0x138020004012c02]⟩,⟨2,0x24182ff6,0x1011010001210,[.raw 2 0x1d77f77 8 0x13802012c020004]⟩,⟨2,0x244e02c8,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1a5431e6,0x110101020110,[.raw 2 0x35ddfd7 27 0xf380f360a340a320a30052e052d0f2c052b08200c1d1e17013902]⟩,⟨2,0x10b13d00,0x2001010100111,[.raw 2 0x3f777d5 6 0x13102012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12655.length) := [(0x60a33f12,0,45),(0x1cd9127dc,3,15),(0x6ab91b7c8,3,25),(0x75476c810,3,32),(0x57c64635c,3,36),(0x1698291e,3,44),(0xac04ebe46,3,46),(0x1a5eac6fc,3,50),(0x15d0057f4,3,54),(0xf324b00a,15,35),(0x1136cfde0,17,54),(0xc40ca098,18,45),(0x13792ad0,18,51),(0xb98274e,18,52),(0x57a57182,18,54),(0xc57d31cc,18,56),(0xbf2ccf8,22,45),(0x3e502600,22,54),(0x4161581e,22,56),(0x3927fbc6,23,51),(0x13270e9e,23,54),(0x1db1153b4,24,29),(0x392e7f640,24,35),(0x5479d1385,24,51),(0x5fe405dc,25,29),(0xc8708906,25,35),(0x7ce32804,25,50),(0x5084f904,25,54),(0x1413a8dd0,26,29),(0x2f35d674,26,46),(0x2c6955b5f,26,51),(0x10e410172,26,54),(0x1e0f0fa1e,26,56),(0x9f234bce,28,54),(0xd218d62a,28,56),(0x669f1e8c,29,29),(0xcf9a8714,29,30),(0x238fb0810,29,32),(0xd8b158,29,39),(0x45ae0ca0,29,44),(0x3c237afbc,29,47),(0x3317e7b4,29,50),(0x30641ebba,30,35),(0x15be22d2,30,50),(0x1b5c54444,30,51),(0x1359eeea,31,48),(0x1f04d9328,32,35),(0x2299d30c0,32,50),(0x23132446f,32,51),(0x445bbbcc,32,54),(0x16ca52c48,33,35),(0x9b09a6af,33,51),(0x6b354416,33,54),(0x3665592a,35,38),(0x4d15ce4b,35,41),(0x3bab1c714,35,44),(0xf69e5f1f,35,48),(0x49778b784,35,52),(0x240cb7e2d,35,56),(0x12f31e4a,39,56),(0x21ba7eb4,40,51),(0xa5eb4f1,40,57),(0x2d2e95532,43,44),(0xf92e1315,43,52),(0xec49a984,43,57),(0x17c9b94ca,44,46),(0x1f23e3bc4,44,47),(0xedb56fb,45,47),(0x25092217c,45,55),(0x13bd88989,46,48),(0x13f18689e,46,50),(0xbe2ac704,46,52),(0x288bf8521,47,52),(0x12d493df0,48,48),(0x620600a6,49,56),(0xce6c4d36,50,50),(0x2b4fbcc76,50,54),(0x2d559b203,51,57),(0x1ea3070a,56,57),(0x51e9067bc,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t12655 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12655

namespace W113Vega13.C00.N12656
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12656
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12656.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x8622fa787d68444e2,0x1001010111200,[.raw 2 0x1f7757f 8 0x135020139020004]⟩,⟨2,0x39d495e5d03ba4260e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xf11c9e51e2c496614,0x110101000120,[.raw 2 0x35ddfdf 10 0x1390201340222020306]⟩,⟨2,0x5cd4f321d31293f2e,0x110101000210,[.raw 2 0x35ddff7 8 0x139020135020004]⟩,⟨2,0xad212581636a8412e,0x110101001120,[.raw 2 0x35ddf5f 10 0x1390203040134022204]⟩,⟨2,0xe613e1108e1d08a0a,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x1f4dec4136aac2ee20,0x1001010110021,[.raw 2 0x1f775fd 10 0x1340222040139020304]⟩,⟨2,0x9bd3e3d52b648da66,0x1001010111021,[.raw 2 0x1f7757d 10 0x1340222020306013902]⟩,⟨2,0x9f460f2542abe43fa,0x1001010111201,[.raw 2 0x1f7757d 8 0x135020004013902]⟩,⟨2,0x2c5521f57dd391433e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x173f18b2762bdceb0,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x2a1cea13a25975fa8,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x1330205363c230420021e101d041c041a021602150213040d2d17]⟩,⟨2,0x48bdf5c65d87a1fbc,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012c020304]⟩,⟨2,0xf750b72420319c370,0x1011010001210,[.raw 2 0x1d77f77 8 0x13802012c020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12656.length) := [(0x4cc67cd651c829f4c,0,31),(0x348941b33949474bc4,3,14),(0xb746c7a34c982e420,3,16),(0xca984997d9c7a90688,3,32),(0x636a8bb366b21e0228,3,33),(0x6eacd9af78be07d86,3,39),(0x11c9c57138b3c09c92,3,40),(0x11b3ae5853f250f058e,3,46),(0x1763564e217b286bd8,9,27),(0x1e20b04c6013950ac,9,39),(0x83e30e8683f8182a54,11,14),(0x24877c01c33a05c400,11,22),(0xe40fcc9f04a89ba9d0,13,35),(0x2d09037a66421994,14,31),(0x5fa8cf9b1cda958d54,15,47),(0x45954296fb1598f70,15,48),(0xf675b8b225d186c94,15,51),(0x32029bef2eea8e820,17,29),(0x2d4eba2689f00005a6,17,54),(0x77154378bc4b77bd2,17,56),(0x360dc4cc6fec6fe2d6,18,45),(0x1a26106b3ac526a99c,22,45),(0x669a13786ffa25bea0,24,29),(0x4efbde9f4254f86074,24,34),(0xcac66ccc0b89499e68,24,35),(0x82844fd87052c20d8e,24,47),(0x6d984cf00121e66328,24,51),(0x520b2a441c992c4dbe,24,56),(0x2e7e3164ec57b9d60,25,25),(0xb73feac0cb05485d0,25,35),(0x7d920d88d0b8bc956,25,53),(0x12778201cac2e65d8a,25,56),(0xcf9fdc2b491d751678,26,35),(0x4fd706f02da487f312,26,47),(0x11d272fe9bfa917d78,26,54),(0x845085a2c7a2dcc8c,26,56),(0x43d216658d6d538824,27,56),(0x3a181a68d198888180,28,29),(0xbf27495c924640f08,29,29),(0x26b32ef051b2dde9b4,29,32),(0x81046f3c9c065d41ec,29,44),(0x544a5a287039772714,30,35),(0x30eff28d34b628606e,30,51),(0xf71cd7c94b99d4162,31,45),(0x6af28f646b96225396,31,51),(0x3083ab0d229b2a5984,31,55),(0x6866752fecb2c9fb54,32,34),(0xfd51e78d91addb68,32,40),(0x21415c6b7ff11de764,32,51),(0x2360f8d2c8cf9e8954,33,35),(0x83366a21709f8723a,33,46),(0x189c4b1206932f52a0,33,47),(0x2947d46bdc7a6ca6ee,33,54),(0x477af3b8a98acc426c,34,48),(0x19960c3635a86905a4,35,38),(0x21b16905990250e3de,35,41),(0x104cdf2d8a824533ec,38,51),(0x588e2aace57ae606,39,44),(0x21d3b1a0cfb41b9aa,40,44),(0x7ee44f6c987061981,40,45),(0x56626a2e31a6f2b47,40,50),(0x4488541143b258020,40,52),(0xa42ce524f9adfff41,40,53),(0x19ff79911300bc152,42,51),(0xf35185ef7500c0c5d,43,53),(0x15847f1e55c22e06464,44,51),(0x56ebf568409ab567df,45,48),(0x268ff38a1bfae3f446,45,55),(0xfddeb11a48e3c251d,46,46),(0x2158d186ad1d350425,46,52),(0x69b56abadc5c88b24c,47,52),(0x643f6324129e2f95a,48,50),(0xcffb7f64386bc8c4b,50,54),(0x13c9f6fff5e028f98d,51,51),(0xc68eeeffe94b774d7b,53,54),(0x62f92bc6075e7e6abd,53,56),(0x1ed6d887db11698bfa,54,55),(0x7c6ebbd51c164a51b5,57,57)]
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
theorem conclusion : AffineWireTree.Solves t12656 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12656

namespace W113Vega13.C00.N12657
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12657
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12657.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x30c31,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x1f604,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x4bb91,0x1001010121100,[.raw 2 0x1f7775f 23 0x135020538053605320a300a2e052d0a23081d02191413]⟩,⟨2,45867,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012c020304]⟩,⟨2,57589,0x1011010001211,[.raw 2 0x1d77f75 8 0x137020304012c02]⟩,⟨2,0x1d7a1,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,71086,0x1011010000112,[.raw 2 0x1d77fd7 8 0x137020138020304]⟩,⟨2,38621,0x110101020011,[.raw 2 0x35ddff5 23 0x538053605320a300a2e052d0a23081d02191413013502]⟩,⟨2,11583,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,16111,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12657.length) := [(5568,0,0),(11121,0,1),(11210,0,2),(11683,0,3),(12697,0,4),(10459,0,5),(12321,0,6),(13289,0,7),(10421,0,8),(12650,0,9),(10961,0,10),(11037,0,11),(13154,0,12),(0x1f865,0,54),(5830,1,1),(11963,1,2),(11650,1,3),(11496,1,4),(11684,1,5),(12276,1,6),(11574,1,7),(11694,1,8),(11673,1,9),(11954,1,10),(11816,1,11),(11521,1,12),(5397,2,2),(11672,2,3),(12489,2,4),(12544,2,5),(11508,2,6),(11217,2,7),(12601,2,8),(11818,2,9),(10613,2,10),(12371,2,11),(11184,2,12),(0x8607b,2,54),(5840,3,3),(11693,3,4),(11679,3,5),(11701,3,6),(11674,3,7),(11683,3,8),(11674,3,9),(11691,3,10),(11693,3,11),(11671,3,12),(0x1006d4,3,13),(0xc2c11,3,15),(0x95b22,3,19),(0xda690,3,21),(0xaa59e,3,29),(0x10dd6d,3,33),(0x668856,3,36),(0x1eaec0,3,46),(0x2ee7c,3,47),(0x28dd8,3,50),(0x9d35c,3,55),(5484,4,4),(10666,4,5),(11722,4,6),(12148,4,7),(10634,4,8),(11459,4,9),(12546,4,10),(10746,4,11),(12507,4,12),(5741,5,5),(12730,5,6),(12184,5,7),(11501,5,8),(12687,5,9),(12657,5,10),(11485,5,11),(11158,5,12),(5565,6,6),(10266,6,7),(12715,6,8),(10673,6,9),(11245,6,10),(12151,6,11),(11111,6,12),(57331,6,54),(5178,7,7),(12240,7,8),(9703,7,9),(11724,7,10),(12360,7,11),(11529,7,12),(0x146a42,7,47),(5739,8,8),(12693,8,9),(12642,8,10),(11472,8,11),(11206,8,12),(4760,9,9),(12423,9,10),(12743,9,11),(10684,9,12),(0xce6a8,9,43),(0x181542,9,52),(5216,10,10),(12444,10,11),(11041,10,12),(5672,11,11),(11319,11,12),(6372,12,12),(0x243e2,13,35),(37072,14,51),(0x2b64a,14,54),(0x127bcf,15,35),(0x38a2b,15,51),(0x25264,17,35),(0x3becd,17,51),(0x5bca7,17,54),(0xd43e3,19,35),(0xc3e0b,20,35),(0x1be91,20,51),(36194,22,48),(0x7689b,23,35),(0x4bde3,24,35),(0x1a3dd8,24,51),(0x3fb8b,25,34),(87461,25,46),(6405,27,35),(0xa84ca,29,29),(0x1c550,29,32),(0xda216,29,34),(0x286ed,29,35),(0x40be3,29,46),(86376,29,48),(0x16835e,29,50),(0x92110,29,51),(0x783a1,31,35),(0x8d4ec,32,51),(0xe9353,33,35),(0x117fce,33,51),(0x58609,34,48),(0x22dd3,34,51),(0x89841,34,52),(0x82a4c,34,56),(0x1b06e,35,48),(5708,39,44),(15398,39,45),(28860,39,48),(26255,39,52),(28932,39,56),(18974,40,53),(0xe25df,43,44),(0xb4a5e,43,45),(0xa59b0,43,49),(0x1fdf4,43,56),(0x38253,44,46),(0x20a05,46,50),(0xeb93b,47,52),(48861,47,56),(0x45aff,48,50),(0x31155,50,54),(0x8976e,50,56),(0x80c1e,51,54),(0xd9e73,51,55),(0x3dd4c,53,54),(0x844ed,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(36,![3,17,29,0,-12,-4,40,-38,-4,-36,5,-21,13]),(18607,![0,0,2,0,-2,-3,2,4,-3,4,1,-3,2]),(283,![3,-3,-18,0,20,30,-20,-38,30,-40,-10,34,-20]),(216,![40,-3,-13,0,25,-18,-24,5,-18,-25,-12,-16,31]),(870,![33,4,24,0,-23,-3,-7,-28,-3,-40,29,-8,0]),(1423,![23,-1,5,0,-40,3,-16,23,3,38,11,4,-14]),(758,![30,-6,-3,0,8,-31,0,22,-31,3,-13,-26,40]),(15,![36,17,-26,0,17,19,-40,-12,19,-4,-31,2,-2])]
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
theorem conclusion : AffineWireTree.Solves t12657 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12657

namespace W113Vega13.C00.N12658
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12658
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12658.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x18cc6b02bf606c0e64ba,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x12cccc07a2d3ceb74368,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x73bcfd7f391a81ca890,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013702]⟩,⟨2,0x1d7030a391c95b727aa,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x9b2a44c960b799129ca,0x1011010200111,[.raw 2 0x1d77fd5 21 0x53505320530052b1e22021d0415040e1411013702]⟩,⟨2,0x4033923a65693cfde8e,0x1001010200111,[.raw 2 0x1f77fd5 8 0x131020137020a04]⟩,⟨2,0x9cd5637ebc80da7dcae,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x1d92b189b5302b0204,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1370132012b020908012d02]⟩,⟨2,0xebc9fad81108d071e1c,0x110101211000,[.raw 2 0x35ddd7f 8 0x137020a04013102]⟩,⟨2,0x37947cc0bc7b005908e,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12658.length) := [(0x2fa329d36c097e7c2fe,2,39),(0x49264360620c84e57454,3,13),(0xa411c9f58783d4c86b8,3,16),(0x2a3402cd46dbfbd18bd8,3,18),(0x10cc1a2ce74dfdeef72c,3,22),(0x43810841c5d453e59240,3,26),(0x32fa44d76c60e6bd22a,3,40),(0x20843dd6826af4fcf6f8,9,29),(0xadb52a388ec0634f7ae,9,39),(0xa36c6426d29ce49169c,13,47),(0xd205b3e8759c8deaff6,14,54),(0x8e8459fc00a06bd6d38,15,48),(0x1856cb3818def01db3e8,15,55),(0x6a2b097093b84725218,16,35),(0x96698f0ac916e218164,17,29),(0x1755e0ca985a633242e,17,54),(0x157e156b3848f38d024c,17,55),(0x1a005c8bdb3a4c3937da,20,48),(0x2b139cd7992a8fcae63e,20,50),(0x60c13eea682a70909cc,20,53),(0x3c661c9341312f9850,21,29),(0x52429b58eaf49368488,22,29),(0x56a6357f5e91860a884,22,33),(0x164aee352c95b48fff2,22,48),(0x2293f859cbc5b69176c,23,54),(0x23234662080646434f4,24,24),(0x2d04e4c4c867f9070b0c,24,48),(0x1160cd35024171a3a11e,24,52),(0xe4d9809bdbecc044a2,24,53),(0x3f3182330fdb12398e42,24,55),(0xd9e7db17e7aca32f2d0,25,29),(0xb06385fda9bac8e238c,25,50),(0xfa18f96d643fd5e3d70,25,52),(0xdc4cd1fbbb9884832,25,54),(0x1afcb0b9456848ac5a72,26,47),(0x131926771471ce625d4,26,48),(0x295eb10c6dcc0f5d7530,26,54),(0xdf8e310c8dcfefe6e3a,26,55),(0x11344390f14ae7fe5ea6,27,48),(0x212d7d0a9911ea361346,28,48),(0x6793f05caa0e8c6e82e,28,55),(0x8bea87c9cc31103a95c,29,29),(0x11c58ebfaa58765f76ea,29,47),(0x2d1c9b41943327660d4,29,49),(0x6272fe915e5cc411046a,29,55),(0x301329f1eba66e97bcec,31,35),(0x90f79df841a623e46f4,31,54),(0xfce9eec861ff87256,32,39),(0x27f65207ce88747f2b12,32,55),(0x1438058f377f6885a0c,33,34),(0x24bce65e978c74f8e9a4,33,48),(0x149ed408450ff40f294e,33,54),(0x226e09f70a66cfbd1e2,34,40),(0x1e7f8f818365612ca42c,34,52),(0x25e852258e8706b05b4,35,39),(0x3385fa3c1c308db90f6,35,40),(0x6a053f34533e251bc24,35,41),(0x39b087b53263cf6e404,35,42),(0x4826ba7d04321113a3c4,35,46),(0x3199ce0db35125c641e,38,55),(0x23686adaed55b8e6e,39,39),(0x3d321dd26a04a339e5b,39,45),(0xc4e01efb73d7772cce,40,46),(0x24a8153fe1176770617,40,53),(0x2f264c22ffda2254ffe,41,48),(0x1810e4f71c5bd93674e,42,48),(0x126599e42feb1e1b43a9,43,44),(0x74bf1886e61ae8aa38ab,43,45),(0x929e7fedafb90c9c4456,43,53),(0x1de0e5da84aba38472bc,44,50),(0x627316b5e1da1035a3fe,44,51),(0x49ef148a07b39d56de4,44,55),(0x71219f5a602a53a73c52,45,46),(0x3e6e2f0402d6390e7472,46,46),(0x2e8198773b2d4947ca45,46,53),(0x8379dd69ce5ad5649c7,46,54),(0x382135cf5dee7fa7c199,47,52),(0x506c4f50712a9f51cc27,47,53),(0x92271173b71b0b67473,48,48),(0x260e91b32244c3ae6426,51,53),(0x124a94697ecb1479d877,52,54),(0x7c4ccd171b8c650b4f54,53,54)]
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
theorem conclusion : AffineWireTree.Solves t12658 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12658

namespace W113Vega13.C00.N12665
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12665
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12665.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xe43ba31d8ac750a34,0x1000100121100,[.raw 2 0x1fdf75f 27 0x1320255395537553601c32d012801260a1e361d141a0a0d01dc15]⟩,⟨2,0x3957cb8b9b15cbc8b4,0x1001010201110,[.raw 2 0x1f77f57 21 0x13a02053c0f330532052e0a2d1423081d021c0a11]⟩,⟨2,0x320325bb7cb1fc994,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0xd5ca92ec1f0c8bfec,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x28063737599e7f0214,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x2afe34a32df909f84,0x110101210001,[.raw 2 0x35dddfd 21 0x53c0f330532052e0a2d1423081d021c0a11013a02]⟩,⟨2,0xc56786f9952b15ba,0x1101020111000,[.raw 2 0x177f57f 10 0x139020130012c012b06]⟩,⟨2,0x235e305cb3e10ab740,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x309986a0a3f1799a4,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x3a98f838df6559406,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0xff3ac5cc9672c29d0,0x1001120110000,[.raw 2 0x1f5f5ff 23 0x53c0539053805371433052b0220081d0f11012d020304]⟩,⟨2,0x8db064f73c559ecd8,0x1001010120010,[.raw 2 0x1f777f7 12 0x1370201360132012d020b08]⟩,⟨2,0x3195aeaa66c183296,0x2001010100111,[.raw 2 0x3f777d5 6 0x13102012e02]⟩,⟨2,0x1d85bffa287d50330,0x110101021101,[.raw 2 0x35ddf5d 12 0x1360132012d020b08013702]⟩,⟨2,0x1188249674845157c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13b02012c020304]⟩,⟨2,0x1a7111b2207b5a9ac,0x1011010001211,[.raw 2 0x1d77f75 8 0x13b020304012c02]⟩,⟨2,0x2a1bc68e2e84eaab8,0x1101010121000,[.raw 2 0x177777f 25 0x13902013a0137023607320230052d022c032b0223021d0515]⟩,⟨2,0x21afe556d11294a9c,0x111011200011,[.raw 2 0x3575ff5 19 0x5390a33052b1e23021f061d021b0a0f013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12665.length) := [(0x3d9b0bfb0fee822264,3,13),(0xd049ae3a656dcd93a,13,57),(0xcf7499c01eb5064d44,14,35),(0x3837360a536c212e78,14,45),(0x49fa0c2a969036b590,14,46),(0x26aad239b3fe734a8,15,35),(0x2956e25cc3e95ed1e,15,51),(0x2ab65214189f5699c,17,46),(0x7b2eff067059936ba,17,51),(0x2e99fa3e1267d6bb34,18,35),(0x21a419c43c8cde2530,18,45),(0x340bbca76b7106c3b0,18,50),(0xfde4c6a5d49153894,19,58),(0x4bd51f28bc7f06a488,22,45),(0x3db05a2dfe9d76ca2,22,48),(0x45791f9c82c7d7af90,22,50),(0x4c0ca4a8d106cc9038,24,29),(0x3cd216384d8c7ab138,24,34),(0x84b5b1f89e499fe184,24,35),(0x1274c9f63c093c9ef20,24,36),(0x6ad12898dfcd53479c,24,51),(0x101e3c70799b01495c,25,50),(0x7b60b45bfd3aed944,25,59),(0x245acf54bebe5e284,25,60),(0x15f06ba2a5c43c02c0,26,34),(0x37e305726136ba7e6,26,47),(0x3704c9ea4d883038b8,26,51),(0x24ba50ba0c2a35dc8c,28,34),(0x9f1c85dd22908b5c,28,44),(0xcd966f94038ae1d34,28,50),(0x616be6330e549c362,28,51),(0x929c303b2554680b0,28,60),(0x3f19edba85f45cf344,29,29),(0x5512b508ee966c7680,29,32),(0x15ff8b9191f7f4a1c,29,39),(0x1500e2f2da4d9c2ce2,29,44),(0x1c87e08423b8e59cc0,29,54),(0x9c31674a26c155066,29,55),(0x3f4a3023f18a677d8a,29,56),(0xaa78b117c11a79c4e,30,50),(0x330794b5affa31b968,31,51),(0x9328c8e0b646ccf8,31,57),(0x20196fcddc3b431a14,32,47),(0x9aa6b9e580315de958,32,51),(0x814ecc7fbf7203f18,32,54),(0x14015682f6e1c721898,33,35),(0x55a20095d5b99e873a,33,46),(0x795ec57a0e716aadaa,33,51),(0x1822313225c7dc16a0,34,47),(0x26e69f6d2216d11bbc,35,38),(0x1aad079a227325bd9a,35,40),(0xa4e0c91c57a8c6a3c,35,42),(0x13cc21f651d39e5562,38,51),(0x3ec4d8b3fd4e2448,39,48),(0x230d376be98d06e3d,40,50),(0x8de224235171513ce,40,54),(0x2f1442d54021993cf,40,57),(0x705e1110d8527fae1,40,60),(0x3cbfe9ae96bfd96dd,41,54),(0x329146b668caed806,41,57),(0xf4c1a3cb7bd8e415,41,60),(0x5f82f5bc4e41488c,42,48),(0x2b531fd6a90d1fe886,45,46),(0x114667774625f7db03,46,46),(0xe3c2f24965e976ccd5,46,53),(0x22bca284baa415d708,46,57),(0x26ebf8b513a7497c91,49,49),(0x9a38e172fc89a8f95,52,52),(0xadb801a43ca035e7e,52,55),(0x54fa62d352f79978b4,52,58),(0x1d4188b9523409f804,55,55),(0x2e6cc87cf52092a211,55,56),(0x19ba394eda452b67e75,55,58),(0x7ab33e3783a694a89f,58,59)]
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
theorem conclusion : AffineWireTree.Solves t12665 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12665

namespace W113Vega13.C00.N12666
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12666
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12666.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x710e1ef9a28db8986aa,0x1000100121100,[.raw 2 0x1fdf75f 27 0x1320255395537553601c32d012801260a1e361d141a0a0d01dc15]⟩,⟨2,0x16789e7d59d3a6b84184,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x3bf423f2936991cfcf6,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x9a3d15e27c5ef328372,0x1001010110021,[.raw 2 0x1f775fd 8 0x134022204013c02]⟩,⟨2,0xa5499cf342d3085c630,0x1001010110201,[.raw 2 0x1f775fd 8 0x138020004013c02]⟩,⟨2,0x13fd526b611962600190,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x1ab4f3c8126996f6f98,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013c0138012f06]⟩,⟨2,0x49b10b2e20b4388579e,0x110101001210,[.raw 2 0x35ddf77 8 0x13c020138020004]⟩,⟨2,0x7ce45873f5f1f46205c,0x110101001120,[.raw 2 0x35ddf5f 8 0x13c020134022204]⟩,⟨2,0x51aba46941ff14f8774,0x2001010100111,[.raw 2 0x3f777d5 6 0x13102012e02]⟩,⟨2,0x3417eff349c733773ae,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13302012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x16bb42ccc170db23a36,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x885fa05af8533721fe4,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13b02012c020304]⟩,⟨2,0x11e03051283b4b5a066,0x1000010120110,[.raw 2 0x1ff77d7 12 0x1370132012d060136020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12666.length) := [(0x42d26a6e10aaa592ac4,3,14),(0x3d192ee9ae070ffdbfa0,13,35),(0x1304e6c54524734bc6c0,13,57),(0x6f5ae57cbb44a352d40,14,14),(0x3101188604ae84661e8,14,18),(0x3d9de18314175d34b5c,14,45),(0x9d9b0a54425568f7f0c,14,57),(0x364361240f275881500,15,35),(0x46ad7e096cb5c71ca42,16,54),(0x3da85b96c7b5c9261f0,17,60),(0xa206799fe0ba8e1c48,18,33),(0x6b28a61996a321d8258,18,45),(0x8048a7e33250c4b522,18,46),(0x226b4c7b676e9d76796,18,50),(0x4ea5628c367c5b48dd2,18,53),(0x8e51d9a40539c759c40,18,57),(0xb3c5ccb99d6ad459d58,19,50),(0x8e51d9a40539c759c40,21,57),(0x763ba21d49a1ad66670,22,45),(0x1302c744205cfdf2e450,23,51),(0x14641b13128d6b5e111c,24,29),(0x593820d6f18411aff824,24,34),(0x2683e0775c7804801508,24,51),(0x3e8f382d55660c622f00,26,34),(0x1df6b6152d84f3091e30,26,35),(0xacab03cc99c9f36bc36,26,43),(0xb5e38b09615ae2a36ac,26,46),(0x11beb0e5f3f616c26e4e,26,47),(0x104473d31fdd977943a4,26,57),(0x121b51f7bb63fc3302f6,26,59),(0x112871dd8ce5ca094e6c,28,29),(0x1230a862af90d31c302a,28,48),(0xa6383ff6fa0e2a69b24,29,29),(0xe9b984ed79c04fcd724,29,32),(0x20905b8be97b2b0e0fb0,29,44),(0x237f8d5104f9989a0a2a,29,54),(0xb5e1a7f49e083b3514,30,51),(0xfb8abbb569c23f6a2a8,30,60),(0x1dc36035b0ef848a9f6c,31,51),(0x16be08a8e837eed41d56,31,59),(0x28c4ca1f0c7feb1eaeee,32,51),(0x1c6acc78eee5ec98cc9e,32,60),(0x3630e8235f738086c46c,33,35),(0x19e3fc9272a18ac78e10,33,46),(0x1984c6f3a1d26557c3da,33,47),(0x26cf2e0efa1b1f8ed796,33,51),(0x16a9f0b81052136c8020,33,57),(0x12821b3c523700892ec8,35,38),(0x11f4fdae716f7d55ae0e,35,41),(0x11e96f63eafc517512d,38,47),(0x94efc96b827a174153d,38,51),(0x7842cb76ef9b73e950,38,57),(0xeca9a1cf875fcad877,39,44),(0x48b8c3840e3ab12166,39,50),(0x23d0699ba00cd30919,39,52),(0x11903c72cd1df2dc219,39,57),(0x15d7176716706e5f324,39,58),(0x17a653eda3d0f77636b,39,60),(0x10b7a967a0e7bd9f582,40,50),(0x19fc11ee7862fba5607,40,54),(0x31c9b7ff859681d1c5c,40,57),(0x415b9103805bf0c1cb,41,51),(0x24f094f781c9019d7a5,41,54),(0xc7202c93b93599f845,42,48),(0x4b80d43070ed7df376,42,50),(0x2147e5b319cd6e428045,43,52),(0x4135fcfc584844d76dc4,43,53),(0x1c758410bd9f346bf41,44,46),(0x1c4675c002bd918f8d44,44,51),(0x475a0bede599557ee7e3,44,55),(0x11fa07a00136466a8b4c,45,46),(0x1bd7cf0dd1955335be95,45,59),(0x15f6b8d526e893513b4,46,52),(0x401fdcd9959c2d38b830,47,53),(0x365309ea86020ab66fe7,47,56),(0x328430194f8664a8aae,55,55),(0x10dfc5bd142a1f72cc9,55,56)]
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
theorem conclusion : AffineWireTree.Solves t12666 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12666

namespace W113Vega13.C00.N12667
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12667
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12667.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1caefbf8462fe60348,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x6349817f7b1318c7e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x9893d6360faed143c,0x100102111000,[.raw 2 0x37df57f 25 0x13b02053a0538053605320530052c0f2b02210215060e1915]⟩,⟨2,0x5c8667e2813e63cb2,0x100101211000,[.raw 2 0x37ddd7f 24 0x13b024b384b324b2d192b032a022932221e1d501601e113]⟩,⟨2,0x4bf943fe19beb6d36,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13b0132012b020908012d02]⟩,⟨2,0xeeee89abfceaff2e2,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x73aa054c0711ac8ba,0x1001010200111,[.raw 2 0x1f77fd5 21 0x131020f3b05390530052e0f2b14220820021d1911]⟩,⟨2,0x3749086ccd39ca44e,0x110101211000,[.raw 2 0x35ddd7f 21 0xf3b05390530052e0f2b14220820021d1911013102]⟩,⟨2,0x26bbc07b858a48d8a,0x1001020110100,[.raw 2 0x1f7f5df 12 0x13802013b0130012b020b08]⟩,⟨2,0x36f6d4f49c46a3b8a,0x100201111000,[.raw 2 0x37fd57f 25 0x13b020a380f3305320a30052f052b0a1d02160210060e1415]⟩,⟨2,0x605a59a18ddc3e0c8,0x1001010120010,[.raw 2 0x1f777f7 12 0x1370201360132012d020b08]⟩,⟨2,0x5c280ece182f9560a,0x1011210000111,[.raw 2 0x1d77fd5 25 0xa380f3305320a30052f052b0a1d02160210060e1415013b02]⟩,⟨2,0x45a57e5fdd25a8122,0x111021010011,[.raw 2 0x357ddf5 27 0x55395537553601c32d012801260a1e361d141a0a0d01dc15013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12667.length) := [(0x2e26333d02aa52c044,3,16),(0x83b9bcbd44cd74788,3,18),(0x11fbb06dab3884b2,13,45),(0x2c67f2a6a50db2996a,13,57),(0xba1cdb525d2a2b9ac,14,14),(0x132a166242dcceb6c8,14,43),(0x4940eac58f560fd00,14,45),(0x7abab29b7fc4f59ca,14,46),(0xf9b428bfef4235390,15,35),(0x9064332a5ab0fc596,15,59),(0x3b5aafa1928cd1350,16,26),(0x22e5aa2861a667a2e,16,53),(0xcd259efe04972afcc,16,54),(0xb2aef3569899d4f02,16,58),(0x8f33def65f86c68a8,19,50),(0xca59e7c7f33546026,19,58),(0x13ff15309a2c5c413e,20,48),(0x79a5ba5d63240e1f0,22,46),(0xa508f2d9cd3653efc,22,48),(0x6975e8c17d6e78bb6,22,57),(0x3d3931c7a7ad9aa514,24,34),(0x3ddb5439c6675e2e94,24,51),(0x13b7b6ac4a83b47084,24,59),(0xa48ffe7aabcc3d3bc,25,55),(0x31d8b66680b1dcece6,26,47),(0x6f8a2d625382dd6c6,26,48),(0x19021e578cbb2cdd4,26,51),(0x8dc4e4d7467e1608e,26,55),(0xcb790182b5753ba8a,26,58),(0x7bf24ea4a6a4c3dbe,27,48),(0x504a0833bc18c1f0c,27,51),(0x58158ade157ecbd58,27,58),(0xc6ddf4e17cd4fa272,27,59),(0xe765e4d5d9900d4b4,28,29),(0x2c8682ee2d62ea5b6,28,48),(0x129d958826598ea6a,28,50),(0xa07cb442b57f370ac,28,59),(0x4b09b61755a503558,29,29),(0xb9adc2aa61f23ea9c,29,32),(0x2f808b8afd14d8af18,29,44),(0x28912493049cd16eda,29,54),(0x15e07a7a477f006714,29,55),(0x24edf91d4ba8e94f36,29,58),(0x74a4563ecf89628ac,29,59),(0x1d2b85c6e2bf50bf4,31,48),(0x6d746cab111d87668,31,57),(0x1924a0644004ed7034,32,50),(0x285ce10e9e4d97d4ec,32,51),(0xe41c783b8a38272,32,59),(0xc57ca9d5fcb50bb48,33,46),(0x14775a6563cedde960,33,51),(0x47e64dfdce2926d9c,33,57),(0xcf1ad8f7ee9b6a424,33,58),(0x25adfe46c928a3fcc,35,38),(0x3d95a15bd11ec2ac0,35,39),(0x7dd70a233aae5c1cc,35,40),(0x5bac1ccc6ef1174fe,35,41),(0xbdb0d1eaec8973932,35,46),(0x4a1fce12c0db87dff,38,59),(0xbe5e28e9b4e2136c,39,50),(0x2f7c5028a100e0c2d,39,56),(0xb349d11821761670,39,58),(0x440b1d86996b8bf4,40,48),(0x2e59c0586c05945da,40,50),(0x279e075002d6796d5,40,54),(0x3e6586c2fc6d15b1e,41,48),(0x2e8852daebc986683,41,50),(0x4a9973c349b5e831,41,59),(0x210586ed681f8d4f2,42,48),(0x7694b70d13f43bdf,42,50),(0x2b7da69dd1015c72,42,56),(0x883bf9da0de2bb6ee8,43,56),(0xd0df91737b84c9742,46,46),(0x111a30fabaac9d2804,46,57),(0x387ce05deac581111,49,55),(0x3420496e4ac9b26040,51,56),(0x13118e3c09a501a417,52,52),(0x17081dd1043d164e1,55,56),(0xcfc529ba7129d1367,57,57)]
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
theorem conclusion : AffineWireTree.Solves t12667 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12667

namespace W113Vega13.C00.N12668
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12668
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12668.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x14405f3e25bca610f200,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0xce7717e38971f758816,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013a02]⟩,⟨2,0x1c42386599209a4fee6c,0x1001010100112,[.raw 2 0x1f777d7 8 0x13102013a020304]⟩,⟨2,0x189132d55f5be3e9d6a8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xc53fd982cde993d5a96,0x1001010120100,[.raw 2 0x1f777df 10 0x13802013a0203020106]⟩,⟨2,0xf88860843c640789054,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x508edba0c18939c6266,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x6e8fb001b87819d134,0x1001120110000,[.raw 2 0x1f5f5ff 27 0xa3a0f392d38283705366e330a2b012814232a1d5a15012d020304]⟩,⟨2,0x39292d898d23cd16b9c,0x110101021001,[.raw 2 0x35ddf7d 10 0x13a0203040138020104]⟩,⟨2,0x3e70851f312c9b0bac6,0x110101020001,[.raw 2 0x35ddffd 8 0x13a020135020104]⟩,⟨2,0x97b81d465a761cfdcbe,0x110101011002,[.raw 2 0x35ddd7f 8 0x13a020304013102]⟩,⟨2,0x22cb54c584097f036be,0x110101021101,[.raw 2 0x35ddf5d 12 0x1360132012d020b08013702]⟩,⟨2,0x207ee35e72a57cf5d64,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x124907ac6ea8b771390e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0xa992f8fa1bb799d18de,0x110101020011,[.raw 2 0x35ddff5 8 0x13a020104013502]⟩,⟨2,0x2b088190dcb4398a92,0x111011200011,[.raw 2 0x3575ff5 19 0x5390a33052b1e23021f061d021b0a0f013202]⟩,⟨2,0x1311cbb7b75d95eeb5e,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x22fdac576153fa8423c,0x110121000101,[.raw 2 0x35ddfdd 14 0x13a0133012d0209080137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12668.length) := [(0xfaca462fb47719cb414,1,17),(0x13b0006c9826b8e8f0b0,1,33),(0xeeed485777c12c6c552,2,39),(0x3028a038b41038f2bf24,3,13),(0x81764b58fe39723d4208,3,16),(0x2e01b2509ccd47417060,3,33),(0x878d5954db52df0729e,3,40),(0xa864cb4d9413a7ccc584,3,46),(0x275cd0fffa927e3ccde,9,39),(0x30ca778cabb96883dde,11,39),(0x16c01a7d4b4e5304acd0,14,14),(0x2b6e45074abc4ada688,14,16),(0xaebb14b1355dbb5cd040,14,35),(0x2bb9817a8ad5198b5f1a,14,45),(0xf6ec9dd1974a2cbdaf4,16,50),(0x1ad444ad722c893cc54,17,19),(0x12a00d37e238099f3038,17,35),(0x1c3d3f5a62e0bfddb198,17,51),(0x1565bacfcffe0cc130ec,17,55),(0x3aa7b439d1090f1fce30,18,35),(0x47532a642cde4780befe,18,53),(0xe243a55f43e08ac8f6c,18,55),(0x1c464ee4f7649691a04,18,57),(0x28bfaf1ebcd3c1c763ea,19,45),(0x235e035a2ddd2a327ac6,19,50),(0x1c464ee4f7649691a04,19,52),(0x250d7eeb73df5720c8fc,19,53),(0x53f56706d6a857675768,20,35),(0x186e017216277e33daf0,21,51),(0x1f90e4bc40c08e3440a0,23,35),(0x14ce739a201cdf483ce6,24,51),(0x468ae649b39842d7fcfa,24,55),(0x878e38d540341d63d9bc,26,35),(0x126a412e0c6f035d723e,26,50),(0x4e80d4fa768d63380274,26,51),(0x1941ba31bd31253834e8,26,55),(0x32e716b7233f922be3a,26,57),(0xb513a582f18c6c7ad434,27,51),(0x131b4e699a70c7f63818,27,55),(0x28170b844683a0d7ef40,28,29),(0x722e34a2a99100065b0,28,57),(0x256e854b7a579e4d847c,29,29),(0x3ed962154f74cb4a9dc,29,38),(0x57b9d2dfa24e1fad23c,29,39),(0x427a18cdae7c96730064,29,44),(0x28159e3e1fe445e6e444,29,54),(0x1679604d7876293647a,29,55),(0x7ad8efa0ad43292eeca,29,57),(0x15fdf8b50a3b58fd269a,31,50),(0x962d771ce644b953c,32,39),(0x8671048891545dc43ac,32,47),(0x91e332eebac13f5af58a,32,51),(0x701246d373a1ae62948,33,35),(0xd7d4befae7cc518beea,33,50),(0x137465d05ff8210e4e08,33,57),(0x13665600582ca751d96,34,39),(0x1a95eee879c2ceb4548c,35,38),(0x157809319b5d720a36,35,39),(0x15bbeba4e6cb95a65776,35,42),(0x13ff014c58a468491c52,38,51),(0xcfcdeb3b62ed48fecb,38,55),(0xadb9141d2af12b69a2,38,57),(0x3f8604779b05db4f953,39,45),(0x1c14d85a34dd688bbb8,39,53),(0xf2b992ddb945456e71,39,54),(0x348b74f8696c12086,39,56),(0x1179764e8f5468ff096,40,43),(0x25cbf6842f2ac89e32f,40,54),(0x3bf360776e5eefbb97c,40,57),(0x92f4ee8646dc1c4405c,44,49),(0x39f4305c3e6373d16a4e,46,46),(0x2ba82593f73979257150,46,52),(0x5132ceb3795e227cdee,46,57)]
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
theorem conclusion : AffineWireTree.Solves t12668 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12668

namespace W113Vega13.C00.N12670
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12670
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12670.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xcb96eaa,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0xb5b8db6,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xad2a323,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13a02012c0209020306]⟩,⟨2,0x4a95e29,0x1001010111200,[.raw 2 0x1f7757f 8 0x135020139020b04]⟩,⟨2,0xab27672,0x1000210100110,[.raw 2 0x1ff77d7 14 0x13901370133020b080136020b04]⟩,⟨2,0xd8d081,0x1000010120110,[.raw 2 0x1ff77d7 12 0x1370132012d060136020b04]⟩,⟨2,0x5e8675,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x3273228,0x110101000211,[.raw 2 0x35ddff5 8 0x139020b04013502]⟩,⟨2,0x112b04e,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x371d7b6,0x1001010110200,[.raw 2 0x1f775ff 10 0x138020139020b020306]⟩,⟨2,0x7444c0,0x2001010100111,[.raw 2 0x3f777d5 6 0x13102012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12670.length) := [(0x137e48,0,0),(0x26fc92,0,1),(0x26ffb6,0,2),(0x26ff24,0,3),(0x26fecb,0,4),(0x26febd,0,5),(0x27003a,0,6),(0x26feac,0,7),(0x26fece,0,8),(0x2701ef,0,9),(0x27027f,0,10),(0x26fae1,0,11),(0x26fd3e,0,12),(0x2e8a73f7,0,51),(0x137eb4,1,1),(0x270372,1,2),(0x26ff0b,1,3),(0x2702b5,1,4),(0x26fc89,1,5),(0x270104,1,6),(0x26fb10,1,7),(0x26fc7c,1,8),(0x26fea1,1,9),(0x26fd69,1,10),(0x24973001,1,11),(0x270314,1,12),(0x1381d7,2,2),(0x26ff17,2,3),(0x270159,2,4),(0x26fc1a,2,5),(0x26ffac,2,6),(0x26fcd8,2,7),(0x26fc09,2,8),(0x26f9ed,2,9),(0x26fa65,2,10),(0x27029b,2,11),(0x27047e,2,12),(0xde1e3480,2,35),(0x6845ded6,2,51),(0x137f89,3,3),(0x26ff40,3,4),(0x26ff1a,3,5),(0x26ff13,3,6),(0x26ff07,3,7),(0x26ff0a,3,8),(0x26ff08,3,9),(0x26ff08,3,10),(0x26ff16,3,11),(0x26ff19,3,12),(0x29f30dd0,3,15),(0x19fae5d6,3,17),(0x2024d899,3,20),(0x14f29663,3,22),(0xd45a1102,3,46),(0x1bf2e,3,47),(0x828a0e71,3,50),(0x20444897,3,53),(0x98b7287a,3,56),(0x1380a3,4,4),(0x26fdfa,4,5),(0x26fe4e,4,6),(0x26fbf3,4,7),(0x26fdf0,4,8),(0x26fab6,4,9),(0x26ff46,4,10),(0x26fc4c,4,11),(0x26ffed,4,12),(0x138096,5,5),(0x26fdfd,5,6),(0x270084,5,7),(0x270129,5,8),(0x2701f9,5,9),(0x270210,5,10),(0x26fd89,5,11),(0x26fb6b,5,12),(0x137fe9,6,6),(0x2700a2,6,7),(0x26fde9,6,8),(0x26fd18,6,9),(0x26fdf9,6,10),(0x270005,6,11),(0x270081,6,12),(0x1380d6,7,7),(0x270097,7,8),(0x27059f,7,9),(0x26ff09,7,10),(0x270173,7,11),(0x26fdfe,7,12),(0x13808a,8,8),(0x2701cf,8,9),(0x270205,8,10),(0x26fd86,8,11),(0x26fb77,8,12),(0x1380cb,9,9),(0x26feec,9,10),(0x2703f8,9,11),(0x26fc23,9,12),(0x137f00,10,10),(0x26ffc2,10,11),(0x26fe21,10,12),(0x138106,11,11),(0x26fec5,11,12),(0x61346c0,11,45),(0x20cc5883,11,49),(0x3dc7c075,11,55),(0x3f235ec1,11,57),(0x39b9f1ca,11,58),(0x138102,12,12),(0x2b9e6002,15,35),(0x4a39be0,16,55),(0x23e5547d,17,55),(0x123c5f28,18,35),(0x687fed,18,48),(0x1cdd3b9,19,35),(0x200c29b,22,55),(0x2904e076,23,35),(0x613c91,23,51),(0x1ff6454e,24,29),(0x9971bf2,24,35),(0x625cb4b8,24,51),(0x2e20a833,26,35),(0x14b138b5,26,51),(0x3f73519,26,55),(0x4f4cbeb7,27,35),(0x141735a,27,51),(0x151863c,29,34),(0x45f7fa01,29,44),(0x2f00d9c0,29,48),(0x44e14b41,29,53),(0x1232c0d4,29,54),(0x4c7fe25,29,55),(0xb8b3ca5,31,34),(0x23e8132d,31,51),(0x1531a5e4,32,51),(0x1eae4244,33,51),(0x1ef07dc,33,55),(0x1241a78,34,40),(0x16f5a35b,34,44),(0x21fe401,34,54),(0x4b43051,35,38),(0x1732df2f,35,44),(0x15b23929,35,52),(0x27484602,35,56),(0x34b4a76,39,44),(0x2bcbd09,39,45),(0x219fb9b,39,48),(0x10ac0fd,39,49),(0x498863fa,44,46),(0x219497a7,44,51),(0xa3afc4c,44,58),(0x2c9e26e2,45,47),(0x274c9218,45,50),(0x2b951af5,45,58),(0x1ddfd05d,46,49),(0x20bb195f,46,55),(0x31eec010,49,58),(0x2a3704e0,50,55),(0xaef3a60c,51,56),(0xc2eff90,51,57),(0x1c0a0a0e,52,58),(0x3f10a053,53,55),(0x4763febe,55,55),(0x2fc3b572,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x8f72de,![4,4,-1,0,0,0,1,-1,0,-4,-4,1,3]),(69430,![40,37,-9,0,-4,3,10,-8,3,-38,-40,14,29]),(0xf0880,![27,9,-18,0,16,3,-17,5,3,-40,-6,5,2]),(0x9fc07,![37,37,-15,0,-14,-2,14,11,-2,-40,-7,-27,8]),(0x1670cb,![8,-23,-23,0,40,17,-24,-33,17,-23,15,-30,-15]),(0x63d84,![1,28,32,0,24,-20,5,-28,-20,-40,-24,3,34]),(0x25cc87,![11,40,1,0,-30,-6,5,28,-6,-15,7,-10,-9])]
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
theorem conclusion : AffineWireTree.Solves t12670 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12670

namespace W113Vega13.C00.N12671
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12671
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12671.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1b3fe,0x1000100121100,[.raw 2 0x1fdf75f 12 0x1320201370136012d020b08]⟩,⟨2,0x47c3e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,30511,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x2076c,0x1001010111200,[.raw 2 0x1f7757f 8 0x135020139020b04]⟩,⟨2,0x3668c,0x1010010200111,[.raw 2 0x1df7fd5 12 0x132012d012b022208013a02]⟩,⟨2,4453,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a0132012b06012d02]⟩,⟨2,80149,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,98382,0x101101211000,[.raw 2 0x375dd7f 12 0x13a020132012d012b022208]⟩,⟨2,25109,0x1001010110200,[.raw 2 0x1f775ff 10 0x138020139020b020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12671.length) := [(11711,0,0),(24125,0,1),(24118,0,2),(23965,0,3),(23941,0,4),(24196,0,5),(24220,0,6),(23950,0,7),(24213,0,8),(24178,0,9),(24162,0,10),(23924,0,11),(23499,0,12),(32171,0,46),(25139,0,55),(11665,1,1),(23805,1,2),(24024,1,3),(24210,1,4),(23962,1,5),(23931,1,6),(24189,1,7),(23961,1,8),(24249,1,9),(24291,1,10),(23819,1,11),(24016,1,12),(11770,2,2),(24022,2,3),(24237,2,4),(24160,2,5),(24106,2,6),(24230,2,7),(24153,2,8),(23634,2,9),(23988,2,10),(24060,2,11),(23899,2,12),(12011,3,3),(24019,3,4),(24061,3,5),(24040,3,6),(24044,3,7),(24051,3,8),(24037,3,9),(24061,3,10),(24017,3,11),(23959,3,12),(0x14884e,3,13),(0x8b145,3,15),(0x5cb4f,3,26),(0x628e6c,3,45),(0x6681b,3,47),(0x1d4716,3,48),(0x54084,3,49),(0x2a6505,3,50),(0x153fea,3,56),(11949,4,4),(23993,4,5),(24051,4,6),(23949,4,7),(24028,4,8),(24131,4,9),(24043,4,10),(24069,4,11),(24048,4,12),(11966,5,5),(23912,5,6),(24012,5,7),(23916,5,8),(24173,5,9),(24061,5,10),(24001,5,11),(24236,5,12),(11973,6,6),(24006,6,7),(23931,6,8),(24168,6,9),(24040,6,10),(24024,6,11),(24223,6,12),(11960,7,7),(24011,7,8),(24168,7,9),(24008,7,10),(24016,7,11),(24047,7,12),(11962,8,8),(24162,8,9),(24054,8,10),(24014,8,11),(24221,8,12),(11700,9,9),(23804,9,10),(24250,9,11),(24013,9,12),(0x3edd6a,9,51),(11911,10,10),(24168,10,11),(24159,10,12),(11955,11,11),(23925,11,12),(0x257ad,11,50),(11742,12,12),(0x7c6a0,12,35),(93536,13,55),(0x108c1f,14,35),(0x6bf60,14,55),(0x5d163,15,35),(92683,15,55),(0x5185b,19,35),(16189,20,35),(0xe9d6a,22,35),(10339,22,52),(481,26,39),(0x3631d,26,43),(0x44ac2,26,46),(0x272d2,26,51),(0x7ef2d,26,55),(0x1974e,26,57),(10887,28,55),(0xfa249,29,35),(0x364fc,29,54),(0xc1eda,29,56),(13623,33,55),(0x10efa4,34,35),(0xdbe77,34,44),(0x375144,34,45),(0x657629,34,48),(0x79631,34,50),(0x8361b,34,52),(0x4aa95,34,54),(0x29fe27,34,55),(0x1f6997,35,46),(0x2abcb1,35,47),(0x15d2e5,35,50),(0x2a28b,35,55),(0x27387d,35,56),(51595,39,45),(0xbd1b6,43,45),(0xa07f2,43,48),(0x19c12,43,52),(0x60fd0,44,46),(0x2874f8,45,51),(0x163efb,45,57),(0x190f9,46,47),(0x19ea11,46,48),(0xf302c,46,50),(0x369e5,46,52),(0x120c47,47,48),(0x20d70,47,54),(0x5e646,48,51),(0x1aba25,48,57),(0x5b018,49,51),(0x49586,49,57),(0x1392af,50,50),(0x1233dc,50,55),(0x65598,50,58),(0x1a83de,51,53),(0x11d69a,51,56),(0x46f51,51,57),(0x1c85f3,51,58),(0x26a11,53,55),(0x117140,54,55),(0x3ac9e,54,58),(0x3b9c9,55,56),(0x5daea,56,57),(0x202bf,57,57),(0x117a5e,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1333,![27,6,-28,2,11,3,2,11,3,-40,-17,16,14]),(77757,![0,4,2,0,-1,0,0,-1,0,-1,-2,1,0]),(185,![5,-40,-19,-2,12,-2,-3,12,-2,5,15,-11,-5]),(1075,![35,-8,19,5,-4,-19,-18,-4,-19,18,-1,1,40])]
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
theorem conclusion : AffineWireTree.Solves t12671 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12671

namespace W113Vega13.C00.N12672
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12672.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1f2fb7d24c88ed77d0,0x1000100121100,[.raw 2 0x1fdf75f 12 0x1320201370136012d020b08]⟩,⟨2,0x4907b4481a352cf2e8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x40aca258f309a5438,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x1027b66d2e26a89f40,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0xe25260c27bd31a9fe,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x1564ff19cc5cc1b846,0x1001010110120,[.raw 2 0x1f775df 8 0x137020204013802]⟩,⟨2,0x17c39872a4fa7d519c,0x1001010112100,[.raw 2 0x1f775df 6 0x13502013802]⟩,⟨2,0xbfc7969893e93db36,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x1d8ca1a23344410f8,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x1e3d6a98ccbc3000fa,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x236b71bab4cd3802,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x2b423fbdc8946fa26,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩,⟨2,0x84f8f61953d4531e8,0x110101001021,[.raw 2 0x35ddf7d 8 0x138020137020204]⟩,⟨2,0x48de7b04f538bba36,0x111101021001,[.raw 2 0x355df7d 12 0x136020b0401370132012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12672.length) := [(0x18026208b2451d7384,9,39),(0x1d488f82ba1198d9f4,13,46),(0xa3926f9a657d77c8ec,13,56),(0x12d3b827d181995488,14,14),(0xc1454148b659f74540,14,35),(0x61f3f11e738e64f02,14,45),(0x1b790fb6d8f34afbec,15,35),(0x3430bf59bef7857b02,15,55),(0x39910ece781bf0acae,17,50),(0x1b790fb6d8f34afbec,19,35),(0x1ffb84ad1b80c732d6,21,56),(0xf270f05331069393e,23,54),(0x14dcf6685c102c2fe0,24,29),(0xdfdf362886e7946d1c,24,34),(0xd56f0fd2f7f9de5a8,24,51),(0x10a8e24993aa7b8a36,25,50),(0x11500d0dd8c1630680,25,56),(0x1e4e1e0a6620d2727c,26,34),(0x9153130902cc382050,26,35),(0x9e2c54f98920caaf4,26,46),(0x2276497091a9397a64,26,51),(0x43a87f51c0607e599a,26,56),(0x62bc90fa7f709b063c,27,51),(0x2053b3b833b1228458,27,56),(0xa94c1997593fa7ea6,28,55),(0x1bbbd813d046d6643c,29,29),(0x1061ee1233d896c0e4,29,31),(0x239f473408cf19998,29,32),(0xe601b945b69f04ca1c,29,44),(0xb4d574f172db5966c4,29,48),(0x58fed7b5036de27732,29,54),(0x47f64b6201d38d6286,29,55),(0x274d083ae95ec63e92,29,56),(0xb6cb7cbee9293ae668,31,35),(0x4bf729be442d839d10,32,51),(0x1286c517d4160535664,33,34),(0xde137cf2a00ce5b830,33,35),(0x1a0eaaf6410eb6a792,33,47),(0x601f313dec13b9cfce,33,51),(0xc812a8fb6e6f0c2fe4,33,56),(0x10585e45b4089f0d12,34,40),(0xe41f59c8003b9a4e0,35,38),(0x4e15f13db17305446,35,39),(0x273ec5f423683986a6,35,41),(0x152085a9dd62e61704,35,42),(0x3906a343c89863dd2,38,50),(0xdae56152d4755161c,38,56),(0x103901b0add2e39,39,39),(0x63888e7dcca971bd3,39,44),(0x853a610d234211da3,39,48),(0x1238c374a2355649b,39,49),(0x4c571a1ed2cda7926,39,50),(0x2e92685e5e45dc00e,39,53),(0x223573e485db1a588,39,56),(0x4ba842f5c70bb010f,40,53),(0x81bb4a0f3e62f5b1d,40,54),(0x1b3dfa4e7ccf8f6ea,40,55),(0x2362b73ddf6b0c408,41,56),(0x5a3fc810806e55375,42,53),(0x15d27b009ff556d57d3,43,45),(0xdac3f6907b694e442b,43,53),(0x45279108ec0ae335d,44,47),(0x14f8b9a1f23c6336e2,44,49),(0x18cd581883cb0ab8f47,44,51),(0x225753a48f301dbae7,44,54),(0x9a912ab9e8fdcdcc9b,45,47),(0x32b5ebdb355a78a55c,46,46),(0x6f9d445e9d1d1e04cd,46,53),(0x280f662578a2848874,47,48),(0x7a865bc7daebf5a632,47,53),(0xc9c408470a40cc3972,47,55),(0x2868cdf0064a1c78355,48,51),(0x4838f9318ed924ca02,48,54),(0xb53d8ffc29d555f789,53,55),(0xca539487e36820da1,54,54),(0xe5eba55be038bbaf71,54,55),(0xf4ff335dde8fa366a2,55,55)]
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
theorem conclusion : AffineWireTree.Solves t12672 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12672

namespace W113Vega13.C00.N12677
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12677
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12677.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1bc2e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x25e95,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x41c51,0x1020010000111,[.raw 2 0x1ff7fd5 21 0x13a0205380a33052e1e23081d02180a0914030a11]⟩,⟨2,35331,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x1b095,0x110101001102,[.raw 2 0x35ddf5f 8 0x137020134022204]⟩,⟨2,57022,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,11071,0x1020010001111,[.raw 2 0x1ff7f55 21 0x13a02030405380a33052e1e23081d02180a090a0f]⟩,⟨2,24442,0x110210001110,[.raw 2 0x35f7f57 10 0x13b02012f012c012b06]⟩,⟨2,0x18989,0x110120001110,[.raw 2 0x35dff57 12 0x13b0201380134012f022308]⟩,⟨2,50236,0x1001010110012,[.raw 2 0x1f775f7 8 0x134022204013702]⟩,⟨2,72025,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13a02012c0209020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12677.length) := [(291,0,0),(2731,0,1),(3447,0,2),(1768,0,3),(2181,0,4),(2182,0,5),(2418,0,6),(718,0,7),(2185,0,8),(2935,0,9),(1836,0,10),(1783,0,11),(2250,0,12),(696,1,1),(1115,1,2),(2050,1,3),(2622,1,4),(2285,1,5),(1305,1,6),(2808,1,7),(2241,1,8),(1144,1,9),(1983,1,10),(2642,1,11),(2010,1,12),(227,2,2),(2165,2,3),(2574,2,4),(2186,2,5),(1221,2,6),(3390,2,7),(2200,2,8),(792,2,9),(2092,2,10),(2727,2,11),(1918,2,12),(971,3,3),(2317,3,4),(2194,3,5),(1917,3,6),(1904,3,7),(2187,3,8),(2095,3,9),(1944,3,10),(2151,3,11),(2140,3,12),(0x24021,3,25),(77314,3,29),(0x3c8571,3,34),(76892,3,40),(0x165ae5,3,52),(0x2681d8,3,53),(0x1da4e0,3,54),(0x2e3f99,3,56),(535,4,4),(1673,4,5),(3075,4,6),(1861,4,7),(1716,4,8),(2814,4,9),(2407,4,10),(1458,4,11),(2027,4,12),(962,5,5),(2425,5,6),(2100,5,7),(1906,5,8),(2355,5,9),(2205,5,10),(1797,5,11),(2063,5,12),(508,6,6),(2574,6,7),(2390,6,8),(1063,6,9),(1786,6,10),(2747,6,11),(2010,6,12),(484,7,7),(2073,7,8),(3075,7,9),(1965,7,10),(1656,7,11),(2268,7,12),(963,8,8),(2328,8,9),(2199,8,10),(1815,8,11),(2040,8,12),(422,9,9),(1949,9,10),(2786,9,11),(1957,9,12),(0xc3e42,9,29),(12584,9,39),(969,10,10),(2241,10,11),(2073,10,12),(793,11,11),(2088,11,12),(0x687df,11,48),(0x1068a0,11,50),(0xb666b,11,58),(1060,12,12),(3325,14,59),(0xad8f8,17,59),(3963,18,54),(14499,18,59),(0x2e15f,19,35),(53514,21,59),(0x7997a,22,59),(0x4723e,23,35),(0x36bf7,25,29),(87736,26,29),(0xf9c11,26,35),(0x23068,26,46),(0x3648e,27,35),(77601,27,59),(33263,28,29),(0x4e6df,28,35),(25991,28,54),(0x22a16,28,59),(26036,29,31),(0x7ca07,29,35),(0x113427,29,44),(0x680b3,29,51),(0x26a32,29,53),(0x13d9c1,29,54),(0x140f1e,29,59),(0x7bea0,30,35),(0x33b34,30,59),(0x65aaf,31,59),(0x19d20,33,35),(0x202db3,34,48),(65595,35,38),(0x1c87b,35,41),(0x11fe77,35,44),(0xdbd50,35,52),(0x1ad2a0,35,54),(47696,39,44),(27007,39,49),(60692,39,53),(54614,39,55),(12697,39,59),(1469,40,48),(0x8b5aa,43,45),(0x89672,43,49),(0x81ac0,43,52),(0x3937c,43,58),(0x8eefa,44,46),(0x215ff4,44,51),(0x78af8,44,54),(0x13beec,46,48),(0x8d67a,46,52),(0x527c6,47,52),(0x41e17,47,54),(0x1ac5cf,48,51),(0x2d0f5,50,51),(0xbbb9d,50,53),(0x4346c,50,56),(0xe1172,51,52),(0xf732c,51,53),(0x114311,51,54),(0x47c96,51,58),(0x8e636,52,58),(0x7403e,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(279,![31,-27,-40,1,19,6,-27,31,6,-36,-2,20,-4]),(0x2327f,![2,2,0,1,-1,-1,0,-3,-1,-2,-1,3,4]),(53031,![4,1,-1,2,-4,-2,3,2,-2,1,2,-2,0]),(97,![40,6,-14,16,-39,-18,29,24,-18,8,18,-17,-5]),(5963,![1,-2,0,4,0,1,2,-4,1,1,1,3,-3])]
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
theorem conclusion : AffineWireTree.Solves t12677 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12677

namespace W113Vega13.C00.N12680
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12680
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12680.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x14879938,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13202013c0138013106]⟩,⟨2,0x1e8bf18,0x1000100121100,[.raw 2 0x1fdf75f 12 0x13202013c01380134022208]⟩,⟨2,0x40de219,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x13eee54,0x1000010121100,[.raw 2 0x1ff775f 22 0x13d02012a01290128012701261421461d141a01af11]⟩,⟨2,0xb45a3e0,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x41526b8,0x1020010000111,[.raw 2 0x1ff7fd5 21 0x13a020a3c05381433052e1e23081d02180a090a11]⟩,⟨2,0x30f0585,0x1020010001111,[.raw 2 0x1ff7f55 23 0x13c013a01330605380a33052e1e23081d02180a090a0f]⟩,⟨2,0x102543,0x110110200100,[.raw 2 0x35d7fdf 14 0x138022204013c013b0133020108]⟩,⟨2,0x5ac175,0x110101001102,[.raw 2 0x35ddf5f 8 0x137020134022204]⟩,⟨2,0x14c1cde,0x110112000110,[.raw 2 0x35d7fd7 12 0x138020104013c013b013306]⟩,⟨2,0x306237e,0x1001010120011,[.raw 2 0x1f777f5 12 0x134022204013c0138013206]⟩,⟨2,0x2b63207,0x1001020110011,[.raw 2 0x1f7f5f5 12 0x134022204013c0138013306]⟩,⟨2,0x25e73f3,0x1001010100211,[.raw 2 0x1f777f5 10 0x13102013c0138013206]⟩,⟨2,0xafd9e4,0x111021010011,[.raw 2 0x357ddf5 12 0x13c01380134022208013302]⟩,⟨2,0x23a011a,0x111101020011,[.raw 2 0x355dff5 22 0x12a01290128012701261421461d141a01af11013d02]⟩,⟨2,0xb82919,0x1001010201111,[.raw 2 0x1f77f55 21 0x13c0133013106013d01380333012e0623021d020d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12680.length) := [(0x72fa3,0,0),(0xe5686,0,1),(0xe52e0,0,2),(0xe566a,0,3),(0xe57cb,0,4),(0xe57a4,0,5),(0xe518d,0,6),(0xe569e,0,7),(0xe57c4,0,8),(0xe4eb0,0,9),(0xe5860,0,10),(0xe534a,0,11),(0xe5357,0,12),(0x72b23,1,1),(0xe560e,1,2),(0xe569e,1,3),(0xe5435,1,4),(0xe57fd,1,5),(0xe572d,1,6),(0xe5688,1,7),(0xe581d,1,8),(0x94104d9c,1,9),(0xe5814,1,10),(0xe564c,1,11),(0xe5415,1,12),(0x10987203,1,54),(0x2264302,1,59),(0x72bfb,2,2),(0xe5690,2,3),(0xe5411,2,4),(0xe5673,2,5),(0xe59d3,2,6),(0xe5678,2,7),(0xe568f,2,8),(0xe5a4e,2,9),(0xe5658,2,10),(0xe590a,2,11),(0xe5745,2,12),(0x72b58,3,3),(0xe567d,3,4),(0xe5682,3,5),(0xe56a1,3,6),(0xe5694,3,7),(0xe568a,3,8),(0xe56a0,3,9),(0xe568c,3,10),(0xe569c,3,11),(0xe56a1,3,12),(0x129a2a3c,3,44),(0x51ee5cf8,3,53),(0x24bc93ad,3,56),(0x72c83,4,4),(0xe5a77,4,5),(0xe5469,4,6),(0xe551f,4,7),(0xe5a7e,4,8),(0xe54f1,4,9),(0xe5787,4,10),(0xe557f,4,11),(0xe506e,4,12),(0xab58a494,4,35),(0x20b42e025,4,51),(0x729f9,5,5),(0xe54a9,5,6),(0xe57f2,5,7),(0xe53c9,5,8),(0xe5597,5,9),(0xe5447,5,10),(0xe5560,5,11),(0xe5aaa,5,12),(0x72ce2,6,6),(0xe5711,6,7),(0xe5492,6,8),(0xe5bc0,6,9),(0xe555f,6,10),(0xe58a3,6,11),(0xe5a29,6,12),(0x72ac6,7,7),(0xe57f2,7,8),(0xe55b2,7,9),(0xe5832,7,10),(0xe55f8,7,11),(0xe546b,7,12),(0x729d6,8,8),(0xe5566,8,9),(0xe5457,8,10),(0xe5556,8,11),(0xe5a9f,8,12),(0x72ed5,9,9),(0xe54f4,9,10),(0xe5878,9,11),(0xe59e9,9,12),(0x72ad2,10,10),(0xe55e6,10,11),(0xe59b3,10,12),(0x72c89,11,11),(0xe58eb,11,12),(0x1dcc60c1,11,58),(0x72869,12,12),(0x7497df0,13,51),(0x28fa3fc,14,51),(0x23d25b3e,15,35),(0xe98e1aa,15,51),(0xcfe4da9,15,60),(0x15397a93,16,35),(0x1b3f8c51,17,35),(0xb5bb5a3,17,60),(0xdab3562,19,60),(0xe4a3634,20,35),(0x124e54e2,20,60),(0x42e3754,23,60),(0x232d29c2,24,29),(0x3882ef9f,24,35),(0x4125d3fc,24,51),(0x7013cc6,25,34),(0x1d60db15,27,35),(0x36f32684,27,51),(0x595dfcd,27,60),(0x11c9a93e,28,60),(0x122e4efd,29,29),(0x1ec3dc6e,29,34),(0x2a00b9e7,29,44),(0x1398dbb7,29,48),(0x4b4a423,29,51),(0x11273747,29,54),(0x14be237b,29,60),(0x13fcaa94,29,61),(0x18cc6896,30,51),(0xd7f389,31,34),(0x11db8426,33,60),(0x22496c7d,34,44),(0x9d630d4,34,48),(0x1736771,34,56),(0x3863ee9,35,38),(0x13beb33,35,41),(0x2c8363a,35,49),(0xb33f0176,35,52),(0x385cea05,35,57),(0x5e7c6f,39,44),(0x18464f1,39,45),(0x12164d8,39,48),(0x1726398,39,49),(0xc73495,39,53),(0x1a9b47e,39,55),(0x2ecbeb,39,61),(0x2b58f33,41,60),(0xe90ffe0,44,46),(0x1dfd24f2,44,51),(0xae8b9c8,46,48),(0x493413a5,46,61),(0xac600e4,47,48),(0x6ec24227,47,61),(0x2152451,50,56),(0x30328afc,51,53),(0x123fcaf6,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x695115,![2,1,1,0,-1,0,0,-2,0,-1,-3,4,3]),(0x4f17b,![7,-13,-4,0,15,11,-16,-15,11,-40,13,14,-23]),(0x25257,![22,4,18,0,-9,-10,17,-31,-10,-40,-2,1,27]),(0xd54a1,![8,12,-16,0,40,-18,-13,20,-18,-1,-28,-17,32]),(0x1ce1bd,![32,4,-3,0,-40,-8,3,22,-8,23,-3,-4,13]),(0x8c22a,![40,13,0,0,-35,-9,-9,9,-9,-27,18,-6,4]),(258,![1,-28,25,0,-28,6,27,-40,6,-6,4,29,1]),(0xa6669,![5,-9,-26,0,-14,27,4,8,27,5,8,-2,-40]),(0x12032d,![12,34,12,0,-2,-36,-18,33,-36,3,-4,-11,40]),(0x50c05,![40,-3,-27,0,34,6,-29,3,6,-31,-8,-25,-10])]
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
theorem conclusion : AffineWireTree.Solves t12680 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12680

namespace W113Vega13.C00.N12681
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12681
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12681.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,78066,0x1000100121100,[.raw 2 0x1fdf75f 12 0x13202013c01380134022208]⟩,⟨2,0x23517,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13202013c0138013106]⟩,⟨2,0x255e1,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,15446,0x1000200111100,[.raw 2 0x1fff55f 8 0x13202013d020704]⟩,⟨2,79126,0x110101000211,[.raw 2 0x35ddff5 15 0x13d013a0137012c0201020b013502]⟩,⟨2,0x1e981,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,72393,0x1001010111200,[.raw 2 0x1f7757f 15 0x13502013d013a0137012c0201020b]⟩,⟨2,39720,0x1002010111100,[.raw 2 0x1ff755f 6 0x13502013d02]⟩,⟨2,3311,0x111011000211,[.raw 2 0x3575ff5 10 0x13c0138013106013202]⟩,⟨2,42801,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,28737,0x111211000011,[.raw 2 0x3575ff5 8 0x13d020704013202]⟩,⟨2,26283,0x1020110100100,[.raw 2 0x1fd77df 12 0x1380132012b022208013c02]⟩,⟨2,68162,0x1001010210011,[.raw 2 0x1f77df5 18 0x134022204013d013c01380133013202230c]⟩,⟨2,164,0x1001010211011,[.raw 2 0x1f77d75 18 0x13c01340133022208013d01380132022308]⟩,⟨2,23971,0x1020010001111,[.raw 2 0x1ff7f55 23 0x13c013a013306053d05380533052e1e23061d04180a0f]⟩,⟨2,5461,0x1001010120011,[.raw 2 0x1f777f5 12 0x134022204013c0138013206]⟩,⟨2,47575,0x1000112100100,[.raw 2 0x1fd77df 10 0x133012c012b06013c02]⟩,⟨2,4456,0x110112000110,[.raw 2 0x35d7fd7 12 0x138020104013c013b013306]⟩,⟨2,4206,0x1001010100211,[.raw 2 0x1f777f5 10 0x13102013c0138013206]⟩,⟨2,25732,0x1010010001211,[.raw 2 0x1df7f75 14 0x13c013a013306013d0135012c06]⟩,⟨2,11359,0x111001010211,[.raw 2 0x357ddf5 14 0x13d013c013a0135012c0a013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12681.length) := [(2904,0,0),(5644,0,1),(5694,0,2),(5131,0,3),(4825,0,4),(4928,0,5),(5591,0,6),(4868,0,7),(4951,0,8),(5076,0,9),(4480,0,10),(5786,0,11),(5905,0,12),(2579,1,1),(5104,1,2),(5199,1,3),(5319,1,4),(5119,1,5),(5261,1,6),(5276,1,7),(5048,1,8),(4604,1,9),(5014,1,10),(5838,1,11),(5505,1,12),(2146,2,2),(5289,2,3),(5733,2,4),(5174,2,5),(4699,2,6),(5786,2,7),(5227,2,8),(4792,2,9),(4820,2,10),(5934,2,11),(5695,2,12),(2663,3,3),(5198,3,4),(5242,3,5),(5216,3,6),(5190,3,7),(5258,3,8),(5222,3,9),(5205,3,10),(5235,3,11),(5277,3,12),(0xd387c,3,29),(0x113a35,3,33),(2425,4,4),(5266,4,5),(5528,4,6),(4919,4,7),(5269,4,8),(5501,4,9),(5665,4,10),(4707,4,11),(4838,4,12),(0x48c5dc,4,51),(2668,5,5),(5220,5,6),(5270,5,7),(5318,5,8),(5325,5,9),(5581,5,10),(4993,5,11),(4942,5,12),(2444,6,6),(5527,6,7),(5233,6,8),(5127,6,9),(4787,6,10),(5625,6,11),(5622,6,12),(2472,7,7),(5243,7,8),(5546,7,9),(5608,7,10),(4728,7,11),(4831,7,12),(2674,8,8),(5316,8,9),(5564,8,10),(4974,8,11),(4911,8,12),(2010,9,9),(6100,9,10),(5558,9,11),(4653,9,12),(69290,9,39),(3100,10,10),(3940,10,11),(4143,10,12),(2914,11,11),(6333,11,12),(657,11,39),(0x97c46,11,50),(0xe077f,11,58),(3180,12,12),(0x541e3,13,60),(0x110262,15,35),(0x1ac23,15,51),(78037,17,35),(1006,17,39),(0xca370,19,35),(0x6355b,20,35),(0x32c29,20,51),(0x2ff37,21,60),(5776,22,60),(0x49e1e,23,35),(88774,24,29),(34026,24,51),(53590,26,60),(0x1502bc,27,35),(0x1545a1,27,51),(0xc3874,29,29),(0x1c004,29,34),(0x3a705,29,44),(0x1a0b6,29,48),(0x3dfc4,29,51),(0x8c8a8,29,54),(0x73ff9,33,35),(0x391fe,33,51),(0x7dbb3,34,44),(0x6f62e,34,48),(0x4a905,34,50),(0xcbab5,34,54),(73935,35,41),(0x16a417,35,52),(0x20c05,35,54),(0x1353a0,35,58),(4220,39,55),(2750,39,61),(27917,40,60),(64730,41,51),(30129,41,60),(0x52a4e,43,55),(0x40a2e,44,46),(0x4ff77,44,50),(0x73c4c,44,51),(0x1138e6,44,61),(0x29ca0,45,46),(0x311b83,45,61),(62681,46,53),(60949,46,55),(10593,48,51),(0x80f9b,48,61),(0xb5648,49,61),(0x8c8f6,50,50),(0x14324a,51,54),(0x7796b,51,58),(0xe1a9c,52,58),(0x370f9,52,59),(0x32146,52,61),(0xdfd06,53,61),(0x8518e,57,58),(40896,58,59),(25231,59,61),(37540,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(288,![26,12,11,0,-10,-10,9,-10,-10,-12,-40,34,38]),(256,![12,-17,-40,0,25,2,-22,25,2,-35,5,22,1]),(1857,![4,13,-20,0,14,3,-21,14,3,40,-24,-14,13])]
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
theorem conclusion : AffineWireTree.Solves t12681 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12681

namespace W113Vega13.C00.N12684
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12684
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12684.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x410f0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,37757,0x110101001112,[.raw 2 0x35ddf57 10 0x137020104013e022204]⟩,⟨2,58621,0x110101001211,[.raw 2 0x35ddf75 8 0x137020104013d02]⟩,⟨2,85971,0x1000210100100,[.raw 2 0x1ff77df 17 0x13c02012801270a21181d0a1a46033c0d]⟩,⟨2,41688,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,42177,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13e02220401380203020106]⟩,⟨2,11583,0x1001020111001,[.raw 2 0x1f7f57d 12 0x13e02220203060138020104]⟩,⟨2,0x249b8,0x1001010110002,[.raw 2 0x1f775ff 10 0x13e0222040137020104]⟩,⟨2,5351,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,14559,0x110121000110,[.raw 2 0x35ddfd7 12 0x138020104013e0222020306]⟩,⟨2,46678,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13a02012c0209020306]⟩,⟨2,0x237a8,0x1020010000111,[.raw 2 0x1ff7fd5 21 0x13a0205380a33052e1e23081d02180a0914030a11]⟩,⟨2,34261,0x110110200100,[.raw 2 0x35d7fdf 12 0x138022204013b0203020106]⟩,⟨2,10863,0x110110200110,[.raw 2 0x35d7fd7 12 0x1380222020106013b020304]⟩,⟨2,15261,0x110112000110,[.raw 2 0x35d7fd7 10 0x138020104013b020304]⟩,⟨2,33095,0x111201010001,[.raw 2 0x357ddfd 25 0xa3e053d05380a37052e1422081d021c0a0919130133020104]⟩,⟨2,393,0x111201011001,[.raw 2 0x357dd7d 10 0x136020b04013c020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12684.length) := [(6421,0,0),(12710,0,1),(12371,0,2),(12719,0,3),(12890,0,4),(12843,0,5),(12769,0,6),(12789,0,7),(12935,0,8),(12712,0,9),(12896,0,10),(12232,0,11),(12580,0,12),(6560,1,1),(13215,1,2),(12701,1,3),(13194,1,4),(12508,1,5),(12314,1,6),(12425,1,7),(12511,1,8),(13286,1,9),(12482,1,10),(12688,1,11),(13232,1,12),(32977,1,39),(0x136669,1,50),(0x53f5a,1,57),(0x1bd229,1,59),(0x8e193,1,60),(6936,2,2),(12749,2,3),(12383,2,4),(12389,2,5),(12576,2,6),(12561,2,7),(12376,2,8),(13254,2,9),(12488,2,10),(13796,2,11),(13394,2,12),(6384,3,3),(12808,3,4),(12759,3,5),(12728,3,6),(12763,3,7),(12741,3,8),(12721,3,9),(12731,3,10),(12737,3,11),(12782,3,12),(0x55315,3,15),(0x5924f,3,33),(54563,3,38),(0xadd82,3,48),(0xf869f,3,54),(0x4059c,3,56),(0xdf1b2,3,57),(6863,4,4),(12840,4,5),(12095,4,6),(12465,4,7),(12824,4,8),(13144,4,9),(12280,4,10),(11562,4,11),(13452,4,12),(6452,5,5),(12860,5,6),(12891,5,7),(12867,5,8),(12488,5,9),(12836,5,10),(12536,5,11),(12524,5,12),(6655,6,6),(12998,6,7),(12848,6,8),(12369,6,9),(13240,6,10),(13204,6,11),(12028,6,12),(6487,7,7),(12869,7,8),(12408,7,9),(12954,7,10),(12820,7,11),(12363,7,12),(0x1da08b,7,35),(6407,8,8),(12497,8,9),(12802,8,10),(12486,8,11),(12475,8,12),(6590,9,9),(12280,9,10),(12990,9,11),(13519,9,12),(6481,10,10),(13176,10,11),(12325,10,12),(7133,11,11),(12455,11,12),(0xd3e90,11,50),(0xece49,11,58),(6758,12,12),(0x7613d,15,35),(0x35e89,24,29),(0x9b08a,24,34),(0x1ac01,24,51),(0x1ee02,25,35),(93644,29,29),(0x5531f,29,32),(0x3ea54,29,34),(0x2f3cb,29,35),(0x4de6d,29,44),(0xc7c76,29,48),(0x2aad9,29,50),(0x298e4,29,53),(0x5fbdf,29,61),(0x38be5,30,34),(54718,30,50),(0x5ee08,32,51),(0x27dfe,34,34),(0x1e1917,34,35),(0x77fb4,34,44),(0xaf3f3,34,56),(0x78451,34,61),(88186,35,41),(6504,35,47),(0x143900,35,48),(0x43b4f,35,52),(0x14cffb,35,53),(0xd48e8,35,61),(0xe8be0,35,62),(1118,39,39),(53505,39,44),(63338,39,45),(39938,39,48),(15250,39,49),(69262,39,53),(0x47da4,44,46),(0x3bc07,45,58),(0x4bfca,46,49),(77225,46,51),(88062,46,53),(0x6d1fe,46,60),(0x1afff9,48,51),(56116,49,58),(49942,49,62),(0x1e2fa6,50,51),(0x8368c,51,56),(0x217b30,51,61),(0x327cd,52,58),(0x5998c,55,56),(82751,57,57),(0xafb9c,57,58),(0x30bb8,58,62),(78240,59,62),(0xb886f,60,62),(0x23645,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(415,![2,2,-2,0,0,0,1,0,0,-4,-3,3,4]),(249,![23,19,-25,0,-1,0,14,3,0,-40,-34,34,36]),(451,![16,-16,-40,0,14,12,6,8,12,-21,5,-35,-19]),(363,![6,19,0,0,40,-5,-28,-14,-5,19,-21,-33,30])]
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
theorem conclusion : AffineWireTree.Solves t12684 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12684

namespace W113Vega13.C00.N12686
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12686
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12686.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x96386058ceb520083c58,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0xfeadc754450dcd928544,0x1000210100110,[.raw 2 0x1ff77d7 12 0x13e013c0134060136020b04]⟩,⟨2,0x47e7c20729c8862cb3168,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x1b22877cf6c7f28ea6b72,0x1000210100100,[.raw 2 0x1ff77df 17 0x13c02012801270a21181d0a1a46033c0d]⟩,⟨2,0x1ab8037d7379194a7b026,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0xacd13c34396d53844d5c,0x110101000210,[.raw 2 0x35ddff7 10 0x13f020135012f012d06]⟩,⟨2,0x14a8fac321c2a86332a5a,0x110101001210,[.raw 2 0x35ddf77 12 0x13f020304013d012f012d06]⟩,⟨2,0x1eb8616e4bdded18e91bc,0x110102000110,[.raw 2 0x35dffd7 10 0x13f02013b0207020306]⟩,⟨2,0x19500ced2635a4cc88f8e,0x110101001120,[.raw 2 0x35ddf5f 10 0x13f0203040134022204]⟩,⟨2,0x22fa377f9eb0d4ed179c,0x110110200110,[.raw 2 0x35d7fd7 12 0x13f0222020706013b020304]⟩,⟨2,0x96b501111c7a08a1f050,0x110110200100,[.raw 2 0x35d7fdf 14 0x138022204013e013b0134020308]⟩,⟨2,0x8546d4965a5440dc1546,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x16e3432364a1fec5c85b2,0x1001010110200,[.raw 2 0x1f775ff 25 0x13d020a3f053e053a0f37021f021d021a021902131e031915]⟩,⟨2,0x195727bba74c2ef571626,0x1000110200100,[.raw 2 0x1fd7fdf 28 0x13c02193e0227028e2314212c1d1e1c141a0a19140d01dc0301b915]⟩,⟨2,0x29325e5b30d05b5e334a,0x1001010110201,[.raw 2 0x1f775fd 12 0x13d012f012d06013f020304]⟩,⟨2,0x81f751d50751590bb4aa,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013f0135012f06]⟩,⟨2,0x1547477030540c6551eb4,0x1001010110021,[.raw 2 0x1f775fd 10 0x134022204013f020304]⟩,⟨2,0x219779cd1a9f72031c66c,0x1020010000111,[.raw 2 0x1ff7fd5 21 0x13a0205380a33052e1e23081d02180a0914030a11]⟩,⟨2,0xb23de7febecc10a0e58c,0x111001210011,[.raw 2 0x357ddf5 31 0x193e0129039a2314200a1e5c1d141c1e1a0a150a130a0e140d029819013302]⟩,⟨2,0x3a836db2f203a47222c,0x111201011001,[.raw 2 0x357dd7d 12 0x136020b04013e013c013406]⟩,⟨2,0x11593341156a5ed76eece,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13a02012c0209020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12686.length) := [(0x4a1a97e749800b5f13c8,3,38),(0x27eb3938cc41520cd54e4,3,40),(0x136738bb0d78457482b24,9,27),(0x534c44ddf874a8898d4bc,11,17),(0x2bd6df44337c459ba11e,11,38),(0x897184e87c6331486d5d0,13,35),(0x2e86bcd9a188031e39314,13,52),(0x38c3ba107f8ca389da3e0,13,59),(0x17f58fe587bc914532bde,15,51),(0x3a1c8d6e25d246ade6da,16,55),(0x19fa34f6f15c3d38e8b54,16,59),(0x573f1f593842a9c789d0,17,62),(0x29e8d0b7a5ad051509de6,18,50),(0x442b30e37c550759d2428,23,60),(0xc20e70d163a22de73d20,24,24),(0x1f800530d102847a88440,24,29),(0x148401bc8cd347b2be1dc8,24,34),(0x3c939ad1253c8aeee4bf8,24,47),(0x26a6fdf62e1c433689b72,24,61),(0x557eb1d8a6ec2f12a662,25,43),(0x16326416c20f655fa4ce6,25,58),(0x7815e93f3f0b1b0e56f5c,26,34),(0x13a93038d62e2b555f5b04,26,35),(0x5801dcf594859e9df2c4,26,39),(0x4e6274329ffec4853529c,26,57),(0x3adf8d528d10f6925200,27,34),(0x15f05e1202c7585144b80,27,54),(0x3734ea052eb3a069d574a,27,62),(0x6d181e77f513b920a9890,28,29),(0x3ce87659d13a095be9e84,28,48),(0x2130e90546535b3148b48,29,32),(0x4db253bbaebdd88a02cf4,29,44),(0xf24b38fe3d393c373340,29,56),(0x473e38f94128ee6806dba,29,61),(0x1ef9b87b59ee41cf4b532,31,55),(0x1a183834434c81a983f0a,31,58),(0x3314b8d811dec70b20864,31,59),(0xea8869caa451c5013aac,31,62),(0x41163098089011c5f2910,32,51),(0x3580e5ef151ff0e9f01aa,32,62),(0xd4437e17a49f5e8712980,33,34),(0x2a124308988f8f38bfc9e,33,51),(0x103fd2f1016a3eb3e5da0,33,62),(0x1b9c9ba3dcb2588faada4,34,38),(0xcb18e2746fbeae2d7bb4,35,39),(0x1fbf36db39e15701c01aa,35,40),(0x41a00a290eb8288e39d34,35,41),(0x9cd702d6f3e08c5b7a71,38,51),(0x87a662e2bf04a7062b4,39,44),(0x126bbaf902de6b7c9f2b4,39,45),(0x3f73840133c8de4f1b,39,49),(0x1817977f5ad7f001a271c,39,53),(0x62089cb75fa264b4efc4,39,55),(0x1631ad096dcbd05520690,39,63),(0x1821c0284498bf8a7711,40,48),(0x13806df809ff4f09d60f,40,51),(0x70fb1ce03f6388eb713d,40,53),(0x5554fe1ae1de17d5c57c,40,55),(0xa0a4c8f223808dff3552,40,56),(0x69a31ec3a7178230c86,42,51),(0x70ad8688a04197f9cb0,42,60),(0x63db68dfb7f6f8010c67c,44,46),(0x61bb6a5bb76bca7fdfd4,46,50),(0x7712047d86ef1fdc493ae,46,52),(0xa6b3b5a79eba08a80d4,48,60),(0x15a3b32cc68c035abd12f,52,58),(0x229edc5d0fb7b3d9428e3,54,56),(0xc7a53fec9e34483d29062,55,62),(0x10d20dab5305a83f3aa67,56,56),(0x12cc5f2e60a1d01770a94e,57,57),(0xa72c2884e34af96e1932c,60,60)]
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
theorem conclusion : AffineWireTree.Solves t12686 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12686

namespace W113Vega13.C00.N12687
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12687
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12687.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1a815ffa016eabec42,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x126740f405d2f86fe20,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x4388d4673b97741e78,0x1000210100100,[.raw 2 0x1ff77df 17 0x13c02012801270a21181d0a1a46033c0d]⟩,⟨2,0x74530bf6577e326d5a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x41e347f61e64876bbe,0x1001020111001,[.raw 2 0x1f7f57d 10 0x13f02013e0138013406]⟩,⟨2,0xabd32d9f3810477a74,0x1001010211001,[.raw 2 0x1f77d7d 10 0x13f02013e012c012b06]⟩,⟨2,0x47489b3015a5253ba4,0x110101001211,[.raw 2 0x35ddf75 10 0x13e0137013406013d02]⟩,⟨2,0x4dfdf5abd183495fd2,0x110121000110,[.raw 2 0x35ddfd7 10 0x13e0138013406013f02]⟩,⟨2,0x756cc5968dbb0cad4,0x110101001102,[.raw 2 0x35ddf5f 8 0x137020134022204]⟩,⟨2,0x158276638e478579e8,0x110110200110,[.raw 2 0x35d7fd7 14 0x13e01380134022208013b020304]⟩,⟨2,0x6883ef18339457b47e,0x1020010000111,[.raw 2 0x1ff7fd5 21 0x13a0205380a33052e1e23081d02180a0914030a11]⟩,⟨2,0x3bed1b4b3a8e091356,0x1010010001211,[.raw 2 0x1df7f75 10 0x13a020304012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12687.length) := [(0x59d329257348ac1fc,1,39),(0xf805fa770d2e5d2ea,2,39),(0x3339a65f5b6478bc908,3,32),(0x65de129a0d2db9d0e0,3,41),(0x6bf5654c0c3f32a2dec,3,46),(0x1054ecb2c80c03fa588,9,61),(0x134aef84ac96c5d4410,11,50),(0x3f5d69081f6bc08f206,11,55),(0xce5bc85da1ddbc7530,11,58),(0x83755338046af95ea0,13,35),(0xb7d6cf752b7407a2ec,15,35),(0x5e42aa51753e1a4c12,17,62),(0x8f2e712b68c0abe3ba,18,58),(0x599214c5e3af27b3a8,19,50),(0x187c50182b81e23d13a,24,60),(0x14b7ebb8200850c3e2c,24,62),(0x4ed04c1b439238ffc,25,50),(0x103d37b639768497bb6,25,62),(0x198666b12e83348d444,26,35),(0x2fe63a880af3869ab2,26,46),(0x3abf8a444692607d1d4,29,44),(0x394dcaf5ef8b2da81fc,29,54),(0x3d307eeb42df2a14cc,29,55),(0x1fc4123e543de9c2e48,29,61),(0x3fd01c494509e899640,29,62),(0xe1e23f1d5e8b56d71c,31,60),(0x89d88c2c5b8212f4a0,32,35),(0x12658b70ed5867a1c04,32,51),(0x1be0ebdc63f6dfeced8,32,62),(0xbfa791e3e7c5ab48b8,33,35),(0x4ddd3ac4a1a3157c4a,33,51),(0x5193da676c5d523212,33,62),(0x284dd957bb576df4f2,34,54),(0x182d219f0d4c9f7f1a8,34,61),(0x30fa74940a211bf746,35,38),(0xbeec54f1b75ccea40,35,40),(0x56806d76f6be1c263e,35,41),(0x17ce6eade8f5da198f0,35,48),(0x1521667c209fbca52f4,35,54),(0x210f29312cd6a2d0b,39,39),(0x448af4137883caedba,39,44),(0x4349007d1790417155,39,45),(0x112f7cd1a4cd358bb1,39,48),(0x52a7e976ee0e186e9,39,49),(0x2d7747a67a6640f81c,39,53),(0x11fabee875c57fb7ac,39,58),(0x2577d2646208aa109d,39,61),(0x269f424442349304b4,39,62),(0x7484a0ac720b5c9059,43,45),(0x1cfc26ac091c5e23f9,43,48),(0xec6e1c3ebab45a3f5,43,55),(0x1ab3129fa0582ad9bf0,44,46),(0x2a0b134417bf874fd04,44,60),(0xcb9b150bb92a9bd433,44,63),(0xc52b45c715cd4a7fd7,46,50),(0x1c4eb90c52e85f2718a,46,52),(0x435cbbfdce3de7fcb87,47,61),(0xf630a72945bb122c73,48,51),(0xb8f31b7b1df5cc4d26,48,54),(0xe8e2e34226ee0112e,48,60),(0x25386b28c8b00c7451a,48,63),(0x1e0cd5f2a590fa09479,49,57),(0x4a2c907e39b21f384ab,50,51),(0x1b628fbe6af144e3f3c,50,62),(0x165f4dec0f3af18805f,50,63),(0x2f92505ab5b266de770,51,54),(0x1c80b590662482f42aa,51,56),(0x54a745ccb47b48526a8,52,59),(0x2195db8c1ae3be5136b,52,62),(0xf732bcf42fbe6182ca,54,54),(0xeffcfb1397c2dd1e44,54,56),(0xfc6fb724be80754e46,54,60),(0x11b323dc980458269b2,54,62),(0x557b6b118265845339,55,56),(0xb0b83aea2ad834e8b,55,57),(0x7d9359175f1d48ef29,55,63),(0x1a51879b5cf032dc0fb,56,59),(0x9d7f45cd01bcf3f73f,57,57),(0x219745736fcca17961d,57,58),(0x190574bbce6964e5714,61,63)]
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
theorem conclusion : AffineWireTree.Solves t12687 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12687

namespace W113Vega13.C00.N12688
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12688
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12688.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x61d23b3c4e6eaa9bcaea,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xbe08d362efe91699092,0x1001200111100,[.raw 2 0x1f7f55f 14 0x132020904013d01380134022208]⟩,⟨2,0x629fd11f718b9ee75ac,0x110211000011,[.raw 2 0x35f5ff5 14 0x13d013801340222080132020904]⟩,⟨2,0xee1af73dd33cf396a0e,0x1001010111200,[.raw 2 0x1f7757f 12 0x13502013d013a012c020908]⟩,⟨2,0x180bf8acda16dc231400,0x1001020111100,[.raw 2 0x1f7f55f 12 0x13502013d01380134022208]⟩,⟨2,0x2f831aec05a45c109540,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0xd6bd535a36db4dbef7c,0x1001210100100,[.raw 2 0x1f777df 10 0x13c020904013d020404]⟩,⟨2,0x79baaa3604da08cf28c,0x110101000211,[.raw 2 0x35ddff5 12 0x13d013a012c020908013502]⟩,⟨2,0x4306ea7bfd8f3869df0,0x1000210100110,[.raw 2 0x1ff77d7 10 0x13c0201040136020b04]⟩,⟨2,0x2b8610fe9ef36b02128c,0x110101200011,[.raw 2 0x35ddff5 31 0x2983d693c193a192c052a012901d22301c8222820341d281902b117013502]⟩,⟨2,0x906ab76eb08784e9164,0x2110101000011,[.raw 2 0x35ddff5 27 0x2d3d193c1e3b23390a340a320f2e01270a220c1d0a013717013502]⟩,⟨2,0x1c469a70416c7601091e,0x1001012110100,[.raw 2 0x1f775df 29 0x143b0f3a0f3805362d350a34052d142c01270220041d06193219013d02]⟩,⟨2,0x34a69336db19f28e85a,0x110201011011,[.raw 2 0x35fdd75 10 0x13d020404013c020904]⟩,⟨2,0x425dbb8bf755b2fc634,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩,⟨2,0x494c1588e5144a832d0,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0xcc9025b14efdced3be,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x11b14048d03829c1a34a,0x1020010000111,[.raw 2 0x1ff7fd5 19 0x13a020a3d0538052e1e23041d06180a090a0f]⟩,⟨2,0x48ea1d159ea8de97ec4,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x1340201380222020306]⟩,⟨2,0x15adf15d3284033bb2,0x120101001011,[.raw 2 0x37ddf75 29 0x13d020f3c1e3a053805362335052e01263c230a22121d021802142819]⟩,⟨2,0x25c74bde414066b38ea,0x110110200110,[.raw 2 0x35d7fd7 12 0x1380222020106013b020304]⟩,⟨2,0x82db477adfb81f89490,0x110120101100,[.raw 2 0x35df75f 10 0x1380222020306013402]⟩,⟨2,0xa40106d873a53946362,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13a02012c0209020306]⟩,⟨2,0xefc985861da66a40620,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13a020904012c020304]⟩,⟨2,0x132200c9b69e037f9a2,0x1011010001211,[.raw 2 0x1d77f75 10 0x13a0209020306012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12688.length) := [(0xb0429d021047e49a776,1,39),(0x4f2378b5bbeb49a24a4,2,39),(0x18984a786746f8835d14,3,41),(0x497eac397f8d8b21839c,13,35),(0x2706893e012afe54104,13,57),(0x30617f7e9874fda3f9cc,14,14),(0x5557979cc8a86838e40,14,58),(0x18dab8fc39d74eb285f6,15,50),(0x19eefddf2a4d09c294f6,15,51),(0xbd5aa99e690fe4f8d8c,17,50),(0x4fec8dcd9082c649004,18,57),(0xa09c76c3ef48fdb1ba4,18,58),(0x3b62c20eeaf8d70fd2da,19,50),(0x420fcd8b214d10b7bd2,22,56),(0x6be3a87b4bc007e08e0,23,34),(0x16794cc98d985e339832,23,58),(0x37b56992abc2577e5e9c,24,24),(0x2d6511acb0bdbd4050fc,24,32),(0xaefbe3e6de8cf8c1d16,24,50),(0x8592a17d0d004caa0d62,24,60),(0x7617a0036df6471c5ac,25,58),(0x118ac13a289db7e8387b8,26,35),(0x1a6739cb4b2203bad6,26,39),(0x178b8858f6bdae615cb0,26,46),(0xb8cec103e0c1ea9abd00,27,60),(0x57d82ad5e67c20eec8e4,28,29),(0x2a1e1969263e56e84f10,28,56),(0x52d0ea1081eef26c4f04,29,29),(0x20d191399086ce4b2d44,29,30),(0x1616c018c6ce92d74a38,29,32),(0x3cccf5876ddbc51e730,29,39),(0x658f7b5afbff9b5e968,29,44),(0x16546014717595b7130c,30,54),(0x3535e7482f48a9678a2a,30,61),(0xf0201892730d1d825aec,31,35),(0x268e38913f88098b2168,31,58),(0x5e4ba49fd5ae164a404c,31,61),(0x5b63194c38ab08b2f402,32,60),(0x209b1bea58def4c4596d4,33,35),(0xae256bcb600f61bda502,33,60),(0x1799688229e7cffe6df94,33,61),(0x2d31fdd6ec58bf6fdaa,34,40),(0x139fee1e7cd2ffd66a1e,35,38),(0xee39e70b31309072166,35,40),(0x250cc9efaa09b50b6cfc,35,41),(0x38d98c96326290f48864,35,42),(0xec8862b0773ef7b3cfa,38,60),(0x1ed764b563d90b87979c,38,61),(0xaa6d8f563cf9498d96e,39,44),(0xa334ee610b9444341dc,39,45),(0x30cdb399833f6271c7b,39,49),(0x1cdcf969401eeb57cbe0,39,53),(0xca99515f037717b666,39,58),(0xef36bdd56419975ea0,40,48),(0x108626341b1569c368c1,40,53),(0x14e657fba960f4fc1be,40,61),(0x6e4215517746fdb7f3e,41,53),(0x113612e02467133578c4,42,60),(0x18e33ebee068d44e8abf,42,61),(0x941ad536212335399d18,44,46),(0x23157c65c5becc3d1be1,48,54),(0x2f76b0dfd04a985ddd08,50,50),(0x348b906aff23f2c0b856,51,58),(0x33a212cdbed869df4a6a,52,57),(0xab1424600abf5bea9467,52,59),(0x58bf3287a2be5aa11f7,54,56),(0x63095fed2a59174651,55,56),(0x57aeab45041589f1d0e9,57,57)]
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
theorem conclusion : AffineWireTree.Solves t12688 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12688

namespace W113Vega13.C00.N12692
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12692
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12692.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4bd603be2cdabf3d93c8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x3467c6c20b10627c8ba2,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13902013a02]⟩,⟨2,0x68130c9523aa04f97f16,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013a0139012b06]⟩,⟨2,0x66f3186d9c31e1161700,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a0132012b06]⟩,⟨2,0x7e50c3315f74ba6ace4c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x9e9a375a7d5b050e384,0x1020010001111,[.raw 2 0x1ff7f55 25 0x13c020a3a0f380a32052e0a2b1e231422081d02180a091415]⟩,⟨2,0x344fb94a7bc6942b1128,0x1001010200111,[.raw 2 0x1f77fd5 25 0x13102023d013b033a013802360333042e06241223021d0815]⟩,⟨2,0x3fc897b610cee664c88,0x110101211000,[.raw 2 0x35ddd7f 25 0x23d013b033a013802360333042e06241223021d0815013102]⟩,⟨2,0x1407991f19215a73d1b8,0x110120001110,[.raw 2 0x35dff57 12 0x13d0201380134012f022308]⟩,⟨2,0x257b432e4264d61aba06,0x110101001102,[.raw 2 0x35ddf5f 8 0x137020134022204]⟩,⟨2,0xc95da247b90161b3850,0x1001020110011,[.raw 2 0x1f7f5f5 12 0x134022204013c013a013806]⟩,⟨2,0xfa5061e27faf0834bf8,0x1001010110012,[.raw 2 0x1f775f7 8 0x134022204013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12692.length) := [(0x160d74190248e6fe5b55a,2,61),(0x7006deed81218620ff0,9,39),(0x1ac625f05db271c27108,13,35),(0x15a27e827187001b329b6,13,60),(0x8f4c200e91fbaf130de8,14,61),(0x85d59e8f0c7b18b075d8,17,61),(0x7700bc29fec750cd93d4,18,60),(0x6017186868a3f662b36c,19,50),(0xc3ba1c5923f4b2e9a2c8,20,35),(0x1737fcc7278847e45566,20,58),(0x25e304bfd20f0d32850,22,58),(0xe5118d4f482b2b887ed6,22,61),(0x1be72cdc3db1d995be0f4,23,35),(0x94b756b7687e1667dca0,23,51),(0xb1e454f4e07adaf51bc4,25,34),(0x2ae348445c50d8ee6a54,25,60),(0x872b1f894fe382c59cb0,26,29),(0x2370bbaa544d7877804e0,26,35),(0x1c661223689a679be5ec6,26,51),(0x124ebe618048941c57f04,26,60),(0x477ccca65c72edd3dc1a,26,61),(0xbca8cc9371487f9a302c,27,35),(0xa79cb3b43fa85fc27ed4,27,61),(0xa1dd7e73b77fd1464e0,29,29),(0x6d4b20df1b6dce9bb69c,29,32),(0xa0e5fec79addf25d990,29,34),(0xc7213667c20a2c95f0e,29,44),(0x11b2e7510278467782980,29,48),(0x6d8435715bb3155bf98e,29,49),(0xb368edd6d83364b05382,29,54),(0x2239436f146d0c66b89d2,29,58),(0x1446a0c846ba5afb1d04a,29,59),(0x183cfad15e433a33dedc,30,59),(0x7e39be7f020c832e0360,31,51),(0x1c3ab908519828cbcac6,31,55),(0x3284f9dd2fb373c8cef6,31,60),(0x10594ec256357d2144102,32,61),(0x87c7b30f862156af683c,33,34),(0x12c2df557c4220907ddc4,33,35),(0x52349428522377de09ce,33,61),(0x260db77d5cac50a6ab71c,34,48),(0x813e0c51466b4530aa9c,35,38),(0xac6213d30e2b800f0da,35,40),(0x2462d916d7e0eba6f294,35,41),(0xd3c837c84cc7786340d8,35,54),(0x935fc81026c3652015,39,39),(0x411db3a03bcec8c8534,39,44),(0x15bd0ed4be8d77d65a64,39,49),(0x18ef789e939b0b22ddd8,39,50),(0x7cec22c28daa0c4a5a5,39,52),(0x1f0fd9dd3b90d23eb9b,39,53),(0x2192f0239beda8ad5783,39,55),(0x3792af4552df8045689,39,61),(0x5ef1c42cbd79e05a2bd,40,51),(0x2060e312be53d7102d3,40,54),(0xfe572b9c0e6555b801f,40,60),(0xe5550e2f0b39a4710be5,43,45),(0x109663c85c774cef243c8,43,52),(0x6a88f3b6f9f0f5698835,43,54),(0x9f8a6298da1a1271661f,43,59),(0x2eafbb97522527b3d38,44,51),(0x1666ecf4b4b39e239111c,45,51),(0x1aa4562c0b0ffa758c84a,46,50),(0xf8ee65b057f60cf77260,46,53),(0x9c971a0e116778bdcc0a,46,55),(0x13e58a1c2d331d9f7316a,46,58),(0x987a1849a1bc44d1b480,46,59),(0x98bf911f33d144061100,47,47),(0x1fe6f4f55548bec010541,47,58),(0xcdd4709f92501123dff6,48,56),(0x728b48f48aeb6acbb82d,50,50),(0x343e753e5068168b05b6,51,55),(0x5d80d8f7ff9d1c9e855,51,56),(0x66e13c1acc673bb67d234,51,59),(0x10ed5dbb29f32931370cb,53,61),(0x64cd33fa1154b7fe5434,54,54),(0x99f2985b6a28bb8e3d06,54,58),(0x58934247eb8c3a901956,55,55),(0x624e217f189dc703812,56,59),(0x948b552a5d625381a657,59,59)]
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
theorem conclusion : AffineWireTree.Solves t12692 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12692

namespace W113Vega13.C00.N12693
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12693
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12693.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xd70b648,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x100eb9a0,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013a0139012b06]⟩,⟨2,0x77285dc,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x503ac0,0x101101110200,[.raw 2 0x375d5ff 8 0x12c020904013c02]⟩,⟨2,0x22e6b9c,0x1010010001211,[.raw 2 0x1df7f75 8 0x13c02012c020904]⟩,⟨2,0x295275b,0x1010010200111,[.raw 2 0x1df7fd5 29 0x413c053923380f3323320531052b012a5a233c22141d0c194619013a02]⟩,⟨2,0x2b2b952,0x1010210000111,[.raw 2 0x1df7fd5 30 0x193b7339143850337d320a3150305a2b022a1422321d0e1901c319013a02]⟩,⟨2,0x2745c49,0x1010010020111,[.raw 2 0x1df7fd5 21 0x53c0a3b0a390a320a23041d0419020e0f11013a02]⟩,⟨2,0x919d64,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13c012c012b06013a02]⟩,⟨2,0x1c60683,0x110101211000,[.raw 2 0x35ddd7f 23 0x13b033a013803330230042e02240e23021d0613013102]⟩,⟨2,0x192fa29,0x101121110000,[.raw 2 0x375d5ff 12 0x13a01380134022208013c02]⟩,⟨2,0x69af9e,0x110101001102,[.raw 2 0x35ddf5f 8 0x137020134022204]⟩,⟨2,0x33711a0,0x1001020110011,[.raw 2 0x1f7f5f5 12 0x134022204013c013a013806]⟩,⟨2,0x41cb76f,0x1001010110012,[.raw 2 0x1f775f7 8 0x134022204013702]⟩,⟨2,0xc5da2e,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12693.length) := [(45297,0,0),(90890,0,1),(90834,0,2),(90728,0,3),(90636,0,4),(90793,0,5),(90739,0,6),(90595,0,7),(90797,0,8),(90887,0,9),(90724,0,10),(90761,0,11),(90667,0,12),(45374,1,1),(90628,1,2),(90748,1,3),(90996,1,4),(90975,1,5),(90139,1,6),(90677,1,7),(90991,1,8),(90509,1,9),(91032,1,10),(90697,1,11),(90185,1,12),(0x83cd464,1,47),(0x2f49eef4,1,50),(0x5cad38fa,1,51),(0x4e7ae01,1,55),(0x59cff71d,1,61),(45211,2,2),(90752,2,3),(91380,2,4),(90636,2,5),(90452,2,6),(90521,2,7),(90715,2,8),(90349,2,9),(90549,2,10),(90672,2,11),(91259,2,12),(45376,3,3),(90732,3,4),(90717,3,5),(90720,3,6),(90723,3,7),(90768,3,8),(90705,3,9),(90749,3,10),(90738,3,11),(90715,3,12),(0x53d3b6f4,3,24),(0x5e101fe3,3,44),(0x159a635e,3,46),(0x22fab26e,3,59),(44713,4,4),(91204,4,5),(90691,4,6),(91069,4,7),(91188,4,8),(91365,4,9),(91428,4,10),(90813,4,11),(88997,4,12),(0xaad092a0,4,35),(0x456c06f7,4,51),(0x720d16c,4,58),(45469,5,5),(90131,5,6),(90430,5,7),(90902,5,8),(90544,5,9),(90816,5,10),(90601,5,11),(90675,5,12),(45885,6,6),(91075,6,7),(90110,6,8),(90718,6,9),(90227,6,10),(90876,6,11),(91821,6,12),(45259,7,7),(90413,7,8),(90634,7,9),(90236,7,10),(90721,7,11),(91814,7,12),(45456,8,8),(90512,8,9),(90803,8,10),(90574,8,11),(90638,8,12),(45203,9,9),(90507,9,10),(90702,9,11),(91352,9,12),(45247,10,10),(90593,10,11),(91236,10,12),(45353,11,11),(91059,11,12),(0xb15d5bf,11,51),(44739,12,12),(0x2b01068d,13,35),(0x6faf8ac,13,51),(0x5ee7ab7,13,60),(0xbc564f5,14,60),(0x32090fe6,15,35),(0x11b8c42,15,51),(0x10cc29d0,15,58),(0x7525a5f,18,58),(0x60d578e,23,58),(0x192bdbdc,24,35),(0x201554d9,24,51),(0x8c405df,24,60),(0xf549213,26,29),(0x113897de,26,34),(0x8a8fc,26,39),(0x16f96265,26,43),(0xac8be0e,26,46),(0x15949e94,26,51),(0xbe00208,26,60),(0xf22dbc7,27,35),(0x3fc49884,29,44),(0x10aaa540,29,45),(0x90e1308,29,48),(0x223725c3,29,58),(0x61087405,29,59),(0x3d5652,31,51),(0x2e8df98e,31,60),(0xa6a1db4,33,58),(0x12196a6,34,44),(0xde6305c2,34,48),(0x61bee4fe,34,50),(0x39af41e7,34,52),(0x2f66baf,35,38),(0x15b210a,35,40),(0x2199f8a,35,41),(0x15e71d25,35,53),(0x1fdeed60,35,59),(0x15f62d,38,60),(0x24fd66f,39,45),(0x27c9b9,39,48),(0xf999d1,39,55),(0x171bdf79,43,48),(0x1bac578c,43,50),(0xf869ccc,43,59),(0xb4e47ec7,44,51),(0x4e63a9ce,45,51),(0x24bb7647,45,60),(0x31037535,46,48),(0x3ff7bd8,46,50),(0xe7d2189,46,58),(0xecd200f,46,59),(0x55ed46d,47,59),(0x130b7128,50,58),(0x518d65b0,51,53),(0xb5c3e7d5,51,59),(0xc38b7f6,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x12fe731,![2,1,-1,0,2,1,-1,-2,1,0,-1,-4,0]),(0x1d3bbc1,![2,4,-1,0,-4,1,0,2,1,3,-3,2,0]),(0x4de7c,![6,-22,6,0,-33,1,17,31,1,6,18,8,-40]),(0x56fbcfb,![1,-2,-2,0,4,-1,-1,0,-1,-2,-1,0,3]),(0x1b1139,![10,-16,-23,0,40,-8,-9,-4,-8,-24,-10,-2,31]),(0x5ade40f,![4,-1,-2,0,-1,1,1,0,1,-1,0,-2,-2]),(0x886c0,![1,24,3,0,18,17,-40,-21,17,-5,9,-8,-17])]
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
theorem conclusion : AffineWireTree.Solves t12693 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12693

namespace W113Vega13.C00.N12695
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12695
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12695.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x657cf097f9043c391c4dc2442,0x1002010101110,[.raw 2 0x1ff7757 10 0x13d02013c0139013606]⟩,⟨2,0x7ae636f677ae74c100ab04a24,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x1ae1af6194ea57e8e9908f542,0x1001010201110,[.raw 2 0x1f77f57 32 0x13d02053c0a3b0f391e3814370f32192f052c012850240196231a1d0619461b]⟩,⟨2,0x231283db06d08dc94bdbabdd0,0x1001010101210,[.raw 2 0x1f77777 10 0x13d0201390136012c06]⟩,⟨2,0x169a417760a87125e7cce6650,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013a0139012b06]⟩,⟨2,0xe3b22479dfc71611047136d8,0x2100100111100,[.raw 2 0x37df55f 10 0x13a0139013206012b02]⟩,⟨2,0x26c9a43c18604c9159af36508,0x1000200111100,[.raw 2 0x1fff55f 14 0x13202013c013a01390130012b0a]⟩,⟨2,0x2074055705382fcf4e737c436,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a0132012b06012d02]⟩,⟨2,0x1f84774bf477e428e7fe787dc,0x110101010201,[.raw 2 0x35dddfd 10 0x1390136012c06013d02]⟩,⟨2,0x3b910b5539c5b73e9a24ec0a,0x110120101100,[.raw 2 0x35df75f 10 0x1380222020306013402]⟩,⟨2,0x1b47e597b85337677493bdaa,0x110100121100,[.raw 2 0x35df75f 29 0xa3d053c0f3b0a3a0f390a370a32052e14231e220420061d1e19013402]⟩,⟨2,0x3e73a8f780ce53e36ee102b88,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13302012902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17]⟩,⟨2,0x26cf99a06956842995fe8f87c,0x110101201100,[.raw 2 0x35ddf5f 23 0xa3d05380a370f33052e1e230220081d0f110134022204]⟩,⟨2,0x229b2b95051caad57592ac648,0x112101010001,[.raw 2 0x35dddfd 10 0x13c0139013606013d02]⟩,⟨2,0x188d6e571736ba72053c01e24,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12f020138020104]⟩,⟨2,0x4886c0525fa65c47f31f9f30,0x101101210000,[.raw 2 0x375ddff 23 0x13c02053905320530052e0a241423021f021906161413]⟩,⟨2,0x10755a77a83aaf32659b81cdc,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13902013a0132012b06]⟩,⟨2,0x25926f3acdd3f6980f0d3aa94,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13902013a02]⟩,⟨2,0x496654b35c0320932aff902,0x1010010201111,[.raw 2 0x1df7f55 23 0x53905320530052e0a241423021f021906161413013c02]⟩,⟨2,0x5030bb6bacb2950adef70384,0x1010012000111,[.raw 2 0x1df7fd5 10 0x132012d012b06013a02]⟩,⟨2,0x132027634710eb04b336db3d2,0x1110010000211,[.raw 2 0x15f7ff5 10 0x13902013d0136012c06]⟩,⟨2,0x61fb660bd14e54432053f114,0x111211000011,[.raw 2 0x3575ff5 14 0x13c013a01390130012b0a013202]⟩,⟨2,0xdaeff5ddc0de35256ecafc36,0x110101001201,[.raw 2 0x35ddf7d 23 0x137020f3d0a3c0a3b0a390a320a23041d0419020e0f13]⟩,⟨2,0x29ff00d4399510b5ddc30b732,0x110101001102,[.raw 2 0x35ddf5f 8 0x137020134022204]⟩,⟨2,0x1a38649376ad9cdf8a56fc3a2,0x1001011020011,[.raw 2 0x1f75ff5 29 0x134020a3d053c0f3b0a3a0f390a370a32052e14231e220420061d1e19]⟩,⟨2,0x18fc7eb87667466cfbcfa3734,0x1001010210011,[.raw 2 0x1f77df5 23 0x1340222040a3d05380a370f33052e1e230220081d0f11]⟩,⟨2,0x7304491a90a98fca00a3de22,0x1021011000011,[.raw 2 0x1f75ff5 29 0x12b020a3d053c0f3b0a3a0f390a370a32052e14231e220420061d1e19]⟩,⟨2,0xfe6e5374d1d8275f23fa1728,0x1001020110011,[.raw 2 0x1f7f5f5 10 0x1340222040138020304]⟩,⟨2,0x1a38e886fa45121ee47cee5a,0x11011201011,[.raw 2 0x3d75f75 16 0x13a0130012b022308013c0139013206]⟩,⟨2,0x8ff297e76a295a1e5785cd2e,0x111011200011,[.raw 2 0x3575ff5 12 0x13a012d012b022208013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12695.length) := [(0x18477546f4cd1dbaf467c23aa,3,38),(0xc4f4f56b58aa32f280e8eb27e,13,57),(0x1838433c8a33e6359d7dd8aa8,14,35),(0x1f38c419dfd867d5aebc019f0,14,45),(0x306c095b677327f07434758ea,15,55),(0x4e0781bb4feaae055e64d1590,16,50),(0xe7cc21a829bc8f063c13931ae,16,53),(0xd2cb3cbb63057addab7b13bb8,16,55),(0x2da814fc898b530ad58ef83aa,16,57),(0x12dedefedf9dcc123383de53dc,17,35),(0x3e942218cbbbcdfd8237d2e28,17,46),(0xa90ecc4336450b860f862c9e2,17,50),(0xfc5dc05d8d498287bdab2798,18,18),(0x455ba92018ec27f990bd620be,18,46),(0x2db469e46524ea6973a1d7bd6,18,53),(0x67bc9febf2462d9add8f7b282,18,57),(0x110f702b987da828f475f0b6,19,53),(0x36a0d484f940ad6c1426ce54,21,29),(0x3efaaf85fb0b85cfee2e5f69e,22,57),(0x27fc70a00b7a517135160dd36,22,61),(0x46958d31c10b52209077f92d6,25,52),(0x4548c4c427e32a38b85e7991e,26,57),(0x86b26dd9f6ca5c94c010730a6,26,61),(0x109c46f2893296f02a3f737610,27,35),(0xbf3f28670192d822c829ef088,28,29),(0x27f40a4ffc1f9914ed5f04b78,29,29),(0x27b11ac70a6ea34b491dcebd4,29,32),(0xc543e671f565ac9ef97b6940,29,39),(0x2c71a1d0456a17a6bdcb96de,29,42),(0x11c15eae84df77d37ea5a7d5a6,29,56),(0x15e49a916d919c460f5028d87e,29,60),(0x44db7d99fc66b0bfa307937c8,30,50),(0xa2ff7bcafced47bc44da9a19a,30,55),(0x5e6ca1542e57c1c4fef2d48f0,30,56),(0x60363412b218b4229bfc5d734,30,59),(0x2f61721f1c6a49680cee0362e,31,56),(0x569b819e3e01c831a87494c92,31,57),(0xbb6a85933cdf21f78e37b750e,32,55),(0x2a3ea485e2bced977d200c53a,33,46),(0x909749c4de1d2e26ccd451ae,33,55),(0x5b4760792a9c0f6c95fbfad66,33,57),(0x1123ee1ba6393be179097676,34,42),(0x4858a87dc2139071a968494b6,35,38),(0x822e12a3a51fd9354f248877c,35,40),(0x1292d5ea98691c2ca494e6c42,35,41),(0x1c34b6f7f67f9ff036b11b196,35,42),(0x2c84754b38d020cbbe416a97b,38,51),(0x552a8136d01264a84cdcd237,39,44),(0x804b6a013881d53169ceb60,39,50),(0x15e5df5d9bc62633f255446d3,39,56),(0x1f26883fa36e770e710e28964,39,61),(0x162046dd466545fc67c0d63,40,40),(0x10710f3e11007134571407a53,40,47),(0x111d70135680feb40522e73de,40,51),(0x11d9fa6ee947af40580964029,40,52),(0x2000273a4e348e3e54dcef8c9,40,55),(0x37f52c5aa2071efc15f43ca5,40,57),(0x102ef0015f2b0cbee7a163a06,40,59),(0xe2efa5c5e8da8f00acf42bab,41,59),(0x6fe56ae38d1ce42220d329bb,41,60),(0xdd911a1a2fa4f0d2c5d8882,42,48),(0xa009c8673be0e797cd6d607ec,43,43)]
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
theorem conclusion : AffineWireTree.Solves t12695 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12695

namespace W113Vega13.C00.N12696
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12696
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12696.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x35784370db97d7cf3b27c,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013a0139012b06]⟩,⟨2,0xfee4dc3318c554100c36,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x12eb75e3cd9ca673b9be4,0x1001010121100,[.raw 2 0x1f7775f 8 0x13502013d020104]⟩,⟨2,0x1258ec62ce7cf468535ec,0x110101011002,[.raw 2 0x35ddd7f 8 0x13d020304013102]⟩,⟨2,0x58eac6da15153d93e7ac,0x110101010002,[.raw 2 0x35dddff 8 0x13d020131020304]⟩,⟨2,0x6ea1803975aebefa4172,0x110101020001,[.raw 2 0x35ddffd 8 0x13d020135020104]⟩,⟨2,0x79a2b4645ccc0374e768,0x110101020011,[.raw 2 0x35ddff5 8 0x13d020104013502]⟩,⟨2,0x53ac44cafb620236ba92,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13c0132012b06012d020304]⟩,⟨2,0xa184d94cdccc1c6522e,0x1001010100112,[.raw 2 0x1f777d7 8 0x13102013d020304]⟩,⟨2,0x1ca461d98a0b7d9251114,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013d02]⟩,⟨2,0x1eff44b364d908bc7f8b6,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x2494e95c707cb8544d1e,0x1000210101110,[.raw 2 0x1ff7757 12 0x133020104013c0139013606]⟩,⟨2,0x505673f588ed3ff89b1c,0x1001210101110,[.raw 2 0x1f77757 10 0x1330209020106013d02]⟩,⟨2,0x12bc65ce52b18afce8976,0x101101210000,[.raw 2 0x375ddff 23 0x13c02053905320530052e0a241423021f021906161413]⟩,⟨2,0x79af15e07436ebe102e,0x111211000011,[.raw 2 0x3575ff5 14 0x13c013a01390130012b0a013202]⟩,⟨2,0xb0f2ab0a8ff2dd136e78,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13902013a0132012b06]⟩,⟨2,0xe851a6e77d91515ef33c,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13902013a02]⟩,⟨2,0xfd0db51d3e462767e6a8,0x110101001102,[.raw 2 0x35ddf5f 8 0x137020134022204]⟩,⟨2,0x6d8f7d1e4a0ad5acde4c,0x1001010110012,[.raw 2 0x1f775f7 8 0x134022204013702]⟩,⟨2,0x2b3e27a416437f9e8e0a,0x1001020110011,[.raw 2 0x1f7f5f5 10 0x1340222040138020304]⟩,⟨2,0xeaf246a4071184762514,0x110120100100,[.raw 2 0x35df7df 10 0x1380222040134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12696.length) := [(0x5c7497c194108f741b3e,1,39),(0x5a78c3b6870bc87d11136,1,50),(0x1c7c2dcaa6056cc1e5816,2,39),(0xab2903a388b2e3fb92810,3,15),(0xa413e325c7a6932756060,3,33),(0x179bf5a4d27734af2d60c,3,38),(0xf7398a8e338fc50dcf6,3,40),(0xd17031843f3ada17b8ba,9,39),(0xc11b37f69af435a882c,11,38),(0x21dba84f25b5676f766,13,57),(0xa08c6d1b550ae2f712670,14,35),(0x1c09c06a382d4b50e490c,14,57),(0xba772068711fbd719680,16,50),(0x17c277b1499b0c24aab64,17,57),(0x16a07e966d82bd249c188,18,35),(0xa15098954fc049486772,18,52),(0xb901b7421708d932b678,18,53),(0x8a893f02598c9a022c06,18,59),(0x4084c2a6500e91f174e4a,19,50),(0xfa19953b746812828a06,20,48),(0x18e2b209027b0993e6214,21,51),(0x299fa01a03df36693524,22,43),(0x12e964460be320f20d0cc,22,48),(0xa0b3fb6be68f945f43b2c,24,35),(0xc6e48f8eccf24296fbc90,24,51),(0x28381cfa71363e01244ce,25,52),(0x430305662cffbd24d2d24,25,53),(0xfb1e1d68ebb6812a2923c,26,35),(0xa5afb156adb72922cae,26,46),(0x284eb154d17db65bed0c,26,57),(0x12c5fafd8397579f40514,27,35),(0xfc6db6ae3b1a2d2f5f9c,27,51),(0x16824c58c2091ffd17c40,29,29),(0x5274c139d69e7fc52b370,29,32),(0x2d112cc8fff723c355b10,29,34),(0x61ae60e003925827c94,29,39),(0x254c8fdbe834aa0c25a34,29,54),(0x3fdfb039b61302b62522,29,59),(0x721b8a414283016db5ddc,29,60),(0x2fd2a8897d93cea9cc822,30,50),(0x1469ac73b91b24fc77c0c,31,55),(0x8e33f403e4599e979b78e,32,51),(0x2da1272a84334c6afbcf0,32,58),(0x718eaa0baee5b09478ea8,33,51),(0x13af678c7aa5fef3edb9c,33,57),(0x204351b77659a841ae4a,34,40),(0x58419cec49dfd8d749ffa,34,48),(0x2666c3fc2095382cea440,34,59),(0x91f2c284b5f01d1b83ea,35,39),(0x18e0aceb6391186601a94,35,40),(0x160b024aeee5b82e58e3a,35,42),(0xc9bd5c675b3df5abb222,38,51),(0x2ed26c85717ee572f7c3,38,57),(0xb8dc625133578dbd9ea2,39,45),(0x40940d75b2ed3a73b6f2,39,49),(0x18d2b3f0eac351ee8fa0,39,53),(0x4897b58ae91852cfed4,39,59),(0x1b3aa7a58628ed3f7995,39,60),(0x1daf1df8003dac00331d,40,59),(0xc3b62c832acb46c667e,40,61),(0x2b7139964bcf75ea0a4d,41,51),(0x25af8dc81fd8d3725ecf,42,51),(0x3f7ba564f0b5a7d7b295,42,59),(0x6462a4fdb5934819edb4,42,60),(0x6717799e334be24ace170,43,43),(0x178f29afe35c6ec1e314e,46,58),(0x1606459a3ee5e0aa62263,47,59),(0x3be485c8bbda695cedafb,48,48),(0x17314f770c5a659de3666,52,53),(0xd5992b1dce7c769e4c73,56,56),(0x76271ac017a7eee5d26e3,57,57)]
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
theorem conclusion : AffineWireTree.Solves t12696 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12696

namespace W113Vega13.C00.N12698
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12698
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12698.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x5c855,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x31760,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x18cc8,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,21283,0x110101001102,[.raw 2 0x35ddf5f 8 0x137020134022204]⟩,⟨2,29062,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩,⟨2,0x2331e,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13902013a02]⟩,⟨2,47372,0x1001010110012,[.raw 2 0x1f775f7 8 0x134022204013702]⟩,⟨2,74993,0x1001010210011,[.raw 2 0x1f77df5 21 0x134022204013c013a013801370132012b0223020f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12698.length) := [(2324,0,0),(2481,0,1),(2259,0,2),(3556,0,3),(5037,0,4),(3734,0,5),(2729,0,6),(4231,0,7),(3696,0,8),(1902,0,9),(3542,0,10),(4066,0,11),(3483,0,12),(2105,1,1),(4626,1,2),(3485,1,3),(2382,1,4),(3497,1,5),(4210,1,6),(2902,1,7),(3525,1,8),(4767,1,9),(3697,1,10),(3155,1,11),(3240,1,12),(0x24e6ce,1,51),(0x4b9d1,1,59),(2523,2,2),(3519,2,3),(1710,2,4),(3412,2,5),(4271,2,6),(2896,2,7),(3439,2,8),(5533,2,9),(3524,2,10),(3386,2,11),(3410,2,12),(1787,3,3),(3556,3,4),(3525,3,5),(3492,3,6),(3599,3,7),(3558,3,8),(3474,3,9),(3565,3,10),(3595,3,11),(3549,3,12),(99865,3,14),(58652,3,17),(0x2464e,3,23),(0x1e5a34,3,26),(39002,3,38),(0x21fa9b,3,45),(0x159679,3,46),(0x43eb34,3,50),(0x26ceda,3,52),(0x140c00,3,53),(0x27ec15,3,57),(2821,4,4),(3773,4,5),(2778,4,6),(4112,4,7),(3709,4,8),(1223,4,9),(3437,4,10),(3557,4,11),(3714,4,12),(1592,5,5),(3470,5,6),(3744,5,7),(3152,5,8),(3398,5,9),(3538,5,10),(3287,5,11),(4164,5,12),(2087,6,6),(2905,6,7),(3517,6,8),(4367,6,9),(3609,6,10),(2885,6,11),(3515,6,12),(2037,7,7),(3735,7,8),(2827,7,9),(3472,7,10),(4306,7,11),(3308,7,12),(1605,8,8),(3402,8,9),(3587,8,10),(3336,8,11),(4139,8,12),(3068,9,9),(3582,9,10),(3594,9,11),(3235,9,12),(0x5b896,9,56),(1724,10,10),(3420,10,11),(3628,10,12),(2278,11,11),(3846,11,12),(0x2d13cd,11,35),(1231,12,12),(0x46d45,16,35),(0x1988c,17,35),(0x508c1,26,29),(0x26d12,26,34),(0x51576,26,43),(0x352a9,26,51),(7191,28,35),(0x145177,29,35),(0x1d044d,29,50),(0xa46ef,29,53),(0x166215,29,58),(71305,33,51),(0x5aaeb,34,44),(0x529cd2,34,48),(0x281e97,34,50),(0x1a6cb2,34,52),(0x6ab33,34,58),(0x1cfb4e,35,37),(49939,35,41),(0x180532,35,46),(0xddfca,35,47),(0x7317d8,35,53),(0xed2c6,35,58),(0x246bcc,35,59),(0xefd5a,35,60),(17625,39,48),(23767,39,55),(0xcb3bd,43,45),(0x11611f,43,48),(0x70923,43,50),(0x41d83,43,53),(0x10899e,44,51),(0x1ddbd3,45,51),(0xa03c9,45,54),(0x1042f5,45,59),(0xc7c7b,45,60),(38039,46,48),(0x2abf0,46,50),(0x99930,46,53),(0x100115,48,54),(0x1326a0,48,56),(0x873b2,48,58),(0x76023,48,59),(0x9ab63,48,60),(0x382c53,50,51),(0x1cecc,50,58),(82207,51,52),(0x4e3c67,51,53),(0x42c35,51,55),(0x1f8b8f,51,58),(41975,51,59),(0x1f1a6,52,59),(54052,53,55),(18891,53,56),(0xe2d8c,53,59),(0x1ac21a,54,58),(0x33018,55,58),(0x1964c,55,60),(0x2676d,56,60),(0x1efb7,57,59),(0x18ed5,58,58),(0x17a65b,58,60),(32763,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(336,![38,-30,-35,2,37,0,-30,29,0,-40,-3,27,6]),(1642,![14,-10,-26,0,34,5,2,-5,5,-40,2,-24,1]),(356,![26,37,-26,0,-16,18,-1,-5,18,7,-40,-1,6]),(334,![7,-11,1,0,-17,-4,40,9,-4,0,-7,-18,-7]),(360,![10,5,-2,0,2,-23,-4,13,-23,3,-3,-8,40])]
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
theorem conclusion : AffineWireTree.Solves t12698 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12698

namespace W113Vega13.C00.N12699
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12699
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12699.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x297ac5ad5c1ad21b4bc8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x10754ff80d2222d1f5bca8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x1082341129e63e6706809a,0x1001010110002,[.raw 2 0x1f775ff 10 0x13c0222040137020104]⟩,⟨2,0x18db455156a218493b8de,0x110101001112,[.raw 2 0x35ddf57 10 0x137020104013c022204]⟩,⟨2,0x5f86ba9dba68e53af2636,0x111201010001,[.raw 2 0x357ddfd 35 0x553c053a23384b3705360a350a32192e01261e2301b4223e1d460901a51b0133020104]⟩,⟨2,0x309f42fea48946761316e,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩,⟨2,0x7876608f2c76da4bb3bf4,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x1bf8ed535b89fa9e74040,0x1000100211100,[.raw 2 0x1fdfd5f 12 0x13202013a012d012b022208]⟩,⟨2,0x136dadc5e47faeb825e1e,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x2fba55020315262f34af0,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13902013a02]⟩,⟨2,0x1216ee080032159e11250,0x1010010200111,[.raw 2 0x1df7fd5 31 0x463923380f33643205314130462b012a01dc233c22141d0c19018719013a02]⟩,⟨2,0x74e291396592ed042848,0x1010012000111,[.raw 2 0x1df7fd5 10 0x132012d012b06013a02]⟩,⟨2,0x31a6e5355e5b1cfd48b80,0x110121000110,[.raw 2 0x35ddfd7 12 0x138020104013c0222020306]⟩,⟨2,0x3a157e8f149a540fb1a0,0x110121001110,[.raw 2 0x35ddf57 12 0x1380203020106013c022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12699.length) := [(0x3e0b106690e53b3044914,1,39),(0x3461491f180b3d26dcc24,3,13),(0x1b59d38c81afcbfd75662c,3,14),(0x3222d80a242162ff74c78,3,31),(0x46a4daec5b9174ed0150c0,3,33),(0x14efb3a182344871601ba,3,38),(0x2684b93216ae704dd5934,3,40),(0xac3e0e4644595da784b84,9,32),(0x25dcf9c2d3aa22e20c8dc4,13,35),(0xe48d3c6e743d23b7c88b2,13,59),(0x372d3bd035ac15b3d334a,14,48),(0x1065d1553a10c1c0167a88,14,55),(0xb7fa2f0d221e3645ac8aa,15,51),(0x1306c91d505086c9148854,16,50),(0xc71989ca61938b767982,17,58),(0xef7d93ee563151a9e0886,19,50),(0x151c4021eba9df5dca9e4,20,35),(0x14f1e9b2be6ca85af6424,22,22),(0xb5f9c45f108ae5250361c,22,29),(0x5537e79e592b1b9b98b86,22,45),(0x1568d9f8b8dcbef4d0b40e,22,53),(0x19660530f84bd3cbcc50b8,24,35),(0x17998358d176cdff02202c,24,51),(0x107d92e492535dc7ca267c,24,54),(0x76038bdd36965409c3dea,24,58),(0x135aa7f8e30bb08497a888,25,34),(0x4587429065641cfdb8b36,25,51),(0x25aff58fc299fdf5d92ba,25,57),(0x360911b0397875dab279c,26,29),(0x36cf504b11beb417038ee,27,54),(0x13269948c79ec69053e02,27,55),(0x9586d72342b16c4c04940,29,29),(0x1c04abd0017cc644b1744,29,32),(0x1fd1e66b51b695593b8ae6,29,44),(0x5d8d50abd234ad4e12752,29,54),(0x167aacd8a52afce4daa288,29,55),(0x201e7bd4b47114c070e4f8,29,58),(0x9b84d1d176af3dbd60e98,30,51),(0x57782c7215e79c89091fa,31,46),(0xa98df221700aa2663d5d0,31,57),(0xb1f956c4b4d79ebc11874,32,34),(0x14e7ec07fba35b237daba0,32,51),(0x4978d7f6a9913251aad9e,32,58),(0x6203b01be4bb92a9c833a,32,59),(0x4c9b346f1fd11eae961ce,33,46),(0x798977bc09b4a960232e,33,59),(0x96edc77ddcf08d2d56b0,34,41),(0x19b89a0bc96b34cda472e,35,39),(0x6ed0d16d8aaaf03e9ded0,35,40),(0x57e9ab07b8a34d9ce75ba,35,41),(0xce2fbd933b7c781cbfc3e,35,57),(0x16d59b0d4a38f1ef7af0a,38,51),(0x6919c6a2f279fd75ea7,39,39),(0xb7a1336ba09d497c3a94,39,44),(0x363cbf96429e36bd424da,39,45),(0x5e29db31891415628987,39,52),(0x10e07c284b8a5a197b2a3,39,53),(0x297e9eaf27a34182956e,39,58),(0x8cee7aecd6fad52ab36,39,59),(0xc0532f28e775d9a0a358,40,48),(0x97b3029282a9eeaa6bb,40,57),(0x67a50b5ab13eb44d3042,40,60),(0x2f490221aacae0113327,41,50),(0x401aad3f3d0be434d0342,43,43),(0x9e8a66d063c94fc0dcbf2,43,52),(0x19bc464055abbc46b7f88,44,51),(0x941fadef28d85bd0a6cd8,45,57),(0x209d3b56a08b3ba3a91adc,45,59),(0x8dc632b367fb75687727e,46,46),(0x1172ff931d4d5927c3ec25,46,52),(0xefdc90733ab7cad23ded6,46,57),(0x1c7f481b907060db9fefca,50,58),(0x2548812fb7ca6ac69aa061,51,56),(0x11ebfc14edde1182a7d276,52,59),(0x4b40ec579f8baaf4c08ec,53,55),(0x6253dd36c0edb83e7b7f5e,53,59),(0x5fb33d754acdf391bef42,55,56),(0x102a7f1498295914ccb247,57,57)]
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
theorem conclusion : AffineWireTree.Solves t12699 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12699

namespace W113Vega13.C00.N12701
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12701
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12701.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2b1bb,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x34126,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x2ed94,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x19841,0x1001020111001,[.raw 2 0x1f7f57d 8 0x13a020138020104]⟩,⟨2,1105,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12f020138020104]⟩,⟨2,0x1bfcc,0x1102111000,[.raw 2 0x3f5f57f 10 0x139020131012e012d06]⟩,⟨2,67251,0x1001010110012,[.raw 2 0x1f775f7 8 0x134022204013702]⟩,⟨2,1222,0x1001020110011,[.raw 2 0x1f7f5f5 10 0x1340222040138020304]⟩,⟨2,8814,0x1010010200111,[.raw 2 0x1df7fd5 14 0x132012d012b0222080139020b04]⟩,⟨2,48039,0x1110010200111,[.raw 2 0x15f7fd5 12 0x131012e012d022208013902]⟩,⟨2,159,0x1110012000111,[.raw 2 0x15f7fd5 10 0x131012e012d06013902]⟩,⟨2,26254,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩,⟨2,46256,0x1001010200111,[.raw 2 0x1f77fd5 12 0x131020139012e012d022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12701.length) := [(3408,0,0),(5910,0,1),(6343,0,2),(6423,0,3),(6416,0,4),(6499,0,5),(6385,0,6),(6417,0,7),(6449,0,8),(5890,0,9),(6194,0,10),(6280,0,11),(6243,0,12),(3248,1,1),(6345,1,2),(0x521717,1,3),(6386,1,4),(6480,1,5),(6331,1,6),(6473,1,7),(6402,1,8),(6558,1,9),(6374,1,10),(6314,1,11),(6491,1,12),(0xf1035,1,47),(0xe54ac,1,49),(0x1765b3,1,50),(0x2c1f50,1,51),(0xd8237,1,55),(3038,2,2),(6406,2,3),(6523,2,4),(6408,2,5),(6421,2,6),(6406,2,7),(6391,2,8),(5967,2,9),(6689,2,10),(6399,2,11),(6146,2,12),(3164,3,3),(0x19e1ab,3,4),(6298,3,5),(6405,3,6),(0x18c7ca,3,7),(6345,3,8),(6529,3,9),(6385,3,10),(6439,3,11),(6390,3,12),(0x250ca7,3,34),(0x246a24,3,46),(0xf95c0,3,48),(0x95e3b,3,52),(0x1310a1,3,53),(0x118565,3,56),(3172,4,4),(6318,4,5),(6281,4,6),(6491,4,7),(6308,4,8),(6640,4,9),(6112,4,10),(6340,4,11),(6653,4,12),(3148,5,5),(6498,5,6),(6193,5,7),(6403,5,8),(6225,5,9),(6622,5,10),(6512,5,11),(6112,5,12),(3202,6,6),(6305,6,7),(6463,6,8),(6171,6,9),(6489,6,10),(6354,6,11),(6204,6,12),(3183,7,7),(6264,7,8),(6885,7,9),(6063,7,10),(6375,7,11),(6672,7,12),(3216,8,8),(6247,8,9),(6568,8,10),(6447,8,11),(6166,8,12),(3335,9,9),(6302,9,10),(6328,9,11),(6979,9,12),(3248,10,10),(6354,10,11),(6021,10,12),(3141,11,11),(6345,11,12),(0x118a6f,11,50),(0x94c54,11,57),(3501,12,12),(0x70011,13,35),(40878,15,34),(0x579af,16,34),(0x50d78,16,35),(55660,16,57),(0x46169,18,34),(46807,19,57),(0x84d3d,20,35),(0xf87c9,24,35),(32004,24,57),(0x54cc2,26,35),(0x11df49,29,34),(45123,29,44),(0xaea0f,29,48),(0xf1cf0,29,50),(0xe8f46,29,53),(0xbadb5,29,57),(0x1c476,31,35),(0x558f6,32,34),(0x15db72,34,34),(0xe3efe,34,36),(0x29b51,34,44),(0x1c871,34,46),(0x1e8af2,34,57),(14248,35,38),(4962,35,39),(7111,35,40),(0xfa503,35,46),(0x11cb1f,35,52),(0x340dad,35,53),(0x283c7,36,50),(4153,39,44),(85612,39,45),(6310,39,53),(3889,39,56),(1210,39,57),(0x8b72b,43,53),(0x23734,44,55),(0x285cc,44,57),(0x1458c3,45,47),(6333,45,55),(0x131375,46,50),(0x89196,46,53),(0xa62f7,46,57),(8360,47,48),(0x146a7a,47,53),(0x18dd6c,48,51),(0x21a592,50,51),(0x221f6,50,52),(0x1f676,50,57),(0xf6995,50,58),(0x4274c3,51,53),(0x1329d4,51,56),(0xf6632,51,57),(0x3db4e,55,56),(0x10a0fb,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(5169,![1,-2,-4,1,2,0,0,2,0,-4,1,0,1]),(513,![11,-18,-40,8,25,-3,-4,23,-3,-36,7,-3,6]),(14596,![2,1,0,-1,0,0,0,0,0,0,-1,-4,0]),(1150,![25,20,-13,-22,16,-40,19,-17,-15,11,26,29,-12]),(581,![40,-30,-29,4,23,-5,-5,15,-5,-27,-16,-6,11]),(638,![16,-10,11,-3,-14,12,12,-21,12,-37,21,4,-40])]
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
theorem conclusion : AffineWireTree.Solves t12701 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12701

namespace W113Vega13.C00.N12702
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12702
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12702.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x35db338da04095dc59e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x4c146831ddcf7b72db4,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x13dc7129ca4b34184aa,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0xa8932147bdb26ded4a,0x1001010111200,[.raw 2 0x1f7757f 10 0x13502013a012f012d06]⟩,⟨2,0x1c010538bbaebc67cc,0x110102000110,[.raw 2 0x35dffd7 25 0x13a02053914370f350f34053301281423021a0a191e032d15]⟩,⟨2,0x288db5b6d8493f189da,0x110101000210,[.raw 2 0x35ddff7 10 0x13a020135012f012d06]⟩,⟨2,0x1dd89348098a7466aa8,0x110101001120,[.raw 2 0x35ddf5f 10 0x13a0203040134022204]⟩,⟨2,0x8088a2a4642a9f89f2,0x110120100100,[.raw 2 0x35df7df 10 0x1380222040134020304]⟩,⟨2,0xdb2fee08dbb8327a44,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13302012902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17]⟩,⟨2,0x1d5c3da20f960838ca2,0x1102111000,[.raw 2 0x3f5f57f 10 0x139020131012e012d06]⟩,⟨2,0x1cf14976ad319abf54,0x1101211000,[.raw 2 0x3f5dd7f 12 0x139020131012e012d022208]⟩,⟨2,0x1354675412442de3fe,0x1000100211100,[.raw 2 0x1fdfd5f 14 0x132020139012d012b0222020b0a]⟩,⟨2,0x2ccedee2e565a6ee8a,0x110101211000,[.raw 2 0x35ddd7f 12 0x139012e012d022208013102]⟩,⟨2,0x513722d771dd9e8398,0x110110200100,[.raw 2 0x35d7fdf 16 0x138022204013a0134012f022302030a]⟩,⟨2,0x940aba2160fa080eda,0x1010010200111,[.raw 2 0x1df7fd5 14 0x132012d012b0222080139020b04]⟩,⟨2,0x13de213d934e9c5ee3c,0x1001010110021,[.raw 2 0x1f775fd 10 0x134022204013a020304]⟩,⟨2,0x1d94ed6e302caa81d42,0x1001010200111,[.raw 2 0x1f77fd5 12 0x131020139012e012d022208]⟩,⟨2,0x298e18a9752393de42,0x11201010011,[.raw 2 0x3d7ddf5 31 0x53a0a39053805360a3519321430142b1423181d0419021532190133020b04]⟩,⟨2,0x96781f776aa6c0c86,0x11201011001,[.raw 2 0x3d7dd7d 14 0x13602013a013401330222020b0a]⟩,⟨2,0x6db25930ee2ede87ee,0x111001210011,[.raw 2 0x357ddf5 29 0x12902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17013302]⟩,⟨2,0x1ce37c6575d28c63f0,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩,⟨2,0xeb78c5b51bbc01ee2,0x111201011001,[.raw 2 0x357dd7d 14 0x136020b04013a01340133022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12702.length) := [(0x3fd633c515d51eada44,3,33),(0x2e683d1365f2d23a44,3,38),(0x101e87c8c0916a97a7a,3,39),(0xaf1169519ba4c1d31e,3,40),(0x5a81fcbbe5af104904,11,17),(0x152695a45fb2f4c6df0,11,26),(0xf10add3c6a98240878,13,14),(0x1219ff58c78969a834,13,22),(0xe0584d701a9ee41b3c0,13,35),(0x456a50f1b7b7d6dd7c,14,14),(0x36eb7174314171e0bbe,16,50),(0x8ca61324c13e4c6ecb0,16,53),(0x45c2374de4f0166983e,16,55),(0xb84e07edbe4b82abbc,17,34),(0x3e2e2238f1ae244d2e8,18,53),(0x195f429f8d44e3584b6,19,50),(0x1541d7779a7ba2f8ad0,22,26),(0x908fff46416126d726,22,45),(0x22684293f15af5c5bdc,22,48),(0x3761e01fbee9bc6e8ea,23,51),(0xd1445d1cd3e557ac4cc,24,34),(0x6c0c9b167d8d6fae64c,24,35),(0x22840e5e9cca8dbae16,24,57),(0xd154cc4b2e54ac10a4,26,26),(0x2bfeba7a644781ef36c,26,34),(0x5431d8a9996a6833a8,26,47),(0xa621e5f68238f57ab34,27,34),(0x58c8a2ca11c68edbb88,27,58),(0xe5a8bf7d00b8bf3c5d4,28,34),(0x1cf54f45481a3a0390c,29,29),(0x22bd4c5ff71f95fe110,29,32),(0x8709c91db72d7fcf838,29,35),(0x195f429f8d44e3584b6,29,44),(0xbdc419e12114ae49aa0,29,55),(0xa727c3eb8e878d3f83c,29,57),(0x46ad102f973c871dfe,30,51),(0x21d85c596a3c850b384,31,46),(0x513524934a131fb3384,31,55),(0x7e79fb9d49da1cb8fc,32,34),(0x332fc48f9509f7208f8,32,46),(0x1cc796a8508e1a27058,32,47),(0x8ed163177e9bb5e1186,32,51),(0x3bce3239aa462d1f494,32,57),(0xca0606762227c31fd88,33,34),(0x13c5b3311efbfdd6bf2,33,46),(0x2c1c6c0ba5da4087b2,34,38),(0x5cda9c026f3439dd4,35,38),(0x18b38c3ecb335c7e5ee,35,39),(0x22df6d38fad3e05c276,35,41),(0x2f21efccf3fdb14d0a,38,46),(0x1fbb494d2604d41140,38,51),(0x9f78ac6673acf90f63,39,45),(0x35d6f7d969e5fb6a10,39,53),(0x1cddb9cc5e1d271a9a,39,55),(0x186294a731ad9f7f26,39,57),(0x8e5f745c2897122a30,39,58),(0x7c7606d5c950c2fd0,40,46),(0x4b3c0fbbb55360643,40,48),(0xa221c40b125706961e,40,53),(0xa2af1e308061baef1,40,55),(0x56cc60429f3ccadef7,40,56),(0xbe99d16212efaf4e8,41,50),(0xf6f854f46d9c99d77,42,58),(0x169193398a6e42978ba,43,43),(0x21cf5840189533f98ed,43,52),(0x152ec050a86b143f503,46,46),(0x896ab8aecaba6b5c2a0,51,51),(0xc455d4e01ac13e80e19,51,56),(0x30e5837466d402ac6b6,56,57),(0x82196833d381bacef30,57,57)]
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
theorem conclusion : AffineWireTree.Solves t12702 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12702

namespace W113Vega13.C00.N12706
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12706
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12706.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x75774d532eb92f81c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x4a07ab434ab9345c8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x4c6b4584ff8e9e09c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x708c19efad55b9e5c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x4e9741df51d692ac,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x156907b57d7284278,0x110110001120,[.raw 2 0x35d7f5f 10 0x13b020138012c012b06]⟩,⟨2,0x28098d685bf977b5e,0x110210001110,[.raw 2 0x35f7f57 10 0x13b02012f012c012b06]⟩,⟨2,0xa9a61ab080aa942,0x120110001110,[.raw 2 0x37d7f57 21 0x13b020f3a05390537052f052c052b061d04190a11]⟩,⟨2,0x39f15c3eda91f963c,0x1001010110012,[.raw 2 0x1f775f7 8 0x134022204013702]⟩,⟨2,0x17172202298e194ec,0x1011010001211,[.raw 2 0x1d77f75 10 0x1390130012b06012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12706.length) := [(0xc72d44db6c3216b8,9,39),(0x2e46aa13d3d8228308,9,49),(0x99d314e4851a298b4,13,55),(0xc77eb9f95ece19830,13,56),(0x92578334520422a4,13,58),(0x12489eb210fd06a90,13,59),(0x8dfb63d24bb192f24,14,55),(0xc10d4cb17cf00145c,15,56),(0x3d0bc61979433e1a4,15,58),(0x5e586f6168c407f44,15,59),(0x328ee666bd568acb0,18,55),(0x4f8377a4f1d14f98,20,29),(0x951c1ade3ab759f96,20,59),(0x8cafc1c62a5137d80,21,35),(0xac8dc501ba1a63814,21,59),(0x12af242b64ed9a2f0,22,59),(0x8c58320e85b656020,23,35),(0xf7108ec37838eab70,24,29),(0x1877a5c9ea573a17e0,24,35),(0x19e5ff9af7bdfaa24,24,51),(0x2b4864d4e5a1071c8,24,58),(0x6f0e149b5cfeb0b48,26,35),(0x21a55447797c5840,27,35),(0x72776ef4a84250a4,27,56),(0x2369b3bd4d2f95b26,28,54),(0x2b310e650381b810,29,39),(0x2d493ae8dcf3892ff0,29,44),(0x2681612cfeb45e17b0,29,48),(0x3c3a6914496d6f4,29,49),(0x514387c95b7baaac0,29,51),(0xf7ed514655fcdbb9e,29,54),(0x5e443ef8f8035aa0c,29,56),(0x145716529e497d0710,29,57),(0x672ef42c860e2fbac,31,55),(0x335ef858c77f8b914,32,54),(0x8cbb0232039c9198,32,58),(0x32cc5267dc3e2200f0,33,35),(0x48d3bf006fce23f04,33,56),(0x7aa468ce3eae3a05a,33,59),(0x7bb27a1d1501d6e26,34,54),(0x3c55a2212f8d9df0,35,38),(0x4156392bfe77f8f10,35,41),(0x4570c9eac29821390,35,42),(0x46aaf5b3fbe04e62,38,56),(0x9029eb019335cac3,38,59),(0x1cf5cfee8250dc6,39,39),(0x2c4b40c3da98e706,39,45),(0x51e8f63fb5c2cb28,39,49),(0xc0e22c0f3f0e1cee,39,55),(0xff83e5312f77fc3a,39,57),(0x832f60507c119cf4,40,48),(0xb2b46f4bd74960b6,40,50),(0x10b360e67ca8a5372,40,54),(0x3bfefaeba5806436,40,56),(0x15af35382b897784e,40,58),(0x57794e11bfadfa,40,59),(0x151e73466625c6048a,43,43),(0x19f2fb70e8dc0b1150,43,45),(0x310fb1e70d461fe1e,43,55),(0x18d1daec4719a05412,44,46),(0x4f92590fb350101aa0,44,51),(0x212e974d22fa229772,44,58),(0x3c6f5a23687af1b24,45,51),(0x2a73caf71baab8acba,45,55),(0x127e52b0b9907fc0dc,45,56),(0x3b367a5e0f3da4f88,46,46),(0xee38424f08d7065f2,46,50),(0x75c0ec5aaef633d150,48,51),(0x8c548c8ad762df7af,48,59),(0xa04387d345f24cabe,50,57),(0x6ddd696e2ce9c9e530,51,53),(0x14af61401dd973696c,51,57),(0x1a161bb03ebef478d0,52,58),(0xf6f42e9129bffa52,53,54),(0x1826be1697b385c600,53,56),(0x2dc83af34431c6d65a,53,58),(0x714a14530d96a651f,54,56),(0x15ac576364d5b8b76,54,57),(0x1118ae1b2d9c959257,54,59),(0xc0f0e21f118bd0642,55,56),(0x189d31fe97b57a48,56,57),(0xd6ae97cf321b81e5e,57,57)]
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
theorem conclusion : AffineWireTree.Solves t12706 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12706

namespace W113Vega13.C00.N12708
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12708
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12708.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5575c48d6dbc9ef740ab4,0x1001010121100,[.raw 2 0x1f7775f 19 0x13502013c0138012e022d06240223021d050f]⟩,⟨2,0x62ffba008e4ae51349400,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0xb8273dc91fc905819ac8,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x1fc1bcb00aa21d8d04948,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xa05e2a9fe3cc0a7514994,0x1000010121100,[.raw 2 0x1ff775f 22 0x13c02012a01290128012701261421461d141a01af11]⟩,⟨2,0x87c761f3acd778d46f1b4,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x13c676bc01b4c95fa3714,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020139022404]⟩,⟨2,0x719bb7726b39d110af10,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0xab768e1e2c38636f8bdc,0x1001010110012,[.raw 2 0x1f775f7 8 0x134022204013702]⟩,⟨2,0x80aa3ad3b0f33cc3e94c,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x13b020130020b04]⟩,⟨2,0xe2007d2e1d3870295de8,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x2dfc0031eafd7d1f2978,0x1001011021011,[.raw 2 0x1f75f75 23 0x134020304013c023a01390233012d012c0222021d0211]⟩,⟨2,0xbcfe04b7a4ca598daa00,0x120011001111,[.raw 2 0x37f5f55 17 0x12d0203040a3a05390a33081d0219050b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12708.length) := [(0x809bde6b8934f8af8b8e0,3,13),(0x760ff732ba3c7c939e6b8,3,21),(0x25f7032e7320cac5d8758,3,25),(0x274fdf59067918ebeb6990,3,26),(0xaaed52f7d20544bbbafd0,3,33),(0x259f7047bcccb36d92e4c,3,38),(0x1d7cb43804dff17cbd28,3,39),(0x50d9786454dd58007fae4,3,41),(0xa44c8291f326ed44f219c,13,57),(0x8e0937ba9f530a2187da0,13,58),(0x76bc4b8a25a4806e38ec,13,59),(0x77430bebfed01efa1b798,14,43),(0x5610fc4662c23e8d00b50,14,45),(0x48d9baf78d40c34fee240,14,57),(0x2b24aa58a1151d607818c,15,51),(0xa2176860a5bfa96e4790,16,55),(0x507d1e466a8409a7327b8,18,57),(0x5440656618c8cb7bad4c,19,57),(0x7b363cff5caa3bb054750,20,35),(0x86a585187c505866d2398,23,35),(0x4a8a6658b465a20c0df78,25,43),(0x1b4cfb410d42aa4d741080,26,35),(0x26d70c23ecaecab2391318,26,51),(0x68ae7276c47ffd95454ac,26,57),(0x5c5992a0873cfd1d102d0,26,58),(0x989cb2cc5ca6395f51d10,27,35),(0x1d3c335803dcd24d2fc33c,27,51),(0x216d67c8c92d6edd8,27,59),(0x8692fc835f35907a4cfc0,28,29),(0x22b6fc1c731d1e746e2c0,28,56),(0x13aae6cc91f074242e9730,29,29),(0x9206bed4110707df17dd8,29,32),(0x1698f4f4202726ffdde08,29,39),(0x3e317bd593ad56348b920,29,51),(0x91d021ab81e753bc76d24,29,59),(0x8acea997860bfd25f2068,30,51),(0x14615241aac3c6290acc8,30,55),(0x3f73d9ebe18a2c1165cf8,30,56),(0x7a3bdd9080e40c3edca40,31,35),(0x2c8c35c7800f99b68ba0,31,39),(0xd729a84dc62319a0e7154,31,55),(0x1f2d5398731e257566508,31,57),(0x7bbb8df671a7d7f42613c,31,58),(0x987921944352f0218c658,32,46),(0x11cc462820c898c83bb0,32,50),(0x7480d946b63a5b6b876dc,32,56),(0x2907ff93bb53736156cc30,33,35),(0x579bcec3b3cc22746c45c,33,46),(0x1545030878ef6856497708,33,51),(0x16d87d9c6f39f927ef7914,33,56),(0x71c648709329466803b4,33,58),(0x73f4b580052183895f9e8,35,38),(0x211c60ef4d857b984f230,35,41),(0x508cf6c1d1a62a07e1ca0,35,42),(0x62d75189f7b8860983d06,38,51),(0xd2d8dce37417c0ab9ec,38,57),(0xd62e3818205e756292b2,38,58),(0x61c87f0d3e6c34db071,39,39),(0x1aa0ced6b4bb1ae26f45,39,44),(0x1980a2264414c6245181f,39,45),(0x69d57b77c0337977b40c,39,48),(0x91a0608520420bc95731,39,52),(0x4994cf5f7f51f5e3413e,39,54),(0x1e6335e5aa044eb3148f,39,55),(0x2bcf27d49f8efbf73dfe,39,56),(0xd751702795129d2d31d7,39,57),(0x42403c49a024938a0b5a,40,43),(0x3ba33e3b2fde192f84d6,40,52),(0x1ce56edb5e472beb86962,41,51),(0x262d4695275f2bb20fba2,41,56),(0x56d8a97fca776152f890,41,58),(0x2a56e31f2afd44820f38,42,57),(0x20cdf0a6172a5d3e29bf0,43,43),(0x1c08dbaa3b2b62cf2e5de,43,52),(0x7093067254da882e42ed4,45,55),(0x163069d458f14ad542312,46,46),(0x543b1dec7b95608d3d9e4,46,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t12708 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12708

namespace W113Vega13.C00.N12709
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12709
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12709.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x27dece58beadce42ea,0x1000200111100,[.raw 2 0x1fff55f 8 0x13202013c020704]⟩,⟨2,0x617b51d1adc4b320a,0x1000210111100,[.raw 2 0x1ff755f 8 0x132020704013c02]⟩,⟨2,0xaeea92cea63ab786bc,0x1002010111100,[.raw 2 0x1ff755f 6 0x13502013c02]⟩,⟨2,0xf04d2ca4433c9afa6a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x811ae7308b5dc148d6,0x1001010111200,[.raw 2 0x1f7757f 10 0x13502013c0132012d06]⟩,⟨2,0x8584c733b925640eec,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13202013c0135012d06]⟩,⟨2,0x145cea16fa759d7ff5a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x317277f1059e18618,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020139022404]⟩,⟨2,0x167b5e77867ff747d0,0x110101000211,[.raw 2 0x35ddff5 10 0x13c0132012d06013502]⟩,⟨2,0x5dcb01aef71da7b5ba,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x24b5d6f7c20d6e179a,0x1000110201100,[.raw 2 0x1fd7f5f 34 0x133023239322d032908b8233c20281e028a1d281c3c1a281614152813320d05fd1b]⟩,⟨2,0xa1074907159a3a8092,0x1001010210011,[.raw 2 0x1f77df5 14 0x134022204013c013a012c020308]⟩,⟨2,0x3886e0c011dba37acc,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x3b73865b2bfa869998,0x1000012110100,[.raw 2 0x1ff75df 12 0x13a0134012c06013c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12709.length) := [(0x7a35337fae0ef8b3e8,3,30),(0x431ccfaf9f28323040c,3,33),(0x5a5efcadd663549484,3,38),(0xc51b824422d152856,3,40),(0x4612d0b8da59362c4e,3,41),(0x14f4cdd3fe4429f7c8a,13,55),(0x410765f859b6e55b454,13,56),(0xb57f67eeee52261c28,13,57),(0x26e35ac8afb4ad6db84,13,58),(0x2774972e606a28eeca6,14,45),(0x1b4d4a4d4200caed028,15,51),(0x7abb13510d62415960,15,56),(0x2ed2cab571100f2b04,16,55),(0x3a868f066c52d1ccd8,17,57),(0xfbfc39bf96e00e948,19,57),(0x109ccdc2c311e01d89c,20,35),(0x104ab0fe0294e55f538,21,51),(0x3ad28d2713ff6b17a8,21,57),(0xc235c0085cbc89a664,23,35),(0x316337d8ecb43ea0f6c,24,51),(0x1297ddd56aa77f417fa,24,54),(0x292058115190a6d44e6,24,60),(0x92e643265fae116e58,25,57),(0x6c8ca07e32c9708a1e,25,60),(0x2c4a4c08b66fb1b2af0,26,35),(0x4753333c472606b96f4,26,51),(0x31a3831eb627268e330,26,56),(0x17cef2aca0ca45efd4a,26,60),(0x138e57d03a3c4549298,27,35),(0x1c93254536a95c0eb0e,27,51),(0x188e0ff2f5936cc9a9c,27,60),(0x4a6674541c2eb3f8fc,28,29),(0x2008d396b73d19bddc0,29,29),(0x1cc40db254021d0ec58,29,32),(0xd75280b4a11d3a9620,29,54),(0xf9de840a54f55d014,29,57),(0x8b76a5a008a687680,30,54),(0x8c94efd3ba656a2e30,30,58),(0x20b191b4e43f02d87dc,30,60),(0x182f5f998b179901a0,31,45),(0xed1c0748ff184b9986,31,58),(0x6168526bfcb5b34b8a,32,46),(0x34e1de9810e1dc982cc,32,51),(0x9b0779446da2f4e316,32,54),(0x1693aabd622e90cc262,32,56),(0x77a763564e7e0e4e800,33,35),(0x3c64e935178e80d669c,33,51),(0x1bb59d42ee7b6e31cf2,33,56),(0x4d8ae92fcdad297112,33,57),(0x7732aedb7b183e770,33,58),(0xd1d8e09de04b33caaa,35,38),(0x3dca5ce5cc1719bb62,35,40),(0x70deeb8d74f198cdd2,35,41),(0x6a4055b833e11d5b44,35,42),(0x2cc4e7125a3cf53ff9,38,51),(0x3259a2540fdafeee2f,38,57),(0x22e026869abcb7fb44,38,58),(0xfd2b5bdc45b8cec,39,39),(0x2ca5a606af5846b598,39,45),(0x1e18a650aaf52a6847,39,52),(0x1e25ea533293f41876,39,53),(0xfefaa12e0ce8ce0f,39,57),(0x9468f80e7772354a7,39,58),(0x13335f88af52e796c2,40,48),(0x1ea53f6f0515325d44,40,52),(0x4023e5b9cc8e8004e,40,54),(0x3b1cab11a6f788201,40,56),(0x178b2f4f26a0c13f42,41,51),(0x317c8995e09ef0383,41,58),(0x92ab4a2171131daa6,42,51),(0x228ef7675ed953a5b2c,43,52),(0x231a57e276b2e7f1760,44,46),(0xa5a54e05b587526454,44,56),(0x1993d5398f96d642172,44,60),(0x39a1b6bfc4e1d4c90b4,45,55),(0xfc3ad5bf755f84f90d,46,46),(0xf046c2013950ff236c,46,55)]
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
theorem conclusion : AffineWireTree.Solves t12709 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12709

namespace W113Vega13.C00.N12712
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12712.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2d10c5016c86665872,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x30328ced5855e5102a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x2ad77506fea4fbf844,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x30b0cb7a85a7e27fbc,0x1001010120100,[.raw 2 0x1f777df 12 0x13c02013a0130012e022308]⟩,⟨2,0x7746b5b5fd88af29e,0x1001010110200,[.raw 2 0x1f775ff 8 0x13c020137020104]⟩,⟨2,0x7c954edf3e10dff46,0x111001210011,[.raw 2 0x357ddf5 33 0xf3b053901d22302210620081e341d0e1c081a0616081506130a0d01961b013302]⟩,⟨2,0x371f61d40c701d9bc,0x2011011000011,[.raw 2 0x3d75ff5 21 0x12b02013b013a0139013701330132012e02220311]⟩,⟨2,0x3f81182bec9a804fe,0x1000110201100,[.raw 2 0x1fd7f5f 33 0x133020f3b053901d22302210620081e341d0e1c081a0616081506130a0d01961b]⟩,⟨2,0x11b5bdcfedb8e4412,0x110101001211,[.raw 2 0x35ddf75 8 0x137020104013c02]⟩,⟨2,0x42559bfda00e20622,0x110011000211,[.raw 2 0x35f5ff5 29 0x12d020f3c053a1939053819360f3328320f31053001270a1d02184119]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12712.length) := [(0x864e7bb422aba2896,3,39),(0xcc33f4f8070ce6f86,3,41),(0xd416ea2845e6f66baa,3,46),(0x4d210d7a0a3e3bbbe8,9,27),(0xf68ac59903227ee7c,9,39),(0x257fca16a018e77172,13,57),(0x38dee866b59b4231c,14,45),(0x81bfef0e45d37758,14,57),(0x30fc7b3cbb02f28e4,16,35),(0x1139ce9243e30940ac,19,57),(0x7e325bbca6b693f14,20,35),(0xd79b9ac450e63b1c9e,24,51),(0xc3a580ff936891e48,24,58),(0xd9507d72cfb71f79c,25,51),(0x129a08dffff26b608e,25,56),(0x817dff5f7b75e63a8,25,57),(0xf57f00909242126968,26,35),(0x63aa1054e391c1e00c,26,51),(0xc877416cc1490f657e,27,51),(0x10dbfcfbeaa93d954,27,57),(0x7b987d35a4f6834ac,27,60),(0x14f61760a29eadc14,28,29),(0x2119aff04af8b5cd4,28,48),(0xe29b6e4aeae2bf450,28,54),(0x33096b1b4cfb3f9a70,28,56),(0x20dcc03f0b57bf3524,28,58),(0x333049716e6ab1dc70,29,30),(0x9c57e265975f9036ec,29,32),(0x1002aa91cbd7d2750,29,39),(0xaebf33f4502b86461c,29,48),(0x5184cab9d6f76de524,29,54),(0x18e342bf92b744cb7a,29,57),(0xd5b18dc37dc713a272,29,58),(0x87b6547129398062fc,30,51),(0xa9656b105d9ba5ffe,30,56),(0xd07564d4983365af68,31,35),(0xb06f6ad8a5a487f2a,31,43),(0x903be6bdb61eaee94,31,50),(0x11d30ef69e7b347b9c,31,55),(0x2b6ae5371c33e3d1a2,31,57),(0x37ea6f12c8d00d2df6,32,46),(0xdef4e8f8ab39159498,32,51),(0x1b5beca81dbc4252f8,32,56),(0x18cac365273cee43c34,33,35),(0x31ad9ec9ada9ff476,33,46),(0xd1028f1c43e8397118,33,51),(0x84a690cecb47df7bca,33,56),(0x2d249b9f5148d311d8,35,38),(0x67bac157106e1c0a4,35,39),(0x42b99900c597558c0,35,40),(0x1a38211413771c865c,35,41),(0x192cb8c425214fec9e,35,42),(0x9c79d3e92394e2e88,38,51),(0x80de9e9fb7b9adb1,38,58),(0x11a3a46cd0c7b78e,39,39),(0x499c716860463a50,39,43),(0x14db82bf1001095de7,39,45),(0x1500e9d9ee3a98475,39,48),(0xf46375ab1674d7b0,39,53),(0x78b3e44774fd50ba7,39,54),(0x84869feaf600c8f0f,39,56),(0x409970d452f909275,39,57),(0x1b8fb0ea06380ecde,40,48),(0x68c1e3b31eb06eb3c,40,53),(0x260b15e8908b9817a,40,54),(0x4d6d52afd24c045a2,40,56),(0x253a6268658ba794d,40,60),(0x1c95088ab67c81179,41,51),(0x7b15912fb5e34bb5,42,48),(0x8dd603f1a3e935c5,42,57),(0xfbf42fcf6d9cf966,42,58),(0xa46358401cbe4877a1,43,45),(0x3f4c34549502031ad2,43,52),(0x16deb8b6b81f1b5cc04,45,55),(0x4c7de15a61061dd815,46,46),(0x315881c9d2834d483f,46,56),(0x42bcc616eb28786a87,47,48),(0x54800d96cf7e7f4a1,54,56),(0x32aef4cae686ab79ef,55,55),(0x3a04afde6428be9859,56,56),(0x119eb4de2b15c8bad,58,60)]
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
theorem conclusion : AffineWireTree.Solves t12712 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12712

namespace W113Vega13.C00.N12713
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12713
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12713.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x15e9379fc347a294c89c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x2cfbeb7b70dd88aaa26,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0xaebb37c6c1c987eab52,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x4fdddbee04b38494168,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩,⟨2,0x28427cee205fcd0af28,0x100102111100,[.raw 2 0x37df55f 10 0x13c0135012c06012b02]⟩,⟨2,0xdb4b034bafa0824f87e,0x1001010112100,[.raw 2 0x1f775df 6 0x13502013c02]⟩,⟨2,0x3f09eb0015bea20c0da,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x8598e6e09cfedb249d4,0x1000110201100,[.raw 2 0x1fd7f5f 33 0x133020f3b053901d22302210620081e341d0e1c081a0616081506130a0d01961b]⟩,⟨2,0x1ac48a14d92cc4b0ac,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0xe676f4844e4dde5f36,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013c0135012c06]⟩,⟨2,0x34e53fc83d9d2b7063e,0x1011010001211,[.raw 2 0x1d77f75 10 0x1390130012b06012c02]⟩,⟨2,0x355c3611bdfc84036c,0x110101002011,[.raw 2 0x35ddff5 6 0x13c02013502]⟩,⟨2,0xa54d49ee33cccffdc,0x110101001102,[.raw 2 0x35ddf5f 8 0x137020134022204]⟩,⟨2,0x5edc808fdeb3b4278b6,0x1001012110100,[.raw 2 0x1f775df 10 0x135012c012b06013c02]⟩,⟨2,0x23c6a5d7c3e754124b4,0x2001010100111,[.raw 2 0x3f777d5 6 0x13102012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12713.length) := [(0x108898bb89b5287a07e8,13,57),(0x216a8f4c20eaf6ed2ccc,13,60),(0xfaf865f5a6ceaf843b8,14,35),(0xaf2ec131e0af14667e,14,45),(0xeb7674a91537103889c,14,57),(0x85d1872817058b22bd8,15,51),(0x4fae2508e4193bf2e0e,15,60),(0x2ddecb747ec76b8f55e,16,54),(0x1ce43f2385cab5046dc,18,35),(0x45cd52355dd70fbf818,21,57),(0x1944fe7039491c18248,21,58),(0x1b4dc089a22dd4747ca8,24,29),(0x4cf2167ffdc4ce94ac8,24,50),(0x3af883010b5c5ca89348,24,51),(0x201798aa3992a040100a,24,56),(0x305e9eaa1f7ebb84f86,25,56),(0xada05d85d1cf1befc0c,25,57),(0x487eb2d4f03854ba65dc,26,35),(0x132f415144725bb8d03a,26,51),(0x7d4c89c3df51e793910,26,56),(0x1605abcea0194f1cb436,26,60),(0x19156f79543c60ea454a,27,51),(0xe65925b7e57b682ce2,28,48),(0x34f421c644f26543c1c,28,56),(0xd7db05a8803a2cc61a4,29,29),(0x60eaf81a0bb03f2a978,29,30),(0x30e087305243020b3a8c,29,32),(0xf8cd99baa627ba9a08a,29,48),(0xf1502b273816a50fe6e,29,54),(0x1b0bb5dd1a822c72fae2,29,56),(0x254e2f34be376e224328,29,58),(0x32bfff97dcca0604204,30,50),(0x59c67f4502c616fdde,30,51),(0x67e938c44b2d76a824dc,32,51),(0x26db7ff735b5fbf5a86,32,56),(0x293f09b8209caf40ba0,32,57),(0x272454bfa607c3140f5c,32,60),(0xa47526788f857c524370,33,35),(0x3ee754882ffdcba3700e,33,51),(0x12a868efbce3341bc74e,33,57),(0x330117c727e4e1836d90,33,60),(0xebf88a80abdb2a293b6,35,38),(0x192a81fda1b5c0aa3b0,35,39),(0x2739622d04ab7fd0404,35,40),(0xaed96f4f34738894ffa,35,41),(0x42cf7edf02c78401754,35,42),(0x158744c07c6ef40335f,38,51),(0x60f9bddcf4c9660798,38,57),(0x55c8fedcd0ac108fc,39,39),(0x7fe1c8be593ec1333f,39,43),(0x1f76cc5eef6edd8e385,39,44),(0xf8fe0677cd787fd14d,39,48),(0x1ce9c75374e4f444ed9,39,49),(0x4804df48ff007f93348,39,53),(0x79dc0a07a644548bd7,40,48),(0xb73301dc052401068e,40,52),(0x4dc70025dd669428e8e,40,53),(0x6fcfc11781888160b0,41,50),(0xf22759d6916fd4607a,41,54),(0x1d2d99b0c7bbea77729,41,56),(0x222e1b3aae677067314,42,45),(0x1246d49fa2b96f8ea4c,42,48),(0x1deb7b3608c46197502,42,51),(0x91a56c6cd406e54d2d,42,58),(0x4f5e2b5172c545da2661,43,45),(0x1e5916a593a418c815d5,43,52),(0x1543c9892074993663e1,44,50),(0x143fc54524c212c77967,45,55),(0xb49b340ded3f576dfef,45,60),(0x14fb189cc54cdfb2d1d8,46,46),(0xafbf93f5734d2c7a090,46,52),(0xd0d18ad0acd4ec22cce,47,48),(0x106ba5ed78a455c1f85,49,49),(0xb9a9d2bea2d38cd5c0d,50,59),(0x5ec2b995dc8187889d1,55,59),(0xedadc99df9d06d9b1f0,57,59)]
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
theorem conclusion : AffineWireTree.Solves t12713 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12713

namespace W113Vega13.C00.N12714
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12714
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12714.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3dfe4c92a65c2eeea034ebf2,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x203cad721ebcaf5f3b7b3cd4,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xabb7fd7965e20f8ae47497e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x1d6a355e29c6543a47597910,0x1000110201100,[.raw 2 0x1fd7f5f 34 0x133023239322d032908b8233c20281e028a1d281c3c1a281614152813320d05fd1b]⟩,⟨2,0x536148c9501a37ca30aad5c,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0xeef646becfcf38999b36e02,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x7f00dee7951c7f557cd9436,0x111001010211,[.raw 2 0x357ddf5 25 0xa3b143914351432282d052b0a23121d021514012315013302]⟩,⟨2,0x22be1267e34a47066b1a95e,0x2111001010011,[.raw 2 0x357ddf5 19 0x5380532052e0a23041d040e020d0f0f013302]⟩,⟨2,0x3c30b24a8cea8c9badfd428e,0x1001010110012,[.raw 2 0x1f775f7 8 0x134022204013702]⟩,⟨2,0xaf026d2aedc8319f52a9edc,0x110101001102,[.raw 2 0x35ddf5f 8 0x137020134022204]⟩,⟨2,0x55c2254163bee614887b9e4,0x1011010001211,[.raw 2 0x1d77f75 10 0x1390130012b06012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12714.length) := [(0x3117eed5b456e66162fb0a6,1,39),(0xab0c61961e87382190570cc,1,42),(0xd6fe891720ee4ee81822810,3,14),(0xb2a3d4c19bed5b0b3e9d3a30,13,35),(0x874756a3e559c65c7bfbd50,13,45),(0x413c0a05e037a344dc07d140,13,46),(0x355f4f49efce8b52511febf2,13,57),(0x2e1d33291ffe9e952eec159e,13,59),(0x155d76375085cd538a388e4c,14,35),(0x6cdfeeb3645474ea7f4b4412,14,45),(0x1abd7db7c09d344f1d2b65c2,14,52),(0x5f1a2ca49a7209b64b33bfa,16,48),(0x3dbcc6dbceb5a0fb22a75f50,18,53),(0x6447f0b964152d071269a8,18,56),(0xb887b4f22e67f3dfbb36436,19,57),(0xac8c987e43c641bf8c958b6,20,59),(0xa576deb09cedd325d1a2bd0,22,31),(0x17c2e867348680d015abfac2,22,45),(0x9aec4b22b8c6eb09f6be1da,22,52),(0xd4b922fd3c787711a88fa36,23,56),(0x51d405619a15a5d130288f4,24,29),(0x90ec6cfaa4223f100735e90,24,32),(0x6b70332154f8966bcf8faad0,24,34),(0x1336ea1b3fbbe970623df174,24,44),(0x8ba27d12ba43857fc7e901a,24,50),(0x29da802b913360d68700040,24,59),(0xbc6a7ebf6451ec3776ebd74,25,57),(0x25d50eaadf4d5032a6a42040,25,59),(0x6a24f24ff07eca025c5dd950,26,35),(0xf34b6eb3978febe54d44,26,55),(0x1b46a9cfa2fd52ab904cf63a,26,56),(0x3dd47c6da6e09393e3dabfb8,26,57),(0x66fb94c4a4b06ced4078b076,26,59),(0x1a80c9d577489152c113eec2,27,56),(0x121a58515501924b323a42c4,28,29),(0x10f7ac28b980f97c76e7ac58,28,48),(0x3bb350ef04e998fc3674fe98,29,29),(0x5c0c2eb8a0384f618eec77c,29,30),(0x116c92b40039f2e1a3f2eaf8,29,32),(0x94246682c3cf3dca98e9a928,29,44),(0x99223f40dee4a8b3f8928188,29,59),(0x86a79f87217ea90ff2549d4,30,50),(0x137b6196f0cd4791faf78f6e,30,59),(0xdfecabc0db9ec113ecf71a0,31,46),(0x22f9ed263c1a95fca27f007e,31,48),(0x2469db314ca30f8d6bb2b82,32,44),(0x28727f8f92eb5eec22be876,32,48),(0x26340e71da4712a94c34cde,32,50),(0x477afe160123e05f262dc164,33,55),(0x760d3119c4508df1f3ccb6bc,33,57),(0x22fe03dc2c36d55476803dfc,33,59),(0x218ddedcbf158e32249f1d1c,35,38),(0x3ad158ef1910e0514a6ff1f4,35,41),(0x14839bbde6e0db0485365a11,38,51),(0x1252422feac5e2470d5ccdf,38,56),(0x47bcff9461b58e4167fa81a,38,57),(0xca451b108194e722c05a4fb,38,59),(0x37e6410893c7b8437f486b,39,39),(0xcc50c78f5393efc7d912073,39,45),(0x3bf59d355da1527ea4e1f77,39,48),(0x215e319360f6f4ee8cbd76e,39,52),(0x129fd2ed04f390a6a8f28ab,39,56),(0x7bbedc288d8163724a7eaa6,39,57),(0x55ca82406134bc9879b4ae0,39,58),(0x3f76ab3d529da39d6f2a05c,39,59),(0xa8f5242f25e48a0d10020af,40,45),(0x139503d2fb32787b73a45d3,40,46),(0x175f4cb3f83563cfe5edd8e,40,48),(0x1b1d64fd1250291d1d62d94,40,50),(0xe0dbddd98ee97783d69455,40,52),(0xb07a0ca1114deba4150203,40,56),(0x3512c2e25014699943d2667,40,57),(0x76a1912835a506ebeb6fba9,41,51),(0x3ad1869578c70cabbf16f05,41,57),(0x2936757ce1ef93891d6fc8b,41,59),(0x39af67cdc92610099625406,42,48),(0xaef0d13e33bf12d978541b6,42,53),(0xdcd2b3d1c73c290f76f7d7,42,56),(0x45aa028834d60fc9b369ed5,42,58),(0x958d4c3b4bd433512cd9eb0,44,44),(0x5086b59acc519e16069a5a1,46,46)]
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
theorem conclusion : AffineWireTree.Solves t12714 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12714

namespace W113Vega13.C00.N12717
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12717
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12717.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x179061e215da2112bea,0x1000200111100,[.raw 2 0x1fff55f 10 0x132020139020b020906]⟩,⟨2,0x9baf8705e22a3d96240,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x78129eb2db907716c00,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xa2bdf79e9ea56555794,0x1001010121100,[.raw 2 0x1f7775f 23 0x13502013b01390238022e032d012c04240222021d0613]⟩,⟨2,0x24a1ecdd43c0e00e9e6,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x7cb30361256d7142656,0x1000010121100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x5671d4bd102013a9a4,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0xbcdd3ae1630599a665e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0xde6fbda0e4407022f0,0x1001020111100,[.raw 2 0x1f7f55f 8 0x135020139020b04]⟩,⟨2,0x7f0361449221fbff0,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x97387809613000d0ce,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x81c59d12f64add5ef4,0x110201010011,[.raw 2 0x35fddf5 25 0x13b01390238022e032d012c04240222021d06130133020904]⟩,⟨2,0x5a88b0c8a2aca11458,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x54e70a9772c39bc4fe,0x110211000011,[.raw 2 0x35f5ff5 10 0x139020b040132020904]⟩,⟨2,0x27827ff7c05dfc6513a,0x1011010001211,[.raw 2 0x1d77f75 8 0x13a020304012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12717.length) := [(0xbb9e22895aae4ba69f0,3,15),(0x798fc437f606d6123d0,3,21),(0x33b48d6397388c8becc,3,32),(0x52cd6be156d570a04fec,3,33),(0x43d8f39a5869aa1f268,3,38),(0xae2e87b971adc84aaaa,3,41),(0x42901ec21000582afa,9,39),(0x1ca14df103b1e2dfe96,9,40),(0x711178e8cde1572658,11,32),(0xf27e61ffe5f4e3f78,11,38),(0x7c363e6f470e14e484e,13,59),(0x36ee68971dee9380524,14,14),(0xa1558e937967f1601e4,14,35),(0x3bb1fe0d685c6c9e46,14,39),(0x24f6bd6f62b56dda02a,14,55),(0x5747fe018a9f5278580,15,51),(0x16471a91158c3db12dc,16,55),(0x3e77a885770d288008a,16,59),(0x2ac8403138fd7b1f840,17,56),(0x70444d76d18070e732,18,58),(0x5cfb3a44bc389b22a6c,20,35),(0x1b79aa72735c880b405a,24,51),(0x2c35e41ad1cfe8469840,26,35),(0x287890cea0fa9ad3ca58,26,51),(0x205ca448593925e0db4,26,56),(0x8d189844cd6c4f59b6c,27,35),(0x2e0604e086ed79a689b4,27,51),(0xa3cc59fb28d61dc1c,28,29),(0x6f772204d51f8aa80c,28,34),(0x649af87ca66466ad42c,28,56),(0x302ee7f6ad3f8a854a30,29,29),(0x26cedde7237504875cd8,29,32),(0x10c01c73f41c417979f0,29,34),(0xf10858956f54be05a8,29,39),(0x294f5fbb123b7a86dfa2,29,51),(0xf6c459321b8036794,29,57),(0xad10d4f60644cd6ecc,30,32),(0x109c5aa9c45402cb43a2,30,51),(0x7fe42283fc3300057c8,31,34),(0x5ffa0806d02732afa54,31,35),(0x45c269f6b222c9568ea,31,54),(0x2e408fb725e3fcdf546,31,55),(0x3736d519cb05e9752b2,32,46),(0x3c5046b7ffbd06df6238,32,51),(0x7516a50367a3dc1ad97c,33,35),(0x857e240bb53d92330aa,33,46),(0x2f7ef28dd6cbe1468978,33,51),(0x26ef218294dea34762f8,33,56),(0x23155835217823483fa,34,48),(0x23155835217823483fa,34,57),(0xa5477e7fbee9418b5c2,35,38),(0x3f476d3d5b231fe14a,35,40),(0x92c278b830a9561e526,35,41),(0x400f5c2d45d33269522,35,42),(0x3fa43a430fe3432e6cf,38,51),(0xe2f0d74a8041ad4546,38,56),(0x56082c95bbcf73ec0,39,39),(0x8e6fa438e35217f8d9,39,44),(0x3fceeb6cdb71e2613a5,39,45),(0x11335425c7a594f4d2,39,52),(0x1eb718de8957f89d188,39,53),(0x62c7ce5b6c93c26baa,39,55),(0xec2ef28842ed0d1206,39,56),(0x15563ceb679fe59f7a1,40,53),(0x67ff469e4916347ff0,40,58),(0x27e9b0cc977f1efe56f,41,51),(0x1e594c53001f2b7cdbf,41,56),(0x7510d8b86781f593d5,42,56),(0x14dda8fe5773176e6c45,44,46),(0x4254804651a8d1b1e67,44,50),(0x514598c1183841a0f2a3,45,55),(0xfdeca7555455bb4d6b4,46,46),(0x853e66d1596e3dc8e91,46,55),(0x22966a7dae001bc8f257,46,59),(0x2f6953aa94d6a2cb3c3,52,53),(0x5b47448e1e77c9ce9b7,54,57),(0x90ad16cb8e3ac38e45c,59,59)]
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
theorem conclusion : AffineWireTree.Solves t12717 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12717

namespace W113Vega13.C00.N12718
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12718
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12718.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4a5e4f348703f8,0x1000200111100,[.raw 2 0x1fff55f 8 0x13202013b020704]⟩,⟨2,0x41853fed1f39784,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x240aeb528e11b0c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x165ca6b759bcbb8,0x1001010111200,[.raw 2 0x1f7757f 10 0x13502013b0132012d06]⟩,⟨2,0x2692c5dd5f16830,0x1002010111100,[.raw 2 0x1ff755f 6 0x13502013b02]⟩,⟨2,0x3a5f5cbee45a2f0,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0xd51e922461a0a8,0x1001020111100,[.raw 2 0x1f7f55f 8 0x135020139020b04]⟩,⟨2,0x10289a2d157958,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩,⟨2,0x4dc31875680d0,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x5afdb448476ad0,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x9a6a3d9ca1f9f8,0x1011010001211,[.raw 2 0x1d77f75 8 0x13a020304012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12718.length) := [(0x3f4ccbdbecd7c10,3,15),(0x15ac66d7969dcb0,3,20),(0x1346261936d79f0,3,21),(0xe485ad50a457f78,3,32),(0x12908fcc948a0898,3,33),(0x21cc5a6475a2a7c,3,38),(0x2e9f3d90538c980,3,41),(0x50b935c4a0e4b70,11,48),(0x1bfb262f61ca9e0,11,50),(0x2742f74cccf9d10,11,58),(0x28e64052a5c9b20,13,35),(0x108f5ab791ed88,14,39),(0x253503b6d69b10,14,43),(0x1045db1d6b75508,14,55),(0x1d68d8d0ddb9c0,15,35),(0x11c0b24a933cd2c,15,56),(0x10dc5e0eb4dd9b0,17,46),(0x62ae4cd03af3da,17,56),(0x1c762184ad79820,20,35),(0x1c08d3ff4735a7c,23,56),(0x3233ce447955518,24,35),(0x15e66073a87a81e0,24,51),(0x2e432a04509ec60,24,56),(0x78b034f533f2a90,24,59),(0x133ef114dc10278,25,59),(0x93ea6cc54f0ef88,26,35),(0x21c7cc96b54b92c,26,51),(0x449e841d5c0b1ae,26,56),(0x1bf840b2cc85420,26,59),(0xbd3a50a694abc74,27,51),(0x405a94bddf62f08,27,59),(0x8dc8ed87725e18,28,51),(0xe9ee76d7fc8fdf8,29,29),(0xf3f7afb9e3d1158,29,32),(0x10aba9208df1320,29,34),(0x885cf44ae532f0,29,44),(0xd22e7f0b941208c,29,51),(0x102de00428fb5f0,29,57),(0x23dae8bf07d158,30,48),(0x45cf56557a82d8,30,50),(0x3130b9ac28ce78,30,51),(0x1ed3578399bba56,30,56),(0x1223672d3809040,31,56),(0x1a92f9c6bcc3c498,32,51),(0x2323e7e518931b98,33,35),(0x152ce59e97cff0c8,33,51),(0x993ce23c3a1f39a,33,56),(0x39a47a72e2e080,34,34),(0x136fbc9bd9164e0,34,44),(0x2a062e5a20e6cc0,34,48),(0x2aa85d48af54498,35,38),(0x25faf15c0bcc938,35,41),(0x2270c17d3cc0838,35,42),(0x503e14be84ff84,38,56),(0x3de980fca029c8,39,44),(0x126f90ce5bf1f54,39,45),(0xa2b03c3fba300,39,50),(0x12e181e4cb34f0,39,52),(0x679bb010d434c4,39,53),(0x1da882e0a4348,39,55),(0x4550ce81c5c14c,40,53),(0x24cc0dac6e907d,40,56),(0xcc958039f0b0c4,41,51),(0x818ab60ed852ea,42,51),(0x17b571659d70760,43,55),(0xc31cac8ef73c10,44,48),(0x17b571659d70760,44,50),(0x1075ae07905d4f,44,56),(0x8c0c693e96dae68,45,46),(0x1fc57068d0ee0424,45,55),(0x35c8b21a7dc3210,45,59),(0x22b1179b059d3b0,46,46),(0xa08372fd69c1842,46,50),(0x48e499e493e664c,46,53),(0x121ebcd530e6f1c,46,55),(0x27aba324eb9bf38,48,51),(0x4916733b71ee870,48,57),(0x3785a036a4f0bbc,48,59),(0xe97eda4ce301bf8,49,59),(0x59a1c4e7e188c3c,53,54),(0x2e574c7f009208,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t12718 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12718

namespace W113Vega13.C00.N12719
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12719
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12719.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4cc5326efce99b943b8a48,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x3b529564616f8cbe80e6cc,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x2f7a5e64ac588f2af821c4,0x1001010121100,[.raw 2 0x1f7775f 25 0x13502053a053905380a32052e0f2d0a240a22081d020d1915]⟩,⟨2,0x1b8ef50b77aeddef33eb7e,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13a0132012b020908012d02]⟩,⟨2,0x2c723e749910cf5a710c80,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x56dc1d207d240e422373c,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x13b8dd4076a815873ee5ea,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩,⟨2,0x277d6822268e3f7eb0e0fe,0x100102111000,[.raw 2 0x37df57f 8 0x13a02012b020204]⟩,⟨2,0x247c671c25c65db36b938,0x100101211000,[.raw 2 0x37ddd7f 8 0x13a020131020a04]⟩,⟨2,0x27983348355edaba4b2d8c,0x110201010011,[.raw 2 0x35fddf5 27 0x53a053905380a32052e0f2d0a240a22081d020d19150133020904]⟩,⟨2,0x9f6eb3fb90c3bf0e1439a,0x1001020111100,[.raw 2 0x1f7f55f 8 0x135020139020b04]⟩,⟨2,0x2a555ad282aa23b1840ae,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013a02]⟩,⟨2,0x62507cc4c21d9b96776a4,0x110121000011,[.raw 2 0x35ddff5 8 0x139020b04013502]⟩,⟨2,0x264d8fde80a9bd65718de0,0x1001010200111,[.raw 2 0x1f77fd5 8 0x13102013a020a04]⟩,⟨2,0x13767806fe5a459226560e,0x1011210000111,[.raw 2 0x1d77fd5 21 0x53305320530052b0a22041d0218040e0a11013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12719.length) := [(0x9cccf521dc3f08818e1c84,3,16),(0x55f7e822495e1f95d2b52c,13,14),(0x112597ce5688305493f634,13,46),(0x993664f38af3a6cae6a40c,13,53),(0x632394673a62fc6a59238e,13,55),(0x9b378eb053e48c9593037a,13,56),(0xfdbe3a4d707cfce8528c0,14,14),(0x2a0a138b023d3bf2f6c42,14,39),(0x71ada365c94bbfddfdf0ea,14,45),(0x147867cdaf2d5daf58cf18,15,48),(0x2a5049b3e0af81d2453808,15,56),(0x4cdd29ac8722b3df4f1914,15,58),(0x13d3096f63eef1ac92edc,16,22),(0x142deb8d08325b7ae84836,16,45),(0x354bc8657058006cff54d6,16,48),(0x37bf93e470a91ad55592a8,16,55),(0x1866ccfe5a5bd6e3374aaa,16,56),(0xb66e038cbcdfd48119e18,17,58),(0x3cb5da1856375ad4462174,18,35),(0x95049f72d6089b121d47a4,19,35),(0x20d5bb0818d7f3a1bd55bc,19,56),(0x40308ff37623b48eb1add4,20,35),(0x3efb8337f2fcba3e5ac8e,21,56),(0x1790a320c01c1c2fd3f872,22,45),(0x880a98073a63975f4dc6c,24,24),(0x359644a6175302a16fdbb8,24,57),(0x5b63b618667709d56322d0,24,58),(0x111b1a6a6aee872699ff61c,26,51),(0x855e9f2edb023f8d63aa0e,26,56),(0x836dd1b810557374eace,27,51),(0x1f2abd416bdc2c85a99600,27,57),(0x57950ca5af0e6796408918,28,29),(0x42c8a88327596d17a62084,28,57),(0x28efefa08fbe75085af1e4,29,29),(0x5fa554369a9c3083bec6c,29,39),(0x947a64121afe52726e3a8,29,44),(0x24387643f02c175cddc236,29,51),(0x1bcdb597e52e167b95db3a,29,57),(0x81b4217d1f88f61937f17c,29,58),(0x74eab581fb96a149b62a6,30,48),(0x1ba19df3528639cd065742,31,45),(0x2358ded7368bf366e1cd7a,31,48),(0x425f5bdba8d27ead270dd2,32,50),(0x44f184d88af81f6ceae488,32,51),(0xa1481295fc946c7a8f890,32,57),(0xd18caa5570f8233e674dcc,33,35),(0x874164a6fdb2ef852b808c,33,51),(0x2f83b2fb0d0517a0bb885e,33,55),(0xb6275301de0c2ab9bb0b1a,33,56),(0xb09076dafa445580433760,33,58),(0xe925fee6bedc3f83ff624,34,38),(0x32402c75d4587793d0196,34,40),(0x50f35833a2b5f1d856b38,34,41),(0x23cc4180dc2b8e2b8c1e96,35,39),(0x286969156a2aa4a24bbd92,35,40),(0x2b6f983a00eca1e10141a3,38,51),(0x6857954f5f17fa6abd675,38,58),(0x391618773c1183ece2e4,39,39),(0x7d6add0bef31f3836ee9c,39,44),(0x480cbcd40c7118bd47e99,39,45),(0x47c1842caefd365ae8fa7,39,50),(0xa7148a370a4122172480e,39,53),(0x25ede559e0f1b4689378c,40,45),(0x5dc5de009ad4fd486ba9b,40,46),(0x4ba48516864f3a107a80e,40,48),(0x166e4ad36d8f60c1b0bb40,40,53),(0x2b9e395d43f2f6f83b368,40,56),(0xd5761ca6213dfa45714dc,40,58),(0x3bcd388421bcff45f5cc4,41,48),(0x82c34396769ec5e8ec183,41,53),(0xb81cd0b18b91f816221d1,41,56),(0x7adee0e2fc54676f58ce2,42,48),(0x3171181bae1246ca7ae70,42,57),(0x51ee85d57a534e985b6634,45,46),(0x5ab16bd6609dda2e9a4610,46,46),(0xbab6f2f452c4fc5b1312d,55,57)]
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
theorem conclusion : AffineWireTree.Solves t12719 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12719

namespace W113Vega13.C00.N12721
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12721
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12721.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x95464d6b8a,0x111211000011,[.raw 2 0x3575ff5 10 0x1350209020706013202]⟩,⟨2,0x3c522245d8,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x53aebed8054,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x202bddf0a68,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x4aa3a92a86,0x110211000011,[.raw 2 0x35f5ff5 10 0x1350207040132020904]⟩,⟨2,0xf2ab2bfa6a,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x3146d702a32,0x1001210110100,[.raw 2 0x1f775df 21 0x53605350a2c052b0a220818020d0f0f0135020304]⟩,⟨2,0x1f2213e6cf0,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0xe0fce4cdde,0x1001210101100,[.raw 2 0x1f7775f 10 0x1330209040135020404]⟩,⟨2,0x36a715ab4a,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13602012c020304]⟩,⟨2,0x8b8617a520,0x1011010001211,[.raw 2 0x1d77f75 8 0x136020304012c02]⟩,⟨2,0x11140250f1a,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x73972297c2,0x110201010011,[.raw 2 0x35fddf5 10 0x1350204040133020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12721.length) := [(0x2c06521f39a,0,46),(0x67fb58c7a86,1,51),(0x10abc69d080,1,53),(0x11757d4ac5b4,2,51),(0xa27c7377eec,3,15),(0x55ad4379928,3,21),(0x4ccf2ffe5c4,3,25),(0x3a6faaa3288,3,30),(0x5953b5a947c,3,31),(0xc67145fab54,3,33),(0x1015559c6bc8,3,44),(0x537bcc4a4f2,3,45),(0xce4f32f297c,3,50),(0x111db083bf92,4,46),(0x183cbd0d3ff6,7,54),(0x10694c4aa9a,9,39),(0x3e4f1a24c28,9,43),(0x2adf8ece19a2,9,45),(0x9491abb550,9,48),(0x7b25f9a2f22,9,52),(0x2c06521f39a,11,47),(0x1aaf439e798a,11,50),(0xa8426b3e430,11,54),(0x1b6158e5518,13,35),(0x802afeee8,13,40),(0x21584411b20,14,14),(0xcc74fbb2e70,14,35),(0x2cea877530c,19,35),(0x9c5ea993d10,20,35),(0x50553730984,24,24),(0x6fc202c5ec,24,28),(0xde5e6e33a58,24,29),(0x15f3c7ae1e6c,24,35),(0x6b2cfb1f002,24,46),(0x266b85e8164e,24,51),(0x6fe75e8fd80,26,35),(0x1da7ab20ce,26,46),(0x236bf4bf4a4,26,51),(0xbf3ee16bb68,27,35),(0x2013047fc6,28,48),(0x3aaf2b4b3d0,29,29),(0xc663592070,29,32),(0x7a2889934c8,29,48),(0x835f56057ec,31,35),(0xbdcaad9ec,32,32),(0x9dbc9262902,32,51),(0x1838252876,32,53),(0x234df8a827e4,33,35),(0x12b4ee881214,33,53),(0x34ac1b9fb4,35,39),(0x15e39dc842c,35,40),(0x38c1df134ca,35,41),(0x577ebe8d42,39,44),(0x13f3b705fe,39,48),(0x701ab21f67,39,50),(0xeed884d33,39,54),(0x375a7e0f32,40,48),(0x75f280c939,44,46),(0x272adcfa3b1e,44,53),(0x303483a4c71,45,46),(0x28e9b252ba33,45,51),(0x33e9a0e9f3,45,53),(0x7cad29a33f1,45,54),(0x1603290f9cd,47,52),(0x5421359f218,48,48),(0x1b70789ce53d,48,53),(0x8b0216aae21,50,50),(0x112836577514,50,53),(0x19f5a64adcf0,51,54),(0x5421359f218,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t12721 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12721

namespace W113Vega13.C00.N12722
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12722
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12722.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x76aabf17a3b5fc2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xb4ea42c7bfa744,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x1c9c4129f99d39c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x201c0b63fdd568,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020136020204]⟩,⟨2,0x20516a9f44dd01c,0x110101211000,[.raw 2 0x35ddd7f 8 0x136020a04013102]⟩,⟨2,0x76c16127ae08b0,0x110201010011,[.raw 2 0x35fddf5 27 0xa360f3514320a300a2d0a220220081d0219080d23150133020904]⟩,⟨2,0x620b58bc51d5b0,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩,⟨2,0x4e38504c78f8ee4,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x1648fb839f5984e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0xb293b09629ac2e,0x111211000011,[.raw 2 0x3575ff5 10 0x1350209020706013202]⟩,⟨2,0x273cc5bc0150a,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201360132012b020908]⟩,⟨2,0x42caec52151c6e,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x132347e73ce7418,0x1011010200111,[.raw 2 0x1d77fd5 8 0x131020a04013602]⟩,⟨2,0xd5bbeb3ea67ee2,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12722.length) := [(0x20a64360e350804,2,39),(0x20b3a99dfacabc08,3,13),(0xfe8077785191314,3,15),(0xc1f2a06df2109cc,3,17),(0x1c95997da37e9e8,3,18),(0x13d31bf2f2b16c7c,3,26),(0x6c776eb42523074,3,31),(0x152ced0296d79c,3,38),(0x2dbc28c9059764,3,39),(0xd8ccb9e3ffde60,4,40),(0x42caec52151c6e,9,39),(0x483a86a6e98fa5e,9,43),(0x2192a9838381dd0,11,26),(0x4c5055959a5e50c,11,46),(0x1ab759c12a98910,13,13),(0x11444e130d189a20,13,35),(0xde603c37c62a66,13,46),(0xc4726e3e55652a,13,54),(0x1d8d10eb4046b4,14,14),(0x4f0cf794b128b24,14,45),(0x10c954c1c1c0ee8,14,52),(0x1861070a2e144c,15,46),(0x14df69d9a698e26,16,50),(0x75dd261e8b7030,17,50),(0x335e328ea3cf4a4,18,35),(0x4159d26856bf6c2,20,48),(0x5ce8324a80db80c,22,45),(0x10c954c1c1c0ee8,22,52),(0x63ef7f5574f8074,24,24),(0x375dc3f601cde6,24,38),(0x2192a9838381dd0,24,43),(0x18b3651524ca156,24,46),(0xa2a3b40ab235e00,24,54),(0xc417eea6e8e4c,25,29),(0x14e62158efc92700,26,35),(0x2dbce38e0da7b0c,26,46),(0x11830ad580ddeb50,26,53),(0x419aacdaf9bbc30,27,35),(0xb2808479857240,28,32),(0xde9c645b238c9c,28,35),(0x1f707c6c240046e,28,48),(0x2ad2166696efec4,29,29),(0x39145cf474dc31c,29,35),(0x206c9d8b8e42344,29,43),(0x3d921e2381d9c0a,29,48),(0x7c7c2fe3001890,29,50),(0xf7bb46adee8c262,29,54),(0x1ac29d993b3c8c,32,38),(0x3c143450c2877c,32,39),(0x2a3a8d77cec8dc,32,40),(0x267712a7c63aba6,32,48),(0x98e648f7c5caf00,32,51),(0xf843f9a1048e900,32,53),(0x502840e04d51eaa,32,54),(0x1885fb9580d264,33,34),(0x161ba604415b4e0c,33,35),(0x10ded4273190e464,33,53),(0x53eea7c8c8c4a88,34,48),(0x1ef67319e4aa3a8,35,39),(0x186f409e4276388,35,40),(0x1242fcd3280058a,35,41),(0x5287a68236dee7,38,46),(0x3642232d1dfea2,40,48),(0x8f565a13b0ea1ab,45,46),(0xf6209e8864b7c80,45,51),(0x2e57ac6aeab89bb,46,46),(0x14fd6facb9f56d5,46,54),(0x4bd874c5a06c247,48,48),(0x9029848b5e9ac6d,50,50)]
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
theorem conclusion : AffineWireTree.Solves t12722 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12722

namespace W113Vega13.C00.N12727
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12727
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12727.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x35655,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x268cd,0x1000100111200,[.raw 2 0x1fdf57f 10 0x132020138012f012d06]⟩,⟨2,0x18a9e,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201380132012f06]⟩,⟨2,47676,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,13682,0x110211000110,[.raw 2 0x35f5fd7 8 0x138022404012f02]⟩,⟨2,13842,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x2c8c2,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,3975,0x110101200100,[.raw 2 0x35ddfdf 14 0x134012c012b060136012f012d06]⟩,⟨2,0x357ca,0x110101020101,[.raw 2 0x35ddfdd 6 0x13702013602]⟩,⟨2,41644,0x1001010121010,[.raw 2 0x1f77777 6 0x13602013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12727.length) := [(3419,0,0),(6908,0,1),(6679,0,2),(0x2ed72f,0,3),(6862,0,4),(7005,0,5),(7084,0,6),(6987,0,7),(6999,0,8),(7161,0,9),(6894,0,10),(6990,0,11),(6906,0,12),(0x4b63a7,0,35),(0x6aed8,0,43),(0xbfa39,0,45),(2914,1,1),(7091,1,2),(6913,1,3),(6446,1,4),(6484,1,5),(7762,1,6),(6555,1,7),(6548,1,8),(7097,1,9),(7820,1,10),(6862,1,11),(8038,1,12),(0x4a9fca,1,35),(0x1e70cc,1,56),(3134,2,2),(7552,2,3),(6954,2,4),(7198,2,5),(7098,2,6),(7085,2,7),(7246,2,8),(7431,2,9),(6604,2,10),(7114,2,11),(6552,2,12),(0x5d4af8,2,52),(3132,3,3),(7020,3,4),(6706,3,5),(6613,3,6),(6829,3,7),(6675,3,8),(6359,3,9),(7142,3,10),(0x4d53a2,3,11),(7114,3,12),(0x1f94c8,3,29),(19981,3,34),(0x724cd,3,35),(0x3649ce,3,36),(1648,3,40),(0x25cfcc,3,43),(0x2ba506,3,45),(0x256cfe,3,46),(0x289614,3,54),(3323,4,4),(6769,4,5),(7342,4,6),(6810,4,7),(6747,4,8),(7094,4,9),(7312,4,10),(6902,4,11),(7445,4,12),(0x8a059,4,51),(3357,5,5),(7127,5,6),(6772,5,7),(6669,5,8),(6790,5,9),(7342,5,10),(6836,5,11),(7439,5,12),(3099,6,6),(7142,6,7),(7125,6,8),(6534,6,9),(6386,6,10),(6948,6,11),(6177,6,12),(3374,7,7),(6782,7,8),(6910,7,9),(7236,7,10),(6866,7,11),(7301,7,12),(3334,8,8),(6784,8,9),(7346,8,10),(6836,8,11),(7429,8,12),(3204,9,9),(6988,9,10),(6828,9,11),(6921,9,12),(0x43ac2,9,43),(3073,10,10),(7040,10,11),(5987,10,12),(3433,11,11),(7067,11,12),(0x29cfec,11,50),(2867,12,12),(60294,14,14),(0xb10d4,18,35),(44758,18,54),(62697,19,56),(0x2dbdb,21,52),(76006,24,36),(0x37045,24,43),(0x1be20,24,51),(64758,25,25),(0x2ac58,25,29),(0x956a9,25,35),(0x435d1,25,48),(0x1df82,25,50),(27470,25,54),(0x251eb,26,52),(0x270d2,28,35),(91046,28,48),(0x584bd,28,52),(0x56b9a,29,29),(0x990ef,29,32),(0x28025,29,48),(0xbf2b3,29,50),(0x34fa5,29,51),(33613,29,52),(26897,32,36),(0x1570f7,32,51),(71548,35,40),(0x1aa656,35,45),(0x3ab12b,35,46),(0x4b431,35,52),(1132,40,46),(1641,40,48),(3520,40,50),(0x63700,43,44),(0x1add00,43,45),(0x3c340,43,55),(49784,44,52),(0xa2662,44,54),(0x34bff,45,45),(0xad4f9,45,50),(0x57f2f,45,52),(0x2c6bf,46,48),(0xa06f2,46,50),(41339,46,51),(0x79a83,46,55),(0x4b2fe,47,48),(0xd5f50,47,54),(0x12d341,48,51),(0x492e3,48,52),(0x77fbf,49,52),(0x72901,49,56),(0x1593f2,50,51),(0x656e6,50,54),(0x19b524,51,54),(50657,51,56),(0x102f20,52,55),(0x10ccd6,52,56),(0x4d8ca,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(15135,![1,-4,-2,0,3,0,-1,3,0,-1,3,-3,-3]),(738,![1,-37,13,-7,-17,-17,25,-13,-17,0,32,-5,40]),(616,![16,11,35,-40,11,-10,-26,-2,-10,-36,4,-7,-1])]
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
theorem conclusion : AffineWireTree.Solves t12727 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12727

namespace W113Vega13.C00.N12729
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12729
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12729.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5d56f476dac7d8a0,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013902]⟩,⟨2,0x9de383802c41c840,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x394f059378f841b8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x8f01dda1a7a0552,0x1020010101110,[.raw 2 0x1ff7757 16 0x13601340132012d012b0a0139020904]⟩,⟨2,0xd864295e2c005e,0x120100111100,[.raw 2 0x37df55f 23 0xa3905360535143402210220021a0218020d1413012b02]⟩,⟨2,0x2b62f4532fb4abac,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x431b6695a981eb7e,0x110101020101,[.raw 2 0x35ddfdd 6 0x13702013602]⟩,⟨2,0x7e02eb6909f7bec,0x1001010200111,[.raw 2 0x1f77fd5 12 0x13102013901360134020608]⟩,⟨2,0x540547bed258d4ac,0x110021000111,[.raw 2 0x35fdfd5 12 0x12d02013901360133020908]⟩,⟨2,0x5cac93ffe41bc96,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x29a52edd299cd6ca,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x1bb062f09925b33a,0x110101010002,[.raw 2 0x35dddff 8 0x139020131020304]⟩,⟨2,0x1e33438a18306222,0x110101011002,[.raw 2 0x35ddd7f 8 0x139020304013102]⟩,⟨2,0x7b096d32fe1e988,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x221c51bca54f138,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x2b6f2b6e5689d43c,0x1001010210011,[.raw 2 0x1f77df5 12 0x13901360131060134020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12729.length) := [(0x26233bf26fe6685e,2,39),(0xf022dd505efa02cc,3,13),(0x15d598d805d86de90,3,16),(0x947f39e41b12ba4,3,19),(0x30df7ab7cb2226d6,3,40),(0x425ae221d96db00,3,41),(0x1452aa9e632baa1c0,11,26),(0x8c2282dcd63d6b68,11,33),(0xd3ccdd2721b8f60c,11,50),(0x4f3f04d0d0dc4f18,13,56),(0x9c1322ecff440148,14,14),(0x5038a31bc32b680,14,17),(0x3a3abf50ca09b5c,14,26),(0x32f6eda5d26b6dfec,14,35),(0x555082c107adeef4,14,45),(0x65b7fb4ea5e60674,14,50),(0x620991b6bd10632,17,46),(0x44f476ac31e83b08,17,52),(0xd0d0b9a2e2af7f9a,17,54),(0x3e9517efdf04eaac,18,32),(0xff092f4979660b0c,18,35),(0xc46310aa4abf5ea,19,45),(0xe30703e212f24b34,21,52),(0x5be8d64f762ab418,21,54),(0x21ee53d95b5794bc,22,35),(0x4f9d50372590f120,22,52),(0xcff8440def5c17dc,23,43),(0x9f6430427397547a,23,54),(0x7cf294b884578fb0,24,25),(0x10e6b2b6f213519c8,24,29),(0x33b30a9d65739260,24,34),(0x7721d6a828ecadca,24,43),(0x323ef0728bad98654,24,51),(0x24d8ff1aead4b44e8,24,52),(0x1fa46b8fc2c4ec4a,24,54),(0x1b5eda352745344e,24,56),(0x33b6dbdec427fa40,25,29),(0x1db7995f173ee970,25,43),(0x9a4102cfa1102cc4,26,51),(0x1589bd73cc776b332,26,54),(0xcc5821d300e363a8,26,56),(0x1f324c1418ce96b2,27,43),(0x718d00bb5a2cba68,27,52),(0xaa8d98af3a8b618,28,43),(0x184ed67f050b7914,28,54),(0xa51547c118215034,29,29),(0x6ff962c4e0e112cc,29,32),(0x12a13b13e842dae,29,39),(0x5a57eaf57f06ea98,29,44),(0xc0351806479720a6,29,51),(0x3d8084abb4038bf6,29,52),(0x5910ab93ab7c72e,32,39),(0x19f8b376294828ee4,32,51),(0x7d806884848e7140,32,56),(0x27a50b3fcbf12a38,33,46),(0x8c294b9d8c80bbca,33,51),(0x723a8d91ce6bdd8a,33,52),(0x127bcc16ca0175ac,35,39),(0x2c548d88cd719526,35,40),(0x14dd0d574d377e84,35,42),(0xe0ea08d4d6dae09,38,52),(0x2f76ea89b51bdc3,38,54),(0x1753c16b4def7993,39,45),(0xac0d98685d62cdd,39,50),(0x3446418e712ec43,39,52),(0x383dc3a2b7b7f2e,39,53),(0x106c03fd33bccccf,40,57),(0xa7816def009acac,42,54),(0x41abfeb5a124046c,45,50),(0x5109fa8baf475bb8,46,46),(0x59c75a6bb4c15534,54,55),(0x1790e1f977134967,56,57),(0x1b0923ed9ec5a1fb,57,57)]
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
theorem conclusion : AffineWireTree.Solves t12729 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12729

namespace W113Vega13.C00.N12730
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12730
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12730.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x7eadffe761b9551c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x2c5738e07094c548,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0xa0aeb28b3baa3048,0x1001010101120,[.raw 2 0x1f7775f 23 0x139020538053605340532052e0f2d0a24081d02191413]⟩,⟨2,0x1c1a54f24fe1ee94,0x120100111100,[.raw 2 0x37df55f 10 0x1370136013406012b02]⟩,⟨2,0x21c7abbb8e907494,0x110101010201,[.raw 2 0x35dddfd 6 0x13702013902]⟩,⟨2,0x24ac079e56255a18,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x1cc6413c5fad7c70,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x36f8376c7d309c10,0x110011000121,[.raw 2 0x35f5fdd 23 0x12d020f3905380536053405330532052e081d02190f13]⟩,⟨2,0x53ca94e2329de884,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x2b8d847b68fa1088,0x110101020101,[.raw 2 0x35ddfdd 6 0x13702013602]⟩,⟨2,0xc09824eb239a24,0x1001010101210,[.raw 2 0x1f77777 6 0x13902013702]⟩,⟨2,0xb10fc8494129518,0x1021011010011,[.raw 2 0x1f75df5 10 0x1370136012b06013402]⟩,⟨2,0xe20bfce298f7b14,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0xeb4eae9e4bc808c,0x1001100111020,[.raw 2 0x1f5f57f 23 0xf3905380536053405330532052e081d02190f13012d02]⟩,⟨2,0x621eb1931a28340,0x1001010211011,[.raw 2 0x1f77d75 12 0x1360200040134012c012b06]⟩,⟨2,0x258dde29edd4fb68,0x1001010121010,[.raw 2 0x1f77777 6 0x13602013702]⟩,⟨2,0x61563c0557b2b88,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201370136013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12730.length) := [(0x7399de6931304608,3,16),(0x57a95a4c271fb8e0,3,18),(0x324847e668bee158,3,25),(0x458fdd00fb10a230,3,40),(0x24fd3a993906627c,3,41),(0xf534c430bf930c90,9,25),(0x16d698f4e941adc0,9,41),(0xb1215231b9181d60,11,14),(0x511090ab2509b038,11,26),(0x4442d012952d1b68,11,50),(0x257fa811aeb99990,13,14),(0x4b9f5930151a4620,13,46),(0x838c2cb7fd92fc10,13,50),(0x59652a6ea0e09514,13,56),(0x29b9d6fecb3c0300,14,14),(0xe28575d8b93e5c90,14,35),(0x2fea4415290ea578,14,46),(0x8a21d4c6a406aacc,14,56),(0x404a81d5a60dec3c,16,45),(0x404a81d5a60dec3c,17,45),(0x1ade86d24febc3f4,17,46),(0x5771a34810a0810,18,32),(0x1b21da7f33766320,18,33),(0x2342d00bda6138ef0,18,35),(0x6c2a6234fe7a9320,18,50),(0xfb15e3f87601838,21,29),(0x6dad52f0195da198,21,52),(0x15de2ba7cb39836b4,22,45),(0x46a3bf06cfcd6764,22,52),(0x24c267ce7a44d9b8,23,43),(0x8e23529aa1895748,24,25),(0xd1b63cb5fb0fdec8,24,29),(0x2e5f425a5bd37b4,24,40),(0xb8c4f4cd5e908f4,24,41),(0x2ba556db7c7168844,24,51),(0x25c8a71fc8176635c,24,52),(0x9b9319ab42fe61f0,24,54),(0xa4cc4f1f3e303054,24,56),(0x8f8eaa286ee62f44,25,43),(0x5d0642de5ba2e74,26,46),(0xeefbac1db7e57f88,26,51),(0x461a95cac96c8344,26,52),(0x166287cea8b04a164,26,54),(0x903ad6bd9204c1ac,26,56),(0xa7cc694b854ac924,27,43),(0x3b09790aae740420,27,52),(0x8e5c899a3883b8e,28,52),(0xa79529c4653bd108,29,29),(0x163b7b45bc3f72f0c,29,44),(0x63de45844de98fa,29,52),(0x10bf6c507cd11830,31,32),(0x46be6731a8586ad8,31,50),(0xbf20eff0550b1498,32,51),(0x907217869366bbe,32,52),(0x869f61e40409c6ec,32,56),(0x19c277312fa13160,33,35),(0x1387347b4827fb54,33,45),(0x4e7e0c8ee4b17898,33,46),(0xf682ad9e02e94be4,33,51),(0xaf131898180c6210,33,52),(0xdd96ae32a044728,33,56),(0x9a881ea4f260288,35,38),(0xfdaf51ac36f17c0,35,39),(0x331839cbbb146ffc,35,40),(0x1ce517ff00ec7f70,35,42),(0x11398c5e46a73be7,38,52),(0xc4d2c549acf8c2a,39,50),(0x23aac4f2be32b7fe,39,57),(0xfaf607802c3807c,40,43),(0x26a57643f190b9c,40,48),(0x1118f2cde6999f78,42,52),(0x2e86cc8c1d4f470c,46,55),(0x27881713e7e1664b,52,55)]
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
theorem conclusion : AffineWireTree.Solves t12730 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12730

namespace W113Vega13.C00.N12731
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12731
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12731.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1d39d4091608f05e4a,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0xf85a96e3d923ad97e,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x119d719655e50db8ac,0x110011000121,[.raw 2 0x35f5fdd 21 0x12d0214370a36193202210a1d0414021302122311]⟩,⟨2,0x5218e5100fabc31a2,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x5f80f89eee6d4995f2,0x2000100111100,[.raw 2 0x3fdf55f 23 0x13202053705340533052d052b021d0212020e040d0f13]⟩,⟨2,0x3e787c9589424eb8,0x1000200111100,[.raw 2 0x1fff55f 22 0x132024b371933192d02290328141f281d321b01c811]⟩,⟨2,0x28f7d85bec0d3894d0,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x632d53a76fa081c3ec,0x1000010101120,[.raw 2 0x1ff775f 26 0x1370132012d06012a01290128012701261421461d141a01af11]⟩,⟨2,0x301bc229993f2c8ca,0x120100111100,[.raw 2 0x37df55f 8 0x134020404012b02]⟩,⟨2,0x88d85a1e46297726a,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0xc13d3198712952090,0x111211000011,[.raw 2 0x3575ff5 22 0x4b371933192d02290328141f281d321b01c811013202]⟩,⟨2,0x1e446a86751b871b7e,0x110101210100,[.raw 2 0x35ddddf 12 0x12c020a040137012f012d06]⟩,⟨2,0xbdd72992f6e83062a,0x1001010201011,[.raw 2 0x1f77f75 12 0x137012f012d06012c020a04]⟩,⟨2,0x6d71118fb7ed0d4ce,0x111101010021,[.raw 2 0x355ddfd 26 0x12a01290128012701261421461d141a01af1101370132012d06]⟩,⟨2,0x121c6730b88dae0d92,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12731.length) := [(0x1abe1df42e1cc5e6f0,3,18),(0x11aa415d67044b6ad4,3,19),(0x983adb16681b16be6,3,39),(0x118299df9bf35b4f4,9,42),(0x2faacc1b5f3d50b014,11,26),(0x2022cafdf1ada63ac4,13,13),(0x1dffacfb7326314804,13,26),(0x22df9b1eab20253000,14,14),(0x2aa3b147ca4d012adc,14,17),(0x96baba8fe5a54750,14,22),(0x1a9c604b213222e844,14,29),(0xfd6747bda0d159c4,14,33),(0x85460a4281ecb54d8a,14,52),(0x4ed43c6e1ec6fd66e8,14,55),(0xe18630b54dc112504,16,26),(0x3e38a1e30663330d64,16,35),(0x333e07bf659fb447c6,16,45),(0xf5503c3e6ecbcad5dc,16,50),(0x11417e9d5b1b7ddc3e,17,52),(0x129f2f161d2eb9eab4,18,26),(0x357f7a81c228b50d88,18,35),(0x1f7ba2089c20b424a2,18,50),(0x17bf69d84e7b65e83f8,22,45),(0x2d7d0ae4f95ab93384,22,51),(0x8c72a793b96271c7f2,22,55),(0x102515a52d7f9de418,23,43),(0x19402e015697ce53e4,24,24),(0x4daea374c7dd902374,24,29),(0x894a0221fea3ae4ae0,24,34),(0x2811477a279f8de54,24,40),(0x24602e711795d67dc,24,41),(0x279ccdc5f35bcd5bc,24,42),(0x7fca488d91907ec60,24,47),(0xa6a06a37601aa16108,24,48),(0x2e99927a898b194b84,24,51),(0x3ff15f76984cb0dc40,24,52),(0x53b57ce52e4b098abe,24,55),(0x982b1efd7660f1412,25,43),(0x85fddf89f5ed3770,25,46),(0x5518ca0f1c1b968efc,26,47),(0x974536cae87c99e362,26,51),(0x8da26142277f21f06e,26,55),(0x1ec0cecfba139f8bc,27,29),(0x6b702d38e211ea9784,27,52),(0x4b52b441bf13320026,28,45),(0xbf67d7de97664b671c,28,50),(0x514e72b060532b101c,29,29),(0x4c8c9b173d8a6134f8,29,44),(0xf221206b5e5590da,32,39),(0x34b8e38b2c085e39f0,32,44),(0x2b5cf8bdaf7ea00c,32,45),(0x13128ff37f6d61b24c,32,46),(0x541449899a1112250a,32,51),(0x4395aae4c615527b52,32,52),(0x945079acfb304bf960,32,55),(0x961129d8c7811e864,33,33),(0x945530f37f60ddafe8,33,45),(0x382dad6de47153be26,33,52),(0xd1dd8ad7748b3e82a,33,55),(0x89af7c62ecdbaa5ec,35,39),(0x357399be7450a9868c,35,40),(0x58e8ee78b70095d48,35,42),(0x1c000211b2cdce9f0,38,43),(0x19d4ef6eaf329639c,39,43),(0x1d704ca76ddb95db0,39,45),(0xc5a3c2a4e77882213,39,50),(0xcac82dff014f9c458,40,46),(0xe0b77285f56a4fa65,40,48),(0x1ebccb97de96f7ebe,40,50),(0xc6098daccc7c07d34,41,45),(0x733383d87c7e0f83b,41,48),(0x14ffb66b287975c5ce,44,52),(0xb2c28ca530c122706,46,46),(0x402372f48c3e306c69,48,48)]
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
theorem conclusion : AffineWireTree.Solves t12731 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12731

namespace W113Vega13.C00.N12733
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12733
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12733.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1fdeb3bd991389b8f7d288,0x110201000110,[.raw 2 0x35fdfd7 8 0x13702012f020704]⟩,⟨2,0x1852761080935866510ca2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x3bd3886665fe7933a19fa,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x2a7969a732f77629f81d8,0x120100101100,[.raw 2 0x37df75f 8 0x13402012b020404]⟩,⟨2,0x1f90b92d530e678c6f019a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x29f895863e4a46326fc06,0x110101001201,[.raw 2 0x35ddf7d 8 0x136020304013502]⟩,⟨2,0x30b5a9c361449e672d2a4,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013702]⟩,⟨2,0x1c5015a5b2f67274fcf60,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x298aedba915e3a8b8724c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x152c597febd8dd574cbbe,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12733.length) := [(0x3e72d3f14a42d8269fbfbc,3,13),(0x4da27d6ce8de891af62f1c,3,15),(0x1991dd425d57b56dbd95dc,3,17),(0x42c4be9ad76e0c80562ec,3,19),(0x53afbcb954c92b293a5f5c,3,26),(0x18ea4b99e7e76d07682a14,3,27),(0x3d25408af980bc8a308c90,3,28),(0x54aeb6224a841907de0d1c,3,29),(0xa442edfa9eaf42f2786bc8,3,32),(0x453df53cfce861d85565a,3,39),(0x53cdc8d494897978bd958,3,41),(0xbc0bbaf6a780002b4b43e,3,42),(0x15e82e995902ec9e024f98,9,26),(0x3fdb4869b6958980cc3508,11,24),(0xa57417dd401b94b702d0d0,11,45),(0x2efcef1fbae7192e16dd6,11,50),(0x9cdd6472218cb00897ca40,11,54),(0xf1365aae844d17ddfb348,13,24),(0x5fdb0815b6f59f580e1a44,13,35),(0xf8bf9c2a6cde56a314cc0,13,50),(0x12bbbaa72af3717c69f780,13,52),(0xe4ccd64ad41a31eb48384,14,26),(0x59bf945d90b411bbbadc,14,48),(0x65905c3a27a1b31439f388,16,35),(0x405202654ae36daa88be,16,48),(0x2469589683aec784974f78,18,35),(0x5c10123e69ebcfbc063ee,19,48),(0x379396f1fd0a1ef0c99bc,22,26),(0x8329d41a0829412218594,22,35),(0x1b70a8f45efa8a01e101c,24,25),(0x2e2bebaa2921d5e937aa3c,24,29),(0xf171eb5a90437b9795e9a4,24,34),(0xc14ace86b45f8cae18f8,24,40),(0x1f8b8adb4b6dc4a1bbbafe,24,43),(0x8edb646ac2c5a2fda41214,24,51),(0xbf3d6b0f11ad23056c7c4,25,35),(0x7b5cce2e35188387a2792,25,50),(0xecdba4f0ef52704ec7042,25,54),(0x79164f0150645c2807e74,26,26),(0x6e48faf1ccc9ac1a6a590e,26,52),(0x179b97d060d84c914ae494,26,55),(0x27e126f87d7b06ceba4678,29,29),(0x1a0df5a78a18ade57aea84,29,32),(0xa6adcc0535409c42046bac,29,35),(0x5b1380c2b36ff48e5c,29,44),(0x9df25645b9b44e1a8700c,29,50),(0x1127a7b7c260a6e856bbee,29,52),(0x2084f4b6db282b530f9c72,29,54),(0x329309102b09f761e2c266,29,55),(0x3c65c3f2423f05ef72661c,32,34),(0x32c41082184337bef76,32,40),(0x4fb3b37ef605b6c102165c,32,51),(0xdf3d8ab11bd60cc2b45752,34,45),(0x6215998b04038fa9d50854,34,50),(0x184842213fde5dfae4491b4,34,54),(0x78ff9924006395f8780f8,35,39),(0x36f848eb85fd54c29830a,35,40),(0xe49854f10bd874b2f8e7e,35,41),(0x39cec46f0032e403f63a,39,52),(0x1f4be2c19a4586f680342,40,46),(0x303c6f1775aa23c91d632,40,50),(0x324e500b1af0f9b6467e8,40,54),(0x6c63b050205f6b876dacc,43,44),(0x8c0f2cc60e733066379d1b,43,45),(0x93886bb7394878c7b828f,43,48),(0x1d9f8bb3122113450bc688,43,52),(0x1829ad30df2b310113e523,45,46),(0x1fb05f98e5c95f3eebd4a2,45,47),(0x41880127b4a90b43c9af60,45,51),(0x1991983f07974071ac52e2,46,48),(0x2b85648536a505e834c1f0,46,51),(0x13ee62f0e780a2d7acb3b2,48,51),(0x4cea692c9da17336a00a9,48,55),(0x293dee54412e86644dbda5,49,55),(0x49a5b69956fe5e0f815a7c,51,54),(0xc458d079806544d992ca0a,52,55),(0x87ac678617602397d3343f,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x75db26aa966a27dbb7838,![2,-3,-1,0,1,1,2,1,1,1,0,-2,-4]),(0xc27fbd34be446d32d94,![40,23,19,0,-29,-23,16,28,-23,-30,32,19,-34]),(0x35a047446f1ebb0afc6c,![17,-40,-2,0,-16,-4,-1,15,2,22,7,0,13]),(0xfb350b1d81093edc10870,![2,-1,-1,0,1,1,0,-3,2,1,0,0,-4])]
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
theorem conclusion : AffineWireTree.Solves t12733 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12733

namespace W113Vega13.C00.N12734
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12734
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12734.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2778196210840a7b9b60775e800,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0xa36e7602ef679cc6d3896b002ce,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xf327e9b7306e63d8352b2cc00,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x6d2eec436720b81d075a589fc9e,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x2f905c537fda8ea1949cb217c4a,0x110101000112,[.raw 2 0x35ddfd7 8 0x136020104013702]⟩,⟨2,0x5a08515675666a4ec59ad6553e,0x110101001201,[.raw 2 0x35ddf7d 8 0x136020304013502]⟩,⟨2,0x56a778b2a511584bd3ab9deaf74,0x1001010111002,[.raw 2 0x1f7757f 8 0x137020136020104]⟩,⟨2,0x44607b8b658d009a83799fe7a1a,0x110101000102,[.raw 2 0x35ddfdf 8 0x136020137020104]⟩,⟨2,0x3a0d725eabff3dddbb4344e9ea,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x10d36b6e620cfbf55a8a9b7918c,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0xfcc8d7c2608b5d14833335a3ee,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x908d01b5f7177d44462903efc4,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020134020404]⟩,⟨2,0xa4ff5c61cd822af8d61aa71d56,0x1001010211011,[.raw 2 0x1f77d75 12 0x1370201040134012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12734.length) := [(0x80b2c9205412aa27b827162af30,1,24),(0x74d92a4569fb60a5601c10499e8,1,32),(0x4a1459f486456fc4066f9dfbf08,3,13),(0x1bb98130e797f12df43cff65c560,3,15),(0x486cfc7e7729d58c2986354eac74,3,25),(0x3f0cb00ea9ffe315290f6d7fad8,3,26),(0x1a963baebd181c019f040dc240a,3,40),(0x22b71c6a52d97817194a7d7ae20,3,41),(0x5b030a6118904ef6a6d98f49765a,3,46),(0x8c14db165b5001d2e1631de8318,9,29),(0x1f6124149786431d54ddfa67e170,13,35),(0x4a984f55065bdb91d94a70db98a,13,43),(0x490e80be732313b7ecae1e36e82,13,50),(0x6516e1dbefdf7290cbecda50cf4,14,43),(0x27867d9b59a85d810000b44b814,14,45),(0xf2b97f8dc0978bd758afd38fed4,14,52),(0x2778893788722fdfb4d0d0b620e,14,54),(0xcd4f21e535fe81dac358ff486e,15,43),(0x2cf1f592aff48a8841b99316ed0,16,50),(0x7edb979957ab6df77854c1c51b6,18,45),(0x54286e55e830bff684a088cedc,18,48),(0x58ac1228585b57495ff63ce35f0,19,24),(0x1089fa1d704f488f4424e7dacac,19,32),(0x3b58114557387f621b6a00ee012,19,53),(0x2a72af7d2f7e4dfb9bffbfffaac,24,29),(0x11a79030dfb4b0f72b15ba6a8c2a,24,43),(0x1ff918014ea1c7fe15cb3212bdca,24,51),(0x188ee833ebf372abd6d45d8efa52,24,52),(0x20535577a71cc71761d1db04cd0,25,29),(0x18304c1ab7d7a0e05f209d9a160,25,32),(0x15fbaf862c33be73bd302862219c,25,35),(0x15074ccf548c5317ede24fb33f0,26,29),(0x11bd1d669f281476a9a87c797340,26,35),(0x1b02fe010e7af0d7fbad086cd11a,26,52),(0x7ac87a5fc92a37edbeddacdeb0,27,43),(0x57def73aeb3b18a44757c120c18,29,29),(0x11922bd71c6fc10109d32e1f50e4,29,32),(0x55aff36e46514528e36c81de4c0,29,44),(0x121f8434442f82ccde9836087aaa,29,50),(0xb33f642833edaf4df94116845b4,29,54),(0xc1b8ffe1a55afcabb7a81e4e4c,30,50),(0x2e1434618f1bfd65a1e8d5867a4,31,43),(0x42487aa11abaeb6838a8e35d2c0,31,52),(0x29ea72584aa80f3d7487d1377fc6,32,51),(0x196bc8db9a84effcaacf1b450a7c,32,52),(0x98eefa77b2312cf31fb3bdba3e,33,43),(0x47b91abb2a00fe8aae9c33a921e,33,52),(0x37c1da607a196dec40fb6cfd280,35,39),(0x415638232884a79551d0fce9c6,35,40),(0x3050981837edae5724fb793ab22,35,41),(0x5ef53b0c5582055ae4ae324bd942,35,46),(0x689c96f57f1cbb59dfadf74f93d2,35,55),(0xf20bb0dc1686a74809def8b84e,39,45),(0x264669ec74bd540b77fdec7fab,39,48),(0x80b6a93ef745239dc885b068d5,39,52),(0xb0e29c9b786b9ab621122939c3,39,53),(0x197371edce24bd32a541eeb0410,39,54),(0x4ae7555d1bb53a46b9e190fecb,40,50),(0x46e3f528542a786d703ccada1,42,43),(0x742e5e69a8061a5b6d0207273a3,43,44),(0x1a4d01ecb01decf13c0f1b5dc1b4,43,45),(0x82c65d59542557686822eb408bc,43,53),(0x3cfbf924be91c786935208de548,44,52),(0xe23f4bc490441de6c45edfa034e,45,49),(0x23cd2832062409dbf1290d035e49,45,52),(0x2bcd0289a6421e05376b1c5f8df,45,54),(0x5e8ab75ac7081c73eba85c28a64,46,46),(0x5e2594076e85c2d9cbb3d74ce44,46,55),(0xe367f971f1183ccaa93517977d,48,50),(0xd360d4d67a35185ede31b9db81,51,54),(0x5e4581ad825aba7c60ca38452aa,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x19298532ca733871b96a71f26f8,![0,1,4,-1,-1,-2,0,0,-2,-3,0,3,4]),(0xe46e1b6862902cdf0e9a021d8,![10,19,-2,40,-8,-1,6,9,-20,8,6,10,-12]),(0x14a2e46d9647f25511aee38b77c,![1,3,3,4,-1,-1,-2,3,-1,-4,-1,-3,2]),(0x337e6002a62d345554e3398d5a8,![3,-2,2,-3,-1,-1,0,1,0,-4,-1,0,0]),(0x4115b4a9933e3a172fcaa620ee0,![2,1,-1,-2,0,0,1,-3,1,0,2,1,-4]),(0x5d1562fdeb9f5e9456ee1aa18,![2,-19,-40,6,12,8,-4,16,5,-23,14,-15,-6]),(0x24c5a4e416937e55f6f4cd8d4,![8,-6,17,-19,-3,-16,17,-1,4,-40,0,-2,8])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t12734 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12734

namespace W113Vega13.C00.N12735
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12735
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12735.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1afaf58570d63e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x326fa94b81e96,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x3a6e5f46b4c9e,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013302]⟩,⟨2,0x89934a1561de8,0x1000210101100,[.raw 2 0x1ff775f 22 0x13302012a01290128012701261421461d141a01af11]⟩,⟨2,0x64cdc7fefca68,0x110101011002,[.raw 2 0x35ddd7f 8 0x135020404013102]⟩,⟨2,0x33da3e97d6668,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x529fe73853634,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x612d763a00412,0x110101001002,[.raw 2 0x35ddf7f 27 0x135020f320f310f2d052c1422061d081a021906180215060d2817]⟩,⟨2,0x420e4d7a3ac,0x120100101100,[.raw 2 0x37df75f 8 0x13402012b020404]⟩,⟨2,0x122bc0e43a108,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0xb267eb6afb9de,0x1001010110112,[.raw 2 0x1f775d7 27 0xf320f310f2d052c1422061d081a021906180215060d2817013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12735.length) := [(0x18bb881fe65fd4,1,22),(0x15280e5bc7bfe0,1,32),(0xae206e584d87e,2,39),(0x4f0a6e06f87b90,3,3),(0x24e2451346da48,3,16),(0x4b18ecf39f5fd0,3,29),(0xead5443a82ebc,3,30),(0x50b47b29af8f8,3,40),(0x3c4e47248c14a0,3,46),(0x1017e537c13d8,3,53),(0x11f594105dd059e,4,53),(0x3576b1302b88a,9,39),(0xa064e5c056490,11,26),(0x1fc419fe614670,11,33),(0x2aa5309240bbee,11,46),(0x192300e98180,13,13),(0xa6010a879942b8,13,35),(0xf551a318ee874,13,46),(0xadf7f79adcb3a,13,50),(0xe82e214e619aa,13,53),(0xb8f2067ab63ba,14,45),(0x8360b62e1a572,14,49),(0x44f1897c334d2,16,48),(0xf0928d4f09f28,16,50),(0x230e47609026c,19,50),(0x3422b6a95b2dc,24,24),(0x1925e43c370398,24,25),(0x14aeb40a15b090,24,29),(0x6c1e4dc4431254,24,34),(0xacf248ee1df52,24,46),(0xc7485223973f8,24,48),(0xc5f70d084fefc,24,50),(0x3ac02eb8854706,24,51),(0x3f26125d1f3f4,24,53),(0xf22da7acd285c,25,29),(0x1007e179a0f650,25,32),(0x90472e4fb478,25,35),(0x5adac47522528,25,43),(0x173c3b5137c334,25,45),(0x1ad99c3d7ebbb6,25,50),(0x2959a08261b4c,26,26),(0x95d4c4f6d3c6c,26,29),(0x1b6763c9fbc98,26,34),(0x4f7678392e04ec,26,35),(0x1e5902a7e4b878,27,35),(0x230e47609026c,27,50),(0x1ccb323c699e4c,28,35),(0x126cab1acd8324,29,29),(0xc19d774e84da4,29,32),(0xa2dfb803f97e,29,39),(0x32ae848d2e5944,29,44),(0x23c559925c9110,29,48),(0x1193c7828058d8,29,53),(0x1d48f6b14a84,30,52),(0x7d4787445f380,32,34),(0x4c83acc11d4f28,32,51),(0x272e15ec53fe2e,32,52),(0xab15024952a74,32,53),(0xd0e13ed40d30c,33,52),(0x246729bb4f86a,33,53),(0x26f2cb4d39d44,35,41),(0xa86f432fefde8,35,42),(0x317e13000b6d9c,35,44),(0x2edb244edda,39,43),(0x2b6c8f65e775,39,45),(0x571998dad0e1,39,48),(0x1724c2a4dab47,42,45),(0x1d2845b0413e22,43,45),(0x3a91ed629508,43,51),(0x311a546a288377,44,50),(0x5eff9c75d07c33,45,49),(0x5901d45c644ca0,45,51),(0x5dd73fb2a3814,46,51),(0x1b9fecfe8859e5,48,51),(0x36c7136e558d7,48,52),(0x327addf9619c19,48,53),(0x42cdea4da5d9ba,49,50)]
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
theorem conclusion : AffineWireTree.Solves t12735 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12735

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve12735 : AffineWireTree.Solves t12735 goal := N12735.conclusion
theorem solve12734 : AffineWireTree.Solves t12734 goal := N12734.conclusion
theorem solve12733 : AffineWireTree.Solves t12733 goal := N12733.conclusion
theorem solve12732 : AffineWireTree.Solves t12732 goal := AffineWireTree.combine t12732 l12732 goal solve12733 solve12734
theorem solve12731 : AffineWireTree.Solves t12731 goal := N12731.conclusion
theorem solve12730 : AffineWireTree.Solves t12730 goal := N12730.conclusion
theorem solve12729 : AffineWireTree.Solves t12729 goal := N12729.conclusion
theorem solve12728 : AffineWireTree.Solves t12728 goal := AffineWireTree.combine t12728 l12728 goal solve12729 solve12730
theorem solve12727 : AffineWireTree.Solves t12727 goal := N12727.conclusion
theorem solve12726 : AffineWireTree.Solves t12726 goal := AffineWireTree.combine t12726 l12726 goal solve12727 solve12728
theorem solve12725 : AffineWireTree.Solves t12725 goal := AffineWireTree.combine t12725 l12725 goal solve12726 solve12731
theorem solve12724 : AffineWireTree.Solves t12724 goal := AffineWireTree.combine t12724 l12724 goal solve12725 solve12732
theorem solve12723 : AffineWireTree.Solves t12723 goal := AffineWireTree.combine t12723 l12723 goal solve12724 solve12735
theorem solve12722 : AffineWireTree.Solves t12722 goal := N12722.conclusion
theorem solve12721 : AffineWireTree.Solves t12721 goal := N12721.conclusion
theorem solve12720 : AffineWireTree.Solves t12720 goal := AffineWireTree.combine t12720 l12720 goal solve12721 solve12722
theorem solve12719 : AffineWireTree.Solves t12719 goal := N12719.conclusion
theorem solve12718 : AffineWireTree.Solves t12718 goal := N12718.conclusion
theorem solve12717 : AffineWireTree.Solves t12717 goal := N12717.conclusion
theorem solve12716 : AffineWireTree.Solves t12716 goal := AffineWireTree.combine t12716 l12716 goal solve12717 solve12718
theorem solve12715 : AffineWireTree.Solves t12715 goal := AffineWireTree.combine t12715 l12715 goal solve12716 solve12719
theorem solve12714 : AffineWireTree.Solves t12714 goal := N12714.conclusion
theorem solve12713 : AffineWireTree.Solves t12713 goal := N12713.conclusion
theorem solve12712 : AffineWireTree.Solves t12712 goal := N12712.conclusion
theorem solve12711 : AffineWireTree.Solves t12711 goal := AffineWireTree.combine t12711 l12711 goal solve12712 solve12713
theorem solve12710 : AffineWireTree.Solves t12710 goal := AffineWireTree.combine t12710 l12710 goal solve12711 solve12714
theorem solve12709 : AffineWireTree.Solves t12709 goal := N12709.conclusion
theorem solve12708 : AffineWireTree.Solves t12708 goal := N12708.conclusion
theorem solve12707 : AffineWireTree.Solves t12707 goal := AffineWireTree.combine t12707 l12707 goal solve12708 solve12709
theorem solve12706 : AffineWireTree.Solves t12706 goal := N12706.conclusion
theorem solve12705 : AffineWireTree.Solves t12705 goal := AffineWireTree.combine t12705 l12705 goal solve12706 solve12707
theorem solve12704 : AffineWireTree.Solves t12704 goal := AffineWireTree.combine t12704 l12704 goal solve12705 solve12710
theorem solve12703 : AffineWireTree.Solves t12703 goal := AffineWireTree.combine t12703 l12703 goal solve12704 solve12715
theorem solve12702 : AffineWireTree.Solves t12702 goal := N12702.conclusion
theorem solve12701 : AffineWireTree.Solves t12701 goal := N12701.conclusion
theorem solve12700 : AffineWireTree.Solves t12700 goal := AffineWireTree.combine t12700 l12700 goal solve12701 solve12702
theorem solve12699 : AffineWireTree.Solves t12699 goal := N12699.conclusion
theorem solve12698 : AffineWireTree.Solves t12698 goal := N12698.conclusion
theorem solve12697 : AffineWireTree.Solves t12697 goal := AffineWireTree.combine t12697 l12697 goal solve12698 solve12699
theorem solve12696 : AffineWireTree.Solves t12696 goal := N12696.conclusion
theorem solve12695 : AffineWireTree.Solves t12695 goal := N12695.conclusion
theorem solve12694 : AffineWireTree.Solves t12694 goal := AffineWireTree.combine t12694 l12694 goal solve12695 solve12696
theorem solve12693 : AffineWireTree.Solves t12693 goal := N12693.conclusion
theorem solve12692 : AffineWireTree.Solves t12692 goal := N12692.conclusion
theorem solve12691 : AffineWireTree.Solves t12691 goal := AffineWireTree.combine t12691 l12691 goal solve12692 solve12693
theorem solve12690 : AffineWireTree.Solves t12690 goal := AffineWireTree.combine t12690 l12690 goal solve12691 solve12694
theorem solve12689 : AffineWireTree.Solves t12689 goal := AffineWireTree.combine t12689 l12689 goal solve12690 solve12697
theorem solve12688 : AffineWireTree.Solves t12688 goal := N12688.conclusion
theorem solve12687 : AffineWireTree.Solves t12687 goal := N12687.conclusion
theorem solve12686 : AffineWireTree.Solves t12686 goal := N12686.conclusion
theorem solve12685 : AffineWireTree.Solves t12685 goal := AffineWireTree.combine t12685 l12685 goal solve12686 solve12687
theorem solve12684 : AffineWireTree.Solves t12684 goal := N12684.conclusion
theorem solve12683 : AffineWireTree.Solves t12683 goal := AffineWireTree.combine t12683 l12683 goal solve12684 solve12685
theorem solve12682 : AffineWireTree.Solves t12682 goal := AffineWireTree.combine t12682 l12682 goal solve12683 solve12688
theorem solve12681 : AffineWireTree.Solves t12681 goal := N12681.conclusion
theorem solve12680 : AffineWireTree.Solves t12680 goal := N12680.conclusion
theorem solve12679 : AffineWireTree.Solves t12679 goal := AffineWireTree.combine t12679 l12679 goal solve12680 solve12681
theorem solve12678 : AffineWireTree.Solves t12678 goal := AffineWireTree.combine t12678 l12678 goal solve12679 solve12682
theorem solve12677 : AffineWireTree.Solves t12677 goal := N12677.conclusion
theorem solve12676 : AffineWireTree.Solves t12676 goal := AffineWireTree.combine t12676 l12676 goal solve12677 solve12678
theorem solve12675 : AffineWireTree.Solves t12675 goal := AffineWireTree.combine t12675 l12675 goal solve12676 solve12689
theorem solve12674 : AffineWireTree.Solves t12674 goal := AffineWireTree.combine t12674 l12674 goal solve12675 solve12700
theorem solve12673 : AffineWireTree.Solves t12673 goal := AffineWireTree.combine t12673 l12673 goal solve12674 solve12703
theorem solve12672 : AffineWireTree.Solves t12672 goal := N12672.conclusion
theorem solve12671 : AffineWireTree.Solves t12671 goal := N12671.conclusion
theorem solve12670 : AffineWireTree.Solves t12670 goal := N12670.conclusion
theorem solve12669 : AffineWireTree.Solves t12669 goal := AffineWireTree.combine t12669 l12669 goal solve12670 solve12671
theorem solve12668 : AffineWireTree.Solves t12668 goal := N12668.conclusion
theorem solve12667 : AffineWireTree.Solves t12667 goal := N12667.conclusion
theorem solve12666 : AffineWireTree.Solves t12666 goal := N12666.conclusion
theorem solve12665 : AffineWireTree.Solves t12665 goal := N12665.conclusion
theorem solve12664 : AffineWireTree.Solves t12664 goal := AffineWireTree.combine t12664 l12664 goal solve12665 solve12666
theorem solve12663 : AffineWireTree.Solves t12663 goal := AffineWireTree.combine t12663 l12663 goal solve12664 solve12667
theorem solve12662 : AffineWireTree.Solves t12662 goal := AffineWireTree.combine t12662 l12662 goal solve12663 solve12668
theorem solve12661 : AffineWireTree.Solves t12661 goal := AffineWireTree.combine t12661 l12661 goal solve12662 solve12669
theorem solve12660 : AffineWireTree.Solves t12660 goal := AffineWireTree.combine t12660 l12660 goal solve12661 solve12672
theorem solve12659 : AffineWireTree.Solves t12659 goal := AffineWireTree.combine t12659 l12659 goal solve12660 solve12673
theorem solve12658 : AffineWireTree.Solves t12658 goal := N12658.conclusion
theorem solve12657 : AffineWireTree.Solves t12657 goal := N12657.conclusion
theorem solve12656 : AffineWireTree.Solves t12656 goal := N12656.conclusion
theorem solve12655 : AffineWireTree.Solves t12655 goal := N12655.conclusion
theorem solve12654 : AffineWireTree.Solves t12654 goal := AffineWireTree.combine t12654 l12654 goal solve12655 solve12656
theorem solve12653 : AffineWireTree.Solves t12653 goal := AffineWireTree.combine t12653 l12653 goal solve12654 solve12657
theorem solve12652 : AffineWireTree.Solves t12652 goal := AffineWireTree.combine t12652 l12652 goal solve12653 solve12658
theorem solve12651 : AffineWireTree.Solves t12651 goal := AffineWireTree.combine t12651 l12651 goal solve12652 solve12659
theorem solve12650 : AffineWireTree.Solves t12650 goal := AffineWireTree.combine t12650 l12650 goal solve12651 solve12720
theorem solve12649 : AffineWireTree.Solves t12649 goal := AffineWireTree.combine t12649 l12649 goal solve12650 solve12723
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
    have v11714 : Valid t11714 x := by
      refine push_valid 38 t8832 ⟨negLinear l8832, true⟩ x v8832 ?_
      change 0 < evalLinear (negLinear l8832) x
      rw [evalLinear_neg, e8832]
      exact neg_pos.mpr (hneg 5771 (by decide))
    have e11714 : evalLinear l11714 x = signedMass w 4920 := eval_mask w 4920 l11714 (by decide +kernel)
    have v12104 : Valid t12104 x := by
      refine push_valid 38 t11714 ⟨negLinear l11714, true⟩ x v11714 ?_
      change 0 < evalLinear (negLinear l11714) x
      rw [evalLinear_neg, e11714]
      exact neg_pos.mpr (hneg 4920 (by decide))
    have e12104 : evalLinear l12104 x = signedMass w 7512 := eval_mask w 7512 l12104 (by decide +kernel)
    have v12105 : Valid t12105 x := by
      refine push_valid 38 t12104 ⟨l12104, false⟩ x v12104 ?_
      change 0 ≤ evalLinear l12104 x
      rw [e12104]
      exact hpos 7512 (by decide)
    have e12105 : evalLinear l12105 x = signedMass w 4921 := eval_mask w 4921 l12105 (by decide +kernel)
    have v12106 : Valid t12106 x := by
      refine push_valid 38 t12105 ⟨l12105, false⟩ x v12105 ?_
      change 0 ≤ evalLinear l12105 x
      rw [e12105]
      exact hpos 4921 (by decide)
    have e12106 : evalLinear l12106 x = signedMass w 1423 := eval_mask w 1423 l12106 (by decide +kernel)
    have v12107 : Valid t12107 x := by
      refine push_valid 38 t12106 ⟨l12106, false⟩ x v12106 ?_
      change 0 ≤ evalLinear l12106 x
      rw [e12106]
      exact hpos 1423 (by decide)
    have e12107 : evalLinear l12107 x = signedMass w 4775 := eval_mask w 4775 l12107 (by decide +kernel)
    have v12108 : Valid t12108 x := by
      refine push_valid 38 t12107 ⟨l12107, false⟩ x v12107 ?_
      change 0 ≤ evalLinear l12107 x
      rw [e12107]
      exact hpos 4775 (by decide)
    have e12108 : evalLinear l12108 x = signedMass w 4412 := eval_mask w 4412 l12108 (by decide +kernel)
    have v12109 : Valid t12109 x := by
      refine push_valid 38 t12108 ⟨l12108, false⟩ x v12108 ?_
      change 0 ≤ evalLinear l12108 x
      rw [e12108]
      exact hpos 4412 (by decide)
    have e12109 : evalLinear l12109 x = signedMass w 3667 := eval_mask w 3667 l12109 (by decide +kernel)
    have v12649 : Valid t12649 x := by
      refine push_valid 38 t12109 ⟨negLinear l12109, true⟩ x v12109 ?_
      change 0 < evalLinear (negLinear l12109) x
      rw [evalLinear_neg, e12109]
      exact neg_pos.mpr (hneg 3667 (by decide))
    exact solve12649 x (fun j => hw.nonneg _) (weights_mass w hw) v12649
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := W113Vega13.PhysicalCase.solution
