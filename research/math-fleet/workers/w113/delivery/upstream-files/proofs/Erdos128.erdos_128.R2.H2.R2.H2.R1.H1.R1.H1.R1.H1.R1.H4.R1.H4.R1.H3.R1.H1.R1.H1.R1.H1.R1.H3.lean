import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
def t12110 := AffineClosure.positive t12109 l12109
def l12110 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,-1,-1]
def t12111 := AffineClosure.positive t12110 l12110
def l12111 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1]
def t12227 := AffineClosure.negative t12111 l12111
def l12227 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,1,1]
def t12397 := AffineClosure.negative t12227 l12227
def l12397 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t12398 := AffineClosure.positive t12397 l12397
def l12398 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t12399 := AffineClosure.positive t12398 l12398
def t12400 := AffineClosure.negative t12398 l12398
def l12400 : Linear 13 := ![-1,-1,1,1,1,-1,-1,1,1,-1,1,1,-1]
def t12401 := AffineClosure.positive t12400 l12400
def l12401 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t12402 := AffineClosure.positive t12401 l12401
def l12402 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,1,1]
def t12403 := AffineClosure.positive t12402 l12402
def l12403 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t12404 := AffineClosure.positive t12403 l12403
def t12405 := AffineClosure.negative t12403 l12403
def l12405 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t12406 := AffineClosure.positive t12405 l12405
def t12407 := AffineClosure.negative t12405 l12405
def l12407 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t12408 := AffineClosure.positive t12407 l12407
def l12408 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t12409 := AffineClosure.positive t12408 l12408
def t12410 := AffineClosure.negative t12408 l12408
def t12411 := AffineClosure.negative t12407 l12407
def t12412 := AffineClosure.negative t12402 l12402
def l12412 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t12413 := AffineClosure.positive t12412 l12412
def l12413 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t12414 := AffineClosure.positive t12413 l12413
def l12414 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t12415 := AffineClosure.positive t12414 l12414
def t12416 := AffineClosure.negative t12414 l12414
def l12416 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,1,1,1,-1]
def t12417 := AffineClosure.positive t12416 l12416
def l12417 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t12418 := AffineClosure.positive t12417 l12417
def t12419 := AffineClosure.negative t12417 l12417
def t12420 := AffineClosure.negative t12416 l12416
def l12420 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t12421 := AffineClosure.positive t12420 l12420
def t12422 := AffineClosure.negative t12420 l12420
def t12423 := AffineClosure.negative t12413 l12413
def l12423 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t12424 := AffineClosure.positive t12423 l12423
def t12425 := AffineClosure.negative t12423 l12423
def l12425 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t12426 := AffineClosure.positive t12425 l12425
def l12426 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12427 := AffineClosure.positive t12426 l12426
def t12428 := AffineClosure.negative t12426 l12426
def t12429 := AffineClosure.negative t12425 l12425
def t12430 := AffineClosure.negative t12412 l12412
def l12430 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t12431 := AffineClosure.positive t12430 l12430
def t12432 := AffineClosure.negative t12430 l12430
def t12433 := AffineClosure.negative t12401 l12401
def t12434 := AffineClosure.negative t12400 l12400
def l12434 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t12435 := AffineClosure.positive t12434 l12434
def l12435 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t12436 := AffineClosure.positive t12435 l12435
def t12437 := AffineClosure.negative t12435 l12435
def t12438 := AffineClosure.negative t12434 l12434
def l12438 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t12439 := AffineClosure.positive t12438 l12438
def t12440 := AffineClosure.negative t12438 l12438
def t12441 := AffineClosure.negative t12397 l12397
def l12441 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t12442 := AffineClosure.positive t12441 l12441
def l12442 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t12443 := AffineClosure.positive t12442 l12442
def l12443 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t12444 := AffineClosure.positive t12443 l12443
def t12445 := AffineClosure.negative t12443 l12443
def l12445 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t12446 := AffineClosure.positive t12445 l12445
def t12447 := AffineClosure.negative t12445 l12445
def l12447 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12448 := AffineClosure.positive t12447 l12447
def t12449 := AffineClosure.negative t12447 l12447
def t12450 := AffineClosure.negative t12442 l12442
def l12450 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t12451 := AffineClosure.positive t12450 l12450
def t12452 := AffineClosure.negative t12450 l12450
def l12452 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t12453 := AffineClosure.positive t12452 l12452
def t12454 := AffineClosure.negative t12452 l12452
def l12454 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12455 := AffineClosure.positive t12454 l12454
def l12455 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t12456 := AffineClosure.positive t12455 l12455
def t12457 := AffineClosure.negative t12455 l12455
def t12458 := AffineClosure.negative t12454 l12454
def t12459 := AffineClosure.negative t12441 l12441
def l12459 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12460 := AffineClosure.positive t12459 l12459
def t12461 := AffineClosure.negative t12459 l12459
def l12461 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12462 := AffineClosure.positive t12461 l12461
def l12462 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t12463 := AffineClosure.positive t12462 l12462
def t12464 := AffineClosure.negative t12462 l12462
def l12464 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,1,1,1,-1]
def t12465 := AffineClosure.positive t12464 l12464
def l12465 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t12466 := AffineClosure.positive t12465 l12465
def t12467 := AffineClosure.negative t12465 l12465
def t12468 := AffineClosure.negative t12464 l12464
def l12468 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t12469 := AffineClosure.positive t12468 l12468
def t12470 := AffineClosure.negative t12468 l12468
def t12471 := AffineClosure.negative t12461 l12461
end W113Vega13.C00

namespace W113Vega13.C00.N12399
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12399
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12399.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x28c4a72577e6daf289964,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x61b49fc65dfca45cf730,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x1532f14be9cdd56eabe0ca,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xdff054493bfa1eff9ecc4,0x1001010101120,[.raw 2 0x1f7775f 10 0x1380209040133022404]⟩,⟨2,0x5064e15da7c1e9704aa1c,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x182a712da353086d9cb7e,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x7bacb561a25aa81318e1e,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x16e8eb598429c7e965bc8,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0xb7ed413d0dc21db2aee2,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0xa7a34e7b2a72ea1e2b1aa,0x1000010101120,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x392ecbeff8cb56be5bffc,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,0x18866ed3b5f78f5297228,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12f020136020b04]⟩,⟨2,0x8b84bc15c8fd3983489ee,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1bbf471accfc2ed25edb0,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12399.length) := [(0x16a58000bc9e187bc9ace,3,40),(0xa0c6c4f297815125214e,9,42),(0x6eeb834ff42a7d013f00,13,13),(0x1b8907a9d8230adbdff84,13,34),(0x65f27c67a78e0004e6ef8,13,46),(0x20f4fd00e772bf23cebd64,13,51),(0x8b251799508f166097380,14,14),(0x4907874d0043201758dfa0,14,35),(0x1a49b8908c8f1994b7ffc2,14,45),(0x1a337aa23f22d810977fc,15,34),(0xa50a1d684075965863aa,15,40),(0x5436d14a9fa8befee0e5a,15,46),(0x7bad17056c376d68de6c,15,47),(0xbac4a1ee5f7a636034f0a,16,50),(0x29bc465c7c2a9b80f4060,18,18),(0xc2b4db0523fefce3e9b0,18,22),(0x16d646f0409901f66474b8,18,35),(0x2d3d524cb6ea3e5f1983c,18,50),(0xf2e1054b920096b3c536,22,40),(0x840dde72df9c438c7039e,22,45),(0x2e791728d56fe1901333ac,22,56),(0x85b02e3a98b6d1f93a264,23,56),(0x11af4b460c52ecf54673d0,24,29),(0x5b87316a5ee2add6a71284,24,34),(0x5eb6682216ab378c6fe58,24,36),(0x9214a99e4a23393f52a38,24,37),(0x288ecf4dc6d6efbe0d32a,24,40),(0xe70e9f8382fdb8a98df8,24,44),(0x1401d0e0d173af39904f1c,24,47),(0x2b940e76ffedddcf09f1a2,24,54),(0x14970630c9e9825cc61d5c,26,34),(0x135d7c97418f0e8f9b88ac,26,36),(0x8bc3edd9746db7becdb0,26,40),(0x71764194308737f841e6,26,46),(0x1977197569f5a72147413a,26,47),(0x43627d86dfa909d7aede5e,26,56),(0xda5251f7739787de7b3c,28,42),(0x9175d810ce036d15fa55c,28,50),(0xa4d7dcafea6c29693d6ba,28,56),(0x1a4a52c33910da58ad8e4,29,29),(0x8ef2d5f2e9074c7e6693a,29,54),(0x1b5844ddc734fcd33bf436,31,50),(0xb6e27244e0c933463e9f8,31,52),(0xada18cd3e80b97b30c72,32,39),(0x31b2e9ff6984a4267356a,32,48),(0x1f68ad015407b4cdb8f830,33,34),(0xdf18e3b937eef2cf070c,34,41),(0x57d6086644c3deafca764,35,39),(0x67b6f37e141c14cadc542,35,40),(0x195175702e78759ecc0c8,35,42),(0x27b01e9b2407ae05c3cad8,36,48),(0x3e2eedef749eaf18c188e,38,47),(0x8150aeb8f3035b0f37457,38,56),(0x70a1ec5cb8c7fa9bcfd1,39,44),(0x17916eafbb8dd020151d9,39,50),(0x1081eec5c9a268fcadb6b,39,56),(0xbefc617fd86e3887ac2,40,40),(0xe69626e44ed22b84229d,40,46),(0x35cf49034599f3439ffdf,40,51),(0x3722dc4833e5b8fedeeaf,40,52),(0x5c2ea418d343cc159467,40,56),(0xd0bfc6791fc33330d8fb,41,48),(0x2bbfc5b0eaac45e3daf9e,41,51),(0x42147fc5485dbd25e749,42,52),(0x4a26b01215dc30d4adc7dd,43,51),(0xd433fb840e661cfb4cd4b,43,52),(0x37983075abce9b763e68c,44,47),(0xd98a6b7ed4e63f31ab3c7,44,48),(0x2e12c7ed11450d5fd145d0,45,46),(0x29c197dd5b0f66215d208a,45,48),(0x4202e170d56a3259e7ed4,46,51),(0x14727d1cbbda86aa95a5e1,46,53),(0x4180b2959dd71c297abf6,48,54),(0xbc7f537deb31c750be4af,50,53),(0x139f8d2d2a06b42f3a8f37,50,55),(0x109f01d2b46798afed1f4c,52,56),(0x12eb04b580b9e259333bb3,53,56),(0x391e31eb9c3c3e4a1cc61,54,54)]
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
theorem conclusion : AffineWireTree.Solves t12399 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12399

namespace W113Vega13.C00.N12404
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12404
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12404.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,97734,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x2aed4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,40563,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13a02012c020304]⟩,⟨2,60784,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x20c91,0x1010010001211,[.raw 2 0x1df7f75 12 0x13c0132012b06012c020904]⟩,⟨2,0x2f789,0x110010001112,[.raw 2 0x35f7f57 10 0x13c02012f012c012b06]⟩,⟨2,6524,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12b02013b0138013206]⟩,⟨2,0x272f6,0x1000110101120,[.raw 2 0x1fd775f 10 0x13b0136012f06013302]⟩,⟨2,1704,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,82370,0x111001020011,[.raw 2 0x357dff5 30 0x13302143c143b143914365032142d01282824101918180617060f018719]⟩,⟨2,45261,0x1101001011021,[.raw 2 0x177dd7d 8 0x135020136022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12404.length) := [(1454,0,0),(2551,0,1),(2011,0,2),(2935,0,3),(2247,0,4),(839,0,5),(2726,0,6),(2385,0,7),(928,0,8),(2643,0,9),(2182,0,10),(2875,0,11),(3260,0,12),(1617,1,1),(1798,1,2),(1304,1,3),(2996,1,4),(1768,1,5),(2183,1,6),(1418,1,7),(1787,1,8),(1500,1,9),(2283,1,10),(3008,1,11),(2739,1,12),(1221,2,2),(2369,2,3),(1984,2,4),(2961,2,5),(2036,2,6),(2746,2,7),(2909,2,8),(2382,2,9),(2445,2,10),(1700,2,11),(1683,2,12),(1637,3,3),(1171,3,4),(2580,3,5),(1984,3,6),(3457,3,7),(2546,3,8),(3355,3,9),(2721,3,10),(1466,3,11),(1830,3,12),(0x25f0d,3,24),(91777,3,40),(0x192f0,3,57),(1317,4,4),(2432,4,5),(2139,4,6),(1340,4,7),(2457,4,8),(1598,4,9),(2399,4,10),(2778,4,11),(2227,4,12),(1424,5,5),(2693,5,6),(2298,5,7),(2821,5,8),(2150,5,9),(1670,5,10),(1931,5,11),(1964,5,12),(914,6,6),(2357,6,7),(2669,6,8),(2252,6,9),(2591,6,10),(2010,6,11),(1868,6,12),(1582,7,7),(2281,7,8),(3324,7,9),(2277,7,10),(1652,7,11),(2111,7,12),(0x3bf00,7,50),(1393,8,8),(2146,8,9),(1690,8,10),(1955,8,11),(1985,8,12),(1554,9,9),(2391,9,10),(1694,9,11),(2187,9,12),(0x39c433,9,34),(0x1af296,9,54),(0x20c994,9,59),(959,10,10),(2441,10,11),(2708,10,12),(1398,11,11),(2571,11,12),(1229,12,12),(0x20c6b,12,35),(0x1012fe,14,35),(0x6b0e0,15,35),(82280,18,43),(77807,18,54),(0x60e14,23,34),(768,24,39),(0x58d98,24,50),(0x4ab23,25,34),(0x7f873,25,43),(27650,29,60),(0x306ede,34,44),(0x15cc74,34,49),(0x168d35,34,52),(0x8a45d,34,55),(0x1dfc3f,35,36),(0x4c872,35,37),(62039,35,40),(2433,35,42),(0x300f9,35,43),(0x66079,35,45),(0x16bb9d,35,46),(0xd72d9,35,50),(0x3bcf3,35,58),(0x129300,35,59),(15884,37,39),(0x25be3,37,55),(40059,39,44),(38902,39,54),(11010,39,59),(59593,39,60),(31718,40,47),(38499,40,50),(11607,40,54),(30526,40,55),(25942,42,54),(43841,42,60),(0xc0653,43,44),(50616,43,47),(0xfa556,43,49),(0x81bc3,43,52),(0x10ef7b,43,56),(0x65bb0,43,60),(0x4c7b0,44,46),(0x8078a,44,50),(0xbc570,44,54),(0x147edd,44,55),(0x6eeb1,44,59),(0x20f62,45,55),(0x19de8,45,60),(0xcfc4c,46,60),(0x120498,47,54),(0x1f981,47,57),(0x139581,47,59),(0x3db1e,49,59),(0x78a6f,50,57),(0xe4383,50,59),(0x167141,50,60),(0xe9be4,52,54),(0xa819a,52,57),(0x103290,52,59),(0x55e37,52,60),(0x29a8d,54,56),(70822,54,60),(17146,55,56),(0xba10a,55,58),(98668,55,60),(0x39490,58,59),(0xfaaa3,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(643,![3,12,29,-9,-40,5,2,-38,4,28,-2,14,0]),(1122,![5,37,-16,-40,28,-12,-3,-37,-11,-32,-1,28,14]),(1213,![40,2,-21,-26,-12,25,-32,4,24,-1,30,-12,-25]),(1251,![40,7,-15,15,-13,-32,-3,12,-31,17,12,10,21])]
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
theorem conclusion : AffineWireTree.Solves t12404 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12404

namespace W113Vega13.C00.N12406
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12406
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12406.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x9098c6088ef1a060c9e579a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x8ee941792c58ff13202c166,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0xe273b85f44e1532ef51d08,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0xc8b9c8aca06e7931f843c50,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013c020304]⟩,⟨2,0xc90b0002b75e643de555336,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13d02012c0209020306]⟩,⟨2,0x3859b3fb6bafe5b11397ea0,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013b0138012b06]⟩,⟨2,0xc75f671d1fa77287b9c2cae,0x1000210101110,[.raw 2 0x1ff7757 10 0x13b0136012f06013802]⟩,⟨2,0x83c6a0cab4f2a99266ee4f4,0x2010010001111,[.raw 2 0x3df7f55 12 0x13d020304013c013b013806]⟩,⟨2,0x37a0c44f7a1cd283c612ed0,0x1100010101120,[.raw 2 0x17f775f 10 0x13b02013c0133013006]⟩,⟨2,0x179a1a7484ac19614e10b4a,0x111201010001,[.raw 2 0x357ddfd 10 0x13802013b0136012f06]⟩,⟨2,0x7e878a310367fe133fee32,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x621d5de2d1d5346a82ca7e0,0x111001020011,[.raw 2 0x357dff5 30 0x13302143d283b2839143650321430142c0128101910180e17060f019b19]⟩,⟨2,0x5499ad151972cd60c9fcece,0x111001010021,[.raw 2 0x357ddfd 10 0x13302013b0136012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12406.length) := [(0x6ecc0331176b33c782088bc,9,39),(0xde3fd74abfdeae064efe286,13,52),(0xc2d3c389ac19022c0835d06,13,55),(0x1054f0f74347534c28884560,14,35),(0x33774ea13071fc8552a26e60,14,59),(0x3ae0158035b4130ec50f4318,15,35),(0xbecdb8a73f29544aff2488,15,55),(0x844a8c1f9d994476f12712e,16,52),(0x1fa63b64fea5135df67767c8,16,59),(0x70aba4c75701d3e95702e18,17,55),(0x46879aba292507fb91bea2c,20,52),(0xac7e7a1e1fc457180d1793e,22,54),(0xa4f19d3ac6a065f832d51d0,24,24),(0x2ee051ccd33fba5c4201d0,24,40),(0x77d60977fc7e40b646ee066,24,54),(0x9a0d702a1f207f9da62b274,24,55),(0x152781514852b7662cd50018,24,59),(0xce2d256bbb260ce060359b0,24,60),(0x79afd431ce699e887303110,25,25),(0x13c94f6bfaeefb0e95d52318,25,34),(0x2d69e03f8dfa67415825644,25,47),(0xc418444c654049af6b98ca2,25,48),(0x20509d1a4b33641ef93f3dc4,25,59),(0x162f435fbc08277024eabbb4,25,61),(0xa2ad21a2e3713b67912081c,26,35),(0xb5e805faddc834880837adc,26,54),(0x809a238cebf26919104c4d2,26,59),(0x413b72314badadbe881387d4,27,34),(0xb50c1b8a3e4043b91a3b7c,27,46),(0x1f941c3558e8ac9973dc1cd4,27,54),(0x3dbb9f9ca477708b3d9ee64,29,44),(0x2914033938d46489adcb59e,32,44),(0x29ccc33c4deae418057f8b6,32,54),(0x102e00fb455cc75a588e1e70,33,35),(0x653b8c041eec7ba53088544,33,59),(0x7884b15b7c00dbe87e14ffe,34,40),(0xd9cb42b66e2f46c99836fb2,34,44),(0x90ca681295d8927c5e805a0,34,45),(0x5835eafe34cd31b611cd5a4c,34,48),(0x2080e5d423880b6b70aeafd6,34,61),(0x22edc90ae2cfdfe31044272,35,40),(0xb315fb17dd009c0517b4a6,35,41),(0x236a432e7898008e9d1ac84,35,42),(0x132103ed688bb646e0d4ea94,36,57),(0x6cb7894a46c777213c039c,38,52),(0x100cf9a0582c441f20329f9,38,55),(0x2b4fa543f8d796ab5970826,39,44),(0x445e4e6baa8c947e70d482,39,50),(0x468d059d3a97c2493624957,39,52),(0xdaf75c683108f852f00f48,39,59),(0x13cf116da8a3e02878563a,40,40),(0x10362d8bc69109335b56376,40,47),(0x534a93479176cd0ede2872f,40,52),(0xac9331d095944298bc8a9,40,55),(0xd34f2820607b2e80347ea2,40,61),(0x2bcb7989992134c025aa442,41,55),(0xf838074f115934943e216a3,43,43),(0x3a73c4921ca2b716493d2ec3,43,49),(0x18ba534aef1ef6bda81a0cdf,43,53),(0x10ccae375eaa061dd0e3f2c3,44,46),(0xdda00fc60eab0303b4ed7ba,44,54),(0x40018c2b37a24a03b4a339d0,45,48),(0x219749e771fe1063ce448e40,45,61),(0xa46f96d0b295cf2a14e99cc,46,49),(0x12f75f46821e22828c160ef0,46,52),(0x739b0b3bb3d5c495a54b0c6,46,59),(0xda2a3465fe5fa8aacb91363,48,48),(0x15ed54b7b70207f41f8e9d8b,48,57),(0x2cf016a0715e59785f748860,48,61),(0xac3fc044b1db50e8608a751,50,57),(0x6b09b84ca726dedb154a30dc,50,59),(0xa21d96d77ab0f1b1aa1b4de,51,60),(0xb7e991debd9edcbe72053c6,51,61),(0xffaf1e73c085ecf38e32b80,52,57),(0xbd592ac2ba4ff539adf2dec,52,61),(0xae73378967dc5c8cd2a6d0,54,58),(0x47b4a459ab6a137fcd54982,55,55),(0xbf9de74091cf727bcb9b40b,57,61),(0x521cda055b2e8c3b72da9e6,59,61)]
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
theorem conclusion : AffineWireTree.Solves t12406 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12406

namespace W113Vega13.C00.N12409
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12409
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12409.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x26ebedf5a796c2840d8d4316,0x110012001111,[.raw 2 0x35f7f55 10 0x13f013d012d06013c02]⟩,⟨2,0x3d347f318697f2f23677ca13a,0x2010010001111,[.raw 2 0x3df7f55 10 0x13f02013e013c012d06]⟩,⟨2,0x13fcc7adeb80316b8f2065db8,0x1020010001111,[.raw 2 0x1ff7f55 12 0x13f02013e01380136022308]⟩,⟨2,0x1d5752dc9d8ddb5f21f98c7d2,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13f02013d02]⟩,⟨2,0x8d6bf31e2c7da6924a9fad260,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013f013d013c06]⟩,⟨2,0x2691879c5105dd2bd9a68f880,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013d013a013206]⟩,⟨2,0x898ed22f1033b49af20fbb6aa,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x4901f6d35daa1b2fbdb973e68,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13202013d013a012d06]⟩,⟨2,0x70c9383e211dcc264b3edea14,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013e012d012b06]⟩,⟨2,0x3aa6a4fd0084fe0350647db2,0x100102111100,[.raw 2 0x37df55f 10 0x13d0132012d06012b02]⟩,⟨2,0xdd4ea758233c2eddddc5ca2c,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13d013a013206012d02]⟩,⟨2,0x357df4f7489292f49dd936a3a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13a02013d02]⟩,⟨2,0x3f9d366de0b2c0f0402f266ea,0x1000110121100,[.raw 2 0x1fd775f 29 0x143b143905360a343c320530142d012832240e191818040f7319013302]⟩,⟨2,0xc2ff5f58f41fef33d4685182,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13f013d013c06012d02]⟩,⟨2,0x19e23584bcd13e65d5b65741e,0x101102111000,[.raw 2 0x375f57f 10 0x13d02013f013c012d06]⟩,⟨2,0x98f20113b0cddeb7ab8122ad0,0x1020010101110,[.raw 2 0x1ff7757 12 0x13f013e0136022308013802]⟩,⟨2,0x56ea8a527313da847f12c34b6,0x121101010001,[.raw 2 0x375ddfd 12 0x13802013f013e0136022308]⟩,⟨2,0xdb0752ead0c342e3ba5986ee,0x1001200111001,[.raw 2 0x1f7f57d 10 0x12f02013e0136012d06]⟩,⟨2,0xf0de65dc2901a08f5283e1a8,0x1101001011021,[.raw 2 0x177dd7d 8 0x135020136022204]⟩,⟨2,0x4a2c544b8b6b263ef66eef2d2,0x111001020011,[.raw 2 0x357dff5 29 0x13302143b143905360a343c320530142d012832240e191818040f7319]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12409.length) := [(0x1a9bb2c7a507a1c54b5d0f8c4,13,55),(0x50c9451f28fa14b5a471273e,13,63),(0x623c75bed3b243b63f9db803a,14,43),(0x2b41ef7814cb1a34cbb803908a,14,59),(0x779a90021a8f17077675665dc,15,59),(0x24a07021c85ab58693461616a8,16,35),(0x8bfc3ddd6c4e774091db4cee,16,45),(0x11f213c3845b2eebe5a78bcbc8,16,52),(0x8c10c06600def73f422ff49e8,18,61),(0x442db5db75066926f2b094406,19,59),(0xa99e7591a860f8c6fd46c0556,21,63),(0x1a6965c4d1f840f55d35e3adc,24,24),(0x238efe757b95a282915aad6220,24,34),(0x829ecbed87a35f0fc2015c94,24,40),(0x46562b2da1a733d71b1df061e,24,60),(0x698dc043d24dfd8a56d129728,25,25),(0x1a92c5cfa47b82fec11fa895c,25,34),(0x555b2d212b709bf99b3a1442,25,40),(0xae6d053f614ebfdc0a4a496a,25,57),(0x5570966e0a3b22e9c28c4bbf2,25,62),(0x8a015df0a21596f4e99cddeac,25,63),(0x660916b00fe8036b077edd0a0,27,34),(0x22beabe1afadac1d607ecc9bbe,27,54),(0x809b3e5c6c36b02f0082c79d8,29,29),(0x23ef054c0cdf14deb29c071d80,31,34),(0x52e46b10565732f969d460444,32,50),(0x1e58e663c188a6bea319d5b24,32,52),(0x3d2babdea72a539e1c3d605f8,32,55),(0x9599c497012fedccbe4513798,33,35),(0x601b0aa15bdd9e2ef5d8ea578,33,59),(0x1cbe12d4214027c302d20ea78,33,63),(0x48dd62c428feb4b2bf7f7f34e,34,41),(0x8cd9322392a9747d2696aa4,35,39),(0x4f055fc41b9fb87f556432ff0,35,40),(0x1e0be1d291ccde843041af9b6,35,41),(0x75726982dfded49744f5594a0,35,42),(0x24c7db0cff63d0f87ae98d8924,35,46),(0x41cbe5ab182456001853c24e2a,36,57),(0x316d6d1d54aa58f6395d573b,39,44),(0x2234ba53bde0a02fb072ff69f,39,50),(0x11bc2b135dfd9aa2f2fabc923,39,52),(0x2ed889f771568bf8236c827,40,40),(0xf15fcbee0ffb65174aae573,40,47),(0x2be4ff32008bc06f4f348d872,40,52),(0x1747f5198f54d38b7089d3ad7,40,55),(0x1965d2fe169d7ea6a89f98f60,40,57),(0x2aedfdcfcf0a1af066fd71d10,41,55),(0xd36beafeb61db6df099b989,41,57),(0x2030bba4a8fa32ff0af6e57f4,41,63),(0xd42de0ff86a4695093e2b4ad,42,54),(0x41db80abc9d3b00f5ce6efa0,42,57),(0x92a04cadba718fce3af39098,42,59),(0x18f778624856e44043269e6a20,43,51),(0x17970f592c61ee4f972b60d42a,44,48),(0x1dc6bd02b96e4a4e87e7b1815d,44,54),(0xd5165c14980f9a53622522db6,44,55),(0xcd94b4ae906b7884c3019b7f7,44,59),(0x16b0ac3b6c5290a1db7a522b64,44,62),(0x3395a4b8f2305ad1f9699f7f3,45,46),(0x20c5660cb7e81423ae77eec1f3,45,63),(0x12cdb38216e3e4dd5d429e5e0e,46,51),(0xd9ce9d85d3d95f0a1f077da2e,46,53),(0x4c2780a796b94d97af875aeb7,46,55),(0xea4c793ba3ee1c0dad083cde,48,48),(0x1d1a4c319c7a440b325550ffc1,48,57),(0x5a6887b452cb52ab48c5cc050,49,54),(0x1c28fa5c28b489af36c8e2b9c6,50,50),(0x16d3a185a5915bcf86f37d4040,50,54),(0x5f4ff8e738cab254efdefdb89a,50,59),(0x4bf4a37fd72d39f40a845f58f,55,55),(0x212cb50817d4b3a9d4cf0072d,59,59),(0x1b56f2f9718024861bad3b29dc,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t12409 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12409

namespace W113Vega13.C00.N12410
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12410
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12410.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1eac6,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013e012d012b06]⟩,⟨2,88503,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x20e30,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13202013d013a012d06]⟩,⟨2,0x5ad97,0x1010010201111,[.raw 2 0x1df7f55 29 0x53b0a320a30052f0a2e0f2d052b0a2414230a22021908161e19013f02]⟩,⟨2,56289,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013d0132012b06]⟩,⟨2,26411,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013c02]⟩,⟨2,0x2feef,0x111001020011,[.raw 2 0x357dff5 29 0x13302143b143905360a343c320530142d012832240e191818040f7319]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12410.length) := [(416,0,0),(1926,0,1),(3527,0,2),(2616,0,3),(1671,0,4),(2689,0,5),(2771,0,6),(2887,0,7),(2739,0,8),(3765,0,9),(3508,0,10),(2290,0,11),(2132,0,12),(0x19bc65,0,34),(0x406f6c,0,43),(0xc0fdf,0,54),(1311,1,1),(2833,1,2),(2326,1,3),(2233,1,4),(2808,1,5),(2518,1,6),(2479,1,7),(2545,1,8),(2893,1,9),(3360,1,10),(3012,1,11),(2044,1,12),(827,2,2),(2703,2,3),(3084,2,4),(3023,2,5),(2393,2,6),(2584,2,7),(2404,2,8),(1836,2,9),(2885,2,10),(3469,2,11),(2251,2,12),(0x1dad10,2,59),(1289,3,3),(2611,3,4),(2588,3,5),(2720,3,6),(2867,3,7),(2733,3,8),(2719,3,9),(2238,3,10),(2080,3,11),(2848,3,12),(1037,4,4),(2671,4,5),(2731,4,6),(2824,4,7),(2684,4,8),(3220,4,9),(3081,4,10),(2441,4,11),(2321,4,12),(1015,5,5),(2704,5,6),(2385,5,7),(2707,5,8),(2781,5,9),(1774,5,10),(1910,5,11),(3294,5,12),(1262,6,6),(2571,6,7),(2525,6,8),(2427,6,9),(2858,6,10),(2890,6,11),(2546,6,12),(1249,7,7),(2574,7,8),(2506,7,9),(2345,7,10),(2397,7,11),(3101,7,12),(1268,8,8),(2428,8,9),(2849,8,10),(2881,8,11),(2579,8,12),(860,9,9),(2421,9,10),(3115,9,11),(2693,9,12),(247,10,10),(1378,10,11),(3636,10,12),(0x4b51a,10,52),(73966,10,59),(723,11,11),(3218,11,12),(927,12,12),(0x1fbcd,13,59),(2924,14,48),(0x94308,14,59),(25744,15,59),(0x3d73c,16,52),(34678,17,59),(5517,18,59),(0x18d6d,21,59),(56702,22,46),(0x1a057,23,59),(0x1fa06,24,50),(52208,26,59),(20879,29,46),(0x5b6c4,29,52),(0x34ce2,32,48),(0x83d45,32,52),(0x34133,32,59),(0x3963f,33,59),(0x9484fb,34,34),(28067,34,40),(0x2c996f,34,45),(0x2da5e6,34,46),(0x39d0c1,34,52),(0x31473e,34,55),(0x801499,34,58),(0x1786c0,35,35),(27373,35,40),(0x50274e,35,43),(0x5ca6c,35,45),(73722,35,46),(0x2ddbf,35,48),(0x1f7fab,35,55),(32684,36,51),(0x20e3e7,36,55),(0x138d11,36,57),(21429,39,52),(44259,40,50),(14307,40,55),(20573,42,54),(0xcb609,43,45),(0x22044,43,46),(0xa566c,43,51),(0x35a58,43,53),(0x23e685,43,55),(0x7ac42,43,57),(0x3e8d5e,43,58),(0x94739,45,46),(0x91bd6,45,48),(0x143842,46,51),(0x18ac38,46,52),(0x241f5,46,55),(0x79c68,46,58),(0x2c5cf,47,50),(0xa9db1,47,54),(0x2c049,47,57),(0x124fc4,48,51),(0xc401b,48,52),(0xb1132,48,58),(0x3a26b,49,50),(0x6c9fb,49,54),(0x3b4b5,50,53),(0x5d957,50,58),(0x5162a,50,59),(0x764c3,50,62),(0x79b0c,52,54),(0x26744,52,57),(0x232999,52,58),(81930,54,58),(0x33bde,55,57),(0x192d4d,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(79385,![0,2,2,-2,0,-1,-1,-4,-1,-1,2,1,1]),(317,![2,19,22,-23,4,-13,-13,-40,-13,-13,22,12,12]),(207,![40,18,-9,-31,16,4,4,4,4,-25,-39,-15,4]),(310,![38,-16,-30,40,19,-10,-10,-6,-10,-17,13,27,20]),(1302,![5,-40,-18,40,3,6,6,34,6,7,-7,-16,14]),(62486,![4,1,-3,1,2,0,0,-1,0,-3,-1,1,1]),(1255,![40,14,-25,7,22,0,-5,-6,-5,-28,-14,13,8]),(500,![4,11,18,-4,3,-24,6,-8,6,8,-40,-32,27])]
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
theorem conclusion : AffineWireTree.Solves t12410 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12410

namespace W113Vega13.C00.N12411
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12411
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12411.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x267b4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x18e81,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,18127,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013b0138012b06]⟩,⟨2,67693,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013c020304]⟩,⟨2,49018,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013c02]⟩,⟨2,0x377ff,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13a02013d02]⟩,⟨2,35291,0x110210001111,[.raw 2 0x35f7f55 10 0x13b0138013006013c02]⟩,⟨2,66385,0x111201010001,[.raw 2 0x357ddfd 10 0x13802013b0136012f06]⟩,⟨2,85371,0x1000210101110,[.raw 2 0x1ff7757 10 0x13b0136012f06013802]⟩,⟨2,52822,0x1000110101120,[.raw 2 0x1fd775f 10 0x13b0136012f06013302]⟩,⟨2,23210,0x111001010021,[.raw 2 0x357ddfd 10 0x13302013b0136012f06]⟩,⟨2,9094,0x1101001011021,[.raw 2 0x177dd7d 8 0x135020136022204]⟩,⟨2,0x19e28,0x111001020011,[.raw 2 0x357dff5 23 0x13302053e053b05390a320a24021904180217020f1913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12411.length) := [(3075,0,0),(6385,0,1),(5084,0,2),(5453,0,3),(5534,0,4),(4551,0,5),(4552,0,6),(4601,0,7),(5240,0,8),(5194,0,9),(3989,0,10),(4309,0,11),(5494,0,12),(0x4fba06,0,34),(3354,1,1),(5093,1,2),(5762,1,3),(5449,1,4),(4274,1,5),(4247,1,6),(4400,1,7),(5653,1,8),(5045,1,9),(4140,1,10),(4510,1,11),(5353,1,12),(2730,2,2),(4813,2,3),(4594,2,4),(5099,2,5),(5140,2,6),(4439,2,7),(4872,2,8),(5444,2,9),(5499,2,10),(5281,2,11),(5390,2,12),(2793,3,3),(5477,3,4),(4636,3,5),(4663,3,6),(5186,3,7),(5905,3,8),(4435,3,9),(4838,3,10),(5192,3,11),(4577,3,12),(60914,3,40),(2793,4,4),(4933,4,5),(4910,4,6),(5853,4,7),(4972,4,8),(5208,4,9),(4397,4,10),(4511,4,11),(5116,4,12),(0x155636,4,59),(2778,5,5),(5589,5,6),(5364,5,7),(4419,5,8),(5481,5,9),(5382,5,10),(5100,5,11),(5273,5,12),(2782,6,6),(5371,6,7),(4470,6,8),(5464,6,9),(5349,6,10),(5085,6,11),(5288,6,12),(3290,7,7),(5043,7,8),(4555,7,9),(4870,7,10),(4876,7,11),(4457,7,12),(3333,8,8),(4032,8,9),(5775,8,10),(6167,8,11),(4074,8,12),(2943,9,9),(4317,9,10),(4197,9,11),(6094,9,12),(0xf7093,9,59),(3283,10,10),(6452,10,11),(4285,10,12),(0x254e39,10,62),(3264,11,11),(4157,11,12),(0x104d17,11,46),(0x49239,11,59),(3105,12,12),(73888,14,59),(0x656bb,14,62),(0x5f6af,15,59),(0x4f46e,16,59),(0xa80df,16,62),(0x3ab1c,17,59),(0x1a947,24,48),(0x6cdf7,26,59),(0x44f57,27,48),(5700,28,59),(71637,29,29),(0x9ffee,29,34),(93734,32,59),(0x1cb0b,33,59),(0x12ddba,34,45),(0x77c48,34,46),(0x821d1,34,51),(86995,34,53),(0x27ea6,34,55),(0x250c2f,34,58),(0x5e3a06,35,36),(42755,35,40),(0x1442f7,35,43),(0x1fa864,35,47),(0x5e41f,36,54),(0x9ab55,36,55),(0x1626f0,36,61),(78127,37,62),(15392,39,59),(27139,39,62),(71687,40,47),(200,40,52),(34896,40,55),(8879,42,59),(0xe33ee,43,45),(0xeaf71,43,49),(0x5e4d3,43,51),(0x73de6,43,53),(0x189cb,43,55),(0x56492,43,57),(0xae2f3,43,61),(0xd1e21,43,62),(0x495dc,45,46),(0xb3263,45,62),(0x522eb,46,50),(93743,46,51),(0x7e4b9,46,55),(0x19c0d8,46,58),(0x15f79d,47,54),(0xf6452,47,57),(0x5ec1a,48,49),(0x31d22,48,54),(51338,48,57),(0x333d6,48,58),(0x52cdb,50,54),(0xa457a,50,57),(0x9ff98,50,58),(0x38220,50,60),(0x50767,51,62),(0x66437,55,55),(0x2b2ff,55,56),(98296,55,58),(0x1a417a,57,62),(0x77d57,58,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(85434,![0,1,2,-1,-2,0,0,-4,0,1,1,1,1]),(180,![3,9,20,-8,-21,-3,-3,-40,3,8,13,12,12]),(39417,![3,-2,-1,2,3,-1,-1,-1,-4,-4,3,1,3]),(610,![17,1,-20,22,-27,-11,-11,24,-8,40,23,12,6]),(0x28a10,![3,2,0,-1,1,0,0,-1,-3,3,-4,-4,3]),(349,![26,22,0,-5,13,-2,-2,-9,-28,28,-40,-40,32]),(253,![27,40,-7,27,10,-26,-26,-7,36,-20,-12,3,-14])]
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
theorem conclusion : AffineWireTree.Solves t12411 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12411

namespace W113Vega13.C00.N12415
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12415
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12415.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x4b214fc1d3034a16c202da6,0x110201000110,[.raw 2 0x35fdfd7 35 0x13e013c013606643d64397d3701e13101e13001e12f012913280a1a5019641805bc17]⟩,⟨2,0x6a8cd9ced99e94a1f0da68,0x2100100111100,[.raw 2 0x37df55f 10 0x13d0132012d06012b02]⟩,⟨2,0x5d3da6f0d22d12878a8349a,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013d012d012b06]⟩,⟨2,0x19105fdf59605c56830fa20,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x1880ecbcd1bcd7dbed480c2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x186d44aed1cca6e1aa0dd78,0x120100111100,[.raw 2 0x37df55f 23 0xa3e0539053305320a220420021d021a020f1913012b02]⟩,⟨2,0x2f409e465a8b80adbe7cbba,0x120101000110,[.raw 2 0x37ddfd7 16 0x13e013c0136060139012f012b022308]⟩,⟨2,0x5234a785ae7ef33e5a9818,0x10110121100,[.raw 2 0x3dd775f 19 0xf3e053b0f3905340532081902140f0f013c02]⟩,⟨2,0x1e85ef2dbe303ebcf99fc46,0x210110101100,[.raw 2 0x3dd775f 8 0x13e020704013c02]⟩,⟨2,0x11a71e196c7fadb56f3b390,0x2010110101100,[.raw 2 0x3dd775f 12 0x13e0132012b020708013c02]⟩,⟨2,0x12644b6f867a31f2a851082,0x210100101100,[.raw 2 0x3ddf75f 8 0x13e02013c020704]⟩,⟨2,0x594f69ed90fbcdd9afcc1da,0x110100201100,[.raw 2 0x35dff5f 22 0x13e02012a01290128012701261421141a461901af11]⟩,⟨2,0x413a989f3264e97544518b8,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x672695807322df39ebb1e2,0x2101001010011,[.raw 2 0x377ddf5 12 0x13c02013e0132012b020708]⟩,⟨2,0xf450b0f43fd50146a836c,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13c02013e020704]⟩,⟨2,0x72ff720b3bf614e0600e48,0x1101001010021,[.raw 2 0x177ddfd 10 0x13c0201360222020306]⟩,⟨2,0xd72999f0b8674b40748f92,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x1f7489bd138e3ab2118975e,0x1001211010011,[.raw 2 0x1f75df5 32 0x5a3c0a3b463a64374636282b03293c24081b0a1934181817020d01cd1b013e02]⟩,⟨2,0x17c3da2839c448c9964cee4,0x110101211000,[.raw 2 0x35ddd7f 28 0x283e2d3d283b14392d373236282e012801b423061e06196917013102]⟩,⟨2,0x2d633584e29f4a60631a06,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0xda40e2d56785a54ea02332,0x121001010011,[.raw 2 0x377ddf5 12 0x13302013e0132012b020708]⟩,⟨2,0xb633b8ce3774f91f1c4d2e,0x1021010000111,[.raw 2 0x1f77fd5 28 0x13a02283e2d3d283b14392d373236282e012801b423061e06196917]⟩,⟨2,0x97e46a4ac9e756ba324206,0x10110001121,[.raw 2 0x3dd7f5d 12 0x13002013d013c0136022308]⟩,⟨2,0x848f2ef24e3eecc1d30408,0x2110101011000,[.raw 2 0x35ddd7f 6 0x12e02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12415.length) := [(0x118d32ce37437ae9dd2fc68,13,13),(0x65937804594926a9243b7e8,13,46),(0xeffbf00ea94e78687ad7fda,13,53),(0x531af92a8b63f8d3ca51708,13,60),(0x1991889f5d1c7fd6b7510cc,14,22),(0x75268a21f08a0702db6d54a,14,58),(0x8cb093a43d93746bcd6c644,15,62),(0x271d1b9fe44a4dc2a930e5c,16,53),(0xdca3ac12b7cb6f02a4983d6,17,61),(0x3a6ba851d9bd9b211797314,20,24),(0xa5beecf1efe9035eb6ef620,20,62),(0x12fbd0bc54f4e32ff424a1c,22,26),(0x6065a75a33c86ccd39f0154,22,31),(0x29278e710ac8ea3f4734c1c,22,53),(0x5f4f45a4d5a63dda8ba2950,23,25),(0x2a3e72aae737544893a6b38,23,62),(0x3075b1a3bee583e233972b4,24,24),(0xef4495e5e5021ac6a05690,24,25),(0x249edf867f33bd45ba951c,24,28),(0x90f8bff83f684d18d50618,24,41),(0x1ca017735cd96be0fe9670,24,42),(0x33cd53da810683280c4c400,25,25),(0x1171e0edd2ccae521a1d3ec,25,27),(0x5d95597ad522b65fec572,25,42),(0x2909479c2e0a2d8ab4f74f8,25,44),(0xd9f74fcc9e0910954a60f6,25,59),(0x5468fb39708dbe31dee2acc,26,47),(0xc0c1f5fecf731d85da3ff60,26,48),(0x3236f1e8883e2b0208c7db4,26,61),(0x258dde975a19eb928d65ab0,27,47),(0xbb45996e04b79b8e3f6dc8,27,48),(0x8089a690db56cdf2e5f6242,28,55),(0x198d510cbb07f0c54b08336,29,52),(0x33339985e4ff998da0280c8,29,54),(0x443446e2b059c3a8920affa,29,59),(0x4e4e0dd30f3e77cdad80576,31,48),(0xa98651c2db0be2715c526e4,32,55),(0x47bc3598cdb79e1eae7fe0,32,61),(0xaab7bb3054997a23b7634de,33,55),(0xb7d8c5a5868e558e0dcb0,33,61),(0xe725c43872e377787daa53c,33,62),(0x285a85433abf89a3facfea,34,42),(0x2ffe766077d274df880f1c8,35,39),(0xcc792a66c98c2991a0faea,35,40),(0xcf8a21af592d7e6dae5dba,38,43),(0x2384e25f6677e6889ecdb79,38,48),(0x15ee1e2761018271f29ae60,38,61),(0x2ce9e2ba88aee038f88bec3,38,62),(0x30a984817b8cad72153350,39,50),(0x101780a87e028fee920aa8c,39,51),(0x18f3910e0fae13017172297,39,52),(0x1314d636608eb38eb5cc7ca,39,54),(0x275aaefc3a18a9785bc0bf,39,55),(0x9c6f823d06d05293c44a36,39,59),(0x1ac8d5ccc39d79575e98844,39,60),(0x636c28734ee20db82a81e,40,40),(0x99dd2bf8281a97adb48520,40,45),(0x7e74dbecfdd88c6684f5a5,40,50),(0xe37d83ce77d0e07cb59213,40,52),(0x107fe8d2ee5dbb7d820fa84,40,57),(0xbd0dabd3f649abce966c7,40,58),(0x128d39db16abe34eeb52e51,40,59),(0x16e9d21503691bc736677bf,41,52),(0x4aaa7b7d742da500187f74,41,59),(0x16c65b0f09db790ab548c7d,41,62),(0x12bfd144ea2170673ac881a,42,55),(0x1904b800b8509c7e7b03816,42,62),(0x38f2c2b90a37cccb704dafc,46,57)]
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
theorem conclusion : AffineWireTree.Solves t12415 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12415

namespace W113Vega13.C00.N12418
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12418
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12418.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x27de2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x2272e,0x1000100121100,[.raw 2 0x1fdf75f 27 0x13202193f053e1439053705350a3423330a2d012814230c193c17]⟩,⟨2,20533,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,85100,0x110201000110,[.raw 2 0x35fdfd7 31 0x14002643d64397d3701e13101e13001e12f012913280a1a5019641805bc17]⟩,⟨2,0x35ddf,0x110101000120,[.raw 2 0x35ddfdf 10 0x14002013e0222020306]⟩,⟨2,26854,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013d012d012b06]⟩,⟨2,54,0x110101001120,[.raw 2 0x35ddf5f 10 0x140020304013e022204]⟩,⟨2,10547,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x19749,0x1001010111021,[.raw 2 0x1f7757d 10 0x13e0222020306014002]⟩,⟨2,0x1cad6,0x1101001010021,[.raw 2 0x177ddfd 10 0x13c0201360222020306]⟩,⟨2,69530,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,40617,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13a02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12418.length) := [(3347,0,0),(4801,0,1),(5808,0,2),(4311,0,3),(6002,0,4),(4089,0,5),(4644,0,6),(4856,0,7),(4484,0,8),(4900,0,9),(5136,0,10),(6532,0,11),(6682,0,12),(2651,1,1),(4345,1,2),(5666,1,3),(5135,1,4),(5820,1,5),(5857,1,6),(5567,1,7),(5631,1,8),(5491,1,9),(5247,1,10),(5107,1,11),(4517,1,12),(3665,2,2),(6331,2,3),(5424,2,4),(4893,2,5),(3602,2,6),(5558,2,7),(4666,2,8),(4660,2,9),(5034,2,10),(5190,2,11),(6266,2,12),(2464,3,3),(4493,3,4),(5051,3,5),(4634,3,6),(5025,3,7),(5376,3,8),(5400,3,9),(5475,3,10),(5265,3,11),(5719,3,12),(0xb7f58,3,25),(0x2c43df,3,36),(0xa5c33,3,49),(0xeba11,3,54),(2797,4,4),(4664,4,5),(5124,4,6),(4984,4,7),(4953,4,8),(5054,4,9),(5142,4,10),(5842,4,11),(5804,4,12),(2872,5,5),(5640,5,6),(5083,5,7),(5897,5,8),(5666,5,9),(5451,5,10),(4462,5,11),(4554,5,12),(3254,6,6),(5070,6,7),(5778,6,8),(5775,6,9),(5434,6,10),(5188,6,11),(4419,6,12),(2542,7,7),(5244,7,8),(5336,7,9),(5360,7,10),(5336,7,11),(5432,7,12),(0x6565b,7,46),(2883,8,8),(5542,8,9),(5318,8,10),(4307,8,11),(4332,8,12),(2717,9,9),(5306,9,10),(4704,9,11),(4558,9,12),(2661,10,10),(5116,10,11),(5020,10,12),(3435,11,11),(6090,11,12),(0x9a5d6,11,48),(3116,12,12),(0x11ba8f,14,34),(0x8fedb,16,52),(21629,16,61),(30449,19,61),(0x25ca9,20,61),(51275,22,35),(0x23fd0,24,34),(7291,24,40),(0x2207d,24,43),(0x33542,24,46),(4446,24,58),(0x13e3a2,25,35),(0x62a4a,25,61),(0x4532a,27,34),(0x48aa0,30,61),(24313,31,34),(0x2bc1f,33,61),(0x7fe69c,34,35),(39243,34,39),(0x2a17da,34,44),(0xeedcd,34,63),(0xa64d5,34,64),(0x303bc1,35,43),(0x4a8bc4,35,46),(0x532330,35,47),(0x1dbb8,35,48),(31530,35,50),(26421,35,51),(0x4ce4f8,35,52),(0x1a524d,35,57),(0x6070ff,35,61),(0x1e4389,35,62),(0x12a9fd,36,59),(3341,39,46),(19197,39,48),(38959,39,59),(29009,40,43),(18280,40,46),(12065,40,51),(4516,40,54),(15025,40,57),(6900,40,62),(25410,40,63),(29961,40,64),(0xcb020,43,53),(45875,43,57),(18030,43,58),(0x10ac7f,43,59),(0x6b3b7,43,60),(0xbf46a,46,55),(0xaf943,46,57),(0x27f67,46,63),(0x1570af,47,47),(0x2b964c,47,57),(0x7bda0,47,58),(0x87d25,47,59),(0x27524,48,64),(0x6386c,49,52),(58136,50,51),(0x14e16d,50,61),(64326,52,61),(0x973fc,53,61),(0x3ddcc,54,55),(0x23326,55,55),(0xf0fc0,55,59),(0x54e0e,55,61),(0x21318,58,58),(0x6ac72,64,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(139,![40,-19,28,2,20,-25,-25,-1,-25,-17,-6,26,35]),(1342,![22,4,-40,-14,17,-5,27,-2,-5,-1,-4,22,-7]),(1044,![16,21,12,8,38,-29,-27,-20,-35,-14,-3,-9,40]),(1689,![12,-16,-6,-24,20,3,2,-16,14,7,-4,-40,-8]),(700,![40,-17,-25,38,22,10,15,20,-15,-15,-10,2,-19])]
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
theorem conclusion : AffineWireTree.Solves t12418 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12418

namespace W113Vega13.C00.N12419
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12419
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12419.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x27fc4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,39672,0x1000100121100,[.raw 2 0x1fdf75f 27 0x1320232404b3f64391937193401c8334b2d032802273c19029315]⟩,⟨2,36632,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,55842,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013d012d012b06]⟩,⟨2,0x32862,0x1001020111001,[.raw 2 0x1f7f57d 10 0x14002013d0136012d06]⟩,⟨2,15663,0x111011020011,[.raw 2 0x3575ff5 27 0x32404b3f64391937193401c8334b2d032802273c19029315013202]⟩,⟨2,28556,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x36c10,0x1101001010021,[.raw 2 0x177ddfd 10 0x13c0201360222020306]⟩,⟨2,0x23c88,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13a02012c020304]⟩,⟨2,68687,0x110121000110,[.raw 2 0x35ddfd7 10 0x13d0136012d06014002]⟩,⟨2,8818,0x110101020110,[.raw 2 0x35ddfd7 29 0xa3f0f3c05391e3628331e32052e052d0f2c0221022006103719014002]⟩,⟨2,4564,0x10110101120,[.raw 2 0x3dd775f 10 0x1360222020306013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12419.length) := [(2017,0,0),(2742,0,1),(3124,0,2),(2917,0,3),(4205,0,4),(3015,0,5),(3330,0,6),(3183,0,7),(3009,0,8),(3427,0,9),(3276,0,10),(2653,0,11),(3889,0,12),(2307,1,1),(4266,1,2),(4397,1,3),(2349,1,4),(3301,1,5),(3174,1,6),(3691,1,7),(3321,1,8),(3187,1,9),(2766,1,10),(3673,1,11),(3863,1,12),(0x5f84b0,1,35),(1956,2,2),(3605,2,3),(2463,2,4),(3479,2,5),(2708,2,6),(3651,2,7),(3483,2,8),(3591,2,9),(3186,2,10),(3699,2,11),(3571,2,12),(2418,3,3),(2614,3,4),(3060,3,5),(3483,3,6),(4080,3,7),(3076,3,8),(3032,3,9),(2965,3,10),(4196,3,11),(3462,3,12),(2123,4,4),(3304,4,5),(2933,4,6),(3348,4,7),(3274,4,8),(3796,4,9),(3787,4,10),(3012,4,11),(3334,4,12),(1824,5,5),(3859,5,6),(2984,5,7),(3664,5,8),(3156,5,9),(3517,5,10),(3480,5,11),(2866,5,12),(1367,6,6),(3845,6,7),(3833,6,8),(4091,6,9),(3770,6,10),(3609,6,11),(2743,6,12),(1746,7,7),(3026,7,8),(2942,7,9),(2943,7,10),(3318,7,11),(3752,7,12),(1818,8,8),(3180,8,9),(3507,8,10),(3460,8,11),(2838,8,12),(1577,9,9),(3111,9,10),(2662,9,11),(3616,9,12),(0xfe098,9,43),(1813,10,10),(3309,10,11),(3049,10,12),(2142,11,11),(3220,11,12),(2080,12,12),(33036,16,35),(0x1a2646,18,34),(0x30c75,18,51),(0xba346,18,54),(70431,24,55),(15703,34,39),(0x7169f,34,47),(0xe1197,34,52),(0x13d6a6,35,35),(16397,35,39),(0x367e00,35,46),(0x1185ee,35,50),(0x28f83,35,52),(0xac90c,35,54),(0x59839,35,57),(0x19ff74,35,58),(0x234d67,35,61),(0x1dbdbc,35,62),(0x24cf1d,35,64),(0x404757,36,52),(0x5af10,36,59),(0x174983,36,61),(0x181aea,36,63),(3724,39,63),(0x45a0f,43,50),(0x1700c3,43,52),(0x46805,43,57),(0xe5779,43,59),(0x84d41,43,60),(0x173b8a,43,63),(0xf80ff,43,64),(41380,44,46),(0x948ee,44,55),(0x3988c,45,61),(0x67823,46,50),(0x169652,46,55),(80275,46,60),(0x479ba,46,61),(7570,46,64),(0x5e53f,47,51),(25774,47,54),(0xd89db,47,57),(0x30201,47,60),(0x140fe0,47,62),(0x6d436,47,63),(68067,49,52),(0x4c055,50,50),(0x5cb14,50,52),(0x34d01,50,54),(0xdb581,50,58),(0xc7e1b,50,59),(0x2a2458,50,61),(0x113a4b,50,64),(0x2aacd,52,54),(0xc8535,54,61),(0x6f1ad,55,58),(89889,55,59),(0x6da15,55,60),(0x72eea,55,61),(0x36841,55,64),(0x4bde5,57,61),(0x98fc8,59,60),(0xb363d,59,61),(0x855d8,59,64),(0x617fc,60,60),(0x121484,60,64),(0xca780,61,62),(0xfab9c,61,64),(21662,64,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(939,![15,-39,-21,-40,30,6,7,-18,6,9,16,-20,-12]),(709,![5,-17,-27,40,18,-16,23,21,-16,6,-11,-21,7]),(1320,![25,20,16,-22,-2,-15,-18,4,-15,25,-18,-40,35]),(214,![2,-11,-18,12,-11,15,-40,20,15,28,9,1,-4]),(1057,![40,-19,-13,-1,39,-32,-29,10,-32,-9,1,5,37]),(206,![15,-31,-20,-2,8,16,-7,12,16,14,11,-40,-20]),(36184,![2,3,-1,-2,-3,0,-4,2,0,3,2,2,-1]),(275,![19,26,-9,-24,-27,3,-40,20,3,28,15,23,-11])]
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
theorem conclusion : AffineWireTree.Solves t12419 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12419

namespace W113Vega13.C00.N12421
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12421
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12421.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x135aa95f0481a03c18bf3be6,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x914960d01fe2f234d969acfe,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0xcf773a7846a10a3c6fdafa,0x1001100111200,[.raw 2 0x1f5f57f 15 0x140013d013b01320202020b012d02]⟩,⟨2,0x72f7da2fd1377bcfa45ebcaa,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013d012d012b06]⟩,⟨2,0x361330f7399654984fc8f984,0x1001102111000,[.raw 2 0x1f5f57f 32 0x644002933f193e01963d7d3b19374b36192c092701263c1d3c1802de19012d02]⟩,⟨2,0x1c523afb636d992410947dda,0x1102100111000,[.raw 2 0x17df57f 10 0x13d020140013b012d06]⟩,⟨2,0x32ec65884706cc2127c67d2,0x2111011000011,[.raw 2 0x3575ff5 10 0x13d012d012b06013202]⟩,⟨2,0x85f82f1962f5db968812d13a,0x1101001010021,[.raw 2 0x177ddfd 10 0x13c0201360222020306]⟩,⟨2,0x438470c50ff362e8272657f8,0x110011000211,[.raw 2 0x35f5ff5 15 0x12d020140013d013b01320202020b]⟩,⟨2,0x190b60f31db4c2bc56ddb5a,0x10110121100,[.raw 2 0x3dd775f 29 0xf3f0f3b23390f360a301e2328220420021e0419061804143219013c02]⟩,⟨2,0x46f92b53d7d7f63bcd367a78,0x110101010021,[.raw 2 0x35dddfd 8 0x133022404014002]⟩,⟨2,0x1670b2240f878a6bd9f04df2,0x112101010001,[.raw 2 0x35dddfd 6 0x13802014002]⟩,⟨2,0x4f50bf6a01c0d5119fd2bdfc,0x1001200111001,[.raw 2 0x1f7f57d 10 0x12f02013d0136012d06]⟩,⟨2,0x10f625ddb85c0e62c7ee396e,0x110112000110,[.raw 2 0x35d7fd7 12 0x13d0136012d06013f020904]⟩,⟨2,0x33790c448e3227dbbf6cdd4,0x110211000110,[.raw 2 0x35f5fd7 10 0x13d0136012d06012f02]⟩,⟨2,0x21a4c90928ddd102dc9df866,0x111001020011,[.raw 2 0x357dff5 21 0x13302053f05390532052d0a240219061802101411]⟩,⟨2,0x4922b16b306b60ecc5d27b4e,0x1002010101110,[.raw 2 0x1ff7757 6 0x14002013802]⟩,⟨2,0x382222e0d5d80e75e5894296,0x1001010101120,[.raw 2 0x1f7775f 8 0x140020133022404]⟩,⟨2,0x834f41fcb5ff7582e76dcd4,0x1001010101210,[.raw 2 0x1f77777 10 0x1400201380132012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12421.length) := [(0x7e56b7e606ec3ea8957e1a98,13,34),(0x5df4751b93db89b9e290f4a2,13,58),(0x10c9d76a33c4ae7be663725be,13,60),(0xca1816418746e3f224ecddfa,13,63),(0x2e3427a433806e152e0ec8644,14,34),(0x4cc2cbf9742c5d23e5674c5c,14,35),(0x7b929cb8e764a3f78d2e968,14,58),(0xe6257575db14cb68f4a5ac2,15,55),(0x27985ea8e71ddd3fdd03c872,15,57),(0x810655c5738ae0f1151961fc,15,61),(0xaa2602be935ad6b899aec54c,15,63),(0x710dde10d255c336d1535122,16,48),(0xc1f1cfad2466fa1c45d03082,16,57),(0x10f1c14d8b1911bd5a3ca97fc,17,34),(0x94e282888575a4903619e2c0,18,34),(0xc5fdd67d9517b4b77e3d0748,19,34),(0x31fe4376af3de328b4c55d2c,22,58),(0x31dec943eb4e84e5a9cef0ac,22,61),(0x159a8b57904af225777db5d0e,22,63),(0xd8edc1b24449b7624717c1e8,22,64),(0xe2b56ac999cce4d88d2562f4,23,34),(0x49dd7962efe9b003f29ba97c,24,24),(0xa1ccdc9a6c4b736983344ba0,24,34),(0x97a83b2d89ea513fd3aca0ea,24,55),(0x1fad1ebfbcfe60e6a3497c52,25,57),(0x4b50d896d187b8d60100cac2,25,59),(0x60c54edb1688212c7bbc2b7e,25,62),(0xc17b713d8705b8c99a72d6da,26,61),(0xf1deaf380cf20014a077c948,26,63),(0x84fdf2c3da6b473a0f50712e,27,54),(0x1e8e689ca2119ff03a26b3924,28,36),(0x7153e9e8f1b75e26bddf506a,28,54),(0x1db880dc321410507c9c561c,29,29),(0x34b3ab507af3f0d7c59b50,29,41),(0x134665262a545a258536958,30,48),(0x8a0002d4ec9f4987599d720,31,31),(0x1c564695c76afd5685b3fd184,31,45),(0x160a4b7989f0213336a3fa18,32,36),(0x2b0c9cbf08fd360cb5c63e0a,32,55),(0x12b15d7c81d688e96a3647708,32,61),(0x671479c8640a623303fff400,33,61),(0x64b8b4eb59295d6e8a4f6398,33,63),(0xbea0a696e7b89a2cb5b184,34,41),(0x313ec1ad8f3ce9934a8ecec8,35,39),(0x52ee034918ea63f5a11bdf1a,35,40),(0x942710f109829e9a14730022,35,42),(0x1e25ef9320edcaa801888526,38,63),(0x91fd03fcf4db627a31e9b0,39,39),(0x2af202c24b908ef33e54f76,39,48),(0xff4516770265f64ef9e3900,39,52),(0x8633dfdf61368db2d356ad4,39,54),(0x522d153e383fc3018dc8212,39,59),(0x163cb0e66bd367b8ca285323,39,64),(0x78316a61f8dbe6297837728,40,51),(0x11415503c934fdc0d25e9e6a,40,55),(0x1335d5fa777634ab3d032464,40,57),(0x2aca5fbaeea532c91b03d70c,40,59),(0x1defd99a49d9ee98f45030c8,40,64),(0xff17a3f5d41c08c2693e423,41,55),(0x1b77aa20517c1fd2b3a19668,41,57),(0x13e8f651400c1d3253338d2c,41,59),(0x177df898a08487524b6f0e49,41,61),(0x1cf2e6e3aa2000fb4c0c03c,42,51),(0x10cc60b1db3a9c3aeba31c8e,42,57),(0x29d69342f623eb211b2493ae,42,59),(0x14be989feced43d35e288c82,42,64),(0xe5c88b3125ac3a4596dbe1c1,43,51),(0x1c922e1d5bd63bfc3f7f99147,44,54),(0x24231ad89aa3cff6680ebfdff,44,55),(0xf7bd786deb4b973be31b66f9,51,60),(0x262f6d68fd4933fe8acfa1dd4,53,63),(0xc2aa32635dd5ca67ab8e4617,57,63),(0xfc3747d1735f871bcec2df12,58,58)]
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
theorem conclusion : AffineWireTree.Solves t12421 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12421

namespace W113Vega13.C00.N12422
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12422
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12422.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3766cb310a35e8a877f60,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x9766f989e6d47205925c,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x17155bcd16396476cf6fc,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013d012d012b06]⟩,⟨2,0x1785ddfdaa63cee2fc354,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x1992cc9f5192ecd3ef4c,0x2111011000011,[.raw 2 0x3575ff5 10 0x13d012d012b06013202]⟩,⟨2,0x9d69493a4e2cc50c1558,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13f013d0136020908012d02]⟩,⟨2,0x2af16a3add418dab21020,0x1101001010021,[.raw 2 0x177ddfd 10 0x13c0201360222020306]⟩,⟨2,0x279d529e9d24c5920ecec,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x12fdcead8002595ea47c4,0x1001200111001,[.raw 2 0x1f7f57d 10 0x12f02013d0136012d06]⟩,⟨2,0x6fb1caf5e8437b03ee5c,0x110101010002,[.raw 2 0x35dddff 8 0x140020131020304]⟩,⟨2,0x374321273b88164cfe04c,0x120101010001,[.raw 2 0x37dddfd 14 0x14002013d013a0136022302030a]⟩,⟨2,0x1821a11f237b31c8c34e8,0x110101011002,[.raw 2 0x35ddd7f 8 0x140020304013102]⟩,⟨2,0x1e1b1196ddeb2b76da68,0x110112000110,[.raw 2 0x35d7fd7 12 0x13d0136012d06013f020904]⟩,⟨2,0x5f5254b29dbfddfe274c,0x110211000110,[.raw 2 0x35f5fd7 10 0x13d0136012d06012f02]⟩,⟨2,0x32112e4a30c00c42b718,0x111001020011,[.raw 2 0x357dff5 21 0x13302053f05390532052d0a240219061802101411]⟩,⟨2,0x7a46605254b9ee8e7620,0x10110121100,[.raw 2 0x3dd775f 29 0xf3f0f3b23390f360a301e2328220420021e0419061804143219013c02]⟩,⟨2,0x8317aea5c7345d5cf888,0x1001010100112,[.raw 2 0x1f777d7 8 0x131020140020304]⟩,⟨2,0xcd6fe7600c1b23e79f58,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304014002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12422.length) := [(0x69c1dd6fda8736c5ccfd4,13,63),(0x941f68a494999805878e8,14,34),(0x25b81f3b5115e2f0b9b78,14,35),(0x3383ddba5478cb08dc074,14,58),(0x46ffbcd4a70801693d7c4,15,61),(0x4c12b0105466640476d80,16,35),(0x600feda8bef3eb698f3fa,16,52),(0x79b3272333ab7b6a2ff80,18,35),(0x26ba476bd45ec367bcad8,20,61),(0xc4ea24499126d261af74,22,58),(0x7fa4cee7fdd67300c0300,23,34),(0x297af0e4d9462e8a9818,24,24),(0x16b9114878ba30f164ee0,24,25),(0xf37de698615109a350668,24,34),(0x39ad729b83538aad18c64,24,54),(0x248b14e69852b5a705c10,24,61),(0x19d80f541a5f60cf8d938,25,55),(0x49f3c157bfcc9a1451b8,25,57),(0x1c53228154e567f4b56b8,25,59),(0x27434b37fd537e0d35f74,25,61),(0x1ecdf48231598dc31b618,25,62),(0x5a2fe9c712f977418f82c,26,61),(0x66a1fe0b136319d64efe8,26,63),(0x3563d6e55f97299d4db8,27,48),(0x584a56c0ba194bcb936e4,27,54),(0x2017f92fe4caafe9fbac8,28,54),(0x4aa9eaaac3b7ba7698928,29,55),(0xc2d235713043fe083000,29,61),(0x60767dbf32430c46c7fc,29,64),(0x28ca0f5b0a775ba6a3558,31,34),(0x6b858382c0b0cd3eee3f8,31,35),(0x52534ef9fa01669a17710,31,45),(0x3f090c130e40f20d89296,31,52),(0x68722ce97e715bf4fa04c,32,55),(0x82cf348d8ce05e85ed854,32,61),(0x182f872721811e46e8bdc,32,63),(0x6200519e765ee1dae75e8,33,61),(0x12dd337f73b3dd8032dc0,34,39),(0x49f3df72a33a1a0d4e2c0,35,42),(0x50db89a60e02adfaa5180,35,46),(0xf297fe34f475035900698,35,63),(0x1e8a021a53fa73ba9f0394,36,57),(0x801ce101c69eaa7e50ce,38,61),(0x1a39cfdfe9ac609d09e6,38,63),(0x96c1e60c8cc8ddb9b50,39,39),(0xb3d1ed3a1faddb754422,39,48),(0x65439460f5a1317cabd2,39,52),(0x372be1bdc0e72f7a9e6a,39,54),(0x532d82b0ba3c1a885722,39,59),(0xa634ce3959752699c8d0,40,51),(0x352d5955236b1e3d0442,40,52),(0x1f841f1540d481af453a,40,54),(0x5b8b038dafa755dd06d4,40,57),(0x97561a89a6005be04ac0,40,59),(0xb53301e9dcb796752bf6,41,55),(0x5733dd004be7693fd2ca,41,61),(0x6aa161ec5575269f404c,42,51),(0x440f00826127ff5f8a0b,42,52),(0x122755ea1496338ca77fe,43,51),(0x29458fae40f616ac95e42,44,44),(0xe3db8525d7218dbaea8b6,44,54),(0x43dc4963941606f5389aa,44,55),(0x631283d29def697c24c4,44,64),(0x791e2c65ebdc4eca7cb68,45,48),(0x8c60d69c6851eaedc9548,49,51),(0x828d53ed4e105baf7fcb4,49,57),(0xc70be3bfb3a90f8644291,52,63),(0x470a9e3630c2cbfed42fe,53,63),(0x776c1772d4e040a2fef32,54,59),(0x3a35b818c1acab0b157ce,55,55),(0x7070c971603723b5c4144,55,57),(0x865de5c56fc42a7edcc96,57,63),(0x66abf4aad1f89e6e682d4,60,60)]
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
theorem conclusion : AffineWireTree.Solves t12422 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12422

namespace W113Vega13.C00.N12424
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12424
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12424.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x22dd2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,79213,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,2186,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,6344,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,76134,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,46372,0x112101010001,[.raw 2 0x35dddfd 6 0x13802013e02]⟩,⟨2,0x1da83,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x2320f,0x1101001010021,[.raw 2 0x177ddfd 10 0x13c0201360222020306]⟩,⟨2,18162,0x110101010021,[.raw 2 0x35dddfd 29 0x2d3d053c23371932282e192d052c012914245a221e1d020d7319013e02]⟩,⟨2,83292,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,27156,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12f020136020b04]⟩,⟨2,58211,0x1020010101110,[.raw 2 0x1ff7757 12 0x13e013d012e022208013802]⟩,⟨2,71053,0x10110101120,[.raw 2 0x3dd775f 10 0x1360222020306013c02]⟩,⟨2,35136,0x1001010101120,[.raw 2 0x1f7775f 29 0x13e022d3d053c23371932282e192d052c012914245a221e1d020d7319]⟩,⟨2,65849,0x1002010101110,[.raw 2 0x1ff7757 6 0x13e02013802]⟩,⟨2,22728,0x1001010201110,[.raw 2 0x1f77f57 10 0x13e0201380224022306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12424.length) := [(5249,0,0),(10251,0,1),(9226,0,2),(9995,0,3),(9686,0,4),(9636,0,5),(10095,0,6),(10317,0,7),(9249,0,8),(10545,0,9),(9716,0,10),(9654,0,11),(9903,0,12),(5284,1,1),(10179,1,2),(9664,1,3),(9105,1,4),(9691,1,5),(9714,1,6),(10524,1,7),(9474,1,8),(9986,1,9),(9923,1,10),(9337,1,11),(9650,1,12),(5509,2,2),(9261,2,3),(9246,2,4),(9929,2,5),(9273,2,6),(10131,2,7),(10256,2,8),(9077,2,9),(10050,2,10),(9368,2,11),(9511,2,12),(5097,3,3),(10187,3,4),(9749,3,5),(10084,3,6),(9684,3,7),(9687,3,8),(10111,3,9),(9745,3,10),(10083,3,11),(9974,3,12),(0x7469dd,3,36),(0x45bbd,3,49),(0x4d42f,3,50),(5681,4,4),(9486,4,5),(9531,4,6),(9527,4,7),(9645,4,8),(9411,4,9),(9698,4,10),(10218,4,11),(10707,4,12),(5071,5,5),(10053,5,6),(9474,5,7),(10206,5,8),(9927,5,9),(9852,5,10),(9982,5,11),(9476,5,12),(5244,6,6),(9408,6,7),(9889,6,8),(10509,6,9),(9737,6,10),(10163,6,11),(9534,6,12),(5380,7,7),(9181,7,8),(9774,7,9),(9973,7,10),(9265,7,11),(10004,7,12),(5217,8,8),(9561,8,9),(9847,8,10),(10103,8,11),(9561,8,12),(5408,9,9),(9687,9,10),(9955,9,11),(9574,9,12),(4952,10,10),(9728,10,11),(9789,10,12),(5112,11,11),(9825,11,12),(0x55432,11,34),(0x300a1,11,55),(0x1145a3,11,61),(5163,12,12),(0x103d45,14,35),(0x303f9,14,55),(35568,14,61),(0x17d662,18,34),(0x194aa,18,46),(0xc7e04,18,61),(40858,22,61),(0x68fd5,24,35),(6470,24,46),(0x55513,24,47),(6707,24,55),(0x19763,25,47),(0x35c2f,31,61),(0x3d0761,34,36),(71640,34,40),(0x658c8,34,44),(0x10ec35,34,45),(0x24a850,35,36),(0x2070e,35,40),(0x36f39,35,49),(0x11c90e,35,50),(0x2982e,35,55),(0xe98fd,35,58),(0xc01e7,35,60),(0xe87cb,35,61),(0x277843,35,62),(0x1a8025,36,57),(0x22025a,36,59),(23516,39,48),(1677,39,61),(20779,40,46),(3969,40,48),(8074,40,51),(45757,40,55),(10998,40,57),(68385,40,59),(1913,40,61),(60127,40,62),(54578,43,43),(31204,43,51),(0x751c1,43,57),(0x79a12,43,58),(92360,43,59),(0x9bb33,43,60),(0x2055d,43,61),(0x8417b,44,55),(0x68d50,45,46),(0x8b563,46,49),(63613,46,60),(0x29e1d,46,61),(0x452e9,46,62),(0xad12f,47,57),(0xcd295,47,62),(92136,50,50),(0x7a1f2,50,55),(0x297ce,50,57),(0x1a725d,50,62),(97334,55,58),(0xb03ff,55,60),(0x4bc16,57,62),(0x45c56,59,60),(0x2fb58,59,62),(15799,60,60),(0x9199e,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(674,![11,-1,-5,9,40,-25,-25,23,-27,-22,2,-5,35]),(706,![29,-6,18,20,9,-16,-21,1,-37,-29,10,20,40]),(1666,![7,11,-2,-40,34,-15,-18,-13,-4,15,-24,-17,16]),(943,![36,12,-38,17,-6,-6,22,10,-25,40,-7,1,1]),(3288,![14,38,31,-21,-40,-5,-16,40,-16,-2,8,-32,-12])]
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
theorem conclusion : AffineWireTree.Solves t12424 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12424

namespace W113Vega13.C00.N12427
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12427
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12427.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x479944bcda298286ac9ad30,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x1d748786963b7b9c168b5e8,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x671f1ebe4d2ac6167827c6,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x21be0f1aafc1c648b416510,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x4a73102afe2e2fea7b5ddbc,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13f02012c0209020306]⟩,⟨2,0xcd72869e0405f14253f762,0x1100100111200,[.raw 2 0x17df57f 10 0x132020b04013d020904]⟩,⟨2,0x2a7d2431da077806224e1e0,0x110101020001,[.raw 2 0x35ddffd 29 0x13e021940053f0a3c0f3614350f330a324623041a0419121804143219]⟩,⟨2,0x65e7dd1ce306966984dc68,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x1e9c71abf66842b96123b10,0x120101010001,[.raw 2 0x37dddfd 14 0x13e0201400132012b022302090a]⟩,⟨2,0x1def097ebf95e80b15b7320,0x110101011002,[.raw 2 0x35ddd7f 8 0x13e020304013102]⟩,⟨2,0x5179731895da377bebdb78,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x3f9f8069995a95385a6f6,0x121101010001,[.raw 2 0x375ddfd 12 0x1380201400132012b022308]⟩,⟨2,0xeda2b814a86309c37444e8,0x1001010100112,[.raw 2 0x1f777d7 8 0x13102013e020304]⟩,⟨2,0xecc3f675f67496bbfeb7a0,0x10211000110,[.raw 2 0x3df5fd7 8 0x13602012f020b04]⟩,⟨2,0x144fe19c991308823b7b3fa,0x1101001020011,[.raw 2 0x177dff5 31 0x13c021e40233b2d39193623321e30012878231e2208200c190a1802145f1b]⟩,⟨2,0x28a533a1ed2cda7167d3fd4,0x1101001010021,[.raw 2 0x177ddfd 10 0x13c0201360222020306]⟩,⟨2,0x1c60c063edb7c807e3aab78,0x10011000112,[.raw 2 0x3df5fd7 8 0x13d02012f020b04]⟩,⟨2,0x2359e86ec451fa1e381d21e,0x1020010101110,[.raw 2 0x1ff7757 12 0x1400132012b022308013802]⟩,⟨2,0x1a240bfcb6b939d1185ec2,0x1101200111001,[.raw 2 0x177f57d 8 0x12f020b04013602]⟩,⟨2,0xcd7812c9cc86f043c8afb0,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x2813e4658b680f77f0a1f0e,0x120110001110,[.raw 2 0x37d7f57 37 0x1400203db3c0ac63b03db3a06a0324b2f04a62e01fa2b0d2a032913281bac2378150eec19]⟩,⟨2,0x2542e65e244cc41221567ec,0x110210001110,[.raw 2 0x35f7f57 10 0x14002012f012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12427.length) := [(0x50189116a8814af574a7212,3,40),(0x194b5b2f73c3e07e54fa9f4,3,42),(0x55772a753d94f5b8c5581b2,9,39),(0xca22553c8b4a7637ce9fb2,13,53),(0x57fe0bb336cc0228a5e6b62,13,55),(0xb7c4086a4d7fa9c5e0a238,13,60),(0x1032510762666a0cc0855b70,14,35),(0xea70459eb9f308246aaa40,14,52),(0x600c184d2ae3e38d327d90,14,55),(0x7841a5028b2bd7782bb3ce8,14,63),(0xc94bbf5dcf897882ecb6990,15,35),(0x88a2bd6bb7782120d6a2124,15,55),(0x108d97165e2f65a2a1f7af8,15,64),(0x340f2c6ef425ff463d19c,16,24),(0x22149a708bb6add47e9c86,17,39),(0x38904c4aedfb0a38cfbc736,18,46),(0x55a42e0a25a791aa5830f96,18,51),(0x14eb4412fb33315edd04018,19,60),(0x45dacfc9d03cbbc3b0c520,20,44),(0x185030d97a284c15bc39b88,22,31),(0x42b86af308957d1b3e61116,22,64),(0x1b4c4407c77240d5e73e9780,23,35),(0x6a8d2c7c303735eab17f560,24,24),(0x4b858e335108b6140037f0,24,41),(0x35ef3a3d3664aeac1037c10,24,46),(0x3f14896fc7ed27004bc2c76,24,50),(0x2e9af4641277ee053c68728,25,60),(0x9cbd0181ff41544e816d0a,25,63),(0xf8a5e02fa223255b5887698,26,35),(0xdd2297a138337f94584004,26,53),(0x34eb850184daab68322a8d6,26,55),(0x5c77ccb0b537085ce37707a,26,60),(0xb33c0669c30524ecd04e28c,26,63),(0x2235ad3822e003303900aa8,26,64),(0x66371657d22ed67d4bfa34c,27,43),(0x2c635b5385dd282a10a808a,27,54),(0xd23961475db6056837e2442,27,59),(0xb6cf227c985fb60c74eba88,29,44),(0x49bbd6d57120ce489d785ee,29,55),(0x29d4ffaefa654d34229e09c,31,35),(0x89afb807cbedf610e8c214e,31,64),(0x43a1f551b31a7e93c075cc,32,55),(0x268333fa3ca8349000d1ebc,32,64),(0x5e71ce7438ed3f192a9e884,33,35),(0x2121e1ac28058caa8a55b76,33,55),(0x3c86b45b26330213532730,33,64),(0x15f1a915135f7f43c7c1d82,34,38),(0x129b229aa4d57d50234f292,35,38),(0x246592a67368439dd972958,35,40),(0x59d1a358d2bda8c2ce11b60,35,42),(0x4348f7cdc6470eb329f119,38,50),(0x10b4615f7e0eded6b6cb295,38,55),(0x923159a2b0e1346175a9e9,38,64),(0x227d821087bd77a36a8d4,39,39),(0x14eaa8a990f25a8d9f41706,39,44),(0x50b4e40916d5175a5fb77,39,50),(0x5a2b5e40a9ed0f498a19a2,39,52),(0x499541628b773c7d9396ff,39,59),(0x7f9b087171cd776e34305a,39,61),(0x88a3b15739b7b5ec92e16d,40,50),(0x11b9a577540d7b1d6bdbfe,40,57),(0x2669013f017f7400385ad5a,40,59),(0x1433e992835ca45467831e5,40,63),(0xa553b99ce79b059db253e8,40,64),(0xb9c9c75177333f0a1a5ff,42,50),(0xedfb2f7a426bf1eecda3cb,42,63),(0x13090c4ee18c782bc92c153,42,64),(0x2501c694bdcce6ad0638ac1,44,46),(0xd57fc5184a2f0c41a5803a5,44,50),(0x1644e833499bfd423b583f0,61,61)]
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
theorem conclusion : AffineWireTree.Solves t12427 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12427

namespace W113Vega13.C00.N12428
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12428
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12428.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,41373,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,94943,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x2c5a1,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,44937,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,46751,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,1119,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,16549,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x21802,0x110101010002,[.raw 2 0x35dddff 8 0x13e020131020304]⟩,⟨2,0x19672,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13f02012c0209020306]⟩,⟨2,26055,0x1001010100112,[.raw 2 0x1f777d7 8 0x13102013e020304]⟩,⟨2,48257,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013e02]⟩,⟨2,78535,0x1101001010021,[.raw 2 0x177ddfd 10 0x13c0201360222020306]⟩,⟨2,74843,0x110112000110,[.raw 2 0x35d7fd7 10 0x136020b040140020304]⟩,⟨2,42142,0x110112001110,[.raw 2 0x35d7f57 23 0x28390a3723361e350534052d02270c1f0c1e7313014002]⟩,⟨2,5264,0x10110201110,[.raw 2 0x3dd7f57 12 0x13602220203060140020b04]⟩,⟨2,19828,0x110110201110,[.raw 2 0x35d7f57 30 0x1e391437053605330f300f2d02270182220e1e021d041a04106419014002]⟩,⟨2,36472,0x1101001210001,[.raw 2 0x177ddfd 12 0x140020b0401360222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12428.length) := [(6517,0,0),(13325,0,1),(13543,0,2),(13323,0,3),(12918,0,4),(13365,0,5),(13316,0,6),(13185,0,7),(13280,0,8),(13151,0,9),(13427,0,10),(13567,0,11),(13319,0,12),(7344,1,1),(13738,1,2),(14402,1,3),(12241,1,4),(12775,1,5),(12790,1,6),(13582,1,7),(12723,1,8),(13248,1,9),(13474,1,10),(13840,1,11),(14012,1,12),(6578,2,2),(13577,2,3),(13309,2,4),(13022,2,5),(13039,2,6),(13546,2,7),(13009,2,8),(13404,2,9),(13208,2,10),(13124,2,11),(13512,2,12),(0x4b67b,2,34),(7105,3,3),(12490,3,4),(12820,3,5),(12873,3,6),(0x132277,3,7),(12842,3,8),(13268,3,9),(13380,3,10),(0x62214,3,11),(13923,3,12),(0xc7feb,3,24),(0x78b85,3,35),(0x10b557,3,36),(16099,3,39),(11088,3,40),(0x490e0f,3,63),(6816,4,4),(13786,4,5),(13697,4,6),(12861,4,7),(13732,4,8),(13119,4,9),(13331,4,10),(13289,4,11),(12697,4,12),(6714,5,5),(13420,5,6),(13209,5,7),(13446,5,8),(13322,5,9),(13141,5,10),(12943,5,11),(12981,5,12),(6737,6,6),(13226,6,7),(13473,6,8),(13331,6,9),(13210,6,10),(12996,6,11),(13028,6,12),(6572,7,7),(13231,7,8),(13126,7,9),(13408,7,10),(13650,7,11),(13400,7,12),(0x43e78,7,59),(6741,8,8),(13365,8,9),(13217,8,10),(13011,8,11),(13031,8,12),(6587,9,9),(13314,9,10),(13486,9,11),(13234,9,12),(0x624a2,9,34),(0x45842,9,39),(0x11741e,9,55),(6622,10,10),(13188,10,11),(13322,10,12),(6487,11,11),(13604,11,12),(4407,11,39),(0x8e810,11,50),(0x18627d,11,52),(0x39e19,11,55),(0x3461e8,11,63),(6837,12,12),(0x7b32e,18,35),(27847,24,24),(0x11d4f0,24,35),(0x2ff7d,24,50),(0x1f87c,24,57),(0x28366,26,34),(0x2af2f,27,34),(0x31f28,28,55),(0x52429,30,34),(2300,31,57),(0x2f950,32,55),(0x2f51ac,34,35),(29719,34,38),(0x14cbbd,34,44),(0x57158,34,51),(0x70fe3,34,52),(0xc1445,34,54),(0x58d4f,34,57),(0x19ca9b,35,35),(0x29df0,35,39),(53633,35,40),(0x30ca0f,35,53),(0xb599b,35,55),(0x2bebcb,35,63),(0xb112a,36,57),(27820,38,55),(48783,39,44),(4162,39,48),(428,39,51),(82546,39,52),(5594,39,55),(11762,39,56),(42718,39,57),(58669,40,51),(873,40,52),(63589,43,59),(81652,43,61),(0x36069,44,55),(0x201d0,45,48),(0x4f0bc,45,55),(54559,47,57),(40988,48,57),(32487,48,61),(0xb2566,49,51),(0xdf711,49,63),(0x53d77,50,57),(0x24982,50,60),(0x7dfb4,51,55),(0xd67d7,53,55),(0x50723,55,57),(13186,60,64),(0xec811,61,61),(50327,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(87604,![4,-2,-2,2,-3,1,0,2,1,1,4,0,-3]),(1431,![25,9,-26,4,29,-13,-12,28,-13,19,-13,-40,7]),(536,![3,40,11,33,-27,-16,-15,10,-16,0,3,12,22])]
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
theorem conclusion : AffineWireTree.Solves t12428 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12428

namespace W113Vega13.C00.N12429
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12429
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12429.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,26013,0x111011000211,[.raw 2 0x3575ff5 10 0x13f013a012d06013202]⟩,⟨2,8078,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,11909,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013f013a013206]⟩,⟨2,0x1c41f,0x102101111000,[.raw 2 0x37dd57f 6 0x13f02013a02]⟩,⟨2,98664,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x2692e,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13202013f013a012d06]⟩,⟨2,2750,0x101101211000,[.raw 2 0x375dd7f 10 0x13f02013d0222020c06]⟩,⟨2,0x2b61e,0x110101010002,[.raw 2 0x35dddff 8 0x13e020131020304]⟩,⟨2,92510,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013f0132012b06]⟩,⟨2,12257,0x1010012000111,[.raw 2 0x1df7fd5 8 0x13d020c04013f02]⟩,⟨2,0x286f2,0x1101001010021,[.raw 2 0x177ddfd 10 0x13c0201360222020306]⟩,⟨2,90185,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13a02013f02]⟩,⟨2,897,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013e02]⟩,⟨2,24127,0x10110101120,[.raw 2 0x3dd775f 10 0x1360222020306013c02]⟩,⟨2,15558,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12429.length) := [(2988,0,0),(6458,0,1),(6511,0,2),(6322,0,3),(6744,0,4),(6417,0,5),(6802,0,6),(6406,0,7),(6372,0,8),(6674,0,9),(5963,0,10),(6527,0,11),(6514,0,12),(3060,1,1),(6229,1,2),(6400,1,3),(6604,1,4),(6777,1,5),(6330,1,6),(6140,1,7),(6824,1,8),(6772,1,9),(6351,1,10),(6325,1,11),(6340,1,12),(3110,2,2),(6545,2,3),(6313,2,4),(6633,2,5),(6338,2,6),(6411,2,7),(6656,2,8),(6490,2,9),(6792,2,10),(6550,2,11),(6393,2,12),(0x46025,3,3),(6248,3,4),(6185,3,5),(6390,3,6),(6974,3,7),(5811,3,8),(0x547a5,3,9),(7215,3,10),(0x15b195,3,11),(6912,3,12),(0x8575d,3,34),(0x82766,3,47),(0x728b4,3,53),(0x76246,3,63),(3642,4,4),(5870,4,5),(6325,4,6),(7180,4,7),(5962,4,8),(6478,4,9),(5917,4,10),(6227,4,11),(6780,4,12),(3285,5,5),(6660,5,6),(6154,5,7),(6711,5,8),(6561,5,9),(6564,5,10),(6304,5,11),(6048,5,12),(3068,6,6),(6181,6,7),(6801,6,8),(6567,6,9),(6635,6,10),(6197,6,11),(6229,6,12),(3508,7,7),(5783,7,8),(6091,7,9),(6289,7,10),(6715,7,11),(7278,7,12),(0x38763,7,55),(3494,8,8),(6974,8,9),(6129,8,10),(5945,8,11),(5811,8,12),(3657,9,9),(5699,9,10),(5507,9,11),(5887,9,12),(3533,10,10),(7260,10,11),(6731,10,12),(3584,11,11),(6883,11,12),(0x6dd5da,11,35),(86991,11,46),(0x9017e,11,52),(0xe4a73,11,54),(0x155af5,11,55),(3508,12,12),(58903,16,61),(0xe1792,18,34),(0x5dee5,18,54),(0x398be,18,55),(0x20e50,18,57),(46577,24,34),(0x43966,24,35),(0x2deb0,24,43),(0x54351,25,47),(0x1fa33,25,55),(0x19b86,28,55),(75427,29,36),(2302,29,39),(0x2285c,31,46),(94807,34,39),(48521,34,40),(0x22f283,34,50),(0x6972d,34,52),(0x13e801,34,55),(0x2fdbb0,35,43),(70318,35,47),(0xd03bd,35,48),(0x2e2523,35,49),(0x347e6,35,58),(0x1a21ee,36,51),(0x1ae2e4,36,57),(0xcddf7,36,61),(62207,39,48),(8871,39,54),(53693,39,61),(779,39,62),(7031,39,63),(3480,40,51),(9679,40,55),(13426,40,57),(4878,40,59),(14160,41,55),(0x4dbf5,43,47),(0x2e69d,43,57),(0x61e2a,43,59),(0x136c8f,43,60),(0xa642e,43,61),(0x50a5e,43,63),(0x5a2fa,44,55),(61031,46,49),(0x65cba,46,63),(0xcca33,48,61),(0x7f294,49,51),(0x8909e,49,54),(0xd86f2,49,57),(0x2a48b,55,55),(0x2ab68,55,56),(0x629d2,55,57),(0xf5f54,55,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(225,![10,-7,-3,20,40,-24,-17,36,-38,-21,-9,8,38]),(277,![14,-11,-28,-25,25,-4,1,40,23,32,-30,-36,-20]),(53633,![4,-1,-3,3,-2,2,-1,1,-1,0,4,0,-2]),(86377,![1,1,2,2,3,-1,-2,-1,-3,-2,-3,-1,4]),(686,![13,6,21,18,28,-14,-18,-5,-35,-17,-27,-13,40]),(38,![10,7,-5,-37,21,-1,1,-3,14,38,-40,-39,-12]),(49915,![1,2,-3,3,-2,0,1,0,-1,4,0,0,2]),(2488,![40,28,3,-14,-17,-21,-12,24,-8,-12,21,-15,-11]),(118,![32,-35,-28,15,21,13,-40,-4,20,4,18,-7,3])]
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
theorem conclusion : AffineWireTree.Solves t12429 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12429

namespace W113Vega13.C00.N12431
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12431
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12431.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x46d8b,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,57907,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x197c1,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,42792,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,50573,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x32889,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13d02012c0209020306]⟩,⟨2,2025,0x101101111200,[.raw 2 0x375d57f 10 0x12c0209020306013d02]⟩,⟨2,52901,0x20110101100,[.raw 2 0x3fd775f 23 0x13c02143a053519330532142e14230613020e020d2d13]⟩,⟨2,3891,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13c020f35053305320531052c32230e13020e040d3713]⟩,⟨2,0x1a96e,0x10110102100,[.raw 2 0x3dd77df 6 0x13c02013502]⟩,⟨2,71960,0x111001020011,[.raw 2 0x357dff5 36 0x1330201fa3d643c01e1373232642e322d7d2c0428012701fa231e1901c8181e1003db1b]⟩,⟨2,7484,0x2110101011000,[.raw 2 0x35ddd7f 6 0x12e02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12431.length) := [(13141,0,0),(27266,0,1),(27819,0,2),(26594,0,3),(26334,0,4),(27131,0,5),(27548,0,6),(26034,0,7),(27123,0,8),(27118,0,9),(26201,0,10),(26903,0,11),(26659,0,12),(13603,1,1),(27173,1,2),(26760,1,3),(26168,1,4),(26897,1,5),(26974,1,6),(26664,1,7),(26909,1,8),(26896,1,9),(26707,1,10),(26891,1,11),(26807,1,12),(13419,2,2),(26955,2,3),(25939,2,4),(26770,2,5),(26667,2,6),(27111,2,7),(26808,2,8),(26839,2,9),(27032,2,10),(26820,2,11),(26954,2,12),(13384,3,3),(26976,3,4),(26899,3,5),(26942,3,6),(26754,3,7),(26917,3,8),(26876,3,9),(26761,3,10),(26849,3,11),(26811,3,12),(0x10f479,3,44),(0x45356,3,45),(0x338837,3,61),(14104,4,4),(26647,4,5),(26478,4,6),(27204,4,7),(26651,4,8),(26740,4,9),(27197,4,10),(26765,4,11),(26963,4,12),(13408,5,5),(26750,5,6),(27023,5,7),(26811,5,8),(26791,5,9),(26939,5,10),(26840,5,11),(26878,5,12),(13306,6,6),(27138,6,7),(26710,6,8),(26712,6,9),(27039,6,10),(26785,6,11),(26891,6,12),(13258,7,7),(26977,7,8),(26918,7,9),(26573,7,10),(26943,7,11),(26781,7,12),(13401,8,8),(26787,8,9),(26943,8,10),(26804,8,11),(26846,8,12),(13373,9,9),(26901,9,10),(26821,9,11),(26837,9,12),(0x41d7d8,9,34),(0x530b5,9,39),(32235,9,40),(0x2c5a77,9,43),(27751,9,46),(13318,10,10),(26892,10,11),(26778,10,12),(13423,11,11),(26844,11,12),(0x1a68a7,11,35),(0x410115,11,61),(13405,12,12),(0x8d562,15,35),(0x7c7bd,15,55),(0xefaa0,16,35),(0x1c812,16,55),(54577,16,60),(0x845be,18,35),(0x28d8e,18,53),(28779,18,61),(0x1a405,19,55),(0xb66dc,20,35),(0x2ff9e,20,55),(0x2c99b,20,60),(0x5abbc,23,35),(89033,24,24),(0x75bb0,24,35),(0x8f1b0,24,47),(0x212da,24,50),(0x2c606,24,53),(0x32393,24,55),(0x33770,25,34),(0x2c6d7,26,35),(0x9769e,26,55),(0x7dd30,27,60),(0x921ad,28,55),(96049,29,51),(0x760ae,29,55),(0x41644,29,60),(34445,32,55),(0x22180,32,60),(0x954be,34,45),(0x113cd1,34,49),(0x95af9,34,52),(0x19e10f,34,59),(56549,35,39),(55664,35,40),(4125,35,41),(43560,39,44),(8143,39,45),(13609,39,52),(30518,39,53),(68077,39,55),(1399,39,56),(66595,39,57),(2193,40,51),(14216,40,52),(9733,40,53),(9230,41,55),(0x46a87,43,45),(0xcb759,43,49),(0x94cfa,43,51),(0x13a0e5,43,52),(57138,44,60),(0x3a9e5,45,53),(78479,46,53),(0x7a59a,47,51),(0x86967,47,54),(0xe1fea,47,57),(0x286bf,49,61),(93655,50,60),(0x93d9f,51,55),(0x2dd6e,51,59),(0x39ea2,52,53),(23637,53,55),(0x4801f,54,60),(0x72dd2,57,60),(70645,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2647,![21,21,21,-2,-40,3,8,-7,3,3,-7,0,-2]),(137,![4,0,-2,1,-1,-1,-2,2,-1,-1,2,0,1]),(1394,![40,-1,-25,9,-7,-10,-20,24,-10,-7,19,-4,6])]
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
theorem conclusion : AffineWireTree.Solves t12431 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12431

namespace W113Vega13.C00.N12432
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12432.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3a384,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13202013d013a012d06]⟩,⟨2,0x1b0ef,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,34898,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x1fe29,0x102101111000,[.raw 2 0x37dd57f 6 0x13d02013a02]⟩,⟨2,20285,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,19355,0x111011000211,[.raw 2 0x3575ff5 10 0x13d013a012d06013202]⟩,⟨2,39874,0x101101211000,[.raw 2 0x375dd7f 10 0x13d02013a0224022306]⟩,⟨2,0x1a1fd,0x20110101100,[.raw 2 0x3fd775f 23 0x13c02143a053519330532142e14230613020e020d2d13]⟩,⟨2,25182,0x1121001010011,[.raw 2 0x177ddf5 23 0x143a053519330532142e14230613020e020d2d13013c02]⟩,⟨2,59339,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013d0132012b06]⟩,⟨2,17466,0x110101211000,[.raw 2 0x35ddd7f 24 0x1e3d413c1e37412e052c012901822308200e1d7813013102]⟩,⟨2,87947,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13a02013d02]⟩,⟨2,9317,0x1101001210011,[.raw 2 0x177ddf5 23 0xf35053305320531052c32230e13020e040d3713013c02]⟩,⟨2,99434,0x121001010011,[.raw 2 0x377ddf5 10 0x13302013c0131012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12432.length) := [(15058,0,0),(29723,0,1),(29755,0,2),(28967,0,3),(29790,0,4),(29303,0,5),(29527,0,6),(29238,0,7),(30015,0,8),(29346,0,9),(30293,0,10),(29263,0,11),(29739,0,12),(14794,1,1),(29458,1,2),(29822,1,3),(29929,1,4),(29631,1,5),(29588,1,6),(30065,1,7),(29465,1,8),(29565,1,9),(29682,1,10),(29718,1,11),(29758,1,12),(14652,2,2),(29800,2,3),(30131,2,4),(29584,2,5),(29493,2,6),(30249,2,7),(29423,2,8),(29323,2,9),(29776,2,10),(29704,2,11),(29842,2,12),(15370,3,3),(29225,3,4),(30399,3,5),(30092,3,6),(30051,3,7),(29295,3,8),(30535,3,9),(28634,3,10),(30416,3,11),(29488,3,12),(0x2c61b7,3,34),(38175,3,50),(14609,4,4),(29622,4,5),(29908,4,6),(28734,4,7),(30171,4,8),(29990,4,9),(29781,4,10),(29537,4,11),(29529,4,12),(15050,5,5),(29787,5,6),(30201,5,7),(29342,5,8),(30019,5,9),(29087,5,10),(30092,5,11),(29620,5,12),(14825,6,6),(30170,6,7),(29345,6,8),(29746,6,9),(29448,6,10),(29900,6,11),(29709,6,12),(14579,7,7),(29830,7,8),(30542,7,9),(29067,7,10),(29989,7,11),(29357,7,12),(0x7c6d8,7,55),(14887,8,8),(29026,8,9),(30235,8,10),(29370,8,11),(29867,8,12),(14991,9,9),(29001,9,10),(30137,9,11),(29695,9,12),(15323,10,10),(29028,10,11),(29802,10,12),(15069,11,11),(29544,11,12),(0x2949d7,11,35),(14832,12,12),(0x3c935,16,35),(0x8727d,16,55),(0x328a0,16,60),(0x1daac,18,55),(0x18d00,19,55),(0x783e9,24,34),(0xfa93e,24,35),(0x1a2e2,24,46),(0x243e0,24,47),(0x1917f,24,50),(23878,24,53),(0x6cbfa,24,55),(0x5d266,25,47),(0x269c7,27,55),(0x2d4e2,27,60),(0x924ba,28,55),(48847,29,54),(30582,29,59),(43221,29,60),(0x49d8ac,34,35),(4766,34,40),(0x52370,34,47),(0x73118,34,52),(0xe65e0,34,55),(0x5074b,34,57),(0x12122d,34,59),(0x99bc2,34,60),(0x34d35f,35,36),(0x22caa2,35,43),(0x5ed04,35,46),(0xa9583,35,47),(0xc1daa,35,57),(0xc2e8a,35,58),(0x12ce6e,36,51),(0x48294,36,52),(0x190be,37,55),(9348,39,44),(30080,39,49),(17099,39,51),(10039,39,52),(2530,39,59),(13715,39,61),(53055,42,60),(0xc5c2d,43,51),(0xa597a,43,52),(0x7c663,43,53),(0xa2996,43,57),(0x346a2,43,58),(0x2695e,43,59),(0x34df9,44,55),(0x7bed9,46,57),(0xc2a52,47,51),(96645,47,57),(0x57a55,47,60),(0x1de46,48,50),(0x49dcc,48,60),(0x8f2de,49,54),(0x9c26a,49,58),(0x93ddf,50,50),(0x7866d,50,57),(0x3c8e2,50,58),(61406,50,59),(23275,54,59),(0x603ce,55,55),(0x772ce,55,57),(0x589bd,55,61),(0x359a1,57,60),(0xae95d,60,60),(82519,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(534,![5,-15,-27,9,35,-7,-15,40,-21,-22,5,2,11]),(0x188f7,![1,2,3,2,-2,0,-1,-1,-3,-4,1,3,3]),(47,![24,-2,1,-40,9,-24,-12,-21,20,-28,38,-26,6]),(26177,![4,4,0,0,-1,2,-4,2,0,0,-2,-2,-1])]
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
theorem conclusion : AffineWireTree.Solves t12432 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12432

namespace W113Vega13.C00.N12433
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12433
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12433.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x38bd3,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x2ca97,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x1d60f,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,6957,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,35139,0x101102111000,[.raw 2 0x375f57f 12 0x13a0209040132012d012b06]⟩,⟨2,12163,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,42229,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13a0132012b020908012d02]⟩,⟨2,52398,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013a0132012b020908]⟩,⟨2,0x279e2,0x101101211000,[.raw 2 0x375dd7f 14 0x13a0209040132012d012b022208]⟩,⟨2,45669,0x1011010200111,[.raw 2 0x1d77fd5 23 0x538053605320531142204160215020e020d1413013a02]⟩,⟨2,240,0x1011010020111,[.raw 2 0x1d77fd5 14 0x139013301320131012b0a013a02]⟩,⟨2,0x1a2fb,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12433.length) := [(9918,0,0),(20430,0,1),(19837,0,2),(19682,0,3),(20312,0,4),(20194,0,5),(20221,0,6),(19980,0,7),(19772,0,8),(19876,0,9),(19950,0,10),(19806,0,11),(20150,0,12),(0xcdd50,0,34),(9590,1,1),(19995,1,2),(20648,1,3),(19912,1,4),(19663,1,5),(19685,1,6),(20362,1,7),(20655,1,8),(20270,1,9),(20656,1,10),(20056,1,11),(19720,1,12),(9781,2,2),(19905,2,3),(20471,2,4),(19979,2,5),(19959,2,6),(20327,2,7),(20000,2,8),(19769,2,9),(20417,2,10),(19659,2,11),(20109,2,12),(9705,3,3),(20154,3,4),(20404,3,5),(20372,3,6),(19544,3,7),(19815,3,8),(19838,3,9),(19990,3,10),(19728,3,11),(20200,3,12),(0x576fec,3,36),(0x16d00b,3,55),(9734,4,4),(20098,4,5),(20105,4,6),(19650,4,7),(20420,4,8),(20418,4,9),(20100,4,10),(20160,4,11),(19804,4,12),(0x19f0c0,4,34),(9931,5,5),(19826,5,6),(20337,5,7),(20182,5,8),(20066,5,9),(20241,5,10),(20177,5,11),(20029,5,12),(9916,6,6),(20331,6,7),(20169,6,8),(20055,6,9),(20267,6,10),(20179,6,11),(20023,6,12),(9425,7,7),(19903,7,8),(19914,7,9),(20394,7,10),(20360,7,11),(20406,7,12),(9598,8,8),(19542,8,9),(19663,8,10),(20597,8,11),(20705,8,12),(9821,9,9),(20220,9,10),(20288,9,11),(20548,9,12),(0x7942a,9,49),(0x73842,9,50),(9367,10,10),(20162,10,11),(19948,10,12),(9463,11,11),(19440,11,12),(0x81029,11,50),(9694,12,12),(0xdd7a5,16,35),(35853,20,50),(2206,24,39),(0x90177,24,43),(80875,24,47),(0x41e9c,24,48),(3745,24,49),(0x90df6,24,50),(0xd266a,24,58),(0x3e7e5,25,34),(0x47be7,25,43),(0x82ccf,25,47),(0x50f62,25,58),(0x8ad5d,26,34),(0x4fbe9,27,48),(0x838ab,27,58),(69277,28,58),(7790,29,29),(0x45054,29,50),(0x6fd11,29,54),(0xa35b8,29,58),(717,30,58),(0x6c8b1,34,44),(0xb43f1,34,47),(0x273b5f,34,48),(0x13597d,34,50),(0x3bdff3,34,51),(45861,34,52),(0xbb2f4,34,55),(0x1f0d48,34,57),(0xdf69e,34,58),(87123,35,39),(0x1d33f7,35,43),(0x1c2f9a,35,46),(0x34e3e6,35,47),(0x13a6b6,35,55),(0x1c63f8,36,48),(0x560b8,36,52),(387,39,49),(26674,39,51),(27754,39,52),(22802,41,58),(649,42,48),(17915,43,47),(0x2fdc1a,43,51),(0x189a22,43,57),(0x1272b5,44,58),(0x941e4,46,50),(0x13d122,46,55),(0x673ed,46,57),(0x9a0ae,47,48),(0x2db83,47,50),(0x8fc5a,47,51),(42348,47,54),(0x25146,48,48),(0x53e53,48,54),(0x69580,48,56),(50728,48,58),(0x32eaf,49,49),(0x13c537,49,54),(96964,50,53),(0x4df56,50,57),(0xaafd1,51,55),(90649,53,53),(0x53e81,53,55),(0x2da7a,54,58),(0x40df4,55,57),(0xfa510,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(811,![3,4,20,-14,-31,13,13,-40,20,17,4,-6,-12]),(129,![14,-17,11,18,-10,-10,-10,-16,-6,-7,20,40,19]),(878,![8,5,22,14,-9,0,0,14,-4,13,-40,15,-7]),(12,![16,-40,-2,27,-10,-15,-15,26,40,21,19,-19,-31])]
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
theorem conclusion : AffineWireTree.Solves t12433 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12433

namespace W113Vega13.C00.N12436
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12436
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12436.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xae83e2f,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x12278652,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,0x7ecdef4,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x206bdf1,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0xf5d3d98,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x2abacb0,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12f020136020b04]⟩,⟨2,0x469385,0x1101000111021,[.raw 2 0x177f57d 8 0x135022204013602]⟩,⟨2,0x247eacd,0x1101001011021,[.raw 2 0x177dd7d 8 0x135020136022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12436.length) := [(0x5cd9c,0,0),(0xb9912,0,1),(0xb9777,0,2),(0xb97fd,0,3),(0xb9390,0,4),(0xb9ae5,0,5),(0xb9ab8,0,6),(0xb9dac,0,7),(0xb9ace,0,8),(0xb982a,0,9),(0xb9a25,0,10),(0xb976f,0,11),(0xb96b3,0,12),(0x5cac2,1,1),(0xb99f2,1,2),(0xb990f,1,3),(0xb992c,1,4),(0xb9897,1,5),(0xb9859,1,6),(0xb9745,1,7),(0xb98a0,1,8),(0xb97c2,1,9),(0xb974f,1,10),(0xb9a8f,1,11),(0xb9a90,1,12),(0x5ccb5,2,2),(0xb9835,2,3),(0xb9b1b,2,4),(0xb992f,2,5),(0xb9902,2,6),(0xb96c7,2,7),(0xb9948,2,8),(0xb99eb,2,9),(0xb974c,2,10),(0xb9836,2,11),(0xb972c,2,12),(0x5cc6d,3,3),(0xb9864,3,4),(0xb9970,3,5),(0xb999b,3,6),(0xb98f4,3,7),(0xb9963,3,8),(0xb9931,3,9),(0xb9993,3,10),(0xb9907,3,11),(0xb9845,3,12),(0x4348eb9a,3,13),(0x4b35f35,3,15),(0x100383c7,3,16),(0x1e31e33a,3,25),(0x2f3d6e4f,3,26),(0x5b22f7e7,3,44),(0xc1b4c844,3,46),(0xeabc659,3,50),(0x732f917d,3,54),(0xa85b727b,3,55),(0x5cce4,4,4),(0xb99f2,4,5),(0xb99e1,4,6),(0xb954e,4,7),(0xb99b8,4,8),(0xb9894,4,9),(0xb9987,4,10),(0xb9a49,4,11),(0xb967d,4,12),(0x5cb3b,5,5),(0xb9680,5,6),(0xb99ee,5,7),(0xb9668,5,8),(0xb97fb,5,9),(0xb97ef,5,10),(0xb9994,5,11),(0xb9c5b,5,12),(0x5cb3b,6,6),(0xb9a07,6,7),(0xb9689,6,8),(0xb97ee,6,9),(0xb97f7,6,10),(0xb99a3,6,11),(0xb9c7b,6,12),(0x5cf77,7,7),(0xb99fb,7,8),(0xb98c8,7,9),(0xb9a91,7,10),(0xb9645,7,11),(0xb96f3,7,12),(0x64b5e3,7,40),(0x1661850d,7,48),(0x150d4efb,7,57),(0x5cb3e,8,8),(0xb980a,8,9),(0xb9800,8,10),(0xb999d,8,11),(0xb9c51,8,12),(0x5cc23,9,9),(0xb97c5,9,10),(0xb9ae1,9,11),(0xb9bd9,9,12),(0x378a116,9,40),(0x11b8ff1ec,9,48),(0x897695fd,9,52),(0x15b0d9ff1,9,57),(0x5cda6,10,10),(0xb9850,10,11),(0xb9972,10,12),(0x5cbbb,11,11),(0xb965a,11,12),(0x7af8220,11,34),(0x569bcf24,11,57),(0x5c9fe,12,12),(0x1570c75a7,12,35),(0x128ce6a6,14,35),(0x1d3f0561,15,34),(0x10f605af,15,35),(0x10d22c01,15,58),(0xac7f59c,16,34),(0x23b668a8,16,58),(0x699ce27,18,58),(0x2824f1c3,22,35),(0x40182b8,24,57),(0x446c2c71,24,59),(0x118688d,28,29),(70424,28,39),(0xfd8fb7d,29,34),(0x29a3751,29,55),(0x20558e61,30,34),(0x18083fd4,30,58),(0xefde16,32,58),(0x3fd4625,34,40),(0x33b0ff,34,41),(0x2de7f4ab,34,44),(0x60af542,34,48),(0xc3f30675,34,55),(0x1d34ddc2,34,59),(0x189ecb,35,40),(0x7e7e1621,35,43),(0x1724641e,35,46),(0x25f4477f,35,47),(0x26500b07,35,50),(0x61c91bf2,35,59),(0x6791104d,36,58),(0x143383,39,40),(0x26ddc3b,39,55),(0x174e048,40,45),(0x49fb1d6,40,51),(0x12561d3,40,52),(0x28ac027,40,55),(0x16d50a,42,58),(0x4ee3fc,43,52),(0x1a0cab69,45,48),(0x4f67b006,45,57),(0x3c486ab6,46,58),(0x45934da,47,59),(0x14cd1f56,48,52),(0x11e5d19,48,55),(0x1ded3147,49,52),(0x381f136e,50,59),(0x341eacec,51,55),(0x797cdeda,51,57),(0x57c9e694,52,59),(0x65f456b,54,55),(0x2109471a,55,56),(0x3b0e5720,55,58),(0x22e44b69,58,58),(0x656efed,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xb5ea2,![10,10,-21,0,15,-23,-23,16,-23,-21,13,15,40]),(0x57083,![40,-8,-7,0,-12,3,3,34,3,-2,-6,-8,-11]),(0x2b64d88,![3,-1,-4,0,-1,-1,-1,2,-1,-2,2,1,4]),(61735,![33,-6,-40,0,-9,-12,-12,23,-12,-23,22,8,36]),(0x77266,![23,32,5,-1,-40,-1,-1,6,-1,23,-33,-24,16]),(0x70169,![19,-20,36,-5,-40,16,16,3,16,23,-38,-11,-10]),(0xbd122,![27,-27,20,9,5,-25,-25,6,-25,-17,-15,14,40]),(0x1bd79d,![16,-6,-6,1,-15,-1,-1,40,-1,-7,25,-17,-5]),(0x880fe,![31,40,-1,2,17,-16,-16,-4,-16,21,-19,-40,-10])]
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
theorem conclusion : AffineWireTree.Solves t12436 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12436

namespace W113Vega13.C00.N12437
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12437
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12437.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x170330be,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x16e6096,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x42d2990,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,0x319e1db,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x35dccfd,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0xd51707f,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0xd3ab07,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x4da3a0,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x4e506a6,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12f020136020b04]⟩,⟨2,0x43e72ab,0x1101001011021,[.raw 2 0x177dd7d 8 0x135020136022204]⟩,⟨2,0xee27ce,0x1101000111021,[.raw 2 0x177f57d 8 0x135022204013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12437.length) := [(0x84427,0,0),(0x107916,0,1),(0x10839d,0,2),(0x1083c2,0,3),(0x107db2,0,4),(0x107d60,0,5),(0x107d71,0,6),(0x107dd2,0,7),(0x107732,0,8),(0x107864,0,9),(0x10725f,0,10),(0x107e12,0,11),(0x1084b3,0,12),(0x83fc0,1,1),(0x107f3b,1,2),(0x107cab,1,3),(0x107b72,1,4),(0x108025,1,5),(0x10804f,1,6),(0x107bce,1,7),(0x107ebb,1,8),(0x1080fa,1,9),(0x107cc5,1,10),(0x107cd0,1,11),(0x107b6d,1,12),(0x83b9d,2,2),(0x108064,2,3),(0x108259,2,4),(0x10799e,2,5),(0x10797e,2,6),(0x108355,2,7),(0x107f40,2,8),(0x1078db,2,9),(0x107fc4,2,10),(0x107fd3,2,11),(0x107fd8,2,12),(0x83f21,3,3),(0x1078d2,3,4),(0x107cda,3,5),(0x107cd7,3,6),(0xb2ec56d9,3,7),(0x107890,3,8),(0x107b60,3,9),(0x107d96,3,10),(0x14bf746ef,3,11),(0x1082c0,3,12),(0x3d69ad54,3,13),(0xe48c85f,3,16),(0x8e1c72,3,24),(0xc33e0c62,3,36),(0x6b61990c,3,45),(0x1549c456d,3,50),(0x83c52,4,4),(0x107eb2,4,5),(0x107f0d,4,6),(0x107e82,4,7),(0x107ab2,4,8),(0x107fee,4,9),(0x108051,4,10),(0x1077d0,4,11),(0x107e85,4,12),(0x83ede,5,5),(0x107dca,5,6),(0x107faf,5,7),(0x1080b7,5,8),(0x107e90,5,9),(0x107fe8,5,10),(0x107f5f,5,11),(0x107b0e,5,12),(0x83ec3,6,6),(0x107f7f,6,7),(0x1080a6,6,8),(0x107e75,6,9),(0x107fbe,6,10),(0x107f28,6,11),(0x107af0,6,12),(0x83e9f,7,7),(0x107f61,7,8),(0x10781c,7,9),(0x1072b3,7,10),(0x1082d0,7,11),(0x107dcd,7,12),(0x4c52e51,7,40),(0xc48a8c9,7,57),(0x84072,8,8),(0x1080c6,8,9),(0x108156,8,10),(0x107eee,8,11),(0x107794,8,12),(0x84286,9,9),(0x108211,9,10),(0x107ec4,9,11),(0x107997,9,12),(0x263c062,9,40),(0x31e1a090,9,48),(0xcb7805cb,9,52),(0x130a3af21,9,57),(0x83f36,10,10),(0x108047,10,11),(0x107b12,10,12),(0x83d26,11,11),(0x107bad,11,12),(0x1afd7f605,11,34),(0x258396e7,11,35),(0x164b521,11,40),(0x286f36c4,11,48),(0x1d5dff8e,11,55),(0x13196051,11,57),(0xf74f6043,11,59),(0x84267,12,12),(0x1c7437f0,12,35),(0x1e819a8b,16,35),(0x98e3489,16,58),(0x62bf2f4a,24,34),(0x1a0e48c9,24,57),(0x24a201,27,40),(0x6f5e67a,27,48),(0x468431f,28,54),(0x616cf44,29,52),(0x7c44e60,29,55),(0xc2b082c,30,58),(0x463d86b,31,48),(0x140a4264f,34,35),(0x12f41cd,34,39),(0x2a35836,34,40),(0x7ef07fd9,34,44),(0xc6a5bf55,34,45),(0x15368e0,34,46),(0x7fe2785f,34,50),(0x22ab175e,34,55),(0x34a0479d,34,57),(0x180bbb7e,34,58),(0xd88eec5b,35,43),(0xf1ca0d9a,35,46),(0x754af361,35,48),(0x4d2c00ef,35,53),(0x70292a6e,35,57),(0x2a0e4b9f,35,58),(0xb01e33f9,36,58),(0xae9ef8,39,48),(0x2821871,39,55),(40630,40,45),(0x20a300,40,48),(0x5aaac10,40,51),(0x48568,40,54),(0x1f6513c,40,55),(0xeea304,41,58),(0x82bb62,42,58),(0x4e83cd5,43,58),(0x3d55e8d,43,59),(0x4d799dd0,45,57),(0x1f7ee609,46,58),(0xa84635b,48,55),(0x56a8cbdc,51,55),(0x6b954dfb,51,57),(0x6af0320,56,57),(0x1cdace4f,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1276ba,![11,4,-13,2,22,-24,-24,4,-24,-19,14,11,40]),(0xeba5f,![18,15,-38,-4,-13,4,4,40,4,4,25,-3,-14]),(4266,![28,-10,28,13,-24,1,1,40,1,-30,-38,2,11]),(0x36fad,![38,-24,19,9,20,-18,-18,-2,-29,-36,-21,-5,40]),(0x102760,![40,38,-25,-3,5,-11,-11,2,-12,34,-11,-35,-4]),(0x5d9cb,![1,5,-30,25,40,-10,-10,-22,36,-9,-19,24,-7]),(0x18c95,![35,-40,18,-27,-27,13,13,4,33,30,-17,-8,-26]),(0x11fb8c,![40,-7,-1,18,-14,-2,-2,9,-29,-3,-13,-9,29]),(0x1fa90d,![24,22,-40,-16,0,-12,-12,29,8,13,36,-20,-12]),(0x5bff0,![6,12,-16,-6,-6,21,21,21,21,2,-13,3,-40]),(0x36e83,![30,-25,28,-14,-40,3,3,24,3,2,-17,-26,15]),(0x3c0c5,![27,13,-35,-37,6,-8,-8,-6,-8,40,16,-20,6])]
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
theorem conclusion : AffineWireTree.Solves t12437 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12437

namespace W113Vega13.C00.N12439
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12439
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12439.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x323d6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,77358,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x20941,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,14485,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x2f2be,0x2010010000111,[.raw 2 0x3df7fd5 19 0x13b02013a0139012e012c020b02090203020f]⟩,⟨2,0x2331f,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,63367,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12f020136020b04]⟩,⟨2,36152,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,61131,0x1101200111001,[.raw 2 0x177f57d 8 0x12f020b04013602]⟩,⟨2,50464,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,20447,0x1101001011021,[.raw 2 0x177dd7d 8 0x135020136022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12439.length) := [(6360,0,0),(11508,0,1),(7688,0,2),(8143,0,3),(8139,0,4),(8180,0,5),(9167,0,6),(9778,0,7),(8166,0,8),(10635,0,9),(9929,0,10),(8089,0,11),(10388,0,12),(6125,1,1),(8512,1,2),(7753,1,3),(7529,1,4),(8856,1,5),(9909,1,6),(9128,1,7),(8862,1,8),(10955,1,9),(10023,1,10),(7973,1,11),(8686,1,12),(5269,2,2),(9674,2,3),(9971,2,4),(9978,2,5),(9699,2,6),(9076,2,7),(9990,2,8),(8309,2,9),(9553,2,10),(9915,2,11),(8254,2,12),(5196,3,3),(10611,3,4),(10008,3,5),(8702,3,6),(9934,3,7),(10014,3,8),(8537,3,9),(9190,3,10),(10546,3,11),(9312,3,12),(0x70edd,3,24),(0x2d7fb7,3,44),(0x2ffdf,3,47),(0x257cca,3,49),(0x239ec2,3,53),(0x459a6a,3,59),(5493,4,4),(9558,4,5),(8793,4,6),(9479,4,7),(9523,4,8),(8240,4,9),(9194,4,10),(10052,4,11),(9783,4,12),(4998,5,5),(9362,5,6),(9525,5,7),(9975,5,8),(9070,5,9),(9211,5,10),(10038,5,11),(8845,5,12),(5118,6,6),(8736,6,7),(9369,6,8),(9859,6,9),(8861,6,10),(8955,6,11),(9376,6,12),(5107,7,7),(9538,7,8),(9163,7,9),(9725,7,10),(9737,7,11),(9376,7,12),(4986,8,8),(9107,8,9),(9232,8,10),(10039,8,11),(8864,8,12),(5617,9,9),(8796,9,10),(8682,9,11),(10041,9,12),(0x8dda4,9,34),(0x13835e,9,57),(5320,10,10),(9204,10,11),(8461,10,12),(5190,11,11),(9275,11,12),(0x5daad,11,35),(44512,11,46),(0xf8879,11,57),(5738,12,12),(0x296d9,13,35),(0x2e900,13,55),(0x5d9ee,16,35),(86905,16,55),(10387,19,55),(13244,20,55),(0xff6e2,23,35),(0x10d4b7,24,34),(10306,24,39),(11733,24,40),(0x19216,24,46),(0x1b2d8,24,54),(0xa7e5b,24,57),(0xa5e51,24,58),(45867,25,34),(0x1ed2b,25,35),(34286,25,55),(0x359ab,28,55),(0x6cfda,29,52),(0x3af65,29,55),(85438,29,59),(0x1c160,30,55),(0x5f3ad,32,55),(0x250ca7,34,44),(0x27eb5c,34,51),(0x890d0,34,52),(0x2b7f0,34,53),(0x244d32,34,57),(0xf253a,34,58),(0x1f451,35,39),(84193,35,40),(35272,35,45),(0x249f69,35,46),(0x175cd2,35,53),(0x539e1,35,57),(0x3c2a5a,35,59),(1288,39,45),(5665,39,51),(62879,39,52),(10522,39,55),(32474,40,48),(35328,40,51),(15640,40,52),(1286,40,59),(0x824e3,43,51),(0x21c7f,45,54),(0x96800,45,57),(0x68420,46,51),(0x238a5,46,55),(17607,47,58),(0x29243,48,57),(61015,50,58),(0x21e480,51,57),(0xb8f9a,51,58),(23862,51,59),(0xa4722,52,58),(0x8833e,53,55),(0x165f06,55,58),(0xc6e1c,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(30871,![1,-1,1,-1,-2,2,2,1,2,1,-1,-1,-4]),(5098,![5,21,3,-3,-11,-3,-14,5,-3,-12,40,12,-26]),(55285,![3,3,-1,-4,-3,-2,3,-2,-2,2,0,-3,1]),(359,![32,34,-11,-40,-25,-19,25,-22,-19,21,-1,-29,11]),(922,![39,-11,-25,3,36,-31,-31,4,-31,-11,17,-11,40]),(267,![25,40,-18,-9,-22,-2,-2,3,-2,34,1,-17,-6]),(1623,![40,3,-30,-1,-13,-8,-8,18,-8,14,-4,5,29]),(114,![14,-23,-6,0,1,18,18,1,18,12,-27,-40,-11]),(415,![36,26,13,-14,-15,-6,-6,21,-6,-29,30,-31,-40]),(1043,![0,3,8,40,-13,-2,-2,1,-2,6,5,-8,2])]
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
theorem conclusion : AffineWireTree.Solves t12439 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12439

namespace W113Vega13.C00.N12440
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12440
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12440.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2aba5,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,86989,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x404f3,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,29956,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x1bac0,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,4822,0x1010012000111,[.raw 2 0x1df7fd5 10 0x132012d012b06013b02]⟩,⟨2,91301,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,75261,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12f020136020b04]⟩,⟨2,83155,0x1010010200111,[.raw 2 0x1df7fd5 12 0x132012d012b022208013b02]⟩,⟨2,76748,0x1101001011021,[.raw 2 0x177dd7d 8 0x135020136022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12440.length) := [(3624,0,0),(4715,0,1),(3203,0,2),(3746,0,3),(2829,0,4),(5107,0,5),(5050,0,6),(6203,0,7),(5127,0,8),(6569,0,9),(4261,0,10),(6078,0,11),(4300,0,12),(2702,1,1),(4606,1,2),(4357,1,3),(4138,1,4),(4770,1,5),(4857,1,6),(4550,1,7),(4876,1,8),(4838,1,9),(4498,1,10),(5089,1,11),(4647,1,12),(2831,2,2),(5129,2,3),(5828,2,4),(4470,2,5),(4509,2,6),(3460,2,7),(4554,2,8),(3584,2,9),(5184,2,10),(3937,2,11),(4893,2,12),(2895,3,3),(6119,3,4),(4177,3,5),(4208,3,6),(4531,3,7),(4155,3,8),(3857,3,9),(5109,3,10),(3562,3,11),(5982,3,12),(33080,3,24),(0xb08a6,3,45),(0x1b9a55,3,49),(0x2ebb20,3,50),(0x1acbc1,3,55),(3586,4,4),(4040,4,5),(3969,4,6),(3926,4,7),(4020,4,8),(2754,4,9),(4822,4,10),(2513,4,11),(6609,4,12),(2436,5,5),(4865,5,6),(4900,5,7),(4826,5,8),(5606,5,9),(4976,5,10),(5059,5,11),(4157,5,12),(2415,6,6),(4881,6,7),(4831,6,8),(5571,6,9),(4973,6,10),(5046,6,11),(4180,6,12),(3130,7,7),(4858,7,8),(5926,7,9),(4594,7,10),(5795,7,11),(4395,7,12),(2386,8,8),(5576,8,9),(4934,8,10),(5021,8,11),(4085,8,12),(3024,9,9),(4234,9,10),(7029,9,11),(2903,9,12),(0xe9706,9,52),(2100,10,10),(4219,10,11),(4757,10,12),(0x2ec8e,10,48),(2136,11,11),(4828,11,12),(0x1a5bfe,11,52),(0x32d32,11,55),(2885,12,12),(13355,13,55),(0xd8df0,14,35),(0x2a13b,14,52),(5540,15,55),(0xb6fc2,16,35),(0x2308a,16,51),(0x3a231,16,52),(1335,21,48),(68401,24,46),(0x37462,24,55),(0x6fa2d,24,57),(0x8f4da,25,34),(3191,26,40),(0x28fc9,26,57),(70016,27,48),(25244,28,48),(0x55a4c,29,48),(0x1cd46,29,52),(30850,30,48),(0x9833c,33,34),(36086,34,41),(37022,34,42),(0x1f0f57,34,45),(0xb189d,34,48),(0x179257,34,50),(0x789af,34,52),(0x6a480,34,55),(34041,35,39),(16507,35,40),(0x441b4,35,43),(0x26920c,35,46),(0x19123c,35,47),(0x27461,35,53),(0x100b01,35,58),(0x60d6a,36,51),(11649,38,55),(1080,39,52),(162,40,45),(72756,40,51),(13666,40,52),(3921,40,55),(186,41,48),(0x11aa58,43,52),(0xee3b4,45,46),(0x178ddf,45,48),(0x21bb34,45,57),(0x53a7f,46,51),(0xc717a,46,55),(0x137c8f,47,58),(0x88b6e,48,54),(0x4bd8a,49,57),(42878,50,59),(0x212f2,51,54),(0x13c0a8,51,55),(0x2f1958,51,57),(0x114f15,54,59),(0x3bfac,55,58),(0x1907f,56,58),(36201,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68961,![0,1,-2,1,4,-2,-2,2,-2,-1,1,-1,3]),(134,![1,-15,23,-13,-40,22,22,-23,22,8,-9,8,-33]),(228,![16,-40,-10,-11,26,8,8,25,9,-11,3,-14,-24]),(148,![10,-8,24,36,-14,-15,-15,-30,-15,-2,-2,22,40]),(160,![40,-10,-32,12,-20,-1,-1,38,-1,39,-1,26,4]),(708,![5,2,-14,-16,21,-15,-15,-1,-15,-12,40,19,3]),(1300,![13,-10,9,17,16,-14,-14,-16,-14,-25,-2,-6,40]),(15590,![2,-4,-1,3,1,1,1,2,1,1,-1,-2,-1]),(768,![11,12,-29,14,30,-16,-16,16,-16,6,23,40,-11]),(1673,![7,10,-14,-12,-12,-13,-13,13,-13,40,11,-28,27]),(291,![10,14,30,8,-33,-2,-2,-40,-2,5,-29,-4,27]),(479,![30,-13,-21,27,17,-3,-3,27,-3,20,-33,-40,25]),(534,![40,15,-24,-35,-40,7,7,19,7,35,-6,22,-15])]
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
theorem conclusion : AffineWireTree.Solves t12440 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12440

namespace W113Vega13.C00.N12444
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12444
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12444.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,38781,0x1020110101100,[.raw 2 0x1fd775f 10 0x1370224020306013302]⟩,⟨2,0x1c860,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x23824,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,1246,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,58098,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,18167,0x1001010101120,[.raw 2 0x1f7775f 8 0x138020133022404]⟩,⟨2,0x4917b,0x1001010100120,[.raw 2 0x1f777df 10 0x13a0201330224020306]⟩,⟨2,0x1aaeb,0x110211000110,[.raw 2 0x35f5fd7 8 0x136020b04012f02]⟩,⟨2,65502,0x1010010001211,[.raw 2 0x1df7f75 8 0x13902012c020904]⟩,⟨2,15713,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,38371,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,43316,0x1101001011021,[.raw 2 0x177dd7d 8 0x135020136022204]⟩,⟨2,49852,0x2101001011011,[.raw 2 0x377dd75 8 0x135020137022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12444.length) := [(1505,0,0),(1653,0,1),(3166,0,2),(2217,0,3),(2683,0,4),(2436,0,5),(2295,0,6),(1910,0,7),(1690,0,8),(820,0,9),(898,0,10),(2268,0,11),(3037,0,12),(0x59174,0,46),(0xc30fc,0,57),(1934,1,1),(1177,1,2),(1964,1,3),(2418,1,4),(1007,1,5),(2064,1,6),(1545,1,7),(1769,1,8),(3253,1,9),(2611,1,10),(3309,1,11),(2598,1,12),(1272,2,2),(2197,2,3),(2337,2,4),(2594,2,5),(1981,2,6),(2506,2,7),(2083,2,8),(1569,2,9),(1708,2,10),(1908,2,11),(2563,2,12),(1123,3,3),(2332,3,4),(2248,3,5),(2166,3,6),(0x43480f,3,7),(2149,3,8),(2034,3,9),(2077,3,10),(0x33b395,3,11),(2270,3,12),(0xb6666,3,36),(0x96b23,3,44),(0xf9990,3,55),(2231,4,4),(1078,4,5),(2144,4,6),(2161,4,7),(507,4,8),(1104,4,9),(829,4,10),(2649,4,11),(4310,4,12),(1689,5,5),(2145,5,6),(2516,5,7),(3161,5,8),(2095,5,9),(2456,5,10),(1190,5,11),(1099,5,12),(995,6,6),(2341,6,7),(2217,6,8),(2481,6,9),(2363,6,10),(1997,6,11),(2174,6,12),(1325,7,7),(2303,7,8),(1815,7,9),(2274,7,10),(1810,7,11),(1771,7,12),(1775,8,8),(2914,8,9),(3192,8,10),(1458,8,11),(434,8,12),(1671,9,9),(3308,9,10),(2358,9,11),(856,9,12),(0x4e738e,9,36),(30893,9,40),(1787,10,10),(1982,10,11),(463,10,12),(1663,11,11),(3061,11,12),(0xc4ed6,11,35),(0xd3f60,11,36),(0x7468a,11,46),(0x9cfda,11,50),(0x9aacf,11,52),(0xd42cf,11,57),(2285,12,12),(12817,13,52),(0x14f521,14,35),(0x3f398,18,34),(0x3e2c0,18,35),(0x54536,24,34),(0xba712,24,35),(0x1be93d,24,36),(18826,24,40),(0x59594,24,46),(0x1c0e8,24,50),(0x3cafc,24,56),(0x3ccfd,24,57),(0x63b93,24,58),(0x233ff,25,58),(44811,26,46),(9000,26,57),(0x83137,27,58),(0x455df,29,58),(0x4c198,31,34),(0x131f19,34,44),(0xbdd6a,34,45),(0x61233,34,50),(0x133c68,34,55),(0x2051b,35,40),(0x27e48,35,44),(0x9f317,35,46),(0x1fc98b,35,50),(20411,35,53),(0x113145,35,57),(0x602c06,35,58),(0x8e94d,36,44),(0x4991b4,36,45),(0x54717,36,48),(0x11fdc8,36,51),(0x182c06,36,55),(12624,40,44),(7937,40,47),(65556,40,51),(6953,40,52),(5980,40,55),(23328,40,58),(34471,44,46),(0x2e44f,44,56),(0x5d600,45,46),(0x8e95c,45,57),(0xb563f,45,58),(0x82619,46,52),(0x7f12b,46,53),(38769,47,55),(0x43c7b,48,58),(39977,49,58),(0xfd259,50,50),(0x1876d,50,57),(0x35d0a,52,58),(0x5fe1d,55,56),(0x6ff37,57,57),(0x3f33d,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(20843,![3,-2,2,-1,-4,2,1,-2,1,-1,-1,0,1]),(239,![17,-12,18,3,40,-11,0,9,-31,-36,-30,7,37]),(675,![5,-32,-6,7,10,15,-2,13,7,2,1,-40,-4]),(425,![40,-14,14,1,5,11,-5,-18,-5,-22,-35,-1,29]),(476,![7,-40,25,0,-37,39,2,17,28,-15,8,-21,-37]),(583,![33,-26,-39,3,8,0,-29,18,6,40,17,-30,16])]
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
theorem conclusion : AffineWireTree.Solves t12444 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12444

namespace W113Vega13.C00.N12446
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12446
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12446.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5f5bf7a,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x8c2b50b,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x52000e0,0x110101010021,[.raw 2 0x35dddfd 8 0x133022404013802]⟩,⟨2,0x678c554,0x110211000110,[.raw 2 0x35f5fd7 8 0x136020b04012f02]⟩,⟨2,0x4c8a7d1,0x1001010102110,[.raw 2 0x1f777d7 6 0x13802013a02]⟩,⟨2,0x2010b75,0x1001010101120,[.raw 2 0x1f7775f 8 0x138020133022404]⟩,⟨2,0x48ccdea,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,0x365a7a9,0x1020110101100,[.raw 2 0x1fd775f 10 0x1370224020306013302]⟩,⟨2,0xa85e569,0x2010010001111,[.raw 2 0x3df7f55 10 0x13902013b012c012b06]⟩,⟨2,0x100a993,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x106348,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x2cae69e,0x1101200111001,[.raw 2 0x177f57d 8 0x12f020b04013602]⟩,⟨2,0x1404be,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12f020136020b04]⟩,⟨2,0x1928553,0x121001010011,[.raw 2 0x377ddf5 10 0x1330201370224020306]⟩,⟨2,0x285037a,0x1101001011021,[.raw 2 0x177dd7d 8 0x135020136022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12446.length) := [(0xbcc34,0,0),(0x179dc2,0,1),(0x179bdb,0,2),(0x179e3f,0,3),(0x17975c,0,4),(0x179acb,0,5),(0x1796d6,0,6),(0x17a0ec,0,7),(0x179b02,0,8),(0x17a2c4,0,9),(0x1798f8,0,10),(0x17972e,0,11),(0x179ff4,0,12),(0xbcd84,1,1),(0x179a49,1,2),(0x179ac5,1,3),(0x179bc6,1,4),(0x179a42,1,5),(0x179c26,1,6),(0x179884,1,7),(0x179a11,1,8),(0x1797e0,1,9),(0x179e72,1,10),(0x17a0c8,1,11),(0x179a9a,1,12),(0xbcc7a,2,2),(0x1797d2,2,3),(0x179f89,2,4),(0x179bda,2,5),(0x17a207,2,6),(0x17983f,2,7),(0x179bd4,2,8),(0x179896,2,9),(0x179bbd,2,10),(0x179cc5,2,11),(0x179589,2,12),(0xbcd7c,3,3),(0x179bd3,3,4),(0x179a1d,3,5),(0x179c91,3,6),(0x663a089,3,7),(0x179a37,3,8),(0x179b8c,3,9),(0x179e25,3,10),(0x179def,3,11),(0x179a93,3,12),(0x27f92dd7,3,46),(0x1a894c0f,3,55),(0xbcc2a,4,4),(0x179d88,4,5),(0x17996c,4,6),(0x179c46,4,7),(0x179d7c,4,8),(0x179db1,4,9),(0x179826,4,10),(0x179790,4,11),(0x179bcc,4,12),(0xbce11,5,5),(0x179d65,5,6),(0x179a82,5,7),(0x179c12,5,8),(0x1799c5,5,9),(0x179a00,5,10),(0x179972,5,11),(0x179983,5,12),(0xbcb1c,6,6),(0x179d04,6,7),(0x179d48,6,8),(0x179bec,6,9),(0x1795b8,6,10),(0x17953a,6,11),(0x179f26,6,12),(0xbcc34,7,7),(0x179a8a,7,8),(0x17973f,7,9),(0x17a06a,7,10),(0x179fce,7,11),(0x179912,7,12),(0x145ea2ec,7,35),(0x33064e38,7,57),(0x1d6f728b,7,58),(0xbcdfe,8,8),(0x1799a5,8,9),(0x179a27,8,10),(0x17997d,8,11),(0x1799bf,8,12),(0xbc9ae,9,9),(0x17a1b8,9,10),(0x17a15e,9,11),(0x179a15,9,12),(0xbcc95,10,10),(0x1798dc,10,11),(0x17a17e,10,12),(0xbcdc8,11,11),(0x17a266,11,12),(0x3c80837,11,46),(0x23b3cc0,11,56),(0xbcbee,12,12),(0xfb063cdb,12,35),(0xb770ef0,14,35),(0x34a5a1d,14,59),(0x68b6de7,23,35),(0x2b795c6,23,59),(0xf07c94b,24,35),(0x51294803,24,36),(0x624ef9,24,58),(0x1c675347,24,59),(0x2db4dd,25,51),(0x113ac0d,25,53),(0x3767209,25,56),(0x3c39ebf,25,59),(0x7f95f08,26,35),(0x238b6ffe,31,34),(0x36ae86,32,36),(0x1607bed,34,40),(0xbfcf323,34,44),(0xdf80ae0,34,58),(0x5cce434,35,38),(0x46b4eb,35,40),(0x214a4850,35,43),(0x2c0b8029,35,48),(0x6e30710f,35,49),(0x23efc1d9,35,57),(0xa7c8de48,36,44),(0x981a1180,36,45),(0x9d8594fa,36,51),(0x77f4e10a,36,52),(0x25af38c5,36,55),(0x26350f69,36,58),(0x15e5a8,40,51),(0x9904f9,40,58),(0xa3053f1,43,45),(0x5ac9eaf,44,50),(0xc29b5dc,44,54),(0x2e4e188d,44,56),(0x11b6c0d4,44,59),(0x2ce897c5,45,46),(0x12dd28df,45,54),(0x6eb29a52,45,56),(0x181f1ca2,46,48),(0x900df5d,46,53),(0x24d2f005,46,56),(0x1470ae58,47,55),(0x3c8486a0,48,54),(0x3d3c2118,48,55),(0x45801fc,50,50),(0x57048bd1,50,59),(0xc0a2f5,52,54),(0x78504b7,52,55),(0x3ac2802e,52,59),(0x12164bb6,53,59),(0x24b5d757,54,56),(0x372582e6,55,56),(0x271d4529,56,56),(0x23c5a205,57,57),(0x1b2b03e4,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5a7af,![22,-32,-6,5,7,7,-1,11,7,0,2,-40,-4]),(0x3a545d4,![4,2,-2,-4,0,-1,-1,1,-1,3,-2,1,1]),(0x73e57,![40,-22,-31,-14,24,-6,37,-31,-6,-40,38,40,-35]),(0xcedc8,![10,-4,-14,-8,40,-15,-1,17,-16,-6,-15,-24,23]),(0x3d644c1,![1,3,0,-4,0,0,-2,-2,0,1,-1,1,1]),(0xcfb6c,![18,-14,25,10,-2,4,-31,-13,2,-40,5,0,18]),(86997,![33,12,-38,22,-20,-27,-27,19,-26,22,40,40,31]),(0x3937d,![4,-40,24,-18,-31,16,1,-11,13,13,4,-5,-6]),(0xa8e14,![14,39,-32,-38,-18,11,-13,2,19,40,-4,10,-24]),(0x29423a3,![2,-1,-2,-2,2,-1,2,-2,-2,3,-2,-4,3])]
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
theorem conclusion : AffineWireTree.Solves t12446 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12446

namespace W113Vega13.C00.N12448
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12448.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1cd33,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,81922,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x22642,0x1001010102110,[.raw 2 0x1f777d7 6 0x13802013a02]⟩,⟨2,60313,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02013802]⟩,⟨2,7498,0x110211000110,[.raw 2 0x35f5fd7 10 0x13c012c012b06012f02]⟩,⟨2,89787,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,35430,0x1100100111200,[.raw 2 0x17df57f 10 0x132020b04013b020904]⟩,⟨2,0x2fe8b,0x110210001110,[.raw 2 0x35f7f57 10 0x13c02012f012c012b06]⟩,⟨2,12370,0x120110001110,[.raw 2 0x37d7f57 25 0x13c020f3b0f37053305320a2f0a2e1423041d021904121415]⟩,⟨2,64795,0x110101010021,[.raw 2 0x35dddfd 8 0x133022404013802]⟩,⟨2,11036,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,5932,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,32320,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x23045,0x1010010001211,[.raw 2 0x1df7f75 8 0x13902012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12448.length) := [(13900,0,0),(26940,0,1),(28034,0,2),(28225,0,3),(27466,0,4),(27502,0,5),(27423,0,6),(27067,0,7),(27484,0,8),(25940,0,9),(26898,0,10),(27810,0,11),(27804,0,12),(0x6c57d7,0,35),(14274,1,1),(27440,1,2),(26439,1,3),(27904,1,4),(27270,1,5),(26981,1,6),(26771,1,7),(27256,1,8),(27576,1,9),(27030,1,10),(28236,1,11),(27322,1,12),(13785,2,2),(27393,2,3),(27402,2,4),(27195,2,5),(27338,2,6),(27253,2,7),(27216,2,8),(26910,2,9),(27108,2,10),(27422,2,11),(27866,2,12),(14027,3,3),(26819,3,4),(27281,3,5),(27749,3,6),(27936,3,7),(27290,3,8),(27103,3,9),(27585,3,10),(26507,3,11),(27759,3,12),(0x12399e,3,46),(0x1e120b,3,55),(13745,4,4),(27215,4,5),(27205,4,6),(27217,4,7),(27203,4,8),(27522,4,9),(27212,4,10),(27526,4,11),(27526,4,12),(13648,5,5),(27455,5,6),(27598,5,7),(27328,5,8),(27685,5,9),(27567,5,10),(27075,5,11),(27346,5,12),(13755,6,6),(27565,6,7),(27426,6,8),(27291,6,9),(27512,6,10),(27106,6,11),(27289,6,12),(13830,7,7),(27579,7,8),(27415,7,9),(27691,7,10),(27073,7,11),(27035,7,12),(0xd19fb,7,34),(0x6d112,7,50),(13653,8,8),(27709,8,9),(27532,8,10),(27032,8,11),(27388,8,12),(14210,9,9),(27896,9,10),(27548,9,11),(26340,9,12),(45165,9,46),(13879,10,10),(27030,10,11),(26936,10,12),(13772,11,11),(27834,11,12),(0x1a8036,11,29),(0xe6a82,11,35),(93390,11,39),(0x1be3fb,11,46),(0x153df5,11,50),(0x13c1fe,11,56),(0x33e542,11,57),(0x102a8d,11,59),(13934,12,12),(90670,13,56),(0xc3afa,14,35),(9806,18,35),(32569,18,55),(66968,23,60),(0xa7d0a,24,35),(0x13a40c,24,36),(0x19c5e,24,46),(0x1fa1d,24,50),(51577,24,60),(0x2ed1d,25,34),(0x39e6e,25,51),(0x825ca,25,56),(0x54cef,25,60),(5491,26,35),(0x31bb6,27,60),(637,28,35),(84179,29,44),(0x3287c,29,45),(0x508c6,29,55),(66239,30,60),(0x1a02dc,34,36),(24027,34,40),(0x13bb2f,34,44),(0x431b5,34,59),(0x82976,34,60),(10419,35,40),(0x99272,35,45),(0x25f4e,35,52),(0x13556e,35,55),(0x6444a,35,58),(0x361606,36,51),(0x1108b2,36,55),(0x2b93f9,36,58),(0x38e9ee,36,59),(49653,36,60),(52819,39,44),(19526,39,51),(28677,39,55),(1729,39,58),(19270,40,51),(62164,40,58),(0xa912c,43,59),(0x95c38,44,46),(0xb336a,44,50),(0x1f5af,44,58),(0x9be62,45,59),(0x602da,46,49),(0x86a9a,46,52),(0x5aba4,46,56),(0xb47d2,47,55),(0x58f2a,48,55),(0x102628,48,60),(0x380c5,49,60),(0x35e43,52,55),(0x14ad96,55,56),(0x1bc08d,56,60),(0x1b945,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(78362,![1,0,1,-1,-4,1,2,-3,1,1,0,1,0]),(46989,![1,4,1,-3,2,-1,-2,-3,-1,-2,-3,3,2]),(335,![10,40,14,-28,17,-9,-16,-25,-9,-16,-25,31,20]),(1433,![35,-22,16,27,-6,-3,6,1,-3,-40,-11,-6,24]),(1216,![40,11,-12,-30,-16,-19,3,17,-19,28,3,-33,22])]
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
theorem conclusion : AffineWireTree.Solves t12448 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12448

namespace W113Vega13.C00.N12449
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12449
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12449.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x7d249d5,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x85e0baa,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x45a9f81,0x110112001110,[.raw 2 0x35d7f57 12 0x13a01380136020b08013c02]⟩,⟨2,0x12abc30,0x110112000110,[.raw 2 0x35d7fd7 12 0x136020b04013c013a013806]⟩,⟨2,0xf337e2,0x1020110101100,[.raw 2 0x1fd775f 12 0x13a01380137022408013302]⟩,⟨2,0x4540270,0x1001010102110,[.raw 2 0x1f777d7 6 0x13802013a02]⟩,⟨2,0x57be81e,0x1001010101120,[.raw 2 0x1f7775f 8 0x138020133022404]⟩,⟨2,0x12c0829,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12f020136020b04]⟩,⟨2,0x33e3503,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x18a4e10,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x6370ba6,0x110101010021,[.raw 2 0x35dddfd 8 0x133022404013802]⟩,⟨2,0x47bd3b9,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1da6241,0x1001002110001,[.raw 2 0x1f7f5fd 12 0x13c02013a01380136020b08]⟩,⟨2,0x1611923,0x1101001011021,[.raw 2 0x177dd7d 8 0x135020136022204]⟩,⟨2,0x2a8ceb3,0x10110201110,[.raw 2 0x3dd7f57 14 0x13a01380136022208013c020b04]⟩,⟨2,0xeca81a,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x11d954c,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x28c0447,0x1010010001211,[.raw 2 0x1df7f75 8 0x13902012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12449.length) := [(0xe8735,0,0),(0x1d09d3,0,1),(0x1d104e,0,2),(0x1d10ae,0,3),(0x1d1312,0,4),(0x1d10ed,0,5),(0x1d1344,0,6),(0x1d1092,0,7),(0x1d1283,0,8),(0x1d10c3,0,9),(0x1d0bcd,0,10),(0x1d09c4,0,11),(0x1d1153,0,12),(0xe874d,1,1),(0x1d1145,1,2),(0x1d14f1,1,3),(0x1d1541,1,4),(0x1d11c9,1,5),(0x1d1279,1,6),(0x1d0939,1,7),(0x1d1305,1,8),(0x1d0eb0,1,9),(0x1d0a46,1,10),(0x1d1283,1,11),(0x1d10bc,1,12),(0xe883e,2,2),(0x1d0ce7,2,3),(0x1d0dc8,2,4),(0x1d107d,2,5),(0x1d0f40,2,6),(0x1d0c0e,2,7),(0x1d0e69,2,8),(0x1d1213,2,9),(0x1d100b,2,10),(0x1d17e8,2,11),(0x1d13e7,2,12),(0xe849c,3,3),(0x1d0f53,3,4),(0x1d0e7f,3,5),(0x1d0efc,3,6),(0x5d39b01,3,7),(0x1d0f4d,3,8),(0x1d1574,3,9),(0x1d128f,3,10),(0x1d0e98,3,11),(0x1d0dfc,3,12),(0x84cb293,3,24),(0x47f363f7,3,46),(0x3ea14c00,3,55),(0x472c8b4d,3,56),(0xe8a7a,4,4),(0x1d0c80,4,5),(0x1d0f6a,4,6),(0x1d10fc,4,7),(0x1d0da8,4,8),(0x1d0faf,4,9),(0x1d0ea1,4,10),(0x1d0bae,4,11),(0x1d0ff9,4,12),(0xe87f3,5,5),(0x1d0f3d,5,6),(0x1d12d7,5,7),(0x1d0f66,5,8),(0x1d106d,5,9),(0x1d1431,5,10),(0x1d115b,5,11),(0x1d0dec,5,12),(0xe86fe,6,6),(0x1d10d8,6,7),(0x1d0e4b,6,8),(0x1d0ffd,6,9),(0x1d112f,6,10),(0x1d107a,6,11),(0x1d1163,6,12),(0xe87d3,7,7),(0x1d117f,7,8),(0x1d1423,7,9),(0x1d0ed1,7,10),(0x1d0e08,7,11),(0x1d136b,7,12),(0x43b40f9,7,57),(0x2f36fee9,7,58),(0xe86ec,8,8),(0x1d11bb,8,9),(0x1d13bd,8,10),(0x1d126f,8,11),(0x1d0fc4,8,12),(0xe856d,9,9),(0x1d1266,9,10),(0x1d0b9b,9,11),(0x1d0bf0,9,12),(0xe87d0,10,10),(0x1d110f,10,11),(0x1d1010,10,12),(0xe8bcf,11,11),(0x1d0ca1,11,12),(0x3fa41385,11,46),(0x5a204c5,11,50),(0x1b3f5e1a,11,52),(0x130a5381,11,53),(0xa35155ba,11,56),(0x7f310724,11,58),(0xe86ff,12,12),(0xaaa36b3f,12,35),(0x13ee702e,14,35),(0xdf78364,16,56),(0xfa17663,18,35),(0x54fb83e,24,34),(0x237bd18f,24,35),(0x7101dd10,24,36),(0xa73b6ea,24,46),(0x11deb03d,24,56),(0x8720dad,25,51),(0x3095bfe,25,55),(0x1dfe058,31,55),(0xafc12a,34,39),(0x3e73aff,34,40),(0x9b76ebfe,34,44),(0x1b037df7,34,54),(0x2cdb4f0a,34,55),(0x94baf3c3,34,56),(0x59455a73,35,43),(0x1570d555,35,46),(0x22973e1a,35,47),(0x96839fe,35,50),(0x2325d119,35,53),(0x12838018,35,57),(0xb13cf37,35,60),(0x1f246881,36,44),(0xc8592a08,36,51),(0x6bcae393,36,55),(0x12baa2906,36,58),(0x160d9975,36,59),(0x8c3ea1,39,44),(0x4ba8bbb,39,59),(0x1e6560,40,48),(0x38ba072,40,51),(0x1ffa907,40,56),(0x7db4e,40,59),(0x6f38ff9,45,46),(0x133fed7e,45,57),(0x38a9a5c,46,51),(0x752b2b1,46,53),(0x5cbf7bb,46,56),(0x9a67c9,48,56),(0x133497c0,53,55),(0x9cc0ada,55,57),(0xdac2587,55,58),(0xb88aefc,56,56),(0xf1803be,56,57),(0x9a2fd50,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xc19c4,![1,-1,1,0,-4,1,1,-2,1,1,0,0,0]),(0x2c60e,![33,-12,25,-5,2,-9,-5,-13,-18,-35,-20,13,40]),(0xe7aaf,![9,23,-19,-40,2,-2,-17,-10,-5,29,-4,13,17]),(0x84545,![39,-40,-33,10,-7,4,1,26,-12,25,13,-33,21]),(0xe71c5,![25,8,-9,9,40,-15,-15,6,-15,-19,-18,-17,21]),(0x2884956,![0,2,4,0,-1,0,0,-3,0,-4,-2,3,1]),(0x10e5c5,![0,22,-4,-40,1,-17,29,-12,-17,29,-23,2,13]),(0x131197,![25,40,9,-21,-22,-19,-15,30,-19,-15,33,1,-21]),(0x1a9d06,![14,-5,19,24,5,2,-13,-6,1,-40,-7,4,10]),(0x477bc,![40,-17,-29,12,-7,1,-9,-1,-24,19,10,9,35]),(0x98d7d,![6,11,-17,6,40,-13,3,-5,-3,2,-24,-34,4]),(0x13386f,![25,40,11,-27,-12,-23,0,10,-25,-15,10,-5,-3])]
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
theorem conclusion : AffineWireTree.Solves t12449 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12449

namespace W113Vega13.C00.N12451
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12451
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12451.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x24566,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x232c6,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x29bc2,0x1001010100120,[.raw 2 0x1f777df 19 0x13a020139013501330230012e02240223020f]⟩,⟨2,34999,0x1010010201111,[.raw 2 0x1df7f55 12 0x1310130012e022308013902]⟩,⟨2,72862,0x1020110101100,[.raw 2 0x1fd775f 10 0x1370224020306013302]⟩,⟨2,75287,0x110101010021,[.raw 2 0x35dddfd 8 0x133022404013802]⟩,⟨2,11163,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12f020136020b04]⟩,⟨2,38094,0x110211000110,[.raw 2 0x35f5fd7 8 0x136020b04012f02]⟩,⟨2,6323,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,83349,0x1001102111000,[.raw 2 0x1f5f57f 19 0x239013801340132012f012e012b020f012d02]⟩,⟨2,16538,0x101101210001,[.raw 2 0x375ddfd 16 0x139012f012d06013a0130012e022308]⟩,⟨2,82575,0x110012000111,[.raw 2 0x35f7fd5 19 0x12d020239013801340132012f012e012b020f]⟩,⟨2,0x19895,0x2101001011011,[.raw 2 0x377dd75 8 0x135020137022404]⟩,⟨2,1953,0x121001010011,[.raw 2 0x377ddf5 10 0x1330201370224020306]⟩,⟨2,8405,0x1101001011021,[.raw 2 0x177dd7d 8 0x135020136022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12451.length) := [(1915,0,0),(3991,0,1),(4314,0,2),(4312,0,3),(4209,0,4),(4700,0,5),(4543,0,6),(3381,0,7),(4343,0,8),(3994,0,9),(3508,0,10),(4247,0,11),(4317,0,12),(1614,1,1),(3513,1,2),(4169,1,3),(4962,1,4),(4835,1,5),(4666,1,6),(3780,1,7),(4304,1,8),(4297,1,9),(3349,1,10),(3334,1,11),(4698,1,12),(1666,2,2),(4054,2,3),(4259,2,4),(4117,2,5),(4177,2,6),(4231,2,7),(4321,2,8),(4845,2,9),(4676,2,10),(3183,2,11),(4395,2,12),(2164,3,3),(3971,3,4),(3683,3,5),(3659,3,6),(4409,3,7),(4147,3,8),(4487,3,9),(4848,3,10),(4105,3,11),(4387,3,12),(0x4714e,3,45),(0x1f797c,3,46),(1112,4,4),(4196,4,5),(4530,4,6),(3700,4,7),(4464,4,8),(4494,4,9),(5333,4,10),(4296,4,11),(3352,4,12),(1777,5,5),(3969,5,6),(4954,5,7),(3822,5,8),(4154,5,9),(4472,5,10),(4691,5,11),(3762,5,12),(2130,6,6),(4592,6,7),(3804,6,8),(3969,6,9),(3743,6,10),(4630,6,11),(3920,6,12),(1331,7,7),(4722,7,8),(4472,7,9),(3791,7,10),(3920,7,11),(4446,7,12),(1970,8,8),(4030,8,9),(4219,8,10),(4312,8,11),(4140,8,12),(1725,9,9),(3750,9,10),(4917,9,11),(4126,9,12),(1620,10,10),(4035,10,11),(4919,10,12),(1311,11,11),(4600,11,12),(0x2c5704,11,35),(0x4477fe,11,36),(0x813fc,11,50),(0x1e15d,11,52),(1994,12,12),(0xed5fc,14,35),(0x1b49a,16,35),(0x64360,18,35),(92004,22,58),(47832,24,34),(0xbfd97,24,35),(0x160e87,24,36),(5477,24,40),(93988,24,46),(6339,25,40),(2694,26,40),(72639,29,58),(0x3102c,31,34),(33124,31,35),(35891,31,57),(49817,34,40),(0x77ff9,34,44),(0x13a1aa,34,48),(0xbfb10,34,50),(0x172058,34,52),(0xff676,34,55),(0x86573,34,57),(0xa6bb7,34,58),(0xf43a4,35,36),(66699,35,40),(0x16a0bf,35,46),(0x1e9d44,35,47),(0x11e4b1,35,50),(48813,35,53),(0x3f6cc4,35,58),(0xd33bf,36,44),(0x3cbf7,36,45),(0x21d408,36,48),(0x29c349,36,51),(0x1a0ceb,36,52),(0xbb007,36,55),(0xcd7d2,36,57),(10874,39,58),(7770,40,47),(7404,40,48),(24538,40,50),(47901,40,51),(59292,43,58),(0xbb1a1,45,52),(0x26915,46,47),(28363,46,50),(0x21def,46,52),(0x1a224,46,53),(0x3cd8f,47,58),(0x6204c,48,55),(0x5a53f,48,57),(0x102d04,50,50),(25865,50,56),(0x30d0c,50,58),(0xb2c41,52,58),(0x5c33d,55,56),(0x1cf7a,55,58),(31228,56,58),(0x78f3d,57,57),(49669,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(48,![12,-1,3,3,40,-16,-16,33,-16,-16,-16,16,11]),(48189,![2,-1,1,0,3,-2,-2,0,-2,-2,0,0,4]),(1044,![10,-23,-29,-2,7,1,2,14,1,21,13,-40,8]),(804,![14,19,-22,-40,11,-6,12,-16,-6,22,-17,13,-1]),(32799,![1,-2,-3,4,3,-1,4,-2,-1,-1,1,3,-1]),(10063,![2,2,-1,2,2,-2,-1,2,-2,-1,-2,3,4]),(334,![19,15,-7,22,20,-17,-12,15,-20,-13,-20,32,40]),(25790,![1,-1,-4,1,3,-1,0,3,1,3,0,-2,-2]),(319,![21,34,2,-12,-32,-27,-9,29,-9,2,40,17,-24]),(353,![13,24,-15,-40,7,6,25,-13,-7,8,-29,15,-12])]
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
theorem conclusion : AffineWireTree.Solves t12451 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12451

namespace W113Vega13.C00.N12453
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12453
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12453.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x30997,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x1d9cf,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x1ad62,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,15664,0x120101011001,[.raw 2 0x37ddd7d 27 0x13a020f3819370a3614330a320531052b0a22021d021906102817]⟩,⟨2,55320,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02013802]⟩,⟨2,31319,0x110211000110,[.raw 2 0x35f5fd7 8 0x136020b04012f02]⟩,⟨2,8508,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12f020136020b04]⟩,⟨2,58763,0x1020110101100,[.raw 2 0x1fd775f 10 0x1370224020306013302]⟩,⟨2,21606,0x110012000111,[.raw 2 0x35f7fd5 35 0x12d02019b3b01a53905370a3501fa323c2f462e552b03271a1902180612161102b11b]⟩,⟨2,85714,0x1001102111000,[.raw 2 0x1f5f57f 35 0x19b3b01a53905370a3501fa323c2f462e552b03271a1902180612161102b11b012d02]⟩,⟨2,88530,0x1001010101120,[.raw 2 0x1f7775f 8 0x138020133022404]⟩,⟨2,22328,0x1001010102110,[.raw 2 0x1f777d7 6 0x13802013a02]⟩,⟨2,47256,0x1010010201111,[.raw 2 0x1df7f55 10 0x1340222020c06013902]⟩,⟨2,65583,0x101101210000,[.raw 2 0x375ddff 10 0x1390201340222020c06]⟩,⟨2,17307,0x110101010021,[.raw 2 0x35dddfd 8 0x133022404013802]⟩,⟨2,11652,0x1012010001111,[.raw 2 0x1df7f55 10 0x1370135013006013902]⟩,⟨2,20782,0x110012001111,[.raw 2 0x35f7f55 12 0x12d02030401390132012b06]⟩,⟨2,19389,0x2101001011011,[.raw 2 0x377dd75 8 0x135020137022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12453.length) := [(4663,0,0),(10899,0,1),(10649,0,2),(11374,0,3),(10299,0,4),(10830,0,5),(11068,0,6),(11323,0,7),(11234,0,8),(10993,0,9),(11326,0,10),(11606,0,11),(10960,0,12),(5345,1,1),(11026,1,2),(10929,1,3),(10790,1,4),(10836,1,5),(11018,1,6),(10656,1,7),(11113,1,8),(10722,1,9),(10839,1,10),(10747,1,11),(10667,1,12),(5611,2,2),(10903,2,3),(10086,2,4),(11131,2,5),(11082,2,6),(10222,2,7),(10984,2,8),(11010,2,9),(10873,2,10),(11059,2,11),(10617,2,12),(5306,3,3),(10929,3,4),(10992,3,5),(10774,3,6),(10675,3,7),(10582,3,8),(10937,3,9),(10676,3,10),(10760,3,11),(10932,3,12),(0x330205,3,35),(0xb10d0,3,50),(6017,4,4),(10382,4,5),(10368,4,6),(12530,4,7),(10605,4,8),(10680,4,9),(11133,4,10),(11091,4,11),(11507,4,12),(5492,5,5),(11053,5,6),(10413,5,7),(11084,5,8),(10882,5,9),(10870,5,10),(10780,5,11),(10645,5,12),(5525,6,6),(10224,6,7),(10814,6,8),(11047,6,9),(10794,6,10),(10914,6,11),(10650,6,12),(6082,7,7),(10435,7,8),(10541,7,9),(10783,7,10),(10525,7,11),(11397,7,12),(0x5be636,7,34),(0x2a655,7,43),(0xb3560,7,46),(0x1eb03,7,50),(0xd86b6,7,53),(0x1ceadf,7,59),(5283,8,8),(11118,8,9),(10701,8,10),(10879,8,11),(10884,8,12),(0x1195cb,8,34),(5389,9,9),(10856,9,10),(10656,9,11),(10654,9,12),(5346,10,10),(10658,10,11),(10872,10,12),(5190,11,11),(10640,11,12),(0x5f8816,11,35),(0x19db30,11,46),(5526,12,12),(0xaff19,12,34),(30044,13,59),(0x22460,14,35),(0x1e2c5,15,59),(29486,20,59),(37495,23,34),(0x5e9e3,24,34),(0x148b9f,24,36),(74098,25,25),(0x3b945,25,34),(97216,25,46),(84537,25,53),(654,27,59),(0x57443,29,35),(0x5ed4c,29,59),(0x1235ab,32,36),(0x3b110,32,56),(0x3b0cf2,34,36),(0x44016,34,43),(0xd07a9,34,48),(0x38733,34,53),(0x662d9,34,54),(0xc0410,34,56),(26486,35,39),(0x23a62f,35,47),(0xfed43,35,48),(0x1f55ca,35,53),(0x40293e,35,55),(0xe7d86,35,58),(0x322360,36,45),(0x124777,36,48),(0x3b3c5d,36,51),(40025,36,54),(0x49f2d,36,55),(0xa61aa,36,57),(0xb9fc3,36,58),(0x5d6fe,37,59),(11943,38,59),(27389,39,45),(7443,39,57),(951,40,46),(67781,40,50),(25359,40,59),(10455,42,45),(12746,45,57),(0x67cf2,46,53),(0x2401e,46,56),(23062,46,59),(0x44aae,48,56),(0x112f70,50,50),(0x175f80,50,56),(88389,53,53),(0x95ce2,54,56),(19878,54,57),(0x2051a,54,59),(0x2fb24,55,59),(0xb592c,56,56),(0xfc122,57,57),(0x2204f,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(428,![1,5,20,1,-40,13,15,-40,8,8,-2,2,-16]),(7,![40,-3,5,-13,15,1,-4,-14,-8,-2,-13,-19,-3]),(506,![1,30,-9,-26,-7,18,-16,-3,-40,32,-6,29,21])]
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
theorem conclusion : AffineWireTree.Solves t12453 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12453

namespace W113Vega13.C00.N12456
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12456
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12456.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x5145949c106427a15a8,0x1001010121100,[.raw 2 0x1f7775f 8 0x13c020133022404]⟩,⟨2,0x33790342f20c693eafc8,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013a02]⟩,⟨2,0x7854c559f0765926f0f4,0x1001010102110,[.raw 2 0x1f777d7 6 0x13802013a02]⟩,⟨2,0x14cd9a0b1159e52cf272,0x1001010101120,[.raw 2 0x1f7775f 8 0x138020133022404]⟩,⟨2,0x3dbc7bfa9e05e8a0cb32,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013d0133012b06]⟩,⟨2,0x25e052debd4d0f3bfe86,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x622aa55a0b7c96a8c660,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x29251ac9e451d3540220,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02013802]⟩,⟨2,0x6e2b82f0c217fc777a2c,0x110101010021,[.raw 2 0x35dddfd 8 0x133022404013802]⟩,⟨2,0xb5adfc04785ed0d9bc2,0x110210001111,[.raw 2 0x35f7f55 14 0x13d013301300601390132012b06]⟩,⟨2,0x131b9d3059dd87858570,0x1000110121100,[.raw 2 0x1fd775f 8 0x13c022404013302]⟩,⟨2,0x8f2850e25a917410c20c,0x1020110101100,[.raw 2 0x1fd775f 19 0x13d013701360134012f012e0222020f013302]⟩,⟨2,0x30bdd0f5f92e608b504,0x1010010201111,[.raw 2 0x1df7f55 29 0x53d05350f340f32052e0a2d0a2b14240a2328220816020d2319013902]⟩,⟨2,0x14d8762608fb58cdb00,0x1012010001111,[.raw 2 0x1df7f55 10 0x1370135013006013902]⟩,⟨2,0x1232e8315946dbbb030e,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013c02]⟩,⟨2,0x1387c4a5a20313b362e2,0x2101001011011,[.raw 2 0x377dd75 8 0x135020137022404]⟩,⟨2,0x29eaa64cdc8957acd600,0x1001200111001,[.raw 2 0x1f7f57d 10 0x12f02013d0136013306]⟩,⟨2,0x2058e7f16e2c9d7544ee,0x1001102111000,[.raw 2 0x1f5f57f 19 0x239013801340132012f012e012b020f012d02]⟩,⟨2,0x299649ea83592b092176,0x110012000111,[.raw 2 0x35f7fd5 19 0x12d020239013801340132012f012e012b020f]⟩,⟨2,0xb8f4a1409e35396ca64,0x110012001111,[.raw 2 0x35f7f55 14 0x13a0138012d0601390132012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12456.length) := [(0x7963d6771f85d193069c,13,53),(0x8af825a520423bd16ffa,13,61),(0x34814c2f7fffcdadc5108,14,35),(0x8598a544fe2fed6cab78,14,36),(0x9db787eb17653baea2ec,14,61),(0x3ae833ff3ee8cb48d926,15,52),(0x4c216922b6cf62c83a98,15,61),(0x83a01b5e8d128827af22,16,52),(0x286cd1dbc4db093ae530,16,56),(0x109e50f9fbc4582770d8,16,61),(0x1597dff20dd91872ed580,17,36),(0xec3440a0e7e9cf8932,17,61),(0x168532fc33e586df658fc,18,35),(0x3ad41c89c576614b05da,18,46),(0x84b808afa50f0a1bf7e8,18,50),(0x66688fe95fde7d641c8a,18,55),(0x219701925aea10730054,19,61),(0x1757436781f8efe937ba,21,52),(0x3db0bdb07644c59cde2,21,61),(0xf8d64def3a252bb93c54,22,35),(0x91244a877d4ba763f388,22,61),(0xe053d3d9eaf91b85cb40,23,35),(0x114fd3065eb8218fcd56c,24,34),(0x313261cfe220cb82cb9f4,24,35),(0x1e8502fce682e1af9453c,24,36),(0xd9325b827f7bda41d48,25,25),(0xba304ee37bbf94ac75be,25,58),(0x1a1cb9c2bd8c89c9b900a,25,60),(0x4898d682c74072a99138,26,36),(0x162a75699bab53e57e00,26,46),(0x143c8aa9baf65b25c5a92,26,61),(0x6ffcd0ed608b5ee24f8,27,36),(0x8af0a653f549dd1a4978,29,48),(0xb37c3cf44bb97ac1f698,29,54),(0x160fdb48bf98e0eccbaec,29,57),(0x2f75dcf4ac405c46cb42,30,48),(0x1a82ab330481a9d68ff8,31,54),(0x1af40dbd2b3baa69812f0,32,36),(0x54c0cba3f6431b9531be,32,46),(0xa2890b77a9ace58c4868,32,50),(0x6813ba4d0c6a88836b70,32,52),(0x1b7fbd311861c9f705b12,32,61),(0x61ed2535d373daaf44e,34,39),(0x266a1c4a306bd0e3ca5a,35,40),(0x39436746e99965ce66fa,35,42),(0x2371e8ed54f822419586e,35,50),(0x261a561f31f678f672e,36,38),(0x3563f5b6734927cb6b130,36,44),(0x1ff52db19ec9601f6b4,38,58),(0x51f9372dc248721007c,38,61),(0x23eb23e6d4c882f1679a,39,55),(0x2e1b9fdb9ea478a35fdb,39,56),(0x16bc39d0697911ce16df,39,57),(0x108f769e715111aba5d,40,47),(0x784d001fd0a870b1edf,40,50),(0x17cc714a071f98ccd19,40,57),(0x3d4c727fdd8fb9efa207,40,58),(0x41894b26290c0c9073b,41,48),(0x6dea0bb8b800310640e,42,52),(0x114fa0770764c6d3e7f03,43,49),(0xc9cc961e77c5f614ceed,43,55),(0x12d215959ac1bef633c4c,45,45),(0xe1f92b1d524bac36cee6,45,52),(0xb65bbccdc09cd3d7163a,46,52),(0x957dd754db0bec899370,46,53),(0x1661fd5e4ed8e546ad512,47,55),(0x1535843a47d1276c6d11d,48,57),(0xaa3e13a7d24dcf63854c,50,50),(0x6ee73e8493430319e87e,52,54),(0x12764763ec6c6978e9b15,53,53),(0x10db1706b75d03f194da5,54,58),(0x201a00b127702c680a29a,57,57)]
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
theorem conclusion : AffineWireTree.Solves t12456 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12456

namespace W113Vega13.C00.N12457
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12457.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x6f449a6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0xa16ce43,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x52e5f0c,0x1001010102110,[.raw 2 0x1f777d7 6 0x13802013a02]⟩,⟨2,0x2df0b7e,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12f020136020b04]⟩,⟨2,0x301cdce,0x110101012001,[.raw 2 0x35dddfd 6 0x13a02013802]⟩,⟨2,0x489800a,0x110101010021,[.raw 2 0x35dddfd 8 0x133022404013802]⟩,⟨2,0x2701fdf,0x101101210000,[.raw 2 0x375ddff 12 0x1390201340131012e022208]⟩,⟨2,0x2fab6d6,0x1001102111000,[.raw 2 0x1f5f57f 19 0x239013801340132012f012e012b020f012d02]⟩,⟨2,0xa85b43,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x4f255f7,0x1020110101100,[.raw 2 0x1fd775f 12 0x13a01380137022408013302]⟩,⟨2,0x25e7dfa,0x110211000110,[.raw 2 0x35f5fd7 8 0x136020b04012f02]⟩,⟨2,0x33cf034,0x1010010201111,[.raw 2 0x1df7f55 12 0x1340131012e022208013902]⟩,⟨2,0x8a77b0,0x1101001011021,[.raw 2 0x177dd7d 8 0x135020136022204]⟩,⟨2,0x483b876,0x2101001011011,[.raw 2 0x377dd75 8 0x135020137022404]⟩,⟨2,0x547d372,0x110012000111,[.raw 2 0x35f7fd5 19 0x12d020239013801340132012f012e012b020f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12457.length) := [(0x5d2e0,0,0),(0xba852,0,1),(0xbab23,0,2),(0xbaf93,0,3),(0xbab4d,0,4),(0xbaea0,0,5),(0xbac96,0,6),(0xbab39,0,7),(0xbad6c,0,8),(0xbaa5d,0,9),(0xba8d6,0,10),(0xbaad8,0,11),(0xba994,0,12),(0x5d238,1,1),(0xba88d,1,2),(0xbacb9,1,3),(0xbafa7,1,4),(0xbacb6,1,5),(0xbae9e,1,6),(0xba6c3,1,7),(0xbac9e,1,8),(0xbacc5,1,9),(0xba77c,1,10),(0xbaa18,1,11),(0xbacdc,1,12),(0x5d45b,2,2),(0xbab16,2,3),(0xbad50,2,4),(0xbab20,2,5),(0xbab91,2,6),(0xbaafe,2,7),(0xbaca3,2,8),(0xbacfb,2,9),(0xbabf3,2,10),(0xbabf3,2,11),(0xba6d1,2,12),(0x5d5f8,3,3),(0xbad24,3,4),(0xba911,3,5),(0xba6d1,3,6),(0xba906,3,7),(0xbaa1c,3,8),(0xba8a5,3,9),(0xbabf9,3,10),(0xbaf41,3,11),(0xbac4d,3,12),(0x24891dd2,3,46),(0x54f0003,3,50),(0x3c856e94,3,59),(0x5d3d3,4,4),(0xbaa35,4,5),(0xba9e3,4,6),(0xbae62,4,7),(0xba9cc,4,8),(0xba93b,4,9),(0xbabe5,4,10),(0xbab03,4,11),(0xbaa2b,4,12),(0x5d445,5,5),(0xbaa4a,5,6),(0xbaa8c,5,7),(0xba9b1,5,8),(0xba987,5,9),(0xbad6a,5,10),(0xbabed,5,11),(0xbac46,5,12),(0x5d485,6,6),(0xbabb7,6,7),(0xba8b5,6,8),(0xbad4c,6,9),(0xba8da,6,10),(0xba8d0,6,11),(0xbaf1c,6,12),(0x5d25e,7,7),(0xbaac0,7,8),(0xbaaa6,7,9),(0xba9ff,7,10),(0xbac1f,7,11),(0xbaed3,7,12),(0x1c754342,7,58),(0x5d454,8,8),(0xbaa55,8,9),(0xbabeb,8,10),(0xbaa3c,8,11),(0xbae7c,8,12),(0x5d450,9,9),(0xbabc0,9,10),(0xbac88,9,11),(0xbaacf,9,12),(0x5d56a,10,10),(0xba95e,10,11),(0xbaba6,10,12),(0x5d3a0,11,11),(0xbad98,11,12),(0x1657d073,11,35),(0x207724f,11,50),(0x5d1a6,12,12),(0x276a45cb,12,35),(0x2a7cd90d,14,35),(0x797ec4a,18,46),(0x158d68b7,24,35),(0x202e969,24,46),(0x6b769ad,25,57),(0x68cf46c,25,58),(0x1cd985fa,31,34),(0x69f5abd,31,46),(0x525edd,31,61),(0xf4e0093,32,36),(0xbb1fe1,34,39),(0x3fcf3ca,34,40),(0x8c91a175,34,50),(0x4ee6eb27,34,52),(0x2774a9a8,34,55),(0x55a502b9,34,56),(0x46a2f6e1,34,57),(0x61a4d67,34,58),(0x5ab5046,35,40),(0x3f76c93f,35,43),(0x9f22d7a,35,46),(0x3b3111da,35,47),(0x4e81b61a,35,48),(0x62565850,35,53),(0x3ff2f09b,35,55),(0x30e05917,35,56),(0x764fe09e,35,59),(0x4191b24e,36,44),(0x41b5b93c,36,45),(0x941b1e9b,36,48),(0x2964704f,36,50),(0x8323813b,36,51),(0x9c261c3,36,55),(0x4a6cbb99,36,58),(0x12cbe1cf,36,59),(0x80a0083c,36,60),(0x1d942c7b,36,61),(0x9269e8,40,46),(0x111cc58,40,50),(0x3bf4aa,40,58),(0x1b9eb43,40,61),(0x43b21c5,43,52),(0x11bfcba6,43,56),(0x7d42ce1,43,57),(0x25b1b338,45,56),(0x843594f,46,52),(0x33a0e75e,46,56),(0x65a433b,46,57),(0x3c2fcbcc,48,55),(0x3361208,50,58),(0x114d2483,50,59),(0x51832a8,54,57),(0x11ed763b,55,56),(0x146de52e,56,59),(0x2fa54793,56,61),(0x12e8f995,57,57),(0x1192dd7,57,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5c0c2,![7,25,40,-21,-5,-17,-13,-30,-19,-27,-6,32,26]),(0x6a4d32b,![4,3,-2,-4,-1,-1,-2,2,-1,2,1,-1,0]),(0x56e54,![38,31,-22,-40,-7,-11,-22,18,-7,24,10,-12,0]),(0x1826e0,![13,-30,-8,2,22,-7,-7,-23,-14,15,-4,-21,40]),(0xb86b3,![28,-7,-24,17,34,-14,-13,29,-15,-10,-14,6,40]),(0x1dfe6,![6,-24,-20,-7,-3,2,-3,20,3,22,25,-40,-9]),(0x43ba9,![4,-19,11,40,-3,12,-28,-2,12,-24,24,7,-12]),(0x117365,![17,40,8,5,-33,-24,4,34,-23,-11,28,3,-8]),(0x1cabd1,![34,-21,-35,-19,22,-32,40,-24,14,-19,34,38,-34]),(0x44485,![19,-8,-40,31,21,1,1,13,1,4,-11,-10,21]),(0x27871,![7,13,-33,-40,-21,14,14,16,14,20,5,-20,-6]),(0x2671c,![16,7,20,14,-25,-11,-11,20,-11,-8,18,-40,14])]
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
theorem conclusion : AffineWireTree.Solves t12457 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12457

namespace W113Vega13.C00.N12458
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12458
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12458.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0xe46d23d792a16fa73ad386,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x3d0b9aae18dc5b195037c62,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x8690ae6a259fee2928f93a,0x2100100111100,[.raw 2 0x37df55f 10 0x13b013a013806012b02]⟩,⟨2,0x380763015bc136ea11ee8ac,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x2e73d238e019d62a0c3c24,0x110101000021,[.raw 2 0x35ddffd 8 0x13c020138020404]⟩,⟨2,0x3e51fc4618464f3f784b18,0x110101011002,[.raw 2 0x35ddd7f 6 0x13a02013102]⟩,⟨2,0x6d7fc7e8af840f32be88c8,0x110101010021,[.raw 2 0x35dddfd 8 0x133022404013802]⟩,⟨2,0xf42b72dfb702b038d007ea,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12b02013b013a013806]⟩,⟨2,0x17e353414eb5b79257c1b58,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0xf0d953832c4423b2ca6c40,0x110101210001,[.raw 2 0x35dddfd 35 0x1873c643b01c33a6e373230322d3c2c0129012801aa221e20281c4a1902c01b013802]⟩,⟨2,0x240ce2240af4f9ea048034e,0x1001010101120,[.raw 2 0x1f7775f 8 0x138020133022404]⟩,⟨2,0x195927ef51cb946a66a57e2,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013a02]⟩,⟨2,0x21f64f96ab1afe0f8484a8e,0x110211000110,[.raw 2 0x35f5fd7 8 0x136020b04012f02]⟩,⟨2,0x37e2e0e17442e5506d05b04,0x120101000011,[.raw 2 0x37ddff5 21 0x13c02053705340a33052e0a2306180216020f0f11]⟩,⟨2,0x1a100f28fb1e3a1f931472c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x3a2d34b00014c6d27edc46,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x40933c78dfdd740fcacc94,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x136861ab11fd392bfaf05e,0x2000110111100,[.raw 2 0x3fd755f 12 0x132020704013c0137013506]⟩,⟨2,0x37ad474564d59b7bfc1b2,0x1001012100110,[.raw 2 0x1f777d7 10 0x138012c012b06013a02]⟩,⟨2,0x70e2a848e8ad8773f9d17c,0x1012010001111,[.raw 2 0x1df7f55 10 0x1370135013006013902]⟩,⟨2,0x13d5190aea30ec878b73af6,0x1100100110200,[.raw 2 0x17df5ff 8 0x13b020134020904]⟩,⟨2,0xa0f131bf1f97c03de84d8c,0x101101210000,[.raw 2 0x375ddff 32 0x13902053c373b0f38143514340f3250300a2e2d2b0128019623081604105a1b]⟩,⟨2,0xc2c24348fa1b9e35d39424,0x1010012000111,[.raw 2 0x1df7fd5 14 0x13b0134012b06013a0139013806]⟩,⟨2,0x43c569567cbd78370f9882,0x10011001211,[.raw 2 0x3df5f75 8 0x13402013b020904]⟩,⟨2,0x2d7ea1b73c3f3d1d3caf6ba,0x121001010011,[.raw 2 0x377ddf5 12 0x13302013a01380137022408]⟩,⟨2,0x6ec2f2a41a1f337c20f4a2,0x1101001011021,[.raw 2 0x177dd7d 8 0x135020136022204]⟩,⟨2,0x2d77d7bad1f76ea60017a,0x10101200100,[.raw 2 0x3dddfdf 18 0x13c01390137013401320a01350222020706]⟩,⟨2,0xb0965b09eaa8dfb38c6522,0x10102100100,[.raw 2 0x3ddf7df 16 0x13c01390137013401320a0135020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12458.length) := [(0x23bc461afbdc0277a818b10,13,13),(0x128917376fd3e579d900878,13,35),(0x1a6ea9fbb0fa039f9e94550,13,45),(0xb848faa968e7947113ec4a,13,52),(0x2467f553e975002fc4b50c2,13,53),(0x538102290313962813898e,14,53),(0x4be90eb5dad3d47bca2b300,14,55),(0x201daa9a9ba5199e5e126b8,15,15),(0xf8305a091448c962884608,15,24),(0x3c21a8063ceb1c2d25826d4,15,59),(0x365d7f49a5b185c1c0040ea,16,45),(0xaedf7ff7f9f20b49908b10,17,35),(0x4ff01f608a15201f353c518,17,60),(0x9cc45d21b43644838fd81f4,18,35),(0x1962a5d9bd68ed8cc0a5724,18,59),(0x3f7799233cc0ecba2eabb6c,19,35),(0x6cea2609f826889df5750e6,22,45),(0x5497dff4e10d912328dc4d8,22,52),(0x974dba4d556c5f4e4f5f63a,22,56),(0x651255fc3841614aeebbe30,23,55),(0xb848faa968e7947113ec4a,23,57),(0x46fe242cd374ff8f4e87184,24,24),(0x22dbbefcd98058be7048b5c,24,30),(0x6f31bd323de9c2c2712bcc,24,40),(0x1e56c7f890663f8c13eda0c,24,55),(0xdeed117e05c73b328478864,24,57),(0x25c79760e193d25fbed74a,25,40),(0x857e5623e574fa77eae0206,25,51),(0x2ce2ff49d30e698aae8ac,26,40),(0x77881a0d4d3557942aef6e,26,46),(0x16d0e1f853330acf23344fa,27,55),(0x10e6507f562acbe39ab4d610,27,60),(0x227071852992b81008de466,28,46),(0x349a2eed4f03417e2ba758,29,52),(0xae1aac16d668aab23d79404,29,57),(0x24251c68a11fece9e5cc11e,30,48),(0x13aefd87921d9314607fe0,31,32),(0x15b1cc3de659519f236cf5a,31,45),(0x420bd610c57dfbf70fc7b3a,32,53),(0x2995bd4d45ce12b995194a8,33,35),(0x696970250fb71da15830c3c,33,45),(0x1a76b26944ed999a58edd44,33,60),(0x972e62d1274a0f2b2eb738,35,39),(0xfe2382bbeb5fc279f6900e,35,40),(0x37a023fefa7357c57cba2e6,35,42),(0x1c29c7e06ed4a7300a06dca,38,56),(0x2c02f151c279ec66fc69af7,38,60),(0x3b879b72787416bddca82a,39,50),(0x5f7381e757ef412cea2e4b,39,51),(0xf1d8ea95996c2866edce4a,39,52),(0xdc2f7e7ce44c9013ee03a,39,55),(0x8a7a6d45423bff266aec75,39,57),(0x310b0c8ec4a006bcb92c8e,40,48),(0x9518e5592e0d27f4374a6c,40,50),(0x1723d77cb25448b4d3772b1,40,51),(0xdde67af7d2e79f744cbc3c,40,52),(0x4d522c59b64fbe2e042b95,40,55),(0x1881f2676eefa0255895b67,40,58),(0x9194e5d21ea1ff728f41a5,41,52),(0x52f7e82e757a1fce031e59,42,52),(0x321b5447d240ad9bfb5357,42,55),(0x20944ac5bce331f670e56c,42,56),(0xd876fe9aae9bf98b7fce0e9,53,53),(0x149f89415f518a63569fdbc,57,57)]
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
theorem conclusion : AffineWireTree.Solves t12458 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12458

namespace W113Vega13.C00.N12460
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12460
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12460.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,58840,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x1ed0d,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,26321,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,51090,0x110101020001,[.raw 2 0x35ddffd 27 0x138020a39053705360a35053305321423021a021906180a011417]⟩,⟨2,0x1cbf7,0x120101010001,[.raw 2 0x37dddfd 25 0x138020a390a370a35053405330532052b1e23021808141e15]⟩,⟨2,30305,0x120101011001,[.raw 2 0x37ddd7d 10 0x1380203040137020104]⟩,⟨2,0x2ca2d,0x110210001110,[.raw 2 0x35f7f57 10 0x13902012f012c012b06]⟩,⟨2,0x1eea1,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,26751,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013802]⟩,⟨2,25906,0x1021010101110,[.raw 2 0x1f77757 25 0xa390a370a35053405330532052b1e23021808141e15013802]⟩,⟨2,76517,0x1101001011021,[.raw 2 0x177dd7d 8 0x135020136022204]⟩,⟨2,83126,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,67718,0x1020010101110,[.raw 2 0x1ff7757 14 0x1390132012b0223080138020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12460.length) := [(1544,0,0),(2995,0,1),(3573,0,2),(3090,0,3),(3693,0,4),(2498,0,5),(3516,0,6),(2735,0,7),(4201,0,8),(2080,0,9),(3248,0,10),(3330,0,11),(3320,0,12),(1727,1,1),(3382,1,2),(3325,1,3),(4152,1,4),(3408,1,5),(2029,1,6),(3576,1,7),(2935,1,8),(2235,1,9),(2839,1,10),(3033,1,11),(4199,1,12),(1640,2,2),(2603,2,3),(2576,2,4),(3666,2,5),(2897,2,6),(3538,2,7),(2151,2,8),(4191,2,9),(3441,2,10),(3613,2,11),(4021,2,12),(1762,3,3),(3515,3,4),(4016,3,5),(2874,3,6),(3413,3,7),(2859,3,8),(4164,3,9),(2978,3,10),(0xe9cf8,3,11),(3114,3,12),(13394,3,25),(42367,3,40),(0x1f8249,3,55),(2451,4,4),(1641,4,5),(3063,4,6),(3118,4,7),(3518,4,8),(2241,4,9),(2761,4,10),(3253,4,11),(3641,4,12),(1823,5,5),(2676,5,6),(4284,5,7),(3707,5,8),(4382,5,9),(3895,5,10),(3416,5,11),(2240,5,12),(2529,6,6),(2159,6,7),(4693,6,8),(3586,6,9),(3596,6,10),(3594,6,11),(2166,6,12),(2125,7,7),(2541,7,8),(3079,7,9),(3221,7,10),(2579,7,11),(3303,7,12),(0xcc7bf,7,50),(1226,8,8),(4663,8,9),(3010,8,10),(3151,8,11),(2773,8,12),(1478,9,9),(3380,9,10),(2976,9,11),(1974,9,12),(1749,10,10),(3054,10,11),(3092,10,12),(1737,11,11),(3730,11,12),(0x17baba,11,29),(0x43ced2,11,35),(0x3819c6,11,50),(0x34cdf9,11,52),(0xa23f2,11,53),(0x270e40,11,57),(2438,12,12),(0xf1fa2,14,35),(5023,14,57),(0x12d323,18,35),(38129,18,51),(38134,18,57),(0x337aa,24,34),(0x20aee,24,35),(32157,24,43),(2923,24,46),(33506,24,47),(0x64859,24,50),(66609,24,57),(9818,25,50),(54766,25,53),(0x5bccf,25,57),(30155,26,46),(0x2c737,29,44),(0x18fc6,34,44),(0xb2865,34,53),(0x21bc16,34,55),(0x4b7d12,35,36),(29823,35,39),(0x119cab,35,49),(0x6a3de,35,50),(0x54d13,35,55),(0x1b16d5,36,51),(0xd0cd9,36,52),(0x25ca2,36,53),(0x133d49,36,55),(0x286f11,36,57),(19403,39,50),(6615,39,51),(37425,39,55),(45499,39,57),(19059,40,50),(9351,40,51),(5737,40,52),(7943,40,53),(40561,43,44),(49645,43,45),(0x5c591,43,52),(0x8fdd4,43,55),(11325,43,57),(0x8689b,44,46),(0xa0667,44,47),(52669,44,50),(0x4bda8,45,52),(0xa03c9,46,47),(0x4c59a,46,52),(0x8eb81,46,53),(0x5434d,46,56),(0x2607a,49,57),(0xbb205,53,55),(52563,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(146,![14,20,10,-9,10,-22,-18,1,-24,-24,0,8,40]),(806,![28,0,-4,-40,-27,-19,24,28,-24,11,34,-11,-17]),(188,![22,-14,-21,-15,34,-23,40,-36,12,-12,-10,2,-1]),(1131,![26,0,-1,40,20,-7,-18,13,-26,-24,-3,-10,16]),(962,![23,29,-18,-14,-16,-28,-4,23,-28,40,15,14,6]),(93490,![0,2,4,-2,-3,0,1,-1,-2,0,-1,2,2]),(209,![1,-18,-40,16,27,5,-15,15,16,3,10,-15,-24]),(28,![3,40,1,7,30,-16,-23,20,-23,-25,-18,-17,15]),(881,![27,-8,-27,-25,23,22,24,-20,-40,18,-14,-7,15]),(13628,![2,-3,3,1,-3,-1,0,-2,-3,-1,4,4,4]),(1026,![4,40,24,4,1,-11,0,5,-27,-21,-14,-10,15]),(1894,![2,4,9,-40,-19,-3,10,5,0,5,10,-7,-8]),(745,![17,25,-28,-18,19,-40,7,-17,4,30,-13,34,14])]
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
theorem conclusion : AffineWireTree.Solves t12460 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12460

namespace W113Vega13.C00.N12463
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12463
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12463.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xb54cab0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x5f21a62,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x13b53c2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xb4f9f6,0x110112001110,[.raw 2 0x35d7f57 10 0x136020b020306013902]⟩,⟨2,0x3031225,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013a02]⟩,⟨2,0x344a50b,0x110110201110,[.raw 2 0x35d7f57 12 0x1360222020b020308013902]⟩,⟨2,0x278a499,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0xb3df6,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13b01390136020308012d02]⟩,⟨2,0x6abe11c,0x120101010001,[.raw 2 0x37dddfd 10 0x1380201370203020106]⟩,⟨2,0xd0e179,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12f020136020b04]⟩,⟨2,0x2d914a3,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013802]⟩,⟨2,0x3356bbe,0x1001010121110,[.raw 2 0x1f77757 8 0x13a020104013802]⟩,⟨2,0x28830a,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x1390201360222020b020308]⟩,⟨2,0x26b85ec,0x1101001210001,[.raw 2 0x177ddfd 12 0x139020b0401360222020306]⟩,⟨2,0x412d558,0x1101001011021,[.raw 2 0x177dd7d 8 0x135020136022204]⟩,⟨2,0x3d05f4a,0x1001002110001,[.raw 2 0x1f7f5fd 10 0x139020136020b020306]⟩,⟨2,0x6f9a56,0x2101001011011,[.raw 2 0x377dd75 8 0x135020137022404]⟩,⟨2,0x6fdf48,0x1021010101110,[.raw 2 0x1f77757 10 0x1370203020106013802]⟩,⟨2,0x6b6034d,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013b01390136020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12463.length) := [(0xe2dde,0,0),(0x1c591d,0,1),(0x1c4f75,0,2),(0x1c56fc,0,3),(0x1c5c00,0,4),(0x1c5e55,0,5),(0x1c5ea7,0,6),(0x1c5e1e,0,7),(0x1c5cf5,0,8),(0x1c6454,0,9),(0x1c5fa1,0,10),(0x1c5208,0,11),(0x1c5640,0,12),(0xe2fdb,1,1),(0x1c5b98,1,2),(0x1c5b45,1,3),(0x1c5645,1,4),(0x1c5c08,1,5),(0x1c58d6,1,6),(0x1c5cd5,1,7),(0x1c5c02,1,8),(0x1c5f01,1,9),(0x1c5cee,1,10),(0x1c5f8f,1,11),(0x1c59d5,1,12),(0xe302d,2,2),(0x1c5f7f,2,3),(0x1c5509,2,4),(0x1c603f,2,5),(0x1c6004,2,6),(0x1c5b53,2,7),(0x1c6159,2,8),(0x1c5ab7,2,9),(0x1c5c0e,2,10),(0x1c57a1,2,11),(0x1c5637,2,12),(0xe2f43,3,3),(0x1c58c2,3,4),(0x1c5d3b,3,5),(0x1c5977,3,6),(0x1c5d3a,3,7),(0x1c5cf1,3,8),(0x1c5a32,3,9),(0x1c5aeb,3,10),(0x1c5836,3,11),(0x1c5bbe,3,12),(0x6558b276,3,46),(0xb33a0,3,55),(0x10316824,3,58),(0xe2f76,4,4),(0x1c5c1f,4,5),(0x1c5f7f,4,6),(0x1c5c1a,4,7),(0x1c5afd,4,8),(0x1c5e1e,4,9),(0x1c5c89,4,10),(0x1c5242,4,11),(0x1c5b34,4,12),(0x113d3d27,4,59),(0xe2c71,5,5),(0x1c572e,5,6),(0x1c5974,5,7),(0x1c595d,5,8),(0x1c5599,5,9),(0x1c59d6,5,10),(0x1c617d,5,11),(0x1c5f16,5,12),(0xe2d44,6,6),(0x1c59ad,6,7),(0x1c55ed,6,8),(0x1c5744,6,9),(0x1c5728,6,10),(0x1c5c89,6,11),(0x1c6365,6,12),(0xe2d79,7,7),(0x1c5ad6,7,8),(0x1c59f8,7,9),(0x1c5a5d,7,10),(0x1c5da6,7,11),(0x1c5bf6,7,12),(0x40fd95a8,7,34),(0x28a1b0b0,7,48),(0xe2c89,8,8),(0x1c564e,8,9),(0x1c5a20,8,10),(0x1c5fb5,8,11),(0x1c604e,8,12),(0xe2ddc,9,9),(0x1c57fb,9,10),(0x1c6304,9,11),(0x1c6078,9,12),(0xe2dba,10,10),(0x1c619d,10,11),(0x1c5b47,10,12),(0xe2e8a,11,11),(0x1c539a,11,12),(0x1701a2a2,11,50),(0xc6afe128,11,52),(0xe2960,12,12),(0x1e36ccf7,14,35),(0x38bb671,24,35),(0x50bd053,25,52),(0x100f143a,26,59),(0x63367,32,59),(0x3209fcfb,34,36),(0x4b46b2f,34,39),(0x3930d6c2,34,54),(0x525b44aa,34,59),(0x24ebe04,35,40),(0x280e11d2,35,47),(0x2a71b970,35,48),(0x8a46a84d,35,49),(0x146435c1,35,50),(0xb2b0fe7b,35,53),(0x5a5ca01a,35,55),(0x72233adc,35,56),(0x81608dee,35,58),(0xbc457e1,35,59),(0xa7938be,36,48),(0xe601e55a,36,51),(0xb1c94d,36,56),(0xdd674988,36,58),(0x473217,39,44),(0x30939,39,51),(0x79b94a,39,55),(0x494b6a,39,56),(0xd50eb2,43,44),(0x4a1bead7,43,51),(0x343a341,43,58),(0xca9d72,44,54),(0x22a10dc9,45,48),(0x15f27c0b,45,52),(0x2dfa78a,46,47),(0x5db9f12,46,52),(0xda3211,46,56),(0x115642c,46,57),(0x198f15c,48,54),(0x6806db0,48,55),(0x1fdd3c6a,49,55),(0x5de721,50,55),(0x87382c8,50,58),(0xc3d53ff,50,59),(0x4ed137ea,51,59),(0x1a445625,52,55),(0x224f4929,53,58),(0x5522479,55,55),(0x789944b1,56,59),(0x11205e95,57,59),(0x488a4377,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x66065,![11,-3,5,4,0,-13,-14,-9,-16,-22,10,7,40]),(0x190dc,![13,-18,-37,10,31,-1,1,19,-1,-12,9,-40,1]),(0x38237,![25,-1,-23,3,20,-14,30,-30,6,-24,3,40,-24]),(0x38b9fa,![3,1,4,1,2,-3,-3,-1,-3,-3,-3,4,4]),(0x3465a,![34,6,40,6,17,-26,-34,-6,-26,-31,-27,35,39]),(0x1abf32,![34,-24,-24,-5,32,-7,0,-1,-7,-2,-3,-40,9]),(0xa975f,![12,-5,-16,-5,-16,-18,-4,12,-18,40,18,16,18]),(0x1e90b7,![14,3,-24,-32,18,-2,20,-28,-2,-11,7,40,-20]),(0x320af6c,![0,4,3,0,-2,-2,-3,0,-2,2,-1,1,4]),(0x1cdff,![24,17,-40,-13,-9,3,-20,6,3,23,26,29,-22]),(0xef25a,![15,-4,-19,-24,22,-16,23,8,-16,40,-29,-22,10]),(0x25fac31,![4,1,-1,3,3,-2,-2,1,-2,-4,-1,0,3]),(0x10a504,![13,17,-17,-6,-7,-13,-4,12,-14,40,-4,3,12]),(0x3d9f9,![17,-19,-38,-20,23,-9,40,-22,-6,-3,11,11,-10])]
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
theorem conclusion : AffineWireTree.Solves t12463 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12463

namespace W113Vega13.C00.N12466
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12466
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12466.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,78950,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13202013c013a012d06]⟩,⟨2,12009,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,65556,0x110201000110,[.raw 2 0x35fdfd7 8 0x13d02012f020704]⟩,⟨2,83747,0x110102000110,[.raw 2 0x35dffd7 10 0x13d0201390207020306]⟩,⟨2,60207,0x110101000210,[.raw 2 0x35ddff7 10 0x13d02013a012f012d06]⟩,⟨2,67457,0x110102001110,[.raw 2 0x35dff57 10 0x13d0203040139020704]⟩,⟨2,13880,0x111211000011,[.raw 2 0x3575ff5 8 0x13c020704013202]⟩,⟨2,15795,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013d02]⟩,⟨2,34223,0x1001010111201,[.raw 2 0x1f7757d 10 0x13a012f012d06013d02]⟩,⟨2,32380,0x110112000110,[.raw 2 0x35d7fd7 10 0x13d0207040139020304]⟩,⟨2,322,0x110112001110,[.raw 2 0x35d7f57 10 0x136020b020306013902]⟩,⟨2,18555,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,34657,0x110101020001,[.raw 2 0x35ddffd 8 0x13802013a020104]⟩,⟨2,37491,0x120101010001,[.raw 2 0x37dddfd 10 0x1380201370203020106]⟩,⟨2,30541,0x1100100111200,[.raw 2 0x17df57f 12 0x132020b04013c013b013a06]⟩,⟨2,87839,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,75140,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13c013a013206012d02]⟩,⟨2,0x19512,0x1020110101100,[.raw 2 0x1fd775f 10 0x1370224020306013302]⟩,⟨2,17923,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12f02013d020704]⟩,⟨2,59629,0x2101001011011,[.raw 2 0x377dd75 8 0x135020137022404]⟩,⟨2,27700,0x1021010101110,[.raw 2 0x1f77757 10 0x1370203020106013802]⟩,⟨2,42302,0x1001010121110,[.raw 2 0x1f77757 8 0x13a020104013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12466.length) := [(10980,0,0),(20803,0,1),(20250,0,2),(21251,0,3),(21670,0,4),(21029,0,5),(21520,0,6),(21091,0,7),(21649,0,8),(20813,0,9),(21789,0,10),(20063,0,11),(20504,0,12),(10823,1,1),(20934,1,2),(21793,1,3),(21428,1,4),(21588,1,5),(21979,1,6),(21279,1,7),(20358,1,8),(20711,1,9),(21026,1,10),(21610,1,11),(21198,1,12),(10931,2,2),(20864,2,3),(21389,2,4),(21460,2,5),(20963,2,6),(20817,2,7),(21495,2,8),(22142,2,9),(20036,2,10),(21947,2,11),(21809,2,12),(0x151479,3,3),(21155,3,4),(21648,3,5),(21866,3,6),(21489,3,7),(20102,3,8),(20625,3,9),(21297,3,10),(0x1abe68,3,11),(21123,3,12),(0x9a3c2b,3,36),(4055,3,40),(0x202325,3,46),(10096,4,4),(20830,4,5),(20797,4,6),(21896,4,7),(21407,4,8),(21415,4,9),(22182,4,10),(21003,4,11),(20804,4,12),(10680,5,5),(21321,5,6),(21656,5,7),(20424,5,8),(20941,5,9),(21324,5,10),(21764,5,11),(21557,5,12),(10837,6,6),(21816,6,7),(20025,6,8),(20268,6,9),(21933,6,10),(21403,6,11),(21061,6,12),(10412,7,7),(20669,7,8),(20571,7,9),(20777,7,10),(21310,7,11),(21232,7,12),(0x35197,7,35),(36505,7,53),(0xe7c9b,7,60),(11414,8,8),(22068,8,9),(21044,8,10),(20433,8,11),(21482,8,12),(10875,9,9),(20411,9,10),(21377,9,11),(21931,9,12),(10654,10,10),(20334,10,11),(20742,10,12),(11227,11,11),(21759,11,12),(0x7e40f8,11,34),(0x13c4d9,11,35),(0x2db0a5,11,36),(0xce9a2,11,46),(0x5ee33,11,50),(0x2f9915,11,52),(0x1de685,11,53),(0x1f59cb,11,61),(10519,12,12),(0xbcefd,16,35),(61479,16,45),(0x54d97,16,59),(31139,18,24),(0x5d0f4,18,34),(0xe746f,24,34),(19938,24,46),(27895,24,47),(0x27bb3,24,55),(0x19134,25,60),(6177,29,40),(0x298b5,34,35),(15826,34,40),(78121,34,44),(0x1e37f7,34,45),(0x15b15c,34,50),(0xf8f7d,34,56),(0xd3582,34,57),(0x35c100,34,58),(35547,35,39),(39774,35,40),(0x35e3b3,35,43),(0x115fa4,35,60),(0x20f4f2,36,55),(0x5b701,36,56),(6127,39,44),(26987,39,55),(4393,39,58),(478,40,44),(42361,40,56),(0x1d692,43,59),(0x27fdc,44,46),(0x3d4a2,44,60),(0x56639,45,48),(0x8f291,45,53),(0x39693,46,58),(0x52b93,47,58),(0xc4e29,48,55),(0x267c0,49,55),(0x657c5,53,53),(0xdf061,53,55),(0x20aab,53,58),(52813,55,60),(0x21be3,56,56),(0x2a82d,56,60),(0x84beb,60,60),(0x76877,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(705,![19,3,11,-2,9,-19,-20,-6,-15,-26,3,2,40]),(106,![9,21,-24,24,1,12,31,14,-40,-33,18,0,-13]),(2025,![4,-12,-30,-5,4,-6,10,32,-18,40,-5,-7,33]),(1916,![9,13,14,0,-40,-11,-17,26,0,9,30,5,-5]),(234,![15,22,-2,-40,-1,7,1,-9,-15,7,-8,3,-9]),(565,![34,-14,-26,-10,10,-16,-4,-5,24,-7,24,-40,-17])]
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
theorem conclusion : AffineWireTree.Solves t12466 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12466

namespace W113Vega13.C00.N12467
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12467
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12467.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,59988,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13202013c013a012d06]⟩,⟨2,30396,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,19592,0x1000200111100,[.raw 2 0x1fff55f 8 0x13202013c020704]⟩,⟨2,59499,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,27194,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13c013a013206012d02]⟩,⟨2,0x227c2,0x1001010111002,[.raw 2 0x1f7757f 10 0x13d02013c0132012d06]⟩,⟨2,67074,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,13821,0x111211000011,[.raw 2 0x3575ff5 8 0x13c020704013202]⟩,⟨2,57076,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,75021,0x110101000112,[.raw 2 0x35ddfd7 10 0x13c0132012d06013d02]⟩,⟨2,1977,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,55645,0x1001010211001,[.raw 2 0x1f77d7d 14 0x13d02013c013601320223020b0a]⟩,⟨2,10334,0x110121000110,[.raw 2 0x35ddfd7 8 0x136020b04013d02]⟩,⟨2,25246,0x10110201110,[.raw 2 0x3dd7f57 12 0x13602220203060139020b04]⟩,⟨2,6045,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013802]⟩,⟨2,97506,0x120101010001,[.raw 2 0x37dddfd 10 0x1380201370203020106]⟩,⟨2,0x1e1fe,0x1020110101100,[.raw 2 0x1fd775f 10 0x1370224020306013302]⟩,⟨2,31804,0x1001020111001,[.raw 2 0x1f7f57d 8 0x13d020136020b04]⟩,⟨2,38990,0x1101001011021,[.raw 2 0x177dd7d 8 0x135020136022204]⟩,⟨2,43136,0x1001002110001,[.raw 2 0x1f7f5fd 10 0x139020136020b020306]⟩,⟨2,10376,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x1390201360222020b020308]⟩,⟨2,4641,0x1101001210001,[.raw 2 0x177ddfd 12 0x139020b0401360222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12467.length) := [(12652,0,0),(25991,0,1),(23875,0,2),(24292,0,3),(23822,0,4),(23830,0,5),(24407,0,6),(25302,0,7),(24769,0,8),(25019,0,9),(23667,0,10),(22981,0,11),(23034,0,12),(12274,1,1),(24366,1,2),(23815,1,3),(22949,1,4),(22890,1,5),(24194,1,6),(25737,1,7),(24511,1,8),(25420,1,9),(24852,1,10),(22550,1,11),(24099,1,12),(12109,2,2),(24402,2,3),(24457,2,4),(24760,2,5),(24612,2,6),(24367,2,7),(24619,2,8),(24602,2,9),(23754,2,10),(24132,2,11),(23825,2,12),(12213,3,3),(24260,3,4),(24160,3,5),(24276,3,6),(24530,3,7),(24331,3,8),(24375,3,9),(24488,3,10),(23996,3,11),(24562,3,12),(0xa705e,3,16),(0x10cd01,3,25),(0x24ddc9,3,34),(16290,3,39),(0x25d7be,3,46),(0x7f28f,3,54),(12256,4,4),(24514,4,5),(24439,4,6),(24100,4,7),(24195,4,8),(24415,4,9),(24611,4,10),(24623,4,11),(24904,4,12),(12231,5,5),(24099,5,6),(23631,5,7),(23704,5,8),(23808,5,9),(25202,5,10),(25410,5,11),(25699,5,12),(11999,6,6),(23863,6,7),(24001,6,8),(23705,6,9),(24824,6,10),(24994,6,11),(25015,6,12),(12314,7,7),(24214,7,8),(23935,7,9),(24381,7,10),(23829,7,11),(24228,7,12),(12159,8,8),(23818,8,9),(24769,8,10),(24407,8,11),(24686,8,12),(11699,9,9),(24738,9,10),(24830,9,11),(24915,9,12),(11690,10,10),(24250,10,11),(23119,10,12),(12636,11,11),(24283,11,12),(0xd7a3a,11,34),(0x42531e,11,35),(0xc898a,11,50),(0x17611e,11,59),(0x191119,11,60),(11694,12,12),(0x22c8a,12,53),(45174,13,53),(0x214f2,13,60),(0x47dcf,16,35),(0x1fc9b,18,51),(0xd53e4,24,35),(0x6ceae,24,50),(0x3f244,24,57),(0xb9a63,24,60),(0xb95b8,25,35),(19060,25,53),(82723,25,55),(0x2785f,25,60),(17162,29,60),(0xbece9,34,36),(0xb18c1,34,44),(19781,34,50),(0x509f9,34,53),(75657,34,61),(23410,35,39),(0x197a6c,35,43),(0x145f9f,35,46),(0xecc8b,35,61),(0x84a0a,36,53),(0x205ff6,36,55),(21168,39,55),(6016,39,58),(49143,43,59),(0x2e754,44,46),(0x115dde,44,50),(0xda71e,44,60),(0x5dbbb,45,53),(0x59a69,45,59),(0x7c18b,45,60),(46460,46,58),(0x67736,49,53),(0xe3716,49,55),(0x6e30a,50,53),(0xfd843,51,60),(0x58b9a,53,53),(0xa80ec,53,56),(0x1ad1b,53,59),(0x43b9e,53,61),(0x15264a,54,60),(61369,55,57),(0x6a78f,55,59),(0x5a3c8,55,60),(0x464ac,55,61),(0x411dd,56,56),(0x6a75f,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(636,![22,-6,18,-3,-6,-28,-21,-9,-17,-25,34,14,40]),(645,![3,-9,-40,23,11,9,-7,20,-11,-14,33,-1,-15]),(58,![3,-40,1,-12,-17,-8,8,16,4,26,12,-17,5]),(0x225b4,![2,-1,-3,-2,4,-1,1,-3,0,1,-1,-2,0]),(8172,![4,4,0,0,-2,-3,-1,2,1,1,0,-3,-1]),(246,![37,40,-2,0,-18,-27,-8,24,5,7,-1,-34,-15]),(353,![16,12,-12,-35,-18,5,11,-7,-9,16,18,40,-22]),(101,![0,11,-5,-1,-2,23,-5,6,-40,19,-7,-9,22])]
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
theorem conclusion : AffineWireTree.Solves t12467 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12467

namespace W113Vega13.C00.N12469
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12469
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12469.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x23daf,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,59754,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x1f8b8,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013802]⟩,⟨2,17547,0x1001010121110,[.raw 2 0x1f77757 8 0x13a020104013802]⟩,⟨2,44262,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,21341,0x1021010101110,[.raw 2 0x1f77757 10 0x1370203020106013802]⟩,⟨2,0x198ff,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013a02]⟩,⟨2,0x1ac87,0x110112001110,[.raw 2 0x35d7f57 10 0x136020b020306013902]⟩,⟨2,43258,0x1101200111001,[.raw 2 0x177f57d 8 0x12f020b04013602]⟩,⟨2,0x1b282,0x1101001011021,[.raw 2 0x177dd7d 8 0x135020136022204]⟩,⟨2,47758,0x110101020001,[.raw 2 0x35ddffd 8 0x13802013a020104]⟩,⟨2,6113,0x2101001011011,[.raw 2 0x377dd75 8 0x135020137022404]⟩,⟨2,36074,0x10110201110,[.raw 2 0x3dd7f57 12 0x13602220203060139020b04]⟩,⟨2,33605,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,88579,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13d02012c0209020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12469.length) := [(3098,0,0),(5044,0,1),(3565,0,2),(3985,0,3),(4621,0,4),(4133,0,5),(4348,0,6),(5406,0,7),(3051,0,8),(5823,0,9),(4444,0,10),(3720,0,11),(5298,0,12),(2684,1,1),(4203,1,2),(3891,1,3),(4129,1,4),(4940,1,5),(4117,1,6),(4432,1,7),(3971,1,8),(5673,1,9),(4282,1,10),(4534,1,11),(5142,1,12),(2719,2,2),(4936,2,3),(4700,2,4),(4363,2,5),(4883,2,6),(4343,2,7),(5011,2,8),(3340,2,9),(4363,2,10),(4599,2,11),(4291,2,12),(3004,3,3),(5392,3,4),(3822,3,5),(4600,3,6),(4635,3,7),(5141,3,8),(2756,3,9),(4981,3,10),(0x9c17e9,3,11),(3793,3,12),(0x12f6aa,3,36),(81794,3,39),(40338,3,40),(0x6529c,3,46),(67923,3,47),(0x6032d7,3,60),(0x1f0c93,3,61),(2545,4,4),(3752,4,5),(4624,4,6),(4925,4,7),(4563,4,8),(3336,4,9),(4891,4,10),(4545,4,11),(4207,4,12),(2890,5,5),(4085,5,6),(3651,5,7),(5124,5,8),(5811,5,9),(4386,5,10),(5140,5,11),(4561,5,12),(2575,6,6),(4923,6,7),(4474,6,8),(3916,6,9),(4485,6,10),(3911,6,11),(4469,6,12),(2788,7,7),(3532,7,8),(4411,7,9),(4510,7,10),(3486,7,11),(4758,7,12),(0x26cb0,7,35),(3016,8,8),(3672,8,9),(4799,8,10),(5738,8,11),(3752,8,12),(3821,9,9),(4157,9,10),(4186,9,11),(5497,9,12),(0x19fc6,9,39),(0x685f0,9,43),(2393,10,10),(4902,10,11),(4252,10,12),(2971,11,11),(3998,11,12),(0x1aa78,11,29),(0x260156,11,35),(5397,11,36),(98329,11,46),(28462,11,50),(0xf8d34,11,52),(0x753af,11,54),(2555,12,12),(0x759c8,14,34),(0x991ed,17,34),(0x2da71,18,34),(9278,18,56),(0x46e56,18,60),(78869,24,35),(0x587b9,24,60),(0x2e8e3,25,51),(0x38e2a,25,55),(7245,29,40),(0x25019,31,60),(0x7d0a3,34,49),(90549,34,53),(0x18437d,34,55),(0x9ec0a,34,57),(0xb52d7,35,36),(0x150308,35,43),(0x19599,35,48),(89294,35,49),(5925,35,61),(32551,36,44),(0x2881c6,36,51),(0x6b632,36,55),(0xca590,36,58),(0x5a463,36,60),(68868,39,44),(47264,39,48),(40329,39,52),(34110,39,55),(4449,40,51),(61340,43,51),(0x51a45,44,60),(0xf79e6,45,61),(15971,47,57),(0x18caf,48,61),(0xd818d,49,60),(0x3c74b,49,61),(0x6bf78,50,60),(0x509be,51,53),(87963,52,61),(0x9f239,53,53),(0xb3359,53,55),(0x25e5c,53,56),(0x51c2a,53,57),(0x353a0,53,60),(97910,53,61),(7725,56,56),(0x264f8,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(492,![24,-40,-31,7,7,0,1,29,-1,12,20,-20,-15]),(212,![24,10,14,15,-40,0,-4,15,-21,-16,17,6,5]),(1110,![11,11,-3,-40,-20,12,9,4,-19,39,-16,-25,20]),(0x1c4d0,![0,4,3,0,-2,0,0,2,-2,-1,-1,2,-1]),(414,![40,15,-19,-3,5,-16,-6,23,-35,19,0,-18,16]),(2163,![2,1,0,-2,4,-2,-4,-3,-1,-4,0,4,2]),(172,![20,8,5,-16,38,-23,-39,-32,-7,-38,2,40,17]),(700,![28,5,-2,22,-25,-3,-28,3,23,-19,40,-13,-25]),(256,![4,18,-17,-14,-17,31,-23,-21,9,40,2,23,3]),(37987,![2,1,-2,-3,0,-1,4,-1,0,0,1,1,-3])]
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
theorem conclusion : AffineWireTree.Solves t12469 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12469

namespace W113Vega13.C00.N12470
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12470
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12470.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x558076c29069bbbcdc,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x152873fe99f29cef972,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x231a05edc66ad72dec,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0xf58cb057a9bbd43ea,0x101102111000,[.raw 2 0x375f57f 25 0x13d02053c193b0539053805350f320f2b0a240410060e2315]⟩,⟨2,0x3c30d13fb0f7120be0,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013802]⟩,⟨2,0xb95add105614c0fca2,0x120101010001,[.raw 2 0x37dddfd 10 0x1380201370203020106]⟩,⟨2,0x911306a4f078f7e2c8,0x110101020001,[.raw 2 0x35ddffd 8 0x13802013a020104]⟩,⟨2,0x1be91141dee9e96a82,0x1021010101110,[.raw 2 0x1f77757 10 0x1370203020106013802]⟩,⟨2,0x1ef851932e8a091d54,0x101101211000,[.raw 2 0x375dd7f 27 0x13d02053c193b05390a3805350f3205310f2b3c220610040e2317]⟩,⟨2,0xc917755b792377fc7e,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13d0132012b06012d02]⟩,⟨2,0x672f93ee5a5f9ecbc,0x110101010002,[.raw 2 0x35dddff 8 0x138020131020304]⟩,⟨2,0x5777728d6950c1e1c6,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013a02]⟩,⟨2,0x5140535f4196c6b8fe,0x1010010200111,[.raw 2 0x1df7fd5 27 0x53c193b05390a3805350f3205310f2b3c220610040e2317013d02]⟩,⟨2,0x79fbaf01a6afb636dc,0x1010012000111,[.raw 2 0x1df7fd5 25 0x53c193b0539053805350f320f2b0a240410060e2315013d02]⟩,⟨2,0x555f66ecdc73af9652,0x1101001011021,[.raw 2 0x177dd7d 8 0x135020136022204]⟩,⟨2,0x25352dcb738721304e,0x110112001110,[.raw 2 0x35d7f57 10 0x136020b020306013902]⟩,⟨2,0x4be4c492de56a9506c,0x1020110101100,[.raw 2 0x1fd775f 10 0x1370224020306013302]⟩,⟨2,0x417bd67c96cbe9b0e6,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x1390201360222020b020308]⟩,⟨2,0x31b5dd6d60743f40d0,0x1001002110001,[.raw 2 0x1f7f5fd 10 0x139020136020b020306]⟩,⟨2,0x103672a1b0833911d8,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x8597f46bc2a2d4c61a,0x10110201110,[.raw 2 0x3dd7f57 12 0x13602220203060139020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12470.length) := [(0x9b2289d164f74f10da,3,40),(0x21c252cffcaab599c6,13,53),(0x676918ee88aec9b8be,13,60),(0x3cda6b11e27b00b7fec,14,35),(0x31d892fe84ed542f64,14,45),(0x3ef730539286828caa,14,53),(0xa7dd93179a91ea1472,14,59),(0x214bb17210c9d3f300,16,35),(0x30742eabdff7c7daa34,16,48),(0xabf4b9b3d3cbf87f48,16,50),(0x12aea1013aefc8d7e,16,52),(0x8e4e9ac646b10b60e0,16,53),(0x17dfe0c76e172867fb4,16,60),(0x2d4f95d0986e9a529c,18,55),(0x3e54eae85daeefc8c14,18,60),(0x1463be146ccbf1d6a0,19,34),(0x3900774fab60c26cec,19,60),(0x25c913d593b5c0be9c4,20,34),(0x19ae05954fa223ecb4,23,34),(0xd2e2448a90760e0da4,24,35),(0x167d2e17f2bef2d7e88,24,57),(0xb528a738269ff20c0a,24,59),(0x15baf2bcaa89e3ddb84,24,60),(0x66e87b3a325fccab58,25,29),(0xd637463316efe9ae0c,29,36),(0xb3dd33ceeefc715f00,29,56),(0x17b19f469d1b6b89c38,29,61),(0x2fbc45b92ca74e2f82,31,55),(0x4ae6d04d61297cfae0,32,36),(0x1e86b00d8c3aac8568,33,34),(0x5187de1dd2eed379d8,34,39),(0x1f23a62821ca596840,34,40),(0x18596e274f6a06889a,34,41),(0x26f97eefb9330bbd9b2,34,53),(0x1f1af51c7c93564e28,35,40),(0xdd56e3f9b0930cff674,35,47),(0x2420eac40f9e5d6f6cc,36,50),(0x1de89085eef7ef58fece,36,51),(0x128a545b64723066cb2a,36,60),(0xa01f2ae62564312f676,36,61),(0x22aeac40150faa592,39,39),(0x254f7b3285094d848c,39,44),(0x17a11a261d3c32184a,39,49),(0x1eefd06efa5959006e,39,55),(0x16aea701035748c8d6,39,59),(0x1db9a2d4de6878e16a,40,56),(0x1554204ca7db615d79,41,60),(0x9dd234776b274ed0dc,43,51),(0x5da71fda6387599185,43,55),(0x35590c93831b50d6cd7,43,57),(0x82cf343fe3c9d74b78,44,54),(0x28d0591eb78a2cf6de,46,47),(0x4784812e0d468b08962,46,48),(0x1868f59076f009092b4,47,47),(0x80c9020efa137c5075,47,51),(0x6bf823f0d6152a763c,47,61),(0x4e7e070b03270456bf,48,52),(0x374511ab39ce5546d25,48,54),(0x2c4e343342dc5904aab,48,59),(0x1d19db3f2b2af9e4d9a,49,49),(0x18d76aaebbf77e4a5b6,49,59),(0x26c5be967e598f439ec,49,60),(0x4f76e65652b91f417ca,50,50),(0x3dff7d1a6d8d6f55449,50,61),(0x6248f768596e3f092a1,53,53),(0x3c7e03e3443df4250d1,53,55),(0x567264463b191f3fe26,53,60),(0x1e4602119c776a0fd52,54,61),(0x7b222edae384e59787,56,61),(0x4791760c689e508ae05,60,60),(0x5971d0bde1e8492d8b2,61,61)]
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
theorem conclusion : AffineWireTree.Solves t12470 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12470

namespace W113Vega13.C00.N12471
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12471
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12471.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x980abe36561fc83f1317c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x28d639d223696c5cfa978,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x28e8c6a9dc9fedc591c10,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x98adf27b030193e044c64,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x3913a0b3c7d2570fccde8,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x39f1dd39b70e403c6636c,0x110101010002,[.raw 2 0x35dddff 8 0x138020131020304]⟩,⟨2,0xc11b9b2561eb84fd0ad8,0x110101011002,[.raw 2 0x35ddd7f 8 0x138020304013102]⟩,⟨2,0x1c55910019d57ec7573e0,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x3147a52548f79914e2a14,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x18eb898254119582177b8,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x173a9233b3d1fa8a10dac,0x110112000110,[.raw 2 0x35d7fd7 10 0x136020b040139020304]⟩,⟨2,0x8b8fc7b704eec86cbe38,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,0x1996ad0dace62b8856afc,0x2101001011011,[.raw 2 0x377dd75 8 0x135020137022404]⟩,⟨2,0x104e7a3b85182f1b1e234,0x10112000110,[.raw 2 0x3dd7fd7 10 0x136020139020b020306]⟩,⟨2,0x1a8ad098ffc6c4bb0ae24,0x10112001110,[.raw 2 0x3dd7f57 10 0x1360203040139020b04]⟩,⟨2,0x3af7974c7e8aa351422c,0x110211000110,[.raw 2 0x35f5fd7 8 0x136020b04012f02]⟩,⟨2,0x2625a9aed7b95a7f669b8,0x1021010111100,[.raw 2 0x1f7755f 21 0x53705340a33052e0a2306180216020f0f11013a02]⟩,⟨2,0x178f4c9775b3395a5d434,0x1021010110100,[.raw 2 0x1f775df 10 0x137020404013a020304]⟩,⟨2,0x1c1861f95eab8633f2c8,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12f020136020b04]⟩,⟨2,0x2804c5e55f759946f8944,0x1101001011021,[.raw 2 0x177dd7d 8 0x135020136022204]⟩,⟨2,0x238c80354c099adabe804,0x1011010001211,[.raw 2 0x1d77f75 10 0x1370135013006012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12471.length) := [(0x63c882982a3f91cb1bba8,3,13),(0x256e4930c37f104d501e20,3,15),(0x2aa2b40d5b65a4915802c,3,38),(0x7613854de3a3f2407ff28,7,48),(0x1453d1c14e899b6427e20,9,39),(0x9cdfb1d2b124e906d03d8,11,15),(0x70e2c99df452c9503c908,11,16),(0x3456550097ee0e60f1d824,11,50),(0x7511fd4db10693b529e0,13,13),(0x26607705e74ef87a3c38c,13,53),(0x1c5fe41c1f4b7483e83ff8,14,35),(0x1084bf6caa881ba10b210,14,52),(0x8d619988330c7c96d9054,14,55),(0xbf7459f9fdb71fd4992b0,16,35),(0x44d8c136b798af0efae38,16,45),(0xd762cb46397c6b5aa13c,16,55),(0x108e05f5c8411867cdeb78,19,35),(0xcc32da2fa62249c707908,22,45),(0x2fa7544be6b8008277fe,23,55),(0x1189e0cbca01625770af40,24,24),(0x21e93004b6050658c8628,24,29),(0x67942559fd2c6ee1a5948,24,32),(0x20077ca60d016184a360,24,38),(0x1ef9b512d9cde9870c68,24,39),(0x276943fc7ecb7fb74658,24,40),(0x1f61ff0a78471d12d162c,24,44),(0x9fb979eaa72b880a2558,24,54),(0x69a7de7572a2821d26466,24,55),(0x44720374c2af7b570b7c,25,40),(0x1a34f920025ce810aaae00,25,51),(0x915cf527f7e81fd908fae,25,55),(0x2e9eb8ce693cfd83612b98,26,35),(0x1c697cbc6e79cb0ac4f53c,26,58),(0x223b378751e65af8a9b47c,27,58),(0xbc95cd6d470c57c1a27c,29,44),(0x4b143bc4a604da81894c0,31,35),(0x4569341ece098e178d5a8,31,52),(0xa7e19c1a5a3dcf9e86790,31,55),(0x17af3361d2331157aa336c,32,58),(0x1c593ad38dc276c14f2070,33,35),(0x13158fb33efe0edd13f5f8,33,58),(0x6e4df44ba4d8f2efb6d8,34,38),(0x2532f927937207d569b9b8,34,46),(0x12b7504b985a4dd07e1a0,35,39),(0x4b0e47ebaaa375805fb10,35,40),(0x2736790f8b503c7948054,35,41),(0xaaca199bbc9be4c966b8,35,42),(0x1af51727a620bff359a1a,39,44),(0x33f9d71cd2d82d2598fc,39,50),(0x21d6b28ea63e544234922,39,51),(0x1f0fc22b884ead91b185a,39,52),(0x11cb64e8aadb765b5bd1f,39,55),(0xb2b8cc95243cb50fabac,40,46),(0x145abd8aace28fc5eeb10,40,48),(0x2776c605a8909fb1ddf06,40,51),(0xcd8afe1559b9a7ce2c6,40,52),(0xd12275bd62f20769b26a,40,54),(0x10a3f5f24a6f164609c7e,40,56),(0x10fa7a34741711cef2858,43,52),(0xc55d6e504901bf0b732de,44,44),(0x1444357a33f905b8563dc4,44,58),(0xdbc15f22db7bc6f914294,45,45),(0x1d5d01ea458489c7c0a590,45,48),(0x214f8c7c0b2d335e543614,45,53),(0x3f158f01cf2329107e9d0,46,53),(0x1538b1f2c56cb0d1bc60a,47,54),(0x115effb492fbd536427e8,49,52),(0x1cd199213f124154def3d9,49,55),(0x1cef66d9bd9e471f92618e,53,53),(0x3454e7462d371ef8db06,53,55)]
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
theorem conclusion : AffineWireTree.Solves t12471 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12471

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve12471 : AffineWireTree.Solves t12471 goal := N12471.conclusion
theorem solve12470 : AffineWireTree.Solves t12470 goal := N12470.conclusion
theorem solve12469 : AffineWireTree.Solves t12469 goal := N12469.conclusion
theorem solve12468 : AffineWireTree.Solves t12468 goal := AffineWireTree.combine t12468 l12468 goal solve12469 solve12470
theorem solve12467 : AffineWireTree.Solves t12467 goal := N12467.conclusion
theorem solve12466 : AffineWireTree.Solves t12466 goal := N12466.conclusion
theorem solve12465 : AffineWireTree.Solves t12465 goal := AffineWireTree.combine t12465 l12465 goal solve12466 solve12467
theorem solve12464 : AffineWireTree.Solves t12464 goal := AffineWireTree.combine t12464 l12464 goal solve12465 solve12468
theorem solve12463 : AffineWireTree.Solves t12463 goal := N12463.conclusion
theorem solve12462 : AffineWireTree.Solves t12462 goal := AffineWireTree.combine t12462 l12462 goal solve12463 solve12464
theorem solve12461 : AffineWireTree.Solves t12461 goal := AffineWireTree.combine t12461 l12461 goal solve12462 solve12471
theorem solve12460 : AffineWireTree.Solves t12460 goal := N12460.conclusion
theorem solve12459 : AffineWireTree.Solves t12459 goal := AffineWireTree.combine t12459 l12459 goal solve12460 solve12461
theorem solve12458 : AffineWireTree.Solves t12458 goal := N12458.conclusion
theorem solve12457 : AffineWireTree.Solves t12457 goal := N12457.conclusion
theorem solve12456 : AffineWireTree.Solves t12456 goal := N12456.conclusion
theorem solve12455 : AffineWireTree.Solves t12455 goal := AffineWireTree.combine t12455 l12455 goal solve12456 solve12457
theorem solve12454 : AffineWireTree.Solves t12454 goal := AffineWireTree.combine t12454 l12454 goal solve12455 solve12458
theorem solve12453 : AffineWireTree.Solves t12453 goal := N12453.conclusion
theorem solve12452 : AffineWireTree.Solves t12452 goal := AffineWireTree.combine t12452 l12452 goal solve12453 solve12454
theorem solve12451 : AffineWireTree.Solves t12451 goal := N12451.conclusion
theorem solve12450 : AffineWireTree.Solves t12450 goal := AffineWireTree.combine t12450 l12450 goal solve12451 solve12452
theorem solve12449 : AffineWireTree.Solves t12449 goal := N12449.conclusion
theorem solve12448 : AffineWireTree.Solves t12448 goal := N12448.conclusion
theorem solve12447 : AffineWireTree.Solves t12447 goal := AffineWireTree.combine t12447 l12447 goal solve12448 solve12449
theorem solve12446 : AffineWireTree.Solves t12446 goal := N12446.conclusion
theorem solve12445 : AffineWireTree.Solves t12445 goal := AffineWireTree.combine t12445 l12445 goal solve12446 solve12447
theorem solve12444 : AffineWireTree.Solves t12444 goal := N12444.conclusion
theorem solve12443 : AffineWireTree.Solves t12443 goal := AffineWireTree.combine t12443 l12443 goal solve12444 solve12445
theorem solve12442 : AffineWireTree.Solves t12442 goal := AffineWireTree.combine t12442 l12442 goal solve12443 solve12450
theorem solve12441 : AffineWireTree.Solves t12441 goal := AffineWireTree.combine t12441 l12441 goal solve12442 solve12459
theorem solve12440 : AffineWireTree.Solves t12440 goal := N12440.conclusion
theorem solve12439 : AffineWireTree.Solves t12439 goal := N12439.conclusion
theorem solve12438 : AffineWireTree.Solves t12438 goal := AffineWireTree.combine t12438 l12438 goal solve12439 solve12440
theorem solve12437 : AffineWireTree.Solves t12437 goal := N12437.conclusion
theorem solve12436 : AffineWireTree.Solves t12436 goal := N12436.conclusion
theorem solve12435 : AffineWireTree.Solves t12435 goal := AffineWireTree.combine t12435 l12435 goal solve12436 solve12437
theorem solve12434 : AffineWireTree.Solves t12434 goal := AffineWireTree.combine t12434 l12434 goal solve12435 solve12438
theorem solve12433 : AffineWireTree.Solves t12433 goal := N12433.conclusion
theorem solve12432 : AffineWireTree.Solves t12432 goal := N12432.conclusion
theorem solve12431 : AffineWireTree.Solves t12431 goal := N12431.conclusion
theorem solve12430 : AffineWireTree.Solves t12430 goal := AffineWireTree.combine t12430 l12430 goal solve12431 solve12432
theorem solve12429 : AffineWireTree.Solves t12429 goal := N12429.conclusion
theorem solve12428 : AffineWireTree.Solves t12428 goal := N12428.conclusion
theorem solve12427 : AffineWireTree.Solves t12427 goal := N12427.conclusion
theorem solve12426 : AffineWireTree.Solves t12426 goal := AffineWireTree.combine t12426 l12426 goal solve12427 solve12428
theorem solve12425 : AffineWireTree.Solves t12425 goal := AffineWireTree.combine t12425 l12425 goal solve12426 solve12429
theorem solve12424 : AffineWireTree.Solves t12424 goal := N12424.conclusion
theorem solve12423 : AffineWireTree.Solves t12423 goal := AffineWireTree.combine t12423 l12423 goal solve12424 solve12425
theorem solve12422 : AffineWireTree.Solves t12422 goal := N12422.conclusion
theorem solve12421 : AffineWireTree.Solves t12421 goal := N12421.conclusion
theorem solve12420 : AffineWireTree.Solves t12420 goal := AffineWireTree.combine t12420 l12420 goal solve12421 solve12422
theorem solve12419 : AffineWireTree.Solves t12419 goal := N12419.conclusion
theorem solve12418 : AffineWireTree.Solves t12418 goal := N12418.conclusion
theorem solve12417 : AffineWireTree.Solves t12417 goal := AffineWireTree.combine t12417 l12417 goal solve12418 solve12419
theorem solve12416 : AffineWireTree.Solves t12416 goal := AffineWireTree.combine t12416 l12416 goal solve12417 solve12420
theorem solve12415 : AffineWireTree.Solves t12415 goal := N12415.conclusion
theorem solve12414 : AffineWireTree.Solves t12414 goal := AffineWireTree.combine t12414 l12414 goal solve12415 solve12416
theorem solve12413 : AffineWireTree.Solves t12413 goal := AffineWireTree.combine t12413 l12413 goal solve12414 solve12423
theorem solve12412 : AffineWireTree.Solves t12412 goal := AffineWireTree.combine t12412 l12412 goal solve12413 solve12430
theorem solve12411 : AffineWireTree.Solves t12411 goal := N12411.conclusion
theorem solve12410 : AffineWireTree.Solves t12410 goal := N12410.conclusion
theorem solve12409 : AffineWireTree.Solves t12409 goal := N12409.conclusion
theorem solve12408 : AffineWireTree.Solves t12408 goal := AffineWireTree.combine t12408 l12408 goal solve12409 solve12410
theorem solve12407 : AffineWireTree.Solves t12407 goal := AffineWireTree.combine t12407 l12407 goal solve12408 solve12411
theorem solve12406 : AffineWireTree.Solves t12406 goal := N12406.conclusion
theorem solve12405 : AffineWireTree.Solves t12405 goal := AffineWireTree.combine t12405 l12405 goal solve12406 solve12407
theorem solve12404 : AffineWireTree.Solves t12404 goal := N12404.conclusion
theorem solve12403 : AffineWireTree.Solves t12403 goal := AffineWireTree.combine t12403 l12403 goal solve12404 solve12405
theorem solve12402 : AffineWireTree.Solves t12402 goal := AffineWireTree.combine t12402 l12402 goal solve12403 solve12412
theorem solve12401 : AffineWireTree.Solves t12401 goal := AffineWireTree.combine t12401 l12401 goal solve12402 solve12433
theorem solve12400 : AffineWireTree.Solves t12400 goal := AffineWireTree.combine t12400 l12400 goal solve12401 solve12434
theorem solve12399 : AffineWireTree.Solves t12399 goal := N12399.conclusion
theorem solve12398 : AffineWireTree.Solves t12398 goal := AffineWireTree.combine t12398 l12398 goal solve12399 solve12400
theorem solve12397 : AffineWireTree.Solves t12397 goal := AffineWireTree.combine t12397 l12397 goal solve12398 solve12441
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
    have v12110 : Valid t12110 x := by
      refine push_valid 38 t12109 ⟨l12109, false⟩ x v12109 ?_
      change 0 ≤ evalLinear l12109 x
      rw [e12109]
      exact hpos 3667 (by decide)
    have e12110 : evalLinear l12110 x = signedMass w 1231 := eval_mask w 1231 l12110 (by decide +kernel)
    have v12111 : Valid t12111 x := by
      refine push_valid 38 t12110 ⟨l12110, false⟩ x v12110 ?_
      change 0 ≤ evalLinear l12110 x
      rw [e12110]
      exact hpos 1231 (by decide)
    have e12111 : evalLinear l12111 x = signedMass w 1444 := eval_mask w 1444 l12111 (by decide +kernel)
    have v12227 : Valid t12227 x := by
      refine push_valid 38 t12111 ⟨negLinear l12111, true⟩ x v12111 ?_
      change 0 < evalLinear (negLinear l12111) x
      rw [evalLinear_neg, e12111]
      exact neg_pos.mpr (hneg 1444 (by decide))
    have e12227 : evalLinear l12227 x = signedMass w 6713 := eval_mask w 6713 l12227 (by decide +kernel)
    have v12397 : Valid t12397 x := by
      refine push_valid 38 t12227 ⟨negLinear l12227, true⟩ x v12227 ?_
      change 0 < evalLinear (negLinear l12227) x
      rw [evalLinear_neg, e12227]
      exact neg_pos.mpr (hneg 6713 (by decide))
    exact solve12397 x (fun j => hw.nonneg _) (weights_mass w hw) v12397
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := W113Vega13.PhysicalCase.solution
