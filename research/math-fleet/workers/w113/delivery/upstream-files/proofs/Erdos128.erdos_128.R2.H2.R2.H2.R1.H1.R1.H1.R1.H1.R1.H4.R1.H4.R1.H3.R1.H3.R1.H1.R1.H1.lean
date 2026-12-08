import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
def t14847 := AffineClosure.negative t12105 l12105
def l14847 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t14848 := AffineClosure.positive t14847 l14847
def l14848 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t14849 := AffineClosure.positive t14848 l14848
def l14849 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t14850 := AffineClosure.positive t14849 l14849
def l14850 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t14851 := AffineClosure.positive t14850 l14850
def l14851 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t14852 := AffineClosure.positive t14851 l14851
def l14852 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t14853 := AffineClosure.positive t14852 l14852
def l14853 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14854 := AffineClosure.positive t14853 l14853
def l14854 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t14855 := AffineClosure.positive t14854 l14854
def l14855 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t14856 := AffineClosure.positive t14855 l14855
def l14856 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t14857 := AffineClosure.positive t14856 l14856
def l14857 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t14858 := AffineClosure.positive t14857 l14857
def t14859 := AffineClosure.negative t14857 l14857
def t14860 := AffineClosure.negative t14856 l14856
def t14861 := AffineClosure.negative t14855 l14855
def l14861 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t14862 := AffineClosure.positive t14861 l14861
def l14862 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t14863 := AffineClosure.positive t14862 l14862
def l14863 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t14864 := AffineClosure.positive t14863 l14863
def l14864 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t14865 := AffineClosure.positive t14864 l14864
def t14866 := AffineClosure.negative t14864 l14864
def t14867 := AffineClosure.negative t14863 l14863
def t14868 := AffineClosure.negative t14862 l14862
def t14869 := AffineClosure.negative t14861 l14861
def l14869 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t14870 := AffineClosure.positive t14869 l14869
def l14870 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t14871 := AffineClosure.positive t14870 l14870
def t14872 := AffineClosure.negative t14870 l14870
def t14873 := AffineClosure.negative t14869 l14869
def t14874 := AffineClosure.negative t14854 l14854
def l14874 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,-1]
def t14875 := AffineClosure.positive t14874 l14874
def l14875 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1]
def t14876 := AffineClosure.positive t14875 l14875
def l14876 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t14877 := AffineClosure.positive t14876 l14876
def t14878 := AffineClosure.negative t14876 l14876
def t14879 := AffineClosure.negative t14875 l14875
def l14879 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t14880 := AffineClosure.positive t14879 l14879
def l14880 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t14881 := AffineClosure.positive t14880 l14880
def t14882 := AffineClosure.negative t14880 l14880
def t14883 := AffineClosure.negative t14879 l14879
def t14884 := AffineClosure.negative t14874 l14874
def t14885 := AffineClosure.negative t14853 l14853
def l14885 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t14886 := AffineClosure.positive t14885 l14885
def l14886 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t14887 := AffineClosure.positive t14886 l14886
def t14888 := AffineClosure.negative t14886 l14886
def t14889 := AffineClosure.negative t14885 l14885
def l14889 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14890 := AffineClosure.positive t14889 l14889
def l14890 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t14891 := AffineClosure.positive t14890 l14890
def l14891 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t14892 := AffineClosure.positive t14891 l14891
def t14893 := AffineClosure.negative t14891 l14891
def t14894 := AffineClosure.negative t14890 l14890
def l14894 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t14895 := AffineClosure.positive t14894 l14894
def t14896 := AffineClosure.negative t14894 l14894
def l14896 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t14897 := AffineClosure.positive t14896 l14896
def t14898 := AffineClosure.negative t14896 l14896
def t14899 := AffineClosure.negative t14889 l14889
def t14900 := AffineClosure.negative t14852 l14852
def l14900 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t14901 := AffineClosure.positive t14900 l14900
def l14901 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t14902 := AffineClosure.positive t14901 l14901
def t14903 := AffineClosure.negative t14901 l14901
def t14904 := AffineClosure.negative t14900 l14900
def l14904 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14905 := AffineClosure.positive t14904 l14904
def l14905 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t14906 := AffineClosure.positive t14905 l14905
def t14907 := AffineClosure.negative t14905 l14905
def t14908 := AffineClosure.negative t14904 l14904
end W113Vega13.C00

namespace W113Vega13.C00.N14858
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14858
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14858.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1c06d51e899107266,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013202]⟩,⟨2,0x3732e5e90099c747a,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,0x1c4a53a5c841c8a14,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,0x75afe01c40c954ee4,0x120101000110,[.raw 2 0x37ddfd7 25 0x13602053a0f380a3205310a2e14231422021a061802120f15]⟩,⟨2,0x3b3bb1a0681ddb382,0x11021000011,[.raw 2 0x3d7dff5 29 0x13802143a19370f2e192c0a241422041a1418021302120210140b2d19]⟩,⟨2,0x663691fb20564a92,0x21011000011,[.raw 2 0x3f75ff5 25 0x13802053a05310f2e052c1e22022102200218021602111415]⟩,⟨2,0x4231342bd3db3a14c,0x11012000011,[.raw 2 0x3d77ff5 12 0x138020134012e012c020008]⟩,⟨2,0x17ed12efa2205d8da,0x120101011001,[.raw 2 0x37ddd7d 32 0x132022d385a3628345f310a2f372e0f25019623019622041d0c192218018c19]⟩,⟨2,0x6ecb78c047fc175e,0x1021010000111,[.raw 2 0x1f77fd5 14 0x131020138012e012c022202030a]⟩,⟨2,0x1a3498e93d50c7c5a,0x1100120111100,[.raw 2 0x17df55f 29 0x143a19370f2e192c0a241422041a1418021302120210140b2d19013802]⟩,⟨2,0x125c228dd231636f6,0x1001012100110,[.raw 2 0x1f777d7 10 0x134012c012b06013202]⟩,⟨2,0xdc01a0418b095a74,0x110021001011,[.raw 2 0x35fdf75 17 0x13702053a0a2c0a2b0a22021d08180f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14858.length) := [(0x3eacc518f447c0044,11,26),(0x29740433e2f32e5e72,11,52),(0x192cbf8a9f986ec5e,13,18),(0x8ea5921e6cf1da4ec,13,52),(0x49f5aaeabbb7ba6d8,13,55),(0x58c779aafdb1ccbb6,15,58),(0x1e1eebdfef4217d4c,17,18),(0xde150e806be87da60,17,34),(0x3c944d9750a5f06e4,18,24),(0x7aa1af8247328db4,18,25),(0x81040a3df28183824,18,29),(0xff9b94bc205b91466,18,35),(0x1c6746940fb4d22a,18,38),(0x51cd2cf1de3b56ce,18,40),(0x27fdedc869fbb87a9,18,44),(0x848e0789fecb2c9bb,18,49),(0x988dd33af584f7ae,18,56),(0x16d2b184152627b3c0,22,35),(0x2e28145d04afc44e8,22,58),(0xa7c49b5a3fcc7e298,24,24),(0xc519dd18a5c0d4cc0,24,29),(0x1b33b4c7513afe4e0c,24,34),(0x35f29b8928de8d500,24,36),(0xb0beff48e6489bef6,24,52),(0x14044274d38ce43728,24,55),(0xb259c1c12ced75e00,24,58),(0x433dfcd1e6ef17e0,25,25),(0x23d1a678c89933614,25,26),(0x28e2ab66e8b674920,25,29),(0x10a90067d3674b30,25,33),(0xd21cdcd08c1d73870,25,35),(0x4ba4648f71cae14fe,25,44),(0x9566d532ad63d5f7e,25,46),(0xa7cfd588946a6b6b4,25,49),(0x6558ffd48f8229924,25,50),(0x101a59bc16bc9098,26,26),(0x3dca04e438be92be8,26,29),(0x8ef8df7228edf428c,26,34),(0x5260c73cda0ac7600,26,55),(0x964fa5de6fb5874b2,26,58),(0x7923f902f0fb1bff0,27,58),(0x68d4c66ef1333ec78,28,58),(0x1d5541be65f456a28,29,29),(0x11aaf742230476295c,29,44),(0x279b43bcfe787cfe4,29,47),(0xb85e9b7ecd8c0132a,29,52),(0x173acae5c9f1b3e40e,29,55),(0xe81b1c7b11ad59bbe,29,58),(0xaea1c0b1d5b38c5e0,31,34),(0x92c588fe81f95ba1c,32,34),(0x97ddc390463a80a8,32,35),(0x178d157ba853b462d0,32,36),(0x362f5a0fce30fa0aa,32,55),(0xe9bf04e35945cd84,33,46),(0xc5513ab5637b5f38,33,58),(0x14391645c42d8fdaa,34,38),(0x932153b9597049558,34,44),(0x326532d6805d847578,34,45),(0x46c4ddb0c9fba8278,35,35),(0x8630876ccf9e125854,35,36),(0x8958ca171ed583ab0,35,46),(0x14be2646e224b79b98,35,55),(0xc13e3991edc4c0da,36,38),(0x305b4ccc9b4dd656e,36,40),(0x50b0028a322e7907c8,36,49),(0x8a30c7792a733bd5,38,55),(0xbd02b2b02f5660a6,40,56),(0x111807e191b94b728,42,56),(0xb001f530ded62692,43,44),(0x47830737957038f27,44,46),(0x647cd659be9abfbf7,44,49),(0x14c6f2d6e148a716f,44,50),(0x149cc41d0998a401b2,46,48),(0xb42085dfce2f9d96c,46,54),(0x1330b9668d5f78c4e5,50,50),(0x87fd3b414f184b91,50,55),(0x19dbc93e49d07bcfc0,52,52),(0x9cf05eaf9933d061b,55,55),(0x1fa0b943dde0037633,56,56),(0x139b9288d3d74d8d8c,57,58)]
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
theorem conclusion : AffineWireTree.Solves t14858 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14858

namespace W113Vega13.C00.N14859
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14859
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14859.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1e103,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013a020c04]⟩,⟨2,0x24b71,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013202]⟩,⟨2,0x1ecb8,0x120101011001,[.raw 2 0x37ddd7d 32 0x132022d385a3628345f310a2f372e0f25019623019622041d0c192218018c19]⟩,⟨2,37310,0x21011000011,[.raw 2 0x3f75ff5 25 0x1380205390a31142e0a2c2822022102200218021602111915]⟩,⟨2,0x2f8f1,0x11021000011,[.raw 2 0x3d7dff5 23 0x138020a390537052e0a2c0a240a2202190818140b1413]⟩,⟨2,0x238c9,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13902013a02]⟩,⟨2,0x1e147,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,27745,0x1100102111100,[.raw 2 0x17df55f 12 0x134012e012c020008013802]⟩,⟨2,16510,0x1120100111100,[.raw 2 0x17df55f 25 0x5390a31142e0a2c2822022102200218021602111915013802]⟩,⟨2,55157,0x1100120111100,[.raw 2 0x17df55f 23 0xa390537052e0a2c0a240a2202190818140b1413013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14859.length) := [(10456,0,0),(20719,0,1),(20877,0,2),(20854,0,3),(20795,0,4),(21016,0,5),(20980,0,6),(20810,0,7),(20865,0,8),(20857,0,9),(21016,0,10),(20840,0,11),(20927,0,12),(0xff9d5,0,25),(0x363ca1,0,34),(0x3fe79d,0,46),(0x2dde59,0,47),(0x9a8d9,0,49),(0x21594e,0,56),(10800,1,1),(20912,1,2),(21415,1,3),(21708,1,4),(19998,1,5),(20153,1,6),(21628,1,7),(21271,1,8),(21242,1,9),(20202,1,10),(21422,1,11),(19983,1,12),(10443,2,2),(20824,2,3),(20835,2,4),(20997,2,5),(21034,2,6),(20716,2,7),(20858,2,8),(20843,2,9),(20848,2,10),(20810,2,11),(21156,2,12),(10434,3,3),(21002,3,4),(20688,3,5),(20996,3,6),(20786,3,7),(21007,3,8),(20990,3,9),(20535,3,10),(20925,3,11),(21094,3,12),(10614,4,4),(20357,4,5),(20729,4,6),(21081,4,7),(21106,4,8),(21143,4,9),(20334,4,10),(21088,4,11),(20772,4,12),(0x3cb0be,4,36),(10771,5,5),(21127,5,6),(20658,5,7),(20632,5,8),(20586,5,9),(21624,5,10),(20660,5,11),(21036,5,12),(10335,6,6),(21117,6,7),(20767,6,8),(20765,6,9),(21427,6,10),(20926,6,11),(20436,6,12),(10303,7,7),(21014,7,8),(20995,7,9),(20334,7,10),(20863,7,11),(21410,7,12),(10498,8,8),(21027,8,9),(20578,8,10),(20980,8,11),(20815,8,12),(10501,9,9),(20613,9,10),(21026,9,11),(20770,9,12),(10733,10,10),(20464,10,11),(21541,10,12),(10454,11,11),(21098,11,12),(0x1dfb12,11,26),(0x354b9,11,29),(0x38fbf,11,33),(0x2ffcd6,11,54),(10025,12,12),(0x9f7f0,12,26),(0x198fec,12,54),(0x349b8e,12,58),(0x7a0a9,15,36),(0x1fc15,18,29),(0x9ee44,18,34),(80799,19,49),(51321,22,34),(0x1d005,23,34),(15544,24,24),(15576,24,25),(45928,24,26),(67184,24,29),(0x9453e,24,34),(0x1affc,24,47),(0x94523,24,52),(0x42366,24,54),(11644,25,26),(0x1ba91,25,36),(0x816b0,25,49),(91073,25,52),(73326,25,58),(0x23dfa,26,34),(0x7f1c7,26,36),(0x779ba,26,47),(28333,26,49),(0x2090d,26,57),(96195,29,44),(0x56c77,29,52),(75154,29,57),(0xd8ad8,31,34),(0x75f88,32,36),(11035,33,36),(0x125a48,34,34),(23233,34,42),(0x1d9ca8,34,44),(0xa10ae,34,45),(0x205a39,34,52),(0x159ba4,34,57),(0xeecc4,35,55),(0xb3747,36,36),(429,36,45),(0xe6b6f,36,47),(0x35499c,36,49),(0x1f58fd,36,50),(52946,36,56),(38431,42,54),(13868,42,56),(0xaa101,44,46),(0x1ac58,44,49),(0xf4036,44,50),(0x166753,44,56),(0x3379c,46,52),(0xdb3fd,46,55),(0x802b5,47,48),(0x6155b,47,52),(0x1a195e,47,54),(0x9b585,47,58),(0xd9624,49,52),(0x6255a,49,54),(0x14df12,49,55),(0x15d2be,49,57),(0x8d040,50,55),(0x33717,50,57),(0x99ce3,52,54),(0x15cfe8,56,56),(45398,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(937,![6,-40,3,-11,-25,30,14,-13,-13,-13,33,-13,10]),(1228,![1,-25,10,12,3,-4,-24,27,0,0,17,11,-40]),(0x39d4d,![4,-1,1,-2,2,0,1,-1,-1,-1,-1,2,0])]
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
theorem conclusion : AffineWireTree.Solves t14859 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14859

namespace W113Vega13.C00.N14860
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14860
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14860.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,13681,0x1110012001111,[.raw 2 0x15f7f55 12 0x1340132012d020c08013902]⟩,⟨2,53558,0x110012001111,[.raw 2 0x35f7f55 12 0x1340132012d060139020c04]⟩,⟨2,0x2e015,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013901340132020c08]⟩,⟨2,0x19a9c,0x1110210001111,[.raw 2 0x15f7f55 14 0x134013201310224020b0a013902]⟩,⟨2,76170,0x120101011001,[.raw 2 0x37ddd7d 29 0x13202143905360a341e31052f052e1e230a2202140410020f020d2319]⟩,⟨2,0x2aaa5,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,7018,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013202]⟩,⟨2,97208,0x1021010100110,[.raw 2 0x1f777d7 29 0x143905360a341e31052f052e1e230a2202140410020f020d2319013202]⟩,⟨2,0x213e1,0x11012000011,[.raw 2 0x3d77ff5 12 0x1380201340132012c020c08]⟩,⟨2,71049,0x1120100111100,[.raw 2 0x17df55f 10 0x12e0222020206013802]⟩,⟨2,15672,0x112101010001,[.raw 2 0x35dddfd 12 0x13901320131020b08013402]⟩,⟨2,23574,0x1010010201111,[.raw 2 0x1df7f55 16 0x13401320131022402230a0139020b04]⟩,⟨2,37601,0x1002010101110,[.raw 2 0x1ff7757 12 0x13402013901320131020b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14860.length) := [(4206,0,0),(6225,0,1),(6863,0,2),(5052,0,3),(7700,0,4),(6774,0,5),(7657,0,6),(6244,0,7),(5660,0,8),(5349,0,9),(6241,0,10),(6725,0,11),(7057,0,12),(0x4dfbc,0,13),(0x50ac2,0,29),(0x5fa813,0,34),(0x5ba64b,0,46),(0xdc70d,0,49),(0x1bf613,0,55),(3493,1,1),(5941,1,2),(6634,1,3),(5153,1,4),(7256,1,5),(6390,1,6),(5472,1,7),(6629,1,8),(7190,1,9),(7038,1,10),(6982,1,11),(7107,1,12),(3611,2,2),(6564,2,3),(7233,2,4),(6730,2,5),(6236,2,6),(6929,2,7),(6130,2,8),(5569,2,9),(6917,2,10),(6774,2,11),(6855,2,12),(0x15d497,2,47),(3947,3,3),(5628,3,4),(6729,3,5),(5290,3,6),(6529,3,7),(7047,3,8),(7166,3,9),(7258,3,10),(6709,3,11),(6549,3,12),(0x9112a,3,47),(3870,4,4),(6672,4,5),(6981,4,6),(7300,4,7),(5905,4,8),(5094,4,9),(6835,4,10),(6427,4,11),(6449,4,12),(0x363ccc,4,36),(3343,5,5),(6606,5,6),(5785,5,7),(6353,5,8),(6489,5,9),(6208,5,10),(7001,5,11),(7293,5,12),(3785,6,6),(6427,6,7),(6255,6,8),(6235,6,9),(6200,6,10),(6488,6,11),(6540,6,12),(4219,7,7),(6848,7,8),(6303,7,9),(6630,7,10),(5712,7,11),(5376,7,12),(3568,8,8),(7387,8,9),(6693,8,10),(6237,8,11),(5921,8,12),(4103,9,9),(6688,9,10),(6174,9,11),(5778,9,12),(3174,10,10),(6518,10,11),(6465,10,12),(3668,11,11),(7781,11,12),(0x8ae91,11,25),(0x1089ed,11,26),(0x4d6b3,11,29),(0x194baa,11,33),(5933,11,46),(0x116eae,11,49),(0x1bc12d,11,54),(0x23808,11,56),(0x19e7e7,11,57),(4279,12,12),(0x2557ac,12,54),(0x1f182,13,55),(0x9c5a8,14,34),(1579,18,29),(0x75fd1,18,34),(73461,18,46),(28286,20,36),(0x7362a,22,36),(55224,24,26),(0x108218,24,34),(46835,24,46),(0x8c59c,24,49),(0x49160,24,52),(0x6d469,24,54),(0x6c516,24,55),(0x47eba,25,49),(0x58687,26,36),(0x6e9f1,26,49),(0x1e41b,26,52),(0x806a5,31,34),(0x7edbd,31,47),(0x4cff1,32,36),(0xac692,33,36),(0x2031b5,34,36),(28450,34,42),(0x138253,34,44),(0x2e1a84,34,45),(0x419747,34,52),(0x74b05,34,57),(0x16dfa5,36,36),(0x1d3174,36,46),(0x565d2,36,47),(0x4e5854,36,49),(0x1a10d6,36,56),(0xa7e95,36,57),(22150,40,54),(21616,40,55),(42711,44,46),(0x57981,44,55),(0x21700c,45,49),(0x8aeae,45,55),(0x1c35cd,46,52),(0x107705,47,48),(0xd205b,47,51),(0x57c97,47,52),(0x1a98e,49,49),(0x1d74a5,49,52),(0x1a0c76,49,53),(0x1524d1,49,55),(0x9f0c2,50,55),(76905,52,52),(0xab8eb,54,57),(0x49ea5,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(389,![7,-40,3,-8,-27,29,3,-9,-11,-13,32,-3,2]),(1260,![22,11,1,-18,6,8,19,-18,-14,-17,-16,21,40]),(668,![19,-30,20,-16,40,-15,10,40,-9,-31,-6,-12,-12]),(785,![5,23,21,15,27,-24,16,9,-3,-4,-40,-5,13]),(283,![40,-9,23,-14,23,23,3,-31,-29,-38,13,14,21]),(2175,![30,0,-22,-40,3,-4,36,-4,0,12,-12,-19,-27]),(1521,![27,7,-15,23,-7,8,-8,40,-11,-27,-1,3,-24])]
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
theorem conclusion : AffineWireTree.Solves t14860 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14860

namespace W113Vega13.C00.N14865
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14865
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14865.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x119fc0db45a7554ae4c,0x211011000011,[.raw 2 0x3d75ff5 6 0x13502013802]⟩,⟨2,0xa99570c54c4ea269f7a,0x1010010001211,[.raw 2 0x1df7f75 8 0x13c02012c020904]⟩,⟨2,0xb4963a77c5e33c9f174,0x111021000011,[.raw 2 0x357dff5 23 0x13502053c053b053a0538052e052c0a24041906181413]⟩,⟨2,0x38431d6dc4f9585dd36,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,0xf9117da3fce4ff9a3e,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013202]⟩,⟨2,0x2e15c389ee7900c54ea,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x47248957fbd051721f8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013502]⟩,⟨2,0x2234c628f826421816c,0x110011000210,[.raw 2 0x35f5ff7 8 0x12f020139020904]⟩,⟨2,0x7c606eb5479782a4172,0x1001010101120,[.raw 2 0x1f7775f 21 0x13402053c053b052e052c14240a23081d02191411]⟩,⟨2,0x2b96fbd85690a9aadee,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14865.length) := [(0x626db01a63f54365568,14,34),(0xd83f65b498e7f157f36,14,55),(0x1c46d20012f7d217d664,15,36),(0x80f23b2fb50112e3296,16,44),(0x36dae170d89906f0fa6,17,54),(0xd0d6167f41fe9446930,18,35),(0x31d3a00daf7fda308d8,18,46),(0x35ab2c54721cdb08bee,19,47),(0x11ec3f915dd30cd5852,19,54),(0x1d1826c0b4ab15a5046,20,44),(0x169ed7fa45962ac809c,21,25),(0xc54242150398fd1df8,21,35),(0x17c5a0e2b73d95f1098,22,25),(0x5b055b4266322238f3c,22,44),(0x5e8e98260daa105d52,23,43),(0x3992e5afaabd0c7403c,24,24),(0x73616e4fc17fef2023c,24,25),(0xfc544e1011817e1776c,24,29),(0x1855692ad5e7023876f4,24,34),(0x877480162c08416f326,24,46),(0x16b811c9c24d36489ca8,24,52),(0x4cc74a910cf5a36d2d2,24,58),(0x1fe06def40468c58ac0,25,25),(0x2337f30b89d807f491c,25,26),(0x555300f8c98f93fc174,25,28),(0x4b64bc951b6e8aceb30,25,29),(0x2565071229b80d3c88,25,32),(0x3d59b1fd10d0364b67e,25,43),(0x2ecab5387d746deb294,25,47),(0x1579b97d68e02b2e416a,25,49),(0x232b1fca1812c4218be,25,58),(0x36d907eb833d695d1a10,26,34),(0x3dd0f09c811040280f24,26,36),(0x2e7644524ec6965ea24,26,43),(0x8b207d66ad3c9cbfd04,26,54),(0x28209874c22e6532a68,28,54),(0x49d6e5f7ef87d22a220c,29,36),(0xc42bb68abd0990afc2,29,40),(0x2e7ad821c5f58fdb248,29,44),(0x63881cbca601b5e3c84,29,46),(0x1a558707ea68860196b8,29,47),(0x223fa5b2183596b5de8c,29,53),(0xdeecb571492c6c168a8,29,54),(0x5ed44f9960d2011ad24,30,35),(0x694e6eb2aaf147d00a4,31,35),(0x8fb655b0df172a9fd90,32,35),(0x58875d7e9762716bd6,32,44),(0x1fe128445e8a37c773a,32,54),(0x6b3f076f2e3e63a1798,33,34),(0xfc3b1974026dd6e1ee,34,44),(0x869c25140833ed959cc,34,56),(0x117739d482b844eb02ba,34,57),(0xa399a103e5e45d60e0,35,39),(0x12029afd1309d5b63944,35,44),(0xed7d1f891ed11e1ebfa,35,55),(0x384b9a823b2d930ca930,36,49),(0x44f074a41e77fd788fc,36,59),(0x1fa8fb048c7d1d61d6f,38,52),(0x1ce21a81e55d02f816a,38,55),(0x54cc470a1f8e72f3dc,38,58),(0x11974170d2a55856187,39,44),(0x159b5480168b38a6d20,39,52),(0x18e8dd35fba29bba8e1,40,55),(0x1fa5e9f0f7ba1b1ea26,40,57),(0x7395b72b2f02b06825,40,58),(0x1e2c8623a1805eedfe3,42,54),(0xfbd66201c98fe9f697,42,57),(0x4a44707e1ed1bfd9f8,42,59),(0xfb05e76728bfb44000,42,60),(0x222b238dfb1903ef6f17,44,46),(0x14e8c41c889bfa40c02f,44,54),(0x709f68cd5b77f6d5015,46,52),(0x118f1c8c9688ee72e29e,46,55),(0x1ad8cb4a0a305f8f611c,46,57),(0x7db8561fcf6b6e0accb,46,58),(0x2197fe1ccfb244766c96,47,55),(0x14d3101e2439179046a8,47,57),(0x18803b860710c4871055,49,55),(0xfa5374b8e301eea736,56,57),(0x1c687a6f593064816c7e,57,60),(0x36c59d143e811954d432,58,58),(0x28a78aa0a066b39d2feb,59,60)]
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
theorem conclusion : AffineWireTree.Solves t14865 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14865

namespace W113Vega13.C00.N14866
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14866
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14866.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4342f2d49890047fce9f56,0x210010001111,[.raw 2 0x3df7f55 10 0x13b02013c0138012b06]⟩,⟨2,0x2c4c4dc59d5e66558202b0,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013c02]⟩,⟨2,0x63a438c6bc0c035c94c648,0x1210010001111,[.raw 2 0x1df7f55 10 0x13b0138012b06013c02]⟩,⟨2,0x4b19bc5cf2cb4a653cf302,0x110010001112,[.raw 2 0x35f7f57 10 0x13b02013c0139012b06]⟩,⟨2,0xb181ae655030c01c4c60e,0x120101011001,[.raw 2 0x37ddd7d 25 0x132020f3605340a31052f052e0f2b1e231e22021d08181915]⟩,⟨2,0x8a7ed9d6d5e46de91f7fc2,0x111021000011,[.raw 2 0x357dff5 23 0x13502053b053a05390538052f052e0a24041906181413]⟩,⟨2,0x49c64ef5a4e6e77cade316,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53b053a05390538052f052e0a24041906181413013502]⟩,⟨2,0x2c4950d60ab7844dbd25d8,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13102013c020304]⟩,⟨2,0x171c21b3d3755ca0b720d4,0x110102011001,[.raw 2 0x35dfd7d 10 0x132020134012c012b06]⟩,⟨2,0x36a21167d30c19f8431960,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,0x4db1d5f492c915184a0954,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x2275e897e673427339236c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013502]⟩,⟨2,0x117ac58cca0cdb96a6803e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x62d7f8fb6b4510b91ebc1c,0x112101010001,[.raw 2 0x35dddfd 10 0x13c0132013106013402]⟩,⟨2,0x41dbcccfa858bacfed504a,0x110101010021,[.raw 2 0x35dddfd 21 0x53b0539052f052e14240a23081d02191411013402]⟩,⟨2,0x351c97c0e6e159fe063644,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013202]⟩,⟨2,0x2c7eefcf49e5e61a4a1538,0x1001010101120,[.raw 2 0x1f7775f 21 0x13402053b0539052f052e14240a23081d02191411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14866.length) := [(0x145e74a8f0fc976ba691da8,13,36),(0x10cd297064c6b69302290d8,13,55),(0x11691c4337def782ff1d5be,13,59),(0xa3bc9604f75ffa05e837ce,14,46),(0x3effd5ddf181f90ed16e20,14,55),(0x16968a3647c4a8dbd05129c,15,36),(0x1ec9131ed087f79dcc85358,15,57),(0x5e494cae721d1013831a08,16,24),(0xb2b159f9324bad45c1ec10,16,47),(0x3eada133d559fa7fe32a46,16,49),(0x55f2d1c1defc550ba060a,16,57),(0xdd59076c8e19f81989c1a,16,59),(0x2447e7214f2a304071f7d8,17,56),(0x1cb0e37c1d4d0a114d4ee8,17,60),(0x1d443da9ff741371dd4102c,18,35),(0x50d7b4b22efa1198a44202,18,46),(0xaf84e3f45d1dcc948ba504,19,47),(0x4a9f07570dd76098cf436c,20,24),(0xa1206a4cebab7e9d88442a,20,47),(0xc419edd95d87ba77779496,21,43),(0x40e11442f7350cfa3e3580,21,55),(0x119de26c6fd8b04d24c282c,22,47),(0x6309d4da1e8e6b8d0c2f9e,22,49),(0x60cefb75a9d2a6deaa15c,22,59),(0x4ed2fe6ebec0a1e1423a1a,23,58),(0x42d63e167708038e0d38b4,24,24),(0x94d8fece3737439ae84540,24,25),(0x36e3d92a7dd55a160aa140,24,29),(0x789dff532d0434f59a290e,24,46),(0x944e0ed4e369228c25b8b0,24,52),(0x71fe5b60ce987a289f08cc,24,54),(0x1070253c7fb07e0890603a,24,60),(0x476a462f7c9b39668d98c8,25,25),(0xa00f4e8636a6759bc1382,25,41),(0x98741593c09c5567dcc768,25,49),(0x3932da9cb72aab5b379422,25,58),(0x5ecd34a500bd7596a9ec6c,26,36),(0x4529cf48145a37b0f3890,27,29),(0xa786dbf9b1dddca22ce1ac,27,46),(0x489867f0e24b54a4792ed18,29,36),(0x58cc0ce8e5b498790d55e,29,40),(0xb045a228e1e97536d041e,29,41),(0xc13d0d0d31424cb3c20f8,29,42),(0x5ea405e503764be0d67c78,29,44),(0xa2525ac09b6d37d40b7bc2,29,47),(0x2a101aa544c2e548dd78886,29,60),(0x14e2f3670532811c6421b84,31,34),(0x14f9f0fd77c66f04edf2e6c,31,47),(0x1048fd0fb315cb24296c394,31,49),(0x14ee4a875d3ee6998778c58,32,55),(0x285b2dc677d3523ca4c90f4,33,36),(0xb8f113f8e562b40ffbf244,33,47),(0x12b7a8bea92685495c6136,33,56),(0x432a393d2ab8a3a70070,35,39),(0x710f41ae0c22afcc04ea5a,35,42),(0x10c700ce2b796338f1699a,36,38),(0x15a8653984128e397758a7,38,52),(0x1d2047494d4fb986d9d0e6,38,54),(0x21eaedb5c57fd00dad7848,38,55),(0x127123f6bce52c902f100,39,49),(0x148d4df1d4031b7b328873,39,57),(0x8147fe13a389d0297873d,39,60),(0x2979a2c614cc8747da824b,40,50),(0x7edc2a7d6d08e02b563e,40,54),(0x11eac890f2a6edb386a903,40,55),(0x9c5027c56709a759fd228,40,58),(0xc8b5a4cc72c0e10d87192,41,49),(0x3adfa3f4de9629ef23f686,41,57),(0x1f4e33fa96c4d164543882,42,54),(0x141ca138e2ba9b820721da5,43,49),(0x7b89dbb8f8bb19feeaedd4,44,46),(0x8cdbad4177e9ccd2af984b,46,57),(0x1575078cc6a79f013a1be4c,49,55),(0xd2e5d4c9fd5cd194aa18de,51,56),(0x3586bbc326ed853b0193637,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14866 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14866

namespace W113Vega13.C00.N14867
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14867
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14867.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x130938fa476920aec78,0x211011000011,[.raw 2 0x3d75ff5 6 0x13502013802]⟩,⟨2,0x1c3da9027a54f0566f2,0x111021000011,[.raw 2 0x357dff5 21 0x135020a3905370a2f052e0a240a22021908181411]⟩,⟨2,0x11d4b435399ec2a68b2,0x2110010001111,[.raw 2 0x35f7f55 10 0x1380137013106013b02]⟩,⟨2,0xfdd85b16a81ee90c76,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,0x195c30d4de52a4bbb24,0x120101011001,[.raw 2 0x37ddd7d 25 0x132020f3b05341931142f052e1e231e22021d021806142815]⟩,⟨2,0x3717263ea5a2fce95fa,0x1000120111100,[.raw 2 0x1fdf55f 21 0xa3905370a2f052e0a240a22021908181411013502]⟩,⟨2,0x177af5fb1611b9ad8a0,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013b020304]⟩,⟨2,0x1af6225fbe1a01c64d6,0x110012001111,[.raw 2 0x35f7f55 8 0x137020204013b02]⟩,⟨2,0x124da0acba561390102,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,0x5451d6eae146ab92d8,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013202]⟩,⟨2,0x1cd4be44c6210c38aa6,0x110101010021,[.raw 2 0x35dddfd 21 0xa3905370a2f052e0a240a22081d02191411013402]⟩,⟨2,0xb1ffd59d0ff920ef9c,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0xfa079cb9c5c3770592,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x189b747355cbb9fd5ae,0x1001010101120,[.raw 2 0x1f7775f 21 0x134020a3905370a2f052e0a240a22081d02191411]⟩,⟨2,0x572ecd8a5ed5e8fa94,0x2011010000111,[.raw 2 0x3d77fd5 10 0x13102013b0138013706]⟩,⟨2,0xa22a84bef667cd10ec,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,0x8260f5f1036c3c264a,0x1021010000111,[.raw 2 0x1f77fd5 19 0x131020a3b0f37052e14220620021d0218140f]⟩,⟨2,0x17dc87852e71f335ff2,0x1001010201110,[.raw 2 0x1f77f57 12 0x13402013b0132012d022208]⟩,⟨2,0x24794b963a348a2032,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14867.length) := [(0xf64d918c6aa744c50c,13,29),(0x576810a27a15df2c75e,13,55),(0x1fb3a37f1a3ffb8aac0,14,49),(0x160ee4b50bc1f25589c,14,55),(0x7358aab6b29bf31e43c,15,36),(0x29ad471f664e91e5d84,15,55),(0x82a1207c8a25e7ed140,15,57),(0x9e34b5bb9ea6d00f40,16,24),(0x11328a2358f34d89f14,16,47),(0x3c6813c53fa24ad209c,16,49),(0x1c34438da5f4df486ac,17,54),(0x42a23409b9692802d20,18,29),(0x139acd684f968492b334,18,35),(0x1499fb1a670b73d4e3c,18,54),(0x1d6e0395a073e8bb320,20,47),(0x671be50f25a176e78c4,21,55),(0x3a890b015cface042c2,22,47),(0x4ec9c96a607eeb9b84,22,55),(0x94b3e1d757df90d74,22,56),(0x12b96c0f847cfb6b6e4,24,24),(0xae791bcbf9bee0d6fc,24,25),(0x486ed8e8a232b22a578,24,29),(0x13f2e92bb3bc63a239e4,24,36),(0x47ecc179cd8f2a80d62,24,52),(0x1b33f1a9e08d95950a4,25,25),(0x2c1c09e719d5aaeffdc,25,29),(0x1c58309707a771a579c,25,36),(0x946f6219412d14a4784,25,49),(0x5855429d6d3f6b84c56,25,57),(0x52f43098c38c7b2db64,25,58),(0xeeba89650ee1d294c68,26,34),(0xdb8f36900c29af0393c,26,36),(0x106d9c2093072dbe274,26,46),(0x1781627ccf0f4c0adb4,26,55),(0x5294b048f05d55db69a,26,56),(0x39041be51b69db17d6,27,55),(0x4ce6fa0c9c87b5ed9e,28,55),(0xb29e323e5a8c1b457c,29,29),(0x20a28026ec216606da00,29,36),(0x1958541ebbd34bd5dcc,29,47),(0x4327be86b8ee8d688a,29,53),(0xd06162373d30a4b56c,29,59),(0x973091e3827c7e51364,31,34),(0x217b353c319db3ad92c,31,49),(0x1059d1d254fbaa4eb8f4,32,36),(0x342bc6649c99ba2c1e8,33,34),(0x9a976a323dcc4dca7d0,33,36),(0xb95abcceb593640ddd4,33,47),(0x20c578d9a883ddb5ca6,33,55),(0x113ddb548d383ffb60c,34,38),(0x1da25c4c7e499ff060c,35,42),(0x1a19420653d49a1bbd,38,52),(0x11e8ce5aa8675a2a39d,38,55),(0x272f68661ca702cd76,39,52),(0x15c3d2e55b3979d480,39,54),(0x494ec7fb3a86d7be9b,40,49),(0x1b2c6dd65c2091bd9e,40,50),(0x69a1d996791651007,40,54),(0x4b79a9f645a25ebb13,40,55),(0x836ad9f5ab9b736d3d,40,57),(0xa21ca14dc5c7e826d5,42,49),(0xfd4e3b9d9e3aa628df,42,54),(0x775691211322f2df9,42,58),(0xcafca541afbc49bcca,43,58),(0x2d9886c0899b15afb5d,44,46),(0xbf1dcee7b756e770d0d,46,57),(0x22f6ea5e41847ae34bb,49,55),(0xe2386b59f4222aa445e,51,56),(0xa4ad87f08470f93fcfa,52,52),(0x22d7ed252915f0995fc,52,56),(0x9481d45a1701752af44,56,56),(0x11438eaec5024296b185,58,58),(0x11036892b4b78bb57523,59,59)]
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
theorem conclusion : AffineWireTree.Solves t14867 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14867

namespace W113Vega13.C00.N14868
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14868
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14868.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x427dc,0x120101011001,[.raw 2 0x37ddd7d 25 0x132020f3605340a31052f052e0f2b1e231e22021d08181915]⟩,⟨2,0x3c97c,0x111021000011,[.raw 2 0x357dff5 21 0x135020a3905370a2f052e0a240a22021908181411]⟩,⟨2,22691,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,46905,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,63501,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,69691,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013502]⟩,⟨2,31930,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013202]⟩,⟨2,0x21a32,0x1001010101120,[.raw 2 0x1f7775f 21 0x134020a3905370a2f052e0a240a22081d02191411]⟩,⟨2,0x1a1d7,0x110011000210,[.raw 2 0x35f5ff7 8 0x12f020139020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14868.length) := [(3269,0,0),(6895,0,1),(6766,0,2),(4161,0,3),(6516,0,4),(7547,0,5),(7265,0,6),(8257,0,7),(5680,0,8),(7646,0,9),(6436,0,10),(5910,0,11),(4608,0,12),(2960,1,1),(6115,1,2),(8170,1,3),(7869,1,4),(6332,1,5),(6495,1,6),(6000,1,7),(7522,1,8),(5641,1,9),(6261,1,10),(6971,1,11),(7097,1,12),(3205,2,2),(6799,2,3),(7676,2,4),(6363,2,5),(6692,2,6),(6903,2,7),(6724,2,8),(6493,2,9),(6218,2,10),(7144,2,11),(5820,2,12),(0x8f29f,2,58),(3689,3,3),(4481,3,4),(6564,3,5),(6006,3,6),(5846,3,7),(6872,3,8),(7626,3,9),(7697,3,10),(8101,3,11),(7515,3,12),(0x4c79fa,3,36),(2055,4,4),(7585,4,5),(7123,4,6),(6819,4,7),(5463,4,8),(7593,4,9),(7794,4,10),(5642,4,11),(7116,4,12),(3109,5,5),(6904,5,6),(7098,5,7),(6608,5,8),(6578,5,9),(6089,5,10),(6359,5,11),(6225,5,12),(3299,6,6),(7579,6,7),(6488,6,8),(6978,6,9),(6120,6,10),(5685,6,11),(6051,6,12),(3075,7,7),(6280,7,8),(5577,7,9),(6937,7,10),(5635,7,11),(7287,7,12),(3305,8,8),(7175,8,9),(7192,8,10),(7039,8,11),(7272,8,12),(2556,9,9),(6709,9,10),(6645,9,11),(7572,9,12),(0x3d3da,9,58),(2978,10,10),(7294,10,11),(6116,10,12),(3708,11,11),(8174,11,12),(2669,12,12),(0xa4fae,14,34),(0x3c15e,18,29),(0x90a1b,18,34),(0x155555,18,35),(0x2d0b5,18,46),(0x84906,18,47),(0x1ca1e,18,49),(0x329f7,18,52),(97383,18,54),(19498,24,29),(0x167eea,24,34),(0x1c9ce8,24,36),(0x3d66b,24,43),(24753,24,52),(0x8d74d,24,54),(98208,24,55),(0x76a92,24,57),(32358,24,58),(508,25,42),(62372,25,43),(2134,25,47),(0x2c5ce,25,49),(0x82a97,25,53),(0x298d5,27,58),(0x23e762,29,36),(2794,29,40),(0x70ab0,29,47),(0x1dc37,29,55),(0x1f6d7,29,58),(0x6c66f,32,36),(33028,32,55),(35031,33,58),(0x2b65b,34,43),(0x1b5e68,34,47),(0x2363a6,34,52),(0x28dc8e,34,54),(0x434629,34,55),(0x561d49,34,57),(0x64d790,35,36),(0xd50a2,35,53),(0x1d1958,36,46),(0x166d13,36,49),(0x37471,36,50),(0x2647c8,36,57),(4080,40,54),(24071,40,57),(21825,42,43),(59684,42,54),(0x93957,43,44),(0x7f3b3,43,47),(0x2364d,43,49),(0x7b4d6,43,52),(55823,44,54),(0xa824d,44,55),(0x3e78f,44,58),(0xa8718,46,52),(0x157d0f,46,55),(0x2b3e7,46,57),(0x280fbb,47,54),(0x2c73ee,47,55),(0x27ec03,47,57),(0x1fa7f8,49,55),(0x53fa0,49,57),(0x231db,50,55),(0x12e6ab,50,58),(0xf2b37,52,52),(76771,54,55),(0x65094,54,58),(0x5f9a0,55,57),(0x15631b,57,58),(0x9397a,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(489,![40,-28,35,-40,-5,12,11,-9,-29,-21,19,-2,-3]),(12492,![2,-2,1,4,1,-1,-1,2,1,-3,-1,-4,4]),(273,![8,29,17,-9,-40,-10,-15,12,-12,33,6,-21,24]),(899,![14,2,24,-23,-40,18,14,-29,-17,-17,33,-11,35]),(241,![33,-8,-2,-40,16,13,21,24,-14,-1,-12,-38,-22]),(34476,![3,-1,-2,1,0,3,-3,0,-2,-1,3,3,-4]),(610,![40,-27,-1,29,31,-12,0,-19,12,-33,-8,-8,25]),(401,![13,15,-18,-13,5,-38,40,-15,-15,-1,5,33,-8])]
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
theorem conclusion : AffineWireTree.Solves t14868 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14868

namespace W113Vega13.C00.N14871
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14871
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14871.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xbf44b2c6cc1ec602f62,0x120101011001,[.raw 2 0x37ddd7d 25 0x1320205390f360f31052e052b1e2314220219061802141915]⟩,⟨2,0xd32bc1f7ab4a636540c,0x110101010021,[.raw 2 0x35dddfd 23 0x53b05360532052e0a240a220221041d04191413013402]⟩,⟨2,0xa2a463646d77133f85a,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,0x14853d607e886e3b7184,0x1001010201110,[.raw 2 0x1f77f57 12 0x134020132012c012b022208]⟩,⟨2,0xa1ff0ad112ec74ecfc8,0x1001010101120,[.raw 2 0x1f7775f 23 0x13402053b05360532052e0a240a220221041d04191413]⟩,⟨2,0x2ce636558cc510b021e,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013202]⟩,⟨2,0xd5a690c6a488e56224a,0x110102011001,[.raw 2 0x35dfd7d 10 0x132020134012c012b06]⟩,⟨2,0x6deacc2f1c24c367bd6,0x1001012100110,[.raw 2 0x1f777d7 10 0x134012c012b06013202]⟩,⟨2,0x316d1ded2764875e7ae,0x1001010101210,[.raw 2 0x1f77777 10 0x1340201320131012c06]⟩,⟨2,0x24cce8eda0642bc8384,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x162e85cbb46f00122894,0x110020000111,[.raw 2 0x35fffd5 28 0x13b021e391e33322e01270a220220081e081c1e1928182217019b17]⟩,⟨2,0x10958ac4a8159f66e50e,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x3170c0f0a928cb2df52a,0x210010000111,[.raw 2 0x3df7fd5 19 0x13b0205390534052e02200218021304120f0f]⟩,⟨2,0xe225b4419533e09c70,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013502]⟩,⟨2,0x47a5bfed12d9f4f7cd4,0x110101210001,[.raw 2 0x35dddfd 12 0x132012c012b022208013402]⟩,⟨2,0x178c89145af43e9b796,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,0xa608ebf98e32ecc62ce,0x110021001011,[.raw 2 0x35fdf75 23 0x137020a3b0531052e142c142b1422021d101802131e13]⟩,⟨2,0x8c71a0b71d3410a43e,0x1001121111000,[.raw 2 0x1f5d57f 28 0x1e391e33322e01270a220220081e081c1e1928182217019b17013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14871.length) := [(0x2fae34789b4985574fbe,13,59),(0x23498df31bb049f01f6,17,52),(0x1f72aa791886489866e6,17,56),(0x3a5488add97955cbf80c,18,29),(0x9a5a1735000e9c94aee4,18,34),(0x519900ecee9dffe0e854,18,35),(0x7c0701bbc37d82fc1fd0,18,46),(0x226c1558157da4f6f26,18,57),(0xba31fa175c18266e508,19,29),(0xf66387d0a4733e2e618,19,52),(0x3c1669198bbd3febbf9c,19,54),(0x2c660aecb1bc490b8430,20,24),(0xead5585bd4cbba041e4,20,43),(0x22d39dd40b111677538,21,32),(0x453a967b2c131860854,21,36),(0xeb7e256943d3d1d8698,22,22),(0x518811333405c940344,22,32),(0x874db7cba8023cfd6,22,39),(0x147c829f82f4151f4520,22,55),(0x19f4974299117c823ee4,22,57),(0x2f15653a28f5452493d4,23,25),(0x28217cc59b41e2cde9c4,23,32),(0x435fecca1e86ffbbb18e,23,43),(0x13ff0ae74e6f967bfb78,24,29),(0x2ae08ac55f169c31a08,24,30),(0xeff790d0a737d72ed78,24,31),(0x4a45cd41228d5aaee144,24,36),(0x321c58e5b059f8663f8,24,41),(0x3fa80488025230bb456,24,43),(0x289b7357641f96f9cbf0,24,55),(0x133d7165c746ad61fa9c,25,25),(0xbc6496339fcc376ce10,25,29),(0x8d2ba1847f75a4197dc,25,31),(0x201727266c0bd50b4200,25,33),(0x56131045a2a1e8210ba6,25,49),(0x249c7a6494f3bc5b9c46,25,59),(0x14f14cb70377ccdc5c20,26,46),(0x6cecaa7111b591d59ee,26,54),(0xa4c279cdd78b9390d6ac,26,56),(0x39da920167ea4990a6d0,26,57),(0x3d816ba2dc8061f34e00,27,36),(0x23288a7d449b8852998,27,46),(0x5f6510ec5496b9162e,27,57),(0x750e478055d183e989c,29,29),(0x8a3776c3510b3c78f64,29,31),(0x12b45ac190b6998c4b14,29,57),(0x1887aaa0a4054b92c9c8,29,59),(0x86588f897cd9122504d0,31,34),(0x59c9de2591998f75a4a4,31,59),(0x3b899a75f223baa2998,32,32),(0x8df119ba86edb32cb444,33,36),(0x43fdef28aebe0c06f036,33,47),(0x22c4f4e344f3c7fef55a,33,54),(0x2e9207a9abbe72fa0d86,33,57),(0x31624b39e18ccf1301d6,33,59),(0x7b9d9498dd54443d2ca,35,39),(0xb8b52d1d1066d9da9e4,35,40),(0x173d1fc1a020b676dd7a,35,42),(0xd542d078981ba3bebee,36,38),(0x156055c744f4b542b56,36,41),(0x939947f6cd70ea1d90a,38,54),(0xa9375096380f57be5f8,39,49),(0xa7bd0c7943d12ff37bd,39,54),(0x8b7640b3d2bd120e162,40,50),(0x43d90f796f04addab34,40,59),(0xafa0cf392b70e8c9d41,41,49),(0x604d8080ab332a46159,41,54),(0x1e27a3332db90b009a8,41,59),(0x6a7441704d6cb5cf2e7,44,46),(0x122bf01523c7de2008b29,46,48),(0x1e8b64d27e9de99351b6,46,49),(0x6544e97f33067d648e7,48,57),(0x5242a1813d485e20c7fe,49,55),(0x19d4257a6b7e06e1760c,55,59)]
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
theorem conclusion : AffineWireTree.Solves t14871 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14871

namespace W113Vega13.C00.N14872
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14872
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14872.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x290da,0x120101011001,[.raw 2 0x37ddd7d 25 0x1320205390f360f31052e052b1e2314220219061802141915]⟩,⟨2,96289,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,30050,0x1021010000111,[.raw 2 0x1f77fd5 23 0x131020a3b0a3905370a32052e0a241e22082002191e13]⟩,⟨2,0x27016,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013202]⟩,⟨2,15231,0x1021010100110,[.raw 2 0x1f777d7 25 0x5390f360f31052e052b1e2314220219061802141915013202]⟩,⟨2,69949,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3ab58,0x110010002111,[.raw 2 0x35f7fd5 6 0x13a02013b02]⟩,⟨2,0x19e9b,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013b02]⟩,⟨2,17450,0x211011000011,[.raw 2 0x3d75ff5 6 0x13502013802]⟩,⟨2,76185,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,20314,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14872.length) := [(23385,0,0),(48237,0,1),(48033,0,2),(47670,0,3),(46114,0,4),(47483,0,5),(47416,0,6),(47186,0,7),(46530,0,8),(46192,0,9),(47722,0,10),(48272,0,11),(46912,0,12),(0xc17f2,0,25),(0x38a925,0,34),(0x3fdb8d,0,46),(0xf5209,0,47),(23886,1,1),(46407,1,2),(46556,1,3),(47260,1,4),(47119,1,5),(47166,1,6),(46833,1,7),(47938,1,8),(47677,1,9),(47870,1,10),(47676,1,11),(46233,1,12),(23940,2,2),(47406,2,3),(47976,2,4),(46947,2,5),(47815,2,6),(46108,2,7),(46777,2,8),(46849,2,9),(47558,2,10),(47560,2,11),(48788,2,12),(24028,3,3),(48282,3,4),(46682,3,5),(47326,3,6),(48439,3,7),(47257,3,8),(47306,3,9),(47024,3,10),(46966,3,11),(47041,3,12),(23265,4,4),(47912,4,5),(47043,4,6),(46915,4,7),(46789,4,8),(46951,4,9),(47283,4,10),(47386,4,11),(48718,4,12),(0x3f4a7,4,18),(0xd6569,4,58),(23660,5,5),(47489,5,6),(47776,5,7),(47794,5,8),(47944,5,9),(46851,5,10),(46710,5,11),(47014,5,12),(23758,6,6),(45965,6,7),(46799,6,8),(46836,6,9),(47641,6,10),(47698,6,11),(48573,6,12),(23390,7,7),(48058,7,8),(48353,7,9),(47925,7,10),(47149,7,11),(48232,7,12),(23954,8,8),(48009,8,9),(47016,8,10),(46896,8,11),(46548,8,12),(24117,9,9),(46735,9,10),(46507,9,11),(46895,9,12),(23691,10,10),(47736,10,11),(46005,10,12),(24053,11,11),(46337,11,12),(24218,12,12),(0x27396,16,49),(0x9ef3f,18,34),(0x6ce74,18,35),(0x51270,18,46),(0x760fe,22,47),(16311,22,49),(15201,23,25),(0xf12cf,23,34),(96536,24,29),(0xe6153,24,34),(0xaaab2,24,36),(0x83e5d,24,43),(0x6241b,24,46),(0x9d0c2,24,52),(0xb6838,24,54),(13783,24,55),(87798,24,57),(11606,25,25),(85845,25,29),(0x107ca0,25,36),(0x11808e,25,49),(0x2f066,25,50),(0x22415,25,53),(0x20b36,25,55),(0x30667,25,58),(0x3b05f,26,44),(0xb068f,26,56),(0xc2d74,26,57),(0x23103,26,58),(0x1a0b7,29,36),(907,29,40),(17400,29,42),(73083,29,47),(31772,29,56),(0x780e0,29,58),(0xa75c3,31,34),(33606,31,49),(0x191779,32,36),(0x4bcd2,33,36),(0xa9321,34,49),(0x2a071f,34,52),(0x25134e,34,58),(0x17b677,35,44),(0x64c60,35,49),(0x1ad251,35,57),(0x138b42,36,43),(0x12af96,36,47),(0xd5e15,36,49),(0x5d11a,36,50),(0x1007b3,36,54),(0x1caf34,36,58),(16101,40,54),(46399,42,49),(8361,42,54),(0x56e21,43,47),(0x109a14,47,48),(0xa847d,47,50),(0x98054,47,55),(0xb28a6,47,59),(0x259a4,48,49),(0x164690,49,52),(0x12d542,49,54),(0x155e22,49,55),(0x192eb9,49,58),(0x2f2584,54,56),(0x32b06b,54,57),(0x97889,54,58),(0x183261,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1b2d0,![0,4,0,1,2,-3,-1,-1,1,1,-4,2,1]),(126,![6,-21,38,3,17,-10,25,-18,-30,-29,-5,5,40]),(975,![14,-3,12,-25,33,-20,26,40,-2,-4,-23,-14,-36]),(679,![40,-23,-22,-8,26,-12,-5,-22,16,18,11,-4,10]),(2889,![7,-11,-1,40,6,-16,-16,20,-7,-7,10,6,-6]),(2154,![31,24,0,-13,-16,-13,8,-21,-12,-30,27,40,-36])]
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
theorem conclusion : AffineWireTree.Solves t14872 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14872

namespace W113Vega13.C00.N14873
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14873
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14873.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3f85e,0x120101011001,[.raw 2 0x37ddd7d 27 0x13202143a053905341e31142f052e142328220220021a06142d17]⟩,⟨2,26107,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,87742,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x301a2,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013202]⟩,⟨2,0x2f04f,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013a020304]⟩,⟨2,39412,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013a02]⟩,⟨2,43199,0x2110010001111,[.raw 2 0x35f7f55 10 0x1380137013106013a02]⟩,⟨2,64791,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013502]⟩,⟨2,88942,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14873.length) := [(15401,0,0),(31407,0,1),(31501,0,2),(31304,0,3),(0x233023,0,4),(31610,0,5),(31198,0,6),(31287,0,7),(31184,0,8),(31237,0,9),(31002,0,10),(31141,0,11),(31325,0,12),(0x5e311,0,25),(0x17f1a2,0,34),(0x3d00ac,0,35),(0x1ac88d,0,46),(0x5fb1ea,0,47),(0xa2611,0,58),(15634,1,1),(31077,1,2),(30874,1,3),(31101,1,4),(31551,1,5),(31490,1,6),(31042,1,7),(31221,1,8),(31160,1,9),(31299,1,10),(31138,1,11),(31356,1,12),(0x47792,1,49),(15565,2,2),(31327,2,3),(31385,2,4),(30982,2,5),(31252,2,6),(31302,2,7),(31309,2,8),(31229,2,9),(31481,2,10),(31328,2,11),(31172,2,12),(15931,3,3),(31525,3,4),(30594,3,5),(30935,3,6),(31611,3,7),(31319,3,8),(31358,3,9),(31645,3,10),(31432,3,11),(31001,3,12),(15628,4,4),(31180,4,5),(31085,4,6),(31358,4,7),(31205,4,8),(31309,4,9),(31389,4,10),(31241,4,11),(31191,4,12),(0x30efb,4,18),(0x1f0c8,4,36),(0x193437,4,55),(15750,5,5),(31586,5,6),(30966,5,7),(31255,5,8),(31200,5,9),(30994,5,10),(31201,5,11),(31371,5,12),(15694,6,6),(31079,6,7),(31186,6,8),(31236,6,9),(31034,6,10),(31158,6,11),(31389,6,12),(15646,7,7),(31286,7,8),(31306,7,9),(31496,7,10),(31429,7,11),(31228,7,12),(15598,8,8),(31260,8,9),(31271,8,10),(31233,8,11),(31299,8,12),(15608,9,9),(31310,9,10),(31247,9,11),(31202,9,12),(15572,10,10),(31338,10,11),(31153,10,12),(15600,11,11),(31204,11,12),(15619,12,12),(0x1dd93,18,26),(0x19aea,18,29),(0x10e3e8,18,34),(42288,18,46),(68641,22,49),(15976,24,26),(0x2e44f,24,29),(0x10a4e7,24,34),(0xba845,24,36),(0x474eb,24,47),(0x305f4,24,52),(0x78cc7,24,55),(0x678d9,24,56),(0x222ba,24,57),(37009,25,29),(0x4f9ac,25,49),(0x224d4,25,50),(0x24836,25,54),(0x2a556,25,58),(0xbd008,26,36),(0x40b83,26,49),(0x69f7d,26,57),(0x66043,27,34),(0x2a660,27,49),(0x23b42,29,36),(353,29,42),(0x265dd,29,55),(68115,29,57),(0x3e1fc,30,49),(0xd7210,31,34),(0x4a6aa,31,47),(0x4ef2c,31,49),(0x15440a,32,36),(0x557eb,32,57),(0x989b8,33,36),(0x7853e,33,56),(0x5a7c0,33,57),(0x449d3,34,34),(0xe56ca,34,49),(0x213320,34,52),(0x1704bf,34,55),(28914,36,44),(0x1e9613,36,49),(0x98dd5,36,50),(0x4937a,36,58),(7421,42,49),(28101,42,54),(0x87030,46,52),(0x6841a,46,55),(0x6cc2b,47,48),(0xdb4df,47,49),(0x730fc,47,50),(0xe255d,47,55),(0x17ddfa,49,52),(64420,49,54),(0x199d6,50,56),(98954,52,54),(0xd8e42,52,57),(0xafd86,52,58),(0x2d9fa,53,58),(0xf31ad,54,56),(0x1d6259,54,57),(0x8af1c,54,58),(0x7ddb9,55,58),(0x9a819,56,56),(0xaa2b3,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1443,![8,34,3,-2,26,-26,-4,5,7,8,-40,11,-5]),(1253,![4,2,5,13,-2,-1,-12,-40,-10,13,3,26,27]),(65438,![2,-1,4,-2,2,2,-1,0,-3,-3,0,2,-2]),(794,![8,20,-10,-40,-13,31,20,-19,-3,-5,-18,-10,11]),(4530,![40,-12,-26,-13,14,-20,12,-9,5,-4,19,5,-4])]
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
theorem conclusion : AffineWireTree.Solves t14873 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14873

namespace W113Vega13.C00.N14877
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14877
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14877.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,83940,0x1002100111100,[.raw 2 0x1fdf55f 8 0x137020304013502]⟩,⟨2,47338,0x120101011001,[.raw 2 0x37ddd7d 27 0x132020f3a19390f3719341431142b01263c233c220414080d4b17]⟩,⟨2,0x32119,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,35126,0x110102011001,[.raw 2 0x35dfd7d 10 0x132020134012c012b06]⟩,⟨2,37262,0x1001100111200,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,46040,0x110012000110,[.raw 2 0x35f7fd7 17 0x12f020539053202190218021604120a0d]⟩,⟨2,47475,0x1021010100110,[.raw 2 0x1f777d7 27 0xf3a19390f3719341431142b01263c233c220414080d4b17013202]⟩,⟨2,0x24b5d,0x20101000110,[.raw 2 0x3fddfd7 34 0x1390201fa3801f02e0f2801fa2301e622081c681a041604120410080f080d038b19]⟩,⟨2,0x2877a,0x110210000110,[.raw 2 0x35f7fd7 17 0x13a020539053202190218021604120a0d]⟩,⟨2,15225,0x120100111100,[.raw 2 0x37df55f 14 0x13a01370132022302030a012b02]⟩,⟨2,0x24159,0x112011000011,[.raw 2 0x35f5ff5 8 0x135020137020304]⟩,⟨2,18594,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14877.length) := [(1145,0,0),(1171,0,1),(1321,0,2),(1422,0,3),(1512,0,4),(1835,0,5),(1752,0,6),(1565,0,7),(1565,0,8),(1788,0,9),(1619,0,10),(1955,0,11),(1542,0,12),(0x4337c4,0,35),(0x1b7519,0,46),(0x610a7,0,50),(0x1cec8c,0,56),(1445,1,1),(1734,1,2),(1777,1,3),(3365,1,4),(1273,1,5),(1161,1,6),(1716,1,7),(1815,1,8),(777,1,9),(236,1,10),(1856,1,11),(997,1,12),(605,2,2),(1777,2,3),(723,2,4),(1316,2,5),(1796,2,6),(1598,2,7),(995,2,8),(2145,2,9),(2732,2,10),(1695,2,11),(2335,2,12),(873,3,3),(2094,3,4),(1702,3,5),(1455,3,6),(1463,3,7),(1701,3,8),(1510,3,9),(1031,3,10),(1350,3,11),(1464,3,12),(0x90a04,3,34),(0x42dfd,3,46),(0x1f2598,3,58),(1525,4,4),(1030,4,5),(1445,4,6),(1845,4,7),(641,4,8),(1490,4,9),(959,4,10),(2147,4,11),(1890,4,12),(916,5,5),(1774,5,6),(1414,5,7),(1189,5,8),(2154,5,9),(2107,5,10),(1420,5,11),(2176,5,12),(817,6,6),(1526,6,7),(1912,6,8),(1551,6,9),(1557,6,10),(1549,6,11),(1391,6,12),(974,7,7),(1787,7,8),(1317,7,9),(1410,7,10),(1789,7,11),(1269,7,12),(420,8,8),(2083,8,9),(2919,8,10),(1823,8,11),(2357,8,12),(801,9,9),(1199,9,10),(1133,9,11),(1360,9,12),(720,10,10),(1142,10,11),(735,10,12),(0x1d0eff,11,11),(958,11,12),(0x56274,11,25),(0x9907b,11,29),(0x6f60b3,11,35),(0x48b10,11,46),(0x20e7d6,11,50),(573,12,12),(0x79c17,18,35),(0x88761,18,46),(0x7a85f,18,47),(0x6f530,18,49),(0xa0004,18,50),(0x8e5bf,18,55),(0x51244,18,57),(0xa4dbb,18,58),(60260,19,35),(0x5d25c,23,34),(0x9c6a7,24,34),(0x2f0dc,24,52),(44680,24,58),(34678,25,53),(21560,26,52),(0x49765,26,58),(0x3a14c,29,47),(0x62032,34,35),(93567,34,40),(0xa4a34,34,45),(0x3d1295,34,47),(0x467a39,34,52),(0xb7acf,34,56),(0x5c5870,35,36),(0xcd310,35,43),(0x177608,35,48),(0x26a81a,35,53),(0x80369,35,54),(0x12d7b6,35,58),(0x193f3d,36,46),(0x485291,36,50),(0x3a5800,36,55),(0x34b12c,36,56),(0xe0808,36,57),(21863,40,46),(20032,40,49),(22897,40,50),(70662,40,57),(0x747ff,43,47),(0x2d198,43,53),(1365,44,50),(0x2aee8,44,57),(0x96461,45,46),(0x28679d,46,52),(0xff2d5,46,53),(0x109553,47,49),(0xa36fc,47,57),(0x1e7d5,49,52),(0xa01f2,49,53),(0xa75fa,49,56),(0x95288,49,58),(0x444f7,50,50),(79127,52,52),(0x9db4d,52,55),(0x193af1,52,58),(0x22c85,55,58),(0x14623e,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(379,![8,-40,10,-9,-39,12,7,-4,11,11,23,-8,2]),(20073,![3,1,2,-3,0,1,1,-4,0,-2,-1,4,4]),(834,![33,-5,-33,-23,3,7,2,40,7,-29,4,-1,7]),(25,![3,-24,30,-11,20,17,-9,-4,38,-20,-40,-10,-34]),(1898,![10,-12,-34,-9,10,8,2,-13,8,40,-15,28,-12]),(41021,![0,4,4,4,2,-1,-1,-2,-2,-2,-3,2,1]),(934,![22,15,-1,-13,-22,8,8,-40,-11,6,32,15,8]),(253,![35,-7,-16,-12,18,1,3,9,2,0,-16,40,-22]),(4866,![24,-23,-16,19,20,40,-1,-24,-17,36,-33,-27,28])]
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
theorem conclusion : AffineWireTree.Solves t14877 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14877

namespace W113Vega13.C00.N14878
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14878
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14878.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x49735,0x110102000110,[.raw 2 0x35dffd7 8 0x13602013a020704]⟩,⟨2,94838,0x1002100111100,[.raw 2 0x1fdf55f 8 0x137020304013502]⟩,⟨2,99196,0x120101011001,[.raw 2 0x37ddd7d 27 0x1320219390f37193414310f2f142b01261e235a220414080d4b17]⟩,⟨2,0x1a34f,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,22582,0x1001100111200,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,50629,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013202]⟩,⟨2,63678,0x110110200110,[.raw 2 0x35d7fd7 23 0x19381e3605351e2f01293c2478220a1e0c185513013a02]⟩,⟨2,0x2a9f4,0x112011000011,[.raw 2 0x35f5ff5 8 0x135020137020304]⟩,⟨2,15803,0x110010201110,[.raw 2 0x35f7f57 16 0x12f0222020306013a01370135022408]⟩,⟨2,17886,0x1001102110001,[.raw 2 0x1f5f5fd 14 0x13a01370135022408012f020304]⟩,⟨2,12745,0x1001102111001,[.raw 2 0x1f5f57d 25 0xf3a053905370a240221021d06170216021406122315012f02]⟩,⟨2,39867,0x1001101210001,[.raw 2 0x1f5ddfd 16 0x13a01370135022408012f0222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14878.length) := [(12181,0,0),(24596,0,1),(24632,0,2),(23984,0,3),(24168,0,4),(24113,0,5),(24103,0,6),(23090,0,7),(23535,0,8),(23480,0,9),(23715,0,10),(24383,0,11),(24347,0,12),(11730,1,1),(24638,1,2),(23648,1,3),(23166,1,4),(24458,1,5),(24434,1,6),(23080,1,7),(23965,1,8),(23608,1,9),(24161,1,10),(24117,1,11),(24403,1,12),(0x18dfc9,1,34),(12288,2,2),(23886,2,3),(24174,2,4),(24271,2,5),(24233,2,6),(23072,2,7),(23324,2,8),(23235,2,9),(23689,2,10),(24370,2,11),(24441,2,12),(11929,3,3),(23722,3,4),(24033,3,5),(24023,3,6),(24050,3,7),(24110,3,8),(24071,3,9),(24149,3,10),(23882,3,11),(23947,3,12),(0x2063bc,3,46),(0xacd53,3,55),(11592,4,4),(24234,4,5),(24226,4,6),(23682,4,7),(24306,4,8),(24133,4,9),(24333,4,10),(23913,4,11),(24107,4,12),(12004,5,5),(23971,5,6),(23567,5,7),(23751,5,8),(23749,5,9),(23762,5,10),(24162,5,11),(24133,5,12),(11983,6,6),(23619,6,7),(23718,6,8),(23732,6,9),(23796,6,10),(24198,6,11),(24105,6,12),(12678,7,7),(24756,7,8),(24847,7,9),(24287,7,10),(23325,7,11),(23285,7,12),(12055,8,8),(24271,8,9),(23986,8,10),(23740,8,11),(23611,8,12),(12231,9,9),(24103,9,10),(23661,9,11),(23608,9,12),(11918,10,10),(23894,10,11),(23798,10,12),(12111,11,11),(24264,11,12),(0xaa437,11,13),(0x2260c,11,29),(0x442ed,11,35),(0x8bfeb,11,44),(0x165df0,11,46),(0x11c04b,11,50),(0xc1df6,11,56),(0x11cf00,11,58),(12139,12,12),(18344,13,46),(0x3485c,13,56),(0x9ce56,14,34),(0x1dd61,14,56),(0x7a2f0,14,57),(0xa3c9e,16,34),(0xe2e49,18,47),(0x21efb,18,49),(0x33d63,18,50),(0xcc57f,18,55),(0x222ca,18,57),(0xbf01e,24,34),(0xaf2db,24,36),(5595,24,52),(0x3bb0e,24,57),(63165,25,46),(0x3270a,26,34),(38365,26,52),(9623,29,40),(0x9f3a1,29,47),(0x58a6b,29,58),(0x12ceb9,31,34),(77096,34,39),(0xab4ed,34,44),(6823,34,47),(0x3e060,34,52),(0x1d21a4,34,54),(0x16b4d8,34,56),(0x1968c3,35,53),(37984,36,40),(0x7e319,36,46),(0x7891a4,36,47),(0x8eeda,36,49),(0x54fdfe,36,50),(0x297a7a,36,55),(0x213f6a,36,56),(0x140594,36,57),(0x3e08ae,36,58),(37294,40,46),(18112,40,53),(17413,40,57),(0x4eccb,43,46),(0x806bc,43,56),(0x1ee3fc,45,46),(0xd6e4b,45,56),(0x82add,46,47),(0x1d6157,46,52),(0x51068,46,53),(0x22ae98,47,52),(0x89b47,47,54),(0x2ad9fd,47,56),(0x29ef06,47,57),(0x1c846,49,52),(17901,49,56),(0x98255,50,50),(0x17301f,50,54),(0x69e8e,50,55),(0x2307e,50,58),(0x3ad54,51,55),(74883,53,55),(0x1b8fb5,53,58),(0x60011,54,56),(0xd9a8d,55,57),(0x6ee12,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(742,![9,-38,10,-14,-40,12,12,-10,14,6,17,-5,5]),(0x1c755,![2,2,3,0,0,1,1,-4,-2,-2,-1,2,2]),(99,![24,19,28,-4,1,11,11,-40,-18,-23,-7,17,18]),(2775,![28,-6,-40,-18,8,15,15,17,-24,-10,12,4,7])]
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
theorem conclusion : AffineWireTree.Solves t14878 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14878

namespace W113Vega13.C00.N14881
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14881
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14881.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x3b0f3,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,0x3889a,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013202]⟩,⟨2,0x3396c,0x210101000110,[.raw 2 0x3dddfd7 6 0x13602013902]⟩,⟨2,81690,0x1002100111100,[.raw 2 0x1fdf55f 8 0x137020304013502]⟩,⟨2,0x1ffd9,0x120100111100,[.raw 2 0x37df55f 12 0x13a01370132022308012b02]⟩,⟨2,23490,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020137020304]⟩,⟨2,78994,0x112011000011,[.raw 2 0x35f5ff5 8 0x135020137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14881.length) := [(17022,0,0),(34833,0,1),(36197,0,2),(34270,0,3),(33052,0,4),(36320,0,5),(32901,0,6),(34632,0,7),(33628,0,8),(33807,0,9),(33650,0,10),(33922,0,11),(34910,0,12),(0x1a9395,0,46),(0xcbd79,0,50),(17114,1,1),(33743,1,2),(34426,1,3),(34687,1,4),(33568,1,5),(34945,1,6),(34241,1,7),(34493,1,8),(34211,1,9),(34996,1,10),(34476,1,11),(34097,1,12),(16598,2,2),(34408,2,3),(34782,2,4),(33333,2,5),(35529,2,6),(33947,2,7),(34512,2,8),(33259,2,9),(35910,2,10),(34679,2,11),(33872,2,12),(17218,3,3),(34325,3,4),(34356,3,5),(34324,3,6),(34408,3,7),(34309,3,8),(34461,3,9),(34378,3,10),(34309,3,11),(34425,3,12),(0x1a34f7,3,57),(17186,4,4),(34711,4,5),(33822,4,6),(34618,4,7),(34458,4,8),(35292,4,9),(33371,4,10),(34243,4,11),(34566,4,12),(65288,4,59),(16916,5,5),(35372,5,6),(33888,5,7),(34530,5,8),(33105,5,9),(35683,5,10),(34730,5,11),(33975,5,12),(16633,6,6),(34746,6,7),(34111,6,8),(35125,6,9),(33124,6,10),(34025,6,11),(34803,6,12),(17118,7,7),(34498,7,8),(34334,7,9),(34652,7,10),(34460,7,11),(34222,7,12),(17246,8,8),(34955,8,9),(33728,8,10),(34335,8,11),(34461,8,12),(17691,9,9),(34297,9,10),(34611,9,11),(34124,9,12),(16835,10,10),(33911,10,11),(34843,10,12),(17156,11,11),(34491,11,12),(17118,12,12),(0x737c3,14,34),(0x40ba3,17,36),(43955,18,25),(0x110235,18,34),(0x2625b,18,36),(11402,18,40),(0x42932,18,43),(0x91324,18,47),(0x1fd68,18,50),(0x73bc0,18,55),(0x43ace,18,57),(0x19304,23,46),(0x214a3,24,25),(0x1adfb0,24,34),(0x1a43aa,24,36),(0x6a458,24,52),(0x32955,24,59),(73033,25,35),(0x1f414,25,44),(3355,25,50),(0x52e8a,25,53),(8778,27,59),(0x790c9,29,35),(22701,29,47),(5021,29,57),(0x2b2ce,29,59),(82248,31,46),(0x4f6c1,32,59),(0x21b04,33,59),(0x5e482,34,35),(0x64619,34,44),(0x122d8d,34,45),(0x2b3417,34,47),(0x358e0b,34,52),(0x5eea6,34,56),(0xab962,34,57),(0x47c901,35,36),(8094,35,40),(0x37f84b,35,50),(0x14d97f,35,53),(0xeb3a4,35,55),(0x51567,36,46),(0x13a819,36,47),(0x300cc7,36,50),(0x369ac,36,53),(0x13ee13,36,55),(0x19bd37,36,56),(0x3a6cb,36,59),(3326,40,55),(0x55c42,43,46),(0xdada9,43,54),(56951,43,55),(0x46012,43,56),(0x14cd53,43,59),(0x165892,44,50),(56218,45,59),(0x22e811,46,52),(0x73329,46,53),(0xcccb7,46,54),(0x52588,47,52),(0xb8eeb,47,53),(0x11d317,47,59),(0x87dad,49,52),(0x157294,49,53),(84939,49,56),(0x7ba9f,49,59),(0x52f7e,50,50),(0xdd11f,50,55),(0x2b7d28,50,59),(0x1ef19,51,57),(0x4df89,52,57),(0x28c5e,53,57),(0xdd589,55,59),(46643,57,57),(33886,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(70162,![2,4,2,0,4,-3,0,0,-3,-3,-4,3,3]),(2004,![36,-4,18,-1,-22,26,-9,-4,-15,-40,18,-3,3]),(11402,![1,1,0,-3,-1,0,-1,-1,-2,3,1,4,-1]),(64,![10,-27,-9,-27,17,32,2,-11,26,-10,-40,20,-10]),(5357,![37,-18,-40,2,21,-35,35,-11,11,-14,33,11,-13])]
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
theorem conclusion : AffineWireTree.Solves t14881 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14881

namespace W113Vega13.C00.N14882
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14882
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14882.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,80472,0x120101011001,[.raw 2 0x37ddd7d 34 0x13202193b018c373234463101a52f192e782b012601b42302a2223614080d02de19]⟩,⟨2,0x66c37,0x110101000120,[.raw 2 0x35ddfdf 12 0x13602013b01390134022408]⟩,⟨2,68871,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,64507,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013202]⟩,⟨2,17037,0x1021010100110,[.raw 2 0x1f777d7 34 0x193b018c373234463101a52f192e782b012601b42302a2223614080d02de19013202]⟩,⟨2,36417,0x1001010101120,[.raw 2 0x1f7775f 10 0x13402013b0224020b06]⟩,⟨2,39429,0x1002100111100,[.raw 2 0x1fdf55f 8 0x137020304013502]⟩,⟨2,47660,0x1001100111200,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,0x1aeb3,0x112011000011,[.raw 2 0x35f5ff5 8 0x135020137020304]⟩,⟨2,49323,0x120100111100,[.raw 2 0x37df55f 12 0x13a01370132022308012b02]⟩,⟨2,41233,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,23872,0x120110001110,[.raw 2 0x37d7f57 12 0x13a0201370132012b022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14882.length) := [(8278,0,0),(16309,0,1),(16652,0,2),(16941,0,3),(16396,0,4),(17157,0,5),(16958,0,6),(17338,0,7),(17680,0,8),(17344,0,9),(17283,0,10),(16496,0,11),(16562,0,12),(8076,1,1),(16708,1,2),(16821,1,3),(16335,1,4),(17093,1,5),(16919,1,6),(17432,1,7),(17989,1,8),(17519,1,9),(17222,1,10),(16463,1,11),(16492,1,12),(8261,2,2),(16764,2,3),(16492,2,4),(17218,2,5),(17118,2,6),(17170,2,7),(17004,2,8),(17326,2,9),(17470,2,10),(16438,2,11),(16445,2,12),(0x5e7912,2,34),(8481,3,3),(16741,3,4),(17088,3,5),(17019,3,6),(17052,3,7),(16951,3,8),(17021,3,9),(17139,3,10),(16783,3,11),(16819,3,12),(0x23b30e,3,46),(0x25f448,3,57),(8196,4,4),(17189,4,5),(17098,4,6),(17350,4,7),(17514,4,8),(17578,4,9),(17299,4,10),(16432,4,11),(16496,4,12),(8381,5,5),(16807,5,6),(16848,5,7),(16896,5,8),(16614,5,9),(16677,5,10),(17255,5,11),(17249,5,12),(8434,6,6),(16914,6,7),(17122,6,8),(16884,6,9),(16721,6,10),(17140,6,11),(17124,6,12),(8315,7,7),(16380,7,8),(16554,7,9),(16774,7,10),(17254,7,11),(17209,7,12),(7737,8,8),(16449,8,9),(16903,8,10),(17310,8,11),(17282,8,12),(8262,9,9),(16469,9,10),(17506,9,11),(17402,9,12),(8263,10,10),(17387,10,11),(17356,10,12),(8209,11,11),(16438,11,12),(0x212848,11,50),(8233,12,12),(0x16f792,12,52),(0x42220,14,34),(0x339a0,14,36),(0x31e77,14,43),(0x3abcd,14,46),(0x161120,17,34),(51087,17,46),(70245,18,29),(0x49314,18,43),(0x366c2,18,46),(0x65a88,18,47),(0x27997,18,49),(0x6fca1,18,53),(0x52123,18,54),(0xb4e7b,18,55),(29270,21,46),(34076,22,34),(0x8578c,23,46),(0x59d64,24,34),(29478,29,35),(0xae590,29,47),(9224,31,46),(0x5950c,32,36),(0x15a442,34,35),(0x10a2f2,34,47),(0x18c38b,34,49),(0x18aa09,34,50),(0x1f0b90,34,52),(0x702511,35,36),(0x8d7de,35,43),(0x42c02,35,46),(0x37849b,35,53),(0x2bf8a8,35,57),(0x2ad87,36,40),(0x2620bf,36,47),(0xfb89c,36,49),(0x337cb8,36,50),(0x234a56,36,54),(0x1be58c,36,55),(0x187fb8,36,56),(2885,40,49),(21942,40,53),(69484,40,54),(10455,40,56),(2891,43,47),(17981,43,53),(0x19903,43,55),(0x9b197,43,56),(0x5f14f,45,46),(0x8ff46,46,47),(0x5ab55,46,52),(0x7c533,46,59),(0xe5ab3,47,49),(0x160bf3,47,52),(0x6468b,47,57),(0xc0553,47,58),(0x5a799,49,53),(0x435e9,49,54),(0xe1312,49,56),(0x1c29d,50,55),(0x454fc,50,56),(0x75488,50,57),(0x647bb,52,52),(0x4fdf9,53,53),(0x809e0,53,55),(0xe018d,54,54),(57938,54,55),(0xc8bd8,54,58),(0x7df3b,55,58),(0x1ea28,56,58),(0x84f33,57,57),(0x9b30f,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(601,![31,39,24,7,34,-15,-5,-24,-40,-32,-22,31,28]),(681,![29,-8,11,26,-25,14,-13,10,4,-40,25,-10,-2]),(1799,![6,16,-23,-7,-3,15,16,-8,-40,6,23,-14,-15])]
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
theorem conclusion : AffineWireTree.Solves t14882 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14882

namespace W113Vega13.C00.N14883
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14883
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14883.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3518da5dd8569d8,0x110102000110,[.raw 2 0x35dffd7 25 0x136020a3a053905320a2f052b0a23021a0218061714031915]⟩,⟨2,0x90590053aed4d8,0x210101000110,[.raw 2 0x3dddfd7 6 0x13602013902]⟩,⟨2,0x11a099be7495088,0x1001012111001,[.raw 2 0x1f7757d 25 0xa3a053905320a2f052b0a23021a0218061714031915013602]⟩,⟨2,0x15b9d089844eb20,0x112101010001,[.raw 2 0x35dddfd 10 0x1370135013206013402]⟩,⟨2,0x5a9251c96a9270,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,0x10ab3ea6b28afe8,0x120101011001,[.raw 2 0x37ddd7d 27 0x132020f3705340a31142f052e0f2b1e231e22021d021806142817]⟩,⟨2,0x12ff1cb3a580550,0x1002010101110,[.raw 2 0x1ff7757 10 0x1340201370135013206]⟩,⟨2,0x9ca33e9a66bb70,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013202]⟩,⟨2,0x3caf06b3c36180,0x1001100111200,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,0x18806d48065ab88,0x110110201110,[.raw 2 0x35d7f57 21 0x52f1422021f021e021d021802100a030f11013a02]⟩,⟨2,0xf6319efdaf9e68,0x112011000011,[.raw 2 0x35f5ff5 8 0x135020137020304]⟩,⟨2,0xbf9e6ea5fb8f8,0x1001010100112,[.raw 2 0x1f777d7 12 0x13a01380134022408013202]⟩,⟨2,0x5b1c58a0cba560,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,0x274f694b833a38,0x1001102110001,[.raw 2 0x1f5f5fd 23 0x143a05371424021d021b0217021402121911012f020304]⟩,⟨2,0xb14c795c76b38,0x1001101210001,[.raw 2 0x1f5ddfd 25 0x143a05371424021d021b0217021402121911012f0222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14883.length) := [(0x19bea4ffa4a9e108,1,47),(0xa395f7dba26d4c0,14,34),(0x44fd367ffd4c108,14,49),(0xfc904b284f7120,16,34),(0x20e13ea456e7d84,16,46),(0x862544b36a0100,16,47),(0x799e9c45f88c8,16,49),(0x86bd7239d46698,16,56),(0x2ee5bf377c5a3c0,17,34),(0x274420725f71388,17,54),(0x26431ed17f029d0,18,55),(0x4ebdcbb228efa08,19,46),(0x246e100a6ac1e28,19,47),(0x31dba7173dcac20,19,56),(0x485b4e63808c958,19,58),(0x3dafa5ef7945370,22,34),(0x61b9fe49a78920,24,24),(0x14eca3c7870cff0,24,43),(0x326b1cfc187e0d0,24,54),(0x5a7940c04df920,24,55),(0x3cc0393a53ca8,25,56),(0x176cbc19674da0,26,26),(0xfaac9c32ff246a,26,46),(0x8287397e00cc80,26,52),(0x65da7b7917fb918,26,57),(0x3b484abdd217b70,29,56),(0x11567b09f7f59e0,29,57),(0x4ad012a4528c388,29,58),(0x1224fb369f65e48,30,46),(0xcb98ba6811a2d30,31,34),(0x4eca7a5a605ade0,31,46),(0x6c51e5cac316738,31,49),(0x253735571ec59c0,31,58),(0x3de58148e6a0f40,32,34),(0xe588242db175370,32,36),(0xf097c2c1cdfca0,32,56),(0x4b0cd00f8f3b2b0,33,36),(0x4cda4c7c3f35adc,33,46),(0x2bedaf556cb1bb8,33,56),(0x6900d9a788b04c8,33,57),(0x71793d02e07900,34,38),(0x13277774550528,34,39),(0x4a08d0a6e2f350,34,52),(0x18da20739c75d708,34,56),(0x45781a98b2d34c8,34,57),(0x97fdcba6d77fdc0,35,52),(0x2716a69942678d0,36,49),(0x8bb7f8641867058,36,50),(0xa48afdb863f9260,36,55),(0x12dad920c76f19c8,36,56),(0x1557d519db6c2708,36,58),(0xc0e6a1decaa30,38,54),(0x2de99d00b9735,39,46),(0x1033cd1e884e78,40,40),(0x35f225f810e50,40,43),(0x1b37d3a7ed5648,40,53),(0x1f91b1dffaed20,41,56),(0x354f26202def306,43,47),(0x292f81def88e038,43,58),(0x25033638c521118,44,54),(0xe747d321255c96,46,48),(0x432ee4066442787,46,52),(0x3a83749621d6102,46,56),(0x3f0c5d268f44378,46,57),(0x159d2a41e7e0546a,47,48),(0x7a6aa60aea3016c,47,51),(0x368df1097a9a87e,47,52),(0xbfe0ba3d8089e9a,47,53),(0x21dcc4d84c8002e,47,57),(0x21192590bb382434,50,54),(0x22b37a5d0f9de4c,52,52),(0x482100d13da9bb4,52,55),(0x7cfca656fc1784,53,58),(0x14aaf67499a87de8,54,55),(0x165bf3dc4c30a0dc,54,56),(0x11250a2863fa6d8,55,56)]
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
theorem conclusion : AffineWireTree.Solves t14883 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14883

namespace W113Vega13.C00.N14884
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14884
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14884.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,79907,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1370134013206012d02]⟩,⟨2,0x1f89c,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1370134013206013502]⟩,⟨2,0x31127,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,0x1a064,0x120101011001,[.raw 2 0x37ddd7d 27 0x132020f3705340a31142f052e0f2b1e231e22021d021806142817]⟩,⟨2,71471,0x1020100111100,[.raw 2 0x1fdf55f 18 0x1380137013402320131012f02220e013502]⟩,⟨2,0x2b748,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020904]⟩,⟨2,49277,0x110012001111,[.raw 2 0x35f7f55 14 0x1340132012d0601380137013506]⟩,⟨2,35164,0x112011000011,[.raw 2 0x35f5ff5 10 0x1350201370134013206]⟩,⟨2,32495,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020904012d02]⟩,⟨2,45277,0x1021010100110,[.raw 2 0x1f777d7 27 0xf3705340a31142f052e0f2b1e231e22021d021806142817013202]⟩,⟨2,13722,0x1002010101110,[.raw 2 0x1ff7757 10 0x1340201370135013206]⟩,⟨2,57919,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14884.length) := [(4706,0,0),(6145,0,1),(7341,0,2),(5305,0,3),(7750,0,4),(7882,0,5),(8143,0,6),(6967,0,7),(6055,0,8),(6801,0,9),(6253,0,10),(7167,0,11),(7615,0,12),(0x22a775,0,46),(3796,1,1),(5638,1,2),(8506,1,3),(8085,1,4),(6495,1,5),(6632,1,6),(7302,1,7),(8198,1,8),(8212,1,9),(6438,1,10),(7142,1,11),(6398,1,12),(3645,2,2),(7180,2,3),(7459,2,4),(7632,2,5),(7605,2,6),(4890,2,7),(6474,2,8),(6848,2,9),(8290,2,10),(8238,2,11),(7460,2,12),(4694,3,3),(6517,3,4),(6049,3,5),(5650,3,6),(8052,3,7),(7484,3,8),(6886,3,9),(8426,3,10),(6790,3,11),(7040,3,12),(0x18a445,3,55),(0x3532be,3,56),(3445,4,4),(6863,4,5),(6926,4,6),(8609,4,7),(6841,4,8),(6191,4,9),(6995,4,10),(7053,4,11),(6507,4,12),(3853,5,5),(7708,5,6),(6775,5,7),(6811,5,8),(6669,5,9),(7067,5,10),(7098,5,11),(7481,5,12),(3913,6,6),(6880,6,7),(6808,6,8),(6684,6,9),(6816,6,10),(7065,6,11),(7346,6,12),(3708,7,7),(7806,7,8),(8932,7,9),(5988,7,10),(6731,7,11),(7080,7,12),(4574,8,8),(6542,8,9),(6734,8,10),(6193,8,11),(6568,8,12),(3488,9,9),(8196,9,10),(7673,9,11),(5384,9,12),(3428,10,10),(6775,10,11),(8824,10,12),(3885,11,11),(7467,11,12),(0x2e4a9,11,26),(0xa29bf,11,33),(0x437320,11,35),(945,11,47),(0x198178,11,49),(0x611b4e,11,50),(0xd3122,11,55),(0x18f86b,11,56),(3366,12,12),(0x31869,14,34),(0x3ecbb,17,34),(84898,18,29),(0x1b91b0,18,34),(0x13ea42,18,47),(0x6d474,18,49),(0xde966,18,56),(0x7ba9f,19,34),(0x19a50f,24,34),(5271,24,47),(0x599d2,24,54),(0x1a9ed,24,56),(78384,25,53),(0x19539,26,34),(0xc925c,26,36),(2697,26,40),(9370,26,52),(0xedae2,29,36),(1718,29,40),(58753,29,53),(0x92a65,29,56),(0x1050be,31,34),(0x18b4a,31,47),(37706,32,36),(0x6cf52,34,36),(97204,34,46),(0x1f578b,34,49),(0x6fcbf0,34,52),(0x186215,34,54),(24937,34,56),(0x62859c,35,36),(0x720a2,35,49),(0x594b15,36,47),(0x79c43,36,49),(0x5be668,36,50),(5046,36,51),(0xb0842,36,52),(0x48f370,36,55),(4496,39,54),(17441,40,54),(8973,42,54),(0x25d3e5,46,52),(0x7c0ff,46,56),(0xfe438,47,49),(0x1fefab,47,52),(0x2952a,47,53),(0x1bbe31,47,54),(0x9f316,49,52),(0x120663,49,53),(0x5bca4,49,54),(0x83968,49,56),(0xdd13b,52,55),(77653,52,56),(0x6520f,53,55),(58674,54,54),(0xf40f8,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(392,![31,3,-16,-40,13,7,16,14,4,-1,-28,1,-11]),(360,![20,20,-23,4,29,-7,-7,40,10,-2,-35,-17,-27]),(1185,![40,-24,-2,9,14,4,4,10,-35,-12,10,-7,20]),(4501,![8,-4,-23,-15,17,6,6,-23,-10,40,-12,18,-1]),(74635,![2,-3,-1,-4,-1,2,2,-2,-1,-1,2,0,0]),(39,![23,-27,-8,-40,-13,24,24,-16,-10,-9,20,1,-4]),(1286,![3,-6,-5,16,-10,0,0,35,8,-40,18,-7,-32]),(1861,![0,19,20,-15,-17,-9,-9,22,-40,16,14,20,-11]),(369,![19,-17,40,-19,5,10,10,-35,-22,-14,-6,19,20]),(39579,![4,2,-3,-3,2,1,1,3,-3,0,-3,-2,3]),(2139,![15,-15,-39,-27,-3,15,15,-15,-3,-11,40,14,-26]),(245,![0,35,33,-28,-38,-10,-10,40,-26,-21,25,7,-17])]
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
theorem conclusion : AffineWireTree.Solves t14884 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14884

namespace W113Vega13.C00.N14887
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14887
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14887.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x30b53,0x1010010001211,[.raw 2 0x1df7f75 8 0x13802012c020904]⟩,⟨2,38591,0x110121000110,[.raw 2 0x35ddfd7 28 0x8812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413013602]⟩,⟨2,0x2cc85,0x1001010101120,[.raw 2 0x1f7775f 15 0x134021e3701293c240a210c1d550b]⟩,⟨2,0x418eb,0x111021000011,[.raw 2 0x357dff5 29 0x135020f3805370f360534052f052e0f2c2824022002190e1802102d19]⟩,⟨2,71281,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,18309,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1360208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,15321,0x1000120111100,[.raw 2 0x1fdf55f 29 0xf3805370f360534052f052e0f2c2824022002190e1802102d19013502]⟩,⟨2,13160,0x110102001110,[.raw 2 0x35dff57 10 0x133020136012c012b06]⟩,⟨2,0x222fb,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013602]⟩,⟨2,18422,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1310201360133012c06]⟩,⟨2,33429,0x100102111100,[.raw 2 0x37df55f 10 0x1360133012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14887.length) := [(28738,0,0),(59236,0,1),(57876,0,2),(56923,0,3),(59490,0,4),(57136,0,5),(58086,0,6),(58500,0,7),(58485,0,8),(58506,0,9),(57875,0,10),(57466,0,11),(58031,0,12),(0xee8a8,0,36),(0x57815,0,46),(0x290202,0,49),(28998,1,1),(58414,1,2),(58627,1,3),(56560,1,4),(58682,1,5),(58842,1,6),(57898,1,7),(57988,1,8),(57943,1,9),(58297,1,10),(59838,1,11),(58617,1,12),(29193,2,2),(58203,2,3),(58628,2,4),(58151,2,5),(57625,2,6),(58200,2,7),(58313,2,8),(58318,2,9),(57843,2,10),(57968,2,11),(58427,2,12),(29500,3,3),(59055,3,4),(58592,3,5),(57628,3,6),(57627,3,7),(58455,3,8),(58484,3,9),(57660,3,10),(57229,3,11),(58396,3,12),(29001,4,4),(58345,4,5),(57743,4,6),(58560,4,7),(57856,4,8),(57851,4,9),(58349,4,10),(59038,4,11),(58351,4,12),(29422,5,5),(58102,5,6),(57839,5,7),(58411,5,8),(58427,5,9),(58199,5,10),(57182,5,11),(58062,5,12),(29730,6,6),(58049,6,7),(58209,6,8),(58253,6,9),(58723,6,10),(58054,6,11),(57780,6,12),(29390,7,7),(58202,7,8),(58185,7,9),(58479,7,10),(57920,7,11),(57925,7,12),(29035,8,8),(58108,8,9),(58282,8,10),(58474,8,11),(58254,8,12),(29047,9,9),(58269,9,10),(58509,9,11),(58243,9,12),(29420,10,10),(57255,10,11),(57610,10,12),(29179,11,11),(58663,11,12),(0x87e3c,11,35),(0x1b8b1f,11,43),(0x278946,11,55),(29337,12,12),(83828,12,29),(0x1e704,12,51),(0x6029c,12,55),(98204,14,36),(0x657df,18,36),(8601,18,42),(0x37c7d,18,55),(51045,19,44),(0x44921,22,47),(90038,23,34),(61825,24,24),(0x144e2b,24,34),(0x1e7c5,24,43),(0x1fda1,24,56),(13711,25,46),(0x2f362,25,49),(2652,27,43),(22452,28,47),(30886,29,42),(0x8fda4,29,44),(0x4e378,29,47),(0x13d17a,31,34),(21773,31,43),(0x3c122,31,46),(0x4ee69,31,47),(0x9b1af,32,36),(0x3d592d,34,35),(0x61df7,34,36),(0x246c6a,34,44),(0xf9e5d,34,47),(0x7c6c9,34,52),(0x1c9e3f,34,54),(0x1ee492,34,56),(0x57abe,35,46),(0x8195f,35,47),(14477,36,38),(13620,36,40),(28903,36,42),(0x2a8e9d,36,44),(0xf50f5,36,46),(0x69e932,36,49),(0x2a1545,36,50),(0x6e9ff,36,56),(33718,39,44),(1476,39,52),(91287,42,52),(17905,42,55),(0x58226,43,44),(0x8e606,43,50),(0x16aed3,43,53),(0xf51c1,44,46),(0x118476,44,47),(0x1245c0,44,52),(0x72c36,44,53),(0x93eb7,44,55),(0x5e9f7,46,48),(0x12ed76,46,52),(0xc8d11,46,53),(0x14a7be,47,48),(0x37f78,47,51),(0xec792,47,52),(0x11900b,49,52),(0x45acd,49,54),(0x18ac44,49,55),(0x2b322,49,56),(0x7e8fe,51,54),(45652,54,56),(0xa9824,55,55),(1454,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(638,![7,21,9,-5,2,-19,-15,-9,1,1,-32,40,27]),(955,![40,-38,10,24,-36,17,6,3,-12,-12,13,35,3]),(476,![28,-36,7,-20,40,-33,-32,36,-5,-5,3,-5,-7]),(336,![5,14,26,-40,-35,36,-34,28,11,11,-3,-12,4]),(1544,![18,15,-17,-40,-14,-21,36,10,-1,-1,14,13,-10])]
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
theorem conclusion : AffineWireTree.Solves t14887 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14887

namespace W113Vega13.C00.N14888
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14888
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14888.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,1708,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013602]⟩,⟨2,0x2591d,0x110121000110,[.raw 2 0x35ddfd7 28 0x8812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413013602]⟩,⟨2,51075,0x1001010101120,[.raw 2 0x1f7775f 15 0x134021e3701293c240a210c1d550b]⟩,⟨2,37009,0x110101010021,[.raw 2 0x35dddfd 15 0x1e3701293c240a210c1d550b013402]⟩,⟨2,0x38652,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,55711,0x1012010001111,[.raw 2 0x1df7f55 10 0x1360133013106013802]⟩,⟨2,48388,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1360208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,38717,0x1001010112001,[.raw 2 0x1f775fd 6 0x13602013302]⟩,⟨2,91072,0x1010010201111,[.raw 2 0x1df7f55 14 0x13601330131022402230a013802]⟩,⟨2,0x1dd8e,0x1001120111001,[.raw 2 0x1f5f57d 19 0xa360a24011d011b0118011401120a0f012f02]⟩,⟨2,96170,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201360133012c06]⟩,⟨2,73017,0x1010210001111,[.raw 2 0x1df7f55 12 0x13601330131022408013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14888.length) := [(3900,0,0),(5069,0,1),(5323,0,2),(6605,0,3),(7415,0,4),(6031,0,5),(5754,0,6),(5291,0,7),(7353,0,8),(7349,0,9),(6456,0,10),(5207,0,11),(7510,0,12),(0x2661b7,0,46),(0x1d7645,0,49),(0x865ac,0,55),(3832,1,1),(7174,1,2),(5330,1,3),(5530,1,4),(6402,1,5),(7383,1,6),(6354,1,7),(5230,1,8),(5206,1,9),(6447,1,10),(6988,1,11),(5385,1,12),(3503,2,2),(6148,2,3),(5756,2,4),(6742,2,5),(6653,2,6),(6398,2,7),(5423,2,8),(5447,2,9),(6493,2,10),(6417,2,11),(5516,2,12),(3513,3,3),(6608,3,4),(6842,3,5),(5205,3,6),(6344,3,7),(6953,3,8),(6935,3,9),(6429,3,10),(5553,3,11),(6440,3,12),(0x3752d,3,46),(0x20e0ee,3,47),(3716,4,4),(6794,4,5),(5573,4,6),(5200,4,7),(6701,4,8),(6685,4,9),(6237,4,10),(4871,4,11),(7356,4,12),(3432,5,5),(5109,5,6),(6222,5,7),(6848,5,8),(6822,5,9),(4909,5,10),(6231,5,11),(7274,5,12),(3970,6,6),(6901,6,7),(5447,6,8),(5495,6,9),(6624,6,10),(7975,6,11),(5340,6,12),(3132,7,7),(6664,7,8),(6686,7,9),(7335,7,10),(6359,7,11),(5420,7,12),(3461,8,8),(6916,8,9),(5978,8,10),(5430,8,11),(6974,8,12),(3465,9,9),(5990,9,10),(5468,9,11),(6988,9,12),(3242,10,10),(7905,10,11),(5608,10,12),(3328,11,11),(0x1eb3c,11,12),(0xf2101,11,24),(52944,11,25),(0xd8e1a,11,43),(0x13e1fa,11,44),(0x5adff,11,49),(3982,12,12),(0x668dd,12,24),(0x1c2b9a,12,53),(0x64aa6,12,54),(5801,14,49),(40470,14,55),(0x66763,15,36),(40835,16,49),(49966,18,46),(0x9326f,18,47),(0xb4ed6,18,55),(0x55e8a,22,36),(66252,22,47),(0x73998,24,52),(77109,26,49),(0x71290,29,44),(0x2bf2c,31,46),(0x62258,31,49),(68969,31,55),(78034,32,36),(0xcd5f1,33,36),(0x2a53d,34,44),(0x38085a,34,45),(45104,34,47),(0x247e9a,34,51),(0x486a69,34,52),(0xbea8e,35,50),(81787,35,51),(0xe3f6a,35,53),(3200,36,37),(32452,36,38),(0x281d26,36,43),(0x5088e,36,45),(0x7a4ea,36,46),(0x3ab57,36,47),(0xf6e00,36,49),(0x4a11d,36,50),(0x12bdc8,36,55),(1871,42,55),(0xec939,43,47),(0x227b1,43,50),(49562,43,53),(71328,44,51),(0x11c081,45,49),(0x16154e,46,48),(0x2a0d7b,46,52),(0x15dcdf,47,48),(0x13188d,47,51),(0x3d16a,47,52),(0x726a1,49,49),(0x2e5926,49,52),(0xf3672,49,53),(0xb9bff,49,54),(0x29fc23,49,55),(0x552da,51,56),(0x6a093,52,52),(0xbca07,52,54),(0x4fabd,52,55),(0xb0ce2,53,55),(38955,54,54),(0x169dc9,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(102,![7,17,12,-4,22,-22,-8,5,-2,-2,-40,33,23]),(637,![6,13,27,35,36,3,-28,-16,-40,-40,8,-23,-19]),(232,![23,-20,-8,-11,1,11,-9,40,-12,-12,-4,7,-12]),(1576,![27,-31,-16,20,25,23,-40,-12,30,30,-22,-40,36]),(1292,![2,29,13,-20,24,-3,2,-22,-11,-11,-40,11,34]),(574,![19,11,-7,26,9,4,-1,19,-40,-40,0,-6,-10]),(1108,![1,20,-1,-26,-11,-27,40,5,-4,-4,2,2,-26]),(2121,![40,-20,-23,-3,23,-26,6,-9,5,5,12,0,14])]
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
theorem conclusion : AffineWireTree.Solves t14888 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14888

namespace W113Vega13.C00.N14892
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14892
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14892.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xd0d134a6b8ddc77be,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802013602]⟩,⟨2,0x6fb8b4a7898a0bb82,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013602]⟩,⟨2,0xe3ef4b6906e5a39e8,0x1001010101120,[.raw 2 0x1f7775f 21 0x13402053a05390532052c14240a23081d02191411]⟩,⟨2,0x934fabdfdceae3b5a,0x1010010001211,[.raw 2 0x1df7f75 8 0x13a02012c020904]⟩,⟨2,0x3b88cc68480a737a8,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,0x54c02448969d2f6e,0x1001010111002,[.raw 2 0x1f7757f 6 0x13602013802]⟩,⟨2,0xd76d82c0f9f4ddfaa,0x111021000011,[.raw 2 0x357dff5 21 0x13502053a05390536052c14240220021906181411]⟩,⟨2,0x1b37f3b8471717d7c,0x1001210101100,[.raw 2 0x1f7775f 21 0x13702053a05390532052c14240a23081d02191411]⟩,⟨2,0x16eb454e35dd45f9c,0x1000120111100,[.raw 2 0x1fdf55f 21 0x53a05390536052c14240220021906181411013502]⟩,⟨2,0x88edb70e89370b390,0x100102111100,[.raw 2 0x37df55f 10 0x1360133012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14892.length) := [(0x2099dcab7e26f09fa6,3,46),(0x1d18b3930c4026e51c,12,29),(0x107e3d04fb66f266c,14,19),(0x17fe2c275bff2d90,14,34),(0xb417a88f6a73c24e8,14,36),(0x8cb52a3b61fa33faa,14,57),(0x1e10fb5502b5e71daa,16,44),(0x26fe8d8dcc50baa5d8,17,34),(0x762a0f657fb0fb81c,18,18),(0x136074fa5e73d5c866,18,43),(0x4ce6a009b2d409722,18,56),(0x16c3a795b27814fa22,18,57),(0x11bf4d64daa8e8ba0,19,19),(0x97d811e3f24e09760,19,29),(0xb3b7d29ad99d63510,19,44),(0x13d7c0adc7deccbbe0,19,47),(0x13980952aca2806b9a,20,55),(0x1e4e4fb76da58d2bc,21,36),(0x20b50b573d6a3952bc,22,34),(0xe8d49d194db3e4320,22,35),(0x29ccf142c2fa0d3508,23,34),(0xb26c2ad208fa317d0,23,46),(0x1a7c6d975e333b252c,24,36),(0xdc9516d55153b6014,25,43),(0x2189a3c45fcd7fda6,25,44),(0xfe6a048f6934fb2e4,25,46),(0x4a61add1d008a91f10,26,34),(0x15bf50da9c0b0e30b0,26,47),(0x342d526446fb6a8f6,26,57),(0x9ed189bfaf0182b6c,27,36),(0x1913d48643e94ce9ec,28,47),(0x180bc03e0e3869d2e2,29,44),(0x150cd0ecdfc982c03e,29,46),(0x2eec0313a8b67939f8,29,47),(0x24c61a30b2a6223c5e,29,49),(0x106976b657bc278c,29,55),(0x3b72560931c6e5056,29,57),(0xf4172720ac6f7c3c,30,47),(0xd987a16eb4785d7c,31,34),(0x13d337beadd9304cb0,31,35),(0x12c349609b8cf40e0,31,44),(0x258ccf8f6ebae69b2,31,46),(0x2bf12c3ae15733379c,32,34),(0x399adbd5e286eb9468,32,36),(0xbab590f1811c5aa88,32,47),(0x148f93082a4fef819e,32,51),(0x738ac3352ad4b1134,32,55),(0x1a99e25827e89cd8e,33,57),(0x2a0e1852e43c76368,34,38),(0x1f3e0abbc6def12b6a,34,54),(0x4c4d4c9c417e691e86,34,58),(0x11989c3d2521e56950,35,35),(0x570b1fd16bfc7042,35,40),(0x27c914713314f93e1e,35,52),(0x2bace65676238d596a,35,54),(0x76260ffb6d000c516,35,57),(0x2a792ec483c1c6b34,36,38),(0x1751bb0557362a41182,36,49),(0x71e897fe2197451bc8,36,50),(0x172a290a3213bcd18a,36,56),(0xa3e1c8c6602b40ab,39,44),(0x27d4a8dff0d26f981,39,47),(0xf8e42c1dad816364,39,52),(0x12842257836bc8d80,39,55),(0x3b640edd2f393c2e6,40,50),(0x3a1e96c3bfd38619,41,47),(0xea76c06058db9e3c,42,53),(0x51ce3e7c141d4c7f6e,43,53),(0x388fccf193badac17a,44,51),(0x97edf21be23f0aebe,44,57),(0x2192a9444bce959f14,44,58),(0x46530d00a153de5b75,45,57),(0x149980d712a8bc25e9,46,51),(0x43b5f28adbdb05a964,46,52),(0xcb86364571794dfe5,49,52),(0x7bb71cc4517e3f780,50,50),(0x8a8792db17a8a91c4,51,55),(0x331e6328e4434e2249,56,56),(0x12b312987063abdcdd,56,58),(0x11c8e2021f037c1218,57,57),(0x5c10586b4e933603f0,57,58),(0xd7ec8efaa4776814,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14892 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14892

namespace W113Vega13.C00.N14893
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14893
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14893.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1ff0a1a17df73df220,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802013602]⟩,⟨2,0x2a81331677a23b06c8,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013602]⟩,⟨2,0x25d2ceb73308cbdc2a,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,0x2ddeaa3ff577bb45b2,0x1002010101110,[.raw 2 0x1ff7757 10 0x13402013a0132013106]⟩,⟨2,0x200b5f0268b5ddb06a,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1360208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x55b21d731c07bd98,0x112101010001,[.raw 2 0x35dddfd 10 0x13a0132013106013402]⟩,⟨2,0x1378300c4db4cfd7c6,0x100102111100,[.raw 2 0x37df55f 10 0x1360133012c06012b02]⟩,⟨2,0x2ceb8ee795078e7b32,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13102013a0136013306]⟩,⟨2,0x1f2e013affaa740e76,0x1210010001110,[.raw 2 0x1df7f57 8 0x13902013a020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14893.length) := [(0x2d8a58c21f0a0ed664,14,29),(0xb6125ebb3276d68414,14,36),(0x5b46c17074c57e19a,14,57),(0x844c96afc3672d4a8c,16,49),(0xfdcb1008d4f3f904e8,17,36),(0x9885d8538010a0e6c,17,52),(0xb12f03395cf85635e8,17,57),(0x152571586283b6a726,17,58),(0x13cade475c73348e64,18,25),(0x11c800ce62f1855a0,18,54),(0x3944864e5ed9104cf0,18,57),(0x93fd37f852abff0090,18,58),(0x3720edecf57a3f070,19,25),(0x378f0adeb1deb6c8fe,19,44),(0x228329a7aa1c4fe4d4,20,44),(0x23cd8a6ea4ba8b01de,20,47),(0x13e20fe31bb8307b2e,20,49),(0x23952d6d89849c92ba,20,55),(0x28d16aab75097f9598,21,36),(0x95ee2327b9fba8c1c,22,34),(0x6d95f9c5aba65d3ecc,22,47),(0xfe5d95456d102f954,23,34),(0x1a00ba9b744b023ffc,23,36),(0x225c6e00ffe4b2e7c,23,58),(0xb06b9478a7f16d94e0,24,34),(0x1720369ef6aa46bbe,24,39),(0x8bd9b32927848fad2,24,52),(0x4625397831b60b36,24,57),(0x1617f6da69d73851e,24,58),(0x1866045458edcdce8c,25,29),(0x533b0c6e54fb59d8f6,25,46),(0x296b841124cb528c98,25,57),(0x253969ff3d20f386b0,25,58),(0x2f9f534eeb43aac270,26,34),(0xc2fed50c832a31ff0,26,35),(0x8ecd0b4b1939f49c46,26,44),(0xa484e0fd9284c9b4bc,26,49),(0xcf01eb4e406eadb61e,26,57),(0x29b9cd8ed099fd88fc,27,34),(0xa6a9849300ab7feea,27,49),(0x85530d1dde0c3352b4,28,34),(0x3072f05f6208d650e4,28,35),(0xec5af33401c9d4604,29,29),(0x2e7af35079ea9c7222,29,43),(0x435f54f24e04c6ee9a,29,44),(0x22d67dc954f52c0b20,29,49),(0xa978c87d7a28245bc,29,56),(0x22cb7070831e8313f8,29,58),(0x4d06ea3d81a0c2836c,30,47),(0x90868ae5221be150a4,31,34),(0x84e29619cd48094d90,31,36),(0xa97e53869fb3f40376,31,46),(0x4502f1d10315cece80,31,47),(0xb97fd570f5ac4ec330,32,34),(0x849b05be4c8d74f26c,32,36),(0xffe5fc550f6d870be,32,55),(0x1ca597c528988ad5e2,32,56),(0x52bcb8133965d3e0e,36,38),(0x4098b6a93354baccd0,36,46),(0x5c8d3562f00aa9f84,36,56),(0xbe4210926cb2a054,38,55),(0x2fa311572aabb5898,39,47),(0x7766abdfa22eae71f,39,55),(0x3962f9bc4b2fbc652,39,58),(0x54e82cd2bbb0ea19,40,47),(0xd4fe83d9003cee8b9,40,50),(0x227a43037ce10990e,40,55),(0x3a5f5eb0b79c2bd20,41,43),(0x51a5ff492aaca8e8c,41,47),(0x5783df156749e0b66,42,47),(0xe54c77fb21b46d878,42,49),(0x91b291c4a908aa5d1,42,50),(0x795e9fcee9acb01940,44,51),(0x8d8a0f34c314776d06,44,52),(0x451566b6682aff550,46,51),(0x8e13b96facf033f87a,46,52),(0x9d4c2abbb6139fbb1,46,55),(0x2843a8d0eb868e9e76,47,53),(0x493b2931bfcf865024,52,58),(0x125f81db57f2e81d63,53,53),(0x1540d1bf12be5b49643,54,54),(0x7b6c19d44881921725,57,57),(0x2456f843a934b4724e,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14893 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14893

namespace W113Vega13.C00.N14895
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14895
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14895.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,85130,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802013602]⟩,⟨2,21739,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013202]⟩,⟨2,24624,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1310201360133012c06]⟩,⟨2,0x1d2ad,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013602]⟩,⟨2,0x230a7,0x1001010111002,[.raw 2 0x1f7757f 6 0x13602013802]⟩,⟨2,0x272b0,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,0x1a3a1,0x110010002111,[.raw 2 0x35f7fd5 10 0x13a0201390134012e06]⟩,⟨2,11598,0x110010001112,[.raw 2 0x35f7f57 8 0x13a020139020c04]⟩,⟨2,0x2b95a,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201360133012c06]⟩,⟨2,0x2404e,0x1110010001112,[.raw 2 0x15f7f57 8 0x13a020c04013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14895.length) := [(31535,0,0),(63211,0,1),(63144,0,2),(63008,0,3),(63107,0,4),(63039,0,5),(63000,0,6),(62931,0,7),(62940,0,8),(62960,0,9),(62888,0,10),(63176,0,11),(63227,0,12),(31895,1,1),(63191,1,2),(62745,1,3),(63200,1,4),(62902,1,5),(62897,1,6),(62710,1,7),(62617,1,8),(62919,1,9),(62801,1,10),(63421,1,11),(64058,1,12),(31767,2,2),(63043,2,3),(63387,2,4),(63145,2,5),(63160,2,6),(62537,2,7),(63013,2,8),(62679,2,9),(62338,2,10),(63474,2,11),(62831,2,12),(31574,3,3),(63029,3,4),(63113,3,5),(63135,3,6),(63078,3,7),(63219,3,8),(63033,3,9),(63028,3,10),(62958,3,11),(62536,3,12),(0x531c2b,3,34),(0x1cb5a5,3,46),(31648,4,4),(63095,4,5),(63092,4,6),(62682,4,7),(62965,4,8),(62803,4,9),(62539,4,10),(63361,4,11),(63058,4,12),(0x663dc,4,58),(31541,5,5),(63118,5,6),(62965,5,7),(63135,5,8),(62938,5,9),(62914,5,10),(63086,5,11),(62697,5,12),(31560,6,6),(62968,6,7),(63139,6,8),(62960,6,9),(62891,6,10),(63073,6,11),(62712,6,12),(31780,7,7),(63178,7,8),(63368,7,9),(63745,7,10),(62559,7,11),(62880,7,12),(31634,8,8),(63066,8,9),(63136,8,10),(62868,8,11),(62472,8,12),(31636,9,9),(63574,9,10),(62756,9,11),(63206,9,12),(32015,10,10),(62406,10,11),(63191,10,12),(31738,11,11),(63281,11,12),(0x4764c,11,43),(0x2b1496,11,49),(0x171d8e,11,51),(0x13921c,11,52),(32384,12,12),(59123,14,29),(51401,15,58),(35057,17,29),(43614,18,29),(0x36e12,18,46),(82688,18,47),(0x2795d,18,58),(26963,19,29),(0x48207,20,47),(0x4d7fe,22,47),(0xb3e7a,23,34),(0x23af7,23,46),(0x2650c,23,47),(23601,24,43),(47188,24,49),(0x5795a,24,51),(0x36beb,24,52),(70217,25,29),(0x2bdde,25,34),(0x3f642,25,47),(0x45d35,26,47),(42032,29,29),(0x11d346,29,35),(0x7ede9,29,44),(0x97819,29,49),(0x8ea15,29,56),(0x1bf91,29,57),(0xa53c2,30,34),(0x5b1c7,31,46),(0x533e9,32,34),(14910,33,47),(71236,33,58),(0x84bee,34,36),(0x221b74,34,44),(0x21521c,34,52),(0xedc8b,34,54),(0xd2b06,34,57),(0x1baae9,34,58),(0xd7e4e,35,58),(0x1f1a6f,36,43),(0x227653,36,46),(0x1730ec,36,47),(0x5d97d9,36,49),(0x16c774,36,51),(0x7fb27,36,53),(0x50919,36,55),(0x3a66a,36,56),(0x3b2869,36,57),(0xfc64d,43,47),(0xd751a,43,53),(0x219677,43,54),(0x44d09,43,55),(61515,44,58),(0xad0d5,46,51),(0xc7a97,46,52),(0x2543d,46,53),(16319,46,55),(0x1aa17a,46,57),(0x35af53,47,51),(0xa3104,47,56),(0x5f367,47,57),(0xb16c2,49,49),(0x1cdfa9,49,52),(0x60469,49,53),(86224,49,55),(0xb9c9c,49,58),(0x13fa9d,50,58),(0x7310e,51,54),(0x1989f9,53,57),(0xd5871,55,57),(0x59b1f,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(529,![11,38,26,-12,22,-2,-2,-34,-19,-18,-40,33,39]),(70502,![4,-3,-2,-2,1,2,2,1,-3,-4,1,-1,0]),(217,![1,17,-19,-11,-10,-10,-10,11,-10,15,24,-8,40])]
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
theorem conclusion : AffineWireTree.Solves t14895 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14895

namespace W113Vega13.C00.N14897
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14897
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14897.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,38016,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013202]⟩,⟨2,0x24114,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,0x19f24,0x1001010111002,[.raw 2 0x1f7757f 6 0x13602013802]⟩,⟨2,92712,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1360208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x2323c,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802013602]⟩,⟨2,0x2bdea,0x2110010001111,[.raw 2 0x35f7f55 6 0x13b02013a02]⟩,⟨2,45885,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013602]⟩,⟨2,95372,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x24b71,0x1110010001112,[.raw 2 0x15f7f57 6 0x13b02013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14897.length) := [(19003,0,0),(38339,0,1),(38164,0,2),(37700,0,3),(38138,0,4),(38555,0,5),(38569,0,6),(38344,0,7),(38211,0,8),(38582,0,9),(37826,0,10),(37899,0,11),(38139,0,12),(0x5bceb7,0,34),(19034,1,1),(38197,1,2),(38521,1,3),(38189,1,4),(38079,1,5),(38107,1,6),(38313,1,7),(38336,1,8),(38115,1,9),(38603,1,10),(38274,1,11),(38136,1,12),(19082,2,2),(38108,2,3),(38134,2,4),(38360,2,5),(38376,2,6),(38366,2,7),(38227,2,8),(38380,2,9),(38175,2,10),(38061,2,11),(38147,2,12),(0x212c86,2,34),(18510,3,3),(38052,3,4),(39029,3,5),(39031,3,6),(38404,3,7),(38101,3,8),(38968,3,9),(37163,3,10),(37555,3,11),(38099,3,12),(0x57d66f,3,34),(0x2e0c7c,3,46),(19093,4,4),(38405,4,5),(38363,4,6),(38328,4,7),(38263,4,8),(38434,4,9),(38138,4,10),(38027,4,11),(38151,4,12),(18870,5,5),(37722,5,6),(38117,5,7),(38333,5,8),(37744,5,9),(38897,5,10),(38726,5,11),(38376,5,12),(18859,6,6),(38119,6,7),(38297,6,8),(37740,6,9),(38912,6,10),(38729,6,11),(38378,6,12),(19056,7,7),(38221,7,8),(38080,7,9),(38273,7,10),(38441,7,11),(38365,7,12),(19086,8,8),(38315,8,9),(38057,8,10),(38213,8,11),(38304,8,12),(18875,9,9),(38846,9,10),(38741,9,11),(38397,9,12),(18611,10,10),(37733,10,11),(38188,10,12),(18842,11,11),(38006,11,12),(0x253b3,11,29),(36854,11,32),(0x10e2fc,11,34),(0x8d0ef,11,35),(0xc0bb1,11,50),(0x3967c8,11,51),(19047,12,12),(20531,13,49),(0x63444,19,49),(0x118520,22,47),(0x33a3f,24,49),(82039,24,51),(0xeaa83,24,52),(31901,24,53),(54106,24,55),(0x24098,24,56),(15089,26,29),(0x1a2fb,26,34),(0x63d65,26,46),(0x1997c,27,49),(64507,29,29),(0x162a6d,29,35),(0xe66bb,29,44),(0xe01bc,29,49),(0x3f4d7,29,52),(0x5635b,29,53),(0x2e2ee,29,56),(0x3cdf0,29,57),(0xd5856,31,34),(0x6bc15,31,46),(0x3135c,31,47),(0x53796,31,49),(0xa755f,32,34),(0x78693,32,47),(13755,33,47),(0x221df0,34,34),(0x47a11,34,44),(0x3ab3db,34,52),(0x1054d8,34,55),(0x5198c,34,59),(0x3127a,35,36),(0x345f82,35,54),(0x19bbd3,36,43),(0x21311a,36,46),(0x285d9f,36,47),(0x27227e,36,49),(0x5979c,36,51),(0x539d5,36,53),(0x31e1d,36,55),(0x4ce8c4,36,57),(0x14d110,36,58),(0xd3220,43,53),(0x157df3,43,54),(0x3c47c,45,46),(50819,46,48),(0xe8bd1,46,51),(0x88a44,46,52),(0x1ced89,46,57),(0x1db550,47,48),(0x30e1e,47,51),(0x17a71d,47,52),(0x4c3c5,47,55),(0x87031,47,59),(84285,49,49),(0x27282,49,51),(0xde238,49,52),(0xa53ca,49,55),(0xab9b5,49,59),(0x1beca,50,53),(0x94aa9,50,54),(0x11d1a1,50,55),(0xae839,51,55),(0x164c51,52,58),(91527,53,54),(0x9bb8c,53,57),(0x75223,55,57),(0x77acf,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(620,![8,40,25,-12,24,-3,-3,-34,-19,-13,-40,35,36]),(2416,![17,-8,6,40,7,-26,-26,-6,4,-25,34,24,6])]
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
theorem conclusion : AffineWireTree.Solves t14897 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14897

namespace W113Vega13.C00.N14898
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14898
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14898.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,8412,0x1001010111002,[.raw 2 0x1f7757f 6 0x13602013802]⟩,⟨2,70515,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802013602]⟩,⟨2,0x2afeb,0x1001020111001,[.raw 2 0x1f7f57d 28 0x1360208812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,70192,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013602]⟩,⟨2,0x41a71,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,30997,0x1012010001111,[.raw 2 0x1df7f55 10 0x131020304013b020b04]⟩,⟨2,20457,0x1110012001111,[.raw 2 0x15f7f55 17 0x13601340130012e022d020c020d013b02]⟩,⟨2,14743,0x1112010001111,[.raw 2 0x15f7f55 10 0x131020b020306013b02]⟩,⟨2,84808,0x1110010201111,[.raw 2 0x15f7f55 19 0x13601340130012e022d0422020c020f013b02]⟩,⟨2,0x1f722,0x1010010201111,[.raw 2 0x1df7f55 14 0x13102240223020308013b020b04]⟩,⟨2,19138,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013a020304]⟩,⟨2,0x1a1a5,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13a020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14898.length) := [(7076,0,0),(14274,0,1),(14542,0,2),(14569,0,3),(14233,0,4),(14193,0,5),(14186,0,6),(14206,0,7),(14444,0,8),(14439,0,9),(14410,0,10),(14257,0,11),(14118,0,12),(0x14940f,0,49),(90762,0,54),(7138,1,1),(14373,1,2),(14420,1,3),(14261,1,4),(14270,1,5),(14280,1,6),(14313,1,7),(14350,1,8),(14349,1,9),(14364,1,10),(14319,1,11),(14233,1,12),(0x350d99,1,49),(6939,2,2),(13632,2,3),(14455,2,4),(14527,2,5),(14612,2,6),(14508,2,7),(14101,2,8),(14107,2,9),(14087,2,10),(14423,2,11),(14688,2,12),(0x3c4cd,2,46),(6578,3,3),(14590,3,4),(14713,3,5),(14811,3,6),(14480,3,7),(14069,3,8),(14027,3,9),(13890,3,10),(14422,3,11),(14954,3,12),(7115,4,4),(14256,4,5),(14189,4,6),(14235,4,7),(14404,4,8),(14417,4,9),(14411,4,10),(14248,4,11),(14169,4,12),(7106,5,5),(14121,5,6),(14227,5,7),(14417,5,8),(14401,5,9),(14430,5,10),(14257,5,11),(14133,5,12),(7048,6,6),(14206,6,7),(14434,6,8),(14433,6,9),(14512,6,10),(14272,6,11),(14014,6,12),(7143,7,7),(14374,7,8),(14372,7,9),(14377,7,10),(14249,7,11),(14220,7,12),(7102,8,8),(14189,8,9),(14220,8,10),(14371,8,11),(14441,8,12),(7107,9,9),(14227,9,10),(14374,9,11),(14461,9,12),(7078,10,10),(14380,10,11),(14515,10,12),(7144,11,11),(0x3c1ebd,11,12),(0x37f25,11,26),(0x45f2b,11,35),(0x2465e3,11,44),(0x1803d5,11,49),(0x21ff84,11,54),(7019,12,12),(0x7563b,12,29),(0xba8cd,12,52),(0x47b88,13,36),(84730,15,34),(0x52573,18,29),(0x4e297,18,36),(0x1de2b,18,47),(0x2d6e2,20,47),(0x5ce51,21,36),(0x4fcb5,22,47),(0x43ce9,23,36),(0x57548,24,52),(0x57f1b,24,55),(10314,25,36),(0x2e4e8,27,47),(97709,28,47),(0xe8203,29,35),(33792,29,44),(0xab8ac,29,47),(0x2f6a9,29,55),(14485,30,47),(0xb132e,31,34),(0x5288e,31,47),(91774,32,34),(0x21e08,33,34),(0x8d310,33,36),(0x315414,34,34),(0x6b47f,34,47),(0x2b4a20,34,48),(0x1a31f4,34,49),(0x181cfc,34,50),(0x12f9d2,34,51),(0x654130,34,52),(0x16f5ca,34,55),(0x1fbb1,35,36),(0x1ce838,35,46),(0x2d9032,35,54),(0x116ae9,36,43),(0x8db24,36,46),(0x2265c1,36,50),(0x3d6d1,36,54),(0x4a263,36,58),(24531,39,47),(0x7c9a0,44,46),(0x6e08b,44,53),(0x2ef32,46,46),(0x2ac2c1,46,48),(0xd6eda,46,50),(0x32873f,46,52),(0x1b3adf,46,54),(0x119b24,46,55),(0x1f90c3,47,48),(0x145777,47,52),(0x84447,47,55),(0x164a97,48,49),(0x124653,49,49),(0x123bd0,49,50),(0x11edbb,49,53),(0x15334e,49,54),(0xd483c,50,50),(0x10eb79,50,53),(0xb9420,51,55),(0x6180c,52,52),(0x6f10f,54,54),(0xb5a45,55,59),(81317,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1165,![4,-32,-28,-3,-40,12,12,16,10,10,24,-10,-12]),(464,![12,4,-25,-40,10,13,18,7,-10,-10,-14,5,21]),(368,![40,-5,-19,35,13,-8,-9,27,-26,-24,9,22,-3])]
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
theorem conclusion : AffineWireTree.Solves t14898 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14898

namespace W113Vega13.C00.N14899
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14899
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14899.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x417d2,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013202]⟩,⟨2,78520,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013802]⟩,⟨2,14272,0x110101020111,[.raw 2 0x35ddfd5 22 0x4131412c022914240a233021041d020d018211013802]⟩,⟨2,30013,0x100102111100,[.raw 2 0x37df55f 10 0x1360133012c06012b02]⟩,⟨2,0x2115a,0x1021010000111,[.raw 2 0x1f77fd5 16 0x13102013801330132012c012b02220c]⟩,⟨2,29715,0x120100111100,[.raw 2 0x37df55f 16 0x138013301320131012c02220c012b02]⟩,⟨2,13713,0x100101111200,[.raw 2 0x37dd57f 10 0x1360133012c06013102]⟩,⟨2,0x1dff7,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013602]⟩,⟨2,83579,0x1001120111000,[.raw 2 0x1f5f57f 19 0xf3805370a24041d021802170210140f012d02]⟩,⟨2,32020,0x1001120111001,[.raw 2 0x1f5f57d 30 0x1e3701b936012a01a0240a1f2a1d1e180a170a160a120a1001d217012f02]⟩,⟨2,27968,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020206013502]⟩,⟨2,686,0x111021000011,[.raw 2 0x357dff5 10 0x1350201380224020206]⟩,⟨2,96385,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1310201360133012c06]⟩,⟨2,66503,0x1010120001110,[.raw 2 0x1ddff57 16 0x1380133013102240801360135012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14899.length) := [(160,0,0),(3050,0,1),(2690,0,2),(2975,0,3),(2711,0,4),(3162,0,5),(2073,0,6),(1962,0,7),(3679,0,8),(3742,0,9),(2324,0,10),(3524,0,11),(1770,0,12),(0x546992,0,34),(0x377426,0,46),(1111,1,1),(2754,1,2),(2595,1,3),(3981,1,4),(3809,1,5),(2752,1,6),(2144,1,7),(823,1,8),(1730,1,9),(3238,1,10),(2208,1,11),(2082,1,12),(0x1ae35,1,47),(1515,2,2),(2607,2,3),(2737,2,4),(2905,2,5),(3280,2,6),(2460,2,7),(2661,2,8),(2274,2,9),(2232,2,10),(2532,2,11),(2949,2,12),(0x16e916,2,34),(1015,3,3),(1930,3,4),(1790,3,5),(4029,3,6),(3107,3,7),(4685,3,8),(2092,3,9),(2053,3,10),(1955,3,11),(3332,3,12),(0x2dc0e5,3,36),(1299,4,4),(2770,4,5),(2875,4,6),(2385,4,7),(3024,4,8),(2995,4,9),(2091,4,10),(1863,4,11),(2889,4,12),(870,5,5),(3543,5,6),(2877,5,7),(3311,5,8),(2621,5,9),(1582,5,10),(2181,5,11),(4131,5,12),(429,6,6),(1986,6,7),(1160,6,8),(3364,6,9),(3723,6,10),(3519,6,11),(1880,6,12),(1430,7,7),(2979,7,8),(3344,7,9),(3142,7,10),(3530,7,11),(2039,7,12),(135,8,8),(2465,8,9),(4769,8,10),(3902,8,11),(1816,8,12),(963,9,9),(2782,9,10),(2446,9,11),(2830,9,12),(0x29e6e,9,36),(914,10,10),(2108,10,11),(3373,10,12),(1241,11,11),(3221,11,12),(0x2dfc6d,11,35),(0x5d721,11,43),(0x19aaa2,11,49),(668,12,12),(0x506cd,12,26),(0xa991f,12,29),(0xa7358,12,31),(0x33d417,12,52),(91120,13,47),(63460,14,47),(0x26964,15,56),(0x5b26c,17,47),(0x18a26,17,56),(92670,18,44),(0x3dd68,19,49),(57742,19,52),(24378,19,55),(0x2942f,20,56),(0x61e94,22,47),(0x55013,23,34),(81006,23,56),(0x147327,24,34),(0x3e216,24,56),(0x4af36,26,34),(0x406c4,26,47),(6533,27,34),(37273,27,56),(0x52bf8,29,35),(1891,29,42),(0x3c8f2,29,47),(0x204b8,29,55),(0x42636,30,47),(0x319c6,31,34),(0x33be1,32,34),(27851,32,47),(98541,32,56),(0x477b2,33,34),(0x34085,33,47),(0x62294,33,56),(0x124824,34,44),(0x85fac,34,45),(0x43f2ec,35,36),(0x1aa5e0,35,44),(0x2043f,35,47),(0x8895e6,36,44),(0x7f1125,36,49),(0x84539f,36,50),(0x642c7a,36,51),(0x27e584,36,55),(0x405db8,36,56),(11386,42,53),(7706,43,44),(0xdfacc,44,46),(0x140424,44,51),(0xb3dd5,44,56),(0x21f5b,46,50),(0x7fb28,46,54),(0x1043a5,47,51),(0xfde09,49,52),(73148,49,53),(0x34add,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35824,![4,-4,-3,3,-4,3,2,3,-1,-1,2,0,-4]),(67,![36,-40,-34,31,-38,28,23,26,-10,-13,22,0,-38]),(1031,![27,-4,-21,-40,10,-7,13,23,-4,8,-18,13,12]),(475,![19,-40,-20,-30,-6,22,3,21,3,-12,24,-24,-32]),(80,![40,-33,-1,18,11,-19,15,19,-32,-14,1,31,27]),(347,![23,17,-6,-40,-10,-27,39,18,38,-9,-34,-25,34]),(411,![40,31,10,-10,-27,-2,-39,17,-25,28,16,-19,12]),(63,![18,-38,-21,-9,-30,-6,-6,40,22,18,14,12,-12]),(871,![32,-33,2,28,15,0,0,-1,-33,-40,31,2,-1]),(466,![6,14,24,-7,3,-8,12,-2,-8,10,-40,24,36]),(591,![15,-40,1,40,0,-13,10,6,-9,-21,11,32,8])]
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
theorem conclusion : AffineWireTree.Solves t14899 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14899

namespace W113Vega13.C00.N14902
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14902
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14902.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x829a1b5,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13502012d020904]⟩,⟨2,0x529cb94,0x1001100111200,[.raw 2 0x1f5f57f 8 0x135020904012d02]⟩,⟨2,0x10b4818,0x120101011001,[.raw 2 0x37ddd7d 29 0x132020f3605340a31142f052e0f2b1e231e22021d021806141e092819]⟩,⟨2,0x753914,0x110101021001,[.raw 2 0x35ddf7d 28 0x1320241364134412f01293c230a221a1d181a02191a180e0d018217]⟩,⟨2,0xbdab81d,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,0x2cecd73,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013202]⟩,⟨2,0x756d64d,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020904]⟩,⟨2,0x35ac611,0x110011000210,[.raw 2 0x35f5ff7 10 0x12f0201350209020006]⟩,⟨2,0xaaee035,0x1020010100110,[.raw 2 0x1ff77d7 14 0x135012f012b0222080132020904]⟩,⟨2,0x22dace8,0x1001100111201,[.raw 2 0x1f5f57d 10 0x1350209020006012f02]⟩,⟨2,0x68f2c7f,0x120110001110,[.raw 2 0x37d7f57 14 0x1370201360132012b022302090a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14902.length) := [(0x76d7f,0,0),(0xee14b,0,1),(0xede03,0,2),(0xee4c6,0,3),(0xee3f9,0,4),(0xedc3f,0,5),(0xede72,0,6),(0xedffc,0,7),(0xee42c,0,8),(0xee519,0,9),(0xede39,0,10),(0xedf6e,0,11),(0xedfa2,0,12),(0x122ffa7,0,35),(0x6561a7b9,0,46),(0x7705c,1,1),(0xee0f2,1,2),(0xedf61,1,3),(0xedfbf,1,4),(0xee0a6,1,5),(0xee18a,1,6),(0xee172,1,7),(0xedfa9,1,8),(0xedca3,1,9),(0xee072,1,10),(0xedf85,1,11),(0xedfa8,1,12),(0x76fc4,2,2),(0xee1b3,2,3),(0xee11f,2,4),(0xedf04,2,5),(0xedf92,2,6),(0xee096,2,7),(0xee159,2,8),(0xee265,2,9),(0xedf42,2,10),(0xedf47,2,11),(0xee076,2,12),(0x76d7c,3,3),(0xedc57,3,4),(0xee49a,3,5),(0xee1fd,3,6),(0xee040,3,7),(0xedc24,3,8),(0xedd71,3,9),(0xee189,3,10),(0xee102,3,11),(0xee16c,3,12),(0x378cf78,3,40),(0x76eec,4,4),(0xee376,4,5),(0xee0f2,4,6),(0xee058,4,7),(0xedc93,4,8),(0xedecf,4,9),(0xee0ff,4,10),(0xee07b,4,11),(0xee221,4,12),(0x76e35,5,5),(0xedf09,5,6),(0xedfa7,5,7),(0xee418,5,8),(0xee289,5,9),(0xedf50,5,10),(0xee02b,5,11),(0xede67,5,12),(0x76fe9,6,6),(0xee1f5,6,7),(0xee165,6,8),(0xee0e8,6,9),(0xedf3e,6,10),(0xede10,6,11),(0xee01a,6,12),(0x7712f,7,7),(0xee12f,7,8),(0xedbbf,7,9),(0xee05a,7,10),(0xede9c,7,11),(0xede01,7,12),(0x76e6c,8,8),(0xeddd1,8,9),(0xee143,8,10),(0xedfbe,8,11),(0xee19b,8,12),(0x76ea4,9,9),(0xee32f,9,10),(0xee609,9,11),(0xedfb4,9,12),(0x1a82b8e2,9,34),(0x4eb0cb44,9,36),(0x170af6c2,9,55),(0x76fcd,10,10),(0xedfa9,10,11),(0xee09a,10,12),(0x7707a,11,11),(0xee2a0,11,12),(0x104baefef,11,35),(0x8babd32f,11,43),(0x8809a971,11,50),(0x2e812d1d,11,51),(0xc547a605,11,52),(0x76f39,12,12),(0x681f236,13,18),(0x1566854,13,43),(0x12203418,13,52),(0x144158e3,14,34),(0x26df13fd,14,35),(0x445a3d,18,24),(0x113efd7,18,25),(0x74b99d,18,26),(0xe63fc02,18,29),(0x1cae149c,18,35),(0x2e2ab5ae,18,47),(0x25a764fc,18,50),(0x24340ac8,18,54),(0x3196ec84,24,34),(0x8f9d3f,24,36),(0x5f631a9,24,52),(0x6b8d991,25,36),(0x17058a1,25,43),(0x5e49453,25,52),(0x24cd3b13,25,54),(0x18115bb,26,36),(0x89992d,29,40),(0x53a2d03,29,47),(0x10ee310,29,52),(0x99482df,29,54),(0x3e44e0,29,55),(0x3c75381,31,35),(0x15d2b40d,34,44),(0x3c8bbc4a,34,47),(0x98d6bee,34,49),(0xc911628e,34,52),(0x6a2edca5,34,54),(0x1050e44fa,35,36),(0x4035fba,35,40),(0x2e39db90,35,43),(0x28136a20,35,52),(0x13aa2a20,35,55),(0x8080adab,36,47),(0x6eadb794,36,49),(0xca0cb872,36,50),(0x1316e1,39,54),(0xce4920,40,43),(0x17b6b4f,40,50),(0xdc4abd,40,51),(0x280e11c,40,53),(0x1682332a,43,43),(0x7dc697dd,43,47),(0xe31a159,43,49),(0x385f324e,44,54),(0xaed4779,44,55),(0x76a36a9d,46,52),(0xa387408,46,53),(0x647ef8bb,46,54),(0x3a2d8b4,47,48),(0x1a71e7dc,47,50),(0x6e73b232,47,51),(0x1783ec1b,47,53),(0x1ee78fec,47,54),(0x10aa6c8c,51,55),(0x38bd25f4,52,52),(0x6e9c7566,52,54),(0x55c93502,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9b8c3,![40,-5,20,4,-7,6,-8,-4,-21,-22,9,2,16]),(41491,![3,-16,-1,4,4,0,-17,-30,-6,40,3,26,15]),(0x423897a,![3,3,0,0,4,-2,0,0,-3,-2,-2,0,2]),(0x41dce,![29,29,4,1,40,-24,-3,-4,-29,-15,-22,-3,22]),(0x13d2f4,![36,-8,13,-40,-28,33,16,1,-29,-34,13,8,4]),(0x647d7de,![0,1,2,-1,-1,-1,-1,-4,0,2,0,4,1]),(0x9af24,![0,6,-9,-10,-14,16,-10,13,-17,40,-10,-21,31])]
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
theorem conclusion : AffineWireTree.Solves t14902 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14902

namespace W113Vega13.C00.N14903
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14903
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14903.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x33509,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13502012d020904]⟩,⟨2,58584,0x110102001110,[.raw 2 0x35dff57 8 0x133020137020704]⟩,⟨2,68178,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,8735,0x1020010100110,[.raw 2 0x1ff77d7 14 0x135012f012b0222080132020904]⟩,⟨2,0x31179,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013202]⟩,⟨2,0x19e2a,0x121101011001,[.raw 2 0x375dd7d 14 0x1320209040135012f012b022208]⟩,⟨2,67103,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020904]⟩,⟨2,80358,0x110110201110,[.raw 2 0x35d7f57 23 0x5340532052f1422021f021e021d021802100f13013702]⟩,⟨2,12146,0x110112000110,[.raw 2 0x35d7fd7 29 0x323601af2f022903276424281f1e1d0a1b1e1801fa1301370134013206]⟩,⟨2,61075,0x110112001110,[.raw 2 0x35d7f57 19 0x534052f052e041f021e021d02180f0f013702]⟩,⟨2,53129,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013502]⟩,⟨2,73401,0x1001102111001,[.raw 2 0x1f5f57d 19 0x53705350533021d0417021602120f0f012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14903.length) := [(12189,0,0),(26109,0,1),(26013,0,2),(26532,0,3),(25669,0,4),(26759,0,5),(26738,0,6),(27463,0,7),(27003,0,8),(26998,0,9),(26984,0,10),(25557,0,11),(25602,0,12),(13365,1,1),(26120,1,2),(25633,1,3),(26210,1,4),(26384,1,5),(26457,1,6),(25478,1,7),(26662,1,8),(27177,1,9),(25969,1,10),(26694,1,11),(25953,1,12),(12901,2,2),(26191,2,3),(26908,2,4),(26215,2,5),(26310,2,6),(26712,2,7),(26509,2,8),(26510,2,9),(26451,2,10),(25784,2,11),(25629,2,12),(13224,3,3),(26605,3,4),(26267,3,5),(26276,3,6),(26915,3,7),(26244,3,8),(25961,3,9),(26704,3,10),(25625,3,11),(25922,3,12),(0xa969e,3,46),(0x42ad2e,3,49),(0x31b67,3,50),(12370,4,4),(26714,4,5),(26747,4,6),(26440,4,7),(26641,4,8),(26464,4,9),(26787,4,10),(26564,4,11),(26755,4,12),(13092,5,5),(26161,5,6),(26145,5,7),(26116,5,8),(26120,5,9),(26113,5,10),(26480,5,11),(26452,5,12),(13057,6,6),(26084,6,7),(26075,6,8),(26115,6,9),(26056,6,10),(26425,6,11),(26441,6,12),(13402,7,7),(25761,7,8),(25136,7,9),(26713,7,10),(25808,7,11),(26679,7,12),(12982,8,8),(26060,8,9),(25885,8,10),(26848,8,11),(26782,8,12),(13216,9,9),(25512,9,10),(27419,9,11),(26945,9,12),(0x3cba74,9,36),(13216,10,10),(25951,10,11),(26454,10,12),(13176,11,11),(25573,11,12),(0x1859a2,11,29),(0x5f8b1c,11,34),(0x1684ae,11,43),(0xc25b1,11,46),(0x1a1976,11,49),(0x6be4ff,11,50),(0xde181,11,51),(0x4f1878,11,52),(0x2bc0d3,11,53),(0x3bd995,11,55),(12641,12,12),(0x388ae,13,52),(0xb3303,14,34),(0x45001,14,47),(65670,16,34),(0x2ecb0,16,47),(3614,18,40),(0xe11c1,18,47),(60979,18,52),(0x1f58b,18,54),(0x2b6b5,18,55),(26023,24,34),(0xc7359,24,36),(0x3ab5b,24,46),(0xdd734,24,52),(59449,25,49),(0x519bb,25,54),(29420,26,46),(8612,29,40),(48023,29,49),(80413,29,52),(0x322d7,29,54),(0x12aef8,31,34),(6210,31,40),(50086,31,46),(0x140dec,31,47),(21124,34,39),(0x310f7,34,40),(0x2c436d,34,47),(0x117453,34,49),(0x4fa5f0,34,52),(0x318368,34,53),(0x20ed64,34,54),(0x30c5c5,35,36),(0x2c37f,36,46),(0x1c98fc,36,47),(0x251e1d,36,49),(0x5380eb,36,50),(0x92ac0,36,52),(0x1a2862,36,53),(0x53fe1,36,55),(263,39,39),(4292,40,43),(0x22741,40,50),(3116,40,51),(43841,40,55),(9400,42,47),(0x31fe7,43,43),(0x1e4b7,43,47),(0xb57ad,43,49),(0x15814b,43,55),(0x171938,46,47),(0x19c2ca,46,52),(0xd9edb,46,53),(0x12f4de,47,49),(0x33909,47,51),(0xaf891,47,54),(0x49798,49,50),(65739,50,50),(0x2eaff8,50,53),(0x316f6,53,53),(69647,53,54),(0x57384,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1052,![10,-23,14,-6,-40,12,12,-14,13,9,13,-4,-1]),(939,![40,10,23,11,-7,-8,-8,-19,-21,-28,-9,28,38]),(275,![17,-36,5,25,6,-3,-3,40,-12,-37,25,-35,-1])]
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
theorem conclusion : AffineWireTree.Solves t14903 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14903

namespace W113Vega13.C00.N14906
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14906
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14906.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0xcc5db32,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020135020904]⟩,⟨2,0xe09dffa,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1350201360131012c06]⟩,⟨2,0x1d4d42b,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,0xb2ec58b,0x1001010101120,[.raw 2 0x1f7775f 23 0x13402053805350a320a2f0a240a22061d021902131413]⟩,⟨2,0x2c47c7d,0x110101010021,[.raw 2 0x35dddfd 23 0x53805350a320a2f0a240a22061d021902131413013402]⟩,⟨2,0xe058eb0,0x1010010001211,[.raw 2 0x1df7f75 8 0x13802012c020904]⟩,⟨2,0x2fd69f0,0x1020010100110,[.raw 2 0x1ff77d7 14 0x135012f012b0222080132020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14906.length) := [(0x130e70,0,0),(0x26209b,0,1),(0x261e2d,0,2),(0x261f94,0,3),(0x261d1e,0,4),(0x262583,0,5),(0x2623d6,0,6),(0x2625f1,0,7),(0x261e6e,0,8),(0x2624dc,0,9),(0x261ea2,0,10),(0x261d2b,0,11),(0x261dc2,0,12),(0xf66a81f8,0,36),(0x1df357ee,0,43),(0x18283bfb,0,46),(0x15409dc93,0,47),(0x130f3b,1,1),(0x262180,1,2),(0x2623f1,1,3),(0x26216d,1,4),(0x261c55,1,5),(0x261de2,1,6),(0x261e96,1,7),(0x262247,1,8),(0x261d63,1,9),(0x2624d7,1,10),(0x26245a,1,11),(0x261d11,1,12),(0x13114e,2,2),(0x26210b,2,3),(0x2622a7,2,4),(0x261aae,2,5),(0x261d0b,2,6),(0x261c14,2,7),(0x2626a6,2,8),(0x261e74,2,9),(0x262235,2,10),(0x2622a9,2,11),(0x261f5f,2,12),(0x17e85dc9,2,34),(0x130cec,3,3),(0x261fac,3,4),(0x262179,3,5),(0x2621e4,3,6),(0x261c87,3,7),(0x2624a1,3,8),(0x26221d,3,9),(0x261c70,3,10),(0x261f06,3,11),(0x262254,3,12),(0x130d0c,4,4),(0x26246d,4,5),(0x2622fe,4,6),(0x261de5,4,7),(0x261fff,4,8),(0x262345,4,9),(0x261fb8,4,10),(0x262533,4,11),(0x261da2,4,12),(0x130e23,5,5),(0x261f9c,5,6),(0x262064,5,7),(0x2620b2,5,8),(0x2620ac,5,9),(0x262641,5,10),(0x262292,5,11),(0x261d45,5,12),(0x130ff4,6,6),(0x26236d,6,7),(0x261d2e,6,8),(0x261fc6,6,9),(0x26223c,6,10),(0x261eb8,6,11),(0x26209a,6,12),(0x130d63,7,7),(0x262284,7,8),(0x262434,7,9),(0x262343,7,10),(0x262563,7,11),(0x261e8d,7,12),(0x130e90,8,8),(0x261a92,8,9),(0x261c02,8,10),(0x261bc7,8,11),(0x26276f,8,12),(0x130efe,9,9),(0x26212e,9,10),(0x261e3d,9,11),(0x262215,9,12),(0x130b9b,10,10),(0x26188f,10,11),(0x2627b6,10,12),(0x130bd8,11,11),(0x2626e6,11,12),(0x19144c4e,11,25),(0xb04e6bb,11,29),(0x9c932c4c,11,35),(0x1aecd900,11,43),(0x7734d4b3,11,52),(0x10881f5a,11,55),(0x10487c46,11,56),(0x130b34,12,12),(0x523c815d,12,54),(0x6e99bdb,15,34),(0x16ef16a,18,25),(0xdbf0cfe,18,47),(0x4cfe51c,21,34),(0x27cf2693,22,34),(0xfe2f5eb,23,34),(0x1cb6166a,23,47),(0x1781ee8,24,25),(0x468b6eca,24,34),(0xfe4f53f,24,36),(0x1874951a,24,46),(0x236588a7,24,52),(0x8c34f91,24,54),(0x13259cc2,24,55),(0x3fef6d,25,25),(0x17b3b422,25,36),(0x1e37ef,25,40),(0xd39332,25,42),(0x1216d109,25,49),(0x1ba60e88,25,53),(0x3b48a7be,26,36),(0x2d69e91,26,43),(0x2a2f363e,27,34),(0x11c9718e,28,47),(0x11a811d,29,34),(0x2719ae20,29,36),(0x14737cb,29,40),(0x2a06c7d,29,52),(0x1c4b35c,34,38),(0x23fdc73,34,42),(0x948075b0,34,44),(0x24f20a28,34,49),(0x59bfcff3,34,50),(0x27033af8,35,47),(0xbcf50fde,35,52),(0x76681f34,36,44),(0xcfa21f63,36,49),(0x6f2fd6a6,36,50),(0x2440c931,36,53),(0x1a53c67,40,52),(0x95beef4,40,53),(0x60ca893,40,54),(0x11ccfa9,40,56),(0x26e7e73,42,54),(0xab339dd,43,44),(0x322ed4da,43,45),(0x461165c4,43,54),(0x84da776f,44,46),(0xd22b8d,46,52),(0xe4ecd31,47,48),(0x6bde1b4c,47,52),(0x34173e7f,47,53),(0xac4424b5,47,55),(0xd789001,49,52),(0xe67e3e5,49,54),(0x1a5433df,50,52),(0x95a4c4a4,52,53),(0x17f31cc7,53,54),(0x213bbbb,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5ba2d,![36,-15,10,5,-40,21,17,-17,-15,-14,3,16,11]),(0x5c723,![25,-20,1,9,20,-14,-14,23,-7,-40,16,-17,-1]),(11547,![18,-15,-18,-4,7,-31,-4,-33,34,8,40,40,-33]),(0x51612ce,![3,1,1,0,-1,-1,-1,-3,-2,-1,0,2,4]),(0x4fef1,![31,13,6,-2,-14,-6,-6,-27,-19,-14,0,18,40]),(0x42291f2,![3,-3,0,3,-1,1,1,4,-3,-4,1,-1,-1]),(0x1236da,![27,-2,-40,-32,23,20,20,11,-33,29,-12,-12,5]),(0x67472,![31,22,1,18,18,-11,-11,-16,-40,-40,-2,12,31]),(0x9bca8,![34,-23,-9,11,-40,19,19,17,-10,-9,14,-10,2]),(0x2f9dca0,![4,1,-1,0,-3,1,1,0,-1,0,0,2,1]),(0x74962,![19,-13,-3,40,29,-23,-23,12,-27,-27,13,-5,20]),(0x9b4e9,![23,16,-22,-40,40,5,5,-9,-16,12,-32,-26,32])]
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
theorem conclusion : AffineWireTree.Solves t14906 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14906

namespace W113Vega13.C00.N14907
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14907
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14907.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,10227,0x110101021001,[.raw 2 0x35ddf7d 27 0x1320205380a35053405310a2f0a22021d021a02190218020d0f17]⟩,⟨2,0x20789,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013402]⟩,⟨2,30695,0x120101011001,[.raw 2 0x37ddd7d 29 0x132020f380f3505341931142f052e0f2b1e231e22021d021806142819]⟩,⟨2,0x195d0,0x1000100121100,[.raw 2 0x1fdf75f 27 0x13502053805360a3205310a2f0a22021d021a02190218020d0f17]⟩,⟨2,0x256f6,0x1000100111200,[.raw 2 0x1fdf57f 15 0x13502013801360131012d0202020b]⟩,⟨2,66484,0x1010010201110,[.raw 2 0x1df7f57 16 0x1360235012f012b02220a0138020004]⟩,⟨2,78239,0x101101210000,[.raw 2 0x375ddff 14 0x13802013601350131022402230a]⟩,⟨2,11550,0x112101010001,[.raw 2 0x35dddfd 10 0x1380132013106013402]⟩,⟨2,0x2d863,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013801360235012b08]⟩,⟨2,10864,0x1010010201111,[.raw 2 0x1df7f55 14 0x13601350131022402230a013802]⟩,⟨2,7426,0x111011000211,[.raw 2 0x3575ff5 15 0x13801360131012d0202020b013502]⟩,⟨2,77608,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13801360235012b08012d02]⟩,⟨2,0x1fca9,0x1002010101110,[.raw 2 0x1ff7757 10 0x1340201380132013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14907.length) := [(10162,0,0),(19455,0,1),(19966,0,2),(20641,0,3),(19846,0,4),(19544,0,5),(19506,0,6),(19883,0,7),(19599,0,8),(19706,0,9),(20446,0,10),(19502,0,11),(20424,0,12),(6873,0,40),(0x34d1d,0,46),(10102,1,1),(19711,1,2),(19278,1,3),(20113,1,4),(19945,1,5),(20037,1,6),(20106,1,7),(20036,1,8),(19903,1,9),(19219,1,10),(19855,1,11),(19263,1,12),(9937,2,2),(19951,2,3),(19582,2,4),(19933,2,5),(19810,2,6),(19557,2,7),(19700,2,8),(19919,2,9),(20057,2,10),(19971,2,11),(20128,2,12),(10624,3,3),(20055,3,4),(19174,3,5),(19245,3,6),(20240,3,7),(19511,3,8),(19602,3,9),(20774,3,10),(19078,3,11),(20651,3,12),(10481,4,4),(19245,4,5),(19713,4,6),(21111,4,7),(20139,4,8),(19588,4,9),(19328,4,10),(18984,4,11),(19154,4,12),(10164,5,5),(20149,5,6),(19126,5,7),(19814,5,8),(20013,5,9),(19706,5,10),(20536,5,11),(19788,5,12),(10049,6,6),(19640,6,7),(19989,6,8),(19941,6,9),(19493,6,10),(20208,6,11),(19540,6,12),(10700,7,7),(20127,7,8),(19548,7,9),(19329,7,10),(18729,7,11),(19135,7,12),(10032,8,8),(19836,8,9),(19488,8,10),(19826,8,11),(19380,8,12),(9946,9,9),(19786,9,10),(20087,9,11),(19825,9,12),(10418,10,10),(19800,10,11),(20874,10,12),(0x188a2f,11,11),(19962,11,12),(99230,11,24),(0x1f5a2,11,26),(0x2a0f19,11,35),(0x4c776,11,47),(0x140932,11,50),(0x1c982e,11,53),(10470,12,12),(74297,13,25),(85150,18,25),(0x1d372,18,46),(0x4197a,18,47),(91158,18,50),(0xd8c57,22,34),(0xafc55,22,36),(0xc9a1d,24,34),(0x6ad0a,24,35),(0x1e1afb,24,36),(0x472c1,24,47),(0x791da,24,52),(0x3a759,24,54),(10654,25,25),(0x96489,25,34),(0x782d0,25,36),(0x263a8,25,49),(0x58a20,26,36),(0x30d00,27,34),(3596,29,34),(0x17a46c,29,36),(1104,29,40),(0x7d31f,29,46),(0x43511,29,52),(12703,29,54),(0xf65f5,31,34),(0xca3d4,31,47),(0x5a9d0,34,34),(0x3f997,34,43),(0x9aeb3,34,49),(0x192e0d,34,52),(0xfe61d,34,55),(0x6417a,35,36),(40203,35,40),(0x1bea96,35,46),(0x3abc2,36,45),(0x3cbef3,36,47),(0x726f0,36,49),(0x5913ed,36,50),(0x18d1ba,36,53),(6447,39,47),(59603,40,50),(2400,40,53),(17702,40,55),(0xa98be,43,54),(0x15d252,46,52),(0xca36e,46,53),(0x18787,46,55),(2644,46,56),(0x1dc859,47,49),(34499,47,51),(0x120bfd,47,52),(0x6cbaa,47,53),(0xa4245,47,55),(0x117943,49,52),(0xa0736,49,54),(0xe1134,50,52),(0x328059,52,53),(0x12946c,52,54),(0x37448,53,53),(0x24790,54,54),(0x331e8,54,55),(0x77554,54,56),(0x20d7f,55,56),(0x3d5ae,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(37290,![1,3,1,0,4,-3,-1,-1,-3,-1,-3,4,3]),(531,![5,-12,9,1,-34,15,1,-40,-11,6,21,24,27]),(25082,![4,0,3,-1,-1,1,-2,1,1,-3,-1,0,-2]),(1382,![23,-15,3,40,7,-19,-17,12,-9,-7,26,-23,23])]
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
theorem conclusion : AffineWireTree.Solves t14907 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14907

namespace W113Vega13.C00.N14908
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14908
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14908.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2c116fc,0x1000100121100,[.raw 2 0x1fdf75f 15 0x1350205371e2f01280c1d0a1a1e0b]⟩,⟨2,0xc13eb59,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1350201360131012c06]⟩,⟨2,0x9709017,0x1001010102110,[.raw 2 0x1f777d7 6 0x13402013202]⟩,⟨2,0x7b40753,0x110121000110,[.raw 2 0x35ddfd7 26 0x193501c82f022a012902270196241e1f281d281801fa13013702]⟩,⟨2,0x4f9b5a8,0x1001120111001,[.raw 2 0x1f5f57d 19 0xa370a24011d011b0118011401120a0f012f02]⟩,⟨2,0x3cc9b14,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302013702]⟩,⟨2,0x1968d4a,0x121101011001,[.raw 2 0x375dd7d 14 0x1320209040135012f012b022208]⟩,⟨2,0x828f928,0x1020010100110,[.raw 2 0x1ff77d7 14 0x135012f012b0222080132020904]⟩,⟨2,0x3bcc164,0x111011000211,[.raw 2 0x3575ff5 10 0x1360131012c06013502]⟩,⟨2,0x233fb6b,0x111011020011,[.raw 2 0x3575ff5 15 0x5371e2f01280c1d0a1a1e0b013502]⟩,⟨2,0x23f9f69,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020135020b04]⟩,⟨2,0xb56496,0x1021011000011,[.raw 2 0x1f75ff5 14 0x12b0201350132012f022202090a]⟩,⟨2,0x359845,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340132012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14908.length) := [(0xda686,0,0),(0x1b52b2,0,1),(0x1b4dba,0,2),(0x1b4e02,0,3),(0x1b523c,0,4),(0x1b4e60,0,5),(0x1b4e60,0,6),(0x1b4d9b,0,7),(0x1b50a3,0,8),(0x1b516f,0,9),(0x1b4f2d,0,10),(0x1b4e9b,0,11),(0x1b4f65,0,12),(0x19fce545,0,46),(0xda5ab,1,1),(0x1b5170,1,2),(0x1b5022,1,3),(0x1b4b5e,1,4),(0x1b51d4,1,5),(0x1b51ae,1,6),(0x1b503d,1,7),(0x1b4d8f,1,8),(0x1b4bd5,1,9),(0x1b51f3,1,10),(0x1b4fef,1,11),(0x1b4eb5,1,12),(0x12f7eb36,1,46),(0xda593,2,2),(0x1b513c,2,3),(0x1b526c,2,4),(0x1b4da7,2,5),(0x1b4dc3,2,6),(0x1b4fa7,2,7),(0x1b5451,2,8),(0x1b5471,2,9),(0x1b4e81,2,10),(0x1b4b95,2,11),(0x1b4d5b,2,12),(0xda79a,3,3),(0x1b5272,3,4),(0x1b4da6,3,5),(0x1b4dce,3,6),(0x1b4fe3,3,7),(0x1b4ae3,3,8),(0x1b4d01,3,9),(0x1b4faf,3,10),(0x1b5253,3,11),(0x1b5281,3,12),(0xda5a7,4,4),(0x1b5037,4,5),(0x1b50b5,4,6),(0x1b51d3,4,7),(0x1b4bae,4,8),(0x1b4ba8,4,9),(0x1b5279,4,10),(0x1b52cf,4,11),(0x1b4ed9,4,12),(0xda7e6,5,5),(0x1b4fd4,5,6),(0x1b4dc4,5,7),(0x1b531f,5,8),(0x1b522f,5,9),(0x1b4e60,5,10),(0x1b4d3c,5,11),(0x1b4ec0,5,12),(0xda7a8,6,6),(0x1b4da8,6,7),(0x1b52e1,6,8),(0x1b51fb,6,9),(0x1b4df4,6,10),(0x1b4cfd,6,11),(0x1b4ece,6,12),(0xda7f9,7,7),(0x1b4d7e,7,8),(0x1b4f34,7,9),(0x1b4fc2,7,10),(0x1b50d0,7,11),(0x1b5068,7,12),(0xda50c,8,8),(0x1b49f8,8,9),(0x1b5124,8,10),(0x1b5345,8,11),(0x1b51aa,8,12),(0xda500,9,9),(0x1b5178,9,10),(0x1b53cc,9,11),(0x1b50d4,9,12),(0xda56a,10,10),(0x1b4edc,10,11),(0x1b51fa,10,12),(0xda60b,11,11),(0x1b4ce4,11,12),(0x3583509c,11,34),(0xc33329d,11,35),(0x3a07a271,11,47),(0xbab2d3ea,11,51),(0x5ee1669a,11,53),(0xda667,12,12),(0xf8c52ab,12,34),(0x815eafb,13,52),(0xf24d12f,14,34),(0x1ac12ba1,14,43),(0x162404,14,47),(0x442a603,16,47),(0x14d6a11d,17,34),(0x3fb412e,17,43),(0x32cb662,18,29),(0x27a077f7,18,47),(0x5a39fa7,18,49),(0x1bd685c,19,43),(0x2275d53b,24,34),(0x2cedf4ad,24,36),(0x1cb357ad,25,34),(0x6b3d999,25,43),(0x16a10fac,25,46),(0x165eab27,25,52),(0x27aad1e,26,34),(0x90e3537,26,43),(0x14e5d4b,27,43),(0x16f19d1d,29,36),(0x445256,29,39),(0x4284237,29,43),(0x32142fb,29,52),(0xbe0f7b,29,53),(0xac7e464,29,55),(0x4d2f76b6,32,36),(0x732c9b6,34,42),(0x8de1ce84,34,45),(0xd28c6fba,34,47),(0x1cfed26d,34,52),(0xb4cfe8e8,34,53),(0x10f127b37,34,55),(0xa061da,35,39),(0x77a22678,35,46),(0x49c175ee,35,49),(0x13db1768,36,46),(0x8379bd32,36,47),(0xcc75ca70,36,49),(0xa0fbf129,36,50),(0x145bb14b,36,53),(0x11543fd2,36,55),(0xb7a07c,39,50),(0xf84d63,39,51),(0xb582c7,39,54),(0x7648a0,40,54),(0x1204a1d,42,47),(0x7bf160a,43,44),(0x6b6e72cc,43,47),(0x7fedb79,43,54),(0x45ee3cd0,46,53),(0x1b82428b,46,55),(0x81a54b4,47,49),(0x6859b17c,47,51),(0x39f26e7e,47,52),(0x38185af8,49,52),(0x253143e4,49,54),(0x1cabda22,52,52),(0x6849f457,52,53),(0x1a6faa0,52,55),(0x75198bf,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x21ed146,![2,3,1,1,2,-2,-1,-2,-3,-2,-1,3,4]),(0x1ad47,![40,-22,21,24,-31,-2,0,17,6,-31,8,4,10]),(0x42c8d,![8,21,10,-40,-31,30,30,-33,17,-12,-9,-12,14]),(0xb0c2c,![21,-25,29,-14,-15,16,16,2,-40,-40,2,23,23]),(0x3232c96,![2,2,3,0,3,-4,-4,0,-1,-1,-1,0,2]),(0xf2115,![2,21,9,-14,-12,11,11,-5,13,13,-40,11,17]),(0x3ffbb,![25,-33,-14,40,-23,5,5,27,24,15,4,-20,-31]),(0x6baa1,![8,-10,-1,40,25,-28,-28,16,-29,-40,30,-8,23]),(3771,![2,-11,25,-3,-40,16,16,-3,-22,-24,25,22,-8])]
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
theorem conclusion : AffineWireTree.Solves t14908 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14908

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve14908 : AffineWireTree.Solves t14908 goal := N14908.conclusion
theorem solve14907 : AffineWireTree.Solves t14907 goal := N14907.conclusion
theorem solve14906 : AffineWireTree.Solves t14906 goal := N14906.conclusion
theorem solve14905 : AffineWireTree.Solves t14905 goal := AffineWireTree.combine t14905 l14905 goal solve14906 solve14907
theorem solve14904 : AffineWireTree.Solves t14904 goal := AffineWireTree.combine t14904 l14904 goal solve14905 solve14908
theorem solve14903 : AffineWireTree.Solves t14903 goal := N14903.conclusion
theorem solve14902 : AffineWireTree.Solves t14902 goal := N14902.conclusion
theorem solve14901 : AffineWireTree.Solves t14901 goal := AffineWireTree.combine t14901 l14901 goal solve14902 solve14903
theorem solve14900 : AffineWireTree.Solves t14900 goal := AffineWireTree.combine t14900 l14900 goal solve14901 solve14904
theorem solve14899 : AffineWireTree.Solves t14899 goal := N14899.conclusion
theorem solve14898 : AffineWireTree.Solves t14898 goal := N14898.conclusion
theorem solve14897 : AffineWireTree.Solves t14897 goal := N14897.conclusion
theorem solve14896 : AffineWireTree.Solves t14896 goal := AffineWireTree.combine t14896 l14896 goal solve14897 solve14898
theorem solve14895 : AffineWireTree.Solves t14895 goal := N14895.conclusion
theorem solve14894 : AffineWireTree.Solves t14894 goal := AffineWireTree.combine t14894 l14894 goal solve14895 solve14896
theorem solve14893 : AffineWireTree.Solves t14893 goal := N14893.conclusion
theorem solve14892 : AffineWireTree.Solves t14892 goal := N14892.conclusion
theorem solve14891 : AffineWireTree.Solves t14891 goal := AffineWireTree.combine t14891 l14891 goal solve14892 solve14893
theorem solve14890 : AffineWireTree.Solves t14890 goal := AffineWireTree.combine t14890 l14890 goal solve14891 solve14894
theorem solve14889 : AffineWireTree.Solves t14889 goal := AffineWireTree.combine t14889 l14889 goal solve14890 solve14899
theorem solve14888 : AffineWireTree.Solves t14888 goal := N14888.conclusion
theorem solve14887 : AffineWireTree.Solves t14887 goal := N14887.conclusion
theorem solve14886 : AffineWireTree.Solves t14886 goal := AffineWireTree.combine t14886 l14886 goal solve14887 solve14888
theorem solve14885 : AffineWireTree.Solves t14885 goal := AffineWireTree.combine t14885 l14885 goal solve14886 solve14889
theorem solve14884 : AffineWireTree.Solves t14884 goal := N14884.conclusion
theorem solve14883 : AffineWireTree.Solves t14883 goal := N14883.conclusion
theorem solve14882 : AffineWireTree.Solves t14882 goal := N14882.conclusion
theorem solve14881 : AffineWireTree.Solves t14881 goal := N14881.conclusion
theorem solve14880 : AffineWireTree.Solves t14880 goal := AffineWireTree.combine t14880 l14880 goal solve14881 solve14882
theorem solve14879 : AffineWireTree.Solves t14879 goal := AffineWireTree.combine t14879 l14879 goal solve14880 solve14883
theorem solve14878 : AffineWireTree.Solves t14878 goal := N14878.conclusion
theorem solve14877 : AffineWireTree.Solves t14877 goal := N14877.conclusion
theorem solve14876 : AffineWireTree.Solves t14876 goal := AffineWireTree.combine t14876 l14876 goal solve14877 solve14878
theorem solve14875 : AffineWireTree.Solves t14875 goal := AffineWireTree.combine t14875 l14875 goal solve14876 solve14879
theorem solve14874 : AffineWireTree.Solves t14874 goal := AffineWireTree.combine t14874 l14874 goal solve14875 solve14884
theorem solve14873 : AffineWireTree.Solves t14873 goal := N14873.conclusion
theorem solve14872 : AffineWireTree.Solves t14872 goal := N14872.conclusion
theorem solve14871 : AffineWireTree.Solves t14871 goal := N14871.conclusion
theorem solve14870 : AffineWireTree.Solves t14870 goal := AffineWireTree.combine t14870 l14870 goal solve14871 solve14872
theorem solve14869 : AffineWireTree.Solves t14869 goal := AffineWireTree.combine t14869 l14869 goal solve14870 solve14873
theorem solve14868 : AffineWireTree.Solves t14868 goal := N14868.conclusion
theorem solve14867 : AffineWireTree.Solves t14867 goal := N14867.conclusion
theorem solve14866 : AffineWireTree.Solves t14866 goal := N14866.conclusion
theorem solve14865 : AffineWireTree.Solves t14865 goal := N14865.conclusion
theorem solve14864 : AffineWireTree.Solves t14864 goal := AffineWireTree.combine t14864 l14864 goal solve14865 solve14866
theorem solve14863 : AffineWireTree.Solves t14863 goal := AffineWireTree.combine t14863 l14863 goal solve14864 solve14867
theorem solve14862 : AffineWireTree.Solves t14862 goal := AffineWireTree.combine t14862 l14862 goal solve14863 solve14868
theorem solve14861 : AffineWireTree.Solves t14861 goal := AffineWireTree.combine t14861 l14861 goal solve14862 solve14869
theorem solve14860 : AffineWireTree.Solves t14860 goal := N14860.conclusion
theorem solve14859 : AffineWireTree.Solves t14859 goal := N14859.conclusion
theorem solve14858 : AffineWireTree.Solves t14858 goal := N14858.conclusion
theorem solve14857 : AffineWireTree.Solves t14857 goal := AffineWireTree.combine t14857 l14857 goal solve14858 solve14859
theorem solve14856 : AffineWireTree.Solves t14856 goal := AffineWireTree.combine t14856 l14856 goal solve14857 solve14860
theorem solve14855 : AffineWireTree.Solves t14855 goal := AffineWireTree.combine t14855 l14855 goal solve14856 solve14861
theorem solve14854 : AffineWireTree.Solves t14854 goal := AffineWireTree.combine t14854 l14854 goal solve14855 solve14874
theorem solve14853 : AffineWireTree.Solves t14853 goal := AffineWireTree.combine t14853 l14853 goal solve14854 solve14885
theorem solve14852 : AffineWireTree.Solves t14852 goal := AffineWireTree.combine t14852 l14852 goal solve14853 solve14900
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
    have v14847 : Valid t14847 x := by
      refine push_valid 38 t12105 ⟨negLinear l12105, true⟩ x v12105 ?_
      change 0 < evalLinear (negLinear l12105) x
      rw [evalLinear_neg, e12105]
      exact neg_pos.mpr (hneg 4921 (by decide))
    have e14847 : evalLinear l14847 x = signedMass w 3407 := eval_mask w 3407 l14847 (by decide +kernel)
    have v14848 : Valid t14848 x := by
      refine push_valid 38 t14847 ⟨l14847, false⟩ x v14847 ?_
      change 0 ≤ evalLinear l14847 x
      rw [e14847]
      exact hpos 3407 (by decide)
    have e14848 : evalLinear l14848 x = signedMass w 5767 := eval_mask w 5767 l14848 (by decide +kernel)
    have v14849 : Valid t14849 x := by
      refine push_valid 38 t14848 ⟨l14848, false⟩ x v14848 ?_
      change 0 ≤ evalLinear l14848 x
      rw [e14848]
      exact hpos 5767 (by decide)
    have e14849 : evalLinear l14849 x = signedMass w 3417 := eval_mask w 3417 l14849 (by decide +kernel)
    have v14850 : Valid t14850 x := by
      refine push_valid 38 t14849 ⟨l14849, false⟩ x v14849 ?_
      change 0 ≤ evalLinear l14849 x
      rw [e14849]
      exact hpos 3417 (by decide)
    have e14850 : evalLinear l14850 x = signedMass w 3406 := eval_mask w 3406 l14850 (by decide +kernel)
    have v14851 : Valid t14851 x := by
      refine push_valid 38 t14850 ⟨l14850, false⟩ x v14850 ?_
      change 0 ≤ evalLinear l14850 x
      rw [e14850]
      exact hpos 3406 (by decide)
    have e14851 : evalLinear l14851 x = signedMass w 4782 := eval_mask w 4782 l14851 (by decide +kernel)
    have v14852 : Valid t14852 x := by
      refine push_valid 38 t14851 ⟨l14851, false⟩ x v14851 ?_
      change 0 ≤ evalLinear l14851 x
      rw [e14851]
      exact hpos 4782 (by decide)
    exact solve14852 x (fun j => hw.nonneg _) (weights_mass w hw) v14852
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
