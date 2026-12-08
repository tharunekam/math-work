import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1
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

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
def t0 := roots 4 true
def l0 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1792 := AffineClosure.negative t0 l0
def l1792 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2808 := AffineClosure.negative t1792 l1792
def l2808 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2809 := AffineClosure.positive t2808 l2808
def l2809 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2887 := AffineClosure.negative t2809 l2809
def l2887 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3261 := AffineClosure.negative t2887 l2887
def l3261 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3517 := AffineClosure.negative t3261 l3261
def l3517 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3518 := AffineClosure.positive t3517 l3517
def l3518 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3519 := AffineClosure.positive t3518 l3518
def l3519 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,1]
def t3520 := AffineClosure.positive t3519 l3519
def l3520 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3521 := AffineClosure.positive t3520 l3520
def l3521 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t3522 := AffineClosure.positive t3521 l3521
def t3523 := AffineClosure.negative t3521 l3521
def t3524 := AffineClosure.negative t3520 l3520
def l3524 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t3525 := AffineClosure.positive t3524 l3524
def t3526 := AffineClosure.negative t3524 l3524
def l3526 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t3527 := AffineClosure.positive t3526 l3526
def l3527 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t3528 := AffineClosure.positive t3527 l3527
def t3529 := AffineClosure.negative t3527 l3527
def t3530 := AffineClosure.negative t3526 l3526
def l3530 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,-1,1,1,1,1]
def t3531 := AffineClosure.positive t3530 l3530
def l3531 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t3532 := AffineClosure.positive t3531 l3531
def l3532 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t3533 := AffineClosure.positive t3532 l3532
def t3534 := AffineClosure.negative t3532 l3532
def l3534 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t3535 := AffineClosure.positive t3534 l3534
def t3536 := AffineClosure.negative t3534 l3534
def t3537 := AffineClosure.negative t3531 l3531
def l3537 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3538 := AffineClosure.positive t3537 l3537
def l3538 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,-1,1,1,1,1]
def t3539 := AffineClosure.positive t3538 l3538
def t3540 := AffineClosure.negative t3538 l3538
def t3541 := AffineClosure.negative t3537 l3537
def l3541 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,1,-1,-1,-1]
def t3542 := AffineClosure.positive t3541 l3541
def l3542 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3543 := AffineClosure.positive t3542 l3542
def t3544 := AffineClosure.negative t3542 l3542
def t3545 := AffineClosure.negative t3541 l3541
def t3546 := AffineClosure.negative t3530 l3530
def l3546 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t3547 := AffineClosure.positive t3546 l3546
def t3548 := AffineClosure.negative t3546 l3546
def l3548 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3549 := AffineClosure.positive t3548 l3548
def l3549 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3550 := AffineClosure.positive t3549 l3549
def t3551 := AffineClosure.negative t3549 l3549
def t3552 := AffineClosure.negative t3548 l3548
def t3553 := AffineClosure.negative t3519 l3519
def l3553 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3554 := AffineClosure.positive t3553 l3553
def t3555 := AffineClosure.negative t3553 l3553
end W113Vega13.C04

namespace W113Vega13.C04.N3522
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3522
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3522.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xf15e5205a2f9a8b8,0x11012000011,[.raw 2 0x3d77ff5 24 0x1320264345f31042b0221021e02192a122a112a0f01cd13]⟩,⟨2,0x13d4a6cbec374e420,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xa3e9df25042bc5f0,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1930012b01263222190901330131013006]⟩,⟨2,0xaa18133126db68ac,0x1100102111100,[.raw 2 0x17df55f 24 0x64345f31042b0221021e02192a122a112a0f01cd13013202]⟩,⟨2,0xd5bc3b7a583ff890,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5341422021d021802160215020e0f0f013102]⟩,⟨2,0x355f79298e7ea750,0x1011012000111,[.raw 2 0x1d77fd5 23 0x32341930012b192801260a1d0a180a16140e6413013102]⟩,⟨2,0x535ba69d7a5098b8,0x100102111100,[.raw 2 0x37df55f 28 0x196330293317d2e0b2b06263c200a1f0a1932173c1104bf15013002]⟩,⟨2,0x9d364c30c2e22a94,0x100100111120,[.raw 2 0x37df55f 34 0x4135463302b131232d0f2b018222521d0e1c381a28180e1238101c0f039a1b013002]⟩,⟨2,0x91e9c80de756ad68,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13602072b02de230420021e041a02164c134812020e4a0d02ed15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3522.length) := [(0xa1677b6c8d6504cc0,0,36),(0x76b247af79a1592f0,4,4),(0x8050f4ea5200373e0,10,15),(0x3be1bce572a7560840,10,36),(0xad60cc9bf6cbfe838,10,49),(0xc7b471538d0e7ef68,10,54),(0x29c8f367e2efd6e28,12,26),(0xfc85def3a54c58588,12,47),(0x6ef363414d56ea3d0,12,49),(0x17bd41897eb9dea30,13,36),(0x603f854ab60c43b70,13,50),(0x82ee77e0e4922350,13,52),(0xe46147c77d8866ca,13,53),(0x35ede3189d8b3f780,14,36),(0x10c1eac5d861f70f0,14,45),(0xc5fa7d2ca36af078,14,50),(0x1deb9cf505343d728,14,53),(0x1365ae3c79d130288,14,54),(0x34016199c72ef7a,15,43),(0xb6226c1c93ff4b74,15,51),(0x1e8277eeaefff8bdc,15,53),(0x13f186a452d5e3c1c,16,24),(0x20bec13e60ea7484,16,43),(0x732c118e3d086e94,16,51),(0x172215c0bf55c764,17,43),(0x1d0b3991ff2228c20,18,18),(0x121ec14aa8515a768,18,29),(0x1f2a481d1b7afd90,18,43),(0xef58178162ec7c8,18,45),(0x558e7ebdb3d05b78,19,29),(0x123865ff27e2c33c,20,43),(0xa0a629b7220bcf8,22,29),(0x510d4887c8adf5b0,22,34),(0xac1edf1db87bee60,22,36),(0x3144eae53b0f2694,22,53),(0x109df837540f024cc,23,24),(0xd260e467d6b9c20,23,43),(0xb02730636daf10bc,24,26),(0x19a1c0c20db8a93b8,24,29),(0x86ee4f46445ee73bc,24,34),(0x15d2d32f34d3058,24,41),(0x2a2dad82b737bc45a,24,44),(0x2159ab16868c5326,24,45),(0x599c5039bd8eeec84,24,49),(0x2fcb5b7d9b065ce20,24,50),(0xe66da062b8a3e638,24,51),(0x907c4373baffe85c,25,51),(0xc3509d0881833980,26,29),(0x5f88608e02ba9f810,26,34),(0x8947002f027b988,26,43),(0x4c824fdaef6d46aea,26,53),(0x1a389aa8693d54fd8,27,53),(0x42c47ece3ffbdc390,28,34),(0x636e147bc7eb892c8,28,49),(0x230f45e70dc2c7676,28,53),(0x84bee83dd8435e58,28,54),(0xa365f550ae6e97b0,29,29),(0x4cbab3ea9e1d12578,29,34),(0x42da58ea9f9b9754,29,44),(0x210e585658fb2be1c,29,45),(0x3212923bd71578b8c,29,50),(0x2ccf26d2089f12326,29,53),(0xc481415b9179c38,30,43),(0x202c64595a81c996,32,43),(0x15d576d42480aad4,33,43),(0x9fde04684c629f08,33,53),(0x48b57ad9e35e05930,34,40),(0x4ef4a1ed9c07d5ef0,34,48),(0x831b054a0e32a8f38,34,50),(0xfb7f04b83e2dbd260,34,52),(0xbb018aaf611123d48,36,50),(0xf6671e0854f6f0198,36,51),(0x197361e830f4c20,38,43),(0x15873dd54ca3fabf,38,53),(0xae2c1cf263b30ae,39,53),(0x32fa14c0e5554c7,41,43),(0xd588dbde6286f4,42,43),(0xffc9a0a6e09dcb4,42,53),(0x6b1760cabe73bf43e,45,51),(0x961ce6a388136f0c6,50,50),(0x10de27d40cde8b242,50,52),(0x71c70254c489fd114,50,54),(0x4269a1e14242d1ea8,51,54)]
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
theorem conclusion : AffineWireTree.Solves t3522 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3522

namespace W113Vega13.C04.N3523
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3523
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3523.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,54774,0x11012000011,[.raw 2 0x3d77ff5 24 0x1320264345f31042b0221021e02192a122a112a0f01cd13]⟩,⟨2,57454,0x11021000011,[.raw 2 0x3d7dff5 23 0x13202053605350a31052e0a240a220618020f020e0f13]⟩,⟨2,0x22614,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x30cb7,0x1100120111100,[.raw 2 0x17df55f 23 0x53605350a31052e0a240a220618020f020e0f13013202]⟩,⟨2,0x408ab,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5341422021d021802160215020e0f0f013102]⟩,⟨2,40970,0x1100102111100,[.raw 2 0x17df55f 24 0x64345f31042b0221021e02192a122a112a0f01cd13013202]⟩,⟨2,90862,0x1101001010021,[.raw 2 0x177ddfd 29 0x136020f3505332d321931012b28241e220620061802160a14040f2d19]⟩,⟨2,0x1cfc6,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1930012b01263222190901330131013006]⟩,⟨2,32168,0x100102111100,[.raw 2 0x37df55f 28 0x196330293317d2e0b2b06263c200a1f0a1932173c1104bf15013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3523.length) := [(5115,0,0),(10810,0,1),(11406,0,2),(9873,0,3),(11876,0,4),(9429,0,5),(9907,0,6),(11519,0,7),(11263,0,8),(10938,0,9),(10880,0,10),(11787,0,11),(9781,0,12),(0x111b75,0,53),(0xf919b,0,54),(5217,1,1),(10783,1,2),(9786,1,3),(10559,1,4),(10601,1,5),(10784,1,6),(11402,1,7),(11226,1,8),(11237,1,9),(11158,1,10),(11587,1,11),(10590,1,12),(5300,2,2),(10526,2,3),(10094,2,4),(11180,2,5),(11285,2,6),(10703,2,7),(10969,2,8),(10928,2,9),(10802,2,10),(10603,2,11),(11271,2,12),(5158,3,3),(11351,3,4),(10605,3,5),(10295,3,6),(11637,3,7),(10824,3,8),(0x7a675,3,9),(11463,3,10),(12086,3,11),(10015,3,12),(0xc1093,3,29),(76029,3,42),(5899,4,4),(10377,4,5),(11022,4,6),(10537,4,7),(11317,4,8),(10518,4,9),(10397,4,10),(10127,4,11),(0x4874db,4,12),(5864,5,5),(10537,5,6),(10837,5,7),(9434,5,8),(10723,5,9),(11524,5,10),(11080,5,11),(10309,5,12),(5122,6,6),(11158,6,7),(10463,6,8),(10850,6,9),(11107,6,10),(11394,6,11),(10084,6,12),(5017,7,7),(10896,7,8),(10415,7,9),(10090,7,10),(9740,7,11),(11398,7,12),(5976,8,8),(10865,8,9),(10057,8,10),(10986,8,11),(10444,8,12),(5317,9,9),(10369,9,10),(10351,9,11),(10903,9,12),(5306,10,10),(9786,10,11),(11326,10,12),(0x1008fe,10,15),(32773,10,25),(0x825886,10,34),(0xc45864,10,36),(0x320bd,10,43),(0xc0498,10,48),(0x9574e,10,49),(0x321e3d,10,50),(0x211808,10,52),(4661,11,11),(11696,11,12),(4938,12,12),(8168,12,43),(0x3f44a4,12,54),(15821,13,43),(0x52a79,13,53),(0x17167c,14,36),(12826,14,43),(0x7181d,14,49),(0x6e84d,14,50),(0x18ec0,14,53),(0x3baa0,15,53),(0x5a49d,16,24),(26490,16,43),(20342,19,24),(5649,20,43),(0x215c4,20,45),(0x36506,20,50),(0x3785d,22,24),(0x3a5ec,22,49),(0x9cd3a,22,53),(0x2d429,22,54),(0x22304,24,25),(11460,24,26),(0x2a7f4,24,29),(0x12c2ce,24,34),(0x13685d,24,36),(0x6a035,24,40),(0x62d0b,24,49),(0x55b5b,24,50),(0x317d5,24,53),(0xad849,24,54),(0x32356,26,53),(1824,27,45),(0x2f146,27,53),(0x19d79,28,34),(5241,29,29),(0x105a80,29,34),(24229,29,45),(0x7ff65,29,49),(0x9da4b,29,50),(0x57ed0,29,53),(0xa7c70,29,54),(0x38e87,33,53),(41226,34,36),(85085,34,43),(0xb49cbb,34,48),(0x6519ed,34,51),(0x3928b,34,52),(48681,36,42),(0x3db5f7,36,51),(19651,38,53),(2276,42,43),(15100,42,50),(1238,43,43),(5723,43,48),(15568,43,52),(0x1b6971,45,51),(0x38f088,48,50),(54501,48,51),(0x3d427,48,52),(0x25ed6,48,54),(45800,49,51),(0xd469e,50,52),(0x43aca,50,53),(0x334b3,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(395,![9,-3,2,-12,40,-1,-3,-2,-22,-16,13,-18,9]),(1056,![32,15,-11,31,-16,14,21,-27,3,-11,-21,-40,30]),(816,![26,8,-1,-3,22,-40,-5,5,38,2,-19,3,-2])]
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
theorem conclusion : AffineWireTree.Solves t3523 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3523

namespace W113Vega13.C04.N3525
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3525
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3525.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x46f05f99429681f05af2,0x21011000011,[.raw 2 0x3f75ff5 13 0x132021936012b012632221909]⟩,⟨2,0x21434868a9056a88ffc6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x19bcd3532edf33b23c6e,0x1110012000111,[.raw 2 0x15f7fd5 10 0x134020b040135020304]⟩,⟨2,0x5694c207edec53c6984,0x1100100111102,[.raw 2 0x17df55f 8 0x133020c04013202]⟩,⟨2,0xe2d217c6ab10574122a,0x1110012001111,[.raw 2 0x15f7f55 10 0x134020b020306013502]⟩,⟨2,0x218289a3ca9daba06ce,0x100100111120,[.raw 2 0x37df55f 31 0x5360f3323310a2d022b14220a1d081a041802120810040f0a03371b013002]⟩,⟨2,0x209c50bca2fbafce396c,0x1100100111120,[.raw 2 0x17df55f 33 0x643673310f2f0f2b01aa220c1d121a221806133a123a10180f280d02931b013202]⟩,⟨2,0x8c922323c2996b42aa4,0x1110101021001,[.raw 2 0x15ddf7d 32 0x136022d354133553214312d2d062b46234622041a06192a18120f1c0d01821b]⟩,⟨2,0x599e6d63b58932b935e,0x1102111000,[.raw 2 0x3f5f57f 10 0x1350203040134020b04]⟩,⟨2,0x149d55f97f5e6f6ae89a,0x101101210000,[.raw 2 0x375ddff 12 0x135020b0401340222020306]⟩,⟨2,0x7251c8109f21fe197ba,0x100101211001,[.raw 2 0x37ddd7d 17 0x13301310130061930012b012632221909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3525.length) := [(0x64ce871499c3d6a25fc8,12,25),(0x99eee41834cbd9c0774,13,13),(0x9bc30f16c19228ad27c,13,43),(0x7f5b053098a60ae136d4,13,44),(0x260664c9c1b8edc32cc,13,48),(0x36e6dfbfc84dd6870a4c,13,51),(0x4e3e9c43dbedd94252d8,14,36),(0x594f9fbbabd4eb7aa632,14,46),(0x9986a22b6ab12667fa4,15,15),(0x84374cd804636468e14,15,16),(0x111ff9cce0a820495820c,15,36),(0x11437eb39c17457f4fc,15,43),(0x4bf5a00ed13bb73ec754,15,51),(0x46e381383175ee90780,15,54),(0x4f0357363c48a7d73b18,16,24),(0x2de6f2ef27458753074c,16,50),(0x73e24cbaf494e789e3fa,16,51),(0xcdb85f35022e7c44cbaa,16,54),(0x50887f3a1bb34b46d14,17,43),(0x51ec4d6dc7ffb2bb0b16,17,49),(0x2cfeebfffd5cdff18000,18,18),(0x1a566e59dcd412670dbc,18,49),(0x405e758fd3761cd26d38,18,53),(0x5fec26a5f8c4fa92f312,18,54),(0x8c00979721ac5ea60558,19,50),(0x3b773b7eafd690307c2,21,45),(0x50ddd6cb03b46094b7c,22,36),(0x694c7b77127001df7948,23,34),(0x273eef38fc905b51bc62,23,45),(0x210b05f39b2c7d5f386c,24,25),(0x4aa7ba6eae128dedcb3c,24,26),(0x165e8c4c242e5272cd28,24,36),(0xe0622f5d1dbf6690a106,24,44),(0x38ef11e11926ee07f028,24,46),(0xda45c83a500ef2d286a,24,52),(0x29306213f146ae351b4,25,29),(0x1e235e2b90f498cf14b78,25,34),(0x97e3568b09d25f19364,25,43),(0x4b8f93987710e1571fa,25,48),(0x109bc428130cac5554236,25,54),(0x9938e07ffb99b8360314,26,34),(0x14ad8c7c1f059d3ea8a,26,43),(0x2b1a658ab9f8e343d728,26,45),(0x8326a6daabff9b5f7310,26,54),(0xa3bde3b37bcd3c6faa8,27,50),(0x74404093624b55f739a2,28,45),(0x18eac4e7304e92873c44,28,49),(0x4207a35a7c2110860944,29,36),(0x6689d3846b5bf80565ce,29,49),(0x56a8c8b8b8c74454332e,29,51),(0x1a4f42c7a0f7bd70d377c,30,34),(0x3cab283ef7b11a8a90a,30,43),(0x6bfa926b25280768f0b6,30,54),(0x445f5df005ce0adfbfe,31,43),(0x5edc2f751e970c1ce85e,31,45),(0x20baf3c5d04fb21e19fc,31,50),(0x398bc7c26fb5d3876994,31,51),(0x57fbcc979e7cf575f79c,32,34),(0x199af57de392e29c2d6,32,39),(0x48d6f5e51e4a9a3c0c5a,32,54),(0x64183167859885b48bc0,33,34),(0x687eaa49a9dfd5942138,33,54),(0x47ea2679f0c33418f00,34,38),(0x4cf7720c1a65ece03ba,35,39),(0x359036436b09c052552,36,38),(0x2ca6c7773a54eea063,38,43),(0x578e44b53c5a3198303,38,45),(0x952f01c8e7027bdcdd6,38,54),(0x1983e2df4b72f9685f8,39,43),(0xe6d77a0b8dda0afdb9,39,49),(0x7a34b870f8c3e00311,41,43),(0x60325c5d635d7b39552,42,50),(0x2fb58cb89de2f146f8,43,43),(0x6adaea1b05c5180bb8e,43,49),(0x12a388c9e0c7ad9d4276,43,51),(0xa878b48d8fbf90495c0d,44,44),(0x9bfb31d5f43037efff60,49,53),(0x911ff9827d080760b369,51,51),(0x101dd8075fdf4e84b832,52,54),(0x64fbeb29f6c5870ef5d3,53,53),(0x1ad164e240d4b72d00f,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3525 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3525

namespace W113Vega13.C04.N3528
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3528.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,25575,0x11012000011,[.raw 2 0x3d77ff5 24 0x1320264345f31042b0221021e02192a122a112a0f01cd13]⟩,⟨2,0x45dd5,0x11021000011,[.raw 2 0x3d7dff5 33 0x1320201d23869336931082b081f041a04192e182617041304115c0f540d03b81b]⟩,⟨2,0x234e1,0x1100120111100,[.raw 2 0x17df55f 33 0x1d23869336931082b081f041a04192e182617041304115c0f540d03b81b013202]⟩,⟨2,76384,0x1100102111100,[.raw 2 0x17df55f 24 0x64345f31042b0221021e02192a122a112a0f01cd13013202]⟩,⟨2,0x1993d,0x1110210001111,[.raw 2 0x15f7f55 10 0x1370224020b06013502]⟩,⟨2,0x3ae48,0x1001010200110,[.raw 2 0x1f77fd7 14 0x136020c04013301310130020a08]⟩,⟨2,57872,0x1110010201111,[.raw 2 0x15f7f55 12 0x13702240223020b08013502]⟩,⟨2,671,0x1110010200111,[.raw 2 0x15f7fd5 14 0x1340222020b0601370135013106]⟩,⟨2,45809,0x1100120101100,[.raw 2 0x17df75f 8 0x138020132020404]⟩,⟨2,828,0x110210001111,[.raw 2 0x35f7f55 14 0x1370133012d0224080135020c04]⟩,⟨2,16099,0x1102111000,[.raw 2 0x3f5f57f 12 0x13701350131060134020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3528.length) := [(24435,0,0),(47545,0,1),(47384,0,2),(48274,0,3),(48064,0,4),(48764,0,5),(48783,0,6),(48124,0,7),(48783,0,8),(48790,0,9),(48310,0,10),(48224,0,11),(48661,0,12),(24511,1,1),(49624,1,2),(48858,1,3),(47728,1,4),(47748,1,5),(47762,1,6),(48342,1,7),(48055,1,8),(48170,1,9),(47801,1,10),(48153,1,11),(48017,1,12),(25381,2,2),(48663,2,3),(47174,2,4),(47976,2,5),(47959,2,6),(47438,2,7),(47698,2,8),(47804,2,9),(47942,2,10),(47287,2,11),(47876,2,12),(23957,3,3),(48233,3,4),(48267,3,5),(48213,3,6),(48049,3,7),(48219,3,8),(48137,3,9),(48134,3,10),(48175,3,11),(48147,3,12),(24826,4,4),(48275,4,5),(48239,4,6),(49008,4,7),(48337,4,8),(48256,4,9),(48821,4,10),(48386,4,11),(48522,4,12),(24341,5,5),(48627,5,6),(48115,5,7),(48240,5,8),(48207,5,9),(48688,5,10),(48557,5,11),(48351,5,12),(24336,6,6),(48118,6,7),(48218,6,8),(48204,6,9),(48727,6,10),(48565,6,11),(48340,6,12),(24396,7,7),(48661,7,8),(48661,7,9),(48090,7,10),(48093,7,11),(48510,7,12),(24259,8,8),(48458,8,9),(48065,8,10),(49215,8,11),(48254,8,12),(24231,9,9),(48032,9,10),(49174,9,11),(48253,9,12),(24606,10,10),(47726,10,11),(48512,10,12),(0x39972b,10,49),(46740,10,50),(0x62f07,10,52),(23549,11,11),(48837,11,12),(24146,12,12),(0xd3f08,12,13),(0x50ee4,12,24),(0x19cb8d,12,26),(0xb7a4c,12,51),(0x5a345,12,52),(0x28bf8,13,29),(0xdc187,13,34),(0x24f3f,13,36),(9888,13,43),(46838,13,49),(0x8b3f1,13,55),(0xbdf62,14,36),(0xd5588,14,49),(0x3688c,14,55),(0xb2ca0,15,34),(0x15fb69,15,36),(93692,15,49),(0xa0e96,15,55),(4075,16,43),(0x1c0be,17,55),(14076,18,18),(34359,18,24),(0x1fbf4,18,49),(15133,19,43),(9752,20,43),(0x8b87f,22,36),(7621,24,29),(0x1529ec,24,34),(8369,24,43),(0xee466,24,49),(0x1e7d6,24,56),(3305,26,29),(0x5957a,26,34),(73158,26,36),(0xa5a73,26,55),(0x3e926,27,55),(0x43c78,28,36),(8487,29,43),(0x19699,29,49),(0x7b2d2,29,51),(0xa4593,29,56),(65761,30,55),(0x23b10,32,36),(8928,33,36),(94491,33,55),(0x797c7,34,49),(0x1d3004,34,50),(0x255005,34,51),(0x1c582d,34,52),(0xfc80b,34,56),(0x37de8,35,36),(0x6878a,36,46),(0x1acdca,36,51),(0x53f5b,36,52),(15830,38,49),(398,39,43),(1093,41,43),(16830,42,55),(1920,43,43),(25198,43,45),(6488,43,48),(50557,43,56),(0x7a0d9,45,51),(0xb7c8b,46,55),(0x14a427,48,50),(0xd4d20,49,51),(0x88dba,50,50),(0xebe47,50,53),(0x4c19f,51,56),(0x9b908,52,52),(0x79828,53,56),(0x18f5bf,55,56),(0x57c2b,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(725,![18,-24,24,4,-28,30,30,-40,-18,-18,35,-13,0]),(491,![22,2,-1,2,-40,3,3,-10,19,19,-32,17,-1]),(0x2b0f1,![1,0,1,0,0,-1,-1,1,-1,-1,1,4,-1]),(1451,![11,-3,8,1,-1,-6,-6,10,-14,-14,9,40,-11])]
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
theorem conclusion : AffineWireTree.Solves t3528 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3528

namespace W113Vega13.C04.N3529
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3529
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3529.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x45db1,0x11012000011,[.raw 2 0x3d77ff5 24 0x1320264345f31042b0221021e02192a122a112a0f01cd13]⟩,⟨2,0x27cf9,0x1011012000011,[.raw 2 0x1d77ff5 28 0x130020196330293317d2e0b2b06263c200a1f0a1932173c1104bf15]⟩,⟨2,0x1f094,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13502013701340131020b08]⟩,⟨2,2230,0x1101210000,[.raw 2 0x3f5ddff 12 0x13502013702240223020b08]⟩,⟨2,34679,0x100102111100,[.raw 2 0x37df55f 28 0x196330293317d2e0b2b06263c200a1f0a1932173c1104bf15013002]⟩,⟨2,0x1a9d1,0x1100102111100,[.raw 2 0x17df55f 24 0x64345f31042b0221021e02192a122a112a0f01cd13013202]⟩,⟨2,60397,0x1110012000111,[.raw 2 0x15f7fd5 12 0x134020b0401370135013106]⟩,⟨2,13137,0x1110010201111,[.raw 2 0x15f7f55 12 0x13702240223020b08013502]⟩,⟨2,27341,0x1110210001111,[.raw 2 0x15f7f55 10 0x1370224020b06013502]⟩,⟨2,0x20df4,0x1001010101120,[.raw 2 0x1f7775f 16 0x13701360131020c0801380224020b06]⟩,⟨2,42244,0x110101010021,[.raw 2 0x35dddfd 16 0x1380224020b06013701360131020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3529.length) := [(1529,0,0),(4041,0,1),(3898,0,2),(2946,0,3),(3404,0,4),(3286,0,5),(3296,0,6),(2982,0,7),(3256,0,8),(3236,0,9),(2929,0,10),(3406,0,11),(3144,0,12),(1246,1,1),(2267,1,2),(3519,1,3),(3321,1,4),(3607,1,5),(3575,1,6),(4137,1,7),(3843,1,8),(3869,1,9),(3732,1,10),(3591,1,11),(3762,1,12),(866,2,2),(2856,2,3),(3330,2,4),(4198,2,5),(4162,2,6),(3361,2,7),(3830,2,8),(3853,2,9),(3793,2,10),(4104,2,11),(3846,2,12),(1138,3,3),(3508,3,4),(4052,3,5),(4032,3,6),(2241,3,7),(3386,3,8),(3381,3,9),(2963,3,10),(4148,3,11),(0xa49765,3,12),(0x2edff9,3,51),(1793,4,4),(3250,4,5),(3262,4,6),(3606,4,7),(3414,4,8),(3434,4,9),(3261,4,10),(3400,4,11),(3404,4,12),(1532,5,5),(3070,5,6),(3505,5,7),(3113,5,8),(3123,5,9),(3678,5,10),(2827,5,11),(3249,5,12),(1552,6,6),(3466,6,7),(3141,6,8),(3140,6,9),(3668,6,10),(2819,6,11),(3250,6,12),(1399,7,7),(3442,7,8),(3399,7,9),(2421,7,10),(3972,7,11),(3171,7,12),(0x1d62a2,7,34),(0x2e19e6,7,55),(1625,8,8),(3290,8,9),(3119,8,10),(3254,8,11),(3282,8,12),(1634,9,9),(3115,9,10),(3250,9,11),(3229,9,12),(1693,10,10),(3429,10,11),(3256,10,12),(1387,11,11),(3278,11,12),(0xbdb3a,11,55),(0x7672f,11,56),(0x8db9a6,12,12),(0x1dbf01,12,18),(0x30dcd8,12,35),(0x1c958,12,43),(0x2cc437,12,51),(0x3c2d4b,12,56),(42911,13,13),(0x32371,13,29),(0x48d6e,13,36),(0x4ab9b,13,45),(0x6671d,13,50),(0x7e8dc,13,55),(0xfe223,15,34),(0xe1236,15,36),(22948,15,55),(0x270d5,16,51),(8978,17,43),(0x4c90e,17,51),(53246,18,24),(0x45db6,18,51),(0x8e888,18,54),(0x68a3a,22,34),(11740,22,43),(0x198625,24,34),(0x1273ad,24,48),(0x18c5b,24,49),(22339,24,50),(62444,25,29),(0x7214a,26,34),(0x1521a9,29,36),(0x4561a,29,49),(0x2f5cc,29,50),(0xc5791,29,51),(0x376eb,29,52),(0x3b85e,29,54),(4782,32,43),(0xab1db,32,49),(0x3d598,32,51),(0x1fceb5,34,36),(47266,34,43),(0x264f6f,34,49),(0x3f15e8,34,50),(0x1a0274,34,51),(0x1f777b,34,52),(0xe39a7,34,54),(0x317a4,36,36),(0x164027,36,45),(0x38c9d,36,50),(0x3916a9,36,52),(0xc2576,36,55),(0x8b9ae,36,56),(3057,38,43),(120,39,43),(452,42,43),(1945,43,43),(17163,43,51),(20241,43,53),(41135,43,55),(0x2cedd,45,51),(0x994fc,46,55),(2142,46,56),(0x2ad4c,47,51),(0x1f6328,49,53),(0x2e306b,49,55),(0x9d711,49,56),(0x10122e,50,50),(0x31849,51,55),(0x20dbf,51,56),(0xd3790,52,55),(0x40ded,54,55),(0x3463f,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(750,![10,16,-13,-15,17,-21,-21,38,14,14,-40,12,0]),(805,![27,-15,12,-40,23,-2,-2,11,-18,-18,18,-11,0]),(1298,![10,-8,17,40,-2,-18,-18,30,-2,-2,16,-25,0])]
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
theorem conclusion : AffineWireTree.Solves t3529 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3529

namespace W113Vega13.C04.N3533
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3533
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3533.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3446b,0x11012000011,[.raw 2 0x3d77ff5 24 0x1320264345f31042b0221021e02192a122a112a0f01cd13]⟩,⟨2,48110,0x1011012000011,[.raw 2 0x1d77ff5 28 0x130020196330293317d2e0b2b06263c200a1f0a1932173c1104bf15]⟩,⟨2,51182,0x1102111000,[.raw 2 0x3f5f57f 10 0x135020304012e020c04]⟩,⟨2,3049,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,15758,0x1100102111100,[.raw 2 0x17df55f 24 0x64345f31042b0221021e02192a122a112a0f01cd13013202]⟩,⟨2,36980,0x1100100111120,[.raw 2 0x17df55f 31 0x2831052b1e243c220a1d041a061816120a10100f0c0d500c3c035f1b013202]⟩,⟨2,0x1cf3c,0x110101010021,[.raw 2 0x35dddfd 14 0x13a0224020b060136020c020306]⟩,⟨2,85246,0x100102111100,[.raw 2 0x37df55f 28 0x196330293317d2e0b2b06263c200a1f0a1932173c1104bf15013002]⟩,⟨2,0x1ae40,0x101101210000,[.raw 2 0x375ddff 33 0x53905382d371e360a3505330a2d01260c1d021c04180e12551901340222020306]⟩,⟨2,76298,0x1001010100120,[.raw 2 0x1f777df 14 0x136020c04013a0224020b020308]⟩,⟨2,0x213ea,0x1001010101120,[.raw 2 0x1f7775f 14 0x136020c020306013a0224020b06]⟩,⟨2,0x197a0,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3533.length) := [(5641,0,0),(11485,0,1),(10379,0,2),(10699,0,3),(11007,0,4),(11733,0,5),(10142,0,6),(10586,0,7),(10386,0,8),(11533,0,9),(9870,0,10),(9619,0,11),(10710,0,12),(0x603b9,0,24),(23918,0,43),(6090,1,1),(11047,1,2),(10450,1,3),(10543,1,4),(10759,1,5),(10227,1,6),(10504,1,7),(10314,1,8),(10757,1,9),(10215,1,10),(10030,1,11),(10509,1,12),(6034,2,2),(10650,2,3),(10238,2,4),(9188,2,5),(11384,2,6),(10873,2,7),(11077,2,8),(9544,2,9),(11782,2,10),(12085,2,11),(10699,2,12),(0x309882,3,3),(10925,3,4),(10924,3,5),(10925,3,6),(10903,3,7),(10924,3,8),(10900,3,9),(10910,3,10),(10940,3,11),(10929,3,12),(0x48bbf,3,15),(0x448d7,3,18),(0x51fb09,3,34),(0x4953d,3,51),(0x26bb6,3,56),(0xdf6c2,3,57),(0x1e6f88,3,58),(5535,4,4),(11248,4,5),(10712,4,6),(10871,4,7),(10830,4,8),(11247,4,9),(10598,4,10),(10563,4,11),(10936,4,12),(6302,5,5),(10151,5,6),(10727,5,7),(10374,5,8),(12040,5,9),(9814,5,10),(9347,5,11),(10962,5,12),(5660,6,6),(10975,6,7),(11174,6,8),(10322,6,9),(11482,6,10),(11719,6,11),(10895,6,12),(5462,7,7),(10963,7,8),(10778,7,9),(10999,7,10),(11056,7,11),(10879,7,12),(0x7c4df,7,58),(5563,8,8),(10559,8,9),(11264,8,10),(11465,8,11),(10883,8,12),(5902,9,9),(10037,9,10),(9762,9,11),(10928,9,12),(5855,10,10),(12035,10,11),(10854,10,12),(6260,11,11),(10873,11,12),(0x60269,11,58),(0x6ff8af,12,12),(0x1cc5f,12,23),(0x5a503,12,24),(0x28d754,12,35),(0x75aaf,12,36),(95231,12,47),(0x1edc4,12,52),(0xec4b3,12,53),(0x6b026,12,55),(0x1dc7e7,12,58),(13364,13,24),(0x19ffa,13,29),(42077,13,36),(0x7ab62,13,50),(63774,13,51),(0x561d5,13,57),(59360,13,58),(0xe2eb9,15,36),(0x76f68,15,51),(50169,15,57),(3719,18,43),(0x1ef5e,18,49),(0x64e9e,18,51),(32335,20,51),(0x30bae,22,34),(15166,22,43),(0x41372,22,55),(0x1d74ec,24,34),(56014,24,35),(8006,24,43),(0x96b9b,24,48),(0x14208d,24,49),(0x507ba,24,52),(68827,24,55),(0x65eee,24,57),(26201,24,58),(9336,26,57),(0x2f45d,29,52),(0x114ae8,29,55),(0x114866,33,36),(0x982c1,34,35),(0x106130,34,50),(0x9faaf,34,51),(0x100d16,34,52),(0x83f18,34,54),(0x4b8fe,34,57),(0xd51d7,35,51),(22754,36,43),(0xcf128,36,52),(0x20fff,36,56),(0x1c14f0,36,57),(0xbdee4,36,58),(1069,38,43),(35655,43,51),(951,43,52),(37559,43,56),(0xeca6f,49,51),(0x15f0cc,49,56),(0x96a86,51,56),(0xaabb2,51,58),(0xb0a24,52,57),(0xbacf5,57,57),(24348,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(21876,![1,1,-2,0,-3,4,0,-1,-1,3,-4,-1,0]),(80310,![1,-1,-2,0,-1,2,-2,4,2,-2,2,-3,-3]),(1955,![22,13,-11,0,26,-40,-3,8,16,13,-9,8,-1]),(315,![28,9,-38,0,10,40,-20,-4,-13,30,-29,-40,1])]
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
theorem conclusion : AffineWireTree.Solves t3533 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3533

namespace W113Vega13.C04.N3535
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3535
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3535.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2c80c,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b0224020c06]⟩,⟨2,96924,0x1100102111100,[.raw 2 0x17df55f 24 0x64345f31042b0221021e02192a122a112a0f01cd13013202]⟩,⟨2,0x27903,0x1100120111100,[.raw 2 0x17df55f 33 0x1d23a69336931082b081f041a04192e182617041304115c0f540d03b81b013202]⟩,⟨2,0x60f98,0x1001010200110,[.raw 2 0x1f77fd7 14 0x136020c04013301310130020a08]⟩,⟨2,23583,0x1100120110100,[.raw 2 0x17df5df 16 0x13b013901370224020c0a0132020304]⟩,⟨2,6892,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13902013102]⟩,⟨2,6742,0x1100102110100,[.raw 2 0x17df5df 29 0x2d385037053541341e33012b121806131012100f020e64170132020304]⟩,⟨2,76294,0x1110101000210,[.raw 2 0x15ddff7 12 0x138022404013b0133013006]⟩,⟨2,24091,0x110101000211,[.raw 2 0x35ddff5 14 0x13801330132022408013b020c04]⟩,⟨2,14435,0x1110210000111,[.raw 2 0x15f7fd5 10 0x1390224040135020304]⟩,⟨2,9494,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c040135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3535.length) := [(5577,0,0),(13458,0,1),(12125,0,2),(12364,0,3),(12982,0,4),(12002,0,5),(11745,0,6),(12692,0,7),(12724,0,8),(12710,0,9),(11826,0,10),(11032,0,11),(12968,0,12),(0xc521e,0,34),(0x13e062,0,56),(5019,1,1),(12889,1,2),(12316,1,3),(10952,1,4),(13659,1,5),(13990,1,6),(11360,1,7),(11594,1,8),(11528,1,9),(13946,1,10),(13070,1,11),(12100,1,12),(5260,2,2),(12308,2,3),(13631,2,4),(11808,2,5),(11383,2,6),(13563,2,7),(13466,2,8),(13520,2,9),(11041,2,10),(11801,2,11),(12727,2,12),(6171,3,3),(12341,3,4),(12350,3,5),(12365,3,6),(12399,3,7),(12334,3,8),(12392,3,9),(12361,3,10),(12329,3,11),(12381,3,12),(0x1f399,3,13),(0xfa9f2,3,18),(0x5b3ed,3,24),(84961,3,25),(0x18a39,3,38),(0x18cf9b,3,52),(0x4cdd7,3,55),(0x26d976,3,57),(0x1b0100,3,59),(5483,4,4),(13458,4,5),(13701,4,6),(11066,4,7),(11268,4,8),(11286,4,9),(14096,4,10),(12480,4,11),(12278,4,12),(5711,5,5),(11455,5,6),(13253,5,7),(12605,5,8),(12665,5,9),(11505,5,10),(11916,5,11),(13098,5,12),(5424,6,6),(13344,6,7),(13320,6,8),(13366,6,9),(10632,6,10),(11837,6,11),(12241,6,12),(5508,7,7),(11623,7,8),(11597,7,9),(13588,7,10),(12746,7,11),(11652,7,12),(5753,8,8),(11529,8,9),(13512,8,10),(13209,8,11),(12239,8,12),(5754,9,9),(13498,9,10),(13221,9,11),(12211,9,12),(5045,10,10),(11588,10,11),(12051,10,12),(0x55696,10,36),(6006,11,11),(12079,11,12),(0x7c28a,12,12),(0x2f9e6,12,22),(0x9609b,12,26),(0x1ed04f,12,34),(0xcce77,12,35),(0x7a27b,12,43),(0x2cded8,12,48),(0x3e1b65,12,59),(0x308b6,13,56),(0x3adee,13,57),(28781,18,34),(1384,18,43),(0x3883e,18,48),(36049,18,50),(0x7c68b,22,36),(15419,22,55),(0x20543e,24,34),(0x59c33,24,36),(14819,24,43),(0x6ba8c,24,48),(0x76d3e,24,49),(41411,24,50),(20983,24,58),(49694,27,58),(0x1ac92,29,49),(0x332cc,29,51),(0x1cb8e,29,52),(0x4bda0,29,55),(0x56eb2,29,58),(0x2ad17,31,58),(0x36014,32,36),(0x1bd39,32,58),(66529,33,58),(29714,34,43),(0x863d1,34,48),(0x243e57,34,52),(0x18b6d8,34,59),(0x1b472,36,38),(0x3e79e3,36,51),(0x31d3c8,36,52),(0x192bde,36,56),(0x1c6399,36,59),(56619,43,45),(0x272c3,43,48),(22488,43,57),(76786,43,58),(28368,43,59),(0x258cb,45,57),(0x104fc3,49,56),(0xb413d,49,57),(0x260f2d,50,50),(0x9f7fe,50,56),(0xd1a3d,50,58),(0x20656,51,56),(0x8f78d,51,58),(0x2b2fd,52,56),(0x26e9d,55,56),(81326,56,58),(0x3be26,57,58),(12942,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(522,![4,-31,24,0,-36,30,29,-34,-16,-16,40,-4,-6]),(47216,![3,-1,2,0,2,-1,-3,2,-2,-2,4,3,-1]),(6696,![9,-32,-33,0,4,5,13,18,8,8,12,3,40]),(40809,![3,-3,3,0,-3,1,3,-2,-3,-3,3,4,0]),(284,![35,-34,31,0,-25,8,32,-16,-32,-32,32,40,-4]),(418,![21,-4,-2,0,16,22,-3,-7,-13,-13,8,-40,20]),(506,![40,31,-5,0,13,-12,-30,-11,3,3,6,27,12]),(706,![28,-24,-17,0,5,23,-6,-3,12,12,-21,2,-40])]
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
theorem conclusion : AffineWireTree.Solves t3535 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3535

namespace W113Vega13.C04.N3536
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3536.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,99433,0x1100120111100,[.raw 2 0x17df55f 33 0x1d23a69336931082b081f041a04192e182617041304115c0f540d03b81b013202]⟩,⟨2,39082,0x11012000011,[.raw 2 0x3d77ff5 24 0x1320264345f31042b0221021e02192a122a112a0f01cd13]⟩,⟨2,0x36c8c,0x11021000011,[.raw 2 0x3d7dff5 33 0x1320201d23a69336931082b081f041a04192e182617041304115c0f540d03b81b]⟩,⟨2,30068,0x1100102111100,[.raw 2 0x17df55f 24 0x64345f31042b0221021e02192a122a112a0f01cd13013202]⟩,⟨2,53808,0x1110201000011,[.raw 2 0x15fdff5 31 0x13b020a360a330f320531052d02210220021f021d021c021a1018020f231b]⟩,⟨2,40787,0x1110012000111,[.raw 2 0x15f7fd5 27 0x53b0f3a0538143405330a2e0a230221020e060d28150135020304]⟩,⟨2,0x3bfeb,0x1001010200110,[.raw 2 0x1f77fd7 14 0x136020c04013301310130020a08]⟩,⟨2,32397,0x1001010201110,[.raw 2 0x1f77f57 16 0x136020c020306013701330130020a08]⟩,⟨2,20894,0x1112010000111,[.raw 2 0x15f7fd5 8 0x139020135020304]⟩,⟨2,75674,0x1100100111102,[.raw 2 0x17df55f 8 0x133020c04013202]⟩,⟨2,11400,0x1110201001011,[.raw 2 0x15fdf75 31 0x13b0203041e391e370a362335053423333c32052e012b041d1e180e0f4b19]⟩,⟨2,40791,0x1010101120,[.raw 2 0x3f7775f 10 0x136020304013b020404]⟩,⟨2,32544,0x1100102110100,[.raw 2 0x17df5df 29 0x2d385037053541341e33012b121806131012100f020e64170132020304]⟩,⟨2,52987,0x1110101010021,[.raw 2 0x15dddfd 10 0x13b0204040136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3536.length) := [(18103,0,0),(36088,0,1),(35670,0,2),(35700,0,3),(36163,0,4),(36076,0,5),(36183,0,6),(34925,0,7),(35194,0,8),(35751,0,9),(35402,0,10),(35032,0,11),(36233,0,12),(17395,1,1),(35414,1,2),(35930,1,3),(36077,1,4),(36314,1,5),(36321,1,6),(35779,1,7),(35284,1,8),(35341,1,9),(36588,1,10),(35458,1,11),(36161,1,12),(17248,2,2),(35912,2,3),(35647,2,4),(35969,2,5),(35849,2,6),(35870,2,7),(36483,2,8),(36621,2,9),(35061,2,10),(35835,2,11),(35808,2,12),(17838,3,3),(35707,3,4),(35681,3,5),(35723,3,6),(35620,3,7),(35721,3,8),(35727,3,9),(35687,3,10),(35727,3,11),(35686,3,12),(0x257d2,3,13),(25708,3,31),(43851,3,38),(0x91fc0,3,45),(0x6666f,3,56),(0x759cb,3,57),(0x975e9,3,58),(17995,4,4),(36586,4,5),(36606,4,6),(34196,4,7),(35055,4,8),(35762,4,9),(35054,4,10),(34458,4,11),(36178,4,12),(17387,5,5),(34959,5,6),(36455,5,7),(35620,5,8),(35762,5,9),(35827,5,10),(36335,5,11),(36029,5,12),(17503,6,6),(36284,6,7),(35627,6,8),(35838,6,9),(35633,6,10),(36191,6,11),(36120,6,12),(17463,7,7),(36302,7,8),(35902,7,9),(35190,7,10),(35282,7,11),(34862,7,12),(17889,8,8),(35145,8,9),(36744,8,10),(36231,8,11),(35156,8,12),(17449,9,9),(36801,9,10),(35766,9,11),(35680,9,12),(17022,10,10),(35638,10,11),(35314,10,12),(0x5fd49b,10,36),(0x1354ae,10,55),(0x294633,10,58),(17813,11,11),(34994,11,12),(0x358b2,11,51),(18105,12,12),(0x2e7fb,13,24),(19895,13,29),(0x4d20e,13,34),(15993,13,43),(0x399ab,13,57),(0x7c5f3,13,59),(6351,14,43),(33726,15,15),(24122,15,24),(0x77f45,15,51),(41888,16,24),(11959,16,43),(2577,17,43),(41582,18,18),(7698,19,43),(0x1f684,22,26),(0x323df,22,52),(82589,24,25),(55568,24,26),(0x12353a,24,34),(0xb3674,24,36),(14469,24,43),(0x79090,24,49),(0x25c92,24,55),(0x4c1b6,24,58),(0x6773f,24,59),(439,25,43),(2399,26,43),(12224,27,51),(0x1ab73,28,51),(72529,29,45),(0x4ae70,29,49),(0x27e68,29,51),(0x1ac74,29,55),(0x29c31,31,50),(0x2b2e4,31,51),(93556,32,36),(0x1953d,32,50),(0x2da2f,32,51),(0x91098,34,52),(0x87c80,34,56),(0x22454,34,57),(0x96235,35,59),(0x176573,36,56),(0x45890,37,50),(8493,38,51),(1764,43,43),(17793,43,56),(71934,43,58),(33276,43,59),(0x18ead,45,50),(0x647b6,45,57),(0x7580c,46,50),(0x570eb,49,56),(0x64a5a,49,57),(0xcaabb,50,55),(0x65c53,51,51),(0x6d4b5,51,55),(0x14fc5e,51,58),(0x13eeea,51,59),(0x106a3f,52,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(878,![7,31,-23,0,20,-30,-31,18,24,33,-40,20,7]),(50113,![3,1,0,0,4,1,1,-2,-3,0,-1,-3,3]),(431,![30,12,-5,0,40,5,9,-23,-29,-1,-10,-25,31]),(67212,![1,0,2,0,3,-3,-2,4,-2,-2,4,2,1]),(55,![11,-5,23,0,29,-28,-23,38,-18,-22,40,24,11])]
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
theorem conclusion : AffineWireTree.Solves t3536 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3536

namespace W113Vega13.C04.N3539
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3539
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3539.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x49838a84675077d0e51fba00,0x1100102111100,[.raw 2 0x17df55f 24 0x64345f31042b0221021e02192a122a112a0f01cd13013202]⟩,⟨2,0x2499db569e73e916a25e80a4,0x1102100111100,[.raw 2 0x17df55f 32 0x413b0f3a55381e376433142d012b46220e1d4a1812120610100f01be1b013202]⟩,⟨2,0x65f48fbc15f4a02f24662bd8,0x12011000011,[.raw 2 0x3df5ff5 32 0x13202413b0f3a55381e376433142d012b46220e1d4a1812120610100f01be1b]⟩,⟨2,0xd974df6771b3d1c48334cc8e,0x11011000021,[.raw 2 0x3d75ffd 32 0x132020a3b553a4b390a33082b0a241422181d161a06182e123610340f01d21b]⟩,⟨2,0xf8f93b5d2542e1b85e4aca4,0x11012000011,[.raw 2 0x3d77ff5 24 0x1320264345f31042b0221021e02192a122a112a0f01cd13]⟩,⟨2,0x12fed0451652b835ebe66ff18,0x1101001020011,[.raw 2 0x177dff5 27 0x13a023739053432336e32022b0420061d16180616300f3c0a6e17]⟩,⟨2,0x37394529d33dcee9b58399c,0x1011211000010,[.raw 2 0x1d75ff7 25 0x53b05390a3805320f300a2d28240a22021d08181415013302]⟩,⟨2,0x12a4413220f21033890c7ec,0x100102111100,[.raw 2 0x37df55f 28 0x196330293317d2e0b2b06263c200a1f0a1932173c1104bf15013002]⟩,⟨2,0x9e136a2075f62b2e94d6ff6,0x1101001010021,[.raw 2 0x177ddfd 31 0x13a0202ac39193601fa320b2b012903f422781f0a1d14166e14780f04bf17]⟩,⟨2,0x270402500894d389ade4f938,0x1110012000111,[.raw 2 0x15f7fd5 25 0x12e020c04143b2d391435052f192d012b19280a1c12185f13]⟩,⟨2,0x23ecaba152d9fb9964253fea,0x200100111101,[.raw 2 0x3fdf55d 8 0x13302012d020c04]⟩,⟨2,0x2db3889f268bb4cbf4ce3094,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x29914faafd0002cb07d9fd28,0x1102111000,[.raw 2 0x3f5f57f 25 0x143b2d391435052f192d012b19280a1c12185f13012e020c04]⟩,⟨2,0x1927a243b8b593a76e0c5146,0x100100111120,[.raw 2 0x37df55f 32 0xa3b053a2d3369310f2d052b28221e1d161a0c1818100c0f1403019b1b013002]⟩,⟨2,0x3d22f3b0c8eb3a3bd25e3476,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013502]⟩,⟨2,0x38655c5b844cf3b22789e470,0x101101210000,[.raw 2 0x375ddff 33 0x538283719360f350a330f2d01260a220c1d04180e12020e551901340222020306]⟩,⟨2,0x10343e5e143633f3149b464e,0x1010101120,[.raw 2 0x3f7775f 25 0x136020304053b0a3a05390a3414240a22061d040f0a0c1413]⟩,⟨2,0x24d6ed778ef6ca25ec9f340a,0x101101011020,[.raw 2 0x375dd7f 31 0x193b1e3a1e391933322d012b2824021f0c1d16180210320337190134022204]⟩,⟨2,0x27347527a0b4898a4059370,0x1111010200110,[.raw 2 0x1577fd7 37 0x1963801c336052d022a01d222121c1416141226103c0f140e3a0d02de1901390133013006]⟩,⟨2,0x1bd7f446e83af211d205fb54,0x1011010201110,[.raw 2 0x1d77f57 36 0x193b19397d2f01962d072b022632230a1a0182161e143c0f0a0d03901901370133013006]⟩,⟨2,0x55ad0bc56e88ab25ff2bb308,0x10110101120,[.raw 2 0x3dd775f 31 0x2ac39193601fa320b2b012903f422781f0a1d14166e14780f04bf17013a02]⟩,⟨2,0xda44553890d880999d2b1b0,0x1000112111000,[.raw 2 0x1fd757f 14 0x139020c02070601380133013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3539.length) := [(0x6297301e2f81a1ceda0614c4,14,15),(0xb4d775c8a61da2fbad229ff4,14,50),(0x7c2dab5cf6a0d28f83d25c24,15,15),(0x94797a96b6db8515c0a78bc4,15,31),(0xb5d51a78f91cf76fb2184518,16,24),(0xe5278d3b039d54457d64590,16,43),(0x63594e6394636df181cb358a,16,59),(0x6f247d2290f471aef5fe6270,17,24),(0xa239a61ad66771ce7ddeb4ec,17,51),(0x4058110e90a49f0a3ae26528,18,24),(0xb796322a6ec0843a1d611ba,18,43),(0xf504fbe2c477f9794872991e,19,51),(0x17119c3230b8191e3fd7a1760,20,52),(0x3605a451be11e0f65700ab38,22,24),(0x3c095a939978cfb2e547092a,22,52),(0x194ecdcf081b1b903e4e22c8,23,24),(0x5842df12dc4fe48b25794c8c,23,29),(0x400d69f888f9be58d959d4748,23,34),(0x1f8e47a1cfd6fed74c81d0a3e,23,59),(0x42fe105e224b88f4a4635328,24,24),(0x5fb84bed84ecdd56a80d51c0,24,25),(0x32a3f0cc61a056b7c5b60ea4,24,26),(0xa0d2775bde7d02d61d39402,24,39),(0x46ddb135252473d55885b24,24,43),(0x5658792fc42aac458cc45fd0,25,29),(0x3c8123fffa5c1fe4376b7e70,26,58),(0x27372eb55bdd4b0cd8284ab4,27,45),(0x17aae7f82f779e6ec3f34bce,27,54),(0x48c186370281e250bde3aa26,28,55),(0x1205c243ae645b63127833792,28,57),(0xc9e660d7ea4e1b0a44010c6c,29,31),(0x1007529b450980345d1e18fd2,29,55),(0x4265078bcfea0a1721773cba,29,57),(0xde89ce9a9141c5751bdcff46,29,58),(0x3bb6f000343050af29a5b29d8,30,51),(0x17434fa662fa389fa2872184,30,59),(0x4bed622cfb92396b545655a0,31,45),(0x330dc41682c3e2184b477e2e,31,51),(0xb4d88c3a82a19268dbfb4088,32,56),(0xe81ee1e90ee2cfd561b5593a,33,59),(0x23daaa8916e1b6fa412d71c6,34,39),(0x3470403bf054b5c04640929c,34,41),(0xc736d0e98777122c4095430,34,42),(0x57a039fb18c31a12c22bcda0,36,38),(0xbb7e1f43cf3a1abea2a225c,36,41),(0x1fe035df6c4f994c6288ebe0,36,42),(0x4e46ae01fb8f18346f78b758,38,50),(0x439e2e21532383aa877ebe24,38,51),(0x1e8f5e2fe9d3c7ac65d3a1d0,38,56),(0xb8a223b2c080fa237ac519c,38,57),(0x16272a0cbe5873159171b08,39,43),(0xa435a5eabb912b94809315a,39,56),(0x3f2fa6bbe9ff39e70e7413e8,39,57),(0x2e18782370b164130ea07736,39,59),(0x1ffce55ba12b5465d565adce,41,48),(0x2afc7edead539bc25cac6e13,41,59),(0x48e531e6974b91cb764bb79,42,43),(0x2b85efbc91fe366577260029,42,50),(0x21a93ff3a945a48e53af672,42,54),(0x7efc509ea990c42f07a17cb,42,55),(0x1a578d00ac2161ea83bee749,43,45),(0x2101d9a1ba64c5588c46f61,43,54),(0x5703f373547b066fb2825d93,43,58),(0x3c94a6ecd9d9995648a0e1f5,43,59),(0x2ef17fbf65280c32c6b4f72d2,45,45),(0x31418870f6118aab3dc4cfcf,51,51),(0x290ee056843157b6d8ca6d21f,53,53),(0x11ee37bce2724a1e628993245,53,57),(0x228b76c7836f68d6dbce202ba,56,57),(0x284bcc2a4860b6121ffadf4df,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3539 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3539

namespace W113Vega13.C04.N3540
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3540
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3540.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xa32cc2dd6cc7f6506,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013b020c020306]⟩,⟨2,0xea17c3108896ab992,0x1111001020011,[.raw 2 0x157dff5 10 0x13a020a04013b020304]⟩,⟨2,0x3a3e0419b6f612e32,0x11011000021,[.raw 2 0x3d75ffd 27 0x132022d3a23390a33032b0a1d061a0418041610121810140f5517]⟩,⟨2,0x7d43e27cff99d66c8,0x11012000011,[.raw 2 0x3d77ff5 24 0x1320264345f31042b0221021e02192a122a112a0f01cd13]⟩,⟨2,0xb0b7d081a8a401ec0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b020c020306012c02]⟩,⟨2,0x696eed5fda8e89f34,0x1100100111102,[.raw 2 0x17df55f 8 0x133020c04013202]⟩,⟨2,0x99eec5e44b363c8c,0x111021001011,[.raw 2 0x357df75 10 0x12c020304013b020c04]⟩,⟨2,0x96095b30b64509eaa,0x1101001010021,[.raw 2 0x177ddfd 29 0x13a02053b233905361932012b28220c1f041d06160a1404100c0f4119]⟩,⟨2,0xc8d1f7a818e126166,0x101101210000,[.raw 2 0x375ddff 33 0x538283719360f350a330f2d01260a220c1d04180e12020e551901340222020306]⟩,⟨2,0x1d545db85a5edf0c,0x101101211000,[.raw 2 0x375dd7f 35 0x6a03105d52d1b2b0227141d02ac1c0a1b1e1a02a21802981214110c8e170134022204]⟩,⟨2,0x28e2d9fadb777f6c2,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0203040135020c04]⟩,⟨2,0x3828d2208fcbee6fe,0x1110012000111,[.raw 2 0x15f7fd5 25 0x12e020c040f39053805360532021d021c041802120a031413]⟩,⟨2,0x39bd656d4b587cae4,0x1101211000,[.raw 2 0x3f5dd7f 27 0xf39053805360532021d021c041802120a031413012e0222020c06]⟩,⟨2,0x8613abaab24917376,0x1010101120,[.raw 2 0x3f7775f 12 0x136020304013a0224020a06]⟩,⟨2,0xc3e18853cd8152c,0x10110101120,[.raw 2 0x3dd775f 29 0x53b233905361932012b28220c1f041d06160a1404100c0f4119013a02]⟩,⟨2,0x7a68f530321345b0,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13b020c04012c020304]⟩,⟨2,0x8109e9b99b8d59940,0x1011010200110,[.raw 2 0x1d77fd7 33 0x19638019636019635029330062b012901fa224616780f03c21301330131013006]⟩,⟨2,0x23adc93656b0e06f0,0x1011010201110,[.raw 2 0x1d77f57 33 0x2932f02932d0b2b01270a200a1a01e6160a146e0f0a0d04d81501370133013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3540.length) := [(0x397700c912088416a8,3,13),(0x678c7814706ac6f74,3,33),(0x1f8e9cad03e2eba40,3,38),(0x2f737b30447171af30,12,13),(0x69257e7800419730f8,12,22),(0x8e1d94d6f260cab18c,12,24),(0x11beaa7dec3949bce,12,43),(0x1cb8b3468def46af8,13,29),(0xfdbac3dacd47c6ec8,13,48),(0x14a3289736c5ef8d6,14,43),(0x2c012ff34f597f2c2e,14,58),(0x342930a5f45ded9e34,15,34),(0x4890447a63d784c740,15,36),(0xe103c9b0b3fa3510,16,43),(0x2bc9749eeab8f7d1b2,16,56),(0x2e62f6a171a1051bc,18,18),(0xf37a852eb7d7b719c,18,24),(0x1122f5652a1c04432,18,43),(0x80dc4a222fcb6bd86,18,51),(0x355ccbcd876c654374,18,54),(0x487cc1e28c214f6d04,18,57),(0x121612d63d4a08bb4e,18,58),(0x5166d9394ae8c3fe44,20,36),(0xed7b238b7a1c43112,20,57),(0x1066f41ef153841234,22,22),(0x1ab3c53a257aa0bde,22,43),(0x1137b8d35c412e6694,22,58),(0x1390e0e71a4b39ba1c,23,51),(0x68b2e57e8e492f3e0,24,24),(0x1c6740b5349a86f324,24,36),(0x2868ec822cd355da8,24,43),(0x151891ecd0ec4ca4dc,24,48),(0x279645c4c9ad7d8b58,24,54),(0x3183a6c54f2925f80c,24,57),(0x22c827d5467bec0f46,24,58),(0x3e7b9d6f91975ebb0,25,50),(0x1fc427545b42de0678,26,34),(0x4af375df61c5216b04,29,34),(0x201f6880a3eb8a840c,29,36),(0x11a81af584dcc77c4,29,51),(0x46c66482ebba80edce,29,52),(0x2bf91c3165e1bebc20,29,57),(0x62397e11d68234a7a4,29,58),(0x11e3940f2e0ff71f4a,30,50),(0x291e28babe0909b38,31,31),(0x5fe85a1bfa3f89394,31,45),(0x4250be6d732659bebc,31,51),(0x1685e0358e026a7380,31,56),(0x9f8eccea4684d134,34,41),(0x58067ced55580bdf0,34,43),(0x2d04f69aad4d228a4,36,43),(0x2f4d1334f85946117,38,50),(0x3b25307988622a345,38,51),(0x7ed58beb5af8e908d,39,50),(0x564a9131a4623787e,39,51),(0x14d5045d9942919a4,41,51),(0x1b0aaae6fe6b23ae7,42,50),(0x3edb01b8ff8244f3d,43,56),(0x470f09405aa5cfbeea,45,45),(0x44002adb047d8f68d2,45,57),(0x39b2c3cf261fe78fa,48,58),(0x3b78ca153327064a49,49,51),(0x306a36cafa8ff822f5,49,56),(0x20ddbb18a610ca06ba,50,53),(0x4256081f8d0c020045,50,54),(0x15f59a7c5eeb44d731,50,55),(0x6e29bdc9688597df8f,51,55),(0xdce5f0261aca8204b,51,57),(0x70daa30cb21fe677d9,55,56),(0x2b05005382ef65bf0d,56,56),(0x808c6f9744e295926f,56,57)]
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
theorem conclusion : AffineWireTree.Solves t3540 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3540

namespace W113Vega13.C04.N3543
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3543
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3543.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1ae9286dfc9a3481335e0,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013c0224020306]⟩,⟨2,0x5a96bf83cf5abbeb3146,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0224020306012c02]⟩,⟨2,0xfe9159bd5c2afb5e8e0c,0x100120111100,[.raw 2 0x37df55f 14 0x13c0133012d022402030a013002]⟩,⟨2,0x93dfcf6521abee7fce02,0x1011021000011,[.raw 2 0x1d7dff5 14 0x13002013c0133012d022402030a]⟩,⟨2,0x6d5c3425000ad504414e,0x100120110100,[.raw 2 0x37df5df 14 0x13c0133012d0224080130020304]⟩,⟨2,0x1834802654a02fb667e8,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13a02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x28442518e243e2111efd2,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x13a020c042d332d2d022b50230e1d041c121902131012020d5a15]⟩,⟨2,0xc2e29d6ac28f13c053d8,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13c022404012c020304]⟩,⟨2,0x43bf2d58eccbed968fb4,0x1010110201,[.raw 2 0x3f775fd 14 0x13c013301320601380224020306]⟩,⟨2,0x14f9645d0a11e55f246a,0x1001010110200,[.raw 2 0x1f775ff 14 0x13c02013801330132022402030a]⟩,⟨2,0x129b76ee9d48ba7814696,0x100102111100,[.raw 2 0x37df55f 28 0x196330293317d2e0b2b06263c200a1f0a1932173c1104bf15013002]⟩,⟨2,0xdd6d121f7155b612d870,0x1102111000,[.raw 2 0x3f5f57f 25 0xf39053805360532021d021c041802120a031413012e020c04]⟩,⟨2,0x3911c42c03037b812eca,0x1101210000,[.raw 2 0x3f5ddff 12 0x13502012e0222020c020308]⟩,⟨2,0x1bc5fe4f685ec0d86164,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x20f2c0835d0089368984,0x110101000211,[.raw 2 0x35ddff5 14 0x13801330132022408013c020304]⟩,⟨2,0x3073ce778e14e1c032da0,0x1001010200110,[.raw 2 0x1f77fd7 14 0x136020c04013301310130020a08]⟩,⟨2,0x67df71b4edc11a3ac1cc,0x101101210000,[.raw 2 0x375ddff 33 0x53c053b0538373723360a2d0126101d041c041810120211641901340222020306]⟩,⟨2,0x2e34530e211c1c9d64a4,0x101101211000,[.raw 2 0x375dd7f 35 0x6a03105d52d1b2b0227141d02ac1c0a1b1e1a02a21802981214110c8e170134022204]⟩,⟨2,0x5bf2d64965387ddbcfca,0x110101001211,[.raw 2 0x35ddf75 14 0x13801330132022402030a013c02]⟩,⟨2,0xb6f589dda7ff4c27565c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x3c0ea4414140327cf11c,0x1110012000111,[.raw 2 0x15f7fd5 25 0x12e020c040f39053805360532021d021c041802120a031413]⟩,⟨2,0x1c8fe902dd9e29cbfa6,0x1110010201111,[.raw 2 0x15f7f55 12 0x12e0222020c020308013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3543.length) := [(0x38267a71ba98d25c15b04,3,24),(0x52be0881cc312c8b510b8,3,26),(0x543222db47c2f4e5cf80,3,38),(0x1a48717cbd9e561cdb834,12,43),(0x41d820b46fe6d49e84860,13,24),(0x5e044c86f4dbc5cddbf58,13,34),(0x4b7aa3319957f78fb180,13,43),(0x56fdd3d464ca9064598dc,13,45),(0x1be83f0b8dc71ccf70492,14,45),(0x2d6c9b15648658ea81e2,14,50),(0x1695fcfaec89dcc1a88,15,29),(0xfb2d813f61c1bdec232,15,51),(0x3d2c075269a9e216755c,16,29),(0x387c1b4f4f95411beffc,16,43),(0x37fa139d9f3a0ffff5cc8,18,18),(0xaba6b24dbbd5e6d23c0e,18,43),(0x6119b66f770a5df271cec,18,45),(0x12bbdc6056b677187c9dc,18,50),(0x415de32b4100fa1c1df82,18,54),(0x36af29cedec8e000288b4,18,57),(0x38165806032a0900bf2b0,18,60),(0x301f478eaf4c7ebbc26f4,20,57),(0x4a3b1d1dbd2d1dae65614,22,36),(0x1e40cfaecb6715819d476,22,57),(0xab076c05b54ce9b6aa48,24,26),(0x20b9f6c8b39e22388a9f6c,24,34),(0x67a65e4a25318c62c144,24,43),(0x6529286d0df4254bba608,24,57),(0x1c5a06fdc447802045796,25,50),(0x68ba5cb110eb66569a83c,26,34),(0xe0ebb019a5e0f4132fba,28,57),(0x19aa13a47ace5be1760,29,34),(0x6bf2de81ff2ec6e0b16a4,29,36),(0x7a9bfc7e2d1cb9f9303c,29,51),(0x25d6b078624017a9bc72c,29,55),(0x45fcf70a0029d12962e86,29,57),(0x22bef0ab1306400d2c202,29,58),(0x4be0850bdc4be0a9f52fc,31,51),(0x345a259ac988dcc7c0a2c,31,56),(0x4a7e89751f0c1b13291a0,32,36),(0x110a901d6d1726b0741e8,33,34),(0x40bd11a74dbf57bbbc288,33,36),(0x2de2056b48ac7e786ca18,33,51),(0x1e604f1fe107df5e7e0ea,33,58),(0x3abb5a0900c931cbdba4,34,43),(0x22dc14d3a2470275a35fa,34,60),(0x4f5c3a86eaf10f78de5a,35,59),(0xe4c05dd9f8ffb76224d2,36,43),(0x1f3f77ab08809200264318,36,60),(0x781d9dfc9892f41faf22,41,51),(0x2a237f29147bf049e3a7,42,50),(0x67eba858644f1acc2c9e,42,51),(0xb4017a5bc6ea240bd9d,43,43),(0xd019b6f650a9b42123f7,43,45),(0x52505725e1400388192e,43,48),(0xe9c3a66b81182d77c9b0,43,54),(0x9ae2c76f4c550fc6975,43,59),(0x1962df006a029d3474fe2,45,45),(0x3129c7ec7cb6615b6fc3,45,56),(0x1299d6fd48b96868d2594e,48,48),(0xe9d7df2bda7e0e68259e4,50,54),(0x4ae0e5f0cbc7a36fcb9b4,53,57),(0x331e0cd33deb23f0e2dce,55,56),(0x66c5a5d4ea3c12ace2ef,56,56),(0x70767fbd37c35b8b6efcc,56,58),(0x4a9f88764957b31c21369,56,59),(0x3357a2e650b9d4ca35b2,57,58),(0x414e713f023f9f610b351,57,59),(0x1432b18e9641b4bf2e6468,58,58),(0x16447e6bfe1e6a5f8838,59,60)]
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
theorem conclusion : AffineWireTree.Solves t3543 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3543

namespace W113Vega13.C04.N3544
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3544.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x57c665e2cf924a91c480c,0x100102111100,[.raw 2 0x37df55f 28 0x196330293317d2e0b2b06263c200a1f0a1932173c1104bf15013002]⟩,⟨2,0x39ad8939471de7f4f51f0,0x1100102111100,[.raw 2 0x17df55f 24 0x64345f31042b0221021e02192a122a112a0f01cd13013202]⟩,⟨2,0x709da18b528e16dfcb0cc,0x1011012000011,[.raw 2 0x1d77ff5 28 0x130020196330293317d2e0b2b06263c200a1f0a1932173c1104bf15]⟩,⟨2,0x36f59577e0a0ed4ce0d40,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13a02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0xd332a03f6c3a6959b154,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x49c8c65f21a7a0dd2e124,0x110201001011,[.raw 2 0x35fdf75 33 0x13c02643b19384b354b344b33022b022932220a1d5018140f280d01960c01fa1b]⟩,⟨2,0xf4fb29d330dd31b451cc,0x1001210100100,[.raw 2 0x1f777df 21 0x13b020c040a3c05390221021d021a020f020d0f0f]⟩,⟨2,0x26d096bea1b54ad2296b0,0x1001010100120,[.raw 2 0x1f777df 21 0x136020c040a3c05390221021d021a020f020d0f0f]⟩,⟨2,0x1d693c7e7fac7a65a9b30,0x1001010201110,[.raw 2 0x1f77f57 16 0x136020c020306013701330130020a08]⟩,⟨2,0x1137d28c5badcdc968f90,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3544.length) := [(0xc5e7e1ef865c3d2d5f7e0,3,15),(0x12a87e3429b701239e5698,3,45),(0x16d81b64d57f8ca9483d8,10,15),(0xcb4f7a641dc6b385b7db0,10,58),(0x1e277c2898c7a089c81558,12,21),(0x6dbf8111aef6c9cf99918,12,24),(0x6934b2bbd403fde44f544,13,13),(0x3d67d93276ca4c11317f0,13,36),(0x47567216fd253444bd80,13,48),(0x7f3422b80b913868664d8,13,59),(0x1120a383b237d03071fcf8,13,60),(0xe93a3895434fd5ef62a8,15,22),(0x3ebcd1984f5f9c436ec78,15,56),(0x6b9e5ab81b2cb4fe61310,15,57),(0x14dcf8850c9970a2f5f64,15,58),(0x1a8612eda54f80d1f5a18,16,24),(0x158d7c55ffbcb6d775d4,16,43),(0x137ea583c9d60dfab94d4,16,50),(0x3a2ba46a784bb783e5a60,16,56),(0x5f6b3572911cb41fd0504,18,18),(0x66de7d92a2c66e5382520,18,24),(0x186d6827fbdb4a8b724a8,18,43),(0x6ccaa154bcf8b88cc6908,18,51),(0xddd6c13b16de84d789a,21,43),(0x5cf4e2775b3092794c70,22,43),(0x4e610a9248198cc6db78,22,45),(0x1111e80eb65299d28f2864,22,55),(0x68273a8ed25f0e04f1b0c,22,60),(0xa8886ab1e2580e5d7f618,23,34),(0x245fe65e0316c9c9243b8,24,24),(0x22c83828cfc77642af6450,24,34),(0x94fc0409d766708e12e68,24,45),(0x20f31e3aacf3731189cec,24,47),(0x11d4f769a6a05f79bcc318,26,34),(0x5680740155778dfa88aa8,26,45),(0x8df1afd407d4c03038614,28,51),(0x96b10600188b96f6d5d48,28,57),(0x15c4e4b3befa7798655e0,29,31),(0x7525a47a9820c9c88e814,29,45),(0x24f8a347ce7a4827ad26c,29,46),(0x3b33c23a7e9acf56eee58,29,49),(0x26c35d1bb0766a4897568,29,52),(0x3b1ca237f5c57e3eecd34,29,57),(0x1b7149b316cfbd15f29f8,29,58),(0xb431c46ba513846300b34,29,60),(0x7a0a16817c0dbda1dedb4,30,51),(0x1ffa1577dedcb6f82ee98,31,51),(0x53d5b8ebc31a6a7946e94,31,56),(0x92af4d7e9e024d068028,32,34),(0x6fe1907f09bca0d676ea,32,43),(0xc167195728815bf067338,32,51),(0x2763ec7c5aef142fdf490,32,57),(0x731339bc60a5f12b63a70,32,58),(0xa673d2d03f0febbdedb10,33,34),(0x42e5a35e2e8ced0d3694,33,60),(0x33ab300842894d974fe8,34,38),(0x183831c3c36fd50b09d220,34,52),(0x7a667aecefb81d4449aa,35,43),(0x531bf4e690240fef5106,38,56),(0x5940b896d16e3d431a7,39,43),(0x13b296518ceeaec0d3688,39,51),(0x5b5115b57ed480653fba,41,50),(0x4d5b0a66f43bfaf680f,42,43),(0x5af329cefbdef18b352c,42,51),(0x14d9f1b6d3740631233e,43,43),(0x6cd663e013a619d16861,43,49),(0x5c44fd3223dd1045a66e,43,52),(0xa23915af04e713228a9,43,57),(0x8275e4b3d65bba4c835d,43,60),(0x2effab38efc13bd34ffce,45,50),(0xd1bf43b19a764ee279f22,46,51),(0x1a9c9d47e0b3ce83b8d698,48,48),(0x96c496e00b729336535ce,48,59),(0x2a7fbcf1e972ae9f5b6140,49,56),(0x17237a4d769d9239376fcc,50,55),(0x20ec0736f3ea1cbd58d5ce,50,59),(0xcea831e0c68939d888e00,51,51),(0x458b3f610878e0c6a61fa,52,55),(0x2aacc424c7ce808e65e4fa,53,55),(0x1f0e373b269186e55d4d3c,56,59),(0x59c28db3612d7fa7d9bd0,57,57),(0x1a65455c91d0780d95d58b,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3544 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3544

namespace W113Vega13.C04.N3545
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3545
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3545.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5066e0fb2aae722eeb820c,0x11012000011,[.raw 2 0x3d77ff5 32 0x13202053b053773346931052b0220021f021e0219021732123211320f01f51b]⟩,⟨2,0x1bfedae69abc51bbdbf8194,0x11011000021,[.raw 2 0x3d75ffd 31 0x132021e3b05370a330f31032b1422041d101806130c121010060f040d4b1b]⟩,⟨2,0xba34e06c79557b3308b95c,0x1011012000011,[.raw 2 0x1d77ff5 28 0x130020196330293317d2e0b2b06263c200a1f0a1932173c1104bf15]⟩,⟨2,0x63c5df4cb32f6ac3916110,0x1100102111100,[.raw 2 0x17df55f 32 0x53b053773346931052b0220021f021e0219021732123211320f01f51b013202]⟩,⟨2,0x114f4229abcc1ff0ec8f110,0x100102111100,[.raw 2 0x37df55f 28 0x196330293317d2e0b2b06263c200a1f0a1932173c1104bf15013002]⟩,⟨2,0x10f72c4b92e669b0750da9c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1827ec9bc3a2d719c130ae4,0x10110201100,[.raw 2 0x3dd7f5f 34 0x13a02193b3d2b012718ce231e200a1e0a1c321a05b21304ec121e0e05800d19cb19]⟩,⟨2,0x1475b8c4c66f841fa123c8,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013502]⟩,⟨2,0x1b526423a0ac60f881dbc0,0x101101210000,[.raw 2 0x375ddff 33 0x538283719360f350a330f2d01260a220c1d04180e12020e551901340222020306]⟩,⟨2,0x35e9d63b9fa45902497cf0,0x101101210001,[.raw 2 0x375ddfd 35 0xa3737353c330a32192c012a0a22021d02180e12040e0a0d5f19013b013a0136020c08]⟩,⟨2,0x11e26bad5cf51cd2fc27088,0x110101010021,[.raw 2 0x35dddfd 42 0x3c23b02ac3a02ac3701963402ac330196320c2b07290784240a2102e81d780d0adf190136020c020306]⟩,⟨2,0x5114b34a9a604bb0d33c68,0x101101211000,[.raw 2 0x375dd7f 35 0x6a03105d52d1b2b0227141d02ac1c0a1b1e1a02a21802981214110c8e170134022204]⟩,⟨2,0xdc88c1b9313cd4eb7986c8,0x1110100120,[.raw 2 0x3f577df 19 0xa360a24011d011b0118011401120a0f013b02]⟩,⟨2,0x5ce1d560c9e99663e3c174,0x1001010100120,[.raw 2 0x1f777df 19 0x136020c040a3b05390a22041f041d02180f0d]⟩,⟨2,0x33511a0b114701719b9f64,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013702]⟩,⟨2,0x3cf2622e07f0c35e2cdb50,0x1101001210011,[.raw 2 0x177ddf5 34 0x193b3d2b012718ce231e200a1e0a1c321a05b21304ec121e0e05800d19cb19013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3545.length) := [(0x14b7ab27059dc3d7d4e6cec,3,59),(0x1341ba971ea12a9bfc6c7360,10,36),(0x2c1eaaa55aca22e48e79d38,11,22),(0x17fab2f6b88cf1791b4cf18,12,22),(0x2a0dc39265ec67d96cf35c4,13,44),(0x1645b84a79ddf4dbf050650,13,50),(0x4be28163a2c864ca264b298,13,51),(0x158efbb818fd000dd04b20c,14,45),(0x125c987a70ffd607e279da8,16,24),(0x17c46eed1de288ef44e6560,16,34),(0x5f843ea219368f58ee5768,16,59),(0xd91071c28130cd98aaed4,17,43),(0x1c82d16e38a85d1e345205c,17,51),(0x1d36ef0ebe0b1f5e1bde180,18,18),(0x1c78dd1549a2e26fcf5740,18,24),(0x2c415a7244120b5b073e294,18,53),(0x4c76ea84ecf526965c0b38c,18,54),(0x4713f08da5e0fcbc6ef3db8,18,56),(0x3e8656ed134cbcd576b0d1c,18,57),(0x33c4c35354d3c816b194f8,19,24),(0xb7058651f9f81d3ae6d1e,19,43),(0x9baf512d531eee048e98,21,43),(0x27d30065bf297f74d19b9b0,22,36),(0x1726b34c4a25b330b67692,22,43),(0x5d8e62fc5e926ab4ee3da0,22,45),(0x88f69c6ae91290f191908f8,23,34),(0xaa28705eca1314fdbda88,24,29),(0x811de75c6cc5879f534710,24,34),(0x15271fc0c1044041815fc00,24,36),(0x4121249d63d72b797eb1bac,24,44),(0xd749e405ef17bf6dd9396c,24,48),(0x383ff8312309910c83f9f8,24,50),(0x265393b317c7ed8e8867044,24,55),(0x4c2b951035cc2c27b773e7c,24,59),(0x1a1a8806a6758438b78a658,26,51),(0x70f8f447753eeed7a2fe2,28,43),(0x9485663bf338dffb2ef860,28,51),(0xeda041ba4a62c0a79697f0,29,31),(0x9f1360557bcb5ce85eef5d0,29,36),(0x3dfd27aa253b5f543112b7c,29,55),(0x2395624d427299b481789a0,29,57),(0x5225f143363b77aeeefc534,30,51),(0x1ca0dee5b04a6427b3ddc00,31,34),(0x2c9e10314d0147ac8e8a2f0,31,51),(0x244548fd53751b8ff713874,31,56),(0x3af6fe83ef86de24cc89888,31,59),(0x7e8266403c0850e7f15710,33,51),(0x617508cf8ff4a205e246c90,34,52),(0x2cddf8c25dd2d2c70c273c,34,57),(0x39f5e80e309f28b2625e370,34,58),(0x5f45ff0d263a5c7a181a44,35,43),(0xc98232e92cb84ee17e937f0,36,52),(0x61332714e212a18398a83f4,36,53),(0x10d9726ebdd6c730fd6258b8,36,56),(0x2b6613062608ce46eeb27,38,43),(0x15dd605c298e7dfb68106,38,51),(0x2f6d38c1d31f85714e238,39,43),(0x217c1cd5e735b7796eea8,42,43),(0x2cf38a8e4fe97b17ee86,43,43),(0x2415972671542023258b36,43,53),(0x23ad9865617edc119e8535,43,54),(0x1d5c949ef0336eeaf5e04a,43,56),(0xa4a9ecbe67103d6a41b6062,45,50),(0x1a04509635fdce4fd04ea4e,45,56),(0x4dd25861288b4eb39194a7c,45,59),(0x6241a71f14b048269519806,48,48),(0xb3370236f353c094d0fa65a,49,56),(0x2a195c001a6a291cc17a104,51,51),(0x5a04b5b1533a7aeb133030a,54,54),(0x6c66bf21358073977ef8370,55,58),(0x37b96e3f0cf352ae0eb4ca0,56,56),(0x7766f7a93af5d38628eb4ba,56,58),(0x334529ebe9ca8058b2c5d5a,57,57),(0x2fd1f75a0059ba20df4c0c4,57,58),(0x11dcaaff56279a00c80e8a3e,58,58),(0x30d64d7676bf980d5a9e25e,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3545 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3545

namespace W113Vega13.C04.N3547
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3547
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3547.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4b16f7158497920ec0,0x1112010000111,[.raw 2 0x15f7fd5 8 0x139020135020304]⟩,⟨2,0x34c1978e23d30be268,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13902013102]⟩,⟨2,0x6e36e81c1f619ef0,0x1112010001111,[.raw 2 0x15f7f55 8 0x139020304013502]⟩,⟨2,0x399c972e5f58de9f60,0x11021000011,[.raw 2 0x3d7dff5 27 0x132022d382d31022b121804120210140f140e020d460c460b5a17]⟩,⟨2,0x1332da8c1a372b5518,0x1011021000011,[.raw 2 0x1d7dff5 27 0x13002193805361e331e31192d012b021f0c180c0f0a0e020d3c17]⟩,⟨2,0x6fa558f3e2503ec0d0,0x111021000011,[.raw 2 0x357dff5 21 0x12c02143814341431012b101802170a0f280c4111]⟩,⟨2,0x7dc586998b31430498,0x1001010200110,[.raw 2 0x1f77fd7 14 0x136020c04013301310130020a08]⟩,⟨2,0x39fa7bf3355fd6e7e0,0x1001010201110,[.raw 2 0x1f77f57 16 0x136020c020306013701330130020a08]⟩,⟨2,0x1a426c986b65c19058,0x100120111100,[.raw 2 0x37df55f 27 0x193805361e331e31192d012b021f0c180c0f0a0e020d3c17013002]⟩,⟨2,0x158ffb3f65629e01e0,0x1102111000,[.raw 2 0x3f5f57f 10 0x1350203040134020b04]⟩,⟨2,0x2ed1b5abfa6b77dba8,0x1100102111100,[.raw 2 0x17df55f 24 0x64345f31042b0221021e02192a122a112a0f01cd13013202]⟩,⟨2,0x120ad6474e0f2025a0,0x1010201110,[.raw 2 0x3f77f57 16 0x136020304013701330130020c020a0a]⟩,⟨2,0x1ff236c38f7c335528,0x120111100,[.raw 2 0x3fdf55f 13 0x1938012b01261907012c020c04]⟩,⟨2,0x443f49c4caae043e8,0x1001101210000,[.raw 2 0x1f5ddff 12 0x135020c04012e0222020306]⟩,⟨2,0x76cf3d900be04ae48,0x100120110100,[.raw 2 0x37df5df 17 0x193919381937012b0126190b0130020304]⟩,⟨2,0x42593d99a7c9f99230,0x101101210000,[.raw 2 0x375ddff 33 0xa392d37193619350a33142d01260a220c1d02180e120411641901340222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3547.length) := [(0x1708c760abf6be47560,3,13),(0x265e462cf436645ec0,3,24),(0x3e1fcdee7cf10a9c8,3,39),(0x289776a2997b17bd240,10,15),(0x54003d519e09855f400,10,52),(0x1126b15b64fb0b8a2a0,12,20),(0x8e5642be6b23242dad0,12,24),(0x46ef2b953dbd47a8e10,12,26),(0x2a10b5d2cc3b13ba1c0,12,29),(0x2c5a64e396514c2708,12,42),(0x1920a14240ebbf9aa8,13,43),(0x69643f2c89d9a8150,13,45),(0x110bc60377c6a3b3f48,13,57),(0x668e50aa13eaf6dc20,14,29),(0x7c6c8aebcb2b7cb9f0,14,36),(0xa0096e0a3181a4b30,15,15),(0xe2a56246bbc48ea6f0,15,51),(0x447c1ac99b36c6dda8,15,56),(0x5ce800d35994613d0,16,43),(0x407bf2ce51bf815c70,16,52),(0xcd499d501950a82640,16,57),(0x550e8d3be8d53863b0,18,18),(0x1a17c9c9faea297fc0,18,29),(0x155d464f108f406e22,18,43),(0x7676aee3b2f7dd7320,18,45),(0xb4f54fbeb4bb3e4990,18,48),(0x163366a99da34724fa,20,43),(0x96685aaa615e694fb0,20,56),(0x3be4001b7339bfd398,22,48),(0x597baee40861a26350,22,55),(0x1a37ad548c7ca34ef70,22,56),(0x29e269b6c56dcbc550,24,29),(0x2ac7ab79a5b10f924f0,24,34),(0x273d9d64284c56b910,24,43),(0x1f2dc6f2e22efc81010,24,45),(0xc512a0cdf1082833c8,24,47),(0x1ba892dd3c7250d4c78,24,48),(0xeb21116d5042d31f30,24,49),(0x3ed49eda5596fd09c88,24,56),(0x41f1b77789ddd92a50,25,29),(0x159fabafb760acbcb18,25,50),(0xbd90b24e88cc8ae810,26,34),(0x1c1ca69b31e36d72e,26,43),(0x52473f10e404a0afe,29,43),(0x15feba87b17bb94fd48,29,45),(0x994c379459b7b636f0,29,49),(0x7e9c72210c17b9cab8,29,55),(0x2651fcf6a4e65f4e6a0,29,56),(0x163a4a0383e2fdda0,31,43),(0x5aa0d40940cffb55c0,31,57),(0x1ea6167a34b895d8770,32,36),(0x8c27e3072888b2eb80,33,36),(0x7c36c28986744f07f0,33,56),(0xb2639b0229ec1b868,34,38),(0x1b8fa6a066aeb56bd98,36,51),(0x195a677c40b200429b0,36,52),(0x16603681b016f521490,36,57),(0xbac32f37a9bbaeca,39,43),(0x3f2a531000a7bd58c,39,48),(0x18e883080a9fd4f0cc,39,50),(0x27610ad9d161d7885,43,43),(0xc19a5c0725957d9e5,43,45),(0x21e82cb97341e9ef4,43,56),(0xbad286000efd339bc,43,57),(0xe6edc1501f993a0da0,47,47),(0x41bca49cd3b8e91878,48,48),(0xd9765fb1f487f36bb8,48,50),(0x663b9ab83be8c4f61c,49,57),(0x72cff5f2c6ba42361c,50,50),(0xaf2c5c57c357c5ae04,51,55),(0x65e518a42a5600ab94,52,57),(0x561ae555f884442b8,53,53),(0x2dcdcdd0d13de5e18,55,57),(0x40d6a25a422e726bc,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3547 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3547

namespace W113Vega13.C04.N3550
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3550
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3550.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xc8474efa3632222b6aae,0x100102111100,[.raw 2 0x37df55f 28 0x196330293317d2e0b2b06263c200a1f0a1932173c1104bf15013002]⟩,⟨2,0xf8f5ef7c7ac9bafb0702,0x11012000011,[.raw 2 0x3d77ff5 24 0x1320264345f31042b0221021e02192a122a112a0f01cd13]⟩,⟨2,0xa10b84d4d71f5524ad31a,0x1000210101100,[.raw 2 0x1ff775f 24 0x13b020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x29e8ee498f7e2307eccc0,0x1000120101100,[.raw 2 0x1fdf75f 26 0x13b027d38192e322d322c092b04263c1c0a1b0a1a6e0d029315]⟩,⟨2,0x1e3e0632e5ebf687ebd2c,0x1000120111100,[.raw 2 0x1fdf55f 25 0xa3b0a390a380a34012b0818021704120a0f040d2d15012c02]⟩,⟨2,0x18b31679a767e21067086,0x111021000011,[.raw 2 0x357dff5 25 0x12c020a3b0a390a380a34012b0818021704120a0f040d2d15]⟩,⟨2,0x29edc8463ed352e7da364,0x1111021000011,[.raw 2 0x157dff5 13 0x130020b041938012b01261907]⟩,⟨2,0x2cb9b0e605efc3be2366e,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013b02]⟩,⟨2,0x15db07d3f48500f141702,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5341422021d021802160215020e0f0f013102]⟩,⟨2,0x95a2c2146667cf5cc14e,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013702]⟩,⟨2,0x1ceda2eef24261a0dd4e6,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13b02482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x64b177248c54b71291a8,0x1001010200111,[.raw 2 0x1f77fd5 14 0x13601330130020c080131020a04]⟩,⟨2,0x186a241b1f3ca540e828,0x100102110100,[.raw 2 0x37df5df 32 0x8813702ac3502ac3405d5331d2b052a222632213219780e0baa150130020304]⟩,⟨2,0x13036febb333ef8a6be7c,0x1001010201110,[.raw 2 0x1f77f57 16 0x136020c020306013701330130020a08]⟩,⟨2,0x3056d91db98fda7d27e56,0x1001010201111,[.raw 2 0x1f77f55 31 0x3a93b03a92c112b012a01270a1f01c81a01b41601b412079d130137020a04]⟩,⟨2,0x12086e1f3798ff3ec2032,0x200100111101,[.raw 2 0x3fdf55d 8 0x13302012d020c04]⟩,⟨2,0x418a616344997e950276,0x11012001111,[.raw 2 0x3d77f55 27 0x193919334b32012b01260a210a180a16140e64034b150137020c04]⟩,⟨2,0x42d4b1c3bb6bd47278e6,0x100200111101,[.raw 2 0x37ff55d 33 0x1330202de3b193902f73001962f01962d072b022701961d0a18460f0a0d02f717]⟩,⟨2,0x37dc506518ef919cf378c,0x102111000,[.raw 2 0x3fdf57f 26 0x13902042a012703261e210a1f1e1a0a160a126a0e1e0d02d415]⟩,⟨2,0x605777996324688f4fec8,0x101211000,[.raw 2 0x3fddd7f 31 0x1390232363233012b022a01d222141c281614130a101e0f480e1e0d01ff19]⟩,⟨2,0xce7b90c8b2e1c085d40c,0x1100100110120,[.raw 2 0x17df5df 27 0x143b1437032b2822081d061308120e0f080d280c37150132020304]⟩,⟨2,0xc81df58372be1f3db918,0x100102110000,[.raw 2 0x37df5ff 23 0x137020534053205300221021802160211020e14030f13]⟩,⟨2,0x165b5f8e539b82ab7117a,0x101201010011,[.raw 2 0x377ddf5 29 0xa3b05390a3805330a2d012b0a1d02180812040e040d1917013b020a04]⟩,⟨2,0x61bad17a8ea8e749c38e,0x1101012000111,[.raw 2 0x1777fd5 27 0xa3b05390a3805330a2d012b021808120e0e040d19150139020a04]⟩,⟨2,0x1f26416bbfd4468fc6d2,0x100101210001,[.raw 2 0x37dddfd 33 0x137013301300602932f02932d0b2b01270a200a1a01e6160a146e0f0a0d04d815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3550.length) := [(0x1f3fcaf6119874d71732,12,38),(0xe700ba3dabb557a13a04,13,13),(0x868e0dda272847f0eb170,13,14),(0x1e08c129f0e20d1e088a8,13,18),(0x64876e2c9a23242b706,13,39),(0x65c164b9f1771f19e7e3c,13,45),(0x4e421a568e9000d3519c,14,16),(0x101bf2e8c0423c21a156,14,43),(0x41bd215fad941a5269950,15,15),(0x316e571e70173eec3d578,15,22),(0x819bc1262a3e7da91024,15,51),(0x3c0f6b8ee6321c5bb0498,16,22),(0x250734e8e7225dcba7d6,16,43),(0x9c3dc4160230cd292fe08,16,51),(0x31fca8f67f3fd3ef0b5e,16,52),(0x7f0201a19350b8536874,17,18),(0x1ea8ffa83509d0833cc6,17,43),(0x1f5fea01deb75baccaa7c,18,18),(0x27e7ec420e95cffacbaa0,18,24),(0x5ed275fa21ea64d5f978,18,26),(0x24e5e1661c027c6809f10,18,29),(0x869ed8547e681a39dffc,18,43),(0x25db1b6da0a48ddaffba4,19,51),(0x3d91ee2e72d2044bfe3a,20,43),(0x3d22cb8da85050a949f6,20,50),(0xa3ed75ba01ac364ab6ae,20,56),(0x106cddbf115034bb0c0a6,20,57),(0x2c75d93f73677732caaa,21,57),(0x6d853dbfe6b99f08115c,21,59),(0x2cc8c7503da797e525c28,22,24),(0x96f41722a1c02f9971aa8,22,56),(0x64e6a551f2fd726c19b10,23,57),(0x1e650533b92961a89f44,24,26),(0xa6431661b668ae19284e,24,43),(0x2fd7af23093231a8bd648,24,56),(0x119a3ee7bb53d321b7644,24,57),(0x6661b8ac588b1a04d1fe0,25,58),(0x4ac0bd241407ce32aad08,26,26),(0xead81bbc1c31d236a1be8,28,29),(0x8f1070430a6ddcd62e788,29,40),(0x1a4548517e38dd7e67c62,29,43),(0x3a4f3eaffc1b58270c6c,29,50),(0xbae1d8da3213837eab094,29,54),(0x2b2059f980f5618052890,32,32),(0x234c8af556df831d95a44,32,33),(0x3469f5a6a7a862aa8b64,33,43),(0x155c2c185d72b2da4d144,33,51),(0xb8d0f388e0bf19993a8,35,39),(0x19b47015f991c9b09fbe2,35,41),(0xb7930de9e3d2296aacdf,38,55),(0x2279dbed69483fe513385,38,57),(0x31c851b3682520f585d5c,38,59),(0xff075229c8644b54c28,39,43),(0x47306003e6b8a0f5c9bb,39,50),(0x17cffa20791838756405,39,58),(0xc3850f891ee34ba8897b,41,50),(0x1119cba445c8625155aad,41,51),(0x11dd57fdc0034c1784f1,41,57),(0x14af176f095500d098b51,41,58),(0xbce93fb3880f5e6a98c7,41,59),(0xb3d743cd7143aa9e73a,42,43),(0x8273cb80660dbf5d988a,42,50),(0x15790930283d2ebfe40,43,43),(0xa5e283e499ba1fd55534,43,52),(0x6ec2db1a4818fd7574ef,43,59),(0x408979068cf008b2020cc,52,52),(0x429f80238bc5d9b018c70,53,53)]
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
theorem conclusion : AffineWireTree.Solves t3550 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3550

namespace W113Vega13.C04.N3551
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3551
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3551.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2ad9a9885fffa7900,0x1111010200111,[.raw 2 0x1577fd5 31 0x323b32363233032a01822228160a130a120a101e0f2e0e140d01d719013902]⟩,⟨2,0xb0e21d9b0ff980980,0x111001020011,[.raw 2 0x357dff5 21 0x13b02143814341431012b101802170a0f280c4111]⟩,⟨2,0x911fbced6f971f3d0,0x1111021000011,[.raw 2 0x157dff5 13 0x12c020c041938012b01261907]⟩,⟨2,0x63b557101d8c6d220,0x12011000011,[.raw 2 0x3df5ff5 8 0x13202013a020b04]⟩,⟨2,0x1538cf63c616a93a0,0x11012000011,[.raw 2 0x3d77ff5 24 0x1320264345f31042b0221021e02192a122a112a0f01cd13]⟩,⟨2,0x15fe1eb222eaa770,0x1011021000011,[.raw 2 0x1d7dff5 27 0x13002193805361e331e31192d012b021f0c180c0f0a0e020d3c17]⟩,⟨2,0x17f9c2564490b3ca0,0x1102111000,[.raw 2 0x3f5f57f 25 0xf3a28391432052f142d012b0a1c0a1808124113012e020c04]⟩,⟨2,0xb5a493b318e8eb210,0x120111100,[.raw 2 0x3fdf55f 13 0x1938012b01261907012c020c04]⟩,⟨2,0x9bb51e322acd0e30,0x100120111100,[.raw 2 0x37df55f 27 0x193805361e331e31192d012b021f0c180c0f0a0e020d3c17013002]⟩,⟨2,0x3615b25d22fac53f0,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1930012b01263222190901330131013006]⟩,⟨2,0x3a65313872acf1040,0x1101210000,[.raw 2 0x3f5ddff 12 0x13502012e0222020c020308]⟩,⟨2,0xdc98b181421240090,0x1001010101120,[.raw 2 0x1f7775f 12 0x136020c020306013b022404]⟩,⟨2,0x37dfdb77805f9b920,0x1000102111000,[.raw 2 0x1fdf57f 27 0x139020c0419331932192e322c022b02260a1c0a1b0a1a140e7d15]⟩,⟨2,0x61431a7d7e6685c70,0x1100100111102,[.raw 2 0x17df55f 8 0x133020c04013202]⟩,⟨2,0x695072ef12f7c4ec0,0x101101210000,[.raw 2 0x375ddff 33 0xa3a2d3719360f350a33142d01260a220c1d02180e12040e5a1901340222020306]⟩,⟨2,0xe820e0edcfd50140,0x101211000,[.raw 2 0x3fddd7f 31 0x13902323b32363233032a01822228160a130a120a101e0f2e0e140d01d719]⟩,⟨2,0x3715de343e9a91540,0x110101010021,[.raw 2 0x35dddfd 12 0x13b0224040136020c020306]⟩,⟨2,0x39c991603c0e40c10,0x1100102110000,[.raw 2 0x17df5ff 27 0x137020c04193919334b32012b01260a210a180a16140e64034b15]⟩,⟨2,0x14875a18111e5a2c0,0x100101210001,[.raw 2 0x37dddfd 38 0x1370133013006193b193902ac2f02ac2d0d2b022701260a1a028e160a1401820f0a0d05bc19]⟩,⟨2,0x73f12f50d134cde20,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x28eb611e4ed1e6330,0x1000110101120,[.raw 2 0x1fd775f 13 0x1938012b0127320c1909013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3551.length) := [(0x15ae7de696bf139b00,3,13),(0x1ca1fb25d4a6ee11a0,12,22),(0x34b826c3a4cf4a9520,12,26),(0x997a0b8d2485a3ce0,13,29),(0x7a4c9c88e1831c060,13,34),(0x584b36da6847e7f40,13,56),(0x1ac9655edf3404c20,14,14),(0x1a4e9bfc01fa66102,14,43),(0x3c33294ea0d955620,15,22),(0x30c37d076ff9e51960,15,36),(0x287188a1e7aadd5a30,15,51),(0x306f8f2661d49d9a0,16,22),(0x1416707a0fdfab87e,16,43),(0x10272e3674d0749100,16,58),(0x14a05c099190e0a420,18,18),(0xa351534c648499ac0,18,24),(0x107a8f0940833e1d40,18,35),(0x2043202f926bb2f74,18,43),(0x5cff10bbc220c3ef0,18,45),(0x3c085e81636dbabe0,18,55),(0x32a137a272641b100,18,57),(0x1547560654c0221ff0,18,58),(0xa8431136cc7f4bee0,21,34),(0xf0c54a8607c2c2780,22,22),(0xaa5d4462da2595160,22,24),(0x19e2eef4bcffe44c0,22,34),(0xe385b242d3e47256,22,43),(0x14b6d39eb8ed014d00,22,56),(0x157c56d8cbb68a6400,22,57),(0x66001282359ab9a80,24,24),(0x2043202f926bb2f74,24,43),(0xc6cfe82dba7f36380,24,48),(0x36dff573a45d5fbd70,24,56),(0xc6b852ebcd6e395e0,26,34),(0xbd28dc0ecdb3e9780,27,36),(0x5f4843390714ce72,27,43),(0xcf1777a5e7ff22600,27,55),(0xa039fcd46bb7b4a40,28,45),(0x962e353d4a9065240,29,29),(0x2043202f926bb2f74,29,43),(0x242e6603bceab57350,29,52),(0x635c2975e6b71caf0,29,55),(0x2d543a1c4e1dc9ca50,29,56),(0x40ec40289bca052c0,29,59),(0x2c01c96cdae6374e0,31,31),(0x3f9724c65637c070,31,43),(0x1bb0a8708fd7821300,31,51),(0x4f77efa688faa1abe0,32,36),(0x7880f73f3448af760,32,45),(0x12f52af1208e6a4f0,34,41),(0x18e91e243f9e2bc60,36,51),(0xd689df03578ea2c0,38,50),(0x36ecd07d8ce25f60,39,50),(0x82d84950875412e0,41,51),(0xfb2c9522f9b893c0,42,50),(0x22ccbfef70e9ec7f4,43,45),(0x28fffe1126d065435,43,51),(0x42e1c4dd9fab5efb7,43,58),(0x58368ef2a1e9c1f98,45,45),(0x1cf7a0b0caeccb8e60,45,57),(0x169263982f580245f0,45,59),(0xb255e1eebd6feaeb0,50,53),(0x1138ad7e54d28a5880,50,55),(0xaf19de65629c00a08,51,55),(0xf003e672bace83e38,51,56),(0x6f301d1921f1a3fa50,55,58),(0x5ac54b9a6738cc060,56,56),(0x8e3df6dc877b69c560,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3551 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3551

namespace W113Vega13.C04.N3552
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3552
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3552.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x223ac1fe88d505f2,0x111021000011,[.raw 2 0x357dff5 25 0x12c020a3a0a390a380a34012b0c18021704120a0f140c2d15]⟩,⟨2,0x148c446d1c77533a,0x1111021000011,[.raw 2 0x157dff5 13 0x12c020c041938012b01261907]⟩,⟨2,0x25961e090ee1ceea,0x1001120111100,[.raw 2 0x1f5f55f 24 0x12a0229032614210a1f1e1a66180a140a12029813013a02]⟩,⟨2,0x1b8715562af19f90,0x120111100,[.raw 2 0x3fdf55f 13 0x1938012b01261907012c020c04]⟩,⟨2,0x5c15cad37cd97e2,0x100120111100,[.raw 2 0x37df55f 26 0x323a1e3750331931372d012b0c1f0c1a2a18160f018715013002]⟩,⟨2,0x234369585d4d53e8,0x1011010200110,[.raw 2 0x1d77fd7 31 0x1930012b012632221909503a50380533032b02212020021e0219421201aa13]⟩,⟨2,0x30866a352b6ecbb2,0x111012000111,[.raw 2 0x3577fd5 27 0x19331932192e322c022b02260a1c0a1b0a1a140e7d150139020c04]⟩,⟨2,0xef3f918974c0fb2,0x1111012000111,[.raw 2 0x1577fd5 27 0x12a0329012703261e210a1f1e1a0a160a1201880e02d415013902]⟩,⟨2,0xca106c77467083c,0x1111010200111,[.raw 2 0x1577fd5 31 0x32363233012b022901d222141c281614130a101e0f5c0e0a0d01ff19013902]⟩,⟨2,0x3121b0653b6bc620,0x110101010021,[.raw 2 0x35dddfd 37 0x373a1e3919381e371e34012b142446221a213a1d0a0f040d01a00c01b91b0136020c020306]⟩,⟨2,0x4ac8ac581525882,0x1001010101120,[.raw 2 0x1f7775f 37 0x136020c020306373a1e3919381e371e34012b142446221a213a1d0a0f040d01a00c01b91b]⟩,⟨2,0x17c045bca1651b4,0x1111010200110,[.raw 2 0x1577fd7 25 0x192d062b0527062604d8223c0e320d320c02ac110139020004]⟩,⟨2,0x26cd3f67098d25e,0x1011010201110,[.raw 2 0x1d77f57 33 0x2932f02932d0b2b01260a200a1a01e6160a140a10640f0a0d04d8170137020004]⟩,⟨2,0x133bf5168bcbf5f8,0x1100102111100,[.raw 2 0x17df55f 24 0x64345f31042b0221021e02192a122a112a0f01cd13013202]⟩,⟨2,0x3ed01ee1afcaada,0x101101210000,[.raw 2 0x375ddff 50 0xa370a3505330a2d0a22021d021802120211020e1915553a3c39193832340a33032b32220a214e1610121e0f018c0c01c319]⟩,⟨2,0x947c852c4fb338c,0x1101210001,[.raw 2 0x3f5ddfd 19 0x135020004193a012b01263222320c3203190d]⟩,⟨2,0x987942a5b3736b0,0x100101210001,[.raw 2 0x37dddfd 33 0x13702000402932f02932d0b2b01260a200a1a01e6160a140a10640f0a0d04d817]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3552.length) := [(0x6997096d57ccaaa0,3,13),(0x12a3545eba1bb340,9,43),(0x1b2ab180c86929550,10,16),(0x26947738b14af3dc,10,20),(0x48782f82de5b3cf8,10,31),(0x379078dddea8932c4,10,36),(0x11a03a5e568395b90,12,13),(0x1180d5f32839b7338,12,22),(0x80a5d4cb81b6d378,12,24),(0x66ed6584c69f3404,12,26),(0x175af29926b757e0,12,43),(0x11f69290090ef98c,13,22),(0x54f17c116733e790,13,29),(0xdbf53af638b280,13,56),(0x56e382f51fc822,14,39),(0x829309b01c0aa82,14,43),(0x1df467d11ce88d9a,14,51),(0x159e6e5aaae51aeb6,14,58),(0xc498f7558f1934,15,24),(0x28fa8b007418088,15,29),(0x55ec64c2ae504fd4,15,36),(0xa0851c4bdd526fa0,15,51),(0x3bcdecec287b254,16,24),(0x9a861475704e97e,16,43),(0x2957f17ce2fe505c,16,51),(0x2b26bcbc93d28774,17,34),(0x6968151ac0052a3c,18,18),(0x34cb84b6abe65550,18,34),(0x7ad063684d54d3c,18,43),(0x321c6fc7dd5dc6aa,18,45),(0x5e09dc2652d4d54,20,43),(0x12338bae01b944a4,22,24),(0x8deddc71bbc19dc,22,25),(0x10d481cd777c7c60,22,26),(0x63cfd4722d6f60c4,22,35),(0x30f720014a02025e,22,48),(0x65f0104f9ea4dffe,22,56),(0x394d6ee7b0ec14a8,22,57),(0x10d99a4a160377410,22,58),(0x21ac06ec4acb0830,24,24),(0x1e9105155998d550,24,29),(0xc9894ae097858764,24,34),(0x7c0af1c0d639c8e,24,43),(0xe6abd87077e2813e,24,48),(0xc70dbef6665fd3b8,24,56),(0x14ab2f23abdaa24c,29,29),(0xfed3c07161ab84,29,36),(0x7ee9714ebf573b0,29,43),(0x5cc293fc2b032782,29,52),(0x7ce0996187f44658,29,55),(0x12c3cd15aa99d2c2e,29,56),(0x7eb14d08555381a0,29,57),(0x82fab45aa0acada,31,51),(0x66e4d4568e856678,32,36),(0x6997096d57ccaaa0,33,36),(0x12361715abe85fce,33,51),(0x182df362863d0190,33,58),(0x4d263fd0c09e6ee,34,38),(0x83fccbc8adbfd548,34,52),(0x2392be0a4c0b9cb0,36,38),(0x403a5e69ec93218,38,50),(0x3ca19a07520b99c,39,50),(0x575ae49881766b4,42,50),(0xc09a9ba90f23f78,43,51),(0xc8593bcea82c1afd,45,50),(0x8c20313f0f359ae,50,50),(0x2be3ad1814f69049,50,53),(0x7ef293052ae70c32,51,52),(0x1693894b085957776,51,58),(0x685efbdc528928d4,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3552 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3552

namespace W113Vega13.C04.N3554
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3554
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3554.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x30b91,0x11011000021,[.raw 2 0x3d75ffd 33 0x132022d342d31192f082b462446220e210e1a22121810180f180d01820c01af1b]⟩,⟨2,0x2bf75,0x11021000011,[.raw 2 0x3d7dff5 12 0x1320201350224020b020308]⟩,⟨2,35234,0x100120111100,[.raw 2 0x37df55f 14 0x1350133012d022402030a013002]⟩,⟨2,39328,0x100102111100,[.raw 2 0x37df55f 28 0x196330293317d2e0b2b06263c200a1f0a1932173c1104bf15013002]⟩,⟨2,50321,0x100100111120,[.raw 2 0x37df55f 34 0x4bf3401af33048d312c2b0e2901a021141e01a01a1413018c105a0f0aad17013002]⟩,⟨2,32770,0x11011000210,[.raw 2 0x3d75ff7 13 0x1932012b012619070133020c04]⟩,⟨2,90147,0x211011000010,[.raw 2 0x3d75ff7 8 0x12d020133020c04]⟩,⟨2,71485,0x111021000010,[.raw 2 0x357dff7 14 0x12d02013501330130022402030a]⟩,⟨2,32868,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201350224020306]⟩,⟨2,41946,0x11011200010,[.raw 2 0x3d75ff7 41 0x2ac3506a03203a93103903001af2f01962d0c2b01290627322306d2227820461006871b0133020c04]⟩,⟨2,83556,0x1011011200010,[.raw 2 0x1d75ff7 38 0x2ac35193203a93109973001af2f01962d0c2b01290627322306d2227820461006871b013302]⟩,⟨2,26765,0x1120111000,[.raw 2 0x3f5f57f 16 0x13501340132022402030a012e020c04]⟩,⟨2,4297,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1350224020306012c02]⟩,⟨2,24965,0x120111101,[.raw 2 0x3fdf55d 16 0x13501330132022402030a012d020c04]⟩,⟨2,5872,0x11211000010,[.raw 2 0x3d75ff7 19 0x193419321930012b01263224190d0133020c04]⟩,⟨2,9643,0x100120110100,[.raw 2 0x37df5df 14 0x1350133012d0224080130020304]⟩,⟨2,67229,0x11010200111,[.raw 2 0x3d77fd5 36 0x1963501963303a9320b2b052a012902ac220a20321c0a1b4616320f03c2190131020c04]⟩,⟨2,2943,0x1011010200111,[.raw 2 0x1d77fd5 25 0x193519333230012b012a32220a1d14160a150a0f6415013102]⟩,⟨2,976,0x100100211101,[.raw 2 0x37dfd5d 38 0x1330202ac35193203a93109973001af2f01962d0c2b01290627322306d2227820461006871b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3554.length) := [(4336,0,0),(8106,0,1),(7925,0,2),(8508,0,3),(8536,0,4),(8501,0,5),(8510,0,6),(8504,0,7),(8496,0,8),(8501,0,9),(8519,0,10),(8536,0,11),(8479,0,12),(4335,1,1),(7255,1,2),(8443,1,3),(8744,1,4),(7991,1,5),(7324,1,6),(8484,1,7),(9576,1,8),(9679,1,9),(8173,1,10),(9340,1,11),(8753,1,12),(4837,2,2),(8568,2,3),(8513,2,4),(8912,2,5),(9307,2,6),(8961,2,7),(7285,2,8),(7398,2,9),(9080,2,10),(7923,2,11),(8594,2,12),(4125,3,3),(8468,3,4),(8380,3,5),(8455,3,6),(8472,3,7),(8218,3,8),(8173,3,9),(8575,3,10),(8460,3,11),(8346,3,12),(0x342da,3,14),(0x8ff4b,3,15),(0x47d69,3,20),(0xdb147,3,22),(0x51a5f,3,24),(0xf4da4,3,29),(34363,3,31),(86623,3,33),(0xf2491,3,52),(3516,4,4),(7773,4,5),(7738,4,6),(8690,4,7),(9023,4,8),(9014,4,9),(8561,4,10),(10124,4,11),(8333,4,12),(4405,5,5),(9223,5,6),(8118,5,7),(8116,5,8),(8087,5,9),(8380,5,10),(8057,5,11),(8343,5,12),(5307,6,6),(7722,6,7),(7967,6,8),(7936,6,9),(7591,6,10),(6736,6,11),(8321,6,12),(0x1039de,6,48),(4673,7,7),(7577,7,8),(7501,7,9),(9625,7,10),(9350,7,11),(8325,7,12),(4738,8,8),(9444,8,9),(7204,8,10),(7852,8,11),(8342,8,12),(4699,9,9),(7188,9,10),(7821,9,11),(8298,9,12),(5136,10,10),(9490,10,11),(8352,10,12),(0x28931,10,13),(0x73db5,10,25),(0x532ec3,10,35),(0xc14805,10,36),(0x94d61,10,46),(0xa18e02,10,49),(4317,11,11),(8345,11,12),(4141,12,12),(50764,12,26),(0x321b5,12,44),(0x90167,12,52),(0x1bc3f6,12,53),(1362,13,43),(0x39411,13,48),(0xd4e10,14,52),(0x9ddc5,15,36),(1418,15,43),(96779,16,51),(21848,19,43),(60610,19,51),(0x195b5,20,50),(0x459de,21,50),(348,21,51),(0x439d3,22,36),(0x21022,22,51),(0x376e5,22,53),(10995,23,43),(0x12b187,23,52),(0x101f06,24,34),(25209,24,36),(11219,24,43),(0x83b79,24,52),(9404,25,43),(0x10a97b,25,48),(0x5c918,25,51),(17721,26,43),(18652,28,43),(0x356a1,29,50),(26413,30,43),(0xa3f2f,30,48),(0x2cd80,32,36),(21838,32,43),(0x58766,32,48),(0x2b312,33,34),(62503,33,35),(14353,36,38),(0x24e422,36,51),(0x1bbe0c,36,53),(3501,38,43),(0x19a4f,38,48),(60259,43,45),(0x331a25,46,52),(0xae712,47,49),(0x99619,48,50),(0x53f95a,49,52),(0x2bf63c,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(49,![0,9,-10,0,40,5,-3,1,-12,-12,2,-26,0]),(78,![0,16,-4,0,19,-25,-40,31,-2,-2,22,39,0]),(15893,![0,3,-3,0,1,-2,-1,-2,3,3,-4,0,0]),(819,![0,2,5,0,-24,-10,-11,9,5,5,11,40,0]),(3977,![0,1,-4,0,-11,-2,40,-31,-3,-3,-13,15,0]),(1230,![0,35,-37,0,4,-11,-24,-22,40,40,-33,-1,0]),(2092,![0,13,-6,2,1,-1,-40,16,-8,-8,36,29,0]),(208,![0,40,-37,31,-20,-1,-29,-16,38,38,-27,-5,0])]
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
theorem conclusion : AffineWireTree.Solves t3554 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3554

namespace W113Vega13.C04.N3555
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3555
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3555.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3ed1d,0x11012000011,[.raw 2 0x3d77ff5 28 0x132024b3301af31642e072b02262820281732110a0f05bc0c02f715]⟩,⟨2,90544,0x12011000011,[.raw 2 0x3df5ff5 26 0x132024b343233022b02260a1d0a180a160a110a0e01c80c7d15]⟩,⟨2,92440,0x1012011000011,[.raw 2 0x1df5ff5 32 0x1300204f13402c533182b0e260a1d6e1c0a1b0a1a6e180a160a116e0e07b619]⟩,⟨2,0x2df19,0x100102111100,[.raw 2 0x37df55f 28 0x196330293317d2e0b2b06263c200a1f0a1932173c1104bf15013002]⟩,⟨2,0x21d21,0x1102100111100,[.raw 2 0x17df55f 26 0x4b343233022b02260a1d0a180a160a110a0e01c80c7d15013202]⟩,⟨2,0x18b4e,0x110101001021,[.raw 2 0x35ddf7d 23 0x135020d2b0129072602ac220a1a3c193c183c0d02c511]⟩,⟨2,87675,0x1011010200111,[.raw 2 0x1d77fd5 27 0x19333230012b6422021d0a1802160c15020f0a0e280a5017013102]⟩,⟨2,44120,0x11010200111,[.raw 2 0x3d77fd5 31 0x19334132012b64220620021d0a1802160615020f0a0e0a0a41190131020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3555.length) := [(6143,0,0),(13937,0,1),(13367,0,2),(14663,0,3),(12732,0,4),(12955,0,5),(13783,0,6),(13124,0,7),(14192,0,8),(12034,0,9),(14697,0,10),(14384,0,11),(13431,0,12),(0xc2879,0,13),(0x120a5b,0,36),(6885,1,1),(13275,1,2),(12751,1,3),(13867,1,4),(13319,1,5),(12802,1,6),(13873,1,7),(13387,1,8),(13724,1,9),(13620,1,10),(13893,1,11),(13499,1,12),(6776,2,2),(13956,2,3),(13330,2,4),(13509,2,5),(14125,2,6),(13434,2,7),(13411,2,8),(13549,2,9),(13377,2,10),(13100,2,11),(13532,2,12),(5948,3,3),(14086,3,4),(13355,3,5),(12377,3,6),(15014,3,7),(14002,3,8),(15314,3,9),(0x22d513,3,10),(12494,3,11),(13521,3,12),(0x2d44a,3,34),(0xe8741,3,36),(0xd391b,3,51),(0x155b95,3,52),(6564,4,4),(12840,4,5),(13189,4,6),(13592,4,7),(14114,4,8),(12529,4,9),(14461,4,10),(14442,4,11),(13469,4,12),(6549,5,5),(13714,5,6),(13522,5,7),(14701,5,8),(13022,5,9),(13757,5,10),(13854,5,11),(13501,5,12),(7446,6,6),(12610,6,7),(13619,6,8),(14287,6,9),(12181,6,10),(13083,6,11),(13445,6,12),(7085,7,7),(13183,7,8),(13007,7,9),(0x1ab9d1,7,10),(12940,7,11),(13458,7,12),(0x1881fa,7,52),(5899,8,8),(14169,8,9),(12745,8,10),(11866,8,11),(13496,8,12),(5994,9,9),(14533,9,10),(14015,9,11),(13456,9,12),(6448,10,10),(13308,10,11),(13459,10,12),(0xe957b,10,26),(0x38dc82,10,35),(0xe6ed7f,10,36),(0x172fda,10,46),(0x24b07a,10,49),(7061,11,11),(13465,11,12),(73820,11,43),(6740,12,12),(0x7e8ce,12,17),(33149,12,18),(0x1fd2e8,12,24),(0x5db08,12,25),(0x928d2,12,30),(0xed071,12,49),(2427,13,43),(0x17c96b,13,48),(0x309e1,13,50),(0x346d5,13,52),(0x4dcb4,14,52),(0xc0009,14,53),(13021,15,43),(54830,15,48),(0x28314,15,50),(0x25ff1,15,51),(26243,15,52),(0xe753e,16,51),(2959,17,43),(0x3db35,17,51),(0x4bf72,18,24),(19021,18,43),(0x917c3,18,51),(0x2f536,18,53),(10781,19,43),(2411,20,43),(4307,21,43),(0x7a840,23,52),(0xcc4ca,24,34),(0xa4a1e,24,35),(0x15ab4e,24,36),(34049,24,43),(0xb0144,24,44),(0x4eec7,24,45),(0x39e6b,24,48),(0xbed30,24,52),(0x61cd1,24,53),(0x4755a,25,51),(11785,26,43),(95003,26,52),(10192,27,43),(0x479ff,29,35),(20948,29,46),(0x91f35,29,49),(0x40071,29,53),(17234,30,43),(0x25b40,31,51),(13478,32,53),(0xae809,33,34),(0x1a33b,33,51),(0x1ddde,33,53),(0x285940,34,48),(0x40ed40,34,50),(0x68780,36,40),(0x18cb6a,36,48),(0x374208,36,50),(0xd5d26,46,52),(0x28b68,49,51),(0x14b8aa,49,52),(0x1b61fe,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(8015,![0,2,-3,1,3,4,2,-3,-4,-4,0,-4,0]),(0x25aa7,![0,2,-3,0,0,-2,2,-4,1,1,-1,3,0]),(1300,![1,4,7,-2,15,-40,-33,35,6,10,9,39,0]),(5313,![0,2,-3,-4,2,3,-4,1,1,-3,1,-1,0]),(1985,![5,17,-14,3,12,2,-40,18,-6,-9,20,4,0]),(227,![3,7,-10,27,8,28,11,-21,-40,-7,3,-22,0]),(1349,![35,-7,5,-40,23,13,-16,10,-21,40,-33,-20,0]),(1087,![7,10,-13,-30,7,0,9,-29,-17,-6,9,40,0])]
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
theorem conclusion : AffineWireTree.Solves t3555 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3555

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve3555 : AffineWireTree.Solves t3555 goal := N3555.conclusion
theorem solve3554 : AffineWireTree.Solves t3554 goal := N3554.conclusion
theorem solve3553 : AffineWireTree.Solves t3553 goal := AffineWireTree.combine t3553 l3553 goal solve3554 solve3555
theorem solve3552 : AffineWireTree.Solves t3552 goal := N3552.conclusion
theorem solve3551 : AffineWireTree.Solves t3551 goal := N3551.conclusion
theorem solve3550 : AffineWireTree.Solves t3550 goal := N3550.conclusion
theorem solve3549 : AffineWireTree.Solves t3549 goal := AffineWireTree.combine t3549 l3549 goal solve3550 solve3551
theorem solve3548 : AffineWireTree.Solves t3548 goal := AffineWireTree.combine t3548 l3548 goal solve3549 solve3552
theorem solve3547 : AffineWireTree.Solves t3547 goal := N3547.conclusion
theorem solve3546 : AffineWireTree.Solves t3546 goal := AffineWireTree.combine t3546 l3546 goal solve3547 solve3548
theorem solve3545 : AffineWireTree.Solves t3545 goal := N3545.conclusion
theorem solve3544 : AffineWireTree.Solves t3544 goal := N3544.conclusion
theorem solve3543 : AffineWireTree.Solves t3543 goal := N3543.conclusion
theorem solve3542 : AffineWireTree.Solves t3542 goal := AffineWireTree.combine t3542 l3542 goal solve3543 solve3544
theorem solve3541 : AffineWireTree.Solves t3541 goal := AffineWireTree.combine t3541 l3541 goal solve3542 solve3545
theorem solve3540 : AffineWireTree.Solves t3540 goal := N3540.conclusion
theorem solve3539 : AffineWireTree.Solves t3539 goal := N3539.conclusion
theorem solve3538 : AffineWireTree.Solves t3538 goal := AffineWireTree.combine t3538 l3538 goal solve3539 solve3540
theorem solve3537 : AffineWireTree.Solves t3537 goal := AffineWireTree.combine t3537 l3537 goal solve3538 solve3541
theorem solve3536 : AffineWireTree.Solves t3536 goal := N3536.conclusion
theorem solve3535 : AffineWireTree.Solves t3535 goal := N3535.conclusion
theorem solve3534 : AffineWireTree.Solves t3534 goal := AffineWireTree.combine t3534 l3534 goal solve3535 solve3536
theorem solve3533 : AffineWireTree.Solves t3533 goal := N3533.conclusion
theorem solve3532 : AffineWireTree.Solves t3532 goal := AffineWireTree.combine t3532 l3532 goal solve3533 solve3534
theorem solve3531 : AffineWireTree.Solves t3531 goal := AffineWireTree.combine t3531 l3531 goal solve3532 solve3537
theorem solve3530 : AffineWireTree.Solves t3530 goal := AffineWireTree.combine t3530 l3530 goal solve3531 solve3546
theorem solve3529 : AffineWireTree.Solves t3529 goal := N3529.conclusion
theorem solve3528 : AffineWireTree.Solves t3528 goal := N3528.conclusion
theorem solve3527 : AffineWireTree.Solves t3527 goal := AffineWireTree.combine t3527 l3527 goal solve3528 solve3529
theorem solve3526 : AffineWireTree.Solves t3526 goal := AffineWireTree.combine t3526 l3526 goal solve3527 solve3530
theorem solve3525 : AffineWireTree.Solves t3525 goal := N3525.conclusion
theorem solve3524 : AffineWireTree.Solves t3524 goal := AffineWireTree.combine t3524 l3524 goal solve3525 solve3526
theorem solve3523 : AffineWireTree.Solves t3523 goal := N3523.conclusion
theorem solve3522 : AffineWireTree.Solves t3522 goal := N3522.conclusion
theorem solve3521 : AffineWireTree.Solves t3521 goal := AffineWireTree.combine t3521 l3521 goal solve3522 solve3523
theorem solve3520 : AffineWireTree.Solves t3520 goal := AffineWireTree.combine t3520 l3520 goal solve3521 solve3524
theorem solve3519 : AffineWireTree.Solves t3519 goal := AffineWireTree.combine t3519 l3519 goal solve3520 solve3553
end W113Vega13.C04

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C04 FlatVega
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 4 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = false
      rw [pair1]
      exact decide_eq_false (not_le.mpr h1)
    · change decide (11 / 50 ≤ pairMass w 2) = true
      rw [pair2]
      exact decide_eq_true h2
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
    have v0 : Valid t0 x := CanonicalCaseTable.valid 4 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 4412 := eval_mask w 4412 l0 (by decide +kernel)
    have v1792 : Valid t1792 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e1792 : evalLinear l1792 x = signedMass w 4413 := eval_mask w 4413 l1792 (by decide +kernel)
    have v2808 : Valid t2808 x := by
      refine push_valid 38 t1792 ⟨negLinear l1792, true⟩ x v1792 ?_
      change 0 < evalLinear (negLinear l1792) x
      rw [evalLinear_neg, e1792]
      exact neg_pos.mpr (hneg 4413 (by decide))
    have e2808 : evalLinear l2808 x = signedMass w 3271 := eval_mask w 3271 l2808 (by decide +kernel)
    have v2809 : Valid t2809 x := by
      refine push_valid 38 t2808 ⟨l2808, false⟩ x v2808 ?_
      change 0 ≤ evalLinear l2808 x
      rw [e2808]
      exact hpos 3271 (by decide)
    have e2809 : evalLinear l2809 x = signedMass w 3207 := eval_mask w 3207 l2809 (by decide +kernel)
    have v2887 : Valid t2887 x := by
      refine push_valid 38 t2809 ⟨negLinear l2809, true⟩ x v2809 ?_
      change 0 < evalLinear (negLinear l2809) x
      rw [evalLinear_neg, e2809]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e2887 : evalLinear l2887 x = signedMass w 2364 := eval_mask w 2364 l2887 (by decide +kernel)
    have v3261 : Valid t3261 x := by
      refine push_valid 38 t2887 ⟨negLinear l2887, true⟩ x v2887 ?_
      change 0 < evalLinear (negLinear l2887) x
      rw [evalLinear_neg, e2887]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e3261 : evalLinear l3261 x = signedMass w 5767 := eval_mask w 5767 l3261 (by decide +kernel)
    have v3517 : Valid t3517 x := by
      refine push_valid 38 t3261 ⟨negLinear l3261, true⟩ x v3261 ?_
      change 0 < evalLinear (negLinear l3261) x
      rw [evalLinear_neg, e3261]
      exact neg_pos.mpr (hneg 5767 (by decide))
    have e3517 : evalLinear l3517 x = signedMass w 1731 := eval_mask w 1731 l3517 (by decide +kernel)
    have v3518 : Valid t3518 x := by
      refine push_valid 38 t3517 ⟨l3517, false⟩ x v3517 ?_
      change 0 ≤ evalLinear l3517 x
      rw [e3517]
      exact hpos 1731 (by decide)
    have e3518 : evalLinear l3518 x = signedMass w 2365 := eval_mask w 2365 l3518 (by decide +kernel)
    have v3519 : Valid t3519 x := by
      refine push_valid 38 t3518 ⟨l3518, false⟩ x v3518 ?_
      change 0 ≤ evalLinear l3518 x
      rw [e3518]
      exact hpos 2365 (by decide)
    exact solve3519 x (fun j => hw.nonneg _) (weights_mass w hw) v3519
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
