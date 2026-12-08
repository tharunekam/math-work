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
def t3675 := AffineClosure.negative t3517 l3517
def l3675 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t3676 := AffineClosure.positive t3675 l3675
def l3676 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,-1,1,1]
def t3677 := AffineClosure.positive t3676 l3676
def l3677 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3678 := AffineClosure.positive t3677 l3677
def l3678 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3679 := AffineClosure.positive t3678 l3678
def t3680 := AffineClosure.negative t3678 l3678
def l3680 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3681 := AffineClosure.positive t3680 l3680
def l3681 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3682 := AffineClosure.positive t3681 l3681
def t3683 := AffineClosure.negative t3681 l3681
def l3683 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,-1]
def t3684 := AffineClosure.positive t3683 l3683
def t3685 := AffineClosure.negative t3683 l3683
def l3685 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t3686 := AffineClosure.positive t3685 l3685
def t3687 := AffineClosure.negative t3685 l3685
def t3688 := AffineClosure.negative t3680 l3680
def l3688 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3689 := AffineClosure.positive t3688 l3688
def l3689 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3690 := AffineClosure.positive t3689 l3689
def t3691 := AffineClosure.negative t3689 l3689
def l3691 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t3692 := AffineClosure.positive t3691 l3691
def t3693 := AffineClosure.negative t3691 l3691
def t3694 := AffineClosure.negative t3688 l3688
def t3695 := AffineClosure.negative t3677 l3677
def l3695 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3696 := AffineClosure.positive t3695 l3695
def t3697 := AffineClosure.negative t3695 l3695
def t3698 := AffineClosure.negative t3676 l3676
def l3698 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3699 := AffineClosure.positive t3698 l3698
def l3699 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3700 := AffineClosure.positive t3699 l3699
def l3700 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t3701 := AffineClosure.positive t3700 l3700
def t3702 := AffineClosure.negative t3700 l3700
def l3702 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,1]
def t3703 := AffineClosure.positive t3702 l3702
def t3704 := AffineClosure.negative t3702 l3702
def l3704 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3705 := AffineClosure.positive t3704 l3704
def t3706 := AffineClosure.negative t3704 l3704
def t3707 := AffineClosure.negative t3699 l3699
def t3708 := AffineClosure.negative t3698 l3698
def l3708 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3709 := AffineClosure.positive t3708 l3708
def t3710 := AffineClosure.negative t3708 l3708
def l3710 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3711 := AffineClosure.positive t3710 l3710
def l3711 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3712 := AffineClosure.positive t3711 l3711
def l3712 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,1,-1,-1,-1,1]
def t3713 := AffineClosure.positive t3712 l3712
def l3713 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,-1,1,1,1,-1]
def t3714 := AffineClosure.positive t3713 l3713
def t3715 := AffineClosure.negative t3713 l3713
def t3716 := AffineClosure.negative t3712 l3712
def t3717 := AffineClosure.negative t3711 l3711
def t3718 := AffineClosure.negative t3710 l3710
end W113Vega13.C04

namespace W113Vega13.C04.N3679
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3679
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3679.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,81235,0x1011010200110,[.raw 2 0x1d77fd7 15 0x1930012b0126322219090131020004]⟩,⟨2,58331,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x1ace3,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,23191,0x1011010200111,[.raw 2 0x1d77fd5 27 0x193405331930012b6e22021d0a181815020f5a0a32006e17013102]⟩,⟨2,0x190b7,0x1011012000111,[.raw 2 0x1d77fd5 21 0x3730012b02210a200c1802150c0e32003c11013102]⟩,⟨2,0x4509a,0x101001010021,[.raw 2 0x377ddfd 31 0x1360246314b30032b01962402210220021902171e16201404101e0f01a019]⟩,⟨2,0x2a80f,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,23725,0x1110012000110,[.raw 2 0x15f7fd7 10 0x1350132013006012802]⟩,⟨2,92694,0x100102111100,[.raw 2 0x37df55f 28 0x41344b31052e032b3820021b021a1c1702120211020f019617013002]⟩,⟨2,28433,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13501320130022208012802]⟩,⟨2,5350,0x100101211001,[.raw 2 0x37ddd7d 15 0x1310200041930012b012632221909]⟩,⟨2,17792,0x1101211001,[.raw 2 0x3f5dd7d 12 0x12802013501320130022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3679.length) := [(2995,0,0),(6026,0,1),(5133,0,2),(5288,0,3),(0x33b11,0,4),(5168,0,5),(5600,0,6),(5240,0,7),(5419,0,8),(5436,0,9),(5411,0,10),(4734,0,11),(5147,0,12),(0x266cd,0,13),(0xf8839,0,15),(0x5983c,0,24),(0x7c9fc,0,35),(0x99ef1,0,49),(0x1add4f,0,53),(0x134d34,0,54),(1701,1,1),(3757,1,2),(5706,1,3),(6254,1,4),(5796,1,5),(5938,1,6),(5869,1,7),(5983,1,8),(5968,1,9),(5892,1,10),(5767,1,11),(5880,1,12),(2426,2,2),(5791,2,3),(5893,2,4),(5588,2,5),(5380,2,6),(5792,2,7),(5835,2,8),(5730,2,9),(5669,2,10),(6340,2,11),(5741,2,12),(2568,3,3),(5128,3,4),(5931,3,5),(5444,3,6),(5074,3,7),(4887,3,8),(4917,3,9),(5015,3,10),(5108,3,11),(6139,3,12),(22579,3,24),(0x114e51,3,32),(47809,3,42),(2805,4,4),(5199,4,5),(5019,4,6),(5211,4,7),(5126,4,8),(5157,4,9),(5446,4,10),(5037,4,11),(5084,4,12),(0xb613f,4,44),(0x1c2523,4,48),(0x8fe36,4,52),(2156,5,5),(5372,5,6),(5239,5,7),(5832,5,8),(5788,5,9),(4631,5,10),(5966,5,11),(5416,5,12),(2890,6,6),(5049,6,7),(5378,6,8),(5374,6,9),(5003,6,10),(4836,6,11),(5546,6,12),(2877,7,7),(5250,7,8),(5265,7,9),(5865,7,10),(5516,7,11),(4595,7,12),(2441,8,8),(4909,8,9),(5332,8,10),(4953,8,11),(5605,8,12),(2446,9,9),(5323,9,10),(4964,9,11),(5622,9,12),(2758,10,10),(5963,10,11),(4852,10,12),(54440,10,43),(0x60a7a,10,48),(2675,11,11),(4735,11,12),(2788,12,12),(14893,12,43),(33894,15,52),(0x24ff2,18,34),(0xa6f60,22,36),(0x4940e,24,44),(0x40ba0,24,48),(0x1d91e,24,49),(23323,24,52),(0x30c97,27,36),(72243,27,51),(11332,28,35),(33886,28,49),(0x2f8ce,29,35),(0x4e7e7,29,49),(0x2ea56,29,53),(24747,29,54),(0x2d431,30,51),(0x6b365,31,36),(0x4c25a,31,51),(0x2a211,32,34),(0x196129,32,36),(0x32fe1,32,45),(0x54f66,32,49),(0x1b91b,32,52),(0x38a8c3,34,36),(0x177aac,34,40),(0x194b8,34,43),(0x1c107d,34,47),(0x34a04,34,50),(0x271edd,34,51),(0x1089eb,35,51),(0x124bba,35,52),(14629,36,39),(0x36333,36,40),(73776,36,42),(31865,36,43),(0x105cdf,36,45),(0x476d78,36,52),(2839,38,43),(1734,39,43),(19781,39,51),(439,42,43),(326,43,43),(3437,43,48),(6937,43,51),(27973,43,52),(21624,43,53),(0x278df,45,51),(0x58dcc,46,53),(0xaeb6d,48,48),(54884,48,53),(0x1025d2,49,50),(69295,49,51),(0x1312ae,51,52),(0x78598,51,53),(0xc4da1,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(249,![8,-2,-19,30,14,-40,4,-6,29,29,-13,10,-11]),(711,![13,1,-7,-22,37,-24,-28,29,0,0,34,23,-40]),(102,![2,0,3,-8,14,-33,-8,3,-4,-4,-31,37,40]),(395,![36,1,-3,-11,40,-30,-1,2,-24,-24,38,39,-15]),(1394,![13,2,-16,-13,-21,21,18,17,0,0,30,-25,-40]),(0x3137a,![4,1,-4,2,2,-2,2,-2,2,2,-2,-3,1]),(209,![40,5,-40,17,24,-21,24,-19,20,20,-17,-30,10])]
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
theorem conclusion : AffineWireTree.Solves t3679 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3679

namespace W113Vega13.C04.N3682
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3682
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3682.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2ef95973a540738068,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x1b0aa76131fc9477060,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1930012b01263222190901370131013006]⟩,⟨2,0x9d40e0f4fb5a11c768,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1c2abaf0d751e6582e4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x15bc04312e8d3fd59b0,0x1011011000021,[.raw 2 0x1d75ffd 33 0x130022d385037553202cf31282d0f2b5a22641d101c521a22185210100f03f41b]⟩,⟨2,0x17e5db1124ebc24c204,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x172bc1f5ac16363e394,0x1011012000111,[.raw 2 0x1d77fd5 21 0x19375030012b02210a200c1802150c0e3c11013102]⟩,⟨2,0x1c20b7257d1e8f6b0dc,0x100102111100,[.raw 2 0x37df55f 28 0x196370293317d2e0b2b06263c200a1f0a1932173c1104bf15013002]⟩,⟨2,0x6b5b619260ba796cbc,0x110010002111,[.raw 2 0x35f7fd5 6 0x13802012f02]⟩,⟨2,0x275fa60be55ab19bf1c,0x1010210101100,[.raw 2 0x1df775f 30 0x136025f346431042b021f501d021b021a0218261702130212020d01cd19]⟩,⟨2,0x1556cda204509f16d44,0x110010001121,[.raw 2 0x35f7f5d 11 0x13802192f012b01291907]⟩,⟨2,0x2c08a43eb9696fcaa4,0x1201010000111,[.raw 2 0x1f77fd5 8 0x134020131020a04]⟩,⟨2,0x1dde4f875df0f2de0a8,0x110012000110,[.raw 2 0x35f7fd7 10 0x1350201370130012f06]⟩,⟨2,0x2dbc57cb534a35026cc,0x101201010011,[.raw 2 0x377ddf5 30 0x5f346431042b021f501d021b021a0218261702130212020d01cd19013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3682.length) := [(0x1542ef97f5a5720aa68,0,41),(0x8764e028afd4207794,4,41),(0x60b472920ceeacf9d0,13,16),(0x520110ecec9917fea4,13,50),(0x39221605e8d1b8322b4,13,51),(0x183066a0f5848c428a,14,43),(0xbcc90873a6153fbfe8,14,45),(0x5209f503a8eb8491f9c,14,49),(0x4e3cd52ac9ecc70e5fc,14,56),(0xda5478d9e7f6cbb00,15,24),(0x36234c756d694cfcc68,15,36),(0x2bec6a33d865669b578,16,55),(0x1639a089a7b934f058c,17,56),(0x63b461a7e3968f60e98,18,18),(0xa3ff6c58f691f5e268,18,43),(0x7d5cc4f0a076c49af4,18,52),(0x99385f89c2a1c198a4,19,43),(0x13a738706b833065608,20,24),(0x5486869bf6523a3cac,21,53),(0x136e93ae496ea750140,22,23),(0x20bd632906b10447ab0,22,24),(0x133df2094241f018680,22,25),(0x46aa93baf5936613798,22,49),(0x24c4016d5f5a570abc8,22,53),(0x758d6c06c69fd46b804,22,56),(0x4c6c99a6b6e3344cb40,23,34),(0x616cb20bfc4a7c07950,23,35),(0x2e6f8292db28c8f2588,24,30),(0x1252d2ff1cf9ec26e0,24,32),(0x119687b93ce853bbc4,24,41),(0x416e93c6141f1da708,24,54),(0x2882f79f8b29809188,25,29),(0xa43e26686c9371bf80,25,34),(0x287da9306ac4d846f64,25,48),(0xfd38352ef2a7018298,26,29),(0x14fb528e19b8850c448,26,56),(0x1ea680e5128cbf8ecf4,27,56),(0xa9f69f19b89e4336d0,28,29),(0x15d8a810ab727448678,28,40),(0x4d8937530e00203810,28,43),(0x111500339c006b0fc970,28,49),(0xe83906c980d6c377e4,28,56),(0xf59d2b70be0a3e8a30,29,29),(0x9c877740b83bc9e3c58,29,40),(0xc4d0619094b0bfcf080,29,44),(0x15c429897330145f6c4,29,55),(0xae38b7c291ac342a2,30,43),(0x103e563cb20c152a238,30,55),(0x4e50a316e4094fa920,31,35),(0xd44dcc00e18e303c598,32,36),(0x3a8924b0a12f523c08,32,43),(0x3e7deecd13b05ab4ca8,32,53),(0x3c57bcbe66ac1f66ecc,32,54),(0x51a627c4a9a3c885c10,33,34),(0x5ed8f19e512d3a90828,33,45),(0x26a3459e869c01d9cc,33,52),(0x90d5abf1de20aea452c,33,56),(0x337616b9b58fcc2090,35,43),(0x4007342d565eee2782,38,48),(0x35ea5c7b3c8545c89c,38,49),(0x3d7cfc6e1967a1f356,38,56),(0xa485a305d7af5c827,39,43),(0x1f01ba875906bd4202,39,48),(0x7dd91009fd847f15a,39,56),(0x14ed6a59448e8a7486,41,48),(0x44b0b73845f8bbcda,42,43),(0x2adc02d61d5b70484e,42,48),(0x7ef59f75f602c92ee,43,43),(0xb00ed0b871ef1b76f6,43,44),(0x4dfa31f812f9364dd,43,46),(0x438c48ff51dcf0451a,43,56),(0x11e1c224e06975ae134,45,51),(0xf2849d2574b83522690,46,54),(0x289b2c32e59e8d0c092,49,51),(0xcc141f6024a41e5fb30,50,50),(0x1cab4b6e672721a1460,52,56),(0x42697f4b6bcbd5f5ce8,53,54),(0x2be4c97ed6ddf5cacbc,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3682 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3682

namespace W113Vega13.C04.N3684
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3684
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3684.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xe85d532f487acf82e47ae,0x1011011000021,[.raw 2 0x1d75ffd 33 0x130022d396e37643202ed31372d0f2b5a226a1d041c581a16185810160f04921b]⟩,⟨2,0xc3ec868e07534a3996f20,0x1011012000011,[.raw 2 0x1d77ff5 28 0x130020196370293317d2e0b2b06263c200a1f0a1932173c1104bf15]⟩,⟨2,0x226e883153b8472ae86a3a,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0xed095fdf0bb69626aa2bc,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x54b1047dbe2c7d8afaa35a,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0xc76ae519254cb67e0add4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x194844096470860143b1a0,0x100102111100,[.raw 2 0x37df55f 28 0x196370293317d2e0b2b06263c200a1f0a1932173c1104bf15013002]⟩,⟨2,0x956012a7d9c2d8fc21a8,0x100100111120,[.raw 2 0x37df55f 33 0x2d396e37643202ed31372d0f2b5a226a1d041c581a16185810160f04921b013002]⟩,⟨2,0x6383b4c79d886226cd192,0x1112010000111,[.raw 2 0x15f7fd5 12 0x134020a0401390138013106]⟩,⟨2,0x33c6ca169f4e020104f1d4,0x1010210101100,[.raw 2 0x1df775f 30 0x136025f346431042b021f501d021b021a0218261702130212020d01cd19]⟩,⟨2,0x2df1b2153164a10e2d9d68,0x110210001110,[.raw 2 0x35f7f57 16 0x1390132012d02240801380137013006]⟩,⟨2,0x290f38e636e1a8ba05afa,0x1011010200111,[.raw 2 0x1d77fd5 31 0x1939193819371e36193405331430012b6e22021d18150c0d280a6e1b013102]⟩,⟨2,0x28221db8159e112be8feb2,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1930012b01263222190901370131013006]⟩,⟨2,0x2ce695fae04b5dcfe97350,0x1001010200111,[.raw 2 0x1f77fd5 16 0x13901380134022402230a0131020a04]⟩,⟨2,0x35ef960097056ae58d89fe,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x2e8eac3ac599fe459bb2ec,0x101201010011,[.raw 2 0x377ddf5 30 0x5f346431042b021f501d021b021a0218261702130212020d01cd19013602]⟩,⟨2,0xbf2e46842384963981242,0x101001210011,[.raw 2 0x377ddf5 27 0x53728342831052d022b50230e1d141c12190213020d5a17013602]⟩,⟨2,0xabff8dac5718b0330eedc,0x1102111000,[.raw 2 0x3f5f57f 14 0x139013801310601320130012e06]⟩,⟨2,0x3d43860f6966ab7cb4e70,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1380201330131012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3684.length) := [(0x205109707de963407ebff8,13,13),(0x40aefeb83372ec04ee842c,13,16),(0x45a89d74eb3d9e9bb4f88,13,22),(0x660a857ba9eab7573da94,13,26),(0xac6a11b5620595766d5578,13,34),(0x3bfdad9bcd424f3165ae24,13,51),(0x328f267912149ebc66140c,13,52),(0xdb212bcb171ea9a231a180,13,57),(0x4d99e1793c66ea621a04,14,43),(0x17201cc24e9502bc65d2550,15,36),(0x10d75d38f6d44e995d2bd2,15,49),(0xf9db312891b223c48671b6,15,53),(0x7d7c85ed767dd1ee0d8dc,15,57),(0x41dd6c1325071500abf88,16,43),(0x1a1d0a5046d99c8128355a,16,52),(0x51eb67c67b29f42bda0aea,16,55),(0x92f9701c3b0885caeb0882,17,49),(0x65306cfde184477fee703c,18,18),(0x6d744e0e6adca0edd9abc,18,43),(0x4bfb38ed2ede389d363d1e,18,52),(0x939d286cbec4578f57b0e,19,43),(0xc8cf3f5b6c6234a1bfe7a8,22,36),(0x1d6974e311302a7136c8e,22,43),(0x11f295c038af6be07f3830c,23,34),(0x275ece7505138942b3f1908,24,34),(0x2d3b055bf454f16163cdb4,24,45),(0x7dd27f8bdecfea642c1f6a,24,49),(0xa24614b1c9bf6868b6f6b2,24,51),(0xf85d5e5b1b05d2035552c,25,29),(0x3aaf094eda6cee31da1a58,25,34),(0x176ca2a7fc363951b705c4c,25,48),(0x32a548bc31d8c20b4586c,26,36),(0x9988d476770e358ff493ce,26,49),(0x8fd061189a00d192808706,26,57),(0x3207cc536c35de75acd722,27,57),(0x2ba96d1dc2a6ea60dc582,28,43),(0x512177525ac337bc98d5de,28,49),(0x2c94be6a8f80eda3875cb8,29,29),(0xc0300e40fd2ead8134c20,29,40),(0x8aafa298b8a806864c7864,29,44),(0xda51f8afcd43f5d99b88b2,29,49),(0x4a25c5113db2e4bf0de6e,30,43),(0x9ca5c132e955c80612e4c4,30,57),(0x5372c4936dbc66a82217ec,31,55),(0x7605f525ce5309d33f1228,31,57),(0xe35ecdbd1bade75131824,32,53),(0x4ebde5d5d21507f71b5b30,33,49),(0x71d421c195c618a894e274,33,52),(0x3769ca594e7ab84979f6,35,43),(0x1e208063badb716955d316,36,38),(0x4fe8b68e2c267b35b1fe6,36,41),(0x1e438b9bfbfa578c6ca6fc,38,48),(0x1907f9dc61772e75c15fc0,38,49),(0x7cb20fd70bdeb2a65d62f,38,57),(0x7b1422b9451a3f50c50a,39,43),(0xc3fd22f7689646c61805,39,57),(0x44e0c23fdc02d64b80c1e,41,49),(0x12171d2ba338630bd12340,41,55),(0xecc381cb375f1ecc7e24b,41,57),(0xadbfbcad05cb040f5992,42,43),(0xd5bf367713f70f359d3cc,42,49),(0x64aebbaab5e7b9248008,42,53),(0x922f0a0a5c1b08462511,43,43),(0x136d50f17c60f48b6a6597,43,44),(0xa69455a79a952cc3c2422,43,52),(0x598a58dbf235c82f8bdc28,44,55),(0x184f9f446f7fca81b4f0d8f,50,50),(0x66f527258c17b670b386f7,52,52),(0x10e4a9484bba3d1cc3d5a39,53,54),(0xa6640a8a9420d65687e2af,54,54),(0x2a242aa83da0243340dfc0,55,55),(0xcbfa15feceb8959a130c3,56,56),(0x24a4e9a88f198a70e2eeb6,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3684 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3684

namespace W113Vega13.C04.N3686
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3686
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3686.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x143e3e3866d90e1474ca72,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x36d06341ba2e54c20b9e82,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x4ed4d26fffbd7813e4ceca,0x10120101100,[.raw 2 0x3ddf75f 28 0x13a0269346931042b041f021a02190218281702130211580d01dc17]⟩,⟨2,0xe3a997433a4d6e4e9b314,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x34758a5dcff2080ec0cb36,0x100102111100,[.raw 2 0x37df55f 28 0x196370293317d2e0b2b06263c200a1f0a1932173c1104bf15013002]⟩,⟨2,0x1266ee0759ac1903977cf6,0x100100111120,[.raw 2 0x37df55f 33 0x64372d33323202a731322d0c2b5a22501d021c3e1a14183e10140f03901b013002]⟩,⟨2,0x21df561a7db3589ed3e73c,0x1001010200111,[.raw 2 0x1f77fd5 39 0x3c23a02c538058a343230122b032a01fa2301fa2201a0196e163212058a00089a190131020a04]⟩,⟨2,0x313c594a6b58fbf603ae4,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13a02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x41921e024c314134243e16,0x10210101100,[.raw 2 0x3df775f 29 0x13a02053932340a302d2f032b6e24021f1a1d0618201202101a0d7d19]⟩,⟨2,0x2713d356bd6aca2d2b98e4,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x264edf6ac9dfd5c2ccbf90,0x1002100111101,[.raw 2 0x1fdf55d 10 0x1380137013306012d02]⟩,⟨2,0xcd57b76e1647b17ee867e,0x1011012000111,[.raw 2 0x1d77fd5 21 0x3730012b02210a200c1802150c0e32003c11013102]⟩,⟨2,0x42e82e13961a98c52a7da,0x1011010200110,[.raw 2 0x1d77fd7 15 0x1930012b0126322219090131020004]⟩,⟨2,0x5c7fb0df19b97d29336090,0x1101021010011,[.raw 2 0x177ddf5 28 0x69346931042b041f021a02190218281702130211580d01dc17013a02]⟩,⟨2,0x290b17292ce38e2d2a2b92,0x1011010001211,[.raw 2 0x1d77f75 10 0x1330201380137013506]⟩,⟨2,0x177c39c51cd41fb35d312,0x110210001111,[.raw 2 0x35f7f55 12 0x1370133012d022408013802]⟩,⟨2,0xcd43461b9c382dbc57662,0x1001100111201,[.raw 2 0x1f5f57d 10 0x1380137013306013502]⟩,⟨2,0x1fe2c59218eac72872d204,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x12fa7487ced03c6fd3e5d8,0x110012001111,[.raw 2 0x35f7f55 10 0x1330131012e06013802]⟩,⟨2,0x23139dbc467206c6574732,0x1110012000110,[.raw 2 0x15f7fd7 8 0x135020c04012802]⟩,⟨2,0x1df1e479d5df994392c9d0,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1350222020c06012802]⟩,⟨2,0x18af540075021a7cedd206,0x100102110100,[.raw 2 0x37df5df 14 0x138013701350601330131013006]⟩,⟨2,0x5ee292dc760da881088a0,0x101201010011,[.raw 2 0x377ddf5 30 0x5f346431042b021f501d021b021a0218261702130212020d01cd19013602]⟩,⟨2,0x956620628e3b1bd3b3678,0x100100110120,[.raw 2 0x37df5df 41 0x323a02c53903f43701e13102932d312b0e296424058a226e1d6e18460f280d07e81b01330131013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3686.length) := [(0x2e3c02851e2e6cee744bc4,3,38),(0x6f689eade6d98d68c61404,13,13),(0x1256a786c1b8fa0f9d2129c,13,35),(0xd5ffab73d37c8ec30ee1a,13,46),(0x210713c529e58e41397918,13,49),(0xe84edf7eea0429e3da56ba,13,51),(0x7ffa33aa5017a1d9ad5ce2,13,55),(0x751b64b1b5304c6bafced8,15,36),(0x44b4ad54d05d0a27f844e0,15,51),(0xb6c4d7bc23f4eb2626996,16,43),(0x136efd633cbdc6991e39e8,16,51),(0xe6571302ff3b64c9d040be,16,55),(0x1293c85694b856d904e56,17,43),(0x30b38e2929022a138889a8,17,49),(0xd92267bc6984ce40279e4,18,29),(0x11dbea0b0489a482ba63a90,18,40),(0xc92727944116df2d69724,18,43),(0x17ec8b2c5ff9389917fc,19,43),(0x506404b723130c8f669760,21,36),(0xb22619371bb8581a2b98e,21,52),(0x63d1613b2f8d38eb81a670,22,24),(0x144125d3a47dc974ccc23a0,22,36),(0x230df8c3b8b1e96ed603f8,22,51),(0x286ada0e95fcce15ce73be8,23,34),(0x2a53f7502266519907a556,23,48),(0x1a0c2990b2c8447983ed05c,24,34),(0xd99ffdddb2e9f13cc1b32e,24,48),(0x11327e8125caf2b976df92,24,54),(0x47c83a7e06a662388bf924,24,58),(0xdacb664403822f656f386,26,43),(0x145407172f34739f987f8ba,26,49),(0x5c09b3e831f9cd5262ff3c,26,52),(0x4e0f2f7240ff370a2f6c2,26,55),(0x42ff10714b154cad725826,27,58),(0x1fc0561aa2cfc2d7f796a,28,43),(0x6305763ae1d9ce22af0bc0,28,52),(0x50e479fd156320c5a3bf00,29,29),(0xec9ec91674c661fc86e6f6,29,49),(0xebf9c44b4d863caa4cfcb0,29,58),(0xacb0dde7bd505040489d1c,31,51),(0x2f5716ce600f905d4ef5ca,31,55),(0x173ca29945d7881a51a6748,32,36),(0x71da3c4ecf745818d8e24,32,43),(0xb9765b93bd52f526b8452,32,45),(0x1c46639fcdf9e7f7edc6cc8,32,49),(0xc33f6ea60597d11dcd50fc,32,52),(0x5c4ff6e0623ddb11a80a92,33,51),(0xea5f57060d143b92c47e8,34,43),(0x2569b0cfab8c05dbd660a,35,43),(0x87e764b804ba6cc856c04,36,38),(0xd440abae8db3e3bc072c8,36,41),(0x4209cd54eabdf550cddc,38,43),(0xe2ae655e0a0a44072fb52,38,49),(0xc6ac606da7793ff58e56,39,43),(0x6b10d24bc09687d7a383bf,40,40),(0x1610bf10e773ed029206d,41,49),(0x36e2a1da4d5025434ade4,41,55),(0x28e90a4e9268d987d91f3,42,43),(0x26f575d1552c386ecb2bf,43,55),(0x14006e0b1f8caa7b3438cb9,45,46),(0x363e27433e4319ef42f838,45,53),(0x10076a9b755b0cd5edfd53,46,52),(0x10b6733a093680a85ae9a84,47,56),(0x2b3c60e4ca0e9df9bd8159e,50,50),(0x461d7f080a5374b1b2d7a7,52,55),(0x3acbc7df37731204f4204f,55,55),(0x38f0fc9fb7d567cc2f3df2a,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3686 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3686

namespace W113Vega13.C04.N3687
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3687
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3687.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1ad4e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x3c132,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,93870,0x1011012000111,[.raw 2 0x1d77fd5 21 0x3730012b02210a200c1802150c0e32003c11013102]⟩,⟨2,14506,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13302013102]⟩,⟨2,11931,0x1011010200111,[.raw 2 0x1d77fd5 29 0x536193405331430012b6e22021d0a181815020d5a0a32006e19013102]⟩,⟨2,59167,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602013a02]⟩,⟨2,0x25561,0x2101001010011,[.raw 2 0x377ddf5 6 0x13a02013602]⟩,⟨2,68097,0x101201010011,[.raw 2 0x377ddf5 30 0x5f346431042b021f501d021b021a0218261702130212020d01cd19013602]⟩,⟨2,23696,0x1110012000110,[.raw 2 0x15f7fd7 8 0x135020c04012802]⟩,⟨2,92071,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,27352,0x110012001111,[.raw 2 0x35f7f55 10 0x1330131012e06013802]⟩,⟨2,98209,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1350222020c06012802]⟩,⟨2,2205,0x100102110100,[.raw 2 0x37df5df 14 0x138013701350601330131013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3687.length) := [(2176,0,0),(3955,0,1),(3049,0,2),(3421,0,3),(3484,0,4),(2950,0,5),(4054,0,6),(3092,0,7),(2866,0,8),(2934,0,9),(3247,0,10),(3927,0,11),(3010,0,12),(0x2f155,0,58),(1903,1,1),(3518,1,2),(3072,1,3),(3061,1,4),(3457,1,5),(3849,1,6),(3477,1,7),(2761,1,8),(2889,1,9),(3446,1,10),(3298,1,11),(3361,1,12),(1768,2,2),(3097,2,3),(3035,2,4),(3027,2,5),(2941,2,6),(3611,2,7),(3737,2,8),(3765,2,9),(3538,2,10),(3298,2,11),(3305,2,12),(1759,3,3),(3488,3,4),(3436,3,5),(3406,3,6),(3361,3,7),(3460,3,8),(3432,3,9),(3388,3,10),(3447,3,11),(3396,3,12),(0x1cf59,3,17),(0x2afda,3,56),(0xb2eb2,3,58),(1751,4,4),(3639,4,5),(3501,4,6),(3314,4,7),(3212,4,8),(3338,4,9),(3319,4,10),(3361,4,11),(3510,4,12),(0x89afd,4,34),(0x20bd54,4,48),(0xabffe,4,52),(1833,5,5),(2696,5,6),(2886,5,7),(3811,5,8),(3479,5,9),(3337,5,10),(2871,5,11),(3842,5,12),(1855,6,6),(3102,6,7),(3343,6,8),(3419,6,9),(3271,6,10),(3895,6,11),(2920,6,12),(1666,7,7),(3995,7,8),(3627,7,9),(3211,7,10),(3023,7,11),(3086,7,12),(1485,8,8),(2519,8,9),(3979,8,10),(3717,8,11),(3361,8,12),(1584,9,9),(3303,9,10),(4207,9,11),(3417,9,12),(1617,10,10),(2570,10,11),(3299,10,12),(0x2fcd94,10,36),(1496,11,11),(2883,11,12),(1826,12,12),(24415,13,45),(11246,14,43),(0x56ca1,15,36),(0x96eef,15,51),(15960,16,43),(0x53a6a,16,55),(8170,17,43),(16639,18,43),(57998,18,55),(61917,19,55),(0x214ef,21,51),(2222,22,43),(4436,23,43),(93732,23,51),(0xd7b94,24,34),(0x56461,24,48),(0x68836,24,49),(0x3c021,24,54),(0x847b2,24,55),(0xa4aab,26,48),(0x19103,26,49),(50338,26,55),(0x6ab55,28,49),(0x5ad38,29,49),(0x63647,29,55),(0x2e047,30,51),(4602,31,43),(0x240b6,31,51),(0x22d06,31,55),(0x7e361,32,36),(44923,32,51),(0x57542,33,34),(0xbe147,33,45),(0x20033,33,51),(0x187a6,33,52),(0x68328,33,55),(0x1e6fd4,34,36),(48090,34,40),(0x4ab5f,35,36),(21823,35,43),(0xe6494,36,50),(0x1d9442,36,53),(0x6fd7e,36,54),(0x3bb64,36,55),(1849,39,43),(0x17b3d4,40,48),(0xcbc7a,40,49),(0x8e364,40,54),(1170,42,43),(1199,43,50),(18164,43,52),(20846,43,54),(0x7ff8f,45,53),(0x1548cf,49,50),(0x83ad8,49,55),(0x4f50f,49,56),(0xd80c1,49,58),(0x41248,52,55),(0x80253,52,58),(0x1c18b,54,58),(0x4b0e6,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3911,![0,1,-1,0,1,2,-1,4,-1,-1,0,-1,-4]),(37351,![1,0,0,0,-1,0,0,0,3,3,-4,-4,0]),(1677,![40,18,-11,0,0,-18,29,-5,-6,-6,-4,10,-15]),(1779,![4,2,0,0,7,-14,5,-16,-8,-8,-17,17,40]),(171,![17,-13,12,0,-7,37,28,0,-21,-21,-10,-40,14]),(802,![18,13,-16,0,6,-10,2,-29,34,34,-28,-40,0]),(3380,![1,2,-1,0,3,-1,-1,2,-2,-4,1,4,2]),(751,![17,11,-12,0,6,35,5,-22,-8,-18,-4,-40,26]),(614,![15,9,-9,0,10,-9,6,-28,-27,40,-39,19,11])]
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
theorem conclusion : AffineWireTree.Solves t3687 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3687

namespace W113Vega13.C04.N3690
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3690
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3690.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x48af97bef6a9429570,0x1011012000110,[.raw 2 0x1d77fd7 13 0x1930012b012619070131020004]⟩,⟨2,0x267651dc9e57eec69f80,0x1011010200110,[.raw 2 0x1d77fd7 33 0x293370b2b062606a0220a1d32180a163c150a0f320e01c80a04a6170131020004]⟩,⟨2,0x3261f2c18ee86d2ca3d0,0x1011010200111,[.raw 2 0x1d77fd5 29 0x536193405331430012b6e22021d0a181815020d5a0a32006e19013102]⟩,⟨2,0x56c1c8bda2fc56d7d130,0x110012000110,[.raw 2 0x35f7fd7 10 0x1350201320130012806]⟩,⟨2,0x2faf3a34fdc07b22060,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x14d25aa365b623499610,0x1201010000111,[.raw 2 0x1f77fd5 8 0x134020131020a04]⟩,⟨2,0x49e230d9783d3083df30,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x49829761a493b5e745c0,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x578bd45ec8b1f8bf72d0,0x1110010002110,[.raw 2 0x15f7fd7 10 0x1390137013206012802]⟩,⟨2,0x39192a762338deb88e90,0x100102111100,[.raw 2 0x37df55f 28 0x41344b31052e032b3820021b021a1c1702120211020f019617013002]⟩,⟨2,0x250c55e3f54c2b0856b0,0x1010210101101,[.raw 2 0x1df775d 35 0x136020004323802f73702f73406a031192d112b012901270a1f02ca1d01b41806d217]⟩,⟨2,0x2969ba86a794c49985c0,0x110010001121,[.raw 2 0x35f7f5d 11 0x13902192f012b01291907]⟩,⟨2,0x568aef03552bd89f1000,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013602]⟩,⟨2,0x1eb8111df239b61f9e0,0x100102111101,[.raw 2 0x37df55d 10 0x132012e012806013702]⟩,⟨2,0x516ed1496b67ca683620,0x101201010011,[.raw 2 0x377ddf5 30 0x5f346431042b021f501d021b021a0218261702130212020d01cd19013602]⟩,⟨2,0x19374eba57b953c432f0,0x1101001010021,[.raw 2 0x177ddfd 27 0x13802143928360f310a2d012b0a280a22081d0619021802141e17]⟩,⟨2,0x1534ecc18b284d941440,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1370132012e022208012802]⟩,⟨2,0x187917dca37337a0ca20,0x100101011120,[.raw 2 0x37ddd5f 27 0xa380f370a3405322331052d012b0e21041f0a182d150130022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3690.length) := [(0x947aafde971c6b5cdc0,0,39),(0x77b77642bd33ae6d3350,0,41),(0x326e9d74af72a78865e0,13,13),(0x78232658b15215ba5120,13,45),(0x38d0b7ebddc48864bf40,13,55),(0x1dc6c323533e6161bee0,14,25),(0xed7902d3a790c7f2fe8,14,43),(0x3652e3cb43fb82586480,14,55),(0x69f8f1114f6003c6fda0,14,57),(0x772ae6f059056eecdc4,15,15),(0x6391810b6dc1715a3c60,15,36),(0x428095d45b248e4b4c50,15,54),(0x1a469b3e818b8aaf88c8,16,43),(0x25b1cfb0dc0f8837ee40,17,29),(0x11c593726fba89f9ae170,17,49),(0x50966665890fc5acfd1c,18,18),(0xeb542f7f30746b57e1e,18,43),(0x1d66ac89209dde31834,18,50),(0x157ba254dd74da65f3f10,18,56),(0x1ca95cf3e9e05850c7e,19,43),(0x4a9f771dddbb3443c320,20,24),(0x54e38e13b4fab5694a80,21,24),(0x440697abefff110308c0,21,54),(0xef0d43f9a90ceee1f990,21,55),(0x540b7cf6e17f87648e10,22,57),(0x5386bddf9c211005150,24,38),(0x2e5986aad2dd8e03b90,24,39),(0x87240a648dc979e5c0,24,41),(0x7fb6ad8a6fa272a17550,24,55),(0x6de24871c96a46c47c80,25,48),(0xfbd81643044186f7040,25,51),(0xee50448e2a1584f6100,26,57),(0x166f514ae71a5efd4c20,27,32),(0x629b4699833630bc6430,27,40),(0x129711e239d2614a7a30,28,40),(0xcc0691ecf018c65b420,28,49),(0x1d41e8f678fc79fc7d80,29,29),(0x1d7a21d2b178632d4740,29,31),(0x135705a1e795585596a0,29,33),(0x22cbc68fd8e452be7e0,29,38),(0x62923b6627425040a560,29,40),(0x725e83b5a59ba849e0,29,43),(0x1a1133d090c6d61520630,29,45),(0x399e7a507bf7dbffd60,29,49),(0xc09976e6014f4874ea0,30,57),(0x7b33a2116a7394e867d0,31,57),(0x31b86cced9371e19fc40,32,32),(0x34e8a879c91cca5f4c0,32,41),(0x52aff3780e5177c59f0,32,42),(0x5ddee5a9af47135442c,32,43),(0x7c1dc6ec2f1fabe3c50,32,49),(0x91a46378f7b2df34e3a0,33,34),(0x1740904fb14bcaf5d0d0,33,45),(0x8daf9f5113e7a89e3aa0,33,52),(0x126ca2cffb8d1e04509a0,33,57),(0x12225c6f5892e2fa1e0,34,39),(0x312d22a8c334df5ba210,36,38),(0x6ff129843dcc1441730,36,41),(0xe7a369d6afa1e128010,38,40),(0x2a0879b68962ee914618,38,49),(0xe34d423e4bf64105c28,38,55),(0x2a7dee50f61dfefe6358,38,57),(0xb01f5b39d4469a7b86,39,43),(0xf28075f19cafb904f20,39,57),(0x2a34655e07651db2510,40,42),(0x782786064c12729e93,41,43),(0xebfd466910ed167d570,41,54),(0x19eb16db409b7148fd2,42,43),(0x3ce992460a03fefc430,42,49),(0x1ca59b8cc33322d8af42,43,45),(0x8e1843e6c52f7395dd8,43,49),(0x497ec50a7333546c556,43,52),(0x195e9d7ef4899e75c064,43,56),(0x12e5337eeb9fc6643cc7f,50,50)]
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
theorem conclusion : AffineWireTree.Solves t3690 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3690

namespace W113Vega13.C04.N3692
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3692
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3692.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,71721,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,92440,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602013802]⟩,⟨2,0x22f21,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,89853,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013602]⟩,⟨2,10664,0x1010210101100,[.raw 2 0x1df775f 30 0x136025f346431042b021f501d021b021a0218261702130212020d01cd19]⟩,⟨2,52807,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,33058,0x1110012000110,[.raw 2 0x15f7fd7 10 0x1380136013506012802]⟩,⟨2,0x1da20,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x1cbe6,0x101201010011,[.raw 2 0x377ddf5 30 0x5f346431042b021f501d021b021a0218261702130212020d01cd19013602]⟩,⟨2,55575,0x1011010200110,[.raw 2 0x1d77fd7 33 0x293370b2b062606a0220a1d32180a163c150a0f320e01c80a04a6170131020004]⟩,⟨2,34496,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13302013102]⟩,⟨2,21573,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13801360135022208012802]⟩,⟨2,0x25fad,0x110002001111,[.raw 2 0x35fff55 23 0x13a020f39052e052d052c0a24021904180217020f1413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3692.length) := [(13916,0,0),(27625,0,1),(27610,0,2),(27610,0,3),(27660,0,4),(27779,0,5),(27803,0,6),(27904,0,7),(27886,0,8),(27798,0,9),(27877,0,10),(27824,0,11),(27872,0,12),(0x1d0ad,0,29),(0x89abf9,0,34),(0x226ecd,0,44),(0x7fa4a,0,45),(0x4dd111,0,48),(0x29e2e6,0,49),(0x2b723e,0,52),(0x1d046f,0,56),(57453,0,58),(13697,1,1),(27454,1,2),(28326,1,3),(28243,1,4),(27704,1,5),(27689,1,6),(27676,1,7),(27813,1,8),(27613,1,9),(27634,1,10),(27511,1,11),(27666,1,12),(13801,2,2),(28344,2,3),(28297,2,4),(27684,2,5),(27695,2,6),(27532,2,7),(27505,2,8),(27565,2,9),(27504,2,10),(27941,2,11),(27514,2,12),(13593,3,3),(27327,3,4),(27502,3,5),(27451,3,6),(28056,3,7),(28007,3,8),(27393,3,9),(27904,3,10),(27217,3,11),(27984,3,12),(0xf72fe,3,52),(13714,4,4),(27536,4,5),(27477,4,6),(27995,4,7),(27896,4,8),(27494,4,9),(27867,4,10),(27476,4,11),(27837,4,12),(0x1d05c6,4,34),(0xe0c1c,4,52),(0xec98e,4,55),(0x1383a4,4,58),(13884,5,5),(27721,5,6),(27940,5,7),(28017,5,8),(27709,5,9),(27984,5,10),(27479,5,11),(28074,5,12),(13839,6,6),(28065,6,7),(28119,6,8),(27659,6,9),(28015,6,10),(27404,6,11),(28239,6,12),(13633,7,7),(27121,7,8),(28327,7,9),(27442,7,10),(28739,7,11),(26792,7,12),(13559,8,8),(28325,8,9),(27437,8,10),(28434,8,11),(27029,8,12),(13892,9,9),(28203,9,10),(27110,9,11),(28101,9,12),(13777,10,10),(28231,10,11),(27262,10,12),(0x58da6,10,51),(13782,11,11),(28583,11,12),(13783,12,12),(0x4192c,15,58),(18891,18,43),(662,24,29),(0x1d495c,24,34),(0x4c83e,24,36),(0x59d21,24,55),(58426,24,56),(0x127a11,24,58),(0x3bce7,25,34),(0x3c764,26,57),(0x3b9c4,29,40),(21622,29,43),(0x8c08e,29,44),(75657,29,46),(0x4caf4,29,49),(0x26f9b,29,54),(28966,29,58),(0x8bd0b,32,34),(0x1a0208,32,36),(0x44ad2,32,49),(0x26b1a,32,58),(0x771de,34,35),(0x4bfc93,34,36),(97093,34,43),(0x2fe09,34,46),(0x12553e,34,50),(0x24bf9c,34,58),(0x2af99,35,36),(0x5f456,35,49),(0x1ceca6,35,55),(0x48e29,35,56),(34166,36,43),(0x3df1b,36,46),(80,39,43),(0x64676,40,40),(8136,40,43),(75376,40,49),(0x43739,40,52),(3289,42,43),(26757,43,45),(11514,43,48),(94349,43,52),(20327,43,54),(56437,43,55),(53784,43,58),(0x9104d,44,45),(0x2a1ef,46,51),(0x34a30,46,55),(83095,48,51),(20010,49,50),(0x1c6609,49,52),(0x56e1a,49,56),(0x142e48,49,57),(0xe6692,49,58),(38596,51,51),(0xa760e,51,53),(0x2056c,53,58),(0x92693,56,56),(0x22d55e,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1736,![0,1,4,3,9,-7,-12,28,8,8,15,6,-40]),(35932,![0,1,-2,-3,0,3,3,3,-4,-3,0,-1,-1]),(1958,![3,-8,13,-2,6,-9,-6,10,-5,-25,-4,40,11]),(412,![3,4,-7,21,13,12,17,-40,-36,24,-23,36,-37])]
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
theorem conclusion : AffineWireTree.Solves t3692 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3692

namespace W113Vega13.C04.N3693
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3693
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3693.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x351a97855db31efa7008,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x48047dd0c2e5657a0ab4,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x1abb405130921a4842748,0x1001010200110,[.raw 2 0x1f77fd7 35 0x1e3a0f391e3728363c340f310f2d032b192850231422021802165f1b0131020a020006]⟩,⟨2,0x465dedf927e3a267bc84,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0xced3b5c3f235a228708,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x2bbe62ef29c0bf951ac4,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602013802]⟩,⟨2,0x388f3374f15759146010,0x1010210101100,[.raw 2 0x1df775f 30 0x136025f346431042b021f501d021b021a0218261702130212020d01cd19]⟩,⟨2,0x9fad2318a7c8828dabf0,0x100102111100,[.raw 2 0x37df55f 28 0x4b31462e032b1e20021b021a1a1802171c120211020f019617013002]⟩,⟨2,0xa8d7ae4c4e91f63849e0,0x110021000111,[.raw 2 0x35fdfd5 10 0x12e02013a0133013106]⟩,⟨2,0x56a7c5ecf7a0a7043080,0x2100100111101,[.raw 2 0x37df55d 8 0x132020004013702]⟩,⟨2,0x9f58eface9b8487d75d8,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013602]⟩,⟨2,0x1acd50f838f056a0e5c8,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13801360135022208012802]⟩,⟨2,0xc19512b563a5433cae4,0x1101211001,[.raw 2 0x3f5dd7d 12 0x12802013801360135022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3693.length) := [(0x14fb8afeedd4193d6d850,0,16),(0x1a8816380aa666cd4f44,0,42),(0x699f062a0d6664b46ebc,3,38),(0x224ef4a374a86618e3824,13,51),(0x12d91e98434272e965700,13,52),(0xf94b96221efc989a5dec,14,49),(0x117d46b02ad925f631b0,15,15),(0x222844e32bf563491b4a0,15,36),(0xe6ae4d1774804e1fb098,15,46),(0x860944032e0df41c5b18,15,50),(0x4014129ce5f0ff7c5a7c,15,54),(0x30fa372b9979165a21a,16,43),(0x60d9d53b48518592cd8,16,51),(0xaf1f3fda06a925ab2a30,16,52),(0x25f898e03d9ad186689e4,17,49),(0xdf2d23a882a58875f10,18,43),(0xae6cedb3660f085a98a,20,43),(0x1639409cd0cd165bbc1d8,20,51),(0x2467ea95a3123bcfc19e,22,43),(0x43411a0f6f2d3f409780,23,34),(0x100bb961bff0ea8c4a0c0,23,58),(0x5ee3aa1d65e5859c6460,24,29),(0xcd85c6f15f24742a7ba10,24,34),(0x521a6d870f679a37f7a18,24,36),(0x2cdd7b229f314af8dc7d8,24,49),(0x4c81926e9457c8b670af0,24,51),(0x177e8576bf04f73531f4c,24,55),(0x128f694f3bf247a77540,24,56),(0xec77b1dd05a25bb9160c,25,48),(0x9335b2dc90e5dddf3dcc,25,55),(0x2f1808176f1c52ad1619c,26,49),(0x91cc743fc88bf119e74c,26,52),(0x120544d648033bc71a434,26,55),(0x11d97927ffb947305d70c,27,49),(0x3d80cecd90b2b1fa44cb0,28,36),(0x9ea3e3fa1a55cec0634,28,49),(0x2d6cf7b78c72651d18e0,29,31),(0x1d4a831c036c2abfd0830,29,45),(0xd116651a8f8866722924,29,49),(0x38caa78d8e89300509bc,30,51),(0xc14a12288ce4b406ab00,31,34),(0x2d76573ed990e705ef70,31,44),(0xde410ac8b26a60c323a8,31,51),(0x96ddadf7f2c8bd41bae8,31,52),(0x80c2debc324d2d96b9d8,32,36),(0x80a7e95b5133f15a07d8,32,53),(0x21d6c46d3157458ad160,33,34),(0x14ee55840cb258bc22b7c,33,49),(0x1acb6044e62c05f07a9ac,33,52),(0x5d1becf764cbb729b7ac,33,54),(0xf4510c2784fc98051fc,34,38),(0x15a2cf7db54c4546de2,34,43),(0x3beb102c22c197dbbcc4,36,38),(0x15bcecb2c3dc13fee118,36,42),(0xb5c853f1ce53a8135cc0,36,43),(0x158eb1a8e1a35aaebe5a,38,49),(0x21c92cfde5325776823,39,43),(0x20c5e09195188f3b656,39,51),(0x8d7860caf41bc657564a,40,40),(0xbb7fad64a14b03a49312,40,55),(0x2f690b2c255febbea42,40,58),(0x1891bb6b0a8afb8fa014,41,51),(0x3656564eeb7142be096,43,43),(0x645d3956fa6dda381fa5,43,49),(0x70a32b2784cef2dd0575,43,52),(0x1df16ef697052574d65b,43,54),(0x4a2dbf34ae18c1bd52c9,43,55),(0x34f24dbd6d694d13a2fd,43,58),(0x5e23e4c10111b8bf8612,45,51),(0xc3824eefb8f8ff0e16,46,46),(0x3d1b54ba29afb557b5f84,49,52),(0x17e47e2ac4be646b8fbf4,50,52),(0x13c00195cc96558e3a320,52,52),(0x1de1b7da4f34b547c02d0,52,56),(0x1b3e429a51f2b4e865ab4,53,53),(0x234adef3f241909631876,55,55),(0x21f52cddf829fbcd3771e,55,58),(0x1131245f2f9aa60d5d0e6,56,56),(0x15681beb977539714a448,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3693 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3693

namespace W113Vega13.C04.N3694
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3694
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3694.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x45ed18f15f99ad279f28,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x4d1035947f00870f0d4c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x5dacbe4bac06c2d17a48,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x20513f3155678b752b8,0x211011000010,[.raw 2 0x3d75ff7 8 0x12d020132020004]⟩,⟨2,0x1a720773462ac61df5cc,0x100102111100,[.raw 2 0x37df55f 28 0x41344b31052e032b3820021b021a1c1702120211020f019617013002]⟩,⟨2,0x1920207c34b005d77610,0x10210101100,[.raw 2 0x3df775f 25 0x1380223372334032b6e240621161d0e1806132c12160d7d15]⟩,⟨2,0xca07048349a314c85848,0x10120101100,[.raw 2 0x3ddf75f 28 0x1380269346931042b041f021a02190218281702130211580d01dc17]⟩,⟨2,0x6a1f86f4cd929ad45e54,0x1101021010011,[.raw 2 0x177ddf5 28 0x69346931042b041f021a02190218281702130211580d01dc17013802]⟩,⟨2,0x42be2c915c92ea5c5ccc,0x1011010200110,[.raw 2 0x1d77fd7 33 0x293370b2b062606a0220a1d32180a163c150a0f320e01c80a04a6170131020004]⟩,⟨2,0x249ab8afe88e16246558,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13302013102]⟩,⟨2,0xfcc6b6a715d251908fc,0x1011012000111,[.raw 2 0x1d77fd5 21 0x3730012b02210a200c1802150c0e32003c11013102]⟩,⟨2,0x9a04b09be278286f478,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x3f115f54ed68e5fd814,0x10210101101,[.raw 2 0x3df775d 37 0x13802000402e837018c3401dc3201c3310a2b01aa240a1f7a1d42180a134e122c0d039f19]⟩,⟨2,0x3b9ea2c9882bb5fbce58,0x110012000110,[.raw 2 0x35f7fd7 8 0x13502012f020004]⟩,⟨2,0xc8ea510c4ed1e45de60,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x4841a04e595dced641bc,0x1110012000110,[.raw 2 0x15f7fd7 10 0x1370132012e06012802]⟩,⟨2,0x3364183b6a07060d75c,0x10110201101,[.raw 2 0x3dd7f5d 29 0x13802000414372d32052f192d012b3223081d081902130812020d3217]⟩,⟨2,0x2a7b4f5a890332d878dc,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1370132012e022208012802]⟩,⟨2,0x337db5ceb23e0640444,0x1101201010010,[.raw 2 0x177ddf7 37 0x2e837018c3401dc3201c3310a2b01aa240a1f7a1d42180a134e122c0d039f190138020004]⟩,⟨2,0x17d2a91589323e249198,0x1011010001121,[.raw 2 0x1d77f5d 11 0x133021931012b01291907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3694.length) := [(0x2effe842bdef93c09140,0,39),(0xe4f1873606efc0575058,3,26),(0x67f14fbc698b5c65ec24,3,38),(0x6e8d1135f8696181dbd8,13,13),(0x490ffb8185fc225bcc30,13,33),(0x1f8e38658a815b6975398,13,35),(0x5854683afeb472a4054,13,43),(0xe3963efe91997a45bac0,13,46),(0x1583d41402d46a71d28b4,13,51),(0x152ad5e6ff037a6ee9c04,13,53),(0xa288f34f37ab2a2668,14,43),(0x4fb162a21ce4f0cb4ca4,14,49),(0x2899790b7d7eecea1e40,15,36),(0x5ff80b68010e933d9744,15,51),(0x5a924537a75e81e5fce0,15,52),(0x9979c20d755fb77238e,16,43),(0x8b46326dc0e56da3d18c,17,49),(0x1725c114a5ad25780a9bc,18,40),(0x17498133c0fbc0138782,18,43),(0x39b2a8c30a75e976310,20,51),(0x2991c36803dbd3a92768,21,49),(0x35d25c153065acbd44e70,22,36),(0x14bfe06e015991d7fd1b0,22,51),(0x2d87c37dfe64e8c926dc0,23,34),(0xd322d11ec783349204b8,23,35),(0x66b9bb637d3641f2f768,23,48),(0x6f73f5fccc304fd9fb8,23,55),(0x32868d79d24c9ebbc4f98,24,34),(0x1a959cb7b994035c5bb60,24,48),(0x128f4eb3ad3649a0ef65c,24,55),(0x13b445a732e9ca068560,26,26),(0x8be3a1a486e2c43c9a4,26,43),(0x822faf4c15f0b5f6a680,26,49),(0x48142d8454d9d39d9b20,26,52),(0x103293b4aac7f12bc86bc,27,56),(0x228007848b73f18948a,28,43),(0x33d2c126a24716b878194,28,49),(0x1945c858f6705a16cd9e0,28,52),(0x8dfa4bdea13e98525758,29,29),(0x1879e71287e9dd2a2620,29,33),(0xd62608cac86a962ddaf4,29,49),(0x12cfb08347a4d56e8a278,29,51),(0x24d9179cced64582c61dc,29,56),(0xfa9e72520991d52386a,30,43),(0x9d13e647812fabc89c50,30,51),(0x28373df781987e87e088,31,34),(0x596774a28fc0ed2f0df8,31,51),(0x9ef14ff82ade49978878,31,56),(0x2eea75262b3a8eaf09968,32,36),(0x464fa3eacdda371dcc8,32,43),(0x101a56a21f981dee20080,32,52),(0x1d6d5baf4467f332df40,33,34),(0x4088259c813a826529e4,33,51),(0x23ae200c90ca6a6c7442,35,43),(0x763a23e55f3805c1994a4,36,50),(0xa1f7308176931cd8af24,36,54),(0xb59184117dbc338d82,38,43),(0x1cc0546fb19c06d100fc,38,49),(0x1cd07b90f4b4fec786a,39,43),(0x92a473fe71a6c1e7fd0,40,40),(0x301a6ea4225627a98c1f8,40,48),(0x1cef19ecd02dd04f19d,42,43),(0x1088a12a1ae742b1d697,43,52),(0xc5258b64a299a1a7fd56,44,52),(0x13770b38ae533fba419a,46,52),(0x15e55e2af9ca90c2c1642,47,48),(0x41d713474252f8bd9ca4,49,52),(0x317bef291dd8b025641ea,50,50),(0x1375573b85dc022c84c5a,52,52),(0x2860332788739e32ada2,52,56),(0x32f4cccbf0cbedaa1ddc,53,53),(0x5006f14202b892996e4ee,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3694 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3694

namespace W113Vega13.C04.N3696
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3696
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3696.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1f3f719cab7081751e1d4,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x7548daf04cb80eaf30ec,0x111021000011,[.raw 2 0x357dff5 13 0x12c021936012b012632241909]⟩,⟨2,0x364126e686c88e0139c02,0x1011012000011,[.raw 2 0x1d77ff5 28 0x1300241344b31052e032b3820021b021a1c1702120211020f019617]⟩,⟨2,0x1beee388caafa10cff0e8,0x1011011000021,[.raw 2 0x1d75ffd 33 0x1300223360f351e34018731082b1e22061f1e1d121c101a06181810180f01a51b]⟩,⟨2,0xbb3cf5e07a840eda6480,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x2bd2fc7f4aa075403a618,0x100102111100,[.raw 2 0x37df55f 28 0x41344b31052e032b3820021b021a1c1702120211020f019617013002]⟩,⟨2,0x58041aed097ba101683c2,0x1001010200111,[.raw 2 0x1f77fd5 13 0x1936012b012a19070131020a04]⟩,⟨2,0x1c0e947d89177704b798c,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1930012b01263222190901350131012e06]⟩,⟨2,0xb3dd949d315653675e78,0x1001020111001,[.raw 2 0x1f7f57d 25 0x1360201962e02ac2d112b05291126078424321f3c1b05d511]⟩,⟨2,0x17d37439cd408be2a5b94,0x1001010121001,[.raw 2 0x1f7777d 23 0x136020d2b0129072602ac240a213c203c1d3c0d02c511]⟩,⟨2,0x2ce631fa9289a74d39e9a,0x1000120111100,[.raw 2 0x1fdf55f 13 0x1936012b012632241909012c02]⟩,⟨2,0xc2705b286e5e846aa222,0x1101010000121,[.raw 2 0x1777fdd 27 0x134020f36053514310f30052d012b14240420021d02141e0a0f17]⟩,⟨2,0xf0047111c260e7811820,0x1101011000021,[.raw 2 0x1775ffd 29 0x13401310130060f3605350531052d012b14240420021d02141e0a0f15]⟩,⟨2,0x1117f079721f76d77bb8e,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1350132012d06012e02]⟩,⟨2,0x11c37de89f580553ad292,0x1001010211001,[.raw 2 0x1f77d7d 21 0x1360232313230032b032a32221e200a1d0a106411]⟩,⟨2,0xdaa8bd3b6152f658828a,0x110101020110,[.raw 2 0x35ddfd7 23 0xd2b0129072602ac240a213c203c1d3c0d02c511013602]⟩,⟨2,0x1e2eb05aed1d9f3c5248e,0x110101200110,[.raw 2 0x35ddfd7 21 0x32313230032b032a32221e200a1d0a106411013602]⟩,⟨2,0x1d08b85fa2cf5c6f6097a,0x100101211001,[.raw 2 0x37ddd7d 17 0x1350131012e061930012b012632221909]⟩,⟨2,0x65f70767a43372ee708,0x10101111020,[.raw 2 0x3ddd57f 27 0xf36053514310f30052d012b14240420021d02141e0a0f17013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3696.length) := [(0x206dc72629bbe18adae4,10,41),(0x20cb944bb1a07b41284e4,13,13),(0x11db5acec4c534c601374,13,16),(0x4f89a361c31ea45cc2d8,13,43),(0x48b98363292d81b308970,13,51),(0x251b6f11cc43c2a927014,15,15),(0x196e85c56114b544815f0,15,16),(0xba689dcb903c7112def8,15,20),(0x8ba5d7edd11d72b67530,15,43),(0x2cad8fee34d9b25ecb47c,16,24),(0x1fa0c89af9f700620626c,16,33),(0xbd4ccb6cfd4a31a63e96,16,43),(0x27a59521ca9f13d9796c8,16,51),(0xcc96de2304710e20c8c36,16,54),(0x7f45a344c197af6a9fbc,17,43),(0x5e4f0f9ffa9d2f89ff264,17,49),(0x8d0c2be239c41c3523fe,17,50),(0x720ed8d9e996a720cedf8,17,53),(0x83f5f84db6ca3ee83c9ac,18,50),(0xd9395923d23e33515b49e,18,52),(0xa5d204ce863a734a3668,19,43),(0x6461dca492da318d47c4,20,43),(0x6fd94d82beab6f0b811c,21,43),(0x6856044f6b9df3a571638,21,45),(0xad0d080122b831149e8c,22,24),(0x1cd565f2d95e4eafdfe794,22,36),(0x2f3545f283f3923ff866,22,43),(0xa9d6b6e728d3af8d9c6a,22,49),(0x375815305549111cbcc,23,34),(0x76ea37742693cd666e280,23,53),(0x18e4f61b09b0b6b8e2738,24,24),(0x121d706843259b028bf638,24,34),(0x20ecde1fbafc88d43f8,24,42),(0x13050b025ef7df1f2ce0,25,29),(0x174049b89ee8e01aaf434,25,51),(0xe49eacc363534fc3857e2,25,53),(0x7a39c0b18ed69744e27c2,26,45),(0x74ea07ab3055e0419f9c0,26,53),(0x159195e4aafea24ff0214,27,34),(0x2f8142bf1ba7eec620154,27,36),(0x942a6bc87a7fdf95aafc0,28,36),(0x4aaa3a6bfdf1292f294b8,28,49),(0x1611e811cd05a61adec6,29,41),(0xb145f4ad39855f3651f48,29,49),(0x1a7f9cd64573b84f988a,29,52),(0x9ef0513614bdc44006a2,30,48),(0x4e8507d18d6318b71c76,31,48),(0x76dbbee5b2fe471fe202c,31,52),(0x6edad4b0631690f2b3b5c,31,53),(0x704e5284f2152daa74804,32,32),(0x7ff2fdc208a7a178662e,32,39),(0x7d2f5a341d6e3654ca20,32,48),(0x1b95845c3e2e914418c8b4,33,36),(0x4ac40bcdf08643260310,33,43),(0x93be481f5117b7e2e1ebc,33,45),(0x208f70d5fc894ec12f378,34,38),(0x858478f068ddcf36f87e,34,42),(0x3c58cf5c62b4a4f53db2c,36,38),(0x6ee46b4aa1880666c568,36,41),(0x27f0957f412d9352074dc,36,42),(0x4f8e19bd81ae60be43,38,43),(0x141d894d7ea248548520d,38,45),(0x213df57787dd83224d5b3,38,48),(0x26809422cc96ce314e947,38,49),(0x26767abc80faef8862f17,38,53),(0x139af8ffd12064485207c,39,45),(0x13a62846fee699096fa35,41,48),(0x1d8e9350cfc71aa3fd6d,41,51),(0x117bbce4e4c2244c9a579,41,53),(0x45842eef75fa0bcfb454,41,54),(0x121fcb779cb09a3443f72,42,45),(0x1f3d9a7a47445a1336a,43,43),(0xb216c713e8471d9dda00,43,47)]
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
theorem conclusion : AffineWireTree.Solves t3696 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3696

namespace W113Vega13.C04.N3697
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3697
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3697.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1b274,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x1de7a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x241f9,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x1a6a7,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,81817,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1935012b01261907012c02]⟩,⟨2,0x33df8,0x110201000110,[.raw 2 0x35fdfd7 8 0x136020135020704]⟩,⟨2,846,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13302013102]⟩,⟨2,26702,0x1011010200111,[.raw 2 0x1d77fd5 29 0x1935193405331930192e012b6e22021d0a181815020f5a0a6e19013102]⟩,⟨2,76263,0x1011012000111,[.raw 2 0x1d77fd5 23 0x19353730192e012b02210a200c1802150c0e3c13013102]⟩,⟨2,42938,0x1211010000111,[.raw 2 0x1d77fd5 8 0x134020a04013102]⟩,⟨2,16182,0x100102111100,[.raw 2 0x37df55f 28 0x41344b31052e032b3820021b021a1c1702120211020f019617013002]⟩,⟨2,12796,0x1001100111200,[.raw 2 0x1f5f57f 11 0x1935012b01261907012e02]⟩,⟨2,33059,0x1001210111001,[.raw 2 0x1f7757d 8 0x135020704013602]⟩,⟨2,7055,0x100100111120,[.raw 2 0x37df55f 33 0x4b352d3401dc31232d0c2b5022101f261d141c261a02181610320f02891b013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3697.length) := [(7338,0,0),(15605,0,1),(16172,0,2),(15376,0,3),(15112,0,4),(15071,0,5),(14998,0,6),(15626,0,7),(15401,0,8),(15332,0,9),(14752,0,10),(16024,0,11),(16099,0,12),(7633,1,1),(15829,1,2),(15111,1,3),(15753,1,4),(15050,1,5),(15253,1,6),(15399,1,7),(15040,1,8),(15237,1,9),(14751,1,10),(15391,1,11),(15768,1,12),(7681,2,2),(15034,2,3),(16032,2,4),(15221,2,5),(15155,2,6),(14924,2,7),(15125,2,8),(15355,2,9),(15686,2,10),(14922,2,11),(14577,2,12),(7774,3,3),(15338,3,4),(15535,3,5),(15345,3,6),(15556,3,7),(15717,3,8),(15687,3,9),(15616,3,10),(15714,3,11),(15329,3,12),(7417,4,4),(15377,4,5),(15319,4,6),(15490,4,7),(15470,4,8),(15436,4,9),(15128,4,10),(15336,4,11),(15217,4,12),(0x26f900,4,36),(0x463e61,4,45),(0x197e25,4,48),(0x1190e2,4,51),(7652,5,5),(14969,5,6),(15664,5,7),(15777,5,8),(15712,5,9),(15300,5,10),(16246,5,11),(15710,5,12),(7053,6,6),(15667,6,7),(16326,6,8),(16268,6,9),(15460,6,10),(16972,6,11),(15003,6,12),(0x26f68a,6,51),(7663,7,7),(15540,7,8),(15477,7,9),(15978,7,10),(15212,7,11),(15095,7,12),(7509,8,8),(15016,8,9),(15449,8,10),(14942,8,11),(16321,8,12),(7454,9,9),(15391,9,10),(14924,9,11),(16220,9,12),(7304,10,10),(16090,10,11),(16715,10,12),(0x4b8f12,10,35),(0x6e7d99,10,36),(6890,11,11),(15253,11,12),(0x2d5602,11,49),(6565,12,12),(0x193de7,12,34),(0x191d8,12,43),(0x65ff7,13,46),(0x647a3,13,49),(0x205ee,13,51),(20799,14,43),(0x3fa64,14,49),(0xd2b42,15,35),(0x74737,15,36),(0x1f0c6,15,46),(836,15,49),(0x78c6c,15,51),(0x33f75,15,52),(17401,16,43),(0x23d81,17,51),(13407,18,43),(0x2b32f,18,53),(0x3845f,19,49),(0x55415,23,53),(0x1d619b,24,34),(0xaa082,24,36),(0x85436,25,53),(21358,26,51),(0x96cac,26,53),(0x1ee54,26,54),(0x28c8c,27,51),(0x4b6f5,29,36),(58738,29,46),(8682,30,43),(736,31,43),(0x31c1f,31,51),(0xcae9b,32,35),(0x1d841b,32,36),(1524,32,43),(0x13d9af,32,49),(0x2d584,32,51),(0x24718,32,52),(0x87c27,32,53),(0x8a0ce,33,34),(0x359c7,33,36),(5324,33,43),(36973,33,51),(0x253ef,33,53),(0x35b004,34,46),(0x151362,34,49),(0x79364,34,52),(0x22d02,35,43),(0x3e56dd,35,48),(0x5e113,35,53),(0x148129,36,40),(0x215f1f,36,46),(7925,38,51),(183,39,43),(0x1ab0af,40,45),(1454,43,43),(63734,43,49),(45931,43,54),(0xb36f0,45,46),(0x25090,45,48),(0x7c0a9,46,51),(0x7dee3,46,52),(0x196f61,46,53),(0x5d907,48,48),(0x21a178,50,53),(0x5baaf,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(26146,![0,2,-2,0,4,-1,-1,-2,-2,-2,2,2,2]),(712,![1,-23,16,0,-40,12,12,18,16,16,-24,-15,-19]),(1380,![23,14,-15,-1,2,13,15,-14,0,0,30,-32,-40]),(817,![1,-5,6,7,2,12,40,0,-26,-26,-9,-33,35])]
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
theorem conclusion : AffineWireTree.Solves t3697 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3697

namespace W113Vega13.C04.N3701
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3701
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3701.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x37dbed6f5b11339a8f002,0x1120010000111,[.raw 2 0x17f7fd5 8 0x137020134020904]⟩,⟨2,0x64621579db7ca01e6a312,0x1110010000121,[.raw 2 0x15f7fdd 31 0x1370205340533193105300a2f0a2d012b05280a22061d041a041704141e1b]⟩,⟨2,0xe1598eddcbd7596a1bbc,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x3f3d00281189ad58c7a02,0x111021000011,[.raw 2 0x357dff5 19 0x12c02283714341431012b10180a17020f2d0f]⟩,⟨2,0x2bce41195e60f34047e72,0x110012000110,[.raw 2 0x35f7fd7 27 0x1360205372835323405335030022b021d12180417021528126417]⟩,⟨2,0x1ea5be6a5f3aed3c601b6,0x1110010200110,[.raw 2 0x15f7fd7 39 0x6b93702c5340293324b31193002932d102b062701e12503c22303c2223c19461806b91b012802]⟩,⟨2,0x26cb604934b2ec7f1c428,0x1000120111100,[.raw 2 0x1fdf55f 19 0x283714341431012b10180a17020f2d0f012c02]⟩,⟨2,0x16ce846c1cd6c7a8afd0a,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x200f911e34b41b13c7b46,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1930012b01263222190901350131013006]⟩,⟨2,0x9ce315e4ecdaa49efb60,0x1101211001,[.raw 2 0x3f5dd7d 39 0x1280206b93702c5340293324b31193002932d102b062701e12503c22303c2223c19461806b91b]⟩,⟨2,0x1cb233023104ced107984,0x100101211001,[.raw 2 0x37ddd7d 17 0x13501310130061930012b012632221909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3701.length) := [(0x240f46acd76b9f3f59bb2,0,39),(0x1c7088b60412a8bc595dc,13,29),(0x122d0237479c725b2786e,13,43),(0x58e0e0ee2b5db72ce35a6,14,45),(0x6889ea4312dc6a5e74126,14,49),(0x794dac4273e55abc63e2,15,43),(0x8e48902ef02aee4ed6c16,15,51),(0x74a193ccefa38f7c7754a,15,52),(0x108b35375cdaed1b6da54,16,24),(0x25752a43b775302319914,16,26),(0x219da598c38d1aaaa0740,16,40),(0x70a29ae38abb45619eee,16,43),(0x62aeb3e9b17abe32c84c,17,43),(0x496c73bb464c64ca1ce66,17,45),(0x728b75ee8170f9b668e2,17,49),(0x912648bfc58e9398453b8,18,18),(0x55346cae3548e97fb5c0,18,43),(0x1b592bb8e02e32db51a5c,18,49),(0x2cd15ddfa39c29b4d506,19,43),(0x22efe996b9c9e008270e8,20,24),(0xf746d32e5115262c6740,20,46),(0x20ca073483e8e32c05c38,20,52),(0xa90fa31d9cc5691ab450,20,53),(0x1c93b3b5377c84a4434e,21,49),(0x1955cc0e138256136ad40,22,24),(0xd69db20912d924a4516dc,22,45),(0x4c635b5b91c1f65c2b70c,23,24),(0xcc45a75933c4c18712f62,23,48),(0x46d2e17011808fbc79970,24,24),(0xb218550d12599d4d1c10,24,25),(0x6dbe4b7603013ae76166,24,41),(0xa9ccb386fb43928a107a,24,43),(0x65d0bf6488815c1d33148,24,52),(0x10645d71475c8c48b02fc8,25,48),(0x278c3102c0e667219b6c4,26,26),(0x3c040f046f3a12b8f0f24,26,29),(0x29781e3917c6bb7574934,26,34),(0xa7321bb2f3612f889470,26,36),(0x85e1099baa3a96ddeec,26,43),(0x1ec38499925592d80273a,26,51),(0x1009ffb48700b7441c664a,26,52),(0x69d585f3edc4a1a73e512,26,55),(0x65cd827caef798138226,27,43),(0x6b867627882aafb626202,27,52),(0x269289dccdbb9f2c697c,28,28),(0xfa7735ffabd635bda5c2c,28,45),(0x55fac4d4cb7082f7b0eb4,28,49),(0x3c5c0aea7927554eec2a8,28,53),(0x1432724fcf56e6e130e70,29,30),(0x1681c1e84e25b2264eed8,29,31),(0x3173df303ae8b76af22c,29,33),(0x259167a16a629a0d6b1c,29,41),(0x5cd0a525a0b0ddf7f12,29,43),(0x52533a53c7134d88059e,29,44),(0x3345f9962276613a54dca,29,45),(0x9fa7c18288017c3a559c6,29,49),(0x8351320c2f2478ca4ebde,30,52),(0x7f1471f9b8333c1a0a348,31,51),(0x6560c9d856d9bd18a8c82,31,52),(0x3ceccedf46d2e39452a58,31,55),(0x6426a619e650ca7362c40,32,53),(0x38aaa5be1a13829935ff8,33,34),(0x337002416a3a0ffebca40,33,45),(0x735b75cfafcd890fad8c,34,38),(0xa4644ce00befea78a0a2,34,41),(0x231fb4156cbdb3f3262ea,36,38),(0x1768ff4c238d0165c0688,36,41),(0x1e94010bb9f63bed311df,38,45),(0xe273a653b2eebcb72e48,38,52),(0x1bcf1c58ae81212aa0a7,38,55),(0x217d78dac03d12ab2d65,39,43),(0xe26ccf5e67a9960873f,39,53),(0xa2520d51faf998b698ca,39,55),(0x7c7cd33691d8fd367de,40,42),(0xf030be9ab16d8685023f,41,51),(0x1ac2d83d7a87060ffc995,41,52),(0xeb82d3b6af80f6daa1b8,41,53),(0x1060be6c5fe09069899ce,41,55),(0x11da0b9f83715468e0af4,42,45),(0x4814b3548d86a8261b4d,42,53),(0x8e6ece6a54d006c0e93,43,53)]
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
theorem conclusion : AffineWireTree.Solves t3701 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3701

namespace W113Vega13.C04.N3703
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3703
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3703.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2df01,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x40ca1,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,67814,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,4260,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,14309,0x1011012000111,[.raw 2 0x1d77fd5 25 0x53814354b30012b052802210a20021a0a180e0e3c15013102]⟩,⟨2,0x1acf1,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013702]⟩,⟨2,46678,0x1010110201100,[.raw 2 0x1dd7f5f 29 0x13801330131062d352d2d022b50230e1d041c121902131012020d5a15]⟩,⟨2,79506,0x1102111000,[.raw 2 0x3f5f57f 8 0x13702012e020c04]⟩,⟨2,15746,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x27ed8,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013702]⟩,⟨2,13651,0x101001210011,[.raw 2 0x377ddf5 29 0x2d352d2d022b50230e1d041c121902131012020d5a1501380133013106]⟩,⟨2,31143,0x101001211011,[.raw 2 0x377dd75 27 0xf332831142c012b1e23061d021c081a02160812020d2817013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3703.length) := [(1935,0,0),(4225,0,1),(5177,0,2),(3501,0,3),(3517,0,4),(3982,0,5),(4641,0,6),(5276,0,7),(5142,0,8),(5051,0,9),(5261,0,10),(3996,0,11),(2975,0,12),(0x50a1d3,0,34),(1159,1,1),(6328,1,2),(3848,1,3),(3324,1,4),(4890,1,5),(4867,1,6),(5081,1,7),(4801,1,8),(4498,1,9),(4568,1,10),(3907,1,11),(4444,1,12),(1360,2,2),(4704,2,3),(5864,2,4),(4124,2,5),(4223,2,6),(3899,2,7),(4312,2,8),(4593,2,9),(4276,2,10),(4225,2,11),(4368,2,12),(2730,3,3),(4604,3,4),(4746,3,5),(4489,3,6),(4599,3,7),(4232,3,8),(4157,3,9),(4108,3,10),(5559,3,11),(6040,3,12),(0xc6bd4,3,24),(0x833d8,3,50),(0x302c79,3,52),(0x83c0f1,3,53),(0x206603,3,56),(1674,4,4),(4435,4,5),(4948,4,6),(5111,4,7),(4893,4,8),(4686,4,9),(4716,4,10),(4313,4,11),(4076,4,12),(1620,5,5),(4232,5,6),(5353,5,7),(4865,5,8),(4992,5,9),(5296,5,10),(6275,5,11),(3166,5,12),(1871,6,6),(4630,6,7),(4466,6,8),(4593,6,9),(4747,6,10),(5762,6,11),(4409,6,12),(1620,7,7),(4392,7,8),(4465,7,9),(3815,7,10),(3176,7,11),(5405,7,12),(1956,8,8),(3857,8,9),(4327,8,10),(4982,8,11),(5544,8,12),(1869,9,9),(4354,9,10),(4917,9,11),(5649,9,12),(2062,10,10),(3459,10,11),(5320,10,12),(113,11,11),(5591,11,12),(929,12,12),(0xab327,12,36),(0x522e7,12,53),(0x5ffc9,13,34),(0x184a25,13,36),(9529,13,48),(0xb7003,13,51),(4586,15,43),(0x1a185,15,51),(25104,16,43),(20937,18,43),(0x269f1,18,52),(0xb7058,18,53),(60507,23,52),(0x25707b,24,34),(0xa05e6,24,36),(7749,24,43),(68978,24,45),(0xa5abb,24,48),(0xa17b2,24,49),(0x97681,26,48),(0x32faf,27,51),(392,28,43),(0x8642f,29,45),(0xc6398,29,49),(0x29786,29,51),(0xcd093,29,53),(0x3c305,29,54),(49,31,43),(0x823ad,31,51),(0x640c4,32,36),(6578,32,43),(0x2e6b8,32,49),(0x93bcb,33,34),(59734,33,49),(5796,34,43),(0x18c098,34,51),(0x32cf23,34,52),(0x1e6d82,34,53),(0x2f119,35,36),(0x254145,36,46),(0xbb3d0,36,50),(0x186c21,36,52),(0x48fe6a,36,53),(1644,39,43),(9966,41,51),(2092,42,43),(65305,43,53),(33122,43,56),(0x54212,44,52),(0x392f2,45,45),(0x1fd9f,45,51),(0x136b6a,45,52),(0x36fa05,45,53),(0xec514,45,54),(0x179fe2,48,52),(0x207be,49,52),(0x5930a,49,56),(0x11263b,50,53),(0x162274,51,54),(0x5b3d8,52,55),(0xac8b7,52,56),(0x1a8495,53,56),(0xdc930,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(594,![28,38,-29,6,31,13,6,-3,-40,-38,-12,12,32]),(571,![11,20,-17,-12,5,-23,-10,23,2,1,22,33,-40]),(37375,![1,-3,4,-1,-1,1,-1,1,-2,-3,2,4,1]),(1882,![33,12,-15,-40,1,-8,-4,11,5,4,21,0,-33]),(1602,![5,15,-19,13,2,2,21,-14,6,6,-7,-40,-8]),(773,![40,-8,15,15,9,17,-10,-23,-4,-4,-12,5,-7]),(32312,![3,4,-3,-1,4,1,-2,-3,-2,-1,-1,0,4]),(54,![30,40,-35,-11,35,11,-16,-29,-15,-9,-13,-3,38]),(19,![3,-29,25,-11,-14,33,16,-1,-12,-22,-13,-33,40]),(364,![8,-4,11,-10,-4,-12,3,7,-11,-14,1,40,16])]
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
theorem conclusion : AffineWireTree.Solves t3703 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3703

namespace W113Vega13.C04.N3705
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3705
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3705.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2c763,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,42531,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x2e5ab,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1320130012e06013702]⟩,⟨2,0x48eb1,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,67544,0x1011010200111,[.raw 2 0x1d77fd5 27 0x5331930012b6e22021d0a180e15020f0a0e280a32005517013102]⟩,⟨2,889,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x25d52,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13902013702]⟩,⟨2,63420,0x1011012000111,[.raw 2 0x1d77fd5 21 0x19341e30012b02210c180215160e32003c11013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3705.length) := [(27985,0,0),(55839,0,1),(55664,0,2),(55742,0,3),(55907,0,4),(55944,0,5),(55941,0,6),(56015,0,7),(55923,0,8),(55953,0,9),(55976,0,10),(55977,0,11),(55968,0,12),(0x1c828d,0,36),(0x4c2b0d,0,48),(0x9e59e,0,52),(0x727b0b,0,57),(27806,1,1),(56104,1,2),(56464,1,3),(55826,1,4),(55784,1,5),(55830,1,6),(55591,1,7),(55811,1,8),(55803,1,9),(55677,1,10),(55794,1,11),(55882,1,12),(28405,2,2),(56122,2,3),(55671,2,4),(55636,2,5),(55630,2,6),(55668,2,7),(55713,2,8),(55677,2,9),(55663,2,10),(55570,2,11),(55389,2,12),(0x5c89e1,2,36),(27888,3,3),(55809,3,4),(55776,3,5),(55818,3,6),(55588,3,7),(55755,3,8),(55725,3,9),(55693,3,10),(55812,3,11),(56043,3,12),(0x8be3d,3,29),(27954,4,4),(55961,4,5),(55956,4,6),(55922,4,7),(55969,4,8),(55923,4,9),(55957,4,10),(55956,4,11),(55939,4,12),(27974,5,5),(55942,5,6),(56011,5,7),(55950,5,8),(55943,5,9),(55987,5,10),(55952,5,11),(55950,5,12),(27969,6,6),(55934,6,7),(55910,6,8),(55943,6,9),(55941,6,10),(55958,6,11),(56021,6,12),(28177,7,7),(56004,7,8),(56070,7,9),(56194,7,10),(55917,7,11),(55643,7,12),(27978,8,8),(55917,8,9),(55971,8,10),(55973,8,11),(55878,8,12),(27984,9,9),(55983,9,10),(55955,9,11),(55928,9,12),(28039,10,10),(55947,10,11),(55737,10,12),(0x3cc833,10,45),(0x1c32c,10,49),(0x3ab4d3,10,57),(28006,11,11),(56008,11,12),(28253,12,12),(0x67e93,12,36),(0x1876f,12,43),(0x6c941f,12,53),(0x82d27,13,34),(0xa649c,13,36),(703,13,43),(0xd800d,13,48),(42052,14,43),(0x125dbf,15,36),(19788,15,43),(0x52585,15,57),(34379,16,43),(5279,18,50),(42765,21,36),(11764,21,43),(0x21bc5,23,29),(23917,23,51),(0x346e26,24,34),(0xa563e,24,36),(0x4f69b,24,45),(0x20f4d1,24,48),(68330,24,50),(0x1013e2,24,51),(86525,24,52),(0x5a733,24,57),(0x2085b,25,52),(0x93d4c,29,34),(0x8ef0b,29,36),(71059,29,40),(9725,29,43),(0xa8990,29,45),(20923,29,48),(72675,29,51),(85046,29,52),(0xbee22,29,53),(0x4103d,29,56),(56395,33,36),(0x2413f,34,43),(0x313959,34,44),(0x4d761,34,46),(0xc87e03,34,48),(0x4f87d8,34,52),(0x9a9121,34,53),(0x27b1c1,34,57),(2581,35,43),(28270,36,43),(0x104ae3,36,51),(0x37456,36,52),(0x30a6bd,36,53),(0xabbca,40,51),(0x483e2,40,52),(1285,41,43),(27830,42,52),(93667,43,48),(34006,43,57),(0x5fa5f,45,46),(0x287b53,45,53),(0x5d58d,45,54),(0x6f07e,46,48),(0xcc726,46,52),(0x5618d0,48,48),(0x1982c6,48,52),(0x2d92fd,48,57),(6126,49,50),(0x181cbe,49,51),(0x5dd01,50,55),(71211,50,56),(0x15bce7,51,53),(0x30117d,51,54),(0x108cb8,51,56),(0x10f38c,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(71754,![0,1,-1,-1,4,-1,-1,1,-1,-1,0,0,0]),(515,![2,10,-11,-7,40,-9,-13,10,-15,-15,2,-4,2]),(1497,![2,-14,14,-21,0,3,-4,33,6,5,20,-4,-40])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3705 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3705

namespace W113Vega13.C04.N3706
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3706
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3706.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x791e299,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x12d8d431,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x6655d33,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x4bb58f8,0x1101210000,[.raw 2 0x3f5ddff 16 0x139020133013201310130012e02220c]⟩,⟨2,0x5e50ac7,0x1112010001111,[.raw 2 0x15f7f55 10 0x1330132012c06013902]⟩,⟨2,0x976c0a,0x1102111000,[.raw 2 0x3f5f57f 10 0x1370201320130012e06]⟩,⟨2,0x1e1b1d,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xa696557,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1320130012e06013702]⟩,⟨2,0x2779f2b,0x1011012000111,[.raw 2 0x1d77fd5 21 0x19341e30012b02210c180215160e32003c11013102]⟩,⟨2,0x293c69b,0x101001011021,[.raw 2 0x377dd7d 15 0x138021930012b012632243222190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3706.length) := [(68136,0,0),(0x21ab6,0,1),(0x216d2,0,2),(0x21616,0,3),(0x21840,0,4),(0x214d9,0,5),(0x2163a,0,6),(0x21871,0,7),(0x215c5,0,8),(0x21731,0,9),(0x216f4,0,10),(0x2184f,0,11),(0x21526,0,12),(0x34dda7f4d,0,34),(0xe77dc885,0,48),(69056,1,1),(0x21486,1,2),(0x21436,1,3),(0x21790,1,4),(0x216c6,1,5),(0x2151f,1,6),(0x2193b,1,7),(0x21ab7,1,8),(0x218db,1,9),(0x2179c,1,10),(0x215f9,1,11),(0x2124a,1,12),(68901,2,2),(0x215e6,2,3),(0x21374,2,4),(0x21906,2,5),(0x21b0f,2,6),(0x21569,2,7),(0x21565,2,8),(0x2160b,2,9),(0x2185a,2,10),(0x218f5,2,11),(0x21d24,2,12),(68536,3,3),(0x21726,3,4),(0x21702,3,5),(0x21a07,3,6),(0x2177d,3,7),(0x215b3,3,8),(0x217e5,3,9),(0x217d2,3,10),(0x2180f,3,11),(0x21872,3,12),(0x4653cced,3,50),(68867,4,4),(0x2158c,4,5),(0x2178d,4,6),(0x21923,4,7),(0x2176c,4,8),(0x21854,4,9),(0x2177e,4,10),(0x216eb,4,11),(0x213c4,4,12),(68383,5,5),(0x21813,5,6),(0x21762,5,7),(0x2156c,5,8),(0x216c1,5,9),(0x218ca,5,10),(0x21941,5,11),(0x216bf,5,12),(68519,6,6),(0x21503,6,7),(0x2156e,6,8),(0x2143f,6,9),(0x21639,6,10),(0x21810,6,11),(0x21b58,6,12),(68460,7,7),(0x2187c,7,8),(0x217ea,7,9),(0x21523,7,10),(0x21472,7,11),(0x216cf,7,12),(68501,8,8),(0x21865,8,9),(0x2181b,8,10),(0x217b0,8,11),(0x213f9,8,12),(68496,9,9),(0x217b5,9,10),(0x217cc,9,11),(0x21569,9,12),(67934,10,10),(0x212d7,10,11),(0x219a4,10,12),(0x231379a4,10,34),(0x23c9d8e,10,43),(67790,11,11),(0x21a15,11,12),(0x8e5971d9,11,51),(68492,12,12),(0x147c9ad3,13,34),(0x135a65b1,13,36),(0x1283032,13,45),(0x284edaae,13,48),(0x10851af,13,56),(0x1edef382,14,36),(0x4944f5b,14,51),(0x210334a4,15,34),(0x65a243d5,15,36),(0x54956a,15,43),(0xdb9b500,15,45),(0xe1786bb,15,49),(0x36e87cc1,15,51),(0x469ee7,15,56),(0x1a3b5e1,16,43),(0x8f9267,18,43),(0xc09e40f,18,52),(0x17aa5577,18,53),(0x7d5303,20,43),(0x17b40c,22,43),(0x1f588e67,22,52),(0x952eae3,23,52),(0x8ebd578e,24,34),(0x4db6c2ab,24,36),(0x10037ab7,24,45),(0x4863eb49,24,48),(0x7f5b4de,24,49),(0xe42117e,24,51),(0x11d7f31b,24,56),(0x820078b,27,51),(0x9ff6f2,28,43),(0xe9693d3,28,51),(0x17fe4ab7,29,34),(0xd37bbb4,29,36),(0x153347e5,29,45),(0x40cac8b3,29,49),(0x1de6c35d,29,53),(0xf487b83,29,54),(0xc78f83a,29,56),(0x6e6a42c,31,51),(0x47384649,32,36),(0x3cbaa1,32,51),(0x213d5e2,34,43),(0x49b01054,34,46),(0x317b0a46,34,48),(0xa1f37f72,34,52),(0xbab6d8,35,43),(0x3881f6c,36,43),(0x32a4b7b8,36,46),(0xe84f76b2,36,48),(0x19d7960cd,36,53),(0x393d676f,36,57),(0x6be2d,41,43),(0x1f3348,42,43),(0x4f8975d,43,48),(0x1415db30,44,51),(0xc77f259,44,52),(0x2859a885,45,52),(0xd709999e,45,53),(0x4c5d005,45,54),(0x21b40c4e,46,48),(0x643b4f2d,46,51),(0x285485c3,48,48),(0x5d104651,48,52),(0x52d12f78,49,52),(0xae357aa9,50,53),(0x14571d17,51,53),(0x485525f0,51,56),(0x1242ce4e,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5903f,![0,11,-17,-16,-19,4,-19,14,29,29,5,-11,-40]),(0x1e743,![18,37,-40,-10,32,-15,-15,11,7,7,-3,-12,-24]),(0x141006,![40,-21,-4,29,20,20,-16,-13,19,-14,-4,-12,17]),(0x9d94a,![8,-25,28,-7,-37,12,12,3,23,24,-10,-31,-40]),(0x32a970,![25,13,-40,-17,10,-12,14,8,0,16,17,-12,-23]),(0x237e2c,![7,10,-12,-3,11,12,-2,-16,7,10,-37,-40,29])]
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
theorem conclusion : AffineWireTree.Solves t3706 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3706

namespace W113Vega13.C04.N3707
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3707
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3707.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,66156,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,44204,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x1f9f3,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021936012b01261907]⟩,⟨2,0x59053,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,45395,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,83926,0x1001100111200,[.raw 2 0x1f5f57f 11 0x1936012b01261907012e02]⟩,⟨2,70756,0x100102111000,[.raw 2 0x37df57f 21 0x13102193519343730012b02210c180215160e3c11]⟩,⟨2,0x1c910,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,69492,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,8914,0x1011012000111,[.raw 2 0x1d77fd5 21 0x193519343730012b02210c180215160e3c11013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3707.length) := [(2511,0,0),(5116,0,1),(5761,0,2),(5113,0,3),(4824,0,4),(5065,0,5),(4918,0,6),(5725,0,7),(5436,0,8),(4976,0,9),(5046,0,10),(4611,0,11),(4978,0,12),(2670,1,1),(4847,1,2),(4835,1,3),(5632,1,4),(5031,1,5),(4812,1,6),(5365,1,7),(5216,1,8),(4748,1,9),(5666,1,10),(5253,1,11),(6040,1,12),(1821,2,2),(4587,2,3),(5425,2,4),(5416,2,5),(5937,2,6),(4972,2,7),(5231,2,8),(6177,2,9),(4869,2,10),(5550,2,11),(4519,2,12),(2780,3,3),(5375,3,4),(5153,3,5),(5219,3,6),(4626,3,7),(5038,3,8),(5243,3,9),(5309,3,10),(5764,3,11),(5391,3,12),(0xd5f1b,3,13),(2941,4,4),(4760,4,5),(4535,4,6),(5427,4,7),(4982,4,8),(4546,4,9),(5202,4,10),(5059,4,11),(5344,4,12),(0xeb861,4,54),(2592,5,5),(5205,5,6),(5203,5,7),(5362,5,8),(5303,5,9),(4937,5,10),(4950,5,11),(4746,5,12),(2436,6,6),(5582,6,7),(5579,6,8),(4794,6,9),(5350,6,10),(4689,6,11),(5465,6,12),(3084,7,7),(5236,7,8),(5870,7,9),(4009,7,10),(4316,7,11),(3103,7,12),(0x20724d,7,36),(0x3ef1ae,7,45),(5359,7,54),(2438,8,8),(5524,8,9),(4594,8,10),(4795,8,11),(4216,8,12),(2308,9,9),(5284,9,10),(4421,9,11),(5562,9,12),(2574,10,10),(5877,10,11),(5082,10,12),(2847,11,11),(6495,11,12),(2544,12,12),(0x1e542,13,13),(0x113f7f,13,34),(0x11aa60,13,36),(0x94f58,13,45),(0x1ad82,13,51),(0x236c2,15,49),(0x46c61,15,54),(1520,16,43),(0x28620,17,54),(2581,19,43),(0x5ca32,21,52),(0x42b08,22,24),(0x108017,24,34),(0x9bb1c,24,36),(0x38dd9,24,45),(0x2c251,24,48),(0x5c6b8,24,49),(35001,24,54),(19164,25,43),(0x41b3b,25,52),(0x9f1dc,25,54),(0x77898,26,36),(0xef2eb,26,54),(0x1a00a,28,54),(0x96595,29,49),(28570,30,43),(0x32890,30,52),(0x1d3e7,31,52),(0x33526,31,53),(0x7cd34,32,53),(0xa15f8,32,54),(0x93ef0,33,51),(0x23988f,34,36),(5531,34,43),(0x1eac9c,34,51),(0x2ec14b,34,52),(0x1bc449,34,53),(63236,35,40),(3716,35,43),(0x2739fc,35,48),(0x1c4cba,35,51),(18723,35,54),(0x89488,36,36),(0x14c91d,36,45),(0x2acbf9,36,51),(0x3a89e1,36,52),(0x893eaf,36,53),(47921,37,43),(3045,38,49),(9766,39,53),(109,41,43),(12461,41,52),(550,42,43),(25514,42,53),(19386,43,45),(5073,43,49),(29143,43,50),(4015,43,53),(0x36d1b,45,45),(0x3de54,45,49),(0x1e63dd,45,52),(0x44f9f0,45,53),(0x29450f,48,52),(0x44555c,49,50),(0x186034,49,51),(0x28a69d,49,52),(0xdec72,49,54),(0x66e32,50,51),(0x3a2bf,51,51),(12259,52,52),(0xe93aa,53,53),(0xbd924,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(709,![1,-16,13,-1,-40,13,14,-19,7,12,1,1,2]),(657,![12,-10,7,-13,-5,8,6,40,15,10,-19,-31,-34]),(982,![20,-3,8,7,5,23,16,2,-40,-12,0,-12,8]),(1030,![11,19,-28,-8,9,-2,23,-30,-18,30,-22,18,-40])]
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
theorem conclusion : AffineWireTree.Solves t3707 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3707

namespace W113Vega13.C04.N3709
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3709
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3709.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x499f5809fdf74e2686b28,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136020404012c02]⟩,⟨2,0xffee50fb639a1da50e50,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x69986a6c7c2bc15e8bd8,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x1a93a7e34a0b3f87c65c0,0x1200100111101,[.raw 2 0x1fdf55d 8 0x132020004012d02]⟩,⟨2,0x143bb0af2d3d803d75418,0x1000120111101,[.raw 2 0x1fdf55d 10 0x1360204020006012d02]⟩,⟨2,0xe9b0fa4e850a1f02311e8,0x1000210101100,[.raw 2 0x1ff775f 24 0x136020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x11d18e1392d5a16afddb0,0x111021010011,[.raw 2 0x357ddf5 8 0x12c020404013602]⟩,⟨2,0x83c47ebca7e624e254ad8,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013602]⟩,⟨2,0x491097e53db695fd2d2b8,0x100102111100,[.raw 2 0x37df55f 28 0x4b31462e032b1e20021b021a1a1802171c120211020f019617013002]⟩,⟨2,0x5de6fbc2d33478cebe198,0x1011010200110,[.raw 2 0x1d77fd7 33 0x293350b2b062606a0220a1d32180a163c150a0f320e01c80a04a6170131020004]⟩,⟨2,0xabde63e425976a290dc0,0x1011012000110,[.raw 2 0x1d77fd7 13 0x1930012b012619070131020004]⟩,⟨2,0x34d2d11469577f68391d0,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13302013102]⟩,⟨2,0xde08d20de2a8ecdb9860,0x1011010200111,[.raw 2 0x1d77fd5 27 0x5331930012b6e22021d0a180e15020f0a0e280a32005517013102]⟩,⟨2,0x142c3d268be3124398220,0x1011012000111,[.raw 2 0x1d77fd5 21 0x19341e30012b02210c180215160e32003c11013102]⟩,⟨2,0x2008c0f96fa824c646da8,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1350132012e022208012802]⟩,⟨2,0x336fc276e78646418da00,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x864202c0cc9b1b595678,0x1101211001,[.raw 2 0x3f5dd7d 12 0x1280201350132012e022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3709.length) := [(0x11987d1f3afa277a1d98,0,38),(0x1d79fe7388a229593ac80,0,39),(0x76ebd069dfa4acf2f670,0,41),(0x38e24525428d3d43c0938,3,38),(0x91b5046a9f80bd996b210,13,14),(0x14cc6c76197f85daad8b0,13,18),(0xad47706f595ccfad97bf0,13,35),(0x5c66f09f824ce28c5aaa0,13,50),(0xcca1e2a52214f28f6a108,13,51),(0x2dbe891b9a284b4231e80,14,35),(0x13bc63a5a7a221c48d7ad0,15,34),(0x6340b8864b3768031ba0,15,43),(0x27b0c581f42a7b723a030,15,46),(0x4435fb235d66384733f78,15,52),(0xd41c4f7c6da100436c700,15,54),(0x5344931424756ab3a356,16,43),(0x7f5eaac09d70f2f47c620,16,46),(0x1f2e65f83aaf86cdda310,16,51),(0x75eab96a80c1cdadc3ae,17,43),(0xd2c090289708126936080,17,49),(0x6108dbc438894b4acaf10,18,18),(0x5261e4e33b76e2cb6a540,18,26),(0x6804ce9d7f98699c3740,18,43),(0x57af63a366948ac26c88,20,43),(0x1e8c09a34bb6115f74a80,21,35),(0x3b9551ba63c5d692c688,22,43),(0x6b63316cf66876192a890,22,46),(0x2219c6904223ebb8b1f70,24,25),(0xa8a2ba0a16bba40630160,24,34),(0x4e4bb8e41ec92d3f4868,24,43),(0xb8073fd37ff4fd56b2980,24,48),(0x40f3438081c962e366ec0,26,26),(0x61f8e4c3b6e0ad211e78,26,51),(0x11e7dfab798c50a0da9f0,27,52),(0x2bbf89a0b13ba600a01d8,27,54),(0x121ef7b79960818e5d5680,28,29),(0x1092b0e8eb365287017ce0,28,34),(0x4e41f8a0c9d52843b250,28,43),(0x4e780fe66f9c315537178,28,45),(0x2f37711ad02b05de4ce88,28,49),(0x48663620fc6f45eb0eef0,29,29),(0x10063d3814e7dc1f8e0e80,29,40),(0x2098e71ecb0c62bc9c030,29,43),(0x1c9e796f02463fdffd8350,29,45),(0x19491875506ecf75e595e0,30,51),(0x12d70eacef1232d6daf20,31,32),(0x32b7199787d6e3796b070,31,46),(0x30febc0c66876adeac060,31,54),(0x88529ef439bcc82095040,32,34),(0x20adbbf609b16a40772050,32,36),(0x1477283749d1357894dcd0,32,46),(0x2cb4112c1c3fcfa29f60,32,52),(0x1fc8028c2dcf08746ffa0,32,54),(0x158fa43cce4c656cdd39d0,33,34),(0xc96e97d094e08bfcb17d0,33,35),(0xb576b9d4c7cad487b9fb0,33,50),(0x1669fbf2f4069aebc28838,34,52),(0x16622a5639fec84f8abf8,35,38),(0x328879a73bbf5b5e54020,35,39),(0x3cbe2a561afecf5ac67a0,35,41),(0x4aad98187c5b5a48f0cd0,38,49),(0x59aad6f6248a241ecdec0,38,54),(0x24bc147503da8748aded,39,43),(0xe3257ec562ba6646b6c8,39,51),(0xf68a9fa536631f37edf9c,40,40),(0x25dce2bfdb037f52a10,41,43),(0x4940aab58002a01a26a8,41,51),(0x2ed1f46b1addfc34665d8,41,54),(0x10e50f73fcf4bbe992a8,42,43),(0x61883d5ad5cdcbd5bd08,42,45),(0x8686379b81550ef3d60c,42,52),(0x57108f83bc633cde0699,43,50),(0xff6a4e69be653b033a514,46,46),(0xba7174bcde12e53752b78,50,50),(0x6df307963124e463e65cc,52,52)]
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
theorem conclusion : AffineWireTree.Solves t3709 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3709

namespace W113Vega13.C04.N3714
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3714
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3714.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,16418,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,56164,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,58481,0x111021000011,[.raw 2 0x357dff5 8 0x12c020138022404]⟩,⟨2,0x2ab4e,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,11280,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404012c02]⟩,⟨2,74915,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,32400,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x1d001,0x1011010200110,[.raw 2 0x1d77fd7 23 0x1e3a1e391e35012b012901263c22161655110131020004]⟩,⟨2,19568,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5390a22021d04160215020e0f0d013102]⟩,⟨2,40910,0x1011012000111,[.raw 2 0x1d77fd5 25 0x193919333730012b192802210a2002180215160e5515013102]⟩,⟨2,89539,0x1000110121100,[.raw 2 0x1fd775f 8 0x138022404013602]⟩,⟨2,71523,0x1101211001,[.raw 2 0x3f5dd7d 12 0x1280201350132012e022208]⟩,⟨2,0x275cb,0x110101000210,[.raw 2 0x35ddff7 10 0x13a0224040138020004]⟩,⟨2,73864,0x110101000211,[.raw 2 0x35ddff5 10 0x13a0224020006013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3714.length) := [(9765,0,0),(19870,0,1),(19681,0,2),(19696,0,3),(19658,0,4),(19269,0,5),(20066,0,6),(19746,0,7),(19548,0,8),(19819,0,9),(19699,0,10),(19881,0,11),(19670,0,12),(10220,1,1),(19379,1,2),(19762,1,3),(20604,1,4),(19391,1,5),(19036,1,6),(19642,1,7),(19358,1,8),(19389,1,9),(19755,1,10),(20205,1,11),(20280,1,12),(10004,2,2),(19559,2,3),(19041,2,4),(19754,2,5),(20344,2,6),(19737,2,7),(19618,2,8),(20084,2,9),(19640,2,10),(19026,2,11),(19309,2,12),(9842,3,3),(19826,3,4),(19735,3,5),(19815,3,6),(19620,3,7),(19697,3,8),(19747,3,9),(19543,3,10),(19665,3,11),(19934,3,12),(0x16ae8a,3,50),(10455,4,4),(19067,4,5),(19274,4,6),(19640,4,7),(19342,4,8),(19377,4,9),(19679,4,10),(20583,4,11),(20540,4,12),(9396,5,5),(21088,5,6),(19988,5,7),(19493,5,8),(20268,5,9),(19886,5,10),(19860,5,11),(19112,5,12),(9203,6,6),(19786,6,7),(20532,6,8),(19268,6,9),(19861,6,10),(19459,6,11),(19308,6,12),(9791,7,7),(19774,7,8),(19728,7,9),(19545,7,10),(19291,7,11),(19738,7,12),(9833,8,8),(20050,8,9),(19778,8,10),(19510,8,11),(19416,8,12),(9766,9,9),(19901,9,10),(19509,9,11),(19326,9,12),(9488,10,10),(19432,10,11),(20255,10,12),(9861,11,11),(20705,11,12),(9991,12,12),(0x14aa26,12,49),(0x40a15,13,34),(17207,13,48),(0x59bac,13,51),(25754,13,53),(0x35630,15,51),(3825,16,43),(3779,18,43),(0x6a351,18,49),(0xca54c,22,36),(10072,22,43),(0x36d60,22,51),(0x5e95d,24,36),(0x2a06e,24,49),(93481,25,51),(0x276e9,28,49),(0xbd369,29,35),(1546,31,43),(17986,31,52),(0x126369,32,36),(43049,32,51),(0x13ea62,34,35),(0xd318a,34,49),(0x1858ec,34,50),(0xadb8f,34,51),(0x18ef05,34,52),(0x7b9bc,34,55),(0x518802,34,56),(0x1756b1,34,57),(0x218b1d,35,51),(0x11f509,35,53),(0x99499,35,58),(80420,36,40),(38238,36,46),(0x28c0fc,36,52),(0x280b0e,36,55),(0x1aa7f2,36,56),(0x6cc0c,36,58),(25170,37,43),(25940,43,45),(27877,43,50),(40695,43,51),(13196,43,53),(16833,43,58),(0xb253e,44,52),(0x4082b,44,53),(0x6fe5f,45,52),(12919,45,55),(0x31972,46,53),(78824,48,53),(0x3f5e8,48,54),(0x204a6,49,50),(0x217e1,49,52),(0x102348,49,54),(0x18ea54,49,56),(0x441f4,49,57),(0xba020,49,58),(0xa1baf,51,52),(0x3b08f,51,53),(0x1114fc,51,56),(0x3ded2,52,52),(0x82a53,52,53),(0x1dd92,52,55),(96196,52,58),(0xd0f7a,53,54),(0x200f1,53,55),(0x1d90d4,53,56),(0x721a9,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(336,![4,-17,14,-5,-40,17,17,-19,7,8,2,-1,2]),(16052,![2,2,-1,0,1,1,1,-4,-2,-2,3,0,2]),(64,![0,6,-7,-8,4,4,5,-6,1,10,-40,-8,34]),(50399,![0,3,-2,0,4,-2,-2,-1,-1,-1,0,3,3]),(217,![2,32,-22,2,40,-16,-18,-8,-13,-12,-4,27,35]),(2522,![5,6,-14,-9,7,17,18,-23,-10,2,-8,-40,16]),(0x27427,![4,2,-2,-1,0,0,0,-1,0,0,2,1,-4]),(60,![12,-4,9,1,4,34,-40,-4,15,-15,-1,-6,4])]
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
theorem conclusion : AffineWireTree.Solves t3714 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3714

namespace W113Vega13.C04.N3715
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3715
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3715.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x184ead021850f34269d7aa,0x1011012000111,[.raw 2 0x1d77fd5 25 0x193919333730012b192802210a2002180215160e5515013102]⟩,⟨2,0xc1e0be76d74013049086a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x672ce6e6a1d0a5ec0f15b6,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13302013102]⟩,⟨2,0xa6e4003eccee6380e2d45c,0x1011010200110,[.raw 2 0x1d77fd7 27 0x19394b35032b032601c8220a1d14160a150a0e0196130131020004]⟩,⟨2,0x466eb8d3b94d7463d95b8c,0x1001010121100,[.raw 2 0x1f7775f 8 0x138020136022404]⟩,⟨2,0x4894caf9d379de8ccd175c,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x932303fc04a828dc887b0c,0x111021000011,[.raw 2 0x357dff5 11 0x12c02193a012b01261907]⟩,⟨2,0x39cac1999fe3cb62562f8c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x4c16c302485b7335fdf0ba,0x1000120111100,[.raw 2 0x1fdf55f 11 0x193a012b01261907012c02]⟩,⟨2,0x14a8faa92063cb45db5be6,0x1001120111001,[.raw 2 0x1f5f57d 17 0xa3a052c021d0418021602120f0d013702]⟩,⟨2,0xfe673e9f96a525e09d068,0x110012000110,[.raw 2 0x35f7fd7 26 0x137022d39323432332830022b2828021d041702153a12019115]⟩,⟨2,0x27b614b1356ff7e56005ce,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x480c0623813420cde067a,0x1102111001,[.raw 2 0x3f5f57d 10 0x1280201350132012e06]⟩,⟨2,0x477c2aeb9899f32cef73fc,0x100102111000,[.raw 2 0x37df57f 25 0x13102193919333730012b192802210a2002180215160e5515]⟩,⟨2,0x1ef507bf9cbee3bc90aed0,0x1000110101120,[.raw 2 0x1fd775f 11 0x193a012b01271907013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3715.length) := [(0x534e78089438e1ea410396,13,48),(0x1fe00edae42eb8abbb19002,13,50),(0x139bd2b917cd53233b28fc4,13,51),(0x4d03d4d25f45715951e584,13,54),(0xaf8ae814d8aa3a48496aaa,14,46),(0x9f853269c6b9d984c2403a,14,55),(0x3351485b33f821679833ac,15,36),(0xeaa551fffd9ae40bee646,15,43),(0x7a8c8fc9d28d7f7718d8e8,15,51),(0xfdb0f385c50f1ce7c8b5d0,15,52),(0x1bc3415feeb1feee771cd7e,15,58),(0x1aba39ec8e909fbebfca3b8,16,51),(0x734f95908b7a0f10d77fcc,17,53),(0xd7cf383f8382825de48dec,18,18),(0x448978211bed579511e290,18,24),(0x603cab812a54f87e785fe,18,43),(0x1c9bf15c0fb71e97fa33e0,18,56),(0x347cacaec0595a300a248,20,34),(0xa09761734d1e54d0cd058,20,43),(0x12b45eafbc61f2f92436d4,21,48),(0x707aceb5c1c25bb11cbb4,22,24),(0x32bad4f8718d146372584a,22,43),(0xad8e3a637ec56d49c7af36,22,52),(0x28dc77db1a46ba4bf23c13e,22,58),(0xa46128e91d19a51056c1ac,23,34),(0x712b2ca5b8791cd15ff12,24,39),(0x6a9a777b661379148f0dd2,24,40),(0x26f5c01166009fa78901c,24,42),(0x1c14d6410965a5f008df98,24,43),(0x57535b1ead84cb7e37f08c,24,49),(0x280b8991580932bdcf4d336,24,58),(0xb29c66946244abe3130f08,25,48),(0xaeb58ae86b2bc812b7a9f0,25,51),(0x132c65199739f55cff92b40,25,53),(0x5460109dd679cdafd3e570,26,34),(0x13f1b3314d56e0b31034eae,26,53),(0x116d31a589aa9ebfbe56bfc,26,58),(0x1a539c0273e5b499903ab80,28,34),(0x21c0b75d62858a0ac5a9ae,28,45),(0xc4228242f5c14f63a93f10,28,53),(0x63fcc2db71f81319909418,28,58),(0xff4e8eca9f906d34f51d0,29,29),(0x251cdbc02dbae650564210,29,43),(0xace565a22b457562fb52a6,29,44),(0x73003cc38d76ff10fdbb32,29,45),(0x5427eeb1a922e1d00664c8,29,52),(0x14e8626d3cc0b4e232fe7d4,29,53),(0x288c22e9753a1c0669a194,29,54),(0x34ecd9b7c1f7c9b039c133e,29,58),(0x2f16a510ca7deb1510e9da,30,51),(0x1e6cd7261e7724bb062428,31,55),(0x1ad3b04940c108c10cf572,31,57),(0x46f90e8ce62743bfedac678,32,36),(0x15adf56726a7fc6de222386,32,55),(0xa4289d3d2856efd0607e80,33,34),(0x87357585c6a1e106ec7f0e,34,38),(0x40b3900661ce2b8f3f08a2,34,41),(0x18ad507e5beefe87ab99,38,43),(0x1160bbee66f5ed7f436963,38,45),(0x214616263199aa4765eed2,38,53),(0x1372e0ae2fd97dca9f38ad,38,58),(0x3a7cff9caf97c647504bc,39,45),(0x1ebef37646028e436c2a0,41,43),(0x3fd3a3b2a7e41b4d3d474,41,51),(0x15ebcfe46486941b744c1,42,43),(0xd7d0004ebfdfdb10e8602,42,44),(0x9481692abf7dd3d0d538c,42,45),(0x1ee5c81a1f02b911dc549c,42,58),(0x4cb591f7997441ed5d472e,43,50),(0x1cc5a7eec9024bc689108d,43,53),(0x75ee5025a1c2b773cff76,43,57),(0x74acb3190ba73f16049caa,46,51),(0x3c5793ff5712bef19a2ca07,49,50),(0x90237af4ae5892d50d5fbf,50,50),(0x1dd5298af7f031f60ab4df9,51,55),(0x1569a89060871bdf45f6218,52,52),(0xc26d4ccd39248355c3cb5e,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3715 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3715

namespace W113Vega13.C04.N3716
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3716
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3716.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x40c1e3de96ef3aad3520b8,0x111021000011,[.raw 2 0x357dff5 8 0x12c020138022404]⟩,⟨2,0x54a111ec04974041264bf0,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x54e6d991e02f682f91958,0x100102111100,[.raw 2 0x37df55f 28 0x4b31462e032b1e20021b021a1a1802171c120211020f019617013002]⟩,⟨2,0x1bf32014ee58c04f436760,0x100102111101,[.raw 2 0x37df55d 10 0x132012e012806013502]⟩,⟨2,0x36ba24954e40c40a4447a8,0x110012000110,[.raw 2 0x35f7fd7 27 0x137023234053305322d30022b021d12180417021528125a006917]⟩,⟨2,0x3099aa89fa1817fa2c1c80,0x1110012000110,[.raw 2 0x15f7fd7 10 0x1350132012e06012802]⟩,⟨2,0x62add93c73f26d7d211a48,0x111001020011,[.raw 2 0x357dff5 8 0x136020138022404]⟩,⟨2,0xc83c0fca53a2fdcd7fa30,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404012c02]⟩,⟨2,0x328de773129fab3c00488,0x1001010121100,[.raw 2 0x1f7775f 8 0x138020136022404]⟩,⟨2,0xac33d8d502647a3a8c560,0x1011010200110,[.raw 2 0x1d77fd7 33 0x293350b2b062606a0220a1d32180a163c150a0f320e01c80a04a6170131020004]⟩,⟨2,0x994d7aca488e512235860,0x1011012000110,[.raw 2 0x1d77fd7 13 0x1930012b012619070131020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3716.length) := [(0xa3beb11acb6d1046dd6fe0,0,16),(0x32ddf25d7bc187a4c61c80,0,31),(0x2386c5a405d2fbfe3837e0,0,41),(0x3c15ce81b7cb47e658a7c0,13,13),(0x2b3a6497e304ed99d076d8,13,36),(0x9e65324430454e28a2a38,13,50),(0x2a5801e5d2d498cb2ffe48,13,57),(0x4b697cb1fc8b6770e1a3a,14,43),(0x5fa8aa1d5811df11243ce8,14,55),(0xefc4137c2939dc1beacc18,15,36),(0xabe2676c05076123fcf628,15,46),(0x7995251a9db47d87a102c,16,43),(0x18d1114bce800caad1f988,17,57),(0x39e1fed7b9c1457d931400,18,18),(0xab7231ef410eb83dc73ce,18,43),(0x1e730b4650a11815e89d4,19,43),(0x8309f563fb6932adbd3c8,20,34),(0x19b883a4483ace172518b0,21,53),(0x159cc4aac4e1479c59f730,22,53),(0xcce2f2f57f7da4d166e188,23,34),(0x4ffa3ad9ff96cc38d3a5a0,24,24),(0x110fbf23ab8b12f53a1e6,24,43),(0x66634c694dec88791f9dc8,24,45),(0x6b57af7a0ca96182e8ccf0,24,49),(0x1e7fe529b281851a9c2ef0,25,29),(0x503ae6b9d670a6a1b7d490,25,51),(0x94d469c5fde4af8dab30e8,25,52),(0x6850761d61d28207f274c0,25,53),(0x884578da5df9e1c1003108,25,57),(0x445b5ff06caf800c10d630,26,34),(0x46841d8f9f45c3b1e55c00,26,36),(0x3ebaa0470776b42c3697c,26,43),(0xfaaecf91fe1ec11a427f8,27,34),(0xab13b32ba2cad06931160,27,36),(0xb2d79d80db4900d834610,27,43),(0x76c435e4eaa8d33ed9e950,28,34),(0x4d41b9d7302461b3328e38,28,57),(0x9abbeae4b0a33c79ce6a0,29,29),(0x11d43da53918605e744dbf0,29,36),(0x11fa72da812f68e970b7d28,29,49),(0x2571ab7469229afb5dbf78,29,52),(0x1c35df704969fe82d6dd48,29,57),(0x2ca870d1374ada4a92dc78,30,34),(0x904b8f7d8ae272811e2e0,31,46),(0xb67e0d4a493b32ddb53da0,32,55),(0x5e7abb18dd213c1cebf830,32,57),(0x1f87dae703322aa2e8a6280,33,34),(0x14a8103eb3f3cbd97278c88,33,36),(0x195cb38a8350c2f4fd08178,33,57),(0xdc16bced7132ae1017e30,34,41),(0x28ce43024a5d674e6a175e4,34,52),(0xa49493c116561d5219770,35,42),(0xc9c175fe7f7a2023943350,35,52),(0x682f35110e97af978034e4,36,38),(0xec473d13d23b6a42358344,36,54),(0x11b6bfd1c694be449e0ce8,38,57),(0x1d3723b505967aba19a5,39,43),(0x95e049c72df77e9955310,39,57),(0xdb3631f9c8b903d15fcac8,40,40),(0x3f924f60853d2042ca840,40,42),(0x764ff0047e160e94b7e188,40,53),(0xd51284b14bfe494db567,41,43),(0x5b9c11b71bde823a6abe0,41,57),(0x300d5c8adf7ca619b257,42,43),(0x6ce55fc48423c5d6afe0,42,46),(0x30c8d46b00dd50fb22908,42,52),(0x367d08c686b4580cb24a4,42,55),(0x4914cbe19bcb0137a9961,43,44),(0x538a0fa25625ef9fa2e05,43,51),(0xba96fb433d09c793458d,43,57),(0x254bc4edf37f99b881d344,44,51),(0x2f376634eeb908e4b2f50c,46,46),(0xed31640bbf119f0e7b1a8,46,51),(0xb9f56185f1f0487dd7bab0,48,48),(0x7209dd018587731862e3e4,48,52),(0x6a90a6e8b884200915f1d0,49,50),(0xfc8f1be57cc535669e9678,50,50),(0x9e8dfaf0877549f6893a28,51,55),(0x818a24eda9ec0ffe2133c,52,52),(0x2d14903e32232814b639a0,52,53),(0xe086d03fcb269950fe5558,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3716 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3716

namespace W113Vega13.C04.N3717
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3717
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3717.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1bc4674bc7e6c82574a2,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x2d50dad7008ea3ed9eb6,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x39473aa63d6eec281d5c,0x110201000011,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x68d1016588ab0fdb70c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x26f4d5016538eb365756,0x110101000021,[.raw 2 0x35ddffd 24 0x1380219317d2f7d2d062b0126781a0a14320f0a0d02ac13]⟩,⟨2,0x2359eabfe8efefc8d7c4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x28cec97d1cf1fde98cb2,0x1011012000011,[.raw 2 0x1d77ff5 28 0x130024b31462e032b1e20021b021a1a1802171c120211020f019617]⟩,⟨2,0x7c3cc8211f9a27cfafc,0x1110012000110,[.raw 2 0x15f7fd7 8 0x137020c04012802]⟩,⟨2,0x4fb68b3d9abc5231a10,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013802]⟩,⟨2,0x1de5ec8744c531509fa8,0x1001010111120,[.raw 2 0x1f7755f 24 0x19317d2f7d2d062b0126781a0a14320f0a0d02ac13013802]⟩,⟨2,0x10454cbd8895fe7436a6,0x1011010200110,[.raw 2 0x1d77fd7 33 0x293350b2b062606a0220a1d32180a163c150a0f320e01c80a04a6170131020004]⟩,⟨2,0x3f5184f4633b14783f4,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13302013102]⟩,⟨2,0x638205d6d3f2798bc70,0x1011010200111,[.raw 2 0x1d77fd5 27 0x5331930012b6e22021d0a180e15020f0a0e280a32005517013102]⟩,⟨2,0x10f6d13b9fa8c81b7a40,0x100102111000,[.raw 2 0x37df57f 21 0x131023730012b02210a200c1802150c0e32003c11]⟩,⟨2,0x1df21085e2c30ccb676,0x100101211001,[.raw 2 0x37ddd7d 33 0x1310200040293350b2b062606a0220a1d32180a163c150a0f320e01c80a04a617]⟩,⟨2,0x10581d149e4835c210e,0x1101211001,[.raw 2 0x3f5dd7d 10 0x1280201370222020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3717.length) := [(0x2303bdf00058fd4b7168,13,13),(0xb43923d6c13daeb3f976,13,51),(0x12f825ca322a4caa1d44,13,54),(0x88b8474ea545814110d4,13,56),(0x6143a64ab557e930fa2,14,51),(0x49f34dfa8555831c38e,14,56),(0x27999f9833e20bd0cae0,15,15),(0x548e4d78bacd29b92f08,15,34),(0xf363a0e08fb9186b6b8,15,46),(0x3cd20a031a79e52b5b02,15,51),(0x254f63abd49bb6b8d6e8,15,52),(0x7214440e3b56cd20066,15,55),(0x503455e9a81fbac20754,16,51),(0x207de729c3674920b318,18,18),(0xc69a404f3ffe492da8,18,43),(0x61be5cecf20ad823e3f0,18,50),(0x3d7078a4241b2e1a720e,18,53),(0xfb665ba1b10265f9d8a,21,56),(0xbfabe73bc9759138142c,22,46),(0x5929a26d6ddf8c82e80a,22,52),(0x6b598b2f1856f089cacc,23,34),(0xafd9d8c8f62bc317dfc,23,35),(0x264fa88f7edb3a10d2a8,24,34),(0xd7898cfb76fe94bf114a,24,45),(0x3a8c28ab065a417b9ea4,25,34),(0x3aad77fc8051d85f4e78,25,35),(0x36ce0bb37207003d8b22,25,51),(0x2c07c08ef4fcf6f7632a,25,52),(0x744352d221a8cda51ba2,25,53),(0x1376ebcc1853aa0cadde,25,54),(0xd5dfb8e77983babfaa50,26,35),(0x7c3f1d4799c7af410dda,26,51),(0x6ba0cc00b8cd7ee5bdd8,26,54),(0x18f3ed4b2fa8f1e8ce84,27,34),(0x2a234a61c100a57abb5a,27,55),(0x6f1e3e18f627577b42e8,27,56),(0x8e516e0ffdd267ffc6,28,43),(0x46d42297457441a22680,28,45),(0x5f4bf19e4932d2958eb6,28,49),(0x61a42f37e8a065facbd8,29,34),(0xcc1bafc93ca6b1866,29,45),(0x1270bd97666fc4af3954,29,49),(0x2ebf00c011357964fdf2,29,55),(0x1dd616679bad8d54a0cc,29,56),(0x53d0647252fc2ab9ce8,30,51),(0x1026b780b259b60ce050,31,32),(0x22191d82896813cc7704,31,34),(0x179d66eb1a98c19079b6,31,51),(0x5b37ced3a443c6704d2c,32,36),(0x112177f27d8bf765ca,32,43),(0xdb14b29ffbcee309768,32,45),(0x3d7717bec39e32835da,32,55),(0x735ed20c7d7125d2a5b8,33,35),(0x6eec02baac78f800731a,33,56),(0x3e3a788b36c2f26a44c,34,41),(0x592b4835147fa2930c0,35,41),(0x18161a9ea1feb9653010,35,43),(0x893d749244533aca93ca,35,52),(0x8726cd2efb7f14bb24,38,43),(0x2c4e9999983db306991,38,49),(0x4bd8a14daf501bc46c,41,52),(0x89bd0bd384370d05561,43,45),(0x2058ada1577d009d5b5b,43,50),(0x92414b7349235d21f1e,43,51),(0x96809fdce455e509f5c,43,53),(0x145a4ae6c120649593eb,43,56),(0x435ca4a8d154e5f34348,45,46),(0x95632e97522885222824,46,55),(0x34dcd43032a0103f95d7,46,56),(0x1db735697b0805485f87c,49,50),(0xf728d5602062b01d3fc9,49,51),(0x1e92a9531cd02f5e66067,49,54),(0x137427483a1c4cf46200,50,50),(0x1ae3c8387dffc8c5e5f,51,55),(0x8a300ad7dbce22aa9939,52,52),(0x322e806c32f9bdab833f,52,53)]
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
theorem conclusion : AffineWireTree.Solves t3717 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3717

namespace W113Vega13.C04.N3718
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3718
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3718.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,11968,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,57959,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,24563,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013202]⟩,⟨2,0x3af09,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x5f55d,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,5509,0x1001100111200,[.raw 2 0x1f5f57f 11 0x1937012b01261907012e02]⟩,⟨2,38584,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,0x243af,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,81107,0x100102111000,[.raw 2 0x37df57f 21 0x131023730012b02210a200c1802150c0e32003c11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3718.length) := [(2684,0,0),(5712,0,1),(5722,0,2),(5572,0,3),(5597,0,4),(5337,0,5),(5383,0,6),(5332,0,7),(5370,0,8),(5341,0,9),(5363,0,10),(5402,0,11),(5355,0,12),(0x39e5ff,0,44),(0x898e9,0,53),(3151,1,1),(5060,1,2),(4884,1,3),(5169,1,4),(5537,1,5),(5645,1,6),(5662,1,7),(5222,1,8),(5781,1,9),(5741,1,10),(5560,1,11),(5883,1,12),(3126,2,2),(4935,2,3),(4423,2,4),(5890,2,5),(5698,2,6),(5804,2,7),(5913,2,8),(5750,2,9),(5619,2,10),(5570,2,11),(5845,2,12),(3086,3,3),(6004,3,4),(5493,3,5),(6112,3,6),(5431,3,7),(5074,3,8),(5538,3,9),(5536,3,10),(5459,3,11),(5964,3,12),(10327,3,15),(0x208e0,3,24),(0xe175a,3,25),(0x3bd41c,3,50),(3117,4,4),(5473,4,5),(5839,4,6),(5447,4,7),(5200,4,8),(5509,4,9),(5676,4,10),(5611,4,11),(5876,4,12),(0x133bf4,4,45),(2711,5,5),(5231,5,6),(5442,5,7),(5683,5,8),(5345,5,9),(5379,5,10),(5460,5,11),(5135,5,12),(3018,6,6),(5200,6,7),(4598,6,8),(5296,6,9),(5263,6,10),(5172,6,11),(6021,6,12),(2711,7,7),(5691,7,8),(5444,7,9),(5299,7,10),(5434,7,11),(5043,7,12),(3305,8,8),(5463,8,9),(5445,8,10),(5686,8,11),(4484,8,12),(2736,9,9),(5352,9,10),(5335,9,11),(5107,9,12),(2674,10,10),(5461,10,11),(5324,10,12),(2771,11,11),(5273,11,12),(3073,12,12),(0x5e6cf,12,51),(0x77a5a,13,46),(8829,13,51),(0x21e43,14,49),(0x3deaf,15,34),(0xde8bc,15,36),(0x4dda0,15,46),(0x7f487,15,49),(0xc9d1f,15,55),(41539,18,43),(0x1a90b,18,55),(0x69058,19,55),(0x6cb1a,20,55),(36929,22,43),(0x6fb0f,22,52),(0xaa194,23,55),(0x1ed5a4,24,34),(0x1e8f21,24,36),(35857,24,43),(0x82ece,24,45),(0x75aef,24,51),(0x5230e,24,52),(19473,25,51),(30547,26,55),(0x47f4c,29,49),(25013,31,43),(0x47d5a,31,52),(28534,32,34),(0xa81fc,32,36),(50345,32,43),(0x130cf1,32,49),(0xbbcec,33,55),(0x194d40,34,35),(57070,34,38),(0x954f90,34,46),(0x12f3c7,34,49),(0x3e7459,34,55),(0x378f04,35,36),(0x1e23b7,35,45),(0x344991,35,50),(0xe636f,35,51),(0x3dca9c,35,53),(0x240c5c,35,54),(0x36ad6c,35,55),(0x3498c,36,43),(0x289aac,36,46),(0x198037,36,49),(0xfba08,36,52),(0x245530,36,54),(0x51853,37,52),(2254,42,43),(10491,42,52),(1257,43,43),(19268,43,49),(5205,43,53),(0x1566bf,44,46),(0x11aab1,44,52),(42120,45,46),(0x12a023,46,48),(0x186232,46,51),(0x1cea5a,46,52),(0x1817a1,48,52),(42083,48,54),(0x1cf39e,49,55),(0x265296,50,51),(0xb0a06,51,52),(0xa9595,52,52),(0x1388ff,52,55),(0x16aed6,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(36735,![0,0,0,1,1,0,1,-2,-2,-2,1,1,4]),(43141,![0,2,-3,-1,0,-3,2,-1,0,4,-1,-1,-2]),(241,![0,13,-9,21,11,-10,30,-6,-40,6,-5,-15,20]),(0x1e89e,![0,0,1,3,-1,-3,-2,3,2,0,4,-3,2]),(2942,![0,37,-40,-11,20,-6,-16,0,-2,3,6,5,-12]),(68,![0,8,-3,11,19,-7,17,-18,-31,-20,3,4,40])]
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
theorem conclusion : AffineWireTree.Solves t3718 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3718

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve3718 : AffineWireTree.Solves t3718 goal := N3718.conclusion
theorem solve3717 : AffineWireTree.Solves t3717 goal := N3717.conclusion
theorem solve3716 : AffineWireTree.Solves t3716 goal := N3716.conclusion
theorem solve3715 : AffineWireTree.Solves t3715 goal := N3715.conclusion
theorem solve3714 : AffineWireTree.Solves t3714 goal := N3714.conclusion
theorem solve3713 : AffineWireTree.Solves t3713 goal := AffineWireTree.combine t3713 l3713 goal solve3714 solve3715
theorem solve3712 : AffineWireTree.Solves t3712 goal := AffineWireTree.combine t3712 l3712 goal solve3713 solve3716
theorem solve3711 : AffineWireTree.Solves t3711 goal := AffineWireTree.combine t3711 l3711 goal solve3712 solve3717
theorem solve3710 : AffineWireTree.Solves t3710 goal := AffineWireTree.combine t3710 l3710 goal solve3711 solve3718
theorem solve3709 : AffineWireTree.Solves t3709 goal := N3709.conclusion
theorem solve3708 : AffineWireTree.Solves t3708 goal := AffineWireTree.combine t3708 l3708 goal solve3709 solve3710
theorem solve3707 : AffineWireTree.Solves t3707 goal := N3707.conclusion
theorem solve3706 : AffineWireTree.Solves t3706 goal := N3706.conclusion
theorem solve3705 : AffineWireTree.Solves t3705 goal := N3705.conclusion
theorem solve3704 : AffineWireTree.Solves t3704 goal := AffineWireTree.combine t3704 l3704 goal solve3705 solve3706
theorem solve3703 : AffineWireTree.Solves t3703 goal := N3703.conclusion
theorem solve3702 : AffineWireTree.Solves t3702 goal := AffineWireTree.combine t3702 l3702 goal solve3703 solve3704
theorem solve3701 : AffineWireTree.Solves t3701 goal := N3701.conclusion
theorem solve3700 : AffineWireTree.Solves t3700 goal := AffineWireTree.combine t3700 l3700 goal solve3701 solve3702
theorem solve3699 : AffineWireTree.Solves t3699 goal := AffineWireTree.combine t3699 l3699 goal solve3700 solve3707
theorem solve3698 : AffineWireTree.Solves t3698 goal := AffineWireTree.combine t3698 l3698 goal solve3699 solve3708
theorem solve3697 : AffineWireTree.Solves t3697 goal := N3697.conclusion
theorem solve3696 : AffineWireTree.Solves t3696 goal := N3696.conclusion
theorem solve3695 : AffineWireTree.Solves t3695 goal := AffineWireTree.combine t3695 l3695 goal solve3696 solve3697
theorem solve3694 : AffineWireTree.Solves t3694 goal := N3694.conclusion
theorem solve3693 : AffineWireTree.Solves t3693 goal := N3693.conclusion
theorem solve3692 : AffineWireTree.Solves t3692 goal := N3692.conclusion
theorem solve3691 : AffineWireTree.Solves t3691 goal := AffineWireTree.combine t3691 l3691 goal solve3692 solve3693
theorem solve3690 : AffineWireTree.Solves t3690 goal := N3690.conclusion
theorem solve3689 : AffineWireTree.Solves t3689 goal := AffineWireTree.combine t3689 l3689 goal solve3690 solve3691
theorem solve3688 : AffineWireTree.Solves t3688 goal := AffineWireTree.combine t3688 l3688 goal solve3689 solve3694
theorem solve3687 : AffineWireTree.Solves t3687 goal := N3687.conclusion
theorem solve3686 : AffineWireTree.Solves t3686 goal := N3686.conclusion
theorem solve3685 : AffineWireTree.Solves t3685 goal := AffineWireTree.combine t3685 l3685 goal solve3686 solve3687
theorem solve3684 : AffineWireTree.Solves t3684 goal := N3684.conclusion
theorem solve3683 : AffineWireTree.Solves t3683 goal := AffineWireTree.combine t3683 l3683 goal solve3684 solve3685
theorem solve3682 : AffineWireTree.Solves t3682 goal := N3682.conclusion
theorem solve3681 : AffineWireTree.Solves t3681 goal := AffineWireTree.combine t3681 l3681 goal solve3682 solve3683
theorem solve3680 : AffineWireTree.Solves t3680 goal := AffineWireTree.combine t3680 l3680 goal solve3681 solve3688
theorem solve3679 : AffineWireTree.Solves t3679 goal := N3679.conclusion
theorem solve3678 : AffineWireTree.Solves t3678 goal := AffineWireTree.combine t3678 l3678 goal solve3679 solve3680
theorem solve3677 : AffineWireTree.Solves t3677 goal := AffineWireTree.combine t3677 l3677 goal solve3678 solve3695
theorem solve3676 : AffineWireTree.Solves t3676 goal := AffineWireTree.combine t3676 l3676 goal solve3677 solve3698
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1.H3 := by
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
    have v3675 : Valid t3675 x := by
      refine push_valid 38 t3517 ⟨negLinear l3517, true⟩ x v3517 ?_
      change 0 < evalLinear (negLinear l3517) x
      rw [evalLinear_neg, e3517]
      exact neg_pos.mpr (hneg 1731 (by decide))
    have e3675 : evalLinear l3675 x = signedMass w 5775 := eval_mask w 5775 l3675 (by decide +kernel)
    have v3676 : Valid t3676 x := by
      refine push_valid 38 t3675 ⟨l3675, false⟩ x v3675 ?_
      change 0 ≤ evalLinear l3675 x
      rw [e3675]
      exact hpos 5775 (by decide)
    exact solve3676 x (fun j => hw.nonneg _) (weights_mass w hw) v3676
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1.H3 := W113Vega13.PhysicalCase.solution
