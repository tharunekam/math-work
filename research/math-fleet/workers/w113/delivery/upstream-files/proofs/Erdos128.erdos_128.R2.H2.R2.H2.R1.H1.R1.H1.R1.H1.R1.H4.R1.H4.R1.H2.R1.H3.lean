import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
def t11715 := AffineClosure.positive t11714 l11714
def l11715 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t11795 := AffineClosure.negative t11715 l11715
def l11795 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t11939 := AffineClosure.negative t11795 l11795
def l11939 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11940 := AffineClosure.positive t11939 l11939
def l11940 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11941 := AffineClosure.positive t11940 l11940
def l11941 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t11942 := AffineClosure.positive t11941 l11941
def l11942 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t11943 := AffineClosure.positive t11942 l11942
def t11944 := AffineClosure.negative t11942 l11942
def l11944 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t11945 := AffineClosure.positive t11944 l11944
def t11946 := AffineClosure.negative t11944 l11944
def t11947 := AffineClosure.negative t11941 l11941
def l11947 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t11948 := AffineClosure.positive t11947 l11947
def l11948 : Linear 13 := ![-1,1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t11949 := AffineClosure.positive t11948 l11948
def l11949 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t11950 := AffineClosure.positive t11949 l11949
def t11951 := AffineClosure.negative t11949 l11949
def t11952 := AffineClosure.negative t11948 l11948
def l11952 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t11953 := AffineClosure.positive t11952 l11952
def t11954 := AffineClosure.negative t11952 l11952
def t11955 := AffineClosure.negative t11947 l11947
def l11955 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t11956 := AffineClosure.positive t11955 l11955
def t11957 := AffineClosure.negative t11955 l11955
def l11957 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11958 := AffineClosure.positive t11957 l11957
def t11959 := AffineClosure.negative t11957 l11957
def t11960 := AffineClosure.negative t11940 l11940
def l11960 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11961 := AffineClosure.positive t11960 l11960
def l11961 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t11962 := AffineClosure.positive t11961 l11961
def t11963 := AffineClosure.negative t11961 l11961
def l11963 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t11964 := AffineClosure.positive t11963 l11963
def t11965 := AffineClosure.negative t11963 l11963
def t11966 := AffineClosure.negative t11960 l11960
def l11966 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t11967 := AffineClosure.positive t11966 l11966
def l11967 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t11968 := AffineClosure.positive t11967 l11967
def t11969 := AffineClosure.negative t11967 l11967
def l11969 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t11970 := AffineClosure.positive t11969 l11969
def t11971 := AffineClosure.negative t11969 l11969
def t11972 := AffineClosure.negative t11966 l11966
def l11972 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t11973 := AffineClosure.positive t11972 l11972
def l11973 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t11974 := AffineClosure.positive t11973 l11973
def l11974 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t11975 := AffineClosure.positive t11974 l11974
def t11976 := AffineClosure.negative t11974 l11974
def t11977 := AffineClosure.negative t11973 l11973
def l11977 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,1]
def t11978 := AffineClosure.positive t11977 l11977
def l11978 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t11979 := AffineClosure.positive t11978 l11978
def l11979 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,-1]
def t11980 := AffineClosure.positive t11979 l11979
def l11980 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t11981 := AffineClosure.positive t11980 l11980
def l11981 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t11982 := AffineClosure.positive t11981 l11981
def l11982 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11983 := AffineClosure.positive t11982 l11982
def t11984 := AffineClosure.negative t11982 l11982
def t11985 := AffineClosure.negative t11981 l11981
def t11986 := AffineClosure.negative t11980 l11980
def l11986 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t11987 := AffineClosure.positive t11986 l11986
def t11988 := AffineClosure.negative t11986 l11986
def t11989 := AffineClosure.negative t11979 l11979
def l11989 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t11990 := AffineClosure.positive t11989 l11989
def l11990 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,1,-1]
def t11991 := AffineClosure.positive t11990 l11990
def l11991 : Linear 13 := ![-1,1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t11992 := AffineClosure.positive t11991 l11991
def t11993 := AffineClosure.negative t11991 l11991
def l11993 : Linear 13 := ![1,1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t11994 := AffineClosure.positive t11993 l11993
def l11994 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t11995 := AffineClosure.positive t11994 l11994
def l11995 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11996 := AffineClosure.positive t11995 l11995
def t11997 := AffineClosure.negative t11995 l11995
def t11998 := AffineClosure.negative t11994 l11994
def t11999 := AffineClosure.negative t11993 l11993
def t12000 := AffineClosure.negative t11990 l11990
def l12000 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,1,-1,-1]
def t12001 := AffineClosure.positive t12000 l12000
def t12002 := AffineClosure.negative t12000 l12000
def t12003 := AffineClosure.negative t11989 l11989
def t12004 := AffineClosure.negative t11978 l11978
def t12005 := AffineClosure.negative t11977 l11977
def l12005 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t12006 := AffineClosure.positive t12005 l12005
def l12006 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t12007 := AffineClosure.positive t12006 l12006
def t12008 := AffineClosure.negative t12006 l12006
def t12009 := AffineClosure.negative t12005 l12005
def t12010 := AffineClosure.negative t11972 l11972
def l12010 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t12011 := AffineClosure.positive t12010 l12010
def l12011 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t12012 := AffineClosure.positive t12011 l12011
def l12012 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12013 := AffineClosure.positive t12012 l12012
def t12014 := AffineClosure.negative t12012 l12012
def l12014 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t12015 := AffineClosure.positive t12014 l12014
def l12015 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t12016 := AffineClosure.positive t12015 l12015
def t12017 := AffineClosure.negative t12015 l12015
def t12018 := AffineClosure.negative t12014 l12014
def t12019 := AffineClosure.negative t12011 l12011
def t12020 := AffineClosure.negative t12010 l12010
end W113Vega13.C00

namespace W113Vega13.C00.N11943
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11943
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11943.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2a1d0a0c2472,0x1001020111000,[.raw 2 0x1f7f57f 21 0x1310205330532052c0a24041f021d0215020e0f11]⟩,⟨2,0x20b2421a10e0,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x133020132020604]⟩,⟨2,0x123c9b315802,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x5c9951bb69c,0x1001010100112,[.raw 2 0x1f777d7 6 0x12e02012f02]⟩,⟨2,0x5dc2e52748c,0x1001010200111,[.raw 2 0x1f77fd5 16 0x12e020132012f012d012c012b02230c]⟩,⟨2,0x263aea9b9f78,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12d0205330532052c0a24041f021d0215020e0f11]⟩,⟨2,0x3d155bc9138,0x100120111100,[.raw 2 0x37df55f 14 0x1320131012f012e012c0a012b02]⟩,⟨2,0x6998a6adb00,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3dbe1ed70b8,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11943.length) := [(0xfd5d6c01ca8,1,26),(0x19bf291ddb96,1,45),(0x7824727f670,2,18),(0x1f01878d16aaa,2,45),(0x4d0e52f8a110c,3,36),(0x168927313f582,4,45),(0x97b461d930c,11,12),(0x3b553f2d006c,11,14),(0x7ea0641d7f80,11,33),(0xd602d62b1e5c,11,48),(0x2e06cc2ab3a8,12,14),(0x5b29df14dc14,12,18),(0x60d7c0e19620,12,26),(0x88862c5760a8,12,33),(0x289a83b271f4,12,45),(0x11c00e02e8af8,12,49),(0xd1072fbb3a0,13,14),(0x931d27d5550,13,29),(0x742cc229834a,13,35),(0xae721c15d7f8,13,45),(0x22e3c453410a,13,49),(0xf06a1f9eda2,13,51),(0x3421221e04e8,14,34),(0x2c85d889e6a,14,43),(0x6b975f96890,14,51),(0x276009d30258,15,45),(0x41b8d40e1a72,16,35),(0xd2cf3ad4ec2,18,50),(0x8908f9f68c,20,35),(0x4fc9298195b0,20,45),(0x393d9edd87d0,22,36),(0x63e70081376,22,44),(0x136b63b56238,22,50),(0x2e191a6e5da0,24,34),(0xe8bc66b40c56,24,35),(0x2ec54c3380a2,25,35),(0x740b4c4ad30c,26,35),(0xf21aa0dc5ac,26,51),(0xba3f5b1a6d0,27,36),(0x32e88e681970,27,44),(0xf2ba36284e,27,50),(0x237ff114e468,28,36),(0x96d948e1bd8,29,29),(0x415960c750e2,29,35),(0x16c3b1dddb7e,29,45),(0x1eabe7e658dc,29,46),(0x4047a24b088c,29,51),(0x82e1dc01345c,31,36),(0x28501194876e,31,44),(0x3acb6d886490,31,50),(0xbe920f01d906,32,35),(0xb34f516be0,32,42),(0x134b69a33398,32,44),(0x11d5fd7a62b8,33,33),(0x718c10cee59c,33,35),(0x1817597ce5b0,33,49),(0xf7ca51f53fc,33,51),(0x31a95453fa,34,39),(0x31bfc25b78f0,34,49),(0xb29512a29a9,35,39),(0xeb901a44b1,35,41),(0x31d4324c80dc,35,44),(0x1e1a105bf098,36,48),(0x70e727e668b8,36,49),(0x989ee65bf1,39,50),(0x4d2902a7f,42,42),(0xc093b959a61,42,43),(0x918b80bb5fb,42,44),(0xaf78ceceb4b,42,50),(0x3f54c7c947e3,43,43),(0xf9c181430a7,43,50),(0x1f383028614e,43,51),(0x16a78616960b9,44,45),(0x303c881800fc,44,46),(0xe333d9bae203,45,45),(0x2f02151e4de9,45,46),(0x3574f6968d04,46,46),(0x5f909503bbc0,46,48),(0x5c23144a8e70,47,49),(0x1208dcb24a5c,47,51),(0x3ae4deed889a,48,51),(0x1e59e29f85ee,49,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11943 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11943

namespace W113Vega13.C00.N11945
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11945
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11945.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xd3caf932d3d7cde,0x1001020111000,[.raw 2 0x1f7f57f 21 0x131020534052c052b0a240a22061f021d020e0f11]⟩,⟨2,0x376df7d2b784122,0x1001010121000,[.raw 2 0x1f7777f 23 0x131020f34052c28240a230a220e21081d0215060e2813]⟩,⟨2,0x1b88ca6692e0f44,0x1001010100211,[.raw 2 0x1f777f5 10 0x12e0201340133012f06]⟩,⟨2,0x4479e93575ea94c,0x1001010100112,[.raw 2 0x1f777d7 6 0x12e02012f02]⟩,⟨2,0xe953d4255193414,0x1001010112000,[.raw 2 0x1f775ff 10 0x131020133012f012e06]⟩,⟨2,0x15c90cfa2cfd1e8,0x1001012110001,[.raw 2 0x1f775fd 14 0x131012f012e012c012b0a013302]⟩,⟨2,0xe7ac48c587a4238,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12d020534052c052b0a240a22061f021d020e0f11]⟩,⟨2,0x707fa1f05521b80,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x724e6788edb4,0x110101211000,[.raw 2 0x35ddd7f 16 0x1330131012f012c012b02220c012e02]⟩,⟨2,0x24da8d0a5304f5c,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x25ff1a0141de678,0x120100111100,[.raw 2 0x37df55f 12 0x1340133012f022208012b02]⟩,⟨2,0x12eb4b687a2dbf8,0x110101011200,[.raw 2 0x35ddd7f 10 0x1340133012f06012e02]⟩,⟨2,0x10edfdd473446b8,0x110210001110,[.raw 2 0x35f7f57 14 0x13202012f012e012d012c012b0a]⟩,⟨2,0x22d9bd57aadb534,0x1001100211000,[.raw 2 0x1f5fd7f 23 0x12d020534052c052b0a241e230a22061f021d020e0f13]⟩,⟨2,0xa9acc921f9c88c,0x110101002110,[.raw 2 0x35ddfd7 10 0x133020131012f012e06]⟩,⟨2,0x369abc9c8864150,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11945.length) := [(0x1ca13cecb9fb8b0,11,13),(0x4db1c14bf106ff38,11,14),(0x1e877b786cd08c88,11,26),(0x56483813e087e7fc,11,33),(0x1170e35e638f03c8,12,18),(0x9580726fce3d038,12,26),(0x646f2fbaab5c2588,12,33),(0x254f7bc276a0318,13,14),(0x435ba7d9c26081a4,13,45),(0x904afaf077dffb4,13,49),(0x1bfb29807f0c4f0,14,14),(0x97cb87ce766370,14,29),(0x1de81c6e8b3c942c,14,43),(0xda313affa9fcd2e,14,49),(0x6e353b5483174d8,15,35),(0xcebab3635eea4e4,15,45),(0x1797221b3429e2ba,16,49),(0x609d63de6590fb0,16,51),(0x10439dd5b65ba0b8,17,34),(0xdbc8f488d5d5078,17,35),(0x5c31882b13c994c,17,45),(0x5171e25aaa91168,18,35),(0x521b6f535273feb0,18,36),(0x6f326915023a6a2,18,49),(0xa3db746a6f8e8dc,18,52),(0x22f47b091fc5ffc0,19,35),(0x177408848ae6ea7c,19,45),(0xe0c2b6c01345b68,20,35),(0x10439dd5b65ba0b8,22,34),(0x25cf93bdbf3ee878,22,35),(0x76f1abd68d3458f0,22,36),(0x49ea625f5bd05d8,22,49),(0xb799868281baa0,24,34),(0x1ae85a6857ec0cd0,24,35),(0xe49ccf11db68,26,26),(0x4f61288a691cdd0,26,33),(0x28f44c923dafe9f0,26,35),(0x26625a56f5b267e8,27,34),(0x55f5847f3197dc,27,42),(0xf94d8731f465d84,27,44),(0xcc848885dfc1ab8,28,34),(0x15eafc5e2bfbc620,28,36),(0x58bffe99fc581c6,28,44),(0x46232793bff27a0,29,29),(0xe4d944192d1e2,29,42),(0x1995516fa9d74150,29,43),(0xbd2277169d1fd5a,29,44),(0x1fc841c63bff214,29,46),(0x19cd0cfd4d4d68c,29,52),(0x7d63a91e21e04c40,31,36),(0x1dc4cf59643414c,31,50),(0xc0c0b3d996c3906,32,44),(0x36e65434cd048bc,32,45),(0x2bf1e0d7fa9b634,33,33),(0x73e6a6288127b884,33,35),(0xb0f000fb70e00ac,33,36),(0x35174dff1b6e3840,33,45),(0xcbaf7dcf086f3a8,33,51),(0x2ed56f494fc326,34,42),(0x6c52fb66ca98384,35,38),(0x5e87b8722302c2,35,42),(0x1a7c2a85d03dc7c,36,47),(0xf116b4d3abf803e0,36,51),(0x3ba15780475874,40,43),(0x2c1e7387edeffb2,40,49),(0x22d022531fa447,42,42),(0x4bc8a14c0c995a0,42,49),(0x18ff106052b8de6,42,52),(0x80b3e3c8876211b,44,51),(0x5ebad7fa4191fe4c,45,45),(0xc65213b2660cd4a2,45,52),(0x609fe2cf4583d112,46,52),(0x66a468562e1179a,51,51),(0x4f198862658d8a5c,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11945 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11945

namespace W113Vega13.C00.N11946
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11946
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11946.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x20499b642e0796,0x1001020111000,[.raw 2 0x1f7f57f 14 0x131020132012f012e012c012b0a]⟩,⟨2,0x8c4d0f0e48530,0x1001010112000,[.raw 2 0x1f775ff 10 0x131020133012f012e06]⟩,⟨2,0x9d7ba7e0fc996,0x100102111100,[.raw 2 0x37df55f 10 0x1340130012c06012b02]⟩,⟨2,0xb87edba51b102,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x823d906822364,0x100101211000,[.raw 2 0x37ddd7f 12 0x1340131012c06012e020a04]⟩,⟨2,0x20bc95d75c602,0x100102111000,[.raw 2 0x37df57f 12 0x1340131012c06012b020204]⟩,⟨2,0xa9b30cd83e964,0x1001010211000,[.raw 2 0x1f77d7f 23 0x131020a340a2e052c0a240a220420021d0215020e0f13]⟩,⟨2,0x1fa99978bcdd8,0x1001010100112,[.raw 2 0x1f777d7 6 0x12e02012f02]⟩,⟨2,0xdc38d4288911e,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340130012c06]⟩,⟨2,0x8edf853249402,0x1001200111000,[.raw 2 0x1f7f57f 14 0x12d020132012f012e012c012b0a]⟩,⟨2,0x247fe4e024e9a,0x100120111100,[.raw 2 0x37df55f 14 0x1320131012f012e012c0a012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11946.length) := [(0xc82aac52264ac,0,14),(0x7726b5ff40457c,4,45),(0x1ba822f7625ccc,11,13),(0x5398f01cbec424,11,14),(0x28901ea7135af0,11,26),(0x494f82bf534a14,11,33),(0x73b6fd61d3e760,12,26),(0x786e98bc97464,12,33),(0xb0621a747a134,13,14),(0xcaa3d637ebf0,13,18),(0x74c1bdb45ed30c,13,45),(0x122b4a117ff1dc,13,49),(0x290be4a065af68,13,52),(0x787aa741d2a94,14,14),(0xff9cb015e74f4,14,24),(0x5d9c0424531c8,14,29),(0x6cad1ec271796,14,46),(0x36aee52d3ac6c,14,49),(0x83beefa1d002e,14,50),(0x2248a41b1ddf6a,15,49),(0x2d2ef2f2c96fa8,15,52),(0x13135a466081c,17,34),(0x79638acd15cbbc,17,36),(0x2229c605a71464,17,44),(0x1534d3a2d0f56,17,49),(0x2f6a633d5e08,18,36),(0xe1a6cef9dde22,18,44),(0x1fa99978bcdd8,18,49),(0x1fa99978bcdd8,18,50),(0x192ab270a6927e,19,49),(0x2900a8be35d758,21,34),(0x40f0ee606c7944,22,34),(0x7e528dfe881348,22,36),(0x21c10e334953b2,22,44),(0xd32d6ae202bea,22,49),(0x1fa99978bcdd8,22,50),(0xb5f87fee84ce8,23,34),(0x69822c956e5278,24,34),(0xa0957c9878578,24,45),(0x859dda8b1e09c,25,29),(0xad73c740481ec,25,35),(0x3009c31c5c22e,25,52),(0x86c723f855be8,26,33),(0x45636f0727ff64,26,35),(0xaf6439bc0e1e6,26,45),(0x3bcef82d98a00,27,34),(0xd69f844db13c,27,42),(0x145dcef39c0f2,27,43),(0x28901ea7135af0,28,34),(0xa4cb4105e0284,28,36),(0x14480f5389ad78,28,44),(0x20f57367933b4,29,29),(0x2f6fc38140744e,29,44),(0x97a069d7dfb32,29,45),(0x1fd47a82fe40e8,29,46),(0x50080c08b83a,29,49),(0x362ad56b4aff0,31,35),(0x669ee7f5573360,31,36),(0x1fa99978bcdd8,31,50),(0x771518c396010,32,35),(0xa308d20ebd650,33,33),(0x87adbe88249e48,33,35),(0x4c9a5313464ea0,33,45),(0x3f5332f179bb0,33,51),(0x1cc1b4ac6a63c,33,52),(0x53190aa32c3fc,34,39),(0x10c6971f5f00e,36,39),(0xc3d6f1882a00f2,36,52),(0x3703fa050c129,39,44),(0x4406d9f2d0a4f,42,43),(0x8c6e29d60dc3,42,44),(0x73f2f5c8fb5c,42,49),(0x5dfc27bb8283d5,43,43),(0x30333e046e554b,44,45),(0x6f9ea00f493a19,45,45),(0x296c808107c1ea,45,48),(0x65c1a8fa75eb1a,47,52),(0x4f27ffadd829c,50,51),(0x51f7a90effe0aa,50,52)]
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
theorem conclusion : AffineWireTree.Solves t11946 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11946

namespace W113Vega13.C00.N11950
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11950
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11950.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2e34dd7cf78d71b45ec,0x1001010121000,[.raw 2 0x1f7777f 12 0x1310201340133012e020208]⟩,⟨2,0x28786ba7c77c7ab9768,0x1001010121100,[.raw 2 0x1f7775f 10 0x1300201340133012e06]⟩,⟨2,0x520caf9f0fe3f7cfc90,0x110101010002,[.raw 2 0x35dddff 8 0x13302012e020304]⟩,⟨2,0x26c738cab2afc9f2504,0x110101211000,[.raw 2 0x35ddd7f 29 0x7d3401af331931192f01962d0428012702ac2332203c1e03a915012e02]⟩,⟨2,0x2c04a35f8942efc3e30,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x31274afa5de138dc9a,0x1001010101112,[.raw 2 0x1f77757 8 0x12e020304013302]⟩,⟨2,0x8c67aaca33606b2162,0x1001010200111,[.raw 2 0x1f77fd5 29 0x12e027d3401af331931192f01962d0428012702ac2332203c1e03a915]⟩,⟨2,0xff0025f46dc1d937aa,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4fe7117e9002e1fe48,0x100101011002,[.raw 2 0x37ddd7f 8 0x13502012e020a04]⟩,⟨2,0xd0b56628f9f9a27e8,0x1011011000012,[.raw 2 0x1d75ff7 10 0x12b0201350222020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11950.length) := [(0x427883aa51a82e0288,11,26),(0x2a89a37565f46cb681c,13,14),(0x856acf17ebf89e8aac,13,43),(0x3fd29c70f81e8c01e10,13,45),(0xad883d01e878353d80,13,49),(0xaf479853dee3ebb3d6c,13,53),(0x85ff91883f93e275a8,14,14),(0x2dd82778658a42a5eb0,14,16),(0xfa18a4226be835bc6c,14,20),(0x1590e77e1e34a789958,14,25),(0x1ad55dc47768dcfca48,14,26),(0x76f6a04ec97eaa3580,14,27),(0x64a0d48973c42a8e2,14,39),(0x232af8e647a2e73896,14,46),(0x7e82fbfe3e247d7490,15,39),(0x3f8125ba7766506a1e8,15,45),(0x123593ad74520954d69a,15,53),(0x17a0012c224569daefc,16,20),(0x5c9176334752c070750,16,22),(0x142b4bb589b13b99b40,16,26),(0x8a30f23835d854367c,16,32),(0x303dbb55991d2b5694,16,33),(0xed21df4240e4fe7fe9a,16,48),(0x6d7ee8b9549754b85b4,16,52),(0xd691fdc442e1d8a58c,17,34),(0x5365b1a36da8637d140,17,44),(0x4d0f06ed0d176548b14,17,46),(0x1966dbe42fc28690d90,19,29),(0x5de537c1861090c9a,19,44),(0x7959875139843eab854,19,52),(0x2b7c738b3105d16686,20,39),(0x45146378c5ba128e694,20,44),(0x73edff1d32eb2ce7cca,20,51),(0x71d130b8a3927295a4,20,53),(0x7922056df3b3a561a2,21,53),(0x793ca755bb65351107c,22,35),(0x30c32298dfaead86a98,24,35),(0x2fa422b1aebfaac2,24,39),(0x3ebe32eca197357fc44,24,46),(0x3bc983561db5edd9e0a,24,49),(0x10057d055ea32bc4ea4,24,53),(0x4635b5a8997d5f2f4ae,25,45),(0x7c516aa55074d7c0ab0,25,49),(0x9bf1fd32e8c50fa48c8,26,35),(0x9f62e341bac3dbdee6e,26,44),(0xa3f9bc83c5354d8efdc,26,46),(0x638bbf4ebad438ba4cc,26,53),(0x4da9f033fbd9c1b574,27,39),(0xd225c606227d68732c2,27,49),(0x9556313493a652ff18,28,44),(0xa9e1f9cd915986935c,29,29),(0x35169e103d6bfa0e0cc,29,36),(0x141e6647dc1aa79ff4,29,42),(0x4138afecce1e02c788,29,43),(0x22ac8e4d679508925fe,29,51),(0xbca9e762bb1ea04bb6,29,53),(0x5a7826c9514582d30a0,31,35),(0x1d844eb9f6831bdc674,32,32),(0x356084513c9599125e4,32,34),(0x42be13107d578ca9ea4,32,35),(0x14f914d0ba90cfec6ae,32,44),(0x84b59f3480c22e60c96,32,53),(0x50bbb6e8ee511fc159c,33,35),(0x18c503f9e7ee08b28e,33,44),(0x65e320605f2ff70678e,33,45),(0xc092cdbe9650cae9dfe,33,53),(0xd805138d9d8c2620c,34,38),(0xa6c7f9192ca95467d8,36,41),(0x83ed916da25a70aa6d,39,43),(0xc34c7a9115823c60f5,39,44),(0x101bdb4349a3300db94,39,51),(0x4c339dc0bdd6cce3ff,39,52),(0x813639eaf46dd9f290,40,49),(0x215581b84266bc685e,41,43),(0x312c8c5875944c80c8,41,45),(0x274df63083a56ab660,41,49),(0x1bb0a78d87bb518cdd,42,43),(0x4cf5753679ec565fa5,42,44),(0x1fa383023d50c25d433,42,51),(0xcb9a994364b835e98dc,49,49)]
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
theorem conclusion : AffineWireTree.Solves t11950 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11950

namespace W113Vega13.C00.N11951
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11951
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11951.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x994102ed863bfc,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12d0205350533052e052c0a24061f021b020d1411]⟩,⟨2,0x81f66c00e576b6,0x1001020111000,[.raw 2 0x1f7f57f 21 0x1310205350533052e052c0a24061f021b020d1411]⟩,⟨2,0xc2c9bcd13c2fe,0x1001010121000,[.raw 2 0x1f7777f 25 0x131020f350f330f2e0f2c14241221041d0218020e040d3215]⟩,⟨2,0x57f0dcac0ac1c4,0x1001010120001,[.raw 2 0x1f777fd 12 0x1330131012e060134020204]⟩,⟨2,0x1ef5f3d3c534cc,0x120101010001,[.raw 2 0x37dddfd 8 0x133020135020304]⟩,⟨2,0x19874b46f5f81c,0x1001010100112,[.raw 2 0x1f777d7 6 0x12e02012f02]⟩,⟨2,0x3f929b284930a4,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11951.length) := [(0xe46ecc8e22d9f0,3,12),(0x19ec5f4af5bc548,3,16),(0x1431865b6dcc8a0,3,36),(0x20f04a376ee1c70,9,36),(0x44577fa1356788,11,12),(0x2ecaf33bf7bbce0,11,14),(0x60daf1fe13b4e8,11,15),(0x4a530efe768bf8,11,24),(0x1a1365656618c0,11,25),(0x17389c4dec598,11,26),(0x1fcf94600149838,11,33),(0x22aa63fd0b7ee44,11,43),(0xb5d70a289d343c,11,53),(0xabd565300024c4,12,26),(0x30c1d96ff0c589c,12,33),(0x8f1a62ce342e4c8,12,45),(0x1877238a24dea9c,13,45),(0x10817de229486a,13,46),(0x1481ec8d9b29b2,13,49),(0x42e601e5790378,13,50),(0x7e2a86f2febd30,14,35),(0xba1873d94e8980,14,36),(0x5ad325506e39f0,14,43),(0x44cfb6938c2130,14,50),(0x5647da56329640,15,35),(0x45a770f1ad25d8,15,45),(0x1364b4e50a828e,15,49),(0x22aa0169e76b48,15,50),(0x1a777c6dbb05280,16,35),(0x79dd435289a4d0,16,49),(0x136fc59ed4dc8,16,50),(0x153a9942347d8c,17,44),(0x64d4dd0b67c740,18,36),(0xb7ed002ce4f454,18,49),(0x4846b3b65fe6e8,21,35),(0x105e94ab536e08,24,34),(0x1c037d1e8d6bee8,24,35),(0x3a50758eff01fc,24,46),(0x16001532cf15f18,25,35),(0x6c36cc496b9aaa,26,45),(0x3d74ce88bc5e4a,26,49),(0xe0bbf6f1a805b8,27,34),(0x34539d5e587b8,27,44),(0x8f04704526c098,27,46),(0x4da0fe12c3fa24,27,51),(0x8f657f635bff40,28,36),(0xa40d7d3608f4e8,28,44),(0x31c290a7fd3430,29,29),(0x5cfbf37a4cbd84,29,43),(0x2ed19753826d48,29,44),(0x1039989e9925de,29,46),(0x436517eaa9d990,29,51),(0xf7ae69d144a5c,29,53),(0x186c9a53745578,30,46),(0x2dafc282d3c530,31,35),(0x4cbc1cc6aecad60,31,36),(0x254bcee02700b8,31,44),(0x4c169fc2a67110,33,33),(0x480b8d4d5528608,33,35),(0x4caca06efe6340,33,44),(0x1b5a0938269f5e2,33,45),(0x16944e1b9a664,33,50),(0x9c0e29256c1f4,34,39),(0x2ea85f715dedc,34,42),(0x11e7d4bc838ee0,35,38),(0x5b098ebc5d098,36,39),(0x4cddd98ed0a4c,39,43),(0x198f0ac74b67b4,39,44),(0x1f4b05fc4d3de,39,46),(0x7dd598c4e00be,39,51),(0x7fc72c87f5552,39,53),(0x10a7f7a4987f36,40,49),(0x15b7bbef1e2114,41,49),(0x4555bac7af5ce,42,51),(0x153123a50c2216,42,53),(0x1168c2a9316c298,43,43),(0x249ffb441094ca,44,44),(0x3a5690b101a039c,44,45),(0x1f0cabc8fd8f078,44,46),(0x302d98e276c7b6a,45,45),(0x38626d456cb4244,45,53),(0x1ff33d47b469130,46,49),(0x64b11979fb2c57,49,50),(0x1d9aac9a5461073,49,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11951 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11951

namespace W113Vega13.C00.N11953
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11953
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11953.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x16a044c55621a96c,0x1001010121000,[.raw 2 0x1f7777f 10 0x1310201330202020106]⟩,⟨2,0x7ab39884c8ece24,0x1001010121100,[.raw 2 0x1f7775f 8 0x130020133020104]⟩,⟨2,0x1c7b434a6b25674,0x1001010101112,[.raw 2 0x1f77757 8 0x12e020304013302]⟩,⟨2,0x119f6d7df553554,0x1001010121010,[.raw 2 0x1f77777 10 0x1310201040133020204]⟩,⟨2,0x37211e410ea58a,0x1001010101102,[.raw 2 0x1f7775f 10 0x1340203040133020104]⟩,⟨2,0x3c6c036ddba580e,0x1001010100102,[.raw 2 0x1f777df 8 0x13402012f020104]⟩,⟨2,0xa9ea45c38fdef8c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xa53305da6784a2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xf16633c12b6de6,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11953.length) := [(0x4b9f9f62f20c794,1,19),(0x7fbb273f6ffd8c,1,33),(0x19c17fce41f62c0,1,39),(0xaea3304e8c334c,4,39),(0x58a80400bbd47b8,7,39),(0xd58445b89c04d54,11,13),(0x24a71ad1f57aa8c,11,14),(0xd372ce21f709974,11,48),(0x28b517f3aaf6a08,13,14),(0xc9b52eb817264a8,13,45),(0x77eac5161bccb24,13,53),(0x561652a2ec0003c,14,14),(0x3f5a6ead05be588,14,19),(0x1816830c9990600,14,29),(0x6559c2ded6042a0,14,31),(0x1e83cdd2fc3bfe6,15,39),(0x2f207859fb59e288,15,53),(0x3208ace8837fe60,16,22),(0x6d8fa4c64f83218,16,24),(0x20810f9559417a0,16,27),(0xce1066fb82217b4,16,29),(0x3467345d4f30b24,16,31),(0x190e6a3fed00d0e8,16,33),(0x7d15b04548bfbf0,16,43),(0xab00ca9433831ce,16,49),(0xf7b85b6884dfe0,16,53),(0x3ea5dd18bd1ab20,17,36),(0x1b44e29d02d099e0,20,35),(0x7660777dd989d28,21,53),(0xa4b0941f330323c,22,35),(0x7d15b04548bfbf0,22,44),(0xc8edc6388d1fee4,23,36),(0xf559b473b61a6e8,24,35),(0x18dfe2e3c1fd8d9e,24,52),(0x18683616b87ccc7c,25,53),(0x70e99e2ff8cffa0,26,35),(0x2c2b312fa87dc2b4,26,36),(0x1a511a3f6c55c018,26,44),(0x133f612b0d436ac0,27,35),(0xc8ab820e1e73b54,27,44),(0x48f9b633623dfb6,27,52),(0x4b9662a3a6e0d10,28,52),(0xee917690db62f54,29,29),(0x335f83bcbb3c71b4,29,43),(0x1c6143993a2bab3a,29,44),(0x24c915003f75c10e,29,45),(0x9b33db40946d36a,29,51),(0x7f40801e536d4,30,35),(0x25ee9af16421214,30,52),(0xfbefeac4dc1843e,30,53),(0x64c65de85809b4c,31,31),(0x52281259a4e416c,31,35),(0x46592ec13d8712da,31,49),(0x1cae173a83e623e2,32,44),(0xd96a97f61e4eaac,33,35),(0x4899395d31723b30,33,36),(0x1a7fe4d94d694bbe,33,44),(0x522c2a0f47d90edc,33,53),(0x23acd6b19acbf6e,34,39),(0x4113c8f88a5e1e74,34,52),(0x1d6df094d1d4908,36,38),(0x983ba5666e8cd3a,36,39),(0x4847f05df30a7ec,36,40),(0x22bab5a5a35551a,39,43),(0x5607aa2d019b925,39,44),(0x2098dba38a7b550,39,46),(0x15b112618ba1b5b,39,48),(0xe0fb25f8338cb1,39,49),(0x54141c74d90616e,41,49),(0x1bc53b4bd40d555,41,52),(0x138b638ad35df5d8,43,43),(0x78e255638aac4a1,43,45),(0x4179021d41785bc0,44,53),(0x3a0509e5f4422e9e,45,46),(0xbfcd993760161b6,45,51),(0x7b33342e846dde5,46,46),(0x2e52ecfc97c8a03,46,53),(0x948a27441d03fbf9,49,49),(0x2a968709bbe78873,49,52),(0x28e1d3c479433c,51,51),(0x3bcc1af1918b9f7,51,53),(0x19a6508dd3d0d1dc,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11953 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11953

namespace W113Vega13.C00.N11954
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11954
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11954.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1bc615cdb12101cae,0x1001020111000,[.raw 2 0x1f7f57f 19 0x131021e3519340533052e01290a210c1f3c0f]⟩,⟨2,0xab48e4eda38a5f26,0x1001010121000,[.raw 2 0x1f7777f 10 0x1310201330202020106]⟩,⟨2,0xfc1ad2021ad64bee,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x1330131012e060135020304]⟩,⟨2,0x8e8c8450a75775ea,0x1001010100102,[.raw 2 0x1f777df 8 0x13402012f020104]⟩,⟨2,0x22acb5fbe7f981e6,0x1001010100112,[.raw 2 0x1f777d7 6 0x12e02012f02]⟩,⟨2,0x1e1bd79bce62171c,0x110101010002,[.raw 2 0x35dddff 8 0x13302012e020304]⟩,⟨2,0xe28d3dd84b58762,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x24345a5593b2961e,0x1001010200111,[.raw 2 0x1f77fd5 12 0x12e020135012f012d022308]⟩,⟨2,0xd80b7e9addabecf2,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1a7075437169d472,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12d021e3519340533052e01290a210c1f3c0f]⟩,⟨2,0x345df2fc3b940d3c,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1320201350222020306]⟩,⟨2,0x80fa3b9228ba86dc,0x1001100211000,[.raw 2 0x1f5fd7f 34 0x12d0201a53501a53301d72e322c032907f22314217e1f141b1415140f0a0d049219]⟩,⟨2,0x2c701ab77bedb12c,0x110101211000,[.raw 2 0x35ddd7f 12 0x135012f012d022308012e02]⟩,⟨2,0x104fbfbf6f7e67d2,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x132020135020304]⟩,⟨2,0x33b531afed89500c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1646c0b7912fb5fa,0x110110201110,[.raw 2 0x35d7f57 10 0x1350222020306013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11954.length) := [(0x26c5479981816c9c4,3,16),(0x223bc81bf32821978,11,14),(0x1ab462f140429f45c,11,15),(0x78771278c1b3bb0f4,11,33),(0x37cd76f6708cb5a8,11,38),(0x184cf5c5e19cc6ec8,12,22),(0x44d5fb3629b592114,12,26),(0x5f15e7c77b6482f9c,12,33),(0x11f6934faf8ef2160,13,43),(0x314eea3d9aacd7f98,13,49),(0x39e4ebb49c75cd98,13,52),(0x736d1b412477f560,14,16),(0x9ca36effb2dafcc0,14,18),(0x8bc3820481194b8c,14,19),(0xd033a70ad8a87e8,14,29),(0x11e94ccdd006cda3c,14,34),(0x98841d543849448,14,41),(0x135dc757714099e30,14,43),(0x646444fda5beacb6,14,51),(0x10e40ee89ac85c950,14,52),(0x5d11b6d2a5a977190,15,45),(0x8db035b4112c7214,16,22),(0xda119de50cca4ba4,16,29),(0x30220c71e684d7a,16,39),(0x13b128af648b8b3da,16,49),(0x222f5affda8afa79c,17,36),(0xfa7c39d21cd321c0,17,44),(0x10d08bfc43054ca2,18,44),(0x36cd43ee70bdb2a2,19,48),(0x1cdaab6ec55097884,19,49),(0x2c0176a53dcd6bcac,20,35),(0x40435b72825f0694,21,35),(0x12f97e0255d6688f4,21,45),(0x151977d2a74457fe4,22,44),(0x132c209c052c7ddc,22,49),(0x5311fda7c2ce3aebc,24,35),(0x2e6bd61886b9c28f8,24,45),(0x1b2418429152c2600,24,52),(0x3eef025cb2a8f5fe0,25,45),(0x72f69019439bc598,25,49),(0x527152437c9012690,26,35),(0xbe05661d860a1162,26,45),(0xca121abab67a6800,27,52),(0x1850cda418fd21624,28,36),(0x127e0fcbef65ab678,29,29),(0x2515eb21fc7c90518,29,43),(0x3166665a70a0f0eba,29,44),(0x338e936766747daa4,29,45),(0x164296c9085c38578,29,46),(0xd3b62f6cb2b048c4,29,53),(0x31c9556097b029fc,31,31),(0x857a8fec499bf58c8,31,36),(0x2b86cccc5f23ebdde,31,49),(0x22ad10f8c74d064bc,32,35),(0x23d142dfbcdcc0e94,33,36),(0x140bb116ce6088c64,33,44),(0x66ed9168e548a780,35,38),(0x1564d6b65e7b0714,35,39),(0xa7d68a7908e3d0534,35,44),(0x50f8d22a2fd798fba,35,53),(0x7683b879a6169cfc,36,39),(0x13e4d8bf3f7135ac,38,52),(0x220405e9bdebd642,39,51),(0xa9ecba4246717f71,39,53),(0x243cbfdb511c7d73,41,49),(0xc33ab6f9c15bd68,42,52),(0xafbaca663310abc5,43,43),(0x4cfa009e184135027,43,51),(0x5dd8c4b5cca2b9832,44,45),(0x130095c4571304795,44,52),(0x33f8202901656a3ca,46,46),(0xb085b4932cfcd753,47,51),(0x283620a794d38a2da,49,51),(0xdf3841084749eaeb,50,50),(0xbec71cc96363c29fb,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t11954 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11954

namespace W113Vega13.C00.N11956
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11956
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11956.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1e0dbf4047c32d696,0x1001020111000,[.raw 2 0x1f7f57f 21 0x1310205340a2c052b0a240a22061f021b020d1411]⟩,⟨2,0xe9dd5944ae4d0a76,0x1001010121000,[.raw 2 0x1f7777f 22 0x131024134412c022914240a233021041d020d018211]⟩,⟨2,0x6652b1559cf1fb24,0x1001010100112,[.raw 2 0x1f777d7 6 0x12e02012f02]⟩,⟨2,0x183b2d51ee558cabc,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12d0205340a2c052b0a240a22061f021b020d1411]⟩,⟨2,0x214252d75c67e8ac,0x1001010101210,[.raw 2 0x1f77777 10 0x133020134012f012c06]⟩,⟨2,0x183a8908665c5bee,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0xa4fc6bf210effe6,0x110101010201,[.raw 2 0x35dddfd 10 0x134012f012c06013302]⟩,⟨2,0xcacfae269582632e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2c9a44c447ccdafa,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013402]⟩,⟨2,0x3ac919e0bc145cf2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11956.length) := [(0x89544bdae253502dc,11,14),(0x9fb73d80086816960,11,33),(0x2e7be15c2655c0cc,12,18),(0xa3a4a77327a09b214,12,33),(0x67638cb8d8bc7666a,13,45),(0x2bef4ad79d9a0ac56,13,49),(0x37f6b0d4b4978ff2,13,50),(0x1fb76122ebc760b4,14,25),(0x1602e808d79a41ac,14,36),(0x3e11fa5b7596a6,14,39),(0x13ad72a72caef95c,14,42),(0x1c1f40a67009c9a86,14,43),(0x48aca93190f7c94c0,15,35),(0x18697fcf9d6b2c90a,15,45),(0x103801203e3deffc6,15,51),(0x2541cb793a5ac82f4,16,45),(0x31a7e952c1aa17a12,16,49),(0x29ef7fa6b9da93d4,16,50),(0x5d7e61625f259352,16,51),(0x245ad2de4f3ba070c,17,35),(0x247e49634a79d17f0,17,36),(0xacc8d439ac980514,17,50),(0x31e4c8b71ff5a0a7c,18,36),(0x2f95460b74ee190e,18,44),(0x26bc741ba28aac13a,18,49),(0xf0c96925ffafaf5c,18,52),(0x8a08a2a9e9f9d06c,19,45),(0x17ac20bd5c09c856c,19,49),(0x29ef7fa6b9da93d4,19,50),(0x4cc246eb449218b6,19,52),(0x33fe6aabec70f7ddc,21,34),(0x74fdcc839904ce94,21,35),(0x8c0ce920c45440a4,22,34),(0x26f62ba9dbfe32e48,22,36),(0xbbec6b004e0ea3be,22,44),(0x76883e892faa1162,22,49),(0x38369a45a6974338c,23,35),(0x12439399c2f0dddc0,24,35),(0x1bdbcab7bc7bf684,25,49),(0x68033ace23099d1c,25,51),(0x323f806f21873ab74,26,35),(0x1f88d5c0cdf443584,26,45),(0x9b7cd735c0d562aa,26,51),(0x33babdb4fd3bb52e0,27,34),(0x265c80ed2bf52f6e0,27,44),(0x1286d755468650cd4,28,34),(0x3149bedf911a7c190,28,36),(0xf4a83181b91d70ae,28,44),(0x9db8c931d054c050,29,29),(0x8355ceafcedf9b4,29,42),(0x19e05248406a3946a,29,43),(0xfc2789c5c14dd80e,29,44),(0xbdf70374d1472f44,29,50),(0xc2207648197324454,31,36),(0xe8c39171945b880,32,34),(0xc3105dd94c20f218,33,33),(0xc1a7f3c6fa5cd3e34,33,35),(0x223ea8f17de88c530,33,36),(0x36f5fa782755ad770,33,45),(0x1cc08bbd456f26c2,34,39),(0x38e1c3d72ccddf70,34,42),(0x934e97e63536a34,35,38),(0x36df56eb657bdba4,36,39),(0x157102aa10b53ffad6,36,47),(0x13001624f80c26c67a,36,51),(0xae8ef28b7cb9a9f,39,43),(0x388fffd6a9d919ba,39,44),(0x1582896d9c82d360,39,52),(0x429c9741bce58c5f,40,49),(0x17a66f2293ff77f,42,42),(0xe7ea0179d4b30cf,42,49),(0x478b7148f4975cee5,43,43),(0x151134f312fa95ff0,43,49),(0x101020462911625d57,44,45),(0xd6d526fcc8c04b4c,44,46),(0x447393a2ba611229b,44,50),(0x50720e36f4dc49b00,44,51),(0xb5a0747477b13a42c,45,45),(0x3e836deadbec809b1,45,50),(0xc8328d0cb1cce8fb8,45,52),(0x23861f4828e13f15e,46,52),(0x8209e8d90e3a1d74,51,52)]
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
theorem conclusion : AffineWireTree.Solves t11956 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11956

namespace W113Vega13.C00.N11958
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11958
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11958.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x82cb3,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13502012b020b04]⟩,⟨2,0x37153,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302012f02]⟩,⟨2,21966,0x1001010100112,[.raw 2 0x1f777d7 6 0x12e02012f02]⟩,⟨2,96714,0x100102111000,[.raw 2 0x37df57f 8 0x13402012b020204]⟩,⟨2,0x1d4a2,0x100101211000,[.raw 2 0x37ddd7f 8 0x13402012e020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11958.length) := [(22880,0,0),(48270,0,1),(46757,0,2),(47189,0,3),(47003,0,4),(46665,0,5),(46511,0,6),(47192,0,7),(48758,0,8),(48425,0,9),(46635,0,10),(46600,0,11),(45971,0,12),(23283,1,1),(46891,1,2),(46887,1,3),(47265,1,4),(47127,1,5),(47373,1,6),(47004,1,7),(45708,1,8),(45871,1,9),(47267,1,10),(47740,1,11),(48221,1,12),(25930,1,43),(24270,2,2),(46710,2,3),(46320,2,4),(47146,2,5),(47480,2,6),(47299,2,7),(46368,2,8),(46457,2,9),(47008,2,10),(46424,2,11),(48422,2,12),(4760,2,42),(23639,3,3),(47166,3,4),(47254,3,5),(46926,3,6),(46937,3,7),(46865,3,8),(47202,3,9),(47204,3,10),(47616,3,11),(46788,3,12),(23631,4,4),(47078,4,5),(46768,4,6),(47057,4,7),(47403,4,8),(47537,4,9),(46997,4,10),(47411,4,11),(46574,4,12),(0xba9d4,4,43),(23535,5,5),(46961,5,6),(47009,5,7),(47647,5,8),(47549,5,9),(47089,5,10),(46836,5,11),(46345,5,12),(23576,6,6),(47187,6,7),(47637,6,8),(47377,6,9),(46968,6,10),(46532,6,11),(46946,6,12),(23564,7,7),(46984,7,8),(46839,7,9),(47007,7,10),(46706,7,11),(47333,7,12),(22991,8,8),(46138,8,9),(47713,8,10),(47562,8,11),(47286,8,12),(23173,9,9),(47605,9,10),(47662,9,11),(46963,9,12),(23563,10,10),(46985,10,11),(46355,10,12),(24034,11,11),(46161,11,12),(0x6af91,11,29),(0x102893,11,31),(0x560e4,11,32),(0x14cfbd,11,33),(0x5a1206,11,35),(0xe17d9,11,44),(24134,12,12),(0xde082,13,49),(0x1eba0,14,14),(0x266dd,14,35),(0x2b61d,14,51),(36073,15,31),(8110,16,31),(0x7bc2c,16,49),(58895,18,49),(0x406a7,19,49),(0x1f65b,20,46),(0xbbbd7,22,34),(75984,22,36),(0x7fe13,22,49),(34202,23,49),(0x4a2e5,24,31),(0x17e5dd,24,34),(0x4f15b,24,36),(0xb5d17,26,36),(38368,26,49),(0x96693,27,35),(0x3aaef,27,36),(0x36581,27,46),(17850,27,51),(0x21b7f,27,52),(0x4b76f,27,53),(0x204a1,28,49),(80362,29,29),(41006,29,31),(0xf2353,29,34),(0xf6687,29,36),(0x3f2b3,29,43),(86495,29,46),(0x3ee8a,29,49),(0x7e192,29,51),(0x204af,29,52),(36960,30,46),(0x20537,31,31),(63596,31,33),(0xf1576,31,34),(0x1dcbf,31,36),(0x298cb,31,44),(0x2a772,31,49),(0x1136b3,31,53),(0x70bd2,32,34),(0x160f3d,32,36),(1216,32,42),(0x3c29c,32,43),(19480,33,34),(0x8d68e,33,36),(4496,33,39),(3930,33,42),(0xde1a5,33,43),(0x2a950,33,45),(0x1ae2bd,34,43),(0x8cc34,34,47),(0x985ad,34,50),(0x459283,34,53),(0xdf76b,36,44),(0x16538f,36,50),(11100,41,49),(11672,42,48),(0x54001,43,44),(0x15751f,43,48),(0x19c095,44,45),(0x9d0a4,44,52),(0x1b9bc1,45,48),(0x204161,45,53),(0x99d3f,46,51),(0x7fd3b,47,47),(0xad423,47,52),(0x260f12,48,52),(0x56f75,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(791,![4,-37,11,-10,-13,23,20,8,17,10,16,-40,-24]),(1092,![40,-33,-8,-4,6,13,13,-2,-38,-30,13,14,19]),(352,![32,18,-40,-29,17,-19,6,18,24,-8,-13,-33,14]),(1238,![13,-8,-38,13,18,7,-8,-9,11,14,9,24,-40]),(13242,![2,2,1,-3,-1,3,-4,-2,-1,2,1,-1,1])]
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
theorem conclusion : AffineWireTree.Solves t11958 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11958

namespace W113Vega13.C00.N11959
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11959
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11959.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3b8c023ad869fe24,0x1001020111000,[.raw 2 0x1f7f57f 10 0x1310201350224020206]⟩,⟨2,0x39ad883273a66e,0x110101012001,[.raw 2 0x35dddfd 6 0x12f02013302]⟩,⟨2,0x51b759c610b58,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302012f02]⟩,⟨2,0x122c45235c784704,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013502]⟩,⟨2,0x1252921195c8089a,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d020135020204]⟩,⟨2,0x10cc2c8a7b5c2bba,0x100102111000,[.raw 2 0x37df57f 8 0x13402012b020204]⟩,⟨2,0xc1ada7fefe87930,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xa987800a8efd8ac,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x93542c3f37d1b86,0x1001010100112,[.raw 2 0x1f777d7 6 0x12e02012f02]⟩,⟨2,0x608e88a47c9f8c2,0x1001010200111,[.raw 2 0x1f77fd5 21 0x12e020a340531052f0a2b0a220620021d02101411]⟩,⟨2,0x9e4e1d94b476a1a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11959.length) := [(0x1e93764acbe40550,1,26),(0x12b5c7b5f4d003c4,1,33),(0x227f9485e0f68c1c,3,16),(0x6904768bcad4b1e4,11,33),(0x4793d226e4da9630,12,13),(0x663a74be94882b98,12,26),(0xc49dc5d8e2b5e01c,12,33),(0x9bbea929caafefe,13,45),(0x516ecbbcdc92953a,13,49),(0x2de5a16b861a7b78,14,14),(0xc22d131439048d0,14,34),(0x2d728fe7226dd6a,14,53),(0x1344b1203bcab32c,15,35),(0x6f0197af5f4fa94a,15,45),(0x98e679ec5aa466,15,49),(0xa601b7f4a70b314,15,50),(0x1fe0a430e1f88084,15,51),(0x1b25da98e37419f8,15,52),(0x1340fd5a7f7f0334,16,47),(0x301d6b4c812ab56c,16,49),(0x19a297ee3acc9ddc,17,34),(0x8d54171b9084b7c4,17,36),(0x2eeb12c9de36412c,18,49),(0x1641960ae3679d4,20,20),(0x3308296e120840,20,39),(0x18d7ab95200c2424,21,34),(0x16a3ad31f57dce34,21,44),(0x438bc026b2ed01a8,22,34),(0xcd286317c98fed0c,22,36),(0x16eca19ac72bb2c0,22,44),(0x26943c225d551678,23,34),(0xb06c46a3bfac5f0,24,35),(0x4caa04d380f8ad64,24,45),(0xafc2a4f97eee18,24,51),(0x7297f497ce4cb688,25,45),(0x452722b6cd97820,26,26),(0x3a403dffd769cc4,26,33),(0x8e9ba06f0226b7b8,26,35),(0x524ed760994a28c,26,45),(0x2c183839c6a8512,26,51),(0x2736151bf1b3e988,27,34),(0xa541c963a776d6,27,42),(0x2cb41dd93f5391d6,27,44),(0x160298297d6adc70,28,36),(0x466eb3b7f7bc5b0,29,29),(0x396b32f5826e73ce,29,45),(0xf554138494bb460,29,46),(0x1dfb260d434aa7d8,29,50),(0x9e9e4382c36ef70,29,51),(0xd14acb7358933934,31,36),(0x510ec6dc6e297ac,32,32),(0x53b66028982dbd8,32,43),(0x901c221e03fa794,33,33),(0x3e827dd43f59b8c8,33,34),(0x1c9b284ba89aba04,33,35),(0x5a3453c19bf8afcc,33,45),(0x36f535bc280a02a8,33,49),(0x47071b5b54a514b4,33,52),(0x56bc0efd86ef59e,34,38),(0x3a2314703c7336e,34,39),(0x563bbd429b8e3ce,35,38),(0x22eef4f6b6392ce,35,40),(0x2eeabf53b97d672,36,38),(0x4d83c2f93b0c16,36,39),(0x295b90a127d81ea,36,40),(0x4885f41801a0f62,39,44),(0x955d060bcbccd,42,42),(0x31aec8e13d9adc,42,44),(0x46c7bd30e58cebf,42,53),(0x6937266396d348f5,43,43),(0x612c9c33c8f6f574,44,45),(0x8a42b5878256a568,44,50),(0x6d96cd489dc472b6,44,51),(0x158b738797e38563,46,46),(0x1e0c2d0d37e4b920,47,47),(0x81f6f927314b422,47,49),(0x36cca9d0bce95766,47,52),(0x1cb550fa8cdefc07,49,49),(0x4d5eec3bf949996d,49,50)]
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
theorem conclusion : AffineWireTree.Solves t11959 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11959

namespace W113Vega13.C00.N11962
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11962
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11962.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1cfd1d748,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x1e888bab0,0x1001010110002,[.raw 2 0x1f775ff 8 0x133020131020304]⟩,⟨2,0x1275c93f4,0x1001010111200,[.raw 2 0x1f7757f 6 0x13002013102]⟩,⟨2,0xd52d7a5a,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12d020131020704]⟩,⟨2,9352,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x46c78,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1ed2c,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11962.length) := [(0x161e58,1,13),(0x1567b0,1,16),(0x71f8d1230,1,50),(0x12c8e84a4c,3,3),(0xae0c57304,3,13),(0x33cd8de4,3,14),(0x18cd129de2,3,50),(0x30a767e26a,4,45),(0x8a814773c,7,31),(0x141619243e,7,49),(0x5349b4428,11,13),(0x371efc5f8,11,33),(0x90cce7290,11,48),(0x9be1f7e4a,11,50),(0xc4c789c0,13,14),(0x5ec4e3fc,13,29),(0x90c6a1fe8,13,35),(0x29814f90c,13,43),(0x2b05436ea,13,45),(0x4dc9af16,13,49),(0x4cdc70c,15,35),(0x23d586a26,15,45),(0xe376d0,16,22),(0x1c68008,16,33),(0x1f9b1b69c,16,35),(0xb03662c,18,48),(0x56cd464,19,50),(0x9ea69048,20,45),(0x2acf60,21,36),(0x47a8cf18,21,45),(0x238a908,22,51),(0xd3a4690,24,34),(0x768c92b28,24,35),(0x17b3f5bc0,24,36),(0x33e8b428,24,39),(0x6363d40be,24,45),(0x5012a53cc,24,51),(0x1fe94e558,25,35),(0x8b38cd0,25,36),(28056,25,39),(0x1ce1818dc,25,45),(0x45ad864,25,49),(0x5a48f43d8,26,35),(0xf4ef530,27,39),(0x1840d0310,27,51),(0xb2323780,29,29),(0x4f31b649c,29,36),(0x24db564,29,43),(0x24db564,29,44),(0x2b9e0974,30,31),(0x901ae5c,30,39),(0xe6cb4c9c,30,51),(0x5b98b204,31,31),(0x2fa71ca58,31,36),(0x237f260,31,44),(0x18d386a38,31,50),(0x6ceaa0c6,31,51),(0x1567b0,32,34),(0x8df12d8,32,36),(0x44570b4,32,49),(0x1bb2fd55c,33,43),(0xb1b4d28,34,44),(0x1aafc598,34,50),(0x91996794,35,38),(0x316f4e1a,35,40),(0x11004edae,35,41),(0x3ac50c5c6,36,50),(0x161181e8,39,51),(0x684e733f,43,45),(0x4a1edf012,43,48),(0x4e713f42f,43,50),(0x2a84c2d8b,44,45),(0x374bdc,44,49),(0x1163c7127,45,46),(0x1d05c73e,45,50),(0x19a47ac02,45,51),(0x358338,46,51),(0x39d3af624,47,50),(0x90745365b,48,49),(0xb56fb5e8f,49,50),(0x235ae1c1c,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11962 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11962

namespace W113Vega13.C00.N11964
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11964
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11964.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x565d1,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,28248,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x33b9c,0x1001010111200,[.raw 2 0x1f7757f 6 0x13002013102]⟩,⟨2,0x253af,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12d020131020704]⟩,⟨2,65605,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013102]⟩,⟨2,81351,0x110210001110,[.raw 2 0x35f7f57 14 0x13402012f012e012d012c012b0a]⟩,⟨2,29262,0x110211000111,[.raw 2 0x35f5fd5 8 0x131020704012d02]⟩,⟨2,9192,0x110101000211,[.raw 2 0x35ddff5 6 0x13102013002]⟩,⟨2,68234,0x110201000111,[.raw 2 0x35fdfd5 8 0x13102012d020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11964.length) := [(8589,0,0),(17269,0,1),(17415,0,2),(17576,0,3),(17440,0,4),(16913,0,5),(17182,0,6),(17313,0,7),(16888,0,8),(17571,0,9),(16994,0,10),(17722,0,11),(17566,0,12),(8832,1,1),(17344,1,2),(17921,1,3),(17729,1,4),(16250,1,5),(17093,1,6),(16984,1,7),(16354,1,8),(17587,1,9),(16853,1,10),(18515,1,11),(18113,1,12),(8528,2,2),(17083,2,3),(17157,2,4),(17412,2,5),(17311,2,6),(17076,2,7),(17491,2,8),(16928,2,9),(17509,2,10),(17054,2,11),(17173,2,12),(0x1b3fdd,2,35),(8756,3,3),(17600,3,4),(17048,3,5),(16932,3,6),(16569,3,7),(16999,3,8),(16605,3,9),(17262,3,10),(17417,3,11),(17996,3,12),(0x142122,3,36),(55986,3,40),(0x4559a6,3,43),(8829,4,4),(16982,4,5),(16985,4,6),(16719,4,7),(16913,4,8),(16870,4,9),(17144,4,10),(17587,4,11),(17946,4,12),(0x284900,4,45),(8759,5,5),(17668,5,6),(18246,5,7),(17506,5,8),(18230,5,9),(17185,5,10),(17109,5,11),(16406,5,12),(8684,6,6),(17473,6,7),(17648,6,8),(17232,6,9),(17414,6,10),(16747,6,11),(16791,6,12),(8708,7,7),(18232,7,8),(16773,7,9),(17807,7,10),(16050,7,11),(16441,7,12),(0x46904,7,52),(8744,8,8),(18236,8,9),(17172,8,10),(17076,8,11),(16404,8,12),(8018,9,9),(17943,9,10),(15973,9,11),(16871,9,12),(8534,10,10),(17418,10,11),(16942,10,12),(0x21748c,10,45),(8602,11,11),(18207,11,12),(48130,11,14),(11039,11,22),(0xa6673,11,29),(0x118e95,11,35),(0x1c50d2,11,47),(0x46b85c,11,48),(0x163d67,11,51),(9284,12,12),(19385,13,13),(0x1ce13b,13,35),(0x4a545,13,43),(0x8f4ed,13,45),(0x314b5,13,52),(7544,14,45),(0x6da9a,15,35),(18055,18,47),(0x1aaa8,19,47),(0x98808,22,36),(0x4febc,23,35),(0x62e21,25,47),(59133,25,48),(0x26375,25,52),(0x127988,26,35),(510,26,40),(22180,26,43),(0x39475,27,36),(0x1d866,27,52),(60765,28,36),(0x53417,29,36),(0x5a51d,29,43),(0x7fc20,29,45),(38532,29,47),(0x3345b,29,52),(0x31a86,30,35),(10789,30,52),(0xbec17,31,34),(0x79006,31,35),(0x9d91a,31,36),(0x499be,31,44),(58617,31,47),(0x114f49,31,50),(0xa4351,31,52),(16973,32,52),(0x1ded42,33,35),(0x5f33d,33,36),(0x2c5cb,33,52),(0xe262b,34,34),(0x2ab022,34,45),(36051,35,38),(70364,35,39),(9755,35,40),(0x220c8,35,42),(0xc7020,36,47),(53345,36,49),(0x1e2150,36,51),(22081,39,50),(32720,40,48),(21671,40,50),(5369,42,50),(98248,43,47),(0x22f9af,43,48),(0x247796,44,45),(0x819ab,44,46),(30542,44,50),(19324,44,52),(7252,45,46),(0x3683b3,45,48),(0x29e914,45,50),(0xd2d31,47,47),(0x3d785,47,51),(0x1c5fa0,48,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(825,![9,30,-2,21,20,-26,-15,-28,-26,-15,-9,28,40]),(24542,![1,1,-1,3,2,0,2,4,0,-3,-3,-2,-1]),(142,![12,20,-10,-12,-4,18,-6,-24,18,-40,16,-27,2]),(37076,![3,-2,4,2,-4,0,-1,0,0,0,-1,-2,3]),(3569,![0,3,2,-4,1,0,-4,3,0,1,-3,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t11964 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11964

namespace W113Vega13.C00.N11965
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11965
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11965.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x54362,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,32572,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,32647,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013102]⟩,⟨2,0x1f10d,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12d020131020704]⟩,⟨2,2207,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x31262,0x1001010111200,[.raw 2 0x1f7757f 6 0x13002013102]⟩,⟨2,0x1af0b,0x1001012110001,[.raw 2 0x1f775fd 8 0x134020704013302]⟩,⟨2,59168,0x110102001110,[.raw 2 0x35dff57 8 0x133020134020704]⟩,⟨2,40506,0x110101000211,[.raw 2 0x35ddff5 6 0x13102013002]⟩,⟨2,49064,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1340201330222020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11965.length) := [(5308,0,0),(10342,0,1),(9340,0,2),(9388,0,3),(10369,0,4),(9350,0,5),(9311,0,6),(8757,0,7),(9324,0,8),(10189,0,9),(9871,0,10),(10887,0,11),(10911,0,12),(97258,0,35),(0x223399,0,36),(4898,1,1),(8758,1,2),(9830,1,3),(10575,1,4),(9822,1,5),(9643,1,6),(9601,1,7),(9645,1,8),(10332,1,9),(9667,1,10),(9931,1,11),(10605,1,12),(4799,2,2),(8566,2,3),(10500,2,4),(10615,2,5),(10522,2,6),(10174,2,7),(10523,2,8),(10335,2,9),(8254,2,10),(9491,2,11),(9960,2,12),(4746,3,3),(10602,3,4),(10017,3,5),(10078,3,6),(9160,3,7),(10089,3,8),(10621,3,9),(9864,3,10),(9819,3,11),(9918,3,12),(0x8b860,3,44),(4567,4,4),(9213,4,5),(9288,4,6),(9018,4,7),(9280,4,8),(9348,4,9),(10811,4,10),(0xc6805,4,11),(10465,4,12),(0x68d31e,4,45),(4970,5,5),(10025,5,6),(9891,5,7),(10008,5,8),(9674,5,9),(10232,5,10),(9350,5,11),(9434,5,12),(5011,6,6),(9947,6,7),(10044,6,8),(9708,6,9),(10260,6,10),(9386,6,11),(9480,6,12),(3547,7,7),(9936,7,8),(10457,7,9),(10780,7,10),(9394,7,11),(10625,7,12),(39279,7,29),(0xd56e2,7,31),(0x1af49e,7,34),(0x25aa15,7,35),(0x57e85,7,46),(70659,7,47),(5023,8,8),(9711,8,9),(10250,8,10),(9424,8,11),(9476,8,12),(4677,9,9),(10566,9,10),(9822,9,11),(9257,9,12),(4896,10,10),(9528,10,11),(9113,10,12),(0x134600,10,45),(5106,11,11),(11243,11,12),(0x5c99d,11,13),(0x2fa2a,11,29),(0x25050a,11,47),(0x5211c4,11,48),(4965,12,12),(0x78d16,12,35),(40481,13,25),(0x14bea3,13,35),(0x3d083,13,43),(0x4cda3,13,45),(0xbec96,15,35),(0x5c975,19,35),(0x539ce,21,35),(13882,22,36),(0x12e06b,24,34),(0x3a6b2,25,35),(4560,25,40),(74840,25,43),(84973,25,47),(0x2b602,26,36),(5182,26,40),(78519,26,43),(0x5735e,27,36),(0x2b55e,29,36),(1021,29,40),(89606,30,47),(44129,31,32),(35235,31,35),(19707,31,48),(0x122fed,31,50),(0x12efe8,33,35),(0x2be02,33,36),(0x37d7f,34,36),(15886,34,38),(64060,34,39),(38890,34,40),(77778,34,44),(0x15f66a,34,45),(0x5ab27,34,50),(0x74201,34,52),(14562,35,41),(0x19c0b8,35,46),(0x9bab6,35,49),(0x12cd57,36,47),(14852,39,48),(3279,40,43),(20192,40,48),(0x92805,43,45),(0x122516,43,47),(0x296ddc,43,48),(0x45ade,43,52),(0x161448,44,45),(0x1cc4fc,45,48),(0x211072,45,50),(0x78052,45,52),(0x8d252,47,47),(0x48f2a,47,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(332,![18,21,0,17,14,-22,-22,-20,-22,-15,-8,26,40]),(37,![22,-4,-15,9,22,0,0,40,0,-8,-23,-6,-4]),(7115,![1,1,2,-3,-1,1,1,-1,1,-4,-3,-4,3]),(50,![6,-2,-31,-40,26,-1,-1,-16,-1,26,-4,1,6]),(320,![8,-40,30,-16,-35,11,11,2,11,1,-8,-13,7]),(255,![20,14,25,26,-20,-25,-25,-23,-25,-18,25,-10,40]),(64,![9,4,24,10,1,-7,-7,40,-7,-12,-7,17,-14]),(35504,![1,3,1,-2,-2,1,1,-3,1,-3,2,2,-4]),(328,![40,-5,21,-26,-1,-12,-12,4,-12,-6,-22,24,27]),(65339,![3,3,-4,1,2,-2,-2,-1,-2,1,2,1,1]),(262,![27,27,-40,11,19,-15,-15,-8,-15,10,25,8,6]),(672,![2,33,40,20,-33,-9,-9,-10,-9,-31,31,24,-24]),(4,![18,4,-4,7,2,4,4,40,4,-10,-5,-6,-18])]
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
theorem conclusion : AffineWireTree.Solves t11965 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11965

namespace W113Vega13.C00.N11968
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11968
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11968.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3b287,0x1001010111200,[.raw 2 0x1f7757f 6 0x13002013102]⟩,⟨2,49416,0x110101000211,[.raw 2 0x35ddff5 6 0x13102013002]⟩,⟨2,34313,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013102]⟩,⟨2,73371,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12d020131020704]⟩,⟨2,507,0x1002100111000,[.raw 2 0x1fdf57f 10 0x12d0201320131013006]⟩,⟨2,0x25285,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,0x1dbb8,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x1a9ad,0x100102111100,[.raw 2 0x37df55f 10 0x1340131013006012b02]⟩,⟨2,0x1da65,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201340131013006]⟩,⟨2,30777,0x110101211000,[.raw 2 0x35ddd7f 8 0x134020a04012e02]⟩,⟨2,28162,0x112011000011,[.raw 2 0x35f5ff5 10 0x1320201310130012d06]⟩,⟨2,36743,0x111021000011,[.raw 2 0x357dff5 8 0x132020130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11968.length) := [(6494,0,0),(12789,0,1),(11874,0,2),(10962,0,3),(11205,0,4),(11583,0,5),(12544,0,6),(12919,0,7),(11544,0,8),(11845,0,9),(12394,0,10),(12975,0,11),(11612,0,12),(6528,1,1),(12593,1,2),(11279,1,3),(11090,1,4),(11482,1,5),(12977,1,6),(12704,1,7),(11109,1,8),(11688,1,9),(12779,1,10),(12700,1,11),(11521,1,12),(27756,1,24),(5487,1,40),(0x805d7,1,45),(68158,1,46),(0x8a828,1,48),(92808,1,51),(6651,2,2),(12624,2,3),(11719,2,4),(11693,2,5),(12958,2,6),(11643,2,7),(11319,2,8),(11536,2,9),(13100,2,10),(11697,2,11),(11856,2,12),(6709,3,3),(12881,3,4),(12504,3,5),(11561,3,6),(11039,3,7),(12669,3,8),(12166,3,9),(11912,3,10),(11123,3,11),(12474,3,12),(0xd70a6,3,15),(0xb5f08,3,33),(0x4214a9,3,34),(0x35f49,3,44),(0x53500,3,51),(6458,4,4),(12615,4,5),(11132,4,6),(11566,4,7),(12846,4,8),(12641,4,9),(11329,4,10),(11552,4,11),(12585,4,12),(0x4e652f,4,45),(0xcf109,4,46),(6140,5,5),(11512,5,6),(11871,5,7),(12392,5,8),(12614,5,9),(11608,5,10),(11846,5,11),(12471,5,12),(6519,6,6),(12537,6,7),(11042,6,8),(11644,6,9),(12878,6,10),(12601,6,11),(11531,6,12),(6414,7,7),(11429,7,8),(12071,7,9),(12085,7,10),(12514,7,11),(11759,7,12),(6763,8,8),(12185,8,9),(11505,8,10),(11837,8,11),(12645,8,12),(6280,9,9),(11343,9,10),(11548,9,11),(12323,9,12),(6464,10,10),(12341,10,11),(11556,10,12),(0x15308b,10,36),(6201,11,11),(11687,11,12),(6175,12,12),(0x28440,12,13),(0x3c8da,12,33),(0x1dc36,12,47),(0x3e4d5,13,35),(48192,13,43),(1773,13,51),(0x77494,14,35),(78069,15,35),(0x288bb,15,52),(204,16,26),(0x40a24,16,36),(51008,16,47),(0x1cb2b,16,48),(0x2428a,22,34),(0x2132b,22,35),(0x11715d,22,36),(67647,24,52),(439,25,39),(0x44397,25,43),(0x6e7bf,25,45),(0x30af1,25,51),(0x492d6,26,35),(32442,26,45),(0x19c9a,26,51),(0x58522,29,35),(40279,29,45),(75283,29,46),(0x4512a,29,52),(0x35fa9,31,34),(0x207c3,31,36),(0x4a13b,32,36),(52194,32,46),(0x8a0b1,32,52),(0x6314a,33,35),(0xbcb93,33,36),(0x7b9a0,33,52),(0x257251,34,35),(23276,34,36),(2002,34,39),(0x42d07,34,43),(47402,34,46),(0x312908,34,48),(0xcaa14,34,52),(76742,35,47),(0xb7c15,35,48),(0x2c04d8,35,49),(0x17a34c,35,50),(0x11fe3d,36,49),(0x26abe7,36,50),(0xf8244,43,51),(0xf50af,44,45),(0x1402f9,44,46),(0x575e9,44,52),(0x12b234,45,48),(0x6671f,45,51),(0x1ab78,47,52),(0x245ff,48,52),(71965,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(47725,![2,4,-1,2,3,-2,-1,-2,-2,-2,-1,3,3]),(52,![19,-1,-40,-27,2,1,-9,21,2,14,-18,13,3]),(2797,![4,13,12,-7,-7,-5,16,16,-40,15,3,1,-6]),(62878,![3,1,1,2,4,-2,1,-1,-2,-1,-2,0,1]),(995,![13,4,-40,-8,6,1,9,0,1,-2,7,-13,9]),(1188,![5,8,14,-1,1,23,7,-21,23,-40,-2,-29,-12]),(349,![36,39,15,-35,-40,-24,36,20,-24,-29,32,28,-24])]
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
theorem conclusion : AffineWireTree.Solves t11968 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11968

namespace W113Vega13.C00.N11970
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11970
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11970.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1a22f88d,0x1001010111200,[.raw 2 0x1f7757f 6 0x13002013102]⟩,⟨2,0xd02434b,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3010f80,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d020132020204]⟩,⟨2,0x2f976b8,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12d021e3405321e2c01290a24161f3c0d]⟩,⟨2,0x27d9e15,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013102]⟩,⟨2,0x361cdf4,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0x3a3311f,0x110211000111,[.raw 2 0x35f5fd5 17 0x1e3405321e2c01290a24161f3c0d012d02]⟩,⟨2,0x1600199,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,0x398692d,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11970.length) := [(0xefc38,0,0),(0xc3fc20d,0,1),(0x1df290,0,2),(0x1df75f,0,3),(0x1df902,0,4),(0x1df854,0,5),(0x1df928,0,6),(0x1df8d8,0,7),(0x1df882,0,8),(0x1df8b1,0,9),(0x1df878,0,10),(0x1df761,0,11),(0x1df7f4,0,12),(0xefec8,1,1),(0x1df9d5,1,2),(0x263396e1,1,3),(0x1df95c,1,4),(0x1df630,1,5),(0x1df90b,1,6),(0x1df505,1,7),(0x1df634,1,8),(0x1df66a,1,9),(0x1df5e3,1,10),(0x1df900,1,11),(0x1dfc10,1,12),(0xfa3b31d,1,47),(0xefcfc,2,2),(0x1df7d4,2,3),(0x1df3f5,2,4),(0x1df8a6,2,5),(0x1df6cd,2,6),(0x1df90b,2,7),(0x1df8c4,2,8),(0x1df76c,2,9),(0x1df8ed,2,10),(0x1df7c0,2,11),(0x1df870,2,12),(0x6b724da6,2,36),(0xefb06,3,3),(0x1df68c,3,4),(0x1df7de,3,5),(0x1df59d,3,6),(0x1df88d,3,7),(0x1df7c6,3,8),(0x1df728,3,9),(0x1df7f3,3,10),(0x1df694,3,11),(0x1df6b6,3,12),(0x180b73a3,3,16),(0xb4568fa,3,29),(0xca04426,3,32),(0x31b456d4,3,33),(0x5173faed,3,34),(0x34022e1b5,3,36),(0xf2f6eb8,3,44),(0xefd0b,4,4),(0x1df849,4,5),(0x1df60c,4,6),(0x1df8ad,4,7),(0x1df808,4,8),(0x1df844,4,9),(0x1df60b,4,10),(0x1df7c4,4,11),(0x1df7f1,4,12),(0x1a0541348,4,45),(0xefb3d,5,5),(0x1df867,5,6),(0x1df617,5,7),(0x1df656,5,8),(0x1df687,5,9),(0x1df824,5,10),(0x1df793,5,11),(0x1df821,5,12),(0xefa34,6,6),(0x1df936,6,7),(0x1df87d,6,8),(0x1df898,6,9),(0x1df601,6,10),(0x1df670,6,11),(0x1df4b2,6,12),(0xefa9d,7,7),(0x1df632,7,8),(0x1df647,7,9),(0x1df84d,7,10),(0x1df7f0,7,11),(0x1df89f,7,12),(0xefb2b,8,8),(0x1df683,8,9),(0x1df84b,8,10),(0x1df7a7,8,11),(0x1df82d,8,12),(0xefb71,9,9),(0x1df82e,9,10),(0x1df744,9,11),(0x1df860,9,12),(0xefb77,10,10),(0x1df6e3,10,11),(0x1df3ea,10,12),(0xefb5e,11,11),(0x1df69f,11,12),(0xef9a3,12,12),(0x90d5b41,13,51),(0x14362b8b,14,51),(0x2facf9e5,15,35),(0x1155a137,15,45),(0xb3b98e,16,23),(0xf978ed,16,31),(0x32e854,16,43),(0x2aa31bc,16,46),(0x1710fb99,17,36),(0xf1b7360,22,35),(0x1dcfd728,22,36),(0x9d9723b,22,51),(0x1ede8839,23,35),(0x1dab16e9,24,45),(0x6fd58b5,24,51),(0xdcb5035,24,53),(0x21dfcf7,25,29),(0x2453a9b,25,34),(0x2d01e580,25,45),(0x4ba63a5,25,52),(0x3e03a157,26,35),(0x4f53cf5,26,51),(0x232c133d,27,35),(0x25474f2f,27,36),(0x36e08d7,28,35),(0x4bc17e1,28,36),(0x41a21fe,28,45),(0x9a6e2a4,29,43),(0x12c0f2e8,30,35),(0x595057dd,31,36),(0xa79bb5a,31,51),(0xe4eb764,31,53),(0x7913aea,32,36),(0x17560d59,32,45),(0x4d29b63,32,46),(0x66bfa1b8,33,35),(0x275d3417,33,51),(0x2838dd0,34,39),(0x12d2d72b,34,48),(0xceff8a,35,41),(0x2141fb,35,42),(0x8302e201,35,44),(0x1383261a,36,46),(0x1097954e2,36,49),(0x8296e5,38,45),(0x1f6f1,39,40),(0x1f924,39,52),(0x18ed2db,39,53),(0x453405,40,53),(0x3a70e78e,43,50),(0x12fe5dff,43,51),(0x9169088,43,52),(0xcf3fc5f,44,45),(0x1428dbd8,45,45),(0xcdd1f88,45,47),(0x5325386d,45,51),(0x43095bbc,45,53),(0x3c1a30a6,46,53),(0x176b710c,47,51),(0x28a1fbbb,48,51),(0x3427fd7a,50,51),(0x5d229107,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x10bb2b7,![0,4,1,0,4,-2,1,-3,-2,-2,-2,1,3]),(0x1db76,![1,-40,-11,-4,-40,17,-7,26,17,17,17,-9,-32]),(0xc5a7b,![6,-6,40,30,3,1,-12,-8,1,1,-22,9,-30]),(0x9f60e4,![1,0,1,1,2,-2,1,-3,-2,-2,0,1,4]),(0x3c97a,![14,-2,14,9,24,-18,9,-31,-18,-18,2,13,40]),(0x41eac7d,![4,1,-4,-1,2,-1,-1,2,-1,-1,1,-3,1]),(0x4c0fe,![12,0,-8,-16,-33,18,-40,25,18,15,-4,-7,-25]),(0x1c390a,![9,10,-40,-25,2,-3,15,4,-3,9,3,-6,13])]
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
theorem conclusion : AffineWireTree.Solves t11970 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11970

namespace W113Vega13.C00.N11971
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11971
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11971.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x51b6f,0x1001010111200,[.raw 2 0x1f7757f 6 0x13002013102]⟩,⟨2,0x2325a,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,52051,0x110101000211,[.raw 2 0x35ddff5 6 0x13102013002]⟩,⟨2,20053,0x110101002011,[.raw 2 0x35ddff5 6 0x13502013002]⟩,⟨2,0x2d7d4,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,66754,0x110211000111,[.raw 2 0x35f5fd5 17 0x1e3405321e2c01290a24161f3c0d012d02]⟩,⟨2,79752,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,43047,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,1007,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12d021e3405321e2c01290a24161f3c0d]⟩,⟨2,64487,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013102]⟩,⟨2,7860,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11971.length) := [(1536,0,0),(3233,0,1),(2820,0,2),(3493,0,3),(2763,0,4),(3031,0,5),(2968,0,6),(3198,0,7),(3093,0,8),(3146,0,9),(3315,0,10),(3262,0,11),(2902,0,12),(0x383f18,0,35),(1628,1,1),(2845,1,2),(3275,1,3),(3242,1,4),(2930,1,5),(3283,1,6),(2907,1,7),(2932,1,8),(2983,1,9),(3190,1,10),(3261,1,11),(3093,1,12),(0x24885,1,47),(1646,2,2),(1410,2,3),(2420,2,4),(3643,2,5),(2995,2,6),(3318,2,7),(3599,2,8),(3469,2,9),(2621,2,10),(2770,2,11),(3086,2,12),(1031,3,3),(2283,3,4),(3363,3,5),(2850,3,6),(3400,3,7),(3336,3,8),(3457,3,9),(3153,3,10),(3458,3,11),(3416,3,12),(0x51113,3,16),(0xab43f1,3,36),(0x206323,3,44),(864,4,4),(3599,4,5),(2977,4,6),(3419,4,7),(3628,4,8),(3559,4,9),(3147,4,10),(3294,4,11),(2759,4,12),(0x42f528,4,45),(1448,5,5),(3155,5,6),(2942,5,7),(2849,5,8),(2804,5,9),(3000,5,10),(2967,5,11),(3129,5,12),(1774,6,6),(2680,6,7),(3210,6,8),(3098,6,9),(3072,6,10),(3233,6,11),(2868,6,12),(1626,7,7),(2988,7,8),(3006,7,9),(3069,7,10),(2764,7,11),(3212,7,12),(0x3bdac,7,45),(1415,8,8),(2865,8,9),(3026,8,10),(2981,8,11),(3178,8,12),(1398,9,9),(3116,9,10),(3057,9,11),(3139,9,12),(1580,10,10),(3163,10,11),(3223,10,12),(0x691bf,10,51),(1596,11,11),(3092,11,12),(1452,12,12),(7522,13,43),(62412,13,53),(0x63f1a,15,35),(0x518b1,15,53),(22976,16,25),(0x5a1a9,16,48),(9506,20,51),(50976,21,35),(0x66f58,22,36),(0x1ad5e,22,51),(0x24700,24,36),(0x418cd,24,45),(43076,24,51),(13111,25,32),(0x6e455,25,35),(0xee0cf,25,45),(0x43178,25,52),(93,26,39),(66380,26,51),(0x646d0,27,36),(0x18dac,28,36),(0x3a7d5,29,43),(0x44567,29,51),(0xa9572,30,35),(0x419f8,30,36),(3990,30,46),(0x1dbbe,30,52),(0x3fc0f,31,35),(0x2718b,31,36),(52411,31,45),(0x2c4a1,32,36),(0xcb122,32,45),(0x1a5a1,32,46),(45272,32,51),(0x1d6f6d,33,35),(0x1b8ae,33,36),(1540,33,39),(0x5ca81,33,51),(0x66955,33,53),(0x8badd,34,36),(16714,34,39),(0x2b27fc,34,48),(22616,35,41),(0x120bdb,35,44),(0x75eeb,35,46),(0x161ca0,35,49),(0x1fad46,35,50),(0x5f2ef2,36,49),(5013,39,44),(7011,39,47),(9451,39,52),(0x510b2,43,50),(0xe0e23,43,51),(0x7ef00,43,52),(0x82176,44,45),(76948,44,46),(9052,44,48),(72365,45,47),(0x9924d,45,48),(0x8c072,45,51),(0x11bb94,48,51),(0x3df52,51,52),(0x25a07,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(993,![12,1,7,23,40,-18,12,-15,-18,-18,1,2,10]),(475,![13,-11,40,37,-6,5,-39,-1,5,1,-9,-8,-32]),(884,![19,2,-40,26,-6,-8,-29,24,-8,4,14,7,15]),(1183,![18,6,-40,-32,3,1,8,-5,1,1,-3,6,17]),(0x18e1f,![1,0,-3,-1,1,0,0,3,0,0,1,-4,0]),(812,![20,17,-40,12,25,-13,24,-25,-13,-13,7,18,12]),(659,![0,2,-7,-26,-24,-9,8,32,-9,-9,13,40,4]),(33768,![1,2,4,3,2,-1,0,-2,-1,-1,-4,1,0]),(719,![3,10,-15,2,-14,-7,24,-17,-7,-1,12,40,-18])]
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
theorem conclusion : AffineWireTree.Solves t11971 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11971

namespace W113Vega13.C00.N11975
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11975
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11975.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1af036a640454,0x110201000110,[.raw 2 0x35fdfd7 12 0x13602012f012e012d020708]⟩,⟨2,0x26d1edbd51bac,0x110101000210,[.raw 2 0x35ddff7 10 0x136020130012f012e06]⟩,⟨2,0x9ed6c3414710,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402013202]⟩,⟨2,0x885c2b54bbc0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,0x22c86e9d1450,0x1001210111001,[.raw 2 0x1f7757d 12 0x12f012e012d020708013602]⟩,⟨2,0x184b4e0242f58,0x1001010111200,[.raw 2 0x1f7757f 6 0x13002013102]⟩,⟨2,0x54bad52a6038,0x120100111100,[.raw 2 0x37df55f 12 0x1360130012f022208012b02]⟩,⟨2,0x158a2896c1c08,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0xcc7ec00ecc20,0x112011000011,[.raw 2 0x35f5ff5 10 0x1320201310130012d06]⟩,⟨2,0x10f7482d58950,0x111021000011,[.raw 2 0x357dff5 8 0x132020130022404]⟩,⟨2,0x7aa8c257dee8,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013402]⟩,⟨2,0x2a531b4c6d58,0x110201000111,[.raw 2 0x35fdfd5 8 0x13102012d020704]⟩,⟨2,0xe8a56ce5c458,0x1001200111000,[.raw 2 0x1f7f57f 23 0x12d0205330532052e052c0a24041f021b020f020d1413]⟩,⟨2,0x76a623f148a0,0x1001100112000,[.raw 2 0x1f5f5ff 6 0x12d02013502]⟩,⟨2,0x8491ad77d7b0,0x120101011001,[.raw 2 0x37ddd7d 12 0x12f0201360130012b022208]⟩,⟨2,0x4954a8c141b0,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11975.length) := [(0x126af91c525c0,1,13),(0xf9ad9d9206aa4,1,47),(0xd8fe728e8a592,1,53),(0x7e7c82613a514,3,45),(0x12e947b6639530,10,36),(0x1648d140de8350,11,47),(0x1c277f05c5bf8,13,13),(0x65ad7dd67950,13,26),(0x9ac374fe440f8,13,35),(0xc62cb18592c78,13,45),(0x806eddebc6a76,13,53),(0x544bd879a540,15,36),(0x7f9b4c54452c0,16,35),(0xfc57a10eb050,16,43),(0x3a0c205d5848a,16,53),(0x1481fe5a787a0,17,45),(0x141fafec6fb4c,18,54),(0x51153d3fa26b0,19,35),(0xe91086857688,21,35),(0x3a14d77f629f8,22,35),(0x3f3738d21938,22,48),(0x1736e9553a7000,24,34),(0x276ff49c9718,24,40),(0x16e59e9b2f608,24,51),(0x490ff2722f568,25,35),(0xc00b23eca57b8,25,45),(0x19d6adb9deb14,25,47),(0x6cda638562a90,25,54),(0x27bea1abb58c8,29,52),(0xb84b58202310,30,36),(0x1d46426cf519c,31,47),(0x6abb25cd056e0,31,48),(0x3446a3cebc1a0,32,35),(0xf22486f7168b0,32,36),(0xa6b1e0fbd3a38,32,45),(0x1f4e9b1181640,32,50),(0x13a41648217a80,33,35),(0x4c1eef7a33a70,33,36),(0x9b6e69362950,34,40),(0x1459dd643df680,34,46),(0xd3f2b68098514,34,47),(0x45bf62fa87430,34,48),(0x4edb625497190,34,52),(0x161332b9fb5e0e,34,53),(0x2124db8eed3ed8,35,35),(0xa56e32958bc,35,39),(0x164ff64bcb3160,35,43),(0x19c8e56d60d1d4,35,54),(0xdc38fd2893ea0,36,47),(0xb988186e75c88,36,51),(0x50984bc281a6e,36,53),(0x8d08588044688,36,54),(0x96f6d770070,38,45),(0x328781376ee,40,40),(0x7e1d6e9f6900,40,51),(0x146f41a0dea8,42,51),(0x4043664315c16,43,43),(0x5843a48e25930,43,53),(0x1da8f976ebace,43,54),(0x18e512754f1e80,44,50),(0x10c7c6af33c18,45,45),(0xc06bd8b8bd70a,45,47),(0x187531f22000ec,45,48),(0x14edd33e5b7c0,45,52),(0x245c964ce2ae92,45,54),(0x12c772d21ff58,46,51),(0x4212aea15a5f6,47,47),(0x6cd9d154f87ac,47,50),(0x97bf10aa55741,47,53),(0x53a761e353774,50,54),(0x183c4b36517ea,51,51),(0x83f2fdc05bf9c,51,52),(0x138b247a36aa00,52,52),(0x1b4305fe042123,53,54),(0x15d9dc70745c8e,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11975 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11975

namespace W113Vega13.C00.N11976
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11976
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11976.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,79727,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,58523,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402013202]⟩,⟨2,0x31982,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,0x1ad5d,0x1001010111200,[.raw 2 0x1f7757f 6 0x13002013102]⟩,⟨2,4849,0x110101000112,[.raw 2 0x35ddfd7 6 0x13102013602]⟩,⟨2,0x1b9a9,0x110101000211,[.raw 2 0x35ddff5 6 0x13102013002]⟩,⟨2,0x33cc9,0x1001010111002,[.raw 2 0x1f7757f 6 0x13602013102]⟩,⟨2,70147,0x1001200111000,[.raw 2 0x1f7f57f 23 0x12d0205330532052e052c0a24041f021b020f020d1413]⟩,⟨2,0x1b6e3,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,30835,0x112011000011,[.raw 2 0x35f5ff5 15 0x13202013401330130012d0209020b]⟩,⟨2,5275,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11976.length) := [(18310,0,0),(36666,0,1),(36595,0,2),(36571,0,3),(36628,0,4),(36505,0,5),(36651,0,6),(36537,0,7),(36603,0,8),(36552,0,9),(36623,0,10),(36662,0,11),(36585,0,12),(18556,1,1),(36493,1,2),(36721,1,3),(37058,1,4),(36380,1,5),(36607,1,6),(36303,1,7),(36348,1,8),(36400,1,9),(36579,1,10),(36630,1,11),(37001,1,12),(6708,1,39),(23236,1,40),(78622,1,43),(0x20882,1,47),(18286,2,2),(36577,2,3),(36566,2,4),(36635,2,5),(36588,2,6),(36638,2,7),(36609,2,8),(36645,2,9),(36568,2,10),(36555,2,11),(36556,2,12),(18338,3,3),(36684,3,4),(36574,3,5),(36574,3,6),(36538,3,7),(36544,3,8),(36538,3,9),(36581,3,10),(36588,3,11),(36714,3,12),(0x1ca06,3,25),(0x304287,3,35),(0x792351,3,36),(12009,3,48),(0x25c62,3,53),(18457,4,4),(36339,4,5),(36651,4,6),(36305,4,7),(36431,4,8),(36387,4,9),(36658,4,10),(36747,4,11),(36859,4,12),(0x65c532,4,35),(0x4e189a,4,45),(18368,5,5),(36573,5,6),(36779,5,7),(36700,5,8),(36726,5,9),(36595,5,10),(36542,5,11),(36458,5,12),(18298,6,6),(36554,6,7),(36546,6,8),(36574,6,9),(36594,6,10),(36579,6,11),(36614,6,12),(18399,7,7),(36742,7,8),(36740,7,9),(36580,7,10),(36513,7,11),(36402,7,12),(89055,7,45),(0x584c6,7,51),(18336,8,8),(36691,8,9),(36564,8,10),(36557,8,11),(36439,8,12),(18346,9,9),(36596,9,10),(36545,9,11),(36460,9,12),(18289,10,10),(36563,10,11),(36606,10,12),(18297,11,11),(36625,11,12),(239,11,48),(18446,12,12),(0xa22ac,13,35),(0x3d55e,13,43),(0x29deb,13,47),(0x4e0cd,13,53),(56339,14,25),(0x5c0ab,15,45),(40136,16,24),(10078,16,25),(0x1ebf8,16,44),(88344,16,46),(0x5f7e2,16,48),(54047,17,35),(0x96c9d,21,35),(0x404e5,24,50),(0x4f43c,25,35),(2499,25,39),(0x10f1e9,25,45),(0x2a687,25,47),(0x1e318,25,51),(0x35acd,25,52),(0x3bba6,26,35),(0x35a4e,26,45),(0x2be47,28,35),(0x8765d,29,36),(0x1ccd7,30,45),(62192,31,44),(0x448ee,31,48),(0x6317d,32,36),(0xb38b0,32,45),(92666,32,51),(85337,33,43),(61451,33,47),(25110,33,52),(41777,34,34),(0x69dc52,34,36),(11031,34,39),(23348,34,46),(7508,35,39),(0x11aab6,35,43),(0x1b3003,35,48),(0x251227,35,50),(0x21405f,35,53),(0x16f556,36,44),(0x1a6e3c,36,48),(0x6d455,36,50),(0x1ba112,36,51),(0x353476,36,53),(900,39,44),(18661,39,48),(13684,39,50),(0x1a17da,43,51),(0x4b0fa,44,45),(7565,44,49),(0x9d50e,44,50),(0x116aeb,44,51),(0x1c3b5e,45,48),(0x62b04,45,54),(0xdd330,46,48),(0x5bd26,47,52),(0x93ab7,48,49),(0x4eeff,48,50),(0xc4966,52,52),(0x67c23,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(892,![5,40,-6,10,35,-18,1,-24,-18,-17,0,5,29]),(0x27b09,![0,0,2,-4,1,0,0,-2,0,2,-3,2,-1]),(5607,![4,4,-3,0,0,1,-4,4,1,0,-3,-1,-2])]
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
theorem conclusion : AffineWireTree.Solves t11976 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11976

namespace W113Vega13.C00.N11983
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11983
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11983.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5107098a2e1af6,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x629b7f0cbe1a42,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402013202]⟩,⟨2,0xa35634e6772d1c,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12d02193905360533053214310129161f370f]⟩,⟨2,0x271a67494a1e940,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13502012a01290128012701261421461f141a01af11]⟩,⟨2,0x6cc297f685a6de,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d020132020204]⟩,⟨2,0x12a0524f229c1d8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,0x4e8a95d5b4df50,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x23ab9bbae694a3a,0x1001010110200,[.raw 2 0x1f775ff 8 0x139020131020304]⟩,⟨2,0x9556f95a9f194,0x110101021001,[.raw 2 0x35ddf7d 8 0x12f020139020104]⟩,⟨2,0xdf460951994572,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x8e98ce3633c7fe,0x11011000211,[.raw 2 0x3d75ff5 10 0x1330132013006013402]⟩,⟨2,0x1bc412739c610ac,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x56cbfcabada166,0x111001020011,[.raw 2 0x357dff5 8 0x137020130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11983.length) := [(0x59bd801427be6b8,13,35),(0xa99d99cba8d246,13,43),(0xb31bed67a14a90,13,45),(0x2565814de5fb72c,13,59),(0x48ceb7f5287eee0,14,35),(0x1106145a2be8700,15,36),(0x2df905211cb5202,15,45),(0x20537f96814ba0e,16,57),(0x57d2d4a55f4a34,18,54),(0x3353a695c6ea9a0,18,59),(0xc2e11ed521cb70,19,53),(0x8a9816bd50a540,19,59),(0x1b3b5320d5a3918,20,56),(0x449a68cf335ce32,20,59),(0x994461dd1d64d04,21,35),(0x5586ac1b5a55318,22,35),(0x6850cac079a0ca4,22,36),(0x1006a656b7b7852,22,54),(0x886b0e5f4be108,22,59),(0x1b3b5320d5a3918,23,56),(0x390a0dda88c6b52,24,53),(0x313cb85ad3d242,24,56),(0x30726dbb783a0e,24,57),(0x538d7b09285ba3a,25,53),(0x185dfd2a9ac458a,26,53),(0x1393b23e534679a,26,56),(0x26979c93a55a760,26,59),(0x2ceb8911695d036,27,56),(0x2ac3560dad2a98c,28,56),(0x28766608c656684,28,59),(0x16bff6fc56fa634,29,54),(0xbc51858b736a80,29,59),(0x7a8c56cf813890,30,31),(0x23b5d5c752fdf84,30,50),(0x2f604a76dbe9f94,31,31),(0x502308898e4b30,31,32),(0xfd9c0c465f7ec60,31,34),(0xb6f9c06bdaad9f0,31,36),(0x19f4288212c53da,31,57),(0xddb99a189806238,32,36),(0x33864cf6919228c,32,45),(0x1e0fe6cd6d4b0a6,32,50),(0x8f96521b38e0d0,32,51),(0xd68efddcc926f20,33,35),(0x13367ffe4ba71094,33,36),(0x15781679359cf16,33,45),(0x49fa5947be32f98,33,56),(0xbec1340104a564,33,59),(0x2e6b5197f1d77dcc,34,36),(0x8a60e79ef07870,34,40),(0x4813db545ab396,35,38),(0x40c39e7102a186,35,39),(0x181a5aa34a70ce,35,40),(0x48da0993b05236,38,53),(0x6333b597e516c,38,59),(0x73c86500cd9113,39,51),(0x1f52b6ca1ed729,39,56),(0x268dc0297dfe18,40,57),(0xe1d8e0b02c7,41,53),(0xeab6283b55604,41,59),(0x1446fc0916e80c,42,56),(0x832293f0964fcd9,43,43),(0xe98cacd0d4b96db,43,47),(0xc05a916b4167e36,43,51),(0x28bba63933ec9ef,43,55),(0x66c898808c15a4d,45,54),(0x2546a32239df0bf,45,57),(0x67a9ac26d55c6b6,46,54),(0x9305f825cd3d5f2,46,57),(0x5e5a5d0a43296bd,50,57),(0x368d0ef050dbf48,51,56),(0x6bc5cbb39de634,51,58),(0x713aef5c33719a5,52,52),(0x2c4e09023cc639c,52,58),(0x6c66f0c77c3c728,54,55),(0x1f48f82e4d68020,55,58)]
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
theorem conclusion : AffineWireTree.Solves t11983 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11983

namespace W113Vega13.C00.N11984
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11984
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11984.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,1896,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x2d1fd,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,0x1daeb,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402013202]⟩,⟨2,40876,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,94633,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013402]⟩,⟨2,61831,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,12145,0x111021000011,[.raw 2 0x357dff5 8 0x132020130022404]⟩,⟨2,3206,0x110101021001,[.raw 2 0x35ddf7d 8 0x12f020139020104]⟩,⟨2,14643,0x1001010110210,[.raw 2 0x1f775f7 10 0x139020104013b020304]⟩,⟨2,0x25d32,0x1001010111012,[.raw 2 0x1f77577 8 0x13a022204013b02]⟩,⟨2,80476,0x110101000211,[.raw 2 0x35ddff5 6 0x13102013002]⟩,⟨2,5146,0x110101001211,[.raw 2 0x35ddf75 8 0x131020304013902]⟩,⟨2,0x1e6f0,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12d02193905360533053214310129161f370f]⟩,⟨2,68268,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013102]⟩,⟨2,30886,0x1001011011012,[.raw 2 0x1f75d77 8 0x13a02013b022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11984.length) := [(6039,0,0),(12790,0,1),(12694,0,2),(12421,0,3),(12466,0,4),(12448,0,5),(12573,0,6),(12397,0,7),(12426,0,8),(12429,0,9),(11824,0,10),(12537,0,11),(12383,0,12),(6010,1,1),(12030,1,2),(12367,1,3),(12524,1,4),(12194,1,5),(12221,1,6),(12179,1,7),(12224,1,8),(12183,1,9),(13144,1,10),(12369,1,11),(12781,1,12),(70182,1,39),(0x22cf4a,1,59),(6050,2,2),(12365,2,3),(12396,2,4),(12275,2,5),(12211,2,6),(12333,2,7),(12307,2,8),(12315,2,9),(13010,2,10),(12313,2,11),(12581,2,12),(0xcee02,2,53),(6202,3,3),(12436,3,4),(12389,3,5),(12358,3,6),(12413,3,7),(12404,3,8),(12396,3,9),(12357,3,10),(12394,3,11),(12345,3,12),(0x1dccd9,3,15),(0x93349,3,25),(0x1b63bb,3,58),(6360,4,4),(12157,4,5),(12555,4,6),(12037,4,7),(12135,4,8),(12167,4,9),(12484,4,10),(12529,4,11),(12995,4,12),(0xb4ed6,4,36),(0x3c7351,4,45),(6319,5,5),(12059,5,6),(12824,5,7),(12610,5,8),(12631,5,9),(12313,5,10),(12443,5,11),(11796,5,12),(6341,6,6),(11846,6,7),(12069,6,8),(12060,6,9),(13221,6,10),(12150,6,11),(13276,6,12),(6541,7,7),(12797,7,8),(12773,7,9),(12045,7,10),(12528,7,11),(11356,7,12),(6314,8,8),(12623,8,9),(12329,8,10),(12463,8,11),(11783,8,12),(6286,9,9),(12377,9,10),(12454,9,11),(11851,9,12),(5785,10,10),(12203,10,11),(12659,10,12),(6304,11,11),(12150,11,12),(40379,11,51),(0x40570,11,56),(6940,12,12),(0x57c57e,12,35),(0x7efff,13,35),(69247,16,48),(0x30628,16,57),(0x56208,20,35),(43949,22,35),(0x21540,22,53),(0x46dc3,25,45),(0x15f971,26,35),(28176,26,53),(79423,28,53),(0xd7f88,32,35),(0xb9772,32,36),(18855,32,43),(0x41cb9,32,45),(10420,32,46),(0x3f969,32,53),(30607,32,56),(0x40a6d,32,59),(0x7096d,33,35),(0x32bd1,33,36),(42905,33,45),(0x56b63,33,59),(0x6ed5a4,34,36),(27295,34,39),(0xcb209,34,58),(63898,35,40),(0x1bfa0,35,45),(0x151a4b,35,48),(0x482bf,35,55),(0x47369,35,58),(0x397ff,36,45),(0x234e84,36,47),(0x269770,36,48),(0x1e89ba,36,51),(0x78a88,36,55),(16159,39,51),(10913,39,56),(0x7f975,43,47),(0x66eee,43,57),(85478,44,56),(0x28532,45,47),(0x124ea0,45,52),(0x4a8de,45,56),(0x146bb7,45,57),(0x125f53,45,58),(0xb1042,46,57),(83711,47,56),(0x11c4a0,48,53),(0xf17d2,49,56),(0xa3b17,50,56),(0x11268f,50,57),(0x4cb7c,51,54),(0xb609f,51,58),(0x529f8,52,52),(0xafd7a,53,53),(0x272bd,53,56),(0x23554,54,54),(0x6857d,55,56),(0x272a0,56,59),(0x1273c0,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(762,![1,-5,-3,1,-10,15,-23,27,15,14,-17,12,-40]),(7514,![1,-4,-3,1,1,-1,-3,4,-1,0,4,2,3]),(31320,![2,-2,4,-1,2,-1,-2,1,-1,-1,-2,-1,1]),(1036,![14,15,-4,0,40,-19,4,-26,-19,-18,-10,28,36]),(223,![20,-25,-21,0,-1,-4,-17,-1,-4,-5,40,-2,8])]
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
theorem conclusion : AffineWireTree.Solves t11984 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11984

namespace W113Vega13.C00.N11985
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11985
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11985.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x27c944b183af758,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x3097520723234a0,0x1002100110100,[.raw 2 0x1fdf5df 25 0x53a05390f3505330221021a02180211020e14130132020304]⟩,⟨2,0x17be052a2b03bdd4,0x1000120110100,[.raw 2 0x1fdf5df 10 0x1390224040132020304]⟩,⟨2,0x1da28ef689e9684,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,0x21e6ca71332ebdf8,0x1001010110200,[.raw 2 0x1f775ff 8 0x139020131020304]⟩,⟨2,0x4e4bef4dcc719d0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x71bd441685b18b4,0x1020110101100,[.raw 2 0x1fd775f 14 0x13a0130012b022402030a013702]⟩,⟨2,0x9211b71b7f6e0d8,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x18aa6d0299c12cc,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x626ea5b3da65200,0x120100111100,[.raw 2 0x37df55f 12 0x13a0130012f020108012b02]⟩,⟨2,0x4cecb3b2403f80,0x110101000211,[.raw 2 0x35ddff5 6 0x13102013002]⟩,⟨2,0x37aa4f261c604a8,0x110121001011,[.raw 2 0x35ddf75 10 0x1320224020306013902]⟩,⟨2,0x1631d1de91f95f4,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013002]⟩,⟨2,0x44907f9efa445a4,0x110201000111,[.raw 2 0x35fdfd5 8 0x13102012d020704]⟩,⟨2,0x40dedb5fc106164,0x110201001111,[.raw 2 0x35fdf55 10 0x1310203040135020704]⟩,⟨2,0x23872f472f9bea4,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13502012a01290128012701261421461f141a01af11]⟩,⟨2,0x13347525935256c8,0x1001200111000,[.raw 2 0x1f7f57f 28 0x12d02233a37392336233303290821561f0e1b0e19080e060d01d717]⟩,⟨2,0x42638e3b822a618,0x1001210110000,[.raw 2 0x1f775ff 10 0x1350207040131020304]⟩,⟨2,0x40c698347f03f78,0x1100100211100,[.raw 2 0x17dfd5f 14 0x1340201330132012d022302070a]⟩,⟨2,0x696dc23974bbcc,0x110101021001,[.raw 2 0x35ddf7d 8 0x12f020139020104]⟩,⟨2,0x13529354343605b4,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x29cfafdd688bcd0,0x11011200011,[.raw 2 0x3d75ff5 14 0x1330132012d022302070a013402]⟩,⟨2,0x3cab2d2a00118a8,0x1001001210001,[.raw 2 0x1f7ddfd 14 0x138020c04013a02070203020108]⟩,⟨2,0x10be637a2434f968,0x110110201110,[.raw 2 0x35d7f57 14 0x13a020702030201080138020c04]⟩,⟨2,0x19226331ad546954,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af11013a020304]⟩,⟨2,0xb311aaf1e47e13c,0x120100101100,[.raw 2 0x37df75f 10 0x13a020304012b020404]⟩,⟨2,0x4d05db8bfd8bed0,0x110100201100,[.raw 2 0x35dff5f 24 0x13a020304012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11985.length) := [(0x11a55a52a852d6ac,1,39),(0xec71f4bc95a92a4,3,40),(0x174b5b6c3fef880,13,14),(0x10a2dfa04e69923c,13,53),(0x513fad784d8acad8,15,45),(0xf551f29f1e1b1f0,15,52),(0x28bb08025f7f7db0,15,58),(0x13996fd23388050,16,26),(0xa75f0d41c887dc0,16,48),(0x88ff81793cd01c8,16,58),(0x3f19e4b14597ae8,17,54),(0x197ea49b89f67c58,17,56),(0x30b5f6f236cab24,18,51),(0x1a001f52c00b123c,19,54),(0x304acb76eec00700,20,35),(0x2751c305bb4a2c0,22,35),(0x16da13fd1bf16b58,22,36),(0x2b4f3896b06f6130,22,43),(0x455163ff46abe510,23,36),(0x1cd848f13386a0e4,23,56),(0xbe3049fa8f341a8,24,35),(0x4e678d3d6f9ef38c,24,45),(0x4a8f9ba525d32a8,24,48),(0x1e38923ecb161ce4,24,53),(0x187607fa0e5a476a,24,56),(0x4f4b7482ad0786c4,24,58),(0x4b296f70c41f7f8,25,25),(0x8b39d8eed077fe0,25,26),(0xfca52dfe44addd0,25,33),(0x11dd6fed558ae48,25,45),(0x2dc4ea5bb871a778,25,51),(0x32731572ee2610bc,25,53),(0x4673d696ed765f6a,25,56),(0x622f808ad50bd048,26,35),(0x17845f8d6bbc5748,26,36),(0x3da0c9c659737338,26,54),(0x417cc05d80131210,29,53),(0x1436061d17e5c994,29,56),(0x1edf845b513cbf30,30,31),(0x8d3b78354212288,30,51),(0x1dc7c6297baf54d8,30,58),(0x7d57afdb554152c0,31,35),(0x31dbb89c0f1892fc,31,51),(0x4b5343b98a798418,31,58),(0x118f1d548786fc4c,32,45),(0x69b13aaecc4f2344,32,53),(0x35e6e0f9671a87a,32,56),(0x24b1f38e7d5c1cd4,32,58),(0x56ac528102db6220,33,36),(0x860ecb94d31e60,33,39),(0x5145752709432894,33,52),(0x1308f4ecaffa42c,33,56),(0xd6cae02cace73ff0,36,51),(0x19e8e3fbd3620a4,38,56),(0x206809a3e8c724,39,51),(0x1708fb4aa68a598,39,56),(0x62048a91e90e3aa,39,57),(0x5c74b1d967bee4c,40,48),(0xe4e9202c084ccc0,44,45),(0x40485dd12c64a189,44,56),(0x6e995622bd54dfba,45,57),(0xef368608f86a9110,46,57),(0x96c9da754efea0d9,51,56),(0x66310a3ea4b771e8,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11985 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11985

namespace W113Vega13.C00.N11987
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11987
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11987.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,25936,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x47d62,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,87430,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,62655,0x111001020011,[.raw 2 0x357dff5 8 0x137020130022404]⟩,⟨2,0x1eb20,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,26268,0x1000110121100,[.raw 2 0x1fd775f 8 0x130022404013702]⟩,⟨2,3136,0x112011001011,[.raw 2 0x35f5f75 10 0x1320203040135020204]⟩,⟨2,8320,0x1001010112100,[.raw 2 0x1f775df 6 0x13002013902]⟩,⟨2,67836,0x1001010111200,[.raw 2 0x1f7757f 6 0x13002013102]⟩,⟨2,0x1923a,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,73484,0x110201001011,[.raw 2 0x35fdf75 21 0x13902053505330532052e052c0618020f020d0f11]⟩,⟨2,16010,0x110101020011,[.raw 2 0x35ddff5 8 0x137022404013002]⟩,⟨2,89957,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013102]⟩,⟨2,16029,0x210101001011,[.raw 2 0x3dddf75 10 0x1390201360132013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11987.length) := [(2159,0,0),(4321,0,1),(4254,0,2),(4486,0,3),(4630,0,4),(4392,0,5),(4362,0,6),(4364,0,7),(4422,0,8),(4436,0,9),(4674,0,10),(4804,0,11),(4638,0,12),(1793,1,1),(3503,1,2),(4455,1,3),(4611,1,4),(4443,1,5),(4415,1,6),(5319,1,7),(4375,1,8),(4355,1,9),(5501,1,10),(4367,1,11),(4571,1,12),(0x1079cc,1,56),(1591,2,2),(4446,2,3),(4896,2,4),(4320,2,5),(4170,2,6),(5144,2,7),(4288,2,8),(4432,2,9),(5510,2,10),(4890,2,11),(4938,2,12),(2219,3,3),(4448,3,4),(4417,3,5),(4452,3,6),(4474,3,7),(4440,3,8),(4453,3,9),(4428,3,10),(4438,3,11),(4448,3,12),(0x262fe,3,26),(0xad017,3,36),(0xafd28,3,45),(0xe9813,3,52),(2124,4,4),(4537,4,5),(4722,4,6),(4406,4,7),(4641,4,8),(4276,4,9),(4252,4,10),(3918,4,11),(3964,4,12),(0x372af4,4,57),(2195,5,5),(4352,5,6),(4363,5,7),(4401,5,8),(4514,5,9),(4475,5,10),(4709,5,11),(4667,5,12),(2096,6,6),(4226,6,7),(4308,6,8),(4560,6,9),(4472,6,10),(4978,6,11),(4842,6,12),(1696,7,7),(4348,7,8),(4733,7,9),(3444,7,10),(5144,7,11),(4850,7,12),(0x386e8,7,45),(0x435e3,7,53),(2187,8,8),(4492,8,9),(4459,8,10),(4689,8,11),(4642,8,12),(2197,9,9),(4622,9,10),(4142,9,11),(4307,9,12),(1581,10,10),(4544,10,11),(4326,10,12),(0x11ba02,10,36),(0xd5723,10,58),(1516,11,11),(3486,11,12),(0xec2dd,11,35),(1892,12,12),(0x188c8,12,51),(0x1645f6,12,58),(0x15cfc3,13,35),(0x122f63,14,35),(88873,14,58),(0x83083,15,57),(0x50987,16,57),(53893,16,58),(0x1908f,17,57),(68818,19,35),(0x1bbb1,19,57),(31298,21,35),(0xeb071,22,35),(79078,22,58),(0xf6296,24,48),(0x4c697,25,48),(0x2e331,26,48),(0x5537e,28,35),(0x9fc50,30,35),(54896,30,43),(11087,30,45),(0x1e645,30,50),(0x82ae4,30,53),(99021,31,43),(0x76ad2,31,51),(0x1b4c9,32,35),(4494,32,39),(0x1d5af,32,46),(76968,32,53),(21274,32,56),(86055,32,57),(0x8374b,33,35),(0x372dd,33,36),(9185,33,39),(0x88f1f,33,57),(0x5e67aa,34,36),(18091,35,42),(0x600d4,35,55),(0x3f9d5,36,45),(0x116d2b,36,47),(0x4e8726,36,48),(0x1aedda,36,51),(0x11016f,36,55),(68438,39,51),(3668,40,51),(0x23082,43,43),(0xccb88,44,45),(0x19dde5,44,52),(0x205c2,44,56),(0x97e9b,45,45),(0xea3b1,45,56),(0x1046ef,45,58),(24574,48,51),(0xa668a,48,53),(0xfb16b,51,54),(0x19c314,51,56),(0x124687,51,58),(0x572ca,52,56),(0x11a136,52,58),(0xde505,53,58),(0x56776,55,56),(0x11835d,55,58),(0x5ad80,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(513,![5,32,36,0,-8,2,2,-30,2,5,-40,0,-5]),(10891,![1,-3,4,0,-1,-2,3,-3,-2,-2,2,-1,4]),(856,![9,-3,13,0,-15,8,15,20,8,-8,2,-40,-27])]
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
theorem conclusion : AffineWireTree.Solves t11987 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11987

namespace W113Vega13.C00.N11988
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11988
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11988.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x326a84d1ca36f98aa0a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402013202]⟩,⟨2,0x685b533a3ec0dd54974,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013402]⟩,⟨2,0xded9ceefa2d79de3212,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x12c6fed97d7ac5c3a8d8,0x1000110121100,[.raw 2 0x1fd775f 8 0x130022404013702]⟩,⟨2,0x15e1cfed9b606841a780,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,0x226a78b9e6d2f59fca4a,0x1002100111100,[.raw 2 0x1fdf55f 25 0x53a0535053305300a2d0221021a02180211020e1415013202]⟩,⟨2,0x2d344416ccc87acb7304,0x120100111100,[.raw 2 0x37df55f 8 0x13a020404012b02]⟩,⟨2,0x15d97364c106e19e37a,0x1020110101100,[.raw 2 0x1fd775f 12 0x13a0130012b022408013702]⟩,⟨2,0x237651db7519f401cc74,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1065870282712d115132,0x112011000011,[.raw 2 0x35f5ff5 25 0x13202053a0535053305300a2d0221021a02180211020e1415]⟩,⟨2,0x9b79cf7654082b0c642,0x1001010121100,[.raw 2 0x1f7775f 8 0x130020137022404]⟩,⟨2,0x1366d2768cc38eb2024a,0x1001010112100,[.raw 2 0x1f775df 6 0x13002013902]⟩,⟨2,0x1c2b0945ca97d65ee2cc,0x1001010111200,[.raw 2 0x1f7757f 6 0x13002013102]⟩,⟨2,0x3125b0edf47b7795f60,0x112011001011,[.raw 2 0x35f5f75 29 0x1320203040a3a0a36233514331430052c041d041a04180211060e3217]⟩,⟨2,0x61135879236bcb01cb6,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0xf79afc29954c49cc022,0x121001010011,[.raw 2 0x377ddf5 12 0x13702013a0130012b022408]⟩,⟨2,0x3f6d9e9b1cb47c5c0466,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013a02]⟩,⟨2,0x278c8c61eb968b4c0d60,0x120100101100,[.raw 2 0x37df75f 8 0x13a02012b020404]⟩,⟨2,0x879751707a6ed9ebd0e,0x110101020011,[.raw 2 0x35ddff5 8 0x137022404013002]⟩,⟨2,0x260cdd2f683122b3bde8,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013002]⟩,⟨2,0xef79dad8a764ca9ed10,0x112101000011,[.raw 2 0x35ddff5 27 0x53a0f390a3505330f32052e052d041d021b0211020e1e17013002]⟩,⟨2,0x15becad1e4ce0b21f82,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12d02053605330532041f021b0219020f0f0f]⟩,⟨2,0x1ced399642b902ca191c,0x110201000111,[.raw 2 0x35fdfd5 8 0x13102012d020704]⟩,⟨2,0x11bdb6e4249824d4775e,0x1001210110000,[.raw 2 0x1f775ff 23 0x135020704053a0a3905330221021f021a0211020e1411]⟩,⟨2,0x425b89835dca076e4cc,0x110201001011,[.raw 2 0x35fdf75 21 0x13902053505330532052e052c0618020f020d0f11]⟩,⟨2,0x9a75a427272ff95d422,0x110110201110,[.raw 2 0x35d7f57 12 0x13a02070201060138020c04]⟩,⟨2,0x1a4fe4cdf92ec1d8722c,0x110211000111,[.raw 2 0x35f5fd5 19 0x53605330532041f021b0219020f0f0f012d02]⟩,⟨2,0x6d46edd0118f371c328,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x138020c04013a0207020106]⟩,⟨2,0x1047a39ce283c1949c96,0x110102001011,[.raw 2 0x35dff75 10 0x139020130012c012b06]⟩,⟨2,0xe34a409d6dd6c6ac2d0,0x1001011210001,[.raw 2 0x1f75dfd 12 0x138020c020706013a020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11988.length) := [(0x1d85639a5abb0b920ba0,1,39),(0xe7f87fed7c6ca2751848,12,26),(0x5935e008da275d3a9cc0,13,13),(0x18739fc712ec4789c3b0,13,45),(0x28d751246d80f59ff9e4,13,55),(0x16db58fdbe5ff1a3f18be,13,57),(0xf3d1465e5b0852c0c68,14,14),(0x2dc42cd80294b2e6fc0e,14,51),(0xe61108423a77a8ffea3c,15,58),(0x573b0bfecff011da1286,16,48),(0x1a69ec18d05c6bd1fa08,16,54),(0xe1bf4370109940cbe1e,17,44),(0xfb7d2b8cca4a535f78c,17,53),(0x31e348c07c0f100b6a76,19,54),(0x116c959922f6684e4066,19,56),(0x75c13e8052ea271e4830,22,36),(0x2efa539d0de275c62a44,23,56),(0x8d711a4ed636ddadf8fc,24,45),(0x1bcde5d76e2bf3c4b10,24,52),(0x2fac2c1297ccedea86f4,25,26),(0x956bd3c3e06bd722ef4,25,33),(0x86d93dd4c4daf68210d2,25,51),(0x41bb6325f41ec1e0e3c2,25,52),(0xa2025526973b2fe6c57c,25,56),(0xe784030ed28c55137450,25,57),(0x4d67a16bdc66466b1fc,26,32),(0x1121b081a529bdac517f0,26,35),(0x1c0ef52b7e136ce8f68,26,38),(0x1657699acceb85fbdd4,26,39),(0x92bd2c5a37f91b158f9c,26,48),(0x133a91ee54ad2495c29a,26,52),(0x597cd62449e71be866e8,29,45),(0x6a284a476d6b04e4f97a,29,56),(0x307252fa5fce5dd6e324,30,31),(0x4d4cb6a82694af41fa92,30,51),(0x2848d7bbaef93853eae6,30,56),(0xaf343970c93392c2eeae,30,58),(0x5fefb7d99b1203b83382,31,51),(0x80cdb33dc55f20eedd7c,31,58),(0xc6c3f50a76b12cb4bfc,32,33),(0x11cc8f7be4c2774534c22,32,45),(0x9fcda9fa8965d34c4170,32,53),(0x7c7737638b946166ffc0,32,56),(0x1080f333240d49624de88,33,35),(0x1a4cc7528df7db61eca0c,33,52),(0x88f514b94bf51562805c,33,56),(0x1a7be0729a74ec4c20130,33,57),(0xf285898dc0ce73b5f4e,36,40),(0xc6087ea1166671e03a8,38,53),(0x100e131ee26ee062eb6c,38,57),(0x7ac6b4f2b0ee03f5a92,39,44),(0x1dae79534384d5970aa,39,51),(0x1033916e2147e46b630,39,54),(0x4e45eb7fac6458d36e0,39,55),(0x277d97f6f59701fee59,39,56),(0x110227060b4dec10c0a4,40,48),(0x188692620413cfaea22,41,56),(0x420b28ea11b4c3695de,41,57),(0x115b85cdb55428c0d671,44,45),(0x33c0d23cc879fde2bd80,45,47),(0x3b927f392677f1f47d3b,47,47),(0xe1c11407e7ad91d0c6f,51,51)]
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
theorem conclusion : AffineWireTree.Solves t11988 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11988

namespace W113Vega13.C00.N11992
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11992
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11992.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x167dc9a9ad3e72,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402013202]⟩,⟨2,0x2734e7b6530386,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x1a2b7078932918,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013102]⟩,⟨2,0x5bc41146cc0b8a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,0x6896c8059cd006,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12d021e3a1e330532012a0a240a1f020e0a0d3c11]⟩,⟨2,0x45a7bd7e3ab6ae,0x1001010111200,[.raw 2 0x1f7757f 6 0x13002013102]⟩,⟨2,0x250aa82203f16c,0x120101011001,[.raw 2 0x37ddd7d 16 0x12f020138013501330132013002230c]⟩,⟨2,0x31919153c835dc,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0xe9fd60bb76a84,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13502012a01290128012701261421461f141a01af11]⟩,⟨2,0x87337077bd218,0x110101000211,[.raw 2 0x35ddff5 6 0x13102013002]⟩,⟨2,0xde2598d3e1ba4,0x110201000111,[.raw 2 0x35fdfd5 8 0x13102012d020704]⟩,⟨2,0xf97fae4254eb0,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013402]⟩,⟨2,0xc485c6933955e,0x110211000111,[.raw 2 0x35f5fd5 21 0x1e3a1e330532012a0a240a1f020e0a0d3c11012d02]⟩,⟨2,0x2bfc14ff97145e,0x112011000111,[.raw 2 0x35f5fd5 8 0x132020204012d02]⟩,⟨2,0x11a404cd3a9e56,0x111021000011,[.raw 2 0x357dff5 8 0x132020130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11992.length) := [(0x155634524a3f9e4,3,13),(0x35f3d5dae48cb7c,3,15),(0x17f4ba0ddd69788,3,33),(0x6cf4ad79a0b512,7,58),(0xc5bdad1e427a58,13,35),(0x3da99d2cc15808,14,35),(0x7c8625c656826,16,59),(0x1e3aa47b849f72,17,53),(0x9b3438444fcf6c,18,35),(0x4b72defc1849aa,18,53),(0x7ad7da06eb0ec8,18,59),(0xe72920b4814f8,19,53),(0x7bebeb517486a6,19,59),(0x6d406ae5fca6e0,20,35),(0x2f06fbd4f64a9dc,22,36),(0xe1a86217a1e704,23,35),(0x28e3d1cf0907d8,23,53),(0x1182adcfe630e60,24,36),(0x1bd229bb68925e6,24,53),(0x424044b680b128,24,58),(0x5617461fc8a078,25,36),(0x7e13f45e3869ec,25,47),(0xd03866602e12ae,25,53),(0x41b59bb1171c6c8,26,35),(0xc2deee46a503a8,26,36),(0x2be85e21122bc,26,47),(0x80d27a40498ca8,26,57),(0x9c71f0f0048f86,28,53),(0x46e5d542163124,29,36),(0x837677a4760b4,30,58),(0x141c8174431464,30,59),(0x5259f788f6947a,31,51),(0x1f2fb50ea30bcd8,31,58),(0x316887952b479a,31,59),(0x10ed83dfc73a448,32,36),(0x4343b6b572a6ee,32,50),(0x2aaf315604f2f84,33,35),(0xcffbab187d0386,33,45),(0xe0904156d5eec8,34,44),(0xac82d3fd3705e,34,47),(0x3d44775786683e,35,38),(0x1081269b9adc26,35,39),(0x12a6ea7dc67cda,35,40),(0x40ebbf5314a554,35,42),(0x14be8d66697f438,35,56),(0x4a87971e68c67d8,36,47),(0x37d00af9117e032,36,51),(0x507f2e3ec6e0422,36,59),(0x4e60625eff3d8,39,48),(0x134cd4069d5a64,39,51),(0xbb8dbfdc9521e,39,53),(0x2088f8a2cf208,39,56),(0xbbdeb45dfe0cf7,43,48),(0x6e36f4bce41113,44,51),(0xefedd0b961c408,45,47),(0x6d4f672e66ea79b,45,48),(0x12e7c789702d9e5,45,57),(0x15dcc01349893dc,45,59),(0x6fc829b2d3a10d,47,47),(0xde7f15684f0877,47,52),(0xd34fee1092b315,47,57),(0x227e919f8647574,48,50),(0x28cfab657e5937b,48,56),(0x88406ce61af71d,48,57),(0x5859a1e59712f4,50,58),(0x15bc2e1fee3035f,51,58),(0xb6acf6599d38d,51,59),(0x8fc2e854e5f062,52,52),(0x22f317ac5666f91,52,54),(0x97055be894a3b9,52,55),(0xde7f15684f0877,52,57),(0x4ef6a964a54873,52,59),(0x21b6ece9f3b680d,53,58),(0xcc05c4dabe55c,56,56),(0x6387c45dbf1208,57,57),(0xf51ac40888608a,58,58),(0x3e00dd08c3446a,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11992 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11992

namespace W113Vega13.C00.N11996
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11996
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11996.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x14e94349717ec99cd70816,0x1001010111002,[.raw 2 0x1f7757f 10 0x13e013b012f06013102]⟩,⟨2,0xf3e869f6498ec3399dda,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402013202]⟩,⟨2,0x9c175f7dad6c9d82b86a2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,0xdd615dc76ad83ad581184,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13502012a01290128012701261421461f141a01af11]⟩,⟨2,0x68a67d30333eb5a58cd6a,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x2606be65cde8a0eb64218,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xc74d0e3d786a1d9e3666,0x112011000011,[.raw 2 0x35f5ff5 15 0x13202013401330130012d0209020b]⟩,⟨2,0xcc16d3bb0f043846ca5c,0x111021000011,[.raw 2 0x357dff5 8 0x132020130022404]⟩,⟨2,0x4aba19f189051a993154c,0x1001010100112,[.raw 2 0x1f777d7 6 0x12e02012f02]⟩,⟨2,0x1534892c3996377f796d6,0x1001010120110,[.raw 2 0x1f777d7 10 0x13e013d013106012f02]⟩,⟨2,0x29ef500e7a20f396c4b92,0x1001210100110,[.raw 2 0x1f777d7 18 0x13e013b013801330132012d012c0e012f02]⟩,⟨2,0x60248edaeba0c7aaef904,0x1001010110200,[.raw 2 0x1f775ff 8 0x13d020131020304]⟩,⟨2,0x126f5dd6c89c8f84b38,0x1001010120100,[.raw 2 0x1f777df 10 0x13d02013e0131012f06]⟩,⟨2,0x249f81fa487529ff2527e,0x1001010121010,[.raw 2 0x1f77777 25 0x13e02143d053b0f360f330a321e2f04210220021b020e2315]⟩,⟨2,0x1f94210873f1ab7eb3d72,0x120101011001,[.raw 2 0x37ddd7d 16 0x12f020138013501330132013002230c]⟩,⟨2,0x32fd77a7b6e611cb422b0,0x110101021001,[.raw 2 0x35ddf7d 10 0x12f02013e013d013106]⟩,⟨2,0x17c7945f2726cef5746a6,0x110201011001,[.raw 2 0x35fdd7d 18 0x12f02013e013b013801330132012d012c0e]⟩,⟨2,0x59534cacbb3fa6ec18d0c,0x110101000112,[.raw 2 0x35ddfd7 10 0x13102013e013b012f06]⟩,⟨2,0x84e3437869dc244b41586,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x563d80fb488da0a16b370,0x1001100210000,[.raw 2 0x1f5fdff 23 0x13502012a022802982314212e1f141e141a0a0e01a511]⟩,⟨2,0x49c266a6db4e43a456ba,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x11bba003184194e2c7158,0x111001020011,[.raw 2 0x357dff5 8 0x137020130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11996.length) := [(0x46c399c6fe509d43fce04,3,38),(0x65f5139df15bd15d2c72,3,40),(0x6f4342357c4eb163b6864,13,43),(0x20cccecae64dbe78fa9cf8,13,60),(0x98d4767421963e24cc944,14,14),(0x628885137e4141c0404bc,14,43),(0x3dcb51adafa40dfcf90a0,15,31),(0x2003628eacadcf8a4dad46,15,45),(0xe3a4c66371c998a3e1dfa,17,53),(0x1882021309c605f353c92e,17,54),(0x30231e41daa849869e506,18,57),(0x10fab46209a07c6428fc9c,18,61),(0x302d38da97728a01a84016,18,62),(0x3778d4b01fae6351819e,19,54),(0x541e68acaf2deb872eeb4,21,35),(0x1a3737355a7965eab6268,22,25),(0x89125d6590c7fbc5ce5b8,22,35),(0x4164be5a10f7bd12d264c8,22,36),(0x23c4f5454aecf29a7d2a2,22,44),(0xf54be3db2d487bcface9c,22,61),(0x1f2794b9f5d2311de101a8,22,62),(0x20c70ebefb979f3092adca,24,53),(0x235cbe0f81abbca235f078,25,45),(0x1048d580537e940aa7b146,25,51),(0x6c4387732e1c8b7893e0c4,26,35),(0x2338addfa05e9af5dd0374,26,36),(0x21a2a7b74dec44a6d0618,26,53),(0x158c0a4c86cc4890594e2,26,54),(0xadda002076aea4f1076fc,26,62),(0x43645d0bd0ae9eed43d52,27,44),(0x1dc06e415e235b93768a74,27,53),(0x91bf710f303702d1d9a3c,27,59),(0x3a404f59e170f26d1254,28,62),(0x1bc9ab21452a4dc87003c8,29,44),(0x7cd964e461ef27db5598a,29,53),(0x13af6e9bb4017b7b409b30,30,31),(0xb67566774ef60e0d12588,30,51),(0x3896d3805788e042cc3e0,31,32),(0x70e132e4bcc5676dfa68e,31,58),(0x27f10d383d07e3a348e55c,32,45),(0xcdcadbdf08b1126dd1ece,32,51),(0xcf5f1f8ce5de2a47d5e92,32,60),(0x2ba6befb5ca48463363aec,33,54),(0xefd0dc64626c242c74b84,35,38),(0x82c39b9e3c2fc948836a,35,39),(0x95d81ca4a1d81c8c59544,35,40),(0x461f51bc97365299821c,35,41),(0x9fcf10a6547984763be6e,36,38),(0x178c130a4c31137f349aa,36,39),(0x181bd7e16b294778a2ec1,38,45),(0x2258818a4779bd4c900c6,38,50),(0x2f97d41770b4cbf1f2cc,38,51),(0x23ef99027c96df505dc8,38,60),(0x12515878d34f6e3a3f30e,39,44),(0x388c2519f02a05db4c9fe,39,50),(0x673d3be1787c6b26743f,39,54),(0xbb8189c14ed62bea2114,39,58),(0x769a7ce8a7ae036c6a541,39,61),(0x27b5bfba01d43bab4d31d,39,62),(0x34b2aef2f1fe2fecfe5a5,40,47),(0x2c241aaf6089d837de9d,42,51),(0x1b75a6bd92cb3e0f49ba2,42,59),(0x18dcc85d963e67fcedaf2,42,61),(0x7f23a50505a2674589d5e,43,43),(0xbe8d92c86977888503525,56,56),(0x1530e890005aecd209f9fb,58,58),(0x1f39785d9879db1c3cde20,58,59),(0x107aecf87153ae64b9a341,59,59),(0x2ed4183ac73c1bf83b67e0,60,61),(0x2cc047016206f87fadf307,62,62)]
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
theorem conclusion : AffineWireTree.Solves t11996 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11996

namespace W113Vega13.C00.N11997
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11997
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11997.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x488fe2874f7e8414a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,0x14be88fe8ab726eb6,0x1002100111100,[.raw 2 0x1fdf55f 15 0x13401330130012d0209020b013202]⟩,⟨2,0x1f55cbf8389beca80,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402013202]⟩,⟨2,0x8d16157480a79f96,0x111021000011,[.raw 2 0x357dff5 8 0x132020130022404]⟩,⟨2,0x193c4dffffd44c976,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x4b9dca0b13a71b94,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x606dc0a7049fcd3d0,0x1001010110200,[.raw 2 0x1f775ff 8 0x13d020131020304]⟩,⟨2,0x1eac9023224057612,0x2001011010011,[.raw 2 0x3f75df5 12 0x13902013e0138012d022308]⟩,⟨2,0x2d3ea6e7c6d94a5c6,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x25c064372fb512e00,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13502012a01290128012701261421461f141a01af11]⟩,⟨2,0x14c9abc509cb49d44,0x110211000111,[.raw 2 0x35f5fd5 24 0x193d643a19367d331932042a0129461f280d029313012d02]⟩,⟨2,0x2556b17b16fb528d6,0x110201000111,[.raw 2 0x35fdfd5 10 0x13102013a012d012b06]⟩,⟨2,0x123acc7830884c1c,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013502]⟩,⟨2,0x2796ae0300a34e04e,0x1001001210001,[.raw 2 0x1f7ddfd 22 0x13e0139012d022308013a013801330132012d02230c]⟩,⟨2,0x1de2c8fae179b4a6,0x1001011010012,[.raw 2 0x1f75df7 10 0x13902013e0222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11997.length) := [(0x1cdf2ede1610aca132,12,60),(0x7d224d5170ff73308,13,35),(0x8fc6b07bd9d8aab06,13,45),(0xee8a9c646e7b1d06,13,47),(0x1c7ec7d7397fb41ac0,14,35),(0x6abcbb1d2ee181e74,15,45),(0x3a0723231803c62d0,15,56),(0x4a1644d7283d201de,15,59),(0x37d30ca717abffce0,16,58),(0x15ee3a4b65235fe62,17,57),(0x107acc44687e3a73c,18,61),(0x5e602bedff8601bb8,20,35),(0x10cf5e3fa0c139c710,21,35),(0xcc1f9eed13a8688b0,22,36),(0x44237ec94eefaaf80,22,56),(0x28c38eff94335180,22,59),(0x3e34db3daeb5989a0,23,35),(0x38c5754dbf2c15d86,24,45),(0x4acbb8a0744cb2b80,24,50),(0x1518571696e6f34b3a,24,53),(0xcabc554017e6ed16e,25,45),(0x2791d283957e4caa4,25,47),(0x223eac6d9c670b102,25,51),(0x13e4d98ed4359a9ce,25,53),(0xcac7695c2c720219c,26,35),(0xd53434aeacfdc8928,26,45),(0x4d316744a3b2c13b0,27,35),(0x2696c651525f57540,29,36),(0x4d7fa11381e61f254,29,53),(0x106f17aa2b3ec1d04,30,53),(0x834ce012fa6b2f08e,30,58),(0x23cc7fa8a1503e0ee,31,51),(0x4a283680b826ccd50,31,58),(0x782dae0afbdc46a64,31,62),(0x8fc97249a55549d94,32,36),(0x1a45f0c763ea14d6ae,32,45),(0x166ff7c572efb06d0,32,57),(0x2768c281a1e6fcdb70,33,35),(0x1e78bb1a7b18f661c0,33,36),(0x9642803e120ed59e6,33,45),(0x8f21e77653644aee,33,52),(0x4403a7de10f56a86e,33,62),(0x287aaa982ca75fd2,35,38),(0x2b14494a7a8accc36,35,41),(0x280f75b96d78464780,36,51),(0x1da9c3ed9b493e988,36,58),(0xf5367fddec123407,38,45),(0x4465626fab98c95d,38,53),(0x4138e4cc20521c0,38,60),(0x78b61b3fc411d1b5,39,50),(0xfd55b7d8388cbc3b,39,51),(0x842af622a732392f,39,55),(0x4da357561d44a43d,39,61),(0x8dbc41ee52e0f8b3,40,47),(0x169dfe0ee6ee715c,41,53),(0x3524cb3b3833e4f36,43,47),(0x5811fd05b443291a3,43,55),(0x311db8b9852a3f992,45,58),(0x3fc10a9e5060ea2ea,47,47),(0x24837e670c5f82476,47,57),(0x3f2dcfe2fb2a5131b,47,60),(0xc1dfd41ac027edcb5,48,56),(0xdd39b821fb61610a,50,51),(0x26db82d4c91d32bfa,51,62),(0x1363eb2c413e31329d,52,52),(0xfe3a9e4586b5d19a3,52,60),(0x566afb9709f2b519e,53,58),(0xf104cf007f6918a52,54,55),(0x10e9faf45710a1f90e,55,57),(0xe1a131e91a10d167d,56,56),(0xffce46643f7f0f13,56,59),(0x11a6930681bd3b7776,57,57),(0x696a4f424d1b55f5a,57,60),(0x1272d17d1f00de4d4a,57,62),(0x5331c3be9faaa3a6,58,58),(0x11aaf7084bfda121e2,59,61),(0x74c943229efcc66f8,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t11997 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11997

namespace W113Vega13.C00.N11998
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11998
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11998.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3ac6d,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,72879,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013402]⟩,⟨2,0x24a23,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,15427,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402013202]⟩,⟨2,15584,0x1000210111100,[.raw 2 0x1ff755f 12 0x13002240401320131012d06]⟩,⟨2,64520,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x26775,0x1001010111200,[.raw 2 0x1f7757f 6 0x13002013102]⟩,⟨2,96546,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,52262,0x110201000111,[.raw 2 0x35fdfd5 8 0x13102012d020704]⟩,⟨2,71877,0x110211000111,[.raw 2 0x35f5fd5 19 0x1e3a1e33053201290a240a1f0c0e3c0f012d02]⟩,⟨2,20211,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013102]⟩,⟨2,42336,0x110101020011,[.raw 2 0x35ddff5 8 0x137022404013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11998.length) := [(11229,0,0),(22436,0,1),(22423,0,2),(22404,0,3),(22417,0,4),(22373,0,5),(22379,0,6),(22353,0,7),(22407,0,8),(22431,0,9),(22275,0,10),(22350,0,11),(22356,0,12),(11229,1,1),(22545,1,2),(22412,1,3),(22405,1,4),(22453,1,5),(22437,1,6),(22273,1,7),(22439,1,8),(22445,1,9),(22173,1,10),(22286,1,11),(22190,1,12),(11621,1,39),(0x77ad1,1,48),(14795,1,59),(11305,2,2),(22417,2,3),(22328,2,4),(22479,2,5),(22502,2,6),(22270,2,7),(22480,2,8),(22489,2,9),(22142,2,10),(22299,2,11),(22089,2,12),(11194,3,3),(22389,3,4),(22405,3,5),(22421,3,6),(22409,3,7),(22408,3,8),(22386,3,9),(22409,3,10),(22402,3,11),(22392,3,12),(0x3bb82,3,32),(0x1aced6,3,45),(0x6dd93,3,51),(0x322cf,3,60),(11207,4,4),(22376,4,5),(22340,4,6),(22482,4,7),(22349,4,8),(22441,4,9),(22454,4,10),(22421,4,11),(22507,4,12),(0x44cd8,4,36),(11223,5,5),(22419,5,6),(22384,5,7),(22439,5,8),(22445,5,9),(22330,5,10),(22361,5,11),(22329,5,12),(11220,6,6),(22394,6,7),(22412,6,8),(22415,6,9),(22308,6,10),(22357,6,11),(22293,6,12),(11197,7,7),(22396,7,8),(22348,7,9),(22528,7,10),(22475,7,11),(22541,7,12),(0x2ca79e,7,56),(11208,8,8),(22431,8,9),(22315,8,10),(22374,8,11),(22321,8,12),(11214,9,9),(22265,9,10),(22332,9,11),(22273,9,12),(11395,10,10),(22549,10,11),(22801,10,12),(11229,11,11),(22542,11,12),(11393,12,12),(0xec96f,13,35),(0xd7c34,14,35),(0x20318,14,57),(0x3919d,14,61),(0x6fec8,15,61),(0x4e050,16,35),(0x24349,19,61),(0xb9b4b,21,35),(31137,22,35),(0x4d414,22,57),(0x879c4,26,35),(0x4ab24,28,35),(62688,28,61),(44877,29,61),(0x1a7cb,30,54),(0x313e0,31,56),(0xcee65,32,36),(5272,32,39),(0xa0bfb,32,45),(90246,32,59),(0x861bc,32,61),(0x14952a,33,35),(0x44cfc,33,36),(1323,33,39),(0x7cf79,33,61),(0x5faec,35,37),(32493,35,40),(22572,35,41),(60684,35,50),(0x21ce97,36,47),(0x3cb851,36,48),(0x29a254,36,51),(0x50b09,36,55),(0x10d6f0,36,56),(0x44307,36,58),(0x3a75d0,36,60),(12792,38,53),(57625,39,51),(20005,39,60),(13407,41,61),(0x59f6a,43,56),(97818,43,57),(0x35498,44,44),(0xe4743,44,45),(0x40afe,44,51),(0x4ae38,44,53),(0x9018d,45,45),(0xe877e,45,48),(0x261260,45,57),(75636,45,58),(0x36fc1,47,56),(0xcc7a3,47,57),(0xd916b,48,48),(0x5606b,48,51),(0xbe834,48,53),(0x950b5,48,57),(0xb3e34,48,58),(0x118476,51,57),(0x543bf,51,58),(0x94665,51,59),(0x3c3d9,53,57),(0xffca9,55,57),(0x18d64,56,59),(0x1b4b7,57,59),(0x2df43,57,60),(49835,58,58),(0x7bb3c,58,60),(0x32e53,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2b4b5,![1,-1,-2,0,-2,1,-1,4,1,1,2,-3,-3]),(278,![7,20,29,0,-6,8,10,-15,8,14,-40,-16,-40])]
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
theorem conclusion : AffineWireTree.Solves t11998 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11998

namespace W113Vega13.C00.N11999
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11999
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11999.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x168dc7401e79fbd94,0x1001010111200,[.raw 2 0x1f7757f 6 0x13002013102]⟩,⟨2,0x15f4df8dcf3bb645c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,0x122775c9821dda0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402013202]⟩,⟨2,0x6e8519978dea9744,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013202]⟩,⟨2,0xf1ad662a14cd702e,0x1001010100112,[.raw 2 0x1f777d7 6 0x12e02012f02]⟩,⟨2,0xb1ee606775b16f44,0x1001010210011,[.raw 2 0x1f77df5 14 0x139022204013c0131012d022308]⟩,⟨2,0x92439473508595c,0x1001210100110,[.raw 2 0x1f777d7 12 0x13c0135012e020108012f02]⟩,⟨2,0x3e2886da69b3c0ce,0x1001200110001,[.raw 2 0x1f7f5fd 12 0x135012f012e06013c020104]⟩,⟨2,0x74ce45a6541a99c,0x111021000011,[.raw 2 0x357dff5 8 0x132020130022404]⟩,⟨2,0xffafd925b0812fa,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013402]⟩,⟨2,0x574d67fd1e6154b4,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x5541030e7b940a58,0x110101201100,[.raw 2 0x35ddf5f 14 0x13c0131012d0223080139022204]⟩,⟨2,0x6d52cbc1f616db4c,0x1001012010011,[.raw 2 0x1f77df5 12 0x13902013c0131012d022308]⟩,⟨2,0x6d5602449f0c987e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x79b29cc694e9ba3e,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13902013c022204]⟩,⟨2,0x1b04e821769aad5be,0x110101000211,[.raw 2 0x35ddff5 6 0x13102013002]⟩,⟨2,0x1d3de9f2647fae4a,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13502012a01290128012701261421461f141a01af11]⟩,⟨2,0x19ac8268dfbaf8762,0x1001200111000,[.raw 2 0x1f7f57f 35 0x12d02193c193b02933a323602c5333232092a012901821f0a1b0a190a106e0d058a1b]⟩,⟨2,0x7628bcd417e21c6a,0x1001012110000,[.raw 2 0x1f775ff 14 0x13c013901350223080131020304]⟩,⟨2,0x370bc3e945321900,0x1001100210000,[.raw 2 0x1f5fdff 23 0x13502012a022802982314212e1f141e141a0a0e01a511]⟩,⟨2,0x5b5f499393b92bee,0x110110201100,[.raw 2 0x35d7f5f 14 0x13c02220401390131012d022308]⟩,⟨2,0x6e85592129abb008,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x2b6bf92e7940dbd4,0x1201110001,[.raw 2 0x3f7d5fd 23 0x13b013a013902330232012f032d012c02230213013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11999.length) := [(0x54562bf6d24c31b50,3,13),(0x91b5ca24ee3b0c868,3,15),(0x2380879bf60737cc,12,13),(0x6292b9d1d2b3bfbba,12,55),(0x3a8f82d158ee21f74,13,43),(0x40bad9bd9ba8a4c1e,13,45),(0x10b03ba9e2bd53548,13,47),(0x2971ff27a01d302c,14,14),(0x12cb4d3bceb8ed9ca,14,54),(0x212a689ecdad5fcb2,15,45),(0x172552263215960ae,15,56),(0x1f1a56b67b59f9806,15,59),(0xc6f6ca8f14dfcf92,16,58),(0xc4e4164298953bd0,17,53),(0x13bde2ef47a0d1dfe,18,53),(0xa14f0c672626c980,18,55),(0x22f3a953b320ac4cc,18,57),(0x8970be7825e6ec94,20,59),(0x64d330ca2847ca38,22,56),(0x7418fd736513393c,24,35),(0x23980812ee56a5ac6,24,45),(0x7f66b5ee075647576,24,53),(0x1e0c27436fb8b59fc,25,45),(0x11b3b068eabe2745c,25,51),(0xc9aef9a7e4e533a60,26,35),(0x50ab00720dc0461fe,26,45),(0x1a790e45eaaf3922,26,56),(0x1b8ee65ac03364e36,26,57),(0x507fd9d3f6a86a320,27,35),(0x120f878fbaaf6e8aa,27,53),(0x100691c74468c03b6,27,60),(0x2420d46adfed565da,28,53),(0x35c4898fe0fbeb3b2,29,60),(0x41bb8536c9907e8c,30,36),(0x13d76cd6709d96078,30,45),(0x3e0892aa395deebe6,30,60),(0x128c4b1fcc93d8964,31,36),(0x323f79d1906ff2186,31,51),(0x1f7f6efe5e9b2f05c,31,58),(0x3a940079e8d5092c0,31,60),(0x59efda37396ccc488,32,45),(0x21fc556e950583d66,32,60),(0xbf5c71b4bfb4bd5f4,33,35),(0x31e6f4726d9594200,33,36),(0x465e6ec92f6ec46ec,33,45),(0x638278b1745f51fde,33,52),(0x16dcf8f78d3024e40,33,57),(0x1781d993a4548d4be,35,38),(0xe7b235df0fc4908,35,40),(0x637a97cee4c5e650,35,41),(0x130c407b7b1cdb93a,35,42),(0x65f5716652c974974,36,51),(0xa1f52dd4e27828a1,38,53),(0x8a769bc634d7a95,39,54),(0x11d1b01006968332,40,56),(0x106e02a57a7063f72,43,55),(0x57687a61c6c665e9,44,44),(0x8247ae77bc4731535,47,47),(0xde41c3de98c9c7ae0,48,56),(0x12f18509d3acd7588,48,59),(0x557acc4710b29a4b,49,60),(0x2100e0bb3535bbbed,50,59),(0x3ebdf197a34fa3ce1,51,51),(0x4d4d1d1a6c3fc012,51,59),(0x19148af2cac5bd9b2,51,60),(0x26b76d9068d758789,52,56),(0x19b1376db09da97e1,55,57),(0x5de10261f5a839cfb,58,59),(0x8a9e32aa6adb0d06,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t11999 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11999

namespace W113Vega13.C00.N12001
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12001.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2bd9ceca3c100,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402013202]⟩,⟨2,0x1277d556b4c470,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,0x16ce722651c28,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0x709f6d6e1a1e0,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13502012a01290128012701261421461f141a01af11]⟩,⟨2,0x5d37af7abb070,0x1001200111000,[.raw 2 0x1f7f57f 23 0x12d02193b053919360532012a261f081b0819080d5f13]⟩,⟨2,0x2fb64c448a518,0x112011001011,[.raw 2 0x35f5f75 17 0x13202030401360135013301300209020b]⟩,⟨2,0xddf5846f441e0,0x1001010111200,[.raw 2 0x1f7757f 6 0x13002013102]⟩,⟨2,0x6576bb98c9ff0,0x110201000111,[.raw 2 0x35fdfd5 8 0x13102012d020704]⟩,⟨2,0x2843c816d53a0,0x11011020011,[.raw 2 0x3d75ff5 12 0x13b01390132020308013402]⟩,⟨2,0x2caa1db6b45b0,0x110101000211,[.raw 2 0x35ddff5 6 0x13102013002]⟩,⟨2,0x3533b744233f0,0x110101020011,[.raw 2 0x35ddff5 8 0x137022404013002]⟩,⟨2,0x189b05e2aaa10,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x6a42afd06fa20,0x1001011020011,[.raw 2 0x1f75ff5 10 0x13902013b020b020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12001.length) := [(0x20e5450500f0a0,1,58),(0x36c986a0a4ead0,3,13),(0x38df513b835960,3,15),(0x4e98d774a7340,3,33),(0x1962bf02b38ca0,13,35),(0x157c6150959780,13,45),(0x43f3837c8c4560,14,35),(0x4ba31f40394b0,15,45),(0x31b8b78453860,16,35),(0x5b4cabc36ad80,16,36),(0x26bf7c30cbb0,17,53),(0x2a6025a84f0d0,18,59),(0x249b3846bb9fc0,19,35),(0x33124cd528ac0,21,35),(0x207fa568f37660,22,35),(0xf3aa06401fce0,22,36),(0x2d5210a7d18ee0,23,35),(0x370c76036f7c0c,24,45),(0x229932f22d2338,24,53),(0x236038be3d2e74,25,45),(0x25c567d5e5970,26,35),(0x25998c1b18f540,26,36),(0x32c0af6ccfe40,26,58),(0x7735c8c3006c0,27,53),(0x745d79a055640,29,36),(0x1b2e2cec02500,29,44),(0x8c02511250540,30,31),(0x13283ab05f07a0,31,31),(0xcc20bad9b87a0,31,36),(0x1058e741ee4120,31,44),(0x6b53935d82640,31,53),(0x293dc9a373c70,31,59),(0x3261bf474b5984,32,45),(0xadda34745948f0,33,35),(0x6c61c289665d40,33,36),(0x3a4e6ce9b1665e,33,45),(0xeeb9e9377ff20,33,58),(0x28ebc4eebfd7a0,34,36),(0x11f58e1c738f0,34,39),(0x11f58e1c738f0,34,40),(0x73fa359eee00b0,34,48),(0x1d6ed5a81a7f20,34,58),(0x3d36026c835c8,35,39),(0x37c94894542c8,35,40),(0x600e0f699e590,35,41),(0x12d603e89a9f0,36,41),(0x1b9653f5193070,36,51),(0x5341b32ebddbe0,36,59),(0x626c7c5deb50,38,53),(0x1020b837638f8,39,53),(0x8fac70e39c78,39,59),(0x783f96a56079,40,45),(0x1d43055fdb9b0,40,53),(0xb0ff3e7d3108,40,56),(0xb76851fba358,40,59),(0xe07d7063a47b8,44,44),(0x2e1d1db9529136,44,45),(0x280b97b653580,44,50),(0x24ad5d434802e8,44,51),(0xcee305f1b659f,45,47),(0x4039d66e15951e,45,57),(0x192a8388999e,45,59),(0x33dc6bf097b9d8,47,47),(0x92acc5381d0,47,55),(0x22937ed65df010,47,56),(0x1245545db5f668,47,57),(0x1bba53ea700198,48,48),(0x1f340ab998f758,48,56),(0x41c084e5fb8530,52,52),(0x2ac55aa9e38f98,52,55),(0xd1693cc3a5a60,52,57),(0xd3c4f672949d8,54,56),(0xd32f69cd63f80,54,58),(0x2503ff6e9d6980,55,57),(0x1f2f34b6f17be0,55,58),(0x26eca2ea506d38,56,57),(0x26bf0014246cc0,56,58),(0x1f83d1c6627f88,57,57),(0x82bf2280b64d8,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t12001 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12001

namespace W113Vega13.C00.N12002
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12002
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12002.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x72597a1972d58aa,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0x2fee77c0a57c44c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013202]⟩,⟨2,0xc69a7f935b99dde,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,0x2f050f590ba1c50,0x111201000011,[.raw 2 0x357dff5 12 0x1320131012d060130022404]⟩,⟨2,0x351e8c3deb76242,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402013202]⟩,⟨2,0x10e3b80fa6f880a6,0x1001010111200,[.raw 2 0x1f7757f 6 0x13002013102]⟩,⟨2,0xad4c55d3a7f0a30,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x270dd6d5166b39a,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x9ac94e2ef5ce46,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x2dd2529c3588314,0x111001020011,[.raw 2 0x357dff5 8 0x137020130022404]⟩,⟨2,0x1b470157c22fd1e,0x110201000111,[.raw 2 0x35fdfd5 8 0x13102012d020704]⟩,⟨2,0x3dc0af06be57658,0x110211000111,[.raw 2 0x35f5fd5 19 0x53605330532041f021b0219020f0f0f012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12002.length) := [(0xd366f70744ddab8,1,32),(0xf2523255bf5a5a0,1,33),(0x860781be0319778,3,13),(0x392725472ccb9c58,3,15),(0x13cf6f416df3daf8,3,33),(0x3a46506c8a8cc766,13,35),(0x10740a7c5ead12e0,13,59),(0x696c0e870db8d8,14,30),(0x2c2eca53e0f0eac,14,51),(0x208ab06fcbc013d6,14,58),(0x165a5df7df791e54,15,36),(0x746e9bf6934c94c,15,58),(0x10f5ca32cf24e00,15,59),(0x258dfa2b80a0b0,16,32),(0x116587304f0a73c8,19,35),(0x1c799387e70b7dc,21,35),(0xb866ffcb9c9c54,22,30),(0x11784a67f50d7d12,22,35),(0x3033597ca5d58f20,22,36),(0x192452a7cac8e86,22,48),(0xee5894851b59b9c,24,24),(0x296eb9f40d9361f8,24,53),(0xd96371e9113454f,24,59),(0x95fb3fa94b883ae,25,45),(0xc700e5a2fd5ad22,25,53),(0xa1a0632df28f564,25,58),(0x3cd3f6d72d113044,26,35),(0x149d882795cd43c,26,57),(0x12c454e57e5b2833,26,59),(0xe1ca55740340a50,28,36),(0x73a3c2aa1f54d00,29,45),(0xc50fe9d2f9cefa,29,57),(0x816dfb3235d6586,29,59),(0x43fde433f624ea,30,40),(0x27408a6edc3803a,30,47),(0x8a07788bf567ada,30,53),(0x1960a21b5e1d0c0,30,58),(0x2d8134e48b7d86,31,38),(0xb573a8ab868b1e,31,39),(0xf835cbbfc212f80,31,50),(0x1769662c31705bcc,31,51),(0x27129ea816b7d40,32,33),(0x43d728cb3c93800,32,34),(0x4b134e492211228c,32,45),(0x35ad2d52d521ba0,32,52),(0x146c105964798e27,32,59),(0x6bbd159c66229a3e,33,35),(0x89bc85d580a7bdf0,33,36),(0x1f50571c60301b4e,33,45),(0x1c81a74c70f59c2,33,52),(0x1aed1fc6c92e6e6,33,56),(0xbfdbeacbb7511e4,33,57),(0xd420d69d80258ed,33,59),(0x76a5080c1697171,35,38),(0x964335c746a402,35,39),(0x1cc045106477533,35,41),(0x896ca6d3ea4095b,35,42),(0x35d1cbecbb300b8,36,38),(0x22cbab3219db2b0,36,40),(0x1f6b2795530be4c,36,42),(0x645f7a2f179d15,39,44),(0x453c7de1caf428,39,48),(0x1146ccf83919a4a,39,50),(0x1483ed530869dbc,39,51),(0x4057ba9ff3808eb,44,49),(0x366f0d1c53a58468,44,51),(0x2a1e46854ca6e6ad,44,54),(0x29ee6c6abcea32e6,45,45),(0x7b0e606909ae3e2,45,47),(0x37c0780d7897ce08,45,55),(0x7f303ad34be745f6,45,57),(0x339745272e4fab4,46,48),(0x14152a4011a300b2,47,47),(0x19f8640509936285,50,50),(0x89772320ce4c45b,52,52),(0x1eb86cf6231e6b3c,52,56),(0xaf469b902bf0963,52,57),(0x29caf88cbe9e30d0,54,59),(0x12669bb6f6a5bd80,55,57),(0x2a66797f05dc300,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t12002 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12002

namespace W113Vega13.C00.N12003
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12003.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1a8c1,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402013202]⟩,⟨2,0x1f643,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,29608,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x29a47,0x1001010111200,[.raw 2 0x1f7757f 6 0x13002013102]⟩,⟨2,0x1a9c2,0x110101000211,[.raw 2 0x35ddff5 6 0x13102013002]⟩,⟨2,67333,0x120100111100,[.raw 2 0x37df55f 8 0x139020404012b02]⟩,⟨2,54224,0x110201000111,[.raw 2 0x35fdfd5 8 0x13102012d020704]⟩,⟨2,75689,0x110211000111,[.raw 2 0x35f5fd5 19 0x53605330532041f021b0219020f0f0f012d02]⟩,⟨2,49763,0x1002100110000,[.raw 2 0x1fdf5ff 25 0x135020539053314320a300221021f021a0211020e14031415]⟩,⟨2,2777,0x110201001111,[.raw 2 0x35fdf55 10 0x1310203040135020704]⟩,⟨2,7314,0x112011001111,[.raw 2 0x35f5f55 25 0x539053314320a300221021f021a0211020e14031415013502]⟩,⟨2,34612,0x1001210110000,[.raw 2 0x1f775ff 10 0x1350207040131020304]⟩,⟨2,13302,0x120100101100,[.raw 2 0x37df75f 8 0x13902012b020404]⟩,⟨2,50125,0x110100201100,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩,⟨2,94387,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013902]⟩,⟨2,3987,0x1021011010011,[.raw 2 0x1f75df5 8 0x12b020404013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12003.length) := [(9177,0,0),(18488,0,1),(18547,0,2),(18512,0,3),(18467,0,4),(18741,0,5),(18664,0,6),(18857,0,7),(18678,0,8),(18660,0,9),(18167,0,10),(18295,0,11),(18070,0,12),(9201,1,1),(18434,1,2),(18530,1,3),(18515,1,4),(18556,1,5),(18370,1,6),(18756,1,7),(18578,1,8),(18513,1,9),(18570,1,10),(18433,1,11),(18454,1,12),(0x39e05,1,18),(0x1d8c3b,1,43),(92181,1,47),(81052,1,52),(0xa81e0,1,54),(9218,2,2),(18505,2,3),(18514,2,4),(18527,2,5),(18431,2,6),(18722,2,7),(18530,2,8),(18541,2,9),(18570,2,10),(18450,2,11),(18505,2,12),(9256,3,3),(18491,3,4),(18506,3,5),(18556,3,6),(0x2140e4,3,7),(18513,3,8),(18538,3,9),(18515,3,10),(18527,3,11),(18519,3,12),(0x16efb6,3,13),(0x53028,3,25),(0x175d4d,3,33),(0xddaec,3,36),(0xd010b,3,51),(9162,4,4),(18621,4,5),(18469,4,6),(18978,4,7),(18617,4,8),(18558,4,9),(18466,4,10),(18352,4,11),(18271,4,12),(0x265864,4,45),(9120,5,5),(18327,5,6),(17989,5,7),(18270,5,8),(18352,5,9),(18844,5,10),(18724,5,11),(19065,5,12),(8991,6,6),(18591,6,7),(18316,6,8),(18380,6,9),(19053,6,10),(18555,6,11),(19144,6,12),(8445,7,7),(18008,7,8),(18165,7,9),(18860,7,10),(19104,7,11),(19501,7,12),(0x2aefb,7,48),(0x1cd94f,7,57),(9149,8,8),(18386,8,9),(18843,8,10),(18736,8,11),(19110,8,12),(9174,9,9),(18751,9,10),(18662,9,11),(18796,9,12),(8940,10,10),(18356,10,11),(17677,10,12),(9163,11,11),(18129,11,12),(12282,11,47),(8507,12,12),(0x394239,12,35),(19266,15,35),(0x195e0,17,35),(0x3c341,18,36),(16692,18,51),(0x31516,21,35),(0x98419,23,35),(0x7ed99,24,45),(0x42a61,25,35),(0x2cc9b,25,36),(0x57142,25,45),(0x88c39,26,35),(0x89f24,26,36),(4596,26,39),(0x2fd4e,30,57),(0x37d65,31,36),(0x303d5,32,35),(0x9258a,32,45),(0x651bb,32,53),(0x1d9bb7,33,35),(0x5cc01,33,36),(2072,33,39),(0x782ca,34,44),(0x32915,34,54),(0x10417e,35,48),(38526,35,54),(0x7b3ce,36,44),(0x2fbb16,36,51),(0x13e792,36,52),(17939,39,51),(11965,39,57),(0x6aae4,44,47),(1488,44,51),(0x37410,44,56),(27206,44,57),(0x973dc,45,47),(0x10ea05,45,48),(2003,45,51),(0x45110,45,53),(0x55a84,45,54),(0x705a4,46,48),(0x92577,47,47),(0x71348,47,53),(0x266f7,47,55),(0x5b776,47,56),(83810,48,48),(0xd072c,48,50),(0x133c70,48,53),(0x1a15fb,48,56),(0xf2de8,48,57),(0x6c801,50,51),(19836,50,57),(71426,52,54),(0x7f5d2,52,56),(0x25299,53,53),(0x7e2c7,54,55),(0x5f753,56,57),(0xc5904,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(910,![13,3,2,0,8,-17,-13,-36,-17,-10,22,14,40]),(861,![7,-14,-13,0,-11,-1,-35,40,-1,-2,27,-12,15])]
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
theorem conclusion : AffineWireTree.Solves t12003 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12003

namespace W113Vega13.C00.N12004
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12004
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12004.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xc65942a46feda88f8,0x1001010111200,[.raw 2 0x1f7757f 6 0x13002013102]⟩,⟨2,0xcd43f59d98c0da280,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020404013202]⟩,⟨2,0x23da460ce53acf084,0x1002100111100,[.raw 2 0x1fdf55f 15 0x13401330130012d0209020b013202]⟩,⟨2,0xbfd0c72c8b610c25c,0x1001010100112,[.raw 2 0x1f777d7 6 0x12e02012f02]⟩,⟨2,0x2025eca94b767523,0x1001210100110,[.raw 2 0x1f777d7 21 0x23701360135013302320130020904010211012f02]⟩,⟨2,0x1040378d022c0dfc0,0x110201011001,[.raw 2 0x35fdd7d 21 0x12f02023701360135013302320130020904010211]⟩,⟨2,0x47c7c69f5c258866a,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x3c040250012b1db38,0x110101000211,[.raw 2 0x35ddff5 6 0x13102013002]⟩,⟨2,0x15d273178a08d7975,0x1000210101110,[.raw 2 0x1ff7757 21 0x13702010401360135013302320130022f0209020f]⟩,⟨2,0x2f604241be149935a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2ab417860cef8c7e8,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x9571d675cd0a9156,0x110121000011,[.raw 2 0x35ddff5 8 0x132022404013002]⟩,⟨2,0x2751e8713b91adfe2,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12d02053605330532041f021b0219020f0f0f]⟩,⟨2,0x1d748d208ca7ad8f5,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x558403f975d4a0f58,0x1000120101100,[.raw 2 0x1fdf75f 8 0x137020132020404]⟩,⟨2,0x4d1139e266dab68e1,0x1001210100100,[.raw 2 0x1f777df 21 0x237013601350133023201300209020f012f020104]⟩,⟨2,0x43b13ac537c3df38e,0x111021000011,[.raw 2 0x357dff5 8 0x132020137020404]⟩,⟨2,0xce2747ea1bbf4e70,0x111201000011,[.raw 2 0x357dff5 12 0x1320131012d060137020404]⟩,⟨2,0x35a8e5ba7e8e1c434,0x110211000011,[.raw 2 0x35f5ff5 17 0x132022404013401330130012d0209020b]⟩,⟨2,0x1f1c1aefb63f94aa,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xfda6560f6bcf4f0a,0x111201010001,[.raw 2 0x357ddfd 21 0x1360135013302320130022f0209020f0137020104]⟩,⟨2,0xdfd5a74960b5337c,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12004.length) := [(0x1caede7cd52f7e370,1,38),(0x36bbe7123b984b5a,1,39),(0xc18a65692a1c87e40,3,15),(0x2506aa23fe2f894e0,3,41),(0x8f817525e9f183ea0,13,14),(0x1ecf149d870a15b98,13,22),(0x6eb272340073f0d6c,13,43),(0x270dc7bbfd766f704e,13,45),(0x2ffb1995e03b01c90,14,14),(0x1ecf149d870a15b98,14,25),(0x32d1ef348a2c184744,14,35),(0x98853f40c4ce5f70,14,39),(0x3fbfb64e76d85fa52,14,43),(0x2868f8f41c7e51cde,14,54),(0x1eb2bc69b84c2d8ede,15,55),(0x13c7e678a3f4568b40,16,33),(0x19b5df7173309d3514,16,48),(0xa798f243f52e4cb7c,17,54),(0x3360b5ff321adb510,18,33),(0x15f0274dd31b3155c4,20,55),(0x4022db5f03675bfce,21,55),(0x13211f7258f1c5c0c,24,30),(0x273884f55d7715f8e8,24,35),(0x324c8a2050626d8342,24,45),(0x2ce33bc9f98b3415ee,24,53),(0xd36ff6bd4f7932324,25,33),(0x1501f235aaa7445760,25,45),(0x143afc85335fa008b2,25,48),(0x34127909ae4f6843ec,26,35),(0xd7b7864ae5e7def8e,26,48),(0x93b1e1b297e72c890,26,55),(0xe1b2d08f3de826686,27,44),(0x1fd1c0ffe26bc3f4c4,27,50),(0x112571b88b85220f94,27,53),(0x3e9331ef403c9986b6,27,55),(0x1bbc046fc77e3e5670,29,45),(0x198692ef6734bc3032,29,50),(0x2b75f0d43738e8460,30,51),(0x7bcffb4c76c6bec00,31,32),(0x50e386f5145974eac,32,33),(0x3ebe6af4c30e5e6248,32,45),(0x2add0a8388e1f59b8,33,33),(0xfdf79f6a24639f6a0,33,52),(0xe5ac7e036037519b8,33,55),(0x75849ccd8c44dfe0c,35,38),(0x781e817351419cc72,35,41),(0xbf735c6ce02f14bd0,35,42),(0x5d7932056c10bc55,38,45),(0x18866bd5e841692aa,38,50),(0x62441fa4dee441b1,38,53),(0x1d1367c9b3cbd1aad,38,55),(0x11c64c565ba7bf36f,39,48),(0xc908e4a7b6ac814c,39,50),(0xacaf6313e7f61a61,39,51),(0xf238e46773845ad1,39,54),(0x1332db953f01e238,40,45),(0x15fd242a7dd5f74d,40,53),(0x770c30973345620b,41,45),(0x428bfe37eb665edc,42,44),(0x1776cf5d3a42b3a83,42,51),(0x1f7ce493bc18fc2c1,42,55),(0x1a2fe5da9e4f3bfcb6,44,51),(0x2906e1ca2e934bc164,47,47),(0x17976d5b884220796f,51,51),(0x9c5450531d9054965,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t12004 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12004

namespace W113Vega13.C00.N12007
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12007
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12007.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x379e83f,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x28fce2c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402013202]⟩,⟨2,0x4deb6a7,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013102]⟩,⟨2,0xc33a271,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,0x29789a1,0x1001210110000,[.raw 2 0x1f775ff 12 0x13502070401360134013106]⟩,⟨2,0x405625f,0x1001010111200,[.raw 2 0x1f7757f 6 0x13002013102]⟩,⟨2,0x45d311d,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12d021e3705321e3101290a24161f3c0d]⟩,⟨2,0x53b7fb8,0x1001010110200,[.raw 2 0x1f775ff 10 0x1370201360134013106]⟩,⟨2,0x6fbd422,0x110101000211,[.raw 2 0x35ddff5 6 0x13102013002]⟩,⟨2,0x8aa3ed,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x3aeb2a,0x12011001011,[.raw 2 0x3df5f75 17 0x136020137013501340131020b0209020d]⟩,⟨2,0x17d5aac,0x112011000011,[.raw 2 0x35f5ff5 10 0x1320201310130012d06]⟩,⟨2,0x10d7b99,0x11211000011,[.raw 2 0x3d75ff5 21 0xf3728362d350f3305320129121f041b3711013402]⟩,⟨2,0x4836fba,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013402]⟩,⟨2,0x3fd9324,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0xf677bc,0x110211000111,[.raw 2 0x35f5fd5 17 0x1e3705321e3101290a24161f3c0d012d02]⟩,⟨2,0x85698f,0x112011001111,[.raw 2 0x35f5f55 12 0x13601310130020b08013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12007.length) := [(0xd4914,0,0),(0x1a9693,0,1),(0x1a94c7,0,2),(0x1a95cb,0,3),(0x1a950b,0,4),(0x1a9669,0,5),(0x1a96e0,0,6),(0x1a95c5,0,7),(0x1a96b1,0,8),(0x1a963e,0,9),(0x1a9672,0,10),(0x1a977f,0,11),(0x1a9444,0,12),(0xd4a21,1,1),(0x1a9766,1,2),(0x1a95ae,1,3),(0x1a94cc,1,4),(0x1a9661,1,5),(0x1a935b,1,6),(0x1a98e2,1,7),(0x1a9650,1,8),(0x1a9670,1,9),(0x1a940d,1,10),(0x1a94aa,1,11),(0x1a94db,1,12),(0x173b8218,1,47),(0x1859ac32,1,56),(0xd49d5,2,2),(0x1a95ba,2,3),(0x1a98ec,2,4),(0x1a9444,2,5),(0x1a96fb,2,6),(0x1a9368,2,7),(0x1a9428,2,8),(0x1a9447,2,9),(0x1a98a3,2,10),(0x1a9622,2,11),(0x1a987f,2,12),(0x45216dc0,2,35),(0xd4afe,3,3),(0x1a959c,3,4),(0x1a95c1,3,5),(0x1a95a9,3,6),(0x1a95e2,3,7),(0x1a959b,3,8),(0x1a95df,3,9),(0x1a95dd,3,10),(0x1a95ce,3,11),(0x1a95a9,3,12),(0xd4807,4,4),(0x1a9866,4,5),(0x1a95b9,4,6),(0x1a978e,4,7),(0x1a98ae,4,8),(0x1a9881,4,9),(0x1a9179,4,10),(0x1a95b0,4,11),(0x1a90a1,4,12),(0x11bc3cd86,4,45),(0xd4a1a,5,5),(0x1a9620,5,6),(0x1a93f7,5,7),(0x1a9413,5,8),(0x1a93f9,5,9),(0x1a97fb,5,10),(0x1a9593,5,11),(0x1a9894,5,12),(0xd4820,6,6),(0x1a9de5,6,7),(0x1a9622,6,8),(0x1a9674,6,9),(0x1a93aa,6,10),(0x1a94d3,6,11),(0x1a943c,6,12),(0x27dfc06,6,54),(0xd444c,7,7),(0x1a9411,7,8),(0x1a939d,7,9),(0x1a99e3,7,10),(0x1a9658,7,11),(0x1a99c5,7,12),(0xd49ff,8,8),(0x1a943a,8,9),(0x1a980f,8,10),(0x1a95b0,8,11),(0x1a9892,8,12),(0xd49d3,9,9),(0x1a9866,9,10),(0x1a95e6,9,11),(0x1a9878,9,12),(0xd48a8,10,10),(0x1a953f,10,11),(0x1a91d4,10,12),(0x11a5092cb,10,35),(0xd4ab0,11,11),(0x1a961f,11,12),(0xd486d,12,12),(0x1b395e4d,12,44),(0x3799f164,13,35),(0x347a171,13,45),(0xd3e2591,13,53),(0x411d5ac,15,35),(0xc30b913,15,45),(0x1411354c,15,54),(0x1d7b3801,16,36),(0x299cf5b2,16,48),(0xa9fd11,17,53),(0x91bd8fb,18,35),(0x3936014,18,52),(0x14757da3,19,35),(0x12bd6b7d,21,54),(0x2ffc88c9,22,36),(0x44e5f0c,23,53),(0x5c84a27,23,54),(0x2fa7adf0,24,53),(0x1b64fe25,25,45),(0x294f4a57,26,35),(0x4175a0,26,39),(0x2a30c09,26,52),(0x13c8800,27,35),(0x1933f70,28,36),(0x27ba929,28,52),(0xe9e465,30,54),(0x49e6c38b,32,36),(0xb781b73,32,45),(0x947c188,32,53),(0x4cb85d2f,33,35),(0x22688e63,33,36),(0xf4bcbffc,34,36),(0x3acb4c23,34,56),(0x1984ae8,35,38),(0x70e77ef,35,42),(0x4095382d,36,47),(0xcd998a9f,36,49),(0x1155d99b,36,51),(0x8c01b84,36,54),(0x328a92d,37,54),(0x549436,39,46),(0x28f0b2,39,51),(13812,40,53),(0x99b152,42,54),(0x1f6bd8e,43,44),(0x585c98f,43,55),(0x109ee9f,43,56),(0x1c7abbe5,44,45),(0x17f6c99,44,47),(0x1bfb7e49,44,49),(0x116ebfc2,44,51),(0x1934579a,45,55),(0x11efe337,45,56),(0x20c8def8,46,55),(0x471dd23,46,56),(0x1a0529d0,47,56),(0x1a5f9385,50,55),(0x18c77e24,51,56),(0x30d693c7,52,52),(0x1054a513,53,55),(0xd586d12,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x530ee6,![2,0,0,0,-1,1,-3,3,1,1,-3,1,-4]),(14899,![5,14,40,0,-10,4,22,-39,4,4,-25,-36,-20]),(0xceb7c,![17,2,-3,0,15,-13,17,-40,-13,-13,16,-10,24]),(0x2bb97,![18,-11,-15,0,32,-15,-34,40,-15,-15,13,0,24]),(56757,![25,-16,32,0,-32,14,-14,19,14,16,-40,-16,-22]),(0x103af2,![1,18,-13,0,9,-5,28,-40,-5,-6,7,7,13]),(0x156bc9,![3,6,-8,0,27,-18,-7,26,-18,-8,3,0,40])]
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
theorem conclusion : AffineWireTree.Solves t12007 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12007

namespace W113Vega13.C00.N12008
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12008
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12008.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,72587,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,25286,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402013202]⟩,⟨2,51069,0x1002100110100,[.raw 2 0x1fdf5df 25 0x53805370f3505330221021a02180211020e14130136020b04]⟩,⟨2,27278,0x1002100111100,[.raw 2 0x1fdf55f 23 0x538053305300f2d0221021a02180211020e1413013202]⟩,⟨2,15576,0x1100102110100,[.raw 2 0x17df5df 10 0x134012c012b06013602]⟩,⟨2,17592,0x1000120110100,[.raw 2 0x1fdf5df 10 0x1370224040136020b04]⟩,⟨2,79380,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,0x27025,0x1001010110200,[.raw 2 0x1f775ff 10 0x1370201360134013106]⟩,⟨2,73935,0x120100111100,[.raw 2 0x37df55f 12 0x13801360134020408012b02]⟩,⟨2,15801,0x1002100110000,[.raw 2 0x1fdf5ff 25 0x1350205380a36053205300221021f021a0211020e0a0b0f15]⟩,⟨2,332,0x1001200111000,[.raw 2 0x1f7f57f 23 0x12d0205381e371e3101290a241a1f021b0219020d4613]⟩,⟨2,0x18b3f,0x1001210110000,[.raw 2 0x1f775ff 12 0x13502070401360134013106]⟩,⟨2,99329,0x110101000211,[.raw 2 0x35ddff5 6 0x13102013002]⟩,⟨2,15381,0x110101001211,[.raw 2 0x35ddf75 10 0x1360134013106013702]⟩,⟨2,87726,0x1001011210011,[.raw 2 0x1f75df5 26 0x12a01290128012701261421141a461901af1101380136013406]⟩,⟨2,0x19629,0x110211000111,[.raw 2 0x35f5fd5 23 0x5381e371e3101290a241a1f021b0219020d4613012d02]⟩,⟨2,53788,0x110100201100,[.raw 2 0x35dff5f 26 0x1380136013406012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12008.length) := [(6743,0,0),(13389,0,1),(13263,0,2),(13302,0,3),(13395,0,4),(13230,0,5),(13262,0,6),(13321,0,7),(13205,0,8),(13314,0,9),(13248,0,10),(13183,0,11),(13299,0,12),(0x189a23,0,35),(6641,1,1),(13243,1,2),(13235,1,3),(13378,1,4),(13243,1,5),(0x3df5b,1,6),(13279,1,7),(13279,1,8),(13266,1,9),(13276,1,10),(13302,1,11),(13244,1,12),(0x4f215,1,18),(92539,1,36),(0x6d598,1,43),(0xa8789,1,47),(6658,2,2),(13305,2,3),(13310,2,4),(13313,2,5),(13271,2,6),(13262,2,7),(13340,2,8),(13253,2,9),(13303,2,10),(13318,2,11),(13288,2,12),(6645,3,3),(13367,3,4),(13306,3,5),(13276,3,6),(13245,3,7),(13339,3,8),(13258,3,9),(13280,3,10),(13295,3,11),(13281,3,12),(0x56e00,3,15),(6650,4,4),(13301,4,5),(13259,4,6),(13318,4,7),(13220,4,8),(13327,4,9),(13265,4,10),(13206,4,11),(13324,4,12),(0x436dd2,4,35),(6678,5,5),(13285,5,6),(13278,5,7),(13321,5,8),(13279,5,9),(13287,5,10),(13307,5,11),(13321,5,12),(6663,6,6),(13285,6,7),(13330,6,8),(13290,6,9),(13318,6,10),(13345,6,11),(13257,6,12),(6636,7,7),(13303,7,8),(13269,7,9),(13291,7,10),(13302,7,11),(13270,7,12),(6647,8,8),(13310,8,9),(13340,8,10),(13332,8,11),(13292,8,12),(6639,9,9),(13284,9,10),(13307,9,11),(13277,9,12),(6661,10,10),(13361,10,11),(13255,10,12),(6678,11,11),(13288,11,12),(6652,12,12),(0x36ec19,12,35),(0x22fd7,13,52),(0x46bb4,13,53),(0x2bb8b,15,45),(42131,15,52),(0x7f68a,16,48),(63614,16,52),(19671,16,56),(0x5e259,19,35),(0x7a088,19,36),(0x34e17,23,35),(0x1c4fe,23,54),(0x65672,24,45),(0x7548b,24,53),(0x2caaf,25,45),(0x4cfef,25,54),(0x5daa4,26,35),(0xc9b3c,26,36),(12718,26,39),(18801,27,35),(0x7ae41,29,35),(0x4e6b2,29,53),(0x4131a,30,54),(0x32185,30,56),(0xa0978,31,36),(0x6094e,31,56),(0x8c570,32,45),(0x2a6fb,32,53),(64818,32,56),(0x4a38a,33,35),(8248,33,36),(0x552a0,33,52),(0x433e3,33,53),(0x5eaf1,34,47),(10597,35,41),(0x162451,35,51),(0x181e32,36,44),(0x6f45f,36,45),(0xc807f,36,46),(0x2c38b4,36,51),(0x1046c9,36,56),(6094,38,56),(8363,39,44),(3909,39,51),(20638,39,56),(13522,41,52),(0x29621,43,51),(0x4ed30,44,44),(0x824b0,44,45),(0x18b96,44,54),(0x64d24,45,53),(0x137d4f,45,55),(0x19be2,46,54),(0x127d3e,46,55),(0x9c997,47,47),(58948,47,51),(0xb39f2,47,53),(0x1347d3,48,56),(0x3d208,50,51),(0x91751,50,55),(0x2af24,51,54),(30707,53,53),(0xbb618,53,55),(0x8d89d,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(34416,![2,-1,1,0,0,1,-2,3,1,1,-4,1,-4]),(0x1e934,![1,2,1,0,0,0,3,-4,0,0,-2,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t12008 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12008

namespace W113Vega13.C00.N12009
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12009
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12009.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x21a7e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402013202]⟩,⟨2,0x25833,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,38991,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013402]⟩,⟨2,0x1d9fc,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x19bdc,0x112011000011,[.raw 2 0x35f5ff5 15 0x13202013401330130012d0209020b]⟩,⟨2,83755,0x1001010112100,[.raw 2 0x1f775df 6 0x13002013702]⟩,⟨2,0x21a14,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013102]⟩,⟨2,55382,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,48908,0x110101002011,[.raw 2 0x35ddff5 6 0x13702013002]⟩,⟨2,44768,0x112101000011,[.raw 2 0x35ddff5 15 0x1370135013201310209020b013002]⟩,⟨2,19504,0x110101000211,[.raw 2 0x35ddff5 6 0x13102013002]⟩,⟨2,52663,0x110211000111,[.raw 2 0x35f5fd5 23 0x5330532052e052c0a24041f021b020f020d1413012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12009.length) := [(5239,0,0),(10595,0,1),(10717,0,2),(10629,0,3),(10526,0,4),(10744,0,5),(10780,0,6),(10709,0,7),(10833,0,8),(10910,0,9),(10518,0,10),(10978,0,11),(10215,0,12),(5113,1,1),(10716,1,2),(10672,1,3),(10445,1,4),(10851,1,5),(10583,1,6),(10842,1,7),(10798,1,8),(10727,1,9),(10785,1,10),(0x5fead,1,11),(10184,1,12),(8927,1,39),(18501,1,40),(4926,2,2),(10674,2,3),(11153,2,4),(10635,2,5),(9940,2,6),(11455,2,7),(10608,2,8),(10618,2,9),(10881,2,10),(11437,2,11),(10733,2,12),(5349,3,3),(10667,3,4),(10696,3,5),(10646,3,6),(10677,3,7),(10711,3,8),(10694,3,9),(10693,3,10),(10711,3,11),(10695,3,12),(5086,4,4),(10890,4,5),(10806,4,6),(10415,4,7),(11019,4,8),(10962,4,9),(10358,4,10),(10656,4,11),(9777,4,12),(0x934db,4,52),(5250,5,5),(10907,5,6),(10548,5,7),(10465,5,8),(10402,5,9),(10881,5,10),(10422,5,11),(11385,5,12),(4712,6,6),(11647,6,7),(10881,6,8),(10982,6,9),(10589,6,10),(11607,6,11),(9757,6,12),(0x4b2f5,6,53),(4888,7,7),(10528,7,8),(10471,7,9),(10692,7,10),(9698,7,11),(11376,7,12),(5234,8,8),(10376,8,9),(10846,8,10),(10393,8,11),(11361,8,12),(5039,9,9),(11217,9,10),(10115,9,11),(11771,9,12),(5082,10,10),(10926,10,11),(9994,10,12),(0x13016d,10,36),(0x44f98,10,54),(4643,11,11),(11760,11,12),(0x39506b,11,35),(4095,12,12),(0xf0493,12,35),(0xe651f,13,35),(0x66ce0,13,53),(0x52567,13,55),(0x77b39,14,35),(0x5eae0,15,54),(80612,16,48),(0x73878,17,35),(7738,18,35),(88216,20,54),(0xb312c,21,35),(0x33dcb,21,54),(0x81378,22,35),(0x149f57,22,36),(96723,22,44),(11256,22,54),(41660,25,26),(0x2f5a3,25,33),(0x1baf9,25,34),(0x63fdb,25,45),(0x25b14,25,47),(21226,25,51),(0x3a8c8,25,53),(0x2ec4a,25,55),(0x54114,26,35),(6559,26,39),(61578,26,52),(0x18bb1,28,54),(93089,29,36),(76124,29,54),(87738,29,55),(0x2e3e9,32,35),(0x1023d5,32,36),(96810,32,44),(0x6460f,32,53),(0x9c6f0,32,55),(0xae5d7,33,35),(0x24577,33,36),(1496,33,39),(0x248d5,33,52),(38897,33,53),(0xb534f,33,55),(0x3d984c,34,36),(0x68668,34,44),(0xa31e3,34,48),(0x7da14,35,35),(0xf399c,36,45),(0x20c32,36,48),(0x9eb19,36,52),(17673,37,54),(7618,39,44),(6201,39,51),(1106,41,54),(0x1d943,43,54),(0xc1707,44,51),(0x167e94,44,53),(0x6c0e1,44,55),(0x200e3,45,47),(0x1dbd5e,45,48),(0xb47cf,45,53),(0x2bada,47,52),(0x45db9,47,55),(1202,51,55),(0x11471b,52,52),(0xbc696,52,53),(0xe04bd,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(953,![0,9,7,0,10,-12,31,-19,-12,-11,5,-18,40]),(254,![4,-29,-38,0,26,-7,-15,31,-7,-30,40,8,19]),(696,![14,22,-22,0,24,-11,-18,10,-11,-17,12,4,40]),(129,![11,-7,21,0,-6,-3,16,-24,-3,-19,12,-40,20]),(9701,![2,0,1,0,2,-3,3,-4,-3,4,-3,3,2])]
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
theorem conclusion : AffineWireTree.Solves t12009 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12009

namespace W113Vega13.C00.N12013
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12013
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12013.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,60859,0x1100120111100,[.raw 2 0x17df55f 10 0x1300224020b06013402]⟩,⟨2,0x1b2d7,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013102]⟩,⟨2,0x266f4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,0x24b80,0x1001010111200,[.raw 2 0x1f7757f 6 0x13002013102]⟩,⟨2,31241,0x1002100111000,[.raw 2 0x1fdf57f 10 0x12d0201320131013006]⟩,⟨2,82837,0x1001200111000,[.raw 2 0x1f7f57f 23 0x12d0205330532052e052c0a24041f021b020f020d1413]⟩,⟨2,14772,0x1001010111020,[.raw 2 0x1f7757f 6 0x13702013102]⟩,⟨2,46626,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013402]⟩,⟨2,2646,0x1001100211000,[.raw 2 0x1f5fd7f 23 0x12d02053405320a31052e052c1e23041f0219040f1413]⟩,⟨2,0x20cf1,0x12011000011,[.raw 2 0x3df5ff5 12 0x1340201310130012d020b08]⟩,⟨2,54476,0x11021000011,[.raw 2 0x3d7dff5 10 0x1340201300224020b06]⟩,⟨2,7176,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,58271,0x110101000211,[.raw 2 0x35ddff5 6 0x13102013002]⟩,⟨2,1824,0x110101000121,[.raw 2 0x35ddfdd 6 0x13102013702]⟩,⟨2,64034,0x110201000111,[.raw 2 0x35fdfd5 8 0x13102012d020704]⟩,⟨2,21704,0x110211000111,[.raw 2 0x35f5fd5 23 0x5330532052e052c0a24041f021b020f020d1413012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12013.length) := [(6074,0,0),(11312,0,1),(10522,0,2),(11769,0,3),(11802,0,4),(10309,0,5),(10647,0,6),(9784,0,7),(10300,0,8),(10280,0,9),(10659,0,10),(11639,0,11),(11683,0,12),(5512,1,1),(10657,1,2),(11265,1,3),(11236,1,4),(10551,1,5),(10659,1,6),(10334,1,7),(10594,1,8),(10535,1,9),(10674,1,10),(11182,1,11),(11169,1,12),(5369,2,2),(10724,2,3),(10752,2,4),(10801,2,5),(10593,2,6),(10941,2,7),(10809,2,8),(10842,2,9),(10633,2,10),(10683,2,11),(10694,2,12),(5863,3,3),(11539,3,4),(10396,3,5),(10597,3,6),(9967,3,7),(10362,3,8),(10300,3,9),(10589,3,10),(0x18adc5,3,11),(0x2ac152,3,12),(54263,3,16),(0x66630,3,33),(0x20ce0f,3,34),(0x496d57,3,36),(0x6e7a1,3,44),(5754,4,4),(10325,4,5),(10623,4,6),(10094,4,7),(10293,4,8),(10341,4,9),(10631,4,10),(11499,4,11),(11363,4,12),(0x1ee012,4,35),(0x4a21ea,4,45),(5424,5,5),(10831,5,6),(10957,5,7),(10859,5,8),(10820,5,9),(10798,5,10),(10426,5,11),(10339,5,12),(5458,6,6),(10587,6,7),(10814,6,8),(10749,6,9),(10868,6,10),(10562,6,11),(10686,6,12),(5894,7,7),(10990,7,8),(11153,7,9),(10682,7,10),(10214,7,11),(10151,7,12),(5423,8,8),(10864,8,9),(10812,8,10),(10421,8,11),(10409,8,12),(5453,9,9),(10759,9,10),(10412,9,11),(10407,9,12),(5436,10,10),(10596,10,11),(10665,10,12),(49413,10,55),(5733,11,11),(11367,11,12),(0xf7267,11,48),(5688,12,12),(0xa6954,12,44),(0xa973a,12,47),(0xca70c,12,48),(0x7ee9e,12,54),(0x692ee,12,55),(0xb2ed1,13,35),(0x3c3c5,13,45),(41760,13,55),(0x33f52,14,55),(0x22c80,15,55),(39455,16,25),(46065,16,36),(0x9c554,16,48),(1495,16,53),(52244,16,54),(0x4bbb2,17,35),(94961,19,35),(0xbc295,20,35),(0x40da3,21,35),(0xb59d9,22,35),(0x58f37,22,36),(0x755af,23,35),(0x2c53e,23,45),(0x9bf54,24,45),(0x27a3f,29,35),(27158,29,45),(0x25c71,31,36),(0x7413b,32,36),(2718,32,53),(4387,32,54),(15501,32,55),(0x110691,33,35),(0x155ecc,33,36),(26109,33,53),(0x5a0b8c,34,36),(0x62384,34,44),(0x1cddf,34,48),(0x16c18e,35,50),(0x103fc5,35,53),(77854,36,39),(0xbe63e,36,47),(0x1e9712,36,49),(0xc59a2,36,52),(1811,39,54),(1636,40,45),(1852,41,45),(0x2b6ae,43,55),(0x123109,44,45),(0xa5be3,44,54),(0x13c4f5,45,48),(0x74dfd,45,53),(0xcf456,45,55),(0x49672,46,48),(0x30e9d,47,47),(58147,47,53),(0x942bf,47,55),(0x3bd87,48,50),(0x5f3f9,51,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(53745,![0,2,0,1,4,-2,4,-4,-2,-2,1,0,4]),(8528,![2,-4,0,1,3,-1,-2,3,-1,-1,1,2,1]),(704,![7,-10,-13,-40,-8,-6,9,4,-6,19,5,-20,21]),(653,![40,18,-4,31,30,-13,-3,-28,-13,-14,-3,27,27]),(71986,![2,-2,-3,2,0,-1,-1,4,-1,-1,3,-4,2]),(1682,![6,-3,-16,-4,-12,8,29,-40,8,-10,22,-16,-9])]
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
theorem conclusion : AffineWireTree.Solves t12013 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12013

namespace W113Vega13.C00.N12016
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12016
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12016.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x5532726e7cdaec29de4,0x1001012110001,[.raw 2 0x1f775fd 18 0x137013501340130012d022402230e013902]⟩,⟨2,0x2f202cb39d763658c96,0x1002100111100,[.raw 2 0x1fdf55f 25 0x5390a3805360533142d0221021802160211020e1915013202]⟩,⟨2,0x1c869d0bf74e35dbbb2,0x1100120111100,[.raw 2 0x17df55f 10 0x1300224020b06013402]⟩,⟨2,0x5365315c1567399e448,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,0x2e2908726e5a2574526,0x1001010110201,[.raw 2 0x1f775fd 10 0x138012f012e06013902]⟩,⟨2,0x1c03d899887147bd822,0x110101001210,[.raw 2 0x35ddf77 10 0x139020138012f012e06]⟩,⟨2,0x40432701eb0433bfca6,0x110102001110,[.raw 2 0x35dff57 18 0x139020137013501340130012d022402230e]⟩,⟨2,0x34e961aa092654ddad0,0x110101000211,[.raw 2 0x35ddff5 6 0x13102013002]⟩,⟨2,0xbab3da76bd0ff8fee6,0x10102101100,[.raw 2 0x3ddf75f 18 0x139013701340130012d022402230e013502]⟩,⟨2,0x1d557c20f9372e924e6,0x110101021001,[.raw 2 0x35ddf7d 8 0x12f020138020104]⟩,⟨2,0x36939ce8e02baf6dfea,0x120100111100,[.raw 2 0x37df55f 12 0x1390138012f022208012b02]⟩,⟨2,0xd9373268c5b011baee,0x111201000011,[.raw 2 0x357dff5 12 0x1320131012d060130022404]⟩,⟨2,0x2435093618036ada070,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12d021e3805321e3101290a24161f3c0d]⟩,⟨2,0x237c9afebec3deeb7e0,0x1001210111010,[.raw 2 0x1f77577 10 0x12d0207020106013702]⟩,⟨2,0xed874c80e754a3f0c4,0x1001010110210,[.raw 2 0x1f775f7 10 0x1380201040137020304]⟩,⟨2,0x3e900e6239e331719b2,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x13f0e1c6ba5153af024,0x21011000011,[.raw 2 0x3f75ff5 14 0x1340201390138012f0222020c0a]⟩,⟨2,0x1c1b7eae1b4840a728,0x12011000011,[.raw 2 0x3df5ff5 25 0x13402053905380a3605300f2d021d02110210040e0a0b1415]⟩,⟨2,0x3596ca93b971b4f694e,0x112011000011,[.raw 2 0x35f5ff5 25 0x1320205390a3805360533142d0221021802160211020e1915]⟩,⟨2,0x267e5f13a2d179c2dc0,0x10110201110,[.raw 2 0x3dd7f57 20 0x13901340130022402220a01370135012d022308]⟩,⟨2,0x2534728a2ed7e94c1fe,0x1101012010011,[.raw 2 0x1777df5 18 0x135020139013701340130012d022402230e]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12016.length) := [(0x39799e850689db7c2af8,3,15),(0x1674417e267e0bfe5d4,11,18),(0x210d198eff62e0346d40,12,13),(0xd3ec21a2b44f1caf470,12,26),(0x1ab031e3f0008dc6c74,12,33),(0x202516b9710f36686d0,13,18),(0xf6678f3740b0ff1a4e4,13,35),(0x1998934e71aaa46b14e,13,47),(0xb6108f4892c4f524658,13,53),(0xbe342b0956ca80402e,13,54),(0xc852f0035e94a313cc,14,14),(0x11830e8cff28043b2990,15,36),(0x30d23072e83e64593cc,15,54),(0xafee1b0f67235a4dd4,16,22),(0x822e8e55a608a3aee0,16,26),(0x22449ff9137fbbe48a0,16,31),(0x3d0da602cf1576223d2,16,47),(0x14c0c3a2b58ce5976f68,16,48),(0x585931a64de61a2ef0e,17,45),(0x271137d2429f21ad3a0,18,47),(0x1b585a5a9182a646d9c,18,53),(0x9deaf3ccecf42128fea,18,56),(0x1afe6de5ac2d251c8ac,19,35),(0x27f9b1c7fdfb5a69ae8,22,35),(0x49dddb84a5a378aa73c,23,34),(0x54c634d7fec2b9613c6,23,45),(0xadc59109af64605bb76,23,55),(0x14a37bdf7df92dd289c8,24,34),(0x1ae39c3f8c1618122796,24,45),(0x22b8d016b99cf34e6ae,24,52),(0x17de891cd79296692552,25,45),(0x2348e9b88d82ddab5a8,25,55),(0x7e21c8b25472b420864,25,56),(0x95ed8d646347fab32c,26,54),(0x230df6975214e558330,29,35),(0x8265905b841aebee120,29,36),(0x11a52650b0622ab68c8e,31,55),(0x4eab3dce11941dea128,31,56),(0x5e2eb53ba35702f34ec,32,36),(0x27a9ca888ce4194c2ff8,33,35),(0x325ca469022c66b6ea50,33,45),(0x7c2b66b9561698ad5e4,33,54),(0x131f49aa1ced7aeeb98e,33,55),(0x381eb43613377245268,34,38),(0x520fb678ad79c22a62,34,40),(0x168d7eabf5cb817a7b8,35,39),(0x39e6e1f42cc32e3dc84,35,41),(0x27db75c6592abf7c71c,35,42),(0x26c17f43087ce69e460,36,38),(0x26c8a446285de940800,36,41),(0x38ce0d3206b5e0b741a,38,45),(0x1be23ddb0a03f52bf48,38,55),(0x23289dce56dc5c44a8f,39,52),(0x6af891d086af5b2f2d,39,55),(0x18928c068eaaa0c13ef,39,56),(0xa92f9a5574309b693e,40,45),(0x707cbed694b0b0e538,40,47),(0x36434262fe442a1ed3,40,50),(0xfd042eb779f0d67fbe,40,52),(0x6ebd1f6e9da386775e,42,56),(0x19acd9da037640cc1729,44,44),(0x1bbf5b2921ebc11cd4db,44,45),(0x50c94bfdbc40285d993,44,57),(0x1c46e427b73dc15e2575,46,56),(0x19da666b64cf19e08ea,50,50),(0x78fcf3c31925a0e12d3,51,51),(0x45ff1cbb1c353f7331d,51,55),(0xcddd9099049c5c4f6eb,52,52),(0x4a29a3e250131e13cce,52,56),(0x199d74c69ad24d1fd4f,53,53),(0x459acc203d9fc750436e,57,57)]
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
theorem conclusion : AffineWireTree.Solves t12016 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12016

namespace W113Vega13.C00.N12017
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12017
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12017.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x90a3b763b5d7ba834e,0x1001010110002,[.raw 2 0x1f775ff 8 0x139020131020304]⟩,⟨2,0xc4780e2b4033f6010,0x1001010111002,[.raw 2 0x1f7757f 8 0x139020304013102]⟩,⟨2,0x7dc29d6d97483c936e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,0xabd5e4889be34fcea,0x1100120111100,[.raw 2 0x17df55f 10 0x1300224020b06013402]⟩,⟨2,0xb3954d32deb0764f0,0x1100102110100,[.raw 2 0x17df5df 10 0x12c020c040134020304]⟩,⟨2,0x5becdce05d9ad5752,0x1001010110200,[.raw 2 0x1f775ff 8 0x138020131020304]⟩,⟨2,0x3fb23a3d763ab70358,0x1001010111200,[.raw 2 0x1f7757f 6 0x13002013102]⟩,⟨2,0x4323a6848045feb62,0x12011000011,[.raw 2 0x3df5ff5 12 0x1340201310130012d020b08]⟩,⟨2,0x28f77d8b5edc2990f0,0x112011000011,[.raw 2 0x35f5ff5 10 0x1320201310130012d06]⟩,⟨2,0xda637a3c15f8877e6,0x11021000011,[.raw 2 0x3d7dff5 10 0x1340201300224020b06]⟩,⟨2,0x372ec6b6ca23ccc56,0x1002100111000,[.raw 2 0x1fdf57f 10 0x12d0201320131013006]⟩,⟨2,0x35d3da1efaa7c2288e,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12d021e3805321e3101290a24161f3c0d]⟩,⟨2,0x10f1d626122b43b2a0,0x110101000112,[.raw 2 0x35ddfd7 8 0x131020139020304]⟩,⟨2,0x392ab51a7e2e1a4cc8,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304013902]⟩,⟨2,0x4599dba8eebcd3194,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x466b69ba432c9def0,0x111201000011,[.raw 2 0x357dff5 12 0x1320131012d060130022404]⟩,⟨2,0xaf5f87115047fffc,0x111201001011,[.raw 2 0x357df75 14 0x1320131012d0203080138022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12017.length) := [(0x966ec9fbc2fc155970,1,32),(0xb5980b1cfc0b61aad0,3,14),(0x1e83ba79f49b6f264,3,38),(0x241abfad6efc42c52c0,12,13),(0x353a05928fc29d0543c,12,33),(0xe8d116a824b50ef08,13,14),(0x2c8e4c396b28236f7ec,13,35),(0xc97c0a8418c337cc0,13,45),(0x1945a799afd0f66178,13,55),(0x3b1c0a1f63f5080b4,14,39),(0xd5ef5585760759c40,14,53),(0x8db823517de82ece0,15,35),(0x7636a1699186892b12,15,45),(0x90421ceec9bed7364,15,55),(0xb23fbcf1b58cc2924,16,22),(0xb23fbcf1b58cc2924,16,23),(0x75f85adbd111c4194,16,24),(0x553aebf90975b06596,16,26),(0xc1ad6ffb53036d37c,16,30),(0x1689492dd1dbb4e178,16,31),(0x1dbd7c01af0a7ac10c,16,32),(0x3599a91af5cd52853,16,38),(0xf46f285fcef7e144,16,40),(0x66ae7b2e23bb3ab8b,16,48),(0xabd055578f73081ac,16,54),(0x47b4ea0b2721001628,18,56),(0x232b0cc5b237a6f90a,19,45),(0x1aa9b68be78ef6db1a,19,56),(0x98e941b42191bcb544,20,36),(0x44ef5f536b00ba4850,23,36),(0x3bdcc077e1e38e7144,24,34),(0x1516e8dfc2b49e44e1c,24,45),(0x1cdf3620ebecb99fa8,24,55),(0xe6938f9d252ebc4ddc,25,35),(0x19939c4b031a43b0000,25,45),(0x426dcb70995169cf86,25,51),(0x1d39721c619e475d9b8,26,35),(0x798c42fc73522ed8de,26,45),(0x77efa9e2be022cd31e,29,44),(0x164ed79dc09fee4,30,31),(0xb207cb1d66181f185c,30,36),(0x68ab73bdc04a0f046,30,52),(0x5588f88fb59828bae0,30,55),(0x50cb07d73deed36a40,31,31),(0x558a91bac33bf86e4,31,39),(0xe087508a6bdf3a2ad0,31,55),(0x19d09c60fbec74cea4c,32,36),(0x618f992f006fc49540,33,33),(0x27102bb033ff0106634,33,45),(0x4a5199409ca489068c,35,38),(0x8afe33d188c078cd0,35,40),(0x34d1f6c20f6ad9174e,35,41),(0x92e9fc943274069b4,36,42),(0x3bbadb4aaacc3e94b7,38,45),(0xb9719c329fff4cb,38,52),(0x8f4896164e17669f1,38,55),(0x5716ec814aeb74187,39,46),(0xecfc717ef5f89772f,39,50),(0x27fcf008d48297710a,39,56),(0x67ca6f40a5c38b66e,40,52),(0x131f63aff14de20eb7,41,45),(0x31981929fab4e2ead,42,52),(0x611db58ff20d8df621,44,45),(0x719989e56735f615be,44,46),(0x2787a1ffd4cea2847b,44,51),(0x2ca7e8b92aa5ad71e5,44,54),(0xb37a9f444cbe2259b2,46,56),(0xd1535daa99f4b00cf,48,55),(0xd9a0dc13f2d77fdd22,49,56),(0x164e0b18b2b70165f2,50,50),(0x22c39886ac702cd2f39,51,56),(0xb592ade8e8293a6a4c,52,52),(0x3a61428d75cf474937,53,55),(0x12ce42fb2c27a778d33,54,56),(0x12655442896eb88edd2,57,57)]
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
theorem conclusion : AffineWireTree.Solves t12017 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12017

namespace W113Vega13.C00.N12018
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12018
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12018.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,68238,0x11021000011,[.raw 2 0x3d7dff5 10 0x1340201300224020b06]⟩,⟨2,0x1f4ae,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013102]⟩,⟨2,87825,0x12011000011,[.raw 2 0x3df5ff5 12 0x1340201310130012d020b08]⟩,⟨2,0x1cea7,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,96266,0x1100102111100,[.raw 2 0x17df55f 12 0x1380130012c020c08013402]⟩,⟨2,80641,0x1100120111100,[.raw 2 0x17df55f 10 0x1300224020b06013402]⟩,⟨2,93309,0x1001010111200,[.raw 2 0x1f7757f 6 0x13002013102]⟩,⟨2,0x1c4d9,0x112011000011,[.raw 2 0x35f5ff5 10 0x1320201310130012d06]⟩,⟨2,0x23f47,0x110101000211,[.raw 2 0x35ddff5 6 0x13102013002]⟩,⟨2,32372,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,31535,0x110211000111,[.raw 2 0x35f5fd5 29 0x53705360f340a330f2e142c1e240e1f081b0410040f0a0d4619012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12018.length) := [(3261,0,0),(6162,0,1),(5012,0,2),(5943,0,3),(6253,0,4),(5438,0,5),(5788,0,6),(6197,0,7),(5422,0,8),(5863,0,9),(6338,0,10),(5699,0,11),(7180,0,12),(3481,1,1),(5405,1,2),(6100,1,3),(6265,1,4),(5587,1,5),(5348,1,6),(6079,1,7),(5536,1,8),(6077,1,9),(5627,1,10),(6694,1,11),(0x15f7e4,1,12),(0x74e9f,1,55),(3712,2,2),(5347,2,3),(4852,2,4),(6315,2,5),(7338,2,6),(4533,2,7),(6357,2,8),(6323,2,9),(5844,2,10),(4210,2,11),(4505,2,12),(3025,3,3),(6365,3,4),(5689,3,5),(5742,3,6),(6308,3,7),(5718,3,8),(5644,3,9),(6201,3,10),(6275,3,11),(6430,3,12),(0x3c2a37,3,34),(0x106c88,3,45),(0xbbfd7,3,51),(3577,4,4),(5329,4,5),(5703,4,6),(6522,4,7),(5389,4,8),(5089,4,9),(6450,4,10),(6661,4,11),(7503,4,12),(0x23a66f,4,45),(3159,5,5),(5857,5,6),(5840,5,7),(6349,5,8),(6163,5,9),(5698,5,10),(5833,5,11),(4660,5,12),(3718,6,6),(4487,6,7),(5831,6,8),(5689,6,9),(5842,6,10),(4317,6,11),(5816,6,12),(3680,7,7),(5815,7,8),(5645,7,9),(5963,7,10),(7544,7,11),(6290,7,12),(3175,8,8),(6155,8,9),(5661,8,10),(5837,8,11),(4659,8,12),(3265,9,9),(5448,9,10),(5817,9,11),(5199,9,12),(2940,10,10),(6110,10,11),(6473,10,12),(0x2e3c1d,10,36),(3982,11,11),(6436,11,12),(98099,11,25),(4662,12,12),(23349,12,25),(47901,12,33),(0x19b124,12,48),(0x21dcdf,12,56),(0xf5158,13,35),(11913,15,25),(10261,16,25),(52437,16,35),(0x5a4ee,16,36),(0x45bf4,16,44),(0xfa3d3,16,48),(3187,16,52),(0x61314,16,56),(47450,18,35),(0x1a2e3,19,56),(0x10d8e4,21,35),(62584,22,35),(0xaa39d,22,36),(19538,22,56),(0x81bfe,25,45),(27358,25,55),(0x358fd,26,35),(4594,26,39),(0x280ec,29,56),(0x63153,32,45),(17305,32,46),(0x6c45b,32,56),(0x16240c,33,35),(0x17d993,33,36),(0x32134,33,45),(0x5a474,33,48),(0x7417e,33,53),(0x53371,33,56),(0x3f2051,34,36),(0x18e3f8,34,48),(45736,35,41),(79527,35,47),(0x1426e2,35,49),(0x87b3b,35,53),(8653,35,54),(0xd4120,35,56),(0x1ee445,36,45),(0xc356d,36,52),(0x124051,36,55),(7244,39,51),(2582,39,54),(0x4a463,44,44),(0x1d61c5,44,45),(0x38970,44,46),(0xff32e,44,51),(0x18ff8,44,54),(0x845d6,44,55),(0x6460c,45,45),(87561,45,47),(0x29c912,45,48),(0x113c0e,45,53),(0x36e9f,46,48),(0x525cf,47,56),(0x3d962,48,49),(0x1ffad,48,54),(0x5a6bc,48,55),(0xaa8b9,51,56),(0x7dd3b,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(299,![7,-27,-19,-3,-19,15,-36,31,15,13,-1,24,-40]),(2457,![1,-1,-4,1,3,-1,-1,3,-1,-3,3,0,3]),(286,![10,-11,-40,9,29,-12,-6,33,-12,-25,29,1,28]),(10907,![1,1,-2,-2,-3,0,0,1,0,2,1,-4,0]),(2042,![13,8,-19,-17,-25,-4,-1,6,-4,23,10,-40,4]),(22523,![2,0,1,0,1,-2,3,-2,-2,-1,1,-2,4]),(486,![23,-3,9,2,11,-16,26,-24,-16,-8,6,-24,40]),(218,![15,29,-32,9,19,-12,-28,22,-12,0,-1,38,40]),(766,![12,-5,40,15,12,3,-5,-24,3,-11,-36,38,-3])]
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
theorem conclusion : AffineWireTree.Solves t12018 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12018

namespace W113Vega13.C00.N12019
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12019
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12019.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3a8bfad,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1310130012d06013202]⟩,⟨2,0x2b02e1b,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013402]⟩,⟨2,0xfaa1fc,0x1102100111100,[.raw 2 0x17df55f 12 0x1310130012d020b08013402]⟩,⟨2,0xb3ddac9,0x1001010111200,[.raw 2 0x1f7757f 6 0x13002013102]⟩,⟨2,0x7091b9a,0x110101000211,[.raw 2 0x35ddff5 6 0x13102013002]⟩,⟨2,0x90aa464,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,0x8cc53c,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x1cee669,0x110201000111,[.raw 2 0x35fdfd5 8 0x13102012d020704]⟩,⟨2,0x11f5224,0x1002100111000,[.raw 2 0x1fdf57f 10 0x12d0201320131013006]⟩,⟨2,0x3561754,0x1001200111000,[.raw 2 0x1f7f57f 23 0x12d0205340531052e052c0a24041f021b020f020d1413]⟩,⟨2,0x579bb33,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013102]⟩,⟨2,0x60c51fc,0x12011000011,[.raw 2 0x3df5ff5 12 0x1340201310130012d020b08]⟩,⟨2,0x12a3340,0x112011000011,[.raw 2 0x35f5ff5 10 0x1320201310130012d06]⟩,⟨2,0x395001c,0x11021000011,[.raw 2 0x3d7dff5 10 0x1340201300224020b06]⟩,⟨2,0x1df49ce,0x110211000111,[.raw 2 0x35f5fd5 23 0x5340531052e052c0a24041f021b020f020d1413012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12019.length) := [(0xe4b65,0,0),(0x1c94fd,0,1),(0x1c9301,0,2),(0x1c973d,0,3),(0x1c95cd,0,4),(0x1c9418,0,5),(0x1c95ec,0,6),(0x1c94a9,0,7),(0x1c9422,0,8),(0x1c9422,0,9),(0x1c96e8,0,10),(0x1c9227,0,11),(0x1c9384,0,12),(0xe4a75,1,1),(0x1c94e4,1,2),(0x1c944b,1,3),(0x1c94b8,1,4),(0x1c94fe,1,5),(0x1c94dd,1,6),(0x1c952e,1,7),(0x1c950c,1,8),(0x1c951b,1,9),(0x1c94db,1,10),(0x1c9562,1,11),(0x2316a549,1,12),(0x7cd45b6,1,47),(0xe4b19,2,2),(0x1c9219,2,3),(0x1c934e,2,4),(0x1c9609,2,5),(0x1c9465,2,6),(0x1c9498,2,7),(0x1c95c2,2,8),(0x1c9624,2,9),(0x1c9395,2,10),(0x1c978a,2,11),(0x1c95a3,2,12),(0xe4b0d,3,3),(0x1c9576,3,4),(0x1c9490,3,5),(0x1c959c,3,6),(0x1c9404,3,7),(0x1c947e,3,8),(0x1c947a,3,9),(0x1c96b4,3,10),(0x502653ab,3,11),(0x16028fe17,3,12),(0x57b41f9,3,16),(0x24f6f64f,3,33),(0xabb797b5,3,34),(0x2b89d964b,3,36),(0x2be5ea33,3,49),(0xe49ee,4,4),(0x1c94fb,4,5),(0x1c960d,4,6),(0x1c9314,4,7),(0x1c9508,4,8),(0x1c9540,4,9),(0x1c969b,4,10),(0x1c936e,4,11),(0x1c932b,4,12),(0x1445a64b2,4,45),(0xe4a7b,5,5),(0x1c945b,5,6),(0x1c95c6,5,7),(0x1c94e2,5,8),(0x1c94ed,5,9),(0x1c940e,5,10),(0x1c95b1,5,11),(0x1c95fb,5,12),(0xe4a26,6,6),(0x1c96bd,6,7),(0x1c947f,6,8),(0x1c945e,6,9),(0x1c950e,6,10),(0x1c948f,6,11),(0x1c9567,6,12),(0xe481c,7,7),(0x1c95d2,7,8),(0x1c95bb,7,9),(0x1c95c7,7,10),(0x1c9500,7,11),(0x1c9295,7,12),(0xe4a74,8,8),(0x1c94e6,8,9),(0x1c9429,8,10),(0x1c95d0,8,11),(0x1c9600,8,12),(0xe4a75,9,9),(0x1c93e1,9,10),(0x1c9598,9,11),(0x1c9608,9,12),(0xe4ae6,10,10),(0x1c9387,10,11),(0x1c9489,10,12),(0xe4b33,11,11),(0x1c95d6,11,12),(0x6c0a7aa,11,26),(0x16c9a598,11,34),(0x12a770b1,11,53),(0xe49ae,12,12),(0x75ce3e9,12,26),(0x32acfb06,12,35),(0xe3c8abb,12,47),(0x1b3306b8,12,53),(0x24437d2c,13,35),(0xd5c7070,13,45),(0x685f10,13,53),(0x70bf609,13,54),(0x30063d67,16,48),(0x1dc606a,18,44),(0xdd67f2d,21,35),(0x379d278b,22,35),(0xdf39878,22,36),(0x946c7d0,23,45),(0x29e0b1d8,24,45),(0x7f3bd9f,25,45),(0x75af97b,25,54),(0x241638db,28,35),(0x16be548b,29,35),(0x87f33a,29,45),(0x4ef8dc7,31,44),(0x44e986f7,32,36),(0x10c3e630,32,45),(0x76f5940d,33,35),(0x92d9426,33,36),(0xdfff1de,33,47),(0x4648dd0,33,53),(0x1e8c71499,34,36),(0x13b0fa25,34,46),(0x3976d409,34,48),(0x406da9b5,34,53),(0x4cf622fa,34,54),(0x2108c4e,35,39),(0x1cd7003,35,40),(0xf26bc3,35,41),(0x36641c5,35,42),(0x3ee4c735,35,53),(0x3efe1eed,36,47),(0x147428a54,36,49),(0x3b59bdb0,36,50),(0x48de1ff4,36,51),(0x396503a8,36,54),(0x379e95,39,44),(0xf4db6,40,54),(0x12737c25,43,54),(0x303c5f75,44,45),(0x157147a1,44,46),(0x12543910,45,47),(0x33962f6e,45,48),(0xd02bb84,45,53),(0xa86684b,46,48),(0x17225802,47,53),(0x2854a782,47,54),(0x11c6934,48,54),(0x156307aa,52,54),(0x1112aab,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x108d64f,![1,-4,-1,-2,-4,2,0,1,2,2,0,0,-2]),(0x711c0,![40,-12,-35,3,25,-11,-17,37,-11,-11,7,1,25]),(0x4aa8d,![21,-7,-5,-4,21,5,-2,-22,5,5,-16,40,-23]),(0x4744a1e,![0,2,1,1,2,-1,3,-4,-1,-1,-1,0,4]),(0x34dc0,![4,17,14,6,19,-14,25,-40,-14,-14,-5,3,35]),(0xc8179,![4,-4,-17,-14,-22,10,15,-40,10,10,13,2,-20]),(0x4ec31,![40,-6,-40,28,21,-13,6,5,-13,-13,26,-31,-10])]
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
theorem conclusion : AffineWireTree.Solves t12019 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12019

namespace W113Vega13.C00.N12020
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12020
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12020.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x13474b298,0x1002100111100,[.raw 2 0x1fdf55f 19 0x5350f2d052c0221021a0218040e0f0f013202]⟩,⟨2,0x386f1628,0x1102100111100,[.raw 2 0x17df55f 21 0x5350f2d052c0221021a0218040e1e0b0f11013402]⟩,⟨2,0x1bb4dd008,0x1000120111100,[.raw 2 0x1fdf55f 8 0x130022404013202]⟩,⟨2,0x49e92f30,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013102]⟩,⟨2,0xf154e618,0x1001010111200,[.raw 2 0x1f7757f 6 0x13002013102]⟩,⟨2,0x7bd3990,0x12011000011,[.raw 2 0x3df5ff5 21 0x1340205350f2d052c0221021a0218040e1e0b0f11]⟩,⟨2,0x20a32bf2,0x1002100111000,[.raw 2 0x1fdf57f 21 0x12d0205350f320530052c0221021b021a040e1411]⟩,⟨2,0x4cd4d186,0x110211000111,[.raw 2 0x35f5fd5 23 0x5330532052e052c0a24041f021b020f020d1413012d02]⟩,⟨2,0x5b214ffa,0x112011000111,[.raw 2 0x35f5fd5 21 0x5350f320530052c0221021b021a040e1411012d02]⟩,⟨2,0x664f7480,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0xf1b6e4c6,0x1001200111000,[.raw 2 0x1f7f57f 23 0x12d0205330532052e052c0a24041f021b020f020d1413]⟩,⟨2,0x15114ff10,0x110101000211,[.raw 2 0x35ddff5 6 0x13102013002]⟩,⟨2,0x2394e5f8,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af110135020b04]⟩,⟨2,0x38fff748,0x1101011210011,[.raw 2 0x1775df5 19 0x532052c021a021902120210020d0a0f013502]⟩,⟨2,0x72f2a8d0,0x1121011010011,[.raw 2 0x1775df5 22 0x2290128012701261421141a0a0e3c0d01af11013502]⟩,⟨2,0x2823e740,0x20100101100,[.raw 2 0x3fdf75f 22 0x1350202290128012701261421141a0a0e3c0d01af11]⟩,⟨2,0x90d88e00,0x10100201100,[.raw 2 0x3ddff5f 19 0x135020532052c021a021902120210020d0a0f]⟩,⟨2,0x3e46af70,0x110100201100,[.raw 2 0x35dff5f 24 0x135020b04012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12020.length) := [(0x16c2406900,1,3),(0xa0bd22200,1,12),(0x38e0b27a0,1,18),(0x2bd4f56e0,1,44),(0x1f3553490,3,12),(0x42417f750,3,13),(0xb340af840,3,33),(0x134291ad70,3,34),(0xeaa1946d8,3,49),(0x2f967df8,3,51),(0x484c6d80,11,15),(0x2d93bead0,11,36),(0x2094eb4b0,11,47),(0xfe2ec5ad0,11,48),(0x13267c31a0,12,12),(0x6c0dc660,12,13),(0xd77850820,12,33),(0xcd4f1c08,12,48),(0x9c28a54f0,13,35),(0x3feb3587e,13,45),(0x56961e680,14,35),(0x152d6996e,15,45),(0xce368c50,15,53),(0x144e66140,16,35),(0x4ce636780,16,48),(0x501a09460,18,35),(0x6842f0f0,18,52),(0x602f87e30,19,35),(0x20abf35e0,19,44),(0x439c5ca00,22,35),(0x35d2ac67c,24,45),(0x2e6c9a1d8,24,53),(0x2e15379e0,25,35),(0x646489c10,25,45),(0x251420240,25,52),(0xc822905c0,26,36),(0x52ee2d0,26,39),(0xf75e83f8,26,44),(0x1d38ca698,26,48),(0x1d44d9920,29,36),(0x14700f530,29,44),(0x1936d0580,30,36),(0x2b9b61028,30,53),(0x8bd40cf70,31,35),(0xd5c85d9f0,31,36),(0x3c05297e8,31,44),(0x3df450140,32,36),(0x641ae4740,33,35),(0x20e079580,33,36),(0x352bdc18,33,44),(0x5662094da,33,45),(0x200237a10,34,36),(0x4c583ece8,36,44),(0xfd6bb2872,36,45),(0xaffc85370,36,47),(0x7c6bdbe10,36,50),(0x3a4552bf,38,45),(0x1117de8,39,46),(0xa3e244c,40,53),(0x1930e97c,41,53),(0x1664f324,42,53),(0x3c913f55c,44,44),(0xae9d18dc0,44,45),(0x2c71d0f8c,44,49),(0x372527f18,44,53),(0xa65b9e29e,45,45),(0x7f929d460,45,47),(0x1379ca25dd,45,48),(0x12e6d90b4,46,48),(0x4718df188,47,47),(0x39be2cdd8,48,48),(0x16320d208,52,52),(0x72d2371dc,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t12020 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12020

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve12020 : AffineWireTree.Solves t12020 goal := N12020.conclusion
theorem solve12019 : AffineWireTree.Solves t12019 goal := N12019.conclusion
theorem solve12018 : AffineWireTree.Solves t12018 goal := N12018.conclusion
theorem solve12017 : AffineWireTree.Solves t12017 goal := N12017.conclusion
theorem solve12016 : AffineWireTree.Solves t12016 goal := N12016.conclusion
theorem solve12015 : AffineWireTree.Solves t12015 goal := AffineWireTree.combine t12015 l12015 goal solve12016 solve12017
theorem solve12014 : AffineWireTree.Solves t12014 goal := AffineWireTree.combine t12014 l12014 goal solve12015 solve12018
theorem solve12013 : AffineWireTree.Solves t12013 goal := N12013.conclusion
theorem solve12012 : AffineWireTree.Solves t12012 goal := AffineWireTree.combine t12012 l12012 goal solve12013 solve12014
theorem solve12011 : AffineWireTree.Solves t12011 goal := AffineWireTree.combine t12011 l12011 goal solve12012 solve12019
theorem solve12010 : AffineWireTree.Solves t12010 goal := AffineWireTree.combine t12010 l12010 goal solve12011 solve12020
theorem solve12009 : AffineWireTree.Solves t12009 goal := N12009.conclusion
theorem solve12008 : AffineWireTree.Solves t12008 goal := N12008.conclusion
theorem solve12007 : AffineWireTree.Solves t12007 goal := N12007.conclusion
theorem solve12006 : AffineWireTree.Solves t12006 goal := AffineWireTree.combine t12006 l12006 goal solve12007 solve12008
theorem solve12005 : AffineWireTree.Solves t12005 goal := AffineWireTree.combine t12005 l12005 goal solve12006 solve12009
theorem solve12004 : AffineWireTree.Solves t12004 goal := N12004.conclusion
theorem solve12003 : AffineWireTree.Solves t12003 goal := N12003.conclusion
theorem solve12002 : AffineWireTree.Solves t12002 goal := N12002.conclusion
theorem solve12001 : AffineWireTree.Solves t12001 goal := N12001.conclusion
theorem solve12000 : AffineWireTree.Solves t12000 goal := AffineWireTree.combine t12000 l12000 goal solve12001 solve12002
theorem solve11999 : AffineWireTree.Solves t11999 goal := N11999.conclusion
theorem solve11998 : AffineWireTree.Solves t11998 goal := N11998.conclusion
theorem solve11997 : AffineWireTree.Solves t11997 goal := N11997.conclusion
theorem solve11996 : AffineWireTree.Solves t11996 goal := N11996.conclusion
theorem solve11995 : AffineWireTree.Solves t11995 goal := AffineWireTree.combine t11995 l11995 goal solve11996 solve11997
theorem solve11994 : AffineWireTree.Solves t11994 goal := AffineWireTree.combine t11994 l11994 goal solve11995 solve11998
theorem solve11993 : AffineWireTree.Solves t11993 goal := AffineWireTree.combine t11993 l11993 goal solve11994 solve11999
theorem solve11992 : AffineWireTree.Solves t11992 goal := N11992.conclusion
theorem solve11991 : AffineWireTree.Solves t11991 goal := AffineWireTree.combine t11991 l11991 goal solve11992 solve11993
theorem solve11990 : AffineWireTree.Solves t11990 goal := AffineWireTree.combine t11990 l11990 goal solve11991 solve12000
theorem solve11989 : AffineWireTree.Solves t11989 goal := AffineWireTree.combine t11989 l11989 goal solve11990 solve12003
theorem solve11988 : AffineWireTree.Solves t11988 goal := N11988.conclusion
theorem solve11987 : AffineWireTree.Solves t11987 goal := N11987.conclusion
theorem solve11986 : AffineWireTree.Solves t11986 goal := AffineWireTree.combine t11986 l11986 goal solve11987 solve11988
theorem solve11985 : AffineWireTree.Solves t11985 goal := N11985.conclusion
theorem solve11984 : AffineWireTree.Solves t11984 goal := N11984.conclusion
theorem solve11983 : AffineWireTree.Solves t11983 goal := N11983.conclusion
theorem solve11982 : AffineWireTree.Solves t11982 goal := AffineWireTree.combine t11982 l11982 goal solve11983 solve11984
theorem solve11981 : AffineWireTree.Solves t11981 goal := AffineWireTree.combine t11981 l11981 goal solve11982 solve11985
theorem solve11980 : AffineWireTree.Solves t11980 goal := AffineWireTree.combine t11980 l11980 goal solve11981 solve11986
theorem solve11979 : AffineWireTree.Solves t11979 goal := AffineWireTree.combine t11979 l11979 goal solve11980 solve11989
theorem solve11978 : AffineWireTree.Solves t11978 goal := AffineWireTree.combine t11978 l11978 goal solve11979 solve12004
theorem solve11977 : AffineWireTree.Solves t11977 goal := AffineWireTree.combine t11977 l11977 goal solve11978 solve12005
theorem solve11976 : AffineWireTree.Solves t11976 goal := N11976.conclusion
theorem solve11975 : AffineWireTree.Solves t11975 goal := N11975.conclusion
theorem solve11974 : AffineWireTree.Solves t11974 goal := AffineWireTree.combine t11974 l11974 goal solve11975 solve11976
theorem solve11973 : AffineWireTree.Solves t11973 goal := AffineWireTree.combine t11973 l11973 goal solve11974 solve11977
theorem solve11972 : AffineWireTree.Solves t11972 goal := AffineWireTree.combine t11972 l11972 goal solve11973 solve12010
theorem solve11971 : AffineWireTree.Solves t11971 goal := N11971.conclusion
theorem solve11970 : AffineWireTree.Solves t11970 goal := N11970.conclusion
theorem solve11969 : AffineWireTree.Solves t11969 goal := AffineWireTree.combine t11969 l11969 goal solve11970 solve11971
theorem solve11968 : AffineWireTree.Solves t11968 goal := N11968.conclusion
theorem solve11967 : AffineWireTree.Solves t11967 goal := AffineWireTree.combine t11967 l11967 goal solve11968 solve11969
theorem solve11966 : AffineWireTree.Solves t11966 goal := AffineWireTree.combine t11966 l11966 goal solve11967 solve11972
theorem solve11965 : AffineWireTree.Solves t11965 goal := N11965.conclusion
theorem solve11964 : AffineWireTree.Solves t11964 goal := N11964.conclusion
theorem solve11963 : AffineWireTree.Solves t11963 goal := AffineWireTree.combine t11963 l11963 goal solve11964 solve11965
theorem solve11962 : AffineWireTree.Solves t11962 goal := N11962.conclusion
theorem solve11961 : AffineWireTree.Solves t11961 goal := AffineWireTree.combine t11961 l11961 goal solve11962 solve11963
theorem solve11960 : AffineWireTree.Solves t11960 goal := AffineWireTree.combine t11960 l11960 goal solve11961 solve11966
theorem solve11959 : AffineWireTree.Solves t11959 goal := N11959.conclusion
theorem solve11958 : AffineWireTree.Solves t11958 goal := N11958.conclusion
theorem solve11957 : AffineWireTree.Solves t11957 goal := AffineWireTree.combine t11957 l11957 goal solve11958 solve11959
theorem solve11956 : AffineWireTree.Solves t11956 goal := N11956.conclusion
theorem solve11955 : AffineWireTree.Solves t11955 goal := AffineWireTree.combine t11955 l11955 goal solve11956 solve11957
theorem solve11954 : AffineWireTree.Solves t11954 goal := N11954.conclusion
theorem solve11953 : AffineWireTree.Solves t11953 goal := N11953.conclusion
theorem solve11952 : AffineWireTree.Solves t11952 goal := AffineWireTree.combine t11952 l11952 goal solve11953 solve11954
theorem solve11951 : AffineWireTree.Solves t11951 goal := N11951.conclusion
theorem solve11950 : AffineWireTree.Solves t11950 goal := N11950.conclusion
theorem solve11949 : AffineWireTree.Solves t11949 goal := AffineWireTree.combine t11949 l11949 goal solve11950 solve11951
theorem solve11948 : AffineWireTree.Solves t11948 goal := AffineWireTree.combine t11948 l11948 goal solve11949 solve11952
theorem solve11947 : AffineWireTree.Solves t11947 goal := AffineWireTree.combine t11947 l11947 goal solve11948 solve11955
theorem solve11946 : AffineWireTree.Solves t11946 goal := N11946.conclusion
theorem solve11945 : AffineWireTree.Solves t11945 goal := N11945.conclusion
theorem solve11944 : AffineWireTree.Solves t11944 goal := AffineWireTree.combine t11944 l11944 goal solve11945 solve11946
theorem solve11943 : AffineWireTree.Solves t11943 goal := N11943.conclusion
theorem solve11942 : AffineWireTree.Solves t11942 goal := AffineWireTree.combine t11942 l11942 goal solve11943 solve11944
theorem solve11941 : AffineWireTree.Solves t11941 goal := AffineWireTree.combine t11941 l11941 goal solve11942 solve11947
theorem solve11940 : AffineWireTree.Solves t11940 goal := AffineWireTree.combine t11940 l11940 goal solve11941 solve11960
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
    have v11715 : Valid t11715 x := by
      refine push_valid 38 t11714 ⟨l11714, false⟩ x v11714 ?_
      change 0 ≤ evalLinear l11714 x
      rw [e11714]
      exact hpos 4920 (by decide)
    have e11715 : evalLinear l11715 x = signedMass w 3416 := eval_mask w 3416 l11715 (by decide +kernel)
    have v11795 : Valid t11795 x := by
      refine push_valid 38 t11715 ⟨negLinear l11715, true⟩ x v11715 ?_
      change 0 < evalLinear (negLinear l11715) x
      rw [evalLinear_neg, e11715]
      exact neg_pos.mpr (hneg 3416 (by decide))
    have e11795 : evalLinear l11795 x = signedMass w 4774 := eval_mask w 4774 l11795 (by decide +kernel)
    have v11939 : Valid t11939 x := by
      refine push_valid 38 t11795 ⟨negLinear l11795, true⟩ x v11795 ?_
      change 0 < evalLinear (negLinear l11795) x
      rw [evalLinear_neg, e11795]
      exact neg_pos.mpr (hneg 4774 (by decide))
    have e11939 : evalLinear l11939 x = signedMass w 4796 := eval_mask w 4796 l11939 (by decide +kernel)
    have v11940 : Valid t11940 x := by
      refine push_valid 38 t11939 ⟨l11939, false⟩ x v11939 ?_
      change 0 ≤ evalLinear l11939 x
      rw [e11939]
      exact hpos 4796 (by decide)
    exact solve11940 x (fun j => hw.nonneg _) (weights_mass w hw) v11940
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
