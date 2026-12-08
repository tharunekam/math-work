import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2 := AffineClosure.positive t1 l1
def l2 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t656 := AffineClosure.negative t2 l2
def l656 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t754 := AffineClosure.negative t656 l656
def l754 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t755 := AffineClosure.positive t754 l754
def l755 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t756 := AffineClosure.positive t755 l755
def l756 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t757 := AffineClosure.positive t756 l756
def l757 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t758 := AffineClosure.positive t757 l757
def l758 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t759 := AffineClosure.positive t758 l758
def t760 := AffineClosure.negative t758 l758
def t761 := AffineClosure.negative t757 l757
def l761 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t762 := AffineClosure.positive t761 l761
def t763 := AffineClosure.negative t761 l761
def t764 := AffineClosure.negative t756 l756
def l764 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,-1,-1,-1,1]
def t765 := AffineClosure.positive t764 l764
def l765 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,1,-1,1]
def t766 := AffineClosure.positive t765 l765
def l766 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t767 := AffineClosure.positive t766 l766
def t768 := AffineClosure.negative t766 l766
def l768 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t769 := AffineClosure.positive t768 l768
def t770 := AffineClosure.negative t768 l768
def t771 := AffineClosure.negative t765 l765
def t772 := AffineClosure.negative t764 l764
def l772 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t773 := AffineClosure.positive t772 l772
def l773 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,-1,1,-1]
def t774 := AffineClosure.positive t773 l773
def l774 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,-1,1,1]
def t775 := AffineClosure.positive t774 l774
def t776 := AffineClosure.negative t774 l774
def t777 := AffineClosure.negative t773 l773
def l777 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,1,1]
def t778 := AffineClosure.positive t777 l777
def l778 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t779 := AffineClosure.positive t778 l778
def t780 := AffineClosure.negative t778 l778
def t781 := AffineClosure.negative t777 l777
def l781 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t782 := AffineClosure.positive t781 l781
def t783 := AffineClosure.negative t781 l781
def t784 := AffineClosure.negative t772 l772
def l784 : Linear 13 := ![-1,1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t785 := AffineClosure.positive t784 l784
def l785 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t786 := AffineClosure.positive t785 l785
def l786 : Linear 13 := ![-1,-1,1,1,-1,1,1,-1,-1,1,-1,-1,1]
def t787 := AffineClosure.positive t786 l786
def l787 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t788 := AffineClosure.positive t787 l787
def l788 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t789 := AffineClosure.positive t788 l788
def t790 := AffineClosure.negative t788 l788
def l790 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t791 := AffineClosure.positive t790 l790
def t792 := AffineClosure.negative t790 l790
def l792 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t793 := AffineClosure.positive t792 l792
def t794 := AffineClosure.negative t792 l792
def t795 := AffineClosure.negative t787 l787
def l795 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t796 := AffineClosure.positive t795 l795
def t797 := AffineClosure.negative t795 l795
def l797 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t798 := AffineClosure.positive t797 l797
def l798 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t799 := AffineClosure.positive t798 l798
def l799 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t800 := AffineClosure.positive t799 l799
def t801 := AffineClosure.negative t799 l799
def t802 := AffineClosure.negative t798 l798
def t803 := AffineClosure.negative t797 l797
def l803 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,1,1]
def t804 := AffineClosure.positive t803 l803
def l804 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t805 := AffineClosure.positive t804 l804
def t806 := AffineClosure.negative t804 l804
def t807 := AffineClosure.negative t803 l803
def l807 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t808 := AffineClosure.positive t807 l807
def t809 := AffineClosure.negative t807 l807
def t810 := AffineClosure.negative t786 l786
def l810 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,1,1]
def t811 := AffineClosure.positive t810 l810
def l811 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t812 := AffineClosure.positive t811 l811
def t813 := AffineClosure.negative t811 l811
def l813 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t814 := AffineClosure.positive t813 l813
def t815 := AffineClosure.negative t813 l813
def t816 := AffineClosure.negative t810 l810
def l816 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,-1]
def t817 := AffineClosure.positive t816 l816
def t818 := AffineClosure.negative t816 l816
def l818 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t819 := AffineClosure.positive t818 l818
def t820 := AffineClosure.negative t818 l818
def l820 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,1,-1,-1,-1]
def t821 := AffineClosure.positive t820 l820
def l821 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,1,-1,-1,1,-1]
def t822 := AffineClosure.positive t821 l821
def t823 := AffineClosure.negative t821 l821
def l823 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t824 := AffineClosure.positive t823 l823
def t825 := AffineClosure.negative t823 l823
def t826 := AffineClosure.negative t820 l820
def t827 := AffineClosure.negative t785 l785
def t828 := AffineClosure.negative t784 l784
def l828 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t829 := AffineClosure.positive t828 l828
def t830 := AffineClosure.negative t828 l828
def t831 := AffineClosure.negative t755 l755
def l831 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t832 := AffineClosure.positive t831 l831
def l832 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t833 := AffineClosure.positive t832 l832
def l833 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t834 := AffineClosure.positive t833 l833
def t835 := AffineClosure.negative t833 l833
def t836 := AffineClosure.negative t832 l832
def l836 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t837 := AffineClosure.positive t836 l836
def t838 := AffineClosure.negative t836 l836
def l838 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t839 := AffineClosure.positive t838 l838
def t840 := AffineClosure.negative t838 l838
def l840 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t841 := AffineClosure.positive t840 l840
def l841 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,-1,1,-1,1,1,1]
def t842 := AffineClosure.positive t841 l841
def t843 := AffineClosure.negative t841 l841
def t844 := AffineClosure.negative t840 l840
def l844 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,1,-1,-1,1,1]
def t845 := AffineClosure.positive t844 l844
def l845 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,1,-1,-1,1]
def t846 := AffineClosure.positive t845 l845
def t847 := AffineClosure.negative t845 l845
def t848 := AffineClosure.negative t844 l844
def t849 := AffineClosure.negative t831 l831
def l849 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,1,1,-1]
def t850 := AffineClosure.positive t849 l849
def l850 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t851 := AffineClosure.positive t850 l850
def t852 := AffineClosure.negative t850 l850
def l852 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,1,1,-1,1,-1]
def t853 := AffineClosure.positive t852 l852
def t854 := AffineClosure.negative t852 l852
def t855 := AffineClosure.negative t849 l849
def l855 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t856 := AffineClosure.positive t855 l855
def t857 := AffineClosure.negative t855 l855
def l857 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t858 := AffineClosure.positive t857 l857
def t859 := AffineClosure.negative t857 l857
def l859 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t860 := AffineClosure.positive t859 l859
def t861 := AffineClosure.negative t859 l859
end W113Vega13.C04

namespace W113Vega13.C04.N759
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t759
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t759.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,94723,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1931012b01261907012e020704]⟩,⟨2,0x704bf,0x101001020011,[.raw 2 0x377dff5 10 0x13302012c020a020706]⟩,⟨2,7206,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040134020904]⟩,⟨2,97942,0x110011000211,[.raw 2 0x35f5ff5 13 0x12e0207041931012b01261907]⟩,⟨2,72451,0x111001020011,[.raw 2 0x357dff5 10 0x134020904012c020704]⟩,⟨2,18505,0x1010110121100,[.raw 2 0x1dd775f 10 0x12c020a020706013302]⟩,⟨2,0x3a94c,0x1001100111002,[.raw 2 0x1f5f57f 8 0x13102012e020704]⟩,⟨2,9258,0x110011000112,[.raw 2 0x35f5fd7 8 0x12e020704013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t759.length) := [(4766,0,0),(9584,0,1),(9393,0,2),(8634,0,3),(8973,0,4),(8942,0,5),(8906,0,6),(9346,0,7),(9175,0,8),(9156,0,9),(9468,0,10),(9029,0,11),(9293,0,12),(5651,1,1),(8155,1,2),(9088,1,3),(8655,1,4),(9248,1,5),(9051,1,6),(8398,1,7),(9226,1,8),(10186,1,9),(8274,1,10),(9097,1,11),(8543,1,12),(4843,2,2),(9333,2,3),(9855,2,4),(9100,2,5),(9214,2,6),(9071,2,7),(9032,2,8),(8839,2,9),(9295,2,10),(9131,2,11),(8954,2,12),(5248,3,3),(9534,3,4),(9519,3,5),(9598,3,6),(8752,3,7),(8658,3,8),(9384,3,9),(8150,3,10),(9578,3,11),(8869,3,12),(99662,3,28),(0x485d1c,3,34),(0x26c02,3,38),(55358,3,39),(0x21dad4,3,47),(0x1904ea,3,49),(0x2be76e,3,50),(0x82885,3,52),(4713,4,4),(9201,4,5),(9260,4,6),(9273,4,7),(8904,4,8),(8439,4,9),(9238,4,10),(9385,4,11),(9402,4,12),(4722,5,5),(9295,5,6),(8900,5,7),(9310,5,8),(9107,5,9),(8978,5,10),(9277,5,11),(9129,5,12),(4672,6,6),(9313,6,7),(9019,6,8),(9575,6,9),(8890,6,10),(9247,6,11),(9120,6,12),(5172,7,7),(9180,7,8),(9276,7,9),(9842,7,10),(9273,7,11),(9907,7,12),(47337,7,39),(0x1908c7,7,46),(0x1c12d7,7,47),(4929,8,8),(8877,8,9),(9853,8,10),(9057,8,11),(9463,8,12),(5861,9,9),(8564,9,10),(8491,9,11),(8337,9,12),(0x9be2a,9,47),(5272,10,10),(9010,10,11),(9819,10,12),(0x2c337,10,47),(4859,11,11),(9556,11,12),(5096,12,12),(0x5ada6a,12,35),(0x1ee58,13,36),(0x4bddb,14,35),(0x409f6,14,36),(56537,16,35),(0x47a01,16,46),(15186,20,34),(0x6c43e,20,47),(0x7e6bc,20,50),(0x1898d,22,25),(3836,22,39),(0x4a2b4,22,52),(0x4c1f9,23,34),(0x2f3a9,23,50),(0x48971,24,34),(1539,24,39),(0x65030,24,47),(0x9a93a,24,49),(0x44719,25,50),(0x68fc2,29,47),(0x39c9f,31,52),(0x6da7e,32,34),(40222,32,37),(0x1c9c86,34,36),(0xd3581,34,40),(0x87bba,34,52),(0x3f7cec,35,36),(0x120005,35,37),(0x47812,35,45),(0x1ca816,35,46),(0xf9b34,35,48),(0x298ca9,35,49),(0x2f1742,35,51),(0x84a96,36,37),(0x6d127a,36,50),(0x5429d,36,51),(0x7c4d5,37,40),(10979,37,43),(0x3ee48,37,44),(0x588c1,37,45),(0x12321f,37,52),(9796,38,40),(36982,38,47),(749,39,43),(13985,39,44),(5078,39,48),(32191,39,52),(0x18809,40,49),(42619,43,50),(0x7851b,44,50),(0x1553fb,46,48),(0x9779c,46,51),(0x81781,46,52),(70534,47,50),(0x53cde,48,50),(0x1bb305,48,51),(0x103910,49,52),(0x1f812d,50,52),(0x6dff9,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(31176,![1,4,-2,0,-2,1,0,1,1,-1,-4,1,0]),(3377,![5,-40,18,6,17,-6,2,12,-8,-26,13,8,16]),(990,![40,25,5,10,-40,-17,25,-1,-20,-15,21,-4,25]),(2098,![8,-13,1,-11,-1,-14,7,32,-14,40,4,-12,-4]),(8229,![4,0,-4,4,4,0,-1,-1,-1,1,0,-1,0]),(22185,![1,3,-3,1,0,0,0,3,-2,-3,-3,4,4]),(380,![7,30,-34,14,4,-5,3,25,-19,-31,-25,40,39]),(79583,![2,4,-1,-1,-2,-1,-1,0,0,3,0,-1,0]),(353,![25,40,-9,-15,-24,-13,-6,-4,-1,25,3,-8,-4]),(487,![12,-11,-6,-40,-4,-6,-13,19,24,-26,40,-4,24]),(1096,![17,11,25,-13,8,-12,-12,-20,-14,-40,-5,12,-29])]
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
theorem conclusion : AffineWireTree.Solves t759 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N759

namespace W113Vega13.C04.N760
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t760
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t760.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x7de9c,0x101001020011,[.raw 2 0x377dff5 10 0x13302012c020a020706]⟩,⟨2,62202,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040133020a04]⟩,⟨2,72829,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020133020a020706]⟩,⟨2,33716,0x1010110121100,[.raw 2 0x1dd775f 10 0x12c020a020706013302]⟩,⟨2,46458,0x110011000211,[.raw 2 0x35f5ff5 13 0x12e0207041931012b01261907]⟩,⟨2,0x30225,0x1001100111002,[.raw 2 0x1f5f57f 8 0x13102012e020704]⟩,⟨2,52875,0x110011000112,[.raw 2 0x35f5fd7 8 0x12e020704013102]⟩,⟨2,19024,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t760.length) := [(1036,0,0),(1922,0,1),(2064,0,2),(1918,0,3),(1754,0,4),(1872,0,5),(1852,0,6),(2254,0,7),(1838,0,8),(2102,0,9),(2084,0,10),(1707,0,11),(2034,0,12),(1111,1,1),(2568,1,2),(1823,1,3),(1164,1,4),(2130,1,5),(2148,1,6),(2096,1,7),(1458,1,8),(2306,1,9),(1815,1,10),(1717,1,11),(1386,1,12),(714,2,2),(1822,2,3),(2068,2,4),(1854,2,5),(2313,2,6),(1732,2,7),(1415,2,8),(1282,2,9),(2195,2,10),(2373,2,11),(2236,2,12),(991,3,3),(2033,3,4),(1961,3,5),(1875,3,6),(1916,3,7),(2057,3,8),(1997,3,9),(1886,3,10),(1956,3,11),(1949,3,12),(0x104aed,3,15),(0x202e7,3,18),(0x9d67e,3,28),(0x20528,3,37),(63516,3,38),(0x84b0a,3,45),(0x2d6b95,3,46),(0x194fb0,3,47),(0x11343c,3,49),(0x2fa70f,3,50),(0x28d6a4,3,52),(1124,4,4),(1943,4,5),(1651,4,6),(1954,4,7),(2471,4,8),(2047,4,9),(1806,4,10),(1955,4,11),(1900,4,12),(0x1b7d6,4,47),(0x97a52,4,52),(1241,5,5),(1966,5,6),(1793,5,7),(1355,5,8),(1779,5,9),(1697,5,10),(2060,5,11),(1924,5,12),(988,6,6),(1896,6,7),(1681,6,8),(1778,6,9),(2027,6,10),(1888,6,11),(1800,6,12),(1252,7,7),(1423,7,8),(1832,7,9),(2527,7,10),(1789,7,11),(2548,7,12),(0x8e742,7,22),(0x18ed3d,7,47),(0xb8505,7,49),(1806,8,8),(2411,8,9),(1480,8,10),(1853,8,11),(1680,8,12),(1147,9,9),(1740,9,10),(1491,9,11),(2276,9,12),(1390,10,10),(1749,10,11),(2395,10,12),(0x50d51,10,28),(0x2b6d5b,10,47),(0x7869d,10,49),(0x271a5a,10,50),(0x1f0bec,10,52),(1248,11,11),(1557,11,12),(0x33e5d4,11,36),(1117,12,12),(0x6a34cb,12,35),(0x830a2,13,46),(0xaef16,14,35),(10027,14,36),(0x7dd76,16,35),(0x3a954,16,46),(82528,22,36),(1125,22,43),(0x26491,22,48),(75949,22,51),(0x4d94f,24,47),(0x33306,25,50),(0x5e2e9,29,35),(0x324ad,29,46),(0x67045,32,34),(48775,32,37),(67406,32,46),(41853,32,49),(0x4579a8,34,36),(0x12f304,34,40),(0x189924,34,47),(0x150e82,35,36),(0xa807c,35,37),(29444,35,39),(31165,35,45),(0x12fd54,35,46),(0xe2ae1,35,48),(0x88fad,35,49),(0x3a190d,35,50),(0xf1b8d,36,37),(88661,36,38),(0x323cde,36,46),(0x18e3c,36,47),(0x6ecf03,36,50),(0x1120fc,36,52),(0x9780c,37,40),(7505,37,43),(0x12f218,37,48),(54871,40,50),(40776,43,46),(63721,43,47),(59882,43,50),(36267,43,52),(0x5f1b1,44,47),(0x4deb1,44,52),(0x16e7b0,46,48),(0x2699d,46,51),(99867,47,48),(0x214d10,48,50),(0x3173e,48,52),(0x29109,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2102,![14,40,-18,0,-10,-3,-6,1,-3,13,-20,-3,-5]),(391,![10,33,-40,0,19,-6,1,-9,-6,-38,-4,26,26]),(14150,![0,3,2,0,-2,-1,-2,1,-1,-1,0,-4,4]),(683,![13,-22,-4,0,17,-13,-10,39,-14,-25,31,13,40]),(2196,![10,40,-7,0,-2,-16,5,-4,-19,-15,-20,5,17]),(2443,![15,-15,-40,0,30,-7,28,-8,-3,26,-10,0,6]),(4539,![9,40,-24,-2,1,-4,8,-21,-4,18,-12,-5,-14]),(1148,![8,-1,5,-2,-12,-11,0,17,3,33,19,-40,11]),(1792,![1,19,15,-4,-17,11,7,9,-40,-12,12,1,2]),(1725,![0,14,13,-5,-16,-40,9,0,21,-15,22,14,-14])]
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
theorem conclusion : AffineWireTree.Solves t760 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N760

namespace W113Vega13.C04.N762
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t762
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t762.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3563a,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020b04013302]⟩,⟨2,0x31ffa,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x24e5f,0x2110110101100,[.raw 2 0x35d775f 8 0x134020a04013002]⟩,⟨2,0x25f9a,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x130020134020a04]⟩,⟨2,12459,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1931012b01261907012e020704]⟩,⟨2,65393,0x101201011001,[.raw 2 0x377dd7d 11 0x132021933012b01291907]⟩,⟨2,61098,0x1010010100112,[.raw 2 0x1df77d7 14 0x1330130012e022202070a013202]⟩,⟨2,5054,0x1010210100110,[.raw 2 0x1df77d7 11 0x1933012b01291907013202]⟩,⟨2,30652,0x110011000112,[.raw 2 0x35f5fd7 8 0x12e020704013102]⟩,⟨2,80592,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,9962,0x110001000112,[.raw 2 0x35fdfd7 8 0x12e020131020704]⟩,⟨2,4633,0x1001100111002,[.raw 2 0x1f5f57f 8 0x13102012e020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t762.length) := [(14842,0,0),(30131,0,1),(29930,0,2),(29796,0,3),(29340,0,4),(29866,0,5),(29834,0,6),(29977,0,7),(30100,0,8),(30253,0,9),(29712,0,10),(28753,0,11),(29677,0,12),(14919,1,1),(28927,1,2),(29655,1,3),(29489,1,4),(30031,1,5),(30195,1,6),(30096,1,7),(30381,1,8),(30676,1,9),(29393,1,10),(28310,1,11),(29762,1,12),(14855,2,2),(29515,2,3),(31116,2,4),(29419,2,5),(29769,2,6),(29731,2,7),(29232,2,8),(29547,2,9),(29626,2,10),(29461,2,11),(30257,2,12),(14597,3,3),(30288,3,4),(29446,3,5),(30486,3,6),(29792,3,7),(28759,3,8),(30080,3,9),(29146,3,10),(29351,3,11),(30659,3,12),(0x53a9d,3,24),(0x36ff7,3,27),(0xdb8cf,3,34),(0x50de1,3,37),(33029,3,39),(0x9607a,3,51),(0x1e1536,3,52),(15206,4,4),(29202,4,5),(28727,4,6),(29383,4,7),(29299,4,8),(28395,4,9),(30404,4,10),(31235,4,11),(29647,4,12),(0x208284,4,51),(15140,5,5),(29949,5,6),(29807,5,7),(30206,5,8),(30089,5,9),(29727,5,10),(29586,5,11),(29268,5,12),(14673,6,6),(29830,6,7),(30549,6,8),(29737,6,9),(30287,6,10),(30370,6,11),(29126,6,12),(14848,7,7),(29644,7,8),(29806,7,9),(29775,7,10),(30060,7,11),(29584,7,12),(0x81a54,7,22),(0x1becce,7,34),(88927,7,39),(0x155c2d,7,47),(0x1c9a5b,7,51),(0xdd644,7,52),(14715,8,8),(30367,8,9),(29212,8,10),(29429,8,11),(29503,8,12),(0x77f07,8,35),(0x2b36a,8,46),(15247,9,9),(30109,9,10),(29642,9,11),(28818,9,12),(0x58122,9,46),(14799,10,10),(29249,10,11),(30133,10,12),(14565,11,11),(31362,11,12),(0x4a1b8,11,46),(14955,12,12),(0x14edc2,12,35),(65670,13,31),(0x51e83,13,40),(0x5a9bb,15,34),(0x280d0,15,46),(94260,16,46),(0x3ecb4,18,35),(62449,18,50),(0x5f535,22,46),(0x28779,22,48),(0xcb3da,23,35),(98049,23,50),(0x8635a,24,34),(30915,25,48),(0x4a2d3,25,50),(0x40586,27,46),(47544,28,46),(0x2db82,28,50),(5953,29,39),(96874,29,50),(0x32a48,29,51),(0x733cb,29,52),(0x5fe88,30,46),(14831,31,35),(86132,31,48),(0x5c114,32,34),(0x4d970,32,50),(55125,33,35),(31564,33,46),(0x54878,33,50),(27031,34,38),(0x4dce2d,34,51),(0xe6aa6,34,52),(0xa9c48,35,36),(21549,35,39),(31648,35,41),(0x25625e,35,48),(0x72ce3,35,49),(18828,36,43),(0x79f72,36,50),(0x38594,36,52),(2503,39,43),(13397,39,48),(42397,40,43),(0x2c555,40,48),(8453,40,50),(21444,41,46),(45987,41,50),(53270,43,47),(26303,43,51),(32600,43,52),(0x636d8,47,50),(81234,48,52),(0x2d8b7,49,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(502,![6,-24,23,3,40,-14,-14,0,-14,-11,19,-6,0]),(587,![6,4,-7,8,6,-7,-3,1,-8,-40,-31,23,32]),(33396,![2,0,1,2,-2,-3,-2,0,-2,4,0,0,3]),(981,![25,33,-17,-7,-40,20,10,7,23,37,-2,-40,-31]),(560,![13,17,5,40,-15,-36,3,9,-24,16,-1,-9,30]),(1643,![8,18,14,27,-27,-1,-27,-6,14,-18,21,40,-28]),(3374,![22,28,-2,-31,-4,-2,15,-17,-40,-4,-17,26,-7])]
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
theorem conclusion : AffineWireTree.Solves t762 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N762

namespace W113Vega13.C04.N763
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t763
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t763.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x36c0c,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020b04013302]⟩,⟨2,35394,0x121001010011,[.raw 2 0x377ddf5 8 0x134020b04013302]⟩,⟨2,52799,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x20ee5,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020134020b020706]⟩,⟨2,79758,0x2110110101100,[.raw 2 0x35d775f 8 0x133020b04013002]⟩,⟨2,0x22935,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x130020133020b04]⟩,⟨2,6517,0x1100100121100,[.raw 2 0x17df75f 10 0x12c020b040134020704]⟩,⟨2,75137,0x101201011001,[.raw 2 0x377dd7d 11 0x132021933012b01291907]⟩,⟨2,64058,0x110011000211,[.raw 2 0x35f5ff5 13 0x12e0207041931012b01261907]⟩,⟨2,57470,0x110011000112,[.raw 2 0x35f5fd7 8 0x12e020704013102]⟩,⟨2,0x1f09f,0x1001100111002,[.raw 2 0x1f5f57f 8 0x13102012e020704]⟩,⟨2,956,0x110001000112,[.raw 2 0x35fdfd7 8 0x12e020131020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t763.length) := [(37094,0,0),(73801,0,1),(74097,0,2),(74475,0,3),(76390,0,4),(75855,0,5),(75559,0,6),(75155,0,7),(75870,0,8),(74912,0,9),(76317,0,10),(76516,0,11),(74979,0,12),(37940,1,1),(74598,1,2),(75266,1,3),(74595,1,4),(76022,1,5),(75801,1,6),(75526,1,7),(76030,1,8),(74665,1,9),(75784,1,10),(76171,1,11),(75432,1,12),(38396,2,2),(74770,2,3),(75109,2,4),(75128,2,5),(74955,2,6),(75166,2,7),(75102,2,8),(76153,2,9),(75720,2,10),(75125,2,11),(74858,2,12),(37381,3,3),(75741,3,4),(75517,3,5),(75412,3,6),(75110,3,7),(75498,3,8),(74593,3,9),(75712,3,10),(76099,3,11),(75102,3,12),(0x2c48c3,3,34),(57464,3,39),(0xd21d5,3,51),(37802,4,4),(74971,4,5),(75091,4,6),(75389,4,7),(75000,4,8),(75720,4,9),(75073,4,10),(74884,4,11),(75693,4,12),(0x26c4f4,4,50),(37610,5,5),(75358,5,6),(75308,5,7),(75212,5,8),(75120,5,9),(74843,5,10),(74933,5,11),(75243,5,12),(37682,6,6),(75314,6,7),(75364,6,8),(74927,6,9),(75084,6,10),(75205,6,11),(75265,6,12),(37590,7,7),(75323,7,8),(74967,7,9),(75274,7,10),(75447,7,11),(75144,7,12),(0x1ff83e,7,47),(0x1337eb,7,52),(37600,8,8),(75135,8,9),(74806,8,10),(74874,8,11),(75269,8,12),(37827,9,9),(75475,9,10),(75048,9,11),(74527,9,12),(37303,10,10),(74549,10,11),(75528,10,12),(37411,11,11),(76049,11,12),(0x35fb99,11,35),(0x34fdac,11,46),(37775,12,12),(0x4a878,12,35),(0xe0020,13,35),(50345,13,46),(0x1d03c,13,47),(43451,14,35),(76076,15,45),(0x79750,15,51),(6448,16,46),(0x29abd,17,35),(0xa05f7,18,35),(0x25cda,18,50),(66277,19,50),(0xc72b5,24,34),(24831,24,47),(0x438c2,24,51),(13048,24,52),(42728,25,46),(0x2cc55,25,47),(84649,25,50),(60786,27,52),(93403,29,35),(0x295b7,29,46),(18229,29,47),(0x2070c,29,50),(0x5452b,30,34),(73336,30,46),(50069,32,34),(0x4d57f,32,50),(0x2ea29,33,50),(0x1df3c1,34,34),(0x4fda79,34,36),(0x1d0ed,34,39),(0x2fb793,34,51),(0x90d45,34,52),(0x179531,35,45),(0xf33cc,35,46),(0x3b87b,35,47),(0x1aef1f,35,48),(0x20a5c4,35,49),(0xa4681,35,50),(64977,36,39),(0xd9b03,36,46),(0xe5554,36,50),(0x46e4b,37,52),(733,38,45),(23041,39,40),(1322,39,43),(38623,39,48),(31137,39,52),(7677,40,43),(0x35535,40,52),(42381,41,50),(36358,43,46),(61664,43,47),(31678,43,51),(0x63ea2,44,51),(0x61992,45,45),(0xadc90,45,50),(40473,46,46),(0x47f06,46,48),(0x134917,47,52),(0x88a81,48,50),(0x6ff7b,48,51),(0xf621b,49,50),(0x18f809,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1123,![7,-15,6,10,23,-21,-16,-3,-21,-16,6,25,40]),(46528,![0,3,-4,1,-1,1,2,1,1,-3,0,2,2]),(177,![2,28,-40,14,-12,12,15,8,12,-27,-2,18,16]),(39646,![4,2,1,2,-2,-1,0,1,-1,1,-2,-3,1]),(302,![40,19,10,25,-18,-12,-4,6,-12,11,-24,-28,14]),(0x1ab33,![4,-1,-2,-1,2,0,-2,1,0,-1,3,-1,-1])]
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
theorem conclusion : AffineWireTree.Solves t763 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N763

namespace W113Vega13.C04.N767
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t767
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t767.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x10a368c647000109f8974,0x1001100111002,[.raw 2 0x1f5f57f 8 0x13102012e020704]⟩,⟨2,0xa5fcf56aa49431bd11be,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813012e02]⟩,⟨2,0xeb09704d3ffd43b34b28,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x44cc40670a025cd14ae,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c0201350134012e020708]⟩,⟨2,0x649323619c440efe3e48,0x1000110121100,[.raw 2 0x1fd775f 21 0x5330a24021f02190418020f0f0d01350134012e06]⟩,⟨2,0x4eeaf309f25c48c559e,0x111011020011,[.raw 2 0x3575ff5 12 0x1350134012e020708012c02]⟩,⟨2,0x1fc0fe5212e8f8d79fcc,0x111001020011,[.raw 2 0x357dff5 21 0x1350134012e0605330a24021f02190418020f0f0d]⟩,⟨2,0x960e25cd83ce9504618e,0x1010010200110,[.raw 2 0x1df7fd7 8 0x132020128020b04]⟩,⟨2,0x18d78129cac0a9333414,0x1101211001,[.raw 2 0x3f5dd7d 8 0x128020132020b04]⟩,⟨2,0xbd3fc7e83a79e8eef90e,0x1110010200110,[.raw 2 0x15f7fd7 8 0x132020b04012802]⟩,⟨2,0xe7e8f1e574625701dd0e,0x101001010021,[.raw 2 0x377ddfd 29 0x13502053405330a32053014240221021f021e02170216061404102319]⟩,⟨2,0xa4fd96df2fdbfe21bd26,0x101001020011,[.raw 2 0x377dff5 23 0x135020f340a330532052f052d061f021b020f0a041413]⟩,⟨2,0x43a054d864d9667fa2b4,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x45a0af574b72178d19ce,0x110011000112,[.raw 2 0x35f5fd7 8 0x12e020704013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t767.length) := [(0x35f2c086c5122841bffe4,3,13),(0x47a5576d62534b7f348a,3,39),(0x9085a1d2bec0fe9c562c,3,41),(0x43b45ab2254a23f8eb038,7,14),(0xcad698216bb9845f21c0,7,16),(0x1410bdab50e27304df56,7,42),(0xa48a4580bcdad4f37f8,11,13),(0x371788bfd3412e025254,11,16),(0x1cadef1383b99189f54e,11,41),(0xe09e83b089aee09426ece,12,53),(0x78fcd6ef6388e860ca8c,13,13),(0x1fe56873cebc0449feec,13,22),(0xd017bee3dbe490183270,13,35),(0x27ab0c930927eca96fb42,13,51),(0x618b265b4fbe130bb2a8,14,14),(0x38e70ba7811416a67f9c,14,22),(0x374903391a47e59063f94,14,35),(0x27addf251e0c0958d92d2,14,50),(0xa48a4580bcdad4f37f8,15,34),(0xecc34ac943f41c89995a,15,51),(0x6964f23bb35e9c97270a,15,53),(0x15071533601d031ece0b0,16,16),(0xa5218f3d418f7f562f0,16,31),(0x2107c876b4c4d04bc62ee,16,51),(0x1b680041ab42a215efc80,18,31),(0x5f1dbb86cb37f2b6cbbd6,18,51),(0x1ff267202bd8347e2a3b4,18,53),(0xa3544d65439887670bc,20,24),(0x26662b9b46fa3bb9ed74,22,22),(0x88a7945f5e2558d8eb54,22,48),(0x4eaa02b60f3b93472ab8,23,23),(0xc3e0f55a4a42eba4af70,23,37),(0xa1a89bbb24a6d6418672,23,49),(0x62af0e83a30e3d7d2908,24,24),(0x1533a68c4e68be16f36a4,24,34),(0x3b458cdee7d7c062bb26e,24,40),(0x308d5cc6bdbd11bcbb74,24,45),(0xdb6652cd1dd3c2cae98,24,49),(0x96de0b59670091584878,24,52),(0xc9c6835314ed4282737c,25,37),(0xaf0d375e065aeeb6ae0,25,39),(0x134db538815d602fcbcca,25,49),(0x1e5e981400e9f4a5e4806,26,51),(0x1848fa218644faa1b74d8,27,37),(0x250a26c6d5c660c51b60,28,29),(0x504386e10b627d7cc0018,28,36),(0x1dab12dd51f78dc5b9820,28,37),(0x34d6e40a97f96d58262e,28,51),(0x32450b66d649de224d08,29,29),(0x3c773979d6001ca5e6268,29,34),(0x897fdd0b98a0657de16,29,38),(0xa5aa74b93382f1d04b36,30,49),(0x19e5a4c33b8e94d6d8b2,30,51),(0x625df81d51931df0030c,31,31),(0xf2453b74aada51d6f2f4,31,46),(0x1c74d1503b23745727c36,31,51),(0xe79963c41812b3b3470,33,51),(0xe99cd4218e32ad5da152,33,53),(0x2da98f8d36b3e1877d4a,34,38),(0x1cae0b9bc40d2a74aeb0,34,41),(0x291967d50973e751af39a,34,45),(0x131df5317c8869ade1a,35,39),(0xea1d8cf2c62e4c5b2ce4c,35,49),(0x187881b6327d701b809e,37,38),(0x64393eafaddc4e911f68,38,51),(0x368d12c9d5b0863731,39,39),(0x1e38c41f7197c105324b,39,40),(0x126ea05c7b404b9335f8,39,46),(0xf991b138c8d03e918a5,39,48),(0x49b045bf553c70ce80c3,39,50),(0x367d2ff1b1bf52f18a09,39,53),(0x2eb939be5edc5fb6c33df,40,49),(0x255a8060003b9f9b766c,41,51),(0x5d78f774059f1b96c3b7,41,53),(0x8668bb372b6bf42120ba,44,53),(0x27559d5324e6cb506263f,45,53),(0x2a1fcbb7373db5f1b14d4,48,53),(0x165d22af79a321db61e18,52,52)]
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
theorem conclusion : AffineWireTree.Solves t767 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N767

namespace W113Vega13.C04.N769
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t769
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t769.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x27319,0x1001100111002,[.raw 2 0x1f5f57f 8 0x13102012e020704]⟩,⟨2,0x2d577,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1931012b01261907012e020704]⟩,⟨2,79408,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x21e9b,0x1000010121100,[.raw 2 0x1ff775f 26 0x1330207040329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x19409,0x2110110101100,[.raw 2 0x35d775f 8 0x135020b04013002]⟩,⟨2,2367,0x1010010200110,[.raw 2 0x1df7fd7 8 0x132020128020b04]⟩,⟨2,0x24d92,0x1110010200110,[.raw 2 0x15f7fd7 8 0x132020b04012802]⟩,⟨2,4185,0x101101211001,[.raw 2 0x375dd7d 8 0x128020b04013202]⟩,⟨2,8693,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x130020135020b04]⟩,⟨2,0x275e3,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020b04013502]⟩,⟨2,4572,0x110101000211,[.raw 2 0x35ddff5 27 0x323101962e642d032a02270a213c1f281d02931101330209020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t769.length) := [(4122,0,0),(8040,0,1),(8030,0,2),(8200,0,3),(8179,0,4),(7828,0,5),(7969,0,6),(8056,0,7),(8015,0,8),(7843,0,9),(8299,0,10),(8453,0,11),(7995,0,12),(4158,1,1),(7892,1,2),(8405,1,3),(8173,1,4),(7895,1,5),(8428,1,6),(8026,1,7),(8163,1,8),(7927,1,9),(7723,1,10),(8043,1,11),(8023,1,12),(4021,2,2),(8369,2,3),(8143,2,4),(7814,2,5),(8179,2,6),(8062,2,7),(7971,2,8),(8395,2,9),(8107,2,10),(8041,2,11),(8195,2,12),(3346,3,3),(7843,3,4),(8858,3,5),(7236,3,6),(8121,3,7),(7707,3,8),(7569,3,9),(8329,3,10),(8149,3,11),(7887,3,12),(0x5cbba,3,13),(0x1c831,3,14),(0x974ab,3,15),(0x343a5,3,16),(0x23e43,3,24),(0x3bbef,3,31),(0x7309aa,3,36),(58934,3,39),(6326,3,43),(0x161b3a,3,48),(0x1f02e9,3,50),(18793,3,51),(0x1b2a97,3,53),(4089,4,4),(8128,4,5),(7669,4,6),(8082,4,7),(7954,4,8),(7540,4,9),(8360,4,10),(8506,4,11),(7928,4,12),(3934,5,5),(8684,5,6),(8058,5,7),(8494,5,8),(8331,5,9),(7679,5,10),(7855,5,11),(8203,5,12),(4131,6,6),(7984,6,7),(8173,6,8),(8286,6,9),(7572,6,10),(7304,6,11),(7940,6,12),(4051,7,7),(8058,7,8),(0x16dd5d,7,9),(8123,7,10),(8158,7,11),(8105,7,12),(0x70115,7,22),(0xcc74a,7,23),(0x2f88c8,7,37),(74232,7,39),(51125,7,47),(0x14873d,7,48),(0x22f249,7,49),(0xb5977,7,52),(0x196809,7,53),(4112,8,8),(8012,8,9),(7792,8,10),(7772,8,11),(7978,8,12),(4599,9,9),(7884,9,10),(7024,9,11),(8226,9,12),(0x15df13,9,34),(0xa9c2b,9,48),(0x235592,9,51),(4343,10,10),(8656,10,11),(8148,10,12),(4603,11,11),(7980,11,12),(83480,11,39),(0x163d41,11,51),(4071,12,12),(54557,13,51),(0xfcdde,14,35),(0x1bf4d,15,51),(0x6ed65,16,51),(0x2d5e6,22,51),(0x5850a,23,40),(1870,23,43),(0xe5874,23,51),(0x5d6ed,24,34),(59795,24,40),(0x5662b,24,51),(8054,25,43),(0x2fcdf,26,51),(51731,28,34),(89462,29,34),(8639,29,39),(0x7e23a,29,53),(0x140eb1,29,54),(15602,30,31),(0x2fd73,30,54),(0x99ab0,31,35),(0xf304a,34,34),(84764,34,39),(0x44645,34,40),(0x5bf0e,34,51),(0x134c5b,34,52),(0x2f4254,34,53),(29075,35,43),(0x69890,35,46),(0x35d7d5,35,48),(0x2d0b2b,35,54),(40252,36,43),(14711,37,43),(50731,38,51),(7244,39,48),(4495,39,54),(0x92dcf,40,40),(0x50d33,40,49),(75235,40,53),(0xd7bde,40,54),(43930,43,53),(0x4e250,46,46),(0x44372,46,54),(0x7cc2a,48,48),(0x3800a,48,54),(0xfb626,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(7428,![4,1,1,1,-3,-1,0,0,-2,1,-4,2,4]),(43,![3,-26,17,-2,-5,-16,-18,0,-19,40,31,-4,11]),(1484,![11,-2,-2,9,16,-12,-23,3,-10,-32,22,40,-2]),(85958,![2,4,1,1,-1,-2,-1,-1,-3,0,-4,4,2]),(0x36ae1,![1,0,0,0,1,1,0,-1,2,-4,-1,2,-3]),(888,![3,12,10,-40,-9,21,-18,0,-10,-7,3,-6,-6])]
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
theorem conclusion : AffineWireTree.Solves t769 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N769

namespace W113Vega13.C04.N770
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t770
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t770.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xd844440,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1931012b012619070136020b04]⟩,⟨2,0x75b986c,0x1001100111002,[.raw 2 0x1f5f57f 8 0x131020136020b04]⟩,⟨2,0xa00d4a,0x1001110111002,[.raw 2 0x1f5757f 8 0x131020704012e02]⟩,⟨2,0x1d52695,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c020136020b020906]⟩,⟨2,0x9314d0,0x2010110101100,[.raw 2 0x3dd775f 8 0x135020130020b04]⟩,⟨2,0x5502805,0x2110110101100,[.raw 2 0x35d775f 8 0x135020b04013002]⟩,⟨2,0x5b8b7e6,0x1010010200110,[.raw 2 0x1df7fd7 8 0x132020128020b04]⟩,⟨2,0x4d1a1b6,0x1110010200110,[.raw 2 0x15f7fd7 8 0x132020b04012802]⟩,⟨2,0x3618f9a,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x130020135020b04]⟩,⟨2,0x7cc4616,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020b04013502]⟩,⟨2,0x376e8c,0x110101000211,[.raw 2 0x35ddff5 27 0x323101962e642d032a02270a213c1f281d02931101330209020706]⟩,⟨2,0x679f3ec,0x1000010121100,[.raw 2 0x1ff775f 26 0x1330207040329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x104471,0x110101020011,[.raw 2 0x35ddff5 21 0x53314240a23021f061d020d0f0d01330209020706]⟩,⟨2,0x1e8a66b,0x111101000211,[.raw 2 0x355dff5 32 0x1fa3101c82e072b022a052705261421321d141c641b140e03a9170133020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t770.length) := [(0x98d83,0,0),(0x1325cb,0,1),(0x131e23,0,2),(0x131ef2,0,3),(0x132243,0,4),(0x131d5f,0,5),(0x131c0c,0,6),(0x131f04,0,7),(0x131da6,0,8),(0x131f5a,0,9),(0x13217e,0,10),(0x132154,0,11),(0x1320f0,0,12),(0x98c1c,1,1),(0x131e0e,1,2),(0x131f3c,1,3),(0x13203c,1,4),(0x1321be,1,5),(0x13279b,1,6),(0x131ec6,1,7),(0x132185,1,8),(0x1321d7,1,9),(0x131881,1,10),(0x1319eb,1,11),(0x131d27,1,12),(0x98bfb,2,2),(0x131f38,2,3),(0x132838,2,4),(0x131e11,2,5),(0x131fd9,2,6),(0x131f27,2,7),(0x1320a6,2,8),(0x132355,2,9),(0x131f6d,2,10),(0x131d6f,2,11),(0x132089,2,12),(0x6b26d210,3,3),(0x131f29,3,4),(0x131fd5,3,5),(0x131f97,3,6),(0x131f9b,3,7),(0x131fd2,3,8),(0x131f8a,3,9),(0x131fa9,3,10),(0x3756d6a7,3,11),(0x131fc3,3,12),(0x242aeee1,3,13),(0x2ff4fc5b,3,16),(0x795cdc6,3,18),(0x509d3973,3,24),(0x1be7b,3,31),(0x27ddefae8,3,36),(0x4924a757,3,37),(0xf58035,3,39),(0x95b0492,3,53),(0x98bcd,4,4),(0x131fcb,4,5),(0x131e3d,4,6),(0x131f06,4,7),(0x131dc0,4,8),(0x131ae7,4,9),(0x132047,4,10),(0x1320a3,4,11),(0x131d5b,4,12),(0x99019,5,5),(0x131ea6,5,6),(0x131f84,5,7),(0x131fb6,5,8),(0x131ef1,5,9),(0x131f27,5,10),(0x1321c5,5,11),(0x132079,5,12),(0x98d21,6,6),(0x13210e,6,7),(0x131d35,6,8),(0x131cb5,6,9),(0x1321b0,6,10),(0x1322da,6,11),(0x13219b,6,12),(0x98f82,7,7),(0x131f80,7,8),(0xa036e30e,7,9),(0x131ee2,7,10),(0x131fe3,7,11),(0x131fee,7,12),(0x68fad11,7,22),(0x1484e195,7,28),(0x6ad22cb,7,29),(0xa05b1dd0,7,37),(0x9129f93a,7,48),(0x242f5905,7,49),(0x583dc8b,7,52),(0xe15529de,7,53),(0x33d4efe1,7,54),(0x99021,8,8),(0x131cd5,8,9),(0x1320b0,8,10),(0x13224a,8,11),(0x131fbd,8,12),(0x98fb3,9,9),(0x132130,9,10),(0x13210a,9,11),(0x132114,9,12),(0x14165c5b,9,37),(0x1f82c82a,9,48),(0x990f7,10,10),(0x131e22,10,11),(0x131e16,10,12),(0x98ec8,11,11),(0x131da4,11,12),(0x7ad98b4,11,13),(0xce6d9c4,11,54),(0x98f9d,12,12),(0x20a9fe63,13,34),(0x7a12080,13,51),(0x9ca4957,14,34),(0x1e36b20,14,35),(0x36c10f4,14,51),(0x9ae8ba2,15,51),(0x1d5bb25,16,51),(0xc12c959,17,51),(0xbdf9661,18,51),(0x19b46f20,20,51),(0x31674e5,22,51),(0x4850644,23,24),(0x2ef5ffd,23,40),(0x831220,23,43),(0x2603066,24,25),(0x3f9a2d71,24,34),(0xead9985,24,35),(0x26c9b97,24,40),(0x2aec5175,24,51),(0xfcbab88,26,51),(0x1755837,27,51),(0x9d0e64,28,49),(0x1bbe68f,29,39),(0x1d9c4ed8,29,49),(0x20031535,29,51),(0x10247972,31,35),(0x12059a8c,31,51),(0x25c08fe,34,38),(0xa2acc99,34,39),(0x7d3ffb78,34,48),(0x31a7268a,34,53),(0x6c32d5,35,39),(0x20e71bab,35,48),(0xc73b2ee7,35,49),(0x1e4fbf05,35,53),(0x361a434,37,43),(0xeff56,39,43),(0x297f156,39,54),(0x292b4970,40,49),(0x40dd74,43,48),(0x1f99e84,48,54),(0xcf21a7e,49,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xbbc61,![5,15,1,0,-16,15,23,0,4,-6,-40,0,0]),(0x243e61,![12,13,12,0,-6,-3,-5,1,-6,-40,11,1,-17]),(0x1bd7f,![34,-28,33,0,-40,14,30,-3,1,-10,-23,-9,-15]),(0x628618,![2,17,1,0,-5,-13,22,2,-40,8,-7,-1,20]),(0x2d9a96,![6,34,32,0,-29,-5,-40,16,-15,-33,24,0,-5]),(0x34783d,![0,6,3,0,0,-12,-2,8,10,10,-2,-40,0]),(0x7dd6ca3,![3,1,1,0,0,0,1,0,0,-2,-4,1,-1]),(0x1a3b0,![10,-25,-16,0,17,4,16,7,18,21,-10,-40,-10]),(0x4341519,![2,1,1,0,-1,-1,1,1,-4,2,0,-2,1]),(0xb6c60,![16,13,13,0,-13,-9,8,7,-40,22,-4,-19,12])]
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
theorem conclusion : AffineWireTree.Solves t770 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N770

namespace W113Vega13.C04.N771
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t771
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t771.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1d3eccb,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d02012e02090207020308]⟩,⟨2,0x1bd6093c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x2377339,0x110101020011,[.raw 2 0x35ddff5 21 0x53314240a23021f061d020d0f0d01330209020706]⟩,⟨2,0x127a84f,0x1010010200110,[.raw 2 0x1df7fd7 8 0x132020128020b04]⟩,⟨2,0x24ff3e0,0x1010010201110,[.raw 2 0x1df7f57 25 0x1320203040a34053305250a22041d021c021802170a070a13]⟩,⟨2,0x9dcbefb,0x101101210001,[.raw 2 0x375ddfd 25 0xa34053305250a22041d021c021802170a070a130132020304]⟩,⟨2,0xe650596,0x1110010200110,[.raw 2 0x15f7fd7 8 0x132020b04012802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t771.length) := [(0xa56e7,0,0),(0x14ad23,0,1),(0x14af40,0,2),(0x14add6,0,3),(0x14ab5b,0,4),(0x14aef4,0,5),(0x14aded,0,6),(0x14ae31,0,7),(0x14ae8c,0,8),(0x14ae43,0,9),(0x14adef,0,10),(0x14ad1e,0,11),(0x14ad80,0,12),(0xa56f0,1,1),(0x14ac3b,1,2),(0x14add4,1,3),(0x14b14c,1,4),(0x14acb3,1,5),(0x14b016,1,6),(0x14adec,1,7),(0x14af77,1,8),(0x14acb6,1,9),(0x14ab78,1,10),(0x14ae0f,1,11),(0x14addb,1,12),(0xa55dc,2,2),(0x14ae09,2,3),(0x14b04c,2,4),(0x14ad55,2,5),(0x14b086,2,6),(0x14ad84,2,7),(0x14adf0,2,8),(0x14ae40,2,9),(0x14ac18,2,10),(0x14ae91,2,11),(0x14ae50,2,12),(0xa56da,3,3),(0x14ad9e,3,4),(0x14ae16,3,5),(0x14adee,3,6),(0x14ae05,3,7),(0x7f4adfd5,3,8),(0x14ae14,3,9),(0x14adf5,3,10),(0x14adf2,3,11),(0x14adca,3,12),(0x2f249e05,3,15),(0x13a10d94,3,17),(0x140062bd,3,27),(0x758aaef,3,28),(0x679d917,3,29),(0x693b6794,3,37),(0x2acdb05,3,38),(0x51ccabcd,3,45),(0x7f57e25,3,49),(0xa55e9,4,4),(0x14ae3f,4,5),(0x14aa29,4,6),(0x14ae64,4,7),(0x14ae3f,4,8),(0x14acde,4,9),(0x14b0d7,4,10),(0x14ae7e,4,11),(0x14ad61,4,12),(0xa56f9,5,5),(0x14af05,5,6),(0x14adee,5,7),(0x14ad9e,5,8),(0x14ae94,5,9),(0x14ad46,5,10),(0x14ad81,5,11),(0x14ae31,5,12),(0xa54ac,6,6),(0x14adc6,6,7),(0x14abae,6,8),(0x14ae85,6,9),(0x14b1e2,6,10),(0x14ad57,6,11),(0x14ae2a,6,12),(0xa56cf,7,7),(0x14ad73,7,8),(0x14ae05,7,9),(0x90bad211,7,10),(0x14ae36,7,11),(0x112238fd8,7,12),(0x118d08bd,7,29),(0x2ccea322,7,31),(0x558a34aa7,7,36),(0x14214affa,7,37),(0x30fb9fc,7,39),(0x24b74ba4,7,46),(0x91a988ff,7,48),(0x19180490a,7,49),(0xa55f2,8,8),(0x14ae03,8,9),(0x14b018,8,10),(0x14aeab,8,11),(0x14ae71,8,12),(0xa5747,9,9),(0x14ad61,9,10),(0x14ad56,9,11),(0x14adf3,9,12),(0x6c3dd751,9,36),(0xa54f0,10,10),(0x14adbf,10,11),(0x14ad84,10,12),(0xa5735,11,11),(0x14ad39,11,12),(0x2d68e982,11,29),(0x97de62e,11,36),(0x4746694,11,51),(0x5b49c591,11,52),(0xa56e3,12,12),(0x57aa5b02,12,35),(0xa3e71,13,13),(0x2420a03,13,29),(0x1bb367e1,13,34),(0x6c8b1b,13,39),(0x455139d,13,50),(0xeed7341,13,51),(0x243cd137,13,52),(0x204e8e0,14,25),(0x911652a,14,34),(0x185f4f1,14,39),(0x242c375a,16,51),(0xbab5101,16,52),(0x1f611b64,18,51),(0x108d8d25,18,52),(0x52fd857,24,25),(0x564455e3,24,35),(0x1dfdc23,24,40),(0x287274f2,24,51),(0x20dcb0e,25,37),(0x2ed7985,25,49),(0xa0753d0,28,52),(0xedddac0a,29,36),(0x5b891a59,29,37),(0x3227d15d,29,49),(0x2a026a44,29,51),(0x2d9e3263,31,34),(0xdf8acb,31,39),(0x9df13a70,34,37),(0xe4095f,34,38),(0x168d625,34,48),(0x307dc245,34,52),(0x10779bb23,35,36),(0x113bafc8,35,37),(0x56fdeff,35,49),(0x4dd4ce2,36,39),(0x1d1114239,36,51),(0x3a08a62d,36,52),(0x1aeb4733,37,37),(0x6ab357,37,39),(0x56352c5b,37,51),(0x3004b6b9,37,52),(0xa7fec9,39,48),(0x17889fb,39,50),(0x295ffc0b,40,49),(0x4f2cf2b,41,51),(0x6798f814,46,52),(0x1cd3028f,48,51),(0x48784fe6,49,51),(0x521ec9ec,49,52),(0x4acd3db3,51,51),(0x2acf3f8,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x77fb2,![5,-31,-15,0,17,-1,40,2,19,1,-37,-2,-4]),(0xef0bfdf,![2,1,-2,0,1,-1,2,0,-4,3,-1,-1,2]),(0x3f7857,![17,-40,-1,2,-11,11,23,0,4,15,-19,-1,-3]),(0x200b8,![4,4,23,2,-16,-9,-3,18,7,-2,0,-40,-11]),(0xc6027,![19,-5,1,1,-27,7,15,2,-11,12,-2,-40,9]),(0x2e557e,![3,22,0,-3,-10,9,-26,6,-40,1,33,9,12]),(0x13858c,![32,-8,-33,10,40,-18,19,-9,-27,6,-3,5,16])]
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
theorem conclusion : AffineWireTree.Solves t771 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N771

namespace W113Vega13.C04.N775
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t775
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t775.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x24f73,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x1f9f4,0x1000200111100,[.raw 2 0x1fff55f 6 0x12c02013302]⟩,⟨2,75580,0x2100100101100,[.raw 2 0x37df75f 10 0x136020130020a020706]⟩,⟨2,18004,0x2110100101100,[.raw 2 0x35df75f 10 0x136020a040130020704]⟩,⟨2,81641,0x1000010201110,[.raw 2 0x1ff7f57 31 0x13402642f192e642d0429012601c8221e200a1d781c461b1e0d3207039019]⟩,⟨2,360,0x1010010200110,[.raw 2 0x1df7fd7 8 0x132020128020b04]⟩,⟨2,39915,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1931012b01261907012e020704]⟩,⟨2,1169,0x1110010200110,[.raw 2 0x15f7fd7 8 0x132020b04012802]⟩,⟨2,85890,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x130020136020a020706]⟩,⟨2,0x1e9dc,0x1000010101120,[.raw 2 0x1ff775f 24 0x134020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,25604,0x111011000211,[.raw 2 0x3575ff5 10 0x12e0209020706012c02]⟩,⟨2,43093,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,68147,0x110001000112,[.raw 2 0x35fdfd7 8 0x12e020131020704]⟩,⟨2,43149,0x110011000112,[.raw 2 0x35f5fd7 8 0x12e020704013102]⟩,⟨2,0x1b205,0x111101010021,[.raw 2 0x355ddfd 24 0x329012702261e21661d0a1b141a0a160a12029813013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t775.length) := [(5447,0,0),(12579,0,1),(12253,0,2),(11615,0,3),(12049,0,4),(11610,0,5),(12397,0,6),(11329,0,7),(11990,0,8),(13039,0,9),(11437,0,10),(12124,0,11),(12236,0,12),(6401,1,1),(12174,1,2),(11668,1,3),(11718,1,4),(11634,1,5),(12444,1,6),(12088,1,7),(11444,1,8),(11370,1,9),(12159,1,10),(12673,1,11),(12025,1,12),(6186,2,2),(12069,2,3),(12137,2,4),(11777,2,5),(11688,2,6),(11960,2,7),(11838,2,8),(11951,2,9),(12180,2,10),(12579,2,11),(12364,2,12),(6162,3,3),(12396,3,4),(12324,3,5),(11874,3,6),(0x67610,3,7),(12507,3,8),(12671,3,9),(0x214d79,3,10),(11747,3,11),(12216,3,12),(0x2ceef,3,13),(0x9482f,3,14),(0x6bc8e,3,15),(0x1253aa,3,23),(29962,3,31),(43729,3,38),(0x8f1c3,3,47),(0x1559e2,3,52),(0x132edb,3,53),(0x1435a5,3,54),(5670,4,4),(12843,4,5),(12251,4,6),(12709,4,7),(12710,4,8),(12945,4,9),(12310,4,10),(11361,4,11),(11170,4,12),(0x31de7,4,54),(6168,5,5),(12008,5,6),(11874,5,7),(12494,5,8),(12205,5,9),(11894,5,10),(11643,5,11),(12507,5,12),(6356,6,6),(12194,6,7),(11738,6,8),(11004,6,9),(12128,6,10),(12131,6,11),(12202,6,12),(5785,7,7),(12108,7,8),(12238,7,9),(0x2135df,7,10),(12031,7,11),(12608,7,12),(0x52eee,7,29),(32527,7,39),(0x20139e,7,51),(0x1d6231,7,52),(0x111e41,7,54),(6283,8,8),(12178,8,9),(12061,8,10),(11678,8,11),(12389,8,12),(5630,9,9),(12523,9,10),(12384,9,11),(12763,9,12),(5921,10,10),(12091,10,11),(12342,10,12),(0x67255,10,13),(84134,10,15),(0x1c8a7,10,28),(0x19d645,10,35),(7445,10,38),(0x88ea6,10,53),(6293,11,11),(11774,11,12),(5604,12,12),(37778,13,15),(2742,13,32),(11214,13,36),(0x4476d,13,44),(0x4ac01,13,47),(0x25e44,14,35),(0x3d082,14,53),(19657,15,15),(0x4c8db,15,54),(0x1b57a,22,35),(0x879ce,22,50),(15112,22,52),(0x3dd6e,22,53),(86412,23,29),(0x100393,23,35),(67156,24,28),(49646,24,36),(0x33413,24,37),(0x27af5,24,51),(63096,24,52),(0x1977d,29,31),(0x49413,29,36),(0x53f53,31,34),(51572,31,35),(0xa1fd5,32,36),(7991,32,49),(0x1da0a,32,54),(20765,34,38),(0x1220c3,34,54),(0xdf91b,35,48),(0x4ed1b,35,50),(0x14d5a9,35,54),(0xc4dfc,37,46),(80832,37,53),(26391,38,49),(24342,38,50),(35383,39,46),(32477,43,54),(0x76f95,46,46),(0x7d003,46,51),(0x4e58d,46,53),(0x37bab,47,48),(0x77b38,48,52),(33387,50,53),(0x4e14c,52,52),(0x44c05,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(922,![24,-8,-10,7,30,-5,-16,-2,-8,-40,6,12,26]),(306,![8,-5,25,5,-8,-14,-40,-6,-5,25,5,24,6]),(14654,![0,1,-1,-2,0,-1,-2,1,4,-1,-2,1,-2]),(777,![40,-7,3,11,-27,18,-4,32,4,-12,22,-3,-27]),(182,![11,40,8,-25,-24,-27,20,-5,-32,-20,-2,26,-6])]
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
theorem conclusion : AffineWireTree.Solves t775 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N775

namespace W113Vega13.C04.N776
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t776
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t776.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x323cc2e7449c02bb746e,0x111011020011,[.raw 2 0x3575ff5 8 0x136020b04012c02]⟩,⟨2,0x4a976933b3095564330e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020136020b04]⟩,⟨2,0xa0288fd373a7fcb6eda,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x6ce779665cba7c729c,0x111011000211,[.raw 2 0x3575ff5 10 0x12e0209020706012c02]⟩,⟨2,0x111c6447d72655a8fdc8,0x111101010021,[.raw 2 0x355ddfd 24 0x329012702261e21661d0a1b141a0a160a12029813013402]⟩,⟨2,0x13256e3a880015029a7a,0x1100100121100,[.raw 2 0x17df75f 8 0x12c020b04013602]⟩,⟨2,0x62ef50fa334895e6356,0x111101210001,[.raw 2 0x355ddfd 31 0x19364b2f192e642d0429012601962214206e1c3c1b140d320b02de19013402]⟩,⟨2,0xcc799932f829e4bb1a8,0x1110010200110,[.raw 2 0x15f7fd7 8 0x132020b04012802]⟩,⟨2,0x26c36788d36413ecd74,0x110011000112,[.raw 2 0x35f5fd7 8 0x12e020704013102]⟩,⟨2,0x169265215a0d74ad5184,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x21c9be72d86064d519c,0x110011000211,[.raw 2 0x35f5ff5 13 0x12e0207041931012b01261907]⟩,⟨2,0x123f3a05f82511974834,0x101101211001,[.raw 2 0x375dd7d 8 0x128020b04013202]⟩,⟨2,0x186e808c2e721deb4e6,0x1000010201110,[.raw 2 0x1ff7f57 31 0x1340219364b2f192e642d0429012601962214206e1c3c1b140d320b02de19]⟩,⟨2,0x2a8fdbb949f9404181dc,0x1000010101120,[.raw 2 0x1ff775f 24 0x134020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x25cb63315f03134bc650,0x1001100111002,[.raw 2 0x1f5f57f 8 0x13102012e020704]⟩,⟨2,0x173c7cf8370bf11c6560,0x1010010200110,[.raw 2 0x1df7fd7 8 0x132020128020b04]⟩,⟨2,0x752bd6b6b1875312bd2,0x1010010100120,[.raw 2 0x1df77df 19 0x1320205350534061d021802170a0b0a030a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t776.length) := [(0xa28f13eb08bf5c447b18,3,13),(0xcd94a7cdb6bf56a17814,3,15),(0x7d02271cfbdf3efc8e92,3,54),(0x3403f693612ab302b984,7,20),(0x219e4abb9ff24234322ac,7,49),(0x103f86a6f3d060d13764,10,15),(0xa66b66a4dda3809730e6,11,45),(0x1bd1314da38b5cd39874,12,32),(0x5113009ef2907ba8ce234,12,35),(0x62d9ced7c13f4b8074c2,12,46),(0x3b392f858cecc8aa7b94,13,13),(0x13d521f12fa906484b9c,13,29),(0x14bc2c4e22b28b138020,13,36),(0x150fb59d516b7dca4ad4,13,48),(0x741732e3d8ccf6e95564,13,52),(0x48a46cbbb375c5dfb34,14,28),(0x7a9e3b76b445cd8d8028,14,46),(0x1b61e2fefe5c98e40f64,14,47),(0x249db319177a49f5db1a,14,53),(0x1c53071454f7d9674694,15,15),(0x6507074b90078908b5d0,15,36),(0x1095f06c0b1895903b64,15,49),(0xcd61abe32a4e428da3fa,18,53),(0x1632f5bde0248d8ac490,20,53),(0x2993ae653c52fdf9df28,22,46),(0x183bdcd1a1cb587f847a,22,50),(0xb0347e0506c96866f206,22,52),(0x449a6da72987c99fc900,23,34),(0x81fc35379e830689bb2,23,54),(0x159aeaaeddd4ed2e09a4,24,24),(0xddc6bc42f037509a64c,24,29),(0x5d0bf26e9ee1ae27664,24,39),(0x233a21acdb45e8cc2d30,24,40),(0x3c085fe42efccd7a8146,24,45),(0xa40b86b5ad16b9f9419c,24,49),(0xb9887bdff947070bb4,27,52),(0xb463aafe37ae2b43fa08,28,36),(0xfdcd60716f8edb009d90,29,36),(0x2a24a1adaf8b827db83c,29,48),(0x28ecb7c47625047fe6f4,29,51),(0xcd678ce332e826eda58,29,52),(0x48c11de4001ce87b8a20,32,37),(0xf093a4553d68026ff74,33,53),(0x185dee0f2466faebbe73c,34,36),(0x560c159e9cf8e1fe244a,35,37),(0xb7e1ff1e9a5cd4c82c,35,39),(0x46b5e8eba714f9584c98,35,48),(0x18e3bc1ba81c0151e6614,35,49),(0x9d2781059a5450b885a,36,38),(0x464fea6bddeba35fb91,37,43),(0x8ab7c65d3ebc7f71e662,37,54),(0x55b51a7f0c02f69fc2,38,39),(0x132085d5a0be2e7ac85,38,44),(0xe8ceb49c1aacebc8c15,38,45),(0x565373b7f0eb3e1a30b,38,46),(0xd6aa3ece11772173d47,38,47),(0xfa532939b62615527c2,38,49),(0x451029993a9817f3cd1,38,50),(0x762754ac8f940a68ce8,38,53),(0x16b2f92d316b4026759,39,45),(0xb755067c58964abb134,39,52),(0x2527950231d0c9a27e2,39,54),(0x344cfbcaaddbeb11dfb,42,53),(0x100ad492a50bed27e93b,43,45),(0x7723ccb20dbe0a725d,43,52),(0x3128514990dfd520a7ca1,44,53),(0x2c7bb87dc84bb7e316e3,45,45),(0xcbb69679d8f42ea23035,45,49),(0x3cfc8c0c3367cc4d8ea9,46,46),(0x4e44c9c5a8b15e466367,46,49),(0x3029b43101f8eeeee99a,47,47),(0x1ac69ad796c63e63b7299,47,49),(0x3b7bc3d6634cb26a2e04,49,54),(0xe79fed5c2ce02a834b6e,51,54),(0x63c487b063280d266ada,52,54)]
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
theorem conclusion : AffineWireTree.Solves t776 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N776

namespace W113Vega13.C04.N779
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t779
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t779.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x241da60904c53a679af4,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13702012802]⟩,⟨2,0xcedd60c6f0918f42b7c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x1240a69d00b6f5b10a10,0x1000200111100,[.raw 2 0x1fff55f 6 0x12c02013302]⟩,⟨2,0x1804f566109a1028ea0,0x110011000112,[.raw 2 0x35f5fd7 8 0x12e020704013102]⟩,⟨2,0x408a9b584dc268bc3ea,0x1000010101120,[.raw 2 0x1ff775f 24 0x134020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x4f36cd6ba7ae8256f58,0x111011000211,[.raw 2 0x3575ff5 10 0x12e0209020706012c02]⟩,⟨2,0x26a2aa0d4fac5ad808ca,0x1000010201110,[.raw 2 0x1ff7f57 34 0x134027d367d3502c52f7d2e7d2d032b0d2901fa22642002b61c01b41b1e0f088119]⟩,⟨2,0x4634158d4893998f920,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813012e02]⟩,⟨2,0x509c8357aa8e54f3b4c,0x1001100111002,[.raw 2 0x1f5f57f 8 0x13102012e020704]⟩,⟨2,0x2b0fee17633775ba6bc,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t779.length) := [(0x250328d523edc097ea08,3,15),(0x149bfe67fc5fd4f9ee20,3,18),(0x36396b759cb42df8e5c0,3,23),(0x26c93a088d9cc5a47ff0,3,25),(0x1259bad0a42ff3a3fa48,3,26),(0x14f634208b64b7497d0,3,38),(0x95160ec3951b40ac2380,3,47),(0x8974c7e0aa6ef16ae760,7,20),(0x188182d3a96ba4ffad80,7,22),(0x9785fb387ea6975b1964,7,50),(0x82f3e91de43a9e81ad40,7,53),(0x661fbebb13420208a28,10,24),(0x366b3b64256a1645c7c,10,38),(0x3af96633fcb9e3ba8c0,13,23),(0x126aca735a4ebc6bea48,13,24),(0x16db1ce6936c50907438,13,31),(0x2bf4b29f48c4ac199930,13,48),(0x8e6cd1fb3947384f5d4,13,50),(0xe5c8ecbdcb938e495e2,13,52),(0x27e81ee186825e8503f0,14,46),(0x40d9e99c39ff0b1eb88,15,32),(0x4591084feff2851d1c08,15,44),(0x4d3a77da08daa3b5d50,18,47),(0x25c755ba88a10d2225c,20,54),(0x2f4619f27da7a7cefa6,21,52),(0x3a6894e32067cf9d248,22,35),(0xa3f43a50e66532762fe,22,52),(0xa9effee5d583238318,22,55),(0xc140e9a9143223369d0,23,23),(0x455baee8f98811a6ea2,23,52),(0x6f8a42293580671bb6c,24,39),(0xabfc4d2f4d09c1b1ed0,24,53),(0x70661697f8597299e514,24,55),(0xa593c2152b57a0046e4,25,48),(0x18fc9f8df2853daca09c,25,53),(0x1da8215d919c3a269c04,26,55),(0x7b6e6130fc027214b8,28,28),(0x1ee98cde53019f2c31c,28,38),(0xb0a607ca26201e09050,31,31),(0x10420beca4ff1c88fc60,31,36),(0x14bde13ffa6e83b5c9c8,31,50),(0x10454562bfd05a599e70,31,53),(0xab6bd12a7ca73c1e258,32,36),(0x708a4e29aa7367debb4,32,54),(0x1fafb90490ff95d4384,32,55),(0x27815d1d221ceb69c06a,33,52),(0xc5d8ed8a7ba8cc5610,34,38),(0x9c5dc260a547e52391b0,35,37),(0x2fafb471b00e985984c,35,38),(0x2bab1863216a7d3380,35,39),(0x5725d557347d8ff648bc,35,49),(0xd8a5fa885735a10d7a84,35,55),(0x85f40e1340b7126278c,36,43),(0x1c5edd22dfc44288fae8,36,48),(0x31f8bcec302e2ed74e56,37,40),(0xe83743182cb61ae12,38,39),(0x147c9929cdfe72cbdd0,38,46),(0x5238649f8df4f32053a,38,48),(0x36e2e38fde9249356a,38,49),(0xe82069b7448bde1102,38,50),(0x3b494e559367043116,39,43),(0x1055c59a6cd80308f24c,39,46),(0x5109b9d454a12874237,39,52),(0x1da93adce3858a52982,39,54),(0x2e8e13a7f53fb75f5f8c,40,55),(0x1bf635e098215e64222,43,48),(0x27d8f58247be92eaa8b,43,52),(0x32521c0346b91277852,43,53),(0x31c3e0bb183398a88f2,43,54),(0x206609a55bf5edf3060,43,55),(0xadba3b756af0fecee46,44,44),(0x70de478d43b726a36ec6,44,52),(0x22a9f527c637c9f39656,44,54),(0x728dfe56e0e3769c187e,45,48),(0x22992778e9e338905d1a,46,54),(0x1014f87ac3dbec79aa99a,46,55),(0x15ac82d74915c34c07c8,48,48),(0xe4e5c4c912cba19684a2,48,52),(0x2ad66ec668fbfeb50a9c,48,54),(0x64f14d8e725182bcb56,49,54),(0x459586e4fa46cdafccb0,52,52),(0x5e7256525592a0d55e6,53,53)]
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
theorem conclusion : AffineWireTree.Solves t779 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N779

namespace W113Vega13.C04.N780
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t780
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t780.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xabbe2a85d0fbf50a8581008,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x23e3eced2d363a9ef3be32c,0x1000100121100,[.raw 2 0x1fdf75f 14 0x12c0201370136012e020a02070a]⟩,⟨2,0x349a56a2b3269a85feff3d2,0x1000110121100,[.raw 2 0x1fd775f 14 0x12c02070401370136012e020a08]⟩,⟨2,0x738cb5806852a5ac28c847c,0x1110012000111,[.raw 2 0x15f7fd5 21 0x534052f052e0a24021f020f040e020d0f11013702]⟩,⟨2,0xa59da539eb4f71244d29280,0x1001102110000,[.raw 2 0x1f5f5ff 17 0x1370130012d01250209012e0207020306]⟩,⟨2,0x2a7601a1b3945677580f95e,0x1001102111000,[.raw 2 0x1f5f57f 17 0x1370130012c01250203020b012e020704]⟩,⟨2,0x6021dc134a8f1b843f26d5c,0x1110010200111,[.raw 2 0x15f7fd5 31 0x233623340a32192f462e012a01290a2546220a1f0a16180f2800691b013702]⟩,⟨2,0xed9e5cd918ee9effc8717ce,0x111001020011,[.raw 2 0x357dff5 14 0x1370136012e020a08012c020704]⟩,⟨2,0x29a1d89c1ec67351622413e,0x1000200111100,[.raw 2 0x1fff55f 6 0x12c02013302]⟩,⟨2,0x11442d9e23f41a6276e30fe,0x111011000211,[.raw 2 0x3575ff5 10 0x12e0209020706012c02]⟩,⟨2,0x4e620391a798e09c2c199e,0x1021110111000,[.raw 2 0x1f5757f 8 0x135020304012e02]⟩,⟨2,0x4bfbb18bc7020d44a95a958,0x1001010101120,[.raw 2 0x1f7775f 16 0x13402090401370136012e0224020a0a]⟩,⟨2,0x37ce36a816bb4db267b8ec0,0x1110010200110,[.raw 2 0x15f7fd7 8 0x132020b04012802]⟩,⟨2,0xd18f23aa163d1f885d8345a,0x1102111000,[.raw 2 0x3f5f57f 21 0x137020534052f052e0a24021f020f040e020d0f11]⟩,⟨2,0x47eaf050a2797ceae005a96,0x1100010201110,[.raw 2 0x17f7f57 12 0x134020b040135012e012806]⟩,⟨2,0x2694176661127a8cba2784,0x11101210001,[.raw 2 0x3d5ddfd 12 0x135012e0128060134020b04]⟩,⟨2,0x86bf1e760b73a5062ff8ba4,0x1000010201110,[.raw 2 0x1ff7f57 34 0x134027d367d3502c52f7d2e7d2d032b0d2901fa22642002b61c01b41b1e0f088119]⟩,⟨2,0xc09b54b239fa12fcaf3d3a,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1320200040137020b04]⟩,⟨2,0xf8fb261a49fd52202b69f9a,0x101001010021,[.raw 2 0x377ddfd 25 0x1370136012e06053405320a2402210217041402100a0a1411]⟩,⟨2,0x14c6e881cf58076f04bc3f12,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xa4e694967520f42d57d9bc8,0x1000010101120,[.raw 2 0x1ff775f 24 0x134020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x10df5863090d8cf59915986,0x1010010100120,[.raw 2 0x1df77df 29 0x1320202c53702c5360b2b01271421781f6e1d0a16781203f40304d815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t780.length) := [(0x5bfc43715c4234a0a6aaccc,7,39),(0x5a83f0ce67dd0f19210883c,13,13),(0x14249f7419242306501044d0,13,14),(0x11063a2fc1e02981fb6af54e,13,46),(0xdf0c71e87049e4322b55310,13,47),(0x119bb2bffce0bd8e8fd8b8c2,13,48),(0x40c9deb6a2f690c261fabca,14,50),(0x1d6ce0bc6836e60f26e536c,14,54),(0xfdc9abec1f73a7088ab642c,15,15),(0xa0fbe29fc507d6f83284498,15,18),(0x3cdde8a622c61bc15a6f1d4,15,32),(0x3e401dfb2b4bc13112adeae,15,52),(0x1a3b86b2d6f1bdc77e3717c4,15,54),(0x151f3474dbff0fbd95269c86,16,54),(0xee169dc57293c18900d0c82,17,45),(0x1e189423c6c986c901d5ba72,17,52),(0x36c94016f4f64db3c234868,18,18),(0x1367c4210d2c6a73e2044188,18,52),(0x23084f3fe424d96ba6138b8,19,36),(0x4e0f550f28339b9d3b50dc0,20,35),(0x1695e23eec1dc6898fe6c268,20,52),(0x3b33d4820422e80ecd55fe0,21,54),(0x3b628f955b737eff2defd70,22,22),(0x56e96a6ff57c5d14f6c2a0c,22,37),(0xcd9bd0ae17edc520c606de8,22,50),(0x13f9e8ac469dd046e31b63c8,22,52),(0x1ef84d84a6e5dfedb5d10e4,24,24),(0x4061ac44f01f5e351cd208,24,38),(0x68da02f04e559c57c0cd30,24,43),(0xb1ceaf5cb3cdaa9f3010a1c,24,52),(0x5d7647e02ef02e7b59a1252,25,37),(0x17fc9b5d6a6c0fa36e1bf620,25,49),(0x21d3410894f79219e3ee520,25,53),(0x14c430f48d2e7c5f548d7022,25,54),(0xfc09454242ea6a59cec160e,26,37),(0x36ab87ed6629e3ceb7c9ea4,27,31),(0x132bce8c70dcaae77f446350,27,50),(0x2a9e7674b4c17dbdadee503a,27,53),(0x3cb0078df5e33480ce49604,28,28),(0x8be5e1e3d80c85bf682f0fc,28,53),(0x4ccb1b3b15551d2cc0b35be,29,37),(0xc7e1dab299e1d03e69f4c6a,29,55),(0x30567fa1a3fa4c9a4ea7140,30,49),(0x13a0fc476672a1591b3ddb78,31,31),(0x5557dca8f89f63b67b4d99b8,33,46),(0x2818a95289de2792798a3586,33,54),(0x299594381909d7b4da8e5f2,34,39),(0x62bb3e0f7a82167233b0e3ce,35,49),(0x3bd07d4c409e87cca411ece,36,41),(0x9527afd7b94c038d49c62e,36,43),(0x1131c826a4334d38d420ba,38,43),(0x36189c22775954136bce26,38,44),(0x41c34278f931b523390a30,38,45),(0x15c239792fecd8d58fc14ff,38,46),(0xcba4d3d08b6e5e2c799944,38,49),(0x165b6b2526a7321986e1e1e,38,52),(0x46c599bf8da6084016dc256,38,55),(0x21ae1392f772770e1b03e8,39,43),(0x7b24e031f19520aac0d227,39,45),(0x63d84636335382b4a700e6a,39,46),(0x2371cb92c128f31f4213844,39,50),(0xf3f83f488f178ad3c83b28,39,52),(0x1ba65150d9996463562ef23,39,55),(0x1e1ffef0a7d57c72e534902,41,46),(0x5892503fcc4bab31923f5b9,42,46),(0x1c70dab897002b6a330f34,42,54),(0x1020617bf5bc160facc34a1,43,45),(0x62d6cbfbe89c9b0681d4608,43,54),(0xa926386ad2dcbbc8c6b9f01,44,54),(0x146a4e1218a4eeeaad57bcdc,55,55)]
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
theorem conclusion : AffineWireTree.Solves t780 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N780

namespace W113Vega13.C04.N782
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t782
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t782.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3f2d7,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020137020b020706]⟩,⟨2,61599,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040137020b04]⟩,⟨2,39736,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x1912c,0x111011000211,[.raw 2 0x3575ff5 10 0x12e0209020706012c02]⟩,⟨2,30686,0x1001010101120,[.raw 2 0x1f7775f 12 0x13402090401370224020b06]⟩,⟨2,94882,0x111001020011,[.raw 2 0x357dff5 10 0x137020b04012c020704]⟩,⟨2,0x1e8ce,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1931012b01261907012e020704]⟩,⟨2,14405,0x1110010200110,[.raw 2 0x15f7fd7 8 0x132020b04012802]⟩,⟨2,19480,0x110011000211,[.raw 2 0x35f5ff5 13 0x12e0207041931012b01261907]⟩,⟨2,269,0x110011000112,[.raw 2 0x35f5fd7 8 0x12e020704013102]⟩,⟨2,74240,0x1000010101120,[.raw 2 0x1ff775f 24 0x134020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,74528,0x1000010201110,[.raw 2 0x1ff7f57 32 0x1340201af2f192e192d0429012601c8221e20281d5a1c461b1e0f3207039019]⟩,⟨2,59559,0x1010010200110,[.raw 2 0x1df7fd7 8 0x132020128020b04]⟩,⟨2,44007,0x1001100111002,[.raw 2 0x1f5f57f 8 0x13102012e020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t782.length) := [(23842,0,0),(47147,0,1),(47611,0,2),(47597,0,3),(47576,0,4),(47614,0,5),(47398,0,6),(47730,0,7),(47314,0,8),(47225,0,9),(47838,0,10),(47519,0,11),(47768,0,12),(24279,1,1),(47042,1,2),(47210,1,3),(47753,1,4),(47151,1,5),(46887,1,6),(47939,1,7),(48617,1,8),(46976,1,9),(47681,1,10),(46682,1,11),(46811,1,12),(23711,2,2),(47916,2,3),(47705,2,4),(47635,2,5),(47797,2,6),(47091,2,7),(46426,2,8),(47451,2,9),(48033,2,10),(48075,2,11),(48363,2,12),(0x1db36d,3,3),(47130,3,4),(47688,3,5),(47837,3,6),(0x35f968,3,7),(47406,3,8),(48032,3,9),(46842,3,10),(47704,3,11),(47402,3,12),(42763,3,13),(0xb3041,3,15),(0x295419,3,36),(0x9283c,3,37),(0x393518,3,47),(0x1d6509,3,52),(23567,4,4),(47513,4,5),(47528,4,6),(47738,4,7),(48100,4,8),(47984,4,9),(46762,4,10),(47218,4,11),(46846,4,12),(23806,5,5),(47706,5,6),(47246,5,7),(47011,5,8),(47596,5,9),(47544,5,10),(47850,5,11),(47866,5,12),(23933,6,6),(47022,6,7),(46886,6,8),(47627,6,9),(47518,6,10),(48071,6,11),(48054,6,12),(24037,7,7),(47987,7,8),(46970,7,9),(48122,7,10),(47036,7,11),(47220,7,12),(0x2cd31c,7,37),(0x3af425,7,49),(0x27ece,7,51),(23936,8,8),(46917,8,9),(48512,8,10),(46923,8,11),(47411,8,12),(23519,9,9),(48189,9,10),(48065,9,11),(48266,9,12),(23157,10,10),(46956,10,11),(46380,10,12),(0x36da7,10,46),(24050,11,11),(0x2fba80,11,12),(0x4e431,11,15),(0x24a6ed,11,36),(0x6bb1a,11,44),(0x9b469,11,45),(0x3971ba,11,49),(0x80f15,11,52),(0x2da24,11,54),(23655,12,12),(22318,12,24),(0x294daa,12,35),(0xe5e39,12,46),(0xec4e8,12,55),(47670,13,13),(55552,13,46),(13874,13,52),(92787,14,35),(43725,14,40),(75718,14,47),(0x6f5e7,14,52),(0x62290,15,52),(0x4a1eb,16,46),(0x20d64,17,52),(0x30207,22,46),(0x1f3b9,22,52),(0x6549d,24,36),(0x4952d,24,37),(0x64490,24,45),(0xe1baf,24,49),(0x6a808,24,52),(0x5a70f,24,54),(0x7b5d4,26,52),(0x1f44c,31,31),(75602,31,34),(0x2cb89,31,54),(0x575e6,34,36),(0x30c55,34,48),(38556,34,51),(0x9efb5,34,54),(0x3d9b5a,35,36),(0x191661,35,37),(17075,35,39),(0x13eb86,35,49),(0xfd324,36,46),(0x3e3da,37,40),(0x1174b1,37,46),(0xa9d77,37,55),(6008,38,44),(4658,38,45),(7724,38,49),(4811,38,52),(0x9364e,40,49),(12196,43,54),(0x3cf57,46,46),(0x653b9,46,47),(0x7ef4d,46,48),(0x12227d,46,49),(0xa5974,46,52),(0x5b457,46,54),(0x22f19,48,55),(0x141ecf,49,55),(0x55f83,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1022,![7,-2,20,-15,-23,5,7,7,20,24,-40,-7,-26]),(712,![40,-24,8,-6,-9,4,-8,33,-7,-9,16,-7,1]),(892,![2,-40,25,14,-9,16,24,-25,-36,16,-14,31,26]),(2225,![7,21,-27,-11,-4,-2,6,16,-31,40,-2,-7,12])]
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
theorem conclusion : AffineWireTree.Solves t782 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N782

namespace W113Vega13.C04.N783
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t783
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t783.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1ce2b,0x1000200111100,[.raw 2 0x1fff55f 6 0x12c02013302]⟩,⟨2,0x28a83,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,37704,0x2100110101100,[.raw 2 0x37d775f 8 0x137020130020a04]⟩,⟨2,83317,0x2110110101100,[.raw 2 0x35d775f 8 0x137020a04013002]⟩,⟨2,4198,0x111011000211,[.raw 2 0x3575ff5 10 0x12e0209020706012c02]⟩,⟨2,0x1c0e7,0x1000010101120,[.raw 2 0x1ff775f 24 0x134020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,89682,0x1000010201110,[.raw 2 0x1ff7f57 32 0x1340201af2f192e192d0429012601c8221e20281d5a1c461b1e0f3207039019]⟩,⟨2,59852,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x130020137020a04]⟩,⟨2,51692,0x1001002010011,[.raw 2 0x1f7fdf5 10 0x130020136020b020706]⟩,⟨2,57571,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1931012b01261907012e020704]⟩,⟨2,3204,0x1110010200110,[.raw 2 0x15f7fd7 8 0x132020b04012802]⟩,⟨2,21580,0x110011000211,[.raw 2 0x35f5ff5 13 0x12e0207041931012b01261907]⟩,⟨2,87214,0x110011000112,[.raw 2 0x35f5fd7 8 0x12e020704013102]⟩,⟨2,24918,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,79304,0x111101010021,[.raw 2 0x355ddfd 24 0x329012702261e21661d0a1b141a0a160a12029813013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t783.length) := [(5873,0,0),(10354,0,1),(10771,0,2),(11027,0,3),(10938,0,4),(11685,0,5),(11036,0,6),(11776,0,7),(10757,0,8),(10422,0,9),(11593,0,10),(10481,0,11),(10650,0,12),(5637,1,1),(10743,1,2),(10166,1,3),(10684,1,4),(10963,1,5),(11006,1,6),(10794,1,7),(12251,1,8),(10706,1,9),(10429,1,10),(11223,1,11),(9994,1,12),(5593,2,2),(11093,2,3),(11013,2,4),(10754,2,5),(10793,2,6),(10715,2,7),(10448,2,8),(11351,2,9),(11332,2,10),(11262,2,11),(11513,2,12),(5427,3,3),(10992,3,4),(11299,3,5),(10758,3,6),(11136,3,7),(10751,3,8),(10888,3,9),(11782,3,10),(11238,3,11),(11126,3,12),(687,3,13),(0x32ce3,3,15),(0xb44ff,3,23),(0x33a0c3,3,35),(0x173a41,3,36),(0x9c5c6,3,37),(34404,3,38),(0x9dd29,3,47),(0x344ba9,3,50),(0x1ee68,3,52),(0xd6c82,3,53),(0x24645,3,54),(0x3508cb,3,55),(6150,4,4),(10532,4,5),(10512,4,6),(10286,4,7),(11038,4,8),(9776,4,9),(10479,4,10),(11545,4,11),(11830,4,12),(39261,4,55),(5666,5,5),(11263,5,6),(11615,5,7),(10407,5,8),(11250,5,9),(11236,5,10),(10144,5,11),(10602,5,12),(5581,6,6),(11298,6,7),(11260,6,8),(10983,6,9),(11011,6,10),(10663,6,11),(10337,6,12),(5943,7,7),(10539,7,8),(11248,7,9),(0xd7e31,7,10),(10033,7,11),(10286,7,12),(0xcd8a2,7,22),(0xe54d8,7,37),(0x40aaa,7,53),(0xea9ae,7,54),(0xbe3f3,7,55),(5977,8,8),(10587,8,9),(9248,8,10),(10552,8,11),(10151,8,12),(6242,9,9),(11783,9,10),(10841,9,11),(10692,9,12),(6147,10,10),(10594,10,11),(11777,10,12),(5823,11,11),(12113,11,12),(0x2f65e,11,49),(6249,12,12),(0x31c37,13,47),(0x1d218,13,49),(77684,13,54),(0x67847,14,34),(0x27c41,14,35),(92829,14,46),(0x4739b,14,52),(0x2b6b2,15,36),(88613,15,49),(58364,22,34),(0x749e3,22,46),(0x32959,22,52),(19312,24,29),(0x186f8,24,34),(0x3dc5e,24,37),(10015,24,39),(0x4ca81,24,49),(0x21963,24,51),(0x1deb8,24,52),(89428,24,53),(84382,24,54),(90606,29,31),(0x3c85e,29,54),(0x1d561,29,55),(0x24283,31,34),(0x5f702,32,36),(0x2d0bf,32,49),(0x26be6,32,55),(0xef90f,34,53),(0x1864dc,34,55),(0x21ff05,35,48),(0x16dba5,35,49),(0x1de56a,35,54),(0x1e89ac,35,55),(0x9a827,37,46),(3266,38,46),(5369,38,54),(29792,39,46),(0x1c7b0,40,55),(9350,43,54),(34706,43,55),(0x504d7,46,46),(0xde237,46,51),(0x7a700,46,54),(0x11e01b,46,55),(97262,47,47),(0x5862d,47,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(660,![32,-9,-12,4,23,10,2,12,-3,-40,1,-10,-1]),(80627,![1,1,-1,-1,-3,2,1,2,2,1,-1,-3,-4]),(618,![9,13,-12,-6,-26,15,14,22,16,10,-7,-27,-40]),(22317,![1,-2,1,1,-2,2,0,2,-3,2,4,-1,1]),(179,![15,-22,8,13,-15,16,1,20,-34,22,40,-9,10]),(90649,![2,4,0,3,0,-2,1,-1,-4,1,-3,-3,2]),(298,![19,40,-4,31,2,-23,12,-6,-36,14,-31,-28,18]),(0x3b89e,![2,-1,0,4,0,-2,1,-1,2,1,1,2,-2])]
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
theorem conclusion : AffineWireTree.Solves t783 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N783

namespace W113Vega13.C04.N789
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t789
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t789.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x694fc37d8efaa8d55e,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1931012b01261907012e020704]⟩,⟨2,0x54de1d1b260695d69c,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813012e02]⟩,⟨2,0x1030cbf8d4c83b6d58,0x2010110101100,[.raw 2 0x3dd775f 8 0x136020130020b04]⟩,⟨2,0x45770ef578c8fe6f74,0x2110100101100,[.raw 2 0x35df75f 12 0x1380136012e060130020704]⟩,⟨2,0x27729cc7805935b2f6,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x504559426627f4b7d4,0x100100121100,[.raw 2 0x37df75f 12 0x139020b040130020a020706]⟩,⟨2,0x450905249fa9c630c0,0x100100111200,[.raw 2 0x37df57f 25 0x139020b0405370a340a320a30041f02180216020e0a070f13]⟩,⟨2,0x2dd8d1d2925305c718,0x100110121100,[.raw 2 0x37d775f 12 0x139020b0207060130020a04]⟩,⟨2,0x255502bdd537f053b2,0x101101210001,[.raw 2 0x375ddfd 14 0x1390133012f020b080132020304]⟩,⟨2,0xd86d02281f4217e37a,0x100121100,[.raw 2 0x3fdf75f 27 0x13902012a0329012703261e210a1f1e1a0a160a1201880d02d415]⟩,⟨2,0x6260f29fcd6c041e8c,0x100111200,[.raw 2 0x3fdf57f 26 0x13902042a012703261e210a1f1e1a0a160a126a0e1e0d02d415]⟩,⟨2,0x5f54b001916af381e6,0x110100101120,[.raw 2 0x35df75f 27 0x19391938193619351933322e012b0127642232034b150130020704]⟩,⟨2,0x822d7f065c8759d576,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x1390130012506012e0207020306]⟩,⟨2,0x4f815c19f6a5d7e5c8,0x1001100111002,[.raw 2 0x1f5f57f 8 0x13102012e020704]⟩,⟨2,0x5c5fe8c7d6d51306f6,0x1001102111000,[.raw 2 0x1f5f57f 29 0xf3905380f37143505310f30052f0f250218061702142d17012e020704]⟩,⟨2,0x1ad767bee2476831f0,0x1001112110000,[.raw 2 0x1f575ff 14 0x13901300125020708012e020304]⟩,⟨2,0x3c919014422ce0409e,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x3019179ba9d67a9278,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x130020136020b04]⟩,⟨2,0x1007a0f19cdcad4618,0x1010210101100,[.raw 2 0x1df775f 12 0x13602013901330130020b08]⟩,⟨2,0xcf9baa24b8d5a3d00e,0x1101001010021,[.raw 2 0x177ddfd 14 0x130020b04013901330132020308]⟩,⟨2,0xa25e5c2035185a9c4,0x101201010011,[.raw 2 0x377ddf5 12 0x13901330130020b08013602]⟩,⟨2,0x42aaaef7673725670e,0x101101010021,[.raw 2 0x375ddfd 14 0x13901330130020b080132020304]⟩,⟨2,0xa3bb9404971e402782,0x110110200110,[.raw 2 0x35d7fd7 14 0x13901330132020b08012f020304]⟩,⟨2,0x11cb5be8df274f6498,0x1010010200110,[.raw 2 0x1df7fd7 8 0x132020128020b04]⟩,⟨2,0x41d15c36eb455b21ba,0x1110010200110,[.raw 2 0x15f7fd7 8 0x132020b04012802]⟩,⟨2,0x2ec60eb107b143e6e0,0x1020010100110,[.raw 2 0x1ff77d7 8 0x132020134020304]⟩,⟨2,0x4f77d33cca53bf2fec,0x1020010101110,[.raw 2 0x1ff7757 8 0x132020304013402]⟩,⟨2,0x61f2972eaa1971f5c,0x1000010121110,[.raw 2 0x1ff7757 16 0x13901320130020b020702030c013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t789.length) := [(0x42c1902fd61de4873ec,3,15),(0x5c4835792b08c52a74,13,13),(0x4ab242006bf9400a2,13,49),(0x6e7650829e1381e5c,13,56),(0x44082addb12ad26fc4,14,35),(0x1a4bc68ad791a1320c,14,46),(0x5258012b943004566e,14,55),(0x1e2fa8546abd27ae62a,15,56),(0x4cb30eb87cd0c6cd70,16,34),(0xeee688fe4b0857ed32,16,50),(0xbe8489f4e760376f0e,16,54),(0x1896fd39bab2333d604,18,57),(0xb2f210100b5ee9f730,21,51),(0x1d3e4b386902917f08,22,22),(0x64cf8d20cb24e0452c,22,24),(0x1a3bb186e122a1ba8e6,22,54),(0x52b18d09f181342066,22,55),(0xc1cd0a5c2583749d6c,23,23),(0x1b6087efd07cd7f4700,23,35),(0x278c415fe5ce9c49304,23,57),(0x5aafce8faf11ef48a6c,24,35),(0x118a37d59362f819284,24,55),(0x203176ff0e1da15111e,24,57),(0xac23c554f79cae8156,25,48),(0x1174e082c27447c8e6c,25,49),(0x14165b559c15c06d9dc,25,55),(0x1ea790d3ff16f9ca3c,26,56),(0xdd5e79fb369adbe52,27,55),(0x7c0b3ac65051839b84,28,49),(0xdfd14db4f5d62f9736,28,51),(0x60d7f7399c4494a4d6,28,52),(0x7250116e0f9bd9c73a,28,54),(0x1557006c858f59f6120,30,51),(0x81cbd6d5bde24ff00c,30,54),(0xcb47e673298cd56c70,31,31),(0xe04eebef3a6d61db24,31,35),(0x532d5ee040bd4c56fb8,31,46),(0x1c5e555fc7fab5c4598,31,57),(0x2b1e0843f7c515b2f36,32,57),(0x3cec98c83d93b1bbd34,33,56),(0x3a291a68b26f9f9860a,33,57),(0x341013f801025568ca,34,39),(0x425df216b4528be482,34,42),(0x307d7d89dcdb0f62ea,34,43),(0x42a5d6423ca708b1fd4,34,44),(0x1af1730b63fd3b983ba,34,45),(0x223b9c05cc8acb8a26,35,42),(0x8018f9656992792b7d8,35,48),(0x3412563b831dc7790be,35,49),(0x31dff6086b19aee5d9,38,51),(0x2ce98c635fc9dbf42e,38,57),(0xcbc2c6ff87bc872bb,39,46),(0x22f7a2cd2ec0548ba6,39,50),(0x185ba86e1b599458bb,39,51),(0xb51c402fd34d8e14,39,57),(0x2dcdcf2902ce9d1ad6,42,46),(0x9858d21024a3c73151,42,57),(0xd17b9827deff2a035,43,56),(0x2a2fad8323953134fd4,44,56),(0x154a27e698b4bcf29c8,50,56),(0x13bd3ebc0cf3d72c887,52,52),(0x543f3a224be02ce58b,53,53),(0x3bacd782b289ea5e4c,53,54),(0x24e8049f20c2ff3af5f,55,55)]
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
theorem conclusion : AffineWireTree.Solves t789 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N789

namespace W113Vega13.C04.N791
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t791
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t791.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1d4ea725c4a1ef3d604,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c02013a01340132020708]⟩,⟨2,0xa5dbc9061e0828da3e,0x1000110121100,[.raw 2 0x1fd775f 12 0x12c020704013a0134013206]⟩,⟨2,0x1617d3e658cdcd060a0,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x18d95c6469e10e747d2,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x130020136020b04]⟩,⟨2,0x2054e2f977a3775a586,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020b04013602]⟩,⟨2,0x3aeb90c3fb30bd03fa,0x110002000111,[.raw 2 0x35fffd5 19 0x12e0205370a3505250219041804170a07140f]⟩,⟨2,0x1f3966ebe1ae65ae3d0,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x741384142b795830ac,0x2111011000011,[.raw 2 0x3575ff5 6 0x13902012c02]⟩,⟨2,0x4e5a59c0679a8170bc,0x2110110101100,[.raw 2 0x35d775f 8 0x136020b04013002]⟩,⟨2,0x29d6cb1b0f25fd2392,0x110011000112,[.raw 2 0x35f5fd7 8 0x12e020704013102]⟩,⟨2,0x8def19ad67c064e4ae,0x121001010011,[.raw 2 0x377ddf5 10 0x13a0134013206013602]⟩,⟨2,0xf25fbf94c4af4bf75c,0x1001100111002,[.raw 2 0x1f5f57f 8 0x13102012e020704]⟩,⟨2,0x2d596e82830ad8d9f2,0x1001112111000,[.raw 2 0x1f5757f 19 0x5370a3505250219041804170a07140f012e02]⟩,⟨2,0x187f84cd717eb87dd4,0x101101211001,[.raw 2 0x375dd7d 8 0x128020b04013202]⟩,⟨2,0x1a04687ad02d62f57e6,0x1110010200110,[.raw 2 0x15f7fd7 8 0x132020b04012802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t791.length) := [(0x259d4a19c956ba2677c,7,22),(0x2ac69348f4505c100edc,7,48),(0x1370237d4a47819962e,7,49),(0x4026bb140616af6f14c,13,35),(0x73a77f1d058f45e9534,13,46),(0x99e1b6b3a628ae87a6,13,54),(0x36a38cdb639e3544bdc,13,58),(0xa7a700d99cec1b558c,14,46),(0x34fddf690760ca8eeec,14,58),(0x53ee4b39bc33eb74c4,15,15),(0x1d27498f7ea533057c,15,35),(0x120fc7e31d6af99dadc,15,46),(0x1601d5bae56e9ed6980,15,54),(0x4625c2c01e8feef60d2,15,56),(0x2a47d3b5599d1b34410,16,34),(0x32aa2c5d26f38b926d8,16,46),(0x5ae6eb7cecd01b97e50,16,58),(0x50e9dc942f4af6fd4a0,18,35),(0x719178a537d6d11f134,18,46),(0x8c5d2f6fc1bde59eafa,18,58),(0x1cdaf282eed0bb79c38,20,34),(0x5286e4de5ef7d4e9c24,22,54),(0xe330f7858f2d17ed5c,22,57),(0x30a266d8f0ec5f05b82,23,58),(0x5fb097fdec577657e58,24,34),(0x45aa937f4c57a58407a,24,54),(0xab819ff240654a46fa,24,56),(0x11992d6bca7337960d8,25,55),(0x5441cffbc2d954c8e9a,26,54),(0x17068124232b72ec12a,26,56),(0x195034e00bdac3d10d8,27,36),(0x7a70d0c4e73ba09314,28,53),(0xfbe9320d8d98c97c64,29,55),(0x8e5b4bec277e58abd4,30,36),(0x80322838726396367d4,31,34),(0x443ff942c183f6ab238,31,36),(0x1a522946cfc67e5f6c,31,43),(0x36d76ef991b44cce30c,31,46),(0x2da6da4c59f125c973c,31,50),(0x36cefb7eb68a5f59694,33,34),(0xd16d63dac08a5902,34,39),(0xa874ccfc91fbf81204,34,41),(0x91e02a35a90d42642c,34,42),(0x146748e61ad1ffaf5e4,34,43),(0xa313d46560e7c66aea,35,53),(0xa3cca2325c00de09f80,35,54),(0x59c4ebd6b1c2caf6052,35,56),(0x35e0ed91179dad179ce,36,40),(0xed6e2a1bb96171406,36,42),(0x3e8b6155d9a283922,36,43),(0x8c735762c696ce4638,36,55),(0x58e030c99d20066cb,39,58),(0x503069d9079c5b4ad9f,40,40),(0x4e4460949d6e847dc72,40,51),(0x3bb79cb5416bc38ef75,40,55),(0x34727d00d6dc27b22,43,43),(0x34c4f60a587fde1d32,43,46),(0xfc6c7ef37dec3cdc0,43,51),(0xffc06ea9fd90dd6e42,43,55),(0x292d7654a5f7dbcd29,43,56),(0x1409a9cdab8fa672620,44,56),(0x13d6a3537411efb4f54,45,46),(0x19ff63da46f4af536f0,45,56),(0x1da48a0186c670fb6c0,45,58),(0x917a533e6301257faef,46,46),(0x840d55e947b2caedef5,47,47),(0x1798b6f2a9d965d1668,47,49),(0x7815201a11d9caabe9b,48,55),(0x3801ef2ee067b71a624,48,58),(0x85f17dd4799ffe497e6,50,56),(0x1b086564e7bba2d73d71,50,57),(0xb41ae5867a599b40362,51,51),(0x49e8e19d3653ddfad98,51,53),(0x95f2741e289d4b241e5,51,55),(0x659f8596b462be1b7,52,53),(0xa39d7602e66c15899,53,55),(0xc30a8d153ba41ea4fc9,57,58)]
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
theorem conclusion : AffineWireTree.Solves t791 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N791

namespace W113Vega13.C04.N793
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t793
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t793.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,98629,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,58502,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1931012b01261907012e020704]⟩,⟨2,31904,0x2110110101100,[.raw 2 0x35d775f 8 0x136020b04013002]⟩,⟨2,0x1a30f,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013902]⟩,⟨2,35052,0x1000200111100,[.raw 2 0x1fff55f 6 0x12c02013302]⟩,⟨2,0x20c0c,0x110102001110,[.raw 2 0x35dff57 13 0x193b012b01271907012f020704]⟩,⟨2,19186,0x110011000211,[.raw 2 0x35f5ff5 13 0x12e0207041931012b01261907]⟩,⟨2,86991,0x120101011001,[.raw 2 0x37ddd7d 8 0x13b020132020904]⟩,⟨2,33364,0x1001110111002,[.raw 2 0x1f5757f 8 0x131020704012e02]⟩,⟨2,76893,0x1001102111000,[.raw 2 0x1f5f57f 27 0xa3a0a380f370f3505300528021d0219021804171e15012e020704]⟩,⟨2,25300,0x1001112111000,[.raw 2 0x1f5757f 19 0x5370a3505250219041804170a07140f012e02]⟩,⟨2,53094,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x130020136020b04]⟩,⟨2,0x19b93,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020b04013602]⟩,⟨2,13240,0x1001001020011,[.raw 2 0x1f7dff5 15 0x13002193b012b012632223207190b]⟩,⟨2,10196,0x1001001010021,[.raw 2 0x1f7ddfd 15 0x13002193b012b012732223207190b]⟩,⟨2,77120,0x1001010120110,[.raw 2 0x1f777d7 23 0xd2b0129072602ac220a1a3c193c183c0d02c511013b02]⟩,⟨2,3916,0x110110101120,[.raw 2 0x35d775f 15 0x193b012b012732223207190b013002]⟩,⟨2,29815,0x1020010101110,[.raw 2 0x1ff7757 8 0x132020304013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t793.length) := [(25146,0,0),(50032,0,1),(50303,0,2),(50473,0,3),(50568,0,4),(50424,0,5),(50383,0,6),(50407,0,7),(50590,0,8),(50233,0,9),(50453,0,10),(50005,0,11),(50236,0,12),(24874,1,1),(50493,1,2),(50579,1,3),(49702,1,4),(50600,1,5),(50281,1,6),(50377,1,7),(50702,1,8),(50931,1,9),(51081,1,10),(50139,1,11),(50184,1,12),(25225,2,2),(50596,2,3),(50085,2,4),(50414,2,5),(50321,2,6),(50318,2,7),(50420,2,8),(50351,2,9),(50246,2,10),(50922,2,11),(50235,2,12),(25471,3,3),(50409,3,4),(50240,3,5),(50439,3,6),(50328,3,7),(50672,3,8),(49473,3,9),(50160,3,10),(51094,3,11),(49741,3,12),(0xb7838,3,24),(0x278aca,3,50),(0x11d815,3,54),(0x5c9f8,3,56),(0xd705e,3,58),(25688,4,4),(50223,4,5),(50388,4,6),(50333,4,7),(50521,4,8),(49728,4,9),(50539,4,10),(49281,4,11),(50238,4,12),(25114,5,5),(50260,5,6),(50332,5,7),(50080,5,8),(50449,5,9),(50283,5,10),(50448,5,11),(50587,5,12),(25147,6,6),(50378,6,7),(50264,6,8),(50355,6,9),(50494,6,10),(50210,6,11),(50486,6,12),(25162,7,7),(50310,7,8),(50355,7,9),(50348,7,10),(50420,7,11),(50360,7,12),(0x54981,7,13),(0x2f427,7,29),(0x2fe6cd,7,34),(0x116c30,7,48),(0xf615c,7,56),(0xa8ddb,7,57),(25112,8,8),(49771,8,9),(50125,8,10),(50892,8,11),(50339,8,12),(25749,9,9),(50004,9,10),(50518,9,11),(50916,9,12),(24780,10,10),(51008,10,11),(50421,10,12),(25519,11,11),(49787,11,12),(3113,11,43),(0xaf52a,11,50),(25178,12,12),(0x49be3,13,55),(0x32542,13,56),(33572,15,56),(0x5d8b7,18,35),(0x35363,23,35),(0x160ee1,24,34),(0x13298b,24,36),(21425,24,39),(78279,24,51),(0x79f12,24,55),(0x5148e,24,56),(0x41f86,24,59),(30436,25,52),(0x1c649,26,56),(11725,31,43),(0x403b9,31,59),(0x212e4d,34,34),(48946,34,38),(47581,34,39),(0x27910,34,43),(0x12e7b3,34,54),(0x68938,34,55),(0xe6aec,34,58),(0x203272,34,59),(0x379c48,35,36),(0xf7d60,35,47),(50731,35,48),(0x1dfefd,35,49),(0xd5978,35,51),(0x8f7fd,35,55),(0x2864f6,35,56),(0x38d7b7,35,57),(54656,36,43),(0x12b6c2,36,52),(25291,39,59),(0x595fd,40,52),(0x3828e,40,59),(149,43,46),(70111,43,55),(49227,43,56),(30590,43,57),(1482,43,58),(13657,43,59),(0xb18ce,46,46),(0x2ddf3,46,50),(0x4d2ed,46,53),(0x12f023,48,56),(34954,49,53),(0x3e81d,50,56),(0x41e36,51,59),(0x71697,53,55),(0x5e294,55,59),(0x7cd41,56,56),(0x34630c,56,59),(94489,58,59),(0xd45b0,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1073,![12,-2,6,25,0,-26,-27,-1,-26,-2,24,1,40]),(504,![9,37,-6,-11,15,-7,2,-2,-20,-15,-40,26,14]),(2074,![10,-14,-21,-17,39,-2,5,-1,-6,-10,-3,-40,11]),(2269,![5,-5,5,28,17,-7,-1,-2,14,-40,2,8,-19])]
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
theorem conclusion : AffineWireTree.Solves t793 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N793

namespace W113Vega13.C04.N794
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t794
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t794.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,71187,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,54544,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013902]⟩,⟨2,0x1903f,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x130020136020b04]⟩,⟨2,66610,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020b04013602]⟩,⟨2,67843,0x2110110101100,[.raw 2 0x35d775f 8 0x136020b04013002]⟩,⟨2,50968,0x2110100101100,[.raw 2 0x35df75f 12 0x1380136012e060130020704]⟩,⟨2,25951,0x110011000211,[.raw 2 0x35f5ff5 13 0x12e0207041931012b01261907]⟩,⟨2,34888,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1931012b01261907012e020704]⟩,⟨2,65331,0x110002000111,[.raw 2 0x35fffd5 19 0x12e0205370a3505250219041804170a07140f]⟩,⟨2,58144,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x19411,0x1001102111000,[.raw 2 0x1f5f57f 27 0xa3a0a380f370f3505300528021d0219021804171e15012e020704]⟩,⟨2,24739,0x1001112111000,[.raw 2 0x1f5757f 19 0x5370a3505250219041804170a07140f012e02]⟩,⟨2,28777,0x2111011000011,[.raw 2 0x3575ff5 6 0x13902012c02]⟩,⟨2,14983,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13b02013402240223020308]⟩,⟨2,31878,0x1001010100120,[.raw 2 0x1f777df 8 0x13b020135020004]⟩,⟨2,53588,0x1001010101120,[.raw 2 0x1f7775f 21 0x13b020304013501340130012e022402220207020f]⟩,⟨2,36291,0x121101010001,[.raw 2 0x375ddfd 8 0x134020132020304]⟩,⟨2,6393,0x1010010200110,[.raw 2 0x1df7fd7 8 0x132020128020b04]⟩,⟨2,96995,0x1002010100110,[.raw 2 0x1ff77d7 8 0x13b020134020304]⟩,⟨2,4984,0x1020010101110,[.raw 2 0x1ff7757 8 0x132020304013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t794.length) := [(2746,0,0),(5667,0,1),(5253,0,2),(5073,0,3),(5230,0,4),(4853,0,5),(5393,0,6),(5598,0,7),(5029,0,8),(5594,0,9),(5512,0,10),(4903,0,11),(5590,0,12),(0xa754e,0,53),(2565,1,1),(5688,1,2),(5478,1,3),(4979,1,4),(4998,1,5),(4974,1,6),(5517,1,7),(5746,1,8),(4533,1,9),(7103,1,10),(5104,1,11),(4553,1,12),(3068,2,2),(5431,2,3),(4311,2,4),(5842,2,5),(5217,2,6),(5166,2,7),(5965,2,8),(4521,2,9),(5867,2,10),(5466,2,11),(3671,2,12),(3501,3,3),(5141,3,4),(5684,3,5),(4980,3,6),(5840,3,7),(5467,3,8),(5766,3,9),(4859,3,10),(4428,3,11),(5459,3,12),(0x23311,3,13),(0x5c280,3,15),(0x631f79,3,36),(0x6b179,3,49),(0xf0205,3,54),(0x3411dc,3,56),(0xee04a,3,57),(0x189d12,3,58),(3031,4,4),(5509,4,5),(5960,4,6),(5194,4,7),(5000,4,8),(6480,4,9),(4306,4,10),(5213,4,11),(5912,4,12),(0x293ac,4,56),(2476,5,5),(4187,5,6),(4993,5,7),(5064,5,8),(5158,5,9),(5889,5,10),(5483,5,11),(6628,5,12),(2391,6,6),(5636,6,7),(4210,6,8),(5707,6,9),(6329,6,10),(5454,6,11),(7179,6,12),(3306,7,7),(4769,7,8),(5628,7,9),(5464,7,10),(5197,7,11),(5619,7,12),(0x9d976,7,22),(0x37507,7,29),(0x4dda09,7,35),(0x9f2bf,7,46),(0x5679c,7,48),(0x5a66c,7,52),(0x767e7,7,55),(1813,8,8),(6266,8,9),(5439,8,10),(5221,8,11),(7094,8,12),(2353,9,9),(4956,9,10),(5349,9,11),(5602,9,12),(1259,10,10),(5595,10,11),(4308,10,12),(3069,11,11),(4973,11,12),(0x3e48b0,11,34),(0x37777,11,35),(1439,12,12),(6111,14,34),(0x6001f,24,34),(0x51d53,24,35),(0xbd904,24,36),(0x3439d,24,50),(63087,24,56),(37134,24,58),(0x420d7,31,34),(0x819f8,31,35),(1781,31,43),(0x4424e,31,46),(0x39468,31,53),(15137,34,43),(0x60735,34,44),(0x11b40c,34,46),(0x24d5d1,34,54),(0x761c2,34,55),(0xd885f,34,56),(0x148972,34,58),(0x1fd0eb,35,48),(0x254d53,35,49),(0xd1d37,35,52),(0x1d350e,35,55),(0x1572e9,35,56),(0x93257,35,57),(32349,36,43),(0x14a4e8,36,52),(28089,43,55),(21006,43,56),(17449,43,58),(92563,44,56),(0xa38a1,46,46),(38422,46,53),(0x7c341,46,57),(77054,46,59),(0x82e1e,48,55),(0x5259d,48,56),(0x1b67e,49,53),(0xd5afd,52,56),(0x4935a,53,55),(0x29531,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(523,![10,-5,9,11,11,-19,-20,-1,-15,-17,13,6,40]),(837,![23,14,0,8,14,2,5,-5,7,-24,-40,0,-2]),(940,![11,23,-1,3,-13,3,4,2,-40,32,-16,-13,12]),(125,![9,5,-12,-1,-1,21,30,0,26,-12,-35,2,-40]),(42511,![1,-3,-2,0,1,1,1,0,1,0,4,0,-2]),(153,![8,-28,-18,-1,13,6,5,0,8,2,40,-2,-20]),(826,![35,7,-40,0,25,-14,22,0,-20,32,-18,-39,21]),(51096,![3,0,-2,-1,-1,1,2,0,3,2,-1,-3,-4]),(697,![12,40,33,23,-40,-5,-16,14,-13,-11,6,-23,-8]),(38,![11,3,-11,-9,-1,-16,22,40,-21,10,12,10,4]),(1958,![5,9,9,-40,-10,-6,4,-15,1,-16,13,14,-17])]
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
theorem conclusion : AffineWireTree.Solves t794 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N794

namespace W113Vega13.C04.N796
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t796
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t796.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,22818,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c020138020b020906]⟩,⟨2,70725,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c02013901340132020708]⟩,⟨2,54287,0x1000110121100,[.raw 2 0x1fd775f 12 0x12c02070401390134013206]⟩,⟨2,45652,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1931012b012619070138020b04]⟩,⟨2,10381,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x130020136020b04]⟩,⟨2,0x3ec5f,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020b04013602]⟩,⟨2,4822,0x101101211001,[.raw 2 0x375dd7d 8 0x128020b04013202]⟩,⟨2,76784,0x110011000211,[.raw 2 0x35f5ff5 13 0x138020b041931012b01261907]⟩,⟨2,47631,0x2110110101100,[.raw 2 0x35d775f 8 0x136020b04013002]⟩,⟨2,33515,0x1020110101100,[.raw 2 0x1fd775f 10 0x1360201390134013206]⟩,⟨2,0x19b69,0x111011000211,[.raw 2 0x3575ff5 10 0x138020b020906012c02]⟩,⟨2,2215,0x1001110111002,[.raw 2 0x1f5757f 8 0x131020704012e02]⟩,⟨2,56058,0x1001112111000,[.raw 2 0x1f5757f 19 0x5370a3505250219041804170a07140f012e02]⟩,⟨2,48825,0x1001100111002,[.raw 2 0x1f5f57f 8 0x131020138020b04]⟩,⟨2,48194,0x1101102111000,[.raw 2 0x175f57f 27 0x323914371e351e2d2d250a230c1812120610020f020d5f17013802]⟩,⟨2,27094,0x1010010200110,[.raw 2 0x1df7fd7 8 0x132020128020b04]⟩,⟨2,72737,0x1110010200110,[.raw 2 0x15f7fd7 8 0x132020b04012802]⟩,⟨2,15819,0x1020010101110,[.raw 2 0x1ff7757 10 0x1390136013206013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t796.length) := [(15679,0,0),(30734,0,1),(30751,0,2),(31081,0,3),(30624,0,4),(30284,0,5),(30202,0,6),(31068,0,7),(30118,0,8),(30661,0,9),(30841,0,10),(30318,0,11),(31493,0,12),(15425,1,1),(30681,1,2),(30723,1,3),(30556,1,4),(30603,1,5),(30647,1,6),(31006,1,7),(30672,1,8),(30979,1,9),(30551,1,10),(30098,1,11),(30305,1,12),(15303,2,2),(30654,2,3),(30655,2,4),(30561,2,5),(30677,2,6),(30669,2,7),(30583,2,8),(30668,2,9),(30674,2,10),(30651,2,11),(30688,2,12),(15458,3,3),(30633,3,4),(30405,3,5),(30421,3,6),(0xf81a9,3,7),(30329,3,8),(30702,3,9),(30768,3,10),(30447,3,11),(31120,3,12),(2905,3,39),(0x29b644,3,50),(0x24ef8f,3,54),(15354,4,4),(30694,4,5),(30663,4,6),(30468,4,7),(30651,4,8),(30501,4,9),(30697,4,10),(30930,4,11),(30821,4,12),(15430,5,5),(30913,5,6),(30406,5,7),(30952,5,8),(30659,5,9),(30598,5,10),(30883,5,11),(30195,5,12),(15418,6,6),(30418,6,7),(30950,6,8),(30587,6,9),(30574,6,10),(30854,6,11),(30235,6,12),(15688,7,7),(30438,7,8),(31165,7,9),(30601,7,10),(29706,7,11),(30565,7,12),(0x370861,7,47),(0x100d51,7,48),(0x161fdf,7,49),(15540,8,8),(30741,8,9),(30509,8,10),(30752,8,11),(30005,8,12),(15568,9,9),(30550,9,10),(29848,9,11),(30160,9,12),(15341,10,10),(30771,10,11),(31036,10,12),(16043,11,11),(31215,11,12),(0x1f1c31,11,34),(0xac9d5,11,36),(6262,11,43),(0x72fe9,11,46),(0xd65a4,11,50),(0x38e0b4,11,56),(0x3b600e,11,57),(16074,12,12),(0x53a12,13,35),(0x43064,14,34),(0x4a89a,14,50),(0x226a4,14,57),(34207,16,34),(30712,18,55),(0xc5b07,18,57),(0x760f3,22,35),(0x20e23,23,55),(7150,23,57),(0x104a01,24,34),(0x651ca,24,36),(0x3929f,24,49),(0x8975a,24,54),(0x399e2,25,55),(34300,27,55),(0x22fdd,29,51),(52054,29,55),(0x125c8e,31,36),(0x5a91c,31,57),(0x936451,34,36),(79186,34,39),(5876,34,43),(0x60e1a,34,45),(0x6c94e,34,49),(0x159355,34,51),(0x73d2b,34,54),(0x26ee37,35,49),(0x2f245,36,45),(0x673c8,36,46),(0x104141,36,52),(0xd3ac8,36,57),(0xa343e,37,57),(5056,39,57),(0x8811b,40,52),(85457,40,55),(10280,43,46),(34737,43,55),(0xf660e,45,55),(0x33444,45,57),(0x195f0,46,46),(0x359a6,48,55),(81236,48,56),(0x31713,48,57),(0x66478,49,53),(0x33647,50,54),(0x2d9ed,51,51),(17416,51,53),(0xf7ee5,51,55),(0x1932a8,51,56),(6764,53,54),(0x1fcd1,54,54),(0x19650,55,55),(0x44af5,55,56),(0xb3f4d,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(962,![24,-6,2,14,3,-13,-13,2,-20,-11,9,9,40]),(67662,![0,4,-3,-2,-3,1,1,0,0,0,-1,0,3]),(3926,![15,15,1,9,-7,-9,-9,29,-8,21,-2,-40,-6]),(75841,![4,-2,-1,-4,-1,1,1,-3,0,2,1,-2,0])]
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
theorem conclusion : AffineWireTree.Solves t796 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N796

namespace W113Vega13.C04.N800
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t800
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t800.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x57108931c02cc1416d44,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13a02012802]⟩,⟨2,0x1554225f39670d18052c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x3c4f793afc48441fd344,0x2100110101100,[.raw 2 0x37d775f 8 0x13c020130020a04]⟩,⟨2,0x25e3e6961b66d5a6ed24,0x1100210101100,[.raw 2 0x17f775f 19 0x13c020a3805350531052f061d021802140f0f]⟩,⟨2,0x61fe5b7c246061a3749c,0x1000010101112,[.raw 2 0x1ff7757 14 0x13c01380130022202030a013402]⟩,⟨2,0x584faa0f2e356686738,0x1020010101110,[.raw 2 0x1ff7757 8 0x132020304013402]⟩,⟨2,0xc445e19ebcc95a3c1c,0x1000010100112,[.raw 2 0x1ff77d7 14 0x13c013801300222080134020304]⟩,⟨2,0x24b0faf99b1fbb5cec94,0x1010010200110,[.raw 2 0x1df7fd7 8 0x132020128020b04]⟩,⟨2,0x1e7efdeae338ce58e038,0x110110201110,[.raw 2 0x35d7f57 21 0x193c193819351933012b0126642232033211012f02]⟩,⟨2,0x22163c250f445a76da58,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x7764728b27b6e771c664,0x1000200111100,[.raw 2 0x1fff55f 6 0x12c02013302]⟩,⟨2,0x1f3b48b76e2ec18ff1d4,0x110112001110,[.raw 2 0x35d7f57 19 0x193c193819351933012b01263203320f012f02]⟩,⟨2,0xa5c2a3baa74039383dc,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1931012b01261907012e020704]⟩,⟨2,0x857351e0916643427f50,0x2001001010011,[.raw 2 0x3f7ddf5 24 0x130027d3c7d3a7d361935032702263222281c140f02c513]⟩,⟨2,0x1a770caab7ff1fb55968,0x2001001011011,[.raw 2 0x3f7dd75 12 0x130020304013c0134013206]⟩,⟨2,0xb15d790fdf79062c58c,0x1001002010011,[.raw 2 0x1f7fdf5 18 0x13002013c0138013701350134022202070e]⟩,⟨2,0x98a61150f154960be00,0x1001012010011,[.raw 2 0x1f77df5 18 0x130020704013c013801370135013402220c]⟩,⟨2,0x2ddcb23b5bd05b813efc,0x111101011002,[.raw 2 0x355dd7f 14 0x134020304013c01380130022208]⟩,⟨2,0x21a050be115e5b127708,0x121101011001,[.raw 2 0x375dd7d 8 0x134020304013202]⟩,⟨2,0xd07f471aa99577ab064,0x110112101100,[.raw 2 0x35d775f 18 0x13c0138013701350134022202070e013002]⟩,⟨2,0x3c22940734a81c4444c,0x110111001120,[.raw 2 0x35d5f5f 21 0x193c193819351933012b01263203320f0130022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t800.length) := [(0x8c45f064be9eef743398,3,14),(0x47f51082f1be1bdf8ec8,3,38),(0x23cbd4ef5a98bafa60e8,3,39),(0x24a5e34591f7bc7aac18,13,24),(0x170b35a776cb67e2ceb4,13,46),(0x4cf4fe33c652e7d1869c,13,55),(0x5423744d40750c76ddb0,13,60),(0x647c1a2c3476b226b68,15,35),(0x137bf5e1b079d14d6a964,15,59),(0xfe4bc43f3ff7843f1cb8,15,60),(0x50482076182b928b1cf8,16,55),(0x2fda331eb6979e7b678,18,43),(0x1870f578cba066fc0b0c4,18,60),(0x119d6cae87442e856abc8,20,34),(0x4d294b3e4600cadac080,20,56),(0x3cd8a42f672ced49a7e0,22,35),(0xcbc91b0fa44354827d40,22,56),(0x1146598a46fa1999213ac,22,60),(0xf0a90dc68867ad9d9ae8,23,35),(0x500754792eeb77db4348,24,24),(0x439d6ed922677fe28da8,24,25),(0xac7b1c3789ee6707784,24,39),(0x4c7298ae3ec24c97ccfc,24,50),(0x26535d45475bbaa74bc,24,53),(0x674ddf2b3bcfa35f7058,25,48),(0x6f894637e8df2765f8a4,25,55),(0x19ddddc007ba26d9f0ef4,25,56),(0x15b1b231fdfe8ffb80088,26,35),(0xbe3cd3675f36607f7098,26,59),(0x2e39103befab527c2d10,27,51),(0x6c77e3e6ae69638cca24,28,60),(0x5fa7c18d4b09e37d37a,29,43),(0x366bdf6aebc36600a684,29,56),(0x890c75045178128a9978,30,56),(0x77e812d6050ab84ed74,31,43),(0x181ca783fe9346b4d3a8,31,56),(0x18842f1553dde929920c,33,60),(0xaa775cf05830c408eb4,34,38),(0x2208f64c2f101e80567c,34,39),(0x28015bfc227889d0e0e4,34,57),(0x2abb596a67bd9c9d2b8,35,41),(0x2d4ceeea45229de8d69c,35,42),(0x1c436c7f6854f6ce5729c,35,45),(0x17ceeb601f81e630b0128,35,59),(0x58dc48d6bdaa7721f32,38,59),(0x2f9f747e24a680f9b43,39,43),(0x1904f47def70fde0d9de,39,56),(0xb2959ab92792c283889e,40,53),(0x49cd5e39da952e67d20,41,55),(0x80a514bd367aa27bd8b,43,46),(0x5bed6f75e3b00e1533,43,49),(0x2492df2cafe87dfbff3,43,51),(0x19d66fe1bf0d0b6e3c78,43,52),(0x1265cbd792459080a538,43,55),(0x3a95bdfd2e98c2af7750,43,58),(0x3a3c35213805c409b36,43,59),(0x381effb9bb474759f9f2,43,60),(0x1416ec9b8100cffbaed44,44,60),(0x8d741f370450e08b7e86,45,45),(0x10c3d68d565333553f1dc,45,48),(0x88ff121efa18c6f8bb4,46,46),(0x302d9b353b470ba9fb08,46,58),(0x1747c54d5aa9f5e2020dc,47,48),(0x183ae3f1f92bf05554edc,48,48),(0x170b0252a030503b4554c,48,55),(0x6696a9c1ff7ffeb0c3e,49,60),(0x998e5d9720af4ea5178,51,51),(0x1f3e0a53a3eba293d3f7e,51,52),(0x75a683f1d18ef39d389e,51,56),(0x1a1e6e8b56b946817b2,55,58),(0xdf7f4f89e0ed93b9baf0,59,59)]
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
theorem conclusion : AffineWireTree.Solves t800 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N800

namespace W113Vega13.C04.N801
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t801
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t801.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,94910,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c020704013c020b04]⟩,⟨2,0x276ad,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c02013c020b020706]⟩,⟨2,14717,0x1000110120100,[.raw 2 0x1fd77df 12 0x12d020704013c020b020306]⟩,⟨2,89537,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13a02012802]⟩,⟨2,1567,0x1020010101110,[.raw 2 0x1ff7757 8 0x132020304013402]⟩,⟨2,0x24e88,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x130020136020b04]⟩,⟨2,55131,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020b04013602]⟩,⟨2,60362,0x1020010100110,[.raw 2 0x1ff77d7 8 0x132020134020304]⟩,⟨2,0x20dbb,0x110011000211,[.raw 2 0x35f5ff5 13 0x12e0207041931012b01261907]⟩,⟨2,28870,0x1020110101100,[.raw 2 0x1fd775f 8 0x13602013c020b04]⟩,⟨2,40551,0x110011000112,[.raw 2 0x35f5fd7 8 0x12e020704013102]⟩,⟨2,7036,0x1000200110100,[.raw 2 0x1fff5df 8 0x12d020133020304]⟩,⟨2,373,0x1001112111000,[.raw 2 0x1f5757f 19 0x5370a3505250219041804170a07140f012e02]⟩,⟨2,87230,0x1001100111002,[.raw 2 0x1f5f57f 8 0x13102012e020704]⟩,⟨2,18492,0x1001110111002,[.raw 2 0x1f5757f 8 0x131020704012e02]⟩,⟨2,14474,0x1101100111002,[.raw 2 0x175f57f 8 0x131020b04013802]⟩,⟨2,25788,0x121101010001,[.raw 2 0x375ddfd 8 0x134020132020304]⟩,⟨2,13747,0x121101011001,[.raw 2 0x375dd7d 8 0x134020304013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t801.length) := [(3664,0,0),(8077,0,1),(9170,0,2),(8329,0,3),(8559,0,4),(8070,0,5),(8089,0,6),(8378,0,7),(8098,0,8),(8489,0,9),(9435,0,10),(8217,0,11),(7758,0,12),(3613,1,1),(9057,1,2),(8304,1,3),(9214,1,4),(7960,1,5),(7950,1,6),(7911,1,7),(8006,1,8),(7904,1,9),(8804,1,10),(8600,1,11),(8651,1,12),(3686,2,2),(8267,2,3),(8419,2,4),(8573,2,5),(8589,2,6),(8486,2,7),(8495,2,8),(8853,2,9),(7965,2,10),(8277,2,11),(8000,2,12),(4212,3,3),(8300,3,4),(8411,3,5),(8424,3,6),(8489,3,7),(0x2ded85,3,8),(8432,3,9),(8450,3,10),(8440,3,11),(8429,3,12),(0x5f6d2,3,23),(8309,3,38),(63520,3,39),(0x17963d,3,44),(0xb66ed,3,48),(44805,3,49),(0x186e5a,3,53),(57782,3,54),(0x15e52a,3,58),(4058,4,4),(8336,4,5),(8479,4,6),(8219,4,7),(8345,4,8),(8450,4,9),(7788,4,10),(8388,4,11),(8417,4,12),(0x3181c,4,55),(4174,5,5),(8342,5,6),(8479,5,7),(8354,5,8),(8264,5,9),(8752,5,10),(8411,5,11),(8451,5,12),(4162,6,6),(8427,6,7),(8393,6,8),(8323,6,9),(8712,6,10),(8410,6,11),(8368,6,12),(4365,7,7),(8545,7,8),(8149,7,9),(8737,7,10),(8139,7,11),(8350,7,12),(0x1907b,7,54),(0x989bf,7,55),(0x1dc45e,7,59),(4186,8,8),(8331,8,9),(8802,8,10),(8369,8,11),(8388,8,12),(3908,9,9),(8014,9,10),(8570,9,11),(9099,9,12),(3759,10,10),(8130,10,11),(8683,10,12),(4370,11,11),(8579,11,12),(29821,11,43),(0x1ee6b2,11,44),(0x30450d,11,46),(0xa82b6,11,53),(75199,11,60),(4022,12,12),(0x4c32d,18,35),(0xccaea,23,35),(0x2441c,24,24),(0x122cd2,24,34),(0x9f0fa,24,36),(36933,24,44),(0x24a5f,24,54),(0x39b5f,24,55),(0x372bf,24,58),(31453,24,59),(27738,25,60),(0x139183,31,34),(2508,31,43),(93528,31,60),(0x53346,32,34),(0x6414f0,34,34),(63664,34,38),(43301,34,39),(0x12d9af,34,53),(81282,34,57),(0x1b4008,35,37),(0x28d72d,35,48),(0x1073fc,35,49),(64285,35,51),(0x161d47,35,55),(0x27d716,35,58),(0xfbe5b,35,59),(61253,36,43),(0x87e95,36,46),(0xbcbee,36,56),(4760,37,43),(869,39,43),(1519,39,56),(10390,39,60),(0x60aa2,40,51),(0xdbe60,40,53),(7558,43,46),(1701,43,51),(67972,43,55),(38378,43,57),(30147,43,58),(38026,45,55),(0x37c75,46,53),(79592,48,48),(0x71efa,48,51),(0x2580f,51,51),(0x2e1be,53,55),(0x26310,55,58),(0x2eb4c,55,59),(0xa8f60,58,59),(84054,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(476,![37,40,-31,0,-19,14,14,7,12,7,-38,-5,2]),(261,![23,-21,23,0,-2,-2,-2,-6,1,-40,-25,0,37]),(476,![22,-22,0,0,-18,9,9,40,15,-19,26,-37,-23])]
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
theorem conclusion : AffineWireTree.Solves t801 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N801

namespace W113Vega13.C04.N802
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t802
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t802.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x6e1f758,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13a02012802]⟩,⟨2,0x15973a9,0x1110010001112,[.raw 2 0x15f7f57 12 0x13a020304013b0138013106]⟩,⟨2,0x58c0ef5,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c020138020b020906]⟩,⟨2,0x25a6303,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13a02013b020304]⟩,⟨2,0x120ab03,0x1020010101110,[.raw 2 0x1ff7757 8 0x132020304013402]⟩,⟨2,0x1013be4,0x110012000111,[.raw 2 0x35f7fd5 27 0x138020b040f3b0f39283732351e310f300a250419081808175515]⟩,⟨2,0x163fe79,0x110001001211,[.raw 2 0x35fdf75 40 0x12e02030403903b03903a4b3902c53802c5344b2f01fa2d102b0a2a1a290a26641a05c6180da41b]⟩,⟨2,0x2b9d489,0x110011000211,[.raw 2 0x35f5ff5 13 0x138020b041931012b01261907]⟩,⟨2,0xa0077f,0x2010110101100,[.raw 2 0x3dd775f 8 0x136020130020b04]⟩,⟨2,0x64be94b,0x2110110100100,[.raw 2 0x35d77df 10 0x139020b040130020304]⟩,⟨2,0x177b23f,0x2110110101100,[.raw 2 0x35d775f 8 0x136020b04013002]⟩,⟨2,0xf0a320,0x110002001111,[.raw 2 0x35fff55 27 0x12e020304143b143905370a351430052502190418041732072815]⟩,⟨2,0x566c311,0x1000200111100,[.raw 2 0x1fff55f 6 0x12c02013302]⟩,⟨2,0x1d47917,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1931012b012619070138020b04]⟩,⟨2,0xab67723,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020b04013602]⟩,⟨2,0x27f1278,0x1001102111000,[.raw 2 0x1f5f57f 27 0xf3b0f39283732351e310f300a2504190818081755150138020b04]⟩,⟨2,0x2126983,0x111211000011,[.raw 2 0x3575ff5 6 0x13302012c02]⟩,⟨2,0x2805eb2,0x1001110111002,[.raw 2 0x1f5757f 8 0x131020704012e02]⟩,⟨2,0x450950,0x121101010001,[.raw 2 0x375ddfd 8 0x134020132020304]⟩,⟨2,0x29c55ad,0x121101011001,[.raw 2 0x375dd7d 8 0x134020304013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t802.length) := [(0xa6edc,0,0),(0x14e2b4,0,1),(0x14ebf3,0,2),(0x14e475,0,3),(0x14e24d,0,4),(0x14e4cc,0,5),(0x14e3f8,0,6),(0x14e529,0,7),(0x14e4b4,0,8),(0x14e23f,0,9),(0x14e8c0,0,10),(0x14e41a,0,11),(0x14e193,0,12),(0xa6f3a,1,1),(0x14e6cd,1,2),(0x14e48b,1,3),(0x14e7f5,1,4),(0x14e584,1,5),(0x14e4ea,1,6),(0x14e6db,1,7),(0x14e2b8,1,8),(0x14dfa1,1,9),(0x14e866,1,10),(0x14e120,1,11),(0x14e3b5,1,12),(0xa6f77,2,2),(0x14e451,2,3),(0x14e93b,2,4),(0x14e4b3,2,5),(0x14e55d,2,6),(0x14e4bc,2,7),(0x14e2d2,2,8),(0x14e427,2,9),(0x14e0d5,2,10),(0x14e2b7,2,11),(0x14e6e5,2,12),(0xa727f,3,3),(0x14e44c,3,4),(0x14e4ff,3,5),(0x14e513,3,6),(0x14e508,3,7),(0x14e519,3,8),(0x14e51c,3,9),(0x14e519,3,10),(0x14e4fd,3,11),(0x14e4f4,3,12),(0x1aad5629,3,13),(0x272c5da5,3,31),(0x21a1b6f4,3,37),(0x6c86c1b9,3,50),(0xeefc41e,3,51),(0x23fbf721,3,53),(0x1120ffb9,3,56),(0x53224f35,3,58),(0xa7010,4,4),(0x14e2ef,4,5),(0x14e287,4,6),(0x14e255,4,7),(0x14e70c,4,8),(0x14e934,4,9),(0x14e483,4,10),(0x14e7c9,4,11),(0x14e1eb,4,12),(0xa7261,5,5),(0x14e4e6,5,6),(0x14e3ac,5,7),(0x14e5e9,5,8),(0x14e62b,5,9),(0x14e5b7,5,10),(0x14e6e1,5,11),(0x14e300,5,12),(0xa7264,6,6),(0x14e3d0,6,7),(0x14e64d,6,8),(0x14e5cf,6,9),(0x14e645,6,10),(0x14e715,6,11),(0x14e283,6,12),(0xa6ff0,7,7),(0x14e68c,7,8),(0x14e84b,7,9),(0x14e379,7,10),(0x14eb63,7,11),(0x14e515,7,12),(0xad3a46b5,7,34),(0x4fac26a8,7,48),(0xd4dbf195,7,52),(0xb4b73aa6,7,55),(0x2e35600e,7,56),(0xa70ee,8,8),(0x14e328,8,9),(0x14e478,8,10),(0x14e296,8,11),(0x14e8aa,8,12),(0xa6eb7,9,9),(0x14e5d1,9,10),(0x14e02b,9,11),(0x14e9b9,9,12),(0xa7136,10,10),(0x14e6a8,10,11),(0x14e4fd,10,12),(0xa6ea9,11,11),(0x14e649,11,12),(0x45ef2fe5,11,46),(0x5064ddcf,11,58),(0x181575f2,11,59),(0xa722b,12,12),(0x12604f03,15,34),(0xde18146,16,34),(0x43c3e677,24,34),(0x3cf1f2b,24,35),(0xbae4b8,24,39),(0x1b0943b7,24,53),(0x9052c5,29,31),(0x409e9eba,31,34),(0x1cdbbf20,31,53),(0x4d00c2c,31,58),(0x89b97f3,34,36),(0x427ec0ff,34,37),(0x52768702,34,51),(0x5d398a43,34,53),(0x196681a1,34,54),(0x42b0b19b,34,57),(0x354f1cc0,34,58),(0x791c9732,34,59),(0x4a978b,35,43),(0x1ce826d8,35,48),(0x93ab501b,35,49),(0x42041614,35,56),(0x2b68be,36,43),(0x178109a,37,43),(0x27793,39,43),(0x25c3a92,39,56),(0x126d9402,40,53),(0x315529c,43,55),(0xc3a91b,43,57),(0x409d003,43,58),(0xa7b949b,46,51),(0x28f9f256,46,53),(0x650dedb1,46,59),(0x1749e2b5,48,55),(0x1eb4d2ae,48,59),(0xd328ad6,49,59),(0x74af1877,51,56),(0x4f781427,51,59),(0x2785d5,53,56),(0x4862c4ce,53,59),(0x16dca156,55,59),(0x7c09c5d6,56,58),(0x12f30083,58,59),(0xf11eff1,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2494f,![5,-9,3,0,-4,18,18,0,-40,10,-7,0,10]),(0x78ae8ca,![1,3,-1,0,0,2,2,0,-3,0,-4,0,1]),(0xba0ee,![24,17,-9,0,-25,0,0,1,1,40,10,0,-27]),(0x219e5b,![3,3,6,0,-6,-4,-4,-38,-4,-2,4,40,5]),(0x2734c,![40,24,-31,0,12,3,3,-3,8,-16,-23,-2,10]),(0xd7a5e,![10,5,-8,0,-9,13,13,2,-40,35,-5,-12,7]),(71893,![4,27,5,0,-24,-11,-11,-26,23,40,-16,38,-16]),(90744,![17,8,-1,0,-13,14,14,-6,-9,-17,26,6,-40]),(0xb980a,![34,28,-40,0,20,2,13,-4,-30,18,-36,-4,35]),(0x7aac1,![25,36,-10,0,-26,1,-1,-11,22,16,0,-6,-40]),(0x1aa547,![6,0,-1,0,-2,-16,27,-23,-11,-9,10,40,-7])]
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
theorem conclusion : AffineWireTree.Solves t802 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N802

namespace W113Vega13.C04.N805
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t805
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t805.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x60e3aef42768feead18a8,0x2010110101100,[.raw 2 0x3dd775f 10 0x13602013b0130012e06]⟩,⟨2,0x444e87400f6ebefdf0b2e,0x2110110101100,[.raw 2 0x35d775f 10 0x13b0136012e06013002]⟩,⟨2,0x52024fb504de0fb1462fe,0x1001102111000,[.raw 2 0x1f5f57f 36 0xf3b283a053937370a36373528312830192d012901270126101701a01b013b0138012e06]⟩,⟨2,0x1626fb5425eb7986aa65fa,0x1001100111200,[.raw 2 0x1f5f57f 15 0x1931012b01261907013b0138012e06]⟩,⟨2,0x1bb776d4268a78de12d8b8,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c02013b0138012e020908]⟩,⟨2,0x2644732a8238a40dfee3b4,0x1102111000,[.raw 2 0x3f5f57f 12 0x13a02013b0138012e020c08]⟩,⟨2,0x4692b3af0bcc4b69c94d42,0x100121100,[.raw 2 0x3fdf75f 27 0x13c02012a0329012703261e210a1f1e1a0a160a1201880d02d415]⟩,⟨2,0x1c8486a35147e5cd7cc3c0,0x100111200,[.raw 2 0x3fdf57f 26 0x13c02042a012703261e210a1f1e1a0a160a126a0e1e0d02d415]⟩,⟨2,0x1d2cf63a673106aa3cb49a,0x1001102110000,[.raw 2 0x1f5f5ff 19 0x13a0130012d01250209013b0138012e020308]⟩,⟨2,0x18a3f8f85ae5cce3ac0326,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x13002013b0136012e06]⟩,⟨2,0xd534fbca8873d2c696856,0x1001001010021,[.raw 2 0x1f7ddfd 27 0x13002193c4b3b3238193619351933322e012b0127642232034b17]⟩,⟨2,0x3d6865b99932e79ddcaf94,0x1101001010021,[.raw 2 0x177ddfd 16 0x13b0130012e06013c01330132020308]⟩,⟨2,0x19af081160002216c96948,0x1001100111002,[.raw 2 0x1f5f57f 10 0x13102013b0138012e06]⟩,⟨2,0x1aee87dc18a189f70fc724,0x1110012000111,[.raw 2 0x15f7fd5 12 0x13b0138012e020c08013a02]⟩,⟨2,0x24a54fd8702a59b03e50,0x101201010011,[.raw 2 0x377ddf5 14 0x13c013b01330130012e0a013602]⟩,⟨2,0x4d7727ff38d301aa46e34,0x121101010001,[.raw 2 0x375ddfd 8 0x134020132020304]⟩,⟨2,0xa944300adad6c2c902e0,0x1001100211001,[.raw 2 0x1f5fd7d 14 0x13102023b013a01380132022e0a]⟩,⟨2,0x1716af8f8f7446c3d40fd8,0x110110200110,[.raw 2 0x35d7fd7 16 0x13c013b01330132012e0a012f020304]⟩,⟨2,0xd6e7384ab44f14814e356,0x110110201110,[.raw 2 0x35d7f57 27 0x193c4b3b3238193619351933322e012b0127642232034b17012f02]⟩,⟨2,0xe0fc4e750f8bd565e4a20,0x200111100,[.raw 2 0x3fff55f 8 0x13c020133020c04]⟩,⟨2,0x11ac28b24534ebca5e34,0x1010010200110,[.raw 2 0x1df7fd7 10 0x13202013b012e012806]⟩,⟨2,0x181f8ba67ab816203734c0,0x1020010100110,[.raw 2 0x1ff77d7 8 0x132020134020304]⟩,⟨2,0x11ea9b7454f8c1ac258bd0,0x1020010101110,[.raw 2 0x1ff7757 8 0x132020304013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t805.length) := [(0x281faccec79b43f31a6e6,3,41),(0x210fca31626c3f5ccf312c,13,13),(0x59a1b90a15cb5f73d19c6,14,55),(0xfe6f1cfec747b5e11f34,15,31),(0xac7ed94634069091aac24,15,36),(0xb144a40115bdcffe52cd34,15,49),(0x1f636af11ee4773e68aa0a,15,59),(0x3949678073266c638b305c,15,60),(0x187bf1617da9f5f391fd9c,16,16),(0x4ebd9f345cf39ee640a0b4,17,34),(0xb6af1458833a65d02efa1a,18,60),(0x37ef22ae905511da6fba02,21,59),(0x264f51a93239ffe9966d4,22,22),(0x796f5c6a9b1d76e395a98,22,23),(0x50924163e826da22458b3c,22,54),(0x1188877e16bae1a504a72,22,55),(0xeab3f10104af1ce394f38,23,25),(0x39fc49943579f2b4645518,23,34),(0x47142a36543d16ac081492,23,56),(0x1d89e9aa5d77a33b4d22ec,23,60),(0x5fb48da8a8f4b922eda8b4,24,35),(0x35f2a34b5a2fd3c4ed5eac,24,50),(0x4688d8fd2d9deaa86114ae,24,55),(0x12aaec5add0ba5fc278fb4,24,57),(0x256546962ea2ed2b4a866,24,58),(0x664096ff404ef9593441fc,25,48),(0x6446af4156a488183d0d10,25,49),(0x2e472e664bae6a080bf484,25,55),(0x320a0e4d0a9982569147e0,25,59),(0x7372b144fe789ce600ce1e,26,49),(0x863ef9f721eea038183cc,26,59),(0x59b7e8b84cdb15511f0324,27,46),(0x226d2dec0a2a85d8897fba,27,55),(0x312ed672c94262e3dce132,27,56),(0x14c30f3dff43189b9f250c,27,58),(0x1a31605ccf1575b7e86efc,28,49),(0x431b794359d11bc63180bc,28,51),(0x1e70c6173a751bbb86ab8a,28,52),(0x6f84cf1d98ec81595c5b98,28,58),(0x388ad58ae371adaa86620,28,60),(0xb4af6b63f4d2edd8164d0,29,31),(0x164436c2b6b2d85faf782e,29,46),(0x2c82017f6d64dd38925218,31,31),(0x1e7e70f3a50c51eb1e626c,31,53),(0x598b514eda03324225090,31,56),(0x88164bd99cdcfff8dd898,31,57),(0x1a5b77e6a65816303aeb7a,32,51),(0x54fc18ad4c4a50d2002370,32,59),(0x36efff41dbc0eb42a6917c,32,60),(0x253a5cb560c850d1083fc4,33,34),(0x3ed2ffc14a516c26d81200,33,59),(0x8dba09cf2426177e5e5474,33,60),(0x262de6ba95bf35597c20f6,34,39),(0x20e0b5f56beb1d5326b86a,34,42),(0x2f4182368c504b3c630b6,34,43),(0x96b5728dc0f2bc454090,36,43),(0x6947201ca7e230d1c2842,38,56),(0x460cab3c7e81e5b23f0b,39,43),(0x5f0972ee6322ac2e5a166,39,51),(0x65bdd09c9f03c0f5dd252,39,56),(0x5f5600d66ec63c8d01a17,41,59),(0xc97c5401324ce7b2c184d,42,56),(0x9d2068965b9c3dcd54fa0,42,60),(0xc7a17285ce527a407de55,43,46),(0x693f25308ff8d6f93c562,43,55),(0x8090b5be4be6232c14d14,43,57),(0x551e0f9165d3e032c0217,43,59),(0x63b560bdda2fc07a3ce8c2,55,55),(0xb760dcd1914760927c1437,58,58)]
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
theorem conclusion : AffineWireTree.Solves t805 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N805

namespace W113Vega13.C04.N806
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t806
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t806.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2739b,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c02013b0138012e020908]⟩,⟨2,0x1cd6c,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013c02]⟩,⟨2,74950,0x1110012000111,[.raw 2 0x15f7fd5 12 0x13b0138012e020c08013a02]⟩,⟨2,12585,0x2010110101100,[.raw 2 0x3dd775f 10 0x13602013b0130012e06]⟩,⟨2,58278,0x2110110101100,[.raw 2 0x35d775f 10 0x13b0136012e06013002]⟩,⟨2,5526,0x2111011000011,[.raw 2 0x3575ff5 6 0x13c02012c02]⟩,⟨2,26787,0x110002001111,[.raw 2 0x35fff55 19 0x12e020304023b013a02380130012d0125020d]⟩,⟨2,6091,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,47138,0x110012000111,[.raw 2 0x35f7fd5 36 0x13b0138012e060f3b283a053937370a36373528312830192d012901270126101701a01b]⟩,⟨2,35625,0x110011000211,[.raw 2 0x35f5ff5 15 0x13b0138012e061931012b01261907]⟩,⟨2,83499,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x13002013b0136012e06]⟩,⟨2,0x18ee8,0x2101001010011,[.raw 2 0x377ddf5 10 0x13b0130012e06013602]⟩,⟨2,0x19eff,0x1001102111000,[.raw 2 0x1f5f57f 36 0xf3b283a053937370a36373528312830192d012901270126101701a01b013b0138012e06]⟩,⟨2,16741,0x2010110100100,[.raw 2 0x3dd77df 12 0x13902013b0130012e020308]⟩,⟨2,16098,0x2110110100100,[.raw 2 0x35d77df 12 0x13b0139012e060130020304]⟩,⟨2,8130,0x121101010001,[.raw 2 0x375ddfd 8 0x134020132020304]⟩,⟨2,40862,0x121101011001,[.raw 2 0x375dd7d 8 0x134020304013202]⟩,⟨2,46491,0x1110010200111,[.raw 2 0x15f7fd5 12 0x13b0132012e020008013a02]⟩,⟨2,34049,0x1020010101110,[.raw 2 0x1ff7757 8 0x132020304013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t806.length) := [(1883,0,0),(4438,0,1),(1912,0,2),(2540,0,3),(3348,0,4),(2815,0,5),(2839,0,6),(3200,0,7),(2946,0,8),(2616,0,9),(966,0,10),(1389,0,11),(3581,0,12),(0x2f156,0,34),(2005,1,1),(1018,1,2),(2909,1,3),(3674,1,4),(3505,1,5),(3429,1,6),(2066,1,7),(1930,1,8),(2876,1,9),(1382,1,10),(2625,1,11),(3537,1,12),(1858,2,2),(3419,2,3),(2220,2,4),(2892,2,5),(2840,2,6),(2594,2,7),(2262,2,8),(3664,2,9),(4378,2,10),(2803,2,11),(2641,2,12),(1736,3,3),(2456,3,4),(2456,3,5),(2444,3,6),(3009,3,7),(2485,3,8),(2811,3,9),(3054,3,10),(2737,3,11),(3448,3,12),(0x2507f,3,28),(0x59116,3,30),(0x1c2c27,3,36),(51597,3,41),(0x87447,3,51),(0x20e97,3,53),(0x2b2c57,3,54),(0x1a5251,3,59),(1476,4,4),(2881,4,5),(2844,4,6),(2756,4,7),(2633,4,8),(2822,4,9),(2440,4,10),(3509,4,11),(2953,4,12),(1313,5,5),(2670,5,6),(2985,5,7),(3285,5,8),(2405,5,9),(2473,5,10),(3451,5,11),(2588,5,12),(1332,6,6),(3027,6,7),(3274,6,8),(2394,6,9),(2485,6,10),(3487,6,11),(2627,6,12),(1739,7,7),(2564,7,8),(3490,7,9),(3176,7,10),(1449,7,11),(2951,7,12),(0x1776d0,7,54),(1481,8,8),(3265,8,9),(4384,8,10),(4665,8,11),(1464,8,12),(1067,9,9),(2446,9,10),(2169,9,11),(3101,9,12),(1876,10,10),(1761,10,11),(1759,10,12),(697,11,11),(1236,11,12),(0x29ada9,11,46),(0x780cd,11,50),(0xc73f6,11,53),(92317,11,60),(2412,12,12),(0x23ee3,13,55),(0x6c5f4,13,59),(60856,14,34),(0x7f628,15,34),(0x2ee55,17,34),(62943,24,50),(0x34170,24,53),(0x32f32,24,60),(37574,26,60),(0x72830,27,34),(0x2f74c,31,34),(0xa167b,31,35),(40831,31,43),(0x7d3d3,31,52),(0x1a11b,31,56),(53107,34,42),(50698,34,43),(0x2af19,34,44),(6412,34,49),(0x35edf8,34,54),(0x2853ad,35,48),(0x15d943,35,49),(0x7b7ae,35,59),(16248,36,43),(0x1a3a24,36,46),(0x53be1,36,56),(0x18d854,36,58),(0x16fe38,36,59),(44027,43,55),(193,43,56),(44493,43,57),(11818,43,60),(0x61e54,44,59),(0xce756,46,53),(0xe4fb9,46,59),(0x94b21,46,60),(49010,47,59),(0x51674,48,55),(0x7d857,49,53),(0x46dfa,49,56),(0xce2b2,49,59),(0x3f79c,50,59),(65648,51,56),(0x22bd2,54,56),(0x464b1,56,56),(0x638d8,56,57),(0x210409,56,60),(0x67c01,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(276,![4,34,-1,0,-24,4,4,0,-26,32,-40,-9,24]),(335,![40,-15,-21,13,2,8,8,-1,-38,4,24,29,17]),(1023,![12,12,-29,-34,6,17,17,-1,14,21,-9,20,-40]),(523,![37,40,-40,0,17,9,9,-7,-6,-13,-32,4,12]),(1324,![9,-7,-6,0,21,-15,-15,17,39,-40,14,-24,-2]),(245,![27,-8,-5,0,-9,-3,-3,40,-21,23,9,-30,19]),(561,![6,19,16,0,-11,-20,-20,21,-5,-13,7,40,16]),(1380,![23,24,-8,4,5,-5,-5,0,-30,4,-27,-9,40]),(422,![10,1,-17,-13,-13,9,9,1,-24,40,16,27,-9]),(588,![5,11,20,40,-20,-14,-14,19,-7,-7,18,26,3])]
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
theorem conclusion : AffineWireTree.Solves t806 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N806

namespace W113Vega13.C04.N808
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t808
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t808.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x16ae642d4db675799f8,0x1000210101100,[.raw 2 0x1ff775f 24 0x13c020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x2f595940e81c9a1a45c,0x2000110101100,[.raw 2 0x3fd775f 36 0x13c020191373c350f3201aa3101912e0a2d032b4622361d06120e101e0f01960d02d41b]⟩,⟨2,0x3d4dc1b924a174092f0,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13c02482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x747533af5996b80580,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d02012e02090207020308]⟩,⟨2,0x4302e7b029328a373c,0x1020010101110,[.raw 2 0x1ff7757 8 0x132020304013402]⟩,⟨2,0xa630058f5e7e741bf0,0x1000010101112,[.raw 2 0x1ff7757 16 0x13c0130012e0222020702030c013402]⟩,⟨2,0x3462ea6da26cf28f98,0x1020010100110,[.raw 2 0x1ff77d7 8 0x132020134020304]⟩,⟨2,0x3238da287e9090d2c,0x1010010200110,[.raw 2 0x1df7fd7 8 0x132020128020b04]⟩,⟨2,0x558840b4e525a85df8,0x1110010200110,[.raw 2 0x15f7fd7 8 0x132020b04012802]⟩,⟨2,0x22130bb06294d71d410,0x1000010100112,[.raw 2 0x1ff77d7 16 0x13c0130012e022202070a0134020304]⟩,⟨2,0x3605ea1ed6e0d621c,0x1110010200111,[.raw 2 0x15f7fd5 36 0x2d93c03ef2e042a0529322305b222141f3c1a1416141214103c0f01940d04a11b013a02]⟩,⟨2,0x16c78ed64aee5fc4104,0x1001010200111,[.raw 2 0x1f77fd5 22 0x13c0130012e0222020902070c013c01350134022308]⟩,⟨2,0xd5a0c4846e800bb04,0x1100010201111,[.raw 2 0x17f7f55 22 0x13c0130012e0222020b020702030e013a0134013206]⟩,⟨2,0x1f35a60aba155cbd34,0x1010012000111,[.raw 2 0x1df7fd5 23 0x2d3c5f3b012b14170a100a0f0a0e1c0d5f11013a020b04]⟩,⟨2,0x4855d27ff05904010c,0x11201010011,[.raw 2 0x3d7ddf5 21 0xa3b053505320a1d041804170216140f013c020b04]⟩,⟨2,0x4e4cf580e753d8088c,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013c02]⟩,⟨2,0x82c91cacb3267233c,0x11001210011,[.raw 2 0x3d7ddf5 25 0xa3b0a3a0f320a23061d061c041a0219020d1913013c020b04]⟩,⟨2,0x81730e1a084c773438,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013c02]⟩,⟨2,0x15f77ece21534d89d5c,0x10102100100,[.raw 2 0x3ddf7df 16 0x13a0139012e060130020b0207020308]⟩,⟨2,0xbb13c38ce83db61d8c,0x111201010001,[.raw 2 0x357ddfd 33 0x13402058a3c01c8357d3301c831122b03271e1f1e1a018219018210640306d217]⟩,⟨2,0x5957f4ab3e5f79bce4,0x1001001010021,[.raw 2 0x1f7ddfd 23 0x13002193c19351933192e012b01266422320732033213]⟩,⟨2,0xecc7499a9b53dc9ec0,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x130020136020b04]⟩,⟨2,0x420599ec6a53d3e13c,0x1001002010011,[.raw 2 0x1f7fdf5 29 0x13002193c053a05350f330f2e01261e230a220420061f021c14072819]⟩,⟨2,0x1b1f908c201b93c384,0x1001012010011,[.raw 2 0x1f77df5 27 0x1300207047d3c193a193501962e0327022632221420281c01c813]⟩,⟨2,0x29dccc26ce570683624,0x1102111000,[.raw 2 0x3f5f57f 27 0x13a02143c053b142e0221021f041902120210040f060e080d2317]⟩,⟨2,0x640c3b79236c04955c,0x10201001110,[.raw 2 0x3dfdf57 22 0x13c013b0135020908013c013401300222020b02070c]⟩,⟨2,0x77ac89575e6a6815b4,0x111001001211,[.raw 2 0x357df75 12 0x12e0209020306012d020704]⟩,⟨2,0x66cba0493d88b557e8,0x110001001211,[.raw 2 0x35fdf75 33 0x12e020304193401962d012b0129192564233222321b0a196e181e0d320702ac19]⟩,⟨2,0x7d098afa3cd682b9e0,0x10001000121,[.raw 2 0x3dfdfdd 41 0x13b0202f73c01af3a01e13501c83301c830062b012705ee22141a5018018c0d06a00b02ac0303901b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t808.length) := [(0x61bda3a2a339738b78,3,39),(0x44749335096556f744,11,38),(0xf5e95aa85fb4abacc4,11,41),(0x3c99af4231995be1968,13,13),(0x529a40b8164be4c5180,13,14),(0x14eed32dcd21bacb874,13,55),(0x1ef7e05a6a5100999a,14,43),(0x1d8437a0d7002403668,15,15),(0x483977fa1bd1ba04d8,15,43),(0xf6d6e7fb5f0a1510d8,15,60),(0x1f2c0052f621df79f0,19,24),(0xa8c7b8859a7e1780,21,43),(0x5bef5232b2f6da1564,21,56),(0x1f6388594f1a5a83b8,22,56),(0xd3727ba22c64b5ff00,22,60),(0x61b49f46a13f21ad1d0,23,35),(0x1fd7796da127b585870,24,25),(0x35930c1e00c61358738,24,32),(0xd487b4ae1ae6d9100,24,39),(0x853f196dbc2d2e324c,24,41),(0x6988bf46cac3a49b70,25,26),(0xfc67c8fc82500c365c,25,47),(0xd310d6c5b2bd5c5da0,25,55),(0x19215fd814b1d19b460,26,26),(0x24b28977ae06938a8e8,26,35),(0x148bbc4f09c0f0b8e0,26,43),(0x171a369fc62b820820c,26,50),(0x22cd199c60730b80c8,27,29),(0xd3727ba22c64b5ff00,27,56),(0x1454ad05f552a9a13e4,27,58),(0x17e3738dbcc503fc608,29,29),(0x7957a0110ad3dc2e30,29,31),(0x80b22d7c3c1134ce870,29,58),(0x2f770264c2e5c55c78,31,31),(0x11983c8e638649f1c28,31,59),(0xa67b5b276465d7bfe,32,43),(0x502f345d2464d1e4708,33,46),(0x23cc0842a8b23470890,34,42),(0x21c7143a79c1c732ed0,35,38),(0x109f647eb8d4be03820,35,41),(0x241e1cdae696ca3a6c,35,42),(0x413476661c998de8f,38,43),(0xb452b235a57d0982b2,38,46),(0x408a79588b4723200c,38,58),(0x141e25d7ae60e065b20,38,60),(0x304ad9b1a08b3a0d72,39,56),(0x1989b36e938f9ba1ee,39,58),(0x338de602b11960fa8,39,59),(0x248e0877926e9584a62,41,46),(0x8c9339350b8104d6c8,41,58),(0xae25d7ca3543265054,41,60),(0xaa22351687f006898,42,43),(0x22b16089ea0b77a64c,42,56),(0x2e129cb79ed793f30e,42,58),(0x71e592005d010bdb12,42,59),(0x5c070b08b5537e822,42,60),(0x80a949f23a385a974,43,43),(0x1066047c0131c005fc,43,45),(0x882c79dbb09fd16ce9,43,46),(0xd229cdbbe9bd77d4e,43,47),(0x4e752168c68d60ed92,43,55),(0xb386db74809b8bd138,43,60)]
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
theorem conclusion : AffineWireTree.Solves t808 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N808

namespace W113Vega13.C04.N809
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t809.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x13ca5eb970e8f4a49ea,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013c020704]⟩,⟨2,0xce07af84b4e172f768,0x1000110121100,[.raw 2 0x1fd775f 8 0x12c020704013c02]⟩,⟨2,0x1c568998e48169078,0x1100100111200,[.raw 2 0x17df57f 10 0x12c020b040138020904]⟩,⟨2,0x1436e925a55e27e3c90,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x130020136020b04]⟩,⟨2,0x5ee5f1b6206e1986b2,0x110011000211,[.raw 2 0x35f5ff5 13 0x12e0207041931012b01261907]⟩,⟨2,0x15f2726ae920d7e6de,0x111011000211,[.raw 2 0x3575ff5 10 0x12e0209020706012c02]⟩,⟨2,0x76c3d20c0416ef738c,0x1020110101100,[.raw 2 0x1fd775f 6 0x13602013c02]⟩,⟨2,0x9cb0732e0b47b1814,0x110012000111,[.raw 2 0x35f7fd5 27 0x12e0207040f3a143719350f310f300f2c14250219041804174115]⟩,⟨2,0x21b54bb487ebd6a9da,0x110012001111,[.raw 2 0x35f7f55 17 0x12e0207020306013a0130012d01250209]⟩,⟨2,0x364ebf0a7cf590cac,0x121101011001,[.raw 2 0x375dd7d 8 0x134020304013202]⟩,⟨2,0x125c19f4d93ca7ca7bc,0x1102111000,[.raw 2 0x3f5f57f 10 0x13a02012e020c020706]⟩,⟨2,0x46e261612c8efe3ade,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13a020132020b020006]⟩,⟨2,0x20475ea3a704731c10,0x101102111000,[.raw 2 0x375f57f 10 0x13a020b040138020c04]⟩,⟨2,0x90ac73b40eb72f1e0,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xcc70e7b5a0cd28d2c,0x121101010001,[.raw 2 0x375ddfd 8 0x134020132020304]⟩,⟨2,0x4f2f0266a62ea2791e,0x121001010011,[.raw 2 0x377ddf5 6 0x13c02013602]⟩,⟨2,0x13c187a4cd31e41dd0,0x1010010200110,[.raw 2 0x1df7fd7 8 0x132020128020b04]⟩,⟨2,0x8283f6cb92961a27e0,0x1110010200111,[.raw 2 0x15f7fd5 10 0x132020b020006013a02]⟩,⟨2,0x11d8016f4b2ae324dc,0x2010110100100,[.raw 2 0x3dd77df 10 0x139020130020b020306]⟩,⟨2,0x17d9a5ef821b415a9a,0x1020110100100,[.raw 2 0x1fd77df 8 0x13902013c020304]⟩,⟨2,0xbe35e58f232531e1e,0x2101001011011,[.raw 2 0x377dd75 10 0x130020b020306013902]⟩,⟨2,0xa99e9d1d09a2a83e10,0x10011000112,[.raw 2 0x3df5fd7 8 0x138020131020b04]⟩,⟨2,0x4ed08ccbc265c20052,0x1000200110100,[.raw 2 0x1fff5df 8 0x12d020133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t809.length) := [(0x44522b7635cc8b65034,3,15),(0x11c906363b3cd6b30c8,3,22),(0x7089413e61440ffea,3,41),(0x7504874b3cfb9ed03e0,7,22),(0x2d23ba3e86b58c0f98,7,25),(0xb17257d9a7b4c3ec98,11,29),(0x43fc75d8b737c4cde,11,38),(0x16e080694a6223a806,11,41),(0x8457caeaeeee85c306,11,43),(0x3724e31fd1688ce66c,13,13),(0xd652f020681ddab00,13,48),(0x5721f8faeedb226f5a,13,55),(0xe6654ffa8834e3ffaa,13,59),(0x81d1daa0f4bb177dc8,14,35),(0x66894534a136686d534,16,34),(0x8859a93564b4ff224,18,58),(0xf399839b343f777aac,19,34),(0x2d16f58b6f13fdf5e48,20,34),(0x47b49fe245d98b1de2e,24,34),(0x82909b6286390ff930,24,35),(0x1b15fdcfa2f33ee7b30,24,44),(0x160db7d12f1e185d6d0,24,54),(0x3468fe132ac1932589a,24,57),(0x4e00782628fe9a4b6,24,59),(0xac479d0b5ae7c978ac,25,48),(0x19417e603c5181f716e,27,34),(0x1c416c084d91f394274,28,34),(0x3adff3ee0654cbda2e6,29,34),(0x23e9844b7d66d2e31be,29,46),(0x932a73f6be8d6091e4,31,31),(0x5b7f3515cc053058db4,31,34),(0x2e418a42bb11895f040,31,36),(0x2d93d63adb4efa9a0a,31,43),(0x1ea9f3ae5c3f1525592,31,49),(0x106fb2b6c1da702004e,31,53),(0x4afde52419c75b1412,31,58),(0x1e2a64debe26350a69,34,39),(0x3b9de903370711f18a,34,41),(0xd4bb6a4847be3220,34,42),(0x5eb2317081bf67751b5,34,49),(0x12140e021a1c50e698,35,39),(0x12deba6de57dce237ca6,35,49),(0x2f13a05f7d3b0f233ac,35,55),(0x5f6e97c03225092d754,36,40),(0x45839e9d99c80de00,36,43),(0x2d0c39ad30b45d8cc,38,46),(0x523e30af2b9333ec,39,43),(0x218c658c94c4d50fef,39,46),(0x14eca838d1e821c7c5,39,59),(0x15852001854ef3e36,43,43),(0x801a2f71395bf9e6c7,43,55),(0x4100c4e172c105378e,43,57),(0x1287a31b7d49fa4d3b3,44,44),(0xb2ffcef047fadbede,45,46),(0x5f815dbbbac9ac1db84,46,49),(0x345afd0d8c7b4f58688,46,53),(0x8dcbe26565afc8fe540,46,57),(0x240cc111b95d20b2a18,48,48),(0x4291f95ae271b5c8c94,48,51),(0x310823d00f6cfca8124,48,55),(0x2197fe83cc88dc81660,49,53),(0x2b2b1cfaa5f990a1f7,49,58),(0x4db0ec091a28d8b4fe1,51,56),(0x4e8de39bd6bbe96e1f4,51,58),(0x2d698c805f41d9e99d5,51,60),(0x100f6ff4e43410d19fa,52,53),(0x1f438c063936fbbe2e8,56,57),(0x76608c6f708d0dd6f5,57,59),(0xa9daab4c2feb964e3e4,58,58)]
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
theorem conclusion : AffineWireTree.Solves t809 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N809

namespace W113Vega13.C04.N812
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t812
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t812.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,90237,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1931012b01261907012e020704]⟩,⟨2,0x18f1a,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x1c41d,0x110011000211,[.raw 2 0x35f5ff5 13 0x12e0207041931012b01261907]⟩,⟨2,41641,0x2010110101100,[.raw 2 0x3dd775f 10 0x1360201380130012e06]⟩,⟨2,38094,0x2110110101100,[.raw 2 0x35d775f 10 0x1380136012e06013002]⟩,⟨2,87757,0x1001100111002,[.raw 2 0x1f5f57f 8 0x13102012e020704]⟩,⟨2,49660,0x120101011001,[.raw 2 0x37ddd7d 8 0x139020132020904]⟩,⟨2,74523,0x1001001020011,[.raw 2 0x1f7dff5 15 0x130021939012b012632223207190b]⟩,⟨2,7969,0x1001001010021,[.raw 2 0x1f7ddfd 15 0x130021939012b012732223207190b]⟩,⟨2,54306,0x110102001110,[.raw 2 0x35dff57 13 0x1939012b01271907012f020704]⟩,⟨2,44513,0x121101010001,[.raw 2 0x375ddfd 8 0x134020132020304]⟩,⟨2,45032,0x1021010100110,[.raw 2 0x1f777d7 8 0x132020904013902]⟩,⟨2,17343,0x1020010101110,[.raw 2 0x1ff7757 8 0x132020304013402]⟩,⟨2,36524,0x1010010200110,[.raw 2 0x1df7fd7 10 0x132020138012e012806]⟩,⟨2,3928,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1380132012e06012802]⟩,⟨2,31750,0x110112001110,[.raw 2 0x35d7f57 13 0x1939012b012732071909012f02]⟩,⟨2,91162,0x2101001010011,[.raw 2 0x377ddf5 10 0x1380130012e06013602]⟩,⟨2,67649,0x1000200111100,[.raw 2 0x1fff55f 6 0x12c02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t812.length) := [(1972,0,0),(4532,0,1),(4807,0,2),(4694,0,3),(4241,0,4),(4332,0,5),(5115,0,6),(3724,0,7),(4540,0,8),(3945,0,9),(5144,0,10),(5103,0,11),(4080,0,12),(2084,1,1),(4419,1,2),(4324,1,3),(4685,1,4),(4648,1,5),(4433,1,6),(4306,1,7),(4638,1,8),(4441,1,9),(4676,1,10),(4297,1,11),(4520,1,12),(2127,2,2),(4413,2,3),(4732,2,4),(4539,2,5),(4318,2,6),(4731,2,7),(4613,2,8),(4924,2,9),(4169,2,10),(3992,2,11),(4719,2,12),(2106,3,3),(4605,3,4),(4448,3,5),(4313,3,6),(4484,3,7),(4752,3,8),(4443,3,9),(4774,3,10),(4275,3,11),(4432,3,12),(0xdb7fa,3,34),(0x73875,3,37),(96282,3,39),(0xedfd2,3,45),(0x26f98e,3,46),(0x208a9c,3,50),(20749,3,54),(0x35aa1,3,55),(0x2fb09d,3,56),(2065,4,4),(4684,4,5),(4587,4,6),(4673,4,7),(4461,4,8),(4170,4,9),(4685,4,10),(5030,4,11),(4283,4,12),(2338,5,5),(4180,5,6),(4664,5,7),(4154,5,8),(5182,5,9),(3868,5,10),(4223,5,11),(5125,5,12),(2408,6,6),(4311,6,7),(4535,6,8),(4027,6,9),(4967,6,10),(4696,6,11),(4116,6,12),(1932,7,7),(4578,7,8),(4849,7,9),(4488,7,10),(4309,7,11),(4884,7,12),(0xcd322,7,34),(2214,8,8),(4401,8,9),(4588,8,10),(4595,8,11),(4686,8,12),(2137,9,9),(4601,9,10),(4864,9,11),(4639,9,12),(2147,10,10),(4313,10,11),(4236,10,12),(2051,11,11),(4433,11,12),(0x6aa94,11,46),(55306,11,57),(2206,12,12),(3443,13,47),(0xea99e,14,35),(29954,16,46),(0x5086e,18,35),(8960,18,43),(0x27465,18,55),(63115,18,57),(54070,23,35),(316,23,43),(0x13b884,24,34),(31018,24,39),(45627,24,53),(0x1e982,24,56),(0xe8974,24,57),(0x3c15b,31,34),(0x2b5fa,31,46),(11842,31,55),(74485,34,39),(56454,34,54),(0x240b2e,34,57),(0x301e52,35,36),(70504,35,37),(0x1b74ef,35,48),(0x28382b,35,49),(0x12de7f,35,54),(0xdef93,35,57),(16009,36,43),(12189,38,49),(3333,38,54),(52046,39,46),(26595,39,55),(20523,39,57),(0x2ad96,40,57),(18610,43,47),(24901,43,49),(46268,43,54),(53958,43,56),(48473,44,57),(89918,45,57),(0x1005c8,46,46),(0x3c1d2,46,55),(0x1e56c,47,53),(0x14a43d,47,56),(16957,48,56),(95325,49,53),(0x2473c,52,56),(0x32a9f,54,55),(0x63866,54,56),(0x191aae,56,57),(0xf9f7d,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(862,![10,-4,9,6,9,-20,-20,4,-22,-12,13,4,40]),(467,![34,14,-10,1,-8,-2,0,40,-6,-4,-13,5,-9]),(769,![11,-25,3,-29,4,25,-40,12,23,-30,30,-11,-16]),(39,![12,-3,-23,-40,9,11,2,-9,-15,25,-3,-1,13]),(0x18c3f,![2,0,-1,-1,4,-2,1,-3,1,-3,-2,3,-2]),(13663,![1,-2,-1,1,2,-1,2,0,0,0,0,-4,0]),(86918,![3,2,0,2,0,-1,-2,2,-4,-2,0,1,3]),(94503,![2,-1,-1,-1,-2,1,0,4,0,0,3,-2,-1]),(1516,![14,12,-27,-40,-3,23,33,-14,-35,23,-13,26,-4]),(979,![32,-3,-19,-4,29,-25,-2,-3,7,28,-21,-40,6]),(3199,![30,4,-10,13,-4,-38,40,-15,10,-28,25,10,-31])]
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
theorem conclusion : AffineWireTree.Solves t812 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N812

namespace W113Vega13.C04.N814
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t814
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t814.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1a891,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1931012b01261907012e020704]⟩,⟨2,0x1b562,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x1dffe,0x110001000112,[.raw 2 0x35fdfd7 8 0x12e020131020704]⟩,⟨2,22814,0x110011000211,[.raw 2 0x35f5ff5 13 0x12e0207041931012b01261907]⟩,⟨2,712,0x110011001211,[.raw 2 0x35f5f75 36 0x12e02070203067d3a643902c5347d2f02c52d0a2b012a032701265a1828160a1404bf19]⟩,⟨2,51196,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,74622,0x2110110101100,[.raw 2 0x35d775f 10 0x1380136012e06013002]⟩,⟨2,63462,0x1001100111002,[.raw 2 0x1f5f57f 8 0x13102012e020704]⟩,⟨2,9327,0x1001010101120,[.raw 2 0x1f7775f 23 0x1390203041e371e351e2f1e2e01293c240a210c1d7311]⟩,⟨2,31724,0x121101010001,[.raw 2 0x375ddfd 8 0x134020132020304]⟩,⟨2,39835,0x1010010200110,[.raw 2 0x1df7fd7 10 0x132020138012e012806]⟩,⟨2,0x1a1ee,0x1002010100110,[.raw 2 0x1ff77d7 8 0x139020134020304]⟩,⟨2,5321,0x1020010100110,[.raw 2 0x1ff77d7 8 0x132020134020304]⟩,⟨2,28433,0x1002010101110,[.raw 2 0x1ff7757 8 0x139020304013402]⟩,⟨2,3694,0x1020010101110,[.raw 2 0x1ff7757 8 0x132020304013402]⟩,⟨2,0x1e765,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x1300201380136012e06]⟩,⟨2,76291,0x2101001010011,[.raw 2 0x377ddf5 10 0x1380130012e06013602]⟩,⟨2,17268,0x1000200110100,[.raw 2 0x1fff5df 8 0x12d020133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t814.length) := [(3374,0,0),(5076,0,1),(4096,0,2),(5959,0,3),(6206,0,4),(4190,0,5),(6666,0,6),(5099,0,7),(4378,0,8),(3991,0,9),(5028,0,10),(5366,0,11),(4294,0,12),(2827,1,1),(6222,1,2),(5348,1,3),(4382,1,4),(4647,1,5),(3506,1,6),(6883,1,7),(3939,1,8),(4227,1,9),(5708,1,10),(5000,1,11),(6366,1,12),(3273,2,2),(5356,2,3),(2220,2,4),(5680,2,5),(4286,2,6),(6481,2,7),(5796,2,8),(5525,2,9),(5358,2,10),(4446,2,11),(4164,2,12),(3076,3,3),(5222,3,4),(4872,3,5),(5629,3,6),(4499,3,7),(4556,3,8),(4028,3,9),(4890,3,10),(5644,3,11),(3970,3,12),(0x6fac5,3,14),(0x92f7d,3,16),(0x2b25d2,3,36),(0x392a6,3,37),(19924,3,41),(3196,3,42),(0x5d3b7,3,45),(0xf4e9b,3,48),(0x6fd69,3,50),(0x2fb513,3,54),(3165,4,4),(5498,4,5),(7426,4,6),(2935,4,7),(5366,4,8),(6779,4,9),(4394,4,10),(5000,4,11),(3996,4,12),(2588,5,5),(4734,5,6),(3027,5,7),(4703,5,8),(4973,5,9),(4635,5,10),(5705,5,11),(5892,5,12),(2564,6,6),(5322,6,7),(4288,6,8),(4285,6,9),(5604,6,10),(3596,6,11),(5430,6,12),(3554,7,7),(5162,7,8),(4458,7,9),(6389,7,10),(4891,7,11),(4519,7,12),(0x2c9f79,7,34),(9314,7,43),(0x135812,7,48),(3255,8,8),(3839,8,9),(6371,8,10),(5071,8,11),(4716,8,12),(2443,9,9),(4141,9,10),(4617,9,11),(7503,9,12),(2423,10,10),(5778,10,11),(3452,10,12),(3569,11,11),(5256,11,12),(0x24c1e5,11,46),(2730,12,12),(0xe11ea,14,35),(34159,18,55),(0xb94bf,23,35),(0x1f426,23,53),(47187,24,35),(0xb38b7,24,50),(52327,24,53),(0x29712,24,54),(0x13a7ba,24,58),(0x38fb3,31,35),(92407,31,55),(12248,34,38),(0xce73e,34,54),(0x14dbaf,35,48),(0x6a76b,35,49),(0x8aada,35,52),(0x27dfc5,35,54),(0x2f7f0d,35,58),(0x108592,36,46),(0x8d9d3,36,52),(0x2fe0e,37,55),(4836,38,55),(0x6ed21,40,58),(17604,43,54),(2868,43,56),(70395,46,46),(0x1cbea1,46,50),(0x1ba25,46,55),(0x12ff98,46,57),(0x118f3d,46,58),(0x1a050,47,53),(0x29e85,47,57),(0x333a9,48,48),(0x3275f,48,56),(0x2d4d7,48,57),(0x20263,50,58),(26663,52,53),(0x8c009,53,58),(0x187c99,54,55),(0x71e7f,54,57),(0xd1d91,55,58),(53956,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(171,![7,12,-4,0,2,16,18,6,16,-21,-40,0,-27]),(263,![12,0,30,2,31,-21,-24,2,-21,-40,-25,22,29]),(1451,![2,0,2,0,-3,2,-4,1,1,-1,2,2,-2]),(1281,![18,-19,-37,2,29,0,4,-27,12,1,10,40,-7]),(33012,![1,0,0,-1,0,2,0,0,2,0,-2,-1,-4]),(577,![6,1,0,-9,-1,17,0,-3,25,2,-17,-6,-40]),(263,![17,33,-31,3,-22,-13,29,5,-4,40,-20,27,2]),(835,![8,-21,-16,-1,30,-5,28,2,-10,17,-8,-40,2]),(941,![21,0,5,40,12,3,17,-32,-24,-25,-7,16,-18]),(70,![12,1,-9,3,-20,3,-37,4,0,20,40,5,17]),(296,![22,37,3,9,-5,-21,-5,17,-40,3,-34,33,34]),(67,![40,7,-37,-1,10,0,12,13,3,30,-11,-29,-14]),(421,![25,21,17,11,-23,-34,14,39,13,-37,31,4,-40]),(249,![5,-19,13,0,25,18,8,-14,29,-36,-32,-16,-40]),(930,![32,9,-40,0,20,-10,36,0,-10,9,-17,0,-1]),(465,![6,37,23,0,-30,-39,30,-40,0,-24,17,38,-33]),(41,![7,17,22,0,-5,16,-2,-19,-40,-2,-29,-15,12])]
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
theorem conclusion : AffineWireTree.Solves t814 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N814

namespace W113Vega13.C04.N815
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t815
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t815.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4e64595,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x7fee53f,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1931012b01261907012e020704]⟩,⟨2,0x4b8eb30,0x110011000211,[.raw 2 0x35f5ff5 13 0x12e0207041931012b01261907]⟩,⟨2,0x34c8eb6,0x111011000211,[.raw 2 0x3575ff5 10 0x12e0209020706012c02]⟩,⟨2,0x5e7ec9a,0x2110110101100,[.raw 2 0x35d775f 10 0x1380136012e06013002]⟩,⟨2,0x170b5f,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13902013402240223020308]⟩,⟨2,0xaba54f,0x1001010100120,[.raw 2 0x1f777df 23 0x13902053714350f310a2e0a230221041f0217020d1e13]⟩,⟨2,0x2605756,0x1001010101120,[.raw 2 0x1f7775f 23 0x1390203041e371e351e2f1e2e01293c240a210c1d7311]⟩,⟨2,0x36f4c1b,0x1001100111002,[.raw 2 0x1f5f57f 8 0x13102012e020704]⟩,⟨2,0x3b99cd6,0x110011000112,[.raw 2 0x35f5fd7 8 0x12e020704013102]⟩,⟨2,0x1b469c9,0x1010010200110,[.raw 2 0x1df7fd7 10 0x132020138012e012806]⟩,⟨2,0x22c8f22,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1380132012e06012802]⟩,⟨2,0xe232b6,0x121101010001,[.raw 2 0x375ddfd 8 0x134020132020304]⟩,⟨2,0x47d792,0x1000200111100,[.raw 2 0x1fff55f 6 0x12c02013302]⟩,⟨2,0x49e6849,0x1002010100110,[.raw 2 0x1ff77d7 8 0x139020134020304]⟩,⟨2,0x1587aa3,0x1020010101110,[.raw 2 0x1ff7757 8 0x132020304013402]⟩,⟨2,0x3edbaae,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x1300201380136012e06]⟩,⟨2,0x78ca6eb,0x2101001010011,[.raw 2 0x377ddf5 10 0x1380130012e06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t815.length) := [(0x6d855,0,0),(0xdb32c,0,1),(0xdb649,0,2),(0xdb534,0,3),(0xdb546,0,4),(0xdb7d2,0,5),(0xdb1c3,0,6),(0xdb52c,0,7),(0xdba01,0,8),(0xdb5b5,0,9),(0xdb6d5,0,10),(0xdb803,0,11),(0xdb615,0,12),(0x6d65a,1,1),(0xdb163,1,2),(0xdb4e6,1,3),(0xdb90e,1,4),(0xdb9e2,1,5),(0xdb6b3,1,6),(0xdb6a6,1,7),(0xdbdaf,1,8),(0xdb7db,1,9),(0xdb5b1,1,10),(0xdb1e7,1,11),(0xdb291,1,12),(0x6d934,2,2),(0xdb5c0,2,3),(0xdba89,2,4),(0xdb613,2,5),(0xdb74a,2,6),(0xdb60f,2,7),(0xdb654,2,8),(0xdb71e,2,9),(0xdb3ea,2,10),(0xdb380,2,11),(0xdb69c,2,12),(0x1952e3a0,3,3),(0xdb51e,3,4),(0xdb663,3,5),(0xdb5a5,3,6),(0xdb5e6,3,7),(0xdb60f,3,8),(0xdb624,3,9),(0xdb5eb,3,10),(0xdb387,3,11),(0xdb587,3,12),(0xcde10a9,3,13),(0x59c89cc,3,15),(0x104c295dd,3,36),(0x1674db2,3,38),(0x48e1b684,3,44),(0x79b6d818,3,47),(0x2e00603,3,53),(0x101d9ea91,3,54),(0x14064928,3,55),(0x221f34a1,3,56),(0x6d6d6,4,4),(0xdb59e,4,5),(0xdb453,4,6),(0xdb76a,4,7),(0xdb57f,4,8),(0xdb111,4,9),(0xdbc9f,4,10),(0xdb60d,4,11),(0xdb1a3,4,12),(0x6d9b3,5,5),(0xdb629,5,6),(0xdb514,5,7),(0xdb1be,5,8),(0xdb4cc,5,9),(0xdb3a1,5,10),(0xdb71d,5,11),(0xdb709,5,12),(0x6d7d0,6,6),(0xdb84b,6,7),(0xdb718,6,8),(0xdb436,6,9),(0xdb6dc,6,10),(0xdb7a6,6,11),(0xdb8a6,6,12),(0x6d722,7,7),(0xdb389,7,8),(0xdb80d,7,9),(0xdb0cf,7,10),(0xdb9d9,7,11),(0xdb601,7,12),(0x374b49d9,7,46),(0xd45f2ea2,7,49),(0x6d783,8,8),(0xdb527,8,9),(0xdb10a,8,10),(0xdb752,8,11),(0xdb77c,8,12),(0x6da97,9,9),(0xdb960,9,10),(0xdb672,9,11),(0xdb4d0,9,12),(0x6d6b1,10,10),(0xdb78a,10,11),(0xdbb36,10,12),(0x6d664,11,11),(0xdb38e,11,12),(0x3297a590,11,46),(0xe462bd0,11,48),(0x4179d684,11,58),(0x6d845,12,12),(0x85aebd,13,57),(0x3511b292,14,35),(0x1ede552,16,58),(0x2a7a8dd8,18,35),(0x145ae0c,18,53),(0x2965a7a,18,55),(0x74e719c,24,34),(0x39241ea,24,35),(0x26e1ec41,24,50),(0x8348996,24,53),(0x2b93664,24,54),(0x86fe77b,31,55),(0x12b890b,34,38),(0x2edacf01,34,54),(0x4c0d254c,34,56),(0xdd3ceb7,35,36),(0x4502343,35,45),(0x3a07a7b4,35,48),(0x2044b8ba,35,49),(0x63efa4e5,35,54),(0xa9c3d91f,36,46),(0x305310d,36,58),(0x5a3d1d,39,55),(0x71c9c7,43,47),(0x2972b40,43,54),(0x3d35376,43,56),(0x20269a2b,46,48),(0x359526de,46,50),(0x102b071d,46,55),(0x35c4c0f,46,57),(0x2be8e4a,47,53),(0x121cda99,47,56),(0x3d6722b,48,58),(0x9c3d65,49,53),(0x2f18aa58,49,56),(0x10d3584f,49,57),(0x27dfdf0,51,58),(0xc333cd9,52,56),(0x1ac19fc7,53,56),(0x53cd4f76,54,55),(0x1ce84851,54,57),(0x1049e189,56,58),(0x3f390bd1,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xc7eaa,![26,0,-13,0,27,-3,22,-20,-12,4,-40,-3,-3]),(0xd0684,![4,40,-3,0,-29,-12,22,25,-39,21,-5,19,11]),(0x29753,![8,-12,13,0,13,-9,-21,0,-30,-17,12,26,40]),(0x57c30,![22,11,-40,0,3,-27,32,32,-27,31,20,-19,20]),(0x13d0cb,![6,-13,6,0,-15,7,-17,40,12,-23,34,-18,-10]),(0x2d5df0,![14,39,24,0,-40,-12,12,-11,-24,-13,15,13,-18]),(0x87a00,![0,35,10,5,5,-20,-24,7,-34,-4,-15,20,40]),(0x1b028,![8,17,-10,3,17,1,22,-24,3,-14,-40,6,-14]),(0x2b78eb,![20,12,-8,-9,-3,-8,16,14,-17,14,-3,-40,2]),(0x10839c,![31,20,3,-2,-22,-38,26,1,-6,-22,40,32,-28]),(0x308eae9,![2,0,-2,-1,0,1,2,-2,3,2,-3,-1,-4]),(0x1abb1,![25,4,-25,-12,-4,15,17,-18,34,21,-31,-10,-40]),(0x2477a,![1,-25,9,2,16,17,-12,1,19,-40,3,12,-18]),(0x3f331,![40,13,-21,39,21,-29,40,6,-27,-23,1,28,-14])]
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
theorem conclusion : AffineWireTree.Solves t815 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N815

namespace W113Vega13.C04.N817
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t817
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t817.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1badb,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x277bc,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1931012b01261907012e020704]⟩,⟨2,36368,0x2010110101100,[.raw 2 0x3dd775f 8 0x136020130020b04]⟩,⟨2,66659,0x2110110101100,[.raw 2 0x35d775f 8 0x136020b04013002]⟩,⟨2,15787,0x111011000211,[.raw 2 0x3575ff5 10 0x12e0209020706012c02]⟩,⟨2,66680,0x110011000211,[.raw 2 0x35f5ff5 13 0x12e0207041931012b01261907]⟩,⟨2,8607,0x111211000011,[.raw 2 0x3575ff5 6 0x13302012c02]⟩,⟨2,5604,0x100100121100,[.raw 2 0x37df75f 23 0x1390203040a3805350532021d041804170216080d1411]⟩,⟨2,66778,0x110110101120,[.raw 2 0x35d775f 30 0x193919386437032b0527032602de221e1f1e1e320701fa03029317013002]⟩,⟨2,44703,0x1001001010021,[.raw 2 0x1f7ddfd 30 0x13002193919386437032b0527032602de221e1f1e1e320701fa03029317]⟩,⟨2,59401,0x1101102111000,[.raw 2 0x175f57f 14 0x139013001250403080138020704]⟩,⟨2,45715,0x1001001020011,[.raw 2 0x1f7dff5 27 0x130020a3905381437012614230a220220041f041802161e031e17]⟩,⟨2,69616,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020b04013602]⟩,⟨2,75812,0x121101010001,[.raw 2 0x375ddfd 8 0x134020132020304]⟩,⟨2,19516,0x1001002010011,[.raw 2 0x1f7fdf5 14 0x13002013901380125020704030a]⟩,⟨2,28147,0x110110201110,[.raw 2 0x35d7f57 30 0x193919386437032b0527032602de221e1f1e1e320701fa03029317012f02]⟩,⟨2,59128,0x1010010201110,[.raw 2 0x1df7f57 17 0x13202030401390133012f0128020b020b]⟩,⟨2,56382,0x1110010200110,[.raw 2 0x15f7fd7 8 0x132020b04012802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t817.length) := [(9504,0,0),(18554,0,1),(20543,0,2),(19117,0,3),(19728,0,4),(20661,0,5),(18577,0,6),(19322,0,7),(18606,0,8),(18307,0,9),(16548,0,10),(20028,0,11),(18414,0,12),(9661,1,1),(18548,1,2),(19076,1,3),(18953,1,4),(19507,1,5),(19571,1,6),(20655,1,7),(20970,1,8),(18624,1,9),(18708,1,10),(19060,1,11),(17787,1,12),(8723,2,2),(19145,2,3),(19646,2,4),(18436,2,5),(20295,2,6),(20849,2,7),(19278,2,8),(20089,2,9),(20015,2,10),(18619,2,11),(18737,2,12),(9563,3,3),(19150,3,4),(19132,3,5),(19137,3,6),(19144,3,7),(19127,3,8),(19166,3,9),(19126,3,10),(0x38c92d,3,11),(0x2ea6a0,3,12),(0x1f585,3,15),(0x197d73,3,16),(0xc5ac3,3,18),(0x37f43,3,24),(0x7f1eb,3,31),(0x8a40f2,3,36),(63250,3,38),(0x43c4ec,3,52),(0x64b31,3,53),(0x2288e9,3,54),(54131,3,55),(9752,4,4),(19265,4,5),(19788,4,6),(16322,4,7),(17611,4,8),(20161,4,9),(18094,4,10),(17322,4,11),(19551,4,12),(9240,5,5),(19393,5,6),(20104,5,7),(18160,5,8),(19196,5,9),(19230,5,10),(19425,5,11),(19620,5,12),(8554,6,6),(19284,6,7),(17596,6,8),(17971,6,9),(17943,6,10),(20745,6,11),(21028,6,12),(9464,7,7),(19341,7,8),(17523,7,9),(18738,7,10),(20950,7,11),(17293,7,12),(0xbab62,7,18),(56885,7,31),(51515,7,39),(0x1fcef1,7,49),(0x1629f1,7,54),(0x3aedbd,7,56),(9093,8,8),(18314,8,9),(21625,8,10),(20666,8,11),(21052,8,12),(9532,9,9),(18365,9,10),(19251,9,11),(20568,9,12),(0x22000,9,23),(0x471b4,9,24),(0x1ab52,9,49),(10559,10,10),(20280,10,11),(18618,10,12),(8807,11,11),(16832,11,12),(0x25f177,11,56),(0x1756d7,11,57),(8558,12,12),(0x7e053,18,35),(34380,18,55),(0x2c100,23,35),(0x2828b,24,24),(48771,24,28),(0xb25c3,24,34),(0xe19cd,24,35),(1087,24,38),(2305,24,39),(0x46636,24,53),(0x2bf48,31,34),(0x9f198,31,35),(49258,31,55),(0x692d0,31,56),(13231,34,38),(20476,34,39),(0x9ef3a,34,54),(0x142936,34,56),(0x97cca,35,36),(29713,35,39),(0x12e0d0,35,49),(0xe917b,36,56),(0x388350,36,57),(12308,37,43),(3978,37,55),(28728,37,57),(48670,39,56),(44918,39,57),(16327,43,54),(82901,49,53),(0x292f2,49,56),(0xc57d0,49,57),(8203,52,55),(0x14f9af,52,57),(0x1c031,53,57),(0xd8ad9,54,55),(0x2aa78,54,56),(0x2f45d,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(211,![9,8,15,0,4,-16,-32,-6,-24,-19,1,26,40]),(1290,![14,20,-3,0,-1,10,14,13,-17,-6,-40,10,-7]),(5,![23,-21,40,0,-31,11,2,-2,-22,4,9,-5,-16]),(1298,![11,-34,-1,0,40,-3,11,-38,-22,26,-26,-21,16]),(29309,![3,-1,0,0,2,-3,2,-3,1,-3,1,4,-4]),(287,![40,13,-32,0,-5,-24,17,21,-23,16,31,-18,13]),(319,![40,-7,10,0,-4,12,4,28,-19,-11,-19,11,-18]),(1645,![12,-32,-18,0,13,-6,28,10,40,14,0,-31,-29]),(1816,![12,0,-4,0,37,4,-4,-26,-29,16,-40,-37,17]),(1404,![10,10,-22,0,12,-14,20,-22,2,9,-11,40,-9]),(1133,![11,11,21,0,-36,6,18,-40,-4,1,2,-16,-22])]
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
theorem conclusion : AffineWireTree.Solves t817 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N817

namespace W113Vega13.C04.N819
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t819
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t819.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,68533,0x110011000211,[.raw 2 0x35f5ff5 13 0x12e0207041931012b01261907]⟩,⟨2,0x200e5,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,22326,0x111211000011,[.raw 2 0x3575ff5 6 0x13302012c02]⟩,⟨2,0x2543b,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1931012b01261907012e020704]⟩,⟨2,25830,0x2111011001011,[.raw 2 0x3575f75 8 0x139020b04012d02]⟩,⟨2,85227,0x110110101120,[.raw 2 0x35d775f 23 0x143a0538143701270a22061e06160a070a032813013002]⟩,⟨2,50268,0x2110110101100,[.raw 2 0x35d775f 8 0x136020b04013002]⟩,⟨2,60735,0x1101102111000,[.raw 2 0x175f57f 14 0x13a013001250203080138020704]⟩,⟨2,90886,0x1001001020011,[.raw 2 0x1f7dff5 34 0x13002553a1e380182370a3606260182230620121f041e041c16181216280301b91b]⟩,⟨2,28816,0x110110201110,[.raw 2 0x35d7f57 23 0x143a0538143701270a22061e06160a070a032813012f02]⟩,⟨2,83175,0x121101010001,[.raw 2 0x375ddfd 8 0x134020132020304]⟩,⟨2,0x1a275,0x1010010201110,[.raw 2 0x1df7f57 12 0x132020304013a0133012f06]⟩,⟨2,12815,0x1020010101110,[.raw 2 0x1ff7757 8 0x132020304013402]⟩,⟨2,25063,0x1001002010011,[.raw 2 0x1f7fdf5 14 0x13002013a01380125020702030a]⟩,⟨2,55263,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020b04013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t819.length) := [(7752,0,0),(13127,0,1),(12235,0,2),(15213,0,3),(15662,0,4),(13356,0,5),(14899,0,6),(12577,0,7),(12946,0,8),(13980,0,9),(13036,0,10),(13308,0,11),(13432,0,12),(7421,1,1),(14702,1,2),(13244,1,3),(11931,1,4),(14134,1,5),(13054,1,6),(14604,1,7),(13574,1,8),(12652,1,9),(14419,1,10),(14981,1,11),(13885,1,12),(6265,2,2),(13176,2,3),(14065,2,4),(13629,2,5),(13462,2,6),(14166,2,7),(14933,2,8),(14048,2,9),(13477,2,10),(14335,2,11),(14335,2,12),(7751,3,3),(14437,3,4),(12674,3,5),(15216,3,6),(12696,3,7),(13242,3,8),(13461,3,9),(14001,3,10),(0x44b2cd,3,11),(12939,3,12),(0x2b8268,3,45),(0x7105d,3,49),(1218,3,52),(0x3f0a43,3,54),(7937,4,4),(13727,4,5),(13755,4,6),(12299,4,7),(11753,4,8),(14226,4,9),(12876,4,10),(11756,4,11),(14122,4,12),(7084,5,5),(13151,5,6),(13495,5,7),(13818,5,8),(14253,5,9),(13201,5,10),(13914,5,11),(14173,5,12),(7476,6,6),(12906,6,7),(13567,6,8),(13593,6,9),(14469,6,10),(13947,6,11),(12901,6,12),(7664,7,7),(15353,7,8),(13053,7,9),(14901,7,10),(14767,7,11),(13267,7,12),(0xf1df5,7,37),(21106,7,39),(0x1a0c1,7,46),(0x37a66c,7,49),(76211,7,52),(0x2cb0cd,7,54),(0x1800ca,7,56),(7555,8,8),(13377,8,9),(15093,8,10),(13788,8,11),(12661,8,12),(7394,9,9),(13247,9,10),(12251,9,11),(14016,9,12),(0x80f4b,9,23),(1726,9,49),(0x16c739,9,57),(7071,10,10),(14610,10,11),(12824,10,12),(7652,11,11),(13150,11,12),(0x189aa2,11,35),(0xf98da,11,56),(0x38cc14,11,57),(7454,12,12),(47413,12,57),(0x27021,15,58),(0x2a322,16,56),(0x8d251,16,58),(0x8b449,18,35),(0x5bc84,18,58),(7226,23,29),(27575,24,24),(0x281ee,24,34),(0xf2137,24,35),(0x4ed81,24,53),(0x1d14e,24,55),(0x4da19,24,57),(0x8283e,24,58),(0x1d354,31,34),(0x95cf2,31,35),(45299,31,55),(0x6da82,31,56),(41198,34,39),(0x11b5d6,34,54),(0x1b505d,34,56),(0xb617b,34,57),(0x177f42,35,36),(1282,35,39),(0xc69ae,35,49),(0xea2ff,36,56),(7758,37,43),(0xa49f9,37,58),(22385,38,57),(134,39,43),(50895,39,56),(45403,39,58),(16402,40,40),(124,42,58),(0xd2c05,45,58),(69388,48,48),(5787,48,53),(0x39ab3,49,53),(24281,49,55),(0x11430a,50,57),(6786,51,51),(0x1a093f,52,58),(0x79a81,53,57),(0xaaf0e,54,55),(60996,54,56),(0xb7b42,55,58),(0x6d0e0,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16575,![3,2,2,1,0,-1,-3,0,-4,-2,-2,4,4]),(354,![25,20,16,6,3,-14,-31,-2,-40,-25,-20,37,40]),(1085,![17,5,11,-7,-8,12,21,12,-10,5,-40,-1,-21]),(215,![12,-23,40,0,-32,3,-4,-5,-12,-1,23,-5,-7]),(998,![30,-29,-10,35,31,-16,25,-40,-23,13,-3,-16,2]),(3035,![18,16,-13,31,-15,-24,29,12,14,-31,25,40,-33]),(40267,![2,-4,0,0,2,-1,1,1,3,2,0,-4,-3]),(399,![22,-40,-5,0,17,-5,13,12,30,24,3,-38,-35]),(140,![25,-3,5,0,-40,33,30,-21,-12,19,-21,19,-23]),(976,![25,8,-19,0,40,6,-1,-12,-27,-2,-34,-10,6]),(670,![11,4,-22,0,12,-34,11,-22,22,11,6,40,-4])]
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
theorem conclusion : AffineWireTree.Solves t819 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N819

namespace W113Vega13.C04.N822
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t822
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t822.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x20d1a,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,55120,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12d020139020b04]⟩,⟨2,0x19306,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1931012b01261907012e020704]⟩,⟨2,34951,0x2111011000011,[.raw 2 0x3575ff5 8 0x13a020b04012c02]⟩,⟨2,7625,0x110011000211,[.raw 2 0x35f5ff5 13 0x12e0207041931012b01261907]⟩,⟨2,28513,0x111011000211,[.raw 2 0x3575ff5 10 0x12e0209020706012c02]⟩,⟨2,16874,0x2110110101100,[.raw 2 0x35d775f 8 0x136020b04013002]⟩,⟨2,26890,0x111211000011,[.raw 2 0x3575ff5 6 0x13302012c02]⟩,⟨2,87329,0x1001100111002,[.raw 2 0x1f5f57f 8 0x13102012e020704]⟩,⟨2,4041,0x110110100120,[.raw 2 0x35d77df 39 0x3a93c01e13b01c838058a3701963201e12e062a222706d222781e1e161e100adf190130020304]⟩,⟨2,76882,0x110110101120,[.raw 2 0x35d775f 23 0x143c053805370f3501272822061f061614032813013002]⟩,⟨2,61434,0x121101011001,[.raw 2 0x375dd7d 8 0x134020304013202]⟩,⟨2,0x18e3a,0x1001001020011,[.raw 2 0x1f7dff5 21 0x13002143c0538143701260a220620061632032811]⟩,⟨2,25341,0x1001001010021,[.raw 2 0x1f7ddfd 23 0x13002143c053805370f3501272822061f061614032813]⟩,⟨2,52761,0x110110201110,[.raw 2 0x35d7f57 23 0x143c053805370f3501272822061f061614032813012f02]⟩,⟨2,70156,0x1010010200110,[.raw 2 0x1df7fd7 8 0x132020128020b04]⟩,⟨2,51086,0x1110010200110,[.raw 2 0x15f7fd7 8 0x132020b04012802]⟩,⟨2,58406,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020b04013602]⟩,⟨2,3045,0x1020010101110,[.raw 2 0x1ff7757 8 0x132020304013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t822.length) := [(6542,0,0),(11566,0,1),(13017,0,2),(12760,0,3),(14101,0,4),(13770,0,5),(12406,0,6),(13237,0,7),(12025,0,8),(12698,0,9),(11075,0,10),(10943,0,11),(12939,0,12),(6512,1,1),(13383,1,2),(12699,1,3),(13123,1,4),(13582,1,5),(12076,1,6),(11719,1,7),(12605,1,8),(12074,1,9),(11865,1,10),(12801,1,11),(12967,1,12),(6586,2,2),(12744,2,3),(11330,2,4),(11681,2,5),(13314,2,6),(12296,2,7),(12593,2,8),(12607,2,9),(14354,2,10),(13778,2,11),(12620,2,12),(6366,3,3),(12767,3,4),(12754,3,5),(12715,3,6),(12740,3,7),(12764,3,8),(12716,3,9),(12750,3,10),(12755,3,11),(12705,3,12),(0xae02a,3,15),(0x144f39,3,18),(0x1ead86,3,36),(0x118470,3,37),(34742,3,39),(0x1fffc2,3,44),(0x6af51,3,51),(0xefae3,3,53),(0x285543,3,54),(0xe542c,3,55),(6707,4,4),(12166,4,5),(12953,4,6),(14076,4,7),(12089,4,8),(14011,4,9),(11714,4,10),(13210,4,11),(13728,4,12),(5943,5,5),(13912,5,6),(13023,5,7),(12210,5,8),(14379,5,9),(12405,5,10),(13122,5,11),(13250,5,12),(6370,6,6),(12526,6,7),(12528,6,8),(12550,6,9),(11791,6,10),(11881,6,11),(12217,6,12),(6144,7,7),(12941,7,8),(11521,7,9),(12844,7,10),(12424,7,11),(12664,7,12),(0x10ef94,7,34),(45287,7,39),(7320,8,8),(12110,8,9),(14378,8,10),(13207,8,11),(11737,8,12),(6013,9,9),(11209,9,10),(13223,9,11),(12635,9,12),(7741,10,10),(11570,10,11),(11376,10,12),(5586,11,11),(12956,11,12),(0x351451,11,35),(0x1f810e,11,46),(0x7e596,11,51),(0x89aa6,11,56),(6821,12,12),(0x18974,18,35),(80834,18,56),(0x4358a,18,59),(0x4f335,23,59),(806,24,24),(0x5f3a1,24,34),(0xfcfe5,24,35),(0x45c8a,24,57),(23610,24,58),(0x60a07,31,34),(0x45a84,31,35),(0x768c6,31,56),(65790,34,39),(33466,34,43),(58700,34,53),(0x14ff95,34,54),(0x158b51,34,56),(0x7f602,34,58),(0x9f4fc,35,36),(0x36741,35,48),(0x173f52,35,49),(0x286416,35,58),(21910,36,56),(0x2f81d,36,59),(0x60530,36,60),(1085,39,55),(56835,39,56),(51148,39,60),(27550,43,58),(57692,46,60),(92572,48,59),(65825,49,53),(72707,49,55),(0x53317,49,59),(0x11218c,49,60),(0x747f1,52,60),(0x58334,53,60),(0x83b0b,54,55),(38139,54,56),(0x92051,54,60),(0xbadae,56,58),(0x80efe,56,60),(0x8d6e6,57,57),(0x4af18,58,58),(51289,58,59),(0x4533e,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(996,![22,4,21,0,11,-7,-15,16,-40,-12,-17,1,29]),(255,![20,10,14,0,-34,29,37,-1,-8,-7,-40,5,-24]),(1194,![31,-40,-11,0,23,-2,15,14,2,13,-4,-32,-13]),(481,![24,-11,-30,0,29,13,8,-40,-6,-36,4,38,0]),(414,![13,-6,7,0,-22,1,1,16,-8,-27,40,-3,-12]),(847,![34,26,-34,0,-20,-40,30,10,-9,39,16,26,15]),(65310,![2,-2,-1,0,-1,1,4,2,2,1,-1,0,-4]),(944,![29,7,-32,0,24,14,12,0,-33,18,-40,10,22]),(867,![18,14,-1,0,-26,9,-1,22,-17,-22,16,40,-3]),(541,![12,-11,-36,0,39,-7,-24,32,40,-33,2,4,2])]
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
theorem conclusion : AffineWireTree.Solves t822 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N822

namespace W113Vega13.C04.N824
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t824
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t824.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1ee5d,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,73304,0x1110010001211,[.raw 2 0x15f7f75 8 0x13d02013b020604]⟩,⟨2,14249,0x111211000011,[.raw 2 0x3575ff5 6 0x13302012c02]⟩,⟨2,7929,0x111211001011,[.raw 2 0x3575f75 8 0x133020304012d02]⟩,⟨2,0x1a481,0x110011000211,[.raw 2 0x35f5ff5 13 0x12e0207041931012b01261907]⟩,⟨2,68507,0x1001100111002,[.raw 2 0x1f5f57f 8 0x13102012e020704]⟩,⟨2,0x29829,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1931012b01261907012e020704]⟩,⟨2,0x196e5,0x2110110101100,[.raw 2 0x35d775f 8 0x136020b04013002]⟩,⟨2,1944,0x1010010200110,[.raw 2 0x1df7fd7 8 0x132020128020b04]⟩,⟨2,90101,0x1110010200110,[.raw 2 0x15f7fd7 8 0x132020b04012802]⟩,⟨2,0x22c73,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x130020136020b04]⟩,⟨2,93118,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020b04013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t824.length) := [(1077,0,0),(3464,0,1),(1644,0,2),(2789,0,3),(3092,0,4),(3134,0,5),(3434,0,6),(2987,0,7),(3078,0,8),(4061,0,9),(2153,0,10),(2256,0,11),(3254,0,12),(1710,1,1),(1828,1,2),(2774,1,3),(3110,1,4),(3637,1,5),(4042,1,6),(2105,1,7),(3619,1,8),(3023,1,9),(1971,1,10),(3464,1,11),(1084,1,12),(1088,2,2),(3084,2,3),(3946,2,4),(2842,2,5),(2536,2,6),(1695,2,7),(2818,2,8),(4003,2,9),(3077,2,10),(3170,2,11),(3884,2,12),(1620,3,3),(3067,3,4),(2492,3,5),(2781,3,6),(1957,3,7),(2522,3,8),(2686,3,9),(2893,3,10),(3430,3,11),(2926,3,12),(0x5f932,3,15),(0x42e89,3,16),(0x96328,3,18),(0x211f5a,3,37),(32993,3,41),(0x2f8662,3,44),(0x2b923,3,45),(0x8556e,3,53),(0x269c9b,3,54),(0x1096f6,3,60),(0x2c666,3,61),(896,4,4),(2284,4,5),(2446,4,6),(3031,4,7),(2300,4,8),(1757,4,9),(3789,4,10),(3228,4,11),(2966,4,12),(1534,5,5),(3202,5,6),(3277,5,7),(3073,5,8),(2448,5,9),(2484,5,10),(2957,5,11),(2190,5,12),(1962,6,6),(3247,6,7),(3222,6,8),(2015,6,9),(1675,6,10),(2108,6,11),(2072,6,12),(1825,7,7),(3391,7,8),(4072,7,9),(3480,7,10),(1503,7,11),(2301,7,12),(0x4e2406,7,34),(0xdb788,7,54),(0x1e37eb,7,56),(0x450b69,7,60),(1547,8,8),(2512,8,9),(2450,8,10),(2783,8,11),(2208,8,12),(859,9,9),(3650,9,10),(2937,9,11),(2253,9,12),(1149,10,10),(1891,10,11),(4733,10,12),(1805,11,11),(3286,11,12),(0x4fc07,11,35),(38364,11,43),(0x6cd0d,11,53),(0x7b379,11,55),(0xcd5ce,11,56),(1394,12,12),(0x4bb764,12,35),(79328,13,34),(0x5fcf5,18,35),(154,18,43),(0x4ec65,18,55),(0x35527,23,59),(0x1bc2c,24,24),(0x1269eb,24,35),(0x214d5,24,53),(0x38082,24,55),(68284,24,59),(6285,27,35),(0x20ebc,31,55),(59642,31,56),(13809,34,38),(611,34,43),(0xa2d39,34,55),(0x72441,34,56),(0x10bff8,34,59),(0xf479b,34,61),(55483,35,39),(45115,35,42),(0x179c6e,35,48),(0x94bab,35,49),(0x77424,35,57),(0x94502,35,60),(0x24612,35,61),(17512,37,43),(0x2511f,37,59),(24550,39,55),(76582,39,59),(6205,39,60),(3349,40,56),(22342,43,54),(0x3e2c1,45,59),(0x36c4b,47,59),(0x579bd,49,59),(0x64f63,53,59),(0x126586,54,55),(0x44911,54,59),(0x4031d,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(406,![2,0,-1,0,-2,2,0,0,2,-1,3,1,-4]),(596,![3,4,7,3,4,-1,-6,-34,-10,-9,-2,40,3]),(93,![18,35,-30,-5,-6,13,40,0,13,16,-37,-4,-29]),(1781,![0,10,12,-7,-15,18,-16,3,18,-24,17,34,-40]),(102,![40,-5,3,20,26,-17,0,-14,-17,-23,-11,13,-10]),(543,![13,2,-17,-1,18,6,40,-8,6,-23,-25,-16,-17]),(4800,![16,34,3,-3,-40,-15,23,-3,-15,-7,11,9,0]),(580,![1,-4,6,5,-9,15,-15,6,15,-40,38,-12,-34]),(946,![13,-6,-9,-18,-7,0,4,40,0,13,4,-28,4]),(459,![40,6,-6,0,2,1,24,18,1,-1,-39,-22,-8]),(101,![36,-10,35,-1,-16,-4,-10,6,-4,-40,23,19,-40]),(1270,![9,-14,-19,-1,19,6,19,-40,6,7,4,10,-24]),(6268,![1,0,-2,0,3,0,3,0,0,1,-4,-3,0]),(1373,![11,2,-21,1,26,0,27,-2,0,13,-40,-26,0]),(1019,![12,-8,-21,-3,9,3,32,13,3,-11,11,40,-30]),(158,![27,-1,15,10,18,-12,-13,-1,-12,-40,-13,4,2]),(6964,![4,3,0,-1,-4,-3,3,1,-3,1,1,-1,1]),(1241,![7,-5,-2,-10,2,7,-11,40,7,-4,6,-20,-8])]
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
theorem conclusion : AffineWireTree.Solves t824 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N824

namespace W113Vega13.C04.N825
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t825
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t825.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x2ab6887278a2cae1e6418dec,0x111001000211,[.raw 2 0x357dff5 10 0x12e020904012c020704]⟩,⟨2,0xb55e4e8272d9c97512ee43b4,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x43d4af3362fdb0d33e9b8fc,0x1100100111200,[.raw 2 0x17df57f 14 0x12c020b04013b0139012e020708]⟩,⟨2,0x41d0e92e32daf48455615f70,0x10011000211,[.raw 2 0x3df5ff5 15 0x1380207041931012b0126320b1909]⟩,⟨2,0x33427f393aae6bcd660d5294,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12e020c020706013d020304]⟩,⟨2,0xad02eab548c207d26c262a4,0x1110012001111,[.raw 2 0x15f7f55 12 0x12e020c0207020308013d02]⟩,⟨2,0x1d427157c839f70b178fb454,0x2011011000011,[.raw 2 0x3d75ff5 8 0x13a02012c020b04]⟩,⟨2,0x1f4011445ea12d5455400d04,0x2111011000011,[.raw 2 0x3575ff5 8 0x13a020b04012c02]⟩,⟨2,0x7cfaeb5741d7a48006adcc90,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13d02012e020c0207020308]⟩,⟨2,0x5b6c9cfd287782e632f2c1bc,0x101102110000,[.raw 2 0x375f5ff 14 0x13d020b040139012e012c020708]⟩,⟨2,0x1862aca1cbb9cf7d2f7e0bc4,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x33be77e8d180b637c46dfe00,0x110012001111,[.raw 2 0x35f7f55 17 0x12e0207020306013d0130012c01250209]⟩,⟨2,0x42f4f33d45f8a5827fc61710,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12d020139020b04]⟩,⟨2,0x374995974ea23e20c00f9e44,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02013a020b04]⟩,⟨2,0x5f9c73bf29dfca91a3773d18,0x1101001010021,[.raw 2 0x177ddfd 25 0x130020b04193d193819371936012b01273222320764033213]⟩,⟨2,0x2973cfb4f3febc4ee61cbb2c,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1931012b01261907012e020704]⟩,⟨2,0x137882ca2105821484bfc484,0x100112110100,[.raw 2 0x37d75df 14 0x13d012e012c020b04070a013c02]⟩,⟨2,0x96f901b318887503bf88b80,0x110112101100,[.raw 2 0x35d775f 16 0x13d0136012e020b020702030c013002]⟩,⟨2,0x1db263a30d63ed86e58828a8,0x10110200110,[.raw 2 0x3dd7fd7 25 0x193d193819371936012b0127322232073211012f020b020306]⟩,⟨2,0x246061fb0500d207717a0c60,0x110110200110,[.raw 2 0x35d7fd7 25 0x193d19371936192e012b01273222320b32073213012f020304]⟩,⟨2,0x17dd75fe5ea92bbfff94ed44,0x121101011001,[.raw 2 0x375dd7d 8 0x134020304013202]⟩,⟨2,0x156680343209fec3618e986c,0x1010010200111,[.raw 2 0x1df7fd5 12 0x132020004013d020b020306]⟩,⟨2,0x605965e1252e5cdd50d6fd4c,0x1110010200111,[.raw 2 0x15f7fd5 12 0x132020b020006013d020304]⟩,⟨2,0x882b38c1ac79f006397439bc,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x130020136020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t825.length) := [(0x59c93a26dfc29ff47e947544,3,38),(0x559e2fb5423ebb057af2b68,3,39),(0x15146e4e20377f5572e05248,3,41),(0x41a6d7f90361b52bf66ae03e8,7,22),(0x448e4194e2f0053d6ef8bb00,7,39),(0xb403fb78b4cbb00cb4a15220,11,17),(0xc066ccec51729f155cf63230,11,43),(0x302b810fdf3092fc86cc6c28,13,13),(0x5309720b464fef34f2f10af0,14,35),(0xf13ce90d5cd7cd57b664a9d0,14,58),(0x212be496e481413d671492cd4,15,55),(0x1ac63e8d624365ed0490a2d2,16,55),(0x7853afa79c5be0d469682e70,16,59),(0x1d727029484023ce1e26108,18,18),(0xa5a88e000395b78a86dc89d8,18,55),(0x245a2010178e0ab2b5e3fb400,20,34),(0x4e2ceede2e3e4de12632c80,22,34),(0x39536f9bba1d332f4ce6168,22,35),(0x4c8c3a7689797503457e9d1c,22,58),(0x12f260c14c2b2a11487cbf89e,23,55),(0x107179744ad44c83fd0e124d4,23,61),(0x49d1d01e8c972c69fa390a08,24,24),(0x12d8178fd2336828d5223fcbc,24,50),(0x422f9be46f7d6748a73b9198,25,49),(0x79777cb5f8bb74631eb36424,25,60),(0x562c6bc72a1dad3f3a75fd2c,26,60),(0xfe73ea354bb82772a43aabe0,27,35),(0xb2e238ca37d695133a7a9a5c,27,56),(0xf575557a2e24c262770a8e88,28,34),(0x19f260dffe76bc5f045371b8,28,61),(0x1d10366d758489c211ef8cb00,29,35),(0x7871ee23687abcffff599ed0,29,46),(0x5eefdb7277b57f6a14c9910,30,60),(0xad7393dbbdb72dc48ac73b0,31,39),(0x10ac57c764f0bf37344bce6ec,31,51),(0xe72e5c6a32747cd8c64a3072,31,55),(0xe2d0ccad012f8824cd346128,31,56),(0xd33c647590daf666825afb60,31,60),(0xc9e0c5d3953d8a934e53948,31,61),(0x2e5ac15851aa3da06027aa9c,32,49),(0xbb3af4fdcc65d2d1eff1108,32,55),(0xd77cd9bb756c8da5ba2c67da,33,55),(0x43b928858de034ef2c74e348,34,41),(0x11bb9879da558aee28a84084,34,42),(0x47c5f2dd5503d34713ad61f0,35,42),(0x1ea0167088b985d5c78084b90,35,49),(0x273f728b9e06c219781056dc,36,43),(0x1eab454a5a279b7034ddd036,38,60),(0xc88e314cda51ac2a6a3096,39,43),(0x2eb7697018d6b992e58e7836,39,46),(0x318ad0e7ccf2f724dd811ff4,39,59),(0xfff0eba55e097952b437fa9,41,55),(0x1aaadfb4a5bba8c9e1cca434,41,56),(0x255ea2a78829cb91b2e84f42,42,55),(0x9a8920e8da15d98f5662ade,42,56),(0x10ea93e4c74aaf601eaf7f2,43,43),(0xd70d0d794a54c9e61487306,43,49),(0x2e560f9ab4d8cdd4d6695ae8,43,54),(0x1e845621f6ff42882e4d9e46,43,58),(0xe9f76183c3c8eee7d22bf6e,43,60),(0xe92f5c18b191216c38f687ea,44,44),(0x12133dea2f827429137c8fcdd,45,55),(0x10b397b067acbad23c8806c26,47,48),(0x1f19c55030056b72e41a28ad6,48,48),(0x28299f382c8e73d6861be6b7a,51,56),(0xe0c0d04736ee851273e0a828,57,57),(0x15fd098354edcc60417f3058c,57,58),(0x64ae75305dabd1e44dcdaacf6,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t825 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N825

namespace W113Vega13.C04.N826
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t826
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t826.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x63f0c44,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x3d991cd,0x1000200111100,[.raw 2 0x1fff55f 6 0x12c02013302]⟩,⟨2,0x8e99a24,0x110011000211,[.raw 2 0x35f5ff5 13 0x12e0207041931012b01261907]⟩,⟨2,0x1eeb2f0,0x111211000011,[.raw 2 0x3575ff5 6 0x13302012c02]⟩,⟨2,0xa8b435,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02013a020b04]⟩,⟨2,0x9895367,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1931012b01261907012e020704]⟩,⟨2,0x203521f,0x1000200110100,[.raw 2 0x1fff5df 8 0x12d020133020304]⟩,⟨2,0x12622a3,0x2111011000011,[.raw 2 0x3575ff5 8 0x13a020b04012c02]⟩,⟨2,0x2d88a9d,0x2110110101100,[.raw 2 0x35d775f 8 0x136020b04013002]⟩,⟨2,0x5a113d2,0x1110010200110,[.raw 2 0x15f7fd7 8 0x132020b04012802]⟩,⟨2,0x312c337,0x1020010101110,[.raw 2 0x1ff7757 8 0x132020304013402]⟩,⟨2,0x6d6e0f4,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x130020136020b04]⟩,⟨2,0x5007fff,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020b04013602]⟩,⟨2,0x133a1db,0x1001100111002,[.raw 2 0x1f5f57f 8 0x13102012e020704]⟩,⟨2,0xb6fe09,0x121101010001,[.raw 2 0x375ddfd 8 0x134020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t826.length) := [(0x9cff9,0,0),(0x13a7a9,0,1),(0x13a76f,0,2),(0x13a337,0,3),(0x13a2ea,0,4),(0x13a2b6,0,5),(0x13a456,0,6),(0x13a59d,0,7),(0x139edd,0,8),(0x13a13d,0,9),(0x13a1d3,0,10),(0x139ffa,0,11),(0x13ac95,0,12),(0x9d218,1,1),(0x13a4ae,1,2),(0x13a474,1,3),(0x13a36d,1,4),(0x13a28b,1,5),(0x13a2af,1,6),(0x13a740,1,7),(0x13a2d0,1,8),(0x13a256,1,9),(0x13a61a,1,10),(0x139fc1,1,11),(0x13a52e,1,12),(0x9d1bb,2,2),(0x13a5f6,2,3),(0x13a1e3,2,4),(0x13a4cb,2,5),(0x13a343,2,6),(0x13a546,2,7),(0x13a4a4,2,8),(0x13ac06,2,9),(0x13a532,2,10),(0x13a549,2,11),(0x13a188,2,12),(0x9d11f,3,3),(0x13a319,3,4),(0x13a4ec,3,5),(0x13a4d3,3,6),(0x13a2ac,3,7),(0x13a3e9,3,8),(0x13a37c,3,9),(0x13a46e,3,10),(0x13a721,3,11),(0x13a3c4,3,12),(0x18269552,3,24),(0x5144da3d,3,37),(0x29fc39b,3,38),(0x83873504,3,45),(0x31e19497,3,49),(0x2f17649b,3,53),(0x799d2b76,3,54),(0x2fa028fa,3,55),(0xc7c8961,3,58),(0x7f422c47,3,59),(0x9d6b6,4,4),(0x13a32b,4,5),(0x13a832,4,6),(0x13a039,4,7),(0x13a428,4,8),(0x13a077,4,9),(0x139e4f,4,10),(0x13a4da,4,11),(0x13a4b3,4,12),(0x9d194,5,5),(0x13a29c,5,6),(0x13a774,5,7),(0x13ac30,5,8),(0x13a8ea,5,9),(0x13a5d3,5,10),(0x13a1f4,5,11),(0x13a032,5,12),(0x9d16a,6,6),(0x13a82a,6,7),(0x139f39,6,8),(0x13997b,6,9),(0x13a2ed,6,10),(0x13a00e,6,11),(0x13af2b,6,12),(0x9ce11,7,7),(0x13a144,7,8),(0x13a3c6,7,9),(0x13a560,7,10),(0x13ad95,7,11),(0x139f46,7,12),(0x84e2de,7,28),(0x146c4fd19,7,34),(0x2bc10ec,7,39),(0x242b74b6,7,40),(0x2ffff8af,7,49),(0xa24fd40b,7,56),(0x301410f7,7,57),(0x20e271ec,7,58),(0xa3eb0715,7,59),(0x9d336,8,8),(0x13a783,8,9),(0x13a6a2,8,10),(0x13ace5,8,11),(0x13a11b,8,12),(0x9cf32,9,9),(0x13ac62,9,10),(0x13aa39,9,11),(0x139f28,9,12),(0x1fca022b,9,59),(0x9d321,10,10),(0x13a577,10,11),(0x13a318,10,12),(0x9cddb,11,11),(0x13a553,11,12),(0x8e56f0e6,11,34),(0x58474b1a,11,53),(0x59883400,11,56),(0x38adc873,11,59),(0x9d055,12,12),(0xeb7e9b,12,35),(0x92bf3f7,14,35),(0x219bf22a,18,35),(0x1160d1,18,43),(0x9757a88,18,55),(0x442ed3f6,24,34),(0xa06149c,24,35),(0x68fc898,24,53),(0xcc6aa,25,56),(0x8be9306,34,38),(0x7d2ddf2,34,43),(0x3912023d,34,46),(0x469d6053,34,55),(0x5fb68bc4,34,59),(0x1f2f3f51,35,36),(0x2e39681,35,39),(0x135aca8,35,42),(0x1e88e5fa,35,45),(0xc6d62ff0,35,49),(0x1df3f56f,35,54),(0x97224296,35,58),(0x27eb7136,35,59),(0x23e1bb,37,43),(0x1ffb2e,39,43),(0xf247bb,39,46),(0x22310f7,39,55),(0x1426b02,39,56),(0x58b0537,40,55),(0x16eb45b5,40,59),(0x1eed65e,43,47),(0xe930cc,43,49),(0x143d2d7,43,54),(0xa51148,43,56),(0x2ba30da,43,59),(0x871f21c8,46,59),(0xf07a36e,48,59),(0x58ad485,51,59),(0x16656c90,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7eb0f,![5,19,8,0,-40,12,-27,19,23,11,29,-6,-28]),(0xfd545,![21,-11,-29,-3,17,-10,-11,40,13,7,1,-21,16]),(0x1482845,![2,0,-1,1,1,0,-2,-1,1,-2,1,4,-1]),(0x1c5f09,![35,14,1,0,-13,-2,31,-15,5,7,-16,5,-40]),(0xae3e2,![7,-18,-39,0,40,-1,16,-5,11,-16,1,-10,-3]),(0x1772b8,![24,9,-1,0,-9,2,-31,10,17,-40,20,5,-13]),(0x3b00f,![27,19,-8,0,-17,-19,24,14,-40,-27,-4,-30,38]),(0xd5ab3,![2,3,-9,0,3,31,1,-25,-35,-14,4,40,6]),(0xd690b,![17,-22,-40,16,26,-5,37,-5,23,13,7,-14,-30]),(0x210d31,![14,15,12,-36,-20,-5,12,2,2,-12,20,3,-40]),(0x60ad8,![22,9,-11,19,-16,-2,-24,40,8,1,21,-27,3]),(0x4ff79,![11,3,-13,1,28,-1,31,-5,0,-29,-40,-9,-3]),(0x8c65d,![6,16,-16,-2,-8,-1,21,-19,0,40,-13,26,-11]),(0xfd9b0,![13,0,14,-7,1,1,-7,-31,9,-34,18,32,-40])]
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
theorem conclusion : AffineWireTree.Solves t826 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N826

namespace W113Vega13.C04.N827
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t827
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t827.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1b9c7,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,57283,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040136020a04]⟩,⟨2,70973,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020136020a020706]⟩,⟨2,90350,0x110011000211,[.raw 2 0x35f5ff5 13 0x12e0207041931012b01261907]⟩,⟨2,19168,0x111011000211,[.raw 2 0x3575ff5 10 0x12e0209020706012c02]⟩,⟨2,10201,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1931012b01261907012e020704]⟩,⟨2,96028,0x101101211001,[.raw 2 0x375dd7d 8 0x128020b04013202]⟩,⟨2,79653,0x1001100111002,[.raw 2 0x1f5f57f 8 0x13102012e020704]⟩,⟨2,0x1d931,0x1110010200110,[.raw 2 0x15f7fd7 8 0x132020b04012802]⟩,⟨2,93282,0x110011000112,[.raw 2 0x35f5fd7 8 0x12e020704013102]⟩,⟨2,0x38f18,0x101001010021,[.raw 2 0x377ddfd 23 0x13602053514320531052c0221041f0417061404102313]⟩,⟨2,15590,0x101001020011,[.raw 2 0x377dff5 10 0x13602012c020a020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t827.length) := [(9223,0,0),(20024,0,1),(22196,0,2),(21255,0,3),(20486,0,4),(21121,0,5),(20717,0,6),(20594,0,7),(21068,0,8),(21072,0,9),(20390,0,10),(21693,0,11),(20877,0,12),(9747,1,1),(21118,1,2),(20211,1,3),(22604,1,4),(20698,1,5),(20000,1,6),(19812,1,7),(20940,1,8),(20772,1,9),(20800,1,10),(21013,1,11),(20027,1,12),(10162,2,2),(21059,2,3),(19768,2,4),(20552,2,5),(21794,2,6),(20902,2,7),(20520,2,8),(20502,2,9),(20022,2,10),(19991,2,11),(21489,2,12),(0x15083c,3,3),(21347,3,4),(20453,3,5),(20549,3,6),(20645,3,7),(20421,3,8),(20963,3,9),(20649,3,10),(0x46ab72,3,11),(20444,3,12),(0x5a591c,3,36),(3835,3,38),(54293,3,39),(0x9e303,3,44),(0x4c61d,3,46),(0xa61c5,3,47),(0xfe3f6,3,48),(0x541bb,3,53),(0x1a56ed,3,54),(8382,4,4),(21484,4,5),(22871,4,6),(21814,4,7),(22053,4,8),(21216,4,9),(20966,4,10),(19891,4,11),(21437,4,12),(10166,5,5),(20092,5,6),(21052,5,7),(19957,5,8),(20873,5,9),(21550,5,10),(20781,5,11),(20838,5,12),(9415,6,6),(20777,6,7),(19369,6,8),(20644,6,9),(21128,6,10),(21569,6,11),(20320,6,12),(9799,7,7),(21529,7,8),(20270,7,9),(19542,7,10),(20899,7,11),(20211,7,12),(0xd63a9,7,34),(0x140115,7,46),(0x1ce345,7,49),(0x37720,7,50),(9384,8,8),(20773,8,9),(22274,8,10),(21355,8,11),(21425,8,12),(9958,9,9),(19936,9,10),(21241,9,11),(21135,9,12),(9788,10,10),(20983,10,11),(20129,10,12),(9688,11,11),(20140,11,12),(0x175764,11,35),(0x1ecf74,11,36),(0x1ff67c,11,44),(0x424551,11,46),(0x312ef,11,50),(0x161fbb,11,53),(9492,12,12),(0x1b2487,12,35),(0xfe115,12,54),(0x52299,13,35),(47349,13,46),(0x41039,13,54),(0x319f2,14,35),(0x3369e,14,50),(85186,18,53),(44330,18,54),(4186,22,39),(16369,23,47),(16509,24,24),(0x1959f,24,35),(58353,24,50),(55221,30,34),(98604,31,37),(0x19ca3,31,54),(0xd2da3,34,36),(6764,34,39),(26902,34,43),(29915,34,50),(0x63a2f,34,53),(0x2e752c,35,49),(0x61874,35,52),(43377,36,46),(0x1ad84,36,49),(0xe3741,36,52),(0x1501ab,36,54),(0x57ddc,37,40),(0x343c8,37,46),(0x1f1f3,37,53),(0x220aa,37,54),(13282,38,47),(14963,38,49),(143,39,39),(19484,39,46),(49746,39,50),(0x1e678,40,52),(0xb7ba3,46,46),(0x23008,46,50),(0x1f10e,46,53),(0x1aa3b,46,54),(65722,47,47),(0x19931,47,52),(0x10b0f1,47,54),(0x4a527,48,54),(0xb0141,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(803,![6,0,-10,8,13,-7,-5,-1,-18,-22,3,23,40]),(81,![10,27,-26,9,-40,13,33,0,17,-12,-18,-7,16]),(388,![40,-16,35,16,-12,-18,9,15,-24,8,-25,-21,9]),(42814,![2,-4,-1,1,2,1,3,0,2,-3,-1,1,-2]),(34113,![2,0,-2,-1,0,0,-1,4,0,1,2,0,-1]),(95,![23,-2,-23,-9,-1,2,-6,40,-1,5,19,3,-6]),(136,![15,33,16,17,-6,5,-40,8,8,-27,-24,27,-29]),(667,![24,-5,-8,-1,-30,6,31,-8,40,5,-15,-34,-16]),(1058,![34,23,-7,0,-30,-18,2,40,-32,16,33,-19,15]),(24640,![4,1,1,0,-2,1,-1,0,0,-4,-2,3,1]),(21925,![3,-4,-3,1,2,-2,2,0,2,-1,4,3,0])]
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
theorem conclusion : AffineWireTree.Solves t827 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N827

namespace W113Vega13.C04.N829
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t829
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t829.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6e704c7542e31783d64,0x101001010021,[.raw 2 0x377ddfd 19 0x1360205320524012101170214011005030a0f]⟩,⟨2,0x176045a8a53193e16c,0x1000110120100,[.raw 2 0x1fd77df 12 0x12d0207040136020a020306]⟩,⟨2,0x2811132ab8d91c910d0,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040136020a04]⟩,⟨2,0x10d7641b67fc5230480,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020136020a020706]⟩,⟨2,0x56c87490744e7dddcc,0x111011020011,[.raw 2 0x3575ff5 10 0x136020a020706012c02]⟩,⟨2,0x1609292c24a551e3cbc,0x1001100111200,[.raw 2 0x1f5f57f 13 0x1931012b01261907012e020704]⟩,⟨2,0x1ce806cd02823d53e4,0x110011000211,[.raw 2 0x35f5ff5 13 0x12e0207041931012b01261907]⟩,⟨2,0x1e8d10eda68be5c230,0x1001100111002,[.raw 2 0x1f5f57f 8 0x13102012e020704]⟩,⟨2,0x64d86cb5f22a493dc,0x1010010201110,[.raw 2 0x1df7f57 23 0x13202030414360a35052d05251424021e061c02181411]⟩,⟨2,0x23122a0f9f1a76f2e60,0x1110010200110,[.raw 2 0x15f7fd7 8 0x132020b04012802]⟩,⟨2,0x23a4232bd768b544af0,0x110011000112,[.raw 2 0x35f5fd7 8 0x12e020704013102]⟩,⟨2,0x13d2494daf2e2da5f0,0x1020010100110,[.raw 2 0x1ff77d7 8 0x132020134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t829.length) := [(0x709947040b39e1e3028,3,13),(0x9ff76c5ea8e0522da30,3,14),(0xc45a3f8e47039c08588,3,16),(0x1703c0537e34d37bac50,3,17),(0x590b20d20c823dc79c0,3,18),(0x86d2d3bb2879f2c3550,3,23),(0x11d8dcefc9ce3323d020,3,25),(0x2e55ca2f7c3d3c9f38,3,43),(0x6c2af8dd340098971f0,11,15),(0x44310dbb36639e5adb08,11,35),(0x1c2a48b56d7a2a06fc10,11,36),(0x7225d2c097632e38a3c,11,44),(0xc83cfc09f81e8d884,11,50),(0x1c0a40f535ac2e947ac0,12,35),(0xfbdf24079f38e8fa10,13,13),(0x9777ad50e1dcbc7c3e8,13,35),(0x2aa66a9b234d5c9efcc,13,46),(0x2cdc0be096c52bf1604,13,47),(0x72cb1b8d1c32ff271fc,13,54),(0x5df211b03a9c1924c64,15,46),(0xb0bfa5be40203e6860,16,16),(0x9f2c4f33c3326aa6668,16,36),(0xc66d2539ec42caf8200,16,46),(0x7e1849187d7c9c18a40,18,36),(0x3813b8fa03f70429240,18,46),(0x1d9d67882674dd0b74,20,39),(0x29661e283d3f12570bc,20,51),(0x16bcfe7f452f8562d9a,20,53),(0x69023ddad8183273afe,23,53),(0x4717514c62e64421d3e,24,53),(0x1e1ac027d9490372c2c,25,46),(0x337001858cb36ce0c0,29,29),(0x83a11766bff6c0c8b8,29,53),(0x6deb352ed1119414a08,30,36),(0xe561cd2eab43231a,31,39),(0x2d29cad8b466a9fa4c,31,43),(0x1f6b2b0aa96bff31c0c,31,46),(0x9b7fff2381c2a759a7c,31,53),(0xb4e9bcd1d1051f64,32,38),(0x70961b46d5d11427b4,32,45),(0x8d29f048799cb3762a,32,53),(0x102891f0b90ae1ee11e,33,53),(0x785739b5116eb04ae40,34,54),(0x13020e1a54836a2773b8,35,36),(0xdfc1df449c5e48580f8,36,36),(0x1050dcc31d37864bf6,36,39),(0x6bb2dc32ea2b0e5bc38,36,44),(0x337b19b413a2d126a44,36,46),(0x36076fbd16adef8bf56,37,48),(0x122304136d3c2e9709e,38,45),(0x7e75e0188f9096ef,39,39),(0xbb9f11b2adb0489df6,39,40),(0x37f35032e87ad67da,39,43),(0x7eb25f2a2c22910fa1,39,46),(0x472db2c8f7b7573588,39,48),(0x19982da80be899bd096,39,50),(0x9a4eda19781978bb3,39,51),(0xcb1b7266f6d26aeb8ae,40,40),(0xed4c701d8180ed374d0,40,52),(0x983fd014c1913262489,40,53),(0x1389bc182e3cfefd31,43,53),(0x4055fe8a350c87f5838,44,44),(0x10f8adb7ce794b7417b8,44,53),(0x3eda46764d78ae8432e,45,46),(0x9b5d8a3a430dfaecc08,45,53),(0x3137bd9688effeca31fc,45,54),(0xd90905f85807293b916,46,46),(0xd6779d3f67792d63b76,46,54),(0x9ba7759e0c19e42cae,47,47),(0x154c902f9b296e90390,47,48),(0x9509268a68f5b3ec85e,47,54),(0x1b906b02d61a4273400,48,51),(0x2ba1f8066b5228c2ea0,48,53),(0x2df40ee69bc653af0ec,48,54),(0x1326fbbe74a5cbf48dd0,49,50),(0xb80c3e94d2d702298e4,49,54),(0x1a5a0bdc0a65a1c90e6,50,51),(0x4ea04894169c2b59480,50,52),(0x27c7af51ee42a5079aab,50,53),(0x550afcce74f1fda480,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t829 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N829

namespace W113Vega13.C04.N830
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t830
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t830.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3043f,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x130020136020b04]⟩,⟨2,0x2279c,0x2101001010011,[.raw 2 0x377ddf5 8 0x130020b04013602]⟩,⟨2,87847,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d02012e02090207020308]⟩,⟨2,35783,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,76675,0x2110110101100,[.raw 2 0x35d775f 8 0x136020b04013002]⟩,⟨2,41067,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x12d020904012e0207020306]⟩,⟨2,70426,0x1000200111100,[.raw 2 0x1fff55f 6 0x12c02013302]⟩,⟨2,0x1eb43,0x1020010100110,[.raw 2 0x1ff77d7 8 0x132020134020304]⟩,⟨2,56774,0x1020010101110,[.raw 2 0x1ff7757 8 0x132020304013402]⟩,⟨2,43093,0x1001100111002,[.raw 2 0x1f5f57f 8 0x13102012e020704]⟩,⟨2,55341,0x110011000211,[.raw 2 0x35f5ff5 13 0x12e0207041931012b01261907]⟩,⟨2,68322,0x110011000112,[.raw 2 0x35f5fd7 8 0x12e020704013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t830.length) := [(3769,0,0),(9997,0,1),(9578,0,2),(8735,0,3),(8718,0,4),(9003,0,5),(7215,0,6),(9078,0,7),(9303,0,8),(7351,0,9),(8824,0,10),(8277,0,11),(9766,0,12),(4050,1,1),(8329,1,2),(8730,1,3),(10087,1,4),(9529,1,5),(9066,1,6),(7767,1,7),(8253,1,8),(8726,1,9),(7559,1,10),(9536,1,11),(8353,1,12),(4380,2,2),(8694,2,3),(9017,2,4),(8446,2,5),(8914,2,6),(9004,2,7),(9341,2,8),(9210,2,9),(8985,2,10),(8338,2,11),(7872,2,12),(4439,3,3),(8718,3,4),(8885,3,5),(8950,3,6),(0x1e3b88,3,7),(8911,3,8),(8926,3,9),(8913,3,10),(8930,3,11),(8890,3,12),(0xbe473,3,15),(0xbfa6d,3,16),(0x2635d,3,20),(0x2ff6b,3,22),(0x1c08e,3,23),(0x19510c,3,34),(39741,3,41),(0x90622,3,51),(0x2d8394,3,53),(0x1cf810,3,54),(3746,4,4),(8092,4,5),(9153,4,6),(9398,4,7),(8604,4,8),(9199,4,9),(9608,4,10),(8299,4,11),(8824,4,12),(0x8b849,4,53),(3960,5,5),(9901,5,6),(9534,5,7),(8492,5,8),(9444,5,9),(9249,5,10),(8045,5,11),(8961,5,12),(3003,6,6),(8911,6,7),(9462,6,8),(6701,6,9),(9381,6,10),(9442,6,11),(10879,6,12),(3633,7,7),(8386,7,8),(9435,7,9),(8240,7,10),(10267,7,11),(8650,7,12),(0xcfb65,7,37),(2129,7,39),(0x25e9e2,7,46),(0x1e57d0,7,49),(0x34871,7,51),(0x15ad0d,7,52),(0x69689,7,53),(0x12c43b,7,54),(4045,8,8),(9511,8,9),(9145,8,10),(9791,8,11),(8353,8,12),(3499,9,9),(9497,9,10),(9090,9,11),(10211,9,12),(4062,10,10),(9149,10,11),(8112,10,12),(3409,11,11),(9005,11,12),(20940,11,43),(0x134ddd,11,46),(4039,12,12),(16718,13,31),(2295,13,32),(0x49851,13,36),(8489,13,39),(0x65c11,13,53),(0x19faf,15,53),(0x2b077,18,35),(38094,18,48),(9304,23,48),(0x3a6f8,25,53),(3308,26,53),(82842,29,31),(31400,29,36),(18190,30,48),(31574,31,34),(0x2f46a,31,35),(0x2526b,31,46),(58538,32,48),(65227,32,52),(0x3eab05,34,36),(68605,34,38),(86168,34,39),(0x21065b,34,53),(0x185dc3,34,54),(0x164926,35,36),(0xb568e,35,37),(10641,35,39),(0x260bb1,35,48),(71078,35,51),(0x237ed,35,53),(44818,36,43),(0x53518,36,53),(50345,37,43),(17848,38,48),(1036,39,43),(8587,39,48),(684,39,50),(0x2185f,40,48),(31261,43,53),(47017,43,54),(0x3f1f9,44,53),(52245,46,46),(97186,46,51),(0x1495d2,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(36237,![1,3,-2,0,-1,1,3,1,-1,-1,-4,-1,0]),(451,![32,-4,5,0,-12,-7,24,-18,-40,20,7,39,-16]),(177,![15,17,-29,0,-24,18,35,9,10,40,-27,3,-39]),(1123,![1,-34,-1,0,-8,29,-33,9,40,-4,19,23,-27]),(88,![19,-18,-7,0,20,13,40,-4,-12,4,-32,4,-23]),(770,![18,14,-9,0,-40,-20,29,8,11,35,19,-23,-22]),(140,![18,40,0,0,-12,-3,3,-4,-21,-24,-16,-2,5]),(74378,![3,0,-1,0,0,0,3,-1,2,1,-4,-1,-2]),(1112,![1,21,-6,0,-16,-22,14,40,2,-4,16,-29,-1]),(1173,![14,-17,-7,0,7,-8,38,-7,3,40,-16,-10,-27]),(50223,![0,2,-3,0,2,1,3,-1,-4,-1,-3,0,4]),(140,![0,18,-34,0,24,9,25,-6,-37,-9,-29,-1,40]),(0x416f6,![2,4,2,0,-3,-2,1,-2,-2,0,-1,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t830 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N830

namespace W113Vega13.C04.N834
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t834
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t834.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x33f5f,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1310222020c06012802]⟩,⟨2,18065,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e020704012c020904]⟩,⟨2,0x35e16,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c02053405330a320f31052f041c041b021a1411]⟩,⟨2,39910,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,60484,0x1001001010021,[.raw 2 0x1f7ddfd 21 0x1300205311422021f021e021d021802100a030f11]⟩,⟨2,92400,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x130020134020a04]⟩,⟨2,30702,0x110112000110,[.raw 2 0x35d7fd7 27 0x1af31322d022903276424281f1e1d0a1b1e1801fa13012f020304]⟩,⟨2,36037,0x110110101120,[.raw 2 0x35d775f 21 0x5311422021f021e021d021802100a030f11013002]⟩,⟨2,15518,0x2110110101100,[.raw 2 0x35d775f 8 0x134020a04013002]⟩,⟨2,37100,0x111011000211,[.raw 2 0x3575ff5 21 0x53405330a320f31052f041c041b021a1411012c02]⟩,⟨2,0x265c7,0x101001011021,[.raw 2 0x377dd7d 29 0x133020f321e3105300a2f0f2d05255024282204190e140210140a3c19]⟩,⟨2,63779,0x1001102111001,[.raw 2 0x1f5f57d 21 0x530052f052c021f021c0217021402120f11013102]⟩,⟨2,15353,0x1011010000211,[.raw 2 0x1d77ff5 26 0x132024634463314312d2d012b142830200a1b0a190a17018c15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t834.length) := [(9885,0,0),(20000,0,1),(19628,0,2),(20182,0,3),(19830,0,4),(19333,0,5),(19685,0,6),(19549,0,7),(19156,0,8),(19656,0,9),(19658,0,10),(20144,0,11),(19942,0,12),(10193,1,1),(19100,1,2),(19656,1,3),(18934,1,4),(20546,1,5),(19866,1,6),(19925,1,7),(19406,1,8),(19712,1,9),(19508,1,10),(19594,1,11),(19278,1,12),(9997,2,2),(19484,2,3),(19906,2,4),(19184,2,5),(19844,2,6),(19683,2,7),(20240,2,8),(19940,2,9),(19818,2,10),(19496,2,11),(19642,2,12),(10221,3,3),(19796,3,4),(19368,3,5),(19826,3,6),(19985,3,7),(19140,3,8),(19574,3,9),(19886,3,10),(20038,3,11),(19844,3,12),(75325,3,45),(0x9ae6b,3,47),(0x2468a3,3,49),(0x1f09ab,3,51),(0x357e7,3,52),(10583,4,4),(18935,4,5),(19223,4,6),(19709,4,7),(19412,4,8),(19012,4,9),(20466,4,10),(19960,4,11),(20152,4,12),(10535,5,5),(19429,5,6),(19631,5,7),(19457,5,8),(19492,5,9),(19356,5,10),(19650,5,11),(19527,5,12),(9992,6,6),(19523,6,7),(19813,6,8),(20152,6,9),(19288,6,10),(19686,6,11),(19585,6,12),(9746,7,7),(19291,7,8),(19611,7,9),(19559,7,10),(19967,7,11),(20017,7,12),(10576,7,39),(10267,8,8),(20226,8,9),(19258,8,10),(19310,8,11),(19520,8,12),(10139,9,9),(19256,9,10),(19388,9,11),(19312,9,12),(9985,10,10),(19930,10,11),(20224,10,12),(0x19bebc,10,34),(0x1ac41,10,50),(0x282a69,10,51),(0x24254,10,52),(9887,11,11),(19792,11,12),(9903,12,12),(0x5367dd,12,34),(0x1958a,13,46),(29217,15,45),(68797,16,34),(0x6edea,20,50),(0x4e199,20,52),(17418,22,29),(0x5b13c,22,50),(0x359cb,22,52),(73711,23,45),(0x1ae83,24,45),(0x3f0d3,28,45),(8359,29,39),(6679,29,43),(0x8f748,29,46),(0x3b607,29,49),(0x642f6,29,50),(86348,32,45),(0xe7c85,34,36),(0xa3b3f,34,37),(71264,34,39),(0x1a72fa,34,46),(0x25f62,34,49),(0xf4b1d,34,50),(0x1fbdcc,34,52),(0xb114c,35,48),(24366,36,38),(306,36,39),(0x336f1,36,46),(89300,36,47),(0x220534,36,49),(0x17cc6c,36,50),(22234,36,52),(41751,37,40),(2919,37,43),(70469,37,46),(12401,38,45),(95728,39,49),(316,39,51),(0x17694b,40,47),(58320,40,49),(0x21e7d,40,50),(25611,41,46),(14902,43,52),(61675,44,47),(0x1e79e,44,49),(0x62a9a,44,52),(0x92056,45,51),(0xb1556,46,46),(38496,46,48),(0x10552e,46,49),(0x4f2b7,46,50),(0x5bd9b,46,51),(0x242ee9,46,52),(0x105be8,47,48),(0x1ca20b,47,49),(0x1df517,47,50),(0x10fab3,48,48),(0x35784,48,49),(0x3fb75,48,50),(0x1e0bc0,48,52),(0x28c3b5,49,50),(0x3623e,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(72352,![0,1,0,-2,-4,2,2,0,3,3,-2,-2,-2]),(318,![4,-7,-1,16,40,-15,-19,-1,-28,-25,21,19,24]),(48,![7,40,-28,16,-23,38,-4,5,-35,-11,-8,13,1]),(750,![27,-25,-4,-20,-24,12,27,34,40,13,9,-34,-40]),(658,![22,-5,5,38,-10,-40,26,8,-10,19,-3,13,2])]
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
theorem conclusion : AffineWireTree.Solves t834 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N834

namespace W113Vega13.C04.N835
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t835
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t835.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,3656,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c02053405330531052e0a22021d021c0218040d1e071415]⟩,⟨2,87786,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c02053305320531052e0a23021c041b0218020e0a071415]⟩,⟨2,0x20a76,0x111001020011,[.raw 2 0x357dff5 10 0x134020b04012c020704]⟩,⟨2,46389,0x111011000211,[.raw 2 0x3575ff5 25 0x53305320531052e0a23021c041b0218020e0a071415012c02]⟩,⟨2,0x22de0,0x1001001010021,[.raw 2 0x1f7ddfd 21 0x1300205311422021f021e021d021802100a030f11]⟩,⟨2,0x259e9,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1310222020c06012802]⟩,⟨2,18683,0x1100100111200,[.raw 2 0x17df57f 12 0x12c020b0401320131012806]⟩,⟨2,9394,0x1010110100120,[.raw 2 0x1dd77df 27 0x53405320a310a2d05251e240a2202190216041402101917013302]⟩,⟨2,0x1aaa2,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c020904012e020704]⟩,⟨2,40515,0x110112000110,[.raw 2 0x35d7fd7 27 0x1af31322d022903276424281f1e1d0a1b1e1801fa13012f020304]⟩,⟨2,50771,0x110112001110,[.raw 2 0x35d7f57 29 0x32343233643103270226019624321f0a1d1e181410640301e117012f02]⟩,⟨2,33565,0x1101211001,[.raw 2 0x3f5dd7d 10 0x1280201310222020c06]⟩,⟨2,76222,0x1001102111001,[.raw 2 0x1f5f57d 21 0x530052f052c021f021c0217021402120f11013102]⟩,⟨2,7083,0x100101111200,[.raw 2 0x37dd57f 25 0x5330f31052d052c05280a220220021f021804120f15013202]⟩,⟨2,22947,0x1110012000110,[.raw 2 0x15f7fd7 8 0x131020c04012802]⟩,⟨2,44902,0x101001011021,[.raw 2 0x377dd7d 27 0x13302053405320a310a2d05251e240a2202190216041402101917]⟩,⟨2,18216,0x1011010000211,[.raw 2 0x1d77ff5 25 0x1320205330f31052d052c05280a220220021f021804120f15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t835.length) := [(6963,0,0),(14791,0,1),(15738,0,2),(15704,0,3),(15721,0,4),(14647,0,5),(16195,0,6),(15174,0,7),(15385,0,8),(14126,0,9),(14805,0,10),(15441,0,11),(15218,0,12),(7287,1,1),(15103,1,2),(14603,1,3),(15546,1,4),(15124,1,5),(15434,1,6),(15091,1,7),(16120,1,8),(15935,1,9),(15186,1,10),(15244,1,11),(14233,1,12),(7542,2,2),(15189,2,3),(14677,2,4),(15841,2,5),(15061,2,6),(16062,2,7),(14499,2,8),(16272,2,9),(14851,2,10),(13957,2,11),(16346,2,12),(7988,3,3),(15359,3,4),(15202,3,5),(15699,3,6),(0x90740,3,7),(14438,3,8),(15094,3,9),(15243,3,10),(0x3601f1,3,11),(15990,3,12),(0x6996d,3,13),(0x33db4,3,36),(0xe3d99,3,49),(8273,4,4),(14514,4,5),(14608,4,6),(14633,4,7),(14316,4,8),(14127,4,9),(16174,4,10),(16898,4,11),(15675,4,12),(7815,5,5),(14842,5,6),(15331,5,7),(16216,5,8),(15119,5,9),(15278,5,10),(15247,5,11),(14397,5,12),(8343,6,6),(14881,6,7),(15542,6,8),(14931,6,9),(14794,6,10),(14611,6,11),(14505,6,12),(7574,7,7),(15557,7,8),(14676,7,9),(14817,7,10),(15079,7,11),(15726,7,12),(7309,8,8),(16657,8,9),(14602,8,10),(13460,8,11),(15727,8,12),(7196,9,9),(15183,9,10),(16559,9,11),(13520,9,12),(7627,10,10),(15272,10,11),(16231,10,12),(7560,11,11),(17027,11,12),(0x8f8a9,11,34),(65219,11,43),(0x2b9ca,11,44),(0x1b0972,11,46),(0x1d6a7,11,48),(0x15da19,11,52),(7214,12,12),(0x66081c,12,34),(0x23f03,13,48),(18629,13,52),(80090,14,34),(6497,14,50),(60048,18,45),(70700,18,49),(0x1ae40,22,50),(41029,22,51),(8795,24,24),(0x522fd,24,45),(0x6d86e,24,47),(73834,25,50),(0x34106,28,48),(33506,29,45),(72889,29,46),(0x33843,29,47),(0x5555e,29,49),(0x2d9bc,31,50),(0x109f00,34,37),(4464,34,38),(62639,34,39),(0x2218d6,34,46),(0xae3d5,34,48),(22548,34,49),(0xfda5f,34,50),(49612,36,38),(0x1c8edb,36,46),(0xeab43,36,49),(13625,37,43),(0x80d0b,37,46),(0x8801e,37,47),(0x5e429,37,49),(0x1cf0b,37,52),(61610,39,49),(14280,39,50),(32074,39,51),(0x2d7fa,40,47),(5729,43,50),(0x760eb,44,51),(0x7c6aa,45,51),(0x98f7f,46,46),(0x81de4,46,49),(0xfd7df,47,48),(0x398b4,47,51),(0x1d927,47,52),(0x8941b,48,49),(0x1401fa,48,50),(0x55c9e,48,51),(0x19ba61,49,50),(0x38a5a,50,50),(0x1b775,50,51),(0x3161c,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(874,![4,-4,4,-9,-38,14,28,12,32,20,-13,-40,-38]),(38,![33,-23,-9,13,11,-1,12,23,-4,-40,32,-26,-1]),(508,![7,15,-40,-12,9,22,-7,-21,2,9,35,12,-33]),(6,![1,-14,23,18,1,-19,-2,-25,40,-26,0,30,-30]),(780,![20,-26,-5,-12,-8,4,14,25,21,16,15,-21,-40]),(548,![12,-17,16,40,-13,-1,15,20,-10,-16,-4,-11,16]),(555,![40,21,-10,4,-16,5,-16,-3,-9,-8,20,10,-3]),(44768,![2,0,-2,0,1,1,0,-1,-2,4,-2,-3,3]),(50,![23,-5,-21,-4,11,9,0,-8,-16,40,-15,-34,32]),(1373,![19,1,-17,6,21,-28,40,-24,-4,-11,-8,7,-12])]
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
theorem conclusion : AffineWireTree.Solves t835 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N835

namespace W113Vega13.C04.N837
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t837
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t837.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2603f,0x1010010200110,[.raw 2 0x1df7fd7 16 0x13301310130022202030a0128020b04]⟩,⟨2,87256,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1310222020c06012802]⟩,⟨2,69869,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d02012e02090207020308]⟩,⟨2,0x2c8f9,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,77837,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e020704012c020904]⟩,⟨2,47608,0x110011001211,[.raw 2 0x35f5f75 12 0x12e0207020306012d020904]⟩,⟨2,84217,0x110110101120,[.raw 2 0x35d775f 21 0x5311422021f021e021d021802100a030f11013002]⟩,⟨2,21769,0x111011000211,[.raw 2 0x3575ff5 10 0x12e0209020706012c02]⟩,⟨2,2681,0x1001001010021,[.raw 2 0x1f7ddfd 21 0x1300205311422021f021e021d021802100a030f11]⟩,⟨2,61440,0x110112000110,[.raw 2 0x35d7fd7 27 0x1af31322d022903276424281f1e1d0a1b1e1801fa13012f020304]⟩,⟨2,13140,0x110110100120,[.raw 2 0x35d77df 33 0x3db31322d0229032703f4240a9422281e461d5a1b4618281005ee170130020304]⟩,⟨2,0x1c1a4,0x2101001010011,[.raw 2 0x377ddf5 10 0x130020b040133020304]⟩,⟨2,80844,0x1001102111001,[.raw 2 0x1f5f57d 27 0x19341930142f192c1928012708210a1c1217081412127317013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t837.length) := [(790,0,0),(2962,0,1),(3145,0,2),(2306,0,3),(3038,0,4),(2125,0,5),(2341,0,6),(2958,0,7),(2759,0,8),(2140,0,9),(2876,0,10),(1412,0,11),(1833,0,12),(1921,1,1),(3145,1,2),(2101,1,3),(2104,1,4),(2020,1,5),(1924,1,6),(2206,1,7),(2185,1,8),(2552,1,9),(2342,1,10),(2004,1,11),(2049,1,12),(1046,2,2),(2423,2,3),(2641,2,4),(2395,2,5),(2243,2,6),(2285,2,7),(2602,2,8),(1887,2,9),(2477,2,10),(2221,2,11),(2262,2,12),(1329,3,3),(2634,3,4),(2655,3,5),(2614,3,6),(2658,3,7),(2660,3,8),(2639,3,9),(2627,3,10),(2646,3,11),(2677,3,12),(0x3e1a3,3,13),(0x1deb5b,3,16),(0x22633,3,20),(0x8592b,3,23),(0xf96da,3,24),(0x933a8,3,37),(0x11453f,3,49),(0x243c96,3,50),(0x1e8be2,3,51),(569,4,4),(2905,4,5),(3017,4,6),(2560,4,7),(2033,4,8),(4028,4,9),(2222,4,10),(3468,4,11),(2995,4,12),(1224,5,5),(2382,5,6),(2744,5,7),(2976,5,8),(2623,5,9),(3088,5,10),(2517,5,11),(2499,5,12),(1223,6,6),(2712,6,7),(2918,6,8),(2629,6,9),(3126,6,10),(2529,6,11),(2457,6,12),(1087,7,7),(2485,7,8),(2240,7,9),(2426,7,10),(3322,7,11),(2929,7,12),(0x2f73a,7,28),(0x7bbd1,7,44),(0x11d682,7,46),(0x1261e1,7,47),(0xb76ef,7,51),(1211,8,8),(2629,8,9),(2017,8,10),(2995,8,11),(2818,8,12),(0x441b03,8,34),(317,9,9),(2420,9,10),(2594,9,11),(2835,9,12),(7582,9,43),(801,10,10),(2958,10,11),(3001,10,12),(636,11,11),(2219,11,12),(0x8911b,11,40),(29204,11,43),(0x3740f6,11,46),(0x46341,11,47),(0x2304a8,11,48),(1301,12,12),(0x3d16b,13,34),(2312,13,43),(0x8ff47,15,34),(0xa287e,16,34),(0x355b7,18,49),(55732,20,24),(57109,20,34),(0x51bd4,20,52),(0x1f2ca,22,52),(80165,24,24),(0x241d8,24,29),(0xe4c0b,24,34),(0xdedec,24,36),(17254,24,39),(0x2660e,24,48),(0x759c6,24,49),(0x691a1,24,51),(84553,24,52),(16533,25,34),(0x63c54,25,52),(58052,29,36),(13459,29,39),(0xf363c,29,49),(0x52652,29,51),(0x6f0c7,29,52),(9994,31,34),(0x44ee7,31,49),(0x19704,34,39),(42314,34,43),(0x1c2b3b,34,48),(0x1b0453,34,49),(0x2651f4,34,51),(2452,35,43),(0x44b9c,35,52),(0x13d50f,36,40),(0x163ccf,36,46),(0x186f12,36,49),(1355,38,43),(40022,39,46),(60111,39,48),(0x22017,39,49),(0xb576c,40,49),(0x2ee0c,40,52),(9303,43,49),(0x922a8,47,48),(0x51182,48,48),(0x4f072,48,52),(0x6e3f8,49,51),(0x34c255,49,52),(0x10c514,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2155,![21,-1,2,0,-40,14,14,10,-3,33,-8,-5,-13]),(545,![7,8,10,0,-8,9,9,-20,-33,-9,-40,33,35]),(1295,![30,14,4,0,-11,-12,-12,-40,24,-8,14,26,-17]),(799,![27,-4,-8,0,-25,10,10,16,24,10,15,-23,-40]),(214,![23,-8,6,0,-23,-9,-9,-17,2,26,15,40,8]),(304,![28,14,-15,0,3,7,7,-20,3,-40,-5,15,-6]),(237,![10,23,-25,0,-1,14,14,5,-40,25,-5,-2,1])]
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
theorem conclusion : AffineWireTree.Solves t837 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N837

namespace W113Vega13.C04.N839
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t839
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t839.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3e8d3,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c0201340132012e020708]⟩,⟨2,0x1e593,0x110011000211,[.raw 2 0x35f5ff5 12 0x12e02070401340132012c06]⟩,⟨2,0x254d3,0x1010010200110,[.raw 2 0x1df7fd7 16 0x13301310130022202030a0128020b04]⟩,⟨2,93357,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1310222020c06012802]⟩,⟨2,11096,0x2010110101100,[.raw 2 0x3dd775f 10 0x1330203040130020b04]⟩,⟨2,80035,0x110110101120,[.raw 2 0x35d775f 21 0x5311422021f021e021d021802100a030f11013002]⟩,⟨2,17930,0x1001001010021,[.raw 2 0x1f7ddfd 21 0x1300205311422021f021e021d021802100a030f11]⟩,⟨2,19711,0x111011000211,[.raw 2 0x3575ff5 12 0x1340132012e020708012c02]⟩,⟨2,4550,0x110110100120,[.raw 2 0x35d77df 35 0x19341933019631012b01290196240390220a1e141d1e1b1418141001fa190130020304]⟩,⟨2,62086,0x110112000110,[.raw 2 0x35d7fd7 27 0x1af31322d022903276424281f1e1d0a1b1e1801fa13012f020304]⟩,⟨2,99324,0x2101001010011,[.raw 2 0x377ddf5 10 0x130020b040133020304]⟩,⟨2,78607,0x1001102111001,[.raw 2 0x1f5f57d 30 0x1935193332302d2f192c3228012712210a1c1c171214261201d719013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t839.length) := [(855,0,0),(2270,0,1),(2644,0,2),(2531,0,3),(2414,0,4),(3101,0,5),(2942,0,6),(4029,0,7),(2003,0,8),(2801,0,9),(2123,0,10),(1203,0,11),(2529,0,12),(1412,1,1),(2704,1,2),(2407,1,3),(2412,1,4),(2495,1,5),(2444,1,6),(2907,1,7),(2225,1,8),(2599,1,9),(2427,1,10),(2091,1,11),(2527,1,12),(1200,2,2),(2474,2,3),(2670,2,4),(2467,2,5),(2440,2,6),(2645,2,7),(2561,2,8),(2415,2,9),(2485,2,10),(2187,2,11),(2315,2,12),(1273,3,3),(2669,3,4),(2529,3,5),(2561,3,6),(2527,3,7),(2558,3,8),(2540,3,9),(2548,3,10),(2554,3,11),(2537,3,12),(0x25a45,3,29),(0x1a5197,3,37),(1444,4,4),(2232,4,5),(2045,4,6),(1773,4,7),(2583,4,8),(2247,4,9),(2781,4,10),(3511,4,11),(3145,4,12),(1222,5,5),(2477,5,6),(2220,5,7),(2977,5,8),(2818,5,9),(2868,5,10),(2665,5,11),(2044,5,12),(1290,6,6),(2305,6,7),(3010,6,8),(2889,6,9),(2993,6,10),(2760,6,11),(2133,6,12),(472,7,7),(3186,7,8),(2602,7,9),(2876,7,10),(3848,7,11),(2056,7,12),(0x48982,7,45),(0x16a53d,7,46),(0x156976,7,47),(0xf15e7,7,51),(0x893cc,7,53),(848,8,8),(2648,8,9),(1786,8,10),(2372,8,11),(3230,8,12),(0x1c4d00,8,49),(1264,9,9),(2224,9,10),(2330,9,11),(2246,9,12),(861,10,10),(2636,10,11),(3268,10,12),(655,11,11),(2678,11,12),(0xe3637,11,40),(38863,11,43),(0x30fa5f,11,46),(0x2da7d,11,47),(0x215b51,11,48),(0xb739c,11,52),(1109,12,12),(0xe7644,12,34),(0x298dc,13,34),(774,13,43),(0x3bada,13,53),(54435,15,52),(0x68606,15,53),(0x63903,16,34),(0x8552c,16,52),(0x7a15a,16,53),(93702,18,49),(0x55d64,18,52),(41918,19,53),(34148,20,24),(6617,20,34),(0x59d66,20,53),(0x1bdeb,24,24),(0x2fd04,24,29),(0x11a817,24,34),(0xc93ba,24,36),(20376,24,39),(0x33407,24,48),(0x1ec47,24,49),(0x71832,24,51),(0x113b9a,24,52),(0xad92f,24,53),(0x3a79d,25,53),(51325,26,53),(36017,27,49),(82953,27,53),(0x2b1f9,29,34),(81482,29,36),(14743,29,39),(0xa81a9,29,49),(0x47601,29,51),(0x442de,30,53),(5001,31,52),(0x2dcab0,34,36),(94417,34,38),(0x247ac,34,39),(86323,34,41),(84583,34,43),(0xad0f9,34,45),(0x140f4a,36,40),(0x17e051,36,46),(0x1a3a6a,36,49),(0x1bbca9,36,52),(1420,38,43),(30123,38,52),(40364,39,46),(57890,39,48),(0x1cece,39,49),(0x694ea,40,49),(2668,43,47),(11622,43,49),(173,43,50),(27719,43,53),(0x91a83,47,48),(0x85139,48,48),(0xbf81b,49,50),(0x53028,49,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2157,![21,-1,2,0,-40,14,14,10,-3,33,-8,-5,-13]),(594,![7,8,10,0,-8,9,9,-20,-33,-9,-40,33,35]),(1278,![30,14,4,0,-11,-12,-12,-40,24,-8,14,26,-17]),(847,![24,-3,-7,0,-23,10,10,16,23,9,14,-27,-40]),(282,![20,-9,7,0,-31,-8,-8,-17,-3,40,18,36,8])]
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
theorem conclusion : AffineWireTree.Solves t839 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N839

namespace W113Vega13.C04.N842
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t842
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t842.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x467eed6390fc6bc,0x1110010200110,[.raw 2 0x15f7fd7 27 0x1937193628310f2d0f253c233c22061904180610040d5017012802]⟩,⟨2,0x15bdf04f11712cc,0x1010010201110,[.raw 2 0x1df7f57 16 0x13301310130022204030a0135020004]⟩,⟨2,0x288e8aef5ca0624,0x1000100111200,[.raw 2 0x1fdf57f 14 0x12c02013601350132013101280a]⟩,⟨2,0x49b2ed2a1aab00e,0x2110010001111,[.raw 2 0x35f7f55 10 0x1360201340133013006]⟩,⟨2,0x16da245f0910c8e,0x2110110101100,[.raw 2 0x35d775f 10 0x1360134013306013002]⟩,⟨2,0x1405d7f678bd1b4,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x4ada3f3c469006a,0x1210010001111,[.raw 2 0x1df7f55 6 0x13602013502]⟩,⟨2,0xb7bac318110bfa2,0x110102000110,[.raw 2 0x35dffd7 14 0x1370131012806012f0207020306]⟩,⟨2,0x16203287d030c54,0x1001100111200,[.raw 2 0x1f5f57f 27 0x19370530142f052c012b0c1c16180216021128033c150131020004]⟩,⟨2,0x3f161c6595aef0a,0x2101001010011,[.raw 2 0x377ddf5 12 0x13601350130060133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t842.length) := [(0x6408187cebea924,3,14),(0xa88c1d185bc9b60,3,15),(0x7985fe77700db840,3,24),(0x7202b44f8a61b18,3,38),(0x13579d04a35ec4a,3,45),(0x3d3fc20280f90b0c,3,47),(0x6c1126c11428b94a,3,49),(0x45d8ca48e17de070,3,50),(0xa382f4b4e0755cb4,3,54),(0x2f7fed4db0067da0,7,10),(0x1a4e332304becbbc,7,46),(0x6eedb927dba1fbd0,7,47),(0x44d102dcf28ef5de,7,48),(0xda46c56cecd3848,7,50),(0x9c73bf945f8eb084,7,51),(0xd26b2b7f6c90182,9,50),(0xd556338a8cb7054,10,24),(0x12cfd974e65e43a6,11,48),(0x32e0b379d838333a,11,52),(0x282992cb0be549e8,13,34),(0x25f0157bece446,13,43),(0x74eb980cfccecb4,13,48),(0x11bd0888b57764fa,13,49),(0x134c88f888dde35c,13,54),(0x6361b4d19e1c838,14,34),(0x44cd32d2b9fe824,15,29),(0x498f9929a2174ec,15,34),(0xbd43f8a619c351e,20,49),(0x683441531d2d19c,21,34),(0x26faece0274858e4,22,34),(0xf142968d8dfcda6,22,49),(0x5cac0be4b0662d8,24,24),(0x1408e141d525b0b4,24,29),(0x1092114d08e6c41e,24,44),(0xcea0616f024bdec,24,49),(0xc49e2c9e6104436,24,51),(0x37608dac9a311b06,24,55),(0x35b7f4f671be75e,26,49),(0x5017ceb388403b8,26,55),(0xc275532c5bd33d0,28,29),(0x2573b20c7f66918,28,31),(0x315dd5a818aff6c,28,36),(0x1a73172b9426e8,29,38),(0xd9689c6941be936,29,46),(0x13018943c646e48c,29,49),(0x9cc321cf8cf2318,29,51),(0xe8d3cd3d3b2ba18,29,54),(0x1566c7a8d7bb260,29,55),(0xd3e28709ee28358,31,49),(0xcf2e65db3be7228,31,50),(0x11b423ef39142064,33,34),(0x13b7fe35e2a071ac,33,49),(0x43581b8be7115b8,34,38),(0x4b7f84e757ad5ee,34,43),(0x96f390352232628,34,44),(0x83482de354173cd0,34,54),(0x209f9191d24e586c,34,55),(0x7bef113788a47fe,36,46),(0x12823cca2699aa22,36,47),(0x6faeff74ef1bec52,36,54),(0x18fe87c4bdc000,37,43),(0x764884f3cbfc3,38,43),(0x26ed084c6048967,38,49),(0x163b0c05d17f78b,39,48),(0x4ce24d39ef93b6,39,50),(0xecfefa4599139a,40,51),(0x1916adcce44f734,43,47),(0x3447ea2f32f2b75,43,49),(0x548356845d999b,43,50),(0xb92f528ca17fda,43,51),(0x2a61266101b522f,43,53),(0x342e75d2175f5101,46,52),(0xa864fa7d478e3c5e,46,55),(0x386d5785a4b2844c,48,48),(0x22f6a4c1e08f5ebb,48,54),(0x56a163352fac2f,48,55),(0x4bc5f1e430e8bb7a,49,54),(0x1199e9a45c935f3b,50,50),(0x27e85135f0dbe9bc,52,54),(0x173b668bd9e19e1b,53,53),(0x5deebc54e987018,54,54),(0x215b4c262d3e0b63,54,55)]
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
theorem conclusion : AffineWireTree.Solves t842 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N842

namespace W113Vega13.C04.N843
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t843
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t843.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x10794b7ec6dbd2c0e901a4,0x1010010201110,[.raw 2 0x1df7f57 16 0x13301310130022204030a0135020004]⟩,⟨2,0x2339d7c03c86ff07df8c5c,0x1110010200110,[.raw 2 0x15f7fd7 17 0x13602310130012c01250422020d012802]⟩,⟨2,0x7acc463eb11c6b88bf9c34,0x1210010001111,[.raw 2 0x1df7f55 6 0x13602013502]⟩,⟨2,0x443fcbd019b304aeaed54,0x2110010001111,[.raw 2 0x35f7f55 10 0x1360201340133013006]⟩,⟨2,0x9f566b3ee8284d49919dc,0x1110010001211,[.raw 2 0x15f7f75 33 0x1360219377d357d3364317d2f642e192d0c2b01fa280726321d0a1b501803901b]⟩,⟨2,0xc7cf666b248fb0cbfcde4e,0x1000100121100,[.raw 2 0x1fdf75f 32 0x12c02463719360534413132222a1d041b061a081802160210060f1e0d01911b]⟩,⟨2,0x927daeac412ea680e7db8,0x1000100110200,[.raw 2 0x1fdf5ff 37 0x12d0201af3701af360293340293327d31072b012701263c1f0a1d3c1c3c0e01fa0303c21b]⟩,⟨2,0x19a2dfdd4f05fda3ea136a,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12c022d372836233523322d31022b0a22141c141b0218160e020d018c19]⟩,⟨2,0x1f6db29cc2364601b11d88,0x2101001010011,[.raw 2 0x377ddf5 12 0x13601350130060133020304]⟩,⟨2,0x121a2d22e80b02999e696a,0x1001001010021,[.raw 2 0x1f7ddfd 21 0x1300205311422021f021e021d021802100a030f11]⟩,⟨2,0x98127343fd62c19ec85f10,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x1300201360134013306]⟩,⟨2,0x1e0cb6790a1ae5b338e7fe,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x23ed0b346be13399dda800,0x1012010001111,[.raw 2 0x1df7f55 8 0x132020304013502]⟩,⟨2,0xe4210c87a72b6a7d10398,0x1100100110200,[.raw 2 0x17df5ff 16 0x1360135012d06013201310128020308]⟩,⟨2,0x9dfbe64c09ff2138b5cdc,0x1001100111200,[.raw 2 0x1f5f57f 12 0x1340132012c060131020004]⟩,⟨2,0x3df7fb602d10af55eb676,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813012e02]⟩,⟨2,0x567b1d65af0253794c3c04,0x101101211001,[.raw 2 0x375dd7d 29 0x5370534052e0a22021f021d021804120f11013301310130022202030a]⟩,⟨2,0x643a25078cfbdf85f3030,0x1101211001,[.raw 2 0x3f5dd7d 17 0x12802013602310130012c01250422020d]⟩,⟨2,0x3f86b05ba220d1cd31bd6e,0x110112000110,[.raw 2 0x35d7fd7 27 0x1af31322d022903276424281f1e1d0a1b1e1801fa13012f020304]⟩,⟨2,0x14160e67b8d1569a7df742,0x110112001110,[.raw 2 0x35d7f57 27 0x6e3103276e2408211e1f081e161d1e18080d01dc0301cd15012f02]⟩,⟨2,0x76f68e41ef812e3b15d7a,0x1001102110000,[.raw 2 0x1f5f5ff 25 0x1340133013006373737361e311e2e01270a210c1f0a037311]⟩,⟨2,0x62f860549cf163ede5926,0x1001100110201,[.raw 2 0x1f5f5fd 34 0x3732192f192e552d012b32220a1d0c1c0c1b021a1e181612640001871b0131020304]⟩,⟨2,0x34eb7db43769c5240222e,0x1001100111021,[.raw 2 0x1f5f57d 23 0xf300a241e22021f021d02180214021214030f13013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t843.length) := [(0x866f2ac170b25243f58fe4,3,38),(0x59f6f6c7918fb7908ebdd6,13,48),(0x40b8f0aa21fc0a8e370c80,13,55),(0x128ed43775690f1621673fa,14,48),(0xcd0568c9026ee68f70e39c,15,51),(0xfd3d7fe69d377712a2c952,15,54),(0x9a001be9855ef4fc230364,16,34),(0x403d646e56e1de60c3a0e2,16,50),(0x643b14ee561bcc39e5cf30,18,18),(0x13c829100a1ce79b9c4456,18,43),(0x1b967e9cdc6bfd75ebb6fc,18,46),(0x143f4f4feba92022b89524,18,48),(0xf59c55705cfb8d5b0bf0ce,18,53),(0x39c8bc2d271b5aca999456,19,46),(0x12e071d9146a5d549e2c8,20,20),(0x125285c69abddd10c801f44,20,34),(0x17750de44168cd78cf3ef56,20,49),(0x1654d72d07f8548e719dd3c,20,50),(0x2363171468f1f98e86006c,20,51),(0x9899fe03e70223de89dcec,20,55),(0x6df7ac765e69aeb64d8c84,22,51),(0x2e080cb1eaf469826e8c4,22,54),(0x400a387af1b41a6e20ce76,23,49),(0xec4a8e6c99f83a8a31dd44,23,55),(0x5bb527beb52748337db49c,24,32),(0xe3bcf374e6722d77c5e0,24,38),(0x28517c4bde79e282750bc,24,39),(0x3943a86f01dde89399834,24,43),(0x12146fbe4931d456dff2cc2,24,44),(0xf476f17db476dc9d27a8b4,24,51),(0x104dce9d37c09b91c97197c,25,48),(0x6fd5dd93525fb9cf69a6b2,25,54),(0x13c0810ea101b5d12493b8c,27,36),(0x16290db764229c6f3553fe,27,49),(0x66a64d3f2ac5376599971c,28,29),(0xb12411c724b934aa85b2d4,28,34),(0x9f6c40c7695a589cd89164,28,36),(0xecbdbf9183db1901ac77c,29,29),(0x39251b0ad5340d0eb0c07c,29,30),(0x190a5ff2c2c23389c56068,29,31),(0xc0bcb4c4845362e5944762,29,49),(0x17fcca41a56f978e98a5b2e,29,51),(0xe6f35c8e5877dd39b8942e,29,53),(0x12ca3121c7c9d4c6fba863a,29,55),(0x11362e57206cc0758f01e4,31,31),(0x30a471b7946bf02630b8c,31,43),(0x9a636f980bfabb4c2028a8,31,49),(0x26f777bfa025dd187da922,31,51),(0x2b037dad6111e08fc1f138,32,45),(0xf3b94ab90a8dbae13c628,34,38),(0x17aab8a3122c683e3c278a,34,39),(0x2bb3d2f553c6472428e5c4,34,41),(0x59d724b730500f692590,38,43),(0x30f39755624b5565ec466,39,43),(0x3648a35242626d5b06aae,39,49),(0x13f5718d2fc54e34e6cd8a,39,55),(0x62648ab46215d96dff36,41,49),(0x1eeee0742fb9e21ed51ff,41,50),(0x3d34e21f57d33945ed59a,41,51),(0x70465be0d5b04d5359767,41,54),(0xe40df7de911b2ec034f12,41,55),(0x445781a3692faf9786975,43,44),(0x1c659ee5172689803c39dd,43,45),(0x1294a3718bc8d06f7566dd,43,46),(0x25d09f468f543e7655bb0c,43,51),(0x273c1c52fec824d0cdb6d6c,46,53),(0x57e974531655b5c57fe429,48,55),(0x2cbe801c84e76d8cef984c6,51,55),(0x254099435def5e822a087e2,54,54)]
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
theorem conclusion : AffineWireTree.Solves t843 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N843

namespace W113Vega13.C04.N846
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t846
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t846.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1dcfa,0x1000100110200,[.raw 2 0x1fdf5ff 14 0x12d02013201310128020b02030a]⟩,⟨2,0x35c96,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c02013201310128020b08]⟩,⟨2,23442,0x1110012000111,[.raw 2 0x15f7fd5 12 0x131020c0200060136020304]⟩,⟨2,16418,0x1110210001111,[.raw 2 0x15f7f55 12 0x1320224020b020308013602]⟩,⟨2,22388,0x110110101120,[.raw 2 0x35d775f 21 0x5311422021f021e021d021802100a030f11013002]⟩,⟨2,40259,0x2010110100100,[.raw 2 0x3dd77df 10 0x133020130020b020306]⟩,⟨2,61554,0x2110110100100,[.raw 2 0x35d77df 10 0x133020b040130020304]⟩,⟨2,77234,0x110110100120,[.raw 2 0x35d77df 23 0x53705330a311e22021f021e041d021814110130020304]⟩,⟨2,0x23e38,0x110012000111,[.raw 2 0x35f7fd5 17 0x13102000401360130012c01250403020b]⟩,⟨2,14357,0x1010010201110,[.raw 2 0x1df7f57 16 0x13301310130022204030a0135020004]⟩,⟨2,85190,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1310222020c06012802]⟩,⟨2,89058,0x2101001010011,[.raw 2 0x377ddf5 10 0x130020b040133020304]⟩,⟨2,10921,0x111011000211,[.raw 2 0x3575ff5 12 0x13201310128020b08012c02]⟩,⟨2,50832,0x1001102111000,[.raw 2 0x1f5f57f 17 0x1360130012c01250403020b0131020004]⟩,⟨2,10387,0x110001010211,[.raw 2 0x35fddf5 10 0x12e0204040138020304]⟩,⟨2,8545,0x101101210001,[.raw 2 0x375ddfd 16 0x135020004013301310130022204030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t846.length) := [(1133,0,0),(4817,0,1),(5669,0,2),(4580,0,3),(4991,0,4),(4359,0,5),(4477,0,6),(2335,0,7),(3399,0,8),(6781,0,9),(3867,0,10),(6608,0,11),(5173,0,12),(0x6b711,0,56),(2687,1,1),(4474,1,2),(4503,1,3),(4688,1,4),(4922,1,5),(4824,1,6),(4198,1,7),(4030,1,8),(4554,1,9),(3986,1,10),(4907,1,11),(4498,1,12),(2143,2,2),(4626,2,3),(3866,2,4),(4970,2,5),(4846,2,6),(5266,2,7),(5639,2,8),(4455,2,9),(4854,2,10),(4259,2,11),(3800,2,12),(2367,3,3),(4670,3,4),(4697,3,5),(4697,3,6),(4740,3,7),(4716,3,8),(4718,3,9),(4714,3,10),(4703,3,11),(4709,3,12),(0x5f32f,3,15),(0x61086,3,16),(0x8db85,3,24),(0x57590,3,27),(0x58ad5,3,29),(0x14c91f,3,31),(33625,3,43),(0x160acc,3,45),(0x1b698d,3,50),(0x9741c,3,51),(0x1e3da5,3,55),(2773,4,4),(4862,4,5),(4974,4,6),(5134,4,7),(4520,4,8),(3030,4,9),(5068,4,10),(4083,4,11),(4766,4,12),(2204,5,5),(4376,5,6),(4576,5,7),(4195,5,8),(4832,5,9),(4533,5,10),(4668,5,11),(5332,5,12),(2214,6,6),(4538,6,7),(4144,6,8),(4899,6,9),(4527,6,10),(4726,6,11),(5358,6,12),(1254,7,7),(4221,7,8),(6449,7,9),(4196,7,10),(6709,7,11),(4880,7,12),(49812,7,43),(0x39431a,7,51),(2354,8,8),(6126,8,9),(4890,8,10),(5027,8,11),(5053,8,12),(0x9ee842,8,34),(2168,9,9),(5178,9,10),(3301,9,11),(3707,9,12),(2446,10,10),(5207,10,11),(4582,10,12),(1164,11,11),(4785,11,12),(37223,11,43),(0x3f3ea0,11,46),(0xca8a7,11,54),(1954,12,12),(0xc54e1,15,34),(0x59f75,16,46),(13119,16,49),(0x24b58,20,49),(0x1ef38,22,49),(0x2596d,24,34),(0x1cca9c,24,36),(3469,24,39),(0x27b1a,24,48),(0x6d7fb,24,51),(0x5e80c,24,54),(47203,26,56),(0x10b5d3,29,36),(42070,29,44),(0x5f15b,29,46),(0x9a6a7,29,49),(42708,29,51),(0x5e3fd,29,56),(34658,31,48),(0xa1251,31,49),(77233,31,50),(0x3d374a,34,36),(39750,34,38),(5804,34,39),(58948,34,43),(48028,34,49),(0x1b0092,34,50),(0x57915,34,51),(0x362b1,34,55),(0x148157,34,56),(35821,35,43),(0x458e92,36,46),(0xa44f5,36,49),(0x21b5d1,36,54),(15083,37,43),(325,38,43),(79,43,52),(12157,43,56),(0x9a2fa,44,49),(0x7e723,46,48),(0xbd6f5,46,49),(0x1a7534,46,56),(0x4e4bd,48,56),(0x124430,49,50),(0x8f1e5,49,51),(0x12de63,49,56),(0x4498b,50,50),(0x1c50b,50,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(159,![40,3,-24,0,-14,22,22,38,3,-30,-5,-32,-19]),(801,![11,-12,4,0,-14,-11,-11,-2,40,15,36,-2,-28]),(9794,![4,0,1,0,-2,-2,-2,1,-2,1,2,0,4]),(0x2389e,![2,0,-1,0,-4,2,2,1,0,4,0,-2,-3]),(381,![16,-1,-4,0,-2,-8,-8,17,26,-32,32,-40,-4]),(1876,![6,17,15,0,-3,-11,-11,24,-39,10,-12,-31,40]),(816,![16,7,12,0,-37,3,3,9,-6,40,-22,6,-1]),(1496,![40,5,-5,0,-9,-4,-4,30,17,-20,8,-15,-5]),(1278,![14,25,-19,0,12,13,13,3,-40,-13,-22,-2,13])]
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
theorem conclusion : AffineWireTree.Solves t846 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N846

namespace W113Vega13.C04.N847
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t847
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t847.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x835adc0893d961ab78e,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c02013201310128020b08]⟩,⟨2,0x4971dc87088d7c4eada,0x1001102111000,[.raw 2 0x1f5f57f 17 0x1360130012c01250403020b0131020004]⟩,⟨2,0x164bfc6eaf910bd0ebc,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c02013801350132020708]⟩,⟨2,0x53b23c14880c5b0da0c,0x1100100121100,[.raw 2 0x17df75f 14 0x12c020b04013801360132020708]⟩,⟨2,0x73f1c41edadadeead1c,0x1110210001111,[.raw 2 0x15f7f55 12 0x1320224020b020308013602]⟩,⟨2,0x18bb093acfa5ce366612,0x1102110000,[.raw 2 0x3f5f5ff 12 0x136020131020c0203020008]⟩,⟨2,0x10081c4745c864be2e52,0x1102111000,[.raw 2 0x3f5f57f 12 0x1360203040131020c020006]⟩,⟨2,0xeaa1be7ad3548f99e58,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xc6182b1e5d402e98e56,0x110001001211,[.raw 2 0x35fdf75 21 0x12e02030405350533052d021b021a0418020d0f0f]⟩,⟨2,0x1e2bceb06f4b2d1ce494,0x1000110121100,[.raw 2 0x1fd775f 12 0x12c02070401380135013206]⟩,⟨2,0x934589481f336dd8878,0x1101211001,[.raw 2 0x3f5dd7d 10 0x1280201310222020c06]⟩,⟨2,0x49e31ccb8dd314caa1e,0x11011001211,[.raw 2 0x3d75f75 14 0x13201310128020308012d020b04]⟩,⟨2,0xe8f3ff54b7d4b28c3b4,0x1020110101100,[.raw 2 0x1fd775f 12 0x13302030401380135013206]⟩,⟨2,0x401d9ff99fe50fd0af8,0x1001100111201,[.raw 2 0x1f5f57d 25 0x1932052d142c012b02210a1c0c1802160c1232003715013102]⟩,⟨2,0x3366bd49c98d945bb4e,0x1001102111001,[.raw 2 0x1f5f57d 28 0x193337301e2c192801270821021f0c1c14170a161412018217013102]⟩,⟨2,0xe9f516507d257940f8,0x110012000111,[.raw 2 0x35f7fd5 17 0x13102000401360130012c01250403020b]⟩,⟨2,0xb88dad1f1ccf4bfdf8,0x110012001111,[.raw 2 0x35f7f55 17 0x131020302000601360130012c01250209]⟩,⟨2,0xf4ac18526a618ffeabc,0x1001001010021,[.raw 2 0x1f7ddfd 25 0x13002053805340a312822061f021e021d0418021404101e15]⟩,⟨2,0x616e2cce10cd1c42670,0x1010010200110,[.raw 2 0x1df7fd7 16 0x13301310130022202030a0128020b04]⟩,⟨2,0x35fd8958f0221458c78,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1310222020c06012802]⟩,⟨2,0xeb437bec4a6b9e03c0,0x1110010200111,[.raw 2 0x15f7fd5 21 0x1380137013301320223020b0200020f0136020304]⟩,⟨2,0xb7546a6b6fac8300bdc,0x1110010201111,[.raw 2 0x15f7f55 21 0x1380137013301320223020b040302000211013602]⟩,⟨2,0x2b1eec5fa510ac56480,0x110112000110,[.raw 2 0x35d7fd7 27 0x1af31322d022903276424281f1e1d0a1b1e1801fa13012f020304]⟩,⟨2,0xa46be42e9c3ff1a965a,0x110112001110,[.raw 2 0x35d7f57 31 0x3903802de31022b02291727022602de2401fa1f461d01e61807cf15012f02]⟩,⟨2,0x1136454b80e9bca8e04,0x1100110101120,[.raw 2 0x17d775f 12 0x13702030401380136013206]⟩,⟨2,0x257c44d09e3434a0e98,0x2101001011011,[.raw 2 0x377dd75 10 0x130020b020306013302]⟩,⟨2,0x44be21713027fa169da,0x21001010011,[.raw 2 0x3f7ddf5 14 0x13801360132060133020b020306]⟩,⟨2,0x3668c948afb70b3d662,0x121001010011,[.raw 2 0x377ddf5 12 0x13801350132060133020304]⟩,⟨2,0x12c65d887d2ce92943d2,0x111001020011,[.raw 2 0x357dff5 12 0x1380135013206012c020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t847.length) := [(0x176948f97159e46b2d72,3,38),(0x741604ee50507eac0c,3,39),(0x4939a2dad7c6db6a3310,11,15),(0x1163ca4ea589035a40b4,11,43),(0x21d92839e07137450a52,11,45),(0x1fa5346ecbd5615c33ce,13,48),(0x26d5f6160c0d33344590,13,50),(0x1267c5fd4a1206720d54,13,56),(0x3cc4f8e96457d8f27826,14,48),(0x2265179666fd9c32b8e8,15,24),(0xd9eab7d9c0476911d6,15,44),(0x1ae3099637cfffd23f6c,16,24),(0x5ef2f4dc5ced55480806,16,46),(0x2fed818e145d8a8be092,16,56),(0x57b3555a5cf1e683de8,18,18),(0x31b5b9e9adaccf0daf34,18,34),(0x1b0cab24fab7382e1ac,18,43),(0xd432093c45d7e6f4c36,18,46),(0xca2a07e1ba13c10cc7a,18,53),(0x1771090ca2eb31517734,18,56),(0xad8a371d858a5a118af4,20,34),(0xcb44b2881a91a3b6bf8,22,29),(0xfd29dad5c896131a1ea,22,50),(0x1ccb1173c33868a1b14,24,24),(0x29b1618b481e73e38018,24,35),(0x3cd585a5e25b5c2e81c,24,43),(0xfd18b2078d974065204,24,49),(0x772ff3951f172ec3822,24,56),(0x276aaabe2424d9299ce,25,48),(0x3064662c1c5d4e4c26ee,25,50),(0x11dd1d50a3c535d05cdc,27,54),(0x342e3194292af933bbb4,29,34),(0xac30c5919b198b831d72,29,46),(0x436b96eb16629026efa,29,52),(0x192db89dda05bf46bcd4,29,54),(0x5704ec9151268d8b1742,29,56),(0x1723eeac89e4e5ac2b1c,31,31),(0x1fe27bb52cd1258bb888,31,46),(0x1d37478cca4c6c908d22,31,49),(0x430c978ecf47f5048f76,31,51),(0x879ced287e07135e8c6,31,56),(0x24d5ea504ea3ed2fef58,32,36),(0x18306d4597cf64945cc,34,38),(0x6526701c828f6e3bef0,34,39),(0xb2d24503945f121dbae,34,41),(0x8d3dd14de5f3e80aa3a,34,42),(0x31a57368766d8135f8a,36,43),(0x9e78999b7897969f04,38,49),(0x34f80b021d1d193ce3,39,43),(0x9056b506ee13f2855b5,39,49),(0x201ef70b3d3fb9de8dd,39,50),(0x328d4da610cece29403,39,54),(0x264a8070d10fa93462,39,56),(0x450c9718202ac28c466,41,56),(0x2440048ab753696a2c7,43,45),(0x2ec18d9cec66882db04,43,50),(0x53c5bbd2329f191ef9,43,51),(0x1a2a950dc500a3a7f855,45,45),(0xa1dd77b6df18ad2a7d0,45,55),(0x1cd2e951ae2991c727af,46,55),(0x205a4a9d14bc78585ce,48,48),(0xba03ca5a564a8e5d8772,49,50),(0x10df638d4befea1cbd128,54,54)]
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
theorem conclusion : AffineWireTree.Solves t847 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N847

namespace W113Vega13.C04.N848
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t848.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 35 → CachedRows.Data := ![⟨2,0x5bf2f442be91bfb635b00d2,0x1101211001,[.raw 2 0x3f5dd7d 10 0x1280201310222020c06]⟩,⟨2,0x66486b1acce2f49f10b738,0x10110200110,[.raw 2 0x3dd7fd7 27 0x1937193619321931012b01276424642232073213012f020b020306]⟩,⟨2,0x7a2cf548205062f39bd18ac,0x110112001110,[.raw 2 0x35d7f57 33 0x6e376e3401dc316e3003276e240821761f081e161d4a185810080d03a91b012f02]⟩,⟨2,0x5b61935a45d82fb89b840d4,0x1001001010021,[.raw 2 0x1f7ddfd 31 0x130021e371e342331012b01be221a1f0e1e0e1d021a0e182610320701a019]⟩,⟨2,0x2e44531701e8ddb47a66fac,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x130020133020b020306]⟩,⟨2,0x138d3d83f573fdd2b823e52,0x2101001010011,[.raw 2 0x377ddf5 10 0x130020b040133020304]⟩,⟨2,0xbfe3ee3523c2ffb86820746,0x1101001020011,[.raw 2 0x177dff5 43 0x130020b040adf3704a6360293332c2b04290784240cf22201be1f6e1e281901961803e00f0e88070cf21b]⟩,⟨2,0xc0510b7b85e6d3b451f3e42,0x1102110000,[.raw 2 0x3f5f5ff 12 0x136020131020c0203020008]⟩,⟨2,0xc39fae04718682735f8ea4,0x1102111000,[.raw 2 0x3f5f57f 12 0x1360203040131020c020006]⟩,⟨2,0x6bcedb92c7856f1e4e76008,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x7306267256c96b44af5b95a,0x1100100121100,[.raw 2 0x17df75f 15 0x12c020b041937012b012932071909]⟩,⟨2,0x4e9374ff3dccf04034b6a4c,0x1000100111200,[.raw 2 0x1fdf57f 19 0x12c02053705310a23061b021a020e0a0b140f]⟩,⟨2,0x23d67563ba2b04dcafbc126,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020537053505310a22021f021d021a040d0a070f13]⟩,⟨2,0x24a0d5bea2da4b217a6fbb8,0x1001002010011,[.raw 2 0x1f7fdf5 27 0x130020537233428330f3101263c230a221a1f021804120a034617]⟩,⟨2,0x143c3387882cf660f17c692,0x10112001110,[.raw 2 0x3dd7f57 17 0x1937012b012732243207190b012f020b04]⟩,⟨2,0x2fc8753b3e1e85905c2c700,0x1110210001111,[.raw 2 0x15f7f55 12 0x1320224020b020308013602]⟩,⟨2,0x30b0ce2820c22e4e28cf74c,0x10112000110,[.raw 2 0x3dd7fd7 25 0x1937193619321931012b0127642432073211012f020b020306]⟩,⟨2,0x590fefceaac575e7c5d5812,0x21101010001,[.raw 2 0x3f5ddfd 18 0x1370135013202240801310222020c020308]⟩,⟨2,0x1e39085b1649b89af286348,0x1001002110001,[.raw 2 0x1f7f5fd 33 0x12f026e376e3401dc316e3003276e240821761f081e161d4a185810080d03a91b]⟩,⟨2,0x3ea86b3cfa6f3257c7ca798,0x1001002111001,[.raw 2 0x1f7f57d 27 0x12f02030401af31322d022903276424281f1e1d0a1b1e1801fa13]⟩,⟨2,0x6dcd784fc7d475ec422e3ee,0x1000110121100,[.raw 2 0x1fd775f 23 0x12c02070414371434142e012b2822081d021c120d4111]⟩,⟨2,0x19371bb8051ea321a4cd22a,0x1020110101100,[.raw 2 0x1fd775f 23 0x13302030414371434142e012b2822081d021c120d4111]⟩,⟨2,0x18827c270bd15bd5c8e2ef4,0x1001100111200,[.raw 2 0x1f5f57f 33 0x196373232642d062b01276422141d50180a143c121e11281002c5190131020004]⟩,⟨2,0x8076d39b6d741efd5f37e56,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813012e02]⟩,⟨2,0x2b1aee701b17f031d8b2b3e,0x110012000111,[.raw 2 0x35f7fd5 17 0x13102000401360130012c01250403020b]⟩,⟨2,0x5ebb0bb6dd37fef6ee351d0,0x1010010200110,[.raw 2 0x1df7fd7 25 0x13301310130022202030a05370a350a22041f021a04120f0d]⟩,⟨2,0x4d40c636e10bdc43540c0e4,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1310222020c06012802]⟩,⟨2,0x2fad52749d13f8fcb8c1af4,0x1110010200111,[.raw 2 0x15f7fd5 14 0x13202240223020b080136020304]⟩,⟨2,0xdcb4745a6c0a0124b22dba,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13202013402]⟩,⟨2,0x4a63936d129e61399f8f18,0x1010110000121,[.raw 2 0x1dd7fdd 16 0x132022404013401310130022202030a]⟩,⟨2,0x1d4b8f79b0177f0034f78ae,0x1110110000121,[.raw 2 0x15d7fdd 18 0x1320224020b06013601310130022204030a]⟩,⟨2,0x6e9380ae23238b0dbdf84d0,0x11001020011,[.raw 2 0x3d7dff5 15 0x1937012b01291907012c020b020706]⟩,⟨2,0x40ed31c395ddb4348261b0,0x1020010101110,[.raw 2 0x1ff7757 22 0x13301310130022204030a0137013501320224020b0a]⟩,⟨2,0x21a9c008719570c5905fd3c,0x1111010000211,[.raw 2 0x1577ff5 12 0x132020b040131012c012806]⟩,⟨2,0x413c9a326248b5f47745792,0x110102011001,[.raw 2 0x35dfd7d 27 0x1370224020b063231322f032b032732220a190a1814170a0e6413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t848.length) := [(0x436ca0cfd716d435f99da6e,11,43),(0x3571c86cd173020469db944,12,43),(0x2c1ea06a55a60c8c7cccd556,13,48),(0x40b5b8f214097e1db362ec2,13,50),(0x3c59e556ff175351f04de8,16,16),(0x130fc21ed437ea0728ec63e,16,43),(0xdda184901c571687f459714,16,50),(0x8ad87fb47f3bdbccd4c43cc,18,18),(0x2af0ee0b2856fd25cf40a86,18,43),(0x1991512935a0e020c780dab8,18,53),(0x2a59009dcb8d1c317ad254,22,22),(0x216fd902cb774a6fd45178,22,39),(0x1ce69bd722ee6000ddb54f6c,22,50),(0x1a48d8a3d7a6fa896484120,23,25),(0xf66cfb2345107d87403733a,23,55),(0x1c9a625dc01c425a9a701b8,24,24),(0x3e92fb773d837611aabcc5a,24,38),(0x1477a792a96aaedb19bfdca,24,43),(0x4502e480db5955a55ba8a4c,24,55),(0x327b3cf75502ce0bd2e7ca8,25,25),(0x14760f8a51482fbe452baa,25,39),(0xc1cfcc087501ad773faa33e,25,48),(0x210160cd386f8504569fbbea,25,50),(0x2f5c08b97a6e39c13c5bf3c0,27,49),(0x442ccb725b5145d02347358,27,54),(0x76c211dc4fa3deab92d548,27,55),(0x25968fa0795d5c75850fff4,29,32),(0x2118b3ae5892cd958ecab6,29,43),(0x37574c402088f880baf7b3f2,29,46),(0x476ad3dc154d40b4484c93a,29,55),(0xd0a351c864f4b6c4b8399b0,31,31),(0x82a3f8cd278de7b9bc2e4,31,32),(0x13fb41b6b34ba1f3597152c,31,38),(0x3e419e25cf7cd46cd20858,31,39),(0xc01dd26916385b0c2b98c6a,31,49),(0x12deb130fd50fb02eb8f9bd8,31,51),(0x1b166892662d018ff832bec0,32,36),(0x671091bc1a0c8cd14b8ad6e,33,55),(0xc53d74518cccbce6916a98a,34,38),(0xd87dfed76a1c47d3d59ff84,34,39),(0xb5794aa2f98afbfec48051a,34,41),(0x623b2479dbf7ed59fcdd66e,34,42),(0x5ab7649c3d7ace3fc45f102,36,38),(0x24b806ca267342fcac1fa4e,36,42),(0x3ff193757dba3b0085c5426,38,55),(0xca24766ec79d7b57870ba,39,43),(0x62e21985321441127feefeb,39,48),(0xa30411135dbd15e6eadde41,39,49),(0xae72fd7a509247369ebfc,39,50),(0x3031136a4acf42d6a61b37e,39,55),(0x18c88d75872e653b30b9784,41,48),(0x4bfe0a8361200585c731d66,41,55),(0x4c15a75f5495df2c9161e,42,48),(0x26ec921e088481cb03f3377,42,54),(0x383d48843d4fc5eb61b0dce,43,45),(0x2794fc3193d7472462028d2,43,50),(0x6955e99b46a92eba95d378fb,54,54)]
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
theorem conclusion : AffineWireTree.Solves t848 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N848

namespace W113Vega13.C04.N851
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t851.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x235d0c6b3c1ae1278,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1310222020c06012802]⟩,⟨2,0x170574534939e2d3c,0x1000110121100,[.raw 2 0x1fd775f 16 0x12c020704013301310130022202030a]⟩,⟨2,0x542f1989861c26378,0x1210010000111,[.raw 2 0x1df7fd5 8 0x134020132020904]⟩,⟨2,0x5f52976efe70aab18,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x5a5af1ab0ea103dc,0x1000100121100,[.raw 2 0x1fdf75f 16 0x12c020133013101300222020702030c]⟩,⟨2,0x11c6035b2f7a035be,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d02012e02090207020308]⟩,⟨2,0xa9b21757ea2557aa4,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x5a54f6789037ad3c8,0x111101020001,[.raw 2 0x355dffd 16 0x1330201310130012c0222020702030c]⟩,⟨2,0xe177cfc00d459764,0x111011001211,[.raw 2 0x3575f75 12 0x12e02090207020308012d02]⟩,⟨2,0xfc18011cee2d094c,0x110110200110,[.raw 2 0x35d7fd7 35 0x1e3201b931192d012901a02403d622081e141d2a1b14180c141410029d19012f020304]⟩,⟨2,0x71d54de77d45f4ab4,0x110112000110,[.raw 2 0x35d7fd7 27 0x1af31322d022903276424281f1e1d0a1b1e1801fa13012f020304]⟩,⟨2,0x6bc5ea4a4e1718cdc,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013402]⟩,⟨2,0x12f15dbdddf41773e,0x1000010121110,[.raw 2 0x1ff7757 16 0x1310130012c0222020702030c013302]⟩,⟨2,0x26ecf131a81a7618a,0x110001001211,[.raw 2 0x35fdf75 35 0x12e02030419347d33019631322f01962d012b042a07293222141b281a01d21803f419]⟩,⟨2,0x60ee68427f2379dc,0x1001001020011,[.raw 2 0x1f7dff5 16 0x1300201330131012c0222020702030c]⟩,⟨2,0x4dd4da9ee6772a388,0x1001001010021,[.raw 2 0x1f7ddfd 21 0x1300205311422021f021e021d021802100a030f11]⟩,⟨2,0x155ed5c35a577dcc,0x1001001011021,[.raw 2 0x1f7dd7d 35 0x1300203041e3201b931192d012901a02403d622081e141d2a1b14180c141410029d19]⟩,⟨2,0x271b03945e7e63d62,0x100101211000,[.raw 2 0x37ddd7f 21 0x1320219341933012b012932220a18141614156411]⟩,⟨2,0xc67c7f708f412baa,0x110100121100,[.raw 2 0x35df75f 16 0x1330131012c022202030a0130020704]⟩,⟨2,0x9d6524952fd8c8f18,0x111001020011,[.raw 2 0x357dff5 16 0x13301310130022202030a012c020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t851.length) := [(0x2c39fa4441cd105668,3,16),(0x784c1aa4b3bdaf8bc,3,19),(0x82a18e8d796d25d4c,3,29),(0x25ba9bd2e2154f998,3,33),(0x10929ce55c5dd385a,3,41),(0x3dbcb83bb9040dd8,3,42),(0x1a2bf064ca573f21c4,3,52),(0xf0ed987059cc6b3b28,7,36),(0x25ff917f6b174c7ae4,10,29),(0x48226d43e2c4eea58a,11,44),(0x168afbed537c2092c0,13,48),(0x25f1efd5e6e633e78,15,49),(0x12fd83707b714b715c,16,34),(0xab150674590f37660,18,50),(0x858ea7ffdf41262c8,19,34),(0xe681c63679a3ad016,19,48),(0x68c209472eeb5470,19,50),(0x27db6194ccac2bcb14,20,40),(0x228a251d71ff468aec,20,49),(0xa774d41fb934376f6,20,51),(0x3626b0d9fddf51874,22,27),(0x2baf46e2cb2839208,22,29),(0x3b1ee3229d69e9334,22,31),(0x113da5e7a549ac6410,22,34),(0x105083df66e0ee806c,22,40),(0x2931d9da2b14585518,22,52),(0x1ab1948959dbb0c54,24,24),(0xf81c55a20158aef90,24,36),(0x1cfdb363884562eb0,24,43),(0x157080521131f5ada8,24,45),(0x9764501c6e6d4351e,24,49),(0x76f42f4261d60106c,26,36),(0xc4f723226d3c77334,26,48),(0x7b28fce1a67f60254,27,49),(0x24872b69d7886243c8,28,34),(0x5892aa70cfe9270a,28,46),(0xe7644b67a7dac400,28,48),(0x109d4767e2a26451cc,28,50),(0x63e049c3ed5a3a734,29,34),(0x43a20900f26cc92d1a,29,46),(0x9776a1aae3629e41c,31,47),(0x16ef66418359d58736,31,49),(0x2e0b649ac25811294,33,34),(0x2188de9975ebefddfe,33,50),(0x38edf5ee92a69ce44,34,39),(0x3390af3f26ba66982,34,41),(0x21adc4adb09cd6922,34,43),(0x2bef9a1eb9b695d10e,34,48),(0xf59ebc2beb576c10a,35,48),(0x54b524b29580a3632,35,52),(0xa7bf1062ce9355b36,36,40),(0xa83d3961fc9c90f6fe,36,51),(0x6764255c92ece1cd,38,49),(0xcbbcd14a91b85e3f,39,40),(0x2ebb46c12fdc13bb,39,43),(0x2331978b99915436a,39,46),(0x22aeeb1f686e2153,41,48),(0xeace80d4682d9017,41,49),(0x253fd091fdff7f377,42,49),(0x39349ff87b0c2055,43,44),(0x3db665a80fbaf90,43,45),(0x169170e22b18c8525,43,48),(0x2580252cf36c3dec1,43,50),(0x2e487356e5e4f7a93,43,52),(0x7ff8f447f30ae772f2,44,52),(0x31aef83974be40791a,45,50),(0x823f467be98c804ae,46,46),(0x2a3e84db4a626441c6,46,50),(0x300cb6f7ba8c34fc6a,46,52),(0x649227f1b55a1e4761,49,52),(0x2cbecb289f3110441,50,50),(0x262ac6847323df75e6,52,52)]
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
theorem conclusion : AffineWireTree.Solves t851 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N851

namespace W113Vega13.C04.N853
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t853
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t853.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2db90,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c02193519331e31012b3223021c0c1b021a0a160c0e5515]⟩,⟨2,59155,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12e020c020706013402]⟩,⟨2,85334,0x110110101120,[.raw 2 0x35d775f 30 0x19352d322d31012b018c22121f021e0a1d0a1612140a100a0f7819013002]⟩,⟨2,0x31777,0x111001020011,[.raw 2 0x357dff5 16 0x13301310130022202030a012c020704]⟩,⟨2,14778,0x111011000211,[.raw 2 0x3575ff5 25 0x193519331e31012b3223021c0c1b021a0a160c0e5515012c02]⟩,⟨2,45051,0x110012001111,[.raw 2 0x35f7f55 17 0x12e020702030601340130012d01250209]⟩,⟨2,3049,0x1001102110000,[.raw 2 0x1f5f5ff 17 0x1340130012d01250209012e0207020306]⟩,⟨2,0x21ce0,0x1001102111000,[.raw 2 0x1f5f57f 17 0x1340130012c01250203020b012e020704]⟩,⟨2,732,0x111101020001,[.raw 2 0x355dffd 16 0x1330201310130012c0222020702030c]⟩,⟨2,50229,0x1101211001,[.raw 2 0x3f5dd7d 10 0x1280201310222020c06]⟩,⟨2,2987,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,14189,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1310222020c06012802]⟩,⟨2,65654,0x1110010200111,[.raw 2 0x15f7fd5 12 0x12e0222020c020708013402]⟩,⟨2,44301,0x110110201110,[.raw 2 0x35d7f57 30 0x19352d322d31012b018c22121f021e0a1d0a1612140a100a0f7819012f02]⟩,⟨2,9123,0x1001001020011,[.raw 2 0x1f7dff5 14 0x1300201350131012c0222020a0a]⟩,⟨2,43554,0x1001001010021,[.raw 2 0x1f7ddfd 30 0x1300219352d322d31012b018c22121f021e0a1d0a1612140a100a0f7819]⟩,⟨2,33504,0x110112001110,[.raw 2 0x35d7f57 33 0x643201fa31643001270426322401821f321d32182814281002ac0303db19012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t853.length) := [(1356,0,0),(2745,0,1),(2923,0,2),(3405,0,3),(3441,0,4),(2978,0,5),(3040,0,6),(2509,0,7),(3898,0,8),(1907,0,9),(2721,0,10),(2485,0,11),(3411,0,12),(798,1,1),(1804,1,2),(3751,1,3),(4451,1,4),(3468,1,5),(3387,1,6),(1534,1,7),(4276,1,8),(1784,1,9),(2542,1,10),(2249,1,11),(3686,1,12),(1541,2,2),(3413,2,3),(3882,2,4),(3254,2,5),(3180,2,6),(2395,2,7),(3740,2,8),(1966,2,9),(1730,2,10),(2416,2,11),(3291,2,12),(1250,3,3),(2175,3,4),(2660,3,5),(2703,3,6),(3990,3,7),(2315,3,8),(3709,3,9),(3426,3,10),(0x4de32,3,11),(2392,3,12),(0x690cb,3,15),(0x1e3593,3,16),(9819,3,29),(0x1d6d59,3,34),(0x2a1d65,3,36),(0x146326,3,44),(0x8e7fd,3,45),(0x17461f,3,50),(0x168724,3,51),(0x9e68d,3,53),(788,4,4),(2672,4,5),(2704,4,6),(4053,4,7),(2164,4,8),(3943,4,9),(3459,4,10),(2902,4,11),(1776,4,12),(1339,5,5),(2690,5,6),(3431,5,7),(2084,5,8),(3641,5,9),(3351,5,10),(3790,5,11),(3057,5,12),(1349,6,6),(3455,6,7),(2122,6,8),(3648,6,9),(3346,6,10),(3798,6,11),(3062,6,12),(1046,7,7),(4909,7,8),(1222,7,9),(2190,7,10),(2039,7,11),(3834,7,12),(943,8,8),(3692,8,9),(3828,8,10),(3754,8,11),(2510,8,12),(1221,9,9),(2678,9,10),(3017,9,11),(4030,9,12),(1780,10,10),(2547,10,11),(3332,10,12),(90893,10,34),(0xa318f,10,48),(0x5bb3e,10,53),(1107,11,11),(2776,11,12),(27199,11,43),(0x193ec6,11,46),(947,12,12),(0x3f9d40,12,34),(0x118423,12,48),(0x1d5e3,13,22),(19009,13,29),(26373,13,46),(0x1c073,13,48),(33016,14,22),(9826,14,43),(0x4336a,15,36),(24319,16,22),(0xc37e5,16,46),(0x335c5,18,45),(0x2eaa1,18,52),(0x86a45,20,34),(0x6e666,20,49),(88260,20,52),(0x1e85d,22,22),(64893,22,31),(0x37b4e,22,49),(0x2c9d8,22,51),(0x77f3c,22,53),(0x4a268,24,45),(0x37471,24,50),(80423,29,29),(0xa8bfe,29,34),(60377,29,37),(0xa4a47,29,46),(14890,29,49),(0x18dd5,29,50),(17004,31,49),(0x4c21d,31,51),(0x46b6e6,34,34),(0x68f05d,34,36),(83566,34,39),(0x163dc0,34,44),(0x17039e,34,48),(0xfa02e,34,51),(0x2cdc0d,36,49),(0x1f0a44,36,51),(0x13827a,36,53),(945,39,43),(3104,39,52),(23460,43,49),(69416,44,44),(59143,44,53),(44675,46,51),(0x27cc1,46,53),(0x7df05,48,48),(86406,48,50),(0x38237,48,51),(0xe4632,49,51),(0x1c257,49,53),(0x7fe07,50,51),(0x64c70,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1249,![4,1,-3,-7,-29,21,21,-3,19,14,-7,-40,-39]),(446,![16,13,-31,4,6,-8,-8,9,18,-9,40,-11,0]),(511,![21,-4,31,5,2,-14,-14,40,25,-38,-23,-17,-2]),(331,![20,35,21,-23,-29,-16,-16,40,-37,33,18,18,-23])]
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
theorem conclusion : AffineWireTree.Solves t853 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N853

namespace W113Vega13.C04.N854
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t854
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t854.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1a00887d87347474eebbb8438,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x19e57d1c637e3c53ef24e3c7e,0x1000110121100,[.raw 2 0x1fd775f 16 0x12c020704013301310130022202030a]⟩,⟨2,0x1800ecffd1694f117307b13c6,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x9bf164aca6d767cdd64b74f8,0x110112000110,[.raw 2 0x35d7fd7 27 0x1af31322d022903276424281f1e1d0a1b1e1801fa13012f020304]⟩,⟨2,0x89d1122107513eb4d0dfd61c,0x110110201110,[.raw 2 0x35d7f57 21 0x5311422021f021e021d021802100a030f11012f02]⟩,⟨2,0x70fe348c403ccc586dc2896,0x110110101120,[.raw 2 0x35d775f 21 0x5311422021f021e021d021802100a030f11013002]⟩,⟨2,0x20d78421b40723d84ae2c847e,0x111001020011,[.raw 2 0x357dff5 16 0x13301310130022202030a012c020704]⟩,⟨2,0x8a06b2b88a1265a09f9e81e2,0x110012000111,[.raw 2 0x35f7fd5 17 0x12e02070401340130012c01250203020b]⟩,⟨2,0x85e666fa5d3a502158990e38,0x1011010200110,[.raw 2 0x1d77fd7 23 0x5350a31053005250a22021d041804160f110132020004]⟩,⟨2,0x4819daa63d22fa8ceb891740,0x1110010200110,[.raw 2 0x15f7fd7 10 0x135020b020706012802]⟩,⟨2,0xc95b1b15b84783e67cd81c10,0x121101010001,[.raw 2 0x375ddfd 10 0x1330201350207020306]⟩,⟨2,0x4d840f8d6c83da09c9bf0b56,0x121101011001,[.raw 2 0x375dd7d 10 0x1330203040135020704]⟩,⟨2,0x12055f574dfa033c78f09b5c8,0x101101211001,[.raw 2 0x375dd7d 10 0x128020b040135020704]⟩,⟨2,0x523314ba8ede3e5abc6a0fd8,0x1001102110000,[.raw 2 0x1f5f5ff 17 0x1340130012d01250209012e0207020306]⟩,⟨2,0x1304ae3ec052b9047d4d3f2ec,0x1001102111000,[.raw 2 0x1f5f57f 17 0x1340130012c01250203020b012e020704]⟩,⟨2,0xd3a2e9c0c2761e360ef37642,0x1102111000,[.raw 2 0x3f5f57f 10 0x13402012e020c020706]⟩,⟨2,0x19fab23c030a381ff9ab9c9c,0x1001001020011,[.raw 2 0x1f7dff5 16 0x1300201330131012c0222020702030c]⟩,⟨2,0x194fb1c870d40436f33e019c0,0x1001001010021,[.raw 2 0x1f7ddfd 21 0x1300205311422021f021e021d021802100a030f11]⟩,⟨2,0xf172ee18773db9c670db1b98,0x110012000110,[.raw 2 0x35f7fd7 30 0x13102193519331e301e2c192801270821021f021c1e170a161412018219]⟩,⟨2,0xf7dde3759289554dacffd30,0x1020010100110,[.raw 2 0x1ff77d7 10 0x1350207040133020304]⟩,⟨2,0x11fad3b122773595b15b04aee,0x1020010101110,[.raw 2 0x1ff7757 10 0x1350207020306013302]⟩,⟨2,0x516fc6c9b833e4b6ceead97a,0x1010010200110,[.raw 2 0x1df7fd7 10 0x1350207040128020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t854.length) := [(0x9ded37055f6d1a9d19a24e4,3,13),(0x1413cf8654a6672fad0c66fc4c,3,16),(0xa135bb2a41a2900ea09e28324,3,18),(0xfef1373817d00db5160d88210,3,36),(0x5d2c3d1bcefaf2efb75e0470,3,41),(0x858134bf7367679f3a19610,3,42),(0xa2baa8623bc103babd4983912,3,51),(0xafef5841aa502d32706d9ddc,7,22),(0x270909e68db906bfc1770ea00e,9,48),(0x67c741f5e57425c9c64bc1c70,11,15),(0x1fbc9f1f3c2ffe6f15d99fbb64,11,44),(0x1208f29e280bb3c2f62bc2f7dc,11,46),(0x17d469d1b1130a38653babff30,11,48),(0x74c12536746bb9c96e23f3bac,12,34),(0x348baf490fba4c0290190724,13,31),(0x5ecc57c5b53ab83bcfe279a0c,13,48),(0x6952382c50b02556353262e04,14,34),(0x35c4b19310ef1238096a7254,15,31),(0xb9d447a877051ecdee325840,15,36),(0x3bb8163b2329d8fee82333d18,16,34),(0x8064f5f7114f1d1fb66ce1e,16,43),(0x3f50f125e5c21b44277481ec6,16,46),(0x529e6cbdccbfa1053e5d71608,16,49),(0x16504700ae48cfe427607f0e0,17,48),(0xc332e4a3b46e4ce803882a000,18,34),(0x3951674e622bc9dc0fa617a78,18,35),(0x1a437884688b3e260b538104,18,43),(0x1d51e61a15c6c2973b0f3d762,18,46),(0x214300ae2155056628692429e,18,48),(0xa5671c4a3ca95e52201797ae,18,49),(0x65cb930ae47968dece4ef58ac,18,50),(0xeef7b324994e160b4d9bd6c44,20,34),(0x4f92b03eb18ff8e509749761c,20,49),(0x1dea1754a7b4c52bcd745200,20,52),(0x7ff502ded0abd876584e3afc,22,29),(0x25a29d179dd33e589e5e1ba7c,23,51),(0x1b4c5256394f1af7b8601e334,24,24),(0x1ac0ebd176154f146438358,24,39),(0x1ad52a9f88be4adf878a286,24,43),(0x23de0ec5c22a78e7dfb33ca80,24,45),(0x268ffc1dcdcd2c48390dca5d2,24,50),(0x1fde7279a29b457af8d1fc730,24,53),(0x28ee88b4c5c2313a74e784824,27,46),(0x87e5e870501d22404d8f61d14,27,49),(0x1de1ab1badc2a24fccce21f34,28,48),(0x23d79de31e757fac4e0bef9f8,29,34),(0x51df68ed8ad9e95c533397424,29,46),(0x173574d7694e1b5dee7c528d0,29,48),(0x5afb263a23eb36c58d59b1352,29,51),(0x1a1e86930c19a8aef7ec3b71e,29,53),(0x77ae9c7ebce366eaced2ed1b4,31,51),(0xea43bee901bde2598694158dc,34,36),(0xbc2d1176152037bb17d68a46c,34,37),(0xf362a28cb84b92749a0b13a5c,34,51),(0xf749c6cfde9fb5f0f6a62676,36,43),(0x4f32106474e7413c63d2bebee,36,49),(0xeedeb4f0c370e57349e7ca684,36,50),(0xa0b503fe370ed498b6adacc,43,48),(0x476df3cdb36c363aaf82b76cc,48,53),(0xdc32f7a2375ede87744bfa919,50,51),(0x465a8a82d48d2164697030da3,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x902b6c731a1750ef86bccea4,![3,-2,4,-1,1,-1,-1,4,0,0,-4,3,-1]),(0x123b64086b0ba025fc5204c,![8,21,0,-40,-6,8,-17,0,-19,11,9,-6,4]),(0x2ee1d04df20f88b44a62888,![3,-5,-6,3,33,-18,-18,-6,-10,-26,23,28,40]),(0x167a9be5d3ec17711231b60,![35,-28,40,-4,-21,-7,4,40,-11,-12,-4,16,2]),(0x221efbbe15a7b454a75bec4,![24,37,-7,-11,-20,-9,11,-7,-40,6,13,-8,11])]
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
theorem conclusion : AffineWireTree.Solves t854 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N854

namespace W113Vega13.C04.N856
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t856
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t856.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xabd8a776f41336a03bc,0x1000010101120,[.raw 2 0x1ff775f 24 0x133020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x5620efb3d67299d9f9c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x134020132020904]⟩,⟨2,0x14e63339907726c64d6,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13402012b192801261907]⟩,⟨2,0x64b388fa83de454c34,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x1a477b67b75e504b1cde,0x1000010201110,[.raw 2 0x1ff7f57 30 0x133027d3102de2f7d2d042b092901fa22321d02981c018c1b5a0f06b915]⟩,⟨2,0x3370a5169b37b75caa0,0x111011000211,[.raw 2 0x3575ff5 10 0x12e0209020706012c02]⟩,⟨2,0x12416744629969846f0c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x128e6c92aa602ed8db86,0x111101010021,[.raw 2 0x355ddfd 24 0x329012702261e21661d0a1b141a0a160a12029813013302]⟩,⟨2,0xe156b7259f0fe34383a,0x1110010000121,[.raw 2 0x15f7fdd 23 0x1340205330a32053105300528041d0218021602140a13]⟩,⟨2,0x11a1f7eb3a5600a83eba,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x658d76f7f9396467284,0x110112000110,[.raw 2 0x35d7fd7 27 0x1af31322d022903276424281f1e1d0a1b1e1801fa13012f020304]⟩,⟨2,0x20bf811df2d51db2980,0x110110201110,[.raw 2 0x35d7f57 21 0x5311422021f021e021d021802100a030f11012f02]⟩,⟨2,0x334364298a697138d60,0x1001001010021,[.raw 2 0x1f7ddfd 21 0x1300205311422021f021e021d021802100a030f11]⟩,⟨2,0x1640642763450e5418a,0x1001001011021,[.raw 2 0x1f7dd7d 35 0x1300203041e3201b931192d012901a02403d622081e141d2a1b14180c141410029d19]⟩,⟨2,0x7106f8a4e531539145e,0x1101111020,[.raw 2 0x3f5d57f 23 0x5330a32053105300528041d0218021602140a13013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t856.length) := [(0x23fc5bc555425955ac8,3,39),(0x329c09e3b19731d8c6c,3,42),(0xbd9dde5a484b2f491e,3,43),(0x6a625566fe001980fac,4,38),(0x2cfbfaabc80f46024044,10,23),(0x11d284cbbc05f22fb514,10,27),(0x99fe92b261c0d818a21c,10,31),(0x67fca76516426c0e00c,13,23),(0x1383228f96888c87d54,13,24),(0x86020fef9c92666efd8,13,31),(0x11a00223d8f49a054648,13,44),(0x4c2e88fbc1da19c3f6e,13,45),(0x365b309ddb90d3cefdd4,13,48),(0x1294040760701f33cdd0,13,52),(0xe7abce3dc88fdc5aa58,14,46),(0x1a35cb8a0eab29cfd90,15,15),(0x5522145d6ed7200f52e,15,44),(0xe10d2621e6a57354232,15,45),(0x15ab59763dbdb502bca,17,50),(0x4ab00548ec42788dc4e,18,46),(0xf93f038539829246f4,18,51),(0x65669030a725e01e5e8,18,52),(0x29555ec99b7e647f7374,20,24),(0x393cbfd1a904cddef512,20,49),(0x18d18c74fafc2bb1d4c,20,50),(0x1427acc4bb295dfa34,22,22),(0x164b9a25f833bb962ea0,22,34),(0x86cabe594ad47d33b52,22,37),(0x11ea66ef2041f4a779cc,22,51),(0x11ae9945f2602337eeba,22,52),(0x274936b1d6ff1195570,23,23),(0x849cea80a96c8822454,23,49),(0x177eaa50d4fcd94ca1a8,24,29),(0x253792f932e60822f60,24,32),(0x2f91f1572e3c93f7e24,24,38),(0x2b372b4afaf4622eb12,24,43),(0x8bd82d462ac8886173a,24,48),(0x28fc4bfdf1f231c520c2,24,50),(0x9430922d426595636,26,39),(0x165f5a1ed7e2041a2686,26,48),(0x12e2e71a40d7769d8c96,26,51),(0xd981242c4bdd27df8bc,26,52),(0x8b2de5b9e50205439a0,27,29),(0x50936dd5067016ebe16,27,48),(0x103f76efac3eec4caa12,27,49),(0xbd676dae76f75ed7448,28,28),(0x24602f99b168727ec6d6,28,47),(0xcf855523e2be4897588,29,29),(0xd8c4f28d0eea6d4b198,29,31),(0x15456efd1ce9e442b5a,29,38),(0x4042074c2dea015976b4,29,45),(0x172e9cf0f8db56969666,29,49),(0x41e38b89bd538a2247c,31,31),(0xa3a674d9c74f6ecf562,31,49),(0x284ae52cc3f45fa2ea76,32,52),(0x120486f4f7bab88eaba,33,49),(0x396cd060a019466dfe6c,33,50),(0x28611ef4059e9d40230,34,38),(0x21e8a09d84b7780c740,34,39),(0x1bcb44d0745578af8b4,35,39),(0x473218d7b7587cbfe96,36,41),(0x1d90575dd768e90b01c1,37,40),(0xdaa817929324d87f86,38,40),(0x850b3145d5f8bcf78e,38,46),(0x17bed1f9094c3fe7e6,38,49),(0x4296ef5cdcc44cbcb7f,38,50),(0x8175a993bfc4cf37aa4,39,46),(0x1a1e6eab1ae688c438e,39,47),(0x1375433c500183a587f,39,48),(0x3c97ab6011314232c3f,39,51),(0xb7203c418d5f2c5d5c,39,52),(0x13f554231b193d8dddc,41,47),(0x5231fec38b4cf41f415,42,49),(0x5a50f1610b944f09343,43,48),(0x5037b5cce6efc38caa6,43,50),(0x4b595b79acff67cdb08,43,52),(0x307036759c601b8072d0,44,50)]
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
theorem conclusion : AffineWireTree.Solves t856 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N856

namespace W113Vega13.C04.N858
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t858
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t858.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4e2c3,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,67412,0x1110012000111,[.raw 2 0x15f7fd5 21 0x533052f052e0a24021f020f040e020d0f11013402]⟩,⟨2,45747,0x1000010101120,[.raw 2 0x1ff775f 24 0x133020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,18450,0x111011000211,[.raw 2 0x3575ff5 10 0x12e0209020706012c02]⟩,⟨2,0x1939c,0x1000010201110,[.raw 2 0x1ff7f57 30 0x133027d3102de2f7d2d042b092901fa22321d02981c018c1b5a0f06b915]⟩,⟨2,32690,0x1001001010021,[.raw 2 0x1f7ddfd 21 0x1300205311422021f021e021d021802100a030f11]⟩,⟨2,0x1f4fb,0x110012000111,[.raw 2 0x35f7fd5 17 0x12e02070401340130012c01250203020b]⟩,⟨2,2220,0x110110101120,[.raw 2 0x35d775f 21 0x5311422021f021e021d021802100a030f11013002]⟩,⟨2,0x33355,0x111101010021,[.raw 2 0x355ddfd 24 0x329012702261e21661d0a1b141a0a160a12029813013302]⟩,⟨2,71962,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1310222020c06012802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t858.length) := [(23169,0,0),(46163,0,1),(45561,0,2),(0x1aad14,0,3),(47049,0,4),(46719,0,5),(46794,0,6),(45639,0,7),(44687,0,8),(45557,0,9),(0x6e70d,0,10),(46858,0,11),(47674,0,12),(0x9891b,0,13),(9471,0,22),(0x76ea4,0,37),(22990,1,1),(46277,1,2),(46192,1,3),(45351,1,4),(46595,1,5),(46654,1,6),(46469,1,7),(46872,1,8),(47032,1,9),(46308,1,10),(45820,1,11),(45453,1,12),(22799,2,2),(46413,2,3),(46398,2,4),(46517,2,5),(46488,2,6),(46052,2,7),(47337,2,8),(46847,2,9),(46025,2,10),(45717,2,11),(45164,2,12),(0x568d70,3,3),(46241,3,4),(46241,3,5),(46208,3,6),(46480,3,7),(46084,3,8),(46016,3,9),(46486,3,10),(46464,3,11),(46589,3,12),(0x5b498,3,15),(0x1cac07,3,34),(0x1e389a,3,36),(0x14d093,3,37),(0x1c11c8,3,46),(0x17ab52,3,47),(0x217902,3,51),(0x27b5ca,3,53),(22343,4,4),(47158,4,5),(47139,4,6),(46702,4,7),(45355,4,8),(46457,4,9),(46713,4,10),(46411,4,11),(46824,4,12),(0x13d154,4,36),(0x1b839a,4,53),(22851,5,5),(45683,5,6),(46458,5,7),(46118,5,8),(45480,5,9),(46504,5,10),(46728,5,11),(46900,5,12),(22865,6,6),(46438,6,7),(46089,6,8),(45531,6,9),(46501,6,10),(46715,6,11),(46887,6,12),(22771,7,7),(45457,7,8),(46258,7,9),(0x4a59a,7,10),(46387,7,11),(46738,7,12),(0x84745,7,22),(0x79977,7,28),(0xd7e82,7,37),(0x22631,7,47),(22993,8,8),(47580,8,9),(45352,8,10),(45892,8,11),(45639,8,12),(23472,9,9),(45976,9,10),(45800,9,11),(45005,9,12),(22972,10,10),(46536,10,11),(47023,10,12),(0x4f824,10,13),(0x35cac,10,50),(0x82b93,10,53),(23233,11,11),(46831,11,12),(0x1047c5,11,46),(23744,12,12),(6439,13,13),(38996,13,15),(0x31f70,13,36),(0x43b2e,13,45),(63557,13,46),(0xd15c3,13,51),(0x2c2de,14,49),(32805,15,15),(86038,15,29),(0x2a453,15,34),(0x1c82a,15,36),(0x3bc19,15,44),(0x278cb,15,46),(57583,15,50),(0x2facd,16,46),(63102,16,49),(0x7005a,20,49),(13433,22,22),(84702,22,47),(52360,22,49),(0x97ff4,22,51),(0xc2562,24,36),(10823,24,37),(23146,24,50),(0x60749,24,51),(13580,28,31),(0x79362,29,36),(0x214ed,29,50),(0x1982d,31,34),(0x35d72,31,46),(0x50423,31,49),(0xe9ca2,34,36),(0xf06fc,34,37),(13468,34,38),(0x14fa81,34,44),(0x1d690a,34,46),(0x1f9aec,34,51),(0x19c2a7,34,53),(0xadb2e,35,53),(0x1cb12e,36,49),(0x83254,36,50),(0xf5563,37,46),(0xb6306,44,50),(29313,44,53),(0x5ff14,45,50),(0x7d5c6,46,46),(0x21354,46,49),(0x14108a,46,51),(0x14a2c3,48,53),(0xd4db7,49,51),(0x159aa5,49,53),(0x704e3,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(960,![7,-22,-5,0,-40,24,24,7,-5,16,6,-7,-6]),(472,![30,-15,-19,7,15,12,12,5,-31,-32,13,18,40]),(1269,![32,-8,-6,-4,4,-8,-8,31,40,-12,25,-3,-16]),(1780,![12,5,40,-11,-22,-15,-15,13,-15,0,6,8,13])]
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
theorem conclusion : AffineWireTree.Solves t858 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N858

namespace W113Vega13.C04.N860
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t860
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t860.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1b93228,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201310209020006]⟩,⟨2,0x13a350e,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c0209040131020004]⟩,⟨2,0x4b23a,0x1001102110000,[.raw 2 0x1f5f5ff 17 0x1340130012d0125020901310203020006]⟩,⟨2,0x30c654,0x1001102111000,[.raw 2 0x1f5f57f 33 0x7d367d34323201c8300227032632220a1d0a181e120a1032030293190131020004]⟩,⟨2,0x51d97a,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813012e02]⟩,⟨2,0x70d664,0x1011010200110,[.raw 2 0x1d77fd7 16 0x13601310130022202090a0132020004]⟩,⟨2,0x15451ec,0x110012000111,[.raw 2 0x35f7fd5 33 0x1310200047d367d34323201c8300227032632220a1d0a181e120a103203029319]⟩,⟨2,0x479b8,0x1011012000111,[.raw 2 0x1d77fd5 23 0x53605350a30052f021f021b0218040e0a0a0f13013202]⟩,⟨2,0xfad982,0x1110012000111,[.raw 2 0x15f7fd5 21 0x533052f052e0a24021f020f040e020d0f11013402]⟩,⟨2,0x715968,0x1001010101120,[.raw 2 0x1f7775f 25 0x133020904053505320530052e1424061d020f020d0a001413]⟩,⟨2,0x10367e2,0x2010110101100,[.raw 2 0x3dd775f 8 0x136020130020b04]⟩,⟨2,0xad2416,0x2110110101100,[.raw 2 0x35d775f 8 0x136020b04013002]⟩,⟨2,0x2638caa,0x111101010021,[.raw 2 0x355ddfd 24 0x329012702261e21661d0a1b141a0a160a12029813013302]⟩,⟨2,0x48c336,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1310222020c06012802]⟩,⟨2,0x809436,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xb7b5aa,0x1000010201110,[.raw 2 0x1ff7f57 31 0x133027d3101e12f01fa2d042b092901fa2202ca1c018c1b280f320d06b915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t860.length) := [(0xb6f7420,0,0),(0xd9e61d4,0,13),(0x74a8664,0,23),(0x5a4434,0,34),(0x5e4dc2a,0,37),(0x58d9a78,3,3),(0x1087854c,3,15),(0x85a8c5c,3,34),(0xce48dcc,3,48),(0x757650,3,50),(0x1724ed40,3,51),(0x1142a98a,7,54),(0x12bbc788,9,51),(0xce4b478,11,13),(0x9860afc,11,15),(0x15e0a320,11,24),(0x241a5bc0,11,34),(0x57ae7656,11,46),(0x16c18ff2,11,48),(0x230b1b84,11,51),(0x8b9fc0,11,53),(0x1202820,12,13),(0x1340f6a6,12,46),(0x33c7680,13,24),(0x5426d00,13,48),(0x25ca790,14,34),(0x1f8b622,14,46),(0x2f7ddbe,14,49),(0xa2ec8e,14,53),(0x10ba1b38,15,36),(0x1b436c8,15,54),(0x13c75de,16,53),(0xc6bd6c,18,34),(0x1f8b622,18,46),(0x128ea64,18,47),(0x7c48e96,18,50),(0xf5c33c,18,53),(0x307311c,24,29),(0x794ccec,24,34),(0x439324a,24,44),(0x5d6ac18,24,45),(0x1670682,24,48),(0x528f50,24,49),(0x4d83890,24,50),(0x159ffb4,24,51),(0x13405f2,27,49),(0x476cb46,27,53),(0x10f2f48,28,54),(0x13314e4,29,29),(0x937e534,29,36),(0x3f16c44,29,45),(0x1bbc4ba,29,49),(0xa38c11a,29,50),(0x563ea4,31,31),(0xf0df5c,31,34),(0x2baa5ac,31,36),(0x2fc254a,35,51),(0x28605978,36,46),(0x7ca5182,36,49),(0x144a1dc,36,50),(0x1381c000,36,53),(0x4edc755,46,51),(0x690b9a,46,54),(0x10fc19de,47,51),(0x2746e84,48,48),(0x7bfce4c,48,51),(0x679f2ab,49,51),(0x85ea7d3,49,54),(0x10db8ed,50,54),(0xcfa7871,51,51),(0x27b96d7,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t860 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N860

namespace W113Vega13.C04.N861
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t861
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t861.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3618818f9bbf,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c0209040131020004]⟩,⟨2,0x137111c467b0,0x1001102110000,[.raw 2 0x1f5f5ff 17 0x1340130012d0125020901310203020006]⟩,⟨2,0xb0d69d29ebe,0x1001102111000,[.raw 2 0x1f5f57f 17 0x1340130012c01250203020b0131020004]⟩,⟨2,0x341cce58aec9,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040136020a04]⟩,⟨2,0x7efdd84c5f2b,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12c02053605350531021c021b0218040e0a000f11]⟩,⟨2,0x8d58fccd6e7d,0x111001020011,[.raw 2 0x357dff5 10 0x136020a04012c020704]⟩,⟨2,0x44ded4c855ca,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1310222020c06012802]⟩,⟨2,0x7dba152614b4,0x1102111000,[.raw 2 0x3f5f57f 21 0x134020533052f052e0a24021f020f040e020d0f11]⟩,⟨2,0x1c2e4d78f6d,0x1101211001,[.raw 2 0x3f5dd7d 10 0x1280201310222020c06]⟩,⟨2,0x9460c56cfb5,0x101101010021,[.raw 2 0x375ddfd 21 0xa3605330a24041d021b021802120f0f0135020c04]⟩,⟨2,0x4a3c64af9751,0x111101010021,[.raw 2 0x355ddfd 24 0x329012702261e21661d0a1b141a0a160a12029813013302]⟩,⟨2,0x14a365297166,0x110012000111,[.raw 2 0x35f7fd5 17 0x13102000401340130012c01250203020b]⟩,⟨2,0x2596c38f074c,0x1110012000111,[.raw 2 0x15f7fd5 21 0x533052f052e0a24021f020f040e020d0f11013402]⟩,⟨2,0x506bfc7ab8e5,0x1010110101120,[.raw 2 0x1dd775f 27 0xa350a30052c1424021f0217021506140610020f0a0a2317013602]⟩,⟨2,0x899eaa6788bb,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xb944253a6af,0x110012000110,[.raw 2 0x35f7fd7 21 0x131020530052f052c021f021c0217021402120f11]⟩,⟨2,0x28d8a5ab8833,0x101001010021,[.raw 2 0x377ddfd 27 0x136020a350a30052c1424021f0217021506140610020f0a0a2317]⟩,⟨2,0x66193874c1ce,0x1000010101120,[.raw 2 0x1ff775f 24 0x133020329012702261e21661d0a1b141a0a160a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t861.length) := [(0x9b3c8d03db3e,0,13),(0x12eb1bc66830a,0,31),(0xe89e5884ced6,3,13),(0x1932e488c5216,3,15),(0x131b451833f82,3,18),(0x1970ef977610e,11,13),(0x3f14e36ac3bf8,11,15),(0x5227a0ebe8c,11,22),(0x18f422ef8cd6,11,25),(0xdc97210169a0,11,26),(0x339732872d3f,11,43),(0x54548767d9ae3,11,45),(0x4bb9b54236a9,11,48),(0x3126c56b0bb3e,12,13),(0x70bcd141ff9a2,12,54),(0x3c1f138df714,14,14),(0x2c9a2a70e048,14,22),(0x13a9324abc78,14,34),(0x2e4c2f3a7f33,14,45),(0xb3e9a9388f41,14,46),(0x11ae4f873a2eb,14,48),(0x151448439eaf2,14,51),(0x2601dde55b154,15,36),(0x46fac2f60c3a,16,44),(0x1dd9a15bf35b8,16,46),(0x3e4426463081,16,51),(0x457b872c4956,16,53),(0x7cedadee02ba,18,34),(0x14f10539cd417,18,44),(0x18001574421ed,18,47),(0x120025527834b,18,50),(0xbb0d7361c7ea,18,51),(0x1db3d98316813,18,53),(0x995033aadd0,18,54),(0x925f77c27efa,20,34),(0x9e98864bfd,20,39),(0xcd21aeee8dbd,20,50),(0x64a873f96f16,20,51),(0x2be2a0215d82,20,52),(0x17f8d4de53381,20,53),(0x21b5dc5cd623,20,54),(0xe33e4184f72,22,22),(0x6c470aba762a,22,34),(0x2e8432331eb0,22,37),(0xf7be8afcd852,23,34),(0x920be5ef7488,24,24),(0x9b3c8d03db3e,24,34),(0x5eafa8a55b,24,43),(0x145d12c24ae34,24,45),(0xbb634f244fd7,24,51),(0xdf023bf1a4b5,27,37),(0xd78d8ad902ed,27,46),(0x230ad55d0090,27,47),(0x2952fa1d5ecc,28,31),(0x14849df4d6580,28,36),(0x9f27a050a886,29,29),(0x13e277aa2da33,29,45),(0x10e8d8f9f9e4,29,46),(0xd286188045,29,48),(0xc3cff083f575,29,54),(0x29e8940737ac,31,31),(0x23244456a31a6,31,36),(0x32b126a2e7c0,31,37),(0xd7a543026f0a,34,37),(0x1c03a3e02087a,34,51),(0x18f121f34d2f,36,38),(0x35d30c9c485ec,36,46)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t861 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N861

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve861 : AffineWireTree.Solves t861 goal := N861.conclusion
theorem solve860 : AffineWireTree.Solves t860 goal := N860.conclusion
theorem solve859 : AffineWireTree.Solves t859 goal := AffineWireTree.combine t859 l859 goal solve860 solve861
theorem solve858 : AffineWireTree.Solves t858 goal := N858.conclusion
theorem solve857 : AffineWireTree.Solves t857 goal := AffineWireTree.combine t857 l857 goal solve858 solve859
theorem solve856 : AffineWireTree.Solves t856 goal := N856.conclusion
theorem solve855 : AffineWireTree.Solves t855 goal := AffineWireTree.combine t855 l855 goal solve856 solve857
theorem solve854 : AffineWireTree.Solves t854 goal := N854.conclusion
theorem solve853 : AffineWireTree.Solves t853 goal := N853.conclusion
theorem solve852 : AffineWireTree.Solves t852 goal := AffineWireTree.combine t852 l852 goal solve853 solve854
theorem solve851 : AffineWireTree.Solves t851 goal := N851.conclusion
theorem solve850 : AffineWireTree.Solves t850 goal := AffineWireTree.combine t850 l850 goal solve851 solve852
theorem solve849 : AffineWireTree.Solves t849 goal := AffineWireTree.combine t849 l849 goal solve850 solve855
theorem solve848 : AffineWireTree.Solves t848 goal := N848.conclusion
theorem solve847 : AffineWireTree.Solves t847 goal := N847.conclusion
theorem solve846 : AffineWireTree.Solves t846 goal := N846.conclusion
theorem solve845 : AffineWireTree.Solves t845 goal := AffineWireTree.combine t845 l845 goal solve846 solve847
theorem solve844 : AffineWireTree.Solves t844 goal := AffineWireTree.combine t844 l844 goal solve845 solve848
theorem solve843 : AffineWireTree.Solves t843 goal := N843.conclusion
theorem solve842 : AffineWireTree.Solves t842 goal := N842.conclusion
theorem solve841 : AffineWireTree.Solves t841 goal := AffineWireTree.combine t841 l841 goal solve842 solve843
theorem solve840 : AffineWireTree.Solves t840 goal := AffineWireTree.combine t840 l840 goal solve841 solve844
theorem solve839 : AffineWireTree.Solves t839 goal := N839.conclusion
theorem solve838 : AffineWireTree.Solves t838 goal := AffineWireTree.combine t838 l838 goal solve839 solve840
theorem solve837 : AffineWireTree.Solves t837 goal := N837.conclusion
theorem solve836 : AffineWireTree.Solves t836 goal := AffineWireTree.combine t836 l836 goal solve837 solve838
theorem solve835 : AffineWireTree.Solves t835 goal := N835.conclusion
theorem solve834 : AffineWireTree.Solves t834 goal := N834.conclusion
theorem solve833 : AffineWireTree.Solves t833 goal := AffineWireTree.combine t833 l833 goal solve834 solve835
theorem solve832 : AffineWireTree.Solves t832 goal := AffineWireTree.combine t832 l832 goal solve833 solve836
theorem solve831 : AffineWireTree.Solves t831 goal := AffineWireTree.combine t831 l831 goal solve832 solve849
theorem solve830 : AffineWireTree.Solves t830 goal := N830.conclusion
theorem solve829 : AffineWireTree.Solves t829 goal := N829.conclusion
theorem solve828 : AffineWireTree.Solves t828 goal := AffineWireTree.combine t828 l828 goal solve829 solve830
theorem solve827 : AffineWireTree.Solves t827 goal := N827.conclusion
theorem solve826 : AffineWireTree.Solves t826 goal := N826.conclusion
theorem solve825 : AffineWireTree.Solves t825 goal := N825.conclusion
theorem solve824 : AffineWireTree.Solves t824 goal := N824.conclusion
theorem solve823 : AffineWireTree.Solves t823 goal := AffineWireTree.combine t823 l823 goal solve824 solve825
theorem solve822 : AffineWireTree.Solves t822 goal := N822.conclusion
theorem solve821 : AffineWireTree.Solves t821 goal := AffineWireTree.combine t821 l821 goal solve822 solve823
theorem solve820 : AffineWireTree.Solves t820 goal := AffineWireTree.combine t820 l820 goal solve821 solve826
theorem solve819 : AffineWireTree.Solves t819 goal := N819.conclusion
theorem solve818 : AffineWireTree.Solves t818 goal := AffineWireTree.combine t818 l818 goal solve819 solve820
theorem solve817 : AffineWireTree.Solves t817 goal := N817.conclusion
theorem solve816 : AffineWireTree.Solves t816 goal := AffineWireTree.combine t816 l816 goal solve817 solve818
theorem solve815 : AffineWireTree.Solves t815 goal := N815.conclusion
theorem solve814 : AffineWireTree.Solves t814 goal := N814.conclusion
theorem solve813 : AffineWireTree.Solves t813 goal := AffineWireTree.combine t813 l813 goal solve814 solve815
theorem solve812 : AffineWireTree.Solves t812 goal := N812.conclusion
theorem solve811 : AffineWireTree.Solves t811 goal := AffineWireTree.combine t811 l811 goal solve812 solve813
theorem solve810 : AffineWireTree.Solves t810 goal := AffineWireTree.combine t810 l810 goal solve811 solve816
theorem solve809 : AffineWireTree.Solves t809 goal := N809.conclusion
theorem solve808 : AffineWireTree.Solves t808 goal := N808.conclusion
theorem solve807 : AffineWireTree.Solves t807 goal := AffineWireTree.combine t807 l807 goal solve808 solve809
theorem solve806 : AffineWireTree.Solves t806 goal := N806.conclusion
theorem solve805 : AffineWireTree.Solves t805 goal := N805.conclusion
theorem solve804 : AffineWireTree.Solves t804 goal := AffineWireTree.combine t804 l804 goal solve805 solve806
theorem solve803 : AffineWireTree.Solves t803 goal := AffineWireTree.combine t803 l803 goal solve804 solve807
theorem solve802 : AffineWireTree.Solves t802 goal := N802.conclusion
theorem solve801 : AffineWireTree.Solves t801 goal := N801.conclusion
theorem solve800 : AffineWireTree.Solves t800 goal := N800.conclusion
theorem solve799 : AffineWireTree.Solves t799 goal := AffineWireTree.combine t799 l799 goal solve800 solve801
theorem solve798 : AffineWireTree.Solves t798 goal := AffineWireTree.combine t798 l798 goal solve799 solve802
theorem solve797 : AffineWireTree.Solves t797 goal := AffineWireTree.combine t797 l797 goal solve798 solve803
theorem solve796 : AffineWireTree.Solves t796 goal := N796.conclusion
theorem solve795 : AffineWireTree.Solves t795 goal := AffineWireTree.combine t795 l795 goal solve796 solve797
theorem solve794 : AffineWireTree.Solves t794 goal := N794.conclusion
theorem solve793 : AffineWireTree.Solves t793 goal := N793.conclusion
theorem solve792 : AffineWireTree.Solves t792 goal := AffineWireTree.combine t792 l792 goal solve793 solve794
theorem solve791 : AffineWireTree.Solves t791 goal := N791.conclusion
theorem solve790 : AffineWireTree.Solves t790 goal := AffineWireTree.combine t790 l790 goal solve791 solve792
theorem solve789 : AffineWireTree.Solves t789 goal := N789.conclusion
theorem solve788 : AffineWireTree.Solves t788 goal := AffineWireTree.combine t788 l788 goal solve789 solve790
theorem solve787 : AffineWireTree.Solves t787 goal := AffineWireTree.combine t787 l787 goal solve788 solve795
theorem solve786 : AffineWireTree.Solves t786 goal := AffineWireTree.combine t786 l786 goal solve787 solve810
theorem solve785 : AffineWireTree.Solves t785 goal := AffineWireTree.combine t785 l785 goal solve786 solve827
theorem solve784 : AffineWireTree.Solves t784 goal := AffineWireTree.combine t784 l784 goal solve785 solve828
theorem solve783 : AffineWireTree.Solves t783 goal := N783.conclusion
theorem solve782 : AffineWireTree.Solves t782 goal := N782.conclusion
theorem solve781 : AffineWireTree.Solves t781 goal := AffineWireTree.combine t781 l781 goal solve782 solve783
theorem solve780 : AffineWireTree.Solves t780 goal := N780.conclusion
theorem solve779 : AffineWireTree.Solves t779 goal := N779.conclusion
theorem solve778 : AffineWireTree.Solves t778 goal := AffineWireTree.combine t778 l778 goal solve779 solve780
theorem solve777 : AffineWireTree.Solves t777 goal := AffineWireTree.combine t777 l777 goal solve778 solve781
theorem solve776 : AffineWireTree.Solves t776 goal := N776.conclusion
theorem solve775 : AffineWireTree.Solves t775 goal := N775.conclusion
theorem solve774 : AffineWireTree.Solves t774 goal := AffineWireTree.combine t774 l774 goal solve775 solve776
theorem solve773 : AffineWireTree.Solves t773 goal := AffineWireTree.combine t773 l773 goal solve774 solve777
theorem solve772 : AffineWireTree.Solves t772 goal := AffineWireTree.combine t772 l772 goal solve773 solve784
theorem solve771 : AffineWireTree.Solves t771 goal := N771.conclusion
theorem solve770 : AffineWireTree.Solves t770 goal := N770.conclusion
theorem solve769 : AffineWireTree.Solves t769 goal := N769.conclusion
theorem solve768 : AffineWireTree.Solves t768 goal := AffineWireTree.combine t768 l768 goal solve769 solve770
theorem solve767 : AffineWireTree.Solves t767 goal := N767.conclusion
theorem solve766 : AffineWireTree.Solves t766 goal := AffineWireTree.combine t766 l766 goal solve767 solve768
theorem solve765 : AffineWireTree.Solves t765 goal := AffineWireTree.combine t765 l765 goal solve766 solve771
theorem solve764 : AffineWireTree.Solves t764 goal := AffineWireTree.combine t764 l764 goal solve765 solve772
theorem solve763 : AffineWireTree.Solves t763 goal := N763.conclusion
theorem solve762 : AffineWireTree.Solves t762 goal := N762.conclusion
theorem solve761 : AffineWireTree.Solves t761 goal := AffineWireTree.combine t761 l761 goal solve762 solve763
theorem solve760 : AffineWireTree.Solves t760 goal := N760.conclusion
theorem solve759 : AffineWireTree.Solves t759 goal := N759.conclusion
theorem solve758 : AffineWireTree.Solves t758 goal := AffineWireTree.combine t758 l758 goal solve759 solve760
theorem solve757 : AffineWireTree.Solves t757 goal := AffineWireTree.combine t757 l757 goal solve758 solve761
theorem solve756 : AffineWireTree.Solves t756 goal := AffineWireTree.combine t756 l756 goal solve757 solve764
theorem solve755 : AffineWireTree.Solves t755 goal := AffineWireTree.combine t755 l755 goal solve756 solve831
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 4412 (by decide)
    have e1 : evalLinear l1 x = signedMass w 4404 := eval_mask w 4404 l1 (by decide +kernel)
    have v2 : Valid t2 x := by
      refine push_valid 38 t1 ⟨l1, false⟩ x v1 ?_
      change 0 ≤ evalLinear l1 x
      rw [e1]
      exact hpos 4404 (by decide)
    have e2 : evalLinear l2 x = signedMass w 5048 := eval_mask w 5048 l2 (by decide +kernel)
    have v656 : Valid t656 x := by
      refine push_valid 38 t2 ⟨negLinear l2, true⟩ x v2 ?_
      change 0 < evalLinear (negLinear l2) x
      rw [evalLinear_neg, e2]
      exact neg_pos.mpr (hneg 5048 (by decide))
    have e656 : evalLinear l656 x = signedMass w 3470 := eval_mask w 3470 l656 (by decide +kernel)
    have v754 : Valid t754 x := by
      refine push_valid 38 t656 ⟨negLinear l656, true⟩ x v656 ?_
      change 0 < evalLinear (negLinear l656) x
      rw [evalLinear_neg, e656]
      exact neg_pos.mpr (hneg 3470 (by decide))
    have e754 : evalLinear l754 x = signedMass w 4691 := eval_mask w 4691 l754 (by decide +kernel)
    have v755 : Valid t755 x := by
      refine push_valid 38 t754 ⟨l754, false⟩ x v754 ?_
      change 0 ≤ evalLinear l754 x
      rw [e754]
      exact hpos 4691 (by decide)
    exact solve755 x (fun j => hw.nonneg _) (weights_mass w hw) v755
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
