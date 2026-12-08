import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1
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
def t3089 := AffineClosure.negative t1 l1
def l3089 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t5985 := AffineClosure.negative t3089 l3089
def l5985 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t7441 := AffineClosure.negative t5985 l5985
def l7441 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t8427 := AffineClosure.negative t7441 l7441
def l8427 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8607 := AffineClosure.negative t8427 l8427
def l8607 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,1,-1,1]
def t8608 := AffineClosure.positive t8607 l8607
def l8608 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t8676 := AffineClosure.negative t8608 l8608
def l8676 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t8677 := AffineClosure.positive t8676 l8676
def l8677 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8678 := AffineClosure.positive t8677 l8677
def l8678 : Linear 13 := ![1,-1,1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t8679 := AffineClosure.positive t8678 l8678
def l8679 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t8680 := AffineClosure.positive t8679 l8679
def l8680 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t8681 := AffineClosure.positive t8680 l8680
def l8681 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t8682 := AffineClosure.positive t8681 l8681
def t8683 := AffineClosure.negative t8681 l8681
def t8684 := AffineClosure.negative t8680 l8680
def t8685 := AffineClosure.negative t8679 l8679
def l8685 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8686 := AffineClosure.positive t8685 l8685
def t8687 := AffineClosure.negative t8685 l8685
def l8687 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t8688 := AffineClosure.positive t8687 l8687
def t8689 := AffineClosure.negative t8687 l8687
def t8690 := AffineClosure.negative t8678 l8678
def l8690 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8691 := AffineClosure.positive t8690 l8690
def l8691 : Linear 13 := ![-1,-1,-1,1,-1,1,-1,1,1,1,-1,-1,1]
def t8692 := AffineClosure.positive t8691 l8691
def l8692 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8693 := AffineClosure.positive t8692 l8692
def t8694 := AffineClosure.negative t8692 l8692
def t8695 := AffineClosure.negative t8691 l8691
def t8696 := AffineClosure.negative t8690 l8690
def l8696 : Linear 13 := ![-1,1,1,-1,1,-1,1,-1,1,-1,1,1,1]
def t8697 := AffineClosure.positive t8696 l8696
def t8698 := AffineClosure.negative t8696 l8696
def l8698 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8699 := AffineClosure.positive t8698 l8698
def t8700 := AffineClosure.negative t8698 l8698
def t8701 := AffineClosure.negative t8677 l8677
def l8701 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8702 := AffineClosure.positive t8701 l8701
def l8702 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t8703 := AffineClosure.positive t8702 l8702
def l8703 : Linear 13 := ![1,-1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t8704 := AffineClosure.positive t8703 l8703
def l8704 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t8705 := AffineClosure.positive t8704 l8704
def t8706 := AffineClosure.negative t8704 l8704
def l8706 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t8707 := AffineClosure.positive t8706 l8706
def t8708 := AffineClosure.negative t8706 l8706
def t8709 := AffineClosure.negative t8703 l8703
def t8710 := AffineClosure.negative t8702 l8702
def l8710 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t8711 := AffineClosure.positive t8710 l8710
def l8711 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1,1]
def t8712 := AffineClosure.positive t8711 l8711
def t8713 := AffineClosure.negative t8711 l8711
def l8713 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t8714 := AffineClosure.positive t8713 l8713
def t8715 := AffineClosure.negative t8713 l8713
def t8716 := AffineClosure.negative t8710 l8710
def l8716 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t8717 := AffineClosure.positive t8716 l8716
def t8718 := AffineClosure.negative t8716 l8716
def t8719 := AffineClosure.negative t8701 l8701
def l8719 : Linear 13 := ![1,-1,-1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t8720 := AffineClosure.positive t8719 l8719
def l8720 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8721 := AffineClosure.positive t8720 l8720
def t8722 := AffineClosure.negative t8720 l8720
def t8723 := AffineClosure.negative t8719 l8719
def l8723 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8724 := AffineClosure.positive t8723 l8723
def t8725 := AffineClosure.negative t8723 l8723
def t8726 := AffineClosure.negative t8676 l8676
def l8726 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8727 := AffineClosure.positive t8726 l8726
def l8727 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t8728 := AffineClosure.positive t8727 l8727
def l8728 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8729 := AffineClosure.positive t8728 l8728
def l8729 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t8730 := AffineClosure.positive t8729 l8729
def l8730 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t8731 := AffineClosure.positive t8730 l8730
def l8731 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t8732 := AffineClosure.positive t8731 l8731
def l8732 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8733 := AffineClosure.positive t8732 l8732
def t8734 := AffineClosure.negative t8732 l8732
def t8735 := AffineClosure.negative t8731 l8731
def t8736 := AffineClosure.negative t8730 l8730
def l8736 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t8737 := AffineClosure.positive t8736 l8736
def t8738 := AffineClosure.negative t8736 l8736
def l8738 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t8739 := AffineClosure.positive t8738 l8738
def t8740 := AffineClosure.negative t8738 l8738
def t8741 := AffineClosure.negative t8729 l8729
def l8741 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8742 := AffineClosure.positive t8741 l8741
def t8743 := AffineClosure.negative t8741 l8741
def t8744 := AffineClosure.negative t8728 l8728
def l8744 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8745 := AffineClosure.positive t8744 l8744
def t8746 := AffineClosure.negative t8744 l8744
def l8746 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8747 := AffineClosure.positive t8746 l8746
def t8748 := AffineClosure.negative t8746 l8746
def t8749 := AffineClosure.negative t8727 l8727
def l8749 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8750 := AffineClosure.positive t8749 l8749
def t8751 := AffineClosure.negative t8749 l8749
def l8751 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8752 := AffineClosure.positive t8751 l8751
def t8753 := AffineClosure.negative t8751 l8751
def t8754 := AffineClosure.negative t8726 l8726
def l8754 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t8755 := AffineClosure.positive t8754 l8754
def l8755 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t8756 := AffineClosure.positive t8755 l8755
def l8756 : Linear 13 := ![1,-1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t8757 := AffineClosure.positive t8756 l8756
def l8757 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8758 := AffineClosure.positive t8757 l8757
def l8758 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,-1]
def t8759 := AffineClosure.positive t8758 l8758
def t8760 := AffineClosure.negative t8758 l8758
def l8760 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t8761 := AffineClosure.positive t8760 l8760
def t8762 := AffineClosure.negative t8760 l8760
def t8763 := AffineClosure.negative t8757 l8757
def t8764 := AffineClosure.negative t8756 l8756
def l8764 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t8765 := AffineClosure.positive t8764 l8764
def t8766 := AffineClosure.negative t8764 l8764
def l8766 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8767 := AffineClosure.positive t8766 l8766
def t8768 := AffineClosure.negative t8766 l8766
def t8769 := AffineClosure.negative t8755 l8755
def l8769 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t8770 := AffineClosure.positive t8769 l8769
def t8771 := AffineClosure.negative t8769 l8769
def l8771 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8772 := AffineClosure.positive t8771 l8771
def l8772 : Linear 13 := ![-1,-1,1,1,-1,1,1,1,-1,1,-1,-1,1]
def t8773 := AffineClosure.positive t8772 l8772
def l8773 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t8774 := AffineClosure.positive t8773 l8773
def t8775 := AffineClosure.negative t8773 l8773
def t8776 := AffineClosure.negative t8772 l8772
def t8777 := AffineClosure.negative t8771 l8771
def l8777 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t8778 := AffineClosure.positive t8777 l8777
def t8779 := AffineClosure.negative t8777 l8777
def t8780 := AffineClosure.negative t8754 l8754
def l8780 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8781 := AffineClosure.positive t8780 l8780
def l8781 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8782 := AffineClosure.positive t8781 l8781
def t8783 := AffineClosure.negative t8781 l8781
def t8784 := AffineClosure.negative t8780 l8780
def l8784 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8785 := AffineClosure.positive t8784 l8784
def t8786 := AffineClosure.negative t8784 l8784
def l8786 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t8787 := AffineClosure.positive t8786 l8786
def t8788 := AffineClosure.negative t8786 l8786
end W113Vega13.C00

namespace W113Vega13.C00.N8682
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8682
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8682.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x65aeeac7a688178c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x46eeab17a4f0b6188,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2ba3a687e9bfda600,0x2010110101100,[.raw 2 0x3dd775f 8 0x131022404013802]⟩,⟨2,0x1ad3c5462260d973c,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12d020538053605340a2f0a2e01271e241e230621041d02151e17]⟩,⟨2,0x195ee12c83b1c9028,0x110101011002,[.raw 2 0x35ddd7f 14 0x134020135012f012c0224020c0a]⟩,⟨2,0x141a6714abd4c72c4,0x210110101100,[.raw 2 0x3dd775f 8 0x12e020704013802]⟩,⟨2,0xbbb70bfe843ee956,0x2101001010011,[.raw 2 0x377ddf5 8 0x138020131022404]⟩,⟨2,0x28a210e641a58da,0x101001012011,[.raw 2 0x377ddf5 12 0x1380134012f060131022404]⟩,⟨2,0x347edf6a92455d92c,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013402]⟩,⟨2,0x2e2d9b250872b6c8,0x1001010100112,[.raw 2 0x1f777d7 14 0x135012f012c0224020c0a013402]⟩,⟨2,0x1895001224e6477b8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013702]⟩,⟨2,0x13d6c51a8d7c9a2dc,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x86592a9620f57528,0x110101201110,[.raw 2 0x35ddf57 27 0x538053605340a2f0a2e01271e241e230621041d02151e17012d02]⟩,⟨2,0xd57c5a5b03140e94,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x15c015abae8ef9828,0x110012000111,[.raw 2 0x35f7fd5 6 0x13702013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8682.length) := [(0x130ff1b4dd9b0b12f0,10,31),(0x46a69acc7e4c88625,13,47),(0x36b7e9cd39a2ea4f3,13,49),(0xe83d43683a62d89,13,51),(0x29d116787565c729,13,52),(0x5790cfd809a415548,14,55),(0x8804be773c27f78a2,15,36),(0x1573cf0bdbc4cd6aa,15,51),(0x4ed74456001a7b73e,15,52),(0x4b74fbe14cf1d0710,16,49),(0x2d9bb5ab4cf54ca88,16,51),(0x3b360c0c7a836f90,16,53),(0x100672cf506efe6a2,18,50),(0x454ed0bcb2c773e1a,19,47),(0x8e5429868392b5e34,20,36),(0x7dde1387e85abf88a,20,49),(0x70619614ed93dab58,22,24),(0x149ff4defbfed02a,22,49),(0x294f3d2633045bca8,22,52),(0xb142f60124a90a4e2,23,36),(0x4411d3f3a323a9de0,24,25),(0xd7b57b724d05a8048,24,35),(0x7696e28757fba2b8c,24,36),(0x1c639b83bbb5d6c8,24,39),(0x26ae35a19a3369d9c,24,44),(0x1134c712f015d08fc,24,56),(0x301f40bb731e69dca,25,47),(0x6b9e36c91f68601a8,25,52),(0xb69ce24a3f0a17e48,25,53),(0x39d8316843731f880,25,54),(0x9f214407964e50672,26,36),(0x29cf73d1a315091e0,26,46),(0x1f5d75d1b941ebaa0,26,47),(0x5b7f28387f34c948e,26,56),(0xeba5bc0d18855d22,28,36),(0x7e1d11ded95cbaa0,29,39),(0x209d641df6a9d2408,29,44),(0xc0273b9e2e28e818,29,48),(0x6e00efb79ed686ec6,30,47),(0x31ac40315377ecde6,31,49),(0x23cf3692a90143d94,31,53),(0x14a559ddc6aff18814,32,36),(0x3c3b91cbeb13ca73c,32,47),(0x601417a6413259d30,32,48),(0x180449951ce6f97416,33,36),(0x48d75173e6f9ca4e8,35,52),(0x259da335f5d40d73,36,38),(0xb68018872f6f7ea5,36,41),(0xa02694b3328f4d34,36,42),(0x203f817181d53339,39,53),(0x5561e85af9bc7264,39,54),(0x739b26da71ded439,40,52),(0x985b39664f45927,40,53),(0x6bbb506f4fcf519d,41,47),(0x2607d79f3a7a42b5,42,47),(0x1af3dc6c5a3617b848,43,46),(0x82e20ed997228468c,44,53),(0x4eb77238434cfe7a0,45,53),(0x8d50745a99f724106,46,50),(0x12d56807851adeca64,46,53),(0x2c6bbf01906399b898,46,54),(0x3df837ea2deddf9d0,46,55),(0x4caa23d5a4b4cfb18,47,47),(0x62319cf5a79091e20,47,55),(0x22754a99546fc5a1e,48,50),(0x866d8954da3449d8c,48,54),(0x1e993725ed15aaac5,49,51),(0x98cf5ca9cf721d25d,49,52),(0x50a09efcc48dfced9,50,50),(0xd24791514ad41666d,50,52),(0x8eafa524e480588b4,50,54),(0x8f5756579e0956a63,51,51),(0xc742ce0bcca37711f,52,52),(0x742479e00407584,54,54),(0x19c3c06af870ac9042,54,56),(0xcd177f8c590c387b0,55,55),(0x1058254b973f8f4a53,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8682 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8682

namespace W113Vega13.C00.N8683
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8683
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8683.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2dca1,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,78915,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x26ee9,0x10110201100,[.raw 2 0x3dd7f5f 21 0x138020533052b1423021d02190413020e0a0c1411]⟩,⟨2,0x2e515,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013402]⟩,⟨2,60316,0x110101012001,[.raw 2 0x35dddfd 8 0x13402012f020c04]⟩,⟨2,0x19db4,0x1001010210001,[.raw 2 0x1f77dfd 31 0x12d0205370a36053405330a2f0f2e01271e241e230421061d02150a01231b]⟩,⟨2,105,0x10110102100,[.raw 2 0x3dd77df 6 0x13802013302]⟩,⟨2,61856,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,17638,0x110101201110,[.raw 2 0x35ddf57 31 0x5370a36053405330a2f0f2e01271e241e230421061d02150a01231b012d02]⟩,⟨2,43123,0x110012000111,[.raw 2 0x35f7fd5 6 0x13702013002]⟩,⟨2,95406,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8683.length) := [(6247,0,0),(11499,0,1),(11501,0,2),(11607,0,3),(11928,0,4),(11518,0,5),(11342,0,6),(12241,0,7),(11747,0,8),(11752,0,9),(12370,0,10),(12118,0,11),(10997,0,12),(6079,1,1),(12514,1,2),(11834,1,3),(11533,1,4),(12213,1,5),(11975,1,6),(11680,1,7),(11730,1,8),(11737,1,9),(11323,1,10),(11771,1,11),(12228,1,12),(61496,1,24),(0x99af9,1,47),(0x860d4,1,48),(6067,2,2),(12122,2,3),(11617,2,4),(11913,2,5),(10948,2,6),(11944,2,7),(11913,2,8),(11921,2,9),(11835,2,10),(11854,2,11),(12422,2,12),(5902,3,3),(11851,3,4),(12106,3,5),(12552,3,6),(11503,3,7),(11777,3,8),(11800,3,9),(11355,3,10),(11662,3,11),(12153,3,12),(6007,4,4),(11823,4,5),(12339,4,6),(11722,4,7),(11860,4,8),(11821,4,9),(11850,4,10),(11773,4,11),(11740,4,12),(93892,4,36),(0x45a61,4,46),(5939,5,5),(11467,5,6),(11812,5,7),(11970,5,8),(11936,5,9),(11836,5,10),(11763,5,11),(12333,5,12),(5920,6,6),(11798,6,7),(12362,6,8),(12351,6,9),(12368,6,10),(11620,6,11),(12736,6,12),(5983,7,7),(11671,7,8),(11700,7,9),(11871,7,10),(11970,7,11),(11285,7,12),(5911,8,8),(11841,8,9),(11630,8,10),(11771,8,11),(11901,8,12),(5925,9,9),(11633,9,10),(11758,9,11),(11923,9,12),(5903,10,10),(12006,10,11),(10957,10,12),(6007,11,11),(11382,11,12),(6557,12,12),(0xaa5fe,12,20),(0x18252a,12,24),(31744,12,29),(0x4ba2f,12,33),(0x59630,12,43),(0x115abe,12,46),(0x11b5ec,12,49),(0x2d5e50,12,52),(0x17a5c4,13,36),(0x2ea68,13,46),(0x3fe1f,13,47),(0x4ee1b,13,51),(3577,13,52),(3665,14,33),(0x3d611,14,55),(62205,15,36),(0x66f65,16,47),(0x301dd,22,24),(0x41a12,24,25),(44051,24,29),(16180,24,34),(0xc053c,24,35),(0x30ede,24,36),(0x7f408,24,44),(0x49137,24,46),(0x1d91b,24,51),(67467,25,54),(0x4335e,26,36),(13136,29,39),(0x4bb68,29,47),(0x2348b,29,54),(84391,32,47),(0x8da2f,33,36),(5475,33,39),(0x3327c,33,44),(0x5b8a5,35,48),(0x1e4662,35,52),(0xf16e0,35,53),(0x24971d,36,43),(0xa3741,36,48),(0x72f3f,36,50),(0x1c90f3,36,52),(0x2c7074,36,53),(0x264153,36,54),(13789,39,53),(0x316fe,43,44),(0x132bb0,43,46),(0x9c4af,43,47),(0x1119e2,43,48),(0x5484b,43,51),(0x78199,45,46),(0x141701,45,51),(0x1e0287,46,54),(0x2bfdc,47,47),(0x28760,47,48),(0x3c00e,47,54),(82449,48,48),(0x84dba,48,50),(26632,48,53),(68532,48,54),(97013,49,49),(0xd6a53,50,53),(0x9ec69,50,54),(0x50751,51,51),(0x88f90,51,53),(0xa4a51,51,54),(0x3a5ba,51,55),(0xa9df3,52,52),(0x77733,52,56),(37179,53,54),(0xe090b,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(380,![8,-15,24,-21,-8,16,40,-12,-14,-14,-27,-1,-19]),(33786,![1,-1,2,4,-1,-1,1,2,-3,-3,3,0,1]),(3714,![27,-15,-12,-15,2,-11,-13,12,-5,-5,18,12,-40]),(1271,![1,24,35,-8,-24,11,-40,7,-10,-10,-11,9,-4])]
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
theorem conclusion : AffineWireTree.Solves t8683 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8683

namespace W113Vega13.C00.N8684
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8684
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8684.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xcfd5e15ec42f8b90,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7ba1d97c33e122d6,0x1002100111100,[.raw 2 0x1fdf55f 27 0x19370a360a35052f052e052b0421021d06180214060e2817012c02]⟩,⟨2,0x23dce16f3584c3a6,0x1002100111000,[.raw 2 0x1fdf57f 21 0x137020532052f0a2c02210420041b021a080e1e11]⟩,⟨2,0x57a16858bc05323c,0x1001200111000,[.raw 2 0x1f7f57f 17 0x13702053214240221021e021b040e0f0d]⟩,⟨2,0xd18cd77e1024b9e,0x1001010210001,[.raw 2 0x1f77dfd 12 0x12d020136012e012c020108]⟩,⟨2,0x83d5cd8bd0a37a,0x110101012001,[.raw 2 0x35dddfd 8 0x13402012f020c04]⟩,⟨2,0x5e2d8b977b93c804,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x99c4a6e361fa732c,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013402]⟩,⟨2,0x1cf675084bf1701c,0x1001010100112,[.raw 2 0x1f777d7 14 0x135012f012c0224020c0a013402]⟩,⟨2,0x617eab1afd967a08,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8684.length) := [(0x95ab778fa92db008,3,15),(0x5ac9265f3c44f3e6,4,44),(0x28ee3611a5a437200,12,24),(0x28b4e49e2fbda6110,12,26),(0x4de8527edc7da510c,12,33),(0x44e0e90f1d0a63fe8,12,51),(0x22307bd09ce26968,13,13),(0x3b5cca02209a0024,13,14),(0x1d37852fcad468f44,13,44),(0x815be1bd4db272c,13,49),(0x2ab187bbc498a4dfe,13,55),(0x2b82205d773863c0,14,14),(0xad2b603be7e0d376,14,49),(0x959c640970064a4,14,53),(0x2a89de5952e7ce72c,15,36),(0x39d13d77c49cccbc,15,51),(0x121c7a219f3f2bfc2,15,52),(0x1249fa6ee56a0d2e0,16,49),(0x73568163821fe45c,17,36),(0x6e378be3d88d6ccc,17,47),(0x89ae8b1540b50f0e,17,55),(0x10c7fb81bf558a0b0,18,53),(0x88ff96440e2762d2,18,54),(0x12976bbaa6efdde76,19,47),(0xcc1fdeae0bc2eeba,20,47),(0xe48236cbe1e7c5f2,21,50),(0x1238938ed6f29edbe,21,54),(0x76606efe5f28eebc,22,24),(0x48035a27ea508676,22,49),(0x564fad522ee928b0,22,50),(0x24341c7f5b39b684,22,53),(0x76a5641064943e10,23,47),(0x4e982e448ca14838,24,25),(0x3c9fc9f771885e398,24,35),(0x5aac378d6e2fd29b0,24,36),(0x1c6bed45ba2523d3a,24,44),(0xd18375df72023e02,24,47),(0x2c421c54faed0671c,24,55),(0xe805b1382d3c490,25,29),(0x62469839ad1afe20,25,33),(0xb17003b3ddced36a,25,50),(0x1e6b87a97e816116,25,54),(0x3438d04fadf47632,25,55),(0x1f725837c8c45e944,26,36),(0x217a4e52c44cd712,26,47),(0x7ceff6fb497aa1e,26,55),(0x1b2a64f795c663508,27,36),(0x23ae305de259a9f38,28,36),(0x272c15ce1efb153a,28,47),(0xadb4402e14f26e4,29,29),(0x379bec334dab3b4,29,39),(0xc5b817351d5d6294,29,55),(0xd38f239b2ed86e4,30,47),(0xc5f62383278db6e,31,49),(0x84446c63d95b5d70,31,53),(0x46e135e5f718c988,32,44),(0x17d936f8d9c5925f8,32,46),(0x1868467f15cd415e,32,47),(0xb47d533f8681b47e,32,50),(0x208d7d1c4e1c47660,33,35),(0x63b44989913cbf6cc,33,36),(0x25f629693d5ece21c,33,47),(0x94e43593e74d326,35,49),(0x2111c34ee1117edd8,35,52),(0x1c73b582a22a9ed2,36,38),(0x2368cb0e5c354658,36,42),(0xb486ad2ddf372a7,38,47),(0xeefafc044629cf8,39,53),(0xa77ef476d0a4fd,40,49),(0x52f2036d270c761,42,47),(0xc8abf100fa83b40c,43,46),(0x9c8f513a1f23f01f,46,46),(0xd6353b20f59a329e,46,50),(0x1ecea81bf7b14f13c,46,53),(0x1aa96306569853f7c,46,54),(0x1b9b05d9686689a71,48,54),(0xb4086163c9c95027,49,51),(0xf05dac1d9ac28037,50,50),(0xdaf5ab981db40b22,50,52),(0xb2d5f52ff2d32093,50,55),(0x4a2434b321501ada7,52,52),(0x17943b2ea1f05a369,52,54)]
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
theorem conclusion : AffineWireTree.Solves t8684 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8684

namespace W113Vega13.C00.N8686
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8686
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8686.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xf337b852cf27a6c638,0x1001010121000,[.raw 2 0x1f7777f 21 0x137020535052f142402210220021d020e020d0a11]⟩,⟨2,0x1abfdb4916594f58c42,0x1001020111000,[.raw 2 0x1f7f57f 17 0x13702053214240221021e021b040e0f0d]⟩,⟨2,0x2626dc9822cacdec5e6,0x1000120111100,[.raw 2 0x1fdf55f 21 0xf370535052f2824022102200218040e0f11012c02]⟩,⟨2,0x574241bc56180761474,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x353e0d73c055b6e73e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x152b6f27bdd9e2df6dc,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013402]⟩,⟨2,0xc12d0f19d304b54a52,0x1001010211000,[.raw 2 0x1f77d7f 31 0x137020a3505330a2f502e012a3c240e21021f081d1a1902150a0e14063c1b]⟩,⟨2,0xaba9c279c173b1ff1e,0x1001010100112,[.raw 2 0x1f777d7 23 0xa360f35142f2824021902150212040e140c1913013402]⟩,⟨2,0xdee20f6e4c987ce588,0x2010101110,[.raw 2 0x3ff7757 21 0x12f020a37053505340530052e1424041d060e0a11]⟩,⟨2,0x2cb663414444be91ab8,0x110101011002,[.raw 2 0x35ddd7f 23 0x134020a360f35142f2824021902150212040e140c1913]⟩,⟨2,0xf3ef36ec45a7384214,0x1002101111000,[.raw 2 0x1fdd57f 21 0x130020f360535052f0a24022102200218040e0f11]⟩,⟨2,0x10569e3bff32898b500,0x110101020111,[.raw 2 0x35ddfd5 21 0x535052f142402210220021d020e020d0a11013702]⟩,⟨2,0x73f59ca7913457ee00,0x112010000111,[.raw 2 0x35f7fd5 21 0xf360535052f0a24022102200218040e0f11013002]⟩,⟨2,0xb3aacc9f85349e36a6,0x110121000111,[.raw 2 0x35ddfd5 17 0x53214240221021e021b040e0f0d013702]⟩,⟨2,0x36cf1516155332d0e,0x120101110,[.raw 2 0x3fdf757 21 0x12f0224040a370534052d0a240220021d060e0a0f]⟩,⟨2,0x905cc888e5bc908c2a,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x5f1c867daa45eee070,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8686.length) := [(0x299971537434451735c,12,15),(0xd26e6280120178fa0,12,38),(0x547e5ea2bdf97dacfa,13,39),(0x6c0935bb22b0417b262,13,48),(0x8de3c754420486475e0,13,51),(0x35e26f8d621e1ef1af0,14,14),(0x16a24ad2b2efbdc4884,14,21),(0x85bfac1cdaf379afea,14,39),(0x157c242ce4d75f877aa,14,49),(0x647ffaf16c5f88004e0,14,54),(0x3d5340bdd17612f06c,15,22),(0x3078c736b16a92559ce,15,46),(0x31c599f464f11b076ec,15,51),(0x371caaa2d30c5680440,16,33),(0x35410d7b8f30a890aee,16,47),(0x109d013a99882f039a,16,49),(0x555d5de2be20ef6c2fc,16,53),(0x275000f2251210fd4c4,17,36),(0x1f0ed77b36d624a4f40,18,32),(0x2edc685b85ee1f546c,19,29),(0x32f95dc6272ce5a1c1e,19,47),(0x3b06c30fca4a06944e2,19,53),(0xe146059e183236a75c,21,31),(0x109d013a99882f039a,21,50),(0x6809b0e48778ae8fb0,21,53),(0xa76b44f46bef45a1d0,22,32),(0x6f8ee4e125f28eb494,22,33),(0x2726c7c3129e2521a44,22,46),(0x4b36e8a6f9ccc1be78c,24,25),(0xc6bf2a301590e2b0f4,24,35),(0x46e68d8ee575599686,24,39),(0x50ddd6a8e48d8bbb8e0,24,46),(0x559b1a055a7f736da76,24,48),(0x2c29e79f8b4cc3d5e8a,24,51),(0x6fec181fa1174b78f4,25,25),(0x51d4c08ce853cbe864,25,29),(0x2e7f7f018e4c7fdc338,25,33),(0x36a33d86327a7d61b80,25,53),(0xc4603b98a5f4c6b58c4,26,36),(0x81d55b8e94b12a923a4,26,46),(0xde79644311b3f8bc490,26,55),(0x594ac4cc27c78ef73c,28,36),(0x1151a01a56fa5af9574,29,29),(0x3730253f9febd6e0d2,29,39),(0x2ff00ad6a6303081256,29,48),(0x12923c5d3a020b0e13e,31,52),(0xeada875dc234c9f96,32,39),(0x71c6172ca0f58e3fde,32,42),(0x21d5963690f837ad3de,32,46),(0x73b90b1b828cdb564a8,32,47),(0x819f084ad93d5c00046,32,48),(0x19a15484de01644f57e,32,53),(0x1e136fd9d289a1a4fb3c,33,36),(0xae456f5866ca8099a8a,33,46),(0x681d9c91b9efb791770,33,51),(0x3b38f9880897a452408,36,38),(0x3b96a5cffedcfe425f2,36,39),(0x255add6cace5e83627a,36,40),(0x16a7c808136811c12fa,36,41),(0x329188642a660f5a48,36,42),(0x13b4d388367fa59cd81,38,46),(0xb40f6fd7262f768233,38,48),(0x11ad7e3c9df09cf6cda,38,54),(0x600edb07c94923a54b,38,55),(0x92453fad0ce6f94586,39,47),(0x84e85369917dca3873,40,52),(0x32969d93b3995d74c8,40,54),(0x756c2cebaf72b59430,40,55),(0x39fa659e5e369f62c7,41,53),(0xcb8ad86cf76caeaf6a,42,47),(0x88aabee23a0dcad61,42,50),(0xbb608e9e11faaab1fd,42,53),(0x3dff994629df717eb2,43,47),(0x1576fd4a567a248649d,50,50)]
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
theorem conclusion : AffineWireTree.Solves t8686 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8686

namespace W113Vega13.C00.N8688
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8688
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8688.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1a90e34ee8fdb331ee48,0x120111100,[.raw 2 0x3fdf55f 8 0x13802012c020c04]⟩,⟨2,0x12bbb17026e80120d794,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138020c04012c02]⟩,⟨2,0x470ca59e3f651e493ec8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x34a9e3bad5e635614b8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x24d69a390d2d52d6e0d0,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020137020304]⟩,⟨2,0x10fa30768bb9e3a170a0,0x1010102110,[.raw 2 0x3f777d7 8 0x12f020134020c04]⟩,⟨2,0x165720562949c37a82d8,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013402]⟩,⟨2,0x1f324643c737f0bd9104,0x110101011002,[.raw 2 0x35ddd7f 23 0x134020a360f35142f2824021902150212040e140c1913]⟩,⟨2,0x50db13ed986f7c2ae34,0x110101000112,[.raw 2 0x35ddfd7 8 0x13702012d020304]⟩,⟨2,0x208992faf44539774140,0x110201000111,[.raw 2 0x35fdfd5 12 0x13702013801360130020c08]⟩,⟨2,0x25e5f68743dac14611c,0x1001010100112,[.raw 2 0x1f777d7 23 0xa360f35142f2824021902150212040e140c1913013402]⟩,⟨2,0x1f5b716ae49b9deb754,0x1110101012001,[.raw 2 0x15dddfd 8 0x134020c04012f02]⟩,⟨2,0x30db88ed521c37a5324,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x10aed7885eb1b858ac80,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x506ca627031dc401c4,0x110101201110,[.raw 2 0x35ddf57 25 0x5370530052f0a2e012714241e230821021d02191e15012d02]⟩,⟨2,0x1745fde2fb49e3855028,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x4ca9c7d4f4e0bd0ec28,0x112010000111,[.raw 2 0x35f7fd5 27 0xa38053723360a35052f052b04210220021802140a0e2817013002]⟩,⟨2,0x33b36a0cd36d2867a74,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8688.length) := [(0x1ab228d9b50edb4170,3,38),(0xa49d60a1be63d8e3ac8,12,20),(0x43429ea7dde0a7e7f784,13,46),(0x6618bd699a39251bda48,13,48),(0x3e42faa60dd0d4952e08,13,51),(0x1ef7d492c1f6ee5571b0,14,14),(0x47a96a2788ce0a59d60,14,39),(0x371012f1764e7ee36c3a,14,49),(0x1519c41c891c164df588,14,52),(0x1a88ce82efc7954f3e40,14,54),(0x34e721bffd9ecb8304b8,15,46),(0x68cedb844edec7e5538,15,47),(0x396639aeb63a61c15e24,15,49),(0x2f912534576b5ac189c8,15,51),(0xc48346e83925ff36d20,16,24),(0x30cec66d48833202ae00,16,53),(0x228e03c833d8e3540e68,16,56),(0x8fa2eb46597fb9b3dac,19,53),(0xef9ff7f6cc225c6f1c0,20,47),(0x3b8a58e3c000eb870ec,20,51),(0x5cf240bf7d8b84434b8,22,56),(0xfaf2b7ce12c6a35eda8,24,35),(0x6b7d9615bc8593882b28,24,36),(0x738c4dde2d7fe5baea28,24,46),(0x1c977364ec43fe28b300,24,47),(0xb3721728687fcde8c360,24,48),(0x1438558dadbba2b81164,24,51),(0x159f36582962ea41abcc,24,54),(0x2600457b67c3337e5a8,25,29),(0x5dbedecb1a9bf6ccb8c0,25,48),(0xed2d2451deb9f392a14,25,50),(0x95c5797d1b4a1da92aac,25,53),(0xba6c151d79564d146290,25,56),(0x2543b3c7a542c98703f8,26,47),(0x728a5839b1a952514514,29,47),(0x25ed3cfe7eefe81c361c,29,48),(0xca32aa3b0bcda83688,29,53),(0x4972b954a0a7597dd9e2,31,49),(0x6b209599f022108937c,31,52),(0x9f0d573cf8e975fd526c,32,46),(0xb28601643f40c9f0a3b0,32,48),(0x1a13e31e62ec58ec75bc,32,50),(0x1eefc5fba632f1da8bb8,32,53),(0x29ce23ca375f310574510,33,36),(0x210716c0c32f05556f4,33,39),(0x43ce2bd9f578411322a4,33,46),(0x3f70a744889eb22b5618,33,47),(0x72bf2c9999119d8aa594,33,51),(0x506dee198dfbe8294568,33,54),(0x22871a93e1a60ff822c8,34,43),(0x3bda73c5c8553b9945c8,35,43),(0x47801e54f1e9f919ff68,36,38),(0x14f6d84a08d95d1f10a8,36,41),(0x5e1b9cbf96fbd03fdd8,38,47),(0xbef50638818fc7c2f8a,38,48),(0x2d43d8d3db4b89be21e,38,51),(0x14c950e21cffa4eecc86,38,54),(0xe448c410d7e69ddfd0e,39,47),(0x33f233cccdcdaf095e4,39,53),(0x3b441baa5df4ebf89cc,40,49),(0x81cc33ced56b5dda268,40,52),(0x5aebab90752406a823c,41,47),(0x1251bac61f490156b0d2,43,46),(0xb0094de231677d32f50,43,48),(0x2a05959c3aed820c18ac,43,53),(0x102453b22fe200e24abb2,46,53),(0x15d578b93fe709635deac,46,56),(0x12f221b9b595f925c20c,48,53),(0x7f5e49d68d1804a91b7,49,49),(0xf06dcb6dc804e80f305,49,51),(0x158e1069a20103ffba68,50,50),(0x105e95fd09aef3037b9c,51,51),(0x6894bf42c711131119fe,52,52),(0x610317d1b781eb8e8ba0,55,55)]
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
theorem conclusion : AffineWireTree.Solves t8688 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8688

namespace W113Vega13.C00.N8689
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8689
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8689.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1c1792b499053fb22,0x2110111100,[.raw 2 0x3fd755f 28 0x6932502f01261e210c200c1f141e161d0a1c0a1b741802a217013802]⟩,⟨2,0x2ae25d14b51eb904c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b020138020704]⟩,⟨2,0x1c0fed6084ce8ef42,0x1001010110002,[.raw 2 0x1f775ff 21 0x12d020a3805350530052f052e0a240421061f1411]⟩,⟨2,0x174f71bcb08d66592,0x110101001112,[.raw 2 0x35ddf57 21 0xa3805350530052f052e0a240421061f1411012d02]⟩,⟨2,0x9484fbdb6e9d380,0x1210111100,[.raw 2 0x3f7755f 30 0x6932502f01261e210c200c1f141e161d0a1c0a1b741802a2170138022404]⟩,⟨2,0xfafa423f4ac892ea,0x1112001000011,[.raw 2 0x15fdff5 28 0x138026932502f01261e210c200c1f141e161d0a1c0a1b741802a217]⟩,⟨2,0x70f7da2e51e7e32a,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x9876af5c66238168,0x110101011002,[.raw 2 0x35ddd7f 21 0x134021e381e353c2f1e2d012a78240a1a0c0e5511]⟩,⟨2,0x15b59bc3e97a4ad26,0x1211011000011,[.raw 2 0x1d75ff5 8 0x138020704012b02]⟩,⟨2,0x244e9dfd882b9ce6,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x13102240405380537053605330532052f052b0420041902130f15]⟩,⟨2,0x104ee200e9df60cc,0x1011010200011,[.raw 2 0x1d77ff5 16 0x138012f012d0224020a0a012b020604]⟩,⟨2,0x8ccef2b7fa1d8962,0x1001010100112,[.raw 2 0x1f777d7 21 0x1e381e353c2f1e2d012a78240a1a0c0e5511013402]⟩,⟨2,0x1a168f53ab0f8a802,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013402]⟩,⟨2,0x7a6c1cb40f5e31e,0x101001210011,[.raw 2 0x377ddf5 27 0x5380537053605330532052f052b0420041902130f150131022404]⟩,⟨2,0xe4692ee324bf06b2,0x112010000111,[.raw 2 0x35f7fd5 21 0xf360535052f0a24022102200218040e0f11013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8689.length) := [(0x864cff6ab0b0a9440,6,29),(0x2e53e2e4bfef0e8,6,38),(0x8a3103ae3ac56450,13,16),(0x159ad8162bed63b70,13,22),(0x1b89302f3c5a43b80,13,51),(0x773bb6458fac171c,13,54),(0x10024bc041123f0ec8,13,56),(0x1d91e6f9d2b77ed34,14,31),(0x2ea4284d1eecb6e,14,39),(0x25b930bfc79dd3b88,14,47),(0x1451c58e63c450e42,14,49),(0x2fb90345d0ca58454,14,55),(0x38d53c53a0bd0f4fa,14,56),(0x621770dd8075262c,15,15),(0x65d28adfc9d5e88,15,26),(0x3481fe2555e75f5d4,15,45),(0x3a1d05112dac94bd2,15,49),(0xf9b46b21744f3988,16,33),(0x90031d0322b8e40,16,43),(0x251b652a443adc354,16,53),(0x14e66514f552b498,19,47),(0x8237c9997db96868,20,24),(0x25aaa91e0fe08c820,20,36),(0x21a8b272f19268c54,20,47),(0x105e3339b6e21d480,22,24),(0x2615eca5bb73cb53c,24,31),(0xb3108bc97362f904,24,33),(0x9020a6a27c1e46df4,24,48),(0x1941143be709a3328,24,51),(0x5ab120030d85c7d0,24,52),(0xdd6f79210e40630ca,24,56),(0x5fe06b2974aae000,25,25),(0xb423bb149b6d2914,25,29),(0x38fa40c853b428f8e,25,48),(0xbce54a4a8075e79a,25,49),(0x5cea9d5d0a3087632,25,50),(0x3af24e2074043ff3e,25,53),(0x110a5d921647e7bb8,25,56),(0xc719822e76c2ee7a8,26,36),(0xd84f7929a4cf73ac,26,43),(0x576c7f219ab884500,26,47),(0x3663485895c64ed68,27,36),(0x19f109c13641fe08,29,32),(0xec49374f7f9eb8c6,29,47),(0xa7b38f5ce5b347a,30,53),(0x8f95fa2ced2809c0,31,31),(0x63aa05687844247ce,31,49),(0x199bfc16847e695f4,32,32),(0x1cbd12c1e75a56dca,32,46),(0x1b2884274a79edcee,32,48),(0x148e97539c5d6b5f8,32,50),(0x6bb81fe4c60a3fad6,32,56),(0x1619a4e077265816f8,33,36),(0xd24fd40555d34ffe,33,43),(0x5890cde72f62522da,33,47),(0x1f93d91fa1376b63c,33,51),(0x1194be250b7bbb3ea,33,54),(0x3dc0aab746fa6f2ba,35,53),(0x2f39bbf8a64b40cc6,36,38),(0x2eebcc8d28fc11da,36,40),(0xaae8f1883cb941ae,36,42),(0x12c090b5778de9bf2,38,47),(0x60dbd455474a67d5,38,50),(0x10fa8cccdc5854b7,39,47),(0x1677b31d44bdb2a8,40,50),(0x5f3b30990605e6b,41,47),(0x4de4a007f90e0b79,42,47),(0x8a951b48a8c2421,42,53),(0x2f15536593d8afa28,43,43),(0x32cc6de3f96aca3a5,43,53),(0x7754e14d04fde03ab,46,53),(0xd1a72f5bc637ecfc,48,50),(0x8246246f872d15b5b,49,50),(0xaa2594a4c31712eb,50,56),(0x14320a7b9e94da29c,51,54),(0x112b97b68bd7338883,52,52)]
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
theorem conclusion : AffineWireTree.Solves t8689 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8689

namespace W113Vega13.C00.N8693
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8693
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8693.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x10da5535238fe6,0x1001020111000,[.raw 2 0x1f7f57f 17 0x13802053614240220041b0219020e0f0d]⟩,⟨2,0x19ffa487489c8c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x36853be282e36,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013402]⟩,⟨2,0x938687bdedcd6,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020206012c02]⟩,⟨2,0x290c99365e1a8,0x110121000111,[.raw 2 0x35ddfd5 17 0x53614240220041b0219020e0f0d013802]⟩,⟨2,0x9b00d832400f0,0x110101012001,[.raw 2 0x35dddfd 8 0x13402012f020c04]⟩,⟨2,0x655db34a15946,0x1010102110,[.raw 2 0x3f777d7 8 0x12f020134020c04]⟩,⟨2,0x1dc623f4fe30c,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x46fbd9c01eb38,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x30f74cd18c304,0x1110121010001,[.raw 2 0x15dddfd 19 0xa380534052d1e240220021d060e0a0f012f02]⟩,⟨2,0x3410bf7e8b8ce,0x1020110001,[.raw 2 0x3f7f5fd 21 0x132020a35052f0a24022102200218040e1e0c0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8693.length) := [(0x2bbc852861de0c,0,32),(0x4833d9847b715c,1,24),(0x2e7d709000a42c,2,18),(0x88f3e48d50cf0,2,21),(0x1ef6751e8798,2,42),(0x68d9f104ad4688,2,55),(0xb234bbdf312e78,4,51),(0x4161043745e38,6,21),(0x18291e434a4ec4,12,13),(0xccd32a0b9be08,12,24),(0x3c999e5ad20cfc,12,26),(0x3e0d86dbf0980,12,29),(0x4a0b9fe839066a,12,56),(0x1bb61d65a3bfc0,13,48),(0x18aee2f6456b58,14,14),(0x904398ec26ae4,14,21),(0x2dd4695f91b14,14,29),(0xc4dc045a155d6,14,46),(0x158c7c31c25e6c,14,47),(0x4946172f661c8e,14,52),(0x36d84284e51138,14,55),(0xf13da4dff171c,15,46),(0x305b19b521fde,16,47),(0x3956e88dd6b30,17,29),(0xf81aa0a3a8208,17,36),(0x18cb70b4e87444,20,47),(0x96b6da0832454,21,32),(0x11b8fffafd5e70,21,46),(0x5bdbd8dc7322,21,48),(0x97e28b36ca530,21,50),(0x22886bf79ac9ec,22,36),(0x36037b417c09c,22,56),(0x1d434e27d23748,23,36),(0x18ea1230ad96b0,24,25),(0xcd9fbeb2c2c04,24,29),(0x1d2b858e5d0f3c,24,36),(0x4c1782fc8878b2,24,46),(0x12a7194822b224,24,55),(0x4801f9b90fcd8,25,29),(0x1e971c3031fd8,25,32),(0x2515fb040933c,25,33),(0x5efea355fe456,25,43),(0x20c2ea1dfd3e10,25,46),(0xbaa66cb6974d0,25,48),(0x4408a628d693c,26,46),(0xeb8a9bdb9705c,26,56),(0x185735baea26bc,28,36),(0x73416ec17749c,29,29),(0xe7322ca98124,29,39),(0x835c19ff9a76,29,43),(0xfaf503f7f5f00,29,47),(0xde4fb70bc301e,29,56),(0x38e3e7e0cc0da,31,49),(0x3a3cd2b7eac3c8,32,46),(0x5a06134d236a2,32,47),(0x2cf80f01c6199a,32,48),(0x10754d5871d7e0,32,51),(0x19a0027e392c6a,32,55),(0xa20a068dcb62b4,33,35),(0x74668a77fe23c4,33,36),(0x23265761c90516,33,55),(0x7c96e25f4156ea,35,50),(0x7aeabc576ac3c,36,38),(0x4734e78c8032,36,39),(0x58184d55f8bb0,36,40),(0x415021e000c240,36,48),(0xb77cd46f9f90,39,47),(0x1249d8dddb550,42,47),(0x35250f86709154,43,46),(0xb578a3282d975,45,45),(0x2dd53d2d112dd1,45,48),(0x214935ef4ab782,45,56),(0x8db867cd06da8,46,50),(0x34d55072245eec,48,50),(0x1fac4fb55fa25f,49,55),(0x25c9a9e6b0a192,50,50),(0x1f5c0c476c7513,50,52),(0x623178f166c7dd,52,52),(0xf0ba68b73bd5a,54,54),(0x6eb449535ad0d3,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8693 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8693

namespace W113Vega13.C00.N8694
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8694
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8694.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3f84b1d7d7dfc,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013402]⟩,⟨2,0xc8eff26c082c,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201380136013006]⟩,⟨2,0xa7871843392a0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x34243e11d6a48,0x110101001112,[.raw 2 0x35ddf57 10 0x1380136013006012d02]⟩,⟨2,0x178a330a57fc8,0x110101012001,[.raw 2 0x35dddfd 8 0x13402012f020c04]⟩,⟨2,0x36de9ffc9640c,0x110101011002,[.raw 2 0x35ddd7f 12 0x134020138012f012d020c08]⟩,⟨2,0x222fcb063ffd4,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x224c26b3d0bec,0x110201000111,[.raw 2 0x35fdfd5 8 0x138020137020404]⟩,⟨2,0x701dd6d56a694,0x1001210111000,[.raw 2 0x1f7757f 8 0x137020404013802]⟩,⟨2,0x846d9e403910,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x3a0202fb08f94,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xd4c2656f8e38,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x136c6e1404e1c,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8694.length) := [(0xb76b88742ee8,2,25),(0x1ba477cc8696a2,4,51),(0x8a3ebe484c610,12,15),(0x11771700399230,12,24),(0x30a0a343285f98,12,26),(0x3dd2c9a2d940,12,38),(0x45cc4c4347268,13,14),(0x4a19d970b600,13,24),(0x2c4aa51188fc0,13,29),(0x2d63c1b0f89d2,13,49),(0xfb5ed0e57d530,13,51),(0x25e39250709f18,13,55),(0x65840c327dc80,14,29),(0xad06a5d414e3c,14,36),(0x12e2035c691ad2,14,49),(0x6c963c3aa4870,14,53),(0x4756a65b8a94,15,49),(0x3161b098a83f0,15,51),(0x13fb1c1c47cec,15,54),(0x59d47d12837a0,16,33),(0xe4cc87edef16,16,49),(0x5532f78f5c3c8,20,47),(0x3b4c974958a8,21,25),(0x139b88e3fb9b0,22,24),(0x2650455fee048,22,32),(0x7aeb564abc78,22,36),(0x15cdf64289938,22,43),(0x9120a0b6af208,24,29),(0x3222047f5a84d0,24,35),(0x4c8604f5b798,24,39),(0x6fa33d5719fbc,24,46),(0x323e636d3be8e,24,51),(0x3bf0bc8b249e0,24,53),(0x2dbd18650ca928,24,55),(0xc1e0b2cfe950,25,25),(0x796d671d12e28,25,29),(0x29bdb9e7b8540,25,32),(0x1b9a87d4572a8,25,48),(0x4cc8bc74f8ea8,25,50),(0xbf972724c6500,26,35),(0x6d0406edb8848,28,36),(0x3524477a90008,29,32),(0xaf203eda8a28,29,33),(0x1ac4e5c6c7e6c,29,47),(0x10e459413a0e,29,51),(0x3577256c3157c,31,36),(0xead9f6046b868,32,36),(0x81e39f827d640,32,45),(0x1f635b2d4fb66c,32,46),(0x1228f89456bba8,32,48),(0x851ca1474314,32,50),(0x3bb8ff7a7e40,32,56),(0x1240f8a88dd1c,33,46),(0x53bcf48aa9148,35,43),(0x2b3d84b5cddac8,35,50),(0x19e17b31e0784,36,40),(0x1145e642e5ce58,36,49),(0x620b555de0f4,36,51),(0x1e11317b8cee58,36,52),(0x6b2756dfd66,38,55),(0x22c131c92f4ca,43,43),(0xd0908d3319b0,43,46),(0x6649a6dcdd8a0,43,47),(0x13c1b5dd28a42,43,51),(0x43441673fb35e,45,45),(0x308d954abc7364,45,49),(0x4b487bebeae0c,45,50),(0x1017bab6a4ebe,45,52),(0x135f32ed3a8076,47,56),(0x24e7c0535a55c1,49,53),(0x9382dff731243,49,54),(0xb8963717ef78e,49,55),(0x27e7962f6b718,50,51),(0x6ef996d669020,50,52),(0x2a041cc8b79cb6,52,52),(0x42a4ee537e260,52,53),(0xda6fab88f9898,53,55),(0x8f5d39d198060,54,54),(0x9174fe83f735e,54,55)]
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
theorem conclusion : AffineWireTree.Solves t8694 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8694

namespace W113Vega13.C00.N8695
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8695
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8695.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x367b5,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x37e70,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2d157,0x110101012001,[.raw 2 0x35dddfd 8 0x13402012f020c04]⟩,⟨2,0x35100,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013402]⟩,⟨2,38853,0x110121001110,[.raw 2 0x35ddf57 19 0xa35052f0a24022102200218040e0f0f012d02]⟩,⟨2,91257,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013002]⟩,⟨2,15750,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8695.length) := [(6797,0,0),(12625,0,1),(13576,0,2),(13669,0,3),(13300,0,4),(13007,0,5),(13323,0,6),(13258,0,7),(13091,0,8),(13002,0,9),(13680,0,10),(13959,0,11),(12984,0,12),(0x7cdd2,0,49),(0xae723,0,53),(0x96468,0,55),(6880,1,1),(12603,1,2),(12614,1,3),(13347,1,4),(11816,1,5),(14526,1,6),(14337,1,7),(14708,1,8),(14487,1,9),(13121,1,10),(12996,1,11),(13115,1,12),(5850,2,2),(13571,2,3),(14667,2,4),(13295,2,5),(13393,2,6),(12782,2,7),(13771,2,8),(13710,2,9),(12548,2,10),(13481,2,11),(12395,2,12),(0x78c290,2,36),(0x3378e0,2,46),(6161,3,3),(13288,3,4),(14020,3,5),(13406,3,6),(13403,3,7),(13131,3,8),(13188,3,9),(13861,3,10),(12410,3,11),(13792,3,12),(6000,4,4),(12788,4,5),(13199,4,6),(14169,4,7),(12952,4,8),(13073,4,9),(14278,4,10),(13567,4,11),(13630,4,12),(6000,5,5),(14594,5,6),(14179,5,7),(13936,5,8),(13981,5,9),(14203,5,10),(13830,5,11),(12986,5,12),(5703,6,6),(12739,6,7),(12644,6,8),(12873,6,9),(12429,6,10),(13194,6,11),(13809,6,12),(0xae228,6,52),(5963,7,7),(13116,7,8),(12969,7,9),(12350,7,10),(13351,7,11),(14257,7,12),(6425,8,8),(13006,8,9),(12852,8,10),(12957,8,11),(13753,8,12),(6509,9,9),(12899,9,10),(12996,9,11),(13860,9,12),(6302,10,10),(13557,10,11),(12642,10,12),(6300,11,11),(13063,11,12),(0x10c584,12,12),(0x381601,12,24),(0x3ed4c,12,33),(0x27c024,12,46),(0x14699b,12,47),(0x112be7,12,48),(58390,14,29),(0x2a48a,14,33),(4246,14,49),(0x9a6fb,14,52),(0x70cdc,14,55),(0x19d14,17,46),(0x49469,18,55),(22466,20,46),(81659,21,36),(59517,21,46),(1651,22,36),(1206,22,38),(0x2924f,22,43),(0x29e31,22,53),(0x7976e,24,25),(7275,24,29),(0xcbf54,24,44),(0xa74d2,24,45),(0x141a1e,24,46),(0x13a28c,24,47),(0x5db77,24,48),(0x3ff7f,24,51),(0x86969,24,53),(532,26,46),(0x3007a,29,43),(0x67d03,29,47),(49022,29,49),(70447,29,53),(0xd2d0d,32,36),(0x4c9a8,32,46),(0x3f466,32,48),(0x107fcb,33,45),(0x4b11b,33,46),(0x9de84,33,53),(0x9496b,36,36),(0x311dfe,36,43),(0xd7636,36,45),(0x557aa,36,46),(0x1a1880,36,48),(0x1d2065,36,49),(0xbd3e4,36,50),(0x50fdf7,36,52),(0x3f55b3,36,55),(0x131a3d,43,48),(1847,43,51),(0xd1dd5,45,48),(0x1acb36,46,47),(0x7d6ff,46,48),(0x1a817,46,55),(0x18c7b4,47,55),(68358,48,48),(0xc8496,48,52),(0x133ce0,48,55),(0x44862,49,50),(0xafc09,49,51),(0x109db6,50,52),(0x28c96,51,53),(0x132efd,51,55),(0xa1ea5,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3474,![1,-3,2,0,-2,0,4,1,0,0,1,-1,-1]),(70,![6,-28,21,-5,-15,2,40,8,-2,-2,7,-12,-12]),(1231,![15,9,15,-4,-5,-18,-13,5,-12,-12,6,25,-40]),(122,![7,26,-7,0,20,39,-40,-34,-19,-19,-24,-3,22]),(0x397a0,![2,-4,0,1,1,1,0,-2,-1,-1,2,1,-1]),(2147,![15,-40,2,11,7,13,1,-15,-13,-13,17,8,-8]),(304,![1,-13,-40,1,31,5,9,0,15,15,-21,-18,-20]),(857,![13,-2,13,-40,-10,23,-19,26,-7,-7,5,-30,-33]),(309,![3,-13,-2,-24,3,6,13,-4,7,7,12,-19,40]),(357,![7,-7,22,-8,3,18,40,-13,-14,-19,8,-22,-7]),(1315,![28,-2,1,2,30,28,-40,-17,-29,-30,-16,5,22]),(1794,![10,-31,-40,4,38,-4,20,-27,13,5,-9,18,-32]),(830,![8,14,5,-7,-3,-3,-9,11,-16,-3,-4,4,-40])]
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
theorem conclusion : AffineWireTree.Solves t8695 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8695

namespace W113Vega13.C00.N8697
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8697
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8697.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x5f2a2538ee782b3988,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x56fa6a6bad122ff48,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x12e8bfde2799119c20,0x110101021110,[.raw 2 0x35ddf57 10 0x1370134012f06012d02]⟩,⟨2,0x1af69d6733019ec994,0x110101012001,[.raw 2 0x35dddfd 8 0x13402012f020c04]⟩,⟨2,0x46c08a979e0af6808,0x1001010120001,[.raw 2 0x1f777fd 10 0x12d0201370134012f06]⟩,⟨2,0x1ba0f0ba362020a7c4,0x1001010210001,[.raw 2 0x1f77dfd 31 0x12d0205370f360f350a330f2f412e012714240a23122110190415040e3c1b]⟩,⟨2,0x1af3eb17d0f4792354,0x110101021001,[.raw 2 0x35ddf7d 10 0x134020137012f012d06]⟩,⟨2,0x2242eb6cecfc8a1df8,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013402]⟩,⟨2,0x12e8bfde2799119c20,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8697.length) := [(0xa2f9144d742836e1e8,6,29),(0x76210ee2afc3f530ec,6,46),(0xb1bab82a30f82e0cac,6,50),(0x49728f0ab1b6efc4b0,6,54),(0x1a3cfa28bea717dc70c,12,24),(0xc4930dfdee4368c82,13,47),(0x1a6f5f5dd019d3789c,13,51),(0x2d720effc5133361e4,14,14),(0xa69a1e56eb6244418,14,22),(0x1b4a5871573eedda6c,14,29),(0x1273699cfaa9a4fa00,14,33),(0x9e836c515051431f80,14,36),(0xdb456120624bd8a04,14,49),(0x6b1e32288f9c80ad3a,14,53),(0x1cde62011042c76bd0,14,55),(0x459267c82caea65cb0,15,36),(0x42f1532dd6584a17a6,16,47),(0x169b5bd1671004f050,17,49),(0x9be275662b852384c,18,52),(0xa2d7fd74228c562de,20,47),(0x3b4a9e26794fe4f098,22,24),(0x209f650c9e149b460,22,32),(0x10f7e81c311b1a1c98,22,43),(0x2f7454b5bc700e6e58,22,55),(0x328d0810dd3ace518,24,25),(0x2209fcefb66c2873d1c,24,36),(0x1525b44fc832ed1297c,24,44),(0x6215605fb9ed197da8,24,45),(0xc5381406fb6fd776ec,24,46),(0xb8dbe7a5c2c1f04f78,24,51),(0x5b8888ffd9db9787be,24,53),(0xa52beff79260ad6b54,24,54),(0x5292bed69580c5ef0,25,43),(0x4c5994ccf08325604,25,54),(0x164e3c3e1a19e9f5f4,29,51),(0x45941be97d1895fc44,29,53),(0x217b3002562b2b05c,31,45),(0x2beee9723c194f79e8,31,49),(0x11725f4b8f219e0cee,31,50),(0x28cf4aff6b10c43052,31,55),(0x1da21de3c02a084b204,32,36),(0x936e9512f4f74ac702,32,46),(0x727ea66bd5eea2de52,32,54),(0x1b6737ed5c4952e390,33,36),(0x28ee8717680a905808,33,45),(0x520a214647bcf11e78,33,46),(0x15935288a313c66940,33,50),(0x78018c66ac76a60c04,33,53),(0xd1a4622ff7c757e942,34,47),(0x31cf68bdd79a0976636,35,52),(0x19a75ea5a96632d62f2,36,50),(0x3d6800f93a88200d778,36,55),(0x13fe5374c5f7197b6,39,49),(0x685d74eb025bd57ea,40,52),(0x15a40661c9d26b77d66,43,45),(0x23dd98268d9d420dbab,43,47),(0x437f9fa9b609a68350,43,51),(0x1653a13e88207c41a0,44,55),(0x44ad8e6c2f9595465e,45,52),(0x3bf1af76886df6f524,46,49),(0x810df6a16d13b3cfca,46,52),(0x1ba5e4021a92c99cb7b,46,55),(0xba274f2c19335c3b2d,47,47),(0xf78c127c82ee44f000,47,49),(0x18deeb70d63a848be5f,47,54),(0x164fa61a618f5635a67,47,55),(0x3c7c3aef969994e4dc,48,50),(0x190b7479b9262d2d68,49,51),(0x9cc6070dc69971c140,50,51),(0x5974886ff232edef0,50,52),(0x110f186e8086385752c,50,54),(0x1cabdb1b9f06ead6d4,51,52),(0xe52f9d115db1d8716,51,53),(0x250e83cce8d05e93526,51,55),(0x33c7994e42df392498,52,52),(0x1666adfc89213f8910,53,55),(0x1fbf751f13579df9323,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x93585fa334fc7ac90,![1,-2,1,-4,-1,-1,2,2,1,0,2,-1,-1]),(0x40b1d2b47cd5c028,![2,-40,-4,1,13,7,-12,7,10,10,-8,-8,31]),(0x653e6feed9d2e1e20,![4,0,-2,-1,2,-4,3,-3,0,-1,2,4,3]),(0x1d6faa301e77a4e7f8,![2,-2,4,-1,1,3,0,-3,-1,-1,-2,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t8697 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8697

namespace W113Vega13.C00.N8699
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8699
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8699.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x41b35ef3a72529c962c,0x1001020111000,[.raw 2 0x1f7f57f 17 0x13802053214240221021e021b040e0f0d]⟩,⟨2,0x4bc36bc0b18909bdcb2,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013402]⟩,⟨2,0xd71d237aea0d6a81748,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020206012c02]⟩,⟨2,0xb16063a383a514530dc,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b0205370535052e021d0219040e020d140c0f11]⟩,⟨2,0x1dac4eaaa310220e26a,0x1002010111000,[.raw 2 0x1ff757f 25 0x1380205370536052f052e0a240221041d040e0a0c0a020a15]⟩,⟨2,0x67292d6c7eccfddbb96,0x110101012001,[.raw 2 0x35dddfd 8 0x13402012f020c04]⟩,⟨2,0x231cac2c501d1b21776,0x1001010211000,[.raw 2 0x1f77d7f 29 0x1380205370536052f282e052b28240821041d0c19041502130a0e1e19]⟩,⟨2,0x1969fa1b36742c445ca,0x1011011200011,[.raw 2 0x1d75ff5 25 0x537053605350a240a23021d02160415020d0a0c0f15012b02]⟩,⟨2,0x371e4dbbe337e34ed6,0x2010101110,[.raw 2 0x3ff7757 21 0x12f0205360a34052e052d041d0218040e140c0f11]⟩,⟨2,0xcca3b4ec43e539179a,0x1001010210011,[.raw 2 0x1f77df5 10 0x12d020104012e020604]⟩,⟨2,0x940c9717349c35d5f8,0x110121000111,[.raw 2 0x35ddfd5 17 0x53214240221021e021b040e0f0d013802]⟩,⟨2,0x2899bf910561eb33208,0x110101200111,[.raw 2 0x35ddfd5 29 0x5370536052f282e052b28240821041d0c19041502130a0e1e19013802]⟩,⟨2,0x437a91a0751e4146bd0,0x112101010001,[.raw 2 0x35dddfd 21 0x5360a340532052e041d0218040e0f0f012f020c04]⟩,⟨2,0x2219e7279ab3d4cf836,0x1211011000011,[.raw 2 0x1d75ff5 21 0x5370535052e021d0219040e020d140c0f11012b02]⟩,⟨2,0x120c36dda48340afc06,0x210101110,[.raw 2 0x3ff7757 23 0x12f02240405360a34052e052d041d0218040e140c0f11]⟩,⟨2,0x98dd9d84c2ec5a5161a,0x1020110001,[.raw 2 0x3f7f5fd 21 0x132020a35052f0a24022102200218040e1e0c0f11]⟩,⟨2,0x4a75c92fa47089bf00e,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0xe0376d0fb71b31730c,0x111201000111,[.raw 2 0x357dfd5 27 0x5370536052f052e0a240221041d040e0a0c0a020a150138022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8699.length) := [(0x1917e2bce74f1510b0a0,1,24),(0x3ea97242feb09fbca37c,2,19),(0x693e45ff4a54042320,2,39),(0xf1acff565b0252ff844,12,15),(0x1c24fcc4347c3181b30,12,38),(0x16aea15801a371ff902c,13,46),(0x1795fcca266d637baa3c,13,51),(0xc8e630a231f19789ee4,13,52),(0x777783e12933b027afe,13,55),(0x13c398f14fd609bdd398,14,14),(0x5a919988152abb51a44,14,22),(0x242129a27a0c2a53898,14,29),(0x1729a380c0f4c566780,14,39),(0x615ea6bb7dc61f2132e,14,46),(0x87be459df29d489bb02,14,49),(0x16165df8831361c529a0,14,52),(0xcf45e2ad3ae1dc14e76,14,53),(0x193e1299ae1408b647ac,14,55),(0x16644bcd682231326bae,15,46),(0x18ff2716267bbc85d32,15,51),(0x1c0c7a49c73ae58200,16,24),(0x65d4873ada487a4d0e0,16,33),(0xcdb72f63884afcb1f30,18,33),(0x778677c6f0fb8855f30,18,56),(0x94fbd72ff2406a6588,19,47),(0x5924b7610d384ea8488,20,43),(0xf8afe17f62ebb4a571e,20,47),(0x9f875e5b325a65ebc8,21,21),(0x2772d7f42db9e4804c8,21,31),(0xb39087243486ae8abd8,21,33),(0x7223de7733b40b2e1ba,21,49),(0x5a53db0ed239ef4c980,21,52),(0x5e75f0993f08689f9c,22,24),(0x12f158712542b18b1d84,22,36),(0x74f746299cf044f5110,24,34),(0x198ddf8386424c28a90,24,47),(0x5c5e00f04e04a8dc6d0,24,51),(0x7995b66c0972ed79b34,25,33),(0x2707582dda8b5a1a1ca,25,54),(0x14bd4e9e2be4192fb09c,26,36),(0x6c9785f4dbd74dfb002,26,43),(0x1138e95806f64936041c,26,54),(0x258116f027d95f9ef788,26,56),(0xce7cf1e99acad6382a8,27,46),(0x17f9abce3d2abce12a80,28,36),(0x9f875e5b325a65ebc8,29,32),(0x4868adf89fdd7a4f87c,29,43),(0xa76f1bc38a0498b8890,29,54),(0x343fb1a774fdf29024,30,33),(0x10f8773af088f0bf2a,30,54),(0x1a576ab42a93cb98a8cc,31,36),(0x10d6e37956b55174382a,31,52),(0x1db4ebf38739349e868,32,33),(0x173e5e59d18a7efce698,32,46),(0x6ce072910cc7fdf0a82,32,48),(0x95035f959c27b1d778c,32,51),(0xa8676ed946d6529f084,32,54),(0x1d870bb624ebe32f45fe,32,55),(0x1196950885396ca27900,33,36),(0x18fb009ecf161de53930,33,46),(0xa3414d5496d58dac4e6,36,38),(0x2e919bd6d7fee7a8a44,36,39),(0x2b80034f720dac58663,38,46),(0x41a63bb8b9f45f1830f,38,54),(0x1a64588d3bfd578981a,38,55),(0x2d52d3f92af342213ea,39,47),(0xa0857862076fb9711c,40,49),(0xca1e895eb61e7b20e1,40,56),(0x32b1ffc8f720c3445a1,41,54),(0xc49b86c07141ab1da7,42,47),(0xc0ddf3c128cb8237dbe,43,43),(0x650da011e0c8f9a72d9,50,51),(0x160947a251ca11879ce1,50,55),(0x162c3474e9eec363d549,52,52)]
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
theorem conclusion : AffineWireTree.Solves t8699 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8699

namespace W113Vega13.C00.N8700
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8700
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8700.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1a266a15811f70ea6,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b0205380f3705360a350a23041d0210080e060d280c2315]⟩,⟨2,0x3d19f96007f43b52,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0x18863f7243a71cce4,0x1001010110002,[.raw 2 0x1f775ff 27 0x12d0228380a370535143314310530052f052e1e240821021f3217]⟩,⟨2,0x1018c82dc7ada494c,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013402]⟩,⟨2,0x757387959a3d877e,0x110101001112,[.raw 2 0x35ddf57 27 0x28380a370535143314310530052f052e1e240821021f3217012d02]⟩,⟨2,0x3faebd1351a80f06,0x110101012001,[.raw 2 0x35dddfd 8 0x13402012f020c04]⟩,⟨2,0x16a84ea2792fe9c98,0x110101011002,[.raw 2 0x35ddd7f 12 0x134020138012f012d020c08]⟩,⟨2,0x1e7a1219183bc8fe,0x1010110201100,[.raw 2 0x1dd7f5f 31 0x1310224040a38053705360a33052f0a2c192b2823081d08190213020e2819]⟩,⟨2,0x8f89bc134f6882fc,0x110100211100,[.raw 2 0x35dfd5f 27 0x12b020a04193819370f360a350a2f0a230e190210040e3c0c2d15]⟩,⟨2,0x216dd68fb251e29f0,0x1211011000011,[.raw 2 0x1d75ff5 25 0x5380f3705360a350a23041d0210080e060d280c2315012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8700.length) := [(0x859ea89c2d0b392a0,1,24),(0x7fdc7a0baebc5508a,2,47),(0xdce13f22e3664344e,2,54),(0xdea90df8eb97e4b6c,6,29),(0xa4026296a1021a52,6,49),(0x2334dcf1df2226aac0,12,13),(0x27dcb1427ccfa67c20,12,24),(0x64f09f36e31c53888,12,33),(0x1d170ec28c16b24ce,12,53),(0x2b028a4ea4ee3f060,13,14),(0x21597240df18565c,13,22),(0x2e10543632d118104,13,29),(0x92b16c5b9f1090f4,13,33),(0xb5a92fef4a6de622c,13,36),(0x5d096b83dc4d4cb10,13,47),(0x9caaa79523288da70,13,55),(0xc8121e6707bc09b0,14,14),(0x13b2b7a036649939c,14,20),(0x104d13c3ff7b5288,14,22),(0x15b2a8c6e0532b248,14,33),(0x2246e19566e868ea,14,47),(0xbb11fd82d3b4fd86,14,49),(0xb17945827735f6dc,22,24),(0x2f825b07aa81eeda,22,53),(0x3405c10df981da978,24,29),(0x641eda3d2f771de34,24,35),(0x19a31b70f5adf4bf0,24,46),(0x1f71b7a2cc50c9894,24,47),(0x40e6f61ab4b4ff860,24,53),(0x1720e5dd17772f5ba,24,54),(0x828175657a6102714,24,55),(0x2bbc53b2838e1813c,24,56),(0x430df0160bf6b500,25,29),(0xdbe49c6d4042e842,25,43),(0x22d23bb452ff2fe4,25,46),(0x564782b144bb84b8,25,47),(0x31292e14454a483b0,25,54),(0x401c1af6c25a796a,25,56),(0x1ec6f2fa8089334a0,29,36),(0x3876f255ce7216070,29,53),(0x11f3da73eadfa42b8,32,36),(0x146e9ebfd50f26492,32,43),(0x18e55f73324e91388,32,45),(0xdb169f2e692c942a,32,46),(0x232741b4006f0b252,32,49),(0x135a58c13626514c6,32,54),(0x112ed1aad951a505a,33,36),(0x2fe165ce10a3df5fe,33,43),(0x326b6839fc4eb851c,33,46),(0x6b314d545b6ce2e4,33,51),(0x5f7d7138f0a84ed2,33,52),(0x1a781d034f4990696,33,53),(0x2a275d5e8db34ff58,33,55),(0xede6699b7741f749e,35,50),(0x46d3bfe4da834e8f,36,38),(0xc180ddd198591623b,36,43),(0xfddfc6520e1a56d,36,46),(0x766dd4e94e8d9442f,36,47),(0xe4a6d77093cfc92a7,36,49),(0x5529d09f2aa6e0cd,36,50),(0x16ee901c5bf22f3578,36,52),(0x7599a5b61b799720c,36,53),(0x4a45bfeeab6da8555,43,49),(0x209fcbfc1942cfd8f,43,50),(0x17cf5e239aeeb5067,43,54),(0x574afe67ea3f8fd4,45,50),(0x2091b0c9a80597345,46,50),(0xfcd1ca932af8e9d4,46,53),(0x9a59ee1fff37ef72,47,49),(0x28c51a7e264bc352b,47,54),(0x38fffa55698e895,49,50),(0xd0f3975e474fe09c9,49,53),(0x9af663fda8d98542e,49,55),(0x3ec95650940ea130a,50,54),(0x9c9777c3d6218ca2,50,55),(0x76de1aa0b2aa1d417,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x116d64657bd22a918,![2,2,2,-2,-3,1,-1,4,-1,-1,1,-3,2]),(0x105fd66bd2daa1770,![1,0,0,-1,-2,-4,1,3,2,2,0,-1,-1]),(0x141da4eca07a338,![26,-40,24,-25,-33,15,2,-3,-5,3,6,-18,16]),(0xb2fc867856472674,![1,3,-2,0,4,-1,-1,0,-1,0,-1,1,-2]),(0x71c86d30acf6d630,![0,3,4,3,0,-2,2,-4,1,-2,1,2,-2])]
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
theorem conclusion : AffineWireTree.Solves t8700 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8700

namespace W113Vega13.C00.N8705
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8705
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8705.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2ebe4c95e883838f0e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x124a103c9167497684,0x1002100111100,[.raw 2 0x1fdf55f 21 0x1438053705350a3405310621021802111911012c02]⟩,⟨2,0x810731c25f0b052c2,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0xe34accdf0c60c9caa,0x2100111100,[.raw 2 0x3fdf55f 12 0x1380135012f06012c020c04]⟩,⟨2,0xd60322cc47c135b38,0x1002100111000,[.raw 2 0x1fdf57f 21 0x138020532052f0a2c02210420041b021a080e1e11]⟩,⟨2,0x1b8abdbbcdbe3d54ce,0x1001200111000,[.raw 2 0x1f7f57f 17 0x138021e351e34052c01290a24161f3c0d]⟩,⟨2,0x3a1a35e0f31f7502,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x2191e2268e9e9b2ec8,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1340205320a300a2e052c01281e2428230a21021d0a002315]⟩,⟨2,0xd264fc962699b496c,0x1002010100110,[.raw 2 0x1ff77d7 12 0x1340201380135012c020308]⟩,⟨2,0xa0f78e130ec8b8c8a,0x1001010100210,[.raw 2 0x1f777f7 8 0x134020135020304]⟩,⟨2,0x573ba648cd0a6ece6,0x1001100211000,[.raw 2 0x1f5fd7f 32 0x1380201a03555341932552c022a462403ea230a21401f0a1e1e191e1002a719]⟩,⟨2,0x16416f939f68f8d58,0x110101010201,[.raw 2 0x35dddfd 15 0x13502013401330131012f0224020b]⟩,⟨2,0x1326f91162bec49158,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x6f06854e5d723f114,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xd1ff420197e64de8c,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x1cb07588d8dc2912a,0x110211000111,[.raw 2 0x35f5fd5 17 0x1e351e34052c01290a24161f3c0d013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8705.length) := [(0x8b6fd8f3abfcfa475c,3,15),(0xed7a0cb713b83eec,3,22),(0x1d6f30be3efddba250,13,13),(0x16b65f7299ed9c6c2c,13,14),(0x42fb30e34101ee38,13,29),(0x26f92ed6bfaf8435a,13,39),(0x659a6c886691caa3d6,13,44),(0x58ea6cda85308847e,13,48),(0x6c4e51822c8777dcbe,13,56),(0x2542cbf5a9e898d7ce,14,52),(0x8b87a80a750289194,15,22),(0x26a3bef05447ccd38,15,31),(0x461a163b5139d086d0,15,46),(0x1b52e39d450719cbda,15,51),(0x11c9dfddb83754218e,15,55),(0x311ebc395d46426a8,16,33),(0xd2df9ea062e208034,16,49),(0x23ecdfaacaa50ea500,18,54),(0x121b9abd4ead06a56e,19,54),(0x15e6efd982a032ff8,20,47),(0xc9ec2e36ce3018316,21,47),(0x12d009107c7f9b1908,22,24),(0x7537ba8f290f139dc,22,43),(0x27fb748051806b8c96,22,45),(0x2d0ca6baf796ab3816,22,49),(0x4133334bcb9868090,22,51),(0x4010af06162f29504a,22,54),(0x33c811b98e0065eb7c,23,50),(0x101a243327c1cfd1d0,24,25),(0xcfc59dee262adf30a0,24,35),(0x111bd26ba8066817148,24,36),(0x552425a7fe47389398,24,46),(0x5e697a4d8f035c6f8a,24,56),(0x24235d371405f22544,25,33),(0x12246f444cdcded18c,25,54),(0x9cfed6cf150d9aa4c,25,56),(0xd667f784cb2d480540,26,36),(0x2f1b0fdad99e345768,26,51),(0x1244f9913a0b206170,26,56),(0x6c68256840fed1dffc,27,36),(0xf16de717b1bda3f5c,27,47),(0xe186b6b6bad316846,28,54),(0x304f2113b3ee689402,29,47),(0x29ccad4ceab11ffae,29,52),(0x56a746208c49f77d5a,29,56),(0x103abccade69d458d8,31,33),(0x18b654ccf0c3599e7c,31,36),(0x7f78b238b22da649c,31,49),(0xb458d52ac27673a00,32,32),(0x523b3686d205ca4a5a,32,44),(0x47410ce167c6722672,32,46),(0x3e18a75979c09d90f4,32,48),(0x299c565226d0440aec,33,35),(0x12a273d36fd4ab33518,33,36),(0x2be56737faa0a83f6,33,40),(0x14e197ef6f84e3d16,33,51),(0x158d27bc917c3e4f380,35,53),(0x1e16990877f87d2da6,36,38),(0x199eb2a11577faf5c,36,40),(0x8c18d3099a97867da,38,56),(0x158b922a740a6988f,39,47),(0x3f9abcde2924d9c07,39,54),(0xbceaa5e26df460ad,40,49),(0xbb162c824b112720a,40,50),(0x2a433eb76172856bc,40,56),(0x46bd43ac9aac224ac,42,50),(0x15a1233bc2f6ebf27f,43,46),(0x327b9ff84c6a0d5037,43,55),(0xb3b4ae5cccf24de99,46,53),(0xc403c81e8d5dacc3f,47,47),(0xe6c27c44b15a2b7e0d,47,52),(0x92c548b91938d6d7f0,49,51),(0x3ea65d0fe47a561dc7,51,51),(0x9403c3c641eb49fc1,51,54),(0x65bff15876138bed8d,51,56),(0x7fafa37daa0b66acf,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8705 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8705

namespace W113Vega13.C00.N8707
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8707
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8707.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3f155,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224020306012c02]⟩,⟨2,0x28072,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,65734,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x131022404053805340a3305320f2e052b041d06190a060f13]⟩,⟨2,0x22183,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,67887,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1340205320a300a2e052c01281e2428230a21021d0a002315]⟩,⟨2,91550,0x110101011201,[.raw 2 0x35ddd7d 8 0x135020304013402]⟩,⟨2,68861,0x1001010100210,[.raw 2 0x1f777f7 8 0x134020135020304]⟩,⟨2,34005,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013802]⟩,⟨2,33607,0x210110100100,[.raw 2 0x3dd77df 12 0x139012e012c022408013302]⟩,⟨2,25887,0x1201001011011,[.raw 2 0x1f7dd75 12 0x133020139012e012c022408]⟩,⟨2,50475,0x110012000111,[.raw 2 0x35f7fd5 6 0x13802013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8707.length) := [(7348,0,0),(14396,0,1),(14493,0,2),(14645,0,3),(14637,0,4),(14540,0,5),(14640,0,6),(14669,0,7),(14477,0,8),(14484,0,9),(14759,0,10),(14532,0,11),(14536,0,12),(7418,1,1),(14641,1,2),(14469,1,3),(14499,1,4),(14536,1,5),(14470,1,6),(14419,1,7),(14713,1,8),(14686,1,9),(14307,1,10),(14610,1,11),(14574,1,12),(7285,2,2),(14558,2,3),(14526,2,4),(14559,2,5),(14547,2,6),(14582,2,7),(14586,2,8),(14613,2,9),(14554,2,10),(14543,2,11),(14529,2,12),(7283,3,3),(14600,3,4),(14603,3,5),(14577,3,6),(14527,3,7),(14503,3,8),(14507,3,9),(0x3be2d2,3,10),(14599,3,11),(0x1aa8f8,3,12),(0xe0619,3,13),(0x5a705,3,29),(0xc1839,3,51),(7279,4,4),(14539,4,5),(14635,4,6),(14638,4,7),(14506,4,8),(14543,4,9),(14660,4,10),(14555,4,11),(14517,4,12),(0x29cfaa,4,36),(0x7cdec,4,46),(0x3bb0a1,4,48),(7282,5,5),(14580,5,6),(14637,5,7),(14554,5,8),(14545,5,9),(14643,5,10),(14522,5,11),(14488,5,12),(7282,6,6),(14535,6,7),(14544,6,8),(14521,6,9),(14569,6,10),(14580,6,11),(14616,6,12),(7241,7,7),(14491,7,8),(14492,7,9),(14508,7,10),(14619,7,11),(14705,7,12),(7306,8,8),(14639,8,9),(14463,8,10),(14596,8,11),(14562,8,12),(7303,9,9),(14436,9,10),(14597,9,11),(14577,9,12),(7287,10,10),(14609,10,11),(14719,10,12),(0x6ad7b,10,55),(7266,11,11),(14502,11,12),(7214,12,12),(0x1b208,12,33),(47108,13,54),(0x2a4b3,13,55),(53266,14,47),(17944,15,51),(0x1b385,16,54),(0x30398,22,24),(92548,22,43),(0xd390a,24,35),(0x112b18,24,36),(0x7f2a3,24,46),(0x36c8e,24,47),(0x1e914,24,48),(0x25df7,24,50),(68524,24,52),(0x418fd,25,46),(70081,26,36),(0x417da,26,46),(0x30abd,27,46),(28990,29,46),(0x2453a,29,48),(47196,29,49),(0x3e288,29,50),(0x1e117,29,54),(0x2e2d1,30,46),(60089,31,47),(54618,31,56),(0x96121,32,46),(8393,32,48),(68178,32,55),(0x2322d3,33,36),(0x343ed,33,45),(0x1ba7f,33,46),(0x1ee27,33,48),(0x69825,33,51),(2309,33,52),(0x250c98,36,43),(0xab0d1,36,45),(0xd2f2e,36,48),(0x195b35,36,49),(0x2aa6ab,36,50),(0x1c91e4,36,54),(0x1b9ec0,36,57),(19215,39,47),(0x2bd02,43,46),(0xb914d,43,48),(0x82c9f,43,51),(0xd3646,44,54),(0x20be5,45,50),(0xeeed5,45,51),(0x2e1e6,45,54),(0x5d2f1,46,50),(0x2260c,47,52),(82461,48,48),(0x1033d3,48,54),(0x6a07f,49,51),(0x6e57a,49,55),(0xde086,50,50),(0x6783d,50,51),(0x983bf,50,54),(0x47312,50,55),(0x588fe,51,51),(0xf2cdd,51,57),(0x37c6d,52,54),(0x1b192,53,55),(0x3fb49,55,56),(78229,55,57),(0x86d34,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(66350,![2,-1,1,0,-4,0,4,0,0,1,-2,0,-1]),(1244,![28,-40,-10,11,13,5,10,12,-20,-18,27,-2,6]),(290,![17,-17,11,-16,13,20,-12,-38,-6,-12,-40,20,39])]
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
theorem conclusion : AffineWireTree.Solves t8707 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8707

namespace W113Vega13.C00.N8708
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8708
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8708.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2122d8f38469b53fd488a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x204a5b719af37fc2c884,0x1001010111002,[.raw 2 0x1f7757f 12 0x12d02030401390135013406]⟩,⟨2,0x793c86a478dca37a82c4,0x1001010110002,[.raw 2 0x1f775ff 27 0x12d023c3923370a360534052f0a2e01272021021b0218060e6417]⟩,⟨2,0xb8f99dbc72d415df08d6,0x110101001112,[.raw 2 0x35ddf57 27 0x3c3923370a360534052f0a2e01272021021b0218060e6417012d02]⟩,⟨2,0x99693de2704af73f2692,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x1310224040f390a381934143319320a230a20041d06132313]⟩,⟨2,0x387f5fe0e103e433743c,0x110101000112,[.raw 2 0x35ddfd7 12 0x1390135013406012d020304]⟩,⟨2,0x84f5084cfe16d575ab02,0x110101011201,[.raw 2 0x35ddd7d 8 0x135020304013402]⟩,⟨2,0xd2b27a958c2c160c4c48,0x1001010100120,[.raw 2 0x1f777df 8 0x134020139020404]⟩,⟨2,0x70995fc3f18bb0118338,0x1001210110100,[.raw 2 0x1f775df 23 0x7d35019634192d0429012632240a1d6418029311013902]⟩,⟨2,0x47d9e0a354b3965e8956,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x62cb15921c12f610d7ea,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x4ff1a33410df59cf24e,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x6eff4b460012bbd8cd0e,0x1001010100210,[.raw 2 0x1f777f7 8 0x134020135020304]⟩,⟨2,0x8a9aa83a7783f5905da,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013802]⟩,⟨2,0x33116542bdc90512823e,0x1011011200011,[.raw 2 0x1d75ff5 21 0xf3905340531052d052506190415140a1911012b02]⟩,⟨2,0x122904bd7918aaad2a1c,0x101001210011,[.raw 2 0x377ddf5 25 0xf390a381934143319320a230a20041d061323130131022404]⟩,⟨2,0x5e085717f32c0ce90e2,0x110101201110,[.raw 2 0x35ddf57 21 0x3739373401270a2120200a1e0a160a136911012d02]⟩,⟨2,0x2577b3a196e0fbd7507c,0x110012000111,[.raw 2 0x35f7fd5 6 0x13802013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8708.length) := [(0x4bc64d3a7ec08e800dc4,12,38),(0xe4aced22a723ec6e8760,13,13),(0xad4231e8f123f4646b8,13,14),(0x15d3e06d852bd6afccdf8,13,24),(0x466e9cdc80963400734,13,29),(0x214e34bacad96ef2a2d3c,13,51),(0x1bbbe8782227b0f81029a,13,57),(0xca7d8a7b4585e77c06e0,14,14),(0xe976d81e38913a30ee58,14,31),(0x55c536d779efbb1520950,14,36),(0x2b5521ad74f053dca4f8,14,51),(0x873659ba2433ba55f670,14,57),(0x134c9156946728a711e0,15,15),(0x31a252921346c18ce9948,15,49),(0x559532712e172d59320,16,24),(0x5257c8f5941a178f3990,16,33),(0xce81b2eb3dc969905524,16,43),(0x123e437cffd36ab0ae53e,17,52),(0x5e77a7673040192ca998,18,43),(0x3148d83fb088e6296240,18,52),(0x20068a43fd34b90a8ac2,18,54),(0x1056180fb302edc533044,19,43),(0x13064dc5e294436a4edc6,19,54),(0x192eb179b481ab2663fe,20,47),(0x6ea42bd44ee74776aa30,22,24),(0x9f08339af157c1853ee8,22,47),(0x1231ddcdbdb6482f41ac,24,25),(0x286f574a63944e0caac2c,24,35),(0x312ef7a2004b163cf4ea,24,39),(0xd8bc844f58191318f32,24,40),(0x38da47c753cc5ce2d76,24,51),(0x23039ed18a82a9d0331ee,24,57),(0x10596c2785908c0d1200,25,29),(0x3f9b99873690464a1510,25,46),(0x6ce70d7b7ed9419bfa98,25,50),(0x4ccafb8a5ffedd146b9c,26,43),(0xcbcb823388dfa9ab98a2,26,45),(0xb8df1bbd96ebbca81924,29,31),(0x14f15d4c99c1f32f2706,29,38),(0x104c84e360371978c94c,29,39),(0x13701f7d834800a3701fe,29,44),(0x1315f8dff42dbe081ad8a,29,48),(0xab7dbf80f3eb1043a504,30,49),(0x6260fad0431371d9ba9c,31,46),(0x2002b8dcf2153232a7174,31,49),(0x633d651effcbb2ad4ec0,31,52),(0x259d37eca143c723e0ffe,32,50),(0x286b10466d6c379e742d6,32,54),(0x8654c280cca12ab290560,33,36),(0x5428433e64eecfec830,33,40),(0x645347d94307587dc17fc,33,57),(0x3eb404ab488134dcb8ec,36,38),(0x680f9d0ed45a65ba650,38,54),(0x936c1ac40d9597503895,38,57),(0xdb06a4af959109fb3cc,39,47),(0x1e2560a7e3713764e10,39,50),(0x3928a813b645950febb5,39,52),(0x21c8e79561a6e958b872,39,53),(0x5c3564f2f89180e96f3,40,49),(0x24a5f60108180e8e9e60,40,50),(0x4125b32c9499ed6908a9,41,50),(0x196ff51a720b5b07952e,41,54),(0xf3b3c73b65a5137bd27,42,52),(0x5449c935570289330b78b,43,43),(0x5a4d703b179ba1245f16,43,55),(0x2f0a3e3cee4745f65d225,45,54),(0x1053028d20aa91ee1813f,46,47),(0x528a72f0d6e5ff5280be8,46,54),(0x35267ba344667ad2e1e6b,46,56),(0xa782ea3de9c8cf37e5c7,47,49),(0xc2fb0923be230944b549,48,48),(0x6a053333b8a153826b0c,48,50),(0x220c23a45c8702e80f455,51,51),(0x82093cbdf6c9e4b624ae,51,55)]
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
theorem conclusion : AffineWireTree.Solves t8708 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8708

namespace W113Vega13.C00.N8709
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8709
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8709.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2bfac,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4b51a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1c44a,0x1001010120001,[.raw 2 0x1f777fd 17 0x12d020a370534042102200218020e0f0d]⟩,⟨2,47827,0x1001010210001,[.raw 2 0x1f77dfd 30 0x12d02643732361933322f7d2e042a0127322314210a1f14190a1501af19]⟩,⟨2,0x1975f,0x110101021110,[.raw 2 0x35ddf57 17 0xa370534042102200218020e0f0d012d02]⟩,⟨2,99842,0x1001010100120,[.raw 2 0x1f777df 8 0x134020137020004]⟩,⟨2,0x230fc,0x110101011021,[.raw 2 0x35ddd7d 8 0x137020004013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8709.length) := [(2448,0,0),(5188,0,1),(5097,0,2),(4758,0,3),(4580,0,4),(4834,0,5),(5078,0,6),(4188,0,7),(4502,0,8),(5120,0,9),(4474,0,10),(5335,0,11),(4830,0,12),(2262,1,1),(4805,1,2),(5278,1,3),(4830,1,4),(4522,1,5),(4758,1,6),(4854,1,7),(4736,1,8),(4898,1,9),(5180,1,10),(4953,1,11),(5188,1,12),(2554,2,2),(5043,2,3),(4421,2,4),(4550,2,5),(5195,2,6),(4567,2,7),(4750,2,8),(5169,2,9),(4893,2,10),(5070,2,11),(4945,2,12),(2412,3,3),(4697,3,4),(5003,3,5),(4906,3,6),(4140,3,7),(4370,3,8),(4929,3,9),(4320,3,10),(5467,3,11),(4982,3,12),(0x17a119,3,24),(0x1d1fb,3,29),(0x46324,3,43),(2663,4,4),(5111,4,5),(4336,4,6),(5010,4,7),(4728,4,8),(4477,4,9),(4736,4,10),(4767,4,11),(4944,4,12),(0x13f4d7,4,46),(2403,5,5),(4474,5,6),(5229,5,7),(4867,5,8),(4584,5,9),(5152,5,10),(4611,5,11),(5079,5,12),(2678,6,6),(4700,6,7),(5042,6,8),(5224,6,9),(4942,6,10),(4787,6,11),(4602,6,12),(2786,7,7),(5401,7,8),(4388,7,9),(4734,7,10),(3953,7,11),(4114,7,12),(2743,8,8),(4704,8,9),(4908,8,10),(4061,8,11),(4130,8,12),(2604,9,9),(4734,9,10),(5089,9,11),(4809,9,12),(2177,10,10),(4693,10,11),(4354,10,12),(2919,11,11),(5575,11,12),(2641,12,12),(72168,12,24),(0x12692f,12,46),(0x7b08a,12,47),(0xcae9d,12,49),(0x2ae148,12,51),(0xa732d,12,52),(0x411ab9,12,54),(0x1898c,14,31),(0x3a08b,14,47),(0x69f0a,15,36),(38249,15,46),(86346,15,51),(0x19700,17,46),(17952,21,55),(0x1c96a,22,24),(0x2233f,22,46),(0x511c4,22,54),(0x44679,22,55),(0x2d09f,24,35),(0x11b774,24,36),(0x1e0f03,24,44),(0xe003b,24,45),(0xeb202,24,46),(0x6bc11,24,48),(0x3a4db,24,51),(0x540be,26,36),(0x2dac9,26,46),(0x249ce,29,31),(4199,29,39),(47176,29,54),(0x51509,29,55),(20396,31,31),(0x20d2f,31,36),(0x2f086,31,55),(0xad086,32,46),(8124,33,39),(0xb77f2,33,46),(950,33,48),(0x684fa,33,51),(13862,36,38),(0x44270d,36,43),(0x1ab73,36,47),(0x39833d,36,49),(0x2162b5,36,50),(0x39200a,36,53),(0x331e1a,36,54),(0x3210d5,36,55),(75962,43,44),(0x39968,43,47),(0x185f2c,43,48),(0x7c8a4,43,50),(0xc68b6,43,51),(0xd9b0d,44,53),(0x91ca5,44,55),(0x9068d,45,48),(0x160d8a,45,51),(0x102288,45,54),(0x14a212,46,49),(0x23c819,46,52),(0x5e263,46,53),(0x386ea,46,54),(0x5be3c,47,55),(0xbf9c7,48,49),(0x1239a4,48,50),(0xfe4ac,48,52),(0x1d2527,48,53),(0xf9e70,48,54),(0x2fd722,48,55),(0x1236f4,49,51),(0x3f82f,50,50),(0xc881c,51,53),(0x136ac4,51,55),(0xbb844,52,52),(0x2541e3,52,54),(0x2ec70,54,54),(71087,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16661,![1,0,2,-1,-4,-2,4,0,2,3,1,-1,-2]),(638,![11,-1,23,-5,-35,-20,40,-5,20,28,5,-9,-23]),(505,![24,-32,-8,32,4,-26,-6,21,7,3,40,-7,23]),(93,![19,8,13,21,-7,-8,4,-37,-29,15,-8,40,26])]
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
theorem conclusion : AffineWireTree.Solves t8709 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8709

namespace W113Vega13.C00.N8712
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8712.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1c08fa425d7b0e77f10,0x1000120111100,[.raw 2 0x1fdf55f 23 0x1438053705350a3402210220021f0218020e1413012c02]⟩,⟨2,0x23d02fad63a88af88c2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x146c3555f6f5d2dd14a,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1340205320a300a2e052c01281e2428230a21021d0a002315]⟩,⟨2,0x10dbd64c81b48d14182,0x120111100,[.raw 2 0x3fdf55f 12 0x1380135012f06012c020c04]⟩,⟨2,0x10d7621b48db00d5cf2,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0xe36e4c88a0c3c41cc8,0x1002101111000,[.raw 2 0x1fdd57f 23 0x1300214360a350534052f052b022102180216040e1913]⟩,⟨2,0x1ab2555cba900838b78,0x1001010100210,[.raw 2 0x1f777f7 8 0x134020135020304]⟩,⟨2,0x357c4a5188e87f153c,0x1002010101110,[.raw 2 0x1ff7757 19 0x13401330131012f0224020b01360135013006]⟩,⟨2,0x885b404fd7f8c41edc,0x1001201111000,[.raw 2 0x1f7d57f 23 0x13002053719360f350f3428240221041f021802101e13]⟩,⟨2,0x6b0e3387ac09e0bd36,0x112101011001,[.raw 2 0x35ddd7d 12 0x13601350130020308013402]⟩,⟨2,0xbc986f8d1c328ae896,0x112010000111,[.raw 2 0x35f7fd5 23 0x14360a350534052f052b022102180216040e1913013002]⟩,⟨2,0x40a718046a1def8804,0x112101010001,[.raw 2 0x35dddfd 19 0x1360135013006013401330131012f0224020b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8712.length) := [(0x755f8597951ef9ade4,1,24),(0x4e1645aefa0ae539fc4,13,49),(0x5576860f0ca5cdf2f36,13,51),(0x3cf8eb5f4efeaaa41c,14,14),(0xb96aef902e7470b9fc,14,49),(0x1e1b47e0c216ea3bb62,14,54),(0x4be9ca2abad3974ecf0,15,46),(0x118f20451674586ce56,15,51),(0x185f14b05b78070d28c,16,33),(0x11c6ce287494f81be74,16,55),(0x91a8e39a0a2efb9370,18,50),(0x31392181004379e7cc,19,33),(0xf0285ee7b5f16104c0,19,55),(0xfbbc1dd9acc23e0070,20,47),(0x86e44bfa5257760c4a,20,51),(0x3b938a3dd3854102a4,20,52),(0x907ef89aa3dcc61818,21,31),(0x73693d15bb86752f8,21,49),(0x1d9d51b342df62b351c,21,53),(0x2252dac5222b6f20bbc,21,54),(0x71cc783aa7f4e592f0,22,24),(0x3abf69178de77d178,22,49),(0x2180548b949d274d6c2,22,55),(0x2b4f30885b204a34dca,22,56),(0x2466cd1ee78562928e0,24,25),(0x63107ff4566eb7a1838,24,35),(0x167d2267ce171bf83ea0,24,36),(0x52eb25359104af3948,24,46),(0x20a569e40df7ffc7db2,24,47),(0x57b71d612f679f1fc48,24,48),(0x1c05216bb9e003aa28a,24,51),(0x3babd9b292a1487888a,25,53),(0x399a3ccdc55a9643d52,26,46),(0x99f6a6baa46ed292ea,26,55),(0x5d571e8a954609b16c4,26,56),(0x2436826e849f651e684,28,55),(0x1f60d6662a1956f4478,29,29),(0x2ac5e3d14e7a2a5cc0,29,33),(0xf33fe25d7a8b17f948,29,43),(0x19ecfdc23278957793c,29,47),(0x25bfb8f2b09e80ff112,29,48),(0x15a78287d51b45fdf46,29,52),(0x8de6db375f02019db68,29,56),(0x8591d262db1cf0991c,31,31),(0x6ea80d173964f48e74,31,32),(0x132a74734f9f7867fca,31,44),(0x45779648349eac6eda,31,50),(0x21f80ca402f8b21ae5a,31,53),(0xb95a50692f7b16c07f4,32,36),(0x76c898aae449348d97a,32,48),(0x516bb47ff94d9157570,32,54),(0xac12675bfd6088c2ac,32,55),(0x9fa60e9056466417d64,33,36),(0x1608d72e52fc724a066,33,46),(0x5eb49bcc3204eb0e9a,33,51),(0x1243ce31e5de84498f6,33,55),(0x3de8ea23076d67c238e,33,56),(0xf57d41afbc6db56dd14,35,53),(0x1342fd8126aeff1488a,36,38),(0x7bcb0aaef0dfbf63a7,38,46),(0xcdcff357ebc78d2c9,38,48),(0x31f7224c34ac638ba2,39,47),(0x464e2a82b6ed8d02c7,39,49),(0x198b306142c187297d,40,49),(0x3c7597a3622cb442b0,40,50),(0x58757687a73a504db4,40,56),(0x1a006d8611e09fc167,41,55),(0x3a77357bbd600257bc,41,56),(0x28c8cb2766f4e89ca13,43,46),(0x77756b2c46a2d5b7253,46,50),(0x79c02f14fee77b56a51,46,53),(0x47b5f1dd9e1209502ae,47,48),(0x6d05aac00e71e974e59,47,52),(0x294f580d96e2f75e3e,48,48),(0x1110fdeb93de4d53b63,49,51),(0xd814e619624a85fa59,50,50),(0x2471442b3f8464e7f04,51,51),(0x353df0dcb7abfb876c8,52,52),(0x28712c0a9f6e98335e2,55,56),(0x50521f44d2148688f27,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8712 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8712

namespace W113Vega13.C00.N8714
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8714
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8714.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x81c581eb9673c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xac4903adcc20,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0203040138022404]⟩,⟨2,0x51995a5c1a540,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201380224020306]⟩,⟨2,0x448a8796a232c,0x1010110201100,[.raw 2 0x1dd7f5f 21 0x131022404053805330a2e052c0a2b021d08190f0f]⟩,⟨2,0xa89cc1e4bbd8,0x110101011201,[.raw 2 0x35ddd7d 8 0x135020304013402]⟩,⟨2,0xa99375ffa9a0,0x110101001112,[.raw 2 0x35ddf57 10 0x1380224020306012d02]⟩,⟨2,0x396a50d8e4ebe,0x1001010200110,[.raw 2 0x1f77fd7 25 0x134020538053605320a30052e0128282428230a21021c2315]⟩,⟨2,0x2305af2247c2c,0x1001010100210,[.raw 2 0x1f777f7 8 0x134020135020304]⟩,⟨2,0x38b776911c878,0x110012000111,[.raw 2 0x35f7fd5 6 0x13902013002]⟩,⟨2,0xa4a82dee8b80,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013902]⟩,⟨2,0xde670e9a4e86,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xa6457d6ea5e4,0x1101001011012,[.raw 2 0x177dd77 12 0x13302013801320131042408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8714.length) := [(0xdb426c9f83584,3,13),(0x41a541e4d101c,3,33),(0xbba997f954050,3,45),(0x41a5311171c590,3,49),(0x35bdc8447df442,4,48),(0xa21b64012d1b8,12,51),(0x9070c745b30c,13,22),(0x29eb64a122c98,13,33),(0x633f91e8ece38,13,36),(0x9070cbd5e66e8,13,49),(0x2f9e3a8377444,13,54),(0x1d28e502ed120,13,55),(0x143dcf83ae830,14,31),(0x11e7caca34d76,14,54),(0x4361c708448a8,14,57),(0x6d4103e81aab8,22,24),(0x288493a6f0b900,24,35),(0x4c1a741ca5e050,24,36),(0x376be69fe36e,24,39),(0xeefe5a87902c,24,46),(0x27a667f1f1c30,24,47),(0xbd312f08156dc,24,48),(0x4244e6e629e9c,24,51),(0x1b81e4e39c0d0,24,52),(0x1baf100870ee54,24,54),(0x103b9991b9458a,24,56),(0x238454e8e03dc,25,54),(0x7a8fa1c220274,26,36),(0x74069aa56d8c,29,47),(0x916b9ec0564a8,29,48),(0x148d40d5c5910,29,51),(0xa4cffc5d46f4,29,52),(0x5057e2b4b9de0,29,54),(0x496ddeff48d4,31,31),(0x42e634154400,31,33),(0x1eb7c5b6a84ba,31,57),(0x1f7aa19c27930,32,32),(0x22e8525c0e9b60,32,36),(0x1ead4b70f48bc,32,43),(0x2496120992362,32,46),(0x1fbf0891a6842,32,48),(0xf9548ca6c25de,32,55),(0x2a7e468f5784f0,33,36),(0x401cb85019d0,33,39),(0x533b7b8a175ae,33,47),(0x525f7b48ec494,33,49),(0x1140b72b6bb668,33,54),(0x2d730a7c8bd5e,33,57),(0x1bc2fb72a29ba2,35,43),(0x35cdc754a0c124,35,50),(0xb3ac7a9a9636,36,38),(0x390fd84a6baa,36,40),(0x1be8621e53178e,36,49),(0x20047953977674,36,50),(0x13bb0d7c94b7a6,36,51),(0x4b019fdc205a30,36,55),(0x5b9c1362d94,40,50),(0x259b74fc0d340,43,43),(0x8abcbe7243dd2,43,46),(0x16378083ee8940,43,48),(0x8d845fd48a4ee,43,51),(0x1052471f631aa5,43,52),(0x192e2d6d0732bc,45,50),(0x9bad21befc43f,45,51),(0x140ce8660268da,46,50),(0x25270baf11eac,47,56),(0x13d4daab848f4b,48,48),(0x1439627c26cff6,48,50),(0x316301a180d77,48,54),(0x14fdb6c97d4f73,49,49),(0x23be1523ca5c0,49,50),(0x155c85d727f005,51,51),(0xd9aed8adacdcd,51,52),(0x2eaa05ca9295c,51,53),(0x1383a383e1a097,51,55),(0x1b596555cc5e23,52,52),(0x84319bddc55b5,53,54),(0x4c71fe4989476,53,57),(0x34b98b8e59b48,54,57),(0x18de13e8f7a6a,56,57)]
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
theorem conclusion : AffineWireTree.Solves t8714 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8714

namespace W113Vega13.C00.N8715
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8715
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8715.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3382194162bdede2e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x24abfa324b0fd5794,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201380224020306]⟩,⟨2,0xa51de7336158b616,0x1001210111000,[.raw 2 0x1f7757f 10 0x1390207040138022404]⟩,⟨2,0xfe3aad2811a8cb0c,0x2100111100,[.raw 2 0x3fdf55f 12 0x1390135012f06012c020c04]⟩,⟨2,0x3d1f33901af07960,0x1010110201100,[.raw 2 0x1dd7f5f 21 0x131022404053805330a2e052c0a2b021d08190f0f]⟩,⟨2,0x154a9b03f94cc71e8,0x1002100111000,[.raw 2 0x1fdf57f 25 0x1390205380532052f052c0420021f041b021a060e020d1e15]⟩,⟨2,0x1961a32d466b9edc,0x1001010200110,[.raw 2 0x1f77fd7 27 0x134020539053805320530052e052c0128282428230a21021c2317]⟩,⟨2,0x215645a5e91041d5a,0x1001010100210,[.raw 2 0x1f777f7 8 0x134020135020304]⟩,⟨2,0xc710ddfa36809850,0x110101001112,[.raw 2 0x35ddf57 10 0x1380224020306012d02]⟩,⟨2,0x1bc7b1e125de37c42,0x110201000111,[.raw 2 0x35fdfd5 10 0x1380224040139020704]⟩,⟨2,0x338d2f098f4d7906,0x112011000111,[.raw 2 0x35f5fd5 25 0x5380532052f052c0420021f041b021a060e020d1e15013902]⟩,⟨2,0x5d8152ea0e52ecf0,0x110211000111,[.raw 2 0x35f5fd5 17 0x1e351e34052c01290a24161f3c0d013902]⟩,⟨2,0x11bc7f43ddb94cca2,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x1143900faedbd7de2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8715.length) := [(0xa91cc0e80710018c,3,38),(0x64ea16168699f0b4,13,13),(0x1df06042d4fd423b4,13,14),(0xa77d2d663d0d0cf0,13,21),(0xbcf1237a6f2bb950,13,22),(0x13c0a93f8681f6fc,13,39),(0xebc412b5059746,13,40),(0x3f58bab2d2be2dd20,13,48),(0x10111c33fc162a28c,13,49),(0x245078448d039bbc4,13,51),(0x53d1f4f2906af2582,13,54),(0x25e7a9ad402aeb22,13,56),(0x5f4db55f8173c11e,13,57),(0x9378193699ccaa2a,14,47),(0x50f467c4ab107feae,14,52),(0x55edd6bdfe33a76c,14,54),(0x2a46bdd271a4e355a,14,57),(0x66e8725f306799788,15,35),(0x20a763f2d87fcaf0a,15,49),(0x147042f1ab61ac060,16,33),(0x119a8ab9e4b298b66,16,53),(0xdf5acd5318edeebe,16,55),(0x35f01a770635a026,21,43),(0x1ff1acfdbbd7b75bc,21,47),(0x663ce496a801cafe,21,50),(0x96f7d6a28a1a9a2c,22,24),(0xe665ba5a763426c8,22,33),(0x2d78c9de5dfc6900c,23,36),(0x385d3022ccc6a520,24,25),(0xbd0816e4855d86274,24,35),(0x6a3061e79d41027c,24,39),(0x3ba84a8f1655a539c,24,46),(0xe8442c6ada76127e,24,47),(0x4ca477a29f7bd2ade,24,54),(0xeb8586ea83e2b4426,24,57),(0x3a61931d3cfccf6e0,25,32),(0x333f7d3dbdc3a65a0,25,48),(0x6ed65b7b3a921764a,25,50),(0x10dfbabc453eebce,25,53),(0x641578f2d26dc9908,25,57),(0xe40baddc7e92c54f0,26,36),(0x3a4d59d9b7ced1e0c,27,36),(0x212f7d510dd704228,29,32),(0x1beb59aa631dbdd7c,31,36),(0x3b65a390512e9f566,31,49),(0x26a0c20143f1a72,32,40),(0x870b3026eacaa98dc,32,46),(0x2f70abf2f805e5ba,32,48),(0x4d3b15aed172a9a84,32,57),(0x16808e7b69d230fac,33,33),(0x7adf10b5060c206c0,33,36),(0x7f7e1cee7c5d93c,33,39),(0x132b9edf2ac48fa56,33,46),(0x26bb978e76a069d6a,33,51),(0x14731f07e9afd3760,33,57),(0xda759fc1cd0b126b2,35,55),(0x1984b17fc4ee30962,36,38),(0x5a49a95fd4e6ae750,36,53),(0x4be77984c0096f9,39,50),(0x355d3d8e7618accf,40,49),(0xb40a91d82585419,40,50),(0x33f56f602711e52,42,47),(0x1434a85c51bc92e9,42,50),(0x660301d8921b81038,43,46),(0xccbab83efe2fbf4d,43,55),(0x11b8ba0705875a619,43,56),(0x529159c4ed89e49d9,46,50),(0x4ff0e27d6059366cd,47,52),(0x48e0b05025c28658f,47,56),(0xcffa6f1f4e630289,49,49),(0x3857fb442eb439e1,49,54),(0x2b2e3d79391e0fb06,51,51),(0x6b357e7dd488f60f,51,55),(0x172b7365c4ca2a0a3,51,57),(0x8a0828391657142b,52,52),(0x86be823105598d179,52,56),(0x29929cf01cd380fe1,53,54)]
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
theorem conclusion : AffineWireTree.Solves t8715 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8715

namespace W113Vega13.C00.N8717
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8717
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8717.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x44735f097178d3ce,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013802]⟩,⟨2,0xd331c5bfadf88de4,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020138020304]⟩,⟨2,0x7e9082a94c965f08,0x110101001112,[.raw 2 0x35ddf57 8 0x138020304012d02]⟩,⟨2,0xfdb4d986a8fa821c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4f9cd30f193f1874,0x1001010100210,[.raw 2 0x1f777f7 8 0x134020135020304]⟩,⟨2,0x5a0eafb7421cf7c4,0x1001010200110,[.raw 2 0x1f77fd7 25 0x134020538053605320a30052e01281e2428230a21021c2315]⟩,⟨2,0x4892b96a8b2f6cee,0x110101011201,[.raw 2 0x35ddd7d 8 0x135020304013402]⟩,⟨2,0x1d2be6b0e97f2808,0x110101000112,[.raw 2 0x35ddfd7 8 0x13802012d020304]⟩,⟨2,0x161047c9c9241e30,0x112101011001,[.raw 2 0x35ddd7d 12 0x13601350130020308013402]⟩,⟨2,0x25b1378662c2f520,0x101021010011,[.raw 2 0x377ddf5 27 0xf3705350f330f32052f052b022102190218040e14150131022404]⟩,⟨2,0x3b28481466de235a,0x112010000111,[.raw 2 0x35f7fd5 23 0x14360a350534052f052b022102180216040e1913013002]⟩,⟨2,0x8399946b6849863c,0x1010120101100,[.raw 2 0x1ddf75f 27 0x1310224040f3705350f330f32052f052b022102190218040e1415]⟩,⟨2,0x1c5ea4e191c2baee,0x1002101111000,[.raw 2 0x1fdd57f 23 0x1300214360a350534052f052b022102180216040e1913]⟩,⟨2,0x157af84d4e1227ba,0x10110100102,[.raw 2 0x3dd77df 12 0x13801320131022408013302]⟩,⟨2,0x63f6e4c6a20dca88,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8717.length) := [(0x83ac0dedfc24554,3,38),(0x31bb4a32147518a2c,6,29),(0x7f44ea69cf4a1144,12,14),(0x1cc7b614d714d13a4,12,26),(0x43145a603ce3bc430,12,31),(0x31a0fd1b18e6cb0c,13,22),(0x4a19fc9ab67ae9b2,13,48),(0x2855ec18bb31dfdf8,13,51),(0x3cc191bd12abb954,14,14),(0x103f313ead8ff518,14,36),(0xf32e54803044b264,14,54),(0x47b43569090adf2c,15,46),(0x3d77264fe1fdd75a,15,50),(0x3a6cc91d3eefaef4,15,51),(0x32721504e23a23d4,16,51),(0x2b1b0a28240b2f60,16,53),(0x9805f4700be5444,17,51),(0x6655f19de671f142,19,51),(0x41eeb69ac82a630a,19,53),(0xa26b846c8701096,20,51),(0x1af85fda8010f64a8,22,24),(0x749ceb90727d73e6,22,53),(0x9ff8e37fc5ed4ccc,22,55),(0x2301138202652c8,24,44),(0x3c38c7d44835fd9c4,24,46),(0x3f165caf21e3a315e,24,48),(0x1a830ffc69fddb6a8,24,51),(0x7227e0c0f20d77ca,24,54),(0x23fdb80a70989cc06,24,55),(0x2ec7f4c4939af0e0a,24,56),(0x6dbc477462a671f4,25,46),(0xf70afd6f8ce3aeda,25,48),(0xc5162c833e09aec4,25,49),(0x162ac2dbe3de25d7c,25,50),(0x1a1ba5956f11d30e,25,51),(0x5cc49a5b39b069ea,26,43),(0x25ea67baeb1ab3f0,26,46),(0x147ad4bfa84dac102,27,55),(0x7ac9ce0a077e936,29,47),(0x6bb8f22c3ab73af4,29,55),(0x2c0477ff87831148,31,31),(0x47b21a05811ee004,31,33),(0x7ad9a56c7647b594,31,36),(0x26d6294878a2f41bc,31,49),(0xadbf67e70c5a83e,31,53),(0x121557995ca5e2b8e,32,45),(0xdf3caaa46bfd6908,32,46),(0x1565c839aaf86e148,32,48),(0xff6a5ee30387e448,32,50),(0x4e757ffd4bfbce14,33,33),(0x1698ffb5c9cbc1440,33,46),(0x71762e4cdede7f7e,33,51),(0x1606e79ababba0432,33,54),(0xd5b7ec327c110bd8,33,56),(0x8c72a84ec4b804592,35,43),(0x634a4ad829665716,36,38),(0x25dcbc4b0d10bcb66,36,43),(0x9ae166f9e746aca,39,49),(0x80af91fe345e395,39,51),(0x1367b21e509bf491,39,53),(0x70a1acfcea67855,40,49),(0x1456589050efbcc7,40,50),(0xce71f5bce691b5c,41,49),(0x17721ced5c47eb6f,41,50),(0x23f12dcfead1f8c,42,53),(0xd8f0388485a473b8,43,43),(0x2a38b128db437d789,45,45),(0x65feb5f0d0a688e0,46,52),(0x867a579623ced35a,47,54),(0x3f933c2007748264,48,51),(0xe65b7a5d06875cd8,48,55),(0x42decb190dc289947,49,54),(0xd520e65cc5e7951,49,55),(0x5a1cbe7db23f07c52,52,52),(0x39568504ef81eb6b5,53,56),(0x2344383d9e996acdd,55,56)]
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
theorem conclusion : AffineWireTree.Solves t8717 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8717

namespace W113Vega13.C00.N8718
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8718
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8718.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x99ab7cf9a79cf33e02c6,0x1001020111000,[.raw 2 0x1f7f57f 24 0x138024b37053655350a34032a0a24241f1c1a021901aa13]⟩,⟨2,0x5f912241f1820e2bff6c,0x1001010121000,[.raw 2 0x1f7777f 22 0x1380241354134022914240a233021041d020d018211]⟩,⟨2,0x7a31efa260c205cca9fe,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x68e2a5d46bce5692adb0,0x1001010200110,[.raw 2 0x1f77fd7 25 0x13402053705320a300a2e0128142428230a21021d14002315]⟩,⟨2,0x898ac0cc49d4a5342c90,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7d1dba30fdbdc3cd707a,0x1020110001,[.raw 2 0x3f7f5fd 21 0x1320205380a37053405310421041f02111e0c0f11]⟩,⟨2,0x2ca747f5713dfb2ccd6a,0x110101011201,[.raw 2 0x35ddd7d 8 0x135020304013402]⟩,⟨2,0x26bd07fbd8a307e4e8bc,0x120111100,[.raw 2 0x3fdf55f 14 0x1380135012f022408012c020c04]⟩,⟨2,0x2797f8a3f2d68c98065e,0x110121000111,[.raw 2 0x35ddfd5 24 0x4b37053655350a34032a0a24241f1c1a021901aa13013802]⟩,⟨2,0x471024a3cb40c35af3f6,0x110101020111,[.raw 2 0x35ddfd5 22 0x41354134022914240a233021041d020d018211013802]⟩,⟨2,0x40415031d10991e53ce2,0x1010210001,[.raw 2 0x3f77dfd 27 0x13202053705340a3305300a2e0a2402210220041502100a0c0f17]⟩,⟨2,0x447a5a6a82101c4c81ee,0x1002101111000,[.raw 2 0x1fdd57f 23 0x1300214360a350534052f052b022102180216040e1913]⟩,⟨2,0x65c3c5d272f0a1c2aa5c,0x2010101110,[.raw 2 0x3ff7757 12 0x12f02013601350130020c08]⟩,⟨2,0x3e7d2d384a7bf566ba72,0x112101011001,[.raw 2 0x35ddd7d 12 0x13601350130020308013402]⟩,⟨2,0x4674acdd1b85316e286,0x1001201111000,[.raw 2 0x1f7d57f 25 0x1300214360a350a34052b28240221021f02180216020e1915]⟩,⟨2,0x6c2fe668ecc9e0a13804,0x1001020100110,[.raw 2 0x1f7f7d7 12 0x1340201370135012d040308]⟩,⟨2,0x7e0e36736f357798854,0x101001210011,[.raw 2 0x377ddf5 25 0x5370a3505340f330532052f142e021d08190f130131022404]⟩,⟨2,0x2a502f04290ae3844bb8,0x110210000111,[.raw 2 0x35f7fd5 25 0x14360a350a34052b28240221021f02180216020e1915013002]⟩,⟨2,0x218403afbab40e55bd58,0x112010000111,[.raw 2 0x35f7fd5 23 0x14360a350534052f052b022102180216040e1913013002]⟩,⟨2,0x2223cbcc2bcdceffc6ee,0x110101201110,[.raw 2 0x35ddf57 31 0xf370a340a330a30052f502e02270a240a231c21161904150a06501b012d02]⟩,⟨2,0x208b3cdcc66e5325272a,0x110121011001,[.raw 2 0x35ddd7d 12 0x1370135012d040308013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8718.length) := [(0x7fee85396a8c46b2fa4c,12,31),(0x26b6576420cff5b78120,13,22),(0x1636095c064e1c3d44322,13,51),(0x62f2c660e510b5e73244,14,14),(0x43c414db919fc3a57c3c,14,21),(0x428a87066ea03de95c8,14,22),(0x878857235faf7b7a8e50,14,44),(0xb7f4d1c53bad4fd26b4a,14,54),(0x7c7487f13c919c7cf054,14,55),(0x79f52248323818874dac,15,22),(0xdcff9711ee5001e9bb8,15,36),(0x166234554fe409ee9636a,15,46),(0x130e4d5b47d8c3d52422e,15,51),(0x604ebf3d947454dbf7e8,16,33),(0x720765a9307700ff958,17,52),(0x9deb744a885d251d513c,18,33),(0x98138b8b6c956fc8d8f2,18,53),(0x376d6a9d7e722debe7e8,22,36),(0x6829395daf5f418b7e32,22,53),(0x84fe3a98249933b57f56,22,55),(0x15492f3414be99ad18cfa,23,56),(0xfc09e792e730b5f952f4,24,25),(0x1665e7e517e4747bf9170,24,35),(0xd60223e0440ffa45a9fe,24,46),(0x9c42c9fa64812ab7b124,24,52),(0xb82f1b9d8d4f31fe188,24,56),(0x6e6d6dafde1e21f2a24,25,29),(0xe5f3a3ea6b7d0c9c5a56,25,46),(0x33122cb9664853c95f54,25,51),(0x18469aab0d4d46e26f55e,25,53),(0x13a443fb99bd374bc0b40,26,46),(0xe7853f0b6cad9efbb33a,26,56),(0x275ca80a39080012bc956,27,55),(0x115e42a6006493414a056,28,53),(0x6ec328e0620d5da458a8,29,29),(0x68e9891a747980adad18,29,48),(0xc62ec4cddb24c6228a46,29,50),(0x28fde6744387792b9286,29,56),(0x30229f49c3333940b9c2,30,53),(0x80b13fa0a83a640b0c90,31,31),(0x2e2fd4f9629e0a25410,31,40),(0xda700d9c8ee86e96ba06,31,49),(0x689ac60dee75312ceb4,32,33),(0x1b4ecf7174c0e3cab7898,33,46),(0xb1b83d24361e27ff895a,36,38),(0x11dc3c7799f0115d3af6,36,39),(0x305536a0ae6231f191aa,36,40),(0x6719193a4794a7401f46,38,46),(0x4ce7eac7c5670447df4b,38,48),(0xa8726edbd5669465abd,38,51),(0x28fc870353276c5e11c0,38,54),(0x11a3581f77b868bbcf7a,39,48),(0x876df4c0ad46144e09e,39,53),(0x11b309c57dcd5041c7e,40,49),(0x28b2cdeb5a1ebdfc8aad,40,50),(0x136a98f0f1447e73e351,40,53),(0x49503d4bd3c781226ef,40,54),(0x3bff877fc8762cecbe56,40,56),(0x28f3acd1477a00e44e07,41,48),(0xdc639251960b6d6ab48,41,49),(0x1df463169568096be1b7,41,51),(0x24eebd1346249069f962,41,53),(0x292cebc895482e7a6468,42,46),(0x14a2c9c54ac66b1eddfa,42,49),(0xee02c583058cb419aef,42,53),(0x627b1a8a2ee1c56f281a,43,43),(0x1adf1d2b211a7b87f4486,48,55),(0x4548c544de0eb966e1e2,49,54),(0x71ec8130d823712562f0,50,50),(0xd0870ef272081e992388,50,54),(0x2e3678366c65ad61a224e,52,52)]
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
theorem conclusion : AffineWireTree.Solves t8718 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8718

namespace W113Vega13.C00.N8721
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8721
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8721.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1619176fb27314fd6a1018c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224020206012c02]⟩,⟨2,0xb4b5ec78257d089221798a,0x1001010211000,[.raw 2 0x1f77d7f 29 0x1370205360a340532232e1e240821041d081902150213060e14061919]⟩,⟨2,0x85ee1bba3be97c0b2e92de,0x1001010121000,[.raw 2 0x1f7777f 19 0x137020534052d0a2404210220021d020e0a0f]⟩,⟨2,0x1342696b9d3b5c80e076316,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb3fb10620407b45442d8a4,0x1001010100120,[.raw 2 0x1f777df 19 0x13402053605350a2404210220021d020d0a0f]⟩,⟨2,0x9aca2a9ed835bf14750732,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b02053605350a240220021d0415020d0a0f]⟩,⟨2,0xbbf02ba79bdd0df7f655ce,0x1001010200110,[.raw 2 0x1f77fd7 22 0x134027d360429012832243223322132200a1d019611]⟩,⟨2,0x9fef21e7274383f0563732,0x1010210001,[.raw 2 0x3f77dfd 31 0x13202323505340a331e2e0127462412211620021d0c1508130a0e640c501b]⟩,⟨2,0x583182b349abf2d909066a,0x110101020111,[.raw 2 0x35ddfd5 19 0x534052d0a2404210220021d020e0a0f013702]⟩,⟨2,0x24867286bf7f2e5140a0a8,0x110121000111,[.raw 2 0x35ddfd5 27 0x1e341e32012a78240a210c20181f021d0a1b0e0e0a0d7317013702]⟩,⟨2,0xa7c19afb9cd340e46af7a8,0x1001010101002,[.raw 2 0x1f7777f 19 0x136020534052d0a2404210220021d020e0a0f]⟩,⟨2,0x442151ccd7dd31921858d8,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1c30dda8dac1b0db9aef56,0x1011011200011,[.raw 2 0x1d75ff5 19 0x53605350a240220021d0415020d0a0f012b02]⟩,⟨2,0x14a6740059c9afe0a2020a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xb7ed399d2a8089a0da446c,0x110101011021,[.raw 2 0x35ddd7d 19 0x53605350a2404210220021d020d0a0f013402]⟩,⟨2,0x1d6d2fc8958ed0c3d5bd86,0x110101211001,[.raw 2 0x35ddd7d 22 0x7d360429012832243223322132200a1d019611013402]⟩,⟨2,0x991c6b240f356bc21aec0,0x1011210011,[.raw 2 0x3f75df5 30 0x6932502f01261e210c200c1f141e161d0a1c0a1b741902a217012e020c04]⟩,⟨2,0x47b6a9fc8862e3eba85e8,0x110101200111,[.raw 2 0x35ddfd5 29 0x5360a340532232e1e240821041d081902150213060e14061919013702]⟩,⟨2,0x3c9d6e1e34b9196d70195a,0x110010200111,[.raw 2 0x35f7fd5 23 0x53505340a320a2e14240a230421040e020d0a13013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8721.length) := [(0xd1b78d033cb8cbcef95908,12,15),(0x71734f21f5ee89b2e617af4,12,26),(0x1d708c36ee904dff86d8952,13,51),(0xcfe0e0465664322578b240,13,54),(0x14a5f8d2f109a94623f8a14,14,14),(0x52a67032268019d98f4ec4,14,29),(0x37983c759f61e26ccc97f2,14,39),(0x1949dc35175abd0abd99b2,14,40),(0x1b4accfd6f93ead5b4b76,14,42),(0x14832ef730268193971b420,15,51),(0x10f50bee5522dcd2686a772,15,54),(0x115c8f91dc950212afa5d60,16,33),(0x6b03580abb8cb78239eb50,17,32),(0x24569159abf528b279cf854,17,36),(0x7af67f9d3207fea5de1568,17,43),(0x3dde56414f09409c5786fc,19,24),(0x2c91e30054239ab179a350,19,33),(0x73b308d8e64acb23048ac6,19,43),(0x5d894e837ea90851109d090,20,36),(0x710eec3325dd742e5031fc,21,21),(0x5fdd765eda0f445c72f64,21,46),(0x538b8f96fc745b2ac7e48e,21,49),(0x8162f9db9336e3bb44b7fe,21,50),(0x65ec3119c1f4c5addb0a30,23,29),(0x681e4aade3fddfcf5b5800,24,25),(0xc28f7a024c9eaae583ad5c,24,32),(0x14b516cd2d6343f5745574,24,41),(0x19a860fe43c478ddc43bb2,24,48),(0x187a72e9f325158e5eee1ce,24,53),(0x56d31f9ef95a2e05c5390a,25,46),(0x2fdf217244820780f0fd5ac,25,48),(0x6ac4a3e7bac934d53c0c50,25,54),(0x1b744439c9934f53cb20b60,26,36),(0x21f37fa51392cc77f3a4b7e,26,46),(0xcad46070c9335bd873df7e,26,53),(0x2879e9f7576a99bfa83100,27,29),(0xbb121ab3c18ff1bff534,28,32),(0x1c884957403d04cbad00178,28,36),(0x9124ee85b3547cc6e6a260,29,29),(0x27f286a5c717b1c429ee78,29,38),(0x8fa6d7abec54555eeddede,29,48),(0x23292122042db49605e324,30,46),(0x207e1d5939a1ead26b399ae,30,49),(0x3b750fb341c26eac4e0ea2,30,54),(0x8842a399afba632430b1b0,31,31),(0x2fe47098992bc132289ca,31,40),(0x12d96f176f93097afd81618,31,54),(0x231eef45174b63845148,32,38),(0x169b394450ca69d4cc4e5c,32,42),(0x487f09ba3dd8669d6ab08,33,33),(0x356398741c086acc411b494,33,36),(0x30d641b34c55d1607f81f6,33,40),(0x91fe21cacd559968b0658,33,41),(0x109a47886ca95cdb4336a36,33,48),(0x175a08ed35930a0778da6c4,36,38),(0x15df08d3f1f20a3d8d8c20,36,39),(0x23666cdb3781cf3ce4cc26,36,40),(0x159802377f54e6107aa308,36,42),(0x98089bcd486a38c7b0d279,38,46),(0x5e074822a869321de2eaa6,38,48),(0x32359b955b369d9867643d,38,53),(0x57e7173457cf2fe1611003,38,54),(0xc7201a349c20bf8b2ef7,39,50),(0x3ffceaa11490a599550102,39,52),(0x270caf9267172dbdf17cf8,40,49),(0x7a9c2cf9e065e633164d09,40,55),(0x10d75e602683c83bd45c34,42,46),(0x5e144fecf3dcab8f491b90,42,50),(0x2c6ff2f79195a43c0708f3,42,52),(0x3071fe71fdc7b04b6280567,43,43),(0x48d7a27840fb8b276a43069,47,53),(0x82e67171ef4115bd52378d7,50,54),(0x18bec035164b5e85f29bcd,52,52)]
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
theorem conclusion : AffineWireTree.Solves t8721 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8721

namespace W113Vega13.C00.N8722
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8722
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8722.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x17ba2ba0fec4baffca,0x1001210111000,[.raw 2 0x1f7757f 19 0x53605350a240220021d0418020d0a0f013702]⟩,⟨2,0x6a1d8ea8f373ffa2,0x1001010111020,[.raw 2 0x1f7757f 8 0x135020404013702]⟩,⟨2,0x35fd17d528a9929ea,0x1001010110002,[.raw 2 0x1f775ff 21 0x12d020a37053605350530052e0621021f020e1411]⟩,⟨2,0xa1c739d81d6695688,0x1001010100120,[.raw 2 0x1f777df 19 0x13402053605350a2404210220021d020d0a0f]⟩,⟨2,0x563730c061b5f33a,0x1001010210001,[.raw 2 0x1f77dfd 23 0x12d021e373735192e0127142116200a1e0a150a136913]⟩,⟨2,0x13a47fad2004e294d4,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b020537053605350530052e052c0a24040e060d1413]⟩,⟨2,0x23aa9488997653746,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b02053605350a240220021d0415020d0a0f]⟩,⟨2,0x11dca377f12299292,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4a436f34c8ef633be,0x1001010200110,[.raw 2 0x1f77fd7 22 0x134027d360429012832243223322132200a1d019611]⟩,⟨2,0x6669dc16b68733d46,0x110101001112,[.raw 2 0x35ddf57 21 0xa37053605350530052e0621021f020e1411012d02]⟩,⟨2,0x8a3ee05cc24b533e,0x1010110201100,[.raw 2 0x1dd7f5f 31 0x1310224040a37053505340a330a32052c052b0a230420021d021902131419]⟩,⟨2,0x39fd321113c33ed9a,0x110201000111,[.raw 2 0x35fdfd5 19 0x13702053605350a240220021d0418020d0a0f]⟩,⟨2,0x347556ab3de7e9856,0x110101011021,[.raw 2 0x35ddd7d 19 0x53605350a2404210220021d020d0a0f013402]⟩,⟨2,0x9b8a1ee6640c6523e,0x1001010200011,[.raw 2 0x1f77ff5 26 0x1370135012d06012a012901280127012614214620141a01af11]⟩,⟨2,0x2795a45064a403f56,0x110100211100,[.raw 2 0x35dfd5f 21 0x12e0204040437033602350134012502190406070f]⟩,⟨2,0xffcb4dfdf13e3e70,0x1011011200011,[.raw 2 0x1d75ff5 19 0x53605350a240220021d0415020d0a0f012b02]⟩,⟨2,0x6f677a6c5cad5d1c0,0x1211011000011,[.raw 2 0x1d75ff5 23 0x537053605350530052e052c0a24040e060d1413012b02]⟩,⟨2,0x9b42d1cff01fd068,0x101001210011,[.raw 2 0x377ddf5 31 0xa37053505340a330a32052c052b0a230420021d0219021314190131022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8722.length) := [(0xb1611cc5b7a8a9e48,6,29),(0x4cf8b909fc7690dc8,12,15),(0x7cb9252396b3f2047c,12,26),(0x7708722a7872a08a0,12,33),(0x1e83c9ec1e34207ba,12,38),(0x7b3756816bf9ce118,13,24),(0xe828ee1ada30df85c,13,29),(0xd3e3c8c8f0bb3854,13,31),(0xeef1929a93d11044,13,38),(0x1f93f98dd6ceccb58,13,40),(0x2f45ba2ceadbf0132,13,48),(0xdc2d6e23ef4abb5fa,13,49),(0x22d5fbf3f41197f9ee,13,51),(0x2b89e6e62bea200830,13,53),(0x28e9ea358f720f3f0,14,29),(0x47cb05ae2b5e8f250,14,31),(0x24e8ef4c92f25add6c,14,36),(0xe2d36750759d5e5c,14,38),(0x1a56c3bb22b3b9b552,14,53),(0x1103bfd202e37b91c0,15,49),(0x5ad82ef584aa8b4ee,15,51),(0x3c0f5bd7710d8e326,15,53),(0x14a43eeeaaf695efd4,15,54),(0x6f784afbeb57b2f90,16,33),(0x412095dfd09fbde10,19,24),(0x5889ae2ab643ddb94,19,50),(0x36a4d21388943f4de,21,47),(0x16f0c5b07544a2eb26,21,50),(0xa87a8fe02bb943bfc,21,52),(0x177e318ff59c3faa50,22,36),(0x611edeb1f479232c0,22,53),(0x7923b475331be7c6,23,51),(0x796ee58716b1f3f1c,24,29),(0x5d1f2ae7511cd53e4,24,32),(0xecd8d1d1764b0212,24,39),(0x3d6a30450e2d02836,24,40),(0x7dc50a2d33761b8e,24,41),(0x20d4b16c618e3eabf4,24,46),(0xb97cc6284d561500e,24,48),(0x520ac5576fd8f811c0,24,53),(0x23ddb85757c021568c,25,46),(0x2a80f33597b74ae0fc,25,48),(0x584fa160d3bf601c,25,49),(0x100db4795bdc8cf7ac,25,50),(0xa541c0bd08305a8a,25,52),(0x8ee6836499c544040,26,45),(0x115820dd762be614ce,26,52),(0x5c926149c2135b7b0,26,53),(0x439764d2f23e5966c,26,54),(0x1da01d652c7fcb534,30,49),(0x32cf37797b660f430,31,31),(0x13d60f644d46373782,31,49),(0x133245b6480f530712,31,53),(0x132b05b27048965fa6,31,54),(0x72a17ee2bf303470,32,32),(0x2600b7832f214afe,32,42),(0x40814f20fc923ae45c,32,46),(0x20d69e0de6171fab9e,32,48),(0xc1749e61a31dd6d16,32,52),(0x8d2a64a1492f86ed0,33,33),(0x3edfe43b69bfae4478,33,36),(0x6bf9005b00eae7698,36,38),(0x22ba884724e5486c8,36,39),(0xb4e54aa2ef27063b2,36,51),(0x18e374bf24f3da2a3,38,49),(0x7e497a55aa4fcb4d,40,49),(0x96a4d3405a850af8,40,53),(0x20ebc66a9bc2c819,40,54),(0x36af868ccce2367cfe,43,43),(0x12c9eebd9c5409bae0,46,50),(0x7f0f140eca9c456e7,50,50),(0xcb65fe6c6850a2df,50,52),(0x4293e7c1011fecbadb,52,52)]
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
theorem conclusion : AffineWireTree.Solves t8722 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8722

namespace W113Vega13.C00.N8724
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8724
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8724.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x14dad237c69229b19eae,0x1001020111000,[.raw 2 0x1f7f57f 19 0x1370219360532142d012a0a24141f020e370f]⟩,⟨2,0x588078f71f7f72ef934c,0x1001010121000,[.raw 2 0x1f7777f 21 0x137020536052d052b0a240421021d0215020e0f11]⟩,⟨2,0x1159506c31dbe37dbd1a,0x1001010120001,[.raw 2 0x1f777fd 23 0x12d020a3719360535053305310530052e0621041f1e13]⟩,⟨2,0x6f66dedcb619422f6e9c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x44cc2e8ec82a3691d0a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x5a1ba9965d12f71a2e7a,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1340205320a300a2e052c01281e2428230a21021d0a002315]⟩,⟨2,0x18b699b1922b16c43828,0x1010120001,[.raw 2 0x3f777fd 25 0x132020a3719360535053305310530052e0621041f3c0c1e15]⟩,⟨2,0x1d5f0dc5ddfb8ba93d76,0x1020110001,[.raw 2 0x3f7f5fd 23 0x132020a370a3605350530052e0a24061f040e140c0f13]⟩,⟨2,0x1e7572443c85fa650ab6,0x1010210001,[.raw 2 0x3f77dfd 32 0x13202233637355a335a2e032701b42410211e202c150813081001960c01b919]⟩,⟨2,0x47303f9c2b1679ea8b6,0x1001101211000,[.raw 2 0x1f5dd7f 23 0x13002053505340a320a2e14240a230421040e020d0a13]⟩,⟨2,0x23266aacc4deb448be6,0x110101020111,[.raw 2 0x35ddfd5 21 0x536052d052b0a240421021d0215020e0f11013702]⟩,⟨2,0xa64dea5100cbcb5de4,0x110121000111,[.raw 2 0x35ddfd5 19 0x19360532142d012a0a24141f020e370f013702]⟩,⟨2,0x65792d9e86c2f07e00c,0x110101021110,[.raw 2 0x35ddf57 23 0xa3719360535053305310530052e0621041f1e13012d02]⟩,⟨2,0x4ae8eef33275001d2fce,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224020206012c02]⟩,⟨2,0x89777c769439edfe614,0x1110121001110,[.raw 2 0x15ddf57 23 0xa370a3605350530052e0a24061f040e140c0f13013202]⟩,⟨2,0x2a9dc34bed06641ec574,0x110101211001,[.raw 2 0x35ddd7d 25 0x5320a300a2e052c01281e2428230a21021d0a002315013402]⟩,⟨2,0x1f8a41ee394ae14af13e,0x110101200111,[.raw 2 0x35ddfd5 23 0x5340f2e0a240221021d0419020e0a060a000a13013702]⟩,⟨2,0xc8223a78d8f2f27d880,0x110101010120,[.raw 2 0x35ddddf 8 0x136020135020004]⟩,⟨2,0x12d766030a6e916b36e,0x110101010121,[.raw 2 0x35ddddd 21 0x536052d052b0a240421021d0215020e0f11013502]⟩,⟨2,0x1aa860bd158292fe89a2,0x110010200111,[.raw 2 0x35f7fd5 23 0x53505340a320a2e14240a230421040e020d0a13013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8724.length) := [(0xb15b36db8fe47ddde904,12,26),(0x21bd01fef1e2356096aac,12,33),(0x4646f22491475536794c,13,49),(0xab35a408c461d53ba8f6,13,51),(0x7ac7bbcde6a9cf1e8624,14,14),(0x20d5e5de5e5e0b20846c,14,29),(0x123b0a863d61d17b0d58,14,31),(0x16edae03d6ac5613524,14,39),(0x1206c97a0996e11efc60,14,40),(0x8fd282bfbdd8833adebe,14,53),(0x10946ceb463316a520c4,15,22),(0x7a404a31ea6a547fe8d0,15,46),(0x1c8b4fc21cbcb2fcedfc,15,48),(0xea1fa574fce22464532,15,49),(0x7395d1fbd64b58142cfa,15,51),(0xee75be3af7d8e7e41c0,17,29),(0x544e5b400a4222d33af4,17,36),(0x17308acc751cf5757a1c,18,32),(0xec8c519502b5ebb405c,18,33),(0x370cc8be071ccc8b5622,18,54),(0x187e501689bbad9ba5d4,19,24),(0x739ff5a11002bf1c9ec4,19,33),(0x768624690baf7c84a5a,20,52),(0x31c2a7ba689daf1f7264,21,33),(0x2ae070b42e251fff2128,22,36),(0x78c29f7f9466cf8eed72,22,54),(0x3b5b29cbc59709054dc0,23,36),(0x1ebdef90066764503e00,24,25),(0x9e3ed566edccae51460,24,29),(0x33429dac5c2a97cd412,24,41),(0x7d9ba4567fd42a965554,24,45),(0xa839e46ac402e6ac23ec,24,53),(0x24f86185fb92465a1de6,25,43),(0x75c8530e539f567f22fc,25,48),(0x38c716c6eb46a40f3c6,25,51),(0x145359ff21c0ac180d568,26,36),(0x107b37ddb47fb6693edec,26,46),(0x124cafb081c468197432,26,53),(0xae718b56c021adaccce0,26,55),(0x178b478d65a58cb8f8c,27,29),(0x29c851a91d6b16e70866,27,46),(0xddcf0be3ea0bdb4403e,28,50),(0x1953dd9b66aa224f73c,29,29),(0x22758987db9599394410,29,52),(0x82de1e5ae7dffcf400da,29,54),(0x3a06b934fd5b745aaa64,31,31),(0x176c70e6c19b52e9c2c,31,40),(0x9d4346308d282cc22a5c,31,49),(0x3ccc85d18b131b90ed30,31,53),(0x2dbd6c496575ac43727c,32,46),(0x133f03bc655d85ed7e02,32,50),(0x1490569a46cafcea2f0d8,33,46),(0x68006a116f8374cf32c0,36,38),(0x62e667ce9ed6fd2ef6c,36,39),(0x306798dc0d3b84f86a49,38,46),(0x2e8b924c0f6a91cca99d,38,48),(0xb905c137f0c9e58b517,38,53),(0x63695bcfcde132dd90,39,50),(0x2c64f32af3c39e6cecb,39,52),(0x86fc4f7903904339995,40,49),(0x28a0687ace91f76dca80,40,50),(0x5da2102f2eccd6f3474,41,46),(0xaefe95379d9ad81014c,41,48),(0x100e96fe1ea5efbc9592,42,46),(0x485ff3c72c977d7b0b2,42,54),(0x2f75e2fecfc8ff770a7d,43,48),(0x490ff11ee0ff4f3cd686,46,54),(0x11c4a728cf234596c4210,47,52),(0x490ff11ee0ff4f3cd686,48,54),(0x2a7dd6d7f9732236323b8,52,52),(0xa408b14df00463a3a166,52,54)]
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
theorem conclusion : AffineWireTree.Solves t8724 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8724

namespace W113Vega13.C00.N8725
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8725
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8725.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1377752631d44,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x10c151f25b44c,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013702]⟩,⟨2,0x775041f1347e,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020137020304]⟩,⟨2,0x4c3d6489d5e2,0x110101001112,[.raw 2 0x35ddf57 8 0x137020304012d02]⟩,⟨2,0x5f36dfe1fbe8,0x110101021110,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,0x55a418f17572,0x1010110201100,[.raw 2 0x1dd7f5f 31 0x1310224040a37053505340a330a32052c052b0a230420021d021902131419]⟩,⟨2,0x68ea31f0de1e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2f610acb9ce,0x10110100120,[.raw 2 0x3dd77df 16 0x137013601350132013102240c013302]⟩,⟨2,0x1f42ed14d660,0x110101011120,[.raw 2 0x35ddd5f 12 0x13602030401370135012d06]⟩,⟨2,0x31f294a48536,0x1011011200011,[.raw 2 0x1d75ff5 14 0x1370135012d020a02060a012b02]⟩,⟨2,0x287ce7667276,0x110101010120,[.raw 2 0x35ddddf 8 0x136020135020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8725.length) := [(0x734c87ef2d6e,3,40),(0xa3bc85348bc9e,3,49),(0x40c457b0b0b28,6,29),(0x903dbbfa74444,6,46),(0x5de98265feca2,6,48),(0x7ca76b5eff30,10,33),(0x1a38f94ffd958,12,24),(0x2cc0e0c9ae848,12,26),(0x424e0527fd0fe,12,51),(0x7d1cab9f9798,13,29),(0x39d5ee9a180a,13,33),(0x1ad4cbcb7fcc0,13,36),(0x285a21d45f0,13,46),(0x110f14de896bc,13,53),(0x120dfd71826a0,14,14),(0x3ded48eeb900,14,24),(0x14f0fd55bf1cc,14,29),(0x55382ad32d50,14,31),(0x248d0cf76ccf4,14,36),(0x41484b6c22ba,14,55),(0x16e72bb30b41e,15,49),(0x2c57b1142aaa,15,51),(0x910b25b14f4c,15,53),(0xc9bd61970a2c,18,24),(0x463391bb1524,18,51),(0x9135f75b93ca,19,50),(0x8e55aa5379e0,20,50),(0x8bba1f62d760,22,50),(0x873cb4b44d8,22,51),(0x7b78b9a442c8,24,29),(0x1083d67c2608,24,40),(0x74468fabbf40,24,45),(0x15b6227ab0654,24,46),(0x20187143d6122,24,49),(0x41a49e9a0f90,24,51),(0x419f7c46d988e,24,53),(0x776231ab1a2fa,24,55),(0x17464acdb5d72,25,53),(0x12b844f0c436,26,51),(0x1c2e1fd1860c0,26,53),(0x28271bbb9e8e,29,33),(0x5bfe6aa0dbb4,29,36),(0x2dff35506dda,29,50),(0x26d396f177ec,29,54),(0x136bbf35d692a,31,49),(0xe7a63ae1f062,32,33),(0xd174ed6adea0,32,35),(0x4f9aecf6d2e9c,32,45),(0x1205a23c7c3bc,32,46),(0x159522c32cb2e,32,48),(0x4534569c53fe,32,50),(0x4d543f6c9928,32,52),(0x4d4331f2190d2,32,53),(0x980a5a1bca30,33,33),(0x26333e79b30c2,33,36),(0x1ebb6c90988ce,33,46),(0xca9d8345c2a7,33,53),(0x21efb2b7c1d47,33,54),(0x3de96330652,36,38),(0x4773a97abe18,36,40),(0x424ed8a85532c,36,49),(0x39e534ece7e24,36,51),(0x402fa0eac2cf4,43,43),(0x2c844380f94ec,43,45),(0x4d4976514642,43,52),(0x53eea8f6144e7,45,48),(0x4e78196225967,45,50),(0x2f01c1bc5faec,45,51),(0x72190194eed6,45,53),(0xd7fb4dc027ba,46,50),(0x69e89c8626c03,46,54),(0x3586c263db362,48,50),(0x9aa8a9c99ca89,48,54),(0x1d889e1c1dbef,49,53),(0x1830e8ffc0d9c,50,54),(0x20181fb0f0782,51,51),(0x1f6d32f2e33e4,51,53),(0x21e03f1f784cd,52,52),(0xf9a621d09bc2,54,54),(0x1b02a17850758,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t8725 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8725

namespace W113Vega13.C00.N8733
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8733
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8733.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x27a7785a81a1120dcd366e4,0x1002101111000,[.raw 2 0x1fdd57f 21 0x13002053805360532052f052e041d0218040e0f11]⟩,⟨2,0x3a73a782fa2a216973ed2ba,0x1001201111000,[.raw 2 0x1f7d57f 23 0x130020f380532052f052e1424021f041d021b02181413]⟩,⟨2,0x6a21510cc201ce819f2561a,0x1001010102110,[.raw 2 0x1f777d7 10 0x1380130012f06013402]⟩,⟨2,0x30328fe3b992971d00d7d3a,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380130012c06]⟩,⟨2,0x1d84712a1b626fdc9f562c4,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380130012b06012c02]⟩,⟨2,0xb1567a422310228c6846aa,0x1001010121000,[.raw 2 0x1f7777f 28 0x13a021e3937381e331e2b012a2c210a20221d16190a180c0e018c17]⟩,⟨2,0x3d47c89763fbb2f3f5c30a6,0x1001020111000,[.raw 2 0x1f7f57f 17 0x13a0205380a240220021f041b02190f0d]⟩,⟨2,0x42b0b76ad226666f20e5606,0x1000120111100,[.raw 2 0x1fdf55f 31 0x233a1e39193805370a3305320a2b32240421081f06191218040f5a1b012c02]⟩,⟨2,0x2672c7e5be911662b7431c2,0x1001010120110,[.raw 2 0x1f777d7 25 0xa3a0539053805370533052f052b041d0219040e0a15013402]⟩,⟨2,0x6c8537fa42aa5e9a863bc,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013002]⟩,⟨2,0x65882db5d5b902c152a88c4,0x1210010000111,[.raw 2 0x1df7fd5 10 0x138020130012c012b06]⟩,⟨2,0x3ff4aacac046fc303ac5e,0x110210000111,[.raw 2 0x35f7fd5 23 0xf380532052f052e1424021f041d021b02181413013002]⟩,⟨2,0x1141801f5900c0955ea52e4,0x110101021001,[.raw 2 0x35ddf7d 25 0x134020a3a0539053805370533052f052b041d0219040e0a15]⟩,⟨2,0x247b84f3a5760362a5d752a,0x110101012001,[.raw 2 0x35dddfd 10 0x1340201380130012f06]⟩,⟨2,0xe489f8da37b9cb23fc6454,0x1110121010001,[.raw 2 0x15dddfd 21 0x53a0a340533052d1e240211040e040d0f11012f02]⟩,⟨2,0x30c75b072ae0e7c1e14d5bc,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0xd057ef7e9851abbc3848,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x1c6d345c4ff263be5a801be,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8733.length) := [(0x1aa4f953d91ba1a0ba9aa44,14,25),(0x112d69931c4b210fb29715a,14,39),(0xbff8b1ade6d9005f18f3f2a,14,56),(0x3e4cda17ee7d1070ac5b5b6,15,55),(0x2f56472d19de90618f6a9b4,16,33),(0x4911558c368b0309588bfb2,16,55),(0x6cd0fd4a54fd414f49f8e4c,16,56),(0x11bf0e854204d699f16d558,17,19),(0x4646507377ec669033d1acc,17,29),(0x3a09a80cbc2cef2d047018c,17,46),(0x4d325bfc610e723b9d298a,17,55),(0x132550ab8c7190b6da993be,18,45),(0x5528f7e46003d1e09266a0a,18,56),(0x3a9b32740aba1621b4cbd36,18,57),(0x4b70f59c6d1430ba7a92c4,19,24),(0x137befb4f855456d492c4d4,19,29),(0x39f8772c3ea0742ffa6b0a,19,43),(0xb0bf60b083ae8bdc20b91e,19,49),(0x1025c51e839c484a028f7dc,19,55),(0x6fd15c9a379cf043ecc3aa0,19,57),(0x7271e7f2dd84724deb874c,20,51),(0xd125e142feb9d26a24fd3b0,20,58),(0x3a834e55c7a8d698094dd74,21,36),(0x2033d841a7f4cf12997056e,21,52),(0x142f4b69af4acdfe9f61d60,22,36),(0x36174d43d3d8de36beb82d2,22,43),(0x2c60ac6afb566ae34f4299e,23,51),(0xe7702c6bc575bbc05a40ff4,24,25),(0x5c98a852101ad31fe595b8,24,39),(0x1d0d4d3ba4a430a72d9e78ce,24,46),(0x363260a69d4a11bcdf6955a,24,48),(0xe007188c304e3640b95f6e6,24,55),(0xe9d82775012fe6c9b73b8d8,24,58),(0xeea3e3a61638e71dd138a80,25,29),(0x1b4617dbee0aee8b37a8a6c,25,33),(0x10978213aecc4cc66a7f02f2,25,53),(0x803dac5c2c9b828953c8fb2,26,55),(0x1417c2ab711bf32b094f6c3c,26,56),(0xbaa00677b4e0a6d9d3b67f2,26,58),(0x30a26d052f6394b33f8d220,27,51),(0x1add09cd9b7c46b42d98dd70,28,46),(0x5906d4bf9bd28d2df79882c,29,29),(0xb5f4423af50b82cd0ad430,29,32),(0x225bd50de2b66ee2a7ccef8,29,39),(0x9a7ad5d27846cb997a1e40e,29,47),(0x18d5239addcea8f9ed0a38c,29,50),(0x9f92c32ea1c73591bcccb8,29,51),(0xe9f6922cbd83b2bdd353a32,31,51),(0x30a9c0355c80826a46ec4ac,31,52),(0x34323471344c61761d1c878,31,56),(0x6071b3e8e19ccf4bdab3fc8,31,57),(0x4a5d83c04df8717b54b18c8,32,46),(0x1fd1eaa582406a45ec6fecf4,33,36),(0xcaab0df9c86b9d393b2dc,33,39),(0x212d0c6bdd3aa018f69fffa,33,56),(0x230b68d288829c05d6e0938,36,38),(0xfcb62eb4458de34b2f5763,38,48),(0x44326a8f8c9d96c039c5ca8,39,47),(0x5a3a95a5d821635a1bdadc,39,51),(0x42aadf31ab2b4f14386ece2,39,56),(0x2a8ececb428f9908f4cad8a,39,57),(0x249bd403bab6032a8b46787,40,52),(0xe6ac7efe2d8c87a066de8b,40,56),(0x5d86e49875dd75d8e69431,40,58),(0x6f1717fc2c8225158983b5,41,47),(0xf4e0dbda7255ecd98e03c6,41,53),(0xb753a52923e4f0c3aae713,41,57),(0x7d3af74cdc441fae7fec3a,42,47),(0x5c4914f15c4bcf438a090b,42,50),(0x14e2098ebc863ff09c4b471,42,51),(0x12c1401dc47a21e730efcf0,42,58),(0x534a954812dcbb853253209,43,46),(0x16f5305c2fb02eef3e610ce,50,50),(0x18fd6ea76d2d701d711029b,51,51)]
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
theorem conclusion : AffineWireTree.Solves t8733 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8733

namespace W113Vega13.C00.N8734
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8734
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8734.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x744f5076052f8,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13002013802]⟩,⟨2,0x29246dc78dde74,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380130012c06]⟩,⟨2,0x6b381ecb099e4,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380130012b06012c02]⟩,⟨2,0x44c8ba1c41308,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d02013a020304]⟩,⟨2,0x82c65aced0788,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013a02]⟩,⟨2,0x764ec736e77c0,0x110101001112,[.raw 2 0x35ddf57 8 0x13a020304012d02]⟩,⟨2,0x1d531fa25b8b68,0x1001010102110,[.raw 2 0x1f777d7 10 0x1380130012f06013402]⟩,⟨2,0x27799eae5865e,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13802013002]⟩,⟨2,0x79d72722563d0,0x1210010000111,[.raw 2 0x1df7fd5 10 0x138020130012c012b06]⟩,⟨2,0x4f3d9d2bd4ed2,0x1110010000112,[.raw 2 0x15f7fd7 29 0x13802233a05370a3523341e322d30192f021d02190217021602123719]⟩,⟨2,0xdf61ed7d26ac0,0x110101012001,[.raw 2 0x35dddfd 10 0x1340201380130012f06]⟩,⟨2,0x570dcb5e76ea8,0x110101201110,[.raw 2 0x35ddf57 29 0x143a0f3714340a2f192e02271e2308210220021e021d0a193c19012d02]⟩,⟨2,0x43f1f326ba340,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1380130012c06012b02]⟩,⟨2,0x65d010b6c00f8,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8734.length) := [(0x4d096f33a0c780,3,13),(0x12a4d6e5500d4a8,12,49),(0x24279ad5599f60,13,29),(0x3c382dee01dd04,13,47),(0x1ad3b428865cc,13,48),(0x2c581199cb8d18,13,53),(0x9ce2ef6929210,13,55),(0x1f8a8be9ef87c8,14,36),(0x1b1cbf5d71c948,14,46),(0x15885136ad3f66,20,56),(0xf414bfd284148,22,43),(0x38bf1700a5d48,22,51),(0x9b6acfcffdb0,24,25),(0x7ae842c3221aa0,24,35),(0x15b479e5cb5fc90,24,36),(0xacd9af9b14a5d8,24,44),(0x12ed3a178e6f38,24,46),(0x6050d5946d8858,24,47),(0x14c54c58ebe3d68,24,48),(0xad8fc5d61e3b72,24,56),(0x1598f7ea612318,25,43),(0x1c8a8c3e35470,29,29),(0x2f75ca8517c358,29,36),(0x63c073d6ab890,29,39),(0x1598f7ea612318,29,43),(0x2535bbae421138,29,47),(0x509d6a75a65108,32,36),(0x7437defff091de,32,48),(0xb008381d0a9f70,33,36),(0x5a8259783718,33,39),(0x278093d2ca7250,33,46),(0xdea95c859e2c70,35,52),(0x762df5f9f44a28,35,57),(0x112d023ffff4d74,36,49),(0x117fd781d25034,36,51),(0x1a02aaa03536a78,36,57),(0x390547df8fdc0,38,47),(0x9393d9616c79d,38,56),(0x226b4434017ce,39,47),(0x6cd98f4650152,39,54),(0x174d6e5f8acf4,39,56),(0x1b97c62eddcf0,39,58),(0x6a689e2a9556e,40,52),(0x116abe27cb3a930,43,46),(0x3fcd0e2e188f8c,43,55),(0xb04e5685825f20,44,51),(0xdf64bdbcd4fa8,44,52),(0xd2873fc4aabe24,44,57),(0x174fabc1362b66,45,49),(0x198834dda4fbb,45,51),(0xb0aba1b5b60f4f,45,55),(0x6b788749662a56,46,47),(0x9ea90941e568ec,46,49),(0xba3e792bb75af0,46,50),(0x366bf610f987f8,46,51),(0x6accac5a96634,46,54),(0xcfc8acc33b7820,46,57),(0x1f8299242e12e7,47,47),(0xa07b10e892a6c0,47,49),(0x8bb574c620e2c6,47,55),(0x2a421d6570e371,48,49),(0x13868756e77e77,48,50),(0x261d743c42fdb2,48,51),(0x223898228d0995,48,57),(0x934194626e2000,50,50),(0x28b7621df99f7,50,51),(0x62d8c605cc0bf8,50,52),(0x220d34f1ecb1b1,50,55),(0x1d456260caba00,51,51),(0x28ddd9c0ac9a90,51,52),(0x1c5c83c8dd678c,51,53),(0x933351763cded3,52,52),(0x8f2aae38e2384e,52,56),(0x455769690fe0ff,54,54),(0x1ea106aa51674f,54,56),(0x233e5f041c81d4,55,55),(0x34cfd4c4226df0,55,56),(0x2b7ceaf8121764,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8734 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8734

namespace W113Vega13.C00.N8735
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8735
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8735.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x41351,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x291b0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,60819,0x1002101111000,[.raw 2 0x1fdd57f 23 0x13002053905380532052f052e0221021d0218040e0f13]⟩,⟨2,0x2ece7,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013402]⟩,⟨2,10563,0x112010000111,[.raw 2 0x35f7fd5 23 0x53905380532052f052e0221021d0218040e0f13013002]⟩,⟨2,83469,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13802013002]⟩,⟨2,43695,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013002]⟩,⟨2,0x1c047,0x110101012001,[.raw 2 0x35dddfd 8 0x13402012f020c04]⟩,⟨2,59519,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8735.length) := [(7829,0,0),(15783,0,1),(16865,0,2),(16468,0,3),(15745,0,4),(16840,0,5),(16646,0,6),(15646,0,7),(16838,0,8),(17267,0,9),(17287,0,10),(17532,0,11),(17717,0,12),(8684,1,1),(16338,1,2),(16185,1,3),(16512,1,4),(16053,1,5),(16765,1,6),(16969,1,7),(17049,1,8),(16748,1,9),(16750,1,10),(16571,1,11),(16292,1,12),(8425,2,2),(16497,2,3),(16581,2,4),(16829,2,5),(16803,2,6),(16409,2,7),(16548,2,8),(16193,2,9),(16317,2,10),(16530,2,11),(16643,2,12),(0xbdf47,2,36),(8982,3,3),(16394,3,4),(16124,3,5),(16348,3,6),(16868,3,7),(16462,3,8),(16991,3,9),(17248,3,10),(16355,3,11),(17314,3,12),(0x1b542,3,33),(0x121c2d,3,55),(8094,4,4),(16433,4,5),(16703,4,6),(16323,4,7),(16930,4,8),(17010,4,9),(17023,4,10),(16990,4,11),(17009,4,12),(8538,5,5),(16588,5,6),(15837,5,7),(16429,5,8),(16500,5,9),(16437,5,10),(17006,5,11),(16705,5,12),(8494,6,6),(16814,6,7),(16718,6,8),(16051,6,9),(16253,6,10),(16328,6,11),(16381,6,12),(0x12136f,6,51),(8404,7,7),(17161,7,8),(16963,7,9),(17225,7,10),(16626,7,11),(16930,7,12),(8288,8,8),(16090,8,9),(16140,8,10),(16065,8,11),(16001,8,12),(8280,9,9),(16362,9,10),(16137,9,11),(16037,9,12),(8164,10,10),(15907,10,11),(16162,10,12),(8138,11,11),(15917,11,12),(8200,12,12),(0x244579,12,24),(0x3e2e5,12,51),(0xae31c,12,55),(0x18bd7,12,56),(58166,13,29),(0x1e156,13,56),(0x19db7,13,57),(0x5e869,14,47),(0x4f183,14,52),(9476,14,54),(54434,18,49),(0x2a3cd,20,56),(29446,21,24),(0x223d2,21,50),(0x444b4,22,56),(0x3715f,24,25),(0x1160a0,24,35),(0x209c14,24,36),(0x57a65,24,44),(0xcd09f,24,47),(0x11ee2e,24,48),(0x117ea9,24,57),(0x20f0a,25,29),(56137,25,33),(0x1fad7,25,49),(0x68e42,25,52),(76780,25,55),(0x5bd42,29,36),(4059,29,38),(0xb5c4b,29,47),(58745,29,56),(0x3789c,32,46),(0xb72e7,32,52),(0x9472b,32,53),(0x1e53d,33,35),(0x2c10a6,33,36),(43815,33,39),(39760,33,47),(0x359f3,33,48),(0x35131,33,52),(0x83525,33,57),(71459,35,49),(0x12eec2,35,50),(17563,35,51),(0x2db997,35,55),(0x295bac,36,49),(0x3605fa,36,50),(0x24b11,36,51),(0xd5b52,36,55),(2101,39,49),(24781,39,51),(22370,39,55),(0x6e8ad,43,46),(0x83dad,43,51),(0x1453c9,43,55),(6734,44,49),(0x1d876c,45,52),(0x63fdf,45,55),(0x6773b,46,50),(0x34d13,46,51),(0x293ec,47,47),(0x101004,47,49),(0x905bd,47,50),(0xb6e2c,48,51),(0x7ccd8,48,55),(0x28d0d,49,53),(0x3a855,49,56),(0x30a9a,49,57),(0x6e616,50,52),(0x4fdd4,50,57),(0x64088,51,51),(0xe51ab,52,52),(0x1affc,53,55),(0x62675,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(504,![25,-32,18,-30,-5,39,0,-40,-14,-11,-18,22,3]),(431,![40,8,-4,8,22,6,-9,21,-20,-22,-26,-27,-27]),(958,![14,-25,1,40,-3,2,-13,-1,-15,9,12,-4,22]),(270,![3,11,-31,-10,2,2,-40,-11,-18,36,8,15,-22])]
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
theorem conclusion : AffineWireTree.Solves t8735 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8735

namespace W113Vega13.C00.N8737
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8737
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8737.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x77601616d9889d6cc6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x73b27b793c37e155f8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x6e8e7fa5c1cdc3b5b6,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013002]⟩,⟨2,0x2aacf0760e1c8baf84,0x1110010002111,[.raw 2 0x15f7fd5 8 0x136020c04013802]⟩,⟨2,0x4eae20f78a0ac95e38,0x1101112000,[.raw 2 0x3f5d5ff 8 0x138020136020c04]⟩,⟨2,0x248a73d6e23e137fe4,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013402]⟩,⟨2,0x73513509807a0e29b6,0x110101012001,[.raw 2 0x35dddfd 8 0x13402012f020c04]⟩,⟨2,0x3026cde0d3c9195aee,0x120010001111,[.raw 2 0x37f7f55 19 0x136020a3905330530061d021902111e0c0a0f]⟩,⟨2,0xd67225640e4bf0ab0,0x120101011001,[.raw 2 0x37ddd7d 21 0x134020a3905330a2f052b061d0219020e320c0a11]⟩,⟨2,0xc91207340c9a26df0,0x110101201110,[.raw 2 0x35ddf57 12 0x137012e012c020608012d02]⟩,⟨2,0x5dfe8026648feb1850,0x1020010101100,[.raw 2 0x1ff775f 24 0x139020c04012a01290128012701261421461d141a01af11]⟩,⟨2,0x3c9e13333a532e17de,0x1010210001,[.raw 2 0x3f77dfd 14 0x132020137012e012c020c02060a]⟩,⟨2,0x2909068143cdcf255e,0x1011011200011,[.raw 2 0x1d75ff5 25 0x5390530052e0a2c0a24021d041902160215140c0f15012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8737.length) := [(0x232aa3561c16d879994,12,26),(0x76c3764805614f3350,13,29),(0x3a11aa461c548dc6e0,13,31),(0x76dec8885017d60ba6,13,52),(0x1cf80a35f9c7b82e972,13,53),(0xf3012c1eed044def3c,13,54),(0x6dc57b8e0512dc2b58,13,55),(0x472aa1ba5c18dcc214,14,18),(0x1c740a7bb8ed9946b8,14,19),(0x3e8d7bd34713a7f754,14,31),(0x29d8cf28618575108a,14,39),(0x135b52d599b3126428,14,54),(0x402ec541e95144830,15,53),(0x1e5542e64da64c5870,16,24),(0x5a4040eb1b57eb8c80,16,54),(0x1fce13622439b3eb842,16,55),(0x37da9ef2836a8bf060,17,29),(0x5d331247ecc992d254,17,48),(0x4a1d6b6dafb4e9d50,17,55),(0x29403febdedf577f80,17,56),(0x10475ca97a8b5b55a0,18,24),(0xa10257a65901e90010,18,43),(0x2cc98ae71d44d3da00,18,57),(0x1ff88b78abfb5e4ee4,19,24),(0x53584627369ca368f8,20,54),(0x97048b78011c5767c0,21,36),(0x736f7fc77f28f0d80,22,24),(0x7bf692702f0a2c686c,22,43),(0x8a62de45dc27623148,22,45),(0x7400a76cd8989f6fe2,22,50),(0x743f02f4effbb8d9ea,22,54),(0xd4eae637465222fd32,22,57),(0x22a991ae9af12b1db8c,23,36),(0xebab0bf72624d4e6a,23,50),(0x1168d74d18a31124d36,23,57),(0x4c30c30e5f8dc5b1d4,24,25),(0x1076149eea365676ec,24,39),(0x1ee648fc1cec7a47e32,24,44),(0x117a004b96f845aca7a,24,47),(0x445162f1a675eaf172,24,48),(0x6612e1ed3b6c5d9dec,25,29),(0x27d4abbaf452138568,25,33),(0x7f7dc09234cac429f4,25,36),(0x28059e81ccd0faf466,25,50),(0x244964e776c869bc9a,25,55),(0x18fe8690309720e51e4,26,36),(0x45ce0b0c13f76c7fb0,26,45),(0x3388216a3beed40780,27,29),(0x208e0e5a8fc48159168,27,36),(0xc67c30ca3490c35f0c,29,31),(0x2120549de4050c88c,29,38),(0xaa8104da3940b1c0a,29,39),(0x1ea47d48e5e226cdefc,29,44),(0x14056fa1cd22b141890,29,47),(0x6ff9e72138371476b6,29,56),(0x17a8ebffbe561e310d6,31,57),(0x201e3d3baec839f8914,33,36),(0x17d56d920a92ea3351c,33,44),(0x211107582735dd163c,36,38),(0x1a3b8e840af40e87ee,36,40),(0x2a13b3ad4b4855b405,38,48),(0x12d21e625c633bc2e1,38,55),(0x292b30e01d8a077a53,38,56),(0x3dd7180a9f14a0ce,39,43),(0x1da57fef234edcf68d,39,55),(0x3502d830d5244caf29,39,57),(0x102f9e7509d1ab3262,40,52),(0x4aed97ff66319fa53,40,57),(0x62a836aac4ffab27e,41,55),(0x2280946bdb426ebf3e,42,57),(0x42ffd15d43a5665ddd4,43,46),(0x4139988137171e0eff,43,47),(0x17639088c94b4a393bc,43,53),(0x194a00cb75a10fd8cca,43,55),(0x6083d53ad18d5f9dcd,45,45),(0x105ae365e543149a2c2,47,47),(0x3528360b0f6b366eab,51,52),(0x698785dc34d45d6fa9,54,54),(0x5d4c2f69d98ce24016,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8737 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8737

namespace W113Vega13.C00.N8739
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8739
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8739.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1422a6073e3dc12a284,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013402]⟩,⟨2,0x2433212ff51d7f696f4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x98bab920d0affbeff2,0x1000120111100,[.raw 2 0x1fdf55f 19 0xf3a05370532022102200218040d0f0f012c02]⟩,⟨2,0x1122fae813855fe54ea,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x1a225ee9df6fbecaaaa,0x1000120101100,[.raw 2 0x1fdf75f 26 0x13a023c32232f0f2c012618210e1e0a1d041c041b380d019b15]⟩,⟨2,0x13f165ea36c749eab1a,0x1101112000,[.raw 2 0x3f5d5ff 8 0x138020136020c04]⟩,⟨2,0x17272e00ff2bd500438,0x110201011001,[.raw 2 0x35fdd7d 12 0x1340201390133012f020c08]⟩,⟨2,0x55b7c6209b35b4cd6,0x110101012001,[.raw 2 0x35dddfd 8 0x13402012f020c04]⟩,⟨2,0xedd9859599c14cb562,0x1110010002111,[.raw 2 0x15f7fd5 8 0x136020c04013802]⟩,⟨2,0x5f5a7e40d189d32c88,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x5d2538fdf589f62d78,0x10210101100,[.raw 2 0x3df775f 17 0x13a023402330131012f0201030d013902]⟩,⟨2,0x8f1e4a50abe1e620d0,0x1010210001,[.raw 2 0x3f77dfd 12 0x13202012e020c0206020108]⟩,⟨2,0x2956586517b1b1a17e,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x7822d324abe94b052a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8739.length) := [(0x256527f70bd728e6eb0,2,19),(0xc0017f742595a27ee6,2,39),(0x6f6c5cee9a8dfe6d76,13,47),(0xaf3fca4daf527203e,13,53),(0x20f165736235eb19c26,13,54),(0xbcc48b70f25bf16a8c,14,21),(0xb35ab105d0ce8b570,14,22),(0xfe591264d61b657aa8,14,25),(0x947abc1bd086b4e474,14,29),(0x12f78a1cdc106480f0,14,35),(0x34d1db6f2e1bb08996,14,39),(0xa3bc8459a3b066aa2a,14,44),(0x2bbdfcf7d7f4dfdb21a,15,52),(0x339458bba59dba62820,15,54),(0x1b95d7e143a05cb5478,15,58),(0xf496e82e5db6a84254,16,49),(0x90d523c4870a9a8a6e,16,55),(0x580620d23e5f5a2718,17,29),(0x15375f767aad33ce4fa,18,50),(0x197bdf33e6c1fa554a8,19,32),(0x204b3795e028b1009e0,19,43),(0x6795e4146155bdb9dc,21,33),(0xb5dc3c35618872bc06,21,50),(0x13c55fb768acc4ec404,21,51),(0xe54088596eb51c07e2,21,52),(0x3410974d48d575ecde4,22,43),(0x45645916758d1c55f40,22,45),(0x125e9d10ee86f9bdfa0,22,54),(0x1652909d9dd6d1512f8,24,25),(0xb1875d503b7bbac4fc4,24,35),(0x133a94a32d40f0d97d6,24,48),(0x130f13327d0237b559a,24,55),(0x58cb28cafcb4d4c3666,24,58),(0xdf6524fc67a2fd9f44,25,32),(0x7b299c0f2a7260ba18,25,33),(0x8593d69c7fd8d5d420,25,43),(0x96cf4c3e9bbb741eac,25,49),(0x42e116e15b3c4994640,25,50),(0x213da1e65cc5612bccc,26,54),(0x470f0e10082534456de,26,55),(0x66673aebf56eb18cc,29,32),(0x53137ec0af32a492d66,29,47),(0x414f2314a38d386be64,29,56),(0x5cfdfe9ceea472bb52,31,49),(0x237d8b9309ac1fbf5ec,31,51),(0x1cf2f32f2d45d7e5c,32,36),(0x24634a49ebd1963cd2e,32,46),(0x157014cb83331308014,32,52),(0x417dea4ec8097b515f0,33,35),(0x8426711349b023ce634,33,36),(0x99ed7296e4617f35a,33,42),(0x401b1f6a49814d35b04,33,46),(0x1b6c8de6394b2054f1a,33,52),(0x877dcd3e1efbb8be6c,33,54),(0x67e69cde7992f9d122,33,58),(0x1f68e6f682c3f731d3,38,47),(0xb4f79a3ee52ba7e13f,38,56),(0xa2ccd083fd03cdb70,38,58),(0x61a9da7c49725d645e,39,47),(0x5ebd6b1fbf8c0f6dc2,39,49),(0xc593682f6d9bf9b3d3,39,55),(0x14df280d7bef9287f,40,55),(0x598a74dc8c646a4ad,40,58),(0x3ea0c43cb1debe869,41,53),(0x3f106b2ededb65fdb0,41,55),(0x69104bc974084330040,43,46),(0x710cd04d1bdd4e7c1f9,44,49),(0x2d6a5d116a1318d539a,45,52),(0x8c8613e83641af6f5c3,46,50),(0x650c399ffb3e154f549,46,51),(0x213bb1746e36e506821,47,47),(0x10f95436007b2a46e5d,49,54),(0x1929ce29635fec4251,51,53),(0x5e68149cc64b8e4fdea,51,56),(0x6e3ae690a7b363b3f59,51,58),(0x70ff4281b3c0414daa,52,52),(0x6ef1041568fb6eca322,52,53),(0x242569d98ea26838885,54,54)]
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
theorem conclusion : AffineWireTree.Solves t8739 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8739

namespace W113Vega13.C00.N8740
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8740
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8740.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1c14a22a85e8f2522a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x42ae7be4bc318f952,0x1020110101100,[.raw 2 0x1fd775f 8 0x131022404013a02]⟩,⟨2,0x1313e3629312f07fcc,0x20110101100,[.raw 2 0x3fd775f 10 0x133020304013a020c04]⟩,⟨2,0xf35e79cf79c974c0e,0x1101112000,[.raw 2 0x3f5d5ff 8 0x138020136020c04]⟩,⟨2,0x913efcad38a14e94a,0x110101012001,[.raw 2 0x35dddfd 8 0x13402012f020c04]⟩,⟨2,0xc0122b4147f89c74c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013002]⟩,⟨2,0xa59bf68c735975308,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f020c04013a022404]⟩,⟨2,0x4960352487142e256,0x1110010002111,[.raw 2 0x15f7fd5 8 0x136020c04013802]⟩,⟨2,0x146200a0ed3eadffc,0x110101010021,[.raw 2 0x35dddfd 10 0x13a022404012f020c04]⟩,⟨2,0x38394eb2a1eb5be46,0x1021010100110,[.raw 2 0x1f777d7 12 0x13a0133012f040c08013402]⟩,⟨2,0x2ad1cfff635248864,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x7906f84bbf903fd9c,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x50d47ff8b9cf0254,0x1001010101102,[.raw 2 0x1f7775f 8 0x13502013a022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8740.length) := [(0xa6b8f7090d2149bb8,2,39),(0xb761094a26e0eef598,12,24),(0x886e0443e16d025d0,13,14),(0x2becc1094d6d92150,13,29),(0x8be9c0e77bab0c958,13,33),(0xa3b6c68c8c3252a3c,13,52),(0x83eccf2bbefe2af52,13,54),(0x316e9f88e78da107c,14,29),(0x1108cb9ff62f446b14,14,52),(0x89fab9c937370ab6,14,56),(0xd890a2acc1c40d61c,14,58),(0x21f2ba8991443d73f8,15,54),(0x3a1453083cb8d9587a,16,55),(0x12f87ad79ee4cfb1f2,18,50),(0x1027d075ad0e657258,18,55),(0x1aaa7ca18c9bda614,19,43),(0x164c7ea4248006a804,21,43),(0x9ec754ebdd73fcbf8,22,24),(0x1055130482cdac352e,22,51),(0x2fd0ce1894800400d2,22,54),(0x2309732ba989291780,24,25),(0x40836c348447023dcc,24,35),(0x21a8cbbabd5cfb8cda,24,44),(0x36b10d431875506e94,24,46),(0x2111b6b3a2584866c8,24,48),(0x8943f4a367503c038,24,58),(0x454755a7127e4cfa8,25,43),(0x4e9a848ced1b565ec,25,50),(0x32fa522fa22bcb49e6,25,51),(0xe038f713472330d52,25,52),(0x68dcc37ff2ebb6fa0,25,54),(0x14e710f93df7b2a3aa,25,55),(0x230d95d86c1fb9800,25,56),(0x75c713ce163fabb2,29,43),(0x884f935922c6cf0aa,29,58),(0x2cf53be4b593da0f0,31,32),(0x89c73b5a2ff98b0c8,31,35),(0x775b2228dc8cce44c,31,55),(0x4666c04ae637100c7c,32,36),(0x6422f29fc292c3d48,32,46),(0xd470a202afef8ad2a,32,47),(0xd8ce16614e27a7730,32,53),(0x2a8c6e8f5288372ac8,32,56),(0x9d5f820146d68fe844,33,36),(0x29fb76929a9cd8ce,33,39),(0x573964b1911e606c0,33,43),(0xd530b8f2d8070272e,33,44),(0xb493c33e535bedb086,35,53),(0x490e514f985e8d58ee,35,54),(0xb0688809f13f4356da,36,49),(0x55be9a3d24a1e55e00,36,50),(0x8bcd337e7b8fc84086,36,53),(0x72737576725e070b0,38,56),(0x99d3c1aa49279755,39,47),(0x2487d9a29b9686af3,39,49),(0x14b6edeb28192f427,39,51),(0x40c8fca35bf8f136,40,49),(0x11aeab5fd9c8641be,40,54),(0x15f3cf4a83296f81e,42,51),(0x96a42d93c4005ced68,43,46),(0x572fb0d97c0cc3d86a,43,55),(0x2918955840a4a75e81,44,55),(0x18ec3e76c5c91542e1,45,52),(0x6939643cbc7ad598b2,45,54),(0x19cda85b8a86e9e6a1,46,50),(0x4af39604e404e8816f,46,51),(0x2bd4cdfbbc1cf153e5,47,47),(0x816c137f7ac750ae7,47,51),(0x2b43f572f3438f163d,47,58),(0x2170abbb2c8c8af901,48,49),(0x2a3be79fa31609987b,50,50),(0x46387422b8a05fac85,50,55),(0x3a5b8b723c403181c9,50,56),(0xabfe995d64587ffe5,51,51),(0xb0f3174e5fef78cc2,51,53),(0x11ded99e4b611945a,51,56),(0xdac3efcddd0b9ef58,52,54),(0x2019905d0b2e18ed99,54,54),(0x2a3b017341ce29e1f6,56,58)]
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
theorem conclusion : AffineWireTree.Solves t8740 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8740

namespace W113Vega13.C00.N8742
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8742
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8742.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4f2090a74a2565aef62,0x1010102110,[.raw 2 0x3f777d7 8 0x12f020134020c04]⟩,⟨2,0x198eaa3db36d95532e4,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013402]⟩,⟨2,0x32760215fd0440266e4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x247983607628a098196,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x661b924e708798c1412,0x1001010121000,[.raw 2 0x1f7777f 19 0x138020533052b0421021d0219020e0a0c0a0f]⟩,⟨2,0x4e43f504b712ff67138,0x1001020111000,[.raw 2 0x1f7f57f 25 0x138021e331e2b01293c240a21181f021d0a1b0c19180e7315]⟩,⟨2,0x2266ac52d33df73739c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020206012c02]⟩,⟨2,0x10a72e4c8fb0ae78a52,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013602]⟩,⟨2,0x262b26d57149059df76,0x110101012001,[.raw 2 0x35dddfd 8 0x13402012f020c04]⟩,⟨2,0x3b78534d38ae758ebb0,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013002]⟩,⟨2,0x81704387a769193322,0x110121000111,[.raw 2 0x35ddfd5 25 0x1e331e2b01293c240a21181f021d0a1b0c19180e7315013802]⟩,⟨2,0x3635f49c18645349b7c,0x110121010001,[.raw 2 0x35dddfd 25 0xa3705340533052b1424022102190218040d0f13012f020c04]⟩,⟨2,0x4bda5528e18235f046,0x1110121010001,[.raw 2 0x15dddfd 21 0x5380a340533052d1e240211040e040d0f11012f02]⟩,⟨2,0x1d1ed33c02ad696080a,0x1110101201110,[.raw 2 0x15ddf57 12 0x12e020c0206020108013202]⟩,⟨2,0x2791351b93b60e4334e,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8742.length) := [(0xc60537ea892c4f2a268,12,14),(0x1d54ccb34bb0661b50cc,12,26),(0x2e679f25f92e78004d08,12,33),(0xc3ae61289742f18c70,12,38),(0x3d5c0967be84ce1493e,12,40),(0x1390e92c9d77cf87e170,13,48),(0x2895e5d049a288c8b20,13,53),(0xb58d381a22b698f870,14,14),(0x78ab428529904cecdc,14,18),(0xadb35739f42345c670,14,22),(0x87ab38c792712dd02e4,14,29),(0xc13d3b0e10346a9cf0,14,39),(0x129f06957d2e004757f4,14,46),(0xe36e5c77b12046d5122,15,46),(0x27d9812d0983357a50,16,49),(0x17f16a086be053d1d56,16,53),(0x380b42192dfe1faaf34,17,29),(0x6768b2614b25d31ec20,18,32),(0x8626dabeee2e8461ab6,18,43),(0x191862510fc038e873c,18,45),(0x6e4c0002680ec8c39a0,18,51),(0x1af309192e859563f40,19,29),(0x1d9415852043f173428,19,49),(0x779c53867683e5f7d82,20,47),(0x20ab864f2b90b587006,21,55),(0x5734c175fd0f522ee74,22,43),(0x5cedfc3e97338804186,22,51),(0x1ac485dc8dcf7ee84ca8,23,36),(0xb7e347c713f4869bc10,23,55),(0x6f1aadd10e98c721410,24,25),(0x1a91fc90a74355faadec,24,36),(0xa54a6c61e951ae86978,24,46),(0x82464d3e738c334ede0,24,47),(0x937f69a72e6aa061df2,24,56),(0x2fc3b99ad82644fee44,25,29),(0x146eea81a487674e1a6,25,47),(0x1fee1f6aac7b50b60a2,25,52),(0x9127e35aac84ddd7bf8,25,53),(0x31dd7f9619f91c33fa0,25,55),(0x1db2a0e957d1a77aab4,25,56),(0x38057054d712f099912,26,46),(0x2f0abc9d5b78d91e3c0,26,56),(0x5c41ae39a7fc523d90c,29,29),(0xfd06e6c6c022eafe4a0,29,43),(0x13a4dc5abc90de9b5b66,29,47),(0xc9fce4d16b8d9fd6a72,29,51),(0x24c3f9f12a67ba621e0,30,56),(0x2a35898087291b62496,31,55),(0x1d0610a292981c01d28c,32,36),(0x624fe6f46900b88c636,32,46),(0xbfbcb86494849c4cadc,32,48),(0x32a17150ebb22c3d8a64,33,35),(0x3d7865f51d67bcd5d534,33,36),(0x34739f46a0bbf52d02,33,39),(0x54b23b893a19d4f4dc8,33,46),(0x4c58eafacc8b4259a0e,33,55),(0x39d76481f6b22a30961e,35,53),(0x43eebd49fd6c8520e8,36,38),(0x27dad2c85e198154b3ca,36,49),(0x97221fbe9ab6595315,38,48),(0x83d58ded3932b66bf2,39,47),(0x1231efc15882399ae22,39,51),(0x149d4db2cd58d9edeb,42,51),(0x46580bd146ba9cba9be,43,46),(0x141f2afb371df156ce72,43,48),(0xd6466e8e7a3c7677334,45,45),(0xb9586d79b9b3ec40b48,45,46),(0x15fc00e8657fda67380a,46,51),(0x52a90b4b13438431312,47,47),(0x132a18a995060e1921e5,47,51),(0x1ec376f6131d0a201fe1,48,51),(0x1b44b1847502cce5162,51,53),(0x1574c54aa9a8e4655727,51,55),(0x1cc2c599a933074d133c,52,52),(0x1a8f123da4d49345bd5b,52,55),(0x181c7974caad7fec9c2f,54,54),(0xfbcb0877109758e1865,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8742 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8742

namespace W113Vega13.C00.N8743
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8743
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8743.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,62905,0x1001010111002,[.raw 2 0x1f7757f 10 0x1360130012d06013802]⟩,⟨2,0x41ad9,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013402]⟩,⟨2,26203,0x110101001112,[.raw 2 0x35ddf57 10 0x1380136013006012d02]⟩,⟨2,0x2630d,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2e6ec,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1c7c1,0x110101011002,[.raw 2 0x35ddd7f 12 0x134020138012f012d020c08]⟩,⟨2,72160,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013002]⟩,⟨2,49113,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,57312,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8743.length) := [(2741,0,0),(3969,0,1),(3489,0,2),(4978,0,3),(4933,0,4),(3514,0,5),(4538,0,6),(5436,0,7),(4932,0,8),(4200,0,9),(4932,0,10),(4635,0,11),(4575,0,12),(2177,1,1),(6170,1,2),(4491,1,3),(4750,1,4),(6637,1,5),(4439,1,6),(2301,1,7),(4789,1,8),(2315,1,9),(4121,1,10),(4762,1,11),(4558,1,12),(3118,2,2),(3827,2,3),(4236,2,4),(5037,2,5),(4635,2,6),(2871,2,7),(4511,2,8),(4079,2,9),(4287,2,10),(5080,2,11),(4487,2,12),(0x4e138e,2,36),(0x89857,2,46),(2569,3,3),(3969,3,4),(2932,3,5),(4378,3,6),(5952,3,7),(4038,3,8),(5800,3,9),(5220,3,10),(4897,3,11),(4486,3,12),(71310,3,24),(0xf9ae6,3,43),(0x1dafe9,3,51),(2582,4,4),(4623,4,5),(4727,4,6),(4403,4,7),(5561,4,8),(3259,4,9),(4145,4,10),(4154,4,11),(4503,4,12),(2338,5,5),(4756,5,6),(4152,5,7),(4752,5,8),(5288,5,9),(3606,5,10),(3833,5,11),(4470,5,12),(2623,6,6),(3790,6,7),(5076,6,8),(3714,6,9),(4688,6,10),(4453,6,11),(4534,6,12),(3280,7,7),(3490,7,8),(5926,7,9),(4928,7,10),(4141,7,11),(4545,7,12),(3074,8,8),(2188,8,9),(4292,8,10),(4459,8,11),(4510,8,12),(3691,9,9),(4770,9,10),(4163,9,11),(4535,9,12),(2656,10,10),(5139,10,11),(4538,10,12),(2861,11,11),(4541,11,12),(0x74cd4e,12,12),(0xcec3a,12,13),(0x54e2a,12,14),(0x20a3b8,12,24),(13666,12,29),(0xd2ac7,12,32),(0x37337a,12,33),(0x3fca3,12,43),(0xe96df,12,47),(0x2f8643,12,49),(0x1129f5,12,51),(92466,13,29),(0x53721,13,47),(75543,13,48),(0x804d9,13,53),(0x268f6,14,46),(0x853ed,14,47),(9200,18,51),(96255,22,43),(0xace4a,24,25),(24268,24,35),(0x10d048,24,36),(0xb79c3,24,44),(0x1d3a30,24,46),(0x99e47,24,47),(0x6a4f0,24,48),(15764,24,55),(10211,25,50),(0x25272,29,32),(69919,29,47),(76430,29,51),(0x3065b,29,54),(0xa9a0a,32,36),(0x1fde2,32,46),(0x2d00b,32,48),(0x47db8,32,52),(0x657f8,33,35),(0x24fb66,33,36),(0x122044,33,47),(0xdbb49,33,55),(0x21c0f,36,43),(0x2b5b3e,36,49),(0x1e39f9,36,50),(95799,36,52),(30217,38,52),(0x32b6b,43,46),(0x7fb85,43,48),(0x294ae,43,52),(1944,43,53),(0x1d59b,43,56),(4235,45,47),(0x3f4a7,46,51),(0x3072e,46,54),(0x10983d,47,49),(0xaa7c4,47,51),(0x57fb1,47,52),(80177,48,51),(0x36209,48,55),(0x72eed,49,55),(0x9ae12,51,55),(0x3f3c7,51,56),(0x51ebc,52,54),(66990,53,55),(0x1f2bc,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(11014,![1,-2,1,1,1,4,-3,-2,-2,-2,0,0,0]),(43,![23,-31,-40,14,15,-12,-15,38,-1,12,-2,-10,0]),(9076,![0,4,0,1,4,-1,-2,0,0,0,-3,0,0]),(2791,![21,-2,-5,9,12,-24,9,-11,24,-40,17,24,0]),(56,![17,24,33,34,-34,-22,-37,31,-40,-4,21,23,0]),(10345,![1,-4,1,-2,-2,3,1,-1,-1,-2,-1,2,0]),(1875,![14,-40,-37,30,34,-3,2,0,10,-5,6,-4,0]),(186,![2,21,-2,-21,27,11,9,-15,34,-40,-18,-20,0]),(0x4859b,![2,0,-2,-4,-1,-3,3,1,1,0,2,1,0]),(15516,![0,1,-1,2,0,-4,-1,2,1,2,0,1,0]),(1246,![5,-13,14,-15,-3,40,10,-20,-9,-25,-4,-11,0]),(2487,![5,-40,11,17,-6,36,-6,-14,-12,-23,3,2,0]),(110,![19,-38,-40,29,3,-21,22,29,-2,19,22,-18,0])]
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
theorem conclusion : AffineWireTree.Solves t8743 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8743

namespace W113Vega13.C00.N8745
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8745
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8745.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4648c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,57627,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,10197,0x110101021110,[.raw 2 0x35ddf57 8 0x137020104012d02]⟩,⟨2,51598,0x1110101021110,[.raw 2 0x15ddf57 10 0x137020c020106013202]⟩,⟨2,0x29b72,0x110121001110,[.raw 2 0x35ddf57 14 0x137012f012c0224020c0a012d02]⟩,⟨2,33479,0x2010101110,[.raw 2 0x3ff7757 21 0x12f0205360a34052e052d041d0218040e140c0f11]⟩,⟨2,52217,0x120111100,[.raw 2 0x3fdf55f 14 0x137012f012d022408012c020c04]⟩,⟨2,16328,0x1010102110,[.raw 2 0x3f777d7 8 0x12f020134020c04]⟩,⟨2,0x251f5,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013402]⟩,⟨2,29800,0x1010120001,[.raw 2 0x3f777fd 10 0x132020137020c020106]⟩,⟨2,82223,0x110101012001,[.raw 2 0x35dddfd 8 0x13402012f020c04]⟩,⟨2,13331,0x110121010001,[.raw 2 0x35dddfd 14 0x137012d012c022408012f020c04]⟩,⟨2,12978,0x1112101010001,[.raw 2 0x15dddfd 21 0x5360a34052e052d041d0218040e140c0f11012f02]⟩,⟨2,2823,0x210101110,[.raw 2 0x3ff7757 23 0x12f02240405360a34052e052d041d0218040e140c0f11]⟩,⟨2,163,0x1110100201100,[.raw 2 0x15dff5f 30 0x12e020c046932502f01261e210c200c1f141e161d0a1c0a1b741902a217]⟩,⟨2,6072,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,20361,0x1000110201110,[.raw 2 0x1fd7f57 31 0x12f0224020c0605360a340a320531052e052d28230420081d0212060e1e17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8745.length) := [(6111,0,0),(12280,0,1),(12309,0,2),(12392,0,3),(12250,0,4),(12319,0,5),(12365,0,6),(12337,0,7),(12330,0,8),(12311,0,9),(12293,0,10),(12330,0,11),(12318,0,12),(6171,1,1),(12331,1,2),(12300,1,3),(12274,1,4),(12291,1,5),(12287,1,6),(12301,1,7),(12306,1,8),(12279,1,9),(12345,1,10),(12310,1,11),(12280,1,12),(0x20d771,1,43),(6135,2,2),(12373,2,3),(12283,2,4),(12257,2,5),(12334,2,6),(12314,2,7),(12328,2,8),(12322,2,9),(12334,2,10),(12303,2,11),(12284,2,12),(0x26b197,2,46),(6064,3,3),(12390,3,4),(12366,3,5),(12155,3,6),(12253,3,7),(12221,3,8),(12217,3,9),(12275,3,10),(12264,3,11),(12279,3,12),(0x41e099,3,43),(0x88b68,3,45),(0x12c532,3,53),(6126,4,4),(12324,4,5),(12359,4,6),(12373,4,7),(12329,4,8),(12325,4,9),(12277,4,10),(12312,4,11),(12363,4,12),(6134,5,5),(12346,5,6),(12291,5,7),(12353,5,8),(12329,5,9),(12300,5,10),(12321,5,11),(12291,5,12),(6115,6,6),(12276,6,7),(12250,6,8),(12257,6,9),(12322,6,10),(12297,6,11),(12295,6,12),(0x24246f,6,36),(6121,7,7),(12302,7,8),(12260,7,9),(12282,7,10),(12321,7,11),(12296,7,12),(6124,8,8),(12301,8,9),(12301,8,10),(12274,8,11),(12323,8,12),(6133,9,9),(12310,9,10),(12319,9,11),(12312,9,12),(6158,10,10),(12319,10,11),(12296,10,12),(6142,11,11),(12307,11,12),(6152,12,12),(0x2b48f,12,15),(0x3963a,12,23),(0x341d4,12,24),(0x55a1b,12,47),(0x4c66c4,12,49),(0x24b7fd,12,53),(0x35b1e5,12,55),(0xbbe5d,14,36),(0x4adc0,14,44),(0x1d053,14,46),(0x7d178,14,47),(0x2a76d,16,47),(650,17,47),(0x1c24c,18,51),(4920,18,53),(0x576d3,18,55),(0xeaeb6,21,36),(13313,22,43),(13195,22,54),(0x1e34d,24,35),(47309,24,45),(29669,24,46),(77828,24,47),(0x4f9de,25,46),(22118,26,54),(0x1be57,27,36),(35692,29,35),(48363,29,39),(0x1fc6e,29,53),(0x25966,34,43),(0x40983,35,43),(0x97443,35,46),(0x98fee,35,48),(0xcb9ac,35,54),(0xe6ce9,35,55),(0x19299,36,38),(13255,36,42),(0x311e0f,36,43),(0x10e061,36,51),(0x602de,36,53),(0x3beb39,36,55),(41555,38,47),(0xe90b1,43,46),(0xee5c0,43,48),(0x21a0e,44,51),(0x13387e,44,53),(0x3c7b9b,44,55),(0xc8789,45,47),(0x17decd,45,52),(50428,46,50),(0x10d93d,46,51),(0x1b134a,46,53),(0x220723,46,55),(0x6e6aa,47,47),(0xc6a60,47,49),(0x11b545,47,51),(0xc38a5,48,50),(0xbf93c,48,51),(87138,48,53),(0x65144,48,54),(0xf8ff6,48,55),(0xedb73,50,50),(0x10f0fe,51,52),(0xf5350,52,52),(0x236f5,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(20689,![3,0,3,0,-4,1,4,-3,0,0,-2,-1,0]),(35145,![3,-4,-3,3,0,2,-1,2,-1,-1,2,-4,0]),(3881,![8,-2,9,-20,7,10,-16,-6,-10,-10,-4,-4,0])]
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
theorem conclusion : AffineWireTree.Solves t8745 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8745

namespace W113Vega13.C00.N8747
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8747
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8747.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x105d4882f87158,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404012c02]⟩,⟨2,0x8f3da3a80ab5e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xfee6f8ec1ae2,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020137020a020606]⟩,⟨2,0xbc98170829760,0x1001010210001,[.raw 2 0x1f77dfd 23 0x12d0205370a36052f0a2e052c012714241e230c211e13]⟩,⟨2,0x24bc53613f580,0x110101011002,[.raw 2 0x35ddd7f 8 0x134020137020204]⟩,⟨2,0x33da10af5184c,0x110101012001,[.raw 2 0x35dddfd 8 0x13402012f020c04]⟩,⟨2,0xbdf1a05abb1c,0x2010101110,[.raw 2 0x3ff7757 21 0x12f0205360a34052e052d041d0218040e140c0f11]⟩,⟨2,0x19c17da466038,0x1010102110,[.raw 2 0x3f777d7 8 0x12f020134020c04]⟩,⟨2,0x2f503893c9a54,0x1001010100112,[.raw 2 0x1f777d7 8 0x137020204013402]⟩,⟨2,0x2400f34e13220,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013402]⟩,⟨2,0x56ed03979926c,0x112101010001,[.raw 2 0x35dddfd 21 0x5360a340532052e041d0218040e0f0f012f020c04]⟩,⟨2,0x5e62f1aa2960,0x1001010100012,[.raw 2 0x1f777f7 21 0x137020538053605350f340533052b0621040e1411]⟩,⟨2,0x75a21dfd3f240,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xef9a90484728,0x110101201110,[.raw 2 0x35ddf57 23 0x5370a36052f0a2e052c012714241e230c211e13012d02]⟩,⟨2,0x17ea0aad36970,0x1011010200011,[.raw 2 0x1d77ff5 10 0x137020a04012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8747.length) := [(0x52b62db6849918,3,13),(0x307a4e4e63e9c,3,29),(0xc0bc584edad94,3,33),(0xc6363c0ef4fa,3,38),(0xcabef06bb9f38,12,13),(0x1cf66b1e2a2500,12,15),(0x34d5334fb64194,12,26),(0x836fd769eb6c,12,38),(0x4bbefdfb4d04,12,41),(0x1354384767d3d8,13,48),(0x14efa1de6b6aaa,13,55),(0xaf71e2d92fc00,14,14),(0x5c557cf4f6ef0,14,31),(0xcfd1073ce210,14,39),(0x10514bd8fe1e12,14,52),(0x1f5edfcd04eb8,14,53),(0xb279d0e5d628a,14,55),(0x1e2213f92affec,15,36),(0x1e4446274ddda,19,54),(0x1a2f7e379435c8,20,36),(0xd294b7273d66c,20,47),(0x2318ad537710,22,36),(0x53358aefd956e,22,52),(0x29a8af01f3b970,24,36),(0x4fa82dc9c866a,24,43),(0x1fee14bf09f600,24,48),(0x5eb9f54a339c0,24,52),(0x1a9794c094f078,24,55),(0x139ca603b28c8,25,33),(0x13dd5426987df6,25,46),(0xcb0f833bf5b9c,25,53),(0x178889dbddd650,25,54),(0xce7c86efe094,26,36),(0x7e88b79cf4a00,26,43),(0x60ed56842bb8c,27,52),(0x2c8ee7a01d5180,29,36),(0xc7ab87c3f762,29,47),(0x73669d37928ca,29,48),(0x1b6e8e23e131c,30,54),(0x12373f552c795e,31,49),(0x5c3a4dc32075e,31,51),(0x2b8fc6ecc72e00,32,36),(0x133c57a13fef2e,32,46),(0x83b821f8c9e9a,32,47),(0x1aee48b6951c,32,48),(0x10211ff4655226,32,54),(0x8a2921af39380,33,35),(0x40054dd95ac7bc,33,36),(0xab78769078e,33,39),(0x4bace892a152,33,40),(0x185c6a760d1ca4,33,43),(0x1198a2044fc46e,33,47),(0x245566f51e3734,33,48),(0x16defb59ccd9b4,33,55),(0xe207cde6830c4,33,56),(0x2ec52107a4c97,38,46),(0x3f87e769dd0,38,47),(0x42376e5670b5f,39,47),(0x231991f68c450,39,54),(0x2b786973ae6e3,40,52),(0x93bfbcbdef88,41,54),(0x399dd356d2e5,42,54),(0x1cb308e7b72bf3,43,43),(0x196cc8055d38cb,43,48),(0x13a2a803072bbc,46,51),(0x1289ca7cf737cf,46,56),(0x1148977e28d754,48,51),(0x3736e104469cdd,48,56),(0x161180289d2eaa,50,53),(0x22d85302107c87,50,55),(0x26e169722ca0e,51,51),(0x13e6dee8a7a27b,51,53),(0x185d52f92b565d,51,55),(0x592006ce08cc,52,53),(0x15178556f0bab0,53,53),(0x695552ad47ecad,55,56)]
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
theorem conclusion : AffineWireTree.Solves t8747 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8747

namespace W113Vega13.C00.N8748
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8748
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8748.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1a4bdc9c414f2e8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x30eb8c7a26a55c,0x100100211100,[.raw 2 0x37dfd5f 26 0x12b025a382831022801270a202e19141614150a140a0d01a515]⟩,⟨2,0x16fefbea6460cd8,0x110101001112,[.raw 2 0x35ddf57 21 0xf3805350531052f0621021f02110a0c1411012d02]⟩,⟨2,0x21a3d1f0903378,0x1210110100,[.raw 2 0x3f775df 29 0x538053605330532052f052b02210418020e020d0a150138020c020306]⟩,⟨2,0xd9c71ca8b7b1a8,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0xdc2db14b9f4640,0x1001010110002,[.raw 2 0x1f775ff 21 0x12d020f3805350531052f0621021f02110a0c1411]⟩,⟨2,0x89e040ebf4f59c,0x110101012001,[.raw 2 0x35dddfd 8 0x13402012f020c04]⟩,⟨2,0x21d2a115e0bf3c,0x110101011002,[.raw 2 0x35ddd7f 8 0x134020137020204]⟩,⟨2,0x1445aeeb2b4cbb6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2018ccdcddb530,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013402]⟩,⟨2,0xa173c83ef4940,0x1001210100110,[.raw 2 0x1f777d7 25 0xa38053705360533052f052b0618040e0a0c14010f15013402]⟩,⟨2,0x6988dd414c3f54,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f020c040138020404]⟩,⟨2,0x4010920ed3f608,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x505081293f1b78,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x3388d837327cb2,0x1011011200011,[.raw 2 0x1d75ff5 26 0x5a382831022801270a202e19141614150a140a0d01a515012b02]⟩,⟨2,0x5a08157288810c,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x3b4eac0291d59c,0x1011010200011,[.raw 2 0x1d77ff5 10 0x137020a04012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8748.length) := [(0x511ee2a37872268,3,13),(0x8b623e8c2cedc30,3,14),(0x29d4754fd487d88,3,15),(0x62f11c2026e9118,3,33),(0x8708a15a9bbcfd0,6,29),(0x130d73497694ed66,6,56),(0x4c60ea80eca22b0,12,14),(0x9b5b6d5b822e80,12,15),(0x8a51e582113a1d8,12,26),(0x5b348021bd5ac0,12,33),(0x7370974ff77144,12,38),(0xb99853d08af950,13,13),(0x830d5980c45260,13,14),(0x39ea482367e730,13,24),(0xf9c1fc24447758,13,29),(0x1b6854e478c83a4,13,49),(0x59f3f8f45739cdc,13,55),(0x3086cfb7a906c06,13,56),(0xfb33c443720bf0,14,14),(0x1ea278ccaa22f00,14,24),(0xe5fa5f7d8d35e8,14,31),(0x95d20c95310c4,14,39),(0x69d16d9b0d67128,14,56),(0x1922f01204b0328,15,49),(0xb11971c4dfb14,16,43),(0x9c486de92cc16c,21,47),(0x4f0c6f19fddfd40,22,36),(0x1b1f56603f954ae,22,47),(0x6903679ef1db8c,24,39),(0x2b2e567d317190,24,40),(0x1dc6c061cd2c000,24,52),(0x341f616dc1ff9d6,24,56),(0x68c795bd26853a,25,46),(0x27a50dca299a088,25,49),(0x342981b68a79264,25,50),(0x38707baee54e878,25,54),(0x21eda2a16d53730,26,35),(0x67e3055856031c,27,47),(0x1abb44a68c3208,29,36),(0x32f2720734e538,30,47),(0x40c10eca940d740,31,49),(0x4185446d7744bc,31,52),(0x173dbd942b736b4,31,56),(0x438450ad4dde7e8,32,35),(0x18bbd2f899c403e,32,46),(0x75f6a1696a6270,32,48),(0xd2c60743e56594,32,54),(0x20334ca0769bf8,32,55),(0x3f79c089fefbf5c,32,56),(0x5b87eb159663bf8,33,36),(0x128f3b94dab288,33,39),(0x7be2d8ac62bd88,33,47),(0x2a778793c62dfd6,33,56),(0x13a1351c4512f0c,35,51),(0x1ab5e3ca45b07c,36,42),(0xc76446968292b4,36,46),(0x1d4971726d9f99,38,47),(0x4ca271f76b10e,39,47),(0x248560bedb448,40,51),(0x1f5837f71d47e0,40,52),(0xe280c1813ef84,42,47),(0x48a2c7f5f9938fd,43,43),(0x395bda7722aa1,43,48),(0x1a1660a5293711d,46,51),(0x244cf8f0e077bab,49,49),(0x43b27a540eed981,49,50),(0xdca02c8b29249b,49,51),(0x699d7bb89f3658,50,52),(0x216a15d02f3e8a,51,51),(0xe9f9aea8c33148,51,52),(0x49bcdcf6339dbe,51,53),(0x142348c61a93a5c,51,55),(0x4c4335c1d166a37,51,56),(0x45a74bec061a7f4,52,52)]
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
theorem conclusion : AffineWireTree.Solves t8748 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8748

namespace W113Vega13.C00.N8750
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8750
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8750.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x905d123932e5f9f0,0x110101021110,[.raw 2 0x35ddf57 23 0x5360f350531052f0621021802110a0c0a061413012d02]⟩,⟨2,0xf9cd7a479655284e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x9e00ea444b8ea9ae,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013002]⟩,⟨2,0x70ea057c26dda29a,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013602]⟩,⟨2,0x7765aa6a146c4b6a,0x1001010120001,[.raw 2 0x1f777fd 23 0x12d0205360f350531052f0621021802110a0c0a061413]⟩,⟨2,0x256a7b566e3d1628,0x110101021101,[.raw 2 0x35ddf5d 14 0x1340202040135012f012d020c08]⟩,⟨2,0x251b319b086a4036,0x1010101120,[.raw 2 0x3f7775f 10 0x12f020135020c020006]⟩,⟨2,0xa57b2982ba4990e4,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f020c040135020004]⟩,⟨2,0xa003fbd507a59ac,0x110101021001,[.raw 2 0x35ddf7d 14 0x134020135012f012d020c02020a]⟩,⟨2,0x332aec9e402dd1f0,0x110101010021,[.raw 2 0x35dddfd 10 0x135020004012f020c04]⟩,⟨2,0x265c30440fd4da4,0x110101012001,[.raw 2 0x35dddfd 8 0x13402012f020c04]⟩,⟨2,0x38b2a309c9395ec,0x110101201110,[.raw 2 0x35ddf57 27 0xa3505300a2f0f2e0a230221041f02150213140c0a061417012d02]⟩,⟨2,0xb093dfc5772f592,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12d020a3505300a2f0f2e0a230221041f02150213140c0a061417]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8750.length) := [(0x64ffaf579d67df0a,2,39),(0x12d9ed3d039c4e834,2,46),(0x3174daad3ebcb3b4,12,15),(0x7a295ab4c0acc04c,12,16),(0x186bad69d6d70a2a0,12,17),(0x159fb98d6ce263ad8,12,26),(0xe481ccfdd2c05e28,12,31),(0x37e08e7adac38f4ac,12,33),(0x987fe19fdd16b9d6,12,38),(0x93868633435b863b8,12,54),(0x411e4da41c9eb5c,14,14),(0xc70cd2403d5f6fd0,14,22),(0xc40e5f8754a94404,14,29),(0x53cae391c3c67490,14,31),(0x2f00e0a6998342a8,14,33),(0xcc51a69e83879330,14,36),(0x46340cf2fb48818e,14,48),(0x11e6a2e15a76a8fd2,14,52),(0x1faf67ac9bebbaf8,18,24),(0x9d0cf329e710a28,18,50),(0xe2fa8af38e94bed0,18,53),(0xa2ca718e6da052be,19,43),(0xb9f6488ee42f187e,21,53),(0xd6d2301dd51b4636,22,43),(0x4e17b3d6c7b95372,22,53),(0x21ea0682bed5348ea,22,54),(0x13a4d88758edd99aa,23,50),(0xf351f635e8748768,24,25),(0x1e340d0a476e2bed4,24,35),(0x42a561a0f2647fe04,24,36),(0xd49631dd4fdc888,24,40),(0xf15f2bcf05fefce4,24,44),(0xf0ff2545feed9fc2,24,46),(0xc94fef0d132dc1f6,24,52),(0xa82592255e073922,24,54),(0x6aa908e06149328,25,43),(0x12d139ac81d5f9b2,26,43),(0x1c6f59d0644aae84e,26,46),(0x10ed625bd77de0cde,26,47),(0x5934a82f17bde120,26,54),(0x25967eae48a248ac,29,35),(0x12f7b8a4a663a026,29,38),(0x4762d2002412ce,29,39),(0x28d65dfcfc2a98a0,29,50),(0x488bf2a17fb8c044,29,51),(0x139615e23d2a337ee,29,53),(0x155104624878fbecc,31,51),(0x14f54e3c0e2c9814c,32,36),(0x166bf5ac35411203a,32,46),(0x27538836a842f7c8c,32,47),(0x5f581e4a82ffda0,33,35),(0x3ecc58400bf382a44,33,36),(0x153651a72fb6e0a54,33,46),(0x32afcbd8f34a2d9aa,33,53),(0x63d775e472e0d438,33,54),(0x71a917c184e154682,36,49),(0x2e0506b8b8506a220,36,50),(0x15d688d15b5a2206e,36,54),(0x3211e2380e61b865,38,48),(0x10e440c10ec1b1e6,39,49),(0x1054ad963aad0029,39,51),(0x80fb29e165b67ff,40,50),(0x192572c986018140,42,53),(0x34e60477ba826deb0,43,46),(0x87b43bde7aaf22d,43,48),(0x9dfc8105837a2093,45,52),(0x2f68c9325efdfc63a,45,54),(0x38d48be0c270aa341,46,49),(0x3f02b6d510d9d1a8,46,51),(0x1080b59322b0a90b3,47,49),(0x15052816e8aaf255d,47,53),(0x5cadd61fc9aca1ea7,48,49),(0x1d3aa791a7189cdce,48,50),(0x9ad7d95e3fd57098,48,51),(0x338a8812ccd50280,50,50),(0x87a6c9be437ae528,50,52),(0x82135c6682b360ac,51,51),(0x37ae03a3938b3bc5d,52,52),(0x24e32aa353489f3e6,54,54)]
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
theorem conclusion : AffineWireTree.Solves t8750 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8750

namespace W113Vega13.C00.N8752
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8752.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1481873356dfd6,0x110121001110,[.raw 2 0x35ddf57 14 0x137012f012c0224020c0a012d02]⟩,⟨2,0x9d26377922a74,0x110101021110,[.raw 2 0x35ddf57 19 0x1e371e35052f01270c210a1a0a0c3c0f012d02]⟩,⟨2,0x1871b96a102d3c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x6d518fe8d7fae,0x1020110001,[.raw 2 0x3f7f5fd 14 0x132020137012f012c0224040c0a]⟩,⟨2,0x2dd6fcb9453e4,0x1001010120001,[.raw 2 0x1f777fd 19 0x12d021e371e35052f01270c210a1a0a0c3c0f]⟩,⟨2,0x90a45247e916a,0x120111100,[.raw 2 0x3fdf55f 14 0x137012f012d022408012c020c04]⟩,⟨2,0x527ada0c80c20,0x1000120111100,[.raw 2 0x1fdf55f 14 0x137012f012d0224020c0a012c02]⟩,⟨2,0x10ce800406192,0x1010121100,[.raw 2 0x3f7775f 14 0x137012f012d060135020c020006]⟩,⟨2,0x702ca35c08268,0x110101010021,[.raw 2 0x35dddfd 10 0x135020004012f020c04]⟩,⟨2,0x29fc7351b7e22,0x110101012001,[.raw 2 0x35dddfd 8 0x13402012f020c04]⟩,⟨2,0x33e4319bfcde0,0x110101210001,[.raw 2 0x35dddfd 25 0x53528341e330a2d2823022102200c13040e2d13012f020c04]⟩,⟨2,0x481bf73ea98f6,0x2010101110,[.raw 2 0x3ff7757 21 0x12f0205360a34052e052d041d0218040e140c0f11]⟩,⟨2,0x5c13af397473e,0x1001010201110,[.raw 2 0x1f77f57 25 0x12f020c04053528341e330a2d2823022102200c13040e2d13]⟩,⟨2,0x7eb563c5584a0,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013402]⟩,⟨2,0x12ac90ea2a422,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f020c040135020004]⟩,⟨2,0x38997d48494c0,0x1010210001,[.raw 2 0x3f77dfd 27 0x132020a3505300a2f0f2e0a230221041f021502133c0c0a061417]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8752.length) := [(0x42f6e5d2fc5228,3,14),(0x3258b1ed0cafec,3,24),(0xd5ba6606f840c,3,38),(0x253bf956c5b5c4,12,17),(0x764d20698f104,12,26),(0x85ef62f496b04,12,38),(0x1f60145599020,14,18),(0x6140c9c989a88,14,22),(0xb1e70538d5668,14,29),(0x48a24555b32a0,14,31),(0x15708cfdec70ec,14,36),(0x3db57cb2758d2,14,39),(0x31e1fa468ccb44,14,44),(0x2bf7a5c26beab4,17,36),(0x114171d3b384a8,17,46),(0x1544a69f1e34a4,17,53),(0x7060317936fc,18,24),(0x7fd5461fd010a,18,43),(0x3d8c9f36ef35e0,18,55),(0x16a24203df1030,19,43),(0xce0e511bcaf64,19,55),(0x170db88bf7e3ac,21,36),(0x10e09e53c17144,21,46),(0x32d138549e8aa,21,54),(0x1f0b2f4f75378c,22,43),(0x13de1bb87e3df6,22,46),(0xc08e3b1faf24a,23,54),(0x102e8a65cea3e6,24,45),(0x3ce4dc3e9dc722,24,46),(0x186cf5eabf698,24,48),(0x118f07baf0976,25,43),(0xdbc66d53b3412,25,53),(0x2c397982b9fc6,25,54),(0x20987dbf4e322,25,55),(0x870632a6f42a2,26,46),(0x34b7fa17be352c,27,36),(0x18a934aed5cd6,29,39),(0x10c764473dd9b0,29,54),(0x1ce49a541b974e,29,55),(0xb2cebf5afb680,30,47),(0x9aacd37638234,30,54),(0x4090c20099d278,31,36),(0x34267cb8cb2732,31,46),(0x3404197725be80,32,36),(0x373129e08c0c5e,32,46),(0x18fb239f212eac,32,53),(0xef897c26f859a,32,54),(0xdeee4175b299c,33,36),(0x1dfa5f3499dff8,33,46),(0x9200c432d5f28,33,53),(0xbee8b8a746a66,36,38),(0x1332dd1f43aee68,36,55),(0x4303cbf4dbd28,38,46),(0x4e10c89591423,38,47),(0x2265e9c35693b,39,47),(0xb9116583f4a5,39,52),(0x496a3184a74d8,39,54),(0x5b5732c74fb7a,40,52),(0x21c10c34744b2,41,47),(0x16ac62ef110dc,41,54),(0x229ff687f2f,42,46),(0x48af6030882bff,43,47),(0x187055b8d98744,43,53),(0xae3a04d7c4394c,44,55),(0x14d2e5ad1d37a9,45,45),(0x5141745dbcbb6e,45,48),(0x5f6448602cdea6,45,52),(0x2234f16ab6087,47,47),(0x3b8e0c2d63685e,48,50),(0x2c93db3d5a1c38,48,51),(0x3fc2a9870261f0,50,50),(0x10cfe47fedfcd,51,51),(0x33b3b28e62705,51,52),(0x16d01ea7f16de4,53,53),(0x2a06f325d2d8bf,53,54)]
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
theorem conclusion : AffineWireTree.Solves t8752 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8752

namespace W113Vega13.C00.N8753
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8753
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8753.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x860021a95553858,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x28aca21237df3c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1797de568d5642,0x100100211100,[.raw 2 0x37dfd5f 24 0x12b0264374b3564341931022803271e1914163c1501e113]⟩,⟨2,0x2ec074ad0f3370,0x110101020110,[.raw 2 0x35ddfd7 10 0x135020204012d020304]⟩,⟨2,0x202c25790fc9e74,0x110101011002,[.raw 2 0x35ddd7f 8 0x134020137020204]⟩,⟨2,0x6eccd980792daa,0x110101012001,[.raw 2 0x35dddfd 8 0x13402012f020c04]⟩,⟨2,0x3958cd600514b80,0x1001010120001,[.raw 2 0x1f777fd 21 0x12d020a35052f042102200218020e0a0c0a030f11]⟩,⟨2,0xf637d7ce0b3432,0x1001010121001,[.raw 2 0x1f7777d 10 0x12d0203040135020204]⟩,⟨2,0xcf7602c57bbac,0x1010120110,[.raw 2 0x3f777d7 14 0x135012f012d0202080134020c04]⟩,⟨2,0x17c4059a1014d08,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12d020a370f360535052f232e02270a2428231621041f08193c17]⟩,⟨2,0x15055ea1fdb9e20,0x1001010101120,[.raw 2 0x1f7775f 23 0x12f020c040a370f350a340533052d06210213020e1911]⟩,⟨2,0xaeb1a44a38ee70,0x2010101110,[.raw 2 0x3ff7757 21 0x12f0205360a34052e052d041d0218040e140c0f11]⟩,⟨2,0x1d5f4bedb87923e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x144449755d7bc90,0x110101010021,[.raw 2 0x35dddfd 23 0xa370f350a340533052d06210213020e1911012f020c04]⟩,⟨2,0x5695fdd383b4be,0x112101010001,[.raw 2 0x35dddfd 21 0x5360a340532052e041d0218040e0f0f012f020c04]⟩,⟨2,0x820e742b33dd0,0x1011010200011,[.raw 2 0x1d77ff5 23 0xf370536053505340533052e0616040d1411012b020604]⟩,⟨2,0xa984fdc95382de,0x1011011200011,[.raw 2 0x1d75ff5 24 0x64374b3564341931022803271e1914163c1501e113012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8753.length) := [(0x10cf1ccf48cffe04,3,13),(0x7c7e60424993300,6,29),(0x1df1f88eb7884aa2,6,46),(0x317f0d218605342,6,55),(0xbb36cd6e4eb427c,12,13),(0x12184ec6ba564970,12,33),(0x84767fca1b6490,12,38),(0x1dfad68ebe1ebe0,12,39),(0x593c5c207265c6e,13,52),(0x2d2e84ffc9900a2,13,55),(0x252871eb3c0a76c,14,14),(0x895e2e041054b8,14,24),(0x53eb91c8286a768,14,29),(0x29d550ccc647a08,14,31),(0x347b15a9d462514,14,36),(0x54ab0959821b6b8,14,54),(0x83ba9afaa837eac,14,55),(0x636976057dbf228,15,36),(0x45b627e3185160c,15,52),(0x45e782aa4fe159c,18,24),(0x5cd26741588c98,18,53),(0x17a4d0379171ade,19,47),(0x1a607597fc2469c,22,36),(0x81146d03ccfa92e,22,47),(0x98c980da04e59b8,24,35),(0x80e3f7024fb8a0,24,39),(0x683d53f97f8e20,24,40),(0x3b6227cf96cd188,24,44),(0x5c1cab62f99b1d8,24,46),(0x2a0fce952a387d0,24,53),(0x72a36c5900843ec,24,54),(0x264e5b5b84a0de08,24,55),(0x5bb599bdb52fbf2,25,54),(0x8a32386effecc12,25,55),(0x5aede149f2c9700,26,43),(0x6d5376fc5c663c4,26,52),(0x23da2dd76bb036,28,47),(0x1bcf89f5dcb0008,29,31),(0x5b2ae74095da3de,29,52),(0xa66e0f04c3a0ac8,29,53),(0x6219fe783b6936,31,46),(0x2fdf4fabb68751c,31,49),(0xeaa037f2c78e314,32,36),(0x86eff10573b297c,32,46),(0x1213cfffe8274dc6,32,47),(0x18c0e32a138da0a,32,48),(0xeb6f6ede4c89158,32,54),(0x75387fe0335226,32,55),(0x17dec182b3752914,33,36),(0x4671fdfcd47ada,33,39),(0x398a1dad0aa7a56,33,43),(0xc50af600146a04c,33,48),(0x465669b5f10712c,33,54),(0x132418c2028e32d0,35,47),(0xace20ababca97c0,36,46),(0x22501c487101656a,36,49),(0x11bf2f2aa717cff6,36,50),(0x476b640d576948,39,49),(0x70e02d1e9d0cb9,40,52),(0x59e42faa429871,41,52),(0x7503dc6ff2909a4,43,43),(0x4206617e018b0,43,46),(0x15a18cfab7ae5cf4,43,53),(0x22b0f892ee8f465,46,47),(0xd79df5f6b15b266,46,53),(0x16b873a85d1cbe,47,54),(0x1b4ac6b5d09af800,48,53),(0xa36a709f695193c,50,52),(0x4ec4e0fc3fa56d3,50,54),(0x1d3bc8e45588b48,51,51),(0x1790eb6d7dce0f8,51,54),(0x63a39317e476179,53,53),(0x3048030a0aa3da5b,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2be26d42ee62730,![0,1,-1,0,1,-4,1,4,2,2,0,-1,0])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 83
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8753 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8753

namespace W113Vega13.C00.N8759
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8759
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8759.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x7eeeee10de165ff62a028,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4e901307f76e5ad297ce8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404012c02]⟩,⟨2,0x6761006832ab9fb67541c,0x2100111000,[.raw 2 0x3fdf57f 22 0x13902022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x1e52ab404d35a19c3913a,0x1200111000,[.raw 2 0x3f7f57f 29 0x139020535012a64240821021f021a021804170410020f160e060d4619]⟩,⟨2,0x1f17be5c9c6613c64d8e,0x1001200111000,[.raw 2 0x1f7f57f 29 0x139020c041e331e2b012a3c240a21181f021d0a1b0c190e0e0a0d7317]⟩,⟨2,0x41e680390985a256697a8,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x23cc161a8ea8ee98aa9a4,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1340205390536052e012814241e230821021d02150a001e15]⟩,⟨2,0x18282450cbd7b87396058,0x1100211000,[.raw 2 0x3f5fd7f 33 0x1390232373235072a042804e22407c0236421141f50193c10280f01c00e04dd19]⟩,⟨2,0x200877f7f63b313f1586c,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0xf503af7877c7bb558bee,0x110101211001,[.raw 2 0x35ddd7d 25 0x5390536052e012814241e230821021d02150a001e15013402]⟩,⟨2,0x6721ff0de685a30a4a88,0x110211000111,[.raw 2 0x35f5fd5 29 0x1e331e2b012a3c240a21181f021d0a1b0c190e0e0a0d73170139020c04]⟩,⟨2,0x1744374c9c535377ccf8,0x112011000111,[.raw 2 0x35f5fd5 23 0x532052f0a2c02210420041b021a080e1e110139020c04]⟩,⟨2,0x24a68c1aca8815f0cfa56,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x105167eb21b276428cea6,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x2eecf4d8a11065afe1aa,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xb984a01663c8d29c62d0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8759.length) := [(0x2e227e893c31837dc1b12,3,38),(0x3f5e8cf4df3f2a1e989a,3,40),(0xb43117d3d01712885bec,3,41),(0x10f990effda31b296e5fbc,12,15),(0x2127c0c0cfc54b35ae7ec,12,38),(0x388e95f29517da524706c,13,13),(0x28443922b652d7b018b60,13,14),(0x165ae6b45d9b9096c3e4,13,39),(0x243c86153a754641c1eb6,13,44),(0x678f066dc3c058a91b670,14,14),(0x534129ea77ee4b17a2334,14,35),(0xcd83a0efb6fa26932c54,15,22),(0x96674a40c2db28016b440,15,36),(0x575bb45cb4f9d03d1e516,15,46),(0xc1157f1c4e2d5790b81c,16,16),(0x6f76a806691f3f014b46c,16,33),(0x30ce0ca86a9876f5b46e0,18,33),(0x694f88fd8456919586a6,18,43),(0x7184841bfa9eff7c2c12c,18,50),(0x5ee72de48c2b5f1d71c28,18,56),(0x220e069f2f57fadb04c80,19,33),(0x3e515a2b2fce02597f850,19,43),(0x25d911865a29f48712ae8,19,53),(0x2724d6d31107ea15ffd8,19,56),(0x4d0fd6cf7f93fa5854a10,20,57),(0x45f5a2abcec10a8e119ba,21,53),(0x208cefd85760a9924a81c,22,26),(0x67473c9714d3b6154d414,22,33),(0x44e652bb08136b72d7ef6,22,43),(0x53a4cf5f57d96371ad0b6,22,45),(0x23af528cceb6fa849e6b8,22,50),(0x9e07778ef7e066d6a2fd2,22,56),(0xc00c148b4e4a4bc3afe88,23,36),(0x282166de9c203aa5e3c94,23,50),(0x6a52d9d501edecf1e1c,24,25),(0x1292ff8da006b115db492c,24,35),(0x14187674089139199aea7c,24,36),(0x6d2c67f4f42b105f538e2,24,54),(0x827f5910e63c70354a77a,24,57),(0x519458929b2946b8d3c4,25,25),(0x58f8da16fc66a4cc9e1f8,25,47),(0xbc7397abaa2dffbb2bc76,25,53),(0xbb0432d21d69754d6366,25,57),(0x270e3b4e3001a065c9976c,26,36),(0x8f54ac6d451af46a41c28,26,57),(0x94d51c51ddc05d26a7810,27,35),(0x9e87c87f6f9e06dddc54,28,33),(0xc55abfac540a9f39064,28,51),(0x4039224ae92e2c0dfdda4,29,51),(0x35fcce818f3cb0d7bf8a2,29,53),(0x173e078c79ad31550a5dc,30,33),(0x992edf8092d35e2c31632,31,51),(0xbd3b5745f27c7fd5accba,32,46),(0x6359c3e702b7d96fdb39c,33,36),(0x11404e72b4e75651911a,33,41),(0x45c5949a611a3e4b3be,33,42),(0xba57e2666785fd75f58c8,33,48),(0xbd7c4a22f64590d8ce634,33,54),(0xf76bce1569c2f5a77466,35,39),(0x2325a081d8adc9012ba3c,36,38),(0x722e31aee7a27b7d2acc,36,41),(0x11fa9476450855af7586e,38,46),(0x161e4a5256d8c4e99520,38,54),(0x163703070f336385a979f,38,57),(0x5fdfa3e8532894bfd8e5,39,47),(0xe96bdb7a0dcdba4af0f1,39,52),(0x7dd464dcc9d59c83e0d,39,53),(0x14f0e6231b0cf59c0a820,41,53),(0x1a9299ce0ab6d462df31a,41,57),(0x38171f2e8f320e3cb25e,42,43),(0xaa177a60ae9ca139d459,42,51),(0x8a46f44e66b8e76c03877,45,45),(0x2342ce35bd16def619eac,50,55),(0x10d7137d0e629e7c7ef3bb,52,52),(0x380428c156513b5368068,53,53),(0x506185d4357a597142e47,55,55)]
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
theorem conclusion : AffineWireTree.Solves t8759 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8759

namespace W113Vega13.C00.N8761
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8761
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8761.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1c662518272fd61e7156,0x1001020101100,[.raw 2 0x1f7f75f 27 0x13a020f360f330f32282408210a1f081d061904180610120d3717]⟩,⟨2,0x34efc7e1273bc87b5716,0x1000210101100,[.raw 2 0x1ff775f 24 0x13a022404012a01290128012701261421461d141a01af11]⟩,⟨2,0x21aa22df1d7401560d0a,0x1000120101100,[.raw 2 0x1fdf75f 28 0x13a0224043c32232f0f2c012618210e1e0a1d041c041b380d019b15]⟩,⟨2,0x32fcc1cdfdb24a1fcaac,0x1001010101200,[.raw 2 0x1f7777f 27 0x13a020539053505340a33052d052b0a21041d0213020e020d1917]⟩,⟨2,0x9c34c5b4afaec858fd0,0x1002010101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x2890970660f3d8640c52,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x22ee80931da71c7aa07a,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x2b5068ef1815b139846c,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13a022404322c012902842328203e1d141a141614130a0d01cd13]⟩,⟨2,0xe521d32573f1c1aa0c4,0x110101201100,[.raw 2 0x35ddf5f 12 0x135012e012c06012d020104]⟩,⟨2,0x3161a6d458a995d72a62,0x112101010011,[.raw 2 0x35dddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x919cdac58e0f9fdea92,0x100101211001,[.raw 2 0x37ddd7d 10 0x1360200040134020a04]⟩,⟨2,0x6e016da86741fa4e7a4,0x1010210001,[.raw 2 0x3f77dfd 12 0x1320201390130012e020108]⟩,⟨2,0x110f8dc2d11624a37538,0x11010200111,[.raw 2 0x3d77fd5 33 0x193428333c32192f012a1e2314210420141d1e16041504100a0e7d1b0136020c04]⟩,⟨2,0x2b27df2fd7978d4755a,0x1001010200101,[.raw 2 0x1f77fdd 10 0x137020136020a020106]⟩,⟨2,0x49484ae9318c245fcf6,0x1001010200111,[.raw 2 0x1f77fd5 10 0x1340200040136020a04]⟩,⟨2,0xd5ac949c2b6d5a49e0c,0x1001010210001,[.raw 2 0x1f77dfd 12 0x12d020135012e012c020108]⟩,⟨2,0x253f680871ae6fc504e,0x100101211000,[.raw 2 0x37ddd7f 31 0x1360214390a3705351e340f33052e142d0421121d1c1608150413080f5f1b]⟩,⟨2,0x16517371d92bc1264810,0x110200101100,[.raw 2 0x35ff75f 17 0x12e020f3a14240221041d0219020d050d]⟩,⟨2,0x120cd95fdefb78cad0a,0x1001211010011,[.raw 2 0x1f75df5 17 0xf3a14240221041d0219020d050d012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8761.length) := [(0x182e0ec5a50aa8b0bc2,3,38),(0x1dcc6e66317900ee999a,12,38),(0xae5a01fe0dd3f99310,13,13),(0x40b02d06b2e36f7730d8,13,14),(0x5cc9bf53b37de4adeaa,13,40),(0x2d0aa5782016a719b508,13,57),(0x5c675afbe2a3c80d87c,15,22),(0x5dc458992b1c1034038,15,31),(0xbfbc62b389e52a1145a,15,57),(0x495455f10f581425430,16,22),(0x6a2e7cb37d2acfb23384,16,33),(0x7a9666253f3e58de554,18,26),(0x218e36369f614b6cb584,18,33),(0x1da80f675fea48a38738,18,43),(0x176912b01bb74ef897d8,19,25),(0x10aa8e865cfb7f2c8808,19,54),(0x5fae52858991809a55c,20,21),(0x8de0f7a46c06cea42d0,20,22),(0xcc6684fe019ebc00b96,20,51),(0x218c359ddccbdc1003aa,21,51),(0x644807330e4bf09c302,21,53),(0x512ca7e9212b33a9f04,22,22),(0x9924003ce80affa8b78,22,24),(0x18196d289ed77a997cf0,22,31),(0x17591a4bffba43633cf0,23,25),(0x420f45702870970e504c,23,50),(0x206e830ce3f5fdee163c,24,25),(0x69d562044e8f698ad260,24,35),(0x515bed11c8fe137ba1fc,24,46),(0x4544b570809a920ad892,24,54),(0x1814a14b5b20ba738468,25,25),(0x14ae4c41ceb74dce93c4,25,26),(0x23feffdf2e641ce71c3c,25,33),(0xbc3a1d10d5087a78a6,25,39),(0x31d1ad72003b54c27c04,25,53),(0x15e02e2168cf7eb6ebfc,26,26),(0x16cc0f42d4a8151162c0,26,31),(0x16299834e8aaf35812b6,26,55),(0x286c580fec367629263e,26,57),(0x3d52877fc092cbe4c9be,27,54),(0x651473b1049ea31ca608,29,29),(0xe9d192763be661f8c94,29,32),(0x1c26772b1cc8686ae4,29,39),(0x20e7f03c8c5297dbc2e,29,40),(0xffdcf7bc8338bca5b8,29,41),(0x33abab9aa7f9fd48fa,29,42),(0x1050d9c83a404023c46e,29,46),(0x5d7c5b97f746e5567c6e,29,51),(0x2f84b3651c467bcce84,30,33),(0x1988b4df352565e3da28,31,32),(0x4ed5adc0088a82ce5be2,31,57),(0x5e02e9fc9a9a0576d604,32,33),(0x7ec274ccc49d31c8152,33,40),(0x4ff18bf8b07db57946a,33,42),(0x2f50535666e9cefe2160,33,54),(0x2a8c5dab41f1396f41b4,33,57),(0x2a76d7f49e6845c711c2,36,38),(0x4f7ec6d575fa3b78e9f,38,46),(0xf82c0228e0be35b17be,38,54),(0x17ea8b44c0f0ff379e92,38,58),(0x63689e9d47cc47dee00,39,44),(0x1d26893a9ac93e657d5,39,47),(0x624e7cded5abd7bb2c8,39,48),(0x741708667df7b1f5dc2,39,52),(0x549c3c86f82f86cec9,40,45),(0x4a45b1d4714bf40e60b,40,58),(0x169d1b6a85d3a4ed9400,41,46),(0x99b45e9164f3b2c37fa,41,54),(0x150cb21f2db01d0d2968,41,58),(0x37c367e3634c8093875,42,48),(0x6433eae6695799e7f77,42,51),(0x2513f09e79e7796ae76,42,53)]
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
theorem conclusion : AffineWireTree.Solves t8761 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8761

namespace W113Vega13.C00.N8762
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8762
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8762.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1e8fb83d7e412f7ec,0x1001010121100,[.raw 2 0x1f7775f 6 0x13802013a02]⟩,⟨2,0x3c18b413ecfdfd640,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404012c02]⟩,⟨2,0x16cb99860f1b46ab4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x386bede89b9a7dee2,0x1001010100120,[.raw 2 0x1f777df 8 0x13402013a020304]⟩,⟨2,0x40053cea0ccefc70,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020c04013a02]⟩,⟨2,0x70cd75073f103c92,0x1001101211000,[.raw 2 0x1f5dd7f 17 0x13002013a02390132012f012e0222020d]⟩,⟨2,0x22a0b469a9b550016,0x110101010021,[.raw 2 0x35dddfd 8 0x13a02012f020c04]⟩,⟨2,0xd40419758dda71d4,0x110101211001,[.raw 2 0x35ddd7d 27 0xf3a0f36053505320a2e01280a230621041602150a002317013402]⟩,⟨2,0x1552effb974d13d0a,0x110101201110,[.raw 2 0x35ddf57 12 0x135012e012c020108012d02]⟩,⟨2,0x13bcadaa894fe4632,0x100101211000,[.raw 2 0x37ddd7f 19 0x13602053a05370534021d04160215020f0f0f]⟩,⟨2,0xce5efc2931b3e48,0x110010200111,[.raw 2 0x35f7fd5 17 0x13a02390132012f012e0222020d013002]⟩,⟨2,0x1026d4befbc6fab16,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8762.length) := [(0xad7196efe6bf979f4,3,13),(0x4c7fca393581e63d0,3,14),(0x986b9edf04f669dc,3,15),(0xc623625bbd17ec4b0,3,26),(0x1a09e165a48fdfc36,3,38),(0x65e35554781a4a8a0,12,13),(0x30612c35fb16c24c0,12,17),(0x1004095f1f2eb5993c,12,26),(0x354d8afbfff0c2f98,12,29),(0xf1e23e8656fb6e12c,12,33),(0x13fd692564c809bda,12,38),(0xb2f7b3c95f8afdd8,13,18),(0x2eb19dea20b93394,13,29),(0x39338bfe85880632e,13,48),(0x2155603968f61354,14,39),(0x6c9d34c6e67f90c0c,14,44),(0x1e4238e5501f15444,14,54),(0x1c218e517265c5b8a,15,46),(0x4a638b73eb2678fa,16,47),(0x884bb384db971836,16,52),(0x89e7db5fdbcb5acb8,17,54),(0xc49471cb9b49200a,18,49),(0x3d6d517abfd6d766,18,50),(0xe0807d68916d59c4,18,56),(0x175471036d48ebd8a,21,46),(0x2ab41335eb5477b0c,22,43),(0xfc4e34777cd24d58,22,49),(0xc55ea75c642798ae,22,55),(0x31da57ddd14fda34c,22,56),(0xdad91b9aba224f50,23,50),(0x157fcc8f104e5a2608,24,36),(0x9a60ffae3201d40c6,24,45),(0xb76c354058b2b0fa,24,50),(0x28a4dab7a40171aac,24,54),(0x139c4364d4e02e04c,25,52),(0x227af2310c90bc842,25,53),(0xacd185fbc3bd148f8,26,36),(0x4e9763fd690722ea4,26,46),(0x837003881480e060,26,54),(0xbf3a2c71922aa07e,27,46),(0x10931604774e567b0,29,36),(0x7d4809f174f5dbd28,29,48),(0x41c2e44a66befd838,29,51),(0x4b10ae235e056f208,29,54),(0x1ca148439fd9ba62c,31,46),(0x8ae26dec62b5a8fe,31,47),(0x1ef8f69b2b024931e,31,49),(0x1ddfb76ab8f4679ae,31,57),(0x163c1787294add6274,32,36),(0x2656e51bc6ccb6d1c,32,46),(0x1947b12c8be475f5e,32,48),(0xaba2d856e0bfe6be,32,54),(0x10c60b8eac844948a4,33,36),(0x1f49b36c28065b73c,33,46),(0x3a716c8bf42f0a506,33,54),(0x182a531088ed200956,35,55),(0x150cf2c6846fa33b0,36,38),(0x8230b6fe24263685,38,54),(0x92aba6cc005de208,39,49),(0x63c7e77966c51121,39,51),(0xaae278b040fda5b,39,52),(0x5370bff60e02bab,42,46),(0x3dc178f7d9b7024,42,51),(0x17717adb18d55302b,43,45),(0x2dc8c2b625d3caf09,45,45),(0x25af02977f40c9d78,46,51),(0x297a47bbd64f4fc55,47,47),(0x55bf6f05c3fe997c2,47,49),(0x1f383266efae1c578,47,51),(0x90958b56955f7b023,47,54),(0xcac44d26dcca42aef,48,51),(0x5bff618c657d8774f,49,55),(0x397e0f4edb7d92f36,50,50),(0x9f94d4c595dd54a3c,51,55),(0xb8b83be9985272084,52,52),(0x90467184518373572,52,53),(0x4d5f01b89afe4276b,52,54),(0x95a146b472663e51b,53,55),(0x9501556d9adaf01d,55,55),(0x5bc38f0e06d845367,55,57)]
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
theorem conclusion : AffineWireTree.Solves t8762 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8762

namespace W113Vega13.C00.N8763
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8763
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8763.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xca629a73f8d3cdb858b4,0x1001210101100,[.raw 2 0x1f7775f 25 0xf38053705360531052f0818020e0a0c0a030f130138020404]⟩,⟨2,0x38c35ae2a9fe965e63494,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x65b0572e436f8758c142,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1ba3c7a844fbe27268f0a,0x1001210110100,[.raw 2 0x1f775df 31 0xf350f341e330f2d0f2b0a240221081d1a1806130a0e080d46190138020304]⟩,⟨2,0x1935c1f03c22da25deb0c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x6108981d22cf3b56e2a2,0x1001010110002,[.raw 2 0x1f775ff 25 0x12d022d381e370535052f052e01271a210218040e50034b15]⟩,⟨2,0x2a08869ac3472ac0d392,0x1001010111002,[.raw 2 0x1f7757f 21 0x12d0203040f3805370534053306210211020e140f]⟩,⟨2,0x1df0a8e88a4565a7ce64,0x1010210001,[.raw 2 0x3f77dfd 32 0x1320232385535232e06270182232821061d0e160e131410080d01a00c01c819]⟩,⟨2,0x10006b424082978400a72,0x1001010200110,[.raw 2 0x1f77fd7 21 0x1340219380536052d012802210a20081a02161e11]⟩,⟨2,0x9f2129d8a809d5d38ebc,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12d0201a53837356e2f08276e233a2150200e1e241624131610039017]⟩,⟨2,0xc5363541bb82d00c99ec,0x1001010100120,[.raw 2 0x1f777df 10 0x1340201380204020306]⟩,⟨2,0x17d57d2f56470bfd1a79e,0x110101000112,[.raw 2 0x35ddfd7 21 0xf3805370534053306210211020e140f012d020304]⟩,⟨2,0xde7b03c387e2bf754bbc,0x110101001112,[.raw 2 0x35ddf57 25 0x2d381e370535052f052e01271a210218040e50034b15012d02]⟩,⟨2,0x17e4aec1be80b3c585500,0x110101010021,[.raw 2 0x35dddfd 10 0x138020404012f020c04]⟩,⟨2,0x4af52ae59b94a3954c0e,0x110101011021,[.raw 2 0x35ddd7d 10 0x1380204020306013402]⟩,⟨2,0x8567733362b206a491c,0x110201010011,[.raw 2 0x35fddf5 25 0x1380204040f38053705360531052f0818020e0a0c0a030f13]⟩,⟨2,0x94c3643f8bd867b5a55a,0x110101210001,[.raw 2 0x35dddfd 34 0x1af38193201af2d022a022901281e215a200a190a160a120a0f01fa19012f020c04]⟩,⟨2,0x52b0120c218cbdbe2846,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x6d24f9ae40d87c85ae9c,0x1011011200011,[.raw 2 0x1d75ff5 26 0x5a382831022801270a202e19141614150a140a0d01a515012b02]⟩,⟨2,0x6acf21f4fa95f54b69b0,0x111010200011,[.raw 2 0x3577ff5 23 0x5380a32052f0a2e052c021602130210040d0f13013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8763.length) := [(0x1b5cafa8491e9dcd400b8,3,38),(0x1ca4f5b0b49bbae24ed7c,12,15),(0x234d6becb856f0fb8446c,13,13),(0x207bd3c8adf5c8109c4,13,14),(0x191843d59d03f0973b574,13,18),(0x1ef2236f57be8d3179054,13,20),(0xd566ad43193d94c489bc,13,24),(0x1398f44582bab07d9ff14,13,29),(0xcf99bd9da6cbf1026d4,13,39),(0x49f64e1e9491b9577f8c,13,40),(0x2b18ad6e387ce4141c36,13,49),(0x1ddeb53e96612270e7bc4,14,14),(0x27d24f3bfc5faff50420,14,16),(0x3050fb52e4ed810da8b94,14,24),(0xdb6a213293bacc293f10,14,31),(0xc78a8d4a39876b4caee,14,39),(0x3416d528bf8a05c5684ea,15,43),(0x116c4c4c2e1e1e20e38,15,46),(0xe22de597f973948eb856,15,49),(0x5451d799a99f343166fd8,15,55),(0x21da59e3686d4d958d544,16,33),(0x302cfee4c5830450c8892,16,43),(0x1f1bf6cb3bb701d6179e0,18,50),(0xe28dea1191f27d889744,19,51),(0x387f0a08bf114737127fa,19,53),(0x8a244d001a7da6de082,20,53),(0x8574a50f76e6ea187ef4,24,38),(0x50f60ad11406bcb4009a,24,39),(0x221706152cb10aba3846,24,40),(0x2772e9ed9dab423d3c66a,24,48),(0xf4c6ee7657a442138fb2,24,54),(0x189a18cf7a5db879ea8cc,24,56),(0x559ab3bd5a26a2fd6838,25,29),(0x701f213042ca9578d8da,25,46),(0x8eed71064b2b4b9f0d2a,25,47),(0xa53860f1f7d34977738e,25,49),(0xcb22d82e0a7af1f3b46e,25,50),(0x2d599d8eae1825e885e8,25,52),(0x128029dd680c4ed4c3e48,26,35),(0x19c55a27b44c3abb44820,26,49),(0x2175ec5544ff3ab4c713a,26,54),(0x89f272b98f5928bf1b5ac,27,56),(0x3535e0ce6de8325b4f5f8,28,50),(0x23c1406853233580ba66c,28,53),(0x95311811513c7b94aa4,29,48),(0x6f939190309d166562d4,29,51),(0x716dc8c16f160c15a24ee,29,54),(0x4b1974604b37ed585b98a,30,49),(0x106056c3a043e21f3a758,31,33),(0x40c869607a983f520ca36,31,49),(0x40c869607a983f520ca36,32,46),(0x42ce8c3d39255a0b01592,32,53),(0x4bd5fbce319b7d4a5041c,32,54),(0x1eb655a4f29fd0f4207c,33,40),(0xf1af4f1f0e8bbc7561630,33,56),(0x729f7cc05ea28a0c55,38,48),(0x29842bde9fcf097a80813,38,56),(0x1382f05eac8ce5e7b220,39,47),(0x13f763181edfa1cdc9b5,39,50),(0x708064291adc8b75d8dd,39,52),(0x64160204968874560126,40,49),(0x19a7d3994bf67687116c,40,50),(0x1445e7f1bdfe0c31c855,41,50),(0xb50f8d88fad796e15a7,41,53),(0xca2142a318fd4dab1e6,42,51),(0x3bdb907f7f8f2cb73f10,42,52),(0x11edf484f7d51e2daf30c,43,54),(0x335cda88ce868ecfdd71a,48,51),(0xb4d547647a76a9c3719a,50,54),(0x66bd1b1de9a1e6b818dbc,51,51),(0x15b283f563aa88c090392,51,56),(0x25fe50d694d8ed7127656,52,52)]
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
theorem conclusion : AffineWireTree.Solves t8763 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8763

namespace W113Vega13.C00.N8765
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8765
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8765.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2d8f6,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380134012c06]⟩,⟨2,0x234ee,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380134012b06012c02]⟩,⟨2,87792,0x110101021110,[.raw 2 0x35ddf57 17 0xa370534042102200218020e0f0d012d02]⟩,⟨2,0x1ee90,0x110101011021,[.raw 2 0x35ddd7d 8 0x137020004013402]⟩,⟨2,78445,0x110121001110,[.raw 2 0x35ddf57 21 0x14370a360a34053305310a1f0418060e1e11012d02]⟩,⟨2,0x46c8b,0x1001010100120,[.raw 2 0x1f777df 8 0x134020137020004]⟩,⟨2,8026,0x1011010200111,[.raw 2 0x1d77fd5 31 0x53814340a33052e142d0621061d0c16061502130210020f040e321b013602]⟩,⟨2,77962,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1380134012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8765.length) := [(1219,0,0),(2423,0,1),(2466,0,2),(2439,0,3),(2331,0,4),(2441,0,5),(1758,0,6),(2673,0,7),(1879,0,8),(1546,0,9),(2038,0,10),(2133,0,11),(2452,0,12),(970,1,1),(2031,1,2),(2290,1,3),(2644,1,4),(2504,1,5),(2039,1,6),(2300,1,7),(2068,1,8),(2011,1,9),(1995,1,10),(2212,1,11),(2481,1,12),(955,2,2),(2333,2,3),(2698,2,4),(2258,2,5),(2316,2,6),(2151,2,7),(2029,2,8),(2233,2,9),(2074,2,10),(2365,2,11),(2726,2,12),(1125,3,3),(2381,3,4),(2381,3,5),(1950,3,6),(2454,3,7),(2036,3,8),(1863,3,9),(2079,3,10),(2151,3,11),(2269,3,12),(0xca11f,3,24),(0x549360,3,43),(0xb78bb,3,50),(0x24e466,3,51),(0x2c56ae,3,56),(1017,4,4),(2380,4,5),(1756,4,6),(2743,4,7),(1941,4,8),(1546,4,9),(2163,4,10),(2093,4,11),(2214,4,12),(1018,5,5),(2306,5,6),(2315,5,7),(1955,5,8),(2080,5,9),(2221,5,10),(2379,5,11),(2658,5,12),(1170,6,6),(2009,6,7),(2928,6,8),(2792,6,9),(2498,6,10),(2057,6,11),(1322,6,12),(1222,7,7),(1728,7,8),(1668,7,9),(1965,7,10),(2328,7,11),(2837,7,12),(1363,8,8),(3233,8,9),(2559,8,10),(2385,8,11),(2055,8,12),(1690,9,9),(2730,9,10),(2171,9,11),(1207,9,12),(1177,10,10),(2253,10,11),(2014,10,12),(1053,11,11),(1889,11,12),(866,12,12),(17372,13,46),(0x280e9,14,22),(5929,14,29),(0x2f62f8,14,36),(0x104574,14,44),(0xbbd8a,14,46),(0x3ca60,14,47),(37597,14,48),(0x19c4c,14,52),(0x1ba7f,14,55),(39168,18,24),(64354,18,43),(0x2b50e,18,49),(0x1bfab,18,53),(0x1fa34,22,24),(77289,22,49),(0x23874,24,25),(0x592b9,24,36),(0x14ba81,24,44),(51021,24,48),(39975,24,50),(0x36320,24,54),(0xf5dd3,24,56),(51319,25,53),(0x27b6c,29,31),(0x48acc,29,36),(5593,29,39),(94714,29,51),(0x8cf1b,29,54),(55550,29,55),(0x739c7,31,55),(25539,31,56),(0xbca74,33,36),(0x63aae,33,46),(4063,33,52),(0x3e006,33,54),(0x60ff9,33,56),(0x4e510e,36,43),(0x386a5e,36,49),(0x18546e,36,50),(0x2ee50e,36,51),(0x2ea167,36,53),(0x2a01e,43,44),(0x115f08,43,46),(0x4836e,43,48),(0x24851f,43,52),(0x68369,43,54),(0x31140,43,56),(0x9cfd3,44,53),(0x31c64,44,55),(0x983b8,45,53),(0x14b1a2,46,49),(0xcd7e2,46,50),(0x3da72,46,51),(0xf815b,46,52),(0x17e3ed,46,53),(0x20294,46,55),(0x984c5,47,49),(0x44da9,47,50),(0x66625,47,51),(0x1cef1,47,56),(0xc3df4,48,51),(0x20f8e,48,53),(0xd644c,48,55),(0x9a8ec,49,52),(0xc497e,50,52),(31016,50,54),(0x7054e,51,54),(0xa8d55,52,52),(0x3b974a,52,53),(0x22600,53,54),(0xed194,53,56),(0x20e63,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(89302,![2,-2,3,-2,-1,2,4,-2,-2,-2,-1,0,0]),(530,![19,10,6,11,16,8,-23,21,-27,-40,-14,-1,22]),(55389,![0,4,2,1,-2,-3,1,0,-1,0,2,1,1]),(2614,![0,40,18,6,-22,-28,15,4,-7,-3,17,11,9]),(1740,![8,-8,-21,7,20,-11,23,-13,-12,16,-3,15,40])]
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
theorem conclusion : AffineWireTree.Solves t8765 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8765

namespace W113Vega13.C00.N8767
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8767
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8767.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x234c796c54ece8da,0x1001010120100,[.raw 2 0x1f777df 12 0x1390134012d060137020004]⟩,⟨2,0xf57402c327667568,0x1010120100,[.raw 2 0x3f777df 14 0x13901340132060137020c020006]⟩,⟨2,0x1450fee408c007506,0x110121001110,[.raw 2 0x35ddf57 21 0x14370a360a34053305310a1f0418060e1e11012d02]⟩,⟨2,0xe8fef41b027030d8,0x110101021110,[.raw 2 0x35ddf57 15 0x5391e371e34012616213c0b012d02]⟩,⟨2,0x2259b3d9830eb1e0a,0x120111100,[.raw 2 0x3fdf55f 14 0x139012f012d022408012c020c04]⟩,⟨2,0x39cebafc46c4eae0,0x1000120111100,[.raw 2 0x1fdf55f 14 0x139012f012d0224020c0a012c02]⟩,⟨2,0x2184361aedb060736,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x10f32500bda7d724c,0x1001010100120,[.raw 2 0x1f777df 8 0x134020137020004]⟩,⟨2,0x3db6eb445e920bda,0x1001010200110,[.raw 2 0x1f77fd7 29 0x134020a37053605350533052e0128142428230621021d041c28002d19]⟩,⟨2,0x123c8eb1b016ffbae,0x1010100210,[.raw 2 0x3f777f7 10 0x138020139020c020006]⟩,⟨2,0x623126583113c962,0x1001010100210,[.raw 2 0x1f777f7 8 0x134020139020004]⟩,⟨2,0xc8fa3daf0de2f9ec,0x110121000110,[.raw 2 0x35ddfd7 25 0x5390a380a3705360533052c1e240218080e1413012d020304]⟩,⟨2,0x1580e444322ec02a,0x1110121000110,[.raw 2 0x15ddfd7 23 0xa3705360534053314240218080e0a0c0f110132020304]⟩,⟨2,0x69c4ba9e8f4c9110,0x1001020110001,[.raw 2 0x1f7f5fd 21 0x12d0214370a360a34053305310a1f0418060e1e11]⟩,⟨2,0x8cbf79ae83d62f2,0x1001010120001,[.raw 2 0x1f777fd 15 0x12d0205391e371e34012616213c0b]⟩,⟨2,0x11fb4b184339d8fa8,0x110101011201,[.raw 2 0x35ddd7d 8 0x139020004013402]⟩,⟨2,0x198f6d3549ef8ef6,0x1011010200111,[.raw 2 0x1d77fd5 29 0x5340533052d05220221021d051602150113010f020e050c1419013602]⟩,⟨2,0x7789cb862c80c5a8,0x1010211001,[.raw 2 0x3f77d7d 25 0x1320203040537053505340f2e0a24021d0419040e0a0c0a13]⟩,⟨2,0x1ace8440a4a70d26,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x123a3fd03d25eb82,0x110121010001,[.raw 2 0x35dddfd 14 0x139012d012c022408012f020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8767.length) := [(0x9a79e74e6542c7d48,3,13),(0x449ed25e9bcea7b88,3,15),(0x4ce86dff996c64160,3,24),(0x6137d0917293f5c2,3,38),(0x7261081592a12664,3,40),(0xecc40340ff1a1284,12,17),(0x40b7e5bb82c4de7c,12,38),(0x23e5e8a4efc781576,13,48),(0x81a69c1ab98df98,14,14),(0x4a7007e301244568,14,18),(0x52c3662846a39aba8,14,36),(0x3bd6d213fd39eb24,14,39),(0xddec0bac7847ce,14,42),(0xb1471423804b67fce,14,44),(0x8a3a5a57387b9b06c,17,36),(0x345a0f78e1744ac06,17,46),(0x2d8160bc378eee4c6,17,52),(0x7818c52092f3dfdc,17,54),(0x89b70b5d2f0465fe,17,55),(0x23d6fc0bb3544146,18,49),(0x340a40d171ce5d242,18,51),(0xa3799567901f8290,18,57),(0x3d650088170bee384,19,57),(0x7818c52092f3dfdc,21,46),(0x2cd88326d8450cc2a,22,46),(0x1ec4e4d4f7c00fcbc,22,57),(0x1c645c52e6984359a,23,50),(0x566320a03dd834fe,24,46),(0x479e93e3532fc3ebc,24,47),(0x122502861efdbb8a6,24,50),(0xbfef93c889b18b46,24,55),(0x7818c52092f3dfdc,25,53),(0x21bc94fa957acbc0,25,57),(0x33054424e91e67928,26,45),(0x7162ab0a54f999da4,26,46),(0xb3d73f0c49d15f72,26,55),(0x6026c6820b97913e4,27,36),(0x242bcc0de633d3764,27,46),(0x1434ebf253612c5c0,29,44),(0x1b9dab14b999a4c74,29,47),(0x397413be26b4c8dfc,29,48),(0x41d49d125a28fcfba,29,54),(0x2a5561dc10aa79702,29,55),(0x2511136bd8a97ca60,31,46),(0x8f063de1c6821e02,31,51),(0x2b94c26c490a7fe6c,32,36),(0x3a5310c050f9befde,32,54),(0xa8901f061d239ee3c,33,36),(0x3c0be655f22a1287c,33,46),(0x165b71f637cced764,36,38),(0xa8f4c7d0944ce14f8,36,53),(0x13f3b0e1781220f700,36,57),(0xd84adbc4d7a043bc,38,46),(0x55bc05e0729fd250,38,48),(0x11fbecb46dc82325,38,54),(0x100c97a4121f7006,39,46),(0x73e7a49eac4a911,39,48),(0xcb15b4cbb069ca00,39,56),(0x599edae34e4d2eb6,40,48),(0x2154b8a28d020f45,41,48),(0x644b2bea0964cc,41,50),(0x33b00e8f3decd0ba,41,56),(0x201ab62e8596475f,42,46),(0x1978b1ff9ca09530,42,53),(0xf73eb2e4bae4b9876,44,57),(0xffd848f5dbc0763a,47,55),(0x3163571ccef3b4b93,49,55),(0x808965a8a9f8e3002,50,50),(0x88e767f1fb561fc31,51,51),(0x9e8062af1ed8ca4e,54,56),(0x1e967a53c3e50f4c0,55,57),(0xf932cad130a93adc,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8767 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8767

namespace W113Vega13.C00.N8768
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8768.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xb3c5ec12a0efdd64,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x248bbbf8a01db0ec,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xa3e3ca54b5154950,0x1001010100120,[.raw 2 0x1f777df 8 0x134020137020004]⟩,⟨2,0x34ad208c8b28dad6,0x1010120001,[.raw 2 0x3f777fd 27 0x1320219370a350a340531052b0821021d0218020f060e320c2317]⟩,⟨2,0x1e7482e2b55fb9f6,0x1001010120001,[.raw 2 0x1f777fd 17 0x12d020a370534042102200218020e0f0d]⟩,⟨2,0x98098d79ca03064,0x1020110001,[.raw 2 0x3f7f5fd 23 0x1320214370a360a34053305310a1f0418060e3c0c1e13]⟩,⟨2,0x22451e08c13a8b58,0x1001020110001,[.raw 2 0x1f7f5fd 21 0x12d0214370a360a34053305310a1f0418060e1e11]⟩,⟨2,0x10a3eeb3db44aa74,0x110121001110,[.raw 2 0x35ddf57 21 0x14370a360a34053305310a1f0418060e1e11012d02]⟩,⟨2,0x2385bbfdaec104ae,0x110101021110,[.raw 2 0x35ddf57 17 0xa370534042102200218020e0f0d012d02]⟩,⟨2,0x31c8480a51b41a82,0x110101011021,[.raw 2 0x35ddd7d 8 0x137020004013402]⟩,⟨2,0x478b95327c24d42,0x11010200111,[.raw 2 0x3d77fd5 29 0x1e380f331e32052e012a0c210420061d16160215060d4b170136020c04]⟩,⟨2,0xb989e3502456194,0x110101211001,[.raw 2 0x35ddd7d 23 0xa39053605350533052e012814230a21021d1913013402]⟩,⟨2,0x56f9b94e0c58d48,0x1011011200011,[.raw 2 0x1d75ff5 10 0x139020a020606012b02]⟩,⟨2,0x65484dc60b22a284,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8768.length) := [(0x89e94931300474a0,3,15),(0x14b58ae5da7d0ed20,3,33),(0x1a85364d0ab0eee48,12,14),(0x1a6a7a8bf04ff50d0,12,26),(0x1f4bc3a2b37f86d4,12,31),(0x85b848ee83fd3e70,13,48),(0x67684b9e63d87f76,13,57),(0x94221614db93d618,14,29),(0xc6a7932dc5a7a8d8,14,31),(0x602a1aabad330970,14,36),(0x8a419b62ff9ab6,14,39),(0x2c36b187ffb0ce08,14,46),(0x78f20d56b6fc2558,14,48),(0xf050753dfdd96d9e,14,57),(0x241ddc5fbcd156c,15,36),(0xbdc8f9597bb3e17e,15,46),(0x2dadfe42a387798,16,46),(0x857a2b969524a2,18,55),(0x2d34b4107e9cbdc4,19,53),(0x71658573116a4b0,20,49),(0x15a39fb68bafcf34,21,24),(0x5b731a61a8c56f78,21,51),(0xca3a236eb2e9ebc,22,24),(0x1ecdcc3c2018eb1e,22,55),(0xbf26e3e328cc9e0,24,25),(0x5fb58b16bb7e512c,24,31),(0x64d0e2ae03170300,24,33),(0x213dff3c7e24f76a,24,40),(0x5454d99bfb9af8ac,24,44),(0x12507120b6de810e0,24,55),(0x37ffe2f2f29ad4842,24,57),(0x2a6692c72667b7ac,25,50),(0x1748357c8f252984,25,51),(0xc6fcfc0785fc06c8,25,56),(0x562f13e697a53978,26,55),(0x4f876ca27eb1ccd6,28,55),(0xa9911f4549ef561c,29,31),(0x2010224148ca0a7c,29,47),(0x105acd41392dd606c,29,48),(0x33382a297d6a25a2,29,49),(0xa9dd6e6e0c185112,29,54),(0x105c57029f800daee,29,55),(0x25ababbe02ddc530,31,31),(0x147eabb15392da6a8,31,49),(0x5029d6d30673819a,32,46),(0x515cc056999073c0,32,53),(0x62a86eed6763d2d2,32,57),(0x277e76db81f13bd38,33,36),(0x1fa3d85f2e8aa056,33,46),(0xabbedc1704636b6,33,49),(0x759572ecffe7a2e2,33,54),(0x724edc3f29e55cb2,33,57),(0x9e4f4687d54c9ff,38,48),(0x11a207b6df005c8e,38,57),(0x7129e2901b372e8,39,49),(0x635d9ced75a3df2,40,55),(0x1a27174b6ee04e5,42,51),(0x1627f15e40b54a659,43,46),(0x1886969dc674c7e5d,43,53),(0xc3aab1771e349b4d,46,47),(0xb64bda46ee911f6,46,52),(0x4981720c157e055af,46,53),(0x4a9f62d64d870ea72,46,56),(0x27934711fc86bb08,47,55),(0x1712f63f04b604ef6,48,53),(0x686e4bdf4f7eaac1,48,56),(0x10093cc5964e86641,50,50),(0xb0900936ab3d620c,50,53),(0x574c35b84ad587b7,50,54),(0xa757aaa51243fdee,51,51),(0x121d7241ec8480495,51,54),(0x1a5ffb3a800c3f23c,52,52),(0x2d5441106e009a57e,52,53),(0x1af2b8a74434e660a,53,53),(0x16b8e716a5bde0eb8,53,56),(0x7983cba1f44b6478,54,56),(0xe237269c7f9e5302,56,56),(0x12fbfae900a529048,56,57)]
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
theorem conclusion : AffineWireTree.Solves t8768 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8768

namespace W113Vega13.C00.N8770
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8770
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8770.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1cccf,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x19727,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,46541,0x100200111100,[.raw 2 0x37ff55f 12 0x12b0201360130012c022408]⟩,⟨2,39822,0x1001010210001,[.raw 2 0x1f77dfd 12 0x12d020135012e012c020108]⟩,⟨2,0x1af09,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1360130012b06012c02]⟩,⟨2,0x39bbf,0x1001010200110,[.raw 2 0x1f77fd7 27 0x1340205370532142e0128142414230a210220021d061902122317]⟩,⟨2,33431,0x1011011200011,[.raw 2 0x1d75ff5 27 0x1963719337d2e012a042932230a1d3c192815320c029315012b02]⟩,⟨2,0x1a59b,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x19f3d,0x110210000111,[.raw 2 0x35f7fd5 12 0x136012c012b022408013002]⟩,⟨2,37791,0x110101201110,[.raw 2 0x35ddf57 12 0x135012e012c020108012d02]⟩,⟨2,38156,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,21006,0x1001010210011,[.raw 2 0x1f77df5 12 0x12d0201040135012e012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8770.length) := [(7948,0,0),(14544,0,1),(15577,0,2),(15163,0,3),(14334,0,4),(14807,0,5),(15247,0,6),(14877,0,7),(15514,0,8),(15477,0,9),(14357,0,10),(15412,0,11),(15222,0,12),(6778,1,1),(13882,1,2),(15158,1,3),(15629,1,4),(16298,1,5),(15851,1,6),(15322,1,7),(14583,1,8),(14608,1,9),(16391,1,10),(14072,1,11),(14341,1,12),(0x22200,1,13),(0x520d1,1,24),(6973,2,2),(15098,2,3),(14667,2,4),(15092,2,5),(15136,2,6),(14975,2,7),(16088,2,8),(16096,2,9),(14978,2,10),(14947,2,11),(14462,2,12),(0x6edb8a,2,36),(7538,3,3),(15105,3,4),(15066,3,5),(15078,3,6),(15055,3,7),(15098,3,8),(15092,3,9),(15074,3,10),(15093,3,11),(15076,3,12),(38532,3,38),(3276,3,40),(7847,4,4),(15159,4,5),(14627,4,6),(15361,4,7),(15222,4,8),(15207,4,9),(15287,4,10),(14988,4,11),(15342,4,12),(7241,5,5),(14222,5,6),(15183,5,7),(15664,5,8),(15652,5,9),(14688,5,10),(15515,5,11),(15404,5,12),(7172,6,6),(15038,6,7),(16141,6,8),(16158,6,9),(14388,6,10),(15829,6,11),(15239,6,12),(7579,7,7),(14966,7,8),(14952,7,9),(15296,7,10),(14983,7,11),(15109,7,12),(6889,8,8),(13785,8,9),(15319,8,10),(14752,8,11),(15355,8,12),(6882,9,9),(15332,9,10),(14761,9,11),(15337,9,12),(7751,10,10),(15495,10,11),(14887,10,12),(7392,11,11),(14670,11,12),(0x271bb9,11,54),(7673,12,12),(0x7dbb84,12,43),(0x178cc6,12,51),(0x11eba5,12,54),(0x16556d,12,55),(48579,13,29),(0xe9f86,13,36),(0x257d1,13,46),(0x44351,13,47),(80120,14,55),(0x94fe4,15,55),(2002,16,43),(0x4c31f,17,55),(0x29855,18,53),(0x25de7,18,54),(0x46569,18,55),(22796,19,24),(0x41a60,19,43),(0x18ca0,21,36),(89,21,55),(0x24fbe,23,55),(0x8069a,24,35),(0xec6e4,24,36),(63150,24,47),(0x56fc5,24,50),(0x3cb48,25,36),(0x72186,26,36),(0x344bc,27,36),(12653,29,38),(0x23265,29,50),(0x27695,29,55),(0x6396c,31,46),(0x249f5,31,50),(0x1408dc,33,36),(0x37ccb,33,44),(67635,33,45),(0x4d656,33,46),(0x43d94,33,47),(0x27020,33,50),(53584,33,52),(0x54bfc,33,55),(0x83bee,35,53),(0x179e0b,35,54),(0x19289e,36,47),(0x97018,36,50),(0x1b7e85,36,51),(0x25f250,36,54),(31283,38,46),(23313,40,50),(4923,40,55),(0x25f42d,43,46),(0x743b5,43,48),(0x889be,45,53),(0x415db,45,55),(0x1553f4,46,50),(0xc9385,46,51),(0x1d4b84,46,53),(0xbbdbd,47,47),(0x5dbc6,47,52),(0x3245e,47,53),(0x7fdd7,47,54),(43934,48,48),(0xa1d7c,48,53),(0xaf1ad,50,50),(40664,50,53),(0x652ba,51,55),(0x14a38a,52,54),(0x203551,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(198,![40,-27,20,0,-28,-10,15,-12,9,9,-29,9,4]),(373,![7,-40,2,0,8,30,37,-2,-35,-35,21,-24,-7]),(0x20450,![4,-1,-1,0,2,-1,-3,1,-1,-1,1,2,0]),(23449,![0,3,4,0,0,-1,0,0,-2,-2,-1,1,2]),(718,![2,31,40,0,1,-6,2,-1,-25,-25,-6,9,17]),(1625,![1,7,7,0,-21,-10,4,-4,-2,-2,24,15,-40])]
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
theorem conclusion : AffineWireTree.Solves t8770 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8770

namespace W113Vega13.C00.N8774
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8774
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8774.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x20ec380e60479ba13d7fda30,0x1002010101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x4b0fa085568408590129316,0x1001010101200,[.raw 2 0x1f7777f 28 0x13a022d3714361435143302293821081d081902180215120e018717]⟩,⟨2,0x24e13d1e4a6e65837c9af41e,0x1001020101100,[.raw 2 0x1f7f75f 21 0x13a020f3232240421021f061e041d02180c0d2311]⟩,⟨2,0x2e65b10b7189280e8128f2,0x1000210101100,[.raw 2 0x1ff775f 24 0x13a022404012a01290128012701261421461d141a01af11]⟩,⟨2,0x17de62b57e07ca97a4261818,0x1000120101100,[.raw 2 0x1fdf75f 28 0x13a0224043c32232f0f2c012618210e1e0a1d041c041b380d019b15]⟩,⟨2,0x20982aadc60bca2369ba6256,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x35f07a4ce45eb5de9057df0,0x100100210100,[.raw 2 0x37dfddf 16 0x13702013801360230012c022402230c]⟩,⟨2,0x2a047ce4808830d1d5f8e2a4,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x2f1b7e76e3cd66a1ccdbc048,0x1000110201100,[.raw 2 0x1fd7f5f 33 0x13a0224041938192f01290284231e203e1d0a1c0a1a0a160a151413140d01cd19]⟩,⟨2,0x580c66de083059a2b7294c4,0x1011011200011,[.raw 2 0x1d75ff5 14 0x1360130012c022402230a012b02]⟩,⟨2,0x3b27d82d8834612c2ccffec,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201360135012c06]⟩,⟨2,0x29e99d15587529f08b20a56,0x1001100110200,[.raw 2 0x1f5f5ff 14 0x137013601300601380135012c06]⟩,⟨2,0x935175329662fb2ab89bd2,0x1101110200,[.raw 2 0x3f5d5ff 23 0x33902370136033501330132012f021d04110138020c04]⟩,⟨2,0x331e0b5cdd9c4fbb8712ef6,0x210010001111,[.raw 2 0x3df7f55 12 0x1380201370130012c020c08]⟩,⟨2,0xe3dc332c863cb98bc5ecde0,0x110020001111,[.raw 2 0x35fff55 27 0x13802053a0539053705330a30052c1424021d02190218040d0f17]⟩,⟨2,0xe10fca0fa5a235568e0ed58,0x1110010001211,[.raw 2 0x15f7f75 23 0x138020c04033902370136033501330132012f021d0411]⟩,⟨2,0x19fe6721282e1f2cfe5c634,0x1012010000111,[.raw 2 0x1df7fd5 10 0x136020130012c012b06]⟩,⟨2,0x164044727031139cb28d0d04,0x1010210001,[.raw 2 0x3f77dfd 14 0x132020135012e012c020c02010a]⟩,⟨2,0x19e8aca4d6b796c07da21ad2,0x110200101100,[.raw 2 0x35ff75f 17 0x12e020f3a14240221041d0219020d050d]⟩,⟨2,0x11f207499be84028178d47dc,0x112101010011,[.raw 2 0x35dddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x306cc86172455fdd66b7f76,0x1001211010011,[.raw 2 0x1f75df5 17 0xf3a14240221041d0219020d050d012e02]⟩,⟨2,0x6d8db9d3d69aedb723b42c2,0x111001010211,[.raw 2 0x357ddf5 27 0xf3a053705360a2306210220061d0219020e020d0f15013a022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8774.length) := [(0x20137c1c4680d00a2221c976,3,38),(0x40da2cfc1eacb64b0f6965ac,13,14),(0x2fe18d0a24fc0cbc56b0264,13,18),(0x799f6562c25adf4629cca4,13,40),(0x29f92731d4960462b53e050,14,16),(0x2849cf526196c82249f0be4a,14,56),(0x9a3418cd0e3dc92ace1dcdc,15,18),(0x496e0f6988d73127602e826a,15,56),(0x426ee519603d337fc85b630,16,22),(0x2adfd71c02a080d7e390658c,16,33),(0x48b7c1951e44487ac522f6e,16,54),(0x1d33c08c6cc036efe5dae18,18,24),(0x20ccae4a7e4b8ec9fbf82f10,18,33),(0x793add089159ea6c5a995a8,18,45),(0x1cbb5a5013797d9057cad6da,19,55),(0x2011b116a235c9e97185cb40,20,25),(0xac7a0121fcad205a600228c,21,31),(0x16a426e5dd09da3535162d10,21,36),(0x7c9c8baadc0c81b83d47ae0,21,51),(0x22162afaa5bfd25df688c14e,21,53),(0x33b67490640e190a66e1d80,22,26),(0x183ec17daddd8ba88920a330,22,31),(0x39baa8ac0b32fb3141d15d90,23,25),(0x1284e15b5df05a004f5dc99e,23,50),(0x18e7933538822a77aa966aac,24,25),(0x37afcb98a6daf3ad502b52dc,24,35),(0x7a3b208d8caa42f6650c89f4,24,46),(0x1eae659d69f40a883e8fabd4,25,25),(0x19d3a7932a5cb4a5324edbe0,25,26),(0x92cd937be312f1be9baa58,25,31),(0x14584738f2679efa92372e00,25,33),(0x3fdd8be2b58492b4bdad62c,26,26),(0x36cc0477854d52a4a3c52a06,26,53),(0xe1d4d3e59afb76ce5800786,26,56),(0x571d81d96fda0a48fe055df0,28,36),(0x20a172b273a86b3f2351883c,29,29),(0x229aa4e934ea7c2c7a11a2,29,39),(0x372a7da8e15085be6fc6634,29,40),(0xa1d8f9d3f1961689422b8b0,29,41),(0x243cea72d2f8ec9d847fa696,29,51),(0x1d5196c50ca12ac2303e0b58,30,33),(0xbd60e9921e94726664e7d6c,31,32),(0xc6838c83f519cc240233f34,32,33),(0xc2c1d0c9ca43bab73fcd76,33,40),(0x244e605640a047bc717edae,33,42),(0x88a056038a9d5e7b53a42ae,36,38),(0x1e732608c05e396245836a2,36,42),(0x5249e12f07429ed59e18aac,38,46),(0x7c2cf9a4c6c99cff54a97b3,38,48),(0x644aafedf6a7610820984f8,38,53),(0x67dc802cc57bf9813b0350,38,57),(0x16b3ddf54cb8a76e0a529d,39,39),(0xb07beda5bdf101657bd380,39,47),(0x2f33284b16b551d0d0635b7,39,51),(0x42c3af2f4d6e889d5c8b4ca,39,52),(0x40e8a351fd2e3ffe85d2d1c,39,53),(0x6b978ca6bf550e5cbe89e,40,40),(0xc7af8eb3c6e6f238c8abee,40,50),(0x5333f16e00547094ac0d092,40,54),(0x8d57826a65ef23e8343e4b0,40,56),(0xc95fa510f98922e1c67eb8,40,58),(0xbe397fae9e4e93c8fa75502,41,46),(0x94a4e8f54c9b1bf4e07c0fb,41,53),(0xc2024f8b6f683e3c370b828,41,58),(0x8d3dfd31b09befb6c5cd052,42,47),(0x47c40009e89fd85086b3ae,42,48),(0xad789b627b801a6d9db983,42,51),(0x22cba6421ae3cf840f412ac,42,53),(0x2950fae6d7585f321b1ec3e,42,54),(0x27ef78e08d221e4a8186cb03,51,51)]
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
theorem conclusion : AffineWireTree.Solves t8774 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8774

namespace W113Vega13.C00.N8775
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8775
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8775.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3ae173e1723bd20,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x16c3e6af504c8c,0x1001010200110,[.raw 2 0x1f77fd7 29 0x134020f3a0538053505320a30142e012814230621021f04190a002319]⟩,⟨2,0x9c42994dc5e8694,0x1001010100120,[.raw 2 0x1f777df 10 0x13402013a0138013006]⟩,⟨2,0x3d346fe64912550,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020c04013a02]⟩,⟨2,0x188f7891b2ee430,0x100100110200,[.raw 2 0x37df5ff 14 0x137020138013601350130012c0a]⟩,⟨2,0x257769ef5076cc2,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201360135012c06]⟩,⟨2,0x34223917f7a316,0x1011011201011,[.raw 2 0x1d75f75 16 0x13801360230012c022402230c013702]⟩,⟨2,0xf81193a84744e0,0x1002100110100,[.raw 2 0x1fdf5df 14 0x137013601300601380130012c06]⟩,⟨2,0x5b90edacb3b2f36,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1360130012b06012c02]⟩,⟨2,0x1f3f8ccb56dba88,0x210010001111,[.raw 2 0x3df7f55 12 0x1380201370130012c020c08]⟩,⟨2,0xf0e051751a1f46,0x110010002111,[.raw 2 0x35f7fd5 6 0x13802013002]⟩,⟨2,0x2d8ff3a20cf311a,0x110210000111,[.raw 2 0x35f7fd5 30 0x37382337283605320f2d0f2c01270182240a1d081b021802125a19013002]⟩,⟨2,0x502c5da1081ecd8,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x8b1aeaabbf74dc,0x110101201110,[.raw 2 0x35ddf57 12 0x135012e012c020108012d02]⟩,⟨2,0x1b5603ab02727bc,0x1110101201110,[.raw 2 0x15ddf57 14 0x135012e012c020c02010a013202]⟩,⟨2,0x14d4cadf43dba76,0x110101011021,[.raw 2 0x35ddd7d 10 0x13a0138013006013402]⟩,⟨2,0x4097a4bbee3f938,0x110101010021,[.raw 2 0x35dddfd 8 0x13a02012f020c04]⟩,⟨2,0x2118eefd100cc52,0x1010210001,[.raw 2 0x3f77dfd 14 0x132020135012e012c020c02010a]⟩,⟨2,0x81f8be1a4ea2b0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x3cc17197695f8b8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8775.length) := [(0x1fa38ef0679848de,1,57),(0x44caca5e50590a0,3,38),(0x1763a043a6893294,4,46),(0x484115f184d1c6c,12,14),(0x2f8a0b3f99c973c,12,24),(0x19017d626df60d08,12,26),(0x2e9aab6674c3074,12,57),(0x2d955f273d6e3f8,13,18),(0xbca39d6dcab0b6c,13,29),(0x2f90b5d33e9ede,13,39),(0x124a942efcf7ee16,13,56),(0xb5f3ab56ab221f8,14,36),(0x4288829ca812ca4,14,56),(0xd2240745153e514,15,56),(0x65c8ad9db61803a,17,48),(0x222a365845a954,18,47),(0x695b389a70124c8,18,49),(0x29732ebf082f8f04,21,36),(0x9a3ec8fc57f53ca,21,52),(0xb69855c90b069b8,22,47),(0x83f06ffd6b4a9be,22,56),(0xb32d17ea8f82dbc,24,35),(0x59c061825220b674,24,36),(0xf09cb5e2c51658,24,44),(0x27a718dd49d34d8,24,45),(0x3494f4cc5d739e6,24,46),(0x140665d03c8c73a,24,48),(0x12c775d7c806edbc,26,36),(0x275c4d7d5342aa8,26,56),(0x1bcc920f88b1be,28,47),(0x2c1263c6ecb45c8,28,48),(0x38ee8c075f114c,29,39),(0x39aa1d13e1b8ea34,32,36),(0x94f69d7c40f1456,32,46),(0xa40af0770461d6c,32,48),(0x3310036f017c9708,33,36),(0x2f7f7bbc70cb42e,33,56),(0x70b4369f2db7918e,35,54),(0x3f82ddc80be207ca,35,55),(0xa4108eaea13ead9e,35,57),(0x22b88f6412ba366,36,38),(0x4ccff2a35ca09376,36,50),(0x1565f5bc329f593e,36,53),(0x4a7fde8e72ed866e,36,54),(0x2710b9a95df925c,38,48),(0xcc13567b82b90,39,39),(0x149578eb08752a1,39,54),(0x2845f3cece6d79e,40,54),(0x3ea303b469615a,40,56),(0x19bca2b586090876,43,46),(0x40c2967756a96b83,44,51),(0x78db91ea34b6931,44,53),(0x1028daa1e60b8e84,45,45),(0xa502bb5308ee9a3,45,47),(0x18a3ee45e89a83b3,46,49),(0x9e1752fb80291d3,46,51),(0x18cde804aa82cd23,46,53),(0x1b07b8a0e1dfb968,46,55),(0xd53ef7be296610e,47,50),(0x3e510a0e0021681,47,55),(0x34242b3c07d839cc,48,50),(0x1c01edf177b6da7c,50,50),(0x22a3648b8d9fa4f,50,52),(0x1301eca1cd1a5287,51,54),(0x638cd4579d6c160,52,52),(0x2305a93d85a8a1da,52,53),(0x10f5ee3bb4b6d782,52,54),(0x12231005c8a71acb,52,55),(0x175d4c52cd1aa9ba,54,57),(0x2232e57cfa14f99a,55,58),(0x462407af137d5b2,56,56),(0x66519aac0bca341,57,58)]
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
theorem conclusion : AffineWireTree.Solves t8775 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8775

namespace W113Vega13.C00.N8776
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8776
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8776.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1cb151493e358f561bee,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1360130012b06012c02]⟩,⟨2,0x2f5eb01f1e28ba9ecfc0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x8c9371ee1c3f7dc7176,0x1001201111000,[.raw 2 0x1f7d57f 27 0x1300219390a38143719361432012728240c1f02180212060e3717]⟩,⟨2,0x1b3daa1cf3142d70498c,0x100100110200,[.raw 2 0x37df5ff 12 0x13702013801360130020608]⟩,⟨2,0x57b3ddddbb4afddbcc2,0x1002100110100,[.raw 2 0x1fdf5df 14 0x137013601300601380130012c06]⟩,⟨2,0xde736000ac481265600,0x210010001111,[.raw 2 0x3df7f55 12 0x1380201370130012c020c08]⟩,⟨2,0x5a80983983e5d05eee4,0x1210010001111,[.raw 2 0x1df7f55 12 0x138020c0401370130012c06]⟩,⟨2,0x11ccb077fa956a2c2046,0x110010002111,[.raw 2 0x35f7fd5 6 0x13802013002]⟩,⟨2,0x97ec163f662c2e84796,0x110010001211,[.raw 2 0x35f7f75 25 0x13802053705360f350534053305320a30041d0211040e1415]⟩,⟨2,0x1bf41454cbaf8d7993d0,0x110210000111,[.raw 2 0x35f7fd5 27 0x19390a38143719361432012728240c1f02180212060e3717013002]⟩,⟨2,0x1cacfa2250ac1f2c7272,0x1001010100120,[.raw 2 0x1f777df 12 0x13402013901380130020608]⟩,⟨2,0x53a3cf026d69e421946,0x1001010101120,[.raw 2 0x1f7775f 12 0x13801340130060139020604]⟩,⟨2,0x3e2cdbf47fab624151a,0x1001010200110,[.raw 2 0x1f77fd7 29 0x134020a3905320a300a2e0128142428230821021f021c14060a002819]⟩,⟨2,0x74a60489e3489a9d216,0x1011011201011,[.raw 2 0x1d75f75 16 0x13801360230012c022402230c013702]⟩,⟨2,0x1da47ce0d07fba2513b6,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x1655ea5d86a3392afab0,0x110101010021,[.raw 2 0x35dddfd 12 0x13902060401380134013006]⟩,⟨2,0x75d39a61daada482bb6,0x1010210001,[.raw 2 0x3f77dfd 12 0x13202012e020c0206020108]⟩,⟨2,0xec31e93f4dc2c10081c,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x5dede1c2bb567bc66ea,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8776.length) := [(0x15b05658dc4bf86e505e,3,40),(0x72ddfdb161f9ea0b8b0,12,17),(0x1dab884d892ec5b74e6,12,38),(0xb1cb496834d835bd414,13,14),(0x1108cadb9cf63b89b320,13,29),(0x38ea13ac203c003b6f90,13,31),(0x37dc33dc46027f8cb3c,14,39),(0x236793fa862e3f26c21e,14,56),(0x12f14809ba74b43389be,15,46),(0x33f40a4b9724bb2d5dda,15,56),(0x1e62bcea885b604e6c4c,16,47),(0x5253498c7901cb8663fe,16,53),(0x6dad8071d39f6991ebd4,16,54),(0x117f4ebfa8bfbbb1acc,16,55),(0x1eac7da7c2fd6fbe06ca,16,56),(0x239e0262f5982b03d7ae,17,52),(0x277fff104e4bddd609ce,17,57),(0x5fb3921d6d9faf2934a,18,48),(0x2c39afab768338a04108,18,49),(0x56b090314eca21885c4,18,53),(0xf7b5795a8534316e5fc,19,47),(0x3aafecf690bd4bcc5044,19,53),(0x24a679153640995f39e4,20,47),(0x4a72f2a7fa506e6530e,21,47),(0xfd104b62dfb4c95bc92,22,50),(0x15a6a64614f4e0afaffe,22,51),(0x2ec6fd438c30579c7102,22,52),(0xbfafc19333f922c4e0,22,53),(0x40d3d558c01b4ea979d4,22,56),(0x2a85bd3eaf6a88d0d59c,23,36),(0xca39d07b91dda7402ec,23,50),(0x1059e2214b10d11df69c,23,51),(0x8c8919ce778424335194,24,35),(0xa2a0ab4da71451910610,24,36),(0x21c7666dfcaa5c326f16,24,46),(0xf91741300d49b9f0716,24,57),(0x705d9d1e206204a49c22,25,50),(0x4d399198e296999ebba0,25,51),(0x44e82f7fcb16d0ccd830,25,53),(0x572889516c4b515a6884,25,54),(0xbdecd4271c9062b9a324,26,36),(0x115c4fe042bf56680c04,27,57),(0x2f50ba1feedd34349a7c,28,36),(0x39a5a05db66f6f0b944,29,39),(0x25ff8878037d041d6032,29,57),(0x3262ead74cceda4bc380,30,47),(0x8f14a4ec287dbea9dc80,31,51),(0xe6fc312b7af9edc402a,31,56),(0x5f65a906405dad4f2012,32,46),(0xd2a45f00f339d8d4378,32,47),(0x2fc1ce93521f7dd861ba,32,48),(0x127002910c3261c35e14,32,52),(0x13f8a4f8ad99ddea62e1c,33,36),(0xb9f077c2a3274937926,36,38),(0x9d3d24a2d7082e50a0f,38,46),(0x1fba74115f37c6367c37,38,48),(0x4e8ee38e5e05df337f6,38,57),(0x10ee2ae2c57077ebe0a6,39,53),(0x88b473b304f5cff6273,39,54),(0xd1eefc99737849c833a,40,54),(0x36ff0191a25e15487e1,40,56),(0x446beb4193e728f4335,40,57),(0x27d215be66f825fce0,41,47),(0xf04184751fe6ba1e36c,41,57),(0x30ccbaa6dbc9f77cf2f,42,47),(0xab75241af6d217705383,43,57),(0x1aa1c3d3885d7e99288b,46,52),(0x79d2149a215ad1b7d9ad,46,55),(0xb3c7ba9a8d4ff3c8975d,48,50),(0x36ba1756236b49df2e2a,48,55),(0x2e7658c7548bea0ef413,50,57),(0x93914b092d7494a42cac,51,51),(0x3a832b79d588b4e11557,52,55)]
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
theorem conclusion : AffineWireTree.Solves t8776 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8776

namespace W113Vega13.C00.N8778
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8778
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8778.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x8dafd56bb209bc80bd15d8,0x1001020101100,[.raw 2 0x1f7f75f 21 0x139020f3232240421021f061e041d02180c0d2311]⟩,⟨2,0xf46747d62ce67665782bb6,0x1001010101200,[.raw 2 0x1f7777f 30 0x13902643801e13764366433092a012902c02128190a180a155a0d05a317]⟩,⟨2,0x746252f62740a5a7124cb8,0x1000210101100,[.raw 2 0x1ff775f 24 0x139022404012a01290128012701261421461d141a01af11]⟩,⟨2,0x4bde86a8c86ddadeccd94c,0x1002010101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x794da62c8abffa3e974484,0x1000120101100,[.raw 2 0x1fdf75f 28 0x1390224043c32232f0f2c012618210e1e0a1d041c041b380d019b15]⟩,⟨2,0x15566a0dc02c35d3910cd4,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1340205320a300a2e052c01281e2428230a21021d0a002315]⟩,⟨2,0x2be7b679b4f05f26df8f90,0x100100110200,[.raw 2 0x37df5ff 10 0x1370201360206020306]⟩,⟨2,0x10dd62b93b94b5cfa2f666a,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0xbfed84543ef99c37189254,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xda16b571a69d0f8aa39936,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x139022404322c012902842328203e1d141a141614130a0d01cd13]⟩,⟨2,0x86f870d229987de19f40,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x20301ca2a9749f6bb3826e,0x1001201110000,[.raw 2 0x1f7d5ff 14 0x138020136012c012b022402030a]⟩,⟨2,0x5bdc47a1595366b6d3f00,0x1011011200011,[.raw 2 0x1d75ff5 14 0x1360130012c022402230a012b02]⟩,⟨2,0x464e9b15d6b0f34f92536e,0x110210000111,[.raw 2 0x35f7fd5 12 0x136012c012b022408013002]⟩,⟨2,0xe2fe27e6abd5426f65982,0x112010000111,[.raw 2 0x35f7fd5 10 0x136012c012b06013002]⟩,⟨2,0x8a6deb953392db5304c504,0x1010210001,[.raw 2 0x3f77dfd 12 0x13202012e020c0206020108]⟩,⟨2,0x39de116cb61c375bdfb718,0x112101010011,[.raw 2 0x35dddf5 22 0x12a01290128012701261421461d141a01af11013902]⟩,⟨2,0xe2d5c5ebf24ad13fa2b62,0x1010010200111,[.raw 2 0x1df7fd5 14 0x13602240223060130012c012b06]⟩,⟨2,0x7fd9baaa7456898043ef2,0x1010010201111,[.raw 2 0x1df7f55 16 0x136022402230203080138012c012b06]⟩,⟨2,0x3f6c0fcdf11daa9213063a,0x110200101100,[.raw 2 0x35ff75f 17 0x12e020f3914240221041d0219020d050d]⟩,⟨2,0x1d62a144c7b2183bb43790,0x1001211010011,[.raw 2 0x1f75df5 17 0xf3914240221041d0219020d050d012e02]⟩,⟨2,0x110d34fc025545377d37d2,0x1011211000011,[.raw 2 0x1d75ff5 12 0x1360130012c022408012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8778.length) := [(0x8ffd8654a11d72524932a2,3,38),(0x30e0cbd41de5b42752fea0,12,38),(0x7de0199c4409f2da45f1e4,13,13),(0x13e2df38828eead29dbe4f4,13,14),(0x11b8318e68b73385ee16ac,13,16),(0x3e8436f26fc1be9becbaa4,13,18),(0xf413072502323e35e6da0,13,39),(0x4513d8ccc205814c7d4e2,13,40),(0x1e183265cbbaf66fb6a4a8,14,14),(0x16a0612bfd12570b0f4474,16,16),(0x3e287bd64e3af5ce35d198,16,22),(0x2360ac124ac3e333126f6c,16,26),(0x21b523f86df307c1267a1f0,16,33),(0x702ceecc646f744d9f793a,17,53),(0x965a665a3c2e8bc2921ac,18,18),(0x4e0b3a145c2168989a8384,18,24),(0x10a6f081732f388f8add68,18,26),(0x68da4c1ac2897a6a6ad968,18,33),(0x216498403114584d79efac,19,53),(0x202de798a4522bde5f4cd0,19,55),(0x3bd90bcbd908840aa5d99c,20,25),(0xa2e432190317051888d24,20,35),(0x19b8a3b0320ad87b735e2c,21,31),(0x4d6c80eb0eff228e7f59d8,21,51),(0x63276367df04bac9672434,21,53),(0x78dc5f90621c128dd14148,22,26),(0x92d3ca5c2904f423060cac,22,31),(0xb262864f43fcca8ee0b01c,23,25),(0xfdf95369da35f024e8ce46,23,50),(0xc493310f62f6daf33e0b8c,24,25),(0x44d0c80aae73e0b5399ee88,24,35),(0x11a1754e7c0fc366bd7f7a8,25,25),(0x834a5771e8fdcadce2c78,25,26),(0x1b8d9ac2ab73db5cf3c6c68,25,33),(0x64abda09e1cf096c20bc76,25,53),(0xd710e6581b92e3436b6d8,26,26),(0x2608dd160f8a390462117a0,26,36),(0xd22444c0516ef4431554fc,29,29),(0x132d15efe73e994ed9dffa,29,40),(0x1434d1a6ee5c6c8132e471a,29,51),(0xd652087bd8b2736159ffd0,29,55),(0x1d4dea17b7b4a94ae47b000,29,56),(0x992408372453e6c8fbf80,30,31),(0x6cb78cc17de426fde560e8,31,31),(0x6b62f9e6ea589ee39fde6c,31,33),(0x18e6c0c756754e9b47016c4,32,33),(0x11e9b1e848f1840c314950,33,40),(0x147aca1a6bb4e5b9b4554c,33,42),(0x1a184e8de83365982d017c,35,38),(0xc2da1756a3172380717b40,36,38),(0x5396c1335e73a772e8732e,36,42),(0x53b33bda11efedf9143cae,38,46),(0x5e5544651b3c8f1041b384,38,57),(0x4a478fae05937f9cf9a,39,39),(0x54f8b15b820a7ee7813e7,39,44),(0xa202218048dc6cff856c9,39,47),(0x242a37b2607655fbc5872a,39,52),(0x42584ac16f186ec3e0d2e1,39,56),(0x106319036f5847a43fa505,39,57),(0x143cf228657031d1a2053c,40,54),(0xa98ed6cea03344e4d4b59,40,57),(0x695244e06a808ffe435dbe,41,46),(0x378c273ba02055108be97a,41,57),(0x2dcde56abff92b94b5ed6f,42,47),(0x1b904da4059be0003b998e,42,50),(0xcc05b7381a7e1f3f792b7,42,53),(0x91242e87a4f163a1cd571,42,54),(0x25e4dff4b3174a92d28346,42,57),(0x101fdf270e29c47c941183,51,51),(0x671bb4d1a15d7db3383c7f,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8778 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8778

namespace W113Vega13.C00.N8779
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8779
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8779.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1e80c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,20113,0x1200100110100,[.raw 2 0x1fdf5df 10 0x137020c04012c020304]⟩,⟨2,8601,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x21ae2,0x100100110200,[.raw 2 0x37df5ff 10 0x1370201360206020306]⟩,⟨2,10448,0x1001010211001,[.raw 2 0x1f77d7d 14 0x12d02030401390134012e020608]⟩,⟨2,0x1aeb6,0x1002100110100,[.raw 2 0x1fdf5df 12 0x1380136012b06012c020304]⟩,⟨2,11560,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1360130012b06012c02]⟩,⟨2,0x31aab,0x1001010100120,[.raw 2 0x1f777df 8 0x134020139020304]⟩,⟨2,19287,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020c04013902]⟩,⟨2,13032,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,73045,0x1001201110000,[.raw 2 0x1f7d5ff 14 0x138020136012c012b022402030a]⟩,⟨2,5299,0x110101011021,[.raw 2 0x35ddd7d 8 0x139020304013402]⟩,⟨2,51469,0x110101010021,[.raw 2 0x35dddfd 8 0x13902012f020c04]⟩,⟨2,59287,0x1110101201110,[.raw 2 0x15ddf57 12 0x12e020c0206020108013202]⟩,⟨2,30388,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,57234,0x112010000111,[.raw 2 0x35f7fd5 10 0x136012c012b06013002]⟩,⟨2,63645,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8779.length) := [(1979,0,0),(4099,0,1),(4222,0,2),(4429,0,3),(4709,0,4),(4749,0,5),(4734,0,6),(3928,0,7),(4609,0,8),(4592,0,9),(3985,0,10),(4341,0,11),(3856,0,12),(2314,1,1),(4617,1,2),(4442,1,3),(4938,1,4),(4785,1,5),(4569,1,6),(3563,1,7),(4163,1,8),(4141,1,9),(3596,1,10),(4972,1,11),(4009,1,12),(2195,2,2),(4367,2,3),(4782,2,4),(4567,2,5),(4586,2,6),(3805,2,7),(4276,2,8),(4295,2,9),(3918,2,10),(4782,2,11),(4021,2,12),(2168,3,3),(4383,3,4),(4349,3,5),(4385,3,6),(4376,3,7),(4378,3,8),(4376,3,9),(4371,3,10),(4371,3,11),(4352,3,12),(9616,3,22),(1968,3,26),(61378,3,40),(1986,4,4),(4004,4,5),(4101,4,6),(4795,4,7),(3980,4,8),(4062,4,9),(4717,4,10),(4685,4,11),(5041,4,12),(1996,5,5),(4105,5,6),(4846,5,7),(4152,5,8),(4156,5,9),(4768,5,10),(4525,5,11),(4955,5,12),(2010,6,6),(4844,6,7),(4180,6,8),(4189,6,9),(4719,6,10),(4425,6,11),(4900,6,12),(1965,7,7),(5019,7,8),(4990,7,9),(4144,7,10),(3778,7,11),(3460,7,12),(2234,8,8),(4546,8,9),(4914,8,10),(3959,8,11),(4718,8,12),(2262,9,9),(4916,9,10),(3962,9,11),(4700,9,12),(2124,10,10),(3816,10,11),(3704,10,12),(2581,11,11),(4340,11,12),(1723,12,12),(0x2314b2,12,53),(0x200667,12,54),(0x168d23,12,55),(7786,13,29),(0x33e6c,13,36),(0x25e68,14,46),(1156,14,47),(0x321df,15,46),(8291,18,35),(95396,18,47),(0x2739f,18,51),(0x2ed2d,21,47),(22305,23,47),(63249,24,25),(0x749d8,24,35),(0x119e5c,24,36),(11424,24,46),(0x39e8d,24,50),(0x1e367,24,57),(0x57d2b,25,36),(0x623c2,27,36),(0x255f6,29,36),(8276,29,38),(0x32d57,29,56),(12600,31,47),(0x1536e3,32,36),(54029,32,46),(0x11591c,33,36),(39437,33,56),(0x31e14,35,43),(0x3f53d,35,47),(0x169188,35,54),(0xb5299,36,47),(0x1f929b,36,50),(0xd0146,36,51),(0x2ea48a,36,53),(0x451b95,36,54),(0x963f2,36,55),(0x425f5,43,44),(0xd3e08,44,51),(0xc4c2a,44,53),(0x19d615,44,54),(0x84328,45,50),(0x122d6a,45,53),(0x9f866,45,54),(0xc6458,46,47),(0x68403,46,49),(0x74ca3,46,50),(0x50693,46,51),(0x49428,46,52),(0x22d4eb,46,53),(0x1927dc,46,54),(0xee70c,46,55),(0x81c63,47,50),(0x4d063,47,51),(0x63a83,48,48),(0xb14d4,48,53),(0x71481,48,54),(0x1a06f,50,50),(0x6bcae,50,52),(0x11d237,50,56),(2843,51,56),(0x8cac3,52,52),(0x26c9fc,52,53),(0xeadc5,52,54),(7075,55,56),(0xabff7,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(69326,![2,-1,4,0,-2,0,4,-2,-2,-2,0,-3,0]),(929,![28,-27,3,0,21,19,-40,-5,-12,-12,-13,-10,4]),(203,![1,34,20,0,12,2,0,-26,-23,-23,-25,40,3]),(219,![24,20,15,0,-26,-24,-22,36,-15,-15,27,4,40])]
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
theorem conclusion : AffineWireTree.Solves t8779 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8779

namespace W113Vega13.C00.N8782
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8782
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8782.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x341490156e03ed635f2,0x1001010121000,[.raw 2 0x1f7777f 19 0x137020534052d0a2404210220021d020e0a0f]⟩,⟨2,0x311b0c59cb74da339c0,0x1001020111000,[.raw 2 0x1f7f57f 27 0x137021e331e2b012a3c240a21181f021d0a1b0c190e0e0a0d7317]⟩,⟨2,0x5dd18260ddabc0e2024,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x6a188745964ffe8864,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x43a4b6ebd29a1446d16,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1340205320a300a2e052c01281e2428230a21021d0a002315]⟩,⟨2,0x1dbdf7d17dfe711dbd8,0x1002101111000,[.raw 2 0x1fdd57f 19 0x130020a3505340532052e04210218040e0f0f]⟩,⟨2,0x1c935115eb70dcb8142,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224020206012c02]⟩,⟨2,0x14f0a323bce012a2bf4,0x110101211001,[.raw 2 0x35ddd7d 25 0x5320a300a2e052c01281e2428230a21021d0a002315013402]⟩,⟨2,0xdea6d3d957de8d7b42,0x112010000111,[.raw 2 0x35f7fd5 19 0xa3505340532052e04210218040e0f0f013002]⟩,⟨2,0xa549695044bf1a2e50,0x110101020111,[.raw 2 0x35ddfd5 19 0x534052d0a2404210220021d020e0a0f013702]⟩,⟨2,0x503a11c821b4b11826,0x110121000111,[.raw 2 0x35ddfd5 27 0x1e331e2b012a3c240a21181f021d0a1b0c190e0e0a0d7317013702]⟩,⟨2,0x17bd096ceb74fcbee0a,0x110210000111,[.raw 2 0x35f7fd5 23 0xf3505340533052b1e2404210218040e0a001413013002]⟩,⟨2,0x27123a284ca650e14e0,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x68eef5eb5e1542cb6,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8782.length) := [(0x821119d43d9818a809c,6,31),(0x6bb8ffd36466ff374d4,12,13),(0x1ba88ff2aac0bd84930,12,22),(0x10e9733516a1e90158f8,12,26),(0xc12338aa493655048c0,12,33),(0x270b353291a43303f36,12,38),(0x14833172164cd9ae76c,13,22),(0x115d9a5112f37349364,13,33),(0x4414a474a9e07387e64,13,48),(0x105af2c206434f8af44,13,54),(0x1d6f6bebccdc5d71f40,14,14),(0x194f6197703b1da0b0,14,22),(0x2108f24f6026e92c49c,14,31),(0x454b4fdec7735da368,14,39),(0x218e7af25cae22805c6,14,46),(0x860e978e23fe5e0d13e,14,53),(0x1c8f7c17cab845f90ee,15,46),(0x6ec35c47fef5d044d4,15,48),(0x4a217eff7764d033180,15,54),(0x3a3bdd22303cf0c8b38,16,33),(0x77e315c71983c30b7a,16,52),(0x2b77fba2591b9dda266,16,54),(0x3d587ea8a0ee1a0fc42,16,55),(0x136b80471f777b5a6998,17,36),(0xa1ffb7d4ba02173c148,18,45),(0x8a7bae94608736d658,18,50),(0x655b93bf747e10fd75c,19,33),(0xede5ea336e8dc2fc34,20,52),(0x283f78cafc42f5ac94,22,32),(0x3b297b4305e6762a2c0,22,33),(0xcc8881841abef5c9836,22,36),(0x168d08972aba21f9896,22,43),(0x5c5f23c9c3451d954e2,22,45),(0xf9510a3e4539fd5f72,22,51),(0x2858f4f98b7727ebee4,23,36),(0x714d2cda0135e1b1c28,23,51),(0x1b1b8a7c1908c730dc90,24,35),(0x20ec48840e014bca9958,24,36),(0x140110c358bdf5aedb8,24,46),(0x7be6880721fbe4b7162,24,48),(0x880a388d7c44f59b442,24,53),(0x30ee153b316aef51ed2,24,55),(0xd36cb9541be3af9ecee,26,46),(0x9bfab09f4dd4abc7ae2,26,55),(0x1fb23b6cb940dcd6a38,27,48),(0x796025e16435b6c608,28,36),(0x12b1611fc4e5d0e5f84,29,29),(0x1296ad841b29632f1f8,29,32),(0x30064c4de6060013a8,29,45),(0x649eadfb76a7662f72,29,51),(0x9109b28f26bb7ac1faa,29,52),(0xad3d788df2e4f357f4,31,31),(0x47984d707fbf1648eb6,31,51),(0xd1705b482a74110a00,32,33),(0x12beaded97e8cff33c5e,32,46),(0xaad3155e743085ad324,33,35),(0x7bce19a596e59ecb0a,33,39),(0xa1aaff64dd9ca274cc,33,46),(0x23cf679de97a315d948,33,52),(0xb796336fc71edd3af7,36,38),(0x1138a7a7c16fef3a3ca2,36,47),(0x11d3ccb90f77c0ece40d,36,49),(0x24e69e8b56adc60f61e,38,48),(0x156ace46d351341e102,38,53),(0x5e243ae3215f842364,39,52),(0x1c1c91401863192fc8,40,54),(0x83a4563a951485af44,41,48),(0x1ac713e96501c3ce811,42,46),(0x1f921cafa429eb6365,43,46),(0xf082209fc93ea65cd1e,43,48),(0x537acd88d4a6c9c0828,45,46),(0x32603e2661d2fd12907,47,51),(0x53c108f9fc806a6e803,47,55),(0xba8a42db6c6a85a0cc,48,51),(0x766ef5dd743ddb198a7,50,50),(0x116bebe030004558eda,51,51),(0x34f9d23ffc1d5a83e23f,52,52),(0x406371f1d76a8ca9e72,54,54)]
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
theorem conclusion : AffineWireTree.Solves t8782 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8782

namespace W113Vega13.C00.N8783
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8783
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8783.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x22012,0x1001010111002,[.raw 2 0x1f7757f 10 0x1360130012d06013702]⟩,⟨2,0x1f707,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201370136013006]⟩,⟨2,0x2968a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1f39f,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,39792,0x110101201110,[.raw 2 0x35ddf57 25 0x5370530052f0a2e012714241e230821021d02191e15012d02]⟩,⟨2,0x2f9c0,0x1001010200110,[.raw 2 0x1f77fd7 27 0x134020537053605320a30052e01281e2428230821021d021c2317]⟩,⟨2,80591,0x110101001112,[.raw 2 0x35ddf57 10 0x1370136013006012d02]⟩,⟨2,32770,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013002]⟩,⟨2,86268,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8783.length) := [(3347,0,0),(8550,0,1),(7755,0,2),(7790,0,3),(6516,0,4),(5977,0,5),(7744,0,6),(8016,0,7),(8220,0,8),(9055,0,9),(7059,0,10),(7210,0,11),(7410,0,12),(3597,1,1),(6477,1,2),(7966,1,3),(8890,1,4),(9685,1,5),(6742,1,6),(7342,1,7),(4962,1,8),(6035,1,9),(7739,1,10),(6948,1,11),(7390,1,12),(3937,2,2),(6914,2,3),(7376,2,4),(7849,2,5),(7310,2,6),(6997,2,7),(7939,2,8),(6142,2,9),(7962,2,10),(7968,2,11),(7410,2,12),(4764,3,3),(7736,3,4),(7109,3,5),(7393,3,6),(8047,3,7),(6328,3,8),(8573,3,9),(7231,3,10),(6957,3,11),(7424,3,12),(0xfa13d,3,24),(38796,3,38),(0x8e6e8,3,45),(3966,4,4),(7793,4,5),(7211,4,6),(7183,4,7),(6648,4,8),(7811,4,9),(7113,4,10),(7233,4,11),(7430,4,12),(4013,5,5),(7686,5,6),(6566,5,7),(7094,5,8),(6727,5,9),(7196,5,10),(7462,5,11),(7435,5,12),(3642,6,6),(8147,6,7),(7445,6,8),(7486,6,9),(7129,6,10),(7112,6,11),(0x531c5,6,12),(0x681b4,6,29),(0x9a5c0,6,51),(0x194f39,6,53),(4123,7,7),(7595,7,8),(8358,7,9),(7159,7,10),(6981,7,11),(7449,7,12),(4531,8,8),(6759,8,9),(7975,8,10),(8043,8,11),(7468,8,12),(4538,9,9),(7520,9,10),(7030,9,11),(7443,9,12),(3516,10,10),(7737,10,11),(7449,10,12),(3983,11,11),(7451,11,12),(0x193a5d,12,12),(0xb3014,12,13),(0x4e90e,12,17),(0x100af1,12,24),(0x8fcc2,12,25),(0xe5856,12,33),(0x1c697,12,43),(0x2fff6f,12,48),(0x20efb4,12,52),(0x1f64e6,12,54),(83696,13,22),(0x3d27e,13,46),(0x5f02b,13,48),(0x8ae96,13,53),(0x39325,13,55),(0xc4a61,14,36),(0x5aff6,14,54),(0x21d5a,18,51),(97157,22,24),(4500,22,38),(73528,22,43),(0x23537b,24,35),(0x2164ba,24,36),(0x3d6c1,24,46),(0xcdd04,24,48),(0x223c9,24,52),(0x137e3b,24,53),(0x86e9c,24,55),(0x2c1db,25,49),(0x4d6a5,32,46),(0xbf954,32,48),(29539,32,53),(73888,33,35),(0x123499,33,36),(5536,33,39),(21940,33,43),(96669,33,46),(1854,33,52),(0x53186,33,53),(7110,33,54),(96802,35,51),(0x472eb,36,43),(41680,36,46),(0x2601ca,36,49),(0x13e004,36,50),(48666,38,48),(19238,38,55),(14608,40,54),(0x3cae0,43,45),(0x42d6c,43,48),(0x254f85,45,48),(0x2cbfb,46,50),(0x30564,46,51),(0x8a4a7,46,54),(5969,47,51),(0xe8340,48,54),(0x6fc91,49,52),(0x90149,49,54),(0x82ba4,50,53),(0x3b17b,51,52),(0x24d23,51,54),(0x33250,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(990,![37,-40,-16,0,25,33,-14,-9,-28,-29,13,3,0]),(550,![14,-35,2,0,-17,-40,2,4,32,32,12,13,0]),(10253,![0,1,-1,0,4,4,-3,-4,-4,-2,1,1,0]),(388,![1,-8,6,0,-38,-39,33,39,40,21,-6,-15,0]),(334,![8,-31,-23,7,12,-1,20,8,-1,-13,40,7,-1]),(6472,![1,3,-2,-1,1,-2,2,0,-4,4,1,0,0]),(697,![11,27,-20,-8,10,-19,24,-2,-38,40,6,4,2]),(859,![8,22,8,3,11,-23,31,-40,25,-24,-4,26,2]),(76167,![2,-4,-2,1,0,0,0,1,0,-1,1,2,0]),(686,![4,-3,-1,0,-15,-40,36,3,26,19,30,-1,0]),(557,![11,14,-25,38,11,-8,1,21,-33,40,-8,-19,0]),(2594,![1,-1,-17,-40,5,3,3,6,-2,15,-6,-10,0]),(62565,![3,3,2,-3,-3,-3,-3,3,-4,-1,3,3,0])]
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
theorem conclusion : AffineWireTree.Solves t8783 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8783

namespace W113Vega13.C00.N8785
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8785
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8785.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1ff723157f536d1f2a,0x1001020111000,[.raw 2 0x1f7f57f 27 0x137021e331e2b012a3c240a21181f021d0a1b0c190e0e0a0d7317]⟩,⟨2,0x11bcae3530a58d3a4a,0x1001010121000,[.raw 2 0x1f7777f 29 0x137020a360a340f330a2d0a2b14240a231621041d0213080e040d2d19]⟩,⟨2,0x272d66c1d358536a36,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1340205320a300a2e052c01281e2428230a21021d0a002315]⟩,⟨2,0x11aa74c5e687423830,0x1001201110000,[.raw 2 0x1f7d5ff 21 0x136020a35052b0a240221041f021802160a0c0f11]⟩,⟨2,0x33c4af3782e072573c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x42d8fc258d6d8f9c2,0x1002101111000,[.raw 2 0x1fdd57f 19 0x130020a3505340532052e04210218040e0f0f]⟩,⟨2,0xeca8885daec4a7edc,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224020206012c02]⟩,⟨2,0x4c5c26cbf14d1c3a6,0x110101211001,[.raw 2 0x35ddd7d 25 0x5320a300a2e052c01281e2428230a21021d0a002315013402]⟩,⟨2,0xb79d8f2aab9086ea4,0x110101020111,[.raw 2 0x35ddfd5 29 0xa360a340f330a2d0a2b14240a231621041d0213080e040d2d19013702]⟩,⟨2,0x729c00e6bcab4696a,0x110121000111,[.raw 2 0x35ddfd5 27 0x1e331e2b012a3c240a21181f021d0a1b0c190e0e0a0d7317013702]⟩,⟨2,0xd95b0b1d00c042084,0x112010000111,[.raw 2 0x35f7fd5 19 0xa3505340532052e04210218040e0f0f013002]⟩,⟨2,0x11de380c5583480b42,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x15c01f8b0118533a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8785.length) := [(0x10aae1818c1e2aa828,3,15),(0xfcc1ba182bff1f3f6,3,38),(0x6c11509406e631ae1c,12,13),(0x192e8995f620ba868c,12,14),(0x686d0c4cd9a5ac9768,12,26),(0x2ef8feb054ab76b98,12,29),(0x12786a8846a72a3b20,12,38),(0xba97425020711a660,13,22),(0x24a2443023a3e806c0,13,33),(0x45c5a128a7a7b95fe,13,48),(0x1261742fc32f2d9fe0,14,14),(0x4d61d149c2cf54dd8,14,29),(0xb4d4e0fdff66c79c,14,31),(0x47d90988f81584294,14,39),(0x3505b15ab2e8f5096a,14,53),(0x1a36c0634902f3e746,15,46),(0x587eba952026ec10e,15,48),(0x2a68c5f0310fc5f878,16,33),(0x2fed7566c825eed8f6,16,52),(0x10460cf6c4dcc2798c,16,55),(0xc7d01fef6db8fa0820,17,36),(0x38914357ddc96467a0,18,45),(0x2cdd8a37632b681030,19,33),(0x4b9ce022b61f4487a,19,55),(0x107cc0a4d8314ac83c,20,52),(0x1dbd6a6bf924b8a8c,20,54),(0x2a9e3e2d9e767f8d4,21,46),(0x2462c6ebd5c4baec6c,22,33),(0x42623ba8c94d832120,22,36),(0xcaae1b7ace06157b4,22,43),(0x3c9ccaaae4fd7f2566,22,45),(0xb82e6ad5b76dfe000,22,51),(0x3131ae9f46eacd27ec,23,36),(0xc713951d0fd300a76,23,51),(0xf57f2665813deb57c0,24,35),(0xec29bfacde298f5ef0,24,36),(0x7f6e3f76faca300de,24,46),(0x27caec3213de39bb44,24,53),(0x4787fabc6c6910d608,24,54),(0x3c1700ce5de7dc2758,24,55),(0x1127288e09b2b998e4,25,47),(0x31e782a1f322f77530,25,48),(0x7397743d2aa271cbc,26,35),(0x6c2debb5765f26a9e2,26,46),(0xae5f1e763e7acc6e,26,53),(0x3ef0dcce1d4517cd56,26,55),(0x2d23608a8150ac4240,27,54),(0x517fad9381ef28930,29,32),(0x2cc2ac3f3648928a8,29,33),(0x4198d17671ea71179e,29,52),(0x3dc4630c0a339b38aa,29,54),(0xc14cb17152c7b7606,29,55),(0x1dc8afc50ef1a7acbc,31,31),(0x3969e39d7ec244b960,31,51),(0x4200709d41abd60f4,32,33),(0x8590c7df15f951f096,32,46),(0x7a230e040c6f29d8,33,33),(0x399d1405b955deddf8,33,35),(0x3a6542192ab2cbc86,33,39),(0x2d9f2466bdbccf07fc,33,46),(0x60e09c77ced72e094,36,38),(0x14d92bab09b0ca94180,36,49),(0x1fd9d4949b283521e,38,46),(0x10492ebb1174b3cd34,38,48),(0xda0c47b3016652523,38,53),(0x5abac63e18c7dcaf1,40,50),(0xdfde77a203cb3be,41,48),(0x1cff791c229795fa4,41,55),(0xecbca68c84acdce8b,42,46),(0xc143aa4ffe36032c,42,54),(0x2e09f9c918f2fd274d,45,46),(0x1a402db3e43f4b1e82,46,50),(0x2b703d1e52e24d4ffa,47,52),(0x2934614e78cc254cf,48,51),(0x3ab73e5c69d65467e,50,50),(0x2e3f399cb87c3ab42,51,51),(0x11965092277b3cecbe9,52,52)]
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
theorem conclusion : AffineWireTree.Solves t8785 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8785

namespace W113Vega13.C00.N8787
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8787
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8787.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1af61,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020137020304]⟩,⟨2,0x1b146,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013702]⟩,⟨2,0x34375,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x199e0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2baac,0x1001010200110,[.raw 2 0x1f77fd7 29 0x134020538053505300f2e0128142414230a210220021d061902122319]⟩,⟨2,10556,0x110101201110,[.raw 2 0x35ddf57 25 0x5370530052f0a2e012714241e230821021d02191e15012d02]⟩,⟨2,0x1d583,0x110101001112,[.raw 2 0x35ddf57 8 0x137020304012d02]⟩,⟨2,16795,0x1011010200011,[.raw 2 0x1d77ff5 16 0x13801360135020c02010a012b020604]⟩,⟨2,0x2093e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8787.length) := [(9339,0,0),(18653,0,1),(18722,0,2),(18660,0,3),(18466,0,4),(18479,0,5),(18891,0,6),(18768,0,7),(18847,0,8),(18906,0,9),(18728,0,10),(18765,0,11),(18739,0,12),(9337,1,1),(18729,1,2),(18709,1,3),(18581,1,4),(18972,1,5),(18502,1,6),(19039,1,7),(18648,1,8),(18613,1,9),(18731,1,10),(18200,1,11),(18704,1,12),(9270,2,2),(18700,2,3),(19082,2,4),(19117,2,5),(18314,2,6),(18548,2,7),(18370,2,8),(18341,2,9),(18646,2,10),(18689,2,11),(18679,2,12),(9365,3,3),(18682,3,4),(18701,3,5),(0x35547a,3,6),(18678,3,7),(18703,3,8),(18670,3,9),(18674,3,10),(18689,3,11),(0x1f597f,3,12),(0x26ebd0,3,24),(0x2c524,3,33),(0x274b07,3,45),(0x546bb,3,48),(0x5caf2,3,56),(8852,4,4),(18019,4,5),(19401,4,6),(19268,4,7),(19350,4,8),(19401,4,9),(18770,4,10),(18275,4,11),(18710,4,12),(8701,5,5),(19855,5,6),(18637,5,7),(19540,5,8),(19561,5,9),(18775,5,10),(18928,5,11),(18684,5,12),(8806,6,6),(18654,6,7),(17875,6,8),(17886,6,9),(18595,6,10),(18522,6,11),(0x4b9691,6,12),(0x81c49,6,29),(0x9cd74,6,46),(0xa87c8,6,49),(0x1dc4de,6,53),(9074,7,7),(18475,7,8),(18524,7,9),(18694,7,10),(19173,7,11),(18709,7,12),(9024,8,8),(17988,8,9),(18613,8,10),(18737,8,11),(18655,8,12),(9016,9,9),(18604,9,10),(18710,9,11),(18708,9,12),(9347,10,10),(18675,10,11),(18674,10,12),(9155,11,11),(18675,11,12),(0x4903e6,12,12),(0x94b54,12,13),(0x419c6,12,14),(0x1f87b9,12,24),(0x7912d,12,25),(0x14f425,12,33),(0xd1318,12,52),(32756,13,46),(0xdd73f,13,48),(0x2b7cf,13,52),(0x1114d2,13,53),(0x2601d,13,54),(98277,13,55),(0x2ed69,13,56),(0xca447,14,36),(49785,14,53),(0x3aa92,15,56),(0x190f9,17,36),(0x1d79a4,24,35),(0x214e75,24,36),(0x1e219,24,46),(0x1326c0,24,48),(0x615a8,24,52),(0x1b32b8,24,53),(0xca353,24,55),(8487,25,49),(0x45242,25,54),(0x1d89f,25,56),(49453,28,56),(49231,29,36),(61902,31,33),(0x56afe,31,53),(0x25d2b,32,43),(0xa562e,32,48),(52499,32,54),(0x1f312,32,56),(3256,33,35),(0xfd7aa,33,36),(2092,33,39),(0x64e8f,33,44),(0x28cf3,33,46),(39954,33,53),(77122,35,56),(50520,36,38),(0x8c7d2,36,43),(5680,36,46),(0x145f08,36,49),(0x6ca4b,36,50),(0x18b9a4,36,54),(9317,40,56),(0x526ec,43,46),(0x56c05,43,48),(78530,43,51),(0x7ba68,43,54),(0x62674,43,56),(0x49f24,47,49),(7532,47,51),(65288,48,56),(68456,50,53),(0x176d22,50,54),(0x1aa44,50,56),(0x4f6a9,51,55),(0x7ca1f,52,52),(0x284b8,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35257,![2,-4,1,0,-4,-3,3,1,2,2,0,1,0]),(355,![22,-40,-22,0,12,16,-22,-15,-14,-14,-6,39,0]),(1039,![3,-25,-2,0,-19,32,-23,37,-8,-8,0,-40,0]),(82903,![1,0,-2,0,4,4,-4,-2,-3,-3,0,1,0]),(234,![10,-4,-19,0,37,40,-39,-15,-33,-33,-4,10,0]),(55246,![2,-4,-4,0,0,-1,0,0,1,1,3,1,0])]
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
theorem conclusion : AffineWireTree.Solves t8787 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8787

namespace W113Vega13.C00.N8788
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8788
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8788.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xd50d134c,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020137020304]⟩,⟨2,0x5f892360,0x110101001112,[.raw 2 0x35ddf57 8 0x137020304012d02]⟩,⟨2,0x1f4548d94,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xff489c0c,0x1001010200110,[.raw 2 0x1f77fd7 25 0x134020537053505320a30052e01281e2428230a21021c2315]⟩,⟨2,0x3703e654,0x10110200100,[.raw 2 0x3dd7fdf 25 0x133020a38053705351e230221021a021904120a0c1e031415]⟩,⟨2,0x65f27fa0,0x10110201100,[.raw 2 0x3dd7f5f 27 0x1330203040f380a370535052d28230221021a021904120a0c1915]⟩,⟨2,0x8dabeb0,0x1210110000,[.raw 2 0x3f775ff 16 0x138013301320203080137020c020306]⟩,⟨2,0x4076f37e,0x1210111000,[.raw 2 0x3f7757f 14 0x138013301320403080137020c04]⟩,⟨2,0x9be06638,0x1001210110000,[.raw 2 0x1f775ff 14 0x1380133012d0203080137020304]⟩,⟨2,0x1cae4a8a,0x1001210111000,[.raw 2 0x1f7757f 12 0x1380133012d040308013702]⟩,⟨2,0xd919df4,0x110201000111,[.raw 2 0x35fdfd5 12 0x1370201380133012d040308]⟩,⟨2,0x934635c8,0x110201001111,[.raw 2 0x35fdf55 14 0x13702030401380133012d020308]⟩,⟨2,0x1aad7db4,0x110101201110,[.raw 2 0x35ddf57 25 0x5370530052f0a2e012714241e230821021d02191e15012d02]⟩,⟨2,0x6fb81f40,0x112010000111,[.raw 2 0x35f7fd5 19 0xa3505340532052e04210218040e0f0f013002]⟩,⟨2,0xd156518,0x1101001211011,[.raw 2 0x177dd75 25 0xa38053705351e230221021a021904120a0c1e031415013302]⟩,⟨2,0x198496a4,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x71fdc5ac,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x8f795f4,0x110101211001,[.raw 2 0x35ddd7d 25 0x537053505320a30052e01281e2428230a21021c2315013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8788.length) := [(0x4c307bff8,1,33),(0x2affbfffe8,2,36),(0x4f7b81798,3,14),(0x38958e6c0,3,24),(0x19ab36f00,3,26),(0x552da8b4c,3,49),(0x955785ec0,3,51),(0x6582cf0c,6,46),(0xb48915958,6,53),(0x14b22b338,6,54),(0x5225ce014,6,56),(0x403fef504,12,15),(0x8be07aa0,12,16),(0x1ccb6a4f4,12,24),(0x49d7ac3d4,12,26),(0x11e4b608,12,38),(0x6b2bcf90,13,22),(0x7cebba28,13,48),(0x27864e298,13,49),(0xb5619418,13,52),(0x339f04524,13,53),(0x1623d09ec,13,54),(0x70e2ef8,14,14),(0x185afd968,14,53),(0x10dcc44e0,17,36),(0x82368810,22,32),(0x73826bbc,22,43),(0x5070cf6f0,24,35),(0x195046578,24,36),(0x19ed79bec,24,46),(0x7a9844fa8,24,48),(0x861a09c2c,24,53),(0x5938d430,25,46),(0x1de152428,25,48),(0x1432464c4,25,54),(0xcb2608d8,26,35),(0x165ccc00c,31,49),(0x131d8aea0,32,36),(0xbb947684,32,46),(0x187e1a04,32,47),(0x1f95eb1e0,32,48),(0x11fd99c0,32,53),(0x1647e6840,32,54),(0x906f76b0,33,33),(0x56c8514b8,33,35),(0x35bf23240,33,36),(0x359f6d1f8,33,46),(0x29ce1ebfc,33,52),(0x1fa991c30,33,53),(0xf04f9494,33,56),(0xd42983bdc,35,43),(0x2b58fb83c,35,49),(0x11272122fc,35,50),(0xff434784,35,51),(0x520533fc,36,43),(0x6d8f2718,36,45),(0x6ff94ef84,36,49),(0xbb7c08efc,36,50),(0x403f9b15c,36,54),(0x56f60ed10,43,46),(0x2058887ac,43,52),(0x1bd6c6fb0,43,54),(0x29762b053,45,48),(0x1ea927d9a,46,50),(0x3db01764,47,47),(0x2058887ac,47,49),(0x37b452ab7,48,50),(0x14a77aba,49,49),(0x60675cdec,49,51),(0x1215ffdbc,50,50),(0x39c6f7512,50,53),(0x3533c2ec6,51,51),(0xcd58aff2a,52,52)]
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
theorem conclusion : AffineWireTree.Solves t8788 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8788

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve8788 : AffineWireTree.Solves t8788 goal := N8788.conclusion
theorem solve8787 : AffineWireTree.Solves t8787 goal := N8787.conclusion
theorem solve8786 : AffineWireTree.Solves t8786 goal := AffineWireTree.combine t8786 l8786 goal solve8787 solve8788
theorem solve8785 : AffineWireTree.Solves t8785 goal := N8785.conclusion
theorem solve8784 : AffineWireTree.Solves t8784 goal := AffineWireTree.combine t8784 l8784 goal solve8785 solve8786
theorem solve8783 : AffineWireTree.Solves t8783 goal := N8783.conclusion
theorem solve8782 : AffineWireTree.Solves t8782 goal := N8782.conclusion
theorem solve8781 : AffineWireTree.Solves t8781 goal := AffineWireTree.combine t8781 l8781 goal solve8782 solve8783
theorem solve8780 : AffineWireTree.Solves t8780 goal := AffineWireTree.combine t8780 l8780 goal solve8781 solve8784
theorem solve8779 : AffineWireTree.Solves t8779 goal := N8779.conclusion
theorem solve8778 : AffineWireTree.Solves t8778 goal := N8778.conclusion
theorem solve8777 : AffineWireTree.Solves t8777 goal := AffineWireTree.combine t8777 l8777 goal solve8778 solve8779
theorem solve8776 : AffineWireTree.Solves t8776 goal := N8776.conclusion
theorem solve8775 : AffineWireTree.Solves t8775 goal := N8775.conclusion
theorem solve8774 : AffineWireTree.Solves t8774 goal := N8774.conclusion
theorem solve8773 : AffineWireTree.Solves t8773 goal := AffineWireTree.combine t8773 l8773 goal solve8774 solve8775
theorem solve8772 : AffineWireTree.Solves t8772 goal := AffineWireTree.combine t8772 l8772 goal solve8773 solve8776
theorem solve8771 : AffineWireTree.Solves t8771 goal := AffineWireTree.combine t8771 l8771 goal solve8772 solve8777
theorem solve8770 : AffineWireTree.Solves t8770 goal := N8770.conclusion
theorem solve8769 : AffineWireTree.Solves t8769 goal := AffineWireTree.combine t8769 l8769 goal solve8770 solve8771
theorem solve8768 : AffineWireTree.Solves t8768 goal := N8768.conclusion
theorem solve8767 : AffineWireTree.Solves t8767 goal := N8767.conclusion
theorem solve8766 : AffineWireTree.Solves t8766 goal := AffineWireTree.combine t8766 l8766 goal solve8767 solve8768
theorem solve8765 : AffineWireTree.Solves t8765 goal := N8765.conclusion
theorem solve8764 : AffineWireTree.Solves t8764 goal := AffineWireTree.combine t8764 l8764 goal solve8765 solve8766
theorem solve8763 : AffineWireTree.Solves t8763 goal := N8763.conclusion
theorem solve8762 : AffineWireTree.Solves t8762 goal := N8762.conclusion
theorem solve8761 : AffineWireTree.Solves t8761 goal := N8761.conclusion
theorem solve8760 : AffineWireTree.Solves t8760 goal := AffineWireTree.combine t8760 l8760 goal solve8761 solve8762
theorem solve8759 : AffineWireTree.Solves t8759 goal := N8759.conclusion
theorem solve8758 : AffineWireTree.Solves t8758 goal := AffineWireTree.combine t8758 l8758 goal solve8759 solve8760
theorem solve8757 : AffineWireTree.Solves t8757 goal := AffineWireTree.combine t8757 l8757 goal solve8758 solve8763
theorem solve8756 : AffineWireTree.Solves t8756 goal := AffineWireTree.combine t8756 l8756 goal solve8757 solve8764
theorem solve8755 : AffineWireTree.Solves t8755 goal := AffineWireTree.combine t8755 l8755 goal solve8756 solve8769
theorem solve8754 : AffineWireTree.Solves t8754 goal := AffineWireTree.combine t8754 l8754 goal solve8755 solve8780
theorem solve8753 : AffineWireTree.Solves t8753 goal := N8753.conclusion
theorem solve8752 : AffineWireTree.Solves t8752 goal := N8752.conclusion
theorem solve8751 : AffineWireTree.Solves t8751 goal := AffineWireTree.combine t8751 l8751 goal solve8752 solve8753
theorem solve8750 : AffineWireTree.Solves t8750 goal := N8750.conclusion
theorem solve8749 : AffineWireTree.Solves t8749 goal := AffineWireTree.combine t8749 l8749 goal solve8750 solve8751
theorem solve8748 : AffineWireTree.Solves t8748 goal := N8748.conclusion
theorem solve8747 : AffineWireTree.Solves t8747 goal := N8747.conclusion
theorem solve8746 : AffineWireTree.Solves t8746 goal := AffineWireTree.combine t8746 l8746 goal solve8747 solve8748
theorem solve8745 : AffineWireTree.Solves t8745 goal := N8745.conclusion
theorem solve8744 : AffineWireTree.Solves t8744 goal := AffineWireTree.combine t8744 l8744 goal solve8745 solve8746
theorem solve8743 : AffineWireTree.Solves t8743 goal := N8743.conclusion
theorem solve8742 : AffineWireTree.Solves t8742 goal := N8742.conclusion
theorem solve8741 : AffineWireTree.Solves t8741 goal := AffineWireTree.combine t8741 l8741 goal solve8742 solve8743
theorem solve8740 : AffineWireTree.Solves t8740 goal := N8740.conclusion
theorem solve8739 : AffineWireTree.Solves t8739 goal := N8739.conclusion
theorem solve8738 : AffineWireTree.Solves t8738 goal := AffineWireTree.combine t8738 l8738 goal solve8739 solve8740
theorem solve8737 : AffineWireTree.Solves t8737 goal := N8737.conclusion
theorem solve8736 : AffineWireTree.Solves t8736 goal := AffineWireTree.combine t8736 l8736 goal solve8737 solve8738
theorem solve8735 : AffineWireTree.Solves t8735 goal := N8735.conclusion
theorem solve8734 : AffineWireTree.Solves t8734 goal := N8734.conclusion
theorem solve8733 : AffineWireTree.Solves t8733 goal := N8733.conclusion
theorem solve8732 : AffineWireTree.Solves t8732 goal := AffineWireTree.combine t8732 l8732 goal solve8733 solve8734
theorem solve8731 : AffineWireTree.Solves t8731 goal := AffineWireTree.combine t8731 l8731 goal solve8732 solve8735
theorem solve8730 : AffineWireTree.Solves t8730 goal := AffineWireTree.combine t8730 l8730 goal solve8731 solve8736
theorem solve8729 : AffineWireTree.Solves t8729 goal := AffineWireTree.combine t8729 l8729 goal solve8730 solve8741
theorem solve8728 : AffineWireTree.Solves t8728 goal := AffineWireTree.combine t8728 l8728 goal solve8729 solve8744
theorem solve8727 : AffineWireTree.Solves t8727 goal := AffineWireTree.combine t8727 l8727 goal solve8728 solve8749
theorem solve8726 : AffineWireTree.Solves t8726 goal := AffineWireTree.combine t8726 l8726 goal solve8727 solve8754
theorem solve8725 : AffineWireTree.Solves t8725 goal := N8725.conclusion
theorem solve8724 : AffineWireTree.Solves t8724 goal := N8724.conclusion
theorem solve8723 : AffineWireTree.Solves t8723 goal := AffineWireTree.combine t8723 l8723 goal solve8724 solve8725
theorem solve8722 : AffineWireTree.Solves t8722 goal := N8722.conclusion
theorem solve8721 : AffineWireTree.Solves t8721 goal := N8721.conclusion
theorem solve8720 : AffineWireTree.Solves t8720 goal := AffineWireTree.combine t8720 l8720 goal solve8721 solve8722
theorem solve8719 : AffineWireTree.Solves t8719 goal := AffineWireTree.combine t8719 l8719 goal solve8720 solve8723
theorem solve8718 : AffineWireTree.Solves t8718 goal := N8718.conclusion
theorem solve8717 : AffineWireTree.Solves t8717 goal := N8717.conclusion
theorem solve8716 : AffineWireTree.Solves t8716 goal := AffineWireTree.combine t8716 l8716 goal solve8717 solve8718
theorem solve8715 : AffineWireTree.Solves t8715 goal := N8715.conclusion
theorem solve8714 : AffineWireTree.Solves t8714 goal := N8714.conclusion
theorem solve8713 : AffineWireTree.Solves t8713 goal := AffineWireTree.combine t8713 l8713 goal solve8714 solve8715
theorem solve8712 : AffineWireTree.Solves t8712 goal := N8712.conclusion
theorem solve8711 : AffineWireTree.Solves t8711 goal := AffineWireTree.combine t8711 l8711 goal solve8712 solve8713
theorem solve8710 : AffineWireTree.Solves t8710 goal := AffineWireTree.combine t8710 l8710 goal solve8711 solve8716
theorem solve8709 : AffineWireTree.Solves t8709 goal := N8709.conclusion
theorem solve8708 : AffineWireTree.Solves t8708 goal := N8708.conclusion
theorem solve8707 : AffineWireTree.Solves t8707 goal := N8707.conclusion
theorem solve8706 : AffineWireTree.Solves t8706 goal := AffineWireTree.combine t8706 l8706 goal solve8707 solve8708
theorem solve8705 : AffineWireTree.Solves t8705 goal := N8705.conclusion
theorem solve8704 : AffineWireTree.Solves t8704 goal := AffineWireTree.combine t8704 l8704 goal solve8705 solve8706
theorem solve8703 : AffineWireTree.Solves t8703 goal := AffineWireTree.combine t8703 l8703 goal solve8704 solve8709
theorem solve8702 : AffineWireTree.Solves t8702 goal := AffineWireTree.combine t8702 l8702 goal solve8703 solve8710
theorem solve8701 : AffineWireTree.Solves t8701 goal := AffineWireTree.combine t8701 l8701 goal solve8702 solve8719
theorem solve8700 : AffineWireTree.Solves t8700 goal := N8700.conclusion
theorem solve8699 : AffineWireTree.Solves t8699 goal := N8699.conclusion
theorem solve8698 : AffineWireTree.Solves t8698 goal := AffineWireTree.combine t8698 l8698 goal solve8699 solve8700
theorem solve8697 : AffineWireTree.Solves t8697 goal := N8697.conclusion
theorem solve8696 : AffineWireTree.Solves t8696 goal := AffineWireTree.combine t8696 l8696 goal solve8697 solve8698
theorem solve8695 : AffineWireTree.Solves t8695 goal := N8695.conclusion
theorem solve8694 : AffineWireTree.Solves t8694 goal := N8694.conclusion
theorem solve8693 : AffineWireTree.Solves t8693 goal := N8693.conclusion
theorem solve8692 : AffineWireTree.Solves t8692 goal := AffineWireTree.combine t8692 l8692 goal solve8693 solve8694
theorem solve8691 : AffineWireTree.Solves t8691 goal := AffineWireTree.combine t8691 l8691 goal solve8692 solve8695
theorem solve8690 : AffineWireTree.Solves t8690 goal := AffineWireTree.combine t8690 l8690 goal solve8691 solve8696
theorem solve8689 : AffineWireTree.Solves t8689 goal := N8689.conclusion
theorem solve8688 : AffineWireTree.Solves t8688 goal := N8688.conclusion
theorem solve8687 : AffineWireTree.Solves t8687 goal := AffineWireTree.combine t8687 l8687 goal solve8688 solve8689
theorem solve8686 : AffineWireTree.Solves t8686 goal := N8686.conclusion
theorem solve8685 : AffineWireTree.Solves t8685 goal := AffineWireTree.combine t8685 l8685 goal solve8686 solve8687
theorem solve8684 : AffineWireTree.Solves t8684 goal := N8684.conclusion
theorem solve8683 : AffineWireTree.Solves t8683 goal := N8683.conclusion
theorem solve8682 : AffineWireTree.Solves t8682 goal := N8682.conclusion
theorem solve8681 : AffineWireTree.Solves t8681 goal := AffineWireTree.combine t8681 l8681 goal solve8682 solve8683
theorem solve8680 : AffineWireTree.Solves t8680 goal := AffineWireTree.combine t8680 l8680 goal solve8681 solve8684
theorem solve8679 : AffineWireTree.Solves t8679 goal := AffineWireTree.combine t8679 l8679 goal solve8680 solve8685
theorem solve8678 : AffineWireTree.Solves t8678 goal := AffineWireTree.combine t8678 l8678 goal solve8679 solve8690
theorem solve8677 : AffineWireTree.Solves t8677 goal := AffineWireTree.combine t8677 l8677 goal solve8678 solve8701
theorem solve8676 : AffineWireTree.Solves t8676 goal := AffineWireTree.combine t8676 l8676 goal solve8677 solve8726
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
    have v3089 : Valid t3089 x := by
      refine push_valid 38 t1 ⟨negLinear l1, true⟩ x v1 ?_
      change 0 < evalLinear (negLinear l1) x
      rw [evalLinear_neg, e1]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e3089 : evalLinear l3089 x = signedMass w 3406 := eval_mask w 3406 l3089 (by decide +kernel)
    have v5985 : Valid t5985 x := by
      refine push_valid 38 t3089 ⟨negLinear l3089, true⟩ x v3089 ?_
      change 0 < evalLinear (negLinear l3089) x
      rw [evalLinear_neg, e3089]
      exact neg_pos.mpr (hneg 3406 (by decide))
    have e5985 : evalLinear l5985 x = signedMass w 4819 := eval_mask w 4819 l5985 (by decide +kernel)
    have v7441 : Valid t7441 x := by
      refine push_valid 38 t5985 ⟨negLinear l5985, true⟩ x v5985 ?_
      change 0 < evalLinear (negLinear l5985) x
      rw [evalLinear_neg, e5985]
      exact neg_pos.mpr (hneg 4819 (by decide))
    have e7441 : evalLinear l7441 x = signedMass w 7505 := eval_mask w 7505 l7441 (by decide +kernel)
    have v8427 : Valid t8427 x := by
      refine push_valid 38 t7441 ⟨negLinear l7441, true⟩ x v7441 ?_
      change 0 < evalLinear (negLinear l7441) x
      rw [evalLinear_neg, e7441]
      exact neg_pos.mpr (hneg 7505 (by decide))
    have e8427 : evalLinear l8427 x = signedMass w 3207 := eval_mask w 3207 l8427 (by decide +kernel)
    have v8607 : Valid t8607 x := by
      refine push_valid 38 t8427 ⟨negLinear l8427, true⟩ x v8427 ?_
      change 0 < evalLinear (negLinear l8427) x
      rw [evalLinear_neg, e8427]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e8607 : evalLinear l8607 x = signedMass w 5804 := eval_mask w 5804 l8607 (by decide +kernel)
    have v8608 : Valid t8608 x := by
      refine push_valid 38 t8607 ⟨l8607, false⟩ x v8607 ?_
      change 0 ≤ evalLinear l8607 x
      rw [e8607]
      exact hpos 5804 (by decide)
    have e8608 : evalLinear l8608 x = signedMass w 7502 := eval_mask w 7502 l8608 (by decide +kernel)
    have v8676 : Valid t8676 x := by
      refine push_valid 38 t8608 ⟨negLinear l8608, true⟩ x v8608 ?_
      change 0 < evalLinear (negLinear l8608) x
      rw [evalLinear_neg, e8608]
      exact neg_pos.mpr (hneg 7502 (by decide))
    exact solve8676 x (fun j => hw.nonneg _) (weights_mass w hw) v8676
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1.H2 := W113Vega13.PhysicalCase.solution
