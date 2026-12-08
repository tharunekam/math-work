import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1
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
def t15748 := AffineClosure.negative t12104 l12104
def l15748 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t15749 := AffineClosure.positive t15748 l15748
def l15749 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t17325 := AffineClosure.negative t15749 l15749
def l17325 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t17449 := AffineClosure.negative t17325 l17325
def l17449 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t17450 := AffineClosure.positive t17449 l17449
def l17450 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t17451 := AffineClosure.positive t17450 l17450
def l17451 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t17452 := AffineClosure.positive t17451 l17451
def l17452 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t17453 := AffineClosure.positive t17452 l17452
def l17453 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t17454 := AffineClosure.positive t17453 l17453
def t17455 := AffineClosure.negative t17453 l17453
def t17456 := AffineClosure.negative t17452 l17452
def l17456 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t17457 := AffineClosure.positive t17456 l17456
def t17458 := AffineClosure.negative t17456 l17456
def l17458 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t17459 := AffineClosure.positive t17458 l17458
def t17460 := AffineClosure.negative t17458 l17458
def t17461 := AffineClosure.negative t17451 l17451
def t17462 := AffineClosure.negative t17450 l17450
def l17462 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t17463 := AffineClosure.positive t17462 l17462
def l17463 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t17464 := AffineClosure.positive t17463 l17463
def l17464 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,1,-1,-1,1,1]
def t17465 := AffineClosure.positive t17464 l17464
def t17466 := AffineClosure.negative t17464 l17464
def l17466 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,1]
def t17467 := AffineClosure.positive t17466 l17466
def l17467 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t17468 := AffineClosure.positive t17467 l17467
def t17469 := AffineClosure.negative t17467 l17467
def l17469 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t17470 := AffineClosure.positive t17469 l17469
def l17470 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t17471 := AffineClosure.positive t17470 l17470
def t17472 := AffineClosure.negative t17470 l17470
def t17473 := AffineClosure.negative t17469 l17469
def l17473 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t17474 := AffineClosure.positive t17473 l17473
def t17475 := AffineClosure.negative t17473 l17473
def l17475 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t17476 := AffineClosure.positive t17475 l17475
def l17476 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t17477 := AffineClosure.positive t17476 l17476
def t17478 := AffineClosure.negative t17476 l17476
def l17478 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t17479 := AffineClosure.positive t17478 l17478
def t17480 := AffineClosure.negative t17478 l17478
def t17481 := AffineClosure.negative t17475 l17475
def l17481 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t17482 := AffineClosure.positive t17481 l17481
def t17483 := AffineClosure.negative t17481 l17481
def t17484 := AffineClosure.negative t17466 l17466
def l17484 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t17485 := AffineClosure.positive t17484 l17484
def t17486 := AffineClosure.negative t17484 l17484
def l17486 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t17487 := AffineClosure.positive t17486 l17486
def t17488 := AffineClosure.negative t17486 l17486
def l17488 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t17489 := AffineClosure.positive t17488 l17488
def l17489 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t17490 := AffineClosure.positive t17489 l17489
def t17491 := AffineClosure.negative t17489 l17489
def t17492 := AffineClosure.negative t17488 l17488
def t17493 := AffineClosure.negative t17463 l17463
def l17493 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t17494 := AffineClosure.positive t17493 l17493
def t17495 := AffineClosure.negative t17493 l17493
def l17495 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t17496 := AffineClosure.positive t17495 l17495
def t17497 := AffineClosure.negative t17495 l17495
def l17497 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t17498 := AffineClosure.positive t17497 l17497
def t17499 := AffineClosure.negative t17497 l17497
def t17500 := AffineClosure.negative t17462 l17462
def t17501 := AffineClosure.negative t17449 l17449
def l17501 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t17502 := AffineClosure.positive t17501 l17501
def l17502 : Linear 13 := ![-1,1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t17503 := AffineClosure.positive t17502 l17502
def t17504 := AffineClosure.negative t17502 l17502
def t17505 := AffineClosure.negative t17501 l17501
def l17505 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t17506 := AffineClosure.positive t17505 l17505
def t17507 := AffineClosure.negative t17505 l17505
def l17507 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t17508 := AffineClosure.positive t17507 l17507
def t17509 := AffineClosure.negative t17507 l17507
def l17509 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,1]
def t17510 := AffineClosure.positive t17509 l17509
def t17511 := AffineClosure.negative t17509 l17509
end W113Vega13.C00

namespace W113Vega13.C00.N17454
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17454
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17454.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x71d63942e76d4ed4da98,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020134020104]⟩,⟨2,0x70a2c78af45fc727ba38,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x749e6b11956676a6b790,0x1001020111000,[.raw 2 0x1f7f57f 21 0x136023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x2f7979a9bc0392a60e50,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x67ae36400d1585c7af68,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020130020204]⟩,⟨2,0x2407078806ec1743519c,0x100102111000,[.raw 2 0x37df57f 8 0x13002012b020204]⟩,⟨2,0x8da561c7f5cc77b33f8,0x110101020011,[.raw 2 0x35ddff5 8 0x132022404013402]⟩,⟨2,0x5bcdddd37dadfcc4914c,0x100101211000,[.raw 2 0x37ddd7f 10 0x13002012b0222020206]⟩,⟨2,0x207d5d98b8ce7384b690,0x1001010200111,[.raw 2 0x1f77fd5 23 0x12e020c0405360a30052f052b0420021d021602100f11]⟩,⟨2,0x274303b84a5750bb0fa4,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013602]⟩,⟨2,0x55727a6dfa97dc167b4,0x1001120111000,[.raw 2 0x1f5f57f 24 0x2ac367d33012a042902ac240a1d32183214039011012d02]⟩,⟨2,0x3283b7e6872638d83a30,0x111001020011,[.raw 2 0x357dff5 8 0x132020134022404]⟩,⟨2,0x3464dcef187c28ee2178,0x100101210000,[.raw 2 0x37dddff 22 0x13102012a01290128012701261421141a461601af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17454.length) := [(0x1b19469d7447c89a9b988,13,36),(0xf2f80090b2e4131729c,13,46),(0xea40ecbdae277f545210,13,51),(0xc5e9a88b13b47976ee2a,13,53),(0x19fddf87c1e5ed440f48,14,16),(0x39266af8bce18159758,14,31),(0xfcaa5b63bcffe7c9704,14,39),(0x95d439a80750ec09c690,14,43),(0x2f7f75579bd9cb9cb1ea,14,53),(0x15ed9d4e333c7576c3b0,16,18),(0x684a5161c617a791c9a0,16,22),(0x1b60328299228053d6f0,16,25),(0x8b0e8a17345b4455d5e8,16,31),(0x214de5eb7f99b8aad80,16,39),(0x19f7ae64274c2f0a514c,16,43),(0x54d98ad4a2921adfa05c,16,53),(0x19b0a355d46962127830,17,33),(0x137adc2f1644c3459edc0,17,49),(0x147bb1a1007e24c42f40,17,53),(0x45dffe7bf336003d5378,18,33),(0x22e6fef677369a2b00c4,18,49),(0xb3f727f4d646f405bd90,18,54),(0x1e9e05a08f0c6427e6a8,20,20),(0x7e62230537a0a5a39310,20,46),(0x53caf129676c686f4a8,21,34),(0x73f34e42fb5ddcbb1844,21,46),(0xa9d251241ba789a3af0,22,22),(0x58d1963c4744631a1fa8,22,34),(0x7e5598d0d01d2d32eeb8,22,36),(0xb641bf57738610109b7c,22,47),(0x3a5d12e2ee843477016c,22,54),(0x7499480085e3a7c39aa8,24,24),(0x12a7638c034994868d8c,24,39),(0x1647a49f64db3bf4b9e8,24,46),(0x1a632faa455a0db4a15be,24,53),(0x19c4658677d51325978c,24,54),(0x5c0576dee4dd0d92f4ec,25,46),(0x3e1460ad51f31497e320,26,46),(0x1fd0dbeb52a89761c099e,26,53),(0x68b9a3cb636d5d427380,26,54),(0xac46c13ab17a1600970,28,36),(0x1457e0d8a74cc8cf6c8c0,29,36),(0xb574bf5a666465dc520,29,39),(0x14ba308d088a5f30694,29,42),(0x8b01ff0969a6a1c70064,29,43),(0x1a925661e7529d6a9b68,29,46),(0x4da47fd9eba4b171f13c,29,47),(0xe8012559499728fcdf98,29,49),(0x8d8ee66d289f79c0cdb0,29,51),(0x9ee71aa47aa39c35a0,31,39),(0x48b9477df2c656c9c4ea,31,53),(0x25c88f84e159b25a2c70,31,54),(0x5503854ee00dacba1dc0,32,34),(0x6f35923a5b6a16efa5cc,32,46),(0x35aaf1c6424c70f5e1cc,32,48),(0x56715c0af09638959000,32,51),(0x7df7e886a66ad95d768,33,39),(0x862ef4c03cf570d41f18,33,48),(0x5a336dc76cc9e9ba5170,33,51),(0x2e8992cdc767a6a5911c,33,53),(0x6305222701d2c81f3580,36,38),(0x4a89300e786a7be842,39,39),(0x16079d5dd3bb362f278a,39,47),(0x2e998274586b9557761a,39,49),(0x55eb0c5969d19483506,39,51),(0x10d8e7801e4aec87f11c,39,53),(0x56a7205471ba7172334,40,43),(0x310613d41cf2ac2ae10,40,47),(0x1e4ca64018982e2b5928,40,54),(0xf32c91205128e6209fe,42,43),(0x155ec7afc5e7dc717ddc,42,47),(0xf2904a81db6a8fce7c6c,43,43),(0x6b941a2f836c2b2e45d2,43,47),(0x5f69084d8e9ea5474023,44,53),(0x1c58014dfee44c0389c74,45,51),(0x24174d30f10b1f7ee3b22,46,52),(0xf2045e03f9248ff48b10,47,47),(0x9e8be954ce73e121eb7a,49,51),(0x8299f6a85db47d0df629,53,53)]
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
theorem conclusion : AffineWireTree.Solves t17454 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17454

namespace W113Vega13.C00.N17455
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17455.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x36d9a,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020134020104]⟩,⟨2,0x332d7,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,19324,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,6382,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,87285,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013602]⟩,⟨2,43379,0x111001020011,[.raw 2 0x357dff5 8 0x132020134022404]⟩,⟨2,0x3e12e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020130020204]⟩,⟨2,27084,0x100102111100,[.raw 2 0x37df55f 8 0x130020204012b02]⟩,⟨2,4060,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,21273,0x100102111000,[.raw 2 0x37df57f 8 0x13002012b020204]⟩,⟨2,0x1910e,0x100101210000,[.raw 2 0x37dddff 22 0x13102012a01290128012701261421141a461601af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17455.length) := [(1983,0,0),(4123,0,1),(3340,0,2),(3196,0,3),(3660,0,4),(3455,0,5),(4102,0,6),(3248,0,7),(2826,0,8),(4243,0,9),(3308,0,10),(3846,0,11),(3660,0,12),(2050,1,1),(3356,1,2),(3055,1,3),(3371,1,4),(3227,1,5),(4203,1,6),(3170,1,7),(3338,1,8),(3684,1,9),(4035,1,10),(3877,1,11),(0x25726a,1,12),(0x1963c,1,16),(41256,1,39),(0x3372e9,1,51),(2235,2,2),(4166,2,3),(3171,2,4),(3930,2,5),(3068,2,6),(3380,2,7),(4343,2,8),(2721,2,9),(4339,2,10),(3509,2,11),(3006,2,12),(90771,2,16),(2054,3,3),(3263,3,4),(3856,3,5),(3060,3,6),(3869,3,7),(4540,3,8),(2770,3,9),(4309,3,10),(3411,3,11),(3359,3,12),(28071,3,14),(0x94e77,3,15),(0x8358e,3,22),(0x2f6e1,3,33),(4767,3,40),(0x14606e,3,45),(0xc6ff8,3,47),(0x22a098,3,50),(0x3d03c,3,52),(1768,4,4),(3422,4,5),(3764,4,6),(4073,4,7),(3683,4,8),(3680,4,9),(3756,4,10),(3468,4,11),(3979,4,12),(1842,5,5),(3251,5,6),(3804,5,7),(4289,5,8),(2935,5,9),(4134,5,10),(3420,5,11),(3428,5,12),(2147,6,6),(3284,6,7),(2870,6,8),(4297,6,9),(3334,6,10),(3930,6,11),(3696,6,12),(2135,7,7),(3744,7,8),(3746,7,9),(2921,7,10),(3351,7,11),(4199,7,12),(0xcb6f8,7,53),(1996,8,8),(3391,8,9),(3141,8,10),(3438,8,11),(3657,8,12),(1914,9,9),(3973,9,10),(3708,9,11),(3748,9,12),(0x6bfe7,9,49),(1454,10,10),(3860,10,11),(3305,10,12),(1908,11,11),(3435,11,12),(0x58b28,11,43),(0x2bb5e,11,53),(2067,12,12),(0x86797,12,13),(9660,13,39),(0x35b3f,13,43),(0x3a70b,13,46),(0x44f81,13,53),(44588,14,29),(38807,15,53),(3561,16,33),(11372,16,35),(0x78904,16,36),(0x18b5b,16,43),(96819,16,45),(0x42bcc,16,46),(76401,16,52),(49574,20,31),(0x4f009,20,36),(0x57ed6,20,49),(0x217dd,22,48),(45161,24,36),(6490,24,39),(0x1bfc6,24,49),(16411,29,31),(1885,29,39),(49315,29,43),(99747,29,48),(0x7849e,29,49),(0x288fd,31,43),(0x4d7d3,31,47),(0x3b66e,32,46),(0x3fcc2,32,48),(0x6a384,32,49),(0x45be5,32,51),(19715,33,36),(8150,33,39),(15926,33,46),(69024,33,51),(0x13f265,34,45),(55753,34,49),(0x3931a,34,53),(14534,36,39),(0x43deb3,36,50),(0x1ea915,36,52),(0xee1ce,43,46),(57547,43,50),(36889,43,53),(0xa0371,45,54),(0x142104,46,50),(0x22952e,46,52),(0xb715a,47,53),(0x88b98,49,51),(0xcce91,49,54),(0x37b25,50,51),(0x18fe7e,51,52),(0x5ed92,51,53),(0x13703b,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(42973,![2,-1,-4,0,2,2,-3,2,-1,-1,1,1,1]),(44108,![4,0,3,0,0,2,1,-3,-4,-4,1,-1,-2]),(2584,![5,-20,-7,-1,-11,-18,8,-2,5,1,40,15,-17]),(1521,![14,20,26,3,-11,2,2,-40,-8,-10,17,10,-34]),(39543,![2,0,-2,0,0,4,-1,1,-3,-2,1,-2,-1]),(2486,![9,-13,-13,-17,-16,-17,9,12,21,-19,40,-2,-4]),(459,![34,25,-39,-40,10,-28,40,-12,-37,32,-8,14,6])]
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
theorem conclusion : AffineWireTree.Solves t17455 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17455

namespace W113Vega13.C00.N17457
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17457.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1a99a,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020134020104]⟩,⟨2,0x3b0c6,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,54140,0x110101020011,[.raw 2 0x35ddff5 8 0x132022404013402]⟩,⟨2,77869,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020130020204]⟩,⟨2,66850,0x100102111100,[.raw 2 0x37df55f 8 0x130020204012b02]⟩,⟨2,50727,0x1001010111200,[.raw 2 0x1f7757f 10 0x134020136012f012e06]⟩,⟨2,97344,0x1020110101100,[.raw 2 0x1fd775f 8 0x135020c04013202]⟩,⟨2,0x18f16,0x121001010011,[.raw 2 0x377ddf5 8 0x132020135020c04]⟩,⟨2,40335,0x100102111000,[.raw 2 0x37df57f 8 0x13002012b020204]⟩,⟨2,9672,0x100101210000,[.raw 2 0x37dddff 22 0x13102012a01290128012701261421141a461601af11]⟩,⟨2,31773,0x100101211000,[.raw 2 0x37ddd7f 10 0x13002012b0222020206]⟩,⟨2,12022,0x1012110001,[.raw 2 0x3f775fd 14 0x1340130012f012e012b0a013602]⟩,⟨2,9490,0x1000110121100,[.raw 2 0x1fd775f 8 0x134022404013202]⟩,⟨2,45270,0x1010110201,[.raw 2 0x3f775fd 10 0x134012f012e06013602]⟩,⟨2,51528,0x100102110000,[.raw 2 0x37df5ff 10 0x13102012b0203020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17457.length) := [(6500,0,0),(13430,0,1),(12841,0,2),(13099,0,3),(13491,0,4),(12856,0,5),(13146,0,6),(13553,0,7),(13385,0,8),(13420,0,9),(13150,0,10),(13497,0,11),(13181,0,12),(6531,1,1),(13545,1,2),(13301,1,3),(12879,1,4),(13672,1,5),(13260,1,6),(12969,1,7),(13067,1,8),(13052,1,9),(13236,1,10),(12923,1,11),(12889,1,12),(0x62a75,1,51),(6679,2,2),(13348,2,3),(12866,2,4),(13463,2,5),(13197,2,6),(13682,2,7),(13234,2,8),(13227,2,9),(13095,2,10),(13232,2,11),(12740,2,12),(6664,3,3),(13062,3,4),(13412,3,5),(13222,3,6),(13314,3,7),(13229,3,8),(13180,3,9),(13217,3,10),(13210,3,11),(13066,3,12),(0x2c0265,3,34),(0x1081c6,3,35),(0x31863d,3,52),(6743,4,4),(12959,4,5),(13183,4,6),(12710,4,7),(13439,4,8),(13434,4,9),(13595,4,10),(13218,4,11),(13680,4,12),(6783,5,5),(13224,5,6),(13867,5,7),(13057,5,8),(13174,5,9),(12874,5,10),(13232,5,11),(12557,5,12),(6604,6,6),(13307,6,7),(13279,6,8),(13244,6,9),(13188,6,10),(13217,6,11),(13131,6,12),(6411,7,7),(12984,7,8),(12995,7,9),(13327,7,10),(12821,7,11),(12880,7,12),(6637,8,8),(13167,8,9),(13271,8,10),(13308,8,11),(13682,8,12),(6613,9,9),(13268,9,10),(13190,9,11),(13543,9,12),(6550,10,10),(13429,10,11),(13705,10,12),(6525,11,11),(13393,11,12),(0x4ba55,11,33),(0x8d554,11,36),(0xfa257,11,45),(0xf0b86,11,52),(0x90316,11,54),(7115,12,12),(0x7c6ab,12,45),(0x637a8,12,50),(0x41712f,12,52),(0x42483,12,53),(0x2ccc1,13,43),(0x8d71e,13,51),(34889,14,36),(90834,14,43),(47806,16,43),(18400,16,54),(0x1e546,17,49),(65614,18,53),(77742,20,49),(75997,21,49),(0x1c8ab,23,49),(699,24,39),(0x2b1ae,24,43),(0xea4dd,24,49),(0x67eb5,24,51),(0x20cb4,24,54),(8542,26,48),(77215,27,49),(52705,28,49),(0x2c4c9,29,43),(0x811cd,29,49),(56906,29,54),(19171,30,54),(0x1ca25,31,43),(0x29c76,31,54),(45834,32,54),(0x3f856,33,46),(0x68e8a,33,49),(0xa261b,33,51),(0x52462,33,54),(0x1124ee,34,36),(0xceb62,34,45),(0xab4b6,34,48),(0x40b8cf,35,36),(71049,35,45),(0x83426,35,46),(0x1e5054,35,48),(37150,36,39),(0x8327a,36,50),(8632,39,43),(18140,39,49),(9961,39,54),(43912,43,43),(0x6c215,43,45),(17757,43,53),(59467,46,46),(0x19cec8,46,50),(0x2c854f,46,52),(0x110170,46,53),(7412,47,47),(0x121d02,47,53),(0x56310,48,51),(0x223b6,48,54),(0x1372c1,50,51),(0x102bdd,51,52),(0xb17da,51,53),(0x5dd9c,52,52),(0x8b48b,53,53),(0xf81cd,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(249,![30,-26,16,0,-13,21,4,-40,-7,-11,14,-21,3]),(507,![19,5,27,9,32,0,12,7,-36,-30,-40,17,28]),(28175,![2,-3,-2,0,-1,0,0,4,0,-4,3,2,0]),(215,![6,-14,-18,-7,23,-27,-3,-16,14,9,14,7,40])]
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
theorem conclusion : AffineWireTree.Solves t17457 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17457

namespace W113Vega13.C00.N17459
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17459
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17459.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4224a,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020134020104]⟩,⟨2,0x18bb4,0x1001010121100,[.raw 2 0x1f7775f 8 0x13402012f020104]⟩,⟨2,53948,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x18d72,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1b2f5,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,98894,0x121001010011,[.raw 2 0x377ddf5 8 0x132020135020c04]⟩,⟨2,7143,0x1020110101100,[.raw 2 0x1fd775f 8 0x135020c04013202]⟩,⟨2,30658,0x100101211000,[.raw 2 0x37ddd7f 10 0x13002012b0222020206]⟩,⟨2,70775,0x100102111000,[.raw 2 0x37df57f 8 0x13002012b020204]⟩,⟨2,48316,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,5568,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,46833,0x100101210000,[.raw 2 0x37dddff 22 0x13102012a01290128012701261421141a461601af11]⟩,⟨2,52550,0x1101001210001,[.raw 2 0x177ddfd 19 0x13701330131012e0223060c020d0135020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17459.length) := [(4190,0,0),(11063,0,1),(9711,0,2),(9382,0,3),(9046,0,4),(10321,0,5),(9289,0,6),(10373,0,7),(10591,0,8),(10594,0,9),(8767,0,10),(9128,0,11),(9318,0,12),(3263,1,1),(9830,1,2),(10939,1,3),(9693,1,4),(9373,1,5),(9622,1,6),(9113,1,7),(9550,1,8),(8678,1,9),(11746,1,10),(9611,1,11),(0x4095cc,1,12),(0x12dfe9,1,46),(0x22b3aa,1,51),(4460,2,2),(10353,2,3),(10465,2,4),(10001,2,5),(8944,2,6),(10927,2,7),(9742,2,8),(9482,2,9),(8538,2,10),(10129,2,11),(10678,2,12),(4681,3,3),(9562,3,4),(10660,3,5),(9173,3,6),(9744,3,7),(9742,3,8),(9372,3,9),(8999,3,10),(9230,3,11),(9299,3,12),(0x6b84a,3,15),(0x24650f,3,36),(79940,3,45),(0x203be,3,52),(0x2c17c,3,53),(4325,4,4),(10299,4,5),(9249,4,6),(9981,4,7),(10089,4,8),(9592,4,9),(10285,4,10),(9060,4,11),(7856,4,12),(4806,5,5),(9646,5,6),(9194,5,7),(10059,5,8),(8950,5,9),(9531,5,10),(10100,5,11),(10781,5,12),(4775,6,6),(10254,6,7),(10348,6,8),(10239,6,9),(10080,6,10),(9343,6,11),(9497,6,12),(4725,7,7),(8711,7,8),(8958,7,9),(10211,7,10),(10256,7,11),(9077,7,12),(4010,8,8),(10004,8,9),(9966,8,10),(10281,8,11),(9457,8,12),(4583,9,9),(11260,9,10),(9697,9,11),(10252,9,12),(3999,10,10),(9797,10,11),(11262,10,12),(4320,11,11),(8605,11,12),(0xdb85e,11,43),(0x3ba9f,11,45),(3301,12,12),(0x6abea,12,33),(0x24a93b,12,36),(0x374dc,12,43),(0x7b865,12,45),(0x1606a6,12,51),(0x447893,12,52),(0x11bd42,12,54),(42478,13,51),(0x213c7,16,33),(0x1e070,16,36),(19928,16,51),(0x21d0c,16,52),(0x46f03,17,49),(0x64afc,22,49),(2785,24,43),(0x7eae2,24,48),(61726,24,49),(0x34154,26,43),(0x1c7f2,26,49),(0x5f55b,29,43),(0x5d4e2,29,49),(0x1d0b5,31,55),(0x43541,32,49),(46336,32,51),(0x30c3c,33,46),(0x1e797,33,48),(0x4c646,33,49),(0x2d507,33,51),(0x13ed38,34,36),(0x368bd,34,43),(0x431c7,34,49),(0x205fa,36,39),(0x73f11,36,52),(0xaa625,36,53),(0x2358ea,36,55),(392,39,54),(0x4a5c2,43,47),(98618,43,54),(48306,43,55),(0x2a774,45,51),(0x25fa4,45,54),(0x1b502,46,49),(0x2d3b52,46,52),(0x8a561,48,48),(0x2a8c0,48,51),(0x9082e,48,54),(36158,48,55),(0x4ff0c,49,50),(47429,49,51),(0x1d2e3a,50,51),(0x1cec79,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(97,![15,-5,6,-1,-20,22,6,-40,5,4,16,-18,0]),(1275,![7,16,-9,-40,-3,5,0,9,-6,-9,2,-11,10]),(171,![2,-40,-34,-1,-18,0,-9,15,10,4,34,-14,-11]),(157,![22,-40,33,2,-12,5,13,-36,-3,-17,29,-29,-19]),(191,![17,2,40,8,15,9,1,13,-26,-31,-34,21,5]),(23508,![3,4,-1,0,0,1,0,-3,-1,0,0,0,-2]),(5643,![1,0,-1,1,1,-4,1,-1,2,-2,3,4,2]),(38,![15,10,-22,3,40,-3,-17,31,-26,-12,-29,25,22]),(8032,![4,-1,-3,1,1,1,-3,-2,-1,-2,4,-1,-3]),(521,![40,-8,-35,6,12,11,-30,-19,-8,-18,40,-11,-32]),(15292,![1,3,-2,-2,0,2,-1,-2,2,1,-2,-4,2]),(2025,![2,-13,-33,-40,-8,-20,19,18,-4,20,19,-2,11]),(241,![5,-11,1,9,6,-25,-4,0,40,-29,14,4,31]),(939,![23,-25,24,7,-13,3,5,-27,-20,-20,40,14,-33]),(87,![2,40,19,-8,-5,6,18,-23,-13,-5,-13,10,6]),(874,![30,-18,-13,12,33,-16,12,-1,-26,-12,-8,27,40]),(15270,![2,1,-3,-4,0,-3,1,-2,2,1,3,0,0])]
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
theorem conclusion : AffineWireTree.Solves t17459 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17459

namespace W113Vega13.C00.N17460
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17460
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17460.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,16525,0x110201010001,[.raw 2 0x35fddfd 8 0x12f020137020904]⟩,⟨2,0x282f9,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x21500,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020134020104]⟩,⟨2,93896,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0x20672,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,91080,0x1001010121100,[.raw 2 0x1f7775f 8 0x13402012f020104]⟩,⟨2,38880,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,63293,0x1020110101100,[.raw 2 0x1fd775f 8 0x135020c04013202]⟩,⟨2,46317,0x121001010011,[.raw 2 0x377ddf5 8 0x132020135020c04]⟩,⟨2,1758,0x1121001010011,[.raw 2 0x177ddf5 8 0x132020c04013502]⟩,⟨2,32909,0x1101001210011,[.raw 2 0x177ddf5 12 0x1320130012e040c08013502]⟩,⟨2,62340,0x100102111000,[.raw 2 0x37df57f 8 0x13002012b020204]⟩,⟨2,39096,0x100101211000,[.raw 2 0x37ddd7f 10 0x13002012b0222020206]⟩,⟨2,70032,0x100101210000,[.raw 2 0x37dddff 22 0x13102012a01290128012701261421141a461601af11]⟩,⟨2,10103,0x1000110121100,[.raw 2 0x1fd775f 10 0x1370134012f06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17460.length) := [(3495,0,0),(6410,0,1),(7009,0,2),(7001,0,3),(6920,0,4),(6588,0,5),(6817,0,6),(5548,0,7),(6638,0,8),(6037,0,9),(6350,0,10),(6326,0,11),(6776,0,12),(2937,1,1),(6131,1,2),(6971,1,3),(6884,1,4),(6176,1,5),(6865,1,6),(6670,1,7),(6866,1,8),(6503,1,9),(6214,1,10),(6326,1,11),(7072,1,12),(0x25db4,1,14),(0x1e9fc,1,46),(0x727dc,1,51),(4134,2,2),(6726,2,3),(6501,2,4),(7491,2,5),(6692,2,6),(5461,2,7),(5387,2,8),(5960,2,9),(6517,2,10),(6369,2,11),(6149,2,12),(2961,3,3),(6419,3,4),(6449,3,5),(6824,3,6),(6359,3,7),(6421,3,8),(5932,3,9),(6573,3,10),(6465,3,11),(0x17d83d,3,12),(0x53519,3,48),(0x81b1b,3,51),(3435,4,4),(6290,4,5),(6785,4,6),(6294,4,7),(6528,4,8),(6067,4,9),(6342,4,10),(6538,4,11),(7012,4,12),(0xb75e7,4,51),(3581,5,5),(6521,5,6),(6282,5,7),(5758,5,8),(6357,5,9),(6590,5,10),(6420,5,11),(6202,5,12),(3247,6,6),(5879,6,7),(6683,6,8),(6306,6,9),(6453,6,10),(6529,6,11),(6511,6,12),(4009,7,7),(6572,7,8),(7507,7,9),(6558,7,10),(6984,7,11),(5834,7,12),(3887,8,8),(6523,8,9),(6598,8,10),(6406,8,11),(7180,8,12),(3483,9,9),(6753,9,10),(6619,9,11),(6407,9,12),(0x1b79c8,9,49),(3325,10,10),(6442,10,11),(6326,10,12),(3251,11,11),(0x659e6,11,12),(0x57b4c,11,32),(0x71d8a,11,33),(0x2dca6,11,55),(3335,12,12),(0xb0c6a,12,13),(0x9b91b,12,45),(0x1e53a,12,51),(0x221335,12,52),(0x1941d5,12,54),(92318,13,14),(0x429da,13,51),(0x284f4,13,55),(36453,14,14),(97738,14,43),(0x5a0c2,14,52),(0x18e33,14,55),(0x1fdfb,15,51),(40963,15,55),(0x3be99,16,43),(0x25539,17,49),(0x811ac,17,55),(4884,20,51),(65268,21,49),(0x19573,24,43),(23269,24,48),(0x2b10c,24,49),(52121,24,51),(61052,25,49),(66776,26,49),(0x5a54c,26,55),(57300,27,49),(15866,28,49),(0x1ed00,29,36),(0x5ab0b,29,43),(0x51a4f,29,49),(0x42989,32,49),(12934,32,51),(58353,33,48),(0x74890,34,55),(0x35757,35,45),(34195,35,46),(0xd064f,35,52),(0xb1d02,35,54),(0x68f42,35,55),(61691,36,39),(3116,39,47),(0x3f445,43,43),(0x26421,43,47),(0x68089,43,54),(0x2b8a9,45,46),(1489,46,49),(0xb6c22,46,50),(0x1516ad,46,52),(1316,47,47),(0x650ca,48,51),(0x1db220,50,51),(0x9243b,50,55),(0x11e444,51,52),(42893,52,52),(0x7fbef,52,54),(0xb16de,52,55),(0x7f5f1,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(835,![19,-5,40,7,5,18,9,-35,-20,-20,-2,-6,0]),(428,![1,20,-1,11,40,-8,3,27,-39,-11,-34,20,10]),(45289,![3,-2,-3,2,0,2,-3,1,-1,-4,3,1,0]),(283,![5,40,0,-3,-1,3,-18,-13,3,3,6,13,-22]),(163,![22,18,-22,13,20,-25,16,-30,40,-19,-8,-5,33]),(260,![12,15,3,-40,-15,-4,9,12,-9,-17,9,-3,18])]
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
theorem conclusion : AffineWireTree.Solves t17460 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17460

namespace W113Vega13.C00.N17461
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17461
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17461.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x56c4e,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x1f780,0x110201000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,93689,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x49a5e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1b07e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,9630,0x100101211000,[.raw 2 0x37ddd7f 10 0x13002012b0222020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17461.length) := [(11888,0,0),(24037,0,1),(23897,0,2),(24185,0,3),(23792,0,4),(24147,0,5),(24290,0,6),(25216,0,7),(24790,0,8),(24321,0,9),(24681,0,10),(23934,0,11),(24493,0,12),(11904,1,1),(24479,1,2),(24335,1,3),(24837,1,4),(24391,1,5),(23845,1,6),(24029,1,7),(24935,1,8),(24100,1,9),(24153,1,10),(0xde50b,1,11),(24152,1,12),(12461,2,2),(0x471d9b,2,3),(24205,2,4),(24146,2,5),(24604,2,6),(23583,2,7),(24550,2,8),(24423,2,9),(24035,2,10),(24332,2,11),(24293,2,12),(0x208307,2,48),(11599,3,3),(24278,3,4),(24320,3,5),(24396,3,6),(24151,3,7),(24487,3,8),(24165,3,9),(24269,3,10),(24352,3,11),(0x494fcd,3,12),(2378,3,15),(0x2b34f,3,26),(0xc8393,3,32),(0x3a9c14,3,34),(0x59f1e9,3,35),(0x18f220,3,50),(12073,4,4),(23755,4,5),(24341,4,6),(23923,4,7),(25340,4,8),(24194,4,9),(24614,4,10),(24526,4,11),(23844,4,12),(0x14e48c,4,52),(11737,5,5),(24818,5,6),(24875,5,7),(24550,5,8),(24649,5,9),(24657,5,10),(24319,5,11),(24044,5,12),(12089,6,6),(24193,6,7),(23915,6,8),(24122,6,9),(24197,6,10),(24092,6,11),(24459,6,12),(12899,7,7),(22343,7,8),(24503,7,9),(24275,7,10),(24065,7,11),(25207,7,12),(12270,8,8),(23878,8,9),(23647,8,10),(24672,8,11),(23657,8,12),(12109,9,9),(24307,9,10),(24280,9,11),(24492,9,12),(11951,10,10),(24178,10,11),(24714,10,12),(0x1a3cf,10,45),(0x3abe5,10,52),(12186,11,11),(24492,11,12),(0x5b135,11,24),(0x1d5a2,11,26),(0x2b41d,11,33),(0x941e3,11,43),(0x76d23,11,50),(12126,12,12),(0x11ec71,12,13),(0x1ee0e,12,24),(0x85759,12,34),(0x2097dc,12,46),(0x1f3c93,12,50),(0x9ffaf,12,51),(79898,13,14),(0x66950,13,43),(46700,13,46),(0x49b11,13,51),(83746,14,16),(21650,14,24),(7045,15,39),(44073,15,52),(3775,16,22),(12981,16,32),(33782,16,43),(0x33106,16,47),(0x3bba8,17,49),(0x9ae27,22,45),(0x5f090,22,49),(42877,24,32),(0x1319b8,24,35),(29509,24,38),(3132,24,39),(0x195cf,24,47),(0x342d6,24,48),(0x1b6b3,24,49),(86103,24,50),(0x5ed0e,29,49),(22659,31,47),(0x35bdb,32,46),(0x7e7ad,32,48),(0x15808a,32,52),(1848,33,39),(0x1e886,33,48),(38164,33,51),(0x14871b,34,45),(0x3780f,34,48),(0x51f08,35,45),(0x692e0,35,46),(0x109b6d,36,50),(0x4047c,36,52),(2216,38,45),(23768,38,46),(7041,39,45),(2293,39,47),(0x294bc,43,45),(0x7a8c8,43,52),(0x6d3a8,45,50),(0x83d49,45,52),(34438,46,49),(0x20b7fb,46,50),(0x1aad4,47,49),(0x7e0be,47,52),(0x249ac7,48,50),(66146,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2871,![0,3,3,0,2,-1,1,-4,-1,0,-3,1,2]),(581,![4,1,-3,0,1,3,-3,-1,-1,-4,0,-1,2]),(2821,![4,7,-40,0,0,-5,-10,25,11,0,4,-6,8]),(343,![0,18,4,0,26,-9,-16,2,-19,19,-15,40,33]),(1508,![3,23,-2,0,-20,40,-12,-1,-33,-11,3,-13,14]),(743,![2,31,-40,-2,10,-9,6,-4,1,19,-29,-4,37]),(608,![28,-4,17,5,27,23,-9,-28,-40,-5,-22,10,5]),(611,![9,-11,-5,-3,-20,9,6,40,-38,7,8,-7,18]),(562,![27,37,5,-5,-13,-40,33,-6,-25,15,11,27,-35]),(2281,![1,2,3,40,-1,-6,-3,3,0,5,2,-1,3])]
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
theorem conclusion : AffineWireTree.Solves t17461 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17461

namespace W113Vega13.C00.N17465
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17465
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17465.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2bd7d,0x120101010001,[.raw 2 0x37dddfd 10 0x12f0201330209020306]⟩,⟨2,0x2b266,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,64390,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,54262,0x1001010121110,[.raw 2 0x1f77757 8 0x134020104012f02]⟩,⟨2,0x19327,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020130020204]⟩,⟨2,0x1d5fa,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,7236,0x100102111100,[.raw 2 0x37df55f 8 0x130020204012b02]⟩,⟨2,0x1a681,0x1001010121100,[.raw 2 0x1f7775f 8 0x134020132022404]⟩,⟨2,30998,0x101101210000,[.raw 2 0x375ddff 12 0x13102090401330203020006]⟩,⟨2,14020,0x111001020011,[.raw 2 0x357dff5 8 0x132020134022404]⟩,⟨2,23870,0x1000110121100,[.raw 2 0x1fd775f 8 0x134022404013202]⟩,⟨2,1594,0x100101210000,[.raw 2 0x37dddff 22 0x13102012a01290128012701261421141a461601af11]⟩,⟨2,29231,0x1011010200111,[.raw 2 0x1d77fd5 30 0x23352333232f052e012a3c220c1d0a1a0e181c161a15021301a519013002]⟩,⟨2,77066,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013002]⟩,⟨2,9327,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17465.length) := [(33881,0,0),(66985,0,1),(66018,0,2),(66483,0,3),(67137,0,4),(65857,0,5),(66584,0,6),(65973,0,7),(66805,0,8),(66519,0,9),(67281,0,10),(66976,0,11),(65758,0,12),(0x9f33f,0,48),(33619,1,1),(66463,1,2),(66754,1,3),(66031,1,4),(66101,1,5),(67029,1,6),(65988,1,7),(67008,1,8),(66549,1,9),(67758,1,10),(67379,1,11),(65902,1,12),(33123,2,2),(66733,2,3),(66645,2,4),(66818,2,5),(66218,2,6),(67627,2,7),(67022,2,8),(67177,2,9),(66307,2,10),(66472,2,11),(66769,2,12),(0x18e4e,2,48),(33341,3,3),(66422,3,4),(66708,3,5),(66759,3,6),(66725,3,7),(66709,3,8),(66725,3,9),(66718,3,10),(66727,3,11),(66721,3,12),(0x6b330,3,13),(0x31293,3,33),(58252,3,38),(37190,3,40),(0x29bc08,3,50),(33704,4,4),(66753,4,5),(66172,4,6),(66872,4,7),(66473,4,8),(66339,4,9),(66341,4,10),(66149,4,11),(66579,4,12),(33646,5,5),(66274,5,6),(67691,5,7),(66634,5,8),(66936,5,9),(65825,5,10),(66111,5,11),(67336,5,12),(33357,6,6),(66663,6,7),(67115,6,8),(66884,6,9),(67369,6,10),(67144,6,11),(66099,6,12),(33552,7,7),(66053,7,8),(66478,7,9),(65456,7,10),(65899,7,11),(67890,7,12),(33177,8,8),(66511,8,9),(66730,8,10),(66835,8,11),(66885,8,12),(33182,9,9),(66777,9,10),(66629,9,11),(66864,9,12),(33754,10,10),(67531,10,11),(66142,10,12),(33671,11,11),(66148,11,12),(0x929b6,11,46),(33504,12,12),(0xb97db,12,54),(0x7936d,13,43),(0x354ed,13,54),(0x28d08,14,46),(75147,14,52),(0x2da81,15,54),(0x26f53,17,45),(50686,17,46),(56991,17,48),(0x9ae9b,17,49),(0x50f53,17,51),(0x261e1,17,54),(17630,18,45),(0x5988b,18,50),(0x7572e,18,52),(9127,20,31),(30469,20,54),(76218,21,54),(0x5184a,22,49),(90279,24,29),(9410,24,39),(0x3d9e2,24,43),(0x63d36,24,48),(19494,24,49),(0x27514,24,50),(0x313ac,24,54),(59612,26,54),(56414,28,48),(726,29,29),(0x6bf7f,29,43),(88616,29,47),(0x2b6fa,29,48),(0x138627,29,49),(0x1fbcd,31,34),(5102,31,39),(99548,31,51),(90725,32,46),(0x35612,32,51),(0x33623,33,48),(0x303f9,33,54),(0x90491,34,43),(0x9612a,34,47),(0x4cd72,35,35),(0x533c8,35,46),(44649,36,39),(3708,36,51),(1043,39,39),(1749,39,51),(11648,40,43),(0x444c2,43,43),(0x9c27a,43,53),(0x303ed,46,49),(0xac224,46,50),(0x147593,46,51),(0x11e3f7,46,52),(0x1242e2,47,48),(0x361e9,47,49),(0x4db2f,47,51),(0xde253,48,52),(0xee898,50,54),(0xac106,52,54),(0x322d3,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(296,![15,5,36,0,6,10,26,-40,-31,-22,-13,-4,26]),(44940,![0,3,-3,0,3,-2,1,-1,-1,4,-4,0,2]),(377,![4,33,-31,0,32,-17,6,-7,-7,37,-40,4,21]),(7896,![4,-3,2,0,3,-1,-2,1,-2,1,-1,1,-3]),(49020,![3,2,-4,0,-2,3,0,1,-2,-3,-1,-1,0]),(1796,![29,32,-16,0,-11,-33,18,-39,8,-2,40,30,-31])]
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
theorem conclusion : AffineWireTree.Solves t17465 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17465

namespace W113Vega13.C00.N17468
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17468
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17468.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x41cbb897dec416998,0x120101010001,[.raw 2 0x37dddfd 25 0x12f0205380a360a350f33052e06140211020e32030a012315]⟩,⟨2,0x26841301aa10adb96,0x120101011001,[.raw 2 0x37ddd7d 25 0x12f0203040538053605350f33052e021d04140211020e1913]⟩,⟨2,0x12f98053f33a1a21c,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x2f329704218e57d9e,0x110121000111,[.raw 2 0x35ddfd5 26 0x37373733372f012a0a214c1f361b20190a0f028e130138020304]⟩,⟨2,0x7339e2561004c64,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013802]⟩,⟨2,0xb47bae068b946bd0,0x1100100210100,[.raw 2 0x17dfddf 29 0x137023c38553601b4303c2e5f2b01280127441f221d14195c1601e617]⟩,⟨2,0xa2772d24325207a0,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013802]⟩,⟨2,0xe2aee63cac9632e4,0x1021010100110,[.raw 2 0x1f777d7 25 0x538053605350f33052e021d04140211020e1913012f020304]⟩,⟨2,0x19d125ef5c3ec459a,0x1021010101110,[.raw 2 0x1f77757 25 0x5380a360a350f33052e06140211020e32030a012315012f02]⟩,⟨2,0xe6f9b18e65350df6,0x110101020111,[.raw 2 0x35ddfd5 38 0x1c337018c33018c2f372c012901f421381d4e1b161a221916182c15160d05b71b0138020304]⟩,⟨2,0x50c20a31b47b7214,0x1001010120000,[.raw 2 0x1f777ff 20 0x13802012a01290128012701265a21141a01af0f]⟩,⟨2,0x2a99b0435c56a57ee,0x1001010121000,[.raw 2 0x1f7777f 38 0x13802030401c337018c33018c2f372c012901f421381d4e1b161a221916182c15160d05b71b]⟩,⟨2,0x122eb940ba9426fd6,0x100102111000,[.raw 2 0x37df57f 8 0x13002012b020204]⟩,⟨2,0x367f6115f42a4575a,0x1001010120100,[.raw 2 0x1f777df 12 0x138020204012f0203020106]⟩,⟨2,0x354286a09a27cb2d8,0x100101210000,[.raw 2 0x37dddff 22 0x13102012a01290128012701261421141a461601af11]⟩,⟨2,0x528658107e2b29e,0x1100101210000,[.raw 2 0x17dddff 27 0x1370130012b060f3605350a2e1422081f021d021a021806161e13]⟩,⟨2,0x192eabd6afae19b04,0x110101021011,[.raw 2 0x35ddf75 12 0x12f02030201060138020204]⟩,⟨2,0x2dc71f8b1b9c4fac,0x1010010201111,[.raw 2 0x1df7f55 12 0x13302030200060131020904]⟩,⟨2,0xeef0368f5a8c89ee,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13502013002]⟩,⟨2,0x175edfea0bc0bc456,0x1211010001111,[.raw 2 0x1d77f55 8 0x135020304013102]⟩,⟨2,0x1a443b7da2acd08ca,0x1001120110000,[.raw 2 0x1f5f5ff 21 0xa380a24011d011b0118011401120a0f012d020304]⟩,⟨2,0x29eac776e4b1a81c4,0x1001120111000,[.raw 2 0x1f5f57f 21 0xf380a24021f021d02180214021214030f11012d02]⟩,⟨2,0x28de31797f6552de2,0x101101210001,[.raw 2 0x375ddfd 27 0x5380531052f232e1e2c01280c1d021c021b10124b150133020304]⟩,⟨2,0x914964ed48479492,0x1010010201110,[.raw 2 0x1df7f57 27 0x13302030405380531052f232e1e2c01280c1d021c021b10124b15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17468.length) := [(0x187ef5dd34ec20a0e,2,39),(0x1f11def696de60222,3,40),(0x27f3071e6bb1fd57c,12,24),(0xb4dce17fce408f118,12,26),(0x2f86c84f9f3351298,12,33),(0x885e05e90ebcf151c,14,14),(0x5b1cb5c207e4ee940,14,18),(0x23e048f9a960af218,14,31),(0x7f700e62dfcdb55d2,14,46),(0x8cb5dbbd22533e75a,14,48),(0x365a79617d3172c76,14,55),(0x6e79e211ede139444,14,56),(0x1fd7d1dd8a90ba858,16,47),(0x1509aea1a4d1c848,17,19),(0x14f33f6d4b354f772c,17,36),(0x7f38201c3993f87a,17,39),(0x7bfb6d6fbe6472e30,17,49),(0x1ab89c207b15a8adc,17,55),(0xfb4b6d36f8940a8c,18,26),(0x5d4aa8ec97ee0880c,18,33),(0x84e06d6092625a118,18,35),(0x25d2bc0ff10c0e602,18,45),(0xd7bbb93dbad8e9a16,18,48),(0x97f2c6152095cf546,18,50),(0x22991526d81ac0adca,18,56),(0x249565c73db835fe8,19,43),(0x42437008ce40ef01c,19,55),(0xc3b37ed2beb986ce,20,39),(0xf26d8ad9b004c200,20,51),(0x45858c64d7c6e22c8,22,22),(0x8ab0a0d46e0ee6640,22,56),(0x237681ad7d0bec81e,24,55),(0x19e5f0dca57840f016,24,56),(0x68f8a8579c4ca0f9c,25,43),(0x309201f590ae3f48c,25,55),(0x5eb4c0fe274f4b2d2,26,55),(0x1a23a4896a15446a,27,39),(0x5ee69266f1cb0397a,27,49),(0xcf90aabc5b26458fa,27,56),(0x19a3b48540ad159c8,29,29),(0x707283d98c960b6e8,29,33),(0x12e04c1470cba74998,29,43),(0x939a7cdbb5a2f1a98,29,49),(0x1799d97cd22818de2,29,54),(0x55d121b6e4dc029f2,29,55),(0x747ca3bc93883fc,31,39),(0x3a72d3629a0b509aa,31,55),(0xc591034008fefd308,32,36),(0xf595f078e689be572,33,55),(0xc8d1a125614fdfcd4,35,46),(0x24a41b836ed789b72,36,38),(0x19100555dd4f1a788,36,39),(0xbb8d6966395c49198,36,54),(0x47c27114241670a0,39,46),(0xd59adc3fc7d82dfd,39,47),(0x1bc989727b63ed48,39,55),(0x5cd16759a095fbad,40,46),(0x96a51f59d6710870,40,47),(0x33f83e9459ed2ea9,41,43),(0x42c9518f03a2ea8d,42,46),(0x12934839c18ac7e6fb,46,49),(0x2579b463d68dcda0d,46,51),(0x7e8b75674dc3f37df,46,54),(0x6ea7588625633ef0d,46,56),(0x1bdb79ac2ba0449777,47,48),(0x2430a5e6f99daf8d4,47,54),(0x4f4d28bddea1392b7,47,56)]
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
theorem conclusion : AffineWireTree.Solves t17468 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17468

namespace W113Vega13.C00.N17471
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17471
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17471.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1e327,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13a02012d02]⟩,⟨2,93558,0x1000110121100,[.raw 2 0x1fd775f 8 0x134022404013202]⟩,⟨2,0x40fc7,0x120101010001,[.raw 2 0x37dddfd 31 0x12f020a3a0a360f351434283314320a2e0a2b01270a2202160a146e035a1b]⟩,⟨2,32541,0x120101011001,[.raw 2 0x37ddd7d 31 0x12f0203040a3a05370f3614350a342d330f2e0f2b01270a22081d04184619]⟩,⟨2,0x20065,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a0130012b06012d02]⟩,⟨2,56943,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013402]⟩,⟨2,15682,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13a0131012b06012d020304]⟩,⟨2,93413,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020137020304]⟩,⟨2,5091,0x101101210001,[.raw 2 0x375ddfd 25 0x1931192f01962e642c04280126321d3c120293110133020304]⟩,⟨2,27070,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,64694,0x1001010121110,[.raw 2 0x1f77757 8 0x134020104012f02]⟩,⟨2,15755,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013a0130012b06]⟩,⟨2,38495,0x110012001111,[.raw 2 0x35f7f55 12 0x12d020304013a0131012b06]⟩,⟨2,19965,0x1010010201110,[.raw 2 0x1df7f57 25 0x1330203041931192f01962e642c04280126321d3c12029311]⟩,⟨2,5325,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,10425,0x1021010101110,[.raw 2 0x1f77757 31 0xa3a0a360f351434283314320a2e0a2b01270a2202160a146e035a1b012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17471.length) := [(13034,0,0),(24828,0,1),(24512,0,2),(24402,0,3),(25941,0,4),(24414,0,5),(24462,0,6),(24202,0,7),(24436,0,8),(24446,0,9),(24592,0,10),(24455,0,11),(24424,0,12),(11740,1,1),(24773,1,2),(24886,1,3),(24351,1,4),(25205,1,5),(24764,1,6),(25992,1,7),(24667,1,8),(24828,1,9),(25042,1,10),(24705,1,11),(24508,1,12),(12402,2,2),(24884,2,3),(24579,2,4),(24943,2,5),(24766,2,6),(24939,2,7),(24900,2,8),(25019,2,9),(24939,2,10),(24785,2,11),(24912,2,12),(12491,3,3),(24419,3,4),(24936,3,5),(24948,3,6),(24904,3,7),(24935,3,8),(24943,3,9),(24886,3,10),(24929,3,11),(24936,3,12),(0x1d336,3,16),(23501,3,18),(0x17443c,3,36),(0x1990a,3,40),(0xbf78e,3,55),(0x84a72,3,57),(12745,4,4),(24639,4,5),(24655,4,6),(24463,4,7),(24421,4,8),(24459,4,9),(24719,4,10),(24534,4,11),(24299,4,12),(12355,5,5),(24898,5,6),(24885,5,7),(25013,5,8),(24717,5,9),(24825,5,10),(24947,5,11),(24838,5,12),(12364,6,6),(25042,6,7),(25092,6,8),(24904,6,9),(25026,6,10),(24779,6,11),(24850,6,12),(11704,7,7),(25005,7,8),(25324,7,9),(24808,7,10),(25013,7,11),(25426,7,12),(12372,8,8),(25017,8,9),(24751,8,10),(25071,8,11),(25104,8,12),(12270,9,9),(24990,9,10),(24941,9,11),(24564,9,12),(12241,10,10),(25119,10,11),(25234,10,12),(12378,11,11),(24807,11,12),(0x19700,11,36),(12198,12,12),(0x19768,12,24),(81385,13,18),(93767,13,36),(18435,13,57),(0x216c2,18,26),(0x42161,18,48),(0xa5e39,18,50),(0xa0cfa,18,51),(0x3a246,18,52),(2211,20,39),(0x22911,20,48),(37821,20,49),(55894,24,24),(1360,24,39),(95228,24,46),(0xb7df6,24,48),(0x4d7e9,24,55),(24751,26,53),(32547,29,29),(26434,29,34),(0x2f240,29,43),(0xd75c6,29,49),(21141,29,55),(14372,31,31),(0x35ed8,31,45),(41268,31,46),(0x27d38,31,51),(0xa4d5a,34,34),(14114,34,43),(0xe949a,34,48),(0x14b5b4,36,45),(0x109218,36,48),(0x110682,36,51),(0x19418a,36,52),(0x16ac81,36,54),(1066,39,39),(9355,39,43),(31412,39,46),(27825,39,51),(2388,40,46),(1812,40,51),(0x25519,43,46),(0x24d7a,43,49),(0x4819a,43,51),(0x11bb5e,43,54),(0x2d1e0,43,55),(0x29227,43,58),(0x5b893,45,46),(54617,45,57),(4052,46,46),(0x72285,46,49),(0x527da,46,51),(0xe031e,46,52),(0x2a353,46,54),(41527,46,57),(0x261b2,47,47),(0x52be0,47,48),(0x37909,47,49),(0xe4fbc,48,48),(0x113d91,48,57),(0xc4464,48,58),(0x66874,51,53),(76923,51,57),(0x243c9,53,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(624,![13,18,5,0,37,-24,4,30,-12,-17,-40,17,14]),(657,![7,-37,-2,0,-4,3,-4,40,-2,-10,7,-5,-17]),(61,![6,-2,-27,0,40,-3,-32,-3,19,10,11,-26,4]),(1583,![11,-37,-11,0,4,26,6,-8,-30,38,-23,4,40])]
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
theorem conclusion : AffineWireTree.Solves t17471 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17471

namespace W113Vega13.C00.N17472
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17472.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x116a3e83bae08df15616c,0x110101020011,[.raw 2 0x35ddff5 23 0x53a05330530052f0a240221061d021a0a0c1413013402]⟩,⟨2,0x5bcce9d659c46807328ec,0x120101010001,[.raw 2 0x37dddfd 10 0x12f0201330209020306]⟩,⟨2,0x37698677d5c4dc505ef66,0x120101011001,[.raw 2 0x37ddd7d 10 0x12f0203040133020904]⟩,⟨2,0x116d0fca694a51405b09e,0x1200100111100,[.raw 2 0x1fdf55f 10 0x137020304013a020904]⟩,⟨2,0x462eec415a4aaccc0032,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x1248a4a6dc0fdd2865e20,0x110121000011,[.raw 2 0x35ddff5 19 0xa3a0a24011d011b0118011401120a0f013402]⟩,⟨2,0x9fa08ae909fa1e01a2fa,0x111001020011,[.raw 2 0x357dff5 8 0x132020134022404]⟩,⟨2,0x105064151e84dc33f90ca,0x1021010100110,[.raw 2 0x1f777d7 10 0x133020904012f020304]⟩,⟨2,0x1b06f27cc0eab4452bee,0x1021010101110,[.raw 2 0x1f77757 10 0x1330209020306012f02]⟩,⟨2,0x839fc459bbd0a1ee50c0,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013002]⟩,⟨2,0x49b57664fcf0769f8f5e6,0x1001010121100,[.raw 2 0x1f7775f 23 0x13402053a05330530052f0a240221061d021a0a0c1413]⟩,⟨2,0x8fed78729507349f25ae,0x1001120110100,[.raw 2 0x1f5f5df 38 0x1c83701fa3301fa2f7d2e7d2c022a0829641d1e1b321904b0181e15640e08fe1b013a020304]⟩,⟨2,0x71146b4daf08ab2248a4,0x11011200011,[.raw 2 0x3d75ff5 31 0x373a2d36232e012a1e24061d041c08190617041604150a145a190137020304]⟩,⟨2,0x607474887b704fe0e6c2,0x11010200111,[.raw 2 0x3d77fd5 23 0x5360533052f0f2e021d021b0416020f14110130020c04]⟩,⟨2,0x15421b17e992408ecdf9e,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xb58d2b79babe0f69712a,0x110101210000,[.raw 2 0x35dddff 36 0x323602f73303a931642f0d28012701263222018220018c1d0a1006b917012e020c020306]⟩,⟨2,0x3dbbf8be9b20c55a60ca,0x110102001111,[.raw 2 0x35dff55 10 0x1380201340131012b06]⟩,⟨2,0x6fcd76ba0a79418bfb1e,0x101101210001,[.raw 2 0x375ddfd 25 0x1931192f01962e642c04280126321d3c120293110133020304]⟩,⟨2,0x2dcd1104e3c882d6e4380,0x10010200111,[.raw 2 0x3df7fd5 16 0x133012f012e0203080130020c020906]⟩,⟨2,0x26f46c41570f3748947f8,0x210011000011,[.raw 2 0x3df5ff5 10 0x13a0201370209020306]⟩,⟨2,0x9bd50b48cda1e0a676f6,0x101101210000,[.raw 2 0x375ddff 25 0x131020904053a05390a330530052f0a24041a06160a031413]⟩,⟨2,0x26232f51141d45315cbb6,0x110021000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x7af61bcdd5a27984aba8,0x110021001011,[.raw 2 0x35fdf75 38 0x13a02030401c83701fa3301fa2f7d2e7d2c022a0829641d1e1b321904b0181e15640e08fe1b]⟩,⟨2,0x8edfd3ce4d25eb2f2728,0x1020010100110,[.raw 2 0x1ff77d7 10 0x13302012f0209020306]⟩,⟨2,0x7a976002c36a6ed51d88,0x120011000011,[.raw 2 0x37f5ff5 21 0x13a020539053705360533041d041802160a030a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17472.length) := [(0x1d59290c0a9c5c1cd97a4,1,33),(0xb873e29c7fc7423c3fcd4,12,33),(0x2df2a376e617764bdec70,13,43),(0x32acbb865d8b18fef5bb0,13,46),(0x39ecf2c9b47e471367b18,13,57),(0x200ec006bade2c052302c,14,18),(0x220a366bf1ed735cc2b0a,14,43),(0x65f2f0c12ca24bc628b22,14,46),(0x2baeb9747246aafd11ada,14,57),(0x59f9ef740722b94075e9c,17,43),(0xa9cad1f7131b9fb07bd7e,17,49),(0x9d90b093a2564e676ef2,17,55),(0x4536069b98a496292c230,17,57),(0x7bf0636b8546057afa402,18,50),(0xc85e3d1780b81fe76c6f4,18,52),(0x1f8dccf5a6c0608108c9c,18,54),(0xab3a2b566a8e06a0beada,18,55),(0x1d7093ccd77b41f6598ca,19,55),(0x1ea009abd6c89d35c1a94,20,20),(0x111cc4b51d580ac01c708,22,22),(0x55267dc5c59ba51c090c4,22,46),(0x758ed46bbaa6bfbf4cd18,22,58),(0x1641de0bc471c18eb9c54,23,54),(0x39e16201d8e250ff2b36,23,55),(0x1736d311f809ab6a38c1c,23,58),(0x62275509771e29a3a6dcc,24,24),(0x15757817697058e6f0b44,25,25),(0x217d99ec716380b1df9d6,25,46),(0x24f3129de7c9c5456a214,25,55),(0x1fd3ff4a144552b463e9c,26,26),(0x2e260ca951d602b989c04,26,55),(0x82db3977496806f16a122,26,57),(0x107de15b087faf51f67bb2,26,58),(0x838a4f60817ce3f0c677e,27,58),(0xdeb553143cf9c93349a,28,58),(0x3bbe08d16a3235a62ef28,29,29),(0x1d58ef39430aa812204a,29,39),(0xd5ff897653d752cbcbcc2,29,43),(0xbf8998b35d355c982b012,29,48),(0x5f6210c30cc510e7e8b98,29,49),(0x815cb3edd4907cead4156,31,55),(0xee4b16b7d114c5b9e57a,32,57),(0x25be89209a50f5739d71c,33,33),(0x177cd96ae3dec789623ea,33,48),(0x4103a780fadaf048a9c2e,33,55),(0x1ba5df9afd1be4cf1582,33,56),(0xf87c23f98100f74d4a5e8,33,58),(0xe11ef1134cfe3025f690,35,46),(0x1ccd0d19b64e13b66bdc6,36,38),(0x7b36c9f0d80f7aa0795f8,36,50),(0x1a6cf792dcdd6dae45fc58,36,54),(0x4b7241235affcc62701c,38,58),(0xcf64765cdb8af23ff7e,39,39),(0x2428814603308318b4a9,39,43),(0x7c2a3ab711de1e5453ac,39,46),(0xe7d9d9cb7ba6f7be849,39,51),(0x92b6b63f668256310a00,39,57),(0x305e0513aec02827533a,40,54),(0x1b50c72f29f8627208364,40,58),(0xf7c05a3bca9e7145e4f2,42,51),(0x1eb54548c83607c93fb,42,54),(0x2c6242d42a3f7a35ad51,42,58),(0xeb52ada7f2f42bfcca294,46,51),(0xa7e7065b396c15c652509,46,52),(0x1581b4efe01afc8af917ef,46,54),(0x193cac62b291cfc4dc5ae5,51,57),(0x11b81da336c38a62b7d4a7,54,57)]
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
theorem conclusion : AffineWireTree.Solves t17472 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17472

namespace W113Vega13.C00.N17474
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17474
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17474.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x58868,0x120101010001,[.raw 2 0x37dddfd 23 0x12f020539053605350a33021604140211020e1e031913]⟩,⟨2,2457,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020134020104]⟩,⟨2,44798,0x110101021001,[.raw 2 0x35ddf7d 23 0x12f020304053a0a390a330221021a02180211020e0f11]⟩,⟨2,44431,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,21744,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,95930,0x2100100111100,[.raw 2 0x37df55f 8 0x137020304012b02]⟩,⟨2,7666,0x2100100110100,[.raw 2 0x37df5df 8 0x13702012b020304]⟩,⟨2,78011,0x100102111000,[.raw 2 0x37df57f 8 0x13002012b020204]⟩,⟨2,26082,0x100101210000,[.raw 2 0x37dddff 22 0x13102012a01290128012701261421141a461601af11]⟩,⟨2,55511,0x1001010121100,[.raw 2 0x1f7775f 8 0x13402012f020104]⟩,⟨2,19262,0x1000110121100,[.raw 2 0x1fd775f 8 0x134022404013202]⟩,⟨2,90493,0x1011012000011,[.raw 2 0x1d77ff5 13 0x12b02013801340130012c0209]⟩,⟨2,16402,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020137020304]⟩,⟨2,54073,0x101101210000,[.raw 2 0x375ddff 12 0x13102090401330203020006]⟩,⟨2,29371,0x1001012110000,[.raw 2 0x1f775ff 10 0x1340131012b06013802]⟩,⟨2,36778,0x1001010120110,[.raw 2 0x1f777d7 23 0x53a0a390a330221021a02180211020e0f11012f020304]⟩,⟨2,14390,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17474.length) := [(18659,0,0),(35265,0,1),(35350,0,2),(35624,0,3),(37160,0,4),(35752,0,5),(35267,0,6),(36243,0,7),(34776,0,8),(34686,0,9),(35417,0,10),(36077,0,11),(35781,0,12),(18634,1,1),(35062,1,2),(35840,1,3),(36120,1,4),(35166,1,5),(35264,1,6),(35201,1,7),(36554,1,8),(36028,1,9),(36262,1,10),(35730,1,11),(35293,1,12),(17828,2,2),(35780,2,3),(34667,2,4),(36100,2,5),(36895,2,6),(35841,2,7),(36016,2,8),(35825,2,9),(36282,2,10),(35076,2,11),(36349,2,12),(17880,3,3),(35609,3,4),(35792,3,5),(35833,3,6),(0x18d2c5,3,7),(35767,3,8),(35844,3,9),(35832,3,10),(35810,3,11),(35811,3,12),(0x78716,3,15),(52498,3,26),(0x24f31,3,31),(0xa5b45,3,50),(0x63dc5,3,53),(18548,4,4),(35347,4,5),(35425,4,6),(35912,4,7),(35149,4,8),(34466,4,9),(36142,4,10),(35784,4,11),(35651,4,12),(18067,5,5),(36105,5,6),(36135,5,7),(35405,5,8),(35634,5,9),(35666,5,10),(35874,5,11),(36108,5,12),(17730,6,6),(35820,6,7),(35805,6,8),(36589,6,9),(34936,6,10),(36078,6,11),(35668,6,12),(0x190b1,6,58),(18207,7,7),(34980,7,8),(35141,7,9),(35603,7,10),(36071,7,11),(36182,7,12),(18387,8,8),(36772,8,9),(35938,8,10),(35486,8,11),(35303,8,12),(18270,9,9),(36344,9,10),(35122,9,11),(35769,9,12),(17592,10,10),(36318,10,11),(35321,10,12),(17862,11,11),(36139,11,12),(31817,11,48),(0xa117f,11,57),(17977,12,12),(0x218d8f,12,58),(0x404b8,13,58),(20315,14,31),(0x7e94d,14,36),(0x351ae,14,46),(0x642ac,14,58),(0x1deff,16,24),(0x51538,17,49),(5522,17,58),(40888,18,49),(5431,24,39),(3100,24,40),(0x5d138,24,43),(0x668cc,24,48),(0x6d1eb,24,49),(33443,24,58),(0x2df75,26,43),(0x5628a,26,48),(0x2a6d8,28,48),(0x29958,29,43),(0x80f0a,29,49),(0x1e022,31,33),(12650,31,39),(0x617da,31,55),(0x32186,31,57),(0x7b365,33,36),(0x3519c,33,46),(0x4829a,33,48),(0xa84e5,33,58),(54207,36,39),(0x183fce,36,52),(0xf06e9,36,54),(0x22e678,36,55),(0x2b60a5,36,57),(1554,39,39),(1850,40,57),(0x25f76,43,43),(0xda0d2,43,45),(51235,43,46),(0x1f9a9,43,47),(0x217b4,43,52),(0xab4ba,43,57),(0x5ea0b,45,47),(0x24cd3,45,56),(0x3004b,45,57),(27253,46,49),(0xec7da,46,51),(0x1a9567,46,52),(0x89074,46,54),(0x4cc24,46,57),(0x8d119,47,47),(0xcd80e,47,48),(0xb0a2e,48,50),(0x8620b,48,57),(0x36bf0,49,55),(6486,49,58),(0x2f070,51,58),(0x178887,52,58),(71145,55,58),(35979,56,56),(0x15e24a,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(494,![34,-26,-5,0,22,15,-5,31,-40,-36,-8,15,17]),(45756,![3,2,0,0,-1,3,1,-4,-2,0,-1,-1,-1]),(484,![10,40,-27,0,30,-17,-22,-6,2,-15,12,9,-12]),(1142,![5,-3,-39,0,-19,-1,38,0,5,-24,40,-25,18])]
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
theorem conclusion : AffineWireTree.Solves t17474 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17474

namespace W113Vega13.C00.N17477
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17477
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17477.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1b4fe,0x110101020001,[.raw 2 0x35ddffd 34 0x12f0201823c5f3b233a193901f0342330022706210e1f561a0a190a10260d02e81b]⟩,⟨2,0x1c85a,0x110101000210,[.raw 2 0x35ddff7 8 0x13c020134020004]⟩,⟨2,64835,0x110101000120,[.raw 2 0x35ddfdf 12 0x13c020139020c0203020008]⟩,⟨2,4546,0x110101001120,[.raw 2 0x35ddf5f 12 0x13c0203040139020c020006]⟩,⟨2,46729,0x110102000110,[.raw 2 0x35dffd7 12 0x13c0201340130012b020008]⟩,⟨2,39222,0x120101010001,[.raw 2 0x37dddfd 21 0x12f02053b053a05360534021602140210040e1411]⟩,⟨2,59838,0x1001012111001,[.raw 2 0x1f7757d 12 0x1340130012b020008013c02]⟩,⟨2,30549,0x1100100110200,[.raw 2 0x17df5ff 16 0x13702013c0134012f012e012b04030c]⟩,⟨2,41448,0x1100100111200,[.raw 2 0x17df57f 18 0x137020304013c0134012f012e012b02030c]⟩,⟨2,48304,0x1021010100110,[.raw 2 0x1f777d7 25 0x5390a370a3605350a33052e052b0614040e1e13012f020304]⟩,⟨2,2650,0x1001010121110,[.raw 2 0x1f77757 34 0x1823c5f3b233a193901f0342330022706210e1f561a0a190a10260d02e81b012f02]⟩,⟨2,39469,0x1021010101110,[.raw 2 0x1f77757 21 0x53b053a05360534021602140210040e1411012f02]⟩,⟨2,45981,0x1000110121100,[.raw 2 0x1fd775f 8 0x134022404013202]⟩,⟨2,8257,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x1ba9c,0x11011000211,[.raw 2 0x3d75ff5 18 0x13c0134012f012e012b02030c0137020304]⟩,⟨2,46955,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13502013002]⟩,⟨2,14611,0x1211010001111,[.raw 2 0x1d77f55 8 0x135020304013102]⟩,⟨2,0x1d41d,0x101101210000,[.raw 2 0x375ddff 12 0x131020904013a020c020006]⟩,⟨2,7739,0x101101210001,[.raw 2 0x375ddfd 25 0x1931192f01962e642c04280126321d3c120293110133020304]⟩,⟨2,37026,0x1101101210001,[.raw 2 0x175ddfd 30 0x4b37192f192c032a02281e1d0a1a14190a180a1546120a0e01fa19013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17477.length) := [(12618,0,0),(25564,0,1),(25085,0,2),(25251,0,3),(25406,0,4),(25365,0,5),(25513,0,6),(25170,0,7),(25016,0,8),(25639,0,9),(25191,0,10),(25192,0,11),(24736,0,12),(0xc272d,0,57),(13171,1,1),(25433,1,2),(25297,1,3),(26239,1,4),(24568,1,5),(25189,1,6),(25136,1,7),(24977,1,8),(25017,1,9),(24677,1,10),(25824,1,11),(25922,1,12),(12540,2,2),(25336,2,3),(25364,2,4),(25447,2,5),(25472,2,6),(25109,2,7),(25150,2,8),(25554,2,9),(25292,2,10),(25175,2,11),(24821,2,12),(12648,3,3),(25305,3,4),(25296,3,5),(25314,3,6),(25295,3,7),(25349,3,8),(25296,3,9),(25306,3,10),(25347,3,11),(25295,3,12),(0x819a4,3,13),(0x3dbe9,3,18),(24272,3,40),(0x57f51,3,54),(13026,4,4),(24711,4,5),(25249,4,6),(25079,4,7),(24978,4,8),(25099,4,9),(24784,4,10),(25774,4,11),(25694,4,12),(12682,5,5),(25344,5,6),(25804,5,7),(25801,5,8),(25250,5,9),(25573,5,10),(25423,5,11),(25393,5,12),(12510,6,6),(25301,6,7),(25433,6,8),(24918,6,9),(25562,6,10),(25225,6,11),(25885,6,12),(12512,7,7),(25189,7,8),(25451,7,9),(25715,7,10),(24806,7,11),(24962,7,12),(12627,8,8),(25665,8,9),(25534,8,10),(24884,8,11),(24738,8,12),(12345,9,9),(25730,9,10),(25355,9,11),(26287,9,12),(12679,10,10),(25189,10,11),(24719,10,12),(12525,11,11),(25134,11,12),(0x2c862d,11,47),(0x104eae,11,52),(11929,12,12),(0x85065,12,57),(0x9699a,12,59),(0x1a13d,13,48),(79523,14,18),(0x6283c,14,43),(65691,14,46),(0x3a832,14,49),(0x1bbf7,14,57),(53500,16,24),(48833,17,48),(0x2d1b6,17,49),(0x9519a,18,43),(0x3b1fe,18,48),(293,18,52),(0x3f5c8,18,57),(71805,20,43),(6051,21,43),(14548,22,43),(4068,24,39),(0x22b02,24,43),(45221,24,46),(0x49e19,24,49),(0x48c47,26,53),(0x1fe0f,27,43),(0x71542,29,43),(0x276f8,29,48),(0x5bdac,29,49),(0x3ff0c,31,60),(99341,33,48),(0x18d34,34,47),(0x153751,34,52),(0x99735,35,57),(42325,36,40),(0x1dd291,36,47),(0x266209,36,52),(0xc8c54,36,53),(0xabdd0,36,54),(0x263a2a,36,58),(488,39,46),(21784,40,45),(16392,40,46),(9552,40,52),(22795,40,58),(8891,42,43),(0x4f2f8,43,43),(0x5eb75,43,46),(0xbcb3e,43,54),(0xff7ee,45,53),(0xccdaa,45,59),(0x19638,46,54),(0x211a0,46,57),(0x26638,46,58),(0x3c051,46,60),(0xe204f,47,47),(0x62e00,47,56),(0x4843c,48,48),(0x7acd0,49,60),(0x997d9,52,53),(0xaed3c,52,59),(0x54e9a,55,59),(0xcd283,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(723,![3,40,0,0,35,-22,-2,-13,-16,-5,-23,14,12]),(544,![2,10,-9,0,7,26,-16,-40,-16,-20,30,-32,9]),(1548,![14,-8,13,0,-4,-9,-14,9,14,-25,9,10,40])]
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
theorem conclusion : AffineWireTree.Solves t17477 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17477

namespace W113Vega13.C00.N17479
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17479
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17479.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x27022e38c071dc6dc3a109e6,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13d0131012b06012d020304]⟩,⟨2,0x19ade6ed43ff109a7b56b6c0,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13d0130012b06012d02]⟩,⟨2,0x1efabaa40b7d791ad13abfcc,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x3afc7ad2824487cc79169584,0x120101010001,[.raw 2 0x37dddfd 21 0x12f02053b053a05360534021602140210040e1411]⟩,⟨2,0x4ba9d4c6a22f1cccd5edb086,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13d02012d02]⟩,⟨2,0x14185c82b4b5c8d83fb8b084,0x1001010120110,[.raw 2 0x1f777d7 31 0x53d053b19390a3705340f330621021a0419061802110a0e2d19012f020304]⟩,⟨2,0x82f3258dd7ac1f5df4a20d4,0x1001010121110,[.raw 2 0x1f77757 23 0xa3b05390f34053305300221021f021a040e1413012f02]⟩,⟨2,0x776902ccfb925338d4a0a58,0x1100100121100,[.raw 2 0x17df75f 25 0x137020304053c0a390536052f0a2d0f2b0421021d04181413]⟩,⟨2,0x519f4ec1602dccf598b73cc,0x100101210000,[.raw 2 0x37dddff 22 0x13102012a01290128012701261421141a461601af11]⟩,⟨2,0x173a95c351b2894d21b2aaae,0x1001010121100,[.raw 2 0x1f7775f 8 0x134020132022404]⟩,⟨2,0x21921522acc5ace054aa740,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013d02]⟩,⟨2,0x12cb1445fe8446d7ca75b96e,0x11011020011,[.raw 2 0x3d75ff5 25 0x53c0a390536052f0a2d0f2b0421021d041814130137020304]⟩,⟨2,0x56f2c9ae858fbb32da1679c,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020137020304]⟩,⟨2,0x201e22eb1b21a35db41193b0,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013d0130012b06]⟩,⟨2,0x167971a185871e17f0bf00,0x110012001111,[.raw 2 0x35f7f55 12 0x12d020304013d0131012b06]⟩,⟨2,0x1fb8739f914b7a1f61487844,0x1011012000011,[.raw 2 0x1d77ff5 13 0x12b02013801340130012c0209]⟩,⟨2,0xb593c7afc84355e71c44e4,0x1001010211001,[.raw 2 0x1f77d7d 30 0x13c027d38193719367d334b31322e192c012a042714201e1d0a1301e119]⟩,⟨2,0x5c2081db5901498f8531e0c,0x110102001111,[.raw 2 0x35dff55 10 0x1380201340131012b06]⟩,⟨2,0x8705a7c24ed041d57775a08,0x110101001121,[.raw 2 0x35ddf5d 8 0x138020139020c04]⟩,⟨2,0x1ac5d6429f5d7467d2079a6,0x1101210001,[.raw 2 0x3f5ddfd 18 0x13d0130012f012e012b0a0133020b020306]⟩,⟨2,0x358c5520438ff239a9c4664,0x1011010200111,[.raw 2 0x1d77fd5 40 0x2933702933502933302932f02932e042a0b2901961d281a6e1803e016028415280f0eba1b013002]⟩,⟨2,0x81cc27c60e7bf49547b4512,0x101101210001,[.raw 2 0x375ddfd 25 0x1931192f01962e642c04280126321d3c120293110133020304]⟩,⟨2,0x600cc41dfe5ad3f39725d80,0x111001020011,[.raw 2 0x357dff5 8 0x132020134022404]⟩,⟨2,0xae27ed1b43a63ad23f02884,0x1010010201110,[.raw 2 0x1df7f57 25 0x1330203041931192f01962e642c04280126321d3c12029311]⟩,⟨2,0x84db4fac386cb4d592de480,0x1110010201110,[.raw 2 0x15f7f57 18 0x133020b020306013d0130012f012e012b0a]⟩,⟨2,0x9bd5426480535f0fb98524a,0x110101200110,[.raw 2 0x35ddfd7 30 0x7d38193719367d334b31322e192c012a042714201e1d0a1301e119013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17479.length) := [(0x34865c13a4967079893ff150,13,46),(0xb12b7b2029d72e1f21c35702,13,59),(0x4ba7e270e650dd9a99d78e90,14,14),(0x76c92217fff712bb248792,14,39),(0x7d053f2a32dbcd79219bdd6,14,46),(0x1dcd3c09de7365eb81292412,14,53),(0x40ee1e22c4694c221b3af8,14,59),(0x33f42e87a06037fc77864298,15,36),(0x2af4cd532293513c8f72eee0,17,55),(0x619443790e82b32388e8c158,17,59),(0xc576af282c10c17a1bfe620,18,18),(0xa54b2373b50b81c2cea0b544,18,35),(0x8f6acbfa56928c32808d7686,18,54),(0xa89ab37f2dde5498c8dede32,18,55),(0x3490b25fb32f79ab5108fa36,18,60),(0x15b8127f0bc2dbd93896ca74,20,49),(0xb516006a3a296b4143c620a8,20,58),(0x1a30d5fb10b842ffcb5c8f6,22,39),(0x2034b7271c6f3bdf9859340,22,60),(0x1f54aaf799e1ce59f185600,23,57),(0xca245439d1a3c8dd6675f40,23,60),(0x307b99841bef1d3a69e90526,24,55),(0x721edf6a84d9914249cc5a8c,24,57),(0x25f93603135ce1ff7e6b6eb2,24,58),(0x63b793339dc37d206abe0398,24,60),(0x502a6e9312301d93e4d654b2,25,43),(0x33841b8b9f22a0f395bc5288,25,46),(0x31c33b1e5040630d12777e8,25,53),(0x5cc2fac7a74dcf581a7369dc,25,59),(0x62428bed7d24337a18a4e46e,26,53),(0x349546775143cafb08d5b85e,26,55),(0x30b13d425fe2d1687655b7b2,26,60),(0x9a168909db1ddcc1c6e11fe4,27,49),(0x13c35ec2b97c9299ebf36b46,27,55),(0x110b9249d4787c951bb13006,27,57),(0x91c8c16617b3c4bd45700de,29,43),(0x20c93e124056f4c8d2ddd28e,29,47),(0x5c90b9a13786a6eeee686bd8,29,49),(0x12c466f008d5af2023f0d4ea,29,59),(0x612ba392c843c91aaeb632d8,30,47),(0x3571166b785c5a80d565d190,31,31),(0x365328dd927ea46607dfe41a,31,57),(0x353a78d0bdd56ff3e8787d58,31,58),(0x18c617def8705c251ebd98bc,32,36),(0x9e70554bc1588bda6fe455d0,33,36),(0x32dfde56f07cb8035d3a2c26,33,48),(0x260b139197c38ea8d1eb6d1c,33,59),(0xe004a63794623a8f66ad4f0,36,38),(0x6fa50d7a23175aca5bd618f,38,46),(0x3991f8d3a13679c98a30fd,39,39),(0x6c4ffa587145b2a0c18b8d3,39,43),(0x81d7499ba5d0b11175adf0b,39,55),(0x5f8067a6809d149017df378,39,61),(0xd8dc2085b807f6a152ea4fc,40,43),(0xccc673fe841d37347de08d8,40,47),(0x291d2c9a6dc6a4c5911b659,40,60),(0x1f9007d1a3ccc716ca605a1,41,43),(0x2efce0e5116a90932dac0bf,41,47),(0xb3db9618dc18da69431bd40,42,57),(0xd7551e7bea11771db6bf6db,42,58),(0x14113b10181b740f8fe7cca,42,60),(0x3a25bafb4bee0eef8cc23f1e,46,51),(0x3eec20c39a2df244568eb4c6,47,57),(0x3c93fcc61555dcc4fa28bcee,47,58),(0x14e796fcbc70252fb7d76a80b,49,61),(0x59cb4d82ca2587ce3375bf89,54,59)]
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
theorem conclusion : AffineWireTree.Solves t17479 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17479

namespace W113Vega13.C00.N17480
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17480
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17480.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x17f5d1583d06cfb69d860a62,0x110101020001,[.raw 2 0x35ddffd 25 0x12f02053d0a3b05390f3405330221021f021a0211020e1415]⟩,⟨2,0xb42134808f0a56685d759b1e,0x120101010001,[.raw 2 0x37dddfd 21 0x12f02053b053a05360534021602140210040e1411]⟩,⟨2,0x193f3a9b324ac734ebdb445a,0x120101011001,[.raw 2 0x37ddd7d 25 0x12f02030405390a370a3605350a33052e052b0614040e1e13]⟩,⟨2,0x8114daa4e21e93a97572783c,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x36fd1f9b644f241280c778ca,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x45e64f496817f55f3c8ce710,0x1001010120110,[.raw 2 0x1f777d7 25 0xa3905370533052b0221021a02180211020e0f13012f020304]⟩,⟨2,0xf6a390d117e10d6890021c2,0x1001010121110,[.raw 2 0x1f77757 25 0x53d0a3b05390f3405330221021f021a0211020e1415012f02]⟩,⟨2,0x16ab5b3e75edb0e90c0b864a,0x1200100111100,[.raw 2 0x1fdf55f 10 0x137020304013d020904]⟩,⟨2,0x3fe59f846ede52da859dc92,0x11011200011,[.raw 2 0x3d75ff5 29 0x193d3c3a19360a31232e2d2b022a0a1d0e1c0a190a1778170137020304]⟩,⟨2,0x505280d82ee8b3fd8f9c3814,0x110021000011,[.raw 2 0x35fdff5 22 0x13d02012a01290128012701261421141a461801af11]⟩,⟨2,0x109bf4f8fd9b650e52e2e03d6,0x210011000011,[.raw 2 0x3df5ff5 10 0x13d0201370209020306]⟩,⟨2,0x7652893c1fdca0b3b5f87154,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013d02]⟩,⟨2,0x7ae3e63ce4e731bed088828,0x1100100210100,[.raw 2 0x17dfddf 32 0x13702028e3d01823b0a3802843601872e05275e1f2e1c2c193817641603fe17]⟩,⟨2,0x348180b3becd59a0494abe50,0x100102111000,[.raw 2 0x37df57f 8 0x13002012b020204]⟩,⟨2,0x11af2934fda0ddc1eb6c9142,0x1011010200111,[.raw 2 0x1d77fd5 40 0x2933702933502933302932f02932e042a0b2901961d281a6e1803e016028415280f0eba1b013002]⟩,⟨2,0x49248e9747caafd6eb8f1540,0x11010200111,[.raw 2 0x3d77fd5 25 0xf3a0a33192f372e01260c1d10160215020f46130130020c04]⟩,⟨2,0x993722cf0b8c28c10ac2ab04,0x110101001121,[.raw 2 0x35ddf5d 8 0x138020139020c04]⟩,⟨2,0x128720cc9b830205de816ff0,0x200101110000,[.raw 2 0x3fdd5ff 8 0x131020135020304]⟩,⟨2,0x1826fc5a243b9a3dc3ba8410,0x1211010001111,[.raw 2 0x1d77f55 8 0x135020304013102]⟩,⟨2,0x76cf18a5c21bf5c8852975ca,0x1001010121100,[.raw 2 0x1f7775f 26 0x134022d3d1e3b0f370f332d2f01291e241c21121d0619019115]⟩,⟨2,0x3654e6ed92d711dcb4b49efa,0x120100111100,[.raw 2 0x37df55f 14 0x13a0137012f020902030a012b02]⟩,⟨2,0x174ae8836b2999e7cb408a10,0x111001020011,[.raw 2 0x357dff5 8 0x132020134022404]⟩,⟨2,0x44affc70515e11303e00c470,0x101101210001,[.raw 2 0x375ddfd 25 0x1931192f01962e642c04280126321d3c120293110133020304]⟩,⟨2,0x35e0be2cb0a23c940c81d4f2,0x101101210000,[.raw 2 0x375ddff 12 0x131020904013c0138013306]⟩,⟨2,0x26eeed30bf06984ef3c1519c,0x110101200110,[.raw 2 0x35ddfd7 30 0x7d38193719367d334b31322e192c012a042714201e1d0a1301e119013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17480.length) := [(0x6e012e45c81bc3b230f04b10,13,46),(0xcf170f6de2d54d2b1b5821c4,14,14),(0x880a370964904b8ae3cb0c,14,18),(0xec55ae58e4fcc2a1bafa12ee,14,43),(0x21ebac7179235db13ded80e2e,14,59),(0x14e58961c6d7cd21503735652,14,61),(0x1227fdfd2ec6df5444b2d548a,16,47),(0x50141ca8b54d06714cc73626,16,53),(0x15a7aaf5bf5e1dc11581c1cdc,16,56),(0x52d20291c2242e2cd09f530c,17,18),(0x35c7e03b2ed92a177aa65324,17,49),(0x194b90a9309cb3486ff4bedf4,17,55),(0x8049ba33287ac988a04a460e,17,59),(0x182e2bbfe6c8fa1656b281f74,18,50),(0x17cdf45966b0ffba81f2ddc38,18,54),(0x571b0048270144e0e19b0d04,19,43),(0xc9b451c0a7c0cbe339302910,19,55),(0x28a503b2f7c34205e0253588,20,20),(0x6ff85f2a1e20e183dc31bcd8,20,24),(0x15f979cf31ede9d291ad08b56,20,58),(0x6858bb4f0a9ff0023bfbefac,22,22),(0xbfb3e45f6c40a9b7557fe34,22,51),(0x4e56bba5ccd3335434ad467c,23,55),(0x9c6287fa7983e11a130b2312,24,51),(0x5f5e697b6d0ef359c3bec826,24,57),(0xf9010e6c513e946ef6331bbc,24,59),(0x38a198c981b3e652d2d207f8,25,43),(0xc5514782e9540123f42676bc,25,46),(0xdba84e101485acce1e27933e,25,59),(0x77b298da9d15664a9aaed422,26,53),(0x2216106d316363d9b8ae7e452,26,55),(0x99115a147e5de427003b0fb4,26,60),(0x2edd93243a541217a3cfbea2a,26,61),(0x30188427aa876d1442ae8d8e,27,59),(0x1b2466f625982f9ec7fdb5f0c,27,61),(0x538281674b848f63820dc420,28,61),(0x33418944777a3ad05d030bf0,29,29),(0x216a165feea998aa05d722baa,29,43),(0xedc793d57cfbe2fafb83fe16,29,47),(0x1dbd1154c577c7f751b26c4d0,29,49),(0x53fa5a7286fdfa35f25d3398,29,57),(0xb50275d6fbedb6ce4c3da81e,29,59),(0xa2f4c0bd3d9cc826d3256c66,32,56),(0x12cd4149d3d5f9f99f737aba,33,47),(0x14b9ceb2d900613e66d132ec8,33,55),(0xb2980790bcc6a36a9d505458,33,56),(0x2595f2dc7fc4bb336f02843f8,33,59),(0x87b92534b2288ea94c6a1496,33,61),(0xa1102e12dd53686bd5008b84,36,38),(0xd35935cf65dfa7cea1d6995,38,46),(0x12ada072282916f5f468888f,38,59),(0xbbbe17f17a7dade9c32ef49,38,61),(0xdaa1e02a77f9438234316b,39,39),(0x939bcbbfddb409de600feb6,39,43),(0x1749ed70daa4ef0297b20384,39,55),(0x65ba7c2118e7c92c5d0de1f,39,56),(0x21a970a065d30ecf68de64e3,40,47),(0xe55b99368a71c9896dbd43b,40,61),(0x104410545a4c73a3dfbc2f4a,42,51),(0x2466ccbdf18766df474ab223,42,54),(0xc0d71ae5a1d9297532631fa,42,55),(0x20b7ef715e2977945d28b25f,43,57),(0x21a7a92151fb37693f8bae0c3,46,51),(0x634c7f795fd9bd9e30360ab,46,54),(0x11d5842a00f9a1cfe090b831d,46,57),(0x855a0a0e56cdc5a55eb80e03,53,61),(0x2759d2cb5919b93e33437e9e1,60,60)]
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
theorem conclusion : AffineWireTree.Solves t17480 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17480

namespace W113Vega13.C00.N17482
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17482
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17482.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x11cb6cb9dc18b082f9c60f910,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020134020104]⟩,⟨2,0x304933a18e12aa002c361b98,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x10e6cd7eeb84c1cdaffbd0a9a,0x120101010001,[.raw 2 0x37dddfd 23 0x12f020a3c053905360533052b0216041404110a0c1413]⟩,⟨2,0x68ae03b7b10ee48729316470,0x120101011001,[.raw 2 0x37ddd7d 25 0x12f02030405390a370a3605350a33052e052b0614040e1e13]⟩,⟨2,0xc04cc2a12387709b0e12c182,0x210010001111,[.raw 2 0x3df7f55 10 0x13c020131020c020906]⟩,⟨2,0x4f59c7fddc563a75d24c90e0,0x1210010000111,[.raw 2 0x1df7fd5 12 0x13c0137012b060130020904]⟩,⟨2,0x43ec2993c281d2f0cc6175ee,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x592050e50f900e7dc01ea172,0x1200100111100,[.raw 2 0x1fdf55f 14 0x137020304013c0131012b020908]⟩,⟨2,0x2fdfd4f12441fe1d1835df8a,0x110102001111,[.raw 2 0x35dff55 10 0x1380201340131012b06]⟩,⟨2,0x55d0b6d842ca9ccef2de898a,0x100120111100,[.raw 2 0x37df55f 21 0xa3c05390531052c021f04180212020f0f11012b02]⟩,⟨2,0x4010df3cf8dff1e43186fef0,0x2100100111100,[.raw 2 0x37df55f 8 0x137020304012b02]⟩,⟨2,0x117cd8f953311a3b74c231b3e,0x120010001111,[.raw 2 0x37f7f55 29 0x13c021937193605310a2f1e2b1424041d041802150614021202112319]⟩,⟨2,0xcf6fc70e38dabda78b0c8762,0x1001010121100,[.raw 2 0x1f7775f 23 0x13402053c05330530052f0a240221061d02190a0c1413]⟩,⟨2,0x23b4ba5c500ac480911eb5c,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020137020304]⟩,⟨2,0x340a081a63ba6bfc9997f89e,0x110121000011,[.raw 2 0x35ddff5 34 0x2933c193901e131192e02932b0228032703c224281d1e1b1418141202de19013402]⟩,⟨2,0x530531849f268e9af0db340c,0x111001020011,[.raw 2 0x357dff5 8 0x132020134022404]⟩,⟨2,0x1a3025ac6a5d011242ce652e,0x110101001121,[.raw 2 0x35ddf5d 8 0x138020139020c04]⟩,⟨2,0x1d30c59e47a1c76b64eabbc2,0x1021101110000,[.raw 2 0x1f5d5ff 29 0x1937193605310a2f1e2b1424041d041802150614021202112319013c02]⟩,⟨2,0x2cd309d05ad8fea80f168dc,0x21101111000,[.raw 2 0x3f5d57f 25 0x5380f360531052f021d0218021704141411013c0137012b06]⟩,⟨2,0x27a7dba43c485ec12e2aab44,0x1020010100110,[.raw 2 0x1ff77d7 10 0x13302012f0209020306]⟩,⟨2,0x7e8d7380cacde4c795bbf8ca,0x1010010200110,[.raw 2 0x1df7fd7 32 0x133020a3c0f3b28390a361430282e0821141f081d161c0a183612081101a51b]⟩,⟨2,0x123c18ae021c0ad6b5eed1a2,0x110101211000,[.raw 2 0x35ddd7f 24 0x3c363c30232f012901280a210a201810019111012e020c04]⟩,⟨2,0xc0a0682fb47a35a0ba0aea2,0x1001012110000,[.raw 2 0x1f775ff 10 0x1340131012b06013802]⟩,⟨2,0x2b1f5b7666bc2a1cc78b0b12,0x210011000011,[.raw 2 0x3df5ff5 14 0x13c0131012b0601370209020306]⟩,⟨2,0xbb763800ca88dfa30ce484a8,0x110021000011,[.raw 2 0x35fdff5 26 0x13c0131012b06012a01290128012701261421141a461801af11]⟩,⟨2,0x388a22cea76d1ad5df184488,0x1001010110020,[.raw 2 0x1f775ff 8 0x139020c04013802]⟩,⟨2,0x22aae7de909378742b1a3716,0x1010111020,[.raw 2 0x3f7757f 12 0x13902030401380137012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17482.length) := [(0x92d7f0d043340a85bff4c1b0,3,38),(0xe4f959446a23a9fa8907db1c,13,18),(0x42666c3c17c1bd394a36a7322,13,56),(0x651f2c09b0fc71a695f227f8,14,14),(0x12f73fe78ce499c10e7066130,15,36),(0x97b9ff3c6724ce0873833098,15,60),(0xd65c5284006aab356d1ac922,16,47),(0x19482c74662e03f0d9494e4,16,55),(0xcde8b8e403e899f3b961f00,17,39),(0x3e7b30e639c23f00069972f0,18,18),(0x769f1bf424e42a50190d42c,18,25),(0x17ffc8d564833eb7e7e679c18,18,35),(0x139306bc79b1a6c2c181e234c,18,54),(0x18a02644d7258e30dacaa76be,18,55),(0x7c7c1f41d65a64ff4eecf260,18,59),(0x3e4f704916fb4a36174dd7a8,19,43),(0x4f594618b69591bc18c8af168,19,55),(0xf680e0b95c063a84cf0bc86,20,51),(0x43ae07aea57c3b00a989ae14,20,58),(0x86f3c52316ec84fdb165816,22,40),(0x860d4f96fbe0e5c840c25804,22,49),(0x7a6b48dc8072f4e7ce0d5418,22,59),(0x7a14e180a05587c747506496,23,57),(0x111cd43f7e4154d9f83d6e158,24,24),(0x3600efd3b7a61f1c0a3aec54,24,39),(0x9c4c2dc0c3c17ab11d2ca286,24,48),(0xb6fd3f48c67764cc50fefa50,24,49),(0x1346d2422112ba4e7b9e85c2c,24,57),(0xbe9fb80a48d4733ed38b52e,24,58),(0x8ee7dbcf708b11f34602c2cc,25,25),(0xef9fc448914fb3d632f6d7d8,25,26),(0xf9fe411cbc74cbc0333696b4,25,43),(0x7fe95f9c1c1f43f8ebe6321e,25,46),(0x5f41eb1d033120e301d6c846,26,49),(0x15b8d685b90029f06fda21e60,26,55),(0x50d55520226744ffda3440e2,26,59),(0x12faf48b439fec74291606b24,26,60),(0x1d9cfbd85fccb2cd29883272,27,43),(0x4963662fd18dfbd4ea7bbbca,27,57),(0x14b4b7447027d320600db902e,28,49),(0x14b30ba33c27c91998b39f2c8,29,29),(0x988ce7bf11e3b2e5e21d5e2,29,39),(0xa752d3dbf07026737173ffee,29,48),(0x1c4778aeb4258a086e4abbb52,29,49),(0x1017d36d3f9e731d4281879f2,31,51),(0xd2b5657a17541864322ff47c,33,36),(0x3c23e00dd46f6dd378a8552dc,33,49),(0xd0e2296601da2e53d52a080c,36,38),(0xc2e168c8ff6ab67d22329a,39,39),(0x515265275871f70dd6a946bc,39,43),(0x502965e31fee7da1e04d0a32,39,46),(0x1ea310b47323df1dcc7be030,39,54),(0x767133d52d4244b49421a27b,39,55),(0xce3dd2423a8a130cff1ce4fe,39,56),(0x238e9e98d418ff6f171621e4,40,46),(0x298303cc1122aec068c776b2,40,47),(0x2d2df0ad0b5a5c0cf7732b5c,40,54),(0xbf2b3b5ebd793e26fb05def,40,60),(0x54d3016b6a21e14e7513a7e8,41,43),(0x1f9e5a49946589a273a749ff,42,43),(0x390f9f970637443be57d2482,42,51),(0x45b845ca5e827acc73e3d894,42,54),(0x164093661915417d20a245ba,42,57),(0x1d6f621703db48308b1c9eac,42,58),(0x1b126eb0c1462d4e32325427,42,60)]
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
theorem conclusion : AffineWireTree.Solves t17482 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17482

namespace W113Vega13.C00.N17483
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17483
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17483.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x38e0ef5d451412d5e670a,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13c020304012d02]⟩,⟨2,0x22c4dc64f2da9dab9b9dc,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13c02012d020304]⟩,⟨2,0xdceae056e6a0384efe4e,0x110101021001,[.raw 2 0x35ddf7d 25 0x12f0203040a3905370533052b0221021a02180211020e0f13]⟩,⟨2,0x23685b71d1a259a1cf398,0x120101010001,[.raw 2 0x37dddfd 23 0x12f020539053605350a33021604140211020e1e031913]⟩,⟨2,0x4d9633b39224e98ae086,0x1100100121100,[.raw 2 0x17df75f 29 0x1370203040a3b14390536052f142b0821021d041802170216020d1e17]⟩,⟨2,0x1d91352c43eacdaefd348,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x14e8959a8fc3c2fdc9810,0x1000110121100,[.raw 2 0x1fd775f 8 0x134022404013202]⟩,⟨2,0x45936d359332ab45ecd84,0x1001010121100,[.raw 2 0x1f7775f 8 0x134020132022404]⟩,⟨2,0x96b86ac2bef6375e15e8,0x11011020011,[.raw 2 0x3d75ff5 29 0xa3b14390536052f142b0821021d041802170216020d1e170137020304]⟩,⟨2,0xb9d6ebce46e0ccd385b8,0x11011021011,[.raw 2 0x3d75f75 29 0x53b0f390a360a2f142b0421041f021d041a0418020d32031e19013702]⟩,⟨2,0x9f0b94d0aa6e2ef53de2,0x2011011001011,[.raw 2 0x3d75f75 8 0x12b020304013702]⟩,⟨2,0xc2b1756fcc4bd33e77bc,0x1021010101110,[.raw 2 0x1f77757 23 0x539053605350a33021604140211020e1e031913012f02]⟩,⟨2,0x32e0c908b4340a7bc8efc,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013c020304]⟩,⟨2,0x1b0b062efa7b813179a,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013c02]⟩,⟨2,0x4502f5b84cd9c1981e3a,0x120100111100,[.raw 2 0x37df55f 25 0xa3b0a3a14370536052f0a22061d0218021432031415012b02]⟩,⟨2,0x2b8410b6ac3b1a69554de,0x121101010001,[.raw 2 0x375ddfd 10 0x12f0209040133020304]⟩,⟨2,0x1aadf7357d47b15ba8e5e,0x110102001111,[.raw 2 0x35dff55 10 0x1380201340131012b06]⟩,⟨2,0x4b0f5432ab1053db1b3c,0x1010010201110,[.raw 2 0x1df7f57 31 0x133020304053c0f3b0537193101962e782c05283c1d041c04183e1202b117]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17483.length) := [(0xd26ac56c7516a35e2a010,3,23),(0xfb55b0f5da7c897214014,3,33),(0x28356ad029201be36a302,3,40),(0x312463f809238139a59ae0,12,18),(0x1dbe8e82719f0a8c41598,12,24),(0x52fc8ad244b34d53df24c,13,46),(0x2063d967984f85d265440,14,14),(0x25e8a6da5418c23777808,14,43),(0x4636370b748dfd64b53f6,14,57),(0x55f9cf7a98e2ac42d472,14,59),(0x12d20b6ca5e51c981c100,15,36),(0x1d20b103827f06cb77090,16,24),(0xa20cd85ae25329aa17f8,18,18),(0x9cff6e35bbb7e10f84bc,18,22),(0x8e81119f8ce224fc00964,18,35),(0xb30c8bf83bd87a27178dc,18,54),(0x10762173bc5ba18d0fcc9e,18,55),(0x10288f1653e500b0f211ca,18,57),(0x3e652aee7e835580de9ba,20,49),(0xb1e0d4a48b13f6b00c628,22,34),(0x7d50cb55fa98ba8f92078,22,43),(0x13ed53d7fae44a44eeaa8,22,49),(0x85dc106de207a80e4d14,24,24),(0x7e8a9cc610aceba6af8c8,24,36),(0x1e8722dce124c1e9664a,24,39),(0x8f7bd566b7bf616377c76,24,48),(0xb26165dd4f62b2db7732,24,51),(0x697a68c6b8b1ca4bdbd56,24,55),(0xe8e452c02d2fb3354286c,24,57),(0x139c4156a62fb3be0290f6,24,59),(0x3b485c75c92286abfb1b2,25,55),(0x56ad5de3c6008e95a782,26,53),(0x4481ffa472c4dac024bac,26,55),(0x6ee440274f0494208a9f4,26,57),(0xbdcd2fd311d0a23b8ba0,29,29),(0xa3f5e1d9c8fb6f60b3332,29,43),(0x154dfbf251e0679a6e0638,29,49),(0x4028b0cd45d4df236afdc,29,50),(0x1a6653679ada3b49bf2d6,29,57),(0x25511a0acb3e383f0ae4,31,33),(0x4ce54ef7e32f54057da8e,31,57),(0x6e4a0c647a6c531130902,31,59),(0x85231e66810e1027c382c,33,36),(0x952f179bda2cc3c0bec00,33,53),(0xa07fbdce50e8d0e4f5de8,34,34),(0x7c4a83b29ff7e5ecea94,34,40),(0x93fb07f416ebaa4b7543a,34,54),(0x8ed9f45971718413ce78,36,38),(0x2b5cdc167f4e12b1f0ada,36,48),(0xa9fab5ed1b2a408740cfe,36,54),(0x34e229b805520953a50a44,36,58),(0x2a0a83e0e0a38a9b2b73,39,46),(0xdada11ddd314ccf0885a,39,55),(0x18632d18de9f9ffd65702,39,58),(0x9641deddfde903c75928,39,60),(0x13a26988569305a788d14,40,43),(0x2ead91d51cc0159e6223,42,43),(0x7d8a28a5c897597bfcb74,43,54),(0x144a2d3d5f25d78cc4c9d3,43,57),(0xb4c95f4a2aa0acce0c8f5,43,60),(0xdc431254a4519cd1a9fac,46,49),(0x83dc8e823bcda8425734a,46,52),(0x6508a62db3bda08dfd431,46,54),(0xd6159b1789d65f71b3798,46,57),(0xfff2d5b4ad500522803b6,46,59),(0xb3ff6db22ae3e98ecc99d,47,47),(0x288d992c92b548102062e3,47,48),(0xc98cc48ae4ca8b64430a9,47,57),(0x644d659026b3ec77f655,47,58),(0xf00b4cecbddd238f45de3,48,56),(0x3b9e45d2c5a263c9628ef,53,57),(0x12a43cd6fa6bce06c6e6bb,53,59),(0xa3e54ddbb25bac5b5118,55,57),(0x3bd016852fbfa1c09c948,59,59)]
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
theorem conclusion : AffineWireTree.Solves t17483 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17483

namespace W113Vega13.C00.N17485
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17485.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x26bc2,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020134020104]⟩,⟨2,64928,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013402]⟩,⟨2,0x1f0da,0x120101010001,[.raw 2 0x37dddfd 10 0x12f0201330209020306]⟩,⟨2,19863,0x110121000011,[.raw 2 0x35ddff5 12 0x13701350131022408013402]⟩,⟨2,16557,0x1001010121110,[.raw 2 0x1f77757 8 0x134020104012f02]⟩,⟨2,55742,0x1021010101110,[.raw 2 0x1f77757 10 0x1330209020306012f02]⟩,⟨2,55934,0x1001010121100,[.raw 2 0x1f7775f 8 0x13402012f020104]⟩,⟨2,14139,0x1100102110100,[.raw 2 0x17df5df 8 0x12c020c04013702]⟩,⟨2,16368,0x100102111100,[.raw 2 0x37df55f 23 0x5380a3405331430052e0a2c0421021f04112313012b02]⟩,⟨2,27875,0x11012001011,[.raw 2 0x3d77f75 8 0x13702012c020c04]⟩,⟨2,60115,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b0205380a3405331430052e0a2c0421021f04112313]⟩,⟨2,29006,0x11021001011,[.raw 2 0x3d7df75 12 0x13702013501340131022408]⟩,⟨2,0x2115a,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13402240401370135013106]⟩,⟨2,27468,0x101101211001,[.raw 2 0x375dd7d 19 0x5340530052e021f021d021c04120f0f013302]⟩,⟨2,2110,0x1010010201111,[.raw 2 0x1df7f55 12 0x13302030200060131020904]⟩,⟨2,18118,0x11012001111,[.raw 2 0x3d77f55 10 0x1370202040131020c04]⟩,⟨2,80983,0x101101210000,[.raw 2 0x375ddff 12 0x13102090401330203020006]⟩,⟨2,39398,0x101101211000,[.raw 2 0x375dd7f 10 0x1300209040133020004]⟩,⟨2,10590,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13502013002]⟩,⟨2,4914,0x1100102110000,[.raw 2 0x17df5ff 10 0x131020c040137020204]⟩,⟨2,34527,0x1110120000111,[.raw 2 0x15dffd5 12 0x13502240401370134013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17485.length) := [(4026,0,0),(5998,0,1),(6364,0,2),(8003,0,3),(8235,0,4),(5834,0,5),(7691,0,6),(6302,0,7),(6075,0,8),(8485,0,9),(4189,0,10),(7265,0,11),(7579,0,12),(4402,1,1),(7236,1,2),(5756,1,3),(6746,1,4),(5665,1,5),(6079,1,6),(6266,1,7),(7920,1,8),(6005,1,9),(7009,1,10),(7511,1,11),(6715,1,12),(3161,2,2),(6456,2,3),(6510,2,4),(6465,2,5),(5763,2,6),(6856,2,7),(7154,2,8),(5033,2,9),(8077,2,10),(6725,2,11),(6230,2,12),(4300,3,3),(8232,3,4),(6235,3,5),(6342,3,6),(6574,3,7),(6232,3,8),(6938,3,9),(5303,3,10),(7538,3,11),(6887,3,12),(0x5fa674,3,36),(0xa471d,3,47),(4536,4,4),(4899,4,5),(6784,4,6),(6288,4,7),(7168,4,8),(7752,4,9),(4577,4,10),(7764,4,11),(7106,4,12),(4325,5,5),(7703,5,6),(6375,5,7),(4829,5,8),(7549,5,9),(6546,5,10),(5685,5,11),(6872,5,12),(3704,6,6),(5675,6,7),(4224,6,8),(7912,6,9),(6090,6,10),(6932,6,11),(7258,6,12),(3698,7,7),(7498,7,8),(5183,7,9),(7685,7,10),(6389,7,11),(5842,7,12),(4871,8,8),(3516,8,9),(8855,8,10),(6764,8,11),(5176,8,12),(4524,9,9),(5282,9,10),(7160,9,11),(7732,9,12),(3875,10,10),(5254,10,11),(5882,10,12),(4148,11,11),(7430,11,12),(0x7fa26,11,36),(3309,12,12),(77548,12,17),(0x1a9844,12,24),(0xe6bdf,12,29),(0xce0b5,12,48),(0xb5d35,12,50),(49286,13,49),(15033,14,18),(81945,14,49),(0x47136,16,56),(4414,17,46),(0x19e02,17,49),(0x5229d,18,45),(0x70b2b,18,51),(0x2fc17,18,52),(86970,19,49),(0x2e963,20,49),(13279,21,49),(0x26e68,22,49),(0xda26d,24,48),(90788,26,49),(0x379ee,29,48),(0xedcd1,29,49),(68287,29,56),(38607,30,49),(0x34ba0,33,49),(86195,33,56),(0x275f0,34,55),(0x20e85c,36,50),(0x3be26d,36,51),(0x1e68f8,36,52),(0xa780d,36,54),(11748,39,46),(18461,39,51),(6262,39,55),(7065,39,56),(0xd4105,43,50),(0x234d5,45,53),(0x43ec1,46,50),(0x4f33b,46,51),(0x13b7eb,46,52),(0x311c5,46,54),(0xdc4ee,47,48),(0x9db09,47,56),(0xd0c80,48,48),(0x98143,48,56),(60307,49,55),(0x823bd,50,56),(0x7564f,51,53),(34994,51,55),(0x6d913,51,56),(0xbd30c,53,55),(0x402fe,54,55),(0x315fa,54,56),(0x4b48c,55,55),(0x29593,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(30165,![4,4,0,0,2,1,0,-4,-3,-1,-1,2,0]),(83,![18,-33,14,3,-30,32,38,-7,-40,38,-36,-4,1]),(481,![4,-13,40,4,-4,9,-29,-4,12,-8,-11,5,-18]),(615,![6,10,-1,-11,-18,-10,10,5,-5,3,14,9,-40]),(592,![31,-2,-39,-2,22,8,-22,-9,-36,-26,40,17,-5]),(1040,![6,-34,-4,4,11,0,-6,6,7,-4,2,-40,-4]),(884,![6,-10,-12,5,3,27,20,-23,-40,40,-23,-8,19]),(419,![28,2,-2,19,40,-31,-5,-4,16,15,-25,15,2]),(495,![1,-40,-13,5,-15,16,0,18,-17,-1,12,-14,-13]),(36083,![4,0,-2,-1,4,-1,-3,-3,0,-2,3,-3,-2]),(1107,![36,-11,-26,23,31,-2,19,-8,-40,22,-25,26,22]),(324,![1,-15,20,40,12,4,-24,6,15,-20,-14,10,-1])]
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
theorem conclusion : AffineWireTree.Solves t17485 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17485

namespace W113Vega13.C00.N17487
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17487
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17487.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2ecb5,0x110101020001,[.raw 2 0x35ddffd 17 0x12f0205391e381e3401270a210c1a3c0d]⟩,⟨2,71699,0x120101010001,[.raw 2 0x37dddfd 30 0x12f023c39233823360a354b3419330f320227361614140a100a0d01f519]⟩,⟨2,33358,0x1021010101110,[.raw 2 0x1f77757 30 0x3c39233823360a354b3419330f320227361614140a100a0d01f519012f02]⟩,⟨2,91028,0x110101001210,[.raw 2 0x35ddf77 12 0x139020134012f012e020c08]⟩,⟨2,47490,0x110102001110,[.raw 2 0x35dff57 12 0x1390201340131012b020008]⟩,⟨2,71222,0x110101001120,[.raw 2 0x35ddf5f 8 0x139020138020004]⟩,⟨2,32010,0x1100102110100,[.raw 2 0x17df5df 8 0x12c020c04013702]⟩,⟨2,40910,0x11021001011,[.raw 2 0x3d7df75 12 0x13702013501340131022408]⟩,⟨2,52293,0x1011012000011,[.raw 2 0x1d77ff5 15 0x12b02013901340130012c0200020b]⟩,⟨2,0x1b290,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13502013002]⟩,⟨2,5506,0x1100102111000,[.raw 2 0x17df57f 16 0x130020c0401390134012f012e012b0a]⟩,⟨2,84110,0x101101210000,[.raw 2 0x375ddff 12 0x13102090401330203020006]⟩,⟨2,51090,0x101101210001,[.raw 2 0x375ddfd 25 0x1931192f01962e642c04280126321d3c120293110133020304]⟩,⟨2,16027,0x1110120000111,[.raw 2 0x15dffd5 12 0x13502240401370134013106]⟩,⟨2,12887,0x1100120110100,[.raw 2 0x17df5df 12 0x13501340131022408013702]⟩,⟨2,7936,0x111021000011,[.raw 2 0x357dff5 12 0x13701350131060134022404]⟩,⟨2,18931,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13402240401370135013106]⟩,⟨2,60585,0x1000110121100,[.raw 2 0x1fd775f 8 0x134022404013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17487.length) := [(1870,0,0),(3555,0,1),(3523,0,2),(3907,0,3),(3800,0,4),(3402,0,5),(3796,0,6),(3861,0,7),(3661,0,8),(3991,0,9),(3438,0,10),(3778,0,11),(3346,0,12),(69854,0,53),(1890,1,1),(3790,1,2),(3520,1,3),(3773,1,4),(3399,1,5),(3696,1,6),(3784,1,7),(3823,1,8),(3724,1,9),(3436,1,10),(3716,1,11),(3915,1,12),(1912,2,2),(3348,2,3),(3537,2,4),(3685,2,5),(3586,2,6),(3594,2,7),(3826,2,8),(3435,2,9),(3764,2,10),(3636,2,11),(4077,2,12),(2214,3,3),(3841,3,4),(3667,3,5),(3771,3,6),(3700,3,7),(3205,3,8),(4155,3,9),(3571,3,10),(3633,3,11),(2635,3,12),(0x678f5,3,46),(0xb4f97,3,48),(1918,4,4),(3634,4,5),(3700,4,6),(3533,4,7),(3442,4,8),(3740,4,9),(3622,4,10),(3696,4,11),(3404,4,12),(1597,5,5),(3790,5,6),(4207,5,7),(4014,5,8),(4138,5,9),(3328,5,10),(3836,5,11),(3614,5,12),(1831,6,6),(3494,6,7),(3491,6,8),(3609,6,9),(3727,6,10),(3632,6,11),(3480,6,12),(1601,7,7),(3330,7,8),(3231,7,9),(4130,7,10),(3442,7,11),(3575,7,12),(1846,8,8),(3102,8,9),(3978,8,10),(3531,8,11),(4234,8,12),(1756,9,9),(3979,9,10),(3483,9,11),(3058,9,12),(1688,10,10),(3761,10,11),(3826,10,12),(1801,11,11),(3632,11,12),(0x74bbd,11,46),(0x19c7c7,11,47),(2451,12,12),(0x311be,12,18),(0x8e23c,12,29),(0x1b7c16,12,49),(0x2d67e3,12,53),(47380,13,49),(0x193b4,14,29),(0x2edf3,14,43),(0x3f720,14,49),(0x23407,14,56),(86464,16,46),(0x2b6e5,17,49),(28161,18,26),(0x2a9a5,18,45),(0x2c2e2,18,56),(54809,19,49),(0x3f8f5,24,36),(4900,24,39),(31859,24,43),(0x59f6c,24,49),(98081,24,55),(56905,24,56),(0x31119,24,57),(0x64182,25,49),(0x5169d,26,53),(50405,29,43),(0x4f922,29,45),(0x8462a,29,49),(0x63628,33,49),(0x9ddb3,34,45),(0x2ee473,34,47),(0x461a5,34,48),(0x4e2cd,34,51),(12676,36,38),(0x3dce0e,36,47),(0xae0ce,36,49),(0x39c4ab,36,51),(0x58d735,36,52),(0x2797f0,36,53),(0x54048,36,55),(0x2c9abb,36,57),(18377,39,46),(58191,39,57),(5038,42,49),(0xce765,43,43),(0x75135,43,56),(0x34182,44,49),(0xfad0e,45,53),(0x32741,45,55),(0x51114,46,51),(0x30012,46,54),(39032,46,55),(0xd221d,46,56),(0x26db9,46,57),(0xd716c,47,47),(0x7f6df,47,48),(0x1c95fa,47,55),(0x2b1c5,47,56),(0x147527,47,57),(0x85e9b,49,51),(76665,51,53),(0x60778,51,55),(0x1aa6d6,52,53),(0x2cb40,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(13384,![1,4,0,0,3,-2,0,-2,-1,0,-3,0,1]),(774,![7,40,4,-1,35,-20,4,-20,-10,-1,-25,3,8]),(283,![18,15,-4,1,-4,39,-11,-40,-27,-36,32,-15,-4]),(79,![11,-6,-14,31,9,1,5,1,-18,18,-4,0,-40]),(0x18b7f,![1,2,1,-1,-3,-3,3,-1,1,-2,3,4,-3])]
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
theorem conclusion : AffineWireTree.Solves t17487 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17487

namespace W113Vega13.C00.N17490
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17490.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x30d2e10fdccb35f0c9,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13b0130012b06012d020304]⟩,⟨2,0x17e0b51b29afdc5963,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13b01370130020c08012d02]⟩,⟨2,0x300fb1fa00ae35e60d,0x1102111000,[.raw 2 0x3f5f57f 12 0x13b0137013006012d020c04]⟩,⟨2,0x254f8b6b668b82715d,0x1102110000,[.raw 2 0x3f5f5ff 14 0x13b0137013106012d020c020306]⟩,⟨2,0x218a20fcf9f1b191c,0x1102100110100,[.raw 2 0x17df5df 8 0x13b020b04013702]⟩,⟨2,0x857d8aa098f82b0b3e,0x120101010001,[.raw 2 0x37dddfd 29 0x12f020a3b283a2d3805370a360f351433052e02272016021446037819]⟩,⟨2,0x449e1af8e45f6924e,0x1001010120001,[.raw 2 0x1f777fd 8 0x13902013a020104]⟩,⟨2,0x3bd119ffdd37e7422e,0x1001010121100,[.raw 2 0x1f7775f 8 0x134020132022404]⟩,⟨2,0x179c2a24fba306158c,0x1002100110100,[.raw 2 0x1fdf5df 8 0x13b020137020b04]⟩,⟨2,0x60443f6ea4ec355934,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩,⟨2,0x19e1021b4b6cfd65c6,0x1001010121110,[.raw 2 0x1f77757 8 0x134020104012f02]⟩,⟨2,0x13983a952a87ac1ce4,0x1021010100110,[.raw 2 0x1f777d7 40 0x1af3b01af38029336029335048d3301af2e022a052703261e1d0a166e14460e08cc1b012f020304]⟩,⟨2,0x1c801961b614c8a262,0x1021010101110,[.raw 2 0x1f77757 29 0xa3b283a2d3805370a360f351433052e02272016021446037819012f02]⟩,⟨2,0x1fd9abc8918c90bc6e,0x110101021110,[.raw 2 0x35ddf57 8 0x13a020104013902]⟩,⟨2,0x70b6c091acb5d90fe,0x12011001011,[.raw 2 0x3df5f75 8 0x13702013b020b04]⟩,⟨2,0xf270e9b97e892e860,0x11021001011,[.raw 2 0x3d7df75 12 0x13702013501340131022408]⟩,⟨2,0x3dfe0707b268bde2c,0x1112010000111,[.raw 2 0x15f7fd5 10 0x13502013b0137013006]⟩,⟨2,0x168375fc0526bfac2c,0x1011010200111,[.raw 2 0x1d77fd5 30 0x373b373937356e33372f372e062a3c1d261a7e163c15260f04bf19013002]⟩,⟨2,0x1513d2b93361d5f4d0,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13502013002]⟩,⟨2,0x82e5d30361ef2e49a,0x112011000011,[.raw 2 0x35f5ff5 12 0x1370135013106013b020304]⟩,⟨2,0x17b2be5894a02f8a8a,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013b01370130020c08]⟩,⟨2,0x10f58990c0bbd99a5c,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x19b049a8d28de54764,0x111021000011,[.raw 2 0x357dff5 12 0x13701350131060134022404]⟩,⟨2,0x5c41447a7ae81b84,0x1110120000111,[.raw 2 0x15dffd5 12 0x13502240401370134013106]⟩,⟨2,0x15008b8869a04606ae,0x121101010001,[.raw 2 0x375ddfd 10 0x12f0209040133020304]⟩,⟨2,0x151265432810a7a6bc,0x110121000011,[.raw 2 0x35ddff5 12 0x13701350131022408013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17490.length) := [(0x7c4af82224b52d7d44,3,15),(0x104a45cc0f6477b988,3,40),(0x9ceba0b96892318f0c,12,13),(0x20c56a1a730069cf020,12,17),(0x943d232c8f5924f43c,12,26),(0x253ad4c2665315cc54,12,33),(0xf43b70b57f8d252ebc,14,53),(0x34ddc8c6550f0e5938,14,56),(0x1f09e923fa5472c5980,15,36),(0xa6b6222e5470b5b0c,16,24),(0x1f465ccdee44ad6f19c,18,35),(0x9d70fa1e1a2a8dc0fa,18,49),(0x75ff455753315b21b0,18,50),(0x6e8c23fe5ace6134a6,18,54),(0x14e67970309193e4536,18,56),(0x690434183705638850,18,59),(0x9f0cea1813004358ca,20,49),(0x6cf7698f1bfea90a48,20,51),(0x4899132890dcab5600,22,34),(0xbb7530aea14cf69c0,22,49),(0x1904029465812bc654,24,24),(0x8bb1751df6028ee450,24,46),(0x144473c7024662dc0c6,24,48),(0x81d9517f3b779cdbb2,24,51),(0x5fb30e0969ea577302,24,56),(0xb21e8109712a6b54d0,24,57),(0x9d12b8946654eec6c,25,29),(0xb71bdb08c65712dae8,26,36),(0x7f45ce152012065ede,26,53),(0x6d53ec1706c139c2ae,26,56),(0x72c4746d0cc809a86,27,48),(0xeccdbdca111521228a,27,49),(0x9d3b06595762c76e0,29,48),(0x13b36cd5aa9701641bc,29,49),(0x7bca94b59d4f5c25c4,29,50),(0x6e9ab0cc937cfe236a,29,51),(0xe6e2f339ed26e3a106,29,56),(0x2a1266f3150b88e72e,31,55),(0x3eb88f6fe8e27cbbc4,31,56),(0xc90454fc0c7e004c00,32,36),(0xb2dcf4704b023c50c,33,33),(0x1b85457888a1343b580,33,36),(0xf2acd820853e1f778,33,56),(0x2158891466f8a46ee4,34,40),(0x148cc4de6f4cd60c130,34,54),(0x2aaa698a3a10dd78730,36,58),(0x4247ddc1a2970af6,39,39),(0xebb4b8acadc00a62b,39,46),(0x245bda038aeca1bf01,39,51),(0x67d0d632245833a55,39,55),(0x64e80e19aec42646b,39,59),(0x1c1d74402fef12cdf,40,48),(0xcc03b7d5fde2a8979,40,55),(0x28003ae5164e1e6fb,42,49),(0x1314a4ce2df706e7a6b,43,43),(0xa4690cdc62a6ed3be5,43,56),(0x3632b2fab129b8f62d,46,46),(0x23d11732cd7759ac242,46,51),(0x58026a0d6ddbdb6891,46,52),(0x9d41067a3f5bd409c8,47,48),(0x944de3cf82deaae7e4,47,55),(0x407e6df133a69e4b5,47,56),(0x112713a3a93faa64fe6,54,59),(0x7fa79fc527786aa9d3,55,55),(0x18977cceaf358a08c54,56,59),(0xda741762df1dc239e3,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t17490 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17490

namespace W113Vega13.C00.N17491
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17491
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17491.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x28600cbf4206048c404aa28,0x120101010001,[.raw 2 0x37dddfd 23 0x12f0205380a360a350f33052e06140211020e32032313]⟩,⟨2,0x260057cc91334967cf7f354,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020134020104]⟩,⟨2,0xcfc3ecf6bc7bef4336775c,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13502013002]⟩,⟨2,0x22800e36896e96d89adac1c,0x11012000111,[.raw 2 0x3d77fd5 12 0x13a012e012b060130020c04]⟩,⟨2,0x2cd6ac74dd747f2bc94382,0x11012001111,[.raw 2 0x3d77f55 10 0x1370202040131020c04]⟩,⟨2,0x1b31ddfbb775a35ca806366,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013102]⟩,⟨2,0x8fdd8521466d007c779b58,0x110101021110,[.raw 2 0x35ddf57 8 0x13a020104013902]⟩,⟨2,0x13ff4673e8975c1f1da08f0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020130020204]⟩,⟨2,0x189e5638cfb4994fd954a80,0x1021010101110,[.raw 2 0x1f77757 23 0x5380a360a350f33052e06140211020e32032313012f02]⟩,⟨2,0x303892ab4dd10394e468c8c,0x1001010121100,[.raw 2 0x1f7775f 21 0x13402053b053805330a2f0a240421041d02131911]⟩,⟨2,0xb1c09641e65c719f963108,0x100102111100,[.raw 2 0x37df55f 8 0x130020204012b02]⟩,⟨2,0x53ca4d6ee1390a46d7ba10,0x1100102111000,[.raw 2 0x17df57f 12 0x130020c04013a012e012b06]⟩,⟨2,0x2db70c5f93cc637ec977aa0,0x1001120110100,[.raw 2 0x1f5f5df 29 0x53814351e33232f052e192c012a0a1d08193a180213040e7319013b02]⟩,⟨2,0x3e4138f2020b8de84a49ec,0x101101210000,[.raw 2 0x375ddff 12 0x13102090401330203020006]⟩,⟨2,0x294a32c99b76602159e85f2,0x101101210001,[.raw 2 0x375ddfd 23 0x5390531052e052c021d021c021b041214110133020304]⟩,⟨2,0x74a7b6d1a876b1b77b5126,0x121101010001,[.raw 2 0x375ddfd 10 0x12f0209040133020304]⟩,⟨2,0x1c572e3b73bf68a37591690,0x110121000011,[.raw 2 0x35ddff5 12 0x13701350131022408013402]⟩,⟨2,0x6e3234613dee3dd1a1ee24,0x110021001011,[.raw 2 0x35fdf75 29 0x13b02053814351e33232f052e192c012a0a1d08193a180213040e7319]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17491.length) := [(0xd8fe99b1af35c2e4a00c8,12,14),(0x202ee873d264d1f75f736d0,12,17),(0x117d4ed6e5bb86600bb1020,12,18),(0x12181318286af27f615d927c,12,19),(0x1163c91dba3733ca07658d24,12,26),(0x84f18090be7ef9c265afec4,12,29),(0x3999ff399c429b304bfef4,13,46),(0x1de277e2f840fae70730834,14,14),(0x45e07296bd42826147be64,14,36),(0x509ff400637dc0fb1e1e4,14,39),(0x2122db69a7357612f466c0,14,43),(0x655673864b01184d37f355e,14,59),(0x599c445f36666f5d055c28,15,46),(0x5a1a5e6b605f4559798d232,17,49),(0x186eed7a13aecde12c6be4a,17,59),(0xa8ee85242b075308a2554c,18,18),(0x2f5bd7ea11ea17b484ea4f4,18,43),(0xb6b80c3b3b619a5cf5c95f0,18,49),(0x2b2881fe359cdb142345c28,18,50),(0x63437a0c78f125f6076775e,18,56),(0x2d42ddbaabf5ac2a5ed9e48,18,57),(0x752937a9ec9f74cfc7597d2,18,59),(0x3fa6fb4039a82ff4253ca,20,39),(0x4a1c1ff45ca4046235abab0,20,51),(0x103cd60a420eee3b1796c62,22,49),(0x101f2f61ae87f916bf81e8ca,22,59),(0xcafc9ba548b395de3197a4,24,43),(0x6e6b50cdf238d463abce94e,24,51),(0xd1eccbce57dce089b7e7cc0,24,57),(0x1fcc22c1649ca386548865e,24,59),(0x254a42a58eebc34782006b8,25,46),(0x407b03cc4dad6f3e2e461c4,25,53),(0x119da63eb32db934595fe7c,29,36),(0x510ccd8f2d67a8fa06d7548,29,43),(0xb0009d42c905fe3b34cbbba,29,47),(0xbba46de556d49eb6b5ab948,29,49),(0x5f301182a6b4d4e6e80e650,29,56),(0x214ac2881cd96e09c995b8a,29,57),(0x887286381373a49b161dec,29,59),(0xf1f67374bf7c0ee844125a,30,46),(0xc4570d80f3f70d09a1766,31,39),(0x5618e16275921ab9816a26,31,46),(0x39f66e66ab865b5f92b9012,31,49),(0x18a15191011c2a19bba8562,31,51),(0x6d97accf0770485f26f88b0,32,36),(0x39b391fbc15e164b489bba6,33,49),(0x6de883df5886c5ed602b5c,36,38),(0x994a5f102e1e0094725aac,36,39),(0x29fa2657d72462f3c7f4abbc,36,51),(0x1c5664c7f12ae6323eef3eba,36,53),(0x165fa066150c22d9280d956e,36,54),(0x4c76dcd6232dbe42d4303a08,36,58),(0x441885b3e8639977bb97d2,38,46),(0x2ef5438de53f4a18d8faff,41,46),(0x56952c6250c54a010ce913c,43,43),(0x26cdefe6ec3c29643a6c118,43,53),(0x912a1742f85ab906b8f1ea6,43,56),(0x29ada6a1298a1fb2c12d53f,44,46),(0xafc1a7fff7a4ca8f0ea227e,45,46),(0x10a020f5290630071b4340d9,46,56),(0x8818f161f46efa38b172fd3,47,56),(0xa87325b42a86b994555f01,47,57),(0x1fcfde7672351319a46ad2d8,47,59),(0x8ad0614d708055fed60daa4,49,55),(0x57a070ca1bc5ff4075ad650,51,53),(0xffd4b16ea696d8c1ada5bc,53,57),(0xac1bbbf88f45f622a63f7d0,53,59),(0xa8fbfb03b8a2c719d6344c0,55,57),(0x4fe2809bfc26fabed9e82a1,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x17e4ad4eca37058aa891604,![2,2,1,0,2,1,-1,-4,-1,-1,1,0,0]),(0x112280b8bbcb383bd84aa98,![2,3,-1,0,3,-4,-1,1,1,2,-4,2,2]),(0x43fd4af2657afab6f0eab7c,![4,-2,0,0,1,0,0,-1,-3,-1,1,1,0]),(0x2b6228d07e63a7501ae40,![22,34,-27,11,-27,-32,37,10,-40,40,25,2,-25])]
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
theorem conclusion : AffineWireTree.Solves t17491 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17491

namespace W113Vega13.C00.N17492
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17492
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17492.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4bf7f07fab6949a,0x1001010121100,[.raw 2 0x1f7775f 21 0x13402053a053805310a2f052b0621021d02101411]⟩,⟨2,0x11bfb4edf744c78,0x11012001011,[.raw 2 0x3d77f75 8 0x13702012c020c04]⟩,⟨2,0x4ed433b21bbe5a8,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x1c3b0814fb17126,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x1aeb492147a20f0,0x120101010001,[.raw 2 0x37dddfd 23 0x12f02053805370a360f351433052e0614041132032813]⟩,⟨2,0x3450159a9c73d0,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x1db2e397be503a4,0x1001020111100,[.raw 2 0x1f7f55f 12 0x13402013701350131022408]⟩,⟨2,0x5fd9595b09254dc,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4439aac9596a14,0x11021001011,[.raw 2 0x3d7df75 12 0x13702013501340131022408]⟩,⟨2,0x2a92c8e5adbd9d8,0x1011010200111,[.raw 2 0x1d77fd5 29 0xa390a3514330a2f052c012a0220081d061a0418121604154619013002]⟩,⟨2,0x27089f070ed16b2,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013102]⟩,⟨2,0x60a96ee65dc8c6,0x1001010120110,[.raw 2 0x1f777d7 10 0x138020204012f020304]⟩,⟨2,0x30aad6fca3c9bc,0x1100102110100,[.raw 2 0x17df5df 8 0x12c020c04013702]⟩,⟨2,0x446d61819470e20,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13402240401370135013106]⟩,⟨2,0x14eff9fa4225104,0x110121000011,[.raw 2 0x35ddff5 12 0x13701350131022408013402]⟩,⟨2,0x83fd205b89a9de,0x111021000011,[.raw 2 0x357dff5 12 0x13701350131060134022404]⟩,⟨2,0xc5e4cbf3b280a6,0x101101210001,[.raw 2 0x375ddfd 23 0x5390531052e052c021d021c021b041214110133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17492.length) := [(0xd5e0f3217a9a998,3,13),(0x6c8d3d65786558,3,22),(0x1efdbc9af1e9cf2c,3,26),(0x4cba330b391ce0c,3,40),(0x19c7170cf1bc89d2,3,53),(0x6f8a8c946ed5730,12,13),(0x165b667b3ec1ad04,12,14),(0x1695689dd5806d8,12,17),(0x2e311d5774cb21fc,12,26),(0x15729e9752920d14,12,29),(0x10b3c5e07e1599e0,12,33),(0x14d5d742a48caf70,12,56),(0x524f6da5694794,13,24),(0xe5e863ff7821eb2,13,58),(0x451d5477d39e6ec,14,14),(0x23bf0dc2933dc00,14,17),(0x117937e1cd46b30,14,24),(0xbe191d4677de6,14,39),(0x5f62c2fe8e247e0,14,48),(0x1839fc8dbcbd7d4,14,52),(0x193a8932aa6b12d2,14,58),(0x4ae15aa0508440,16,53),(0x115b35f7e0c5ce0,17,43),(0x1b9544ad74042bd2,17,49),(0x4f5073be4ceaa92,17,51),(0x19d61005d929250,18,33),(0x1657d20e4ce188dc,20,36),(0xa6b71fe479508,20,39),(0x494e2623ddcf8c8,20,49),(0xc39ad878c404a82,22,45),(0xbaf8f0be33e5aba,22,48),(0x170db0d67eecd6ee,22,51),(0x913dd17540d678a,22,58),(0x26792c7cc34c330,24,24),(0x2111f73f243a2cc,24,31),(0x256d37c6c03cc2a,24,52),(0x7c95c5b05796d4,24,53),(0x8a4918e418c0aec,24,56),(0x406a97fde7133f8,24,58),(0x2208092bafb926c,26,33),(0x9d83354d87ea526,26,58),(0x4b4e018dfc00eb8,27,55),(0x2a59fb1cd99ac40,29,29),(0x11491966e9320dc,29,36),(0xd88a903e677b90,29,43),(0xfed4bcc28096824,29,49),(0x18171b89dc4fac12,29,58),(0x74ddea2c3f71cc,31,34),(0x9d1c10c64e92fc,31,39),(0xa514b05e0712a,31,40),(0xea0593e8afa4e54,31,47),(0xa968059530e11ea,31,51),(0x11083b42c0fdd6ec,31,53),(0xb838b23a8eef2f6,31,54),(0x38243cafd36ce80,33,33),(0x115c5d46c1c1d68,33,58),(0x29ec49c6e09608dc,35,46),(0x2ab0cd8c77e810,36,38),(0xe11a41823fbb658,36,47),(0xf8861750235ce4,36,54),(0x1afb94e5b05be4e,38,58),(0x1250a9dff3a034,39,55),(0x1449a0184590c12,40,47),(0x60911dcbcaad18,40,58),(0x60265ac071efaf2,46,48),(0x1ca2fa770a84d6,46,55),(0x1111d8d4de7822c,47,48),(0x13dc539adb607a70,47,51),(0xd7d65d07d3cf76,48,53),(0x10ead344e015a74,53,56),(0x10d45caf47515e9,53,58),(0x2999d744414635a,55,55),(0x1ff5004cb6beb87,55,58),(0x18ab08f398105e66,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t17492 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17492

namespace W113Vega13.C00.N17494
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17494
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17494.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x3e79095e8fe130,0x1000100111200,[.raw 2 0x1fdf57f 10 0x136020304012d020904]⟩,⟨2,0xa2bf1d2c31931c,0x1000100121100,[.raw 2 0x1fdf75f 10 0x1360203040132020704]⟩,⟨2,0x84d8b75208f4,0x2000100111100,[.raw 2 0x3fdf55f 10 0x136020304012b020b04]⟩,⟨2,0x3cb3884a4cc630,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13602012d0209020306]⟩,⟨2,0x501e13f711c57e,0x2000100110100,[.raw 2 0x3fdf5df 10 0x13602012b020b020306]⟩,⟨2,0x197ec9fa3592612,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1360209020306012d02]⟩,⟨2,0xee24f76f778c40,0x120101010001,[.raw 2 0x37dddfd 10 0x12f0201330209020306]⟩,⟨2,0x2b3ee946d63f40,0x1102111000,[.raw 2 0x3f5f57f 10 0x135020904012d020c04]⟩,⟨2,0x1c970fa77acba84,0x1001102110000,[.raw 2 0x1f5f5ff 19 0x13601350131012b020c0409020d012d020304]⟩,⟨2,0xbf6398fc373804,0x1001102111000,[.raw 2 0x1f5f57f 10 0x135020c020906012d02]⟩,⟨2,0x250ccb913d100d2,0x121101010001,[.raw 2 0x375ddfd 10 0x12f0209040133020304]⟩,⟨2,0xf5c0a2ecaae114,0x110101020011,[.raw 2 0x35ddff5 8 0x132022404013402]⟩,⟨2,0x178c14fee36b73e,0x1000110121100,[.raw 2 0x1fd775f 8 0x134022404013202]⟩,⟨2,0x1c452b506687ce,0x1001010121100,[.raw 2 0x1f7775f 8 0x134020132022404]⟩,⟨2,0x453e6e8711258c,0x111001020011,[.raw 2 0x357dff5 8 0x132020134022404]⟩,⟨2,0x767cba465fb9c,0x111001021011,[.raw 2 0x357df75 10 0x1320203040136020704]⟩,⟨2,0x48054252cdb838,0x111011020011,[.raw 2 0x3575ff5 10 0x1320207040136020304]⟩,⟨2,0x10d933f2254682,0x111011021011,[.raw 2 0x3575f75 10 0x1320207020306013602]⟩,⟨2,0x81e4c6673a3ec2,0x111011000211,[.raw 2 0x3575ff5 10 0x12d0209040136020304]⟩,⟨2,0x5aee885ba94f74,0x2111011000011,[.raw 2 0x3575ff5 10 0x12b020b040136020304]⟩,⟨2,0xae249b8b3408ea,0x111011001211,[.raw 2 0x3575f75 10 0x12d0209020306013602]⟩,⟨2,0xcb2e2f0d0df98,0x2111011001011,[.raw 2 0x3575f75 10 0x12b020b020306013602]⟩,⟨2,0xdd0ee32a1e068c,0x1001010121110,[.raw 2 0x1f77757 8 0x134020104012f02]⟩,⟨2,0x8b03b6d053fbfa,0x1101210001,[.raw 2 0x3f5ddfd 29 0x5360a350a2f0f2e0a2b021d021c02180212021114150133020b020306]⟩,⟨2,0xa2612818bd4804,0x101101210001,[.raw 2 0x375ddfd 25 0x1931192f01962e642c04280126321d3c120293110133020304]⟩,⟨2,0x943a92721cce7a,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17494.length) := [(0x78ec08353c0cb0,1,29),(0x58461157b4c0d8,11,19),(0x66aafbdac598154,11,26),(0x8d6d282067a82f0,11,33),(0x5427eb64a7268a4,11,54),(0x1461ae6b0fc2008,13,18),(0x2c140b6aa5e66e0,13,24),(0x1c634c33d57fec,13,36),(0x87ad1f76ea0f04,13,43),(0x11c6716ba566490,13,46),(0xb3fa207c516900,14,14),(0x19b8a1108de1918,14,18),(0x2a33c906d4d77a,14,39),(0x19668c47218e0ac,14,43),(0x16e65f519271f08,14,46),(0x1d40796fa14b2c0,15,36),(0x116076da0a7f7f4,16,16),(0x2ade21e72c0788a,16,47),(0x474b6b720842fae,16,51),(0x22956d9f647d2c,16,54),(0x27eb70ba5736bc4,17,54),(0x1307f3d5c187ddcc,18,35),(0x2a1491634356ef2,18,48),(0x9e49080a8fbb132,18,50),(0x15f2d294d075f0e,18,51),(0xba2d25e3471954a,18,52),(0x5f2260664083206,18,53),(0x1c7499465845fec,19,54),(0x16bf756e60e300c,20,46),(0x4127e4387aaa938,20,49),(0x2c43e591af60ffe,20,51),(0x72ed2f78353704a,20,53),(0xa2b7d04a758012,21,46),(0x30be6bd555e90fe,22,43),(0x36575986ef509c,24,26),(0x1d06111a92461c8,24,46),(0x52bb6f940b45642,24,52),(0x6295838b2c7003e,24,53),(0x13f15f729a07cb8,26,29),(0x422ba251c72c474,27,46),(0x8ab83232bb4e292,27,53),(0x9f448a461828d6c,29,49),(0x8ccf5bc5669e9ce,29,50),(0x2008f2de68b5ec0,31,31),(0x10eabb21726e84e,31,47),(0x1c7ed1dd325c93c,33,36),(0xbc7bb35b14aa0e,33,54),(0x4532b064ab8498,34,40),(0x1506d788955ddfc,35,43),(0x22352636a5ff2144,36,48),(0x118ac20f832be378,36,50),(0x14c8a04a15401884,36,52),(0x196fd8ded79287,38,46),(0x2b55f76e12eaec,39,43),(0x1d8533796d453c,40,43),(0x6e8771950f0346,40,47),(0x30c3474c7b6a80d,43,46),(0x1e3706f3ba0a389f,43,50),(0x3d3c343d411d9da,43,52),(0x27bec2dc30d4f2f,46,46),(0x54862548bc5104,46,50),(0x324caf2dfbdb53b,46,51),(0xb28afc668a9c2c2,46,52),(0x360f99cea5ff96c,47,53),(0x5bfcf77d1d4c41,48,54)]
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
theorem conclusion : AffineWireTree.Solves t17494 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17494

namespace W113Vega13.C00.N17496
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17496.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x10fafbbe470031cd0,0x120101010001,[.raw 2 0x37dddfd 10 0x12f0201330209020306]⟩,⟨2,0x13d19cc48668014e0,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x102bf4a7a858f28ac,0x121101010001,[.raw 2 0x375ddfd 10 0x12f0209040133020304]⟩,⟨2,0x52dc6a358d86f63e,0x111001020011,[.raw 2 0x357dff5 8 0x132020134022404]⟩,⟨2,0x11ec765e1a22e73f6,0x1102111000,[.raw 2 0x3f5f57f 10 0x135020904012d020c04]⟩,⟨2,0x72da04fa57b8a124,0x1001102111000,[.raw 2 0x1f5f57f 10 0x135020c020906012d02]⟩,⟨2,0xc4a4f7b441ac9c52,0x1001010121100,[.raw 2 0x1f7775f 8 0x13402012f020104]⟩,⟨2,0xea3f944a3b03d6ec,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x21e50ff728f72c62,0x1101210001,[.raw 2 0x3f5ddfd 18 0x135012f012e020c02090a0133020b020306]⟩,⟨2,0x6e92ac51484bd998,0x1000110121100,[.raw 2 0x1fd775f 8 0x134022404013202]⟩,⟨2,0x140726be3a67b6c2,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x41db1c6bab8e1596,0x100102110000,[.raw 2 0x37df5ff 19 0x131020535052b022102180216040e0a030a0f]⟩,⟨2,0x31a21aecd82a83de,0x100101211000,[.raw 2 0x37ddd7f 27 0x130020f341433142f052e012a061d041a021810160213020e3717]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17496.length) := [(0x259894bcca9e29130,1,1),(0x281c9632a59317d4,3,16),(0xc4321646adc146d8,11,33),(0x1f907bf6a865482c,11,40),(0x24e47787513af748,11,41),(0x79027890b264c20c,13,13),(0x40cc3c944aa2ccce8,13,36),(0x136a3e873eba1b508,13,43),(0x10804093d471918c0,13,55),(0x12237dceffe46f700,14,14),(0x60aa756022b47230,14,24),(0x46d446be0d79ec54,14,29),(0x2807686aca0be984,14,46),(0x2b7875cdbd936922,15,48),(0xd48121c7347ae26c,16,16),(0x169c9849e365f5824,16,53),(0x89bb71ddfc6dcda6,17,49),(0x39ea2feafb4a1de0,17,55),(0x18814280515d65512,18,48),(0x529ba730ad998e46,18,49),(0x259e6ee20afeb5bee,18,50),(0xfee67d3fd67d1d3c,18,53),(0x106a2b8edcd086376,19,49),(0xa1203c89f7e2add6,19,50),(0x159e9c5e10a804d82,20,53),(0x34d53f7bed135d99c,22,34),(0x1fb5219a95580bfd0,22,35),(0x82a79f6626d606f4,22,53),(0xc60450dc054adbec,24,24),(0xa25a83b942532ba0,24,43),(0x516d34165ef417992,24,45),(0x5d00252de9f5487bc,24,49),(0x19e2122b177c0ce14,24,51),(0xbd4955e307bab372,24,52),(0xc1d8e5afc9b23b90,24,53),(0x27c6130e21671bdb8,24,55),(0x177b62c91935f8d6a,26,48),(0x923a11d0e9fa0440,26,53),(0x442be35993e81d1cc,26,55),(0x3329d79f539fb0f6,27,49),(0x271672d036cd2a588,28,53),(0x737b2d332e12dcc0,29,29),(0x2e2c4000f768cc6,29,39),(0x1287a08bb18eba1c0,29,43),(0x50eafdad4f605f1d6,29,49),(0x8cb0a53b10f1bd4,29,54),(0x16a71a6f90def1ec,31,31),(0xbe9eef34830218e0,31,45),(0x3b9a3d9bda98507e,32,46),(0xd9f7d83dd3bdab64,33,33),(0x792332ba47de99e8,33,36),(0x277898f0c45243f4,33,48),(0x3aa230d3340e3b286,33,49),(0x8d6fee529f50322c,33,55),(0x2dd5592c89b4d1008,34,35),(0x313a1163390e77e3a,34,48),(0x14c44faa6ebe587f0,34,54),(0x191f1587c213ef2d6,35,46),(0x7442c5c91af5e579e,36,52),(0xe1be08a8f31b9,38,46),(0x144f5f3302ef494c,38,49),(0xb9df6b3a47d03be,39,43),(0x1fb2880fa06f501d,39,51),(0x3e37ef6aac083983,39,53),(0x151db40f43311990,40,52),(0x150d1e5e4692466,40,54),(0x87474fc696e0c600,44,49),(0x18af4251fbfdebc58,45,46),(0x158793f89233de6d6,45,47),(0xceec39594a6bfdee0,46,50),(0x97a16e018c75343e6,46,51),(0x11bcdeaf63ef377e0e,46,52),(0x32362b6730e2b8d0e,46,53),(0x115c5e61183753107,46,54),(0x375a7639be9b46d61,47,48),(0x15a3930e26cc4464f,47,54),(0x6cf63e9a959ce7bad,50,55),(0x7374968055d45d37b,51,55),(0xc00d80785d111e7dc,52,55)]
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
theorem conclusion : AffineWireTree.Solves t17496 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17496

namespace W113Vega13.C00.N17498
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17498
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17498.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x13fde2bd80dbc2b5784543bad4,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020134020104]⟩,⟨2,0x1bf448233bbedbdf88e26ac3a8,0x1102111000,[.raw 2 0x3f5f57f 10 0x135020904012d020c04]⟩,⟨2,0x10bea253fd4796d51ebb285978,0x1001102111000,[.raw 2 0x1f5f57f 10 0x135020c020906012d02]⟩,⟨2,0x18bb85cc34bcdc51ddcab2734c,0x120101010001,[.raw 2 0x37dddfd 10 0x12f0201330209020306]⟩,⟨2,0x52a30f58669b6b606a2e67c28,0x110121000011,[.raw 2 0x35ddff5 10 0x1380131012b06013402]⟩,⟨2,0x946681d20b583cb33c73db3dc,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013402]⟩,⟨2,0xcb35a59b7c4392f32ae74bb6c,0x121101010001,[.raw 2 0x375ddfd 10 0x12f0209040133020304]⟩,⟨2,0xf416d40db2c9caa860bbf7f7c,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d020135020c020906]⟩,⟨2,0x116eacef74502bc475746401f4,0x1011021000011,[.raw 2 0x1d7dff5 10 0x12b0201380134013106]⟩,⟨2,0xf003cc3303f7cc2ef4c2d7428,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020130020204]⟩,⟨2,0x3930c1ba82f82173d719a8890,0x100120111100,[.raw 2 0x37df55f 10 0x1380134013106012b02]⟩,⟨2,0x10c0c62df87c3969c90aae76d8,0x1001010121100,[.raw 2 0x1f7775f 8 0x13402012f020104]⟩,⟨2,0x8e4d8360867ec1a0eb3327248,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x148db71276956a99005e7f3fd4,0x1000110121100,[.raw 2 0x1fd775f 8 0x134022404013202]⟩,⟨2,0x115284319044d134648a450890,0x101101210000,[.raw 2 0x375ddff 12 0x13102090401330203020006]⟩,⟨2,0x39dfac3fb41afa8d5e24df0,0x1021010100110,[.raw 2 0x1f777d7 10 0x133020904012f020304]⟩,⟨2,0xa01d74b5a20baf2a8c0e0583c,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0xa96c09a1caa91fae31b3e94c4,0x1110010201110,[.raw 2 0x15f7f57 18 0x133020b0203060135012f012e020c02090a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17498.length) := [(0x2de8ef9c79289232be9e2b4308,3,16),(0x913639946c680506aabdfbf300,3,18),(0x2f72a56f527ca1321d57ebb40,3,19),(0x8489050a48353df7dd6d0ba98,3,40),(0x40b5ed054158f4182532a29d38,11,24),(0xa03bc870d4ce0e24921719a0fc,12,13),(0xe039887f0f69b49ed1a26dd910,12,24),(0x5f5bd181ca9f3d8605efd5b5c,12,26),(0x5635b2f0f4b79f353cfdee99fa,12,54),(0x6354200b37efeeffe175cc480,13,29),(0x9b334480f4549ebe59fe02a0c,13,46),(0x1c4aa14cffec772c2ed9c4f74c,13,56),(0x10e66a84b97bd8ba48a07c1c88,14,14),(0x137355a89c30708ac669cb9ac0,14,24),(0x110926223c6bdbabc55805bd0,14,39),(0x23c1402bfa049e1d6cfe1a7b8,14,43),(0xfc970a82fd9bf6e36352bfd4c,14,46),(0x10e8676748b3a563608297a4dc,15,56),(0x59a6aa610e123e63b82912780,16,33),(0xda6c24586fd451053dd318be0,16,47),(0x2b1ec7efa272b25567329f367c,16,53),(0x74bd173d1f2df191405417ea4,16,56),(0x1e237f0c49a8f256684c965da4,17,49),(0x19c984e2192eb3c0bc805790e0,18,26),(0x2c2c14a7c5061072077471c338,18,35),(0x4534a44bbb54a328c7d668874,18,48),(0x8ac14a6889029da96f004dc2f4,18,50),(0x51a399b6911a86a812ef251d64,18,53),(0x40b98ddbf669b21770003750fc,18,55),(0x8c6b0a944f01d4c73fb6e0168,20,49),(0x403256339db609dd58df56cb8c,20,53),(0x1699b4bce4513926c071744b20,20,55),(0x1581fa81b80ad2bf5731ef4f70,22,34),(0x31b752efb8f8c5f79deb2d6378,22,53),(0xbedac671522af9c4db0bb33438,24,48),(0x1639cc37b2d70638f7fbfb97c,24,49),(0x209c07890bd7ab46255e7d3f20,24,51),(0x54473e35a84cb1bf78a2772dc,24,52),(0x15187c5b870b49900499647ae4,27,55),(0xe27ae0f025aad6a15bae0dc9c,28,53),(0xe3ef33e95d1cc0f76b2581a48,29,43),(0x57ec9a8330c30ca8424ba4b170,29,45),(0xf2b0d735d7c849ad7adff7bb4,29,47),(0x9a582d5fe23593181debeea984,29,49),(0x2608fad6516fa800a6d6a3c230,29,50),(0x2250b8678df4feb99c4baec094,32,53),(0x6d0e5766b3ba1cea39d710b0c,32,56),(0x1e4ad439b0ea32842f760d9aa8,33,48),(0x97f4a7bac9fe37104236d7ed4,33,49),(0x3c07709b759e72fd8c6b36074c,33,56),(0x164eeb4aefc41367a57de7d5dc,35,46),(0xb28b659f4f980e3c80e5520a4,36,39),(0x1089cfecab81cfb0ca201800684,36,52),(0x34ea39c096e1856f2c6f4695e,39,46),(0x1727ae4da3dfa2ced12fda68,39,47),(0x1143da8c24d27536be42dec90,40,46),(0x26dccf0f0049e10a2a1eeea20,43,46),(0x1d9dc7ef1644ab6a8673fb647c,43,50),(0x2eab8aeb895b8078c3734f237d,46,51),(0x1f02cdded275ba7b6452b0227e6,46,52),(0x19733f64e6d410cc9899dc0e1,46,55),(0x5af3de88cb080c18db1b5d0a4e,47,48),(0x4ea8fed72321ba5b75c9d300d8,47,53),(0x425fbf2f71de5c60d0a95b87aa,47,55),(0x1267950b9dd7492fe3e950b600,48,56),(0x702ac1a5561f2197ab479697b8,51,56),(0x105b060ffe7af79baf17cf7c9f6,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x479f39d9845d06dd779307010,![1,2,0,-1,0,-1,0,0,0,-2,2,-2,-4]),(0x15536d69dcb52cbd0f835aafc0,![3,-4,1,1,3,-3,-1,4,0,0,-1,-2,0]),(0x68f89a7cd178e1dfba1fc5b8,![1,14,-14,-26,-8,-5,24,11,-23,9,6,-40,-25]),(0x171f91cfcac647b55ab5bcd0,![19,5,-7,10,4,-22,7,-11,5,-8,22,24,-40]),(0x265c627a3d0c90f55e664d00,![9,40,16,2,33,-30,9,-12,3,-7,-35,4,7]),(0x1452cc2b9effa4d705e60d3e18,![3,1,-4,1,1,1,-2,-1,0,1,0,-1,1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t17498 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17498

namespace W113Vega13.C00.N17499
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17499
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17499.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x74fa3afdd92b58,0x120101011001,[.raw 2 0x37ddd7d 21 0x12f02030405380537021d021802160210020e0a0f]⟩,⟨2,0x15394849ae069ce,0x120101010001,[.raw 2 0x37dddfd 23 0x12f020538053705340532021604140210020e14031413]⟩,⟨2,0xc30741e73d1fb6,0x110101020001,[.raw 2 0x35ddffd 8 0x12f020134020104]⟩,⟨2,0x7daca3c586ef72,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0xb4a578a8ab1300,0x1001010121100,[.raw 2 0x1f7775f 8 0x13402012f020104]⟩,⟨2,0x155c6671f92adc8,0x110101020011,[.raw 2 0x35ddff5 8 0x12f020104013402]⟩,⟨2,0x377ca6640e3dd8,0x121101011001,[.raw 2 0x375dd7d 10 0x12f0209020306013302]⟩,⟨2,0x1750738ea3b7a0,0x1102111000,[.raw 2 0x3f5f57f 10 0x135020904012d020c04]⟩,⟨2,0xb6a160b88589be,0x1001102110000,[.raw 2 0x1f5f5ff 21 0xa380a24011d011b0118011401120a0f012d020304]⟩,⟨2,0x2ba3ea922c1e100,0x1001102111000,[.raw 2 0x1f5f57f 25 0x5380a35052b021d02180214021202110a0c0a031415012d02]⟩,⟨2,0x35611752633b6e,0x111001020011,[.raw 2 0x357dff5 8 0x132020134022404]⟩,⟨2,0x290a33c513ec8,0x1001010121110,[.raw 2 0x1f77757 8 0x134020104012f02]⟩,⟨2,0x138efb5ac963fb4,0x1021010101110,[.raw 2 0x1f77757 23 0x538053705340532021604140210020e14031413012f02]⟩,⟨2,0xd8132d3e3e31bc,0x110012001111,[.raw 2 0x35f7f55 21 0x12d0203040a380a24011d011b0118011401120a0f]⟩,⟨2,0xe8ddff705e0ba6,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c040135020904]⟩,⟨2,0xc227715abdd68a,0x101101210001,[.raw 2 0x375ddfd 25 0x1931192f01962e642c04280126321d3c120293110133020304]⟩,⟨2,0x191dc1807fa8a6,0x1101101210001,[.raw 2 0x175ddfd 35 0x413801822f2d2e142c052a081d101a1a182c135e121a0f120e080d02ed1b0137020304]⟩,⟨2,0x1630bb170a6b6d6,0x1000110121100,[.raw 2 0x1fd775f 8 0x134022404013202]⟩,⟨2,0x3c0cffb198bd1e,0x10110201110,[.raw 2 0x3dd7f57 23 0x5370535021f021d0218021602100a0f0138020b020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17499.length) := [(0x108f7412429d2c,0,54),(0x208a915077c3628,3,18),(0x7ecbf8b34dabc4,3,31),(0x58bfcc6be56960,3,39),(0x197c1087637b292,3,40),(0x421ee058d716140,11,14),(0x25c072c90a2589c,11,17),(0xbc01c9bb94740cc,11,18),(0x25c072c90a2589c,11,22),(0x2ee96e38722f57c,11,27),(0xf2d649241780d38,11,33),(0x7f7992a87cfc700,11,46),(0xcbb97a720dfd640,12,13),(0x2944e788115b2e,12,40),(0x510d206f531d88,13,18),(0x4d5a2bfc60407b0,13,46),(0x1ec2a35c50d6f0,14,14),(0x16b76494c113338,14,24),(0x1e5e2d1caea93ac,14,29),(0x2ffa1390d0f716,14,39),(0x169038640641f66,14,46),(0xcaa0d1164fc9d4,14,54),(0x4f1bb3a79114ada,14,55),(0x210f702c6b8b0a0,14,56),(0xde4d212ea3d564,16,24),(0xe93773513e02548,18,34),(0x7fbb2fd70d7e0,18,48),(0x9911aea6c42be34,18,52),(0x3a48e0e229d0718,18,55),(0xdc0cbb38abc4931,18,56),(0x16023b731d251fa,20,48),(0x9701cb24289627,20,56),(0x57f60f9e1756aa,22,47),(0xcaa0d1164fc9d4,22,54),(0x1b110a01ea49488,24,31),(0x215bb3d91f9e150,24,35),(0x81ae9a4bb82f4,24,40),(0x2948931b935d6ac,24,46),(0x988ecf251ce8b74,24,48),(0x6d2253b0cd8ea92,24,51),(0x1cf4d7fdfb0b896,24,52),(0x2d9f97a5255d06e,24,55),(0x194bf07d070ff53,24,56),(0x3ae35186b1e5658,27,55),(0xe049a69f68e497,27,56),(0xc91aa9f3d153b4,29,29),(0x2dd9caad73490dc,29,45),(0x3980d850dbd4e4,29,46),(0x40e4f6d98e88fb6,29,47),(0x772b9bef4098ed6,29,49),(0xe1422f62c0ba6,29,50),(0x5c49f8c655afcd4,29,53),(0xcaa0d1164fc9d4,29,54),(0x13b10f1973873a1,29,56),(0x46f4f25645017d8,31,48),(0xef0c2585e774160,32,36),(0x1463492f8034628,33,36),(0xc11ddd8998c0fce,36,48),(0x4a144c5ee403c8a,36,52),(0x1ae5fd0587d577,40,46),(0x663b4cdb927b3c,46,46),(0x5326054cc6a4c4a,46,54),(0x5536548b807dd3e,46,55),(0x3fbcc9543e7e380,46,56),(0x5347240c8e3dc3a,47,47),(0x13e8ece9c5b83821,47,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1aaecb608904794,![4,3,-2,1,2,-3,2,-2,0,1,-1,2,2]),(0x1eaa4925fc520b0,![3,-3,4,0,2,-4,1,4,-1,-1,-3,1,0])]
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
theorem conclusion : AffineWireTree.Solves t17499 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17499

namespace W113Vega13.C00.N17500
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17500
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17500.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4e20d,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,14849,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x1f611,0x110201000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x2e397,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,15149,0x1011012001011,[.raw 2 0x1d77f75 8 0x12b020304012c02]⟩,⟨2,29548,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,36453,0x1001210110100,[.raw 2 0x1f775df 28 0x3c3305313c2f1e2e192c01290c1d5e180c13180e01af150134020304]⟩,⟨2,0x1a51e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,3499,0x101101210000,[.raw 2 0x375ddff 12 0x13102090401330203020006]⟩,⟨2,0x24d45,0x100101210000,[.raw 2 0x37dddff 22 0x13102012a01290128012701261421141a461601af11]⟩,⟨2,3966,0x1011010200111,[.raw 2 0x1d77fd5 25 0x14330f32142f052e012a041a081810160213020e3715013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17500.length) := [(5658,0,0),(11307,0,1),(11136,0,2),(11362,0,3),(11135,0,4),(11460,0,5),(11416,0,6),(11750,0,7),(11479,0,8),(11498,0,9),(11642,0,10),(11390,0,11),(11099,0,12),(5468,1,1),(11584,1,2),(11374,1,3),(10912,1,4),(11765,1,5),(11363,1,6),(11552,1,7),(11334,1,8),(11259,1,9),(12034,1,10),(11235,1,11),(10738,1,12),(49705,1,18),(0x8301d,1,47),(5044,2,2),(11428,2,3),(11406,2,4),(11058,2,5),(11434,2,6),(12428,2,7),(11799,2,8),(12242,2,9),(11130,2,10),(11530,2,11),(11506,2,12),(5707,3,3),(11387,3,4),(11445,3,5),(11407,3,6),(11440,3,7),(11404,3,8),(11435,3,9),(11399,3,10),(11393,3,11),(11446,3,12),(0x61b3b,3,16),(0x23d74,3,19),(0x5b6ef,3,22),(55237,3,33),(0x93d54,3,35),(0x1c9d2f,3,47),(0xdcd0f,3,50),(0x107225,3,51),(5459,4,4),(11721,4,5),(11363,4,6),(11805,4,7),(11476,4,8),(11445,4,9),(12001,4,10),(11263,4,11),(10838,4,12),(5543,5,5),(11456,5,6),(11417,5,7),(11495,5,8),(11613,5,9),(10958,5,10),(11559,5,11),(11835,5,12),(5691,6,6),(11406,6,7),(11391,6,8),(11384,6,9),(11448,6,10),(11364,6,11),(11325,6,12),(5171,7,7),(11054,7,8),(10774,7,9),(11158,7,10),(11393,7,11),(11799,7,12),(5639,8,8),(11174,8,9),(11417,8,10),(11370,8,11),(11448,8,12),(5476,9,9),(11516,9,10),(11323,9,11),(11443,9,12),(5315,10,10),(11590,10,11),(12113,10,12),(5656,11,11),(11190,11,12),(0x7d2b1,11,13),(0x4efc5,11,14),(0x19e489,11,24),(0x1c4de,11,35),(45412,11,43),(0x2b028,11,45),(0x2f5d6,11,46),(0xaf37c,11,47),(0x7fe57,11,50),(5349,12,12),(0xbea89,12,13),(77854,12,24),(0x12b2d8,12,46),(0x1a1d6,12,48),(0x2bd433,12,50),(0x6a375,12,51),(27033,13,14),(23192,13,18),(0x6637b,13,43),(0x1a771,13,47),(8956,14,14),(11313,14,45),(0x25dbb,14,47),(0x1be3e,14,50),(542,17,33),(75118,17,45),(0x2fed9,17,48),(0x78e24,17,49),(26023,18,48),(23663,18,51),(82651,22,48),(0xaa177,24,35),(35219,24,38),(0xa8032,24,43),(0xccb2d,24,47),(0x91879,24,49),(85774,24,50),(0x48047,24,51),(0x21d07,26,50),(0x4b2fa,29,49),(0x2473d,31,47),(0x21bdf,31,52),(0x228a6,32,48),(0x641a4,32,52),(0x372fe,33,48),(37078,33,52),(0x40ea5,34,48),(0x8928b,34,51),(0x1ecb03,35,45),(0x3281e,35,46),(28697,36,39),(40569,38,52),(20855,39,45),(11941,39,51),(5839,39,52),(8737,40,51),(25013,43,52),(0x7403a,45,52),(0x92833,46,47),(0x1c5aa1,46,50),(0xb2f92,46,51),(0x33b23,47,48),(0x365895,47,52),(0x23e0ef,48,50),(0xfc63b,48,52),(0x199e86,50,52),(0x231e89,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(44264,![2,2,3,0,2,-1,0,-4,-1,-2,-2,1,3]),(199,![17,21,27,0,25,-10,2,-40,-11,-19,-24,5,29]),(914,![1,-23,40,0,-15,21,-3,-19,-11,-23,27,-10,-22]),(78722,![2,-1,-3,0,0,4,-1,1,-4,-2,0,-1,2])]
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
theorem conclusion : AffineWireTree.Solves t17500 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17500

namespace W113Vega13.C00.N17503
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17503
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17503.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x37aa5,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,22310,0x110201010011,[.raw 2 0x35fddf5 10 0x12f0201040132020904]⟩,⟨2,16556,0x1001210101100,[.raw 2 0x1f7775f 10 0x132020904012f020104]⟩,⟨2,17708,0x1001010121110,[.raw 2 0x1f77757 8 0x134020304012f02]⟩,⟨2,0x2c7d1,0x1000210101100,[.raw 2 0x1ff775f 22 0x13202012a01290128012701261421461d141a01af11]⟩,⟨2,39137,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013202]⟩,⟨2,0x215db,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0x279fa,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,48005,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,44067,0x100101211000,[.raw 2 0x37ddd7f 21 0x1300205340532052f0a22021d04160215020e0f11]⟩,⟨2,0x1926e,0x100102111000,[.raw 2 0x37df57f 8 0x13002012b020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17503.length) := [(8597,0,0),(20247,0,1),(19664,0,2),(19118,0,3),(18292,0,4),(17970,0,5),(20110,0,6),(18385,0,7),(20155,0,8),(19173,0,9),(19944,0,10),(19449,0,11),(20136,0,12),(8879,1,1),(17661,1,2),(19034,1,3),(19488,1,4),(19126,1,5),(18531,1,6),(20520,1,7),(18655,1,8),(19170,1,9),(18805,1,10),(19070,1,11),(19037,1,12),(26371,1,14),(0x66e2a,1,24),(0x2f4a3,1,45),(0x37188,1,47),(8187,2,2),(18972,2,3),(18723,2,4),(18667,2,5),(18863,2,6),(21109,2,7),(19412,2,8),(19420,2,9),(19941,2,10),(18660,2,11),(19163,2,12),(0x15ff22,2,49),(9463,3,3),(19177,3,4),(19287,3,5),(19014,3,6),(19008,3,7),(19058,3,8),(19208,3,9),(18979,3,10),(18952,3,11),(18908,3,12),(0x569b3,3,15),(0x4cb9c,3,16),(0x81e19,3,32),(0x84ad1,3,50),(0x78fe0,3,52),(9039,4,4),(18738,4,5),(19640,4,6),(18931,4,7),(19741,4,8),(18852,4,9),(20374,4,10),(18709,4,11),(19171,4,12),(8477,5,5),(20016,5,6),(20001,5,7),(19861,5,8),(19058,5,9),(19540,5,10),(20177,5,11),(21206,5,12),(9102,6,6),(19331,6,7),(18571,6,8),(19326,6,9),(18496,6,10),(18770,6,11),(17990,6,12),(8486,7,7),(18960,7,8),(18884,7,9),(18889,7,10),(18714,7,11),(18454,7,12),(9107,8,8),(18879,8,9),(18191,8,10),(19017,8,11),(18563,8,12),(9281,9,9),(19236,9,10),(19125,9,11),(19312,9,12),(0x62c9b,9,43),(8704,10,10),(19598,10,11),(18956,10,12),(38162,10,46),(8945,11,11),(17693,11,12),(0x20c75,11,26),(0x5e39a,11,33),(0x100058,11,35),(0x5e326,11,43),(0x1a843c,11,51),(0x375ad,11,52),(8343,12,12),(0x167889,12,24),(0x2807f,12,35),(0x66bc0,12,45),(0xc583f,12,46),(0x65b1b,12,49),(0x2a36e,13,43),(21298,13,46),(40942,14,16),(0x1bac0,14,45),(0x8cb4a,14,50),(0x623a1,14,52),(0x8d001,15,50),(5712,16,45),(70338,16,51),(70518,17,49),(0x63938,17,51),(2,18,52),(0x19f42,20,49),(0x3b893,22,45),(0x2432a,22,50),(0x7d008,24,46),(0x98bf0,24,48),(0x582eb,24,50),(35030,26,26),(0x4cf9a,26,51),(43249,26,52),(0x1e38f,29,32),(26703,29,43),(62851,29,45),(0x3e665,29,47),(0x7152e,29,49),(33737,32,33),(0x7a153,32,46),(0x64a3b,32,48),(0x5aa6b,32,50),(52224,33,33),(34312,33,45),(8920,33,51),(0x5c386,34,35),(0x2b9e5,34,43),(0x2aa11,34,49),(0x621eb,34,51),(0x16ba5d,35,35),(0x4e8cd2,35,50),(0x203f2d,35,51),(607,39,43),(22750,39,47),(0x3f719,43,46),(49781,44,51),(60706,46,47),(0xe5619,46,51),(0xb13e7,46,52),(0x2af05,50,51),(0x95172,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(164,![3,7,40,0,24,-16,9,-15,-19,-8,-38,24,30]),(605,![23,-32,-30,0,16,-12,-12,40,-8,5,-14,17,14]),(3768,![3,-1,1,0,2,4,-3,-1,-2,0,-2,-1,-4]),(163,![32,-6,14,0,17,38,-26,-9,-21,1,-22,-14,-40]),(1028,![11,-6,-9,5,23,-2,15,11,-24,-1,-32,1,40]),(366,![18,-3,19,5,-10,22,10,-24,-22,-40,9,6,0]),(428,![25,-24,-40,-5,-8,10,-1,19,-10,-5,13,-29,-13]),(640,![1,1,-1,-26,23,40,-11,-29,-10,26,-28,-9,-24])]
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
theorem conclusion : AffineWireTree.Solves t17503 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17503

namespace W113Vega13.C00.N17504
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17504.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2dca839d5d2aa,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x10c78c518134e,0x1001210101100,[.raw 2 0x1f7775f 10 0x132020904012f020104]⟩,⟨2,0x950df7e2ecfc,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013202]⟩,⟨2,0x171e04a404ac0,0x1000210101100,[.raw 2 0x1ff775f 22 0x13202012a01290128012701261421461d141a01af11]⟩,⟨2,0x6a6334f35730,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1d40705874a64,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x5d5c949a681c,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,0xba2bb8f97ac,0x1001010110112,[.raw 2 0x1f775d7 10 0x12e020c020406013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17504.length) := [(0x1cb7661425690,1,14),(0x5f787571ece14,1,32),(0x57052b214f9e0,4,52),(0x85f2fb241cb4,10,39),(0x29cd27516a8c8,10,46),(0xd14ba8686cd94,10,52),(0xea890a3d970c,11,14),(0x525e4b0dedf4,11,26),(0xba8f76b5d568,11,33),(0x5a7238ca58aa,11,51),(0x3e71b4e5b1586,12,45),(0x1299505a3d116,12,48),(0x163f5c815046c,13,13),(0x10f70584c9274,13,14),(0x19eb0fbd9038,13,26),(0x398e15655c502,13,46),(0x118f37ab8f556,13,48),(0x8b4def3ade2e4,13,50),(0xddf7d69178d0,13,51),(0x20cfc90d1fee8,13,52),(0x3689b5ba0b84,14,14),(0x4f184c815e8,14,17),(0xdfd3c1b76218,14,24),(0x19669969c2c18,14,26),(0xbcf6a3f64a0,14,39),(0x1df63e48fb83e,14,48),(0x9f940d11cb0a,14,49),(0x6a0f21b375dc,15,45),(0x45fe77daf7b5c,15,50),(0x3cb84d7254d8,15,51),(0x776b4f76cf28,16,32),(0x1927f1d59c3ee,16,51),(0x4fedb45934ec,17,17),(0xbc126499af18,17,26),(0xcaefd4a4bc1e,17,44),(0xb3cf3c5615c,17,51),(0x311516023fd00,18,35),(0x1927f1d59c3ee,18,51),(0x2a06e28dd7fa,21,49),(0x128174d251a10,22,35),(0x59d9a3f3579fc,22,45),(0x3e85d6c3e778,22,48),(0x1543c40bfd8f4,22,49),(0x3ca52432ecee0,22,50),(0x4128849157d8,23,35),(0x96e064cb5884,24,24),(0xb2e4f146d4f4,24,25),(0x32561f4e509c,24,26),(0xc7d242df044e,24,46),(0x4eab3b42ddeb0,24,48),(0x144cc4678e1b6,24,50),(0x9e71da4697e0,26,26),(0xa5b01c8323d70,26,35),(0x3ec6ac080652c,26,51),(0x1376548824f2,27,51),(0x1287a94d381f0,29,29),(0x2957b13b67abc,29,46),(0x4d5f2713a3ce6,29,49),(0x1a44ac15c5d30,29,51),(0x1dec2b524f2e0,30,35),(0x10d9596213da8,32,33),(0xffacea7c9e4,32,39),(0x65e224d6c4034,32,46),(0x518b578d942fc,32,49),(0x5b5ce209b2432,32,52),(0x13223710b992c,33,33),(0x2ff625297d360,33,49),(0xd2226cc537e2,34,43),(0x3136701430c,34,45),(0x352de725006c,35,39),(0x1001fbfcf6a0,35,40),(0x1336d5463303,38,50),(0x24675fc893bd,39,43),(0x9ceea04b123,40,43),(0x691136629bf1,43,43),(0x10aaf87c1482c,43,46),(0x298e38021210a,43,52),(0x60ae219f7f6f,46,51),(0x8e275fb2de81,51,51)]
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
theorem conclusion : AffineWireTree.Solves t17504 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17504

namespace W113Vega13.C00.N17506
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17506
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17506.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x44205,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x249b1,0x1001010101112,[.raw 2 0x1f77757 10 0x12e020c020306012f02]⟩,⟨2,40653,0x1001010121100,[.raw 2 0x1f7775f 8 0x13402012f020104]⟩,⟨2,28350,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x3010a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13202012a01290128012701261421461d141a01af11]⟩,⟨2,0x186dd,0x100102111100,[.raw 2 0x37df55f 23 0x53405320f30052e052d052c0421022004111e13012b02]⟩,⟨2,85877,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b02053405320f30052e052d052c0421022004111e13]⟩,⟨2,23159,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53305220120021d011a03160115010e010d0a13013002]⟩,⟨2,94691,0x100101211000,[.raw 2 0x37ddd7f 23 0x13002053305220120021d011a03160115010e010d0a13]⟩,⟨2,1353,0x100102111000,[.raw 2 0x37df57f 8 0x13002012b020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17506.length) := [(32963,0,0),(66820,0,1),(66362,0,2),(66272,0,3),(66269,0,4),(66256,0,5),(66446,0,6),(66177,0,7),(66221,0,8),(66341,0,9),(65818,0,10),(65833,0,11),(66116,0,12),(32878,1,1),(66609,1,2),(66221,1,3),(66626,1,4),(65895,1,5),(66107,1,6),(66138,1,7),(65823,1,8),(65567,1,9),(65852,1,10),(0xbf31e,1,11),(66948,1,12),(0x589ee,1,14),(0x19deb,1,33),(0x286b3,1,45),(20302,1,46),(0x314d4,1,47),(4824,1,50),(0x1f4dc0,1,52),(33247,2,2),(66145,2,3),(66785,2,4),(65746,2,5),(66481,2,6),(66378,2,7),(65895,2,8),(65968,2,9),(65223,2,10),(66489,2,11),(66715,2,12),(33074,3,3),(66275,3,4),(66190,3,5),(66192,3,6),(66171,3,7),(66217,3,8),(66204,3,9),(66235,3,10),(66227,3,11),(0xef734,3,12),(0x219ca,3,13),(0x137c1d,3,15),(84909,3,32),(0x4594e0,3,35),(33110,4,4),(66319,4,5),(66289,4,6),(65733,4,7),(66074,4,8),(65932,4,9),(66076,4,10),(66277,4,11),(66438,4,12),(32955,5,5),(66227,5,6),(66843,5,7),(66229,5,8),(66338,5,9),(66134,5,10),(66361,5,11),(66147,5,12),(33072,6,6),(65916,6,7),(66102,6,8),(65927,6,9),(66231,6,10),(66488,6,11),(66453,6,12),(32612,7,7),(66486,7,8),(66307,7,9),(67227,7,10),(65857,7,11),(65798,7,12),(33153,8,8),(66331,8,9),(66517,8,10),(66270,8,11),(66082,8,12),(33140,9,9),(66858,9,10),(66289,9,11),(66050,9,12),(33143,10,10),(65772,10,11),(65667,10,12),(0xdad37,10,50),(32944,11,11),(66231,11,12),(0x5317c,11,32),(0x6b5e6,11,33),(8079,11,39),(0x9e8ed,11,43),(0x74519,11,52),(33267,12,12),(0x40245,12,13),(0xb84f4,12,45),(0x80dc5,12,46),(0xb1b5b,12,50),(0x3b74a6,12,52),(8499,13,14),(37666,13,18),(23133,13,43),(0x5dadf,13,50),(23440,14,16),(0x27ade,14,35),(0x5af90,14,52),(65173,16,17),(2603,16,39),(0x1f10e,16,46),(0x38120,16,50),(59196,16,51),(0x701e2,17,48),(43254,17,49),(99164,17,52),(9193,18,35),(0x2756a,24,49),(23883,25,51),(70942,26,52),(0x2c4b8,29,29),(46204,29,32),(9552,29,39),(12097,29,48),(0x92a39,29,49),(50203,30,51),(5444,32,39),(0x4640c,32,46),(0x192eb,32,48),(0xb790c,32,50),(85753,33,33),(1776,33,39),(0x3d336,33,46),(0x4f149,33,48),(0x2ceb9,34,46),(0x76458,35,35),(77043,35,43),(0x1995db,35,46),(0x3b5c1,35,50),(0x8a800,36,51),(29245,37,51),(19409,39,45),(20372,39,47),(0x29b8b,43,43),(0x61cab,43,49),(0x8b96d,43,51),(0x20de62,46,52),(0x8912b,47,49),(0x1db296,48,52),(99771,49,49),(0x1e47b,49,51),(0xd8e12,50,52),(78179,51,51),(45204,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(444,![7,31,38,0,20,-10,12,-20,-17,-24,-40,18,33]),(0x1dcc0,![1,-1,-2,0,1,-2,0,4,-1,0,-2,1,1]),(79,![5,-14,-18,0,13,-22,4,40,-6,2,-21,12,7]),(214,![29,-40,9,0,-1,-1,-17,-11,-8,-22,24,30,14])]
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
theorem conclusion : AffineWireTree.Solves t17506 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17506

namespace W113Vega13.C00.N17508
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17508
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17508.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x209ef42d50,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x136d6ac978,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x8acf680,0x110201010011,[.raw 2 0x35fddf5 10 0x1340204040132020904]⟩,⟨2,0x1a997f288,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xc7bb89288,0x1001210101100,[.raw 2 0x1f7775f 10 0x1320209040134020404]⟩,⟨2,0x4709edfe0,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0x52757b1c0,0x1000210101100,[.raw 2 0x1ff775f 22 0x13202012a01290128012701261421461d141a01af11]⟩,⟨2,0x55b5d27d8,0x1000120110100,[.raw 2 0x1fdf5df 10 0x1330204040135020b04]⟩,⟨2,0x1da6f0218,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013202]⟩,⟨2,0x307ad0dc0,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013002]⟩,⟨2,0x61efd630,0x100102111000,[.raw 2 0x37df57f 8 0x13002012b020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17508.length) := [(0x39245621d0,1,2),(0x2acdaeb878,2,49),(0x279c4a1b90,3,13),(0x3d35e5de0,3,15),(0x13867e9788e,3,35),(0x2b0b54480,9,24),(0xf8f438c78,9,43),(0x1ec593a7e0,9,53),(0x202890d9660,10,11),(0x25aaaa6980,10,46),(0x975fde1448,10,50),(0x1456a585bf0,10,51),(0x154643429c0,10,53),(0x3394d46a80,11,13),(0x30d6ec5ca0,11,22),(0x8f18885840,12,13),(0x3c637f130,13,18),(0x4765f4660,13,26),(0x78af49200,13,34),(0x35945f5720,13,46),(0x22317a0988,13,50),(0x835b31e0,13,52),(0x153fecc198,13,53),(0x609f31b8,14,39),(0x9ba4b3728,14,50),(0x1054a292e8,14,51),(0x29f4f4330,17,24),(0x1121c349b0,17,26),(0x27634c5c0,17,29),(0xa2490d450,17,32),(0x352013f6d2,17,35),(0xacdf2a12,18,35),(0xd5a60eb24,22,35),(0x1ce15d94d8,22,45),(0x10edd2b740,22,49),(0x7cb86b500,22,53),(0x286f5c3a0,24,24),(0x66c23998,24,46),(0x237ee64a0,24,48),(0x211c97f760,24,49),(0x2772e0cb78,24,50),(0x18c47ba80,26,26),(0x1093d1b60,26,29),(0x4c97d516f8,26,35),(0x9dbf6c2d0,29,29),(0x5684c0bb58,29,49),(0xff684b1dc,31,35),(0x9257e1f10,32,32),(0x213fdef2a0,32,34),(0x1333e62468,32,46),(0x1a90652340,32,48),(0x4f2d136b0,32,50),(0xa7340aba0,32,51),(0x6782810f08,32,52),(0xcb29c5810,33,33),(0x4ed5df61e,33,35),(0x11498435,35,39),(0x35083d664c,35,46),(0x3dbcde6fe4,35,50),(0x1bfbdc6209,35,52),(0x298fd6af48,35,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7524ac7d0,![1,1,0,-1,-1,2,1,0,-4,0,1,1,0]),(0xa94a3b288,![2,2,0,0,0,1,-2,-2,1,-4,2,-2,-2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t17508 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17508

namespace W113Vega13.C00.N17510
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17510
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17510.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x173385e0fa,0x110101010002,[.raw 2 0x35dddff 12 0x12f0201360132012e020908]⟩,⟨2,0xd8723fc6,0x111201000011,[.raw 2 0x357dff5 10 0x1340209040132020404]⟩,⟨2,0x8658a2846,0x1001210101100,[.raw 2 0x1f7775f 10 0x1320209040134020404]⟩,⟨2,0x3dc8b4a1a,0x2111001011011,[.raw 2 0x357dd75 8 0x136020904013302]⟩,⟨2,0x8b99e16ce,0x100102111100,[.raw 2 0x37df55f 8 0x130020204012b02]⟩,⟨2,0x6febbf2ce,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020130020204]⟩,⟨2,0x8f1176106,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0x4cb8400ce,0x1000210101100,[.raw 2 0x1ff775f 22 0x13202012a01290128012701261421461d141a01af11]⟩,⟨2,0x3dc8b4a1a,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17510.length) := [(0x18dadde8b4,1,14),(0x492a8443a6,2,48),(0x10bc739fd4,2,49),(0x6473adc33e,2,53),(0x6557839cdc,3,13),(0x489acb9fac,3,15),(0x7452051cf4,3,32),(0x34917a469c,3,33),(0x3081444aec,3,45),(0x3ea72518,3,51),(0xf7a4af09a,3,53),(0x53ba142a18,9,13),(0x33233559fc,9,24),(0x1249285e,9,49),(0xf6d7e57d64,10,50),(0x18920f7544,10,52),(0x2220d29028,11,24),(0x43d7aaf84,13,14),(0x1f4f7ed50,13,18),(0x6e5abde6,13,40),(0x1110694814,13,43),(0x556e31f24,13,46),(0x33e9b3d18,13,47),(0x179e3c6be8,13,50),(0x844aea354,14,24),(0x1c084d0fc,14,35),(0x46739468,14,39),(0x1edad4623e,14,45),(0x64d4d8ac,16,46),(0x10f1e5e02c,17,24),(0x12680f77a4,17,35),(0x60733326,17,45),(0xd1558770e,17,54),(0x12d9afd200,18,35),(0x64d4d8ac,18,45),(0x136e1f3a34,22,45),(0xdfe023d1e,22,46),(0xa173ca6b0,24,35),(0x93f69dc8,24,38),(0x408838c,24,40),(0x217fa17566,24,49),(0x2612d73d44,24,50),(0xb760e90da,24,51),(0x64d4d8ac,25,46),(0x3050f47448,26,35),(0xaac6cd9a8,26,46),(0x23e11b6bba,26,48),(0x3e00ffce0,29,29),(0x6788a694c,29,43),(0xe28234688,29,46),(0x64d4d8ac,29,47),(0x400edb8fb4,29,49),(0x170e7a5722,29,52),(0x371bc6dc0,31,35),(0x9adec7aa0,32,32),(0x408838c,32,39),(0x234410e4e4,32,46),(0x15e3192e9c,32,48),(0x7b117691ca,32,52),(0x4d7cdaf7e,33,46),(0x6788a694c,33,53),(0x772c6dbb6,35,38),(0x1ce670344,35,39),(0x950f866a,35,42),(0x4fd7041858,35,46),(0x173be1607a,35,50),(0x303656584f,45,50),(0x2aa9073432,45,53),(0x4b35f47aec,46,54),(0x155e7dc2f1,48,54),(0x2aa9073432,53,54),(0x2c6dcb6ed6,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t17510 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17510

namespace W113Vega13.C00.N17511
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t17511
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t17511.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x36057c,0x110101010002,[.raw 2 0x35dddff 10 0x12f02012e020c020306]⟩,⟨2,0x5181c,0x110101011002,[.raw 2 0x35ddd7f 10 0x12f020304012e020c04]⟩,⟨2,0x3bad8,0x110201010011,[.raw 2 0x35fddf5 10 0x1340204040132020904]⟩,⟨2,0x18ad94,0x1001210101100,[.raw 2 0x1f7775f 10 0x1320209040134020404]⟩,⟨2,0x357b4,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013202]⟩,⟨2,0x748b0,0x1000210101100,[.raw 2 0x1ff775f 22 0x13202012a01290128012701261421461d141a01af11]⟩,⟨2,0x7128c,0x1001010100112,[.raw 2 0x1f777d7 10 0x12e020c04012f020304]⟩,⟨2,0xfee5c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0x1e972c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020130020204]⟩,⟨2,0x1700e8,0x100102111100,[.raw 2 0x37df55f 8 0x130020204012b02]⟩,⟨2,2460,0x110201000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t17511.length) := [(0x166eeb8,2,48),(0x8d28b8,3,13),(0xb603c8,3,15),(0x136988,3,22),(0x9eb146,3,26),(0x317e0,3,31),(0x591bfe,3,32),(0x7fa2ba,3,33),(0x166714,3,38),(0x2478b8,3,45),(0x1e3408,4,29),(0x460ff0,9,13),(0x2fcc34c,10,50),(0x1f31988,10,54),(0x606eb8,11,13),(0xe2518,13,18),(0x624cd8,13,34),(0x822274,13,43),(0x9d1ac,13,46),(0x399374,13,50),(0x7dc80,13,54),(0x46eb28,14,24),(92700,14,39),(0x4358a0,14,45),(0x5ec68,14,49),(0x418958,14,53),(0x70800,14,54),(0xf6ea0,17,24),(0x59178,17,26),(0x926364,17,35),(0x37d6a6,22,35),(0x3521f4,22,45),(0x1dd5d0,24,24),(0x346098,24,35),(0xb16bec,24,48),(0x150c6b,24,49),(0x269490,24,51),(0x20c4ac,24,53),(0x2f3910,24,54),(0xbfbc1a,26,35),(0x20c295,26,48),(0x20c4ac,26,53),(0x17878e,27,35),(0x1540c8,29,29),(0x10b684,29,43),(0x43dd48,29,48),(0x30ab24,29,49),(0x2554a4,31,35),(0xbcf70,32,34),(0xc4aff4,32,35),(0x3495f9,32,48),(0x13815c,32,50),(0x12763ec,32,52),(0x1adcf4,32,53),(0x214e90,32,54),(0x1898b8,33,33),(0x195b04,33,46),(0x14b293,33,48),(0x317b30,33,53),(0x1db14,35,38),(0x896589,35,46)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t17511 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N17511

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve17511 : AffineWireTree.Solves t17511 goal := N17511.conclusion
theorem solve17510 : AffineWireTree.Solves t17510 goal := N17510.conclusion
theorem solve17509 : AffineWireTree.Solves t17509 goal := AffineWireTree.combine t17509 l17509 goal solve17510 solve17511
theorem solve17508 : AffineWireTree.Solves t17508 goal := N17508.conclusion
theorem solve17507 : AffineWireTree.Solves t17507 goal := AffineWireTree.combine t17507 l17507 goal solve17508 solve17509
theorem solve17506 : AffineWireTree.Solves t17506 goal := N17506.conclusion
theorem solve17505 : AffineWireTree.Solves t17505 goal := AffineWireTree.combine t17505 l17505 goal solve17506 solve17507
theorem solve17504 : AffineWireTree.Solves t17504 goal := N17504.conclusion
theorem solve17503 : AffineWireTree.Solves t17503 goal := N17503.conclusion
theorem solve17502 : AffineWireTree.Solves t17502 goal := AffineWireTree.combine t17502 l17502 goal solve17503 solve17504
theorem solve17501 : AffineWireTree.Solves t17501 goal := AffineWireTree.combine t17501 l17501 goal solve17502 solve17505
theorem solve17500 : AffineWireTree.Solves t17500 goal := N17500.conclusion
theorem solve17499 : AffineWireTree.Solves t17499 goal := N17499.conclusion
theorem solve17498 : AffineWireTree.Solves t17498 goal := N17498.conclusion
theorem solve17497 : AffineWireTree.Solves t17497 goal := AffineWireTree.combine t17497 l17497 goal solve17498 solve17499
theorem solve17496 : AffineWireTree.Solves t17496 goal := N17496.conclusion
theorem solve17495 : AffineWireTree.Solves t17495 goal := AffineWireTree.combine t17495 l17495 goal solve17496 solve17497
theorem solve17494 : AffineWireTree.Solves t17494 goal := N17494.conclusion
theorem solve17493 : AffineWireTree.Solves t17493 goal := AffineWireTree.combine t17493 l17493 goal solve17494 solve17495
theorem solve17492 : AffineWireTree.Solves t17492 goal := N17492.conclusion
theorem solve17491 : AffineWireTree.Solves t17491 goal := N17491.conclusion
theorem solve17490 : AffineWireTree.Solves t17490 goal := N17490.conclusion
theorem solve17489 : AffineWireTree.Solves t17489 goal := AffineWireTree.combine t17489 l17489 goal solve17490 solve17491
theorem solve17488 : AffineWireTree.Solves t17488 goal := AffineWireTree.combine t17488 l17488 goal solve17489 solve17492
theorem solve17487 : AffineWireTree.Solves t17487 goal := N17487.conclusion
theorem solve17486 : AffineWireTree.Solves t17486 goal := AffineWireTree.combine t17486 l17486 goal solve17487 solve17488
theorem solve17485 : AffineWireTree.Solves t17485 goal := N17485.conclusion
theorem solve17484 : AffineWireTree.Solves t17484 goal := AffineWireTree.combine t17484 l17484 goal solve17485 solve17486
theorem solve17483 : AffineWireTree.Solves t17483 goal := N17483.conclusion
theorem solve17482 : AffineWireTree.Solves t17482 goal := N17482.conclusion
theorem solve17481 : AffineWireTree.Solves t17481 goal := AffineWireTree.combine t17481 l17481 goal solve17482 solve17483
theorem solve17480 : AffineWireTree.Solves t17480 goal := N17480.conclusion
theorem solve17479 : AffineWireTree.Solves t17479 goal := N17479.conclusion
theorem solve17478 : AffineWireTree.Solves t17478 goal := AffineWireTree.combine t17478 l17478 goal solve17479 solve17480
theorem solve17477 : AffineWireTree.Solves t17477 goal := N17477.conclusion
theorem solve17476 : AffineWireTree.Solves t17476 goal := AffineWireTree.combine t17476 l17476 goal solve17477 solve17478
theorem solve17475 : AffineWireTree.Solves t17475 goal := AffineWireTree.combine t17475 l17475 goal solve17476 solve17481
theorem solve17474 : AffineWireTree.Solves t17474 goal := N17474.conclusion
theorem solve17473 : AffineWireTree.Solves t17473 goal := AffineWireTree.combine t17473 l17473 goal solve17474 solve17475
theorem solve17472 : AffineWireTree.Solves t17472 goal := N17472.conclusion
theorem solve17471 : AffineWireTree.Solves t17471 goal := N17471.conclusion
theorem solve17470 : AffineWireTree.Solves t17470 goal := AffineWireTree.combine t17470 l17470 goal solve17471 solve17472
theorem solve17469 : AffineWireTree.Solves t17469 goal := AffineWireTree.combine t17469 l17469 goal solve17470 solve17473
theorem solve17468 : AffineWireTree.Solves t17468 goal := N17468.conclusion
theorem solve17467 : AffineWireTree.Solves t17467 goal := AffineWireTree.combine t17467 l17467 goal solve17468 solve17469
theorem solve17466 : AffineWireTree.Solves t17466 goal := AffineWireTree.combine t17466 l17466 goal solve17467 solve17484
theorem solve17465 : AffineWireTree.Solves t17465 goal := N17465.conclusion
theorem solve17464 : AffineWireTree.Solves t17464 goal := AffineWireTree.combine t17464 l17464 goal solve17465 solve17466
theorem solve17463 : AffineWireTree.Solves t17463 goal := AffineWireTree.combine t17463 l17463 goal solve17464 solve17493
theorem solve17462 : AffineWireTree.Solves t17462 goal := AffineWireTree.combine t17462 l17462 goal solve17463 solve17500
theorem solve17461 : AffineWireTree.Solves t17461 goal := N17461.conclusion
theorem solve17460 : AffineWireTree.Solves t17460 goal := N17460.conclusion
theorem solve17459 : AffineWireTree.Solves t17459 goal := N17459.conclusion
theorem solve17458 : AffineWireTree.Solves t17458 goal := AffineWireTree.combine t17458 l17458 goal solve17459 solve17460
theorem solve17457 : AffineWireTree.Solves t17457 goal := N17457.conclusion
theorem solve17456 : AffineWireTree.Solves t17456 goal := AffineWireTree.combine t17456 l17456 goal solve17457 solve17458
theorem solve17455 : AffineWireTree.Solves t17455 goal := N17455.conclusion
theorem solve17454 : AffineWireTree.Solves t17454 goal := N17454.conclusion
theorem solve17453 : AffineWireTree.Solves t17453 goal := AffineWireTree.combine t17453 l17453 goal solve17454 solve17455
theorem solve17452 : AffineWireTree.Solves t17452 goal := AffineWireTree.combine t17452 l17452 goal solve17453 solve17456
theorem solve17451 : AffineWireTree.Solves t17451 goal := AffineWireTree.combine t17451 l17451 goal solve17452 solve17461
theorem solve17450 : AffineWireTree.Solves t17450 goal := AffineWireTree.combine t17450 l17450 goal solve17451 solve17462
theorem solve17449 : AffineWireTree.Solves t17449 goal := AffineWireTree.combine t17449 l17449 goal solve17450 solve17501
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
    have v15748 : Valid t15748 x := by
      refine push_valid 38 t12104 ⟨negLinear l12104, true⟩ x v12104 ?_
      change 0 < evalLinear (negLinear l12104) x
      rw [evalLinear_neg, e12104]
      exact neg_pos.mpr (hneg 7512 (by decide))
    have e15748 : evalLinear l15748 x = signedMass w 3409 := eval_mask w 3409 l15748 (by decide +kernel)
    have v15749 : Valid t15749 x := by
      refine push_valid 38 t15748 ⟨l15748, false⟩ x v15748 ?_
      change 0 ≤ evalLinear l15748 x
      rw [e15748]
      exact hpos 3409 (by decide)
    have e15749 : evalLinear l15749 x = signedMass w 5767 := eval_mask w 5767 l15749 (by decide +kernel)
    have v17325 : Valid t17325 x := by
      refine push_valid 38 t15749 ⟨negLinear l15749, true⟩ x v15749 ?_
      change 0 < evalLinear (negLinear l15749) x
      rw [evalLinear_neg, e15749]
      exact neg_pos.mpr (hneg 5767 (by decide))
    have e17325 : evalLinear l17325 x = signedMass w 5775 := eval_mask w 5775 l17325 (by decide +kernel)
    have v17449 : Valid t17449 x := by
      refine push_valid 38 t17325 ⟨negLinear l17325, true⟩ x v17325 ?_
      change 0 < evalLinear (negLinear l17325) x
      rw [evalLinear_neg, e17325]
      exact neg_pos.mpr (hneg 5775 (by decide))
    exact solve17449 x (fun j => hw.nonneg _) (weights_mass w hw) v17449
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
