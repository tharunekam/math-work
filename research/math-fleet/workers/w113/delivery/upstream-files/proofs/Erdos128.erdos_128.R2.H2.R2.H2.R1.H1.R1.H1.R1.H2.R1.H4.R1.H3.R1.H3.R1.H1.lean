import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
def t1793 := AffineClosure.positive t1792 l1792
def l1793 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2281 := AffineClosure.negative t1793 l1793
def l2281 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t2282 := AffineClosure.positive t2281 l2281
def l2282 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2283 := AffineClosure.positive t2282 l2282
def l2283 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t2284 := AffineClosure.positive t2283 l2283
def l2284 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t2285 := AffineClosure.positive t2284 l2284
def l2285 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2286 := AffineClosure.positive t2285 l2285
def l2286 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2287 := AffineClosure.positive t2286 l2286
def l2287 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2288 := AffineClosure.positive t2287 l2287
def t2289 := AffineClosure.negative t2287 l2287
def t2290 := AffineClosure.negative t2286 l2286
def l2290 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2291 := AffineClosure.positive t2290 l2290
def l2291 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2292 := AffineClosure.positive t2291 l2291
def t2293 := AffineClosure.negative t2291 l2291
def t2294 := AffineClosure.negative t2290 l2290
def l2294 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t2295 := AffineClosure.positive t2294 l2294
def t2296 := AffineClosure.negative t2294 l2294
def l2296 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t2297 := AffineClosure.positive t2296 l2296
def t2298 := AffineClosure.negative t2296 l2296
def t2299 := AffineClosure.negative t2285 l2285
def l2299 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t2300 := AffineClosure.positive t2299 l2299
def l2300 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t2301 := AffineClosure.positive t2300 l2300
def t2302 := AffineClosure.negative t2300 l2300
def t2303 := AffineClosure.negative t2299 l2299
def l2303 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t2304 := AffineClosure.positive t2303 l2303
def t2305 := AffineClosure.negative t2303 l2303
def l2305 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2306 := AffineClosure.positive t2305 l2305
def l2306 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,1]
def t2307 := AffineClosure.positive t2306 l2306
def t2308 := AffineClosure.negative t2306 l2306
def t2309 := AffineClosure.negative t2305 l2305
def l2309 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t2310 := AffineClosure.positive t2309 l2309
def t2311 := AffineClosure.negative t2309 l2309
def t2312 := AffineClosure.negative t2284 l2284
def l2312 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2313 := AffineClosure.positive t2312 l2312
def l2313 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2314 := AffineClosure.positive t2313 l2313
def l2314 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2315 := AffineClosure.positive t2314 l2314
def t2316 := AffineClosure.negative t2314 l2314
def t2317 := AffineClosure.negative t2313 l2313
def l2317 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2318 := AffineClosure.positive t2317 l2317
def t2319 := AffineClosure.negative t2317 l2317
def t2320 := AffineClosure.negative t2312 l2312
def l2320 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t2321 := AffineClosure.positive t2320 l2320
def t2322 := AffineClosure.negative t2320 l2320
def l2322 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2323 := AffineClosure.positive t2322 l2322
def t2324 := AffineClosure.negative t2322 l2322
end W113Vega13.C04

namespace W113Vega13.C04.N2288
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2288.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3c0811276b125379700,0x110010000112,[.raw 2 0x35f7fd7 8 0x134020128020c04]⟩,⟨2,0x37e4db7201723f5e660,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x2e0a7be761c0f98b7b0,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13502012802]⟩,⟨2,0x47534b3c829f197e10,0x1110010001120,[.raw 2 0x15f7f5f 11 0x13502012b012919281907]⟩,⟨2,0x99980724ccbfcd1e20,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x61f7a64ee4124c01e0,0x110001000211,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xfbfc3522031b3d3240,0x1010110201100,[.raw 2 0x1dd7f5f 33 0x132023734372e372c042b01b4231422281d041c041a1a190e182412081101a51b]⟩,⟨2,0x4566caddde9a78d1a60,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53505340531052f052e0a240219061802170f13012c02]⟩,⟨2,0x1dd6dd8d1021ea0eda0,0x101001210011,[.raw 2 0x377ddf5 33 0x3734372e372c042b01b4231422281d041c041a1a190e182412081101a51b013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2288.length) := [(0x187eeab3b257806d280,13,22),(0x2dedb96e9874ae190a,13,43),(0x7b7b177dcb58a4ef70,14,43),(0x1c248b78308ebc0d650,14,46),(0x1c9d863dfb52cc422a0,15,29),(0x2405065046faf315220,15,40),(0xb2d0941f88e7b44926,15,43),(0x4a67835c88d08ac73b0,15,46),(0x7b5495891f7ebdfa510,15,47),(0x122776daf520d4de6a0,16,29),(0xe6350c7cdfa82ce0c0,16,35),(0x2142440dd5e7fd2a920,16,40),(0x17c13db3c32916d3cc,16,43),(0x3f4d1066a4ce3032fe0,17,35),(0x2a3273dec9080727da,17,43),(0x23574c6ddb615bc3790,17,46),(0x35dbae6ebdee8ab4b80,18,18),(0x2c40d4c53e1fb7ad7c0,18,29),(0x13c82b2c2ae09e70b7a0,18,35),(0x1f606762b2018652d40,18,46),(0x28778d4735ceaf15e00,18,49),(0x3dee390a512a583df70,18,53),(0xa9a67bf2e009fa5e56,19,43),(0x723c1d07c4c6a3e08b0,20,40),(0x7fc7115ac4122a22c00,21,44),(0x43529a0a6d6a2d61e60,21,52),(0x430b969f65eba56ea70,21,53),(0x21bea8b3447fe522b60,22,24),(0x15c13a28a38de32bd60,22,28),(0x9b590cbf5ab5d90960,22,32),(0xe48d2fe673a580e1fb0,22,52),(0x4b4a65d581127c722f0,22,53),(0x53cdf8e090914211940,23,25),(0x8be1ce538a5c07433a0,23,48),(0xd0921809809bda7a00,24,29),(0xaf5f309b8a5b36b6480,24,47),(0xc4d3db7ac122b65b3e0,24,50),(0x261daa12428178a1040,25,25),(0x894609da585c0b38720,25,47),(0x75971782ee9bf0f330,25,48),(0x29d2ae36166c8975570,25,50),(0x9f0e16347d2fbd49e0,25,52),(0x5b36baf3d7a313d99d0,25,53),(0x2e166a4a801a3254cc0,26,29),(0x2775c30debbce3bcd50,26,46),(0x2e8f5f6054ad6cf69a0,26,49),(0x3e967a281fb2ffdc890,26,53),(0x34f2bc666e54b6e6280,28,29),(0x38c12acc2e8d4e17b60,28,35),(0x4739edcb002d57af0,28,43),(0x2fc3784d9944051af40,28,46),(0x7f8c0383d98b9b3c80,29,31),(0x1befd0612017f78c340,29,32),(0x1003598d0eb98d85e90,29,45),(0x14129e8b7bf0a6074f0,29,46),(0x38656da20bbe3cdb9d0,29,52),(0x561dcdafc19e845bc40,30,47),(0x1fc58ee7a67bef3f2b0,31,40),(0x212bf10939f282a11d0,31,47),(0xcdef15c64196d153b40,32,44),(0x8ae0aa4b6dbe77637e0,32,50),(0x4b98b4c4554c9880240,32,52),(0x4a15079d79157001150,33,46),(0x11893cf8d678ba7a600,33,48),(0x4ab395a760db81be9d0,33,53),(0xe7f0cdb8bb6e426f10,35,39),(0x12f6267e56dae7110,35,42),(0x118ed5d0fe0a54d798,35,43),(0xce7d256c054ef65c8,39,40),(0xdb2154239d930b7af,39,43),(0xbb2f67d96a93db27f0,39,44),(0x934fde941c54586558,39,48),(0xf737f8e20a5b820ad0,40,41),(0x2b41edb7fbc640fef0,41,52),(0x1d351798a688540048,42,46),(0x2d4c6f8f9c05f2548,43,43),(0xc7473872c1dfb2c338,43,52),(0x277392c1c9523ca49b,43,53),(0x502a9942cc09adbebe8,44,50),(0x513b7682f7469e1f308,45,46),(0x2664a565ae2851714b8,47,52),(0x4c8979eda22e4b61770,49,52),(0x42729728578b1d67a88,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2288 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2288

namespace W113Vega13.C04.N2289
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2289
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2289.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x31a61,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x35689,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x2e0bb,0x110010000112,[.raw 2 0x35f7fd7 8 0x134020128020c04]⟩,⟨2,27769,0x110010001112,[.raw 2 0x35f7f57 10 0x1340203040135020c04]⟩,⟨2,0x56a1e,0x1010110201100,[.raw 2 0x1dd7f5f 33 0x132023734372e372c042b01b4231422281d041c041a1a190e182412081101a51b]⟩,⟨2,6660,0x101001210011,[.raw 2 0x377ddf5 33 0x3734372e372c042b01b4231422281d041c041a1a190e182412081101a51b013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2289.length) := [(17638,0,0),(35432,0,1),(35418,0,2),(35305,0,3),(35144,0,4),(35393,0,5),(35112,0,6),(35437,0,7),(35439,0,8),(35398,0,9),(35481,0,10),(35181,0,11),(34559,0,12),(17471,1,1),(34811,1,2),(35438,1,3),(35351,1,4),(35216,1,5),(35574,1,6),(35268,1,7),(35836,1,8),(35727,1,9),(35741,1,10),(35429,1,11),(35480,1,12),(17125,2,2),(35541,2,3),(35259,2,4),(36088,2,5),(35713,2,6),(36019,2,7),(35026,2,8),(35803,2,9),(34976,2,10),(35570,2,11),(35662,2,12),(17635,3,3),(35302,3,4),(35270,3,5),(35235,3,6),(35274,3,7),(35266,3,8),(35212,3,9),(35318,3,10),(35276,3,11),(35256,3,12),(0x10bf8d,3,28),(0x1fa23,3,30),(17576,4,4),(35837,4,5),(35364,4,6),(35850,4,7),(34704,4,8),(35287,4,9),(34926,4,10),(35246,4,11),(35081,4,12),(0x36bb6a,4,46),(16973,5,5),(35330,5,6),(33986,5,7),(36594,5,8),(34924,5,9),(36369,5,10),(35157,5,11),(35811,5,12),(17710,6,6),(35310,6,7),(34737,6,8),(34950,6,9),(34817,6,10),(35287,6,11),(35926,6,12),(0xa3702,6,48),(16967,7,7),(36356,7,8),(34922,7,9),(36089,7,10),(35381,7,11),(36219,7,12),(17066,8,8),(35628,8,9),(34211,8,10),(35503,8,11),(34203,8,12),(17606,9,9),(35508,9,10),(35206,9,11),(34913,9,12),(52427,9,29),(17050,10,10),(35654,10,11),(34957,10,12),(0x29da57,10,24),(0x1f2898,10,46),(0x29029a,10,48),(0x48db2,10,50),(0x6c50e4,10,52),(17519,11,11),(34829,11,12),(17648,12,12),(3090,12,13),(0x148a87,12,24),(0xcd2f4,12,25),(0xa93902,12,35),(53851,13,24),(0x5611b,13,35),(0x33c8b,13,45),(57144,13,47),(0xc17eb,13,48),(31833,15,43),(0x1f65e,16,48),(19884,17,43),(0x34d7a,17,46),(36136,18,29),(15041,19,43),(0x77005,19,46),(73419,20,24),(0x6b235,20,40),(0x49872,20,46),(0x6e281,20,49),(72893,20,52),(0x6e31b,21,46),(90694,22,24),(5036,23,35),(0x59fd9,23,48),(42391,24,25),(0x97a2e,24,34),(0xbbb1c,24,35),(47080,24,47),(34759,24,50),(16500,25,25),(51942,25,35),(25332,26,43),(13602,27,43),(0x85b8b,28,46),(0x3c743,29,29),(0x235d3,29,34),(0x48585,29,40),(12421,29,43),(0x1f7d1,29,46),(0x25202,29,47),(0xc4bcd,29,50),(0x77dee,30,48),(1638,32,43),(0x4ff05,32,46),(16832,34,38),(0x33f8f7,34,40),(55152,34,43),(25174,34,44),(0x5d4b6,34,49),(0x28ade,34,53),(0x52ec85,35,36),(0xfe74e,35,51),(2174,37,43),(882,39,43),(31200,39,48),(26643,39,49),(31554,39,52),(7881,41,48),(20192,42,46),(173,43,43),(6487,43,52),(0xbe365,44,47),(0xebe99,44,49),(0x9e695,44,52),(0x1667e5,44,53),(0x592e3,46,47),(0x219fa2,47,50),(0xb39b3,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1003,![7,-8,10,0,-9,2,-17,-29,-10,19,-17,40,23]),(0x1e811,![4,1,-1,0,3,-1,-1,0,-1,-4,-3,-1,3]),(1117,![29,13,-10,0,13,1,-26,-23,-4,-1,-40,25,40]),(31565,![2,1,-1,0,-1,0,-3,-1,2,2,1,1,-4]),(21,![22,7,-9,0,-7,2,-30,-8,22,18,6,9,-40]),(651,![3,-8,15,0,16,-40,4,-38,40,-8,33,-3,19])]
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
theorem conclusion : AffineWireTree.Solves t2289 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2289

namespace W113Vega13.C04.N2292
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2292
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2292.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1788568c3792544358,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x1f308fbca3a98df584,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13602012802]⟩,⟨2,0x1a9c5127279921df0,0x110012000111,[.raw 2 0x35f7fd5 8 0x131020704013402]⟩,⟨2,0x5ee41fcb1dec5f950,0x110001000211,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xd0e2e2d643c256f54,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0xff9cfeee170e5b4,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x5c518dd3e624c4990,0x1000100111120,[.raw 2 0x1fdf55f 29 0x14360a34052f0f2e142d012b0a240a22061d0619021804142319012c02]⟩,⟨2,0x42183001b428b869c,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2292.length) := [(0x7d6c47233bfe0bfe8,11,43),(0x27ef1af9c2106d9b08,13,40),(0x5c4825e8705f7ff1c,13,47),(0x6fff9ac667bc33e9c,13,52),(0xc5176331b9334534,15,43),(0x20ea9f2c1cd24d2c84,15,47),(0x15a206e636d2f7e88,17,43),(0xfd2f5f87746316d14,17,46),(0x3363bb3c96b378dbf0,18,34),(0x2b558e6cab5a2a49ec,18,49),(0x3003393ef264b1c16c,18,52),(0x663d28e8ba4f57e90,20,29),(0xd643799b95556c4c0,20,53),(0x2e961bc44ea5d33ea0,22,24),(0x5deda5f12d1593c338,22,49),(0x1e2cb9ceb118360e10,22,54),(0x8d58324104b05434,23,52),(0x8b360de59044ed010,24,25),(0x21a082ce1f73222c48,24,29),(0x203961133cadbfe6b0,24,35),(0xfc7fbcf37b02008d4,24,47),(0x50acf597a1ff6726a0,24,50),(0x27375e1f9336db2400,24,52),(0x143ffd31acd116a5e8,25,25),(0x76455aa133ade0680,25,29),(0x6164be8bc77a7b2eb8,25,36),(0x2d02dbd067568e1040,25,47),(0x29ebff43a9b8ca4c10,25,48),(0x3d0e50235f34e7ec60,25,50),(0x264a061bfe00d542c,25,52),(0x15bb62e95271f45bb0,25,54),(0xef81939369d492960,26,46),(0x28a25e02902a789854,26,54),(0x765ef01ed82b1ec48,27,50),(0x64b55688282aa12e30,28,34),(0xa1586b8b97aaa2a0c,28,46),(0x529d97f74cd313a70,29,29),(0x1a3a6b80b75b81dd20,29,32),(0x81fae802e9ccb09a0,29,34),(0x7f5936077237c91c,29,41),(0x2fc146e39722a7e2,29,43),(0x1078ceb492dcb1d098,29,44),(0xc1cd3a4ab2d7bf3f8,29,50),(0x45d521931cd7ea261c,29,53),(0x247a76d991a132ce64,30,47),(0x7b675a430c3bfe4f8,30,53),(0x268f31afe708d9bd0,31,40),(0xc1e0ce6e4233c3e60,31,48),(0x2831a1d500e0895128,31,50),(0x22e7b2adb86cf54724,32,44),(0xba558b37d652941dc,32,46),(0x3801ebc88c7f13122c,32,50),(0xa75fa91c553fd59b0,32,53),(0x4d0c878b66bf08d3a0,34,34),(0x58e845e0d4edb4ee,34,43),(0x61a406fd61706799c8,36,48),(0x5457bab53e0493e7,38,43),(0x351dc914768b35f66,38,46),(0xdd929299ba35924a,39,53),(0x302c5754f3266b54,40,41),(0x1cc05c8809cebb8a2,40,42),(0x411e7ef1e4aa74c494,40,51),(0x21bd0792213f123cf6,40,54),(0xa012fbfa358547f4,41,43),(0x22e1ef5335b7c9b42,41,47),(0x18d5ff577e2357b2,41,50),(0xade8c43e4f0811b2,41,53),(0x2bd6dc0a637270d0,42,43),(0x39f43095211836f3,43,43),(0xf753a69055aab4d2,43,46),(0x1e49cd3179c79718d,43,49),(0x58aad50b74c774b42,43,51),(0xbd92779723bf90d4d,43,54),(0x11a1949247b1eeae09e,44,44),(0x35ab3d592dc0a1eae0,44,47),(0x737da3fe05edd51f66,44,50),(0xecce3586ee20ddb4a,45,46),(0xe15f9301ea0efb9e0,45,54),(0x10c35f6330ba27a0e8,46,47),(0x36bd6479031af0bc40,46,49),(0x5c90b7453d50efabec,47,53),(0x1f35a8d911dc1b0782,49,49),(0x1cd6ddf75b4a7c22d4,50,50),(0x1e67e640679eaabad8,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2292 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2292

namespace W113Vega13.C04.N2293
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2293
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2293.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x50af2,0x1010110201100,[.raw 2 0x1dd7f5f 31 0x1320223360535232e232c032b46232822061d041a02181012100d140b551b]⟩,⟨2,0x216e4,0x110012000111,[.raw 2 0x35f7fd5 8 0x131020704013402]⟩,⟨2,0x33903,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x34af1,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,33747,0x110010001211,[.raw 2 0x35f7f75 15 0x13502193619341933012b0126190b]⟩,⟨2,29920,0x110010001112,[.raw 2 0x35f7f57 10 0x1350201360134013306]⟩,⟨2,18898,0x110010002111,[.raw 2 0x35f7fd5 6 0x13502013402]⟩,⟨2,23024,0x101001210011,[.raw 2 0x377ddf5 31 0x23360535232e232c032b46232822061d041a02181012100d140b551b013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2293.length) := [(26028,0,0),(52495,0,1),(54392,0,2),(53724,0,3),(52751,0,4),(53874,0,5),(54982,0,6),(53800,0,7),(53350,0,8),(54960,0,9),(55283,0,10),(54515,0,11),(53648,0,12),(26434,1,1),(54842,1,2),(54643,1,3),(53182,1,4),(53753,1,5),(54275,1,6),(53794,1,7),(53536,1,8),(53945,1,9),(54480,1,10),(53842,1,11),(53476,1,12),(27399,2,2),(54350,2,3),(53854,2,4),(53575,2,5),(52728,2,6),(53293,2,7),(53836,2,8),(53039,2,9),(52697,2,10),(53441,2,11),(53595,2,12),(26679,3,3),(53684,3,4),(53598,3,5),(53680,3,6),(53619,3,7),(53620,3,8),(53663,3,9),(53639,3,10),(53639,3,11),(53605,3,12),(0x39016,3,26),(0x1b4f3,3,28),(26236,4,4),(54352,4,5),(54007,4,6),(53409,4,7),(54270,4,8),(55607,4,9),(55291,4,10),(54222,4,11),(52624,4,12),(51278,4,43),(26756,5,5),(54374,5,6),(54274,5,7),(53440,5,8),(53217,5,9),(53665,5,10),(53769,5,11),(54459,5,12),(26390,6,6),(53485,6,7),(54749,6,8),(54320,6,9),(53479,6,10),(53747,6,11),(53421,6,12),(26775,7,7),(54450,7,8),(54794,7,9),(54471,7,10),(53857,7,11),(52940,7,12),(0xf1244,7,48),(26593,8,8),(53157,8,9),(53948,8,10),(53715,8,11),(54504,8,12),(25932,9,9),(52500,9,10),(53491,9,11),(55649,9,12),(0x258c4,9,29),(0x1bd442,9,46),(0x2f5a82,9,52),(54252,9,53),(26391,10,10),(53162,10,11),(54579,10,12),(0x2edab5,10,24),(0x4d78fc,10,53),(27014,11,11),(54495,11,12),(26364,12,12),(0xb7d2f,12,24),(0x882c59,12,35),(59901,13,24),(64121,13,34),(0x55cb4,13,35),(0x1e0ba,13,40),(0x28211,13,45),(0x5ae0b,13,48),(0x25050,13,50),(3649,13,54),(10086,15,43),(0x1b26b,16,35),(9875,16,43),(11843,16,53),(21463,16,54),(30619,17,43),(0x36c43,17,46),(66567,17,52),(15005,18,29),(0x2c375,18,52),(23997,19,43),(0x1c2a2,19,46),(17633,19,52),(94226,20,40),(0xa7c3a,20,49),(0x4efa1,20,53),(0x37c7b,20,54),(68111,21,46),(0x2fdc4,22,53),(0x15cf26,24,34),(0x81a08,24,35),(34704,24,43),(0x710ef,24,44),(0x440a7,24,50),(76865,25,35),(0x38cbf,26,46),(0x37bcf,26,52),(0x86025,27,53),(6284,28,43),(0xdc39f,28,46),(0x444ae,29,29),(0x5bd65,29,34),(0x223ee,29,40),(0x426d9,29,46),(0x3e7bc,29,49),(0xc0b39,29,50),(7339,30,43),(0x24fb6,30,53),(0x325adc,34,40),(0x26a19,34,44),(0x4d6d4,34,49),(0x47dbb8,35,36),(32985,35,43),(0xc94bf,35,46),(0x299738,35,51),(13204,39,48),(5908,39,54),(677,41,43),(83307,44,45),(0x5cd8e,44,47),(0x5fde6,44,48),(0x1507a4,44,49),(0xf03e4,44,54),(91021,45,46),(0x8435a,45,52),(0x1026cb,46,47),(0xad360,46,49),(0x1ec85d,47,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(921,![17,-6,9,0,-9,0,-15,-28,-10,14,-27,40,26]),(899,![36,18,-17,0,35,-8,-7,15,-1,-40,-33,-17,23]),(6557,![13,5,-3,0,13,-4,-10,-5,-7,-8,-18,12,20]),(350,![29,17,-17,0,-12,19,-40,-24,31,29,-7,3,-27]),(51440,![0,1,-1,0,-2,4,0,3,-4,1,-4,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t2293 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2293

namespace W113Vega13.C04.N2295
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2295
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2295.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x399cf0b4b35db8d1e696c,0x1000210100100,[.raw 2 0x1ff77df 32 0x1360201eb3002842e02272821141f7c1d1e1c1e1a0a181e141412280d038119]⟩,⟨2,0x1c466d7ded0a1bf3557b30,0x1000210101100,[.raw 2 0x1ff775f 28 0x1360130012e060329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x4f98256f558ec8703baa8,0x111201010011,[.raw 2 0x357ddf5 28 0x329012702261e21661d0a1b141a0a160a1202981301360130012e06]⟩,⟨2,0x1bdf3ce54b532edbdcf1c,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1360204040130012e012c06]⟩,⟨2,0x24de2ef3f03c8ed2be380,0x111001010211,[.raw 2 0x357ddf5 25 0x3231012b01260a1d0a1c0a1a0a180a0d321101360130012e06]⟩,⟨2,0x3f28247efc0ae34a6e3cc,0x1000100110120,[.raw 2 0x1fdf5df 29 0xa360a34052f052e052d012b0a241422021d060d14150130012e012c06]⟩,⟨2,0xa1022e1ea08b270ec1ec,0x1000102110100,[.raw 2 0x1fdf5df 35 0x7d367d3501c831642f642e192d062b01260a201e183217320d01fa190130012e012c06]⟩,⟨2,0x16b2327af8da0c2b532c0,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x1a298258db8e7f2bb4acc,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x658416c5493972601a4a8,0x111021000011,[.raw 2 0x357dff5 12 0x12c0201360130012e020408]⟩,⟨2,0x373ac7f055d4ea3463fd8,0x1001010200111,[.raw 2 0x1f77fd5 33 0x3236053314310a30192c012b1e22021d0c1a081906160a1232094b1b012e020a04]⟩,⟨2,0x74926a4cbbfa05c09cfd8,0x110002000111,[.raw 2 0x35fffd5 21 0x131020a340532052e052c021f02190418020d0f11]⟩,⟨2,0x2bf213bfe1fdf4dbe9344,0x1011210000111,[.raw 2 0x1d77fd5 19 0x3c365530012a01290a21181d0a18550f012e02]⟩,⟨2,0x1a65bd7ae7561f272e400,0x200101111000,[.raw 2 0x3fdd57f 8 0x12e020133020904]⟩,⟨2,0x156435a6d8b6d405c80dc,0x100201111000,[.raw 2 0x37fd57f 19 0x12e023c365530012a01290a21181d0a18550f]⟩,⟨2,0x2e759a5774ea11f217af4,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013002]⟩,⟨2,0x2e03125b64aec4c7be42c,0x2100101110000,[.raw 2 0x37dd5ff 10 0x1350133012e06013002]⟩,⟨2,0x3a618614a6ea75d8e108,0x101011200011,[.raw 2 0x3775ff5 33 0x1af3601e12e03f42c072b022a1928642364223c1a0a190a163c1202de19012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2295.length) := [(0x1cdf1c3fbbf5db10108fc,3,38),(0x9735b6497d1883d4e1b8,3,39),(0x3c9933868484433c4fad4,3,41),(0x45cb364a650d63b90efa8,3,42),(0xced8985fcd28eb3fa01e8,13,14),(0x1e593642dece22b06da18,13,18),(0x2264c7ec305341f0a0ed8,13,26),(0x217a6828a395fa95d138,14,43),(0x524cdf25e80013fd045e0,14,49),(0xafe4a7297413ceddf2c8,15,15),(0x25b1f9e81c31eaa54fc30,15,31),(0xef39dc0b52d9bc253ff6,15,43),(0xc2de4d976ad3c306809b0,15,45),(0x168b1ba3f24636b3f94a38,15,50),(0x6b5827c62e3e1c1123a64,15,51),(0xbc74969263003ec61d2,16,43),(0x6b5ddcbc5640781b8868,17,43),(0xc5fd2745d967a085e1068,17,46),(0x142045c3d41164e1d83d8,18,18),(0x2512e655b5296260cdc70,18,25),(0x4b9d4bddf0b3886ba15e0,18,26),(0x73fd5cf95ed8ca211b7c,19,43),(0x5c7aa57a3308750c53f8,20,24),(0xdd14f66020b8877720a8c,20,40),(0xf01ec724d035dd5558f28,20,54),(0xee912bfbef2908ed1688,21,35),(0xee75a601443d50829a5a0,22,26),(0x808ac50bd317112946b8,23,34),(0x6fabf12ce70afd3738bc0,24,25),(0x2365e1e7c7f3bc215668,24,41),(0x117fec7102cec4533e9c2,24,43),(0x24b61afd1f19401bcdab0,24,53),(0x2c48fc5b102ea2affbfb0,26,35),(0x8ea3b2c9d154a0558148c,26,47),(0x2ad1a4a901d447bc97bb88,28,29),(0xaa4f8f771f43e8849fb98,29,29),(0x161c6b46e34342b3a8a060,29,40),(0x4b858c17b11a719f09082,29,43),(0x7fd8e6d69a3e7ac2b6874,29,46),(0xa56666c99241e80f9b070,30,48),(0xfe439f9bedf04ee6d840,31,34),(0x3130d0cd54593130b98c,31,43),(0x2728ecaa0dea169d4468c,31,49),(0x10f8488384ee21aaa6450,32,33),(0x24364d0f8cffc10ef3f80,32,47),(0x1f38fbfd11154ec71547c,32,50),(0x1d1547b89e1792a1be07c8,33,34),(0x34882ba05f7b82a4bb7940,33,35),(0x5bf920daf625bf19c27a,33,43),(0xc78c79a73c8183b6580f8,33,46),(0xc45d1f50b30e6f72d2a20,33,49),(0x1dfd53b92aa66a1a5e790,34,41),(0x17dc41b6a6f1eb306ef00,35,38),(0x20c80fac39961b7b706ec,35,39),(0x7ad7b82d92a11794708c4,35,41),(0xb1b598d0a3f425310ee,38,43),(0x3f5aa7231f71ddc5186ee,38,46),(0xb633c2252991b3b9c1ee,38,47),(0x1a30d642b1100ad241bc,38,50),(0x322ec0bbe707a1e1e6696,38,54),(0x67dbe6c6f302b1a43934,39,40),(0x11267d8265155038f07f0,39,44),(0x1e6792e4bbb5830c81404,39,48),(0x1cab21aeb26782722e954,39,49),(0x1b7c9f7e2755a0eacc7fa,40,41),(0x4a6f7f7a3499fd2b703a,41,46),(0x110e9025e1a5889cc7ab6,41,49),(0x5abb2416073d278aeace0,41,54),(0x1fd9ed58e3857e77534e,42,43),(0xd7e6ed615e8cd435acfa,42,46),(0x10a0a75de8e1f4884c2ae,42,47),(0x1e7a9130cb141549e769c,42,49),(0xde7d451d4a82c4c4697,43,43),(0x297052fda6ea6d3362e5,43,54)]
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
theorem conclusion : AffineWireTree.Solves t2295 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2295

namespace W113Vega13.C04.N2297
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2297
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2297.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x15ee5bcb2937c61cb7f340,0x2101001010011,[.raw 2 0x377ddf5 10 0x1370135013306013202]⟩,⟨2,0x722232292f8709eafbcee,0x2010110101100,[.raw 2 0x3dd775f 10 0x1320201370135013306]⟩,⟨2,0x782247805f5ac55e0a63c,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x140f66211ee8f63f301168,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x1385697a68f95c0ddc50b2,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x725d59a2b92b5894d343a,0x2110010001111,[.raw 2 0x35f7f55 10 0x1330130012e06013502]⟩,⟨2,0x210c4a44f56d30df57eac,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x70098799dc93a91c66a3c,0x101001010211,[.raw 2 0x377ddf5 17 0x5370f31021d021906180a0b0a0d013202]⟩,⟨2,0xb6816980abe0baa8fc244,0x101001012011,[.raw 2 0x377ddf5 6 0x13702013202]⟩,⟨2,0x611b78bcc073f36326e34,0x110012000111,[.raw 2 0x35f7fd5 8 0x131020704013402]⟩,⟨2,0x85b773d2a23327a73959e,0x110001000211,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x10bd1af8ffa99b0f18878,0x110001001211,[.raw 2 0x35fdf75 29 0x1310130012e06053505330531052c052405220120011d011907180a15]⟩,⟨2,0xdcd8e196355cc709138e,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907013302]⟩,⟨2,0x20d85a6069a523faa8760,0x1010112100100,[.raw 2 0x1dd77df 12 0x13501320131020708013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2297.length) := [(0x2e359e4feb764950d70a8,13,23),(0x171ff9d08709f1b69ca7f4,13,24),(0x83abe6129dd1c9b99d41e2,13,49),(0x34c3cbd36757d53a40aa68,13,55),(0x121b78b478199e95c23fce,15,46),(0x16646087790f978f94a766,15,47),(0xcf9d603a2866fcf8be5fa,15,49),(0x1de1a0692dc719f9d8d324,16,34),(0x31b6e43e32a7f206a7cf96,16,45),(0xc759948143aa7db7eb1e,17,43),(0x12d49d4b8239ed479ba918,17,55),(0x19be17778bc87ae8d1fb46,18,25),(0xdc785baf8bf55cd13c5e,18,34),(0xff05a8513d8c1c3fe970e,18,35),(0x1f0d555fe3c1f34af7d40,18,43),(0x15e4917e6a06698e2e7a1c,18,45),(0x47d14eed9734b7031125e3,18,46),(0xb368a69802b8d80ecaa51,18,47),(0x3f74b6966d3855c4e70d40,18,49),(0xde1ca3650ae70d08eddef,18,51),(0x22d9c4817fbb9fc9f8b4d9,18,53),(0x4ae34fbc06b14c9107b0be,18,55),(0x3eb9c9ed9794eaa52317e,19,46),(0x10ac4c81d64247dd538130,19,49),(0x13c492bb543aaf9520f7c,20,22),(0x196f491b508c5a30aae4ee,20,40),(0x365383603de73e10ca36,20,44),(0x4eb0e0edf45c31e3d5514,20,50),(0x187776e626517142140308,21,55),(0x713bcc86acbc4b0ebe27c,22,36),(0x24b5ce40f8c5881fb01e,22,43),(0x389de643565e25875f13e,22,48),(0x31edf21ae50ff748da2e4,23,25),(0x38eed71fcd699b5bd7860,23,55),(0xc6763da857f1be73318c8,24,25),(0x7ef547254ea562d6f10dc,24,29),(0x9d9293764d7387c9135a,24,43),(0x5cb5410468bb943f2c4530,24,47),(0x87d51c4019f8a8ba5024c,25,25),(0x237a40aaa5bcaf5fc8e2,25,39),(0x1985e3aa58f58008b76b88,25,51),(0x2a52ea21b2dff8c7fec00,25,52),(0x12f6d30037f2f6107bdfe6,25,53),(0x466f8042564ddba7b384,25,55),(0x5df2e383f2a153e2b14d6,26,52),(0x7869519e6814400d1f8c4,28,29),(0x1b4e36896eaa018e8a3b5e,28,46),(0x286e9cc741b56acc7ae6e8,28,50),(0x5bbac7f9b6f594cce3acc,29,31),(0x49991c50a0a4585af5b79c,29,40),(0x35250deb42d9b602711128,29,44),(0x2de0bce025e7c68a3f426,29,49),(0x8808969b5f4a4496418c4,31,34),(0xf4717c68237154ce94ea,31,43),(0x383a2622589ac5f5f488e6,31,44),(0x509fb6eef0afb7e98d6da,31,54),(0x11881201d3d7c5e329e67a,32,46),(0xdacc7b6686b278b666e9e,32,49),(0x22827155b5cfa82be8a87c,32,51),(0x3788b11ff08a0a3ff03638,33,34),(0x1b9621426806bc4799fe62,33,46),(0x112757fc8c617ef82c43bc,33,49),(0x375803ac6d760ec6b5994,33,55),(0x3aae75de23480f4d2c8f8,34,42),(0x19768a9073843cd35d2886,34,45),(0x1d0a6523aef9673abe092,36,38),(0x5fa3e11b7e9e62426c4b,39,43),(0x1809b142fa286777ca0af,39,48),(0x165125d44a5fe7a1f4887,41,50),(0x4566f42477afaff8023e,42,43),(0x102abb0fda3977da11411,42,46),(0x893dea3eae7b0ff6619,43,43),(0x4392117311e5e102d171f,43,46),(0x70d7c6c82781bfa77a88b,43,49),(0xf669b84a1c24637b384f,43,51),(0x96b8c703032accd235ccd,45,47),(0x53e3ac98100e3fed904f44,45,51),(0x183dbd075dc05b2246eb09,49,51)]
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
theorem conclusion : AffineWireTree.Solves t2297 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2297

namespace W113Vega13.C04.N2298
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2298
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2298.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1e04e6e2a025cc0ccd2,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0xcd927fa918f0f6ad14,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x15be4f98b0b43d745fa,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x7b110c25d5cfc75534,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x1f32d1e67d5d4049be,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x2a734902c7dc917ca0,0x1020110100100,[.raw 2 0x1fd77df 6 0x13702013602]⟩,⟨2,0x51c2b5dfe591864c66,0x110012000111,[.raw 2 0x35f7fd5 8 0x131020704013402]⟩,⟨2,0x1aae72696137050d830,0x121001011011,[.raw 2 0x377dd75 6 0x13602013702]⟩,⟨2,0x20e157876c7f48036,0x110001000211,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x5cdd5582c7fc76fbf2,0x101001211011,[.raw 2 0x377dd75 31 0x503601962e732c052b462314220e1c2a1a04190e160a13241201e619013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2298.length) := [(0x61badc12164bbc489b2,4,54),(0x184c2caa215540b096c6,12,45),(0x7b93e6f7598260792,13,43),(0x31522446aae76db1ee8,13,45),(0x3492fdf357772daecae,13,49),(0x2b8f77e3497bbf328ee,13,51),(0xb5df242e79889cd198,15,46),(0x2153a23bafccf4caa1c,16,34),(0x21b6519d5631010912e,16,49),(0x1802a50e3e25fb5e9c,17,43),(0x795751b4cd59216ddc,17,49),(0xd394fd67e39149da98,18,25),(0x16c29abb264b13d9996,18,49),(0x32a1ed9670f4f269b8,18,51),(0x2f05470f944bf2b178,18,53),(0x16f3b6245a87aff9cb0,19,46),(0x183f5194b861f1aff70,20,34),(0x337894d11ff5196aeb0,22,55),(0xa2a1f3b0f68630a62c,23,25),(0x1715ee3db32248c37a,23,43),(0x48664239951a284b166,23,55),(0x7e283189c7d6ec6508,24,25),(0xbe8c4e0a7a06b2068c,24,29),(0x33cb8bf424f73e6aac0,24,36),(0x133de47ed25c2d6b0c,24,43),(0x4dbcd0c2499fbee7b4,24,47),(0x4751c3955d47ab392a,24,48),(0x493e41419be3c821faa,24,50),(0x593ae2949468f8957f8,24,52),(0x686c801a054afebd282,24,54),(0x266bc8cba04e38619c,25,25),(0x18e7c87b186a5ade7bc,25,48),(0x1ce86697ba62f10d02c,25,51),(0x369ccd58a9c090d8d26,25,52),(0xa1da5e6017121e45b0,25,53),(0x13e9f2521cc53185ac,28,34),(0x10da19113a6e8dab054,28,46),(0x49231b836a03e37600,29,29),(0x21e605291740f97fbc,29,31),(0x235efbc04f5cc1530c4,29,34),(0x56cce63778b42b943b0,29,40),(0x4085a39e81e874fef38,29,44),(0x1629cb0c0a403b2ac5a,29,48),(0x1fc59792dafb007f0d6,29,49),(0x6b991f0ed166330b84,29,54),(0x1b5d6178f4be7aff64c,31,36),(0xa7aec2d15b053712d4,31,44),(0x319d8d40009cc2112f0,31,55),(0x334e75dc2fad6ac54c,32,46),(0x2572eeae2fdfb057a40,33,34),(0x330a6db99b3e7223e,33,43),(0xbcb46e8e02a6c11a3a,33,46),(0x41cfdaf867b2a41cf4,34,42),(0x124f153058f742381d44,34,45),(0x16b89e78187435df708,34,47),(0x23c4fb3227cfce083a,35,53),(0x236504330f28ae972fc,36,40),(0x10eb95274889c5bd1690,36,44),(0x14bdeede20e812744,38,43),(0x12d2c368a1530200e,39,43),(0x7c9ea59eb67423c604,39,49),(0x658a9fd6f7e75c7731f,40,44),(0x22c3261348a3aad26,41,43),(0x20b3c5588e1ab502ad,41,46),(0x6c2a3bb9f7b54786f,42,43),(0x1ee368cc98923cdefa,42,46),(0x2ed506529203b030f,42,55),(0x1d2e68aa99efcb44f,43,43),(0x114b0143ccc2aad464,43,45),(0xbf3c643decc07c443,43,53),(0x2378d2656859a5d139,43,55),(0x6dd72e747021b48f8df,44,44),(0x148c07716a175acb12f,44,55),(0xb13bf2e612654d62d32,45,46),(0x274cd3ef1ce4cdfed75,45,52),(0xcdded0586729a257117,46,47),(0x487a2f21533ce1b9eef,47,49),(0x93ecca3d7fa9be7866b,47,51),(0x8120b60621632fe544,47,54),(0x3e0bdae8001cf0f1ec7,53,53),(0xe76a5568484100f5ca,54,54),(0x5c5cffc0e12ee7d01f8,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2298 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2298

namespace W113Vega13.C04.N2301
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2301
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2301.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x35c51,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x482bc,0x2101001010011,[.raw 2 0x377ddf5 6 0x13502013202]⟩,⟨2,0x1b6c4,0x2010110101100,[.raw 2 0x3dd775f 6 0x13202013502]⟩,⟨2,0x1935f,0x1110012000111,[.raw 2 0x15f7fd5 12 0x13501320131020708013302]⟩,⟨2,77483,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x26f2f,0x110012000111,[.raw 2 0x35f7fd5 12 0x13102070401350133013206]⟩,⟨2,8640,0x1102111000,[.raw 2 0x3f5f57f 12 0x13302013501320131020708]⟩,⟨2,10605,0x110001000211,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,12296,0x1110010200111,[.raw 2 0x15f7fd5 14 0x13501320131022202070a013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2301.length) := [(19764,0,0),(39521,0,1),(39615,0,2),(39538,0,3),(39573,0,4),(39514,0,5),(39488,0,6),(39558,0,7),(39558,0,8),(39597,0,9),(39609,0,10),(39517,0,11),(39421,0,12),(0x27c0fb,0,49),(19650,1,1),(39644,1,2),(39701,1,3),(40252,1,4),(39382,1,5),(39313,1,6),(39810,1,7),(39280,1,8),(39238,1,9),(39531,1,10),(40107,1,11),(39773,1,12),(19667,2,2),(39619,2,3),(39220,2,4),(39817,2,5),(39735,2,6),(39214,2,7),(39950,2,8),(39899,2,9),(39453,2,10),(39268,2,11),(39461,2,12),(19733,3,3),(39375,3,4),(39561,3,5),(39614,3,6),(39510,3,7),(39502,3,8),(39518,3,9),(39493,3,10),(39446,3,11),(39597,3,12),(0xda0b4,3,36),(19149,4,4),(40078,4,5),(40093,4,6),(38867,4,7),(39978,4,8),(39982,4,9),(39228,4,10),(38694,4,11),(39630,4,12),(0x237c9,4,48),(0xac359,4,50),(19637,5,5),(39306,5,6),(39926,5,7),(39145,5,8),(39131,5,9),(39626,5,10),(39960,5,11),(39716,5,12),(19648,6,6),(39928,6,7),(39206,6,8),(39209,6,9),(39641,6,10),(39971,6,11),(39705,6,12),(19614,7,7),(39751,7,8),(39748,7,9),(39337,7,10),(39142,7,11),(39766,7,12),(0x28aa42,7,48),(0x1947c5,7,49),(19821,8,8),(39686,8,9),(39920,8,10),(39613,8,11),(38863,8,12),(19839,9,9),(39952,9,10),(39606,9,11),(38829,9,12),(4521,9,43),(19852,10,10),(39196,10,11),(39107,10,12),(19561,11,11),(39978,11,12),(0x207e1,11,25),(0x3506db,11,35),(25467,11,43),(0x20b80,11,49),(20305,12,12),(0x3eccd9,12,45),(0x1802b2,12,52),(0xb410e,13,45),(82636,13,46),(10073,14,43),(15154,16,43),(0x9f920,16,49),(532,17,43),(84651,18,25),(86451,18,29),(21412,18,43),(0x2ab43,18,47),(0x1a92b,18,51),(0x764b5,18,52),(0x4a4a6,23,34),(0xe99ef,24,35),(0x329ab8,24,36),(0x34725,24,44),(0x6678e,24,48),(0x37c86,24,49),(36514,25,34),(9886,26,43),(10413,27,43),(2084,28,43),(29561,29,36),(3267,29,43),(48798,29,44),(0xbb87d,29,46),(0x4d9b8,29,49),(0x577e7,29,50),(0x6c990,31,34),(0x767a5,31,49),(0x2b5c40,34,36),(49151,34,39),(0x4ee18,34,40),(31058,34,43),(0x307073,34,45),(0x8ecb3,34,46),(0x28cc54,34,50),(0x14dda1,34,51),(88035,34,52),(5516,36,39),(0x37a261,36,44),(0x1d9a60,36,46),(0x429216,36,49),(0x3b7008,36,50),(0x27943c,36,51),(0xd92d1,37,52),(1352,39,52),(15177,43,48),(12819,43,52),(0xa7157,44,44),(0xb56cd,44,49),(0x10f7ae,44,51),(0x1eedfa,45,46),(0x28dd6,45,50),(0x1b5279,46,52),(0x2970d,46,53),(0x15bee0,47,50),(0xa3831,48,48),(0xd1ce0,48,49),(0x1e9a9c,48,51),(0xd6b3a,49,52),(0xec812,49,53),(0xa3f46,50,52),(0xb27c9,51,51),(71282,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(83779,![0,2,-1,0,-4,2,2,-2,2,2,-1,-3,1]),(63,![1,20,-14,-4,-40,19,19,-22,15,15,-11,-26,5]),(2199,![4,-12,6,-1,2,-8,-8,-4,23,23,19,-13,-40]),(0x47181,![4,2,-2,1,-1,-2,-2,4,1,1,2,0,1])]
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
theorem conclusion : AffineWireTree.Solves t2301 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2301

namespace W113Vega13.C04.N2302
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2302.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x29dbe1cedb30db844e340d8,0x10110201100,[.raw 2 0x3dd7f5f 28 0x135021931102b012706d2230a20141a01be1301aa1201b40d078413]⟩,⟨2,0x13b917997cd41af59ca19ca,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x816b98d20c31f786ebe880,0x1110012000111,[.raw 2 0x15f7fd5 10 0x131020c020706013302]⟩,⟨2,0x73729fe0583ad477fda7ce,0x110012000111,[.raw 2 0x35f7fd5 10 0x1310207040133020c04]⟩,⟨2,0xd4d2b33ac80eb9b7eda822,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x5693320d3321420e26c1ea,0x1102111000,[.raw 2 0x3f5f57f 10 0x133020131020c020706]⟩,⟨2,0xb76eb21b08c7a181033658,0x1001102111000,[.raw 2 0x1f5f57f 10 0x133020c040131020704]⟩,⟨2,0x36c891e9e954bb6e78c2a,0x110010200111,[.raw 2 0x35f7fd5 12 0x13102220207060133020c04]⟩,⟨2,0x811fde926d78d3acbc1a38,0x1101001012011,[.raw 2 0x177ddf5 8 0x134020c04013502]⟩,⟨2,0x19f22e7495dd974d36ba4e,0x101001010211,[.raw 2 0x377ddf5 17 0x5340f31021d021906180a0b0a0d013202]⟩,⟨2,0x3cba9b6f8132c468d0d490,0x110001000211,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2302.length) := [(0x67b8eebcea09e2dcb4f06f2,3,47),(0x57599d7a2e21becf4661408,12,25),(0x5cafff6a8450f31e44c408,12,33),(0x12937c9e4c00c6929de57a,12,41),(0x9fd3d0ff64031fa399a5c,13,13),(0x1ac5843c17b1dd97bf24e84,13,24),(0x352a973c5d9f5fd66f99cfc,13,36),(0x41524b5ad9b00c557a84180,13,45),(0x984fa17bf3f64dd639e6d0,13,48),(0x60da22a1a8b08f683fd766,14,49),(0x4417a370bc8e00acadb01c,15,15),(0x116eeee18e0b112bac5e06,15,43),(0x2eba6ccb5aacc5b9d2a7614,15,49),(0x362b949852bdee647744b60,16,34),(0x10015ec0d4f8ea76ca5b20,16,43),(0x27af4dff998f4b9b743122e,16,45),(0xd73954de6f5eb08c87dabc,16,46),(0x157b8b61003e636fdd61546,16,47),(0x45e605463c2b8727c14ba6,16,49),(0x21d78835498fe90584cec5e,16,52),(0x2ea01503e1429b13cecf818,18,18),(0x1000ba562901b5fb1db0b34,18,25),(0x6aaa7e4e07735551d7fc3c,18,29),(0x28ad053e3e0c945e269d414,18,34),(0x6e45166febea0c449aaafa,18,43),(0x1eb10c040b3e22e709ed3d2,18,46),(0x1b1bd52c61635c7c0bf16d6,18,51),(0x17586644c268ed95705a4e,19,43),(0x1192ea5cf35fb82b68d7de,19,45),(0x1eb37b5cf6c5117479ab83c,22,36),(0x4459d9927095c263af4b6a,22,52),(0x5f2aa9427a92192e379f848,23,34),(0x7d348857998312da39eea,23,43),(0x355cf427a47da61426007c,24,25),(0xb3239bd93b50eb11a2b474,24,29),(0x2e02a91bff9ce206a064d8c,24,34),(0xa1a498507239b5f0fe69ef8,24,35),(0xec21364748baf14edaa1a,24,43),(0x320ee89dc7ec631704b215c,24,47),(0x11927f9004574d86f478,24,49),(0x10a9a22c14e9313d18cc58,25,25),(0x11de7727f97ebf60927710,25,43),(0x465b5ca476eb9ea6fe4bb6,25,45),(0x2fddb243da0660693b43cb8,25,52),(0x2dd729f54796f5dc1f7bf4,26,34),(0xbebfd7160cadf44d37c1e4,26,36),(0x5fd8934516dfd08ba637a,26,43),(0x246418ecfab9a661dce9f62,27,49),(0x3e966092f54ee971b78b44c,28,36),(0x993dcb4612a1fd779a6b4c,29,29),(0x85d24917cb2fc380eb04c2,29,48),(0x27c8416bc693ac1d3ca821c,29,49),(0x1ef0f9b584d8bbb78d5a236,29,51),(0x4289306526db4f3656b7fb8,29,53),(0x1ef281d61531db060c71a,30,43),(0x879b1175421d9c6dc8a894,30,52),(0xd564c04a944fd3cecd1808,31,34),(0x7abebf015b7debcfd8ffac,32,36),(0xb316dc907559519c380560,32,52),(0xcc4761fad2a1165901ba5e,33,48),(0x25b445330fb2151ccb82558,33,52),(0xa1e75738ecf7a05a439236,34,46),(0x1d1b280338698c43e7258c,36,38),(0xe6b442f27fb879db4aa00d4,36,47),(0x442fbb384113e260e95fee,38,48),(0x4f2cc418f8e8590d235eb,39,51),(0x8349d8a36b2b2dc486651,41,45),(0x333b907eca5f56473e8aec,41,52),(0x470d75c7772bd75695dd5,42,43),(0x4233bac53901a687b5c42,43,43),(0x46cc0a798f124db9944be,43,45),(0x15ff6507fb67ef9112cd05,43,46),(0x37bf8d2015bfb1148aa4541,44,44),(0x2c5305cbaf3d75fbe57474a,45,45),(0x8b5342ef867f540dc6a4233,46,47),(0x87693a1b9569fc8ffe3a59,47,47),(0x8797f72fce334cef517ca44,47,50),(0x53b316cd8089ace0cb2da75,48,48),(0x2ddfd6688c8d7606cbb2797,48,51),(0x14d025c35bdb4923c3ce65a,51,51),(0x4d591086b7ea384ca9a2a13,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2302 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2302

namespace W113Vega13.C04.N2304
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2304.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1de77,0x110012000111,[.raw 2 0x35f7fd5 10 0x1310207040133020c04]⟩,⟨2,0x29b31,0x1110012000111,[.raw 2 0x15f7fd5 10 0x131020c020706013302]⟩,⟨2,0x33cf3,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x1cf45,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x3b8fe,0x110100201100,[.raw 2 0x35dff5f 24 0x1350203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x19c12,0x1010110200100,[.raw 2 0x1dd7fdf 27 0x13402192e142c012b1e23061d021c081a02160812020d1e032817]⟩,⟨2,26449,0x1110010200111,[.raw 2 0x15f7fd5 12 0x1310222020c020708013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2304.length) := [(9518,0,0),(19319,0,1),(19682,0,2),(19505,0,3),(19377,0,4),(19187,0,5),(19235,0,6),(19532,0,7),(19625,0,8),(19255,0,9),(19846,0,10),(20130,0,11),(19683,0,12),(0x1195f7,0,44),(9610,1,1),(19751,1,2),(19518,1,3),(19416,1,4),(19676,1,5),(19182,1,6),(19573,1,7),(19438,1,8),(19222,1,9),(19391,1,10),(19149,1,11),(19998,1,12),(9663,2,2),(19383,2,3),(19351,2,4),(19353,2,5),(19458,2,6),(19470,2,7),(19263,2,8),(19770,2,9),(19487,2,10),(19387,2,11),(19097,2,12),(9713,3,3),(19476,3,4),(19422,3,5),(19609,3,6),(19425,3,7),(19394,3,8),(19487,3,9),(19382,3,10),(19526,3,11),(19414,3,12),(9923,4,4),(19754,4,5),(19347,4,6),(19575,4,7),(19166,4,8),(19147,4,9),(19708,4,10),(19180,4,11),(19288,4,12),(57200,4,29),(0x85d9e2,4,36),(9066,5,5),(19221,5,6),(19917,5,7),(20274,5,8),(19471,5,9),(20836,5,10),(20338,5,11),(17968,5,12),(9396,6,6),(19368,6,7),(20556,6,8),(19706,6,9),(20097,6,10),(19665,6,11),(18927,6,12),(9809,7,7),(19172,7,8),(19079,7,9),(19461,7,10),(18929,7,11),(19307,7,12),(0x945c85,7,36),(0x2fe975,7,48),(8855,8,8),(19428,8,9),(18056,8,10),(19934,8,11),(21164,8,12),(9758,9,9),(18820,9,10),(19858,9,11),(20563,9,12),(9061,10,10),(18084,10,11),(20684,10,12),(0x66421,10,24),(9008,11,11),(20136,11,12),(8561,12,12),(67363,12,43),(0x5b07eb,12,45),(0x38b2d,12,46),(0x20f74f,12,49),(0x284c0,13,24),(0x6bfe1,13,45),(0x2d2f6,13,48),(0x14a962,13,53),(20238,15,43),(0x3e3ba,15,48),(0x1ae65,15,53),(0x2b509,16,49),(20394,17,43),(0x1404f0,18,46),(0x37b6a,18,48),(17737,19,43),(0x47291,19,48),(98755,20,45),(2215,21,43),(53811,22,24),(3982,23,43),(455,24,29),(0xc6bda,24,34),(0xc6d46,24,35),(0x59978,24,44),(0x2a903,24,46),(0x39ac5,24,49),(0x25e90,24,52),(0xb178b,24,53),(880,25,43),(12002,26,43),(0x396b7,26,48),(0x4cffe,28,48),(44840,29,29),(56642,29,34),(0x56fb4,29,44),(0x8956f,29,46),(0x1b272,29,48),(0x541f1,29,53),(6313,30,43),(0x3f01d,30,48),(14003,31,43),(0x1a5c7,31,48),(0xa5924,31,53),(6607,32,43),(0x19c4f,32,48),(29450,32,53),(0xc6e2f,34,36),(0x2519ac,34,45),(0x2b1ccf,34,46),(0x983a9,34,49),(0x10474b,34,51),(0x32e2ed,35,36),(25797,35,43),(0x85d6c,35,46),(0xff217,36,45),(0x1b5d8c,36,49),(0x243bc3,36,51),(0x7bfbf,36,52),(0x2f923,36,53),(65787,44,44),(0x1b7327,44,49),(65804,45,51),(0x124b88,46,47),(0xa3573,46,49),(0x500cd,46,51),(8112,47,51),(0x2e4da,47,53),(0x1ba91a,49,53),(0xb2c32,51,51),(0x74b9d,52,53),(0x25da97,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(515,![18,8,-7,0,-35,-2,3,-24,29,40,-29,7,-5]),(512,![22,8,-16,0,-10,31,-4,23,5,-14,-7,-40,-35]),(856,![3,0,-2,0,-9,37,10,-10,-40,-3,-31,-4,37]),(794,![27,12,-17,0,-20,9,-8,-14,33,33,-13,-25,-40]),(185,![11,-8,4,0,3,23,11,-1,-6,-10,-33,-40,27]),(208,![21,21,-20,-8,2,-14,40,6,-38,10,-16,13,-11])]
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
theorem conclusion : AffineWireTree.Solves t2304 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2304

namespace W113Vega13.C04.N2307
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2307
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2307.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,30470,0x110012000111,[.raw 2 0x35f7fd5 12 0x13102070401370135013306]⟩,⟨2,0x2c5b5,0x1110012000111,[.raw 2 0x15f7fd5 23 0x1e36053505341e31052e012632240a190c0e3c13013302]⟩,⟨2,16198,0x1110010200111,[.raw 2 0x15f7fd5 21 0x1e3605341e31012a3c220c190a0f0a0b3c11013302]⟩,⟨2,95883,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13602013302]⟩,⟨2,5521,0x1110010001211,[.raw 2 0x15f7f75 36 0x1360201af3401fa3304a631642e4b2c012b012a6423641d3c190284180a12141103901b]⟩,⟨2,89748,0x1110010001121,[.raw 2 0x15f7f5d 11 0x136021933012b01291907]⟩,⟨2,10046,0x1000102111100,[.raw 2 0x1fdf55f 23 0x19373235193319321931192e192d012b01263213012c02]⟩,⟨2,0x39a49,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,41963,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,11752,0x1010110200100,[.raw 2 0x1dd7fdf 27 0x134020f30282e142c012b1e23061d021c081a02160812020d2817]⟩,⟨2,11982,0x1010110201100,[.raw 2 0x1dd7f5f 31 0x132020a351931192e192c012b282328220a1d021a04190a180a12020d321b]⟩,⟨2,73266,0x110100101120,[.raw 2 0x35df75f 25 0xa370a320a30142e0a2c012b1422041d021c02101915013502]⟩,⟨2,26539,0x110100100120,[.raw 2 0x35df7df 31 0x7d377d347d2e7d2c0b2b012a02ac220a203c1d0a1002ac1501350130012e06]⟩,⟨2,15710,0x2110100101100,[.raw 2 0x35df75f 6 0x13702013502]⟩,⟨2,0x2562b,0x101001210011,[.raw 2 0x377ddf5 31 0xa351931192e192c012b282328220a1d021a04190a180a12020d321b013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2307.length) := [(2751,0,0),(5445,0,1),(5273,0,2),(5602,0,3),(5232,0,4),(5633,0,5),(5338,0,6),(5811,0,7),(6145,0,8),(5378,0,9),(6158,0,10),(5383,0,11),(4767,0,12),(2816,1,1),(5808,1,2),(5325,1,3),(5057,1,4),(5669,1,5),(5236,1,6),(5586,1,7),(5738,1,8),(5611,1,9),(5803,1,10),(5608,1,11),(5250,1,12),(3061,2,2),(5169,2,3),(5378,2,4),(5337,2,5),(5424,2,6),(5530,2,7),(5210,2,8),(5387,2,9),(5331,2,10),(5405,2,11),(5825,2,12),(2766,3,3),(5613,3,4),(5487,3,5),(5606,3,6),(5517,3,7),(5491,3,8),(5570,3,9),(5514,3,10),(5530,3,11),(5496,3,12),(0x2c0e58,3,55),(3062,4,4),(5226,4,5),(5961,4,6),(5928,4,7),(5477,4,8),(4945,4,9),(5470,4,10),(4972,4,11),(6156,4,12),(0x8d0d4,4,55),(2766,5,5),(5349,5,6),(5451,5,7),(5655,5,8),(5636,5,9),(5788,5,10),(5659,5,11),(4947,5,12),(2894,6,6),(5632,6,7),(5399,6,8),(5210,6,9),(5339,6,10),(5225,6,11),(5997,6,12),(2346,7,7),(4384,7,8),(6055,7,9),(4255,7,10),(6027,7,11),(6557,7,12),(2177,8,8),(6598,8,9),(4337,8,10),(6577,8,11),(6044,8,12),(2574,9,9),(6658,9,10),(5154,9,11),(4137,9,12),(2108,10,10),(6617,10,11),(5967,10,12),(2559,11,11),(4125,11,12),(2938,12,12),(0x40f728,12,34),(0x472186,12,45),(0x6fb9a,13,45),(37223,13,48),(14262,14,43),(7474,15,43),(0x4b93a,15,46),(0x33be4,15,48),(0x242c0,16,34),(8018,16,43),(0x7dfb3,16,49),(18754,16,54),(30931,17,43),(23045,18,34),(4160,18,43),(0x3908b,18,46),(0x62ca6,18,53),(35967,19,46),(0x33b0c,20,49),(0x21659,22,24),(4725,23,43),(56022,24,25),(0x82547,24,29),(0x2ff16,24,34),(15259,24,43),(0x491b1,24,44),(0x72805,24,46),(0x5ed5e,24,47),(0x15cb02,24,50),(0xe9834,24,55),(19557,25,43),(13772,26,43),(0x3156e,26,46),(0x20f3d,26,54),(2733,27,43),(31934,27,54),(0x701e3,28,46),(0x3f39c,28,51),(0x22f8b,29,29),(90507,29,31),(0xb3f89,29,34),(0x5c8b3,29,44),(0xcabbb,29,46),(0x4a0cb,29,48),(0xc76ac,29,49),(17124,29,54),(0x27a13,31,54),(17481,32,51),(0x28948,33,54),(0x41cef3,34,36),(0x2ea395,34,45),(0x148f66,34,47),(0xa3025,34,55),(18837,36,43),(0x21780b,36,49),(30919,40,55),(932,42,43),(41723,43,46),(0x95ba5,44,45),(0x76dc1,44,48),(0xc4850,44,49),(0x1289ce,45,46),(0x37c9a,45,52),(0x727c9,45,53),(0x2abcc,46,46),(81423,46,47),(0xeecda,46,55),(0x7d9e1,48,54),(0x2e3a9f,49,55),(0x100278,51,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1073,![13,2,-2,0,9,2,2,-31,-38,26,-40,26,32]),(35297,![2,1,-1,0,-1,1,0,0,-2,1,-4,1,1]),(91,![24,6,-9,0,-13,14,4,-2,-19,9,-40,9,5]),(2446,![12,9,-8,0,-27,13,-17,-7,16,18,18,18,-40])]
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
theorem conclusion : AffineWireTree.Solves t2307 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2307

namespace W113Vega13.C04.N2308
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2308
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2308.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1b46ee8b0d38c7cdedf0718,0x1000120111100,[.raw 2 0x1fdf55f 27 0x14371436143514341432282e142d012b101802170a0f5517012c02]⟩,⟨2,0xa1a127b7acd3baa264a366,0x1000102111100,[.raw 2 0x1fdf55f 23 0x1935193319321931192e192d012b0126320c3213012c02]⟩,⟨2,0x9b3f2305fec1c0d2cec49c,0x1010110201100,[.raw 2 0x1dd7f5f 31 0x1320223370a310a2e0a2c012b46232822081d021c0613081204111e0b461b]⟩,⟨2,0x396964af1b71224551714c,0x1110020001111,[.raw 2 0x15fff55 34 0x1360201fa37029334643301c82e01af2c012b012a6423281d50180a12141102de19]⟩,⟨2,0x118e3b994f193128c6bbaba,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13602013302]⟩,⟨2,0xfc1dd08135a496d27a452c,0x1110012000111,[.raw 2 0x15f7fd5 23 0x1e36053505341e31052e012632240a190c0e3c13013302]⟩,⟨2,0xc799f2d0d8007bc4fda942,0x1110010001121,[.raw 2 0x15f7f5d 11 0x136021933012b01291907]⟩,⟨2,0x90e29b0c29708b85121bd0,0x110012000111,[.raw 2 0x35f7fd5 33 0x69373736373401a031372e372c012a3223141f1618140f0a0e01d2190133020c04]⟩,⟨2,0x90fa0c18ac41ed7097128c,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0xf83ed6509a6ce9fe9f85a,0x1101110200,[.raw 2 0x3f5d5ff 31 0x4b376434643301af31192e012b012a6423281d50180a12141101af19013602]⟩,⟨2,0x18fcbc1363cc852f11594ae,0x101021010011,[.raw 2 0x377ddf5 8 0x137020b04013202]⟩,⟨2,0x303a44a3392a85d02a060,0x111012000011,[.raw 2 0x3577ff5 23 0x12c021935193319321931192e192d012b0126320c3213]⟩,⟨2,0x99ab2488e74542fc3179c4,0x101001210011,[.raw 2 0x377ddf5 31 0x23370a310a2e0a2c012b46232822081d021c0613081204111e0b461b013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2308.length) := [(0xc9528eae292a814ac3f6018,12,18),(0xc7cbbd74c63cf11e37c375c,12,24),(0x42b1db4e31dc288c514bdc0,12,26),(0x3b9058f2360b0c0afdb72c,13,13),(0x10a04e27d62f79355eac498,13,18),(0x227b9ddcf00af9ae10e9a4,13,24),(0x1fa52722977c5514ab05fdc,13,35),(0x8791121ac61b79b1360522,13,46),(0x778891f0b38b4916d62ebb0,13,49),(0x138957dfce3863e78e2abb6,13,55),(0x5238817efde2be866dcba2,14,43),(0x5e05a561ec633ef85c656,15,43),(0x27da148728edf44e1605e4e,15,46),(0x1ac11bc7c525b1057205a5a,16,45),(0x1f802761e9f55aab44f9c8e,16,49),(0x319455325149df4465c5fa,17,43),(0x323796f9d713645bf3d2116,17,46),(0x3fa28ddf39f536203a0690,18,18),(0x1d8f3862dabb1c6d3326990,18,25),(0x11978ad64fb8d6b87471514,18,35),(0x55a88db9760cc575de22cd6,18,46),(0x37b27992dda0de47e9f911c,18,49),(0x78ca33ff181c329a9ce894,18,54),(0x1d5f10c62083fb018a5536,19,43),(0x903e0077383b9bfedbc334,19,46),(0x964e7e1163d6ec382f2f64,19,49),(0x3b1962bf8f76a1d5d0240f8,20,34),(0x2a15dad5bd2cd021520d8a4,20,51),(0x131297d6bf942d60fbc1d2e,20,52),(0x584f0ea38761a0e78bd9c,21,55),(0xdca2493695a742d75df3f8,22,24),(0x7205e877503d164935b546,22,52),(0x6c91ad6576e80e90b276a4,23,34),(0x1bd1c708b89f9223910448c,24,29),(0xd363d64c3ec48f09592fe,24,43),(0x4e2f93ecfbbb332123f78fa,24,47),(0xa9d123eb4e3b5007c3ad46,24,49),(0x36903b8c084a9fbed7d1d3c,24,51),(0xf3981405977a8df0ae566a,25,54),(0x2e9554c83a7fd2d6cbc32c,25,55),(0x3b5005ec3935680b1ef0294,26,54),(0x19b249cbe4952bca52d118e,27,51),(0x205eea4e4a50c2c46f80af4,28,29),(0x3a4191b52dc3e1d8229b038,28,46),(0x41361cb661f6ccf9b13398,29,29),(0xccb0bd47a26cd6f6053c14,29,31),(0x162debd587e14e6afe4ee,29,43),(0x1be2c10daeb6992aef0a4a2,29,45),(0x26c67aa7139b47643a4ff30,29,46),(0x280bcd8baa66c21f29eb368,29,49),(0xb6a631261ffe9d232428ac,31,36),(0x17093c728e46972230595dc,31,48),(0x153cc530d3e02b6d840510e,31,52),(0x2a1bdb656e9503f89e8c6c,32,54),(0x5fc28731c35f0d0d1b45708,33,34),(0xbcc53f0a4bc6a6392557e8,33,46),(0x28db2169afa7f6591c0a92c,33,54),(0x43f63433e6dac99a9ed14a,34,39),(0x83d8afd471cbbb8ce045fa,34,41),(0x8531d05bd01db7b7844dac,34,42),(0x7a97b16dbed8ea434a569d2,34,45),(0x985d2c2e79736f801a6788,36,43),(0x2fe80e31ad68b2f555c351c,36,45),(0x1a56376e5be1fd5c83c45,38,44),(0x5c29daedbc4569c1720cba,38,51),(0x783f1a93122dbf9409422f,39,48),(0xab7312331bf63720a49624,39,49),(0x2f4ef24b66d587386e84eb,39,55),(0xee4619177b15582a5f1a,41,43),(0x80d6e6dd4318d9c8f27d2f,41,55),(0x29f7d34494cd3a6f01a13,42,43),(0x1136ff9a832a5ec91fb2d,43,43),(0xe28dffae3fb51a70e5f61b,43,46),(0xb169176746e0d306a5b96,43,52),(0x22b0e941ee69006a8ccb64f,47,55),(0x19508b97ea987ce7d9166c7,50,50),(0x4bc8b81880dfffdf5c48572,50,52),(0x2c341513759357406f20e0c,52,55),(0x5f6071e8a7f98e802ce52fd,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2308 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2308

namespace W113Vega13.C04.N2310
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2310
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2310.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x3bdda6fba201ee089f9416,0x1000210101100,[.raw 2 0x1ff775f 24 0x137020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x4366a15ae6a92c9157866,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13702012c020404]⟩,⟨2,0xdcb7bc597afc478465f52,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013702]⟩,⟨2,0x11554d6b74a7b184a226a2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020404012c02]⟩,⟨2,0x234f76e26a92b894d22e2,0x111001010211,[.raw 2 0x357ddf5 21 0x3231012b01260a1d0a1c0a1a0a180a0d3211013702]⟩,⟨2,0x2266fd5a04713cbdb25f70,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13702482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x21273cc3105daaba63ae,0x110012000111,[.raw 2 0x35f7fd5 10 0x1310207040133020c04]⟩,⟨2,0x81ffce807733a1039360,0x110012001111,[.raw 2 0x35f7f55 14 0x1310130012e0207080136020c04]⟩,⟨2,0x120b592b33890556da3f9a,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013702]⟩,⟨2,0x192596c35edf44c9b0b0e6,0x1000010201111,[.raw 2 0x1ff7f55 40 0x137013501310130012e02220c4b3632341931322e01270926192501c8230196226e1d0a1c02c517]⟩,⟨2,0x22d55ffa0cb82e735013c,0x1100010200111,[.raw 2 0x17f7fd5 18 0x137013501310222020b0a0133012f012c06]⟩,⟨2,0xe53346463403149f920,0x111012000011,[.raw 2 0x3577ff5 32 0x12c02018c3701a5352d3301be3101d72f782e032b012701262817261102b617]⟩,⟨2,0xd902bf76e2e421df9dab4,0x111021000011,[.raw 2 0x357dff5 8 0x12c020137020404]⟩,⟨2,0xdfc12f1ef68827d00fea4,0x110102100100,[.raw 2 0x35df7df 39 0x1c83701963601963403db317d2e022a03270a2601fa22321d1e1c320b03db1901350130012e06]⟩,⟨2,0x11a24b76c0e670ad9499a,0x1102110000,[.raw 2 0x3f5f5ff 32 0x1360201a03701873155306e2e0127012614210a1f0a1a14160a124a0d01a019]⟩,⟨2,0xdc3f045fa597f85bfe2fc,0x1102111000,[.raw 2 0x3f5f57f 23 0x133020f3714310221021902170210020f040e060d1913]⟩,⟨2,0x8262947c1395349c9b61c,0x100102100100,[.raw 2 0x37df7df 20 0x13701360131020b0801350130012f012e012c0a]⟩,⟨2,0xd4fa0465760373754164,0x11101211000,[.raw 2 0x3d5dd7f 18 0x133012f012c060137013501310222020b0a]⟩,⟨2,0x93a4ffa48e4ed2ff7d01e,0x110001001211,[.raw 2 0x35fdf75 25 0x1310130012e060a370536233101290a22021d1a18040d2311]⟩,⟨2,0x8d4a5368d3279b096ef2c,0x1001010200111,[.raw 2 0x1f77fd5 36 0x2d371936283523311430052d192c012b018222021a061808120c0e461b012f012e012c06]⟩,⟨2,0x774e89129a69a9f2d6cc,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13002012e02]⟩,⟨2,0x392795975707c95bd210c,0x1012010001111,[.raw 2 0x1df7f55 8 0x130020136020b04]⟩,⟨2,0xaa2bdfd14e26c93028f6e,0x1011210000111,[.raw 2 0x1d77fd5 17 0xa3705340530061d021a020e0a0d012e02]⟩,⟨2,0x17b9a4e04040f62dc939c,0x1111010001211,[.raw 2 0x1577f75 14 0x130020b04013701360131020408]⟩,⟨2,0xb459a8a86fbf4d291c976,0x101110200,[.raw 2 0x3fdd5ff 14 0x137013601310204080130020b04]⟩,⟨2,0x9949357d37ae712a1600,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2310.length) := [(0x31ec6a0ada0c00faa5fcc,13,13),(0x54019ead4950af102b3bbc,13,14),(0xadf116cdad4f27cde0540,13,18),(0x1c8fd51d1a7af65a78182c,15,15),(0x1c4a2310d98c1e364fb38,15,32),(0x1a853164fcea494ebbbe8,15,43),(0x5546aa72c1ab2676da0bc,15,45),(0x84790eec3fd8015f62cd4,16,26),(0x18843033bb8721f462bd22,17,46),(0x35b190cac612b7f0daee4,18,18),(0x221c442de7114295f0d18,18,25),(0xdfc2d117fb009c0d5a600,18,26),(0x2976a2d317b6985afc73e,18,43),(0x139c3dba27bdb41699e88,20,24),(0xcf871e7fd07d0b1b3eb98,22,23),(0x585cce17b7ed5a5f7bb48,22,26),(0xe25ccc70195956536e490,22,31),(0x24d1736d9c8043d2bb468,24,25),(0x38e6a12d412e37cf0e81c,24,39),(0x3d762b4b182f2fed7f20e,24,43),(0x1f13e7ee384aecc748b260,24,47),(0x18b18e5ac40d22965ce152,24,54),(0x12e9ccaff9deac3c52e3f8,26,26),(0x19f583654fffff61b662c,26,41),(0x143696fe1499c6ee3be14,27,43),(0x206f3fcecd9c24813ec8,27,47),(0x51e7bd69fb328f2d7cc478,28,29),(0x2bdc68e1f36c220bea12,28,43),(0x4419dc5bd403ab214cd22e,29,40),(0x7b89baad74a3033b14636,29,43),(0x419cc26798b0d668a45250,29,46),(0x1dddbcd7fa43c6fae213b6,29,54),(0x2a97b5c678d3c43c84ffe,30,48),(0x4cbec21988f3927f9458c,31,47),(0x1061f03522646bd5cdf14,31,49),(0x93650d8f0b8fad01432cc,32,32),(0x3370fff442e79e7162a570,33,34),(0x8ff56d5e00622cbc4d34aa,33,49),(0xb31702389ecd8ab3b7fc,34,41),(0x1b77970f9db15fbe2b94e4,34,42),(0xc0de4b71ab7fd27af54e,34,43),(0x94e376eea67d00d5454ca,35,38),(0x4b049b4121fbf9237e7fa,35,41),(0x751fad1cad37c8a0f030,35,42),(0x10872df96108da231083,38,38),(0x9e20c200721c058389006,38,46),(0x73a361331319e9ab730c9,38,49),(0xa3032cc379ab0a51a0aac,38,51),(0x467d37149e3d23792f873,38,54),(0x118950cebfbb601f32efce,38,55),(0x2696f28c33936c9cbd8dd,39,44),(0x7c6f37500d16034565a5c,39,48),(0x12addb1b43922fac7921cf,39,49),(0x1cf45cca66956d00348fe,39,51),(0x30339e4dc187e0b0b575,41,45),(0xdc5d51b74d229d8ee63a,41,48),(0xdcd8025504d299f10ecad,41,49),(0x8f32fd52c7023b29c0c61,41,51),(0x5b4ee3eed5384975a9869,41,55),(0x696131b078ef9236eb0d,42,43),(0x679d1423cb2083b32f927,42,49),(0x2ae26abc5a0e6ec7b644f,42,51),(0x6f31d75afc81ef2a1bc4,42,54),(0x46040064bc904879db3d,43,43),(0xc4f9d5d0ed4bd0549966,43,45),(0x373c637dbf30c3ef5d13b,43,54)]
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
theorem conclusion : AffineWireTree.Solves t2310 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2310

namespace W113Vega13.C04.N2311
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2311
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2311.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x28802,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x40a64,0x121001010011,[.raw 2 0x377ddf5 6 0x13702013202]⟩,⟨2,26547,0x1020110101100,[.raw 2 0x1fd775f 6 0x13202013702]⟩,⟨2,81199,0x1000100111120,[.raw 2 0x1fdf55f 36 0x5a352d337830552f01cd2e0a2d0a2b01962401f022121d1018061002c00c01ff1b012c02]⟩,⟨2,41929,0x1010110201100,[.raw 2 0x1dd7f5f 32 0x132023c3741364131412e412c022b0a236e221e1a141906131412780b01be1b]⟩,⟨2,7161,0x1110012000111,[.raw 2 0x15f7fd5 12 0x13501320131020b08013302]⟩,⟨2,42222,0x1110210001111,[.raw 2 0x15f7f55 10 0x1300224020b06013602]⟩,⟨2,50227,0x1110010200111,[.raw 2 0x15f7fd5 14 0x135013201310222020b0a013302]⟩,⟨2,29488,0x1110010201111,[.raw 2 0x15f7f55 12 0x13002240223020b08013602]⟩,⟨2,43388,0x111012000011,[.raw 2 0x3577ff5 23 0x12c021935193319321931192e192d012b0126320c3213]⟩,⟨2,0x29b85,0x110012000111,[.raw 2 0x35f7fd5 10 0x1310207040133020c04]⟩,⟨2,12540,0x1102110000,[.raw 2 0x3f5f5ff 16 0x136020135013201310130012e020b0c]⟩,⟨2,63721,0x1102111000,[.raw 2 0x3f5f57f 12 0x13302013501320131020b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2311.length) := [(6427,0,0),(12784,0,1),(12778,0,2),(12743,0,3),(12874,0,4),(12665,0,5),(12674,0,6),(12241,0,7),(12511,0,8),(12914,0,9),(12644,0,10),(12524,0,11),(12748,0,12),(6526,1,1),(13012,1,2),(12177,1,3),(12116,1,4),(12761,1,5),(12810,1,6),(12969,1,7),(12783,1,8),(12696,1,9),(12760,1,10),(12936,1,11),(12973,1,12),(6555,2,2),(12219,2,3),(12338,2,4),(12740,2,5),(12771,2,6),(12679,2,7),(12730,2,8),(12861,2,9),(12712,2,10),(12820,2,11),(12891,2,12),(6483,3,3),(12957,3,4),(12862,3,5),(12795,3,6),(12788,3,7),(12865,3,8),(12744,3,9),(12797,3,10),(12801,3,11),(12759,3,12),(0x1995e0,3,45),(6828,4,4),(12693,4,5),(12704,4,6),(12219,4,7),(12460,4,8),(13017,4,9),(12790,4,10),(12780,4,11),(12914,4,12),(6382,5,5),(12716,5,6),(12473,5,7),(12615,5,8),(12699,5,9),(12540,5,10),(12518,5,11),(12738,5,12),(6364,6,6),(12480,6,7),(12575,6,8),(12703,6,9),(12549,6,10),(12527,6,11),(12761,6,12),(7103,7,7),(13213,7,8),(11844,7,9),(13017,7,10),(13051,7,11),(12082,7,12),(0x518656,7,36),(0x19791,7,48),(0x24b837,7,49),(6507,8,8),(12448,8,9),(12770,8,10),(12656,8,11),(12184,8,12),(0x1c0284,8,46),(6598,9,9),(12571,9,10),(12347,9,11),(12643,9,12),(6430,10,10),(12780,10,11),(12431,10,12),(6410,11,11),(12556,11,12),(0x34a3de,11,34),(0x16d6e3,11,48),(0x49da1f,11,49),(0x127f7f,11,53),(6643,12,12),(31301,12,18),(0x1e01c4,12,45),(0x75dfa,13,45),(0x41b3a,13,48),(40117,15,34),(19373,15,36),(0x1c9ae,15,49),(0x90175,16,34),(0x274fa,16,45),(0x73611,16,46),(0x74c24,16,48),(0x59ea7,16,49),(0x1bcb5,17,34),(21137,17,43),(0x1c1fa,17,46),(7167,18,43),(0xde210,18,46),(0x80bb9,18,47),(0x56449,18,53),(0x25427,19,34),(49685,19,48),(13017,20,43),(0x5fe91,23,34),(0x1e41e,23,48),(0xdc676,24,34),(0x68760,24,46),(0x1f345,24,47),(0x3c570,24,49),(0x80aeb,24,53),(44925,24,55),(0x36870,25,48),(66181,26,34),(42,26,48),(4067,28,43),(74447,28,46),(23282,29,29),(0x7109a,29,44),(0x50620,29,45),(0x3a8aa,29,46),(0x5fbde,31,48),(0x352bd4,34,36),(0x21e5f9,34,45),(0x382a0,34,53),(0x4e361,36,36),(19611,36,43),(0x90934,36,45),(0x2ea306,36,49),(0x34766,36,53),(1043,42,43),(20964,42,48),(17501,43,47),(19886,43,49),(12069,43,50),(7721,43,52),(3139,43,54),(0x4ed63,44,45),(0x40522,44,49),(71573,44,54),(69583,45,46),(0x7e751,45,50),(0x12e8ea,46,47),(0x4db2c,46,52),(0x1ab5b,49,50),(0x32079,49,52),(0x16fc82,50,50),(51334,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1512,![4,4,-8,0,-40,18,18,-5,8,2,-14,-11,10]),(1974,![10,-7,3,0,-5,-4,-4,-8,19,27,5,-15,-40]),(2639,![11,-4,3,0,16,4,4,-40,-16,19,-8,-10,17])]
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
theorem conclusion : AffineWireTree.Solves t2311 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2311

namespace W113Vega13.C04.N2315
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2315
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2315.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xba78d902b33150de83cb24,0x110010002110,[.raw 2 0x35f7fd7 8 0x135020128020c04]⟩,⟨2,0xf27b13ad2e4c4ab86adfa4,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x72ce765d49337ce6b6dc93c,0x1110010002110,[.raw 2 0x15f7fd7 8 0x135020c04012802]⟩,⟨2,0x4484ecaa946f84808107d10,0x210010001110,[.raw 2 0x3df7f57 10 0x135020132012d012506]⟩,⟨2,0xb4fa2834a6b5dcaa573cb44,0x110001000211,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x19fc0fec501e24578cf3bf0,0x1110001000211,[.raw 2 0x15fdff5 23 0x131020c0419351934192c012b012932280a2028184b11]⟩,⟨2,0x73d67a8de9808e800a114c4,0x111001020011,[.raw 2 0x357dff5 27 0x132012f012c06053505330531052f052e0a240219061802170f13]⟩,⟨2,0x107d2c1448b871734d0e3e8,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x3a426d06fa111881c61a020,0x1110010001120,[.raw 2 0x15f7f5f 13 0x135020c04012b012919281907]⟩,⟨2,0x3d1f393444ec6f719839138,0x101001010021,[.raw 2 0x377ddfd 23 0x1320219352d2f01276424081f12190a16121408107313]⟩,⟨2,0x15e2adcbb8357bba0c838dc,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53505330531052f052e0a240219061802170f13012c02]⟩,⟨2,0xcf3f80c1210ef5f975aa4c,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d012e02]⟩,⟨2,0x534a5ce16b3e6c751b5f884,0x110010001210,[.raw 2 0x35f7f77 21 0x135020f31052d05280525021d021906180a0c0a11]⟩,⟨2,0x6b23d97a963fbf82e905ac,0x200101111000,[.raw 2 0x3fdd57f 8 0x12e020133020904]⟩,⟨2,0x3e0c19df84be1e4d543fc78,0x100101211000,[.raw 2 0x37ddd7f 17 0x12e0205330a22021d0218021604150f0d]⟩,⟨2,0x4c0c25bc462a66fb8fba8c8,0x1000110121100,[.raw 2 0x1fd775f 27 0x53505330531052f052e0a240219061802170f130132012f012c06]⟩,⟨2,0x669c1fb16088ccbb9cc9d4c,0x201001010011,[.raw 2 0x3f7ddf5 10 0x132020135012d012506]⟩,⟨2,0x18d21a01720b49241faf70c,0x1010100121100,[.raw 2 0x1ddf75f 21 0x12f0205340a32052e052c021f02190418020d0f11]⟩,⟨2,0x13ffa65649eb98f332ea4f8,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013002]⟩,⟨2,0x22fdb754ff0409bca903da0,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013302]⟩,⟨2,0x733e99c93e4627c9231fb0,0x1001101110021,[.raw 2 0x1f5d5fd 32 0x19317d2f092b042a322801c8245a1d018219141732146412640c03a919013502]⟩,⟨2,0xdf54e23e927e282fcb9338,0x1101110021,[.raw 2 0x3f5d5fd 13 0x12b0129192819070135020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2315.length) := [(0x27996da58493f2c902fd9bc,12,43),(0x302019dafc594aec58c2068,13,13),(0xf8ff0c135539b2ddc8c148,13,23),(0x17b7b7ed05b0addf76c7e10,13,33),(0x9c205571adba434c0565948,14,25),(0x1f9ccb77b72b2e2ba448ff00,15,46),(0x9b3cf4c9c7cfeaaafc1c780,15,47),(0x26252139d135b5a9a0bad90,16,22),(0xe6559a64506333d24d3ba0,17,29),(0xaba1afd4fc7f488a961dd00,18,18),(0x11b56532c2f04105d42ea7c,18,43),(0x4e3293cc2fd19232eddae50,18,47),(0xd3825a05094a9ce79bcf87c,18,49),(0x83d80536ec06635fbc7eb08,20,24),(0x3d8ea12c78f7b98b139e2c,20,42),(0xca83d505e65fcf47c0e04c4,20,44),(0x898e8f3f60062fd4240538c,20,52),(0x236dd78008617b7bc540da8,21,31),(0x3210304c6d46487dfdc78cc,21,44),(0x1207f69b66ec93d1757e4e4,21,53),(0x3b4a1656c1ef9f924600ac0,22,22),(0x199779736c0e6ced4170a90,22,28),(0x11b6ef41f18ff6abfb40df8,22,31),(0xc8cd4a3c8cafb9272658d8,22,41),(0xc79aa975ca83eb019bb0600,22,52),(0x73662a48f91d4ba2eff528,23,23),(0x1b90727ca0d9b43cecb3248,23,31),(0x6048e283402d2496f40f9c,23,38),(0x787c041c0ee346527cc0398,24,24),(0x1638d01fec3f79f6279e82a,24,43),(0x3f035566fd82e29f509a258,25,29),(0x14bc89518fa8206d655be74,25,42),(0x165620aa3acee2f9d2d5d550,26,47),(0x10ed5aa8a633809a000c871c,27,47),(0x6024c46eb8376869e9f5470,28,28),(0xbc4ae89cd874b9ef8532dd0,28,29),(0x399d930b6905c0d6701040,29,38),(0x66383a481dd541c5891a64,29,39),(0xe583764cdcf05be91dbd40,29,41),(0x6c85379a73a80cc9f6d4b0,29,42),(0x17eaf0cbbfc59267c77873e,29,43),(0x2403900ee375ec6edaf9e70,30,47),(0x38de05d23584b534cb1b338,31,31),(0x2381cd220d97185cad303ea4,33,49),(0x79791feb6c7dda3e7023ea8,33,51),(0x3a2d40647432a50a6d34614,33,52),(0xa79a75df904fe9e13461b1c,33,53),(0x433dde35613ab65690fb176,34,43),(0x1aa0eb5d7c8d5b5f66c67bc,36,38),(0x1d1550d7c76a9078da2498,36,41),(0x45f7efd6b27a20896c04e74,36,42),(0x9550a387e0afd79fb1328,37,39),(0x2e6ffedeb5e21498ebffe63,37,43),(0x248c1f45a62e31d6403788e,38,40),(0x12a4debd43b5d3891ebf00,38,46),(0xba9d2bb11d4f5db981265e,38,47),(0x14825ccce6bb615294305fc,38,53),(0x705068d61ff16d1e122f6,39,39),(0x111517c2cd7c8a88c42fbf,39,43),(0x2113606f72d35bf56c4ec8e,39,49),(0x26bc9021c084b9ed109237e,40,41),(0xce05428fe9d843f6094e88,41,46),(0xadac9f0a8cfc23fb55c006,41,49),(0x136124f3980e95c04dd747a,42,46),(0x22f6b9c7fe79f8da84fb2dc,42,47),(0x19fb43c2cf71158a03879a2,42,49),(0x20729d36bb01f95a410a16e,42,53),(0xb381321880651e73260b,43,43),(0x2a4476c032d8ebb3f3e2f24,43,50),(0xe0d05795c1740a4de1b89d,43,51)]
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
theorem conclusion : AffineWireTree.Solves t2315 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2315

namespace W113Vega13.C04.N2316
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2316
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2316.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x80694,0x101001020011,[.raw 2 0x377dff5 8 0x13202012f020704]⟩,⟨2,0x2ba4a,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x22cbf,0x110010000112,[.raw 2 0x35f7fd7 8 0x134020135020304]⟩,⟨2,49918,0x110010001112,[.raw 2 0x35f7f57 8 0x134020304013502]⟩,⟨2,0x18bf5,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,1455,0x100101211000,[.raw 2 0x37ddd7f 17 0x12e0205330a22021d0218021604150f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2316.length) := [(21721,0,0),(41868,0,1),(40785,0,2),(41830,0,3),(42568,0,4),(41989,0,5),(41601,0,6),(41554,0,7),(41926,0,8),(41929,0,9),(41877,0,10),(41919,0,11),(41877,0,12),(21775,1,1),(43053,1,2),(41713,1,3),(41644,1,4),(41897,1,5),(41069,1,6),(41042,1,7),(41747,1,8),(41802,1,9),(41528,1,10),(41653,1,11),(41773,1,12),(21906,2,2),(41852,2,3),(41197,2,4),(41635,2,5),(42114,2,6),(42167,2,7),(41634,2,8),(41646,2,9),(41747,2,10),(41656,2,11),(41764,2,12),(21029,3,3),(41980,3,4),(42049,3,5),(42112,3,6),(42103,3,7),(42074,3,8),(42074,3,9),(42078,3,10),(42083,3,11),(42059,3,12),(0x17ef53,3,18),(0x1913a3,3,34),(0x15a9fc,3,46),(0x11b00c,3,48),(0xa2739,3,52),(21018,4,4),(41948,4,5),(42237,4,6),(42196,4,7),(42001,4,8),(41965,4,9),(42087,4,10),(42071,4,11),(41953,4,12),(21083,5,5),(41890,5,6),(41820,5,7),(42160,5,8),(42172,5,9),(42044,5,10),(42172,5,11),(42097,5,12),(21279,6,6),(42701,6,7),(41943,6,8),(41942,6,9),(42170,6,10),(41954,6,11),(42044,6,12),(81262,6,39),(0x134391,6,52),(21432,7,7),(41873,7,8),(41885,7,9),(42179,7,10),(41955,7,11),(42029,7,12),(1107,7,39),(21101,8,8),(42183,8,9),(42096,8,10),(42177,8,11),(42113,8,12),(21092,9,9),(42085,9,10),(42186,9,11),(42119,9,12),(0x1bf1d7,9,36),(21073,10,10),(42105,10,11),(42082,10,12),(0xb3b99,10,23),(0x27786e,10,40),(21069,11,11),(42126,11,12),(0x37b1e,11,48),(21039,12,12),(0x3f83c,12,25),(0x1361c6,12,40),(0x19e03a,12,46),(0x126ba7,12,50),(50038,13,22),(69269,13,49),(69642,14,48),(83992,15,49),(0x14131e,16,49),(0x212c6,17,48),(0x6278a,18,25),(0x175f91,18,36),(10715,18,43),(0x58fc6,18,46),(0x90252,18,47),(5580,22,38),(16360,22,43),(9687,23,39),(0x8c7b6,23,47),(0x37a58,23,52),(0xaa6ad,24,35),(0x1b51f6,24,36),(0xdd569,24,47),(0x1e34d,24,48),(20298,24,49),(14938,25,29),(0x2a459,25,44),(0x24164,25,53),(0x1c9b7,27,48),(0x2e1ec,28,36),(4188,29,29),(51335,29,36),(11335,29,43),(0x4ecf7,29,44),(0x7d3c9,29,46),(0x27005,29,49),(16393,34,43),(0x11876e,34,46),(16810,35,38),(0x1faa12,35,52),(21940,36,38),(0x1d5025,36,44),(0x73e43,36,50),(0x3f4927,36,52),(0x5cf70,36,53),(0x6ec41,37,47),(527,38,39),(38490,38,47),(2928,38,49),(58100,38,52),(1582,39,43),(10747,39,44),(1571,39,48),(0x307496,40,44),(435,43,43),(77047,43,44),(12199,43,49),(61000,43,50),(24133,43,53),(0x695f5,44,44),(0xf46e1,44,48),(0x9e889,44,53),(0xa96f1,46,46),(0x186112,46,49),(0x24aec8,47,49),(0xb2167,47,52),(0x40af1,48,50),(0x82231,48,52),(0x1a9baf,49,50),(0x1b5bae,49,51),(0x54cae,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1339,![16,31,-24,0,-10,16,-32,-40,13,13,-4,10,5]),(0x3ad25,![0,3,0,0,-1,0,1,1,0,0,-4,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t2316 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2316

namespace W113Vega13.C04.N2318
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2318
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2318.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x7d941bee07b42f59df8bd4,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x1cd24e905a67468f8174446,0x1110010002110,[.raw 2 0x15f7fd7 6 0x13502012802]⟩,⟨2,0x44b171fed1554c7dd56af4,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x1738864c5a2e640bf4757c4,0x110002000111,[.raw 2 0x35fffd5 8 0x131020134020704]⟩,⟨2,0x10379e23fd93e1f418be328,0x110001000211,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x1c0918d0e5e713f4085ef7e,0x101001020011,[.raw 2 0x377dff5 8 0x13202012f020704]⟩,⟨2,0x8c801e3679dbacc91d93b8,0x101001010021,[.raw 2 0x377ddfd 19 0x132020535052f1424021e021902160414140f]⟩,⟨2,0x3de88a6b5026f333158aa6,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0xac610e631b7ff5be8f1f96,0x1000100111120,[.raw 2 0x1fdf55f 29 0x14350a34052f0f2e142d012b0a240a22061d0619021804142319012c02]⟩,⟨2,0x114bc2da330e2d4587ef774,0x100101010021,[.raw 2 0x37dddfd 38 0x13202240401af350196347d2f02932c062b012602ac230a200a1d0a193c185016461403f41b]⟩,⟨2,0x2d839401b329522025c21e,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813013102]⟩,⟨2,0x46f12cbb2ffbabbadff028,0x1010110101120,[.raw 2 0x1dd775f 19 0x535052f1424021e021902160414140f013202]⟩,⟨2,0x65d9f7adae26c7686a204,0x1001112111000,[.raw 2 0x1f5757f 8 0x134020704013102]⟩,⟨2,0x6c407e5a535b790543ca08,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013002]⟩,⟨2,0x38e8b474a00101e5fe0254,0x200101111000,[.raw 2 0x3fdd57f 8 0x12e020133020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2318.length) := [(0x831b2d7c9a7278751db79c,13,25),(0x39f6001d8eb8d47c927454,13,49),(0xb34055916fe91759d5c4de,13,50),(0x1380286e7af134b0f97a0ce,14,49),(0x1fa0ce29d1aa6babaaab7fc,15,34),(0x22b3d998e939540b8d5516a,15,46),(0xb6065a2701e69503f887ac,15,47),(0x43b1fb13f41eeeed4161b4,16,22),(0xa9bf7406e9999c5cb5006c,18,22),(0x131fb8431d703bb22c019e8,18,25),(0x1c5ef800a0feda8b4dfb178,18,36),(0x3f009770803ca5d4c84a32,18,43),(0xd0ecc97dafe9813373058e,18,45),(0x3375285c809a932c64cfb5e,18,46),(0x11aadf4eb401c8f7fc695fc,18,47),(0x14c6694757a91fa74f5e464,18,52),(0x3e09f37e7a41967d087bf5c,18,53),(0x83a6f3d2be67bca4694998,19,49),(0x2975f981621f72366200964,20,44),(0xfe2a94b360e75e50e796fa,20,46),(0x22e14eba6286f30ce2721fe,21,44),(0x24f236f6fb2bad307219d0,21,53),(0x78006b9fcd70d542d107fc,22,22),(0xd3f063feb3513e68f6880,22,42),(0x9cfb04040413e070189b84,22,49),(0x19b51b569ae3570faed0646,22,51),(0x3734452bd09d3fe520ee9a,22,53),(0x73b2d456c5c9be78f58670,23,23),(0xbf14987440c4789919f94,23,25),(0x325f9503ac21348f1de62c,24,24),(0x20362ed78e98a293406c378,24,29),(0x13c0ff44097ef97219744c,24,43),(0x5e8572208bad1833b612000,24,47),(0x17e69d5a4052b6879d157c,25,25),(0x44f1e100ebee70dc9b6654,25,48),(0xcdfa4be35218dfced9397c,25,50),(0x1d039507fa64cb129b2afea,25,51),(0x12bcfaac49f75e020b6ae14,25,52),(0x1ae8568a944b6b67d41d518,25,53),(0x10b6f9580623c19e93ad256,26,47),(0x1393314f8bb2cad167a623e,26,53),(0x3380152de6a980b282f7fee,27,47),(0xfa5ccfb79eb3301372f7f8,28,28),(0xaf1bb5b19393df39f21c24,28,34),(0x28658b24526c605ab3d3512,28,47),(0x11e2bda9d741aa1b1af9912,28,49),(0xa821f87087135bf38f12b4,28,51),(0x19991524c54021ce68fd170,29,31),(0x5b53d685779a36cf869670e,29,50),(0x96603a4e78ab6570fd5cb8,30,48),(0x14f8f73fe1addff361a95ca,31,53),(0x5d3939f1bff4f3d0d53cbc,32,32),(0x48cefce9e708e777d56f180,33,46),(0x323ccb8fdbc1546a0875f02,33,49),(0x4b7d87814f99af5a66cfe38,33,51),(0x8d19834170240d012c09bc,33,53),(0x8a33c3c5e82a34b08c7dca,34,43),(0x74b187741f2788b07ebee4,36,38),(0x1bf0352cf9431812901a44,36,39),(0xb4545b634373bfe7710400,36,41),(0x1cf476751c647784869cfe,36,42),(0xa62b4e2a30fb0d28dafa06,37,43),(0x1bbedde3757ab9a791db0,38,40),(0x6d22b6915bc1c344edba7d,38,44),(0x24b343fa906f0627d5e907,38,47),(0xf7b77a647feb0df9047e9,39,48),(0xb0d95ae8868b5e78055f3,39,52),(0x2953592461a1da62b140c4,40,41),(0x4928e0c2e7014d33ffe0dc,41,49),(0x3882147854f8ffdb2c9b4f,41,50),(0x4a4b5ad853134ffe5958a8,42,46),(0x80e59417c850fb1054370,43,43),(0x59477d50f51526435df088,43,49),(0xad87f35783b8d9664b1f11,43,53),(0x20922c1f6f1f85a984856f7,45,46),(0x138c66bb14954d555e6032b,45,50),(0x1954701e3159e50043c3348,47,50)]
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
theorem conclusion : AffineWireTree.Solves t2318 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2318

namespace W113Vega13.C04.N2319
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2319
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2319.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x7d3c4,0x101001020011,[.raw 2 0x377dff5 8 0x13202012f020704]⟩,⟨2,72071,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x2d759,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,28523,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,76522,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,45709,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,62230,0x110012000111,[.raw 2 0x35f7fd5 8 0x131020704013402]⟩,⟨2,15781,0x100101211000,[.raw 2 0x37ddd7f 17 0x12e0205330a22021d0218021604150f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2319.length) := [(18829,0,0),(37242,0,1),(37154,0,2),(37552,0,3),(37548,0,4),(37419,0,5),(37791,0,6),(37605,0,7),(37365,0,8),(37348,0,9),(0xd68ad,0,10),(37584,0,11),(37933,0,12),(19351,1,1),(38795,1,2),(37059,1,3),(37264,1,4),(37082,1,5),(37005,1,6),(37014,1,7),(36965,1,8),(36991,1,9),(37118,1,10),(37206,1,11),(37260,1,12),(19401,2,2),(37045,2,3),(37162,2,4),(37073,2,5),(37127,2,6),(37065,2,7),(36967,2,8),(37020,2,9),(36963,2,10),(37186,2,11),(37270,2,12),(18792,3,3),(37562,3,4),(37590,3,5),(37577,3,6),(37577,3,7),(37587,3,8),(37581,3,9),(37586,3,10),(37567,3,11),(37567,3,12),(0x1bfd9b,3,18),(0x78d80,3,37),(0x248428,3,46),(18751,4,4),(37498,4,5),(37729,4,6),(37569,4,7),(37483,4,8),(37459,4,9),(37156,4,10),(37506,4,11),(37751,4,12),(0x9c968,4,51),(18831,5,5),(37441,5,6),(37537,5,7),(37737,5,8),(37706,5,9),(37849,5,10),(37486,5,11),(37277,5,12),(18821,6,6),(37614,6,7),(37294,6,8),(37284,6,9),(37205,6,10),(37653,6,11),(38050,6,12),(18820,7,7),(37552,7,8),(37523,7,9),(37564,7,10),(37575,7,11),(37624,7,12),(0x317e7f,7,44),(0x55b0f,7,51),(18930,8,8),(37860,8,9),(38314,8,10),(37513,8,11),(36987,8,12),(18914,9,9),(38287,9,10),(37518,9,11),(36977,9,12),(0x3f1fd,9,48),(19388,10,10),(37274,10,11),(36159,10,12),(0xa7d8d,10,22),(0x35d525,10,49),(0xa88ba,10,51),(0x20b915,10,53),(18750,11,11),(37664,11,12),(0xb93d7,11,48),(19372,12,12),(43026,12,43),(0xf3da3,12,46),(0x1b4782,12,49),(68792,13,22),(0x7034e,13,36),(0x31e45,13,48),(91446,13,49),(0x11da3c,16,49),(0x6597b,18,25),(0x123480,18,36),(30792,18,43),(77157,18,46),(0x3110b,18,47),(21637,20,23),(0x35da3,20,48),(79530,22,48),(0x2f131,23,36),(24741,23,43),(0x54ee0,23,47),(0x273f9,23,52),(0x124db3,24,35),(0x1f9d67,24,36),(0x232857,24,47),(64944,24,48),(2437,25,39),(2530,25,43),(11891,25,52),(0x65dc0,26,44),(22313,27,48),(0xfb65b,28,36),(0x2d4ce,28,48),(0x23005,29,44),(0x6fc85,29,46),(0x25cae,29,49),(25197,31,44),(32550,31,48),(0x396b8,33,44),(0x81db3,34,35),(0x157a6b,34,36),(0x18cf4,34,44),(0x24e774,34,46),(0xe990c,34,49),(38514,35,36),(0xbaf50,35,51),(28056,36,38),(0xed53e,36,44),(0x82746,36,46),(0x2c8528,36,51),(384,39,48),(19923,39,49),(2149,39,53),(0x192e1b,40,44),(3630,43,43),(0x1a56e,43,44),(43810,43,50),(4516,43,52),(0x1643cf,44,47),(0x11694d,44,53),(0x88ce2,46,46),(0x16d5d1,46,47),(0x266fe9,46,49),(0xcb88e,46,51),(0x36a314,47,49),(0x1aa581,49,50),(0x15afc1,49,51),(0xc2470,50,52),(0x98246,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1ec23,![2,4,-3,0,0,1,-3,-4,1,1,-1,1,1]),(1453,![23,-36,-12,0,29,2,-21,-1,-15,-15,40,25,20]),(9,![14,2,4,0,8,-9,14,2,-19,-19,-40,6,38])]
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
theorem conclusion : AffineWireTree.Solves t2319 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2319

namespace W113Vega13.C04.N2321
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2321
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2321.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1e36d7ef28cb29619e314,0x1011012000011,[.raw 2 0x1d77ff5 27 0x1340219322331552e192d012b012a02260a200a1f0a1a0e186e17]⟩,⟨2,0x13451169f3c8e0d6690b8,0x111012000011,[.raw 2 0x3577ff5 15 0x12c021934192e192d012b0126190b]⟩,⟨2,0x12a5351f44177bbb74a6b4,0x101001010021,[.raw 2 0x377ddfd 27 0x132021934052f192e012b3224021f02190a160c1402100a0f3c17]⟩,⟨2,0xa227516bd52a07d3adb2c,0x101001020011,[.raw 2 0x377dff5 8 0x13202012f020704]⟩,⟨2,0xcb419b4be4ff7e29d767e,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x143425ffde90c2ce3f502,0x1110012000111,[.raw 2 0x15f7fd5 10 0x131020c020706013302]⟩,⟨2,0x70eb671128ec468c368dc,0x110012000111,[.raw 2 0x35f7fd5 10 0x1310207040133020c04]⟩,⟨2,0x4760dfb3d318edddfba48,0x100102111100,[.raw 2 0x37df55f 27 0x19322331552e192d012b012a02260a200a1f0a1a0e186e17013402]⟩,⟨2,0x1f96d74b2eb4e288d0a8,0x1010110101120,[.raw 2 0x1dd775f 27 0x1934052f192e012b3224021f02190a160c1402100a0f3c17013202]⟩,⟨2,0x304e6296e38f2a191c218,0x1110010200111,[.raw 2 0x15f7fd5 12 0x1310222020c020708013302]⟩,⟨2,0x66082e936251516831888,0x1000100111120,[.raw 2 0x1fdf55f 29 0x2d342d320f30232f322e142d022b1e241e220e180c100a0c3c19012c02]⟩,⟨2,0x1cf5c91097e52ce90297a,0x1001112111000,[.raw 2 0x1f5757f 21 0x1934322e012b01260a1814170a140a0d4b11013102]⟩,⟨2,0x51e6563ad2c146aef6bce,0x110002000111,[.raw 2 0x35fffd5 21 0x131021934322e012b01260a1814170a140a0d4b11]⟩,⟨2,0x610a4f9baf9a42bf72946,0x110001000211,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x2c60d3f6498bb4a30120,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5341e3101290a220c180a161e0d012e02]⟩,⟨2,0x8700d41353ac514e9b578,0x1011010200110,[.raw 2 0x1d77fd7 15 0x1934012b012632221909012e020004]⟩,⟨2,0x285436e0b98e67f406292,0x1102111000,[.raw 2 0x3f5f57f 10 0x133020131020c020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2321.length) := [(0x57616a99039dc5553f606,3,39),(0x3bfc6070424b378c8d6a8,11,43),(0x18d30a60a6cfb4250d874c,12,13),(0xe23f958ae49d99a99bc,12,16),(0x5a4e58e5a4aa79e17c768,12,18),(0x1afc79af41ec7f3db9ffc,13,18),(0x2d9a241d598fc2eaafe5e8,13,50),(0x6daf77594b208d8404b6c,14,52),(0x9fbd643fea400566bb818,15,15),(0x28490eca53a8e3e4131bfe,15,45),(0x11688d8d896d94a28a80fa,15,46),(0x18db11499931946ff8911c,15,49),(0x42ac7c2855eeef92ae218,16,16),(0x71c578c0de257abf54c50,16,18),(0x19d840a976fa1b1c9bcfec,16,45),(0x11cc776dceb42c9c5ab7ac,17,49),(0x428e5520db27a8157aa9c,18,35),(0x2801d24a551d7c3a21862,18,43),(0x33f99a102e9c3bff643330,18,45),(0x6f87222da8bee2b59ebcea,18,46),(0x41dc5ac24e04e7c452864c,18,52),(0x2943506dada555e0f7ef0,23,29),(0x499389f1d9486eca871258,23,34),(0x1eacf256a1e177f3e2c68a,23,48),(0xb0775536632dd68a6022,24,43),(0x2666008a0362516c6a8ed6,24,51),(0xdfbee2be2a400c5174fba,24,52),(0x859a889235aaaf8b00f2c,25,29),(0x23e07b6d4f9ee82beeb80,26,29),(0x53d850544a18e550c32bc,26,34),(0xe088a6b0a98a7661c86dc,26,48),(0x33d695542774324c243f84,27,36),(0x3b3b91631056fe2a8f73c,27,52),(0x23636a6b81e73e3602320,29,31),(0x354d0e99f03dbc81ff9e2,29,40),(0x2aa525cedaaeff279e60,29,43),(0x118491cf7fe44d0d341b8c,29,44),(0xd84ea915165a305f5a7d6,29,46),(0x88bab4f516eb2c4736c0a,29,51),(0x1dc7a216d8db06df55cee4,30,34),(0xe7a56ee51aac15b7fd492,30,49),(0xefed4cc5f37448b7d1bfc,31,34),(0x24aff267a4b1971d564bc,31,36),(0x144ec8c8952fe874bda022,31,48),(0x6efb1e3ac1584e9dc4f18,32,49),(0x278e4b5461ad98f3e8544,33,34),(0x230ada2293576e3eb0b050,33,49),(0x347422de610bda57b421a,34,38),(0x4789919dbaf03e12354c,34,39),(0x48df78da7df03c5fd1bac,34,42),(0x5f602ef8c986b2ab4e1e8,34,43),(0x30bc10bbdd3640e4b8dca,36,38),(0x226d2032a8070f91247e8,36,39),(0x1f3fede4f988847fb2bc1,38,46),(0x304d418bed437d548712,38,49),(0x183944a335a2227f404ae,38,52),(0x4c68ef9c6a751fd30eb3,39,43),(0x67adf5a9439982366924,39,48),(0x3157998d6c407e3c7942a,39,52),(0x1879205ce5d8c353be058,40,44),(0x36f46946763646d54ef63,41,48),(0x8ab4ea4e00b3558e2520,41,49),(0x8419f8366c00cf166c60,41,50),(0x188c2b964bf5aba1711e8,42,46),(0xb661d806ac948522a49e,42,49),(0x305f13a8930b4aba8290d,42,52),(0xb94aaee219da111e59a,43,43),(0xa781562677b380dfc900,43,48),(0x205f4a84b354bf150dac2,43,49),(0x1719a9a36ea490baa6262,43,50),(0x21b841fa36f660bf0b8980,44,47),(0x60f10496330ef7a90ab6f1,45,50),(0x67240984cefdd24c8eaa3,46,47),(0x1551eb75eb245f16b37c,47,50),(0x29444dcb78500baf598d6e,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2321 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2321

namespace W113Vega13.C04.N2323
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2323
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2323.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,35830,0x1200100111100,[.raw 2 0x1fdf55f 8 0x134020c04012c02]⟩,⟨2,0x68736,0x101001020011,[.raw 2 0x377dff5 8 0x13202012f020704]⟩,⟨2,0x1f50f,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x316fc,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13502013302]⟩,⟨2,44953,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020134020c04]⟩,⟨2,87527,0x110012000111,[.raw 2 0x35f7fd5 10 0x1310207040133020c04]⟩,⟨2,12362,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13302013502]⟩,⟨2,59372,0x1102111000,[.raw 2 0x3f5f57f 10 0x133020131020c020706]⟩,⟨2,1364,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2323.length) := [(7074,0,0),(14542,0,1),(14245,0,2),(14327,0,3),(14220,0,4),(14048,0,5),(14161,0,6),(13903,0,7),(14160,0,8),(14174,0,9),(13902,0,10),(14151,0,11),(14233,0,12),(0x3622b7,0,36),(0x12d546,0,47),(7626,1,1),(14178,1,2),(13888,1,3),(13634,1,4),(14315,1,5),(13867,1,6),(13722,1,7),(14402,1,8),(14410,1,9),(13872,1,10),(14527,1,11),(14482,1,12),(7276,2,2),(13539,2,3),(13758,2,4),(14420,2,5),(14210,2,6),(14881,2,7),(14313,2,8),(14285,2,9),(14490,2,10),(14200,2,11),(14320,2,12),(7267,3,3),(14444,3,4),(14247,3,5),(14306,3,6),(14172,3,7),(14358,3,8),(14338,3,9),(14070,3,10),(14320,3,11),(14389,3,12),(7214,4,4),(14238,4,5),(14471,4,6),(14242,4,7),(14334,4,8),(14325,4,9),(14230,4,10),(14265,4,11),(14320,4,12),(7024,5,5),(14269,5,6),(14108,5,7),(14112,5,8),(14126,5,9),(14086,5,10),(14080,5,11),(14080,5,12),(7065,6,6),(14433,6,7),(14072,6,8),(14096,6,9),(14456,6,10),(14121,6,11),(14053,6,12),(7077,7,7),(13969,7,8),(13977,7,9),(14696,7,10),(14010,7,11),(13828,7,12),(7040,8,8),(14055,8,9),(14166,8,10),(14176,8,11),(14055,8,12),(7049,9,9),(14156,9,10),(14160,9,11),(14052,9,12),(7054,10,10),(13887,10,11),(14211,10,12),(0x467777,10,49),(7057,11,11),(14215,11,12),(6995,12,12),(0x1985f,12,25),(0x141637,12,45),(0x1ebc35,12,49),(0x3925e6,12,50),(0xa987f,12,53),(0x1ec52,13,34),(0x301e6,13,36),(0x2dbf5,13,49),(0xffe0e,14,36),(0x672c0,15,36),(0xca2e1,16,49),(0x31e62,18,25),(0x76d98,18,35),(0xc96cf,18,36),(28567,18,43),(0x210bf,18,46),(0x737b5,18,47),(92869,18,51),(0x26f60,18,53),(51662,20,49),(0x4888e,22,24),(41933,22,29),(21787,22,48),(0x6bd51,22,50),(0x65cc6,22,53),(89283,23,29),(15723,23,43),(11708,23,48),(52270,23,53),(0x24a87,24,35),(0x14fa34,24,36),(8408,24,43),(0x1c44b4,24,44),(0x1529ad,24,47),(0x1bd03,25,34),(0x2b571,25,44),(96662,25,53),(0x46fa8,28,51),(0x4f1ac,29,36),(0x2baf0,29,44),(0x50a23,29,46),(0x5431a,29,49),(0x8ced3,34,35),(0x711666,34,36),(27804,34,43),(0x4abe6d,34,44),(0x170e95,34,49),(0x6858d,34,50),(0x1d49da,35,37),(0x152cf5,35,48),(0x1317b2,36,37),(0x691dae,36,44),(0x1ee183,36,53),(0x11de97,37,48),(0x1781eb,37,51),(94,42,43),(3384,43,43),(13735,43,44),(53846,43,49),(23464,43,50),(0x3c6ff8,44,48),(0x308786,44,49),(0x26bc13,44,50),(0x5e9c6,44,51),(0x57880,45,47),(0x102f61,45,53),(0x11e498,46,49),(0xca444,46,52),(0xc82cc,46,53),(0x3b264,48,48),(0x29e32,48,51),(0x6cc02,49,53),(0x2baed,50,50),(88729,51,52),(0x40072,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1728,![12,40,-19,12,-1,-3,-16,-31,4,4,-24,10,7]),(1008,![22,-12,-20,18,21,15,-25,-8,-10,-10,40,19,-19]),(332,![9,0,-31,-2,10,6,-10,40,6,6,-14,-3,15]),(2618,![20,15,-23,-10,-12,-38,40,11,3,3,15,21,-24])]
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
theorem conclusion : AffineWireTree.Solves t2323 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2323

namespace W113Vega13.C04.N2324
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2324
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2324.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5f9e3,0x101001020011,[.raw 2 0x377dff5 8 0x13202012f020704]⟩,⟨2,15446,0x100100111200,[.raw 2 0x37df57f 14 0x13402013501310130020c02070a]⟩,⟨2,36631,0x1002100111100,[.raw 2 0x1fdf55f 12 0x13501340130020c08012c02]⟩,⟨2,8805,0x1110012000111,[.raw 2 0x15f7fd5 10 0x131020c020706013302]⟩,⟨2,52168,0x1110012001111,[.raw 2 0x15f7f55 12 0x131020c0207020308013502]⟩,⟨2,19960,0x1110210001111,[.raw 2 0x15f7f55 10 0x1300224020b06013502]⟩,⟨2,15530,0x1112010001111,[.raw 2 0x15f7f55 8 0x130020b04013502]⟩,⟨2,0x1b76c,0x112011000011,[.raw 2 0x35f5ff5 12 0x12c02013501340130020c08]⟩,⟨2,0x19352,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,54116,0x110012000111,[.raw 2 0x35f7fd5 10 0x1310207040133020c04]⟩,⟨2,1510,0x110012001111,[.raw 2 0x35f7f55 12 0x13102070203060135020c04]⟩,⟨2,0x18b46,0x110210001111,[.raw 2 0x35f7f55 14 0x1340130012c0224080135020c04]⟩,⟨2,87251,0x1102111000,[.raw 2 0x3f5f57f 10 0x133020131020c020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2324.length) := [(8970,0,0),(17732,0,1),(17840,0,2),(18564,0,3),(18133,0,4),(18066,0,5),(18160,0,6),(17986,0,7),(18239,0,8),(18193,0,9),(18145,0,10),(18176,0,11),(17962,0,12),(9494,1,1),(18999,1,2),(17817,1,3),(17791,1,4),(17788,1,5),(17790,1,6),(17706,1,7),(17776,1,8),(17821,1,9),(17784,1,10),(17867,1,11),(17786,1,12),(9521,2,2),(17671,2,3),(17815,2,4),(17788,2,5),(17748,2,6),(17711,2,7),(17755,2,8),(17774,2,9),(17743,2,10),(17813,2,11),(17838,2,12),(8410,3,3),(18087,3,4),(18364,3,5),(18038,3,6),(18413,3,7),(17953,3,8),(17905,3,9),(18188,3,10),(17996,3,11),(18622,3,12),(0x16c9b2,3,37),(0x17857f,3,52),(9041,4,4),(18133,4,5),(18107,4,6),(18195,4,7),(18164,4,8),(18098,4,9),(18154,4,10),(18109,4,11),(18155,4,12),(0x23a8b0,4,44),(9063,5,5),(18141,5,6),(18134,5,7),(18182,5,8),(18181,5,9),(18093,5,10),(18086,5,11),(18052,5,12),(9082,6,6),(18192,6,7),(18110,6,8),(18133,6,9),(18155,6,10),(18118,6,11),(18184,6,12),(9010,7,7),(18206,7,8),(18219,7,9),(18108,7,10),(18141,7,11),(18014,7,12),(0x2ba669,7,36),(334,7,39),(0x1f9384,7,48),(9056,8,8),(18070,8,9),(18095,8,10),(18057,8,11),(18215,8,12),(9044,9,9),(18128,9,10),(18085,9,11),(18217,9,12),(9078,10,10),(18150,10,11),(18081,10,12),(0x118b9a,10,45),(9064,11,11),(18126,11,12),(8960,12,12),(0xb04d0,12,25),(0x1b6121,12,46),(0x3bf85,12,50),(0x27ace,13,36),(0x93efc,13,49),(0xb4900,14,36),(93305,14,49),(0x65c96,16,49),(0x30a77,18,25),(23520,18,43),(0x788a0,18,46),(0x6552d,18,47),(0x52542,19,48),(0x1c1fa,19,49),(6880,23,43),(55623,23,47),(0x1f260,23,48),(61060,24,35),(0x4e411,24,36),(9303,24,43),(0x5cdd7,24,47),(0x4e208,24,48),(0x6031e,25,34),(1388,25,39),(59053,27,36),(0x3bd70,27,48),(0x1b43e,28,48),(0x76805,29,46),(0x523cc,29,49),(7133,30,48),(17221,34,35),(0x30efea,34,36),(0x3b51f8,34,44),(45174,34,45),(0x18ba7,34,49),(0x1ab3b9,34,50),(0x176351,34,53),(0x45f71,35,37),(0x2c129c,35,44),(0x22b7e3,35,48),(0x5030a,35,49),(0x486a81,35,52),(0x846a2,36,36),(0xbde198,36,44),(0x2c1c3f,36,45),(0x10f87d,36,50),(0x6553d4,36,52),(33035,37,46),(0x69a39,37,47),(80785,39,49),(24916,39,53),(0x27bc8,40,44),(2450,43,43),(2093,43,49),(6461,43,50),(11827,43,53),(0x3872bb,44,48),(0x500f7,44,49),(0x1865d8,44,50),(0x95e9e,44,51),(0x1a21b4,44,53),(0x145bcd,45,47),(0x2b37d,48,50),(0x55e76,48,52),(0x2e7bd,49,49),(0x8731e,49,50),(0x9ba0b,50,50),(0x15a3dd,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2046e,![1,4,-1,0,-1,0,-1,-3,1,1,-4,0,2]),(7022,![2,-2,-2,1,2,-2,2,-1,0,0,1,1,4]),(1422,![12,1,-3,-40,-3,6,-2,10,-6,-6,3,-2,15])]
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
theorem conclusion : AffineWireTree.Solves t2324 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2324

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve2324 : AffineWireTree.Solves t2324 goal := N2324.conclusion
theorem solve2323 : AffineWireTree.Solves t2323 goal := N2323.conclusion
theorem solve2322 : AffineWireTree.Solves t2322 goal := AffineWireTree.combine t2322 l2322 goal solve2323 solve2324
theorem solve2321 : AffineWireTree.Solves t2321 goal := N2321.conclusion
theorem solve2320 : AffineWireTree.Solves t2320 goal := AffineWireTree.combine t2320 l2320 goal solve2321 solve2322
theorem solve2319 : AffineWireTree.Solves t2319 goal := N2319.conclusion
theorem solve2318 : AffineWireTree.Solves t2318 goal := N2318.conclusion
theorem solve2317 : AffineWireTree.Solves t2317 goal := AffineWireTree.combine t2317 l2317 goal solve2318 solve2319
theorem solve2316 : AffineWireTree.Solves t2316 goal := N2316.conclusion
theorem solve2315 : AffineWireTree.Solves t2315 goal := N2315.conclusion
theorem solve2314 : AffineWireTree.Solves t2314 goal := AffineWireTree.combine t2314 l2314 goal solve2315 solve2316
theorem solve2313 : AffineWireTree.Solves t2313 goal := AffineWireTree.combine t2313 l2313 goal solve2314 solve2317
theorem solve2312 : AffineWireTree.Solves t2312 goal := AffineWireTree.combine t2312 l2312 goal solve2313 solve2320
theorem solve2311 : AffineWireTree.Solves t2311 goal := N2311.conclusion
theorem solve2310 : AffineWireTree.Solves t2310 goal := N2310.conclusion
theorem solve2309 : AffineWireTree.Solves t2309 goal := AffineWireTree.combine t2309 l2309 goal solve2310 solve2311
theorem solve2308 : AffineWireTree.Solves t2308 goal := N2308.conclusion
theorem solve2307 : AffineWireTree.Solves t2307 goal := N2307.conclusion
theorem solve2306 : AffineWireTree.Solves t2306 goal := AffineWireTree.combine t2306 l2306 goal solve2307 solve2308
theorem solve2305 : AffineWireTree.Solves t2305 goal := AffineWireTree.combine t2305 l2305 goal solve2306 solve2309
theorem solve2304 : AffineWireTree.Solves t2304 goal := N2304.conclusion
theorem solve2303 : AffineWireTree.Solves t2303 goal := AffineWireTree.combine t2303 l2303 goal solve2304 solve2305
theorem solve2302 : AffineWireTree.Solves t2302 goal := N2302.conclusion
theorem solve2301 : AffineWireTree.Solves t2301 goal := N2301.conclusion
theorem solve2300 : AffineWireTree.Solves t2300 goal := AffineWireTree.combine t2300 l2300 goal solve2301 solve2302
theorem solve2299 : AffineWireTree.Solves t2299 goal := AffineWireTree.combine t2299 l2299 goal solve2300 solve2303
theorem solve2298 : AffineWireTree.Solves t2298 goal := N2298.conclusion
theorem solve2297 : AffineWireTree.Solves t2297 goal := N2297.conclusion
theorem solve2296 : AffineWireTree.Solves t2296 goal := AffineWireTree.combine t2296 l2296 goal solve2297 solve2298
theorem solve2295 : AffineWireTree.Solves t2295 goal := N2295.conclusion
theorem solve2294 : AffineWireTree.Solves t2294 goal := AffineWireTree.combine t2294 l2294 goal solve2295 solve2296
theorem solve2293 : AffineWireTree.Solves t2293 goal := N2293.conclusion
theorem solve2292 : AffineWireTree.Solves t2292 goal := N2292.conclusion
theorem solve2291 : AffineWireTree.Solves t2291 goal := AffineWireTree.combine t2291 l2291 goal solve2292 solve2293
theorem solve2290 : AffineWireTree.Solves t2290 goal := AffineWireTree.combine t2290 l2290 goal solve2291 solve2294
theorem solve2289 : AffineWireTree.Solves t2289 goal := N2289.conclusion
theorem solve2288 : AffineWireTree.Solves t2288 goal := N2288.conclusion
theorem solve2287 : AffineWireTree.Solves t2287 goal := AffineWireTree.combine t2287 l2287 goal solve2288 solve2289
theorem solve2286 : AffineWireTree.Solves t2286 goal := AffineWireTree.combine t2286 l2286 goal solve2287 solve2290
theorem solve2285 : AffineWireTree.Solves t2285 goal := AffineWireTree.combine t2285 l2285 goal solve2286 solve2299
theorem solve2284 : AffineWireTree.Solves t2284 goal := AffineWireTree.combine t2284 l2284 goal solve2285 solve2312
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
    have v1793 : Valid t1793 x := by
      refine push_valid 38 t1792 ⟨l1792, false⟩ x v1792 ?_
      change 0 ≤ evalLinear l1792 x
      rw [e1792]
      exact hpos 4413 (by decide)
    have e1793 : evalLinear l1793 x = signedMass w 5767 := eval_mask w 5767 l1793 (by decide +kernel)
    have v2281 : Valid t2281 x := by
      refine push_valid 38 t1793 ⟨negLinear l1793, true⟩ x v1793 ?_
      change 0 < evalLinear (negLinear l1793) x
      rw [evalLinear_neg, e1793]
      exact neg_pos.mpr (hneg 5767 (by decide))
    have e2281 : evalLinear l2281 x = signedMass w 5436 := eval_mask w 5436 l2281 (by decide +kernel)
    have v2282 : Valid t2282 x := by
      refine push_valid 38 t2281 ⟨l2281, false⟩ x v2281 ?_
      change 0 ≤ evalLinear l2281 x
      rw [e2281]
      exact hpos 5436 (by decide)
    have e2282 : evalLinear l2282 x = signedMass w 5775 := eval_mask w 5775 l2282 (by decide +kernel)
    have v2283 : Valid t2283 x := by
      refine push_valid 38 t2282 ⟨l2282, false⟩ x v2282 ?_
      change 0 ≤ evalLinear l2282 x
      rw [e2282]
      exact hpos 5775 (by decide)
    have e2283 : evalLinear l2283 x = signedMass w 3143 := eval_mask w 3143 l2283 (by decide +kernel)
    have v2284 : Valid t2284 x := by
      refine push_valid 38 t2283 ⟨l2283, false⟩ x v2283 ?_
      change 0 ≤ evalLinear l2283 x
      rw [e2283]
      exact hpos 3143 (by decide)
    exact solve2284 x (fun j => hw.nonneg _) (weights_mass w hw) v2284
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
