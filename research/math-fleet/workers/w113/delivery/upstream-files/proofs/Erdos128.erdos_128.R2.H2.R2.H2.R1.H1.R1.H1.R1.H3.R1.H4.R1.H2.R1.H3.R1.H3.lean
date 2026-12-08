import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
def t0 := roots 8 true
def l0 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t565 := AffineClosure.negative t1 l1
def l565 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t643 := AffineClosure.negative t565 l565
def l643 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t911 := AffineClosure.negative t643 l643
def l911 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1161 := AffineClosure.negative t911 l911
def l1161 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t1162 := AffineClosure.positive t1161 l1161
def l1162 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t1163 := AffineClosure.positive t1162 l1162
def t1164 := AffineClosure.negative t1162 l1162
def t1165 := AffineClosure.negative t1161 l1161
def l1165 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1166 := AffineClosure.positive t1165 l1165
def l1166 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1167 := AffineClosure.positive t1166 l1166
def l1167 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t1168 := AffineClosure.positive t1167 l1167
def l1168 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1169 := AffineClosure.positive t1168 l1168
def l1169 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t1170 := AffineClosure.positive t1169 l1169
def l1170 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t1171 := AffineClosure.positive t1170 l1170
def t1172 := AffineClosure.negative t1170 l1170
def t1173 := AffineClosure.negative t1169 l1169
def l1173 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t1174 := AffineClosure.positive t1173 l1173
def t1175 := AffineClosure.negative t1173 l1173
def t1176 := AffineClosure.negative t1168 l1168
def t1177 := AffineClosure.negative t1167 l1167
def l1177 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t1178 := AffineClosure.positive t1177 l1177
def t1179 := AffineClosure.negative t1177 l1177
def l1179 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t1180 := AffineClosure.positive t1179 l1179
def t1181 := AffineClosure.negative t1179 l1179
def t1182 := AffineClosure.negative t1166 l1166
def l1182 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t1183 := AffineClosure.positive t1182 l1182
def l1183 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t1184 := AffineClosure.positive t1183 l1183
def l1184 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t1185 := AffineClosure.positive t1184 l1184
def t1186 := AffineClosure.negative t1184 l1184
def t1187 := AffineClosure.negative t1183 l1183
def t1188 := AffineClosure.negative t1182 l1182
def l1188 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t1189 := AffineClosure.positive t1188 l1188
def t1190 := AffineClosure.negative t1188 l1188
def l1190 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t1191 := AffineClosure.positive t1190 l1190
def l1191 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t1192 := AffineClosure.positive t1191 l1191
def l1192 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,1,-1,1,1]
def t1193 := AffineClosure.positive t1192 l1192
def l1193 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t1194 := AffineClosure.positive t1193 l1193
def t1195 := AffineClosure.negative t1193 l1193
def t1196 := AffineClosure.negative t1192 l1192
def t1197 := AffineClosure.negative t1191 l1191
def t1198 := AffineClosure.negative t1190 l1190
def l1198 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t1199 := AffineClosure.positive t1198 l1198
def t1200 := AffineClosure.negative t1198 l1198
def t1201 := AffineClosure.negative t1165 l1165
def l1201 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t1202 := AffineClosure.positive t1201 l1201
def l1202 : Linear 13 := ![1,-1,-1,1,-1,-1,1,1,1,-1,1,1,-1]
def t1203 := AffineClosure.positive t1202 l1202
def l1203 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t1204 := AffineClosure.positive t1203 l1203
def l1204 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1205 := AffineClosure.positive t1204 l1204
def t1206 := AffineClosure.negative t1204 l1204
def t1207 := AffineClosure.negative t1203 l1203
def l1207 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t1208 := AffineClosure.positive t1207 l1207
def t1209 := AffineClosure.negative t1207 l1207
def t1210 := AffineClosure.negative t1202 l1202
def t1211 := AffineClosure.negative t1201 l1201
end W113Vega13.C08

namespace W113Vega13.C08.N1163
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1163.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x37195,0x121011000011,[.raw 2 0x3775ff5 21 0x130020531052d0a2c0420021d021802100a030a11]⟩,⟨2,70739,0x1001010210001,[.raw 2 0x1f77dfd 12 0x131020704012f0206020106]⟩,⟨2,79641,0x1021011010011,[.raw 2 0x1f75df5 23 0x530052d0a2c0220021d02190218020d0a030a13012f02]⟩,⟨2,97758,0x1201011010011,[.raw 2 0x1f75df5 6 0x13202012f02]⟩,⟨2,0x435a4,0x2110010000111,[.raw 2 0x35f7fd5 10 0x132012f012c06012d02]⟩,⟨2,52292,0x1021011010001,[.raw 2 0x1f75dfd 17 0x1930192d192c012b0126190b012f020104]⟩,⟨2,0x1bf13,0x1000100111102,[.raw 2 0x1fdf55f 33 0x1af3101fa2f01fa2d01fa2c0b2b012a03c224501f641a0a125a1103db17013002]⟩,⟨2,42354,0x1001010210011,[.raw 2 0x1f77df5 25 0x19311930012b021d021a0c190a180c1028013713012f020604]⟩,⟨2,16114,0x1101001210001,[.raw 2 0x177ddfd 10 0x132012f012e06012702]⟩,⟨2,25090,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020132012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1163.length) := [(9432,0,0),(19152,0,1),(19569,0,2),(19121,0,3),(19396,0,4),(19029,0,5),(19372,0,6),(18666,0,7),(18873,0,8),(18831,0,9),(19083,0,10),(19441,0,11),(19683,0,12),(9550,1,1),(19110,1,2),(19099,1,3),(19162,1,4),(19117,1,5),(19097,1,6),(19115,1,7),(19118,1,8),(19149,1,9),(19103,1,10),(19097,1,11),(19114,1,12),(0x1cbc46,1,14),(0x98131,1,16),(0xff757,1,24),(0x11fe3b,1,30),(0x10fd39,1,31),(0x44165a,1,36),(0x81cb2,1,37),(0x45f21f,1,45),(0x9972b,1,50),(9046,2,2),(19142,2,3),(18326,2,4),(19388,2,5),(18813,2,6),(20331,2,7),(19859,2,8),(19792,2,9),(19085,2,10),(18051,2,11),(17997,2,12),(9566,3,3),(19132,3,4),(19120,3,5),(19106,3,6),(19100,3,7),(19132,3,8),(19105,3,9),(19134,3,10),(19121,3,11),(19126,3,12),(16013,3,14),(95332,3,16),(0x52685,3,18),(0x15fe47,3,25),(0x247d9,3,26),(0x385f3,3,31),(0x3e1fe2,3,34),(0x3c516,3,35),(27696,3,40),(0x26889,3,43),(0xb46ff,3,44),(0x2abc24,3,50),(9186,4,4),(19494,4,5),(18838,4,6),(20050,4,7),(19683,4,8),(19506,4,9),(19085,4,10),(18349,4,11),(18263,4,12),(9124,5,5),(19501,5,6),(19162,5,7),(18898,5,8),(19744,5,9),(19109,5,10),(19537,5,11),(19632,5,12),(9244,6,6),(19306,6,7),(19141,6,8),(19039,6,9),(19209,6,10),(19269,6,11),(18543,6,12),(8708,7,7),(18180,7,8),(17854,7,9),(19276,7,10),(20410,7,11),(20225,7,12),(9218,8,8),(18616,8,9),(19309,8,10),(20303,8,11),(19745,8,12),(8879,9,9),(19273,9,10),(19711,9,11),(19494,9,12),(9499,10,10),(18780,10,11),(19205,10,12),(8424,11,11),(18251,11,12),(0xdfab7,11,36),(0x95947,11,44),(8855,12,12),(96818,12,43),(14715,13,29),(0x4abe9,13,31),(0x5ccbb,13,44),(0x733e1,13,49),(0x39514,16,36),(2469,16,43),(0x10e003,16,44),(0x327f3,16,47),(0x47c77,17,36),(28319,17,45),(1818,20,43),(0x1b489,24,24),(0x35fc6,24,25),(0x2cb3a,24,31),(55561,24,36),(16899,24,43),(0x11f125,24,44),(0x105bc9,24,45),(0x417cc,24,48),(0x65457,24,49),(0x2e357,25,29),(0x54b7e,25,44),(82459,25,45),(0xd6e21,25,49),(75911,26,44),(0x6d970,29,35),(32159,29,43),(10024,29,44),(0x587f7,29,48),(0x87113,29,50),(0x67567,30,49),(0xdfc24,31,45),(0x1b657,32,36),(0x31339,32,49),(0x39559,34,44),(0xd9009,35,47),(0x20c7d,36,43),(0x2e2549,36,47),(0xfe9ee,36,49),(35753,40,44),(0x225ab,43,44),(61185,43,45),(0x1efc7,43,47),(23078,43,48),(13632,43,49),(0x2a7ca8,44,48),(0x44023,44,49),(0x1eb91,45,45),(0x108897,45,49),(0x567f2,47,47),(0x322ef7,49,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(992,![14,0,-32,0,-23,11,-6,34,23,14,-1,-40,-35]),(18290,![2,0,-2,0,-1,0,-3,2,1,0,-2,4,1]),(851,![2,0,-2,0,9,-40,19,17,-2,37,0,2,9]),(56644,![1,0,-2,0,-2,-1,-2,4,1,4,-1,0,-1]),(695,![8,0,-18,0,-20,-6,-21,38,11,40,-6,5,-14]),(1560,![10,0,-3,0,1,2,-22,-9,-19,-10,15,40,-20])]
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
theorem conclusion : AffineWireTree.Solves t1163 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1163

namespace W113Vega13.C08.N1164
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1164
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1164.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x26f6dcbdd9ca48,0x1020100111100,[.raw 2 0x1fdf55f 23 0x5320531052d052c0221022002180210020d0a13013002]⟩,⟨2,0x18296b1c2ceadbc,0x112011000011,[.raw 2 0x35f5ff5 21 0x1300205320531052c021d041804110a030a010f11]⟩,⟨2,0x402154989eca7c0,0x1002100111100,[.raw 2 0x1fdf55f 21 0x5320531052c021d041804110a030a010f11013002]⟩,⟨2,0x4cbe6cb6356782,0x10110201100,[.raw 2 0x3dd7f5f 12 0x132020704012e020b020106]⟩,⟨2,0x16a6dcbffeec85a,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x29403b1deb03a,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,0x5744cae92fbf0e,0x110110201110,[.raw 2 0x35d7f57 23 0x1930192f012b0c1e021d021a0a180c1028013713012e02]⟩,⟨2,0x15d88f1677931f4,0x120100111100,[.raw 2 0x37df55f 27 0x322f012b0c20021d021a0a1802100a0d280137130130012d012c06]⟩,⟨2,0x29a5df755079be4,0x110211000011,[.raw 2 0x35f5ff5 23 0x13002240405320531052c021d041804110a030a010f11]⟩,⟨2,0x1b3e3bc69c77108,0x1001010210001,[.raw 2 0x1f77dfd 12 0x131020704012f0206020106]⟩,⟨2,0x419f3d682ec1da,0x1021011010011,[.raw 2 0x1f75df5 21 0x5320530052d052c022102190218040d0a11012f02]⟩,⟨2,0x66cba3101f596a,0x1121011010011,[.raw 2 0x1775df5 22 0x22901260a210a1f0a1a0a160a11420d01a511013202]⟩,⟨2,0x3fa3419b9b2abe,0x110111001112,[.raw 2 0x35d5f57 20 0x22901260a214c1f0a1a0a160a1101a50f013102]⟩,⟨2,0x26a51b1daa2b50,0x110111000112,[.raw 2 0x35d5fd7 29 0xb2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d8150131020304]⟩,⟨2,0x4c919a523300b0,0x1021011010001,[.raw 2 0x1f75dfd 17 0x1930192d192c012b0126190b012f020104]⟩,⟨2,0x19f5ed8c69e21ac,0x1001010210011,[.raw 2 0x1f77df5 25 0x19311930012b021d021a0c190a180c1028013713012f020604]⟩,⟨2,0x105828057bcac70,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x2a669f46203c10,0x110111001012,[.raw 2 0x35d5f77 12 0x13002240203060131020204]⟩,⟨2,0x3ad5ff83713eba,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,0x2b7bd7b2562fa4,0x121101111000,[.raw 2 0x375d57f 34 0x643001962f01962d012b01280196231e20141e3c1d3218280d01960301fa19012c02]⟩,⟨2,0x91e7653c5ef7fc,0x1001000210011,[.raw 2 0x1f7fdf5 12 0x131020104012f0207020606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1164.length) := [(0x125eb771ebe4db0,1,16),(0x35d3fe9b0e73364,1,20),(0x2027a29a875ad78,1,22),(0x27e557f34817f98,1,26),(0x162ed659a50716,1,42),(0xa9e931a510fd8e8,3,13),(0x637d63eae0c73e8,3,14),(0x8194fe170661c74,3,15),(0x72163db36ecc78,3,23),(0x1415b179f2843680,3,26),(0x1e408b4f7516578,3,38),(0x91f6d976be447e,3,40),(0x807b67116c7db2,3,42),(0x2c1a931b5c92196,3,43),(0x94a186840dd060,11,43),(0x1003bff9a05c946,12,43),(0x2093d71759906f0,13,13),(0xde44803b6e8c84,13,16),(0x3eaf91d79e9a9ca,13,47),(0x34de9bc9647f594,13,48),(0x4db3ea5dfd26e66,14,44),(0x18df1c3c6dcd8c,16,26),(0x2c52eb331da4434,16,30),(0x2f0b1e05121afa,16,43),(0x54dac6d51e72318,17,17),(0x8da08d4862f1d4,17,45),(0x3894060eaa809fe,17,49),(0x1da9f97615e6798,18,44),(0x30ad1a48d33764,20,24),(0x8e227022e2c33e,20,44),(0x32154d1bb9c768c,22,36),(0x2dfe5b0c85453bc,22,44),(0x255a5c2ae6df3c4,23,24),(0xbe08b381cce4c8,24,25),(0x131d6f835b003cc,24,29),(0x160f864e039d8d0,24,36),(0x1de497a00dd78a6,24,44),(0x2a5d0015c6854e,24,48),(0x6fd97e8d7dd36a8,24,49),(0x985f539ff4bcde2,24,50),(0x1c13c0907482c68,25,45),(0x6c8879a016ab39a,25,48),(0x7e09bf327101c3a,25,49),(0x8da08d4862f1d4,25,50),(0xa6d1792600525e0,26,36),(0x2fb05a80e570bd4,26,44),(0x13a37754ead2204,27,44),(0xdbb61c221681cc,29,30),(0x1620c9fb1bd8e14,29,32),(0x38d3cb6a8dc980,29,43),(0x1e9db7d18f9c8a4,29,50),(0x31cdb4b39ba3298,30,49),(0x66ea72f69ab1dc8,30,50),(0x34c018b6748a5ba,31,49),(0x46d53f0edec002e,31,50),(0x2c67fb48bfc3f04,32,36),(0x48afd4a5c0af9a,32,45),(0xa0c0d6c960a6498,33,36),(0x4bb596d4d9d52,33,44),(0x7a26e2c8ffd9a5c,33,45),(0xbd91f37999b05e,36,38),(0x2473810e0149aee,36,43),(0x3d975e45eca604,38,44),(0x9bf9328b8abee8,38,49),(0x12e8b522d58d0e6,38,50),(0x29d4f88bf1e9f,40,44),(0xa0111801e69598,41,48),(0x7275b1da042d13,43,47),(0x126110b48dc385d,43,48),(0x19508a431da6d37,43,49),(0x7182474bf088910,48,48)]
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
theorem conclusion : AffineWireTree.Solves t1164 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1164

namespace W113Vega13.C08.N1171
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1171
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1171.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x101f30a7ea349b474250,0x21011000011,[.raw 2 0x3f75ff5 27 0x137020a353c2f232d232c032b0a20041d061414111810140d5517]⟩,⟨2,0x10d94f18e9c186584a0c,0x11021000011,[.raw 2 0x3d7dff5 10 0x1370201350224020b06]⟩,⟨2,0xf52ac05a19d52cda4c0,0x1100120111100,[.raw 2 0x17df55f 10 0x1350224020b06013702]⟩,⟨2,0x5a44c7d7ad83584235c,0x111021000001,[.raw 2 0x357dffd 10 0x1340201350224020106]⟩,⟨2,0xa281e4f138ac0d7069c,0x10110201100,[.raw 2 0x3dd7f5f 16 0x1370135012f022408012e020b020106]⟩,⟨2,0xb1f910b8ba53b117cd0,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0xc3efa5a5031aae0edb0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x1b6f49783163d0b5b4e8,0x1000120111110,[.raw 2 0x1fdf557 10 0x1350224020106013402]⟩,⟨2,0x62671f4dbb355869328,0x110110201100,[.raw 2 0x35d7f5f 23 0x19341933322f012b0129141e14180a106411012e020104]⟩,⟨2,0x4109cb219655496ca7c,0x1021011000011,[.raw 2 0x1f75ff5 25 0x130012d012c0619351e2f012b0c200c1d021a0a10020f3c11]⟩,⟨2,0xd19cb2bb5edbbd83ad4,0x110112001110,[.raw 2 0x35d7f57 6 0x13102012e02]⟩,⟨2,0x1410a8820ced7a2eae50,0x1100100111102,[.raw 2 0x17df55f 31 0x4b33642f642c0b2b012a0196240a1f281a1e1332125a113c1002c519013702]⟩,⟨2,0x142eb64f1281c5d387d0,0x110121000001,[.raw 2 0x35ddffd 10 0x1340224040135020104]⟩,⟨2,0x15193a9aec20e4e668d4,0x1001011210001,[.raw 2 0x1f75dfd 31 0x323402933302c52e092b092a1426642402ca1914185a1708cc15012f020104]⟩,⟨2,0x3b60ec67479f7ef8548,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,0xcb789812fa75aa0ad48,0x1021011010001,[.raw 2 0x1f75dfd 35 0x3903701e13601af2e01e12d04f12c122b092822265a1d14155a0d08b317012f020104]⟩,⟨2,0x82f76db4e7b0575d7c8,0x1021011010011,[.raw 2 0x1f75df5 23 0x1937192d192c012b01260a210a190a14140d4b13012f02]⟩,⟨2,0x1b1c58bc573bbe24b38,0x110010002101,[.raw 2 0x35f7fdd 8 0x13302012d020104]⟩,⟨2,0x2d8c0da81ca8709a79c4,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012d02]⟩,⟨2,0x1c89bf93cbc6ab73c094,0x1020010000111,[.raw 2 0x1ff7fd5 32 0x12c027d351932019630642f01c82d022b0228322328200a1e461d1e1001fa19]⟩,⟨2,0x54b11880f2f39c44b48,0x120100101110,[.raw 2 0x37df757 35 0x12f02010403903701e13601af2e01e12d04f12c122b092822265a1d14155a0d08b317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1171.length) := [(0x1f6a652c31fc2ddb88c0,1,38),(0x990fad64f6d365fb4d8,1,41),(0x112250ae57d29aacc0dc,3,38),(0xfd624a4737f48a81724,11,43),(0x6777accccf909fd07598,13,44),(0x30f29f4ea0bed89ec854,13,50),(0x3140ea0ce81776af3e4c,14,50),(0xd5bd0dbc8e14c49c9f4,14,51),(0x11e92400716454a53504,14,54),(0x1e9bb5eba142a698c64c,16,16),(0xd2c426a82f66f99de18,16,20),(0x19fcf654db64d77165c8,16,24),(0x2a8011163d71f1319008,16,26),(0x11c1cb48c5ba50d710ba,16,43),(0x735fddfe4fc3e39d9378,16,44),(0x2151b16f6e7657be38c,17,17),(0x2b7516b5dbf9b1cf4038,17,19),(0x2505b52c0ef1a1412370,18,52),(0xf0349c7cc366f3469e0,19,19),(0xe380e96ee276c3bd0e0,20,24),(0x1215ffd922dca6a12678,21,44),(0x1e550ad918b97dbe1e90,21,54),(0x1353d5b370da8b2df0e8,22,25),(0x48ea872b2affe2290520,22,36),(0x44d67804f58c651ab60,22,49),(0x21a1c9f9b3b0a1c148dc,22,54),(0x5e4fa22ce9e49941d7c,23,55),(0xf870e9629217c61e250,24,24),(0x16d4361d4aa3c9870244,24,39),(0x284101ccd897197b550,24,43),(0x4737333d393016331724,24,47),(0x18e555fa458f50b36dac,24,53),(0xabcb35496ba43d0990,25,43),(0x286b4bb062f65ef73ea0,25,44),(0x75c4195c232d8a968a4,25,46),(0xb600eed49644e663db98,25,55),(0x3ab497e8330307e6e464,26,50),(0x78038cb8ccd0e8af3b0,26,54),(0x7360b4c161dc7051128,27,47),(0x4c11f30643c884f83b0c,28,51),(0x20b0d102982a0c14a9d8,29,30),(0x4839ef2b27b44e35068,29,31),(0x3d9e9cfe0274c8d0190,29,43),(0x45d4722963c44b6c2a68,29,49),(0x863344435eaf6ae948,30,43),(0x29662f7c9b4bd2ff3bac,30,44),(0x715d779eeb4d8ae1e274,30,45),(0x101ce8cf579b3100cba58,30,47),(0xcf5c214d3642871f604,31,45),(0x5c6ffaacb49c1b2ad138,31,47),(0x2e10a567a28f5203b4b4,31,50),(0x4b1070e6fd102c061160,32,36),(0x2bcb0771e2e830086040,32,44),(0x4e0e342c313e8471eac,33,49),(0x5455897694e6dc43e66,38,44),(0x23fdc212302807d1c018,38,45),(0xbca08299371fefec4e0,38,47),(0x23c84b1eb44b55eb49,40,43),(0x2b9d92efe061be456ae,40,50),(0xc81cc47b37c8198d8e,40,51),(0x30404b33d86846037b6,40,54),(0x69cd129a7e1be67070,41,43),(0x7287bdad7af91f551ec,41,45),(0xf6f1c8d699355350046,41,47),(0x35e6186bbbb1c61b8cc,42,55),(0x13f0427de3010be3060,43,43),(0x2db8a0163f7776f3e3d1,43,45),(0x4235425139e08901e38,43,47),(0x2cde25436d6012b03d,43,52),(0x2ca4acba7aeefb27fb62,52,52),(0x21de3233708baeb4e0b9,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1171 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1171

namespace W113Vega13.C08.N1172
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1172.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x7bfbfc,0x211011000001,[.raw 2 0x3d75ffd 8 0x134020137020104]⟩,⟨2,0x52bb426,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013702]⟩,⟨2,0x456df2,0x111021000001,[.raw 2 0x357dffd 10 0x1340201350224020106]⟩,⟨2,0x9b3a199,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x7823f50,0x1000120111110,[.raw 2 0x1fdf557 10 0x1350224020106013402]⟩,⟨2,0x7c86873,0x10110201110,[.raw 2 0x3dd7f57 10 0x1270201370130012e06]⟩,⟨2,0x57a5b7a,0x2110010000101,[.raw 2 0x35f7fdd 12 0x1370134012c06012d020104]⟩,⟨2,0x1f77df4,0x1020010000111,[.raw 2 0x1ff7fd5 32 0x12c027d351932019630642f01c82d022b0228322328200a1e461d1e1001fa19]⟩,⟨2,0x345f014,0x1101001210001,[.raw 2 0x177ddfd 10 0x1370130012e06012702]⟩,⟨2,0x14d685f,0x110121000001,[.raw 2 0x35ddffd 10 0x1340224040135020104]⟩,⟨2,0x1e0576e,0x110121000011,[.raw 2 0x35ddff5 8 0x130022404013502]⟩,⟨2,0x614553d,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012d02]⟩,⟨2,0x2d00597,0x110010001102,[.raw 2 0x35f7f5f 29 0x133021e2e412d232c012b23270221021d0c1b021a02191c1328016419]⟩,⟨2,0x60df38,0x1001011210001,[.raw 2 0x1f75dfd 31 0x323402933302c52e092b092a1426642402ca1914185a1708cc15012f020104]⟩,⟨2,0x17d075,0x1021011010001,[.raw 2 0x1f75dfd 29 0x19363234322d4b2c022b02260a200a1d0a190a140a0d6417012f020104]⟩,⟨2,0x56ccebf,0x1021011010011,[.raw 2 0x1f75df5 19 0x536052c0220021d02190214020d0a0f012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1172.length) := [(0x47cf1,0,0),(0x8f32f,0,1),(0x8f507,0,2),(0x8f3cc,0,3),(0x8f670,0,4),(0x8f557,0,5),(0x8f44b,0,6),(0x8f2d9,0,7),(0x8f34e,0,8),(0x8f3e0,0,9),(0x8f148,0,10),(0x8f49a,0,11),(0x8f43f,0,12),(0x47a88,1,1),(0x8f504,1,2),(0x8f57a,1,3),(0x8f334,1,4),(0x8f54c,1,5),(0x8f562,1,6),(0x8f53e,1,7),(0x8f546,1,8),(0x8f567,1,9),(0x8f4f9,1,10),(0x8f512,1,11),(0x8f55c,1,12),(0x11c9e2d1,1,21),(0x343e080,1,38),(0x47a8e,2,2),(0x8f4f5,2,3),(0x8f2ff,2,4),(0x8f4a6,2,5),(0x8f646,2,6),(0x8f3d6,2,7),(0x8f523,2,8),(0x8f4ac,2,9),(0x8f437,2,10),(0x8f58b,2,11),(0x8f5c4,2,12),(0x203f00df,2,48),(0x47a75,3,3),(0x8f390,3,4),(0x8f509,3,5),(0x8f51b,3,6),(0x8f509,3,7),(0x8f508,3,8),(0x8f513,3,9),(0x8f4f4,3,10),(0x8f4fc,3,11),(0x8f51b,3,12),(0x1ad5fae,3,43),(0x58c518ee,3,52),(0x88f22f28,3,53),(0x47db3,4,4),(0x8f481,4,5),(0x8f123,4,6),(0x8f5e9,4,7),(0x8f2b4,4,8),(0x8f470,4,9),(0x8f548,4,10),(0x8f2a4,4,11),(0x8f253,4,12),(0x47864,5,5),(0x8f816,5,6),(0x8f1e4,5,7),(0x8f7b9,5,8),(0x8f267,5,9),(0x8f6b5,5,10),(0x8f513,5,11),(0x8f51e,5,12),(0x47a13,6,6),(0x8f62c,6,7),(0x8f3cb,6,8),(0x8f685,6,9),(0x8f21b,6,10),(0x8f55b,6,11),(0x8f578,6,12),(0x47993,7,7),(0x8f59b,7,8),(0x8f399,7,9),(0x8f863,7,10),(0x8f5df,7,11),(0x8f5da,7,12),(0x47927,8,8),(0x8f671,8,9),(0x8f402,8,10),(0x8f686,8,11),(0x8f689,8,12),(0x479dd,9,9),(0x8f6c3,9,10),(0x8f50d,9,11),(0x8f535,9,12),(0x1c2f0bb7,9,25),(0x47b06,10,10),(0x8f3cc,10,11),(0x8f3c9,10,12),(0x479f1,11,11),(0x8f3df,11,12),(0x4fe20a1f,11,51),(0x47a00,12,12),(0x714785e,13,44),(0x6b3898e,13,54),(0x1a4eb9,15,43),(0x2c54d7ce,15,45),(0x1f12e883,15,47),(0x4d359a2,15,50),(0x2b1a39b,16,43),(0x3eb62b36,16,44),(0x9a16dbf,21,45),(0x59e01ce,24,44),(0x2c0c8dfa,24,45),(0x2c0f1356,24,47),(0x483ed1a,24,54),(0x6c00a78,25,29),(0xa72508d,25,53),(0x26333f9,25,54),(0xda416f,26,45),(0x46a2f8c,26,52),(0x9d48e9b,26,54),(0x27940f9,27,47),(0x56fcf5a,28,54),(0x241b1d72,29,36),(0x65193eb,29,39),(0x75b261,29,43),(0xd05670f,29,47),(0x113125e7,29,51),(0x19f2e607,30,45),(0x285004ac,30,47),(0x680d2cc,30,50),(0x2091b78c,31,47),(0x3232c,32,43),(0x13347cb,32,45),(0x1b2f1a9,32,47),(0x7f078a0,32,50),(0x9c156574,34,35),(0xd11e44ce,35,36),(0x1bdb8ffe,35,54),(0x1109e285,35,55),(0x3644227,36,43),(0x22539c5c,36,46),(0x1adb8deb,36,47),(0xabf6695,36,53),(0x4afaa7b6,39,44),(0x280512ea,39,48),(0x1d7bdb7e,39,54),(0xfcb234,40,51),(0x51208f,40,54),(0x2f336a,43,43),(0x6d9076d,43,44),(0x9215488,43,45),(0x59c248,43,49),(0x15f4a6,43,51),(0x436e8fc,43,55),(0x4a6ce153,44,48),(0x46fddf71,44,49),(0x8fa9d41d,44,53),(0x3bacd71d,45,49),(0xae1f1ff5,46,52),(0x22af0aad,48,50),(0x2b160ae3,48,51),(0x5626f34c,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2f663,![33,0,8,0,-40,15,7,-6,12,5,-36,0,0]),(0x4bfef3,![1,0,-1,0,0,1,-3,2,2,2,0,-4,-4]),(79171,![30,0,15,0,-33,5,30,-40,-14,-9,-28,32,32]),(0x55296,![8,0,-5,0,14,-40,23,-22,27,-23,20,-5,-5]),(0x1942d3,![15,0,3,0,-10,-3,21,-40,-22,-10,-3,35,35]),(0x6bda661,![1,0,-1,0,-1,-2,2,-1,2,0,2,-1,-1])]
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
theorem conclusion : AffineWireTree.Solves t1172 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1172

namespace W113Vega13.C08.N1174
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1174.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x423ccb14374b16718,0x111021000001,[.raw 2 0x357dffd 10 0x1340201350224020106]⟩,⟨2,0x503fa6f015b7f68fc8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0x1ec2057a95f9fdabc,0x1000120111110,[.raw 2 0x1fdf557 10 0x1350224020106013402]⟩,⟨2,0x40c371c9ce4575cda,0x110110201110,[.raw 2 0x35d7f57 17 0x5320a22041e021d021802100f0d012e02]⟩,⟨2,0x1327f4d4b9110a6a60,0x110101020001,[.raw 2 0x35ddffd 10 0x1370224040135020104]⟩,⟨2,0x2ed9bf862a7d74b14,0x110101020011,[.raw 2 0x35ddff5 10 0x1370224020106013502]⟩,⟨2,0x78ebbd77571e87e54,0x110121000001,[.raw 2 0x35ddffd 10 0x1340224040135020104]⟩,⟨2,0x14ed02195bc8beb864,0x121001010011,[.raw 2 0x377ddf5 37 0x1370201041934193301962f01af2d02932c0428192701263224281e0a1932180a1002ac1b]⟩,⟨2,0x2d29e7cfa913d41614,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x4b55dc5c0e09b521a,0x120100111100,[.raw 2 0x37df55f 25 0x19351e2f012b0c200c1d021a0a10020f3c110130012d012c06]⟩,⟨2,0x10c44558e0dbead1e4,0x110010001112,[.raw 2 0x35f7f57 11 0x13202192d012b012a1907]⟩,⟨2,0x6aa3fcac367474d52,0x1021011000001,[.raw 2 0x1f75ffd 25 0x134012d012c061935192f012b0c200c1d021a0c1064013711]⟩,⟨2,0x4ffd80f191259edae8,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012d02]⟩,⟨2,0xc9bd9597bedf7c2c4,0x1001011210001,[.raw 2 0x1f75dfd 31 0x323402933302c52e092b092a1426642402ca1914185a1708cc15012f020104]⟩,⟨2,0x1792a005f01a18dc7a,0x1021011010001,[.raw 2 0x1f75dfd 35 0x1c83703c23401e13105a32d058a2c1c2b122650190a155a14640d078417012f020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1174.length) := [(0x1c4188dcdef8e5429c,1,25),(0x12f588b8ebf3fa255e,1,38),(0x55955cf729926d1c2,1,41),(0xb2bb63b879bee1ce2,1,42),(0x7e5bf0f53317bdb8d8,11,17),(0x11c4a097484b4435fbc,11,47),(0x24e818d0bf6971856c,12,16),(0x128e6ef9298071944,13,43),(0x948af077ed8b13b6f8,13,44),(0x3314f10cd4ce1318d2,13,45),(0xf8983ed66c2b87f12,13,47),(0xe7da8ff6a6a826f8fc,13,50),(0x5579198f5da60f5cc8,14,50),(0x6b778cf57b5fa84d4,16,17),(0x10b783f4dcccb43a56,16,43),(0x620efddc32a4470014,16,44),(0x36707b2df0c9aaa00a,16,46),(0x8e00ef47e68df93410,16,47),(0xb928b03f009792d42,17,54),(0xf70ee322ddb31f2154,19,35),(0xbe13cbeebef3d92f8,19,54),(0x4077887919d756830,20,25),(0x1773c7c2dbf8b6c03a,20,44),(0x509c1fd709fbe4cd0,21,48),(0x282ebdf786ba421c4,21,50),(0x3bd50bdf7fb992cf4,22,49),(0x393bdff69c0ea406,22,50),(0x6a15660b4c7a7ec2de,22,51),(0x5f0765bf0ddd9fd50,24,35),(0x1e393587805c9367e,24,43),(0x635d5d7915ab325174,24,44),(0x50daff4cfc00f40a5a,24,45),(0x579e1f12fd973809c,24,53),(0x127ebda804b7e6a7dc,24,54),(0x667a7df8b8fcc9a50,25,25),(0x51de1c8d1846da31c,25,26),(0x2485d4927d2d3da200,25,44),(0x1539469b48f7658dd8,25,45),(0x5fdd3bb3db40115d58,25,50),(0x595f2a8dc187c2d076,28,51),(0x32a79248bc20972dc,29,43),(0x220c60a4baa074938c,29,49),(0x344da9cb5297fd031e,29,54),(0x2a552dc824304d15d8,29,55),(0x6175ff6b18bd009e26,30,44),(0x4989bcc54f34d45ebc,30,50),(0x2a67ad5de73724050c,31,35),(0x208c475d42f4b70a4c,31,45),(0x447e572912ef87d648,31,48),(0x2bbfd895aff798aba6,31,54),(0x240d1a02135bb023fc,33,49),(0x1334d69b3cc5cdbcf0,36,43),(0x17934871e7ce22b279a,36,47),(0x17c8ddecd7dd26d90b8,36,55),(0x32e0b1125329fc35b1,38,45),(0x15bf7710a1bac650c5b,39,39),(0x900d61a38c21efaba,39,48),(0x335ab97b159a5fbff0,39,49),(0x56a894118c439b26c9,39,52),(0x24f5c9d185bce6243,40,50),(0x5d3c476b656a1938a,40,51),(0x823347a70cd38adfc,41,44),(0x1e4c3b6d535f7a71dd,41,45),(0x7774b1af6134a6a14,41,54),(0x1459acdabbe51bafb,43,43),(0x28a8487d0e6e9238e3,43,45),(0x164b1316c9afca293,43,52),(0x4236bf1e13fc63a4c,43,54),(0x65caed30968f5d385f,44,48),(0xb8454132bb2911a192,44,49),(0x130c8f1d217a5a20a5a,45,49),(0x256da7b25ea614a29d,46,49),(0x24702654bd666890fab,46,52),(0x2102678eb306fe1aec9,47,49),(0x9c87eab4886ea3e408,48,48),(0x196b97cebc344a2,49,55)]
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
theorem conclusion : AffineWireTree.Solves t1174 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1174

namespace W113Vega13.C08.N1175
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1175.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x34252d92a226908328,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907013002]⟩,⟨2,0x10269889a2a50a16a8,0x111021000001,[.raw 2 0x357dffd 23 0x134023237012b02210a2002190c1802100a0d32013713]⟩,⟨2,0xf0c76f334311d37fc,0x1000100111112,[.raw 2 0x1fdf557 29 0x28370536142f1e2d192c022b0e21081a06160c13041102104619013402]⟩,⟨2,0xce9d465a141817d84,0x1021011000011,[.raw 2 0x1f75ff5 25 0x130012d012c0619351e2f012b0c200c1d021a0a10020f3c11]⟩,⟨2,0x1f4e5d0af3e6473ccc,0x120100111100,[.raw 2 0x37df55f 25 0x19351e2f012b0c200c1d021a0a10020f3c110130012d012c06]⟩,⟨2,0x3fc05189f3f6d0b4,0x1001020111100,[.raw 2 0x1f7f55f 8 0x135020130022404]⟩,⟨2,0x2ff4544244a0420b4,0x1000120101110,[.raw 2 0x1fdf757 11 0x137021930012b01261907]⟩,⟨2,0x10e79f2d14672e3250,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x10db8d60101668f0c4,0x1010010000112,[.raw 2 0x1df7fd7 29 0x12c0228375f30322f322d042b061e021d021b041a0218081212114119]⟩,⟨2,0x4d33fd5fdedb7342c,0x1010010001112,[.raw 2 0x1df7f57 33 0x132012d012c0628372d34322f022b021e121d021b141902180213021212113719]⟩,⟨2,0xc22b3f105ad7fc87c,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x2dba6e384ebf22fde8,0x110210000111,[.raw 2 0x35f7fd5 29 0x1e3714360a341433012b1424081d061b04180210040e040d2d19012d02]⟩,⟨2,0x2545f54ae305ff3f0,0x1021011010011,[.raw 2 0x1f75df5 29 0x143519312830412d3c2c022b0820081d081902150a14140d5a19012f02]⟩,⟨2,0x1866c3373588f67868,0x1001011210001,[.raw 2 0x1f75dfd 28 0x323732347d3301af2e072b052a0c2601aa19321704d813012f020104]⟩,⟨2,0x18e7a035f01199c730,0x111201010001,[.raw 2 0x357ddfd 23 0x1934192f192d192c022b02261e1d0a1b0a126413013702]⟩,⟨2,0x96ea3334b39e9901c,0x1020010000111,[.raw 2 0x1ff7fd5 32 0x12c027d351932019630642f01c82d022b0228322328200a1e461d1e1001fa19]⟩,⟨2,0x37a60387c7343a2c8,0x1020010001101,[.raw 2 0x1ff7f5d 25 0x133012d012c06053605350530052d0220041d021902100a11]⟩,⟨2,0x50ff3c19ae6eb1d9c,0x110010200101,[.raw 2 0x35f7fdd 30 0x193701af36193402ac337d2f192e062b052a06266e1902ac15012d020104]⟩,⟨2,0x1a5aea4ddf2bbe6ec,0x100100111112,[.raw 2 0x37df557 29 0x14371432142f012b021e081d021a06190213081119150134012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1175.length) := [(0x7fef74625a71a098,1,41),(0xb9c177506960791b4,1,42),(0xbd1da222d8ca303d4,3,38),(0x3be047b4d8baa62d8,3,41),(0x74cbac10977c1d6698,11,16),(0x12607b310f9ca59af4,11,43),(0x75fabdaff4dc548648,13,35),(0x4c9178a830a4512858,13,50),(0x5c4a53068350d4456c,13,51),(0x322a7bbf10ad77eac0,13,55),(0x2bd757ea797df2b5fc,14,44),(0x4f8ad12a9000160614,14,50),(0x4cda9cd83e651f6b08,15,54),(0x34a543f85d8ccce0ac,15,55),(0x61b6622b1bb8bb250,16,17),(0xe951e0ea9d352c59a,16,43),(0x123d51322e3c79f1fc,16,50),(0xab91ecf6c87128b08,16,54),(0x2d2917cddc65ac1db8,17,35),(0x7e04056a7aa8e5ccec,17,45),(0x26cf356a2526fdaff8,17,54),(0x2a325e9051ed6cf978,18,35),(0xcd3fa3842110bdedc,19,54),(0xc2ba99ef369e30648,21,51),(0x24481277f84ab3fbbc,21,52),(0x5cf876e92e729b068,22,49),(0x1e025b5e374ddc1438,22,51),(0x16f6898b0a4ee4616c,22,52),(0x6dd8a71513856cfe44,22,55),(0x71c85de352298bd70,24,43),(0x5cf876e92e729b068,24,44),(0x5cf876e92e729b068,24,53),(0x2920207594b85e8ce8,24,54),(0x60538b90341989ef0,25,43),(0x2ae485663615af6784,25,44),(0x4b9a6671f4d6fa6fc,25,47),(0xb57423d2170c1639e,26,55),(0x5549bb17c776b88bc,27,39),(0x25ed3ebcd01b861f9c,27,52),(0x34d2b352092060d23c,28,45),(0x25302f9078faa4690,29,31),(0x14ae9e9108aa3c9024,29,39),(0x56fdecc6cd85f8f60,29,43),(0x167e03609cdd4f2258,29,52),(0x65d44e99746b44b54,30,43),(0x813d347647e9e4c038,30,47),(0x2e3d810e437745cf44,30,54),(0xfe84084c5a3e89d80,33,48),(0x2ae02bd30ee001888c,33,50),(0x31fb540012534f0ba,38,44),(0x1a33a02b7b61ed20ec,38,45),(0x8dee078e9feb035b4,38,47),(0xdeb75af094dbd7dff,38,55),(0x1503bf27a89b9d9552a,39,39),(0x9f087c3486fb8281,40,43),(0x86dedb50f0ba2359a,40,50),(0x5a72e8e2673b322cc,40,51),(0x42a0c6708b92e5c,41,43),(0x41fd1328f18c924ca,41,45),(0x24ef3e549fd4b23b6,42,45),(0x16652b3c90466607f,43,43),(0x20db3d33db21277f77,43,45),(0x191ec23fb7b161e49e,43,47),(0x1777e6bf021e768b3,43,52),(0xe123ada2bedb88,43,55),(0x1ac51c7dbc48a569cc,44,44),(0xeb9a1df91ad30207d4,46,48),(0x7377b410cae139024a,46,52),(0x1cec64e12fd277c1c0,47,49),(0x1bd6116ba64a6131e,49,54),(0xa34191b14239fc759e,52,52),(0x47bf78fa7f32b7cfab,53,55)]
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
theorem conclusion : AffineWireTree.Solves t1175 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1175

namespace W113Vega13.C08.N1176
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1176.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x23bcd,0x121011000011,[.raw 2 0x3775ff5 27 0x130024b2f502d502c022b12200e18041402110210100d46015517]⟩,⟨2,0x283bb,0x1021011000011,[.raw 2 0x1f75ff5 27 0x130012d012c06322f012b0c20021d021a0a1802100a0d28013713]⟩,⟨2,0x3891f,0x110201000011,[.raw 2 0x35fdff5 24 0x13502012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,51331,0x120100111100,[.raw 2 0x37df55f 27 0x322f012b0c20021d021a0a1802100a0d280137130130012d012c06]⟩,⟨2,89485,0x110100201100,[.raw 2 0x35dff5f 26 0x12f02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,25137,0x1021011010011,[.raw 2 0x1f75df5 31 0x14312830412d412c012b05271e2306200a1d041a02190a18100d461b012f02]⟩,⟨2,12605,0x110101000012,[.raw 2 0x35ddff7 26 0x1350228330f2e022b012a0226241a06180a170a160a11018215]⟩,⟨2,22447,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,31024,0x1000100111102,[.raw 2 0x1fdf55f 31 0xf350533192f0a2e142d192c012b2824021f0c1a0418021208112d1b013002]⟩,⟨2,17406,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,94003,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012d02]⟩,⟨2,73918,0x1001010111102,[.raw 2 0x1f7755f 26 0x28330f2e022b012a0226241a06180a170a160a11018215013502]⟩,⟨2,39757,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1176.length) := [(14558,0,0),(28862,0,1),(28468,0,2),(28806,0,3),(28859,0,4),(28361,0,5),(28905,0,6),(28970,0,7),(29020,0,8),(28900,0,9),(28891,0,10),(28681,0,11),(28731,0,12),(14424,1,1),(28833,1,2),(28795,1,3),(28862,1,4),(28825,1,5),(28814,1,6),(28816,1,7),(28786,1,8),(28781,1,9),(28817,1,10),(28792,1,11),(28788,1,12),(0x16a8da,1,13),(0x11a01b,1,17),(0x1ae9f0,1,25),(0x27b7f0,1,35),(0x48f7d4,1,49),(0x38dbd8,1,53),(15146,2,2),(28821,2,3),(29162,2,4),(28818,2,5),(29567,2,6),(27543,2,7),(28047,2,8),(28041,2,9),(28449,2,10),(30383,2,11),(30296,2,12),(0x20341a,2,35),(14402,3,3),(28807,3,4),(28793,3,5),(28832,3,6),(28815,3,7),(28798,3,8),(28824,3,9),(28867,3,10),(28860,3,11),(0xea821,3,12),(0x37c87,3,17),(0x178176,3,25),(0x8fba3,3,44),(0x375f8,3,49),(0x1afdcb,3,50),(0x1d29bb,3,53),(14480,4,4),(28525,4,5),(29134,4,6),(28601,4,7),(28782,4,8),(28563,4,9),(28808,4,10),(28814,4,11),(28896,4,12),(15000,5,5),(27800,5,6),(29185,5,7),(28648,5,8),(28990,5,9),(28774,5,10),(28526,5,11),(28495,5,12),(15030,6,6),(27811,6,7),(28507,6,8),(28325,6,9),(28642,6,10),(30264,6,11),(30280,6,12),(14947,7,7),(29376,7,8),(29462,7,9),(29103,7,10),(27681,7,11),(27679,7,12),(14626,8,8),(29107,8,9),(29097,8,10),(28125,8,11),(28078,8,12),(14670,9,9),(28949,9,10),(28291,9,11),(28323,9,12),(0xbaedc,9,25),(0xd244c,9,49),(14488,10,10),(28470,10,11),(28412,10,12),(14916,11,11),(29776,11,12),(14892,12,12),(0x95942,12,50),(22120,13,17),(0x1d04d,13,24),(0x47971,13,45),(0x594b4,13,50),(0x4ba24,14,44),(0x2b714,14,45),(0x7cc26,15,45),(76081,15,51),(36846,16,43),(0xb0d1b,16,44),(0xdf79a,16,47),(0x1ee5b,16,51),(0x77a4c,17,35),(44859,17,44),(0x24726,17,50),(0xc505e,17,53),(0x26ea4,20,49),(0x28028,20,51),(0x24fe8,21,45),(0x4ab34,24,44),(35301,24,49),(86438,25,29),(92505,25,39),(0x9dc36,25,44),(0x8401f,25,47),(83964,25,48),(0x4d4dd,26,35),(0x63829,29,51),(0xfce58,29,53),(0x2ff93,30,35),(6653,30,44),(0x2d763,30,45),(57248,31,45),(6384,32,43),(76948,32,45),(0x36a44,33,45),(0x71764,33,51),(0x28d9d,35,43),(0x32b9b,35,46),(0x2a6093,35,47),(0xcb12c,35,50),(0x2aad44,35,53),(51256,36,47),(5133,43,45),(18363,43,47),(16614,43,49),(35200,43,51),(85841,43,53),(0x14020c,44,48),(0x41c4c,44,49),(0xde9e0,44,50),(0x1dc833,44,53),(0x3ab752,47,49),(0x7b5a7,48,48),(0x8b41c,50,53),(43971,52,52),(0x96fb5,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(372,![2,0,31,0,-15,6,40,-2,-10,4,-5,-37,-37]),(481,![3,0,-40,0,-7,13,-36,35,19,19,10,-37,-37]),(2466,![1,0,9,0,40,-2,-13,-14,10,-35,5,-15,-15]),(129,![17,0,-19,0,6,-40,23,2,14,3,7,-2,-2])]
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
theorem conclusion : AffineWireTree.Solves t1176 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1176

namespace W113Vega13.C08.N1178
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1178.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x3acb49febbb450,0x111021000011,[.raw 2 0x357dff5 23 0x13002053505340533052c14240220021906180a0b1413]⟩,⟨2,0xf408adffbfd7e2,0x1000120111100,[.raw 2 0x1fdf55f 23 0x53505340533052c14240220021906180a0b1413013002]⟩,⟨2,0x11c120717273128,0x1020100111100,[.raw 2 0x1fdf55f 34 0x1e13402f72f02f72d03902c0f2b0128092650200a1d0a164614460d04d819013002]⟩,⟨2,0xa1cabf02500476,0x1000100111102,[.raw 2 0x1fdf55f 34 0x2de3402de2f02932e02de2c102b012a781f6e181e170a1678121e1105bc19013002]⟩,⟨2,0x1193ba458c167a8,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0xc3066c1ade2c94,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x9c7cf9181cb46,0x1020010000111,[.raw 2 0x1ff7fd5 30 0x12c0201b93501872f02260a200a1e5e1d1e1c0a1a0a160a111410028417]⟩,⟨2,0x10c02fa7a29df84,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x1c25480d6732e,0x1000100211110,[.raw 2 0x1fdfd57 15 0x1340219351930192f012b012a190b]⟩,⟨2,0x8df5d93c4894ce,0x121101010001,[.raw 2 0x375ddfd 32 0x7d33322e4b2d022b032a04263224641d0a1801e113013501340130012f012c0a]⟩,⟨2,0x7418a0113a00a2,0x121101010011,[.raw 2 0x375ddf5 30 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d2150135012f012c06]⟩,⟨2,0x31b675fd933f02,0x110110201110,[.raw 2 0x35d7f57 17 0x5320a22041e021d021802100f0d012e02]⟩,⟨2,0xffe5e2b147114c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012d02]⟩,⟨2,0x5eafb0e970e662,0x110010001112,[.raw 2 0x35f7f57 11 0x13202192d012b012a1907]⟩,⟨2,0x6abdf9647bc8e,0x1021011010001,[.raw 2 0x1f75dfd 19 0x1930192d192c012b0126190b01340130012f06]⟩,⟨2,0x5b3de5c800b79c,0x1021011010011,[.raw 2 0x1f75df5 28 0x7d357d2c012b01261421321d0a190a170a1514141e0d01c817012f02]⟩,⟨2,0xb25d07319d4684,0x1001011210001,[.raw 2 0x1f75dfd 15 0x1935012b012a190701340130012f06]⟩,⟨2,0x19f1ccd4435c02,0x1020010101110,[.raw 2 0x1ff7757 32 0x13501340130012f012c0a7d33322e4b2d022b032a04263224641d0a1801e113]⟩,⟨2,0x1065b59b730a10,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1178.length) := [(0x2d65f7d3b6b1df4,11,18),(0x4e53bb4784dace0,13,44),(0x405c9239342aa5c,13,50),(0x64b9c5db65ff8,13,51),(0x11faac0e3698e48,13,52),(0x9e9636e1c7b09e,14,50),(0x1635b7206be683c,14,52),(0x4206db00654e4b0,16,35),(0x6a16781c67dbd0,16,43),(0x22e2a7ff927e880,16,44),(0x1a7ebbad20268aa,16,46),(0x4fab8882f24608e,16,47),(0x7203a40913383ca,16,52),(0x41a5b5f44e821e2,17,52),(0x172d51d49719904,18,53),(0x12c58f5ff07d0c0,19,35),(0x7a3ba0f047e3a6,19,47),(0x16d158da92f9a30,19,53),(0x704f25ac570f4e,20,44),(0x7d8ce7705d4b18,20,49),(0x34485d8f870dde,20,52),(0x28aab8bffa4da3a,20,53),(0x40b026c9d3abcc,21,51),(0x1ae1c42e55c1676,22,51),(0x13d7bf70b630bc0,23,53),(0xe77f938f0ce6dc,24,29),(0x1e41422de88cffc,24,39),(0x106abcf3bbc3848,24,44),(0x44de801e101c24c,24,45),(0x32515e5859cce3c,24,47),(0x14ca6f12e4430a4,24,52),(0x1b059a210424f42,24,53),(0x28e1b716869a0,25,25),(0x310a5e27cca9b04,25,45),(0x779ae8abaa0180,28,51),(0x106397ffc768abc,29,29),(0x12963e11ab24380,29,36),(0x3902b78ca061204,29,39),(0x16911c845dc66e,29,43),(0x30cabcb7973ce4a,29,49),(0x1bf3c74315ae86,29,53),(0x3f9b9b487a2a40c,30,45),(0xc6e1f139ad60a,30,51),(0x1efdd3a8c8ee0a0,31,44),(0x1f57ef09bb1d6ca,31,47),(0x1238862a4a25dce,31,50),(0x3e04b152beabc2,31,52),(0x4aaca5f71b23aa0,31,53),(0xb6cc1a54a10bf2,32,51),(0x55988498e43684,33,52),(0x7e231fb8be426c,34,43),(0x71e0085eeba8c38,35,36),(0x8bead5c7507c60,36,43),(0xaea5df775e3e9d6,36,47),(0xa1aed412a56516,38,45),(0xc47b616dad452,38,51),(0x37bfb075cca44d,38,52),(0x7ff6fb3998caa41,39,39),(0xefa593110eec179,39,44),(0xb82daa49fbd211,39,49),(0x38d7120bfcec4,40,44),(0x2e1e3caa1274cc,40,51),(0x146cf5824309d0,40,52),(0x19a3d2683a7e1f,41,51),(0xfe4e7a64fa3c0,41,52),(0x90d4a65eeeb84,43,43),(0x3355e47dbdabd,43,44),(0x1a1fb7c4ed3fcc8,43,45),(0x65ffaa6a1586ac6,44,53),(0xe93c7406271f5f,45,49),(0xa7a58e844cd5f3c,47,49),(0x139e04298e93bbc,49,49),(0x2282f7854353ef7,50,50)]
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
theorem conclusion : AffineWireTree.Solves t1178 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1178

namespace W113Vega13.C08.N1180
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1180
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1180.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x7fbd03d,0x1000100111102,[.raw 2 0x1fdf55f 34 0x2de3402de2f02932e02de2c102b012a781f6e181e170a1678121e1105bc19013002]⟩,⟨2,0xab0a5c1,0x1020100111100,[.raw 2 0x1fdf55f 34 0x1e13402f72f02f72d03902c0f2b0128092650200a1d0a164614460d04d819013002]⟩,⟨2,0x53720c6,0x121011000011,[.raw 2 0x3775ff5 34 0x1300201e13402f72f02f72d03902c0f2b0128092650200a1d0a164614460d04d819]⟩,⟨2,0x17453ab,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x403eefe,0x1020010000111,[.raw 2 0x1ff7fd5 33 0x12c024b32019630642f01e12d012b012801962332203c1d32181410140d01fa19]⟩,⟨2,0x5df3ae9,0x110210000111,[.raw 2 0x35f7fd5 30 0x643602ac35643101c830642c092b0429281e0a1b50180a1003a917012d02]⟩,⟨2,0x653b5de,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x43e1242,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x1f35aa9,0x110100201100,[.raw 2 0x35dff5f 26 0x12f02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x2e9615d,0x1021011010011,[.raw 2 0x1f75df5 31 0xf3405314630412d412c012b05270c20041d041a02190a18100d461b012f02]⟩,⟨2,0x29feff7,0x120100101100,[.raw 2 0x37df75f 31 0x12f020f3405314630412d412c012b05270c20041d041a02190a18100d461b]⟩,⟨2,0x651418d,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1180.length) := [(0x5c5cc,0,0),(0xb8f34,0,1),(0xb8f95,0,2),(0xb8f76,0,3),(0xb8cc5,0,4),(0xb8f56,0,5),(0xb8d65,0,6),(0xb93c6,0,7),(0xb92e2,0,8),(0xb918b,0,9),(0xb8f20,0,10),(0xb8ce4,0,11),(0xb8d0b,0,12),(0x5c7d0,1,1),(0xb8e25,1,2),(0xb8fa6,1,3),(0xb8fd1,1,4),(0xb8eb8,1,5),(0xb8fa9,1,6),(0xb8f56,1,7),(0xb8e54,1,8),(0xb8e31,1,9),(0xb907e,1,10),(0xb8dc8,1,11),(0xb8ee7,1,12),(0x5c824,2,2),(0xb8e21,2,3),(0xb8e36,2,4),(0xb8dcc,2,5),(0xb8c50,2,6),(0xb9298,2,7),(0xb92e5,2,8),(0xb9203,2,9),(0xb8c2a,2,10),(0xb8d2e,2,11),(0xb8d35,2,12),(0x5c7c7,3,3),(0xb9031,3,4),(0xb8ec9,3,5),(0xb8f8f,3,6),(0xb8f2d,3,7),(0xb8e52,3,8),(0xb8df8,3,9),(0xb9075,3,10),(0xb8d9f,3,11),(0xb8ece,3,12),(0x5c735,4,4),(0xb9199,4,5),(0xb91ce,4,6),(0xb8b6d,4,7),(0xb8b57,4,8),(0xb8c8a,4,9),(0xb91b5,4,10),(0xb9221,4,11),(0xb917a,4,12),(0x7b08ff97,4,45),(0x5c78c,5,5),(0xb8ee0,5,6),(0xb8dd2,5,7),(0xb8f35,5,8),(0xb8d5e,5,9),(0xb9087,5,10),(0xb8f11,5,11),(0xb8d69,5,12),(0x469519d6,5,45),(0x5ca2a4a2,5,51),(0x5c69f,6,6),(0xb92b7,6,7),(0xb8fd0,6,8),(0xb8e68,6,9),(0xb9301,6,10),(0xb8b01,6,11),(0xb8c96,6,12),(0x5c477,7,7),(0xb8baa,7,8),(0xb8ee0,7,9),(0xb8a51,7,10),(0xb92cb,7,11),(0xb9429,7,12),(0x5c7ed,8,8),(0xb913e,8,9),(0xb885a,8,10),(0xb9238,8,11),(0xb8f87,8,12),(0x5c8c8,9,9),(0xb89d7,9,10),(0xb8fdd,9,11),(0xb8f47,9,12),(0x5de5878,9,25),(0x88ab4b77,9,36),(0x5ca12,10,10),(0xb908e,10,11),(0xb91bc,10,12),(0x5c6b8,11,11),(0xb8b2c,11,12),(0x318d20a,11,43),(0x5c7f8,12,12),(0x4461ab7f,12,52),(0x7c8aa2,13,43),(0x1d162388,13,44),(0x237b0efd,13,51),(0xcb44cd6,13,52),(0x1891734,14,52),(0x266b1e5f,15,52),(0x2230739,16,43),(0x8928b7d,16,44),(0x134e3ba9,16,51),(0x1179e68f,17,45),(0x1e56c43,18,51),(0xa564563,19,51),(0x1c5375b4,19,52),(0x14ea7006,20,52),(0xc0b609d,21,45),(0x69c045e,21,52),(0x1181ae0b,22,51),(0xa70d8bf,22,52),(0x6e44992,23,45),(0x30d5a6e,23,51),(0x10cf38fe,24,39),(0x1af8b016,24,44),(0x15ccff42,24,45),(0x177ecd2b,24,47),(0xd0cf156,24,48),(0x4bb5054,24,50),(0x43308d6,24,53),(0x661ac0b,25,29),(0x38b3d94,25,45),(0x12798882,26,45),(0x4aa53b2,26,52),(0xcd1891,27,45),(0xf6753c9,29,36),(0x5294b80,29,39),(0xcf36134,29,47),(0x2cb51c41,29,48),(0x138b01d6,29,50),(0x9f1a2d4,30,47),(0x1dc740db,30,52),(0x2d9c6ba,31,47),(0x58cf3d6,31,51),(0x43d0a9a,32,34),(0xe31a5dd,32,45),(0x10192780,32,47),(0x6861593,32,48),(0x695468d,32,52),(0x1db37a,33,52),(0x308a8fe9,34,35),(0x2b5b9341,34,46),(0x727182,35,43),(0x51a1a61f,35,44),(0x2511ed1e,35,53),(0x551c4f7e,35,54),(0x50a389f,36,43),(0x8a3e8731,36,47),(0x466cdf2f,39,44),(0x36c7d9,43,43),(0x67d37e3,43,45),(0xf8dcf2,43,54),(0x1838f429,44,48),(0x19368759,46,54),(0xcfc9b39,47,47),(0x2509c754,47,49),(0xb0e7b0,50,51),(0x1124d260,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x305af,![24,-1,22,-1,-26,7,16,-40,-22,4,-33,34,28]),(0x727c7,![3,-6,11,-6,-3,-7,32,-40,-30,-26,-9,40,40]),(0x70685,![1,-9,-7,-9,17,18,-7,-27,12,-8,0,26,-40]),(96033,![18,-2,22,-2,-30,-2,-10,10,30,30,-40,-7,-15]),(0x4dcf8,![14,-17,13,-17,-2,-7,0,-34,-13,-4,-25,40,34]),(0x3cb0c,![5,-9,25,-9,-20,-6,-10,5,16,26,-40,16,6]),(0x1369d1,![20,-8,2,-8,14,-15,7,-40,-5,-14,-4,21,12])]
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
theorem conclusion : AffineWireTree.Solves t1180 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1180

namespace W113Vega13.C08.N1181
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1181.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x266aa4ec260dfd036a800,0x110110201100,[.raw 2 0x35d7f5f 25 0x5330a300f2f0a24021e02190418020f141101340130012e06]⟩,⟨2,0x67aa25626d67273a9a626,0x1020100111100,[.raw 2 0x1fdf55f 28 0x23366434552f322d642c022b022804260620061d0616019617013002]⟩,⟨2,0x686b9ff1095a5aa61e158,0x1000100111102,[.raw 2 0x1fdf55f 34 0x2de3402de2f02932e02de2c102b012a781f6e181e170a1678121e1105bc19013002]⟩,⟨2,0xca2060a96368949bdb6,0x1021011000011,[.raw 2 0x1f75ff5 31 0x130012d012c060a340a32322f012b142310200a1d021a0e1806100a0d4b17]⟩,⟨2,0x1ae10c319e5724b1143f2,0x110112001110,[.raw 2 0x35d7f57 6 0x13102012e02]⟩,⟨2,0xad918b46a246e379d51e,0x110110001112,[.raw 2 0x35d7f57 19 0x5350a32021f021d0218021702100f0f012e02]⟩,⟨2,0xa6915dce46d2374dc2810,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x45522dbdb9784434fabe,0x120100101100,[.raw 2 0x37df75f 25 0x12f022d360a340a31232c0126022106190e170614180d5f15]⟩,⟨2,0xb3e2806619e2eed5878dc,0x121001010011,[.raw 2 0x377ddf5 37 0x136020b04643301af2f01fa2d02c52c03284b270226322564241e1e141932180a1003901b]⟩,⟨2,0x3e756308f9b2d9c386678,0x1021011010001,[.raw 2 0x1f75dfd 19 0x1930192d192c012b0126190b01340130012f06]⟩,⟨2,0x135ee40b97e2300152604,0x1021011010011,[.raw 2 0x1f75df5 25 0x2d360a340a31232c0126022106190e170614180d5f15012f02]⟩,⟨2,0x88cf9e3fbccb74e5a3c0,0x120100111100,[.raw 2 0x37df55f 31 0xa340a32322f012b142310200a1d021a0e1806100a0d4b170130012d012c06]⟩,⟨2,0x21bfde87846dbf5e2700e,0x111011200001,[.raw 2 0x3575ffd 33 0x4b3301fa3001af2f01962e032b012a0128012632251e1e28191e1801fa19013402]⟩,⟨2,0x1be3ae98464a38bb0d99c,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,0x24bc94caf22cda43208c8,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0xa822d2bc3f2558088dee0,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012d02]⟩,⟨2,0x34895596bf9f73a9a3900,0x110210000111,[.raw 2 0x35f7fd5 21 0x1435053305310a300a2404190418020f1411012d02]⟩,⟨2,0x9389797465e9347bee3e,0x1001201111000,[.raw 2 0x1f7d57f 21 0x12d021435053305310a300a2404190418020f1411]⟩,⟨2,0x5987108497a3296e20272,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x12e0205320a22041e021d021802100f0d]⟩,⟨2,0x1b3c15760d51bacd7e1b6,0x110010002101,[.raw 2 0x35f7fdd 10 0x1330201340130012d06]⟩,⟨2,0xbdafa8a6bd59cfb4c6fe,0x120010001101,[.raw 2 0x37f7f5d 10 0x1330201360134012506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1181.length) := [(0x1dedce2b7923648d4072,12,43),(0x2190df9a996187dc22da4,13,13),(0x101ed7b4fe263eebb0e86,13,43),(0xa729da4d2c4ba57ef7190,13,44),(0x26105aa6e6f939e4195a6,13,54),(0x62c3a4aef926fe9b1eabc,14,48),(0x165224ebdf0c1168c59526,14,50),(0xb05e91543c319670c0ce2,15,51),(0x1552e8d3cf497c735f666c,15,52),(0xbaec7500ee7acfe9fe2,16,43),(0xdbac21f369b81fc5192e0,16,44),(0x110c8a064a3938db77d1bc,16,47),(0xb0a61634a2621fc3ae496,16,51),(0x11c6b0e0a2d2ddbc99888c,16,52),(0xb13e7336d8348ae1146a0,17,17),(0x143eca6aaa27373f07f58,18,43),(0x41908232bd75edd2ce750,19,19),(0x1f4f163d72e80172da88c,20,25),(0x154b62cacc772d9939b78,20,39),(0x4f890f3993a70280b230c,20,44),(0x7883821e3055986666c4e,20,49),(0x3cf8a47ba6a27912cbc58,20,51),(0xc98b1cfb5189c136f2e0,21,24),(0x54d30a96eb219fcf410ec,22,24),(0x213998395b59a043976fc,22,36),(0x75f54dd590fb1537afcfa,22,44),(0x4aea24c2baf9ab131d6c0,22,49),(0x3a9e9f59b38a06848bac,23,25),(0x285d7acfd4aa10634d20c,24,31),(0x1a1a287e120be9985bad5e,24,54),(0xda92f633b6d7d730fb6c,25,25),(0x35c2696a9cb337cda434,25,43),(0xca5f0ed571169538c29da,25,44),(0x6e0dece179224d4eaff56,25,45),(0x59d5a0e7a8a4c134e8d1e,26,44),(0x25ba4c65bb13ddb7d688,26,50),(0x978eaabbb02daac2dd338,27,54),(0x377a7b6d252bdb2b7ddec,29,29),(0x1b14bea37622bb4166388,29,35),(0xc7e89fd4b0d9a34374ef0,29,54),(0x49f968a74456b232a5c1c,30,53),(0x71c97aeb1d34f58249032,31,44),(0x590f89f46801cc92c9194,31,47),(0xa3c59ca62ccb8bce81df4,31,51),(0xb0bf74a29af5faf9207b2,31,54),(0xc9c91717c1a25a1adc2b8,32,36),(0x23b7f41d7a5807b12e1e4,32,47),(0x135675537e0a985f83aefc,33,51),(0x28dd382cda15d470e7488,34,43),(0x6c5636c6db0210657766,36,38),(0x236ec2933676b7f655b0c,36,42),(0x80bde900588a3c85c10f3a,36,47),(0x63458745ed5e3060fb552,38,45),(0x19707df4984f3a597edc,38,47),(0xb172894cbb47d1483225,38,52),(0x1dcc87b06864bbbe2c6eb5,39,39),(0x1089699535cb2651293ef,40,44),(0x2973398430f6cdac257e1,40,45),(0x29b78d295035df274dde,40,47),(0x34bfc7723c9ac0e04cabc,40,51),(0x2b9a55a82430b24fd934,40,52),(0x7e0b4d78ba15ee4a9120,41,44),(0x3042a5557b53932431a3f,41,51),(0x310121b1bf1101a270e3,41,53),(0xef918b634db035a45369,41,54),(0x18e9cfeefb2ba75afc3f2,42,45),(0xdf3141502d738dfaa75,43,43),(0x43fbbe0f5441bba2c54da,43,45),(0x5abce9c35d02fcb669f82,47,49),(0xcdc80165237f4ffe63e96,48,54),(0x49015a8bbf0c1fc2e9c694,49,54)]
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
theorem conclusion : AffineWireTree.Solves t1181 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1181

namespace W113Vega13.C08.N1185
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1185
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1185.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x69ea43c35c6157329e,0x21011000011,[.raw 2 0x3f75ff5 31 0x136020a340a33502f192d232c032b042106200418061414111410180d551b]⟩,⟨2,0x52abe5786b0e8fb0bc,0x11011000012,[.raw 2 0x3d75ff7 37 0x1360201af3201af2f01af2c122b032a01fa241e1a1419141814136412019611501003f41b]⟩,⟨2,0x11b6d1276af865960f8,0x1120100111100,[.raw 2 0x17df55f 31 0xa340a33502f192d232c032b042106200418061414111410180d551b013602]⟩,⟨2,0x9b4f14a2a87388c850,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x84c83aabe57ad61af8,0x110110201100,[.raw 2 0x35d7f5f 36 0x2c535323202f72f0d2b012a0129012801961e01961878100a0f05ee1701330132012e06]⟩,⟨2,0xee4b7e83ff0e644c46,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x3487741242c69989a0,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x34a7085872150d8644,0x1020010000111,[.raw 2 0x1ff7fd5 30 0x12c0201b93401872f02260a200a1e5e1d1e1c0a1a0a160a111410028417]⟩,⟨2,0x7b7a75348f44080e30,0x120010001111,[.raw 2 0x37f7f55 38 0x1320202de36048d3305bc2f01e12e04bf2d04bf2c0e2b09291e2614205a1d1414460d07cf1b]⟩,⟨2,0x57aa9f3b20291b3f16,0x110010021101,[.raw 2 0x35f7f5d 11 0x1932012b01261907013302]⟩,⟨2,0x4e50c09259dbd35352,0x1001011210001,[.raw 2 0x1f75dfd 15 0x1934012b012a190701330132012f06]⟩,⟨2,0x19787592ed0bbdc6d4,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,0x77c8103c15b7c0d7f4,0x1021011010011,[.raw 2 0x1f75df5 23 0x1936192d192c012b01260a210a190a14140d4b13012f02]⟩,⟨2,0xb346183ca3d4491d46,0x121101010011,[.raw 2 0x375ddf5 30 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d2150134012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1185.length) := [(0x87f22b7c568dc7f65e,3,38),(0x2a7f782111fe36b177c,11,17),(0x4f91b6102864494c86,11,43),(0x5d4344f031ae4eef16,12,43),(0x9adc36fea498efc9fc,13,17),(0x149bdb47040b12ba10,13,24),(0x2c3cb2a6e9ee2cbaa9c,13,36),(0x229f1dc0037c4173f4,13,43),(0x4345ab40be4060a04a,13,44),(0x3397803a368b11c7148,13,50),(0xde1233b59141110f4c,14,51),(0x10e268539beb3d67fc,15,43),(0xdb1c6dc44c605049ee,15,44),(0x11e01e6648973aa3454,15,45),(0x13d959735995fb3d726,15,47),(0x4713ae12d8d7e652dc,16,16),(0x18e21c1b94d4b0cf2,16,43),(0x3a61b24e30c6e3017bc,16,44),(0x15e0c3fa21aaa91dcac,16,51),(0x33b0aca94df85ab30a8,16,52),(0x6770474a6ee7e3a854,17,17),(0x21764d9ab99fe1e2076,17,49),(0x2b01d1db037ab472f90,17,51),(0x2cb3498473ec5ef37f2,17,52),(0xc650aad8f149894d8,18,43),(0x10eb38b8c75ac044,18,53),(0x94a36f5544cedd9be4,19,51),(0x49c913006d0252764c,20,24),(0x11fad86ef99f1690ae4,20,36),(0x30b39edb2e5e3488bc,22,24),(0x1bcfb1f172be3c7b18c,22,36),(0x13e45fc8c225b241f7c,22,50),(0xe833de921e1b26ce6c,24,29),(0x20f458a451b00f3712c,24,35),(0xde55c152334fc12b2,24,38),(0x72dc9256e7852301e,24,41),(0x7f6ab05e6d0f31306,24,47),(0x1ed777973fdc3e3d46e,24,52),(0xf550b61994d31e645e,24,54),(0x486c2c8321ef885555c,25,45),(0x13a66a9be27fc18145a,25,51),(0x14786a8d3feaaeeee32,26,50),(0x404e50b7d044165610,27,29),(0x13ce04194a7d64c34ee,27,50),(0x260058cc7b53934ddc,29,29),(0x54173ae899156ea2dc2,29,49),(0x41aafc43fafee646de,29,53),(0x21ab5a1520168babd58,30,44),(0x4d7e06a8fb32a84bea,30,45),(0x388503130fad5092924,30,47),(0x1ba37be1f898c72ba28,30,50),(0xc2d99b2895f8c2918a,30,51),(0xab3320c331d1d13196,31,45),(0x506410d1b16551de2e8,31,52),(0x78392cbcbcf28dc148,32,36),(0xbae868340d480a3e40,33,44),(0x76187845a5e7616adc,36,43),(0x135637f19e335daa9f6c,36,47),(0x1ce60a0642a3752bb6a,36,52),(0x2f32b0d0385dc937cc,38,44),(0x1acdaa06b1bd7b7e99,38,47),(0x1f21324b67152329ec,38,50),(0x3ac41296af283c285,40,43),(0x1bf69bcd972ca0a98,40,44),(0x121805aefa2fb1844e,40,47),(0x29d61e91d37faf3761,41,50),(0x4b2900d615177bf71,42,45),(0xdcd01a803f16eaec,43,43),(0x4867215f6a9265b10c,43,47),(0x6467bb63d211898ff9,43,51),(0x1a5cbe74df30c870da,43,52),(0x4313c1f7156505dfb85,44,44),(0x3fcd80c131e57fdc6aa,44,49),(0x3901abab19925f140a4,44,52),(0x94a3040fe7932fb71b5,47,49),(0x6fb04272e88349d022,49,51),(0xd361b523a0a796fd6f,53,54),(0x92e5cefcb3a8220cc66,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1185 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1185

namespace W113Vega13.C08.N1186
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1186
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1186.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,87704,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013602]⟩,⟨2,7475,0x1020010000111,[.raw 2 0x1ff7fd5 30 0x12c0201b93401872f02260a200a1e5e1d1e1c0a1a0a160a111410028417]⟩,⟨2,0x447fa,0x1000120111100,[.raw 2 0x1fdf55f 27 0x19361934192c012b32240220021f081e0219161802105017013002]⟩,⟨2,5343,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,21265,0x2110010000101,[.raw 2 0x35f7fdd 14 0x1360135012c0601330132012d06]⟩,⟨2,0x35c1b,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,527,0x111021000001,[.raw 2 0x357dffd 31 0x13502283614343c3337321931142c012b14272824021a081910180210551b]⟩,⟨2,0x19f4c,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,64032,0x110010001112,[.raw 2 0x35f7f57 11 0x13202192d012b012a1907]⟩,⟨2,7754,0x110010021101,[.raw 2 0x35f7f5d 11 0x1932012b01261907013302]⟩,⟨2,13228,0x1020010101100,[.raw 2 0x1ff775f 30 0x134012f012c06012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,75235,0x121101010011,[.raw 2 0x375ddf5 30 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d2150134012f012c06]⟩,⟨2,27208,0x1001011210001,[.raw 2 0x1f75dfd 15 0x1934012b012a190701330132012f06]⟩,⟨2,50649,0x1021011010001,[.raw 2 0x1f75dfd 39 0x6a03506a03406a02d0dbd2c252b2f26322102f21d641732163215640d0fb71901330132012f06]⟩,⟨2,32504,0x1021011010011,[.raw 2 0x1f75df5 28 0x7d347d2c012b01261421321d0a190a170a1514141e0d01c817012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1186.length) := [(2970,0,0),(5265,0,1),(5277,0,2),(5212,0,3),(5839,0,4),(5174,0,5),(5200,0,6),(5241,0,7),(5145,0,8),(5148,0,9),(5264,0,10),(5250,0,11),(5240,0,12),(2652,1,1),(5331,1,2),(5428,1,3),(5342,1,4),(5403,1,5),(5397,1,6),(5345,1,7),(5396,1,8),(5395,1,9),(5312,1,10),(5374,1,11),(5332,1,12),(0x39837,1,16),(44923,1,42),(2725,2,2),(5403,2,3),(5428,2,4),(5294,2,5),(5305,2,6),(5360,2,7),(5472,2,8),(5322,2,9),(5237,2,10),(5389,2,11),(5381,2,12),(2680,3,3),(5191,3,4),(5383,3,5),(5388,3,6),(5395,3,7),(5389,3,8),(5401,3,9),(5390,3,10),(5372,3,11),(5408,3,12),(0x60978,3,32),(0x1a8e9,3,43),(0x11b2df,3,49),(0x881b3,3,52),(20057,3,54),(3117,4,4),(4985,4,5),(4981,4,6),(5220,4,7),(5386,4,8),(4941,4,9),(5093,4,10),(5383,4,11),(5315,4,12),(2761,5,5),(5550,5,6),(5380,5,7),(5326,5,8),(5557,5,9),(5523,5,10),(5375,5,11),(5365,5,12),(2780,6,6),(5403,6,7),(5301,6,8),(5546,6,9),(5516,6,10),(5330,6,11),(5412,6,12),(2685,7,7),(5428,7,8),(5420,7,9),(5335,7,10),(5405,7,11),(5339,7,12),(2746,8,8),(5346,8,9),(5302,8,10),(5418,8,11),(5445,8,12),(2781,9,9),(5556,9,10),(5368,9,11),(5405,9,12),(0x1ea9b1,9,36),(2706,10,10),(5310,10,11),(5388,10,12),(2664,11,11),(5424,11,12),(0x26001,11,44),(0x4e4aff,11,47),(0x3c01de,11,50),(2676,12,12),(61969,12,43),(7046,13,43),(0x9fc2d,14,50),(0x5f468,14,51),(0x45989,15,44),(0x3c149,16,35),(49205,16,43),(0x814e7,16,44),(0x316dc,16,46),(0x28131,16,50),(0x2a215,16,52),(9885,18,50),(0x29ebf,18,52),(0x29616,19,52),(0x24521,20,52),(0x6bff5,22,50),(1007,24,43),(0x3ded3,24,44),(0xdebe3,24,45),(0x3bed0,24,47),(1571,24,49),(0x4318c,24,52),(0xdcec7,25,45),(0x3ad4e,25,51),(0x20b32,26,53),(55373,29,36),(0x3c17c,29,39),(9924,29,43),(0x28946,29,49),(0x1c3c0,29,52),(0x2145e,30,44),(0x5b2aa,31,45),(0x2759e,31,51),(0x318a4,31,52),(0x2945e,32,45),(0x210cd,33,45),(0x143912,34,46),(0x1a689,35,48),(0x1ae33,36,43),(0x497ae4,36,47),(0x13dcd3,36,52),(89339,37,44),(0x8e6c0,37,50),(3864,37,51),(0x10e1e3,39,39),(0x40e32,39,53),(7091,40,44),(13420,41,44),(1735,41,51),(3952,43,43),(41773,43,45),(9664,43,54),(0xe652d,44,49),(0x94791,44,52),(0x348a8,45,49),(0xb4fd0,45,54),(0x69ae8,46,48),(0x15faec,46,53),(0x182e13,47,49),(0xc35b0,47,54),(0x31f2e,49,51),(0xfffc2,50,52),(0x1f212d,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(56146,![0,0,1,0,0,0,3,-3,-3,-3,0,4,4]),(990,![1,0,-16,0,-40,20,22,1,-17,20,20,-4,-4])]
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
theorem conclusion : AffineWireTree.Solves t1186 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1186

namespace W113Vega13.C08.N1187
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1187.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x25cbb,0x1020100111100,[.raw 2 0x1fdf55f 34 0x1e13502f72f02f72d03902c0f2b0128092650200a1d0a164614460d04d819013002]⟩,⟨2,49280,0x121011000011,[.raw 2 0x3775ff5 34 0x1300201e13502f72f02f72d03902c0f2b0128092650200a1d0a164614460d04d819]⟩,⟨2,0x1a570,0x1000100111102,[.raw 2 0x1fdf55f 34 0x2de3502de2f02932e02de2c102b012a781f6e181e170a1678121e1105bc19013002]⟩,⟨2,0x2675e,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x1d50d,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,36512,0x110010001112,[.raw 2 0x35f7f57 11 0x13202192d012b012a1907]⟩,⟨2,1286,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x1c386,0x110110201110,[.raw 2 0x35d7f57 17 0x5320a22041e021d021802100f0d012e02]⟩,⟨2,13615,0x1021011000011,[.raw 2 0x1f75ff5 31 0x130012d012c060a350a32322f012b142310200a1d021a0e1806100a0d4b17]⟩,⟨2,0x1a9cb,0x121101010011,[.raw 2 0x375ddf5 30 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d2150134012f012c06]⟩,⟨2,69757,0x1021011010011,[.raw 2 0x1f75df5 28 0x7d347d2c012b01261421321d0a190a170a1514141e0d01c817012f02]⟩,⟨2,60228,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,4418,0x1020010101100,[.raw 2 0x1ff775f 30 0x134012f012c06012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1187.length) := [(2744,0,0),(7523,0,1),(7502,0,2),(6572,0,3),(5486,0,4),(6567,0,5),(6509,0,6),(6550,0,7),(6518,0,8),(6534,0,9),(6595,0,10),(6673,0,11),(6639,0,12),(3007,1,1),(6061,1,2),(6355,1,3),(7547,1,4),(6364,1,5),(6340,1,6),(6331,1,7),(6367,1,8),(6337,1,9),(6312,1,10),(6298,1,11),(6320,1,12),(3036,2,2),(6296,2,3),(7550,2,4),(6305,2,5),(6407,2,6),(6380,2,7),(6392,2,8),(6378,2,9),(6333,2,10),(6149,2,11),(6163,2,12),(0x91bc3,2,45),(3290,3,3),(6528,3,4),(6585,3,5),(6631,3,6),(6608,3,7),(6598,3,8),(6634,3,9),(6595,3,10),(6605,3,11),(6607,3,12),(0x4c5cc,3,14),(0x1a5e4,3,17),(2736,4,4),(6505,4,5),(6559,4,6),(6570,4,7),(6510,4,8),(6596,4,9),(6571,4,10),(6565,4,11),(6557,4,12),(3292,5,5),(6616,5,6),(6603,5,7),(6569,5,8),(6623,5,9),(6614,5,10),(6656,5,11),(6630,5,12),(3319,6,6),(6669,6,7),(6669,6,8),(6603,6,9),(6614,6,10),(6444,6,11),(6446,6,12),(3332,7,7),(6690,7,8),(6608,7,9),(6619,7,10),(6443,7,11),(6435,7,12),(3322,8,8),(6636,8,9),(6591,8,10),(6411,8,11),(6453,8,12),(3288,9,9),(6611,9,10),(6557,9,11),(6537,9,12),(0x6dc30,9,36),(3293,10,10),(6580,10,11),(6600,10,12),(3576,11,11),(7168,11,12),(0x148393,11,53),(3564,12,12),(15317,13,44),(0x43a8d,13,50),(62422,13,53),(22070,14,45),(0x726cb,15,44),(0x189de,15,47),(64319,15,53),(32286,16,43),(20232,16,46),(0x25607,16,47),(0x4cf82,16,50),(0x32292,16,53),(0x64f9f,17,47),(0xbb775,17,53),(604,18,43),(0x6de18,18,52),(0x3e9c7,18,53),(0x22771,19,53),(74936,20,44),(24966,20,50),(0x3795d,22,50),(76274,24,29),(0x2d5bb,24,39),(4330,24,43),(0xb9f80,24,45),(0x24dd5,24,47),(51288,24,51),(0x5d9b7,24,52),(0x41315,25,44),(0x102eb5,25,45),(61836,29,29),(0x4526c,29,36),(12018,29,43),(0x6d172,29,49),(0x1eba4,30,44),(0x1b228,30,47),(0x2ad6d,30,53),(23950,31,44),(0x66b54,31,45),(0x4770f,31,52),(0x3bddf,32,45),(0x1a51b,32,50),(0x2c7a9,33,50),(44630,34,43),(0x50caf,34,48),(0x9d4f2,35,53),(69741,36,43),(0x7660d,36,44),(0x6ea37,36,46),(0x554bc7,36,47),(0x1aab32,36,52),(0xa4670,36,53),(0x53156,37,53),(0x970fa,39,39),(0xa6423,39,44),(1185,40,43),(13949,40,50),(2879,43,43),(0x188a1,43,45),(0x4bfdf,44,44),(0x18a1b,44,50),(0xd941f,44,52),(0x108a57,44,53),(79208,45,49),(0x5127b,45,50),(0x2b559,45,52),(0x9db22,47,47),(0x3ea24,47,49),(27796,47,50),(0x11951a,47,52),(0x95eb5,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(417,![7,-3,-13,0,1,3,-12,-13,-13,-4,-2,40,40]),(11747,![1,-1,-1,0,1,0,-4,1,1,2,0,-1,-1])]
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
theorem conclusion : AffineWireTree.Solves t1187 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1187

namespace W113Vega13.C08.N1189
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1189
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1189.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x29d5bd77b800bf8,0x121011000011,[.raw 2 0x3775ff5 35 0x1300201c83501c83303902f02c52d048d2c122b082632201e1864143211320f058a19]⟩,⟨2,0x9f2eb31376c688,0x110110201110,[.raw 2 0x35d7f57 17 0x5320a22041e021d021802100f0d012e02]⟩,⟨2,0x196fc3d05259dc,0x110112001110,[.raw 2 0x35d7f57 6 0x13102012e02]⟩,⟨2,0x217021e4740231c,0x110110201100,[.raw 2 0x35d7f5f 12 0x12f02070401330132012e06]⟩,⟨2,0x3df1e9f788aa82c,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x3936c523981e78,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0xf28b8bfae9c050,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,0x28260bfdf401454,0x1000100111102,[.raw 2 0x1fdf55f 31 0xf34192f1e2e0a2d192c012b4624021f0a1a06180212081132033c1b013002]⟩,⟨2,0x168247e1225038c,0x110210000111,[.raw 2 0x35f7fd5 8 0x134020704012d02]⟩,⟨2,0x10de0201e6db870,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x274f807fef9e424,0x120001011011,[.raw 2 0x37fdd75 35 0x135024b3301873001be2f5a2e192d01cd2c0f27022637251424101d101b5c1801dc1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1189.length) := [(0x2592e1bc892ea60,3,16),(0x1027a58039fc24c,3,43),(0x398b2e8bab407e80,9,36),(0x7536047ff2b32a0,11,17),(0x436436ad668e098,11,44),(0x79a2754fb0bc408,11,45),(0x493c86c5588bd10,11,51),(0x23a4eba63b6cea7c,11,52),(0x3e9c18983e4f3f98,11,53),(0xc3cbe050e6a128c,13,44),(0xdf2e4f34414a484,13,50),(0xd6dc3484ef94,15,44),(0x2bc9a069286d25a,15,47),(0xd6d78b194859b0,16,24),(0xbb63c5becf230,16,43),(0x9bf2d57daef9804,16,44),(0x5ecdb4aff871398,16,46),(0x168816d59be56048,16,47),(0x7978d65c7130714,16,50),(0x2d4a3a5f5fc88a0,17,17),(0x1c0fd9b5cc1bdc8,17,35),(0x5653ebe3aa2e8,17,43),(0x3900e558ccbb9c4,17,47),(0x78066a884461d90,17,51),(0x2438c403af66aac,17,53),(0xc7188238fdd708,18,44),(0x2bb1731055ceb98,19,44),(0x40c7a9d31eba920,19,52),(0x219fc0c8a051f0,20,36),(0x11e33294c313b8,23,24),(0x26af6519446c460,24,31),(0x580ba211ef03410,24,36),(0xae862e9d7654ebc,24,39),(0x9d7a602896103b0,24,44),(0xee5ea4853ac2acc,24,45),(0x8147f15354f2d70,24,50),(0x1580e61d485dfc0,24,53),(0x1d250a642738590,25,26),(0x2207347048a8d98,25,44),(0x7660bc2f502e028,25,45),(0x2043b972cfdd234,25,47),(0x9e99c443f27a30e,25,51),(0x71fc100ddcd06c,25,52),(0xec3b950aa7fcd4,25,53),(0x2f9006d5e37ee6c,29,48),(0x9e99f7d59ec4,30,43),(0xc53745fad26eedc,30,44),(0x16b65a9ebcdc50,30,47),(0xed0ea9f317a482,30,51),(0xddcedcd7bab358,30,53),(0xa13c7f3cc3c40d8,31,44),(0x51517039993be6c,31,47),(0x3c13f831d917fe0,31,51),(0xab0ad5d01a5fc,32,43),(0x236537f7f8d84cc,32,49),(0x115988962461bb8,35,43),(0x243157d126d3ff0,36,43),(0xeba04b5d74c5414,36,45),(0x148b03cdf953f36c,36,46),(0xc05762a4d641c8a,36,47),(0x30b97060fb133e70,36,51),(0x22a41a33101db2fc,36,53),(0x176d3b6f17e8a,38,43),(0x49b6d294ee25de,38,53),(0xda9793d9a54628c,39,48),(0x64fff97018817ea,39,49),(0x993172b879c1e,40,43),(0x13e8d9d27fc8b4,40,45),(0x1d10c8d85ee8b2,41,44),(0x50b7913b8aeae2,43,44),(0xdd06ccf719afac,43,47),(0xa7aed672366510,43,50),(0x943cf1ef3c25dc,43,53),(0x98756121e498ef2,45,48),(0x4e57f53c83ad65a,45,50),(0x19b95d14634a7d81,47,49),(0xf433c14e0618e32,48,48),(0x4571a3788059fda,48,52),(0x99080adf7106c19,49,51),(0xee2006f5c0a5c00,49,53),(0x1129dd9ff247ec8a,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1189 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1189

namespace W113Vega13.C08.N1194
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1194
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1194.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x933f58653d8517b80cb2,0x1021011010011,[.raw 2 0x1f75df5 35 0x1fa3902933601962d048d2c012b052801962710266e1d64190a15140d05bc19012f02]⟩,⟨2,0x151255ad5a2758145d972,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13702013002]⟩,⟨2,0x1b25e85c5de614de6caf4,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,0xabbce5f82cf23915e09c,0x1001011210001,[.raw 2 0x1f75dfd 12 0x12e02070401330132012f06]⟩,⟨2,0xe487a2d266de4a223f50,0x120100111100,[.raw 2 0x37df55f 27 0x19391e2f012b0c20021d021a0a180a10020f3c130130012d012c06]⟩,⟨2,0x136978bac9208e77dec02,0x2100100111100,[.raw 2 0x37df55f 10 0x137020130012d012c06]⟩,⟨2,0x1644c61a0f83c5840621c,0x1000100111102,[.raw 2 0x1fdf55f 35 0x2c53803a93702932e03a92d02c52c202b022a02c52701961f1416141505ee17013002]⟩,⟨2,0xe2c1352a82ec448bb764,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x12e0205320a22041e021d021802100f0d]⟩,⟨2,0x187bee1f2bd8b88c1c62,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x1df8b2e3e71cd8572b922,0x121001010011,[.raw 2 0x377ddf5 12 0x13902012f012d012c020708]⟩,⟨2,0x5f3b8f6249bb8836bf86,0x110112001110,[.raw 2 0x35d7f57 6 0x13102012e02]⟩,⟨2,0x34a8201cfea225842b5c,0x112001010011,[.raw 2 0x35fddf5 10 0x1390201360135012f06]⟩,⟨2,0xafae309c813ded0644f6,0x1010010000112,[.raw 2 0x1df7fd7 27 0x12c0255380a364130372d062b221e041d081c0419041704115f17]⟩,⟨2,0x34ae99fd36e8f7ef5b78,0x1001002110001,[.raw 2 0x1f7f5fd 6 0x12e02013102]⟩,⟨2,0xf590f261f6d48c445baa,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x2d1bafdcb5d0d2f011dc2,0x110210000111,[.raw 2 0x35f7fd5 19 0xa350a340a310a30012b021b0610190f012d02]⟩,⟨2,0x199c808dad9abf0fc5794,0x110201010011,[.raw 2 0x35fddf5 12 0x13902240401360135012f06]⟩,⟨2,0xe8903cc3418f447e98a,0x110201011011,[.raw 2 0x35fdd75 12 0x1390136012f022408013502]⟩,⟨2,0x11d347e6d0a2730ddbeb4,0x110100201100,[.raw 2 0x35dff5f 26 0x12f02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x50c7e78b3fe271ed2104,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0xbd17493d6159d1cb5d62,0x110010001112,[.raw 2 0x35f7f57 11 0x13202192d012b012a1907]⟩,⟨2,0x128aa76c90fce58da4b8,0x1020010000111,[.raw 2 0x1ff7fd5 23 0x12c02643932304b2f642d012b0128141e14180a0f7d13]⟩,⟨2,0x19a5d86979459cee14ffa,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x6ff7d72f7ac7aade1da8,0x120010001111,[.raw 2 0x37f7f55 19 0x1320219331930192f192d192c012b0126190f]⟩,⟨2,0x37ded8b2bb509d74c67e,0x1001010101102,[.raw 2 0x1f7775f 16 0x13601350132012f012e0a0139022404]⟩,⟨2,0x11d24616320b8587affc,0x1001010100102,[.raw 2 0x1f777df 16 0x1350132012e0601390136012f022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1194.length) := [(0x1167f9c841478d128bef8,3,40),(0x61f48ebae1c7b762b9466,13,50),(0x48eec32e4c523c9658878,13,52),(0x477cafa044662efb50e72,13,56),(0x2dcd4d64b479afe37c4b6,14,50),(0x43cffc727085cb0244c64,14,54),(0x3fe67ab7f2da01a90fa8e,15,47),(0x4e338b66f7a45d493c26,16,43),(0x42437969c555fb88a0052,16,44),(0x661e34904570c5fb28120,16,47),(0x5eb46217de6e37bf9b5a2,16,50),(0x1fdd2d4a271b9c087328e,16,56),(0x40a4f1aad50110fe3428,17,17),(0x39eef9fba28fb3d9aef0,17,51),(0x27168faf9e0388173d0f0,17,57),(0x29b025add052b851fc24,18,43),(0x41f270ee6998acae17246,18,51),(0x26a692e018c489b3d7b4,19,35),(0x6456500fd9470d99f0636,19,51),(0x3b5d21b65213c3202c7e,19,55),(0x5a91951abc9b5f086a3a,20,44),(0xcf6f471280d1014eb844,20,53),(0x1c604ad9df12359a4d01e,21,49),(0x5765ac2d5a35f3f88f12,21,53),(0x2d511726b6dc16b6ac122,22,44),(0x15ca081e7e9fcc056b30a,22,49),(0xeebbfa9aa0bc7045c578,22,53),(0x300383bc1424cbe9cc52c,22,54),(0x7ff8ab669a8f4a7d377e,24,44),(0x3d78864e0d81dc2b6c162,24,47),(0x2bc714305c97fc709e7ee,24,48),(0x8bb60f622683aaebcf28,25,25),(0x28ba186273c8947ff2c8,25,43),(0x46b66aab945eeeafb00be,25,44),(0x1b433c8d972aefed16540,25,46),(0x2b8599cceaef6d89ea234,25,54),(0x26eb79090ecc4dce412e,26,44),(0x7cb7f9e9e694e0454042,26,54),(0xce79b282468fd9e27fc0,29,29),(0x7cd2d24025938997dfbd8,29,48),(0x1eb6b3fb3c7cd1e8ab4b2,31,57),(0x2e87e389b23dc588c40fc,32,45),(0xcd02e8c5078063736aae,32,49),(0x23f350d92431087988d66,32,51),(0x3da4e821f5dcfedb8abf8,32,52),(0x1b366465a4c2aea72a7be,32,56),(0x84d89dd00d19d5c1725e,33,49),(0x721b6e9655a778d2643cc,33,50),(0xfc25e1227a61c73b27ec,36,43),(0x128a15ee57d7c81051fd3,38,45),(0x1c5418a9835ef4885f55,38,54),(0x8a87cff23064bc438821b,39,39),(0x6d94edde274840769db3a,39,53),(0xaa3dcf5fa0cbe7bd679,40,43),(0x394309637a6c30509452,40,45),(0x41d25e5a1f2778a35afd,40,47),(0xcfe31d6f1a6059ea9f,41,43),(0x9649a9cc4fbc190232c8,41,44),(0x8a4798db275fbb61ad4,41,47),(0x992a5a51eb53ebfbe3d5,41,50),(0xa5a30c38bb41ae7ee86,43,43),(0x137e76125e2f96846c3cd,43,45),(0x1ccf48af07da52f49aaee,43,48),(0x118cc28d525cd60c81f63,43,55),(0x5e26f700d241f2a921e5d,55,55),(0xfad5396730daa7fa22b36,55,56)]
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
theorem conclusion : AffineWireTree.Solves t1194 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1194

namespace W113Vega13.C08.N1195
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1195
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1195.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x9001b7587e478c7b68a,0x111021000011,[.raw 2 0x357dff5 31 0x1300219390537053605330a31052c012b062004190a180410020f020d321b]⟩,⟨2,0x26b2ca9480f2bd03f386a,0x1000120111100,[.raw 2 0x1fdf55f 31 0x19390537053605330a31052c012b062004190a180410020f020d321b013002]⟩,⟨2,0x20e99c1901d1cb20519e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13702013002]⟩,⟨2,0x1039f1fdd135b364ed672,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,0x174136535127cf9a40f82,0x120100111100,[.raw 2 0x37df55f 29 0x14331432322f012b0c20021d021a0a1802100a0d37150130012d012c06]⟩,⟨2,0x3fc75055c971f9130952,0x2100100111100,[.raw 2 0x37df55f 10 0x137020130012d012c06]⟩,⟨2,0x12d9ea534a2c768ce2b78,0x1021011010001,[.raw 2 0x1f75dfd 19 0x1930192d192c012b0126190b01330132012f06]⟩,⟨2,0x45931ad12c283148084c,0x1000100111102,[.raw 2 0x1fdf55f 32 0x7e83904a63701af3405d52e2c2b042a02ca216e1601dc146e120c8e15013002]⟩,⟨2,0xb1910ed79f00a2ffc59c,0x1010010001112,[.raw 2 0x1df7f57 29 0x132012d012c060f39143805351430012b0820021e081d081902121915]⟩,⟨2,0x27cdd939d2fb5181b23a,0x1000010101102,[.raw 2 0x1ff775f 30 0x1390132012e06012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x31821a5c1c9cfa344526,0x110100201100,[.raw 2 0x35dff5f 26 0x12f02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x7b434602b738da08350a,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x574625ecd290394db998,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202012d02]⟩,⟨2,0x473f29f55ae04ee94d26,0x110210001101,[.raw 2 0x35f7f5d 38 0x390390196387d3601963202933002932f01962c112b01280b26461f6e1d0a1803c21b013302]⟩,⟨2,0x7843ed486b1ac9c90810,0x120010001111,[.raw 2 0x37f7f55 19 0x1320219331930192f192d192c012b0126190f]⟩,⟨2,0xb843dec1ccab87dcfb6c,0x111021010001,[.raw 2 0x357ddfd 15 0x1930012b0126190701390133013206]⟩,⟨2,0xfb3095e97b40997baf38,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013902]⟩,⟨2,0xc8b248d77bda996339be,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0xbcf51d49b3538916b44,0x110100201110,[.raw 2 0x35dff57 35 0x1330132012f0602933902933002932e152b052a152601fa2301d2196417320e089a15]⟩,⟨2,0x1568761c769e9d7b1660,0x1020010000111,[.raw 2 0x1ff7fd5 34 0x12c024b3601963001af2f01962d012b012801962332203c1d32181410140d01fa19]⟩,⟨2,0x168974471cc6ada8a2c62,0x110210000111,[.raw 2 0x35f7fd5 19 0xa350a340a310a30012b021b0610190f012d02]⟩,⟨2,0xcf21314831bca4e17344,0x1020010001111,[.raw 2 0x1ff7f55 19 0x132012d012c0619331930192f012b0126190b]⟩,⟨2,0x1f104d9300320926665a,0x120100101110,[.raw 2 0x37df757 19 0x1330132012f061930192d192c012b0126190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1195.length) := [(0x34ff4374fa68c4dd0158,1,42),(0x86ced887b1a35b9015bc,3,38),(0x2d67c7592d39ab817826e,13,54),(0x8f381289844291db41c2,13,56),(0x1de471b692e5d7d56342a,14,44),(0xda4847c55907e1d81f22,14,48),(0x5df1e104dabfc26a411c0,14,50),(0x1a57a5bd7bbc4c70db7bc,14,54),(0x5832d083df698c1b7524,16,35),(0x751a16d3f818f5e141ac,16,43),(0x3b46e70c4ec4d5d8b1b5c,16,44),(0x2a9c7e22aa79c01cfedf4,16,50),(0x3ac0caad39e5c10c356,16,56),(0x62ef4d7b3d42bbd4430a,17,45),(0x12d00fe00ca2571e63b0e,17,51),(0x15791413c6827b862d6c6,19,51),(0x7372ba272fb9b989b2fea,20,57),(0x37226b762124ea79bd0bc,21,48),(0x14084d306d70d395be970,21,54),(0xaa4b28fa65fac1e7b450,22,54),(0xcd6f026b679a0cf2aa2c,22,57),(0x61753ea61e9801228fa8,23,48),(0x2c54037985ee90cf941c,24,43),(0x12df7d6ec07a1ee8113e4,24,46),(0xf0055fc977d0491e034c,24,52),(0x18e8e9c2a5e00ab7d340a,26,51),(0x16db248db8cd14431c382,27,39),(0x2d1190aad943e5478570,28,29),(0x16caec74357ee6c3dc172,28,51),(0xb59c3f4df81b230b36e4,28,54),(0xc8f29b55df65c837bfa8,29,29),(0x8ad9ec848b9cc22ffdbc,29,31),(0x2d45b8d07d58e34fcc9c,29,32),(0x1fe09e58f064ca8e7b2,29,43),(0x2175359d8b9d83ad5dc0,29,45),(0x2a87312ed12745746f9a,30,43),(0x898c87f86b5b0c16a7d12,30,47),(0x2820828dbb11221dc4306,30,51),(0x80388109c665ff5853e4,30,52),(0x28a7a1580ec9dc27ade58,31,35),(0xb0a9ae43458d21a2d060,31,47),(0x3a7e4a3ab490782204e8,32,45),(0x259daeced51121f6baa6,35,41),(0x2277e2df41d345d6bea4,35,42),(0x14d7956e21be8b2189fcc,38,45),(0x86fb546da5c5cfcc0bf3,38,47),(0x1159c17d476c7144a9ed,38,52),(0x2de0864bf00d0ed15533,38,56),(0x7be1d9c2d69bb7c4a57b,38,57),(0x92b66f53f518f0b414e8c,39,39),(0x12b754233e9f9bfc7a8,40,43),(0xb27e9beba4e066ca2d4,40,48),(0xaead1c8b5cae136c0b07,40,50),(0xb674c2a6ea915cf2094,41,43),(0x5c7fc9903a218f5f82ac,41,47),(0x2bb430f3372c1de6b642,41,56),(0x33b4ef8766960c457906,41,57),(0x5c055d58b98ba9f04438,42,48),(0x52f5ce3c4160276b6658,42,51),(0xf9a624d4aa7d776adb5,43,43),(0x195e7425f75f6927ec79a,43,45),(0xb323c2394c3b62d90b45,43,47),(0x1074bb2f7db96fe80b587,43,48),(0x4b049bcb4eddb26b6797,43,55),(0x8b31e4eead3cf8a979c8,43,57),(0xcd4592628edf7014874b,44,44),(0x8f60c5e35f41550d7076e,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1195 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1195

namespace W113Vega13.C08.N1196
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1196.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x943d342912e16c8,0x111021000011,[.raw 2 0x357dff5 14 0x130020138013701360135012f0a]⟩,⟨2,0x8a19d6b5dab8f22,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13702013002]⟩,⟨2,0x112a004e7a92348e,0x1000120111100,[.raw 2 0x1fdf55f 14 0x138013701360135012f0a013002]⟩,⟨2,0x65456a56706a99e,0x2100100111100,[.raw 2 0x37df55f 10 0x137020130012d012c06]⟩,⟨2,0x5861c48a1cdc478,0x1000120110100,[.raw 2 0x1fdf5df 14 0x138013701350601360130012f06]⟩,⟨2,0xd62f0ef397146f6,0x1000100111102,[.raw 2 0x1fdf55f 32 0x4637193519343c2f322e692d4b2c042b0f2714241e1f181a0812019b1b013002]⟩,⟨2,0x1850cf6e6303501e,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x9037836bb339224,0x120010001111,[.raw 2 0x37f7f55 35 0x1320201af3864357d3302de2f01c82e02ac2d01c82c01290926501d1e143c0d03c219]⟩,⟨2,0x71a4e53f31a18a8,0x1021011010011,[.raw 2 0x1f75df5 25 0x19381936192d192c012b01260a1d0a150a14140d6415012f02]⟩,⟨2,0x16198cf401825e0,0x1101021011011,[.raw 2 0x177dd75 12 0x136020b0401380135012f06]⟩,⟨2,0x2170fe25ac9a8a52,0x110210000111,[.raw 2 0x35f7fd5 19 0xa350a340a310a30012b021b0610190f012d02]⟩,⟨2,0x52c7b11fbda156c,0x1020010000111,[.raw 2 0x1ff7fd5 33 0x12c02053837363c3001912f5a2d01286e2316200a1e2c1d2218160d0a0b01aa1b]⟩,⟨2,0x10b8d651e6cc9b3a,0x1001011210001,[.raw 2 0x1f75dfd 10 0x12e020704012f020104]⟩,⟨2,0x6ad913a3f510130,0x110110201110,[.raw 2 0x35d7f57 17 0x5320a22041e021d021802100f0d012e02]⟩,⟨2,0x3bf5976f9766a20,0x1101201011011,[.raw 2 0x177dd75 16 0x1360134012d020b0801380135012f06]⟩,⟨2,0x8ac2614fe53ff26,0x120100101100,[.raw 2 0x37df75f 25 0x12f0219381936192d192c012b01260a1d0a150a14140d6415]⟩,⟨2,0xbb80f49e3d242b0,0x110110201100,[.raw 2 0x35d7f5f 17 0x12f020704013601340133012e0223020b]⟩,⟨2,0x1b938ffe80a5e58,0x120100111100,[.raw 2 0x37df55f 25 0x53805370f2f0220021d021a0218020d0f110130012d012c06]⟩,⟨2,0x36d5d129c97b0ae,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x169040274f8fb41a,0x110201010011,[.raw 2 0x35fddf5 16 0x1380134012d020b0801360135012f06]⟩,⟨2,0x10eeeddff2c7338,0x110201011011,[.raw 2 0x35fdd75 16 0x13801360134012f012d020b0c013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1196.length) := [(0x1366d19f0a5b410,9,30),(0x4bfa67d5050e6072,9,49),(0x9ba2358c79189006,13,50),(0x42d72307660ca67a,13,52),(0x13ef78e2ece6166c,13,54),(0x4887050ff09982a,14,50),(0x4cb0c9fc3a382036,15,45),(0x4e93a95d4054898,15,47),(0x1f9ff5e90c6f8810,16,26),(0x73a80d61e5bea76,16,43),(0x64a49d8ab999f5b2,16,44),(0x6552bce10802130a,16,47),(0x239437ea0f4827c0,16,50),(0x1877414dbb3302dc,16,51),(0x1f48d9f39c6662a6,16,52),(0xb9af771605539c,17,49),(0x51a29415c19cdcf4,17,51),(0x220a4775338cc17c,18,35),(0x456b65b306a28e54,19,51),(0xc2c5b2a34923406,20,44),(0x1a9cb6470343da16,20,53),(0x60aa22154be330e,22,54),(0x1ed7cff334d08b6,24,44),(0x80f39e2086955772,24,47),(0x41fd3b1d3fd9471c,24,53),(0x14b209d4a378de8,25,29),(0x16c5eecd23f97dc,25,43),(0x4675394d8b93f38c,25,44),(0x18360e2dd652dec8,25,48),(0x39fedd222c4dd55a,25,54),(0x104d3bdd35512eca,27,47),(0xacbc093161e434a,27,50),(0x880295bad9844978,29,36),(0x49173fd3c548e7a,30,45),(0x4a181d490fb6e374,30,47),(0x4ade04da49fee4c,30,51),(0x4c5d84f7cd43f726,31,47),(0x1c4b7f2d7a0caaec,31,50),(0xd734e7ebd7d0b62,31,51),(0x2dd46e61e09208f8,33,50),(0x1acbe5dbb93aa7ff8,35,36),(0x15a1467b75ab11b4,36,43),(0x8515fee3a70e02f,38,44),(0xc408b143d270ef5,38,45),(0x47a78228c5d5dfe,38,54),(0x21c46b0fbc329acf,39,39),(0xc0fafc886a62a66e,39,56),(0x1065bf12f51663f,40,44),(0x1d74f2bf47c9301,40,54),(0x5cc91a76ab43cd7,41,47),(0x72e74c176ca7cb9,41,50),(0xe314ac7f80ab53,43,43),(0x177347b21a1ea433,43,45),(0x23b770abf94ac93,43,47),(0xb12f97fdb093d60,43,48),(0x28e81b4713262952,44,54),(0x7886d0b818644d85,44,56),(0x4d5c75401390bc18,45,56),(0xa739ada32b3f7abb,46,48),(0x33ce07eda0c729f9,46,56),(0x1981a228bd3f63bc,48,48),(0x47006dfd96ab6316,48,52),(0x9bd4eb3291bb6375,48,56),(0x34717f8b49cb1b10,49,49),(0x49a756442c9bab15,49,51),(0x3981808d6428479,51,52),(0x1d443075c9a80838,52,56),(0xf4711ebb023d9cc0,53,56),(0x14805a89d1eeca60,54,54),(0xafe94195f8471a8,54,56),(0x41764144e1ab9acc,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1196 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1196

namespace W113Vega13.C08.N1197
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1197
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1197.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x941270cc154b175808da,0x21011000011,[.raw 2 0x3f75ff5 29 0x137020a360a33502f192d232c032b0a200418061414111410180d5519]⟩,⟨2,0x56d83a4f952fbd6fc77e,0x1120100111100,[.raw 2 0x17df55f 29 0xa360a33502f192d232c032b0a200418061414111410180d5519013702]⟩,⟨2,0x3cef12d784d2d623846e,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x295f2dfeaef46fc8bb04,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x12f99ab22fa17078a4fc,0x110100201100,[.raw 2 0x35dff5f 26 0x12f02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x549eb4b71215d14a0c42,0x120100101100,[.raw 2 0x37df75f 23 0x12f021937192d192c012b01260a210a190a14140d4b13]⟩,⟨2,0x4dddc0bdc81304368498,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,0x254d02a4e6bf65bf29ce,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x705c1761208e9b5f22f8,0x110210000111,[.raw 2 0x35f7fd5 19 0xa350a340a310a30012b021b0610190f012d02]⟩,⟨2,0x160c009ff1584703331c,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,0x1220c358979d5c6bf834,0x1100100111102,[.raw 2 0x17df55f 29 0x535053405320f2f0f2c022b041f021a04190a120e110c102d19013702]⟩,⟨2,0x265cb3f50aa1b557c078,0x1001011210001,[.raw 2 0x1f75dfd 10 0x12e020704012f020104]⟩,⟨2,0xd807d24ed5c2e3ddf4a,0x120100111100,[.raw 2 0x37df55f 27 0x322f012b0c20021d021a0a1802100a0d280137130130012d012c06]⟩,⟨2,0x8201760551b681f3c4a,0x110010021101,[.raw 2 0x35f7f5d 11 0x1932012b01261907013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1197.length) := [(0x2eee3554a6f2b1ebee60,1,26),(0x2d0499943325d11255be,3,41),(0x101b701a46d5431542fc,11,40),(0xe7f5d5a38bf33771f6c,13,16),(0xbcee20d2c0819bc76e66,13,44),(0x998bb300506300045e02,13,49),(0x4fa95cbeb22d19695de0,13,50),(0x3e54a911f9e1c2dd6fa8,13,52),(0xddeee472685def05e3ec,13,54),(0x732b7bed0245aca054,15,43),(0xa8d0d4f4a34705e3115a,15,47),(0x501ad49af2752b1632f4,16,16),(0x660979c87a3bee1cc450,16,24),(0x134b90661a4155931916,16,43),(0x201362c589b79fcdb575c,16,44),(0x54f363f4a673cab27ac0,17,17),(0x38dd77815ea7a001f5bc,17,49),(0x15693a666e9d33946fb1a,17,51),(0x186f4cba429ba12d394,18,43),(0x54ace25cbb8a0cadaa92,19,53),(0x189ec8e44d6254305760,20,24),(0x2af1eb2c820e3e5fb06,20,50),(0x1f4700209615f8dc3e14,21,24),(0x63e57eb89cb4520815b4,21,51),(0xaec56e13b030922eda56,21,54),(0x1317567fdd4a39d43db7c,22,36),(0x5743845d284b1992ea42,22,50),(0x6b4f04baac68e91991fa,22,54),(0x186a7a36bc8207432d48,24,26),(0x6770dca2470545a8ce4,24,30),(0x47db547f591272d375a,24,38),(0x838bb66065970ac6200,24,41),(0xc1d6db4b033175de864,25,26),(0x6f4b56a0f329439ba84a,25,51),(0x46e561a4d9f8c40ef3f2,25,52),(0x1633080b266278d9e3e4,25,54),(0x15b0dbe40037188fbb19c,26,36),(0x1af02d969bce542b8c92a,26,50),(0x33b1a36e77b6eb93146a,26,53),(0x1d63510078ae3f7dd4d72,27,50),(0x4be2e8c4eda68f2154e4,27,54),(0x6726965b5090ed34968c,28,54),(0xe25f1cdab05d17977a8,29,29),(0x50f9f51dfe9c7951aed8,29,36),(0x123018b6ee2a6d46b72f4,29,49),(0x981ba82563f481be860,30,45),(0x3812e884bc1d50cece742,30,47),(0x153f00c7c45ddc00460ee,30,51),(0xf1153cf2c40cace58450,30,54),(0x5ffd44dcc3846801606,31,45),(0x15bcc4fa97b6e183f718,31,47),(0x43c86add3bcd917ef60,32,43),(0x203a206e11efee8df50da,32,44),(0x3b896965938b90da218e,32,51),(0x1f3049b8155232a5a50a6,34,53),(0x19d2162c598091545b2a,36,43),(0x68cd13a17e04b5c0c7e,38,45),(0x2c2b5670550289248921,38,47),(0x6da5b9e1c9234ee69ee,38,50),(0x9114ab2f34ad8132a12,38,52),(0x702f9588944f837b4e,40,43),(0x3acadb0073003a089e7,40,45),(0x22c01d9e6ab77c4c71b,41,43),(0x9e9ca17ad3c79362445,41,47),(0x14a72c7dbdfa539ad5eb,41,50),(0x21a99af8880e31be2834,41,52),(0x107581ae79996ad4e8af,42,51),(0x6667c6430c7326ec94,43,43),(0x287247c8dcaa4b44a453,43,45),(0x7467b8b799eb1aecdce,43,46),(0xfccd6cf478afd0d2eef,43,47),(0x6a13aec9af54c640fdab,44,44),(0x2a5b520ab9a5445e5b264,48,52),(0x1d493aa79c4011f0b7f67,48,55),(0xaad3bc3ede2a61568879,53,53),(0x56f1235f5f1cff8e1ba7e,53,55),(0x7e00cc600d3f034a4a8e,54,55),(0x24eea2d1080fb73750513,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1197 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1197

namespace W113Vega13.C08.N1199
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1199.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,30165,0x121011000011,[.raw 2 0x3775ff5 29 0x1300228372833282f2d2d552c022b12200e18041402111010020f5a19]⟩,⟨2,37382,0x1021011000011,[.raw 2 0x1f75ff5 27 0x130012d012c06322f012b0c20021d021a0a1802100a0d28013713]⟩,⟨2,0x24360,0x110110201110,[.raw 2 0x35d7f57 17 0x5320a22041e021d021802100f0d012e02]⟩,⟨2,15062,0x1001011210001,[.raw 2 0x1f75dfd 10 0x12e020704012f020104]⟩,⟨2,68972,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,79534,0x1021011010011,[.raw 2 0x1f75df5 25 0x19371931192d322c012b01260a1d14190a140a0d4b15012f02]⟩,⟨2,3257,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x451e1,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,75896,0x1000100111102,[.raw 2 0x1fdf55f 31 0x53505340a32142f0a2e192d142c012b2824021f081a02120611281b013002]⟩,⟨2,61681,0x121001011011,[.raw 2 0x377dd75 14 0x1370201040136012d012c020708]⟩,⟨2,47903,0x120100111100,[.raw 2 0x37df55f 27 0x322f012b0c20021d021a0a1802100a0d280137130130012d012c06]⟩,⟨2,97794,0x110201011001,[.raw 2 0x35fdd7d 10 0x1370224040135020104]⟩,⟨2,50930,0x112001011011,[.raw 2 0x35fdd75 8 0x137020104013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1199.length) := [(8775,0,0),(16414,0,1),(15401,0,2),(15531,0,3),(17613,0,4),(16443,0,5),(17034,0,6),(16592,0,7),(15848,0,8),(17388,0,9),(15915,0,10),(16191,0,11),(17323,0,12),(8240,1,1),(16707,1,2),(16779,1,3),(16359,1,4),(16561,1,5),(16704,1,6),(15718,1,7),(17400,1,8),(16280,1,9),(16973,1,10),(0x2cd2f3,1,11),(15653,1,12),(56728,1,44),(0x1ed905,1,49),(9028,2,2),(17844,2,3),(15652,2,4),(16589,2,5),(16401,2,6),(16900,2,7),(17180,2,8),(16037,2,9),(17283,2,10),(16731,2,11),(16145,2,12),(9139,3,3),(15274,3,4),(16727,3,5),(15573,3,6),(17356,3,7),(16930,3,8),(15959,3,9),(17297,3,10),(16529,3,11),(17143,3,12),(0x12fdde,3,24),(83562,3,43),(0x13580a,3,44),(0x6c7d3,3,49),(9044,4,4),(16396,4,5),(17379,4,6),(16783,4,7),(15379,4,8),(17459,4,9),(15622,4,10),(15746,4,11),(17296,4,12),(9054,5,5),(15837,5,6),(16593,5,7),(16425,5,8),(15752,5,9),(16411,5,10),(16905,5,11),(15826,5,12),(8896,6,6),(16456,6,7),(16488,6,8),(17196,6,9),(16375,6,10),(16089,6,11),(16153,6,12),(8293,7,7),(16781,7,8),(16442,7,9),(16848,7,10),(16674,7,11),(15375,7,12),(8716,8,8),(16399,8,9),(17201,8,10),(16505,8,11),(16704,8,12),(8603,9,9),(16397,9,10),(16249,9,11),(16519,9,12),(0xbb04b,9,49),(8586,10,10),(16624,10,11),(16681,10,12),(8546,11,11),(18409,11,12),(0x111a49,11,44),(0x471a4c,11,51),(0xc4367,11,52),(0x27cec8,11,55),(8468,12,12),(0x88792,12,50),(0x25361,13,44),(30658,13,45),(0x45c7b,13,46),(0x115327,13,50),(0xa3df2,13,52),(0x2bcb0,14,51),(0x1f3bb,15,50),(84472,16,44),(0xfe9af,16,50),(0x2df43,17,51),(0x1a513,17,54),(22379,18,43),(5201,24,24),(0x669eb,24,44),(0x503fb,24,45),(14243,25,29),(0x4ff57,25,39),(18114,25,43),(0x4814a,25,44),(0xc442c,25,45),(0x21293,25,48),(37426,25,54),(31443,29,46),(0x27cc8,30,54),(5020,31,43),(59242,31,54),(0x437a7,35,36),(0x45d6e,35,49),(0xceaf8,35,52),(0x1a01f,36,43),(0x3947e0,36,44),(0x2cddcd,36,45),(0x351106,36,47),(0xc4e6d,36,51),(0x13cce0,36,54),(0xfe324,36,55),(0x2c7f5,39,48),(5865,43,45),(44647,43,48),(280,43,52),(9821,43,53),(0x234f96,44,48),(0x4ea39,44,51),(0x88cbb,44,53),(0x1b7264,45,48),(0xf0789,45,49),(0x3100f,47,54),(0x106ea9,48,48),(0x9468b,48,49),(0xff0d9,49,52),(55820,49,55),(0x274089,50,54),(0xf16e4,50,55),(0x754cc,51,52),(0xe68b9,51,53),(0x55d7a,52,55),(0x5822b,53,54),(0x35b59,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(776,![8,4,-14,2,-2,0,-18,-17,-4,-5,-3,35,40]),(583,![18,-5,-40,3,-24,-4,-25,9,25,16,12,-16,-6]),(201,![3,-5,-9,-3,4,40,-17,6,-16,-14,-12,-1,-11]),(24907,![1,-4,1,4,2,-2,-2,2,-3,1,0,-2,2]),(84,![8,-38,11,40,18,-17,-19,24,-25,7,-1,-16,19]),(867,![10,-33,-4,15,17,-7,-1,-28,13,-4,6,33,-40]),(636,![33,-8,-33,-40,40,-13,24,-6,-23,24,-20,-11,4])]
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
theorem conclusion : AffineWireTree.Solves t1199 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1199

namespace W113Vega13.C08.N1200
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1200.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1e9aafbdd30882a1e8,0x111021000011,[.raw 2 0x357dff5 15 0x1300219371932192d012b0126190b]⟩,⟨2,0x9d900b3e506d00c3e8,0x1000120111100,[.raw 2 0x1fdf55f 15 0x19371932192d012b0126190b013002]⟩,⟨2,0x16e1b570e411932eac,0x1000100111102,[.raw 2 0x1fdf55f 27 0xf37142f192d142c022b061f021a04160412081102102817013002]⟩,⟨2,0xa96e14b732ef8a948,0x111021001011,[.raw 2 0x357df75 15 0x1320130012d061937012b01261907]⟩,⟨2,0x7bdd3ba858a596b3c,0x1021011000011,[.raw 2 0x1f75ff5 27 0x130012d012c06322f012b0c20021d021a0a1802100a0d28013713]⟩,⟨2,0x8371a24f08c9214f4,0x1021011001011,[.raw 2 0x1f75f75 31 0x1320130022d012c0805376936022b1820041d041a14180210160d50016e15]⟩,⟨2,0x2d7fdb521fe12e49c0,0x1021011010011,[.raw 2 0x1f75df5 31 0x53305313230372d372c012b05270a20021d041a08180e0d14013c1b012f02]⟩,⟨2,0x1cf921abd2a75e4c48,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x3b617b72ce261b45c,0x110010200111,[.raw 2 0x35f7fd5 26 0x69366932022b022a01293223141e141a16190a0d019b15012d02]⟩,⟨2,0x31a74eef2c43780fd8,0x110210000111,[.raw 2 0x35f7fd5 19 0xa350a340a310a30012b021b0610190f012d02]⟩,⟨2,0x2c40863f905ed78e50,0x120100110100,[.raw 2 0x37df5df 31 0x5376936022b1820041d041a14180210160d50016e1501320130022d012c08]⟩,⟨2,0x1ebbd115e46cb914c0,0x1010010000112,[.raw 2 0x1df7fd7 31 0x12c021e3719324b30282f412d032b021f041e021d041a021806120e11321b]⟩,⟨2,0x45fd8ff72a10cfa648,0x1020010000111,[.raw 2 0x1ff7fd5 33 0x12c024b32019630642f01e12d012b012801962332203c1d32181410140d01fa19]⟩,⟨2,0x34b2ab166fd20b08fc,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x2e8b15bfad568cd5d8,0x120010001111,[.raw 2 0x37f7f55 27 0x1320232361930642d322c012b01260a200a1d0a190a140a0d4b17]⟩,⟨2,0x21f74dc82a34e8d2c,0x1001011210001,[.raw 2 0x1f75dfd 10 0x12e020704012f020104]⟩,⟨2,0x1372b192c238ef6c70,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,0x4954cbdb9ac2e5edc,0x110100200100,[.raw 2 0x35dffdf 29 0x136026932019b2d01280a210a1f141e1e1a3e190a160a12140d01cd17]⟩,⟨2,0x4e41125c2d6d8f0c8,0x100100111102,[.raw 2 0x37df55f 35 0x1e3719321930282f0f2d032b021f041e021d041a021806120e11321b0130012d012c06]⟩,⟨2,0x21cc0d136409d39ac,0x1000120101110,[.raw 2 0x1fdf757 15 0x1370132012d061930012b01261907]⟩,⟨2,0x165a290ec2eb8d60d4,0x111021010001,[.raw 2 0x357ddfd 15 0x1930012b0126190701370132012d06]⟩,⟨2,0x1e0203f2f2673effc4,0x111201011001,[.raw 2 0x357dd7d 17 0x193419321930322d012b0126190d013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1200.length) := [(0x859e406fa0df06dfe8,1,13),(0x7b14b23999bfff29c,1,38),(0x25539e81e278499f78,3,38),(0x60ccae85885af429c,3,40),(0xb078a6891fcac8cb50,11,16),(0x27d68c8ca62c12a540,11,43),(0x13680473c99dcfb06d8,13,35),(0x235ba7de750f557a6,13,43),(0xbda02c88ac6ebe921c,13,44),(0x1086307ae4dcf6cc9f8,13,50),(0x1292c5d1397ff10feec,13,55),(0x5e85e69845b0b6c278,14,50),(0x1f347520e7f6e85518,16,17),(0x1e11ae6fb7ddb448b6,16,43),(0x6d081de9dc5918bad4,16,55),(0x5e6a7ae5d640633c34,17,51),(0x94705491df5c2b80b4,17,55),(0x1273053e43b69a0c398,18,35),(0xf587f0362530be81c0,18,51),(0x38bacd38769554f380,20,45),(0x1baaaef6ef8d2ffd30,20,49),(0xcf42f1b431d900a640,20,55),(0xacbc8bb107ecfbfdc,22,49),(0xac4e7a2027a8a7b8e4,22,55),(0xf6296473337ffe538,24,24),(0x1017a4f882e5906208,24,43),(0x2ea5433b3309cd795c,24,44),(0xff14c410f1dafcb09c,24,45),(0x2733abbafd7b4ff1e8,24,54),(0x74f825ccb10d239010,25,44),(0x8bd4003baa427f86d0,26,55),(0xa271b9327582a6a46c,27,45),(0xc832af37cb01f16d88,27,48),(0x4470e34ffa96a5f310,28,45),(0xb560d1a1c67bfd680,29,32),(0xcea0a5aafcc6ec008,29,43),(0xacbc8bb107ecfbfdc,29,49),(0x36d75991a707db2c0,29,54),(0x315194b5fa471fadd8,29,55),(0xc95602a77fe4069f4,30,43),(0xa1f56f0b908a024cc,30,52),(0x18f2046e06b29101910,30,54),(0xf483e9d9b4faa1976c,31,47),(0xdd0cb867d9894e0364,32,51),(0xe12081fc42852575e0,33,50),(0xc0eac9b093ec456aa4,36,51),(0x4202ae6d97141edc8,38,44),(0x2eba28ad9c4629a512,38,45),(0x19c2cae8dfa9ecda06,38,47),(0x3313fe32f47a0ce0e32,39,39),(0x9f5465ec438bdb6e8c,39,48),(0x236ce8f198c4377e50,39,53),(0xcaa7c183c3ad2c26,40,43),(0x815da72a1c79d9378,40,47),(0x37b0d106967c58f8ea,40,50),(0xc398fe390c437b90,41,43),(0x20f6ab1af9ca94b262,41,45),(0x87be0773d5ec852cc,42,45),(0x3ca702d1458443308,43,43),(0x890fd6d41cf37ba292,43,45),(0x15c413aa39cad5de14,43,48),(0x37f384109cdfc86fb3,43,54),(0x1e83a3187132fe0857,43,55),(0xcba39c4cf74cd69ba0,44,44),(0x37e1e5c8983eb9d518,44,49),(0x46f0b86b1bf626529ca,46,48),(0x18c900f943bde164dac,48,48),(0x231adea23a8b60d2c3c,49,51),(0x98ba77f8b6f994a236,54,54),(0x18f48bb4ed81121563e,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t1200 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1200

namespace W113Vega13.C08.N1205
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1205
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1205.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x50c92,0x110012000111,[.raw 2 0x35f7fd5 6 0x13602012d02]⟩,⟨2,35373,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,64682,0x110012001111,[.raw 2 0x35f7f55 8 0x136020304013202]⟩,⟨2,33612,0x110110201110,[.raw 2 0x35d7f57 25 0x1935192f012b19270c1e021d0a1b021a0c1028015015012e02]⟩,⟨2,0x2c4e9,0x1020100111100,[.raw 2 0x1fdf55f 29 0xf350a320f2f192d282c012b04210a20021d0814021102102819013002]⟩,⟨2,0x1a209,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,3605,0x1020110101100,[.raw 2 0x1fd775f 33 0x323401af2f01962d02932c0328192702261e1e141932180a1002ac170133020104]⟩,⟨2,32133,0x1020110101110,[.raw 2 0x1fd7757 23 0xa2d0f2c0a270221022002190217041408102313013302]⟩,⟨2,37717,0x1121001010001,[.raw 2 0x177ddfd 8 0x133020c04012702]⟩,⟨2,7455,0x1020100110100,[.raw 2 0x1fdf5df 33 0x14355032232f692c012b0a221a20101d061a0818021402110810551b0130020304]⟩,⟨2,63624,0x121001010011,[.raw 2 0x377ddf5 33 0x133020104323401af2f01962d02932c0328192702261e1e141932180a1002ac17]⟩,⟨2,14309,0x1021011010001,[.raw 2 0x1f75dfd 17 0x1930192d192c012b0126190b012f020104]⟩,⟨2,21213,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,66881,0x1021011010011,[.raw 2 0x1f75df5 23 0x28332d312d2d282c022b101902151214140d5a13012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1205.length) := [(2391,0,0),(3608,0,1),(4204,0,2),(3666,0,3),(5004,0,4),(3265,0,5),(3909,0,6),(3229,0,7),(3285,0,8),(3365,0,9),(3421,0,10),(4299,0,11),(3969,0,12),(1996,1,1),(4019,1,2),(3986,1,3),(3660,1,4),(4011,1,5),(3949,1,6),(4034,1,7),(3996,1,8),(3966,1,9),(3986,1,10),(4013,1,11),(3975,1,12),(0x15f9a3,1,15),(0x142cd7,1,17),(0x6fbee,1,19),(0x6833d,1,23),(0x247b8,1,24),(0x7a4e7,1,26),(0x2078c,1,33),(0x173399,1,50),(1278,2,2),(3970,2,3),(2878,2,4),(4890,2,5),(3383,2,6),(4335,2,7),(4746,2,8),(4487,2,9),(4597,2,10),(2539,2,11),(3425,2,12),(1989,3,3),(3674,3,4),(3980,3,5),(3983,3,6),(4013,3,7),(3964,3,8),(3983,3,9),(4001,3,10),(4015,3,11),(3999,3,12),(0x55550,3,13),(0xe6736,3,39),(65586,3,41),(0xcb954,3,48),(0x70361,3,51),(0x12fdd1,3,52),(0xf9063,3,53),(2163,4,4),(4080,4,5),(3263,4,6),(3987,4,7),(4200,4,8),(3919,4,9),(4055,4,10),(2771,4,11),(2999,4,12),(1737,5,5),(4404,5,6),(3621,5,7),(3504,5,8),(3687,5,9),(3620,5,10),(4990,5,11),(4623,5,12),(1872,6,6),(4120,6,7),(4231,6,8),(4091,6,9),(4118,6,10),(3564,6,11),(3874,6,12),(1675,7,7),(4115,7,8),(4130,7,9),(4406,7,10),(3682,7,11),(4484,7,12),(0x84fb4,7,44),(1806,8,8),(3760,8,9),(3693,8,10),(4623,8,11),(4011,8,12),(1888,9,9),(3759,9,10),(4461,9,11),(3908,9,12),(0x4e67e,9,45),(0x18c9dc,9,48),(0x116ef1,9,49),(1789,10,10),(4590,10,11),(3834,10,12),(1360,11,11),(4000,11,12),(1789,12,12),(38789,12,43),(29661,13,43),(0x31fcc,13,44),(8541,15,43),(0x6ce6f,15,44),(2543,16,43),(0x3cd68,17,35),(0x52c69,17,47),(0x5bb1d,17,51),(0x76f05,17,53),(19996,18,43),(62594,19,50),(0x3fa99,24,35),(0x1157d7,24,44),(0x29ec3,24,45),(0x7cdcd,24,47),(51065,24,49),(50819,24,50),(30384,24,51),(0x24ccd,24,53),(1187,25,43),(0x51e2e,25,47),(50165,26,36),(0x2d3ee,26,44),(28393,26,49),(41120,26,53),(0x36125,27,51),(28811,29,46),(0x60077,30,44),(76725,31,51),(724,32,43),(0x97fa4,32,47),(0x3b8f2,34,45),(0x153eb9,35,44),(22899,36,43),(0x1ab78a,36,46),(0x3d1df0,36,47),(0x23a82,39,44),(1250,40,43),(475,43,43),(55519,43,45),(39699,43,50),(43372,43,53),(0x48e54,44,48),(0x10a1be,44,53),(56941,44,54),(0x1b44c7,45,45),(0x1adf15,45,53),(0xcb168,46,53),(0x5cf05,47,49),(0x1cd198,47,53),(87574,47,54),(0xb79df,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(302,![23,0,-40,0,-27,15,-20,7,26,9,2,-12,0]),(0x1d7fe,![1,0,-1,0,-1,1,1,-4,-1,-1,0,2,4]),(79,![15,0,-5,0,-11,6,9,-40,-9,-5,-2,18,40]),(817,![13,0,-38,0,-21,26,-15,15,19,13,15,-40,-23]),(2102,![5,0,-9,0,-4,3,3,-40,5,6,14,-10,32])]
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
theorem conclusion : AffineWireTree.Solves t1205 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1205

namespace W113Vega13.C08.N1206
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1206.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x46aef1742dfc4400c894ec,0x110211000111,[.raw 2 0x35f5fd5 11 0x1931012b012a1907013602]⟩,⟨2,0x6e40a598552db5dcc7a216,0x1002100111100,[.raw 2 0x1fdf55f 8 0x136020204013002]⟩,⟨2,0x35b6fee1c1c5d8a77d0cec,0x2001100111000,[.raw 2 0x3f5f57f 10 0x13602012c020b020606]⟩,⟨2,0x12630775dd3773f935fcd6,0x110011200111,[.raw 2 0x35f5fd5 29 0x1935312b182a08cc23142003ea1e0a1914160a1301fa0e09b015013602]⟩,⟨2,0x55835d4f281aaa04e2acfe,0x1001010210011,[.raw 2 0x1f77df5 34 0x193619353230322c022b6422041d041a221914180a130410500101a01b012f020604]⟩,⟨2,0x182f0b2ecf585c8c9e2bea,0x112011000011,[.raw 2 0x35f5ff5 8 0x130020136020204]⟩,⟨2,0x156aa29e0870fd1611a876,0x2010010001111,[.raw 2 0x3df7f55 10 0x12c0203040132020b04]⟩,⟨2,0x4c1343f9857b4eef7b6c78,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x4f4228cd3606d39709ccfa,0x1001002110001,[.raw 2 0x1f7f5fd 6 0x12e02013102]⟩,⟨2,0x2f009fa20420d5971d3636,0x1001200110001,[.raw 2 0x1f7f5fd 11 0x1936012b012a1907013102]⟩,⟨2,0x10537de506d413b207f686,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x12e021935192f012b19270c1e021d0a1b021a0c1028015015]⟩,⟨2,0x25daf23628c0c682ae7e40,0x1021011010001,[.raw 2 0x1f75dfd 17 0x1930192d192c012b0126190b012f020104]⟩,⟨2,0x278f9267fc69cea18340c8,0x110211000011,[.raw 2 0x35f5ff5 10 0x1300224040136020204]⟩,⟨2,0x25b7db7199a6a7148eaf6e,0x110211001110,[.raw 2 0x35f5f57 11 0x131021936012b012a1907]⟩,⟨2,0xd125ab98501adcd8971d4,0x120101010001,[.raw 2 0x37dddfd 16 0x13302240401360131012c022302090a]⟩,⟨2,0x48be56e8b1dbcfc0b54f0,0x120101111100,[.raw 2 0x37dd55f 30 0x12a0129012803261e2166200a1e141a0a160a1302981501360130012c06]⟩,⟨2,0xa7e05ae62e46b67c7f2d0,0x121101111000,[.raw 2 0x375d57f 19 0x5350530052d0420021d021c02140f0f012c02]⟩,⟨2,0x375b3d5d2bc774c863dcd0,0x120100111100,[.raw 2 0x37df55f 29 0x1935372f192c012b2020161d0c1a0a180a10020f6e150130012d012c06]⟩,⟨2,0x16373fa8195bb19a9bad70,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0xd9d7574661a98612e2caa,0x100101111102,[.raw 2 0x37dd55f 31 0x1af2f192e0b2b012a501f1e1e0a1a3c190a125a1101fa1501360130012c06]⟩,⟨2,0x1484965676314d5efc9ca6,0x120101111000,[.raw 2 0x37dd57f 16 0x13601330131022402230a012c020904]⟩,⟨2,0x1eeb9d9ff0ee3eff00ad56,0x1021010010001,[.raw 2 0x1f77dfd 19 0x19361930192c012b0126190b012f0206020106]⟩,⟨2,0x2d36217486a581eb7b4624,0x1011010000012,[.raw 2 0x1d77ff7 31 0x1360130012c0601af2f192e0b2b012a501f1e1e0a1a3c190a125a1101fa15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1206.length) := [(0x183cdb639db508ae681d1e,1,41),(0x1212c6c94587d5807ebe40,1,42),(0xdc8e080203052226327ac4,3,13),(0x170687072fb0f53f8f09a6,3,40),(0x149c04d9306b49aa4c147c,13,31),(0x6de4e5dcd35559dbb5316,13,43),(0x19bfbf4db55acb5e016a2e,13,44),(0x505c80bf34de7b9c29251c,13,48),(0x6896c2b8820f1bd6822c6c,14,14),(0x39e9e73fe992cfc09d704a,14,44),(0x79b7dfd7f7ab60b6367006,14,53),(0x12bde2d1be9853a3f2ef54,15,47),(0x37d346955eb5d6430e7d00,16,26),(0x59f2435459836d649becbc,16,33),(0x28a8b47cce6374e2808dc,16,43),(0x6d2e03a3527ea3708b67cc,17,17),(0x52105e39e532169405cfc8,17,19),(0x723a0c80f5e8b8c28197a,17,43),(0x1ad3476f806acc90a1670a,17,46),(0x1bd9368b30963043236b31e,17,54),(0x3d992fe1ae7a3c0c7b2970,18,25),(0xa72248684c4a1381e53f4,18,43),(0x9ab415d93173107c3f1af0,18,53),(0x7492504e32140e87a40c0,19,26),(0x32836ad97a7589f861a4c4,19,35),(0x722927162a55d11f80ca2,19,43),(0x10430b81dc5233de4b81ae,20,43),(0x5f2dd9f1ec0a08727395a,21,54),(0x19893de83b0f15999283a0,22,25),(0x372a6361837766579bb52,22,44),(0x25b8f17a107c63cc58155e,22,53),(0xd10d818b4d9af83ec7e2d6,23,54),(0x1719597725b8a29a9e4ca8,24,24),(0x12e566b0033f8aa86839020,24,39),(0x3caae9cfcd516687382c8,24,43),(0x52d27da29806a48d9fbb0c,24,47),(0x1927d442f49e6c55aec084,25,25),(0x325fd34ec75332d80bee40,25,29),(0x84fa8975bf46862f6ef598,25,51),(0x16af57469e330d2c3614fe2,26,44),(0x955b33ebabaac26b9b9ca6,26,53),(0x372a6361837766579bb52,27,39),(0x34761c67ee761906e7be10,27,48),(0x2db650636c2f831ef84d62,27,50),(0x2b51b64d8c0287ec46b5ee,28,49),(0x2ec41fd8707f2cb721311c,29,30),(0x455c162ebff89b904f5c0c,29,31),(0x8bcf18a9a9fb3604abe96,29,43),(0x20443ad90578ba46b53e74,30,30),(0xd8b4c99f1defff637b56da,30,39),(0x5e8519a484bf1fc3d4bc78,30,47),(0x710952ed1be26f491ae584,31,49),(0x1444a142d06927ae1d93da,31,53),(0x3069f89035a0f7b6c54da4,32,32),(0x874e361b453ed4e6ec43a,32,47),(0x250ebad0c133eb40f8b6c,33,33),(0x11547da58bc9058ccbdd6a,33,43),(0x3f89acda7c7db344b29c32,33,53),(0x25dd2d900a41c06ab51bd4,35,41),(0x81a4f5e4ed5147e857272,38,46),(0x211eec1e9857cc4b50afc6,38,47),(0x10443eceda664669bf8d38,38,48),(0x3238f0a71b02d59548da2e,38,54),(0x248e60149e0cc84a9e191,40,43),(0x26c0cfa3f0c721c2e68867,40,44),(0x20eb7bc4085f7786150c82,41,48),(0xb59bbea4394898fc909b8,42,44),(0x27a85a2fc69558821e71b7,42,54),(0x19d460aabea279341eccdf,43,54)]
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
theorem conclusion : AffineWireTree.Solves t1206 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1206

namespace W113Vega13.C08.N1208
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1208.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x200a3,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013602]⟩,⟨2,0x30442,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013002]⟩,⟨2,0x1ba6f,0x110112001110,[.raw 2 0x35d7f57 6 0x13102012e02]⟩,⟨2,62639,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x34c14,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,71669,0x1121001010001,[.raw 2 0x177ddfd 8 0x133020c04012702]⟩,⟨2,48579,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,24919,0x2110010001111,[.raw 2 0x35f7f55 10 0x12c020b020306013202]⟩,⟨2,75392,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,58521,0x121001010011,[.raw 2 0x377ddf5 33 0x133020104323401af2f01962d02932c0328192702261e1e141932180a1002ac17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1208.length) := [(5391,0,0),(9497,0,1),(9443,0,2),(9521,0,3),(10938,0,4),(9383,0,5),(9679,0,6),(9505,0,7),(9234,0,8),(9521,0,9),(9468,0,10),(9505,0,11),(9445,0,12),(4909,1,1),(9833,1,2),(9845,1,3),(9502,1,4),(9843,1,5),(9832,1,6),(9834,1,7),(9872,1,8),(9796,1,9),(9842,1,10),(9866,1,11),(9846,1,12),(0x10e945,1,14),(0x3dcbd,1,17),(0x7c1cf,1,26),(0x121550,1,30),(0xa12f5,1,31),(0x6891b,1,35),(45615,1,38),(96487,1,43),(0x4b4fcd,1,48),(0x73c60,1,49),(0x22ec44,1,54),(4770,2,2),(9830,2,3),(9077,2,4),(9989,2,5),(9686,2,6),(10168,2,7),(10522,2,8),(10130,2,9),(9879,2,10),(9242,2,11),(9478,2,12),(4913,3,3),(9527,3,4),(9834,3,5),(9815,3,6),(0x35cb00,3,7),(9830,3,8),(9830,3,9),(9836,3,10),(9843,3,11),(9840,3,12),(0x94432,3,15),(0x1a3c6,3,16),(0x11e465,3,24),(0x30d7f,3,30),(0xdc1f5,3,31),(0x8c115,3,37),(0xf26b3,3,44),(0x199723,3,48),(0x20e71,3,52),(5279,4,4),(9481,4,5),(9563,4,6),(9599,4,7),(9854,4,8),(9849,4,9),(9444,4,10),(8977,4,11),(9309,4,12),(4652,5,5),(10648,5,6),(9487,5,7),(10050,5,8),(9741,5,9),(9968,5,10),(10203,5,11),(9721,5,12),(4226,6,6),(10550,6,7),(9595,6,8),(9870,6,9),(9657,6,10),(9182,6,11),(9852,6,12),(4392,7,7),(9484,7,8),(9584,7,9),(9827,7,10),(10902,7,11),(10650,7,12),(0x44809,7,47),(4350,8,8),(9392,8,9),(9799,8,10),(10938,8,11),(10692,8,12),(4750,9,9),(9823,9,10),(10298,9,11),(10082,9,12),(4916,10,10),(9893,10,11),(9949,10,12),(4188,11,11),(8844,11,12),(0x285f4,11,47),(0x2684fe,11,51),(0x9794b,11,53),(4379,12,12),(0x3834c,12,43),(0x549a5,13,44),(0x41725,13,47),(87882,15,47),(0x2219f,16,35),(44347,16,43),(0x9a3d6,16,44),(0x1ba23,16,47),(0x99490,24,44),(0x9ad61,24,48),(66374,24,52),(0x62109,24,53),(0x64cfc,25,45),(0x6a4d4,26,45),(89724,26,48),(0x230a9,26,50),(3947,26,52),(0x463f4,29,35),(57592,29,49),(0x1fc52,29,53),(0x83e07,30,47),(0x28816,31,45),(60941,31,47),(0x57d8c,31,51),(0x20719b,35,36),(16616,35,43),(0x1e8b4f,35,44),(10110,36,43),(0x70eb2,39,44),(3610,43,43),(15331,43,44),(24430,43,45),(26069,43,47),(0x223c1,43,48),(22233,43,50),(36268,43,51),(0x714aa,44,44),(0xb1ced,44,47),(0x1a47d3,44,48),(0x16bb39,44,49),(0x55843,47,49),(0x7231c,47,52),(0x11b58f,47,54),(0x1045c9,48,48),(0x86e4a,48,49),(0x5669c,48,51),(0x119d39,48,53),(0x404cc,49,51),(0x663b4,50,53),(0x554fc,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3612,![4,0,0,0,-4,2,-2,-2,3,4,-2,-3,0]),(1970,![9,0,4,0,-2,2,3,-35,-16,-1,-5,29,40]),(1183,![4,0,-6,0,-3,-27,40,-17,21,3,4,3,-11]),(419,![9,0,-23,0,-18,11,-17,18,33,18,-2,-40,-17]),(1680,![3,0,-13,0,-16,-17,12,40,-29,36,18,29,-34]),(1696,![40,0,-20,0,30,-19,7,-9,-12,1,-10,-12,-5])]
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
theorem conclusion : AffineWireTree.Solves t1208 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1208

namespace W113Vega13.C08.N1209
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1209
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1209.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x53968,0x21011000011,[.raw 2 0x3f75ff5 27 0x13602462f232d232c032b0a200418061414111410180d14015517]⟩,⟨2,25961,0x1120100111100,[.raw 2 0x17df55f 27 0x462f232d232c032b0a200418061414111410180d14015517013602]⟩,⟨2,0x23465,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x2939f,0x110112001110,[.raw 2 0x35d7f57 6 0x13102012e02]⟩,⟨2,12504,0x1001011210001,[.raw 2 0x1f75dfd 23 0x1934192f192e012b01261e190a180a0e4b11012f020104]⟩,⟨2,81038,0x1021011010011,[.raw 2 0x1f75df5 23 0x1936192d192c012b01260a210a190a14140d4b13012f02]⟩,⟨2,6724,0x1100100111102,[.raw 2 0x17df55f 32 0x1af2f01af2c0b2b012a02ac240a1f461a50125a111e1002ac0b039017013602]⟩,⟨2,36528,0x1121001010001,[.raw 2 0x177ddfd 8 0x133020c04012702]⟩,⟨2,0x2c512,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1209.length) := [(26546,0,0),(53957,0,1),(53617,0,2),(54348,0,3),(51756,0,4),(54626,0,5),(53795,0,6),(54061,0,7),(54670,0,8),(54732,0,9),(53898,0,10),(54083,0,11),(54535,0,12),(26609,1,1),(0x15ad44,1,2),(53694,1,3),(53587,1,4),(53762,1,5),(0x69a1ae,1,6),(0x22eafa,1,7),(53790,1,8),(53185,1,9),(54269,1,10),(54080,1,11),(53276,1,12),(0xc7a6a,1,13),(0x55374,1,14),(0x13098c,1,25),(0x1596a7,1,35),(16867,1,38),(6494,1,42),(0x4fc9c,1,48),(0x58b50f,1,49),(0x75ee7,1,54),(27079,2,2),(53671,2,3),(54555,2,4),(53227,2,5),(53510,2,6),(54403,2,7),(53260,2,8),(54340,2,9),(53674,2,10),(54079,2,11),(53172,2,12),(26787,3,3),(54344,3,4),(53571,3,5),(53632,3,6),(0x68676a,3,7),(53605,3,8),(53603,3,9),(53608,3,10),(0x38b875,3,11),(53567,3,12),(62972,3,17),(0x19e2bb,3,24),(0x2f0a2,3,25),(0xc4385,3,30),(0x7c0dd,3,31),(0xe66e0,3,35),(0x19ce32,3,44),(0x136b0b,3,49),(0x1bf1d8,3,52),(26441,4,4),(54051,4,5),(54109,4,6),(54528,4,7),(53830,4,8),(53675,4,9),(54605,4,10),(54666,4,11),(53738,4,12),(26951,5,5),(53987,5,6),(53096,5,7),(53914,5,8),(53236,5,9),(53413,5,10),(53084,5,11),(54205,5,12),(27212,6,6),(52910,6,7),(53838,6,8),(52214,6,9),(53913,6,10),(53198,6,11),(54236,6,12),(27068,7,7),(53164,7,8),(54100,7,9),(54126,7,10),(54523,7,11),(52435,7,12),(26998,8,8),(53525,8,9),(53423,8,10),(53221,8,11),(54109,8,12),(27528,9,9),(54079,9,10),(54831,9,11),(52197,9,12),(26670,10,10),(53485,10,11),(53822,10,12),(8753,10,43),(27050,11,11),(52987,11,12),(0x6e582,11,13),(0x3005fe,11,35),(0x3d0bb,11,49),(27192,12,12),(15746,13,43),(0x83438,13,44),(0x2506b,13,49),(76134,16,24),(55293,16,43),(0x167a28,16,44),(0xd984e,16,47),(55074,16,49),(0xf24b1,17,36),(36565,24,24),(0x28b65,24,25),(0x653de,24,36),(0x9ce12,24,44),(0xa3879,24,49),(0xa6d75,24,54),(73588,25,29),(0x21e91,25,44),(0x920b4,25,47),(0x2d3fd,29,31),(0x6c450,29,35),(0x186d2,29,36),(3371,29,43),(30846,29,54),(0x9acaa,30,44),(0x248a4,31,45),(0xba060,31,51),(8379,32,43),(1651,35,43),(0x230a5c,35,47),(0x2ddfce,36,47),(0x11cdfb,36,51),(0x20d29,39,44),(586,40,43),(2605,43,43),(0x23624,43,44),(75488,43,45),(66881,43,47),(46,43,50),(4499,43,54),(0x61996,44,45),(0x143bb1,44,48),(0x1c3ff1,44,49),(0x5a2ca,44,54),(0x4801a5,47,49),(0x898c4,47,54),(0x379ff,48,54),(15789,49,49),(28814,50,53),(0x107ede,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(30747,![4,0,-2,0,-4,1,-2,-1,2,3,-1,0,0]),(435,![40,-1,-16,0,-37,12,-22,-12,21,34,-10,-2,4]),(62462,![1,0,3,0,0,-4,3,-4,0,2,1,1,2]),(42528,![0,0,2,0,1,-2,-3,3,-2,4,0,3,-4]),(755,![3,0,-21,0,-10,19,28,-30,15,-40,-4,-28,36]),(84,![4,-40,15,0,-22,6,-18,-25,6,-34,33,23,-27])]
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
theorem conclusion : AffineWireTree.Solves t1209 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1209

namespace W113Vega13.C08.N1210
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1210.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x268bec4173a6878288,0x110110201110,[.raw 2 0x35d7f57 23 0x1930192f012b0c1e021d021a0a180c1028013713012e02]⟩,⟨2,0x1a8e697ff7451ffa8be,0x1000100111120,[.raw 2 0x1fdf55f 10 0x1340224020306013002]⟩,⟨2,0xf97aca14d6c2e4bcbe,0x1000100111102,[.raw 2 0x1fdf55f 31 0xf34192f0f2e0a2d192c012b2824081f041a06180812021114032d1b013002]⟩,⟨2,0x114d23f131dbb4507a4,0x110112001110,[.raw 2 0x35d7f57 6 0x13102012e02]⟩,⟨2,0x157f960faadf991fab6,0x121011000011,[.raw 2 0x3775ff5 29 0x130020a34192f2d2d282c012b02210820021d0614080f020d0a033719]⟩,⟨2,0x1a1c91c203676c7d4a,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x12e021930192f012b0c1e021d021a0a180c1028013713]⟩,⟨2,0x15c52ff7ef728e8b00a,0x110101021001,[.raw 2 0x35ddf7d 12 0x13302240203060134020704]⟩,⟨2,0xfcae269869b85e7f06,0x1001002110001,[.raw 2 0x1f7f5fd 6 0x12e02013102]⟩,⟨2,0x48d0e5a81a0b31c3ac,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x12e020104012f020704]⟩,⟨2,0x772b18be4ba56cb368,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x2c33a7adee3529f4ea,0x1020110101100,[.raw 2 0x1fd775f 14 0x12f012d012c0207080133020104]⟩,⟨2,0x114d839224937d54a42,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x90ba9b906ea6d9a006,0x2110010001111,[.raw 2 0x35f7f55 10 0x12c020b020306013202]⟩,⟨2,0xfa662280c1330cd4de,0x110110200110,[.raw 2 0x35d7fd7 16 0x1340130012f022402070a012e020304]⟩,⟨2,0x33944617d24b034e88,0x1020100110100,[.raw 2 0x1fdf5df 38 0x48d340fd03207b62f10822c2a2b022a03b82001d21d01e614141203a40f148f170130020304]⟩,⟨2,0xfd7a76248b5d34ca0e,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,0xb35578c66c84163840,0x1021011010011,[.raw 2 0x1f75df5 23 0x28332d312d2d282c022b101902151214140d5a13012f02]⟩,⟨2,0x11244d25c1b6eac074a,0x2010010001111,[.raw 2 0x3df7f55 10 0x12c0203040132020b04]⟩,⟨2,0x1f6410e643de939a50,0x1020010000111,[.raw 2 0x1ff7fd5 34 0x12c02019630642f01962d012b012801962332203c1d32181410140d01960301fa19]⟩,⟨2,0x467458bac8ea189298,0x121001010011,[.raw 2 0x377ddf5 14 0x133020104012f012d012c020708]⟩,⟨2,0xa83bc42ec7dc1fc616,0x1001010120110,[.raw 2 0x1f777d7 12 0x13402070401330224020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1210.length) := [(0xdc6ddfde729b2dc1e3c,3,15),(0x25f291f4b1038df2226,3,38),(0x579aae781bfa40eb2e,3,40),(0x11ebb3b864242d7306,3,41),(0x19e256bdca3bd7aaa58,11,13),(0x4569e6a565047ed4ea4,11,16),(0xd5ed5a76c92b1fb3cd8,11,18),(0x260d844df8cda3d342c,12,18),(0x15d8944e8c051cdf57e,12,43),(0x7fb7b49e8c313406406,13,44),(0x15bb9e5f77299ffbdc4,13,52),(0x4f704d300d46f4b00e2,15,47),(0xc7459b41f47d003654,15,52),(0xb85b6608c337066818,16,16),(0x80de802e4d28965936,16,43),(0x4f494b7edee3f655e80,16,44),(0x57c8fcbac87a1d6be12,16,52),(0xf7dd51b92483517a4,17,17),(0x2f71106a4fa50a29d78,17,36),(0x9f06f5b19f7888b9fc6,17,52),(0x21dad66bd24d0aaa330,18,36),(0x2dc8f95145106436ce,18,45),(0x3b85c57a23e2d2ab070,18,50),(0x1b41719e4d7f1e26776,19,52),(0x87e56d30db662fecb4,20,49),(0x566b3ba00a14b57cc9c,22,36),(0xd90a2f08cc56f94bf4,22,44),(0x58f6e847fe403431ffe,23,45),(0xb7329dbd388ac47624,24,24),(0xdf54c7101335b49ff8,24,25),(0xb85324503474bd9e0,24,30),(0x69bd6ae4b8a60e53a00,24,39),(0x29ffd2b8d3378809c0c,24,45),(0x33a75b97ddf23c03b4,25,25),(0x4f25140f988f9449eae,25,50),(0x65b3b3ee94d3b8b48fc,25,52),(0x4e7ed4e43388f97047c,26,44),(0x28d076dff66f89807c0,27,44),(0x1f3044c2f908d1adb68,27,49),(0x4f64fa87058e75e29f2,29,49),(0x2a629ea5dace1f71496,29,51),(0x6d506a093771e5dc0b8,30,44),(0x22a886c2eba4996c6b8,30,45),(0x3c5b719587d82c79254,31,45),(0x1e7fc2e00bfb27dbaa,31,51),(0x6dae90ea8f92c01acfa,31,52),(0xf61fd701e4e62888508,32,36),(0x2f72b070a25f86e7982,32,47),(0x3f18eac7c168c416,34,43),(0x161de8d01f5c6bfd7e,36,38),(0xdf2bd69ab0af08c1266,36,47),(0x3429848d417a2042c3,38,47),(0x3385c71ca859af9cd,40,43),(0x8ad631dac7011b41ca,40,44),(0x2112c14524a8c873d0,40,52),(0x23ff5d484e96135b12,41,44),(0x46c5277aa6d8acee0c,41,47),(0x11ca7c54ad29325d29,41,52),(0x48130f7404310c559e,42,50),(0xe43331883a3a294bc,43,43),(0x3110cd13112dc72f34,43,44),(0xf64fb69fc23615b3f6,43,45),(0xe08dee229d5d6ac5,43,46),(0x12d4b3c80142f017e,43,47),(0xaad2b86241904b3817,43,48),(0xd793ff63a208815901,43,50),(0x2298f32d1f5448a22f,44,48),(0x172c70bb611638e9aa6,46,50),(0x97215337a5d94b4458a,48,48),(0x1cbec324c2e2acd4903,49,49),(0x96866cad4498318120,50,50)]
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
theorem conclusion : AffineWireTree.Solves t1210 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1210

namespace W113Vega13.C08.N1211
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1211
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1211.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xb49457ae28c5c02,0x1000120111100,[.raw 2 0x1fdf55f 11 0x1933012b01261907013002]⟩,⟨2,0x34ac8570c918524,0x111021000011,[.raw 2 0x357dff5 11 0x130021933012b01261907]⟩,⟨2,0x12b039afca61154,0x1021011000011,[.raw 2 0x1f75ff5 27 0x130012d012c06322f012b0c20021d021a0a1802100a0d28013713]⟩,⟨2,0x24cf579e761416c,0x1010010000112,[.raw 2 0x1df7fd7 29 0x12c0228335f30322f322d042b061e021d021b041a0218081212114119]⟩,⟨2,0x55dd66563a06dfe,0x1000100111102,[.raw 2 0x1fdf55f 35 0x1963301912f5f2d01962c0e2b022a1421022014171416021416123c1102ac1b013002]⟩,⟨2,0x358d5c5c6743ade,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x68375ed095fb59a,0x110210001111,[.raw 2 0x35f7f55 29 0x14331430142f0f2c012b081f081d08180210020e1e0b28032819013202]⟩,⟨2,0x5380a7833f9040,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x33697c2e783a7fe,0x2010010001111,[.raw 2 0x3df7f55 10 0x12c0203040132020b04]⟩,⟨2,0x8be7a7bd8d3348,0x1020010000111,[.raw 2 0x1ff7fd5 34 0x12c02643001962f01962d012b01280196231e20141e3c1d3218280d01960301fa19]⟩,⟨2,0x32f5c79cfefbd02,0x1020010001111,[.raw 2 0x1ff7f55 23 0x12c0203040a320a30052f0a230220041d0218020f0f11]⟩,⟨2,0x40302250f45f26c,0x111021010001,[.raw 2 0x357ddfd 11 0x1930012b01261907013302]⟩,⟨2,0x10ccdbc3ab24c7a,0x1021011010011,[.raw 2 0x1f75df5 31 0x14312830412d412c012b05271e2306200a1d041a02190a18100d461b012f02]⟩,⟨2,0xe1a4e8157b53ca,0x1001011210001,[.raw 2 0x1f75dfd 10 0x12e020704012f020104]⟩,⟨2,0x32471dec70e0c10,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1211.length) := [(0xd9999aca3f68bb0,1,13),(0x154c3d9b40d3d644,1,17),(0x16a4834d8acc359c,1,18),(0x22f24cd78525b890,1,32),(0x62961e3de0b525a4,1,36),(0x5aa0ca02a73df8,1,38),(0x1730635bf33b6fc4,3,13),(0x1655ae317e5fd4d4,3,31),(0x113d2c81a29dca26,3,38),(0x1508aaddd8d5cae,3,40),(0x1cb777a709d6654,3,41),(0xd26b02960f822e,3,43),(0xdd5f223ab60ae10,9,39),(0x55edbf36a3f020e4,11,11),(0x6b011f1efcb01d4,11,16),(0x28f599f7cc8b22e4,13,35),(0x112e91e3767dba60,13,44),(0x63aa15c6a0a3d2e,13,51),(0x80e843cfcda601e,15,47),(0x1fe856987acdc3c,16,43),(0x5ed8f837cbcf552,16,44),(0x71332a8613fed40,16,51),(0xe9a061a0258922c,17,50),(0x5e95c1b1a639aea,17,51),(0x228d35e87a5f21a0,18,35),(0x6e395b4b4242,18,43),(0x6769dd9b2a75aa2,18,51),(0x1c523f20d4435d8,20,49),(0xa0981cd4cd7496c,20,51),(0x14c73d67788aadec,22,51),(0xb54194054e7bf0,24,24),(0xc5e4435ea848e0,24,39),(0x1090ad9b9d908d0,24,43),(0x4f1ffa8867db516,24,44),(0xb8ed3a16c4e262e,24,45),(0x14007d7c871e6eb0,24,47),(0x19cc47888954c38a,24,50),(0x1318c4c1360cd194,24,51),(0xcfd0f5a832a750a,26,44),(0x7322160a395fe1c,26,51),(0x1a31157596e9478,27,45),(0x13623de98aa19a6,27,47),(0x580a20abbf87a80,27,50),(0xb54194054e7bf0,29,32),(0x191efcab5308f88,29,43),(0xa9ed7ac4f994310,29,49),(0x65660c6e61c4606,29,50),(0x12c9baae022697fa,29,51),(0x58c6c364f0601c,30,43),(0xc4e3a9223f9a66a,30,44),(0x12cc8ffafe3ca07e,30,47),(0xe4c57ad8b4c488,31,35),(0x1e8e3c68db47bbc,31,47),(0x27e1d699ca8d286,32,44),(0x8f50a249519cb4a,32,47),(0x1de28ed91373d694,32,50),(0x3be7aa26c3306e4,33,35),(0x55a34c52416abc,33,43),(0x229207aba62719c,33,45),(0x1de9f5cb35775634,35,36),(0x1cc26d87323a17d0,35,44),(0x3e94e0f8cda3f618,36,47),(0x75e09bed0c4c59,38,44),(0x11315322628507e,38,47),(0x302e4f3be3cbf832,39,39),(0x4f3241ae0499f0,39,43),(0xff0226e8858689e,39,48),(0x2f8a6e3a53300e,40,43),(0x24e5b76f94088f,43,43),(0x37727ef947818a3,43,45),(0x85304281566c87,43,47),(0x202d16c4e37525e,43,51),(0x106ae250da6d1e73,44,44),(0xc43a36f57b8c194,44,49),(0x2e5ba8dc67c220d3,46,48),(0x2cb05e97e894e2ae,48,48),(0x504be137d97358,50,50)]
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
theorem conclusion : AffineWireTree.Solves t1211 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1211

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve1211 : AffineWireTree.Solves t1211 goal := N1211.conclusion
theorem solve1210 : AffineWireTree.Solves t1210 goal := N1210.conclusion
theorem solve1209 : AffineWireTree.Solves t1209 goal := N1209.conclusion
theorem solve1208 : AffineWireTree.Solves t1208 goal := N1208.conclusion
theorem solve1207 : AffineWireTree.Solves t1207 goal := AffineWireTree.combine t1207 l1207 goal solve1208 solve1209
theorem solve1206 : AffineWireTree.Solves t1206 goal := N1206.conclusion
theorem solve1205 : AffineWireTree.Solves t1205 goal := N1205.conclusion
theorem solve1204 : AffineWireTree.Solves t1204 goal := AffineWireTree.combine t1204 l1204 goal solve1205 solve1206
theorem solve1203 : AffineWireTree.Solves t1203 goal := AffineWireTree.combine t1203 l1203 goal solve1204 solve1207
theorem solve1202 : AffineWireTree.Solves t1202 goal := AffineWireTree.combine t1202 l1202 goal solve1203 solve1210
theorem solve1201 : AffineWireTree.Solves t1201 goal := AffineWireTree.combine t1201 l1201 goal solve1202 solve1211
theorem solve1200 : AffineWireTree.Solves t1200 goal := N1200.conclusion
theorem solve1199 : AffineWireTree.Solves t1199 goal := N1199.conclusion
theorem solve1198 : AffineWireTree.Solves t1198 goal := AffineWireTree.combine t1198 l1198 goal solve1199 solve1200
theorem solve1197 : AffineWireTree.Solves t1197 goal := N1197.conclusion
theorem solve1196 : AffineWireTree.Solves t1196 goal := N1196.conclusion
theorem solve1195 : AffineWireTree.Solves t1195 goal := N1195.conclusion
theorem solve1194 : AffineWireTree.Solves t1194 goal := N1194.conclusion
theorem solve1193 : AffineWireTree.Solves t1193 goal := AffineWireTree.combine t1193 l1193 goal solve1194 solve1195
theorem solve1192 : AffineWireTree.Solves t1192 goal := AffineWireTree.combine t1192 l1192 goal solve1193 solve1196
theorem solve1191 : AffineWireTree.Solves t1191 goal := AffineWireTree.combine t1191 l1191 goal solve1192 solve1197
theorem solve1190 : AffineWireTree.Solves t1190 goal := AffineWireTree.combine t1190 l1190 goal solve1191 solve1198
theorem solve1189 : AffineWireTree.Solves t1189 goal := N1189.conclusion
theorem solve1188 : AffineWireTree.Solves t1188 goal := AffineWireTree.combine t1188 l1188 goal solve1189 solve1190
theorem solve1187 : AffineWireTree.Solves t1187 goal := N1187.conclusion
theorem solve1186 : AffineWireTree.Solves t1186 goal := N1186.conclusion
theorem solve1185 : AffineWireTree.Solves t1185 goal := N1185.conclusion
theorem solve1184 : AffineWireTree.Solves t1184 goal := AffineWireTree.combine t1184 l1184 goal solve1185 solve1186
theorem solve1183 : AffineWireTree.Solves t1183 goal := AffineWireTree.combine t1183 l1183 goal solve1184 solve1187
theorem solve1182 : AffineWireTree.Solves t1182 goal := AffineWireTree.combine t1182 l1182 goal solve1183 solve1188
theorem solve1181 : AffineWireTree.Solves t1181 goal := N1181.conclusion
theorem solve1180 : AffineWireTree.Solves t1180 goal := N1180.conclusion
theorem solve1179 : AffineWireTree.Solves t1179 goal := AffineWireTree.combine t1179 l1179 goal solve1180 solve1181
theorem solve1178 : AffineWireTree.Solves t1178 goal := N1178.conclusion
theorem solve1177 : AffineWireTree.Solves t1177 goal := AffineWireTree.combine t1177 l1177 goal solve1178 solve1179
theorem solve1176 : AffineWireTree.Solves t1176 goal := N1176.conclusion
theorem solve1175 : AffineWireTree.Solves t1175 goal := N1175.conclusion
theorem solve1174 : AffineWireTree.Solves t1174 goal := N1174.conclusion
theorem solve1173 : AffineWireTree.Solves t1173 goal := AffineWireTree.combine t1173 l1173 goal solve1174 solve1175
theorem solve1172 : AffineWireTree.Solves t1172 goal := N1172.conclusion
theorem solve1171 : AffineWireTree.Solves t1171 goal := N1171.conclusion
theorem solve1170 : AffineWireTree.Solves t1170 goal := AffineWireTree.combine t1170 l1170 goal solve1171 solve1172
theorem solve1169 : AffineWireTree.Solves t1169 goal := AffineWireTree.combine t1169 l1169 goal solve1170 solve1173
theorem solve1168 : AffineWireTree.Solves t1168 goal := AffineWireTree.combine t1168 l1168 goal solve1169 solve1176
theorem solve1167 : AffineWireTree.Solves t1167 goal := AffineWireTree.combine t1167 l1167 goal solve1168 solve1177
theorem solve1166 : AffineWireTree.Solves t1166 goal := AffineWireTree.combine t1166 l1166 goal solve1167 solve1182
theorem solve1165 : AffineWireTree.Solves t1165 goal := AffineWireTree.combine t1165 l1165 goal solve1166 solve1201
theorem solve1164 : AffineWireTree.Solves t1164 goal := N1164.conclusion
theorem solve1163 : AffineWireTree.Solves t1163 goal := N1163.conclusion
theorem solve1162 : AffineWireTree.Solves t1162 goal := AffineWireTree.combine t1162 l1162 goal solve1163 solve1164
theorem solve1161 : AffineWireTree.Solves t1161 goal := AffineWireTree.combine t1161 l1161 goal solve1162 solve1165
end W113Vega13.C08

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C08 FlatVega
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 8 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = true
      rw [pair1]
      exact decide_eq_true h1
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
    have v0 : Valid t0 x := CanonicalCaseTable.valid 8 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 5255 := eval_mask w 5255 l0 (by decide +kernel)
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 5255 (by decide)
    have e1 : evalLinear l1 x = signedMass w 3207 := eval_mask w 3207 l1 (by decide +kernel)
    have v565 : Valid t565 x := by
      refine push_valid 38 t1 ⟨negLinear l1, true⟩ x v1 ?_
      change 0 < evalLinear (negLinear l1) x
      rw [evalLinear_neg, e1]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e565 : evalLinear l565 x = signedMass w 3470 := eval_mask w 3470 l565 (by decide +kernel)
    have v643 : Valid t643 x := by
      refine push_valid 38 t565 ⟨negLinear l565, true⟩ x v565 ?_
      change 0 < evalLinear (negLinear l565) x
      rw [evalLinear_neg, e565]
      exact neg_pos.mpr (hneg 3470 (by decide))
    have e643 : evalLinear l643 x = signedMass w 4819 := eval_mask w 4819 l643 (by decide +kernel)
    have v911 : Valid t911 x := by
      refine push_valid 38 t643 ⟨negLinear l643, true⟩ x v643 ?_
      change 0 < evalLinear (negLinear l643) x
      rw [evalLinear_neg, e643]
      exact neg_pos.mpr (hneg 4819 (by decide))
    have e911 : evalLinear l911 x = signedMass w 4412 := eval_mask w 4412 l911 (by decide +kernel)
    have v1161 : Valid t1161 x := by
      refine push_valid 38 t911 ⟨negLinear l911, true⟩ x v911 ?_
      change 0 < evalLinear (negLinear l911) x
      rw [evalLinear_neg, e911]
      exact neg_pos.mpr (hneg 4412 (by decide))
    exact solve1161 x (fun j => hw.nonneg _) (weights_mass w hw) v1161
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := W113Vega13.PhysicalCase.solution
