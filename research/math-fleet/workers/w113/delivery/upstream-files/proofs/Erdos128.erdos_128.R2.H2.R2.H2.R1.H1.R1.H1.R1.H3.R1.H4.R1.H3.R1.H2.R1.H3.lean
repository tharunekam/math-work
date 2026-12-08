import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
def t1212 := AffineClosure.negative t0 l0
def l1212 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t1213 := AffineClosure.positive t1212 l1212
def l1213 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t1214 := AffineClosure.positive t1213 l1213
def l1214 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1784 := AffineClosure.negative t1214 l1214
def l1784 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2012 := AffineClosure.negative t1784 l1784
def l2012 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t2013 := AffineClosure.positive t2012 l2012
def l2013 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2014 := AffineClosure.positive t2013 l2013
def l2014 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2015 := AffineClosure.positive t2014 l2014
def l2015 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,-1,1]
def t2016 := AffineClosure.positive t2015 l2015
def l2016 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t2017 := AffineClosure.positive t2016 l2016
def l2017 : Linear 13 := ![-1,1,-1,1,1,1,1,-1,-1,1,-1,-1,-1]
def t2018 := AffineClosure.positive t2017 l2017
def t2019 := AffineClosure.negative t2017 l2017
def l2019 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2020 := AffineClosure.positive t2019 l2019
def l2020 : Linear 13 := ![1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t2021 := AffineClosure.positive t2020 l2020
def l2021 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2022 := AffineClosure.positive t2021 l2021
def t2023 := AffineClosure.negative t2021 l2021
def l2023 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t2024 := AffineClosure.positive t2023 l2023
def t2025 := AffineClosure.negative t2023 l2023
def t2026 := AffineClosure.negative t2020 l2020
def t2027 := AffineClosure.negative t2019 l2019
def l2027 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2028 := AffineClosure.positive t2027 l2027
def t2029 := AffineClosure.negative t2027 l2027
def t2030 := AffineClosure.negative t2016 l2016
def l2030 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2031 := AffineClosure.positive t2030 l2030
def l2031 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t2032 := AffineClosure.positive t2031 l2031
def t2033 := AffineClosure.negative t2031 l2031
def t2034 := AffineClosure.negative t2030 l2030
def t2035 := AffineClosure.negative t2015 l2015
def l2035 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t2036 := AffineClosure.positive t2035 l2035
def t2037 := AffineClosure.negative t2035 l2035
def t2038 := AffineClosure.negative t2014 l2014
def l2038 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2039 := AffineClosure.positive t2038 l2038
def t2040 := AffineClosure.negative t2038 l2038
def l2040 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2041 := AffineClosure.positive t2040 l2040
def t2042 := AffineClosure.negative t2040 l2040
def t2043 := AffineClosure.negative t2013 l2013
def l2043 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t2044 := AffineClosure.positive t2043 l2043
def t2045 := AffineClosure.negative t2043 l2043
end W113Vega13.C08

namespace W113Vega13.C08.N2018
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2018
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2018.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x286cc56,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x5a3548f,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x4db69bc,0x100102111000,[.raw 2 0x37df57f 8 0x12f020135020c04]⟩,⟨2,0x39a5eeb,0x211011000011,[.raw 2 0x3d75ff5 8 0x13002012e020c04]⟩,⟨2,0x10ce1a06,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2fc4531,0x111021000011,[.raw 2 0x357dff5 25 0x130020534192f052e192d012b3c2402191818020f0a0e4115]⟩,⟨2,0x85239ed,0x1000110121100,[.raw 2 0x1fd775f 27 0x534192f052e192d012b3c2402191818020f0a0e41150131020904]⟩,⟨2,0x31c6966,0x11012000111,[.raw 2 0x3d77fd5 8 0x13502012f020c04]⟩,⟨2,6257,0x1011012000111,[.raw 2 0x1d77fd5 8 0x135020c04012f02]⟩,⟨2,0x3e8af32,0x110110001120,[.raw 2 0x35d7f5f 13 0x133021936012b012a320c1909]⟩,⟨2,0x7d91648,0x1011010200111,[.raw 2 0x1d77fd5 27 0x1931082b022a012602de220a1a0a1646155014460e039015012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2018.length) := [(0x51882,0,0),(0xa3016,0,1),(0xa2f8b,0,2),(0xa319c,0,3),(0xa312e,0,4),(0xa2f6b,0,5),(0xa2f61,0,6),(0xa2f2c,0,7),(0xa30cd,0,8),(0xa2f3b,0,9),(0xa3147,0,10),(0xa318e,0,11),(0xa2ecc,0,12),(0x517e7,1,1),(0xa2f75,1,2),(0xa2e14,1,3),(0xa2f8a,1,4),(0xa2fe9,1,5),(0xa3435,1,6),(0xa2fa0,1,7),(0xa3186,1,8),(0xa32d8,1,9),(0xa2e6d,1,10),(0xa32e2,1,11),(0xa333f,1,12),(0x51905,2,2),(0xa2fcb,2,3),(0xa2fb0,2,4),(0xa318c,2,5),(0xa3132,2,6),(0xa322d,2,7),(0xa2f9f,2,8),(0xa3129,2,9),(0xa2f68,2,10),(0xa2dad,2,11),(0xa3077,2,12),(0x5181d,3,3),(0xa308d,3,4),(0xa2fa5,3,5),(0xa323f,3,6),(0xa31b2,3,7),(0xa2fe3,3,8),(0xa336b,3,9),(0xa2dcf,3,10),(0xa31b2,3,11),(0xa321f,3,12),(0xe67ae52,3,47),(0x9172d9c,3,49),(0x5186d,4,4),(0xa3066,4,5),(0xa3103,4,6),(0xa2f1f,4,7),(0xa3071,4,8),(0xa2ff1,4,9),(0xa3013,4,10),(0xa3112,4,11),(0xa2fe7,4,12),(0x51905,5,5),(0xa3006,5,6),(0xa31d5,5,7),(0xa2fd8,5,8),(0xa3056,5,9),(0xa2ff2,5,10),(0xa2d33,5,11),(0xa3062,5,12),(0x5147c,6,6),(0xa30e3,6,7),(0xa2ff4,6,8),(0xa2d0e,6,9),(0xa33a8,6,10),(0xa2e11,6,11),(0xa3043,6,12),(0x518d6,7,7),(0xa2faa,7,8),(0xa2f0a,7,9),(0xa316b,7,10),(0xa2df8,7,11),(0xa2bf6,7,12),(0x51850,8,8),(0xa30bb,8,9),(0xa3077,8,10),(0xa317f,8,11),(0xa31b8,8,12),(0x515e8,9,9),(0xa3447,9,10),(0xa30a3,9,11),(0xa2b0c,9,12),(0x9a6573ea,9,36),(0x5297979d,9,54),(0x516d0,10,10),(0xa3165,10,11),(0xa33f4,10,12),(0x51af1,11,11),(0xa333e,11,12),(0x5161d,12,12),(0x4b69659,12,18),(0x13e7582a,12,22),(0xb8fe684,12,45),(0xd4d0347,12,47),(0x216a3947,12,50),(0x42f3920,12,54),(0x1109f41,13,43),(0x6993b9,13,52),(0x1b369e61,14,36),(0x164b7455,14,50),(0x139fc10c,14,52),(0x3866e3,16,43),(0x148bf4a6,17,36),(0x32f0568,17,47),(0x1e8bfb9,18,43),(0x13d7e704,18,47),(0x849bccf,18,49),(0x761145a,18,54),(0x7d4c16,19,43),(0x1a614211,20,36),(0x8abe6c,20,43),(0x188697e,20,48),(0x19468945,20,54),(0x27a8c7,21,43),(0x4c7b88e,22,24),(0x3e6806,22,29),(0x1ff5e2,22,38),(0x1ea3da,23,24),(0x28ef6fc,24,25),(0x22bd0579,24,36),(0x25392,24,43),(0x2abbd649,24,45),(0x13619b9,24,48),(0x86392c7,24,52),(0xde38805,24,54),(0x38d00d8,25,29),(0x5bd896,25,43),(0x83153d,28,43),(0x195bd5f,29,31),(0x5c17865,29,35),(0x31b365,29,42),(0x1c154ca4,29,47),(0x1860dc01,29,48),(0x123ffd4d,29,52),(0x405f7,30,43),(0x31eace42,32,36),(0x1f564c9d,34,52),(0x2003b03,36,38),(0x80f2f674,36,46),(0x563eeec7,36,51),(0x27a5b5,37,43),(0x62931eb,37,52),(0x8bac37,40,45),(0x35d21,40,50),(0x130591c,40,51),(0x7e976f,40,54),(0x6db79e,41,52),(0x1d9e9ed,43,48),(0x192b8b9,43,52),(0xf2892cc,45,52),(0x1530eef8,48,50),(0x1b0f05d6,48,52),(0xe0e8ad0,48,53),(0x2522bf6,49,52),(0x1a025ae6,51,52),(0xcb0f3f2,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6adbe43,![0,0,1,0,0,0,-4,3,0,0,0,-2,0]),(0x1fb5d,![4,-3,-7,-3,0,5,40,-30,0,-1,-5,15,5]),(0xb6868,![6,10,-20,7,1,-15,3,-22,12,-3,8,40,4]),(0x1a71e3,![12,-23,-2,17,-3,-21,21,3,0,26,-19,40,-8]),(0x6e4cc,![3,-25,1,31,-6,5,-21,40,-13,4,13,-20,-27]),(0x26213,![3,-8,1,-13,3,1,-5,22,-8,29,-19,-18,40]),(0x17709f,![34,26,12,-29,-28,-40,4,25,-9,2,31,3,-4]),(0x38edb32,![1,-3,-1,-1,0,0,4,0,0,3,-3,2,1]),(0x2851ac,![10,-25,-6,-14,-3,-5,40,3,3,28,-25,19,6]),(0xbbc58,![4,-16,1,9,-8,1,-13,40,-3,20,-4,-20,-32])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2018 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2018

namespace W113Vega13.C08.N2022
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2022
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2022.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xe21f219d9f8e05e67b4,0x211011000011,[.raw 2 0x3d75ff5 8 0x13002012e020c04]⟩,⟨2,0x2aa33d45aa1aceaf4db0,0x100102111000,[.raw 2 0x37df57f 8 0x12f020135020c04]⟩,⟨2,0x577a0fdaaffcc6fbf84,0x100101211000,[.raw 2 0x37ddd7f 27 0x12f021931082b022a012602de220a1a0a1646155014460e039015]⟩,⟨2,0x34173fae38b9d45ae24a,0x1100100111200,[.raw 2 0x17df57f 8 0x12e020c04013502]⟩,⟨2,0x2eddfe818e951b11150e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0xb01d8058a762ab1b5d8a,0x111021000011,[.raw 2 0x357dff5 25 0x130020534192f052e192d012b3c2402191818020f0a0e4115]⟩,⟨2,0x79337cb14032a0860e3c,0x100101112000,[.raw 2 0x37dd5ff 6 0x12f02013702]⟩,⟨2,0x672bc2ff6f0cbcc8676,0x1011010200111,[.raw 2 0x1d77fd5 27 0x1931082b022a012602de220a1a0a1646155014460e039015012f02]⟩,⟨2,0x5b3fb5a0cdc039750a22,0x1000120111100,[.raw 2 0x1fdf55f 25 0x534192f052e192d012b3c2402191818020f0a0e4115013002]⟩,⟨2,0x5259e63f709872368d8,0x1001110121100,[.raw 2 0x1f5775f 26 0x12a01290128032614210a1f1e1a66180a140a13029815013102]⟩,⟨2,0x201a5afd16145ac4bbc2,0x1010010001112,[.raw 2 0x1df7f57 11 0x13902192c012b012a1907]⟩,⟨2,0x67813a5ca8bbaf872a7e,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0x111b1c62aaaeab7a6e8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x2d9295a0c3c95f15f7f6,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x3f25ce662a3069fea990,0x1000110121100,[.raw 2 0x1fd775f 27 0x534192f052e192d012b3c2402191818020f0a0e41150131020904]⟩,⟨2,0x9e598d565f3592fd28e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x162cf7edc543efb81a3e,0x11012000111,[.raw 2 0x3d77fd5 8 0x13502012f020c04]⟩,⟨2,0x499b89dfd06fe9eb215c,0x110001020011,[.raw 2 0x35fdff5 26 0x13102012a01290128032614210a1f1e1a66180a140a13029815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2022.length) := [(0x4481761573030ccec6a0,12,19),(0x94040a5110778593de28,13,50),(0x22731217ffbeb092fb156,13,57),(0x59640c67cf3c735e76e8,14,14),(0x601785d1dfb80453f46,15,47),(0x5178aa17ea565911c5bc,15,50),(0x7532c3e880a2678f3ffc,16,36),(0x1b05d8ff1f9b40451ef8,16,49),(0x150488253410bdbefb004,16,57),(0xca8fb1ef653b4af6c6f6,17,50),(0x96f717404409cfab46d8,18,57),(0x56ce670dae999626d6c6,19,50),(0x1ca5bf15bc588a11c52,19,57),(0x1b75b3cf07df9d46f954,20,32),(0x23377068fee7feb1662fe,20,39),(0x2302ee3c15c98182dc72,20,43),(0xc8dfe07f7fde78943196,20,45),(0x1d4aaf08a1effb781a3e0,22,36),(0x808c5973a33f597516e,23,48),(0x65496de1323f7dbb9364,24,24),(0xa20f16351d3262c5b8a,24,42),(0xb4a53fc01293bd8dc26,24,43),(0x36973d858920be6b30c,25,42),(0x2e7a7b74c7d6162d3d2,25,43),(0xe859fa46f063e5e562c2,25,50),(0x3d4bed7cdaf109476ff8,25,54),(0x13e474941b7c10d551364,26,36),(0xf5f02836062557065e6,26,54),(0xb83d97abf7e83f3a5c06,26,57),(0x4600a4ca965a5a3e2f14,28,57),(0x601f84d13117077467f4,29,31),(0x30b1851c0ec2154f15a,29,46),(0x1d4294cc25caf48e32db4,29,47),(0x2e99feaf5acbfd1dc58c,29,51),(0x7ce6702d443afa4314c4,30,57),(0x5c41b6a617c33040f1f4,31,48),(0x235c8e094ad96ad70744,31,54),(0x30a3bb34b5325add1db6c,32,36),(0x62beefcc41c2cb9cfb8c,32,45),(0x5c841490d5c5db7a7004,32,50),(0x5cef758d237baa80a852,33,47),(0x4d01d2c223e824f14af0,33,57),(0x1090f3c9d58f3ead7b2,34,40),(0xb734613d1926f7141ec,34,43),(0x1836de9fc83301dec2da,35,40),(0x3c112d987d539b913f28,36,42),(0x55d248e4000c5235e6a8,36,43),(0x29519219b29a3b6bb3ff0,36,46),(0x4b5375df9da200686e86,38,47),(0xe4489b89482962d76b,38,50),(0x20dd84cb9f4306787a1,40,43),(0xaeea0b4a491e70353b5,40,46),(0x11d69274ce46e9ede67e,40,47),(0x1131ec65a555f1d69904,40,48),(0x12defebe07843261ed12,40,53),(0x5f562dc0712d44ac6c6,40,56),(0xb7c515f19ef83bd24a4,41,47),(0x3231e774da86b15d37,42,43),(0x74178298a761685457f,42,47),(0x240876877daeaf36d93a,42,49),(0x131570c58aa0fabd9b90,42,50),(0x256e6cb812349c12fde0,42,53),(0x20e3ac476d2fb27e676,43,43),(0x2d38258fa66973056b88,43,45),(0xd0d00b38707826896d6,43,47),(0x1538791f3e62306fca7d,43,50),(0xd5c2c308f41895d9ef66,44,57),(0xd86ef09e2c795929da17,45,45),(0x2b151fdc04acff1619813,46,57),(0x34600cb6e8f8c20d258b,48,54),(0x474bc1c8cd2be6050ade1,49,49),(0x8f4bec9fd63f1f25eda,49,50),(0x993dd1b8235a973297ec,51,54)]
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
theorem conclusion : AffineWireTree.Solves t2022 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2022

namespace W113Vega13.C08.N2024
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2024
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2024.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3ab0e9b667e2031628e8,0x100102111000,[.raw 2 0x37df57f 8 0x12f020135020c04]⟩,⟨2,0x31ceca06d4cce66fb9d2,0x1100100111200,[.raw 2 0x17df57f 8 0x12e020c04013502]⟩,⟨2,0x47e4b18db3905470b8d2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0xb157493f35d68120caa0,0x110101001210,[.raw 2 0x35ddf77 21 0x13a020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0xb6d3d65815982a05b55e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x4cdf8c50e437d6744946,0x100101112000,[.raw 2 0x37dd5ff 6 0x12f02013702]⟩,⟨2,0x1118aaf457b63840d684,0x211011000011,[.raw 2 0x3d75ff5 8 0x13002012e020c04]⟩,⟨2,0x8473899fa8d9126af198,0x111021000011,[.raw 2 0x357dff5 25 0x130020534192f052e192d012b3c2402191818020f0a0e4115]⟩,⟨2,0xee2fcfaa936c6a53540,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x136e681ce44d6413a05a,0x110001020011,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x2e25b04b1bd77c97eabe,0x111001020011,[.raw 2 0x357dff5 27 0x1310209040534192f052e192d012b3c2402191818020f0a0e4115]⟩,⟨2,0x2259e1d138ec3a40c070,0x1000110121100,[.raw 2 0x1fd775f 27 0x534192f052e192d012b3c2402191818020f0a0e41150131020904]⟩,⟨2,0x2d5e2f3939dbd19706dc,0x1000120111100,[.raw 2 0x1fdf55f 25 0x534192f052e192d012b3c2402191818020f0a0e4115013002]⟩,⟨2,0x5d4e7e1bff48660fac50,0x1010010201111,[.raw 2 0x1df7f55 25 0x193402932d092b042a1e1f0a1e321628120a1002c513013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2024.length) := [(0x127edc8a2ff32d4eb8b0,3,38),(0x7296dbd9ca6f98842b14,3,40),(0xe61b12edf80702399a28,12,13),(0x7bba3041209fd9907464,12,14),(0xc6a9d4ef1aba88ce47ac,12,16),(0x10798c0f01875a4e33e4,13,43),(0x1273287b0fd577eaf1f2,13,47),(0xf7d3ecf23b7928329a,13,54),(0x884422638f35ecfc42bc,14,14),(0x4cc842b00e9890feee28,14,18),(0xa9fc0156435112ca46f4,14,47),(0x105777f78b01cf77d30c2,14,48),(0x1018672c2db78cdc490ca,14,50),(0x907295167dbf19e22d40,14,58),(0x1312f3c2c3779c8089574,15,47),(0xbde289c91220a92a78e2,15,54),(0x2b509950acafbd9a04fa,16,43),(0xc17ff709f03b767f97ae,16,49),(0x137772b952db02c409a,16,54),(0x82dca7a2427a3f2bd1b2,17,50),(0x1b3892fa0fcf0bbc0992,18,43),(0x1c7ecb8e671c10c021202,18,58),(0x579b1930946f830fe79a,19,49),(0x2cf40acbdb293b0c2f38,20,20),(0x1ac3c8c688d24c9ab9aa,20,43),(0x514b669ac694a97029cda,20,45),(0x4f0a5717ac8acb1b5718,22,24),(0x21c4586dab5af367fca,22,40),(0x1eee4b78ee9ab5280f36,22,43),(0x1ad8a37affd676f2a4,23,43),(0x2d3847942b66aa04c90a,23,48),(0x205661410f2d0ba40050,23,54),(0x24aed5d2c1ee680077fda,23,57),(0xc92d9a8925c9153afe2,24,43),(0x14853c6175bf5a704c4,25,43),(0x7a39d30321e5891af480,25,49),(0x162705a1b6466d04b6d62,25,50),(0xc6308e57cb8f91e89cb0,25,54),(0x4622170c17a9aa80024,26,43),(0x8e631213d2413e6b8f46,26,54),(0xab960327c7b2dc42cbd8,29,36),(0x2ec8de7413062aeea2e,29,42),(0x3471ac55b3dccb96a4c0,29,45),(0x1cc1ee43ead7758bc570a,29,47),(0x9762c22d221413a1ec3e,29,52),(0x1bb9b763ff66e2a91c010,29,53),(0xa5e86b22503c354781ae,31,48),(0x745b54b3a3040af0c218,31,54),(0x1a44cea51b18953fba948,32,36),(0x908c4ffd04ddff7787b4,32,58),(0x39be69fdd2795361257a,33,47),(0x513f49a6ae8640926bb6,33,54),(0x3dd54537b51b01fc83c8,36,38),(0x2259d535cfb50a18438e,36,42),(0x29479f8a2a9f6a14cc5,38,47),(0x4bf85d55e9e430a7b7,38,48),(0x169b600b792b1cbfd48d,38,50),(0x8cc37b0ceb4e8f302e0,38,51),(0x16dba2caa2c92d6d22,40,40),(0x115abbbf0206d2007cc,40,43),(0x1f0ac81d50724238888,40,55),(0x404c36878d959490c2,40,58),(0xc68e05d34ea37e0b461,41,58),(0xdaf1848365042c415ea,42,57),(0x80fce514a7a3b391921,42,58),(0x22b05fdb55afbf0583c,43,43),(0x739e39809e51ec250f5,43,50),(0x39b5e3fecb4786805d2,43,52),(0x136d8b9d138d59e670050,45,50),(0x1aff114cdfeffd516c0cf,46,50),(0xbd7e2c718fe5c437acb2,48,52),(0x4913d149cfb62a12566f,48,53),(0x4a9507f5a91e8a8a24022,49,49),(0xb24c14876b5f7f95ec98,49,52),(0x1120f300fc6b8b5af9876,51,51),(0xc6ce2f89cddfe6f2200a,52,54),(0x685f8012a3bffd50aa9e,52,57),(0x174f541487badbc9405e,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2024 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2024

namespace W113Vega13.C08.N2025
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2025
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2025.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,33172,0x100102111000,[.raw 2 0x37df57f 8 0x12f020135020c04]⟩,⟨2,81879,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,30788,0x11012000111,[.raw 2 0x3d77fd5 8 0x13502012f020c04]⟩,⟨2,85922,0x1011012000111,[.raw 2 0x1d77fd5 8 0x135020c04012f02]⟩,⟨2,0x18889,0x1011010200111,[.raw 2 0x1d77fd5 29 0x192d082b022a012602de220a1d0a1a0a1646154614460e039017012f02]⟩,⟨2,33808,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,17224,0x100100111200,[.raw 2 0x37df57f 8 0x12e020135020c04]⟩,⟨2,0x356c3,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,54278,0x1001110121100,[.raw 2 0x1f5775f 24 0x12a0229032614210a1f1e1a66180a140a12029813013102]⟩,⟨2,2815,0x1012010001111,[.raw 2 0x1df7f55 6 0x13702013902]⟩,⟨2,27776,0x211011000011,[.raw 2 0x3d75ff5 8 0x13002012e020c04]⟩,⟨2,27603,0x110001020011,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x25b03,0x1000120111100,[.raw 2 0x1fdf55f 25 0x534192f052e192d012b3c2402191818020f0a0e4115013002]⟩,⟨2,0x1a52d,0x110121001110,[.raw 2 0x35ddf57 8 0x133020604013a02]⟩,⟨2,23236,0x110120001110,[.raw 2 0x35dff57 8 0x13302013a020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2025.length) := [(4989,0,0),(10062,0,1),(10037,0,2),(9762,0,3),(9707,0,4),(9895,0,5),(10212,0,6),(10249,0,7),(10268,0,8),(10353,0,9),(10105,0,10),(10049,0,11),(10102,0,12),(5147,1,1),(10461,1,2),(10380,1,3),(9631,1,4),(9871,1,5),(9784,1,6),(10319,1,7),(9710,1,8),(9967,1,9),(10367,1,10),(9857,1,11),(10394,1,12),(5404,2,2),(10359,2,3),(9334,2,4),(9792,2,5),(9703,2,6),(10522,2,7),(9543,2,8),(9806,2,9),(10612,2,10),(9738,2,11),(10669,2,12),(5458,3,3),(10341,3,4),(10335,3,5),(9566,3,6),(9599,3,7),(9450,3,8),(8753,3,9),(10351,3,10),(10103,3,11),(10438,3,12),(0x9f64a,3,47),(5471,4,4),(10550,4,5),(10135,4,6),(9220,4,7),(10239,4,8),(9362,4,9),(9624,4,10),(10530,4,11),(9567,4,12),(5182,5,5),(9987,5,6),(9566,5,7),(9973,5,8),(9562,5,9),(9844,5,10),(10222,5,11),(9861,5,12),(5117,6,6),(10037,6,7),(10324,6,8),(10585,6,9),(9683,6,10),(9973,6,11),(9690,6,12),(0xa9b4d,6,50),(5372,7,7),(10027,7,8),(10682,7,9),(10344,7,10),(9664,7,11),(10361,7,12),(5201,8,8),(10735,8,9),(9535,8,10),(9967,8,11),(9502,8,12),(5785,9,9),(9720,9,10),(9770,9,11),(9717,9,12),(5255,10,10),(9796,10,11),(10505,10,12),(0x6b64f,10,51),(5033,11,11),(9877,11,12),(5271,12,12),(0x18755,12,43),(0xfc244,12,47),(0x18c7b0,12,50),(89784,12,52),(0x1b5582,12,53),(0x3034b,12,56),(43083,14,50),(0x414a6,17,36),(0x3b460,17,47),(0x3c300,18,47),(36430,18,52),(0x21c76,20,51),(616,22,43),(73271,22,49),(22225,22,51),(0xac842,24,36),(0x9ae71,24,45),(0x3c3f9,24,50),(54012,24,58),(0x1b71c,25,55),(0xbfc23,29,47),(0x24ed0,29,48),(0x2457d,29,49),(0x1906a,29,51),(0x27d41,29,52),(0x3b214,29,56),(0x133dc6,32,36),(41345,32,45),(58546,32,47),(23336,34,43),(14717,35,43),(0x1fb9e1,36,46),(0x279bed,36,49),(0xd5bec,36,51),(0x57bed,36,53),(22427,37,43),(21653,37,52),(13433,38,45),(13106,38,47),(5009,38,50),(1424,40,43),(3761,42,51),(12056,42,52),(690,43,48),(51408,43,50),(64092,43,55),(32928,43,58),(0x8ce02,45,45),(0x146e85,45,50),(0xd4e86,45,55),(0x570e9,46,54),(0x32431,47,54),(0xfe5fd,47,55),(67457,48,49),(0x5e886,48,52),(0x5926c,48,53),(0x78258,49,49),(86109,49,53),(0xfdd88,49,55),(0x6aa94,50,53),(0x3340a,50,54),(0x2baeb,50,57),(0x5f493,51,54),(0xf1613,52,54),(0x94fbd,52,57),(87993,52,58),(0x3e07d,53,54),(83873,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(36450,![2,-2,0,4,-1,-3,3,3,2,4,-3,-2,-1]),(0x2c381,![1,0,0,0,0,-2,1,-1,0,1,-2,4,4]),(951,![12,-27,-3,40,-2,-7,-6,22,-25,23,-4,12,-25]),(492,![7,-7,-10,-32,-11,-10,16,13,21,40,-11,-4,-13]),(2748,![12,22,36,-2,-40,-23,-12,33,-16,9,27,-18,27])]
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
theorem conclusion : AffineWireTree.Solves t2025 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2025

namespace W113Vega13.C08.N2026
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2026
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2026.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x57726036f08ac7cff50,0x1100102111000,[.raw 2 0x17df57f 8 0x12f020c04013502]⟩,⟨2,0x91afabde3d9ae804f60,0x100101112000,[.raw 2 0x37dd5ff 6 0x12f02013702]⟩,⟨2,0x2cb62881069be41dfc,0x100102111000,[.raw 2 0x37df57f 8 0x12f020135020c04]⟩,⟨2,0x98c2fc5cc254ec9cadc,0x1100100111200,[.raw 2 0x17df57f 8 0x12e020c04013502]⟩,⟨2,0x23950fca9b6c747ae0a4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x190f02c66cbb630dbd04,0x120101010001,[.raw 2 0x37dddfd 25 0x3db380d2b072a01280a213c1f3c163c1203f411012d020904]⟩,⟨2,0x308a9a11afb33599a24c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x179d074f6b75e6b2ae08,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13702012f02]⟩,⟨2,0xd7ad18466aaa35eaf14,0x111021000011,[.raw 2 0x357dff5 30 0x130022d382d365f342d2f5a2e282d022b5a24022026195e181610029819]⟩,⟨2,0xcb40b9b4d4984b8e5de,0x110211000101,[.raw 2 0x35f5fdd 10 0x1360135012f06013202]⟩,⟨2,0x44ed4e9582eccfbc78c,0x1000120111100,[.raw 2 0x1fdf55f 30 0x2d382d365f342d2f5a2e282d022b5a24022026195e181610029819013002]⟩,⟨2,0x2f1b2fc41b82ffc730e,0x110011020101,[.raw 2 0x35f5fdd 22 0x6438062b012601c823281f0a1e2818320e7d11013202]⟩,⟨2,0xab8cf2d59ecd412388,0x1020110001111,[.raw 2 0x1fd7f55 12 0x13702240401380223020906]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2026.length) := [(0x12e6302ec3f98f1cbe8,3,40),(0x217f1d6d2f0536a2572,13,43),(0x2bfaeb8b056f7f1608aa,13,50),(0x3563bb1cf702a2ae8f00,14,14),(0x4623e4a3bc07d3fc40c0,14,18),(0x2cc9b300ee414d503c10,14,31),(0x93a14fed77ab5edbd50,14,43),(0x36ab794d4bb1eb76ca0,14,46),(0x491827235989a3456a00,14,47),(0xeca555cfbc7799fb042,14,50),(0x68094b9c699bf9cc36e,16,50),(0x4f3850128f57ca4b64b4,16,56),(0x55ad7dddd3bbe72288ac,17,47),(0xa158e1bae077f6fada8,18,25),(0x35665f39676ec8e5902,18,43),(0x66b8f81110883020519c,18,47),(0xa9e040d316e2f609950,18,51),(0x2243d205015bd505e3d4,18,52),(0xb061261afac99b14e8,19,43),(0x4feb0f59e669ac471f8,22,24),(0x5c2d01b477180909bb90,22,45),(0x2836fc73079718caf424,22,55),(0x97a4ec2241077ef97b0,23,24),(0x2fc7b41af8f4bcfd12ac,23,53),(0x1aca632b4fc9d9da820,24,25),(0x5f2b87e26b4ecf6a5288,24,36),(0x3b0719a1327a03fa58,24,40),(0x483450c31e8370c85080,24,45),(0x390b5b923de0ffc67ff0,24,48),(0x6db3ac9a4847fb9f774,24,54),(0xd4e5a1c73d4d10213e0,25,31),(0x48c2a9b00324137a85d8,25,36),(0x43d1ebfb181ba114f998,25,50),(0x2ab49851771e26261630,25,54),(0x4cc8b9cf76bef07e8,25,55),(0x3eb1e64f2f1676eb2828,25,56),(0x6c01b184c0fd6728f3b0,26,36),(0x117c8fa7c63c2ae07b66,26,50),(0x37c7af1eefc4fd703904,27,47),(0xacf986121f3f69c4c,29,43),(0x291e6486c9482823cab4,29,47),(0x21988d7df80041d3974,30,43),(0x180775e96b348159da4a,30,50),(0x217b1da34dcd17983020,30,56),(0x1fa7898f5dbab48a780,31,43),(0xa083ddc40bac7318f398,31,48),(0x11da34ce16a79e5960a,31,50),(0x31335e3b1551f9454364,31,51),(0x5dea2771ca9702e0dedc,31,56),(0xc23abab5096f85ab4af8,32,36),(0x27dc72a1d1ec5296688c,33,47),(0x29ec07c60e6cf1965758,33,50),(0x2fe937a17ffa652f11fc,34,52),(0x194da8e0b83785aba7d58,36,45),(0x23718c54d75c765859bc8,36,46),(0xc7cbd3578f804f3af3,40,43),(0xe4e25025a444e1f161e,40,47),(0x2cca783fdef50e99764,41,56),(0x12338dca0ec561a4286,42,52),(0x2c85fbcf90e392f89a6,42,53),(0x1acd57b01d3f57a9c10,42,56),(0x5c3eeb90505e9d3991,43,43),(0x74769cc907b75d0c9aa,43,46),(0x25e4cae799da547aa91,43,47),(0x90c1068401a02046f8e,43,48),(0x3ad556508ad10ac685a,43,49),(0x66bce0570d8ec614e2,45,55),(0x367bed38ebdb0faf6dca,46,52),(0x1ff9c3cda2bec4d350b0,47,54),(0x4f469a9770e5e84df1aa,47,55),(0xed63f627a2d7e970ce1a,48,53),(0x602435555a8ba388cad7,50,52),(0xc9a70579e21541d6f96,51,51),(0x572ea134899165f37efc,51,54),(0x39d8099be66bfdef06e4,52,54),(0x6a8f35e2668250ebf2c6,52,56),(0x17cfbba1a5f90d0b97e4,53,53),(0x570944cba92662991590,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2026 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2026

namespace W113Vega13.C08.N2028
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2028
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2028.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x31a38ccb560f513c2ff92,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013802]⟩,⟨2,0x78f745aa5b1e60f79588,0x1100100111200,[.raw 2 0x17df57f 8 0x12e020c04013502]⟩,⟨2,0x30f991c162d6748b6fbe7a,0x210010000111,[.raw 2 0x3df7fd5 8 0x13802012c020c04]⟩,⟨2,0xa066aa18fa2850509ad5c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x138020c04012c02]⟩,⟨2,0x67830e3497dc028471f48,0x100101211000,[.raw 2 0x37ddd7f 25 0x12f0219381932022b012a012632220a1614150a140a0e6415]⟩,⟨2,0xb0ac462a4b87265738e82,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x13024eb38e72c894052da8,0x1011010200111,[.raw 2 0x1d77fd5 25 0x19381932022b012a012632220a1614150a140a0e6415012f02]⟩,⟨2,0x206d60badcea8fc34fe6ba,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x22c953cb4a940cf0e11b94,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xfbdb6e5ab26d448658846,0x110001020011,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xfd7ad8c530528608bc548,0x1000120111100,[.raw 2 0x1fdf55f 34 0x7cf3707e834292b012a14210a1e141906b4180a170a11039a10140f109b19013002]⟩,⟨2,0x4d0909482e470368d2586,0x1110001020011,[.raw 2 0x15fdff5 29 0x131020c044b384b3501912c032b4627041e021d021c021a5e1801e615]⟩,⟨2,0x11dfa27e560f4e3434f9a,0x100101210001,[.raw 2 0x37dddfd 13 0x192f012b012a1907012d020904]⟩,⟨2,0x653bf1c40cad81d6d1c36,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x29f1fb24bd113aea63220,0x1001110121100,[.raw 2 0x1f5775f 24 0x12a0229032614210a1f1e1a66180a140a12029813013102]⟩,⟨2,0x53e59268084c3a9f1a9f2,0x110010000121,[.raw 2 0x35f7fdd 8 0x138020132020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2028.length) := [(0x31fda18252fba1e6368b0,3,40),(0x40ec454e19360a707f4808,13,52),(0x15dde8abf66fc9dfd43496,13,54),(0x29e5b7d153c62965dc276,13,56),(0xc47feefe9707c823ef33c,14,14),(0xe34a785ecabf823a37dba,14,52),(0x153497fa5a39effa1a5748,15,36),(0x1170f9f66cdebcdb87dfc,16,43),(0xc00ff5f72d9dd29399946,16,49),(0x15f44be6892011eb0f89c,16,51),(0x35fb84e6a88a7d37f44154,16,52),(0x4bb908a60056ff5c5499ce,17,50),(0x127b9f38f493cb89ae23ae,17,52),(0x270305daf5040255cd01d0,18,18),(0x183161e0865ff7fba37b80,18,29),(0x4e6275f5d3b25480d222,18,40),(0x2d479556a973e5def1207e,19,52),(0x584359eaef08a5febcdc8,20,25),(0x2af344d637463181bef154,20,39),(0xd00c947de9296c2ea2ee90,20,45),(0x13daafc7b503f0f6609edc,20,53),(0x812d7c57be5bd5717b78,20,55),(0x1b178ceca9f22ab26016a0,22,29),(0x48597b2e3e2915688a40,22,38),(0xe68f8f4c9fd0d109e6a4,22,40),(0x4c60c46fef68b65ac3020,23,43),(0x15c82072f5676d5e1dbaa2,23,53),(0x1dc36fec2b21c76e19aa4,24,31),(0x1c22977ac9e50415e0112,24,42),(0x4ad6e1c795d49204d4128e,24,55),(0x19efb18ceea7bda7eeb10,25,43),(0x15a36998a4c3525dbd347c,26,36),(0x9a1d37ab0f23ef8a449e8,26,50),(0x34c097e187c89e892a4b12,27,52),(0x1bd75787cfb45e64edbe26,27,53),(0x7eef37ccbc2b3895e0e0c,28,55),(0x28373be8d800422b9f4484,29,48),(0x5ce8e51f26b5bdd8f873cc,29,49),(0x7916211e5a978359f022e,29,52),(0x4e8c951bfb3f13ecced2ce,31,51),(0x6e53edd7229b60d0af048,32,32),(0x25729a066d3b4441f36e0,32,45),(0x345c26c113969960e8f5fa,32,47),(0xd9ca991c553546d1c3652,32,50),(0x17287c5316d1a04866be,32,55),(0x5bd01959d2fb3ea68931c,33,49),(0x1e7f643c266f78ccbec4fe,33,50),(0x57cbf11baa968fa10dbe28,33,55),(0xa99c77166a7015bd807c4,36,38),(0xc5cf376dae18ad6c44e60,36,43),(0x1e12f186a26267b5f90b3,38,46),(0x4aa46f05ccd14ab54c89f,38,47),(0x1536d81da80b82ad057a1,38,50),(0x759ef2e5b7afc4c81f054,39,39),(0x8bb15f4aee84d684a11d,40,43),(0x1b94fb75c8a6d8342bc12,40,46),(0x15a65255de616a99330cf,40,47),(0xb91786e1f6583df90d902,40,53),(0x36fd115ae2958e43cd5ca,40,56),(0x71e61ab16e1ecd37235a9,41,50),(0x84fd7d05ed58d0f6c6deb,41,51),(0x2641fb08af9779a6c63b8,42,47),(0x19278abcda3df74a6bbc5,42,48),(0x2dcdfcb5b981f5b01ad21,42,50),(0x4a67a179a19d13c82e427,42,51),(0x126a36d701d081a774200e,42,55),(0x188f6995edbff97f755afd,43,45),(0xf5ca35aa337c9527c346c,43,48),(0xcdb3b0f17d2c29e2b36bc,43,50),(0x372e6d0bc4de502a088cb,43,51),(0x3149337a0576b39173a8a,43,54),(0x81926651cdf8fa1898fc1,43,55),(0x6d460e5654c8f670160f2,43,56),(0x3cf9911e011140f5b51b6,48,53),(0x1a6d96acc2c5e3ef76175,52,56),(0x4eb928b006970312d544ac,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2028 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2028

namespace W113Vega13.C08.N2029
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2029
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2029.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x15481f154611b5a68b84,0x100102111000,[.raw 2 0x37df57f 8 0x12f020135020c04]⟩,⟨2,0xa45eb0a0a95fc703e2f4,0x110210000111,[.raw 2 0x35f7fd5 11 0x1933012b012a1907013802]⟩,⟨2,0xaa36436b1eaeb06870c4,0x1100100111200,[.raw 2 0x17df57f 8 0x12e020c04013502]⟩,⟨2,0x372cf8c8960505b15434,0x1001201111000,[.raw 2 0x1f7d57f 11 0x138021933012b012a1907]⟩,⟨2,0x32033e85e452d44d1ee4,0x1001101211000,[.raw 2 0x1f5dd7f 13 0x138021933012b012a32231909]⟩,⟨2,0xb1f6116f5dabc751035c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xbe669192dd08c8626fe,0x100101210001,[.raw 2 0x37dddfd 13 0x192f012b012a1907012d020904]⟩,⟨2,0x1c8bb36e334a1a26ef88,0x110010200111,[.raw 2 0x35f7fd5 13 0x1933012b012a32231909013802]⟩,⟨2,0x2f5e5bc44a3b6d1a450,0x100100111200,[.raw 2 0x37df57f 8 0x12e020135020c04]⟩,⟨2,0x9607142d0df757f83e38,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x369aceba3a5af82684c2,0x100101210000,[.raw 2 0x37dddff 29 0x13702022a0129012802261e210a1e1e1a0184160a140a120a0d02ca17]⟩,⟨2,0x9a5dea466061f3120f0,0x111021000011,[.raw 2 0x357dff5 34 0x1300207cf3707e834292b012a14210a1e141906b4180a170a11039a10140f109b19]⟩,⟨2,0x2565d289637e21f71a04,0x1000120111100,[.raw 2 0x1fdf55f 34 0x7cf3707e834292b012a14210a1e141906b4180a170a11039a10140f109b19013002]⟩,⟨2,0xa10865ef32ce440b704,0x1011010200111,[.raw 2 0x1d77fd5 29 0x192d082b022a012602de220a1d0a1a0a1646154614460e039017012f02]⟩,⟨2,0x353bb02edbf3f602e1b0,0x1011010201111,[.raw 2 0x1d77f55 29 0x22a0129012802261e210a1e1e1a0184160a140a120a0d02ca17013702]⟩,⟨2,0x3f760ad7ec36dad9ba8,0x1010010201111,[.raw 2 0x1df7f55 27 0x193402932d092b042a1e1f0a1e321628120a1002c5130137020904]⟩,⟨2,0xbd6ba1a0d5d36e50414,0x1011011200011,[.raw 2 0x1d75ff5 15 0x19381930192d012b012a190b012e02]⟩,⟨2,0x1090d0f02fa1aae641a4,0x110001020011,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x25dce45949ebef6a8654,0x1110001020011,[.raw 2 0x15fdff5 30 0x131020c044b354b304b2e462c032b4627041e021d021c021a5e1801e617]⟩,⟨2,0x2197bf638c11005f09c8,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x8090f20eb04e44eba8c,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x1938012b012a1907013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2029.length) := [(0xd2ab982735928de3dd0,3,38),(0x1021605b9e4f5139bf30,3,40),(0x11245923e622345800b8,13,14),(0x5bab7f035c02208c7e6,13,43),(0xbb18f3a414c3e6398318,13,49),(0x9f5e7e3ddd6644ff8fd8,14,14),(0x10bb0147d99febbf5f3c8,14,50),(0x822802d9dee78edf0ee0,14,52),(0x1c6d79c143c2ee78d64c,15,50),(0xbba90213fa40343ecf08,15,51),(0x34100123f2c305f2d2c0,16,16),(0x2efdbbc9387ad5e492f8,16,43),(0x6808240d39fe3981b40c,16,49),(0xd0bbbfa345099bcaefc0,17,47),(0x4afad352052b2892be40,17,50),(0x44f2842bcd6b0a2b4510,18,29),(0x615b1219469dd65bb150,18,49),(0xa71660f4a0ad32c7fd6,19,43),(0x1227d0c4c77bf46f1420,19,49),(0x794128aa8d8a25666118,19,50),(0xb7f8289aa3cb1c57d38,19,55),(0x26d74d7b1bf350216850,20,21),(0xc75b0ceff8d40148a678,20,22),(0x3704eb7387c4a82ded0,20,39),(0x54c6b3b064f64347d4854,20,45),(0x43c6f4300e70dcb528ec,20,53),(0x1c98ce03bd7b8fcd02b58,20,55),(0x60e55f58bdc7dc804ed0,22,29),(0x23ebfb6935d24c94b786,22,43),(0x862b5758dfbaf79f7e98,23,53),(0xb4a948382e67f7b60384,23,55),(0x58845e3ee6074f76528,24,24),(0x1e09e0d52d85c8e3e1e0,24,25),(0x1393784887d47ce771264,24,55),(0x120b6d30f730efe4d8c4,25,43),(0xd7ed5427b954dbfb45e8,25,50),(0xb91ad459f185e67eb16,26,43),(0x106667915f442e09809f4,26,51),(0xbdb59a7640a118a1a094,26,54),(0x82688a93b9e10b68fc40,29,49),(0x822802d9dee78edf0ee0,29,52),(0x1e4d342b708182bf2e0a,30,43),(0x15fc1f0407d7f68bf08d4,30,51),(0x300458795c36b146b50,31,43),(0x14b99d2c03808df322564,31,48),(0x1024fdbb58bd2df296af4,31,51),(0x53289b01a306452445e4,32,50),(0x11d1ce2fd5c7085dff864,32,55),(0x58d21b4fe6b2e6c75b8,33,43),(0x34ce9f0ce0235d86ba04,33,49),(0x1b409a6348384c151049c,33,51),(0x1504f45cb02499cc40ee8,33,55),(0xe51368e015538afbf88,36,38),(0x1045d2adb627d1fbbd16,38,47),(0x95e11f151a8d0571e00,38,50),(0xae2bceaddd03f316be0,38,51),(0x4324c9fb6733d2624612,38,56),(0x3e935d463de6a1ee1a0,40,43),(0x1802c320061adf657978,40,53),(0x5c763c8681d24a06cfa,40,54),(0xd6554ddbb027a40951,41,43),(0x3cfad22ea7df0cfcd50c,41,51),(0x2a10bc937f51b06e9e3c,42,47),(0x1ba9dffbed53aa7f1930,42,48),(0x42ec7a49da65be96f68,42,50),(0x1f08e832a5a1fb4259de,42,51),(0x4ef4f5b68d7d767d01ba,42,53),(0x370f8db6d4c65c7f98ba,42,55),(0x2d908e7512fe2ec932,43,43),(0x276e28a49008a08e8447,43,49)]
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
theorem conclusion : AffineWireTree.Solves t2029 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2029

namespace W113Vega13.C08.N2032
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2032.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x960a8e293171cf21cee,0x111021000011,[.raw 2 0x357dff5 25 0x130020534192f052e192d012b3c2402191818020f0a0e4115]⟩,⟨2,0x48467d39357e9d9f24c8,0x1000120111100,[.raw 2 0x1fdf55f 25 0x534192f052e192d012b3c2402191818020f0a0e4115013002]⟩,⟨2,0xaf396d45a7bf2878822,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f02192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,0x2156cf374fe73b7efd60,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13602012f02]⟩,⟨2,0x11394fc760d6ae644cbc,0x1200100111000,[.raw 2 0x1fdf57f 25 0x1350219373730192e012b0220021b021a0a180a150c0e3c15]⟩,⟨2,0xe660f323f59a9493372,0x1011010200111,[.raw 2 0x1d77fd5 29 0x192d082b022a012602de220a1d0a1a0a1646154614460e039017012f02]⟩,⟨2,0x331c84fa3d9a68df1416,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x25517a6b5c8d18d6c546,0x111001020011,[.raw 2 0x357dff5 27 0x1310209040534192f052e192d012b3c2402191818020f0a0e4115]⟩,⟨2,0x106e04748bc023014f94,0x110001020011,[.raw 2 0x35fdff5 26 0x13102012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0xeaae34560fc340acfb2,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x28fc900ac8910de983b6,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x4f679aacb8928189db2,0x210101001110,[.raw 2 0x3dddf57 27 0x1370202c53502c5300d2b072a012602ac230a1a78183c0e02c513]⟩,⟨2,0x5254b3c7b82a81ea14de,0x110101001210,[.raw 2 0x35ddf77 21 0x137020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x333706ccca09b4c5254a,0x1100100121000,[.raw 2 0x17df77f 37 0x1350204bf37193604a631048d30182b192704260a1d141b141a141903a41801dc1504d81b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2032.length) := [(0x53f044ce82e82de6f1a,3,40),(0x3f5246df0b0faab8d4f0,13,52),(0x178307e9fb7bd1eb0f12,13,53),(0x7abac0756566ba528e0,14,25),(0xb2832b41078c4a37aaac,14,48),(0x5737f41c7db88522a5a,14,50),(0xc03c520428f461a28f7e,14,54),(0x92d816964845874a056,16,43),(0x43fa8632010fa607dc0,17,23),(0x331b9733da8e097ef3c,17,53),(0x8d87824ac355dc8406c,18,31),(0x3aa2f94029bfbdf7d88,20,21),(0x412186d554557845ad90,20,22),(0x51e02e578d4e0673bb0,20,32),(0x1605eadf8e722306289c8,20,35),(0xa02bc90d145f61ebaba0,20,39),(0x36a834f01f47cec7446,20,43),(0x23e40a978c22334850b8,21,21),(0x30cccfb733593e450a48,21,29),(0x13274bfc681c4a200db8,22,24),(0x6ea198c7e5b2bb3696,22,38),(0x33dda39fcd8ddbb7fbc,22,40),(0x28140b6c99cf7894e0e,22,43),(0xcb0f264a99c1e5b504,22,48),(0x125298728c9cfc8c8ea4,23,24),(0x1d727206636fc98347e,23,38),(0x23b2694a64c3cfe4ef4,23,42),(0x964f740d5642d1e698e,23,46),(0x344a9fd11fcf30953738,24,24),(0x7f39888c601d0e31caa,24,40),(0x67881720baf9ca488d6,24,42),(0x10bf79a719ba77e59598,25,25),(0x5283a88d810e307b1e40,25,29),(0xd697037d6c1a5faf72e,25,50),(0x489c5d95373bc60813ba,25,53),(0x80509260c826995d452,26,43),(0x82e8dec6a95ed066d64c,26,53),(0x2cc6a43639202a399a8,27,27),(0x2c727eb25d72357e7500,27,31),(0x27639c2f5e0d282c706,28,43),(0x33be24b094c445501cf6,28,55),(0x2f78e0a777c7f3e3e64,29,31),(0xc4d9b26deac954153fc,29,32),(0x1099af374986dff141be,29,47),(0x29a02918bddc75eca7e6,29,55),(0x63f52e4eb22d372e2ec0,31,46),(0xd1344990d7c9a82f326,31,53),(0x157eeb0f72d82d39004d4,32,36),(0x6842b86dea4de36d32,32,40),(0x39cffd7a0215af17c594,32,55),(0x3b7a36a1a068b723c8c,33,48),(0xa605465dff40476ed44,34,43),(0x21fbfd06a2211994d5ec,36,38),(0x7e5bfc8a2576138b28a,36,42),(0x4d1c03af4984b633739,38,45),(0x1b83a6dbed37ee4c22cf,38,47),(0x60db61b517c2694ffb0,38,48),(0xab1c7c70328210effdc,38,50),(0xf3f4579f0417490792e,38,53),(0x2feec087cbd6f259bc2,39,42),(0xca2f379d35aebe984d8,39,43),(0x2a7a058b0ef59f63be,40,40),(0x2a99a762074d3570fed,40,43),(0x98d6a4b1c33245bbd4f,40,47),(0x16104eb20a6b0e972e71,40,48),(0x258df4965edc7f543,40,52),(0x145809d61fbca733e580,40,55),(0x799fc00f2fca886df63,41,45),(0xc71d398b96fb2dd71d1,41,55),(0xc8852c0e5ab957541e,42,43),(0x13df870579bf49b91697,42,47),(0xb70d76f00777ee07c3,42,55),(0x90aebf3e7bacb25f86,43,43),(0x9d861fe0ebebb49f591,43,46),(0x13d515348b92565cac64,43,50),(0x49d426a69f17a5689894,45,45),(0xbab4718ca46de4f4df21,49,49),(0x7bfaa6706d134dfea640,52,53)]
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
theorem conclusion : AffineWireTree.Solves t2032 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2032

namespace W113Vega13.C08.N2033
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2033
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2033.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x20808,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x35825,0x1000120111100,[.raw 2 0x1fdf55f 25 0x534192f052e192d012b3c2402191818020f0a0e4115013002]⟩,⟨2,83110,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f02192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,13136,0x1200100111000,[.raw 2 0x1fdf57f 8 0x135020130020204]⟩,⟨2,50022,0x211011000111,[.raw 2 0x3d75fd5 8 0x130020204013502]⟩,⟨2,8881,0x1001110121100,[.raw 2 0x1f5775f 26 0x12a01290128032614210a1f1e1a66180a140a13029815013102]⟩,⟨2,0x26a5e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,53731,0x1011010200111,[.raw 2 0x1d77fd5 29 0x192d082b022a012602de220a1d0a1a0a1646154614460e039017012f02]⟩,⟨2,0x1e439,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13602012f02]⟩,⟨2,95472,0x110121001110,[.raw 2 0x35ddf57 8 0x133020604013702]⟩,⟨2,61084,0x110001020011,[.raw 2 0x35fdff5 26 0x13102012a01290128032614210a1f1e1a66180a140a13029815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2033.length) := [(3682,0,0),(7822,0,1),(7493,0,2),(5986,0,3),(6938,0,4),(6513,0,5),(6889,0,6),(6465,0,7),(7003,0,8),(7165,0,9),(6270,0,10),(7043,0,11),(7534,0,12),(3102,1,1),(6923,1,2),(7532,1,3),(7066,1,4),(6455,1,5),(6837,1,6),(7457,1,7),(7545,1,8),(7549,1,9),(6254,1,10),(6891,1,11),(6262,1,12),(0xea8b5,1,54),(3615,2,2),(6877,2,3),(7004,2,4),(6532,2,5),(7195,2,6),(6770,2,7),(7514,2,8),(7191,2,9),(5995,2,10),(7277,2,11),(7113,2,12),(0x7877c,2,36),(0x70871,2,53),(3158,3,3),(6795,3,4),(7451,3,5),(7074,3,6),(6261,3,7),(6367,3,8),(6158,3,9),(7522,3,10),(7144,3,11),(7840,3,12),(3448,4,4),(6802,4,5),(6496,4,6),(7100,4,7),(6476,4,8),(7149,4,9),(7140,4,10),(6640,4,11),(6563,4,12),(3621,5,5),(6675,5,6),(7376,5,7),(6654,5,8),(6901,5,9),(7615,5,10),(6449,5,11),(6459,5,12),(3578,6,6),(7061,6,7),(7368,6,8),(7110,6,9),(6651,6,10),(7516,6,11),(6910,6,12),(0xe42bb,6,53),(3226,7,7),(6943,7,8),(6260,7,9),(7463,7,10),(6475,7,11),(7325,7,12),(4158,8,8),(7032,8,9),(6582,8,10),(6622,8,11),(6798,8,12),(3402,9,9),(6346,9,10),(6948,9,11),(7945,9,12),(4124,10,10),(5955,10,11),(5954,10,12),(0xdb6c2,10,50),(0x1e410,10,51),(73914,10,52),(4345,11,11),(7776,11,12),(3635,12,12),(75169,12,43),(0x2cf541,12,47),(0x22347d,12,50),(0x5d993,14,52),(0x3c82c,14,53),(0x2bee3,14,54),(0x1a455,17,47),(3188,20,43),(0xd375f,20,45),(74282,20,46),(73367,21,50),(87465,22,24),(12714,22,29),(3512,22,43),(0xce24c,24,36),(0x242be,24,45),(90569,24,47),(97058,24,50),(85731,24,53),(76148,25,29),(0x1eee9,25,53),(73457,25,54),(0x3e7ac,29,31),(7525,29,43),(0x1b4b5,29,45),(0x809b5,29,47),(0x13dab9,32,36),(84050,32,45),(0x1c5b8,32,52),(10705,36,43),(0x59721,36,45),(0x2fa860,36,46),(0x70cf8,36,48),(0xaaaeb,36,49),(54781,36,51),(49,36,52),(60365,38,47),(9991,38,50),(2673,40,43),(17770,40,46),(17411,40,52),(202,41,43),(3474,42,51),(38266,42,52),(86932,43,45),(1542,43,48),(46319,43,50),(37086,43,52),(12954,43,54),(24645,43,55),(0x1b332,45,50),(0x2ee25,45,51),(0x44826,45,52),(6566,45,54),(0x1a55a2,46,53),(0x3be4f,46,54),(0xb0428,48,52),(0x3e004,48,53),(0x7b64f,49,53),(0x2390e,50,50),(1432,50,54),(0x5561c,50,55),(0x5dd36,51,52),(36122,51,54),(45224,52,52),(0x152a27,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35180,![2,1,2,-1,-1,-2,1,-1,1,2,-4,3,2]),(141,![18,10,23,-5,-10,-20,13,-9,14,17,-40,33,23]),(997,![13,-32,-3,40,-11,-11,-6,32,7,29,-9,4,-29]),(1111,![4,13,10,-14,-5,-3,5,6,40,3,-1,-26,-17]),(0x1d871,![4,2,-2,-3,0,-2,-1,-2,-2,2,3,2,-4]),(710,![28,-6,1,-8,24,4,-32,-1,-14,27,-17,-40,26]),(289,![23,-13,-32,8,37,-2,40,-16,6,-20,-23,-7,-12])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2033 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2033

namespace W113Vega13.C08.N2034
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2034
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2034.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x41356,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x27ceb,0x1200100111100,[.raw 2 0x1fdf55f 8 0x135020204013002]⟩,⟨2,0x1edff,0x1000120111100,[.raw 2 0x1fdf55f 34 0x7cf3607e834292b012a14210a1e141906b4180a170a11039a10140f109b19013002]⟩,⟨2,93779,0x100101211000,[.raw 2 0x37ddd7f 27 0x12f021931082b022a012602de220a1a0a1646155014460e039015]⟩,⟨2,61903,0x111021000011,[.raw 2 0x357dff5 34 0x1300207cf3607e834292b012a14210a1e141906b4180a170a11039a10140f109b19]⟩,⟨2,20734,0x211011000011,[.raw 2 0x3d75ff5 8 0x130020135020204]⟩,⟨2,26193,0x1001110121100,[.raw 2 0x1f5775f 26 0x12a01290128032614210a1f1e1a66180a140a13029815013102]⟩,⟨2,4085,0x211011000111,[.raw 2 0x3d75fd5 8 0x130020204013502]⟩,⟨2,56364,0x110001020011,[.raw 2 0x35fdff5 26 0x13102012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x29dae,0x1211010001111,[.raw 2 0x1d77f55 25 0x2d353733022b161602120211260e020d5a095a036415013602]⟩,⟨2,8896,0x1010012001111,[.raw 2 0x1df7f55 8 0x134020136020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2034.length) := [(1891,0,0),(3785,0,1),(3853,0,2),(3034,0,3),(3123,0,4),(2854,0,5),(3735,0,6),(3384,0,7),(3398,0,8),(3548,0,9),(2598,0,10),(3961,0,11),(4067,0,12),(1778,1,1),(3708,1,2),(2830,1,3),(3735,1,4),(3356,1,5),(3600,1,6),(2841,1,7),(3600,1,8),(2983,1,9),(3221,1,10),(3142,1,11),(3256,1,12),(1582,2,2),(3452,2,3),(3736,2,4),(3253,2,5),(3340,2,6),(2673,2,7),(3219,2,8),(3685,2,9),(3063,2,10),(3628,2,11),(3993,2,12),(57376,2,36),(0x24cfc9,2,53),(1694,3,3),(3236,3,4),(3981,3,5),(3465,3,6),(3998,3,7),(3693,3,8),(3036,3,9),(4301,3,10),(2582,3,11),(0x5c8d1c,3,12),(0x2cb44,3,23),(86505,3,40),(0x161b6e,3,54),(1695,4,4),(3552,4,5),(3311,4,6),(3402,4,7),(3254,4,8),(3041,4,9),(3658,4,10),(3012,4,11),(2845,4,12),(1947,5,5),(3203,5,6),(3123,5,7),(3517,5,8),(2714,5,9),(4319,5,10),(2930,5,11),(2533,5,12),(1680,6,6),(3349,6,7),(3277,6,8),(4551,6,9),(2577,6,10),(3658,6,11),(4674,6,12),(1891,7,7),(3284,7,8),(3039,7,9),(3680,7,10),(4355,7,11),(3344,7,12),(1573,8,8),(4489,8,9),(3117,8,10),(3462,8,11),(4316,8,12),(991,9,9),(3152,9,10),(5005,9,11),(3197,9,12),(0x7bfa6,9,52),(2351,10,10),(2085,10,11),(2277,10,12),(0xf5461,10,50),(1914,11,11),(4820,11,12),(2015,12,12),(0x2a28c,12,31),(89965,12,43),(0x19ae0,12,48),(0x11b60a,12,50),(17,13,43),(27699,13,52),(71791,14,23),(69058,14,48),(0x4c907,14,50),(0x44bae,14,52),(49878,16,52),(0x3c7ad,17,36),(0x955b7,17,54),(16189,18,43),(0x276e6,18,48),(0x67d01,18,52),(0x10a06e,18,54),(9681,19,43),(0x236a1,20,50),(69871,20,52),(0xaa715,20,54),(0x43217,22,24),(28965,22,29),(0x292b2,22,52),(26682,23,24),(0x2581d,23,46),(0xc9efe,24,36),(45362,24,48),(0x7edc2,24,50),(0x85cb7,24,52),(0x6fbb9,24,53),(0x36456,24,54),(0x3856c,25,29),(13139,25,43),(0x2bead,26,52),(26464,26,53),(0x1daf7,27,52),(11421,28,43),(0x57c4f,29,31),(4688,29,43),(0x814ac,29,47),(0x3a355,29,54),(0x39090,31,54),(0x3ca2c1,36,45),(0x25c8b7,36,46),(0x27e110,36,49),(0x88eb2,36,54),(35900,37,43),(39607,38,52),(486,40,43),(19711,40,51),(14230,43,48),(20096,43,49),(29392,43,53),(0x736c7,45,50),(0x64bd3,45,53),(0x2600c,46,53),(76161,48,52),(0xa3e31,49,53),(0x414cf,51,52),(39026,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(852,![32,-16,3,-6,-14,-18,31,2,15,31,-40,26,35]),(10309,![1,2,2,-2,-1,2,0,-4,2,0,0,-2,2]),(1130,![12,18,-13,-17,-5,2,25,-40,-17,14,0,21,29]),(58,![2,-29,23,-19,-7,-2,40,-8,16,-38,-3,22,-18]),(394,![12,-5,11,-40,-12,4,10,22,-4,30,-7,-17,-4]),(1172,![14,-20,2,19,-4,-28,20,13,1,13,-18,40,-7]),(40,![11,33,28,-35,-4,-11,20,-40,13,6,-34,11,33]),(1026,![4,14,-25,24,5,3,-20,-12,-36,40,0,6,34]),(257,![18,-6,-1,-26,-9,-27,10,22,-2,17,-31,40,32]),(3472,![0,4,-1,0,0,0,0,-3,-1,2,0,0,2]),(2769,![1,2,-5,-7,-6,-12,22,-20,10,-40,15,36,-20])]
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
theorem conclusion : AffineWireTree.Solves t2034 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2034

namespace W113Vega13.C08.N2036
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2036
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2036.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x43382a6671d1bc9a950,0x1001201111000,[.raw 2 0x1f7d57f 11 0x135021933012b012a1907]⟩,⟨2,0x3d3bef5ea2ac9752a050,0x100101211000,[.raw 2 0x37ddd7f 31 0x12f02029334162b022a141d141a01821601f0156e146e10140f6e0e079d17]⟩,⟨2,0xfb6290dc3d854f160c0,0x200101111000,[.raw 2 0x3fdd57f 28 0x12f02413441330532032b1a16021402120210020f3c0e6e0c018c17]⟩,⟨2,0x1f7525b277828bf8e7f0,0x1001101211000,[.raw 2 0x1f5dd7f 15 0x135021930192e192d012b012a190b]⟩,⟨2,0x50df82e39937d590d070,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x267056d03384d949b20,0x100100211100,[.raw 2 0x37dfd5f 15 0x12e0219351930192d012b012a190b]⟩,⟨2,0x4dcc770e32f6a386fc10,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x40ac93f56c8238e1e360,0x110210000111,[.raw 2 0x35f7fd5 11 0x1933012b012a1907013502]⟩,⟨2,0x48957da5b3ad6c5b8820,0x1000120111100,[.raw 2 0x1fdf55f 25 0x2d2f322d022b6424021f021928180211020f120e6915013002]⟩,⟨2,0x7adcf60283b42453000,0x1211011000011,[.raw 2 0x1d75ff5 8 0x130020c04012e02]⟩,⟨2,0x1129c208c001c9c9a050,0x1011010200111,[.raw 2 0x1d77fd5 31 0x29334162b022a141d141a01821601f0156e146e10140f6e0e079d17012f02]⟩,⟨2,0xa702a57a0bf29ecfba0,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x1935012b012a1907013302]⟩,⟨2,0x1e348a1d01bccdda9b40,0x110010020111,[.raw 2 0x35f7fd5 27 0x323464330f31232d062b0f271420061a1419060f2e0e7317013502]⟩,⟨2,0x1f88b5d80d913ca28ad0,0x110001020011,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2036.length) := [(0x1659731b847c115cbb140,3,14),(0x12dddd7595cf387e25e40,3,18),(0xd8357c355a8213d43f0,3,40),(0x7c04ca2f896982a66900,12,18),(0x130f8d8b0ccd51683f10,12,50),(0x450a35a83f7a60ca2fa0,14,14),(0x1b2176f69e5233073460,14,22),(0x1994181bca0ade626120,14,31),(0x1353479e342a858b170,14,40),(0x4f3d44457896f3a8c140,14,48),(0xa4537c5eb3c6f7632370,14,49),(0x73ab6137518ba27ebc60,14,50),(0xef17b6fec5ad7cf9112,16,43),(0x4aeee526623355daa900,16,46),(0x85640d06ada6c8a7c9b0,16,49),(0x25a05fbb44f33641cea0,16,50),(0x1a809811872dbac18ae10,16,51),(0x171c886cb74da29592440,17,36),(0x457dab03974ae6f82430,17,47),(0x955c9c80878e9bbef440,18,46),(0x2320072af402ae4249f0,18,49),(0x4a3665ab789dbc789470,18,50),(0x212dfdbc0bbaa6125640,18,51),(0x304ba152dcbef6f97c0,20,25),(0x20c3cef3330297c5e9eb0,20,45),(0x17acca27d1cf84a13ca0,21,24),(0x4267f4c189e9de55ac0,21,27),(0xccb9fde72df30e583180,21,52),(0x24f262d9701a2d755f20,22,22),(0xb195f249316de45b12e,22,43),(0x45d828ac6cbcb1fb72f0,22,49),(0x93ac8691ed856cdbfeb0,22,52),(0x2eb573c4573531eb580,24,47),(0x77510fb52b375f67580,25,29),(0xfc962c29caf8226bd400,25,36),(0x7d2a2907115bac25440,25,43),(0x6fe356c46f9d9a8210c0,25,51),(0x3dbf9c33174c161c340,26,52),(0x45eef291b6dbc4b008a0,27,31),(0x45e358c9444d99c141e0,27,39),(0x5a7ed762ccda63609690,29,47),(0x1f4817ee4f11b1c56690,29,49),(0x66e98acde5f533197dc0,30,36),(0x1ec29b2310620ed13ba,30,43),(0x25e2c43d7a18f73c4760,30,51),(0x1c8c5d1aacd0321980,31,38),(0x98ab98618fd606da50c,31,43),(0x1a5b791c604df7ed1d80,31,48),(0xf4a95767b3303fc0730,31,49),(0xbd0a47cf8a0e0bbf7d40,32,36),(0x1e979af2feeefce2df0,32,39),(0x24df2cb49b51988cfea0,32,47),(0x19c6c236668f43059850,33,47),(0x91081fbe4385244f7540,33,49),(0x5cd6a722be5573d620c0,33,52),(0x11414a003359d242c5b0,36,38),(0xbd54ea44e24f284dda0,36,42),(0x14c46a101e5a2407baa8,38,53),(0x1496fbf8fbe521404a780,39,39),(0x4eb7677820997f4d917,39,43),(0x132433a54375f18d03c,40,43),(0x8cca40a845c6b67bcc0,40,49),(0x3c47e827f1996342608,40,51),(0x111e6be4ffc95054349,41,43),(0xf282fd996c01f2624e,43,43),(0x14ff1bb35dc644c71b0e,43,45),(0x2c52f6f61980226323b,43,48),(0x123bef54da43f9480734,43,50),(0x1bc39063e3a3dc8a23bb,43,51),(0x58ea2402be7cfc4b5d10,45,50),(0x5ffca031f6e4bc60d800,46,46),(0xaa1a16cbff62134f5ff8,46,52),(0xb34f9f9844b7ba33c650,47,52),(0xad605ae42824dbdd1060,49,50),(0x12aba47e482e30f0605b8,52,53)]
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
theorem conclusion : AffineWireTree.Solves t2036 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2036

namespace W113Vega13.C08.N2037
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2037
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2037.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3568f,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x2354f,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,54689,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,30809,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013502]⟩,⟨2,89110,0x1000120111100,[.raw 2 0x1fdf55f 25 0x2d2f322d022b6424021f021928180211020f120e6915013002]⟩,⟨2,27073,0x100101211000,[.raw 2 0x37ddd7f 31 0x12f02029334162b022a141d141a01821601f0156e146e10140f6e0e079d17]⟩,⟨2,0x310d8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,66659,0x1001110121100,[.raw 2 0x1f5775f 24 0x12a0229032614210a1f1e1a66180a140a12029813013102]⟩,⟨2,98581,0x1011010200111,[.raw 2 0x1d77fd5 31 0x29334162b022a141d141a01821601f0156e146e10140f6e0e079d17012f02]⟩,⟨2,68672,0x110001020011,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2037.length) := [(192,0,0),(3291,0,1),(3398,0,2),(2926,0,3),(679,0,4),(3036,0,5),(2458,0,6),(3083,0,7),(2389,0,8),(3120,0,9),(2567,0,10),(2153,0,11),(2690,0,12),(911,1,1),(2052,1,2),(2277,1,3),(3372,1,4),(2355,1,5),(1954,1,6),(2040,1,7),(1870,1,8),(2359,1,9),(1942,1,10),(2156,1,11),(2697,1,12),(926,2,2),(1894,2,3),(3201,2,4),(1900,2,5),(2464,2,6),(1996,2,7),(2503,2,8),(1795,2,9),(2437,2,10),(2540,2,11),(1862,2,12),(0x40e3f,2,23),(0x390257,2,36),(1127,3,3),(2539,3,4),(1916,3,5),(2961,3,6),(2549,3,7),(2829,3,8),(2317,3,9),(2701,3,10),(2504,3,11),(0x1ce947,3,12),(0xa001b,3,14),(0x429df,3,25),(0x20a75,3,29),(54037,3,43),(0x6bc07,3,48),(0x1c2913,3,49),(0x2f6ce,3,52),(213,4,4),(2420,4,5),(2986,4,6),(2622,4,7),(3022,4,8),(2405,4,9),(2978,4,10),(3141,4,11),(2442,4,12),(807,5,5),(3075,5,6),(1882,5,7),(3211,5,8),(1519,5,9),(2896,5,10),(3339,5,11),(1744,5,12),(787,6,6),(2639,6,7),(1365,6,8),(3295,6,9),(1648,6,10),(1367,6,11),(0x3ce2d4,6,12),(0x345b5,6,14),(95153,6,20),(46336,6,42),(0xe144d,6,52),(734,7,7),(2441,7,8),(2151,7,9),(2315,7,10),(3424,7,11),(3001,7,12),(658,8,8),(3159,8,9),(1586,8,10),(1497,8,11),(3599,8,12),(1057,9,9),(2807,9,10),(3112,9,11),(1430,9,12),(893,10,10),(1794,10,11),(3236,10,12),(0x3b1ad,10,45),(212,11,11),(2264,11,12),(71,12,12),(0x7772b,12,14),(86551,12,21),(79593,12,33),(0x29a10,12,43),(0x1336eb,12,49),(0x112315,12,50),(16744,17,18),(0xa8e9a,17,47),(6627,18,18),(0x2ba7c,18,47),(0x4310f,18,50),(19778,20,25),(0xfa63a,20,45),(0x819f7,20,47),(0x26682,20,50),(68373,21,24),(54843,21,29),(13763,21,47),(90288,21,50),(67298,22,24),(63401,22,29),(1780,22,38),(11754,22,43),(90559,22,47),(0x1ff52,22,49),(54892,23,31),(17763,23,43),(9033,24,24),(29923,24,31),(0xa742f,24,36),(0x31c57,24,45),(17045,24,50),(43835,25,29),(5670,29,31),(42614,29,45),(0x5e2df,29,49),(0x21039,29,50),(4972,31,40),(0x6c897,31,48),(0x35a92,32,47),(0x1c597,32,50),(0x4f60f,36,39),(65583,36,43),(0x2f74c,36,45),(0x18c209,36,46),(0x11e529,36,47),(0x1e6eec,36,49),(0x13e14a,36,51),(1546,40,43),(194,40,50),(565,42,50),(660,43,43),(97493,43,45),(66967,43,47),(0x18831,43,48),(25870,43,50),(50396,43,52),(0x91f14,45,51),(0x21554,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(25095,![1,-2,0,0,-1,4,1,-4,1,1,4,-2,-1]),(36403,![1,-1,0,1,0,-1,0,-3,0,0,-1,4,4]),(414,![11,-8,-1,11,-3,-9,2,-33,-5,-2,-6,37,40]),(8192,![0,4,-3,1,-1,-1,-4,-1,-4,1,3,2,-2]),(445,![15,-3,-11,30,-1,-13,23,5,-4,40,-5,0,-12]),(820,![13,9,-14,-17,-12,-32,35,-8,39,-30,27,35,-40])]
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
theorem conclusion : AffineWireTree.Solves t2037 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2037

namespace W113Vega13.C08.N2039
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2039
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2039.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xa736731bdb3f753d1a6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x6b3f81c848c55c496b0a,0x1000120111100,[.raw 2 0x1fdf55f 27 0x5342d2f2d2d022b6424021e021928180211020f120e6917013002]⟩,⟨2,0x3bb6ffb0ba5ed88eb072,0x100101211000,[.raw 2 0x37ddd7f 27 0x12f021931082b022a012602de220a1a0a1646155014460e039015]⟩,⟨2,0x38f88b186e75ee8fab9a,0x111001020011,[.raw 2 0x357dff5 29 0x13102090405342d2f2d2d022b6424021e021928180211020f120e6917]⟩,⟨2,0x4505477f87e4d323aa90,0x111021000011,[.raw 2 0x357dff5 27 0x1300205342d2f2d2d022b6424021e021928180211020f120e6917]⟩,⟨2,0xdc0310c0fb84fdb2370,0x211011000011,[.raw 2 0x3d75ff5 8 0x13002012e020c04]⟩,⟨2,0x30080f0a228f19a98ef6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x3c11b6be3a529d93706e,0x110001020011,[.raw 2 0x35fdff5 26 0x13102012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x2d6120bf75e7f908b8e2,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x24eebf6b3dcaec9ab9a0,0x1000110121100,[.raw 2 0x1fd775f 29 0x5342d2f2d2d022b6424021e021928180211020f120e69170131020904]⟩,⟨2,0x1ac40b73555d2768f844,0x1001110121100,[.raw 2 0x1f5775f 26 0x12a01290128032614210a1f1e1a66180a140a13029815013102]⟩,⟨2,0x404cbfabcf92a3e611b4,0x1001001210001,[.raw 2 0x1f7ddfd 28 0x133027d307d2e052b361e021d021c021b041a32143610020f028917]⟩,⟨2,0x4a00619d3700e0fb33a6,0x110010001112,[.raw 2 0x35f7f57 23 0x1340130012e060a330a24011d011b0118011401120a0f]⟩,⟨2,0x48ed01474eb314457c7c,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13402012c02]⟩,⟨2,0x1334fa6dfbd33c9367bc,0x1011010002111,[.raw 2 0x1d77fd5 8 0x134020904012f02]⟩,⟨2,0xd5a55a0e407bac939e4,0x110110201110,[.raw 2 0x35d7f57 28 0x7d307d2e052b361e021d021c021b041a32143610020f028917013302]⟩,⟨2,0x272046d08f1027c8684,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020133020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2039.length) := [(0x12b00d270648d6ba0236,13,51),(0x1087a87b68e1c409d7400,13,52),(0x33c092d9d3517c7335a0,14,14),(0x79389824031f1da6c590,14,18),(0x1748e3802ac5e7177b22,14,52),(0x44103d7eca60f2060198,15,50),(0x13326c0607938677e8ee0,15,52),(0x184436a7f8203d96c79f8,16,46),(0x1ecd91601e0576234ef62,16,49),(0x5d088f22ddf64de11642,16,50),(0x21042178f145aff32f14,17,18),(0xc3982dca9eeefe28c4b4,17,47),(0x12b00d270648d6ba0236,18,46),(0x44103d7eca60f2060198,19,50),(0xd2b59f8e330b6b67f88,20,32),(0x154ace0f82cc56048dfea,20,39),(0xf7264f2c3ca8848c06,20,42),(0x12b7b71d2267dfa49748,20,43),(0x4e3874c5de24dca4aa24,21,48),(0x57b5936a4a2494e82e30,22,49),(0x2e01ced109ddf3aff528,23,48),(0xb6eaf872f33fea29cae0,24,24),(0xdb0edd8e4666db5324,24,40),(0xd9d47b1ff6b6e56bce4,24,42),(0x3a04d0283998ed6d50e,24,43),(0x1ed9dfa62867ec3009ee,24,51),(0x1a794fbc39ed00a3a8ec,25,29),(0x864c16266fe42fe0404c,26,36),(0x5895a26bffac3176a3f2,26,51),(0xe343e75e02f727a6677c,26,52),(0x41fecab27c617df248e2,27,51),(0x6015924beaa426540a7a,27,52),(0x4defa83d4d4526bc6caa,28,52),(0x2ec35689c32097d19a78,29,31),(0x1f05f104e145b95b9b54,29,32),(0x6698564a57212f5480,29,40),(0x29c179605e16313e39a,29,42),(0x1cdfd43e33df8a4e6e0,29,43),(0xc5c88cf374a03ef6ec32,29,47),(0x1b3063f352935898dac68,29,49),(0x2a9010627c494d7e31ce,29,51),(0x3e2f5a51d63ea5b53d2,30,52),(0xe8f477dbd931662d79c,31,31),(0x86571abbbfa87bb42,31,40),(0x72ad888aaa6ea85ed2fc,32,36),(0x4a2c603dd5afb3a8366,32,39),(0x1b4060139c8c26f30de,32,42),(0x1f5b7de639c409bc065c,33,47),(0x8b6219e24c6c4067024,34,38),(0x914822bd1eccd334850,36,38),(0x3025767c1fecf61db578,36,42),(0x2c8b41a26e2db319b49c,36,43),(0x2fc9cdcb3f5ccc7859880,36,46),(0x8efc9b834fb34da372d,38,39),(0x4ddb6960bbc275560252,38,47),(0x8d274906c6a0dbf2bf1,38,48),(0x26248c8f4018aca2e02,38,51),(0x667dde157cd724a3be2,39,40),(0xda074c64b793fd94cb0,39,42),(0x10a4b0b669a4fd23fe2,40,43),(0x54788ff3f48dd6bce54,40,46),(0x115e01528bf3684ce3fc,40,47),(0x8134f78c864d5ba28e1,40,48),(0xcc01dacab06823ae047,40,52),(0x8575d5356f9bf26159,41,46),(0xb9e3b09f586060d867e,41,50),(0x215c5eef2c1baae4e3ec,41,51),(0xd2e5c97309c9ec0015d,42,49),(0x10ead5dbc9fcf65a33b,43,43),(0x4a6e82540097db0a40b2,43,47),(0x9bc55e019fcd19ebcd4,43,50),(0x1ddd66e6227b023ef1f6,43,51),(0x88602f3fa697bf2ba61,43,52),(0xf97fca2f25b2b5a3d143,46,52),(0x1e4edf959b7c484843c3,48,52)]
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
theorem conclusion : AffineWireTree.Solves t2039 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2039

namespace W113Vega13.C08.N2041
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2041.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,91084,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,57722,0x201101111000,[.raw 2 0x3f5d57f 6 0x12c02013502]⟩,⟨2,0x275b8,0x1000120111100,[.raw 2 0x1fdf55f 30 0x19357d2f01962d062b012602ac240a1f0a1978180a11280e02c517013002]⟩,⟨2,0x24cc0,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13502012c02]⟩,⟨2,16393,0x1210010001111,[.raw 2 0x1df7f55 8 0x135020304013402]⟩,⟨2,3576,0x201101110000,[.raw 2 0x3f5d5ff 8 0x134020135020304]⟩,⟨2,0x2011c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x30774,0x110001020011,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,81377,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f021935072b012a012602de220a1d0a1a0a16501546143c0e039017]⟩,⟨2,55547,0x1001001210001,[.raw 2 0x1f7ddfd 28 0x133027d307d2e052b361e021d021c021b041a32143610020f028917]⟩,⟨2,52501,0x1011010200111,[.raw 2 0x1d77fd5 29 0x1935072b012a012602de220a1d0a1a0a16501546143c0e039017012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2041.length) := [(2416,0,0),(4268,0,1),(3616,0,2),(4522,0,3),(4959,0,4),(4730,0,5),(4226,0,6),(4263,0,7),(4072,0,8),(4766,0,9),(4860,0,10),(4578,0,11),(4409,0,12),(2430,1,1),(4433,1,2),(4827,1,3),(3797,1,4),(4129,1,5),(5416,1,6),(4610,1,7),(4486,1,8),(4880,1,9),(4352,1,10),(4978,1,11),(0x11c09a,1,12),(0x40829,1,29),(2704,2,2),(4407,2,3),(3844,2,4),(4835,2,5),(4124,2,6),(4903,2,7),(5093,2,8),(4110,2,9),(4618,2,10),(4092,2,11),(4179,2,12),(0xb0d36,2,36),(2101,3,3),(4542,3,4),(4469,3,5),(4862,3,6),(3527,3,7),(4296,3,8),(4900,3,9),(4539,3,10),(4949,3,11),(3913,3,12),(0x76ac9,3,25),(0x1bd4f8,3,35),(0x150928,3,46),(0x25761,3,48),(0x12c04e,3,53),(2389,4,4),(4608,4,5),(4889,4,6),(4579,4,7),(4563,4,8),(4793,4,9),(4407,4,10),(4503,4,11),(4602,4,12),(2086,5,5),(4440,5,6),(4972,5,7),(4738,5,8),(3911,5,9),(3972,5,10),(4232,5,11),(4928,5,12),(1373,6,6),(4687,6,7),(3361,6,8),(3979,6,9),(5068,6,10),(4320,6,11),(4931,6,12),(0xf673f,6,36),(1370,7,7),(4799,7,8),(4864,7,9),(4809,7,10),(4959,7,11),(2755,7,12),(2265,8,8),(3817,8,9),(4679,8,10),(3911,8,11),(4284,8,12),(1990,9,9),(4297,9,10),(4751,9,11),(5563,9,12),(1965,10,10),(4506,10,11),(4972,10,12),(0x76a57,10,50),(2003,11,11),(4860,11,12),(1404,12,12),(0x902cf,12,25),(0x3d8f1,12,31),(86651,12,43),(0x38623,12,45),(0x143579,12,46),(38547,14,50),(0x2a6a6,14,51),(418,16,43),(0x400ee,17,47),(64888,17,51),(4650,18,43),(97920,18,47),(48887,20,45),(0x205e9,20,47),(0x19a11,20,49),(6735,22,43),(0x49bb3,22,50),(21888,24,31),(0xb69d0,24,36),(0x6f71d,24,46),(0x3c1d1,24,50),(0x6382d,24,51),(0x519f1,25,36),(2431,25,43),(0x218ba,27,51),(0x58af1,29,31),(53059,29,39),(2088,29,45),(0x30a7c,29,46),(0xdba84,29,47),(0x25e55,29,49),(0x84f3f,29,51),(50178,31,36),(2006,31,38),(11482,31,40),(14604,31,47),(41427,31,52),(51994,32,50),(78665,33,48),(18189,36,43),(0x20c3cd,36,45),(0x2d8194,36,46),(0x105850,36,49),(431,38,46),(5286,38,50),(2887,40,43),(18883,40,45),(3017,40,46),(9779,43,45),(40737,43,48),(12890,43,49),(41651,43,50),(28822,43,51),(13916,43,53),(69089,44,51),(26502,45,50),(0x111f72,46,47),(0x9846e,47,51),(0x6dc4a,49,53),(0x3a70a,50,51),(0x4656f,51,51),(0x6e648,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(54072,![1,0,1,0,0,-2,1,2,1,-1,-4,2,4]),(18330,![1,3,-4,1,0,-1,3,-4,-3,3,1,4,0]),(336,![9,31,-36,9,1,-11,28,-38,-31,34,8,40,3]),(1370,![4,-2,11,1,4,-13,6,-4,3,-18,-14,17,40]),(67,![4,4,-3,-13,-1,-2,28,-40,3,13,-1,34,-17]),(2014,![1,40,-8,-24,-3,-9,-12,-9,2,-12,22,-7,8]),(797,![14,-18,8,9,-3,-21,14,36,13,-23,-26,-2,40]),(433,![9,-13,0,-5,-7,1,40,-4,17,25,-11,-10,-17])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2041 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2041

namespace W113Vega13.C08.N2042
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2042.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x17fabccd125cbb2,0x1102111000,[.raw 2 0x3f5f57f 29 0x1350205334b2f4b2d032b0196240221021f02190210020f5e0e01a017]⟩,⟨2,0x227d40f0c88de48,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x59d661136c48a6,0x211011000011,[.raw 2 0x3d75ff5 8 0x13002012e020c04]⟩,⟨2,0x1c1cca3ec91d03c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x11534341b259010,0x1000120111100,[.raw 2 0x1fdf55f 25 0x2d2f322d022b6424021f021928180211020f120e6915013002]⟩,⟨2,0xf69d07c577cca0,0x110001020011,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x1bdda88f23f414c,0x1110012000111,[.raw 2 0x15f7fd5 29 0x5334b2f4b2d032b0196240221021f02190210020f5e0e01a017013502]⟩,⟨2,0x1e5d0715f3edae,0x111021000011,[.raw 2 0x357dff5 25 0x130022d2f322d022b6424021f021928180211020f120e6915]⟩,⟨2,0x4f8a9757bfb62,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117013502]⟩,⟨2,0xaae6eb7bce268,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013402]⟩,⟨2,0x28ec4e70508542,0x110110201110,[.raw 2 0x35d7f57 28 0x7d307d2e052b361e021d021c021b041a32143610020f028917013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2042.length) := [(0x18fdafe9984b475c,1,12),(0x1dfec9957769d78,1,29),(0xce1e4cb07376e,3,43),(0x16597195b0c38594,3,47),(0x3991d00aca7ae70,3,50),(0x6b10b82fa7d3d8c,11,14),(0xe570d311cf374f0,12,14),(0x34f41fdf5b6812c,12,25),(0x236cd73988509a,12,43),(0x5a52b0222b8c4e2,12,49),(0xb7b87f01554c6da,12,50),(0x39551cc819899cc,13,36),(0x4301cd8e018f88,13,43),(0x1df495e659ddae4,14,14),(0x1eeb93afdaf24f4,14,18),(0x4cc714116e490b4,14,36),(0xf89d195939504a,14,48),(0xce0a14b5c5752c,15,36),(0x4b578595e783090,16,36),(0x4b18069eac45ce,16,43),(0x16eff3a5b6879e6,16,45),(0x6f52c383ed325ea,16,46),(0x8d4b71edaadd3dc,17,36),(0x16a8c12fce2fac,18,25),(0x4ab2c93d50042a,18,43),(0x3ed73272a86d606,18,46),(0x376ec965eaa89fc,18,47),(0x1cb658099029576,18,51),(0x4dc45cedceba9ac,18,53),(0x6497818734ecaa2,20,45),(0x7847b1cb1d2f76,20,46),(0x23903af5c0637be,20,47),(0x26cc9f9c43ddeec,20,48),(0x2a296aab0dfad36,20,49),(0x162055647852752,20,53),(0x77a6e201f3918c,22,24),(0xee45c41dc1078,22,43),(0x1469c72f49029a,23,43),(0x9f484563f90f0c,24,25),(0x10f8a232374dd4,24,31),(0x894afe2eb80a578,24,36),(0x962b34640102c,24,39),(0x66921be3ec958,24,42),(0x2437c2c11e6e660,24,45),(0x1634ea796704f04,29,31),(0x8f494a980b797b8,29,35),(0x1037f8e9681dd8e,29,39),(0x7f48510e1ba75c,29,45),(0xb9e6940690bbfa,29,46),(0x3fa4c65181a9538,29,47),(0x3a601f885c3da38,29,48),(0x342dc7961685982,29,49),(0x39c402eece43f0e,29,53),(0xa5225d4cf7b22,31,40),(0x7be91ac34700c,31,43),(0x51d52d11377c3f2,31,48),(0x2040b6390860ca4,33,36),(0x262fd849166a6ca,33,46),(0x9d55ca5fe33ec0,33,50),(0x114f551cc77465fa,34,53),(0x31bfba7a10aa8030,36,36),(0xde77789fdea1aac,36,49),(0x2ccd12d7bdb51,40,43),(0x64f1659acf12bd,40,45),(0x102e2984d41f8e,40,46),(0x31e3a87d07d7b8,40,53),(0x27f58fd25c8436,42,46),(0x1755d70bcf971,43,43),(0x27618f36c414c9,43,45),(0x6343392e0ac1a3,43,48),(0x141cc4f4109331,43,50),(0x8dfdb2999496188,45,50),(0x1d63ebb947418b2,46,49),(0xb2b9408fef7fe,46,50),(0x8b89f79c84368f7,46,51),(0x61457860f38e553,48,53),(0x2457813c83c55,49,50),(0x355e4fa460bf418,50,51),(0x2390996476a052d,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2042 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2042

namespace W113Vega13.C08.N2044
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2044
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2044.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6066622,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020132020104]⟩,⟨2,0x8203c29,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x53e987,0x211011000011,[.raw 2 0x3d75ff5 8 0x13002012e020c04]⟩,⟨2,0xe185550,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xc3ad2d9,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020104013302]⟩,⟨2,0x3c44a58,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x2df1a66,0x1000120111100,[.raw 2 0x1fdf55f 25 0x2d2f322d022b6424021f021928180211020f120e6915013002]⟩,⟨2,0xbb78a1,0x110010200111,[.raw 2 0x35f7fd5 15 0x1930192e192d012b012a190b013302]⟩,⟨2,0x17f90f3,0x1001110121100,[.raw 2 0x1f5775f 26 0x12a02290128022614210a1f1e1a66180a140a11029815013102]⟩,⟨2,0x1f5aaae,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x5e1deaa,0x110001020011,[.raw 2 0x35fdff5 26 0x13102012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x2171e5b,0x1011011200011,[.raw 2 0x1d75ff5 15 0x19331930192d012b012a190b012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2044.length) := [(0xad79c,0,0),(0x15b0b7,0,1),(0x15af60,0,2),(0x15acde,0,3),(0x15ac88,0,4),(0x15ac94,0,5),(0x15af0c,0,6),(0x15af4d,0,7),(0x15aca9,0,8),(0x15b03f,0,9),(0x15b16c,0,10),(0x15acd9,0,11),(0x15ad12,0,12),(0xad91a,1,1),(0x15abd9,1,2),(0x15ac05,1,3),(0x15ad35,1,4),(0x15ad10,1,5),(0x15ae1c,1,6),(0x15af62,1,7),(0x15aab0,1,8),(0x15b154,1,9),(0x15b3c1,1,10),(0x15ad18,1,11),(0xaad7819d,1,12),(0x9b237fc,1,24),(0x37a8eab5,1,34),(0x13326044,1,50),(0xad6f2,2,2),(0x15af0a,2,3),(0x15af96,2,4),(0x15adb4,2,5),(0x15ae8f,2,6),(0x15afb1,2,7),(0x15af96,2,8),(0x15ae3c,2,9),(0x15aff2,2,10),(0x15ac5f,2,11),(0x15abf5,2,12),(0x3816a0cc,2,36),(0xfca1fc0,2,46),(0xb92ff5f7,2,48),(0xad894,3,3),(0x15b0e6,3,4),(0x15b0e6,3,5),(0x15ae42,3,6),(0x15ad33,3,7),(0x15b150,3,8),(0x15ac26,3,9),(0x15aab7,3,10),(0x15aff7,3,11),(0x5fd8640b,3,12),(0x18f2eb0,3,25),(0x37ab7f65,3,34),(0x9e52f1,3,42),(0x8bb0786,3,43),(0x355bda23,3,47),(0x663769e3,3,49),(0xad8d3,4,4),(0x15b103,4,5),(0x15adf9,4,6),(0x15abe9,4,7),(0x15b0ad,4,8),(0x15ab5a,4,9),(0x15aa49,4,10),(0x15ae84,4,11),(0x15ae0a,4,12),(0xad8e7,5,5),(0x15adc5,5,6),(0x15abcd,5,7),(0x15b032,5,8),(0x15ac97,5,9),(0x15ac75,5,10),(0x15afc3,5,11),(0x15afc9,5,12),(0xad772,6,6),(0x15afb2,6,7),(0x15ae9e,6,8),(0x15af2e,6,9),(0x15afae,6,10),(0x15ae4b,6,11),(0x15ae07,6,12),(0xad9ae,7,7),(0x15aeca,7,8),(0x15b018,7,9),(0x15af1b,7,10),(0x15ade2,7,11),(0x15adb2,7,12),(0xad93b,8,8),(0x15abca,8,9),(0x15aaf4,8,10),(0x15aec5,8,11),(0x15ad63,8,12),(0xad8ec,9,9),(0x15b28f,9,10),(0x15aec1,9,11),(0x15afa5,9,12),(0xad79c,10,10),(0x15b2fd,10,11),(0x15b3aa,10,12),(0xad62a,11,11),(0x15ac93,11,12),(0x11e2aa90,11,14),(0x18a8c42,11,43),(0xad6e2,12,12),(0x5e5f4c3,12,14),(0x9b5cf00,12,43),(0x348b1d44,12,47),(0x3ae9e094,12,49),(0x3d37708,14,18),(0xf6ba73,14,19),(0xbddf5d8,14,46),(0x67ba30,16,43),(0x2c9f1f0,16,45),(0x7aaca7,18,43),(0x22aa4d01,18,47),(0x3810b68,18,49),(0x24d5671f,18,51),(0x1f82bc,19,50),(0x297fb175,20,45),(0x21d07bd8,20,47),(0xd755e5f,20,49),(0x1666e73,21,29),(0xa1e16e7,22,24),(0x4145c66,22,29),(0x161c42a,24,31),(0x38ccb352,24,36),(0xba3003,24,43),(0x1717c8e4,24,45),(0x4fcc588,24,47),(0x552ebf0,24,49),(0x84e726a,25,29),(0xd17bc0,25,43),(0x8f8018b,25,46),(0x2bb4505,27,48),(0x59cfa5b,29,31),(0xb4d1973,29,39),(0x1b98e337,29,47),(0x22743269,29,49),(0x8c41a87,29,50),(0xf08d408,31,36),(0x3508e2,31,47),(0x2afb06f3,31,48),(0x91ddb13,33,36),(0x5d4cad0,34,43),(0x3bc4451c,34,51),(0x9f9286,35,43),(0x655d70e2,36,36),(0x3769f17,36,39),(0x49e3b2f0,36,45),(0xae8c7f0d,36,46),(0x21d1802d,36,47),(0x8647cdee,36,49),(0x1d2f5c67,36,50),(0xa766b,40,43),(0xeabe14,42,46),(0x17dd990,43,47),(0x5a14945,43,48),(0x18cb571,43,50),(0x435e5c97,46,46),(0x282d6f2d,46,50),(0x13f36506,48,50),(0x97ca24c,48,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x35dae,![17,8,24,-11,-4,-5,6,-8,-1,2,-40,39,32]),(0x41e95a0,![0,1,-1,4,1,0,-1,-3,-2,-1,2,1,3]),(0x7fdc7,![26,-27,35,-9,-14,-14,15,-23,4,12,-15,40,20]),(0xf8743,![6,-14,17,-3,-8,-24,9,40,17,-2,-11,-13,-23]),(0x4da00,![20,37,-3,-30,-34,-25,6,18,-33,34,40,-2,9])]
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
theorem conclusion : AffineWireTree.Solves t2044 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2044

namespace W113Vega13.C08.N2045
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2045
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2045.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3c173,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,80773,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013302]⟩,⟨2,83656,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x1e380,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x2a1ec,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,91891,0x1001110121100,[.raw 2 0x1f5775f 26 0x12a02290128022614210a1f1e1a66180a140a11029815013102]⟩,⟨2,45000,0x100101210001,[.raw 2 0x37dddfd 13 0x192f012b012a1907012d020904]⟩,⟨2,0x1df8c,0x110001020011,[.raw 2 0x35fdff5 26 0x13102012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,33484,0x1011010200111,[.raw 2 0x1d77fd5 29 0x192d082b022a012602de220a1d0a1a0a1646154614460e039017012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2045.length) := [(4043,0,0),(7546,0,1),(7472,0,2),(7999,0,3),(7967,0,4),(7662,0,5),(7252,0,6),(7637,0,7),(6965,0,8),(7285,0,9),(7844,0,10),(7416,0,11),(8149,0,12),(3126,1,1),(8270,1,2),(7857,1,3),(7938,1,4),(7890,1,5),(8078,1,6),(7611,1,7),(7729,1,8),(7763,1,9),(6515,1,10),(7746,1,11),(0x12b333,1,12),(0x1bc01,1,20),(33163,1,24),(3054,1,25),(7043,1,40),(94106,1,48),(3616,2,2),(7650,2,3),(7410,2,4),(7426,2,5),(7784,2,6),(7908,2,7),(8549,2,8),(7467,2,9),(8044,2,10),(7786,2,11),(6202,2,12),(3725,3,3),(7242,3,4),(6916,3,5),(8434,3,6),(7348,3,7),(7455,3,8),(8105,3,9),(7941,3,10),(8467,3,11),(0x1ba00c,3,12),(0x2c4ea,3,25),(0x5339e,3,36),(0x1cf22,3,37),(32205,3,43),(0x24c6a3,3,49),(0x33079,3,50),(0x138f1f,3,51),(3559,4,4),(7207,4,5),(8561,4,6),(7754,4,7),(7983,4,8),(8560,4,9),(7784,4,10),(8054,4,11),(7791,4,12),(3425,5,5),(9209,5,6),(6871,5,7),(8690,5,8),(8662,5,9),(7356,5,10),(9310,5,11),(7778,5,12),(2488,6,6),(7535,6,7),(6126,6,8),(6234,6,9),(8362,6,10),(5752,6,11),(7675,6,12),(0x5c5b3,6,18),(93093,6,20),(0x8dcad,6,24),(37503,6,42),(0x7e5d9,6,48),(0xa2603,6,51),(4413,7,7),(7894,7,8),(6877,7,9),(7478,7,10),(7730,7,11),(6240,7,12),(3403,8,8),(7301,8,9),(7367,8,10),(6611,8,11),(8226,8,12),(3347,9,9),(7723,9,10),(7153,9,11),(7658,9,12),(3498,10,10),(8164,10,11),(8741,10,12),(2773,11,11),(8018,11,12),(3533,12,12),(0x68391,12,17),(0x1edb8,12,33),(0x351e5,12,43),(0x3ecb6,12,49),(1812,17,25),(0x10b0ba,17,47),(7237,18,43),(51543,18,49),(5276,20,43),(0x81238,20,45),(0x40303,20,47),(0x2dcca,20,49),(75481,21,24),(0x22a72,21,29),(0x40f01,22,24),(1370,22,25),(0xa82fd,22,47),(58942,22,49),(8464,23,43),(14642,24,33),(0x754ea,24,36),(1493,24,43),(54842,25,29),(11667,25,31),(16651,25,33),(1949,25,43),(12684,25,46),(5545,27,47),(61761,29,45),(0x81552,29,47),(0x6ce52,29,49),(0x18934,29,50),(31849,29,51),(0x55286,31,48),(0x8b825,33,36),(2153,33,40),(0x26a46,33,48),(65895,34,43),(0x567e5,36,39),(0xf8825,36,45),(0x13263f,36,46),(0x236413,36,47),(0x13d595,36,49),(0x344ff,36,50),(0x146e91,36,51),(79,40,43),(13820,42,47),(9607,43,45),(91751,43,47),(0x1c6e7,43,48),(0x1d20b,48,49),(33805,49,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(10213,![2,1,-1,1,0,-1,0,-2,0,1,-2,3,4]),(62,![17,16,-19,14,-11,-31,18,3,-20,-9,40,12,-21]),(1788,![9,7,-17,11,2,8,6,-40,-5,11,12,12,29]),(663,![6,-24,9,-9,-14,-12,40,9,18,30,-22,12,16]),(253,![37,14,1,-4,-12,-40,0,23,-30,-2,20,4,16]),(326,![6,20,-27,18,-5,22,-14,5,13,3,30,-40,-38]),(0x19b47,![0,1,-1,0,1,2,1,-4,0,4,0,-1,3]),(915,![13,25,-23,-8,-17,-38,37,-10,19,11,22,40,-24]),(84397,![4,-1,-2,0,3,-1,-1,-1,-2,0,-1,0,-1]),(1640,![13,28,14,-15,-22,-16,-9,21,-40,19,26,-14,22])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2045 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2045

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve2045 : AffineWireTree.Solves t2045 goal := N2045.conclusion
theorem solve2044 : AffineWireTree.Solves t2044 goal := N2044.conclusion
theorem solve2043 : AffineWireTree.Solves t2043 goal := AffineWireTree.combine t2043 l2043 goal solve2044 solve2045
theorem solve2042 : AffineWireTree.Solves t2042 goal := N2042.conclusion
theorem solve2041 : AffineWireTree.Solves t2041 goal := N2041.conclusion
theorem solve2040 : AffineWireTree.Solves t2040 goal := AffineWireTree.combine t2040 l2040 goal solve2041 solve2042
theorem solve2039 : AffineWireTree.Solves t2039 goal := N2039.conclusion
theorem solve2038 : AffineWireTree.Solves t2038 goal := AffineWireTree.combine t2038 l2038 goal solve2039 solve2040
theorem solve2037 : AffineWireTree.Solves t2037 goal := N2037.conclusion
theorem solve2036 : AffineWireTree.Solves t2036 goal := N2036.conclusion
theorem solve2035 : AffineWireTree.Solves t2035 goal := AffineWireTree.combine t2035 l2035 goal solve2036 solve2037
theorem solve2034 : AffineWireTree.Solves t2034 goal := N2034.conclusion
theorem solve2033 : AffineWireTree.Solves t2033 goal := N2033.conclusion
theorem solve2032 : AffineWireTree.Solves t2032 goal := N2032.conclusion
theorem solve2031 : AffineWireTree.Solves t2031 goal := AffineWireTree.combine t2031 l2031 goal solve2032 solve2033
theorem solve2030 : AffineWireTree.Solves t2030 goal := AffineWireTree.combine t2030 l2030 goal solve2031 solve2034
theorem solve2029 : AffineWireTree.Solves t2029 goal := N2029.conclusion
theorem solve2028 : AffineWireTree.Solves t2028 goal := N2028.conclusion
theorem solve2027 : AffineWireTree.Solves t2027 goal := AffineWireTree.combine t2027 l2027 goal solve2028 solve2029
theorem solve2026 : AffineWireTree.Solves t2026 goal := N2026.conclusion
theorem solve2025 : AffineWireTree.Solves t2025 goal := N2025.conclusion
theorem solve2024 : AffineWireTree.Solves t2024 goal := N2024.conclusion
theorem solve2023 : AffineWireTree.Solves t2023 goal := AffineWireTree.combine t2023 l2023 goal solve2024 solve2025
theorem solve2022 : AffineWireTree.Solves t2022 goal := N2022.conclusion
theorem solve2021 : AffineWireTree.Solves t2021 goal := AffineWireTree.combine t2021 l2021 goal solve2022 solve2023
theorem solve2020 : AffineWireTree.Solves t2020 goal := AffineWireTree.combine t2020 l2020 goal solve2021 solve2026
theorem solve2019 : AffineWireTree.Solves t2019 goal := AffineWireTree.combine t2019 l2019 goal solve2020 solve2027
theorem solve2018 : AffineWireTree.Solves t2018 goal := N2018.conclusion
theorem solve2017 : AffineWireTree.Solves t2017 goal := AffineWireTree.combine t2017 l2017 goal solve2018 solve2019
theorem solve2016 : AffineWireTree.Solves t2016 goal := AffineWireTree.combine t2016 l2016 goal solve2017 solve2030
theorem solve2015 : AffineWireTree.Solves t2015 goal := AffineWireTree.combine t2015 l2015 goal solve2016 solve2035
theorem solve2014 : AffineWireTree.Solves t2014 goal := AffineWireTree.combine t2014 l2014 goal solve2015 solve2038
theorem solve2013 : AffineWireTree.Solves t2013 goal := AffineWireTree.combine t2013 l2013 goal solve2014 solve2043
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
    have v1212 : Valid t1212 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 5255 (by decide))
    have e1212 : evalLinear l1212 x = signedMass w 5294 := eval_mask w 5294 l1212 (by decide +kernel)
    have v1213 : Valid t1213 x := by
      refine push_valid 38 t1212 ⟨l1212, false⟩ x v1212 ?_
      change 0 ≤ evalLinear l1212 x
      rw [e1212]
      exact hpos 5294 (by decide)
    have e1213 : evalLinear l1213 x = signedMass w 2364 := eval_mask w 2364 l1213 (by decide +kernel)
    have v1214 : Valid t1214 x := by
      refine push_valid 38 t1213 ⟨l1213, false⟩ x v1213 ?_
      change 0 ≤ evalLinear l1213 x
      rw [e1213]
      exact hpos 2364 (by decide)
    have e1214 : evalLinear l1214 x = signedMass w 5767 := eval_mask w 5767 l1214 (by decide +kernel)
    have v1784 : Valid t1784 x := by
      refine push_valid 38 t1214 ⟨negLinear l1214, true⟩ x v1214 ?_
      change 0 < evalLinear (negLinear l1214) x
      rw [evalLinear_neg, e1214]
      exact neg_pos.mpr (hneg 5767 (by decide))
    have e1784 : evalLinear l1784 x = signedMass w 4412 := eval_mask w 4412 l1784 (by decide +kernel)
    have v2012 : Valid t2012 x := by
      refine push_valid 38 t1784 ⟨negLinear l1784, true⟩ x v1784 ?_
      change 0 < evalLinear (negLinear l1784) x
      rw [evalLinear_neg, e1784]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e2012 : evalLinear l2012 x = signedMass w 3155 := eval_mask w 3155 l2012 (by decide +kernel)
    have v2013 : Valid t2013 x := by
      refine push_valid 38 t2012 ⟨l2012, false⟩ x v2012 ?_
      change 0 ≤ evalLinear l2012 x
      rw [e2012]
      exact hpos 3155 (by decide)
    exact solve2013 x (fun j => hw.nonneg _) (weights_mass w hw) v2013
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
