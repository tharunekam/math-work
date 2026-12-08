import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1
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
def t2643 := AffineClosure.negative t2281 l2281
def l2643 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t2775 := AffineClosure.negative t2643 l2643
def l2775 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2776 := AffineClosure.positive t2775 l2775
def l2776 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t2777 := AffineClosure.positive t2776 l2776
def t2778 := AffineClosure.negative t2776 l2776
def l2778 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t2779 := AffineClosure.positive t2778 l2778
def l2779 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,1]
def t2780 := AffineClosure.positive t2779 l2779
def l2780 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2781 := AffineClosure.positive t2780 l2780
def t2782 := AffineClosure.negative t2780 l2780
def t2783 := AffineClosure.negative t2779 l2779
def t2784 := AffineClosure.negative t2778 l2778
def t2785 := AffineClosure.negative t2775 l2775
def l2785 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t2786 := AffineClosure.positive t2785 l2785
def l2786 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t2787 := AffineClosure.positive t2786 l2786
def l2787 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t2788 := AffineClosure.positive t2787 l2787
def l2788 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2789 := AffineClosure.positive t2788 l2788
def t2790 := AffineClosure.negative t2788 l2788
def t2791 := AffineClosure.negative t2787 l2787
def t2792 := AffineClosure.negative t2786 l2786
def t2793 := AffineClosure.negative t2785 l2785
def l2793 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2794 := AffineClosure.positive t2793 l2793
def l2794 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t2795 := AffineClosure.positive t2794 l2794
def l2795 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t2796 := AffineClosure.positive t2795 l2795
def l2796 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2797 := AffineClosure.positive t2796 l2796
def t2798 := AffineClosure.negative t2796 l2796
def l2798 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2799 := AffineClosure.positive t2798 l2798
def t2800 := AffineClosure.negative t2798 l2798
def t2801 := AffineClosure.negative t2795 l2795
def t2802 := AffineClosure.negative t2794 l2794
def l2802 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2803 := AffineClosure.positive t2802 l2802
def t2804 := AffineClosure.negative t2802 l2802
def t2805 := AffineClosure.negative t2793 l2793
def l2805 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t2806 := AffineClosure.positive t2805 l2805
def t2807 := AffineClosure.negative t2805 l2805
end W113Vega13.C04

namespace W113Vega13.C04.N2777
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2777
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2777.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x16c509854ba63f58fd02c,0x10120101100,[.raw 2 0x3ddf75f 25 0x13202142f052e052d012b021804170412040f0e0d0a0c2315]⟩,⟨2,0x332cf896014c69d778550,0x1010210101100,[.raw 2 0x1df775f 30 0x132020c04732f192e192d032b32241021421d2418101314120a0d01e617]⟩,⟨2,0x10360c703a1997f294d75c,0x10210101100,[.raw 2 0x3df775f 30 0x132020a30372f062b019624341d1e1840120410040e220d01c80c01cd17]⟩,⟨2,0x11a8d596b508770ec1fd40,0x1011012000011,[.raw 2 0x1d77ff5 23 0x13002282f0f2e0f2d022b1a200a17041206110a0f5013]⟩,⟨2,0x7c429b4c46f33c8942440,0x1101021010011,[.raw 2 0x177ddf5 25 0x142f052e052d012b021804170412040f0e0d0a0c2315013202]⟩,⟨2,0x780b7107e5862bfdf89a8,0x1011010200110,[.raw 2 0x1d77fd7 15 0x1930012b012632221909012e020004]⟩,⟨2,0x5a5c5444682e159456830,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102012e02]⟩,⟨2,0x58aad926c8a653c84d9fc,0x1001010200111,[.raw 2 0x1f77fd5 35 0x1fa3002932f02932d0b2b062a01fa2304a6220a196e180a163c0e04bf17012e020a04]⟩,⟨2,0xa7eee5236a3162f3ff578,0x100102111100,[.raw 2 0x37df55f 23 0x282f0f2e0f2d022b1a200a17041206110a0f5013013002]⟩,⟨2,0x5fc86f5edf82e35b9ba68,0x101201010011,[.raw 2 0x377ddf5 30 0x732f192e192d032b32241021421d2418101314120a0d01e6170132020c04]⟩,⟨2,0x8dabd5aa6535d888c3c5c,0x1010102111100,[.raw 2 0x1ddf55f 25 0x3730192e1e2d012b18200a180214020d320c280a3715012f02]⟩,⟨2,0x14a9f92d8ae3df78acb9c,0x1011010001121,[.raw 2 0x1d77f5d 11 0x13102192e012b01291907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2777.length) := [(0x5c5f572fcf0cb29d76c0,3,38),(0x78b5f80445f4b9e3c690,12,41),(0x2f5074d420f807738aab4,13,13),(0x42d59d4b090d330650de8,13,18),(0x70e74f0c79a7b2478cc98,13,22),(0x1423f4504359d6c33cbe9c,13,49),(0x98f636933e89c6eded3c0,14,36),(0x10f444c1f829da049636cc,14,46),(0xbbc568ba2869178d5f980,14,49),(0x5c5e698c71d74bf889e48,15,15),(0x13db489f69da7cc9f36428,15,35),(0xce0b4e528a9186a8951d0,16,34),(0x13cd3e23def6c7ea8648c,16,43),(0xff600ec4c42b16cdb40bc,16,45),(0xf65c8e7e5f03301e0850,17,43),(0x152346e6bbeaded9434774,18,18),(0xb01da60246d889b258a80,18,24),(0x1b9ae17cbf230fe791170,18,25),(0x9631a3ae92ffd916aa388,18,26),(0x29f750d41bae2021565a8,18,43),(0xee10ce0e4587e539a2a4,19,43),(0x20c325bbf9f5e50ee4804c,19,45),(0x6112513f21ac374b247f8,20,24),(0x4b20520fbdb50778907a8,21,47),(0x1a817edc18011f2d04c570,22,24),(0xe82ff4f672d8f0f0088a0,22,45),(0x4798ab6de40ec97907060,22,47),(0x32c06e3d85f52b1bec1c78,23,34),(0x4d01071bc5bad6e7ce888,24,25),(0xbb41cbd6d8e3f1089d48,24,28),(0x18126fbfff462779285f38,24,48),(0x1cace5010e01b90c0eec8,26,26),(0x53daa09a619ffad849ac8,26,34),(0x6b4cc167a45454dadc38,26,35),(0xc8bd7e782b47f6ec1bac,26,43),(0x6374f2156ac7c11903754,26,46),(0x13ecb8927f36e4721dd50,27,29),(0x884ddce99e95985a70008,27,50),(0x170cf563dc609fd6d3c68,28,33),(0x682ca2dccfbb8bd52bbc8,28,36),(0x1dd0689bb104f74fa9990,28,43),(0xbae03c643ad594233335c,28,45),(0x3b2a9394139920cf3b12c4,28,46),(0x24d5521b1bd0b850d84648,28,47),(0x8cbaa5d2f533e653393a0,29,29),(0x49f594ddff4f5891a77c,29,38),(0x9b9620672855059db840,29,39),(0xccd91d9bbff1420315094,29,40),(0x20afa5a394810ed06b3998,31,34),(0x17f55aa88bca4131ee1910,31,35),(0x30915e7e31bc49399de54,31,44),(0x3b97c03cc2a83959d1fd44,31,49),(0x5abc37b3c43435c7bfd68,32,33),(0x43fa2947d69f00c11838,32,43),(0x280b708e2d5c28a9bf0cc4,32,45),(0x194c306c8a866186436958,32,47),(0x1a9fe52c21ac516b10d3d4,32,50),(0x3125a11a2c9ccbbec3ec8,33,33),(0x3b74c550ba520fa3bf8bc,35,43),(0x348f7d2a6f385441f5dcc,36,38),(0x1d4dcded04196e242ea4c,36,42),(0xa10295906fb92a9a648cc,38,46),(0x234866093706448ad804,38,47),(0x26cfb08022cc8f3eeaa0,39,43),(0xa463e011bf616a17f2ca,39,45),(0x48907cdc2786d99bd39a,39,47),(0x91a45e7ef08cee86252,39,48),(0x15c8e7ee558f9104b659c,39,49),(0x21d3fad3f564e639d88e,41,45),(0x709598c24a7695cbfde16,41,47),(0x1b997ec00982986c4013a,41,48),(0x33fcd23a7cec92279657c,41,49),(0x1a21b06714917a2269a4,42,43),(0x24e84c346e052ead40826,42,46),(0xfcde1ee0ba0c87aaa4b4,42,48),(0x279d85622a772a4c4397,43,43),(0x26765b9006afb781a993a,43,46),(0x1e9b6ec130299cfaded52,43,47),(0xb42c6739826fdb0a5a010,48,48),(0x466a9fa7b56283d0db8b43,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2777 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2777

namespace W113Vega13.C04.N2781
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2781.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x148900b9cc09019eb0af0,0x1011012000011,[.raw 2 0x1d77ff5 23 0x13002282f0f2e0f2d022b1a200a17041206110a0f5013]⟩,⟨2,0x164b0993acda82a0948d8,0x101001010021,[.raw 2 0x377ddfd 31 0x135024b30462e032b01962402210220021902171e16201404101e0f01a019]⟩,⟨2,0x6fecf796bd76061ccaa8,0x101012000011,[.raw 2 0x3777ff5 27 0x12f0219340a337830322e3c2d022b2620141804140e0f0a0a5517]⟩,⟨2,0x7122770e918a7e32fb00,0x100102111100,[.raw 2 0x37df55f 23 0x282f0f2e0f2d022b1a200a17041206110a0f5013013002]⟩,⟨2,0x32afe8a7c7488f173100,0x1010102111100,[.raw 2 0x1ddf55f 27 0x19340a337830322e3c2d022b2620141804140e0f0a0a5517012f02]⟩,⟨2,0x19f2ec5d96d2d7c9bfc0,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102012e02]⟩,⟨2,0x2b03957caf28de80ad80,0x1011012000111,[.raw 2 0x1d77fd5 23 0x3c30192d142c012b0c20021b021a0a180c0e3c13012e02]⟩,⟨2,0xe057357281a2c0a40438,0x1001010200111,[.raw 2 0x1f77fd5 35 0x1fa3002932f02932d0b2b062a01fa2304a6220a196e180a163c0e04bf17012e020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2781.length) := [(0x5450f2190f570daad498,3,42),(0x2225bc5e90f1188ca6ed0,7,29),(0x5c4303371d3b8b4a55c0,13,29),(0x6fe82df2024951ebb6fc,13,45),(0x26bb9537e19d350485298,13,47),(0xbacb6c032b861b232270,13,49),(0x34bae16788a70287a05e0,13,53),(0x1bf0622ab67bff942f080,14,36),(0x13240f98f54dc7e258936,14,45),(0x48ef781b0eabe92a01380,14,48),(0x212798dcb2412d1cd1420,15,34),(0x4dcfc1c34f468e80c462,15,45),(0x79c3e0926dc43ff14d80,15,47),(0xbc82bd5737e925b8eda0,15,49),(0x1d2e745240d02e576ab0,15,53),(0x8cfef7df312a8ceac540,16,36),(0x32a5b44c68dbc22d57096,16,45),(0x291f283a0f40060e1d098,16,47),(0x1d03ed4a26edd2c708ff0,16,49),(0x1076c90c8519b5d1f4e20,16,52),(0x9ed955ba8c9ab71c8290,20,24),(0x10b6856ea81f1c44007e8,20,47),(0x3a5d33823005a5d522580,21,34),(0x3d81034a467afc877980,22,22),(0x4423946d5850fa851c9c0,22,36),(0x389a636bd749b2e0838,22,39),(0xb08c8ce526100492128,22,43),(0xe23336fb30d4bd4e05b0,22,52),(0xe4b8be011ac3fb8841e0,23,24),(0x2ee067fad8c50604f8ec0,23,34),(0x22885a3adc524f85863d8,23,49),(0x615eb0940ab9e435c980,24,25),(0xee287aeb1585aaadf710,24,34),(0x3552d903c6fd0ffe10b8,24,43),(0xc11d5e01b690b2a2cf28,24,45),(0x2e668a1e2823d3b79c748,24,46),(0x6c7fe6f4a55718f3c758,24,47),(0x2f81d2c5d52a99826f2b0,24,48),(0x76f628474eca4dd287f8,24,50),(0x2e9f33b7d88163de43b20,24,52),(0x1d3f34bf80ec5429513e8,25,47),(0xcddfdce2c1cbe9b9eff8,25,49),(0x18722caa0c33a680e480,26,45),(0x54893357cfe70708b5c0,26,47),(0x186e24f19dfed3b425898,27,46),(0x1f1fede3a3af0e42a8d0,28,43),(0x8e7930d959a6c6dcbd50,29,36),(0xb387cbfa4140fdcb5788,29,45),(0x1da9746cd209341361a60,29,47),(0x147120e2de76042f7dc38,29,48),(0x12598329a35586a827890,31,34),(0x1a51cee661a4c22c24a70,31,49),(0xe6da802fcd80ecdabb80,32,32),(0xccf481b35c282f67750,32,40),(0x210349e26027a80439d8,32,43),(0x2e2148e5b4fa038032b30,32,46),(0x2bbadbcf1942efb1e798,34,38),(0x1a06d90e748e0190d3f8,34,43),(0x3c82c525b4bbaa9641cc0,35,52),(0x28cd31a9bb639e3a7e40,36,39),(0x260a871fc8a35ff2b230,36,41),(0x850d7d7c3e76a8d21c18,36,42),(0x1e27ad5889611891314,39,43),(0x683112c97853769f51c,39,46),(0xd182fbb51c1a7496a54,39,52),(0x5884f0b5e737e10144ea0,40,40),(0x16a9a7df18a9dfb3ce58,41,48),(0x293e301b5f7692adeec,41,49),(0x158d4130cd222517f44,42,43),(0x12cfb67dd83e87bcb86c,42,48),(0x8ccb2c5bbc3950aeee0,42,49),(0x39c0a4ef49cca08658c,43,43),(0x23290dd14a673b5ae129,43,45),(0x546899c2221e35a550a8,43,47),(0x1203b0b58935ea510c14,43,49),(0x669e19a13dca7aec5260,43,52),(0x869007e7a0135b9fd7f,45,47),(0x6c145eec4156401982da4,45,50),(0x137cc04c7dfeb7d2b998f,45,52),(0x6ac4c8d8fcc36f3420c21,45,53),(0x102b55b91bd1be99be2dc,46,47),(0xd07c96772b8fbc8eebf58,46,52),(0x196929284f3fd6b57988,48,48),(0x6c494fe78625e33679790,48,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2781 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2781

namespace W113Vega13.C04.N2782
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2782
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2782.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xf8d8c082e5b0a243864728,0x1011012000011,[.raw 2 0x1d77ff5 23 0x13002282f0f2e0f2d022b1a200a17041206110a0f5013]⟩,⟨2,0xe107b03bde87566c6ce820,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013502]⟩,⟨2,0x775163040dbd7d9643e482,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013502]⟩,⟨2,0x2867b9c33c250d2593e798,0x1010120111100,[.raw 2 0x1ddf55f 8 0x135020404012f02]⟩,⟨2,0x3e16c84a66fb4575ff61a6,0x1010210101100,[.raw 2 0x1df775f 29 0x13502193201872f192e192d022b322418214a1d2c1818130a12028e17]⟩,⟨2,0x15216ad9b510f8f03425ea,0x1010120101100,[.raw 2 0x1ddf75f 8 0x13502012f020404]⟩,⟨2,0xaad01cc9fd9c71e75bda1a,0x1010102111100,[.raw 2 0x1ddf55f 27 0x53519340f337830322e3c2d022b2620141804140e0f5517012f02]⟩,⟨2,0xe53ee39d0ae0dab47abeec,0x1001010200111,[.raw 2 0x1f77fd5 37 0x1fa3002932f02932d0b2b062a01fa2304a6220a196e180a163c0e04bf1701350133012e06]⟩,⟨2,0x108559a0cdc30802f6308a,0x1000110101120,[.raw 2 0x1fd775f 29 0x143505322d30192f232e142d022b1e241e220e180c101e033c19013302]⟩,⟨2,0xb73ac567d40f3a8de76538,0x100102111100,[.raw 2 0x37df55f 23 0x282f0f2e0f2d022b1a200a17041206110a0f5013013002]⟩,⟨2,0x17f177307b5eaa302792ea,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1930012b012632221909012e012d012c06]⟩,⟨2,0x5082eb3602337cd0d938a8,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102012e02]⟩,⟨2,0x7ef4aca098027c2605cdca,0x110101010021,[.raw 2 0x35dddfd 31 0x1330224040f3519341930192f0f2e022b28231e2216180210020f46033719]⟩,⟨2,0xf5b0f494093c357bc85ac,0x1001012000111,[.raw 2 0x1f77fd5 19 0x1930192f192d012b0126190b01350133012e06]⟩,⟨2,0x100e661f42848bfa25fea4,0x100100111120,[.raw 2 0x37df55f 29 0x52f0f2e012b14220221041d021a021802120210040f0a031919013002]⟩,⟨2,0x485a3eb28cdc6757f2ff06,0x111001210010,[.raw 2 0x357ddf7 21 0x19331930192e012b01263222190d0135012f012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2782.length) := [(0x1ae379bd517ac7704851d2,3,42),(0x2e9837bcf8b826d6b661ec,13,13),(0x2c88ef32f7e026408e1f15e,13,47),(0x55a2e1495b7db12689a39a,13,49),(0xbad849598d7ce08397c4e0,13,52),(0x447b37409f87d5e2a40de6,14,49),(0x8314cfd06267282712ea5c,15,15),(0x65b4d837e339633216c268,15,31),(0x16aacf061267d4d3f0344,15,33),(0x11b84ad1f05273d40a8b8a,15,45),(0xb807dd2c18ddc7ed1b1bcc,15,52),(0x248806e87bcdf6ab8a1c522,16,45),(0x810f7cd51fd1b285d4c18,16,47),(0x418c3830122f2b1ed415c8,16,49),(0x9ad1ac2c41a20dfe82717c,16,53),(0x11a6e1c08e7145b094a7ed8,17,45),(0x1e31cdd49920854404dc1bc,17,46),(0x523cadea60342bef7f2a0c,18,26),(0x241b8bf9447640e59acef0,18,43),(0x12ffc444abc0be51eccfb96,20,47),(0x38ad5cc8ca8480f360fb84,22,24),(0x2274c9e1356986bce834b4,22,47),(0x28f680f11ec03c8c35e93cc,23,34),(0xd44cec8f01d41df4f93b2c,23,49),(0xef3f549e3a85b062f377e,23,51),(0x275024fd8eaca5994cee2e,23,52),(0x6dde71086926be142fbca0,24,24),(0x1621732dd5b6c30b81d3478,24,25),(0x91fc35ee27c41c77b51cd8,24,29),(0xad592495ecc47f9e72b68c,24,40),(0x43c8a4f83320657fecd6,24,43),(0x121baee1fee63fc207c6afa,24,48),(0x148a87c9d8bab3a1099b3ac,24,52),(0x1e1ac5e1e9ffdc2f7145410,25,52),(0x392b6d381f1cb9ba5a2fb0c,26,45),(0x69e4605f1fc231fc2a4fe0,26,46),(0x21571b2462bdd8e41c1ecec,26,47),(0x838261a20a0d3a6d99a0fc,26,49),(0xdd4099f1b8eea34d64f658,27,29),(0x9c0152c60f6faf17bc01f0,28,40),(0x3edd820fa82d2c19f4e8e,28,43),(0x40777c1a14bdf01aed83b80,28,46),(0x21d525561606994cf9d548,29,29),(0x242df16353e721e9a03560,29,32),(0x155c18827154b400573c630,29,40),(0x4d823c2f12a2888d4b2e3a,29,47),(0xa6684cbacc68447ba3f0ce,29,48),(0x5ddfe211ab155879ff03c,31,34),(0x89605fc324be8ff5399138,31,49),(0x10f23c4a2e40de3dd5335ba,31,51),(0x258cc0d3de0889ca66018,32,32),(0x324f4492f1db8cadfe8ec6,32,43),(0x5f0474f2b6f02f414e96ec,32,46),(0x52494b5e301ba478a7c6de,33,45),(0x80a145042394ea027b9750,33,47),(0x198d9916c18234aa91937a,34,39),(0x813b16888f3e9c19f4be40,34,43),(0x4905dbf0e016a290c75e8,35,39),(0x1470dd12d84f14cb15a488,35,43),(0x773edcaa19736dcfba98f,38,45),(0xb85f09ba63e988e46d6271,38,46),(0x4c815c7eb94692ae19048,38,52),(0x6078efcf350915b6d2154,39,43),(0x13560891d3e149143a144b,39,47),(0x6146e3241d76dbac390faa,39,49),(0x99c056c86ccdfbaf088ae,39,53),(0x5e39223eec95d8a80d91e7,41,47),(0x1cf1da2cdcf6954083a30,42,43),(0x1bfa296635195a7c9efef1,42,45),(0x4ac8f657066197624e5832,42,46),(0x377945da0506284f750a73,42,48),(0x42d54cb9e80ba9aa6eec57,42,53),(0x19d31f88eb88f67c41da4,43,43),(0x8535fe73f2ace1c07bf60,43,46),(0x4200ed8176954a24df5918,43,47),(0x5951621c6a070ac34c1e929,50,50)]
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
theorem conclusion : AffineWireTree.Solves t2782 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2782

namespace W113Vega13.C04.N2783
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2783
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2783.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xe22ee3211139cc78,0x1011012000011,[.raw 2 0x1d77ff5 28 0x130021934412f282e282d022b2e200a1f0a1904121a110a0f01b417]⟩,⟨2,0xb462f8ee91367578,0x111001020011,[.raw 2 0x357dff5 8 0x133020134020c04]⟩,⟨2,0xb1b14235286fab0,0x1101001020011,[.raw 2 0x177dff5 8 0x132020134020a04]⟩,⟨2,0x74ca2ebeb62a37ac,0x100102111100,[.raw 2 0x37df55f 28 0x1934412f282e282d022b2e200a1f0a1904121a110a0f01b417013002]⟩,⟨2,0x213e895430cb0e04,0x100120111100,[.raw 2 0x37df55f 8 0x134020b04013002]⟩,⟨2,0xad9069c1a46b68,0x1011010200110,[.raw 2 0x1d77fd7 15 0x1930012b012632221909012e020004]⟩,⟨2,0x2dc30bb2233333b8,0x1000110121100,[.raw 2 0x1fd775f 8 0x134020c04013302]⟩,⟨2,0xa9b50c04f7daaa4,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102012e02]⟩,⟨2,0xa5b9f2e3f989af0,0x1011012000111,[.raw 2 0x1d77fd5 36 0x2ac3401963107843002ac2d122b0196280d260a2132203c1d461502ac0e09c919012e02]⟩,⟨2,0xc1bbb6017ec53290,0x1001010200111,[.raw 2 0x1f77fd5 35 0x1fa3002932f02932d0b2b062a01fa2304a6220a196e180a163c0e04bf17012e020a04]⟩,⟨2,0x335db0abe04054ac,0x1011010001121,[.raw 2 0x1d77f5d 11 0x13102192e012b01291907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2783.length) := [(0x1a000899dd82bc68,3,42),(0x23b18f2a0919addd0,10,32),(0xf74329f292c0fdc0,12,13),(0x1693ccad4869b6e38,12,50),(0x2e4284820793f4698,13,34),(0x11f497f87294d0000,13,47),(0x143e9ab6625cbf254,13,49),(0x77f35cd85270f7d88,14,36),(0x8d74a761c3a6873a,14,47),(0x954029361f543ea0,14,48),(0x21b5f8ba00d14c4f8,15,36),(0xa139dd13a700bb4,16,43),(0xb86145f1ad8008a0,16,47),(0x106226f198d2dbb50,16,49),(0x955ad6aa6a33438,17,43),(0x13d710e49b60cc7c8,18,24),(0x6d091a4a21a3678,18,29),(0x97fa04bb39746e0,18,43),(0x1602989557e6e6580,18,45),(0xe2dd736da8f0a2ae,18,47),(0x1207d62a9be101990,18,49),(0x89ac39e39217a8,19,43),(0x14e74ff771468b8a8,19,47),(0x165bc9ecc4b467858,20,45),(0xfd69738b15ce7950,20,47),(0x602a7b400a914b78,21,34),(0x3c904259e24d8bf4,22,49),(0x18ba8ecc62388bc90,23,34),(0xa001f12355be2c90,24,24),(0x9d9fa6b10d54f810,24,34),(0x334c5361817ab48b8,24,36),(0x163ea72037ec1618,24,43),(0x22370b7ae60e97724,24,47),(0x28a5c61c24fc3a3f0,24,48),(0x696c039189cddf40,25,48),(0x153e0b7e5d59dec,26,43),(0x925d776748cf0514,26,49),(0x2619b2940c6fddb60,27,34),(0x14927557888658e8,27,36),(0x13522ceacdbec8c4,27,46),(0x22a6b46ee975865c,28,43),(0x319bdd8ece115e448,28,46),(0x4b477a68390b15b8,29,29),(0x1a32c6ddce38862e8,29,34),(0x217a5427cfa372d50,29,36),(0x1fff3274c6f724c0,29,40),(0x42dc4f6207c2545c,29,45),(0x24e6ad751f96ff88c,29,46),(0x864bd1a338a9063a,29,47),(0x3575623cae1aa6bf0,29,48),(0x49992ffd205fd428,31,49),(0x1dd26ada2cab2d20,32,32),(0xe6b8e0363fa0a866,33,47),(0xdf4c1448be249f90,33,49),(0x35814fcfef21caa8,34,41),(0xc2571587becff24,34,42),(0xc6d986a66609338,34,43),(0x7737eccfbd7910e30,34,45),(0x2963d490e7df1d470,34,48),(0x73083db0003c3627c,36,45),(0x5b8b22c793fa84f58,36,51),(0x3afa13f10d62d5da,38,46),(0x2c83add9c5fe8,39,43),(0xd79bcf6c487010,39,52),(0x1ca3f75520a0c54e,41,49),(0x1e2ea4c81135df4,42,43),(0x35767a3baca4057a,42,46),(0x260f2e16d59d324a,42,48),(0x36eab3e4b910dbc,43,43),(0x1c64a368ba2bee4e,43,46),(0x2501b9c3a19f410ac,45,46),(0x1a8faf1f7ed6a62bb,45,47),(0x2972e95aed421671e,45,48),(0xe7aab71eed32fb8,45,49),(0x5200f3516b4f8aaa,45,50),(0x3bd76b82a9812dd76,47,48),(0x26b4e055699f4d101,47,49),(0x1560226cd913b0fe,47,50),(0x449e6923f8200f554,48,48),(0x1912668c853c95a8,48,50),(0x2c2a2038f352c388a,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2783 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2783

namespace W113Vega13.C04.N2784
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2784
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2784.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xcc797aeaa48018940d5c96,0x1011012000011,[.raw 2 0x1d77ff5 23 0x13002282f0f2e0f2d022b1a200a17041206110a0f5013]⟩,⟨2,0x18559a6e3bf1bf54851b818,0x1000210101100,[.raw 2 0x1ff775f 24 0x133020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x3275579c3006350c5af1c8,0x111021010011,[.raw 2 0x357ddf5 8 0x12c020404013302]⟩,⟨2,0x81d2c850a7368ca9da9f68,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013302]⟩,⟨2,0x1d88729a5f4a5ac30397cc,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13302482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x6fc34f65bc179186622ae,0x101012000011,[.raw 2 0x3777ff5 25 0x12f023730192e1e2d012b18200a180214020d320c280a3715]⟩,⟨2,0x9cbc7ac30466a9111e6f06,0x1001010200111,[.raw 2 0x1f77fd5 35 0x1fa3002932f02932d0b2b062a01fa2304a6220a196e180a163c0e04bf17012e020a04]⟩,⟨2,0xa9e83247e7719aebddaea,0x1001012000111,[.raw 2 0x1f77fd5 17 0x1930192f192d012b0126190b012e020a04]⟩,⟨2,0x964b835d9b9c1f866b8a14,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133020404012c02]⟩,⟨2,0x3ffceb662c71af8bcce590,0x100102111100,[.raw 2 0x37df55f 23 0x282f0f2e0f2d022b1a200a17041206110a0f5013013002]⟩,⟨2,0x4cf719ab3e291a076b98f6,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13102012e02]⟩,⟨2,0x304540c8a9b200f589cb2a,0x1011010200011,[.raw 2 0x1d77ff5 25 0x130022204282f0f2e0f2d022b1a200a17041206110a0f5013]⟩,⟨2,0x3bd6524108bd3d8ca32b56,0x100102111000,[.raw 2 0x37df57f 29 0x12e0205313730052f192d0f2c012b0c20021b0a1802150a0e020d3c19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2784.length) := [(0x3b83a3f631d2a48435fcf6,3,38),(0x6779140f6e4932a8f3811c,13,14),(0x1716a6d040f7d5f241ad0de,13,47),(0x16b87b66aa31fec6b44748,14,33),(0x1eccf0244045982dc61d9e,14,49),(0x27403e3f9eb5c09addc4,15,15),(0x266e7ff21b0343e516e6c8,15,31),(0xc14e19abff7186bc558d5c,16,32),(0xeebcb5473ee08f4d86d40a,16,45),(0x1d99cea7167c0bb4111e646,16,49),(0x9aab28988857d62fe5a14,17,43),(0x2ba55ad0208a717b869596,17,45),(0x3c6d1aa0410d9f36c30ef0,17,46),(0x5082ff5c1eed8b37fc42a4,18,24),(0x676022c1f8485f45d87aac,18,26),(0x3c5d08fdbd3204e39fa20,18,43),(0x1c3b1f39c4ddfd92c51e2a,18,45),(0x58dc589f8af5a70ec2afde,18,47),(0xe949f27499ca4a7bec6656,18,50),(0x9b734433c91d0171de4e2,19,47),(0x55643494812811577618fa,20,47),(0x61cee35884b8fdca47b54,22,24),(0xb464d5e6d45dcf46b114d0,22,25),(0x6bb452959405303784b418,22,26),(0xd5c8bc6767e68389ffcc4c,22,31),(0x8d900ad8c15d9c320a5502,22,47),(0xc441373e198cc30654d4,23,34),(0xc95a1c1ddbfab15efad7c,23,45),(0x4eeac3a7d016e068b78dcc,24,24),(0x148c1e71cc42ff1c3e1e70,24,25),(0xaf2ae80481862cd27f04e0,24,40),(0xea0c820211e471ff51a76,24,43),(0x16a0d3b054d6351057323e,25,49),(0x44e56243ecbd0fc1136f3c,26,26),(0x80876756ec671559943eb8,26,45),(0x85c0f3383738c8e7d3595e,26,49),(0x19aba90a8dddbf7459104fc,26,50),(0xeb034a60b020a2e0e990ec,26,51),(0x39cda8fc10bd1b86510f6,27,43),(0x903f1d0624a48c644cfa48,28,28),(0x1c0072161efb52a3df59f58,28,29),(0xa1f7dc796a3d3ebf75e88e,28,40),(0x13628f39475044bd45e0de,28,43),(0x19ee86f318e9e584c0a5550,28,46),(0x223727739f57f764ef71f66,29,40),(0x3e6e31ff139004204073ce,29,43),(0xa6a5666b8f123667c02f08,29,47),(0x10425a7503b3174f5bbcb34,30,34),(0x6f2288cb0d293b5dfeba6e,30,45),(0x8839c813bc36c53c638fe8,30,49),(0x1439e7f49028eae0a664d48,31,35),(0x888b3761d05afb08fb794a,31,45),(0x9f1a32d54c1d1d4775436c,32,32),(0xff7d10cb8027a2425a204,32,43),(0x226804954e812f3ad14054,33,35),(0x12deab6ddef961763c6da82,33,47),(0x1f0518217ab414bf78683c,33,51),(0x10e947294e35bf53a1cb82,34,39),(0x2fce58752a5a17894e2f00,34,41),(0x475a37369c7b206fa4ede8,35,38),(0x1f956537f5c6299ccb47a,35,39),(0x35c95b77c3790248f92cc6,35,41),(0x789fae610643d1afc211a2,38,46),(0x2f365a12b01e1dcfc746d7,38,48),(0x5bcef8fb939b43001610de,38,51),(0x24330bc31d277b3e7fa95,39,43),(0x1d04e0921f342c41ecc705,39,45),(0x4f1704cbd2cee2a579addc,39,47),(0x10406bb9b98ff657549eb9,39,49),(0xf0196618178812056a579,40,43),(0x152fe80b9fad3a6d322e90,41,49),(0x2c81658586bb9158f56850,41,51),(0x1a5935e1cbd4526056555,42,43),(0x16ed071c42e74f0c794c42,42,46),(0x1f12258864049015c6699c,42,48),(0x971efc14ab2e883a60005,42,49),(0xf5d02135306085b05034,43,43),(0x24e6b101a50c271181c467,43,46),(0xbe09c7725990cbb7936574,50,50)]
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
theorem conclusion : AffineWireTree.Solves t2784 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2784

namespace W113Vega13.C04.N2789
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2789
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2789.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x12d0d27bd93036847de437c,0x11012000011,[.raw 2 0x3d77ff5 24 0x1320202ac2e02932d062b052706263c0e320d320c02ac11]⟩,⟨2,0xc0af1308b1906f925d1b9e,0x1011012000011,[.raw 2 0x1d77ff5 25 0x130021931192f192e192d012b012614200a1f0a1a0a116415]⟩,⟨2,0xb6a317941a934c625dc8b8,0x11021000011,[.raw 2 0x3d7dff5 23 0x13202142f052e052d012b021804170412120f0a0c2313]⟩,⟨2,0x3fab2585d0208d542022b86,0x101001020011,[.raw 2 0x377dff5 27 0x135021e321e30192e1e2d012b02200a180214180f280a0a043c17]⟩,⟨2,0x11e079c98f2bd5b1357f6a,0x1101001010021,[.raw 2 0x177ddfd 33 0x135020c0428320a2e012b282428220620021f0618021604140410040f1e032d1b]⟩,⟨2,0x15c7835950b22fe82541f6,0x1100102111100,[.raw 2 0x17df55f 24 0x2ac2e02932d062b052706263c0e320d320c02ac11013202]⟩,⟨2,0x1a0741c96c1b4612cb65fe,0x1100120111100,[.raw 2 0x17df55f 23 0x142f052e052d012b021804170412120f0a0c2313013202]⟩,⟨2,0x350900c3831742195cf268,0x1011012001011,[.raw 2 0x1d77f75 31 0x1300203041434143201f031142f4b2d032b34200e1b0e1a1e182c0e01f017]⟩,⟨2,0x14e9b739ee991721f32f3c,0x1100102110100,[.raw 2 0x17df5df 26 0x2ac3102932d062b052706263c0e320d320c02ac110132020304]⟩,⟨2,0x245712d5814ef0f0bafdd2,0x1100120110100,[.raw 2 0x17df5df 29 0x1e3437311430192f192d012b0a2402190c18160f020e3c170132020304]⟩,⟨2,0x13be6b0be5b4bd3c9a34036,0x1100100111120,[.raw 2 0x17df55f 29 0xa2e052d012b0a22021d021804120410020f040d0a0c0a031419013202]⟩,⟨2,0x1806ccd13e85470f52b7dbc,0x1111010000211,[.raw 2 0x1577ff5 15 0x134021932192e192d012b0126190b]⟩,⟨2,0x14f538175a9cbe98c6af7f8,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1930012b012632221909012e012d012c06]⟩,⟨2,0x32437b238e94be768f145e,0x1011010201110,[.raw 2 0x1d77f57 19 0x1930012b012632223203190b0131012d012c06]⟩,⟨2,0x3cf8dd68b431412634d50,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013102]⟩,⟨2,0x7693d9c15abaef5eed9500,0x11021001011,[.raw 2 0x3d7df75 29 0x1320203041e3437311430192f192d012b0a2402190c18160f020e3c17]⟩,⟨2,0x3eda4f4f50cc0d075d16b2,0x200101111000,[.raw 2 0x3fdd57f 6 0x12e02013402]⟩,⟨2,0x32a72348e6ca15e87610a2,0x100102111000,[.raw 2 0x37df57f 23 0x12e0219323230192d012b01260a210a180a15140e6413]⟩,⟨2,0x57d6797047380efe32a146,0x100101210000,[.raw 2 0x37dddff 25 0x13102012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x2083bca07f6840470ee5c8,0x1100101010021,[.raw 2 0x17dddfd 19 0x1350224020c061932012b012632223203190b]⟩,⟨2,0xa2af8168f5865f8daea52e,0x1100101011021,[.raw 2 0x17ddd7d 19 0x1350224020c0203081932012b012632221909]⟩,⟨2,0x220ba3c9e537bac7beb4fc,0x101111200,[.raw 2 0x3fdd57f 15 0x1932192e192d012b0126190b013402]⟩,⟨2,0x10410025011c7b9eb8c81e8,0x1010110101120,[.raw 2 0x1dd775f 31 0x4b30462e032b01962402210220021902171e16201404101e0f01a019013502]⟩,⟨2,0x6aad586aed64e7f7f042e2,0x10110101120,[.raw 2 0x3dd775f 33 0x28320a2e012b282428220620021f0618021604140410040f1e032d1b0135020c04]⟩,⟨2,0x24d4e618b2f2dee52073be,0x101111002,[.raw 2 0x3fdd57f 10 0x132012e012d06013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2789.length) := [(0x59341847364d506566c1692,13,53),(0x1b51f067f0355df2562667e,14,45),(0xb26730a2cf487462efb8d0,15,15),(0x1fa1c493a4fd3c464bf33c,15,31),(0xc6d01a030eb4bc2331a108,15,32),(0x4c3fd5187b5196b4493f27a,15,45),(0x224f9662d3604f5ac323ac6,15,52),(0x8294d27199f6359314618,16,16),(0xb8f9f019f4f664e936cecc,16,31),(0x8a40dd312847e8e4672908,16,32),(0x117759c0af4b7da46c3e22,16,43),(0x2af7cc4a1a49d5ea3ed695c,18,18),(0x1059cd2699017aee737fc2c,18,23),(0x252a270899a7d45a41df400,18,24),(0xc72a6cc46458376417a004,18,25),(0xd5ed19ced402f46d11b13a,18,43),(0xd2cab3ad926b110f5aa2d6,18,46),(0x22af3dc06614bbaacb6d7c8,20,24),(0x39225333ffed359922260,20,43),(0x250630d4cad20cc5b0ba220,20,47),(0x2cca13018ef2bc13bee66c,20,50),(0x1d88aa6a99858b7440f438e,21,50),(0xb106737d18d13e7e19a498,22,22),(0x92a2837fc0a9a7d648f8fc,22,24),(0x1f4748e2f202d6c0c9d6352,22,47),(0x13d36c4d56b0961bde9ff8c,23,48),(0x5d17455dee00bc28846080,24,24),(0x99a75df0457eecfb675fc,24,39),(0xb8a7ce07e0c3f3f9867f7c,25,48),(0x3872025c68c1eefde109978,25,52),(0xcfb8900be6edaeb0b0a38,25,53),(0x32b718c2140df0d1fa7d48,26,34),(0x287691b7a3af21b568c2a18,26,45),(0x169b12b44b6f567e82d9f898,28,36),(0x2f619176a2fc056fd85804a,28,46),(0x42c12cf5eecba82434076c,29,29),(0x2cdcd94c72613845016b90,29,43),(0x4e5b6029ea3c9777e7eaffa,29,47),(0xb814ef979a9188150ff4c4,31,32),(0x887a3d12ab0a5c1061b740,31,33),(0x62a920a4431f472c5c58b8a,31,52),(0x155a38eb864b7651913de78,32,32),(0x9a15592966e4ca9d690eac,32,45),(0x126308e782e387eaa1a2ec4,33,45),(0xa8651add11b18ac0cdeb32,34,42),(0x8b2695d2226d43d909017a,36,38),(0x5badbc19b9a2ec37b71560,36,43),(0xb3fb74d4a3408e1860b395,38,45),(0x59e57cc7a7e81a1f944669,38,48),(0xb3a83408710d892231327a,38,49),(0x10d9fa85b1067a9030358dd,38,50),(0x4ec4401fb5fddc88a67db,39,43),(0x49d9a7a5bfd27c26edc196,39,46),(0xc7dff075ef7d31c506db6,39,48),(0x832d9b4c333ff25e74cd7a,41,45),(0x6536beaaebc220e279c25d,41,47),(0x51b462b46385d5ea17d06,41,50),(0x5252a78ba8528e3980435,42,43),(0x7719743af16c81cba9e143,42,45),(0x4e8c6224d6bd86bdbb32e1,42,46),(0xd39fec844872fad334f6b1,42,50),(0xc81535e2614f759f16b8c,43,43),(0xfb4f7252540078c525f97,43,47),(0xf7e794b15940ea294f940c,43,48),(0xbc43bf8218f976bf640fca,43,49),(0x8cdae26cab073060d2c168e,48,48)]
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
theorem conclusion : AffineWireTree.Solves t2789 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2789

namespace W113Vega13.C04.N2790
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2790
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2790.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x8e5c0e0ed86cadf445ce70,0x11021000011,[.raw 2 0x3d7dff5 23 0x13202142f052e052d012b021804170412120f0a0c2313]⟩,⟨2,0xe3f265e158e85b45500686,0x11012000011,[.raw 2 0x3d77ff5 24 0x1320202ac2e02932d062b052706263c0e320d320c02ac11]⟩,⟨2,0x71cc40fae6774d98fa042,0x11011000021,[.raw 2 0x3d75ffd 29 0x132020a2e052d012b0a22021d021804120410020f040d0a0c0a031419]⟩,⟨2,0x10e81bbb78050fdc90719d4,0x1010210101100,[.raw 2 0x1df775f 28 0x13502732f192e192d032b32241021421d2418101314120a0d01e617]⟩,⟨2,0x619450e213c34c26f2633c,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502013302]⟩,⟨2,0x77deb80c3098b1be3b18e4,0x1100120110100,[.raw 2 0x17df5df 29 0x1e3437311430192f192d012b0a2402190c18160f020e3c170132020304]⟩,⟨2,0xea3fec445957e64cdd44bc,0x121001010011,[.raw 2 0x377ddf5 6 0x13302013502]⟩,⟨2,0x99f6238e17b3578146ae3e,0x1111010000211,[.raw 2 0x1577ff5 15 0x134021932192e192d012b0126190b]⟩,⟨2,0x294486c19ce41f07beb010,0x1100100111120,[.raw 2 0x17df55f 29 0xa2e052d012b0a22021d021804120410020f040d0a0c0a031419013202]⟩,⟨2,0x50b6309d14c846311641ac,0x101021010011,[.raw 2 0x377ddf5 8 0x12f020404013502]⟩,⟨2,0xe36fe6742e3de3cf8c385e,0x1001010200111,[.raw 2 0x1f77fd5 39 0x1963403903003a92f03a92d112b0c2a04a62304a6220a1901aa180a1606eb1701350133012e06]⟩,⟨2,0x24182cc1041ecbc407fda0,0x1011010200111,[.raw 2 0x1d77fd5 35 0x2ac340196327d3001962d062b012906d2223c1d3c18461601f0153c0f089a19012e02]⟩,⟨2,0x1a63a852d03efd5381e362,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1930012b012632221909012e012d012c06]⟩,⟨2,0x258f2b8946705e3e0b934,0x101201010011,[.raw 2 0x377ddf5 28 0x732f192e192d032b32241021421d2418101314120a0d01e617013502]⟩,⟨2,0x1a27c09bc42df11f805b2e,0x11021001011,[.raw 2 0x3d7df75 29 0x1320203041e3437311430192f192d012b0a2402190c18160f020e3c17]⟩,⟨2,0x82e4afdd21e95c4a3e7258,0x100102110100,[.raw 2 0x37df5df 31 0x1434143201f031142f4b2d032b34200e1b0e1a1e182c0e01f0170130020304]⟩,⟨2,0x72499ec23a85140182b0bc,0x100102111100,[.raw 2 0x37df55f 25 0x1931192f192e192d012b012614200a1f0a1a0a116415013002]⟩,⟨2,0x1cc0bf5ae979a5781f9f46,0x10102111100,[.raw 2 0x3ddf55f 29 0x143514331e321e30192e1e2d012b1a200a1802140a043c17012f020c04]⟩,⟨2,0x79821e2ba652db3409d28,0x111002010011,[.raw 2 0x357fdf5 19 0x1330219351930192f192e192d012b0126190f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2790.length) := [(0x234f53a29f62421dce8eb0,3,31),(0xab0a189d03b1578f84f934,13,18),(0x11ed31e4ab25e8896a5ed54,13,51),(0x237aa29184fc06a515065f4,15,34),(0x21d4a49031c63e0ca1884dc,15,52),(0x2ad535afeb2ad2ff1a011c,16,31),(0x182f3c2494d6e792aa5d6a,16,43),(0x2ea54d1a82dc681b4b1d768,16,45),(0x4a2d3083806a20755faa40,16,53),(0x1a1ddac6c29bcb146427b2,17,43),(0x1f75de323150df66e5d8894,18,18),(0x157638aafc30a2b37127520,18,24),(0x4347913b5229c05cfcc944,18,43),(0x1c3b01155414244e09fcca,19,43),(0x9067fb90f7f91028ec6360,19,47),(0x227b104d1d72106f72c270,20,24),(0xcc2798cc55d8d91d7cb0ea,20,47),(0x160bd2751fd9213966750bc,22,23),(0x669e0525d345bebdc4e220,22,24),(0x265a9b7c39ea8b903f6eb0,22,31),(0x1be85315cf787ffed7eba18,22,36),(0xb955f09952e449b45d81c,22,43),(0x945a735317b688396b755c,22,45),(0x2bba2c77e91cd4728898288,22,47),(0xe13dc80817fa2f3c83c08,24,24),(0xe8af998e195da05d4f3104,24,25),(0x14699cede1153317619257c,24,29),(0x3f9abd1057c23d5600cdc1c,24,34),(0xcb5d80097c42513a0baf2,24,43),(0x99ad0d6be395ae814a9430,26,34),(0x1ffc3cce99df6ac28b862,26,43),(0x13aaa5b7470c426373622be,26,47),(0x685ebc879016fd14e5cc8e,26,52),(0x1355f6509738e19fb4be234,27,34),(0xd1855797dc325d81402a98,28,29),(0x35f90564816d51223728f0,28,33),(0x115f818dd231b943970a9ac,28,36),(0x2968650dea47d0479790d4,28,43),(0xfd29a612ce7e7ed7badf96,28,45),(0x2f0de01e09fcbeeac1e370e,28,46),(0xc252f7153a99977fda4028,29,29),(0x1cdfd216a21a2cf951d69c,29,32),(0x569f3680483f661e7027f1e,29,47),(0xa4a1a0cccbff9c63aac38,31,31),(0xe514c3427baab125ab6c54,31,34),(0x263ec2d60e2b8f00cfcbef8,31,52),(0x15a8d14743d02c81e33fe4,32,33),(0x5371f1275396d3df26b934c,32,36),(0xc192c171063ccd205c9ba,32,43),(0x26142002e014ecb949e808,32,45),(0x32c988f2d3180421c68d28,34,41),(0x1afa7d35d26be6c9af99d2,34,42),(0x9a58da8c0a8d8eb0899c1c,38,46),(0xb590ab9df6193accb6acf,38,48),(0x27f68d17a2d9bb5baffd15,38,49),(0x2376a3db693dc4aa3b6ec,39,43),(0xeb641b69aec6b4a5d6aac,39,45),(0x2d9c75743f0b8c14cdf5b6,39,47),(0x1721b34b0424908689badb,39,48),(0x27ad5fe0440751304b56a9,39,50),(0x582696119dcd60a59efa56,39,53),(0x5df2b3034cbbd2bc79a81c,41,45),(0x3054ff3e032467fdefbe8e,41,47),(0x16e38b6e5faf81adf34ebd,41,50),(0x2409c774db7314741fa8b,42,43),(0x3286b8c357a045eadd10dc,42,45),(0x1b8013c18d26774cb258df,42,46),(0x21ae13ebd6065964a085b6,42,49),(0x26cce3f017eaf033ea87db,42,50),(0x44a01c6749657ae43cc94,43,43),(0xecdad7d95b54e6604ff77,43,49),(0x606012a06da573b622df3c2,48,48),(0x1f2bb49ea7b12958a7e676f,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2790 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2790

namespace W113Vega13.C04.N2791
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2791
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2791.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x130c71486685cbe0,0x111001020011,[.raw 2 0x357dff5 21 0x1330214341430142f142d012b08180217120f2d11]⟩,⟨2,0x180be1c64227664,0x111021000011,[.raw 2 0x357dff5 21 0x12c0214341430142f142d012b08180217120f2d11]⟩,⟨2,0x421b18584d875e0,0x11021000011,[.raw 2 0x3d7dff5 24 0x132020f34502f0f2d042b06180e171412480f1e0c018213]⟩,⟨2,0xa26f6cb28a42822,0x1000120111100,[.raw 2 0x1fdf55f 21 0x14341430142f142d012b08180217120f2d11012c02]⟩,⟨2,0x18a3ea34291461c,0x111001010021,[.raw 2 0x357ddfd 21 0x1330214341430142f142d012b0818021712102d11]⟩,⟨2,0x26a8068fbdcd83a,0x1100120111100,[.raw 2 0x17df55f 24 0xf34502f0f2d042b06180e171412480f1e0c018213013202]⟩,⟨2,0x12853e3a02e6d5a,0x1111012000111,[.raw 2 0x1577fd5 27 0x12a0329012703261e210a1f1e1a0a160a1201880e02d415013402]⟩,⟨2,0x4edd75f000ecd6,0x1100100111102,[.raw 2 0x17df55f 8 0x12d020b04013202]⟩,⟨2,0x1940e544cc581a2,0x1100102111100,[.raw 2 0x17df55f 31 0x1b434052d072b04210220021f06194812081104104a0f4a0e01c819013202]⟩,⟨2,0x5720aed5030fa34,0x1011010200111,[.raw 2 0x1d77fd5 33 0x196327d3001962d062b012906d2223c1d3c18461678153c0f780e05ee19012e02]⟩,⟨2,0x9773cd884d000da,0x1011010200110,[.raw 2 0x1d77fd7 15 0x1930012b012632221909012e020004]⟩,⟨2,0xbe6e31b58d307d8,0x102111000,[.raw 2 0x3fdf57f 27 0x13402012a0329012703261e210a1f1e1a0a160a1201880e02d415]⟩,⟨2,0x294dc3b6a1bff3a,0x1011010201110,[.raw 2 0x1d77f57 17 0x1930012b012632223203190b0131020004]⟩,⟨2,0x364ec2036c3e3a4,0x1000110121100,[.raw 2 0x1fd775f 21 0x14341430142f142d012b08180217120f2d11013302]⟩,⟨2,0x1fbd39bf2947e74,0x100101210000,[.raw 2 0x37dddff 25 0x13102012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x1432101268a9bcc,0x100101210001,[.raw 2 0x37dddfd 17 0x1310200041930012b012632223203190b]⟩,⟨2,0x18e0b0f5b01fd3a,0x1000110101120,[.raw 2 0x1fd775f 21 0x14341430142f142d012b0818021712102d11013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2791.length) := [(0x5bc8a8f5b184390,3,13),(0x1b35ea32176a5804,3,15),(0xb6c3db1583eb5ac,3,16),(0x89acfd708a46558,3,18),(0x2390f558802864b4,3,22),(0x4ef3c7dda3cc37e8,3,29),(0x1587f845e77978d3e,9,52),(0x2632fe8b93bf4da4,11,15),(0x25469c4062a624f8,12,13),(0x3daf3aa750f05054,12,14),(0x1528820fb5c6fe10,12,17),(0x17dba7e69328b788,12,18),(0x68b5452f59969a74,12,24),(0x128c3c0d6322244,12,43),(0x158ca9cb67286fbac,12,51),(0x2668663ba331dbc,13,29),(0x4f3ef798eb27be0,14,14),(0x92daa7ef826d28,14,31),(0x3ffad06ce6666e18,14,36),(0x15f8e3da1e4e6f0,14,43),(0x2abbf51725f99594,14,47),(0x111928b5d10c820,15,22),(0x1654fdff2525fc0,15,34),(0x1173e30cb4c6caea,15,45),(0x3951491de786de8,15,47),(0x5665ca38603b040,16,22),(0xe4a82f905cad774,16,34),(0xaa04a48aac08fc2,16,45),(0x5660cb44d37e42e,16,47),(0x91a6c8d2ea4e84,17,47),(0xe45cdf2988533c,18,18),(0xebf0ac50aad9324,18,24),(0x1007a1a8b2ebe60,18,43),(0x169a9b4b8bd22148,18,45),(0x3bbbf9dd53e30310,18,47),(0x21a9a3ed35da41d4,18,52),(0x5eb72998a896386,19,45),(0x65ea14656d8180c,20,24),(0x260d8190a5bed2a,20,43),(0x4cf3a49928bb7dc,20,47),(0x70a10d2a9a6dc70,20,52),(0x732be034ce83acc,22,29),(0x266f3aa02db4867c,22,34),(0xc095cb1407d0074,22,47),(0x3b606795851cee68,22,48),(0x20bcd77f89de22a,22,50),(0x5bc8a8f5b184390,23,34),(0xee743380260af6c,24,24),(0x16f2550a778bd67c,24,34),(0x2a279e7d8a05f67a,24,45),(0x4e5527d4c167a168,24,47),(0x5c29875f99df22c,24,52),(0x165811231f1c3c04,27,36),(0x2427de6339b7de48,28,36),(0x36f50d71e7dd9a4,28,52),(0xb6817e3b4368c3c,29,29),(0x51d20d25515859b0,29,34),(0x1db899226cc69f0,29,43),(0x1fe4b88ef77148f8,29,47),(0x289234ba070433a4,29,48),(0x1b88ff7ce874778,31,31),(0x89acfd708a46558,31,34),(0xff61c4a227b0686,31,45),(0x1c1c75eadb0766b4,32,36),(0x894f175b06d0d4a,36,38),(0x1134ccd8527065c,36,43),(0x15d23fdc2896287,38,50),(0xacda72e9a38aaf,41,45),(0x9da3d91d4f6f65,42,45),(0x496d53f7c13694,42,50),(0x5bb541c9727164,43,47),(0xa02b7b500d1e3b,43,48),(0x2cd2546b8982bc19,45,45),(0x15a8979acbe4feab,50,50)]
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
theorem conclusion : AffineWireTree.Solves t2791 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2791

namespace W113Vega13.C04.N2792
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2792
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2792.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x8bca72c9b4dc299194,0x11012000011,[.raw 2 0x3d77ff5 27 0x132026933042b04212a2004192a1204110210020f020e280d7317]⟩,⟨2,0xc1d61c9010e4b55a9c,0x11021000011,[.raw 2 0x3d7dff5 26 0x132020f33412f0f2e0f2d042b06180e171412420f060d018215]⟩,⟨2,0x1c0be1038709859041c,0x1011012000011,[.raw 2 0x1d77ff5 25 0x130021931192f192e192d012b012614200a1f0a1a0a116415]⟩,⟨2,0x210b75b0af889b4774,0x1010210101100,[.raw 2 0x1df775f 30 0x133020a04732f192e192d032b32241021421d2418101314120a0d01e617]⟩,⟨2,0x6e3247bd9ab35009508,0x1000210101100,[.raw 2 0x1ff775f 24 0x133020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x2bd44d9816df1adc94c,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013302]⟩,⟨2,0x1dfe609e629fad2b7e4,0x1000120111100,[.raw 2 0x1fdf55f 25 0x1e331932192e192d012b022102190c180c0f0a0d3c15012c02]⟩,⟨2,0x214cde42507b3cc5bfc,0x1001010201111,[.raw 2 0x1f77f55 31 0x3a93303a92f112b062a06273c1f02de1a03901601e6120dbd130131020a04]⟩,⟨2,0x19bf899d7ad8bfad7d8,0x1011012000111,[.raw 2 0x1d77fd5 23 0x19323230192d012b01260a210a180a15140e6413012e02]⟩,⟨2,0x1f73766f1ae05dad04,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013102]⟩,⟨2,0x1344265649aa4f14a0c,0x100102110100,[.raw 2 0x37df5df 33 0x143201a031142f372d032b1c20081c061b061a1618080f240e01a0190130020304]⟩,⟨2,0x35bad7941b1aa23e38,0x11012001011,[.raw 2 0x3d77f75 26 0x13202030402ac3102932d062b052706263c0e320d320c02ac11]⟩,⟨2,0x2eec722bcc5c4c40f0,0x100102111000,[.raw 2 0x37df57f 23 0x12e0219323230192d012b01260a210a180a15140e6413]⟩,⟨2,0x3852075a325f7b59648,0x100101210000,[.raw 2 0x37dddff 25 0x13102012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x4d4dfddaf43d5bcdcc,0x1100100110120,[.raw 2 0x17df5df 27 0x14331431032b2822081d061308120e0f080d280c37150132020304]⟩,⟨2,0x3c06a3428b6d2f3264,0x101210001,[.raw 2 0x3fdddfd 21 0x1320131012d06192c012b01263222320c3203190d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2792.length) := [(0x154de129e2bce598a60,3,26),(0xf1133d5e94fd143150,3,33),(0x49efe1af59115a8770,12,38),(0x30b96cafa7bb8a21c48,13,14),(0x1b1529c8fb9ee5841f0,13,18),(0x3e202dea1dd3422c0e8,13,47),(0xe15cfd38562fe9288,14,15),(0x8302824c86e3f32410,14,31),(0x28e757c255f33c5f960,14,46),(0x21f92f7f51dc51d6d78,14,49),(0x21f7da895409b9a7028,14,51),(0x1fbb97fa538a3c91a00,15,15),(0x3b80ea6d0ef807fd5a8,15,22),(0xa0b1d90e81515854c8,15,31),(0x293afabf90eaa72d5a,15,43),(0x5ff2ab1791bb1a55d94,15,51),(0xa8b1cb896dddb62e20,16,32),(0x233f178b4dfd4a46f6,16,43),(0xf36a95d7e1891cef8,16,45),(0x321f9703e392dd65a0,17,43),(0x1f7e583c17864ceec98,18,18),(0x2b1fba288d361e32618,18,24),(0xecc5c95b34c8a22860,18,26),(0x3b7dcb0f70bbab9590,18,43),(0x413d1a1aa5d5a144fa,19,43),(0x50486687a8bb2088ff8,20,50),(0xee489e6c790b4a25d8,22,22),(0xd8c129fa8109dd16b8,22,23),(0x22fb0e5b3b998c4b440,22,26),(0xf9012231daa2903938,22,31),(0x106c7cefce10c8f5538,22,33),(0x16859bc66bb2fca0b4,22,41),(0x2e64e41ae8fcce4b44c,22,45),(0x5f2e9de6ddcee19126c,22,50),(0x12f154ff9dab2cfa2f8,24,25),(0x2c92e59eb1b4d13ef00,24,26),(0x2de0af123fe76136710,24,29),(0x4caeb443edc5e67e468,24,34),(0x3b4775dc427e81c500,24,43),(0x1486507f2a5487289e,27,43),(0xc60a6ddfc258d8d298,28,28),(0xc8cd97cccf9cf8dd580,28,29),(0x53b8063bc5caf32f68,28,43),(0x5fa544dee4ba77846b8,28,46),(0x8f8c4cdef92373df020,28,49),(0x1f9e6ac13048b0ea958,28,51),(0xb20323266ff406a550,29,32),(0x320353962ecf9feb908,29,35),(0xf70bfe2a61262b009e,29,43),(0x34680d3e3f2366af16c,29,46),(0x66e43beaa722ed05478,29,47),(0x12423558e9d2a0a4080,30,45),(0x39899880af06f54718,31,32),(0x21e4b7361b08a9cb28,31,33),(0x19289874bd8aa86bf00,32,32),(0xb7952d12ce878bbe28,32,33),(0x1358031006d6aa1792,32,43),(0x21549989304cfa64324,33,45),(0xaf3b5d612c59e5feb4,33,51),(0xa183ca82c33cf16f2c,34,41),(0x7f50ca4bee2b9d4388,34,42),(0x6d68c446dc29f01f40,35,41),(0x68d804f9ca857675c0,38,48),(0x1a355df78644f24d7b2,38,49),(0x1c4e96bd0e2b5be5fe4,38,51),(0x1fca0507c186bd1382,39,45),(0x5ff78c12a3abaceac8,39,47),(0x1313be3074269cd4c,39,50),(0x1145783dea6e8cfb53a,41,45),(0x5bb67f2209756e8ba6,41,47),(0xaaf54a5af34e40e56,42,43),(0x504fda0c900d06274a,42,45),(0x7fb40d399e8e1764a0,42,50),(0x77a7ea0f6cf117061,43,43),(0x66c8776a23f30c7493,43,49)]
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
theorem conclusion : AffineWireTree.Solves t2792 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2792

namespace W113Vega13.C04.N2797
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2797
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2797.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4aec7,0x111021000011,[.raw 2 0x357dff5 8 0x12c020133022404]⟩,⟨2,0x2be43,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13602012e020904]⟩,⟨2,71158,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13602012802]⟩,⟨2,0x2d7f4,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1930012b0126322219090136012e012806]⟩,⟨2,78245,0x1011010201110,[.raw 2 0x1d77f57 23 0x19331930012b01273222320a3203320f01360131012806]⟩,⟨2,11559,0x100102111100,[.raw 2 0x37df55f 25 0x1931192f192e192d012b012614200a1f0a1a0a116415013002]⟩,⟨2,8151,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,56242,0x1001010201111,[.raw 2 0x1f77f55 28 0x1933642f4b2d022b0227141a0a1732160a120a1001c8150131020a04]⟩,⟨2,65453,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133022404012c02]⟩,⟨2,20966,0x1210100111100,[.raw 2 0x1ddf55f 8 0x132020a04012f02]⟩,⟨2,15205,0x100102110100,[.raw 2 0x37df5df 28 0x7d3303c23101962d062b01263c203c1b0a1a3c0e03c2130130020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2797.length) := [(23347,0,0),(46296,0,1),(46585,0,2),(46456,0,3),(46287,0,4),(46353,0,5),(46228,0,6),(46597,0,7),(46958,0,8),(46325,0,9),(46533,0,10),(46051,0,11),(46457,0,12),(23292,1,1),(46187,1,2),(46306,1,3),(46741,1,4),(46286,1,5),(46533,1,6),(46299,1,7),(46318,1,8),(46715,1,9),(46263,1,10),(46561,1,11),(46789,1,12),(23194,2,2),(46384,2,3),(46326,2,4),(46446,2,5),(46609,2,6),(46522,2,7),(46687,2,8),(46488,2,9),(46594,2,10),(46230,2,11),(46170,2,12),(23264,3,3),(46512,3,4),(46489,3,5),(46387,3,6),(46426,3,7),(46483,3,8),(46371,3,9),(46413,3,10),(46499,3,11),(46428,3,12),(0x26dfc,3,20),(0x7471e,3,22),(0x1be4f,3,24),(0xe93e7,3,27),(0x2a1f1,3,31),(49239,3,38),(0x1516e6,3,45),(0x194e0e,3,51),(0x6ddd2,3,52),(23480,4,4),(46252,4,5),(46139,4,6),(46174,4,7),(46415,4,8),(46504,4,9),(46016,4,10),(46576,4,11),(47102,4,12),(23327,5,5),(46601,5,6),(46468,5,7),(46138,5,8),(46350,5,9),(46586,5,10),(46586,5,11),(46067,5,12),(23299,6,6),(46429,6,7),(45965,6,8),(46333,6,9),(46543,6,10),(46635,6,11),(46042,6,12),(23302,7,7),(46633,7,8),(46342,7,9),(0x1afde6,7,10),(46268,7,11),(46230,7,12),(23781,8,8),(46273,8,9),(46378,8,10),(45667,8,11),(46663,8,12),(23213,9,9),(46273,9,10),(46524,9,11),(46614,9,12),(0xa6d04c,10,10),(46346,10,11),(45908,10,12),(0x26840a,10,34),(0xebbe79,10,36),(0xc95fe,10,44),(23507,11,11),(46478,11,12),(23732,12,12),(0xb31fb,12,47),(11916,13,43),(0x1bb9d,14,46),(11048,15,43),(34925,15,48),(4862,16,43),(0x42085,16,48),(0x59199,16,54),(15369,17,43),(0x33b29,18,47),(0x38f44,18,48),(0x31253,18,49),(3299,19,43),(85288,19,48),(44944,20,43),(19612,20,45),(0x4884f,20,48),(0x4c193,20,53),(14191,22,43),(0x86f8c,22,46),(0x6b6d5,22,54),(0x68402,23,48),(0x35e779,24,34),(0x29d080,24,36),(0x28a87,24,45),(0xd56f9,24,48),(0x5fa51,24,51),(0xebfc8,26,48),(92400,27,48),(0x10cc11,28,34),(0x14570f,28,46),(0xd57f0,28,48),(0x65d7a,28,49),(0x3b084,29,36),(0x4b41c,29,45),(0xfe46d,29,47),(0x4a616,29,51),(0x51043,29,54),(75941,31,34),(30226,32,43),(0x1d14c0,34,40),(0x710ab,34,44),(0x6c3b9,34,45),(0x52213,34,51),(2106,35,43),(0x4759ca,35,54),(0x14acb7,36,45),(0x3ac5c6,36,54),(72361,39,47),(57412,39,49),(4554,41,43),(37667,42,48),(6549,43,50),(0x12ef29,44,54),(0x3a78c,45,46),(0x255773,45,47),(0xa9d4f,45,48),(0x2b96fb,45,50),(0xbdf34,46,52),(0x87f83,47,49),(0xccbfd,47,54),(0x8dc50,48,52),(0x2edc1,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(57959,![1,-1,0,0,-4,1,1,-3,1,1,-1,2,1]),(915,![6,-17,11,0,-29,13,12,12,0,-9,22,-8,-40]),(534,![18,-4,8,0,-1,-11,-15,7,40,-4,-1,-27,8])]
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
theorem conclusion : AffineWireTree.Solves t2797 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2797

namespace W113Vega13.C04.N2799
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2799
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2799.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1305d6b487ed231b8b23f9a,0x1011012000011,[.raw 2 0x1d77ff5 25 0x130021931192f192e192d012b012614200a1f0a1a0a116415]⟩,⟨2,0xb3abbd913e6fd087518a6,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x10cc5b2b8075b65de1177ce,0x111021000011,[.raw 2 0x357dff5 8 0x12c020133022404]⟩,⟨2,0xa219cc9a621c4e3a0de9f2,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x137e40208acb6fcb75ecbfa,0x101001010021,[.raw 2 0x377ddfd 31 0x1370246364b30032b01962402210220021902171e16041420101e0f01a019]⟩,⟨2,0x184bc22b4919ed23077193c,0x101001020011,[.raw 2 0x377dff5 10 0x1370201330224020a06]⟩,⟨2,0xd090e8d8811586097a18ba,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x8b0611daa16df1eb5e771a,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13402013602]⟩,⟨2,0x13af262786dadbb0ebe4b8,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1930012b012632221909012e012d012c06]⟩,⟨2,0x19e256f406c7705df9850c,0x1011010201110,[.raw 2 0x1d77f57 23 0x19331930012b01273222320a3203320f0131012d012c06]⟩,⟨2,0x9f5c8ef33bbcc7b1bca1d4,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13402012e02]⟩,⟨2,0x1876be3c1040eeaabc6586c,0x1001010200111,[.raw 2 0x1f77fd5 21 0x19331930192f192d012b012a3222320f012e020a04]⟩,⟨2,0x5f1e67b82ce0434d36728,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133022404012c02]⟩,⟨2,0xd8ca600e3dff7df0b02ac6,0x1000110121100,[.raw 2 0x1fd775f 10 0x1330224040137020a04]⟩,⟨2,0x203ff99c378075cb8dca90,0x1010110101120,[.raw 2 0x1dd775f 31 0x46364b30032b01962402210220021902171e16041420101e0f01a019013702]⟩,⟨2,0xcd36b46000dcb02f4595a4,0x100101010021,[.raw 2 0x37dddfd 21 0x13702240419331930012b01273222320a3203320f]⟩,⟨2,0x7bff8087e05ad60698eae,0x110101020011,[.raw 2 0x35ddff5 10 0x1370224020a06013302]⟩,⟨2,0x401b6f7a223b2da946c82c,0x100101210000,[.raw 2 0x37dddff 25 0x13102012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x91f1d266f5d08fbbb45c52,0x100101210001,[.raw 2 0x37dddfd 23 0x131012d012c0619331930012b01273222320a3203320f]⟩,⟨2,0x96b0e94c2f5becf08f58f0,0x1101211000,[.raw 2 0x3f5dd7f 10 0x1360201340224022306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2799.length) := [(0x37e308619922b1ea941c7c0,3,14),(0x1c4524e897738c1086b5378,3,18),(0x58ecdfc7a32465404a55ce,3,42),(0x51902a0e6f8324109c046ea,13,45),(0x37530da0a3e8f31a0b9d8ae,13,47),(0x568b2f16e99a578e82a870,13,52),(0x15a2e3ae20bdde65849fa60,13,53),(0x1a87ed1bbcd52f5eda1f540,13,55),(0x3fdabb839b2d419ed9d76a0,14,48),(0x913a8e220431a1af3c2b04,15,31),(0x499707560656a7cf25e9a48,15,52),(0x312aca30db678ce527e0410,16,45),(0x1402168da6bce6c80dd8b6,16,52),(0x42685978233ccf75eeaca2,18,43),(0xfca90d38e13f74402ac5d0,18,45),(0x3b24d436d263be77ba98e4a,18,46),(0x34738d291f75c418b18a62,18,47),(0x2a591c67971267ae5c5f406,18,48),(0xbd5205c1bf4472d4b89256,18,55),(0x443576972b55044fb15525a,19,45),(0x42dc37f8477cc6e2d4a0f32,19,47),(0x9276c502180c7e4bcb584,20,22),(0x1d623ca6154ea196081cad8,20,34),(0x3b0531d58abf2e8148dea10,20,47),(0x12dc22d42d70f2675af43ac,22,22),(0x142d4fd92ccf484dec4606c,22,24),(0x26f66c6726cf7b2ae952d3e,22,48),(0x11378c6fc36c6c1230788d4,24,24),(0x683a19733fb491a8014cb4,24,36),(0x22ea17e4d0811c0c0f056f8,24,45),(0x3c8681fdf18a4d955d98928,24,48),(0x186bdc934d9773ed75cb5c0,24,54),(0xb53fbff579ea2e24fdf154,25,29),(0x19a8d8da7adeed772b24e14,25,48),(0x159c54613b7fff54f136926,25,52),(0x26c3bda816b0da24cff484a,26,45),(0x226d1b5d52abf8c6d03ddec,26,47),(0x445c3a5a69a3c134d8eee74,26,48),(0x113d9a34c0ce0b944425c34,27,34),(0x431033a02584dcf17bf8190,27,36),(0xc70f9e0d456442d0206c69c,28,36),(0x3617007d3c7edad5a15409c,28,46),(0x5c7c3f47f437a3f7c87aa4,29,36),(0x10911c66f3e6413afc9304,29,43),(0x312a11a594a380964cb8670,29,48),(0x32be6b4e8123fc911d24f04,29,55),(0x6ffd03d964a6a94b98b8f0,31,31),(0x121031b8f0afdff75440212,31,52),(0x13e56aebadec47745c1f28c,32,32),(0x25111fac177d51f00d589b8,33,47),(0x1aee1086254b80dd4df9ae,34,38),(0x290025da5ffa24a4e6a90,34,41),(0x3a89d4b4d3211369e77fc,34,42),(0x1859100fb70927ab55a6bc,34,43),(0xbf107d5f77668998b5a44e,36,38),(0xc34e2f42979ea638094ac8,36,43),(0x29015c9b3c877f6638e070,38,46),(0x7c3725c68367864498d5aa,38,48),(0x6874a32a23fb52671986fa,38,49),(0x89193d08f32b4e38cceea,39,43),(0xd8df9ce9f3e233fb06b4,39,45),(0x498c5e0f7bd34190836120,39,48),(0x208927b943550f7394a3f,42,43),(0x23b4fd34b8ff843080f562,42,48),(0x412825074e0ae2c66552a,43,43),(0x2ea0b1f47f59f2040e8694,43,47),(0x2ec6ec836beb8420164926,43,50),(0x4f43b473352fc5c0ec4299,45,47),(0xda156ce58f5f0fe32516082,46,52),(0x3532150f34c3e2418f46e97,50,50),(0x14ddfc970e2480bbf959cdd,53,53),(0x93a2c6c58a6b9f55939c748,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2799 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2799

namespace W113Vega13.C04.N2800
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2800
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2800.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x188943dbc574a1aa9243754,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x477853ccb4db3bfb99778e4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133022404012c02]⟩,⟨2,0x5b78c6c40800bf1538ddb84,0x1010210101100,[.raw 2 0x1df775f 21 0x1370219321e2f012b0221161d02180a1702133c11]⟩,⟨2,0x22d7401306b4b715e89177c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0xb9c152fe705fdb3f556b1e,0x1011012000011,[.raw 2 0x1d77ff5 25 0x130021931192f192e192d012b012614200a1f0a1a0a116415]⟩,⟨2,0x362128755f2339dc9c1aafc,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x2c7e0f18756c6efc09e7194,0x101021010011,[.raw 2 0x377ddf5 8 0x12f020404013702]⟩,⟨2,0x7e1abb5507863d5bcb6401e,0x101201010011,[.raw 2 0x377ddf5 21 0x19321e2f012b0221161d02180a1702133c11013702]⟩,⟨2,0x1ba6c1aefebc9f8196e2ef0,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13402013602]⟩,⟨2,0x209f19c344cc1fc603d4238,0x100102111100,[.raw 2 0x37df55f 25 0x1931192f192e192d012b012614200a1f0a1a0a116415013002]⟩,⟨2,0x175281e61d078ab981694f4,0x1011012000111,[.raw 2 0x1d77fd5 25 0x19335030192d012b02210a200a1b021802150c0e5515012e02]⟩,⟨2,0x311d8e526d76ffbd4f323c8,0x1001010200111,[.raw 2 0x1f77fd5 21 0x19331930192f192d012b012a3222320f012e020a04]⟩,⟨2,0x33e987fe40f8abcd097fde6,0x1001010201111,[.raw 2 0x1f77f55 23 0x1932322f192d012b01270a1a0a171e1664110131020a04]⟩,⟨2,0x1e0d6e9eeabb92f0e344fa2,0x1110210000111,[.raw 2 0x15f7fd5 8 0x134022404013602]⟩,⟨2,0x9e6b61d8ae5ad3792fa7ac,0x111001011021,[.raw 2 0x357dd7d 30 0x135024b3732324b317d304b2f192d062b0129642464221e180a10019619]⟩,⟨2,0x6be8ef0338271f35d05c32,0x2101111000,[.raw 2 0x3fdd57f 6 0x13602013402]⟩,⟨2,0x3a07f12c4798a1dd0c08564,0x100102110100,[.raw 2 0x37df5df 28 0x7d3303c23101962d062b01263c203c1b0a1a3c0e03c2130130020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2800.length) := [(0x2ed248e7031f7fec1e505cc,13,18),(0x2d4b739d85639a205ed210a,13,47),(0xe2b62d7c39025176ae51cbc,13,52),(0xa4b0c4f082359a5881a998e,13,53),(0x64643cdefc038db849b1cec,14,46),(0x23a87c3ec73d4e604fedc5e,14,48),(0x73a74e2b0254c2521507ff2,15,50),(0x5a6c694bd2da61b4b718db6,15,55),(0xe29ae1d787236244c92a6c8,16,45),(0xc72817ec382a629a31e04,17,43),(0x5f7afa2a7ca93db91e0ae08,17,46),(0x2ceb2f921e5f8c5b46ff368,18,18),(0xa12ed2874da64ca2114f9c,18,43),(0xa3327d7ce28f568b73bd302,18,51),(0x6447cd327c7a367286514f6,18,53),(0x690a9951b31d1794f861f2,19,43),(0x189ebcbc3c98f9bbe4e0ea1c,19,45),(0x1818cf4bfe3fba40f08e3bfc,19,47),(0x603f08e7793c1c6407b2da0,19,51),(0x423e18517e4e40fdb55869c,22,23),(0x26a0f2426e964c8ad6f5de4,22,24),(0xc309495597cc5b87851e40,22,25),(0xb92bc1a1db4552443af6d3a,22,47),(0x907e457ad7a097c6e77fb24,23,34),(0x54105232fbbb8e88d23b256,23,45),(0x1b4c1274b9047196f9264dc,24,25),(0x424c50ca3ad911133dda18c,24,34),(0x1f27ec29205bb1a87903402,24,54),(0x65273edff9032755ae1719c,25,48),(0xa399a264f1d888ed9b5e8,25,54),(0xca1f5c4256b87a6d88db4cc,27,34),(0x78bf8b608a79f26dce0a4b8,28,29),(0x5930f275e34cc69910117a0,28,36),(0xb348f1ba74ba044ead4038,28,43),(0x14084e2d743f1a722ee9880,28,46),(0x488ab5d088c6edc5053e16e,28,47),(0xd5cdad3adfb1576e004fc1c,28,49),(0x13e3c8e36e573c4875bded0,29,29),(0x65c923b16be43a32cdcdc2e,29,40),(0x468c57ff58330d2d0f83dc,29,43),(0xf053d6b7d4f5accff75b10a,29,54),(0x197645d5b8530724d219a46,30,45),(0x8584e947cb749ae93b5a4c,31,31),(0x126055d3aef69f5f9e67c08,31,32),(0xaa5c3d26b6fa9a3ad28170e,31,52),(0x750e73927e200d2222299ea,31,53),(0xb6598443df31ca4fc6af4be,31,55),(0x2d85f31bc095f3dfed31d24,32,36),(0x17f1be92e48f909e6d1a34,32,43),(0xad9457fdc0717b8e03f705e,32,55),(0x194d969e21f59fef07b79b36,33,47),(0xae6c62d42d8a0224236ee6c,33,50),(0x246e5eec0501deacef70f8a,33,53),(0xddb4f3f5abc331fc4c9ca2,34,41),(0x64d9150bad25afe2c6a62e,35,43),(0xfc3c4881be3967660511f3,38,46),(0x1bedd976ff57d5b00096f9b,38,48),(0x25d776001159c2a8fe6f9c6,38,49),(0x2f3454af27a5c3787778b2b,38,55),(0x1b672ea54bb4f72ee733fb,39,43),(0x80d03ac07c9cbc982bbe2e,39,45),(0x185d45504c2eecf1088a7e3,39,47),(0xbd7a612ef98428d0a9b327,41,45),(0x1026d117ee9e9902032fa03,41,47),(0x2028815a587bedf8d53a5d,42,43),(0x30bd62c3ac5f2257a34b2c,42,47),(0x77d96875eeef10c8720fe2,42,49),(0xf5c8a0da64d5dd46a8067,43,43),(0x8059567f0963d4e6c78c74,43,50),(0xd74fc6ea82292a7eaff226,43,52),(0x7a5029a8f50293996043b17,46,52),(0x2775bebfdbfd1c9653ed44ff,48,48),(0x108890d669c0d1bc6db5c54,50,50),(0x34ce1fee40567932ae5e450,53,53),(0x1bee189085c7ecac8937ff87,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2800 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2800

namespace W113Vega13.C04.N2801
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2801
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2801.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x238d77ae22f092c3a90fe8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0xe8edc86fdf07f9c57ad3ec,0x1011012000011,[.raw 2 0x1d77ff5 25 0x130021931192f192e192d012b012614200a1f0a1a0a116415]⟩,⟨2,0x7c3953e9edd770c4ea255c,0x1011012001011,[.raw 2 0x1d77f75 28 0x1300203047d3303c23101962d062b01263c203c1b0a1a3c0e03c213]⟩,⟨2,0x10a0b866933696066770fc4,0x1000210100100,[.raw 2 0x1ff77df 31 0x13502192e02272821141f7c1d1e1c1e1a0a181e141412280d03d603038119]⟩,⟨2,0x292d6fa61f28bfa5c0f3668,0x1000210101100,[.raw 2 0x1ff775f 26 0x1350203040329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x12afffd7eb2ab8055fadd0,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0xa532b95f4eca14bb8d2ec4,0x111021010011,[.raw 2 0x357ddf5 10 0x12c0204040135020304]⟩,⟨2,0x95b6f20736316c57798c4c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133022404012c02]⟩,⟨2,0x93b6e3844a73da123459d8,0x100102110100,[.raw 2 0x37df5df 28 0x7d3303c23101962d062b01263c203c1b0a1a3c0e03c2130130020304]⟩,⟨2,0x1ec3f5c125cf5d706f16b4,0x1011012000111,[.raw 2 0x1d77fd5 25 0x19335030192d012b02210a200a1b021802150c0e5515012e02]⟩,⟨2,0x99f3477cb4a14e879d648,0x111201010011,[.raw 2 0x357ddf5 26 0x329012702261e21661d0a1b141a0a160a120298130135020304]⟩,⟨2,0x9e4440bd19cdd1613ffbd8,0x1001010200111,[.raw 2 0x1f77fd5 35 0x1a5356e3414334b2f142d072b1422041d281c0a1a30193416161202a71b012e020a04]⟩,⟨2,0x11e6a674a4400f9d69c0fb8,0x1001010201111,[.raw 2 0x1f77f55 32 0x2933502932f0b2b06273c1f01e61a02981601aa1201fa0308e5130131020a04]⟩,⟨2,0x4536d045e238797611460c,0x1000110200100,[.raw 2 0x1fd7fdf 36 0x1350206d22e242b01270a210a200a1e02fc1c141a0a1902de160a120a1002f20d079d1b]⟩,⟨2,0x8868e3bb9c899092260a50,0x100102111000,[.raw 2 0x37df57f 25 0x12e0219335030192d012b02210a200a1b021802150c0e5515]⟩,⟨2,0x6b0debe7ee9e06cbd37bc8,0x100101210000,[.raw 2 0x37dddff 25 0x13102012a0329012703261e210a1f1e1a0192160a1202d413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2801.length) := [(0x3349784989f8ad52c6d548,13,13),(0x15df55e639869a95ed59790,13,14),(0x9f8f2a4ac6980a631af8f4,13,47),(0xb10850bec833e7e3ba7260,14,46),(0xf8e2a07c2e3a5252d29f0,15,15),(0xa987f84a424bde0671db80,15,22),(0x3afbdb17d61ce1feb3d768,15,31),(0xa65b5397b58b10b2a56888,15,32),(0x2c2946bf21ebc6fb79b10b8,16,45),(0x14ef5df8d1666d1445e18bc,16,51),(0x14117261b1a8cc20f924b0,17,46),(0x220d8221feb1e55d16f398,18,18),(0x18b7b5ec1eacb3e231bab8,18,25),(0x12cfdbb1ed0685accbfecc,18,45),(0x2882a3512ea3a60d66f1aa,19,43),(0x2555418685775cb49153a0c,19,45),(0x20b8263089286308c4d4a4c,19,47),(0x1ea3c81d95096e16da90ee8,19,51),(0x16c81395e3287b11a621f18,21,53),(0x10cffad960da371fe224d78,22,23),(0x201ec20933d42a472a62e0,22,24),(0x32d815dcd902143af07158,22,26),(0xec4422b92f5c605369c020,22,30),(0xd8fb3aa0bc8e8c7885ecd8,22,31),(0x1ca07f451db18f40700ab0,22,41),(0x290ba54fdd897c7de224c8,23,34),(0xe30d709e48572a667caf94,23,53),(0x1dcf545327de75e45fd1e8,24,24),(0x27f8f407b8da371ce4ff2e8,24,34),(0x233de9cab0f717a1b4d34c,24,40),(0xdc2cc2d6857e3ce2df078,24,43),(0x10df0797869ba80c1635d60,25,45),(0x269053d7902ec3f25472ac8,25,51),(0x14332b13db05f46395c6a44,26,45),(0x16eb42da2db270721abcfb0,27,34),(0x12391835ec918b3f341548,27,43),(0x10d6d8d0d006be59815f978,27,53),(0x5e7f6d6f024b7344d085f8,28,28),(0x4c84a384b83c64ec3762c48,28,29),(0xf539acbb18547885ef55b8,28,40),(0x249ddd308b75862ddcfbc0,28,43),(0x38b305f76d38a16f664a6f4,28,49),(0x71b4d88b67ce132e95b30,29,29),(0xb29112562d69fb1933a88,29,39),(0x2e339230d904c1b1611d7c8,29,40),(0x69b8b229ed5938d36d0a78,29,43),(0x48ab104e64d82fcd896bd80,29,49),(0x24e08f3610a7b276949f2,30,43),(0x1acc1f6ddb98b9e7bccc38,30,53),(0x101fc9309274b6428da198,31,32),(0x2c08f11e637674b323de30,31,52),(0x1ac28f9b373d90e0c2651e8,32,32),(0x25c4a483e79a0c5edb0638,32,43),(0x24178c93a4b1c1f9c2f228,33,35),(0x20ed439a1e1642515628dfc,33,47),(0x987b13b648c3e0970968a4,33,53),(0x47a2d76d575a6f38db794,34,38),(0x59e1fec25f8f8186b59d4,34,42),(0x291ee1a36d7415ff4edb30,35,38),(0x5847f193ed2e8432f3d3f4,35,41),(0xbe8c5d6889bb8e085c5e76,38,46),(0x1b153c2c1d86f7c53ba8b8,38,48),(0x55fda400bad74ba596ef94,38,53),(0xc5b59114e04b00c0089e,39,43),(0x773d514c9f79d7917f47a,39,45),(0x2f8b829e7b51160735cb48,39,47),(0xbbae05fe4e730fb82c6486,40,40),(0x5db208d997f67f2b95d9,41,43),(0x207d089a536f3ab1752486,41,47),(0x7a695def4a78f729dbf0,41,51),(0x39ac58a778faf19f6b3c7c,41,53),(0x38428489d3712fc6bae33,42,43),(0x4fbf9a4fc96edc0d9860a,42,45),(0xbf2e3f9640c441902194a,42,53),(0x3243000eeb4daf7e3459f,43,43),(0xc5afefeda44037f939233,43,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2801 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2801

namespace W113Vega13.C04.N2803
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2803
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2803.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x7acf09c3377328c,0x111021000011,[.raw 2 0x357dff5 21 0x12c0214341430142f142d012b08180217120f2d11]⟩,⟨2,0x3d5f1c53e902bec,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x7faeda75e0d868c,0x1000120111100,[.raw 2 0x1fdf55f 21 0x14341430142f142d012b08180217120f2d11012c02]⟩,⟨2,0x401174eb70e8952,0x111001020011,[.raw 2 0x357dff5 23 0x135020a0414341430142f142d012b08180217120f2d11]⟩,⟨2,0x9484841632c71bc,0x101001020011,[.raw 2 0x377dff5 27 0x135021e341e30192d012b021b0a180216180f5a0a28070a045017]⟩,⟨2,0x1db55356e2651f2,0x101001010021,[.raw 2 0x377ddfd 34 0x1350201f53401f530782d0a2b05290421301f04173216021564146610640f04f11b]⟩,⟨2,0x4257b0c5d869bcc,0x1000110121100,[.raw 2 0x1fd775f 23 0x14341430142f142d012b08180217120f2d110135020a04]⟩,⟨2,0x926425e5363abc2,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1930012b012632221909012e012d012c06]⟩,⟨2,0x3dd57d610643420,0x1111012000111,[.raw 2 0x1577fd5 27 0x12a0329012703261e210a1f1e1a0a160a1201880e02d415013402]⟩,⟨2,0x2e5ef9089f3fa7a,0x1011010200111,[.raw 2 0x1d77fd5 30 0x19333230192d012b019622021d0a1b02160c15020f0a0e280a6919012e02]⟩,⟨2,0x1668a58bb310620,0x1001010121100,[.raw 2 0x1f7775f 10 0x1330201350224020a06]⟩,⟨2,0x6a079808b50802,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013102]⟩,⟨2,0x37c7878a6287ba,0x1011012001111,[.raw 2 0x1d77f55 19 0x5340530022102180216040e0a030a0f013102]⟩,⟨2,0x2d2eb4a9377b6a6,0x100101010021,[.raw 2 0x37dddfd 21 0x13502240419331930012b01273222320a3203320f]⟩,⟨2,0x1fc5d2ff632f87c,0x100101210000,[.raw 2 0x37dddff 25 0x13102012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x2d3b200bf5fa0d8,0x100101210001,[.raw 2 0x37dddfd 23 0x131012d012c0619331930012b01273222320a3203320f]⟩,⟨2,0xa6ce711f1df1b12,0x102111000,[.raw 2 0x3fdf57f 27 0x13402012a0329012703261e210a1f1e1a0a160a1201880e02d415]⟩,⟨2,0x291a028f42c4816,0x1010110101120,[.raw 2 0x1dd775f 34 0x1f53401f530782d0a2b05290421301f04173216021564146610640f04f11b013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2803.length) := [(0x15efbedf9d2b1380,0,15),(0x25e144e7669ec0c,3,13),(0x1b2b21d7d71a6a00,3,15),(0x1fd82485948ae7c,3,18),(0xcb8a98b4fa54490,3,22),(0x2914730826a678c,3,28),(0x2647fe185c4a523c,3,29),(0xe2f527fced1af7b2,9,52),(0x8be52940e026bb26,12,53),(0x657092adfa83584,13,47),(0x1a2ec43f5b18da24,13,48),(0xbb57cfb24e1ed1e,13,50),(0xcc0d510df2bc494,14,14),(0xe95b7e92570468,14,31),(0x55f0a75788986304,14,36),(0x56aa361ef7e11a,14,43),(0x132942771889266,14,47),(0x2c0a4fa85d37330,14,52),(0x7abe38a7d2057d8,15,15),(0x17b659fd0f2e6178,15,45),(0x80046991b43f8e8,16,45),(0x495d6c8b197366,16,47),(0x2a7dec3af7f332e,17,45),(0xcc4b0f5b980d64a,17,47),(0xc755fa7cd4612c4,17,48),(0x67cd8b2208dfac0,18,24),(0x57459f7b54213f2,18,45),(0x148c674a22febba8,18,47),(0x13b4dc17b1c2f39a,18,50),(0xe59da94331dacf4,18,52),(0xfd196409ec426f0,18,53),(0x4691dc7120eb096,19,45),(0x3380649705f9338,20,20),(0x7018486f6216a9c,20,24),(0x4437215486a4b24,20,34),(0x17eaffc9095e70c,20,43),(0x136f0b1ebf3b091e,20,52),(0x9e43362c374b754,22,22),(0x66ec536e105a5f0,22,29),(0x1a07e303c6646bc,22,34),(0xc4af61ed6bc6262,22,47),(0x24e8c0011001cf1e,22,48),(0x1852e50550b81adc,23,45),(0x9b3926079d97a70,24,24),(0x376b258f22b5c18,24,29),(0x1258e649b2fd08d4,24,34),(0x12c413ca2ef2dd6a,24,45),(0xeea0e200851b6d2,24,47),(0x186ccc04a0cf4c8e,24,48),(0x245efccef219ca8,26,34),(0x277cd08dd635e02,26,45),(0x109ddaaab1819a4a,26,47),(0x4248e5a04a80164,26,50),(0x19fbaaf53d82d6f4,27,36),(0x61be842feeae25dc,28,36),(0x1139ec3ebc0a6036,28,52),(0x28a4c96b5e5dcb4,29,29),(0x21d1592107df8b98,29,34),(0x108fbf8a0c537de,29,43),(0x5b848d344e66c84,29,47),(0x220646cc9754b3b6,29,48),(0x1b2ab51c78b7ccfa,29,53),(0x6f8f0f14c50f74,31,31),(0x59827ee4d43a69c,33,50),(0x311da02db7fb94c,36,38),(0x4881d5d35614790,36,43),(0x166d0ba3c0cab24,39,47),(0xbb3e976d3f38b6,43,45),(0x10fc89366f46047,43,47),(0x2ba2a96e7e6f347,43,48),(0x51b2ad30ee56867,43,50),(0x2fa7c7606570d63b,48,51),(0x148f716a1b2cbe66,48,53)]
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
theorem conclusion : AffineWireTree.Solves t2803 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2803

namespace W113Vega13.C04.N2804
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2804
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2804.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x10c68d49ac7d958b2d8fcc,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x2f381ba8087d5137da4d6c,0x1000120111100,[.raw 2 0x1fdf55f 21 0x14341430142f142d012b08180217120f2d11012c02]⟩,⟨2,0x3d6217d0c67e9f06826dc,0x100102111100,[.raw 2 0x37df55f 25 0x1931192f192e192d012b012614200a1f0a1a0a116415013002]⟩,⟨2,0x23c011f4d5d3ed8096b9e4,0x1010210101100,[.raw 2 0x1df775f 21 0x1350219321e2f012b0221161d02180a1702133c11]⟩,⟨2,0xf0aadaa3d0ad77fec5698,0x1011012000011,[.raw 2 0x1d77ff5 25 0x130021931192f192e192d012b012614200a1f0a1a0a116415]⟩,⟨2,0x21d2250cd035f39f27f4c,0x102111100,[.raw 2 0x3fdf55f 23 0x3c341433142d012b0a20081b0217080e41110130020b04]⟩,⟨2,0x7204b1407ca69f4aa1b10,0x1100200111100,[.raw 2 0x17ff55f 31 0x132026e3537343730372f322d642c022b021f2e1d021b021916180216731b]⟩,⟨2,0x2168fa993c4528de342f0,0x101021010011,[.raw 2 0x377ddf5 8 0x12f020404013502]⟩,⟨2,0x3ffe6dcf3a01e9bdc8c748,0x101201010011,[.raw 2 0x377ddf5 21 0x19321e2f012b0221161d02180a1702133c11013502]⟩,⟨2,0x1e6fb029ffc35a55faf3a4,0x1011010200111,[.raw 2 0x1d77fd5 30 0x19333230192d012b019622021d0a1b02160c15020f0a0e280a6919012e02]⟩,⟨2,0x3065de148c7b84a3a3b70,0x1011012000111,[.raw 2 0x1d77fd5 25 0x19335030192d012b02210a200a1b021802150c0e5515012e02]⟩,⟨2,0x60a1885ea516309c3bd64,0x1001010200111,[.raw 2 0x1f77fd5 21 0x19331930192f192d012b012a3222320f012e020a04]⟩,⟨2,0x5311a4cdbea7a5bcf432c,0x100102110100,[.raw 2 0x37df5df 28 0x7d3303c23101962d062b01263c203c1b0a1a3c0e03c2130130020304]⟩,⟨2,0x32b83163fca99705600,0x100101210001,[.raw 2 0x37dddfd 23 0x131012d012c0619331930012b01273222320a3203320f]⟩,⟨2,0xeed7428e548c284774ae4,0x102111000,[.raw 2 0x3fdf57f 27 0x13402012a0329012703261e210a1f1e1a0a160a1201880e02d415]⟩,⟨2,0x98ce83a7f92681cc9dac,0x101211000,[.raw 2 0x3fddd7f 25 0x13402012b012a012901d222141c141a0a100a0f3e0e019b13]⟩,⟨2,0x8f2fd974519a045f2f1f0,0x101211001,[.raw 2 0x3fddd7d 19 0x134012d012c061930012b01263222320b190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2804.length) := [(0x20359b2ce2e210fdbf5f68,3,13),(0x676e8f4b0d81ee48b324e8,3,26),(0x13fe2caba0bd026537b928,13,14),(0x14b0e06dedf5057b404738,13,18),(0xa8ec449fe14db4713ada8,13,22),(0x54f3ee3541c09b9249b28,13,51),(0x13e42579f2476893aa79f0,14,14),(0x2f55621b6eac3021412d0,14,31),(0x2fbafc86a15de1e6bdce0c,15,50),(0x3b28591a95d11cefaff7f4,15,53),(0x2ddfbfa21a85dbc291f98,16,51),(0x102d619d2915ec94d269cc,17,50),(0x43edf8415f93e453131a00,17,52),(0x2fec92ff6215c4049edf10,18,18),(0x26dde1f0fbced81666fea0,18,26),(0xaa8ae044a3ea2ad673e58,18,43),(0x1995861c35acafa6db99c4,18,49),(0xace7e7bcf9567ff3c51f0,18,50),(0x417d7f1296aaef1621d5c6,18,51),(0x230450d4c800ea35354c44,19,45),(0x12f3e2308a2ff9b5d1473c,19,47),(0x1d1a0d33adf16c97ba909e,19,51),(0x1958208ce4465ffb82d80,20,24),(0x3fd28db8072d01865b108,20,43),(0x14f2fb7e8af1844ffc3678,22,23),(0x14c464d7c9c6c10b6f9808,22,24),(0x18308e76d3c54ed5ed7618,22,26),(0x40f5113db6befb099aea8,22,29),(0xe2200c12aba1887a33588,22,31),(0x1ca59f32dcd91289c00b80,22,47),(0x6c8e45e3a755227b96fc8,23,45),(0xc0cb31d9b562cfe8d1de0,24,24),(0x11a58578b737d461339da0,24,29),(0xbb56171bd177238c69f40,24,34),(0x7d00669ae2e8fc553344,24,41),(0x69f521fbdb4565cb17a5d8,24,52),(0x1563aca8eb34178328c958,26,29),(0x318ed1e27f5cf2b7873ac,27,53),(0x687dccc566351fd69a88f0,28,29),(0xc55d601fd14b45b019b80,28,31),(0x46916bdf6bc5ff14b0a00,28,43),(0x9ca2fe3b465dbb6994568c,28,47),(0x78f887adb2aa61b9b15f84,28,52),(0xb1a52f8d07c8e24f6f2f0,29,29),(0x3d9afde4b41d3d2b38af50,29,40),(0x5ab6624fd8dcf48a2d45e,29,43),(0x73604aa4224d68265ce48,29,47),(0x2b598467264ab19fc99820,30,45),(0xa693e2e423767895ab870,31,32),(0x40fdfad516148570eb760,31,33),(0x555710498bb64ff25ed834,32,50),(0xa70964248974a417d34878,32,53),(0x3a3d60fbb6fa69728d20,33,33),(0x3a3da85e63ccb5d209baf0,33,47),(0xbb6b0f8e1615bb815f0,34,39),(0x575cbffbea66e75a65b0,34,41),(0x2b4af05b973f214343b3c,34,42),(0x4f0b8dfe4125d4f1ab16c,38,47),(0x28d269021433bd94e8c6,38,50),(0xa0dc48b8acbc9d738949c,38,52),(0xc595dc5a967476d5756a4,38,53),(0x3795e80ec3550773e23b,39,43),(0xdf80c09aa54a2aa926118,39,47),(0x7b235d112baf188aed0f,40,43),(0x56f56ace8109e8624f730,41,45),(0x6c88c61891bac41a3efea,41,47),(0x4b8e52b4d16d01971fc71,41,51),(0x713ba1cc3747f185e508,42,43),(0x2ab6aadb879e9a4ef8e3c,42,45),(0x3f00f8f77dc9f05a4d13a,42,47),(0x7013c2b64c8567050716c,42,52),(0x7d763a740ad0294c6ff2,42,53),(0xc1a40ce8c22bcf71dba4,43,43),(0xadf74f15732fe8979f164,43,47),(0x2499ef28f86027f96054f,43,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2804 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2804

namespace W113Vega13.C04.N2806
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2806
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2806.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x87fe39bcc7c4740,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0xc58f144c69119d0,0x1011012000011,[.raw 2 0x1d77ff5 25 0x130021931192f192e192d012b012614200a1f0a1a0a116415]⟩,⟨2,0xbcc320c92fe927a,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x114bcf3f4e61c3c6,0x110201000011,[.raw 2 0x35fdff5 24 0x13302012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xb6f93ede512dedc,0x1001010200111,[.raw 2 0x1f77fd5 35 0x1fa3002932f02932d0b2b062a01fa2304a6220a196e180a163c0e04bf17012e020a04]⟩,⟨2,0x21035a63693a2f0,0x100101011021,[.raw 2 0x37ddd7d 15 0x1340224041930012b012632221909]⟩,⟨2,0x2a1937c6488fdde,0x101001011021,[.raw 2 0x377dd7d 27 0x13402143314311930012b0a240a2208180616021502140a0f1e17]⟩,⟨2,0x2174acc559e6a62,0x110101211000,[.raw 2 0x35ddd7f 35 0x12e020a0401fa3002932f02932d0b2b062a01fa2304a6220a196e180a163c0e04bf17]⟩,⟨2,0x36de19d77ca956,0x110101210000,[.raw 2 0x35dddff 23 0x131020a041932322f192d012b01270a1a0a171e166411]⟩,⟨2,0x1e8b9fe7a24eab0,0x100101211001,[.raw 2 0x37ddd7d 15 0x12e0200041930012b012632221909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2806.length) := [(0x937cc4626c1b76ca,0,51),(0x4ed1c98bef4a09b0,3,14),(0x19c7506d0b7256d8,3,15),(0x41f2cd016b533090,3,29),(0x20b268dd876e8dc2,3,44),(0x1ad919f33a4fc5b4,4,34),(0x53dd27d1de71b278,7,10),(0x103e83182b85754,7,29),(0x1ed2d36496dc82e,9,46),(0x42b4713f1f60cbbc,9,49),(0x11b3a4066098ad8,10,10),(0x28e6041ebad224f4,10,34),(0x54d1ec279e0856a,10,40),(0x514da3d17097eb2,10,48),(0x48139f234f0f5b0,13,13),(0x1d686d62cba247b8,13,48),(0x181a8f661a7ef4cc,13,51),(0xd55d29fc874444,14,43),(0x15240cba08e86996,14,47),(0x320f498d12d6fb8,14,50),(0x1c26d56cdfc53de8,14,51),(0xa64077af4364acc,15,15),(0x24ba6e4499f6038,15,44),(0x1a1f1bf73c6ff652,15,47),(0xca0a0120b0700c0,15,51),(0x1f5596990e78098a,15,52),(0x3a1378c30f117e,18,43),(0x264008bf6a29fd4,22,24),(0x8af55747a1fada0,22,31),(0x20d4d911cb80290,22,32),(0x79f7a0cd11f08c,22,43),(0x732e2c3c685fbf0,24,35),(0x20bd126735b36e6,24,38),(0x6fb46ca303a3a2,24,39),(0xd5ea1354cc2c7c8,24,47),(0x618a7eb9bf9cd4,24,48),(0x2741d81ae5e5796e,24,51),(0xd2d2eb120f6be42,24,52),(0x7c3d11827d7a268,25,48),(0x15b8402dd5a5af9e,28,46),(0x12d3dc4c69826ff4,28,49),(0x112782f0c9d80b4c,29,34),(0x2843cff03f0a1368,29,36),(0x1fa8e525c53938b4,29,47),(0x11d1418a5018e8a,29,48),(0x85eb94d76838f54,32,32),(0x49b7fb04ea7e54,32,38),(0x3585be9bec8bc1ba,32,51),(0x50ce4930a84bfc8,33,34),(0x16ffadac0cdabc96,33,51),(0x19c41ad6caa3734,34,44),(0x4f06214ceb441b92,34,45),(0x5e7e172cdcfa4e0,34,48),(0x3ba340e7196c492,35,43),(0x4c29ae81dad4457e,35,45),(0xd809087047d7ca16,35,48),(0x196fc2616d4035,38,38),(0xfb0516ae0512,38,43),(0xe6cd9881d15cb7,38,46),(0x1031f3a38a7deb6,38,49),(0x21b42724bae6fe,39,43),(0x81fda3c2610aa9,39,45),(0x1430c81af276312,43,45),(0x104af70cd2cc9a8,43,47),(0xf3078d2806d334,43,48),(0x3747c058311afd1,43,49),(0xb6280252e40597,43,50),(0x3565e629de06a70,43,51),(0x3017f2e83a8f4e01,45,47),(0x904d5cf744fcc6fc,45,48),(0x167bd9938cf24163,45,49),(0x62d877c1fef4a4de,45,50),(0x2678a6d5cb89062,45,51),(0xe2dc0fb9f2dc543,45,52),(0x18e9eb72328d0c0b,47,47),(0x10a282eb4ba358d8,47,50),(0x49e2dd4e658ad032,47,51),(0x4cd89041ddea2b1,47,52),(0x12daf91ee9a51f56,48,48),(0x8e5c548374de6c5,48,49),(0x2f36afbad0c27090,50,50),(0x40fe6fe8600bc9c9,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2806 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2806

namespace W113Vega13.C04.N2807
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2807
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2807.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x6fc75e788729ee9f9e82,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202012c02]⟩,⟨2,0x36fa1d629702c067fbe6,0x1011012000011,[.raw 2 0x1d77ff5 25 0x130021931192f192e192d012b012614200a1f0a1a0a116415]⟩,⟨2,0x3340724c4136ab8fc0a0,0x2100100111100,[.raw 2 0x37df55f 6 0x13202013002]⟩,⟨2,0x1c4e5047e0b03a1778d4,0x1010210101100,[.raw 2 0x1df775f 23 0x13402030419321e2f012b0221161d02180a1702133c11]⟩,⟨2,0x4d1cfa2d1efc41f59b80,0x101201010011,[.raw 2 0x377ddf5 23 0x19321e2f012b0221161d02180a1702133c110134020304]⟩,⟨2,0x342dc9c77468e773999a,0x100102111100,[.raw 2 0x37df55f 25 0x1931192f192e192d012b012614200a1f0a1a0a116415013002]⟩,⟨2,0x414a5af82b43cc73674c,0x1001010200111,[.raw 2 0x1f77fd5 33 0xf340530192f0f2d012b0a231e22021d0419061806160412060e2d1b012e020a04]⟩,⟨2,0x3cb09362f2fd127f7ade,0x1001010201111,[.raw 2 0x1f77f55 23 0x1932322f192d012b01270a1a0a171e1664110131020a04]⟩,⟨2,0x4a758147c4179bc7d58,0x101021010011,[.raw 2 0x377ddf5 10 0x12f0204040134020304]⟩,⟨2,0x24070229acafc4e6722a,0x100102110100,[.raw 2 0x37df5df 29 0xa344631142f192d012b1420041d021b061a0a18100e50170130020304]⟩,⟨2,0x691ae42ab544d152c16a,0x110201000011,[.raw 2 0x35fdff5 24 0x13302012a0229032614210a1f1e1a66180a140a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2807.length) := [(0x12d28a71addd588f45714,3,13),(0xc71355c234fb1d79dd7c,3,14),(0x50c1208b09aad67fa2e0,3,15),(0x7b819d4a52a24061cd34,3,29),(0x2ce3e2219c5cdf7875e1c,3,33),(0x794eb40ba3a9d1a39066,3,38),(0x2fc6b722d2e80f773aa18,9,49),(0x1d815978e9bea246ecc3c,12,13),(0x7ef7419fe5314384e34,13,18),(0x1acfec6ae7653f2349fc,13,48),(0x1990b53428caebe7bf4,13,51),(0x158939ca79158ab367c4,14,15),(0x410ecf7ff5588272fa,14,43),(0x1e484b4e535a2843b5d6,14,46),(0x52867ec63503fb027824,14,47),(0x12c865d64eda34f2c78e6,14,51),(0x2aa47a8700687768cc24,15,15),(0x12dceec2d33f4d3ff5f42,16,45),(0xc976ef365f595b614890,16,47),(0x4b8f9e6dfcbf1755ba8,17,43),(0x69c29474515a56b2a066,17,46),(0x160dbf756fb94eb46b434,18,35),(0x8542f769aaeffb7d46e,18,43),(0x1cd52e8c87c1c3885d088,18,45),(0x7675a363e0509e14a2d6,18,47),(0x44c14158e7d29ff1244,18,48),(0xb41087b2128c8e90a2,18,49),(0xd05d470ef29d5de556c,22,29),(0xa224506a801571e52300,22,36),(0x83b54d540703a6c499c,22,43),(0x8bd07708e100df6b72c0,22,47),(0x5bfdbfa1cca15af0fb8,22,51),(0xa3e289f63a5984fb9d24,24,28),(0xc368ef58bf46111b9b18,24,35),(0x8a32dc93a4b02504ff4,24,39),(0x9a0779b79e42f3472910,24,47),(0x9bf1156f66089d4d3b86,24,48),(0xad59ed7c27182a497f0c,24,49),(0x41e5465bfef334e0fc8c,24,51),(0xfa325c4c49b867ee9794,24,52),(0x42b237ec298782cf3bd0,25,35),(0x1f6b13033dc57504ebec,26,29),(0xa7c45106462caea3a4,26,34),(0x31bfe8f7feaf05b35e4,26,48),(0x2be14dd60ff351098262,26,51),(0x77292862e015d7e5a1fc,27,47),(0xea31f4f2a5e73e45967c,28,46),(0x6b435f148af7f19bbdc4,29,29),(0x74eedeaa76e9c6a739ba,29,40),(0x1457ce9c4896eaccf62bc,29,47),(0x4cc5958a62e81437aadc,29,48),(0x52f7a156c23e8afc4bbc,31,47),(0x4ab766e5c4498abdf074,32,32),(0x9c80b604b879c0dddae,32,43),(0x1ad175f9fd93da6366a8c,32,51),(0x1850712d812a1b0ab4d8e,32,52),(0x1ef762f98867f0773ca94,33,34),(0x10ce6668f11491613d30a,33,47),(0x9a5a24ac184769714434,33,51),(0xbe6983aeab76d2d54ae,34,40),(0x13c1eed2096bc1e22148a,35,40),(0x15dff1869c198aa54544,35,43),(0x9577d54822211d4c4b28,35,45),(0x28a768469eae65e1dbf48,35,48),(0x119425c3c6b40c3152f,38,38),(0xb96c1ce28d63ddd317d,38,46),(0x1026b60e5576965ad158,38,50),(0x1af026bea8cc0dfaf38,39,43),(0x55a780539b4756e1988,39,45),(0x742479148856454725,42,43),(0x50deb1d6dd9a008288,43,43),(0x27c3a67ce16342056dac,43,45),(0x17d661d12115a13399a8,43,47),(0x1079c7378db897d7fe31,43,50),(0x4fbd17c524b3d0600b7,43,52),(0x79196298b5e6b439332d,44,51),(0x151d5f3ebbc000b7f9809,45,48),(0x1c363f8a903bebfb1b56,47,50),(0x13d1dac69538213560220,48,48),(0x3ef736a18e7819769426,50,50),(0x587ee6002b890da50fdf,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2807 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2807

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve2807 : AffineWireTree.Solves t2807 goal := N2807.conclusion
theorem solve2806 : AffineWireTree.Solves t2806 goal := N2806.conclusion
theorem solve2805 : AffineWireTree.Solves t2805 goal := AffineWireTree.combine t2805 l2805 goal solve2806 solve2807
theorem solve2804 : AffineWireTree.Solves t2804 goal := N2804.conclusion
theorem solve2803 : AffineWireTree.Solves t2803 goal := N2803.conclusion
theorem solve2802 : AffineWireTree.Solves t2802 goal := AffineWireTree.combine t2802 l2802 goal solve2803 solve2804
theorem solve2801 : AffineWireTree.Solves t2801 goal := N2801.conclusion
theorem solve2800 : AffineWireTree.Solves t2800 goal := N2800.conclusion
theorem solve2799 : AffineWireTree.Solves t2799 goal := N2799.conclusion
theorem solve2798 : AffineWireTree.Solves t2798 goal := AffineWireTree.combine t2798 l2798 goal solve2799 solve2800
theorem solve2797 : AffineWireTree.Solves t2797 goal := N2797.conclusion
theorem solve2796 : AffineWireTree.Solves t2796 goal := AffineWireTree.combine t2796 l2796 goal solve2797 solve2798
theorem solve2795 : AffineWireTree.Solves t2795 goal := AffineWireTree.combine t2795 l2795 goal solve2796 solve2801
theorem solve2794 : AffineWireTree.Solves t2794 goal := AffineWireTree.combine t2794 l2794 goal solve2795 solve2802
theorem solve2793 : AffineWireTree.Solves t2793 goal := AffineWireTree.combine t2793 l2793 goal solve2794 solve2805
theorem solve2792 : AffineWireTree.Solves t2792 goal := N2792.conclusion
theorem solve2791 : AffineWireTree.Solves t2791 goal := N2791.conclusion
theorem solve2790 : AffineWireTree.Solves t2790 goal := N2790.conclusion
theorem solve2789 : AffineWireTree.Solves t2789 goal := N2789.conclusion
theorem solve2788 : AffineWireTree.Solves t2788 goal := AffineWireTree.combine t2788 l2788 goal solve2789 solve2790
theorem solve2787 : AffineWireTree.Solves t2787 goal := AffineWireTree.combine t2787 l2787 goal solve2788 solve2791
theorem solve2786 : AffineWireTree.Solves t2786 goal := AffineWireTree.combine t2786 l2786 goal solve2787 solve2792
theorem solve2785 : AffineWireTree.Solves t2785 goal := AffineWireTree.combine t2785 l2785 goal solve2786 solve2793
theorem solve2784 : AffineWireTree.Solves t2784 goal := N2784.conclusion
theorem solve2783 : AffineWireTree.Solves t2783 goal := N2783.conclusion
theorem solve2782 : AffineWireTree.Solves t2782 goal := N2782.conclusion
theorem solve2781 : AffineWireTree.Solves t2781 goal := N2781.conclusion
theorem solve2780 : AffineWireTree.Solves t2780 goal := AffineWireTree.combine t2780 l2780 goal solve2781 solve2782
theorem solve2779 : AffineWireTree.Solves t2779 goal := AffineWireTree.combine t2779 l2779 goal solve2780 solve2783
theorem solve2778 : AffineWireTree.Solves t2778 goal := AffineWireTree.combine t2778 l2778 goal solve2779 solve2784
theorem solve2777 : AffineWireTree.Solves t2777 goal := N2777.conclusion
theorem solve2776 : AffineWireTree.Solves t2776 goal := AffineWireTree.combine t2776 l2776 goal solve2777 solve2778
theorem solve2775 : AffineWireTree.Solves t2775 goal := AffineWireTree.combine t2775 l2775 goal solve2776 solve2785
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
    have v2643 : Valid t2643 x := by
      refine push_valid 38 t2281 ⟨negLinear l2281, true⟩ x v2281 ?_
      change 0 < evalLinear (negLinear l2281) x
      rw [evalLinear_neg, e2281]
      exact neg_pos.mpr (hneg 5436 (by decide))
    have e2643 : evalLinear l2643 x = signedMass w 2364 := eval_mask w 2364 l2643 (by decide +kernel)
    have v2775 : Valid t2775 x := by
      refine push_valid 38 t2643 ⟨negLinear l2643, true⟩ x v2643 ?_
      change 0 < evalLinear (negLinear l2643) x
      rw [evalLinear_neg, e2643]
      exact neg_pos.mpr (hneg 2364 (by decide))
    exact solve2775 x (fun j => hw.nonneg _) (weights_mass w hw) v2775
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1.H3 := W113Vega13.PhysicalCase.solution
