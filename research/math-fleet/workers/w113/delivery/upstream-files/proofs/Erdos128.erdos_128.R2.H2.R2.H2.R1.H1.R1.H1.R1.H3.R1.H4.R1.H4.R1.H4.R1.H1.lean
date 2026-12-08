import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1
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
def t3354 := AffineClosure.negative t1212 l1212
def l3354 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t5776 := AffineClosure.negative t3354 l3354
def l5776 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t5954 := AffineClosure.negative t5776 l5776
def l5954 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t5955 := AffineClosure.positive t5954 l5954
def l5955 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t5956 := AffineClosure.positive t5955 l5955
def l5956 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5957 := AffineClosure.positive t5956 l5956
def l5957 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t5958 := AffineClosure.positive t5957 l5957
def l5958 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5959 := AffineClosure.positive t5958 l5958
def l5959 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t5960 := AffineClosure.positive t5959 l5959
def t5961 := AffineClosure.negative t5959 l5959
def t5962 := AffineClosure.negative t5958 l5958
def l5962 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1,1]
def t5963 := AffineClosure.positive t5962 l5962
def t5964 := AffineClosure.negative t5962 l5962
def t5965 := AffineClosure.negative t5957 l5957
def l5965 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t5966 := AffineClosure.positive t5965 l5965
def l5966 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t5967 := AffineClosure.positive t5966 l5966
def t5968 := AffineClosure.negative t5966 l5966
def l5968 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,1,-1,-1,1]
def t5969 := AffineClosure.positive t5968 l5968
def l5969 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5970 := AffineClosure.positive t5969 l5969
def t5971 := AffineClosure.negative t5969 l5969
def l5971 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t5972 := AffineClosure.positive t5971 l5971
def t5973 := AffineClosure.negative t5971 l5971
def l5973 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t5974 := AffineClosure.positive t5973 l5973
def t5975 := AffineClosure.negative t5973 l5973
def t5976 := AffineClosure.negative t5968 l5968
def l5976 : Linear 13 := ![-1,1,-1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t5977 := AffineClosure.positive t5976 l5976
def l5977 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5978 := AffineClosure.positive t5977 l5977
def l5978 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t5979 := AffineClosure.positive t5978 l5978
def t5980 := AffineClosure.negative t5978 l5978
def t5981 := AffineClosure.negative t5977 l5977
def t5982 := AffineClosure.negative t5976 l5976
def l5982 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t5983 := AffineClosure.positive t5982 l5982
def t5984 := AffineClosure.negative t5982 l5982
def t5985 := AffineClosure.negative t5965 l5965
def l5985 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5986 := AffineClosure.positive t5985 l5985
def l5986 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,-1,-1]
def t5987 := AffineClosure.positive t5986 l5986
def t5988 := AffineClosure.negative t5986 l5986
def l5988 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1,-1]
def t5989 := AffineClosure.positive t5988 l5988
def t5990 := AffineClosure.negative t5988 l5988
def l5990 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,1,-1]
def t5991 := AffineClosure.positive t5990 l5990
def l5991 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t5992 := AffineClosure.positive t5991 l5991
def t5993 := AffineClosure.negative t5991 l5991
def t5994 := AffineClosure.negative t5990 l5990
def t5995 := AffineClosure.negative t5985 l5985
def t5996 := AffineClosure.negative t5956 l5956
def l5996 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t5997 := AffineClosure.positive t5996 l5996
def l5997 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5998 := AffineClosure.positive t5997 l5997
def l5998 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t5999 := AffineClosure.positive t5998 l5998
def t6000 := AffineClosure.negative t5998 l5998
def l6000 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t6001 := AffineClosure.positive t6000 l6000
def l6001 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t6002 := AffineClosure.positive t6001 l6001
def t6003 := AffineClosure.negative t6001 l6001
def t6004 := AffineClosure.negative t6000 l6000
def t6005 := AffineClosure.negative t5997 l5997
def t6006 := AffineClosure.negative t5996 l5996
def l6006 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6007 := AffineClosure.positive t6006 l6006
def l6007 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t6008 := AffineClosure.positive t6007 l6007
def l6008 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t6009 := AffineClosure.positive t6008 l6008
def l6009 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t6010 := AffineClosure.positive t6009 l6009
def t6011 := AffineClosure.negative t6009 l6009
def t6012 := AffineClosure.negative t6008 l6008
def l6012 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t6013 := AffineClosure.positive t6012 l6012
def t6014 := AffineClosure.negative t6012 l6012
def l6014 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6015 := AffineClosure.positive t6014 l6014
def t6016 := AffineClosure.negative t6014 l6014
def t6017 := AffineClosure.negative t6007 l6007
def l6017 : Linear 13 := ![-1,1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t6018 := AffineClosure.positive t6017 l6017
def l6018 : Linear 13 := ![-1,-1,1,-1,1,1,1,-1,1,-1,-1,-1,1]
def t6019 := AffineClosure.positive t6018 l6018
def l6019 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t6020 := AffineClosure.positive t6019 l6019
def l6020 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t6021 := AffineClosure.positive t6020 l6020
def l6021 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6022 := AffineClosure.positive t6021 l6021
def t6023 := AffineClosure.negative t6021 l6021
def l6023 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t6024 := AffineClosure.positive t6023 l6023
def l6024 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t6025 := AffineClosure.positive t6024 l6024
def t6026 := AffineClosure.negative t6024 l6024
def l6026 : Linear 13 := ![-1,1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t6027 := AffineClosure.positive t6026 l6026
def l6027 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t6028 := AffineClosure.positive t6027 l6027
def t6029 := AffineClosure.negative t6027 l6027
def t6030 := AffineClosure.negative t6026 l6026
def t6031 := AffineClosure.negative t6023 l6023
def t6032 := AffineClosure.negative t6020 l6020
def t6033 := AffineClosure.negative t6019 l6019
def l6033 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t6034 := AffineClosure.positive t6033 l6033
def l6034 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t6035 := AffineClosure.positive t6034 l6034
def l6035 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t6036 := AffineClosure.positive t6035 l6035
def t6037 := AffineClosure.negative t6035 l6035
def l6037 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t6038 := AffineClosure.positive t6037 l6037
def t6039 := AffineClosure.negative t6037 l6037
def t6040 := AffineClosure.negative t6034 l6034
def t6041 := AffineClosure.negative t6033 l6033
def t6042 := AffineClosure.negative t6018 l6018
def l6042 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t6043 := AffineClosure.positive t6042 l6042
def l6043 : Linear 13 := ![-1,1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t6044 := AffineClosure.positive t6043 l6043
def l6044 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t6045 := AffineClosure.positive t6044 l6044
def l6045 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t6046 := AffineClosure.positive t6045 l6045
def l6046 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t6047 := AffineClosure.positive t6046 l6046
def l6047 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6048 := AffineClosure.positive t6047 l6047
def t6049 := AffineClosure.negative t6047 l6047
def l6049 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t6050 := AffineClosure.positive t6049 l6049
def t6051 := AffineClosure.negative t6049 l6049
def l6051 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t6052 := AffineClosure.positive t6051 l6051
def t6053 := AffineClosure.negative t6051 l6051
def t6054 := AffineClosure.negative t6046 l6046
def t6055 := AffineClosure.negative t6045 l6045
def l6055 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6056 := AffineClosure.positive t6055 l6055
def t6057 := AffineClosure.negative t6055 l6055
def l6057 : Linear 13 := ![-1,-1,1,1,-1,1,1,1,1,-1,-1,-1,-1]
def t6058 := AffineClosure.positive t6057 l6057
def t6059 := AffineClosure.negative t6057 l6057
def t6060 := AffineClosure.negative t6044 l6044
def t6061 := AffineClosure.negative t6043 l6043
def l6061 : Linear 13 := ![-1,-1,1,1,1,-1,-1,1,1,-1,-1,1,-1]
def t6062 := AffineClosure.positive t6061 l6061
def l6062 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,-1,1,-1,1,-1]
def t6063 := AffineClosure.positive t6062 l6062
def t6064 := AffineClosure.negative t6062 l6062
def t6065 := AffineClosure.negative t6061 l6061
def t6066 := AffineClosure.negative t6042 l6042
def l6066 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,1,-1,-1]
def t6067 := AffineClosure.positive t6066 l6066
def l6067 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t6068 := AffineClosure.positive t6067 l6067
def t6069 := AffineClosure.negative t6067 l6067
def t6070 := AffineClosure.negative t6066 l6066
def l6070 : Linear 13 := ![1,-1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t6071 := AffineClosure.positive t6070 l6070
def l6071 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t6072 := AffineClosure.positive t6071 l6071
def t6073 := AffineClosure.negative t6071 l6071
def t6074 := AffineClosure.negative t6070 l6070
def l6074 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t6075 := AffineClosure.positive t6074 l6074
def t6076 := AffineClosure.negative t6074 l6074
def t6077 := AffineClosure.negative t6017 l6017
def t6078 := AffineClosure.negative t6006 l6006
end W113Vega13.C08

namespace W113Vega13.C08.N5960
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5960.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4233cf34bf6f9743c3180,0x1002010101110,[.raw 2 0x1ff7757 8 0x13502012d020a04]⟩,⟨2,0x1d72824778ce2033aa200,0x1001010101210,[.raw 2 0x1f77777 23 0x1350201962e072b012a01260a213c203c1d3c0e01af11]⟩,⟨2,0x22f6c87934c1a01914400,0x1010210101100,[.raw 2 0x1df775f 29 0x12e020a041e3519340530142e282d012b021f0a1e161d021902104117]⟩,⟨2,0x1cbd38aa1db251f662640,0x112101010001,[.raw 2 0x35dddfd 8 0x12d020a04013502]⟩,⟨2,0x634d0e02fa92ff3acb880,0x1000110201100,[.raw 2 0x1fd7f5f 19 0x12e021931012a012978230a20181d0a1a550f]⟩,⟨2,0x639776ed1522be773800,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x1a799e6c174c32cd40a40,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3201963001962e062b01260a1f321e0a193c183c0f03c215012f02]⟩,⟨2,0x1729b42d273703324eec0,0x1101001010021,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,0x10ad204f32111c43bac0,0x111001210011,[.raw 2 0x357ddf5 19 0x1931012a012978230a20181d0a1a550f012e02]⟩,⟨2,0x2c00354b89cdf132b7ac0,0x1101001010012,[.raw 2 0x177ddf7 35 0x1340203db2f08812e172b012a0228322701d2200a1f01be1d0a1c141b01dc1604d819]⟩,⟨2,0x4b56706d8ef7e9d95a040,0x110101010201,[.raw 2 0x35dddfd 23 0x1962e072b012a01260a213c203c1d3c0e01af11013502]⟩,⟨2,0xa375b1cc9ac530ef8e40,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013402]⟩,⟨2,0x683604aaaf06d1ddc640,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013402]⟩,⟨2,0x719b9f4005fe9d90c980,0x1011010201110,[.raw 2 0x1d77f57 12 0x135020a04012d0224022306]⟩,⟨2,0x367610f1b5266b5ef4c0,0x1001021010001,[.raw 2 0x1f7ddfd 29 0x1320214350533192f142d012b19270a220a20021e021b021816103c19]⟩,⟨2,0x42a4c340634d00fcd140,0x1001011020001,[.raw 2 0x1f75ffd 17 0x132021935012b0c200c1d021a0c101e0d]⟩,⟨2,0x12df6b8d72bba1c5f3f40,0x1101011000012,[.raw 2 0x1775ff7 29 0x134012f012e0601c82e0b2b012a0a215a20461d0a1c5016141401fa13]⟩,⟨2,0x17c80ec01dba241519040,0x100101210001,[.raw 2 0x37dddfd 12 0x12d02240223060135020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5960.length) := [(0xab13b9389a12e78f6e80,10,40),(0xf920f76ac64f2a8ff180,12,40),(0x153ecbdfa1b75f0178380,13,14),(0x3d62d4f792fddc2a100,13,32),(0x128eaeb493d7d1a388c0,13,40),(0x6c3c801b3528fec40ab80,14,16),(0xe325dc3cc7165a63ba00,14,22),(0x64f8e0c1ecb5a6ecabc80,14,25),(0x4e3dd00ae9577e94180,14,30),(0x6930bbe85b94cb204c300,14,31),(0x7ac6aa5495a2f6b01480,14,32),(0x94cc3ca3fefb36797cf0,14,43),(0x26db09aa5589f29db5840,14,49),(0x37d9f78c20cfe4fa12380,15,35),(0x5512958899b0ba00e5300,15,46),(0x404ed273814e9b7818ac0,15,51),(0x6cec21e36a4cd6bde980,16,16),(0xd2ab3027b24488105632,16,43),(0x14d37d041f08104f01640,16,52),(0x3c74ff3cfbb9340985b80,17,32),(0x6218a215d41e18efdc0,17,51),(0x1dc62baa79231887e6000,18,35),(0x38d47a20c9a80d9e80b6,18,43),(0x482e5cdc4d3de9a3fb280,19,32),(0x42689615c6681875a6c80,19,51),(0x1f4604ed4066701e23c80,20,20),(0x1834c99e370e3c0976900,22,22),(0xfbf1221b395a699cafe,22,43),(0xc325b4818eb7e59228400,22,50),(0x3e7f88f8ae96f8dd7e80,23,32),(0xecf8a3d3a95a611c0800,24,29),(0xb9d1489fde010bb9880,24,32),(0xc70bcacc0b25951e24b2,25,43),(0xea223fe4e2e0517b96fc0,25,45),(0x2e25c4144c2e3fddab540,25,51),(0x7954e18e0d0a2e8163100,26,35),(0x88cdee9a013000e6bbec0,26,46),(0x62dee0d8ea85abe1fc500,27,32),(0xd099bf393230a7283bc0,27,46),(0xbab7e43378db63f771680,28,46),(0x8bd42f6c4ee9eed8a6300,29,29),(0xb6cb3df80a7374e20d00,29,42),(0x1257a0bfc41a7538836c0,29,45),(0x8a2793e1c163a68b552c0,29,50),(0x3b00cda7505730b218fc0,30,51),(0x146eb6399358a61df1c80,31,31),(0x7f3ae1be99ca0e59ae300,31,32),(0xd79563cfa0ee17fdc9500,31,35),(0xaad7c709ade3c12a3d08,31,43),(0x36b76daf4646fcb0b9880,32,33),(0x110899e712d8fd0103e00,32,40),(0x81478f7b30c7892a12c0,32,41),(0x161248944576e28119b76,32,43),(0x76df970f824aaf0be900,33,35),(0x4ff47aa4cb59879b00180,33,46),(0x2ff8c13322db880225300,35,38),(0x6ffa2abcee278ae47180,35,40),(0x28a85bacb341ae9f1a740,35,42),(0x3b40cb5207aff8583efc,35,43),(0xdc79b1e848679c513b40,36,38),(0xac1d3a28079ce623f080,38,46),(0xf3b649cc8443c1c780e0,38,48),(0x126c8fcd80b1321047900,38,50),(0x191458adfb707933b3ba,40,43),(0x213bc774e823087ff07e0,40,47),(0x6ea8eae571b39b8f3380,40,49),(0x1aaaafd08c249d01633a0,41,46),(0xf9fe23e2ba5be375fa0,41,50),(0x259b66134b45b3075c0,42,47),(0x307da83b4f3d4a92dde0,42,51),(0x14318a7f1cbd6ba7a9ec,43,43),(0x3f27d988ef5fc726298a,43,46),(0x184ea1226efa9ff33387,43,51),(0x2b4343bdf599e339465ed,43,52)]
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
theorem conclusion : AffineWireTree.Solves t5960 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5960

namespace W113Vega13.C08.N5961
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5961
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5961.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x253a260b2a80a1ee83ec28,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x75f40c23903ba5d430fcd4,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x15732091bff721223c6d38c,0x110201010001,[.raw 2 0x35fddfd 25 0x13502053405330a300a2f0f2e052d0a23021b021806141415]⟩,⟨2,0x107de2eacb9a7b8190a740,0x110101010002,[.raw 2 0x35dddff 21 0x1350205340a330f2e0a22021b021a041602151411]⟩,⟨2,0xe5fe085912d9908fc9bc68,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3201963001962e062b01260a1f321e0a193c183c0f03c215012f02]⟩,⟨2,0x62a2485b27387eb7ba1b64,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x40976f1ed78d46ab334034,0x1001210101110,[.raw 2 0x1f77757 25 0x53405330a300a2f0f2e052d0a23021b021806141415013502]⟩,⟨2,0x9d72aec6313d14a179a334,0x1101001010012,[.raw 2 0x177ddf7 25 0x134021435142f2d2e0f2d012b14270820021c021b10162d15]⟩,⟨2,0x53d5e14ef64b1e60cf52c8,0x1000100111102,[.raw 2 0x1fdf55f 36 0x1e13501af3401e13003a92e01af2d0b2b012a0a21462001aa160a12141103db19012f02]⟩,⟨2,0x1280491c6ffb7eb8216b38,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013402]⟩,⟨2,0x226d4ea4e12100a0a0c848,0x1100201010001,[.raw 2 0x17fddfd 12 0x1350134012e060127020904]⟩,⟨2,0x70a311de451aad7f74f17c,0x1011010100112,[.raw 2 0x1d777d7 31 0xb2b012a04a6220a1d0a1a0a1678156e140a0f6e0e04d81501350133012e06]⟩,⟨2,0x5e6858468213ba33a1b95c,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,0x1b6e41907c31b12b3b28fc,0x100101011002,[.raw 2 0x37ddd7f 31 0x1350133012e060b2b012a04a6220a1d0a1a0a1678156e140a0f6e0e04d815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5961.length) := [(0x30f3e47538988ced095b18,13,35),(0xd437b299967e71e455cd8c,13,51),(0x4217cf69adf9a8cd05c020,13,52),(0x44ab2a73214df2a7a70b48,14,14),(0x773ee81b8a50865ae30088,14,16),(0xc8bed89912451c3a84d08,14,21),(0x923890655d4eb148eaf6d0,14,22),(0x724aa94caa8d3f8000d9d0,14,25),(0x5d057a13b7c0e183a2d320,14,31),(0xdb1ab4852b93c65b85294,14,40),(0x168f5d3bb2a46d99fe6ffe,14,43),(0x101e8ffb80b0e4135c955e4,14,52),(0x29b2d9da6802013122709b4,15,46),(0x115046404821dc7203c8ffc,15,51),(0xad11e69d03664c9496ffe0,16,16),(0x11793897521b9bf22d2660,16,43),(0x154ca61370a0dc74e8d0938,17,48),(0x12b9a1740d6cc9d183393d0,18,32),(0x5457154881b73ea154de0,18,43),(0x1541c848df35d59d966398,20,20),(0x28df54d4453f814b67acc8,20,32),(0x328e56a0758acab367a878,20,46),(0xaab2738522fa2d1689bbb8,20,50),(0xfbec9f000c127d2ac72d8,21,21),(0x2d5587a8987b0d861e7c88,21,27),(0x130723612cda9a7a76993a,22,43),(0x270167a0cd525ef1e73e34,22,50),(0x342a3c3c94ec8b7b69a208,24,24),(0x11ab0342c7d815e96bd60f8,24,25),(0x11ba6b440f63c45888e6fd0,24,29),(0x207525f5525ccd7c06f3fc0,24,48),(0x612ba95ad2e767ee82737c,24,50),(0x20c344415cf6ec4df83490,25,27),(0x172343311909329b3d30d64,25,51),(0xc33dfdc8e59cf09238babc,25,52),(0x739e86a35b8342a78e12c8,26,32),(0x105a31c2ac6d8de74eb16c0,26,35),(0x2b19858654da9859960c208,26,46),(0x4d82a4781484ca82f33e50,26,50),(0xe17b5f95045266159b4744,26,51),(0x12f925f5f26ef87d43af3b0,26,52),(0xf3654818badb83c244d310,27,32),(0x2884ae01f7b07c2e94a4d0,28,32),(0xd639329ba10f8bd8281a84,28,50),(0x29ba6f32f0333511f7f7c,29,42),(0x2a89641c093d4658aae2810,29,45),(0x14bb07d2850610b9131e750,29,46),(0xa33230a4a0ac6a07fb8718,30,46),(0xaa8c1234606376f2f5eb0,31,31),(0xa988f6527daf9b9f821908,31,32),(0x1e322c12e5807eb4c24750,31,35),(0x200efdba18051d21aac2a0,32,33),(0x4c02fdd9ae735a770d768,32,40),(0xab94f454bf8036127f1a4,32,42),(0x25f2011fce84a398bf0c1c,32,43),(0xfcdfdfc16dcb34734f498,33,46),(0x8ef3bceb18a5c461a6124c,35,38),(0x3ad7a0c3dbfc31286cf310,35,41),(0x91156226a8fd2c7dc61540,35,42),(0x84b9c61e17595623626986,35,43),(0x7602d8e0370686e6232,38,40),(0x279a6bd97ce11926217236,38,44),(0xd0844d4b009a1483ae44f6,38,46),(0xf2becab70c0c1c80f6f98,38,50),(0x3d1de5d7defe22e8df894,39,42),(0x3e962acf353353b816cc8,40,43),(0x35dfa458c194b42bfdb18,40,47),(0x1a567203d609e01b986d38,40,49),(0x2a5b8983067fc7c705dc8a,40,51),(0x3c0d1219a4df38a0280cae,41,46),(0xf295084bf2a6821700136,42,50),(0x176bc2ab79b3b73d19159,43,43),(0xbb3d51c0257119b9ac5f43,43,46),(0x90259af705d8921f4f3a3,43,51),(0x7096f3f134a88a76e93c3c,43,52),(0x7be36600427c1f2028f109,43,53),(0xd0581a55fa62d33fa3e4dc,48,48)]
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
theorem conclusion : AffineWireTree.Solves t5961 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5961

namespace W113Vega13.C08.N5963
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5963
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5963.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x79ff24a4f0f4f16e5cc,0x1101021010011,[.raw 2 0x177ddf5 12 0x1320130012f020b08013402]⟩,⟨2,0x11e5596cfe51bfd4f7fc,0x1101201010001,[.raw 2 0x177ddfd 8 0x135020904012702]⟩,⟨2,0x8ed916bb195eb386dc,0x1101201010011,[.raw 2 0x177ddf5 27 0x14350f330530052e081d02190418041404130210060e2317013402]⟩,⟨2,0x9d39425b92f664ae8c8,0x1000210101110,[.raw 2 0x1ff7757 12 0x130012f012e06012d020a04]⟩,⟨2,0xd18b2d82153a7ae63d0,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x286311c140baf7d5f88,0x111201010001,[.raw 2 0x357ddfd 12 0x12d020a040130012f012e06]⟩,⟨2,0x102bd9f66140b4ac1fa4,0x111021010011,[.raw 2 0x357ddf5 29 0x5330a302d2f012b05270a230620041e041d0a18020e0c0d3219012e02]⟩,⟨2,0x24ca19d0704ef4df4ea4,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x3a2cd760d00aeec8b62c,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3201963001962e062b01260a1f321e0a193c183c0f03c215012f02]⟩,⟨2,0x640e284b0870daadbf4,0x11210101110,[.raw 2 0x3d77757 21 0x534053305270a23021d021b021804140f11013502]⟩,⟨2,0x11880b0623db8366f558,0x1011010100112,[.raw 2 0x1d777d7 31 0xb2b012a04a6220a1d0a1a0a1678156e140a0f6e0e04d81501350134013306]⟩,⟨2,0x6c970c742f5b0958544,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x1320130012f060134020b04]⟩,⟨2,0xedcb7ffd848994a10e8,0x100101011002,[.raw 2 0x37ddd7f 31 0x13501340133060b2b012a04a6220a1d0a1a0a1678156e140a0f6e0e04d815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5963.length) := [(0x9a6ae4ea94f83d2d4c,2,42),(0x1ab3cf068c496c7055b8,12,43),(0x61a666e59bf5a2b9dd08,13,35),(0x2b3afed096f17cfaa87c,13,51),(0x183e15a5be3c5001be34,13,53),(0x872622814eb884da610,14,14),(0xb0a80d95148714df538,14,16),(0x1d74f8ba8be218c19f78,14,21),(0x1c86b5b75f7751971bd8,14,22),(0x6dacb6fe47d9b2258b10,14,35),(0x23f34f864e009cc44c8,14,42),(0x58dbb5bbd8fe512ba3bc,14,47),(0x81f6a8676436b7a1a9c0,14,53),(0x321fb3745e09496113e8,15,46),(0x5e4a30489e16370d8c18,15,53),(0x7eb657f4aef9b9acec0,16,16),(0x24a79b81e3ca9acab020,16,32),(0x4ed823cdac00c203480,16,33),(0x9aa9a143e446a3daf78,16,53),(0x28a13038f3dcafb99a30,17,29),(0x526e767e8682768abff8,17,48),(0x67f4ca5cdc5aa14b3b90,17,50),(0x4788ee80448774646a34,17,51),(0x461d241a1a7cc71dfb0,18,32),(0x6d88000014050ee45e4,18,48),(0x26deb452875064f12dc,20,32),(0x3792ad4326be71e08f60,20,50),(0x5a77c0f3afbc5903bc8,21,21),(0x8e3ca5b5e68da5c9988,21,24),(0x158330f292eff5654c38,21,29),(0x77ee7c238c6b0925c130,21,45),(0x20c374534de0ad879984,22,48),(0x241662943ec1bb7406e8,22,50),(0x2f382a1065344baa3648,23,35),(0x259ab0238d2aa84d5190,24,29),(0x1187c9fac256c8da3d08,24,32),(0x6ee4e42a03ed74b7634,24,45),(0x6399830d143fa27762ac,24,46),(0x4cff8b4009fcf2c04318,24,48),(0x34161e1acd64dc8ad4b4,24,50),(0x1438a2257a0bbcf71678,25,35),(0x5e3c4ad627793a89bb38,26,35),(0x666c1b16da4b0ddc7bf2,26,51),(0x8b5530cf9f1fc0ac8e0,27,32),(0x268457e25c404859da98,27,46),(0x224272ab89f81587c020,27,52),(0x83e566e174c8f7b7610,28,32),(0x1de964e5d901ae05c35c,29,32),(0x86b40f8d73c266637954,29,45),(0x4a5cb489486470df3da4,29,50),(0x348a4f8172bafea5c10,29,52),(0x380b747f43a32b3626a,30,51),(0x9225c2a820a08db088,31,32),(0x27e18858ee3a9bd11dc6,31,51),(0x1fe55486a3b949f15744,32,33),(0x2541eb2a689e1d81d62,32,40),(0x1b742e25605f8b472150,33,51),(0x2e0f1caea877ebefb244,35,38),(0x2ab39870b1839660e1b0,35,42),(0x1343a371710f754a1738,35,43),(0x343346c644077f3acc,38,43),(0x2252bbdd14ffca412804,38,46),(0xc46045ba4fd5406344,38,48),(0x5c52e7cd777ce67e966,38,50),(0x41f65e5e61a27c9e6ea,38,51),(0x723db825a148432532,40,43),(0x80ae845c7d82d87b15e,40,51),(0x6582eca09d144c4e8d6,41,46),(0x5a86db5c53207bcd953,41,51),(0x10b5eafe108460932746,42,48),(0x8a7765eb2330d74512c,42,51),(0xde53fe7b9e8e9965cac,42,52),(0x5673e799cd115c5bda,43,43),(0x3584fb4a861f6983a5e,43,44),(0xc05851fec7cf5d1d3f4,43,46),(0x67c5097dae1c9fec04a,43,48),(0xd0b30fa8c7ec8a132b,43,51),(0x3207142584386d56dfa,43,53),(0xb4f66f59df52bdbc1c4a,45,45)]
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
theorem conclusion : AffineWireTree.Solves t5963 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5963

namespace W113Vega13.C08.N5964
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5964
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5964.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x222ea51aea9bedf30,0x10210101100,[.raw 2 0x3df775f 25 0x13402053305320530052e052d041d02130210020e0a0c0f15]⟩,⟨2,0x32a9f186da3a1bb48,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x33d60d6f925892510,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x12e0232353231022b012a022901a0231420161d14130a0e019b15]⟩,⟨2,0x53f7458ac07ad15f0,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x12fcd3c051964e0350,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3201963001962e062b01260a1f321e0a193c183c0f03c215012f02]⟩,⟨2,0xe8abb419bfc433310,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x10436feb2b290b3e68,0x1012010101110,[.raw 2 0x1df7757 8 0x135020c04012d02]⟩,⟨2,0x1d82174c79259e740,0x1101201010011,[.raw 2 0x177ddf5 25 0x53305320530052e052d041d02130210020e0a0c0f15013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5964.length) := [(0xb77cba8a6bb9e7970,6,17),(0x160cdee51959f06028,10,49),(0x24a158239cc41914d0,12,13),(0x70bdd7a2498a16a694,12,14),(0x232d1d137ee6f2900,12,33),(0x14aa5d8e588fe01fe,12,43),(0xbbb6216c7659b4a58,12,49),(0x50c67e9e41c65a5578,12,53),(0x106fa12dab52f4118,13,43),(0x1a47d1373b193ec9c,14,18),(0x17d10ae5507ebef30,14,21),(0x953729ae548ced7bc,14,22),(0x160ab04ff6e2d35398,14,29),(0x64a6abc8db5c2f0a0,14,31),(0x9382c920a72da3230,14,33),(0x70984f8ee5acc5a6c4,14,35),(0x4d7ae9c93ab4d8628c,14,36),(0x27568d52f7da55f2,14,42),(0x26859aee79168ee94,14,49),(0x95b1714dfac513af8,14,51),(0x1ecfe4f668b07cded0,15,35),(0x16a9935421196860a0,15,46),(0x1886a362c9e36907d8,15,51),(0xe3bcc4f8a907b72a0,16,32),(0x1c5765f613482a9b0,16,33),(0xd7dc0479fbdb71750,17,35),(0x110604881d957969f8,17,46),(0x295db3dbb74af87240,17,48),(0x1edf43135c38718598,17,50),(0x21ca1bba7f9a464ed0,18,35),(0xc15ead076bed3b78,18,50),(0x157b2b91af4eb28568,18,51),(0x2fe7c7a52251bb82b0,19,35),(0x57eb628d2f72d73a78,19,46),(0xc0a6143452d96690,20,32),(0x7adaa82dbf560bc20,20,48),(0x15ccbebd8bc176830,21,32),(0x12f0e9a04c859a8aa8,21,45),(0x255c8794b7022dfdc8,21,53),(0xa6591149f31537bf0,22,33),(0x7f69f138b30a2c378,22,50),(0x37177ea99f2701fd0,24,46),(0xd8c58d6088e7140a8,25,51),(0xfd717daf98803c590,26,46),(0x267016f872926a39c0,27,35),(0x12f47e780722de0928,27,46),(0x139167668e054827a8,28,46),(0xa226ce994e0492f08,28,48),(0xdf195938e7cd861b0,28,50),(0xc9dc92ebe639b190,29,32),(0xa75cf0582b9e3277a8,29,45),(0x532e0e2710e2697748,29,48),(0xf06c39bf4424aef10,32,33),(0x43f0d2b13c80ec0c0,32,36),(0x1df6b4ca4f8ee70d8,32,40),(0x76f0d8b9065e4480,32,41),(0xa5fa5d7f0363b7348,32,48),(0x2cafa2144e988b5190,33,46),(0x7574f520345dcd730,33,53),(0x3906880c17b3d6418,35,38),(0x18e9928796d562ee8,35,42),(0x5712507ee51f24d50,35,43),(0x1450de1496890418378,35,45),(0xdd2ac65b4d0ca8f88,35,51),(0x3828f1b896c39f280,36,43),(0x165feff0ba5f4c4af8,36,53),(0xc6f4689b8d26d82fc,38,46),(0xb9c348e479b764ec,38,50),(0x27aada632e2b377f8,38,51),(0x3a6dbd86cbe229db,40,43),(0x399e1ba2ad198870,40,51),(0x29bbd4eed46fa96,41,43),(0x49f57c32245eca0c4,42,51),(0x23e1e43915fac66,43,43),(0xcadb236e5552f5a2,43,44),(0x69265ea8f1d2946dc,43,46),(0x6f221af877dc19ce1,43,48),(0x5f442b9541fafbcc,43,50),(0x2a750ebfa35cc61f2,43,51),(0x3335bffd580df44ef4,45,45),(0x4cff924fefe3bc6edc,49,49),(0x426ec1095e5b3f6b98,49,53),(0x34543f2f02f6e94fcc,52,52)]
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
theorem conclusion : AffineWireTree.Solves t5964 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5964

namespace W113Vega13.C08.N5967
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5967
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5967.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x16d5248f6a4ee165e48,0x1002010101110,[.raw 2 0x1ff7757 8 0x13502012d020a04]⟩,⟨2,0x7b435d71bbf06bfca8,0x1001010101210,[.raw 2 0x1f77777 24 0x1350201963301962d072b012a012646213c203c0e02c511]⟩,⟨2,0x10710cb8abcff725350,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3201963001962e062b01260a1f321e0a193c183c0f03c215012f02]⟩,⟨2,0x853e94352c402f6f12,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x1521ca0d9f55c27de36,0x1000110201100,[.raw 2 0x1fd7f5f 19 0x12e021931012a012978230a20181d0a1a550f]⟩,⟨2,0x1f59f427a37e3e7388,0x1010210101100,[.raw 2 0x1df775f 12 0x1330203040130012f012d06]⟩,⟨2,0x13d17ef8fc429917e0,0x101001210011,[.raw 2 0x377ddf5 14 0x130012f012d0223080133020304]⟩,⟨2,0x16ef593fc24dd84fd8,0x1012010101110,[.raw 2 0x1df7757 8 0x135020a04012d02]⟩,⟨2,0x3a083adfd2b0418db0,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x426cba4d5dea905610,0x1001010120100,[.raw 2 0x1f777df 8 0x134020131022404]⟩,⟨2,0x9ca93162094485ae90,0x110101010201,[.raw 2 0x35dddfd 24 0x1963301962d072b012a012646213c203c0e02c511013502]⟩,⟨2,0xa908308ae1e18b3f0,0x112101010001,[.raw 2 0x35dddfd 8 0x12d020a04013502]⟩,⟨2,0x4c6e2c4f2b6fb4e148,0x111021000011,[.raw 2 0x357dff5 28 0x12f027d3201963001962e062b01260a1f321e0a193c183c0f03c215]⟩,⟨2,0x81a1a5d2ea73b75238,0x110121010001,[.raw 2 0x35dddfd 13 0x192f012b012632241909013502]⟩,⟨2,0x2ab6907fa89741baa0,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x1ab25404cee415bfc0,0x1020110100100,[.raw 2 0x1fd77df 6 0x13302013102]⟩,⟨2,0x43133c543c5a2dc6c0,0x1010210100100,[.raw 2 0x1df77df 12 0x133020130012f012d020308]⟩,⟨2,0xbc4c9a983f3d149c0,0x111001210011,[.raw 2 0x357ddf5 19 0x1931012a012978230a20181d0a1a550f012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5967.length) := [(0x17ed9eef7a6989c520,11,43),(0x32939ded47528dafe10,12,13),(0x8cc79779da0d47502f0,12,14),(0x13a0900ca86a45d9c8,12,40),(0x30d19c4e51f939bec0,13,14),(0xb57e3cd1b768996a30,13,16),(0x1d14b7310999f340,13,32),(0x8041c2619add1c26e,13,43),(0xd2452e6b9b66efde0,14,14),(0x5cb46926a54d368060,14,16),(0xed4c4602b269ba66e0,14,25),(0x1d9050cd200264c7db0,14,31),(0xbca0f3f3c93468dab00,14,35),(0x20e86bf42cf628c7b50,14,49),(0x5c3fefe629be35c938,15,46),(0x24e65ff5aa4c1583b0,16,32),(0x2b48585536c66068c2,16,43),(0x121f5bfc1af935962f8,17,48),(0x5581b0717d20e2cf70,18,18),(0x1c59e13d910c58f08e0,18,35),(0x2713d344a3d6e95210,18,43),(0x11513d8969edb602f80,19,32),(0x29e15e4ef5602427290,20,35),(0x27ec9cd628415d7118,20,53),(0xff267c6ffa80ac7a0,21,29),(0x43968ccc1da760e5490,22,46),(0x66e1512f547bd7e798,22,47),(0x784177286318d64a0,22,50),(0x1325f47d6b9da840,25,43),(0x784177286318d64a0,25,45),(0x74a6f793e69d1f2cc,26,46),(0x1ee4e75aa4d6cdac38,26,53),(0x47e382a312603609570,27,35),(0x2dfb1358cb23fb98f6,28,46),(0x25cd8fd87c29095d250,29,29),(0x16391b0311af1d4d1e8,29,45),(0x2b29d644d489c05f210,29,50),(0x26e1e8b0499060e8270,29,51),(0xc8a6bc3b35cdf8c18,30,43),(0x9c7a1ba9a51eeca438,30,46),(0x17971c875a0b4f8cc10,31,32),(0x167dcc3d6d5e9f7eb8,31,43),(0x17ccd72bd5447818370,32,33),(0xa2aede227977e01e40,32,36),(0x22874e7254bdae6010,32,40),(0x2d172ee2837b11cae8,32,41),(0x71b8f889b976c1a200,32,44),(0x99a1cec91406f6e5f8,32,48),(0x6431daa9aeca33920,33,43),(0x28fb3efd2db6d879c44,33,46),(0xe9ae1b88e10e674090,33,48),(0xcd8ee63c1e09622a40,35,38),(0xcc47f047e829b12d18,35,40),(0x1ab25404cee415bfc0,35,42),(0x14dd1f31c3abe675ec0,35,43),(0x12a15c1343c50669f0,36,38),(0x6ad7b749e22260cb40,36,43),(0xc324d7688430830b2b,38,46),(0x2e1ff7f314df1ae49c,38,50),(0x3d33ef70e92fb4f73c,40,49),(0x2425f737034720f9a0,40,50),(0x3cd2c33a7133525100,41,45),(0x3e56bbac245cdda707,41,46),(0x2ac0d838be907167b8,42,45),(0x14c7153d61cff01077,42,46),(0x148fb308e6704bd244,42,53),(0xcc971823a05d429c,43,43),(0x4d796ab84cddef52e0,43,48),(0x9c21c4a08fdeccbd75,43,50),(0x3be59e23951604bba34,48,52),(0x10454be6c983d1c3900,48,53)]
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
theorem conclusion : AffineWireTree.Solves t5967 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5967

namespace W113Vega13.C08.N5970
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5970
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5970.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1946f7a4b10292709f51c,0x1001010121100,[.raw 2 0x1f7775f 14 0x1340131012e0601350130012f06]⟩,⟨2,0x1e7f876610bdae81722c,0x1001200111000,[.raw 2 0x1f7f57f 27 0x1370219300d2b022a012604a624141f781e781b6e0e0a0d04f115]⟩,⟨2,0x13442d7532a156a2f965c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x137020204012f02]⟩,⟨2,0x201f2065d5b46c84812dc,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3201963001962e062b01260a1f321e0a193c183c0f03c215012f02]⟩,⟨2,0x3a5c7e1ed649af268312,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x9bf47f23f185dbfd42c,0x1001010120100,[.raw 2 0x1f777df 8 0x134020131022404]⟩,⟨2,0x2a8ac7f5ef96170f232c,0x1001010120110,[.raw 2 0x1f777d7 14 0x1340130012f0601350131012e06]⟩,⟨2,0x9e0dc69707ebc83a96a0,0x110201010001,[.raw 2 0x35fddfd 12 0x135020130012f012e020908]⟩,⟨2,0x71228917182bf29356ce,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x189f9be0cf19ea612878,0x1001210101110,[.raw 2 0x1f77757 12 0x130012f012e020908013502]⟩,⟨2,0x2925a7d5ff84d22c59fc,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x19ccbaa67673440b1d80,0x101201011011,[.raw 2 0x377dd75 14 0x1310130012f012e012d0a013302]⟩,⟨2,0x31574cebfff4db0b3d58,0x1020110100100,[.raw 2 0x1fd77df 6 0x13302013102]⟩,⟨2,0xc31aeb4b13c1ae70c0a4,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,0x1b466484581b5827ee4c,0x121001011011,[.raw 2 0x377dd75 6 0x13102013302]⟩,⟨2,0x9cadff4103b5d34bb3e8,0x110211000111,[.raw 2 0x35f5fd5 27 0x19300d2b022a012604a624141f781e781b6e0e0a0d04f115013702]⟩,⟨2,0x9f968c0109729532968,0x110101021001,[.raw 2 0x35ddf7d 14 0x1350131012e0601340130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5970.length) := [(0x30eef94002efe0c8d1d04,12,33),(0x44b3f533fbab40ae1038,12,43),(0xa709dc880a43a63bf560,13,14),(0x2b579f300a15442ea026,13,43),(0x422636abfc28098f84fdc,13,49),(0xaaeebd0cbc049b9f34d0,13,54),(0x16125f93010ea61290230,14,14),(0xafa6f168a5b58cb9e3d8,14,16),(0x9b89ebe57c693e49fb40,14,22),(0x7a174a7654f27e578f268,14,35),(0x1cfafb473988dc232e10,14,40),(0xd68b680297354b5bda80,14,49),(0x218653cf1c48288630998,15,35),(0x1680b1c5c5dab55eb9088,15,46),(0x138659f150fdf0449d798,16,16),(0x15a0faf0d277f93dd1a6,16,43),(0x13f2d180212e52a652d0,17,18),(0x3296e9571c9230bce0998,17,48),(0xff47c1533da338e52c00,18,32),(0x91d81309a366c72db060,18,33),(0x2c45d1b3101703c54c2c,18,43),(0x11495b0f28e92ed06e5c,18,48),(0xe33fdb7e29e8d4912d28,18,49),(0x1337f06e0ed48e3e1ae88,19,49),(0x83a09d480c1e227737b4,19,55),(0x1675d591df701645cdd40,20,46),(0x86fa0811a438bb890ca0,22,32),(0x275e979c74e4a72297e,22,43),(0x228d3378a4ce5f93e88e8,22,48),(0x5f3a955559c2421913a,25,43),(0xb05a209566d732777910,25,49),(0x9354276c4e4ccd6cb928,25,52),(0xc2888ac2bb1add7b2838,25,54),(0x2d03c7a953ad69e2a07c8,26,35),(0x6eff90a1cb210d167c26c,26,46),(0xaac55c9df68518892c50,26,48),(0x46277f017f6266544c5d8,27,46),(0xc5783b2c62940d8cf6c8,29,29),(0x12557d2c9f47dae23e598,29,32),(0x23e60cdeab80f3038f97c,29,39),(0x2d26704731ad33fe2cd0,29,45),(0x5afd24e2e2aadf34fd38,29,51),(0xcc9e9c77b3d9c5b383f0,31,32),(0x73d3e0cacc9d4900684d8,31,35),(0x1233d4d56e591e2fe5b0,31,43),(0x10b965166b454b8f4a454,32,33),(0x78a4c6d0e85b0cffef6,33,40),(0x661309bacb5ecf0c9bac6,33,46),(0xfc51dbb25d76f11605ec,33,53),(0x333c969cfe8275c76c5d2,33,55),(0x988e40eaae4869761b98,35,38),(0xa6e3ca957b4534a82f84,35,40),(0x75080c5f9899dff84d8c,35,41),(0xa6dc906a8758d5c993f0,35,42),(0x23fcd4d9a35affdd20da,36,43),(0xf14acfd08c8e2bc7dcba,38,46),(0x1cb4740057f8be97dd86,38,50),(0xa33a7c033d96db3f752,38,54),(0xe590ecc7d369a0dd279c,38,55),(0x25cd68b20a73788d1e0cd,39,39),(0x3493bb4e2a8228d1a85,40,43),(0xc298744d33a7e96a4,41,43),(0x99930079d50b2fc376a,41,46),(0x29cb120bc2be2a566a40,41,54),(0x9caa6bb372e17b3d9826,41,55),(0x737f0a16f339753043c2,42,45),(0x1a2b62a9777d2ac84f86,42,46),(0x15b5c0f8f81211bf67f6,42,47),(0x909bf1a94473abca604,42,52),(0xb215391c4714c33c53,43,43),(0x3eed1dc88ccc07cb2560,43,48),(0x4efc093ef8f2227d6581,43,55),(0x2748739d13bc6389e7b84,48,48)]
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
theorem conclusion : AffineWireTree.Solves t5970 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5970

namespace W113Vega13.C08.N5972
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5972
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5972.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x61122e0743b038ee,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x198ed7749fbfa3ec8,0x111021010011,[.raw 2 0x357ddf5 27 0x7d347d3102ac2f0c2b0226781e461d141a3218780d04d815012e02]⟩,⟨2,0x309f99a68f302dddc,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3201963001962e062b01260a1f321e0a193c183c0f03c215012f02]⟩,⟨2,0x2afc29a1dffea8e28,0x110201010001,[.raw 2 0x35fddfd 12 0x135020130012f012e020908]⟩,⟨2,0xf43a10eb37e7f52e,0x1001010121100,[.raw 2 0x1f7775f 14 0x1340131012e0601350130012f06]⟩,⟨2,0x2a47c96bfb5256a0,0x1010210101100,[.raw 2 0x1df775f 12 0x12e020a040130012f012d06]⟩,⟨2,0x3c24c9a644a5d18c,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x9c822a0c230edbd4,0x1011010100112,[.raw 2 0x1d777d7 19 0x1934012b012a0a1d14160a150a104b0f013802]⟩,⟨2,0xc874efe2d10164a4,0x111021000011,[.raw 2 0x357dff5 28 0x12f027d3201963001962e062b01260a1f321e0a193c183c0f03c215]⟩,⟨2,0xb5d1a1b8dd6822d8,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0xd133fd765f3591c4,0x100101011002,[.raw 2 0x37ddd7f 19 0x138021934012b012a0a1d14160a150a104b0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5972.length) := [(0x1385f4468cc121e68,11,13),(0xa360799af749577c,12,13),(0x7786fe9e2c7156854,12,14),(0x149c83cfb4bd59fb2,12,43),(0x1f329155563f41b4,13,16),(0x4cbcf6232785d2be8,13,35),(0x7a14d0f64f30f278,13,48),(0x1b277f9eaac1a11ea,13,49),(0x73e061c70af27df94,13,56),(0x1c954cd8366678fb4,14,14),(0xb6625aba7590b1c4,14,16),(0x1073e12634c856fbc,14,21),(0x3ff27c4e1a77864,14,25),(0xb334ddb4e177c96c0,14,35),(0x10f3bcdb0217338d2,14,53),(0x11f6b149470238b70,14,56),(0x605e4a15f24f1ac10,15,35),(0xebd8facfddb49f02,15,48),(0x2f0b741b0e3570fbe,15,56),(0x9d60c5038b3d852c,16,16),(0xb554b7dab9eacaa8,16,32),(0x5cd2f2eb34f14e32,16,48),(0x1f7b6ba6258bfa03e,16,49),(0xc0361ad4c17cba44,16,54),(0x13265664a034d44e0,17,25),(0x8c465b96b3d98410,17,29),(0xc1beee553c6ec1ec,17,32),(0x4772a028c5b041b6,17,44),(0x28e91334c1e77940c,17,48),(0x11e24fcb936daa518,17,50),(0x26197acdfbdedbbd4,17,56),(0x20ace51efe41de4c,18,32),(0x1132da7e8dfecb6a0,19,49),(0x648ec5091bd788374,20,46),(0xb57db15a809bee24,20,54),(0xdfd5d66dc8f99cd8,21,29),(0x13e0fdf2b3b6897c,21,45),(0x21e3b0593711275b8,22,32),(0x3ed205e395020097e,22,50),(0x3642659dfa01630a2,22,55),(0x295294f15cfe7740e,22,56),(0x1bfd34503cf8e46d8,24,46),(0x365530dc15697b27a,24,48),(0x322a2e440c0609124,24,52),(0x1ff87484398b7a00a,25,49),(0x27413a4462d41f05e,25,52),(0x4a096f439fb558f10,26,35),(0xcced12e0bf10ed08,26,48),(0x37bb7e2314fe9eb54,27,46),(0x55782951fbde6158,27,54),(0x36c7cc3b5af2a6ff6,28,56),(0xe576a9b980156040,29,32),(0x506ae22f0dd733d4,29,43),(0x73af2cd9058ffb096,29,45),(0x2136c3ea55e440c0a,29,46),(0x1aedcb48ef2295ee2,29,54),(0x60bd03941ce6f83a,30,48),(0x18a66bb1ac63d0278,31,35),(0x871c79da06af59a8,32,34),(0x4708f7a31df48a5a,32,42),(0x578cd12eba3728e80,32,56),(0x1b0b39f13f21e9be0,33,35),(0x9ad9da441f8bf42c,33,48),(0x2ed017ca6aa30582c,33,56),(0x3ee2b188485115d52,34,50),(0x152e82ed83cb546e,35,38),(0x8ec5ff46d268c674,35,40),(0x14a58c060b4f13374,35,42),(0x1ae0f24500e5739cc,35,43),(0xa00846bf452eb6db,38,46),(0x2008ce7eeb7ba33e,38,48),(0x6b92623cfd29fad2,38,56),(0x2f154e16826d2c5e,41,48),(0x39637ad73fb70079,43,45),(0x1673670b695a17259,43,46),(0xbd06c9ebf933edca,43,56),(0x57cdd3f559f831ddf,44,52),(0x8784c992f6321af86,44,54),(0x63afbfd7cf97ac6d6,47,54),(0x36e29ee3acbac2dff,48,48),(0x25ee04185c83085b5,50,52)]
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
theorem conclusion : AffineWireTree.Solves t5972 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5972

namespace W113Vega13.C08.N5974
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5974
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5974.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x5939b918758,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3201963001962e062b01260a1f321e0a193c183c0f03c215012f02]⟩,⟨2,0x34758dab4a0,0x1000120101100,[.raw 2 0x1fdf75f 27 0x12e027d347d3102ac2f0c2b0226781e461d141a3218780d04d815]⟩,⟨2,0x106a43cd5d8,0x1021010101110,[.raw 2 0x1f77757 10 0x1380131012e06013502]⟩,⟨2,0x2d77a21828,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x5c26ef887d0,0x110101010002,[.raw 2 0x35dddff 16 0x1350201390130012f012e012d02230c]⟩,⟨2,0x19091902e0,0x110201010001,[.raw 2 0x35fddfd 12 0x135020130012f012e020908]⟩,⟨2,0x63b30099b8,0x110201010011,[.raw 2 0x35fddf5 12 0x1350130012f06012e020904]⟩,⟨2,0x1ce13238880,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0xbd44de9fe8,0x1021010100110,[.raw 2 0x1f777d7 10 0x1380201350131012e06]⟩,⟨2,0xd372549ae8,0x1012010100110,[.raw 2 0x1df77d7 10 0x138020131012e012d06]⟩,⟨2,0x496e40edb0,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xa4b00a6d60,0x1001010120100,[.raw 2 0x1f777df 8 0x134020131022404]⟩,⟨2,0x102c55af4d8,0x1001010121100,[.raw 2 0x1f7775f 14 0x1340131012e0601350130012f06]⟩,⟨2,0x72803b93110,0x1001010101112,[.raw 2 0x1f77757 16 0x1390130012f012e012d02230c013502]⟩,⟨2,0x3fa999f9b0,0x111021010011,[.raw 2 0x357ddf5 27 0x7d347d3102ac2f0c2b0226781e461d141a3218780d04d815012e02]⟩,⟨2,0x25ef76df58,0x1011010001112,[.raw 2 0x1d77f57 10 0x13902012d0224022306]⟩,⟨2,0x475e1b5ee00,0x111021000011,[.raw 2 0x357dff5 28 0x12f027d3201963001962e062b01260a1f321e0a193c183c0f03c215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5974.length) := [(0x29d516bc2b30,1,14),(0x1ba411131228,1,52),(0x1279ae3bacb0,3,13),(0xe56380084c0,3,16),(0x1057531ad2d0,11,12),(0xe5038fe7540,11,14),(0x110b92d4400,11,16),(0x85fad8ffa9c0,11,35),(0x648b07fae0,11,43),(0xa9de4c47d40,12,14),(0x55b45d2d5c0,12,17),(0x1e683319dcc8,12,50),(0xe3d9c45d098,12,52),(0x173c6ec2a698,12,55),(0x14f541008868,13,49),(0xaf6f4fdfc00,14,35),(0xd2fb7b98f68,14,46),(0x211aab587c8,14,47),(0x4a38ba4e308,14,49),(0x9f2b89b02f8,14,55),(0x54c965108a0,15,46),(0x83effb524a8,15,48),(0x1831805cf98,16,48),(0x4bac2f70d10,16,49),(0xf6e68b3840,16,55),(0x2fe3655970fe,17,35),(0x24ad2d0d030,17,46),(0xd7b12e8d88,17,48),(0x93fd94137b0,17,49),(0x458af46d820,17,54),(0x174cc62132a,18,35),(0x21ddefb568e8,22,35),(0xbdad525cb8,22,44),(0xa858cb6ff00,22,54),(0x189445f4348,24,48),(0x10c608a88ca0,25,52),(0x87842df83f2,26,35),(0x3a654c243ce0,26,46),(0xac3e23a8b20,28,46),(0x169cbf1f230,29,32),(0x148128ab2a30,29,44),(0x266603fb380,29,45),(0x6f4852ce518,29,48),(0x8a38e67838,29,52),(0x9216d93728,30,46),(0xa835d98dbfa,31,35),(0x2c794ad230d0,32,46),(0x1228379a4ba8,32,47),(0x6eab32adb28,32,49),(0xdf292941398,33,48),(0x1b0f0a448ca0,34,50),(0x2c21c3ae7fc0,34,52),(0xaf4802ddd5,35,38),(0x1a8e8910007,35,43),(0x1812e9000b9a,35,46),(0x563341bd7fbb,35,47),(0x495c8541291f,35,49),(0x62ae3608290,35,57),(0x143027b46e8,38,46),(0xc35bb708a8,40,46),(0x388197e85c,43,48),(0x401468c1ea0,43,49),(0x517bd3c97ac,44,44),(0x7158932e074,44,45),(0xde8f74d2b6c,45,50),(0x332704045d4,45,54),(0x24cfd84b6168,46,49),(0x343d200500,47,55),(0x1c6519343cf4,47,57),(0x86ae19b2a54,48,48),(0x168fb56f0a94,48,52),(0x452b3210e58,48,57),(0x1d4f599e4718,49,54),(0x56567c7b10,50,57),(0xc329da9b150,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5974 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5974

namespace W113Vega13.C08.N5975
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5975
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5975.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x275fd4929240c17340c450,0x110201010001,[.raw 2 0x35fddfd 12 0x135020130012f012e020908]⟩,⟨2,0xf0bf8c523cd4f3866cda7a,0x120101010001,[.raw 2 0x37dddfd 10 0x1350201380131012e06]⟩,⟨2,0x5cc6420c590f7566d048cc,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x101bd0f197f908d481694aa,0x110201010011,[.raw 2 0x35fddf5 12 0x1350130012f06012e020904]⟩,⟨2,0x399cf36de5462d086815d0,0x1000120110100,[.raw 2 0x1fdf5df 33 0x193928341933193219300f2e012b081f061d021b02180a1046190131012f012e06]⟩,⟨2,0x10f79f2dfbc4f5e60d7df76,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3201963001962e062b01260a1f321e0a193c183c0f03c215012f02]⟩,⟨2,0x37350d7839f2fddb75dc60,0x102101010001,[.raw 2 0x37dddfd 10 0x12d0201380131012e06]⟩,⟨2,0x1f35dacfc4ad4f6298bfca,0x1021010100110,[.raw 2 0x1f777d7 10 0x1380201350131012e06]⟩,⟨2,0x1d795e495f98414c098d78,0x1021010101110,[.raw 2 0x1f77757 10 0x1380131012e06013502]⟩,⟨2,0x280e63352acbbd3bd768f2,0x1012010100110,[.raw 2 0x1df77d7 10 0x138020131012e012d06]⟩,⟨2,0x50f616fadbb508417e81cc,0x1001010120100,[.raw 2 0x1f777df 8 0x134020131022404]⟩,⟨2,0x823c2d48435df3e08eb27e,0x1001010121100,[.raw 2 0x1f7775f 14 0x1340131012e0601350130012f06]⟩,⟨2,0x223ccd0aff341b214df336,0x1001010121110,[.raw 2 0x1f77757 14 0x13401310130012f012e0a013502]⟩,⟨2,0x1d027168a3a99213373dcc,0x1010210100100,[.raw 2 0x1df77df 14 0x1330201310130012f012e012d0a]⟩,⟨2,0x518f63ec5c7452e69da16c,0x1000120101100,[.raw 2 0x1fdf75f 27 0x12e027d347d3102ac2f0c2b0226781e461d141a3218780d04d815]⟩,⟨2,0x1443e018abcc6ecee09001a,0x100101210000,[.raw 2 0x37dddff 20 0x13902012902260a210a1f0a1a4c160a1301a50f]⟩,⟨2,0x35ed998d66ca243f7736dc,0x100101211000,[.raw 2 0x37ddd7f 28 0x1390131012e0603c238122b172a052905263221321a01e616088111]⟩,⟨2,0x3c8f82480090510c33c154,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x12fde4cedb4049db5ebbfe,0x111001210011,[.raw 2 0x357ddf5 19 0x1931012a012978230a20181d0a1a550f012e02]⟩,⟨2,0x1e1cedce4953f312831c30,0x1011010200111,[.raw 2 0x1d77fd5 28 0x3c238122b172a052905263221321a01e61608811101390131012e06]⟩,⟨2,0x9d41c6a309b1ed4a94f3c2,0x100201110000,[.raw 2 0x37fd5ff 23 0x139021431232e052d012b021f061d0c14080e0a0c1913]⟩,⟨2,0x60d54d20d6e22e4883c984,0x111021000011,[.raw 2 0x357dff5 28 0x12f027d3201963001962e062b01260a1f321e0a193c183c0f03c215]⟩,⟨2,0x2dc8b9263c03499b73b000,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x83aac7d60d7e5d97be874e,0x1011210000111,[.raw 2 0x1d77fd5 34 0x3db2e152b012a0a2101c81d0a180a1701d2140a1001d20e048d1501390131012e06]⟩,⟨2,0x187eafb412ada6f2b863c6,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,0x672be91118d5350c44b8,0x1001020110100,[.raw 2 0x1f7f5df 12 0x134020131012f012e022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5975.length) := [(0x156e56f0b40a392f0eddb44,13,14),(0x15935043cd793d1ee164db4,13,17),(0x169d8f6c432d224cbc01da,13,43),(0x69fca4b98c78130c2fc4f0,14,14),(0x6b32b729c2411025cddae0,14,16),(0x494c3b17e1c31e27cc5948,14,22),(0x70a66612dd2f8d3e81aea,14,40),(0x1af1907d0a932180dc86f02,14,49),(0xa43e03efcce328c2a5c55a,14,54),(0x2f65e6aceb57418a375cd0,14,55),(0x12f127b60b5154fa0c6cca,15,43),(0x3680a2a29c72afb2924380,15,46),(0x29e8639691255485d142ea,15,48),(0x67c0c5f898bf7f9bdcddd6,15,57),(0x5f7804298dc403f4786a8c,16,16),(0x17a2737dbc633e7c32503c,16,43),(0xdf1becf55d037d0211910e,16,48),(0x74329be38505c725931780,16,54),(0x14c63303182736419410110,16,55),(0x294788361ab9f0d730d510,17,17),(0x245a656ce0ee1b46b853040,17,48),(0x10904508bee28d187e2d3f8,17,50),(0x19a3db5e4e66155c356714a,17,57),(0x1af545fe26a55a78f46a9e,18,43),(0xa7af6c1238fe35111c9ee2,18,48),(0xb9da200bc1284e30b62a92,18,49),(0x982e45f3725728718d5c3a,18,52),(0x9cc8b752a9ec8fe6b52544,19,48),(0x17a4e9234348e863745da24,20,20),(0x1da93999a9c469df06ded0,22,43),(0x7a3b851e9c37e528b327ee,22,50),(0xd0e8c894cca1a5effe8a60,22,51),(0x3519e1f5f9efa975d1548ac,22,56),(0x7a6372724c9e028d0ade2a,23,52),(0x13b1148cddaf0620ca01c14,23,56),(0x55e6df64582ae827c80f56,24,48),(0xcca75758654c1afb2d04d8,24,52),(0x1357a606e02b53deac2c14,25,43),(0x348f0d7703bb32ba2ebd52,25,52),(0x1bf46db68be3b37ab11e298,26,46),(0x1c2f960291c718b4c896ac8,26,50),(0xc87866f55a6f166e06fc34,27,35),(0x14c63303182736419410110,27,50),(0x8b9b881c7758f372cdabd4,27,57),(0xe207d8a11935e4aeba4974,29,44),(0x1505f13c4511a002f456faa,29,48),(0x152999e90babae740f4e3d6,29,50),(0x2dda378719e9e14278a1796,29,57),(0x8d3ab77369bd261be2d7e4,31,32),(0x1c37b3b4489a68a53227680,31,35),(0x13c8666bd4b3f9871fd2d12,31,48),(0x2d94bd6ea5f879ca186e94,32,33),(0x384fad7ae33d4c45a1ddb4,32,53),(0x83b188e409caa624f27ec0,33,33),(0x2df5adab30503a680fcb9e,38,45),(0x15e0b4d86e8299ee5c269db,38,46),(0x6f9d85f5db9e50fe85988,38,50),(0x7bdd874d1602975929aba8,38,57),(0x2c298cbdab1a34e6ac926,40,43),(0x825cadb0ee8dce30653408,40,49),(0x147a75bf151fd6dc55f676,41,46),(0xd3149be5296f138b70ed,43,43),(0x287b2d01dfed40c78816b4,43,46),(0x5ff09cf7d190c4630e582f,43,48),(0x2a9b4fb9bf9589fdb3f58c,43,51),(0x1238d8774e97a7632a5f293,49,50)]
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
theorem conclusion : AffineWireTree.Solves t5975 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5975

namespace W113Vega13.C08.N5979
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5979
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5979.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xb9ffe606a81a93445eb0,0x1001010100112,[.raw 2 0x1f777d7 20 0x1390130012f012e012d02230c01350131012e06]⟩,⟨2,0x8ffe5628c9f99cb0a320,0x1001010101112,[.raw 2 0x1f77757 18 0x13901310130012f022e012d02230e013502]⟩,⟨2,0x375742fb4c0f442a6ab8,0x1000100111102,[.raw 2 0x1fdf55f 18 0x139013501310130022e012d02230e012f02]⟩,⟨2,0x1d9f443d1be1c3020dec,0x1001010100102,[.raw 2 0x1f777df 14 0x139012e012d0223080131022404]⟩,⟨2,0x11fefc7f560b0871a8a5e,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3201963001962e062b01260a1f321e0a193c183c0f03c215012f02]⟩,⟨2,0x1780dc07105c5d4c79c2,0x100101111002,[.raw 2 0x37dd57f 14 0x131012e012d022402230a013902]⟩,⟨2,0x37154205d07e3e1395a4,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x3e363b2739cbbc126946,0x1001010120100,[.raw 2 0x1f777df 8 0x134020131022404]⟩,⟨2,0xacd2e5e06e78b280f2c,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x573ee42a46efa367dde6,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0x1c8684523a07c608a53a,0x110201010001,[.raw 2 0x35fddfd 12 0x135020130012f012e020908]⟩,⟨2,0x5e8696ce93471ab78ec0,0x110201010011,[.raw 2 0x35fddf5 12 0x1350130012f06012e020904]⟩,⟨2,0x3a7ebfcf9b1f05334610,0x110201011001,[.raw 2 0x35fdd7d 16 0x1350131012e060137012f012e020208]⟩,⟨2,0x1c1e4b32bece400cf406,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x35137c1487f356cd7f94,0x111021000011,[.raw 2 0x357dff5 28 0x12f027d3201963001962e062b01260a1f321e0a193c183c0f03c215]⟩,⟨2,0x305ef3d0b9975c38882a,0x111001210011,[.raw 2 0x357ddf5 19 0x1931012a012978230a20181d0a1a550f012e02]⟩,⟨2,0x159d68c09d768808d414,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x15c637d7f83b7900d5b4,0x110211001101,[.raw 2 0x35f5f5d 32 0x1e361e321e311e2f732e372d012b012801262220361f1616160e01a51b013702]⟩,⟨2,0x2a105d18796582faf1b6,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,0xca17d0b05430f6da654,0x1001010121010,[.raw 2 0x1f77777 23 0x13802053514330f2d012b08210820021b0211080e2d13]⟩,⟨2,0x9b03246ac73db1a10b6,0x1010210000111,[.raw 2 0x1df7fd5 8 0x139022404012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5979.length) := [(0x5a72b518008fe8cd015a,12,43),(0x705acffe986798329844,13,17),(0x131990cde9c240e8b664,13,43),(0x362d50166f181a79eae04,13,49),(0x14225eee155bb80cfb500,14,14),(0x96f3c790acf20dbbb004,14,16),(0x205cf8b2860ce31df08,14,21),(0x4347e2cb54fb4fde703c,14,25),(0x9ecc39cdb4b9c0a31640,14,32),(0x5f1cd85dd2422970c72,14,43),(0x6d8cf060140b62a0d562,15,48),(0x4372402cf326243417f4,16,16),(0x863821985bb5f45b715a,16,48),(0x26fe6cf87ad8c7aade94,17,18),(0xaa19144e7bd8a385958,17,19),(0x618207302cb3bc64e918,17,25),(0x155e78be61bd85d3554c4,17,48),(0xc5a97d69401908057fdc,17,56),(0x2258770836847ea90f78,18,32),(0x43c564c771852dcd8fc,18,43),(0x55833bbd38a67efbe44a,18,56),(0xd5f02b08d9ba43b8a2c8,20,55),(0x80893d2ce9a3e074fde2,21,57),(0x35f7e714ae0dff3619bc,22,30),(0x184472c8e01e40e30d38,24,25),(0x901a7c514b5a1f292d4e,24,55),(0x1505420f37812267cc30,25,49),(0x29b43109ff1c34647cac,25,50),(0x9a8f20aa7e8356f7f6a0,25,52),(0x733bd4cb861d768748da,25,57),(0x58fcf29df4bd84bdd3efc,26,35),(0x421a0fc433f2b4750a76e,26,46),(0x906b4d01439ab96942e,26,48),(0x1c1f1030921d999a7b1a6,27,46),(0x163dff8ad17237fcf519e,27,55),(0x1451489dc301eb8621fc,28,45),(0x938c0297254c28142136,28,46),(0x6c871605bb7ab06560f8,28,50),(0x1b2d0814c393fc310f70,28,54),(0xbeed7a05f865f1107760,29,32),(0xdbb53794fb721bfe1910,29,45),(0xc44351b47d9f8b5c734c,29,50),(0xa69d729ac7aff098f350,29,55),(0xdf1ee5a671f164da8fc0,30,57),(0x2c32d79139bd9c2ee80,32,42),(0xd4e0ceb6522a890eece6,32,45),(0x1c636d3851a0bc88450f4,33,46),(0x74a91503e3c90011b654,33,48),(0x9d0dd057738d13645438,35,38),(0x1ace271e82651eb8d92a,35,40),(0xbce9fdbe4f624bc330ec,35,42),(0x12d1b0dcf1cdec9c031f5,38,46),(0x37957e010e582271893,38,50),(0x23033575d5935e4bb7e1,38,55),(0x4b0772382cdbe1f067ac,40,49),(0x1fd0d6299b59e46eb4ef,40,54),(0x27da774762c966e5cab,40,56),(0x150b245f1975c8cb03e0,41,45),(0x32d39f9af45c9149c99c,41,46),(0x225cb51397a5300e3a0d,41,50),(0x357dd5a3f7f042f7e61,42,46),(0x59bc80aa82c7afe9de24,43,46),(0x2e886df13822d49faa2f,43,48),(0x720b4cb2a28b1414acd,43,50),(0x18af8b7755f5f097ab15,43,54),(0xbc735b5b9a3a80e2ebe,43,55),(0xb4f5032739b6ec14931,43,56),(0x1a3875f9f6c92fc9b47,43,57),(0x166183fd6d1bc507f7a1e,44,44),(0x64fad649b4b1f9224365,44,45),(0x1e372448f12582b55f1d9,48,48)]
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
theorem conclusion : AffineWireTree.Solves t5979 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5979

namespace W113Vega13.C08.N5980
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5980.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x6df67117c4426ee13f301be,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x19d5fe83d7882fe31f857966,0x110201010001,[.raw 2 0x35fddfd 12 0x135020130012f012e020908]⟩,⟨2,0xc3157138598f2c127c9c970,0x100101211000,[.raw 2 0x37ddd7f 19 0x139021934012b012a0a1d14160a150a104b0f]⟩,⟨2,0x5846de350d0ea91feea8770,0x110101020001,[.raw 2 0x35ddffd 8 0x135020138020204]⟩,⟨2,0x1caa72ef1473b9662ecc7532,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3201963001962e062b01260a1f321e0a193c183c0f03c215012f02]⟩,⟨2,0x92a301247f1840bd7361760,0x101201010011,[.raw 2 0x377ddf5 14 0x130012f012d0601330131012e06]⟩,⟨2,0x2a9f315e6164a39e026c012,0x110101020011,[.raw 2 0x35ddff5 14 0x1350130012f0601340131012e06]⟩,⟨2,0xc07be47ecc1ba3caa08b9fc,0x1001010120100,[.raw 2 0x1f777df 8 0x134020131022404]⟩,⟨2,0x164114341872be71b853a8,0x1011010200111,[.raw 2 0x1d77fd5 19 0x1934012b012a0a1d14160a150a104b0f013902]⟩,⟨2,0x50aa742213201c73a170f3a,0x1011010020111,[.raw 2 0x1d77fd5 27 0xf3614340f320f310f30012b0f2702210a140e0e020d2817013902]⟩,⟨2,0xa6a8d46abdf8e8b8a8f778,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x59db16e1e58b8595cebc1a,0x111001210011,[.raw 2 0x357ddf5 19 0x1931012a012978230a20181d0a1a550f012e02]⟩,⟨2,0x782dca6e06057946269fc20,0x1011210000111,[.raw 2 0x1d77fd5 30 0x3db2e152b012a0a2101c81d0a180a1701d2140a1001d20e048d15013902]⟩,⟨2,0x981f5c6a9916ccb0165b1be,0x100201111000,[.raw 2 0x37fd57f 30 0x1390203db2e152b012a0a2101c81d0a180a1701d2140a1001d20e048d15]⟩,⟨2,0x348aed3d09ec1ef3af133ac,0x1001020110100,[.raw 2 0x1f7f5df 12 0x134020131012f012e022408]⟩,⟨2,0x228e736c28d519ceca2a756,0x1001010121010,[.raw 2 0x1f77777 23 0x13802053514330f2d012b08210820021b0211080e2d13]⟩,⟨2,0x169d920e35670a31ddf276,0x1001020111010,[.raw 2 0x1f7f577 25 0x1380219361932192f322e012b012a14200a1f0a1b0a0e4b15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5980.length) := [(0x32b157bde0018200bea7942,3,41),(0x1730f6350871b3c488f1c3c,3,42),(0x11bc14f801136db9814d1448,12,43),(0xac1c01a6b65af7df5f61608,13,14),(0xd32d29bcca21a5bb01978a8,13,17),(0xf3275c07614ef496b57adb8,14,14),(0x69da11a9b30a32255f83eb4,14,16),(0x74e4ea606ca71baa382d594,14,18),(0xb87db7f9d95d189d4619b48,14,22),(0x3d389d79667aca06b7dea58,14,25),(0x9ea66046885b07b50b49ac4,14,26),(0x14b3ecdce84fc88d2a75ef0,14,40),(0x6d74246996bd2bf5c880068,15,46),(0xcd4a26b4d1520e82724800c,15,48),(0x1b51fff811f3e72ccee33d0,16,16),(0x5d97755e4580c8012bfe0,16,33),(0x1a191e80d95c5574774e18,16,43),(0x226cacbf178cc5977f0c2d96,16,48),(0x2565fbdcf81522e72295edc,17,17),(0xe2957afc064e05f50c530e8,17,33),(0x1abf9d6344342e6ec2acf078,17,48),(0x108dda1ff499123a8d4768be,17,50),(0xeae47348686ac3aa1db88c8,17,56),(0x1cd17eaa360bac539770d506,17,57),(0x15abb6c921b97d40b9f3dfc,18,43),(0x75e25d3ef41f29a89c06eca,18,49),(0x506c2bfb813234f1ef78070,19,48),(0xafdf03e98c73fef739c967e,20,39),(0x3c50d3db597f3b0a738019c,21,29),(0x71f03649dd98a4dff98fecc,21,39),(0x771b10c5c20b08c8775eaa,21,43),(0x96ed6bb56bf87ec8dae69f2,21,51),(0x81e34bba37cc4abf1bb600,22,31),(0x55b9e53d22d6f50ccad26c,22,43),(0x186604adfc41b8706c419c32,22,51),(0xe25e9921111800e35e9936,23,52),(0x444cffec2ce1c1f00538188,23,54),(0x22d64d28404c5adeab92f3ee,23,55),(0x225ec213c2f830da449602b0,24,55),(0xd0ed98b4e0b75907ebca90e,24,56),(0x4b943d35875b3f3b6afc318,25,29),(0x1371e941ac8d13ea30fb839a,25,52),(0xaf6e15ca77b525d230fad4a,26,50),(0x1ff79d86131156963b65e97e,26,56),(0xc8a711459244122cefdbab2,27,46),(0x78215c76e7b83d22462772e,27,50),(0x106e06d1d9c620725b52e18c,29,32),(0x19040d9a20efe0465cce5696,29,55),(0x221b0acaf7932439d2489e78,30,46),(0x8d5597f337a1ee1f9710c42,30,54),(0x1e91eb6ed388314f3bb97504,31,35),(0x1a8e78f089768a497e0baae,31,54),(0x2d05195d7ce5e3d8b6c37fc,32,32),(0x1e93e96379ae72d8cbea7f2,32,42),(0x10c6872156c1d9529663aa6,32,43),(0x1000033cbe5a40e7c490bafa,32,51),(0x542e40cf655d3b0d059c570,32,54),(0xb932fbe8935f2c0042ab04,33,43),(0xd5bb5c58fd109cbb581019e,33,57),(0x7cb8bf5527fee72b45b26ec,35,40),(0x71e65af64e8e40c9977422,35,41),(0x17449431983be121dec4a5a,35,42),(0x2eb8c8f597e2fc85ab05552,38,45),(0x174702106906cd5496fc78d8,38,46),(0x22f86f1a29f563bf530d234,38,50),(0x372db000e80b4470195b48d,38,57),(0x1c05b63dd3201fc5de2995,40,43),(0x8ee578060d26ceb6dcfd6e1,40,49),(0x32cd0e04c3abd989db63da6,40,54),(0x1c8d16d7e9c8ca32673c754,41,46),(0x46b5a01a34b5dcf9ce97bd,42,46),(0x437f48783fbf439dda03b7c,42,50),(0x4ebb017ca53b2f7069056a,43,43),(0xb3a237d3d2dabe4c48bf11e,43,46),(0x237c89c2256eb7cfd85dd92,43,57)]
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
theorem conclusion : AffineWireTree.Solves t5980 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5980

namespace W113Vega13.C08.N5981
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5981
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5981.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x152158894d26f09708bc,0x1002100110100,[.raw 2 0x1fdf5df 18 0x138013701340131012e0a0131012f012e06]⟩,⟨2,0x459c271238cfa89aac8a,0x1002100111100,[.raw 2 0x1fdf55f 14 0x138013701340231022e0a012f02]⟩,⟨2,0x58e3700f2773fbb2c4c0,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3201963001962e062b01260a1f321e0a193c183c0f03c215012f02]⟩,⟨2,0x5482ab3dbccd4a56fce8,0x1001010110002,[.raw 2 0x1f775ff 16 0x132022204013801310130012f012e0a]⟩,⟨2,0x520b0e0048fd76f61f5a,0x1001010120110,[.raw 2 0x1f777d7 14 0x1340130012f0601350131012e06]⟩,⟨2,0x388b80306d5ab304daf6,0x112011000011,[.raw 2 0x35f5ff5 14 0x12f020138013701340231022e0a]⟩,⟨2,0x114fd02c8aa07a49acfc,0x111021000011,[.raw 2 0x357dff5 28 0x12f027d3201963001962e062b01260a1f321e0a193c183c0f03c215]⟩,⟨2,0x1224c6105e9fb6640172,0x1020110100100,[.raw 2 0x1fd77df 6 0x13302013102]⟩,⟨2,0xdd91de1fb09d5c949f2,0x1001200110100,[.raw 2 0x1f7f5df 20 0x138013701340131012e0a0131012f012e022408]⟩,⟨2,0x2a5424a48186a883b8ca,0x1001001110002,[.raw 2 0x1f7d5ff 26 0x138013701320131012e02230c013601310130022f022e02020c]⟩,⟨2,0x3c3c435d977cf2a88ce,0x1001210100100,[.raw 2 0x1f777df 19 0x13801370134012f022e0209020d0131022404]⟩,⟨2,0x4249839464427a1b3c06,0x110201010001,[.raw 2 0x35fddfd 12 0x135020130012f012e020908]⟩,⟨2,0x28139c95dff2dddde6a4,0x110201011001,[.raw 2 0x35fdd7d 16 0x1350131012e060137012f012e020208]⟩,⟨2,0x25d4abe94a5b90143ee,0x112011000101,[.raw 2 0x35f5fdd 18 0x13801340131012f012e0a01370131012e06]⟩,⟨2,0xc3fc2774cb4964afeaa,0x110211001011,[.raw 2 0x35f5f75 20 0x131012f012e0224080138013701340131012e0a]⟩,⟨2,0xf23faf00bcabce0d282,0x110011200011,[.raw 2 0x35f5ff5 18 0x12f02240223060138013701340231022e0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5981.length) := [(0xacbcea44c32c6e3b9470,3,38),(0x7b4da0ba5b795a0100c6,3,43),(0x4be5a7e5cfaed4ed14a0,12,16),(0x22574a68003021738dd6,12,43),(0x1e34fdb8d0534fe90650,13,14),(0x5ef017549bc21188541c,13,49),(0x65d64834abee2930ff60,14,14),(0x3586f3543ebfbd908824,14,16),(0x6bacb99215011a49bf4,14,18),(0x2553abfed5b23ac12700,14,32),(0x4ed3d9dbdead66eefc08,14,35),(0xeb6aee7dbacbe1ba5448,15,35),(0x28087a07a5b4091a04d6,15,46),(0x14d8c6c3623142455fc2,16,48),(0x5b11a0b2a3fbe61f0428,17,48),(0xf6cea416eb1b23b8440,18,32),(0x9c9e253192ea54c85c,18,43),(0x8537e69d3f6ee959fdca,18,48),(0x1878b5cfbef49d3f4e6,18,49),(0x30f16b9f7de93a7e9cc,19,35),(0x524de235d96a57a02514,20,30),(0x11a6c51fdcc3b01a9c966,20,46),(0xf4b71a1d758e24790fc,21,56),(0x3fea62081156791cafc,22,30),(0x1201ac01b47680a99a18,22,32),(0x88a3278012b717c29ca,22,48),(0x67e65fe497a21cb7808e,23,55),(0x12614c923dba0e4793e28,24,55),(0xfcb4ff902e1c53c84486,25,52),(0x928081f9e2bff611fe7c,26,35),(0x1a211ebdf0f5805fa7b74,27,46),(0x1fe9f709bf78fc65f42,27,50),(0xbbc816a157e039dee13c,27,55),(0xc56113e6b10f6866aeb4,28,50),(0x108acf5464e178dca14,28,55),(0x14b727495c2bfec12e3e,28,56),(0x489bb2a75238b68acfc4,29,29),(0x6e148963c3c807cfa14,29,44),(0xb793fc592faf57280b4,29,45),(0x41ee5cb62c88ea1ec48,30,46),(0x1587fe0f68e2520644c2,30,52),(0x27cb19b6d0bef156c748,30,54),(0x741afd6500c71b02c73e,30,55),(0x269357b83b8e3d093780,31,56),(0xed7eaada680444579fc0,32,45),(0xd2cc8538f75678768f30,32,56),(0x3a08e52253dc282d2cb8,33,46),(0x12b62962e2095bdc1ad6,33,56),(0x3a0dc7f7f78a3138892c,35,38),(0x33368a345cae3a53bccc,35,40),(0x3aea9840522fc9448eb6,35,41),(0x2ab6a628b9ca7a87d704,35,42),(0x8cb38cb4aedf71b096a,35,43),(0x5ea8338460ce26964dfc,38,46),(0xa22737cc84b038f918d,38,47),(0x41c2a4286a889685282f,38,55),(0x27b004a17698b26be904,38,56),(0x1cd41f1f76f5413cbc44,40,49),(0x4407c2c6c9c77c38907,40,50),(0x12656c62d8d4df7d6148,40,54),(0x5d2e15025cee93ec23c,40,56),(0x3bf4886221e103cdd09,41,49),(0xd804c9f746aebae218a,41,54),(0xfc631ba404f65cbeb19,42,50),(0x6605982227ac776b3f5,42,56),(0x4c55511ce859ea2e4d41,43,46),(0x51100faf313f2f6f93b,43,48),(0x58014888d62fa0ed945,43,50),(0x97aca4e08a945645399,43,54),(0x207290ac41790f1a71b7,43,55),(0x2570ff3f4af5678633cb,43,56),(0x20d36d42425e394832bf2,48,48)]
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
theorem conclusion : AffineWireTree.Solves t5981 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5981

namespace W113Vega13.C08.N5983
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5983
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5983.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5385b5e446a,0x200100111100,[.raw 2 0x3fdf55f 8 0x13802012f020c04]⟩,⟨2,0x6f2ec965f6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x138020c04012f02]⟩,⟨2,0x1e1745003ec,0x100100121100,[.raw 2 0x37df75f 12 0x1380201320130012f020a08]⟩,⟨2,0x3efb4496360,0x1010210101100,[.raw 2 0x1df775f 12 0x12e020a040130012f012d06]⟩,⟨2,0xd14e6fd86c,0x1001010120100,[.raw 2 0x1f777df 8 0x134020131022404]⟩,⟨2,0x106f1b17890,0x1001010120110,[.raw 2 0x1f777d7 14 0x1340130012f0601350131012e06]⟩,⟨2,0x162dac21818,0x1001010121100,[.raw 2 0x1f7775f 14 0x1340131012e0601350130012f06]⟩,⟨2,0xc21b0d6c7c,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x183957400fe,0x110201010001,[.raw 2 0x35fddfd 12 0x135020130012f012e020908]⟩,⟨2,0x230469cb56a,0x110201010011,[.raw 2 0x35fddf5 12 0x1350130012f06012e020904]⟩,⟨2,0x20b8da3dc0,0x1011011020011,[.raw 2 0x1d75ff5 12 0x1320130012f020a08013802]⟩,⟨2,0xb77698ddd8,0x111021010011,[.raw 2 0x357ddf5 27 0x7d347d3102ac2f0c2b0226781e461d141a3218780d04d815012e02]⟩,⟨2,0x20096d36c4,0x110101021001,[.raw 2 0x35ddf7d 14 0x1350131012e0601340130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5983.length) := [(0xaf62cca448c,1,50),(0x615a27038d0,3,31),(0x101c7dfcf748,3,32),(0x100643bf44,3,40),(0x1752fe56f8,3,43),(0x15636e038018,6,29),(0x2643b4728d0,6,45),(0xffa76799ac,11,54),(0x5012d92be1ac,12,50),(0x9afe8b0605c,12,52),(0x64af33be18,12,54),(0x293843c10a80,12,56),(0x163ebac370e4,13,49),(0x2afad95d30,13,54),(0x3ba2868c8b0,14,14),(0x18f75a11659c,14,46),(0x7f258c7d15a,14,48),(0x3c0e4b6bdec,14,54),(0xa5bcd44081c,14,55),(0x86bba35050,16,16),(0x7e073f5ef0,17,35),(0x2c28fe8a0f4,17,46),(0x189521976c0,17,48),(0x38398276586,18,48),(0x83a0ff4f528,18,49),(0x11728cc7bb8,18,55),(0x200afbdbbac,19,48),(0x6d31c4a8bfc,20,44),(0x23de879750c,20,47),(0x4b0f0ea4e08,20,50),(0x28a190241d0,22,44),(0x6dc7f99638c,24,35),(0xfd45bcd2604,25,35),(0xd3291717c64,25,46),(0xa10d9921eb0,26,35),(0x535f91e8668,27,35),(0x64fa2646520,28,46),(0x4bba0a0b6e8,29,29),(0x7be15297918,29,33),(0x902867eefdc,29,45),(0xa4b205a35f0,29,55),(0xf24a215decc,30,46),(0xbdeecef7d0c,31,49),(0x1a56e488d998,32,35),(0x8ab4be92f4c,32,45),(0x74c6b554c22,32,47),(0x10a06c53c88,32,49),(0xf082cf399c,32,56),(0x2fca75a9a3d4,33,35),(0x6121727f644,33,45),(0x1d6626c8b7d0,33,46),(0xf58c369476,33,48),(0x1acf1313860,35,43),(0x570f0631e66c,35,45),(0xf5611abaace,35,50),(0x41a4e99e5dc,35,52),(0x3fb622fccf8,38,46),(0xa4f540124a,39,44),(0x84b145ee8c,40,46),(0x4772b77312,42,46),(0x1f3648f184,43,44),(0x413d69bdb02,43,46),(0x25fbdae1f9,43,48),(0x149686f37e2,44,49),(0xa2da4714252,44,50),(0x16df3990e596,44,52),(0x19a7012818a8,45,45),(0xbec4e1803cb,45,48),(0x14d3f9c3906a,47,50),(0x21caa2c12ad0,47,52),(0x6bdd327b554,49,50),(0x1893eb30d0e4,49,53),(0x9e1da3aab4,49,55),(0xdefd453b6c4,50,50),(0x45bfb4ece00,50,52),(0x1bdde328beaa,50,54),(0x9658ba53a6c,54,54),(0xbe9abf4ab0,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5983 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5983

namespace W113Vega13.C08.N5984
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5984
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5984.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x30d24a487a1a7b4264a,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3201963001962e062b01260a1f321e0a193c183c0f03c215012f02]⟩,⟨2,0x78b9938953d073e94a,0x100100111102,[.raw 2 0x37df55f 12 0x1370130012d022208013802]⟩,⟨2,0x1306acef17e9d1fdbe,0x111021000011,[.raw 2 0x357dff5 28 0x12f027d3201963001962e062b01260a1f321e0a193c183c0f03c215]⟩,⟨2,0xe7d38077f6f6703388,0x110201010001,[.raw 2 0x35fddfd 12 0x135020130012f012e020908]⟩,⟨2,0x2acd79a6800612aadc,0x111021010011,[.raw 2 0x357ddf5 27 0x7d347d3102ac2f0c2b0226781e461d141a3218780d04d815012e02]⟩,⟨2,0x5e6b3c4ad5c6b31844,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x5a879c04b100a8792c,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x18a034e08b14726c6c4,0x1010010200111,[.raw 2 0x1df7fd5 34 0x1c83801c83601c83001c82e092b042a01c82704d8230a150a10780e03a917012c02]⟩,⟨2,0x1c97bb94ebbd69c4f6,0x110101020001,[.raw 2 0x35ddffd 14 0x13502013401310130012f012e0a]⟩,⟨2,0xd259744b2db796093e,0x1001010120100,[.raw 2 0x1f777df 8 0x134020131022404]⟩,⟨2,0x22bb37f8a69c90b8a0,0x110101021001,[.raw 2 0x35ddf7d 14 0x1350131012e0601340130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5984.length) := [(0x43ac52e29f014d6938,3,43),(0xb49ad9a2a77e3469796,11,50),(0x458620b8db6805981a,12,43),(0xc7c45873338772d11c,13,35),(0x3f50388ebb403edc902,13,46),(0x681276afd73d2aa58b8,13,49),(0x10faf845e844987d3ca,13,50),(0x16b3c51fa312a3b5e70,13,54),(0x15a1549618b77d27cc4,14,14),(0xd63e3c1b0034e98b6d4,14,35),(0x114e1b35b7ba5c21448,14,56),(0x38d7083e817ea49937c,15,35),(0x3c7f008e1add5687990,15,48),(0x77d87b7d0d200bd76,15,49),(0x14b2732ba33f1986702,15,54),(0x180b7f561bfe95fcfa,16,49),(0x86c13e8fd391aa32ac,17,35),(0xa9db6d63745d058ec,17,43),(0x27428e0fc29a16a47de,17,44),(0x1e6eff29246457b9ab0,17,46),(0x125325fe8720a6d7690,17,48),(0x15444a90808f32a52,17,49),(0x1da5bcb6573f2e461a4,17,54),(0xc89ff4577200aad15c,18,35),(0x1397e3f89ac032b3d2a,18,49),(0x28ec3328626751d92c,18,54),(0x1c7a3b813a1b4e2d928,18,55),(0x2a1834cab6d4be4005c,19,48),(0x562de4a153ffdcda9a,19,50),(0x2f0b5f92f19a8ec16a,20,39),(0x417d959c0fb88ac4c8,22,32),(0x1b1f89b0ac4b4736c3c,22,47),(0x534dea549cbe8c2a4a,22,55),(0x83ad2023280e8077da,22,56),(0x168a9a78b1beaf40848,23,48),(0x156cfb97892fad0386,24,54),(0x12e169d38ff9b0bd6ee,25,48),(0x14c9abe202234aaa92a,25,52),(0x583e8f7b1116cf55738,26,46),(0x2e4d6a6c79a4476e41c,26,48),(0x1bb4c85f82993a50e44,26,54),(0x1eee092c36575081590,27,46),(0x16ece6042f45d651192,27,54),(0x286c13665b1b0e572,27,56),(0x2cf38ef0b43c99f1de4,29,32),(0x4b40dc259db81da8ea2,29,46),(0x404e43cde5b2bcb460,29,56),(0x6143ad0e05cdca833d0,30,35),(0x3996c2b461a06d74a84,30,46),(0x3e4d84cf7647cd7bbe,30,48),(0x2c164c50ca34dd1f638,31,35),(0x172023efd85fe0dce70,31,54),(0x9475141365c882ea0,32,32),(0x143e36143d7b04e6f4c,32,39),(0x16e884e73de030914e2,32,45),(0x3d3197e4ccb58eb2e16,32,46),(0x1cfeda5b1cdf97a0764,32,49),(0x11a3c0714d5736fa6d8,33,46),(0x1af83a48742bab72aa2,33,48),(0x6a2d56a9c74be3fada,33,55),(0x9af7fc305d7c6ad308,35,40),(0x17363dfa8972aa33918,35,43),(0x12f8f72add7e1531c06,38,46),(0x2e0f193f5a11ce6d01,38,48),(0x37fcbdc453e3e3123d7,39,39),(0x145fcb4827ab6ed4c6,42,55),(0x7d836aa2b53b124a81,43,44),(0xfc4b0dcd7c263f4858,43,46),(0x90f32c75aee7df1190,43,48),(0x11149a8e4317b8ea4e1,43,54),(0x159b2915b1546a0d94e,43,56),(0x573353326076b5d83a0,44,44),(0x1ff1d1d11b871ccb90d,44,49),(0x7ef8761333de444bec2,44,50),(0x8afb4cc05da1b266dd8,44,52),(0x28253ae7f62d91b2591,44,54),(0xc62ed21a78cb5fb448,45,54),(0x29ff612abd7152a8913,50,52),(0x16538bc0eba9a7d379b,52,56),(0x126249c62e41db4a112,55,55),(0x268f4ce43ba15a64a46,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5984 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5984

namespace W113Vega13.C08.N5987
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5987
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5987.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x10c787d1ed593928102,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3201963001962e062b01260a1f321e0a193c183c0f03c215012f02]⟩,⟨2,0xd447ba76cf313a536a,0x111021000011,[.raw 2 0x357dff5 28 0x12f027d3201963001962e062b01260a1f321e0a193c183c0f03c215]⟩,⟨2,0x1912d8de90ab6e2872,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x99813dba0203883e6c,0x111201010001,[.raw 2 0x357ddfd 14 0x1330131012d060130012f012e06]⟩,⟨2,0xb9ce663a64c5bb244,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13502012f022404]⟩,⟨2,0x535d7e9c46ddf955d4,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x49d73af22b97ef276e,0x1001010110002,[.raw 2 0x1f775ff 10 0x1320222040134020204]⟩,⟨2,0x3afb909b1a5b8727d8,0x1010010101112,[.raw 2 0x1df7757 28 0x41361e345f2e052b46230a200a1916160e153210180e019b17012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5987.length) := [(0x35377e5d5dfdae3528,11,43),(0x2c3e1b3bfe1315720f0,11,52),(0x122a0bfa1c4bb90405c,12,13),(0xc597635042bef1ae2a,12,43),(0x2afe2de31407f83fefa,12,50),(0x85510fdc52b3e9e3a0,13,52),(0xab56493e4915c96b38,14,14),(0x4d96c0b6223f07d070,14,17),(0x8b9dc13964a9ee1970,14,22),(0x1fe8b5be8ef1669ac0,14,34),(0x261e910a9a6b1828dea,14,52),(0x1d6206f524d94bb972,15,48),(0x70dc89a12250c6f42c,15,52),(0x44bc7087efb867f36c,16,32),(0x5fe544077a74537f2ec,16,35),(0x30489589bd2e18c775e,16,48),(0x1d528c51435cafe3bec,16,52),(0x5165b595341c06884c,17,17),(0x79c3f52e9a2876c90,17,32),(0x389c5cf729b6ed0aa18,17,35),(0x88199cdb06ac0e2e6,17,43),(0x95402fb06f88629a14,17,45),(0xd5553318600fce5866,17,48),(0x288bc09ad6b1bd0ba04,17,50),(0x898eaec74318574448,17,52),(0xf9b8fd9b2ebed109a,17,54),(0x1fd196b154fd359cac,19,35),(0x5340227d8a8b8436ec,20,32),(0x95c9d09387f0ec25c,20,35),(0xc952b7dd9973e04d54,20,45),(0x30e35999b3dcd3ba458,20,46),(0x18c0618f7b3dc159710,21,54),(0x1e812fb536906f6b34,22,32),(0x1160186a72eee259a28,22,45),(0x85c375059d1db63252,22,48),(0x181d0a9124c7785fc46,24,46),(0x2f2b498d215a0985fd8,24,48),(0xfb099d61f4a3a4646e,24,54),(0x4e5286820c2ece6088,25,54),(0x2171fc6af84d2bd9fc4,26,35),(0x4867a721598d81f222,26,48),(0x10a9be6c05172d84b74,26,54),(0x1f7c94e29a107df7fe0,27,35),(0x1c7e20024ab0ce36c14,27,45),(0x117ba883683ba320f4e,27,46),(0x7c99b6bb14016035f4,28,35),(0x6bebea43c785c80834,29,32),(0x19e10d0386508f856e4,29,45),(0x2251d8c565ccd9bf428,29,46),(0x36d6e7e909f167f06b8,29,48),(0x21fdacbc56938730bc,30,35),(0x8298e958aabbd8da42,31,51),(0x6c4f29565df93a0060,31,52),(0xbff113db2c4ad24d0,32,32),(0x2993dcd68fbd515118,32,33),(0x23a4bb1f585985b488c,32,34),(0x49034b46739fe714b8,32,48),(0x2218099ccd1f133d95c,32,52),(0x1368b4eb34a8b4b0cd6,33,46),(0x5ef53d7a6cabc41fc,33,48),(0x4f568a800e47c140de,33,51),(0x5d36348317e89974b0,34,43),(0xd24703a447fe78379c6,34,50),(0x16b197ea83c9582126,35,38),(0x1a198ef901594f45d2,35,40),(0x56d35bec299f7285ae,35,42),(0x19c43dbd4cefe28dcdc,35,49),(0x22d3be6fc78c55b78,38,43),(0x409f9661bec3417dcd,38,46),(0x13fed74da2a1d019f4,42,45),(0x26810fdbb9324fc68,43,43),(0x143215ae42b1d5fc20,43,44),(0x42d4babb0de6334457,43,46),(0xdec40e3a3d11cbadb,43,48),(0x281ccbb3d41b9f1af1,43,52),(0x178d87b1f0c9f275982,45,45),(0x5e3c6ea2d965f250de7,45,54),(0x106da97a7eb11499a8,46,49),(0x2e4c37da2f18b8e1d2,48,49),(0x24497ce4e3c0a44b222,49,50),(0x3b3a00fdc39c149ac6c,49,52),(0x18a9d9ab8fea736e269,51,53),(0x22186d7a67989643149,52,53),(0x1f05a8e71dfd887d1e7,54,54)]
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
theorem conclusion : AffineWireTree.Solves t5987 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5987

namespace W113Vega13.C08.N5989
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5989
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5989.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xc7d359aeeebf28350b54,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3501962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,0x2751b426b09b5941c9ec,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x30b1f05231f2902a83014,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3201963001962e062b01260a1f321e0a193c183c0f03c215012f02]⟩,⟨2,0x1cf26a8b478f09495ccc8,0x110201010001,[.raw 2 0x35fddfd 14 0x137020a040130012f012e020908]⟩,⟨2,0x1ed203b377ed7748dd7bc,0x110201010011,[.raw 2 0x35fddf5 31 0x2d37233414332330012b19271e230620041e161d060e140d6919012e020904]⟩,⟨2,0x87a125fdf90e8f77ebcc,0x111021000011,[.raw 2 0x357dff5 28 0x12f027d3201963001962e062b01260a1f321e0a193c183c0f03c215]⟩,⟨2,0x1fb5e1e5717bc8a9ea0a,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x5c96ffb287007ec59224,0x1000100111102,[.raw 2 0x1fdf55f 27 0x7d346433643001962e112b022a0a213c160a125a1102de15012f02]⟩,⟨2,0x1ae51713641180b1ccf2,0x1011010101112,[.raw 2 0x1d77757 20 0x12902260a210a1f0a1a4c160a1301a50f013702]⟩,⟨2,0x5242eac99419ed423774,0x1011010121110,[.raw 2 0x1d77757 25 0x143505310a300a270a23021d0214020e040d140a1915013702]⟩,⟨2,0x1129ddf0355166e319e04,0x1001010110002,[.raw 2 0x1f775ff 10 0x1320222040134020204]⟩,⟨2,0x5f12f7be9a88a84e4622,0x100101020001,[.raw 2 0x37ddffd 25 0x13702143505310a300a270a23021d0214020e040d140a1915]⟩,⟨2,0xcc07444a28c7df204e00,0x100101011002,[.raw 2 0x37ddd7f 31 0x13701350134060b2b012a04a6220a1d0a1a0a1678156e140a0f6e0e04d815]⟩,⟨2,0x9beace1697c4f196cbd4,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x49a4336c8a5ba34e8704,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,0x40d18c89aba17f3d8e62,0x1011210100110,[.raw 2 0x1d777d7 31 0x1936143514330a300a270a23161d041906151614060e4b1701370135013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5989.length) := [(0xd0e4f1b667cf83e34248,3,43),(0xe87317bc0954bc140de4,12,13),(0x228db4475630d20c80c30,12,43),(0x2aa2b5c232ddb988801a0,13,17),(0xe98cef6cbee9d5825197c,13,35),(0x123ddbc31eaddfbd58fe0,13,49),(0x2a3ef48a514b98a4490c2,13,52),(0x30da55694c98656e76a34,14,14),(0x4d9a75c6dbfc953ab0a0,14,16),(0x8f247c69f7124019c484,14,18),(0x3cac330aad21f389e0a20,14,35),(0xece094e950b1e56227a,14,40),(0x17a0841343cbc95c1d76,14,43),(0x1315be687d2f210c71e20,14,49),(0x3a818468334d8a22a8572,14,52),(0x184044ce24beeea257320,15,35),(0x184044ce24beeea257320,15,48),(0x3782ed1b9e5d03b27ce1a,15,52),(0x934866d914b7469d0e08,16,16),(0x1e3fbb70ae11a4e83e54,16,43),(0x9b34eb8db7f92a756140,17,25),(0x1351153fdf64a1b7cf728,17,29),(0x1e234a0f9948dc0466730,17,32),(0x1c7abd0ee3e13747880ee,17,44),(0x509c28cfd01c16d91a13c,17,48),(0x3b20376cca7a74ac426de,17,53),(0xc67a76428bfed37b520c,18,32),(0x9505a04012078b57b23a,18,53),(0x13b560676ce861a2acc26,19,48),(0x513fe7546a0eddacd78,19,53),(0x500d77b11f90a80dfab4,20,46),(0x5df0594b1bed68e3b7f0,20,51),(0x44fb0b46a85954ee1eec,20,55),(0x2d5c72a040ec63801180c,22,32),(0x184044ce24beeea257320,22,50),(0x45528902cd25e62304ae,22,55),(0x8f08b28e5fd9fc7b8428,24,24),(0xc9a7dd99764e3c8cd3ec,24,29),(0x25720f84384b6e71e5860,24,48),(0x4b629eb11eed7a7f8dcd0,26,35),(0x184044ce24beeea257320,26,50),(0xc380c2f8b8ba18ec028,26,53),(0xd768cee7d37f0bfe568c,27,32),(0x61d099e55465d43815a4,27,48),(0x1d128291655d1ffddc64,28,32),(0x4d7b1f8324015c0d0cdb0,28,55),(0xbe5a6cdc44e6b2dd7bac,29,44),(0x28c2a9c367d313b0a8aa0,29,46),(0x4fc331e9c31bf254d413a,29,50),(0x1c1fdb8e07104e04c5a30,29,55),(0x2e2a2a4f23bcc58d7d924,30,35),(0x2392489a24d9e1040ca68,30,48),(0x221d6dd2c203889a14808,31,35),(0x129751dcafef163fd080,32,42),(0x1686d66f6f280b5c9d26,32,43),(0x425d6081242734970dcf8,32,45),(0x1b08c977f0dc45e812aba,32,52),(0x69d3d234fb13e6c61eea,33,46),(0x3d1d9249ec729313aeb0,33,48),(0x4fb4841a6ff7f2d192d32,33,52),(0xc734984a6c261ee9c52a,33,55),(0xb50ca1d92083277fcc92,35,40),(0x1162c2c4a1aca85436a2e,35,42),(0xf630c1e3520253f31618,35,43),(0x1f3a60e988df22fa0b84b,38,46),(0x6431848b629de9873630,38,55),(0x678bba9321f6facc3dba,40,49),(0x6f0fcf38229ecc65bb2f,40,53),(0x3571cfc50f68a931a2e7,41,55),(0x2098c437679b0ef471bf,42,50),(0x2dd9f31b81f1d83fd83,43,43),(0x7a002464bd022528221e,43,46),(0x670ee8e79490e5a4a113,43,48),(0x488a3ed9745431f26270,43,53),(0x12729274a1e590605cfb8,43,55)]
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
theorem conclusion : AffineWireTree.Solves t5989 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5989

namespace W113Vega13.C08.N5992
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5992
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5992.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x292ea4256e4ca60e6b38bc,0x200100111100,[.raw 2 0x3fdf55f 8 0x13902012f020c04]⟩,⟨2,0x78d4cc1adfd131dc36166,0x100200111100,[.raw 2 0x37ff55f 36 0x13902079d3402de330aad3201af30172a02291421461f01d21d461903cc14460d0bdc19]⟩,⟨2,0xf23f7a8f9577206b2d382,0x100100121100,[.raw 2 0x37df75f 33 0x1390246372d3414330187322d30012b2d271e230a201a1d0415060e200d01911b]⟩,⟨2,0xcf3d9ab76fa6a4fc26cfc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x139020c04012f02]⟩,⟨2,0x2cad6595ecd1d94645e26,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x11bb7637085a088ce48aec,0x111201010001,[.raw 2 0x357ddfd 14 0x1330131012d060130012f012e06]⟩,⟨2,0xb729f61d733462cf88378,0x111001210011,[.raw 2 0x357ddf5 19 0x1931012a012978230a20181d0a1a550f012e02]⟩,⟨2,0xb797d54ad51af07f1d93c,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3501962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,0xbc2177edb03de8a4ff2e4,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x51bcafc8bff5f7559ebea,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12f020c04013902]⟩,⟨2,0x15467646e6d4347062f124,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3201963001962e062b01260a1f321e0a193c183c0f03c215012f02]⟩,⟨2,0x734a9219abd89b5dbff7c,0x1012010101110,[.raw 2 0x1df7757 6 0x13702012d02]⟩,⟨2,0x4966cad59ac3463a7b4c4,0x1011010102110,[.raw 2 0x1d777d7 10 0x1370201390134013206]⟩,⟨2,0x2f06a71bd8e7145fec6f9a,0x1001010110002,[.raw 2 0x1f775ff 10 0x1320222040134020204]⟩,⟨2,0xaf25b7252642939e8a920,0x1011011200011,[.raw 2 0x1d75ff5 25 0x5370a340533053205250a23021d0419021602151415013902]⟩,⟨2,0x2927bacd6d5aa12e8db92,0x1000100111102,[.raw 2 0x1fdf55f 27 0x7d346433643001962e112b022a0a213c160a125a1102de15012f02]⟩,⟨2,0x268300d767ab4d26dc645c,0x100101012001,[.raw 2 0x37dddfd 10 0x1390134013206013702]⟩,⟨2,0x458ac866eb88379039252,0x100101011002,[.raw 2 0x37ddd7f 15 0x13901340132061937012b012a1907]⟩,⟨2,0x3cfde6591b74f229555c0,0x1001010112100,[.raw 2 0x1f775df 6 0x13502013402]⟩,⟨2,0x4c7e2ffe4b0012669e0fe,0x1001011020011,[.raw 2 0x1f75ff5 14 0x1320130012f0601390133013106]⟩,⟨2,0x13a0f9863167a4a2e9609c,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x15f84a957fb9266dc1acea,0x1010010101112,[.raw 2 0x1df7757 27 0x41373234322e042b1e2308200819021606150e100e0e5517012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5992.length) := [(0x8b3c89a5fcc2aeb58d502,3,38),(0x1466d61a655147c052566e,12,43),(0xdd1b887883092ea15471c,13,13),(0x2629d40153aa3defc4c05c,13,48),(0x2326251bdb9df235e95504,13,49),(0x261604d89bde9ac3cd2d04,13,52),(0x44089c1a542a2f9e6043d0,14,14),(0x7f07aee7604f35edc5e0,14,17),(0x116b7e44f6da813d5768e8,14,26),(0x11ad85f16a609b7f55a48,14,43),(0x108ae96a3947d16006d154,14,49),(0xdf2bc5d8437ef12bcf6e2,14,50),(0x9eab5cb9651997ebc44f66,14,52),(0x15e4b6e4a4c85273d15240,16,16),(0x1da08246f40253e1d8496c,17,17),(0x438862dbd98440365bb9c,17,26),(0x3027d5070e28f4b55ed48,17,43),(0x77890979eede4074254a8,17,50),(0x6e81457df1219764d474e,17,57),(0x34534f44fce3e7cc6922b4,18,48),(0x3279bac0c50225224b0074,19,48),(0x8941cb2aad6b9f1b24952,19,50),(0x435d88db721af6fa3a9ac,20,25),(0x447df000e269e44cbfb8c,20,30),(0x3ad75eb54bc60e0afde0b2,20,39),(0xd873a84c13b85a62b65fc,20,47),(0x210c07f1e2228a42b8bba2,21,39),(0x21466cbbc9da1c26ee4410,21,44),(0x30d33d11037de8a2db0c14,21,45),(0x186c4e5203fda52b21af2e,22,53),(0x3b3fd1ed4f7da38e29d9dc,23,35),(0x6c5690db3da9dd9da1f04,25,29),(0x236bd452c25b1d0c98978c,25,44),(0x2bc00ff8b14b38325f4b4a,26,50),(0x301bf9c908a7fa8b64a8da,26,53),(0x5a4b503e7d9b231500a20,27,45),(0x1db9760b3f6cc2b6305c32,27,52),(0x2691558b197bb973c8000,28,32),(0x13f24f7b2a37f94bc8e034,28,50),(0xdc95f977b12382d94d6ec,29,29),(0x755f17ac8c3d8a3e0324ee,29,45),(0x7457cc527d5a50890bb8cc,29,50),(0x275947d6092e2cca148ee0,30,35),(0x1514c1a8fc0867fd941490,30,44),(0x46b7e0ba4afbda6a6437d0,31,52),(0x2adeb4257cb34de2c372,32,40),(0x25df5c7a26490ef6833b4,32,42),(0xcd8ff24d989517c98f00,32,43),(0x6602003e6b0924ec928f66,33,52),(0x11aef8f71b9a7877a6215a,35,38),(0x10d3c03d566b64c78b73ae,35,42),(0x30f291166969a5e0d65e9c,35,43),(0x11f5092224b998ec773a77,38,46),(0x3485b5c2fde113164841e,38,48),(0x2a47fa71408c99866f462,38,50),(0x171218c8ffdeae8886bcc4,38,52),(0x96be349de0b1827d35787,38,57),(0x357ea219bc7b49ad4d80c,39,42),(0x655182e2016de75a7a72,40,48),(0x8fc66874caf56a5cde51b,40,49),(0x148911f138d2b950714f43,40,50),(0xce8a3498f5dd271cc30f9,40,57),(0x4193b20d9b6f5667be0c0,42,46),(0x166d5568dce38cc584b2dd,42,50),(0xcba5d814085966fa887e0,42,57),(0xafa724a53ec893bc758,43,43),(0xb226ed71f0c116beeef83,43,46),(0xb398ed88e4b0201d6ce86,43,50),(0x1c4c9899cbcfb5336b7456,43,52),(0xf73e125fc0655cf73884d,43,57)]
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
theorem conclusion : AffineWireTree.Solves t5992 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5992

namespace W113Vega13.C08.N5993
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5993
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5993.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,74248,0x102100111100,[.raw 2 0x37df55f 6 0x13802013902]⟩,⟨2,0x2c6b7,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3201963001962e062b01260a1f321e0a193c183c0f03c215012f02]⟩,⟨2,0x1d468,0x111021000011,[.raw 2 0x357dff5 28 0x12f027d3201963001962e062b01260a1f321e0a193c183c0f03c215]⟩,⟨2,12713,0x111201010001,[.raw 2 0x357ddfd 14 0x1330131012d060130012f012e06]⟩,⟨2,98623,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3501962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,0x1eece,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x18cdf,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13502012f022404]⟩,⟨2,0x22e88,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1b3b6,0x1012011000011,[.raw 2 0x1df5ff5 6 0x13902013802]⟩,⟨2,29765,0x1001010110002,[.raw 2 0x1f775ff 10 0x1320222040134020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5993.length) := [(13543,0,0),(26318,0,1),(26267,0,2),(26279,0,3),(27054,0,4),(26278,0,5),(26399,0,6),(26279,0,7),(26288,0,8),(26425,0,9),(26231,0,10),(26200,0,11),(26321,0,12),(13305,1,1),(26437,1,2),(26645,1,3),(26458,1,4),(26427,1,5),(26697,1,6),(26453,1,7),(26447,1,8),(26695,1,9),(26421,1,10),(26416,1,11),(26673,1,12),(0x53602,1,45),(0x44ef79,1,56),(13314,2,2),(26388,2,3),(26185,2,4),(26667,2,5),(26351,2,6),(26588,2,7),(26624,2,8),(26344,2,9),(26614,2,10),(26503,2,11),(26296,2,12),(0xc6332,2,29),(0x19683a,2,52),(13341,3,3),(26397,3,4),(26430,3,5),(26749,3,6),(26454,3,7),(26391,3,8),(26742,3,9),(26460,3,10),(26465,3,11),(26732,3,12),(92422,3,43),(13533,4,4),(26191,4,5),(26530,4,6),(26267,4,7),(26214,4,8),(26531,4,9),(26259,4,10),(26212,4,11),(26477,4,12),(13302,5,5),(26334,5,6),(26562,5,7),(26583,5,8),(26321,5,9),(26596,5,10),(26599,5,11),(26355,5,12),(13452,6,6),(26383,6,7),(26362,6,8),(26905,6,9),(26351,6,10),(26328,6,11),(26813,6,12),(13287,7,7),(26587,7,8),(26366,7,9),(26568,7,10),(26627,7,11),(26430,7,12),(13288,8,8),(26346,8,9),(26625,8,10),(26602,8,11),(26374,8,12),(13463,9,9),(26372,9,10),(26327,9,11),(26834,9,12),(79301,9,45),(0x32cd8c,9,48),(13285,10,10),(26607,10,11),(26410,10,12),(28693,10,48),(13326,11,11),(26475,11,12),(81139,11,43),(13428,12,12),(0x5e99a,12,14),(0x48732,12,43),(0x104487,12,46),(0x160270,12,48),(0x76178,12,50),(0x439f2,13,52),(0xc3b03,14,35),(0x2a9ae,14,45),(0x5424f,14,52),(0x2c47b,14,54),(0xa87a2,16,35),(18123,16,43),(0xe7e9f,16,52),(0x3f9b7,17,54),(10062,19,35),(0x40fac,20,35),(0x6270d,22,45),(0x9edb4,22,50),(5897,25,56),(0x88101,27,35),(0x38781,27,52),(0x42fc5,28,35),(80733,28,48),(0x5f394,29,35),(0x3b322,29,45),(0x45bdc,29,46),(0x48d20,29,48),(0x2ddbb,29,50),(0x31ddc,29,52),(0x28f87,30,56),(5644,32,32),(68075,32,34),(22887,32,43),(0x7f325,32,44),(0x75cc9,32,46),(0x4b3ef,32,52),(11915,32,54),(73231,33,34),(0x22d01,33,35),(0x618b7,33,52),(0x3fc8d,34,46),(0x1ed32d,34,48),(0x2bda4c,34,50),(0x3a15a,34,52),(30167,35,41),(0x20a50,35,42),(21324,35,43),(0x61a1b3,35,49),(50787,35,52),(0x366c7,39,52),(13847,40,48),(2153,43,43),(74009,43,44),(34198,43,46),(15824,43,48),(8339,43,56),(0x4da62,44,48),(0x2b15d,44,56),(0x2a5585,45,45),(0x1ce0e,45,48),(0x319eee,45,49),(0x182868,45,57),(0x258f03,46,56),(0x66bfc,47,52),(0x34551,48,49),(0xa857e,50,56),(0x10d0f5,52,55),(0x71984,54,56),(0x392f5,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(974,![16,8,30,-10,-17,8,18,-11,8,17,-2,-40,-29]),(1968,![9,4,40,3,3,-15,-2,-11,-15,3,2,25,7]),(1635,![1,21,-19,24,17,-17,40,-12,-17,40,-14,-14,33])]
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
theorem conclusion : AffineWireTree.Solves t5993 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5993

namespace W113Vega13.C08.N5994
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5994
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5994.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xac2207aac040e52a0dc,0x111021000011,[.raw 2 0x357dff5 28 0x12f027d3201963001962e062b01260a1f321e0a193c183c0f03c215]⟩,⟨2,0x2417efd31b6cb2939638,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3201963001962e062b01260a1f321e0a193c183c0f03c215012f02]⟩,⟨2,0xd32f45965654958f808,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3501962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,0x2b78a18331d491b2c400,0x110201010011,[.raw 2 0x35fddf5 32 0x4b384b364b344b30062b01290a211e201e1e5a1d1e0d02c5170137012e012d06]⟩,⟨2,0xb3b36603e4972a0d490,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x39b287a40bb964bec1c,0x1010012000111,[.raw 2 0x1df7fd5 8 0x138020204012c02]⟩,⟨2,0x705abb54ffb00309d74,0x1001010121100,[.raw 2 0x1f7775f 28 0x135024b384b364b344b30062b01290a211e201e1e5a1d1e0d02c517]⟩,⟨2,0x10b0dc09b39f7c67075c,0x1010010200111,[.raw 2 0x1df7fd5 33 0x4b38323619344b334b30062b012a4b2701c82332220a1d1e16320e01fa1b012c02]⟩,⟨2,0x80f487d0797f29c71f6,0x101120111100,[.raw 2 0x375f55f 12 0x135012d0127020b08013802]⟩,⟨2,0x10cde4bfe07eda5bb690,0x1001010110002,[.raw 2 0x1f775ff 10 0x1320222040134020204]⟩,⟨2,0x57100bcf5e512cac35a,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x33673ecbbbeb05ec8a,0x102101010001,[.raw 2 0x37dddfd 6 0x12d02013702]⟩,⟨2,0x1275a74a320d7d86c00,0x100101210001,[.raw 2 0x37dddfd 29 0x7d367d34642e642d192c062b012a01c8233220281d321901fa17013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5994.length) := [(0x2322f5eae928ead53400,13,17),(0xc1cba31f0d1b661ecf24,13,35),(0x491545914757f918732,13,43),(0x4a0ff37507542f3bd92,13,49),(0x90e53b8d7c6ee0de318a,13,52),(0x9409218182c42e748d2,13,54),(0x1efa51c692efef00ff20,14,14),(0x11c773f4a457f493fd3c,14,16),(0x124cd75a15689916998,14,22),(0x86be9bd3acd8fe2018c,14,26),(0x24cffd0e746fc0cb2a24,14,35),(0xc5fefec77fc2cc48e8,14,43),(0x3300aaa65c6212880b26,14,49),(0x894b1d699c3b83011ba,14,52),(0x30972f985b087df9ba6c,14,56),(0x128bc3c8625f98596382,15,48),(0x2b42b67dd2a76ed9530,16,43),(0x5db321f019a19f50abe,16,48),(0x1c9bd747c37424cc4484,16,52),(0x284c6a7125f7bd0e39ce,16,54),(0x102fc937370ef66daf98,17,17),(0x5778affe749df4890a0,17,25),(0x90ac878bc7f27f8340c,17,29),(0x1049b2cbeb6d1de08d2,17,43),(0x2316bdede5e38ef5a040,17,44),(0x2634860ec651a80e0aec,17,48),(0xa4c314270bfbb60ceb6,17,49),(0x3ad7e71187bb7b0abd00,18,35),(0x571217768888db051e2,18,43),(0xa0ac878d31cbb2c4272,18,49),(0x356750d3f59ef95469c,18,56),(0x669d388f2250acd5170,19,35),(0x4b1167934f18af9b5aa,19,48),(0x765a55a62671483be14,19,56),(0x1f0e24e4450dd2889978,20,46),(0x137e13ddbf6fd2943804,20,48),(0x96b837b03553373dfee,20,56),(0x16f9bd272e67e7bf0b4,21,29),(0xcf0d7c874b07ba3666c,21,45),(0x15ff58df59b28f9669d0,22,32),(0x5834f3317c6a4113f6e4,22,56),(0x9d52de751aa70c336,24,43),(0x153981cfebbcfabd6e4,24,48),(0xba9f6acd4becab7d598,26,35),(0xbe54c29a992f56b28b0,26,56),(0x9837b666b5089ea68d0,27,32),(0x24d321a86b291987066c,27,35),(0x4bc96e95be2c54e9018,28,35),(0x3a6367bd0a1abd9b1b4,29,32),(0x4d6f14ccf9d660f28ac2,29,45),(0x31f1fecae43024a3875e,29,46),(0x2d4e039cccd6f34ade6a,29,56),(0x44ae3b01c45102a13848,30,35),(0x2c88835d66068b4d37ac,30,52),(0x30ae8df7ed0e42645710,31,35),(0x6e8308ff8f4aa3be28,31,43),(0x58aabb9455f388cabf0,32,32),(0xa3808c6afff50bf0ef8,32,34),(0x7c893aa5bf6d2e16e40,32,39),(0x130abb8c030754d55930,32,52),(0xefca18ced6108ec7ec,33,43),(0xb59496a73a303491830,33,46),(0x8fb97e30bb9dbca7bd0,33,48),(0x61f6fd767ab8c3026cd2,33,52),(0x21b4ddbe4463537cf674,33,54),(0xa276d74bd3fa7b58738,35,41),(0xac6bd9e592cdc7421e4,38,45),(0x12e19e74fd5784447259,38,46),(0x3e0187c6eb70a46ea6c,38,53),(0x3ccf679291b159d0cda,40,53),(0x116eba12d2c25d225c6,42,48),(0x19e7a5af4e024871f9,42,56),(0x5181ffd8d22bff9fcb,43,43),(0x1fcaaaf7f48833faf7c,43,46),(0x86d3dc03097a115f748,43,48),(0x1a201b120407ba66e81,43,52),(0x2651de9037641f22ac8,43,54),(0x2f7411cbd01cde09681f,45,56),(0x18ae9316959c18339117,49,54)]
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
theorem conclusion : AffineWireTree.Solves t5994 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5994

namespace W113Vega13.C08.N5995
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5995
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5995.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5d10715eb081cf11d20,0x111021000011,[.raw 2 0x357dff5 28 0x12f027d3201963001962e062b01260a1f321e0a193c183c0f03c215]⟩,⟨2,0x7d3c8e600adadc58718,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3201963001962e062b01260a1f321e0a193c183c0f03c215012f02]⟩,⟨2,0x49b6aad39855a1ba6e,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xdf7c788d505da3af7e,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x7c0ec8322912cc12f1a,0x110201010001,[.raw 2 0x35fddfd 17 0x1935012b012619070130012f012e020908]⟩,⟨2,0x443a14d183c75b47e36,0x110201010011,[.raw 2 0x35fddf5 28 0x2ac350196300c2b012906260a213c1e3c1d3c0d03db13012e020904]⟩,⟨2,0x6cf481990b360583a,0x1000100111102,[.raw 2 0x1fdf55f 27 0x7d346433643001962e112b022a0a213c160a125a1102de15012f02]⟩,⟨2,0x179411350629e54cf34,0x1001210101110,[.raw 2 0x1f77757 17 0x130012f012e0209081935012b01261907]⟩,⟨2,0x3ef6c0a93287498a046,0x1001010110002,[.raw 2 0x1f775ff 10 0x1320222040134020204]⟩,⟨2,0x3b6ccce41ddc5fbd1c,0x1001010111002,[.raw 2 0x1f7757f 12 0x13202220203060135020204]⟩,⟨2,0x24bf2d1dd32e7363e4,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x132020127020b04]⟩,⟨2,0xe7d32e30318838cbf0,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x43a3294bab1a842cba,0x121001011011,[.raw 2 0x377dd75 6 0x13102013302]⟩,⟨2,0x4dce6338d11456c0b4,0x1010010101112,[.raw 2 0x1df7757 31 0x233414331e3219300a2e022b19275023022010160c10100e3203551b012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5995.length) := [(0x3ba2bc7ecff2fad1480,11,43),(0x763a1749b1bb880ca10,12,16),(0x5836404c97d1458c9e6,12,43),(0x896a0afa6fbdeaffa1c,13,17),(0x987296ee57afffba80,13,22),(0x20a0ce161f5cecd81d9c,13,35),(0xbd541266dd9f03a2b74,13,52),(0x719fcf3ad76743b7ac8,14,14),(0x19d1c832510c18cd66c,14,16),(0x1f942862fe17a75a644,14,18),(0x207af210bb27e607406,14,49),(0x106bf36abb49f66f8f08,14,52),(0xaf2b13bfd4720117868,15,35),(0x28282170250ef7c4e2,15,43),(0x124df7df562a59e7fb6,15,46),(0x9fc7316692df4a5c506,15,52),(0x33be54426890ff2838a,15,53),(0x497e5a3ba65ce6c7c8,16,16),(0xe6e628116e79a319f4,16,32),(0x49cd08bf17c33ef7d08,16,48),(0x8f8532043bba52ae54,16,52),(0x15c049cb1bcf8178b5c,17,24),(0x2bf39933ed35b3618c4,17,25),(0x84976cd17d968e7f4c,17,26),(0x139d6ff11d745109e30,17,29),(0x9cd706ea76ad1e759ac,17,32),(0x7cc6a903db2a652eb5c,18,49),(0x170915621f9ac28a426,18,50),(0x3de01ad8b2b737b5380,19,48),(0x3a22c855baba33a177a,20,46),(0x89f3a4938a3d984eb7c,20,53),(0x40b55bd1d5373767a4,22,30),(0x9e8d1b2eeb6d4ff6a4,22,31),(0xaf056b0eeb03b6e4560,22,32),(0x1118e8f2db7cba8a1b7e,22,50),(0x1bc9f4a6699bebbde54,22,52),(0x1f2ae0a34fe15e2352,23,49),(0x3a580c96fe0bbcf7d68,24,24),(0x112d8a2a6ca055d6fa92,24,48),(0x290dd727263cba4b85a,25,45),(0x3a144fb511eb8fcb432,25,49),(0x74654e1ab40e60c0278,26,35),(0x291d8ae013d455b2040,26,48),(0x25b9127c5e803d7bc26,26,50),(0x96cfa6a63fa959fc76,27,46),(0x10eeec97c0462848934e,29,45),(0x12013c9ee53adb18905e,29,46),(0x5453eced2185af61ed0,29,48),(0xd7f5ebe9b9db2e11cb2,29,50),(0x59107088e3900ec3de,30,48),(0xb99d69c61104ab8e380,31,35),(0x2dd4440c5fef42ccbb2,31,52),(0x4201a250079af7d4ed4,31,53),(0x3d273d1118a3f8712,32,42),(0xd0003f4092836749a0,32,43),(0x15f6c92cc97ecc78d0f4,32,45),(0x18454fb0b25130677f0,32,48),(0x7a057440c93ba24dd6a,32,52),(0xee94dd32f36fd8af49a,32,53),(0x89c58636dcfaeee48ea,33,52),(0x1e1382cfd9de2d3541c,35,40),(0xe23f502af92bee35c4,35,41),(0x2de380cbe085f33d0a6,35,42),(0xbf33dee26e7c98d6d2,35,43),(0x344af6ec5306182b9,38,43),(0x5ea0719368e37a8d0b1,38,46),(0x111acf69824f0f2a3,40,43),(0x2b3e61281bc172c3e,41,53),(0x1cf34ce836a479685a,43,43),(0x31ae1f0350bb8a09f1d,43,46),(0xb32345ee5b64fcd50d,43,50),(0x727d935777f0ca62b7,43,52),(0x1d755173d472cfced6f,43,53),(0xf8f899169252cc5c2b2,45,50),(0x61ee00029a79c9c2882,48,48),(0x2d19c67ee7d059a516b,51,52),(0x1e86cd584d2298aaf6e,51,53)]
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
theorem conclusion : AffineWireTree.Solves t5995 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5995

namespace W113Vega13.C08.N5999
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5999
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5999.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x45faf,0x1200100111100,[.raw 2 0x1fdf55f 29 0x50351e3428322330232e1e2d022b0e20021e04180411200e7819012f02]⟩,⟨2,16094,0x1000110201100,[.raw 2 0x1fd7f5f 19 0x12e021931012a012978230a20181d0a1a550f]⟩,⟨2,89087,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,11023,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1dac5,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3401962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,0x3114e,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x2c99c,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,91895,0x1200100111000,[.raw 2 0x1fdf57f 8 0x13502012f020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5999.length) := [(7443,0,0),(16362,0,1),(15110,0,2),(14917,0,3),(14927,0,4),(15910,0,5),(15552,0,6),(15769,0,7),(15652,0,8),(16118,0,9),(14992,0,10),(15498,0,11),(16607,0,12),(8067,1,1),(15169,1,2),(15318,1,3),(15394,1,4),(14916,1,5),(14975,1,6),(16005,1,7),(15360,1,8),(15880,1,9),(15381,1,10),(15117,1,11),(15861,1,12),(7662,2,2),(15037,2,3),(16049,2,4),(16314,2,5),(15793,2,6),(14871,2,7),(15645,2,8),(15526,2,9),(14970,2,10),(15633,2,11),(15731,2,12),(0x2d0a67,2,35),(7498,3,3),(16104,3,4),(16322,3,5),(15864,3,6),(14998,3,7),(15568,3,8),(15262,3,9),(14930,3,10),(15832,3,11),(16116,3,12),(0x19e90,3,32),(0xd0625,3,35),(0x1967e9,3,48),(0x201a3b,3,52),(7506,4,4),(15589,4,5),(15929,4,6),(15753,4,7),(15673,4,8),(15352,4,9),(16131,4,10),(15901,4,11),(15233,4,12),(0x3a14d8,4,46),(7584,5,5),(15568,5,6),(15501,5,7),(15594,5,8),(15290,5,9),(16276,5,10),(15538,5,11),(14414,5,12),(7924,6,6),(15262,6,7),(15530,6,8),(0x1cd3fa,6,9),(15938,6,10),(15814,6,11),(14892,6,12),(0x98edc,6,17),(0xbc1cd,6,22),(0x169914,6,32),(0x516de,6,50),(0x388953,6,52),(7801,7,7),(15328,7,8),(15635,7,9),(14967,7,10),(15377,7,11),(16322,7,12),(7778,8,8),(15584,8,9),(15510,8,10),(15470,8,11),(15271,8,12),(8105,9,9),(15300,9,10),(15050,9,11),(15437,9,12),(7469,10,10),(15889,10,11),(16077,10,12),(81263,10,14),(0x404c8,10,32),(0xb9774,10,35),(7930,11,11),(15159,11,12),(39111,11,43),(7598,12,12),(0xb565ec,12,35),(0xe55c2,12,46),(0x13481c,12,48),(0x45169,13,51),(0x1f7ca,14,33),(0xb435b,14,36),(2725,14,39),(0x4e726,14,49),(0x19e9a,14,50),(0x2ad8b,15,35),(4748,15,43),(0x38f79,17,35),(2806,19,43),(85431,19,51),(0x505e2,20,29),(0x1265fc,20,46),(0x2168a,20,51),(51279,21,32),(0xbb290,21,36),(15364,21,47),(0x1ac84,21,51),(12902,21,53),(0x1e91d,22,35),(0xb0dfc,22,36),(44177,23,35),(0x3f5b1,25,29),(2089,25,43),(0x5aadb,27,51),(68591,28,32),(21578,28,43),(0x882bb,28,51),(0x29a32,29,29),(0xfc87c,29,32),(0x65409,29,51),(4543,30,43),(0x67a0a,32,35),(16388,32,43),(0x2dd0dd,32,46),(0x166486,32,47),(0x4f559,32,50),(0xd826c,32,53),(98533,33,33),(39432,34,43),(47828,35,38),(0x29512d,35,48),(0x13fca7,35,52),(26723,37,43),(0x48c77,37,51),(0x2208f3,39,47),(0x1ebf1,39,50),(43913,40,46),(57154,41,46),(22110,41,51),(1221,43,43),(62952,43,44),(4139,43,53),(0x84ef6,46,48),(0x82986,46,53),(0x90d5f,47,47),(0x47f1f,47,52),(0x3df23,48,50),(0xc10bc,48,53),(26269,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2461,![5,-7,20,-12,-8,14,-4,-19,14,40,-12,-20,-24]),(34489,![0,0,2,3,2,0,0,-2,-2,2,3,-2,4]),(290,![28,-6,32,40,-20,-37,-12,24,-1,-4,40,-8,-40]),(651,![24,40,-16,-14,-24,-23,-29,28,-5,26,-14,-23,30])]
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
theorem conclusion : AffineWireTree.Solves t5999 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5999

namespace W113Vega13.C08.N6002
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6002
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6002.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x9b987983cd02b37da,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13702012f02]⟩,⟨2,0x4899500cb0667f01c,0x110100121100,[.raw 2 0x35df75f 11 0x1932012b01261907013602]⟩,⟨2,0xd6a6ba52c2e56d2e4,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x382bf37a281631208,0x1000120101100,[.raw 2 0x1fdf75f 23 0x12e027d3401962f062b01263c1e3c1d0a1a3c0d02ac11]⟩,⟨2,0x968400e157f4dd060,0x1100100111200,[.raw 2 0x17df57f 6 0x13702013502]⟩,⟨2,0x2cacbe359f5a5e242,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3601963002932e0b2b06260a1f321e0a193c183c0f04bf15012f02]⟩,⟨2,0x151064b8c57a21fb6,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x4e2843e5dca2c5336,0x111001012011,[.raw 2 0x357ddf5 6 0x13102012e02]⟩,⟨2,0xb0f70c491894830e,0x111001210011,[.raw 2 0x357ddf5 19 0x1931012a012978230a20181d0a1a550f012e02]⟩,⟨2,0x7bd98ca8ee6ca3fd0,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x6489b7c3903443ac,0x11011000211,[.raw 2 0x3d75ff5 6 0x13502013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6002.length) := [(0x10fec96005af1f410c,6,22),(0x29ae0393c8d350338,6,48),(0x8cd146fd25e3e2800,12,21),(0x3e3cc8f1cd1995afbc,12,22),(0x15d3ed1eb81c3caa7c,13,49),(0x6b2315dbf58f7210,14,14),(0x74419838e38015348,14,32),(0xa1310ca30eb578a82,14,47),(0x651c1883cc6e8afa4,14,49),(0x9e2380bc233619160,16,32),(0x2cceb8e1dd9c5cb6,16,43),(0x5ad49fd84c4966a52,16,47),(0x11f881f779cd231674,16,49),(0x1cd5dbb50da07b76dc,17,35),(0x164ad564bb4ccf2b8,18,20),(0x81c73de95267b019c,18,32),(0x1639b50f1d6a5af0,18,43),(0x1f32cb5810a0eacdc6,18,48),(0x5c80c0617607ddc4e,18,53),(0x45422ec620520d7c,20,28),(0x2cb2dbada84d4d147c,20,29),(0x3bee8de1d04cd8f250,20,35),(0x7612408699812d8d8,20,45),(0x77577f020bf6dd16aa,20,46),(0xc1e20d02f2ffd7ae,20,51),(0x2e2b66cda53869760,21,22),(0x390f504cd0c3d2950,21,46),(0x1454ce6dabfe0268a,21,48),(0x12acdd6a0742470518,21,53),(0x657ffcddf38dc81d6,22,46),(0xbf9e865112847c99e,22,49),(0x10f8c886b12800f550,22,53),(0x377ccc2a0f6595ee5c,23,35),(0x14a584778aaeba23d8,23,51),(0x4c691018223ba4e6c,24,32),(0x48935a878fa021a0,24,43),(0x26c695f6586ba88864,24,51),(0x625c38e655587cfca,26,51),(0x2ec126b7526d1bd8f6,27,46),(0x1e00e28c47453f8878,27,51),(0x7a726a3e77bde05f4,28,51),(0x1875d4834651aab91e,28,53),(0x97df814c70a5350d8,29,29),(0x100436b522c0f02480,29,32),(0x4b6a22e186ac1256c8,29,35),(0x2f6725fff31cf8b8,29,43),(0x2fdc6b2b69d6b04ed2,29,44),(0x2c786e9d734171923c,29,45),(0x1eeedf377952b33dc4,29,53),(0x1f0b6036fdb2008176,30,46),(0x7b67efa79069a810,31,32),(0x930e305d19ee272ae,31,50),(0x7b15158421cbd4cf8,32,33),(0x19fdcf76d7efaa17a,32,40),(0xd49d1e9776d912c,32,41),(0xb0e75747dade8eda,32,42),(0x129d12c7d0bdc8c1e4,33,51),(0x48335e8df695ab2e,34,43),(0x4ddd66d464afc3c4c,35,38),(0x4a53bf899eb1669e,35,40),(0x90c7eabb4fe2f84a5e,35,48),(0x19327af4c93921af80,35,54),(0xddb62a2a099cf9b5d,38,46),(0x2f590e00a82a5b86,40,43),(0x1a454019f36692fd2,40,51),(0xa4a71d09f66d12e9,40,52),(0x1e3255aafca4d816,41,43),(0x5e33d5c34bdee47cd,41,46),(0xe619d7838e7c67c8,41,51),(0x114da9276fe21d15,42,43),(0xf6680944847e1202,42,51),(0x12ccade38bf3c6256,42,53),(0x741ef73f4c33690,43,43),(0x2a22f448370caea11,43,45),(0x91d652ba025b9b02d,43,46),(0x507869536bf1a35ab,43,50),(0x219b10ed23a95956,43,55),(0x3fa62a61fe9cd2d70c,45,53),(0x3a0440a209090bde79,47,47),(0x376541a7febbd8975e,50,50),(0x612cb1b80456fcd634,50,53)]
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
theorem conclusion : AffineWireTree.Solves t6002 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6002

namespace W113Vega13.C08.N6003
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6003.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3d907a4e739007ecafac098e,0x120100111100,[.raw 2 0x37df55f 13 0x1932012b012619070137020c04]⟩,⟨2,0x1ebef79053f91d62d820ae76,0x11011000021,[.raw 2 0x3d75ffd 8 0x137020130020b04]⟩,⟨2,0x2e073248da8f783f16079ea4,0x11012000011,[.raw 2 0x3d77ff5 25 0x137020a330a30192e0a2d0a230a200213040e040d140c1915]⟩,⟨2,0x6331f1149f86b8e5fd3bf62,0x110100121100,[.raw 2 0x35df75f 11 0x1932012b01261907013602]⟩,⟨2,0x1246935b9964c8722d7fa226,0x1001011020011,[.raw 2 0x1f75ff5 11 0x136021932012b01261907]⟩,⟨2,0xaaf34245330cbb3c23e1354,0x1100100111102,[.raw 2 0x17df55f 31 0x2933202932e302b032a1e1f1e16018c1201c81101c8106e0e068715013702]⟩,⟨2,0x121c5f31cad899b8bb9590e6,0x1100100111120,[.raw 2 0x17df55f 8 0x130020b04013702]⟩,⟨2,0x148eb3e749fd80d2d88136fa,0x1101021010011,[.raw 2 0x177ddf5 17 0x136020b0419371932192e012b0126190b]⟩,⟨2,0x377bbd37446ece97fe03e494,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x5126dbaeb1cb973a1389788,0x1000120101100,[.raw 2 0x1fdf75f 23 0x12e027d3401962f062b01263c1e3c1d0a1a3c0d02ac11]⟩,⟨2,0x16310271fefd4978a3190de4,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x1e4e00c955f1c61edf8026bc,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3601963002932e0b2b06260a1f321e0a193c183c0f04bf15012f02]⟩,⟨2,0x255cae7296969da79cca7e14,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1ca955354fb6435fa33e36a8,0x1010210101110,[.raw 2 0x1df7757 36 0x4a63703a93003a92e0b2b06283c216e203c1501aa140298103c0d01fa0c08e519012d02]⟩,⟨2,0x2a64fda978ab8232a7bc742c,0x1001021010011,[.raw 2 0x1f7ddf5 15 0x136021932192f192e012b0126190b]⟩,⟨2,0x1d8009c91c4e0eb6f2490b5a,0x1010010101112,[.raw 2 0x1df7757 27 0x2d372d2e022b5a2312210220021f021916161410640c6417012d02]⟩,⟨2,0xf6498c3946d7d5aba54ef8e,0x101201010001,[.raw 2 0x377ddfd 36 0x12d0204a63703a93003a92e0b2b06283c216e203c1501aa140298103c0d01fa0c08e519]⟩,⟨2,0x30cae7f2f1f728d1bd9af70,0x1010211000011,[.raw 2 0x1df5ff5 14 0x1370224020c0601340132012d06]⟩,⟨2,0x13dfc45ed9fa6296d8ca9876,0x110101010102,[.raw 2 0x35ddddf 31 0x1962e072b012a01260a213c203c1d3c0e01af1101370133012e0222020c0a]⟩,⟨2,0x27a693a113133f46f2358a94,0x11010200011,[.raw 2 0x3d77ff5 27 0x1370222040a330a30192e0a2d0a230a200213040e040d140c1915]⟩,⟨2,0x13c6ba9e8fb4323be4fd888c,0x1001010101012,[.raw 2 0x1f77777 31 0x1370133012e0222020c0a01962e072b012a01260a213c203c1d3c0e01af11]⟩,⟨2,0x1794873aa0ff3c0a20b7bde8,0x100101210001,[.raw 2 0x37dddfd 16 0x12d0224022306013701340132020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6003.length) := [(0x151a7db572c6eb9a3a6e948c,13,13),(0x557fe11fffc57bbed6be648,13,40),(0x6f5a70a8395efdcbc3bb6ea0,14,14),(0x159fcbe61f434ac06a1d2970,14,22),(0x31fa9f3753148e1455c0bcc,14,31),(0x67df7a7360d05573b5b551a,14,40),(0x13bd8233bd563268998db8e,14,43),(0xbf7ffef9024e8ce831ab0a2,15,43),(0xae1a06e3eaba67341a28f236,15,46),(0x54c9fb52f15704654f78e858,16,16),(0x3807762ac81b6e30067aca2,16,43),(0x6834507a09a1cd0643acf0c0,17,17),(0x2a7c90ab74de80a05ed8c4d4,17,19),(0xa58b7cd5f43ec0aff356d90,17,25),(0x6874ff028d0ba7641338f86,17,43),(0x2ba2474b1c95b43aaab9cf2a,17,48),(0xdc120edf14824ecefd47c28,18,32),(0x96ad6ecca0f3ed0e948473e,18,43),(0x33e157618a669ecb46d4278,19,24),(0x696e9805ce7f7263d127a7c,19,48),(0xbf0cd00dbb8faad7b1f40c8,20,25),(0x72d668aff47d4e917adcf4,21,22),(0x146fe5f7cdab2d52a2dc6c64,22,22),(0x3e2107197da5077000009a0,22,31),(0x12e41d20ac66ec6f84aa3df5e,22,46),(0x19bcc503926d590c8da1938e,22,48),(0x23779d625ccaf9a9f2aff818,23,35),(0x241ae85ce0e1f7a2809e7558,23,51),(0xf26c7f09a845fae512e178,24,24),(0x15a5251a1901c58af7ac6b68,24,25),(0x1da8cc700285553db9803794,26,26),(0x863b1a8ac6b8b6ee5a5a1eba,26,51),(0x635668ed0b6c1d523ef4620a,27,45),(0x5fac2278c568b8cdb97b844,27,51),(0x37c3120971b2187c8db91a5c,28,32),(0x33e76f35b8b68bf0f2b5ed68,29,29),(0x2be105885cd7fcdaa86c5b2,29,55),(0x2755333f53c273f0abd94986,30,50),(0x14566e62fc015170a9ed32c2,30,51),(0x8d20d6f5792861c5a0689744,31,50),(0x338520d0b1be33bd1759bccc,31,51),(0x228c48c7e3c955dfed3d20e,32,42),(0xf8ac6c9c5a0da437f5e3a2,32,43),(0x156e162d082a847960a4392,33,43),(0xb5351d030f9a66c3026a7b2,35,41),(0xb23a9e15f2ff09d419e1fde,35,42),(0x1ce774b9fc1d590becc543,38,40),(0xcc5a1920d6cbe06393f4490,38,45),(0x3e0cf97f69ba24bb52ae86d8,38,46),(0x23a7241b258e6306eff36d,38,47),(0x2d02a999ffac179b2d70c778,38,50),(0x46efa3cffedd256242422d4,38,51),(0x81186c980c862c0a713d6e3,38,55),(0xe834c0ee83fa2ea6899fee,40,43),(0x7a7b7a7e71fc5853387850a,40,46),(0x1596bef898a05e32c6aaa08e,40,51),(0xa7b1e53245c9b278d5eec06,40,52),(0x597bdf56966393dd12b39bf,40,55),(0x3373b9d2ef7583b4c36178a,41,45),(0x1310c261b52360ffdcdfd26d,41,46),(0xd2cd66ec95ed75d03e54c08,41,52),(0x130d666d1bc9a718676edac,42,43),(0x17e475a57c873bd09d150652,42,45),(0x1dc7efdaa364dabbd73ff5e5,42,46),(0xd1691d9c087b82a3d61dd7e,42,48),(0x1d84706197ba02ba24c6d850,42,50),(0x1062678740416a4ad4d1c376,42,51),(0x22bd36a784a9ba852ab0ba52,42,55),(0x94ca50c9cf71b7e18241be1,43,45),(0x1365934535625d5a794919c9,43,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6003 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6003

namespace W113Vega13.C08.N6004
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6004
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6004.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x32f2ede97c7c807bd26404,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x20deb05f0d161a6438727c,0x1000120101100,[.raw 2 0x1fdf75f 23 0x12e027d3401962f062b01263c1e3c1d0a1a3c0d02ac11]⟩,⟨2,0x270e3cb8ed1948d5849b86,0x1000110201100,[.raw 2 0x1fd7f5f 19 0x12e021931012a012978230a20181d0a1a550f]⟩,⟨2,0x3b825393e0c469c5c8d542,0x110100201100,[.raw 2 0x35dff5f 26 0x13602012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x13089c26af38e970ece2ce,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3401962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,0x2acc1e928aaaa0ee86a85a,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x67eb39be6b5ee584eda6,0x110200101100,[.raw 2 0x35ff75f 23 0x136020a3505330a301e2e052d081d02190217080d1413]⟩,⟨2,0x2fbbb150e9446424a7618,0x101001210011,[.raw 2 0x377ddf5 14 0x130012f012d022308012e020a04]⟩,⟨2,0x5a2d5f27271deb6019354,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013602]⟩,⟨2,0xb114b0a2f470e25e63122,0x1001211010011,[.raw 2 0x1f75df5 23 0xa3505330a301e2e052d081d02190217080d1413013602]⟩,⟨2,0xf03abc193e054eec61920,0x1100100111002,[.raw 2 0x17df57f 17 0x19361933192e012b0129320c190d013502]⟩,⟨2,0x23f63bd9af8164b87a3be,0x11011000112,[.raw 2 0x3d75fd7 17 0x1350219361933192e012b0129320c190d]⟩,⟨2,0xb83a37d76c8f174a496b0,0x1010110100102,[.raw 2 0x1dd77df 13 0x192e012b012a320a1909013302]⟩,⟨2,0x526052aa60f92583f2a,0x10110100102,[.raw 2 0x3dd77df 17 0x19361935192e012b0129190b0133020c04]⟩,⟨2,0x1cbbc67e30763dbb25e7f4,0x100100111002,[.raw 2 0x37df57f 17 0x19361933192e012b0129190b0135020c04]⟩,⟨2,0x55e1e2f54be0cf0f88638,0x101001011012,[.raw 2 0x377dd77 13 0x13302192e012b012a320a1909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6004.length) := [(0xac58909335f5b061af01c,6,38),(0xbcfa8dbf62362086ad7ebc,12,30),(0xde12a23a97cf48754d5ce,12,38),(0xa1495731ef5676525b25c,13,13),(0x770fc84625265a41ecda34,13,14),(0x5a56595603f9cbced4038,13,43),(0x330259b1554d47ed6bbac6,13,49),(0xe1d949ba067dd66bd52ac,14,14),(0x1814e6146e81b6f86c90c8,14,32),(0x8b083fb83f1d562579708,14,35),(0xa5d3907b55d08830fbb8,14,43),(0x261c2ec452a2adeaedb4a4,15,46),(0x6d2db3f22ff2b04023178,16,32),(0x37fb9e8953cae2a4405db6,16,54),(0x7be293a43472d4468dd08,17,17),(0xabbd5861ab6aa36b03de8,17,20),(0x1e67b3420fad3fd5c6f78a,17,44),(0x1de340e2b50d1a6876b09c,17,48),(0x21b8fcf356f239277891fe,17,52),(0x3f81f578f1ef993d727152,18,48),(0x247215a9c17ed860fb77e,19,43),(0x1243568d9e13948d988b24,19,53),(0xe6ba6b27240eb77ea8574,20,21),(0x2c8073997f3ac265ec6a8,20,25),(0x6a5912b01a6cb3b599cc,20,29),(0x290585417add8da2f1efa,20,43),(0xce789ed7e384e731f6b5a,20,44),(0xce51d5e2d8791d7b28e06,20,45),(0x16a9031317018daac08ad4,21,25),(0x371d7f55fb4efd8eda37ac,21,29),(0x30a16a83821ab5336d035e,21,48),(0x2b4116ff48eab5173b5c4,23,43),(0x516463f034f3c8a9000e34,23,51),(0x1acb8b108ec016091a558c,24,32),(0x1764fd7af3c58bb3f5770,24,43),(0x6aac5c077a1d79e019a61a,24,53),(0x553caa290780423e5420dc,25,25),(0x1f047632a6ba8a4e8e1920,25,29),(0xa5753f88237b726ebf3062,26,46),(0xc6e4a50aa4aebf809d4b46,26,51),(0x188d4c5433d3675db36a66,26,53),(0x324e6604d5d00a5d775cd8,27,32),(0x7a9a3972a14a0b1c1716e,27,51),(0x1cec51dc24c4682b7c5dc2,28,48),(0x42f71c1596622f55980434,29,29),(0x153d5d636fe6bdd8d29b0,29,43),(0x10b4c762b6af1767b9b542c,29,44),(0x112b818b68e9d3d0f316d8,29,53),(0x177fa6cef1e3df60ba85fc,30,46),(0xb42f77d0ff9cef8a73684,31,32),(0x10fd5dcbce25655f03aa9e,31,49),(0x3c5c90106d639eab4bd0f8,31,51),(0x136a8c6aca0bce627f21d4,31,54),(0x18827ddbd0d6cc71def2e,32,38),(0x200f8360e307a9fe88918,32,40),(0xf8893937ec64710731f08,33,33),(0x104a882676c11dc1c4abb50,33,35),(0x3386ae633ce6a0de972d4,33,43),(0x670b78f9e3db45b8da4ba0,33,51),(0xa75ca1b859392ad6fece18,33,54),(0x1b6141a8a3a57f447c30f8,35,38),(0x1323cb911d2ef1dd467f9a,35,40),(0x13c839cac304a96a590f7,38,43),(0x1e99e094821f4c17c161a5,38,46),(0xabd96f1780c31e3cf0df7,38,51),(0x1e7410d0825de22fbd956,40,46),(0x3317883dc35f155bdaf9f,40,54),(0x2c68c2f5a602303cdd9390,41,46),(0x181f20d8e20c3f547bc55c,41,51),(0x23a30b337dd523725e47f8,41,54),(0xe52acc9bf71c9859af12,42,43),(0xc4a5bc69ffc0d315afc3c,42,48),(0x34ab278ae51fbccd256a4,42,51),(0x17d6b286efdf8f1dead924,42,53),(0xab3100dc20e28ee5d253,43,43),(0x688c0fc6d6238fe8ce02b,43,48)]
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
theorem conclusion : AffineWireTree.Solves t6004 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6004

namespace W113Vega13.C08.N6005
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6005
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6005.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4266e365a3fd1ded7010e,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x612488cbea96ae897f268,0x110201010001,[.raw 2 0x35fddfd 30 0x1934012b01261907053305320530052f0a2e052d021902180414020e0f15]⟩,⟨2,0x35354b864114b50971fc,0x111021000011,[.raw 2 0x357dff5 28 0x12f0201963002932e0b2b06260a1f321e0a193c180a0f320d03c215]⟩,⟨2,0x65a224f65bb9367973fe,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x257064336ec0d8b2742ce,0x1000120101100,[.raw 2 0x1fdf75f 31 0x12e02053305320a30322f012b05270820021e021d02190a18020e0c0d321b]⟩,⟨2,0x8e8003408af00b3394924,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0x12ab9b4e1b5536d2a7a32,0x1001010101112,[.raw 2 0x1f77757 26 0x53305320a2e052d021a02190416020e0f111934012b01261907]⟩,⟨2,0xa7564fb8bd4ea945ab8,0x1001010111102,[.raw 2 0x1f7755f 23 0x1933192f322e042b012a0326141a14160a116413013402]⟩,⟨2,0x5f65100439c44ea20ac4,0x1001210111100,[.raw 2 0x1f7755f 26 0x12a01290128032614210a1f1e1a66180a140a13029815013402]⟩,⟨2,0x37eefc933768514140f4,0x1000100111102,[.raw 2 0x1fdf55f 31 0x3f43402c53004bf2e2e2b032a0d261e2101e6161e1201c811078415012f02]⟩,⟨2,0x19e612aeaa6ecae2e1cb2,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x9f389e8c573ab5ccfd0e,0x1011010100112,[.raw 2 0x1d777d7 38 0x19320d2b012a0129012604a6220a1a0a1678157814780e04f11719341933192e012b0126190b]⟩,⟨2,0x1b5ebf5ef598922205b56,0x100101011002,[.raw 2 0x37ddd7f 38 0x19341933192e012b0126190b19320d2b012a0129012604a6220a1a0a1678157814780e04f117]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6005.length) := [(0xb8d80e8d223df37ef3ef4,12,13),(0x3f2d38674cd4043fcc414,12,38),(0x30f0870358004ac12530e,12,43),(0x2a07b1782353a22f49874,13,16),(0x2cc5374b68885d9c3138,13,18),(0x22045c708824a95d88fd0,13,35),(0xc9640faae54b00e159a,13,40),(0x427c75998daf2f4f0b86,13,43),(0x201ae4ab1bff02ece3aec,13,46),(0x4696f98b51e875b00d6ac,14,14),(0x641002346ce8772aa130,14,16),(0x16578b9513223c20da62c,14,18),(0x385e7d4ac0626a5a156d0,14,22),(0x3629b2e067f3a05bbb04,14,30),(0x7e80775538a325681808,14,31),(0x1e6d989ef132774750396c,14,35),(0x46b09cec16e25a79d74c,14,40),(0x2465a126f89cf8b5d79c0,14,51),(0x3dab211401504b3b5f46,15,43),(0x13b303cb014fee3f0169b8,15,46),(0x3689b1beb0f0b1149dad4,16,32),(0x3772e89b0e6e1c285e166,16,48),(0x4142d3697ae74bec82eb4,16,51),(0x20d6371f9560a1904d600,17,25),(0x2621351c74ee15cd6cdac,17,29),(0x4ce4b08cb96a1ffa2577c,17,48),(0x2bb681b82e0142e5d18f8,18,32),(0xa02d2ef9dced610ebd08,18,43),(0xfba52867ba8fab25a36,18,51),(0x4abb180c274427d8c9974,19,48),(0x1c7d012a90ea48bd35b9c,20,32),(0x62bc99def880fa09d8260,20,46),(0x8efe61caafc14c007807e,20,52),(0x641002346ce8772aa130,21,21),(0x23cf9f6c3d7a63ead752,21,42),(0x109e258098bee249ced2e,21,45),(0x1aa4a133e70377c06359a,21,47),(0x132360d4985f55d95554,21,52),(0xdf247be0803536b1304,22,25),(0xbf62cec420abfa8cd13e,22,52),(0x97c37dab73dfbdaf990d0,24,24),(0x54861606cf47e7efc80c4,24,25),(0x4a8eba1f8ed028518b944,24,29),(0x80238537d8580207cd204,24,32),(0x198d55b5a13643a9c34a,25,43),(0xfa280583104529ea92f8,25,50),(0xf391c5d0c3ceac359a908,26,35),(0x8f7f69ae081ebe8020ac6,26,51),(0x11780f1f584e22b0b503c,27,32),(0x25cae41307ebe9f3282a4,27,46),(0x9039cb4a2350a71768044,27,52),(0x51bac6824b1fa62609d94,29,45),(0x414ca03a138068c13a3ba,30,46),(0x24965367d16657aed7358,30,48),(0xae560435249a6ae47131c,31,35),(0x4ec51700aa1fe86093970,32,33),(0x963fd1fe5987d54a2b6a,32,40),(0xd706e78326b9b0143356,32,42),(0x7eee7e32f28655e263fe,32,43),(0xcbb24b7e4f92ece945294,33,46),(0x2a0759643baa7ee3c9716,33,48),(0xd3d4bb845f74f5516672a,33,51),(0x1efdc39a67c6d5017bb2c,35,38),(0x16d4bda650dd0518d5db4,35,40),(0x254d13b14c4e7df6886f8,35,41),(0x158ba2c6d2ebd7e199,38,43),(0x3a02d26031fc49901f744,38,46),(0x239239c50a759ee029d84,38,51),(0x1d2c5baedd0b16d34fab2,38,52),(0x3c343a21247b561b185,40,43),(0x77d7974bf31db4d8ba47,40,49),(0xb2c7cd6258e7eea2613b,40,51),(0xdbd922072eddb5b0ec76,41,46),(0xefa491f85168566ff5cf,41,51),(0x4a32c5e602a22b15470a,42,51),(0xcc6fea7df138e081ecc,43,43),(0x1458d65bc4f18d363d7e8,43,46),(0x254048d332daf81c4c18c,43,52),(0x2424448cac350fb9cacb5,48,48)]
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
theorem conclusion : AffineWireTree.Solves t6005 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6005

namespace W113Vega13.C08.N6010
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6010
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6010.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3044f8bb0a2086f80,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3501963002932e0b2b06260a1f321e0a193c183c0f04bf15012f02]⟩,⟨2,0x2afffd1998de44a08,0x120100111100,[.raw 2 0x37df55f 11 0x1932012b01261907013702]⟩,⟨2,0x6c3af07928cde090,0x111021000011,[.raw 2 0x357dff5 28 0x12f027d3501963002932e0b2b06260a1f321e0a193c183c0f04bf15]⟩,⟨2,0xd80ac883ecf8fea0,0x1021011000011,[.raw 2 0x1f75ff5 11 0x137021932012b01261907]⟩,⟨2,0x12fd8f26d05139f48,0x1001010120100,[.raw 2 0x1f777df 8 0x136020131022404]⟩,⟨2,0x981381ad4b148a68,0x1002010111100,[.raw 2 0x1ff755f 10 0x1340201370132012d06]⟩,⟨2,0x1175eb27aa3f76498,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x1b1de98dcf42bf330,0x110201011011,[.raw 2 0x35fdd75 16 0x131022404013701360132012e012d0a]⟩,⟨2,0x2b8b673054cfc180,0x1001021010011,[.raw 2 0x1f7ddf5 15 0x135021932192f192e012b0126190b]⟩,⟨2,0x8dc3fdfff9fadcc0,0x1001011020011,[.raw 2 0x1f75ff5 11 0x135021932012b01261907]⟩,⟨2,0x1281c6be9dd3d6f8,0x111001210011,[.raw 2 0x357ddf5 19 0x1931012a012978230a20181d0a1a550f012e02]⟩,⟨2,0xb209e7737e73d440,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3401962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,0x8d65bddddfe933b0,0x100100111102,[.raw 2 0x37df55f 32 0x643403a93202932f02c52e322c222b042a281f1412018211640b03db17013702]⟩,⟨2,0x249a30e621bd86100,0x1010010200111,[.raw 2 0x1df7fd5 30 0x50373c33643214303c2e072b14277823101906150e10280e01af19012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6010.length) := [(0x126c77e1fb2ad5f4a0,2,55),(0x624eeb7cb78344c88,3,13),(0x3ec3d5e7af4fbbd3c0,11,11),(0x355cde6dd28f4070,12,14),(0x140bb9083cf4fc2058,12,49),(0x3d9170746315dfb70,12,53),(0x5ce4f633f5876b3e4,13,49),(0x17db9448ae3d15110,14,14),(0x3534f960f81eea580,14,35),(0x712185a679c5bd80,14,48),(0xe17e48bd053a0,15,43),(0x592fce658612bff90,15,46),(0x695a1fc396e2a738,16,43),(0x360c45fd9dabb4bf8,16,48),(0x43731b1f118815588,16,49),(0x129c2656272f5ad8,17,45),(0xc97793c3c06f4678,17,48),(0x465c8233e79a6ac90,19,48),(0x2279bb62b4fd7866,20,43),(0x5efeab2f40e93bda0,21,35),(0x1b44759987152d874,21,50),(0x1186bf45270ef0718,21,55),(0xccd7b9fedf6f94dc,23,50),(0x21a513fddfc3045a8,24,44),(0x2d0d6469c286f2b38,25,50),(0xac36fa89b6c9e28,25,54),(0x2e51a7f40203cac8,26,43),(0x1031b2c426a5a09d4c,26,46),(0x4b02d306e71efd6b0,27,35),(0x4d2a9049c81955a40,27,46),(0xb5cf8db9c7d17b78,27,55),(0x243537248a531402c,28,46),(0x74809d0519e136460,29,46),(0x637aad0e03e11620,30,35),(0x245c5929afe69602,30,43),(0x1586f7b1edbf03280,30,46),(0x13d12cf8741183a88,30,54),(0x2a0487f45b761b0e0,31,35),(0xae2a317cbe089df24,31,50),(0x8d703e9cc286f6b90,31,55),(0x9ffdb88a6a195000,32,32),(0x4fbf860976400564,32,43),(0x3d41f4dcda470f420,32,44),(0x5ab24ac514f484eb0,32,45),(0x18a194192067e8a00,32,46),(0x251b306b3208d0190,32,48),(0x179ca78ef53148b14,32,50),(0xae48110eaf2cf6530,33,35),(0xa153dec7194c394d0,33,45),(0x3fc47849d5740acac,33,46),(0x5c230e962ab9e4fb8,33,50),(0x109bf16ab1aa59d8,35,42),(0xa2a48ef3c92fe6b0,35,51),(0x19e85751de8c34358,36,54),(0x1c2880f2c2796a6c8,38,46),(0xcbf7650dd73beada,38,50),(0x79a4eba6196a3b9,39,43),(0xee341e490d2293efe,39,50),(0x36efdbc6c122519f8,39,55),(0x8953d1e17eaab78,40,43),(0x5692a00683b8324,41,43),(0xa811ba86767f43b,43,43),(0x7181fe739134e594,43,44),(0xb2057048163d21f2,43,48),(0x6b6c71ef9f2ae7b0,43,49),(0x119891fff635b73c2c,44,44),(0x145715601c6fee374,44,52),(0x14527e823e32a9fc90,44,54),(0x62bdd76791dca1810,45,45),(0x113780bba259d09b7c,45,55),(0x1733e1bce13c6a6a6,46,49),(0x5f1293ec0cb5830c8,47,54),(0x4a4f6e964b12ca9a8,47,55),(0xae006d77705d89d8,48,48),(0x2dc150f35317c21f8,48,51),(0x83e3e6c36ac8bccc4,49,49),(0xecc004528c41991c,50,51),(0x300cf715d1b239698,50,55)]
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
theorem conclusion : AffineWireTree.Solves t6010 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6010

namespace W113Vega13.C08.N6011
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6011
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6011.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x452a2,0x200100111100,[.raw 2 0x3fdf55f 8 0x13702012f020c04]⟩,⟨2,12572,0x1200100111100,[.raw 2 0x1fdf55f 8 0x137020c04012f02]⟩,⟨2,10805,0x1010210101100,[.raw 2 0x1df775f 12 0x12e020a040130012f012d06]⟩,⟨2,0x25b3f,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,27028,0x101201010011,[.raw 2 0x377ddf5 12 0x130012f012d06012e020a04]⟩,⟨2,0x2ec5f,0x1001010120100,[.raw 2 0x1f777df 8 0x136020131022404]⟩,⟨2,0x1b822,0x100100121100,[.raw 2 0x37df75f 8 0x137020135020a04]⟩,⟨2,20251,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3401962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,97848,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,4133,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12f020c04013702]⟩,⟨2,7716,0x121001011011,[.raw 2 0x377dd75 6 0x13102013302]⟩,⟨2,77661,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6011.length) := [(1757,0,0),(4878,0,1),(3004,0,2),(4923,0,3),(6688,0,4),(4703,0,5),(5295,0,6),(6451,0,7),(4724,0,8),(6461,0,9),(4122,0,10),(4165,0,11),(6520,0,12),(2970,1,1),(6513,1,2),(5148,1,3),(3703,1,4),(4880,1,5),(4942,1,6),(4337,1,7),(5065,1,8),(4419,1,9),(5757,1,10),(5870,1,11),(4646,1,12),(1817,2,2),(5042,2,3),(5841,2,4),(3745,2,5),(4642,2,6),(6648,2,7),(4956,2,8),(4963,2,9),(6082,2,10),(4704,2,11),(6844,2,12),(0x2a5c01,2,35),(2521,3,3),(4849,3,4),(4962,3,5),(5076,3,6),(5083,3,7),(4965,3,8),(4876,3,9),(5250,3,10),(4990,3,11),(4889,3,12),(1933,4,4),(6371,4,5),(5641,4,6),(4410,4,7),(4374,4,8),(5403,4,9),(3957,4,10),(4999,4,11),(3566,4,12),(2224,5,5),(4282,5,6),(5390,5,7),(5294,5,8),(4427,5,9),(5176,5,10),(4390,5,11),(5340,5,12),(1962,6,6),(4499,6,7),(5845,6,8),(0xf9cca,6,9),(5974,6,10),(4992,6,11),(4729,6,12),(0x19aa3c,6,35),(0xac7e6,6,44),(0x1542cb,6,47),(0x11e502,6,50),(0x4e131,6,52),(0x82beb,6,54),(1269,7,7),(5927,7,8),(4194,7,9),(4646,7,10),(5697,7,11),(3493,7,12),(2102,8,8),(5644,8,9),(4949,8,10),(4903,8,11),(5135,8,12),(1202,9,9),(6077,9,10),(5092,9,11),(3989,9,12),(0x82f78,9,45),(24956,9,53),(2454,10,10),(5606,10,11),(5232,10,12),(2481,11,11),(5885,11,12),(1935,12,12),(96433,12,43),(0x2c739c,12,46),(0xb79ed,12,48),(0x352516,12,49),(0x465ddb,12,53),(0x5c479,12,55),(0x3e81c,14,47),(2904,14,49),(0x89563,15,46),(0x6dcd2,16,46),(51864,17,29),(0x4feeb,17,45),(0xa66d9,17,46),(88053,18,32),(8749,18,43),(0x29ca7,18,49),(44968,19,46),(0x42598,20,35),(54550,20,48),(53099,20,49),(0x31b85,20,53),(0x7411e,21,45),(0xc426a,21,46),(5698,21,47),(72835,22,45),(0x35d48,22,53),(15182,24,35),(0x6b453,26,46),(0x2cf19,28,49),(0x3d12c,29,32),(5876,29,43),(0x7da8a,29,48),(37894,29,49),(0x1bdbd,29,52),(0xbdd98,32,35),(0x1904f,32,45),(0x12cb38,32,46),(84829,32,47),(0xf02c3,33,35),(0x1accd,35,39),(64189,35,43),(0x298fa8,35,48),(0x13fb13,35,52),(0x24f383,35,54),(0x9a4cf,37,49),(9857,40,49),(48457,43,44),(22465,43,45),(28826,43,47),(66481,44,48),(0x2a36c,46,48),(0x1605ee,46,54),(0x75ac7,47,48),(0x6d13c,47,49),(0x2d0ec,47,53),(0x146b10,47,54),(0x3ce5e,49,49),(0x463ad,50,53),(74433,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1185,![18,-25,-8,-14,31,-1,-18,-13,-1,14,-40,-4,13]),(537,![6,0,-13,0,-3,33,3,-15,20,29,-22,-28,-40]),(544,![37,-3,38,0,-40,10,-4,-21,-3,-32,18,15,-33]),(259,![16,-40,-1,0,19,-8,2,-27,19,-2,-13,11,11]),(21649,![3,-3,-2,0,0,-1,1,4,-3,0,-1,-1,-1]),(413,![15,2,31,0,-11,6,16,-35,5,40,-31,-6,18]),(20047,![1,2,4,0,-2,-2,0,0,-2,-3,1,2,1]),(57,![14,-24,36,0,-12,18,17,-40,4,26,-36,21,-12]),(1422,![4,-28,-40,0,31,19,3,8,5,17,-26,-31,-21]),(281,![18,-16,-1,0,31,-19,-36,-40,34,-37,5,7,-3])]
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
theorem conclusion : AffineWireTree.Solves t6011 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6011

namespace W113Vega13.C08.N6013
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6013
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6013.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1810ed881019560,0x1200100111100,[.raw 2 0x1fdf55f 29 0x50371e3428322330232e1e2d022b0e20021e04180411200e7819012f02]⟩,⟨2,0x1d9bc8fbfcda258,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3401962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,0xa161c81ffcee74,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x1d94b08b6233e0,0x211011000011,[.raw 2 0x3d75ff5 29 0x12f0250371e3428322330232e1e2d022b0e20021e04180411200e7819]⟩,⟨2,0x8cb02ff4e2b04c,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3501963002932e0b2b06260a1f321e0a193c183c0f04bf15012f02]⟩,⟨2,0x14852c35c2d8334,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13402012f022404]⟩,⟨2,0x1a0a8c10f4458c,0x211011000111,[.raw 2 0x3d75fd5 8 0x12f020204013702]⟩,⟨2,0xb5e6ba7ff2dc4,0x1010010101112,[.raw 2 0x1df7757 29 0x3c36193414331930282e022b1927502302201016100e0c0d5519012d02]⟩,⟨2,0x215f6b2de28d6c,0x1010011200011,[.raw 2 0x1df5ff5 16 0x1360135013302230801340132012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6013.length) := [(0x4b6d00854b23ea4,2,45),(0x5174745bfc90e88,3,32),(0x17897be3cdb5450,6,21),(0x257523320061c20,6,22),(0x317f6c0adcca2c0,6,29),(0x4bd687022eeb6a2,6,45),(0x97f4c3c28f7290,9,25),(0x33ff0affa2dcde0,9,29),(0x3e249a64f736b38,9,48),(0x22b1479032fbc74,10,46),(0x81119d8b94b8830,12,32),(0x15b2b10900cc24,12,43),(0x34ee89b9eaa18dc,12,48),(0x50242d518314390,12,53),(0xf07aa3219dc8a,13,46),(0x1bca2d371e95f98,14,14),(0x86325cfcde3548,14,32),(0x2708c40c710e94,14,43),(0x27381774ac295f8,14,46),(0x3e3d712a74d07e2,14,54),(0x298fc76da2af574,14,55),(0x6cf39984fa84818,15,35),(0x340af3f21a3b5b2,15,54),(0x1dbabb0706296ee,16,54),(0x97a70ed093dfc8,17,32),(0x13f4f43252d1c00,17,35),(0x17b21a50971af74,17,53),(0x3238e00cd117d94,17,55),(0x141315822801e28,18,35),(0xc297ded1b1479c,18,53),(0x415e460fc8a1a50,20,35),(0x960c81f27a9b0a0,20,46),(0x5fb1715b94c860,21,21),(0x293ec41bb10bda8,21,35),(0x41ba9144e99874,21,44),(0x2e52762c0be3340,21,45),(0x31b45936f566114,21,48),(0x21c6ba02c0d0768,22,35),(0x1acc1dc8b64780,22,43),(0xef6eb55e89bbac,22,46),(0x357e36eab4e0e50,22,48),(0x296214b05333c90,22,53),(0x3d2b7206927314a,22,54),(0x31f89025f72f56c,25,49),(0x9d37b7bb26fa28,26,35),(0x18c5b70ef71e87a,27,54),(0x11d7b1341632b6a,29,54),(0x2ce8b1d609ea0a,31,54),(0x660ac2fb19cc4,32,38),(0x8a1c45aef2f14e,32,46),(0x27a9a86dc76cac6,32,54),(0x2c364dd2a5d5ae8,32,55),(0x9e68707836bca90,33,35),(0x2fdba192c164da6,33,54),(0x4a951ec1520b28,35,38),(0x1d3078cc6ff5a0,35,41),(0x6c3453c61280a0,35,42),(0x4f104e6a854610,35,43),(0x5abe3175511c0,38,43),(0xff1ae773c07ea,38,53),(0x11a0d3ef5c4fd51d,39,45),(0x4123d8d592e7144,39,54),(0x109d4c21c70ea,40,43),(0x2093ae155806c,43,43),(0x38e300338f440f,43,45),(0x91a652eb681def,43,46),(0x1a81db5cb00bf2,43,54),(0xa803a2d8c06364,43,55),(0xbeeeed1d3cdb27d,45,45),(0x75dcf1589a9b5cd,45,48),(0x5ebdce9d36cbdf9,45,49),(0x71d5b17483b1837,45,53),(0x397619d4c35c7f9,46,51),(0x171c29ece4b8870,47,47),(0x20bf175c0d3a8bc,47,49),(0x36b21a2f62eb05c,47,52),(0x58d1b64795880c8,48,55),(0x8b5c255f49d3788,49,53),(0x284ee7a6b14587e,49,55),(0x22795d7060d7446,51,52),(0x27ce286615b2cfc,52,53),(0x790f4ab620c0f54,53,55),(0x5054ab4d727e95e,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t6013 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6013

namespace W113Vega13.C08.N6015
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6015
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6015.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x3aff74f3c810093eb0,0x111021000011,[.raw 2 0x357dff5 28 0x12f027d3501963002932e0b2b06260a1f321e0a193c183c0f04bf15]⟩,⟨2,0x4810ff9357411f0b60,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x62666e15f2d6478b6c,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3501963002932e0b2b06260a1f321e0a193c183c0f04bf15012f02]⟩,⟨2,0x1b9ccd7a71f30156d4,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x2541e13a4b2812c8ac,0x110101021100,[.raw 2 0x35ddf5f 8 0x138020135022204]⟩,⟨2,0x736a38b63b4be6610,0x1010010101112,[.raw 2 0x1df7757 38 0x19b3801e63601c8355a332d3001b92e0d2b2d27048823019a160e155e102a0e04ab1b012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6015.length) := [(0xb84e63e73f97206f74,9,55),(0x9a8ac66c629c91da28,12,13),(0x4b794c2ef798c192e0,12,14),(0xb3fd9cbc2b1ea90e8,12,43),(0x121f065cf5d706ba48e,12,56),(0x13f5c27b55b974c90c0,13,35),(0x64f8c30ec7bd611ac,13,43),(0x2f2c4b6bcc023536b8,13,54),(0x2242d8f71d1ed712c8,14,14),(0x49e9eb008ea51b7b98,14,35),(0x57a4905682ea36704,14,50),(0xf97b717260fa22c324,14,54),(0x2868ccf39cfc03db5e,14,56),(0x37e5e3f3923c2cf88,15,43),(0x586a02701c4bad46d8,15,46),(0x2b58ed1424877c9c88,15,54),(0x1d9ab7b4a24d9394,15,56),(0x7fc02c14a23f92edb8,16,35),(0x21c43f176551c13778,17,17),(0x2592897848da3b3abc,17,45),(0xeb4219d9ffd67c734,17,49),(0x4488de34b14ab0834,18,43),(0x2f860df781646c31d0,18,48),(0x30aa091e61d350afa0,18,49),(0xa78501f4bf4200788,20,35),(0x331b0216a991671cd0,20,45),(0x113889c0f38d2c8b088,20,46),(0x955883e95fad852a4c,20,48),(0x7c9cc517b1dd39ca80,20,53),(0x4a11926b8449cc8cac,20,55),(0x1ed29d59aa09f539e4,20,56),(0x944878034a60dba774,21,45),(0xb1c6fb54e91efd9b4,21,49),(0x326f616d3e95dd7590,22,35),(0xc8599ceba57f193f0,22,48),(0x8b800ec78dbea74ae4,22,55),(0x223263a63f07ceb93c,22,56),(0x9a0967faef9c90474,24,43),(0x8846121e8170fb54c8,24,44),(0x361c383b064d8fd2c,24,45),(0x18ace0a4f86af6b320,24,46),(0x34467552ade2ee9a30,25,44),(0x13017a144e17cae470,25,49),(0x560239d8bbe2e42df8,26,35),(0x36368477d38b64e34,26,45),(0x410e1218aab23d0d2,26,54),(0x3c5ff06cfebb8202fe,27,54),(0xb0ce7ba46e3230e18,28,45),(0x2cc3e9e23b9b4f4d98,28,48),(0x76b1b8d36390cd10a6,28,54),(0x56fcfa80d2dd3fac80,29,44),(0x8c5534412ee6739350,29,45),(0x4b95031d23ed5e20ec,29,46),(0x5eab6a4deb08eca3f0,29,48),(0x4515e22173bce7c3f2,30,54),(0x6f266928a4467abbd0,31,35),(0x61f57b23b0e3775a8,31,50),(0xc02d88664991fa39dc,33,50),(0x1b4ffd755bc90954b8,35,40),(0x2de55e26becde4c25c,35,42),(0x2417f4ea11a8cf3f62,38,46),(0x126c80afac04d10baf,38,54),(0x5a94960b606976304,38,56),(0x41329e625346e4e7,40,43),(0x4ad35424eca97f76f,40,48),(0x2f5df2ba9d48ec2,40,53),(0x45da09c97fb095371,40,56),(0x9d98bc90f50afb1fc,41,46),(0x2a97d74348fd2c33a,41,54),(0x309bcf1fdaeacb45a,42,48),(0x391f4f090e12ba1d,43,43),(0x507c7885ce7ad337e,43,44),(0xd2cecaa199de3e02c,43,45),(0x24be8f6fde3cf475b6,43,46),(0x130bf22436dbf7e8d7,43,48),(0x13bacf18c4f9aec65c,43,54),(0xb60676ff2761bfedf,43,56),(0x3a26aa6427cb2134c,44,44),(0x1675d09a190b8431732,45,55),(0x175c1f9df08401bf828,46,50),(0x2ab99f2a9c5e3657fb,47,54),(0x96f3952afa17ac4016,49,49),(0x6049fb2f9373bfa1d6,50,54),(0xf4e5b3d93a38aa624,50,55),(0x1bbdea1cb54195666cc,51,56),(0xf4e5b3d93a38aa624,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t6015 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6015

namespace W113Vega13.C08.N6016
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6016
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6016.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2484d3e7178fa858150,0x111021000011,[.raw 2 0x357dff5 28 0x12f027d3501963002932e0b2b06260a1f321e0a193c183c0f04bf15]⟩,⟨2,0xf22bc9c3c0308f90fa,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x6d081439e22be76c26,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x242408aadfc63838ea6,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3501963002932e0b2b06260a1f321e0a193c183c0f04bf15012f02]⟩,⟨2,0x1d197f214b98a5f3f54,0x110101011002,[.raw 2 0x35ddd7f 13 0x1936012b012619070138020204]⟩,⟨2,0xc28967b7ba8a733a2c,0x1001010100112,[.raw 2 0x1f777d7 13 0x1380202041936012b01261907]⟩,⟨2,0x9b36c0b0a15117f18a,0x1001011020011,[.raw 2 0x1f75ff5 11 0x135021932012b01261907]⟩,⟨2,0x76779c081f94b1443c,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x1b5caf6e5257992292,0x1001021010011,[.raw 2 0x1f7ddf5 15 0x135021932192f192e012b0126190b]⟩,⟨2,0x4fa1f9a6c7037437f4,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a022903261e2166200a1e141a0a160a12029813013802]⟩,⟨2,0x8f81422958fe3dc8e,0x1010010101112,[.raw 2 0x1df7757 29 0x3c36193414331930282e022b1927502302201016100e0c0d5519012d02]⟩,⟨2,0x283858fc746e49b622,0x1001010200011,[.raw 2 0x1f77ff5 24 0x13802012a022903261e2166200a1e141a0a160a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6016.length) := [(0x45845599f1c0b22c754,12,13),(0x12f5de273f54fb67064,12,43),(0x2d2ac5750319b9c7198,14,14),(0x10957a99adc21c95a3bc,14,35),(0x46a9218cac859a6add2,14,46),(0x2369291cc1f79bd3e70,14,48),(0x13dcafb087e7651d7d4,14,50),(0x23a3e435fdb27064918,14,54),(0x16458fb4f3d20da466,15,43),(0x1aff5be884a10c102c6,15,46),(0x531e43bb197fcc2108,15,48),(0x3eb8eafb7a3da6a25d0,15,54),(0x12c78ffed6f986b22b8,16,35),(0x190e1588fd8cd59056,16,43),(0x7fb0e3443dbeb09310,17,25),(0x285775291536afaac3c,17,29),(0x19856003703e3998e3c,17,32),(0x11f1b5dcc179f7600f4,17,44),(0xe0a1555774e98d404a,17,45),(0x135bab1c3ff8731efc2,17,48),(0x28eeb3df22a1f2d69dc,19,35),(0x7c7bc9295f92291155c,20,46),(0x24c053dac3bb36d37c4,20,48),(0x21514b8436f55c63086,20,53),(0xdeeaa4952e41ecf5d6,20,54),(0x10680817289715d824,20,55),(0x1d3ed02d122b7aab5d4,21,45),(0xdb7dc32c75b0a5fdbc,22,32),(0x1339d72a8e9ef229c20,22,46),(0x157ff8a52771126bb6,22,55),(0x12ce59c4012e64aa8c,24,43),(0x1f364b77c6d93430030,24,48),(0x287594bb41fe1f8f3f2,24,52),(0x95a9c6e1eb9b83b5c0,25,45),(0x9a146f4515cc31db26,25,50),(0x18a1e78fd7265f4794e,25,52),(0x140805f30dbb26a8ff8,25,56),(0x24aba52dbed04b10edc,26,35),(0x1e666efef8aedf993ca,26,48),(0xeb7fee9638317feda0,27,48),(0xfd9c0aad14c797076c,29,32),(0x7bb91b770a068cf4a,29,43),(0x268099f57859c1f45d2,29,45),(0x574f335b6499ed50f70,29,46),(0x2208958ed944734bc6e,29,48),(0x2960c126e3ae8a06bd8,29,53),(0x40edb5da6ee42fdec10,29,54),(0x4117e671c57c294916c,29,55),(0x261dc5aaaf51331ea2c,30,35),(0xcfe44973faff6c86a,30,56),(0x21d1f82a67307f6342,31,50),(0x15bef355b4786f7062a,31,54),(0x43044a6274d6c30c942,32,51),(0x190d4929e04cd77d684,32,56),(0x24c5942ec14a14facc2,33,54),(0xddcc991a605d5794ac,35,42),(0x13d814ce6bfa100d1e2,38,46),(0x17a54c13a6690f820f,38,48),(0x7c3ecd52167c810aac,38,54),(0x108cf9700f69c5021,40,43),(0x5dde8ece925485ac20,40,49),(0x1154d29a03c1add87b,42,48),(0x447d1e4f1ee66cf9e,43,43),(0x6b0514dca065862b32,43,44),(0x10052622e72ee93e7de,43,46),(0x498a463fc217539f55,43,48),(0x44ca5af0177a771c8,43,50),(0x1964a21a7ec636d448,43,56),(0xa21c57f98159d14828,44,52),(0xb06645a3807fb94849,45,45),(0x68bf5b6bb698be61e0c,45,55),(0x4cfa1c37d96ceb25a5e,46,50),(0x1876cb3a73be6568c0,48,50),(0x4e55947577ff07b023f,49,49),(0x1092df93f363b513e8e,49,54),(0x2380a8f635ca6f3fb99,50,53),(0x5eaf9a16700ee943572,50,54),(0x21d6b122f1167aab91b,53,56),(0x50f443673186c6acf99,55,55),(0x84d071377f5ba44b523,55,56)]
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
theorem conclusion : AffineWireTree.Solves t6016 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6016

namespace W113Vega13.C08.N6022
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6022
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6022.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xcf46dea,0x1200100111000,[.raw 2 0x1fdf57f 8 0x13802012f020204]⟩,⟨2,0x8a02cb,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0xeaf5109,0x1200100111100,[.raw 2 0x1fdf55f 23 0x283814361435142e012b08210a110210080e4113012f02]⟩,⟨2,0x352aa4f,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x23b982,0x1010210100100,[.raw 2 0x1df77df 12 0x133020131012e012d020108]⟩,⟨2,0x981e3a9,0x1010210100110,[.raw 2 0x1df77d7 12 0x1330201040131012e012d06]⟩,⟨2,0xc0b324,0x110101020101,[.raw 2 0x35ddfdd 26 0x1963301962d072b012a012646213c203c0e02c511013a020104]⟩,⟨2,0x414222c,0x110101020111,[.raw 2 0x35ddfd5 36 0x2c53701c8361a2b082a032902c0215020321e01b41d501b01821001820e09e219013a02]⟩,⟨2,0xf19f3c,0x110101200111,[.raw 2 0x35ddfd5 27 0x193732351932192f012b012a0a210a1f0a190a150a134b17013a02]⟩,⟨2,0x11a9c1f,0x110121000111,[.raw 2 0x35ddfd5 24 0x7d37642f062b01293c1f0a1e3c1b32100a0e02ac13013a02]⟩,⟨2,0x8efe2d6,0x1001010121000,[.raw 2 0x1f7777f 36 0x13a0202c53701c8361a2b082a032902c0215020321e01b41d501b01821001820e09e219]⟩,⟨2,0x2a3cd48,0x1001010211000,[.raw 2 0x1f77d7f 27 0x13a02193732351932192f012b012a0a210a1f0a190a150a134b17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6022.length) := [(0x71363,0,0),(0xe26a2,0,1),(0xe263c,0,2),(0xe262b,0,3),(0xe26d5,0,4),(0xe2665,0,5),(0xe26ec,0,6),(0xe2654,0,7),(0xe268b,0,8),(0xe26b9,0,9),(0xe2673,0,10),(0xe26db,0,11),(0xe2669,0,12),(0x71367,1,1),(0xe26ba,1,2),(0xe2673,1,3),(0xe266c,1,4),(0xe2683,1,5),(0xe26ab,1,6),(0xe2694,1,7),(0xe2680,1,8),(0xe266f,1,9),(0xe26d3,1,10),(0xe26a8,1,11),(0xe2685,1,12),(0x1d019e7,1,22),(0x4b501c04,1,39),(0x71363,2,2),(0xe26b1,2,3),(0xe2655,2,4),(0xe26d6,2,5),(0xe268e,2,6),(0xe26c6,2,7),(0xe26b6,2,8),(0xe2717,2,9),(0xe2669,2,10),(0xe2677,2,11),(0xe2657,2,12),(0x71366,3,3),(0xe263c,3,4),(0xe26aa,3,5),(0xe267f,3,6),(0xe269b,3,7),(0xe2690,3,8),(0xe26b0,3,9),(0xe268e,3,10),(0xe2680,3,11),(0xe2688,3,12),(0x38e30d9ff,3,35),(0x455a715,3,43),(0x71386,4,4),(0xe2632,4,5),(0xe2697,4,6),(0xe2655,4,7),(0xe2666,4,8),(0xe2646,4,9),(0xe2684,4,10),(0xe26b6,4,11),(0xe267c,4,12),(0x71357,5,5),(0xe2695,5,6),(0xe26ac,5,7),(0xe2699,5,8),(0xe26d6,5,9),(0xe264a,5,10),(0xe2670,5,11),(0xe2655,5,12),(0x71349,6,6),(0xe2672,6,7),(0xe26a7,6,8),(0xe26a3,6,9),(0xe26a3,6,10),(0xe268f,6,11),(0xe2641,6,12),(0x810491a,6,43),(0x71359,7,7),(0xe2688,7,8),(0xe2657,7,9),(0xe26bb,7,10),(0xe2683,7,11),(0xe26cd,7,12),(0x71356,8,8),(0xe26ca,8,9),(0xe268e,8,10),(0xe268e,8,11),(0xe2645,8,12),(0x713ba,9,9),(0xe25ea,9,10),(0xe261e,9,11),(0xe25c6,9,12),(0x7139a,10,10),(0xe26ec,10,11),(0xe270e,10,12),(0x7135e,11,11),(0xe26b4,11,12),(0x713cc,12,12),(0x1558d8ec9,12,48),(0x1d45ffd9,12,49),(0xb3d72ce,13,49),(0x67ffa8c0,14,35),(0xac664ce,14,49),(0xd6616,14,56),(0x9730b8c,15,46),(0x5e266de,15,49),(0x1c0881f6,17,53),(0x28d50568,18,46),(0x132b673b,18,49),(0x6636b65,19,55),(0x22e8d93,21,45),(0x6584738,21,55),(0x17b83fb,22,43),(0x696c5,22,44),(0xd98c5be,22,45),(0xcc5e416,22,47),(0x110a79,22,50),(0xae7e29d,22,55),(0xc85008b,23,53),(0x220264bd,23,58),(0x13b47443,24,53),(0x497b826,25,33),(0x1b3f4ca,25,43),(0xf975ff0,25,45),(0xe74159d,25,53),(0x2ae95c9c,25,55),(0x1f533397,25,58),(0x1549d358,26,46),(0x3a1cda4,27,53),(0x9f73990,28,53),(0x1fe43402,28,55),(0x2827602,28,58),(0x36259906,29,33),(0x82290949,29,35),(0x546d3a2a,29,45),(0x26930166,29,53),(0x6fd4864,29,55),(0x4b30a15a,29,58),(0x16f2ae54,30,46),(0xe2f06ef,30,55),(0x1304d3dc,31,46),(0x30cf10c1,31,49),(0x281f4bd,31,55),(0x486393c3,32,46),(0x1752a87e,32,49),(0x9859518,32,53),(0x17c8bae0,33,46),(0x274ec41,35,43),(0x63a3df04,35,48),(0x12874f431,35,56),(0x1cd98254,39,39),(0xbbe3ae7e,39,47),(0x44ea846b,39,50),(0x1d3c2253,39,58),(0x22b39fd,41,58),(0x1e1b5c6,43,46),(0x65752f1,43,53),(0x2ed375a,43,56),(0x681ba5e,45,45),(0x2898c0fd,45,46),(0x6121fd04,45,47),(0x107b3dc9,45,53),(0x25f259c2,46,56),(0x179a4fe0,47,55),(0x12357c0e,48,48),(0xc97c375,48,51),(0x1057c1ce,48,57),(0xe7344f4,48,58),(0x3e7b8e86,50,55),(0x286dfcd,56,56),(0x61a2262,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9dcb4,![5,0,19,0,-10,12,6,-4,12,40,-28,-15,-39])]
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
theorem conclusion : AffineWireTree.Solves t6022 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6022

namespace W113Vega13.C08.N6025
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6025
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6025.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xe95a4d013440089ea9e8d62,0x200100111100,[.raw 2 0x3fdf55f 10 0x13c020204012f020c04]⟩,⟨2,0x8f2812e53ae05740b544fda,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0x2ecb0ccbe86eabc2fff90aa,0x121001011011,[.raw 2 0x377dd75 6 0x13102013302]⟩,⟨2,0x2735f927d05854ab358bdb8,0x111201010001,[.raw 2 0x357ddfd 12 0x1330131012d06012e020104]⟩,⟨2,0x8231c59e2994795039cdf18,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x31299135fd3ef7c7f0e1920,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x3fe99b13f75cf86f971bae,0x111001210011,[.raw 2 0x357ddf5 19 0x1931012a012978230a20181d0a1a550f012e02]⟩,⟨2,0x4a3e31d113c7d778898729a,0x1000120110100,[.raw 2 0x1fdf5df 33 0x193c0f3b193719361933282e012b081f061d021b02180a0d46190131012f012e06]⟩,⟨2,0x4361a7f48bd0c8251031ef2,0x200100111000,[.raw 2 0x3fdf57f 24 0x13c02022a01260a210a1f0a1a0a160a112e0e140d01a513]⟩,⟨2,0x1921fc57ebf17c5160a8f6c,0x100100211000,[.raw 2 0x37dfd7f 22 0x13c02022901260a210a1f0a1a0a1642150a1101a511]⟩,⟨2,0xe1d52b888f191e90b31d6f2,0x100101210000,[.raw 2 0x37dddff 24 0x13c0137012f06022901260a210a1f0a1a4c160a1101a50f]⟩,⟨2,0x7349f82ba2fffa8352826a,0x100101211000,[.raw 2 0x37ddd7f 31 0x13c020604193b7d364b331932062b0b2a14201e1d01aa160a151e0d048d17]⟩,⟨2,0x6b5b0e7ea8e829cf0d99f8,0x110101021011,[.raw 2 0x35ddf75 8 0x131022404013b02]⟩,⟨2,0x105812a9e641ca8660683b4,0x1000210101110,[.raw 2 0x1ff7757 12 0x12e02010401330131012d06]⟩,⟨2,0x79c66b4f739a8ca83197eb8,0x1000120101100,[.raw 2 0x1fdf75f 27 0x12e027d367d3103a92f112b0726781e461d141a3218780d05d515]⟩,⟨2,0x891162df31d79f6604c3420,0x1011010200111,[.raw 2 0x1d77fd5 31 0x193b7d364b331932062b0b2a14201e1d01aa160a151e0d048d17013c020604]⟩,⟨2,0x250843a8788a713776494e,0x1211010000111,[.raw 2 0x1d77fd5 23 0x193c012b021d0218021608140210160e1e11013c020604]⟩,⟨2,0x3e06504d5247d873aee4a72,0x1000201110100,[.raw 2 0x1ffd5df 27 0x13702143c05381431192f232e052d012b021f061d0c14080e1917]⟩,⟨2,0xeba6030b1a582325b2d2d3a,0x1001010120100,[.raw 2 0x1f777df 8 0x13b020131022404]⟩,⟨2,0x1bcb454c735450ff96e7af0,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0xe2e55df0b5720c98711842,0x110100201100,[.raw 2 0x35dff5f 26 0x13502012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x3ae3e939001273e8d60cec8,0x110101001211,[.raw 2 0x35ddf75 10 0x13a0131012e06013b02]⟩,⟨2,0x7c413abf480e243736a5646,0x100200111000,[.raw 2 0x37ff57f 23 0x13c020537142e012b021f0a1d02170c140c0e28061e13]⟩,⟨2,0x102f267dd7f6450dbd9b85e,0x110121000011,[.raw 2 0x35ddff5 8 0x12f022404013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6025.length) := [(0x1b02eb40a1767a2a01ecd4a,3,41),(0x553f830abd4050a4492e30c,13,13),(0x11edcd169f283fca6110253c,13,14),(0x43fa1301f983681a2554ee4,13,56),(0x1c33efc7963ddef054e886,13,57),(0x8563a7ee37bc7e01e021510,14,14),(0x5b669600ce5ac8524b63cee,15,46),(0xa2496be91ca2299f8c5b22,15,60),(0x449acc754c7bd0494de0a60,16,57),(0x50a8019f751814365881866,19,48),(0x986d0e824dd67b0a50e3450,19,49),(0x9e89b009a5b0251990c3e40,19,55),(0xb2a7bb2311d5eaf6d8879bc,20,20),(0x15de36fb457563c0d9a12898,20,22),(0x122083b77c5fa270fdd7e2e,20,43),(0x20884f6742e4972d62eba84,21,21),(0x19a9fb4825ac8b90aeaac00,21,25),(0x856fa38d32f8deb24a5157c,21,29),(0x123b21f8abf06a02a6a5415c,21,39),(0x439ee5d554251977fd2f724,22,43),(0x76eec3601333375b30d6d5c,23,49),(0x1799d34f481f1fa53482fe68,24,25),(0xac6384a5ec5484127e28754,24,44),(0x1f2a48dc1ed4bafebe373bc2,24,60),(0x105fb70be548d66d5a5c464,25,25),(0xe7636ecda0a43e8a1646cc,25,26),(0x5657675681cc30fccdfbb08,25,27),(0x3da1cb9d04bb666926d5874,25,32),(0xaa679c72bfb6c936f7c38e,25,43),(0x3230df93d3dc43006120c3a,25,44),(0x48c550c63ba117ce6d195a0,26,55),(0xb6a984d880d2b98c4a9064,27,29),(0xdaf94bbba05c3ece6dfd3c4,28,29),(0x8080b0b6b60dffd04f8f0a6,28,55),(0x34a156936c989e4cecc5a2,29,43),(0x9c8e4349eb2289573d125be,29,44),(0xdf967744538ed8ec77a6346,29,45),(0x5e47e92c1bfed88ecd4677a,30,51),(0x1732714e76f9f2db081e53fc,30,60),(0x1780591ac485800cd386e286,31,53),(0x94f5b327f06942891893492,32,51),(0x12f8c409b00f72d920f350de,33,55),(0xd0760898bb7d7d59765d21e,33,56),(0x58d7baa478bf49b66c11b46,33,57),(0xf8a15d9cecb97705d776419,38,46),(0xc36ba1c2abbcad7d8de821,38,47),(0x174746da245d54b82210574,38,55),(0x43673ad128c4cf3090b8e05,38,60),(0x13b61e4519e9e8a6f7c7ef1d,39,39),(0x24860c34fe24e82e525bfff,39,42),(0x18c946d227537c1feb55ea,40,43),(0x691a4065be2e0da039d72a1,40,49),(0x11f4279183a3e64b292de38,40,55),(0x1830d5bcfbd13de1ba3ecb0,40,59),(0xc34ab771b1d8ddaaf4035,41,43),(0x14d7b3b4ef5744234930e34,41,49),(0x1f1b46e063d7cc67e831c4a,41,55),(0x21a98d5ea977077208b1ba8,41,60),(0x118ec31295de86cd300bf2,42,43),(0x82a0b112205ebd1fb09b8d2,42,46),(0xe57bebb33472a129bb4820,42,55),(0x51915b1929b81471627d057,43,46),(0x2df775adca8a7ceaaab2e03,43,51),(0x44cdc1144e486962f0d7a83,43,56),(0xcdc28410e13fb4f5615d46,43,58),(0x1d870b919557be8c348e244,43,60),(0x18523a109d8cc14aace5928b,45,45),(0x337e544aca22005ace7d159d,48,56)]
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
theorem conclusion : AffineWireTree.Solves t6025 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6025

namespace W113Vega13.C08.N6028
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6028
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6028.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x103e9faa23810bac94b20,0x200100111100,[.raw 2 0x3fdf55f 12 0x13e013b013506012f020c04]⟩,⟨2,0x10a8db125d169c41c3f8,0x1200100111100,[.raw 2 0x1fdf55f 23 0x143b28381432142e012b08210a110210080e4113012f02]⟩,⟨2,0xc24d3e71c8b36e8197f0,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0x4f02193a0be9111a0c98,0x121001011011,[.raw 2 0x377dd75 6 0x13102013302]⟩,⟨2,0x2eaf3e50418177ad4278,0x111001011021,[.raw 2 0x357dd7d 10 0x13102013d012f012e06]⟩,⟨2,0x95ae513f0b392235fd28,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x957caf66b39b4c5d4d28,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0xb0e00db8e549c6c2590,0x111201010001,[.raw 2 0x357ddfd 12 0x1330131012d06012e020104]⟩,⟨2,0x10473750a885d92a5aaa8,0x100100111200,[.raw 2 0x37df57f 10 0x13e013b013506013c02]⟩,⟨2,0x4734ceb5c3853b7ae278,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x15e9a48a905f127948ab8,0x1001010120100,[.raw 2 0x1f777df 8 0x13b020131022404]⟩,⟨2,0x24490d06f119b265fe30,0x2011011000111,[.raw 2 0x3d75fd5 6 0x13c02013802]⟩,⟨2,0x1ff859d2e41891f7f968,0x110101201100,[.raw 2 0x35ddf5f 37 0x1350206044b3d03a93801fa3603f42f4b2e4b2d182b042a281a01aa193c16018c1406d219]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6028.length) := [(0x6c6cfd6eb63c01eb4a630,3,29),(0x2540c1c2e195dedfe950,3,41),(0x35f8a1efd08eb5a59fb8,12,62),(0x2869617ac8a35882bf7c0,13,56),(0xd0caf620afb48aedb0b0,14,14),(0x295a986194d7c16073ad0,15,46),(0x3e78d8fa3f6ee9ca8de,18,43),(0x16c8ba57df87b96f68e8,18,55),(0x849153efd5e2a9b2cc10,19,49),(0xa56637e23de4a5408420,20,25),(0x109e6e1ae532e391ebe50,20,44),(0x1fd142721c3da3834ffa8,20,46),(0x1fcd63586335ac8e0cd88,21,45),(0x50b71acb61861bf30c00,21,55),(0x14361540a5b87162daf08,21,62),(0xa3401c47d11d2b670370,22,22),(0x90755a0c522ab5ca1b30,22,25),(0x2e217dee869e1e04df8,22,43),(0x6602f01849e1250bace0,22,49),(0xf1a951fe31301c134368,22,55),(0xb7634f3c1c6f0a408dc8,22,60),(0x188211c24d6a0d07ed758,22,62),(0x5474da9fde2d876edad0,23,53),(0x771aac751f38d5fe8360,24,35),(0x27ff433ff462aec36c2,24,43),(0x153351fd3a640c10fa5f8,24,44),(0x7ee62bd1a3cb6ccd86b8,24,45),(0xcab91b0222a28ba400,25,25),(0x21850e5282f41ece6d360,25,39),(0x1843658896ca40840922,25,43),(0x8963f9cac8f3186fdfc0,25,44),(0x6bbe3adb02f9b91703e0,25,52),(0x2d8032df82562491f2168,25,55),(0x1fabda21ac6f2100708b0,25,59),(0x39d8448698a6b2f1a8,25,61),(0x537e13c384f0d444df70,26,35),(0x4266ff2596015c8255930,27,35),(0xd92ab43f8bd950f38380,27,46),(0x18183e88df182d9e87130,28,55),(0x197d055cafb54c89ddc10,29,29),(0xa9c0239e2fa60ae76600,29,39),(0x88de6d975fbfefd54c08,29,44),(0x4d1ee37b57e6114fb838,29,46),(0x7bc78ba2a013cfb61508,29,55),(0x338bab8d31b6d020b510,31,35),(0xeb58121e4550388eeb70,32,46),(0xabae5f54da118e6be0d0,32,53),(0xe31f8b5144214c8bd7b0,32,56),(0x20328830724b564fc2920,33,35),(0x1787a443bf6efba171618,33,56),(0x2e27bf9f6a26e2920982,34,43),(0x588e87e4ef78c597f410,35,38),(0x9f9784006a4a277d1ff8,35,60),(0xb43cbb04ff2bcdb35250,38,46),(0x680de8649bbc208637cdc,39,53),(0x14a3d6484409cbb1bee,40,43),(0x712e4811db96423f19cc,40,49),(0x87daf7094e974c2da60,41,49),(0x75e2428136da337124dc,42,46),(0x15c0b8f82d12e4024cb0,42,55),(0x2cdb01592c671d252f,43,43),(0x441e479d355a62c617c0,43,44),(0x2a6e4d0c9b7604e08014,43,45),(0x67fa7707cf5a0f4f1a63,43,46),(0x47d2fcc86ac9ab16f42b,43,53),(0x3e45052c8ea7fe573c05,43,56),(0x20bc427ee85ade85d562,43,59),(0x333c59fe1d6e149540ab8,44,44),(0x2a4498c9df6c2273374e4,45,45),(0x3fbbd7a455a58ffdc4464,46,54),(0x2f9cc56c867a582d35a00,47,59),(0x4115cf869e8c8b91f9a34,48,56),(0x47f00ff15dee970f335c8,52,56),(0x5520f756b2d6a6c062624,53,55),(0x2d8437be39e50be9f6174,55,62),(0x4d76eff153f9afe5680f0,56,62),(0x23172d1c1bcedc1a2198,57,62),(0xeb86497f3d766225b984,58,58),(0x15cbd34ae20669cc34788,58,60)]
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
theorem conclusion : AffineWireTree.Solves t6028 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6028

namespace W113Vega13.C08.N6029
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6029
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6029.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xd5c807cd2b97fc280,0x1200100110100,[.raw 2 0x1fdf5df 14 0x13b013a0138060131012f012e06]⟩,⟨2,0x2d414549221e52c9828,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0x148bc7c0d31dc666742,0x1002100111100,[.raw 2 0x1fdf55f 14 0x13e01310130012e012d0a012f02]⟩,⟨2,0x9dbf35e6dc3edd3b3c,0x1200100111100,[.raw 2 0x1fdf55f 23 0x143b28381432142e012b08210a110210080e4113012f02]⟩,⟨2,0x14b0938250f10e7c6ba,0x110201011011,[.raw 2 0x35fdd75 19 0x131022404013e013d012f022e012d0209020d]⟩,⟨2,0x8adb53b8581b3c2962,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x29101a5905a12ccb1da,0x1001010120100,[.raw 2 0x1f777df 8 0x13b020131022404]⟩,⟨2,0x10398f3cd0479175368,0x1021010100100,[.raw 2 0x1f777df 8 0x13e020131022404]⟩,⟨2,0x80803ae6050e469484,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x13741df14486b819fe,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0xce9493efa4e1b3e8fa,0x2011011000111,[.raw 2 0x3d75fd5 6 0x13c02013802]⟩,⟨2,0x7b493fa1aa4ec2f276,0x1012010100110,[.raw 2 0x1df77d7 12 0x13e0201040131012e012d06]⟩,⟨2,0x2c86875d1b3964a760,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x16d581b911fef66ad5a,0x110101001112,[.raw 2 0x35ddf57 38 0x13a0131012e0603db3e03db3804a62f01c82e7d2d212b032a01be19018c1850161e12088117]⟩,⟨2,0x98ce08b64cadfb7b2,0x110100201100,[.raw 2 0x35dff5f 23 0x1350201290521051e0a1a2019051705150511050d6913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6029.length) := [(0x735f7789ef2024ae0c,3,43),(0xd6739610cd85736ffa,6,43),(0xe43ec96d044fa9724,13,49),(0x20e7e513a6ca2251478,14,14),(0xec10de50be4808c74a8,14,35),(0xfa6691c63d1e44ae0c,14,61),(0x8c2b8104e6babd4b158,15,35),(0x148103b385723df4c5a,15,46),(0x5cca127ad113524d68,16,35),(0x3b3afb02268bba8e05a,17,46),(0x43e9966d8fade4930c8,17,56),(0x1e2b77ca1dbd6f7b1d0,20,55),(0x1d909b09e2ed9cec34,21,43),(0x111fb4cff95fa0b2d78,21,55),(0x9d7b89b866f7197bd4,22,32),(0x3491b7eecf83a3a5bd2,22,49),(0x3e25d7fe370a1c5f4,24,45),(0x6c1302a0391decf7c0a,24,46),(0x1683db9abbe250a7fb8,24,53),(0x5088e43ff2ec770efe8,24,62),(0xed825f65eece8b20b8,25,25),(0xc3d736e9dde4a37b70,25,32),(0x2bda579ccb0ab7b2354,25,35),(0x6d5d2e5aefbad8cea,25,43),(0x349aedaf7f722b250b0,25,44),(0x38f38257f2acdeb915c,25,59),(0x195202af4b5d589547a,25,62),(0x1d90dcdb0d02f3c8258,26,35),(0x237f076c7dd8ece9fe4,26,46),(0x5da1cc1a5a6c6b5c3b0,26,56),(0x5ed5032af8f347ddb40,27,46),(0xd28e07411c8f04202c,28,55),(0x262627d0f36ba1fb2ac,29,32),(0x568f50ad306c5ae26e,29,43),(0x79831bcc84f8c6b5684,29,44),(0x54592dcccdb7e99120,30,45),(0x2c738ea845354235b90,30,53),(0x10ae8c7b8a9a89567b4,30,62),(0x2955934aa1dd70a4a28,31,53),(0x1a2d5fcc55b58d162fe,31,61),(0x948e1bc6b1c22e403e2,32,46),(0x2bd373802d9969c0a8,32,53),(0x1e23c701088a13e47a,32,55),(0x3f45f8602999456830e,33,48),(0x3b7ed660eb49fe796ec,33,53),(0x3b8073b99b1dc8ebba8,33,55),(0xd82b38888a195af542,33,56),(0x1f40481fbb1ca6bde2,35,40),(0x12851f390973230f814,35,42),(0x2a8521d0af28fa5419,38,45),(0x100a2ff5da4efa369d7,38,46),(0x6a8b90b566b87c7d17,38,56),(0x131777f2624b127258,38,62),(0x6c390fee12bb5c1072,39,45),(0x68e05a9d9a8a6f26ad,40,49),(0x4290b7e99c9c0bdc89,42,46),(0x2586a3978ee2027992,42,55),(0x3e7801012f3292697,43,43),(0x1237201561cfad3da05,43,46),(0x3aa3918293db3dd0a2,43,47),(0x116dfd33ecec38fca2b,43,56),(0x13ef64307a859002d6,43,62),(0x47d5fd7d1b38bd94bca,44,44),(0xa6908fafa38f9a5890,44,62),(0x16e3e217170dd5a3ba9,45,47),(0x146c40ea48369e08ffc,45,59),(0x747ad126365d6114123,46,50),(0x701a7f565a28783dcb5,46,54),(0x11ce84dbebd73867624,48,48),(0x3968e517a1681c1bbdd,48,56),(0x6921f8e57f20179892,49,56),(0x29333f64b7feffb62e5,49,57),(0x4a4e8abda11570605fb,52,56),(0x2472a7ab152b2d25a51,55,57),(0x2143f1b45ed7133da3c,56,56),(0x47c46c54fd1488b53d,58,61),(0x1aa7d7ea4c23db2b032,59,62)]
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
theorem conclusion : AffineWireTree.Solves t6029 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6029

namespace W113Vega13.C08.N6030
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6030
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6030.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x494d6,0x1200100111100,[.raw 2 0x1fdf55f 23 0x143b28381432142e012b08210a110210080e4113012f02]⟩,⟨2,91051,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0x19ffd,0x121001011011,[.raw 2 0x377dd75 6 0x13102013302]⟩,⟨2,22428,0x111021010011,[.raw 2 0x357ddf5 27 0x7d367d3103a92f112b0726781e461d141a3218780d05d515012e02]⟩,⟨2,39321,0x1101201010001,[.raw 2 0x177ddfd 10 0x13c0138012d06012702]⟩,⟨2,4359,0x110101200110,[.raw 2 0x35ddfd7 28 0x1370132012f0601963d019638062b01280a1a3c193c183c1602c511]⟩,⟨2,0x2ff74,0x1001010120100,[.raw 2 0x1f777df 8 0x13b020131022404]⟩,⟨2,15753,0x1200100111000,[.raw 2 0x1fdf57f 10 0x13802013d013a013606]⟩,⟨2,22833,0x2100100111000,[.raw 2 0x37df57f 6 0x13802013c02]⟩,⟨2,93069,0x1010210101110,[.raw 2 0x1df7757 10 0x13c0138012706012d02]⟩,⟨2,66649,0x110101000112,[.raw 2 0x35ddfd7 24 0x13a0201963d019638062b01280a1a3c193c183c1602c511]⟩,⟨2,41330,0x2011011000111,[.raw 2 0x3d75fd5 6 0x13c02013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6030.length) := [(4589,0,0),(9671,0,1),(8883,0,2),(9622,0,3),(9842,0,4),(10184,0,5),(9434,0,6),(9951,0,7),(10038,0,8),(10517,0,9),(9596,0,10),(8289,0,11),(8624,0,12),(4766,1,1),(9502,1,2),(9511,1,3),(9655,1,4),(9315,1,5),(9541,1,6),(9520,1,7),(9383,1,8),(9290,1,9),(9519,1,10),(9750,1,11),(9835,1,12),(4589,2,2),(9351,2,3),(9523,2,4),(10568,2,5),(9631,2,6),(9567,2,7),(10626,2,8),(10284,2,9),(10274,2,10),(8299,2,11),(7264,2,12),(4793,3,3),(9824,3,4),(9461,3,5),(9570,3,6),(9660,3,7),(9505,3,8),(9659,3,9),(9327,3,10),(9428,3,11),(9687,3,12),(4846,4,4),(9248,4,5),(9394,4,6),(9770,4,7),(9128,4,8),(9749,4,9),(8931,4,10),(9636,4,11),(10643,4,12),(4690,5,5),(9523,5,6),(8970,5,7),(9437,5,8),(9592,5,9),(9079,5,10),(10054,5,11),(9349,5,12),(0x304bf9,5,46),(4795,6,6),(9584,6,7),(9531,6,8),(9463,6,9),(9559,6,10),(9680,6,11),(9661,6,12),(4774,7,7),(9016,7,8),(9264,7,9),(9046,7,10),(10073,7,11),(10601,7,12),(4727,8,8),(9626,8,9),(9077,8,10),(10082,8,11),(9361,8,12),(5646,9,9),(7921,9,10),(8850,9,11),(8763,9,12),(0x87b30,9,61),(5159,10,10),(11053,10,11),(10375,10,12),(4533,11,11),(9052,11,12),(5390,12,12),(0x13313d,12,48),(0x86e51,13,35),(0x11669e,14,35),(0x2943f,14,46),(70444,14,55),(34849,15,35),(0x3e092,17,35),(0x3a5c8,17,56),(0x66b51,19,46),(6357,20,43),(69150,20,44),(0x8818d,20,49),(0x84d8c,20,61),(12287,21,43),(9584,22,43),(21358,22,45),(0x7ab15,22,48),(9018,22,49),(0x8643f,22,55),(0x1aa11,25,32),(20897,25,43),(0x97958,25,44),(0x4c303,25,48),(0x4d824,25,59),(0x8aeee,26,35),(0x3354f,29,32),(47080,29,43),(0xbb92f,29,44),(0x317a7,29,48),(60310,30,46),(0x7886c,30,53),(4015,31,53),(0xd4ed8,32,46),(85245,32,53),(64785,32,56),(0x81de5,33,35),(10075,33,56),(30695,35,40),(0x2e34f,35,46),(0xe03b0,35,56),(0x1c25d8,35,57),(0x4dbbc,35,61),(71564,36,48),(0x5012a,39,44),(17139,43,46),(24745,43,53),(11766,43,55),(0x1c8a4,43,56),(0x193bf,43,61),(0x305a5,44,47),(0x14729c,45,53),(0xacb44,45,55),(0xe5244,46,46),(0xe5f71,46,51),(0x6b426,46,53),(0x201669,46,59),(0x37db6,47,59),(0x13fa78,48,51),(0x2473b2,48,56),(83488,48,58),(0x1e107f,49,55),(0x17e89d,49,56),(0xf48de,49,61),(0x11dc33,52,56),(0x840dd,52,61),(0x435b8,53,55),(0x86cc8,53,56),(0xee4dd,55,55),(0xfca0f,55,56),(89583,55,58),(0xc51ec,55,61),(0x5f937,56,56),(0x1b3642,56,61),(0xab3cb,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(335,![29,-5,40,1,-13,-20,-2,-18,-20,-7,-26,35,28]),(612,![16,-6,25,0,-5,11,-2,-11,11,40,-27,-18,-38]),(435,![12,2,-30,12,31,-14,-1,21,-14,28,-40,-20,36])]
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
theorem conclusion : AffineWireTree.Solves t6030 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6030

namespace W113Vega13.C08.N6031
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6031
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6031.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x13e58b5002ecf151b75df70,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0x9e6212a2eca5c3f0c10546,0x1200100111100,[.raw 2 0x1fdf55f 23 0x283814361435142e012b08210a110210080e4113012f02]⟩,⟨2,0x7a8b0bf24e992054ae2abc,0x111021010011,[.raw 2 0x357ddf5 27 0x7d367d3103a92f112b0726781e461d141a3218780d05d515012e02]⟩,⟨2,0x56cf504ca0116e09025c60,0x111201010001,[.raw 2 0x357ddfd 12 0x1330131012d06012e020104]⟩,⟨2,0x763a68d58de093ce502282,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x5d640611c2d7cd49317b14,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013a02]⟩,⟨2,0x3bac668950ae71bd4415dc,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13402012f022404]⟩,⟨2,0x35a80de3b900b6617a5440,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x5a1bda1ce053c99cfc4b42,0x110101001012,[.raw 2 0x35ddf77 11 0x13b021934012b012a1907]⟩,⟨2,0x12c713938b9c3229670350,0x110101000211,[.raw 2 0x35ddff5 6 0x13a02013402]⟩,⟨2,0x1b84f293fa5b11eb83b62e,0x1001010120110,[.raw 2 0x1f777d7 11 0x13602193b012b01261907]⟩,⟨2,0x20048a76419e3d5d46d2d8,0x1001010210011,[.raw 2 0x1f77df5 27 0xf380f36142f0a2e012b021d061904160414021323150135020604]⟩,⟨2,0x141d8915bf73172d6c5c4a,0x1010010101112,[.raw 2 0x1df7757 27 0x143b0a390a301e2e012b0f273223021f0a16080e080d3217012d02]⟩,⟨2,0x20522a31b4397500d064ee,0x111010200011,[.raw 2 0x3577ff5 10 0x12f0222040137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6031.length) := [(0x105a6df3ee61091d0df1be,12,43),(0xfc36ba239368bf8c717114,13,49),(0x1dd868f2e5c063028a4208a,13,56),(0x11fe7db588b27de83275a50,14,14),(0x432957343666532b75ad718,14,35),(0x10f61976246979c059ae52,14,43),(0xe0876768048f36ecf7a528,14,56),(0x6c846dfc216422ee1ac3b2,14,59),(0x13de66273ae13fb5abd45e4,15,35),(0x92b001650d521a85a283fe,15,46),(0x13d847b844d273608eba008,15,59),(0xe5a27522c3d9c203300dd0,16,35),(0x1234f5a6997384f2ebc14,17,25),(0x144e0a25554de799c59710,17,48),(0x3509cd689d1728adc9d12e,17,55),(0x1ae6cb6fc6714a7184d85a,18,43),(0x1642a621bdb6387542c6e88,18,49),(0x2192f0f203229a87d00551e,18,52),(0x3588415586e2fae114e20a,18,54),(0x99c3199a48436792296a62,18,55),(0xff683e7b0000ac6c85bbd8,19,55),(0x2b6f76b52e23d57e4e8b4,20,43),(0x36062838286c8093d7a6be,20,44),(0x86348c3569bb32e237ec16,20,46),(0x11485afa645085b12c4fbac,20,55),(0x1fbca2e2f8f9b62caa6536,21,45),(0x8fcbe22dfdd7f7c462bdf0,22,48),(0x767344632f76a778fe99e2,23,53),(0x4a552a6cf2c08b287d4784,24,24),(0x1119b3ceccc56eaa04d280,24,29),(0x4441efa1fd5391848af100,24,44),(0xa388a5466700f8b3468b66,24,55),(0x153d7cf9ac7e53c6dcdedec,25,45),(0x27297245292906323478ffc,25,49),(0x9841bbaaaee35774c826a4,25,54),(0x152850780c0b268d174729c,26,35),(0x4f28d449834c10eb9c14f2,26,55),(0x16ec4a722f7641e260b04b6,27,45),(0x341d1aacc9b7a47fe95a26,27,59),(0x47b0a9d5d007255211b4,28,55),(0x116d5a1b66977ae1e42c,29,43),(0x1b96fe1e03ccf2f1f622aea,29,44),(0x13cdca21ed3f4ab8f5161e6,29,45),(0x200df401bc4a6ea197a02e,29,46),(0x102ab3bdfd8be44f1a3c716,30,46),(0x55cf5ab6f4527cfb2eaf04,30,53),(0x52a56f70ca23326a689aea,30,59),(0xd2300f62f381fced15ffe8,31,53),(0xc0399a8a3a531f78853880,32,46),(0x1cd3525213892ba09c7186a,32,56),(0x45b66148eb379ab8bff0768,33,35),(0x9ce66084576be0a3ebcb20,33,56),(0x32b944fef8e94d39f004644,33,59),(0x345003f8cce6510faae0da,35,38),(0x5f51f66c11b02ec91f7bd8,35,41),(0x6e0aeb9161815bc8bcc4e0,35,42),(0x13f002449c38939b3aca2,38,44),(0x3af4999720a1f027ce46ce,38,46),(0x43b5bc0a8ef233d591ee03,38,55),(0x32582a8e553fc38121295c,38,59),(0x1e5bc3ea16ff75057645072,39,45),(0xafbaaadf04299abbd87e,40,43),(0x2b9c8337362b1816d52a2f,40,49),(0x9448f203647f59f8e056b,40,52),(0x4dfb350dc65940cca0655,40,53),(0x41f444c29d0e603667a686,41,46),(0x1009b47e74f00dedda2909,41,52),(0x19dcfe1c7d6b4f70cb3d42,42,55),(0x56fc51991bc4f2fa5586e5,42,59),(0x157a715fe0b73e526e21b9,43,45),(0x213ba4b1d5ed3fdcc6a029,43,51),(0x222cadf79391664071c4c8,43,55),(0x37d0a28dd38f0fab5ef433,43,56),(0x112a8850c755148eaeb7fc,43,57),(0xf1b9c2efb2888f2a34b1e4,48,48),(0x1f659a2260dfab5f16b5aa7,48,56),(0xe2fceff14bcbf10a55a8f0,52,56),(0x2bc233a654376d938a96e54,56,56)]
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
theorem conclusion : AffineWireTree.Solves t6031 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6031

namespace W113Vega13.C08.N6032
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6032.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xf583c0f696315a9aa5da,0x111001021011,[.raw 2 0x357df75 15 0x13102193919331930012b0126190b]⟩,⟨2,0x1c81663b48996840cda4,0x101021010011,[.raw 2 0x377ddf5 36 0x5a3397d364b31019630322c132b09261421501e1e1d3218640d05d51901330131012e06]⟩,⟨2,0x79e55fae057d87a7d484,0x111021010011,[.raw 2 0x357ddf5 27 0x7d367d3103a92f112b0726781e461d141a3218780d05d515012e02]⟩,⟨2,0xb226c093422249026dba,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0xe4647f5852a6ae25742,0x111002011011,[.raw 2 0x357fd75 15 0x13102013901370133012e0206020b]⟩,⟨2,0x9c06692c48eca93df0a6,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x1613ae669827c37f320dc,0x1000120101100,[.raw 2 0x1fdf75f 27 0x12e027d367d3103a92f112b0726781e461d141a3218780d05d515]⟩,⟨2,0x1ef267ddda297099da886,0x200100111100,[.raw 2 0x3fdf55f 17 0x193919351930012b0126190b012f020c04]⟩,⟨2,0x63861f3ba60bd0ee5a4a,0x1000120110100,[.raw 2 0x1fdf5df 19 0x193919331930012b0126190b0131012f012e06]⟩,⟨2,0xeaf609553e83702a77a0,0x1000110120100,[.raw 2 0x1fd77df 15 0x193919331930012b0126190b013102]⟩,⟨2,0x87d50a72ce1eb21f19bc,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x191fdd06fc6f63e96bbe,0x1000112100100,[.raw 2 0x1fd77df 15 0x13901370133012e0206020b013102]⟩,⟨2,0x8c543fc83623e8882fc2,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0xb92c16b9d93290553b7c,0x100101200100,[.raw 2 0x37ddfdf 31 0x139013701350614383231022b0128142714191216141402100a0f080d5f17]⟩,⟨2,0x5e3e1efe5c1fbcb6f138,0x110100201100,[.raw 2 0x35dff5f 26 0x13502012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x9f9c6d35e625339fa1d2,0x1200100111000,[.raw 2 0x1fdf57f 29 0x138022d39053614340531052f012b14271420061d0e1b0a161c0e6919]⟩,⟨2,0xb8a60af13af8222e963a,0x1001010211011,[.raw 2 0x1f77d75 44 0x4a63906eb3806b93103f42e212b0d28029327141f02f21a02de196e1602de146e0d0fe91b01370135012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6032.length) := [(0xd87a6fa9b9324456f558,3,38),(0x5d7783e3f7bb2f720cee,3,41),(0xbed748a1e45a52434f92,3,42),(0xc137988a9bf4330b79064,12,14),(0xa491bd34bf08e116f57c,13,13),(0x110009a4381da78337c,13,43),(0x597ab4e9262566e02e0e,13,49),(0x15bf45a9e78d366e8b50,13,56),(0x13f38da6bcc4a673f43a4,14,14),(0x175308d5bccec97c9b18,14,22),(0x2cddef1a7bfdf8a2089c,14,43),(0xa439e0c3de975bfc1d0,15,43),(0x7eaaf9d6c24e32d452fbe,15,46),(0x1d7369af7cc9eaf92b618,15,53),(0x40011a924e1a009a73b04,16,35),(0x17aed732ef9a564550dc,16,43),(0x19b4a2ea613dc7dca233e,17,49),(0x3966c6c91f195120e5b8,18,43),(0xd99bc3c488d1bac0fc8e,18,48),(0x389a455007830ae79ed6,18,52),(0x19e971a10b4d12d97ca60,19,48),(0x2e9ca470a77c6615466f2,19,49),(0x132e19d35c743fbc1764c,19,55),(0x3aa5e6bfee9c4b769f5dc,20,20),(0x2136cf87be988a57d725c,20,22),(0x120749652330358a5244c,20,29),(0x1c0b8651016288736140,20,43),(0x7aaf886ccb4fca5579400,20,45),(0xf85ce1e96ad959154a6e,20,57),(0xaa85471efe2cd4227fa0,21,29),(0x132e19d35c743fbc1764c,21,39),(0x168c210819437e2a08c5c,22,24),(0x1991527c91e384899108,22,33),(0x1692079a5a7984d774ca,22,43),(0xb88dd56d5745852017fe,22,48),(0x32de5e92258c0e187754,24,43),(0x7cfd519faaf3ff4d7f006,24,53),(0xd844559fa973ecb21b390,24,55),(0xc435d7d57977871b18b56,24,57),(0xc4cc40f1e9e1cf8a832e,25,48),(0x1bc42fb5708e9875a6a64,25,52),(0x2df584addf3f5653bf40,25,54),(0x475ec430458eb152f128,26,43),(0x9a2dd0247ea04e387366,26,55),(0x1292d9f33f530e10c3f32,26,57),(0xaf239e5e7dd56e2a81f4,27,53),(0x2e7c903fba18a83a921e6,27,55),(0x51dc524bcdfbeb3d0e5f6,27,57),(0x40277b155c870c82a6ec2,28,55),(0xcf75f5ecae43c8761622,28,57),(0xab024dbb68ff9b283cf4,29,32),(0x71b3e6fdcb0649c5edb8,29,43),(0x1d2b471ac341c4ddd0f74,29,44),(0x16230cf7da72b0559710e,29,57),(0x18fb26a2bf79add7c7448,30,53),(0x1bd94580bdc797885784,30,55),(0x3edb56dca888720267be,32,57),(0xaba66421f39cbe044684,33,49),(0x735d48b5de69ab5283314,33,53),(0x2afdc64720d3efdbe252c,33,57),(0x17e08e9461fde4caccd,38,43),(0x2043d96f928abc0839dd,38,53),(0x85c8c2cde4a90beb690,38,57),(0x44b64c495081904c3a5,40,43),(0x54044511da64043ee30a,40,52),(0x409977dd981c53a5e060,41,49),(0x89a97c6ddc62b152f1a8,41,53),(0x43850750fa1134c5a557,41,55),(0x4a3539551f99886fefba,41,57),(0x6d22485961f0e3de190,42,43),(0x2edc2657522f59ed76bf,42,49),(0x956daf8b66ce855ddd0d,42,53),(0xe3ec56259ba2c2c75905,42,55),(0xe2a6cebdafe9a69ddd47,42,57),(0x7076f906581b11d463584,46,54)]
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
theorem conclusion : AffineWireTree.Solves t6032 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6032

namespace W113Vega13.C08.N6036
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6036
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6036.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x8fd740d91d24a911e35a2,0x200100111100,[.raw 2 0x3fdf55f 12 0x13b0136013506012f020c04]⟩,⟨2,0x377c50c5202dee4461dce,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0x369a5129ee0b36fa3cfb6,0x111021010011,[.raw 2 0x357ddf5 27 0x7d367d3103a92f112b0726781e461d141a3218780d05d515012e02]⟩,⟨2,0x4b742ed9bdfd8e1184622,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x110fab26a6b2c404456dc,0x1000102111100,[.raw 2 0x1fdf55f 8 0x137020304012f02]⟩,⟨2,0x5d66d274b512886d26a4c,0x100100111200,[.raw 2 0x37df57f 12 0x13b01360135060138020c04]⟩,⟨2,0x2233400051e55f3e975f2,0x1000210101110,[.raw 2 0x1ff7757 12 0x12e02010401330131012d06]⟩,⟨2,0x1d53c81742f17009ebdc,0x1000120101100,[.raw 2 0x1fdf75f 27 0x12e027d367d3103a92f112b0726781e461d141a3218780d05d515]⟩,⟨2,0x223bb756990065118cb0e,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x319f21ac864ec2f7d6a06,0x1000120101110,[.raw 2 0x1fdf757 13 0x12e020104192f012b01261907]⟩,⟨2,0x3e4c02d7fa0d0c7b0ea0,0x111021010001,[.raw 2 0x357ddfd 13 0x192f012b01261907012e020104]⟩,⟨2,0x22dbe512f07af37c2694c,0x1011010120110,[.raw 2 0x1d777d7 25 0xa3a053905380f36053505270a23021d0214060d1915013b02]⟩,⟨2,0x50f803e4854b59feeaf4,0x1011210100110,[.raw 2 0x1d777d7 28 0x3a93602c533042b152a04290426282101821d02fc1409fb13013b02]⟩,⟨2,0x182286a41aba983b33eb6,0x1000120110100,[.raw 2 0x1fdf5df 12 0x13b0136013306012f020304]⟩,⟨2,0xa3238aca8d61a1f16b92,0x1211011000011,[.raw 2 0x1d75ff5 12 0x12f020c04013b0136013506]⟩,⟨2,0x5fe5cc1303f7413d68518,0x110100201100,[.raw 2 0x35dff5f 23 0x1350201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x8cd56aa2a78f4184f246,0x210100101100,[.raw 2 0x3ddf75f 12 0x13502013b0136012f020c08]⟩,⟨2,0x25903a0699dab6ec6d0e2,0x100101011002,[.raw 2 0x37ddd7f 28 0x13b0201963619354b33062b0b2a14201e1d01aa160a151e0d048d15]⟩,⟨2,0xaa8718df3387561bdf74c,0x200101011001,[.raw 2 0x3fddd7d 12 0x13b0201360135012f020c08]⟩,⟨2,0x284a46c9c1a18829f54a4,0x111001021011,[.raw 2 0x357df75 10 0x13102013b0136013306]⟩,⟨2,0xb12b85ed116257a5f32a,0x1001010120100,[.raw 2 0x1f777df 8 0x139020131022404]⟩,⟨2,0x28e99c258c54759759cc,0x1011011000211,[.raw 2 0x1d75ff5 12 0x138020c04013b0136013506]⟩,⟨2,0x3740680be947fefea609c,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013502]⟩,⟨2,0xc04fa3a497fac2d5f292,0x1100100111002,[.raw 2 0x17df57f 10 0x13b0222020c06013802]⟩,⟨2,0x6ffc5e2c4fcb1d0dd836,0x1000200111110,[.raw 2 0x1fff557 12 0x130020133012f012d020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6036.length) := [(0x2ea4d95eb79eb44c1e8c2,12,43),(0x865bcbf692ee8a0ec8cb4,13,13),(0x56f1c600dbfe22770403c,13,49),(0xbf51d4694df8e483c9a40,14,14),(0x27fe9aa9b58351b48a9ea,14,59),(0x1975e63b28bc90dfa2c,15,48),(0x50ca70ac836a56e7dfd60,16,16),(0xaae831bf8770d7b00bc02,16,52),(0x9b477f2f84e948b64a80,17,17),(0x26298e053a10effed970,17,19),(0x180cd3cc38e4807fba828,17,25),(0x14853876b1d23911c740e,17,44),(0xd83fcf28f11bacb461002,17,48),(0xe8a761e059ade99583744,17,59),(0x96b3dc1d17db15c325bec,18,49),(0x88cb19ebb1a180098bc32,18,54),(0x9b00c9e3881ba4e7980,19,43),(0x2cfe50a6e87c80f0bf8c6,19,55),(0x212f98f90a77d1243eff4,20,30),(0x5d77c2e9d21077948294,20,39),(0x9d81cd4b47b08a2b1a0,23,29),(0x151301293f84a083c7652,23,44),(0x2039c9bae6a1f2898b2422,23,57),(0x10599fd0ce641de7a7964,24,24),(0x6390aa0d42253c09b6720,24,25),(0x4cf25eab031319ca7acae,24,44),(0x8e0d5a64b542f3dbda15c,25,44),(0xaa93e600ba218fc8c54fa,25,55),(0x18bfa05b65b6b3cdf1ef16,25,56),(0xecc51916c1b9ffc9f4d4,26,44),(0x3d0935f1f686f483e6970,26,54),(0x80d6965ef105374f245b2,28,55),(0xe9f34ea8e0036be12959e,29,44),(0x786cb205016cc666fd53e,29,45),(0x7e031e55c1acdd5c885b6,29,56),(0x265d1a0de50dd754c6a74,31,49),(0xb47a1699d539045a033f8,31,53),(0x8df5eeb168416392ec40,33,44),(0x2a6872613d1b42030cb6c,33,53),(0x65b3a2a0951d7b33d5bc,33,59),(0x1f4e0ce094ec38a3ca122,35,38),(0x41fca2f13795abe282cd6,35,42),(0x849d4651f925aea79ceaa,35,43),(0x1e6db750a7ec2a6258173,38,46),(0xccebf1c9c221435bd734,38,48),(0x66e36282d842ea7664c68,38,53),(0x27981894c47acd2ed4172,38,59),(0x632a3233337458e33a1c,40,49),(0xf797ff082554821bda5e,41,46),(0xb2a2b99cf3e09c784e97,41,48),(0x50773d212626cfdc3b09,41,53),(0x8fd20a5f06697fab6e5e,41,55),(0x6273cc2836bdc9c94d96,41,56),(0x39181803e58813f946951,41,59),(0x218fd0d4a6b2d3c614db5,42,48),(0x13295563cff8aa29482de,42,53),(0x1387c0ad215d69582b2ce,42,55),(0x3e4e56d843e1ea4d8ef9a,42,56),(0x8766c93fd40e84165f4a,42,57),(0x1420dea206da1676339b7,42,59),(0x25f8142028b5eb4de8bc,43,44),(0xafcde550dd094a0cd647,43,46),(0x97a1a22c52f90f347ed4,43,48),(0x34a2d3b40f71a91a80eca,43,53),(0xa01a380f4dbc234b69d,43,55),(0x33c10591be8355d06bffd,43,59),(0x11f5db20a022bc3e84ef25,44,56)]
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
theorem conclusion : AffineWireTree.Solves t6036 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6036

namespace W113Vega13.C08.N6038
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6038
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6038.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x198bcbaef8c993ac3f6c,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0x1385921dcf385b4cff58,0x1002100111100,[.raw 2 0x1fdf55f 14 0x13c013901350130012d0a012f02]⟩,⟨2,0xcf65da13f3af339750,0x1001210100100,[.raw 2 0x1f777df 12 0x13b012e012d060131022404]⟩,⟨2,0x906135e9893d86dda8c,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x9288c405a4fc2894e90,0x112011000011,[.raw 2 0x35f5ff5 14 0x12f02013c013901350130012d0a]⟩,⟨2,0xa332916ae9d6c8ebe28,0x1012011001011,[.raw 2 0x1df5f75 10 0x13c0201360135012d06]⟩,⟨2,0x11eedea67938e2b0d3e8,0x110100201100,[.raw 2 0x35dff5f 26 0x13502012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x90b4fbd86c2313c9330,0x110201011011,[.raw 2 0x35fdd75 12 0x131022404013b012e012d06]⟩,⟨2,0x11442fd5178d4e44438,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x626d3a8a75e97ec8fb0,0x1001010120100,[.raw 2 0x1f777df 8 0x139020131022404]⟩,⟨2,0x892684ff6f28cfef88,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6038.length) := [(0x2562efc7bf07920419c98,12,49),(0x6e0cb4033db908f6780,14,14),(0x83ae43c7676bfe2d3200,14,35),(0x6597a5304e2413b27570,14,45),(0x116af0bb989333647328,14,56),(0x179308509a8e1cf77144,17,46),(0x237a8a2e5f5175d43ac4,17,48),(0x358b2447ce31d75351c,17,53),(0x1605c0d6b1c6b4f5390,20,43),(0x5bcbbae1e83c7c6ef1bc,21,46),(0x1cfdfb8dd9090acdba0,23,43),(0x1983594a7c72e85f718,23,46),(0x1fa1b3febc8dff256a9e,23,48),(0xaa5a9b4e3fe405a08bc,23,53),(0x5e2314fb243ed972bb04,24,46),(0x241447333a52d9b7e562,24,48),(0x5a2b9df8b4d18fade08,25,30),(0x331706104f7c692d178,25,32),(0xea42deed6d4b3c9c650,25,44),(0x22d9fd91b8b40c47f536,25,48),(0x1233298c612105a2d28,25,50),(0x37a071175b7e2102f2f0,25,56),(0x53c41f16e1e2ca5134c0,26,46),(0x1a4fcde10d6d8d0d176,26,48),(0x8adcae73f4edd7374d0,26,53),(0x2086b31dbb6c1afa8c50,27,46),(0x1080c74468ac98f7ca5c,27,48),(0x3d2b4bdc144743a9d0c4,27,53),(0x47b78570f2d03fc76a8,28,53),(0x2082b47473114b819250,29,39),(0xf45b6efe8ec2a966f4,29,43),(0x638be13a98b3886c94ec,29,44),(0x4e914af682b377b5f8b4,29,46),(0x52802c7537a4f6fed37c,29,56),(0x1652e8e968d64e84b84,30,43),(0x1899b7539470152c4ee0,30,48),(0x21870170ab3e712ca1d0,30,53),(0x1ba6acaf137738097834,30,60),(0x22d504d453a630972110,31,35),(0x27584ee06fe1adbdeb8,31,45),(0x109edbbaafe23763b348,31,53),(0x19d86ca3e9da971a1dd8,31,60),(0x9ebfb6027e00c5802e0,32,35),(0x8e90f100972ec115c,32,43),(0x36c1004019b002d46b5c,32,60),(0x581719fa9aeb7a81e50,33,35),(0x1ec4873a23c5893d88,33,43),(0x24362201972ae8afe150,33,45),(0xd159d882556f73a4164,33,46),(0x443f47f9b7b81fea9260,33,48),(0x6ae34ebd8a4436786270,33,53),(0x17a55cf4e4017c26ed8,35,38),(0xcc82fc8af5eea75fc40,35,42),(0x4a44d4ee01667b8f2,38,43),(0xc2bc177f409aa62e1c0,38,46),(0x6cd8117a16ddca1b53c,38,53),(0x1f5b5e4539fb04a074,40,43),(0x79bd9dd5fcbf6fd12,40,44),(0x1698c9bcff9b2a09be,41,43),(0x50690924ac406178101,42,48),(0x16161bd95794d029f4e,42,56),(0x40395ca4ae186867d0,43,43),(0xb4a2df482ca395880ce,43,44),(0x5b139df9d782b597453,43,48),(0x4b8b8f9dcde2fcdeea2,43,49),(0xdc32e4126a28150e2fc4,44,44),(0x2216f0a83656e791caf8,44,57),(0x50041314bdf5ebef633c,44,59),(0x55f16edef4d6e655b51c,45,55),(0x71f49de889622f70bffe,45,56),(0x37ac81da34e0614bf6e8,48,55),(0x71bfade51b69dbad8e8,49,57),(0x93e177f8d793f76e6ccc,49,59),(0x66903142486745a85d18,49,60),(0x42b06caededbbc0be5c,52,52),(0x58a3bda0e02e05b82478,52,60),(0x5f5725b0b785244250c,55,55),(0x2c17effefaffaa914b0a,55,56),(0xa0324303f8968ee2ffe,56,56),(0x1e11643941b5c91afa26,56,59),(0x3d30c61ce2a0a1411246,56,60)]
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
theorem conclusion : AffineWireTree.Solves t6038 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6038

namespace W113Vega13.C08.N6039
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6039
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6039.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xbba4f51327606c423fe4,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0x1b6d3c2d32985daddd36e2,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x5ac6c40c84f13ed54d3a6,0x1000120101100,[.raw 2 0x1fdf75f 27 0x12e027d367d3103a92f112b0726781e461d141a3218780d05d515]⟩,⟨2,0x327936a64725b19ae3a940,0x200100111100,[.raw 2 0x3fdf55f 12 0x13c0131012e06012f020c04]⟩,⟨2,0x1581ed78518c270b73a20,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13c020c040131012f012e06]⟩,⟨2,0x27680c4b278e1cbf374754,0x100100111200,[.raw 2 0x37df57f 12 0x13c0131012e060138020c04]⟩,⟨2,0x13f9ff42eba382418e5470,0x110100201100,[.raw 2 0x35dff5f 26 0x13502012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0xa04de8a6c318d3f6539c,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0xa1d54caa70d26f604b074,0x1010210100110,[.raw 2 0x1df77d7 12 0x13b0224040131012e012d06]⟩,⟨2,0xbd4a509250b43aa7e0480,0x1012010100110,[.raw 2 0x1df77d7 10 0x13b020131012e012d06]⟩,⟨2,0x5188773611b280543c544,0x1012010101110,[.raw 2 0x1df7757 10 0x13b0131012e06012d02]⟩,⟨2,0x208b719404cf5d90a8a82c,0x1001010120100,[.raw 2 0x1f777df 8 0x139020131022404]⟩,⟨2,0x7feb63d0b511443d406c2,0x121001011011,[.raw 2 0x377dd75 6 0x13102013302]⟩,⟨2,0x3cb3e866019f8040d7b4,0x111201010001,[.raw 2 0x357ddfd 12 0x1330131012d06012e020104]⟩,⟨2,0x4f3558e2228d4b59181a,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0xacff5009042715e3d152c,0x110101021011,[.raw 2 0x35ddf75 8 0x131022404013902]⟩,⟨2,0xd0c2f6ba3c0ebc5b3d408,0x110201011011,[.raw 2 0x35fdd75 12 0x131022404013b012e012d06]⟩,⟨2,0x4d769a825c7a4c2a039e8,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x599faae5fbc4ca3374a84,0x1211011000011,[.raw 2 0x1d75ff5 12 0x12f020c04013c0131012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6039.length) := [(0xf8aeb2a99caca46f2383c,3,41),(0x722d0fb9eb9c4b57a77d6,12,43),(0x28ab44f7deb293e3f13c18,13,49),(0x11907d4c376b35cc01f51c,13,52),(0x493d6bf56660fcb915f904,13,60),(0x2dad9cf753e95918e93784,14,14),(0x32b2b023f43b3fca1a17b8,14,45),(0x3f6fe65f62938377eaa43a,14,49),(0x1151f5563f44e340eabe28,16,49),(0x629ad19fc0f8de17cc7e,18,43),(0x1ddc2509a16de4c48a5440,18,45),(0x38ba0e769332fa1050830c,18,48),(0xd779d04d2635faa166956,18,49),(0x673aa5320337d0af90edc,18,56),(0xe978c51280a70f7bbff76,19,55),(0x1ced53c2a3e7099c799284,19,56),(0x4b672be85e05363476676,20,44),(0x3076886b3fb969e4dc8c14,20,49),(0x257b34e785c501193c8954,21,46),(0xd119cb21e40bd4eb9b432,21,55),(0x3e3f70bd96c93bfa8e9210,21,56),(0x1bb9a09018ec95ef47ec4,22,46),(0x688b57433581072efe48c,22,55),(0xa3ab885d00363ea6e3be30,24,35),(0x2ccecd0ecee2fc3e8a0fc0,24,47),(0x4024771b1b1368fca8428,25,43),(0x13a85a7fbd67830aa02844,25,48),(0x82ada76e5495c53fc7f562,25,55),(0x99755db8079e20773d4e58,25,56),(0x33d3a4f1b464e915226e00,26,35),(0x8e28f9979961c482bdba2a,26,46),(0x1c53a6697c8092652ac76c,29,29),(0x1cbf7f00b7c620a98a271e,29,44),(0x1d9ab41780b5776b4df534,29,53),(0x330c2050b5516c2c4a45bc,29,56),(0x250b78d6f7f0058a34f2e,30,53),(0x1cc4e53f227d9af9fd5554,31,48),(0x5039a1cedcca083d277dec,32,53),(0x85827119df62fbd962eaa8,33,35),(0x32b2461981ca9e1103fd64,33,53),(0x9fc0e615e54c6ef6c0da2,34,43),(0x1be67ef43bd8d4d60af5c,35,42),(0x193e35a414b213dc2e468,35,43),(0x6bbff62ff2cf8ad03260a8,35,60),(0x289263b622794557bf9642,38,46),(0x33ebd7e29274323eeec9e6,39,53),(0x2dcc28cc47523d8b48f,40,43),(0x15ad705d7bcc5cd377ffc,40,44),(0xaa8e273e55aa4775ced23,40,49),(0x238f2a174e6237b585e12,40,60),(0x1dd07faf8d5a3b0994c8e0,42,46),(0x3bdec09471edba0efc453,42,49),(0x3cf509809d783fd96b63f,42,53),(0x3008246436e99fe07ec3,43,43),(0x15d07791d96b8076d58d3f,43,44),(0xda3ec21213ae4e2eea3f4,43,46),(0x973d9869fc5c7f5803487,43,53),(0x67b9b85d60de228aa0f,43,57),(0x316bf285311f47af9b3a,43,59),(0x13f9ede46f6a79eb6566209,44,44),(0xf8e8f7405e5980374b520b,44,59),(0xad468aea0fb72d2fe1de3,45,45),(0x8a108e2a89afaf8e5448c0,45,55),(0x9d1ce3fed88f43847b5666,46,54),(0x1be86a1d538e2b3859a43b,47,55),(0x5f2117963c6cb4131e863a,47,56),(0x6d97cd809fffba6d9f72be,47,57),(0x6e9428e106ed24fb60d6b6,48,50),(0x1b4c798b708e54a84fb173,50,53),(0x8682e8826330eab46e69a8,50,55),(0x1055c5a2805c291f57bb5e,52,52),(0x70bc1d6a508508a95d89ff,53,55),(0x1acfaab5166773297d2774a,53,56)]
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
theorem conclusion : AffineWireTree.Solves t6039 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6039

namespace W113Vega13.C08.N6040
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6040
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6040.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x131b5bbaddd9597b34d60808,0x1000120101100,[.raw 2 0x1fdf75f 27 0x12e027d367d3103a92f112b0726781e461d141a3218780d05d515]⟩,⟨2,0xcc05977a322a374c3ce1faa,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x3265c322dab8e846ed08ff6,0x211001011011,[.raw 2 0x3d7dd75 29 0x13102413a193919373c3514330f30282e192d012b0e100e0d320c4619]⟩,⟨2,0x3108d9066c68543fd6d71e2,0x1211001011011,[.raw 2 0x1d7dd75 31 0x131020c043c3a1939053723350f330a30282e012b08200a1d0610040d2d19]⟩,⟨2,0x63fb9cd3b26390f100a5970,0x111001021011,[.raw 2 0x357df75 8 0x131020139022404]⟩,⟨2,0x144173aa40e99980a74d3c3a,0x200100111100,[.raw 2 0x3fdf55f 17 0x193a19351930012b0126190b012f020c04]⟩,⟨2,0x2f02eeb12413daece25b8d4,0x1200100111100,[.raw 2 0x1fdf55f 17 0x193a19351930012b0126320c190d012f02]⟩,⟨2,0x2c572f547ad210e6c8fdef8,0x1000112100100,[.raw 2 0x1fd77df 10 0x137012f012e06013102]⟩,⟨2,0x3c32abaf04c9ebf7074acd6,0x100100111200,[.raw 2 0x37df57f 17 0x193a19351930012b0126190b0138020c04]⟩,⟨2,0x4c824dd8b1a4b70a4729212,0x1010210100110,[.raw 2 0x1df77d7 12 0x1330201040131012e012d06]⟩,⟨2,0x15793b3628424a5302de6c0,0x1000120110100,[.raw 2 0x1fdf5df 12 0x1390224040131012f012e06]⟩,⟨2,0xe2c20b65f7df4d9dc6ce5a0,0x110100201100,[.raw 2 0x35dff5f 23 0x1350201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x97865a4dcb0ba89bc548958,0x1001010120100,[.raw 2 0x1f777df 8 0x139020131022404]⟩,⟨2,0x1f0076a1ae9d38e7563209c,0x110200101100,[.raw 2 0x35ff75f 33 0x13502373a373819372d313c3001c82e012b3e1d08190a180e172c0d320c01871b]⟩,⟨2,0x88f8923676885e96b6937c,0x100101200100,[.raw 2 0x37ddfdf 39 0x13a0137013506323402de3132304b2e152b0b28322701fa235a19281601be145a10460d04f11b]⟩,⟨2,0x60bf0faccbd814637c81e7e,0x1011011000211,[.raw 2 0x1d75ff5 17 0x138020c04193a19351930012b0126190b]⟩,⟨2,0x672618cdf8e6892104246f6,0x1100100111002,[.raw 2 0x17df57f 17 0x193a19351930012b0128320c190d013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6040.length) := [(0x6d82308c0bee07bbb9900b0,3,41),(0xfa91b1ae76203d3a9da19a8,3,42),(0x20c61c0ef407b6769d81fdbc,13,13),(0xc727bb1adb9f3159f7b50c8,14,14),(0x6f5ba8cf771e99983432d4,15,43),(0x235fd03804201cf8c02a4042,15,46),(0x203f90c4db0788f89b703442,15,53),(0x835fad728895ce626d9af0,16,43),(0x11efefe7d0961917d13198e4,16,48),(0x12b4f1b1556af620b42f440,17,17),(0x366df7aaee0b81bd6fb6dac,18,20),(0x1aa6d3ee7947ccf828a3e12,18,43),(0x315540959e004bee6a4155ba,18,48),(0x247edc0aa593c086cb2be6e,18,49),(0xd295eb620c454817aeec9f8,18,56),(0x7fc5077d81af2db1040e8ac,20,21),(0x4dbf93f56807bb188d80d24,20,22),(0x15fba87a7a0e6c6a1e33afc,20,23),(0xe3e208d75a2f22d341dadd8,20,58),(0x7cea7b390c1b474b1bfde6c,22,29),(0x33125dca2067a3418fc5e4,22,42),(0x41c76a70383d9961813f5e0,22,46),(0x84b56ad15595d234b2e474e,22,55),(0xa63813ff53225c3519dcfe8,23,57),(0x181742ec35481eb39f4bf904,24,25),(0x18b6c336118bc9d027687294,24,44),(0x13885ed90f65f3be98ad616c,25,25),(0xebcd5b34c1d5b12273ce4a0,25,29),(0x92c46c8b1bde0e4e0b2b4c,25,43),(0x85039220fda06a24298aaca,25,55),(0xbb3a1704bc8dda9094ec1fc,25,56),(0xc63ddf1f53eba357d2c9c6,26,46),(0x66b4416f52c0464492367a8,26,48),(0xdac67b5fe772bf5e988e034,26,53),(0x12dbd9632972e3f995cf820,26,55),(0x108c7eeacf96792fa89f5976,26,58),(0x464246518d1e3e200534b64,27,58),(0xb6e5682fb68d0aace90cfe4,28,29),(0x1c83a3bdb54fb9a3c75bd4ae,28,55),(0x1674364624933c967970f354,29,29),(0x3c158ca4df8101b2913f11e,29,45),(0xac1e9ba84ff493d924a742e,29,58),(0x13781c181a27c709c2f412a,30,43),(0xd789d9eee3fc30611ed6438,30,48),(0x2865e1404988a6776e4448ec,31,53),(0x345c141727b9621eb7e7dd60,33,35),(0x2179de111b9f13a1a4cbc20,33,49),(0x42cd86c80c29fa27c8c51c8,33,53),(0x3294175f578624d6026f65e,33,58),(0x2060dd46c71d2e03a2a6862,35,38),(0x2089188a8a9b3607c6a0ac,35,43),(0xd97dfec291e0bcbe771acba,38,46),(0x4749f89ea32dff99ea7818b,38,53),(0x2445b65f3893760e8064a37,38,55),(0x66824e6a808debe9a2d6934,38,58),(0x2af5cf75533beb9e74f3ec,40,43),(0x865b1bacfb1cc2f998bb1a4,40,49),(0x511ff7fa654419b68a5bbf,40,55),(0x5ac5137aaa07f190219d5,40,56),(0x6a23d50daae8040e6f129,40,57),(0x99de43ad6068facfb033362,41,46),(0xd7e3e2e0593bc9dc014ece4,41,53),(0x4229c753dfa3338abea3977,41,55),(0x54e651ed1d07e786f987530,41,58),(0x3dd543804f43783f4d775f,42,43),(0x3412eeb0d865ca55d5d1b8b,42,46),(0x27bbc9bd248d305e9fde47d,42,48),(0x532764834b431d87d3a2b9d,42,55),(0x574eceffa3a167b441cdb24,42,56),(0x599aa2d130c78ec401aea83,42,58),(0xdbfb6c9d145ac0c96af2e,43,43),(0x64f684104e1775bd6963cfd,43,46),(0x476146ca7ee4c6d0496b43d,43,57),(0x1bb7aac820849867935c854,43,58),(0x8df5ae93d1f1ced8dee55a5,44,44)]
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
theorem conclusion : AffineWireTree.Solves t6040 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6040

namespace W113Vega13.C08.N6041
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6041.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x72c72,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,39926,0x111012000011,[.raw 2 0x3577ff5 10 0x12f0201370131012e06]⟩,⟨2,93933,0x111021010011,[.raw 2 0x357ddf5 27 0x7d367d3103a92f112b0726781e461d141a3218780d05d515012e02]⟩,⟨2,96501,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,3483,0x111001210011,[.raw 2 0x357ddf5 19 0x1931012a012978230a20181d0a1a550f012e02]⟩,⟨2,0x25899,0x111201010001,[.raw 2 0x357ddfd 14 0x1330131012d060130012f012e06]⟩,⟨2,13572,0x111012001011,[.raw 2 0x3577f75 10 0x131012f012e06013702]⟩,⟨2,76311,0x1001010120110,[.raw 2 0x1f777d7 11 0x136021939012b01261907]⟩,⟨2,52391,0x111010201011,[.raw 2 0x3577f75 12 0x131012f012e022208013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6041.length) := [(6970,0,0),(12152,0,1),(12380,0,2),(12414,0,3),(14471,0,4),(13234,0,5),(12887,0,6),(12428,0,7),(13183,0,8),(13016,0,9),(12600,0,10),(13258,0,11),(12349,0,12),(5742,1,1),(13082,1,2),(13300,1,3),(13475,1,4),(13797,1,5),(13185,1,6),(12088,1,7),(13814,1,8),(13340,1,9),(12704,1,10),(14300,1,11),(12157,1,12),(6660,2,2),(13364,2,3),(12489,2,4),(13266,2,5),(13261,2,6),(13092,2,7),(13315,2,8),(13260,2,9),(13216,2,10),(13326,2,11),(13096,2,12),(6685,3,3),(12387,3,4),(13188,3,5),(13237,3,6),(13272,3,7),(13199,3,8),(0x40d5ba,3,9),(13284,3,10),(13248,3,11),(13278,3,12),(6996,4,4),(12661,4,5),(12780,4,6),(13247,4,7),(12596,4,8),(12737,4,9),(12957,4,10),(12333,4,11),(13263,4,12),(0x1169da,4,46),(6361,5,5),(13024,5,6),(13509,5,7),(12747,5,8),(12912,5,9),(13269,5,10),(12685,5,11),(13634,5,12),(6511,6,6),(13205,6,7),(13025,6,8),(13033,6,9),(13097,6,10),(13015,6,11),(13273,6,12),(6218,7,7),(13554,7,8),(13272,7,9),(12898,7,10),(13914,7,11),(12477,7,12),(6380,8,8),(12925,8,9),(13286,8,10),(12690,8,11),(13649,8,12),(6504,9,9),(13152,9,10),(13002,9,11),(13387,9,12),(6510,10,10),(13452,10,11),(12926,10,12),(0x3839f0,10,35),(0x2c687f,10,45),(0x9deea,10,46),(5943,11,11),(13486,11,12),(0x1eb012,11,57),(6067,12,12),(0x1985c9,12,32),(0x2d19e,12,33),(0x242be,12,43),(0x236f74,12,49),(0x1cbe29,12,52),(31898,12,56),(0x1fa6b7,13,35),(10784,13,43),(0x488e2,13,45),(0xba549,13,57),(0x11d7aa,14,35),(1330,15,43),(0x79d12,15,46),(0x4fd30,15,48),(0x6526a,16,35),(0x2136f,17,55),(0x94dd2,20,46),(84685,20,52),(0x51f09,20,55),(0xd1e16,21,35),(0x93efa,21,57),(0x6336c,22,56),(0x2623f,22,57),(0x1e6d4,24,55),(0xca329,25,45),(0x534a0,25,48),(0x11a511,25,52),(16584,26,55),(0x3109f,28,57),(1509,29,43),(0x52894,29,46),(0x811ea,29,48),(0x9a3a7,30,35),(0x1d429,30,48),(0x32134,30,53),(0x23bcc,30,57),(0xe4771,32,46),(27476,32,53),(0x7887f,32,57),(18416,35,42),(0x121609,35,51),(0xa9207,35,56),(0x5e2bd,35,57),(20596,36,43),(0x6bc85,36,48),(0x2a542,39,48),(2749,40,43),(138,41,43),(3117,43,43),(0x23d36,43,44),(66841,43,48),(0x242cd,43,53),(0x144c79,44,44),(0x101b90,44,48),(0x922c7,44,49),(0x1b6aab,44,53),(0x2f47a,45,52),(0xf41e1,45,55),(0x25d025,45,56),(2841,46,49),(0x1eeb7,46,54),(15896,46,56),(30994,48,51),(0x2e862,48,54),(87420,48,55),(0x2ad3e,50,55),(66318,50,57),(0x87fc1,53,56),(0x39de4,54,55),(0x765b4,54,57),(97099,55,55),(99028,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16101,![1,-1,0,0,0,-1,-1,-1,-1,-1,-1,4,4]),(1304,![6,-6,3,-2,0,-11,-7,-5,-11,-13,-6,40,39]),(60510,![3,2,4,0,-3,0,-2,-2,0,3,-3,1,-2]),(1387,![20,40,3,-2,-14,-19,-4,26,-19,-8,10,-30,25])]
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
theorem conclusion : AffineWireTree.Solves t6041 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6041

namespace W113Vega13.C08.N6048
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6048
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6048.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x83e77bffcf07f4b20ae,0x1200100111100,[.raw 2 0x1fdf55f 35 0x4b3d01af3b323919380196357d2e192d082b032614212811500e01fa0c02ac1b012f02]⟩,⟨2,0x15e944cf655245f6a2ba,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0xe0990b9d944e08ee5b2,0x1001010120100,[.raw 2 0x1f777df 8 0x13c020131022404]⟩,⟨2,0x1194d15ef49147e2dda,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xc9b71cc277e5d8cd0,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x2068376956d6dd6cdac,0x1010210101100,[.raw 2 0x1df775f 12 0x1380137013306012d020104]⟩,⟨2,0x3b6ae1f4767ff27b718,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x602038301f99e46d35e,0x110101020111,[.raw 2 0x35ddfd5 19 0x1939012b012914210a200a1b0a0e4b0f013d02]⟩,⟨2,0xd38e0be6f32e1e5d86,0x200100111010,[.raw 2 0x3fdf577 40 0x13b0201963d02c53801af3701af3501963301962f192e01af2d082b012802260a1501e60e03901b]⟩,⟨2,0x977094081ba9e6fa64,0x121001011011,[.raw 2 0x377dd75 6 0x13102013302]⟩,⟨2,0x5b9917474d64277b3a,0x111001012011,[.raw 2 0x357ddf5 6 0x13102012e02]⟩,⟨2,0x31625615ec527349b68,0x100101211010,[.raw 2 0x37ddd77 33 0x13b0138012f067d3d193c01963501963301962d062b012846163c153c0e02c515]⟩,⟨2,0x1df3a06c923ace20a76,0x110101021011,[.raw 2 0x35ddf75 8 0x131022404013c02]⟩,⟨2,0x5f2122da221afb05216,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6048.length) := [(0x326b8208a365e30234a0,12,14),(0x168ecfa9691e8563d8fc,12,17),(0x4901806b05b9a6563e70,12,33),(0xc7914c3ad6f6ceea840,12,43),(0x877d7fb649a17dc6ec8,13,49),(0x23d4dbf1dabbdad4ee0,13,53),(0x51bd90f116bc258e678,14,14),(0x403424364aa1faba1020,14,35),(0x361a8b99413c1da824,14,55),(0xcb59f23d28af9d03ce4,15,61),(0x134958242098dae5443c,16,35),(0x14b7bff911d415fbf916,16,57),(0x2ae2b539be089f21ecee,17,53),(0x180607173d539b9d1242,17,61),(0x307377b3660c4c0e910,18,57),(0x94b5a41af949d33396c,18,61),(0x34f5c4975dc3994bdae8,19,35),(0x177b1a0e2aee2156260c,19,56),(0x729c6d9035d7667122,19,57),(0x5356f456b856f7bef7c,21,27),(0x1237c28c80b1dd8dbe6,21,39),(0x4f072a2c5e64798d52,21,43),(0xdce145e49873e5692c8,21,45),(0x14cc3518d45871b1d2d6,21,46),(0x5a528a4f6046973d1fc,21,47),(0xac68ab1f939fa20f7a2,21,60),(0x22ce0d00380fcc4d64,22,43),(0x384b84545a82d6d225c,22,45),(0xbccfa4c541c2169022,23,53),(0x18e3f13acda5d4b4bbe2,24,46),(0x217ec34a99e865be33be,24,53),(0x1a152824457251d7c92,25,43),(0xe2aeb44d198867322fc,25,45),(0x1aec4f4711e86b85545a,25,52),(0x8b49f477fea3945fe42,25,60),(0x1e32f8d0745423e6101c,26,46),(0xb7f51d824e551ca35ae,26,53),(0x8a423a38343ac21a9b2,26,61),(0x2e5f055a7f8b1d879e4c,27,46),(0x1d8a18713d090a67e90,27,47),(0x981d867a1c7942e4c3a,27,53),(0xce6e3343d0ee5476d28,29,32),(0x9df6ad8f44560680850,29,33),(0x2b87041958196504d782,29,39),(0x2391514e68b3893bf02,29,43),(0x2393fad30e4030f16be4,29,45),(0x664aa338c066e60c298,29,49),(0x2ff15996438a5871d36,29,52),(0x5dba97d98b45f8451c0,29,60),(0x27963126932a29d47a8c,30,46),(0x5cd151657077aee6a8f4,31,35),(0x19a5053daf2161e51964,31,53),(0x5a47e110db41ff1dfb4,32,46),(0x6ca9743569617e55f56,32,56),(0x51fed76cf18cda590d6,32,57),(0x2ee880ae400ecff936c,33,53),(0x8e0f327839994e33d60,38,46),(0xf52a44aa73f158f19,38,53),(0x4544fd6d4b78a81faa2,40,49),(0x3206f5e57e9388ac53f,40,53),(0x2b312dbc92525be8473,40,56),(0xbbb4e7100fbf3f5e7b,40,57),(0x2b9545959d2a1103e75,40,61),(0xf96ef6906290f83278,41,53),(0x1fc92a1cd91f346d33d,41,56),(0x39da939e8de18a29753,41,61),(0x1b8ab18e0f30ab6833b,42,53),(0x15aa77f536d9227526,43,43),(0xa24b67444807160cfb8,43,46),(0x8f552ea50dbcd736b6f,43,53),(0x1977213e5c6fdd8d46b,43,56),(0x484a66c787d2a538c23,43,61),(0x4d3315582556c7a44d5a,45,45),(0xa7b0b1c857adf32d6a1,46,60),(0x3ee5324ce5ecf055cfb0,48,56),(0xee2b68d05a89c6bdecc,56,58),(0xfd71ba75e5eb778811f,57,59),(0x1d8071bed2465386855,59,59)]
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
theorem conclusion : AffineWireTree.Solves t6048 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6048

namespace W113Vega13.C08.N6050
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6050
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6050.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x12cc87ca8233bc167847afc2,0x200100111100,[.raw 2 0x3fdf55f 17 0x13e013c013b01350202020b012f020c04]⟩,⟨2,0xc67f4feadb37dc20b78fa64,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0x83a5fd18df6592d8168d328,0x110201010011,[.raw 2 0x35fddf5 16 0x13e013901330131012f0a012e020904]⟩,⟨2,0x1a219e7bc04ba18959b9006,0x111001210011,[.raw 2 0x357ddf5 19 0x1931012a012978230a20181d0a1a550f012e02]⟩,⟨2,0x58da126477b76aca3e0406e,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x17c29d7af756081ef77b33c,0x111021010011,[.raw 2 0x357ddf5 31 0x19374b364b3101af2f092b04263c1e1e1d0a1b0a1914183c0d02f719012e02]⟩,⟨2,0xa1e40bfdb6972982ff267da,0x110201011001,[.raw 2 0x35fdd7d 16 0x13e01330131060139012f012e020908]⟩,⟨2,0x1635d9a0e7c513be26c9f2a,0x1000100111102,[.raw 2 0x1fdf55f 27 0x7d3d643a643001fa2e102b012a0a213c163c12281103c215012f02]⟩,⟨2,0x20de0177cdfb3ad6c630e9e,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x2c9eb97c8f099a7bde44a6e,0x1211011000011,[.raw 2 0x1d75ff5 17 0x12f020c04013e013c013b01350202020b]⟩,⟨2,0x6e3193a276c04241c9b054,0x1000201111100,[.raw 2 0x1ffd55f 23 0x138021e3955371e33052f1e2e1e2d01290c1d0a1b5513]⟩,⟨2,0x4c6d1b7bf9b7b3ac9ad295e,0x100101011002,[.raw 2 0x37ddd7f 28 0x13e0201963619354b33062b0b2a14201e1d01aa160a151e0d048d15]⟩,⟨2,0x78859b978b959806c78fdbe,0x200101011001,[.raw 2 0x3fddd7d 30 0x13e024b3c463b0f390a374b35052f012a0a2550231c14300e1a0d019b19]⟩,⟨2,0x31ba3142358c9cf4984c40,0x1001010120110,[.raw 2 0x1f777d7 10 0x13602013e0133013106]⟩,⟨2,0x3152cf21212eb12a4475592,0x1001010121100,[.raw 2 0x1f7775f 14 0x13402013e013901330131012f0a]⟩,⟨2,0xe769c06fb01f9c41554fae,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x12dd26bdd8c4083ee9e83ae,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x54ac5b1c71d0df0f8ac8922,0x1001210100110,[.raw 2 0x1f777d7 16 0x139012f012e020908013e0133013106]⟩,⟨2,0x27579cb1fb1331fb08a39ba,0x1011010120110,[.raw 2 0x1d777d7 10 0x1360133013106013e02]⟩,⟨2,0x38d5e5ed3550e9b2a1db42,0x1011210100110,[.raw 2 0x1d777d7 34 0x643903a93602c533042b152a0429042601aa1d281b281503cc14280f0ca719013e02]⟩,⟨2,0x7b2697fa8a02e260d14f8,0x111020010011,[.raw 2 0x357fdf5 31 0x1e3c0a3b053928370a33012b0220021f041e0a1d020e080d3219012e020604]⟩,⟨2,0x1dbcf13d745f9b1f3d2d9f4,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x40de3d81578b5db7c4c64ea,0x110100201100,[.raw 2 0x35dff5f 23 0x1350201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x376f1ac60d30773f7c8de3a,0x110101201100,[.raw 2 0x35ddf5f 40 0x13502060402c53c643b02c53904a63701c82e122b0d29028e1932180182165a130a10280d0aad1b]⟩,⟨2,0x1c5b26d3c66eb335b61fd06,0x1001010210011,[.raw 2 0x1f77df5 40 0x2c53c643b02c53904a63701c82e122b0d29028e1932180182165a130a10280d0aad1b0135020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6050.length) := [(0x3d5c3b9df6e318c17ee7e0,3,38),(0xdccf78a10731723d9ee1080,12,43),(0x627d59fe541e0512a5514e8,13,14),(0x782e0b377bbe2f30ba90c44,13,49),(0x126d5feaa1ba70ebdcd2ab04,13,62),(0x17d8d5489d9ef7c57130cdec,14,14),(0x9576e5a43fdfc6d6fe34ec0,14,16),(0x2cb18f40f8a76522fbae480,14,18),(0xc5c76890d8e6528a87188d0,14,22),(0x2bef932dad2d60a2555eee,14,40),(0x5174dfd97f2209df215e364,15,46),(0xc68b55cd38f0a49dbda50de,16,48),(0x85f40bded61668bf5317f9e,16,55),(0xc0cae89fc4547a4368de1cc,16,59),(0x478c177b7691c0c3864d598,17,17),(0xa4504ea14117f30f1c9d47a,17,49),(0xb052e4982cc69797a707d88,17,59),(0x55c9a3986b849b4e9fe64e0,18,32),(0xbed62441d9118b160030de0,18,60),(0x1188c0890059fe4aa4ae1200,19,56),(0x562a03b006c91ec4e0ee47c,20,59),(0x339c3e498a4b8250340be62,20,60),(0x297198d3f2e8633d1a73904,21,27),(0xf7f121a42098a76025e5ac,21,30),(0x66833e7e2e4e7848580ca44,21,32),(0xde3bf995a58a7a7a6039a2,21,43),(0xadfbc1750724c975a7448c0,22,57),(0x6b6f091b41f4fc2b35083f8,23,57),(0x27089d04465c318e0015efcc,23,60),(0x201b717d027f29de8b57104,24,25),(0x111ccdc949e101ecd09a1894,25,27),(0x16bd1d1a8c88aa91ffd80e8,25,33),(0x98634c3b769723857f4582,25,43),(0xf56d7ba7c93517d166132d4,25,54),(0x1e834afdfcc4cd99694b6be0,26,59),(0x1ad7e5cb57ab4b71bfb1af8,29,29),(0x167dbb38a1a5cd1886b7ce20,29,45),(0x46c3ebf382d686190d4ed64,30,50),(0x6ff407979d2a04107ac2b7e,30,56),(0xa5560089f26431954a80,31,35),(0x2d0f90b4671e48fd85f40114,31,53),(0x22fe4f6008c13a25dda8734,32,42),(0x44f7bd07b7a417a3814bce6,32,44),(0x22783b8bed3a6905df12caaa,32,53),(0x2020fc58e5cfc87570add5a,33,59),(0x22abbdf65743a72324876336,33,62),(0xe892e09480f593c7f9ea9e,35,38),(0x2e3516166e436bed4574510,35,42),(0xe96bca5f52dd2e3b9ab9fc4,35,43),(0xb92a40ce234c31ce2203e0b,38,46),(0x191bb0d3c3d3c83f1905c0f,38,53),(0x26df115154c9111b64b9a7,38,56),(0x23673c34ee2dbcb3645756c,38,59),(0x12f6edc091ec0123759180f,38,62),(0x4a30cc8b78d7db209108d85,40,49),(0x1e055332a20930e2a86729,40,55),(0xc0ef67be8cf74594853821,40,60),(0xaedf31732fe382aab46be9,41,46),(0x231d369ba4eb74e1404b26,41,49),(0x191242336b0076b5cfa01ce,41,56),(0x3906810c95be92ddf7ec75a,41,62),(0x5af0770919c43f6b3edecf,42,56),(0x23b416609357ba5a2fbf1,43,43),(0x96899b26945dcaea5d6fc7,43,45),(0x3919d1c3ead0e3c3189685d,43,46),(0x5dcdd834310ea616627d0d7,43,53),(0x7fd6c99ce6ce55e8d161477,43,62)]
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
theorem conclusion : AffineWireTree.Solves t6050 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6050

namespace W113Vega13.C08.N6052
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6052
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6052.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2e880eb7788aeeb637846,0x1200100111100,[.raw 2 0x1fdf55f 28 0x503f283c143b28351430282e032b10211e110e10180e01af17012f02]⟩,⟨2,0x564ed4d84348b2236596,0x1000101121100,[.raw 2 0x1fdd75f 29 0x138021e3c0a3b053928370a33012b0220021f041e0a1d020e080d3219]⟩,⟨2,0x210927e60be65dcdec6e4,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0x30eb8c51f9379bfe111a,0x1000100111102,[.raw 2 0x1fdf55f 27 0x7d3d643a643001fa2e102b012a0a213c163c12281103c215012f02]⟩,⟨2,0x10907963025bd719949c8,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0xf5766e3dcd75bfcf9ff2,0x110201011011,[.raw 2 0x35fdd75 12 0x131022404013e012e012d06]⟩,⟨2,0x34f075cfdbaccfe21cc0,0x121001011011,[.raw 2 0x377dd75 6 0x13102013302]⟩,⟨2,0x29301b64410d71d584efe,0x1001010120100,[.raw 2 0x1f777df 8 0x13c020131022404]⟩,⟨2,0x2eb9249d24565b51346e,0x111201010001,[.raw 2 0x357ddfd 12 0x12d020a040130012f012e06]⟩,⟨2,0x50137622e6a6032a3190,0x1200100111000,[.raw 2 0x1fdf57f 10 0x13f02013d0134012f06]⟩,⟨2,0x1ecfa314daf8e6a70d11c,0x1012010101110,[.raw 2 0x1df7757 10 0x13e0131012e06012d02]⟩,⟨2,0xdc3ae63bbece86564c38,0x211010000111,[.raw 2 0x3d77fd5 14 0x13d013c013706013f0138012f06]⟩,⟨2,0xc8b0231f95268144dfa6,0x102101011001,[.raw 2 0x37ddd7d 10 0x131012e012d06013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6052.length) := [(0x15a682a22774d0dda0e8,2,25),(0x51335effa812a11f29bc2,13,49),(0xf4deb6a53460d27a12cc,13,56),(0x1c30fc22fefb9b52f7a04,14,14),(0x10431cd71a279b41b91bfc,14,35),(0x10f099cc12f17a2cce9ca,14,56),(0x7d5f1d7315fdd77785fc8,14,63),(0x574fa0c3ac1b0848a530c,15,35),(0xc69d4c1d65bc1d3d4d7c,17,35),(0xcf9d648298e790ebb30,18,43),(0x10eee076ebd019350cfb0,18,56),(0x5aaf02607e9d62611851e,18,59),(0x1ae45deab082906535f32,19,56),(0x16dd5d370f03a42890b7a,20,55),(0x5f0617e77c36d735a5c2,21,43),(0x1c4c30df3d781896488b4,21,49),(0xaa895b8b18678d7d544ac,21,56),(0x217f727d97fe8b46dad42,21,59),(0x676ef8f9c3ae55a50c66c,22,35),(0xdb05a46c18eb70a688e2,22,47),(0x10f938b558f319ad31fc8,22,49),(0x14807a7ab2c5a832eb46,22,59),(0xc313c3ee9a15ef0e3700,24,46),(0x2076e500615870046df56,25,39),(0x745f6f3d4b659e4129642,25,45),(0x201486045ac9992175560,25,53),(0x8c2891a2470a7c79ed6ae,25,60),(0xf65c520f69f965135b28,25,61),(0x325dd9962ee29293b3da8,26,35),(0x8bfdc0db0956d57189f0e,26,46),(0x15e0b59fa04010b16d3ec,27,46),(0x23e6b1e043845476eed20,28,46),(0x20666d267439e59469c48,29,32),(0x389c7bd4427f2f388771e,29,39),(0x72fef5cc9e4564f29924,29,43),(0x88d70460c1a838f44c854,29,44),(0xf979bb703e876c8dda7a,29,47),(0x19f3f462b07eb6182b69e,29,59),(0xeca0047db4c20d3959c0,30,46),(0x929b3f3b7401e382b1826,32,46),(0x1dae9641da950b3ef2e4c,32,53),(0xa17cbfc8602e956a17734,33,35),(0x8c7a724197782373c9a2,35,38),(0x75905509aa327cfb3fe8,35,40),(0x651ced23439c971628c6,35,42),(0x264984c375451fc58f32,38,45),(0x2d92bbc741972a938d5de,38,46),(0x42bf2ec849e981055a4d,38,53),(0x28c1ca5f2117f2c5a67,40,43),(0xaddac6b1b79bb2d0774c,40,49),(0x1139b230c1a6e3265899,40,55),(0x1d744ae2fa67f077913a,40,59),(0x4970140d422ebf4bd1b9,40,60),(0xfa40453315c2e736cd60,42,46),(0x1238b5a552005a38474,43,43),(0x1afd4cfdf86c1fbfc90e4,43,46),(0x5c9533198635edfe6d88,43,47),(0x2e9d36ec59aae331a26e,43,53),(0x61136b4868fa1339887c,43,55),(0x8bfd996bc5719d0d2a83,43,56),(0x648f7cf5c7b7ff6bc2f,43,61),(0x1bc345fa6bbb1eccd16ec,43,63),(0x1691749ea347eb174737b,44,44),(0x728e5ff9e8dc782b842f1,45,45),(0x13f4b6f16e0b69e4d1380a,45,47),(0x4a69f77b3e61a483410bb,45,60),(0xa92892e199db7046596fb,46,50),(0x3fd521fe24db798611ac8,46,59),(0x3b1bd1834e0d9fc939c4,48,63),(0x39bf4d8e0e08fe21c6a38,49,56),(0x88845e68cbec92103a884,49,58),(0x684f1b457b170950609e7,49,63),(0x2568998391b0c0e421939,52,63),(0x34462cb00bb70f2744129,53,59),(0x3047ed9eed7dd745e8652,56,58),(0x243b60d0fa6b05345501d8,56,63),(0xbe084c6438bcb6a0dcf0a,59,63),(0x72e49ad507883e8e01c0b,61,61),(0x4b021c64842e06c8a4c8c,63,63)]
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
theorem conclusion : AffineWireTree.Solves t6052 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6052

namespace W113Vega13.C08.N6053
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6053
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6053.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4246e63,0x1001210100100,[.raw 2 0x1f777df 12 0x13e012e012d060131022404]⟩,⟨2,0x24a974e,0x1000101111200,[.raw 2 0x1fdd57f 10 0x13802013d013c013706]⟩,⟨2,0x673d07e,0x1000101121100,[.raw 2 0x1fdd75f 31 0x13802053f1e3c0f3b23370a33012b0220021f021e0a1d0210020e080d321b]⟩,⟨2,0xcc731b5,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0x6076e38,0x1100100111002,[.raw 2 0x17df57f 21 0xa3b0a350a2f0a2e012b06120210280c1911013f02]⟩,⟨2,0x2a8d0b3,0x1001010120100,[.raw 2 0x1f777df 8 0x13c020131022404]⟩,⟨2,0x6febab4,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x37cded0,0x111001010211,[.raw 2 0x357ddf5 29 0x283f193c0f3b0f39053514322831022b0a200a1d0a111a0e5a19012e02]⟩,⟨2,0x1d777cd,0x1012010100110,[.raw 2 0x1df77d7 10 0x13e020131012e012d06]⟩,⟨2,0xa411d6b,0x1012010101110,[.raw 2 0x1df7757 10 0x13e0131012e06012d02]⟩,⟨2,0x299afe,0x110201011011,[.raw 2 0x35fdd75 12 0x131022404013e012e012d06]⟩,⟨2,0x282b976,0x11011000112,[.raw 2 0x3d75fd7 21 0x13f020a3b0a350a2f0a2e012b06120210280c1911]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6053.length) := [(99862,0,0),(0x30f7b,0,1),(0x30eab,0,2),(0x309d6,0,3),(0x308cc,0,4),(0x309e7,0,5),(0x30a03,0,6),(0x30857,0,7),(0x309c4,0,8),(0x30886,0,9),(0x309ce,0,10),(0x30b3d,0,11),(0x30c50,0,12),(0x1899d,1,1),(0x31002,1,2),(0x30a59,1,3),(0x30acd,1,4),(0x309a7,1,5),(0x309c2,1,6),(0x30814,1,7),(0x309aa,1,8),(0x3042d,1,9),(0x30c1d,1,10),(0x30672,1,11),(0x30a23,1,12),(0x186d6,2,2),(0x30a8e,2,3),(0x30a3f,2,4),(0x309fd,2,5),(0x30aa0,2,6),(0x3091c,2,7),(0x309f2,2,8),(0x30641,2,9),(0x30ae3,2,10),(0x308ce,2,11),(0x30afd,2,12),(99755,3,3),(0x309e4,3,4),(0x30b2c,3,5),(0x30b13,3,6),(0x30b1f,3,7),(0x30b21,3,8),(0x30b3a,3,9),(0x30b40,3,10),(0x30b19,3,11),(0x30b24,3,12),(0x1f04c377,3,13),(0x473b173e,3,58),(0x2b2b786e,3,60),(0x1562159c,3,62),(99607,4,4),(0x30ae4,4,5),(0x30bb1,4,6),(0x30c31,4,7),(0x30aa7,4,8),(0x30ba6,4,9),(0x30ac8,4,10),(0x309d5,4,11),(0x308a8,4,12),(0x98cfc49,4,46),(99679,5,5),(0x30abb,5,6),(0x30b2f,5,7),(0x30ac2,5,8),(0x30aeb,5,9),(0x30b81,5,10),(0x30b8a,5,11),(0x30b83,5,12),(99543,6,6),(0x30a90,6,7),(0x30ad0,6,8),(0x30b47,6,9),(0x30baf,6,10),(0x30ad6,6,11),(0x30b41,6,12),(99876,7,7),(0x30b3e,7,8),(0x30cbf,7,9),(0x30bd5,7,10),(0x309f2,7,11),(0x3099b,7,12),(99689,8,8),(0x30b00,8,9),(0x30ba0,8,10),(0x30bad,8,11),(0x30bb0,8,12),(99770,9,9),(0x30b38,9,10),(0x30efb,9,11),(0x30cd6,9,12),(0x1f9fdb9a,9,35),(99743,10,10),(0x30777,10,11),(0x30836,10,12),(0x2a7c079e,10,46),(0x1871d,11,11),(0x30c09,11,12),(99719,12,12),(0x8d1097a3,12,35),(0x4fb69706,12,49),(0xa0d9839a,12,52),(0x124de036,12,56),(0xdcb2dfb4,12,63),(0x13956582,13,35),(0x25dabf75,14,35),(0x3cb8f94,15,35),(0x9e2b87,15,43),(0x3132a16a,15,46),(0x3536d87,15,56),(0x10cf26ec,15,59),(0x71801ed,16,35),(0x346a2c,16,43),(0x44fd5,17,43),(0x14cb8c1f,17,46),(0xc78e89,18,43),(0x25c730a,18,56),(0x23f740f9,18,59),(0x2af9bd,19,43),(0x98dfbba,19,46),(0x3ff444,20,43),(0x2958a0b,20,59),(76456,21,43),(0x1fbe6c,21,55),(0xeda72d9,22,55),(0x88e1aa2,23,53),(0x84e39c8,23,59),(0xb5f5e62,24,46),(0xc9ab151,24,53),(0x72b2cdd,24,56),(0x6b8057c,24,59),(0x3b722637,25,45),(0x1c73c3d0,25,52),(0x6995733,25,60),(0x10724e25,26,35),(0x76bf05,28,43),(0xf8bbaf8,28,46),(0x18c0ee8c,29,45),(0xa0b2e46,29,56),(0x193b7853,29,59),(0x148cf492,29,60),(0x42811e,30,43),(0x5ee3004,30,53),(0x2c44737,30,55),(0x12dd162e,31,53),(0x662a24b,32,53),(0x23e0314,33,46),(0x4c5bcb8,33,59),(0x1067c4e,35,40),(0x1737b1f,35,42),(0x445b18e5,35,58),(0xaf7b0,40,43),(0x230d9bf,40,49),(0x4cf280,40,56),(0x1607900,43,58),(0xfdd89e2,44,53),(0x95ce7b3,45,45),(0x63057feb,46,60),(0xe15fa9e,49,52),(0x13a2251e,53,63),(0x557f52c,54,55),(0x1c2a1e71,56,58),(0x49ad796,57,63),(0x1352d6d4,58,59),(0x1d835d0,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xb16ae,![6,9,-6,0,-7,-1,18,11,-1,-40,14,-2,-6]),(0x36290,![22,36,11,0,-22,13,23,1,13,19,-38,-40,-38]),(0x93c86,![7,-22,-40,0,-8,4,27,19,4,6,-32,19,10]),(0x9b1f9,![24,40,30,0,-17,-5,-4,-21,-5,-24,-6,4,18]),(0xe20f2,![5,17,9,0,2,-13,-9,-8,-13,-31,9,23,40]),(0xbdbe1,![2,-40,-19,0,-2,1,-4,-6,1,28,-23,40,23])]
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
theorem conclusion : AffineWireTree.Solves t6053 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6053

namespace W113Vega13.C08.N6054
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6054
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6054.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x5cabbae7463df7ef851a40,0x111021010011,[.raw 2 0x357ddf5 31 0x19374b364b3101af2f092b04263c1e1e1d0a1b0a1914183c0d02f719012e02]⟩,⟨2,0xc26fe61b7b21ae5ff32760,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x662bb464de1f29fdea176a0,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0x96f124bcf70f93bdbebb00,0x111021000011,[.raw 2 0x357dff5 28 0x12f0201963002932e0b2b06260a1f321e0a193c180a0f320d03c215]⟩,⟨2,0x139650b1c0d27c959cc2e0,0x111010002011,[.raw 2 0x3577ff5 6 0x13702013802]⟩,⟨2,0x12de12f681a156cd5bea00,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13802012f02]⟩,⟨2,0x6244ff94b27911b733bc80,0x111010020011,[.raw 2 0x3577ff5 15 0x19391937192f012b0126190b013802]⟩,⟨2,0x2ad76d9665c8ec5232c8960,0x110201011001,[.raw 2 0x35fdd7d 17 0x193c012b012619070139012f012e020908]⟩,⟨2,0x1687881f009bed7a83a8760,0x1001010121100,[.raw 2 0x1f7775f 27 0x13402193c143905330a2f052d012b14240620041e081d0a0d3c17]⟩,⟨2,0x78ffc25015c1ed25d70440,0x111010200011,[.raw 2 0x3577ff5 34 0x193b02ac377d3602de3532337d2f192d052b062a042964230a1d641903a91b013802]⟩,⟨2,0x27834ee21add863185d50a0,0x110201010011,[.raw 2 0x35fddf5 29 0x193c143905330a2f052d012b14240620041e081d0a0d3c17012e020904]⟩,⟨2,0xe2b62abda1aad22d13a4c0,0x110101201100,[.raw 2 0x35ddf5f 33 0x1350206040f3923370a360a33052e012b1e221419061802160613040d0a0c501b]⟩,⟨2,0x51457c0e73cbd538b7fa20,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x85898d92f5c9b146ce1bc0,0x1001010120110,[.raw 2 0x1f777d7 11 0x13602193c012b01261907]⟩,⟨2,0xa461fbf22124fc34d380e0,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1ec166a5f09436d5413e80,0x1001010210011,[.raw 2 0x1f77df5 33 0xf3923370a360a33052e012b1e221419061802160613040d0a0c501b0135020604]⟩,⟨2,0x1cac40a1b5d6cc38fbe820,0x1010010101112,[.raw 2 0x1df7757 27 0x143c0a3a0a301e2e012b0f273223021f0a16080e080d3217012d02]⟩,⟨2,0xc146658527232cd4de3300,0x1010010200111,[.raw 2 0x1df7fd5 29 0xf3c0f39053714330a2e012b0a272823021904160a0e020d2819012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6054.length) := [(0x613704a617a057992048b00,12,13),(0x8b1cfc3ebd3f9e7b52ecd00,12,14),(0x1792ade2c84ec67ea5a2dd2,12,43),(0x4751213fc480cf31c2e8c40,13,17),(0x5958063f3691958bd9de4e,13,43),(0x6ebb85181c8a82269f87a80,13,55),(0x44be01d96f412f7299f720,13,59),(0x3835b0ecae252cbcd8f8c00,14,14),(0x1b8a981cd5951285cc4a07c0,14,35),(0xe751e04c9d45c5850127c,14,43),(0xcac0704b261406e3c5b4c40,14,60),(0x8f31c02c7932062f2e9e400,15,35),(0x3694aabac579ed8af91400,15,46),(0xcaae2a23c8a772a04b7ea0,15,53),(0x54e044f809001cc18ca2b8,16,43),(0x1734a2a9cdd590d5ccdbe20,16,48),(0x1788573ebbea87cafec9e00,16,59),(0xaab32ccc6d5340d64d4f7a0,16,60),(0x5b3970b6c76613d64931020,17,52),(0x282b0ba957c9ef3dc961240,18,32),(0x55046ee9fb193bc22ae42c,18,43),(0xa5126726bf57788e26d320,18,52),(0x1c92b0e5f233bb922c75c20,18,59),(0x58d21600e06905ef584b9a0,19,56),(0x4f95d85155bf11f5c521340,20,46),(0x4acf83c8cd42143bc89e00,21,32),(0x4948acab5ff341236ad6f40,21,47),(0xc639e80c1fef33fcb9f580,21,53),(0x18c004c3e8d995ef0a19580,21,60),(0xcc519f85e102c474a160c0,22,32),(0x13af07b26b1340f211258c,22,43),(0x2b8c810433d88a8ddb0cca0,24,45),(0x3111eaaa0fd713685543320,24,57),(0x1abb50d0f16193da03d1e0,24,59),(0x8bbbd3a9a32f23fbfba8e,25,43),(0x99b863324293c847e1d5c0,25,45),(0x18a3014e329ee0cf79c1100,25,54),(0x1cc0a3c438afa9143ea7d40,26,46),(0x297094dc363031f04b560c0,26,59),(0x30ad18cb1a497c2122eea40,27,46),(0x11efc0d4addd38cf61b280,29,32),(0x744b05423efd750dca56320,29,45),(0x3fd4b5851bbda04447fc860,29,56),(0x52920599743444c42abc700,31,35),(0x278d0dceac999a9b7d72760,31,53),(0x620871151c72b264fd53c20,32,45),(0x34eb3a4ffd4bcad1ab0740,32,53),(0x6ce4a77fb9ef974f1057800,32,60),(0x20dd9f484142d2dd8016e00,33,35),(0x6450c0d693939d7993ea560,33,46),(0x3c52f81c4d95e1d5d143de0,33,53),(0x31d6bf22a67bec5f60cd2e0,33,57),(0x48af8a50e56d5024750680,35,40),(0xe727f1cc1f55906fc31120,35,41),(0xa958a32279cdc06f5aa520,35,42),(0x531db6d29789d5436e55e4,35,43),(0x3adacf84629975873cb7b80,38,46),(0x5a0e5a5c9c15fadaba3870,38,53),(0x57b50db262ddaf9c73db70,38,56),(0x669be449ba037c42f99eb0,38,57),(0x208d3ad57ca895ee6f5cb,40,43),(0xa5cae3996396d6fcc79690,40,49),(0x362bc6f9854ed0e573b020,41,56),(0x268e82c6d7f3c4d6eedd50,42,53),(0x1bfa8f355a415fefeac2f0,42,60),(0xddecaac31ba2df3967643,43,43),(0x19825e448f0aa9cd6d854d2,43,46),(0x88edfeea89804ddcd47ef9,43,56),(0x106c1ca914b59c13473c525,43,60),(0x2c8f79b32039c2185a2c3e0,45,45),(0xf20f3b773c50df66a1f47d0,46,54),(0x3d61053b040a366ec8752b0,48,48),(0x179347fdef33a0d37e6deb0,48,59),(0x2300cb5e08d864008445350,59,59)]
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
theorem conclusion : AffineWireTree.Solves t6054 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6054

namespace W113Vega13.C08.N6056
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6056
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6056.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x31cd087b45bb1e80c55ea,0x1001010100102,[.raw 2 0x1f777df 18 0x13b01390137012e012d02230c0131022404]⟩,⟨2,0x37f2a98c2bf9fbe721ca,0x1000101211100,[.raw 2 0x1fddd5f 29 0x13802193c19390293377d3603a93501af2f062b062a05296e1903a915]⟩,⟨2,0x1240c51a694fafedcb178,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0x134d0fbde6af72fb424c8,0x1002100111100,[.raw 2 0x1fdf55f 17 0x13c013b01350230012d0209020d012f02]⟩,⟨2,0x6eadc7f5a3f9b776c38c,0x102100110000,[.raw 2 0x37df5ff 20 0x13c01390135012f012d0a013b01380137020108]⟩,⟨2,0x5214d09c8cdffb668e92,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13b0139013706012c02]⟩,⟨2,0x6e34022bd1e81cbb03d6,0x120100111010,[.raw 2 0x37df577 16 0x13c013901350131012f02240c013b02]⟩,⟨2,0xc0d200a53f8b7f45b798,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x12cc6ab19d0fd5fd5af3e,0x1000110201100,[.raw 2 0x1fd7f5f 19 0x12e021931012a012978230a20181d0a1a550f]⟩,⟨2,0x1129b50c22486fdc14c64,0x100101111002,[.raw 2 0x37dd57f 18 0x1380137012d022402230a013b0139013706]⟩,⟨2,0xd689518a1b3a07fbf912,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x3a6237f33ed3de47406,0x110101201100,[.raw 2 0x35ddf5f 27 0x13502060401963c019639019637062b062a0529321a3c1903a911]⟩,⟨2,0x2eab1d4f823e4d2ee542,0x1001010120010,[.raw 2 0x1f777f7 25 0x13c0139012f06193b1935022b012801261e210a1f0a116411]⟩,⟨2,0x32dde51f25d59a85ce88,0x1001010121000,[.raw 2 0x1f7777f 19 0x13c021939012b012a14210a200a1b0a0d4b0f]⟩,⟨2,0x3cd33cb85c0e55e64802,0x1010010201111,[.raw 2 0x1df7f55 24 0x13b01370130022402230a013c01390135012f012d02060c]⟩,⟨2,0x91e6ebb0d306a6d5626e,0x110101200111,[.raw 2 0x35ddfd5 30 0x1939193801af35012b012a0a211e1f141d32190a150a13140e7d19013c02]⟩,⟨2,0x6ad0ba4335a03f159d4a,0x1001010210011,[.raw 2 0x1f77df5 27 0x1963c019639019637062b062a0529321a3c1903a9110135020604]⟩,⟨2,0xab692ba92a4d80a7f0da,0x1001010211000,[.raw 2 0x1f77d7f 30 0x13c021939193801af35012b012a0a211e1f141d32190a150a13140e7d19]⟩,⟨2,0x1cb4ccf6be757e9225ce,0x1001211010011,[.raw 2 0x1f75df5 25 0xa3c053b0a300f2e052d041f081d0419020e020d0f15013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6056.length) := [(0x6af219e05a7e1083c8,12,14),(0xd55a9577df3b189831b88,12,33),(0xcc6e8b9d18c90ccec794,12,43),(0x148065eb565251c7f5f44,13,14),(0x383506c5ec8107d258e90,13,49),(0xc480af6da36558e06d16,13,60),(0x30f07675902524c194874,14,14),(0x1014919e55bfed25cb26,14,51),(0x2c64348b96a60c73d9708,14,53),(0x9cc5de04cbc2bccd4fc,14,60),(0xf91c47d46cc8559ef4fa,16,49),(0xebc5e7b8ee939c8decb4,16,55),(0x11c456a79d8c0dfb4d574,17,46),(0x107a3e22c7b33b4dc9538,17,53),(0x1cde0f404b5af9634b30,17,56),(0x28c2c5498d66e412382d6,17,57),(0x2232c864bebcff469fcb6,17,60),(0x5fd3b1a49aebf9d64480,18,32),(0x387ad5039f7f06d74bc,18,43),(0x2ca8842a88ca7968030e4,18,45),(0x116bd3af01d270a6f0646,18,56),(0x13e6027de7ae3112b95de,20,47),(0x2c0c9f8b8f43009c016b2,21,47),(0x22964e7cc33e09551d1bc,21,59),(0x1663ac830b2226cf99b4,22,43),(0x38e4327ae25e137f5a382,22,57),(0x3c2645a30357e89df7324,24,35),(0x161a4be7c160ced98d10c,24,53),(0x8f068eab2062297217fa,24,56),(0x1cc40a193cc102cd7c5ac,25,27),(0x12cb4490d7742f6c005ce,25,52),(0x2457beeafd598f9fd38b4,25,54),(0x2bf76803ed4e4ef5bc3e,25,59),(0x2382ed45e49cadf943b00,26,35),(0x4ca92078def345ad76f44,26,46),(0x3c4a5b7c4b147d12b36a8,26,53),(0x1e43e111ae614edfde534,26,57),(0x497231de0c1e46be1441a,26,60),(0x5b6c744044d44ab61d2e0,27,53),(0x3b7ecd852b0ac49f1305a,28,46),(0x11999f4b02a0953040c88,29,29),(0x231ff43ac5add75f274a4,29,32),(0x41e7c67de0c6ef7d006c2,29,39),(0x6a0e82761e0aa68f088ac,29,45),(0x4d41b90ba158615c0be72,30,46),(0x70e6f8e94931e2f6090e,30,55),(0xe106aeeedc90b6a1dd86,31,46),(0xd8920ac14caa07576c48,33,36),(0x30b9cbf5a7108b1c8f68c,33,46),(0x5e819e3e2f3b3ba85874,35,38),(0x1dc91422a754560d5a010,35,42),(0x26d64342e8c2a0301a1e,35,43),(0x1364ead0a83fa5df9b839,38,46),(0xae736e0c1a7e11ac14ee,38,53),(0x42712913d34e94563a0f,38,56),(0x573e206e61dfce178b0b,38,57),(0x1aec8e68f2a908668832,38,60),(0x290a684e466ffdb34749,40,45),(0xcdc2dd3ea4dc70c0159a,40,49),(0x9e20c0eac6b1a901506d,40,60),(0x8050565bc03ac6548429,42,45),(0x114cc27e5179305f7fcad,42,46),(0x45a2eb654df9c42d28fb,42,53),(0x65f9a4802aa6f7686edb,42,57),(0x2a64341e3ec9e6c1785a,42,59),(0xb73ab208c85123023480,42,60),(0xb2b6d6c44fc226ec49,43,43),(0xa331d3852163ae0fc79f,43,46),(0x7063035b4216790ee35,43,48),(0x522cc66bb2675e71383c,43,53),(0x11d886c03bf3ec6b1681,43,56),(0x1251397f4bf63120c2b,43,57),(0x68f1658625298a4be64,43,60)]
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
theorem conclusion : AffineWireTree.Solves t6056 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6056

namespace W113Vega13.C08.N6058
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6058
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6058.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,8951,0x1000120101100,[.raw 2 0x1fdf75f 31 0x12e0219374b364b3101af2f092b04263c1e1e1d0a1b0a1914183c0d02f719]⟩,⟨2,88213,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,71999,0x1000110201100,[.raw 2 0x1fd7f5f 19 0x12e021931012a012978230a20181d0a1a550f]⟩,⟨2,20477,0x110100201100,[.raw 2 0x35dff5f 23 0x1350201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x1fb6c,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13802012f02]⟩,⟨2,0x19843,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3d01963001962e062b01260a1f0a193c183c0f320d03c215012f02]⟩,⟨2,8587,0x1010210101100,[.raw 2 0x1df775f 12 0x1380137013306012d020104]⟩,⟨2,49227,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,52719,0x102101111000,[.raw 2 0x37dd57f 10 0x12c02013b0139013706]⟩,⟨2,0x241b1,0x111021010011,[.raw 2 0x357ddf5 31 0x19374b364b3101af2f092b04263c1e1e1d0a1b0a1914183c0d02f719012e02]⟩,⟨2,0x304e0,0x1001010100102,[.raw 2 0x1f777df 18 0x13b01390137012e012d02230c0131022404]⟩,⟨2,0x1d373,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13b0139013706012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6058.length) := [(8509,0,0),(15237,0,1),(15061,0,2),(15280,0,3),(16746,0,4),(15433,0,5),(15247,0,6),(15232,0,7),(15400,0,8),(15526,0,9),(14999,0,10),(15544,0,11),(15312,0,12),(0x80477,0,46),(7867,1,1),(15744,1,2),(15717,1,3),(15451,1,4),(15726,1,5),(15728,1,6),(15821,1,7),(15741,1,8),(15671,1,9),(15866,1,10),(15749,1,11),(15827,1,12),(7950,2,2),(15749,2,3),(15701,2,4),(15566,2,5),(15754,2,6),(16041,2,7),(15549,2,8),(15407,2,9),(16258,2,10),(15553,2,11),(15809,2,12),(0x163e4f,2,46),(7916,3,3),(15330,3,4),(15788,3,5),(15759,3,6),(15762,3,7),(15815,3,8),(15746,3,9),(15739,3,10),(15772,3,11),(15788,3,12),(32333,3,40),(0x18f87c,3,44),(0x3f1cf,3,55),(8382,4,4),(15156,4,5),(15413,4,6),(15616,4,7),(15125,4,8),(15146,4,9),(15811,4,10),(15008,4,11),(15258,4,12),(7966,5,5),(15717,5,6),(15540,5,7),(15937,5,8),(15975,5,9),(15319,5,10),(16051,5,11),(15828,5,12),(7855,6,6),(15809,6,7),(15750,6,8),(15681,6,9),(15854,6,10),(15773,6,11),(15795,6,12),(7990,7,7),(15527,7,8),(15458,7,9),(16283,7,10),(15422,7,11),(15722,7,12),(7975,8,8),(15978,8,9),(15326,8,10),(16070,8,11),(15811,8,12),(8007,9,9),(15189,9,10),(16244,9,11),(15870,9,12),(8406,10,10),(15179,10,11),(15737,10,12),(7920,11,11),(15622,11,12),(7821,12,12),(0x47dc1,12,35),(80025,12,43),(0x1ea218,12,48),(0x1d99f2,12,49),(0x1a8af7,12,52),(0x26cb4c,12,56),(0x1b9aae,12,61),(0x58cfa,13,49),(0x33479,13,56),(0x53683,14,35),(0x5cc86,15,35),(0x3dd4e,16,35),(0x203f0,17,35),(0x35c69,17,57),(30926,18,56),(0x241b3,18,57),(0x6e8cb,19,35),(0x3a971,20,57),(70084,21,57),(0x9a12f,22,46),(0x20e32,22,57),(0x20b48,23,35),(0x23357,23,55),(17586,23,57),(0x1eb25,25,35),(3413,25,43),(0x41ff5,25,45),(0x3de57,25,52),(0x2e491,25,55),(0x19c0a,25,61),(0x45d0d,26,35),(0xa52da,26,46),(22024,28,57),(10553,29,43),(0x25f6f,29,49),(0x61130,29,61),(0x3e5e5,32,46),(0x1a747e,35,54),(0x252cb4,35,59),(9749,36,43),(0x1b17a,36,52),(48715,38,46),(62321,39,55),(20314,40,55),(1283,42,46),(548,43,43),(61232,43,44),(1912,43,48),(3795,43,56),(83,43,57),(57214,43,58),(0x9ac18,44,44),(0x48865,44,45),(0x111629,44,56),(41819,44,61),(0x730c3,46,61),(0x23407,48,49),(74250,48,58),(0xd1600,49,55),(0x2ef44,52,60),(0x43ec2,53,53),(91455,53,56),(6382,53,59),(0x91925,55,56),(0x7aa4b,55,58),(0x2b39b,56,57),(0x365b9,57,58),(0x430d8,57,59),(0xda448,58,61),(0x5d4f1,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(117,![11,-5,-23,0,-14,17,-5,-19,17,23,-40,22,1]),(57618,![1,-1,1,0,0,-1,-1,-2,-1,1,2,1,4]),(5579,![2,3,12,0,2,-11,3,5,-11,-20,9,10,14]),(848,![9,18,39,0,-21,-4,18,-2,-4,7,18,-40,-20])]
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
theorem conclusion : AffineWireTree.Solves t6058 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6058

namespace W113Vega13.C08.N6059
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6059
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6059.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,80916,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13802012f02]⟩,⟨2,0x35879,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0x3ff95,0x1001010100102,[.raw 2 0x1f777df 18 0x13b01390137012e012d02230c0131022404]⟩,⟨2,5665,0x1000120101100,[.raw 2 0x1fdf75f 31 0x12e0219374b364b3101af2f092b04263c1e1e1d0a1b0a1914183c0d02f719]⟩,⟨2,80471,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,56260,0x111021010011,[.raw 2 0x357ddf5 31 0x19374b364b3101af2f092b04263c1e1e1d0a1b0a1914183c0d02f719012e02]⟩,⟨2,73460,0x2111001010011,[.raw 2 0x357ddf5 10 0x13d0138012f06012e02]⟩,⟨2,3481,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,47020,0x110100201100,[.raw 2 0x35dff5f 23 0x1350201290521051e0a1a2019051705150511050d6913]⟩,⟨2,43437,0x110101201100,[.raw 2 0x35ddf5f 37 0x1380135012f0601963d01963902ac370c2b062a012902ac220a1a02ac1978183c10079d17]⟩,⟨2,0x1f3fd,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13b0139013706012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6059.length) := [(1665,0,0),(5808,0,1),(6018,0,2),(5629,0,3),(4399,0,4),(5775,0,5),(5471,0,6),(5123,0,7),(5802,0,8),(6009,0,9),(5545,0,10),(6215,0,11),(6171,0,12),(1180,1,1),(4330,1,2),(4925,1,3),(5095,1,4),(5429,1,5),(5587,1,6),(6321,1,7),(5152,1,8),(5571,1,9),(5071,1,10),(4887,1,11),(4351,1,12),(1976,2,2),(5205,2,3),(6307,2,4),(5377,2,5),(4305,2,6),(5173,2,7),(5470,2,8),(5151,2,9),(4525,2,10),(5177,2,11),(4649,2,12),(2640,3,3),(5196,3,4),(5154,3,5),(5436,3,6),(5232,3,7),(5069,3,8),(5512,3,9),(5116,3,10),(5310,3,11),(5208,3,12),(2463,4,4),(5332,4,5),(6082,4,6),(5238,4,7),(5157,4,8),(5692,4,9),(5614,4,10),(5642,4,11),(5920,4,12),(2540,5,5),(5408,5,6),(5328,5,7),(5073,5,8),(4910,5,9),(5422,5,10),(4734,5,11),(5040,5,12),(1979,6,6),(4572,6,7),(5599,6,8),(5638,6,9),(4306,6,10),(5758,6,11),(5286,6,12),(0x5c21a,6,55),(2250,7,7),(5347,7,8),(5922,7,9),(4498,7,10),(5910,7,11),(5938,7,12),(2476,8,8),(5143,8,9),(5443,8,10),(4831,8,11),(5015,8,12),(1705,9,9),(6480,9,10),(3966,9,11),(4078,9,12),(0x2954be,9,35),(1966,10,10),(5946,10,11),(5576,10,12),(2219,11,11),(4470,11,12),(2170,12,12),(53235,13,49),(0x33e11,13,56),(0x121d4e,14,35),(40581,14,61),(0x2043b,15,46),(0x7db3c,17,46),(46368,19,46),(592,20,43),(0x2007c,20,45),(0x203c4,20,57),(51467,20,60),(0xde40a,21,46),(0x93d48,25,35),(52732,25,39),(9802,25,43),(0x8310a,25,44),(0x2e861,25,45),(0xa4a92,25,48),(0x79d54,25,49),(0x754bc,25,52),(0x3e4b2,25,56),(0x1a91da,26,46),(0x22d4e,29,44),(0x438bd,29,52),(0x40066,29,55),(0x12405e,32,46),(0x689f0,32,49),(0x5a912,32,53),(0x7df82,32,56),(0x79d72,33,61),(0x2b438,35,37),(0x4fe5a,35,45),(0x306262,35,47),(0x1ee7d7,35,53),(0x1bfdbb,35,54),(0x193690,35,59),(0x21552e,35,61),(0x1d816,36,55),(35,38,43),(16196,38,46),(21184,38,56),(24372,40,55),(23837,43,44),(31687,43,51),(56071,43,56),(35362,43,61),(0x30d74,44,44),(0x4b28a,44,45),(63881,44,53),(0x5ea65,44,56),(0xb0afa,44,57),(92961,45,61),(0xea5a8,46,52),(0x5a8a6,46,57),(0x672e6,46,58),(0x6c8d2,46,61),(0x97b14,47,57),(0x15e8ca,47,59),(0x1a922,48,51),(0xbb4f8,49,61),(41927,51,55),(87272,51,57),(0x5821b,52,53),(0x131223,52,61),(0x5bc3a,53,54),(0xee7eb,53,57),(0x83dd9,55,58),(0x114d62,56,61),(0x57624,57,57),(0x179154,57,59),(0x35ce7,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1001,![9,3,1,0,-10,15,0,-10,16,29,7,-40,-24]),(273,![17,-36,-31,4,31,-1,-12,20,3,-40,15,-17,-35]),(86,![6,-40,-24,-6,12,7,-23,-11,4,39,-37,19,6]),(748,![1,40,-15,20,20,-2,-34,-15,15,-7,-12,-2,2]),(3386,![2,6,5,-40,7,10,-10,-3,-4,-10,-7,-11,8]),(1469,![3,-19,-40,0,16,15,-17,-1,15,6,-24,7,-18]),(297,![26,-40,0,-1,1,-10,23,24,-10,-11,11,-30,-22])]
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
theorem conclusion : AffineWireTree.Solves t6059 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6059

namespace W113Vega13.C08.N6060
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6060
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6060.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x51ea57076851669eb78,0x200100111100,[.raw 2 0x3fdf55f 17 0x193a19351930012b0126190b012f020c04]⟩,⟨2,0xc061821120f550e594,0x111001021011,[.raw 2 0x357df75 34 0x1310202ac3a03c23902ac3302932e172b12260a1f321e0a193c180a0f320d05ee19]⟩,⟨2,0x5ab6cff7b2b78952a4,0x1211001011011,[.raw 2 0x1d7dd75 35 0x131020c0414c13a089a390ca735068733048d2e352b012a2a266e1e6e186e0f0eba17]⟩,⟨2,0x18f49519ea55736a198,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x4e9dc1b7ba91edd0fbc,0x1000120101100,[.raw 2 0x1fdf75f 31 0x12e020a3a0f3719361931232f032b0a270226101e0a1d061b0619140d7d1b]⟩,⟨2,0x174dcb65873562339c8,0x101021010011,[.raw 2 0x377ddf5 36 0x5a33a7d364b31019630322c132b09261421501e1e1d3218640d05d51901380137013306]⟩,⟨2,0x1ea7d217128ba3515cc,0x1020110100100,[.raw 2 0x1fd77df 6 0x13302013102]⟩,⟨2,0x14857f42eb36a9d0184,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xf9f2ed2c7a844aa8c0,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x84de499c03398f6cc4,0x100101201100,[.raw 2 0x37ddf5f 33 0x13a013801350605360531072b042901a0230220021906164414020f220d01b917]⟩,⟨2,0x5de3db7b0587f1bc68,0x110100201100,[.raw 2 0x35dff5f 23 0x1350201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x16e44b14afd4d36d274,0x1001010210011,[.raw 2 0x1f77df5 35 0x143928370f360f33052e012b142214190418021604130412040d501b01380135012f06]⟩,⟨2,0x63bc9226f8a7a88e54,0x110200101100,[.raw 2 0x35ff75f 31 0x13502323a32380530372e022b021f181d0219021802171414020e160d3c1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6060.length) := [(0x208094cd79e034da8720,12,14),(0x24d6a6912cc5e96e78,13,13),(0x36d67e911058ead384,13,43),(0x205a553ee5e31a3bd5c,13,55),(0x264bb88a8c46b855ee8,14,14),(0x109da832d268b164288,14,22),(0x96128fc1f387f2a54,14,40),(0x4d361d5d9548dd72a10,14,49),(0x36024cee8744abaf038,14,55),(0x45e273506a9a7e2a2c,15,43),(0xca343fd3ef743a3038,16,35),(0x6ac73d6506681c92a7c,16,46),(0x12f90244e1e656298bc,16,48),(0x383423c08417522c78,17,43),(0x24b5b920173c70a144c,17,49),(0x3ed65bd6a1797f19ff0,17,56),(0x4e92a9d3ecc71b0c50,18,43),(0x29fe68ed066014509e4,18,49),(0x5061ca7247b8d156fc,18,52),(0x4f6cc372dd5d15f12d8,18,57),(0x1a168f69f71b4242dc,19,43),(0x3d557b615f0072cfbc0,19,56),(0x1786145d38da0ee58,20,20),(0x32321573809f8339a68,20,21),(0x356bf36e2152a31fe18,20,22),(0xa1a48e63079419bb070,20,29),(0x21686a221fa4a296bc8,20,45),(0x528de0fa16a72d5db50,20,46),(0x298a247f0e05bb7a654,20,53),(0x106d04472df7ce33c7c,20,58),(0xbbc7b6f60b0fe378d0,21,21),(0x212ffe0a7ecfc0cb8f0,21,29),(0x2a15179d6b34c9ca64,21,58),(0x59c2a7f49723f758758,22,24),(0x66bf809dacf1f46d08,22,43),(0x375a3dfae43bad76218,22,57),(0xfd4519cbfd0c5251ac,23,58),(0x1405b4bc60fead1fa80,24,29),(0x1527f56854e050c3fa8,24,46),(0x1146cf2d443f93fbd52c,24,53),(0xfaf4c512b8407ed0194,24,56),(0x918b99c9378ca73325c,25,52),(0x2ec3f0004ceb408a934,25,57),(0x16000c747ee30683244,26,56),(0x10c1d15885f7244e472c,26,58),(0x8694730dec720c3834,27,53),(0xeff0afcfdc32d115d10,27,56),(0xa74cb270fe467535350,27,58),(0x1fd3791cfd6621ad6a,28,43),(0x4a298bdd7b0a8e82258,28,56),(0x62933c97a5840428d6,29,43),(0x4640275b6f914b88414,29,45),(0xe4db262bf17c9dc79c0,29,58),(0x6ff66888239bfe011e8,30,35),(0x7a6646f7b942d9afe70,30,53),(0xb750f35488caefcc6,32,43),(0xa3576861bf743f1bc,32,53),(0xa22afaa0dbd10c49620,33,35),(0x1173c47722b60e12ba,33,43),(0x8172516bd941778b504,33,49),(0x75b5af6cc0e37030aa0,33,53),(0x2bb50b21be11212cdc8,33,55),(0x35a44484b39aaad5124,33,58),(0x2b30d51916a27fa92e,38,53),(0x13d0a4e0463056b3f0c,38,58),(0x12240381169990bac,40,43),(0x75e602ac61291b0dba,40,49),(0xd6c16ffff924f5cc9e,40,52),(0xe60899c8c742d2ea,40,57),(0xc6559c5a42ce989d0a,41,53),(0xb4a9be2f3e21b3816a,41,56),(0xc3480fc1d1a76a8e10,41,58),(0x15d705b8e5d7508c8d,42,43),(0x17d642341222968366,42,49),(0x1ae20de9db577611cc2,42,53),(0x11496c65df4a30b4114,42,56),(0x12a2d09f4faa6d2b692,42,58),(0x3dc45fef5b3d48f8d,43,43),(0x3cf00085ea0ce1c082e,50,57)]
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
theorem conclusion : AffineWireTree.Solves t6060 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6060

namespace W113Vega13.C08.N6063
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6063.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4bb88,0x200100111100,[.raw 2 0x3fdf55f 17 0x13a01350130012d0223020b012f020c04]⟩,⟨2,0x30ea9,0x1200100111100,[.raw 2 0x1fdf55f 17 0x13a01350130012d0223040c020d012f02]⟩,⟨2,14734,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,26830,0x1000120101100,[.raw 2 0x1fdf75f 33 0x12e02193a4b377d367d3101e12f0e2b19270926501e321d1e1b28195a0d04f11b]⟩,⟨2,0x39fb0,0x1010210101100,[.raw 2 0x1df775f 10 0x133020304012d020104]⟩,⟨2,26464,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,48040,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,8472,0x101201010011,[.raw 2 0x377ddf5 10 0x12d0201040133020304]⟩,⟨2,32930,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,29851,0x121001011011,[.raw 2 0x377dd75 6 0x13102013302]⟩,⟨2,10253,0x111001011012,[.raw 2 0x357dd77 11 0x13102192e012b012a1907]⟩,⟨2,36559,0x1001010210011,[.raw 2 0x1f77df5 39 0x1fa3b01fa3701e130172b0829322201e6190a18781414131410140d03c20c06d21b0135020604]⟩,⟨2,17866,0x210101011011,[.raw 2 0x3dddd75 10 0x131022404013b020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6063.length) := [(2538,0,0),(6403,0,1),(5998,0,2),(5675,0,3),(6026,0,4),(5709,0,5),(5599,0,6),(6099,0,7),(5428,0,8),(5390,0,9),(5972,0,10),(5925,0,11),(6151,0,12),(2867,1,1),(5461,1,2),(5760,1,3),(6585,1,4),(5068,1,5),(5900,1,6),(5982,1,7),(5999,1,8),(5629,1,9),(5545,1,10),(6022,1,11),(6136,1,12),(2412,2,2),(5806,2,3),(6922,2,4),(5811,2,5),(5703,2,6),(6057,2,7),(5846,2,8),(5472,2,9),(6450,2,10),(5571,2,11),(5795,2,12),(0x117bdc,2,46),(0x522d3,2,57),(3005,3,3),(5711,3,4),(5967,3,5),(5960,3,6),(5958,3,7),(5999,3,8),(5985,3,9),(5974,3,10),(5990,3,11),(5978,3,12),(0x206107,3,32),(2647,4,4),(5956,4,5),(5838,4,6),(5471,4,7),(5794,4,8),(6066,4,9),(5496,4,10),(5430,4,11),(5485,4,12),(0x18b2ec,4,57),(3331,5,5),(5309,5,6),(5552,5,7),(4910,5,8),(6125,5,9),(5687,5,10),(6681,5,11),(6028,5,12),(0x6e16e,5,48),(3049,6,6),(6192,6,7),(6250,6,8),(5797,6,9),(5767,6,10),(6224,6,11),(6350,6,12),(0x3e2ffd,6,53),(0x8a063,6,59),(2952,7,7),(6361,7,8),(6125,7,9),(5629,7,10),(5990,7,11),(5974,7,12),(3049,8,8),(5598,8,9),(5510,8,10),(6744,8,11),(6753,8,12),(2815,9,9),(6278,9,10),(6171,9,11),(6077,9,12),(2463,10,10),(6971,10,11),(6345,10,12),(2237,11,11),(5012,11,12),(2677,12,12),(0x3a711,12,43),(0x1fec20,12,59),(0x4dccc,13,49),(41291,14,14),(24123,14,22),(9866,14,55),(0x10baaf,15,46),(61490,15,55),(28043,16,48),(0x4a014,18,48),(0x332d2,18,49),(0x1d495,19,48),(0x954e3,19,56),(51636,20,25),(8118,20,47),(0x5ba25,20,48),(0x293f9,20,56),(14516,21,46),(0x4035c,21,56),(0x37f9e,22,46),(0x2bdf9,22,55),(0x1c6b6,22,59),(24862,24,35),(0xbb7aa,24,46),(0x680da,24,57),(0x4fa18,25,39),(68904,25,43),(98082,25,44),(0x907c8,25,56),(0x164f5c,25,59),(0x4eb25,26,55),(0x1e73a,26,57),(0x53fd2,27,57),(0x36de8,28,56),(0x171e28,29,39),(49021,29,43),(0x96c6a,29,44),(0x1e1ba,29,49),(0x5c0ae,29,53),(0x4e35e,29,56),(0x145b2f,29,59),(0x9b3a2,30,46),(59604,30,56),(0x17047a,34,48),(0x212abe,34,56),(0x3ebe2f,35,46),(0x20fd9f,35,48),(0x16b43a,35,52),(33042,35,56),(0xfe9f7,35,57),(0x259452,35,58),(93975,36,43),(0x114277,36,59),(0x5e988,39,39),(520,40,43),(1224,40,49),(73117,41,49),(10763,42,48),(32028,43,44),(0x259ce,43,53),(22412,43,55),(0x25ce9,46,59),(0x71f13,50,53),(0x4b489,50,59),(0x5a602,53,58),(0x336da8,53,59),(0x2e178,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1123,![36,6,40,0,-29,0,6,-23,8,27,-34,-1,-15]),(170,![7,8,-7,0,-6,16,8,1,21,4,26,-40,-25]),(367,![2,28,34,0,-12,13,28,16,-37,-40,13,1,-5]),(540,![1,-21,0,0,4,40,-21,-16,-31,8,5,3,-13])]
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
theorem conclusion : AffineWireTree.Solves t6063 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6063

namespace W113Vega13.C08.N6064
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6064
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6064.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x15e79bd0,0x200100111100,[.raw 2 0x3fdf55f 17 0x13a01350130012d0223020b012f020c04]⟩,⟨2,0x51d6dff,0x1200100111100,[.raw 2 0x1fdf55f 17 0x13a01350130012d0223040c020d012f02]⟩,⟨2,0x4f99a70,0x1000120111100,[.raw 2 0x1fdf55f 30 0x233b233a2838233605306e2e032b041f0e1e12192218220f029319012f02]⟩,⟨2,0x3ed5f1b,0x1010210101110,[.raw 2 0x1df7757 23 0x143b0536053405330a2e1427041504140c104113012d02]⟩,⟨2,0x686a086,0x1010010101112,[.raw 2 0x1df7757 27 0x233b05370532282e022b14276423041f10160a10100e5f17012d02]⟩,⟨2,0x6c5b574,0x101201010001,[.raw 2 0x377ddfd 23 0x12d02143b0536053405330a2e1427041504140c104113]⟩,⟨2,0x1f57765,0x121001011011,[.raw 2 0x377dd75 6 0x13102013302]⟩,⟨2,0x86cf948,0x1001010210011,[.raw 2 0x1f77df5 31 0x1e3714360a3305300a2e012b1e22041d1219021804131e0c46190135020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6064.length) := [(0x3879f,0,0),(0x70682,0,1),(0x709c2,0,2),(0x70c0c,0,3),(0x70a2c,0,4),(0x70799,0,5),(0x7082c,0,6),(0x7078f,0,7),(0x70a5f,0,8),(0x709f7,0,9),(0x709bd,0,10),(0x7063b,0,11),(0x70b23,0,12),(0x387f5,1,1),(0x70aa6,1,2),(0x706d6,1,3),(0x7076a,1,4),(0x70822,1,5),(0x70d2a,1,6),(0x70dc1,1,7),(0x70ab0,1,8),(0x70a4b,1,9),(0x70891,1,10),(0x708fd,1,11),(0x70aef,1,12),(0x1089b8d,1,25),(0x385c6,2,2),(0x7091a,2,3),(0x708be,2,4),(0x70a6b,2,5),(0x70a3a,2,6),(0x70988,2,7),(0x7097a,2,8),(0x70a32,2,9),(0x7093b,2,10),(0x70980,2,11),(0x70816,2,12),(0x3855a,3,3),(0x70b02,3,4),(0x7096b,3,5),(0x7081a,3,6),(0x707c2,3,7),(0x70968,3,8),(0x70948,3,9),(0x709f1,3,10),(0x70916,3,11),(0x70968,3,12),(0x38527,4,4),(0x709b5,4,5),(0x7083c,4,6),(0x708ab,4,7),(0x70973,4,8),(0x70905,4,9),(0x70a03,4,10),(0x709a1,4,11),(0x70a43,4,12),(0x386ae,5,5),(0x70883,5,6),(0x7082d,5,7),(0x707d1,5,8),(0x70991,5,9),(0x709e8,5,10),(0x70c7b,5,11),(0x705ed,5,12),(0x385e6,6,6),(0x70bed,6,7),(0x70a6f,6,8),(0x70a29,6,9),(0x70901,6,10),(0x708e3,6,11),(0x70a89,6,12),(0x25c8da04,6,57),(0x3864e,7,7),(0x70a70,7,8),(0x709be,7,9),(0x708f7,7,10),(0x70927,7,11),(0x70b2e,7,12),(0x38564,8,8),(0x709e2,8,9),(0x70967,8,10),(0x707f3,8,11),(0x70afa,8,12),(0x38511,9,9),(0x70979,9,10),(0x708fd,9,11),(0x70954,9,12),(0x84073541,9,47),(0x384f4,10,10),(0x709e5,10,11),(0x70937,10,12),(0x38692,11,11),(0x7078d,11,12),(0x103fc20b2,11,46),(0x3869a,12,12),(0xee977ef,12,39),(0x5b5ca8d,12,43),(0xa0723e0e,12,48),(0x11468bc8c,12,49),(0x158999d51,12,56),(0x35fd6a39,12,58),(0x6cccd11,13,55),(0x729c1cb,14,45),(0x14c4aaa8,14,47),(0x15698cd0,14,55),(0x7acb410,15,46),(0x1c9ea73,20,25),(0x620bf59,20,35),(0xe685e71,20,48),(0x26f76138,20,49),(0x274f60da,20,56),(0x8a2b017,21,48),(0xbacf3b,21,56),(0x789f773,22,45),(0x6a75f81,24,44),(0x1864511c,24,46),(0x46b948b,24,55),(0x22b6c40,25,43),(0x1620a813,25,48),(0xea1c2b,25,49),(0x88a7e0e,25,54),(0x495c20ba,25,56),(0x9be37d2,25,58),(0xd8631b0,25,59),(0xf418df5,26,46),(0x227e5e85,27,46),(0xe3ba50,28,46),(0x13ef8db,29,43),(0x1d723a19,29,44),(0x167707c7,29,48),(0xb830fc4,29,56),(0xce4af5e,34,55),(0x19f0c15b,35,39),(0x7425ddc,35,43),(0xed64a091,35,46),(0x62624ffe,35,48),(0x5d1074e5,35,49),(0xaf45e6fb,35,52),(0x7746227,35,56),(0x51967333,35,58),(0x4aaddafa,35,59),(0x28ba4b9b,39,46),(0x3a8c6bf1,39,53),(0xa1dc3c5,39,59),(0x5203e48,43,44),(0x3282845,43,45),(0x5d9cb81,43,53),(0x3ff3260,43,55),(0x1bb9ec9,43,59),(0x21cf472a,44,44),(0x32b90164,44,53),(0x23d9ea67,44,57),(0x2a5337ef,44,58),(0x26671af8,45,52),(0x3870c297,45,54),(0x608ef13d,46,54),(0x16b10333,46,58),(0x58d1c856,47,49),(0x89e7901,47,52),(0x3795b6d1,51,55),(0x1df44f77,52,53),(0x130773c9,52,59),(0xd7ef68e7,53,56),(0x23eada57,53,58),(0x32952a6f,54,55),(0x2a69bc42,55,55),(0xf1c0530,55,58),(0x607a3af3,56,57),(0x54251a9,57,57),(0x97651e67,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa89d9,![25,10,40,-1,-20,12,9,-10,3,18,-6,-20,-29]),(0xd7560,![14,1,35,0,-8,-21,0,-7,-23,-17,-23,40,24]),(0x1a5cd3,![40,-2,-8,8,6,-38,3,2,17,2,-2,-36,32]),(0x58369,![21,-40,-4,17,12,11,-23,-28,-8,-3,7,4,-11])]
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
theorem conclusion : AffineWireTree.Solves t6064 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6064

namespace W113Vega13.C08.N6065
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6065
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6065.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x72fd4,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,30319,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13802012f02]⟩,⟨2,0x247cb,0x111012000011,[.raw 2 0x3577ff5 6 0x12f02013802]⟩,⟨2,0x387cd,0x1001010210011,[.raw 2 0x1f77df5 41 0x643a02ac3702ac364b3001c82e322d0d2b08290196226e190a18141301960c05bc1b01380135012f06]⟩,⟨2,97825,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,11609,0x111010001012,[.raw 2 0x3577f77 11 0x137021938012b012a1907]⟩,⟨2,8428,0x1010010101112,[.raw 2 0x1df7757 31 0x233a0538283719304b2e022b1927282306210a200216100e0c0d411b012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6065.length) := [(16522,0,0),(31364,0,1),(31122,0,2),(31190,0,3),(32326,0,4),(31342,0,5),(31862,0,6),(31550,0,7),(31293,0,8),(31468,0,9),(31034,0,10),(32043,0,11),(31872,0,12),(0xc67e3,0,48),(16050,1,1),(31984,1,2),(31814,1,3),(30972,1,4),(31490,1,5),(31890,1,6),(31798,1,7),(31765,1,8),(31990,1,9),(31390,1,10),(31823,1,11),(31898,1,12),(16454,2,2),(31930,2,3),(30564,2,4),(32100,2,5),(31878,2,6),(31604,2,7),(31101,2,8),(31506,2,9),(31778,2,10),(32235,2,11),(31620,2,12),(0x120047,2,45),(0x174fa3,2,58),(15907,3,3),(31216,3,4),(31720,3,5),(31660,3,6),(31732,3,7),(31709,3,8),(31696,3,9),(31726,3,10),(31695,3,11),(31698,3,12),(0x5d737,3,51),(16359,4,4),(31604,4,5),(31562,4,6),(31638,4,7),(31795,4,8),(31578,4,9),(31910,4,10),(31343,4,11),(31384,4,12),(16037,5,5),(31408,5,6),(31512,5,7),(31187,5,8),(31282,5,9),(32188,5,10),(31665,5,11),(31319,5,12),(15834,6,6),(31612,6,7),(31683,6,8),(31726,6,9),(31194,6,10),(31623,6,11),(31754,6,12),(0xab86d,6,45),(15838,7,7),(31925,7,8),(31822,7,9),(31540,7,10),(31347,7,11),(31638,7,12),(16332,8,8),(32347,8,9),(31447,8,10),(30872,8,11),(31612,8,12),(0x84f00,8,48),(16120,9,9),(31380,9,10),(30983,9,11),(31522,9,12),(16400,10,10),(31027,10,11),(30830,10,12),(80095,10,43),(16359,11,11),(32391,11,12),(16278,12,12),(0x7ed6a5,12,35),(81761,12,43),(0x2555ca,12,49),(0x1ef565,12,56),(0x212c4,13,35),(658,13,48),(87698,13,49),(0x83aaa,13,53),(0x292b7,13,58),(80177,14,14),(0x8dd9a,15,46),(0x67614,15,48),(0x1c399,15,56),(0x5a06b,17,56),(138,17,57),(0x1ccbb,17,58),(18148,18,43),(0x3b4fc,18,49),(282,19,56),(794,20,43),(0x2602e,20,46),(90145,21,55),(0x42741,22,46),(6986,23,43),(26565,24,43),(0x58b09,24,44),(0x42bc9,24,46),(0x880b7,24,48),(0x4e33f,24,56),(0x677ae,24,58),(73670,25,53),(0x4fbeb,25,55),(0x62df1,25,58),(192,26,43),(0x6385a,26,48),(0x7aa1e,26,55),(68578,26,58),(0xe0f71,27,46),(0x90454,27,55),(0x44e86,27,58),(18923,29,43),(0x190f4,29,44),(0x82390,29,48),(0xb1828,29,53),(0x9a213,29,56),(65500,30,46),(0x5f2d5,30,58),(80946,31,58),(0x2b6a8,32,44),(0xdf955,32,46),(0x933b3,32,53),(0x1d139,33,48),(0x2cb6e,33,58),(71855,36,43),(0xb2e64,36,48),(0x113abd,36,52),(1914,38,53),(25500,38,57),(0x5fecd,39,44),(0x1066dd,39,45),(685,40,43),(8131,40,49),(12550,40,56),(1072,41,43),(362,43,43),(45932,44,53),(0x22a3c,44,57),(0xeb505,45,45),(0x19c950,45,54),(0x771bf,46,53),(0x121518,46,54),(0x26ecf,51,56),(0x303c2,53,57),(0xda6fa,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1122,![15,12,40,0,-13,-4,12,-1,0,16,-15,-21,-30]),(550,![20,6,21,0,-14,-1,6,-8,-26,-18,-27,40,26]),(528,![9,13,-24,0,-2,-31,13,11,36,27,-40,-4,25])]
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
theorem conclusion : AffineWireTree.Solves t6065 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6065

namespace W113Vega13.C08.N6068
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6068
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6068.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x890bf9ba41195732e412edc,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0x158fd41e6c39f37e673c89c8,0x1021011000011,[.raw 2 0x1f75ff5 11 0x13a021932012b01261907]⟩,⟨2,0xb023a51ff5c47afda87a98,0x1012011000011,[.raw 2 0x1df5ff5 10 0x13a0201340132012d06]⟩,⟨2,0x65753d40d0cc5e25e9f180c,0x102100111100,[.raw 2 0x37df55f 10 0x1340132012d06013a02]⟩,⟨2,0x15792a4b6247f8d6e6bbd924,0x120100111100,[.raw 2 0x37df55f 11 0x1932012b01261907013a02]⟩,⟨2,0x11d0443da49e7041d4b31f3c,0x1002100111100,[.raw 2 0x1fdf55f 14 0x13a013501340130012d0a012f02]⟩,⟨2,0x16426406ed9c72080076934c,0x1001010200011,[.raw 2 0x1f77ff5 34 0x13a01380130012e012d02230c012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0x177805e93d7fca74437bc984,0x1001010210001,[.raw 2 0x1f77dfd 23 0x193a19381930192e192d012b0126322319110132020604]⟩,⟨2,0x9c1e06a54395fc512331d20,0x100100111102,[.raw 2 0x37df55f 30 0x32385a350a32372e052d082b0a23141f121e121a12132811019619013a02]⟩,⟨2,0x14057bef73ebdc1c11177bac,0x1001010100012,[.raw 2 0x1f777f7 41 0x13a01380130012e012d02230c03a93a03a935242b012a142601c82101b41f0a160a1201aa11079d15]⟩,⟨2,0x5e6c675f143968ddd0fbc5c,0x121010000011,[.raw 2 0x3777ff5 35 0x1380209e23a7d3501963305bc3002932e162b11263c2103c2203c163c126e1108e519]⟩,⟨2,0x6f01dd4bd78dc312608e3c,0x112011000011,[.raw 2 0x35f5ff5 14 0x12f02013a013501340130012d0a]⟩,⟨2,0x86b451502eb6d0bf416cf0,0x111020000011,[.raw 2 0x357fff5 19 0x13802052e0121012001190118010d0506050f]⟩,⟨2,0x4f2caf7806be1fcaba10cf4,0x1011011000012,[.raw 2 0x1d75ff7 30 0x13a0232385a350a32372e052d082b0a23141f121e121a12132811019619]⟩,⟨2,0x4deb2b805e87e454aa60762,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x33576181413cf89ca6779d0,0x1000120101100,[.raw 2 0x1fdf75f 31 0x12e0232394b364b3101e12f322c0d2b0326501e1e1d141b1e18780d048d19]⟩,⟨2,0x2e69dfc7bff6cdae9ff4dbe,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x12e02323932383231022b0129018c232820121d141528130a0d01c317]⟩,⟨2,0x82fda1c3fe3a75ca90e9e90,0x1001010101012,[.raw 2 0x1f77777 34 0x13a01370130012e012d02230c01963301962d072b012a012646213c203c0e02c511]⟩,⟨2,0x157e2388d1b35b351f8d2bb4,0x1001210100100,[.raw 2 0x1f777df 16 0x13a01360135012e012d0a0131022404]⟩,⟨2,0x5d66ca6b81ccb3002f278f0,0x1002010111100,[.raw 2 0x1ff755f 10 0x13402013a0132012d06]⟩,⟨2,0x109f4d70ad0d7613cb409c,0x1000210101110,[.raw 2 0x1ff7757 36 0x12e02010403a93a03a93504a62d1b2b052a05281b263221028e1d321c3214320e0ac619]⟩,⟨2,0x1194a8401bd823bedb93db14,0x110100201100,[.raw 2 0x35dff5f 23 0x1350201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x60e7148101a99085fcced88,0x1010010200111,[.raw 2 0x1df7fd5 30 0x503a3c33643214303c2e072b14277823101906150e10280e01af19012c02]⟩,⟨2,0x85f69d563688b54eae032dc,0x110210000101,[.raw 2 0x35f7fdd 33 0x553805352d33552e2d2d022b10211020021f021b020f120e5f19013a0130012c06]⟩,⟨2,0x92d61ccb84125f55f4cfbc0,0x110201011011,[.raw 2 0x35fdd75 16 0x131022404013a01360135012e012d0a]⟩,⟨2,0x6b5bd3fc44eb316670f7740,0x111001210011,[.raw 2 0x357ddf5 29 0x323932383231022b0129018c232820121d141528130a0d01c317012e02]⟩,⟨2,0x6f8ac31dd9305a9997544a0,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x10a55b20fd57a5ba7ec27f1c,0x110211000011,[.raw 2 0x35f5ff5 16 0x12f022404013a013501340130012d0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6068.length) := [(0xf11091c34061bf8f5ae9028,13,14),(0x1e3655bf00fe0ac6b2e54d68,13,55),(0x26f34012881ce200cff5fa00,14,14),(0xe29b62f4aac95584bbe8af0,14,18),(0x1508962ada267ad5fd417cd8,14,55),(0x1ac68498c416899362863f0,15,43),(0x1d3d466998b7326892d986b8,15,48),(0x18fe10a7ed1acc701fc059d0,16,33),(0x30fa2ecdecb08bf92b01854,16,43),(0x2802f520d5c85a5fe02ad1f8,16,48),(0x408d4b4d167dc40386324cc0,16,55),(0x1777b9ffbf5df9c7a4ffa6d8,17,17),(0x2a1a8a1d92c748c1ef9c398,17,18),(0xe03c7449cd5e3cae71a1f28,17,19),(0x1e3cf09ae40e8365281588,17,43),(0x18bf30e55a770db8ffd85560,17,48),(0x44d94b4ec9f046ad86b5c9c,18,43),(0xf43d5d70e2ad89b55ef36f0,18,48),(0x33076bde6f24011c84a500a0,18,52),(0xd47e13804ca24ca4a70d408,21,25),(0x98226a5681183c43cf0530c,22,56),(0x7e4b02b7e92e6a807107cf4,23,45),(0x189701450cf761c76c4d8048,24,44),(0x234c17d861380cb5a94b6770,24,57),(0x9cb6174179134183f970098,25,25),(0x4de0b8d472126db1856a218,25,28),(0xa9e55608feb978ee0ec6b30,25,29),(0x35aea1dd8de131c4ecaf340c,25,57),(0x935ad8504cb4f2189566c2b4,26,46),(0x15537edaf2d96e067a8788cc,26,55),(0x1019da4247430563834b29ec,26,56),(0xaaa50a0b8940b6d63371a94,28,45),(0x2ab28ccb2611983124bf63a,28,46),(0x21402ebee012d1dfa9e53020,29,32),(0x297c6257a908f0beebc7e578,29,45),(0x105065d61721aec1804d10,30,43),(0xf3416ac0a51be53f14aea74,30,48),(0x58ea019978f0582f0b3eedcc,30,53),(0x5e489e9c538049c41678da0,31,33),(0x2aeb09fdaab341f95f59c0c,31,43),(0x31efde1e4ef837dcdd051c78,31,53),(0x1000a708f28d108e8fcc7d38,32,32),(0x64cdee6bf2a17ad930d2ce4,35,38),(0x58995a483222d5cab5fca8c,35,41),(0x17370c6368d2fe38cf71c901,38,46),(0x12227532fba8bdb2a15def7a,38,53),(0x7d979a2011ae7ca2208e3e,40,48),(0x582c1d2a24e543bd57c7262,40,52),(0x55d06a2ff9e58ac316bba36,40,56),(0x29816493359e1938a46978c,40,58),(0x44d9e42d1e717848bdabc46,41,45),(0x41175ac8f242869ff40d63,41,46),(0x3409b0b97023f21534105a,41,57),(0x33cae1a315c41f628bb84e,42,43),(0x2976d538339bfeed5d2f8f2,42,45),(0x152e0912cf2eb27716529bed,42,46),(0x590839a7e47e6074112f126,42,48),(0xaaf5c53e6f7824f040fcabc,42,56),(0x331109d541c6d06c49df212,42,57),(0x60c9558c160a430b258eb12,42,58),(0x72009e9908243af5912ad6,43,43),(0x9146190d35b41c5ed6c032b,43,46),(0x3a6b7f2ee968f3fa13e4ed8,43,53),(0x4d6cf5921abf70e001a9632,43,55)]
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
theorem conclusion : AffineWireTree.Solves t6068 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6068

namespace W113Vega13.C08.N6069
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6069
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6069.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x78ac0,0x200100111100,[.raw 2 0x3fdf55f 8 0x13a02012f020c04]⟩,⟨2,0x20bc6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13a020c04012f02]⟩,⟨2,0x210b5,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x22584,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x12e02323932383231022b0129018c232820121d141528130a0d01c317]⟩,⟨2,36317,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,55089,0x1012010101110,[.raw 2 0x1df7757 8 0x139020c04012d02]⟩,⟨2,4211,0x1020110100100,[.raw 2 0x1fd77df 6 0x13302013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6069.length) := [(991,0,0),(1468,0,1),(2379,0,2),(1500,0,3),(1298,0,4),(1654,0,5),(1655,0,6),(938,0,7),(1639,0,8),(2027,0,9),(1932,0,10),(1237,0,11),(1469,0,12),(209,1,1),(1211,1,2),(1584,1,3),(2614,1,4),(2044,1,5),(1119,1,6),(630,1,7),(1723,1,8),(1685,1,9),(1516,1,10),(1623,1,11),(1795,1,12),(1078,2,2),(1621,2,3),(1597,2,4),(1675,2,5),(1390,2,6),(873,2,7),(1528,2,8),(2932,2,9),(1349,2,10),(402,2,11),(1868,2,12),(824,3,3),(1550,3,4),(1618,3,5),(1601,3,6),(1596,3,7),(1632,3,8),(1593,3,9),(1589,3,10),(1592,3,11),(1597,3,12),(9849,3,26),(0x35b9c,3,52),(0x4bbf3e,3,54),(419,4,4),(1234,4,5),(2282,4,6),(2594,4,7),(1699,4,8),(877,4,9),(1786,4,10),(2163,4,11),(1155,4,12),(706,5,5),(1798,5,6),(2089,5,7),(1556,5,8),(1532,5,9),(1602,5,10),(1383,5,11),(1500,5,12),(922,6,6),(997,6,7),(2161,6,8),(1912,6,9),(1137,6,10),(1058,6,11),(1508,6,12),(0x14ec6d,6,14),(0x142066,6,29),(0x23bd4,6,43),(0x499eb,6,45),(0x68025,6,48),(0x29bf97,6,53),(0x218ed1,6,55),(370,7,7),(1646,7,8),(1095,7,9),(1580,7,10),(2601,7,11),(1713,7,12),(997,8,8),(1641,8,9),(1335,8,10),(1088,8,11),(1433,8,12),(959,9,9),(2357,9,10),(882,9,11),(1276,9,12),(458,10,10),(1433,10,11),(2067,10,12),(0x8f4d4,10,48),(1088,11,11),(1964,11,12),(702,12,12),(0x1a3a1,12,43),(0x23ffea,12,45),(0x1f0f8d,12,48),(0x269264,12,57),(0xa2064,12,58),(0x1bb06,13,49),(0x2a2fd,14,47),(0x3009d,15,49),(0x236ff,17,53),(2182,18,49),(22198,20,48),(76344,21,33),(77251,21,45),(60979,21,48),(68846,21,57),(0x25d09,22,48),(0x1affe,22,57),(0x3677d,23,49),(0xf23f4,25,32),(78334,25,43),(0x185189,25,45),(0x17e5fb,25,48),(0x758dc,25,52),(0x117fdb,25,57),(31651,25,58),(0x2078b4,26,46),(0xbc950,27,46),(0x101df4,28,46),(0x72b55,28,49),(0x5eca0,29,32),(56196,29,43),(0x129102,29,45),(0x67834,29,48),(0x1a5f3b,29,57),(0xe94ce,29,58),(63715,30,46),(0x313a3a,32,46),(30453,32,49),(0x134c87,32,53),(0x623dd,33,35),(0x210d9,33,47),(0x1480b3,33,49),(0xc7ac3,33,53),(25973,33,55),(0x63a08,35,45),(0x2a79f8,35,52),(0x27640,36,45),(0x38fda,36,48),(0x2dc16,36,57),(0x1905c,38,49),(12527,40,48),(1231,42,46),(371,43,47),(0x28f75,43,53),(90428,43,55),(0xfe8ad,45,47),(0x34763d,45,53),(0x7e68a,46,53),(0xc59b9,47,48),(0x23e2f2,47,57),(0x90157,48,50),(0x1edfef,48,53),(0x188798,52,53),(0x4990b,52,55),(0x338903,53,57),(0xb3a78,53,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(392,![40,16,35,0,-36,3,2,-26,4,20,-30,4,0]),(1115,![12,9,-16,0,15,-7,40,25,-4,12,-34,-32,24]),(464,![20,5,40,0,-24,0,8,-20,3,30,6,-25,-4]),(93,![3,35,26,0,-40,-15,22,29,-2,-14,20,-4,-15]),(1091,![18,20,-28,0,5,-16,-9,40,-11,18,-33,-20,12]),(183,![2,-1,4,0,-13,-2,-40,6,-32,2,16,24,14]),(447,![14,24,35,0,-40,3,8,-16,7,32,-23,13,-2])]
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
theorem conclusion : AffineWireTree.Solves t6069 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6069

namespace W113Vega13.C08.N6072
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6072.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x13c97acaba5b8740,0x200100111100,[.raw 2 0x3fdf55f 21 0x13b013a0138013501340230012d020f012f020c04]⟩,⟨2,0xb461f9ecb61a320,0x1200100111100,[.raw 2 0x1fdf55f 25 0x143b28391438283528342830012b0a110a10080e5515012f02]⟩,⟨2,0x8a745a7e37caa58,0x1100201010001,[.raw 2 0x17fddfd 8 0x139020127020904]⟩,⟨2,0xa8a2608c4f7008,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x194b747f9f924d28,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0x11644c240f547e38,0x1211010000111,[.raw 2 0x1d77fd5 25 0x143805350530012b02180414041104100e0e0a0c2315013b02]⟩,⟨2,0x448358101f8e878,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0xeb4050886ad1d80,0x111021010011,[.raw 2 0x357ddf5 31 0x19374b364b3101af2f092b04263c1e1e1d0a1b0a1914183c0d02f719012e02]⟩,⟨2,0x10e7adbb1b829070,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x4fa6a4951ef63a8,0x1011010200111,[.raw 2 0x1d77fd5 28 0x1963619354b33062b0b2a14201e1d01aa160a151e0d048d15013b02]⟩,⟨2,0x14f9b697eeab0108,0x100101211000,[.raw 2 0x37ddd7f 28 0x13b0201963619354b33062b0b2a14201e1d01aa160a151e0d048d15]⟩,⟨2,0x80bbc3b20eb38b0,0x200101111000,[.raw 2 0x3fdd57f 25 0x13b02143805350530012b02180414041104100e0e0a0c2315]⟩,⟨2,0x1d567210676a38,0x110100201100,[.raw 2 0x35dff5f 23 0x1350201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x1f9172ca0c097c8,0x110101201100,[.raw 2 0x35ddf5f 39 0x135020604643904a63801e13602c5300e2b0529042801c82202b6195a185a163212321009c91b]⟩,⟨2,0xae12227d4f133d0,0x1001010210011,[.raw 2 0x1f77df5 39 0x643904a63801e13602c5300e2b0529042801c82202b6195a185a163212321009c91b0135020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6072.length) := [(0x2761e291528d230,3,16),(0x5bb364cf42e68b08,3,19),(0x18e0e4a1a427b40,6,20),(0x2d51c2d59c6d3ea0,6,35),(0x7e486d6fd411adc8,6,39),(0x6c4a13b0b4e205e8,6,53),(0x9f55fed82b0fa058,6,56),(0x1fcac1778f1bb18,10,43),(0x13c8f6017cf0843a,12,43),(0x219f6e61ea374d00,13,35),(0x56ead766515529b0,13,49),(0x1e590bc1f0b4a570,13,57),(0x9a6c8fe8bb33d0c,14,49),(0x11c9d067609ea0d4,15,46),(0x24cab78fb2bf96c0,15,49),(0x54d092826507590,17,59),(0x90395176ce69b58,18,48),(0x1f9b20244ff85068,18,49),(0x4640d75d481cab0c,19,46),(0x27c45c93c74ef11c,19,48),(0x4ca953656ac144e,20,43),(0x351efd8d22415568,21,39),(0x5412ad8551d57ec,22,43),(0x1fce5087db856474,22,48),(0x44da8aa0b8709bf0,22,52),(0x2e42277947bf8760,24,35),(0x5082056a20684194,24,46),(0x13e0a5ef6d572d84,24,49),(0x8405555554f77f0,25,25),(0x18d5230b8c4c0b0,25,29),(0x45cb66f1503cf118,25,45),(0x3d39294e5a98de4,25,48),(0x1a30976be704edd8,25,52),(0x70e716fa03474c0,25,57),(0x51d311bd78b19880,26,46),(0x5aa843a94209db48,27,46),(0x5dedf1b2442bbbe4,27,49),(0xc113a3748cfba9e0,29,35),(0x6922da2507f00478,29,39),(0xf5df60853bd4db58,29,45),(0x1bd825a1b9022938,29,46),(0x32481c3b6cd95b8c,29,48),(0x3e95e21ce1cb5f20,29,52),(0x4cb39d3c5ed6f00,31,55),(0x6d31d06d74bde808,32,59),(0xb3663214a1a3d98,35,59),(0xd6ed52d3a1939e4,38,46),(0x521a345c1a319f18,39,39),(0x7cc4da893c0c9180,39,53),(0x2e3a6b50d7c43f,40,43),(0x66c4405ef0a7fca,40,48),(0x4a0cd38ec9f4610,41,46),(0x36b3854b65b0ce6,41,49),(0x501277c2896079,43,43),(0x171db3c0fc9a6f5,43,48),(0x4ece4eb15b1d4a2,43,51),(0x7faf4c3a87c002,43,53),(0x118f5c28472d066,43,55),(0x502641735ebd388,43,56),(0x1941d9e87804066,43,57),(0x150162a27fdedca9,43,59),(0x6978342a1bb80456,46,55),(0x2bf1f646a62ff994,46,56),(0x6d3d52a9a7f65862,48,48),(0x39a65b72723e9b06,48,55),(0x10b22604dc8ee2c4,48,56),(0x8b9ee6565ca4b0e6,48,57),(0x16db7e783be20eea,48,59),(0x1bbfd8ed06f72e32,49,57),(0x34ddebe136ad57e4,51,51),(0x3ee0af33888fe104,52,57),(0x805e0ab0d159ca70,52,59),(0x7702350634a8c9a4,53,59),(0x53acac80e7d4d540,55,55),(0x12a5e3545acea244,56,58),(0xeb8d08cd203e55fc,57,58),(0x2b6569fd213e7830,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t6072 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6072

namespace W113Vega13.C08.N6073
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6073
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6073.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3a0ce6646b5f4ba964,0x1200100111100,[.raw 2 0x1fdf55f 15 0x139013501340130020b020b012f02]⟩,⟨2,0x5071d9423154ab8ca,0x111001210011,[.raw 2 0x357ddf5 31 0x643819364b31012b012901962346201e1d141914161415281301fa19012e02]⟩,⟨2,0x39367fbe29e18c93e0,0x111021010011,[.raw 2 0x357ddf5 31 0x19374b364b3101af2f092b04263c1e1e1d0a1b0a1914183c0d02f719012e02]⟩,⟨2,0x1b4df9dea281e9d84c,0x200101111100,[.raw 2 0x3fdd55f 12 0x13a0130012c060138020c04]⟩,⟨2,0x181e910e7f407fe4c4,0x110101011012,[.raw 2 0x35ddd77 14 0x131022404013b012e012d022308]⟩,⟨2,0xfde64aca8d3527e4c,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0x3b4f55252fad9229e,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x3c8c672bc97a0f74d2,0x1001010100102,[.raw 2 0x1f777df 14 0x13b012e012d0223080131022404]⟩,⟨2,0x2a8469496827b99e66,0x1000120101100,[.raw 2 0x1fdf75f 31 0x12e0219374b364b3101af2f092b04263c1e1e1d0a1b0a1914183c0d02f719]⟩,⟨2,0x37e2d9e724f18e39a,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x2c24600b32db79fb42,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13b02012c02]⟩,⟨2,0xc3bcc59d30bb3b2b8,0x210010000111,[.raw 2 0x3df7fd5 12 0x13a0138013006012c020c04]⟩,⟨2,0x2ff45f88e2078872ba,0x100101111200,[.raw 2 0x37dd57f 10 0x13a0130012c06013b02]⟩,⟨2,0x1b045d62d6adbb8fce,0x110100201100,[.raw 2 0x35dff5f 23 0x1350201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x2ca751535c9eb8ce6,0x1100201010001,[.raw 2 0x17fddfd 8 0x139020127020904]⟩,⟨2,0x9925f50ce2af71dea,0x1001010210011,[.raw 2 0x1f77df5 39 0x643904a63801e13602c5300e2b0529042801c82202b6195a185a163212321009c91b0135020604]⟩,⟨2,0xd11fc27bc96fc8c22,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013502]⟩,⟨2,0xca89b1063a94977a4,0x1201011010011,[.raw 2 0x1f75df5 12 0x13901370136020608013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6073.length) := [(0xf559847b755e3af39a,1,59),(0x10dc193f45ed133bf7a,6,39),(0xf93f306e42fba803b6,6,54),(0x4444602f716abbec59a,12,48),(0x10cf06efc4b978f9f2a,12,58),(0xac25a80582bc4d6188,13,46),(0x135f3bc2af36eef8dbe,13,49),(0xd89047ce3b9b27998,14,14),(0x7c9ecb37ddc27ab282,14,56),(0x869a1c71ac19a1d8de,15,46),(0x57df3a199e95b8056a,16,49),(0x51d4c200a11356d8a6,18,48),(0x2b81077512b70afa44,20,25),(0x3efe8f0a701e01ae,20,43),(0xe6e29bc9150b28ee8a,20,45),(0x2f2d779343aec9b4b0e,20,46),(0x2e93564bf484d75fdc,21,35),(0x3f188a01ee7c8ee4c0,22,35),(0x6b78f27ec9e2600d04,24,49),(0x324f159b80f18f03ac,25,25),(0x195ecc9c5439b66438,25,29),(0x4335373634d9da056,25,43),(0x11e88cd0709cd85ea0,25,44),(0xf833ab092d9c0fcdd2,25,45),(0xfe69ace29084f455b2,26,46),(0x230bbdc27fe228926c,29,29),(0x6be87c91d9e4906bba,29,39),(0x4f729c4f6b215f1d8,29,43),(0x1744c7f276c781ab4b6,29,46),(0x1206b34ddf21c642dd4,29,49),(0x278f94340c59441c92,30,46),(0x61f2dc6a0d0b22104,32,32),(0x398153672d78d8e2f6,32,57),(0x49e70264c8820f6936,33,56),(0x46ae2e24d1e1242d054,35,48),(0x1b4633b8e55c01b530c,35,51),(0x57e478e4dd16516e1de,35,52),(0x3721fe798a0c4018c0c,35,59),(0x7f27f1436a536c7d9,38,46),(0x90052f438ced6945,38,55),(0x751e5705ccb77c150,38,56),(0x5f1a80fdcbd0b90d45,39,53),(0xd8d8aaa3c9695755,40,43),(0x7bc231718c331f4,40,48),(0x145bfd9963423a5931,40,49),(0x2d71a212adfac310b,41,46),(0x79159c04f103a45e1,43,44),(0x2aaae5e203cff6f4b2,43,46),(0xc61e6385963edae5b,43,53),(0x52e485599677de3ba,43,55),(0x60ff6029a24ba0afd,43,56),(0x76486e0639e5b0cc9e,44,44),(0xb55cb51e3bbd4df60f,44,45),(0xad4e4290783747d3ed,45,48),(0xa8fd989c78cc035d6f,45,52),(0xc058d3992c22647a1,46,49),(0xeb8c7c32be8a55d0c8,46,55),(0xee632698d086bfb49b,47,58),(0x134c4283cc3225ba05b,48,49),(0x158eccb3db17334057,48,53),(0xd92a925b64963d2c8b,48,55),(0xa0937310794f46e175,48,57),(0xd60d03d1ebb5da9378,48,59),(0x118d7f5ee3fbae7a142,49,55),(0x98cd2301f413e40ab5,49,57),(0x1225c0db20b783a4f04,51,53),(0x20b852b23c953a7924,52,56),(0x25e1a65ecbef001190a,52,57),(0xbaa918384af53f8645,55,55),(0x5ed28864f2a52dcd30,56,57),(0x324b50d9fd8cbe17c5,56,59),(0x18e95dfadb7330dd3bd,57,57),(0x148b1b975b3284715de,57,58),(0x1aec23330837d4e82a8,59,59)]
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
theorem conclusion : AffineWireTree.Solves t6073 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6073

namespace W113Vega13.C08.N6075
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6075
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6075.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x50a11,0x1200100111100,[.raw 2 0x1fdf55f 15 0x139013501340130020b020b012f02]⟩,⟨2,34734,0x1200101111100,[.raw 2 0x1fdd55f 27 0x1e390f300f2e14230a20061e041a0c11040e040d14033c17013802]⟩,⟨2,72452,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,13209,0x121001011011,[.raw 2 0x377dd75 6 0x13102013302]⟩,⟨2,82405,0x111201010001,[.raw 2 0x357ddfd 12 0x1330131012d06012e020104]⟩,⟨2,52013,0x111021010011,[.raw 2 0x357ddf5 31 0x19374b364b3101af2f092b04263c1e1e1d0a1b0a1914183c0d02f719012e02]⟩,⟨2,0x1a277,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x3d9d4,0x1001010120100,[.raw 2 0x1f777df 8 0x13b020131022404]⟩,⟨2,55430,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6075.length) := [(2655,0,0),(4803,0,1),(5116,0,2),(4089,0,3),(5084,0,4),(4060,0,5),(4050,0,6),(3788,0,7),(4026,0,8),(3948,0,9),(4239,0,10),(4044,0,11),(4532,0,12),(2139,1,1),(4191,1,2),(4430,1,3),(4839,1,4),(4427,1,5),(4419,1,6),(4571,1,7),(4425,1,8),(4471,1,9),(4418,1,10),(4425,1,11),(4413,1,12),(2138,2,2),(4401,2,3),(4898,2,4),(4337,2,5),(4478,2,6),(4238,2,7),(4351,2,8),(4468,2,9),(4553,2,10),(4480,2,11),(4868,2,12),(0x16c073,2,35),(2352,3,3),(4103,3,4),(4675,3,5),(4739,3,6),(4673,3,7),(4689,3,8),(4697,3,9),(4682,3,10),(4711,3,11),(4667,3,12),(61605,3,40),(2529,4,4),(4176,4,5),(4056,4,6),(4196,4,7),(4146,4,8),(4042,4,9),(4121,4,10),(4022,4,11),(4018,4,12),(2341,5,5),(4686,5,6),(4758,5,7),(4681,5,8),(4698,5,9),(4616,5,10),(4687,5,11),(4520,5,12),(2327,6,6),(4660,6,7),(4700,6,8),(0x586246,6,9),(4657,6,10),(4666,6,11),(4668,6,12),(0xf5642,6,21),(0x12f9ed,6,39),(0x2e5d3,6,43),(0x368383,6,44),(0x142a6e,6,45),(0x5ea841,6,53),(2549,7,7),(4742,7,8),(4724,7,9),(4425,7,10),(4622,7,11),(3956,7,12),(2348,8,8),(4700,8,9),(4636,8,10),(4707,8,11),(4532,8,12),(2323,9,9),(4673,9,10),(4700,9,11),(4558,9,12),(35087,9,43),(0x361fa,9,45),(2374,10,10),(4681,10,11),(4961,10,12),(0x53cb35,10,35),(2341,11,11),(4724,11,12),(2859,12,12),(0x1f8f04,12,49),(0x8ecec,13,35),(0x10c1d5,14,35),(0x37d7b,14,46),(0xd9102,15,35),(0x8b917,15,46),(92873,15,58),(0x5d80a,17,35),(0xaf5a9,17,46),(0x3c0ee,20,45),(0x203b5,21,35),(3793,21,43),(27642,21,44),(0x2b4e1,21,45),(0x3de60,21,46),(0x8d3d3,21,48),(40288,21,49),(640,22,49),(0x24688,23,35),(2948,23,58),(0x40c0f,24,58),(30357,25,49),(65861,28,46),(9723,28,58),(57413,29,58),(1145,32,40),(0x5cf4e,32,46),(0xa4c07,32,47),(36386,32,56),(0xd870c,32,57),(0x84d42,32,58),(0x62018,33,58),(93639,35,43),(0x40e359,35,48),(0x25270b,35,52),(0xa6728,35,57),(0xab192,39,53),(0x26177,39,58),(2428,40,43),(6513,40,48),(848,43,43),(0x1f110,43,45),(50504,43,46),(38109,43,47),(9122,43,51),(0x1eca8,43,53),(95861,43,58),(0x6a8fb,44,53),(0x18069e,44,58),(0x366533,45,47),(0x150198,45,53),(0x1b0028,45,59),(0x123fc2,46,51),(0x1576e1,46,54),(0xb0e0b,46,59),(82257,47,52),(0x65d48,48,53),(0xc4918,48,56),(0x25e491,48,57),(0x40731,49,56),(0xf8ea3,49,57),(11011,49,58),(0xb320c,50,53),(8982,52,56),(0xe8446,52,57),(0x10de1e,53,53),(0x107f77,57,57),(0xcb58c,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(20602,![4,2,3,0,-4,1,0,-2,1,3,-3,-1,-3]),(1029,![16,-3,15,0,-4,-5,0,-26,-5,-4,12,2,40])]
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
theorem conclusion : AffineWireTree.Solves t6075 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6075

namespace W113Vega13.C08.N6076
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6076
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6076.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3b4d75e45a166b554eb150,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0x800f47eb8f6b6e8a722fc0,0x1200100111100,[.raw 2 0x1fdf55f 15 0x139013501340130020b020b012f02]⟩,⟨2,0xa0490a727d54b8fe37150,0x211010000011,[.raw 2 0x3d77ff5 27 0x138021e390f300f2e14230a20061e041a0c11040e040d14033c17]⟩,⟨2,0x706ee34fdfe928d9a1788,0x1001010120110,[.raw 2 0x1f777d7 11 0x13602193b012b01261907]⟩,⟨2,0x12fbb91cc235ec14fc2858,0x111200010011,[.raw 2 0x357fdf5 27 0xf3a19380f35022b1a1d0618041404110a10060e4115012e020604]⟩,⟨2,0x97e8445cb3b27a8e6ebc8,0x111201010001,[.raw 2 0x357ddfd 12 0x1330131012d06012e020104]⟩,⟨2,0x1242b5353434d8195423d0,0x111021010011,[.raw 2 0x357ddf5 31 0x19374b364b3101af2f092b04263c1e1e1d0a1b0a1914183c0d02f719012e02]⟩,⟨2,0x44d64d4272f5dc6ccd94a0,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x327c37e297fd37c7961218,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13402012f022404]⟩,⟨2,0x557b9ec8f19db882286b0,0x110201010101,[.raw 2 0x35fdddd 28 0x1963301962d072b012a012646213c203c0e02c511013a012f012e06]⟩,⟨2,0x381ebfcfd5be0f3cd72bf0,0x1001010110120,[.raw 2 0x1f775df 6 0x13602013b02]⟩,⟨2,0x49a46e0b047786130f858,0x110101021001,[.raw 2 0x35ddf7d 11 0x193b012b01261907013602]⟩,⟨2,0x1b7f9db3dcd63ccc8f8880,0x1010010101112,[.raw 2 0x1df7757 29 0x233b14331930282e022b1927502302201016100e0c0d32035519012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6076.length) := [(0x1cef3b28db276162c93cf0,3,38),(0x601a4a796d9aa303346330,6,27),(0x146d2de47e06393635c2a8,9,43),(0x2128beaf6f7a177866680,13,49),(0x3e0e3f60ea95e666a05898,13,53),(0x3581918ca781b70ddc7900,13,58),(0x443e5fd2260fc79a157088,13,59),(0x28ab7f2cbe53a5c419b800,14,14),(0xb911bfcdff6cc884220fd0,14,35),(0x6ecbcedbaff684259db5e0,14,48),(0xcd2f19ceb9a361f5ff12e0,14,59),(0x218c3f90a49ac407c984100,15,35),(0xb4e011ac1d8e8b23e7f308,15,46),(0x1227eacd833ea75018c760,15,59),(0xccaa6b506d4185f427db0,16,48),(0xe4a37876fda24450738a0,17,25),(0x17d556efc20df5566d69930,17,35),(0xfc26e43acde85b2df01a0,18,48),(0x3824cda82d5076b6762cd0,19,35),(0xde540251f9c88a5c8735e0,20,46),(0x8869768ba87f62d9421438,20,59),(0x191f4c971a011e4b558660,21,21),(0x11f0afb54f27adc36abeff0,21,35),(0x307224560b292291ac274,21,43),(0x4784ad275298389162e030,21,45),(0xad762be1f85183c80c40,21,59),(0x130200ca58de6723c2e90c0,22,48),(0xcb0ca7e1abccde1547ae78,25,52),(0x3ece3f79c102cbbc55cff0,25,53),(0xb07911139c692a4e97a230,25,58),(0x45ef1de17ab5c2d55eba80,27,45),(0x54d8c68b9549dc2bde80f8,27,46),(0x22dbebe1528e742fe32b50,27,59),(0x192f52a47c9fcef7f01b0e0,29,45),(0x1ed119e39d330712edf18,29,59),(0x2a4d06197088a643fb2df8,30,46),(0x37b3769cc59823f32b1d8,32,38),(0x1c42dc20eb3167178fca270,32,46),(0x84b69f2bc62d0aa3e93ea8,32,51),(0xe2bc67ad1118d1cb820ef8,32,57),(0x1178223a10fd68b953ba540,32,58),(0x2b28a8ac67b8aace25c4ba0,33,35),(0x55f5741c5280eebafb2950,33,53),(0x11a32dd58a356769dd80ae0,33,59),(0x1ff7952d6cb80c7e9eaff0,35,38),(0x15fd7ea911a434ddaf0750,35,42),(0x3814d35a37e5683eeb376c,35,43),(0x1f25da981c83a557321e60,35,48),(0x109a4ad515c6b6a960c28,35,57),(0x2f17560a75136d8a3bfac0,37,48),(0x5033fa14a98b889ede09,38,43),(0x9ac803451b36bbb0daa5c,38,46),(0xc5c41a1d3fa78851a14c8,38,58),(0x4e53d026325bd851c2dd0,38,59),(0x2a5ddb6b18baaa0b98a3620,39,45),(0xe11b603ca010ea32cc40,40,43),(0xc7ba121dbaa775a95090,40,48),(0xcc09f39d7a7d7d8fa767c,40,49),(0xb7f7a1b5c8d549c6e210c,40,52),(0x121315632a04bab12d192c,42,46),(0x5249e3fb58ebebd5f6de3,43,45),(0x13da6c8495cd97e9e82f29,43,46),(0x4de3ee81019099bfc25b5,43,53),(0x89ee571e6c9d0c4030671,43,56),(0xbd431e1107a75c6f2c047,43,57),(0x1f0fb6a73ccabd6cbe51aa,43,58),(0x31438ce36a1ee49d2e6e0,43,59),(0xf0b13ef3a4d89acd6dc8f0,44,58),(0xeaff2bad56a896a96dcc54,45,47),(0x17a6307e32806c3c1c0812c,48,53),(0x27d942bbe6df499e98566bc,48,57),(0x105127333cd418f91cff5dc,48,58),(0x5419d913d60a412f7e5af8,49,57),(0x2debb16ffb7e0a92c8bd50,51,53),(0x45477ee444707568830cc78,52,57),(0x5130f717a57033869e0114,52,58),(0x171560590919d5b0cab5e88,54,58),(0x2bba5c8e377a030ce2adec0,57,57),(0x584597ab0fa66dc0809de0,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6076 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6076

namespace W113Vega13.C08.N6077
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6077
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6077.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x75b6b,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,30132,0x111021000011,[.raw 2 0x357dff5 28 0x12f0201963002932e0b2b06260a1f321e0a193c180a0f320d03c215]⟩,⟨2,82353,0x111201010001,[.raw 2 0x357ddfd 34 0x4b36193519337d2d062b012a012809266e1d1e160a150a0e02f7190130012f012e06]⟩,⟨2,95003,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x20c19,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3401962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,0x1be8b,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13402012f022404]⟩,⟨2,46528,0x1001011210001,[.raw 2 0x1f75dfd 33 0x6436643419337d2e01962d082b0528082601962301b41932151e0e04bf19013202]⟩,⟨2,15345,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6077.length) := [(46343,0,0),(92346,0,1),(92421,0,2),(92136,0,3),(92434,0,4),(92307,0,5),(92250,0,6),(92213,0,7),(92183,0,8),(92269,0,9),(91953,0,10),(92167,0,11),(92288,0,12),(46247,1,1),(92529,1,2),(92206,1,3),(91988,1,4),(92276,1,5),(0x1c66da,1,6),(92227,1,7),(92306,1,8),(92277,1,9),(92191,1,10),(92525,1,11),(92306,1,12),(46355,2,2),(92163,2,3),(91858,2,4),(92296,2,5),(92394,2,6),(92197,2,7),(92307,2,8),(92206,2,9),(92086,2,10),(92592,2,11),(92297,2,12),(46189,3,3),(92333,3,4),(92302,3,5),(92317,3,6),(92338,3,7),(92327,3,8),(92351,3,9),(92479,3,10),(92175,3,11),(92240,3,12),(46476,4,4),(92280,4,5),(92107,4,6),(92375,4,7),(92156,4,8),(92315,4,9),(92300,4,10),(91866,4,11),(92314,4,12),(46133,5,5),(92324,5,6),(92273,5,7),(92301,5,8),(92314,5,9),(92366,5,10),(92252,5,11),(92214,5,12),(46158,6,6),(92275,6,7),(92361,6,8),(0x3fd829,6,9),(92296,6,10),(92284,6,11),(0x77dc48,6,12),(0x4b161,6,50),(46149,7,7),(92304,7,8),(92254,7,9),(92383,7,10),(92319,7,11),(92285,7,12),(46168,8,8),(92350,8,9),(92391,8,10),(92297,8,11),(92258,8,12),(46219,9,9),(92460,9,10),(92062,9,11),(92137,9,12),(0x3dbca5,9,47),(46299,10,10),(92064,10,11),(92239,10,12),(46496,11,11),(92589,11,12),(0x1579f6,11,54),(46200,12,12),(56306,12,32),(0x42dfa,12,43),(0x3ff5dc,12,52),(0x254ce8,13,35),(0xc0296,13,48),(94377,13,52),(0xf6346,13,54),(55526,14,14),(0x7daf6,14,35),(0x73768,14,47),(0x6447b,14,54),(0x39880,15,35),(0x6129e,15,48),(8765,15,54),(0x60b83,16,35),(0x34736,17,48),(0x91d81,20,35),(0x93b00,20,45),(0x736d2,20,46),(0x83a6b,20,48),(0x11489b,21,35),(0x27e0c,21,45),(0x49080,22,54),(24175,23,48),(12643,24,43),(17557,24,48),(24953,25,31),(18586,25,32),(1411,25,33),(4948,25,43),(0xc06c8,25,45),(0x42d49,25,49),(0x2bb47,25,50),(0x6a168,25,52),(0x4ca56,26,48),(0x3f6d3,26,54),(21207,27,48),(0x5db36,27,54),(0x64af0,28,48),(0x1d062,28,54),(0x3db96,29,45),(0x69bb7,29,46),(0x7d007,29,48),(0xa8fad,30,35),(0x2c648,30,48),(0x52d20,30,54),(0x378a9,31,35),(92037,31,54),(0x98c43,32,34),(0x2c660,32,44),(0xc0f36,32,45),(0x96c93,32,46),(0x58892,32,48),(0xc395f,32,54),(0x1b310,33,35),(0x22c48,33,48),(85851,34,43),(0x23b56,34,52),(0xe0987,35,39),(0xeb2a6,35,49),(0x2390c,39,45),(0x16c120,39,46),(1487,43,43),(95278,43,44),(41535,43,45),(29067,43,46),(17391,43,52),(51579,43,54),(0x920e5,44,44),(0x58aa2,44,52),(0x30270,45,49),(0xfa326,45,52),(0x55ee9,46,51),(0xfb653,46,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1194,![22,10,26,0,-23,9,13,-13,9,22,-3,-40,-29]),(82319,![2,2,3,-2,-3,0,0,-1,0,-1,-3,4,1]),(44,![17,21,33,-17,-28,-4,3,-7,-4,-15,-28,40,11])]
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
theorem conclusion : AffineWireTree.Solves t6077 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6077

namespace W113Vega13.C08.N6078
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6078
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6078.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x30130,0x111021000011,[.raw 2 0x357dff5 28 0x12f0201963002932e0b2b06260a1f321e0a193c180a0f320d03c215]⟩,⟨2,0x55075,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0x51e2a,0x110201010001,[.raw 2 0x35fddfd 17 0x1934012b012619070130012f012e020908]⟩,⟨2,10966,0x1001210111100,[.raw 2 0x1f7755f 26 0x12a01290128032614210a1f1e1a66180a140a13029815013402]⟩,⟨2,0x1a79b,0x1001210101110,[.raw 2 0x1f77757 17 0x130012f012e0209081934012b01261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6078.length) := [(701,0,0),(2276,0,1),(2171,0,2),(2223,0,3),(1203,0,4),(2282,0,5),(2139,0,6),(2286,0,7),(2165,0,8),(2331,0,9),(2188,0,10),(2044,0,11),(2296,0,12),(0x182156,0,35),(966,1,1),(1972,1,2),(1930,1,3),(2314,1,4),(1918,1,5),(1954,1,6),(1928,1,7),(1939,1,8),(1940,1,9),(1938,1,10),(1995,1,11),(1955,1,12),(1009,2,2),(1955,2,3),(2234,2,4),(1901,2,5),(0x9a057,2,6),(1986,2,7),(1949,2,8),(1861,2,9),(1955,2,10),(2191,2,11),(2030,2,12),(984,3,3),(2283,3,4),(1951,3,5),(1983,3,6),(1949,3,7),(1993,3,8),(1923,3,9),(1972,3,10),(1994,3,11),(1932,3,12),(0x1643b4,3,13),(0x90173,3,15),(0x32ec2,3,33),(1165,3,40),(0x191ce4,3,49),(0x96de8,3,51),(0x2369d,3,52),(543,4,4),(2282,4,5),(2129,4,6),(2360,4,7),(2196,4,8),(2257,4,9),(2217,4,10),(2291,4,11),(2417,4,12),(1007,5,5),(2036,5,6),(1898,5,7),(2049,5,8),(2046,5,9),(2000,5,10),(1700,5,11),(1799,5,12),(1043,6,6),(1927,6,7),(2066,6,8),(0x26899e,6,9),(2059,6,10),(1743,6,11),(1817,6,12),(0x421dc,6,17),(0x84af8,6,22),(0x87423,6,24),(0x2ed0e,6,32),(0x84f75,6,44),(0x81255,6,45),(0x11a67c,6,49),(0x36643,6,50),(971,7,7),(1891,7,8),(1876,7,9),(1908,7,10),(2125,7,11),(2007,7,12),(1044,8,8),(2040,8,9),(2033,8,10),(1732,8,11),(1787,8,12),(1070,9,9),(2029,9,10),(1546,9,11),(1751,9,12),(1011,10,10),(1808,10,11),(1834,10,12),(0xfd2f7,10,35),(0x57a98f,10,46),(0x4fc46,10,52),(1503,11,11),(2429,11,12),(1087,12,12),(0x8cdb1,12,14),(0x432d41,12,35),(73825,12,43),(0x36828,12,49),(0x1fa68,13,17),(0x8327c,13,35),(0x8035a,13,48),(0x2f275,13,52),(0x21f6d,14,14),(0x175a7b,14,35),(63,14,43),(0x5bc96,14,46),(0xb3588,14,49),(0x12271b,14,52),(7167,15,43),(0x19a63,15,46),(0x28838,16,35),(0x1b832,16,48),(21155,17,30),(2913,17,31),(0x1c8a5,17,32),(0x1961f,17,46),(0x32d11,17,47),(0x25012,18,32),(23528,18,43),(93960,18,46),(0x31947,20,44),(7335,20,46),(0x3422e,22,32),(2337,22,43),(14325,24,44),(0xcf3a7,24,48),(5485,25,44),(0x3795f,27,46),(0x3d18b,29,48),(0x825a7,30,35),(9612,30,46),(0x1fafa,30,48),(2616,31,32),(0x2cfab,31,35),(58248,32,32),(41208,32,43),(0x22654,32,45),(0x42649,32,46),(0x36c28,32,50),(0x15c4fd,32,52),(0xa9585,33,46),(64792,35,40),(14151,35,43),(0x1db41,35,47),(0x10c533,35,49),(0x2c375,35,52),(27409,39,44),(0x57ce6,39,52),(891,40,43),(3082,43,43),(19823,43,49),(85839,43,52),(0x6a8d2,44,44),(0x9d68e,44,48),(73116,46,49),(0xf136f,48,48),(0x179bec,49,52),(0x9caa0,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(171,![2,-1,-7,0,-6,11,11,-6,11,17,8,-40,-19])]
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
theorem conclusion : AffineWireTree.Solves t6078 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6078

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve6078 : AffineWireTree.Solves t6078 goal := N6078.conclusion
theorem solve6077 : AffineWireTree.Solves t6077 goal := N6077.conclusion
theorem solve6076 : AffineWireTree.Solves t6076 goal := N6076.conclusion
theorem solve6075 : AffineWireTree.Solves t6075 goal := N6075.conclusion
theorem solve6074 : AffineWireTree.Solves t6074 goal := AffineWireTree.combine t6074 l6074 goal solve6075 solve6076
theorem solve6073 : AffineWireTree.Solves t6073 goal := N6073.conclusion
theorem solve6072 : AffineWireTree.Solves t6072 goal := N6072.conclusion
theorem solve6071 : AffineWireTree.Solves t6071 goal := AffineWireTree.combine t6071 l6071 goal solve6072 solve6073
theorem solve6070 : AffineWireTree.Solves t6070 goal := AffineWireTree.combine t6070 l6070 goal solve6071 solve6074
theorem solve6069 : AffineWireTree.Solves t6069 goal := N6069.conclusion
theorem solve6068 : AffineWireTree.Solves t6068 goal := N6068.conclusion
theorem solve6067 : AffineWireTree.Solves t6067 goal := AffineWireTree.combine t6067 l6067 goal solve6068 solve6069
theorem solve6066 : AffineWireTree.Solves t6066 goal := AffineWireTree.combine t6066 l6066 goal solve6067 solve6070
theorem solve6065 : AffineWireTree.Solves t6065 goal := N6065.conclusion
theorem solve6064 : AffineWireTree.Solves t6064 goal := N6064.conclusion
theorem solve6063 : AffineWireTree.Solves t6063 goal := N6063.conclusion
theorem solve6062 : AffineWireTree.Solves t6062 goal := AffineWireTree.combine t6062 l6062 goal solve6063 solve6064
theorem solve6061 : AffineWireTree.Solves t6061 goal := AffineWireTree.combine t6061 l6061 goal solve6062 solve6065
theorem solve6060 : AffineWireTree.Solves t6060 goal := N6060.conclusion
theorem solve6059 : AffineWireTree.Solves t6059 goal := N6059.conclusion
theorem solve6058 : AffineWireTree.Solves t6058 goal := N6058.conclusion
theorem solve6057 : AffineWireTree.Solves t6057 goal := AffineWireTree.combine t6057 l6057 goal solve6058 solve6059
theorem solve6056 : AffineWireTree.Solves t6056 goal := N6056.conclusion
theorem solve6055 : AffineWireTree.Solves t6055 goal := AffineWireTree.combine t6055 l6055 goal solve6056 solve6057
theorem solve6054 : AffineWireTree.Solves t6054 goal := N6054.conclusion
theorem solve6053 : AffineWireTree.Solves t6053 goal := N6053.conclusion
theorem solve6052 : AffineWireTree.Solves t6052 goal := N6052.conclusion
theorem solve6051 : AffineWireTree.Solves t6051 goal := AffineWireTree.combine t6051 l6051 goal solve6052 solve6053
theorem solve6050 : AffineWireTree.Solves t6050 goal := N6050.conclusion
theorem solve6049 : AffineWireTree.Solves t6049 goal := AffineWireTree.combine t6049 l6049 goal solve6050 solve6051
theorem solve6048 : AffineWireTree.Solves t6048 goal := N6048.conclusion
theorem solve6047 : AffineWireTree.Solves t6047 goal := AffineWireTree.combine t6047 l6047 goal solve6048 solve6049
theorem solve6046 : AffineWireTree.Solves t6046 goal := AffineWireTree.combine t6046 l6046 goal solve6047 solve6054
theorem solve6045 : AffineWireTree.Solves t6045 goal := AffineWireTree.combine t6045 l6045 goal solve6046 solve6055
theorem solve6044 : AffineWireTree.Solves t6044 goal := AffineWireTree.combine t6044 l6044 goal solve6045 solve6060
theorem solve6043 : AffineWireTree.Solves t6043 goal := AffineWireTree.combine t6043 l6043 goal solve6044 solve6061
theorem solve6042 : AffineWireTree.Solves t6042 goal := AffineWireTree.combine t6042 l6042 goal solve6043 solve6066
theorem solve6041 : AffineWireTree.Solves t6041 goal := N6041.conclusion
theorem solve6040 : AffineWireTree.Solves t6040 goal := N6040.conclusion
theorem solve6039 : AffineWireTree.Solves t6039 goal := N6039.conclusion
theorem solve6038 : AffineWireTree.Solves t6038 goal := N6038.conclusion
theorem solve6037 : AffineWireTree.Solves t6037 goal := AffineWireTree.combine t6037 l6037 goal solve6038 solve6039
theorem solve6036 : AffineWireTree.Solves t6036 goal := N6036.conclusion
theorem solve6035 : AffineWireTree.Solves t6035 goal := AffineWireTree.combine t6035 l6035 goal solve6036 solve6037
theorem solve6034 : AffineWireTree.Solves t6034 goal := AffineWireTree.combine t6034 l6034 goal solve6035 solve6040
theorem solve6033 : AffineWireTree.Solves t6033 goal := AffineWireTree.combine t6033 l6033 goal solve6034 solve6041
theorem solve6032 : AffineWireTree.Solves t6032 goal := N6032.conclusion
theorem solve6031 : AffineWireTree.Solves t6031 goal := N6031.conclusion
theorem solve6030 : AffineWireTree.Solves t6030 goal := N6030.conclusion
theorem solve6029 : AffineWireTree.Solves t6029 goal := N6029.conclusion
theorem solve6028 : AffineWireTree.Solves t6028 goal := N6028.conclusion
theorem solve6027 : AffineWireTree.Solves t6027 goal := AffineWireTree.combine t6027 l6027 goal solve6028 solve6029
theorem solve6026 : AffineWireTree.Solves t6026 goal := AffineWireTree.combine t6026 l6026 goal solve6027 solve6030
theorem solve6025 : AffineWireTree.Solves t6025 goal := N6025.conclusion
theorem solve6024 : AffineWireTree.Solves t6024 goal := AffineWireTree.combine t6024 l6024 goal solve6025 solve6026
theorem solve6023 : AffineWireTree.Solves t6023 goal := AffineWireTree.combine t6023 l6023 goal solve6024 solve6031
theorem solve6022 : AffineWireTree.Solves t6022 goal := N6022.conclusion
theorem solve6021 : AffineWireTree.Solves t6021 goal := AffineWireTree.combine t6021 l6021 goal solve6022 solve6023
theorem solve6020 : AffineWireTree.Solves t6020 goal := AffineWireTree.combine t6020 l6020 goal solve6021 solve6032
theorem solve6019 : AffineWireTree.Solves t6019 goal := AffineWireTree.combine t6019 l6019 goal solve6020 solve6033
theorem solve6018 : AffineWireTree.Solves t6018 goal := AffineWireTree.combine t6018 l6018 goal solve6019 solve6042
theorem solve6017 : AffineWireTree.Solves t6017 goal := AffineWireTree.combine t6017 l6017 goal solve6018 solve6077
theorem solve6016 : AffineWireTree.Solves t6016 goal := N6016.conclusion
theorem solve6015 : AffineWireTree.Solves t6015 goal := N6015.conclusion
theorem solve6014 : AffineWireTree.Solves t6014 goal := AffineWireTree.combine t6014 l6014 goal solve6015 solve6016
theorem solve6013 : AffineWireTree.Solves t6013 goal := N6013.conclusion
theorem solve6012 : AffineWireTree.Solves t6012 goal := AffineWireTree.combine t6012 l6012 goal solve6013 solve6014
theorem solve6011 : AffineWireTree.Solves t6011 goal := N6011.conclusion
theorem solve6010 : AffineWireTree.Solves t6010 goal := N6010.conclusion
theorem solve6009 : AffineWireTree.Solves t6009 goal := AffineWireTree.combine t6009 l6009 goal solve6010 solve6011
theorem solve6008 : AffineWireTree.Solves t6008 goal := AffineWireTree.combine t6008 l6008 goal solve6009 solve6012
theorem solve6007 : AffineWireTree.Solves t6007 goal := AffineWireTree.combine t6007 l6007 goal solve6008 solve6017
theorem solve6006 : AffineWireTree.Solves t6006 goal := AffineWireTree.combine t6006 l6006 goal solve6007 solve6078
theorem solve6005 : AffineWireTree.Solves t6005 goal := N6005.conclusion
theorem solve6004 : AffineWireTree.Solves t6004 goal := N6004.conclusion
theorem solve6003 : AffineWireTree.Solves t6003 goal := N6003.conclusion
theorem solve6002 : AffineWireTree.Solves t6002 goal := N6002.conclusion
theorem solve6001 : AffineWireTree.Solves t6001 goal := AffineWireTree.combine t6001 l6001 goal solve6002 solve6003
theorem solve6000 : AffineWireTree.Solves t6000 goal := AffineWireTree.combine t6000 l6000 goal solve6001 solve6004
theorem solve5999 : AffineWireTree.Solves t5999 goal := N5999.conclusion
theorem solve5998 : AffineWireTree.Solves t5998 goal := AffineWireTree.combine t5998 l5998 goal solve5999 solve6000
theorem solve5997 : AffineWireTree.Solves t5997 goal := AffineWireTree.combine t5997 l5997 goal solve5998 solve6005
theorem solve5996 : AffineWireTree.Solves t5996 goal := AffineWireTree.combine t5996 l5996 goal solve5997 solve6006
theorem solve5995 : AffineWireTree.Solves t5995 goal := N5995.conclusion
theorem solve5994 : AffineWireTree.Solves t5994 goal := N5994.conclusion
theorem solve5993 : AffineWireTree.Solves t5993 goal := N5993.conclusion
theorem solve5992 : AffineWireTree.Solves t5992 goal := N5992.conclusion
theorem solve5991 : AffineWireTree.Solves t5991 goal := AffineWireTree.combine t5991 l5991 goal solve5992 solve5993
theorem solve5990 : AffineWireTree.Solves t5990 goal := AffineWireTree.combine t5990 l5990 goal solve5991 solve5994
theorem solve5989 : AffineWireTree.Solves t5989 goal := N5989.conclusion
theorem solve5988 : AffineWireTree.Solves t5988 goal := AffineWireTree.combine t5988 l5988 goal solve5989 solve5990
theorem solve5987 : AffineWireTree.Solves t5987 goal := N5987.conclusion
theorem solve5986 : AffineWireTree.Solves t5986 goal := AffineWireTree.combine t5986 l5986 goal solve5987 solve5988
theorem solve5985 : AffineWireTree.Solves t5985 goal := AffineWireTree.combine t5985 l5985 goal solve5986 solve5995
theorem solve5984 : AffineWireTree.Solves t5984 goal := N5984.conclusion
theorem solve5983 : AffineWireTree.Solves t5983 goal := N5983.conclusion
theorem solve5982 : AffineWireTree.Solves t5982 goal := AffineWireTree.combine t5982 l5982 goal solve5983 solve5984
theorem solve5981 : AffineWireTree.Solves t5981 goal := N5981.conclusion
theorem solve5980 : AffineWireTree.Solves t5980 goal := N5980.conclusion
theorem solve5979 : AffineWireTree.Solves t5979 goal := N5979.conclusion
theorem solve5978 : AffineWireTree.Solves t5978 goal := AffineWireTree.combine t5978 l5978 goal solve5979 solve5980
theorem solve5977 : AffineWireTree.Solves t5977 goal := AffineWireTree.combine t5977 l5977 goal solve5978 solve5981
theorem solve5976 : AffineWireTree.Solves t5976 goal := AffineWireTree.combine t5976 l5976 goal solve5977 solve5982
theorem solve5975 : AffineWireTree.Solves t5975 goal := N5975.conclusion
theorem solve5974 : AffineWireTree.Solves t5974 goal := N5974.conclusion
theorem solve5973 : AffineWireTree.Solves t5973 goal := AffineWireTree.combine t5973 l5973 goal solve5974 solve5975
theorem solve5972 : AffineWireTree.Solves t5972 goal := N5972.conclusion
theorem solve5971 : AffineWireTree.Solves t5971 goal := AffineWireTree.combine t5971 l5971 goal solve5972 solve5973
theorem solve5970 : AffineWireTree.Solves t5970 goal := N5970.conclusion
theorem solve5969 : AffineWireTree.Solves t5969 goal := AffineWireTree.combine t5969 l5969 goal solve5970 solve5971
theorem solve5968 : AffineWireTree.Solves t5968 goal := AffineWireTree.combine t5968 l5968 goal solve5969 solve5976
theorem solve5967 : AffineWireTree.Solves t5967 goal := N5967.conclusion
theorem solve5966 : AffineWireTree.Solves t5966 goal := AffineWireTree.combine t5966 l5966 goal solve5967 solve5968
theorem solve5965 : AffineWireTree.Solves t5965 goal := AffineWireTree.combine t5965 l5965 goal solve5966 solve5985
theorem solve5964 : AffineWireTree.Solves t5964 goal := N5964.conclusion
theorem solve5963 : AffineWireTree.Solves t5963 goal := N5963.conclusion
theorem solve5962 : AffineWireTree.Solves t5962 goal := AffineWireTree.combine t5962 l5962 goal solve5963 solve5964
theorem solve5961 : AffineWireTree.Solves t5961 goal := N5961.conclusion
theorem solve5960 : AffineWireTree.Solves t5960 goal := N5960.conclusion
theorem solve5959 : AffineWireTree.Solves t5959 goal := AffineWireTree.combine t5959 l5959 goal solve5960 solve5961
theorem solve5958 : AffineWireTree.Solves t5958 goal := AffineWireTree.combine t5958 l5958 goal solve5959 solve5962
theorem solve5957 : AffineWireTree.Solves t5957 goal := AffineWireTree.combine t5957 l5957 goal solve5958 solve5965
theorem solve5956 : AffineWireTree.Solves t5956 goal := AffineWireTree.combine t5956 l5956 goal solve5957 solve5996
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
    have v3354 : Valid t3354 x := by
      refine push_valid 38 t1212 ⟨negLinear l1212, true⟩ x v1212 ?_
      change 0 < evalLinear (negLinear l1212) x
      rw [evalLinear_neg, e1212]
      exact neg_pos.mpr (hneg 5294 (by decide))
    have e3354 : evalLinear l3354 x = signedMass w 3667 := eval_mask w 3667 l3354 (by decide +kernel)
    have v5776 : Valid t5776 x := by
      refine push_valid 38 t3354 ⟨negLinear l3354, true⟩ x v3354 ?_
      change 0 < evalLinear (negLinear l3354) x
      rw [evalLinear_neg, e3354]
      exact neg_pos.mpr (hneg 3667 (by decide))
    have e5776 : evalLinear l5776 x = signedMass w 4412 := eval_mask w 4412 l5776 (by decide +kernel)
    have v5954 : Valid t5954 x := by
      refine push_valid 38 t5776 ⟨negLinear l5776, true⟩ x v5776 ?_
      change 0 < evalLinear (negLinear l5776) x
      rw [evalLinear_neg, e5776]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e5954 : evalLinear l5954 x = signedMass w 4414 := eval_mask w 4414 l5954 (by decide +kernel)
    have v5955 : Valid t5955 x := by
      refine push_valid 38 t5954 ⟨l5954, false⟩ x v5954 ?_
      change 0 ≤ evalLinear l5954 x
      rw [e5954]
      exact hpos 4414 (by decide)
    have e5955 : evalLinear l5955 x = signedMass w 3675 := eval_mask w 3675 l5955 (by decide +kernel)
    have v5956 : Valid t5956 x := by
      refine push_valid 38 t5955 ⟨l5955, false⟩ x v5955 ?_
      change 0 ≤ evalLinear l5955 x
      rw [e5955]
      exact hpos 3675 (by decide)
    exact solve5956 x (fun j => hw.nonneg _) (weights_mass w hw) v5956
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
