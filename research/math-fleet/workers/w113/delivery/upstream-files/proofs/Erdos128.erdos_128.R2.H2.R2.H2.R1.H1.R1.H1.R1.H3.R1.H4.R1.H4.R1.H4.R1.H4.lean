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
def t6116 := AffineClosure.negative t5954 l5954
def l6116 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t6170 := AffineClosure.negative t6116 l6116
def l6170 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,1]
def t6171 := AffineClosure.positive t6170 l6170
def l6171 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t6172 := AffineClosure.positive t6171 l6171
def l6172 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6173 := AffineClosure.positive t6172 l6172
def l6173 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t6174 := AffineClosure.positive t6173 l6173
def l6174 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t6175 := AffineClosure.positive t6174 l6174
def l6175 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t6176 := AffineClosure.positive t6175 l6175
def l6176 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t6177 := AffineClosure.positive t6176 l6176
def l6177 : Linear 13 := ![1,1,-1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t6178 := AffineClosure.positive t6177 l6177
def t6179 := AffineClosure.negative t6177 l6177
def l6179 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,-1,1,-1]
def t6180 := AffineClosure.positive t6179 l6179
def l6180 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6181 := AffineClosure.positive t6180 l6180
def t6182 := AffineClosure.negative t6180 l6180
def l6182 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t6183 := AffineClosure.positive t6182 l6182
def t6184 := AffineClosure.negative t6182 l6182
def t6185 := AffineClosure.negative t6179 l6179
def t6186 := AffineClosure.negative t6176 l6176
def l6186 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6187 := AffineClosure.positive t6186 l6186
def t6188 := AffineClosure.negative t6186 l6186
def t6189 := AffineClosure.negative t6175 l6175
def l6189 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t6190 := AffineClosure.positive t6189 l6189
def l6190 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t6191 := AffineClosure.positive t6190 l6190
def l6191 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6192 := AffineClosure.positive t6191 l6191
def t6193 := AffineClosure.negative t6191 l6191
def t6194 := AffineClosure.negative t6190 l6190
def t6195 := AffineClosure.negative t6189 l6189
def l6195 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t6196 := AffineClosure.positive t6195 l6195
def l6196 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t6197 := AffineClosure.positive t6196 l6196
def t6198 := AffineClosure.negative t6196 l6196
def l6198 : Linear 13 := ![1,1,1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t6199 := AffineClosure.positive t6198 l6198
def l6199 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6200 := AffineClosure.positive t6199 l6199
def t6201 := AffineClosure.negative t6199 l6199
def l6201 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t6202 := AffineClosure.positive t6201 l6201
def t6203 := AffineClosure.negative t6201 l6201
def t6204 := AffineClosure.negative t6198 l6198
def t6205 := AffineClosure.negative t6195 l6195
def l6205 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1,-1]
def t6206 := AffineClosure.positive t6205 l6205
def t6207 := AffineClosure.negative t6205 l6205
def l6207 : Linear 13 := ![-1,1,1,1,-1,1,1,-1,1,-1,-1,1,-1]
def t6208 := AffineClosure.positive t6207 l6207
def t6209 := AffineClosure.negative t6207 l6207
def l6209 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6210 := AffineClosure.positive t6209 l6209
def t6211 := AffineClosure.negative t6209 l6209
def l6211 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6212 := AffineClosure.positive t6211 l6211
def t6213 := AffineClosure.negative t6211 l6211
def t6214 := AffineClosure.negative t6174 l6174
def l6214 : Linear 13 := ![-1,1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t6215 := AffineClosure.positive t6214 l6214
def l6215 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6216 := AffineClosure.positive t6215 l6215
def t6217 := AffineClosure.negative t6215 l6215
def t6218 := AffineClosure.negative t6214 l6214
def l6218 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6219 := AffineClosure.positive t6218 l6218
def l6219 : Linear 13 := ![-1,1,-1,-1,1,1,-1,1,-1,1,-1,1,1]
def t6220 := AffineClosure.positive t6219 l6219
def l6220 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6221 := AffineClosure.positive t6220 l6220
def l6221 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t6222 := AffineClosure.positive t6221 l6221
def l6222 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t6223 := AffineClosure.positive t6222 l6222
def t6224 := AffineClosure.negative t6222 l6222
def t6225 := AffineClosure.negative t6221 l6221
def t6226 := AffineClosure.negative t6220 l6220
def t6227 := AffineClosure.negative t6219 l6219
def l6227 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t6228 := AffineClosure.positive t6227 l6227
def t6229 := AffineClosure.negative t6227 l6227
def l6229 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t6230 := AffineClosure.positive t6229 l6229
def t6231 := AffineClosure.negative t6229 l6229
def t6232 := AffineClosure.negative t6218 l6218
def t6233 := AffineClosure.negative t6173 l6173
def l6233 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6234 := AffineClosure.positive t6233 l6233
def l6234 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t6235 := AffineClosure.positive t6234 l6234
def t6236 := AffineClosure.negative t6234 l6234
def l6236 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6237 := AffineClosure.positive t6236 l6236
def l6237 : Linear 13 := ![1,1,1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t6238 := AffineClosure.positive t6237 l6237
def l6238 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t6239 := AffineClosure.positive t6238 l6238
def t6240 := AffineClosure.negative t6238 l6238
def l6240 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6241 := AffineClosure.positive t6240 l6240
def t6242 := AffineClosure.negative t6240 l6240
def t6243 := AffineClosure.negative t6237 l6237
def t6244 := AffineClosure.negative t6236 l6236
def l6244 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t6245 := AffineClosure.positive t6244 l6244
def t6246 := AffineClosure.negative t6244 l6244
def t6247 := AffineClosure.negative t6233 l6233
def l6247 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t6248 := AffineClosure.positive t6247 l6247
def l6248 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t6249 := AffineClosure.positive t6248 l6248
def t6250 := AffineClosure.negative t6248 l6248
def t6251 := AffineClosure.negative t6247 l6247
def t6252 := AffineClosure.negative t6172 l6172
def t6253 := AffineClosure.negative t6171 l6171
def l6253 : Linear 13 := ![-1,1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6254 := AffineClosure.positive t6253 l6253
def l6254 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t6255 := AffineClosure.positive t6254 l6254
def l6255 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t6256 := AffineClosure.positive t6255 l6255
def l6256 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t6257 := AffineClosure.positive t6256 l6256
def t6258 := AffineClosure.negative t6256 l6256
def t6259 := AffineClosure.negative t6255 l6255
def t6260 := AffineClosure.negative t6254 l6254
def l6260 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t6261 := AffineClosure.positive t6260 l6260
def t6262 := AffineClosure.negative t6260 l6260
def t6263 := AffineClosure.negative t6253 l6253
def t6264 := AffineClosure.negative t6170 l6170
def l6264 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6265 := AffineClosure.positive t6264 l6264
def t6266 := AffineClosure.negative t6264 l6264
end W113Vega13.C08

namespace W113Vega13.C08.N6178
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6178.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,4298,0x1101021010001,[.raw 2 0x177ddfd 8 0x133020b04012702]⟩,⟨2,0x487ec,0x1000120111100,[.raw 2 0x1fdf55f 23 0x1933192e012b02210a2002190c180c1028013713012f02]⟩,⟨2,0x3fbd0,0x1001010101002,[.raw 2 0x1f7777f 29 0x139012e012d0223081935012b012a322414210a200a1d0a0e32014b13]⟩,⟨2,0x215d4,0x1021010001011,[.raw 2 0x1f77f75 19 0x139020535052e0a240a230420041d020e0a0f]⟩,⟨2,6023,0x111021000011,[.raw 2 0x357dff5 23 0x12f021933192e012b02210a2002190c180c1028013713]⟩,⟨2,32293,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,59196,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x133020127020b04]⟩,⟨2,13614,0x111201010001,[.raw 2 0x357ddfd 33 0x293327d3002932e7d2d0b2b0626322001dc1d3c1c3c1b321406b917012e020104]⟩,⟨2,54771,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3401962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,41545,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,69020,0x1010210101100,[.raw 2 0x1df775f 12 0x132012e012706012d020104]⟩,⟨2,23055,0x1010010101112,[.raw 2 0x1df7757 35 0x53901a03101a52e072b02b62342210820021f08194a1602124810040e02d91b012d02]⟩,⟨2,1513,0x1010210101110,[.raw 2 0x1df7757 23 0x1931192e012b02210a2002190c140c1028013713012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6178.length) := [(4070,0,0),(8615,0,1),(8645,0,2),(8393,0,3),(7659,0,4),(8380,0,5),(8336,0,6),(8879,0,7),(8432,0,8),(8229,0,9),(8642,0,10),(8932,0,11),(8368,0,12),(4158,1,1),(8369,1,2),(8380,1,3),(8632,1,4),(8383,1,5),(8385,1,6),(8333,1,7),(8385,1,8),(8393,1,9),(8338,1,10),(8359,1,11),(8348,1,12),(0x197bf,1,18),(0xf452f,1,19),(0x9ad57,1,20),(0x48ebe,1,29),(22503,1,41),(0x1bd308,1,50),(0xa7ba5,1,53),(0xd41e6,1,57),(4231,2,2),(8310,2,3),(8462,2,4),(8322,2,5),(8297,2,6),(8552,2,7),(8296,2,8),(8142,2,9),(8383,2,10),(8613,2,11),(8303,2,12),(0x9219d,2,49),(0x80bfc,2,51),(4279,3,3),(8834,3,4),(8521,3,5),(8413,3,6),(7922,3,7),(8463,3,8),(8828,3,9),(8209,3,10),(8249,3,11),(8767,3,12),(0x66fe6,3,29),(90573,3,56),(4078,4,4),(8746,4,5),(8541,4,6),(7958,4,7),(8764,4,8),(9286,4,9),(8359,4,10),(8315,4,11),(9097,4,12),(4245,5,5),(8499,5,6),(8096,5,7),(8459,5,8),(8689,5,9),(8293,5,10),(8159,5,11),(8590,5,12),(4397,6,6),(8561,6,7),(8505,6,8),(8277,6,9),(8674,6,10),(7658,6,11),(8018,6,12),(4791,7,7),(8082,7,8),(7090,7,9),(8935,7,10),(8517,7,11),(7243,7,12),(4236,8,8),(8687,8,9),(8307,8,10),(8169,8,11),(8566,8,12),(4883,9,9),(7819,9,10),(8145,9,11),(9535,9,12),(4372,10,10),(8042,10,11),(7688,10,12),(4853,11,11),(8726,11,12),(4803,12,12),(0x2b7d9,12,43),(0x43005,12,52),(0x95fd4,13,46),(0x28693,14,14),(0xfb086,14,35),(0x2bebe,14,45),(64924,14,48),(76312,14,57),(0x22f37,15,46),(95312,17,46),(0x6b274,17,51),(43957,17,53),(0x50248,17,56),(0x41b2b,18,35),(0x66a54,18,46),(0x46067,19,53),(0x37ea9,22,35),(62557,24,46),(0x425e8,25,35),(10789,25,43),(0x37f96,25,52),(42920,25,54),(0x272c0,25,55),(0x7549e,26,46),(0xc7e5a,28,46),(26800,29,43),(0x14d3c6,29,45),(0xf32af,29,52),(25375,32,43),(50251,32,51),(0x4c646,32,56),(6252,35,42),(0x34fadb,35,44),(0xbbdb8,35,45),(0x2c7639,35,47),(0x113604,35,51),(0x1707e9,35,56),(0x22723b,35,57),(8250,36,43),(0x10226f,36,55),(52608,39,45),(10069,40,46),(824,43,43),(5825,43,46),(7198,43,51),(31170,43,53),(48475,43,56),(0x273a6,44,44),(27529,44,56),(0xe513c,45,49),(0x25db33,46,52),(0x48461,46,54),(0x2b9ed,46,56),(0x6353b,47,57),(66917,49,53),(0x6d358,49,57),(0x1797e1,50,54),(0xab95c,51,57),(64018,53,53),(0x492b8,53,57),(0x123d6d,56,57),(0x3a784,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(76973,![3,0,3,-4,-3,1,-2,-1,1,3,-1,-2,-2]),(60574,![1,0,1,0,-1,-1,-2,0,-1,0,-1,4,1]),(202,![10,0,7,-3,-7,-6,-22,1,-6,-4,-11,40,13]),(264,![10,0,5,-14,-20,-9,5,38,-9,-40,18,3,-36])]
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
theorem conclusion : AffineWireTree.Solves t6178 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6178

namespace W113Vega13.C08.N6181
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6181.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2aa1d,0x100102111100,[.raw 2 0x37df55f 8 0x139020304013102]⟩,⟨2,93476,0x1011010200011,[.raw 2 0x1d77ff5 10 0x1310222040139020304]⟩,⟨2,32882,0x1011010201011,[.raw 2 0x1d77f75 10 0x1310222020306013902]⟩,⟨2,84657,0x1000120111100,[.raw 2 0x1fdf55f 27 0x143b1435462e012b282412210a200a1914180a100a0d7317012f02]⟩,⟨2,53360,0x1121001010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x21ce5,0x101201010001,[.raw 2 0x377ddfd 23 0x12d021931192e012b02210a2002190c140c1028013713]⟩,⟨2,0x2dfc4,0x1010010101112,[.raw 2 0x1df7757 29 0x53246314b2e032b018c231e210220021f041922162010019b17012d02]⟩,⟨2,1507,0x1101021010001,[.raw 2 0x177ddfd 8 0x133020b04012702]⟩,⟨2,0x2a3b2,0x1001010120100,[.raw 2 0x1f777df 8 0x135020136022404]⟩,⟨2,12965,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x133020127020b04]⟩,⟨2,46727,0x1001010121000,[.raw 2 0x1f7777f 21 0x13b02193919351931012b012a1e210a1d0a104b11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6181.length) := [(8152,0,0),(16257,0,1),(16378,0,2),(17038,0,3),(16415,0,4),(16122,0,5),(16186,0,6),(16071,0,7),(16179,0,8),(16034,0,9),(16679,0,10),(16341,0,11),(16296,0,12),(8150,1,1),(16289,1,2),(16286,1,3),(16256,1,4),(16287,1,5),(16308,1,6),(16317,1,7),(16286,1,8),(16311,1,9),(16299,1,10),(16299,1,11),(0x5daa23,1,12),(77617,1,14),(0x2f943,1,17),(0xc488a,1,19),(0x4b4d7,1,20),(0x6f782,1,34),(0x25c6b8,1,50),(0x1e9ca5,1,53),(8305,2,2),(16046,2,3),(16137,2,4),(16314,2,5),(16138,2,6),(16325,2,7),(16337,2,8),(16872,2,9),(16299,2,10),(15809,2,11),(15772,2,12),(0x46f6da,2,35),(7830,3,3),(15649,3,4),(15990,3,5),(15984,3,6),(17025,3,7),(16007,3,8),(16422,3,9),(16253,3,10),(16049,3,11),(16565,3,12),(0x330006,3,35),(60528,3,43),(0xc04ab,3,50),(8067,4,4),(16334,4,5),(16275,4,6),(16572,4,7),(16349,4,8),(16329,4,9),(15936,4,10),(16278,4,11),(16330,4,12),(8213,5,5),(16372,5,6),(16240,5,7),(16425,5,8),(16450,5,9),(16095,5,10),(16255,5,11),(16145,5,12),(8185,6,6),(16391,6,7),(16353,6,8),(16154,6,9),(16071,6,10),(16449,6,11),(16464,6,12),(7939,7,7),(16287,7,8),(16039,7,9),(16604,7,10),(16486,7,11),(16305,7,12),(8192,8,8),(16433,8,9),(16088,8,10),(16240,8,11),(16154,8,12),(8440,9,9),(16437,9,10),(15767,9,11),(15534,9,12),(49652,9,59),(8238,10,10),(16044,10,11),(16375,10,12),(8399,11,11),(16941,11,12),(0x2c1a5,11,46),(8495,12,12),(41429,12,14),(0x1f071,12,43),(0x19bd5,12,50),(99974,13,59),(0x31a31,14,14),(66782,14,35),(0x5e06f,14,46),(0x43ca0,15,46),(93139,15,59),(0x93777,16,46),(0xae30d,16,54),(45184,16,55),(0x29f15,16,58),(0x3c613,17,45),(0xc7ae2,17,46),(33865,17,56),(0xa29a0,17,58),(0x2fe2d,17,59),(0x48fd9,19,59),(23193,20,35),(0x1b537,20,59),(85470,21,35),(0x276a1,21,46),(0x6c25b,22,35),(6732,22,43),(0x30fb7,22,46),(64943,22,47),(76596,22,59),(0x4396f,23,59),(0x7d4a8,26,46),(0x2587a,27,59),(0x27131,29,49),(15112,29,54),(0x39100,30,35),(0x8531e,30,46),(19685,31,35),(0x5eb75,32,35),(0x420d3,32,46),(40259,34,43),(0x24c328,34,58),(4284,35,38),(0x44ddb,35,48),(0x1a2dc1,35,52),(18208,37,59),(0x43a05,39,39),(41882,43,45),(13389,43,48),(10300,43,49),(2034,43,55),(0x8fd30,44,55),(0x557ff,45,45),(0x1d1900,45,49),(0x47494,45,50),(0x101d06,46,53),(0x8d09f,47,53),(78004,49,49),(0x1a4af,50,51),(0x3b3d6,50,54),(0x5344d,50,58),(0xd8b26,50,59),(0x651c8,53,59),(0x2718e,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(283,![4,0,-29,4,2,-6,9,6,-6,-38,-4,34,40]),(8381,![4,0,0,1,-1,1,2,-4,1,2,-3,-2,3]),(1480,![19,0,-9,-40,-23,-4,-6,28,-4,10,-13,-8,8]),(392,![40,0,3,40,-20,-26,-25,14,-26,-4,39,-18,7])]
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
theorem conclusion : AffineWireTree.Solves t6181 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6181

namespace W113Vega13.C08.N6183
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6183.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,15377,0x111021010011,[.raw 2 0x357ddf5 27 0x7d367d3502ac2f0c2b0226781e461d141a3218780d04d815012e02]⟩,⟨2,99389,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x25a0b,0x100102111100,[.raw 2 0x37df55f 10 0x1390136012e06013102]⟩,⟨2,26740,0x1011012000011,[.raw 2 0x1d77ff5 10 0x1310201390136012e06]⟩,⟨2,0x24af2,0x1011010001211,[.raw 2 0x1d77f75 6 0x13c02013902]⟩,⟨2,53138,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,394,0x101201010001,[.raw 2 0x377ddfd 23 0x12d021931192e012b02210a2002190c140c1028013713]⟩,⟨2,78737,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,53981,0x1010210101100,[.raw 2 0x1df775f 10 0x12e020a04012d020104]⟩,⟨2,23277,0x1010210101110,[.raw 2 0x1df7757 23 0x1931192e012b02210a2002190c140c1028013713012d02]⟩,⟨2,18605,0x110101021001,[.raw 2 0x35ddf7d 10 0x1370224040135020104]⟩,⟨2,97921,0x1000120111100,[.raw 2 0x1fdf55f 23 0x322e012b02210a2002190c1802100a0d28013713012f02]⟩,⟨2,0x287c4,0x1001010120100,[.raw 2 0x1f777df 8 0x135020136022404]⟩,⟨2,62232,0x1001010111002,[.raw 2 0x1f7757f 19 0xf380a310a2e0a2c012b021706161e0f013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6183.length) := [(4551,0,0),(7860,0,1),(7867,0,2),(7920,0,3),(8344,0,4),(7677,0,5),(8050,0,6),(7245,0,7),(7714,0,8),(8858,0,9),(6476,0,10),(7141,0,11),(9024,0,12),(3925,1,1),(7902,1,2),(7929,1,3),(7889,1,4),(7867,1,5),(7879,1,6),(7860,1,7),(7916,1,8),(7889,1,9),(7866,1,10),(7910,1,11),(7941,1,12),(0x2e4c9,1,14),(14391,1,16),(0x3c3af,1,20),(0xfbf7f,1,29),(0x5ee4e1,1,34),(0x89375,1,48),(0x116fd2,1,50),(0x5259fb,1,53),(0x228c81,1,59),(4513,2,2),(6887,2,3),(6793,2,4),(7232,2,5),(7639,2,6),(8704,2,7),(7201,2,8),(8725,2,9),(8373,2,10),(7740,2,11),(8229,2,12),(0x152e66,2,46),(4508,3,3),(9086,3,4),(8325,3,5),(8014,3,6),(7137,3,7),(8293,3,8),(7842,3,9),(7205,3,10),(7310,3,11),(8078,3,12),(0xb239b,3,16),(0x1bb8dd,3,29),(4688,4,4),(8091,4,5),(7934,4,6),(7071,4,7),(8086,4,8),(7918,4,9),(7116,4,10),(7033,4,11),(8112,4,12),(4216,5,5),(8243,5,6),(7412,5,7),(8423,5,8),(7463,5,9),(7751,5,10),(7902,5,11),(7617,5,12),(4179,6,6),(7197,6,7),(8244,6,8),(7712,6,9),(7556,6,10),(7863,6,11),(8016,6,12),(4546,7,7),(7415,7,8),(7435,7,9),(9063,7,10),(8850,7,11),(7211,7,12),(4209,8,8),(7454,8,9),(7752,8,10),(7903,8,11),(7586,8,12),(4212,9,9),(7094,9,10),(7771,9,11),(9136,9,12),(4770,10,10),(8845,10,11),(6512,10,12),(3998,11,11),(6953,11,12),(4790,12,12),(83710,15,35),(0x8d286,15,46),(209,16,43),(0x3386d,16,54),(16404,17,43),(20984,17,46),(0x3c8ce,17,56),(11762,20,43),(0x6f45b,20,45),(75952,20,46),(0xc8d87,24,35),(0x75448,24,46),(0x8cee3,26,35),(0x39c0e,26,46),(0x34ef4,27,46),(60674,28,35),(7766,29,43),(35996,29,44),(0x3ca39,29,45),(0x2632e,29,58),(0x38b8f,30,35),(0xa75c9,31,35),(47726,32,44),(0x37217,32,45),(0x8f219,32,46),(43758,32,55),(11667,32,59),(0x83995,33,46),(96651,34,43),(0xe13de,34,51),(65927,35,38),(4442,35,41),(27508,35,43),(23144,35,47),(0x10de4f,35,56),(0xcceae,35,57),(25031,43,48),(47285,43,50),(29513,43,55),(7962,43,59),(0x3a92e,44,44),(97185,45,49),(0xcff62,45,50),(0xc6c98,45,53),(0x31611,45,56),(0x16db01,46,53),(0x102f55,46,56),(0x7be8c,47,53),(0xcabe4,48,60),(0x4244a,49,49),(0xa9e2e,49,56),(0x5f28f,49,60),(0x19d39,50,51),(0x80eba,55,56),(0x65c1e,55,57),(52541,56,59),(0x8e446,56,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(212,![22,0,-1,9,14,7,22,-39,7,25,-40,-24,37]),(61380,![0,0,3,3,1,1,0,-4,1,-1,1,1,-3]),(1555,![40,0,5,-22,-26,-11,-3,12,-11,35,-29,-13,29]),(41192,![1,0,3,2,0,-1,3,-3,-1,-3,-1,4,4]),(2355,![15,0,-25,32,40,2,-8,-14,2,3,-24,-18,12]),(921,![5,0,-24,-9,-9,3,12,12,3,37,-15,-40,4]),(351,![7,1,40,-12,-2,-28,-19,14,-28,23,5,-4,23]),(383,![25,1,-21,2,-36,-9,-20,34,-9,-23,40,-11,-21])]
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
theorem conclusion : AffineWireTree.Solves t6183 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6183

namespace W113Vega13.C08.N6184
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6184.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x24d698ab9de29663d8c610,0x100102111100,[.raw 2 0x37df55f 10 0x1390136012e06013102]⟩,⟨2,0x9748f847876984c53a2860,0x110201010011,[.raw 2 0x35fddf5 24 0x1963c019631062b012946213c1d3c1002c50f012e020904]⟩,⟨2,0xe18d6dbbc1a141266ccd8,0x111021010001,[.raw 2 0x357ddfd 13 0x192f012b01261907012e020104]⟩,⟨2,0x4ca40174a815ad5ac92710,0x101201010001,[.raw 2 0x377ddfd 23 0x12d021931192e012b02210a2002190c140c1028013713]⟩,⟨2,0x2c748b99ecad1979b054f8,0x101201010011,[.raw 2 0x377ddf5 10 0x12d020104012e020a04]⟩,⟨2,0x2349c0d77189347a5021d0,0x1011012000011,[.raw 2 0x1d77ff5 10 0x1310201390136012e06]⟩,⟨2,0x29a6dfa669070f434e7d48,0x1011012000111,[.raw 2 0x1d77fd5 12 0x131020204013c0136012e06]⟩,⟨2,0x12d47db49be621f465ca78,0x100120111100,[.raw 2 0x37df55f 10 0x13a0138012706013102]⟩,⟨2,0x5a19f23741fe64de1b2b20,0x1000120111100,[.raw 2 0x1fdf55f 23 0x322e012b02210a2002190c1802100a0d28013713012f02]⟩,⟨2,0x102d72035c25bea7ea9170,0x1011012000101,[.raw 2 0x1d77fdd 20 0x13b013701350131012e0a013c0136012e020108]⟩,⟨2,0x371811649a7e557791e268,0x1001010120110,[.raw 2 0x1f777d7 10 0x1350201040137022404]⟩,⟨2,0x1d34eb1677844c0ad2cf30,0x1001010121100,[.raw 2 0x1f7775f 22 0x1340201963c019631062b012946213c1d3c1002c50f]⟩,⟨2,0x1399110a24954ce05d59b8,0x110101020011,[.raw 2 0x35ddff5 22 0x1963c019631062b012946213c1d3c1002c50f013402]⟩,⟨2,0x3cd061ec10df04d46417d8,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x1cd882af7efb5e0e143878,0x1011021000011,[.raw 2 0x1d7dff5 10 0x13102013a0138012706]⟩,⟨2,0x142ec236ef28d5b39a83c8,0x1011010200111,[.raw 2 0x1d77fd5 23 0x1935012b012a0a1d14160a150a104b0f013c0136012e06]⟩,⟨2,0x22ff26f124e16b63d8d740,0x110101001201,[.raw 2 0x35ddf7d 12 0x13b0137012e060135020104]⟩,⟨2,0x1f91c63c19f0b21998f290,0x100102111000,[.raw 2 0x37df57f 12 0x13c0136012e060131020204]⟩,⟨2,0x60b3f2d496242fa293bc38,0x100101210000,[.raw 2 0x37dddff 20 0x13c02022901260a210a1f0a1a4c160a1101a50f]⟩,⟨2,0x683530863aee634d39908,0x1001021010001,[.raw 2 0x1f7ddfd 10 0x13302013b0138012706]⟩,⟨2,0xb5129cd5de4742e239140,0x1001020110100,[.raw 2 0x1f7f5df 34 0x1350202933c04bf3602933102932f06d22e0b2b012801821f781d0a19781004d817]⟩,⟨2,0x2b5547e7768bb48db395e0,0x1001010111002,[.raw 2 0x1f7757f 19 0xf380a310a2e0a2c012b021706161e0f013b02]⟩,⟨2,0x8ccd78ddcf36cd2d2f628,0x1011210001111,[.raw 2 0x1d77f55 25 0x41367d2e032b041f1a1d0218201402121c0e0a0c4b15013c02]⟩,⟨2,0x127cd9eff0359e659283d0,0x100201110000,[.raw 2 0x37fd5ff 25 0x13c0241367d2e032b041f1a1d0218201402121c0e0a0c4b15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6184.length) := [(0x2ee8677226a40e2aba9cf0,12,19),(0x62fe444d94721bb65a91c0,13,14),(0x73b58b48a6e090449ab2e0,14,14),(0x323124c2febf889a2cb60,14,16),(0x6436cf6dac4b7e36ad80e,14,43),(0x57fe28f3149bb17d2afc0,15,35),(0x3d5cf98772ada106082ce,15,43),(0x49f4bb22dbd2c58bfef300,15,46),(0x6c60a6d8fd20cc6e9b37f0,16,16),(0x52f593ed4b9bdb0f04d080,16,33),(0xa2f78edbe521f985b4920,16,35),(0xce5c5177ffe5842a04dc0,16,43),(0x48b6bd96b5e4301d48fe50,17,17),(0x6a684d42e66e4afc2e780,17,18),(0xb0ff772fce68d0d19bba0,17,19),(0xc7931ce2c92b46c64bfd0,17,29),(0x5777d33dfbcddc404d758,17,43),(0x46f17e0fe3e5f613acc968,17,56),(0x1302bee5d49e680a1b6f6e,18,43),(0x3684cd86268f0e73266c18,18,50),(0x4083f09b404216872096d8,18,54),(0x46f17e0fe3e5f613acc968,19,51),(0x1c8212d20c931040d22a8,19,60),(0x6d064213fc7ccd84af70,20,21),(0x1897e450bf754c77554f50,20,24),(0x8e94bab5308d9d68f0d50,20,25),(0x5009afce01abdea717218,20,48),(0x12caa31a88656e5862bac0,20,51),(0x27024c86f8989538ede120,20,53),(0x353599de7707656d8d070,21,43),(0x17ab8be33bc5d50ba007e18,22,39),(0x83cf1c149cb948522b166,22,43),(0x12265068f87f362dfcaf068,22,51),(0x109aeacd4bb618443be310,22,53),(0xe0ced0559b2f5e65f2a80,23,53),(0x6745fe3f41b41907ec300,24,25),(0x7a58545f67265a2dd54e40,24,53),(0x1b80d9ce453a122c0ba36,25,43),(0xf5ed40c59c4d0f06e8fda8,26,56),(0x854fdeeb74454d3a79b400,26,60),(0x44ddceb345bf54907e5cf0,27,53),(0x12b78b9829b44b64ba49788,28,60),(0x1c2d37438ad9176841eae0,29,32),(0xf19a704b02e677f67ccd70,29,44),(0xecea22cb342cd81be17930,29,51),(0x12f9f4bc9042a58f5f9fe0,29,55),(0xf587eaf5ebe1e8e7717f30,31,35),(0x4836e1b334e0e484ac7ed8,31,50),(0xf662c57c9dc324dfb9978,32,39),(0x562bb4ba41e314f0a3ab6,32,43),(0x12bd91f5301228d00a13c8,32,48),(0x20a8d4b3f68c04a2fb0d30,33,33),(0xbae1e1d9b1fa9159d947d0,33,59),(0x51e918aeab6281ab2d24f8,33,60),(0x3583416bdefa5a450558a,35,43),(0x8963cf9bfc34b5a866f0fc,38,46),(0x12faaaae24620957a45b1c,38,55),(0x2022265e2813b0da618888,38,60),(0xb49ccf7e06ed0e41dde3c4,39,48),(0x182191ed4921eb2f9623bc,40,54),(0x1cebe2056731dd3f622500,40,55),(0xbe057e8cdf564f136077c,41,46),(0xed8677889a8e67e67238,41,60),(0xf29f663c32e3e982ba7e0,42,49),(0xb325c0e5369ddbed6dde0,42,60),(0x14bc1b722829abf8feefc,43,43),(0x152c69fabefffcca41b25d,43,46),(0xe3a51521333b03dbef5c1,43,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t6184 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6184

namespace W113Vega13.C08.N6185
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6185
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6185.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x498dacadfb8ef8197ee,0x1001010120100,[.raw 2 0x1f777df 8 0x135020136022404]⟩,⟨2,0x2e17fdc93daebfa308,0x1001010120110,[.raw 2 0x1f777d7 10 0x1350201040137022404]⟩,⟨2,0x1f13232fa20c116cd9c,0x1011012000011,[.raw 2 0x1d77ff5 10 0x1310201390136012e06]⟩,⟨2,0x1e83598fbeaf2fc7858,0x1011010200011,[.raw 2 0x1d77ff5 15 0x193a012b012a190701390136012e06]⟩,⟨2,0x20bb1fb4b56777efa80,0x1011010201001,[.raw 2 0x1d77f7d 17 0x193a1937192e012b012a190b0139020104]⟩,⟨2,0x78eb9397cb6df8dd92,0x1011012001001,[.raw 2 0x1d77f7d 12 0x1370131012e060139020104]⟩,⟨2,0x3c469dba4a68e585e3a,0x100102111100,[.raw 2 0x37df55f 10 0x1390136012e06013102]⟩,⟨2,0x6de1163115b88b4ba56,0x1000120111100,[.raw 2 0x1fdf55f 23 0x1933192e012b02210a2002190c180c1028013713012f02]⟩,⟨2,0x6270e173b0f0f62164,0x101201010011,[.raw 2 0x377ddf5 29 0x12d0201040a3a05320a310530282e012b0a20041d06140410040e2317]⟩,⟨2,0x19a7009bee63598dc72,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x18b37a951961fd4a6a6,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x59b11536249ba2218,0x101101210000,[.raw 2 0x375ddff 33 0x13a0139012d06053246314b2e032b018c231e210220021f041922162010019b17]⟩,⟨2,0x3bd4b06df5163a64e00,0x1010010201111,[.raw 2 0x1df7f55 33 0x53246314b2e032b018c231e210220021f041922162010019b17013a0139012d06]⟩,⟨2,0x1772c3f557080d03fac,0x102101010001,[.raw 2 0x37dddfd 8 0x12d02013a020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6185.length) := [(0x20fb9cb8fa134b6a09f8,1,17),(0x7b83234439caeec935c,1,19),(0x300ccad3ffdc7cff986,1,38),(0x5f5c76f20d83642020,1,42),(0xc093e325bf0a36f895a,1,50),(0x2eb903ddc5e2475f240,11,14),(0x30f86d3c9479413d668,12,19),(0x11b08bcb5e470278b6,13,43),(0x11be7a0d23d479ef536c,13,46),(0x1357164d5a3872496470,13,58),(0x9410e8c7d9aa34645c4,14,14),(0x9c1dd39046cde003bc,14,19),(0xee7d3fa732050d00a7c,14,35),(0x683eab21beac3fefec,14,43),(0xdbf1d32ac1746c09ec0,14,46),(0x8eb3897d7236799d86,15,43),(0x5311277569bca10fb2c,15,46),(0x344868c5afb63b7e24c,16,33),(0xebf76320589611da04,16,43),(0x5311277569bca10fb2c,16,54),(0xae6fcc4d911e1bb448,17,25),(0x1462b02d6ef4d34462a,17,44),(0x15b95c6d01248f71795e,17,45),(0x198aa207504f0e0b9528,17,46),(0x8e748e2c3eadbe29c8,17,51),(0x7bc3a80eb59fd6092b4,17,56),(0xf4ace7163098ef4756,18,43),(0x175c81eee2f123af920,19,51),(0x97c524e1638afef1d0,20,43),(0x32561bc5a55693623d8,20,58),(0x119a22f21cf6e5e85a8,21,45),(0x6eecce0c8efe2cc5928,22,35),(0x1a55cf5c6cb17246fa60,22,46),(0x3e4171285ce4f2ea8a6,22,47),(0x2421e43830db1b382a,22,48),(0x107e21fc262ee889c,23,43),(0x1eb33be154459b48a3e,23,58),(0x4033ca2ec91be5666e8,24,35),(0x831c98064820867dbc,24,43),(0x3b42aca36d9c6da97fa,24,57),(0x175c81eee2f123af920,25,53),(0x3cde87c2b9bd94a15b0,26,35),(0x315311c64a34a6da7ba,26,46),(0xe072f39b461ce5703de,26,58),(0x3bb31c1cdb2f2f3a708,27,35),(0x62edb9018ca15cbebdc,29,46),(0x5589fa0e9f01efb26ba,29,49),(0x2d2b0bdf9845a508f04,29,51),(0x51c3c6c41a4bfce67f0,31,34),(0x7e21210c61a36bf334e,31,58),(0x37dabd3bf1597dcc744,32,32),(0x1c4e0bfab79ee58b586,32,44),(0x408f06a910bd683a4d4,32,46),(0x9ed1dce044cc0e8d66a,32,55),(0x23e3249f69b034104a,33,43),(0x1a27ae2bb0fa7c9ea00,33,46),(0x3c5da675f3fb6abef4a,33,58),(0xafbc275237deee0975,38,45),(0x3bcc574b42a6d21916b,38,46),(0x1abd163170facff5f73,38,58),(0xf9c45aae6c72f5f0211,39,39),(0x67f96377ab1a50b5,40,43),(0x1af58180e23a690cf,41,43),(0xa5029bbb8c664562c5,42,46),(0x17e746b9b23b2fabfa,43,43),(0x323ec8ea1c3613237e7,43,49),(0x5a898b704bee4b9bfbd,44,53),(0x5ca5dfb86b7721566f,45,45),(0x1f2af717d8438687aa0,45,51),(0x6c2053f8db114a92dcd,47,53),(0x13e7020aabb183611899,48,48),(0x82eaccf235a98e71a53,49,58),(0x79d048c1583ace20831,50,51),(0x31fd2f18bf907b599344,50,54),(0x3f6903ec20dff4e9961,50,56),(0x1c9bae943e88ee69d114,52,57),(0x8a457eee80720d564bd,57,57)]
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
theorem conclusion : AffineWireTree.Solves t6185 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6185

namespace W113Vega13.C08.N6187
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6187.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,36130,0x111021000011,[.raw 2 0x357dff5 23 0x12f021933192e012b02210a2002190c180c1028013713]⟩,⟨2,50198,0x1121001010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,8435,0x2111001010001,[.raw 2 0x357ddfd 8 0x13202012e020104]⟩,⟨2,68303,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x412c0,0x1000120111100,[.raw 2 0x1fdf55f 23 0x1933192e012b02210a2002190c180c1028013713012f02]⟩,⟨2,76066,0x110101011002,[.raw 2 0x35ddd7f 16 0x1370224040139012e012d022302010a]⟩,⟨2,75461,0x1001010100102,[.raw 2 0x1f777df 14 0x139012e012d0223080136022404]⟩,⟨2,94115,0x1001010100112,[.raw 2 0x1f777d7 16 0x139012e012d022302010a0137022404]⟩,⟨2,42216,0x1101021010001,[.raw 2 0x177ddfd 8 0x133020b04012702]⟩,⟨2,31496,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x19fff,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x2330d,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6187.length) := [(2281,0,0),(5733,0,1),(6044,0,2),(5420,0,3),(5337,0,4),(5949,0,5),(5841,0,6),(5635,0,7),(5868,0,8),(5858,0,9),(5584,0,10),(5525,0,11),(5953,0,12),(2782,1,1),(5566,1,2),(5571,1,3),(5741,1,4),(5569,1,5),(5580,1,6),(5534,1,7),(5601,1,8),(5569,1,9),(5572,1,10),(5578,1,11),(5545,1,12),(0x3ac45,1,15),(0x24d5a,1,16),(0xc3aff,1,21),(0x4542d,1,30),(0x28ac7,1,32),(0x375641,1,53),(0xcfa32,1,56),(2080,2,2),(7326,2,3),(6905,2,4),(5686,2,5),(5695,2,6),(5335,2,7),(5685,2,8),(5738,2,9),(4490,2,10),(6285,2,11),(6141,2,12),(1455,3,3),(5173,3,4),(5385,3,5),(5183,3,6),(5537,3,7),(5450,3,8),(5194,3,9),(6822,3,10),(4289,3,11),(4857,3,12),(61467,3,48),(879,4,4),(5218,4,5),(5680,4,6),(7184,4,7),(5153,4,8),(5759,4,9),(7445,4,10),(6066,4,11),(4574,4,12),(2722,5,5),(5538,5,6),(5660,5,7),(5526,5,8),(5711,5,9),(5861,5,10),(5366,5,11),(5218,5,12),(2679,6,6),(5514,6,7),(5599,6,8),(5717,6,9),(5859,6,10),(4902,6,11),(5088,6,12),(2532,7,7),(5669,7,8),(5013,7,9),(5021,7,10),(5780,7,11),(6260,7,12),(2770,8,8),(5782,8,9),(5794,8,10),(5431,8,11),(5305,8,12),(2701,9,9),(5552,9,10),(5241,9,11),(5739,9,12),(0x16c2de,9,35),(65849,9,51),(2152,10,10),(6329,10,11),(6545,10,12),(2294,11,11),(4848,11,12),(0x22adad,11,35),(0x5d5bc,11,56),(2231,12,12),(0x3310b,12,43),(0x1dda06,12,53),(86618,13,54),(37461,14,14),(0xd5eb3,14,35),(29678,14,49),(0x84edb,15,46),(0xa6da5,16,54),(0x2eefb,16,56),(77682,17,46),(0x3de5d,17,50),(61939,17,51),(0x2b9fc,19,35),(13306,20,43),(0x432af,20,46),(0x6fd61,21,46),(0x24235,22,35),(935,24,46),(0x430f5,25,35),(65867,26,35),(0x23486,26,46),(91091,27,46),(4322,29,43),(0x558c3,30,46),(0x19c6a,31,49),(18829,32,43),(16620,32,45),(0x7ee39,32,46),(29985,33,50),(8416,34,43),(0x43952,34,46),(0x83546,34,51),(0x3861e,34,56),(36455,35,42),(0x16bb81,35,47),(0x1e07f7,35,48),(0x205dbe,35,53),(0x5d0d1,35,57),(25235,36,54),(0x124fb9,36,55),(40617,41,46),(2255,43,43),(89361,43,44),(14674,43,53),(0x12ee0a,44,44),(0x28a63,44,45),(0xa7fed,45,49),(0x18e30,45,51),(59227,45,53),(0x150668,46,53),(12478,47,48),(0x81237,47,56),(99692,48,49),(0x1cda0,48,54),(0x84bc4,49,52),(0x93731,49,54),(0x131996,49,55),(0x4317e,49,56),(0x2f0b4,50,52),(0x555da,51,57),(99142,53,56),(0x3912b,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(907,![10,0,2,12,-11,-18,-15,32,-19,-39,22,40,-2]),(916,![16,0,-35,40,29,-1,-27,8,0,0,-3,-23,-20]),(333,![5,0,-4,-2,40,7,3,-29,6,-38,-12,13,34]),(224,![19,0,-13,36,-39,-10,4,22,-11,-10,9,40,-1]),(1216,![4,0,33,-40,-40,-10,-12,15,-8,-12,40,-18,-26])]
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
theorem conclusion : AffineWireTree.Solves t6187 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6187

namespace W113Vega13.C08.N6188
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6188
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6188.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x1c56e2600574813b7eb1de,0x100102111100,[.raw 2 0x37df55f 8 0x139020204013102]⟩,⟨2,0xb30f14f3d0601334dae6f,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x3cc16f78cdcea8b02a9762,0x110201010011,[.raw 2 0x35fddf5 26 0x19639019638062b01290a213c1d3c103c0d02c511012e020904]⟩,⟨2,0x3c39db750697d6490abb01,0x101201010001,[.raw 2 0x377ddfd 27 0x12d021439143814341931052e012b0221022002190c1414103717]⟩,⟨2,0x5277f0762cb414fee37a4,0x101201010011,[.raw 2 0x377ddf5 12 0x12d0201040132012e012706]⟩,⟨2,0x1a30566805ea303a7ec5d0,0x111021010001,[.raw 2 0x357ddfd 13 0x192f012b01261907012e020104]⟩,⟨2,0x8af65b58c7cf5fbea377e,0x111001210011,[.raw 2 0x357ddf5 19 0x1936012a012978230a20181d0a1a550f012e02]⟩,⟨2,0x93d194947ea1eb34a3de4,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x5da071462d8802b41f20d,0x1000102111100,[.raw 2 0x1fdf55f 12 0x13901380134020c08012f02]⟩,⟨2,0x44403a17e15e0210e07d1,0x102111100,[.raw 2 0x3fdf55f 12 0x13901380134060131020b04]⟩,⟨2,0x493912fdddf216f7e66560,0x1000120111100,[.raw 2 0x1fdf55f 27 0x1439143814341e2e012b0221022002190c180a100a0d3717012f02]⟩,⟨2,0x185f45ed1927521431019a,0x1011010200111,[.raw 2 0x1d77fd5 19 0x1935012b012a0a1d14160a150a104b0f013902]⟩,⟨2,0x8fe6f1cab23b26b6a2f78,0x1001010120110,[.raw 2 0x1f777d7 10 0x1350201040137022404]⟩,⟨2,0xac8e4ea0b4f5a1a66aa1e,0x110101020011,[.raw 2 0x35ddff5 24 0x19639019638062b01290a213c1d3c103c0d02c511013402]⟩,⟨2,0xba14935955f1a48067cdc,0x110120101110,[.raw 2 0x35df757 8 0x127020b04013302]⟩,⟨2,0xae705697df30f946b9c78,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0xfa27665a2947718f86930,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x6c01aa767596806830d76,0x101210100,[.raw 2 0x3fddddf 18 0x13901380135060136012f012e0222020c0a]⟩,⟨2,0x1fdbe43f7169e61d12c8e,0x110101001201,[.raw 2 0x35ddf7d 14 0x1380137012e020b080135020104]⟩,⟨2,0x17aae41e222681d8c6fa4,0x110101000112,[.raw 2 0x35ddfd7 14 0x138020b0401360133012e022208]⟩,⟨2,0xdeb7415012c5ccea46e8,0x110121000001,[.raw 2 0x35ddffd 10 0x1300224040134020104]⟩,⟨2,0x7967f89df7e99575c380c,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x133020127020b04]⟩,⟨2,0x12628750837c433fe4c838,0x100102111000,[.raw 2 0x37df57f 17 0x139021e3805341e3101260a1a0c0e3c0d]⟩,⟨2,0x148519532973f594eaa0f6,0x100101211000,[.raw 2 0x37ddd7f 19 0x139021935012b012a0a1d14160a150a104b0f]⟩,⟨2,0x1605443c4eb583bcc74784,0x100201111000,[.raw 2 0x37fd57f 34 0x13902323807cf2e2e2b012a0a1f03ae1d2818141703c2140a12281003cc0e08fe19]⟩,⟨2,0x1097488bc41b3f80e7c974,0x1010010101112,[.raw 2 0x1df7757 27 0x5392d312d2e022b502312210220021916161410020e5f17012d02]⟩,⟨2,0x1150677615cceb854122b4,0x1011210000111,[.raw 2 0x1d77fd5 34 0x323807cf2e2e2b012a0a1f03ae1d2818141703c2140a12281003cc0e08fe19013902]⟩,⟨2,0x6a0f6df24c7e4b2c7ac4e,0x1001010111002,[.raw 2 0x1f7757f 14 0x1360133012e0222080138020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6188.length) := [(0x444cf93ea875f74d63dedc,13,14),(0x28cade75374ca94260c4e,13,43),(0x334c6cff3bf890d405c078,13,50),(0xf507ca4e6900d3bbe4066,13,54),(0x44994d182a449d13244cdc,14,14),(0x1fe17536ca84473c905ec8,14,16),(0xc4a563e9f1d8040069970,14,33),(0x5549b6daccec27bd9fb64,14,43),(0x271bdcbca8d54f7841290,15,43),(0x7cd83b559a71a404f16072,15,46),(0x438e66cb80f891f8cf7968,15,57),(0x33efc6cdb86e374bcb84bc,16,16),(0x5ec24e41f34110dae7617c,16,33),(0x326fddd0480c83e8427730,16,35),(0x4c8266261fdb664878bf6,16,43),(0x37d4a29f922ae8eff38fd4,17,17),(0x45c885f7204db5144488,17,43),(0x1094d1c4c4a076286293d4,17,51),(0x1b47576c684894f80b589c,17,57),(0xfcd275d9b0933fe382d9a,18,43),(0x7072a8d9dc0b35e66af8d8,18,54),(0x2e8053a4525c508242f07c,19,51),(0x128fe1fcc8bcf98ef2a8c6,19,52),(0x3fa9b617913d0be93d1fe2,20,46),(0x57269fa2fbaef8a37cc6d8,20,53),(0x35ad2ca980dfb819f67b34,20,56),(0x19a448af2c21c8177dfb6c,22,46),(0x94c9a66507c5fd99de8f4,22,48),(0x3336c761d61c6ad57840d6,22,53),(0x8bef110606e819b8978a1c,23,53),(0x4c6d24bd0704099cbbf5c,24,29),(0x455b39141279676e71d046,24,45),(0x33a49d94b5ce4dd8682cc,25,43),(0x307aef80b0cc195c7a55e,25,53),(0x22c36d443b638b90f29be,26,43),(0x77006fcbf668d40c0478ea,27,55),(0x3f15256916fcc6aaa58450,27,56),(0x15e02bf5e394c48006f778,27,57),(0x440f15754c75b66064710a,29,44),(0x5ec0e5d135d5d6fad5734e,29,51),(0x62fefb195fb17d1d4875de,29,56),(0x88f8a1bf37612e4553cae8,31,35),(0x2b89d867dcb95a929c3d8,31,54),(0xe3dc0d7abd4e73ad3b432,31,55),(0x7ae70ab26f047d1b77906,32,43),(0xd12b0aaaab421d587c80c,32,56),(0x1365b49d5c67bd105b8338,33,33),(0x3e2e867fa5274e9612f20,33,43),(0x5af9263e422f3cafa83a5c,33,57),(0x2e2cacfc439cea708ae81b,38,46),(0x36b807b2c282ccf99aa88,38,55),(0x456a2a1591c20a894e71f,38,56),(0x1bb9164e8d8bed73cb3bcc,38,57),(0x9d2640728240f39229b93,39,39),(0xbe8c5198cb084e127fdcd,39,48),(0xea370325cc894a61a788b,40,54),(0x2246e9dfc667c7ffc7885,40,55),(0x441d2057d378ff9b8e42a,41,46),(0xa553dcae1981d3dc733b4,42,56),(0xffdf24012c9d5727a3b3b,42,57),(0x2e50b9305676bec27bde,43,43),(0x5fddae752cac9c0542230,43,46),(0x644b7c2e054fd99893a0,43,50),(0x25cbc74db83c5de0279c99,48,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t6188 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6188

namespace W113Vega13.C08.N6192
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6192.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x6acec3d775dc733ba,0x1001010100102,[.raw 2 0x1f777df 14 0x13a012e012d0223080136022404]⟩,⟨2,0x3b7c0028828cdc63e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13a02012c02]⟩,⟨2,0xa3846dd39b2db4e2,0x1010010200111,[.raw 2 0x1df7fd5 10 0x13a0224022306012c02]⟩,⟨2,0x10ca67683995d741a,0x1001010120100,[.raw 2 0x1f777df 8 0x135020136022404]⟩,⟨2,0x460be703d32e856ae,0x1000120111100,[.raw 2 0x1fdf55f 19 0x5380a2e0221022002190218020f0f0f012f02]⟩,⟨2,0x45d919b6313ac544,0x100101111002,[.raw 2 0x37dd57f 14 0x136012e012d022402230a013a02]⟩,⟨2,0x9f35cbd5a2e37506,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x43f4b20c33a5f0ea,0x1000110201100,[.raw 2 0x1fd7f5f 19 0x12e021936012a012978230a20181d0a1a550f]⟩,⟨2,0x277a38cf5319f21a,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x9b98999696c49f0e,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x2f7472f743f6337b2,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0xd2611d5579f13fca,0x1010010101112,[.raw 2 0x1df7757 29 0x53246314b2e032b018c231e210220021f041922162010019b17012d02]⟩,⟨2,0xe5541af4c7870138,0x1010210101100,[.raw 2 0x1df775f 12 0x132012e012706012d020104]⟩,⟨2,0x1e1d18ebf1901e28,0x1010210101110,[.raw 2 0x1df7757 23 0x1931192e012b02210a2002190c140c1028013713012d02]⟩,⟨2,0x1b19aafb8940d69f6,0x1001020010011,[.raw 2 0x1f7fdf5 26 0x138025530552e042b022a06262220141f5e1e1416141202c015]⟩,⟨2,0x7eddcd8b79a8794a,0x1001010020011,[.raw 2 0x1f77ff5 24 0x13802012a022903261e2166200a1e141a0a160a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6192.length) := [(0x46d96aab2748e4e3a,13,50),(0x5d08b3833144a143e,13,54),(0x25796ed23a6f7210c,14,14),(0x1ed80faa6c665c7b0,14,16),(0x83e6af4a9b9e03fe0,14,35),(0xd1e0dbb7583b7bdc,14,50),(0x54a05c5d722e358,15,46),(0x1a5d5443d702ef32c,16,31),(0x27a1362149a8633e4,16,33),(0x55d4657502cf4d8,16,43),(0x7e157617b665f23e,16,50),(0x7e157617b665f23e,16,56),(0xbba69d4ab3514db4,17,17),(0x4fc5061ddc0c64c50,17,49),(0xa86196ec922720a52,17,50),(0xb6ca9d3e0b23432c,17,51),(0x13b699f47dbaf56d48,17,55),(0xc4c8b0c5c3680c1ea,18,44),(0x6973044c55f5ab22,18,50),(0x53575f82015d6cb02,18,54),(0xbf5b2de773517e4d8,18,56),(0x3138624dc3de499e,20,43),(0x3015028d0c1ab644,20,46),(0x38d678d86b7bbd7da,21,58),(0x2c1c9e423a838b1fa,22,48),(0xe95ef4e9f9e9131e,22,49),(0x4bbb976361342663c,22,56),(0x167746b01b04f055c,24,49),(0x167b3bbc3cd8e148,24,55),(0x10431549e8ac9db56,25,45),(0xf21870c79fb255d1c,26,35),(0x3c96257d0007726ec,26,46),(0x4fb66faccc82408b4,26,56),(0x1d7c88a83c418a230,27,46),(0x9539ab39dadf8fd2c,27,49),(0x318fc798db43f13de,27,55),(0x3e1558cce743188c8,28,46),(0xd2335d8094aa72b0,28,56),(0x7d5c37c1671924ec0,29,29),(0x46a8f80c9e42bfc,29,45),(0x65cabc891ebc94362,29,48),(0xe1588c7adbeb1c44,29,49),(0xd0d317b43bca74ba,29,55),(0x69ea50133186a9352,31,50),(0x3ee59d30e4eb5b38,32,43),(0x49c23c4601758b1b4,32,45),(0x12eb8dcaaa520ad9a,32,48),(0x193a0286def35c00e,32,53),(0x9dbf1ff534440ab6e,32,58),(0x13baeb5946eb802010,33,46),(0x5457833be1bd05dde,33,50),(0x4396b83e9ac3a567a,33,56),(0x2c2a3752e7574da3e,35,38),(0x5827e3d8874c67068,35,42),(0xab11d6dfd821a72,35,43),(0x36c07883e1edae172,38,46),(0xaccdec8b3a334e5b,40,54),(0x495bf23958d4ca1e,40,56),(0x2273f03d7a33d66f9,41,46),(0xe37c7064ed4b9442,41,56),(0x18e79f8a93c244be7,42,46),(0x79eddca4df8bfcf9,42,48),(0x15074b0e7bfe5eff5,43,46),(0x1fc00ddb92a035d35,43,50),(0x225afab3f5f1b5b9,43,53),(0xc504ba5c0bd9873a,43,55),(0x2c33af5d7a06509e,43,56),(0x95b6c0c43d84ee22b,44,44),(0x10bd05c2e33ee952b1,49,54),(0x5a14e8b381ca43fa1,49,57),(0x96ae0750db110055d,53,53),(0x3b81683521814cdb8,53,55),(0x16f6806ca9764b66c,54,54),(0x192988012694d968cd,55,58),(0x571c89d9659a9ca32,58,58)]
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
theorem conclusion : AffineWireTree.Solves t6192 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6192

namespace W113Vega13.C08.N6193
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6193.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x4296646e117e5b6280043c,0x1011010200011,[.raw 2 0x1d77ff5 10 0x131022204013a020204]⟩,⟨2,0x705fc2820724c9c78e5e00,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13902013a02]⟩,⟨2,0x2463644cef51a8fcde6cda6,0x1011010200111,[.raw 2 0x1d77fd5 19 0x1935012b012a0a1d14160a150a104b0f013a02]⟩,⟨2,0x6841b7712f9ed373c38a7e,0x100102111000,[.raw 2 0x37df57f 8 0x13a020131020204]⟩,⟨2,0x9807c4415ec98e968a9e3e,0x100101211000,[.raw 2 0x37ddd7f 19 0x13a021935012b012a0a1d14160a150a104b0f]⟩,⟨2,0xd777cc9bda42e9428b5b90,0x100101112000,[.raw 2 0x37dd5ff 6 0x13a02013902]⟩,⟨2,0x5a4206746a229dd5bf3b16,0x1001010200111,[.raw 2 0x1f77fd5 16 0x1390137012d022308013a0132012706]⟩,⟨2,0x4601fe6e3989ec5cdc614c,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1e6a2e900837026cb537a14,0x100102111100,[.raw 2 0x37df55f 8 0x13a020204013102]⟩,⟨2,0x9531cd2d45037a2d559626,0x101201010001,[.raw 2 0x377ddfd 29 0x12d02143a143814372d31192e012b0a21122002190816141414105f19]⟩,⟨2,0x1d3eeea8f55fb0da21a5c68,0x1001010201101,[.raw 2 0x1f77f5d 27 0x139012e012d022308053a0538053705310a230420041d02100a11]⟩,⟨2,0x1a62908c4c3e0100f11218,0x100201111000,[.raw 2 0x37fd57f 30 0x13a02193803a92e122b022a0128142101aa1d0a1801be1401b40e03db15]⟩,⟨2,0x11c48bcc845299de508ed78,0x1011012000011,[.raw 2 0x1d77ff5 8 0x13102013a020204]⟩,⟨2,0x2c9e6f9eb888dd1f02fb130,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x2c188b331e12e399c9706,0x111001210011,[.raw 2 0x357ddf5 19 0x1936012a012978230a20181d0a1a550f012e02]⟩,⟨2,0x1537a8dd455a98e27db99e,0x111021010011,[.raw 2 0x357ddf5 28 0x7d387d367d3503902f102b0b2601a01e6e1d3c1a6e0d06a015012e02]⟩,⟨2,0x97fc1563964e17d742c9ae,0x1001010120100,[.raw 2 0x1f777df 39 0x1350203a93a193802de3603903102ac2e102b012801b4210a1f018c1d14140a1201a01006b91b]⟩,⟨2,0xc6381851a9784a0e863354,0x110101021011,[.raw 2 0x35ddf75 39 0x3a93a193802de3603903102ac2e102b012801b4210a1f018c1d14140a1201a01006b91b013502]⟩,⟨2,0x1b695c10743b198b1ea9066,0x1000120111100,[.raw 2 0x1fdf55f 19 0x5380a2e0221022002190218020f0f0f012f02]⟩,⟨2,0x1e9f7fc266ca1db910f812,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x7b9510780a0e798d224814,0x110101210010,[.raw 2 0x35dddf7 27 0x53a0538053705310a230420041d02100a110139012e012d022308]⟩,⟨2,0x10e9fff392d48d65dffbfea,0x1010010101112,[.raw 2 0x1df7757 27 0x53a2d312d2e022b502312210220021916161410020e5f17012d02]⟩,⟨2,0xed259dee84df9ac6d08bc,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x133020127020b04]⟩,⟨2,0xc2369c149f05a760879bd6,0x1001020010011,[.raw 2 0x1f7fdf5 26 0x138025530552e042b022a06262220141f5e1e1416141202c015]⟩,⟨2,0x11393ae4ef9949c66f5024,0x1001010020011,[.raw 2 0x1f77ff5 24 0x13802012a022903261e2166200a1e141a0a160a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6193.length) := [(0x32effa559700257fd194324,13,14),(0x1e49dd7ffae3dd1a2798f7c,13,56),(0x143e435413224e206935560,14,14),(0x4a07f22795ba7bed0745e8,14,33),(0x15b7e458a34b29d257fc2a,15,43),(0x2b16e027431d74d02c84146,15,46),(0x1751aaa41170776e3a052a4,16,16),(0xe0517b69985ab727ea6a94,16,31),(0x3d15c91213d7a1a04d7233c,16,33),(0x1e7fa5a59ed79ce21a0f944,16,57),(0x163eb3aedf84dca81f69054,17,17),(0x808c3db7397860779be264,17,18),(0xaaf7f8eb220cccd205157c,17,19),(0x649317c74222e39a9fc4b68,17,56),(0x560c95e6275d459a2b891ca,17,58),(0x11b65a66c51af9e4ba434c,18,43),(0x6340de30c6e5f4766bd3d34,18,56),(0x1471bba11100fe26f0eb64,20,34),(0x51240f24039937e1e5a7b4,20,39),(0x1b6a8098e793ba6369608,20,43),(0x3bd7284fd18e5306d0acb4c,20,48),(0xca0f1ff0d8c83237f6c1b6,20,55),(0x486478dc19aa8822f3eb5b4,21,34),(0x3d32a01ac1d1053d990ff0c,21,55),(0xd1b81b44c78548450e878c,22,22),(0x11e7d450829b55e74122d16,22,39),(0x15293b58179a5bb0c40a7e,22,43),(0xd71f46fca9fb8b4d459080,23,29),(0x22f0642cec5710f86a09028,23,34),(0x10d4a4396da3808afd7d262,23,56),(0x2af7df87ba57c38fafa71e,24,55),(0x292aa84c1e1be34bbe799cc,25,29),(0x3e15a184e0b437eadeb57c4,26,56),(0x230cbb487fce2c9e3ca0a72,27,49),(0x354ffcdf20b03e4fb2fb758,29,29),(0xbd4f077580e4af1fc54a,29,42),(0x230cbb487fce2c9e3ca0a72,29,48),(0x21a720ede1f1968b879366c,29,49),(0xab52e6593986d390fbb58c,31,32),(0x4d047b5ca435809cfbfb858,31,50),(0x206e5192da7198e09f1fa18,32,32),(0x75b0504d822e5938085560,32,48),(0xc708ab6f5c5527f65c0462,33,48),(0x9a194ee2dda39567f6f226,33,50),(0xec2545e744e37e8c793804,33,53),(0x71d31d960c3da7670aced0,35,40),(0x39c690ac2f1e50019740d,38,43),(0x1ce1b048f558d4f697a485f,38,46),(0x7cd86d537f20d60dbdae8b,38,49),(0x920df2af3fb5d52163d089,38,55),(0x2186eecfa2a2ae7c094adaa,38,58),(0xf21d6a13709009e10316ae,39,39),(0x668157aab328fedc92836,40,43),(0x5dd2c15f7565e1f5be6f23,40,48),(0x598576eeafd956725b939d,40,54),(0x86db185e80bd788625026d,40,56),(0x54e980a999969091ce31db,41,46),(0x3fe3f13b0a225376bd019b,41,56),(0x84374043c3c01bd6df1cfd,41,57),(0x27aa1a63791cf64c92a17,42,43),(0x4f08d214677b546ee38940,42,46),(0x7469909bfd53661bfb1e68,42,49),(0x8c4a379902ba881772252d,42,58),(0x12aefcededb557a7aa08e,43,43),(0xc8ba457c2a7ca1e9e903b9,43,46),(0x3df4ef46f481b567f88d05,43,50),(0x1dbd86172cafdb1e85a96e,43,57)]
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
theorem conclusion : AffineWireTree.Solves t6193 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6193

namespace W113Vega13.C08.N6194
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6194
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6194.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0xc644d7e0dd5967576c2,0x1011010201111,[.raw 2 0x1d77f55 26 0x12a012801260f21051e0f1a421605140513050d01a515013902]⟩,⟨2,0xb1da831d67ae33c3df4,0x101201010001,[.raw 2 0x377ddfd 23 0x12d021931192e012b02210a2002190c140c1028013713]⟩,⟨2,0x21102baca3843227aaac,0x1011012000111,[.raw 2 0x1d77fd5 12 0x13102020401390136012e06]⟩,⟨2,0x157c6884744e5ec7eda,0x100102110000,[.raw 2 0x37df5ff 12 0x1390201360131012e020208]⟩,⟨2,0x4eb5bff162f817c3172,0x100102111000,[.raw 2 0x37df57f 12 0x1390136012e060131020204]⟩,⟨2,0x75dda57f056d3d1b4c7a,0x100101210000,[.raw 2 0x37dddff 26 0x13902012a012801260f21051e0f1a421605140513050d01a515]⟩,⟨2,0x2fd92a3874e689565fae,0x110201010011,[.raw 2 0x35fddf5 24 0x19639019631062b012946213c1d3c1002c50f012e020904]⟩,⟨2,0x84534840df6e498b9f0,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x38e270a5756838ba454,0x100102110100,[.raw 2 0x37df5df 12 0x13902020401360131012e06]⟩,⟨2,0x1c51171d7200f4a8f09e,0x100102111100,[.raw 2 0x37df55f 12 0x1390136012e020208013102]⟩,⟨2,0x169dbbfdca189f47713e,0x110101020011,[.raw 2 0x35ddff5 22 0x19639019631062b012946213c1d3c1002c50f013402]⟩,⟨2,0xe8a5304effaebec3e4a,0x100201110000,[.raw 2 0x37fd5ff 21 0x1390205380532052e052d0221021f021604140a11]⟩,⟨2,0x974ec3b6faccaa750b2,0x101201010011,[.raw 2 0x377ddf5 12 0x12d0201040132012e012706]⟩,⟨2,0x5658af835f98739e4e2,0x101101010002,[.raw 2 0x375ddff 29 0x12d02053246314b2e032b018c231e210220021f041922162010019b17]⟩,⟨2,0x13fd8bd9c962405f659e,0x1000120111100,[.raw 2 0x1fdf55f 19 0x5380a2e0221022002190218020f0f0f012f02]⟩,⟨2,0x20ea7dae1ebb46198ffa,0x1011012000011,[.raw 2 0x1d77ff5 12 0x1310201390136012e020208]⟩,⟨2,0x45363604f302ef758,0x111001210011,[.raw 2 0x357ddf5 19 0x1936012a012978230a20181d0a1a550f012e02]⟩,⟨2,0x2d075e82be516757378,0x1001010120100,[.raw 2 0x1f777df 8 0x135020136022404]⟩,⟨2,0x10813d4d14a9694d5448,0x1001010121100,[.raw 2 0x1f7775f 22 0x13402019639019631062b012946213c1d3c1002c50f]⟩,⟨2,0x18c7629a81ee67fb4172,0x2000110101100,[.raw 2 0x3fd775f 8 0x12e020132020104]⟩,⟨2,0xeb76244277dabbdc416,0x1000110201100,[.raw 2 0x1fd7f5f 19 0x12e021936012a012978230a20181d0a1a550f]⟩,⟨2,0xfddf75a08a82d19cefa,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x86dd1bf8c260911eadc,0x1010210101100,[.raw 2 0x1df775f 12 0x132012e012706012d020104]⟩,⟨2,0x7a4ca947bc6f5788384,0x1010010101112,[.raw 2 0x1df7757 29 0x53246314b2e032b018c231e210220021f041922162010019b17012d02]⟩,⟨2,0x1f8d171b7131b1e9fa6,0x1011210000111,[.raw 2 0x1d77fd5 34 0x193803a92e122b022a0128142101aa1d0a1801be1401b40e03db1501390136012e06]⟩,⟨2,0x135afc2b2fa612b343e,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x133020127020b04]⟩,⟨2,0x1fdd95c165924a66116a,0x1001010020011,[.raw 2 0x1f77ff5 26 0x13802012a0129012803261e2166200a1e141a0a160a13029815]⟩,⟨2,0xb3b92fabb34dd31c562,0x1001020010011,[.raw 2 0x1f7fdf5 28 0x138025530552e042b022a022804262220141f5e1e1416141102c017]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6194.length) := [(0x14205152a3c90bcaef4,3,38),(0xb904bbb9fb8a52d1c2,3,42),(0x4c43f5fe11c3c2402a38,13,14),(0x2b183c9ef3267d4c64c,13,43),(0xc583645d2a828f42c38,14,14),(0x202d5668b9e91ef3c14,14,16),(0x1191e0594da359e72a8,14,33),(0x163e1b588310bca057a,14,43),(0x75c038cb39ce0623f936,14,56),(0x7289ed56f455026becc,15,22),(0x27971f018b0902aafe2,15,43),(0x11e58d15962d4860dcfe,15,46),(0x39818e7d40a32dbc41c,16,16),(0x3dbba6e907105e79edd0,16,33),(0x2efcf761335994d6510,16,49),(0x7f6e4f6704206237b42,16,55),(0x3fbca0fa08e7b3986670,17,17),(0x5a0ebd057ca2ceae6f0,17,18),(0x3945bb3e6142bf1f940,17,43),(0x29f86afc2afcb56d2174,17,57),(0x4e430a3c9ca743e84d6,18,43),(0x1537b2702551ec51f2c,19,33),(0x1cf0ab07d58e08c6faf8,19,56),(0x8555837dd5ac0ac1a6c,20,21),(0x761297a9add5d923d828,20,22),(0x34ba04a380a158cb94de,20,48),(0x77e39c47679b3a968ed6,22,39),(0x161fda563454d1d52ac4,22,43),(0xb32b154a4a4f2b142d8e,22,46),(0x1b77fda264d5697d30d0,23,29),(0x160d8c79a64782fd21ec,24,24),(0x1b1b0a7132f5a4d5fe34,25,29),(0x136a0cc8f3cd29441a4,25,43),(0x7f6e4f6704206237b42,25,56),(0x953ffa2f32628c529282,26,56),(0x1b631717d3a759f7e104,27,32),(0x1089d142901fda696418,28,29),(0x25efe93b978338c4a134,28,32),(0x756b35d3df6a35d34082,28,57),(0x1b86b490d7780e0a7450,29,29),(0x183518b23adc5c645c4,29,32),(0x34ba04a380a158cb94de,31,50),(0x818ab0d095840030aa0,32,32),(0x7e4b33a0dcb62197a90,32,43),(0x19a900f9befe90305ab0,33,33),(0xb32ba30944cddd2ae6,33,42),(0x10abd5ab3d4f1efde90,33,43),(0xf3bd01b34fcbdfc1ba4,33,57),(0x267d55fdc85e3fef9cc,38,44),(0x31e70a180290760979f7,38,46),(0x953fad0dfb1f8301c15,38,48),(0x27c06df01e641ec23e,40,43),(0x1373871b86cb61bed7c8,40,54),(0x12ca6cb5f61b282e3d42,40,56),(0xf00b38e325645ca4d55,41,46),(0x45dc5233dfaba9bc50c,41,56),(0x3b43b78efa2f3204247,42,46),(0x1fb338640c124113b81,42,49),(0xd45d81decbf23b4c7c,42,56),(0xb44bc5f89d69272265e,43,46),(0x18d920ec8fff5fe93f7,43,50),(0x38a76fa9b887ccf0342,43,51)]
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
theorem conclusion : AffineWireTree.Solves t6194 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6194

namespace W113Vega13.C08.N6197
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6197
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6197.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x198d14c349f226f7d0e8a0e,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0xa7b897c0d7aefa1a4c37aa,0x111001210011,[.raw 2 0x357ddf5 19 0x1936012a012978230a20181d0a1a550f012e02]⟩,⟨2,0x467991675736cf2b9f603b6,0x101201010001,[.raw 2 0x377ddfd 25 0x12d020a3a0a3719310f2e012b02210a2002190c140c102d15]⟩,⟨2,0x399b48d5f5bcdcc47b08990,0x1101001010012,[.raw 2 0x177ddf7 36 0x13a013701320601963802933003db2e212b082a0293273220501f501c50166e1405ee17]⟩,⟨2,0x1a9a43ba0be99c99569c39a,0x100120111100,[.raw 2 0x37df55f 27 0x283a1e370a352330052e0a2d022b0e20061e101814103217013102]⟩,⟨2,0x11bd97726ce18ca7d6cdcb2,0x1011012000011,[.raw 2 0x1d77ff5 21 0x13102143a14370a300a2e012b0c20061e0a112d11]⟩,⟨2,0x1adb66ab3b688a20788452,0x2000110101100,[.raw 2 0x3fd775f 8 0x12e020132020104]⟩,⟨2,0xa52574ee90ca3484c478bc,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x1227b0eda1a8697302b7c22,0x1011021000011,[.raw 2 0x1d7dff5 27 0x13102283a1e370a352330052e0a2d022b0e20061e101814103217]⟩,⟨2,0x9c7f9b74e3a84f989e7442,0x1001010201011,[.raw 2 0x1f77f75 39 0x13a0131012e02220805a33704bf3532323230172b162a1529322309922001fa1d01dc0e12ae17]⟩,⟨2,0x1c2b15cea07bab56350b6fc,0x1011010200011,[.raw 2 0x1d77ff5 23 0x131022204143a14370a300a2e012b0c20061e0a112d11]⟩,⟨2,0x5ae496ce7eeb1662527470,0x1011010201011,[.raw 2 0x1d77f75 35 0x1360131012e0222082d3a0f3864371435143219301e2d012b0a2322200211020e5019]⟩,⟨2,0x16654ea01290663f9318e5c,0x1001010101012,[.raw 2 0x1f77777 29 0x13a0131012e02220801962e072b012a01260a213c203c1d3c0e01af11]⟩,⟨2,0x39dafa7397ed65e9a79611e,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1330222040138020104]⟩,⟨2,0x4fdb07b2c06cdd6c1a64d4,0x1001010120100,[.raw 2 0x1f777df 8 0x135020136022404]⟩,⟨2,0x58d083f85c31782b0ac590,0x1000120111100,[.raw 2 0x1fdf55f 27 0xa3a0a3719330f2e012b02210a200219081804140c102d17012f02]⟩,⟨2,0xab2e8b39daa5b18a62b370,0x100101011012,[.raw 2 0x37ddd77 30 0x13a0224047d3864377d357d327d30642e072b022a1e1d5a161414029317]⟩,⟨2,0x1865a37f5f32c940a58b81c,0x1010102111100,[.raw 2 0x1ddf55f 29 0xf3a0f370a3219310f2e012b122008140211140c1915013a0137013006]⟩,⟨2,0x1a9e59b0d22e0bd77d5cb38,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x2b2e174710c764dd085076,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13402012f022404]⟩,⟨2,0xb2429ba93da5eb104ce58c,0x1001021010001,[.raw 2 0x1f7ddfd 29 0x13302283a143514300f2d052c012b3c2728220820081e0a1b2a107d19]⟩,⟨2,0x1bbb297afe55d7674e538ac,0x1010010101112,[.raw 2 0x1df7757 29 0x53246314b2e032b018c231e210220021f041922162010019b17012d02]⟩,⟨2,0xedc50e3d80745f81fa34e2,0x1001021001011,[.raw 2 0x1f7df75 38 0x13a0131012e0601c83704a63503db30212b032901dc206e1e01be1d1e1b6e1802ca1006b917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6197.length) := [(0xe3781bd53cb31a7aac4604,14,14),(0x139502361e40b5fc8264518,14,31),(0x4d1fda5538700a3f9a9ca8,14,43),(0xc2f3e92f5371671a7dd1e,15,43),(0x8d84de8c32e7556afb8b454,16,16),(0x12168415902d37a5ebe8600,16,32),(0x191c1f1e947076689e41146,16,43),(0x1dd52cdacbac20cd7e841a0,17,17),(0x15fa4e8a2893fc9578e2ff4,17,19),(0x2a25f5022e8e2eff5ba14cc,17,24),(0x1cfe4f6126af2b26b9d870,17,25),(0x9c6e6061aa60db042faea6,17,43),(0x827c4ac7867335f7815a64,17,55),(0xd1ba422160fd9775196ad0,18,43),(0xfb21374767109c6acb8378,19,51),(0xa1cbab7e9106ff072b17c8,20,21),(0x15350e8f3a1dede50f2bd14,20,23),(0x3c698682568aa124295d998,21,22),(0x73271f3728d81bddc76844,21,29),(0x39428c21c00157e7c9cc44,21,45),(0x1439cfdba47c6884b9c2090,21,48),(0xc895bd7532f2ed6e2a3d8,22,23),(0x1543ad2785f7e7a802d7360,22,31),(0x44e10f43a921bcc182fe8,22,43),(0xcf63fc0b3e10508ef17a35a,22,51),(0x4db989fcc113167fdecb88c,23,53),(0xb20215e87be8ca1c6b43ee,24,43),(0x262af2a3b54f3733af12182,25,53),(0x3a12a756337782110ae7396,25,58),(0x2d384a35e8710b1ecdc4f00,28,57),(0x4bdd6fdbc1c91f784a8a1b0,29,29),(0x16ed26ade4442ad72fb9ec4,29,32),(0x62723b854bf056d97165ea,29,42),(0x3f88bdb25e4805b1b8a188,29,43),(0x7ba1bdc13d6ada9106baf0c,29,51),(0x410b16a2c2dfbe06ed91302,29,57),(0x1543ad2785f7e7a802d7360,30,32),(0x43f8b76e38ba2a2337331ec,30,48),(0x399486065b89b5de0cd42c6,31,48),(0x2027d7cbe7e6f524f5d0efc,33,48),(0x4fc704f475315eceb8f4d2,34,38),(0x57f0ca6598a726d7c848ce,35,41),(0x124b8d4d1eb69ce7fedd96,38,39),(0x208c86c08abc0ff380d4dbe,38,46),(0x5210311d3aeec9c4796c84,38,48),(0x1bf05d04891ce4094e01c85,38,56),(0xbb411f3a8e85ff170e6dc6,38,58),(0x7de10136da3c69584f339f,40,46),(0x6ac0cd9e971eb5e5bf56b,40,49),(0x11c25a971446d3b5ff74b31,40,58),(0x1c947dca53a90a37860eb8d,41,46),(0x113a5dea9bc7f907ede9e40,41,48),(0x6caf14b2aad7a4c9fb5756,41,49),(0x1eef4ed62c4e620021a434,41,50),(0x30a15c5e099c80445bd325,41,53),(0x7289555afbb9a1947bd300,41,56),(0x3f30f8e16eedc501e1eb7e,41,58),(0x34ebf0f44628378ec2d3,42,43),(0x79b47202d86170d2db1189,42,45),(0xea37972149353867d6206,42,48),(0x481a73efdf9b901d9e9997,42,49),(0xfb22455d77e2ea749be801,42,53),(0xc7fc2801ad2352621472d8,42,55),(0x16b16cf54080ed490e3b82d,42,58),(0x173a2598db73e570d7a5ad,43,43),(0x227ca17f707e6d9e5395750,43,48),(0xd6b4857697dcf083aeba26,43,50),(0x20810ba7f7828a66f4650e,43,53)]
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
theorem conclusion : AffineWireTree.Solves t6197 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6197

namespace W113Vega13.C08.N6200
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6200.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x25222,0x1001010120100,[.raw 2 0x1f777df 8 0x135020136022404]⟩,⟨2,0x1e13b,0x100102111100,[.raw 2 0x37df55f 14 0x13c012e012d022302010a013102]⟩,⟨2,0x26389,0x1011012000011,[.raw 2 0x1d77ff5 14 0x13102013c012e012d022302010a]⟩,⟨2,97515,0x1000120111100,[.raw 2 0x1fdf55f 21 0x193c1e2e012b02210c190c180a10020f3c11012f02]⟩,⟨2,37124,0x111021000011,[.raw 2 0x357dff5 21 0x12f02193c1e2e012b02210c190c180a10020f3c11]⟩,⟨2,0x1a2a8,0x101201010001,[.raw 2 0x377ddfd 23 0x12d021931192e012b02210a2002190c140c1028013713]⟩,⟨2,54496,0x110101021011,[.raw 2 0x35ddf75 8 0x136022404013502]⟩,⟨2,54301,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,20644,0x2111001010011,[.raw 2 0x357ddf5 8 0x132020104012e02]⟩,⟨2,0x23909,0x1010010101112,[.raw 2 0x1df7757 29 0x53246314b2e032b018c231e210220021f041922162010019b17012d02]⟩,⟨2,12690,0x1010210101110,[.raw 2 0x1df7757 23 0x1931192e012b02210a2002190c140c1028013713012d02]⟩,⟨2,38534,0x1001010120011,[.raw 2 0x1f777f5 10 0x1330222020106013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6200.length) := [(3589,0,0),(5524,0,1),(6150,0,2),(5537,0,3),(7028,0,4),(5234,0,5),(5485,0,6),(5648,0,7),(5174,0,8),(5516,0,9),(5537,0,10),(5362,0,11),(4985,0,12),(3062,1,1),(5694,1,2),(6177,1,3),(5522,1,4),(6014,1,5),(5545,1,6),(6060,1,7),(5986,1,8),(5982,1,9),(6083,1,10),(5954,1,11),(5825,1,12),(0x2638f1,1,50),(3796,2,2),(5834,2,3),(4644,2,4),(5381,2,5),(6143,2,6),(5854,2,7),(5457,2,8),(5198,2,9),(6431,2,10),(6662,2,11),(5465,2,12),(2700,3,3),(5484,3,4),(5995,3,5),(5673,3,6),(5967,3,7),(6049,3,8),(5624,3,9),(6146,3,10),(5832,3,11),(5925,3,12),(0x6284d,3,17),(3659,4,4),(5803,4,5),(5391,4,6),(5354,4,7),(5791,4,8),(5772,4,9),(5187,4,10),(5552,4,11),(6055,4,12),(3228,5,5),(5907,5,6),(5242,5,7),(6521,5,8),(5681,5,9),(5992,5,10),(6126,5,11),(5950,5,12),(3105,6,6),(5977,6,7),(5889,6,8),(6131,6,9),(5568,6,10),(6153,6,11),(5998,6,12),(3504,7,7),(5282,7,8),(6814,7,9),(5453,7,10),(5462,7,11),(6365,7,12),(3255,8,8),(5669,8,9),(5992,8,10),(6108,8,11),(5954,8,12),(4082,9,9),(3817,9,10),(5868,9,11),(7263,9,12),(0x7e7e6,9,57),(4081,10,10),(5713,10,11),(4852,10,12),(3000,11,11),(5429,11,12),(0x1c924,11,20),(0xd8396,11,22),(0x1f826,11,29),(0x248fea,11,35),(0x5e418,11,49),(0x19e387,11,50),(0x1b6a64,11,55),(2901,12,12),(96002,12,43),(0x1066bc,12,46),(0x3ce32,14,55),(0x24678,15,35),(11009,15,46),(44594,16,16),(0x49524,16,35),(65090,16,46),(0x2c646,16,55),(0x34af3,17,35),(2933,17,43),(2242,17,45),(0x3676a,19,46),(0x93c16,20,46),(0x2abe5,20,57),(0x9c6be,22,35),(0x1fb98,22,46),(8121,22,55),(45147,22,57),(0x207b8,24,35),(0x74afb,26,35),(0x2253a,27,35),(0xacb91,32,46),(77717,32,54),(0x6141e,33,46),(84991,34,43),(0x326471,34,46),(0x27cfb2,34,54),(0x30ad40,34,57),(0x1de717,34,60),(12674,35,38),(0xd5483,35,53),(0x1673ce,35,56),(0xd3a0b,35,59),(197,43,43),(31624,43,44),(4721,43,45),(1517,43,50),(14314,43,53),(1307,43,55),(0x5d659,44,45),(41603,44,54),(53756,45,45),(0x820b7,45,50),(0x8b937,45,53),(0x30faaa,46,53),(0x22be2,46,58),(0x27e3e,46,59),(62830,47,53),(0x4d93a,49,53),(0x139ef3,49,57),(0xa0df7,50,54),(0x91030,50,57),(0x403c7,52,55),(0x2b52c,53,54),(0x3fefe,53,57),(0xf87bd,54,55),(0x1243dd,54,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1646,![0,14,-10,0,8,0,-1,10,0,39,-40,-1,20]),(1817,![6,2,40,0,-14,-5,7,-7,-5,-12,4,9,-22]),(42,![16,-8,-11,1,-9,-18,-40,33,-18,-30,40,30,11]),(297,![7,22,16,1,4,-8,5,-7,-8,-2,-12,12,40]),(2324,![1,6,-3,40,5,-3,3,-3,-3,2,4,1,-5]),(1231,![25,-1,-19,-1,-20,-16,-6,25,-16,1,7,6,40]),(80,![14,7,40,0,-5,-6,-17,-8,-6,-6,3,25,1]),(83,![9,5,40,0,0,-8,3,-14,-8,-19,1,22,10]),(1998,![20,-4,2,-3,-18,-29,-3,40,-29,12,1,-4,22]),(563,![6,22,-10,15,-4,-1,-26,7,-1,-29,40,-5,-6]),(1193,![2,-40,-5,27,-3,-5,7,-4,-5,1,16,14,-10])]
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
theorem conclusion : AffineWireTree.Solves t6200 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6200

namespace W113Vega13.C08.N6202
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6202.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x24b44e4bb773956ad461d6,0x111201010001,[.raw 2 0x357ddfd 40 0x7d3a04a63804a63201fa3006a02d2c2b0c281626321f03ea1d461b028e1412951901370136012e06]⟩,⟨2,0x433ca5714ba8dca244e580,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x1dd32b2542ab21d737097e,0x2111001010011,[.raw 2 0x357ddf5 10 0x1370136013206012e02]⟩,⟨2,0x11057f06fcbd9ca02dc100,0x111001021011,[.raw 2 0x357df75 11 0x136021937012b01261907]⟩,⟨2,0x75edab484a53ce6430bec,0x1101201010001,[.raw 2 0x177ddfd 23 0xa3d053c05370a32052e041d02180211020e0f13012702]⟩,⟨2,0x22c738091886c2cd1b8780,0x100102111100,[.raw 2 0x37df55f 14 0x13d01380137013601350a013102]⟩,⟨2,0x98c7096577cc594412d62,0x110201011001,[.raw 2 0x35fdd7d 12 0x13d013a0136060137020904]⟩,⟨2,0x14055828ba824583918e54,0x1001010120100,[.raw 2 0x1f777df 27 0x13502283d143723361931012b02210a20061d021906140c103717]⟩,⟨2,0x6633b589d4c837a0d27f46,0x1001010100012,[.raw 2 0x1f777f7 23 0x13c0219381932192e192d022b02261e210a1f0a166413]⟩,⟨2,0x770f402d2e98708c7ab7c,0x1001010101012,[.raw 2 0x1f77777 28 0x13c0136012e0601963a01962d072b012a012646213c203c0e02c511]⟩,⟨2,0x43bbeb74b03b674f9c8824,0x1011012000011,[.raw 2 0x1d77ff5 14 0x13102013d01380137013601350a]⟩,⟨2,0x2333fdf886112f5bc87d7c,0x100120111100,[.raw 2 0x37df55f 12 0x13d01350127020b08013102]⟩,⟨2,0x1ae85a19d4331409750e86,0x100201011001,[.raw 2 0x37fdd7d 31 0x13d0201fa3b01af3a01fa3701af35032b0a2a0a290326461d02f21408cc15]⟩,⟨2,0x84da45ce5dc3ddd0697a6,0x100101021001,[.raw 2 0x37ddf7d 12 0x13d02013a01370236013508]⟩,⟨2,0xd476638a0283db8cf65d2,0x1001020110100,[.raw 2 0x1f7f5df 31 0x1350201913d193c193919365531232f02283c271e1f0a1e0a1d2c1001dc19]⟩,⟨2,0x10fdfd26024664ea804502,0x1011210100100,[.raw 2 0x1d777df 25 0xf3a05350530052d021d0216041402111411013d0137013606]⟩,⟨2,0x2418fd74336bb70c45ccc8,0x1001010210001,[.raw 2 0x1f77dfd 17 0x193c1935012b0128320901380137013606]⟩,⟨2,0x9468342c5963e6b2e5bb0,0x10210101110,[.raw 2 0x3df7757 23 0x127020a3d053c05370a32052e041d02180211020e0f13]⟩,⟨2,0x15c07e72f80b4c3f5db1b8,0x110101210100,[.raw 2 0x35ddddf 37 0x5a33704bf3532323230172b162a1529322309922001fa1d01dc0e12ae17013c0136012e06]⟩,⟨2,0x3ed164a0f47b7417470750,0x1000120111100,[.raw 2 0x1fdf55f 25 0x14371436322e012b02210a2002190c1802100a0d3715012f02]⟩,⟨2,0x56ed11dc5a406ab773890,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x133020127020b04]⟩,⟨2,0x201448e3eb58a109c96ea,0x101101010002,[.raw 2 0x375ddff 29 0x12d02053d4631462e032b0182231c210420041922162010020e019617]⟩,⟨2,0x2f2a316b5d5c745f5dee1c,0x1010010101112,[.raw 2 0x1df7757 29 0x53d4631462e032b0182231c210420041922162010020e019617012d02]⟩,⟨2,0x544128ba1fcb049bfda22,0x1021010011,[.raw 2 0x3f7ddf5 25 0x139020a380a320a30142e052d021b041602120c100a0f3715]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6202.length) := [(0x227fe475dde98275b2305c,11,43),(0x1b972158dc26fc6a1db564,13,14),(0x841ac2b825160fc14373aa,13,50),(0xacab6ce4c471e31c7ce040,13,61),(0x3b54474d1a8468d60c9d90,14,14),(0x281ca7ca601315ca4ab370,14,16),(0x255125befb5f858de0844,14,22),(0x36dc76cf600261faa01730,14,33),(0x3b89d0310a2e4e070b122,14,43),(0x24891582c32885647e3ffe,14,54),(0x264fd51f76f6e2f6164e08,15,46),(0x102f8c8d98ebc43f9ebbf3c,15,61),(0x4f554e1374a7d2d26adea8,16,16),(0x19119f0477179a3df49f64,16,26),(0x182d400898d65e83ac1618,16,33),(0x4928e17de1d608993eb8c4,17,17),(0x12a6d1627d0ca8bf780e7c,17,19),(0xfdc71393106ddffb93ed4,17,24),(0x3ded706d9e8c999cd78ac4,17,26),(0x3fc84d007cfc58f5288864,17,29),(0x690495227b303053e87da,17,43),(0x53862bbeba1a18478987b0,17,55),(0x8516a5625236776311d864,17,57),(0x4d46710542d5db624ad0fc,20,55),(0x92f98a17b6054eb71855fc,20,57),(0xab03feea40ba4ccee75078,21,48),(0x23344e3f6ec0d7000c87c6,21,60),(0x298d6313c3d15ef4742e6,22,43),(0x2d0dbc3663db02fed05eea,22,48),(0x10d1f4344874dd39fd6180,22,57),(0x54b06e4f4fb6bf19d122f6,22,61),(0x25ed5987ee83d56bd57814,25,50),(0x1cd72325b2c052bf1570ae,25,53),(0x106bd74781427be465311ea,25,60),(0x10cfeb55ac3f8e4f518db8,26,26),(0x2f4feb4d23dfc95d9ffbbe,26,52),(0x143b96fd6c640220f3740c,26,60),(0x1301c9d0d2464b8c2e1ae,27,56),(0x20db1339a433487e727e28,29,29),(0x1ee236157cdc68aea65c7c,29,32),(0x3f3f6130092cf567d2918a,29,45),(0x6ea4309f53447cb867cff0,29,51),(0x89ac9920d1469d996c1d14,29,57),(0x12901c6308a50aeab73687c,29,61),(0x4758a103ff4c9fe701889a,30,48),(0x548e64fe27237b4a819c4a,31,50),(0x43889d77c82b68a8e97434,32,32),(0x19a9f3d5223754f9ab4526,35,38),(0x69cc702fc0e9ed913edc8,35,42),(0x361179a2197778b8420ea3,38,46),(0x790e87bce81a475955d92,38,55),(0x1b2625e2a12dd77522a50a,38,60),(0xe86ac448eb3e91dc41a8e,38,61),(0x128c16c20540380c82baf8,40,53),(0xcf5f58f08bec8124a38d6,40,54),(0x3bc2cc9e963d55177b71,41,46),(0x6fa424456e4d234cb6343,41,53),(0x8238468f680afc821cad9,42,55),(0x142e3c336311d810c3316,42,57),(0x8ef018e8c7aac6dbcda3,43,43),(0x3a8283126d3a87ad0ecd4,43,45),(0x23a1f6f98506df58bd0799,43,46),(0x7445430a0deb87c4daa1,43,48),(0x2cd3963dbc2b2fb989ccf,43,50),(0x358507620538c4df9528,43,52),(0x1a1d1d429c1962b2c030f8,43,60),(0x15a78567eabce1a22630fb,43,61),(0x4df0dc6e8216d9515e9aa5,49,49)]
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
theorem conclusion : AffineWireTree.Solves t6202 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6202

namespace W113Vega13.C08.N6203
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6203.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x23866,0x1001010120100,[.raw 2 0x1f777df 8 0x135020136022404]⟩,⟨2,71220,0x111021000011,[.raw 2 0x357dff5 25 0x12f0214371436322e012b02210a2002190c1802100a0d3715]⟩,⟨2,41842,0x1001010200011,[.raw 2 0x1f77ff5 24 0x13c02012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,48207,0x1010210101100,[.raw 2 0x1df775f 14 0x13a0136012e0601370136012d06]⟩,⟨2,13162,0x1010210101110,[.raw 2 0x1df7757 25 0x143714361931192e012b02210a2002190c140c103715012d02]⟩,⟨2,8611,0x1012010101110,[.raw 2 0x1df7757 10 0x13d0136012e06012d02]⟩,⟨2,0x2f064,0x1001010100012,[.raw 2 0x1f777f7 23 0x13c0219381932192e192d022b02261e210a1f0a166413]⟩,⟨2,79506,0x110201011011,[.raw 2 0x35fdd75 12 0x136022404013d012e012d06]⟩,⟨2,0x2a94a,0x1000120111100,[.raw 2 0x1fdf55f 25 0x14371436322e012b02210a2002190c1802100a0d3715012f02]⟩,⟨2,32013,0x111001210011,[.raw 2 0x357ddf5 29 0x323b1936032902ca230a200a1e381d0a1c0a1a0a160a1301f017012e02]⟩,⟨2,92940,0x111021010011,[.raw 2 0x357ddf5 29 0x7d397d367d3503902f0b2b06266e1e6e1d3c1a320f6e0d06a017012e02]⟩,⟨2,34980,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,64987,0x1010010200111,[.raw 2 0x1df7fd5 23 0x53d0a380a370a31012b0a2302160410020e1413012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6203.length) := [(2194,0,0),(3271,0,1),(3324,0,2),(3233,0,3),(4547,0,4),(3623,0,5),(3421,0,6),(3121,0,7),(2873,0,8),(3293,0,9),(3352,0,10),(3388,0,11),(3264,0,12),(1823,1,1),(3591,1,2),(3585,1,3),(3137,1,4),(3496,1,5),(3610,1,6),(3682,1,7),(3644,1,8),(3700,1,9),(3615,1,10),(3605,1,11),(0xb7f35,1,12),(0xbfa1f,1,14),(37502,1,43),(0xfb913,1,54),(1774,2,2),(3619,2,3),(3300,2,4),(3487,2,5),(3518,2,6),(3619,2,7),(3765,2,8),(3592,2,9),(3516,2,10),(3551,2,11),(3617,2,12),(1822,3,3),(3237,3,4),(3592,3,5),(3597,3,6),(3628,3,7),(3666,3,8),(3575,3,9),(3615,3,10),(3598,3,11),(3615,3,12),(2299,4,4),(3426,4,5),(3310,4,6),(3226,4,7),(2962,4,8),(3210,4,9),(3335,4,10),(3273,4,11),(3196,4,12),(1461,5,5),(3309,5,6),(3764,5,7),(4128,5,8),(3574,5,9),(3348,5,10),(3357,5,11),(3495,5,12),(1745,6,6),(3668,6,7),(3863,6,8),(3634,6,9),(3497,6,10),(3519,6,11),(3579,6,12),(1755,7,7),(3582,7,8),(3602,7,9),(3607,7,10),(3681,7,11),(3679,7,12),(0x27f0f,7,46),(1593,8,8),(3610,8,9),(3912,8,10),(3805,8,11),(3651,8,12),(1831,9,9),(3601,9,10),(3569,9,11),(3603,9,12),(1724,10,10),(3538,10,11),(3608,10,12),(15379,10,60),(1774,11,11),(3566,11,12),(15949,11,43),(1794,12,12),(0x348cd,12,14),(0x1f969,12,43),(0x181c16,12,54),(39007,13,17),(0x42e62,13,46),(0x2963d,13,54),(0x271a0,14,14),(30922,14,16),(0x8c954,14,35),(0x4ecfd,14,49),(0x208da,14,55),(0x26509,15,46),(0x2ee5d,15,50),(6844,16,33),(0x12a6f9,16,35),(0x5c4cf,17,44),(2321,17,46),(0x3492a,17,51),(26851,17,53),(0x305dd,17,61),(61725,18,50),(6232,18,60),(0x6cb72,20,46),(0x198a3,22,55),(9749,23,60),(0x1ba0b,24,35),(0x2368e,25,50),(0x69a53,25,60),(0x7df24,26,46),(61896,28,60),(0x44824,29,35),(0x1c081,29,46),(0x4abd6,30,50),(81381,32,60),(0x2ca45,33,50),(0x508f8,34,51),(0xad700,35,45),(0x1b371c,35,48),(0x741f3,35,50),(0x122a6e,35,53),(0x87188,35,60),(68613,38,46),(0x8a309,39,60),(6270,40,60),(96,43,43),(41743,43,51),(20414,43,52),(9114,43,54),(4373,43,60),(0x52e40,44,51),(0x43c6e,44,53),(0x642dc,44,57),(0x708ad,45,57),(0x154b04,46,61),(33775,47,54),(0x34f1a,48,49),(0x9db7e,49,54),(0x1d89c,49,56),(0x19126,49,60),(0x20294,51,52),(0x6240a,51,53),(0x3d119,51,61),(0x32376,52,57),(0xa86c7,54,54),(0xa391e,54,60),(29251,55,61),(0x9c1e9,56,57),(0xf3414,57,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35188,![2,1,0,1,0,-1,0,1,-1,-4,-1,4,1]),(588,![12,-23,14,1,-29,-26,1,40,-27,-1,30,-11,-23]),(767,![25,-5,-10,-3,15,-40,-19,7,32,-1,-19,-15,-5])]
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
theorem conclusion : AffineWireTree.Solves t6203 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6203

namespace W113Vega13.C08.N6204
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6204
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6204.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x7ab4d804b533c43da0e,0x1001010121000,[.raw 2 0x1f7777f 31 0x13b013601350601af37019635072b0c2a01fa214620461d0a0e3c0d058a13]⟩,⟨2,0x4b8e117a14ca9846208,0x1001010121100,[.raw 2 0x1f7775f 35 0x1340201d23b69370a31052b01c82356212e20041e01821d041304102a0e2c0d02d41b]⟩,⟨2,0xfa743c6ebd261d252ae,0x110201010001,[.raw 2 0x35fddfd 36 0x3a93b1932122b022a01260a2101aa200a1f01aa1d01960e0a0d03db17012e0209020106]⟩,⟨2,0x415b6dd5dd8580b52c0,0x1001010120100,[.raw 2 0x1f777df 19 0x13502413b373602290a233021041d020d780f]⟩,⟨2,0x2e0f6a825c0b7823258,0x111021010011,[.raw 2 0x357ddf5 29 0x7d397d367d3503902f0b2b06266e1e6e1d3c1a320f6e0d06a017012e02]⟩,⟨2,0x70313496bf52caf25a,0x1001020111000,[.raw 2 0x1f7f57f 23 0x13b01360135061937012b012a0a20141f0a1b0a0d4b0f]⟩,⟨2,0x6a7f0d8f9ed563ab956,0x110101020001,[.raw 2 0x35ddffd 34 0x3a93b1932122b022a01260a2101aa200a1f01aa1d01960e0a0d03db170134020104]⟩,⟨2,0x7ee21a18b3fd14cb83c,0x1001020110100,[.raw 2 0x1f7f5df 17 0x135021e3b1936052f01290221141f370d]⟩,⟨2,0xe454ad8b11fe93f8726,0x1000120111100,[.raw 2 0x1fdf55f 22 0x1963b0196371934062b0b263c21321a02ac0f012f02]⟩,⟨2,0x4955bbeccd7184718a8,0x1010010101112,[.raw 2 0x1df7757 27 0x53b1431142e012b28230a21022002190c160a10020e3217012d02]⟩,⟨2,0x2106cbde33e5fad63f4,0x101201010001,[.raw 2 0x377ddfd 27 0x12d02143b14372d31052e012b0a211220081a0219141414105f17]⟩,⟨2,0x75c5a2eb5ffdb0872bc,0x101201010011,[.raw 2 0x377ddf5 25 0x12d020104323b193a012b01260a210a200a160a140a0e4b13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6204.length) := [(0x9c1667e6b1412f44368,13,17),(0xa46120abbbbb19ce3bc,13,35),(0x74bc8be2b8710b33b38,13,54),(0x9d5fb3ea75471a72c78,14,14),(0x1f7f55f7ab826c14920,14,16),(0x15fcd9a031bd2f0c2ac4,14,22),(0xe8f8edd5d75818439d4,14,31),(0x706eabed32cd3ca2fa8,14,32),(0x3c4fd2b84c662a2a2cc4,14,35),(0x9408676f0a89fbeafc,14,40),(0x97718dcc0d8e0afe2e,14,43),(0x5664c1a0fec29ac8ae0,14,48),(0xd2b4c2dd08bdf6361f2,14,54),(0xc4b8847222e76b6b0c8,15,17),(0x1139a30371cb531b3fd8,15,59),(0x6e3dace2d8487a47ff0,16,33),(0x9d7cadd6598c1c66da0,16,35),(0xfbfaafbd5c1360a490,16,43),(0x2d8a6e38d76e3e89a3e,16,54),(0x3040534939994c0b71c,17,19),(0xc4b8847222e76b6b0c8,17,25),(0x51b75fb0600966a6610,17,26),(0x2f9b090a5145eed23e4,17,32),(0x164757b28c3888e308c8,17,33),(0x843d0141fcfa5e98ac,17,38),(0xdb8b099e2866bcbcd0,17,41),(0x1c33ba37947c01f71716,17,53),(0x12d037dc144605eacbb6,17,55),(0x4de55e8202a37fc484,18,43),(0x222cb90b9b0338b687e6,18,54),(0x3b582d5ce8ffdf9f9da,19,55),(0x258f474ca0bdd5cc872,21,45),(0x1ffaa0d32d7b6003b3fc,22,32),(0x83bca197b4c16939e,22,43),(0x2bffcfa60c1242751f0,22,50),(0x189b7b297dfde4701210,22,57),(0x24126fbdd5fe4b1c4db8,22,59),(0xa0eee7410aa39b1a8ae,24,53),(0x13af95bacb31838cdb40,24,57),(0xf2664784c75d620a346,25,54),(0x390209ab4c2eaa9e3a30,26,35),(0xeb9241a247539cd2e3a,26,54),(0x17e7a65c24eb01989d5c,26,55),(0x15136b4c86443da1be30,26,59),(0xab6fc8dbf8943a284c4,27,59),(0xbc6d56d24278488167c,29,29),(0x761d8260c329154d238,29,49),(0xf0b77970ebeea33d552,29,56),(0x54acebb70e43bb46c1a,30,59),(0x4efaf3bb819e521061c8,31,35),(0x78a0d0370fff3e1c9c6,31,50),(0x1118d88aebe2a348df24,31,59),(0x8c0d2845aef2cf3174,32,33),(0x9d25bab9ae49afa5b2,32,43),(0x1880aa56384ef75c49d8,32,45),(0xfaf2b8709429bbcc2dc,32,46),(0x235ecb8b36ea6cfc2aae,32,56),(0x9fb678717be6ea77cd0,33,33),(0x728ef23960fe1c484ec,33,35),(0x407f9a737baa21de84,33,43),(0x408a476fdebaa21f122,33,50),(0x832345a408e55b2baf0,33,56),(0x270409dac4358c4994aa,33,59),(0x39eed1ba34521e53e54,35,40),(0x5e943400facf9161426,35,41),(0x2dc8657abc6d5cba2be,35,43),(0x7a6e96bab08f5fb6060,38,59),(0xee0e5da66860955b6,40,43),(0x2171fcbdec39008a9ad,41,59),(0x101c6acd06f5847a91f,42,50),(0x34c5b9c999fabef5db,43,43),(0x3a5b7e576761e4bb8af,43,50),(0x6c18f2dd73a7792546,43,54),(0x14427cb61f3bddbcfb8,43,59),(0xcfabd64a162384c8352,45,49),(0x79f91a922e3e4bd97bf,45,51),(0x230c01b5fd96f4a61cfa,45,57),(0x11bfc6072d175862c227,50,56)]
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
theorem conclusion : AffineWireTree.Solves t6204 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6204

namespace W113Vega13.C08.N6206
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6206.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x44ce66bc2e347088167a,0x111021010001,[.raw 2 0x357ddfd 13 0x192f012b01261907012e020104]⟩,⟨2,0x26a2783ba6ddd2800226,0x2111001010001,[.raw 2 0x357ddfd 8 0x13202012e020104]⟩,⟨2,0x4cefc1039ccce15c886f,0x111201010001,[.raw 2 0x357ddfd 36 0x7d390293380196327d317d3003902d1b2b06281026028e1d3c1b6e1409c919012e020104]⟩,⟨2,0x19270a014e08053cb6dd,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x26ed3768ee37daafd46,0x1121001010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x21bfbf8f42807ba01b9,0x110201010001,[.raw 2 0x35fddfd 14 0x13a0132012706012e0209020106]⟩,⟨2,0x491e2c397d766261b1f5,0x110201010011,[.raw 2 0x35fddf5 25 0x193a1931012b02210a200c1d02190c1028013713012e020904]⟩,⟨2,0x559bf08f4ebe8df5cfa,0x100102110100,[.raw 2 0x37df5df 16 0x13a0138013502010801360131012e06]⟩,⟨2,0x4ad22cb996a6188d6e70,0x2100100110100,[.raw 2 0x37df5df 16 0x13a0139013502010801360131012e06]⟩,⟨2,0x3305a8db3e6472e5bba,0x100102111100,[.raw 2 0x37df55f 12 0x13a01380134020108013102]⟩,⟨2,0x1aa83ebf12d9ca61cd26,0x1200100110100,[.raw 2 0x1fdf5df 16 0x13a013901350201080136012f012e06]⟩,⟨2,0x184e77ac365aed03c478,0x1011012000011,[.raw 2 0x1d77ff5 12 0x13102013a01380134020108]⟩,⟨2,0x236a56584cb21b823df6,0x1001020110100,[.raw 2 0x1f7f5df 23 0x13502143a14360a310a2f0f2e0a27021f021706101913]⟩,⟨2,0x75652cd89f6a6f07026,0x1001010120110,[.raw 2 0x1f777d7 23 0x135020104323a193932361931192e012b192701263211]⟩,⟨2,0x74238c544ca90608b882,0x1000120111100,[.raw 2 0x1fdf55f 23 0x1933192e012b02210a2002190c180c1028013713012f02]⟩,⟨2,0xa22e1b360dc893040ac,0x1000120111110,[.raw 2 0x1fdf557 24 0x1933192e012b02210a2002190c180c100196013713013002]⟩,⟨2,0x77621328b6012101d12a,0x120100111100,[.raw 2 0x37df55f 14 0x13a01390136013501270a013102]⟩,⟨2,0x40e08d5cf4d4040c5658,0x1011210100110,[.raw 2 0x1d777d7 34 0x7d370196351931012b062a0a20641d281501a0140a10280f048d17013a0136012e06]⟩,⟨2,0x9631978132fc8b324642,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1330222040138020104]⟩,⟨2,0x5aaa826eeb536727c8f8,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x728a4cb85d9d4f734b0e,0x100101011012,[.raw 2 0x37ddd77 32 0x13a0136012e02010864394b356430192e192d062b012a141628151e1401c815]⟩,⟨2,0xc0d07bbaf368ed98c6d8,0x200101010001,[.raw 2 0x3fdddfd 12 0x13a0201390134012f020108]⟩,⟨2,0x3dab82a92dcba2a67a60,0x200101010011,[.raw 2 0x3fdddf5 12 0x13a02010401390134012f06]⟩,⟨2,0x42a955bbe4ad269ce524,0x1001021010011,[.raw 2 0x1f7ddf5 19 0x133020104013a0139013401300227020b020d]⟩,⟨2,0x30586f840b4bde64588,0x1000100111102,[.raw 2 0x1fdf55f 23 0x539053805310f2e012b021d0216041114010f13012f02]⟩,⟨2,0x63efa9246beb32c892,0x1000100111112,[.raw 2 0x1fdf557 23 0x539053805310f2e012b021d0216041132010f13013002]⟩,⟨2,0x9c77c0e5fcc36ebe9ba2,0x1011010200011,[.raw 2 0x1d77ff5 14 0x131022204013a01380134020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6206.length) := [(0x501bec731072c89b6232,3,43),(0x1aeaf422a056cd666970,11,43),(0x6b7586e4f9c82fd70b5a,12,43),(0xcd5df193c657089515c4,13,54),(0x110b820a10d33528e743e,13,57),(0xad7c72267a4a408a8128,14,14),(0x4c07b683fae5711c63d8,14,16),(0x12ad8ea787989acbd330,14,18),(0x5a49b373b861ade8a8bc,14,25),(0xc04141812067e6f4f640,14,35),(0x293a9404bbfa3b3c3ece,14,47),(0x110ec46b3feff112c634a,14,54),(0xad64ccd23f45f3a3645a,15,46),(0x23e2bba228427d5b4a78,16,16),(0x17c9f8eec507d47df9fb4,16,57),(0xcdddd8f7e082566338a8,17,17),(0x1f986a17a93cd6ca28ea4,17,58),(0x64e03bd3f2facc6df60a,18,51),(0x160fb0ad1adac247e5308,18,53),(0xc62a6440a408f41c6f88,18,54),(0x105d79369b1b401d3daa,19,51),(0x134f899ec827b9aa7a38,19,52),(0x17a94dd509b1fd41469c,20,32),(0x884747b7435c7ef029a8,20,55),(0x64d2c41217805aae31f2,20,58),(0x3fae5b777436c6ec63aa,21,48),(0xed132849b37cba8fc804,21,49),(0x1a7e397256f7768aba0,22,30),(0x4ee87713183654cbc26c,22,48),(0x1874d23b709998cf1f40c,22,51),(0x16e6577eb0381da3bd804,24,44),(0x2902881d5185ec728,24,53),(0x54b3a6e7e56506f3a1e0,26,26),(0x3ef5966270634d3ce58,26,43),(0x988f1bbd44ae5d0b3ff0,26,52),(0x410672b3393b12a672f2,26,53),(0x3369c929501a5f26486a,28,53),(0xd75f2f9ee3934876a7ea,29,51),(0x111b57e9c9bd47c66d3a0,29,58),(0x8258aeb70327f03923ec,31,35),(0x19b2d7e2446ab964fa2fa,31,48),(0x147103559369e0240cfaa,31,57),(0x1789198367a9603b481c2,32,44),(0x3b274294983cf9233086,32,56),(0x7ff4066eb92693f27e1e,33,48),(0x8246d84d25bf43a6c90,33,57),(0x4f9c537ca642f11e277c,35,38),(0x575bc8d362ff41ee3300,35,42),(0x9aeca521252dbea8a7d6,35,43),(0x6a68f02e1855184b6be2,38,46),(0x41ad7aaa35b845500f9,38,55),(0x511073c8f7d9e2e3926a,38,58),(0x1ffd2bc0ac60613cc55a,40,53),(0x44b437a08bdfb1811e2f,40,54),(0xf3bed5b2ce6b4eae5f3,41,46),(0x1815111c921963c42cb0,41,52),(0x28c2c867b23db7ff70e2,41,58),(0x2192717dc6db184de7c4,42,53),(0x28a3e7b7a7f2db1ae52,42,55),(0x11b9392fb5f624b1cc8,43,43),(0x11abaa524540e4d726ea,43,46),(0x190b50b551706d69b0fb,43,48),(0x18c4671c681937f394c3,43,51),(0x53c4e84824d3bf73d16b,43,57),(0x5ff3785110d4338196ac,43,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t6206 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6206

namespace W113Vega13.C08.N6208
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6208.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1c6a740dff0ee2fb3041f8,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x95443a507ab27a31eff8c,0x2111001010011,[.raw 2 0x357ddf5 8 0x132020104012e02]⟩,⟨2,0x6cf29fc0905264b0a55c,0x111201010001,[.raw 2 0x357ddfd 36 0x7d390293380196327d317d3003902d1b2b06281026028e1d3c1b6e1409c9190137020304]⟩,⟨2,0x323a0b80f8e09d3b716ec,0x1011012000011,[.raw 2 0x1d77ff5 11 0x13102193b012b01261907]⟩,⟨2,0x15477701c2118ca2e41d1c,0x1000120111100,[.raw 2 0x1fdf55f 25 0x14371e2e012b02210a2002190c1802100a0d28033715012f02]⟩,⟨2,0x16e0d2874e4a7f2bbca25c,0x100102111100,[.raw 2 0x37df55f 11 0x193b012b01261907013102]⟩,⟨2,0x1ca648b2296b502a31a5c,0x1010210100110,[.raw 2 0x1df77d7 33 0x3239018237373578310530032b2d271e20181d021508141e1001be19012d020304]⟩,⟨2,0xbe380766423aac54358cc,0x1012010101110,[.raw 2 0x1df7757 6 0x13a02012d02]⟩,⟨2,0xff340d326237bf07c8860,0x1001010120100,[.raw 2 0x1f777df 8 0x135020136022404]⟩,⟨2,0xb8f322232c332a20bf7ac,0x1001010210001,[.raw 2 0x1f77dfd 19 0x1330222040a3b05310420021d021602100f0d]⟩,⟨2,0x2f8bcd955c515915a06b0,0x102101010001,[.raw 2 0x37dddfd 6 0x12d02013a02]⟩,⟨2,0xaaa07bdf53b3b6bdb616c,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x24c699acb1eec2b3b6b78,0x1001021010001,[.raw 2 0x1f7ddfd 27 0x13302283b1936193528300a2c022b3227061d041b061828106417]⟩,⟨2,0x61ed9cc3ff7ed47092158,0x1010010200111,[.raw 2 0x1df7fd5 23 0xa390a370a31012b0a27142302150210040e1913012c02]⟩,⟨2,0x142cfab58ecb561876ed0,0x110120101110,[.raw 2 0x35df757 27 0x283b1936193528300a2c022b3227061d041b061828106417013302]⟩,⟨2,0x700dcb777f18fefc76ecc,0x100101210001,[.raw 2 0x37dddfd 34 0x7d3b7d3964371932019630192d642c0b2b012901962414200a1d321901fa1b013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6208.length) := [(0xbc9134d61c89e8946a848,13,16),(0x13c57eb4536455f61a79c,13,48),(0x4cdc5c7755c9af3f228520,13,50),(0xed863e8d063d1587d3e30,13,57),(0xcd11d063b9ea1e58a2f70,14,14),(0xfaa8f00234917fb876e0,14,16),(0x1b98d03125d739733ef7b0,14,47),(0x3da5ab7df2934dc97d736,15,43),(0x29eec22edee3d2d033edc4,15,46),(0x4402058ca20149b02b5eec,15,59),(0x71e728c4817431985b490,16,16),(0x1cc7121cd728e82895e688,16,50),(0x6662c656acbf36b4df9c0,17,17),(0x1071c597b3a20ab7121c8,17,43),(0x4c8aa95b4d7a69671eb670,17,44),(0x941d1da52213a0fec42b8,17,59),(0x520ffa6968d143ff275b8,18,43),(0xa96ff2eb3ce20e8d2dfc,18,50),(0x95c2a7789f7a27926f2b0,18,53),(0x75eead08bbb79844983e0,19,50),(0x240307e1dc05e1ffe06a54,19,51),(0x1a0dedd2eeb768ea4bc008,19,59),(0x457a717ac105c1811e4c8,20,20),(0x39b3a59b004e8d6731364,20,49),(0x73bf5c504dcf9d74a83cc,21,48),(0x187f57546d590d2d2d408,22,22),(0x37252bc98550f78e91598,22,25),(0x3ad9aae751388dd052880,22,26),(0x1ddaef0cb46cc68e702334,22,53),(0xaab8d025c1c4e9e69152c,22,59),(0x10af253ae60d6106f19ecc,23,53),(0x369b8ddb06ff95d947bc,24,43),(0x46143a7d7ec714c20bd7c,24,53),(0xc833d4f562120a3551728,25,29),(0x170e4844895c00769d7278,25,45),(0xfbcd0220d3fd87ee11ed4,25,53),(0x1df94f04edc9cdc6859470,25,54),(0x23f3c4ce326e323b8a940,26,26),(0x16b5f4999574f5861236e,26,43),(0x2ed1a40742b117799fe2c,26,51),(0x620f81c21314429d50944,26,52),(0x2bd63942e55ee3b856da5c,26,59),(0x989c4a7af28bfe978cb18,27,35),(0x15b872451db5f55e06a480,29,29),(0x833d48903ce3df875980,29,32),(0x2720f9e20da8b3f1813c04,29,44),(0x18bb8453667ea8ae969d20,29,49),(0x88a3a0f5ae2093bff456c,29,51),(0x18d726915b8f10a9e90c90,30,48),(0x368bcc777af069923a2218,31,35),(0x16ec70ad1ac270949fc358,31,54),(0xf9a6d61520b4ee404840,32,43),(0x10bbe4d27dc18cae006a60,32,44),(0x786c7127f8467e76593b0,32,57),(0xa7eca345652073b097050,33,54),(0x471d0e68e3db13f3e112b0,33,57),(0x13a9ca352fd7a7b428d528,33,59),(0x8be976b72861e3c570220,35,38),(0x176b790c2689130ce7a5fa,38,46),(0xf0e72b05251cc39436d6,38,48),(0x1b4e938f4eb6daeaab57a,38,59),(0xb2007f88f9726cdaf8cc8,39,39),(0x6b51f85b871558d50c6,40,43),(0x690f6808adf9d9ec224fa,40,54),(0x79fb4a351b0530e3abbc0,41,46),(0xe6cc88be89d55f8c2f12,41,48),(0x11cbe3c3fde5d4e53c4c4,41,51),(0x413807565673e7f6ac1b,42,43),(0x1a12cc168a4b003c6c838,42,46),(0xcf1dd2eae491d34f3b80,42,53),(0x6a4b7b1ec02644f52a006,42,59),(0x355dc33097e942913bf,43,43),(0x43fd9529c71da0364b251,43,46),(0x3e760985712e6b1fe8ddd,43,48),(0x170480f91ca5d5f58876b,43,53),(0x397dc73982961aad792f,43,57)]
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
theorem conclusion : AffineWireTree.Solves t6208 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6208

namespace W113Vega13.C08.N6210
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6210.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x235fb,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13c020104012c02]⟩,⟨2,0x3bb27,0x1000120111100,[.raw 2 0x1fdf55f 23 0x322e012b02210a2002190c1802100a0d28013713012f02]⟩,⟨2,0x1b279,0x110101011012,[.raw 2 0x35ddd77 16 0x136022404013c012e012d022302010a]⟩,⟨2,34168,0x111021000011,[.raw 2 0x357dff5 23 0x12f02322e012b02210a2002190c1802100a0d28013713]⟩,⟨2,0x2a743,0x1001010100102,[.raw 2 0x1f777df 16 0x13c012e012d022302010a0136022404]⟩,⟨2,35473,0x1001010120100,[.raw 2 0x1f777df 8 0x135020136022404]⟩,⟨2,27252,0x2000110101100,[.raw 2 0x3fd775f 8 0x12e020132020104]⟩,⟨2,56731,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,13883,0x1001210100100,[.raw 2 0x1f777df 12 0x13c0137012c060136022404]⟩,⟨2,21776,0x1010210101110,[.raw 2 0x1df7757 23 0x1931192e012b02210a2002190c140c1028013713012d02]⟩,⟨2,0x1b6b4,0x2111001010011,[.raw 2 0x357ddf5 8 0x132020104012e02]⟩,⟨2,23885,0x1001012010011,[.raw 2 0x1f77df5 8 0x133020104013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6210.length) := [(4595,0,0),(7414,0,1),(7540,0,2),(7451,0,3),(9160,0,4),(7480,0,5),(7497,0,6),(7552,0,7),(7458,0,8),(7571,0,9),(7530,0,10),(7375,0,11),(7433,0,12),(3876,1,1),(8598,1,2),(7673,1,3),(7010,1,4),(7704,1,5),(8043,1,6),(8240,1,7),(7680,1,8),(8089,1,9),(8346,1,10),(7973,1,11),(7803,1,12),(17554,1,43),(0x3103bc,1,51),(3291,2,2),(8577,2,3),(8454,2,4),(8615,2,5),(7751,2,6),(7528,2,7),(8605,2,8),(7925,2,9),(7126,2,10),(7989,2,11),(8459,2,12),(0x64a89,2,49),(0x13de60,2,55),(3856,3,3),(7117,3,4),(7704,3,5),(8052,3,6),(8195,3,7),(7754,3,8),(8084,3,9),(8323,3,10),(8016,3,11),(7780,3,12),(8542,3,43),(0x63ff1,3,44),(0x7f156,3,49),(0xf4c0b,3,51),(0x64518,3,54),(0x7014d,3,59),(4299,4,4),(7080,4,5),(7663,4,6),(7784,4,7),(7090,4,8),(7485,4,9),(8018,4,10),(7571,4,11),(7263,4,12),(0x2f6f39,4,46),(3870,5,5),(8087,5,6),(8135,5,7),(7736,5,8),(8021,5,9),(8319,5,10),(7971,5,11),(7787,5,12),(3969,6,6),(7867,6,7),(8091,6,8),(8036,6,9),(7839,6,10),(7966,6,11),(8032,6,12),(0x2fc18,6,49),(3998,7,7),(8075,7,8),(7869,7,9),(7726,7,10),(7969,7,11),(8087,7,12),(3902,8,8),(8003,8,9),(8357,8,10),(7979,8,11),(7753,8,12),(3876,9,9),(8073,9,10),(8004,9,11),(8014,9,12),(3751,10,10),(7855,10,11),(8179,10,12),(4164,11,11),(8166,11,12),(0x3a472c,11,35),(3979,12,12),(7101,12,43),(6598,13,43),(0x25167,13,46),(91637,13,54),(18756,14,14),(0xed626,14,35),(88208,14,48),(0x4bcda,15,46),(0x88ac1,16,54),(32388,17,50),(0xa6095,17,51),(0x67ebc,17,55),(0x1e71f,17,59),(0x4602f,19,35),(12592,20,46),(0x20c72,22,46),(0x89210,24,46),(0x313b8,26,35),(0x29489,27,46),(0x25f95,29,46),(0x2cabf,31,49),(15906,32,43),(3080,32,45),(24812,32,50),(0x200ce,32,55),(48428,32,57),(8711,33,48),(87598,33,55),(0x80e15,33,57),(0x25e803,34,46),(0xd820a,35,35),(77011,35,42),(0x2a259,35,44),(0x88562,35,48),(0x1001a3,35,52),(0xae108,35,53),(0x18abb7,35,55),(0x64ba4,35,58),(0x11315a,35,60),(0x49635,36,54),(0x39652,39,46),(365,43,43),(75719,43,44),(59903,43,51),(55817,43,59),(0x166155,44,44),(0x4e462,45,57),(75647,45,59),(0x3bf96,47,49),(0x10014a,48,49),(0x1b8e4,48,56),(833,49,51),(0xc6271,49,53),(0x87fd8,49,54),(0x85329,51,57),(0x365bd,51,58),(0x4b152,52,57),(0x74aae,54,57),(0xc63ac,55,55),(0x3a881,55,56),(0x111a4b,55,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(42717,![1,0,1,0,0,-2,0,3,-2,-3,0,4,1]),(13,![5,1,11,2,0,-21,-1,30,-21,-35,-2,40,8]),(1447,![1,17,-40,17,26,18,-6,-13,18,0,-23,-3,12]),(119,![13,11,-2,11,0,-6,4,5,-6,-40,7,13,6]),(774,![17,3,-13,3,-2,-2,-3,15,-2,-7,6,-40,-28])]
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
theorem conclusion : AffineWireTree.Solves t6210 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6210

namespace W113Vega13.C08.N6212
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6212.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2d90287dbc8bbc599d0,0x110101011012,[.raw 2 0x35ddd77 40 0x2933c7d3b7d3901963601963101962e062b01284621321f3c1d0a1003c219013d012e012d022308]⟩,⟨2,0x40be2d6271b249446f0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13d02012c02]⟩,⟨2,0x281d6fff31f91d60700,0x1001010120100,[.raw 2 0x1f777df 34 0x1350202933c7d3b7d3901963601963101962e062b01284621321f3c1d0a1003c219]⟩,⟨2,0x5c7a62663b861e043b0,0x1000120111100,[.raw 2 0x1fdf55f 27 0x193c193a19371933372e022b01260c2102190c180c0f6e17012f02]⟩,⟨2,0x4e0a28ebdcd6c79654,0x111021010011,[.raw 2 0x357ddf5 27 0x7d367d3502ac2f0c2b0226781e461d141a3218780d04d815012e02]⟩,⟨2,0x2577bcf8c83f59382bc,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x6a49020f18ce096590,0x102101010001,[.raw 2 0x37dddfd 6 0x12d02013a02]⟩,⟨2,0x556dab7d4b0f147260,0x1012010101110,[.raw 2 0x1df7757 6 0x13a02012d02]⟩,⟨2,0x184d120d42b3922e10,0x1010210101100,[.raw 2 0x1df775f 35 0x5f3b46395f3101d72e022b01282d273a200a1f0a151e14141002cf1901370136012d06]⟩,⟨2,0xa0cf97cc70db157b80,0x1010210101110,[.raw 2 0x1df7757 28 0x143c143a14374b31372e032b0e21162006192414241001a517012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6212.length) := [(0x60c21080b99b550464c,13,46),(0x10ab856aed177355bd0,13,51),(0x576b71172b97011bee0,13,54),(0x3a763e9cdc5b890a2ec,13,60),(0x2e826c957f8f763aba0,14,14),(0x1e9e4a314d03d00932c0,14,35),(0x53eb399c8219441dd40,14,50),(0xd17ad359505798ece0,14,51),(0x6fe567d05ef6abc6000,14,55),(0x7fc6f3fc238f0e434c,14,60),(0x9cb0a745f1c7207e5e0,15,46),(0x3a4767025157e5ed0c0,16,35),(0x25af8c3b6a868166d0,16,54),(0x1eed4f2061a9db80a40,16,60),(0x85c841135b5b88bf680,17,51),(0x7dca55d072dd9fe3450,17,55),(0x667395ff3a58c538320,17,59),(0x14c2a8954a1abc22f0c,17,60),(0x284962efa53233affe0,18,50),(0x4ae4be551d1602b0c20,18,54),(0xe7addfc534ae486206e,18,60),(0x4884e5a3adefb18f480,20,46),(0x22614a4a24509d9b1c0,20,49),(0x103d0b11e0647381480,21,55),(0x356b2a7fd4442effdc0,22,35),(0x2efbc6c1359b1433a8,24,43),(0x45b33c0c9524300a70,24,49),(0x4b32d5cf3b57b1f633a,24,60),(0x4d9e6f4bc5ce6d15d8,25,43),(0x71bd1d57a588b1fb6c0,26,35),(0x1489c95a8b84e0155d8,26,46),(0x1e3c8ffccddbdb35400,26,51),(0x29374c58868def3f120,26,57),(0x53c8a977fd9b3a6e620,27,49),(0x2c4e696319060787b00,29,29),(0x69f60b6f73435bd3a8,29,43),(0x25683f08924bb97d020,29,44),(0xa2a8aac789d5f6e40d4,29,46),(0x2ae4d7a80aedf728990,29,56),(0x51c80b097590f7f75e0,31,57),(0x970c6dbd330f1cc53a,31,60),(0xbc3605ca39b8f30ac0,32,33),(0x33df040a3d37d6aa20,32,43),(0x4cd210dfe2cbf390e0,32,48),(0x6ee4bc6cf37e450bfc0,32,55),(0x1a558ec529fbf29d130,32,56),(0x4019fb5dba8c307a60,33,33),(0x4b294e45a7658a7cfc0,33,57),(0x17b8a6cac9970604aa8,35,41),(0x473d844b95a1fad0f8,35,42),(0xd41ed78d78a47f30440,35,48),(0x4d6184abf2807f92488,35,59),(0x2f3929ce445368244,38,43),(0x245e4fbc7cc5ae1e738,38,46),(0x7f2ab48d9c0796af48,38,57),(0xfe392cc1e0d39e707c8,39,49),(0x7f3ec28e2709e482360,39,56),(0x90a328d6256ee2500,40,43),(0x258f304dc774b78518,40,54),(0xa2df755382c14e2192,41,46),(0x19e2427a32e1ebf4f3e,43,46),(0x29f628a8fbefa18894,43,49),(0xff02f78e13736e4b0,43,51),(0x7e145500002d0d4b74,43,55),(0xc4fa726efd794a9238,43,57),(0xd9b139e88e3b620850,43,59),(0x64e070d2e8f37f0142,43,60),(0x111c7e942b156a53a7b0,44,44),(0x4345e8b72990fabc8a8,45,53),(0x6c3f2e3aeb8dd7dc770,45,59),(0x4e626f7d0ebabf15ea7,45,60),(0x6359142b63605f3b51e,46,53),(0x67bca44088eceab2700,48,48),(0x68e09176f12c5b4fb58,48,49),(0x1da6a79cc1b4ca0b380,50,51),(0x4948aa6d1615b431978,51,53),(0x87a484a5a40d294b718,53,55),(0x10167f5ede254e34228,54,54),(0x8243279dc2627278bc8,54,57),(0x123d2e72b7216de5cb18,54,59),(0x2693c5a91500e75d58b,54,60)]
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
theorem conclusion : AffineWireTree.Solves t6212 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6212

namespace W113Vega13.C08.N6213
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6213.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x73d79d3552238f7e4a0f000,0x100102111100,[.raw 2 0x37df55f 8 0x13d020204013102]⟩,⟨2,0x23b768b0aac99714e527908,0x110201011001,[.raw 2 0x35fdd7d 40 0x2ac3d01963b01963901963601963101963002ac2e062b01280182213c1d03db17013a0137012d06]⟩,⟨2,0x244d48cbde5536e505a0390,0x111021010011,[.raw 2 0x357ddf5 27 0x7d367d3502ac2f0c2b0226781e461d141a3218780d04d815012e02]⟩,⟨2,0x41097de051e95ec773f6fb8,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x2e0d46e34087b692ce302d8,0x100102111000,[.raw 2 0x37df57f 8 0x13d020131020204]⟩,⟨2,0x93ab6cd252b704d746ffa8c,0x1000120111100,[.raw 2 0x1fdf55f 27 0x193c193a19371933372e022b01260c2102190c180c0f6e17012f02]⟩,⟨2,0x550116a3e6b2ad6fb7c50c,0x1011010200101,[.raw 2 0x1d77fdd 26 0x64394b356430192e192d062b012a141628151e1401c815013c02]⟩,⟨2,0x447a5e0316add7189249fdc,0x1011010200111,[.raw 2 0x1d77fd5 19 0x1935012b012a0a1d14160a150a104b0f013d02]⟩,⟨2,0x247f30dde434f98af0b334,0x1011012000111,[.raw 2 0x1d77fd5 8 0x131020204013d02]⟩,⟨2,0x62e93be9fc4016b0d1c7b4,0x100101211010,[.raw 2 0x37ddd77 26 0x13c0264394b356430192e192d062b012a141628151e1401c815]⟩,⟨2,0x897bb9ddf2ceb931e67d84,0x1000100111112,[.raw 2 0x1fdf557 25 0x53905381937193605310f2e012b021d021604110f15013002]⟩,⟨2,0x7fba76aaaa9fbe859b552f0,0x102101010001,[.raw 2 0x37dddfd 6 0x12d02013a02]⟩,⟨2,0x7c71501927a30d8f87f988,0x1001020111100,[.raw 2 0x1f7f55f 28 0x1340201963d019637019631019630062b0129461f3c1d3c1002c513]⟩,⟨2,0x73138e4ee58a32881edac08,0x1001010120100,[.raw 2 0x1f777df 29 0x135027d3d193c01963601963101962e062b012846213c1d3c1002c515]⟩,⟨2,0x54240f99c87e6ac0555b84,0x110101021011,[.raw 2 0x35ddf75 29 0x7d3d193c01963601963101962e062b012846213c1d3c1002c515013502]⟩,⟨2,0x3b731eb1f1657728f4cde00,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x8e10cba5fc5702e0ad6dfc,0x1010210101100,[.raw 2 0x1df775f 35 0x5f3b46395f3101d72e022b01282d273a200a1f0a151e14141002cf1901370136012d06]⟩,⟨2,0x40426efddb7486b69e2ce00,0x1011210000111,[.raw 2 0x1d77fd5 30 0x3db2e152b012a0a2101c81d0a180a1701d2140a1001d20e048d15013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6213.length) := [(0x3379945771e992441cf9f10,13,14),(0x8632635e529eb7442ebcaa8,13,50),(0xc3af6b3c988df19aff889f0,14,14),(0x2eb9ad50e2141fd04d937c8,14,16),(0x6508588cc7abf13c48a744,15,43),(0xbbc170146d37f1265d41908,15,46),(0x307bb8299650e49f5507ac8,16,33),(0x1310788473b033624dc9c44,16,43),(0x52cf286a97f41227ef3a240,16,54),(0x754ec944e7a69e9a5e8440c,16,60),(0x47b4138aa6c58590e110d8,17,17),(0x378dcab90fec88ad45ddc28,17,24),(0x77cfea8143812c1922c8818,17,45),(0xd017459fe84f4dfd91b38a8,17,57),(0x206e3819a6105fc8faef65dc,17,60),(0x3bb5dbd613b1f753c52951c,17,61),(0xc0485540d49998ef4360d0,18,43),(0x1474b5ec85544c0e7744724,18,45),(0x21e15624bc0a7efac6084ec,18,50),(0xd73304391676e047e17f60,19,43),(0x2a5803c09657ee51ca8ccf0,19,51),(0xab4001842b8c4729a4b458,20,20),(0x251fc7b8c89b2815890c964,20,55),(0xbb83a1737487ac4b4a3ca68,21,35),(0x99e787663503b787c93caf4,21,55),(0x63a99acbff10e4d3d579cf4,22,49),(0x19124409e40b18cea629b1c,22,58),(0x52f36bab965c5f680d9090,23,43),(0xe4d64db146a5f3f887e75ac,23,53),(0x39d39783b9fc9e0ca71ed8,24,24),(0x1c4e8e1e1a3caf648245fc,25,43),(0xeaad12f2ef4ea05a7d01fc8,25,58),(0x153f98722d2135279083230,25,59),(0x227aa14a372f6d84fac467c,26,26),(0x4c2535d4f352dd19bacd294,26,54),(0x13ba0ca74b232c929b274a8,26,58),(0x457bf7b87256cf2fdcda2bc,27,55),(0x6a94e3c3276645657cbc678,27,61),(0x3ef3d27a57254b62ba985bc,29,29),(0xbeb99e6e61d0bc520b5538,29,33),(0x6a95505bd3c51b00b343d64,29,45),(0x332ada78c07bef748c9bc98,29,46),(0x22ba7211950f8c4e7bb29494,29,49),(0xdd0d90ff21be949fc8e2204,29,60),(0xa133d8ae6603e64ea26e198,29,61),(0x55118020912d3261c5b6390,30,35),(0x119ef0d3d780aef891fe0848,31,35),(0x5dbba19277490dbf4f1f14c,31,57),(0xdbdb1a15681155e8c22574,32,32),(0x11254a32e46631c0ae51178,32,43),(0x5025c0772e8f78a77913574,32,48),(0x9710ddc71ad5b83dca03ef0,32,56),(0xb9e3e0ed5fd8a1a006658,33,43),(0x831f4bddf8ac6428bfe6da8,33,55),(0xe4a9e7908d770ec3fb81234,33,57),(0x939adf4ea93602366ae8ec,35,38),(0x1a1044e6cf01d5c306b04,38,43),(0x45c839cf76f90af5bb1463e,38,46),(0x222f6869f9e35bb152f3bd2,38,55),(0x16ea57c839c3ffbaeba27a,38,57),(0x1f6237f3443074117d51dc8,38,61),(0xd04bb19fc59f14b69b19e2c,39,39),(0x3e59bff1dde311937b7e0,40,43),(0x305ed0b74f0514c7a491aaa,40,54),(0x1bf54392471a2d198b90f78,41,46),(0xd13a0028edbac970428c,42,43),(0x140ab83a837039e9bcda7b6,42,46),(0x271590946f107d3302602a,42,55),(0x6d3a833f2dd37972380ad4,42,61),(0xb80fc15ee828e69155d8614,45,45),(0x773e311efcaf88df8167543,48,48),(0x10fa53d1ed56adaeaa19b97,50,50),(0xb40910c022b3cccf2c1320e,50,51)]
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
theorem conclusion : AffineWireTree.Solves t6213 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6213

namespace W113Vega13.C08.N6216
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6216.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1bb10,0x1001010120010,[.raw 2 0x1f777f7 27 0x137021938193214302d2e022b012624210a200c1f0a1c0a117817]⟩,⟨2,0x2203f,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013802]⟩,⟨2,32018,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x49502,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,45947,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1f098,0x1001020110010,[.raw 2 0x1f7f5f7 37 0x1370202933803a93205bc3008e52e282b062a1d266e2008b81f01aa1c3c1601aa1113f619]⟩,⟨2,36962,0x111001210011,[.raw 2 0x357ddf5 25 0x322f012902842328203e1d141a141614130a0d01cd13012e02]⟩,⟨2,17025,0x2111001010011,[.raw 2 0x357ddf5 8 0x132020104012e02]⟩,⟨2,27728,0x1000120111100,[.raw 2 0x1fdf55f 21 0x19374b2e012b012614210a190a180a0f6411012f02]⟩,⟨2,15289,0x1010210100110,[.raw 2 0x1df77d7 23 0x5370a36053102210220021d021602100a11012d020304]⟩,⟨2,63827,0x1010210101100,[.raw 2 0x1df775f 10 0x12e020a04012d020104]⟩,⟨2,55497,0x1010210101110,[.raw 2 0x1df7757 23 0x5370531052e0a24022102200216021402100f13012d02]⟩,⟨2,25540,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x133020127020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6216.length) := [(3889,0,0),(7701,0,1),(7748,0,2),(7486,0,3),(7690,0,4),(7350,0,5),(7542,0,6),(7521,0,7),(7210,0,8),(7542,0,9),(7849,0,10),(7678,0,11),(7655,0,12),(3881,1,1),(7972,1,2),(7588,1,3),(7515,1,4),(7360,1,5),(7345,1,6),(7699,1,7),(7128,1,8),(7445,1,9),(7899,1,10),(7528,1,11),(7817,1,12),(0x498b1,1,16),(0x1542af,1,50),(4421,2,2),(7606,2,3),(7390,2,4),(7101,2,5),(6920,2,6),(7975,2,7),(6339,2,8),(7194,2,9),(8575,2,10),(7464,2,11),(8341,2,12),(0x1ae484,2,49),(3778,3,3),(7454,3,4),(7603,3,5),(7545,3,6),(7621,3,7),(7580,3,8),(7586,3,9),(7573,3,10),(7524,3,11),(7631,3,12),(0x27e188,3,18),(97770,3,19),(0x35e45,3,34),(0x1bec77,3,35),(23106,3,41),(0x317d11,3,48),(0x89106,3,55),(3874,4,4),(7521,4,5),(7682,4,6),(7421,4,7),(7581,4,8),(7624,4,9),(7487,4,10),(7644,4,11),(7487,4,12),(3911,5,5),(7810,5,6),(7479,5,7),(8123,5,8),(7738,5,9),(7145,5,10),(7584,5,11),(7305,5,12),(3985,6,6),(7299,6,7),(8156,6,8),(7752,6,9),(6895,6,10),(7736,6,11),(7347,6,12),(3894,7,7),(7215,7,8),(7475,7,9),(7954,7,10),(7413,7,11),(7730,7,12),(4447,8,8),(7966,8,9),(6513,8,10),(7610,8,11),(6857,8,12),(3830,9,9),(7231,9,10),(7532,9,11),(7325,9,12),(4305,10,10),(7197,10,11),(7850,10,12),(3939,11,11),(7875,11,12),(90890,11,49),(4231,12,12),(30560,12,43),(0x1ad5b,13,46),(0x43f1b,13,55),(84771,14,55),(0x63d29,15,46),(26298,16,35),(0x18c8d,16,46),(0x28d24,16,47),(268,17,43),(0x4f914,17,54),(0x3e5ba,17,55),(9468,18,43),(44315,18,46),(0x1cb57,18,55),(0x23285,19,46),(13628,20,43),(0x3a734,21,54),(4973,22,46),(0x38437,22,54),(88935,22,55),(0x2432d,23,55),(3945,24,35),(0x26c10,24,54),(20409,25,46),(33838,25,55),(0x4503c,26,55),(0xa7da8,29,35),(55976,29,43),(0xb621a,29,48),(26063,31,49),(0x47ac9,31,50),(40337,32,48),(0x73af1,32,56),(0x88e3d,33,35),(0x53c3e,33,50),(26247,34,43),(0x2ac2e,35,43),(0x40b75,35,45),(0x382327,35,46),(0x4d04de,35,48),(0x4268cf,35,50),(0x1c45df,35,55),(0x8c6dc,35,56),(0x170fbc,36,48),(1999,38,54),(58679,39,49),(6322,39,50),(8317,43,44),(0x25e19,43,46),(44208,43,50),(0x30c00,45,49),(0x28be1d,45,50),(0x18e831,46,48),(0x72e0c,47,49),(0x3daf9,48,48),(0x4b8e9,49,53),(0x232241,49,56),(0x7ed26,50,51),(0x95e15,50,54),(71829,51,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(26236,![1,1,3,0,-1,0,3,-3,0,3,-4,0,3]),(5869,![2,-1,-4,0,-2,3,2,-1,3,2,-2,-3,-3]),(39699,![0,1,-4,0,-2,2,1,1,2,-1,-2,2,-1]),(2441,![1,-2,0,0,2,1,3,-3,1,1,-4,-1,2]),(53,![8,7,-5,0,2,-3,21,-12,8,-6,-40,35,40]),(2032,![9,12,38,0,-1,-16,-15,8,-40,-12,24,7,33]),(3112,![7,12,29,0,-4,-12,-24,16,-29,-8,40,-25,-7])]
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
theorem conclusion : AffineWireTree.Solves t6216 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6216

namespace W113Vega13.C08.N6217
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6217.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xbad4159c8b66e6ad03b0c,0x101201010001,[.raw 2 0x377ddfd 29 0x12d021438143714362d31192e012b12210a2002190816141414105f19]⟩,⟨2,0xc8b17e23e868537244aba,0x100102111100,[.raw 2 0x37df55f 8 0x138020204013102]⟩,⟨2,0x910b8ccc00fb89bc1440a,0x110201011011,[.raw 2 0x35fdd75 38 0x4bf38323704bf31162b0228028e210a1f01e61d0a160a1201e61008cc0309b0190136020904]⟩,⟨2,0x6552f2689054027c03b6c,0x1001010120100,[.raw 2 0x1f777df 36 0x1350204bf38323704bf31162b0228028e210a1f01e61d0a160a1201e61008cc0309b019]⟩,⟨2,0x2ceef0923885ebe5a8236,0x101201010011,[.raw 2 0x377ddf5 10 0x12d020104012e020a04]⟩,⟨2,0x120efaacb9b3ff6526b778,0x1011010200111,[.raw 2 0x1d77fd5 19 0x1935012b012a0a1d14160a150a104b0f013802]⟩,⟨2,0x15a832b603326a41378a2,0x1011010200011,[.raw 2 0x1d77ff5 10 0x1310222040138020204]⟩,⟨2,0xf9b99ebb362932f2d0d8,0x1011012000111,[.raw 2 0x1d77fd5 8 0x131020204013802]⟩,⟨2,0x22b10797f82f5d5564c60,0x111021010011,[.raw 2 0x357ddf5 23 0x19374b2f022b02260a210a1e0a1d0a1a0a0d6413012e02]⟩,⟨2,0x14c63f502c75545ed325c,0x2111001010011,[.raw 2 0x357ddf5 8 0x132020104012e02]⟩,⟨2,0x9adf0c95bdafa41334f6c,0x100102111000,[.raw 2 0x37df57f 8 0x138020131020204]⟩,⟨2,0x37f26715149528311d282,0x1001010121010,[.raw 2 0x1f77777 26 0x137020304019636019632072b012a012646213c203c1b02c511]⟩,⟨2,0x5cfb1d99801e450f91c60,0x1001020111010,[.raw 2 0x1f7f577 25 0x137020304323619321930022b012a01260a201e1f0a1b6413]⟩,⟨2,0x60249715caa387b164cb6,0x1000120111100,[.raw 2 0x1fdf55f 21 0x19374b2e012b012614210a190a180a0f6411012f02]⟩,⟨2,0x51166ceb2bee2a740d8cc,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x16b69bfa41373f53d98fa,0x1010010101112,[.raw 2 0x1df7757 27 0x5382d312d2e022b502312210220021916161410020e5f17012d02]⟩,⟨2,0x107d709582ce0886d6646,0x110121000101,[.raw 2 0x35ddfdd 25 0x323619321930022b012a01260a201e1f0a1b64130137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6217.length) := [(0x19b1f2bc741bf2577a2a34,3,15),(0xab1a04374e8ff617f20b6,3,40),(0x574563b4c6de9a437ab24,3,42),(0xa146b0738270e421adf20,12,14),(0x7c208596a01baace8c2b0,12,16),(0xe254ab7fc6681a0662dfc,13,14),(0x127c76903f133d9e8f206,13,43),(0x4f6fe3c984c520a2ddbe8,14,14),(0xae797d91b7727211ab72c,14,16),(0x6866305aa72faa669955c,14,33),(0xf790c08f62e084429de80,14,49),(0x9b89f7562063d7c2a0b86,14,51),(0xd8ffe807dc9865466556,14,56),(0x23d44bd1fe996819d81808,15,46),(0x5100c6b2371f82e7ac676,15,56),(0x18f4a17b87112a240f01c,16,16),(0x15684155d5c6d39cc465f0,16,33),(0x5bc55893dcaa82b97c1c,16,43),(0x3d41ef620aa53be4168fa,16,46),(0xa39e11a8b64ba9f87f1fc,17,17),(0x6099004af48b02867d1a,17,43),(0x125e3b40b5a237374792dc,17,45),(0x271ce4aee0772c9192607a,17,56),(0x1f9cb6a357d2a115f8a32,18,43),(0x7855a2ff62adc0f34bb92,18,45),(0x582a99c0a155c4be61452,18,50),(0x779d25de17b1f5c5cac,19,43),(0xa2b56834b14d328de1e2,19,50),(0x7d4eb9c5a8bf84801966,20,43),(0x9d8eab6bd3bb482053bde,20,55),(0x250d162d2eb6d6f8d8e94,21,29),(0x2f2d51f0e12650a4ee3e28,21,54),(0x4d6c3c6efde45e945f2a0,22,30),(0x1740effa044a6e250a142,22,43),(0x19ab02ff39eba50097d06,22,56),(0x19f4863537fdcf85caab8,23,29),(0x7cc72769a355d2b44b08c,23,34),(0x5100c6b2371f82e7ac676,23,45),(0xe77cf0961e52799671b8,23,48),(0x5affe0de13d8249a144c8,23,55),(0x92236cb6269440d15208,24,55),(0x16cb4609909ac4eb5476dc,24,56),(0x4c8811d4b1f2fd00ad310,25,50),(0x1a6746ee44c9b4a2e54b94,26,55),(0x10df7515a8e1b28d190d8,28,43),(0x17377010e150c0b17fe734,28,48),(0x5e48362738836003a1eb4,29,29),(0x3caa3968d5fee76b9a78,29,32),(0x45c9ded181bd4ef5680fcc,29,49),(0x158fe33b8fd2c6fe9af02e,29,54),(0x237d6a5e4d0313f429e8e,30,54),(0xcd6c937819e57a54dd068,31,35),(0x6e08ba99aade207e8e966,31,50),(0x1d378ac7162cf14d8e652,31,53),(0x7533194ff84765b41fc3c,32,32),(0x14843801cd00ddcdc21366,32,39),(0xf56f09f4d43f7a7f5a24,32,43),(0x9fdd12baee480ec553d4a,32,48),(0x17518b00619d8b10b02fdc,33,34),(0x7089f8a41bcde2593fe4,33,43),(0x13bde2ae7b3aaf9aae8794,33,50),(0x2b2d91972d436ec206748,35,38),(0x3d1484bbdac9b74e55532,38,46),(0x21e22bf54905eb04acd01,38,54),(0x14acf6840cca63c61ab70,38,55),(0x1975797050c8c95581451,38,56),(0x885b27cf0e8777cd9d43,40,48),(0x36395295bf5c7713a2e42,40,55),(0x12c080976c707be03a96b,42,49),(0x9243af94a37483863ea,43,43),(0x13a3f0d5fe88adf7bca1b,43,50),(0xc2b7ad70c16399095fa9f,44,45),(0x812f27952dfc5a9a2b98a,45,45),(0x143b5cf38de901d3d4d8c,48,48),(0x18d45cde2718b04c5e3c2e,49,53)]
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
theorem conclusion : AffineWireTree.Solves t6217 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6217

namespace W113Vega13.C08.N6223
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6223
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6223.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xdf8b9d1cc726af74dac,0x11021000011,[.raw 2 0x3d7dff5 26 0x13c02643905365a2e042b2a1f021a02172a1102102a0f01cd15]⟩,⟨2,0xd4b333d0769b9b5340,0x11021001011,[.raw 2 0x3d7df75 35 0x13c02030405d53906d2367d2d182b072a072678213220781f781101aa0f320e08fe19]⟩,⟨2,0x6def38f217c542858c0,0x1012010000101,[.raw 2 0x1df7fdd 8 0x13a02012c020104]⟩,⟨2,0x7d4a1a6fd03e1d33928,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x654d132d8235bb99514,0x1100100110102,[.raw 2 0x17df5df 31 0x53b05370f36012b0a230a220221021d021306110410020e1419013c020304]⟩,⟨2,0x68fd6369989bf82a408,0x1100100111102,[.raw 2 0x17df55f 30 0x1e3b55370a36232e082b1e231e22101a121304122e11321001aa19013c02]⟩,⟨2,0xcc742b6343d1091898c,0x111201010001,[.raw 2 0x357ddfd 31 0x1af3a643701af2d082b042a07280c261e2002841d281c079d15012e020104]⟩,⟨2,0xe37ed226b5537887c8,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x85160b3338c8e1aab9c,0x1101021010001,[.raw 2 0x177ddfd 10 0x1390137013306012702]⟩,⟨2,0x71e8c68408670267a4,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x76c43e16c7195a0eb1c,0x1001010110002,[.raw 2 0x1f775ff 40 0x2933c04a63b03db3619357d3201c82c242b062807b6236e1901f0181e143c1209e21b0137020104]⟩,⟨2,0x13aae10b3a364d191dc,0x1001010110012,[.raw 2 0x1f775f7 39 0x2933c4b3b06873902932e302b032a4b271e1a01c8191e17018c1601aa14018c130da41b013702]⟩,⟨2,0x41def6885e30e7785a8,0x1001010110210,[.raw 2 0x1f775f7 8 0x135020104013702]⟩,⟨2,0xfe63a82bb6741df950,0x121111100,[.raw 2 0x3fdd55f 29 0x413c14392d3519336e2e2d2c012b242112200c1e0a1902185f19013b02]⟩,⟨2,0x411c565b6e9e7c8f67c,0x1010210100100,[.raw 2 0x1df77df 30 0x7d3b193a02ac36019631062b012978203c140a1002c513012d0203020106]⟩,⟨2,0x66dc8b42560084ef0c4,0x1010210101100,[.raw 2 0x1df775f 28 0x643b193a01963102932e062b01286e203c14141002c513012d020104]⟩,⟨2,0x4331d9b04f81baf9fe4,0x102101111010,[.raw 2 0x37dd577 8 0x12c020104013a02]⟩,⟨2,0x5c1adfb0c6f280de468,0x1010010200111,[.raw 2 0x1df7fd5 25 0xa381e361431012b3c230821041d041602150a102d15012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6223.length) := [(0x284c3939ab8b0e675be8,1,17),(0x16bf8994bf149508b418,1,19),(0x2ca0f0fce2d91fdaaac,1,42),(0x5878d32cfaac06a6a6c,3,40),(0x163c64da06471a59ee0,3,41),(0x1509b9c026f9a3fa0d00,12,17),(0x10e33e9235834e56d850,12,26),(0x154f8176146acdff85a4,13,55),(0x1fa815fe38b0ca9fe964,14,50),(0x119419d1aaa34031a50,14,56),(0x184f3625ff3f16a8425c,15,46),(0x558fa0d2d98fc9736b4,15,59),(0x6a23ceaf09cc894773c,16,16),(0x167b7dbd8557b1f573e,16,43),(0x331d88a0d3e13390b70,16,59),(0xd8146e382b8a1deb88c,17,17),(0x1e7eb8f099430947a78,17,25),(0x1650a65ef2b3a199350,17,43),(0x6bec7dc4f1e6b8a2ab8,17,46),(0xf95eb46ae803aed7ac,17,51),(0x1ae44918a0be512cb738,17,57),(0x1ba774bb9e35cf7364,18,43),(0x8e5b1745a482102f328,18,45),(0xf0d95305b2c7b1e78c,19,43),(0xae0d18867651302b488,19,51),(0x1868009a0a5010799e08,20,35),(0xf4f812f97636b868e34,20,54),(0x231ae708a4043d27354,21,54),(0xe7de3f6d0f8b3113da,22,43),(0x15957ca853a666326d30,22,46),(0x1f8b769037f8c0c9390,22,51),(0x1b9d2b9f90eeebbf2590,22,54),(0x121ccc0d9728e4dc63e0,26,50),(0x10c37157673478b378,28,54),(0x66bda4615006da6fe68,29,35),(0x1728a4041452f76ee6f0,29,45),(0xb5973f6ba9dc4894608,29,46),(0x1409b583b5e43c197e7c,29,54),(0x1ba89f65579aac64264,29,57),(0xcece94e13e44f7c5114,29,60),(0x3572b46f52a8dd348740,31,59),(0x1345f3e68a3d41aafbb8,32,33),(0x1191beecb59cbb8c468,32,43),(0x3800d330f97b10bdc7cc,32,54),(0x2917c90edf0c3f21c594,32,55),(0x3aafcb1def0829c559ec,32,59),(0x7355e20955a2dac4478,33,33),(0x11ba62bbdeca0ac5036c,33,58),(0x796dae46af6e90b6ca8,33,59),(0x9e15a45394ba868e590,34,43),(0x3327492785e8df3c9da8,34,57),(0x86d1215a6772812ca7c,35,38),(0x284c83607d6779d4b8c,35,41),(0x7317da817468c0976efc,35,49),(0xd9c79f11e5f7c1e956,38,46),(0x578bdfd0640b187d378,38,54),(0x394df48af4faeed463,40,43),(0x13132d9a8344d9b64f6,41,46),(0x12606f9da78d578a06,42,43),(0x3e1f62deeb4ba65ac7c,42,54),(0x4627e7ecd5ee309ced2,43,50),(0x8a42c0aeda920f1ae6,43,53),(0x19b46cde46a82271a05,43,54),(0x2acb0cd008ce3f04397,43,57),(0x5cad501c416a5c572d3e,44,44),(0x2baa601eb98c897c6a7c,44,45),(0x19673e240702646ba62,44,57),(0x12c7052c546fe9c1fb16,44,59),(0x1ba9c55881a9ecd3a626,46,59),(0x9d0d63a2181764139e78,50,60),(0x811e5a9130a5e96852e,52,56),(0x3079c317526ad98c5ce2,56,56),(0x3925e29cad2115cf8e3a,57,59),(0x33e91e1568c66b091c4f,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t6223 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6223

namespace W113Vega13.C08.N6224
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6224.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2b349,0x2100100111100,[.raw 2 0x37df55f 6 0x13c02013102]⟩,⟨2,13945,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13102013c02]⟩,⟨2,0x1eed5,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13c02012f02]⟩,⟨2,53890,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x2d638,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x197d1,0x2111001010011,[.raw 2 0x357ddf5 8 0x132020104012e02]⟩,⟨2,2929,0x111201011011,[.raw 2 0x357dd75 29 0x322c01281e210a1f3e1d0a1a0a1614140a12140d01d20301cd17013602]⟩,⟨2,24348,0x2111001011011,[.raw 2 0x357dd75 10 0x1320203020106013602]⟩,⟨2,0x224ca,0x1001010110002,[.raw 2 0x1f775ff 34 0x2c53b643a0293367d3302932c182b042804a62350193c18461405ee170137020104]⟩,⟨2,18791,0x1001010110012,[.raw 2 0x1f775f7 37 0x2f73b02f7397d2e4b2d322c252b022a7d27039022641a02fc1901c81432130da41b013702]⟩,⟨2,30745,0x1001010110210,[.raw 2 0x1f775f7 8 0x135020104013702]⟩,⟨2,5195,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,78856,0x1010210100110,[.raw 2 0x1df77d7 29 0x5390a382d361e31012b0a230e20061d08140a103c013717012d020304]⟩,⟨2,12412,0x101201011011,[.raw 2 0x377dd75 30 0x12d02030201067d3b193a02ac36019631062b012978203c140a1002c513]⟩,⟨2,898,0x1010010200101,[.raw 2 0x1df7fdd 41 0x323b02933a01c83705a3364b3203db314b30212b032a07b62301a0206e1601aa1008811b012c020104]⟩,⟨2,23543,0x1010010200111,[.raw 2 0x1df7fd5 25 0xa381e361431012b3c230821041d041602150a102d15012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6224.length) := [(4860,0,0),(9949,0,1),(10214,0,2),(10107,0,3),(9980,0,4),(10255,0,5),(10014,0,6),(9816,0,7),(10188,0,8),(10082,0,9),(10310,0,10),(9772,0,11),(9667,0,12),(5060,1,1),(9984,1,2),(9955,1,3),(9836,1,4),(10005,1,5),(10082,1,6),(10039,1,7),(10043,1,8),(10098,1,9),(10085,1,10),(10090,1,11),(10028,1,12),(0x1bae19,1,20),(0x399c6,1,28),(72069,1,29),(0x1b9e5,1,32),(0x1a61aa,1,35),(72807,1,41),(0x106a17,1,50),(0x28fa9,1,57),(0x24cf89,1,60),(5132,2,2),(9982,2,3),(9500,2,4),(9272,2,5),(9992,2,6),(10146,2,7),(10431,2,8),(10374,2,9),(10440,2,10),(9704,2,11),(9869,2,12),(0x8bb8f,2,49),(4980,3,3),(10109,3,4),(9953,3,5),(9933,3,6),(9973,3,7),(9967,3,8),(9979,3,9),(10010,3,10),(9968,3,11),(9982,3,12),(974,3,15),(19978,3,19),(0x42a73,3,25),(8115,3,41),(12984,3,43),(0x78c2f,3,50),(0xcbff8,3,51),(0x73678,3,57),(5226,4,4),(10346,4,5),(10256,4,6),(10066,4,7),(9939,4,8),(9694,4,9),(9046,4,10),(10456,4,11),(10259,4,12),(5018,5,5),(10581,5,6),(10288,5,7),(9967,5,8),(9512,5,9),(9065,5,10),(10273,5,11),(10371,5,12),(5552,6,6),(9762,6,7),(9694,6,8),(8756,6,9),(10656,6,10),(9332,6,11),(9645,6,12),(4886,7,7),(9979,7,8),(10328,7,9),(10250,7,10),(9774,7,11),(9827,7,12),(4725,8,8),(9911,8,9),(10368,8,10),(9986,8,11),(10216,8,12),(4687,9,9),(10406,9,10),(11560,9,11),(9861,9,12),(5414,10,10),(9062,10,11),(10011,10,12),(5117,11,11),(10419,11,12),(4824,12,12),(0x344f8a,12,35),(0x4eb793,12,46),(0x48508,13,35),(1857,16,43),(6984,18,43),(7587,20,43),(0x629e2,20,54),(0xc24c3,24,35),(0x3dc22,29,35),(586,29,43),(0x27582,29,47),(0x18dd9a,29,51),(0x223bc,29,53),(0x35696,32,55),(0x4a6c0,32,59),(0x5d3cf,33,59),(74021,34,43),(41971,35,46),(0x192b70,35,49),(0x5540a6,35,51),(0x9f93f,35,54),(0x7eb69,35,57),(0x28886,35,59),(54860,36,43),(0xdbeee,39,55),(71667,43,44),(0x1f82b,43,46),(60417,43,49),(54169,43,50),(418,43,59),(46035,43,60),(0x1599a0,44,44),(0x1fab9e,44,46),(73270,44,54),(0xedbed,44,60),(0x80c71,45,57),(0xd3cfe,45,60),(0xad653,46,49),(0x1c6122,46,52),(0x13da60,46,53),(0x602dd,46,54),(0x9794b,46,57),(898,49,51),(0x196762,49,52),(0x265a2,49,56),(0x2608e,51,55),(0x9245a,52,59),(0x5f166,54,54),(37174,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35734,![0,0,1,0,0,1,0,-2,0,4,-1,-2,1]),(1378,![0,0,37,0,9,-20,18,-14,-18,-12,-12,22,40]),(400,![6,0,4,0,-5,3,40,-2,-5,-19,17,-39,-2]),(347,![11,0,24,0,-32,-40,-15,11,13,10,32,-3,-5]),(1147,![7,0,6,0,-10,-18,-20,13,1,-37,14,40,-7]),(42471,![1,0,1,0,-2,-1,0,2,0,0,4,-4,-4]),(3416,![18,0,-6,0,-22,-40,18,21,15,12,-13,-6,16]),(147,![17,0,15,0,2,1,9,2,-40,-16,2,-10,27])]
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
theorem conclusion : AffineWireTree.Solves t6224 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6224

namespace W113Vega13.C08.N6225
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6225
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6225.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x33dd7,0x100102111100,[.raw 2 0x37df55f 8 0x13b020b04013102]⟩,⟨2,15777,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x29f72,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,10829,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13802013b020b04]⟩,⟨2,13436,0x1000120110100,[.raw 2 0x1fdf5df 34 0x1963b4b3902de363235062b012928210a1d14181e141e0f3c0d039019012f020304]⟩,⟨2,34082,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,24652,0x2000110101100,[.raw 2 0x3fd775f 8 0x12e020132020104]⟩,⟨2,4479,0x101201010001,[.raw 2 0x377ddfd 26 0x12d027d3b7d31052b042102190217021536146810020f028915]⟩,⟨2,57191,0x101201010011,[.raw 2 0x377ddf5 12 0x12d0201040132012e012706]⟩,⟨2,68165,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,39812,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,89885,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3401962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,36859,0x1010210101110,[.raw 2 0x1df7757 26 0x7d3b7d31052b042102190217021536146810020f028915012d02]⟩,⟨2,51568,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013802]⟩,⟨2,0x293e8,0x1001010110002,[.raw 2 0x1f775ff 30 0x283a4139463605333c310f2e552c062b012828231416019b170137020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6225.length) := [(2701,0,0),(5445,0,1),(5424,0,2),(5510,0,3),(5261,0,4),(5601,0,5),(5319,0,6),(5445,0,7),(5581,0,8),(5702,0,9),(5454,0,10),(5179,0,11),(5441,0,12),(2724,1,1),(5348,1,2),(5415,1,3),(5433,1,4),(5444,1,5),(5437,1,6),(5423,1,7),(5453,1,8),(5417,1,9),(5495,1,10),(5449,1,11),(5306,1,12),(0x25df7,1,17),(0xb80b8,1,24),(36748,1,29),(0xce283,1,33),(0x21a0ce,1,57),(0xf00b8,1,58),(3025,2,2),(5421,2,3),(5831,2,4),(5007,2,5),(5711,2,6),(5279,2,7),(5173,2,8),(5412,2,9),(4866,2,10),(5965,2,11),(5923,2,12),(2706,3,3),(5553,3,4),(5420,3,5),(5412,3,6),(5391,3,7),(5422,3,8),(5403,3,9),(5412,3,10),(0x6665b2,3,11),(5362,3,12),(0x817c4,3,16),(0x3ff27,3,18),(52547,3,26),(5552,3,28),(0x49521,3,33),(0x24101,3,43),(0x3007bc,3,44),(0x209eef,3,45),(0xd4ca8,3,57),(2733,4,4),(5225,4,5),(5664,4,6),(5516,4,7),(5335,4,8),(5279,4,9),(5199,4,10),(5794,4,11),(5996,4,12),(2945,5,5),(5062,5,6),(5331,5,7),(5680,5,8),(5895,5,9),(5755,5,10),(4774,5,11),(4779,5,12),(2959,6,6),(5394,6,7),(5274,6,8),(5353,6,9),(5011,6,10),(5876,6,11),(6056,6,12),(2821,7,7),(5331,7,8),(4717,7,9),(5755,7,10),(5752,7,11),(5292,7,12),(2790,8,8),(5863,8,9),(5535,8,10),(4998,8,11),(5113,8,12),(3719,9,9),(4824,9,10),(4231,9,11),(5237,9,12),(3127,10,10),(5345,10,11),(4705,10,12),(3337,11,11),(6076,11,12),(0x14fd0a,11,46),(3183,12,12),(0x9d2a4,12,45),(92327,15,46),(98221,16,48),(38104,17,59),(11425,18,43),(14146,18,45),(0x18daf,18,46),(0x56edc,18,57),(8779,20,43),(0xe5bab,24,35),(0x4ce68,24,46),(0x18e28,24,54),(13074,25,54),(28330,26,46),(0x1f522,28,46),(0x4e9a5,29,35),(33292,29,43),(0x3e329,29,45),(0x33bfa,29,47),(0xcc4c1,29,57),(0x412fd,29,59),(27503,32,55),(0x25cd1,33,35),(0x4a235,33,55),(42899,34,43),(0x126b23,34,46),(0x2c6510,34,59),(0x1e371,35,43),(0xb4b9c,35,48),(0x97171,35,51),(0x3c3cfa,35,57),(0x8caa7,35,59),(0x29797,36,55),(19197,43,44),(65582,43,46),(20934,43,49),(54014,43,50),(2249,43,55),(2968,43,58),(0x3abae,44,45),(0x3ae95,44,46),(0xbb73a,44,59),(0xb5fc6,45,45),(0x74122,45,50),(0x4042b,45,57),(0x60e48,46,52),(0xe2724,46,57),(0x52f2a,48,49),(76297,48,55),(48828,54,54),(0x8a925,55,57),(0x8c17e,55,59),(0x1ae2a,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(536,![6,0,-1,0,-8,14,-11,-13,10,40,-4,-27,-15]),(359,![7,0,40,0,5,-10,8,-33,-5,17,-23,14,36]),(780,![5,0,40,0,-7,-2,-32,-10,-8,-11,33,8,-25]),(95362,![0,0,3,0,1,-1,-2,1,-2,-4,2,4,-1]),(169,![4,-1,-33,0,-5,13,16,-9,15,38,-16,-40,10]),(468,![3,3,-32,0,-16,21,-23,14,9,-18,40,-17,-40])]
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
theorem conclusion : AffineWireTree.Solves t6225 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6225

namespace W113Vega13.C08.N6226
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6226.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,32352,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3401962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,44784,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x18a5e,0x2111001010011,[.raw 2 0x357ddf5 8 0x132020104012e02]⟩,⟨2,60560,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,56155,0x2111001011011,[.raw 2 0x357dd75 10 0x1320203020106013602]⟩,⟨2,0x320b2,0x100102111100,[.raw 2 0x37df55f 10 0x13a0137013506013102]⟩,⟨2,68534,0x101201010001,[.raw 2 0x377ddfd 23 0x12d021931192e012b02210a2002190c140c1028013713]⟩,⟨2,23062,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13802013a0137013506]⟩,⟨2,0x2f9bf,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x25a47,0x1000120111100,[.raw 2 0x1fdf55f 27 0xa3a0a351933192e012b062106200219081804140c103717012f02]⟩,⟨2,36612,0x100101111200,[.raw 2 0x37dd57f 10 0x13a0137013506013802]⟩,⟨2,22816,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6226.length) := [(38127,0,0),(75504,0,1),(75528,0,2),(74993,0,3),(76274,0,4),(74926,0,5),(74886,0,6),(75227,0,7),(74925,0,8),(74761,0,9),(75249,0,10),(75185,0,11),(75113,0,12),(37646,1,1),(75306,1,2),(75421,1,3),(75542,1,4),(75386,1,5),(75482,1,6),(75407,1,7),(75395,1,8),(75457,1,9),(75337,1,10),(75477,1,11),(75521,1,12),(0x129714,1,45),(0xaaf11,1,51),(0x3e1e4,1,57),(37681,2,2),(75405,2,3),(75654,2,4),(75280,2,5),(75468,2,6),(75371,2,7),(75355,2,8),(75405,2,9),(75221,2,10),(75621,2,11),(75701,2,12),(37804,3,3),(75051,3,4),(75587,3,5),(75603,3,6),(75524,3,7),(75608,3,8),(75564,3,9),(75492,3,10),(75596,3,11),(75548,3,12),(0xba778,3,24),(0x164a16,3,44),(0x81de4,3,45),(0xef7f6,3,50),(0x6037e,3,51),(0x220f0e,3,57),(38122,4,4),(75094,4,5),(74916,4,6),(74919,4,7),(75131,4,8),(75175,4,9),(75029,4,10),(74923,4,11),(75143,4,12),(37651,5,5),(75490,5,6),(76024,5,7),(75330,5,8),(74846,5,9),(75801,5,10),(76067,5,11),(75628,5,12),(37815,6,6),(75635,6,7),(75543,6,8),(75529,6,9),(75543,6,10),(75757,6,11),(75725,6,12),(37566,7,7),(75853,7,8),(76290,7,9),(75488,7,10),(74694,7,11),(75002,7,12),(37698,8,8),(75037,8,9),(75634,8,10),(76040,8,11),(75723,8,12),(37234,9,9),(75668,9,10),(76852,9,11),(76338,9,12),(37879,10,10),(75014,10,11),(74924,10,12),(37330,11,11),(75374,11,12),(37980,12,12),(2145,12,43),(32180,13,49),(15477,15,43),(0x638ca,15,58),(0x389c4,16,33),(41802,16,49),(0x3015e,16,55),(0x1f6f5,17,45),(5583,17,57),(18162,17,58),(22899,18,43),(6309,19,43),(0x262e7,19,58),(17594,20,43),(0x80960,20,54),(41932,20,58),(1552,23,43),(0x4921d,23,58),(7556,24,43),(0x86013,24,46),(0x45047,24,58),(59854,27,58),(52632,29,46),(18663,29,49),(0x516bd,29,51),(47527,29,54),(0x50458,29,56),(0x70043,29,58),(967,30,58),(65493,31,58),(7442,32,43),(29563,32,54),(7874,32,55),(0xe2d65,33,35),(94885,33,48),(0x64091,33,55),(2503,34,43),(0x64eec,34,51),(0x24d1e,35,48),(0x3ab00,35,53),(0x1471e7,35,57),(0x1ecc4,37,58),(0x4ab97,39,55),(1530,40,43),(325,43,43),(7840,43,54),(0xc229c,44,58),(0x5edfd,45,45),(0x129122,45,51),(0x52373,45,52),(0x2726f,45,57),(0x4ce1d,46,50),(0xc39e6,46,52),(0x29541,46,53),(0x5c93a,46,57),(0x6787c,47,50),(0x74202,48,49),(0x4a989,48,55),(0x21706,48,56),(0x4cc66,49,49),(62405,49,50),(0xa65ac,49,57),(0xb45ce,50,51),(32692,50,56),(0x2474b,51,56),(0x77406,53,54),(0x3534f,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1486,![6,1,4,0,-6,20,4,-25,16,40,-10,-36,-15]),(45861,![0,1,2,0,1,-1,0,-2,0,2,-3,2,4]),(900,![0,5,16,0,11,-12,5,-17,-1,18,-31,18,40])]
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
theorem conclusion : AffineWireTree.Solves t6226 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6226

namespace W113Vega13.C08.N6228
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6228
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6228.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x101cfe62019c6ef48d37dae,0x1101002010011,[.raw 2 0x177fdf5 29 0x13a022339053505330a311430192e052c282701260c20081e0c195019]⟩,⟨2,0x6f2bc53028a3711bafd3296,0x1101001010012,[.raw 2 0x177ddf7 30 0x13a0232377d363230192e062b01287d270a201e1f281c0a18321601fa19]⟩,⟨2,0x8aaed8a9315464885dfaa6,0x1101201010001,[.raw 2 0x177ddfd 23 0x373a1937193605320a2e052d01280c1d0a183c13012702]⟩,⟨2,0x338e094c40b10f402efe80e,0x111201010001,[.raw 2 0x357ddfd 40 0x3c23701c83602c53202c53003c22d292b0a2a05282926059e1d01821c01b414148f19012e020104]⟩,⟨2,0x5aa19da72cc9189198f518,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3401962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,0xaee519b817b9615bca0dfc,0x111021011001,[.raw 2 0x357dd7d 15 0x192f012b0126320319090136020104]⟩,⟨2,0x1aba2827258fd433a088316,0x111021011011,[.raw 2 0x357dd75 33 0x2ac3404d82f02ac2c0b2b012802ac270182210a1a01f00d08fe03078415013602]⟩,⟨2,0x1adf3e3e08a730a9792eb0c,0x1000120111100,[.raw 2 0x1fdf55f 23 0x1933192e012b02210a2002190c180c1028013713012f02]⟩,⟨2,0x2c57ed175de6706ae9e1f46,0x1001010110002,[.raw 2 0x1f775ff 10 0x1330222040137020104]⟩,⟨2,0x833be5568cefc3b48219a10,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x133020127020b04]⟩,⟨2,0x286179ce56078f6a8ae823e,0x101201010001,[.raw 2 0x377ddfd 23 0x12d021931192e012b02210a2002190c140c1028013713]⟩,⟨2,0x2ca715cfaef064a1472f710,0x10210101110,[.raw 2 0x3df7757 23 0x12702373a1937193605320a2e052d01280c1d0a183c13]⟩,⟨2,0x1e6cd2630143f3eb1393812,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x1002054a77163922f84f612,0x1000210101110,[.raw 2 0x1ff7757 40 0x12e02010403c23701c83602c53202c53003c22d292b0a2a05282926059e1d01821c01b414148f19]⟩,⟨2,0xeab58cb4530d420f4577a,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13402012f022404]⟩,⟨2,0xc71ab8825ad2da03da4daa,0x110101001112,[.raw 2 0x35ddf57 10 0x1370201040133022204]⟩,⟨2,0x364d54584c6b6f93d664e26,0x110101001201,[.raw 2 0x35ddf7d 8 0x137020135020104]⟩,⟨2,0xf4ae0fd5f3c0df2f41b4a4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x2bc3c3a1a08071b7bda71a,0x1000100110102,[.raw 2 0x1fdf5df 29 0xa3a05391436012b0420021d041602140213021102101417012f020304]⟩,⟨2,0xe61023ce0aecc3e046b3d6,0x1000100111102,[.raw 2 0x1fdf55f 27 0x2d3a2839502e062b0a2210200e1610140e130e110e107317012f02]⟩,⟨2,0x48874ec1e9b65ca2395b1a4,0x1011010000112,[.raw 2 0x1d77fd7 27 0x138020a3a0a390a2f0a2e142c012b14241423021e021204101917]⟩,⟨2,0x6b58fd3e8d963a2d05edfe,0x1001010210100,[.raw 2 0x1f77ddf 23 0x13502053a0539052f0f2e0a241e23081d021014030a13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6228.length) := [(0x119ac2f3d37b539b1cc733c,1,42),(0x13836f9d72defc5dc7fbf60,3,40),(0x3deb04fd7a0b49453a56b98,13,48),(0x26318d970afcc5c0bc6ec,13,57),(0x16def4a296a61491899c768,14,14),(0x13d2f201de47927333f63e0,14,43),(0x19643fc2a550d6d392a304,15,43),(0x10677caad19df87690433420,16,16),(0xb865515ddb6bc325b3c818,16,30),(0xdcc4748cea8252baecc332,16,43),(0x44d438c613006c25658c542,16,48),(0x97db205c7fce3054870da8,17,25),(0x41e4aa4b3c5c1ea81e012e0,17,29),(0x9068cdeb28115e9ad1ffd0,18,43),(0x43a598a75ecc7496ca4fe0,18,44),(0x2c0b9d56d0808693c54d7f4,20,24),(0x3452ddad463f894f97ede2e,20,51),(0xe3a6ef2bd136901fe1d2660,20,54),(0x3435d2b37c1324a9cb28776,21,52),(0x32acecf6efcc4681ac0c3ca,21,58),(0x7ae8f85f560bc4f703efb1e,22,49),(0x777637119d6aade8b78bd08,22,51),(0x4653f7eed268b22d90b18ba,23,58),(0x141070cc128c86be738b19c,24,24),(0xf021d9b5076fcb57c35a88,24,32),(0x5ae6f220380f7f1a9fd477c,25,29),(0x1abcf5512831d8c346f974,25,43),(0x95f6eb2a0388cbf2e1917ac,25,44),(0x9268e3b94198f5133ee8774,25,53),(0x1e38a18b256f13848098c8,26,32),(0x3941dece4b72aece4a8bf8,26,35),(0x1172203b7c53f6d9bff87f2,26,57),(0xf25f2f70f37672dfbb7b826,27,57),(0x59691a2a6d5a1d21a3f6e72,27,58),(0x19812397b4198cc4ea19604,29,29),(0x28bdab025b6fb44e6ebc618,29,45),(0xc58f493a751eef0eed1e2,29,51),(0x94589e06ba334248612f768,29,57),(0x155584119d988f05bc60cd72,30,48),(0x17e3880c3a9baf80ba72efc,31,32),(0x117fb9ee68aa9e2b8a884dd4,31,35),(0x5f3be1bde5fbae1da14cdf4,31,48),(0xa6b032e0ff7a48ac4cfdcc,32,43),(0x42ba38086ed956c5876e720,32,44),(0x6f33f1c1374a1f7ffa5219a,33,57),(0xf930d22b36c28f48900d32,33,58),(0x122807a349aaf06c5ef4ac6,35,38),(0x1ac1fc27e09193b95004e88,35,40),(0x2913a57434def02cf13732a,35,42),(0x184b0507767d5b6393d624e,35,43),(0x4dea3d6f30237e32956a8f,38,44),(0x1365c197c3dda652849fadd,38,46),(0x16fc2c6f683ba26cf494123,38,52),(0x4a603d8a59e5958dbe60b1,38,54),(0x2ad382d7c9bbb34cd4522fd,38,57),(0x25a87b2b869a35cc6d42f9f,38,58),(0x52f740d5b7747104a573d0,39,42),(0x1cb69fdc1371de8d36a114,40,43),(0x1d6184dde032ee641cff9f7,40,44),(0x50d7a51e4a15a74ed80842,40,57),(0xda1d69b16fd05f2d8c0e21,41,44),(0x1a700f5a9652bf7fa652487,41,48),(0x7b6e2996eb22fb1566cefc,41,53),(0xb46e22525d8c445b24d99f,41,54),(0x1587c73fcbbad032e024b95,41,57),(0x758b1a85e5be33e24ebfe6,41,58),(0x995797de97a6cfd3be079,43,43),(0x2399dde3f632f3907bc16bd,43,46),(0x2092c75d8f10c81510b08fa,43,50),(0xf25903048defd443233b31,43,58)]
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
theorem conclusion : AffineWireTree.Solves t6228 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6228

namespace W113Vega13.C08.N6230
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6230
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6230.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,93802,0x11021001011,[.raw 2 0x3d7df75 27 0x13b0223361435052d0f2c012b0621021e02110a10080d1e0b2817]⟩,⟨2,90248,0x1100120110100,[.raw 2 0x17df5df 27 0x23361435052d0f2c012b0621021e02110a10080d1e0b2817013b02]⟩,⟨2,0x1f59f,0x1000120111100,[.raw 2 0x1fdf55f 23 0x322e012b02210a2002190c1802100a0d28013713012f02]⟩,⟨2,84578,0x2111001010001,[.raw 2 0x357ddfd 8 0x13202012e020104]⟩,⟨2,41549,0x2111001010011,[.raw 2 0x357ddf5 8 0x132020104012e02]⟩,⟨2,4472,0x1121001010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,5590,0x1121001010011,[.raw 2 0x177ddf5 8 0x132020104013a02]⟩,⟨2,28658,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013a02]⟩,⟨2,3613,0x1101021010011,[.raw 2 0x177ddf5 10 0x133020b020106013a02]⟩,⟨2,31887,0x10210101100,[.raw 2 0x3df775f 10 0x13a02012d020c020106]⟩,⟨2,0x1df58,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x31d09,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,6390,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013802]⟩,⟨2,45324,0x101101211000,[.raw 2 0x375dd7f 27 0x12c0205390a380f360a31012b28230221021d04150a100a012317]⟩,⟨2,6813,0x101101211010,[.raw 2 0x375dd77 36 0x12c0201043739283801d236463246314630092b01dc232220281606153810060e02981b]⟩,⟨2,85316,0x1001010110002,[.raw 2 0x1f775ff 10 0x1330222040137020104]⟩,⟨2,16594,0x1001010110012,[.raw 2 0x1f775f7 10 0x1330222020106013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6230.length) := [(9583,0,0),(19816,0,1),(19712,0,2),(19714,0,3),(19716,0,4),(19825,0,5),(20446,0,6),(19542,0,7),(19887,0,8),(20546,0,9),(19102,0,10),(19317,0,11),(20535,0,12),(9879,1,1),(19714,1,2),(19694,1,3),(19749,1,4),(19707,1,5),(19770,1,6),(19708,1,7),(19706,1,8),(19755,1,9),(19727,1,10),(19742,1,11),(19733,1,12),(0x1d2e4,1,21),(0x535b3,1,29),(0x3621b,1,32),(0x199493,1,34),(54496,1,42),(0x24be74,1,53),(0x3bee80,1,56),(0x78d26,1,58),(9913,2,2),(19436,2,3),(20148,2,4),(19677,2,5),(20306,2,6),(19166,2,7),(19589,2,8),(20814,2,9),(19122,2,10),(19049,2,11),(20489,2,12),(9858,3,3),(19874,3,4),(20201,3,5),(19400,3,6),(19802,3,7),(19735,3,8),(18946,3,9),(19888,3,10),(20665,3,11),(19325,3,12),(46212,3,16),(0xbe4f3,3,53),(9536,4,4),(19863,4,5),(18538,4,6),(20616,4,7),(19395,4,8),(18962,4,9),(20896,4,10),(20419,4,11),(18921,4,12),(9940,5,5),(19144,5,6),(20148,5,7),(19497,5,8),(18945,5,9),(20214,5,10),(20211,5,11),(19547,5,12),(9257,6,6),(20786,6,7),(19600,6,8),(18340,6,9),(21548,6,10),(20295,6,11),(17801,6,12),(9333,7,7),(20125,7,8),(20560,7,9),(18193,7,10),(19584,7,11),(20907,7,12),(10067,8,8),(19044,8,9),(20341,8,10),(19602,8,11),(18706,8,12),(8978,9,9),(21523,9,10),(21756,9,11),(18991,9,12),(0x195065,9,54),(8795,10,10),(18467,10,11),(21464,10,12),(8861,11,11),(20701,11,12),(45584,11,29),(0x37f4d,11,44),(9146,12,12),(0x33f6c,12,43),(0x205b93,12,53),(0x9510b,13,35),(0x26b45,14,50),(1934,15,43),(0x1a367,16,33),(11497,16,43),(0x2cc12,16,46),(4815,18,43),(7954,20,43),(67984,22,54),(15748,24,35),(11912,24,43),(0x3be60,24,54),(0x29bc3,26,54),(0x1bf77,29,33),(0x5c38b,29,35),(31210,29,43),(68708,29,45),(0x4d5b3,29,46),(33853,29,52),(0x6df44,32,34),(5641,32,43),(0x38e76,33,54),(0x2dabf5,34,35),(66653,34,43),(0x11c5e6,34,46),(0x107ffa,34,51),(0x29bd9,34,52),(0x1ed719,34,54),(0x67349,35,45),(0x94883,35,47),(0x246a06,35,51),(0x8cc14,35,56),(0x188a7a,35,59),(1330,43,43),(54958,43,44),(32924,43,46),(0x28407,44,45),(0xab631,44,46),(0xbc37b,45,50),(0x2982a,46,53),(0xad878,49,57),(0xa22b2,51,57),(0x94047,52,54),(0x378a0,53,57),(17429,53,59),(0xc4080,54,56),(0x9730b,54,58),(0xa4403,56,59),(74922,57,59),(99722,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(179,![3,0,6,-7,-6,-16,-21,32,-16,-40,29,36,-11]),(43,![10,0,9,-6,-17,3,-33,12,2,-37,30,38,-40]),(905,![11,0,40,-13,-11,-25,8,-13,-14,-5,31,-23,11]),(628,![6,0,-10,15,-15,2,-15,30,-13,21,8,-40,-28]),(2450,![0,0,9,40,9,0,-12,-1,-2,-14,1,-3,14]),(4351,![14,0,23,-5,-17,-20,-16,15,-15,-23,40,0,-9]),(777,![8,0,13,-22,-5,-17,2,9,-26,40,-6,-10,28]),(565,![2,0,-12,40,0,18,-19,26,-26,7,-4,-22,-2]),(423,![8,0,-17,-12,-23,-14,23,13,17,11,-2,-40,-35])]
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
theorem conclusion : AffineWireTree.Solves t6230 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6230

namespace W113Vega13.C08.N6231
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6231.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x27b3d,0x2100100111100,[.raw 2 0x37df55f 8 0x13b020304013102]⟩,⟨2,37607,0x1200100110100,[.raw 2 0x1fdf5df 8 0x13b02012f020304]⟩,⟨2,44407,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13b020304012f02]⟩,⟨2,41134,0x1000120110100,[.raw 2 0x1fdf5df 27 0x53b3736012b052702210a2002190c180c0d28013c15012f020304]⟩,⟨2,15624,0x211011000001,[.raw 2 0x3d75ffd 10 0x13002013b0203020106]⟩,⟨2,27564,0x1000120110110,[.raw 2 0x1fdf5d7 28 0x53b3736012b052702210a2002190c180c0d01a0013c150130020304]⟩,⟨2,28500,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,40795,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013a02]⟩,⟨2,3203,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x133020104013a020b04]⟩,⟨2,70506,0x111201010001,[.raw 2 0x357ddfd 42 0x1c83b01c83902de3702933203db3004a62d2f2b0e2a0b282f2606821d6e1c01dc1417d11b012e020104]⟩,⟨2,10576,0x2111001010001,[.raw 2 0x357ddfd 8 0x13202012e020104]⟩,⟨2,23247,0x2111001010011,[.raw 2 0x357ddf5 8 0x132020104012e02]⟩,⟨2,6535,0x111201011001,[.raw 2 0x357dd7d 33 0x196377d327d30012b05280126282101aa1d321c641806d20305a3170136020104]⟩,⟨2,19183,0x2111001011001,[.raw 2 0x357dd7d 10 0x1320203040136020104]⟩,⟨2,2174,0x2111001011011,[.raw 2 0x357dd75 10 0x1320203020106013602]⟩,⟨2,20935,0x10210101100,[.raw 2 0x3df775f 10 0x13a02012d020c020106]⟩,⟨2,0x1a30d,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,843,0x101201010001,[.raw 2 0x377ddfd 23 0x12d021931192e012b02210a2002190c140c1028013713]⟩,⟨2,0x1ac17,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,66423,0x1010010200111,[.raw 2 0x1df7fd5 27 0x5390a380f360a31012b28230221021d04150a100a012317012c02]⟩,⟨2,34215,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013802]⟩,⟨2,0x1f040,0x1001010110002,[.raw 2 0x1f775ff 10 0x1330222040137020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6231.length) := [(2178,0,0),(4194,0,1),(4132,0,2),(4120,0,3),(4152,0,4),(3965,0,5),(4393,0,6),(4268,0,7),(4248,0,8),(3919,0,9),(4406,0,10),(4502,0,11),(3971,0,12),(2099,1,1),(4200,1,2),(4224,1,3),(4163,1,4),(4249,1,5),(4256,1,6),(4197,1,7),(4209,1,8),(4202,1,9),(4205,1,10),(4247,1,11),(4266,1,12),(0x96675,1,13),(0x7b416,1,16),(0xcb25d,1,20),(13039,1,22),(35317,1,37),(0x62bd0,1,49),(0x7d96c,1,53),(1701,2,2),(4238,2,3),(4241,2,4),(4293,2,5),(4052,2,6),(5291,2,7),(3927,2,8),(2375,2,9),(4785,2,10),(4975,2,11),(3802,2,12),(2105,3,3),(4123,3,4),(4213,3,5),(4180,3,6),(4235,3,7),(4185,3,8),(4235,3,9),(4193,3,10),(4155,3,11),(4244,3,12),(29869,3,38),(62804,3,40),(6992,3,44),(0xc40dc,3,51),(0x93909,3,52),(1714,4,4),(3610,4,5),(5105,4,6),(4021,4,7),(4884,4,8),(4407,4,9),(4720,4,10),(4056,4,11),(3556,4,12),(1996,5,5),(4809,5,6),(3719,5,7),(4787,5,8),(5214,5,9),(4410,5,10),(3552,5,11),(3963,5,12),(1387,6,6),(4812,6,7),(3451,6,8),(3910,6,9),(3897,6,10),(4445,6,11),(4055,6,12),(1715,7,7),(4112,7,8),(4733,7,9),(3581,7,10),(4559,7,11),(5295,7,12),(1943,8,8),(4615,8,9),(3784,8,10),(3660,8,11),(4474,8,12),(1977,9,9),(4831,9,10),(3051,9,11),(3340,9,12),(1694,10,10),(4128,10,11),(5160,10,12),(2761,11,11),(4680,11,12),(1446,12,12),(0x1dba3,12,35),(0x30c21,12,43),(27237,13,35),(0x4679a,13,57),(5238,16,43),(0x22f00,16,57),(0xa8604,20,35),(2182,20,43),(0x2e881,20,46),(0x7f674,20,54),(59653,29,32),(32119,29,35),(62604,29,43),(0x7d98b,29,52),(75185,29,53),(74750,29,57),(0x6ad36,32,34),(4380,32,43),(0x52d47,32,46),(0xee5da,34,35),(61190,34,43),(0x156c05,34,51),(0x24189,34,53),(0x19559,35,43),(0x297d8,35,50),(0x357b6e,35,51),(0x5fbd2,35,52),(0x1014a5,35,53),(0x549e3,39,54),(30938,43,44),(0x23e2d,43,46),(40305,43,49),(17115,43,57),(0x80973,44,44),(0xd4be4,44,45),(0x11d627,44,46),(0xaba6a,44,59),(0xea72c,45,51),(0x81109,45,59),(0x1bec49,46,52),(0x1fefa,46,53),(0xc718c,46,59),(0x58124,48,57),(0x2108a6,49,53),(0x50e11,49,57),(58724,54,54),(0x319d7,54,58),(0xc5743,56,57),(33402,57,58),(0xa72e3,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1088,![6,0,18,0,-2,-16,2,14,-16,-36,-1,40,10]),(1770,![3,0,2,0,4,-1,28,-24,-1,1,-16,-4,40]),(11938,![1,0,0,0,-3,-3,0,4,-3,2,3,-2,3]),(516,![3,0,35,0,0,-10,2,-26,-1,40,-20,-4,18]),(61833,![1,0,3,0,-1,-3,-2,1,-2,-1,3,4,0]),(1275,![7,0,-3,0,37,23,-40,6,-28,-7,-23,5,19]),(23156,![2,0,-3,0,4,-3,1,-2,1,2,-1,4,-2])]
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
theorem conclusion : AffineWireTree.Solves t6231 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6231

namespace W113Vega13.C08.N6232
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6232.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x169ceee88b6e62d7367a4,0x110201011011,[.raw 2 0x35fdd75 30 0x2ac3802ac310b2b0128018221781d0a1a781004a60304d8130136020904]⟩,⟨2,0xdf280dbb984a153cec9a,0x100102111100,[.raw 2 0x37df55f 8 0x138020204013102]⟩,⟨2,0x26515e8039b374d0ff90,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3401962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,0x55ab979519192485060e,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x52cebe0264d0148f80a6,0x2111001010011,[.raw 2 0x357ddf5 8 0x132020104012e02]⟩,⟨2,0xa46058fde33089ff66a0,0x101201010001,[.raw 2 0x377ddfd 23 0x12d021931192e012b02210a2002190c140c1028013713]⟩,⟨2,0x271c5907b044bb1cdb54,0x101201010011,[.raw 2 0x377ddf5 10 0x12d020104012e020a04]⟩,⟨2,0x120d3eddf74b1094f2526,0x1011010200111,[.raw 2 0x1d77fd5 19 0x1935012b012a0a1d14160a150a104b0f013802]⟩,⟨2,0xf601441572c5c4f23278,0x1001010120100,[.raw 2 0x1f777df 28 0x1350202ac3802ac310b2b0128018221781d0a1a781004a60304d813]⟩,⟨2,0xa309682b5a74e639a814,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x1a48f94a3bed761c5f020,0x1000120111100,[.raw 2 0x1fdf55f 29 0x1438143614341933052e012b0a2102200219041808140c103719012f02]⟩,⟨2,0x17ad4385e3f760897ad2,0x1011010200101,[.raw 2 0x1d77fdd 36 0x4bf3601fa3502f73203f4301b2b112a0196201e1d03ae167814321109e2170138020104]⟩,⟨2,0xb9f9909ffd3ead05672a,0x100102111000,[.raw 2 0x37df57f 8 0x138020131020204]⟩,⟨2,0x274a61c63e0afaf52de6,0x1011210000111,[.raw 2 0x1d77fd5 29 0xf3605335a2e052b0221041f2c1d0218361404120210300e7d19013802]⟩,⟨2,0x4ed844277706aaabc88,0x1010010101112,[.raw 2 0x1df7757 27 0x5382d312d2e022b502312210220021916161410020e5f17012d02]⟩,⟨2,0x2a25f778f95a433be00,0x1001020111100,[.raw 2 0x1f7f55f 28 0x1340201963801963601963101962f062b0129461f3c1d3c1002c513]⟩,⟨2,0x38be13d44f3111fb6b3c,0x1001010110002,[.raw 2 0x1f775ff 10 0x1330222040137020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6232.length) := [(0xa21a3d7b1b3bceeed1a4,1,19),(0x10701ea3196d21ece3996,1,42),(0x649761581e1b6c05fcc50,3,15),(0x332dda29fa26193eef844,3,16),(0x78e5e58064055f681afe,3,40),(0x800754a3648908e4136,3,41),(0x1454af464860180409e98,12,13),(0x393b722879365d0d6b2b4,12,14),(0x15add102fb0ae57438828,13,35),(0xb7c36f1f2de9571e3fc0,13,50),(0x14495752ed83b7aa10790,14,14),(0xc602800b3dd89134a598,14,33),(0x1cb0e55d639a222f92694,14,50),(0xa93e3723ef6ac1f1fc80,14,56),(0xb0e7a0e1c19a3175d7c,15,43),(0x1de65bbd46620c06e5484,15,46),(0x14b5c397c79d10b688f44,15,56),(0x31e42e1ae6c77be549fc,16,16),(0x1bd3d6a24374f4062cf2c,16,33),(0x72fdec65c02ac508bce,16,43),(0x6a0aa1743454bc4810f0,17,17),(0x8a69c69fa4c6345be7f4,17,29),(0x6f08584ba62ca19ce86c6,17,56),(0x252d1cc27f90fc0524da,18,43),(0x1b619a38d1f1d2ecf262,18,50),(0x140cdd5a7869441ad5c44,18,52),(0x294ca5530c392d3f8b98,19,43),(0x7f692e92b01efef6d20a,19,49),(0xcf01758ad7bd6103ea4a,19,50),(0x1172d20c93ccd45853e2c,20,29),(0x12bb4968d1ca8a2219a8,20,43),(0x6c62063bbe2e96a50be8,20,45),(0x11cefae09ebf74c1e4c0,21,29),(0xa3cea5ebefd73fdc3ab0,21,35),(0x2361993da14d4bc3e6c04,21,54),(0x55c63eb58a53c9e038d4,22,29),(0xd31f3422f88339407bc2,22,56),(0xb67175dc553212dea9b8,23,53),(0x39d1740912d00cefb2716,24,44),(0x12bc8529bdd1dca0d7138,25,53),(0x11b601ce3973390b9726a,26,50),(0x13d82221642626fefc2c,29,43),(0x29144bf2f3f9d4d8750,29,46),(0x66363ece696cf43261b6a,29,49),(0x461f8a7a56224c207c4b2,29,55),(0x7c59ed43dca7acb8901b4,29,56),(0x5051a477c1cbb673eefb4,30,35),(0x3fa4097c3e742401d5fd4,31,35),(0x1ccb73667a3722c1dcf2,32,43),(0x110a21cd8902b284090d4,32,54),(0x197931d022eba200a6140,32,55),(0x13077edddc18b9cc95ee,33,43),(0x31b344b55b24b427e51e8,33,54),(0x26fa4405044bd8cb21cce,34,51),(0x612a80c7ccb3cf0ca7a,35,38),(0x430109b438419f7c985c,35,40),(0x281e417cb5b334056378,35,41),(0x3aed3a172fd90ba4cf1c,38,46),(0xb6c833077096b94b5733,38,54),(0x3b190759b79b4c6fb5e,38,56),(0x2c961e1d731047f29dd2b,39,54),(0x13f7c1dd3b39b705bd4,40,43),(0x258700a80d661dadf5d,42,49),(0x23f0560047794b44068,43,43),(0xbea22ec83891335f1d1,43,50),(0x7ca6e6adcaa0eabbaef0,44,44),(0xcd1e33c7b36893c7b9dd,45,49),(0x130c16780c4d48b549f34,45,51),(0x4f1fdc80139d043032199,46,53),(0x3153b7d9e7b6da3342370,48,48),(0x13e86f46eb84d7d690d19,48,49),(0x13007a7c76f5897b41bb5,49,54),(0x9034e595ee226b502aa0,50,56),(0x4af2fe9e3fb53fc452250,54,54)]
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
theorem conclusion : AffineWireTree.Solves t6232 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6232

namespace W113Vega13.C08.N6235
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6235
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6235.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1b66af7fdc968bc1a96c,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370132012e06012f02]⟩,⟨2,0xcf432106bcc0c169a00,0x100100111102,[.raw 2 0x37df55f 35 0x29337643501af3001c82e642d122b032a32222820461646111e100a0e02f71b013102]⟩,⟨2,0x1ad5efeece8292df93f4,0x2011011000011,[.raw 2 0x3d75ff5 10 0x1310201370132012e06]⟩,⟨2,0x1f245c0e67b6216714e4,0x111201010001,[.raw 2 0x357ddfd 27 0x193519321930322d032b012a02260a20141d14147d15012e020104]⟩,⟨2,0x9aa0d87f257a40113d0,0x111021010011,[.raw 2 0x357ddf5 27 0x7d3601962f062b012632200a1e0a1d321b0a1a3c0d02ac15012e02]⟩,⟨2,0x105b9071c32f442c0a8,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x5780871af48c8995170,0x101201010001,[.raw 2 0x377ddfd 23 0x12d021931192e012b02210a2002190c140c1028013713]⟩,⟨2,0x481be46072eaf92c0b4,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1c4e033390627549d8e4,0x1001010110002,[.raw 2 0x1f775ff 10 0x1330222040135020204]⟩,⟨2,0x14c528fc79428eb082e0,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13402012f022404]⟩,⟨2,0xf2aa2b593fcc875b4a0,0x1010010101112,[.raw 2 0x1df7757 31 0x5360a3550315a2e042b0196232021082006192a162610060e01b919012d02]⟩,⟨2,0x2ae01f15e4143c67158,0x1010210101110,[.raw 2 0x1df7757 23 0x1931192e012b02210a2002190c140c1028013713012d02]⟩,⟨2,0x6cbc8fc936681e5da6c,0x110121000011,[.raw 2 0x35ddff5 8 0x12f022404013402]⟩,⟨2,0x155a4de672d2b451c30,0x110101002011,[.raw 2 0x35ddff5 6 0x13502013402]⟩,⟨2,0x3259863e156a9fd9b64,0x110101001012,[.raw 2 0x35ddf77 11 0x135021934012b012a1907]⟩,⟨2,0x490176beb08e97c0198,0x110121000101,[.raw 2 0x35ddfdd 29 0x1963001962e072b012a012602ac243c200a1f3c1b3c0e02c515013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6235.length) := [(0xa186ca1e9206b78078,13,35),(0x1e59b6f7ee4a5c4d0268,13,46),(0x5deaf57b51b763782848,13,50),(0x1b0ce0b9d3cf5e386ad0,13,53),(0x94b2a2274cc7aaa9158,13,54),(0x1e4ee914d113a28101f4,13,55),(0x1150dd2de89a60d566d0,14,14),(0x6162c04101f7e34b0c8,14,17),(0xa0636fb090d86ca892,14,43),(0x3909ed4aa9f0df28f60,14,46),(0xeb60fc49b34286703c8,14,48),(0x2bf379c0150f5d5ec31c,14,50),(0xd1ed3f2b0b23c22dd14,14,52),(0x5658a82498d8c16ac224,14,53),(0x3d9071844aa2fc4c1ab4,14,55),(0x74e6f547a1295d9199a0,15,46),(0x1892260c0672252ab9b0,15,53),(0x96c7f654a186b13e480,15,55),(0x48962c28159ade4be8,16,48),(0x6d75ee9c6dabe32bab18,16,55),(0x19540d7257c3b1df00e0,17,17),(0x593a6b6d1015c0dd9eb8,17,35),(0x35002f173c89f0e6faa,17,43),(0x51fbf908b20d5c2fff10,17,46),(0x6140c85cd71c6b90044,17,50),(0x29e68ccc0e2ba6222a24,17,51),(0x14efd2de24feaf0bc3e4,17,54),(0x2584f99ecdcd967f8b6c,17,55),(0x27267b189823f7dfe460,18,35),(0x120b52c50e8d7b1281fc,18,55),(0x45d2c3b6fa9b8f681ab0,19,35),(0x6e1433374e92b7bae9a8,20,35),(0xfec681ec959a98a9b8,20,48),(0xdfec02d12ed9122c384,20,51),(0x2e8bb49dfa1ed76bb9b0,21,35),(0xf4b41a850c8901e542c,21,49),(0x1605c3bd20b5845f07b8,22,32),(0x776a69ea48d4100b560,22,33),(0x2956028d7f904888c86,22,43),(0x5b39ee3cd6a751ace8d0,22,51),(0x4efcd8a88f91d8cd5c,22,53),(0x22bb64845ac6dacc4080,23,35),(0x658e31c1f5ba3e783018,24,45),(0xcc73600ee1c4f6d135c,24,48),(0x36cc41d4ba071877428,25,54),(0x10f7c582d88767a9bc54,27,48),(0xd44ee9754ec26050124,28,53),(0x279ddb7fe997c00a2e58,29,32),(0x276a6de77aa28143e948,29,44),(0x88da1f230aa4ec3cfadc,29,45),(0x1ea49625719debfcfd4,29,49),(0x9bc827d46033e7de2020,29,51),(0x2c74d805a229f07b7948,31,48),(0xf0bf1eb687d37066160,32,49),(0xf76020e097e51c57c68,33,35),(0x6acdced1c2ff91de196c,33,53),(0x2015ef02fe6273930bc0,35,38),(0x22f7ee3b6d311cd1fd3c,35,43),(0x774fc253b13c1366cd8,38,46),(0xc5661c65c09f092cb2a,38,53),(0x1ed646510e7c04b1768,38,54),(0x17bc59fe8a2360f2386,40,53),(0xa33619bd49e5b7810,43,43),(0x564253e8bc33a112fdc,43,45),(0x145d175202a0d1f60e3e,43,46),(0xb79dc967fd32cb473ce,43,48),(0x14f935143f9321d85103,43,50),(0x76bb2ac98a4e98486e4,43,53),(0xb3ba231f20b62ebbb29,43,54),(0x1499027b056f4a89c7a6,43,55),(0x8d36f6c2553561942a00,46,50),(0x47ca5efb464280c1e268,48,48),(0x76c6b23ac7a3ffa9b902,50,51),(0x10611f1b9b99a06eeea8,50,53),(0x5553caada863763dbe9c,50,55),(0x4cb78dc504eeacb03e38,54,54)]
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
theorem conclusion : AffineWireTree.Solves t6235 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6235

namespace W113Vega13.C08.N6239
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6239
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6239.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1dca75d093df2b7d97a,0x110201010001,[.raw 2 0x35fddfd 30 0x1963a4b3001e12e062b012928200a1f141e781d02c513012e0209020106]⟩,⟨2,0x6b35739417fcb803e6,0x110201010011,[.raw 2 0x35fddf5 25 0x193a012b322402210a1e161d0219021028015013012e020904]⟩,⟨2,0x2a72fa2162ade9e15c,0x1001010121010,[.raw 2 0x1f77777 26 0x13602193a7d2e062b012a0a213c20321d0a1b0a18320e01af15]⟩,⟨2,0x76f77307d3e7028164,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x5ab3526880555a4e68,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0xbc30ccf2a353111a2c,0x1001020111000,[.raw 2 0x1f7f57f 27 0x138020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0xd091f40fb171be649e,0x110101020011,[.raw 2 0x35ddff5 23 0x193a012b322402210a1e161d0219021028015013013402]⟩,⟨2,0xe5cb55fea83e3e746,0x111021000011,[.raw 2 0x357dff5 23 0x12f021933192e012b02210a2002190c180c1028013713]⟩,⟨2,0x1904a94820c78956312,0x1000120111100,[.raw 2 0x1fdf55f 23 0x1933192e012b02210a2002190c180c1028013713012f02]⟩,⟨2,0x17edb9d1470537155e,0x111021000001,[.raw 2 0x357dffd 24 0x130021933192e012b02210a2002190c180c100196013713]⟩,⟨2,0x889969f933a718c40e,0x1001010211000,[.raw 2 0x1f77d7f 25 0x1380219391935642e012b012a64230a201e1d0a0e32013215]⟩,⟨2,0x2e6284cc2a5d84024c,0x1001010112000,[.raw 2 0x1f775ff 10 0x1380201390135012e06]⟩,⟨2,0x8a1c09736ee032c22a,0x1001010110002,[.raw 2 0x1f775ff 15 0x1938012b012a190701390135012e06]⟩,⟨2,0x1b7754c0a60131f016,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x3322778dadbaf8e270,0x110101001012,[.raw 2 0x35ddf77 11 0x135021934012b012a1907]⟩,⟨2,0x42f5572f9d24b57428,0x1010010101112,[.raw 2 0x1df7757 31 0x193a05360a35232e012b14271e230a21021e081918160810060e501b012d02]⟩,⟨2,0x12412278c3705d24de,0x1010010121110,[.raw 2 0x1df7757 12 0x13a01340127020108012d02]⟩,⟨2,0x13f2f02ab2735ab2f6,0x110101001112,[.raw 2 0x35ddf57 15 0x1390135012e061938012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6239.length) := [(0x489b9ad2baf8c8d520,11,43),(0x176574d400be06b15f0,13,17),(0x2dd9fff48d56ae148dc,13,35),(0x3035b8d651999e8ecfa,13,53),(0x6bc47c22f63ac4e03c,13,56),(0x1159e30fc0a8ef937d6,13,58),(0x920983f1dd9e91cd18,14,14),(0xfcc19e02176ac43930,14,22),(0x360523ffee12e2fb58,14,26),(0x909ae10bd77de38bb4,14,31),(0x311cca2fc3c7b3aa448,14,35),(0x2bd046538bf99a112,14,43),(0x23d5120acf59199c034,14,48),(0x77c6b53e6f31cb9bf2,14,53),(0xb0f383ef783cf17616,14,58),(0xd8c055b0a98adaf2b8,15,17),(0x5c3be7a73d42209e4,15,46),(0x1636b0699e0e7a1eafe,15,53),(0x67a72e469df4bf53f4,16,54),(0xa4bb4c24714544154c,16,58),(0x73d4f5bb9c5030b844,17,17),(0xb47e16f4ab4ffb9f58,17,24),(0x13f7e54acb95ec114e8,17,25),(0xee56bde50b105b5618,17,29),(0xe43f77636fde4c3c70,17,32),(0xad7568a4c1a1ae7138,17,33),(0x1ddb22acd622844ea,17,38),(0x228fb73b983c029d7a,17,43),(0xce3850b09192db6970,17,54),(0x1e8d179aa57ed487cf2,17,57),(0x45af68b6b4083eb8f6,18,57),(0x1ba9580955ac08c6ab8,18,58),(0x60167f31e41495142c,19,54),(0x561d92319d745a0a02,19,57),(0x283821e88aab72f920,20,46),(0xc64eb9f93596a81454,21,45),(0x2979ae42f1fb2a7070,22,30),(0x19118bf2798e69b11b0,22,32),(0x1c729b76f5d286769cc,22,51),(0x275bb5a27d09563c2aa,22,58),(0xcb65df1c1a3584d2c2,25,56),(0x2fbfdf27ff08a27c2a4,26,35),(0x30fbba2f58726a95e2,26,46),(0x17766e1e429b5940b4a,26,54),(0x1a2360c191dd5b9c412,26,58),(0x7133d3c4a506f229f0,29,29),(0xc41578e5c72e769ac0,29,32),(0x2c804b4e584ba26bf44,29,55),(0x85afb8b08e494d9678,30,34),(0x2e44d8aba1cb0fe7324,30,35),(0x5a2d33250b3753a5404,31,35),(0x42e658de72c730e3696,31,53),(0xc3c6df9854413a9420,32,34),(0x1f67547c3c769666724,32,53),(0x340ebf3ec60fec768a6,33,46),(0x145b2034008926122d2,33,53),(0x11513a11d6893f9a0fe,33,58),(0x4cdf7162be705b74ce,35,38),(0xcedce22c3c3444a72a,35,40),(0x79e7a5165b59943280,35,42),(0x8ade7c56128a30dd28,35,43),(0x9ac5baaab42967aacc,38,45),(0x1858e0f18dd8d6ea670,38,46),(0x523bf8d4e9fe678d62,38,53),(0x17d2e5f528e0358bcf,42,53),(0x1fd3f6f1a57574f8a5,42,57),(0x4e9d3c21165addf59,43,43),(0x648c57774ce71cae3c,43,45),(0x5b26e8dcf01fdb0d6a,43,46),(0x6fae480ccfb75317ff,43,53),(0x268a0bf63f0e6edc6e,43,56),(0x407703412eaa979896,43,58),(0x18d6ae228f99ad51c84,48,55)]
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
theorem conclusion : AffineWireTree.Solves t6239 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6239

namespace W113Vega13.C08.N6241
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6241.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1c2a33b5a875fd0739b50,0x1001020111000,[.raw 2 0x1f7f57f 27 0x138020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0xaf8d7947239f332ac030,0x1001010112000,[.raw 2 0x1f775ff 8 0x138020135020204]⟩,⟨2,0xdf75e69a1c687a7d5de0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13b02012c02]⟩,⟨2,0xb3abeafa7d2641ec0bb0,0x1001010110002,[.raw 2 0x1f775ff 13 0x1938012b012a19070135020204]⟩,⟨2,0x39ad947d44456ae0b400,0x111201010001,[.raw 2 0x357ddfd 27 0x193519321930322d032b012a02260a20141d14147d15012e020104]⟩,⟨2,0x73595e0108ca3b72db90,0x111001210011,[.raw 2 0x357ddf5 31 0x4b391936012b0229039a230a20141e481d141c141614130a0d02b119012e02]⟩,⟨2,0x119774f748ac6e7542b10,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0xcf5dc06c09ddc0b54c10,0x1000120111100,[.raw 2 0x1fdf55f 23 0x322e012b02210a2002190c1802100a0d28013713012f02]⟩,⟨2,0x1a68ae18394598c6f100,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x2b6d2d7c9c043e6272f0,0x1001010211000,[.raw 2 0x1f77d7f 25 0x1380219354b2e012b012a64230a201e1d0a0e320232013215]⟩,⟨2,0x1273bef9c8e8eb9610ff0,0x120101111000,[.raw 2 0x37dd57f 27 0x193805370f35053014240a231020061d0219021304102817013b02]⟩,⟨2,0x53f3ac6fdb0ee7709830,0x1001021010001,[.raw 2 0x1f7ddfd 24 0x133024b3a0539462f032b1a20041e021c3c10020f019b13]⟩,⟨2,0x1b5a8c586bb7f53940e0,0x110101011002,[.raw 2 0x35ddd7f 19 0x1935012b01261907013b012e012d022302010a]⟩,⟨2,0x4b135b0209493571f7d0,0x1001010100102,[.raw 2 0x1f777df 35 0x13b012e012d02230802c536058a350d2b0b290c26322401f0210a200a1d0a0d07cf15]⟩,⟨2,0x45f8c930b599103012d0,0x1021010000111,[.raw 2 0x1f77fd5 27 0x13b02193805370f35053014240a231020061d0219021304102817]⟩,⟨2,0x6570f39d0aa32637c720,0x110101211010,[.raw 2 0x35ddd77 23 0x53605350420021d021902100a0d013b012e012d022308]⟩,⟨2,0x26b4590f12db06622190,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x3fcacfc3f94b8b3f6470,0x1000210101110,[.raw 2 0x1ff7757 27 0x12e020104193519321930322d032b012a02260a20141d14147d15]⟩,⟨2,0x4909cc46ea38a46e1360,0x1010010101102,[.raw 2 0x1df775f 31 0xa381e371435053205303c2e032b2823122016160c100c0e5519012d020104]⟩,⟨2,0xcda7dd8956a320aa1530,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x55aca99ae80c11f1bc0,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6241.length) := [(0x19f2e302fc891e69a9380,13,17),(0x417d02b91ed564afada20,13,35),(0xb367a0e14e3720e0b620,13,53),(0x155e7509ba39d1aa61460,14,14),(0xfac7db003e9008ad3480,14,16),(0x2e6bbb38cb9852a8412,14,43),(0x2f3ad75379628684225d0,14,49),(0x10f5c1aa8123861a98460,14,50),(0xec77c2df0fca47b76150,14,53),(0x5ea3b8788b01c6c67ce0,15,46),(0x4c6a1e9c86a6cf34379e0,15,53),(0x820c4249181d18f831a0,16,16),(0xda6f0a277a88bf2de180,16,33),(0x1326434add04fc961530,16,43),(0xd800539e290980940c00,16,54),(0x1cde212ce0d5b709f9f00,17,19),(0x4abd077ee43b52ce1260,17,25),(0x53c0196f5597d8e89f60,17,29),(0xf96e5836142f53f339e0,17,32),(0x245e6c9b4518c0f5c1e0,17,36),(0x236c672c333b5ba56790,17,38),(0x4ccb602ea679cde9c10,17,41),(0x2feb272e48345637b2d0,17,43),(0xede06b7fd9b9d521f6b0,17,51),(0x143f51deaa2f87515e7f0,17,54),(0x36b276fa2f90069773e0,18,43),(0x11b4acab810a230cf31f0,18,54),(0xa3735e717e85a0a89cc0,21,29),(0x574681e72f492e02e970,21,49),(0x75d36915bb898c39370,21,55),(0x15478a2475f6dbdbf472,22,43),(0xeb718d4bfe4a96982ae0,22,51),(0xa986acc7551278180680,25,29),(0x5d8cd17a1568a154bf2,25,43),(0xdf5d8a2f84c219579f70,25,58),(0x1894e43de2b1e2e4145c0,26,56),(0x2aa3dc37ebbee223fb1c0,27,35),(0xc95b740d8f8c0acd8530,27,55),(0x13c197286b5461a1b32c0,29,29),(0x38699beb3e1cd0dd3aac0,29,45),(0x350ffe535dc7d6551ac10,29,55),(0x3ddd39acde5189cc790e0,30,35),(0x894c72d4ff7aa9b8aba0,31,35),(0xc3406af86168cf866f90,31,50),(0x53d85ca8a482ae19bbce0,31,53),(0xd706f0860e1fba3a0c2,32,43),(0xe593a2c01b4feb4f9240,32,45),(0x5f05b5a1ead2c59c0a60,33,46),(0x2c45a5d6b685529780200,33,50),(0x5962e4a0fa4a5b96b220,35,38),(0x4a7f6099f947010f9550,35,40),(0xf0b8fcd4051dffe62f10,35,41),(0x5c6e505b742d5fb94796,35,43),(0xcd71ce73996522d2c88,38,45),(0x15a333c7cda4a7b1cac18,38,46),(0x14b49d91e588ec6a3ad,40,43),(0x28e5b7e5d89f3880bb58,40,56),(0x3c397f508718ee4f6bf8,41,45),(0x3cb50d616b46a479b10,41,46),(0x6a9923c2b71fd7ba9940,41,53),(0x4dd8faad017126f7cd00,41,56),(0xb90674854abcdad56d8,41,58),(0x7cd4863dd6f751dddbe8,42,46),(0x19adcb6bd81474cfc7b8,42,55),(0x4193ce42cf7abad7fa88,42,58),(0x1fe3a6f16d7f228142c8,42,59),(0x83b1ed24c3c5d8202728,43,46),(0x3f64978882fc43d6f610,43,50),(0xa355c9376ad057e2a63,43,55),(0x2db7285b276aa63590f8,43,56),(0xeefd4b9ae04b0d3d58e0,48,48)]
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
theorem conclusion : AffineWireTree.Solves t6241 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6241

namespace W113Vega13.C08.N6242
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6242
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6242.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x2e9e8cd6dfeee0270d078,0x1011010200011,[.raw 2 0x1d77ff5 10 0x131022204013b020204]⟩,⟨2,0x3cb0e0809643b4152d0a4,0x1011010200111,[.raw 2 0x1d77fd5 27 0x193919360d2b032a04a6221416781578140a0f6e0e058a15013b02]⟩,⟨2,0x9926593fdbc3c02f50a4,0x1011010200001,[.raw 2 0x1d77ffd 12 0x137022204013b0202020106]⟩,⟨2,0x621e2d34372a79659aac,0x1001020111000,[.raw 2 0x1f7f57f 27 0x138020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x58f5352842567b973f50,0x1011012000011,[.raw 2 0x1d77ff5 8 0x13102013b020204]⟩,⟨2,0x32d2287f5c1f323e784a4,0x111201010001,[.raw 2 0x357ddfd 27 0x193519321930322d032b012a02260a20141d14147d15012e020104]⟩,⟨2,0xa2c7a0decc3909e699cc,0x111001210011,[.raw 2 0x357ddf5 31 0x4b391936012b0229039a230a20141e481d141c141614130a0d02b119012e02]⟩,⟨2,0x288b97e0965397ab0b384,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x12a5df2b639ffcc6e51e4,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1c6e230a14d853d3cc990,0x100102111000,[.raw 2 0x37df57f 8 0x13b020131020204]⟩,⟨2,0x6199d3804dc920f220a20,0x100102111100,[.raw 2 0x37df55f 8 0x13b020204013102]⟩,⟨2,0x53bcf3f440b825d31d228,0x1000120111100,[.raw 2 0x1fdf55f 23 0x322e012b02210a2002190c1802100a0d28013713012f02]⟩,⟨2,0x3a52647839331b81bd37c,0x1001010211000,[.raw 2 0x1f77d7f 25 0x1380219354b2e012b012a64230a201e1d0a0e320232013215]⟩,⟨2,0x1948340e37b80cb60efb4,0x1001010112000,[.raw 2 0x1f775ff 8 0x138020135020204]⟩,⟨2,0x4d6b6fc095a05a1674ec,0x1001010110002,[.raw 2 0x1f775ff 13 0x1938012b012a19070135020204]⟩,⟨2,0x2560d744383f3c4438c54,0x1010010101112,[.raw 2 0x1df7757 23 0x5371431192e012b32230c2102190c160c103713012d02]⟩,⟨2,0x3308af4debb5478bfc4c,0x1001021010001,[.raw 2 0x1f7ddfd 24 0x133024b3a0539462f032b1a20041e021c3c10020f019b13]⟩,⟨2,0x185963949f0ec5c8a52bc,0x110121000111,[.raw 2 0x35ddfd5 27 0xb2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815013802]⟩,⟨2,0xf9eb0e49542c04f3cdf4,0x110121000011,[.raw 2 0x35ddff5 8 0x12f022404013402]⟩,⟨2,0x388cb783c5593b6fd9340,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x4f3a87088bce3e4b3550,0x101101010002,[.raw 2 0x375ddff 23 0x12d0205371431192e012b32230c2102190c160c103713]⟩,⟨2,0x24c567447ad1ae6581c4,0x100201111000,[.raw 2 0x37fd57f 30 0x13b0203db2e152b012a0a2101c81d0a180a1701d2140a1001d20e048d15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6242.length) := [(0xde65d88abfa661df0470,1,42),(0x2b1aafc962a3579bc9c90,13,14),(0x40e4616d2da1e5be164b0,13,50),(0x13f97d0849828c53ec7a0,13,53),(0x519c63668fdc8f52f75c0,14,14),(0x2124b67f15808fe0d328,14,16),(0x15c112d6fd6a8636f17e0,14,18),(0x2124b67f15808fe0d328,14,21),(0x2ba9beffd12680d935328,14,22),(0x4ab2ac01225eff8ca930,14,40),(0x913bdc4b5885800bbc648,14,53),(0x2fd824590cf9f3133c874,15,46),(0x66115e9bd76a8f17f898,16,16),(0x13808ce98a9930a3c9c50,16,22),(0xf3e66e29d9afcd758b9b8,16,33),(0x718a9b6281013e49b8fc0,17,17),(0x11c188412b62fe8a93680,17,19),(0x598666320ddff52608d0,17,29),(0x134cbfa47a8b4c91c966,17,43),(0x764779886ae5918260300,17,45),(0x89e34bf7a9c9e7a6cc620,17,59),(0x174d0216e2207bb69df7e,18,43),(0x124f424df8b042d46e738,19,54),(0x132341bd3863fad47e9c8,20,25),(0x7880a401ef9008a70720,20,43),(0x416283b2f12eff2b0f404,20,58),(0x123786db601edf1ae2828,21,29),(0x5d4b2c523535cf4b288,22,25),(0x133c3415b744fe7a724f8,22,30),(0x30859527aa178bc15e70,22,42),(0xefa17e7b84d6a6fe33e0,22,43),(0x1987a8866e31e021ebfe8,22,46),(0x37b90b821e5f49b3b1a64,22,47),(0x7cff1158d738180a2c9e4,26,54),(0x3ba4c1b5fea1be8dc7724,26,56),(0x3907503ab8d324d7bf9ac,28,58),(0x7b680239e29283b94bb28,29,29),(0x1249c1e0aecd8d3b852ae4,29,51),(0xdfc0ffe036178d1717890,29,55),(0x21570cebdae5946df77a0,31,32),(0xdad8d5e8283b92f3dea10,31,35),(0x1440075fb78997055f4cc,31,48),(0x859dfde042dfe5a0f3da4,31,53),(0x2a7978c3d7f6c9ee09ad0,32,32),(0xb66779e8b49008d2fbb8,32,43),(0x1abc6f993e08604d635dc,32,48),(0xd34cbda0136479a18e948,32,58),(0x49c7fed00a7a8b5fd232,33,43),(0x3bee04cdc470e38457af0,33,45),(0x232ce4121f8c8ed851a50,35,38),(0x13e7c65897d11d1097260,35,40),(0xafbdef48e4b69ad84ee,38,43),(0x49d620bc77b595d58a008,38,46),(0x220d77bf2fa9a3180fca8,38,53),(0xd8f14e01aafc259337da,38,59),(0xc6d6d319dce559be75fc,40,53),(0xb410a46a36c300eb04a6,40,56),(0x1030f7b7f840263f15da4,41,46),(0x555d1bc9e4be24a75ae4,42,46),(0x3308af4debb5478bfc4c,42,49),(0x8e224b17b79eb27153c4,42,58),(0x534bd8c45e5ed67e491,43,43),(0x2f728788274a7963c0a8,43,46),(0xa9f0cf95646abf68d970,43,50),(0x108159299141d6a7d0b05,43,53),(0x3308af4debb5478bfc4c,43,55),(0x44bc6a5f3fe0c8efff534,48,48),(0x1f29931579baef6682930,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t6242 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6242

namespace W113Vega13.C08.N6243
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6243
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6243.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x100b37c6770d64a8604,0x1001010121100,[.raw 2 0x1f7775f 27 0x1340228390535022b14241420161d02190210120e020d5a014117]⟩,⟨2,0xa45a1fcf6ae1bededc,0x1001010121110,[.raw 2 0x1f77757 34 0x13402010403a9391932122b022a01260a2101aa200a1f01aa1d01960e0a0d03db17]⟩,⟨2,0x3ae855bca8042e46dec,0x110201010001,[.raw 2 0x35fddfd 36 0x3a9391932122b022a01260a2101aa200a1f01aa1d01960e0a0d03db17012e0209020106]⟩,⟨2,0x2024e7480870ec53384,0x110201010011,[.raw 2 0x35fddf5 29 0x28390535022b14241420161d02190210120e020d5a014117012e020904]⟩,⟨2,0x351ae2239efe6b69b0,0x110101020001,[.raw 2 0x35ddffd 34 0x3a9391932122b022a01260a2101aa200a1f01aa1d01960e0a0d03db170134020104]⟩,⟨2,0xc3fe629001a68d0894,0x1001020111000,[.raw 2 0x1f7f57f 27 0x138020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x148d6fe1f510b9a0408,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3401962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,0x3b546a9da8798ce02a4,0x1000120111100,[.raw 2 0x1fdf55f 23 0x322e012b02210a2002190c1802100a0d28013713012f02]⟩,⟨2,0x5294d08a1f447c0614,0x101201010001,[.raw 2 0x377ddfd 23 0x12d021931192e012b02210a2002190c140c1028013713]⟩,⟨2,0x21ac178f9a5710686e8,0x1001010110002,[.raw 2 0x1f775ff 13 0x1938012b012a19070135020204]⟩,⟨2,0x6ac156bc8f5f51d9d8,0x1010210101100,[.raw 2 0x1df775f 33 0x3903703a92e102b01280a2101a0200a1501aa1401a0100a0f06d215012d020104]⟩,⟨2,0x26c7e8c111c8edd60,0x1010010101112,[.raw 2 0x1df7757 29 0xf3905360a310a2e012b1e230a2102200a1604150810040e2d19012d02]⟩,⟨2,0xf2007eb81c96c38804,0x110101001112,[.raw 2 0x35ddf57 13 0x1350202041938012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6243.length) := [(0x256fb3b4790e530b1d0,13,14),(0x68c9e026282ee9b2df8,13,17),(0xefd950984f06e30e790,13,35),(0x528b71791913162c9c,13,43),(0xacc5a350f3d66ededec,13,53),(0x2b48f7eef2cd5c3dc58,13,57),(0x115de9563a3a19e5420,14,14),(0xa6c6f6d9df0de93fd8,14,18),(0x582af2c2082a4dd0a40,14,22),(0x6d559b909e0a5ed7a0,14,30),(0x82b7be2e18a1d433d0,14,31),(0x1bfbc4ee69b2e0feb8,14,40),(0xf3f465408af08a4a6c,14,48),(0xed3b50324a6c4d1e14,14,53),(0x957aeea6894669f7c4,15,57),(0x487cc052c2c4eebd8,16,16),(0x2676795e229ad2cb1e8,16,17),(0x1f705971de287b7f558,16,33),(0x1144ee13335af495450,16,35),(0x90f980a58589dd7b0,16,43),(0x7ed3f28cac68df5c8c,16,50),(0x1b907d792d428cd4dac,16,53),(0x561424624749db8108,17,17),(0x3b18f41e2ae5257c290,17,24),(0x2c8562580baa1907680,17,25),(0x3604c8bb364060ac4f0,17,29),(0x5ab46d7eea705117c30,17,32),(0x2d039c8964e07ebafd0,17,33),(0x21742bb68431a2353a,17,43),(0x3def6e9398dd9e7902,18,43),(0x177b8e846afa9a0004,19,43),(0x1f1accbfdd298bb39f4,19,54),(0x3acd8a108c921f8c88,20,29),(0x9b09019222ed87dc724,20,57),(0x85db0112f9b16cbb30,21,29),(0xd7325af5b238a4c294,21,45),(0x79c2590f26e45997f28,22,32),(0x1c986c2021c9b9e2e10,22,51),(0x23142f5eb29ce574974,22,57),(0xa3cb748bda5d464978,24,29),(0x16a6fc19dcdd8a9b38,25,34),(0xf016df0dfcbc9464a4,25,56),(0xe2678f426e13583854,26,54),(0x2b5d5ee9ce1f113af78,26,56),(0x3bd6aa670c724763ad0,29,29),(0x16f91dba372b4ee98,29,43),(0x4100172d431d978fed0,29,46),(0x4c3a2cc69eafe2afa14,29,55),(0x32f5d0f97013e7e6380,29,57),(0x37462f79f46439e8bf8,31,35),(0x1cee694f4e4f34aac18,31,50),(0x39cd1287a7894fe015c,31,53),(0x7ccff12dc0ece344c8,32,33),(0x14b03445e7c1532e60,32,42),(0x391a8cda550fdef884,32,43),(0x95414c63f7b2ea7409c,32,45),(0x3c890e8050e5f078d90,32,46),(0x73d29e82705f6b91738,32,53),(0xafeabe098006a0efa,33,43),(0x1ee7dd1d1577ece4924,33,46),(0x201dc756ac6fb7bcf14,33,53),(0x1e079e9a7e94178bab4,33,57),(0x1121831d66e95a93094,35,40),(0x1de2f652c0553565664,35,41),(0x1fc2703201c488666c,35,42),(0x6242392f1fe9bb6a5a,38,45),(0xd350a05e01c11ac10c,38,46),(0x1326c854512039c6b50,38,57),(0xf9b5179e7b8a05648,40,53),(0x291a6520ccaaba8a66,40,57),(0x196d2b0a7f06786c98,42,56),(0xd29e5dce65d7f486f,43,43),(0x6cade228794d8f6bf0,43,50),(0xc71f899a6cc6b75d11,43,53),(0x1073ed451b7a68ddc3e,43,57),(0x26b4290fdfed29ec7ca,48,48),(0x120c1233f5af1412558,48,55),(0x361a29cc0458d65e636,53,53),(0x36c0dc1ec71be9731fe,53,55)]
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
theorem conclusion : AffineWireTree.Solves t6243 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6243

namespace W113Vega13.C08.N6245
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6245
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6245.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4e04e,0x11021000011,[.raw 2 0x3d7dff5 29 0x139020f3605330f2e0f2d012b0620021e021802110a10060e0a0b1919]⟩,⟨2,0x32bad,0x111201010001,[.raw 2 0x357ddfd 29 0x193819321930192e192d022b02261e1d0a1c0a147d1501380136012e06]⟩,⟨2,57915,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x2d371,0x1100120111100,[.raw 2 0x17df55f 29 0xf3605330f2e0f2d012b0620021e021802110a10060e0a0b1919013902]⟩,⟨2,0x1af61,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013802]⟩,⟨2,20249,0x110101000211,[.raw 2 0x35ddff5 6 0x13802013402]⟩,⟨2,34739,0x110101002011,[.raw 2 0x35ddff5 6 0x13502013402]⟩,⟨2,64107,0x1010010101112,[.raw 2 0x1df7757 23 0x5371431192e012b32230c2102190c160c103713012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6245.length) := [(5985,0,0),(11820,0,1),(12188,0,2),(12032,0,3),(11573,0,4),(11485,0,5),(11956,0,6),(11686,0,7),(11594,0,8),(11866,0,9),(11639,0,10),(11464,0,11),(11684,0,12),(5877,1,1),(11946,1,2),(11872,1,3),(11687,1,4),(11626,1,5),(11688,1,6),(11794,1,7),(11623,1,8),(11862,1,9),(11617,1,10),(11644,1,11),(11664,1,12),(6349,2,2),(12485,2,3),(11714,2,4),(11297,2,5),(11581,2,6),(11863,2,7),(11236,2,8),(12094,2,9),(11589,2,10),(11754,2,11),(11573,2,12),(6166,3,3),(11702,3,4),(11389,3,5),(11577,3,6),(11836,3,7),(11333,3,8),(11982,3,9),(11655,3,10),(11808,3,11),(11672,3,12),(0x19029,3,43),(0x2237d6,3,56),(5922,4,4),(11650,4,5),(11516,4,6),(11673,4,7),(11734,4,8),(11433,4,9),(11982,4,10),(12073,4,11),(11733,4,12),(6023,5,5),(11673,5,6),(11698,5,7),(11980,5,8),(11717,5,9),(11588,5,10),(11661,5,11),(11469,5,12),(6197,6,6),(11560,6,7),(11659,6,8),(11841,6,9),(11540,6,10),(10928,6,11),(12050,6,12),(5912,7,7),(11670,7,8),(11811,7,9),(11715,7,10),(11865,7,11),(11627,7,12),(5978,8,8),(11714,8,9),(11578,8,10),(11611,8,11),(11448,8,12),(6048,9,9),(11437,9,10),(11456,9,11),(11311,9,12),(0x1a48e,9,17),(0x29f10e,9,45),(5971,10,10),(11981,10,11),(12129,10,12),(6287,11,11),(0x283921,11,12),(0xc4aa8,11,17),(0x34ff9b,11,34),(0x371e7,11,43),(0x233b7d,11,46),(0x6bb5c,11,54),(58343,11,56),(6442,12,12),(0x1c14c6,12,33),(121,13,17),(0x90e28,13,53),(0x20c98,14,17),(3270,14,20),(0x50bfd,14,29),(0xc9b15,14,35),(0x2f131,14,53),(0x2b612,16,46),(69712,16,53),(29296,16,54),(0x50ea7,17,29),(0x2e9e4,17,32),(0x2fdca,17,44),(0x404f9,17,48),(78416,17,50),(35900,17,52),(0xe971d,17,54),(0x845d9,20,35),(0x1acd4,20,53),(0x3ca65,21,35),(0x151117,22,35),(70763,22,45),(0xd05d4,22,51),(0x46b7d,22,53),(44571,22,56),(0x1c34d,27,35),(0xff691,29,35),(43081,29,43),(0x49aa5,29,45),(0x51274,29,53),(14094,29,54),(0xfc7d7,32,34),(0xa54f0,32,35),(32126,32,43),(0x8113f,32,46),(0xf9a88,32,53),(0x40f7e,32,54),(0x23058,32,56),(0xabad7,33,34),(0x98012,33,35),(0xe14c7,33,46),(0x41808,33,53),(0x3b202,33,54),(0x8faf8,33,56),(0x1f08d,34,43),(63894,34,45),(0x723d5e,34,46),(0x4f74d4,34,54),(0x3f8c6a,34,56),(0x30564b,35,50),(0xe0388,35,56),(0x2a2ebb,35,57),(0x543de,39,53),(21133,43,44),(54208,43,45),(15168,43,48),(90969,43,50),(7889,43,52),(81759,43,54),(0x281113,46,50),(0xef641,46,52),(0x91b40,48,53),(0x8c3bc,50,54),(0xb645a,50,56),(0x8d231,53,54),(0xf5f5f,53,57),(0xf47a3,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x581bc,![1,0,-1,-1,-1,0,3,-1,0,1,-1,-4,0]),(729,![10,1,-8,-9,-15,4,34,-7,4,11,-12,-40,4]),(643,![4,-1,4,5,4,-14,10,-3,-14,-13,15,0,40]),(939,![20,10,40,30,-5,-16,1,5,-16,19,-8,-4,-10])]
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
theorem conclusion : AffineWireTree.Solves t6245 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6245

namespace W113Vega13.C08.N6246
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6246
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6246.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x23f015dd30d0ab866f0,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013902]⟩,⟨2,0x27333f744e5351c56b0,0x2100100111100,[.raw 2 0x37df55f 6 0x13902013102]⟩,⟨2,0x8a402120f43b1e84ad8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13102013902]⟩,⟨2,0x8d5ec01b58a5fb6cc08,0x111201010001,[.raw 2 0x357ddfd 29 0x193819321930192e192d022b02261e1d0a1c0a147d1501380136012e06]⟩,⟨2,0x10ec9026364fbd93b48,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x43d335594ae5e231320,0x2111001010011,[.raw 2 0x357ddf5 10 0x1380136013206012e02]⟩,⟨2,0x5fae648b246e9c918a8,0x1001010111002,[.raw 2 0x1f7757f 25 0x1963632346430642e082b03280a1a2816281202c513013802]⟩,⟨2,0x42d0332b38602ad1ef0,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013802]⟩,⟨2,0xc391ed66efe2875e390,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902012f02]⟩,⟨2,0x58869c7005fed398470,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13402012f022404]⟩,⟨2,0x8fb9432071673ec6608,0x1001010110002,[.raw 2 0x1f775ff 12 0x13302220401380135013406]⟩,⟨2,0x5148349ecdf490625b0,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x314ee1a0bd3f2a2d0,0x1010210101110,[.raw 2 0x1df7757 25 0x143814361931192e012b02210a2002190c140c103715012d02]⟩,⟨2,0x53e4463d6ddf3fab198,0x1010010101112,[.raw 2 0x1df7757 23 0x5371431192e012b32230c2102190c160c103713012d02]⟩,⟨2,0x132b6a6eefc645f7d58,0x110101001112,[.raw 2 0x35ddf57 12 0x13801350134060133022204]⟩,⟨2,0x4e6c2b9d4d5378fddc8,0x101201010001,[.raw 2 0x377ddfd 25 0x12d02143814361931192e012b02210a2002190c140c103715]⟩,⟨2,0x53406a3daaa6f504b8,0x110101000211,[.raw 2 0x35ddff5 6 0x13802013402]⟩,⟨2,0x338bdf8aac42b2ef1f8,0x110101001012,[.raw 2 0x35ddf77 11 0x135021934012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6246.length) := [(0x988918c6464b02194a8,13,53),(0x8d818a2226869536160,14,14),(0xbef6f1b07cf1551ff8,14,43),(0xb3925069c5b62e8bf10,14,53),(0x1048bcc2a0ad74cc5930,14,57),(0x11c4da15f543d832b478,15,46),(0x13efa514880291f0dcb8,15,53),(0x30d6078813acdf223d6,15,54),(0x8b0da26d7821f823980,17,17),(0x113af5b41ba2d18057d0,17,25),(0x69e526238076dd46dd0,17,35),(0xee8bb361cc6a381d20,17,43),(0xd0ad8c8ff176aba11e0,17,50),(0xe651e81cb8ec6ea8ba0,17,54),(0x1d91890516fd5a505040,17,55),(0xeb31b67f297759aaf30,18,35),(0x1dd1069a87a43d817ce,18,54),(0x4864cb5601385611b0,19,43),(0x33be9642a2cb6cf4f40,20,25),(0x65cd48c168126aba0c0,20,32),(0x1558ac87ffbba4ddbce0,20,35),(0x8d82507276981c44b8,20,56),(0xe3a72b79e253154030,21,22),(0xab14dcba1481e0ab68,21,55),(0x31a8cb35e927e174d70,22,25),(0x2ea7908ca4b928ffb40,22,32),(0x4b3d06b096474e14ba0,22,33),(0x109f4c487c3daf9a5530,22,35),(0x3693a61fd580921b8398,22,51),(0x1c259ade5882109e7f0,22,56),(0x208ccf0f1c307e3c1f80,24,45),(0x1a590b3e954df5291a0,25,29),(0x408f0ef759353819ec8,25,50),(0x13d86f286dde77496230,26,35),(0xde9dd24c9550ba5a9d8,27,45),(0x3aaef67d8110c2b4fd0,29,29),(0x71359de677e0ff58c20,29,32),(0x201bdf52d0a104872650,29,45),(0x3a18184ad32da91836c0,29,51),(0x208f270805593c24aa8,29,55),(0x147819bb92930da26450,31,48),(0x8b5ca5d068c00e9b150,31,53),(0xdbe91011725c38455e0,31,57),(0x790ca757b9ce5ebc910,32,55),(0x194e7bce347a7571ae0,32,56),(0x18afd93066c597bf2940,33,35),(0xc16c6fe26fc51b456c0,33,50),(0x2987f485f24b5c3adb88,33,53),(0x1c589f1e262cc9f7280,34,43),(0xa431aeee08311058348,35,38),(0x5d2ab8f79594cd37080,35,41),(0xbcf70674057ac428f98,35,43),(0x4b1e1c209f85530df4,38,45),(0x3dae31dec7b818f5cc0,38,46),(0x424721fc0a806a88a48,38,53),(0xe0020cf07b7ec9380,40,46),(0xe098e3a728b3d7fc0,40,53),(0x279ef6e845468cecb51,40,54),(0x33bb69227d496d40be4,43,45),(0x9ccaa07d6f724c4d0,43,46),(0x1f4af1bb24a2b729dc0,43,48),(0x3844b4eae8999c7da88,43,53),(0x42b886a0b30e370f230,43,54),(0x6a814295641decd686c,43,55),(0x886a807d5caa6599fe0,43,57),(0xe0bae4a3cc595961014,45,45),(0x1cdf3d909cbe1a11756c,45,48),(0x18653f626b2194827a90,48,48),(0x669cf0b0e2f2d4bbe28,50,51),(0xf96f98554642c7de13c,54,54),(0x15d6dc827ff90b6081ad,54,57),(0x14b9fa4160b390056f00,55,55),(0x446d4901fdebfcbd078,56,56),(0x743c750b6a187302c7a0,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t6246 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6246

namespace W113Vega13.C08.N6249
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6249
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6249.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x858c7b68ed6ab10,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013802]⟩,⟨2,0x1d77ee2da21cf56c,0x111201010001,[.raw 2 0x357ddfd 30 0x643619321930322d032b032805266e1d0a1c1418141602f717012e020104]⟩,⟨2,0x6d31cdbd41f5324,0x2111001010001,[.raw 2 0x357ddfd 8 0x13202012e020104]⟩,⟨2,0x88fa7f30e083e3c,0x2111001010011,[.raw 2 0x357ddf5 8 0x132020104012e02]⟩,⟨2,0x11cae9fb112667c4,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13102013802]⟩,⟨2,0x1db554552d79fb40,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802012f02]⟩,⟨2,0x7739696dae938cc,0x1000120111100,[.raw 2 0x1fdf55f 23 0x1933192e012b02210a2002190c180c1028013713012f02]⟩,⟨2,0x1254dd1c035bc750,0x1101201010001,[.raw 2 0x177ddfd 10 0x1380131012d06012702]⟩,⟨2,0x1d3a80e5cb3bc3da,0x1001010111200,[.raw 2 0x1f7757f 8 0x134020136020104]⟩,⟨2,0xa82d412ec593934,0x1001010110002,[.raw 2 0x1f775ff 10 0x1330222040135020204]⟩,⟨2,0x8c9426b26595cb6,0x1001010111002,[.raw 2 0x1f7757f 14 0x1370133012e0222080136020104]⟩,⟨2,0xa3f8e66eebc710c,0x1010010101112,[.raw 2 0x1df7757 31 0x53505334131462e032b0182231c210420041922162010020e019619012d02]⟩,⟨2,0x5456d0a258902e8,0x110101000211,[.raw 2 0x35ddff5 8 0x136020104013402]⟩,⟨2,0x7a0d30c20807b5a,0x110101002011,[.raw 2 0x35ddff5 6 0x13502013402]⟩,⟨2,0x35f68fb2c08150a,0x110101001012,[.raw 2 0x35ddf77 11 0x135021934012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6249.length) := [(0x149a86b03292a348,1,17),(0x11cae437f7668ba0,1,18),(0x60b207b304230c4,1,48),(0xf7b0cabd767a0df8,1,56),(0x10fc6b3b1e2d405e8,2,45),(0x7b064dfc9552290,6,20),(0x3d6b5dd7735b9798,9,32),(0x103f2aa17f4d773c,9,43),(0x1ff9a3d95f5de38c,9,44),(0x1310a0486037fc780,9,51),(0x33b7ad1bf5eea224,12,43),(0x3daa0b64b83cfae,13,46),(0x1edb0cbfdd9eed98,13,53),(0xf590424d9e33ae0,14,14),(0x4a9a0201c032bb0,14,48),(0x49a186cfb4317a54,14,53),(0x38694ce06247dc,14,54),(0x8dbc47c6de9c598c,15,35),(0xccbfb07b84731bc,15,46),(0x3b55353701c655c2,15,53),(0x3c2a5a2be1f31484,16,35),(0x54c2bb11a6ae388e,16,53),(0x125a10fc83283750,17,17),(0x5d2fea15cc9f3a68,17,35),(0x3031b3da21d32410,17,45),(0x10cb52021d3478718,17,49),(0x67468b58933f0a3c,19,35),(0x202d0d0698b5c964,20,35),(0x14a3232541f3d568,20,44),(0xc1da480138c53c8,20,51),(0xa76874dfefda5260,22,35),(0x261deaa83b3ed2dc,22,51),(0x6372e528887dbba,22,53),(0x281e862b206aa9d8,29,44),(0x30bb49cada77ba2,29,46),(0x1529f0ee19accf88,31,48),(0xa72b1ce4b599b04,31,53),(0x141d8b4e4788c460,32,34),(0x67abd22ae7c6db4c,32,35),(0x92a90241a9d5dda,32,46),(0x143a1a4d5c449fc8,32,49),(0x5d37159da57cbb58,32,53),(0xb3276a0a78769540,33,35),(0x46ca8867748361a,33,46),(0x572951f932625d4c,33,53),(0x1f8c094dee1669328,34,51),(0x7dbffbdba6fbb164,34,52),(0x1f31f5e62f47748,35,42),(0x9e4971905a61e3a,35,43),(0x7a6b417674cdf58e,35,50),(0x9e87efbc8ce8523,38,46),(0x2907fb3fe167cc1a,39,46),(0x9a1eec6fca5438c,43,44),(0x75cea39e183e5d2,43,45),(0x1b0945274eca45e,43,46),(0x5e7c4af2f2b4e32,43,48),(0x38012c4c63a3f06,43,49),(0x3616fe031b88a90,43,50),(0x195978e5605dfc6,43,51),(0xb2b0b5811ea8517,43,53),(0x9742556651d33470,44,44),(0x10f7ca864db70196,44,45),(0x23c03a90ee65c104,45,45),(0x175b65d47e86a175,46,55),(0x14134c781b123962,47,47),(0x80c86bb266d02618,47,48),(0x763de0e20f1bb31e,49,49),(0x82edfc01fc1642ff,49,53),(0x4923b3c40de2701a,50,51),(0xc99be8a37900301e,51,55),(0x1fd2d7792e25f2c6,51,56),(0x1966cb3ff348fc5f,52,52),(0x20a757aa5366dfc9,52,55),(0xaa968011646fb7e2,52,56),(0x585478f973a8a7a4,54,54),(0xe76ac3376581652,55,56),(0x1845dadc8e61d9a4e,56,56)]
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
theorem conclusion : AffineWireTree.Solves t6249 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6249

namespace W113Vega13.C08.N6250
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6250
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6250.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x16a4ba4d,0x11021000011,[.raw 2 0x3d7dff5 25 0x1380214330f2e012b0620021e081802110a10460b1e012815]⟩,⟨2,0x21ee71b,0x1121001010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x10396aed,0x111201010001,[.raw 2 0x357ddfd 30 0x643619321930322d032b032805266e1d0a1c1418141602f717012e020104]⟩,⟨2,0xae90c,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x872f6a8,0x1100120111100,[.raw 2 0x17df55f 25 0x14330f2e012b0620021e081802110a10460b1e012815013802]⟩,⟨2,0x3efe8f7,0x1001010111200,[.raw 2 0x1f7757f 8 0x134020136020104]⟩,⟨2,0x187b89c,0x1001010111210,[.raw 2 0x1f77577 8 0x134020104013602]⟩,⟨2,0x275e124,0x1010010101102,[.raw 2 0x1df775f 29 0xf380a3705360f32282e012b1423042006160610020e1e17012d020104]⟩,⟨2,0x2325b41,0x110101002011,[.raw 2 0x35ddff5 6 0x13502013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6250.length) := [(0x2fcc5,0,0),(0x5f89a,0,1),(0x5f822,0,2),(0x5f82e,0,3),(0x5f8e5,0,4),(0x5f8fe,0,5),(0x5f9b0,0,6),(0x5f846,0,7),(0x5f881,0,8),(0x5f8ea,0,9),(0x5f8b7,0,10),(0x5f814,0,11),(0x5f8e6,0,12),(0x2fc81,1,1),(0x5f8e5,1,2),(0x5f8b9,1,3),(0x5f870,1,4),(0x5f8b0,1,5),(0x5f8db,1,6),(0x5f8dd,1,7),(0x5f8e0,1,8),(0x5f8ca,1,9),(0x5f8eb,1,10),(0x44da7e47,1,11),(0x5f8dc,1,12),(0x5f2a3e5c,1,16),(0x1ae1a24d,1,17),(0x1255dbc0,1,24),(0xf08ab18,1,26),(0xb8f4694,1,32),(0x1c250c5b,1,33),(0xcf13cd9a,1,34),(0x3d26e529,1,44),(0xbad8eee,1,54),(0xe31505ae,1,55),(0x2fc20,2,2),(0x5f88d,2,3),(0x5f8c1,2,4),(0x5f8f0,2,5),(0x5f870,2,6),(0x5f8fe,2,7),(0x5f90e,2,8),(0x5f837,2,9),(0x5f91f,2,10),(0x5f989,2,11),(0x5f9c1,2,12),(0x37e7a3e,2,54),(0x2fcaf,3,3),(0x5f99c,3,4),(0x5f887,3,5),(0x5f6dd,3,6),(0x5f986,3,7),(0x5f8a3,3,8),(0x5f841,3,9),(0x5f932,3,10),(0x5fb14,3,11),(0x5f935,3,12),(0x2fcd5,4,4),(0x5f8b6,4,5),(0x5f785,4,6),(0x5f91d,4,7),(0x5f836,4,8),(0x5f925,4,9),(0x5f8d3,4,10),(0x5fa58,4,11),(0x5f863,4,12),(0x2fc6e,5,5),(0x5f96a,5,6),(0x5f88c,5,7),(0x5f8ff,5,8),(0x5f8cc,5,9),(0x5f8a3,5,10),(0x5f7d0,5,11),(0x5f8b6,5,12),(0x2fe3a,6,6),(0x5f763,6,7),(0x5f9a1,6,8),(0x5f8c0,6,9),(0x5f83d,6,10),(0x5f47a,6,11),(0x5f934,6,12),(0x2fcb1,7,7),(0x5f8a0,7,8),(0x5f8ae,7,9),(0x5f90d,7,10),(0x5fa72,7,11),(0x5f8ce,7,12),(0x2fc98,8,8),(0x5f8df,8,9),(0x5f8bc,8,10),(0x5f813,8,11),(0x5f8c7,8,12),(0x2fc29,9,9),(0x5f8d5,9,10),(0x5f88e,9,11),(0x5f968,9,12),(0xdd347107,9,45),(0x2fc6e,10,10),(0x5f959,10,11),(0x5f891,10,12),(0x2fed9,11,11),(0x5f804,11,12),(0x55937344,11,16),(0x14d50322,11,17),(0xfcebeccf,11,34),(0xc4af8cb,11,43),(0x71552494,11,50),(0x155d1e29,11,54),(0x2fc05,12,12),(0x2f3ff4c,12,32),(0x4f1dd8d,13,17),(0xe68362,13,43),(0x8dbb716,14,20),(0x5f90098,14,29),(0x46f1e53,14,32),(0x366e29ca,14,35),(0x21ae0d10,14,53),(0x15a1f175,14,54),(0x206e835,14,55),(0xfe54a52,14,56),(0x5629b2,15,43),(0x8ba446f,16,35),(0x110af3b,16,43),(0x3a3f3045,16,46),(0x2388b708,16,53),(0x2215f915,17,34),(0x84742d1,17,44),(0xa3a995d,17,45),(0xe7b1ae8,17,51),(0x3ec3c72,17,52),(0x229cf36f,17,55),(0x91f272,18,43),(0x6f3731cd,20,35),(0x172c17d2,20,53),(0x14ccd40,22,45),(0x39558dae,22,51),(0xe5b089,28,43),(0x4115706d,29,35),(0xd436c2,29,43),(0x14837552,29,53),(0x47ef01d4,32,34),(0xdf71589,32,35),(0x2df80465,32,46),(0x43fcebfe,32,53),(0x1e0fa50d,33,34),(0x1d8c0c5b,33,50),(0x10302faa,33,53),(0x14fb8ade,33,54),(0x6489f74,34,43),(0x195ccb96f,34,46),(0xeb437583,35,35),(0x32f4c4d,35,43),(0x6342cec8,35,50),(0xa167ae99,35,54),(0xe7c440ce,35,55),(0xf54750fa,35,56),(0xb6c148,43,50),(0x2413487,43,53),(0x2e3b3d4,43,55),(0x2c4f6a01,45,45),(0x1d55866a,45,55),(0x37283c0f,45,56),(0x1d4e23f5,46,50),(0x5baad1cb,46,54),(0xd7dbef17,46,55),(0x3fd8c01e,50,53),(0x4c63930,52,53),(0x1750489b,52,54),(0x1878cfbe,53,55),(0xc9bb9615,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x278364,![6,0,-3,-17,-13,7,35,-13,7,2,-5,-40,4]),(0x8814a,![11,0,36,23,-8,-7,1,3,-7,24,-8,-12,-40])]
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
theorem conclusion : AffineWireTree.Solves t6250 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6250

namespace W113Vega13.C08.N6251
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6251
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6251.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x391edb2b93e93f0,0x111021000011,[.raw 2 0x357dff5 23 0x12f021933192e012b02210a2002190c180c1028013713]⟩,⟨2,0x846bd15f3aacb8,0x2111001010011,[.raw 2 0x357ddf5 8 0x132020104012e02]⟩,⟨2,0x4fe6dc2d6a3396c,0x110201010011,[.raw 2 0x35fddf5 27 0x19371935012b02210a200c1d021902100a0d28013715012e020904]⟩,⟨2,0x1d285034c38c02c,0x110201011001,[.raw 2 0x35fdd7d 15 0x1935012b0126190701370209020106]⟩,⟨2,0x203e0d6648e2344,0x1000120111100,[.raw 2 0x1fdf55f 23 0x1933192e012b02210a2002190c180c1028013713012f02]⟩,⟨2,0x141787fdb3f5094,0x1000120111110,[.raw 2 0x1fdf557 24 0x1933192e012b02210a2002190c180c100196013713013002]⟩,⟨2,0x250a4a0f3a5ecd8,0x1001010121100,[.raw 2 0x1f7775f 25 0x1340219371935012b02210a200c1d021902100a0d28013715]⟩,⟨2,0x28e5865599b638,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x9cf84668434c8,0x110101020011,[.raw 2 0x35ddff5 25 0x19371935012b02210a200c1d021902100a0d28013715013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6251.length) := [(0xc4bdc2bb2a11f00,1,17),(0x15b35a2b69f0930,1,18),(0x2abca553ff60830,1,19),(0x18c2c51f25a3e00,1,22),(0x4a1224ee12cd7c,1,42),(0x56c2c846d328d4,1,43),(0xd3420a4c315a80,11,14),(0xd586902185a440,11,33),(0xd586902185a440,12,16),(0xfc57a7c1d53410,13,14),(0x39bbda376c811d0,13,17),(0x1e964d79de1060,13,43),(0x1112def86f64e2d0,13,53),(0x3c14832749475c0,14,14),(0x85549426265350,14,16),(0x24d59722a4a9ae90,14,35),(0x7b5166abf524764,14,53),(0x3e56954881c28f0,15,46),(0x1df6fa3451ea698,15,50),(0x1a524c589a91888,15,52),(0x522db729d58070,16,17),(0x4436f7f2c769f50,16,35),(0xb53e97c224acb8,16,43),(0xdc91d8fbc85940,16,46),(0x1e1b3cfad614e00,16,50),(0x1261572776bca1c,16,52),(0xad38d8802943e64,16,53),(0x51cb0cab336c70,17,17),(0x51cb0cab336c70,17,20),(0x7ce23a63bd07b0,17,25),(0x3be1ac17f5db0e0,17,29),(0x3c6d4d12f51ad10,17,32),(0x6880306830f258,17,43),(0xd284b97a8df5f0,17,52),(0xd154b5d306f680,18,35),(0x8ce7aa491a91dc0,20,55),(0x5f84ff2af0717a0,22,32),(0xb135a05ffeb6068,22,51),(0x864d99f6b907080,22,53),(0xe94ef66830b500,24,51),(0x4819d7d74c0330,25,43),(0x3c12372f27ff498,25,50),(0xd46027a7dad260,26,32),(0x17c6101ce7f1a1c,26,53),(0x3f89240ed5ab420,28,35),(0xe923f38a002b26,28,53),(0x7d593f36bb4cd8,29,45),(0x49a6a60f68e60b0,29,51),(0xc97bc90eac2760e,29,53),(0x75988fac5370f38,29,55),(0x87f3dea27cacca0,30,35),(0x5e725c4e1868c70,32,35),(0x8121884010ff0,32,43),(0xee3bcee400ca5e8,32,45),(0x67b956c3f117944,32,46),(0x29ebf08310957d8,32,50),(0x14cad68f0c9b6986,32,53),(0x2dadbd030ea9174,32,55),(0x949f782ee172260,33,35),(0x225309c92b66b0,33,43),(0x20b2045eb28aca4,33,46),(0x122646ac1769cc0,33,50),(0x50c3b21c662217a,33,53),(0x860320b974318e4,33,55),(0x25a649a235d3e4,35,40),(0x21bdffb6bbca844,35,41),(0xf75b6bdfa848,35,42),(0xf232a86c29fe40,35,43),(0x815019eb5a41a,38,46),(0xdb244aca02a5da,38,52),(0x11af725b166ba32,38,55),(0x6d78547d988c05,42,53),(0x122d82c6f172f4,43,43),(0x586d5c08417f9c,43,50),(0x9c91c551ac2da3,43,53),(0x1aa578dad5e563b4,45,51),(0xaf4c8ad0e6c3df0,46,50),(0x1b90dbe3e3809a0e,46,52),(0x298b2fda0b0f586,52,52),(0x4369b2ef0931328,55,55)]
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
theorem conclusion : AffineWireTree.Solves t6251 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6251

namespace W113Vega13.C08.N6252
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6252
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6252.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x626ee6395e84915e,0x111021000011,[.raw 2 0x357dff5 23 0x12f02322e012b02210a2002190c1802100a0d28013713]⟩,⟨2,0x5972bea641e1cb8,0x1121001010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x7808fd710322ed2,0x2111001010011,[.raw 2 0x357ddf5 8 0x132020104012e02]⟩,⟨2,0x8082ce08e51ebbc,0x111021010011,[.raw 2 0x357ddf5 23 0x322f012b0a20021e021d021a0a180c0d28013713012e02]⟩,⟨2,0x93235894c5fecea,0x1001010111102,[.raw 2 0x1f7755f 31 0x3a93003a92e2e2b062a23263c1f04881a01e6163c1201aa110dbd15013402]⟩,⟨2,0x6bbfff95d6040ff0,0x110201010001,[.raw 2 0x35fddfd 15 0x1934012b01261907012e0209020106]⟩,⟨2,0x621584d707ea565c,0x110201010011,[.raw 2 0x35fddf5 27 0x1934012b322402210a200c1d021902100a0d28015015012e020904]⟩,⟨2,0x66ba9b7a1b69009e,0x1000120111100,[.raw 2 0x1fdf55f 23 0x322e012b02210a2002190c1802100a0d28013713012f02]⟩,⟨2,0x1bd4a4181e2f7cc0,0x1001010111002,[.raw 2 0x1f7757f 12 0x13302220203060134020204]⟩,⟨2,0xbfe0b529075e188,0x1001210101110,[.raw 2 0x1f77757 15 0x12e02090201061934012b01261907]⟩,⟨2,0x534a34a8f1938b6,0x1010210101110,[.raw 2 0x1df7757 23 0x1931192e012b02210a2002190c140c1028013713012d02]⟩,⟨2,0x1cfda406011205dc,0x1001010110102,[.raw 2 0x1f775df 23 0xd2b072a012602ac230a1a78183c0e02c50f0134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6252.length) := [(0xdb78f63d9e1b5d24,1,17),(0x1f036932013024b64,1,19),(0x40f1732f34f9762c,1,20),(0xcd55ea7bbcedee0,1,22),(0x479a80dc9d8a14bec,3,13),(0xed4a3c363742980c,3,14),(0x2761b41297499d14,3,18),(0x1f17186accf6eb74,3,31),(0x22094d73b54c5f3b4,3,33),(0x141023c10a5e11fa,3,40),(0x5f4641a9f700a73cc,9,51),(0x2761b41297499d14,11,14),(0x30d1895c2b177024,11,33),(0x30d1895c2b177024,12,16),(0x2ae4cfb81916dce8,13,14),(0x7eef2ccb7749b5b4,13,17),(0x23c4bda8a0d5d7e50,13,35),(0xdf9051c8a069708c,13,46),(0x17e2b39e07cf90006,13,52),(0x711930c149c579dc,14,14),(0x41264bfe05a3258,14,32),(0x2d7c83cac4ceb00b4,14,35),(0x20ff2f37b20c5e4,14,43),(0x5ccffa56e6cad8c,14,46),(0x4254dd3e52958d0,14,50),(0x13b0da094ba4ce8a,14,51),(0x115a7fbf35ffcf1b8,14,52),(0x1868c4ae158bb812,15,46),(0x7a0bd7666bba985a,15,52),(0x30d1895c2b177024,16,35),(0x17cd078d6d239eb6,16,43),(0x61deb682d73251ee,16,50),(0x5ab29da0b2daae28,17,24),(0x52934ca212c2d940,17,29),(0x87bad1b05d20ee4c,17,32),(0xb1a62797112e9c6,17,43),(0x1a073074cb7e1b8e,17,50),(0x1868c4ae158bb812,17,51),(0xe68de1583911d068,18,35),(0x1a7b5ad17e48da8,18,43),(0x145e31fec71495262,20,46),(0x9ca548cbfae34be8,22,32),(0x5a4c42ffdfb48c14,22,35),(0x92749c148146506c,22,51),(0x749e965fb693ae6c,22,52),(0x496702b79913478,25,43),(0x452fd2be5f8180ca,25,50),(0x40f2260fe77418b4,26,32),(0xca1217f523590f30,28,35),(0x19360159368aff2c,29,46),(0x7a0bd7666bba985a,29,51),(0x1009ab506db8678b4,29,52),(0x12ec6265190874788,30,35),(0x7efd52add9368c,31,50),(0x44785f36da094c3c,32,35),(0x4fdbf7352872ec4,32,43),(0x1733e85886a9093c4,32,45),(0x12fd55b92f062b4b8,32,46),(0x28fc788113fe55ec,32,50),(0x158fdca1a123315c8,32,52),(0x11dc3876a1708a490,33,35),(0xa87831776af9a874,33,46),(0x1c6f651b20c435de,33,50),(0x181919a082c887bd2,33,52),(0x1d5f9ffec6da6d30,35,40),(0x528090114732da0,35,43),(0x2317a77991a02a11,38,46),(0xa24cd0b35a0e8c1,38,52),(0x277d1c3a1b13bf5,43,43),(0x7fbf177d3a534fe,43,46),(0xb889ee65612aab5,43,50),(0x23d4181dd6282d92,43,51),(0x17e1d83058d58f0e,43,52),(0x1311d9a800d527ce1,45,51),(0xc64ba0c172ae5fe2,46,50),(0x60d251c995c2a77,48,48),(0x25401b29ae5ad44b0,48,52),(0x47b5396b2b3a0ada,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6252 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6252

namespace W113Vega13.C08.N6257
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6257
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6257.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x959c503ddd8c623e31ff2d4,0x2100100111100,[.raw 2 0x37df55f 10 0x1350132012e06013102]⟩,⟨2,0x3bb3a1d0bf7601d69b91d10,0x100120111100,[.raw 2 0x37df55f 31 0x3c23502ac3002932e0b2b06260a1f321e0a193c180a0f320d03c217013102]⟩,⟨2,0xdc688ab3299cacf5d9d7d00,0x120100111100,[.raw 2 0x37df55f 11 0x1933012b01261907013102]⟩,⟨2,0x12a1738fe45e72869bcdd5be,0x100102111100,[.raw 2 0x37df55f 19 0x53705350a2e052d06200219020e0f0f013102]⟩,⟨2,0x11bca18e3d63af8927a0e106,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350132012e06012f02]⟩,⟨2,0x12f9af0b33d5d5b9eba933b4,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x159382848ad06ba170b04c7a,0x1000120111100,[.raw 2 0x1fdf55f 23 0x19361e2e012b02210a2002190c180a10020f3c13012f02]⟩,⟨2,0x1bdc9387beaee877a0d83d68,0x1011012000011,[.raw 2 0x1d77ff5 19 0x13102053705350a2e052d06200219020e0f0f]⟩,⟨2,0xafd82f8f9addca8ff83382,0x1011021000011,[.raw 2 0x1d7dff5 31 0x1310203c23502ac3002932e0b2b06260a1f321e0a193c180a0f320d03c217]⟩,⟨2,0x15dcddde4a303dbb94ed0f06,0x111201010001,[.raw 2 0x357ddfd 31 0x293327d307d2e02932d0b2b06286e2001a01d3c1b6e1406b915012e020104]⟩,⟨2,0x5141bd64227fdc6b5162e7c,0x111001210011,[.raw 2 0x357ddf5 25 0x3237022a032902ac232820461d141a14160a0d01e113012e02]⟩,⟨2,0x29a612e6a6d8fa4f989f0fb2,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x9ca100421984f60d1c2a1b4,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x1ad7e4ed5266a6d1bae96be,0x101201010001,[.raw 2 0x377ddfd 23 0x12d021931192e012b02210a2002190c140c1028013713]⟩,⟨2,0x146fcc11380ef8da7cd8e968,0x1101001012001,[.raw 2 0x177ddfd 10 0x1370132012e06012702]⟩,⟨2,0x52c73f927ad8403cfa693aa,0x100101211100,[.raw 2 0x37ddd5f 21 0x53705350a2e052d06200219020e0f0f0131022204]⟩,⟨2,0x718acc8e5c4d2709526e414,0x1001011210001,[.raw 2 0x1f75dfd 19 0x1930192e022b02261e190a150a12640f013302]⟩,⟨2,0x24ba3c246786122878b4a34,0x1001011020011,[.raw 2 0x1f75ff5 11 0x136021933012b01261907]⟩,⟨2,0x15fee27e69e31018a882ee64,0x1001021010011,[.raw 2 0x1f7ddf5 36 0x1360219350a94330aad30058a2e1a2b012a0a1f028e1e0a1c028e180a1602980f0fe919]⟩,⟨2,0x199fb5463299d9739c394cd8,0x1010010101112,[.raw 2 0x1df7757 29 0x53246314b2e032b018c231e210220021f041922162010019b17012d02]⟩,⟨2,0x17aa57c8002651ce952bff12,0x1011010200011,[.raw 2 0x1d77ff5 21 0x131022204053705350a2e052d06200219020e0f0f]⟩,⟨2,0x15eccfa2a6e2098852b5b30,0x110101010102,[.raw 2 0x35ddddf 29 0x1962e072b012a01260a213c203c1d3c0e01af1101370131012e022208]⟩,⟨2,0xdf05d662a05591fb786a81e,0x1001010101012,[.raw 2 0x1f77777 29 0x1370131012e02220801962e072b012a01260a213c203c1d3c0e01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6257.length) := [(0x29ace5a60b786580d2c6716,2,42),(0xfbc1de66d667b08b73a93d0,13,13),(0x180c38af48907eaece85594,13,14),(0x645e0c55c5589cf24fe8460,13,48),(0x37fb5220062d1ebf1086d4ce,13,49),(0x24dc1ced2a3b9a1c950c0744,13,55),(0x1681b205e5670da4ae6e63a4,14,14),(0x8a0f3948cafc95305eba2c8,14,18),(0xdc0f64ad76c7ac19921d134,14,31),(0x3aea64aa3774287f0d2532,14,40),(0x370ae296e12c3b26de797c6,14,43),(0x17fc6face33487e081476008,14,55),(0x6288f7425ff56a578bda166,15,43),(0x8d693c1c8d0821c2dae84bdc,15,46),(0x47ebf7b5a44fc3dca9a707b4,16,16),(0x55941b07430099688752d4a,16,43),(0x2325818acb746cf8b1f44bc8,17,17),(0x1a9c5402ea5663f2edcaee68,17,19),(0x9bc78ff4086b6b1358bdc7c,18,43),(0x50342194521aaca9dfc2d8e6,18,52),(0x77f743f996b8938d5e9ea7c,19,24),(0x1f8399bac8ba9036c676ea,20,43),(0xdccd579edd6094d8b4f2408,21,21),(0x1debf968cfe129194071cdd0,21,22),(0x4fab1219a0cda97c99ab5bd6,21,45),(0xa3af891234b6bd39bb53df4,22,22),(0x74c6ef5c6bd3e2f862cb34,22,25),(0xffdd10bb44d9facc1f6a44c,22,31),(0x33621152fa39f6d3dd4cc888,22,46),(0x2134c6439b4406404cdcc572,23,55),(0x335dbcdda278f76583395608,24,25),(0x1d418f8db47f913756d9f46c,24,29),(0x12b9b6decf78535efcbc176,24,43),(0x5621618177020770725b07b2,26,55),(0x11fe424ddbabb6e6d736585c,27,29),(0x1775290a66afa33f53b3f4,27,43),(0x9fed2cbe1f0c97f4b20e118,28,32),(0xa90b89b8506ffe5f20271c,29,29),(0x8da854647b47da0143b5d526,29,45),(0x1929cc6608f0758876fd53f8,30,51),(0x1163a6aded94fa4191fcea40,31,48),(0x2226c4b4592409fcc2696e16,31,50),(0x418afd24af00810f5386c80c,31,51),(0xcd006c7bad7bb947007740e,31,55),(0x101bc06ce05d3be0c58e8dac,32,32),(0x3867b75d991eb79d8bbc7b2,32,41),(0x2e03248b5c374f7f40abdf3c,32,44),(0x98fab04a8d3625042fff33e,32,51),(0x3bf9e0c674f477778f060a80,33,48),(0x3004eb328bcb5d8e3a485786,33,55),(0x4fad43579a8f899a7269df4,35,38),(0x2a4e3f98f76def917217440,35,40),(0x38dce995197597a1c32e52,38,43),(0x39c860fb9a9acef2e14be65a,38,46),(0xe54a67a221aa22e9bca99f1,38,48),(0xc222866012d0f488a31cf4b,38,51),(0x131c5a356d15dc68e6feb3c1,38,55),(0x8982839aee75c736ad33ae,40,43),(0x443bd667c9b478633c0c577,40,49),(0x978438d92c5669b24bfed9,40,52),(0x89e8b1f75165a7ace559eb3,40,55),(0x37a869e4dddd4d31bde5431,41,46),(0x3630b93fc5044c03c4bfdc3,41,48),(0x84f364e4ed69710c907c3f9,41,49),(0x278acb861612436b05f3bf,42,43),(0x57cd0abed04563bfa929957,42,46),(0x98880c44f529e7073dbc3c4,42,55),(0x3b1e85f2ee0b3dbbb144e5,43,45),(0x5c61d4effb60412777208e6,43,51)]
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
theorem conclusion : AffineWireTree.Solves t6257 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6257

namespace W113Vega13.C08.N6258
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6258
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6258.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,28743,0x120100111100,[.raw 2 0x37df55f 11 0x1933012b01261907013102]⟩,⟨2,0x365b9,0x2100100111100,[.raw 2 0x37df55f 10 0x1350132012e06013102]⟩,⟨2,0x251cd,0x1021011000011,[.raw 2 0x1f75ff5 11 0x131021933012b01261907]⟩,⟨2,36794,0x2011011000011,[.raw 2 0x3d75ff5 10 0x1310201350132012e06]⟩,⟨2,0x2c5db,0x1000120111100,[.raw 2 0x1fdf55f 23 0x19361e2e012b02210a2002190c180a10020f3c13012f02]⟩,⟨2,6883,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350132012e06012f02]⟩,⟨2,20208,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,137,0x1001020111110,[.raw 2 0x1f7f557 8 0x134020130022404]⟩,⟨2,8333,0x1121001010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,76314,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,22664,0x2111001010011,[.raw 2 0x357ddf5 8 0x132020104012e02]⟩,⟨2,83848,0x1101021010001,[.raw 2 0x177ddfd 14 0x136013501320130012e0a012702]⟩,⟨2,8972,0x1001021010011,[.raw 2 0x1f7ddf5 36 0x1360219350a94330aad30058a2e1a2b012a0a1f028e1e0a1c028e180a1602980f0fe919]⟩,⟨2,0x24cbf,0x1010010200111,[.raw 2 0x1df7fd5 25 0xa370a330a310a2e012b142302150210040e14011915012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6258.length) := [(5940,0,0),(10551,0,1),(10520,0,2),(10480,0,3),(11924,0,4),(10619,0,5),(10659,0,6),(10610,0,7),(10500,0,8),(10713,0,9),(10474,0,10),(10537,0,11),(10593,0,12),(5478,1,1),(10981,1,2),(11019,1,3),(10579,1,4),(10970,1,5),(10964,1,6),(10949,1,7),(11011,1,8),(10946,1,9),(10983,1,10),(10990,1,11),(10940,1,12),(5493,2,2),(11010,2,3),(10490,2,4),(10979,2,5),(10979,2,6),(10972,2,7),(11002,2,8),(10973,2,9),(11020,2,10),(11015,2,11),(10971,2,12),(0x23aef5,2,45),(0x57ac0c,2,49),(5516,3,3),(10458,3,4),(11001,3,5),(10978,3,6),(10982,3,7),(11016,3,8),(10974,3,9),(11030,3,10),(11018,3,11),(10992,3,12),(0x2f025,3,13),(80997,3,14),(0xa0746,3,15),(0x104ccb,3,17),(0x57024,3,26),(84942,3,31),(0x61bd5,3,35),(12478,3,43),(0xd5968,3,46),(0x209d6e,3,48),(0x59702,3,52),(0x17380f,3,53),(0x3004ed,3,54),(5945,4,4),(10621,4,5),(10657,4,6),(10620,4,7),(10474,4,8),(10709,4,9),(10484,4,10),(10555,4,11),(10623,4,12),(0x33141c,4,46),(5482,5,5),(10925,5,6),(10928,5,7),(10987,5,8),(10904,5,9),(10982,5,10),(10957,5,11),(10955,5,12),(5460,6,6),(10945,6,7),(10978,6,8),(10914,6,9),(10975,6,10),(10936,6,11),(10920,6,12),(92132,6,52),(5469,7,7),(10993,7,8),(10930,7,9),(10976,7,10),(10975,7,11),(10939,7,12),(5503,8,8),(10962,8,9),(11035,8,10),(11026,8,11),(10984,8,12),(5452,9,9),(10953,9,10),(10928,9,11),(10935,9,12),(9989,9,33),(0x235c9,9,54),(5503,10,10),(11005,10,11),(10977,10,12),(0x1f129,10,43),(5496,11,11),(10950,11,12),(5484,12,12),(9228,12,43),(5762,13,43),(35392,13,46),(0x36d37,13,51),(98997,13,53),(50014,14,47),(0x431f0,14,48),(0xbc9e0,14,51),(0x6f259,14,53),(59920,16,43),(96165,17,54),(11514,20,43),(0xfec07,20,46),(0x1b598,22,46),(23419,23,43),(0x28f41,24,35),(0xd134e,24,53),(0x58f85,24,54),(16566,25,43),(0x4d1cb,27,46),(0x2e32f,28,46),(17287,29,43),(0xaf3a5,29,44),(35736,29,46),(51768,29,54),(66251,32,35),(0x41cb7,32,44),(0x2dbe8,33,35),(21479,33,43),(0x24be5,33,45),(0x365e8,33,48),(0x51cf8,33,49),(0xf7a90,33,51),(0xa4a13,35,39),(0x17143b,35,52),(53467,38,46),(33502,39,43),(0x8a04c,39,44),(0x311081,39,51),(1657,43,43),(70043,43,49),(0x17296a,45,52),(0x19240,45,54),(6158,46,47),(0x2cc6c4,46,53),(60542,47,52),(0x36da73,49,49),(0x29ee5e,49,51),(0x45259a,49,52),(0x25b608,50,53),(0xe3b90,50,54),(0x11b530,51,52),(0x74489,51,54),(0x264355,53,53),(0xc22c5,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(97591,![1,0,1,0,-1,3,3,-3,1,2,-1,-4,-2]),(34155,![4,0,3,0,-3,-1,1,-3,-1,-1,-3,4,4])]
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
theorem conclusion : AffineWireTree.Solves t6258 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6258

namespace W113Vega13.C08.N6259
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6259
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6259.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,1595,0x211011000011,[.raw 2 0x3d75ff5 10 0x12f0201350132012e06]⟩,⟨2,0x529ed,0x120100111100,[.raw 2 0x37df55f 11 0x1933012b01261907013102]⟩,⟨2,0x1fbe4,0x2011011000011,[.raw 2 0x3d75ff5 10 0x1310201350132012e06]⟩,⟨2,88269,0x1021011000011,[.raw 2 0x1f75ff5 11 0x131021933012b01261907]⟩,⟨2,79751,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3402932f0b2b06263c1e3c1d0a1a3c0d03a911012e02]⟩,⟨2,39722,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,14933,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350132012e06012f02]⟩,⟨2,0x37ce2,0x1000120111100,[.raw 2 0x1fdf55f 25 0x1434322e012b282402210a2002190c1802100a0d4b15012f02]⟩,⟨2,48720,0x1012010101110,[.raw 2 0x1df7757 10 0x1360134013106012d02]⟩,⟨2,30000,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6259.length) := [(1493,0,0),(3554,0,1),(2546,0,2),(3093,0,3),(4138,0,4),(2267,0,5),(1989,0,6),(3514,0,7),(3200,0,8),(3258,0,9),(3692,0,10),(3531,0,11),(3970,0,12),(1733,1,1),(4356,1,2),(3311,1,3),(2584,1,4),(2731,1,5),(1543,1,6),(3574,1,7),(2224,1,8),(1792,1,9),(5596,1,10),(3417,1,11),(2712,1,12),(0x237a80,1,45),(1134,2,2),(3326,2,3),(3890,2,4),(3630,2,5),(2967,2,6),(3604,2,7),(3365,2,8),(3816,2,9),(2970,2,10),(2589,2,11),(4162,2,12),(0x1d033a,2,45),(0x654460,2,49),(0x29c167,2,53),(1668,3,3),(3089,3,4),(3334,3,5),(0x46252e,3,6),(3333,3,7),(3287,3,8),(3274,3,9),(3307,3,10),(3283,3,11),(3318,3,12),(0x22d29d,3,13),(0x5b163,3,14),(0x26ee5,3,17),(0x909b5,3,25),(0x11739d,3,26),(0xda148,3,35),(22640,3,38),(61688,3,43),(0xf6c72,3,46),(0x74f77,3,48),(0x1ecc60,3,52),(1368,4,4),(3412,4,5),(4029,4,6),(2814,4,7),(3173,4,8),(3074,4,9),(3120,4,10),(3407,4,11),(2320,4,12),(257,5,5),(64,5,6),(4168,5,7),(2847,5,8),(1858,5,9),(5877,5,10),(5204,5,11),(4088,5,12),(594,6,6),(3997,6,7),(3975,6,8),(2931,6,9),(4233,6,10),(5838,6,11),(4181,6,12),(0x240b61,6,54),(1514,7,7),(3015,7,8),(3128,7,9),(3156,7,10),(2775,7,11),(2988,7,12),(1934,8,8),(3717,8,9),(2316,8,10),(4085,8,11),(3335,8,12),(1611,9,9),(3222,9,10),(4781,9,11),(3218,9,12),(1584,10,10),(773,10,11),(3184,10,12),(963,11,11),(2831,11,12),(858,12,12),(156,13,44),(0x366e0,14,45),(28249,15,43),(0xa4702,15,53),(53705,17,46),(0x44228,17,53),(1686,18,43),(0x3d3c3,19,53),(0x31c67,20,45),(18891,20,46),(5293,23,43),(0x14a259,24,35),(32180,24,43),(0x8aaf4,24,44),(0x1ff0bf,24,46),(0xd2d15,24,49),(0x34388,24,51),(0x70545,24,53),(14045,25,53),(15548,28,43),(0x9fdf3,28,46),(24972,29,43),(0x164eb8,29,44),(0xb5ba4,29,46),(31448,29,48),(0x672d7,31,54),(34763,32,43),(0x76eff,32,44),(0x2944e,32,46),(0x63fd2,32,53),(0x5fa1c,32,54),(0xa0479,33,44),(78195,33,45),(0x822f5,33,46),(0x175193,33,49),(0xcd4a5,33,51),(0x64544,33,54),(0xcb6e9,35,52),(0x29f48,35,53),(0x213c3,36,43),(0x8bba1,36,52),(38000,38,46),(25355,39,45),(0xd85dd,39,49),(0x131bde,39,51),(449,43,43),(3737,43,44),(40038,43,45),(0x1ac90,43,53),(31183,44,50),(0x81ad2,45,49),(0x23e61d,45,52),(0x21b9a9,46,51),(0x90dac,46,52),(0xe9b25,48,54),(0x22b4a5,51,52),(48554,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(7306,![2,0,1,0,-2,4,4,-1,0,1,-2,-3,-4]),(385,![21,0,11,0,-19,40,39,-9,5,13,-19,-31,-40]),(376,![40,5,37,0,-37,18,12,-27,-8,14,-19,-8,-13]),(75,![8,-38,34,0,-21,-40,-29,1,-4,-25,37,39,-21]),(445,![6,40,6,0,-5,19,-26,6,-31,-25,40,-28,0]),(405,![37,6,32,0,-30,37,40,-29,-16,-1,-23,-13,-8]),(1354,![25,8,24,0,-23,-40,-14,9,9,-4,-13,25,1])]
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
theorem conclusion : AffineWireTree.Solves t6259 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6259

namespace W113Vega13.C08.N6261
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6261
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6261.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,76372,0x1021011000011,[.raw 2 0x1f75ff5 11 0x131021933012b01261907]⟩,⟨2,3608,0x1012011000011,[.raw 2 0x1df5ff5 12 0x1310201360133012d020308]⟩,⟨2,0x2e894,0x102100111100,[.raw 2 0x37df55f 12 0x1360133012d020308013102]⟩,⟨2,0x33f53,0x1000120111100,[.raw 2 0x1fdf55f 25 0x1434322e012b282402210a2002190c1802100a0d4b15012f02]⟩,⟨2,6116,0x111021000011,[.raw 2 0x357dff5 25 0x12f021434322e012b282402210a2002190c1802100a0d4b15]⟩,⟨2,5590,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,10154,0x1121001010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,57493,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3402932f0b2b06263c1e3c1d0a1a3c0d03a911012e02]⟩,⟨2,26554,0x2111001010011,[.raw 2 0x357ddf5 8 0x132020104012e02]⟩,⟨2,52589,0x1002010110100,[.raw 2 0x1ff75df 12 0x1360201330131012d020308]⟩,⟨2,37117,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,37268,0x1001011210001,[.raw 2 0x1f75dfd 19 0x1930192e022b02261e190a150a12640f013302]⟩,⟨2,40930,0x1021011010001,[.raw 2 0x1f75dfd 11 0x1931012b01261907013302]⟩,⟨2,3123,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,4635,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x32ae0,0x1010010200111,[.raw 2 0x1df7fd5 25 0xa36143314310a2e012b1424142302150210040e1915012c02]⟩,⟨2,27437,0x1010010200101,[.raw 2 0x1df7fdd 36 0x643601e13501c8337d2e0b2b012a01962401c8230a200a151410280e01fa19012c020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6261.length) := [(4828,0,0),(6629,0,1),(7443,0,2),(7394,0,3),(8181,0,4),(7565,0,5),(7439,0,6),(7951,0,7),(5987,0,8),(7057,0,9),(7538,0,10),(7317,0,11),(7304,0,12),(4001,1,1),(8017,1,2),(7754,1,3),(6647,1,4),(7733,1,5),(7741,1,6),(7769,1,7),(7772,1,8),(7684,1,9),(7774,1,10),(7772,1,11),(7730,1,12),(0x1065cf,1,16),(0x117b4f,1,22),(0x32c67,1,43),(0x45f285,1,49),(0x178ef4,1,50),(0x1fe306,1,51),(0xe1dad,1,52),(0x26409e,1,53),(0xb340e,1,54),(4158,2,2),(7747,2,3),(5652,2,4),(7814,2,5),(7694,2,6),(8164,2,7),(6908,2,8),(7480,2,9),(8039,2,10),(7766,2,11),(7597,2,12),(0x7533e,2,53),(3763,3,3),(7426,3,4),(7512,3,5),(0x41ece,3,6),(7535,3,7),(7567,3,8),(7517,3,9),(7542,3,10),(0x37f2a3,3,11),(7514,3,12),(0x1043b8,3,13),(0x4acb2,3,17),(0x2a781,3,25),(0x23cb7,3,32),(33008,3,43),(0x234fa9,3,44),(0x111444,3,45),(0x8fbe0,3,54),(4777,4,4),(7390,4,5),(7256,4,6),(6994,4,7),(8730,4,8),(8016,4,9),(7399,4,10),(6980,4,11),(7679,4,12),(3491,5,5),(6978,5,6),(8216,5,7),(6972,5,8),(7022,5,9),(7745,5,10),(8450,5,11),(7887,5,12),(3356,6,6),(8200,6,7),(7202,6,8),(7160,6,9),(7577,6,10),(8816,6,11),(8127,6,12),(3348,7,7),(7642,7,8),(8038,7,9),(7175,7,10),(6688,7,11),(7037,7,12),(4356,8,8),(7498,8,9),(7581,8,10),(8206,8,11),(8017,8,12),(3520,9,9),(7845,9,10),(8008,9,11),(7725,9,12),(3364,10,10),(8145,10,11),(7622,10,12),(2513,11,11),(6531,11,12),(3509,12,12),(0x1cc61,12,43),(0x1a018,13,35),(26122,13,43),(0x2049b,13,46),(0x29f71,13,51),(0x59e8c,14,49),(45168,14,53),(1454,15,43),(0x4e1a5,15,46),(0x3e3ad,16,51),(0x38b4b,17,46),(21854,20,43),(0xa52b1,20,46),(20162,22,43),(0x1d6d5,24,46),(0x924db,26,46),(0x42a28,27,46),(0x4e49c,28,46),(0x30076,29,35),(0x5bf99,30,51),(0xc06b4,31,51),(9805,32,43),(72500,32,44),(0x4fa90,33,35),(2036,33,43),(0x20597,33,44),(0x3cb21,33,45),(0x1e333,33,46),(0x6e09f,33,51),(0x54540,35,39),(0x1b7812,35,49),(0xed7fc,35,53),(0x13c681,35,54),(0x27846,36,43),(0x1fc2e,36,54),(2639,40,43),(835,43,43),(5632,43,51),(0x7a4a1,44,54),(0xe364d,45,54),(83966,46,52),(0x98cb6,47,53),(0x2f74e,48,48),(0x73937,49,49),(0xe44e3,49,54),(0x39022,50,54),(0x1de0b6,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(304,![1,0,11,0,-2,17,26,-22,7,11,2,-40,-16]),(582,![38,0,27,0,-40,5,-1,8,-40,-6,4,0,-3]),(25265,![1,0,2,0,0,-2,-2,1,-2,-1,-1,4,2]),(1384,![6,0,21,0,0,-15,-16,10,-23,-7,-8,40,21]),(33,![40,0,6,0,-39,15,-4,-25,2,27,-22,1,4]),(0x32cf4,![2,0,0,0,-3,-1,-1,2,-2,-1,4,-2,0]),(2110,![22,0,-2,0,-27,-13,-12,19,-17,-14,40,-21,1])]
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
theorem conclusion : AffineWireTree.Solves t6261 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6261

namespace W113Vega13.C08.N6262
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6262.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2ec83,0x120100111100,[.raw 2 0x37df55f 11 0x1933012b01261907013102]⟩,⟨2,0x22578,0x111021000011,[.raw 2 0x357dff5 25 0x12f021434322e012b282402210a2002190c1802100a0d4b15]⟩,⟨2,0x2259e,0x1000120111100,[.raw 2 0x1fdf55f 25 0x1434322e012b282402210a2002190c1802100a0d4b15012f02]⟩,⟨2,0x30f0f,0x1021011000011,[.raw 2 0x1f75ff5 11 0x131021933012b01261907]⟩,⟨2,40638,0x1012011000001,[.raw 2 0x1df5ffd 10 0x1350201340133012d06]⟩,⟨2,0x1af3e,0x111201010001,[.raw 2 0x357ddfd 36 0x7d360293350293337d3203902d1a2b052a1a2601d21d321c321b3214099719012e020104]⟩,⟨2,63260,0x1002010111110,[.raw 2 0x1ff7557 10 0x1340201350133012d06]⟩,⟨2,22824,0x1001020111110,[.raw 2 0x1f7f557 8 0x134020130022404]⟩,⟨2,7275,0x1001010110102,[.raw 2 0x1f775df 21 0xd2b072a012602ac230a1a78183c0e02c50f013602]⟩,⟨2,82156,0x110101001012,[.raw 2 0x35ddf77 21 0x136020d2b072a012602ac230a1a78183c0e02c50f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6262.length) := [(11985,0,0),(24123,0,1),(23866,0,2),(24067,0,3),(24320,0,4),(24264,0,5),(23815,0,6),(24272,0,7),(24041,0,8),(23976,0,9),(23881,0,10),(24425,0,11),(24361,0,12),(11919,1,1),(23935,1,2),(0x558530,1,3),(23913,1,4),(23697,1,5),(24290,1,6),(24131,1,7),(24206,1,8),(0x5e91e1,1,9),(24454,1,10),(23974,1,11),(24112,1,12),(0x1fe37c,1,17),(0x2f7b4,1,43),(0xd7969,1,53),(11793,2,2),(24483,2,3),(24240,2,4),(23662,2,5),(23885,2,6),(24420,2,7),(24025,2,8),(23744,2,9),(24427,2,10),(24747,2,11),(24551,2,12),(0x730772,2,35),(0x25b063,2,45),(0x2f6fc5,2,53),(11828,3,3),(24215,3,4),(24434,3,5),(23877,3,6),(24011,3,7),(23838,3,8),(24195,3,9),(23672,3,10),(24386,3,11),(24050,3,12),(0x753bc,3,25),(0x328d8b,3,34),(31418,3,43),(0xe63fc,3,44),(0x7abfa,3,50),(0x19c6e,3,54),(11950,4,4),(24054,4,5),(24333,4,6),(23990,4,7),(24225,4,8),(24264,4,9),(24073,4,10),(23703,4,11),(24011,4,12),(11819,5,5),(24309,5,6),(24061,5,7),(24301,5,8),(24004,5,9),(24561,5,10),(23693,5,11),(24004,5,12),(11882,6,6),(24258,6,7),(23979,6,8),(23926,6,9),(23982,6,10),(24498,6,11),(24253,6,12),(0x570fa0,6,51),(0x1ffaa1,6,53),(11966,7,7),(24041,7,8),(24190,7,9),(24009,7,10),(23883,7,11),(23893,7,12),(12035,8,8),(24118,8,9),(24002,8,10),(24058,8,11),(23992,8,12),(11926,9,9),(24279,9,10),(24255,9,11),(24173,9,12),(0x48960c,9,46),(11885,10,10),(24150,10,11),(23974,10,12),(69529,10,46),(11878,11,11),(23912,11,12),(14896,11,48),(0x6eda4,11,51),(11946,12,12),(0x63a93,13,51),(0x1f882,13,54),(0x59b56,14,35),(0x246d7,14,48),(0x64132,14,54),(28891,15,43),(0x7b854,15,46),(870,17,47),(77628,17,49),(1660,18,43),(0x33535,20,46),(6262,23,43),(0x40a81,24,35),(0x735b5,24,54),(73259,25,35),(0x4c62e,26,46),(0x1d659,28,46),(0xd673f,29,35),(0x25493,29,46),(0x21cc1,29,54),(0x10d130,30,51),(1860,31,43),(19693,32,35),(44619,32,43),(0xd6eae,32,44),(0xae83f,32,46),(41528,32,48),(0x292f0,32,51),(0x1d23b,33,34),(3581,33,43),(0x43b99,33,54),(0x205c8,34,43),(0x1801a4,35,35),(0x18ae8c,35,45),(0x6fd34,35,50),(0x1c07c7,35,53),(64633,36,43),(51580,39,45),(0x200a8,39,46),(69374,43,44),(67682,43,51),(7789,43,54),(0x76e25,44,44),(0x20ee52,45,45),(0x136fd8,45,49),(0x1ef73a,45,52),(0x1eb5ef,45,53),(0x86cd6,46,51),(80140,46,52),(0x251b5,48,50),(0x44d8b,48,51),(0xdb3c5,48,54),(0x6b9c1,49,52),(0x83a8f,50,54),(0x205a9,51,54),(0xa6cdb,53,54),(0x1b653,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(880,![19,1,40,-4,-20,1,22,-18,1,19,-9,-33,-21]),(862,![16,4,40,22,-2,-29,-1,4,-23,-9,-12,37,19]),(517,![11,-30,-19,38,-13,-40,20,2,14,-7,33,-18,2]),(0x6542f,![1,-1,-1,0,0,0,0,3,-4,2,0,-2,2])]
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
theorem conclusion : AffineWireTree.Solves t6262 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6262

namespace W113Vega13.C08.N6263
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6263
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6263.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3b4d456ad14223c0,0x1021011000011,[.raw 2 0x1f75ff5 11 0x131021933012b01261907]⟩,⟨2,0xc11f1ac138bdaa6,0x111021000001,[.raw 2 0x357dffd 24 0x13002322e012b02210a2002190c1802100a0d0196013713]⟩,⟨2,0x5ba8ef7558e05c2e,0x111021000011,[.raw 2 0x357dff5 23 0x12f02322e012b02210a2002190c1802100a0d28013713]⟩,⟨2,0x6eddd87742d7e464,0x120100111100,[.raw 2 0x37df55f 11 0x1933012b01261907013102]⟩,⟨2,0x199881d6f6623a2,0x1001210111100,[.raw 2 0x1f7755f 28 0x12a01290128032614210a1f1e1a66180a140a130298150134020104]⟩,⟨2,0x373950f68d3e507a,0x1001010111102,[.raw 2 0x1f7755f 33 0x3a93003a92e2e2b062a23263c1f04881a01e6163c1201aa110dbd150134020104]⟩,⟨2,0x154af82e0f111280,0x1000120111100,[.raw 2 0x1fdf55f 23 0x322e012b02210a2002190c1802100a0d28013713012f02]⟩,⟨2,0x6778b770e1d0cb4,0x1000120111110,[.raw 2 0x1fdf557 24 0x322e012b02210a2002190c1802100a0d0196013713013002]⟩,⟨2,0x440306522f660b56,0x110201010001,[.raw 2 0x35fddfd 30 0x2c5340d2b0129072602ac240a213c203c1d3c0d058a13012e0209020106]⟩,⟨2,0x300f76ef36ae1eb4,0x110201010011,[.raw 2 0x35fddf5 27 0x1934012b322402210a200c1d021902100a0d5a015015012e020904]⟩,⟨2,0x287491e6630d2318,0x1001010110102,[.raw 2 0x1f775df 25 0xd2b072a012602ac230a1a78183c0e02c50f01340203020106]⟩,⟨2,0x2a12903f23d72c0c,0x110201000001,[.raw 2 0x35fdffd 21 0x134020121011e011a041801140113010d0a010a11]⟩,⟨2,0x1130d9612025c3c8,0x110101001002,[.raw 2 0x35ddf7f 29 0x13402030401fa330b2b012a0a200a1d141a6e196e180a106e0e02ac15]⟩,⟨2,0x21e207726f625a38,0x1001210101100,[.raw 2 0x1f7775f 27 0x12e0209041934012b322402210a200c1d021902100a0d5a015015]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6263.length) := [(0xede98f8772a9d240,1,15),(0x132ae18cc959a1d28,1,16),(0x1741bec575c7b7844,1,17),(0x11f30ffacfe4f528,1,33),(0x39cb5e22e2241ac98,3,13),(0x13763fae8afe6bc00,3,14),(0x5dac9fb33b1d0cd4,3,31),(0x216bb9b0bde15fc58,3,33),(0x1b191c9a637d30b8,3,40),(0x9dadff4a212321c8,6,22),(0x20a2a5068d65b4ad0,9,25),(0xc3ac72affefd1f24,11,13),(0x3d27e13d805a5c,13,17),(0x61ac6b65e9078898,13,45),(0xad570579c8569ae,13,46),(0xc35a8abf9631368a,13,50),(0x1e2d7276ce9954d3e,13,51),(0x300bd3c02e82d6c6,13,52),(0x7b5fcf88c8fff850,14,14),(0x2261b2c2404b8790,14,25),(0x9c6bcf63c1297834,14,35),(0x930907b6a5daf64c,14,46),(0x2a3f9a2f83894958,14,47),(0x13a341d5f8c998496,14,52),(0x1bb6de5e89e06826,16,43),(0x21f48ac40ec9317c,17,25),(0x2c058c49748c5734,17,26),(0x16f8d0056e11260,17,29),(0x16f8d0056e11260,17,30),(0x4cf1d260bc4c9100,17,32),(0x221c7f6f78bae64,17,35),(0x4656b532a0292f8,17,43),(0x60c5b4514656ad2,17,51),(0x83dc5ee44636f0,18,43),(0xfd448c91aafd56,19,43),(0x59a4c29f28e3a7dc,20,46),(0xc95dab39e3debbc0,21,35),(0x3cfc52ed1a2bac7c,22,32),(0x146ed81650e442ab2,22,46),(0x45ef151b44202838,25,29),(0x397199f1419862c0,25,32),(0x47d723fe0ce25f6,25,43),(0xecc687db77df118,25,50),(0x1cfa4c59fcf748bdc,26,35),(0x233b0b4f0d47fb60,27,35),(0x617d6bf8ccf00284,29,44),(0x661421a2e6f53f96,29,46),(0x3de9b7a861214a24,29,52),(0x26cbb68b1561b2e,30,43),(0xcadef2f34e3b30c4,30,51),(0x103f2e32ade4a9974,31,35),(0x178f371882a75bc78,32,35),(0xd4fe4525465d88c,32,43),(0xfac735558f8b69c4,32,45),(0x209589ce6588a3ccc,32,51),(0x654674d2d844b8fa,32,52),(0x153d5ff66a45ea8,33,33),(0xeba96b751328af8,33,49),(0x1301f90f3d3098fbe,33,52),(0x2decb85b23c35784,35,38),(0x37c5778117d7baa6,35,43),(0x14a55b66e0c52858,38,44),(0x2ed38aca761eb27,38,45),(0x6435fe376413afba,38,46),(0x8a9079afbe08460,38,52),(0x28b1d7f5522fd3b,43,43),(0x135bb479a6159f00,43,44),(0x28591f3edaf69075,43,46),(0x14d8d617ec2fc06c,43,52),(0xb78c629410d18ad,44,50),(0x27f94e7220e65d5,45,48),(0x3b41ab96b8d485358,46,51),(0x8f931421efeb2d8,48,48),(0xd6bde7539f701c13,48,52),(0xe29aee78ae5168d0,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6263 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6263

namespace W113Vega13.C08.N6265
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6265.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x20ad0,0x1011021000011,[.raw 2 0x1d7dff5 13 0x131021932012b0126320b1909]⟩,⟨2,0x1b205,0x100120111100,[.raw 2 0x37df55f 13 0x1932012b0126320b1909013102]⟩,⟨2,9936,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x18d81,0x1000120101100,[.raw 2 0x1fdf75f 21 0x12e021932322f012b01260a200a1d0a1a140d4b11]⟩,⟨2,65196,0x111021010011,[.raw 2 0x357ddf5 21 0x1932322f012b01260a200a1d0a1a140d4b11012e02]⟩,⟨2,59078,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,71406,0x1000120111100,[.raw 2 0x1fdf55f 25 0x14321e2e012b02210a2002190c1802100a0d280c3715012f02]⟩,⟨2,30254,0x1010210101100,[.raw 2 0x1df775f 10 0x12e020a04012d020104]⟩,⟨2,97191,0x1010210101110,[.raw 2 0x1df7757 25 0x14321931052e012b02210a2002190c140c10280c3715012d02]⟩,⟨2,0x34675,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,81131,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013302]⟩,⟨2,24453,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6265.length) := [(3298,0,0),(4436,0,1),(5272,0,2),(4526,0,3),(6235,0,4),(4060,0,5),(4486,0,6),(4442,0,7),(4145,0,8),(4344,0,9),(5089,0,10),(4073,0,11),(4645,0,12),(2482,1,1),(5178,1,2),(5020,1,3),(4129,1,4),(4954,1,5),(5190,1,6),(5076,1,7),(4939,1,8),(4788,1,9),(5381,1,10),(4797,1,11),(4881,1,12),(0x12f974,1,14),(0x3c96c,1,17),(0x49ad3,1,32),(0xa8e70,1,35),(20957,1,43),(0x93b0f,1,46),(0x2dc19,1,48),(0xb9e8f,1,49),(0x1d9af,1,51),(2982,2,2),(5020,2,3),(3546,2,4),(4545,2,5),(5498,2,6),(4961,2,7),(4505,2,8),(4678,2,9),(5935,2,10),(3809,2,11),(5067,2,12),(2477,3,3),(4511,3,4),(4969,3,5),(4960,3,6),(5031,3,7),(4926,3,8),(4962,3,9),(4990,3,10),(0x2d6646,3,11),(5020,3,12),(0xdbb2d,3,13),(0xe893c,3,16),(0x5b09a,3,18),(86226,3,19),(0x76999,3,25),(0x4d6f7,3,31),(0x18e1b9,3,36),(872,3,43),(0x3a6039,3,44),(0x2ed0c,3,45),(0x3eb5c,3,47),(0x20692,3,50),(3204,4,4),(4898,4,5),(4838,4,6),(4138,4,7),(5012,4,8),(4705,4,9),(4021,4,10),(4725,4,11),(4010,4,12),(60387,4,43),(0xf2ddd,4,50),(2612,5,5),(4644,5,6),(5117,5,7),(5189,5,8),(5014,5,9),(4572,5,10),(5722,5,11),(5026,5,12),(1987,6,6),(5448,6,7),(4648,6,8),(4437,6,9),(5409,6,10),(5819,6,11),(5490,6,12),(0x993fb,6,34),(2439,7,7),(5063,7,8),(5328,7,9),(4812,7,10),(4512,7,11),(4911,7,12),(2576,8,8),(5056,8,9),(4548,8,10),(5578,8,11),(4998,8,12),(2155,9,9),(5347,9,10),(5881,9,11),(4804,9,12),(2572,10,10),(3748,10,11),(5345,10,12),(0x159053,10,50),(2332,11,11),(4534,11,12),(0x12c672,11,32),(0x14f90a,11,46),(2315,12,12),(0x98df9,12,17),(0x69473,12,35),(0x2a2468,12,50),(87918,13,33),(0xfd879,13,35),(61761,13,50),(0x2fa76,13,51),(37876,14,16),(81325,14,51),(61107,16,32),(36214,16,43),(33721,16,48),(0x4932a,16,50),(7446,17,49),(8450,18,43),(70738,18,50),(18686,20,43),(0xad604,20,50),(0x1d507,22,50),(0x75fed,24,35),(0x735c6,24,46),(1047,25,43),(18200,26,35),(2320,26,43),(10378,28,43),(0x28348,29,32),(0x5671f,29,45),(0x77e58,29,50),(0x25b25,32,34),(390,32,43),(0x84c84,32,50),(0x75b7b,33,34),(0x28f28,33,49),(46593,33,51),(0x1efc2b,34,35),(0x129ca2,34,46),(0x969d9,34,50),(0x149a2d,35,45),(0x34717b,35,49),(0xdee2a,35,50),(0x5edb3,35,51),(2244,43,43),(70540,43,44),(0x70898,44,45),(0x94f31,49,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2532,![3,-12,13,0,-8,-9,0,9,-9,-31,40,-2,-12]),(1486,![8,-7,-11,0,-16,8,40,-18,8,15,-8,-34,-24]),(1764,![19,3,40,0,-17,-20,4,3,-20,-17,37,-26,4]),(643,![11,-4,-40,0,-17,16,11,-2,15,-1,-9,-2,-7]),(821,![18,-1,0,0,-28,-24,9,24,-21,6,36,-40,-23]),(305,![15,1,-1,0,-14,-6,-19,7,2,-30,21,40,-11])]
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
theorem conclusion : AffineWireTree.Solves t6265 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6265

namespace W113Vega13.C08.N6266
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6266
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6266.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5560e2a0376c6c79c4,0x111201010001,[.raw 2 0x357ddfd 28 0x7d304b2e062b01281e205a1d1e141e110a0e640c01e1150132020c04]⟩,⟨2,0xac14ba2d70e9b74341c,0x111021010011,[.raw 2 0x357ddf5 21 0x1932322f012b01260a200a1d0a1a140d4b11012e02]⟩,⟨2,0x1917c5e8fa55db2ae6c,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0xadd96a80ae24c51eeb4,0x100102111100,[.raw 2 0x37df55f 19 0x14331432012b0820021e0a11080e2d0f013102]⟩,⟨2,0xb33fd1e030211d8638,0x100120111100,[.raw 2 0x37df55f 13 0x1932012b0126320b1909013102]⟩,⟨2,0x75bb133ac56bc213598,0x1011010200111,[.raw 2 0x1d77fd5 27 0xb2b012a04a6220a1d0a1a0a1678156e140a0f6e0e04d815013302]⟩,⟨2,0x3a208d069f0a6c042c8,0x1011012000111,[.raw 2 0x1d77fd5 8 0x131020204013302]⟩,⟨2,0x518a608005550f53f18,0x100102111000,[.raw 2 0x37df57f 8 0x133020131020204]⟩,⟨2,0x5bf09120cddd41c7fc,0x1010210101100,[.raw 2 0x1df775f 10 0x12e020a04012d020104]⟩,⟨2,0x42d7721224d80d396f4,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0xb44f575b2b73ad2898,0x1010010101112,[.raw 2 0x1df7757 27 0x5332d312d2e022b502312210220021916161410020e5f17012d02]⟩,⟨2,0x5690b7515b2b03464dc,0x1000120111100,[.raw 2 0x1fdf55f 25 0x14321e2e012b02210a2002190c1802100a0d280c3715012f02]⟩,⟨2,0x3bdf1ff3da99e6ecf5c,0x101201010001,[.raw 2 0x377ddfd 25 0x12d0214321931052e012b02210a2002190c140c10280c3715]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6266.length) := [(0x2949c6464990bc134708,1,14),(0x1618cfd09916111d4360,1,24),(0x2bd6ec81a433efb05b70,1,26),(0x255e554beed778639968,1,45),(0xe0ac9f48dee4211b4540,3,11),(0x2003b6904b97950dbf78,3,13),(0x6ba578e40f563423d68,3,18),(0x42f84a3f263b1c07750,3,19),(0xd045305024eaf964128,3,24),(0x9666bbb9af26229b6d0,3,26),(0x3080e9c43539c5ebb9d0,3,34),(0x836568db58c35b1d2e74,3,44),(0x35cfd7fee7bd7803bf70,3,45),(0x55f19563689e34b5010,9,17),(0x35044afcd17848c8ba0,9,49),(0x9f44f937e6118d41e48,12,24),(0x4c7628f8a9f2e1a89c8,13,13),(0x471bff2d5704c6a1390,13,16),(0x72812109d9dc6f124b4,13,48),(0x346d04c49d1bbd9c564,13,49),(0x460daf8681e2b3a8588,14,14),(0x47a32d56e95b868a720,14,16),(0x95b62bc475117825d60,14,49),(0xb33fd1e030211d8638,15,43),(0x1667fa3c060423b0c70,16,16),(0x7007e32c1e14b273e30,16,32),(0xfc329159e6f51d09df8,16,33),(0x86e45a4a770f5478718,17,17),(0xf1a1416f12bbe3f9498,17,29),(0xe15935ebf015d381930,17,35),(0x17c9b8d81890ba43eb0,17,43),(0x927e9267d4f94da2130,17,45),(0x305a75f716e110def8,17,50),(0x1ae6bc95b0f5a0f114,18,43),(0xa96dabccd569795dbb8,20,35),(0x1d7f7bd10a78bde09a,20,43),(0x44edd13f3eed9ce6907c,20,46),(0x7007e32c1e14b273e30,20,49),(0xfbd04ad9a9929da94a,22,43),(0x1868d0440e7b03b80f34,22,50),(0x40b1d8b56e1e19e2510,23,35),(0x17e4eccdb51be684b0e8,24,35),(0x13d49dfa52cf4bbf8f90,24,45),(0x116b3eb248065928a694,24,49),(0xa606740eeb5a2dc98ae,24,50),(0x218fa1818a8b68a9499c,24,51),(0x6fab04faa2b4179b68,26,43),(0x43b60c2e2f81c4308d2,26,50),(0x27c113ff778e823c76,27,43),(0x2a65663094e6b169b6,28,43),(0x31ac5ad812ee08f1f4e,28,50),(0xa9affff5c48496472a0,29,29),(0x1dac7744eff9d100cd50,29,35),(0x1414b027cf529d0601c,29,43),(0x4193c327c67643a33f3c,29,49),(0x2e7de25d7253018f9d66,29,50),(0x12b4e5313d692cd95958,29,51),(0x6a241141777a63a7e00,32,33),(0x16794de2943458293908,32,35),(0x8a35ea13347930386a8,32,48),(0xf50a5462b76317cc784,32,50),(0x9c59c32a3f5cba88574,32,51),(0x2e1c10b77f7655f6a10,33,33),(0x85dea15acc21870f70,33,35),(0x2e554c429d9e0c418c,33,43),(0xd085a0453d40594b600,33,48),(0x2bc314bd3bc015b544ac,34,50),(0x14d7a8cab0bb1a293c00,35,46),(0x48d318bedd6e71970198,35,49),(0x197b0f1fe395913edc4e,35,50),(0x67643966a95dffe06420,35,51),(0x1a31444ec5edbb51570,38,50),(0x28db31ae832b7b9068,40,43),(0xa69acfc2273fb3ae2,42,43),(0x13b2b91e1957de9401,42,50),(0x4aab240a930cef565,43,43),(0x7a48f212819a08db0e2,44,51),(0x15e18a5e9de00adaa256,48,49),(0x7cdd920edb3bd9a07bc,48,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t6266 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6266

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve6266 : AffineWireTree.Solves t6266 goal := N6266.conclusion
theorem solve6265 : AffineWireTree.Solves t6265 goal := N6265.conclusion
theorem solve6264 : AffineWireTree.Solves t6264 goal := AffineWireTree.combine t6264 l6264 goal solve6265 solve6266
theorem solve6263 : AffineWireTree.Solves t6263 goal := N6263.conclusion
theorem solve6262 : AffineWireTree.Solves t6262 goal := N6262.conclusion
theorem solve6261 : AffineWireTree.Solves t6261 goal := N6261.conclusion
theorem solve6260 : AffineWireTree.Solves t6260 goal := AffineWireTree.combine t6260 l6260 goal solve6261 solve6262
theorem solve6259 : AffineWireTree.Solves t6259 goal := N6259.conclusion
theorem solve6258 : AffineWireTree.Solves t6258 goal := N6258.conclusion
theorem solve6257 : AffineWireTree.Solves t6257 goal := N6257.conclusion
theorem solve6256 : AffineWireTree.Solves t6256 goal := AffineWireTree.combine t6256 l6256 goal solve6257 solve6258
theorem solve6255 : AffineWireTree.Solves t6255 goal := AffineWireTree.combine t6255 l6255 goal solve6256 solve6259
theorem solve6254 : AffineWireTree.Solves t6254 goal := AffineWireTree.combine t6254 l6254 goal solve6255 solve6260
theorem solve6253 : AffineWireTree.Solves t6253 goal := AffineWireTree.combine t6253 l6253 goal solve6254 solve6263
theorem solve6252 : AffineWireTree.Solves t6252 goal := N6252.conclusion
theorem solve6251 : AffineWireTree.Solves t6251 goal := N6251.conclusion
theorem solve6250 : AffineWireTree.Solves t6250 goal := N6250.conclusion
theorem solve6249 : AffineWireTree.Solves t6249 goal := N6249.conclusion
theorem solve6248 : AffineWireTree.Solves t6248 goal := AffineWireTree.combine t6248 l6248 goal solve6249 solve6250
theorem solve6247 : AffineWireTree.Solves t6247 goal := AffineWireTree.combine t6247 l6247 goal solve6248 solve6251
theorem solve6246 : AffineWireTree.Solves t6246 goal := N6246.conclusion
theorem solve6245 : AffineWireTree.Solves t6245 goal := N6245.conclusion
theorem solve6244 : AffineWireTree.Solves t6244 goal := AffineWireTree.combine t6244 l6244 goal solve6245 solve6246
theorem solve6243 : AffineWireTree.Solves t6243 goal := N6243.conclusion
theorem solve6242 : AffineWireTree.Solves t6242 goal := N6242.conclusion
theorem solve6241 : AffineWireTree.Solves t6241 goal := N6241.conclusion
theorem solve6240 : AffineWireTree.Solves t6240 goal := AffineWireTree.combine t6240 l6240 goal solve6241 solve6242
theorem solve6239 : AffineWireTree.Solves t6239 goal := N6239.conclusion
theorem solve6238 : AffineWireTree.Solves t6238 goal := AffineWireTree.combine t6238 l6238 goal solve6239 solve6240
theorem solve6237 : AffineWireTree.Solves t6237 goal := AffineWireTree.combine t6237 l6237 goal solve6238 solve6243
theorem solve6236 : AffineWireTree.Solves t6236 goal := AffineWireTree.combine t6236 l6236 goal solve6237 solve6244
theorem solve6235 : AffineWireTree.Solves t6235 goal := N6235.conclusion
theorem solve6234 : AffineWireTree.Solves t6234 goal := AffineWireTree.combine t6234 l6234 goal solve6235 solve6236
theorem solve6233 : AffineWireTree.Solves t6233 goal := AffineWireTree.combine t6233 l6233 goal solve6234 solve6247
theorem solve6232 : AffineWireTree.Solves t6232 goal := N6232.conclusion
theorem solve6231 : AffineWireTree.Solves t6231 goal := N6231.conclusion
theorem solve6230 : AffineWireTree.Solves t6230 goal := N6230.conclusion
theorem solve6229 : AffineWireTree.Solves t6229 goal := AffineWireTree.combine t6229 l6229 goal solve6230 solve6231
theorem solve6228 : AffineWireTree.Solves t6228 goal := N6228.conclusion
theorem solve6227 : AffineWireTree.Solves t6227 goal := AffineWireTree.combine t6227 l6227 goal solve6228 solve6229
theorem solve6226 : AffineWireTree.Solves t6226 goal := N6226.conclusion
theorem solve6225 : AffineWireTree.Solves t6225 goal := N6225.conclusion
theorem solve6224 : AffineWireTree.Solves t6224 goal := N6224.conclusion
theorem solve6223 : AffineWireTree.Solves t6223 goal := N6223.conclusion
theorem solve6222 : AffineWireTree.Solves t6222 goal := AffineWireTree.combine t6222 l6222 goal solve6223 solve6224
theorem solve6221 : AffineWireTree.Solves t6221 goal := AffineWireTree.combine t6221 l6221 goal solve6222 solve6225
theorem solve6220 : AffineWireTree.Solves t6220 goal := AffineWireTree.combine t6220 l6220 goal solve6221 solve6226
theorem solve6219 : AffineWireTree.Solves t6219 goal := AffineWireTree.combine t6219 l6219 goal solve6220 solve6227
theorem solve6218 : AffineWireTree.Solves t6218 goal := AffineWireTree.combine t6218 l6218 goal solve6219 solve6232
theorem solve6217 : AffineWireTree.Solves t6217 goal := N6217.conclusion
theorem solve6216 : AffineWireTree.Solves t6216 goal := N6216.conclusion
theorem solve6215 : AffineWireTree.Solves t6215 goal := AffineWireTree.combine t6215 l6215 goal solve6216 solve6217
theorem solve6214 : AffineWireTree.Solves t6214 goal := AffineWireTree.combine t6214 l6214 goal solve6215 solve6218
theorem solve6213 : AffineWireTree.Solves t6213 goal := N6213.conclusion
theorem solve6212 : AffineWireTree.Solves t6212 goal := N6212.conclusion
theorem solve6211 : AffineWireTree.Solves t6211 goal := AffineWireTree.combine t6211 l6211 goal solve6212 solve6213
theorem solve6210 : AffineWireTree.Solves t6210 goal := N6210.conclusion
theorem solve6209 : AffineWireTree.Solves t6209 goal := AffineWireTree.combine t6209 l6209 goal solve6210 solve6211
theorem solve6208 : AffineWireTree.Solves t6208 goal := N6208.conclusion
theorem solve6207 : AffineWireTree.Solves t6207 goal := AffineWireTree.combine t6207 l6207 goal solve6208 solve6209
theorem solve6206 : AffineWireTree.Solves t6206 goal := N6206.conclusion
theorem solve6205 : AffineWireTree.Solves t6205 goal := AffineWireTree.combine t6205 l6205 goal solve6206 solve6207
theorem solve6204 : AffineWireTree.Solves t6204 goal := N6204.conclusion
theorem solve6203 : AffineWireTree.Solves t6203 goal := N6203.conclusion
theorem solve6202 : AffineWireTree.Solves t6202 goal := N6202.conclusion
theorem solve6201 : AffineWireTree.Solves t6201 goal := AffineWireTree.combine t6201 l6201 goal solve6202 solve6203
theorem solve6200 : AffineWireTree.Solves t6200 goal := N6200.conclusion
theorem solve6199 : AffineWireTree.Solves t6199 goal := AffineWireTree.combine t6199 l6199 goal solve6200 solve6201
theorem solve6198 : AffineWireTree.Solves t6198 goal := AffineWireTree.combine t6198 l6198 goal solve6199 solve6204
theorem solve6197 : AffineWireTree.Solves t6197 goal := N6197.conclusion
theorem solve6196 : AffineWireTree.Solves t6196 goal := AffineWireTree.combine t6196 l6196 goal solve6197 solve6198
theorem solve6195 : AffineWireTree.Solves t6195 goal := AffineWireTree.combine t6195 l6195 goal solve6196 solve6205
theorem solve6194 : AffineWireTree.Solves t6194 goal := N6194.conclusion
theorem solve6193 : AffineWireTree.Solves t6193 goal := N6193.conclusion
theorem solve6192 : AffineWireTree.Solves t6192 goal := N6192.conclusion
theorem solve6191 : AffineWireTree.Solves t6191 goal := AffineWireTree.combine t6191 l6191 goal solve6192 solve6193
theorem solve6190 : AffineWireTree.Solves t6190 goal := AffineWireTree.combine t6190 l6190 goal solve6191 solve6194
theorem solve6189 : AffineWireTree.Solves t6189 goal := AffineWireTree.combine t6189 l6189 goal solve6190 solve6195
theorem solve6188 : AffineWireTree.Solves t6188 goal := N6188.conclusion
theorem solve6187 : AffineWireTree.Solves t6187 goal := N6187.conclusion
theorem solve6186 : AffineWireTree.Solves t6186 goal := AffineWireTree.combine t6186 l6186 goal solve6187 solve6188
theorem solve6185 : AffineWireTree.Solves t6185 goal := N6185.conclusion
theorem solve6184 : AffineWireTree.Solves t6184 goal := N6184.conclusion
theorem solve6183 : AffineWireTree.Solves t6183 goal := N6183.conclusion
theorem solve6182 : AffineWireTree.Solves t6182 goal := AffineWireTree.combine t6182 l6182 goal solve6183 solve6184
theorem solve6181 : AffineWireTree.Solves t6181 goal := N6181.conclusion
theorem solve6180 : AffineWireTree.Solves t6180 goal := AffineWireTree.combine t6180 l6180 goal solve6181 solve6182
theorem solve6179 : AffineWireTree.Solves t6179 goal := AffineWireTree.combine t6179 l6179 goal solve6180 solve6185
theorem solve6178 : AffineWireTree.Solves t6178 goal := N6178.conclusion
theorem solve6177 : AffineWireTree.Solves t6177 goal := AffineWireTree.combine t6177 l6177 goal solve6178 solve6179
theorem solve6176 : AffineWireTree.Solves t6176 goal := AffineWireTree.combine t6176 l6176 goal solve6177 solve6186
theorem solve6175 : AffineWireTree.Solves t6175 goal := AffineWireTree.combine t6175 l6175 goal solve6176 solve6189
theorem solve6174 : AffineWireTree.Solves t6174 goal := AffineWireTree.combine t6174 l6174 goal solve6175 solve6214
theorem solve6173 : AffineWireTree.Solves t6173 goal := AffineWireTree.combine t6173 l6173 goal solve6174 solve6233
theorem solve6172 : AffineWireTree.Solves t6172 goal := AffineWireTree.combine t6172 l6172 goal solve6173 solve6252
theorem solve6171 : AffineWireTree.Solves t6171 goal := AffineWireTree.combine t6171 l6171 goal solve6172 solve6253
theorem solve6170 : AffineWireTree.Solves t6170 goal := AffineWireTree.combine t6170 l6170 goal solve6171 solve6264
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro w cut hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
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
    have v6116 : Valid t6116 x := by
      refine push_valid 38 t5954 ⟨negLinear l5954, true⟩ x v5954 ?_
      change 0 < evalLinear (negLinear l5954) x
      rw [evalLinear_neg, e5954]
      exact neg_pos.mpr (hneg 4414 (by decide))
    have e6116 : evalLinear l6116 x = signedMass w 2364 := eval_mask w 2364 l6116 (by decide +kernel)
    have v6170 : Valid t6170 x := by
      refine push_valid 38 t6116 ⟨negLinear l6116, true⟩ x v6116 ?_
      change 0 < evalLinear (negLinear l6116) x
      rw [evalLinear_neg, e6116]
      exact neg_pos.mpr (hneg 2364 (by decide))
    exact solve6170 x (fun j => hw.nonneg _) (weights_mass w hw) v6170
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H4 := W113Vega13.PhysicalCase.solution
