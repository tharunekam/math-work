import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
def t2 := AffineClosure.positive t1 l1
def l2 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t3 := AffineClosure.positive t2 l2
def l3 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t17 := AffineClosure.negative t3 l3
def l17 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t18 := AffineClosure.positive t17 l17
def l18 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t158 := AffineClosure.negative t18 l18
def l158 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t159 := AffineClosure.positive t158 l158
def l159 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t160 := AffineClosure.positive t159 l159
def l160 : Linear 13 := ![-1,-1,-1,-1,1,-1,1,-1,1,1,1,1,1]
def t161 := AffineClosure.positive t160 l160
def t162 := AffineClosure.negative t160 l160
def l162 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t163 := AffineClosure.positive t162 l162
def l163 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,-1]
def t164 := AffineClosure.positive t163 l163
def l164 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t165 := AffineClosure.positive t164 l164
def t166 := AffineClosure.negative t164 l164
def t167 := AffineClosure.negative t163 l163
def t168 := AffineClosure.negative t162 l162
def t169 := AffineClosure.negative t159 l159
def l169 : Linear 13 := ![-1,-1,1,-1,1,-1,-1,-1,1,-1,1,1,-1]
def t170 := AffineClosure.positive t169 l169
def l170 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t171 := AffineClosure.positive t170 l170
def l171 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,1,1]
def t172 := AffineClosure.positive t171 l171
def l172 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,-1,1]
def t173 := AffineClosure.positive t172 l172
def l173 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t174 := AffineClosure.positive t173 l173
def t175 := AffineClosure.negative t173 l173
def t176 := AffineClosure.negative t172 l172
def l176 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t177 := AffineClosure.positive t176 l176
def l177 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t178 := AffineClosure.positive t177 l177
def t179 := AffineClosure.negative t177 l177
def l179 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,1]
def t180 := AffineClosure.positive t179 l179
def l180 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t181 := AffineClosure.positive t180 l180
def t182 := AffineClosure.negative t180 l180
def l182 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,1,1,1,-1]
def t183 := AffineClosure.positive t182 l182
def l183 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t184 := AffineClosure.positive t183 l183
def t185 := AffineClosure.negative t183 l183
def t186 := AffineClosure.negative t182 l182
def l186 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t187 := AffineClosure.positive t186 l186
def t188 := AffineClosure.negative t186 l186
def t189 := AffineClosure.negative t179 l179
def t190 := AffineClosure.negative t176 l176
def l190 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t191 := AffineClosure.positive t190 l190
def l191 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t192 := AffineClosure.positive t191 l191
def t193 := AffineClosure.negative t191 l191
def t194 := AffineClosure.negative t190 l190
def l194 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t195 := AffineClosure.positive t194 l194
def t196 := AffineClosure.negative t194 l194
def t197 := AffineClosure.negative t171 l171
def l197 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t198 := AffineClosure.positive t197 l197
def t199 := AffineClosure.negative t197 l197
def t200 := AffineClosure.negative t170 l170
def l200 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t201 := AffineClosure.positive t200 l200
def l201 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t202 := AffineClosure.positive t201 l201
def l202 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,-1,1,-1,1]
def t203 := AffineClosure.positive t202 l202
def t204 := AffineClosure.negative t202 l202
def t205 := AffineClosure.negative t201 l201
def l205 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,-1]
def t206 := AffineClosure.positive t205 l205
def t207 := AffineClosure.negative t205 l205
def l207 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,-1]
def t208 := AffineClosure.positive t207 l207
def l208 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t209 := AffineClosure.positive t208 l208
def t210 := AffineClosure.negative t208 l208
def t211 := AffineClosure.negative t207 l207
def l211 : Linear 13 := ![-1,-1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t212 := AffineClosure.positive t211 l211
def l212 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t213 := AffineClosure.positive t212 l212
def t214 := AffineClosure.negative t212 l212
def l214 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t215 := AffineClosure.positive t214 l214
def t216 := AffineClosure.negative t214 l214
def t217 := AffineClosure.negative t211 l211
def l217 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t218 := AffineClosure.positive t217 l217
def t219 := AffineClosure.negative t217 l217
def t220 := AffineClosure.negative t200 l200
def l220 : Linear 13 := ![-1,-1,1,-1,1,1,1,-1,1,-1,-1,-1,-1]
def t221 := AffineClosure.positive t220 l220
def l221 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,-1]
def t222 := AffineClosure.positive t221 l221
def l222 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t223 := AffineClosure.positive t222 l222
def t224 := AffineClosure.negative t222 l222
def t225 := AffineClosure.negative t221 l221
def t226 := AffineClosure.negative t220 l220
def l226 : Linear 13 := ![-1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t227 := AffineClosure.positive t226 l226
def l227 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t228 := AffineClosure.positive t227 l227
def l228 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t229 := AffineClosure.positive t228 l228
def t230 := AffineClosure.negative t228 l228
def t231 := AffineClosure.negative t227 l227
def l231 : Linear 13 := ![-1,1,1,1,-1,1,1,-1,1,-1,1,-1,1]
def t232 := AffineClosure.positive t231 l231
def t233 := AffineClosure.negative t231 l231
def l233 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t234 := AffineClosure.positive t233 l233
def t235 := AffineClosure.negative t233 l233
def t236 := AffineClosure.negative t226 l226
def l236 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t237 := AffineClosure.positive t236 l236
def l237 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,-1,1,-1,1]
def t238 := AffineClosure.positive t237 l237
def l238 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t239 := AffineClosure.positive t238 l238
def l239 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t240 := AffineClosure.positive t239 l239
def t241 := AffineClosure.negative t239 l239
def t242 := AffineClosure.negative t238 l238
def t243 := AffineClosure.negative t237 l237
def t244 := AffineClosure.negative t236 l236
def t245 := AffineClosure.negative t169 l169
def l245 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t246 := AffineClosure.positive t245 l245
def l246 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t247 := AffineClosure.positive t246 l246
def l247 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t248 := AffineClosure.positive t247 l247
def t249 := AffineClosure.negative t247 l247
def t250 := AffineClosure.negative t246 l246
def l250 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t251 := AffineClosure.positive t250 l250
def t252 := AffineClosure.negative t250 l250
def l252 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t253 := AffineClosure.positive t252 l252
def t254 := AffineClosure.negative t252 l252
def l254 : Linear 13 := ![1,1,-1,1,-1,-1,-1,1,-1,1,1,1,1]
def t255 := AffineClosure.positive t254 l254
def l255 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t256 := AffineClosure.positive t255 l255
def t257 := AffineClosure.negative t255 l255
def t258 := AffineClosure.negative t254 l254
def t259 := AffineClosure.negative t245 l245
def l259 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t260 := AffineClosure.positive t259 l259
def l260 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t261 := AffineClosure.positive t260 l260
def t262 := AffineClosure.negative t260 l260
def t263 := AffineClosure.negative t259 l259
def l263 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,1]
def t264 := AffineClosure.positive t263 l263
def l264 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t265 := AffineClosure.positive t264 l264
def t266 := AffineClosure.negative t264 l264
def t267 := AffineClosure.negative t263 l263
def l267 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t268 := AffineClosure.positive t267 l267
def t269 := AffineClosure.negative t267 l267
def t270 := AffineClosure.negative t158 l158
def l270 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t271 := AffineClosure.positive t270 l270
def l271 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t272 := AffineClosure.positive t271 l271
def t273 := AffineClosure.negative t271 l271
def l273 : Linear 13 := ![-1,-1,1,1,-1,1,1,1,1,-1,-1,-1,1]
def t274 := AffineClosure.positive t273 l273
def l274 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t275 := AffineClosure.positive t274 l274
def t276 := AffineClosure.negative t274 l274
def t277 := AffineClosure.negative t273 l273
def t278 := AffineClosure.negative t270 l270
def l278 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t279 := AffineClosure.positive t278 l278
def t280 := AffineClosure.negative t278 l278
end W113Vega13.C08

namespace W113Vega13.C08.N161
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t161.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,59313,0x1010010000112,[.raw 2 0x1df7fd7 27 0x12c026431012b012a1927322332220a1e0a1c0a190a120a117d17]⟩,⟨2,0x1953f,0x1010010001112,[.raw 2 0x1df7f57 14 0x12c0203040131012f012e022308]⟩,⟨2,0x4a570,0x1121001010001,[.raw 2 0x177ddfd 12 0x1340131012c022308012702]⟩,⟨2,0x312a7,0x110021000011,[.raw 2 0x35fdff5 26 0x13302012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,52427,0x110021001011,[.raw 2 0x35fdf75 34 0x1330203043234192f7d2e192c042b042a64230a200a1d1e1978180a15141102931b]⟩,⟨2,0x3633c,0x1020010000111,[.raw 2 0x1ff7fd5 12 0x12c02013401310127022308]⟩,⟨2,14557,0x20110101110,[.raw 2 0x3fd7757 12 0x1270201340131012c022308]⟩,⟨2,42068,0x1010010100112,[.raw 2 0x1df77d7 24 0x642f02ac2c092b042a642703902332155a10048d11013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t161.length) := [(11949,0,0),(24679,0,1),(24724,0,2),(24430,0,3),(24899,0,4),(24038,0,5),(24493,0,6),(24269,0,7),(24066,0,8),(24121,0,9),(24183,0,10),(24936,0,11),(24835,0,12),(12020,1,1),(24234,1,2),(24442,1,3),(24043,1,4),(24650,1,5),(24361,1,6),(24678,1,7),(24696,1,8),(24843,1,9),(24748,1,10),(23658,1,11),(23783,1,12),(0x715b5,1,17),(0xce418,1,21),(0x1db6e,1,23),(0x30c00,1,24),(0x11f6c8,1,25),(0x17be7a,1,35),(0x395bf9,1,44),(50510,1,47),(0x287eed,1,49),(0x10ab2d,1,50),(0x2aa0c,1,52),(12076,2,2),(24408,2,3),(24093,2,4),(24622,2,5),(24318,2,6),(24412,2,7),(24633,2,8),(24521,2,9),(24450,2,10),(24145,2,11),(24190,2,12),(0x1c8e9,2,52),(12180,3,3),(24377,3,4),(24398,3,5),(24444,3,6),(24398,3,7),(24379,3,8),(24385,3,9),(24410,3,10),(24411,3,11),(24388,3,12),(0x1004cc,3,35),(18512,3,42),(0x68d35,3,44),(0x4b2b4f,3,45),(0x6ecd4,3,48),(0x666544,3,49),(11887,4,4),(24845,4,5),(24212,4,6),(24638,4,7),(24822,4,8),(24787,4,9),(24674,4,10),(23675,4,11),(23848,4,12),(12026,5,5),(24569,5,6),(24219,5,7),(24078,5,8),(24115,5,9),(24238,5,10),(24971,5,11),(24777,5,12),(12137,6,6),(24387,6,7),(24538,6,8),(24410,6,9),(24360,6,10),(24341,6,11),(24427,6,12),(72469,6,29),(0x9fa75,6,35),(12022,7,7),(24273,7,8),(23971,7,9),(24051,7,10),(25084,7,11),(24940,7,12),(12028,8,8),(24103,8,9),(24191,8,10),(24924,8,11),(24779,8,12),(11909,9,9),(23921,9,10),(25360,9,11),(25215,9,12),(8477,9,25),(0x6c4aa,9,29),(64385,9,43),(0x602e6,9,52),(11990,10,10),(25133,10,11),(25067,10,12),(11405,11,11),(23128,11,12),(5333,11,43),(11668,12,12),(0x1b323,12,43),(0x2bb4d,13,44),(0x26006,17,29),(0x4ed68,17,44),(24878,18,43),(22824,24,29),(0x45fb9,24,36),(2466,24,43),(0x910ae,24,44),(0x1f047,25,25),(53053,25,29),(0x130f94,25,34),(0x126ba0,25,35),(0xba1c3,25,44),(27718,25,45),(0x1856cb,25,49),(0x3de41,25,51),(0xe10fb,25,52),(0x57995,26,44),(0x30316,29,32),(0x7a76b,29,35),(0xb0024,29,46),(38072,29,50),(0x3a346,29,52),(74365,30,51),(9077,32,32),(0x8fce8,32,35),(0x2358a,32,39),(38201,32,46),(0x5f9d7,33,35),(47470,34,43),(0x19a2f,35,38),(0x19bd4c,35,39),(0x1dbb4f,35,46),(0x134611,35,49),(0x401c64,35,51),(0x1410cb,35,52),(0xcd5ea,36,39),(0x201de1,36,46),(0x16a614,36,51),(0xa7b2f,39,39),(0x21171b,39,49),(0x14593a,39,51),(44791,43,45),(56170,43,49),(8201,43,51),(0xd7370,44,44),(0x27dd43,44,52),(0x121d2b,45,51),(0xe697c,45,52),(0x1e3018,48,51),(0x1e2c0d,49,51),(0x4c2492,49,52),(29009,50,51),(0x484f5,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(48544,![4,1,-3,0,-4,3,-3,-2,3,-2,-2,2,2]),(110,![35,5,-32,1,-40,28,-25,-22,28,-18,-20,15,22]),(1356,![17,-19,-9,0,-21,15,-2,16,15,24,19,-40,-33])]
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
theorem conclusion : AffineWireTree.Solves t161 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N161

namespace W113Vega13.C08.N165
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t165.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1cc6b435ba148302d6c7220,0x1010010000211,[.raw 2 0x1df7ff5 23 0x12c020a360535052e0420021e041d0219021806111413]⟩,⟨2,0x36a250a2899cb1c94df216,0x1010010000112,[.raw 2 0x1df7fd7 29 0x12c0219367d3401c8310128042632230a200a1e3c1c0a18461302f717]⟩,⟨2,0x2fee77a23b5c03ff11e072a,0x110021000011,[.raw 2 0x35fdff5 26 0x13302012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x992885eb1e45a6bfad4a38,0x1010010201110,[.raw 2 0x1df7f57 12 0x137020131012f012e022308]⟩,⟨2,0x875483d0d77b2bce9dcc9a,0x111021000011,[.raw 2 0x357dff5 25 0x13302090432372d33022b6424021f021928181411020f6913]⟩,⟨2,0xf4ab1b2c2930dd7f59595e,0x1010020101110,[.raw 2 0x1dff757 35 0x13702193601af33323203903101fa2e082b032a05264b25641950180a110a0e03a91b]⟩,⟨2,0x463c3e50b1c2ddaf4d4e88,0x1011010000112,[.raw 2 0x1d77fd7 12 0x12c02090401310224022306]⟩,⟨2,0x2a3751abfd31dc4db5aa92,0x101101210001,[.raw 2 0x375ddfd 12 0x131012f012e022308013702]⟩,⟨2,0x256a2dc820e1dc2bcb6a62,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x9d3a5772d99cf6a136fcc6,0x110101010012,[.raw 2 0x35dddf7 36 0x69373c357d33142e282c052b03f42412214220019e1d081922131a0d04c91b0136020c04]⟩,⟨2,0x17177d6b4c69c9587cd122,0x1010110200110,[.raw 2 0x1dd7fd7 12 0x137012f012e060131022304]⟩,⟨2,0xd97afeff09d22c8d3dba60,0x110011000012,[.raw 2 0x35f5ff7 19 0x1330205360530052c012b081404120611140f]⟩,⟨2,0xcb03ef5b8d8aec9cb63db4,0x1001010101102,[.raw 2 0x1f7775f 36 0x136020c0469373c357d33142e282c052b03f42412214220019e1d081922131a0d04c91b]⟩,⟨2,0x7a068d1d75594827a269ee,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,0x4dee9a2c2b339d013e3ee2,0x1000120111100,[.raw 2 0x1fdf55f 25 0x32372d33022b6424021f021928181411020f69130133020904]⟩,⟨2,0x41af4a7b0a0e462df17ff6,0x210010100110,[.raw 2 0x3df77d7 10 0x12e0223040131020c04]⟩,⟨2,0x3f39159abb466bbb2b1230,0x100101111002,[.raw 2 0x37dd57f 12 0x1310224022306012c020904]⟩,⟨2,0x744f2b67d9cd0c00256e8,0x1201101011001,[.raw 2 0x1f5dd7d 10 0x131020c04012e022304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t165.length) := [(0x10aca82ea6168babd60880,3,40),(0x3a61887253ff32670543c,6,40),(0x367583dcf48452669810,13,43),(0x4ad45b9041c3b85796d4c4,14,25),(0x2dbb58ca49edfdd96d5e258,14,53),(0x742642130225c2c2a7a2a0,16,33),(0x15e64aab9e901a181d0dece,16,52),(0x32f991b590f10f1b530492,16,53),(0x46726b81cb4eac4345416,17,42),(0xd2c522b7d68b4526e1b488,17,50),(0xc4f86b47957c74b2d1267c,18,18),(0x96db6ff615ce1dd6b8bdc4,19,19),(0x11cc083009b460bc48639b4,19,44),(0x308fa8491f556ba794341c,19,51),(0x99e3f7b9e430d8bbaabd78,19,53),(0x5ab5ec92581d9e5db7a4fe8,20,24),(0x1619f9038924142ae619f38,20,39),(0x47f0596b728728e2eb5e4a,20,43),(0x32f991b590f10f1b530492,20,46),(0x7aca7636b45504b45d53fe,20,54),(0x1e67dfdecfc79df4176ee26,21,54),(0x2ec3caec101b629a5b9a7b8,22,51),(0xb71078607a43a91441e724,22,54),(0x7a14a823a0c2fdadb88a1c,24,43),(0xbb12e4e8a4694cdaf913ea,24,47),(0xaf08c46e3f96253815a34c,25,29),(0x2b7ee2864f155b6fcfe1c78,26,44),(0x44783d1b1cf80f165cb342e,26,55),(0x15a637041479786e2a42730,27,29),(0x3ef605a06fc84a8b25d47ca,27,55),(0x3227bd1b7dd82cd8014b1f2,28,51),(0x1abbce93b7c70b0daefdc86,28,55),(0xe3a8443fb59769bc4780f0,29,29),(0x57af5841cf27e1183cc120,29,30),(0x1c3221e2abe78c1e6df6a24,29,31),(0x45ad5148c4fbbd409d899c,29,38),(0x22ec494429ec5e0ce112904,29,39),(0x1231a6a360ece050ca52e,29,43),(0x19abefba7a7185e7c90ed2,29,51),(0xb661ae32f72b7b93b7ff2c,30,44),(0xaf67e7ef11ba64f72a23c8,31,32),(0x65efc4a560b54566c432b2c,31,44),(0x2fc87add3cff79b95ffa540,31,55),(0x12e265a7736bec9d050544,32,38),(0x97631a624bdfe528aad6,32,40),(0x838ebf8ba7032b4a7caa1a,32,54),(0xb1cf2b10620b865ecf256,33,46),(0x1558527b495ef2bce92194a,33,51),(0x196777842936735ff77f2a0,33,53),(0x3b45cfec9dc91b3a762934,38,39),(0xd9c21eb81f26c932a34bc,38,47),(0x2aa6b0cc26536ea5b9f24,38,50),(0x7b0b4ac0ef297d9f6f023,38,51),(0x33aeca523ca8a00c48dcc2,38,52),(0x1787395c073ff5c3acb6bd,38,54),(0x59f0638633b3f7e7cdcc8d,38,55),(0x30a9db1acbaa3e1d30b627,39,40),(0x11183d93745c6608297bd,40,43),(0x5711254804ec5ddb80c2d,40,47),(0x7628b29f1045d1119fda0c,40,49),(0x34c68b626b8080125dd6a0,40,52),(0x60ac1baf0df1443bc9bb6f,41,44),(0xe8dab74d5ae139a774ec4,41,51),(0x1705610b883d557712188d,42,44),(0x114b51dbc311cc65d6f656,42,50),(0x336e14329b34e1ef6c7fd5,42,51),(0x1e212a00debea0e57d27fa,42,53),(0x64583361cca907f6780b1,43,43),(0x28dc9017669af11b8ff8a3,43,44),(0x34f4130db88ad71bf255a6,43,49),(0x28a18e9fe3bec0982f5767,43,51),(0x40ddb588f778b1925c60a,43,54)]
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
theorem conclusion : AffineWireTree.Solves t165 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N165

namespace W113Vega13.C08.N166
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t166
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t166.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,36158,0x111021000011,[.raw 2 0x357dff5 21 0x13302090405350533052c14240a23022008180f0f]⟩,⟨2,0x4f3ec,0x1010210101110,[.raw 2 0x1df7757 19 0x52c0a2402200219041402100a030f0f013702]⟩,⟨2,0x4ef91,0x110021000011,[.raw 2 0x35fdff5 26 0x13302012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x18afc,0x1010010000211,[.raw 2 0x1df7ff5 23 0x12c020a360535052e0420021e041d0219021806111413]⟩,⟨2,0x1aeb0,0x1101201010001,[.raw 2 0x177ddfd 8 0x137020c04012702]⟩,⟨2,0x197d8,0x110101010012,[.raw 2 0x35dddf7 35 0x1963501963301962c062b012904d8240a21782001f01d3c193c100687170136020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t166.length) := [(16075,0,0),(32667,0,1),(32505,0,2),(32228,0,3),(32121,0,4),(32202,0,5),(32466,0,6),(31747,0,7),(32207,0,8),(32340,0,9),(32216,0,10),(32533,0,11),(32534,0,12),(15454,1,1),(31608,1,2),(32433,1,3),(32962,1,4),(32363,1,5),(31443,1,6),(33722,1,7),(32230,1,8),(31771,1,9),(32223,1,10),(31396,1,11),(31321,1,12),(0x587cf2,1,44),(15946,2,2),(0x2b03c1,2,3),(32588,2,4),(32315,2,5),(31844,2,6),(32998,2,7),(32260,2,8),(32026,2,9),(32253,2,10),(31790,2,11),(31779,2,12),(16115,3,3),(32119,3,4),(32242,3,5),(32314,3,6),(32138,3,7),(32275,3,8),(32307,3,9),(32270,3,10),(32315,3,11),(32347,3,12),(0x7ebc5,3,15),(0x2a7ef2,3,24),(0x38fd2,3,26),(91838,3,38),(90018,3,46),(0xe75e4,3,49),(0xcfbbf,3,54),(16007,4,4),(32171,4,5),(32687,4,6),(31367,4,7),(32203,4,8),(32485,4,9),(32240,4,10),(32718,4,11),(32756,4,12),(16126,5,5),(32337,5,6),(32129,5,7),(32280,5,8),(32309,5,9),(32258,5,10),(32328,5,11),(32346,5,12),(15910,6,6),(33082,6,7),(32247,6,8),(32019,6,9),(32224,6,10),(31738,6,11),(0x2e2e39,6,12),(0x19ac92,6,34),(0x21656a,6,35),(69163,6,51),(0x24e78,6,53),(15388,7,7),(32308,7,8),(32750,7,9),(32299,7,10),(33194,7,11),(33269,7,12),(0xf7116,7,44),(16135,8,8),(32300,8,9),(32275,8,10),(32240,8,11),(32281,8,12),(16056,9,9),(32272,9,10),(32001,9,11),(31915,9,12),(0x2133f,9,32),(0x118287,9,44),(16133,10,10),(32233,10,11),(32266,10,12),(0x66c90,10,52),(0x16f030,10,53),(15826,11,11),(31663,11,12),(15772,12,12),(0x474570,12,52),(0x17a474,12,53),(0x678fa,13,44),(59507,16,25),(46633,16,32),(0x8164b,16,44),(0x1a582a,17,35),(8135,17,44),(0x54986,20,24),(27853,20,25),(93017,20,32),(0x2024f,20,39),(0x3fb2c,20,46),(0x1c62db,20,51),(28177,20,52),(0x8187f,20,53),(0x26e38,23,44),(36587,24,25),(39986,24,29),(0x2ccf75,24,35),(0x22619,24,36),(0x8511d,24,44),(56538,24,47),(0x1f86d,25,36),(0x1c7bf,25,46),(0x56dc2,26,44),(49071,27,32),(0x2491b,29,32),(23033,29,38),(1486,29,49),(0x19b6f,29,51),(0x3c6d5,29,53),(0x86c95,29,54),(0x4d240,29,55),(0x1fe30,30,32),(40999,31,32),(0x1ecfa,31,44),(0x444b8,32,46),(49922,32,48),(0x28093,32,49),(0xed4d6,32,51),(0x3bd72,32,53),(74000,32,54),(45038,35,43),(0x6932be,35,51),(0xe1d27,35,52),(0x161908,35,53),(0x1492c1,35,54),(61429,36,38),(52464,38,44),(5591,38,47),(562,43,43),(39782,43,50),(14851,43,54),(34180,44,53),(0x195f6,47,51),(0x8171a,47,53),(0x190d62,50,51),(0x42af4,50,53),(0x29378c,51,51),(0x12d23e,51,52),(0x395fde,51,53),(0xb5c96,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(76041,![4,-4,2,0,-3,-1,3,-2,-1,4,2,-2,-1]),(67408,![3,-4,-1,0,-2,1,-2,-2,-1,-3,-2,4,3]),(1028,![14,-38,-20,3,22,3,-22,40,-1,-13,-1,-25,-27])]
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
theorem conclusion : AffineWireTree.Solves t166 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N166

namespace W113Vega13.C08.N167
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t167.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1343ee58c2978e19de73ea776,0x1010010000211,[.raw 2 0x1df7ff5 19 0x12c0205340531052e04200219041114090f0f]⟩,⟨2,0x146ef853ff2238d9643faefa,0x1010010001112,[.raw 2 0x1df7f57 14 0x12c0203040131012f012e022308]⟩,⟨2,0x243f65f0486df6e355859266,0x1011010000112,[.raw 2 0x1d77fd7 12 0x12c02090401310224022306]⟩,⟨2,0x8ee67ba637071bfc8e7b2f6a,0x110021000011,[.raw 2 0x35fdff5 26 0x13302012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0xbb279ec5966cddb8185b6f0a,0x1110001020011,[.raw 2 0x15fdff5 23 0x1360131012c022308053405330220021d06180a090a0d]⟩,⟨2,0x60472a79c2d5bae6d9220506,0x101101011002,[.raw 2 0x375dd7f 24 0x13102642f02ac2c092b042a642703902332155a10048d11]⟩,⟨2,0x11084f854ed5ecf9587c1824,0x1210010100110,[.raw 2 0x1df77d7 10 0x12e0223020c06013102]⟩,⟨2,0x38df57e15c13a31f61611856,0x1000120111100,[.raw 2 0x1fdf55f 21 0x53605340533052c0220061802120a0f0133020904]⟩,⟨2,0x4b344b88a3f7b5609bed7dbc,0x110011000012,[.raw 2 0x35f5ff7 29 0x1330219350f342d320a2f042b14220c18081620140213081214115f19]⟩,⟨2,0x1eee64ad456ccca7f8ef1210,0x201101011001,[.raw 2 0x3f5dd7d 10 0x13102012e0223020c06]⟩,⟨2,0xe83600d5940f338d5731e7e,0x1001120110100,[.raw 2 0x1f5f5df 33 0x193632324b2e322c022b022a19250196231e1d1e197818141101e1190133020304]⟩,⟨2,0x45b381315c2ef6f920429a4,0x110101000102,[.raw 2 0x35ddfdf 33 0x1320201e1351934019633072b02283227322301fa22321946184614640302c519]⟩,⟨2,0x114cabddfbedfbf304975ef4,0x110101001102,[.raw 2 0x35ddf5f 21 0x13202030405350533052c1422021d041904180f0f]⟩,⟨2,0x55c54bfa70b5ba3df4ac822,0x210010100110,[.raw 2 0x3df77d7 10 0x12e0223040131020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t167.length) := [(0x228119a03d4650c4a50db358,3,43),(0x51947423c14e21e8ac131c78,13,29),(0x3688bd6256fa3ccdd90f0d98,13,35),(0x54131e4ef42a750f829f8b44,14,20),(0xa5dbf07b6be7dcab6bf54620,14,51),(0xa45c36599867e67ece18ba7c,14,52),(0x130b7cc84dbb6aab7efc086a8,15,52),(0x6b5f5278bb9eca2edc8d818,16,44),(0xd16126f89ae2c5dc4848ccf8,16,52),(0x77b94d6d17dedd14b1027da0,16,53),(0xec88eee6dca8a3c15b342de4,16,54),(0x405167b9ea908ff365cde828,18,34),(0x359b33213d3fbcdd4d859394,18,36),(0x269b11fb17eae9200277ae48,18,52),(0x473a9bb674aebd4f613d0c56,18,54),(0x2664c776d5e66aa663113196,19,47),(0x156cd0480fbfb5bd464831eb4,19,54),(0x4e527f0a0cf78c0f8677664,20,26),(0x394993c6305c2928815a8304,20,31),(0x6ae04bb3e18b6fa5bbfc7438,20,33),(0x47abc81754c1b57fee1b15e,20,38),(0x11fda320212fe3858354c378,20,40),(0xb4302e281020da22a7895e8,20,43),(0x9d1ec31519f73bc253bcf894,21,29),(0x2c864bb8471bcf0406b5ef15c,21,35),(0x4714f96e9b5a894fe8f90706,21,51),(0x5cfdd154c755891af303de98,21,52),(0x6ac744abab86cdc5130f6806,22,46),(0x13297fb8543cc3d8e38c45d32,22,52),(0x1385fc84bde9566c05796d1c0,24,24),(0x254a8ad15ecb4d56217fade,24,40),(0x1338e09c3bc5a245b6da60214,24,47),(0xc004a8ca15fcce806a9cacb2,24,50),(0x85444a86feeac3a27fb2a7e,25,42),(0x1c3e5be232b0c95d9d25d4c0,25,50),(0x1524d9bd07327ba4f9e08cdac,26,35),(0xa5eae2f19d7ca18f2398f700,26,44),(0x61d258629271371baddf98e4,26,53),(0x17b9d826c423f63b1f057d254,26,54),(0xf25d96234cbad8d43c43964e,27,44),(0x69158f42c882323534bd3ea4,28,29),(0x17228708ed68f36653ef1c888,28,51),(0x17c5af152b9f94ee797ab944,28,54),(0xa97f08f780b22acd02b065c0,29,32),(0xcb425e2e5f0b82667b53246,29,38),(0x1ac8888e8e6e6945dcb29d78,30,32),(0x1598d0a0c31ff42835ac44aba,31,54),(0x56aee42769a2c451bcc721cc,32,32),(0xda0cc61679f532c10f7f36a,32,38),(0x12a0f6d1509dbfe1feaa98742,32,46),(0xe8b6c4ab07b600813646d68,33,35),(0x1122751bc3b7c58e31a4578f0,33,51),(0x82c095e9e2b40b0555f4bb30,33,52),(0x475cdade9813caccc6a76946,33,53),(0x1851c385116d828aa12c9c0c,34,40),(0x335ed2aae0ddf035ce53a4b8,35,38),(0x14bdd977529db3742cd7717c,35,41),(0x247ccfebb61283673dc4dea,35,42),(0x1a5939b9b57b6471c41af711,38,51),(0x32172fd59ad3d6891af13ca,40,43),(0xb1a2d55137e28d8032866a2,40,46),(0xc0b51599cfb7e2d11207bbb,40,49),(0x136597181fdaae7021a6b6d1,40,51),(0x203a23301dde615003502f22,40,52),(0x9cf7115cde951de00b8c710,41,52),(0x2b4331367f59b265cc570934,42,44),(0x15663ca7ba50e1444faa8c3e,42,51),(0x10cc5bbefe76ef4d636c16a2,42,52),(0xf14a802eaff9a449948068f,42,54),(0xb59bb8fbea2d0eb42d7df2,43,43),(0x465565ff41ba52ac0cb7a1c6,43,44),(0xe93d0840760f0f9192ed0a3,43,51),(0x247089fa76ee0678126f42ee,43,52),(0xf7c2555983c39e43c5bb73f,43,53),(0x25f73868a29fb50b3ada2ea6,43,54),(0x67a899c5cf91e2e095ceb362,52,54)]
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
theorem conclusion : AffineWireTree.Solves t167 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N167

namespace W113Vega13.C08.N168
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t168.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x585aa,0x110021000011,[.raw 2 0x35fdff5 24 0x13302012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,29668,0x10210100100,[.raw 2 0x3df77df 10 0x135020131020c020106]⟩,⟨2,0x21df7,0x1010210100100,[.raw 2 0x1df77df 10 0x135020c040131020104]⟩,⟨2,0x2763c,0x1010210100110,[.raw 2 0x1df77d7 10 0x135020c020106013102]⟩,⟨2,64587,0x10110200100,[.raw 2 0x3dd7fdf 12 0x1350201310223020c020108]⟩,⟨2,0x2b12b,0x1010010000211,[.raw 2 0x1df7ff5 19 0x12c0205340531052e04200219041114090f0f]⟩,⟨2,11768,0x1101201011001,[.raw 2 0x177dd7d 10 0x131020c040135020104]⟩,⟨2,55567,0x1101201011011,[.raw 2 0x177dd75 10 0x131020c020106013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t168.length) := [(3952,0,0),(6822,0,1),(6815,0,2),(6764,0,3),(8249,0,4),(6446,0,5),(6796,0,6),(6377,0,7),(6708,0,8),(7265,0,9),(7148,0,10),(6205,0,11),(6500,0,12),(3572,1,1),(6927,1,2),(6982,1,3),(6937,1,4),(6974,1,5),(0x2f3af2,1,6),(6937,1,7),(6822,1,8),(0x7ca43,1,9),(7170,1,10),(6805,1,11),(6922,1,12),(93626,1,14),(46311,1,25),(29455,1,38),(0x10b031,1,44),(3562,2,2),(6978,2,3),(6515,2,4),(6920,2,5),(6907,2,6),(6730,2,7),(7205,2,8),(6438,2,9),(6764,2,10),(7564,2,11),(7211,2,12),(3553,3,3),(6237,3,4),(7009,3,5),(6913,3,6),(6935,3,7),(7134,3,8),(6423,3,9),(7014,3,10),(7754,3,11),(7034,3,12),(0x1121a0,3,17),(0x18de83,3,29),(0x1cc0b,3,32),(0x4ede45,3,35),(0x1a98e8,3,46),(0x282a14,3,52),(4158,4,4),(6710,4,5),(6275,4,6),(6125,4,7),(7007,4,8),(6955,4,9),(6120,4,10),(6516,4,11),(7167,4,12),(3634,5,5),(7101,5,6),(7579,5,7),(6851,5,8),(7336,5,9),(7031,5,10),(6496,5,11),(6896,5,12),(3492,6,6),(6853,6,7),(6975,6,8),(6474,6,9),(6609,6,10),(7897,6,11),(7409,6,12),(0x1177bb,6,29),(0x1b37c,6,32),(0x48e38b,6,35),(3847,7,7),(7065,7,8),(6732,7,9),(6378,7,10),(7274,7,11),(7284,7,12),(0x508ea3,7,44),(3574,8,8),(7053,8,9),(7230,8,10),(6577,8,11),(6799,8,12),(3635,9,9),(6237,9,10),(7076,9,11),(7525,9,12),(0x5f336,9,32),(0x32a36,9,44),(0xf513e,9,53),(3452,10,10),(8361,10,11),(7236,10,12),(3486,11,11),(6216,11,12),(3397,12,12),(0xff442,12,25),(0x3bd3df,12,52),(6634,13,32),(0x60890,13,44),(31581,14,29),(72586,14,36),(0x2beec,14,44),(0x4a0b7,16,44),(88304,17,20),(6800,17,25),(0x89321,17,29),(77289,17,32),(0x277990,17,35),(0x8dff0,17,36),(0x65df8,17,44),(0x19ef9,19,44),(0x22778,20,24),(37025,20,25),(19152,20,43),(0xb25a7,20,46),(0x2b86f,20,52),(35057,24,29),(0x25f76,24,32),(0x1113e8,24,35),(97343,24,53),(0x90522,25,34),(0xbe49d,25,35),(0x3b26f,25,46),(0x472d2,26,44),(0xb8eb3,29,46),(0x6bec4,29,49),(0x154cdd,29,51),(0x7fe1e,29,52),(0x4b5ca,30,44),(4440,32,43),(0x694bd,32,46),(0x801ed,32,51),(28371,35,43),(0x3ff252,35,46),(0x2bd2bc,35,49),(0x6b870a,35,51),(0x28b651,35,52),(0x966fd,36,46),(0x49ce5,36,49),(0x8f6f3,36,51),(0xe5c7b,36,52),(1015,43,43),(55087,43,53),(16562,44,45),(0x2a1be,44,49),(0x8c222,44,51),(75716,48,51),(0xc6cfa,50,51),(0x36640,51,51),(0x27a71,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(20355,![3,0,1,-1,-4,1,1,-3,1,-1,-3,1,1]),(2435,![36,26,-19,-17,31,-10,-7,-36,-10,40,7,-11,1]),(142,![14,9,-11,-18,-14,9,-15,-18,8,-24,-39,40,31]),(481,![40,-23,-13,31,5,-14,-28,-4,-13,-5,-4,2,-17]),(10376,![1,0,0,-2,3,1,-2,0,1,2,-3,-4,1]),(997,![8,-3,-5,-18,30,9,-17,4,9,16,-30,-40,13]),(1505,![6,11,5,-19,-5,-2,10,-23,-3,-18,-40,36,39]),(76099,![1,0,1,0,-2,0,4,-1,0,1,0,-2,1]),(1057,![20,-11,19,8,23,-30,-8,-40,19,-19,19,4,-11])]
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
theorem conclusion : AffineWireTree.Solves t168 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N168

namespace W113Vega13.C08.N174
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t174.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x7c2d8,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,92824,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,99630,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,16061,0x1001201111001,[.raw 2 0x1f7d57d 8 0x12f020304012e02]⟩,⟨2,0x2e96b,0x1010010000112,[.raw 2 0x1df7fd7 25 0x12c0219366431012b012a322732230a200a1c0a1914127d15]⟩,⟨2,34418,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,57609,0x110100021100,[.raw 2 0x35dff5f 25 0x13402030401290521051e0a1a2019051705150511050d6913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t174.length) := [(33139,0,0),(65115,0,1),(65837,0,2),(65721,0,3),(65332,0,4),(66046,0,5),(66661,0,6),(65939,0,7),(66181,0,8),(66454,0,9),(66792,0,10),(65164,0,11),(65356,0,12),(33015,1,1),(66433,1,2),(0x85ea2f,1,3),(66393,1,4),(65402,1,5),(65674,1,6),(66106,1,7),(65448,1,8),(65749,1,9),(65386,1,10),(66382,1,11),(66087,1,12),(16621,1,40),(0xdd6cf,1,44),(32785,2,2),(65984,2,3),(65893,2,4),(65985,2,5),(65292,2,6),(65689,2,7),(65963,2,8),(65402,2,9),(65437,2,10),(66418,2,11),(66300,2,12),(0x17802d,3,3),(66103,3,4),(65759,3,5),(65672,3,6),(65917,3,7),(65719,3,8),(65750,3,9),(65603,3,10),(66050,3,11),(66008,3,12),(0xd31c8,3,29),(0x303b0e,3,35),(63268,3,43),(0xee1fb,3,44),(0x1f0c9f,3,46),(0x2d84e,3,55),(0x2045fa,3,56),(33363,4,4),(65554,4,5),(65003,4,6),(65915,4,7),(65603,4,8),(65244,4,9),(64884,4,10),(66890,4,11),(66558,4,12),(32983,5,5),(66488,5,6),(65998,5,7),(65930,5,8),(66368,5,9),(66432,5,10),(65294,5,11),(65490,5,12),(33138,6,6),(65603,6,7),(66457,6,8),(0x4485d,6,9),(66640,6,10),(65232,6,11),(65542,6,12),(0x9bfe5,6,25),(66319,6,29),(0x189669,6,35),(32914,6,43),(0x240d2b,6,45),(0x1c6c7f,6,46),(0x5ca9d3,6,49),(0x2a930,6,52),(32869,7,7),(65958,7,8),(65667,7,9),(65692,7,10),(66034,7,11),(66043,7,12),(32951,8,8),(66313,8,9),(66410,8,10),(65253,8,11),(65432,8,12),(33019,9,9),(66401,9,10),(65433,9,11),(65694,9,12),(0x1055cc,9,25),(0x10018d,9,36),(0x1c94e4,9,55),(33480,10,10),(64869,10,11),(65255,10,12),(33278,11,11),(66257,11,12),(33059,12,12),(0x1efe3,14,39),(2744,14,43),(63080,14,52),(0x49205,14,55),(0x1faf6,17,55),(0x1b90d,20,25),(12374,20,44),(55719,22,55),(0xaae1f,24,44),(0x4d941,24,52),(0x19894,24,55),(0x1f13c,25,37),(9721,25,38),(61415,25,50),(0xc0911,25,56),(0x15a781,30,35),(0x2abfd,35,43),(0x2b4219,35,46),(0x3051eb,35,50),(0xfbe29,35,53),(0xb9e3e,35,55),(45694,36,44),(0x132b63,36,49),(0x3c63b,36,56),(0x166459,37,39),(10524,37,43),(0x36388,37,55),(27646,38,52),(14987,39,40),(0x216084,39,44),(0x24d986,39,49),(0x4f844,39,54),(0x2599d,39,56),(5347,40,43),(62634,40,49),(5263,40,51),(48485,43,44),(41000,43,46),(29026,43,50),(0x33274,43,56),(0xb5b65,44,44),(0x99606,44,46),(0x65a3c,44,49),(0x43f3c,44,51),(0x1ac82,45,46),(0x1ea84d,46,48),(0x5518b,46,49),(0x20b43d,46,50),(0x7d4d0,46,56),(0xba4a8,49,52),(0x2b556,49,55),(0x13eeac,50,55),(0x2845f,51,55),(0x40356,52,52),(0x1d0fe6,52,56),(4571,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(757,![24,24,-40,2,-19,26,-28,-22,26,-24,-5,15,17]),(277,![3,-2,-1,-1,-4,2,3,0,2,2,4,-3,-2]),(442,![28,-21,-14,-9,-36,19,30,-4,19,21,40,-34,-21]),(30946,![2,1,-1,0,0,-1,2,3,-1,-4,0,2,-4]),(0x18b76,![2,-4,2,3,0,0,-3,-1,0,-2,0,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t174 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N174

namespace W113Vega13.C08.N175
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t175.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,14286,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,0x23809,0x1121001010011,[.raw 2 0x177ddf5 39 0x9c93707b63607b63502f7344b2f082b0f28082602de2302fc1d0a15781201dc0e13f61b013802]⟩,⟨2,0x3d637,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,71131,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,85827,0x1101001210011,[.raw 2 0x177ddf5 33 0x323769364b354631012b02ac230c21021d16194e1304120a110a0e02e31b013802]⟩,⟨2,0x32c5e,0x1010010000112,[.raw 2 0x1df7fd7 34 0x12c027838193602a231022b012a01be231e1e281c141a0a19301314120a1103861b]⟩,⟨2,1570,0x1001201111001,[.raw 2 0x1f7d57d 8 0x12f020304012e02]⟩,⟨2,0x2865b,0x20110101100,[.raw 2 0x3fd775f 39 0x1380209c93707b63607b63502f7344b2f082b0f28082602de2302fc1d0a15781201dc0e13f61b]⟩,⟨2,28152,0x110100021100,[.raw 2 0x35dff5f 25 0x13402030401290521051e0a1a2019051705150511050d6913]⟩,⟨2,28737,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13302012d020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t175.length) := [(5758,0,0),(10329,0,1),(9059,0,2),(9033,0,3),(7906,0,4),(9142,0,5),(8979,0,6),(8456,0,7),(9086,0,8),(9046,0,9),(10206,0,10),(9241,0,11),(9066,0,12),(4888,1,1),(9043,1,2),(0x422611,1,3),(9047,1,4),(9648,1,5),(9264,1,6),(9077,1,7),(9056,1,8),(9481,1,9),(9085,1,10),(9856,1,11),(9247,1,12),(0x82029,1,13),(0xab4eb,1,37),(99733,1,40),(0x3b75f5,1,53),(0x3956d6,1,54),(5101,2,2),(9238,2,3),(10528,2,4),(8366,2,5),(9261,2,6),(9513,2,7),(8538,2,8),(9682,2,9),(8657,2,10),(9877,2,11),(10032,2,12),(4765,3,3),(9202,3,4),(9866,3,5),(9447,3,6),(9469,3,7),(9478,3,8),(0x31f8fc,3,9),(9159,3,10),(9635,3,11),(9296,3,12),(0xed2a0,3,29),(0x2f4999,3,39),(0xa78ca8,3,44),(0xc71fb,3,48),(0x4ed697,3,49),(0x87351,3,51),(5370,4,4),(8126,4,5),(9515,4,6),(9894,4,7),(9141,4,8),(9328,4,9),(9097,4,10),(8852,4,11),(9812,4,12),(5792,5,5),(9455,5,6),(9396,5,7),(10110,5,8),(9480,5,9),(9300,5,10),(9651,5,11),(8358,5,12),(4649,6,6),(9541,6,7),(9624,6,8),(9581,6,9),(9344,6,10),(9225,6,11),(9475,6,12),(0x281ace,6,35),(0x5d66d,6,55),(4807,7,7),(9638,7,8),(9274,7,9),(9066,7,10),(9397,7,11),(9838,7,12),(5190,8,8),(9159,8,9),(9958,8,10),(8536,8,11),(8733,8,12),(4548,9,9),(8769,9,10),(10290,9,11),(10074,9,12),(0x8430d,9,25),(0x1da179,9,55),(5120,10,10),(8630,10,11),(9405,10,12),(5340,11,11),(9406,11,12),(4726,12,12),(0x5856f,13,35),(40111,14,25),(76121,16,44),(0x65bad,17,55),(0x23db2,20,25),(69316,20,44),(0x30eff,21,55),(10089,22,25),(84428,24,55),(60355,25,27),(0x1a0b6,25,29),(0x11dd12,25,44),(0x7450a,25,45),(0x2b4cb,25,48),(0x60769,25,49),(0x33c74,25,54),(31421,25,55),(0x1f069,29,44),(0x967f8,29,49),(0x876f2,31,35),(0x2c660,32,55),(5414,35,38),(13914,35,40),(0x28afea,35,44),(0x19f863,35,46),(0x3337ca,35,49),(0x8ace6,35,50),(0x2bd220,35,53),(0x63fca1,35,56),(11222,37,43),(0x20fd2,37,44),(15811,38,55),(1504,40,43),(8769,40,44),(39641,40,49),(42680,43,53),(0x288e2d,44,46),(0xae28d,44,52),(0x4d4aa,44,54),(0x1ac446,46,48),(0x1da3f7,46,49),(0x32cba3,46,50),(0x127e54,46,51),(0x9caee,46,52),(0x27f407,46,55),(0x2f6f80,46,56),(0x2cf43,48,53),(0x25ab32,49,53),(0x17e1fd,49,56),(0x85d7f,50,55),(0x31c8e,51,53),(9685,52,52),(0x1f201e,52,54),(0x48e9c,52,55),(0x2f26a,54,55),(26780,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(38279,![4,2,-4,0,-3,3,-4,-3,3,-2,0,1,1]),(14775,![1,0,-1,0,-1,1,0,1,0,3,2,-2,-4]),(164,![10,4,-12,0,-15,6,-1,13,1,27,21,-22,-40]),(105,![19,4,1,0,-22,7,40,0,-19,-25,4,28,-17]),(1306,![2,-40,2,0,11,10,-9,-12,-10,-22,23,-11,-7]),(515,![35,11,-34,1,-40,34,-2,-9,18,-4,23,-13,-32]),(2221,![13,18,12,5,-22,10,-4,-10,-25,10,-19,40,4]),(5036,![40,0,4,-12,-2,-39,-5,-12,-13,-5,20,-6,13])]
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
theorem conclusion : AffineWireTree.Solves t175 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N175

namespace W113Vega13.C08.N178
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t178.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x24fad9fa85654a4,0x110010000112,[.raw 2 0x35f7fd7 10 0x12d0201380131012f06]⟩,⟨2,0x2a91a95ff55e974,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0x184c174385f7834,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013302]⟩,⟨2,0x43c755f6c584f7c,0x100100111200,[.raw 2 0x37df57f 18 0x13901380137013301310a012c0209020606]⟩,⟨2,0x45142a9e70f55c2,0x101201011001,[.raw 2 0x377dd7d 10 0x131020138012f012e06]⟩,⟨2,0x5c3f10d372c8e,0x101101210001,[.raw 2 0x375ddfd 28 0x46372d31142f012b2823121d141c0a190a150a130a11018c17013802]⟩,⟨2,0x369792162697d78,0x101121010001,[.raw 2 0x375ddfd 29 0x19394b3701c831322e642c0128192704260a1d32193209019617013802]⟩,⟨2,0x4b366d441b8ff40,0x210001010011,[.raw 2 0x3dfddf5 19 0x1390202380137013601330331012c0125020f]⟩,⟨2,0x24662fd566aa10e,0x110001020011,[.raw 2 0x35fdff5 26 0x13902012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0xa3bb71b09f0bba,0x110001021011,[.raw 2 0x35fdf75 28 0x139013801310601e1340b2a022902261421141a5a1901c81803f411]⟩,⟨2,0x2bc076e1162ddc0,0x110210000110,[.raw 2 0x35f7fd7 10 0x12e0201380131012f06]⟩,⟨2,0x180f4350fac07f0,0x110210001110,[.raw 2 0x35f7f57 10 0x1380131012e06012f02]⟩,⟨2,0x253501af808ff6c,0x1010010000211,[.raw 2 0x1df7ff5 19 0x12c020136013401330231012702230406020f]⟩,⟨2,0x8bb77e7d7f48f8,0x1010010000112,[.raw 2 0x1df7fd7 29 0x12c020a37233105270a230420021e061c021a04190416041304123219]⟩,⟨2,0x1ce8e04a44979cc,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13302012d020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t178.length) := [(0x125d4e4afa8b6e30,1,6),(0x2499732980e6d568,1,54),(0xed5080109d61b04,3,14),(0x18639ebe25e7646,3,42),(0x19bbef7f127d572,3,43),(0x5b6b1675c441a70,6,6),(0x3c64d05b08f0dec4,6,39),(0x72fbf232491565a8,6,46),(0x26a77343e373e70,9,39),(0xfa23d846abd256c,9,50),(0x17d78f1d699a9c0,14,25),(0x194dd0e92786838,14,48),(0x24f41a78f75b04c,14,49),(0xd90f548a14b7378,14,50),(0x130439904a9f6b24,15,49),(0x4d16a7bb54c0e16,15,56),(0xf7c3ca78483e6d8,16,56),(0xf6958d401373b28,16,57),(0x1e5e0d89f93ce30,17,17),(0xc035e8aa8984554,17,53),(0x1c3bcd1462ba0b8,21,25),(0x406344379628838,22,35),(0x6ca41f3fc1b9f60,22,44),(0x2d80ed6e07aada0,22,57),(0x1443c701db2a638,24,24),(0x43ac4190d59ba54,24,52),(0x12e680f06577cf70,24,55),(0x35093af0b4f7c10,25,25),(0x822c26290d32680,25,35),(0xb95a4c7baec228,25,38),(0x56b89fb6633f28,25,40),(0x61de86c45904698,25,44),(0x1d2c84c4a1492b2,25,49),(0x74513ff3a7e513c,25,50),(0x3450dbe32dbd238,29,55),(0x15c9525b0d4eb8,29,57),(0x299187bd0dd3164,31,56),(0xaaa7301d938ef3e,33,49),(0x9bb8d1eee3931cc,33,55),(0x6486f6178c60420,33,57),(0x2439943b59b7b4d0,35,35),(0x3a5b5795daf714,35,40),(0x27a5b920ac1c0810,35,50),(0x531e197a69dbe0d4,36,53),(0x4a38037d9261642c,36,55),(0x24279bd81f11eb24,37,50),(0xc4c90a22d891ee,38,49),(0x18f7a6bfdf7d6bc,38,51),(0x83182618a42ac3c,39,39),(0x80238cb79ad6e2,39,40),(0x80021ff613df056,39,46),(0x511c59df48e8a,40,43),(0xbf4c668f77c5bb,40,56),(0x18aaba1cee968bf,42,49),(0x22c02a8fdd36496,42,57),(0x2527ca6d990582a,43,49),(0x196097b20e4fdc2,43,57),(0xea9a4a659988972,44,44),(0x1165827807d7f7c6,44,45),(0xaa1823c5f55b9c2,44,49),(0xac5e1cec5e2a59a,44,54),(0x1dc341d41c1e381e,44,55),(0x218e1a64cdce12ff,44,56),(0xb04e0ebfa14e75a,45,57),(0x687370d67757509,46,49),(0x57ae412ebcaea60,46,55),(0x1c651a2f8ab87b99,49,53),(0x789c1301cd8d404,50,56),(0xb386a5dba7b91d2,51,53),(0x13a988bc613a6ce6,51,55),(0x93e2883e063ae6,52,52),(0x9691154ff024e14,52,55),(0x15ed625f6fba76c7,52,56),(0xfc269aafa25514e,52,57),(0x2264a429e2aeac4,53,55),(0x8d97dad2764c4fc,54,54),(0x7beb754b3a2ad98,54,57)]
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
theorem conclusion : AffineWireTree.Solves t178 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N178

namespace W113Vega13.C08.N181
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t181.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1497453688119d7cc,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x6677e681459992f2,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,0x7931b658a24e5e60,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0x65638efb13cb4bf0,0x210001011011,[.raw 2 0x3dfdd75 23 0x13b020a3a4139233723362334052f012a0c120a0d6413]⟩,⟨2,0xc1cfcbd72569cb75,0x110201010011,[.raw 2 0x35fddf5 22 0x19635062b012902ac240a213c1e781d03db0f013902]⟩,⟨2,0x329a8f20267dc6f91,0x2110001010011,[.raw 2 0x35fddf5 6 0x13502013902]⟩,⟨2,0x15f440c88c2aaa176,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013302]⟩,⟨2,0xf895eceddcc7fc0e,0x101201011001,[.raw 2 0x377dd7d 10 0x131020138012f012e06]⟩,⟨2,0x46d1e33cfd5082ec,0x101101012001,[.raw 2 0x375ddfd 6 0x13102013802]⟩,⟨2,0xdfcc692e30d1f5dc,0x101101210001,[.raw 2 0x375ddfd 28 0x46372d31142f012b2823121d141c0a190a150a130a11018c17013802]⟩,⟨2,0x17067168ac76c0476,0x100100111200,[.raw 2 0x37df57f 14 0x13b0137013306012c0209020606]⟩,⟨2,0xd7c3f1843d18ec42,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,0xf37875108d54df42,0x1010010000211,[.raw 2 0x1df7ff5 19 0x12c020136013401330231012702230406020f]⟩,⟨2,0xe8f1dd9b0eadbb66,0x1010010000112,[.raw 2 0x1df7fd7 29 0x12c020a37233105270a230420021e061c021a04190416041304123219]⟩,⟨2,0x6ce266c9125b2908,0x210110000110,[.raw 2 0x3dd7fd7 10 0x12e0201310223020c06]⟩,⟨2,0xcd141cb7bcdd410a,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13302012d020604]⟩,⟨2,0x1649026c946656f68,0x200100111100,[.raw 2 0x3fdf55f 10 0x13b0137013306013a02]⟩,⟨2,0xec3c805cfd74c1d4,0x1010010201110,[.raw 2 0x1df7f57 28 0x1380246372d31142f012b2823121d141c0a190a150a130a11018c17]⟩,⟨2,0xdb750be38181ed6,0x1010210100110,[.raw 2 0x1df77d7 10 0x138012f012e06013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t181.length) := [(0x15a15ea97a8b35d9d6,1,54),(0x25c709c975cc920e8,6,27),(0xb5c0559b7ac478270,6,29),(0xa010aa82ea155a5b8,6,30),(0x2f76cf565bbf54f7e,13,49),(0x22b96b5b03264989c,13,59),(0xa50c682e1c5fe894,14,25),(0x39d88e27e86fbfae8,14,44),(0x20d88d6374c488afe,14,59),(0x305e2edaac95690d0,15,59),(0x31b96585c5b83c60,16,55),(0xcafd10c0736dd2e4,17,17),(0x10dffe2f1db25d154,17,36),(0x632d5478758d541fe,17,53),(0x51d71bc202c6e48c0,17,55),(0x33cbef054dac0a986,18,49),(0xcf620fbf0f164e86,18,53),(0x1c0eabbd629f8e310,19,53),(0x28363eeb00139204,21,25),(0x137b700b760a7a2a8,21,35),(0x1f80b7bf3f1f7e976,21,50),(0x85fd34c441b619b8,22,35),(0x2b993c1a64d8eff30,22,59),(0x6a7ba74afe96e2a0,23,25),(0x8bfed352b83f92b0,24,36),(0x318878a8a73c3de,24,49),(0x53b2ff33e4ec83a7b,24,57),(0x8328ccaf43b07e60,25,25),(0x3e8dfdc53198f164,25,40),(0xd084f3b8fb44a42,25,42),(0x1e9ce86e0bc59764,25,43),(0x13e7babfa1028a80e,25,44),(0x17b900862e451ff2,25,47),(0x36991e0b97a3aee0,25,53),(0x61448b6fd6ec05c6c,29,35),(0x287da22f9c6ef7f1c,29,49),(0x69c29c8d9a64b0036,29,50),(0x791ba13fbc8be3b44,31,44),(0x37b380adadc80ddf6,32,55),(0x3ba16eb9626723dba,32,59),(0x7418ec04c1e888716,33,55),(0xa2de5c9a0a82746c6,33,59),(0x1181c2ae13f2942dfc,35,50),(0x159d5f156431706a90,36,36),(0x76659e496b85c2bbe,36,53),(0x5553d4c3fd9837d84,36,55),(0x5ec8d0dd0949fd133,37,39),(0x264c47ab2744af07,38,49),(0x14bbbd25ebad0554,38,59),(0x8c493a602812f3133,39,39),(0x24e29e08310cf763,39,40),(0x5ec7211a8352acd,40,43),(0x289e36de5034c24b,40,49),(0xcd971f1ead8d63f,40,50),(0x8694b47f5ce5c765,40,59),(0xd74fd9062c5da470,42,59),(0x2fd4135314e68989,43,49),(0x7c92778d464e44c2,43,55),(0x6b296c5c876df48b,43,57),(0x77d8c964059ddfb8,43,59),(0x585423b5b85f0d32,44,45),(0x3e0be904ca1aa6470,44,54),(0x9196c128e09f35eca,44,55),(0x8c461ac86f00d336d,47,55),(0xfc55cfd70170952fc,48,58),(0xd5df0c4c897ec65f,49,49),(0x4987eb2bb2943d07,50,55),(0x90102d423854d3418,50,58),(0x2acdf8041e277d430,51,53),(0xe5d8ac20e18498fc,51,55),(0x1442ccf502f5b5dc7,52,55),(0x91fd32fd27ff36b46,52,57),(0x76b1b9249db692e3c,53,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t181 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N181

namespace W113Vega13.C08.N184
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t184.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1e76b,0x110201010011,[.raw 2 0x35fddf5 22 0x19635062b012902ac240a213c1e781d03db0f013902]⟩,⟨2,0x3382a,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,63197,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,33979,0x1010010001211,[.raw 2 0x1df7f75 14 0x12c020304013c01370133040608]⟩,⟨2,0x28680,0x1010010000112,[.raw 2 0x1df7fd7 29 0x12c020a37233105270a230420021e061c021a04190416041304123219]⟩,⟨2,37112,0x1010010001112,[.raw 2 0x1df7f57 30 0x12c02030446372d31142f012b2823121d141c0a190a150a130a11018c17]⟩,⟨2,0x1ae62,0x1101001210001,[.raw 2 0x177ddfd 12 0x13b01350131022308012702]⟩,⟨2,59999,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,12924,0x1000110121100,[.raw 2 0x1fd775f 33 0x53d193814371435012b32240220021f02191e1802111e0628034b1b013c020604]⟩,⟨2,25033,0x1002110101100,[.raw 2 0x1fd775f 8 0x13902013c020604]⟩,⟨2,31402,0x1001210101100,[.raw 2 0x1f7775f 22 0x13902019635062b012902ac240a213c1e781d03db0f]⟩,⟨2,36241,0x1001010101102,[.raw 2 0x1f7775f 28 0x1390131012c022308019635062b012902ac240a213c1e781d03db0f]⟩,⟨2,26295,0x110101020100,[.raw 2 0x35ddfdf 23 0x1340206041e3c1939012b021a161902170c106e033c11]⟩,⟨2,49865,0x110101021100,[.raw 2 0x35ddf5f 26 0x134020602030601963c019639062b01290a1a78193c1002c50f]⟩,⟨2,12506,0x1001201111001,[.raw 2 0x1f7d57d 8 0x12f020304012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t184.length) := [(21923,0,0),(43402,0,1),(43598,0,2),(43745,0,3),(44184,0,4),(43671,0,5),(43143,0,6),(43672,0,7),(43677,0,8),(43020,0,9),(43022,0,10),(43685,0,11),(44079,0,12),(21663,1,1),(43861,1,2),(43682,1,3),(43056,1,4),(43563,1,5),(44751,1,6),(44472,1,7),(43692,1,8),(45048,1,9),(45525,1,10),(42944,1,11),(42327,1,12),(0x6e948,1,25),(99034,1,35),(3013,1,38),(0x200d8e,1,52),(0xa80e6,1,61),(21807,2,2),(43633,2,3),(43242,2,4),(43770,2,5),(44111,2,6),(43761,2,7),(43719,2,8),(44187,2,9),(44314,2,10),(43626,2,11),(43252,2,12),(21814,3,3),(43725,3,4),(43641,3,5),(43714,3,6),(43682,3,7),(43656,3,8),(43654,3,9),(43691,3,10),(43689,3,11),(43675,3,12),(0x1fdb00,3,44),(0x26bf82,3,45),(0x66e7d,3,46),(0x4132d,3,60),(22167,4,4),(43801,4,5),(42935,4,6),(43830,4,7),(43689,4,8),(42748,4,9),(43042,4,10),(43507,4,11),(44033,4,12),(21773,5,5),(43707,5,6),(43795,5,7),(43629,5,8),(43693,5,9),(43718,5,10),(43593,5,11),(43674,5,12),(0x2372f4,6,6),(42947,6,7),(43773,6,8),(44387,6,9),(43849,6,10),(44292,6,11),(43602,6,12),(0x466d1,6,35),(0x2597ea,6,39),(0x155cec,6,50),(0x321da,6,55),(0x1b5e94,6,59),(21368,7,7),(43674,7,8),(42728,7,9),(42135,7,10),(44614,7,11),(44927,7,12),(0xa3a97,7,56),(21821,8,8),(43768,8,9),(43731,8,10),(43655,8,11),(43613,8,12),(22311,9,9),(43863,9,10),(44508,9,11),(43607,9,12),(21305,10,10),(45086,10,11),(44552,10,12),(21378,11,11),(42619,11,12),(21526,12,12),(38560,13,56),(0x1ca50,17,54),(15886,18,60),(8301,19,49),(4469,20,25),(84445,20,56),(0x19eb2,22,49),(0x1915b,22,60),(0x45d57,24,56),(65548,25,25),(0x2dc0e,25,29),(0x39fc6,25,36),(0x3f616,25,39),(0x458e5,25,44),(0x2eea6,25,59),(0x62c27,25,60),(0xad26f,25,61),(0x4c6c1,27,56),(90512,28,49),(0x82a04,29,46),(0xb8e71,29,49),(0x1c287,29,55),(37862,31,49),(0x510cf,31,56),(0x58a89,33,56),(0x252d14,35,53),(0x1449a2,35,60),(0x2a19a9,35,61),(0xcbaf2,39,60),(13632,40,49),(13540,43,44),(54193,43,49),(36770,43,55),(11872,43,61),(0xb43aa,44,44),(0x4ceef,44,46),(0x393f2,44,52),(0x9afb2,44,55),(0x9256b,44,60),(0x1751b7,44,61),(0x30ac8,46,47),(0xde136,46,50),(0xb6da1,46,56),(0x44051,47,60),(0xefcaf,48,52),(0xd504c,48,60),(0x1f6d09,48,61),(0x1684fd,49,53),(0x26048f,49,61),(0xbfa70,50,60),(0x2d807,51,52),(0xfe949,51,61),(0x496f8,52,56),(0x4eac0,52,57),(0x45374,53,53),(0x1a030,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(733,![7,-35,-8,0,3,-2,11,36,-1,15,40,-33,-31]),(0x1df3e,![2,1,-4,0,-3,3,-1,-1,1,-1,2,1,-1]),(58,![23,10,-40,0,-26,30,-8,-9,10,-13,16,10,-10]),(228,![21,-31,-16,0,30,1,-31,16,-3,-40,-24,-13,17])]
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
theorem conclusion : AffineWireTree.Solves t184 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N184

namespace W113Vega13.C08.N185
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t185
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t185.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1b7ffe09a1bf084fdc4,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0x264e33d5717d5d80a38,0x110010001211,[.raw 2 0x35f7f75 14 0x12d020304013d013b0135020608]⟩,⟨2,0x5c8f3f6238dc6046c28,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0xa0ea17fa9dcedfd8ec,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,0x330737281955490d2e,0x1002110100100,[.raw 2 0x1fd77df 10 0x13b02013c0206020306]⟩,⟨2,0x21e7b444b28363a730a,0x1002110101100,[.raw 2 0x1fd775f 8 0x13902013c020604]⟩,⟨2,0x19c5d0e70ed4c889d08,0x110201010011,[.raw 2 0x35fddf5 22 0x19635062b012902ac240a213c1e781d03db0f013902]⟩,⟨2,0x28ec9e4043d9267de60,0x100100110200,[.raw 2 0x37df5ff 18 0x13d0137013506013d013a012c020602030a]⟩,⟨2,0x192d577b1d15d3f142c,0x100100111200,[.raw 2 0x37df57f 18 0x13d01370135020308013d013a012c020608]⟩,⟨2,0x1c5c0a64ab16a8e9e48,0x110011001211,[.raw 2 0x35f5f75 14 0x12d0206020306013d013b013506]⟩,⟨2,0x2aab955de668dc0f128,0x1000110121100,[.raw 2 0x1fd775f 37 0x196387d377d35062b012602ac240a1f0a1901a0180a1101c80601fa0303a919013c020604]⟩,⟨2,0x17a5d37407c5eb757c,0x210110001110,[.raw 2 0x3dd7f57 14 0x12e020304013b01350131022308]⟩,⟨2,0x6fef72820baa18dd8c,0x1010010000112,[.raw 2 0x1df7fd7 39 0x12c0202933d02933709e2310b2b062a04a62302981e02d41c781a6e1932166e1302981212c71b]⟩,⟨2,0x169b2213b6830d439d0,0x1010010102110,[.raw 2 0x1df77d7 6 0x13802013102]⟩,⟨2,0x7d9f5b3cf72df43b00,0x1020010101110,[.raw 2 0x1ff7757 33 0x13802643d7d3c193b01fa32019631642c032b0b280c2601be1d1e19141505ee19]⟩,⟨2,0x225c138bcc7cce650a6,0x1012010100110,[.raw 2 0x1df77d7 12 0x13c013b0138020608013102]⟩,⟨2,0x8bbec8bb42acfbd70a,0x1010010100112,[.raw 2 0x1df77d7 11 0x1938012b012a1907013102]⟩,⟨2,0x2393b3c9f64c5819f80,0x1101001210001,[.raw 2 0x177ddfd 12 0x13b01350131022308012702]⟩,⟨2,0x7aca997dd167d07efc,0x200100111100,[.raw 2 0x3fdf55f 12 0x13d01370135020308013a02]⟩,⟨2,0x11e37628b180cccd3ec,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x12f02012e020304]⟩,⟨2,0xd8354424d95ab1e90,0x1001010121011,[.raw 2 0x1f77775 23 0x1e3c1939012b021a161902170c106e033c110134020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t185.length) := [(0x2ceb3c2ae92e1e3ca758,1,53),(0x68911df5fcf233366e8,6,6),(0x15ea0eeaf77a07295f28,6,30),(0x187b17e604227ff143c,6,38),(0x44b10bc86a3d6a18fc3c,6,46),(0xb76825e693671f40e48,13,44),(0x14d9c6d7bff1e17ae48,13,49),(0x6fde9eedd07928906bc,14,56),(0x6ebddc0999297894852,15,56),(0x46611b91ff182eddd20,16,49),(0x21889b71342d3cde9a,17,49),(0x256b755d6d371154204,17,54),(0x5b3c080ef3bda6455c8,17,55),(0x607692b2059eb1b2590,17,56),(0x8c05c95467d4edbd9c8,18,49),(0x1efb38705993fb3abe6,19,49),(0xe125c7752dcf9a465c4,20,56),(0x14f9b55e165d427c1c8,22,56),(0x9569dad3bd47bac63b4,24,61),(0x2b3f81cc30c4931a8ec,25,25),(0x7aed53de36c6bdd5570,25,39),(0x6cae0c08e8ef992084,25,40),(0x36f4fbc9e49d1732818,25,44),(0x5474ce9e64e76d7f04,25,52),(0xbebe30cd5352d1f904,25,59),(0x616ac50e57292b31dc6,25,61),(0x1e98afd71c892c78248,29,29),(0x6b8d77f61b9b835e384,29,60),(0x67779659e2bec93bc1a,30,44),(0x128ef8190cb5f4a6103a,31,44),(0x96281cac4729f3df318,32,49),(0x8f819c8ee32265c1f78,33,55),(0x228eff958353f3dba18,33,56),(0xf626788db044c6eb008,35,50),(0x29012f60e2f05663d24,36,46),(0x1fa88fa4ce8a8ac0e6c8,36,52),(0x75af041c46a43e896d4,36,55),(0x7a3d78b7ec36c693194,36,60),(0x877da29180c4fc31d,37,61),(0x12814f78ddc87c1ca06,38,56),(0x111aebf3b221d0aa843,38,61),(0x106e88d5e677f2b62b2c,39,39),(0x48948c38065af8af82,39,40),(0x10335d6527e254236,40,40),(0x95f50d35eee0abcfc,40,43),(0xc80796a51a27a17d8e,40,49),(0x4c397c39cbabc73771,40,61),(0x9a42892e45342c8662,42,56),(0x6e59f705794400c95,43,43),(0x12c85719e85017b57c,43,55),(0x256fd29858223a84ddc,43,56),(0x2962a69cc1cc8e874b0,44,45),(0x12c59b8db2cf03f2d40c,44,54),(0x1b7dbec10d415f38ff74,44,55),(0x46fc3dcadaef108ae6e,44,58),(0x4311b4f394cb64d6e801,46,61),(0x14d22cb95c83f39b4808,49,53),(0x32a0d21c4065d68938a,50,55),(0x15b751ac5af0ee5ec2ac,50,58),(0x1118a5491124f1bfaee8,50,60),(0x2b4ff82c67c17bb9b24,52,55),(0x1751b3377ce6a95aca57,52,56),(0x2947a1192634aadfa9f0,53,53),(0x205a324d4504862aea8a,53,54),(0x19c0be2a7141176a9262,53,55),(0x2d917e26bbc5d80d1aa7,53,61),(0x8a6e66df331cde22633,54,54),(0x114b301ed8722f20e642,54,61),(0x548b0cc6c6c7fbd40d4,55,55),(0x18e2aa8abc9f84924dfa,55,61),(0x16510ace2428b50c714,59,59)]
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
theorem conclusion : AffineWireTree.Solves t185 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N185

namespace W113Vega13.C08.N187
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t187.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x3ad38,0x1010010000112,[.raw 2 0x1df7fd7 29 0x12c020a37233105270a230420021e061c021a04190416041304123219]⟩,⟨2,0x1cebc,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0x233f4,0x110201010011,[.raw 2 0x35fddf5 22 0x19635062b012902ac240a213c1e781d03db0f013902]⟩,⟨2,26776,0x1101201010001,[.raw 2 0x177ddfd 10 0x13b0135013106012702]⟩,⟨2,36490,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,2364,0x2110001011011,[.raw 2 0x35fdd75 8 0x135020304013b02]⟩,⟨2,73872,0x1101001210001,[.raw 2 0x177ddfd 12 0x13b01350131022308012702]⟩,⟨2,7686,0x100101111200,[.raw 2 0x37dd57f 16 0x13c01340131022302010a012c020904]⟩,⟨2,10246,0x2010010101110,[.raw 2 0x3df7757 10 0x13802013b0135013106]⟩,⟨2,7905,0x110120100100,[.raw 2 0x35df7df 31 0xa383c372d340532142d01281e2719251423041c021606156e19013d020304]⟩,⟨2,0x1a23e,0x110100121100,[.raw 2 0x35df75f 19 0x53405220220011c011a011005030a0f013d02]⟩,⟨2,64499,0x110120101100,[.raw 2 0x35df75f 34 0x4b38019637193419324b2e192d0328192702260a201e1c141602ac0302931b013d02]⟩,⟨2,1071,0x1010010201110,[.raw 2 0x1df7f57 28 0x1380246372d31142f012b2823121d141c0a190a150a130a11018c17]⟩,⟨2,32188,0x1210010100110,[.raw 2 0x1df77d7 40 0xaf83803a93707cf3606873503a93402de2d0b2a0b29082801962502ac2350201e1011ca1b013102]⟩,⟨2,39661,0x1001021111001,[.raw 2 0x1f7d57d 19 0x193d1939012b0128322332063203320f012e02]⟩,⟨2,9400,0x1001010120100,[.raw 2 0x1f777df 16 0x13d0139013402230801350131012706]⟩,⟨2,37014,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13302012d020604]⟩,⟨2,5350,0x1001021010011,[.raw 2 0x1f7ddf5 34 0x13d024b38019637193419324b2e192d0328192702260a201e1c141602ac0302931b]⟩,⟨2,34624,0x1001021011011,[.raw 2 0x1f7dd75 31 0x13d0203040a383c372d340532142d01281e2719251423041c021606156e19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t187.length) := [(15044,0,0),(30475,0,1),(30502,0,2),(30255,0,3),(30060,0,4),(30283,0,5),(30295,0,6),(30146,0,7),(30145,0,8),(30115,0,9),(30278,0,10),(30131,0,11),(30111,0,12),(15107,1,1),(30095,1,2),(30174,1,3),(30535,1,4),(30154,1,5),(30072,1,6),(30027,1,7),(30180,1,8),(29966,1,9),(29945,1,10),(30492,1,11),(30582,1,12),(0x2dd087,1,53),(0x109a5a,1,58),(0x2c2a0,1,61),(15078,2,2),(30171,2,3),(30492,2,4),(30181,2,5),(30163,2,6),(30242,2,7),(30207,2,8),(30209,2,9),(30218,2,10),(30181,2,11),(30147,2,12),(15133,3,3),(30235,3,4),(30260,3,5),(30306,3,6),(30275,3,7),(30290,3,8),(30282,3,9),(30309,3,10),(30302,3,11),(30266,3,12),(0x6a8a8,3,31),(0xa34be,3,39),(0xadb46,3,44),(0xc0e96,3,46),(66510,3,50),(0x331f25,3,52),(76012,3,55),(15060,4,4),(30265,4,5),(30223,4,6),(30040,4,7),(30163,4,8),(30039,4,9),(30138,4,10),(30313,4,11),(30315,4,12),(15211,5,5),(30806,5,6),(30071,5,7),(30034,5,8),(29980,5,9),(30621,5,10),(30326,5,11),(30074,5,12),(15975,6,6),(29615,6,7),(29490,6,8),(29286,6,9),(31479,6,10),(30476,6,11),(29704,6,12),(15546,7,7),(30759,7,8),(31233,7,9),(30262,7,10),(29569,7,11),(29745,7,12),(15355,8,8),(30892,8,9),(29817,8,10),(30006,8,11),(30348,8,12),(15743,9,9),(30079,9,10),(29486,9,11),(29774,9,12),(15770,10,10),(29851,10,11),(29173,10,12),(15549,11,11),(31248,11,12),(15845,12,12),(0x14ce43,12,55),(67858,13,49),(300,15,49),(0x2f3cd,16,49),(0x3402c,20,56),(0x1b5aa,21,49),(0x4df39,24,56),(98564,25,61),(0x917bb,29,46),(83879,29,50),(0x2e206,31,56),(0x212656,35,44),(0x150519,35,46),(0x3215fa,35,53),(0x230f2,36,55),(82332,39,53),(0x5470c,39,58),(481,40,43),(53004,40,49),(1338,40,55),(21352,43,46),(739,43,60),(13477,43,61),(0x2008e,44,44),(0xe95aa,44,45),(15852,44,50),(0xfe79c,44,52),(0x1dd462,44,53),(39021,44,55),(0x113903,44,58),(0x38a79,44,60),(0x43613,45,49),(0x5c825,46,48),(0x138110,46,50),(0x1c0d6,46,51),(0x13ecd1,46,56),(94520,48,52),(0x335c4f,49,53),(63583,50,52),(0xc7052,51,52),(0x2d3df,51,53),(0xdb188,51,56),(0x5ab88,51,58),(0xb8fb5,51,61),(0x79115,52,52),(0x6eca2,52,54),(0x25c20,52,55),(0x7c309,52,57),(0xcbfe1,52,60),(0x315d1,53,59),(0x3db06,54,60),(0x294ed,55,56),(0x2f08f,55,57),(0x3cec5,55,61),(0xcab2d,56,60),(22771,57,60),(0xeb859,60,61),(0x4c979,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(13518,![0,1,0,0,0,0,-1,-2,0,-2,-3,3,4]),(902,![2,-11,1,0,-4,4,13,18,0,18,29,-28,-40]),(60728,![3,1,-4,0,1,3,-2,0,2,-4,-1,-2,-2]),(964,![3,1,-1,0,3,12,40,-23,-21,-30,22,13,-4])]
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
theorem conclusion : AffineWireTree.Solves t187 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N187

namespace W113Vega13.C08.N188
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t188
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t188.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x7f7abb6,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0xc146ae4,0x110201010011,[.raw 2 0x35fddf5 22 0x19635062b012902ac240a213c1e781d03db0f013902]⟩,⟨2,0x21b0a7c,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x8d098c3,0x1010010000112,[.raw 2 0x1df7fd7 31 0x12c02783d3237028e31012b281e461c281a3a190a1514131e120a1103bd19]⟩,⟨2,0xa54a32f,0x110100201100,[.raw 2 0x35dff5f 23 0x13d0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x255ed7f,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,0x2ea79dc,0x1101001210001,[.raw 2 0x177ddfd 12 0x13b01350131022308012702]⟩,⟨2,0x2340d1,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13302012d020604]⟩,⟨2,0xbdec48,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013d02]⟩,⟨2,0x3779df3,0x1201011010011,[.raw 2 0x1f75df5 25 0x53c0a36053505340f31052e052c0619040d14031415013d02]⟩,⟨2,0x71987da,0x100101111200,[.raw 2 0x37dd57f 16 0x13c01340131022302010a012c020904]⟩,⟨2,0x13569ca,0x1010210100110,[.raw 2 0x1df77d7 21 0xa3b28381934012a3c24041d0a1908143c11013102]⟩,⟨2,0x189da,0x1010010201110,[.raw 2 0x1df7f57 23 0x13802193d19371931012b012a0a1d0a1c14190a114b13]⟩,⟨2,0x64bf14,0x1210010100110,[.raw 2 0x1df77d7 40 0x3c23d13923806eb370ca7360c8e3503a93405a32d012b122a24291b260390230a201fa01b013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t188.length) := [(0x38bad,0,0),(0x719da,0,1),(0x7198f,0,2),(0x7196d,0,3),(0x714f3,0,4),(0x71a92,0,5),(0x71bd2,0,6),(0x7199d,0,7),(0x718e4,0,8),(0x71837,0,9),(0x71b0f,0,10),(0x7188d,0,11),(0x715d4,0,12),(0x38a7a,1,1),(0x71b36,1,2),(0x71874,1,3),(0x71aa3,1,4),(0x71912,1,5),(0x71a32,1,6),(0x71289,1,7),(0x71589,1,8),(0x7128b,1,9),(0x71b8e,1,10),(0x71b68,1,11),(0x71974,1,12),(0x1fbff569,1,25),(0xfe6b1ab4,1,53),(0x619361d7,1,58),(0x38b1e,2,2),(0x71864,2,3),(0x71a51,2,4),(0x718c8,2,5),(0x71545,2,6),(0x719ea,2,7),(0x718d5,2,8),(0x717ef,2,9),(0x712c0,2,10),(0x71ada,2,11),(0x71bf2,2,12),(0x38c34,3,3),(0x7197d,3,4),(0x7185e,3,5),(0x71881,3,6),(0x71868,3,7),(0x71875,3,8),(0x71885,3,9),(0x71858,3,10),(0x71870,3,11),(0x71860,3,12),(0x46f292,3,16),(0x42baf200,3,48),(0x71f2234c,3,55),(0x38b00,4,4),(0x71816,4,5),(0x71993,4,6),(0x71a65,4,7),(0x71963,4,8),(0x71bc2,4,9),(0x717ba,4,10),(0x719d6,4,11),(0x71a48,4,12),(0x38cb1,5,5),(0x71af8,5,6),(0x71878,5,7),(0x71814,5,8),(0x71752,5,9),(0x71a25,5,10),(0x717d7,5,11),(0x714bc,5,12),(0x57dcc009,6,6),(0x71905,6,7),(0x71884,6,8),(0x71489,6,9),(0x71563,6,10),(0x71993,6,11),(0x7188c,6,12),(0x61e6f904,6,46),(0x1dcec858,6,60),(0x38a09,7,7),(0x717d7,7,8),(0x715e5,7,9),(0x71f10,7,10),(0x71726,7,11),(0x71820,7,12),(0x38c9e,8,8),(0x719a3,8,9),(0x71c41,8,10),(0x715ef,8,11),(0x71780,8,12),(0x38c66,9,9),(0x71bf2,9,10),(0x716c2,9,11),(0x71c92,9,12),(0x18a4e22a,9,46),(0x38b11,10,10),(0x71448,10,11),(0x71615,10,12),(0x425e40c2,10,49),(0x38e63,11,11),(0x71afb,11,12),(0x38e96,12,12),(0x505c0f7,13,44),(0x20f624e2,13,49),(0x5b943a7,13,60),(0x54606a8,14,49),(0x12ad47a5,15,49),(0xdcf286d,16,44),(0xf84c17d,16,49),(0xb4fe7a7,17,52),(0x7ae2ce9,20,56),(0x4f678b0,22,56),(0x230c2c5e,24,56),(0x6442417,24,60),(0x38733d7,25,25),(0x9af1538,25,29),(0xa9a14a1,25,44),(0x27758d12,25,60),(0x79b311f,26,56),(0xd1f4b0a,27,56),(0xb7fdf19,28,49),(0x467c43f,29,29),(0x4692adb,29,31),(0x1a33f20e,29,45),(0x4e1fd02,29,55),(0x287fca1c,29,61),(0x16fc6f2,30,49),(0xc92bda6,31,49),(0x1c322f85,31,56),(0x5b90a50,32,56),(0xd165eaf,33,49),(0x766e84a,34,44),(0x586e2b56,35,44),(0x2db79de2,35,46),(0x5a762311,35,53),(0x14fd8947,35,61),(0x28690c63,39,46),(0x5b7ddf,40,44),(0x16df953,40,61),(0x14201b9,42,49),(0x1b98ff,43,43),(0x630a4d,43,53),(0x40a7042d,44,45),(0x38fdca96,44,46),(0x37513bf1,44,53),(0x9a7e50c,44,55),(0x578f63e2,44,58),(0x20e911a5,45,61),(0x30d140a7,46,50),(0x30209e40,46,51),(0x90e1275,48,53),(0x423f2057,49,53),(0x19646ddf,51,58),(0xbfa6a95,51,60),(0x147ce650,52,52),(0x8f0f3f5,52,53),(0x28031075,52,54),(0x5d115559,52,60),(0x1eb706c2,53,60),(0x4415268f,53,61),(0x63812339,56,61),(0x7eba7a7,58,61),(0xc2a2da2,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xce9dd9,![2,-2,-3,0,-1,2,0,2,2,0,3,-4,-4]),(0x4a6ff,![16,-15,-25,0,-11,16,-2,16,20,4,35,-40,-39]),(0x949e0,![21,22,-1,0,-10,21,24,-5,-15,-40,-10,17,-29]),(0x3eb88,![17,-17,-34,0,16,17,-40,-9,8,-34,-11,2,24]),(0x3c7b2,![4,38,-23,0,-9,4,-12,39,13,21,-40,-3,-3])]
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
theorem conclusion : AffineWireTree.Solves t188 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N188

namespace W113Vega13.C08.N189
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t189
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t189.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x54f26ba9484bf40268c4fbe,0x1001210101100,[.raw 2 0x1f7775f 22 0x13902019635062b012902ac240a213c1e781d03db0f]⟩,⟨2,0x108d70da1190a4c6299f2c06,0x2001110101100,[.raw 2 0x3f5775f 6 0x13902013502]⟩,⟨2,0x1f211ab7e3c3c9279b7b2b9a,0x110120000110,[.raw 2 0x35dffd7 30 0x12e02193a1939643801c831642c0228032601962332190a17320601af17]⟩,⟨2,0x197c46c54bed5397eb0fa9d6,0x110210001110,[.raw 2 0x35f7f57 10 0x1380131012e06012f02]⟩,⟨2,0x424ca8178129dce683c67e3e,0x110010000112,[.raw 2 0x35f7fd7 10 0x12d0201380131012f06]⟩,⟨2,0x4c0d7f46f88f0fc47c906bc,0x110010001112,[.raw 2 0x35f7f57 10 0x1380131012d06012f02]⟩,⟨2,0x1221be6a2a94e296d9ba65c6,0x210110000110,[.raw 2 0x3dd7fd7 10 0x12e0201310223020c06]⟩,⟨2,0x15abd5b18ee96d002756476c,0x1010210100100,[.raw 2 0x1df77df 12 0x13a012c0125060131020104]⟩,⟨2,0x2074dd67f504c3f51bf26f54,0x100100110200,[.raw 2 0x37df5ff 36 0x413a4137193614352d34012b28230220081d0a13081101871701380131012c020902060a]⟩,⟨2,0x34bf784179e752247ac215dc,0x1020010101110,[.raw 2 0x1ff7757 28 0x13802193a193432323231322c032802263223321d0a19640901af17]⟩,⟨2,0x1a2e1bd14834042d57aabeb6,0x1010020101110,[.raw 2 0x1dff757 29 0x13802193a1937193201af31642e192d322c022803263c193209019617]⟩,⟨2,0x1067fa2d71982610d78dca7c,0x200110101100,[.raw 2 0x3fd775f 12 0x13801370131060135020904]⟩,⟨2,0x1659bfa568ddca037e99d894,0x1110001020011,[.raw 2 0x15fdff5 34 0x1350201963a193932387d31322e4b2d192c01283227042632190a1801fa0901af1b]⟩,⟨2,0x1f27fabe13495ebd4baee85e,0x1010010000112,[.raw 2 0x1df7fd7 31 0x12c02373a3737028e31022a6e232a1e541c281a1619021616132a1203e019]⟩,⟨2,0x16ce05f5aabc26eb9e4748,0x101101110002,[.raw 2 0x375d5ff 34 0x193a50373731052f022b032a3c23201d1e1c1e190a12141101d21901380131012c06]⟩,⟨2,0x17cf1491d60f8194b266e6ea,0x1000100111200,[.raw 2 0x1fdf57f 12 0x13a020c04012d0209020606]⟩,⟨2,0x143867d4fc5e45fc7525c268,0x101101010201,[.raw 2 0x375ddfd 27 0x1e3a0a370a321431012b081d061b041904180a11100e3717013802]⟩,⟨2,0x1bd84c08d05683dfee8e4722,0x101121010001,[.raw 2 0x375ddfd 29 0x193a1937193201af31642e192d322c022803263c193209019617013802]⟩,⟨2,0x4abe6ceaabe8ef6d857e1f8,0x100101111002,[.raw 2 0x37dd57f 12 0x1310224022306012c020904]⟩,⟨2,0x249a597d7649a9ec38d0a7d6,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13302012d020604]⟩,⟨2,0xfe2297271676da2b2658ed8,0x1001101110002,[.raw 2 0x1f5d5ff 10 0x12f0201380131012d06]⟩,⟨2,0x4419e3a6ec56137b881f1f02,0x100121100,[.raw 2 0x3fdf75f 22 0x13a02022901260a210a1f0a1a0a160a11420d01a511]⟩,⟨2,0x240ea6a2aad28d57ad60f82,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x12f0201380131012e06]⟩,⟨2,0x11751a154fa25b86481719f8,0x1001021111001,[.raw 2 0x1f7d57d 30 0x193a1939643801c831642c0228032601962332190a17320601af17012e02]⟩,⟨2,0xa258a68cdaa3c7689c9d6a6,0x110110000210,[.raw 2 0x35d7ff7 14 0x12e0201330131012c022302060a]⟩,⟨2,0x1293e104f5cb620b61ad7232,0x200111100,[.raw 2 0x3fff55f 12 0x13a020131012c0125020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t189.length) := [(0x485fd4051acc30d2cb0eccde,3,40),(0x138281c2f472bbe48ebfd5ae,3,43),(0x3726aa8c6ca6c9e19143690,6,30),(0x2dac3ccaf091641d180e0e,6,40),(0x4d906066640737f529e2af0c,13,29),(0x12fea72e108f51d6190806d4,14,14),(0xa9cdae7fa89ec4026c1ab4c,14,22),(0xac510fe9ba55c76bc2458eca,15,58),(0x7c86750918dac06a02e84da,16,44),(0x15cc8c1a5f81ed18d1333088,16,46),(0xdc40ce426e35ba8da03e9b70,16,53),(0x3ee8fb64fd8f632b70728972,16,54),(0x14b74ec9ebc6b9146c3e9b00,17,49),(0x6ba5a7f60c01544491441664,17,54),(0x64956b4cd9f5d221b3fc370c,18,53),(0x32cce517e79eca8d34032262,18,54),(0x5a9dac8db48cf5c9b478d36c,19,49),(0xe5c7fac3d23f8976921aaaa2,19,58),(0xd431dab10a704e8c10f008,20,25),(0x88fafb9ea43beb8694ae1af0,20,35),(0x8064ac993770edf1034b4730,20,55),(0x179edd69ef3b9a67ab825e8,21,25),(0x7c198d7fdba12c2feeaba26,23,56),(0x21f10f909690df71e1b0801c,24,55),(0x3cfeeff2691183f052c22edc,25,25),(0xfede9f15af4f8f55694060c,25,29),(0x39523b8ede89c72335de728,25,38),(0xb641880eb215f6d38f914b4,25,40),(0x153ea4dc2f143aa545c005c0,26,44),(0xb0097051b9f90f4900fb9cee,26,56),(0x4c531ecccb0879bca02032b4,29,29),(0x19a39dfd8c1ddabd525ead20,29,30),(0x1616d2e4c98573b0eba72fe,29,38),(0x3e33b8398c7397effe2d282,29,40),(0x3150587d468aad88de9c1e1c,30,30),(0xd444c0348676de32cc405b8,30,31),(0xe99403b358e62eee1c7d95da,30,44),(0x5fdf543423915ee6f6f50b0a,30,50),(0x7473c4dc856c300f5169f922,30,58),(0x1dff26fec41f33decdc9f9f4,31,50),(0x135ef419bd3d20d808ae0d03c,32,49),(0x2d68951f3bb1fcc90fa3d088,33,49),(0x288fe813803cb1a9398434f6,33,55),(0x35793a2997f24cdad10d59e,35,38),(0xc0b64a770bca3efe1acb14a,35,42),(0x16ca765c33677283fb3354d8,38,39),(0x907458b51e64e1d2e20d05,38,40),(0xe65aa75e644136af61f9a27,38,58),(0x52b83c92bc07773c3e4e42,40,40),(0x287c0c83f1ab99d61f2a362,40,44),(0x1465c4db1f26cc1d862b8ed,40,56),(0x7893246520e9d27c1e6b96f,41,49),(0x11c10555c44980744125546a,41,58),(0x425c1b6f47bdd8c88585caa,42,49),(0x8fba51450612afdc8c64f7a,42,55),(0x45425919735b8c0870fe646,43,44),(0x829e1d5cbfe63626dfe4f1b,43,49),(0x3a807342439e8f25566cd15,43,50),(0x2404a7349995663a919061d,43,53),(0x3d6eda3292233eca1c44b40,43,55),(0xb59da75436efbb7e2de15aa,43,58),(0x6e18938032ee138bd9a36b08,44,45),(0x5676f10bb0dbeee10cdf6dc,44,55),(0x51c571e27b0c0e4744982e7,52,55),(0x87dfd9d4cc6e46d018ae7e7a,53,53),(0x14215548dfe79c63cc2f4185c,53,54)]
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
theorem conclusion : AffineWireTree.Solves t189 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N189

namespace W113Vega13.C08.N192
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t192.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x14b452bec65318b645d4,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x1a6997115f6f61367796,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0x195e1b5908e3d6ab616c,0x110001021011,[.raw 2 0x35fdf75 24 0x13a0201e1340b2a022902261421141a5a1901c81803f411]⟩,⟨2,0x33827c4da68083c50088,0x1010010000112,[.raw 2 0x1df7fd7 29 0x12c020a37233105270a230420021e061c021a04190416041304123219]⟩,⟨2,0x8843ace750181d7a036,0x1010010000211,[.raw 2 0x1df7ff5 19 0x12c020136013401330231012702230406020f]⟩,⟨2,0x28cd5d8cc5b0b29c3b24,0x100100111200,[.raw 2 0x37df57f 16 0x13a013701330601390133012c020608]⟩,⟨2,0x38543c0b0f3d41c9c2da,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013302]⟩,⟨2,0x14fc7eb7898a0e726dc0,0x112011000011,[.raw 2 0x35f5ff5 6 0x13902013302]⟩,⟨2,0x7cb4988977df2bf13f8,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,0xc459ba169877d7d6eb2,0x210110001110,[.raw 2 0x3dd7f57 12 0x12e02030401380223020c06]⟩,⟨2,0x25b6434fe91557118450,0x101101010002,[.raw 2 0x375ddff 29 0x13802053a1e2c0a2714230220021e021a02170416061202100a032319]⟩,⟨2,0xceb92c41958c5ba1d56,0x101201010001,[.raw 2 0x377ddfd 19 0x13802052c0a2402200219041402100a030f0f]⟩,⟨2,0x831dbfd92dea0a930f6,0x1101201010001,[.raw 2 0x177ddfd 8 0x138020c04012702]⟩,⟨2,0x1b55f4afb69961f7f244,0x1101001210001,[.raw 2 0x177ddfd 10 0x1380223020c06012702]⟩,⟨2,0x2182564e006a912fa924,0x200100111100,[.raw 2 0x3fdf55f 12 0x13a01370133060139020c04]⟩,⟨2,0x1c95aadce9519f5d0e8,0x110100021100,[.raw 2 0x35dff5f 25 0x13402030401290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x1167082c4a2a4bea5d50,0x10210101110,[.raw 2 0x3df7757 8 0x127020138020c04]⟩,⟨2,0x19bc9170cc6f7c4e152a,0x1010210101110,[.raw 2 0x1df7757 19 0x52c0a2402200219041402100a030f0f013802]⟩,⟨2,0x43c82e808c61ebdc502,0x1201001110001,[.raw 2 0x1f7d5fd 12 0x1380223020c06012e020304]⟩,⟨2,0x43ef9df1d84245f03c46,0x210001011011,[.raw 2 0x3dfdd75 17 0x13a020137013601330131012c0125020d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t192.length) := [(0x1a38de9393855cf058cc,3,13),(0x3a90bac4d4af184eba7e,3,38),(0x1db255eb19fa9a8b802a,3,40),(0x237ba2b70dfdf96235a6,3,41),(0xf72d0abd064b3c6bc324,6,21),(0x13bd6ffb20f5166f275b0,6,29),(0x3e1eb501c3cdc281797a,13,44),(0x315a37f0e550212c2e72,14,44),(0x3561ad5fd5218e4c5a9e,16,44),(0x3955bee0e3359b3d841a,16,55),(0x114b14066b59af9c0154,17,17),(0x3e088f13f1e079b88c58,17,53),(0x5241e554d28b0ac39b7e,17,54),(0x39c90b8d76a67f812418,17,55),(0x78fff77d33796b32261a,18,53),(0x171dae0e5217dc061710,18,56),(0xda0befa8195fdbe2fe,20,46),(0x2ab8ceb1618692dcfd56,20,56),(0x530d89719043b7bea00,21,25),(0x4268c90836c222f4b900,21,57),(0x1324ca4a8ea13c458914,22,25),(0x67dd1b559f3bacdf653c,22,57),(0x60309450acfb565a19e,23,52),(0x42d333f3a19d20fe7ee,23,55),(0x7d4a4bdfa7750241458,24,24),(0x3b47f2914a3e32bf0876,24,44),(0x13fec10bb7c9fb961372,24,52),(0x8ddcdf1e7c1b6deca78,25,27),(0xa8bd10b2b5d7698aa3c,25,30),(0x10091645e53758da278,25,38),(0x7ac67d28fbcd637dfc6,25,41),(0x286b503bcca0c8ac27a,25,43),(0x32bc26c0e1d2e428d628,25,55),(0x2890d607263a4f749c8,25,57),(0x8369674f19d4384073aa,26,44),(0x602a06ca480e03a0979a,29,49),(0xef2d284ff3c4073434c,29,50),(0x1185eb49e7f7033f12fa,29,56),(0x367ae898aae0416e5768,29,57),(0x57bfca3f00ff7f82a280,31,35),(0xb239fdfcfe1045df5a12,31,44),(0x2c2862c5ae84ae87056a,31,52),(0x26c99b1377b243bf3d2e,32,55),(0x82158236a7b303d96eb8,33,55),(0xa0b36e8116118dab182,35,43),(0x68a7e6d16a17b40534e,36,41),(0x56373b261df73ac1be82,36,52),(0x2ae79d0b847a1ac5e823,37,50),(0xe42765a8e15a8d5dc03,38,39),(0xc5c9f81fa7097e3c891d,39,39),(0xec2919a4ce91a24220a8,39,46),(0xafb65c6ebfa1c9ca5c4f,39,57),(0xed95b1284aee827774,40,43),(0x9533b7eff09dbe2ffef,40,49),(0x66d969b432b3cccc388,40,58),(0x464a8ac92591921ca15,42,50),(0x18e73fc1b8b9fca3dca,42,56),(0x8bdb07db847049e0b68,43,55),(0x33f1850bee16fee5a42,43,58),(0x109444b516be3cfc2dc60,44,54),(0xcf9d969099b4ee76a355,45,58),(0x14c70fc21fb67765b056c,47,55),(0x28d07c0756abf7f42a709,48,53),(0x3365ca85f60e6fe1b128,48,57),(0x81e4e50c0fce290c57fb,49,52),(0x46a98f8a7fc9df1b7041,49,53),(0x2a10cf72192ddccef57d,50,50),(0x1f86a1ab8c1da3ac5f76b,50,57),(0x1689d257802780e1daec,51,55),(0x3423d77e47fef1b61f99,53,55),(0xb6a888d3330700003c78,54,58),(0x8ebbe1d2902da5672471,58,58)]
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
theorem conclusion : AffineWireTree.Solves t192 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N192

namespace W113Vega13.C08.N193
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t193.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x37f2b,0x110201010011,[.raw 2 0x35fddf5 24 0x19635062b012902ac240a213c1e781d03db0f013a020304]⟩,⟨2,92315,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0x2baba,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013302]⟩,⟨2,44001,0x1010010000211,[.raw 2 0x1df7ff5 19 0x12c020136013401330231012702230406020f]⟩,⟨2,0x1cc55,0x1010010000112,[.raw 2 0x1df7fd7 29 0x12c020a37233105270a230420021e061c021a04190416041304123219]⟩,⟨2,48093,0x210110000110,[.raw 2 0x3dd7fd7 10 0x12e0201310223020c06]⟩,⟨2,19142,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,15688,0x1200100111100,[.raw 2 0x1fdf55f 12 0x13701350133020308013902]⟩,⟨2,0x20eb2,0x1101001210001,[.raw 2 0x177ddfd 10 0x1380223020c06012702]⟩,⟨2,22596,0x110100020100,[.raw 2 0x35dffdf 29 0x1340201261421141e141a5c190a170a160a141412140d02e80301ff17]⟩,⟨2,64735,0x1010210101110,[.raw 2 0x1df7757 19 0x52c0a2402200219041402100a030f0f013802]⟩,⟨2,13530,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13302013902]⟩,⟨2,8304,0x1201001110001,[.raw 2 0x1f7d5fd 12 0x1380223020c06012e020304]⟩,⟨2,4949,0x1001011120011,[.raw 2 0x1f757f5 25 0x1290521051e0a1a2019051705150511050d69130134020304]⟩,⟨2,5435,0x1001011100211,[.raw 2 0x1f757f5 18 0x13a0131012c0223020602010c0134020304]⟩,⟨2,496,0x1001011101211,[.raw 2 0x1f75775 18 0x13a0131012c02230206020302010e013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t193.length) := [(2520,0,0),(6986,0,1),(6496,0,2),(5916,0,3),(5318,0,4),(6194,0,5),(5900,0,6),(6058,0,7),(6003,0,8),(6006,0,9),(5983,0,10),(5778,0,11),(6251,0,12),(2719,1,1),(5541,1,2),(5814,1,3),(6682,1,4),(5724,1,5),(6012,1,6),(5754,1,7),(5738,1,8),(5910,1,9),(5726,1,10),(5913,1,11),(5725,1,12),(60172,1,52),(0x2ab301,1,53),(2848,2,2),(5944,2,3),(6692,2,4),(5828,2,5),(5808,2,6),(5761,2,7),(5964,2,8),(5791,2,9),(5849,2,10),(5907,2,11),(5784,2,12),(3009,3,3),(6023,3,4),(5997,3,5),(5958,3,6),(6012,3,7),(6034,3,8),(5957,3,9),(5999,3,10),(5998,3,11),(5987,3,12),(0x2c843,3,13),(0xc04cd,3,21),(75210,3,22),(0x589b9,3,28),(0x4cdb8,3,29),(0x3d814,3,39),(31593,3,40),(0x1972b,3,43),(0x3586c1,3,46),(0x2c6734,3,57),(2612,4,4),(5943,4,5),(5966,4,6),(6006,4,7),(5912,4,8),(6006,4,9),(5955,4,10),(5954,4,11),(5987,4,12),(2966,5,5),(6072,5,6),(6006,5,7),(5945,5,8),(6064,5,9),(5989,5,10),(6060,5,11),(5940,5,12),(2982,6,6),(6020,6,7),(6057,6,8),(5988,6,9),(6043,6,10),(5972,6,11),(6071,6,12),(0x3bb38,6,39),(1617,6,40),(0xac168,6,52),(0x86c5c,6,55),(2985,7,7),(6042,7,8),(6032,7,9),(6036,7,10),(6053,7,11),(6001,7,12),(2995,8,8),(6012,8,9),(5991,8,10),(6077,8,11),(5950,8,12),(3008,9,9),(6018,9,10),(5941,9,11),(6051,9,12),(3024,10,10),(6062,10,11),(5999,10,12),(3022,11,11),(6048,11,12),(2966,12,12),(0x34014,12,35),(0x29fe8,13,35),(0x72f5c,13,44),(0x2c6b0,16,35),(67594,18,35),(0x20617,19,53),(35165,20,25),(68410,25,25),(27253,25,35),(4799,25,38),(1637,25,40),(0x4ba63,25,44),(0xb2136,25,57),(46358,25,58),(0x68028,29,55),(0xd1686,29,57),(0x32cc6,30,44),(74341,31,35),(0xb16b1,35,36),(0xe72f0,35,44),(0xd3660,35,49),(0x59b08b,35,53),(0xc5e5d,35,54),(0xedb81,35,55),(0x1abbbb,35,57),(46816,36,43),(0x8bc51,36,53),(0x5fa9c,39,44),(0x6fa22,39,52),(0x14c5a5,39,57),(704,40,43),(969,40,44),(4182,40,49),(1546,43,43),(4650,43,44),(1540,43,50),(29074,43,55),(35892,43,57),(0xaba06,44,44),(0x118dd2,44,46),(0x1c7463,44,53),(0x4b41a,44,57),(0x33e7d,48,52),(0x1dd566,48,53),(0x3f17af,49,53),(0x947ff,49,57),(0x50441,50,55),(0x249b3d,50,57),(0xe22b3,51,52),(0x43c71,51,53),(0xd8f77,51,57),(0xed0d3,52,58),(0x39b4f,53,55),(0x8db85,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(9798,![3,-1,-4,0,-1,2,-2,0,2,-2,2,-1,-1]),(322,![30,-14,-40,0,-13,20,-21,-2,20,-16,15,-8,-7]),(15409,![2,3,1,0,-2,1,0,-3,1,-4,-4,4,1]),(82140,![0,2,1,0,-1,1,2,-1,1,-1,2,-1,-4]),(782,![40,-28,6,0,-11,-20,21,-1,-20,10,-9,13,-16])]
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
theorem conclusion : AffineWireTree.Solves t193 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N193

namespace W113Vega13.C08.N195
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t195
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t195.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x303abf4209cc18c047dab8,0x1101201010001,[.raw 2 0x177ddfd 8 0x138020c04012702]⟩,⟨2,0xb7faa60bac2c8201d04bdc,0x101201010001,[.raw 2 0x377ddfd 21 0x1380205390535052c0527021e0217041402101411]⟩,⟨2,0xc68db86624d2859b7a0784,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x2682e7a42b514f046a0612,0x101101010002,[.raw 2 0x375ddff 30 0x13802193a32394b2c012b012832230a1f141e0a1928160a120a10019619]⟩,⟨2,0x360da9103c4f1efa975bfc,0x101101011002,[.raw 2 0x375dd7f 34 0x1310201c839643504d82c132b142a042802ac2706a0232819281646156e10099719]⟩,⟨2,0x9b78ca3b139e2d8ed62964,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0x6e47ce2424950e35eacc52,0x1010010000112,[.raw 2 0x1df7fd7 29 0x12c020a37233105270a230420021e061c021a04190416041304123219]⟩,⟨2,0xca3f4ccf1e1ddd43606d3c,0x100100111200,[.raw 2 0x37df57f 14 0x13a0137013306012c0209020606]⟩,⟨2,0x2fbe536580e1c70ddedc8e,0x110001021011,[.raw 2 0x35fdf75 24 0x13a0201e1340b2a022902261421141a5a1901c81803f411]⟩,⟨2,0x237f777224f9ff6b2f932c,0x100101111200,[.raw 2 0x37dd57f 14 0x13a01370133020608012c020904]⟩,⟨2,0x3eca00842f509c48027b2c,0x1101001210001,[.raw 2 0x177ddfd 10 0x1380223020c06012702]⟩,⟨2,0xa5e86017180a892590627c,0x210001011011,[.raw 2 0x3dfdd75 17 0x13a020137013601330131012c0125020d]⟩,⟨2,0x15a6dea9bcb997493768ce,0x210110000110,[.raw 2 0x3dd7fd7 10 0x12e0201310223020c06]⟩,⟨2,0x2ef7750615cb0deb299c46,0x210110001110,[.raw 2 0x3dd7f57 12 0x12e02030401380223020c06]⟩,⟨2,0x86351d8be4acefbfcf0134,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,0xaedf8e921b11f79a33d38,0x111011020011,[.raw 2 0x3575ff5 31 0x643a19381931322e4b2d192c0128192704260a1d321901c809019619013902]⟩,⟨2,0xe8377189f0272dc9a77842,0x1000100121100,[.raw 2 0x1fdf75f 31 0x13902643a19381931322e4b2d192c0128192704260a1d321901c809019619]⟩,⟨2,0x1554126463de3e7e7aa8da,0x1010010101112,[.raw 2 0x1df7757 30 0x193a32394b2c012b012832230a1f141e0a1928160a120a10019619013802]⟩,⟨2,0x68b1d32c6d05ff85b73cc2,0x1210010101110,[.raw 2 0x1df7757 21 0x13a01390136012e012c0125022304030211013802]⟩,⟨2,0x22dbc9d2876dc42438496,0x110100021100,[.raw 2 0x35dff5f 25 0x13402030401290521051e0a1a2019051705150511050d6913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t195.length) := [(0x10b0d0e86a21e9c8f1bb742,3,38),(0x487397c9ca5fb4603a8ce6,3,40),(0x1a1c41ee06d2b0026e7aac,3,43),(0x675530d0802cd3185fa5c2,6,38),(0x23c343e003cff3d038ce6,6,41),(0x28a4b5f458003c13eea95c,6,42),(0xb625f54ea745a29440be8,14,35),(0xc48717c15806c41769e0ec,14,44),(0xf619f77ecd483f11b88de0,14,50),(0xc45aad8df86103733cbb64,15,57),(0x2794f428878c3ccd09550a,15,58),(0x53793d6c511b08dbe49f28,16,25),(0x22fd94c3c63a6db8bfdf44e,16,44),(0x87ae59cce08a08640320a8,16,57),(0x45b649c9e0d5e673b41b84e,16,58),(0x1dd34ff428d2c1244ce814,17,17),(0x290542fc9493d1aa115a1ae,17,53),(0x26f7a57356d30554ee4b90c,17,54),(0x1b8145dcbe94833b589b220,17,57),(0x91e4493d88a931aa49766c,17,58),(0x1e374bb5b814e4858c1120,18,29),(0x1468f1cc6c82bd6bf264b54,18,35),(0x916ac6d2fd00c37d91e176,18,56),(0x260e9345cf34a9aea9781a,18,58),(0x76d69675aca6332d7b75b6,19,56),(0x7d8a730c23a16a112e7db4,19,58),(0x1477e133c6186623561810,20,23),(0x6e1b3357ea65c6df09292c,20,30),(0xfec698b1557f0068d79388,20,55),(0xe3ae1ace70ccecf4f776e2,23,52),(0x34ae341bbb03bebc005d40,24,24),(0x5ee02eff9207fbf9b58b62,24,55),(0xa2ee3e4554961d0d459b68,25,25),(0xd79b7e92886e0f561c3cf8,25,30),(0x48e1935efd720cf39ffc4,25,38),(0x1668bd78b699401092491dc,25,39),(0x113bef9ef7f7edbdab79f0,25,40),(0xd4d8936743229ece9a8244,25,44),(0x12e1128b2c86109de9c365a,26,44),(0x1bdfbb0e7a9f545a60bc00,29,29),(0x1e97732a2e5b1221d92366,29,37),(0x373964a246e44099ff9b74,29,49),(0x1aa93523ac7f80cc6766948,29,56),(0x92224c4d6d0007f215468,30,39),(0x31f21ac56183c009d9a2422,30,46),(0x6d6d7a255271de0a1462d0,31,44),(0x800cf9b1a9485453ca32d6,31,52),(0x2df1aaf3d1180155c8260e,32,58),(0x1a7dc68c6a6105f41803e8a,33,55),(0x12a12119369eb2bbaa063a2,33,58),(0x2ba44067ee79bf0c3e9404,35,40),(0x489e052672423fa859639e,35,42),(0x57384bf146463fc0e3c5de,37,50),(0x707038fa9cc35c263126ca,38,39),(0x8d5a17b6e702b9f79469b,38,49),(0x1f14813e0385851981a690,38,57),(0x19bac47412fc59112c3a374,39,39),(0x8ba4621e24e7448ed56c,40,40),(0x107f50c36e0e0f75693e8,40,43),(0x90e7c45a3935d9b6ab18f,40,44),(0x285615766905a54b43bb65,40,49),(0x20b3d84e927ed0c79c0307,42,50),(0x18e1a962e68b3b0afdc835,42,58),(0x181c15944aac1c8233a1d5,43,55),(0x59b013e55b029c292af6ea,43,58),(0x99e2b9520d2613b534eab1,44,45),(0x5739cba02c2d7e39c478203,44,54),(0x4897fdb7c43f122fcc80a5,46,46),(0x3966c7071d2e45123bae0f,50,54),(0x134ba10ad0555d674086be8,53,55),(0x62383d27ec5746b6160be4,54,57),(0x738d1cf34303645d17867ce,55,57)]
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
theorem conclusion : AffineWireTree.Solves t195 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N195

namespace W113Vega13.C08.N196
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t196.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,2418,0x1101201010001,[.raw 2 0x177ddfd 8 0x138020c04012702]⟩,⟨2,26972,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,37442,0x1010010000112,[.raw 2 0x1df7fd7 29 0x12c020a37233105270a230420021e061c021a04190416041304123219]⟩,⟨2,0x1d4f8,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,3879,0x2110001010011,[.raw 2 0x35fddf5 8 0x13502013a020304]⟩,⟨2,16041,0x2110001011011,[.raw 2 0x35fdd75 8 0x135020304013a02]⟩,⟨2,40992,0x100101110200,[.raw 2 0x37dd5ff 23 0x139013801370134022304060201020f012c0209020306]⟩,⟨2,91724,0x100100110200,[.raw 2 0x37df5ff 23 0x13901380137013402230201020d012c02090206020308]⟩,⟨2,0x224d8,0x100100111200,[.raw 2 0x37df57f 16 0x1390131012e022308012c0209020606]⟩,⟨2,0x21947,0x110201010011,[.raw 2 0x35fddf5 24 0x19635062b012902ac240a213c1e781d03db0f013a020304]⟩,⟨2,57685,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13902012d0209020606]⟩,⟨2,31550,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,9945,0x210110000110,[.raw 2 0x3dd7fd7 10 0x12e0201310223020c06]⟩,⟨2,25033,0x210110001110,[.raw 2 0x3dd7f57 12 0x12e02030401380223020c06]⟩,⟨2,0x1fe53,0x1010210100110,[.raw 2 0x1df77d7 10 0x13a0135012706013102]⟩,⟨2,32301,0x1201001111001,[.raw 2 0x1f7d57d 10 0x1310223020c06012e02]⟩,⟨2,95274,0x1101001210001,[.raw 2 0x177ddfd 10 0x1380223020c06012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t196.length) := [(2845,0,0),(6198,0,1),(5826,0,2),(5955,0,3),(6597,0,4),(6026,0,5),(5848,0,6),(6087,0,7),(6134,0,8),(5790,0,9),(6023,0,10),(5939,0,11),(6052,0,12),(2951,1,1),(6030,1,2),(6095,1,3),(5849,1,4),(6054,1,5),(6110,1,6),(6047,1,7),(5976,1,8),(6084,1,9),(6063,1,10),(6103,1,11),(6028,1,12),(0x13feb9,1,53),(3038,2,2),(6103,2,3),(6287,2,4),(6016,2,5),(5892,2,6),(6027,2,7),(6117,2,8),(5879,2,9),(5921,2,10),(5943,2,11),(6082,2,12),(3001,3,3),(5988,3,4),(6017,3,5),(6021,3,6),(6032,3,7),(6026,3,8),(6028,3,9),(6022,3,10),(6028,3,11),(6035,3,12),(0x2d6ec,3,15),(0xcad14,3,16),(0x4ef8c,3,32),(0x26da5,3,43),(54155,3,48),(0x4c4580,3,52),(0x50b39,3,53),(0x5c6691,3,55),(2479,4,4),(6093,4,5),(6363,4,6),(5998,4,7),(5797,4,8),(6433,4,9),(6216,4,10),(6220,4,11),(5969,4,12),(3014,5,5),(6012,5,6),(5999,5,7),(6026,5,8),(6044,5,9),(5997,5,10),(5999,5,11),(6044,5,12),(2969,6,6),(6031,6,7),(6112,6,8),(5902,6,9),(6027,6,10),(5989,6,11),(6060,6,12),(58984,6,14),(0x3be62e,6,35),(0x733b6,6,37),(0x45d24f,6,46),(0x18b854,6,49),(0x8dbf5,6,50),(0xca0f6,6,53),(0x56a13,6,54),(35750,6,55),(3027,7,7),(6011,7,8),(6039,7,9),(6034,7,10),(6010,7,11),(6019,7,12),(2995,8,8),(6139,8,9),(6060,8,10),(6078,8,11),(5990,8,12),(2950,9,9),(5954,9,10),(5960,9,11),(6062,9,12),(3012,10,10),(6038,10,11),(6013,10,12),(3009,11,11),(6031,11,12),(3010,12,12),(77481,14,44),(0x2a80e,18,52),(0x11d074,25,35),(0xc1219,25,36),(10959,25,40),(9964,25,50),(47568,25,53),(0xd5f3d,25,55),(0x9fe7c,25,57),(111,29,40),(14837,29,43),(36220,29,44),(0x67c11,29,46),(0x542f1,29,52),(0x5151f,29,53),(0x1a9a1,29,55),(43749,29,56),(5281,35,38),(0x122557,35,44),(0xf11a9,35,46),(0x194a48,35,49),(0xb1a8d,35,52),(0x2e02b6,35,53),(0x55160,35,55),(0x1c7993,35,56),(0x6edb5,35,57),(0x3d790,37,44),(12381,37,52),(9102,38,57),(17256,40,49),(12812,40,56),(39283,40,57),(3055,43,49),(0x67bc7,44,44),(0x125544,44,46),(0x25334,44,50),(0x1f3253,44,53),(0x860f6,44,54),(0x126e85,44,55),(0x2ee2b,46,46),(0x88c52,49,50),(0x25d3be,49,53),(28641,51,55),(0x77551,52,53),(0x286fe,52,54),(0x3b04d9,52,55),(0x16f317,52,57),(0x1c0c4,53,53),(0xa47f3,53,57),(0x4eb1c,55,57),(0x1054ad,56,56),(61606,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(84984,![1,-2,-2,0,0,1,0,2,1,1,4,-4,-3]),(15042,![2,-1,1,0,-4,0,1,0,-1,2,1,1,0]),(1725,![23,-6,10,0,-40,1,13,-1,-9,15,7,7,-3]),(41369,![2,1,0,0,0,-1,-4,-1,-1,-1,2,-1,1])]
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
theorem conclusion : AffineWireTree.Solves t196 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N196

namespace W113Vega13.C08.N198
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t198
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t198.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2780e,0x110010000112,[.raw 2 0x35f7fd7 19 0x12d020536053305320419021404120a030f0f]⟩,⟨2,29731,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,0x2f3f6,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0x25eb5,0x110001021011,[.raw 2 0x35fdf75 30 0x1370136012e02230801e1340b2a022902261421141a5a1901c81803f411]⟩,⟨2,0x23826,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,0x1a952,0x1101001021011,[.raw 2 0x177df75 33 0x137024b3603a934019632642d062802f727042601c82301aa195a180a1503db17]⟩,⟨2,36232,0x1010010000112,[.raw 2 0x1df7fd7 25 0x12c026431012b012a192764230a1e0a1c0a180a130a127d15]⟩,⟨2,63896,0x101101111002,[.raw 2 0x375d57f 25 0x6431012b012a192764230a1e0a1c0a180a130a127d15012c02]⟩,⟨2,4556,0x101101011002,[.raw 2 0x375dd7f 24 0x13102642f02ac2c092b042a642703902332155a10048d11]⟩,⟨2,45316,0x101100111200,[.raw 2 0x375f57f 14 0x1330131012e022308012c020604]⟩,⟨2,55293,0x101101111200,[.raw 2 0x375d57f 14 0x1330131012e022302060a012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t198.length) := [(16743,0,0),(33693,0,1),(33486,0,2),(33606,0,3),(33503,0,4),(33422,0,5),(33637,0,6),(33371,0,7),(33417,0,8),(33543,0,9),(33596,0,10),(33705,0,11),(33556,0,12),(16368,1,1),(33583,1,2),(33027,1,3),(33276,1,4),(33928,1,5),(33012,1,6),(34136,1,7),(33871,1,8),(33662,1,9),(33345,1,10),(32652,1,11),(33357,1,12),(0xbfc71,1,37),(70206,1,40),(0x3d5a56,1,46),(0x2b7f07,1,55),(16774,2,2),(33522,2,3),(33481,2,4),(33514,2,5),(33460,2,6),(33521,2,7),(33471,2,8),(33445,2,9),(33484,2,10),(33593,2,11),(33496,2,12),(0x14acca,2,46),(16668,3,3),(33555,3,4),(33703,3,5),(33132,3,6),(34017,3,7),(33734,3,8),(33391,3,9),(33274,3,10),(32973,3,11),(33360,3,12),(0x1c52b1,3,46),(0x20326d,3,52),(0x1708be,3,54),(16820,4,4),(33614,4,5),(33312,4,6),(33804,4,7),(33641,4,8),(33366,4,9),(33293,4,10),(33302,4,11),(33445,4,12),(16651,5,5),(33753,5,6),(33211,5,7),(33289,5,8),(33474,5,9),(33599,5,10),(33882,5,11),(33597,5,12),(16669,6,6),(33738,6,7),(33789,6,8),(33740,6,9),(33578,6,10),(33063,6,11),(33419,6,12),(0x2da29,6,25),(0x3d862,6,37),(0x2ab617,6,46),(16573,7,7),(33208,7,8),(33188,7,9),(33401,7,10),(34080,7,11),(33639,7,12),(0x128a1b,7,54),(16675,8,8),(33451,8,9),(33616,8,10),(33935,8,11),(33590,8,12),(16876,9,9),(33761,9,10),(33680,9,11),(33535,9,12),(0xd84f0,9,25),(0x49bc3,9,37),(5749,9,38),(0x15f462,9,46),(0xabd43,9,54),(16869,10,10),(33429,10,11),(33522,10,12),(16294,11,11),(33301,11,12),(0x4b713f,11,35),(16724,12,12),(0x863d1,16,54),(0x1fdc3,17,52),(0x162679,20,35),(74612,20,49),(0x4db87,22,54),(50873,24,24),(0x20f26,24,52),(40134,24,54),(0x1ea2f,25,25),(41552,25,29),(0x38bde,25,39),(93145,25,49),(0x3f550,25,50),(0x5c369,25,54),(9653,26,54),(0x93da3,27,35),(0x52fcc,28,35),(0x1f162,29,29),(0x5f9c3,29,35),(0x84079,29,50),(53409,29,53),(21426,29,55),(68263,30,52),(0x244e2,31,35),(0x6129a,33,35),(0x2a930d,34,55),(0x206b43,35,39),(9642,35,41),(90759,35,43),(0x5e026,35,45),(0x65c81,35,48),(0x219df0,35,52),(0x1bd9cc,36,52),(0x28259,37,44),(0x2f0b9,37,48),(0x8813b,37,51),(49554,37,52),(5351,38,52),(30267,39,40),(0x2120d3,39,46),(8977,40,44),(6783,40,51),(53031,40,54),(97225,44,44),(0x18f6d1,44,45),(0x237e48,44,46),(0x3db13,44,55),(0xb583b,46,48),(0x215c8c,46,49),(0x11baf5,46,51),(0x45c05,46,54),(0x80674,48,53),(0x11d606,49,52),(0xfab31,49,54),(0x2d6a8,50,52),(0x3a087,50,53),(46212,53,55),(0x2344e,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(62252,![4,0,-4,0,-3,3,-4,-2,3,-3,-1,3,2]),(30,![9,-3,-5,-30,-31,4,22,-28,4,40,39,4,2]),(53249,![1,1,0,-2,-2,1,4,1,1,-2,-2,0,-1]),(1326,![9,-37,1,-24,-10,18,-21,28,18,7,-5,-40,-9])]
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
theorem conclusion : AffineWireTree.Solves t198 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N198

namespace W113Vega13.C08.N199
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t199.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x47492,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0x2011d,0x110010000112,[.raw 2 0x35f7fd7 19 0x12d020536053305320419021404120a030f0f]⟩,⟨2,4118,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,72214,0x1010010000112,[.raw 2 0x1df7fd7 21 0x12c0205370f310a23021e021c021a021302121411]⟩,⟨2,4459,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013302]⟩,⟨2,0x18fa0,0x1121001011011,[.raw 2 0x177dd75 10 0x1350209020306013702]⟩,⟨2,0x3c9b6,0x20110101100,[.raw 2 0x3fd775f 10 0x1370203040135020904]⟩,⟨2,37517,0x101201011011,[.raw 2 0x377dd75 10 0x1310201040137020c04]⟩,⟨2,75221,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13302012d020604]⟩,⟨2,32578,0x101201011001,[.raw 2 0x377dd7d 10 0x131020137020c020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t199.length) := [(5709,0,0),(9796,0,1),(10363,0,2),(10467,0,3),(10828,0,4),(9504,0,5),(11272,0,6),(9633,0,7),(9498,0,8),(11200,0,9),(11422,0,10),(10507,0,11),(10930,0,12),(5738,1,1),(10606,1,2),(10444,1,3),(10011,1,4),(10579,1,5),(0x7c212,1,6),(10793,1,7),(10550,1,8),(9882,1,9),(10945,1,10),(10868,1,11),(10200,1,12),(0x22d99,1,14),(0x1f2c4,1,20),(0xed71d,1,25),(0x3df9c3,1,37),(0x253041,1,46),(0x29f108,1,53),(5292,2,2),(10433,2,3),(10123,2,4),(10858,2,5),(9545,2,6),(11158,2,7),(10856,2,8),(10635,2,9),(9825,2,10),(10330,2,11),(10265,2,12),(0x45a43f,3,3),(10468,3,4),(10477,3,5),(10478,3,6),(10462,3,7),(10531,3,8),(10480,3,9),(10482,3,10),(10477,3,11),(10476,3,12),(0x4e7f5,3,18),(0xf270b,3,22),(0x7e637,3,33),(0xb4b2e,3,34),(0x2815f,3,43),(0x1e90d9,3,44),(0x8c7b1,3,48),(0x57ee32,3,51),(0xabb16,3,53),(0xee672,3,54),(5414,4,4),(10811,4,5),(10176,4,6),(9979,4,7),(10799,4,8),(10140,4,9),(9860,4,10),(10485,4,11),(10614,4,12),(5220,5,5),(10772,5,6),(10588,5,7),(10433,5,8),(10733,5,9),(10598,5,10),(10490,5,11),(10704,5,12),(5976,6,6),(9455,6,7),(10788,6,8),(8510,6,9),(11072,6,10),(10917,6,11),(9936,6,12),(0x2be3c,6,20),(6501,7,7),(10566,7,8),(11239,7,9),(10003,7,10),(9512,7,11),(9693,7,12),(5215,8,8),(10749,8,9),(10624,8,10),(10504,8,11),(10728,8,12),(5788,9,9),(9246,9,10),(9917,9,11),(10352,9,12),(0x1835e6,9,25),(0x48a97,9,52),(5456,10,10),(10799,10,11),(9940,10,12),(5535,11,11),(10735,11,12),(5373,12,12),(0x138315,12,52),(27847,13,35),(0x1aeb4,13,44),(13394,13,51),(49290,14,44),(0x1e328,16,44),(81610,16,54),(82574,19,35),(43795,20,35),(63473,20,49),(0x44180,20,52),(3982,22,25),(0x4831f,23,35),(29755,24,52),(0xeaf83,25,44),(25320,25,48),(0x503a2,25,49),(0x81aa8,25,51),(0x8bb4a,25,54),(0x18dc9,27,35),(0x9b546,29,44),(0x142b0b,29,49),(0x6d48c,29,51),(0x65ed8,30,35),(0xa2600,31,35),(0x59c4e,32,35),(98581,34,52),(0x1fe0f,35,41),(0x21e66,35,43),(0x4df156,35,46),(0x1cef0a,35,48),(0x9b2de,35,49),(0xddfcd,36,54),(0x336fa,37,44),(0xdd89e,37,54),(8325,40,54),(0x16924f,44,45),(0x20ec79,44,46),(0x901c8,44,49),(0x167c70,44,53),(0x700bf,45,54),(0x2d9fc9,46,48),(0x260581,46,49),(0x250f75,46,51),(0x217d5c,46,54),(0x2a7f97,49,53),(0x70a71,49,54),(0x258c1,51,52),(0x74cde,51,53),(0x3f65e,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(84,![39,2,-33,0,-20,25,-32,-12,25,-40,-27,23,12]),(403,![22,0,-6,0,-37,10,24,10,10,6,10,-15,-40]),(31337,![4,1,-2,0,-2,3,-3,0,3,-4,-4,-1,-3]),(230,![39,8,-20,0,-22,31,-28,-5,31,-40,-35,-8,-29]),(812,![40,-9,-6,0,-16,-21,-2,25,-21,13,17,-16,-15]),(1551,![27,-31,-16,0,24,-5,17,-40,-5,-6,-2,-2,12]),(655,![40,-6,-31,0,-37,17,-20,16,17,-12,-12,8,-34]),(1050,![27,-8,-2,0,-5,-8,-19,-40,-8,21,2,22,23]),(276,![8,20,-14,0,-7,-2,40,-27,-2,-39,27,19,-4]),(81696,![2,-4,-1,0,2,-1,1,0,-1,-1,1,-3,0])]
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
theorem conclusion : AffineWireTree.Solves t199 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N199

namespace W113Vega13.C08.N203
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t203.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x23174,0x1010010000112,[.raw 2 0x1df7fd7 29 0x12c02193532310a2d012b1e230e1e121c041a04190a130e1204117819]⟩,⟨2,0x1b40e,0x1010010000211,[.raw 2 0x1df7ff5 31 0x12c020a3714350a31052d142302210820041e061d021a02190e11020e2d1b]⟩,⟨2,71250,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,40864,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,21541,0x1201001111001,[.raw 2 0x1f7d57d 10 0x1310223020c06012e02]⟩,⟨2,0x3415d,0x1010010100112,[.raw 2 0x1df77d7 21 0x1436142c012b142728230a1508130a104111013102]⟩,⟨2,4422,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x12f02012e020304]⟩,⟨2,0x3024c,0x110120101100,[.raw 2 0x35df75f 33 0x5363235193405320531232d02280a2428230820081e12101e03691b0137020604]⟩,⟨2,3670,0x101101111002,[.raw 2 0x375d57f 29 0x193532310a2d012b1e230e1e121c041a04190a130e1204117819012c02]⟩,⟨2,21977,0x101101011002,[.raw 2 0x375dd7f 21 0x131021436142c012b142728230a1508130a104111]⟩,⟨2,0x2998a,0x1001021010011,[.raw 2 0x1f7ddf5 33 0x13702060405363235193405320531232d02280a2428230820081e12101e03691b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t203.length) := [(823,0,0),(2251,0,1),(2712,0,2),(1314,0,3),(2279,0,4),(2854,0,5),(2595,0,6),(2157,0,7),(2886,0,8),(2287,0,9),(1854,0,10),(1339,0,11),(2592,0,12),(1137,1,1),(2307,1,2),(2208,1,3),(2250,1,4),(2245,1,5),(2248,1,6),(2252,1,7),(2287,1,8),(2270,1,9),(2237,1,10),(2272,1,11),(0xd03dcd,1,12),(0x99eaa,1,37),(0xe8e0f,1,46),(996,2,2),(3149,2,3),(2127,2,4),(1613,2,5),(1852,2,6),(2375,2,7),(1567,2,8),(2289,2,9),(2604,2,10),(3345,2,11),(2106,2,12),(0xd79a3e,3,3),(2185,3,4),(2920,3,5),(2674,3,6),(2064,3,7),(2898,3,8),(2574,3,9),(1571,3,10),(1429,3,11),(0x32db41,3,12),(0x3ba53,3,20),(0x2e19a0,3,29),(0xe5dcf,3,37),(0x6cc77b,3,46),(0x345b97,3,54),(0x3cebbf,3,55),(0x5b6e55,3,56),(1180,4,4),(2312,4,5),(2388,4,6),(2286,4,7),(2322,4,8),(2198,4,9),(2355,4,10),(1920,4,11),(1995,4,12),(1023,5,5),(1917,5,6),(2363,5,7),(1978,5,8),(1916,5,9),(2606,5,10),(2666,5,11),(1765,5,12),(1143,6,6),(2359,6,7),(1950,6,8),(2198,6,9),(2677,6,10),(2336,6,11),(1650,6,12),(0x22cdfb,6,29),(0x3a3512,6,55),(0x671d8c,6,56),(1120,7,7),(2369,7,8),(2280,7,9),(2209,7,10),(1980,7,11),(2275,7,12),(990,8,8),(1932,8,9),(2612,8,10),(2670,8,11),(1777,8,12),(1229,9,9),(2347,9,10),(2758,9,11),(2265,9,12),(0x202aec,9,52),(0x251e89,9,55),(1060,10,10),(1343,10,11),(2246,10,12),(1233,11,11),(3761,11,12),(1293,12,12),(0x3d9c2b,12,44),(0x137734,12,53),(57003,13,54),(0x3aac5,14,52),(0x3d220,16,17),(0x588c7,16,53),(62037,17,35),(0x36dae,17,52),(0x6f859,17,56),(0xf8412,20,35),(0x876be,20,36),(0x24d47,20,45),(0x8298c,20,49),(0x8add2,20,50),(0x9b40a,20,53),(0x1bdc4,21,54),(0x2ed4b,21,55),(44194,22,54),(0x46c02,23,54),(0x42a7a,25,54),(0x36849,25,55),(55553,26,54),(0x3dd1d,29,29),(77590,29,35),(0x63df4,29,45),(0x7399f,29,46),(0x582b2,29,52),(0xa41fb,29,53),(0x102b5d,29,55),(0xd7c9b,29,56),(0x1ff76,31,54),(0x62569,33,54),(0x147975,34,46),(0x47765b,35,44),(10650,35,46),(0x14a753,35,48),(0x80c3e,35,51),(0x27e0fa,35,53),(0x1dcfbf,35,55),(0x63853d,35,56),(0x6494c,36,46),(3876,37,52),(0x6eb7f,37,53),(36546,43,55),(0x45dc02,44,46),(0x26e9e,46,51),(0xa2e56,46,53),(0x21f57a,48,56),(0x25032f,51,55),(0xc3a14,51,56),(0xc1291,52,52),(0xbea32,52,53),(0x266e38,52,56),(0xf5100,53,55),(0x36466d,53,56),(0x383fe,54,54),(0xc1537,54,55),(0x2f017,55,55),(0x4bf0ee,55,56),(0x126349,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(581,![18,2,-26,-3,-5,31,-33,-3,31,-40,-16,6,17]),(736,![9,-1,-17,-6,12,6,12,4,6,-12,15,-40,-34]),(581,![30,1,-28,40,1,-23,-16,6,-23,-9,21,33,-24])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t203 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N203

namespace W113Vega13.C08.N204
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t204
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t204.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1f435a2d407aaa8,0x10210101110,[.raw 2 0x3df7757 10 0x127020138020c020606]⟩,⟨2,0xed013b55e56834,0x110100120100,[.raw 2 0x35df7df 27 0x5d5340b2a042907842201dc20281a461907e80f01370206020306]⟩,⟨2,0x90830d1f74ed2c,0x1101001210001,[.raw 2 0x177ddfd 12 0x1380223020c020608012702]⟩,⟨2,0x14c13a868e8c3ec,0x1001010020011,[.raw 2 0x1f77ff5 24 0x13702012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0x564f90625cc5f0,0x1001010021011,[.raw 2 0x1f77f75 26 0x13702030401e1340b2a02290226142101c820141a5a1903f411]⟩,⟨2,0x1c46c7ae28da65c,0x1010210101110,[.raw 2 0x1df7757 21 0x52c0a2402200219041402100a030f0f0138020604]⟩,⟨2,0xb8fdec34966ea4,0x1001010120001,[.raw 2 0x1f777fd 31 0x1e380a37193601283223142212190a180216020f5015013402060203020108]⟩,⟨2,0x12c10cca727a0,0x1101201010001,[.raw 2 0x177ddfd 10 0x138020c020606012702]⟩,⟨2,0x27ba1b431299814,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0x8af24a4b658544,0x1010010101112,[.raw 2 0x1df7757 29 0x5a2c012b142728230a200a1e0a19141612120a105a0373170138020604]⟩,⟨2,0x77db6adc1cc428,0x1001020111001,[.raw 2 0x1f7f57d 41 0x8cc3702ac3603a935162b20280f9e2301961832171e16141401aa1232100f9e030fe91b012e020604]⟩,⟨2,0x3b5518071d3f80,0x1001021111001,[.raw 2 0x1f7d57d 28 0x7d367d31042b092603c223018c19018217280e07840305a313012e02]⟩,⟨2,0x167964292557ec,0x1201000111001,[.raw 2 0x1f7f57d 14 0x1380223020c020308012e020604]⟩,⟨2,0x1cf7e0ef00cc74,0x101101110200,[.raw 2 0x375d5ff 29 0x5380a350a3405300a230220021e021d06190611020e1417012c020304]⟩,⟨2,0x4f3c86f0b8bba8,0x101100110200,[.raw 2 0x375f5ff 25 0x5370f350f34052d1423021d041304111411012c0206020306]⟩,⟨2,0x107f451a1ad87c,0x1001101111002,[.raw 2 0x1f5d57f 8 0x12f020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t204.length) := [(0x53825898b6106f8,1,16),(0x9d4df66d7405ffa,1,37),(0x67ac5f8befb94f8,3,13),(0xffb7bd7046fa0d8,3,15),(0x8b3bfff0636eda0,3,20),(0x552dc61c710fb28,3,27),(0xc9ff056916a1150,3,29),(0x2415e27a2dfecb8,3,31),(0x4226fb8b0261e8,3,38),(0x12f9895380b63e60,6,20),(0xa5b303a422fb388,6,29),(0x55cd2d0a12d6df0,6,32),(0x563a7093a393f8,6,38),(0x75048d676212c,6,41),(0x4ad6f1eaaf786c,6,42),(0x9c653233eb08d38,12,17),(0x5e0e842b494f14,13,53),(0x25c6b03fcd89750,14,29),(0x21c19f7afeed520,14,35),(0x2dd89c6bbdeb46c,14,44),(0x28a038e7c6aae38,14,48),(0x73bb3c6c65135a0,16,44),(0x18bd7d40a9ffe8,17,32),(0xfa5b0e1741617d0,17,35),(0x1f82d38696a4e38,17,36),(0x5d6d3a71a688334,17,51),(0x17c8920a53df87a,17,54),(0x1de8e9ca2e9a004,18,54),(0x1b818e931e1d1dc,18,56),(0x1eb3be62181bd68,20,46),(0x431c663d58c965c,20,52),(0x66d327ceddbdd90,20,53),(0x56f2a5173d494d8,20,55),(0x21c5f75710d6146,22,54),(0x74d5712d8296198,22,55),(0x3bb0a79aac175e0,24,35),(0x452ad964722880,25,25),(0x164ef605f5f1148,25,46),(0x1a53c73c9766478,25,53),(0x87ed4db1c0ccf08,25,55),(0x156ddc9c73753a4,26,54),(0x5bc5d3950e4ffb8,27,35),(0x333ef6e5987614c,28,54),(0x761ceeb10c6948,29,29),(0x177bc9c9a00ec88,29,49),(0xba74d36a58f065c,29,52),(0x308b423651fd20c,29,53),(0xd612a24ecb1fa4,29,55),(0x5033753372607cc,30,44),(0x5c1ae9ffd6a8340,30,53),(0x39b3466991ab738,31,35),(0x2ec0169a05f692e,31,54),(0x2c66219e20f8c38,32,53),(0x3e1ea18aa23990,35,38),(0x8abe7842170458,35,43),(0x8fb0e0e8b6a4978,35,46),(0x76c4634b77f8334,35,52),(0xa85208f3ac3e924,35,53),(0x1eedc29ca148eb,37,44),(0x15b6701f860ac8a,37,53),(0x170d71d0c614dc,38,44),(0x3d84550310aed6,38,51),(0x5f8d40af760df5,38,54),(0xc9f3beabd70b900,39,55),(0x35c6509491595e,40,53),(0x18439e2aeb43dc,41,53),(0x768f1c637086ac,43,54),(0x1233b3861b3b6f38,44,46),(0x5bb48e695ce6f50,44,55),(0xfa0faf46f10311e,46,51),(0x169390d3b212c3a,48,55),(0x12d424212b0ca38,49,56),(0x7e14b055f9d0da8,50,56),(0x450f55e5afd1ae4,51,52),(0x2b5d30f0a20ce76,53,54),(0x4b1b24e9391c7d4,56,56)]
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
theorem conclusion : AffineWireTree.Solves t204 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N204

namespace W113Vega13.C08.N206
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t206.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xca5bb5163457c590e8d4,0x1010210100100,[.raw 2 0x1df77df 23 0xa380f360a250a24022002190414021019110131020104]⟩,⟨2,0x206649f5c45e43c5ba4e,0x1010210100110,[.raw 2 0x1df77d7 25 0x1438192c0a250a240220041d061908140a1014062d15013102]⟩,⟨2,0x50f736b50abc07697592,0x100100110200,[.raw 2 0x37df5ff 14 0x138020b04012c02090206020308]⟩,⟨2,0x3eb424f50eb7e8cca1a8,0x110120000110,[.raw 2 0x35dffd7 28 0x12e027d367d31042b092603c223018c19018217280e07840305a313]⟩,⟨2,0x61fcf66479cb58af7704,0x110120001110,[.raw 2 0x35dff57 36 0x12e02030401af3701e13601c835193219310f2b08281126322303a4195012460e089a19]⟩,⟨2,0x5aff2046dd35fc546926,0x100101110200,[.raw 2 0x37dd5ff 14 0x138020b020606012c0209020306]⟩,⟨2,0x12644494708d6dfc7f64,0x1010010100102,[.raw 2 0x1df77df 38 0x293384b37079d360b2b0f2a0b2804a6235020281e6e1901961628126e1009b01b0131020104]⟩,⟨2,0x377636c8c7af35cefd02,0x1010010100112,[.raw 2 0x1df77d7 32 0x643801c83703902c0d2b042a042901c82350195016321501821005d517013102]⟩,⟨2,0x5c06b14696777dc1b1b0,0x101101110002,[.raw 2 0x375d5ff 37 0x1d7380f3502f2315a2d082a0829029823061e2a1c241906130c121e1103ea1b012c020304]⟩,⟨2,0x4f9bc086d3c939ccd4,0x1001101110200,[.raw 2 0x1f5d5ff 21 0x5380536021d0219021404110a060a0f012d020304]⟩,⟨2,0x2c3b07b1d28961b5399c,0x210110000110,[.raw 2 0x3dd7fd7 10 0x12e0201310223020c06]⟩,⟨2,0x1f82ef4ce8fc37566490,0x1111011020011,[.raw 2 0x1575ff5 28 0x329012802261e210a1e1e1a0a140a12140e7a0d02ca150138020304]⟩,⟨2,0x613dfb0af0c25777dee,0x1001101111002,[.raw 2 0x1f5d57f 8 0x12f020304012d02]⟩,⟨2,0x983f2cecea36add22ca,0x1000100121100,[.raw 2 0x1fdf75f 23 0x138020c0203060535052d0220021d0219040d0a030a0f]⟩,⟨2,0x3ce5623b94ba2de3cdf8,0x1000100110200,[.raw 2 0x1fdf5ff 25 0x138020c040a35052d0a230221021d040e020d0a061e030f13]⟩,⟨2,0x6c31ac9e0ed8cc66ee4,0x1001100110200,[.raw 2 0x1f5f5ff 14 0x138020c020906012d0206020306]⟩,⟨2,0x33669bd34d3b11247f0a,0x101001211001,[.raw 2 0x377dd7d 27 0x1310223041438192c0a250a240220041d061908140a1014062d15]⟩,⟨2,0xe815ef3195362546360,0x10010100102,[.raw 2 0x3df77df 40 0x19387d3703f43602c535642d072b02284b2701fa240784231e1e781d281904bf1b0131020c020106]⟩,⟨2,0x4fc7e77526ff9e212d0,0x1001021111001,[.raw 2 0x1f7d57d 28 0x7d367d31042b092603c223018c19018217280e07840305a313012e02]⟩,⟨2,0x811446c372fbc166cea,0x1110001010211,[.raw 2 0x15fddf5 18 0x1340131012c0223020c020602010e013502]⟩,⟨2,0x2ba0a3e6cfc9f6436ae8,0x200110100,[.raw 2 0x3fff5df 14 0x138020131012c0125020302010a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t206.length) := [(0x521f67931c9b888c902c,3,38),(0x4ff7af7474a04b1bea24,3,40),(0xe6d360f2f6ce1d4c4d70,3,41),(0x19ceddd44e18b6b32876,3,43),(0x147db1e5a8014a538f3ac,6,30),(0x728662e77e25f60cb5e2,6,38),(0x282d8abebea1bd2e196,6,41),(0x8e972c9ce4f7b6f06748,12,16),(0x3af20070ddcd1d8d7d20,13,13),(0x547aa56a2a9735473530,13,37),(0xdd370feb0b52267abe6,13,40),(0xd83232c6e125aa71a146,13,46),(0x229d1203e6cd482377322,14,44),(0x7f5c2dcb153445ea1024,14,48),(0x92647faf571d5a394f32,15,56),(0x85ba2924c6e9c8396050,16,17),(0x2437d84014c8093bec92e,16,46),(0x3ee7516e9dc115ffdbec,16,52),(0x58760f63a512c36a7338,17,19),(0x13e8ddf9451986842c906,17,56),(0x784affb26a6daaa20a88,20,25),(0x2dd25f2f9cafd01f14490,20,35),(0x4e5a2fb23d6bd913224,20,38),(0x103e0b18b4818b7a8a3a6,20,46),(0x5597a257d2234fd6e3aa,20,49),(0x21edcf8b235c7b90b514e,20,53),(0x797186ff379bbd033ed0,20,54),(0x38c0215366eb80341efe,22,53),(0x1ae6ff632dbaa6a48510,23,54),(0xf781dd76b1f7198320ee,23,56),(0x23788e8647eba14d72fd8,24,35),(0xe2c7c696055729ab6f84,24,54),(0x7eabf62cfbb78be65118,25,25),(0x3cf59e1a9979d6bb5150,25,29),(0x13c1ccd9d08a3a8c1cb4,25,32),(0x42a8f6cdf29b97674e9d4,25,35),(0x23ef5ab05b9b8c7dc3e8c,25,37),(0x8120b10976a970869646,25,52),(0xa6b86b479054db98e072,25,56),(0x4256c498853d56c88a66,26,56),(0x237b5f22a7c1f13b5a6c,27,54),(0x1007e0820e151eed7dc18,29,29),(0x925c33a15158ebc0a824,29,30),(0x3c137cccd14c1c51152,29,38),(0x82698cbeb411cbe084,29,40),(0x15e484432bc7aa0c79f7a,29,49),(0x18894939416c6e53cb64a,29,53),(0x11cc54ac45a3960a76198,30,54),(0x7bd545400d0dfb70b8b2,30,56),(0x194974bb002e2e194f8b4,31,35),(0x1dec2e9d118c82d1c88c6,32,46),(0x41f319308695e51fa74,32,56),(0x1eb86ee7f3f0e21bc6600,33,35),(0x302515f7ebdfa8a02036,33,46),(0x5b91624629aa3682f4ca,33,56),(0x911fc597055f256d7fd,37,38),(0x926589ce8cd5f94902d,38,46),(0x8983d072df8ef9500c4,38,54),(0x20aa68f6d7a1082601af,38,56),(0xee030416ca0f8b03f27,40,46),(0x6af826e9624b97cc4fd,40,52),(0x13545caa52647c4ab73e,40,54),(0x216ccdf7add40c1593b6,41,46),(0x288e34e829ea63abddee,41,54),(0x65dd127375292935d37f,41,56),(0x175a17679e6990c104c,42,49),(0x244b13dd3c8a593aae87,43,56),(0x85ff3f73553182e0fd44,44,46),(0x5e9d2dcb79934535ffa1f,49,55),(0x2674b6416665138ad1de3,53,54),(0x24a06ed652d48fcbdeb6b,53,55)]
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
theorem conclusion : AffineWireTree.Solves t206 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N206

namespace W113Vega13.C08.N209
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t209
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t209.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xd992423a532dd008,0x1020010101110,[.raw 2 0x1ff7757 34 0x13a0202933601e13501e1323231102b09281b26642304b01d461c5a12460e0ca719]⟩,⟨2,0x234b4005b249519e,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x25370efb8a342a16,0x110010000211,[.raw 2 0x35f7ff5 21 0x12d020a39053805360533021d0219021404110f11]⟩,⟨2,0x1eddf18f729614e6,0x110120000110,[.raw 2 0x35dffd7 30 0x12e02323932384b364b3102280326019623141a3c191e1701c803029317]⟩,⟨2,0xa74483d4737ad89a,0x110120001110,[.raw 2 0x35dff57 36 0x12e02030401af3701e13601c835193219310f2b08281126322303a4195012460e089a19]⟩,⟨2,0x981919117ce46754,0x210110000110,[.raw 2 0x3dd7fd7 10 0x12e0201310223020c06]⟩,⟨2,0x1e49ba2e801294b0,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,0x94a623b62a45646,0x1010010001211,[.raw 2 0x1df7f75 27 0x12c0203040a3505340532052e052d0a230220041d061908111415]⟩,⟨2,0x49be736f140c2d08,0x1010010000112,[.raw 2 0x1df7fd7 29 0x12c02193532310a2d012b1e230e1e121c041a04190a130e1204117819]⟩,⟨2,0x6b7eef406dd01f02,0x1010010120110,[.raw 2 0x1df77d7 26 0x1c33a01c334022902261421141a4e190a150a1001dc13013102]⟩,⟨2,0x894a2a77febb4fa0,0x100101111200,[.raw 2 0x37dd57f 10 0x139020b04012c020904]⟩,⟨2,0x8af248e56b8cf028,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13302012d020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t209.length) := [(0x7313c0b5e650558f0,1,16),(0x7c11d374d901e0014,1,17),(0x5ee6ac8eff78f52c,3,38),(0xb1e6faf89624dd8,3,40),(0x88819abc9504571a,3,43),(0x8c516fa53f9e9e64,13,25),(0x166d9b02e53a487c0,13,29),(0x6dd697515a1c102e,13,53),(0x2606e693570564070,13,58),(0xb42bcb4fe2c6230,14,14),(0x851198752efbf298,14,25),(0x1e1f28e6e916bb854,14,46),(0x1146d9acb7560726,16,44),(0xcf07e91d8514e584,17,17),(0x9388917ec575e760,19,34),(0x5bccc0064e9a4268,19,35),(0xcf266b2f703d080a,19,45),(0x1309758853d60fde0,19,54),(0x4a9a203706ea7cfb0,20,35),(0x1fa1f3f99baabb7c,20,45),(0x4a02a94aca7ba1a0,20,46),(0x28685bbbb8bcd83f2,20,53),(0x11514362df49f4e62,20,54),(0x3ae52f6b9d5aff0c,22,35),(0x13065aadb0bff1a7c,23,52),(0x1cccd8b1a48107172,24,52),(0x2a7d99fbe09f9e9e,24,53),(0xf94d386e360b291c,25,25),(0x75ee959bfb8af2ac,25,29),(0x4662bdbd7938592,25,38),(0x17b6c90caf4d6287c,25,53),(0x923a399dcf307de8,25,54),(0x28ab18933bdf93bbc,25,57),(0x9ee0c9a4b892fac6,26,44),(0x39612e5f81db60d8,26,52),(0x9ef7f3650c70ecba,26,54),(0x2993bafb81755d952,26,58),(0x129a65420ce9d3e42,27,52),(0xaf9ee4eda11b2f98,28,35),(0x7974fb128cd5b384,28,49),(0x958b8701060a678c,29,29),(0x35b98f977084c5d4,29,35),(0x21989176ed20215d2,29,46),(0x72fa06e0f6c0367c,29,49),(0x5d4092e2e21aa75c,29,52),(0x1f68bcfb22ecc771e,29,53),(0x17f225792b0e2eb08,29,57),(0x25980c4a5945bb654,30,46),(0x2609d64849ed131b6,30,54),(0x2595b5f12c99e3ae4,30,57),(0xdeb17595030326f6,31,54),(0x2380af9a5413c0616,31,58),(0x45b02c81981f45fa,32,57),(0x1e726d9ab33c11c0,33,35),(0xd29f607989bff272,33,49),(0x6bac0dcd2bcc6a78,33,52),(0x11f3e4c0619d23b4,35,42),(0x101c2f6829c951e2,35,43),(0x98db01a646f3c7a,38,46),(0xf6397ee0350fe2f,38,52),(0x9a0cebdf610c1f3,38,53),(0x887cf29551e97794,38,58),(0x7689138712cb1fdb,39,54),(0x5232cce6162db5b2,40,49),(0x193958c2cd7cb081,40,53),(0x356285e714026589,40,57),(0x1117dc3d3ba7d07a,41,49),(0x141df55f7dcbde4a,41,52),(0x70ea2810766f324,41,53),(0x58e41327e74d6aa1,41,58),(0x55b712e32ee0f1e6,42,49),(0x22f736bb9f7f2d84,42,54),(0x5d800a61bb6faf94,42,58),(0x2c9ad1895d19ea54,43,52),(0x2182b86c4ab6d006,43,53),(0x5bc1263369cc79c2,43,58),(0xdb7060cf45da8821,45,48),(0x13876feaea733b4bd,46,55),(0x69a7fc3b5e516371,53,54),(0x34ce6ed22d1c84b1,57,57)]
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
theorem conclusion : AffineWireTree.Solves t209 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N209

namespace W113Vega13.C08.N210
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t210.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1a0e1,0x110010000211,[.raw 2 0x35f7ff5 21 0x12d020a39053805360533021d0219021404110f11]⟩,⟨2,29014,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x1dbec,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702013a0223020c06]⟩,⟨2,52301,0x110120001110,[.raw 2 0x35dff57 37 0x12e020304193a02c53702f73602c5351931192b0d281b26322305a819018212780e0da419]⟩,⟨2,16806,0x1010010001211,[.raw 2 0x1df7f75 33 0x12c020304143a143932352334142e1e2d012a3c230c20141d1a192811040e781b]⟩,⟨2,0x41460,0x10210101110,[.raw 2 0x3df7757 8 0x12702013a020c04]⟩,⟨2,96637,0x1010210101110,[.raw 2 0x1df7757 19 0x52c0a2402200219041402100a030f0f013a02]⟩,⟨2,60782,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013302]⟩,⟨2,13246,0x101101111002,[.raw 2 0x375d57f 26 0x1e3a19353231012b3223161e161c0c1a0a13161201a015012c02]⟩,⟨2,0x35e2b,0x100101110200,[.raw 2 0x37dd5ff 18 0x13a0139012e0223020c0a012c0209020306]⟩,⟨2,14582,0x1110001010211,[.raw 2 0x15fddf5 18 0x1340131012c0223020c020602010e013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t210.length) := [(13780,0,0),(25101,0,1),(26005,0,2),(26135,0,3),(25593,0,4),(26249,0,5),(25932,0,6),(25087,0,7),(26170,0,8),(26152,0,9),(25368,0,10),(26466,0,11),(25898,0,12),(13518,1,1),(26206,1,2),(26099,1,3),(26066,1,4),(26318,1,5),(25575,1,6),(26770,1,7),(26375,1,8),(25471,1,9),(26097,1,10),(26239,1,11),(0x288a43,1,12),(0xb6826,1,35),(0x3e839,1,37),(0x6f3804,1,46),(12828,2,2),(26092,2,3),(26268,2,4),(26299,2,5),(25769,2,6),(26504,2,7),(26382,2,8),(25343,2,9),(25891,2,10),(26163,2,11),(26109,2,12),(13019,3,3),(26135,3,4),(26032,3,5),(26082,3,6),(26047,3,7),(26041,3,8),(26083,3,9),(26075,3,10),(26048,3,11),(26045,3,12),(0x529be,3,13),(0x9e8f8,3,15),(0xe1f01,3,21),(0xf5b07,3,25),(0xd1b0e,3,28),(0xceed5,3,30),(0x19d700,3,32),(0x59d0a7,3,39),(66929,3,41),(22223,3,43),(0x332bfb,3,45),(0x6b56ed,3,46),(13086,4,4),(25871,4,5),(26445,4,6),(26356,4,7),(25798,4,8),(26493,4,9),(26557,4,10),(25705,4,11),(25983,4,12),(13101,5,5),(25740,5,6),(25788,5,7),(26197,5,8),(26024,5,9),(25755,5,10),(26412,5,11),(26448,5,12),(13447,6,6),(26341,6,7),(25723,6,8),(26578,6,9),(26742,6,10),(25522,6,11),(25396,6,12),(69160,6,52),(13240,7,7),(25773,7,8),(26565,7,9),(26747,7,10),(25739,7,11),(26253,7,12),(13102,8,8),(26035,8,9),(25784,8,10),(26403,8,11),(26455,8,12),(12933,9,9),(26342,9,10),(25672,9,11),(25410,9,12),(13429,10,10),(25426,10,11),(25598,10,12),(13290,11,11),(26462,11,12),(13337,12,12),(0x77355,13,46),(15761,13,54),(0x97c26,16,53),(0xe95d1,16,54),(0x855c3,17,35),(0x9d69a,17,52),(0x269d3,20,44),(0xb055f,20,46),(0x24889,20,52),(73692,20,53),(0x1a926,22,54),(0x96dc8,24,35),(63433,25,25),(0x46998,25,29),(0x237892,25,35),(0xac183,25,39),(5490,25,40),(0xff4ce,25,46),(0x98abb,25,54),(0x158495,25,57),(58693,29,29),(28838,29,36),(7108,29,43),(0x1ff2b5,29,46),(76784,29,49),(0x1fcf2,29,52),(0x87b94,29,54),(0x32670,30,52),(0x23e36,31,52),(57605,31,54),(0x1731f0,34,58),(0x1f430,35,43),(0x19d067,35,44),(0xa97dfe,35,46),(0x384cf,35,49),(0x370b7,35,53),(0x3513e,35,57),(0x28b035,36,52),(0x4572f,37,57),(0x22381,39,53),(0x3f976,39,54),(6466,40,54),(40987,40,57),(62625,43,54),(0xed8b0,44,53),(0x40d98,45,54),(0x214318,46,46),(0x59ad2,46,52),(0x3c183,46,53),(0x3e4593,46,54),(0x308efb,46,57),(0x89726,49,52),(0x6918a,52,55),(0x14b699,52,57),(0x558e9,53,53),(0x7230c,53,55),(0x3197d,53,57),(0x8e5e8,54,56),(0xf1eba,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(396,![34,2,6,0,-23,18,-34,-29,18,-20,-40,32,22]),(188,![4,-14,-37,0,14,12,-3,29,12,-40,-8,-6,-13]),(0x4ac3c,![0,1,1,0,-1,0,4,-1,0,-3,0,1,0]),(2085,![39,-40,-12,0,0,-7,18,-23,-7,16,-1,-4,-27])]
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
theorem conclusion : AffineWireTree.Solves t210 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N210

namespace W113Vega13.C08.N213
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t213.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 39 → CachedRows.Data := ![⟨2,0x165b6c6e70b4d1fe914270e2,0x1101001010012,[.raw 2 0x177ddf7 36 0x13b0202c53702933602c53532321f2b082a0d2804d827501f141764163c12141007cf1b]⟩,⟨2,0x22d43da669538ed83d3e3be,0x1101001011012,[.raw 2 0x177dd77 21 0x13b020304193719361935022b012a01291927320f]⟩,⟨2,0x127cf27dafab82621065974,0x10110201110,[.raw 2 0x3dd7f57 34 0x1270201fa3b323a323632354b343232322f012a042803f4231e193c12141103901b]⟩,⟨2,0xaf39a55d7a23798e7a8db88,0x110201010011,[.raw 2 0x35fddf5 25 0x53b0536052e14240a230220061d021914030f130135020c04]⟩,⟨2,0x10303b6c5f6025c04388e20,0x12110101100,[.raw 2 0x3dd775f 29 0x46360191350128322703265a230a20301d0c1612145a0301c317013b02]⟩,⟨2,0x2a3a4fef2eea938d9cc3e36,0x1010210100110,[.raw 2 0x1df77d7 23 0x53b053705360534052e14240a23041906140f13013102]⟩,⟨2,0x901096a38d3fcdbed41a5fa,0x1101001210001,[.raw 2 0x177ddfd 34 0x1fa3b323a323632354b343232322f012a042803f4231e193c12141103901b012702]⟩,⟨2,0xb10f05e30cd1a65f7f8a18a,0x1001010210011,[.raw 2 0x1f77df5 23 0x1939012b3222021d021a16190a18021028015013013702]⟩,⟨2,0x260f2be63a2a7f84d8af482,0x110120001100,[.raw 2 0x35dff5f 25 0x13a02030401290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xf1af11b961fedfd1932aa0,0x10110101102,[.raw 2 0x3dd775f 36 0x2c53702933602c53532321f2b082a0d2804d827501f141764163c12141007cf1b013b02]⟩,⟨2,0x9a6e1b3f6074cdf6fc02ea,0x1201010010011,[.raw 2 0x1f77df5 29 0x3c3b233a19390531192e012b0a231e2210190a1802106e034119013702]⟩,⟨2,0x65e781daf978b0f4e86397a,0x110120000100,[.raw 2 0x35dffdf 29 0x13a023238012814210a200a1e141a52190a180a140a1201d20301cd17]⟩,⟨2,0x32be43652f21f029737809c,0x210110000100,[.raw 2 0x3dd7fdf 29 0x13a02193b14230220021e021c021a0219021604130212021032032319]⟩,⟨2,0x55c22be5ecd40b9487b8508,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,0xf4e4656b2ad2dee20f4e34,0x110101021100,[.raw 2 0x35ddf5f 27 0x13402060203061939012b3222021d021a16190a18021028015013]⟩,⟨2,0xd0730efc672d18499b581c,0x100100111200,[.raw 2 0x37df57f 37 0x13b013501340224022302030c1e3b05361e35372c01260a230c1d081602146e060a033717]⟩,⟨2,0x61c1d43ffc0586cee0b23c6,0x100100121100,[.raw 2 0x37df75f 31 0x13b013501340224022302030c05360534021d04190214020d0a0614030a11]⟩,⟨2,0xeb9d754204f7bc0620f2ce,0x100100120100,[.raw 2 0x37df7df 29 0x13b01350134022402230a05360534021d04190214020d0a0628030a11]⟩,⟨2,0x5c22c7f7d7d11e9f27b001e,0x100100110200,[.raw 2 0x37df5ff 36 0x13b01350134022402230a1e3b05361e35372c01260a230c1d08150214460601a0033717]⟩,⟨2,0x17b33eab9143c5a91dc4eda,0x1011010021011,[.raw 2 0x1d77f75 38 0x53905360a34021d0619021432030a0f143b053705360f350534052e14240a23062004190f15]⟩,⟨2,0xff8a9988fce6cd54fb146,0x1001210101100,[.raw 2 0x1f7775f 25 0x135020c04053b0536052e14240a230220061d021914030f13]⟩,⟨2,0x3428bbcbb0cfc32543e44a4,0x1001010121011,[.raw 2 0x1f77775 28 0x1939012b3222021d021a16190a18021001a003280150150134020604]⟩,⟨2,0x3150193a89b717c2e27ee28,0x101201011001,[.raw 2 0x377dd7d 23 0x13102053b053705360534052e14240a23041906140f13]⟩,⟨2,0x1ccf80c9d1fb7e72f0aac36,0x100100210100,[.raw 2 0x37dfddf 27 0x13b01350134022402230a05390a370536021d061902141e030a0f]⟩,⟨2,0x98a614668655ad76faab22,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x7c196b7b149509c6901524e,0x1010010100112,[.raw 2 0x1df77d7 19 0x1437282c012b282208190a150a10410f013102]⟩,⟨2,0xbac579634d810a96cc8d754,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0xabc818a5ad7e521d32def08,0x1001010100211,[.raw 2 0x1f777f5 23 0x1e3b3c353c2c012a3c230a1a0c13550f01340206020306]⟩,⟨2,0xa38afbb58591eefc8db002,0x1011010000211,[.raw 2 0x1d77ff5 42 0x1e3b05361e35372c01260a230c1d081602140a033715143b05360f35052e14240a230820021914030f13]⟩,⟨2,0x3408892b0f1ccf27268baa4,0x110010200100,[.raw 2 0x35f7fdf 12 0x13a022304012f0203020106]⟩,⟨2,0x24f3d264a4b8ebf8966c85e,0x1210110000100,[.raw 2 0x1dd7fdf 12 0x13a020c0401310223020106]⟩,⟨2,0x1a7bfcbb145e74eed61631e,0x110100021110,[.raw 2 0x35dff57 38 0x134020302010601af3701e13601c835193219310f2b10280926322303a4195011460e089a19]⟩,⟨2,0x31dc91de80470e87cd35bac,0x1110100020100,[.raw 2 0x15dffdf 19 0x134020c040535052d0220021d06191e030a0d]⟩,⟨2,0x33b5aee53ee89a50773afaa,0x1110100021100,[.raw 2 0x15dff5f 21 0x134020c0203060535052d0220021d06190a030a0d]⟩,⟨2,0x3be5e268226c182cee4b19e,0x100101110200,[.raw 2 0x37dd5ff 44 0x143b053705360f350534052e14240a23062004190f151e3b05361e35372c01260a230c1d0816021478033715]⟩,⟨2,0x298d16961c899b2ad74b36,0x201001111001,[.raw 2 0x3f7d57d 10 0x131022304012e020c04]⟩,⟨2,0x1816b59b82dec21f536988c,0x1001010101102,[.raw 2 0x1f7775f 40 0xa3b0f360f350a23021e021a021604120a031413053b0536052e14240a230220061d021914030f13]⟩,⟨2,0x2b7aa106a2e205abfbec78c,0x100101111002,[.raw 2 0x37dd57f 29 0x13102240223061e3b05361e35372c01260a230c1d081602140a033715]⟩,⟨2,0x1ffc5681ebd08bcb978b3a4,0x1001010120100,[.raw 2 0x1f777df 44 0xa3b053a053605350a3414230419041802140a060a030f17053b0536052e14240a230220061d021932030f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t213.length) := [(0x1797fb486cbb623d505c39e6,3,40),(0x24b7c40e7390d2621da7c88,14,29),(0x1659421b4a0627305f736b0c,15,52),(0x147e5e5762c628d7c0de0dc8,15,54),(0x193f1712e8d15cd26471398,16,16),(0x78eb85a0d6d29a1d913b8a,16,43),(0xf065f6db370b7edbde099d0,17,32),(0x709c0e2a31ffdde122754,17,43),(0x2b7539750ca06e293448198,18,43),(0x1b1f08078a06c3639cbeeaea,18,52),(0xe0e9b66397b81c941eaedb8,20,20),(0x3da0db82c93326e4b5601e0,21,29),(0x2767a43589c095574a8c4d96,21,53),(0x39e2cddd0be9d3a3be1dd74,21,57),(0x68b121c2c5e03dba2e43826,22,44),(0x1e9492a533c891cc595620a4,22,54),(0x5bcb6a2420ea0df54a23754,23,53),(0x1e2e1cb93bd191dc91e0f536,24,51),(0x1287dd0696ba892c79bb10a4,25,25),(0x12aac05038a749b53008f5e8,25,28),(0x282e887d36b171a33c9effc,25,38),(0x215322f62e6787ade2e1936,25,40),(0x26a6c2f1c4fca36d273a6b02,26,54),(0x12d130daa007b30a1c9ce72e,27,54),(0xe234462483e546676d029a8,29,29),(0x786e0577336479da50b8fac,29,31),(0x286e19bf9fc939006c2a838,29,40),(0x6c4fc52b61e502e9ba47d4,29,42),(0x2aa822c778bcdeab5e7f1c34,31,45),(0xd7922f486b158c679181154,32,32),(0x35b1872fe2264b76b5e0b294,32,58),(0x1415616507fb493bcecc5a9c,33,57),(0xaaec0ecc8144f3aff7adba,35,42),(0x4e6d50e927944fb649187a8,35,43),(0x382b7e3574cf5defa376d58,36,38),(0x4a2fa39c2a784a205667c2e,38,53),(0x43260dd2f5853beb01a7c00,38,54),(0x7feb185985ebc8093c63be4,38,55),(0x2df3976f58dbd61de811916,39,42),(0x31e5209113af180fb70eb7c,40,52),(0x166a28564bf412b975d4483,40,53),(0x575ef5f21c745ee3eab43c3,41,53),(0x89aedfc955651436fa533f4,41,54),(0x12b87940c344e84ce9d9e35,41,55),(0x106a417a26d04c96d8596f8,42,44),(0x122dad630d2f554ac379b4,42,46),(0xb2437d6bdc79930afafa0f,42,52),(0x73cadd7928b5d0992554b16,42,59),(0x2976c4e50c644971ee7b07,43,52),(0x1ee09754dd3d344e5bfda82,43,54),(0x16ea02f166cf7502dd72b48,43,55),(0x3c4da8a0f0482ec65680343,43,58),(0x55e8e1558174afd6c613d9a,43,59)]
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
theorem conclusion : AffineWireTree.Solves t213 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N213

namespace W113Vega13.C08.N215
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t215
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t215.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x5e6d91caf80185c,0x110010001112,[.raw 2 0x35f7f57 10 0x13c0131012d06012f02]⟩,⟨2,0x3af67f34200a841a,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0x5444ebf4227ceb94,0x110010000112,[.raw 2 0x35f7fd7 10 0x12d02013c0131012f06]⟩,⟨2,0x27a8289251b3bca2,0x1010010000112,[.raw 2 0x1df7fd7 29 0x12c02193532310a2d012b1e230e1e121c041a04190a130e1204117819]⟩,⟨2,0x1e7463e2bea3517e,0x1010010001112,[.raw 2 0x1df7f57 31 0x13c0131012c06193a19351931012b012a32230a200a1d0a190a130a124b17]⟩,⟨2,0xf3f7f341a44c29b2,0x1010010000211,[.raw 2 0x1df7ff5 25 0x12c020f350531052e142304210220021d02190811020d1915]⟩,⟨2,0xc358ce74bcb6257c,0x110120001100,[.raw 2 0x35dff5f 30 0x13c013a013106012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x429d848330d63594,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013302]⟩,⟨2,0x8b28d10ccd267358,0x1020010101110,[.raw 2 0x1ff7757 34 0x13c0202933601e13501e1323231102b12281226642304b01d461c5a11460e0ca719]⟩,⟨2,0x69c360e4f5eb83cc,0x1010210100100,[.raw 2 0x1df77df 12 0x13c013a012f060131020104]⟩,⟨2,0x7107193f197aed0,0x1010010120110,[.raw 2 0x1df77d7 26 0x1c33c01c334022902261421141a4e190a150a1001dc13013102]⟩,⟨2,0x1dc564ad927b3824,0x1001010121011,[.raw 2 0x1f77775 29 0x503c19395031012b3222021d021a16190a180210280150170134020604]⟩,⟨2,0x9a4f3313739ff49e,0x210110000110,[.raw 2 0x3dd7fd7 10 0x12e0201310223020c06]⟩,⟨2,0x36426c46b91216b2,0x110101000102,[.raw 2 0x35ddfdf 27 0x13202503c19395031012b3222021d021a16190a18021028015017]⟩,⟨2,0x48435b7f6ccddd84,0x110101020100,[.raw 2 0x35ddfdf 29 0x134020604503c19395031012b3222021d021a16190a18021028015017]⟩,⟨2,0x7bfa9bf011ac8a20,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13302012d020604]⟩,⟨2,0xa655f6ec851aeb72,0x1001010210011,[.raw 2 0x1f77df5 23 0x1939012b3222021d021a16190a18021028015013013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t215.length) := [(0x376abe6cec0de61b0,1,19),(0x65a2dc210cd3ec8,3,42),(0x9d6d6b3d5fce2914,3,43),(0xa68432fed0ca0a83c,6,6),(0x540320d2b9d7e95f8,6,29),(0x86809c188b63e88,6,30),(0x19bb65bb5c150f7f0,6,32),(0x304381e9d051f64e,6,38),(0x54e2f92e5f570862c,12,45),(0x19ecc1afbee096298,13,29),(0x8edb95af342a5830,13,52),(0x28b274566040db4c0,13,53),(0x11f3b48db7c7e438,14,14),(0xd8942debd2185a90,14,17),(0x324da8045e922dd4,17,17),(0x15aefbd7a3a5bbe32,17,52),(0x12ef3af27978af71e,17,57),(0x9fc52ef9f2fcf618,20,35),(0x13b6cdd1af4ba95e2,20,49),(0x44ec81e5016ecd16,20,60),(0x2a6e03b63175db24,21,25),(0x11487d6afa1ca5db8,21,60),(0xc5c98758f04416ea,23,60),(0x14693daf312525a9c,24,53),(0x9ed1a3db3ac062b4,25,25),(0x1a283ad925d10821c,25,29),(0x1ddb4b958b8718ef6,25,53),(0x485c9ea63e7479fbc,25,54),(0xdf2c4dc58ff4778a,25,55),(0x49a836db6f5645be,26,44),(0x227ac93321ef8bf6,26,52),(0xc0446774fcf16994,26,60),(0x7ad2277339b553e4,27,54),(0x69f197365bcd8f1c2,27,60),(0x18a78771a53d371ae,28,60),(0x170f490c1fed1c9ac,29,29),(0x19a0497c57843dce4,29,32),(0xb771a0203cc937a,29,43),(0x3f38b04c441fb9c12,29,45),(0x502011a24f72d9fc2,29,49),(0x7af52e5042eac44c,29,52),(0x647852df8473f94a0,29,53),(0x1c9b645d1e5cea24c,29,54),(0x171b245591106dd92,29,58),(0xb805c61873efebdc,30,54),(0x28878e68db7f2fca4,30,60),(0x15f6d57638b060144,31,49),(0x301a58d3a95769268,31,54),(0x18e5485bb7c7fcd7a,32,49),(0x7c465054b1f7f50,35,38),(0x1270294ee28cac2e,35,41),(0x2ceaa0511daee6ee,38,52),(0x1cb0f5652d51fa9f,38,53),(0x8bebe01cd129f829,38,60),(0x2db11e2900a40fff,40,49),(0x1a4472d168d3fd78,41,54),(0x4951d1e8345c2af6,42,49),(0x57258390d3a41dc0,43,54),(0x11405faff35d2a5b,43,57),(0x25b9261ba897ca4d,43,58),(0x5be0166aa98c4fe1,43,60),(0xb296f17e0e44698,44,45),(0x71257adb84ccdc38c,44,46),(0x6aad52a530ca1b322,44,57),(0x1ce4879b364fe2cdf,45,57),(0x2af69f75af65c84a1,46,48),(0x12d2a831237660993,49,59),(0x424d677dbbfc2ac74,50,58),(0x5e3749dfdffde33cc,51,52),(0x37aef7b7aa6b7b1a,52,57),(0x176c52770b1e34b9f,53,53),(0xa7c318bb47ba09b5,53,54),(0x740e50b1c268500a5,53,58),(0x3de63b3df88dca1c,53,59),(0xa308533c22faf8928,55,58)]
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
theorem conclusion : AffineWireTree.Solves t215 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N215

namespace W113Vega13.C08.N216
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t216.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x18bac,0x110101201100,[.raw 2 0x35ddf5f 23 0x137021939012b3222021d021a16190a18021028015013]⟩,⟨2,74990,0x10210101100,[.raw 2 0x3df775f 10 0x13b02013c020c020106]⟩,⟨2,24294,0x10210101110,[.raw 2 0x3df7757 8 0x12702013c020c04]⟩,⟨2,85216,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13b02013c0223020c020108]⟩,⟨2,66352,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702013c0223020c06]⟩,⟨2,0x1aa2e,0x1010210101100,[.raw 2 0x1df775f 10 0x13b020c04013c020104]⟩,⟨2,57567,0x110101020100,[.raw 2 0x35ddfdf 28 0x1340206041939012b3222021d021a16190a18021001a00328015015]⟩,⟨2,67786,0x110010000201,[.raw 2 0x35f7ffd 19 0x13a01360131012d0223020b01330206020106]⟩,⟨2,0x20700,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,3369,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,2643,0x101101110210,[.raw 2 0x375d5f7 27 0xa35053405300a2e14230221041d06190811140114150136020304]⟩,⟨2,0x1f593,0x1001010210011,[.raw 2 0x1f77df5 23 0x1939012b3222021d021a16190a18021028015013013702]⟩,⟨2,71978,0x1010010000112,[.raw 2 0x1df7fd7 26 0x12c021e3c19353231012b3223161e161c0c1a0a13161201a015]⟩,⟨2,74146,0x1010010001211,[.raw 2 0x1df7f75 36 0x12c0203043c3c01aa3573343c303c2e322d012a01b4232c202c1d5a1970110c0e02d41b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t216.length) := [(2140,0,0),(4037,0,1),(3948,0,2),(4091,0,3),(3960,0,4),(4067,0,5),(4111,0,6),(4237,0,7),(4095,0,8),(4018,0,9),(4171,0,10),(3933,0,11),(3577,0,12),(2034,1,1),(4133,1,2),(4097,1,3),(4041,1,4),(4070,1,5),(4081,1,6),(4132,1,7),(4052,1,8),(4085,1,9),(4108,1,10),(4070,1,11),(4102,1,12),(0x75b3a,1,26),(0x1f0729,1,57),(2133,2,2),(4068,2,3),(4162,2,4),(4081,2,5),(4021,2,6),(3948,2,7),(4083,2,8),(4078,2,9),(4044,2,10),(4196,2,11),(4530,2,12),(2039,3,3),(4090,3,4),(4084,3,5),(4075,3,6),(4100,3,7),(4101,3,8),(4093,3,9),(4129,3,10),(4116,3,11),(4102,3,12),(0x89490,3,21),(0x6bb63,3,22),(0x53528,3,27),(0xc0319,3,28),(0x1827b2,3,29),(0x3e9a5,3,38),(0x21581f,3,39),(0x1c926b,3,45),(0x13d128,3,46),(0x218aa5,3,52),(0x131f6d,3,53),(0x2e7ac7,3,59),(2085,4,4),(4131,4,5),(4123,4,6),(4029,4,7),(4107,4,8),(4114,4,9),(3997,4,10),(4137,4,11),(4289,4,12),(2045,5,5),(4082,5,6),(4076,5,7),(4097,5,8),(4119,5,9),(4055,5,10),(4091,5,11),(4168,5,12),(2052,6,6),(4070,6,7),(4111,6,8),(4128,6,9),(4063,6,10),(4136,6,11),(4032,6,12),(0xeffc7,6,20),(0xb0cdd,6,29),(0x35ce1e,6,52),(0x103248,6,57),(2088,7,7),(4063,7,8),(4071,7,9),(4151,7,10),(4021,7,11),(3760,7,12),(0x127e72,7,44),(2051,8,8),(4083,8,9),(4144,8,10),(4104,8,11),(4051,8,12),(2068,9,9),(4041,9,10),(4111,9,11),(4145,9,12),(2087,10,10),(4042,10,11),(3763,10,12),(0x194c3d,10,53),(2100,11,11),(4365,11,12),(2689,12,12),(0x2159fe,12,53),(0x8a761,13,35),(32758,13,44),(49922,13,53),(0x9f0ad,13,54),(65986,14,20),(0x3621c,14,52),(0x49117,14,55),(0x1e88a,17,35),(99928,20,44),(0x1a858,20,46),(0x48cf8,20,49),(0x6b678,20,52),(0x1e418,20,53),(0x647ce,24,35),(24107,24,44),(0x30d53,25,29),(0x496b4,25,35),(39948,25,39),(0x569e1,25,44),(0xbf75a,25,53),(0x58511,25,55),(0x1dc1a,26,44),(0x28d5e,29,29),(0xbe339,29,46),(0x9523d,29,52),(0x31c9f,29,53),(0x2efaa,29,58),(0x3a38e0,35,46),(0x34bed,35,52),(0xcb7ae,35,53),(88546,35,57),(0x17dd97,35,60),(0x35b35,36,60),(3282,38,54),(0xc5d33,39,44),(59446,43,54),(9481,43,57),(27665,44,45),(0x160c0a,44,46),(0x18971d,44,57),(0x105bdf,46,51),(0xd17c0,46,54),(0x44b7b,48,57),(0x136086,49,57),(0x518e9,51,52),(0xed7f8,52,52),(0x16308e,52,53),(11602,52,55),(0x68b9f,53,54),(0xe1ae4,53,57),(0x1ff16,54,58),(0xafcef,54,59),(0x2529a4,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2815,![23,0,-7,0,6,4,-40,-11,2,4,-26,2,0]),(3184,![16,0,-14,0,-7,-2,1,11,1,-2,8,-9,-40]),(0x4c4e7,![4,0,-2,0,2,-2,2,-3,-2,-1,1,2,1])]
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
theorem conclusion : AffineWireTree.Solves t216 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N216

namespace W113Vega13.C08.N218
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t218
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t218.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x17ba9ebb05fee,0x1210010100110,[.raw 2 0x1df77d7 10 0x12e0223020c06013102]⟩,⟨2,0x104bd1610ddfe0,0x1112010000011,[.raw 2 0x15f7ff5 12 0x13902013a01350134020608]⟩,⟨2,0x2bd3d81cdbfd68,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,0x5f402f71ed866,0x110120001110,[.raw 2 0x35dff57 36 0x12e02030401af3701e13601c835193219310f2b10280926322303a4195011460e089a19]⟩,⟨2,0x261645bf5e334,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0x183db1bd665344,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013302]⟩,⟨2,0x166825c08b34d8,0x1001010210011,[.raw 2 0x1f77df5 23 0x1939012b3222021d021a16190a18021028015013013702]⟩,⟨2,0x8f639f91b9b20,0x1010010100112,[.raw 2 0x1df77d7 19 0x1437282c012b282208190a150a10410f013102]⟩,⟨2,0x4d22a62942c1c,0x2110101100,[.raw 2 0x3fd775f 12 0x13502013a01390134020608]⟩,⟨2,0xc29cc6772168,0x120101101100,[.raw 2 0x37dd75f 19 0x13702053905360a34021d061902141e030a0f]⟩,⟨2,0x4a6ed4e42abc,0x1110201010011,[.raw 2 0x15fddf5 14 0x13a01390134022402060a013502]⟩,⟨2,0x1b8429f6e55ed4,0x1112001010011,[.raw 2 0x15fddf5 12 0x13a01390134020608013502]⟩,⟨2,0x9f5e3670207cc,0x1010010000211,[.raw 2 0x1df7ff5 31 0x12c020a3b19350f31052e0a2d14230a20041e0a1d041a06191811020d411b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t218.length) := [(0x10ba018dd5f4fcc,1,46),(0x4365b036e34a2e,3,53),(0x3db466ced79700,6,14),(0xa5a3f9d920a6e4,6,29),(0x1fa326aa2298bec,6,35),(0x9fcfc51c2ce628,12,53),(0x34acd67b31c440,13,35),(0x654cef60640f12,13,55),(0x3d023b3daf3a04,13,59),(0x1816e3015ac84c,14,35),(0x1f5888cdb9803e,14,46),(0x1d6608e3c7dfc,16,52),(0x45bd5de04bb2c0,16,58),(0xf472f13804da8,17,20),(0x1fb8cdce4a2d8c,17,44),(0x33c888b07b5e6e,17,46),(0x25d487e91f3216,17,52),(0x7b95818dbb759a,17,58),(0x5d0d34bc9a9952,18,52),(0x4d3a8e6e736d4,18,54),(0x796230590a9e4c,18,58),(0x6a656a9c5911a,19,52),(0x13206c9f26a010,20,25),(0x1ad269faf49100,20,46),(0x38691d03d85b00,20,53),(0x208e434bf1bb74,23,54),(0x3eec9b89571688,24,59),(0xcf456a10bca28,25,29),(0xf6789fa1b4914,25,53),(0x1c8a1dc2bc92de,25,54),(0x55880fd2900cda,25,58),(0x27fd59e3813370,25,59),(0xfe29464df2be6,27,59),(0x1e1e61165c23c2,28,54),(0x156da12e94a230,29,29),(0xb9e571e1e2f020,29,35),(0x21de7fce3c6f10,29,36),(0xad066b3b2894,29,40),(0x23f525fc3b9dc8,29,49),(0x43df65e8c1bb2a,29,56),(0x6ffd026ab21cc,30,54),(0x45b1c094fe9038,30,59),(0x3fbef540911fca,31,59),(0x4954d0b958046c,34,52),(0x13cf6e1feb8ba04,35,35),(0x3b4eaad44c3f5c,35,44),(0x1769e96ef072e60,35,46),(0x1e7400547d1ed34,35,55),(0x15ab517d0224d6,35,57),(0x6cb2d91dd5f014,36,50),(0x151f7197ae3651a,36,55),(0x1f088e8ac1ebec2,36,57),(0x7c475344dc2af,38,59),(0x1917ecc5520a20,39,54),(0x24c55b8e0c0ba,40,59),(0x6cb2137eab3e5,41,59),(0x2849f2ba0654e,43,54),(0x166df9497cdaf,43,58),(0xe7efb0eed81a,43,59),(0xc638df53b94ba0,44,45),(0x85ef5fe2c7ba61,44,46),(0x8bde130c62dd7c,45,52),(0x10b0f62098a3cfd,45,57),(0x1dd902167376543,45,58),(0x5ae837efd48c7f,46,46),(0x74f2b8a73c98b3,46,48),(0x42f4e8c3258396,47,54),(0x902403e4d17283,49,55),(0x66cfea5d4d0935,52,52),(0x1fa1ee6409094d,52,55),(0x101a356d58092c5,52,57),(0x41be3eaace386,53,54),(0xad8c40f894af84,54,58),(0x760948e70191f4,55,55),(0x623be06d50eeac,55,57),(0x5ef2a07ec1c69d,56,57),(0xa71e77c5e43ed4,57,57),(0x15e767ce6fb3b85,57,58),(0xa1c422398b562a,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t218 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N218

namespace W113Vega13.C08.N219
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t219.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1f438,0x10110201110,[.raw 2 0x3dd7f57 17 0x12702023b013a01360131012d0223020d]⟩,⟨2,69826,0x110101201100,[.raw 2 0x35ddf5f 23 0x137021939012b3222021d021a16190a18021028015013]⟩,⟨2,0x1ad95,0x10210101110,[.raw 2 0x3df7757 10 0x12702013b0131012c06]⟩,⟨2,31410,0x1021010010011,[.raw 2 0x1f77df5 19 0x53905360a34021d061902141e030a0f013702]⟩,⟨2,0x22210,0x1001010210011,[.raw 2 0x1f77df5 23 0x1939012b3222021d021a16190a18021028015013013702]⟩,⟨2,70248,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0x1f454,0x110010000112,[.raw 2 0x35f7fd7 32 0x12d020a3b553a193723360a3519332d31232f01283c24041d0a17081401911b]⟩,⟨2,51387,0x110010001211,[.raw 2 0x35f7f75 18 0x12d020304013b013a01350134012c02060c]⟩,⟨2,69454,0x1010210100100,[.raw 2 0x1df77df 12 0x13b01360127060131020104]⟩,⟨2,2561,0x2101101111000,[.raw 2 0x375d57f 8 0x13b020304012c02]⟩,⟨2,51487,0x101101110200,[.raw 2 0x375d5ff 27 0xa3505340532052e052d0a230220041d061908111415012c020304]⟩,⟨2,15795,0x101101111200,[.raw 2 0x375d57f 29 0x19350f310a2d0a230c20041d021a04190e11020e020d1e013219012c02]⟩,⟨2,53648,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13302012d020604]⟩,⟨2,1079,0x1010010000211,[.raw 2 0x1df7ff5 29 0x12c0219350f310a2d0a230c20041d021a04190e11020e020d1e013219]⟩,⟨2,77200,0x1112001010011,[.raw 2 0x15fddf5 12 0x13a01390134020608013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t219.length) := [(2715,0,0),(5158,0,1),(5603,0,2),(5483,0,3),(5048,0,4),(5441,0,5),(5702,0,6),(5339,0,7),(5404,0,8),(5512,0,9),(5270,0,10),(5912,0,11),(5482,0,12),(3145,1,1),(5541,1,2),(5433,1,3),(6252,1,4),(5490,1,5),(4750,1,6),(5345,1,7),(5485,1,8),(5348,1,9),(5486,1,10),(4442,1,11),(5664,1,12),(0x26443b,1,35),(0x84c7f,1,53),(0x10bffa,1,54),(2176,2,2),(5401,2,3),(6001,2,4),(5572,2,5),(5103,2,6),(5918,2,7),(5603,2,8),(4985,2,9),(6055,2,10),(4465,2,11),(4581,2,12),(2693,3,3),(5464,3,4),(5385,3,5),(5399,3,6),(5391,3,7),(5402,3,8),(5422,3,9),(5420,3,10),(5400,3,11),(5406,3,12),(58223,3,15),(0x303b4,3,20),(0x9fcb0,3,22),(0x6fd09,3,27),(0x98339,3,31),(0x1cf4a1,3,39),(0x1e69c,3,48),(0x72f78,3,51),(0x11a095,3,52),(0x3a7ff4,3,55),(0xbdc72,3,56),(3024,4,4),(5446,4,5),(4934,4,6),(5133,4,7),(5387,4,8),(5590,4,9),(5132,4,10),(4874,4,11),(6006,4,12),(0x5d61f,4,53),(2679,5,5),(5402,5,6),(5310,5,7),(5374,5,8),(5482,5,9),(5336,5,10),(5477,5,11),(5568,5,12),(2945,6,6),(5577,6,7),(5405,6,8),(5392,6,9),(5518,6,10),(6002,6,11),(5022,6,12),(0x778ce,6,29),(0x186196,6,35),(0x6f2d1,6,39),(0x685b7,6,55),(2601,7,7),(5373,7,8),(5615,7,9),(5163,7,10),(5875,7,11),(5819,7,12),(0x1925e,7,53),(2690,8,8),(5479,8,9),(5347,8,10),(5490,8,11),(5597,8,12),(2627,9,9),(5636,9,10),(5136,9,11),(5036,9,12),(2582,10,10),(5896,10,11),(5918,10,12),(2940,11,11),(4466,11,12),(2403,12,12),(0x2f2e9,13,54),(0x36fa8,14,35),(0x22858,16,54),(0x45e5b,17,35),(0x5d042,17,52),(0x253a0,18,52),(0x1a8a1,20,46),(0x18f03,24,53),(0x2d1bb,25,35),(0x53e62,25,44),(0xbfed4,25,53),(0x83b96,25,55),(0x100526,25,58),(0x2c8bc,26,52),(0x309de,26,53),(68011,26,54),(0x33eef,28,52),(0x1df70,28,54),(14063,29,29),(29900,29,30),(1468,29,40),(0x164a2b,29,46),(0x9bfd1,29,49),(53734,29,53),(4533,29,55),(44656,31,54),(0x76906,35,44),(0x90074,35,45),(0x51d11b,35,46),(0x2b9b7b,35,49),(0x1025a4,35,52),(0xe6cd6,36,49),(0x62fd4,39,53),(0x220ea,39,54),(5019,40,52),(40962,40,54),(15366,43,53),(57743,43,54),(18262,43,57),(0x20c0a,43,58),(0x49c977,44,46),(0x8de2e,44,57),(0x9d099,45,54),(0x2d4e5,46,46),(0x2633f,46,53),(0xe4737,49,52),(0x9b50a,49,57),(0x1bbff,51,52),(0x4a38a,52,57),(0x453f4,52,58),(0xbbbd8,53,57),(0x4c838,54,57),(0x396ded,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(92457,![3,0,-1,0,0,1,-4,0,1,-3,-4,2,0]),(749,![9,-6,-40,0,13,6,-4,18,6,-15,21,-25,-33]),(734,![14,-40,-12,0,-34,-1,29,6,-1,0,1,39,-16])]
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
theorem conclusion : AffineWireTree.Solves t219 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N219

namespace W113Vega13.C08.N223
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t223
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t223.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x934a2f37cada9110f29e9ac,0x1000210101100,[.raw 2 0x1ff775f 26 0x13902012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x31fd9de216a8be33dd5ea72,0x1000120101100,[.raw 2 0x1fdf75f 19 0x139020535052d0220021d0219040d0a030a0f]⟩,⟨2,0x28e8f7cb0aab5810dbd9ad4,0x1000210101110,[.raw 2 0x1ff7757 33 0x1390136012c061937193432323231322c012b0428022632233c1d01960901e117]⟩,⟨2,0xab4d53eccf4ecb7a9c8d6be,0x100100111200,[.raw 2 0x37df57f 20 0x139013601340131012c02230c012c0209020606]⟩,⟨2,0xa75a4afb771024851d22100,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x139023236322d012903cc232820661d141c141a1416141514131e0d02e319]⟩,⟨2,0xb150b9619577d5c3ee747e,0x110120000110,[.raw 2 0x35dffd7 27 0x12e021939193764314b2c02280326642332190a1601c803019615]⟩,⟨2,0x44c9cffb794290b7319851c,0x101110200,[.raw 2 0x3fdd5ff 12 0x13702012c020b0209020308]⟩,⟨2,0x126c10d3e4b23a31cf6862,0x1210010100110,[.raw 2 0x1df77d7 10 0x12e0223020c06013102]⟩,⟨2,0x1d87fe2967e0e358893ed0c,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x5194fafe1304bd4ce3e346a,0x110010001211,[.raw 2 0x35f7f75 12 0x12d0203040137020c020906]⟩,⟨2,0xd0739f571227a3cdaa3c2e,0x1010010100112,[.raw 2 0x1df77d7 24 0x642f02ac2c092b042a642703902332155a10048d11013102]⟩,⟨2,0x2bfc9b8d20119737d10772e,0x1110010001211,[.raw 2 0x15f7f75 12 0x12c020b0203060137020904]⟩,⟨2,0x15e475c0d55301fc7985afe,0x101101111002,[.raw 2 0x375d57f 36 0x3903803903603c231112b022a141e01be1c141a0a1901961501aa120a110aad19012c02]⟩,⟨2,0x409cabf1d0b3c6b7632c6ba,0x111021010011,[.raw 2 0x357ddf5 19 0x535052d0220021d0219040d0a030a0f013902]⟩,⟨2,0x233970216753e389ca0d8fa,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013902]⟩,⟨2,0x1a0f2df91b2454350cd571c,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,0x79bc7f87ca68a3be93f332a,0x1010010100102,[.raw 2 0x1df77df 41 0x3903901af3502c53401fa3201af2f079d2c062b032a17280bdc231e163c1508fe1901360131012c06]⟩,⟨2,0x15525b4dbf0e1f37ab5a6d8,0x1001010101211,[.raw 2 0x1f77775 18 0x13901360131022c022302090c0134020604]⟩,⟨2,0x3061ea6b102d30a0e2a9898,0x101201011001,[.raw 2 0x377dd7d 27 0x1310205390a3705340f2c05250a240a23041d0419061406101e17]⟩,⟨2,0x15af80f3f3b7aaff379691c,0x1001021111001,[.raw 2 0x1f7d57d 27 0x1939193764314b2c02280326642332190a1601c803019615012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t223.length) := [(0x16bfd61e123d3629c602784,3,30),(0x299fdfa5180de34ceb3445ec,3,33),(0xdd8cd6e10ee727019fe4530,3,38),(0xd1c5017ab1fee7baccd1f46,3,41),(0x2151033c21fc3193eb94bd0,3,42),(0x7f4b3a9bf51a407a64c7a9a,3,43),(0x54a3a520ce2f9cec6624bc,13,13),(0x131a8d4767f112e9161977c,13,25),(0x48d84c7fb1f6a2bb219d8f4,14,14),(0x6a4dfaed8c286bfde5cf702,15,52),(0x3b147003a55936fff7fe21e,16,44),(0x874066564b12f4e161f1db4,16,52),(0x1c353270f00eedd363dc402,16,54),(0x37d529d92fb170ab21c9378,17,17),(0xbb3b08d1239035439d9fd4,17,25),(0x6e25de6820bb1a805d02dd8,17,46),(0x22ee3230310a86f05abbf3c,19,19),(0xc3d060b73e075b190921eb6,19,52),(0x7aace301055214c84a23c32,19,54),(0x1d79fb7976e5c6a8bf2ad0b8,20,35),(0x119b1f6027b77b2b1260da7e,20,53),(0xac309ed18adedf810752a16,20,55),(0xeca3e2ea3602b5a162033d6,20,56),(0xce1a70e9ade80e59a4bc332,21,53),(0xd1569ee43672646ec2f573c,23,35),(0x45e0c617fbe8e2c01b8eb64,24,35),(0xfd4f3881198084c4e9e6f4,24,46),(0x945497668aacb8eb74f51e,24,52),(0x60454d38a6591e8fc6e57f0,24,57),(0x9c280783df581fd8571df70,25,25),(0x13a138dcfa06ebb78bf68700,25,52),(0xd930a8e0ec3b8ea2b553578,26,35),(0xcaca4fcbf809e0f00d6d506,26,44),(0xa8c26b1b4d9ca82a0b9b3d4,27,35),(0x1aa9e5c0d7aacc9eff42d8,28,29),(0x14f9eb7b2be4be5ec9ecca04,29,29),(0x1a16d44368f13774a52019fa,29,50),(0x1eab3b85705dfecb8ffb9a02,29,53),(0x868b8e58a9679fab830d56a,29,55),(0xf28f0568d42d4047e28aa3c,30,44),(0x6749d9c7b51f990b6bdaa2,30,52),(0x817a37a5afc383d921b16,30,53),(0x4f3604b982b2212b5e281c2,30,55),(0x19dfe2d349aac3b90c97630,31,32),(0xebdb84dadcaea8a409a8cb0,32,46),(0x28df98adf90d6a2fad60ab20,33,35),(0x9a698bd02b86bd80cf63f5e,33,45),(0x46431d309e443d5dd345c68,33,54),(0x89dda879dc42c89cb18be9e,35,38),(0x11b51ee33fe262e12573d32,35,40),(0x5ea4eb33c846ff1242e547e,35,41),(0x5a031d4b7d39b5884cea2b8,35,42),(0x710920407ab9f8ea2ee354e,35,43),(0xe6045c0364f2534b942cbd,38,46),(0x3b7a8949e9114a25eaadd8a,38,55),(0x2093b9e86a4baa829fdeade,39,39),(0x243ebaec82370981036a616,40,44),(0x294f75815af2d8c23237aed,40,49),(0x12c4d318567345166f7e98f,40,53),(0x1328dc3bac325a72a1b2e71,40,55),(0x195e47a7d559db6eacfeace,41,55),(0x2661c435570fd61b095770,41,57),(0x516dd7fdb317b1b2b91682d,42,44),(0x470e216b2770f81b81f9dd,42,55),(0x985ae14407c49590381e8,43,43),(0x28e003d4c1513fbc6f085bb,43,52),(0x3693ec84758fae9be01c78,43,54),(0x1b2bb898069caecfbdf8496,43,56),(0x37939a0cd7cddfc2b8c46e,43,57),(0x13aef395c0d28e3efae704a9,44,56),(0x135bda415f6a30e96208dec,50,50),(0x1dac644ea521724e0bfbbb20,55,55)]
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
theorem conclusion : AffineWireTree.Solves t223 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N223

namespace W113Vega13.C08.N224
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t224.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x20597,0x110120000110,[.raw 2 0x35dffd7 27 0x12e02193719354b31642c03280226642332190a1101fa03019615]⟩,⟨2,82322,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,28432,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,63521,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,63549,0x110010001211,[.raw 2 0x35f7f75 12 0x12d0203040137020c020906]⟩,⟨2,61990,0x1002110101100,[.raw 2 0x1fd775f 8 0x135020c04013902]⟩,⟨2,85589,0x1200110101100,[.raw 2 0x1fd775f 8 0x138020c04013902]⟩,⟨2,5687,0x210110000110,[.raw 2 0x3dd7fd7 10 0x12e0201310223020c06]⟩,⟨2,24046,0x110201010011,[.raw 2 0x35fddf5 10 0x1390224040135020c04]⟩,⟨2,0x29951,0x112001010011,[.raw 2 0x35fddf5 8 0x139020135020c04]⟩,⟨2,66421,0x1210010100110,[.raw 2 0x1df77d7 10 0x12e0223020c06013102]⟩,⟨2,22523,0x101101110200,[.raw 2 0x375d5ff 33 0x1963932386437323664354b34322d022b052a02261e19501102ac19012c020304]⟩,⟨2,8761,0x101101111200,[.raw 2 0x375d57f 32 0x4f139193604f1351a2b01260a2002841e0a1c141b141a0492110ac617012c02]⟩,⟨2,4686,0x101101111002,[.raw 2 0x375d57f 36 0x3903803903603c231112b022a141e01be1c141a0a1901961501aa120a110aad19012c02]⟩,⟨2,16140,0x1111010001211,[.raw 2 0x1577f75 12 0x12c020b0209020308013702]⟩,⟨2,73539,0x100101111200,[.raw 2 0x37dd57f 12 0x137020b020306012c020904]⟩,⟨2,89969,0x1201001111001,[.raw 2 0x1f7d57d 10 0x1310223020c06012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t224.length) := [(1986,0,0),(4304,0,1),(3642,0,2),(4042,0,3),(4489,0,4),(3447,0,5),(4554,0,6),(4177,0,7),(3429,0,8),(3397,0,9),(4417,0,10),(5392,0,11),(3993,0,12),(1965,1,1),(4832,1,2),(4036,1,3),(4713,1,4),(3877,1,5),(3690,1,6),(1879,1,7),(3873,1,8),(3443,1,9),(4389,1,10),(4320,1,11),(0x22ef29,1,12),(0x1a82c1,1,35),(0x3c3ae,1,53),(0x796d6,1,56),(2315,2,2),(4011,2,3),(3377,2,4),(4142,2,5),(4446,2,6),(4111,2,7),(4150,2,8),(5165,2,9),(3425,2,10),(3076,2,11),(3555,2,12),(1991,3,3),(3983,3,4),(3991,3,5),(4002,3,6),(4033,3,7),(3974,3,8),(4011,3,9),(4004,3,10),(3983,3,11),(4021,3,12),(0xdc9a6,3,16),(0x44fe0,3,23),(27232,3,24),(0xae72d,3,25),(0x4dc6f,3,37),(0x1dbe4,3,38),(99977,3,39),(0xe1a65,3,46),(0xc03c3,3,55),(0x5356e8,3,56),(1611,4,4),(3772,4,5),(4841,4,6),(5208,4,7),(3748,4,8),(4890,4,9),(3856,4,10),(3497,4,11),(2468,4,12),(2188,5,5),(3361,5,6),(4141,5,7),(4446,5,8),(4132,5,9),(3778,5,10),(3981,5,11),(4912,5,12),(2559,6,6),(3701,6,7),(3357,6,8),(3339,6,9),(3957,6,10),(3270,6,11),(3123,6,12),(0xc1372,6,52),(1998,7,7),(4173,7,8),(2518,7,9),(3660,7,10),(2949,7,11),(4702,7,12),(2220,8,8),(4182,8,9),(3758,8,10),(3941,8,11),(4972,8,12),(1792,9,9),(3864,9,10),(3705,9,11),(5502,9,12),(2393,10,10),(5135,10,11),(3632,10,12),(2697,11,11),(2949,11,12),(1860,12,12),(0xf1989,12,52),(0x2e537,12,53),(0x167407,12,55),(95238,13,55),(2847,14,35),(0x1da8b,14,44),(0x42862,15,44),(0x1ebf6,16,35),(0x3809d,19,35),(98113,20,35),(0x30680,20,56),(0x46765,21,44),(0x193cb,22,44),(0x51cb7,24,35),(0x380c2,25,35),(14824,25,53),(0x5896f,25,55),(0x2dc7f,25,56),(0x39a06,26,35),(55570,29,50),(0x231ab,31,44),(62498,35,38),(38918,35,41),(2792,35,42),(0x9f2d0,36,52),(82917,36,53),(42396,38,55),(30424,40,44),(19870,40,55),(0x84404,44,44),(0x21954,44,45),(0x1de518,44,56),(0xbb6e0,46,48),(0x69da1,46,50),(0x1acce,46,54),(0xb2632,46,55),(0x96468,46,57),(8418,48,52),(0x413c4,49,52),(0x7b5f4,50,52),(0xc286c,50,54),(0xacf99,50,57),(0x91402,52,54),(0x15deda,52,56),(0x5fe3e,53,55),(0x10c535,55,56),(76998,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(188,![37,-24,-23,0,-22,17,-22,5,17,8,0,-40,-36]),(1001,![33,4,-29,0,35,-38,16,-18,-38,10,40,13,-33]),(56325,![4,0,-2,0,-2,0,3,-3,0,-4,4,3,-2]),(16,![13,21,-1,0,-4,10,-40,-23,10,10,-12,14,0]),(51608,![1,-2,0,0,-2,2,-1,1,2,-1,-1,-3,-4]),(102,![4,-35,14,0,26,4,-15,-18,4,-40,-12,-2,24]),(50267,![2,1,0,0,0,-1,-1,-3,-1,-1,1,4,-1]),(1607,![17,14,0,0,4,-10,-7,-26,-10,-13,7,40,-8]),(139,![30,-40,-39,0,7,-3,4,40,-3,-35,3,-5,-27]),(845,![8,22,9,0,16,-26,40,-13,-26,-14,13,22,-26]),(644,![9,7,-21,0,-14,6,-23,-14,6,-4,26,40,2]),(350,![5,-33,18,0,35,-2,-14,-40,-2,-37,4,-2,24])]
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
theorem conclusion : AffineWireTree.Solves t224 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N224

namespace W113Vega13.C08.N225
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t225
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t225.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,91948,0x110010000112,[.raw 2 0x35f7fd7 21 0x12d020a3805370535052c0527021708120a031411]⟩,⟨2,41866,0x110010000211,[.raw 2 0x35f7ff5 27 0x12d02143814370535052c021f021804170216041410111e033217]⟩,⟨2,0x434be,0x110120000110,[.raw 2 0x35dffd7 27 0x12e02193719354b31642c02280326642332190a1201fa03019615]⟩,⟨2,18648,0x10110200110,[.raw 2 0x3dd7fd7 18 0x1380135012e022402230a01310223020c06]⟩,⟨2,32281,0x101101111002,[.raw 2 0x375d57f 26 0x4b364b353231062b012a32231e1e1e1c3c12140e029315012c02]⟩,⟨2,22091,0x1010010000211,[.raw 2 0x1df7ff5 33 0x12c02058a3604f1351a2b01260284200a1e0a1c141b141a02981101fa0e0ac617]⟩,⟨2,50185,0x101101110200,[.raw 2 0x375d5ff 44 0x6d23702ac3606d235048d3401fa3108fe2d022b172a182608cc2303cc1d02ca1906a01113f61b012c020304]⟩,⟨2,17918,0x101101111200,[.raw 2 0x375d57f 33 0x58a3604f1351a2b01260284200a1e0a1c141b141a02981101fa0e0ac617012c02]⟩,⟨2,0x2170f,0x100101111200,[.raw 2 0x37dd57f 12 0x137020b020306012c020904]⟩,⟨2,55555,0x10210100110,[.raw 2 0x3df77d7 16 0x1380135012e022402230a0131020c04]⟩,⟨2,98856,0x1010210100110,[.raw 2 0x1df77d7 25 0x5380a37052e0a2c05250a240a220219041404101915013102]⟩,⟨2,3172,0x1002110101100,[.raw 2 0x1fd775f 14 0x135020c0401380131012e022308]⟩,⟨2,50277,0x1001021111001,[.raw 2 0x1f7d57d 27 0x193719354b31642c02280326642332190a1201fa03019615012e02]⟩,⟨2,35709,0x1101001211001,[.raw 2 0x177dd7d 18 0x1310223020c0601380135012e022402230a]⟩,⟨2,68874,0x112001010011,[.raw 2 0x35fddf5 14 0x1380131012e0223080135020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t225.length) := [(6498,0,0),(12935,0,1),(12890,0,2),(12965,0,3),(12960,0,4),(12914,0,5),(12939,0,6),(12903,0,7),(12960,0,8),(12985,0,9),(12952,0,10),(12985,0,11),(13010,0,12),(6553,1,1),(13129,1,2),(12974,1,3),(12771,1,4),(12953,1,5),(12826,1,6),(12770,1,7),(12959,1,8),(13020,1,9),(12819,1,10),(13080,1,11),(13067,1,12),(0x1ac6e4,1,46),(6255,2,2),(12966,2,3),(12810,2,4),(13512,2,5),(12099,2,6),(12675,2,7),(13508,2,8),(12841,2,9),(13040,2,10),(12643,2,11),(13152,2,12),(71376,2,46),(0x61cba1,3,3),(12979,3,4),(12937,3,5),(12899,3,6),(12906,3,7),(12932,3,8),(12874,3,9),(12934,3,10),(12941,3,11),(12930,3,12),(0x2ae8e,3,15),(0x8bfd1,3,16),(15672,3,17),(0x4211a,3,24),(0x195b9d,3,25),(0x568c9,3,30),(0x2cb39a,3,35),(49426,3,43),(0x18a15a,3,45),(0x1114cf,3,55),(6541,4,4),(12964,4,5),(13071,4,6),(13069,4,7),(12972,4,8),(12955,4,9),(13018,4,10),(12905,4,11),(12886,4,12),(6289,5,5),(13472,5,6),(12929,5,7),(12579,5,8),(13107,5,9),(12705,5,10),(13222,5,11),(12900,5,12),(6122,6,6),(12980,6,7),(13506,6,8),(12798,6,9),(13285,6,10),(12502,6,11),(12999,6,12),(0x40c80,6,55),(0x124b93,6,56),(6681,7,7),(12903,7,8),(12774,7,9),(13167,7,10),(12758,7,11),(12753,7,12),(6280,8,8),(13057,8,9),(12723,8,10),(13240,8,11),(12874,8,12),(6491,9,9),(12929,9,10),(12860,9,11),(13023,9,12),(6478,10,10),(13011,10,11),(12796,10,12),(6404,11,11),(13081,11,12),(6528,12,12),(0x79d30,13,35),(32805,13,44),(0x30d00,13,55),(0x6e883,13,56),(25705,14,44),(0x5144b,14,46),(0x34373,15,52),(83305,16,44),(0x22d60,17,46),(0xab347,18,52),(76185,19,52),(55497,20,44),(7517,20,53),(0x2fd3c,22,46),(0x6e2be,24,44),(0x7742e,25,35),(47963,25,44),(0x2fd00,25,53),(0x9b618,25,55),(4659,25,56),(0xb3b6b,26,35),(36162,27,52),(77620,28,52),(47948,30,46),(0x56f40,30,52),(0x1a556,31,35),(20684,32,52),(0x62586,33,52),(0xd9726,34,44),(20718,35,43),(0xf46b3,35,44),(12194,35,45),(0x1087ee,35,46),(0x12f3d1,35,49),(0x220202,35,53),(0x36b35,35,55),(0x20f406,35,56),(0x103c24,36,53),(0xc73f4,37,44),(46400,38,54),(39781,38,55),(36114,40,53),(7941,40,55),(27457,40,56),(0xdd730,44,44),(0xadd7a,45,46),(0xafa20,45,56),(0xad16e,46,48),(0x97610,46,52),(0x1e528,46,53),(0xec3d2,49,50),(0xfa1cd,49,56),(74803,50,50),(0xf4780,52,53),(0x16262c,53,53),(0x1b499d,53,56),(95666,55,55),(0x34370,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1003,![2,25,21,0,-15,7,-15,-40,7,11,-18,15,20]),(565,![1,-3,34,0,1,-27,40,4,-27,8,-13,20,-7]),(69589,![4,-1,-1,0,-2,0,1,-1,0,-2,0,1,-2])]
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
theorem conclusion : AffineWireTree.Solves t225 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N225

namespace W113Vega13.C08.N229
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t229
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t229.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x8465f2a4cc34522c0036,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0x3ab7992e66d0eb795b44,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0xfdf5e6e2dd5a22349aa,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,0xb593e3d1e42b371a6bc,0x1010010000112,[.raw 2 0x1df7fd7 26 0x12c024b364b353231062b012a32231e1e1e1c3c12140e029315]⟩,⟨2,0x3a935ba99ee7fc78610c,0x1010010001211,[.raw 2 0x1df7f75 32 0x12c0203043c366e3573343c32322d012a3c231420141d421940110c0e01dc19]⟩,⟨2,0x60c0672cbe12864c22bc,0x100100111200,[.raw 2 0x37df57f 16 0x1390131012e022308012c0209020606]⟩,⟨2,0x5ff21fca4051a942cc6,0x1010010201110,[.raw 2 0x1df7f57 31 0x13a020196354b34643201c831022b012a062902ac2314201e193c1302de17]⟩,⟨2,0x1fdeac4b235c4033c984,0x100101111200,[.raw 2 0x37dd57f 16 0x1390131012e022302060a012c020904]⟩,⟨2,0x5c4fd381ad8e41ddf0f8,0x1020010101110,[.raw 2 0x1ff7757 26 0x13a021935193419324b31192f4b2c0228032664233c1d01af15]⟩,⟨2,0x12b19fdcf6e47ba96b58,0x110120000110,[.raw 2 0x35dffd7 30 0x12e02193919356431642c0228032601962332190a17320601c80301af17]⟩,⟨2,0x978acd3aade261468590,0x1010020101110,[.raw 2 0x1dff757 24 0x13a02019638193401fa31642e042b052a04266e1901fa11]⟩,⟨2,0x1771bc0304dd66d5c1d2,0x1010020001111,[.raw 2 0x1dfff55 33 0x12c02030423380f360a35143405320f31052e0f2514230220181902130211281b]⟩,⟨2,0x112248564e4161565d0c,0x1000200111100,[.raw 2 0x1fff55f 21 0x139020a370a350532052e0a25061f081d06191e11]⟩,⟨2,0x8c49fdb57a80e105ed6a,0x1000100121100,[.raw 2 0x1fdf75f 19 0x13902053805350a230221021d0219040d0a0f]⟩,⟨2,0x3aeed7b68555b0b41ac,0x1110101200,[.raw 2 0x3f5777f 18 0x1350201340131012c0223020c020602010e]⟩,⟨2,0x49289907ae1abbba158a,0x110120001100,[.raw 2 0x35dff5f 23 0x1380201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x28356aeec44caed5d56,0x110121001100,[.raw 2 0x35ddf5f 29 0x138020604193705340f33142e012b3222021a1e190218021402135017]⟩,⟨2,0x1ef0b04b3cd11d74107c,0x210110000110,[.raw 2 0x3dd7fd7 10 0x12e0201310223020c06]⟩,⟨2,0x44ff18858230cc00ad0,0x110210001100,[.raw 2 0x35f7f5f 17 0x1380205390530021d0419021402120a0d]⟩,⟨2,0x1b471bb681c2a9aef548,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x12f020138020104]⟩,⟨2,0x4dc70c106b6c42b34ca,0x1001201111001,[.raw 2 0x1f7d57d 8 0x12f020304012e02]⟩,⟨2,0x1760e6986052d4f5451e,0x1001010120011,[.raw 2 0x1f777f5 31 0x193705340f33142e012b3222021a1e19021802140213501701340206020306]⟩,⟨2,0x1319320c5fcc93caee3a,0x1001010121011,[.raw 2 0x1f77775 35 0x7d3a143901b4377d3637350a2b1c1a48190e180e170e140e120e1002f71b0134020604]⟩,⟨2,0x105512ca5c74ff2b1124,0x1001010111012,[.raw 2 0x1f77577 33 0x7d3a143901b4377d3637350a2b1c1a48190e180e170e140e120e1002f71b013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t229.length) := [(0x618ce7962e9ab92a155e,3,40),(0x4c6810366138768a3fb2,3,41),(0x3ef7ee762ca3e075d6a8,3,43),(0x149406d81e001c9e1e61c,6,30),(0x62ae4f58df503e3630d6,6,38),(0x36b35296a4ac45212988,13,54),(0x447976932b27511a3bd0,13,57),(0xa7a890b815cf9ba1fee0,14,48),(0x1066ad689d37ae4007422,14,54),(0x1a83610d7c17cee684e4a,14,55),(0x337583b0d7f69d2826a4,17,17),(0x90532112e618e4e16766,17,54),(0x22496e4c070c8a49620cc,17,57),(0xeea1524ffd2dd9addfa4,18,52),(0x3c14f6a6e5ac4d52ecc,20,25),(0x974f2bef70bcf66a25ae,20,45),(0x5efb1422bddda3701974,20,46),(0x535fed508ca1da709df2,20,53),(0xf2fd405dcde7e8e0e822,20,54),(0x18c780c8be7987507c6bc,20,56),(0x7ef1b5e82462a56398e6,21,53),(0x3a0081dcd14787a35384,23,25),(0x8ed5ea42cf73a44bb152,23,56),(0x195ad5199d5382a9e8628,23,58),(0x3760043ed3816a2b3100,25,25),(0xb9ab59746564b8748ab4,25,29),(0xed9226e611f374d16e36,25,39),(0x51627e6950dc0cd4e4e,25,40),(0xc0fd1745792bf32ef26,25,43),(0x13ea7b774ec795cb8ea72,25,47),(0xe74926eee26cad50572e,26,44),(0x6e67a56dbc7864d17be4,26,57),(0x1ab64b152217f6a9d09c,28,56),(0xdf33ecdc4f7a149e4ad4,29,29),(0x9544210339cb644f173c,29,30),(0x1f9b95bdf6b46b7f590c,29,32),(0xf03f7bb1b4c238eac44,29,38),(0x217d801369e9ca7fff7e,29,43),(0xba3dc925e87f0366831e,29,53),(0x1a6ceb9aef7c51fb3c746,29,56),(0x12778857db4d6b547f452,30,44),(0x2130fed23ff432d1356a,31,56),(0x188d23c0c62cbbe09db3e,32,56),(0x50646ccfd1f1b8a8ccfe,33,49),(0xf662acec24c055bf3d26,33,56),(0x207ab7e0821f3397bf78,35,40),(0x927ac418297015c9b88,36,43),(0x22f5d684cd2e01724406,38,53),(0x12c14b6b94262ce64913,38,54),(0x4bb458c42842f57fd6fe,38,58),(0x1d6f18a700cc25803293d,39,53),(0x1b36ba8047f145aaca1,40,43),(0x2fbcd33bb684d9e11062,40,49),(0x20dac588418166dde0b,40,52),(0x26f2e4baa8c4ce05bbd6,40,53),(0x8802018dfc6f92d9707,41,52),(0xa60aaa0271b49426d0,41,58),(0x328ee4e87f92dd3ba532,42,44),(0x14eafa28eeaf866a335c,42,49),(0xea61794cef9bdfba536,42,56),(0x73dd54c50012634ac5f,43,55),(0x4398e4a7d14f9a04a6b3,43,56),(0x55d073d28245e791b74,43,57),(0x406bb2e789564f7d003a,43,58),(0x4a672ef8e4a549b568418,45,57),(0x902c9c6f5c0ee148cff5,50,53),(0x8083f1a91f5dba0a8c42,52,54),(0x1be820aad522a1f431760,54,57)]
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
theorem conclusion : AffineWireTree.Solves t229 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N229

namespace W113Vega13.C08.N230
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t230
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t230.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xb0f010eb153c33f5c,0x100100111200,[.raw 2 0x37df57f 21 0x13a023901380136012d0223020d012c0209020606]⟩,⟨2,0xa56f08bd1ec74108c,0x10210101110,[.raw 2 0x3df7757 8 0x12702013a020c04]⟩,⟨2,0x60b3b535bbc51831c,0x100100110200,[.raw 2 0x37df5ff 18 0x13a0139012e022308012c02090206020308]⟩,⟨2,0xb6de7be07ebee2846,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0xe233a745a1610825a,0x1010210101110,[.raw 2 0x1df7757 19 0x52c0a2402200219041402100a030f0f013a02]⟩,⟨2,0x4089d44564458b29a,0x110120000110,[.raw 2 0x35dffd7 30 0x12e02193919356431642c0228032601962332190a17320601c80301af17]⟩,⟨2,0x5b3d48f93e865a9ee,0x100101110200,[.raw 2 0x37dd5ff 18 0x13a0139012e022302060a012c0209020306]⟩,⟨2,0x3bcc234b25ffb6732,0x1101001210001,[.raw 2 0x177ddfd 10 0x13a0223020c06012702]⟩,⟨2,0x154716df807d53608,0x111211000011,[.raw 2 0x3575ff5 21 0xa370a350532052e0a25061f081d06191e11013902]⟩,⟨2,0x44537d5f7cbb81dec,0x1000100121100,[.raw 2 0x1fdf75f 19 0x13902053805350a230221021d0219040d0a0f]⟩,⟨2,0x185ea1ec18689c6b8,0x1101201010001,[.raw 2 0x177ddfd 8 0x13a020c04012702]⟩,⟨2,0x3ec128cb552804bce,0x1001021110001,[.raw 2 0x1f7d5fd 28 0x193a19391935193232314b2c0228032664233c190196150138020104]⟩,⟨2,0x17f8d37a2c1a2daba,0x1110001010211,[.raw 2 0x15fddf5 18 0x1340131012c0223020c020602010e013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t230.length) := [(0x7b3925834023b7ca94,1,46),(0x40aec312c48e6eabf0,3,16),(0xf38160a94608cc5c4,3,24),(0xfb10152110d84d71c,3,26),(0x71786366a51e842390,3,30),(0xafac236616c0c3a3a,3,40),(0x707592a91b3846a36,3,41),(0x62dfa5b99bc2fdf72,3,42),(0x65e10ff592b5b5c94,3,43),(0x24208931e0eee33478,6,20),(0x2ae976d6a0677ac718,6,30),(0x14b863d79365418b14,6,32),(0x3ca4e1d9a17229ee,14,54),(0x549eb8f10343f4d56,14,55),(0x4f7aa2f785595aa80,15,57),(0x2b818c59a907c761c0,16,44),(0x1d90a866d5ab4339b8,16,52),(0x46c2466f68d7aa9ca,16,57),(0xcb6ee6fed1076be1a,17,54),(0x16b5c06e38a98474d4,17,57),(0x6ad6984a689d17834,18,57),(0x1b26e01c3ebae7239a,20,46),(0x25c58acc702816a2b2,20,53),(0xbc18b4bf1b288520a,20,54),(0x1265121273672aa366,22,44),(0x2976b94e793ca17ef0,24,35),(0xb0450d79993a0bb26,24,57),(0x18b01663c2ee3f23b8,25,25),(0x1ceb9af1167b59cce4,25,29),(0x9c598ecfbce498d5a0,25,35),(0x4b68f9097819e55a40,25,36),(0x3ba29b54e8d2ec8f7c,25,39),(0xbab638f9a38c5542,25,40),(0xbcafded1b0c08300c,25,44),(0x6a135ffe91c21fad8,25,52),(0x3bde7f0a551a85f4a4,25,56),(0x378f9b5be74356994a,25,57),(0x187d0d4ebcbad4838,26,57),(0x779846964bff6ce64,29,29),(0x1fa02b8bbfd05f57c,29,43),(0x469b29465a97a6eb2,29,52),(0x5ceabc01198ac6e96,29,53),(0x1d074b25f96738d254,29,56),(0x66d24df5c64681da6,29,58),(0x20494c03aae5767368,30,44),(0x120f0321ac80d8c288,31,35),(0x6f0a7bd6d2e7c6878,32,52),(0xdc0f6f156c66fafbc,32,56),(0x58b186f897d1a3c44,35,43),(0x71dca35479fbd5af3c,35,46),(0x7141cbbd73b26d3a0a,35,49),(0x38abefaed729d4705a,35,56),(0xcbc45237e2b479a66,35,57),(0x9d7f24f9554141f18c,35,58),(0xb0438d235fe6bacbfc,36,52),(0x191822530a485f9b70,36,53),(0xc4a45268dd7f8715,38,54),(0x7ee0fbec33459e36f1,39,56),(0x705e549e299fc05f,40,49),(0x20e5d9193a977dfad,40,52),(0x2620f1bdd93e58d2d,40,53),(0x33d39f7da6b2f5a37,42,44),(0x4a598720c176297,43,43),(0x5b29b416e8ad79c6c,43,56),(0x3ca39b2cece490edd,43,57),(0x11e482d2b48d1de57e,44,45),(0x1fbc94d9d9cb5c469,44,53),(0x1aaa9755f3cf81cb6,44,54),(0x5ac66e9b92ba0f5d1b,44,55),(0x2370ad9891c6a6e14f,45,57),(0x1d945a2a3f0790d5e5,46,54),(0x4893f4d40257029a64,49,55),(0x18f3807f7270df419,50,50),(0x1bd0617ec6aefba80b,50,53),(0x9f61d2ab1df93718d8,50,58),(0x8b37ceac7b228b8fe,52,52),(0x4171cfb3173a4a629e,52,54),(0x1cc82c734c36e0da42,52,56),(0x762cfca27e43d628c,55,57)]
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
theorem conclusion : AffineWireTree.Solves t230 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N230

namespace W113Vega13.C08.N232
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t232.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,55931,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,0x3fd8c,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,50303,0x1000120111100,[.raw 2 0x1fdf55f 23 0x5380534052c14240a2304190418021114030f13013902]⟩,⟨2,83067,0x110210001110,[.raw 2 0x35f7f57 8 0x138020104012f02]⟩,⟨2,0x26a9e,0x110101021100,[.raw 2 0x35ddf5f 31 0x1340206020306193705340f33142e012b3222021a1e190218021402135017]⟩,⟨2,0x3ddd2,0x1010210100110,[.raw 2 0x1df77d7 27 0xa3a05350a34052e0a2c05250a240a220619021402101917013102]⟩,⟨2,7167,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13302013902]⟩,⟨2,47567,0x1001010110012,[.raw 2 0x1f775f7 29 0x193705340f33142e012b3222021a1e1902180214021350170132020304]⟩,⟨2,68257,0x1001010120011,[.raw 2 0x1f777f5 31 0x193705340f33142e012b3222021a1e19021802140213501701340206020306]⟩,⟨2,14432,0x1110001010211,[.raw 2 0x15fddf5 18 0x1340131012c0223020c020602010e013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t232.length) := [(1385,0,0),(4383,0,1),(4007,0,2),(3999,0,3),(4340,0,4),(3777,0,5),(3710,0,6),(4169,0,7),(3804,0,8),(3889,0,9),(3863,0,10),(3951,0,11),(4610,0,12),(1946,1,1),(4246,1,2),(3884,1,3),(3053,1,4),(3938,1,5),(3423,1,6),(2986,1,7),(3937,1,8),(4318,1,9),(3656,1,10),(4200,1,11),(3817,1,12),(0x42ef3f,1,55),(0x2c2629,1,58),(2196,2,2),(3921,2,3),(3127,2,4),(3921,2,5),(3733,2,6),(3002,2,7),(3852,2,8),(4604,2,9),(3936,2,10),(3952,2,11),(3667,2,12),(2064,3,3),(3713,3,4),(3715,3,5),(3792,3,6),(3465,3,7),(3734,3,8),(3874,3,9),(3918,3,10),(4086,3,11),(3980,3,12),(0x7df85,3,29),(0x416c9,3,34),(0x405cba,3,35),(0x57105d,3,44),(0x15fdf0,3,50),(0x255dce,3,52),(0x22ceb9,3,53),(0x247acb,3,55),(0x48ae36,3,56),(0x4d667,3,58),(2242,4,4),(3645,4,5),(3838,4,6),(4587,4,7),(3648,4,8),(3173,4,9),(3647,4,10),(3585,4,11),(3492,4,12),(1938,5,5),(4160,5,6),(3778,5,7),(3866,5,8),(3814,5,9),(4035,5,10),(3784,5,11),(3645,5,12),(1274,6,6),(3877,6,7),(4181,6,8),(3811,6,9),(2959,6,10),(4203,6,11),(4996,6,12),(0xfca4b,6,53),(0x4d254b,6,55),(0x31ad17,6,58),(2466,7,7),(3777,7,8),(3106,7,9),(3562,7,10),(3308,7,11),(3365,7,12),(0xc17ae,7,35),(1934,8,8),(3825,8,9),(4010,8,10),(3789,8,11),(3646,8,12),(2423,9,9),(4168,9,10),(3674,9,11),(3109,9,12),(1693,10,10),(3986,10,11),(4459,10,12),(2143,11,11),(3981,11,12),(0x46f4d,11,35),(1620,12,12),(0x31c6da,12,35),(0x1ef21,12,46),(0x335b77,12,53),(82729,13,35),(0x40f94,13,44),(27924,13,53),(13436,14,44),(0x3afb8,14,52),(0xa5f5a,16,44),(0xe90c8,17,35),(0x24425,17,46),(0x6277a,17,52),(24348,17,53),(0xc4d02,17,58),(0x37cf9,20,44),(69954,25,25),(0x63f06,25,35),(0x72482,25,44),(0x46056,25,46),(0x9ba7a,25,53),(0x3331e,25,56),(0x110b38,25,58),(0x22b51,26,35),(19671,29,49),(0xe3f7a,29,56),(0x1e8ee,30,44),(26220,31,52),(0x2d551,33,52),(0x1b14a1,35,46),(0x122957,35,49),(0x90330,35,55),(0x4ee7de,35,56),(3449,38,44),(11511,38,56),(23322,40,56),(7921,43,57),(0xb5ab8,44,44),(0x1f946a,44,46),(0x1f3a7e,44,56),(0xabf9a,46,46),(0x4bf33,46,51),(0x33ff7,48,52),(0x1e5890,49,52),(0xb32bd,49,55),(0xbe433,49,56),(0x8321d,49,58),(0x39a57,50,52),(0x105bec,50,57),(0xeea5d,51,56),(76291,52,55),(0x14288e,52,56),(0x38811,52,57),(0x17f1ac,52,58),(0x10857f,53,54),(0x403ab,53,55),(0x356d3e,53,56),(0x334d18,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(224,![1,17,3,-9,-18,13,-26,-10,13,-8,-38,40,31]),(1339,![40,-14,-8,0,-13,3,17,-13,3,-23,4,-9,-32]),(721,![4,18,26,5,-21,-5,-4,-26,-5,40,10,1,-21]),(598,![24,0,-2,32,-3,-11,-12,-34,-11,-14,-3,40,36]),(1581,![40,-19,-3,0,-17,-6,-9,-16,-6,8,-3,9,-18]),(971,![0,10,4,0,0,-10,40,0,-10,4,30,-15,-35]),(439,![9,-18,-22,-3,37,-14,-12,40,-14,-7,-13,-12,-20])]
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
theorem conclusion : AffineWireTree.Solves t232 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N232

namespace W113Vega13.C08.N234
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t234
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t234.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x708c6779d839bb270,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,0x11652a745f68402f68,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0x11877bae6cf54f77c8,0x1010010000211,[.raw 2 0x1df7ff5 23 0x12c02053919361935012b0c20021b021a0e11080e3c13]⟩,⟨2,0x86a76a0f5c9ef25b0,0x1010010001211,[.raw 2 0x1df7f75 34 0x12c020304193a0a39193655355a343c30012a3c2314200a1d2e193011080e01aa1b]⟩,⟨2,0x39453d7eef869b2c0,0x110120001110,[.raw 2 0x35dff57 14 0x138020104013b013a012f020608]⟩,⟨2,0x415a72fdccf541158,0x110121001110,[.raw 2 0x35ddf57 14 0x1380206020106013b013a012f06]⟩,⟨2,0x5af768f4e81244728,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013302]⟩,⟨2,0x1fa67808a501995c54,0x1020010101110,[.raw 2 0x1ff7757 26 0x13b021935193419324b31192f4b2c0228032664233c1d01af15]⟩,⟨2,0x21087a29e265267a4,0x1010020101110,[.raw 2 0x1dff757 36 0x13b0202f73a029332058a31058a2e042b04290f26281f281b028419019617281108e519]⟩,⟨2,0x2f559e63301d9bbd0,0x10010100112,[.raw 2 0x3df77d7 30 0x28351e32192d412c012b37271e2401aa230a22101d0c1978170131020c04]⟩,⟨2,0xe8738f635ae48ca08,0x110210001110,[.raw 2 0x35f7f57 8 0x138020104012f02]⟩,⟨2,0x496ecdfac1d46d288,0x110101000112,[.raw 2 0x35ddfd7 12 0x13002013b013a012f020308]⟩,⟨2,0x506460fe66beb7a50,0x210110000110,[.raw 2 0x3dd7fd7 10 0x12e0201310223020c06]⟩,⟨2,0xc4d5f46adea7f80e0,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13302013902]⟩,⟨2,0x6fd7ba72f7798db18,0x1001010210001,[.raw 2 0x1f77dfd 14 0x13b013a012f06013b0136013206]⟩,⟨2,0xa388214479f12da8,0x1201010010001,[.raw 2 0x1f77dfd 12 0x13a020c04013b0136013206]⟩,⟨2,0x4e8c93e695d66a718,0x1001010111002,[.raw 2 0x1f7757f 12 0x13b013a012f020308013002]⟩,⟨2,0x70318ef4c4f4bc460,0x1001010120001,[.raw 2 0x1f777fd 16 0x13b013a012f06013402060203020108]⟩,⟨2,0x138c542abd9644d00,0x1001010121001,[.raw 2 0x1f7777d 16 0x13b013a012f02030801340206020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t234.length) := [(0x106b04d5e0ff01c9e0,3,38),(0x131fcbe967dcec134c,3,40),(0x1204d49a9cd7a5588,3,41),(0xdf0abf4aa424f0f70,3,43),(0x1248e3ba450bee2908,6,38),(0x2395999650223336e0,12,33),(0x26135f5d25561d080,12,43),(0x1ebfc3159802b0585a,13,44),(0x2c9ca1c38f0cdddf0,14,14),(0x26f56abbd9ea1bf470,14,54),(0x1c8215039a24fa9950,17,17),(0x58e960f9935fe0efae,17,44),(0x255dd69d568ff23bb8,17,46),(0x11d3dd4870a1604330,17,52),(0x8e6a237a93c0cff6a8,17,54),(0x1822a8d097bd214ba8,17,55),(0x18eb9b5500c6480f74,18,44),(0xaeefa94448ef0b918,18,58),(0x3485e147308c1c98d8,19,44),(0x12ee6163b8efe2815a,20,44),(0x1e18b0e9cb088cf38,20,46),(0xec87800ace4fc39e8,20,52),(0x2ffe3223d39ec86e0,20,53),(0x17f8783c60c9ab29f0,20,54),(0x17010d0f273b19f578,21,56),(0x8e61d9030ade0c98,22,56),(0x3104df704b245bcb98,22,58),(0x174d96bbdfe9a5afde,23,44),(0x2b379960185ef7d910,23,53),(0x9fb4c9161350c6308,24,52),(0x10b6f45afb39552030,25,25),(0x436db1d67f4e41aad0,25,29),(0x5eb03fc48d1b4100,25,40),(0xf35ee0436cf4d6a8,25,43),(0x9c28d3a7232353788,25,50),(0x2903e7bff49b96a6b8,25,53),(0x3fbeda4f2c0d092732,26,44),(0x9494c985efef7ece0,26,52),(0x70b846566e5d68f768,26,59),(0x25cf868e24f2450738,27,44),(0x2c3c79bd07f6697efc,27,59),(0x3baf7555794b1e4540,29,33),(0x294878f891cb7f388,29,38),(0x5e3a75d01b31d4b568,29,52),(0x66a0e9f9e056ca60d0,29,53),(0x325bc6d1f9c2446e88,29,56),(0x70311f0afafae9a960,29,57),(0x18deb292cb49b56458,29,58),(0x67acfa695c74c50,30,50),(0x47a0d5916079b01b38,30,59),(0x46bc4747cdec5829aa,31,44),(0x24cfce7116ca73f7e8,33,56),(0x3767b4202f9b56278,35,40),(0x25ad7f6bd4e37b14,38,43),(0x114174e444e12493d,38,44),(0x9562640f8f2d71228,38,53),(0xe3b4956ab8e37b202,38,59),(0xafdba0925bac184a4,39,53),(0x8f2ab76fb66695c,40,43),(0x48990c85c3513d742,40,49),(0x1c31f7b8ed28bc4b2,41,59),(0x4cb0ca6010c3ba8dc,42,59),(0x5d7f24ac88d0fdd84,43,56),(0x59450be71930f4b52,43,59),(0xa833cced4f576d730,44,54),(0x2f95801245a7a41403,44,55),(0x10fc4243e33dee468,46,48),(0x236be8794f169e920,47,58),(0x47d23ff0986ec2ebf0,48,56),(0x2c6ecdba0549bc0c20,51,52),(0x21bbcf181ab83bcfa8,52,54),(0xa62c7af49b99ae4c24,53,56),(0xc0844fbb34aa09478,57,57)]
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
theorem conclusion : AffineWireTree.Solves t234 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N234

namespace W113Vega13.C08.N235
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t235
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t235.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2d4f5,0x10210101110,[.raw 2 0x3df7757 8 0x12702013b020c04]⟩,⟨2,0x3170d,0x1010210101110,[.raw 2 0x1df7757 19 0x52c0a2402200219041402100a030f0f013b02]⟩,⟨2,0x1a81a,0x1101021010001,[.raw 2 0x177ddfd 10 0x13a020c020606012702]⟩,⟨2,0x4c2ff,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,13522,0x112011000011,[.raw 2 0x35f5ff5 6 0x13902013302]⟩,⟨2,42302,0x110101020100,[.raw 2 0x35ddfdf 31 0x1340206040f37053605350533012b0a230a190218021404101e030a012319]⟩,⟨2,9620,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13302013902]⟩,⟨2,531,0x1001010100211,[.raw 2 0x1f777f5 27 0xa3b053714351e2c1e230219041304111401191301340206020306]⟩,⟨2,45174,0x1001010120011,[.raw 2 0x1f777f5 37 0x413a323723341e330f2c042b018222081a6a1922140e1314103c0102bb1b01340206020306]⟩,⟨2,40160,0x1001011101211,[.raw 2 0x1f75775 23 0xa350a30052c0a2306190211020e0a0c28030f13013402]⟩,⟨2,39959,0x1010010001211,[.raw 2 0x1df7f75 34 0x12c0203040a3b143a1e36503555343230012a3c231420081d2a1928110c0e01a01b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t235.length) := [(5678,0,0),(10315,0,1),(9949,0,2),(10348,0,3),(10243,0,4),(11023,0,5),(10381,0,6),(10052,0,7),(9873,0,8),(9597,0,9),(9864,0,10),(10884,0,11),(10668,0,12),(5817,1,1),(10582,1,2),(10390,1,3),(10528,1,4),(9454,1,5),(11282,1,6),(9756,1,7),(10749,1,8),(10891,1,9),(11017,1,10),(10644,1,11),(10166,1,12),(0xdf469,1,20),(0x34129d,1,35),(0xda66f,1,56),(5517,2,2),(10420,2,3),(10156,2,4),(10531,2,5),(10506,2,6),(9968,2,7),(10276,2,8),(10731,2,9),(10393,2,10),(10708,2,11),(10832,2,12),(5197,3,3),(10393,3,4),(10406,3,5),(10397,3,6),(10389,3,7),(10417,3,8),(10388,3,9),(10431,3,10),(10420,3,11),(10401,3,12),(0x64578,3,21),(0x1c403,3,23),(0x25c3c6,3,25),(0x50bc2,3,31),(0x2d825,3,38),(0xb83d6,3,39),(51370,3,40),(70660,3,41),(0x1fbd26,3,55),(0x5b8a87,3,56),(0x1865bb,3,58),(5414,4,4),(8920,4,5),(10682,4,6),(10889,4,7),(11160,4,8),(11188,4,9),(11313,4,10),(9681,4,11),(9501,4,12),(5902,5,5),(10144,5,6),(10129,5,7),(9375,5,8),(9468,5,9),(9972,5,10),(11894,5,11),(10581,5,12),(0x39f341,6,6),(9903,6,7),(10496,6,8),(10414,6,9),(10415,6,10),(10489,6,11),(10605,6,12),(0x1b035a,6,20),(0x125086,6,29),(0x3d96ca,6,35),(0x43cdf,6,39),(0x3d1bfc,6,52),(0x6d4f7,6,54),(0x4e11c,6,57),(5742,7,7),(10862,7,8),(10591,7,9),(10507,7,10),(9361,7,11),(9842,7,12),(5590,8,8),(11095,8,9),(10889,8,10),(9378,8,11),(9968,8,12),(5686,9,9),(10768,9,10),(9334,9,11),(10391,9,12),(5203,10,10),(9537,10,11),(10547,10,12),(0x1c01b,10,53),(5926,11,11),(11381,11,12),(5239,12,12),(0xf699f,12,52),(0x75965,12,54),(0x9b461,13,44),(87129,15,44),(0x58d07,16,44),(0xeae6e,17,35),(0x32cf3,20,25),(0x5e775,20,52),(0x3e11c,20,53),(3604,20,54),(37956,20,58),(18953,24,44),(6159,25,25),(0x1ef630,25,35),(5114,25,38),(0xaeda1,25,44),(0x94393,25,53),(33135,25,56),(0x4ea5d,25,57),(52089,26,44),(0x65cca,29,56),(0xf8075,29,58),(0x5944c,30,44),(0x58161,31,44),(0x53837,32,56),(0x38250,32,57),(0x4d5bc,32,58),(0x17c4cb,35,46),(0x32ac7e,35,49),(37937,35,52),(0x4e18c,35,53),(0x41f719,35,56),(0x25c00d,35,58),(0x70eb3,36,49),(0x3e470,36,57),(0xc6e53,36,58),(0x6689e,37,53),(13143,37,54),(0x284f27,39,44),(54662,39,53),(16626,43,56),(388,43,57),(0x43d81,44,45),(0x15ce97,44,55),(0x1c550c,44,58),(0x8ca17,47,58),(0x134299,51,56),(0x85200,53,55),(0x1a3e24,53,56),(1230,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(40,![2,15,24,0,-26,25,10,-35,-21,-8,-11,40,25]),(1076,![34,30,-17,0,-1,-40,35,-24,9,-1,25,20,-25]),(1438,![40,-35,-8,0,-15,-3,-3,-11,-8,-5,-3,11,-6]),(0x214ca,![1,-1,-1,0,2,2,4,2,-3,0,-3,-3,3]),(759,![26,-20,-16,0,-23,40,-8,1,-26,-40,-18,31,2]),(1521,![5,-4,19,0,15,-10,7,-40,-20,6,4,21,34]),(1124,![38,-9,-12,0,-27,-40,26,-12,4,7,34,29,-40])]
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
theorem conclusion : AffineWireTree.Solves t235 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N235

namespace W113Vega13.C08.N240
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t240.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4e0cb7f725fc582e58d5364,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0x1e9740db3bd17a50bbbfa0c,0x1010010000112,[.raw 2 0x1df7fd7 39 0x12c024b3b02c53601fa3504bf31172b0d2a02de2301a01e01be1c3c1a1e190284121e110cd91b]⟩,⟨2,0x423da9b019c0436ab732be,0x1010010000211,[.raw 2 0x1df7ff5 33 0x12c02058a3604f1351a2b01260284200a1e0a1c141b141a02981101fa0e0ac617]⟩,⟨2,0x1beaee28df4b9b08fff5472,0x110210001110,[.raw 2 0x35f7f57 10 0x13c0131012e06012f02]⟩,⟨2,0xdfc9b9fc26403f8a572dba,0x210110000110,[.raw 2 0x3dd7fd7 10 0x12e0201310223020c06]⟩,⟨2,0x2dcb01e59edb433d36e6eaa,0x1020010101110,[.raw 2 0x1ff7757 32 0x13c02323b6438323532344b326431322c012b052806266e1d0a16320a02f71b]⟩,⟨2,0x28e57a5cd5768d5952896a6,0x1010010201110,[.raw 2 0x1df7f57 19 0x13c02053b05350220021d0219021302120a0f]⟩,⟨2,0x1ac9f962b2210b59d54f3e,0x1001021011011,[.raw 2 0x1f7dd75 31 0x13902463b5a354134282e012a02292825782401a0230c2002190c1001c819]⟩,⟨2,0x11afb500bac9037cc6ea130,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x12f02013c0131012e06]⟩,⟨2,0x26d673326ed8784253e2dfe,0x110100120100,[.raw 2 0x35df7df 23 0x5d5340b2a042907842201dc20281a461907e80f013902]⟩,⟨2,0x91ee1ee136a4bf052c668c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13302012d020604]⟩,⟨2,0x743ccf6cf1e222382071ec,0x1001010120011,[.raw 2 0x1f777f5 31 0x193705340f33142e012b3222021a1e190218021402135017013a0134013106]⟩,⟨2,0x522fb9017165973cc4ab9c,0x1001010111200,[.raw 2 0x1f7757f 14 0x139013501340223020c0a013002]⟩,⟨2,0xa4bf0c5c708bfc2bc85166,0x1001011011012,[.raw 2 0x1f75d77 8 0x139020132022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t240.length) := [(0xb120512067d86547229100,3,38),(0x2b71de8b731965d6606033e,3,40),(0x5646a0bf8ec8ca4f71d1972,13,44),(0xbc1ce7aa477128feebcbfc,13,53),(0x879d35654f98f540cfd5b9e,16,44),(0x37c4e21f67163ad47a1419c,17,17),(0x8475948750626333a51ab30,17,46),(0x4502a0cc6094d2df33a28d4,17,52),(0xe18c85ab4dbf8ddc98bffe,17,54),(0x3e09033dfe8af6a47da8cda,17,55),(0xde81f5c4dcf0aa06904c3c2,17,56),(0x10c5ac6c7e00336df59ed3c,19,52),(0x3d2d1085a0ac85cee70303c,20,35),(0x9803ef8f1a58f70ec3465b2,20,46),(0x43de8c938854c02139cb694,20,59),(0x259356d9ac2871ca7c75f96,21,52),(0x2e6b5de1e96322c90caca1c,21,53),(0x19471e753578e6eda5439d8,22,60),(0x91b12fba4fe9aec86aa384,25,25),(0x2458e75738c4e23544e9e84,25,29),(0x3727136e83eb523e65861ec,25,36),(0x3207ae3d20b625435db57a,25,43),(0x584e1941707c24600425244,25,44),(0x46175f0a3168e267808036,25,50),(0x5a0d8ef1d401a429e6884e2,25,53),(0x1ec4b5e883aad429485780a,25,57),(0x9405295e5f3fe554a5f7306,26,44),(0x426096bb823dc6db3e77f5c,26,60),(0x21b2a79d91699e6c3674536,27,60),(0x56643bc99ddcb84629223a0,28,52),(0x264e6f7c1f41e05bbb02770,28,59),(0x4ce5fe7df12f5abd24f1af4,29,29),(0x194b8677221fe42a5e7494,29,38),(0xb3ae70b0ddbc91067583f74,29,52),(0xb3cb1f63d0ce022c2e768d8,29,53),(0xad5e2804dbd95c723f41e6e,29,57),(0xf1a75fcebe111f989611612,29,58),(0xbeba3bc00c8fe1886b5edd0,29,59),(0x8707896992e627a7a7ed7e4,30,44),(0x119264b61a0b60ec9e512b4,30,50),(0x13b8e1909ad3cc52a2187ea,30,53),(0x1113539418ba83b7994c38e,30,57),(0x4fae4bdfe9a3a41367cfc8a,30,58),(0xebb8ccd048781a80f38fac,31,57),(0x20d0f874d1a3bd00b7b1154,32,58),(0x526e5d42d0495344770b264,33,46),(0x4417d76e3be9e8864fd8952,33,52),(0x1e58f8a24473d4f9f4fdb32,33,55),(0x4973bc65e17289271b8698,36,36),(0xf32e557b7044687df793d66,37,56),(0x1070bc9863438745a40f91a,38,52),(0x19405120be2bc0f5601e686,38,53),(0x3214afdda848d64964600b,38,56),(0xa736c8a985898d11c37640,38,57),(0x578b2362d98f7d6e0aa579,38,58),(0x212337ec3fbd8a8eefe719a,38,60),(0x79e6e48d5d23cf9e6dcceb9,39,53),(0x9d3a507febcc57a3126c,40,43),(0x11dab302602e8cdd6a7c481,40,49),(0x8ec17333735b7af751437f,40,53),(0x76b2581bae1c586d53255,40,59),(0x1077c4aec1af7509274076,41,44),(0x193e9fadf04ff622da31d0,42,52),(0x2196ea0238b1f59ca852dd,42,60),(0x43db18ee5d5658c216a8c3,43,53),(0x5745ccbc24d2e5921fdff2,43,59),(0xfcc6cd93744ae50912eee3,43,60),(0x4419695a1c9cc4429678ab,44,54),(0x7ca361db66177674aba193e,45,55),(0x2d8b4db3a7aff2436112059,48,55),(0x14cf38095bee726eef31ae5d,50,59),(0xb92c413ecabdee6d9c594c,53,57),(0x49b3a272e1b24ffa092fa36,53,58),(0x1bd922f01e1425c5d03b916,55,55),(0xf5c02e497e5d57bd3de9361,55,56),(0xabd3a10737198078b43955,57,57),(0x4477c9d1fff493f42118920,58,58),(0x4e833d94007ddce0305dfc,58,59)]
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
theorem conclusion : AffineWireTree.Solves t240 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N240

namespace W113Vega13.C08.N241
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t241.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2f913b4cc1a0dc,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0x3f55f00fa0844,0x10210101110,[.raw 2 0x3df7757 8 0x12702013c020c04]⟩,⟨2,0xfcc18bcd55224,0x1010010000211,[.raw 2 0x1df7ff5 33 0x12c02058a3604f1351a2b01260284200a1e0a1c141b141a02981101fa0e0ac617]⟩,⟨2,0x4307adf36ed20,0x110120100100,[.raw 2 0x35df7df 31 0x463b5a354134282e012a02292825782401a0230c2002190c1001c819013902]⟩,⟨2,0x1c40eb3dad27c0,0x1010210101110,[.raw 2 0x1df7757 30 0x5a33a1b2b012a012909e22414210a180a170492140298100fd015013c02]⟩,⟨2,0x10df6156536d40,0x1101001210001,[.raw 2 0x177ddfd 10 0x13c0223020c06012702]⟩,⟨2,0xc406bec62c62c,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702013c0223020c06]⟩,⟨2,0x4d21d93f3987c,0x1001021011011,[.raw 2 0x1f7dd75 31 0x13902463b5a354134282e012a02292825782401a0230c2002190c1001c819]⟩,⟨2,0x7b5aaa55ce034,0x1201001110001,[.raw 2 0x1f7d5fd 12 0x13c0223020c06012e020304]⟩,⟨2,0x6e86de4dfe7d8,0x1101201010001,[.raw 2 0x177ddfd 8 0x13c020c04012702]⟩,⟨2,0x213022144a09d0,0x110100120100,[.raw 2 0x35df7df 23 0x5d5340b2a042907842201dc20281a461907e80f013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t241.length) := [(0x83ae45f6def544,1,46),(0xa4aaed3c3eb448,3,25),(0xa682e3c36434,3,37),(0x21726b380a1f0,3,38),(0x15bce28eafdc0c,3,40),(0x25ec8b3a1f57e1c,3,46),(0x4d2bb941a12ef8,3,55),(0x655af1eecf87f8,3,59),(0x9c66dadf0324c0,12,54),(0x11415f1896b5ff8,12,56),(0x3e8af2ad7f710,13,58),(0x31cffb90807180,14,56),(0x7320c87e64804,14,58),(0x117352399f76f2,15,44),(0x68cac41ec46920,16,44),(0x190f9072a0f160,17,17),(0x4dbfcf77a4e008,17,35),(0xa39fc56a9f254,20,46),(0x8d5d675c0af754,20,52),(0x3c2f234a394b48,20,53),(0x1e3d3cb4be1684,20,58),(0x15eb079965cc68,22,46),(0xadedfafd1d53a,24,44),(0x90baf861deee8,25,25),(0xedafbf000be8,25,29),(0x3b54badf119e8,25,39),(0x2c3cb3ff3fc74,25,43),(0x341522a4c2f5be,25,44),(0x6163c0d4d2d854,25,53),(0x2acdc8796ea3d6,26,44),(0x7bb2028f01d00,27,52),(0x27ad901f6e0550,29,29),(0x3def350e67b5c2,29,52),(0x695a0f3f38f358,29,53),(0x2874f83eedbc18,29,57),(0xa1ef6fe725ca54,29,58),(0x446d71ea4156b4,29,59),(0x47facb771cbfbc,29,60),(0x123b7b2b4983a8,30,52),(0xea7d08bd81398,31,35),(0x22f0feba94b728,31,52),(0x312eeb263d615e,33,52),(0xd33207dc8707f0,35,57),(0x9045996cd85a3c,35,59),(0x3a697a2e4915dc,37,53),(0x4e2329bcbcbd4c,37,56),(0xb1619269e98a9,38,52),(0x155e9ab1b7612c,39,52),(0x2c8a2bb422d3fa,39,57),(0x26d179114eef6c,39,59),(0x465f0a4ff377e,40,53),(0x47b1103817ce6,40,57),(0x7f9fa60ebede0,41,44),(0x11e8f88ac8b2f,43,44),(0x1f1cafa661724,43,59),(0x2b68ad41d4549a,44,46),(0xb44f3c79e25db,44,53),(0x219700af2f0fc2,44,54),(0x12d92825476730b,44,55),(0x126c5e28f7ac47,44,59),(0x6db4975c1d8745,45,52),(0x3e2c215d9609e,46,48),(0xacbe7dba4f59e,46,51),(0xe375b138ee348,46,52),(0xbab9a80f69b686,46,56),(0xcb800e3b363c70,46,58),(0x5af352f46a00,48,55),(0xde582040bb154c,49,55),(0x179a6e18e123fe,50,50),(0x335baab9e5d7d6,50,55),(0x11bbc544e7e731a,50,59),(0x7c6c91cc2a5f07,52,53),(0x2406c321182a59,52,57),(0x36beb428687226,52,58),(0x603b2d94c9540c,53,53),(0x451a18bc62f852,53,55),(0x1797ffeb3b2a816,53,58),(0x1ed85808c72336,55,57),(0x20a69d45257390,56,60),(0x11698d3e5c8436c,57,58),(0xa56a27e0cb75a6,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t241 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N241

namespace W113Vega13.C08.N242
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t242
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t242.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x30105,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,77729,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,62361,0x1010010000211,[.raw 2 0x1df7ff5 33 0x12c02058a3604f1351a2b01260284200a1e0a1c141b141a02981101fa0e0ac617]⟩,⟨2,6467,0x110120100100,[.raw 2 0x35df7df 17 0x1350134012d012502240223020d013902]⟩,⟨2,0x242d3,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,16944,0x1001021111001,[.raw 2 0x1f7d57d 19 0x19391935012b01283223320c3206320f012e02]⟩,⟨2,9876,0x101101111200,[.raw 2 0x375d57f 33 0x58a3604f1351a2b01260284200a1e0a1c141b141a02981101fa0e0ac617012c02]⟩,⟨2,0x3ddd3,0x1010210100110,[.raw 2 0x1df77d7 31 0x3c3b1e3537340a2e5a2c012a14271e25502450230a1904140810781b013102]⟩,⟨2,0x19e2c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13302012d020604]⟩,⟨2,36653,0x1001021011011,[.raw 2 0x1f7dd75 17 0x1390201350134012d012502240223020d]⟩,⟨2,85500,0x110100120100,[.raw 2 0x35df7df 23 0x5d5340b2a042907842201dc20281a461907e80f013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t242.length) := [(10058,0,0),(20054,0,1),(19950,0,2),(20075,0,3),(20115,0,4),(20007,0,5),(20217,0,6),(20117,0,7),(19986,0,8),(20198,0,9),(20272,0,10),(19927,0,11),(19900,0,12),(10099,1,1),(20338,1,2),(19937,1,3),(19799,1,4),(19993,1,5),(20129,1,6),(19849,1,7),(19956,1,8),(20370,1,9),(19926,1,10),(20367,1,11),(20304,1,12),(10376,2,2),(19879,2,3),(19631,2,4),(20230,2,5),(19601,2,6),(19493,2,7),(20229,2,8),(20068,2,9),(19052,2,10),(20979,2,11),(20992,2,12),(10082,3,3),(20164,3,4),(20008,3,5),(20272,3,6),(20312,3,7),(19999,3,8),(20107,3,9),(20499,3,10),(19756,3,11),(19711,3,12),(0x44dd24,3,46),(0xe9389,3,50),(0xe4f19,3,55),(10174,4,4),(19870,4,5),(20454,4,6),(20494,4,7),(19921,4,8),(20215,4,9),(20975,4,10),(19432,4,11),(19287,4,12),(9957,5,5),(20341,5,6),(20042,5,7),(19922,5,8),(20527,5,9),(20363,5,10),(20065,5,11),(19924,5,12),(9858,6,6),(20346,6,7),(20332,6,8),(19215,6,9),(19859,6,10),(19736,6,11),(20021,6,12),(0x96f2c,6,29),(10320,7,7),(20031,7,8),(19791,7,9),(20847,7,10),(19276,7,11),(19327,7,12),(9965,8,8),(20522,8,9),(20410,8,10),(20116,8,11),(19907,8,12),(9558,9,9),(18744,9,10),(20499,9,11),(20926,9,12),(0x8a761,9,35),(10215,10,10),(19073,10,11),(19434,10,12),(10576,11,11),(21055,11,12),(0xebe7f,11,58),(10419,12,12),(0x76b8b1,12,35),(0x421ad3,12,59),(0x80b1f,13,44),(0x2c3b9,13,52),(0x40401,13,53),(77960,14,44),(0x8d5d3,14,46),(66941,14,52),(0x6291f,15,44),(0x3d1bd,15,53),(94842,16,35),(0x38866,16,44),(0x171149,17,35),(0x3cbfd,17,44),(0x593cd,17,46),(0x2d2eb,18,44),(0x2f68a,24,44),(0x301f9,24,52),(0xbb804,25,44),(0x2f182,25,58),(0x23f8d,25,59),(0x32e5f,26,52),(0x94bab,27,35),(49187,27,52),(0x30910,29,49),(0x21b6d,29,50),(33830,30,44),(41599,31,52),(0x5507f,33,52),(0x2edb4f,35,46),(0xaef7a,35,54),(0x114f13,35,55),(0x220b5d,35,57),(0x19de45,35,58),(0x1b7045,35,59),(0x9081e,36,58),(37906,37,57),(71072,38,52),(31351,38,53),(82668,38,59),(0xc3a2c,39,53),(13450,40,53),(2094,40,59),(19964,43,58),(0xa968a,44,45),(0x3aa72e,44,46),(0x36dc5,44,55),(0x30a30,44,57),(0x1e9839,45,52),(0xdfc75,45,53),(0xa9f71,45,55),(0x27c85f,45,58),(0x129e7a,46,46),(0xed538,46,50),(0x25f04,46,53),(0xdb850,46,58),(0x4196c3,46,59),(0x63280,49,55),(0x2bc45,50,55),(0x165cac,52,54),(0x123b3d,52,55),(0x674fe,52,57),(24953,53,55),(0x952b9,53,57),(0xf3c21,53,58),(0x4de18,55,56),(0x114bb8,55,57),(0x1c0f5d,57,58),(0x1d973b,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(40786,![0,1,3,-1,-3,0,-1,-3,0,2,-4,4,4]),(376,![5,-11,-33,12,25,0,11,29,0,-19,37,-40,-37]),(745,![6,6,-13,6,15,15,-23,3,15,-40,-28,-2,13]),(16606,![1,-2,1,-4,0,1,2,-1,1,0,-1,-3,1]),(0x347f9,![1,2,-2,-4,1,0,-3,1,0,3,-2,0,-3])]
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
theorem conclusion : AffineWireTree.Solves t242 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N242

namespace W113Vega13.C08.N243
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t243
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t243.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,5784,0x110120100100,[.raw 2 0x35df7df 34 0x193a7d356434643201962e192c042801261925642402de231e191e1002931b013902]⟩,⟨2,0x258be,0x110100120100,[.raw 2 0x35df7df 23 0x5d5340b2a042907842201dc20281a461907e80f013902]⟩,⟨2,15120,0x1112010001011,[.raw 2 0x15f7f75 12 0x13702013801350134020608]⟩,⟨2,0x331ca,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0x2056f,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,95221,0x1101001210001,[.raw 2 0x177ddfd 12 0x13a0223020c020608012702]⟩,⟨2,0x2d68e,0x1010210101110,[.raw 2 0x1df7757 21 0x52c0a2402200219041402100a030f0f013a020604]⟩,⟨2,24760,0x1101201010001,[.raw 2 0x177ddfd 10 0x13a020c020606012702]⟩,⟨2,23543,0x1001021011011,[.raw 2 0x1f7dd75 34 0x13902193a7d356434643201962e192c042801261925642402de231e191e1002931b]⟩,⟨2,80634,0x1001011021011,[.raw 2 0x1f75f75 23 0x1390205d5340b2a042907842201dc20281a461907e80f]⟩,⟨2,15491,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13302012d020604]⟩,⟨2,8176,0x101101111002,[.raw 2 0x375d57f 26 0x4b364b353231062b012a32231e1e1e1c3c12140e029315012c02]⟩,⟨2,23036,0x101101111200,[.raw 2 0x375d57f 33 0x58a3604f1351a2b01260284200a1e0a1c141b141a02981101fa0e0ac617012c02]⟩,⟨2,26630,0x1112001010011,[.raw 2 0x15fddf5 12 0x13801370134020608013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t243.length) := [(8438,0,0),(15609,0,1),(15516,0,2),(15772,0,3),(15940,0,4),(15734,0,5),(16142,0,6),(15681,0,7),(15327,0,8),(15551,0,9),(15748,0,10),(16370,0,11),(15385,0,12),(8312,1,1),(16591,1,2),(15887,1,3),(15323,1,4),(15857,1,5),(15913,1,6),(15232,1,7),(15870,1,8),(16244,1,9),(15367,1,10),(16603,1,11),(16362,1,12),(8417,2,2),(16074,2,3),(15194,2,4),(15892,2,5),(15772,2,6),(15226,2,7),(15953,2,8),(15901,2,9),(15213,2,10),(16839,2,11),(16582,2,12),(8473,3,3),(15330,3,4),(15620,3,5),(15858,3,6),(16362,3,7),(16065,3,8),(15365,3,9),(16093,3,10),(16241,3,11),(0x496a1a,3,12),(0x179e34,3,25),(0x12bb0f,3,37),(66817,3,38),(70027,3,40),(0x4257ff,3,46),(0x15d4bc,3,52),(0x13d267,3,55),(0x65c50,3,58),(8320,4,4),(16112,4,5),(15750,4,6),(16221,4,7),(15927,4,8),(15807,4,9),(16100,4,10),(14888,4,11),(15747,4,12),(8083,5,5),(15656,5,6),(15766,5,7),(16063,5,8),(15637,5,9),(15475,5,10),(15683,5,11),(16336,5,12),(0x245436,6,6),(15823,6,7),(15623,6,8),(16063,6,9),(16144,6,10),(16044,6,11),(15505,6,12),(0x239764,6,29),(0x4f9a8f,6,46),(0xce3a7,6,50),(0x184ab6,6,53),(8469,7,7),(16160,7,8),(15686,7,9),(16734,7,10),(14820,7,11),(15266,7,12),(8145,8,8),(15726,8,9),(15851,8,10),(15489,8,11),(16220,8,12),(8489,9,9),(16455,9,10),(15631,9,11),(15592,9,12),(8603,10,10),(14944,10,11),(14812,10,12),(8903,11,11),(16266,11,12),(8509,12,12),(0x25c5c,12,54),(0x1888c3,12,56),(0x3222c,13,44),(0x4986d,14,52),(79937,14,56),(0x41296,16,44),(0x820a0,17,35),(0x41ae5,17,52),(0xa338e,20,46),(0x3316b,20,52),(63988,20,53),(0x254c1,20,57),(29185,25,29),(47048,25,44),(0x64f58,25,53),(0x5a367,25,56),(0x3c4ea,26,44),(64374,27,44),(0x45bf1,29,35),(8992,29,53),(0xc84cc,29,58),(0x32f11,30,44),(0x8c6e7,30,52),(0x18d24c,35,48),(0x82ef9,35,49),(0x1e49c1,35,50),(0x6dffc,35,52),(0xf6e83,35,53),(0x5836d,35,56),(0x178750,35,57),(0xec49c,35,58),(0x8061f,36,57),(0x1990d1,36,58),(0xc63d9,37,53),(0x35e5f,37,56),(12357,38,52),(586,38,54),(77720,38,56),(0x378f6,39,53),(66424,41,44),(0xac977,44,45),(0x119760,44,46),(0x8792e,44,53),(16502,44,54),(0x6d190,44,55),(0x3181f,46,50),(0x4249c,46,52),(0x24ed1f,46,56),(0x1b29b,48,55),(0x72c0c,50,50),(0xd3027,50,52),(0x69e8a,50,55),(0xa13eb,50,58),(0x1bb4c5,52,52),(0x1781d0,52,53),(0x1178b6,52,55),(0x79249,53,53),(0x2e675,55,56),(0x9258d,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(765,![0,23,29,2,-20,3,-2,-29,-2,-5,-32,40,25]),(732,![21,-18,-10,12,8,7,-5,8,0,-40,-17,6,3]),(823,![33,-1,-4,19,-21,-26,21,-2,-25,6,22,36,-40]),(3102,![24,-4,-11,-40,18,5,4,-22,-18,9,-11,-1,-1])]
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
theorem conclusion : AffineWireTree.Solves t243 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N243

namespace W113Vega13.C08.N244
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t244
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t244.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,24284,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,5789,0x1112011001011,[.raw 2 0x15f5f75 12 0x13702060401380135013406]⟩,⟨2,0x4481e,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,14698,0x110010001211,[.raw 2 0x35f7f75 16 0x12d020304013801350134020c02060a]⟩,⟨2,22813,0x110100200100,[.raw 2 0x35dffdf 34 0x139026437193603263c210a20141e141a01ce1928171e1614110a1004920303ea1b]⟩,⟨2,0x2987e,0x110100201100,[.raw 2 0x35dff5f 28 0x139020304012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,30080,0x1001100110200,[.raw 2 0x1f5f5ff 16 0x13801350134020c08012d0206020306]⟩,⟨2,48109,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,195,0x2100110100,[.raw 2 0x3fdf5df 12 0x13801350134060137020604]⟩,⟨2,25481,0x1001010210011,[.raw 2 0x1f77df5 31 0x193705340f33142e012b3222021a1e19021802140213501701390206020306]⟩,⟨2,70595,0x1001011210011,[.raw 2 0x1f75df5 28 0x12901260a210a1e141a40190a170a150a130a0d01d2150139020304]⟩,⟨2,63526,0x1001010211011,[.raw 2 0x1f77d75 31 0xf370a3605350533052c012b0a230a190218021404101e0323190139020604]⟩,⟨2,356,0x1001101111002,[.raw 2 0x1f5d57f 8 0x12f020304012d02]⟩,⟨2,0x20f35,0x1010210100110,[.raw 2 0x1df77d7 21 0x5390534052c0a240419041402100a060f11013102]⟩,⟨2,85615,0x1112001010011,[.raw 2 0x15fddf5 12 0x13801370134020608013502]⟩,⟨2,22778,0x1010010000112,[.raw 2 0x1df7fd7 26 0x12c024b364b353231062b012a32231e1e1e1c3c12140e029315]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t244.length) := [(8276,0,0),(16528,0,1),(16532,0,2),(16559,0,3),(16583,0,4),(16548,0,5),(16536,0,6),(16561,0,7),(16468,0,8),(16502,0,9),(16476,0,10),(16479,0,11),(16613,0,12),(8277,1,1),(16488,1,2),(16577,1,3),(16535,1,4),(16610,1,5),(16486,1,6),(16465,1,7),(16542,1,8),(16528,1,9),(16406,1,10),(16547,1,11),(16593,1,12),(0x18a38,1,44),(8258,2,2),(16501,2,3),(16517,2,4),(16518,2,5),(16520,2,6),(16487,2,7),(16586,2,8),(16566,2,9),(16520,2,10),(16537,2,11),(16431,2,12),(8254,3,3),(16506,3,4),(16503,3,5),(16514,3,6),(16548,3,7),(16494,3,8),(16499,3,9),(16538,3,10),(0x1ea4af,3,11),(16524,3,12),(0xf632c,3,13),(0xa2540,3,14),(85280,3,23),(0x87173,3,26),(0x1329c8,3,37),(0xb1682,3,45),(0xfff03,3,46),(0x151104,3,53),(0x31f94d,3,55),(8258,4,4),(16483,4,5),(16521,4,6),(16518,4,7),(16539,4,8),(16531,4,9),(16523,4,10),(16524,4,11),(16534,4,12),(8264,5,5),(16471,5,6),(16509,5,7),(16550,5,8),(16502,5,9),(16500,5,10),(16565,5,11),(16541,5,12),(8327,6,6),(16566,6,7),(16471,6,8),(16576,6,9),(16651,6,10),(16466,6,11),(16416,6,12),(0x3f9d1,6,25),(0x5b02f,6,29),(0x233b4,6,36),(0x12abff,6,39),(0xd32be,6,46),(0x31ac2,6,52),(0x105ae3,6,54),(8245,7,7),(16533,7,8),(16545,7,9),(16557,7,10),(16520,7,11),(16462,7,12),(0x3955cd,7,44),(8275,8,8),(16504,8,9),(16478,8,10),(16533,8,11),(16569,8,12),(8276,9,9),(16568,9,10),(16493,9,11),(16493,9,12),(0xddd30,9,46),(8338,10,10),(16485,10,11),(16463,10,12),(8288,11,11),(16604,11,12),(8289,12,12),(0x1e24d7,12,52),(0x83525,12,53),(0x42a53,12,54),(0x38e44d,12,56),(0x1cd9a,13,44),(0x68158,13,57),(38368,16,44),(0x6f1fb,20,46),(0x46438,20,52),(0x33ef6,20,53),(76246,24,53),(0x1ac08,25,29),(0xfcb33,25,44),(0x2de98,25,49),(27068,25,50),(0xe93c0,25,53),(0x10312a,25,56),(87347,26,44),(8635,29,38),(2557,29,40),(0x63561,29,45),(0xef24d,29,49),(0x2d2c2,29,55),(0x4fdc3,31,44),(0x3a4daa,35,49),(0xdec16,35,56),(0x20677a,35,57),(0xf7733,36,53),(0xe9645,36,55),(5850,38,53),(8951,38,54),(10381,38,56),(17693,40,53),(30471,41,44),(26784,43,44),(52220,43,49),(0x17adb0,44,45),(0xd7119,44,54),(0x1c7e08,44,55),(0x105b7a,45,57),(0x114811,46,50),(0x61f75,46,51),(0x1a0ef,46,53),(0x222ea4,46,56),(0x9fedf,49,55),(0xe9c3e,49,57),(86852,52,52),(29855,52,55),(0xe984b,52,57),(81184,53,53),(0x11a5c5,55,56),(0x14df7e,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(90682,![3,-1,-4,0,0,1,-1,1,2,-4,0,-1,-3]),(638,![2,-22,2,0,-1,-18,40,14,-14,16,40,-23,-36]),(0x186e7,![1,4,-3,0,-2,-1,0,3,0,3,-1,2,-1])]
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
theorem conclusion : AffineWireTree.Solves t244 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N244

namespace W113Vega13.C08.N248
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t248.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2aaec,0x110010000112,[.raw 2 0x35f7fd7 10 0x12d0201360131012f06]⟩,⟨2,0x2011f,0x1010010000112,[.raw 2 0x1df7fd7 27 0x12c0219346431012b012a322332220a200a1e0a1c0a180a137d17]⟩,⟨2,58264,0x112011000011,[.raw 2 0x35f5ff5 12 0x1370131012e022308013302]⟩,⟨2,0x1abfb,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0x1cce8,0x1010010000211,[.raw 2 0x1df7ff5 14 0x12c0201330131012e022302060a]⟩,⟨2,15635,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013302]⟩,⟨2,0x2c94f,0x1010010201110,[.raw 2 0x1df7f57 12 0x136020131012f012e022308]⟩,⟨2,69447,0x1002100111100,[.raw 2 0x1fdf55f 12 0x1330201370131012e022308]⟩,⟨2,27146,0x102100111100,[.raw 2 0x37df55f 12 0x1330131012e022308013702]⟩,⟨2,13780,0x100100111102,[.raw 2 0x37df55f 14 0x1330131012d022402230a013702]⟩,⟨2,42567,0x110101001102,[.raw 2 0x35ddf5f 12 0x13601320131060135022204]⟩,⟨2,25770,0x1001010110012,[.raw 2 0x1f775f7 12 0x13502220401360132013106]⟩,⟨2,31042,0x1001011010012,[.raw 2 0x1f75df7 12 0x13502013601320131022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t248.length) := [(6551,0,0),(13287,0,1),(13632,0,2),(13058,0,3),(10478,0,4),(13180,0,5),(12262,0,6),(13931,0,7),(12021,0,8),(12646,0,9),(13064,0,10),(13478,0,11),(12479,0,12),(6635,1,1),(12233,1,2),(12725,1,3),(14215,1,4),(12335,1,5),(13329,1,6),(12540,1,7),(13535,1,8),(13074,1,9),(12655,1,10),(12151,1,11),(0x32cbec,1,12),(0x1c21d,1,36),(17288,1,38),(32914,1,40),(7085,2,2),(12609,2,3),(14415,2,4),(11666,2,5),(13187,2,6),(11358,2,7),(11112,2,8),(12616,2,9),(12797,2,10),(14193,2,11),(13586,2,12),(6423,3,3),(13040,3,4),(12913,3,5),(12940,3,6),(12942,3,7),(12857,3,8),(12946,3,9),(12922,3,10),(12910,3,11),(12932,3,12),(0x161cdf,3,32),(86897,3,43),(0x1c1f2d,3,44),(0x333ab,3,45),(0x18c6fb,3,49),(0x14be1d,3,51),(5981,4,4),(13069,4,5),(13272,4,6),(12582,4,7),(13335,4,8),(13212,4,9),(13012,4,10),(12984,4,11),(13284,4,12),(7012,5,5),(12155,5,6),(13659,5,7),(13861,5,8),(12750,5,9),(12637,5,10),(12113,5,11),(11989,5,12),(6989,6,6),(12316,6,7),(12997,6,8),(13242,6,9),(13266,6,10),(12976,6,11),(13700,6,12),(0x887a2,6,29),(0x134ddb,6,46),(7063,7,7),(13674,7,8),(12835,7,9),(12720,7,10),(11938,7,11),(12028,7,12),(7619,8,8),(13313,8,9),(12717,8,10),(11003,8,11),(12460,8,12),(6571,9,9),(12982,9,10),(12670,9,11),(13151,9,12),(0x18b849,9,46),(0x71cdf,9,54),(6677,10,10),(13030,10,11),(13008,10,12),(7359,11,11),(13692,11,12),(0x20078,11,49),(7018,12,12),(0x230fa,12,35),(0x1165cf,12,52),(0x4703d,13,35),(71749,13,39),(0x3cf22,21,54),(0x4e7bb,22,54),(0x8e147,26,54),(0x4166b,27,54),(23929,29,32),(0x1bd1ad,29,35),(3484,29,43),(65165,29,45),(0xd2339,29,46),(0x140284,29,49),(0x4197b,29,53),(0x7ad78,29,54),(25872,32,35),(48338,32,46),(15295,32,51),(0x3ce15,32,54),(0x99f21,33,46),(0x46bd0,33,54),(70733,34,43),(0x1607ad,34,49),(16787,35,40),(40993,35,43),(0x23b60f,35,44),(0x22e9b3,35,46),(0x24e741,35,55),(61318,36,43),(0xe8a65,36,53),(7490,38,39),(9918,38,49),(54630,39,40),(0xfb2fb,39,46),(0x94eb2,39,54),(828,40,43),(52120,40,49),(16136,40,52),(577,43,43),(30370,43,44),(10980,43,50),(0x1f966,43,55),(0x335000,44,46),(0x1f9947,44,49),(0x4b1df,44,53),(35720,45,49),(0x8e024,46,50),(0x21c054,46,51),(0x1a1d61,46,55),(0x693d7,49,51),(31259,50,53),(0x140e55,51,53),(0x6d89c,52,55),(0xb11d1,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(62886,![3,2,0,0,-2,0,-1,-2,0,-3,-3,4,4]),(132,![15,-8,-40,0,-11,20,-25,10,19,-6,11,-6,-6]),(82,![11,-32,21,0,17,15,-40,-8,-34,-4,1,23,-24]),(554,![1,3,-39,0,-2,28,-13,30,40,2,-7,-40,-27]),(547,![5,23,-3,0,-4,0,-19,7,7,5,-40,14,23]),(426,![40,-22,-5,0,-19,5,-19,17,-26,-12,-3,13,-15]),(17450,![2,3,-2,0,-3,-4,3,2,-1,2,2,-1,2]),(1413,![25,32,-24,0,-26,-40,27,20,-7,21,22,-14,15])]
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
theorem conclusion : AffineWireTree.Solves t248 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N248

namespace W113Vega13.C08.N249
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t249
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t249.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,3396,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12c0209040137020604]⟩,⟨2,0x298ae,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0x2e4fb,0x1010010000112,[.raw 2 0x1df7fd7 23 0x12c0228370f343231012a041e141c041a0a1904126413]⟩,⟨2,68490,0x110010000112,[.raw 2 0x35f7fd7 10 0x12d0201360131012f06]⟩,⟨2,0x20b57,0x100100121100,[.raw 2 0x37df75f 8 0x137020135020a04]⟩,⟨2,60188,0x100100111200,[.raw 2 0x37df57f 12 0x13702013601350132020908]⟩,⟨2,46693,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013302]⟩,⟨2,97167,0x1010010201110,[.raw 2 0x1df7f57 12 0x136020131012f012e022308]⟩,⟨2,0x1b2bc,0x1010010101210,[.raw 2 0x1df7777 12 0x13602013701350132020908]⟩,⟨2,41683,0x101101012001,[.raw 2 0x375ddfd 6 0x13102013602]⟩,⟨2,5749,0x110120000110,[.raw 2 0x35dffd7 11 0x12e021934012b01261907]⟩,⟨2,56372,0x1001011020011,[.raw 2 0x1f75ff5 8 0x135020137020a04]⟩,⟨2,15146,0x110101000102,[.raw 2 0x35ddfdf 12 0x13202013601350131022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t249.length) := [(2154,0,0),(4141,0,1),(4421,0,2),(4302,0,3),(3662,0,4),(4477,0,5),(5078,0,6),(4346,0,7),(4162,0,8),(4248,0,9),(4244,0,10),(4272,0,11),(4324,0,12),(2059,1,1),(4328,1,2),(4287,1,3),(4175,1,4),(4166,1,5),(3999,1,6),(4419,1,7),(4357,1,8),(4427,1,9),(4317,1,10),(4183,1,11),(4247,1,12),(89061,1,38),(1596,1,40),(31428,1,53),(1813,2,2),(4277,2,3),(4227,2,4),(4509,2,5),(4018,2,6),(4533,2,7),(4484,2,8),(4245,2,9),(4591,2,10),(3923,2,11),(3653,2,12),(2120,3,3),(4334,3,4),(4180,3,5),(4235,3,6),(4156,3,7),(4217,3,8),(4230,3,9),(4166,3,10),(4228,3,11),(4170,3,12),(0x29ab7,3,39),(0xe6ac0,3,44),(0x2d150,3,45),(0x75b51,3,46),(0x3b88a,3,53),(2538,4,4),(4279,4,5),(4192,4,6),(4174,4,7),(4004,4,8),(4248,4,9),(4596,4,10),(4222,4,11),(4312,4,12),(1948,5,5),(3808,5,6),(4084,5,7),(4224,5,8),(4225,5,9),(3835,5,10),(4485,5,11),(4742,5,12),(1214,6,6),(4391,6,7),(4500,6,8),(4120,6,9),(3670,6,10),(4308,6,11),(5017,6,12),(0x361cf,6,29),(0x1be772,6,46),(0xa3428,6,52),(1979,7,7),(4149,7,8),(4164,7,9),(3884,7,10),(4546,7,11),(4616,7,12),(2126,8,8),(4234,8,9),(4166,8,10),(4314,8,11),(4255,8,12),(2095,9,9),(4188,9,10),(4348,9,11),(4336,9,12),(1878,10,10),(4730,10,11),(5000,10,12),(0x2fc56d,10,49),(1885,11,11),(3536,11,12),(0x723ab,11,44),(1488,12,12),(0x19fb63,12,53),(0x4a9d6,12,55),(0x342db,13,39),(49005,13,44),(0x1bb85,13,49),(0x8311f,14,49),(0x2de1f,16,49),(0x37f60,18,49),(0x59237,20,46),(0x224db,20,53),(0x30bf1,20,54),(29059,21,46),(78976,22,49),(0x61785,24,54),(42787,24,55),(5067,25,54),(74340,26,54),(0x7525b,27,54),(0xcbfa7,29,35),(5829,29,43),(0xf5fbf,29,46),(0x6a1dd,29,49),(0x6f29f,29,52),(0x74537,29,53),(15541,29,54),(37301,30,54),(76059,31,49),(0x641a5,33,46),(0x658d2,33,54),(0x9b01c,34,44),(0x10db7d,34,53),(0xb7c4d,35,39),(0x3e8629,35,44),(48214,36,43),(0x81646,36,52),(0xbc6ee,36,53),(878,38,55),(44968,39,40),(1212,40,43),(15400,40,49),(23409,40,52),(12292,41,49),(1600,43,44),(28344,43,46),(51424,43,49),(1930,43,50),(20310,43,52),(0x90387,44,45),(0x2ca600,44,46),(0xdebe0,44,52),(0x116ee5,44,53),(75646,46,47),(0x139eb6,46,50),(0x18b754,46,51),(0x690c7,46,52),(0x3d24d,52,52),(0x684cb,52,53),(0x28f51,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(27195,![0,2,1,0,0,0,-1,-3,0,-2,-3,4,4]),(752,![2,25,7,0,-5,-4,-5,-27,0,-17,-30,37,40]),(0x28332,![3,0,0,0,0,-1,0,-3,-2,-2,4,0,-1]),(548,![21,2,-40,0,4,14,-26,16,10,-5,15,-20,-25]),(650,![13,-9,3,0,4,-15,-40,0,3,0,-16,6,25]),(259,![14,-16,5,0,-10,-6,-9,4,-40,21,23,21,-14]),(1162,![23,-2,0,0,-40,5,11,6,8,-2,-13,1,4])]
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
theorem conclusion : AffineWireTree.Solves t249 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N249

namespace W113Vega13.C08.N251
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t251
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t251.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xb77ece87c018983a4f0,0x1101001010021,[.raw 2 0x177ddfd 8 0x137020c04012702]⟩,⟨2,0xd9f77a55664783ac1e8,0x101001010012,[.raw 2 0x377ddf7 35 0x13702643401c83202c52c032b082801c8273222282050181e1650121e10320303901b]⟩,⟨2,0x26775e30324839a5ec6,0x1101201010001,[.raw 2 0x177ddfd 8 0x136020c04012702]⟩,⟨2,0xffa1d373202753fd74,0x101001011012,[.raw 2 0x377dd77 40 0x137020304058a3202f72f079d2c062b0f2a1a2802f72703c224058a2303c2220284183c100a9419]⟩,⟨2,0x23af974b088bb63890a,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0xac0248ca671cd1455d0,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x3f196078e12f5457012,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013302]⟩,⟨2,0x393d96b4fa6f1efbdde,0x110120000110,[.raw 2 0x35dffd7 11 0x12e021934012b01261907]⟩,⟨2,0x18093b1894b78c372a6,0x110210000110,[.raw 2 0x35f7fd7 8 0x12e02012f020304]⟩,⟨2,0xb8b9948d3bbad0aeaa,0x1001021111001,[.raw 2 0x1f7d57d 11 0x1934012b01261907012e02]⟩,⟨2,0x5971d134e11273709e4,0x1010210101110,[.raw 2 0x1df7757 19 0x52c0a2402200219041402100a030f0f013602]⟩,⟨2,0x3dac4fa4c4f96992ac6,0x1010010000112,[.raw 2 0x1df7fd7 29 0x12c020537193614341431012b28220c1e0a1c02180216041208114b19]⟩,⟨2,0x11e43ca9bc5cf864440,0x1010010001211,[.raw 2 0x1df7f75 27 0x12c020304053705360532052e0a23022002190218021402110a15]⟩,⟨2,0x86ed6d8841cfbc258e,0x1011010000112,[.raw 2 0x1d77fd7 12 0x12c02090401310224022306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t251.length) := [(0xdf4f6ad79931c101ccc,3,22),(0x5369d4859f11125b64c,3,31),(0x17a47c65425d8c348d6,3,40),(0x9fe344afd3726ab2f98,6,38),(0x32a4135815d316aee7a,6,40),(0x7b74afd7f40ce181d58,12,43),(0x87faf37b204aa3f09d8,13,44),(0xb56944eb6dd8e2a18c4,13,50),(0x1d2f499e5e117cd64be,14,44),(0x9c30ccccef19cc77826,15,55),(0x7e456c27522d85bc94c,16,16),(0x19270b95f5e21a65990,16,17),(0xa2dabee7cc7cf58f4a4,16,18),(0xa312a6227f7f91aa320,16,32),(0x172c4c2fb4b97673b31c,16,36),(0x26748604b1c54de1ecec,16,44),(0x78dc0ea6ff8ddfd605c,16,55),(0x49587d8ff050b638b5c,17,32),(0xb2b1db5d9be68b84750,17,35),(0x527d8d6aa839f11f4,17,43),(0x12d66c97e2677fc26e4,18,35),(0x84cc323d7e6a3646ef8,19,35),(0x74669fb796ab6089fc4,20,20),(0x2487f3aa404185176b4,20,29),(0x33344deb8663a83fb00,20,38),(0x1a8bfd438e62cdf41a0,20,40),(0x102ceb24e2a4c61dd3ba,21,39),(0x23be95f55337931e1320,21,55),(0x383e010ab4048b5ded8,22,32),(0x4474266eaac93bd1860,22,39),(0x23a4e06d63737dfb94a,22,52),(0x215f3d4fc56a178bebd4,22,53),(0x3c0b7967f37b0f28590,23,29),(0x123008f4af8ac7158f6a,23,55),(0x20cfd23894c9101270,24,32),(0xb4cf3d44a281250fc4,25,25),(0x2ec39ddd0e87dd548e0,25,35),(0x2189f4a4fbf8f78508,25,38),(0x1f662bdfe6a52229402,25,54),(0x21864d3124a48470dfa,25,55),(0x388d1e9643a20f8c6c42,26,44),(0x132ed7c2ca0e0028f582,27,39),(0x277bc190e0723b0fd560,27,44),(0x1b2a99d77d0cff76b48,28,39),(0x756dc5f3d43e6ad92,29,38),(0xefa9ba5f4b953e6a19e,29,49),(0xe751803e500fc7f9e60,29,50),(0x6854b9745180e55c9ca,29,52),(0x1734b1a2005042b52174,30,52),(0x44171f68690464831a8,31,32),(0x595823f421edac219a,31,39),(0x103e98147a49e8226b16,31,44),(0x292f01648d9eac133c6,31,55),(0x2356777604ce26a8f88,32,38),(0xc63b71e7164f9a0ae0,32,40),(0x535b036cc997b6962e,32,42),(0x45aef5870932383e40a6,32,45),(0x145bf1251585800479f4,32,49),(0x9fb5439daab2ed0d670,33,35),(0x260c5c3f09833fc248ba,33,55),(0x7525a59edd8fbf4aae,35,43),(0x41e4cf0748fde01ec7,38,39),(0x4f55563f6dd508dbb0,38,43),(0x3cdce8783b7cb2e7119,38,53),(0x73e115be81b628e04fa,39,49),(0x292081229edaf37a8703,39,50),(0x27aa0f64d7d6eb734cce,39,52),(0x592c109ece6d2a0cdd,40,43),(0x3bd1ce876b50afd24a,40,44),(0x10ba4f9d73cf719eee1,40,50),(0x3c804a5db0585956c8b,40,52),(0xfd1eccf3e482cb86c8,41,50),(0x102870c8de715fd5351,41,55),(0xb192056fff9481c8fe,42,44),(0x5946bf9f64f26f64e9,43,52),(0xb87d0162761b6bec4a,43,55)]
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
theorem conclusion : AffineWireTree.Solves t251 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N251

namespace W113Vega13.C08.N253
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t253
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t253.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2b265,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x1350201370131012e022308]⟩,⟨2,0x22f71,0x1201001011011,[.raw 2 0x1f7dd75 12 0x1380201370136012e022308]⟩,⟨2,68325,0x101201010011,[.raw 2 0x377ddf5 8 0x136020104013702]⟩,⟨2,0x19781,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,18471,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,94502,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,11763,0x1101001011012,[.raw 2 0x177dd77 14 0x1380201370236012c012702230a]⟩,⟨2,65301,0x110120101100,[.raw 2 0x35df75f 12 0x1370131012e022308013502]⟩,⟨2,74817,0x101201010001,[.raw 2 0x377ddfd 23 0x1360205380537052c05270a2402200219041402101413]⟩,⟨2,84900,0x1010210101100,[.raw 2 0x1df775f 8 0x137020136020104]⟩,⟨2,58298,0x1010010000211,[.raw 2 0x1df7ff5 14 0x12c0201330131012e022302060a]⟩,⟨2,99344,0x1010010000112,[.raw 2 0x1df7fd7 25 0x12c021e3619341931012b32220c1e0c1c021a02120a115515]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t253.length) := [(1044,0,0),(1587,0,1),(1764,0,2),(2742,0,3),(1619,0,4),(3313,0,5),(3672,0,6),(4352,0,7),(3324,0,8),(3276,0,9),(3121,0,10),(1210,0,11),(1758,0,12),(1540,1,1),(3197,1,2),(2663,1,3),(2614,1,4),(1820,1,5),(2157,1,6),(1403,1,7),(1831,1,8),(3043,1,9),(3326,1,10),(3529,1,11),(2805,1,12),(1501,2,2),(1887,2,3),(2529,2,4),(2367,2,5),(1950,2,6),(1252,2,7),(2374,2,8),(2397,2,9),(2079,2,10),(3638,2,11),(3716,2,12),(808,3,3),(1423,3,4),(3312,3,5),(3634,3,6),(3868,3,7),(3307,3,8),(2717,3,9),(1933,3,10),(852,3,11),(2104,3,12),(0xa18f1,3,13),(0xbf9d9,3,37),(11793,3,40),(0x2e30a0,3,54),(1411,4,4),(2904,4,5),(3231,4,6),(2243,4,7),(2893,4,8),(2952,4,9),(1956,4,10),(2777,4,11),(3683,4,12),(1012,5,5),(1835,5,6),(2590,5,7),(2016,5,8),(2111,5,9),(2816,5,10),(2194,5,11),(1569,5,12),(626,6,6),(1662,6,7),(1842,6,8),(0x1e8beb,6,9),(2457,6,10),(4120,6,11),(2558,6,12),(0x35623,6,52),(0x17ef67,6,53),(1693,7,7),(2595,7,8),(530,7,9),(1781,7,10),(2394,7,11),(1870,7,12),(1010,8,8),(2114,8,9),(2815,8,10),(2181,8,11),(1582,8,12),(610,9,9),(1302,9,10),(4653,9,11),(3796,9,12),(0x46f02,9,29),(71213,9,32),(0xb45ff,9,56),(699,10,10),(3341,10,11),(3121,10,12),(494,11,11),(1864,11,12),(976,12,12),(0x1c48a,13,39),(0x40d29,13,44),(0x45063,13,51),(47592,19,44),(89966,20,46),(0x35237,20,53),(83348,20,54),(0x2f241,20,56),(72045,21,35),(0xd1fbe,25,35),(0x3c8d7,25,44),(0x6d09b,25,54),(0x708ca,26,44),(0x4c04f,27,35),(0x8042c,29,35),(0x71c8c,29,44),(0x18d5b,29,45),(0x3e591,29,46),(76810,29,48),(0x2515c,29,50),(0x60962,29,52),(0x436dd,29,53),(0x170164,29,54),(0x4006f,29,56),(0x43ca1,30,44),(0x3ebf9,32,46),(0x59fd8,32,54),(0x7dddb,33,35),(15014,35,43),(25683,35,47),(0xed074,35,48),(0x90d8c,35,50),(0x178e8b,35,52),(0xbe351,35,53),(0x2a236d,35,54),(0x1296f8,35,56),(0x83b86,36,54),(0x516d0,37,39),(31184,37,43),(1934,38,43),(0x50653,39,54),(642,40,43),(24841,43,44),(23106,43,50),(0xda959,44,45),(0x7e2f4,44,46),(0x109c99,44,49),(27398,44,56),(0x20d925,46,50),(0xa9d74,46,51),(0x14e9dd,46,52),(0xb10c5,50,53),(0xaf709,50,56),(70228,51,53),(0x19582,51,54),(0x46053,51,56),(0x25c3d,52,53),(93482,52,54),(0x48458,54,56),(0x251bb,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(541,![16,8,-26,-6,-21,19,-32,-17,19,-29,-31,39,40]),(198,![36,-15,-38,32,-30,12,15,40,12,-31,7,-12,-33]),(381,![14,24,-3,-1,-26,13,-1,-13,13,-24,-40,18,11]),(879,![29,-27,-8,40,21,-17,-38,-11,-17,-33,2,24,-7]),(1386,![40,-19,-26,-21,21,-9,12,0,-9,16,-31,-25,21]),(350,![18,16,-20,-7,-37,22,-40,-20,22,7,-31,21,25]),(211,![26,-40,-15,28,2,4,-23,29,4,-19,-15,-21,-9]),(70585,![1,1,-3,-4,0,2,1,1,2,1,1,-3,-3]),(2065,![20,3,-22,-16,36,-22,15,6,-22,36,-39,-21,40])]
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
theorem conclusion : AffineWireTree.Solves t253 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N253

namespace W113Vega13.C08.N256
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t256.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1b765,0x1101021010011,[.raw 2 0x177ddf5 10 0x135020b040138020304]⟩,⟨2,37521,0x1021011000011,[.raw 2 0x1f75ff5 31 0x13a024b3950334b2e052d032b0196225e20021d021c021a0210020f01f019]⟩,⟨2,34748,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x135020138020b020306]⟩,⟨2,2262,0x1101021011011,[.raw 2 0x177dd75 10 0x135020b020306013802]⟩,⟨2,67596,0x112011000011,[.raw 2 0x35f5ff5 12 0x13a0131012e022308013302]⟩,⟨2,54541,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x1998f,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,31020,0x10210100100,[.raw 2 0x3df77df 10 0x138020131020c020106]⟩,⟨2,13273,0x10120101100,[.raw 2 0x3ddf75f 10 0x1380203040135020b04]⟩,⟨2,0x18fd6,0x120100111100,[.raw 2 0x37df55f 31 0x4b3950334b2e052d032b0196225e20021d021c021a0210020f01f019013a02]⟩,⟨2,38228,0x10210100110,[.raw 2 0x3df77d7 10 0x1380201040131020c04]⟩,⟨2,27079,0x10210101110,[.raw 2 0x3df7757 8 0x127020136020c04]⟩,⟨2,66316,0x1001010111012,[.raw 2 0x1f77577 25 0x1939012b3222021d021a16190a1802106e0328015015013202]⟩,⟨2,74604,0x1010010000112,[.raw 2 0x1df7fd7 25 0x12c021e3619341931012b32220c1e0c1c021a02120a115515]⟩,⟨2,71928,0x1010010000211,[.raw 2 0x1df7ff5 14 0x12c0201330131012e022302060a]⟩,⟨2,42563,0x101201010001,[.raw 2 0x377ddfd 19 0x13602052c0a2402200219041402100a030f0f]⟩,⟨2,2791,0x101201010011,[.raw 2 0x377ddf5 8 0x136020104013702]⟩,⟨2,51433,0x1010210101100,[.raw 2 0x1df775f 8 0x137020136020104]⟩,⟨2,43468,0x110101001102,[.raw 2 0x35ddf5f 30 0x1320203042d3928332d2e022b6422021a3819021802140213020d019617]⟩,⟨2,20939,0x110101000102,[.raw 2 0x35ddfdf 25 0x132021939012b3222021d021a16190a1802106e0328015015]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t256.length) := [(5619,0,0),(15199,0,1),(14912,0,2),(14349,0,3),(12208,0,4),(14784,0,5),(14898,0,6),(14086,0,7),(14759,0,8),(15137,0,9),(14410,0,10),(13570,0,11),(14694,0,12),(6378,1,1),(13471,1,2),(13839,1,3),(14785,1,4),(13206,1,5),(13503,1,6),(14087,1,7),(13203,1,8),(13324,1,9),(14083,1,10),(14241,1,11),(0x5284d9,1,12),(0x81780,1,35),(0x5fd7f,1,46),(0x12fbb6,1,50),(41808,1,52),(6454,2,2),(13786,2,3),(14162,2,4),(14106,2,5),(13072,2,6),(14406,2,7),(14137,2,8),(13379,2,9),(13352,2,10),(13788,2,11),(13576,2,12),(6895,3,3),(14317,3,4),(13766,3,5),(13777,3,6),(13782,3,7),(13793,3,8),(13783,3,9),(13766,3,10),(13779,3,11),(13784,3,12),(0x136191,3,20),(0xe4cca,3,30),(0x10f5bd,3,37),(28506,3,40),(0x10363b,3,46),(0x662c3,3,57),(0x8798f,3,58),(5998,4,4),(14860,4,5),(14210,4,6),(14292,4,7),(14835,4,8),(14259,4,9),(13914,4,10),(14352,4,11),(14944,4,12),(6491,5,5),(13987,5,6),(13590,5,7),(13003,5,8),(13651,5,9),(14356,5,10),(14127,5,11),(13252,5,12),(6610,6,6),(14268,6,7),(13968,6,8),(13375,6,9),(13472,6,10),(13914,6,11),(13644,6,12),(0xe6744,6,29),(6497,7,7),(13637,7,8),(13811,7,9),(13846,7,10),(14378,7,11),(14496,7,12),(6496,8,8),(13642,8,9),(14309,8,10),(14108,8,11),(13279,8,12),(6506,9,9),(13545,9,10),(14701,9,11),(14023,9,12),(0xe0f2b,9,58),(6628,10,10),(13980,10,11),(14358,10,12),(6150,11,11),(13108,11,12),(6184,12,12),(41530,12,43),(68271,19,35),(0x5900b,20,46),(0x309a2,26,35),(0xcf0e8,29,35),(0x64a53,29,46),(0x9c28a,29,49),(78860,29,52),(0x36189,29,53),(0x4c8ea,29,54),(0xc96d9,30,35),(28034,32,43),(0x6af04,32,46),(0x5a104,32,49),(21698,35,41),(78378,35,43),(0x75c81,35,45),(0x18604d,35,46),(0xb3449,35,49),(0x543d2,35,52),(0x12de6a,35,53),(49469,36,43),(0x72058,36,49),(0x686d4,36,54),(79091,39,57),(0x40fd4,39,58),(11698,40,44),(353,43,43),(3741,43,56),(83087,43,57),(0x3b65e,44,44),(0xb86a4,44,45),(0xf7a84,44,46),(0x18be6d,44,49),(0x825f2,44,52),(0x9fbde,44,53),(0xd4e64,44,56),(0x25ec2,44,57),(33799,45,57),(0x61cdb,45,58),(0x58395,46,46),(0x12966e,46,48),(0x31bad,46,51),(0x90fa1,46,58),(0x218e2,48,57),(0x44249,49,57),(0x3d425,49,58),(0x20438,50,57),(0x3c169,50,58),(0xde609,51,53),(0xbe8a4,51,56),(0x6e612,56,56),(0x405d9,56,58),(0xa373c,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(292,![24,0,-26,0,-21,18,-23,-3,18,-34,-30,40,36]),(1073,![4,-4,-35,0,-5,21,-25,40,21,6,-11,-37,-27]),(150,![37,-40,-10,0,19,-27,-12,10,-27,-21,13,19,-30])]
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
theorem conclusion : AffineWireTree.Solves t256 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N256

namespace W113Vega13.C08.N257
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t257
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t257.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1127b129dfe380,0x100100111200,[.raw 2 0x37df57f 10 0x13a02012c0209020606]⟩,⟨2,0xe8ff704a8a350,0x100100121100,[.raw 2 0x37df75f 8 0x13a020135020a04]⟩,⟨2,0xb46ada18bbd70,0x1101021010011,[.raw 2 0x177ddf5 10 0x135020b040138020304]⟩,⟨2,0x88e66d342a220,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12c020904013a020604]⟩,⟨2,0x18b6b7f14f19a0,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0x50922ecb15fb0,0x10210100100,[.raw 2 0x3df77df 10 0x138020131020c020106]⟩,⟨2,0x4da87b585b110,0x10210100110,[.raw 2 0x3df77d7 10 0x1380201040131020c04]⟩,⟨2,0xf5ac248c71680,0x10120101100,[.raw 2 0x3ddf75f 10 0x1380203040135020b04]⟩,⟨2,0xb6dc22db86cf0,0x1010210101100,[.raw 2 0x1df775f 8 0x137020136020104]⟩,⟨2,0x7f46d2722cec0,0x1001011020011,[.raw 2 0x1f75ff5 27 0x13502053a19391933142e052d012b32222020021d0214020f5517]⟩,⟨2,0x1798653e25900,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13302012d020604]⟩,⟨2,0x564e8aaaec030,0x101201010001,[.raw 2 0x377ddfd 19 0x13602052c0a2402200219041402100a030f0f]⟩,⟨2,0x3053ba3a5f790,0x101201010011,[.raw 2 0x377ddf5 8 0x136020104013702]⟩,⟨2,0x144e664c4d400,0x110101000102,[.raw 2 0x35ddfdf 30 0x1320202933a0293390b2b01280a1d141a01e6196e140a1004d80304d815]⟩,⟨2,0x41247213e6e80,0x1101201011001,[.raw 2 0x177dd7d 10 0x131020c040138020104]⟩,⟨2,0x94b38a6c9baba,0x1010010000112,[.raw 2 0x1df7fd7 23 0x12c02283a0f343231012a041e141c041a0a1904126413]⟩,⟨2,0x3bb154f9cd480,0x1010010001112,[.raw 2 0x1df7f57 26 0x12c020304503a0a3864360534032a1423201c1e19041301b413]⟩,⟨2,0x8954cf0319516,0x1010010000211,[.raw 2 0x1df7ff5 10 0x12c02013a0209020606]⟩,⟨2,0x2473b6876a74,0x1001010110012,[.raw 2 0x1f775f7 30 0x2d3928332d2e022b6422021a3819021802140213020d0196170132020304]⟩,⟨2,0x4380cf457776c,0x1001010111012,[.raw 2 0x1f77577 30 0x2933a0293390b2b01280a1d141a01e6196e140a1004d80304d815013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t257.length) := [(0x3a51950f040800,1,17),(0x590bfe41085a80,1,30),(0x31433a072c4b0,1,48),(0x47e92446c2f740,3,15),(0x27fc267c36cee8,3,20),(0x18e9dfdba41858,3,28),(0x510500b4e27fb0,3,29),(0x674c608e0aa8c8,3,30),(0x1634a332a7fcbc,3,38),(0x497f87429ee3c,3,40),(0x111b4611740050,3,43),(0xa613b3fbf17e80,3,46),(0x1434e9ce9e6fe4c,3,56),(0x50eda332dbac90,6,48),(0x1c69a2a60d6bb80,12,58),(0xb2fc1cefae18a,14,44),(0x49bcaba14acb0,16,52),(0x131074d910ed0,17,17),(0x155adbd2bdbbe0,17,46),(0x7f81811fcd888,19,44),(0x8b2bf207828d0,20,20),(0x1713c1d32cb630,20,52),(0x2a82bb1ae1ff50,20,53),(0x90cbc614cc80,25,25),(0x2874b8f607ee0,25,43),(0x135d84092faf50,25,56),(0x10b501ae4c50d4,26,44),(0x11fdf304255b60,29,29),(0x284eea123e05d0,29,35),(0x1813e95217a7e8,29,45),(0x1f5efc2f071648,29,46),(0x6f73e9b552c268,29,49),(0x1eabe3ff1e62e0,29,52),(0x22910884660a40,29,53),(0x30f3a68a60c5c0,29,56),(0x10919632021a10,29,57),(0x3556e9438629ce,31,44),(0x35524692f70110,32,46),(0x18f686a5a30b70,32,49),(0x4bbd96e6f5380,32,53),(0x23e0249cd08620,33,35),(0x491652e1bfac0,35,43),(0xad7f6d752b40c0,35,45),(0xe391f06fb43ae0,35,49),(0x17e43b3ef55b570,35,53),(0xeac03e0811ed0,36,43),(0x23a05bff9172a0,36,52),(0x345302dd9401a8,37,53),(0x468f7133b6338,38,53),(0x899db9c97f00,40,53),(0x5747349456c,43,43),(0x1235fd7388730,43,56),(0x6db6c0d49f8f8,43,57),(0x9a3c84339f572,44,44),(0x2920e4e70fb3e,44,45),(0xa37053eb03dbeb,44,46),(0x41a6f6858035ae,44,52),(0x1037bbe0c69894,44,53),(0x98adfe53ce0bf6,44,54),(0x114fe9f27394e39,44,57),(0x3ae6de29b42728,46,48),(0x2a5d4a3a5b8900,46,51),(0x6b6c5ac43d9428,46,52),(0x1434b9811d2a08,47,53),(0x9d91c866ecd20,48,48),(0x91b0c7a39a0990,49,57),(0x14b5fbbe82a094,51,51),(0x9487fe4fba3398,52,52),(0x3553dbd16817e0,52,57),(0x14b799e1f83ad0,53,56),(0xf21a5471255828,56,56),(0x470b3a84213ef8,56,57)]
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
theorem conclusion : AffineWireTree.Solves t257 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N257

namespace W113Vega13.C08.N258
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t258
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t258.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x29911,0x10120100100,[.raw 2 0x3ddf7df 10 0x138020135020b020306]⟩,⟨2,0x3b202,0x10120101100,[.raw 2 0x3ddf75f 10 0x1380203040135020b04]⟩,⟨2,44094,0x1010210100100,[.raw 2 0x1df77df 10 0x138020c040131020104]⟩,⟨2,25764,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,18311,0x1010210100110,[.raw 2 0x1df77d7 21 0x5390538052c021d0219021404100a0c0f11013102]⟩,⟨2,59921,0x101201010001,[.raw 2 0x377ddfd 19 0x13602052c0a2402200219041402100a030f0f]⟩,⟨2,52952,0x101201011001,[.raw 2 0x377dd7d 21 0x1310205390538052c021d0219021404100a0c0f11]⟩,⟨2,4586,0x1101201010011,[.raw 2 0x177ddf5 12 0x136020c0201060138020304]⟩,⟨2,9104,0x1101201011011,[.raw 2 0x177dd75 10 0x131020c020106013802]⟩,⟨2,0x25323,0x110010001211,[.raw 2 0x35f7f75 12 0x12d0203040139020c020906]⟩,⟨2,5801,0x100101110200,[.raw 2 0x37dd5ff 12 0x139020b04012c0209020306]⟩,⟨2,77361,0x1011010001211,[.raw 2 0x1d77f75 12 0x12c02090203060139020b04]⟩,⟨2,12495,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13302012d020604]⟩,⟨2,0x1e794,0x1010010000112,[.raw 2 0x1df7fd7 25 0x12c0205391436053414310a231422081e081c061a08123c15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t258.length) := [(25435,0,0),(49489,0,1),(50378,0,2),(50902,0,3),(50860,0,4),(50260,0,5),(50758,0,6),(51575,0,7),(50650,0,8),(51580,0,9),(52102,0,10),(50465,0,11),(49687,0,12),(25962,1,1),(51585,1,2),(50845,1,3),(50999,1,4),(50852,1,5),(51949,1,6),(50916,1,7),(50730,1,8),(51274,1,9),(50867,1,10),(50022,1,11),(50942,1,12),(0x2e5f0,1,35),(25843,2,2),(50825,2,3),(50978,2,4),(50938,2,5),(51112,2,6),(50037,2,7),(50528,2,8),(50451,2,9),(50258,2,10),(51957,2,11),(52091,2,12),(25395,3,3),(50856,3,4),(50814,3,5),(50843,3,6),(50836,3,7),(50802,3,8),(50816,3,9),(50837,3,10),(50836,3,11),(50802,3,12),(0x11bd55,3,13),(0xaba9a,3,15),(0x1aaac,3,21),(71941,3,26),(0x7d6c5,3,33),(0x1efa1,3,38),(92907,3,40),(6774,3,43),(0x1cc38c,3,45),(25383,4,4),(51119,4,5),(50546,4,6),(50427,4,7),(50951,4,8),(50372,4,9),(50292,4,10),(51599,4,11),(51585,4,12),(0x8724d,4,46),(25268,5,5),(51541,5,6),(51450,5,7),(50594,5,8),(51516,5,9),(51391,5,10),(49653,5,11),(50155,5,12),(25342,6,6),(50143,6,7),(51257,6,8),(50032,6,9),(49648,6,10),(51403,6,11),(51973,6,12),(25573,7,7),(51678,7,8),(50444,7,9),(50273,7,10),(50100,7,11),(50476,7,12),(25414,8,8),(51520,8,9),(51419,8,10),(49155,8,11),(49661,8,12),(24957,9,9),(49855,9,10),(51291,9,11),(51308,9,12),(0x3babd,9,20),(0x20f30,9,29),(0x1c920,9,56),(24961,10,10),(51839,10,11),(51393,10,12),(26270,11,11),(51448,11,12),(0xfebfc,11,35),(25741,12,12),(0x120928,12,46),(0x20ded,13,44),(0x435f7,13,45),(21744,13,49),(0x49ca2,13,57),(1366,14,43),(89234,14,53),(13092,15,57),(0x70d2f,16,35),(0x756d9,16,57),(0x661a3,17,35),(0x46c3a,17,53),(0xd747a,19,35),(0x27634,19,46),(1455,20,20),(0x7536e,20,46),(0x1d338,20,51),(0x573b2,20,57),(0x3ea6c,21,46),(0x1a2ac,22,44),(58979,22,46),(0x54873,24,44),(6565,24,57),(22062,25,35),(14264,25,46),(0x2bc2b,25,57),(25616,27,44),(49536,29,29),(268,29,38),(0x95c83,29,44),(0x3b23e,29,46),(0x113460,29,49),(0x81537,29,53),(48694,29,56),(0x58e28,31,44),(197,32,43),(0xb4809,32,46),(0x58879,32,57),(7693,35,43),(0x33f8d6,35,45),(0x30e575,35,49),(0x6beeff,35,53),(0xea819,36,57),(214,38,43),(52641,38,53),(4156,38,57),(23431,40,44),(22895,41,46),(3186,43,46),(0xdbad8,44,45),(0x13abea,44,46),(0x56875,44,49),(0x17c98a,44,53),(87526,45,53),(0xec28c,49,56),(0x8989c,51,53),(0x2da06,52,52),(0x8e357,53,53),(0x513ff,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(570,![26,17,-14,0,-19,28,-31,-18,28,-34,-40,24,25]),(1071,![18,-9,-31,0,-12,10,-15,24,24,2,1,-40,-34]),(262,![28,-40,-11,0,1,-15,-21,-4,-12,-1,19,32,-8])]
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
theorem conclusion : AffineWireTree.Solves t258 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N258

namespace W113Vega13.C08.N261
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t261
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t261.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1653bf5,0x112011000011,[.raw 2 0x35f5ff5 6 0x13702013302]⟩,⟨2,0x957bbe7,0x1000120111100,[.raw 2 0x1fdf55f 23 0x3236012b02210a2002190c1802100a0d28013713013702]⟩,⟨2,0x104d6f,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13302013702]⟩,⟨2,0x79fb314,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0x69ece2,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013302]⟩,⟨2,0x4397fbc,0x1000120101100,[.raw 2 0x1fdf75f 27 0x136024637142e012b1220021e0a1d0a1a08190a18140d28035f17]⟩,⟨2,0x980c390,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013502]⟩,⟨2,0x39c9ed6,0x111021010011,[.raw 2 0x357ddf5 27 0x4637142e012b1220021e0a1d0a1a08190a18140d28035f17013602]⟩,⟨2,0x562a9bc,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013602]⟩,⟨2,0x7316408,0x1010210100110,[.raw 2 0x1df77d7 23 0x5360535052e052c0220021d041902140a0c0a13013102]⟩,⟨2,0x5a12f3d,0x1010010000211,[.raw 2 0x1df7ff5 14 0x12c0201330131012e022302060a]⟩,⟨2,0x537c59d,0x1010010000112,[.raw 2 0x1df7fd7 33 0x12c021937783501aa31022b012a1e1e1e1c141a30190a180a1314120a11028e1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t261.length) := [(0xca960,0,0),(0x195835,0,1),(0x195811,0,2),(0x1955af,0,3),(0x1953ba,0,4),(0x19546d,0,5),(0x195821,0,6),(0x195570,0,7),(0x195455,0,8),(0x1957ae,0,9),(0x19559a,0,10),(0x195937,0,11),(0x195907,0,12),(0xca996,1,1),(0x195398,1,2),(0x685c9fe6,1,3),(0x195723,1,4),(0x1956cb,1,5),(0x1122b640e,1,6),(0x195646,1,7),(0x1956da,1,8),(0x195348,1,9),(0x1955c5,1,10),(0x195313,1,11),(0x305ab199d,1,12),(0x26d2ef4f,1,20),(0x8179be0b,1,25),(0x3381199,1,38),(0xf7e6cd7,1,44),(0x3d7e9d9,1,51),(0x263aa89,1,52),(0xca9eb,2,2),(0x1955a2,2,3),(0x195731,2,4),(0x195692,2,5),(0x1953cf,2,6),(0x195619,2,7),(0x1956ac,2,8),(0x19539d,2,9),(0x19559d,2,10),(0x19533c,2,11),(0x195334,2,12),(0xcaa59,3,3),(0x1955d1,3,4),(0x195584,3,5),(0x1955b1,3,6),(0x19556d,3,7),(0x19558a,3,8),(0x195479,3,9),(0x19544b,3,10),(0x195798,3,11),(0x195688,3,12),(0x27435214,3,35),(0x4c65bd11,3,44),(0x5ae283d2,3,45),(0x24459d3d,3,48),(0x1bc34eb46,3,49),(0x245dcc36,3,51),(0x1a51f7e9,3,52),(0x11c90ebba,3,53),(0xb57500c,3,54),(0xcaa2e,4,4),(0x1954f9,4,5),(0x195707,4,6),(0x1955b6,4,7),(0x1954dd,4,8),(0x1956c6,4,9),(0x19559c,4,10),(0x1957d5,4,11),(0x1957c7,4,12),(0xcaa9d,5,5),(0x1956dd,5,6),(0x195555,5,7),(0x195544,5,8),(0x195689,5,9),(0x195551,5,10),(0x19575c,5,11),(0x19570a,5,12),(0xcaa08,6,6),(0x195658,6,7),(0x1956d2,6,8),(0x195319,6,9),(0x19561f,6,10),(0x19527a,6,11),(0x195281,6,12),(0x206a4c59,6,29),(0x56abda4c,6,35),(0x2758b487,6,55),(0xcaab2,7,7),(0x19554f,7,8),(0x195618,7,9),(0x195594,7,10),(0x195623,7,11),(0x195637,7,12),(0xcaaa5,8,8),(0x195685,8,9),(0x19554f,8,10),(0x19574c,8,11),(0x195700,8,12),(0xca8fd,9,9),(0x195432,9,10),(0x1955f5,9,11),(0x195469,9,12),(0xcaa12,10,10),(0x195871,10,11),(0x1956e1,10,12),(0x2ebbb06d,10,49),(0xca6fd,11,11),(0x19507a,11,12),(0x3eb1304f,11,44),(0xca8c9,12,12),(0xe34e3286,12,35),(0x75b72f9,12,43),(0xba2fafb8,12,49),(0x3bcfb1f6,12,54),(0x3134df20,13,35),(0x12d834f,13,43),(0x22a4a1f8,13,44),(0x8cf4e54,13,53),(0x53e47ed,13,54),(0x30215d64,18,35),(0x28268de,20,48),(0x5da251,20,49),(0x596dbc8,20,52),(0x7d215aa,24,54),(0x11cb9b3d,25,39),(0xef9c8b,25,43),(0x26255a86,25,44),(0x34ab72e,25,48),(0x4f3f3ecf,25,49),(0xe7e902e,25,51),(0x294c1b8,25,52),(0xb20720a,25,53),(0xc85fefb,26,44),(0x887761,29,43),(0x2ded5da0,29,45),(0x937f62c,29,46),(0x4910fbe2,29,49),(0x6ac7bd5,29,55),(0x1166bdc0,31,44),(0x26e1180,32,51),(0x4e0505b4,35,35),(0x237fe29,35,40),(0x4e07a72e,35,49),(0x5dd8ff98,35,52),(0x54015212,35,55),(0x3893b35,39,52),(0x2d617e5,40,54),(0x584472c,43,53),(0x22ff8a6,43,54),(0x4f2fd6f9,44,45),(0x332ffe91,44,46),(0x1a5912c6,44,49),(0x56d170f7,44,52),(0x127220c9,44,54),(0x1ff99a46,46,51),(0x63a7b894,46,52),(0xba0a4dd6,46,53),(0x323d894e,51,54),(0x4402b62e,52,55),(0x39b0127,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(37366,![5,2,-19,0,-1,-2,-17,-4,-2,-21,-16,40,29]),(0x3d5e2b,![3,-2,-4,0,-2,1,-3,3,1,0,-1,-1,-3]),(0xf7fd4,![4,1,0,18,3,4,1,2,4,20,23,-40,-20]),(0x63c9d,![26,-20,-27,-1,11,9,-24,10,9,-40,-7,-7,-26]),(0x565bd,![3,-2,-13,-7,1,0,-40,-7,0,3,-16,28,19]),(0x5c68e,![35,-35,-27,-1,21,15,-35,7,15,-29,2,-40,-36])]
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
theorem conclusion : AffineWireTree.Solves t261 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N261

namespace W113Vega13.C08.N262
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t262.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x591c784e25d99c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13702012d0209020606]⟩,⟨2,0x739272a39eba12,0x100100111200,[.raw 2 0x37df57f 16 0x1370131012e022308012c0209020606]⟩,⟨2,0x7b456153e5dba,0x1011010000211,[.raw 2 0x1d77ff5 16 0x12c02090401370131012e022302060a]⟩,⟨2,0x32a968555415f2,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0xcbd651431458c,0x110010000112,[.raw 2 0x35f7fd7 15 0x12d02013701340131012f020a020b]⟩,⟨2,0x1249727fd4a812,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013302]⟩,⟨2,0x4ca41157ad9e62,0x1000210101100,[.raw 2 0x1ff775f 26 0x13602012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x9ebfb5aeb8f34,0x100101111200,[.raw 2 0x37dd57f 16 0x1370131012e022302060a012c020904]⟩,⟨2,0x3adcf690bcfd7e,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013602]⟩,⟨2,0x2606793a1ef3e0,0x110100201100,[.raw 2 0x35dff5f 26 0x13502012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x3a09ec97921108,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013502]⟩,⟨2,0x678c2e1dd60bc,0x1010010000211,[.raw 2 0x1df7ff5 14 0x12c0201330131012e022302060a]⟩,⟨2,0x389a623a6fd172,0x1010010001112,[.raw 2 0x1df7f57 37 0x12c02030401fa35193201af31322e192d042b032a012619251e1d0182190a181e1101fa1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t262.length) := [(0x2d0ed64d102d90,1,13),(0x26792454c9f6b6c,1,17),(0x3fc79df8e50f18,3,13),(0x83d0f24ee14d40,3,14),(0x1c2d95fe42599f0,3,16),(0x32144d421b0ab54,3,18),(0x11ed4d475054824,3,26),(0x16a3d182a730434,3,31),(0x1091f6d966b170,3,40),(0x63ede094879fd0,3,43),(0x2170c180d728798,6,6),(0x39b4ba21bca844,6,30),(0x39bc2d320e7590,6,50),(0x6b239d777a46a0,9,9),(0x95e4ea0f999e44,9,20),(0x19b86b0d8def4c,12,45),(0x96c248e6e773d0,13,35),(0xac8ba031b7550,13,43),(0x5f2a54d9ef36e,13,45),(0xb65bce3bbcbb20,13,49),(0xd04fba5db7e9a8,13,52),(0x1c19d9d6a197568,13,55),(0x587cd14eb6a68,14,14),(0x10d56a3c4f04c14,14,44),(0x16764f94bc3e9e,14,49),(0x2566d2e40ef176,14,52),(0x15853bd8ee30d0c,18,46),(0x83040ce496f78,19,35),(0xc5d959983daea,20,39),(0x1f64572d3a1eae,20,46),(0x25b421dab6de08,20,49),(0x1f34aff6058ebee,21,52),(0x2058adc01c431e,21,53),(0x90ff04b2e3336,22,52),(0x4c19a6fe611fa6,24,53),(0x41f31ddd69e4e,24,55),(0xcf3475ab141ac,25,25),(0xc15447a41d54ca,25,29),(0x1a4c3aa4f1f784,25,43),(0x1e228d38cdcf6e2,25,54),(0x3abe3363916cd6,25,55),(0x41660bf7ab5a2,26,29),(0x72d7fd8629c732,27,29),(0x77623772f6b88e,29,29),(0x2a83c5a94ee9622,29,35),(0x6ed2a0759b26dc,29,39),(0x133fd06ea166ce,29,43),(0x59be0c81906069,29,45),(0x6187fc80037021,29,48),(0x52a7010bc5aad4,29,49),(0x8f7d0252faf49f,29,52),(0x115cce8231435f9,29,53),(0x25a9702db60776,32,53),(0x3c791dc388739a,33,53),(0xc8303dc6a9dce,35,40),(0xd15cf4104583e,35,41),(0x30ed7b215cb3062,35,44),(0x30f63b2f48b6af6,35,55),(0x29073c40cd314a,38,53),(0x1aecb61c393a08,38,54),(0x848b382a59e3,38,55),(0x1eab908201225e1,39,39),(0x1421156cdb39c55,39,54),(0xd40135477633,40,43),(0x56d49ae17925a,40,46),(0x13a73880ada8e,40,54),(0x338bc778e13fad,43,53),(0x2a4b04d2bf65f2,43,54),(0x1dad3c74c3df4a,43,55),(0x2d89a277e6de8e3,44,45),(0x3b338f506002f59,44,46),(0x1ab60a97d129e16,44,49),(0x1245c7969268707,44,52),(0x2c8eb4795ea66cf,44,53),(0xb544574da3650d,45,52),(0x1af4ea9c1691e4,46,50),(0xf3ad6a96514ad,46,54),(0x28e2cffa02ecf9,46,55),(0x1a7d75745ef5f5c,55,55)]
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
theorem conclusion : AffineWireTree.Solves t262 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N262

namespace W113Vega13.C08.N265
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t265.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,58694,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013302]⟩,⟨2,0x4253d,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0x2233f,0x1010010000112,[.raw 2 0x1df7fd7 33 0x12c027d3501c831192d012b012a1e1e281c141a3c190a180a1314120a1102ac1b]⟩,⟨2,0x32f0e,0x110100201100,[.raw 2 0x35dff5f 23 0x1350201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x43535,0x110001021011,[.raw 2 0x35fdf75 28 0x13802193564331932642e032b012a02261925321928180a0e01af17]⟩,⟨2,11414,0x110210001110,[.raw 2 0x35f7f57 8 0x12e020304012f02]⟩,⟨2,13468,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13302012d020604]⟩,⟨2,20234,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t265.length) := [(29414,0,0),(57570,0,1),(57124,0,2),(57411,0,3),(57922,0,4),(58364,0,5),(56908,0,6),(58171,0,7),(58504,0,8),(56568,0,9),(56474,0,10),(57361,0,11),(57049,0,12),(28833,1,1),(57838,1,2),(57853,1,3),(57726,1,4),(57800,1,5),(57816,1,6),(57855,1,7),(57708,1,8),(57862,1,9),(57812,1,10),(57711,1,11),(57861,1,12),(0xcc87c,1,37),(20222,1,38),(0x64b43,1,54),(0x21ba3b,1,55),(29039,2,2),(58049,2,3),(57685,2,4),(57461,2,5),(58249,2,6),(57521,2,7),(57331,2,8),(58456,2,9),(58533,2,10),(57995,2,11),(58122,2,12),(28815,3,3),(57628,3,4),(57712,3,5),(58224,3,6),(57644,3,7),(57504,3,8),(57927,3,9),(58116,3,10),(57856,3,11),(58003,3,12),(0x19d79b,3,46),(28879,4,4),(57859,4,5),(57664,4,6),(57836,4,7),(57896,4,8),(57536,4,9),(57592,4,10),(57721,4,11),(57690,4,12),(28939,5,5),(57155,5,6),(57888,5,7),(58115,5,8),(57326,5,9),(57193,5,10),(57595,5,11),(57355,5,12),(0x1b1c52,6,6),(57588,6,7),(57292,6,8),(58892,6,9),(58642,6,10),(58085,6,11),(58424,6,12),(0x21217,6,46),(28845,7,7),(57895,7,8),(57388,7,9),(57458,7,10),(57718,7,11),(57497,7,12),(29111,8,8),(56980,8,9),(57045,8,10),(57576,8,11),(57205,8,12),(29421,9,9),(59015,9,10),(58134,9,11),(58550,9,12),(0x26526,9,56),(29453,10,10),(58175,10,11),(58700,10,12),(28916,11,11),(57978,11,12),(29090,12,12),(0x207f9c,12,50),(0x9bf31,12,56),(95982,13,56),(42613,17,17),(49485,17,29),(789,20,50),(97001,20,56),(0x4cf6b,25,25),(0x37827,25,29),(0x1a7d1,25,36),(0x47d73,25,39),(0xa896b,25,44),(0xbff26,25,49),(0x9d21b,25,50),(0x51d1b,25,52),(23575,27,44),(0x7e344,28,53),(0x53b3c,29,45),(0xa2084,29,46),(0x6106e,29,49),(0x3e4f4,29,50),(0xba9a3,29,52),(0x4c56a,29,53),(85634,29,55),(0x999e0,29,56),(83674,30,44),(0x35f8e,31,44),(0x15edef,35,36),(0xa2975,35,39),(0x16d35a,35,44),(0x131dcc,35,49),(0x1462a6,35,52),(0xa5d85,35,53),(11055,36,37),(78021,37,48),(0x3ed2b,37,49),(3797,38,48),(8347,38,52),(5622,38,56),(0x1024a6,39,46),(0x9edfc,39,55),(68264,40,44),(0x18c5d,40,49),(20970,40,52),(38726,40,53),(19390,42,44),(34440,43,46),(0x1cde64,44,45),(0x163748,44,49),(0x37bc1,44,50),(0xa93b0,44,52),(0x57785,44,55),(0xb7392,44,56),(0xa44e0,45,53),(77131,46,47),(35512,46,49),(0x2a84da,46,50),(0x21b7f1,46,51),(0x154e8e,46,52),(0x279de,46,56),(0xb8098,48,54),(0x52ace,50,53),(0x22bdc,51,55),(0x24dc7,51,56),(0x7201d,52,53),(26303,53,53),(0x15fdec,53,54),(0x138e86,53,55),(0x5b872,53,56),(0xbbe6e,54,56),(0x471ac,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(818,![6,28,10,-11,-8,3,-14,-36,-2,0,-32,40,32]),(484,![38,-3,-22,-11,6,18,-29,10,24,-39,-40,-12,-26]),(675,![4,-2,-4,27,7,-22,-40,8,7,26,-3,1,4]),(241,![35,30,-30,8,8,-18,4,-35,-13,-3,40,17,-36])]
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
theorem conclusion : AffineWireTree.Solves t265 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N265

namespace W113Vega13.C08.N266
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t266
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t266.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,63548,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013302]⟩,⟨2,0x352cc,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0x25e42,0x110201010011,[.raw 2 0x35fddf5 10 0x1360224040138020304]⟩,⟨2,0x246b3,0x110100201100,[.raw 2 0x35dff5f 23 0x1350201290521051e0a1a2019051705150511050d6913]⟩,⟨2,57526,0x112001010011,[.raw 2 0x35fddf5 8 0x136020138020304]⟩,⟨2,0x237fb,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013502]⟩,⟨2,76297,0x1002110101100,[.raw 2 0x1fd775f 8 0x138020304013602]⟩,⟨2,23998,0x1001010101102,[.raw 2 0x1f7775f 16 0x1380131012c022302030a0136022404]⟩,⟨2,0x1b1cb,0x1010010000112,[.raw 2 0x1df7fd7 31 0x12c0219385f3501aa31192d012b1e1e281c141a30190a1314120a11028e19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t266.length) := [(12764,0,0),(26359,0,1),(26080,0,2),(25896,0,3),(25773,0,4),(26415,0,5),(26329,0,6),(26350,0,7),(25780,0,8),(26532,0,9),(25960,0,10),(25627,0,11),(26241,0,12),(12502,1,1),(26095,1,2),(26319,1,3),(26512,1,4),(25352,1,5),(25822,1,6),(26055,1,7),(26029,1,8),(25935,1,9),(26599,1,10),(25890,1,11),(0xf6704,1,12),(0x6411e,1,35),(0x109c38,1,50),(0x25c18,1,52),(0x57bbb,1,54),(0x2bd5d2,1,55),(12847,2,2),(25918,2,3),(25737,2,4),(26300,2,5),(25875,2,6),(25981,2,7),(26211,2,8),(26032,2,9),(25995,2,10),(26062,2,11),(25908,2,12),(12958,3,3),(25669,3,4),(26287,3,5),(25973,3,6),(25989,3,7),(26122,3,8),(25998,3,9),(25875,3,10),(26068,3,11),(26170,3,12),(0x19c8b,3,35),(0x648d6,3,46),(0x152372,3,52),(0x31d993,3,53),(76258,3,55),(0x365aa0,3,56),(12812,4,4),(26560,4,5),(26130,4,6),(26267,4,7),(25895,4,8),(26469,4,9),(25919,4,10),(25722,4,11),(26162,4,12),(12609,5,5),(25810,5,6),(25841,5,7),(25978,5,8),(25639,5,9),(26248,5,10),(26107,5,11),(25637,5,12),(12734,6,6),(25575,6,7),(26093,6,8),(25867,6,9),(25959,6,10),(26456,6,11),(26166,6,12),(0xa98f1,6,46),(12696,7,7),(26083,7,8),(25518,7,9),(25543,7,10),(26642,7,11),(26549,7,12),(0x239289,7,44),(12994,8,8),(26156,8,9),(26066,8,10),(25897,8,11),(26013,8,12),(12477,9,9),(25534,9,10),(26559,9,11),(26133,9,12),(12661,10,10),(26587,10,11),(26822,10,12),(0x7ec6a,10,49),(12660,11,11),(25409,11,12),(12464,12,12),(0x248835,12,35),(51095,13,44),(0x629c6,13,53),(0x194f7,15,44),(0x3db81,16,44),(0x429d1,17,51),(0x2b0ac,19,54),(0x961ce,20,49),(0x52fe2,20,52),(0x1a9d0,22,44),(41928,25,25),(0x29833,25,29),(12471,25,43),(0x102fc4,25,44),(0xfc2ba,25,49),(0x126d2e,25,52),(0x5fe93,29,45),(0x48cea,29,46),(0x1f8be,29,49),(0x26f36,29,50),(0x2dcf3,30,44),(83150,32,49),(0x9da1e,32,52),(40159,35,43),(0x22a8d,35,44),(0x555e6,35,52),(0xcaae9,35,53),(0xaa753,35,54),(0xaac8e,35,55),(11896,38,53),(0x47782,39,44),(0x1b7b3,39,52),(4847,40,44),(42339,40,53),(16725,43,45),(91198,43,49),(38218,43,53),(12283,43,55),(6900,43,56),(0x80104,44,44),(0xf9298,44,45),(0x1e4c57,44,55),(0x55adb,45,53),(0x2e783,46,47),(0xa1c7a,46,50),(0x155127,46,51),(0x205644,46,52),(0x1789e5,46,53),(0xce5ff,48,54),(0x2bdfa,48,55),(0x48cd1,49,54),(0x3a5e23,49,55),(0x86a43,51,55),(43216,51,56),(0x644cf,52,54),(0xcd8e9,52,55),(0x4a67b,53,53),(0x63663,53,54),(0x114888,53,55),(10088,54,54),(0xeb533,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16625,![1,2,0,-1,0,1,-1,-3,0,-3,-4,4,4]),(336,![7,24,-2,-7,2,7,-14,-31,5,-26,-36,35,40]),(661,![7,11,-8,-7,0,11,28,14,9,-40,-11,-9,-20]),(667,![26,0,-40,-19,-21,18,-30,-5,15,6,12,6,-19]),(23120,![1,1,-2,2,-2,0,4,-2,-4,0,4,3,1]),(442,![32,-36,5,10,32,-40,-16,-15,3,-30,8,15,-20])]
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
theorem conclusion : AffineWireTree.Solves t266 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N266

namespace W113Vega13.C08.N268
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t268
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t268.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x3e2f0,0x110100201100,[.raw 2 0x35dff5f 23 0x1350201290521051e0a1a2019051705150511050d6913]⟩,⟨2,5433,0x110120000110,[.raw 2 0x35dffd7 11 0x12e021934012b01261907]⟩,⟨2,0x36732,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,0x1cb43,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013302]⟩,⟨2,49773,0x1110011000211,[.raw 2 0x15f5ff5 12 0x12c020b0206060137020304]⟩,⟨2,0x22e85,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013502]⟩,⟨2,0x326b1,0x1210010100110,[.raw 2 0x1df77d7 10 0x12e0223020c06013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t268.length) := [(2777,0,0),(1758,0,1),(1721,0,2),(2304,0,3),(1158,0,4),(3502,0,5),(2955,0,6),(1721,0,7),(3008,0,8),(2204,0,9),(3973,0,10),(4924,0,11),(2328,0,12),(2123,1,1),(3769,1,2),(3706,1,3),(4467,1,4),(2510,1,5),(0x144717,1,6),(3880,1,7),(3089,1,8),(3967,1,9),(2546,1,10),(2147,1,11),(3677,1,12),(27355,1,38),(0x4d4d3a,1,44),(0x543ed,1,46),(0x348519,1,49),(0x1975a0,1,52),(2012,2,2),(3240,2,3),(4267,2,4),(2752,2,5),(3753,2,6),(3867,2,7),(3095,2,8),(3304,2,9),(2783,2,10),(2010,2,11),(3206,2,12),(2034,3,3),(3678,3,4),(3034,3,5),(1940,3,6),(3545,3,7),(3264,3,8),(0x16c8af,3,9),(2586,3,10),(2799,3,11),(4082,3,12),(92196,3,14),(0x1f5974,3,51),(14803,3,52),(0x142225,3,55),(2555,4,4),(2476,4,5),(3557,4,6),(4121,4,7),(3151,4,8),(3551,4,9),(2394,4,10),(1512,4,11),(3688,4,12),(1755,5,5),(2569,5,6),(2957,5,7),(3218,5,8),(3053,5,9),(3216,5,10),(3435,5,11),(3044,5,12),(2867,6,6),(3064,6,7),(2764,6,8),(2185,6,9),(3647,6,10),(2616,6,11),(1953,6,12),(0x32063,6,25),(0x1c55ec,6,52),(0x296478,6,54),(1953,7,7),(3140,7,8),(3709,7,9),(2554,7,10),(2092,7,11),(3563,7,12),(0x430b5b,7,44),(1590,8,8),(3096,8,9),(2985,8,10),(3069,8,11),(3273,8,12),(2144,9,9),(2519,9,10),(2699,9,11),(3960,9,12),(1788,10,10),(3724,10,11),(2607,10,12),(2237,11,11),(2799,11,12),(0x1ae97e,11,44),(0x3c3cd,11,52),(0x273e1b,11,53),(2048,12,12),(0x207ba,12,17),(0x1f1172,12,46),(0x6f437,12,51),(0x125a86,12,55),(70570,13,29),(0x488a6,13,36),(0x90072,13,44),(0x44413,13,52),(0x679f4,13,53),(0x542f4,13,55),(45909,14,29),(35848,14,53),(0x21b8d,14,56),(0x2e5be,16,44),(2059,16,52),(34830,17,20),(0x35454,19,44),(0x274ef,20,24),(3757,20,25),(0x3a937,20,35),(11677,20,38),(0x227b0,20,46),(7646,20,49),(86391,24,44),(7198,24,53),(0x40c64,25,36),(0x8b5c3,25,44),(0x1f56e,25,46),(0x1d082,25,49),(0xde8da,25,52),(0x90578,25,55),(15378,29,38),(0xe5dc0,29,46),(0x8d674,29,49),(0x6b5ad,29,56),(0x37655,31,44),(11778,31,52),(0x6a7db,32,46),(0x141135,35,51),(0x8868c,35,55),(0x916e6,36,46),(0x18b122,36,52),(0xc29e5,37,56),(48356,38,53),(47889,40,56),(12547,43,44),(0x95be9,44,45),(0x96f36,44,46),(0x55839,45,53),(0x176057,46,51),(0x237bd0,46,52),(0x149b82,46,53),(0x103d27,46,55),(0x18a9d,49,53),(0x11682a,49,54),(0x3d2f2,49,56),(0x343e1,50,56),(0x40fb6,52,52),(0x33082,52,56),(0x8f7fb,53,56),(0x1664c6,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(530,![28,-13,-25,6,-40,16,-40,-10,0,17,1,27,6]),(359,![10,40,4,6,-6,-3,29,-24,-24,-4,-1,38,6]),(630,![14,-8,-15,19,-2,4,-40,-10,9,-5,-2,13,19]),(1000,![13,40,-8,21,1,-31,26,-21,-20,22,13,40,21]),(532,![40,-30,-16,-25,-31,6,22,-25,-3,-30,22,27,-25])]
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
theorem conclusion : AffineWireTree.Solves t268 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N268

namespace W113Vega13.C08.N269
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t269
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t269.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3a086,0x110100201100,[.raw 2 0x35dff5f 23 0x1350201290521051e0a1a2019051705150511050d6913]⟩,⟨2,19337,0x1110011001211,[.raw 2 0x15f5f75 12 0x12c020b0206020308013702]⟩,⟨2,99246,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013302]⟩,⟨2,16873,0x110011001211,[.raw 2 0x35f5f75 17 0x12d0206020306013801370133012c0209]⟩,⟨2,13456,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,0x3e793,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020133020604]⟩,⟨2,62549,0x10110201110,[.raw 2 0x3dd7f57 12 0x1270201380131012c022308]⟩,⟨2,0x190f2,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013502]⟩,⟨2,7703,0x1001100110200,[.raw 2 0x1f5f5ff 17 0x13801370133012c0209012d0206020306]⟩,⟨2,2238,0x10210101110,[.raw 2 0x3df7757 10 0x1270201380131012c06]⟩,⟨2,0x25dc4,0x1010210100110,[.raw 2 0x1df77d7 10 0x138012c012706013102]⟩,⟨2,23432,0x1101201010001,[.raw 2 0x177ddfd 10 0x1380131012c06012702]⟩,⟨2,3856,0x1010010000112,[.raw 2 0x1df7fd7 23 0x12c02053705350f31052d041e041c021a041906121e13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t269.length) := [(1700,0,0),(3947,0,1),(4469,0,2),(4384,0,3),(4241,0,4),(3315,0,5),(5623,0,6),(4716,0,7),(5157,0,8),(5523,0,9),(5400,0,10),(3606,0,11),(5556,0,12),(2587,1,1),(4820,1,2),(4348,1,3),(4504,1,4),(4640,1,5),(3932,1,6),(3821,1,7),(3886,1,8),(4144,1,9),(3721,1,10),(4989,1,11),(0x42481,1,12),(53391,1,38),(2324,2,2),(4333,2,3),(4260,2,4),(5000,2,5),(4175,2,6),(3832,2,7),(3537,2,8),(3516,2,9),(3933,2,10),(5137,2,11),(4186,2,12),(2156,3,3),(4385,3,4),(4320,3,5),(4292,3,6),(4301,3,7),(4342,3,8),(4331,3,9),(4347,3,10),(4334,3,11),(4310,3,12),(0x1273e0,3,13),(0x9f245,3,20),(0x84ac4,3,21),(0x96448,3,22),(48493,3,24),(0x63f71,3,27),(0x2795f,3,38),(0x190b68,3,39),(21479,3,41),(0x149cef,3,44),(0x37384,3,45),(0xae102,3,55),(2265,4,4),(4146,4,5),(3918,4,6),(4453,4,7),(4754,4,8),(4916,4,9),(3893,4,10),(4145,4,11),(4631,4,12),(2748,5,5),(5174,5,6),(3946,5,7),(3427,5,8),(3726,5,9),(4907,5,10),(4645,5,11),(4698,5,12),(0xcc74b,6,6),(3747,6,7),(2953,6,8),(3022,6,9),(4256,6,10),(5870,6,11),(3347,6,12),(0x9a67f,6,25),(0x232f1c,6,46),(0xa6489,6,49),(0x1f4a39,6,52),(0x344ae6,6,54),(2707,7,7),(5342,7,8),(4989,7,9),(4178,7,10),(2980,7,11),(3652,7,12),(0x49a3f1,7,44),(2924,8,8),(5274,8,9),(3535,8,10),(3049,8,11),(3634,8,12),(2333,9,9),(3515,9,10),(3415,9,11),(3101,9,12),(2473,10,10),(4966,10,11),(3006,10,12),(0x1b55f4,10,46),(3031,11,11),(5478,11,12),(0x15b304,11,44),(1738,12,12),(1933,13,29),(0x6c948,13,44),(0x3d457,13,53),(0x82dc4,13,55),(64718,14,36),(0x3f69a,16,44),(11563,20,46),(0x2ca63,24,53),(0x1917c,24,55),(0xf287f,25,44),(0xebd59,25,52),(0xb14a7,25,55),(0x20e31,26,44),(6846,29,38),(0x7b946,29,44),(0x9d4a2,29,45),(0x8de50,29,46),(0x73ccf,29,49),(0x318e1,30,44),(0x4c068,32,46),(0x2d555b,35,49),(0x4522d,36,54),(3903,38,52),(40396,38,53),(52720,38,55),(0x249b1,39,44),(14112,40,49),(124,40,55),(46864,43,49),(28779,43,52),(0x1eb44d,44,45),(0x45559,44,46),(0x285e6,44,52),(0x1e780d,45,53),(0x2748c,46,47),(0x118eda,46,51),(0x2664c5,46,52),(86075,46,53),(0x1061a6,46,55),(0x114bdd,49,52),(0x15ade8,49,53),(0xf8279,49,54),(0x35f92,52,54),(0x337c1,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(405,![1,-27,-15,0,-6,1,25,34,11,6,34,-40,-29]),(518,![30,-2,-17,0,-40,16,4,10,-4,-1,-20,16,-11]),(1925,![21,1,-15,0,11,-40,19,-2,5,-1,7,19,0]),(61247,![3,-3,-3,0,0,1,-1,3,0,-3,0,-2,-4]),(343,![1,-3,-19,0,-6,3,-40,-12,10,15,14,11,11]),(314,![22,-32,-3,0,-37,0,21,-10,-10,-18,8,40,12]),(24620,![1,1,-1,0,2,-1,4,1,0,-2,1,-3,-4]),(113,![10,15,-10,0,20,-7,38,15,-1,-25,6,-29,-40]),(222,![40,1,-12,0,3,10,-39,-8,-13,-23,-29,21,-32]),(531,![24,-27,-8,0,-9,-24,3,-19,-2,16,40,10,-16]),(358,![11,-8,-14,0,8,-27,-27,23,40,29,-19,-33,-4])]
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
theorem conclusion : AffineWireTree.Solves t269 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N269

namespace W113Vega13.C08.N272
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t272.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x63005,0x1101001010021,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,0x57821,0x1010010000112,[.raw 2 0x1df7fd7 27 0x12c026431012b012a1927322332220a1e0a1c0a190a120a117d17]⟩,⟨2,81691,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,60491,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,26837,0x1001201111001,[.raw 2 0x1f7d57d 8 0x12f020304012e02]⟩,⟨2,67038,0x1001010021011,[.raw 2 0x1f77f75 25 0x1320131012c061934322f4b2e012b0126322328200a156411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t272.length) := [(21900,0,0),(44621,0,1),(44685,0,2),(43414,0,3),(43666,0,4),(42905,0,5),(43536,0,6),(43393,0,7),(43482,0,8),(43845,0,9),(43598,0,10),(42901,0,11),(43370,0,12),(21265,1,1),(43272,1,2),(43089,1,3),(45461,1,4),(43338,1,5),(43217,1,6),(43040,1,7),(43407,1,8),(43316,1,9),(43279,1,10),(43634,1,11),(43947,1,12),(21362,2,2),(43579,2,3),(44196,2,4),(44089,2,5),(43342,2,6),(43555,2,7),(43692,2,8),(42936,2,9),(43053,2,10),(44194,2,11),(43883,2,12),(36893,2,40),(0x389d2d,2,44),(21574,3,3),(43990,3,4),(43887,3,5),(43525,3,6),(43355,3,7),(43735,3,8),(43613,3,9),(43775,3,10),(44082,3,11),(44231,3,12),(0x34f13b,3,35),(0xec81c,3,46),(21083,4,4),(43468,4,5),(43752,4,6),(43929,4,7),(44039,4,8),(43501,4,9),(43203,4,10),(43590,4,11),(43540,4,12),(21783,5,5),(44030,5,6),(44014,5,7),(44148,5,8),(44512,5,9),(44033,5,10),(43364,5,11),(44062,5,12),(21688,6,6),(43452,6,7),(43886,6,8),(0x622c77,6,9),(43600,6,10),(44027,6,11),(44317,6,12),(0x2bf9b,6,14),(0x46dfa,6,24),(0x41b00b,6,35),(5348,6,38),(41834,6,43),(0x1c88ff,6,45),(0x3a0fc3,6,49),(21743,7,7),(43670,7,8),(43474,7,9),(43719,7,10),(44176,7,11),(44232,7,12),(21441,8,8),(43841,8,9),(44656,8,10),(43809,8,11),(42885,8,12),(22045,9,9),(44843,9,10),(43324,9,11),(43251,9,12),(0x3f7f5,9,29),(0x18e11a,9,44),(22295,10,10),(42727,10,11),(43966,10,12),(22239,11,11),(44565,11,12),(21423,12,12),(40646,14,29),(82657,14,32),(1523,14,43),(49507,17,29),(1412,17,46),(0x32fed,17,50),(60048,20,25),(95930,20,50),(72455,21,29),(52948,22,50),(6930,24,29),(1024,24,38),(3548,24,40),(0x59b31,24,44),(0x481ec,24,50),(0x385f0,24,52),(43013,25,25),(84682,25,29),(0x7e271,25,37),(0x419d0,25,44),(0x27685,25,49),(0x4bbb2,25,51),(0x598cb,25,52),(0x69015,26,44),(18015,27,44),(0x98b55,29,35),(17125,29,42),(0xf441f,29,49),(0x6aea5,32,35),(188,32,38),(0x7f6e1,32,46),(0x789f4,32,52),(0xc7f12,34,50),(0x1e7ade,35,36),(27477,35,40),(27627,35,43),(0x157b1e,35,46),(0xc6f9a,35,51),(0x8835b,36,48),(0x202b60,36,49),(0x4e3ec,36,52),(0x169362,37,39),(13298,37,43),(1020,38,43),(22548,39,40),(0x5094e,39,44),(0x99165,39,51),(80970,39,52),(3367,40,43),(80216,40,49),(27858,42,50),(38732,43,49),(0x21c85,43,52),(0x69f42,44,44),(0x18ad39,44,46),(0x1285b3,44,48),(0x174717,44,50),(0x97510,45,51),(0xdd18d,46,48),(0x18f674,46,49),(0xc90d7,46,52),(0x56916,48,50),(0x3b038,48,52),(0x16ca6d,49,50),(0x25008f,49,51),(0x1553b6,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1205,![25,10,-40,1,-29,25,-15,-3,22,-19,-9,10,11]),(653,![10,-7,-16,-6,-4,10,-6,-8,13,34,40,-38,-16]),(45410,![0,4,0,4,-3,0,3,3,-1,0,1,0,-4]),(372,![2,37,3,39,-31,2,32,34,-7,5,6,3,-40]),(986,![18,-2,-11,-11,20,18,-5,-13,-40,-23,19,18,-34])]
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
theorem conclusion : AffineWireTree.Solves t272 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N272

namespace W113Vega13.C08.N275
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t275
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t275.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x226a05ad765958dae0d2,0x1010010000112,[.raw 2 0x1df7fd7 33 0x12c02323401af31012b012a64233222141e141c0a1a0a1914130a120a1101e11b]⟩,⟨2,0x272e0428501e4b43b1fa,0x1010020000111,[.raw 2 0x1dfffd5 42 0x12c0201e13501e134058a320f853108b32e0828112602c5250bdc2301822001a01e02d41978180da41b]⟩,⟨2,0x11a18f29661675529ba,0x110020000111,[.raw 2 0x35fffd5 29 0x12d0219360196357d321931022803260a20321d0a191418141701fa17]⟩,⟨2,0x4e3bbcd417635815726,0x111021000011,[.raw 2 0x357dff5 39 0x1360131012e022308019b355a322d2e2d2c082b5a24082112200819461812111a101a0f02f71b]⟩,⟨2,0xd125f95648e0b200372,0x1000120111100,[.raw 2 0x1fdf55f 39 0x19b355a322d2e2d2c082b5a24082112200819461812111a101a0f02f71b01360131012e022308]⟩,⟨2,0x84457b1a853220c3a2a,0x100120111100,[.raw 2 0x37df55f 41 0x2c53502de3202c53105a32e02f72d102b0128058a230182201e1e019618018c12141105d51b013602]⟩,⟨2,0x5fc6ecb049c6d8ac4e6,0x1010010201110,[.raw 2 0x1df7f57 12 0x133020131012f012e022308]⟩,⟨2,0x17c4b91abdc495a114bc,0x110010000112,[.raw 2 0x35f7fd7 10 0x12d0201330131012f06]⟩,⟨2,0xb1f1759bb05ec7a3fb6,0x101101012001,[.raw 2 0x375ddfd 6 0x13102013302]⟩,⟨2,0x152da854acf2143d6286,0x1001010021011,[.raw 2 0x1f77f75 32 0x1320131012c064b2f642e192c012b012664233c200a1d0a190a110a0e019617]⟩,⟨2,0x2b71b79090e22ec84,0x110101000121,[.raw 2 0x35ddfdd 6 0x13002013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t275.length) := [(0x5c1033b7d0a5284ed860,2,32),(0x8b594aedef910a3d3044,6,44),(0x64f1102a69b793436bd4,11,48),(0x65c963528e6f8b58868,12,43),(0x24af9b7701b811c686092,12,48),(0x1e11b18d4500c6baedd16,12,53),(0x1c1bf767ca9d8a3c1ba6,13,48),(0xee3c19c2bc654447e10,13,49),(0x4abe927b4e1dccbc9112,15,50),(0xc8250a18487e143ac4fc,16,35),(0x68d597e02f805dcff8a0,16,49),(0x4f37bb5091c6d73e338a,16,50),(0xd0b8803afb39e7273d8,17,17),(0xec3bdce6e84e64d3920,17,29),(0x52f48f8e355459177454,17,46),(0x1746d046ff9e9e3bb292,17,50),(0x100c16aa76bc1fc0c210,18,25),(0x14527cb81ef907a9b9dc,18,50),(0x8c996816a0836c7f1cc,19,34),(0x29b244ec0a5ee4ccfb64,19,36),(0x13e79da9b9c791ec5734,20,25),(0x7ca5f290fbf5c2325488,20,46),(0x121d15a282757d007d26,20,50),(0x2746939b385a4e4269e0,22,35),(0xd451b637f23d8f5e8c,22,46),(0x3841b1a2fd4ae9b7cd7a,23,50),(0x234584f362d98a21434,24,24),(0x368bbfb52db4cf29e78,24,29),(0x26eb58ab15e415016506,24,50),(0x4960e033c507b26cbf0,25,29),(0x61f477e596b4324f6b0,25,34),(0x8d5fb71e9725da87988,25,51),(0x5f2db79bc2b7c1ab7f40,25,54),(0x1d57971b6feb9d66d652,26,46),(0x2c41111e03d5958bc224,26,54),(0x14a039e9436e04c99d34,29,29),(0x101b4df917145d85991f8,29,35),(0x2dfdf17e6014d78e4c,29,43),(0x48a8b281247dfa9bf84,29,47),(0x526f29bbea2fdfce6eea,29,49),(0x5b227c5ee25c5834b6f2,29,52),(0x58c86dbab90c5299d20,30,49),(0xd04982157c8112534a4,32,33),(0x6a78b47123c1c527e30,32,39),(0xb6718c6e006d954764,32,43),(0xf5cdeaa9b046582caf4,32,44),(0x2a27d3dcc21981f85a66,32,48),(0xf3090db535b29b272e8,32,49),(0x5b9fe6c6754913bf4dc8,32,52),(0x42c7589b0b51a02232f6,33,46),(0x651285679a19dba95562,33,50),(0x30df10f14987f35552298,34,36),(0x51a65c31b4a47e06ff6,34,43),(0xa3969df4ccaf1bd95b2,35,40),(0x1d1aa009fb57d2e583da,35,49),(0xccbf761d1afc490acf0,35,52),(0x424b63752449214a66c8,35,54),(0x1a438347b38056db5fda0,36,36),(0x2dcad4cce570dd9af06,36,43),(0x2b7a33f026290b2195b7e,36,49),(0x14f884a0992e28e48d57,37,52),(0x12612af143361e5fe752d,39,54),(0x16416fc98dbc6b9b1b,40,43),(0x4a49b4238cec184373b,40,48),(0xa1d388670d12158daa1,40,49),(0x3072e8f196bd0b9c8c9,40,52),(0x29d4b2fd10d13d03de,41,49),(0x3ac90e70ad7ad31f0af,42,50),(0x7dacbb751f0e3c82bd,43,46),(0x6be9ee166ce666af8d6,43,50),(0x74d80cc772b2316b5e5,44,45),(0x16b839cd0556ee76e1159,44,46),(0x16eb891ee5b016e5e4e3,44,50),(0x1b172ecb751a26129e63,45,51),(0x5056d195718d7cdc17a0,45,54),(0x8f03134b74b6e41754de,46,48),(0x20d7e00cf5a71e211182,46,53),(0x14f9fc50734c5e85322f4,49,54),(0x44515342a4e470d79df1,51,53),(0x7ddb54cc7b30406f4ecc,52,52),(0xc536025edc3a6797f3d,52,54)]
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
theorem conclusion : AffineWireTree.Solves t275 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N275

namespace W113Vega13.C08.N276
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t276
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t276.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1eec4,0x1010010000211,[.raw 2 0x1df7ff5 10 0x12c0201360209020606]⟩,⟨2,0x2b1e3,0x1010010000112,[.raw 2 0x1df7fd7 25 0x12c022d364b31012a05270a23081e121c121908160a127815]⟩,⟨2,0x2e1aa,0x100100111200,[.raw 2 0x37df57f 10 0x13602012c0209020606]⟩,⟨2,45343,0x101101111002,[.raw 2 0x375d57f 25 0x2d364b31012a05270a23081e121c121908160a127815012c02]⟩,⟨2,0x1f4f1,0x110010000112,[.raw 2 0x35f7fd7 10 0x12d0201330131012f06]⟩,⟨2,0x36744,0x1010010201110,[.raw 2 0x1df7f57 12 0x133020131012f012e022308]⟩,⟨2,11737,0x101201011001,[.raw 2 0x377dd7d 10 0x131020133012f012e06]⟩,⟨2,99523,0x1001010021011,[.raw 2 0x1f77f75 32 0x1320131012c064b2f642e192c012b012664233c200a1d0a190a110a0e019617]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t276.length) := [(5155,0,0),(10430,0,1),(10789,0,2),(10502,0,3),(10628,0,4),(10257,0,5),(10504,0,6),(10389,0,7),(10159,0,8),(10539,0,9),(10343,0,10),(10731,0,11),(10587,0,12),(5220,1,1),(10563,1,2),(10220,1,3),(10414,1,4),(10375,1,5),(10562,1,6),(10593,1,7),(10339,1,8),(10567,1,9),(10195,1,10),(10539,1,11),(10689,1,12),(0x68226,1,29),(66230,1,38),(0x1cced,1,40),(4868,2,2),(10341,2,3),(10301,2,4),(10827,2,5),(10371,2,6),(10500,2,7),(10960,2,8),(10314,2,9),(10662,2,10),(9984,2,11),(10186,2,12),(4800,3,3),(10136,3,4),(10564,3,5),(0x4ea3ec,3,6),(10811,3,7),(10785,3,8),(10561,3,9),(9577,3,10),(10663,3,11),(10963,3,12),(0x3641c,3,32),(0x498626,3,46),(5016,4,4),(10519,4,5),(10536,4,6),(10685,4,7),(10574,4,8),(10926,4,9),(10337,4,10),(10395,4,11),(10451,4,12),(5138,5,5),(10535,5,6),(10429,5,7),(10230,5,8),(10500,5,9),(10388,5,10),(10706,5,11),(10603,5,12),(5160,6,6),(10327,6,7),(10529,6,8),(10227,6,9),(10677,6,10),(10281,6,11),(10269,6,12),(0xe9278,6,20),(77608,6,37),(0x17c497,6,46),(0x238c80,6,51),(5129,7,7),(10410,7,8),(10170,7,9),(10764,7,10),(10396,7,11),(10284,7,12),(0x143df1,7,44),(5045,8,8),(10566,8,9),(10568,8,10),(10744,8,11),(10578,8,12),(4882,9,9),(10470,9,10),(10328,9,11),(10378,9,12),(0xa4fa3,9,29),(416,9,40),(0x1689bf,9,46),(31186,9,51),(60401,9,53),(4656,10,10),(10922,10,11),(11186,10,12),(5010,11,11),(10046,11,12),(4952,12,12),(0x827b0,12,25),(0xb9f40,12,48),(0x3d4fe5,12,49),(0x2139d5,12,54),(0x559fc,13,49),(0x5b5ae,13,52),(0x40bf8,14,44),(0x60c9d,14,53),(0x41489,15,50),(0xebe06,16,44),(0x2f34a,16,50),(0xbfe3e,17,46),(58535,18,49),(0x40c73,19,50),(0x707c4,19,53),(27808,20,46),(0x282b2,20,50),(10795,21,50),(0x26910,22,44),(77539,22,50),(0x23a46,23,50),(7959,24,36),(0x3784f,24,46),(47964,24,51),(0x2bdc8,25,29),(9707,25,40),(0x4a51d,25,44),(0x1d82b,25,53),(91990,26,44),(0x42466,26,50),(0x371b5,27,44),(0x6c0e3,29,35),(0xa02cd,29,45),(0x7dad8,29,46),(90354,29,48),(12786,29,53),(0x5ea19,30,44),(0x1b309,30,50),(0x2c067,31,50),(73033,32,32),(0x1ede3,32,46),(0x42d60,32,49),(0x379ab,32,52),(0x307c1,33,46),(0x1bbd4,33,50),(0x5d5e9,34,50),(89541,35,38),(4209,35,40),(0x1192f8,35,49),(0x36e8d,35,52),(0x12f108,36,49),(0x93381,36,54),(0x5f7a3,37,53),(0x1cea5,40,49),(30645,40,52),(14294,40,54),(2165,41,44),(4226,42,44),(6547,43,52),(15597,43,53),(0x12ca49,44,45),(0x57c4a,46,46),(0x9aa8a,49,53),(0x14efea,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1307,![1,3,-5,-6,27,1,-9,-13,6,-40,-14,1,7]),(671,![22,3,-40,-29,-21,22,-3,11,34,0,-10,-23,-7]),(859,![6,10,-13,30,7,6,-11,-12,2,-10,40,-20,-27])]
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
theorem conclusion : AffineWireTree.Solves t276 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N276

namespace W113Vega13.C08.N277
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t277
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t277.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x6745a,0x1010010000112,[.raw 2 0x1df7fd7 33 0x12c02323401af31012b012a64233222141e141c0a1a0a1914130a120a1101e11b]⟩,⟨2,681,0x121001010011,[.raw 2 0x377ddf5 10 0x1350206040134020c04]⟩,⟨2,0x19ce1,0x1121001010011,[.raw 2 0x177ddf5 10 0x135020c020606013402]⟩,⟨2,0x295b0,0x20110101100,[.raw 2 0x3fd775f 10 0x134020135020c020606]⟩,⟨2,79281,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,42312,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,42229,0x101101111002,[.raw 2 0x375d57f 33 0x323401af31012b012a64233222141e141c0a1a0a1914130a120a1101e11b012c02]⟩,⟨2,0x1f389,0x1001010021011,[.raw 2 0x1f77f75 33 0x1320131012c0619357d2f01962e192c012b01266423642014190a11140e01e117]⟩,⟨2,7087,0x1001201111001,[.raw 2 0x1f7d57d 8 0x12f020304012e02]⟩,⟨2,2438,0x101201011001,[.raw 2 0x377dd7d 10 0x131020133012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t277.length) := [(4207,0,0),(6454,0,1),(6187,0,2),(6692,0,3),(7342,0,4),(7494,0,5),(6258,0,6),(7129,0,7),(7984,0,8),(6832,0,9),(6506,0,10),(6452,0,11),(6947,0,12),(0x27b42,0,50),(3954,1,1),(7995,1,2),(8218,1,3),(6568,1,4),(7510,1,5),(8032,1,6),(7175,1,7),(6888,1,8),(6454,1,9),(7194,1,10),(7764,1,11),(7607,1,12),(0x3f4e2,1,37),(0x17f2d7,1,44),(0xa60fb,1,46),(3541,2,2),(7161,2,3),(6954,2,4),(6786,2,5),(8120,2,6),(7655,2,7),(6699,2,8),(8377,2,9),(8943,2,10),(6761,2,11),(5992,2,12),(0xcb885,2,29),(0x3c5ba5,2,44),(4249,3,3),(6055,3,4),(8028,3,5),(8215,3,6),(7631,3,7),(7539,3,8),(6370,3,9),(7845,3,10),(6679,3,11),(6648,3,12),(3988,4,4),(6582,4,5),(6507,4,6),(6935,4,7),(7085,4,8),(8120,4,9),(7107,4,10),(7013,4,11),(7269,4,12),(3903,5,5),(7446,5,6),(7518,5,7),(7524,5,8),(6334,5,9),(7251,5,10),(6813,5,11),(6644,5,12),(4101,6,6),(7210,6,7),(6773,6,8),(29185,6,9),(7431,6,10),(7789,6,11),(7554,6,12),(0x800b4,6,17),(0x106809,6,24),(0x54c81,6,26),(0x34b343,6,35),(0x624215,6,44),(0x5f84e,6,45),(3469,7,7),(7376,7,8),(6407,7,9),(6469,7,10),(7575,7,11),(8012,7,12),(3678,8,8),(6456,8,9),(6685,8,10),(7129,8,11),(6969,8,12),(3751,9,9),(6134,9,10),(8556,9,11),(8797,9,12),(82542,9,29),(0x1b3e64,9,46),(2906,10,10),(8878,10,11),(9336,10,12),(3155,11,11),(5920,11,12),(2372,12,12),(0x1b8b5,12,25),(5517,12,43),(0xdfcfd,12,48),(0x4e5494,12,50),(50054,13,24),(92706,13,48),(0x132178,13,49),(40095,14,25),(0x3df5a,14,44),(0x594b1,14,50),(0x9b359,17,44),(0x51e2b,17,46),(37215,18,50),(0x41de0,19,50),(86111,21,50),(0x3cc18,22,50),(0x48df7,23,50),(0x52b56,24,51),(62103,24,53),(51714,25,29),(0x600d5,25,37),(0x46773,25,44),(0x412a4,25,50),(8385,25,51),(0x45261,25,53),(35261,26,50),(0x56b83,29,35),(0x5fb93,29,48),(83576,29,49),(21632,29,53),(0x1bdce,31,50),(0x184fce,35,36),(24388,35,38),(64401,35,40),(0x9882c,35,44),(0x3d17d,35,46),(0x92ee9,35,49),(0x312643,35,51),(0xe4329,35,52),(0x4c8ffb,36,49),(10050,37,43),(0x1b14ef,37,48),(0xa39d8,37,49),(0x9ab02,37,52),(98,40,43),(8766,40,52),(17817,42,50),(29725,43,46),(77718,43,51),(20412,43,53),(0x1acca0,44,44),(0xbccb1,44,45),(0x12d98a,44,46),(0x2153f,44,53),(54027,46,49),(0x3a7c62,46,51),(0x3cdce,46,53),(0x1c2489,49,51),(0x784f0,49,53),(0x7390e,51,52),(0x27920,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(67732,![2,1,-2,0,-2,2,-1,-1,2,-1,-1,0,1]),(485,![0,9,-29,-12,-7,2,6,13,15,24,36,-38,-40]),(1408,![21,-30,-14,-40,27,-16,-34,-9,5,21,-16,-5,6]),(831,![40,-6,-37,15,-18,31,-15,10,35,-36,-15,-32,-20]),(1872,![3,7,-15,11,2,-8,7,18,-19,11,27,-3,-40])]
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
theorem conclusion : AffineWireTree.Solves t277 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N277

namespace W113Vega13.C08.N279
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t279
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t279.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x64549,0x1101001010021,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,0x56235,0x1010010000112,[.raw 2 0x1df7fd7 21 0x12c020a33053105270a23021e021c021a04121411]⟩,⟨2,16377,0x1010010001112,[.raw 2 0x1df7f57 35 0x12c02030405bc33042b092a7d2701fa2303c2223220281e281c5a193212281106a019]⟩,⟨2,57414,0x110010001112,[.raw 2 0x35f7f57 8 0x12d020304012f02]⟩,⟨2,47101,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,21880,0x1201001111001,[.raw 2 0x1f7d57d 10 0x1310223020c06012e02]⟩,⟨2,83413,0x1001010020011,[.raw 2 0x1f77ff5 30 0x1330132012c06012a0129012803261e2166200a1e141a0a160a13029815]⟩,⟨2,10041,0x1010210101110,[.raw 2 0x1df7757 19 0x52c0a2402200219041402100a030f0f013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t279.length) := [(35093,0,0),(70355,0,1),(69103,0,2),(69558,0,3),(68616,0,4),(70216,0,5),(69379,0,6),(69231,0,7),(70270,0,8),(69303,0,9),(69313,0,10),(69208,0,11),(69700,0,12),(34739,1,1),(68986,1,2),(69473,1,3),(69723,1,4),(69813,1,5),(69374,1,6),(69498,1,7),(69793,1,8),(69340,1,9),(69496,1,10),(69333,1,11),(69563,1,12),(35300,2,2),(69423,2,3),(71067,2,4),(68569,2,5),(69614,2,6),(69824,2,7),(68402,2,8),(69637,2,9),(69682,2,10),(69777,2,11),(69227,2,12),(0x17b3f7,2,44),(34796,3,3),(69504,3,4),(69640,3,5),(69729,3,6),(69639,3,7),(69735,3,8),(69738,3,9),(69709,3,10),(69712,3,11),(69662,3,12),(0xa33d6,3,30),(95586,3,35),(0x444c8a,3,39),(0x1c174,3,40),(80128,3,43),(0x1ba1d1,3,46),(35279,4,4),(68533,4,5),(69699,4,6),(69383,4,7),(68560,4,8),(69938,4,9),(69795,4,10),(69510,4,11),(69080,4,12),(35220,5,5),(69555,5,6),(69570,5,7),(70509,5,8),(69515,5,9),(69550,5,10),(69471,5,11),(69961,5,12),(34841,6,6),(69599,6,7),(69539,6,8),(0xab9aa9,6,9),(69832,6,10),(0x28223e,6,11),(69623,6,12),(0x2e735,6,17),(0x2083f,6,24),(0x5559f,6,34),(0x81cea,6,35),(53408,6,38),(0x45657,6,45),(0x15eff1,6,49),(0x146f6d,6,51),(35079,7,7),(69444,7,8),(68990,7,9),(68894,7,10),(70619,7,11),(69839,7,12),(35284,8,8),(69704,8,9),(69752,8,10),(69186,8,11),(69956,8,12),(35478,9,9),(71030,9,10),(68260,9,11),(69344,9,12),(35569,10,10),(68075,10,11),(69305,10,12),(35737,11,11),(69976,11,12),(34932,12,12),(0x24232b,12,51),(0x28c87,13,44),(10800,14,29),(0x40b08,14,50),(62657,17,36),(1344,17,40),(0x84247,17,44),(0x2505f,17,50),(0x4f8a2,18,50),(84350,19,44),(44088,20,44),(0x5f1dc,20,50),(49597,21,50),(0x44aa6,22,50),(41264,24,29),(5570,24,40),(0x3466e,24,44),(0x2d827,24,50),(0x1a776,24,52),(0x445ef,25,37),(0x6c4ea,25,44),(0x994f6,26,44),(0x98c1a,27,44),(500,29,31),(0xe6477,29,35),(22728,29,42),(0x50e3c,29,44),(95685,29,45),(0xd1440,29,49),(0x8cd6d,29,51),(38379,30,44),(0x7940e,30,52),(0xe10b7,32,35),(2248,32,38),(0x23e0a,32,45),(0x4cd4d,32,46),(0x5f3a6,32,51),(0x846d0,32,52),(0x2b999,33,44),(0x114e51,35,36),(0x18db3,35,40),(0x91209,35,46),(0x5d604,35,50),(22867,36,48),(0x19d29f,36,51),(0xa0b26,36,52),(0x243154,37,39),(12513,37,43),(0x139dea,37,51),(1190,38,43),(20802,38,51),(22629,39,52),(3293,40,43),(29696,40,49),(8947,43,46),(0x21c20,43,52),(0xce513,44,46),(0x1c511,46,48),(78175,46,52),(0x77271,47,50),(0x2428f7,50,51),(0x23d790,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(27613,![3,1,-4,0,-4,3,-1,1,3,-3,-3,2,2]),(413,![30,13,-38,0,-40,30,-9,11,28,-34,-34,23,17]),(755,![17,7,-22,0,-14,16,1,-20,22,26,30,-40,-1]),(0x29b29,![1,3,-1,0,-1,1,3,2,-2,-1,1,0,-4])]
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
theorem conclusion : AffineWireTree.Solves t279 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N279

namespace W113Vega13.C08.N280
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t280.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1ded3,0x1010010000112,[.raw 2 0x1df7fd7 23 0x12c02053405330a310a23021e021c021a021302121413]⟩,⟨2,60407,0x1010010001112,[.raw 2 0x1df7f57 29 0x12c02030419346433012b012a322332220a1e0a1c0a190a130a117d17]⟩,⟨2,0x27c1f,0x1010020000111,[.raw 2 0x1dfffd5 14 0x12c02013401330132020b02060a]⟩,⟨2,0x1d27f,0x1101021010011,[.raw 2 0x177ddf5 14 0x1330132012d020c02060a013402]⟩,⟨2,13684,0x101101110002,[.raw 2 0x375d5ff 29 0x19346433012b012a322332220a1e0a1c0a190a130a117d17012c020304]⟩,⟨2,21941,0x1101201010011,[.raw 2 0x177ddf5 12 0x13301320130020c08013402]⟩,⟨2,0x2511e,0x10210101100,[.raw 2 0x3df775f 12 0x13402013301320130020c08]⟩,⟨2,21090,0x10120101100,[.raw 2 0x3ddf75f 14 0x1340201330132012d020c02060a]⟩,⟨2,9189,0x1101201010001,[.raw 2 0x177ddfd 8 0x133020c04012702]⟩,⟨2,26891,0x1001020110001,[.raw 2 0x1f7f5fd 20 0x13402330132012c0223020c0c012e0206020306]⟩,⟨2,35240,0x1001021110001,[.raw 2 0x1f7d5fd 20 0x13402330132012c0223020c02060e012e020304]⟩,⟨2,70297,0x110010000112,[.raw 2 0x35f7fd7 8 0x12d02012f020304]⟩,⟨2,67230,0x101121111000,[.raw 2 0x375d57f 14 0x13401330132020b02060a012c02]⟩,⟨2,83940,0x1001010020011,[.raw 2 0x1f77ff5 30 0x1330132012c06012a0129012803261e2166200a1e141a0a160a13029815]⟩,⟨2,5049,0x101121110000,[.raw 2 0x375d5ff 20 0x13402330132012e0223020c02060e012c020304]⟩,⟨2,28354,0x1001021010011,[.raw 2 0x1f7ddf5 14 0x1330132012c0206080134020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t280.length) := [(3112,0,0),(4239,0,1),(2882,0,2),(4331,0,3),(3601,0,4),(5335,0,5),(4287,0,6),(4283,0,7),(4000,0,8),(3866,0,9),(3660,0,10),(4386,0,11),(3790,0,12),(1734,1,1),(4825,1,2),(4386,1,3),(4910,1,4),(4180,1,5),(3890,1,6),(3956,1,7),(4463,1,8),(3947,1,9),(3755,1,10),(4523,1,11),(5227,1,12),(2702,2,2),(4388,2,3),(4649,2,4),(3696,2,5),(4449,2,6),(4217,2,7),(4723,2,8),(4711,2,9),(4704,2,10),(4729,2,11),(4855,2,12),(2175,3,3),(4274,3,4),(4318,3,5),(4319,3,6),(4374,3,7),(4312,3,8),(4351,3,9),(4349,3,10),(4304,3,11),(4367,3,12),(0x49797,3,16),(0x3488d,3,28),(0xb7c7d,3,31),(50843,3,45),(0x429a9,3,52),(2289,4,4),(3985,4,5),(4637,4,6),(4669,4,7),(3827,4,8),(4779,4,9),(5384,4,10),(4390,4,11),(3406,4,12),(2405,5,5),(4130,5,6),(4254,5,7),(4186,5,8),(3967,5,9),(3716,5,10),(4381,5,11),(4423,5,12),(2197,6,6),(4520,6,7),(4363,6,8),(0x375f3,6,9),(4591,6,10),(3717,6,11),(4259,6,12),(0xea8de,6,14),(0x13c1ea,6,17),(0x47c5cb,6,35),(0x986b1,6,44),(0xea647,6,45),(0x27fec8,6,51),(2296,7,7),(4307,7,8),(4636,7,9),(4975,7,10),(3548,7,11),(3810,7,12),(2549,8,8),(4247,8,9),(3749,8,10),(4421,8,11),(5355,8,12),(2305,9,9),(4830,9,10),(3878,9,11),(4067,9,12),(0xdc46e,9,44),(0x1e77a,9,46),(2776,10,10),(3618,10,11),(3182,10,12),(2570,11,11),(5449,11,12),(3030,12,12),(0xc9bc4,12,17),(0x1ccbcf,12,35),(0x1ff45,12,43),(0x2e9e03,12,48),(0x295cfd,12,50),(0x3cd4f6,12,51),(5714,13,17),(0x9f2f0,13,35),(0x7a8d9,13,49),(0x221d0,13,50),(0x23696,13,51),(29903,14,32),(24222,14,39),(0x9c08c,14,44),(9947,14,48),(0x5fb94,14,50),(76513,15,50),(54035,17,29),(0x8a00b,18,50),(60296,20,52),(0x93b95,21,50),(0x29fcb,23,50),(20533,24,44),(0x263df,25,29),(52291,26,29),(0x2a839,26,50),(40739,27,44),(0x284cf,29,35),(0x93aea,29,48),(0x8b04c,29,49),(90592,29,51),(45801,29,52),(0x3dfd2,31,44),(0x633fc,32,35),(77284,32,44),(0x3887f,32,49),(0x1ad9f,32,50),(0x58a46,32,51),(25612,33,50),(0xea16f,35,36),(0x171d2b,35,46),(0x5fb73,35,49),(0x1b43f,35,50),(0x1a74ec,35,51),(0x101595,36,49),(0x87eee,36,50),(0xd5b16,37,39),(14406,37,43),(0x4bfab,37,48),(0xbe6e7,37,51),(13250,38,44),(15091,38,52),(24387,40,49),(9414,43,50),(0x80827,44,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(508,![19,7,-28,0,-24,22,1,3,22,-40,-33,12,25]),(1398,![16,-13,-22,0,-14,6,17,20,13,11,9,-40,-17]),(626,![17,-40,2,0,25,-2,-16,-7,-8,-12,-9,-13,10]),(5,![10,15,-14,0,-3,13,-4,-37,28,16,30,-40,6]),(697,![34,4,-18,0,-26,20,-10,-16,11,-17,-40,16,29]),(746,![40,-17,-29,0,12,14,-7,4,-32,-7,8,-11,-37])]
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
theorem conclusion : AffineWireTree.Solves t280 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N280

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve280 : AffineWireTree.Solves t280 goal := N280.conclusion
theorem solve279 : AffineWireTree.Solves t279 goal := N279.conclusion
theorem solve278 : AffineWireTree.Solves t278 goal := AffineWireTree.combine t278 l278 goal solve279 solve280
theorem solve277 : AffineWireTree.Solves t277 goal := N277.conclusion
theorem solve276 : AffineWireTree.Solves t276 goal := N276.conclusion
theorem solve275 : AffineWireTree.Solves t275 goal := N275.conclusion
theorem solve274 : AffineWireTree.Solves t274 goal := AffineWireTree.combine t274 l274 goal solve275 solve276
theorem solve273 : AffineWireTree.Solves t273 goal := AffineWireTree.combine t273 l273 goal solve274 solve277
theorem solve272 : AffineWireTree.Solves t272 goal := N272.conclusion
theorem solve271 : AffineWireTree.Solves t271 goal := AffineWireTree.combine t271 l271 goal solve272 solve273
theorem solve270 : AffineWireTree.Solves t270 goal := AffineWireTree.combine t270 l270 goal solve271 solve278
theorem solve269 : AffineWireTree.Solves t269 goal := N269.conclusion
theorem solve268 : AffineWireTree.Solves t268 goal := N268.conclusion
theorem solve267 : AffineWireTree.Solves t267 goal := AffineWireTree.combine t267 l267 goal solve268 solve269
theorem solve266 : AffineWireTree.Solves t266 goal := N266.conclusion
theorem solve265 : AffineWireTree.Solves t265 goal := N265.conclusion
theorem solve264 : AffineWireTree.Solves t264 goal := AffineWireTree.combine t264 l264 goal solve265 solve266
theorem solve263 : AffineWireTree.Solves t263 goal := AffineWireTree.combine t263 l263 goal solve264 solve267
theorem solve262 : AffineWireTree.Solves t262 goal := N262.conclusion
theorem solve261 : AffineWireTree.Solves t261 goal := N261.conclusion
theorem solve260 : AffineWireTree.Solves t260 goal := AffineWireTree.combine t260 l260 goal solve261 solve262
theorem solve259 : AffineWireTree.Solves t259 goal := AffineWireTree.combine t259 l259 goal solve260 solve263
theorem solve258 : AffineWireTree.Solves t258 goal := N258.conclusion
theorem solve257 : AffineWireTree.Solves t257 goal := N257.conclusion
theorem solve256 : AffineWireTree.Solves t256 goal := N256.conclusion
theorem solve255 : AffineWireTree.Solves t255 goal := AffineWireTree.combine t255 l255 goal solve256 solve257
theorem solve254 : AffineWireTree.Solves t254 goal := AffineWireTree.combine t254 l254 goal solve255 solve258
theorem solve253 : AffineWireTree.Solves t253 goal := N253.conclusion
theorem solve252 : AffineWireTree.Solves t252 goal := AffineWireTree.combine t252 l252 goal solve253 solve254
theorem solve251 : AffineWireTree.Solves t251 goal := N251.conclusion
theorem solve250 : AffineWireTree.Solves t250 goal := AffineWireTree.combine t250 l250 goal solve251 solve252
theorem solve249 : AffineWireTree.Solves t249 goal := N249.conclusion
theorem solve248 : AffineWireTree.Solves t248 goal := N248.conclusion
theorem solve247 : AffineWireTree.Solves t247 goal := AffineWireTree.combine t247 l247 goal solve248 solve249
theorem solve246 : AffineWireTree.Solves t246 goal := AffineWireTree.combine t246 l246 goal solve247 solve250
theorem solve245 : AffineWireTree.Solves t245 goal := AffineWireTree.combine t245 l245 goal solve246 solve259
theorem solve244 : AffineWireTree.Solves t244 goal := N244.conclusion
theorem solve243 : AffineWireTree.Solves t243 goal := N243.conclusion
theorem solve242 : AffineWireTree.Solves t242 goal := N242.conclusion
theorem solve241 : AffineWireTree.Solves t241 goal := N241.conclusion
theorem solve240 : AffineWireTree.Solves t240 goal := N240.conclusion
theorem solve239 : AffineWireTree.Solves t239 goal := AffineWireTree.combine t239 l239 goal solve240 solve241
theorem solve238 : AffineWireTree.Solves t238 goal := AffineWireTree.combine t238 l238 goal solve239 solve242
theorem solve237 : AffineWireTree.Solves t237 goal := AffineWireTree.combine t237 l237 goal solve238 solve243
theorem solve236 : AffineWireTree.Solves t236 goal := AffineWireTree.combine t236 l236 goal solve237 solve244
theorem solve235 : AffineWireTree.Solves t235 goal := N235.conclusion
theorem solve234 : AffineWireTree.Solves t234 goal := N234.conclusion
theorem solve233 : AffineWireTree.Solves t233 goal := AffineWireTree.combine t233 l233 goal solve234 solve235
theorem solve232 : AffineWireTree.Solves t232 goal := N232.conclusion
theorem solve231 : AffineWireTree.Solves t231 goal := AffineWireTree.combine t231 l231 goal solve232 solve233
theorem solve230 : AffineWireTree.Solves t230 goal := N230.conclusion
theorem solve229 : AffineWireTree.Solves t229 goal := N229.conclusion
theorem solve228 : AffineWireTree.Solves t228 goal := AffineWireTree.combine t228 l228 goal solve229 solve230
theorem solve227 : AffineWireTree.Solves t227 goal := AffineWireTree.combine t227 l227 goal solve228 solve231
theorem solve226 : AffineWireTree.Solves t226 goal := AffineWireTree.combine t226 l226 goal solve227 solve236
theorem solve225 : AffineWireTree.Solves t225 goal := N225.conclusion
theorem solve224 : AffineWireTree.Solves t224 goal := N224.conclusion
theorem solve223 : AffineWireTree.Solves t223 goal := N223.conclusion
theorem solve222 : AffineWireTree.Solves t222 goal := AffineWireTree.combine t222 l222 goal solve223 solve224
theorem solve221 : AffineWireTree.Solves t221 goal := AffineWireTree.combine t221 l221 goal solve222 solve225
theorem solve220 : AffineWireTree.Solves t220 goal := AffineWireTree.combine t220 l220 goal solve221 solve226
theorem solve219 : AffineWireTree.Solves t219 goal := N219.conclusion
theorem solve218 : AffineWireTree.Solves t218 goal := N218.conclusion
theorem solve217 : AffineWireTree.Solves t217 goal := AffineWireTree.combine t217 l217 goal solve218 solve219
theorem solve216 : AffineWireTree.Solves t216 goal := N216.conclusion
theorem solve215 : AffineWireTree.Solves t215 goal := N215.conclusion
theorem solve214 : AffineWireTree.Solves t214 goal := AffineWireTree.combine t214 l214 goal solve215 solve216
theorem solve213 : AffineWireTree.Solves t213 goal := N213.conclusion
theorem solve212 : AffineWireTree.Solves t212 goal := AffineWireTree.combine t212 l212 goal solve213 solve214
theorem solve211 : AffineWireTree.Solves t211 goal := AffineWireTree.combine t211 l211 goal solve212 solve217
theorem solve210 : AffineWireTree.Solves t210 goal := N210.conclusion
theorem solve209 : AffineWireTree.Solves t209 goal := N209.conclusion
theorem solve208 : AffineWireTree.Solves t208 goal := AffineWireTree.combine t208 l208 goal solve209 solve210
theorem solve207 : AffineWireTree.Solves t207 goal := AffineWireTree.combine t207 l207 goal solve208 solve211
theorem solve206 : AffineWireTree.Solves t206 goal := N206.conclusion
theorem solve205 : AffineWireTree.Solves t205 goal := AffineWireTree.combine t205 l205 goal solve206 solve207
theorem solve204 : AffineWireTree.Solves t204 goal := N204.conclusion
theorem solve203 : AffineWireTree.Solves t203 goal := N203.conclusion
theorem solve202 : AffineWireTree.Solves t202 goal := AffineWireTree.combine t202 l202 goal solve203 solve204
theorem solve201 : AffineWireTree.Solves t201 goal := AffineWireTree.combine t201 l201 goal solve202 solve205
theorem solve200 : AffineWireTree.Solves t200 goal := AffineWireTree.combine t200 l200 goal solve201 solve220
theorem solve199 : AffineWireTree.Solves t199 goal := N199.conclusion
theorem solve198 : AffineWireTree.Solves t198 goal := N198.conclusion
theorem solve197 : AffineWireTree.Solves t197 goal := AffineWireTree.combine t197 l197 goal solve198 solve199
theorem solve196 : AffineWireTree.Solves t196 goal := N196.conclusion
theorem solve195 : AffineWireTree.Solves t195 goal := N195.conclusion
theorem solve194 : AffineWireTree.Solves t194 goal := AffineWireTree.combine t194 l194 goal solve195 solve196
theorem solve193 : AffineWireTree.Solves t193 goal := N193.conclusion
theorem solve192 : AffineWireTree.Solves t192 goal := N192.conclusion
theorem solve191 : AffineWireTree.Solves t191 goal := AffineWireTree.combine t191 l191 goal solve192 solve193
theorem solve190 : AffineWireTree.Solves t190 goal := AffineWireTree.combine t190 l190 goal solve191 solve194
theorem solve189 : AffineWireTree.Solves t189 goal := N189.conclusion
theorem solve188 : AffineWireTree.Solves t188 goal := N188.conclusion
theorem solve187 : AffineWireTree.Solves t187 goal := N187.conclusion
theorem solve186 : AffineWireTree.Solves t186 goal := AffineWireTree.combine t186 l186 goal solve187 solve188
theorem solve185 : AffineWireTree.Solves t185 goal := N185.conclusion
theorem solve184 : AffineWireTree.Solves t184 goal := N184.conclusion
theorem solve183 : AffineWireTree.Solves t183 goal := AffineWireTree.combine t183 l183 goal solve184 solve185
theorem solve182 : AffineWireTree.Solves t182 goal := AffineWireTree.combine t182 l182 goal solve183 solve186
theorem solve181 : AffineWireTree.Solves t181 goal := N181.conclusion
theorem solve180 : AffineWireTree.Solves t180 goal := AffineWireTree.combine t180 l180 goal solve181 solve182
theorem solve179 : AffineWireTree.Solves t179 goal := AffineWireTree.combine t179 l179 goal solve180 solve189
theorem solve178 : AffineWireTree.Solves t178 goal := N178.conclusion
theorem solve177 : AffineWireTree.Solves t177 goal := AffineWireTree.combine t177 l177 goal solve178 solve179
theorem solve176 : AffineWireTree.Solves t176 goal := AffineWireTree.combine t176 l176 goal solve177 solve190
theorem solve175 : AffineWireTree.Solves t175 goal := N175.conclusion
theorem solve174 : AffineWireTree.Solves t174 goal := N174.conclusion
theorem solve173 : AffineWireTree.Solves t173 goal := AffineWireTree.combine t173 l173 goal solve174 solve175
theorem solve172 : AffineWireTree.Solves t172 goal := AffineWireTree.combine t172 l172 goal solve173 solve176
theorem solve171 : AffineWireTree.Solves t171 goal := AffineWireTree.combine t171 l171 goal solve172 solve197
theorem solve170 : AffineWireTree.Solves t170 goal := AffineWireTree.combine t170 l170 goal solve171 solve200
theorem solve169 : AffineWireTree.Solves t169 goal := AffineWireTree.combine t169 l169 goal solve170 solve245
theorem solve168 : AffineWireTree.Solves t168 goal := N168.conclusion
theorem solve167 : AffineWireTree.Solves t167 goal := N167.conclusion
theorem solve166 : AffineWireTree.Solves t166 goal := N166.conclusion
theorem solve165 : AffineWireTree.Solves t165 goal := N165.conclusion
theorem solve164 : AffineWireTree.Solves t164 goal := AffineWireTree.combine t164 l164 goal solve165 solve166
theorem solve163 : AffineWireTree.Solves t163 goal := AffineWireTree.combine t163 l163 goal solve164 solve167
theorem solve162 : AffineWireTree.Solves t162 goal := AffineWireTree.combine t162 l162 goal solve163 solve168
theorem solve161 : AffineWireTree.Solves t161 goal := N161.conclusion
theorem solve160 : AffineWireTree.Solves t160 goal := AffineWireTree.combine t160 l160 goal solve161 solve162
theorem solve159 : AffineWireTree.Solves t159 goal := AffineWireTree.combine t159 l159 goal solve160 solve169
theorem solve158 : AffineWireTree.Solves t158 goal := AffineWireTree.combine t158 l158 goal solve159 solve270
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
    have v2 : Valid t2 x := by
      refine push_valid 38 t1 ⟨l1, false⟩ x v1 ?_
      change 0 ≤ evalLinear l1 x
      rw [e1]
      exact hpos 3207 (by decide)
    have e2 : evalLinear l2 x = signedMass w 3462 := eval_mask w 3462 l2 (by decide +kernel)
    have v3 : Valid t3 x := by
      refine push_valid 38 t2 ⟨l2, false⟩ x v2 ?_
      change 0 ≤ evalLinear l2 x
      rw [e2]
      exact hpos 3462 (by decide)
    have e3 : evalLinear l3 x = signedMass w 3214 := eval_mask w 3214 l3 (by decide +kernel)
    have v17 : Valid t17 x := by
      refine push_valid 38 t3 ⟨negLinear l3, true⟩ x v3 ?_
      change 0 < evalLinear (negLinear l3) x
      rw [evalLinear_neg, e3]
      exact neg_pos.mpr (hneg 3214 (by decide))
    have e17 : evalLinear l17 x = signedMass w 3399 := eval_mask w 3399 l17 (by decide +kernel)
    have v18 : Valid t18 x := by
      refine push_valid 38 t17 ⟨l17, false⟩ x v17 ?_
      change 0 ≤ evalLinear l17 x
      rw [e17]
      exact hpos 3399 (by decide)
    have e18 : evalLinear l18 x = signedMass w 5286 := eval_mask w 5286 l18 (by decide +kernel)
    have v158 : Valid t158 x := by
      refine push_valid 38 t18 ⟨negLinear l18, true⟩ x v18 ?_
      change 0 < evalLinear (negLinear l18) x
      rw [evalLinear_neg, e18]
      exact neg_pos.mpr (hneg 5286 (by decide))
    exact solve158 x (fun j => hw.nonneg _) (weights_mass w hw) v158
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
