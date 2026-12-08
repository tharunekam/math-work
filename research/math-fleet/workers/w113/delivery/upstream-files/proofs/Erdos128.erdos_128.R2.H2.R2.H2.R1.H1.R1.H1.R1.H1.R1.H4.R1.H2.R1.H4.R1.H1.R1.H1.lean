import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
def t7442 := AffineClosure.positive t7441 l7441
def l7442 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t7443 := AffineClosure.positive t7442 l7442
def l7443 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t7444 := AffineClosure.positive t7443 l7443
def l7444 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t7445 := AffineClosure.positive t7444 l7444
def l7445 : Linear 13 := ![1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t7446 := AffineClosure.positive t7445 l7445
def l7446 : Linear 13 := ![1,1,-1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t7447 := AffineClosure.positive t7446 l7446
def l7447 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t7448 := AffineClosure.positive t7447 l7447
def t7449 := AffineClosure.negative t7447 l7447
def l7449 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7450 := AffineClosure.positive t7449 l7449
def t7451 := AffineClosure.negative t7449 l7449
def l7451 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t7452 := AffineClosure.positive t7451 l7451
def t7453 := AffineClosure.negative t7451 l7451
def l7453 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7454 := AffineClosure.positive t7453 l7453
def t7455 := AffineClosure.negative t7453 l7453
def l7455 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t7456 := AffineClosure.positive t7455 l7455
def t7457 := AffineClosure.negative t7455 l7455
def t7458 := AffineClosure.negative t7446 l7446
def l7458 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t7459 := AffineClosure.positive t7458 l7458
def t7460 := AffineClosure.negative t7458 l7458
def t7461 := AffineClosure.negative t7445 l7445
def l7461 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t7462 := AffineClosure.positive t7461 l7461
def l7462 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t7463 := AffineClosure.positive t7462 l7462
def t7464 := AffineClosure.negative t7462 l7462
def l7464 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t7465 := AffineClosure.positive t7464 l7464
def t7466 := AffineClosure.negative t7464 l7464
def t7467 := AffineClosure.negative t7461 l7461
def l7467 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,1,1,-1,1]
def t7468 := AffineClosure.positive t7467 l7467
def l7468 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t7469 := AffineClosure.positive t7468 l7468
def l7469 : Linear 13 := ![1,1,1,-1,-1,-1,-1,-1,1,-1,1,1,1]
def t7470 := AffineClosure.positive t7469 l7469
def l7470 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t7471 := AffineClosure.positive t7470 l7470
def t7472 := AffineClosure.negative t7470 l7470
def t7473 := AffineClosure.negative t7469 l7469
def t7474 := AffineClosure.negative t7468 l7468
def l7474 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t7475 := AffineClosure.positive t7474 l7474
def t7476 := AffineClosure.negative t7474 l7474
def t7477 := AffineClosure.negative t7467 l7467
def l7477 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7478 := AffineClosure.positive t7477 l7477
def t7479 := AffineClosure.negative t7477 l7477
end W113Vega13.C00

namespace W113Vega13.C00.N7448
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7448.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x684a6,0x110101001112,[.raw 2 0x35ddf57 8 0x133020604012d02]⟩,⟨2,0x23640,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1d355,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b0201340209020606]⟩,⟨2,86869,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,89139,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,27801,0x1001020110001,[.raw 2 0x1f7f5fd 30 0x12d0214354632143103271e2408210820261f0e1d10191618640601a519]⟩,⟨2,59510,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020133020604]⟩,⟨2,44910,0x1001020111001,[.raw 2 0x1f7f57d 10 0x12d0203040131020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7448.length) := [(1289,0,0),(2989,0,1),(2308,0,2),(3138,0,3),(2351,0,4),(2073,0,5),(2756,0,6),(3043,0,7),(2577,0,8),(3019,0,9),(2889,0,10),(2059,0,11),(2849,0,12),(1679,1,1),(1460,1,2),(2873,1,3),(2740,1,4),(2274,1,5),(1957,1,6),(3008,1,7),(1990,1,8),(2896,1,9),(3870,1,10),(1346,1,11),(3688,1,12),(1377,2,2),(1608,2,3),(2496,2,4),(3738,2,5),(2330,2,6),(1850,2,7),(2849,2,8),(1601,2,9),(2257,2,10),(3240,2,11),(1512,2,12),(0x5b845,2,18),(0x847b8,2,29),(65104,2,36),(0x4cb8f,2,39),(0x74599c,2,51),(0x9244e,2,52),(1674,3,3),(2289,3,4),(2381,3,5),(2312,3,6),(3231,3,7),(2729,3,8),(2586,3,9),(3738,3,10),(1318,3,11),(2628,3,12),(0x367ff,3,14),(85354,3,21),(0xbbc44,3,24),(0x63c4c,3,45),(0x28a364,3,46),(0x5f219,3,47),(0x15bfa6,3,48),(1414,4,4),(2890,4,5),(2627,4,6),(2269,4,7),(2291,4,8),(2202,4,9),(2738,4,10),(2344,4,11),(2491,4,12),(1637,5,5),(3915,5,6),(1738,5,7),(3089,5,8),(1612,5,9),(970,5,10),(2927,5,11),(945,5,12),(1341,6,6),(2129,6,7),(3114,6,8),(1244,6,9),(2785,6,10),(1989,6,11),(1195,6,12),(0xfac90,6,24),(0x10ad07,6,29),(0x20cde2,6,46),(1662,7,7),(2447,7,8),(3241,7,9),(3385,7,10),(1874,7,11),(3359,7,12),(1655,8,8),(1947,8,9),(2115,8,10),(2508,8,11),(1281,8,12),(1769,9,9),(3737,9,10),(2413,9,11),(4129,9,12),(50452,9,24),(0x208338,9,36),(1389,10,10),(1623,10,11),(3887,10,12),(2188,11,11),(2266,11,12),(0x5ae78,11,53),(2575,12,12),(61706,14,24),(84541,14,25),(0x1cdb9,14,29),(54237,14,36),(0x5d3de,14,50),(42921,14,51),(0x42385,14,52),(24168,14,53),(55735,15,53),(0x1fb7f,16,53),(51038,17,53),(14626,18,50),(0x2e00e,20,50),(0x1a106,21,24),(0x4f20f,21,25),(24605,21,29),(97212,21,36),(88635,21,52),(78460,22,36),(0x1bcf8,22,50),(16238,22,52),(0x1b525,23,29),(0x3ef49,23,46),(0x5d800,23,50),(0x769cb,23,53),(0xe3a89,24,35),(0x851bb,24,46),(61037,25,29),(0x88dab,25,45),(0x30458,25,53),(63725,26,29),(0x37f48,26,53),(77699,27,50),(0x1cd37,28,29),(95401,29,31),(8938,29,32),(13226,29,33),(15067,29,38),(77496,29,44),(47978,30,53),(75920,31,53),(95521,32,36),(8570,32,39),(0x2292a,32,46),(0x6fbee,32,51),(0x5b9aa,32,52),(0x3dd49,33,46),(0x1fe8e,33,53),(0xfa1f2,36,46),(3177,40,50),(1430,41,50),(0x4fc20,44,50),(0xa0f6a,45,45),(0x89b97,45,50),(0x25bfe,45,52),(0xd8005,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(42040,![0,1,0,1,3,2,-2,-4,-4,1,-1,2,1]),(792,![12,8,-13,11,-11,-39,-26,22,-10,36,16,6,40]),(445,![9,-6,-30,-11,-1,25,-24,0,-4,-17,40,-20,1]),(0x374e0,![1,-1,1,1,-4,-2,2,2,3,2,1,-1,1]),(192,![9,30,-29,11,10,-5,-9,11,-18,5,38,-40,29]),(163,![39,-14,4,9,8,-19,-40,-4,6,-5,-4,12,12]),(237,![19,1,-14,38,-12,3,20,21,30,-9,15,-40,-31]),(38713,![4,1,3,2,-2,-4,-1,-1,3,1,-1,0,4])]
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
theorem conclusion : AffineWireTree.Solves t7448 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7448

namespace W113Vega13.C00.N7450
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7450
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7450.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x64f3e,0x110101001112,[.raw 2 0x35ddf57 8 0x133020604012d02]⟩,⟨2,1486,0x110101021110,[.raw 2 0x35ddf57 8 0x136020104012d02]⟩,⟨2,48518,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b0201340209020606]⟩,⟨2,52412,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1a99f,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1ab29,0x110101021100,[.raw 2 0x35ddf5f 21 0x1360205340532052d021d021a0219021802130f11]⟩,⟨2,2872,0x110121001110,[.raw 2 0x35ddf57 27 0xf360f32053101270a240221081f021d0619021802172817012d02]⟩,⟨2,25024,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,93197,0x1010101112,[.raw 2 0x3f77757 8 0x135020304012f02]⟩,⟨2,0x1ddbb,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,22376,0x110020001110,[.raw 2 0x35fff57 30 0x13202323519317d2f192d042a01291e200a1d141b3c1932185a1702de19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7450.length) := [(28214,0,0),(56986,0,1),(56344,0,2),(56295,0,3),(56674,0,4),(56582,0,5),(56356,0,6),(56557,0,7),(56378,0,8),(56436,0,9),(56205,0,10),(57385,0,11),(57271,0,12),(27410,1,1),(55520,1,2),(57683,1,3),(56600,1,4),(56470,1,5),(56215,1,6),(57447,1,7),(56878,1,8),(57060,1,9),(57201,1,10),(56353,1,11),(55437,1,12),(27385,2,2),(56668,2,3),(56659,2,4),(56585,2,5),(56752,2,6),(57909,2,7),(56511,2,8),(56390,2,9),(56795,2,10),(57141,2,11),(56433,2,12),(27892,3,3),(56706,3,4),(56629,3,5),(56872,3,6),(56449,3,7),(56331,3,8),(56226,3,9),(56132,3,10),(57114,3,11),(57673,3,12),(0xa08da,3,14),(0x15adc6,3,24),(0x103750,3,44),(0x45d96c,3,46),(0x30210a,3,47),(68908,3,49),(28082,4,4),(56213,4,5),(57219,4,6),(57254,4,7),(56903,4,8),(56761,4,9),(57037,4,10),(56129,4,11),(56776,4,12),(28186,5,5),(57821,5,6),(57534,5,7),(57040,5,8),(56531,5,9),(57329,5,10),(55561,5,11),(56314,5,12),(28139,6,6),(55970,6,7),(56387,6,8),(56229,6,9),(56580,6,10),(56342,6,11),(55036,6,12),(0x56ced,6,23),(0x1719f7,6,24),(0x2e04e8,6,29),(0x208ee,6,44),(0x319bb0,6,46),(0x13a873,6,52),(25003,6,53),(27401,7,7),(56320,7,8),(56357,7,9),(56026,7,10),(56726,7,11),(56046,7,12),(28175,8,8),(56371,8,9),(56243,8,10),(57017,8,11),(56720,8,12),(28256,9,9),(56039,9,10),(57611,9,11),(57549,9,12),(28108,10,10),(56870,10,11),(56446,10,12),(28142,11,11),(57354,11,12),(28201,12,12),(0x409dd,12,47),(0x42828,13,50),(0x1b641,14,29),(0x4017d,14,36),(22956,14,39),(34016,14,50),(0x3026d,14,51),(0x1ba28,14,52),(72289,17,52),(23304,18,24),(0x1e082,18,54),(692,20,39),(0x677d1,20,46),(3004,20,51),(0x7b11c,21,36),(8595,21,39),(0x3b0dc,21,50),(11446,22,50),(0x1dbc3,23,50),(0x186a8,24,29),(15921,24,39),(0x1b4d1,24,46),(0x2943c,24,47),(61581,24,50),(0x30803,24,51),(0x27cf2,25,29),(0x76190,25,35),(0x45f80,25,46),(0x9031a,26,50),(1930,27,39),(34603,27,50),(69924,28,50),(0x5dee0,29,44),(0x8fd43,29,45),(0x30dbf,29,47),(0x33530,29,49),(27551,29,50),(0xa1436,29,54),(0x1ccf2,32,46),(0x2839c,33,46),(76221,35,45),(0xb72d3,36,44),(0x19855f,36,46),(0x2e9fbf,36,54),(59212,39,51),(57591,39,53),(0x1ad0a,39,54),(0xcc523,43,46),(30727,43,52),(7715,44,52),(0x67695,45,50),(0xc6964,45,52),(0x470e2,46,53),(0xe4db3,46,54),(32417,47,47),(0x288e3,47,52),(35693,49,51),(0x1dbe5,50,50),(0x135749,50,54),(0x144b5d,51,51),(0x134d6f,51,53),(0x2a8693,51,54),(0x32a14,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1057,![10,-40,-27,22,-12,-18,5,36,12,15,21,-12,-13]),(531,![17,8,40,11,-11,-15,6,-13,13,18,12,-30,-1]),(565,![15,-4,-2,9,-7,-28,-32,-7,1,25,-12,31,40]),(1156,![8,-25,5,23,17,21,-38,-31,-4,8,-5,6,-40])]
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
theorem conclusion : AffineWireTree.Solves t7450 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7450

namespace W113Vega13.C00.N7452
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7452
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7452.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x674ea,0x110101001112,[.raw 2 0x35ddf57 8 0x133020604012d02]⟩,⟨2,0x22b89,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370136012b06012c02]⟩,⟨2,16698,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201370136012c06]⟩,⟨2,0x2889a,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013602]⟩,⟨2,0x18e8e,0x1011010200011,[.raw 2 0x1d77ff5 10 0x134020904012b020604]⟩,⟨2,0x1d35d,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1370136012c06012b02]⟩,⟨2,16534,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020133020604]⟩,⟨2,3809,0x1001020111001,[.raw 2 0x1f7f57d 10 0x12d0203040131020604]⟩,⟨2,9878,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13602012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7452.length) := [(8639,0,0),(16441,0,1),(16417,0,2),(16577,0,3),(16093,0,4),(16660,0,5),(16091,0,6),(16353,0,7),(17105,0,8),(16302,0,9),(16809,0,10),(16352,0,11),(16472,0,12),(8869,1,1),(17863,1,2),(15959,1,3),(16448,1,4),(15686,1,5),(16794,1,6),(16167,1,7),(16736,1,8),(17071,1,9),(15788,1,10),(16537,1,11),(17280,1,12),(9547,2,2),(15924,2,3),(15383,2,4),(16062,2,5),(16538,2,6),(15503,2,7),(17935,2,8),(17121,2,9),(15637,2,10),(16419,2,11),(17018,2,12),(0x35f81,2,39),(0x4e1e7,2,51),(8531,3,3),(16657,3,4),(16650,3,5),(16496,3,6),(16839,3,7),(16396,3,8),(16490,3,9),(16987,3,10),(16673,3,11),(16492,3,12),(0x9d406,3,14),(0x16ef20,3,24),(99002,3,32),(0x1879c9,3,45),(0x2b4af5,3,46),(0x58d4a,3,47),(0xe8008,3,48),(9001,4,4),(16166,4,5),(16461,4,6),(17293,4,7),(14845,4,8),(16726,4,9),(16330,4,10),(16919,4,11),(17190,4,12),(9204,5,5),(16081,5,6),(15735,5,7),(16991,5,8),(15397,5,9),(17182,5,10),(16596,5,11),(14844,5,12),(8736,6,6),(17356,6,7),(16249,6,8),(17198,6,9),(16478,6,10),(16381,6,11),(16967,6,12),(0x2541c,6,20),(0x5676a,6,23),(0x1e0ca7,6,24),(0x1f696b,6,29),(0x1bd01,6,44),(0x2e4bf4,6,46),(0x3d8d92,6,47),(15036,6,49),(0x1925b,6,51),(0x1221d5,6,52),(74631,6,54),(8972,7,7),(15655,7,8),(17023,7,9),(16877,7,10),(16445,7,11),(17111,7,12),(9334,8,8),(16084,8,9),(16646,8,10),(16151,8,11),(15968,8,12),(8952,9,9),(16083,9,10),(16610,9,11),(17512,9,12),(0x16c054,9,47),(0x1b6f48,9,51),(8705,10,10),(16349,10,11),(15998,10,12),(0x5f7d7,10,50),(8409,11,11),(16632,11,12),(9140,12,12),(0x18888,14,29),(0x790a1,14,36),(65962,14,50),(0x24396,14,52),(0x52ef3,18,55),(0x3e87d,20,50),(80077,21,29),(0x40c4a,21,36),(74730,21,47),(0x2bd62,21,50),(0x21e4c,21,51),(0x5512d,21,54),(0x2a761,22,50),(0x4a149,23,29),(0x25e53,23,55),(0x10a36b,24,46),(0x61b38,24,47),(0x3470c,24,50),(20563,24,51),(32310,25,29),(0x1df9c,27,29),(0x8566b,27,50),(0x5e77e,28,50),(24460,29,32),(0x230b2,29,33),(5067,29,38),(0x1c73d,29,44),(0x5a151,29,45),(0x28d8e,29,47),(0x38c10,31,55),(18569,32,39),(0x10c504,32,47),(34552,32,50),(51294,32,54),(2221,33,39),(0xd1797,33,46),(0x81759,33,50),(0x991fb,36,55),(743,39,55),(14558,40,50),(0x855ec,45,47),(0x598fd,45,52),(0x24b384,45,54),(0xf1135,47,50),(0x47477,47,55),(0x4a49c,50,55),(0xc75d5,51,51),(0xfaa36,51,55),(0x1cbc35,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(312,![15,-24,-3,10,-31,-14,11,37,40,13,32,-26,-9]),(104,![1,28,40,-16,-16,-19,5,-10,27,1,-20,-7,16]),(850,![16,-16,12,12,-39,-25,4,17,40,25,-7,5,3]),(7094,![1,4,4,-3,-1,-1,0,-1,0,0,2,-3,3]),(174,![10,37,40,-33,-13,-6,-2,-12,4,0,20,-31,27]),(1288,![1,-7,8,-8,-25,40,-4,-20,24,-21,7,-6,-40]),(1266,![1,16,40,-4,-19,-5,-6,-23,14,26,-13,3,7]),(1041,![15,-3,-6,12,-40,-7,28,20,21,8,28,-17,8]),(1310,![38,20,-2,-14,8,-27,-25,9,-17,-8,7,-12,40]),(809,![31,-16,-2,12,-13,20,-40,-32,34,-37,15,1,-15])]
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
theorem conclusion : AffineWireTree.Solves t7452 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7452

namespace W113Vega13.C00.N7454
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7454
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7454.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x22f41,0x1001010121100,[.raw 2 0x1f7775f 25 0x13802053705340f320f2f1e24062104200c1d061902133215]⟩,⟨2,0x36d1f,0x110101001112,[.raw 2 0x35ddf57 8 0x133020604012d02]⟩,⟨2,3387,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,34117,0x100101211100,[.raw 2 0x37ddd5f 10 0x12b0206040136020a04]⟩,⟨2,0x1f7fb,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013602]⟩,⟨2,29327,0x1210010000011,[.raw 2 0x1df7ff5 27 0x1360132012f0605380a37053202210420021d021b021708111413]⟩,⟨2,47938,0x1001120111100,[.raw 2 0x1f5f55f 28 0x12a01290128012701261421141a461801af1101370132012f020608]⟩,⟨2,85052,0x1201100111100,[.raw 2 0x1f5f55f 31 0x538053605330532052f052d052b021d021406110f1501370132012f020608]⟩,⟨2,51032,0x1011010200011,[.raw 2 0x1d77ff5 10 0x136020a04012b020604]⟩,⟨2,0x26127,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,14498,0x1110101010002,[.raw 2 0x15dddff 8 0x12f020135020304]⟩,⟨2,54024,0x1110101011002,[.raw 2 0x15ddd7f 8 0x12f020304013502]⟩,⟨2,27951,0x1010101112,[.raw 2 0x3f77757 8 0x135020304012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7454.length) := [(19031,0,0),(38014,0,1),(38604,0,2),(38270,0,3),(37651,0,4),(38413,0,5),(38253,0,6),(38293,0,7),(38613,0,8),(38200,0,9),(38257,0,10),(37898,0,11),(38018,0,12),(19396,1,1),(38346,1,2),(38135,1,3),(38518,1,4),(38661,1,5),(37964,1,6),(37106,1,7),(37494,1,8),(37818,1,9),(37382,1,10),(38851,1,11),(38283,1,12),(19181,2,2),(38152,2,3),(38028,2,4),(37767,2,5),(38205,2,6),(38242,2,7),(38275,2,8),(38188,2,9),(38155,2,10),(38015,2,11),(38585,2,12),(19055,3,3),(38242,3,4),(38114,3,5),(38225,3,6),(38131,3,7),(38238,3,8),(38137,3,9),(38204,3,10),(38156,3,11),(38068,3,12),(0x3f199,3,23),(0xed6c8,3,24),(0x764c6,3,29),(0xedefb,3,32),(0xf3bca,3,33),(0x1992b1,3,36),(0x73794,3,43),(0x276bd6,3,45),(0x33956a,3,47),(0x861ee,3,48),(0x4d359,3,50),(19511,4,4),(38876,4,5),(37795,4,6),(37123,4,7),(37200,4,8),(37788,4,9),(37380,4,10),(39011,4,11),(38041,4,12),(18916,5,5),(37957,5,6),(37856,5,7),(37331,5,8),(38045,5,9),(37807,5,10),(38659,5,11),(38714,5,12),(19171,6,6),(38666,6,7),(38587,6,8),(38391,6,9),(38564,6,10),(37835,6,11),(38225,6,12),(0x90390,6,20),(0x9b147,6,24),(0xaff74,6,29),(0x1aa92,6,31),(0x1c782,6,39),(0x1a2dfd,6,46),(0x155d89,6,47),(0x2772cf,6,50),(0x151b9f,6,51),(0x15ba2e,6,55),(19805,7,7),(39754,7,8),(38684,7,9),(39472,7,10),(36974,7,11),(37474,7,12),(19696,8,8),(38752,8,9),(39330,8,10),(37019,8,11),(38342,8,12),(19158,9,9),(38660,9,10),(37775,9,11),(37867,9,12),(41018,9,39),(0x17fa93,9,50),(19614,10,10),(37231,10,11),(37875,10,12),(26972,10,47),(0x3e355,10,55),(19578,11,11),(38403,11,12),(18839,12,12),(0x116c87,12,24),(0xba4b7,12,33),(0x293155,12,51),(0xeb61f,12,55),(0x6cece,12,56),(17099,17,32),(25726,17,56),(0x1a3c1,18,29),(19467,18,32),(0x330d1,20,51),(9457,21,39),(0x5d348,21,47),(3652,21,51),(0x49a99,21,55),(0x1d74c,22,36),(0x68e5f,22,50),(0x21c6c,22,52),(89878,22,54),(0x4bf87,22,55),(28660,23,47),(0x955d6,24,46),(0x45bb9,24,50),(0x1951e,25,29),(43716,25,47),(98867,29,29),(6028,29,32),(0x60e07,29,36),(11137,29,39),(0x232a0,29,47),(4763,29,50),(0x64d64,29,55),(0x3abcd,31,46),(0x66051,31,50),(0x1e23b,32,32),(70268,32,43),(18790,32,47),(0x5104a,33,46),(60497,33,50),(7878,38,47),(25050,39,47),(61192,39,56),(8472,40,47),(0x44af3,44,47),(0x46406,46,50),(0x14bbd4,46,51),(0x53fc7,47,55),(0x2592b,50,50),(0xa95aa,50,51),(0x2e861c,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(27108,![1,-2,0,0,-3,-1,1,4,4,1,3,-3,-1]),(449,![7,-23,3,1,-27,-15,12,40,37,14,32,-31,-7]),(1135,![23,22,40,-1,-30,-6,3,-17,13,-7,-16,-8,24]),(1656,![20,12,-18,1,13,-35,-6,23,-23,10,3,-2,40])]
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
theorem conclusion : AffineWireTree.Solves t7454 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7454

namespace W113Vega13.C00.N7456
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7456
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7456.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x8e1d210effa084,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0xadb2047ad6572dc,0x110021000011,[.raw 2 0x35fdff5 28 0x1370132012f020608012a01290128012701261421141a461801af11]⟩,⟨2,0x69734ca806b2f70,0x110021001011,[.raw 2 0x35fdf75 37 0x1370132012f020602030a23390a350a311430052f282d012a0e200c1d0c193418020e6919]⟩,⟨2,0x62f3e1342d26e78,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x36383be4067bcfc,0x110100211100,[.raw 2 0x35dfd5f 27 0x5340532052f052e0f2b0620041d04180416020d19150136020604]⟩,⟨2,0x10db3702d4d784f4,0x110101011120,[.raw 2 0x35ddd5f 21 0x539053202210220021d021902180a030a11013602]⟩,⟨2,0x433080e214094a8,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013602]⟩,⟨2,0x36e6e2b891d4144,0x1211010000011,[.raw 2 0x1d77ff5 14 0x1360132012f020908012b020604]⟩,⟨2,0x3920e9542d131a4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x5f161d86340b034,0x1001010110102,[.raw 2 0x1f775df 10 0x12d0202040138020304]⟩,⟨2,0xbbd3e00b8a4924,0x1001010111102,[.raw 2 0x1f7755f 10 0x12d0203020206013802]⟩,⟨2,0x4708fd1cd90bac,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x530bc67ecba9d84,0x1011010200011,[.raw 2 0x1d77ff5 10 0x134020904012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7456.length) := [(0x328f7d7df43bedc0,3,13),(0x257e9718ddf46e98,3,15),(0x30a13600b1408c4c,3,26),(0x4744eb6ec163b580,3,29),(0xad4d2404e466c620,3,32),(0x1e16510085f191d0,3,33),(0x10e39abddbf3aa2,3,40),(0x45ca0ab1eaa876ca,3,45),(0x27cdb52ee1c659c,6,38),(0x4468001b68501a88,12,33),(0xd316ed2b1357de4,13,47),(0xdfd05f57a68774,14,14),(0x15d16edf9bca7328,14,22),(0x416ec8d46baf830,14,46),(0x38d79dd195470bc,14,47),(0x349de3f2531c628,14,50),(0x7bfb5a0869a30a0,14,55),(0x2d682cdbda7fe694,14,56),(0x9eaa3f065c5716c,14,57),(0x8a0448518d1a530,17,29),(0x54ef9907b454300,17,45),(0x36dcd42824f8410,18,29),(0x32efb4b20555d3c,18,50),(0x535a152a0bb4b98,20,47),(0xaa6ead50903094,21,38),(0x1350f9c7c7411314,21,46),(0x2c08e80bacdd5f98,21,55),(0x21e613287a246338,21,56),(0x392ac01deff9994,21,57),(0x6f457adc8f5cd3c,22,22),(0x2ed509031b86e298,22,24),(0x7470c0ebe82580,22,40),(0x473bb273d1a4428,22,45),(0x1532487859dd570,22,50),(0x1b6aa5117c3aef4,22,55),(0x4344379f3dfcdf64,22,56),(0xfd8dd67b788eb60,23,29),(0x13b931ce26350a50,23,47),(0x1566af3ffcf295b0,24,24),(0xfa66dc7202509d0,24,32),(0xd8caeba2d0d2020,24,33),(0x270f2df6769391dc,24,46),(0x3cea7586c3b53c54,24,56),(0x7d63c9aa35e10e8,24,57),(0xabeb71f7f88904,25,25),(0xacaf159e28a0fb8,25,29),(0x1921a31cc06c5c40,25,35),(0x112d80c22ef6935c,25,57),(0x17c6f01bdd62f094,28,50),(0x343d1c70cc4c1ec,29,29),(0x7f5102dd96d93b8,29,32),(0x3d03055be410420,29,33),(0x1787f6633b746b64,29,43),(0x19adad71983c49ec,29,47),(0x1458368748933452,29,50),(0x3049eb5be5255d54,29,56),(0x1d37e265d8712ff8,31,47),(0x5bf963fe6636074,32,32),(0x5944e656d27c0d00,32,56),(0x288209ff30ae9460,33,46),(0xf7db9b64cffd504,33,47),(0x2454a7fa6d3c1c24,33,50),(0x21bd4889ac3524e4,33,54),(0x17dd247d392ae250,33,56),(0x2870f6ffbe356f8,39,47),(0x38a552783293e79,39,50),(0x869a4508e501d2,40,47),(0x13ff0441273da34,40,50),(0x1a4e4cd15fb5212f,44,50),(0xebe4f0ae8723da,45,57),(0x2a4d69a1c2109e7,50,50),(0x3826c59f9f275269,50,51),(0x6765d77b97713e2,50,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2789824ae2f810,![4,0,3,0,-1,-2,-3,-3,0,0,-4,3,0]),(0x11c98cbb4cf5791c,![1,3,-2,0,0,-4,1,2,1,3,0,-1,0]),(0x3c4d5da7fa0ac4c,![2,0,2,0,-4,0,0,-2,-2,2,-1,3,4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t7456 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7456

namespace W113Vega13.C00.N7457
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7457.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x6c659585643b7c5444b7e066,0x110100211100,[.raw 2 0x35dfd5f 27 0x5340532052f052e0f2b0620041d04180416020d19150136020604]⟩,⟨2,0x71e3c1385cf002bdb5f672a6,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013602]⟩,⟨2,0x5d90fe5dba5bd661d7dac602,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b0201340209020606]⟩,⟨2,0xa46ae1d4d3e8aa15df11ecce,0x100101211100,[.raw 2 0x37ddd5f 10 0x12b0206040134020904]⟩,⟨2,0x13bc86ac05d9a9f19b112bbbc,0x110021000011,[.raw 2 0x35fdff5 28 0x1370132012f020608012a01290128012701261421141a461801af11]⟩,⟨2,0x373fa7958a5617dcfbb1a204,0x1110101011002,[.raw 2 0x15ddd7f 8 0x12f020304013502]⟩,⟨2,0xe97c20bfaf86a624f2fedff4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x367743c9e65772a164c31ed8,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0xac10d13fa7364dbe67975fb4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x7bfdea972c73b3f5a5d3b9e0,0x1001010110102,[.raw 2 0x1f775df 10 0x12d0202040138020304]⟩,⟨2,0x3c5d3b7d8597e73dde39b188,0x1110201010001,[.raw 2 0x15fddfd 21 0x12f0205380a37053202210418021402110a060a11]⟩,⟨2,0x6f00e0c4fa4b4778779be480,0x1110101010002,[.raw 2 0x15dddff 8 0x12f020135020304]⟩,⟨2,0x1f5921bc42ec378a7e98b114,0x1011010200011,[.raw 2 0x1d77ff5 10 0x134020904012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7457.length) := [(0x558d4f878b6c0d61bbd759c78,3,13),(0x27309c313f9db57b44f07d448,3,15),(0x1785a1db904c207fd3f1b9580,3,25),(0x1b440decda630d96bc926cb8,3,26),(0x94a3747465736da037b9f4c10,3,33),(0x2edcf90d2b760fd91146febfc,3,45),(0xbbab7690160fb2109c3997f0,12,33),(0xbf565b49ed9eb324e27bd20a,13,57),(0x7119ad7d47a630d16f231010,14,14),(0x4f5d2e268fb09c4167b6958,14,22),(0x193b2b5d14cbc4037b61795d4,14,50),(0xcbc29f6a5d0c80e50424b820,14,56),(0xb5bf5c1a547748daae017c8c,17,29),(0x6278d37cd4974f550560b408,17,32),(0x5cce86b85a1dda387f5a083c,18,29),(0x9b08dfd5d5fa87df83574140,18,33),(0xe016d9be0d679b7fd43561c,18,47),(0x51b1c59c4c1df63bc7ebb40a,18,57),(0x186ab6465d503a091ce0a2f0,20,24),(0xe64c84affd9aad1ed0d3720e,20,57),(0x52b0f711fd84f777b7540e80,21,21),(0x36950e7d2565a725fb19beb0,21,22),(0xab67cc8193b99d464fe1b44,21,39),(0x10228a683de696b0637612c18,21,46),(0x52887fff3271bd24128094da0,21,56),(0x37f426fa0d5e288db9c96e6c,22,22),(0x1c6a15258ced502104fb160a0,22,24),(0xb44cbefc10dad939b38ff23c,22,45),(0x53e0004529e18346009a1cf0,22,50),(0xe01a04c6406a8f731eadd0e0,22,52),(0x24da90888c1b99cc8e0c01f5c,22,55),(0x42bf51b639e8bbe8a50ec59c,22,56),(0x116172db051fbe06cd467ec98,23,29),(0x165cfdac11c057600e637c124,23,47),(0xa7d856cc18650653f28fb648,24,29),(0x14709448806cfcb5a8dc2c6e,24,39),(0x2d5b101dea141add0af9ea8de,24,46),(0x173568caeccd314fbec4880ac,24,52),(0x6a8f5dcc4f0e923d31d2265c,24,54),(0x7b452c42bed1a5d6310e5af2,24,55),(0x101410bcd0521405fb2d352b8,24,56),(0x171bebb9ee01e17ffb3c20e7c,25,29),(0xbae87dcec378fa040aa8c728,25,57),(0x215ff180998632dac0927c4ac,28,50),(0x72bfa6ec0dbfddd7e1cef810,29,29),(0x65141776c96ee18b66c17484,29,32),(0x6172cb6c0515bf9f5e622a,29,39),(0xc227a1d551553e21e197018,29,40),(0x82b151aabbd03a5df8975304,29,43),(0x32a9f20a5123d265cabc15f56,29,50),(0x5c47ed162884cf3ca460810e6,29,56),(0x106506374bb8637851a812552,31,50),(0xd36d1de87cbf1bc5e8f3e458,32,32),(0x7511d54f54b73f968e0149670,32,56),(0x1463550ebfdb5543e8caa8940,32,57),(0x1a0f26c87bafc9b504cad3ae0,33,35),(0x30ad05bea9718f2cb29b540,33,39),(0x2e4ca44af92e7151c1068d6dc,33,46),(0x24da063865f66ee6cab69f2a2,33,50),(0x47203678cab30140d1e0ff608,33,54),(0x1d079e93f0a3d9056f9c88178,33,56),(0x1d28ba1fde77443d01637def,39,50),(0x29b2f630be94b44ded4dc43f,39,57),(0xceb48032365517f8c89b94c,40,57),(0x68da1c24ecb9cf384b56fa734,46,50),(0x7eaf8d2e0c4e0f7daaa7ea538,47,51),(0x22463cc6fefd45c5762a78136,47,55),(0xb6911b793e14cc194f600504,47,56),(0x9aeca48e3a759ff1c82153e4,50,50),(0x26c411647ad1be878ac98777,50,51),(0x7f4ff1690f1a6fb5664da3657,50,56),(0x19e2d0c394c31abbab5fba710,52,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x21546daae6f1cc7e43a7bcc4,![3,-3,4,-1,-2,2,0,-3,-3,-1,-2,4,-2]),(0x3cef2e1f9dc3ed416af86280,![2,-2,2,-1,-2,3,2,-1,-4,-2,-1,2,0]),(0xcf8e4931fbbece2761e750,![4,40,-10,-25,-20,-1,17,17,-20,22,-6,-18,-4]),(0x21620cfdc178ca3d41f3fc8,![4,18,-6,4,-6,-15,-23,21,8,10,6,-25,40]),(0xf2808e79a7d2e735de1814,![5,-39,14,0,-26,-8,20,26,20,24,40,-21,-13])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t7457 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7457

namespace W113Vega13.C00.N7459
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7459
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7459.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0xabe1c,0x110101001112,[.raw 2 0x35ddf57 8 0x133020604012d02]⟩,⟨2,0x3c46a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,28725,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,20357,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7459.length) := [(13696,0,0),(27767,0,1),(27445,0,2),(27457,0,3),(26802,0,4),(26479,0,5),(25981,0,6),(25313,0,7),(26783,0,8),(26221,0,9),(25955,0,10),(25318,0,11),(26022,0,12),(13097,1,1),(26247,1,2),(27642,1,3),(25516,1,4),(25574,1,5),(27104,1,6),(27315,1,7),(27879,1,8),(25847,1,9),(26529,1,10),(25364,1,11),(25850,1,12),(13179,2,2),(27153,2,3),(25553,2,4),(25677,2,5),(27120,2,6),(27177,2,7),(27694,2,8),(25814,2,9),(26447,2,10),(25637,2,11),(26163,2,12),(0x9d2ea,2,29),(13723,3,3),(27432,3,4),(26810,3,5),(25344,3,6),(25120,3,7),(25864,3,8),(26680,3,9),(26142,3,10),(25421,3,11),(25894,3,12),(55423,3,24),(0x2f7714,3,46),(0x8a57e5,3,47),(0xa544a,3,49),(0x34c73c,3,52),(13529,4,4),(26522,4,5),(25653,4,6),(26602,4,7),(25753,4,8),(27258,4,9),(26838,4,10),(26327,4,11),(25820,4,12),(13222,5,5),(26181,5,6),(26939,5,7),(26118,5,8),(26865,5,9),(26787,5,10),(26486,5,11),(26075,5,12),(13702,6,6),(26417,6,7),(27281,6,8),(25422,6,9),(25903,6,10),(26548,6,11),(26903,6,12),(0x200f3e,6,24),(0x2c1ca7,6,29),(0xbda44,6,36),(0x32f59,6,49),(12792,7,7),(25942,7,8),(26178,7,9),(25989,7,10),(26989,7,11),(26993,7,12),(13834,8,8),(25150,8,9),(25601,8,10),(25802,8,11),(26770,8,12),(13709,9,9),(26851,9,10),(26758,9,11),(26207,9,12),(13257,10,10),(26752,10,11),(26603,10,12),(72871,10,24),(13761,11,11),(26895,11,12),(13411,12,12),(0x7d3ba,12,21),(0xa83e5,12,32),(85232,14,50),(21926,15,50),(0x56f68,17,50),(85076,18,21),(29978,19,21),(0x21b28,19,50),(13891,20,21),(74407,20,22),(31659,20,32),(0x23aaf,20,33),(59065,20,47),(9279,20,48),(0xb1e15,20,50),(0x58bfe,20,51),(0x2a652,20,52),(0x32155,21,29),(0x17a228,21,36),(45747,21,39),(0xc90ef,21,51),(0xa1842,22,46),(0x333e9,23,50),(78113,24,29),(22169,24,39),(0x98ba4,24,46),(0x60c08,24,50),(71466,24,52),(0x39779,24,53),(30352,25,29),(0x43efb,25,32),(0xe5568,25,46),(0x40bc4,25,49),(0xb2c0f,25,53),(3504,27,50),(0x1e0ba,29,32),(65231,29,33),(0x87b59,29,45),(0xd6857,29,47),(0x26237,29,48),(0x7b72c,29,52),(1681,29,53),(0x826d1,31,50),(20096,32,39),(0x476a4,32,45),(0x16a2e4,33,46),(0xa5604,33,50),(0x38a92,33,53),(16721,36,39),(0x712eef,36,46),(0x591ee1,36,47),(0x452b5b,36,52),(0x2f8e4,36,53),(91692,39,47),(15960,39,48),(3753,39,49),(0x1b4ab,39,52),(22225,42,50),(0x37534,44,49),(0x86bbe,45,53),(0x2237cd,46,46),(0x7c377,46,51),(0x1652e4,46,52),(0x5ce9b,47,51),(0xb459d,47,52),(0x1b5ccd,48,53),(0x180bcd,50,51),(0x3b1132,51,52),(0x20993,51,53),(0x502cb,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(59110,![2,-4,-3,2,-2,-2,1,4,2,0,2,-1,-1]),(276,![19,-40,-31,25,-18,-19,12,40,19,3,16,-6,-12]),(6350,![2,3,3,1,-2,-1,2,0,4,-3,-2,-2,0]),(1663,![23,29,26,7,-20,-14,22,-3,40,-30,-15,-25,-1]),(1726,![15,-8,12,5,-5,-25,-14,-14,3,7,16,12,40]),(296,![31,10,2,40,21,5,-26,-16,-11,15,3,-25,-20])]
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
theorem conclusion : AffineWireTree.Solves t7459 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7459

namespace W113Vega13.C00.N7460
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7460
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7460.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x61553,0x110101001112,[.raw 2 0x35ddf57 8 0x133020604012d02]⟩,⟨2,0x4762e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,88836,0x1210101110,[.raw 2 0x3f77757 8 0x135020104012f02]⟩,⟨2,3210,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,54969,0x110121001110,[.raw 2 0x35ddf57 29 0x2de320b27042602de2428216e1f461d2819461803f40604f115012d02]⟩,⟨2,63699,0x1001210101100,[.raw 2 0x1f7775f 21 0x135020c040532052f052e0a240221041d04190f0f]⟩,⟨2,98213,0x110201010011,[.raw 2 0x35fddf5 21 0x532052f052e0a240221041d04190f0f0135020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7460.length) := [(18163,0,0),(36544,0,1),(36452,0,2),(36044,0,3),(36546,0,4),(36683,0,5),(36047,0,6),(36440,0,7),(36270,0,8),(36729,0,9),(36352,0,10),(36585,0,11),(36422,0,12),(18825,1,1),(37455,1,2),(35738,1,3),(36558,1,4),(36794,1,5),(36284,1,6),(35624,1,7),(36546,1,8),(35839,1,9),(35645,1,10),(36777,1,11),(36626,1,12),(18592,2,2),(35583,2,3),(36711,2,4),(36844,2,5),(36007,2,6),(35687,2,7),(36418,2,8),(36086,2,9),(35739,2,10),(36902,2,11),(36506,2,12),(18055,3,3),(36747,3,4),(36626,3,5),(35754,3,6),(36755,3,7),(35977,3,8),(37219,3,9),(37011,3,10),(36904,3,11),(36067,3,12),(0x1949e,3,14),(0x2811e,3,21),(0x1c1c24,3,45),(0x2af17b,3,46),(0x5ddcc2,3,47),(0x343b8,3,49),(0x28488d,3,50),(0x290e7a,3,52),(0x233ad7,3,53),(18102,4,4),(36372,4,5),(36805,4,6),(36635,4,7),(36716,4,8),(36397,4,9),(36388,4,10),(36149,4,11),(36653,4,12),(18169,5,5),(36847,5,6),(36327,5,7),(36757,5,8),(36093,5,9),(36241,5,10),(36294,5,11),(36616,5,12),(17792,6,6),(36329,6,7),(35890,6,8),(37025,6,9),(36624,6,10),(37102,6,11),(0x246332,6,12),(0x122732,6,24),(0x1ad98d,6,29),(0x9bf582,6,36),(0x1f18b6,6,51),(18450,7,7),(36192,7,8),(36933,7,9),(37051,7,10),(36458,7,11),(36256,7,12),(18058,8,8),(36677,8,9),(36359,8,10),(36914,8,11),(36386,8,12),(18230,9,9),(36882,9,10),(36020,9,11),(36475,9,12),(18594,10,10),(36372,10,11),(36308,10,12),(55926,10,18),(0x269e9,10,25),(18109,11,11),(36656,11,12),(18187,12,12),(0x1f68a,12,21),(0x114859,12,47),(0x16b1e3,12,51),(0x1e1ef,12,52),(0x7a81c,12,53),(0x39a2b,14,50),(68022,16,50),(0x620f3,17,50),(38359,18,21),(82450,18,24),(0x19a53,18,32),(25764,19,50),(0x40ea8,20,46),(0x3c21d,20,50),(8778,21,25),(36359,21,29),(0xac3a9,21,36),(48025,21,39),(0x90d42,21,51),(11819,24,39),(0xc9716,24,46),(72202,24,53),(34888,25,29),(0x614a6,25,32),(0x329ed,25,35),(64067,25,45),(37892,25,52),(0x7f952,26,50),(509,29,29),(0x47e57,29,35),(0x642a2,29,48),(0x5cebb,29,52),(0x646cb,31,50),(0x2acb3,32,36),(1648,32,39),(0x24f1a,32,44),(0xbff2e,32,46),(0x21c76,32,53),(0x211e2,33,36),(0x7ea84,33,46),(24769,33,50),(0x59e5f,33,51),(0x210e94,35,35),(0x2182c,35,45),(0x342667,36,46),(0xf12d8,36,47),(0x1b8182,36,50),(0x1f40e5,36,52),(10214,39,45),(54909,39,47),(45927,39,50),(0x1d31f,39,52),(18411,39,53),(11026,40,52),(0x4ef66,46,47),(0x18ecd7,46,51),(0x25caa,46,52),(0x2f6cc,46,53),(0x850d8,47,47),(0x54097,47,51),(0x5648f,47,52),(0x42d2d,50,51),(11799,50,52),(72828,51,51),(0x12f432,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(786,![3,40,35,-22,1,10,-4,-27,6,-21,-30,7,7]),(249,![16,4,15,34,-15,-17,40,8,24,-22,-1,-25,11]),(96,![24,-6,9,38,11,4,-13,-18,-40,5,-6,8,33])]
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
theorem conclusion : AffineWireTree.Solves t7460 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7460

namespace W113Vega13.C00.N7463
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7463
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7463.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0xbe9da,0x110101001112,[.raw 2 0x35ddf57 6 0x13502012d02]⟩,⟨2,67232,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,60123,0x110020000111,[.raw 2 0x35fffd5 23 0x13002323301271e2404210a1d0a180e17041050034b13]⟩,⟨2,82159,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,9723,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7463.length) := [(53662,0,0),(0x1a4db,0,1),(0x1a48a,0,2),(0x1a473,0,3),(0x1a32c,0,4),(0x1a503,0,5),(0x1a38f,0,6),(0x1a4e6,0,7),(0x1a4de,0,8),(0x1a5c4,0,9),(0x1a3d1,0,10),(0x1a31f,0,11),(0x1a336,0,12),(0xbfd6a,0,50),(53549,1,1),(0x1c4514,1,2),(0x1a336,1,3),(0x1a5a4,1,4),(0x1a352,1,5),(0x1a46b,1,6),(0x1a243,1,7),(0x1a14c,1,8),(0x1a0c9,1,9),(0x1a58c,1,10),(0x1a5ff,1,11),(0x1a6a0,1,12),(0x5e53b,1,14),(0x10c0aa,1,21),(0x785b3,1,48),(53694,2,2),(0x1a3b1,2,3),(0x1a532,2,4),(0x1a402,2,5),(0x1a3c5,2,6),(0x1a367,2,7),(0x1a2d2,2,8),(0x1a3bd,2,9),(0x1a46d,2,10),(0x1a471,2,11),(0xc96019,2,12),(0x5e9ac,2,20),(0x2f1b13,2,36),(0x1c1f7,2,39),(53784,3,3),(0x1a3f7,3,4),(0x1a358,3,5),(0x1a4ee,3,6),(0x1a480,3,7),(0x1a428,3,8),(0x1a334,3,9),(0x1a45a,3,10),(0x1a43c,3,11),(0x1a470,3,12),(0x71009,3,14),(0x2346d5,3,24),(0xeda10,3,49),(0x290319,3,52),(53706,4,4),(0x1a53d,4,5),(0x1a32f,4,6),(0x1a44e,4,7),(0x1a4e7,4,8),(0x1a5c1,4,9),(0x1a329,4,10),(0x1a32f,4,11),(0x1a322,4,12),(53663,5,5),(0x1a45e,5,6),(0x1a303,5,7),(0x1a2c4,5,8),(0x1a1ef,5,9),(0x1a47c,5,10),(0x1a52a,5,11),(0x1a541,5,12),(53755,6,6),(0x1a4e9,6,7),(0x1a521,6,8),(0x1a5cb,6,9),(0x1a403,6,10),(0x1a380,6,11),(0x8bb17f,6,12),(0xd7152f,6,36),(53788,7,7),(0x1a372,7,8),(0x1a2a1,7,9),(0x1a50c,7,10),(0x1a4ab,7,11),(0x1a502,7,12),(53494,8,8),(0x1a19b,8,9),(0x1a601,8,10),(0x1a58e,8,11),(0x1a65b,8,12),(53062,9,9),(0x1a5c1,9,10),(0x1a658,9,11),(0x1a760,9,12),(0x14a2b9,9,36),(53614,10,10),(0x1a2f9,10,11),(0x1a265,10,12),(53650,11,11),(0x1a29f,11,12),(53450,12,12),(0x125fba,12,53),(64576,13,29),(0xad752,14,50),(0x2aa09,15,46),(0x515ea,15,50),(0x73f5e,16,46),(21927,17,20),(72426,17,24),(0x56d1c,17,29),(0x3ad98,17,36),(0x583a1,17,46),(0x29e07,17,50),(0xaf49e,18,52),(53000,19,21),(84820,19,46),(0x1b48e,19,50),(0x4062b,19,51),(0x21547,20,24),(0x3e072,20,51),(0xcabe4,20,52),(0x430c5,21,29),(1496,21,39),(0x72ddd,21,46),(0x213fc,21,50),(91103,23,29),(19666,23,39),(0xdf36b,23,46),(0xcf33b,24,36),(6870,24,39),(64177,24,46),(0x1a248,24,50),(0xdd17c,24,53),(0x44c9d,25,25),(41442,25,44),(0x10a2d9,25,45),(0x430f4,25,48),(0x5fc13,25,50),(0x83d74,25,51),(0xb44fa,25,52),(0x3ffb3,26,29),(0xa9139,26,46),(0x9ab15,26,50),(92311,27,29),(10474,27,39),(0x68286,29,31),(0x31d24,29,32),(0x1d051,29,33),(4873,29,38),(0x66ac4,29,47),(0x684ca,29,51),(0x59db6,29,52),(92387,30,46),(0x52d94,31,46),(8195,32,39),(0x3fb08,32,50),(0xaf77f,33,46),(0x530a8,33,50),(0x31eb7a,36,52),(0x2a4e8,36,53),(3337,39,45),(10419,39,51),(16463,39,52),(0xe609a,45,51),(0x281691,45,52),(0x157460,47,50),(0x118b51,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1166,![12,-40,-22,30,-23,-27,29,39,26,5,16,-13,-11]),(69642,![3,1,2,4,-1,-2,0,-2,0,2,-1,2,2]),(392,![10,15,30,-16,-6,-14,21,5,33,-40,-29,-3,-3]),(792,![12,-28,-6,-6,14,-15,11,-13,-26,-40,18,19,28])]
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
theorem conclusion : AffineWireTree.Solves t7463 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7463

namespace W113Vega13.C00.N7465
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7465
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7465.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x9eb303c2df3a43f5,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013502]⟩,⟨2,0x8955b929081ca5bf,0x110101020111,[.raw 2 0x35ddfd5 21 0x536053002210220021d021902180a0f0135020304]⟩,⟨2,0x132fa58e2ecf90d25,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013502]⟩,⟨2,0x7c83798429d445d2,0x110101020011,[.raw 2 0x35ddff5 26 0x1e341e321e2e012978241621241d181901911101350203020206]⟩,⟨2,0x4cf2793f6eee27ad,0x110120001111,[.raw 2 0x35dff55 21 0x53205300a24021f021d0218021602120a11013302]⟩,⟨2,0x1786f67b1b938d3e3,0x1001010121100,[.raw 2 0x1f7775f 26 0x13502030202061e341e321e2e012978241621241d1819019111]⟩,⟨2,0x5a51b452ee9ed1b6,0x110120000111,[.raw 2 0x35dffd5 21 0xa300a24011d011b0118011401120a0f0133020304]⟩,⟨2,0x575f8f99a188c6c3,0x210010000111,[.raw 2 0x3df7fd5 27 0x1300214350534052b01270a240421041d0219081204111e032317]⟩,⟨2,0x55c40deb7197cd79,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x105a08f6afcd272ae,0x1201101111000,[.raw 2 0x1f5d57f 27 0x14350534052b01270a240421041d0219081204111e032317013002]⟩,⟨2,0x1866ada1f3616970,0x1201101110001,[.raw 2 0x1f5d5fd 29 0x5340f2f232d052b012a0620021d061b02170e130e1208115f19013202]⟩,⟨2,0x76bf1ee5842f673a,0x1001120110001,[.raw 2 0x1f5f5fd 21 0xa2d0a24011d011b0118011401120a0f0132020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7465.length) := [(0x67277d73d0a764f8,0,39),(0x4572b004c3ca794f0,0,50),(0x7d982a5bde25a6c30,1,17),(0x225bf2b0b82bd909e,1,22),(0x85cb7d89e5db48480,1,33),(0x28af3c16843cefc5a,1,54),(0xa4da2bd2b58cd01f,2,39),(0x55b44e49a50b2f015,2,50),(0x1229f59d74db2cb0e,3,16),(0x7356847125c3ae8c,3,40),(0x8a4814a26ce3fd8a,3,41),(0x71a7e2dd64833b346,6,20),(0x2b3e60898ec5ba1a6,6,23),(0x1faa53a285701ed10,6,24),(0x3ad0324a2e12e5f5c,6,36),(0x865ef4775e363c3d,6,42),(0x28b0bdf2bcfd90e4,9,20),(0x176d6f82dab187d9,16,46),(0x99f7c39d4a7f6f56,17,19),(0x1f7f3939c0572ad95,17,54),(0xd4a564577ba9eeae,18,29),(0x122ab42b1e963ff86,18,46),(0x452c6f404dbb1593f,18,52),(0x7969dd50f66ebaaec,18,53),(0x14b1c43b1feddd4fe,19,22),(0xd1d1a8a90e235c30,19,33),(0x2877bc848f8765f34,19,35),(0x3242cc744e5a0332d,19,46),(0xb1248014b45e65a8,20,21),(0x72a3b34a77934f2,20,23),(0x1bbf10b7cc6f5874,20,29),(0x635855b18c96553a3,20,46),(0x204d6a811d22f1d13,20,52),(0x13a15ff9a64aad7fb,20,54),(0x155f27d8c4d536018,21,29),(0x1e40eb596d72d9f8e,21,36),(0xe2f1e771b80c3b4f,21,53),(0xfab15801612b5912,22,25),(0xce4efae7a14ec9f0,22,26),(0x299bd12282e7f3af2,22,50),(0x3b6bd4cf22870031c,22,52),(0x137809675a369f12d,22,53),(0x2bfe696fc4b1ee66,23,23),(0x9f26268051d31d8,23,24),(0x6107c5581720d1d2,23,29),(0x37fe80984cd6713a,23,52),(0x2149cb927c3ad4fde,24,24),(0xf91c88f3534d2fd,24,39),(0x388bcfae0aeb92959,24,46),(0x1284af00eb179aa17,24,52),(0x8ec9c3620941e0e8,25,25),(0x1b172c423b884f6e4,25,29),(0x1b747376174387b94,25,54),(0x220e683dac5d18909,26,50),(0xdc7f2c7b20d1c026,26,52),(0xb01cb944ec14a38,27,39),(0x1cda5fa7d97800302,27,50),(0xe06d9ef8e8207979,28,46),(0x1e942bd21d2021b76,29,29),(0x50913811d06e2068,29,32),(0x4d0a9ed234d58f03e,29,36),(0x19e8222c24ea7e80,29,39),(0x1d2d9dadf4b565e74,29,52),(0x22a40b614240139d3,29,54),(0x21965e4daf7673a30,31,46),(0x157a7391a02eef6d3,31,50),(0x247a95fedc346661d,31,52),(0x7fcd1bc35a20f9af,31,53),(0xa154a19cae2773eb,32,54),(0x7b3e0d8aa0e5619db,33,46),(0xd6739f9a90794f09,33,50),(0x3b5cb21d874f109cb,33,52),(0x87949dbb1c22a51f,35,54),(0x6b2e62869ae16091,36,52),(0x1f936a546b31e2bd,39,46),(0xa98f14924c70a95,39,54),(0x2c53cad500b7ad8f,40,46),(0x741d1f025c9b25350,50,54),(0x3d61e8376090c4d15,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t7465 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7465

namespace W113Vega13.C00.N7466
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7466
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7466.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0xa7a2782b5ac0,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013502]⟩,⟨2,0x12627dc81c7be,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013502]⟩,⟨2,0xd6756fe98030,0x1001010121100,[.raw 2 0x1f7775f 35 0x53605340532021a0418021502110f0f1e341e321e2e012978241621241d1819019111]⟩,⟨2,0x687911d8454,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1214e3f7c932e,0x1201101111000,[.raw 2 0x1f5d57f 27 0x5361435053401270a240621021d02130812041114032317013002]⟩,⟨2,0x342f8abc54aa,0x210010000111,[.raw 2 0x3df7fd5 27 0x1300205361435053401270a240621021d02130812041114032317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7466.length) := [(0x1c013bb78eb6,0,39),(0x640f27cc9c3e4,1,17),(0x1480e97bebd6c,1,18),(0xd1b45f524eea2,1,22),(0x3a78dbc8cbfa,1,29),(0xa2ed1c317e8b4,1,33),(0x13e68ea68aaa,2,39),(0xdd2b4cf47c610,3,24),(0xaad8c323f0cc,3,29),(0x7199c2f8bff6,3,42),(0x186d08f50a6b2,3,46),(0x4a7d81402132a,3,48),(0xd817032522368,3,52),(0xd6e56962cc26c,3,53),(0x7fd013ec8f20,6,20),(0xfefb146b2344,6,24),(0x596306ec145dc,6,27),(0xd1fa9b7931862,6,29),(0x2277fd2721ab4c,6,36),(0x1ce682aa197dc,12,17),(0x77697dc7d2700,12,33),(0x119480bc4970,14,24),(0x164e34ae7110,17,17),(0x200bb71d174c,17,19),(0x1bc4c45168dc,17,39),(0x6eeffb0d0d5e,17,46),(0x1b99bf733bd8e,17,53),(0xad37ca52ea04,18,20),(0x17b4d083198a4,18,25),(0x7b0763e2b07e,18,29),(0x5532779e01566,18,46),(0x5086d80bc648e,18,52),(0x21a99277634e6,18,54),(0x76ddde8761a8,20,21),(0x338720798430,20,23),(0x4f7b2bf31d1a,20,29),(0x6d8196d2740,20,42),(0x431f2581ff074,20,46),(0xa926eb43527c,20,51),(0x1d15ac2212d30,20,52),(0x4bb8a9b227a,20,54),(0x175fd998676,21,29),(0xaab209393864,21,36),(0x1e8cb958d2a,22,25),(0x42f03666290c,22,36),(0xfc4c48e81b3,22,39),(0xb01c6b266145,22,46),(0xc62ee2dc7585,22,50),(0x1029555ffe883,22,51),(0x2e0a5ff416823,22,52),(0x86c65c7064a9,22,53),(0x1b84579d7484e,22,54),(0xcd3d79ef5f5c,24,24),(0x233cb45493c8,24,31),(0x28d546aa6b6cc,24,46),(0x74522279d806,24,52),(0x97c3b5aad0b6,25,29),(0xac2ddf3e7de2,29,29),(0x6ac053155b48,29,33),(0x2395125bf3f4,29,36),(0x186b85010ec31,29,46),(0x11ed63fe8393,29,52),(0x12054b7fe4a34,31,36),(0x230c14920f200,31,46),(0x2a82dceb0d618,31,50),(0xd0e543ff9cd2,31,52),(0x8d330134d200,31,54),(0x138b833bcad48,33,36),(0x6264fbb976a9e,33,46),(0x303605bc8a48,33,48),(0x23f7deb00aa32,33,50),(0x1f2bfb315188e,33,52),(0x297f4145dfa0,36,39),(0x8706cd75b1d2,36,50),(0x747f69c5c0b16,36,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6b1c071e8b04,![2,0,-4,1,-1,1,0,0,1,0,0,0,1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t7466 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7466

namespace W113Vega13.C00.N7471
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7471
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7471.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5525a2ccad3ead1ea95c3a,0x110101000112,[.raw 2 0x35ddfd7 8 0x13602012d020304]⟩,⟨2,0x723bd222ef0c070917e770,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,0xfbf65479ddd80cfc6f74,0x110101021110,[.raw 2 0x35ddf57 8 0x138020104012d02]⟩,⟨2,0x5305d374be9f5239dc4a8,0x110102000111,[.raw 2 0x35dffd5 8 0x136020133020304]⟩,⟨2,0x400226f49271c52615b808,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x53697d51ee05f29ad95c1c,0x110101021100,[.raw 2 0x35ddf5f 8 0x13802012d020104]⟩,⟨2,0xf7b74e1c62831dc0e33fe,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x2b576c3092ba8906c400d0,0x110020000111,[.raw 2 0x35fffd5 23 0x13002323301271e2404210a1d0a180e17041050034b13]⟩,⟨2,0x22064e569bf2218cd3b9f0,0x1001010120011,[.raw 2 0x1f777f5 8 0x12d020104013802]⟩,⟨2,0xfa7bd54149ea3c0245132,0x210010001110,[.raw 2 0x3df7f57 27 0x13202142f232d052b012a0620021d061b02190c13101208115f17]⟩,⟨2,0x1fde709188c67a9a38a9e6,0x1210101110,[.raw 2 0x3f77757 6 0x13402012f02]⟩,⟨2,0x8ca8220cde10797c53d48,0x110120000110,[.raw 2 0x35dffd7 10 0x13102012d0206020306]⟩,⟨2,0xdeaf11cb316842a15990,0x1110201010001,[.raw 2 0x15fddfd 6 0x12f02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7471.length) := [(0x3ff60e51c7b1ba78fc91c,1,17),(0x743eb6edf8d3d63e760758,3,14),(0x325ae4637ac77b360b7976,3,38),(0x334211713f6dfa3b1239d4,3,40),(0x147ae2d103a813cb43d758,3,42),(0x1574a4bd683a7e0e6eb2a0,9,39),(0x5594ead7ae7b0bd8a32662,13,50),(0xa8176cd64d055cc05d2ccc,14,29),(0x15a624602a65fd541fca5bc,14,36),(0xf13fd75dee947ede75a9f8,14,50),(0x785791d554a190891e073e,14,55),(0x5a1f110534fc7f4eb4440,17,20),(0x501d4ba09baa7923dc7a80,17,29),(0x3ceeeb1c4d662602a78898,17,43),(0x2c8d23481069946b86be9e,17,52),(0x162cba4635e982fe7f9d6c6,17,55),(0x2bd17f54b15b7a6cd01e88,18,22),(0x2cf835db9b6ba707c64418,18,25),(0x28db3988581428a42f0d6,18,55),(0x131e86e904ffb12ad26134c,19,35),(0xab321bdaa9368898679c7c,19,50),(0x1ae7f41ceca1d980fe4cfe,19,51),(0x4e9de006ef7a8bece2a9ae,20,46),(0xc8a9ac094a0105cc5e944,20,51),(0x3eb1ade03e45fff1acee5c,20,53),(0x865455a65cf212149c3a6e,20,54),(0x888a0ccf637071f2e7466e,20,56),(0x5654c04728476fb89456c,21,36),(0x47e719125f823f54faa30a,21,55),(0x72338c218a6697ecc549e6,22,50),(0x25b8bff64c3a402cfcb444,23,29),(0x90c4ff74eae2344a6483f2,23,47),(0xe0679028a2b5b1e132e2a,24,39),(0x28bd326d933a7c79cde760,24,46),(0x3db78a4d7cb8b9675da2d2,24,54),(0xf01a181a4b0abbf715bbc,25,25),(0x4130d612fdef4e02cb099c,25,29),(0x1270cace526d2650f0d742c,25,51),(0x15394f6a899adf3f66abc0,26,29),(0x1e4e1c183d091e455b3fbc4,26,50),(0x37e1bbd6ebedccd6c6178,26,55),(0x1ef432f1f438eef14b4868,27,29),(0x68c12b41e3d1ad5d3f8,27,39),(0x7a2daf88527e2aa872000,28,29),(0x18877a7781989bf4256f84,29,31),(0x3286884f1b4981f6e1798c,29,32),(0x471579647e5536ca21285c,29,33),(0x504f2d5fa3d46f966fe0a,29,53),(0x111bf6b4939148c13e72e8,30,46),(0x3db37cebf9372b089de06e,30,50),(0x520489665953928d08058a,31,46),(0x3a44e395962d725f8c9884,31,47),(0x1db7a33f090830aee3e692,31,50),(0x256b5d7730aafed8f2fbe4,32,36),(0x511892d32a60bce55a86fe,32,46),(0x137ae8ef78739e384694eca,33,46),(0x49b15faaa3ee65f2f04520,33,51),(0xa13e2690d023c1dfa643ee,33,55),(0x8a52305d40b8ea15936440,35,55),(0x3170a6b1d8014d5691998f0,36,54),(0x1913610c6a482b96ad4a798,36,56),(0x24eb2da8b49cc383e6ff63,38,46),(0x8e0ddac4b9456d3153c0e,39,45),(0x14e9e5931bf6d6075a15fb,39,48),(0x25a82be81312e4957c5b7e,39,51),(0x34b5fbb79fe62c8eff6ca,39,52),(0x10d65fe568adfa412380d3,39,53),(0x28f3fcca4ffa86459b93cc,39,54),(0x12ac502decf49df75f7b99,39,56),(0x1006be303bd459ba36b7c,40,44),(0x7b5205fc987f942f59fa,40,47),(0x154c493b14de4921715302,41,51),(0x7774b3b3fc9671ac1a49b,42,46),(0x3a65e61c29698b246606e5,44,47),(0x44c6203fdafa6041d8552c,47,47),(0x6b536c7937fc3451486594,47,53),(0x19f8d33c241c4964362858c,49,54),(0x9dabba5c716ca09d4fd072,52,52),(0x19855fdb0207160947a30cc,56,56)]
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
theorem conclusion : AffineWireTree.Solves t7471 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7471

namespace W113Vega13.C00.N7472
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7472.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x52ca8a65b83bbd20bbf6,0x110201000111,[.raw 2 0x35fdfd5 23 0x136020a380a330532052f052e0a24041d06181e030f13]⟩,⟨2,0x6f754ce13a63eab84a3e,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,0x6d0587b1e712314da324,0x110021000111,[.raw 2 0x35fdfd5 25 0x1300206040a380a330532052f052e0a24041d06181e030f13]⟩,⟨2,0x2805fbeeb0046b070ad4,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013602]⟩,⟨2,0x4f596888faa1303c2aba,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b021e380f35053314321e2f192c0127021d0612060e080d5017]⟩,⟨2,0xd345dd3a5c5ccc3b27a,0x210010000111,[.raw 2 0x3df7fd5 25 0x1300205380a330532052e0a24041d021204110a0c14030f15]⟩,⟨2,0x1756c84418d82ad2ce,0x1001210111000,[.raw 2 0x1f7757f 23 0xa380a330532052f052e0a24041d06181e030f13013602]⟩,⟨2,0x2635837e16af55295c8e,0x1011010200011,[.raw 2 0x1d77ff5 10 0x138020a04012b020604]⟩,⟨2,0x2f505b69d3dc6ba5e654,0x1211011000011,[.raw 2 0x1d75ff5 27 0x1e380f35053314321e2f192c0127021d0612060e080d5017012b02]⟩,⟨2,0x138624ae6e8e53c31d8,0x1001120111000,[.raw 2 0x1f5f57f 25 0xa380a330532052f052e0a24041d06181e030f130130020604]⟩,⟨2,0x3d8c04e9f14fde5f5bae,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13802012a012901280127012614214620141a01af11]⟩,⟨2,0x380fb73d9a2eb8299b46,0x1001010201011,[.raw 2 0x1f77f75 33 0x1380203041e370536233305311930052d052b012a30200c1d0a190a1802155f1b]⟩,⟨2,0x520d9d03e590a54b0070,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013802]⟩,⟨2,0xc689bc73ac1d416f29e,0x1210101011001,[.raw 2 0x1dddd7d 18 0x12f0203040138013601330132012b02090c]⟩,⟨2,0x1284fc6f3ddd989e276a,0x201010100110,[.raw 2 0x3f777d7 18 0x138013601330132012b02090c012f020304]⟩,⟨2,0xe63f557dac00778238,0x1210101110,[.raw 2 0x3f77757 6 0x13402012f02]⟩,⟨2,0x5b7b9834ae5902d7304,0x201010101110,[.raw 2 0x3f77757 14 0x1380132012b020902060a012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7472.length) := [(0x71856139735bf2ed9aec,12,33),(0x67eb246c613e31e156f4,14,29),(0x73b7a279449cd685bdb8,14,36),(0x5315770c440883e27fa,14,47),(0xd6d87ac0086d282e7a06,14,50),(0x90a51d61b1cc5a497a7c,14,55),(0xe88ef60c2a9d4c4630f0,14,56),(0xb7a46702b9e1ddbdd442,16,53),(0x519e64c15fde01322ae4,17,17),(0x4ddc557226ed51879aa4,17,29),(0x8db46904fba686e86e70,17,50),(0x82d8ec312fce45e570ce,17,51),(0xe5d8d23dc51db74135f2,17,55),(0x5335dc5327f56df71c8,18,22),(0x3e6685add59e0aec3b04,18,32),(0x28343a74f5e9e3ef6090,18,33),(0x1c723fc73ccd908c4bc0,18,45),(0x6291db4a515b9758a83c,18,51),(0x8649a976b1163d527e08,20,24),(0x636339ff23255cb23370,21,29),(0x49d8840b2f129bf2a268,21,47),(0x543fbd22561b82ac6bb2,21,50),(0x5e58ef4988a36739b790,22,56),(0x6c6d603bff13db18a664,23,29),(0x23305610712c1b209b4,23,40),(0x7cb803b38567d6792930,23,46),(0x428dccf50a4c2973ed78,23,47),(0x2fe0ff0ddceac3c35250,23,51),(0x7dc1b05dd062ff7eb49c,23,53),(0x1766b3818ed3a42fbaac,24,24),(0x57df267732b7e46350e,24,39),(0x1ce4817d4caeaab2aba,24,40),(0x15e55a947deb9460fa3d2,24,46),(0x5ab9e97fa8007b76b780,25,29),(0xda7c309edaa2a12a9924,25,51),(0x1df82e79264d293e4734,26,29),(0x12acdd99d6b21782ea39a,26,50),(0x49889b13905170e8e2ca,26,55),(0x12354d1556deab9f4499c,26,56),(0x50f48b839274ab2d83c0,27,29),(0x10424d53252105a703f8,27,36),(0x705a8a1231308d2c424,27,47),(0xa08b354aab35ce345c6e,28,50),(0x137ad78abf856e9a8730,29,31),(0x57b63a8c5f267f819c08,29,32),(0x6bc66fdb94e1d4e7b3dc,29,33),(0x498fb303cf1026cc93e,29,38),(0x3e4c7ccbe948e252abc,29,42),(0xc5f5af7e40617d53862c,30,46),(0xbd1b3776e4559f1ce4b2,30,51),(0x3bd63ab229aa4a472c74,31,46),(0x322e16a6923ca5069a5a,31,47),(0x1245bccbf18a9aa12b64,31,50),(0x1d44200401629c98524cc,32,46),(0xeafb1c7c12c05f38e314,32,51),(0x1807f6f12b87448580a,33,39),(0x144cb7c255046b0276e52,33,47),(0x32a2af9446e3b64cd3838,33,50),(0x863d4364a7eeb0b9d950,33,55),(0x134261af4ea3b1c9c0138,33,56),(0x82e1acd19d8abf68325e,36,53),(0x3a85565ee1ef08b3169c,38,50),(0x12f97112b2aa6667d74f,38,51),(0x16d0d437e631a62f5231,39,45),(0x1384bfb5926d4c247774,39,48),(0x60cd56c8199eea2fcfc,39,51),(0x177289565c6abe83f317,39,53),(0x3e5e71022cfc4593df90,39,54),(0x185250e4b6f52a99982a,40,47),(0x11a678f1b18f970ef745,40,53),(0x8e15cb6a80073fd282,41,53),(0x17632f4e5619bb795720,42,50),(0x24af6af75bd09ea8435ef,45,56),(0x15b12855c122ea2ad95ed,48,56),(0x139338321a40e28f6b2,55,55)]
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
theorem conclusion : AffineWireTree.Solves t7472 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7472

namespace W113Vega13.C00.N7473
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7473
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7473.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x60f5d,0x110101000112,[.raw 2 0x35ddfd7 8 0x13602012d020304]⟩,⟨2,0x1da11,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,0x346af,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,34125,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013602]⟩,⟨2,0x25d72,0x1210101110,[.raw 2 0x3f77757 6 0x13402012f02]⟩,⟨2,47926,0x110020000111,[.raw 2 0x35fffd5 27 0x130023237322f0327282402210a1d14191e180c1702105a037d17]⟩,⟨2,29741,0x1110201010001,[.raw 2 0x15fddfd 6 0x12f02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7473.length) := [(891,0,0),(3777,0,1),(3290,0,2),(2751,0,3),(4752,0,4),(4554,0,5),(3786,0,6),(4362,0,7),(3666,0,8),(3785,0,9),(2979,0,10),(3422,0,11),(2196,0,12),(2628,1,1),(0x2cf337,1,2),(3051,1,3),(5184,1,4),(4934,1,5),(2875,1,6),(2451,1,7),(2884,1,8),(2740,1,9),(2112,1,10),(4615,1,11),(3495,1,12),(0x7b050,1,47),(2050,2,2),(3418,2,3),(4731,2,4),(4401,2,5),(3212,2,6),(3128,2,7),(3316,2,8),(3461,2,9),(2562,2,10),(4443,2,11),(0x1ea8ea,2,12),(0x20050d,2,25),(0x14f05f,2,29),(0x14b7f9,2,36),(0x3b73f,2,39),(0x188122,2,46),(1670,3,3),(3315,3,4),(3473,3,5),(4591,3,6),(5111,3,7),(4562,3,8),(4147,3,9),(4167,3,10),(2849,3,11),(2869,3,12),(0xa08c5,3,14),(0x42e66,3,45),(0x2772fd,3,51),(1772,4,4),(4809,4,5),(3284,4,6),(2992,4,7),(3340,4,8),(4254,4,9),(3604,4,10),(3314,4,11),(3395,4,12),(2247,5,5),(3086,5,6),(2377,5,7),(2838,5,8),(2522,5,9),(2844,5,10),(4916,5,11),(4305,5,12),(2042,6,6),(4363,6,7),(4160,6,8),(4492,6,9),(4765,6,10),(3734,6,11),(4382,6,12),(0xdf8bf,6,45),(2226,7,7),(4549,7,8),(4186,7,9),(5277,7,10),(3861,7,11),(5052,7,12),(2274,8,8),(4460,8,9),(4472,8,10),(3568,8,11),(4228,8,12),(1157,9,9),(3538,9,10),(4580,9,11),(4508,9,12),(2388,10,10),(3391,10,11),(3735,10,12),(1525,11,11),(2534,11,12),(962,12,12),(0x17177b,12,47),(0x338ec,12,54),(0x36346d,12,55),(42999,14,20),(0x1c34c,14,29),(0x5bd4b,14,36),(5544,14,39),(0x1ce30,14,46),(0x2e149,15,46),(0x18e4d,17,22),(0x27a29,17,29),(0x97e2c,17,36),(0x7b429,17,46),(0x7373f,17,50),(0x1999d,18,51),(3037,18,53),(0x5479c,18,55),(0x1e989,19,47),(7430,19,55),(0x49fe5,21,50),(0x2e356,22,46),(19498,22,54),(0x21b45,24,29),(0x124c28,24,46),(0x7f82f,24,54),(81646,25,29),(38914,25,47),(51525,25,55),(12395,26,46),(0xd0228,26,50),(0x6a881,27,50),(0x41687,29,31),(0x1c016,29,36),(1312,29,39),(0x23373,29,47),(0x82826,29,51),(0x1ac31,29,53),(0xb54fc,29,54),(0x339e1,31,46),(0x2c178,31,50),(0x76330,33,46),(89924,33,50),(0x1f5ed8,35,45),(0x478b5a,36,46),(0x22f12,36,47),(0x2116e,36,51),(0x252ffd,36,53),(0x1ad7c9,36,54),(0x58d832,36,55),(19653,39,55),(3313,42,46),(0x5d4cc,45,51),(1127,45,55),(0x68d56,46,47),(0x2cae31,46,54),(0x74076,50,50),(0x9807f,50,52),(0x1a3af,50,53),(0x214e8,50,54),(0x1a365,50,55),(0x1831e3,51,52),(0x38d93,52,53),(0x42983,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(13588,![4,-1,-3,3,1,1,0,-1,-3,-1,1,1,0]),(2405,![7,-6,2,-9,3,-17,12,1,12,-40,6,7,24]),(251,![7,40,20,-22,21,37,-22,-35,-32,-13,-32,17,-9]),(2967,![3,12,40,-35,-13,-27,2,-2,36,-23,-8,3,31]),(200,![35,19,18,15,-31,7,-13,-16,-4,40,23,-10,16]),(797,![16,-9,-14,25,19,-16,-10,-17,-10,-17,6,31,40]),(605,![8,18,-11,5,40,18,-24,-18,-17,-32,7,-10,0]),(726,![1,35,40,-13,0,3,-15,-15,18,9,-37,-7,-12]),(1965,![40,0,15,9,-11,-16,11,-8,8,-27,2,8,21])]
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
theorem conclusion : AffineWireTree.Solves t7473 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7473

namespace W113Vega13.C00.N7475
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7475
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7475.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x8326f8fc67256ce7c2,0x1001010121100,[.raw 2 0x1f7775f 21 0x1360202040532052f052e0a240221041d04190f0f]⟩,⟨2,0x3f44da7c6f665111a,0x110020001111,[.raw 2 0x35fff55 28 0x13002030401af33022a0227012601c824281d0a192818141701fa13]⟩,⟨2,0x71f63e7dd8490aa33e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x57fb77683738339488,0x110101020011,[.raw 2 0x35ddff5 21 0x532052f052e0a240221041d04190f0f0136020204]⟩,⟨2,0x2eac95ad363ee6cd24,0x110101020111,[.raw 2 0x35ddfd5 21 0x531052f052b0421021d021902150a020f11013602]⟩,⟨2,0x6f1084f6460e5907f4,0x210010001110,[.raw 2 0x3df7f57 27 0x13202142f232d052b012a0620021d061b02190c13101208115f17]⟩,⟨2,0xdda9ac16244e048ec,0x110020001110,[.raw 2 0x35fff57 36 0x1320201e12f01e12d0e2a012901c8240a215a20281d5a1b01b419018c1801e617088119]⟩,⟨2,0x4970302a7b9d02c5aa,0x10010201110,[.raw 2 0x3df7f57 29 0x137020104142f232d052b012a0620021d061b02190c13101208115f17]⟩,⟨2,0x562a499f7c9f78a484,0x110020000111,[.raw 2 0x35fffd5 28 0x1300201e13601e13301290e2701c8246421281d3218018c1704bf13]⟩,⟨2,0x9385d766aa973841d4,0x110121000111,[.raw 2 0x35ddfd5 29 0x5330a310f300a2f012a0a24062104200e1f061b081904184119013602]⟩,⟨2,0x975e60f95b30bfa2ae,0x1021010101100,[.raw 2 0x1f7775f 23 0x137020c0209060532052f052e0a240221041d04190f0f]⟩,⟨2,0x2a791ed0af8994a382,0x1201101110001,[.raw 2 0x1f5d5fd 27 0x142f232d052b012a0620021d061b02190c13101208115f17013202]⟩,⟨2,0x3accab69086a7690ac,0x1001120111000,[.raw 2 0x1f5f57f 23 0xf3605310a24021d021802170214021214110130020604]⟩,⟨2,0x2848eb65311bab44f2,0x21010101110,[.raw 2 0x3f77757 21 0xf3705340a32061d04190416021404111411012f02]⟩,⟨2,0x2dae71ce212d694910,0x1020010101100,[.raw 2 0x1ff775f 24 0x137020c04012a01290128012701261421461d141a01af11]⟩,⟨2,0x5d81cdd2fe064ffb8,0x1001120110001,[.raw 2 0x1f5f5fd 21 0xa2d0a24011d011b0118011401120a0f0132020604]⟩,⟨2,0x160d60e04867edc6c8,0x1120101010001,[.raw 2 0x17dddfd 21 0x12f020f3705340a32061d04190416021404111411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7475.length) := [(0xb1e97479b92be41f92,0,50),(0x100270966aed4c4096c,2,19),(0xf99d37dd65fea919e0,2,39),(0x19f0d4912ad6f54e4c8,3,23),(0xe10f271fa889fee200,3,47),(0xd4ab45fe926f0ba3e4,12,14),(0x4888f10d7c9650b670,12,15),(0x2244fab7a546dca8e8,12,18),(0xbf015bc62ff5317a24,12,22),(0x338c58b31db25e5293c,12,24),(0x16ec40000dba1377d6c,12,26),(0x38f6b7bb9079b6eb6,12,40),(0x4bc3bf519d06bbd0e0,14,18),(0x36e1e57f108e6b6f28,14,22),(0x16a589f377f8856fc50,14,50),(0x6f19a107bc8642f2b0,16,46),(0x176f5c672beffa02e30,16,55),(0x19777ed9930cc3f060,17,18),(0x6e60265216abe70f3c,17,19),(0x5a27b516fe311c55fc,17,22),(0x14c998776e8b6cc55cc,17,36),(0x966f63589f815a3e2,17,42),(0xb914fa6ad096ea6a74,17,43),(0x97032a37a54a13164a,17,46),(0xc8b3574c3da0536008,17,48),(0x561a42751a07ded700,18,18),(0x1c40203460415319f8,18,25),(0x61ce5efa35c042d17c,18,33),(0x8127909a32d9f40e2c,18,47),(0x1456bf478ca911d85be,18,55),(0x2ad1e1af7c0ef5bea6,19,46),(0xb20e6c89f624af360c,20,55),(0x3d042bc296402a53a4,21,46),(0x3783df239ca5203d34,21,50),(0x78f6bc605abc1eecc8,22,25),(0x189fc509d355c6b5268,22,35),(0x11c5d5344c18a23b9ec,22,48),(0xa5e937c27652284734,22,50),(0x12c4e619cc9921ae07a,23,55),(0x7a25fa1172e696c090,24,24),(0x56f2193b9e9d25bcbc,24,47),(0x6fdf34575d35f462ae,24,54),(0x1874fab75bbfd222290,24,55),(0x9ab97c895098c62230,25,33),(0x15dee10e27bb18da9ec,25,53),(0x2ca14da9c08b82e7a0,26,26),(0x69b4087802cfb053f4,26,35),(0x1129de9a18c0b24d7e4,26,43),(0x1e26069896342f3a02,26,48),(0xd65eee0fc0a44ed8e,27,50),(0xc345e2498daacf6742,28,55),(0xcaf4a44b7f023919a8,29,29),(0x199f58797b55e82e060,29,36),(0x12c3607c14cba74a26,29,39),(0xc96a66ea645395fcc6,29,52),(0x76796e9eb9cfe9aa8,30,55),(0xf060da262767d632fc,31,50),(0x2579c26955714920a,32,46),(0x70b2c12cebccf2e828,33,33),(0x53d04762d7060fd70f4,33,36),(0x12dc146634d8b4307fc,33,47),(0x295efdf65a7397dc0f0,33,50),(0x238f391e965fcf3dc82,33,55),(0x14fb31f7bf9bc2decc,36,38),(0x76eea5dcbc2dd85c6e,36,39),(0x5d614f019c1dc3ba8,39,52),(0x209d7fc5700300f7e6,39,53),(0x14c836dcd95578b756,40,53),(0x11f1a2b454761e476b,42,50),(0x131f7ae277e51f3650,42,52),(0x2f76ccc638e1eb35216,47,53),(0x1b66bcfe20bdff7d053,48,50),(0x3bb6a62e26364955d0e,51,52),(0x299ed2d4694c745ba47,52,55),(0xabe2f99724ecffdf53,53,54)]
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
theorem conclusion : AffineWireTree.Solves t7475 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7475

namespace W113Vega13.C00.N7476
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7476
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7476.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x22405,0x110101020111,[.raw 2 0x35ddfd5 21 0x531052f052b0421021d021902150a020f11013602]⟩,⟨2,0x2cec0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2e76f,0x1001010121100,[.raw 2 0x1f7775f 21 0x1360202040532052f052e0a240221041d04190f0f]⟩,⟨2,61647,0x110101020011,[.raw 2 0x35ddff5 21 0x532052f052e0a240221041d04190f0f0136020204]⟩,⟨2,0x23796,0x110121000111,[.raw 2 0x35ddfd5 29 0x5330a310f300a2f012a0a24062104200e1f061b081904184119013602]⟩,⟨2,95143,0x210010001111,[.raw 2 0x3df7f55 12 0x13002030401370133012e06]⟩,⟨2,73618,0x110120001111,[.raw 2 0x35dff55 21 0x53205300a24021f021d0218021602120a11013302]⟩,⟨2,83931,0x1201101111000,[.raw 2 0x1f5d57f 12 0x1370136012e020608013002]⟩,⟨2,25746,0x1210101110,[.raw 2 0x3f77757 6 0x13402012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7476.length) := [(8543,0,0),(15823,0,1),(17113,0,2),(0xcc12b,0,3),(17516,0,4),(17795,0,5),(17590,0,6),(17801,0,7),(18096,0,8),(18011,0,9),(17196,0,10),(16224,0,11),(17646,0,12),(95643,0,25),(0xbf3f5,0,36),(10880,0,39),(0x1d1ada,0,50),(0x1a16f2,0,54),(8688,1,1),(17478,1,2),(18388,1,3),(17957,1,4),(16837,1,5),(17107,1,6),(17611,1,7),(17093,1,8),(16823,1,9),(17092,1,10),(17206,1,11),(18504,1,12),(22573,1,29),(0xf3a30,1,47),(8578,2,2),(17709,2,3),(17385,2,4),(17447,2,5),(17317,2,6),(17773,2,7),(16801,2,8),(16786,2,9),(17129,2,10),(17326,2,11),(0x16d75d,2,12),(0xec10e,2,36),(0x28ba6,2,39),(0xb40bd,2,50),(8350,3,3),(17159,3,4),(16358,3,5),(0x215805,3,6),(16394,3,7),(17498,3,8),(17493,3,9),(17661,3,10),(18700,3,11),(17649,3,12),(0x2548c9,3,47),(0x14df11,3,48),(8619,4,4),(17317,4,5),(17352,4,6),(16724,4,7),(17245,4,8),(17544,4,9),(17757,4,10),(17599,4,11),(17460,4,12),(9160,5,5),(17399,5,6),(17010,5,7),(17673,5,8),(17631,5,9),(18209,5,10),(16117,5,11),(17552,5,12),(8630,6,6),(17156,6,7),(17586,6,8),(17357,6,9),(17493,6,10),(17369,6,11),(17529,6,12),(35168,6,18),(0x1ec435,6,29),(0x22b72c,6,36),(0xf086b,6,46),(8904,7,7),(17356,7,8),(17295,7,9),(16897,7,10),(18054,7,11),(16616,7,12),(8646,8,8),(17345,8,9),(17458,8,10),(17257,8,11),(16678,8,12),(0x4c17ef,8,46),(8560,9,9),(17653,9,10),(17037,9,11),(17124,9,12),(8465,10,10),(16932,10,11),(17522,10,12),(8853,11,11),(17762,11,12),(8354,12,12),(0x3a982,12,17),(77041,12,21),(0xc8f0b,12,29),(0x4a312,12,32),(0xa7068,12,33),(0x290c8,12,47),(0x146072,12,53),(0x8e119,14,36),(0x43f38,14,50),(95153,14,53),(0x265f1,15,46),(7390,17,22),(0x2e9f0,17,46),(40854,18,25),(0x4f099,18,51),(30517,18,54),(0x2ca79,19,46),(0x21b2b,20,46),(0x2baed,21,29),(45073,21,55),(0x8057b,22,35),(0x26b4d,22,43),(0x1dd3c,22,45),(0x6f85c,22,51),(62292,24,46),(16605,24,51),(0x2175c,24,54),(0x63ced,25,33),(0x30f42,25,53),(19944,27,46),(19221,27,50),(0x32865,29,29),(57523,29,33),(0x2770b,29,36),(0x27952,29,46),(0x2bacd,29,55),(35402,31,50),(0x99d29,32,36),(87908,32,46),(3298,33,39),(0x11262c,33,46),(194,33,47),(0x8f202,33,50),(0x71748,35,36),(0x48caa,36,51),(0x184678,36,53),(40793,39,53),(14799,42,46),(801,42,53),(6296,46,49),(0x77221,47,55),(0x94f4b,48,53),(0xd5152,50,52),(0xac1d1,51,52),(0x35b5e,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(73,![10,-39,-3,4,-16,-20,6,40,17,7,1,-11,-19]),(729,![27,-9,-40,32,15,17,6,-7,-18,-19,11,-6,-16]),(1392,![40,22,-2,-23,-20,-38,-4,-11,-2,-6,40,31,-14]),(1177,![12,40,4,-22,3,23,-5,-38,-13,-1,-9,24,-3]),(327,![22,-21,-16,-6,7,40,7,-14,6,9,12,-31,-4]),(703,![35,-3,-37,40,16,-29,6,-27,2,-2,24,24,-1]),(183,![1,15,-1,16,-14,4,18,9,-9,12,-3,-4,-40])]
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
theorem conclusion : AffineWireTree.Solves t7476 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7476

namespace W113Vega13.C00.N7478
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7478
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7478.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x760227307d3b7f43a49d8a,0x110121000111,[.raw 2 0x35ddfd5 32 0xa350a3319311930192f022a0e210620221f0a1b10190a18041501871b013602]⟩,⟨2,0xab6ecf8570f457e3d4e442,0x110101020111,[.raw 2 0x35ddfd5 30 0x1be353731372f012a01c221201d201936184c150a0f360e039517013602]⟩,⟨2,0xb1f29c8fd8d39d0fbc5058,0x1001010121100,[.raw 2 0x1f7775f 21 0x1360202040532052f052e0a240221041d04190f0f]⟩,⟨2,0x71066e32ab042e761a8664,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2169e29cf7ee4737c6abde,0x100100211000,[.raw 2 0x37dfd7f 24 0x135020304012a01290128012701261421141a461501af11]⟩,⟨2,0x2c89fc37211c670d894a86,0x100101211000,[.raw 2 0x37ddd7f 34 0x13502060203066e353730372f012a201d201a16184c164c1516140a0f160e02c519]⟩,⟨2,0x5c5049a694a39aa07a3d08,0x110101020011,[.raw 2 0x35ddff5 21 0x532052f052e0a240221041d04190f0f0136020204]⟩,⟨2,0x1b21b8445e5be6d99ca96c,0x200101111000,[.raw 2 0x3fdd57f 27 0x1350206020306053505320a30041d041804160212060e140c1413]⟩,⟨2,0xe5a2b945bd0a4c486843a,0x110120001111,[.raw 2 0x35dff55 21 0x53205300a24021f021d0218021602120a11013302]⟩,⟨2,0x98f4204180ec175c73016e,0x1011010200111,[.raw 2 0x1d77fd5 34 0x6e353730372f012a201d201a16184c164c1516140a0f160e02c51901350206020306]⟩,⟨2,0x1fe34928b7e23e1d3659c0,0x1200100111000,[.raw 2 0x1fdf57f 12 0x135020c020306012c020204]⟩,⟨2,0x331fbc061f036423ff56d2,0x1200101111000,[.raw 2 0x1fdd57f 14 0x135020c02060203080130020904]⟩,⟨2,0x527100a6782ab2ab4bae2c,0x1001120111000,[.raw 2 0x1f5f57f 23 0xf3605310a24021d021802170214021214110130020604]⟩,⟨2,0x32ab2b8336f4a4581e90c4,0x1201101111000,[.raw 2 0x1f5d57f 34 0x4a63601af3501af2f1d270126019621461d46190a1301dc12018c1108cc17013002]⟩,⟨2,0xb15090772050c4d3a13e2,0x1110201010001,[.raw 2 0x15fddfd 6 0x12f02013402]⟩,⟨2,0x20e965a38ecc673eef537a,0x1210101110,[.raw 2 0x3f77757 6 0x13402012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7478.length) := [(0x7317ff938c53046e6e13626,0,50),(0x93fe5749872e1b2c5c91604,0,54),(0xacd1b1647537994dd637c4,1,14),(0xb039344dfbf0d1f9ad0542,2,39),(0x2850d17b3b32db3e6516104,3,19),(0x3ad81501fd8b9fdd254063c,3,31),(0x32f4028436a6a511f0521c,3,41),(0x43ea57d12989f47547eef00,3,53),(0x22fedc19f20215d09c24c64,6,29),(0x20fb5ff4824f90539523580,6,31),(0x6524f6668cadc3136fb68c,12,14),(0x61102790513cc05614bb1c,12,17),(0x1ad6e60e3ef69be1f1ab254,12,21),(0x11af868bd7067bc3df9fbd0,12,22),(0x72ffb472581f8cb3f9536ec,12,33),(0x24ee8fce928909b47e4fa0,14,33),(0xf9d81ddf4a284f069b3c2,14,39),(0x9d2fe38295519b04e4558e,14,50),(0x45beea52f730d3a69c078,17,17),(0x21ccea31b038803406412c8,17,36),(0x285957fc9f504dfc1450126,17,53),(0x1914e854c49f7b0ea789a4,18,29),(0x1266475a4e66b75739acc0,18,33),(0xff0c6010916fc6580ca46c,18,47),(0xb77bff1ec47153fdf409d8,18,51),(0x283050a07c9a31a66d5de44,18,54),(0x288e3c3334052457347a6c,19,33),(0x335af1243fe21155bd43fa,19,47),(0x1733213d8cd87c71e6a0d0,20,21),(0x4b50be34c96d8f58118c8,20,31),(0x877a195a77c891ccfab9dc,20,36),(0x350e0a4f2d79e416f90c5c,20,46),(0xd7a38374c07b5aa0829a78,21,29),(0x1f9b1ba6f128bb111afe68c,21,36),(0x2ca4b53727f311e933576a,21,46),(0xfd1bb13f63307d0573c744,22,22),(0x8d6a5ba8c40e57da443eb4,22,25),(0xbdc370935c2f97ffcde684,22,33),(0xc710aa4118388998614cb2,22,47),(0xcc0103667b27f70dbe6584,22,48),(0x209ccad38d24705795c59bc,22,53),(0x3cbe3c4857e4ada4d99992,23,46),(0x6a12075baa0bbf627694d0,24,24),(0x13f3efd26d4202c5cee0230,24,36),(0x1007d262bc54d9b4bf41126,24,46),(0x19c25307218d327afde0288,24,50),(0x14e055a59300e8592ef2b54,24,51),(0x5a7ce00062f717e9760ea4,24,52),(0x459b36794dc055c73bdf18,25,29),(0xfa44c7b1c5e3ef08a4556,25,47),(0x13fcbdfb422a294864469f4,29,29),(0x5ef6a87efcc0229af83264,29,31),(0x2fc9c0a14488215e10fb2b8,29,36),(0x1a5c99adcba826489d9dc90,29,46),(0x6ebb45712ca89b0948cc86,29,53),(0xbd0ced89300f1071371034,31,46),(0x3addb89ade58a9bd14ab964,32,36),(0xeed446f6a2ba9bed81f078,32,46),(0x1719fbda4dbe05d80b4f54,33,33),(0x25d3e41e92638f7bd5b1da0,33,35),(0x2da6608d463fc1db2e1c4,33,39),(0x6ce59b4f58f9977ea3dac2,33,46),(0x18f3c77a7cd5512f0871790,33,50),(0xddcf60595e64622774f1e,36,38),(0x75b142af4f8d12e6d166074,36,46),(0x95ef10bb0d3000ca68fbec,36,47),(0x15bce62f8504d7a1444a31,46,46),(0x26ba94d6621be339f5d9698,46,52),(0x18121485fbc7bcd35341d96,50,52),(0x42be2db4ddc70bf699f1765,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xc2ae5dc2f13554f8ed20,![1,33,28,-3,17,19,-2,-40,-8,-1,-9,-8,14]),(0x166004a54d666b9a642010,![1,-1,0,0,1,2,0,0,1,-2,3,-4,-1]),(0x6dd333f103d2b10809d8,![6,-7,-2,-1,8,20,-1,0,14,-16,31,-40,-9]),(0x1f0b486923d7cd8b6900ac,![3,0,0,2,2,-3,-2,2,-1,-3,0,-1,4]),(0x8ee44ac56e9c35f5914cf4,![1,3,2,-1,-1,-4,-1,-1,1,-3,3,3,-4])]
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
theorem conclusion : AffineWireTree.Solves t7478 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7478

namespace W113Vega13.C00.N7479
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7479
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7479.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x51873,0x110101001112,[.raw 2 0x35ddf57 8 0x136020304012d02]⟩,⟨2,7932,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,39041,0x100101211000,[.raw 2 0x37ddd7f 34 0x13502060203066e353730372f012a201d201a16184c164c1516140a0f160e02c519]⟩,⟨2,53534,0x200100111000,[.raw 2 0x3fdf57f 24 0x135020304012a01290128012701261421141a460e01af11]⟩,⟨2,1801,0x1210010000111,[.raw 2 0x1df7fd5 14 0x130020c04013502090206020308]⟩,⟨2,63676,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020136020304]⟩,⟨2,0x1e16d,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013602]⟩,⟨2,5290,0x1001020110001,[.raw 2 0x1f7f5fd 25 0x12d020f330f32053101270a240821081f021d021802172815]⟩,⟨2,53546,0x1011010200111,[.raw 2 0x1d77fd5 34 0x6e353730372f012a201d201a16184c164c1516140a0f160e02c51901350206020306]⟩,⟨2,0x1c722,0x1011010201111,[.raw 2 0x1d77f55 24 0x12a01290128012701261421141a461601af110135020604]⟩,⟨2,89365,0x1200100111000,[.raw 2 0x1fdf57f 12 0x135020c020306012c020204]⟩,⟨2,16615,0x1211010000111,[.raw 2 0x1d77fd5 27 0x53505320a30041d041804160212060e140c141301350206020306]⟩,⟨2,95502,0x1110201010001,[.raw 2 0x15fddfd 6 0x12f02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7479.length) := [(7826,0,0),(14677,0,1),(13436,0,2),(14198,0,3),(14256,0,4),(13773,0,5),(13060,0,6),(15059,0,7),(13673,0,8),(14673,0,9),(15109,0,10),(13431,0,11),(15102,0,12),(0x17e9a2,0,29),(0x6226d,0,50),(7421,1,1),(14337,1,2),(14230,1,3),(14744,1,4),(14291,1,5),(13699,1,6),(14304,1,7),(13873,1,8),(14386,1,9),(14760,1,10),(13338,1,11),(14403,1,12),(7752,2,2),(14241,2,3),(14599,2,4),(14803,2,5),(15292,2,6),(13571,2,7),(14382,2,8),(13641,2,9),(13913,2,10),(13960,2,11),(0x5dda2f,2,12),(0x60418,2,20),(0xd457e,2,29),(0x9fd3d,2,36),(0x20058,2,39),(0x330da1,2,50),(0x16779e,2,53),(7126,3,3),(14221,3,4),(14252,3,5),(14200,3,6),(14230,3,7),(14227,3,8),(14230,3,9),(14208,3,10),(14218,3,11),(14232,3,12),(0x554ec,3,17),(0x2a6110,3,24),(48278,3,38),(58775,3,39),(78795,3,40),(0x2d9115,3,46),(0x4e01c5,3,47),(0x1f4b9e,3,50),(0x1d4141,3,51),(0x18aef0,3,53),(7458,4,4),(14378,4,5),(13848,4,6),(14038,4,7),(14019,4,8),(14143,4,9),(14584,4,10),(13533,4,11),(14391,4,12),(7270,5,5),(14685,5,6),(13928,5,7),(14348,5,8),(14056,5,9),(14097,5,10),(14063,5,11),(13872,5,12),(8030,6,6),(13621,6,7),(14753,6,8),(13601,6,9),(13293,6,10),(14933,6,11),(13262,6,12),(0x499d4,6,29),(0x5c1e5,6,50),(7398,7,7),(13962,7,8),(14524,7,9),(14656,7,10),(13951,7,11),(14692,7,12),(7260,8,8),(14055,8,9),(13835,8,10),(14752,8,11),(13821,8,12),(7343,9,9),(14507,9,10),(14069,9,11),(14355,9,12),(0x2f64b,9,25),(2774,9,29),(0x1ec9d0,9,36),(0xd466c,9,51),(0x1cc312,9,53),(7538,10,10),(13246,10,11),(14751,10,12),(7880,11,11),(13836,11,12),(7539,12,12),(0x19e5c,12,14),(0x30fce7,12,45),(0x252c42,12,51),(6647,14,20),(0x34848,14,29),(0xc640d,14,36),(0x239d6,17,50),(55874,20,33),(58209,21,29),(0x2f86d,22,22),(0x22ad4,22,25),(0x4e6c7,22,45),(62266,22,47),(0xa071e,22,50),(0x21d46,23,46),(0x7f02d,24,46),(0x113a19,24,54),(74368,25,46),(0x53a46,25,47),(0x422e8,25,51),(0x1a05f,27,29),(0x2e742,27,50),(0x25640,28,50),(85217,29,44),(94646,29,45),(0x4e92b,29,46),(0x2df37,29,52),(0x2ffa1,31,50),(88415,33,46),(2910,33,50),(72688,33,54),(0x265369,36,46),(0x49b6e,44,50),(0xc3ab0,44,51),(0x169fbe,45,51),(0x4c478,46,52),(0xf1201,46,53),(0x107a18,47,54),(0x8aabf,50,52),(0xa89e8,50,54),(98384,51,51),(0x18ec04,51,52),(0x2a7b20,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(54,![35,14,-23,0,8,-10,-40,19,-15,12,27,-24,24]),(1279,![4,-24,-9,0,-40,4,30,23,19,5,33,-12,-11]),(21167,![4,-1,-4,0,1,2,-3,1,-3,-3,3,-1,-1]),(244,![40,-14,-36,0,11,24,-31,6,-34,-27,26,-7,-9]),(423,![6,21,34,0,15,16,16,-2,-8,-8,15,-40,-9]),(159,![40,29,-3,0,-17,-30,10,20,-20,16,-6,-6,36]),(702,![23,-21,-23,0,-40,-10,15,26,2,5,-7,21,-1]),(84025,![3,0,-2,0,1,1,-4,-1,-4,-1,0,2,1]),(1053,![2,-16,15,0,6,-5,13,1,-1,-40,-3,6,29])]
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
theorem conclusion : AffineWireTree.Solves t7479 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7479

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve7479 : AffineWireTree.Solves t7479 goal := N7479.conclusion
theorem solve7478 : AffineWireTree.Solves t7478 goal := N7478.conclusion
theorem solve7477 : AffineWireTree.Solves t7477 goal := AffineWireTree.combine t7477 l7477 goal solve7478 solve7479
theorem solve7476 : AffineWireTree.Solves t7476 goal := N7476.conclusion
theorem solve7475 : AffineWireTree.Solves t7475 goal := N7475.conclusion
theorem solve7474 : AffineWireTree.Solves t7474 goal := AffineWireTree.combine t7474 l7474 goal solve7475 solve7476
theorem solve7473 : AffineWireTree.Solves t7473 goal := N7473.conclusion
theorem solve7472 : AffineWireTree.Solves t7472 goal := N7472.conclusion
theorem solve7471 : AffineWireTree.Solves t7471 goal := N7471.conclusion
theorem solve7470 : AffineWireTree.Solves t7470 goal := AffineWireTree.combine t7470 l7470 goal solve7471 solve7472
theorem solve7469 : AffineWireTree.Solves t7469 goal := AffineWireTree.combine t7469 l7469 goal solve7470 solve7473
theorem solve7468 : AffineWireTree.Solves t7468 goal := AffineWireTree.combine t7468 l7468 goal solve7469 solve7474
theorem solve7467 : AffineWireTree.Solves t7467 goal := AffineWireTree.combine t7467 l7467 goal solve7468 solve7477
theorem solve7466 : AffineWireTree.Solves t7466 goal := N7466.conclusion
theorem solve7465 : AffineWireTree.Solves t7465 goal := N7465.conclusion
theorem solve7464 : AffineWireTree.Solves t7464 goal := AffineWireTree.combine t7464 l7464 goal solve7465 solve7466
theorem solve7463 : AffineWireTree.Solves t7463 goal := N7463.conclusion
theorem solve7462 : AffineWireTree.Solves t7462 goal := AffineWireTree.combine t7462 l7462 goal solve7463 solve7464
theorem solve7461 : AffineWireTree.Solves t7461 goal := AffineWireTree.combine t7461 l7461 goal solve7462 solve7467
theorem solve7460 : AffineWireTree.Solves t7460 goal := N7460.conclusion
theorem solve7459 : AffineWireTree.Solves t7459 goal := N7459.conclusion
theorem solve7458 : AffineWireTree.Solves t7458 goal := AffineWireTree.combine t7458 l7458 goal solve7459 solve7460
theorem solve7457 : AffineWireTree.Solves t7457 goal := N7457.conclusion
theorem solve7456 : AffineWireTree.Solves t7456 goal := N7456.conclusion
theorem solve7455 : AffineWireTree.Solves t7455 goal := AffineWireTree.combine t7455 l7455 goal solve7456 solve7457
theorem solve7454 : AffineWireTree.Solves t7454 goal := N7454.conclusion
theorem solve7453 : AffineWireTree.Solves t7453 goal := AffineWireTree.combine t7453 l7453 goal solve7454 solve7455
theorem solve7452 : AffineWireTree.Solves t7452 goal := N7452.conclusion
theorem solve7451 : AffineWireTree.Solves t7451 goal := AffineWireTree.combine t7451 l7451 goal solve7452 solve7453
theorem solve7450 : AffineWireTree.Solves t7450 goal := N7450.conclusion
theorem solve7449 : AffineWireTree.Solves t7449 goal := AffineWireTree.combine t7449 l7449 goal solve7450 solve7451
theorem solve7448 : AffineWireTree.Solves t7448 goal := N7448.conclusion
theorem solve7447 : AffineWireTree.Solves t7447 goal := AffineWireTree.combine t7447 l7447 goal solve7448 solve7449
theorem solve7446 : AffineWireTree.Solves t7446 goal := AffineWireTree.combine t7446 l7446 goal solve7447 solve7458
theorem solve7445 : AffineWireTree.Solves t7445 goal := AffineWireTree.combine t7445 l7445 goal solve7446 solve7461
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
    have v7442 : Valid t7442 x := by
      refine push_valid 38 t7441 ⟨l7441, false⟩ x v7441 ?_
      change 0 ≤ evalLinear l7441 x
      rw [e7441]
      exact hpos 7505 (by decide)
    have e7442 : evalLinear l7442 x = signedMass w 3207 := eval_mask w 3207 l7442 (by decide +kernel)
    have v7443 : Valid t7443 x := by
      refine push_valid 38 t7442 ⟨l7442, false⟩ x v7442 ?_
      change 0 ≤ evalLinear l7442 x
      rw [e7442]
      exact hpos 3207 (by decide)
    have e7443 : evalLinear l7443 x = signedMass w 3462 := eval_mask w 3462 l7443 (by decide +kernel)
    have v7444 : Valid t7444 x := by
      refine push_valid 38 t7443 ⟨l7443, false⟩ x v7443 ?_
      change 0 ≤ evalLinear l7443 x
      rw [e7443]
      exact hpos 3462 (by decide)
    have e7444 : evalLinear l7444 x = signedMass w 3214 := eval_mask w 3214 l7444 (by decide +kernel)
    have v7445 : Valid t7445 x := by
      refine push_valid 38 t7444 ⟨l7444, false⟩ x v7444 ?_
      change 0 ≤ evalLinear l7444 x
      rw [e7444]
      exact hpos 3214 (by decide)
    exact solve7445 x (fun j => hw.nonneg _) (weights_mass w hw) v7445
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
