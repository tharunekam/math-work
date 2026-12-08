import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
def t8833 := AffineClosure.positive t8832 l8832
def l8833 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8834 := AffineClosure.positive t8833 l8833
def l8834 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t10430 := AffineClosure.negative t8834 l8834
def l10430 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10431 := AffineClosure.positive t10430 l10430
def l10431 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t10432 := AffineClosure.positive t10431 l10431
def l10432 : Linear 13 := ![1,-1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t10433 := AffineClosure.positive t10432 l10432
def l10433 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t10434 := AffineClosure.positive t10433 l10433
def l10434 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t10435 := AffineClosure.positive t10434 l10434
def t10436 := AffineClosure.negative t10434 l10434
def t10437 := AffineClosure.negative t10433 l10433
def l10437 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10438 := AffineClosure.positive t10437 l10437
def t10439 := AffineClosure.negative t10437 l10437
def t10440 := AffineClosure.negative t10432 l10432
def l10440 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t10441 := AffineClosure.positive t10440 l10440
def l10441 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t10442 := AffineClosure.positive t10441 l10441
def l10442 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t10443 := AffineClosure.positive t10442 l10442
def t10444 := AffineClosure.negative t10442 l10442
def l10444 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t10445 := AffineClosure.positive t10444 l10444
def t10446 := AffineClosure.negative t10444 l10444
def t10447 := AffineClosure.negative t10441 l10441
def l10447 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t10448 := AffineClosure.positive t10447 l10447
def l10448 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t10449 := AffineClosure.positive t10448 l10448
def l10449 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t10450 := AffineClosure.positive t10449 l10449
def t10451 := AffineClosure.negative t10449 l10449
def l10451 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t10452 := AffineClosure.positive t10451 l10451
def t10453 := AffineClosure.negative t10451 l10451
def t10454 := AffineClosure.negative t10448 l10448
def l10454 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t10455 := AffineClosure.positive t10454 l10454
def l10455 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t10456 := AffineClosure.positive t10455 l10455
def t10457 := AffineClosure.negative t10455 l10455
def t10458 := AffineClosure.negative t10454 l10454
def t10459 := AffineClosure.negative t10447 l10447
def l10459 : Linear 13 := ![1,-1,-1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t10460 := AffineClosure.positive t10459 l10459
def l10460 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,1,-1,1,-1,1,1]
def t10461 := AffineClosure.positive t10460 l10460
def l10461 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t10462 := AffineClosure.positive t10461 l10461
def l10462 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t10463 := AffineClosure.positive t10462 l10462
def l10463 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t10464 := AffineClosure.positive t10463 l10463
def t10465 := AffineClosure.negative t10463 l10463
def t10466 := AffineClosure.negative t10462 l10462
def t10467 := AffineClosure.negative t10461 l10461
def l10467 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t10468 := AffineClosure.positive t10467 l10467
def l10468 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t10469 := AffineClosure.positive t10468 l10468
def l10469 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t10470 := AffineClosure.positive t10469 l10469
def t10471 := AffineClosure.negative t10469 l10469
def t10472 := AffineClosure.negative t10468 l10468
def l10472 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t10473 := AffineClosure.positive t10472 l10472
def t10474 := AffineClosure.negative t10472 l10472
def t10475 := AffineClosure.negative t10467 l10467
def t10476 := AffineClosure.negative t10460 l10460
def l10476 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t10477 := AffineClosure.positive t10476 l10476
def l10477 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t10478 := AffineClosure.positive t10477 l10477
def t10479 := AffineClosure.negative t10477 l10477
def t10480 := AffineClosure.negative t10476 l10476
def t10481 := AffineClosure.negative t10459 l10459
def t10482 := AffineClosure.negative t10440 l10440
def l10482 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t10483 := AffineClosure.positive t10482 l10482
def l10483 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,1,-1,1,-1,1,1]
def t10484 := AffineClosure.positive t10483 l10483
def l10484 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t10485 := AffineClosure.positive t10484 l10484
def t10486 := AffineClosure.negative t10484 l10484
def t10487 := AffineClosure.negative t10483 l10483
def l10487 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10488 := AffineClosure.positive t10487 l10487
def t10489 := AffineClosure.negative t10487 l10487
def t10490 := AffineClosure.negative t10482 l10482
def l10490 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,-1,1,-1,1,1]
def t10491 := AffineClosure.positive t10490 l10490
def l10491 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t10492 := AffineClosure.positive t10491 l10491
def l10492 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t10493 := AffineClosure.positive t10492 l10492
def l10493 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,1,-1]
def t10494 := AffineClosure.positive t10493 l10493
def l10494 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t10495 := AffineClosure.positive t10494 l10494
def t10496 := AffineClosure.negative t10494 l10494
def t10497 := AffineClosure.negative t10493 l10493
def t10498 := AffineClosure.negative t10492 l10492
def l10498 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t10499 := AffineClosure.positive t10498 l10498
def t10500 := AffineClosure.negative t10498 l10498
def l10500 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t10501 := AffineClosure.positive t10500 l10500
def l10501 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t10502 := AffineClosure.positive t10501 l10501
def t10503 := AffineClosure.negative t10501 l10501
def t10504 := AffineClosure.negative t10500 l10500
def t10505 := AffineClosure.negative t10491 l10491
def t10506 := AffineClosure.negative t10490 l10490
def l10506 : Linear 13 := ![-1,-1,-1,1,-1,1,-1,1,1,1,-1,-1,-1]
def t10507 := AffineClosure.positive t10506 l10506
def l10507 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t10508 := AffineClosure.positive t10507 l10507
def l10508 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,1,-1,1,-1]
def t10509 := AffineClosure.positive t10508 l10508
def l10509 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,1,-1]
def t10510 := AffineClosure.positive t10509 l10509
def t10511 := AffineClosure.negative t10509 l10509
def t10512 := AffineClosure.negative t10508 l10508
def l10512 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10513 := AffineClosure.positive t10512 l10512
def t10514 := AffineClosure.negative t10512 l10512
def t10515 := AffineClosure.negative t10507 l10507
def t10516 := AffineClosure.negative t10506 l10506
def l10516 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,1,-1]
def t10517 := AffineClosure.positive t10516 l10516
def t10518 := AffineClosure.negative t10516 l10516
end W113Vega13.C00

namespace W113Vega13.C00.N10435
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10435
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10435.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x262414c771d80556c,0x2000100111100,[.raw 2 0x3fdf55f 17 0x133020531052f021d02190210040e0a0d]⟩,⟨2,0x26012a443bba28a9c,0x1001010112000,[.raw 2 0x1f775ff 10 0x12f0201310202020106]⟩,⟨2,0x16cd9abd7a91d56e,0x1000200111100,[.raw 2 0x1fff55f 17 0x133020531052f021d041b021902100a0d]⟩,⟨2,0x15e935bc541c1d9c8,0x1000100211100,[.raw 2 0x1fdfd5f 19 0x133020531052f1423021d041b021902100a0f]⟩,⟨2,0xa462cb5125e2ad8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x3db356dba6a6789e,0x111011200011,[.raw 2 0x3575ff5 19 0x531052f1423021d041b021902100a0f013302]⟩,⟨2,0xa3b0ade47639fbae,0x110101002011,[.raw 2 0x35ddff5 10 0x131020104012f020204]⟩,⟨2,0xa8e860d395a3ed40,0x110101002111,[.raw 2 0x35ddfd5 10 0x1310202020106012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10435.length) := [(0x491108ed06ea70ae4,1,13),(0x2db7e44e08bd5e0,1,41),(0xf564d6ca01491504,2,39),(0x7137d7483e69da96,2,42),(0x7630d8f973815582,4,39),(0x12134201a0e26381c,7,20),(0x12bc37f23a4fc24ac,7,39),(0x1c4a245ed004f9bec,11,13),(0x60ae43519f010c28,13,13),(0x5ec02283575eb0d4,13,14),(0x6585451eb1ffe254,13,29),(0x2a00bed72c5f33e4,13,35),(0xc69563e8283241c,13,39),(0x10665c9b53b5ebf88,13,44),(0x5144fffe7c2b485bc,13,48),(0xd2907429bb3e02e4,14,14),(0x7c1bf1d4121f18d0,14,16),(0x6a62255e3039a91a0,14,35),(0xd9e6f86ea6e2ac1a,14,49),(0xec26c007d41ad308,15,29),(0x51f3511e9d169f84,15,44),(0x328d6380a9649f8c4,15,49),(0x299418104cb1edd8,16,32),(0x32ee842a63dac5ef0,16,33),(0x4053028fd159eb1cc,16,35),(0x66509009c9d3fe68,18,25),(0x1e947195413fc94c,18,35),(0xd0380d401141f408,19,32),(0x148c596a24bc55b0,19,33),(0xf4a38caa09fe4a6,19,50),(0x61db0510d0cc1dc,20,24),(0x46a3d9bb763964bc,20,32),(0x2f36632556856d3c,21,31),(0x580352979f72846,21,51),(0x8d35fa6715b699ac,22,25),(0x61db0510d0cc1dc,23,25),(0x1522ef1e2cb6a9c2c,23,36),(0x1abe5e4b73fc1ada4,24,24),(0x1ee24a589a3fae2cc,24,29),(0x9b221f5d971227fcc,24,34),(0x246f4c75ad990f4,24,46),(0x476c006373076ef0,24,49),(0x1a512ba9b703d21a4,25,29),(0x165272d83478b7c4,25,31),(0x30413303e975b22a8,25,33),(0x13e36e3da743648,25,39),(0xa603c77d5fb896c,25,42),(0x238d5f367d2716522,25,49),(0x43fef77623178f5d0,26,34),(0x71524929766c54bc8,26,35),(0x3d4eef1ff8bbda03a,26,49),(0x190edc10d067552c,27,30),(0x8c11382e47560a8,27,41),(0x3418c4af5b053776e,27,49),(0xe717c35f32dbedc8,28,36),(0x1398b40498887b338,29,29),(0x952788bc5abf0200,29,30),(0x1a28f237ecc4649c4,29,32),(0x7649ae4828100778,30,36),(0x24d3c16c384e364e,30,42),(0x1d79d3f7c4a668f60,31,36),(0xeb52efbe410054,31,41),(0xec33fa60dbbd1468,31,49),(0xbc2d3aa8da12b8,32,42),(0x18b516054df6c3c76,32,44),(0x4ed7ace7cf309eeac,32,49),(0x2c91ac6739b18e8ca,32,51),(0x106356dd81db8e404,33,33),(0x6dbba10d1e6cfa5fc,33,35),(0x3ef1fffa12cc71e1c,33,49),(0x1dbadf1271dcd94a,34,38),(0xa80535c19d46ec26,35,39),(0x8651ac8c57cbf814,35,40),(0x1255d8334c3e77d1e,35,41),(0x5cd2a5afa144bb48,38,47),(0x3e7531ac25b24d30,39,47),(0x3fa1a47512e4f60d,39,51),(0x2824116f14c4df9d,41,47),(0x41ae857b87f0410,42,47),(0x29c40b5af7df327,42,51),(0x5a33a0dcd4095bed,50,50)]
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
theorem conclusion : AffineWireTree.Solves t10435 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10435

namespace W113Vega13.C00.N10436
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10436
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10436.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x646ac4ed0140a6,0x1001020111000,[.raw 2 0x1f7f57f 10 0x12f0201330224020206]⟩,⟨2,0x36f2b36b7bc116,0x1001010112000,[.raw 2 0x1f775ff 10 0x12f0201310202020106]⟩,⟨2,0x2b781c08dc9f98,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020133020204]⟩,⟨2,0x61c59ff2ff78,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013302]⟩,⟨2,0x1c980856d26dc0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x12f0224020206013302]⟩,⟨2,0x1647926f3aad22,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013302]⟩,⟨2,0x68af16e08f7a0,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0xcb248332e543e,0x110101002011,[.raw 2 0x35ddff5 10 0x131020104012f020204]⟩,⟨2,0x24ad26872d6ca,0x110101002001,[.raw 2 0x35ddffd 10 0x13102012f0202020106]⟩,⟨2,0x212cda56b9428,0x112011000111,[.raw 2 0x35f5fd5 8 0x133020204012e02]⟩,⟨2,0x1fc65c391232d6,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10436.length) := [(0x69bc62f0df8ecc,1,13),(0xc3d8b4d2e51e0,1,14),(0x7f2606b15fd40,1,25),(0x784ff9f100fec,1,30),(0x18a5272246ecc,1,39),(0x29c13feb77a888,2,25),(0x15d826113c658e,2,39),(0x150d3afa82d7b2,2,42),(0x36dd0d8a372ea8,2,43),(0x6d7848e7ad4ae66,4,46),(0x17a27d36d94a690,13,35),(0x31a2cd331a14c,13,50),(0x3598a2fe439a1c,14,14),(0x97c0ccbc8389c,14,26),(0x720a77f1b58d4,14,44),(0xc400dfffb564aa,14,47),(0x3c8abc5eea2bbc,15,35),(0x5f7cec51b4b2ce,15,46),(0x4fb101d61fbb10,15,48),(0x15574e9c2409d0,16,35),(0x950c31921362b6,16,47),(0x688eb73ae81be,16,50),(0x9bfa8e5ff73f94,18,36),(0x31a2cd331a14c,18,50),(0x27695a087ab654,19,50),(0xd393f026c00034,21,35),(0x1cf3e13ccec696,21,47),(0x2808092160ea00,22,35),(0x19fa37cffeb98d8,22,36),(0x1fa94fd3372666,22,47),(0x5601dd6980a6d0,23,35),(0x10207847beea84,24,29),(0x9111f6105ae340,24,34),(0x56f7151ca490,24,42),(0x5c8703bb9123b2,24,46),(0x7498d94685f34,25,29),(0x15f823f678ca8,25,39),(0xa64d259f2306,25,42),(0x11b23a00c63a0a6,25,46),(0x527997895b7880,25,48),(0xf6f4c3fc93092,25,49),(0xa398baf006cc7c,26,35),(0x3c668241086db0,26,36),(0x14150673a2cd06,26,48),(0x17dfff3def5f54,26,50),(0xa9d1d2997480,27,27),(0x35325cdfed7a8,27,29),(0x6fe1e935b42ec,27,42),(0x16411a9b3d58e4,28,36),(0x10e40387a4e974,29,29),(0xdd55e23dc500,29,32),(0x93e55da169a0,29,39),(0x6d4f3773eea090,31,35),(0x1bc2373a4a4e4f0,31,36),(0x3c27fcf8807f6,31,49),(0x495a4d0e5ad94,32,32),(0x5f9673d6f0e886,32,43),(0x688fd7cf82ab00,32,46),(0x2c66a3f9a39c08,33,33),(0x2f44d529ef01c2c,33,35),(0x188ea4bd6d7a730,33,36),(0x11f5028cd2b5dac,33,43),(0x2ab6543dab5f32,33,44),(0x316e0d0ff05e36,33,47),(0x9f044375fdb4,33,49),(0xf05df62d6ffe56,33,50),(0x64f06e5f9cc98,34,39),(0x51ce4436445f8,34,42),(0x14410ccadf1e34,35,39),(0x90ced8c69796c,35,40),(0x1cadc749ee0ce,35,41),(0x1ab7c5567f314a,35,42),(0x31e92610e07e18,36,39),(0x14b83894b7998bc,36,49),(0x12f2664b3e7fe8c,43,43),(0x1b10a1a1e5b8d9,43,44),(0x75032625e04f8e,44,50),(0x6e2ebc890456f4,47,49),(0x894dc9138311d,48,50),(0x9f7b9953b74fdc,50,50)]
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
theorem conclusion : AffineWireTree.Solves t10436 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10436

namespace W113Vega13.C00.N10438
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10438
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10438.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x35a304fb8ac591764c,0x1001020111000,[.raw 2 0x1f7f57f 12 0x12f0201320224020b020208]⟩,⟨2,0x2b054c071ae1ac6d20,0x1001010112000,[.raw 2 0x1f775ff 10 0x12f0201310202020106]⟩,⟨2,0xb126c58271a7401d0,0x12011000011,[.raw 2 0x3df5ff5 10 0x13202012e020b020206]⟩,⟨2,0x62d3f40ad1e80759a,0x12011000111,[.raw 2 0x3df5fd5 10 0x132020204012e020b04]⟩,⟨2,0x1672af1c3000c735b0,0x112011000111,[.raw 2 0x35f5fd5 10 0x132020b020206012e02]⟩,⟨2,0xd8d705cf2dbb1be54,0x110211000011,[.raw 2 0x35f5ff5 12 0x1320224020b06012e020204]⟩,⟨2,0x1a0a6ade9dd31aef08,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f02240202060132020b04]⟩,⟨2,0x985e98b886dcddb34,0x1100120111100,[.raw 2 0x17df55f 12 0x12f0224020b020208013202]⟩,⟨2,0x86b6baaf2816dfe5e,0x1002100111000,[.raw 2 0x1fdf57f 10 0x12e020132020b020206]⟩,⟨2,0x1248825fe51f0c1872,0x1002100111100,[.raw 2 0x1fdf55f 10 0x12e0202040132020b04]⟩,⟨2,0x310f40c4aa0a94b5c,0x1001010112010,[.raw 2 0x1f775f7 10 0x12f0201040131020204]⟩,⟨2,0x564754b0df8efa1b6,0x110101002001,[.raw 2 0x35ddffd 10 0x13102012f0202020106]⟩,⟨2,0x6f19c831e5e05f08e,0x110101002011,[.raw 2 0x35ddff5 10 0x131020104012f020204]⟩,⟨2,0x154ed136ac535b19e8,0x1021010000011,[.raw 2 0x1f77ff5 22 0x13302012a012901280127012614214620141a01af11]⟩,⟨2,0xba97d7697932e0a9e,0x1021010000111,[.raw 2 0x1f77fd5 19 0x1330202040531052f0420021d021902100a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10438.length) := [(0x101c1009cff17465218,1,13),(0x17e003a675e9ae4114,1,32),(0x2f3976fe55856f190,1,33),(0x36707356cb0ef43ea,1,39),(0x601bac4331c10d2b0,2,24),(0x6e2051b9d6f8d4bd4,2,26),(0x1d6ee7771397f24424,2,39),(0x175b2715cbf77ed7a,4,39),(0x28adc2c8a55316b73c0,4,46),(0x8f19995b1f64a78c0,11,14),(0x99a25bc68ef097030,11,18),(0x41e74ff1f6d845bf34,11,19),(0xf5d092d74b1a8b38,11,39),(0xa8968ab88aa285f7a,11,42),(0x1162a6ce05f17027664,12,33),(0xfa9409882b42cd0878,13,35),(0x529253bab697a93c10,13,48),(0x309a911e9350f74b36,13,49),(0x336aab7d335697cbd8,13,51),(0x2c79471d23dab30ef4,14,14),(0xbf0437c0e09467d3c,14,26),(0x6564b42b1515c4904,14,47),(0x36f581d7ce31751888,14,51),(0xb01ff05a6a9be5814,15,48),(0xde3d7ce437d5347b2,15,51),(0x1db317d67f2d35b4,16,16),(0x1bedf7017ae01e8cc0,16,26),(0x970c027e49a0be8a8,16,31),(0x1b62ec77c949342d4,16,33),(0x2a62c0365411538de0,16,47),(0x29ae54c93fd900aeba,17,47),(0x268eeb5ad6aa0705b8,18,36),(0x5932a3a29973b71b08,21,35),(0xd42bdb32d29437bc3c,22,35),(0x129a43977b239d104a0,22,36),(0x6c7cd48a3adf95b4a8,23,36),(0x75396a28f01d3600c,24,24),(0x6133c2fc06ffb88e40,24,34),(0x3e73c1e8f012267938,24,46),(0x554b3e0f40e5527c7c,24,51),(0xe14d3e38cf674edb8,25,29),(0xccd20d0e323a78fb0,25,33),(0x2bc9d2b5ba619d750,25,39),(0x1fd837c791ee89b4c,25,42),(0x92b967cc49d2abca60,25,46),(0x5f61104af2e60b3cc8,25,48),(0xa6e12f6bc5d053e26,25,49),(0xe2e1789dbbb444df4,25,51),(0x98618dce2e84c81000,27,34),(0x593524447625421c,27,42),(0x6c7cd48a3adf95b4a8,28,36),(0x2a6bdd161511bd420,29,29),(0x52d7760200fa7b8e8,29,32),(0x4ede3e38f0d82f5680,30,35),(0xc8fdd85519e7b78a7c,31,35),(0xcaac6896f4979931a0,31,36),(0x4079a4091447e6b168,31,49),(0x550fbda5f242433a4e,31,51),(0xd42065e6f04799bf0,32,32),(0x63fcf958d27f3e814,32,47),(0x268b437cc6df166d78,33,33),(0x1390f57311ca89ee4e0,33,35),(0x17c8f190ce445ca8d00,33,36),(0x580fb90224d31bda1c,33,47),(0x16badf6fda048a7c7c,33,48),(0xdccdb8b3093722090,35,40),(0x7f1592fb6e007d014,35,41),(0x1a4d938c06c6cacdb8,36,39),(0x1baf8d71886f63210,36,40),(0x55bb1c64697dba5f9,38,51),(0x558442c91bd7f5a2c,42,50),(0x74ae00647f73df8b24,47,48),(0x59ea266c2f0900d03e,47,51),(0x3317b48eaef87b26b5,48,48),(0xb6276c45948f30c1a,49,49),(0x765047fb2cc1b2a465,50,50),(0x79f3ad3161a9a76915,50,51)]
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
theorem conclusion : AffineWireTree.Solves t10438 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10438

namespace W113Vega13.C00.N10439
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10439
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10439.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xa2415cda05d1e,0x1001020111000,[.raw 2 0x1f7f57f 12 0x12f0201320224020b020208]⟩,⟨2,0x463f464cf7ffe,0x1001010112000,[.raw 2 0x1f775ff 10 0x12f0201310202020106]⟩,⟨2,0xbef51aa686d6,0x12011000011,[.raw 2 0x3df5ff5 10 0x13202012e020b020206]⟩,⟨2,0x11003f61def42,0x12011000111,[.raw 2 0x3df5fd5 10 0x132020204012e020b04]⟩,⟨2,0x387074b53e7f6,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f02240202060132020b04]⟩,⟨2,0x1603f28307ea6,0x1100102111100,[.raw 2 0x17df55f 8 0x133020c04013202]⟩,⟨2,0x19683cd771a94,0x1100120111100,[.raw 2 0x17df55f 12 0x12f0224020b020208013202]⟩,⟨2,0x31932569ae328,0x1002100111000,[.raw 2 0x1fdf57f 10 0x12e020132020b020206]⟩,⟨2,0x134a9868cccaa,0x110101002111,[.raw 2 0x35ddfd5 10 0x1310202020106012f02]⟩,⟨2,0xd8d676a0d806,0x100102111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0x5182f5e2d3ac,0x1011010002011,[.raw 2 0x1d77ff5 6 0x12c02013302]⟩,⟨2,0x214962ac21344,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12b02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10439.length) := [(0xbf304f1b03930,1,4),(0x459c645ee04148,1,11),(0x2ec4466bef32c,1,13),(0x3800dd8a51d88,1,15),(0x3800dd8a51d88,1,26),(0x243de88e86ba4,1,33),(0x9c45956acfc7e,1,47),(0x379937aeea478,2,24),(0x3f447bb144f56,2,39),(0x19ff4cedc934ea,2,46),(0x1a1cae5cf58fa2,2,48),(0x8bd8270b6c4bc,4,12),(0x1dd69096e3178,4,33),(0xeb815dbb7b5f44,4,46),(0xdc186b7952e7a,4,48),(0x1535831be76e0c,11,11),(0x43748597d6888,11,16),(0x2612b647859ab8,11,48),(0x6cc5789c4594c,11,49),(0x60cc6aa18c328,12,13),(0x3ba85a40aafbbc,12,33),(0x75e80c1b733f40,12,47),(0x17a52f6f2aa4bc,13,35),(0x474c6e2c02750,14,14),(0x1112d0c5854bc,14,25),(0x4290a86244470,14,26),(0x16d5fba823088,14,31),(0x520abd20bde54,14,47),(0x412180c01883c,15,35),(0x34e6e2c11f8be,15,48),(0x1064e6b2fd2c4,16,26),(0x35186977a838,16,33),(0x3a5fe9c2cf1e8,16,36),(0xa17c223293a86,16,47),(0x18e7966efd0fc,16,51),(0x1d955fedf6aa4,19,51),(0x3d6ba9151405c,20,35),(0xaea709977da40,21,35),(0x18ccc59f995f44,22,35),(0x29fb645e1d13d8,22,36),(0xab028736ac204,23,36),(0x20360056444bb4,24,34),(0x2b3a86ce6c0f6,24,46),(0x14a5361e1ef420,25,35),(0x1136c8f97a738,25,36),(0xf8859d7004,25,39),(0x14dd9f749cae,25,42),(0x161c61ba0b7d38,25,46),(0x222bfdc143c508,26,36),(0x5f6774469780c,26,48),(0x9ef99e096dc28,27,34),(0x9b538266028,29,29),(0x381fd969e267c,29,34),(0x31cce7f7ed3f4,30,34),(0x1bdcc57f9215c,32,34),(0xaa693493cc98,32,35),(0x3bb0fdb542b5e,32,46),(0x366e1a426cd1c,33,33),(0x499121d6f168,33,34),(0x438c997029f4bc,33,35),(0x3a20092412e2b0,33,36),(0x63fec8577f364,34,50),(0x29b83bfac2055c,34,51),(0xacf106261912,35,38),(0x89d16ea9a4ec,35,39),(0xec1749fe91c2,35,40),(0x224dc77effac70,35,44),(0x58237c4303328,36,39),(0x706a371c5bd78,36,44),(0x2a884ac4641ba,36,48),(0x6dad80a3972306,36,49),(0xecd95dd0533,42,42),(0x4cc2ae228075c,46,46),(0x993244ae4ac9,47,48),(0x157faee0e25ae9,47,49),(0x420dc20476370,48,51),(0xc66ea943627bf,50,50),(0x1420f6818a028a,51,51)]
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
theorem conclusion : AffineWireTree.Solves t10439 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10439

namespace W113Vega13.C00.N10443
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10443
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10443.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x201754db743f4c318e,0x120100111100,[.raw 2 0x37df55f 10 0x1320222020206012b02]⟩,⟨2,0xaba670db01273d6fa,0x120101011000,[.raw 2 0x37ddd7f 10 0x13202012b0222020206]⟩,⟨2,0x197f87c3fd801ccce,0x110101021000,[.raw 2 0x35ddf7f 8 0x132020131020004]⟩,⟨2,0x752c0342fb032403c,0x110101021100,[.raw 2 0x35ddf5f 14 0x13202020401340131012b022208]⟩,⟨2,0x6c64d3300a41be180,0x1001010120011,[.raw 2 0x1f777f5 14 0x1340131012b0222080132020204]⟩,⟨2,0xc57815c99c481a2e4,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201320222020206]⟩,⟨2,0x492927b18cf317a34,0x1001000112001,[.raw 2 0x1f7f5fd 8 0x130020133020604]⟩,⟨2,0x756c31de1729dc3d2,0x1021010100111,[.raw 2 0x1f777d5 10 0x12b0222020206013202]⟩,⟨2,0x1173655f4c5ad5d006,0x1001100112000,[.raw 2 0x1f5f5ff 14 0x12e0201340133012b022302020a]⟩,⟨2,0x4e91ebddfbeabf32,0x1001011020011,[.raw 2 0x1f75ff5 14 0x1340131012b0601320222020206]⟩,⟨2,0x232bc00a037fa232a,0x110011002111,[.raw 2 0x35f5fd5 14 0x1340133012b022302020a012e02]⟩,⟨2,0x1a4f0785a1ddca920,0x110011002011,[.raw 2 0x35f5ff5 14 0x1340133012b022308012e020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10443.length) := [(0x117f66d0684e386aa2,2,39),(0x4f7a16d140e500a564,12,14),(0x1216b8f8607bd7659e,13,48),(0xb0b9375d6cfc1055a,13,49),(0x1ec2d80d0ca6153ece,13,51),(0x3dda41ad43cd063822,13,52),(0x6bf12584c78d57810,14,14),(0x19c9c3b3488525668,14,16),(0x268af2ee58bcc1bf72,14,44),(0x1f336150399aa3099e,14,48),(0x11965efa911132d4,15,34),(0xa26d1a2343d501c50,15,35),(0x304852b36d29e77b0,15,49),(0x215c7418b120858b22,15,51),(0x19f8275a22aa82c908,15,52),(0x1b0fdd4a41cca90c8,16,48),(0xb45f1939cf1535eb2,16,49),(0x3ab8eda8d42973208,16,50),(0x1dd9212228590fc5e2,16,51),(0x18839dcd9217baa1ac,17,49),(0x4d8b9d717263f2cde,18,49),(0x1951abe0e33a192084,19,48),(0x176eb98b0a705ef46c,19,49),(0x926aa3b067b9e7e,21,42),(0x8462d2bf4a03b8cce,21,46),(0xba7a75f7588223c58,21,52),(0x33f04eb44555059210,22,36),(0x22adfa7f5135469bc,22,51),(0x401586bea69762eed0,23,34),(0x66344890e4e02876,23,48),(0xfbdaa0d7294776b8,24,24),(0x27fc5fe14c0ba0020,24,25),(0x531dfd2dc5fa307044,24,34),(0x26a6a0ddb22a90a9e8,24,35),(0x398da345025b02ce86,24,52),(0x10937792ca398334,25,48),(0x1f339d0b03766c7306,25,51),(0xc25a052b80f0c22f4,25,52),(0x4648c4cbb193688864,26,34),(0x101c810028bda91594,26,48),(0x8be619a53bf3977ba,26,49),(0x1ba729e17ea143cab8,26,51),(0x59d1149e496222450,26,52),(0x14668d1d6f155b7e2,27,42),(0x1951abe0e33a192084,27,46),(0x226859c418be559914,28,36),(0x54c0a958b5f601a36,28,49),(0x6e1ab8d9e8c778504,29,29),(0x839b1685f721a2b9c,29,35),(0x1b799990d0af456a6,29,39),(0x18db7d9356159a9cbc,29,47),(0xe2ac5649fbbef7c6c,29,50),(0x3d0bf1efa1019deb4,30,34),(0x2e8f27f9c2768124c4,30,36),(0x1902e2475632dfe904,30,49),(0x1611e94040e3e53390,32,32),(0x748f69a9f1d78276a8,32,34),(0x492eba29cfd7e740c,32,36),(0x4baa25a3b92835bc18,33,34),(0x1319b861855175f8b0,33,36),(0xe2615bbcd73538db0,33,51),(0x66bc28fc08b2b79500,33,52),(0x1750a5240ebe5b806,34,38),(0x17027051bdf9b620e,34,40),(0x1139b482d6b349cb0,34,41),(0x308eb68506efa799a,36,39),(0x3b237b3d4e41af21b,39,43),(0x32ef442e42b9365eb,39,48),(0x502c0f130b98e672,39,50),(0x2d9bd607a1d4a97c,41,48),(0x589f0c4ada79a5e8b,41,49),(0xf4d3489994872532,41,51),(0x6f1e5a380444518a2,41,52),(0x419e8a67bd2fc9b53,42,43),(0x9ad90d28a992510a,42,52),(0x1d23226ea5d45596dc,44,44),(0x47826e267b2fe15128,45,46),(0x56da14a6c507270e35,46,47),(0xcfc334df78618e27f,47,47),(0x2639b52356c8457ca,50,50)]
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
theorem conclusion : AffineWireTree.Solves t10443 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10443

namespace W113Vega13.C00.N10445
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10445
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10445.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x7eb8d3de5451af3ae,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13502012b020b04]⟩,⟨2,0x1320f1e19c69c78,0x2100100111100,[.raw 2 0x37df55f 8 0x135020b04012b02]⟩,⟨2,0x5c2263ce0c8901a36,0x1001000112001,[.raw 2 0x1f7f5fd 8 0x130020133020604]⟩,⟨2,0x33b86c857a076b1e8,0x1001010120111,[.raw 2 0x1f777d5 8 0x131020004013202]⟩,⟨2,0x1fea474beea2f40d2,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201320222020206]⟩,⟨2,0xaf2cd1289d666bd8,0x110101021000,[.raw 2 0x35ddf7f 8 0x132020131020004]⟩,⟨2,0x8bd9953e68bcfb5a,0x120101011000,[.raw 2 0x37ddd7f 8 0x132020134020004]⟩,⟨2,0x4e99d484f58184fe,0x120100111100,[.raw 2 0x37df55f 10 0x1320222020206012b02]⟩,⟨2,0x2607d77550c8f9720,0x110110002110,[.raw 2 0x35d7fd7 8 0x133020130020604]⟩,⟨2,0x58c1673776fd4c4a,0x1001001112001,[.raw 2 0x1f7d5fd 8 0x130020604013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10445.length) := [(0x2a4f7f73e8e1511a8,2,42),(0x205921a55dfa11e2,6,42),(0x68bd3830168ea0d74,11,14),(0xbf4972d01c21cb0,11,19),(0x3114606fb7f295190,13,25),(0x14f24e9576a43c2d90,13,35),(0x9c8772119ca63dbae,13,48),(0xa70a26ab5ce4ba576,13,51),(0x34fba6548abd535ac,14,14),(0x78d7d179b9216510,14,16),(0x1df1b17c06c463184,14,18),(0x24cf2e5fc7ff02adc,14,19),(0x20ae2fc7bc7bc5500,14,25),(0x15ba52961584bbd1c,14,31),(0xdb40cbbd902fcedaa,14,44),(0x36346e6dcddd8eee4,14,48),(0x1d79cea5da6ff62e8,15,25),(0x2e502650e40b7208,15,31),(0xea0917837d09a13a,15,51),(0x91172f0023381281c,16,49),(0x643b90129e0beae98,16,51),(0x7021ed30f8bead16c,18,53),(0x1b74af1c2f00a39a0,19,29),(0x36be015cb13001b38,19,48),(0x365e5ca34921f0ce0,19,49),(0x5fa4b9680e10e58,19,51),(0x87c8d8a74acaee6c0,20,36),(0x11eee2c382a32b08,21,46),(0x6ccf830006634ccf6,21,47),(0x17a4a523d335d1f6e,23,53),(0x25c35d9445b7db31c,24,25),(0x13220206d076212558,24,34),(0xb2b94b46cf39c3e4,24,36),(0x412e7d9d8f5d5f04,24,42),(0xc5457caaff9e8842,24,44),(0xb81716eedb40d29f6,24,46),(0x25287340297a78d8a,24,48),(0x3b49ff525df735eb8,25,27),(0x15b0aff82f5f99f0,25,38),(0x876355d2ac534f3ae,25,49),(0xd0f87f1768764cc4,25,51),(0x474c47cdeeb85d548,26,36),(0x33fb9c06169c30eec,26,47),(0x8dce461fb332bf426,26,48),(0x3ce2992f6c003dda,27,42),(0x314c4ee8081441912,27,43),(0x4d46971e9c2f646ee,27,46),(0x2ad1e8b2dc61e79ca,27,47),(0x5847c2e1d3b2b55c,27,52),(0x222c577007c8d75e,29,41),(0xf68bf80df87b12a,29,46),(0xd0730a6a83bc7bd10,29,48),(0x14907a457e03201d0,30,49),(0x4a0d0f4fd3a25cc0c,30,50),(0x21e412f3ca0560870,30,51),(0x8ee680340c99af486,31,49),(0x7b1dc5a96fb699fce,31,53),(0x23e52cbbd31f9750,32,39),(0x572e37f954ff8572,32,42),(0xbb110bf78a51faf4,32,46),(0x2a6c1f528432c63e0,32,50),(0xb93ac005fe1fb499c,33,36),(0x21b4af0161d6ee46c,33,46),(0x44a3b5c6758199010,33,47),(0x39c85aa09368c7e90,33,50),(0x4cdfd9d0494442dec,33,51),(0x52b4a0cd2167cd98,35,38),(0x37a380ab8b444cf0a,35,39),(0x84e23b54103e7f90,35,41),(0x7836d7d12734e908,36,38),(0x990ce19f25a14900,38,50),(0x7f560d0ecf9bbfac,39,49),(0x510a2bc536cb2c9e,39,50),(0x957444022aeee63c,39,53),(0x1deb739c7c791f572,40,48),(0x94f15aca7d3c1567,40,50),(0x2c6ea19023fa9782,41,48),(0x14f5e4750467115ec,41,50),(0x33248789ee1a9846,42,53),(0x4c0a777087e198709,44,53)]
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
theorem conclusion : AffineWireTree.Solves t10445 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10445

namespace W113Vega13.C00.N10446
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10446
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10446.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xa1f11a56ac25b1f18,0x1001020111000,[.raw 2 0x1f7f57f 10 0x12f0201350224020206]⟩,⟨2,0x1daaf77770ec35e6e,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020135020204]⟩,⟨2,0x145533e7d642e3dea,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e0201350224020206]⟩,⟨2,0x35fd764c684f6f6b4,0x1001010120011,[.raw 2 0x1f777f5 14 0x135013101300224080132020204]⟩,⟨2,0x183151e8c7dec8abe,0x110101021100,[.raw 2 0x35ddf5f 14 0x132020204013501310130022408]⟩,⟨2,0xc9077615181defbe,0x1021010100111,[.raw 2 0x1f777d5 8 0x134020004013202]⟩,⟨2,0x33e6d09f5fa320c86,0x1000120111100,[.raw 2 0x1fdf55f 10 0x12f0224020206013502]⟩,⟨2,0x230f054430c8bc1ee,0x112011000111,[.raw 2 0x35f5fd5 8 0x135020204012e02]⟩,⟨2,0x302f7c0cb14c23ac0,0x120100111100,[.raw 2 0x37df55f 10 0x1320222020206012b02]⟩,⟨2,0x32adc1fd39f808c1a,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201320222020206]⟩,⟨2,0x7b43478e98b688b0,0x112011000011,[.raw 2 0x35f5ff5 8 0x13502012e020204]⟩,⟨2,0x10c294ae349d70cbc,0x110110002110,[.raw 2 0x35d7fd7 8 0x133020130020604]⟩,⟨2,0x9070bd79a344017c,0x1001001112001,[.raw 2 0x1f7d5fd 8 0x130020604013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10446.length) := [(0xcb5287c74b5a2324,0,39),(0xb4300d0d89da0ddb4,1,14),(0x1e6405d4f1fbc525c,11,33),(0x2882a765b079cca74,12,33),(0x13bd75c17dd9f5028,13,47),(0x15e32d0ec78d213de0,13,48),(0x9f6ea8b63c68fb4c,13,49),(0x562efc655d98c9eb4,13,50),(0x29b82d8adb06b01fa,13,51),(0x6edd590f9aac6d8ec,14,14),(0x897231d59ddf7d7c,14,16),(0x614012a96cbf43ac,14,19),(0x8ed279915c34861f8,14,35),(0xfb65a687e35b8010,14,39),(0x846a1657e7336604a,14,48),(0x37cb222143703c5ba,14,50),(0xd2c034fc8923c839a,15,48),(0x7d17d6e28a7e74840,15,51),(0x2a7956740284250d0,16,26),(0x572ad7e7f4183dd28,16,33),(0x2af3af92c155d736c,16,35),(0x2c78ff178459fc06e,16,47),(0x12547ff5bcf7484b4,16,48),(0x57395dd8fc26535d6,16,51),(0x2c97c285ead0f3a64,17,29),(0x614012a96cbf43ac,17,32),(0xbc562d72f139aa112,17,48),(0x1f79132b754de9004,17,49),(0x632955c4111db00ac,18,36),(0x14cfa599f14fec482,18,49),(0x10b012378acf79a64,19,25),(0x39159108d14640c4a,19,48),(0xc3a17636c4083e6e6,19,49),(0x6fc19285ca4e45c88,19,50),(0x9b571cffa4388a3e,21,46),(0x55e75f2582abae6d8,23,36),(0x75427570b7ae03256,23,48),(0x3d510793e3b58252,24,42),(0xe622be2124523c924,24,46),(0x5693f19457c8f5e8e,24,52),(0x2b0c6f52353873508,25,29),(0x56430a6637a2de18,25,39),(0x29b82d8adb06b01fa,25,44),(0x8f29c71909356be22,25,46),(0x139909ad8d8c55dc6e,25,48),(0x16c065d31d518b6cc,25,49),(0xa72df985839f876aa,25,51),(0x42aea4e7dd869bc1c,25,53),(0xe56d7be4ec5c23c10,26,35),(0x26d024cf61365625ac,26,36),(0x35f6e4394ede6e2ae,26,47),(0x231688d2562dd0dc8,26,49),(0xdeb73ecb36bf54e0,27,42),(0x32e2c4bfcd471b4c,29,39),(0x7639bc6032db2931c,30,35),(0x113b5646a0262ab98,31,34),(0x8fc1baf49331777ca,31,48),(0x5bc87c0e10edcaaf4,32,32),(0x999075939d58d4976,32,46),(0xb7460536713f483d4,33,36),(0xbb909e8bab1c54b80,33,48),(0x2931d74843c4974e8,35,38),(0xc4c1388cc871079c,35,39),(0x432e81e8ac9f1bb8,35,40),(0x18f4303e595898c5c,35,42),(0x6ba561a055cda2c54,36,39),(0x307a2714bc48438d6,36,40),(0x2eb812e358349821,38,49),(0x3fd80cd73704168,39,43),(0x2b69fee879bf2f2f,40,48),(0x1cfd72d9beb25d3e,41,47),(0x9e96c6f5c534753,41,48),(0x177210ac4e18435862,47,49),(0xd2e5313b5540bc39e,47,52),(0x120ddd10f5a5ab687,50,50),(0x9ac0d48fe634d6c1a,52,53)]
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
theorem conclusion : AffineWireTree.Solves t10446 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10446

namespace W113Vega13.C00.N10450
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10450
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10450.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x12153ad90e6e967ee827a,0x1001020111000,[.raw 2 0x1f7f57f 19 0x12f020536053114240a23041f041b020e140f]⟩,⟨2,0x277723baced6f48d36c,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e020536053114240a23041f041b020e140f]⟩,⟨2,0x23231732d42922c82102,0x1001010121000,[.raw 2 0x1f7777f 21 0x12f020536053114240a230421041d020e14021411]⟩,⟨2,0x1590500dc281149a3368,0x1001000111002,[.raw 2 0x1f7f57f 19 0x130020536053114240a23041f041b020e140f]⟩,⟨2,0xe6eb6ac3914fd9d422c,0x110101020111,[.raw 2 0x35ddfd5 21 0x536053114240a230421041d020e14021411012f02]⟩,⟨2,0x10f8ae643b7de5ee19b0,0x1001010120111,[.raw 2 0x1f777d5 21 0x53605330a310a240a22021b061a020e1411013202]⟩,⟨2,0x14091b57afbaa3a42de,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x12e020536053114243223041f041b020e140f]⟩,⟨2,0x7179fb44e764cef3b4a2,0x120101011000,[.raw 2 0x37ddd7f 10 0x13202012b0222020206]⟩,⟨2,0x1d5461b52b69a3c73b0a,0x110101021000,[.raw 2 0x35ddf7f 21 0x13202053605330a310a240a22021b061a020e1411]⟩,⟨2,0x3d09321255a78bba9d6c,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201320222020206]⟩,⟨2,0xf0b44449f6d63578574,0x110211000111,[.raw 2 0x35f5fd5 19 0x536053114240a23041f041b020e140f012e02]⟩,⟨2,0x667331ed393a366354,0x110011200111,[.raw 2 0x35f5fd5 19 0x536053114243223041f041b020e140f012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10450.length) := [(0x42793e2d4cd5c20cbd84,11,25),(0x6771a86b4872bb84b800,13,47),(0x2003ff9a21e230ff0a4,13,52),(0xf38e84616f43ef2861c,14,31),(0x51d3c808ff96c0cdc86,14,39),(0x3c6bbe0d080527dcbca,14,42),(0x23bdc467f64314200f66,14,44),(0x80531360d8a66f6a783c,14,48),(0x12efbb3b5a34cc9db2c4,15,46),(0x898932e46e16577e3190,15,47),(0xf201248d6a2b212a3832,15,48),(0x342c5a52009fada41186,15,52),(0x201ff375eb1d39775304,16,16),(0x1d84aa3463a9ae8afe58,16,26),(0x2229fd5d0f9dd2aa9350,16,30),(0xcde7099098a87e9ed6e4,16,31),(0x2805af64250a576c5634,16,33),(0xa18ac47d9e640b6422e,16,39),(0xf280ff7b743237fb3566,16,48),(0xf4eae8aa7aa347c2bfe,16,53),(0xf372277904d5ed9ccbf0,17,36),(0xa83856133d5bc3cc001e,17,49),(0x223e69c601df0119dec2,17,51),(0x6757276352e4173e43fa,17,52),(0x86c2fa1afb8d38a4cb60,18,36),(0x41665df81d4e335a4b2c,19,49),(0x883a4d7e5b8e17334fa,21,39),(0x3c5cfbd89582049296d4,21,48),(0x437b08dca849e2203d84,22,35),(0x2012b334d50f6ea821258,22,36),(0x6757276352e4173e43fa,22,52),(0x3d57871f679c1237caac,24,47),(0x5e2683204abc5d47e190,25,34),(0xca379b2f81706ac11a3c,25,48),(0xdca0f3eed546350a06c0,26,35),(0x496c54514477a4bed12c,26,47),(0x4238025aeb2da57efe1a,26,52),(0x1ecc0fa7ebd81ac0a2ee,27,42),(0x693dcc2dd0f5d177d24,27,47),(0x320800a7d6fcfb36665c,27,51),(0xe318ff7ae467e1615c98,28,35),(0xa09fc14d97921f549f14,28,36),(0x4231d629c8b7e331705e,28,54),(0x815243aa93d4bc24e226,29,49),(0x8ce23744bbcbecafb1da,29,50),(0x5e8638663db6a01a0dac,29,51),(0x1bad44f2fde69b3b240c,30,34),(0x7d99725a544c2c872c,30,35),(0x3db6812b2d20320b70c,31,42),(0x37ec02d0c8a13fa03944,32,32),(0x321430112f3df683ac58,33,35),(0xcc49648ea4f6b08a929c,33,36),(0x1473cce02fd0e26ad750a,33,48),(0x673c80192acd91f99cfc,33,50),(0x13113b6198215995dffc,33,51),(0xbf7c70e6b50a6a7ac200,33,52),(0x17ca29828798d6c88f78,33,54),(0x29419418c11cfd21f8fc,34,38),(0x1c64ec68daad38712f50,35,39),(0xce4459ee666da0bb240,35,42),(0x2635c0ca061ddf817420,36,39),(0x18aec8fd3955fad04c62,36,40),(0xc1e389befc36c6093c0,38,46),(0x46420bd2dde0274f843,38,47),(0x8080ccabb181cd24994,38,50),(0xd6ce8434ea842e9f18b,38,52),(0xf47ec6d0cdc900aedb,39,42),(0x63815f51d7db77c4d18,39,43),(0x36c6b82f46a454ced0c3,39,49),(0x4d6d80b4d0f578b18ae4,39,54),(0x9b104adbb0a1b26e4bb,41,46),(0x5c9cdc9912d4a3de018,41,47),(0x176281664ca543320505,41,48),(0x3e196dcf2ce4c00bff7,41,50),(0x141fe687a565b97dd622,41,52),(0x55411ff5d8ecfe6e8d2,41,53),(0x1260286e530690e0b23d,42,44),(0x7a5e11d6e7add0a64d8,42,48),(0xd9f1e3e02aab7aaae70,42,51),(0x10ea33147c1c614efc30c,46,49)]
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
theorem conclusion : AffineWireTree.Solves t10450 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10450

namespace W113Vega13.C00.N10452
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10452
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10452.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x441fcc8cf9e381e9a4be,0x1001000112001,[.raw 2 0x1f7f5fd 21 0x130020a360f3205310a24041f021e021b020e1411]⟩,⟨2,0x67a697809dcd44e89e7a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13702012b020b04]⟩,⟨2,0x9569be32777cbd7a69c,0x1001010120111,[.raw 2 0x1f777d5 8 0x131020004013202]⟩,⟨2,0x2428ce5089c688244570,0x1001010102110,[.raw 2 0x1f777d7 8 0x136020132020004]⟩,⟨2,0xfe5392ece2c3a20a076,0x110102011000,[.raw 2 0x35dfd7f 23 0x132020f3605350a3314240a23041b02190215020e1413]⟩,⟨2,0x51c4eb5e1c794e9126e,0x110101012001,[.raw 2 0x35dddfd 8 0x132020004013602]⟩,⟨2,0x34d1ad726ee67381fc6,0x120100111100,[.raw 2 0x37df55f 10 0x1320222020206012b02]⟩,⟨2,0x131fe956be87a2e9d080,0x1001002110001,[.raw 2 0x1f7f5fd 21 0x133020a360f3205310a24041f021e021b020e1411]⟩,⟨2,0xfd2b29cec7ea4438208,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201320222020206]⟩,⟨2,0x23ce8510393a97dcdb0,0x110110201110,[.raw 2 0x35d7f57 21 0x5360a3205311e22041f021e021b02101411013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10452.length) := [(0x1385d22a0fe0bff6ceb8,2,42),(0x1b0cab5e8fe0c4e638c,13,13),(0x8463d46a07a8200218bc,13,35),(0x562f193579a6ad340cb4,13,47),(0x221d98c909cc40ba3652,13,52),(0x837573d46246822aca8,14,31),(0xcb3df8c492944afe283c,14,35),(0x4f788713279ac1c1b62,14,40),(0x72236f5302eee76bf716,14,44),(0x72236f5302eee76bf716,14,52),(0x2d879173a4410a162d54,15,31),(0xf77883770f340a7313c,15,44),(0x178588ddbd55402d5ed2,15,47),(0x21bbc6875023a60f17e4,15,48),(0x16b1f6f936698e39bd72,16,49),(0x802013ae9fc90093096,17,48),(0x4f92a129aae5aa81b68,18,29),(0x1be67165f3a7234b75c0,18,55),(0x4c0aa2e37e1f1a698f2c,19,49),(0xe69910798bf1228448c,20,54),(0xf77883770f340a7313c,21,44),(0xf2515ab7d272c66da6,22,42),(0x94060d45ace233870aa,22,46),(0xf77883770f340a7313c,22,52),(0x580d1834cb652dbf60c,23,29),(0xb70a4e2ba327a2652c2,23,55),(0x1d451e076f8e1ed18a28,24,25),(0x4fcc1fbf0835793a960,24,31),(0x92d9ccc07e66ef7a4f6c,24,34),(0x4eed395bffc15b4769ac,24,36),(0x930dca783a9ab456ca08,24,46),(0xdeaf33c03febc5c7790,25,27),(0xf34b3252c33deca326c,25,29),(0x31866c6efad4c36bf3de,25,49),(0x3b2c05c1e762e16f6968,26,34),(0x4d378e0c216d09d5cbc,26,44),(0x9b65f16b6414d9e31ba,26,46),(0x4123a406c0d20f21da7a,26,47),(0x39ed86db94a4081a62cc,26,48),(0x2c8f064a85f412eb90,27,39),(0x3bf5bae4704f5e7ab52,27,42),(0xf77883770f340a7313c,28,55),(0x62fd0162d2e19dc7a18,29,29),(0x15adad91095817fcef3e,29,46),(0x6837e2f914a56fd5a6ce,29,48),(0x3fcf63820655c714cd6,29,51),(0xc0c04da11054897a52ca,30,50),(0x89b813a3912eafb9aa7e,31,49),(0x2305c4331fe98392e8e6,31,55),(0x206db0664d34d19b46a,32,39),(0x19cf5a2d1a866574dee,32,42),(0x1df32060a60dee6aee86,32,46),(0x32e885a27e5bf6bd3da,32,52),(0x19da24aed2ebf190e4068,33,36),(0x1709a001e41e228853ec,33,44),(0x68d78caacfdce8eb32c0,33,47),(0x4b6a51096eb007912de2,33,52),(0xca9f514da5dd15af5b8,34,38),(0x17d0e8a783b3fcab1952,34,41),(0xe9bc7c7ea67d96f8b04,35,38),(0x101ef63d3a23bea220d2,35,39),(0x170b1146b2c4e3ae3fb0,36,38),(0x6b6bd53eaad19122cb,38,47),(0x36328afa957e7afd666,38,48),(0x26379c54e8bb6457a1,38,50),(0x133483f0f4b49b17bafa,39,49),(0x2808428d31e3027a50f,39,50),(0x5271ddff0899b86e248,39,54),(0x44cc0e2e22cbe162b89,40,48),(0xa5c6ffe4868385bd9ad,40,50),(0x89c93c10c8bad2e443f,40,51),(0x55cb4dce5f058d26901,40,53),(0xa40c7d20424b82f6497,41,47),(0x4ddff53c129b3c88c63,41,48),(0x6f141f84b0d0e8668e1,41,49),(0x6ac2e317be0a6b1bbe6,41,50),(0x426af6ff6c6b30ee81c,42,48),(0x4abdfd9f73e7ecf9879,42,51),(0x94fff4f1f841f993643,42,55),(0xd0ded8b546983661c990,48,48),(0x1bf957f4acb5c6a48b18,51,51)]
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
theorem conclusion : AffineWireTree.Solves t10452 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10452

namespace W113Vega13.C00.N10453
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10453
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10453.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x168a0cf57591e65daf53a,0x1000120111100,[.raw 2 0x1fdf55f 10 0x12f0224020206013702]⟩,⟨2,0x4342974ff530c5aa5bd44,0x1001020111000,[.raw 2 0x1f7f57f 10 0x12f0201370224020206]⟩,⟨2,0xe2547b827333bcece396,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020137020204]⟩,⟨2,0x6034c8e6b6336e875950,0x110102011000,[.raw 2 0x35dfd7f 23 0x132020f3605350a3314240a23041b02190215020e1413]⟩,⟨2,0x3797368bf5c79edc47c6,0x120101011000,[.raw 2 0x37ddd7f 10 0x13202012b0222020206]⟩,⟨2,0x2c6d2784e133d8ea63ec,0x120100111100,[.raw 2 0x37df55f 10 0x1320222020206012b02]⟩,⟨2,0xaf7c9ad4344be7527ce2,0x110101012001,[.raw 2 0x35dddfd 8 0x132020004013602]⟩,⟨2,0x7381911f669037f85ce,0x110100121000,[.raw 2 0x35df77f 12 0x13202220401350131012b06]⟩,⟨2,0x44b514f0c8b0f5acfd8c,0x110101021100,[.raw 2 0x35ddf5f 14 0x132020204013701310130022408]⟩,⟨2,0xdfb473e2295f7258b96c,0x1001010102111,[.raw 2 0x1f777d5 27 0x1e360535193014241422061f041b021a02190215040e2817013202]⟩,⟨2,0x138f9787d2b76f3b5b26,0x110100211100,[.raw 2 0x35dfd5f 16 0x1320222020206013701360133022408]⟩,⟨2,0x1122dbfa3fee122afa9fa,0x1001010120011,[.raw 2 0x1f777f5 14 0x137013101300224080132020204]⟩,⟨2,0x97180b16827aa0f40574,0x1001002110001,[.raw 2 0x1f7f5fd 21 0x133020a360f3205310a24041f021e021b020e1411]⟩,⟨2,0x41b6989d502ff7b5cd36,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x1330205360a3205311e22041f021e021b02101411]⟩,⟨2,0x15886ed23106085080d2c,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201320222020206]⟩,⟨2,0x58a19ee98b6d2bf377c,0x1001011020111,[.raw 2 0x1f75fd5 12 0x1350131012b060132022204]⟩,⟨2,0x44f6b4e077ec5018a6b6,0x110211000111,[.raw 2 0x35f5fd5 10 0x1370224020206012e02]⟩,⟨2,0x363487e9b61b903fb7b6,0x112011000111,[.raw 2 0x35f5fd5 8 0x137020204012e02]⟩,⟨2,0x3b1dc3015eda75eed2c2,0x1000100121001,[.raw 2 0x1fdf77d 14 0x130022404013701320131020208]⟩,⟨2,0x2cc2511f9480a681c8f4,0x110121000111,[.raw 2 0x35ddfd5 10 0x1370224020206012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10453.length) := [(0x19d10ff54f71f6ec4ddc,10,39),(0x4eef3440658e9b60c272a,13,48),(0x2647a898efbe789110290,13,52),(0x16980b5501c709c2b4598,14,14),(0xdaa66dc1542db9737594,14,22),(0x4832456c65cd1b139884,14,31),(0x1bc542680266d93881320,14,35),(0x31c21ffb20eb5dcf3600,14,39),(0x1ee13f912d41196ef016,14,40),(0x1dc1f9d1d96827f2bf98,14,44),(0xa48d64703ce91296a250,15,16),(0x51c21290b6ac268155d36,15,48),(0x170d49d37ac1efd675e4c,15,52),(0x345ff656912067cae28aa,15,54),(0x5fefbda08e5bb4bae68,16,16),(0x196b0ea246a09d73d9170,16,26),(0x153a79cfec44ea7da445c,16,31),(0xe292ac58208e1ef1a008,16,33),(0xa1f87106fe7805f53154,17,29),(0x44c49bfd2e402b53f5cd2,17,51),(0x4a7541cfbb2b87b498c80,18,36),(0x2fcc00af849326484606e,19,49),(0x45f232248129e584e5274,20,36),(0xcafb5445fe20a5a3f6,21,39),(0x293e9ff559f6192615e,21,42),(0x29d965507f4471084204,21,47),(0x5e1e88d376847b58cf10,21,48),(0x18653070c8756d82cb5a6,22,51),(0x29a99008372bd0a675f4,24,24),(0x17faba7d69f963e1a5f8,24,29),(0x323b14281a2aff01d4866,24,46),(0x43fc16a8768b0fc263da8,24,49),(0x18139e77bce944b460230,25,29),(0x131099e34e07fce2dabda,25,44),(0x63f613cb6b66fddeda7b8,25,48),(0x683c98627fab2c740224,25,49),(0x2e6aa0162ffb32fa8051e,26,47),(0x120c01681feee44ef3a7a,26,52),(0x419d5c5f14a943666154,27,42),(0x354bde1735d0a056b9398,28,36),(0x170421673428ceec2b00,29,32),(0x1736401c6b91f046d520,29,39),(0x162251ac4b598be76800,29,42),(0x107177a41fce7cbd6c046,29,51),(0xf86013f2ac47c339b928,32,32),(0x7ea057094527cd1c22a,32,39),(0x26ad29a488b92ee154d82,32,50),(0x7edf22257be2fa3ba4134,33,36),(0x1af8e30af4c71bd648102,33,46),(0x1b5125b89d23832418f80,33,47),(0x5410d7748cb8ab0e03908,33,48),(0x2f9b1e2e67d591fbce5d6,33,52),(0x16b1d70b8677d431100be,34,38),(0xd5e2690101b875dbc70,34,39),(0x32efe343a843c45613ba,34,41),(0x639b817e14167cb6d9c4,35,38),(0x3b3f5f7a86d475db6f9e,35,39),(0x1c4e37bf4157f9e8c9d6,35,42),(0x849aadc21377b20632aa,36,38),(0xc5c0559ab14885bdbc30,36,39),(0xbb280feae2627c59055c,36,40),(0x9c5516c4be407753930d,38,50),(0x48911be4887c01e9ef28,38,51),(0x812a3571173e1998c73e,39,49),(0xa105aaed73998e78dcc,39,51),(0x180e4bfdcabf7891cafe,40,50),(0x7a8d783c9daff22eaf70,41,47),(0x2c2c53817fa66eab8b39,41,48),(0x5a6156459aefd9f6f3c7,41,54),(0x153079616d715468d483,42,51),(0x668278fdd07c0055efc2,42,55)]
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
theorem conclusion : AffineWireTree.Solves t10453 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10453

namespace W113Vega13.C00.N10456
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10456
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10456.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x12bf67050512709f6efa464,0x1001020111000,[.raw 2 0x1f7f57f 19 0x12f02053714240a23021f021d041b020e0f0f]⟩,⟨2,0x24a067600b362f1c090b1e,0x1001010121000,[.raw 2 0x1f7777f 21 0x12f02053705360a240a230221041d021b020e0a11]⟩,⟨2,0x8b0ca98baedcfd88d41492,0x1001000111002,[.raw 2 0x1f7f57f 19 0x13002053714240a23021f021d041b020e0f0f]⟩,⟨2,0x2d12c8fe3dc8925c8ddc9e,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053714240a23021f021d041b020e0f0f]⟩,⟨2,0x2d8e0950e94eb257e4ca62,0x1000100121100,[.raw 2 0x1fdf75f 19 0x136020537052f0a23021f041d021b020d0a0f]⟩,⟨2,0x83a26fce3a0b025a756f38,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13602012b020b04]⟩,⟨2,0x4323d6dad45532146245e8,0x1000010121100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x48ee40d7aa35a7120add0c,0x1001010120111,[.raw 2 0x1f777d5 8 0x131020004013202]⟩,⟨2,0x117fb7a59455d46274b3b4,0x110101020111,[.raw 2 0x35ddfd5 21 0x53705360a240a230221041d021b020e0a11012f02]⟩,⟨2,0x11c295effc8c64d6234b0a,0x2100100111100,[.raw 2 0x37df55f 8 0x136020b04012b02]⟩,⟨2,0x466fd3936466d349d59c1a,0x1001000121001,[.raw 2 0x1f7f77d 21 0x130020a37053205310a24021e041d021b020e0a11]⟩,⟨2,0x156658529864b6d6253018,0x120101011001,[.raw 2 0x37ddd7d 10 0x1320200040135020204]⟩,⟨2,0x4844a87729557d15ee3082,0x1021010100111,[.raw 2 0x1f777d5 21 0x5370536052c1422021d021b0415020e0f11013202]⟩,⟨2,0x67f8e62de3efb0e23c3210,0x120101011000,[.raw 2 0x37ddd7f 21 0x1320205370536052c1422021d021b0415020e0f11]⟩,⟨2,0x5d101a3dbf3f75df0d8392,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201320222020206]⟩,⟨2,0x1a5c2bc3b4274305eed2,0x110121000111,[.raw 2 0x35ddfd5 19 0x53714240a23021f021d041b020e0f0f012f02]⟩,⟨2,0x1fb6fd6f9833277e9fc004,0x110011020111,[.raw 2 0x35f5fd5 19 0x19370a241423041f0a1d021b040e0f0f012e02]⟩,⟨2,0x46e97c5d1413bceadd3c08,0x110111020110,[.raw 2 0x35d5fd7 21 0xa37053205310a24021e041d021b020e0a11013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10456.length) := [(0x189538fb2c332074ffc3a5c,13,52),(0x15357fa69d5abd3fd4dbe4,14,14),(0x79614f3c6435ec4ae13e8,14,16),(0xc3d5f3972d4d690c07e9e,14,39),(0x12f734616fa86cebb331c4,14,43),(0x193bca1b0911ba59730ee8,16,16),(0xb477ded2d5efa330e00cf0,16,22),(0x8c51a6d6955f12bf00e9e4,16,26),(0xdea72d82566f4b4f5e1d48,16,31),(0x8bc7b1fe67e4200f26c918,16,33),(0xa96cdc04d0992da79d7fc0,17,19),(0x41d49ad40fbe9b5b50466,17,54),(0x79fc18798416ddb9be8d2e,18,54),(0x1e0414d08f7d79f9308c34,19,19),(0x25a6eb63b7096664e7b598,19,32),(0x71cc91ba5d01e75cbf8bdc,19,54),(0x19b7746c5811a64f10d1ee,21,51),(0x6a7b6daf775c7ec14e179c,22,25),(0xe988238eae0bf3a43bf6e8,22,36),(0x40212d81de01fcae5d516,22,42),(0x150d981cbf1da25253d01c8,22,51),(0x199cd6c65817aaae352a6b0,22,52),(0x2f443b6cd50836a9897988,22,55),(0x54bac014bbda77bb7deb34,24,24),(0x1dbd07812bc4dae17922cc,24,27),(0x1c8d2c11d78370b02f4f28,24,29),(0x2b2e05b0eac60526f102c,24,42),(0x87a8a0456c5b770b34e954,25,29),(0x31ed9f5de4a882030bfd04,25,33),(0xa945795cef0a33017c5bda,26,52),(0x116bc40d8798b56fcc4ea24,26,53),(0x24fb900814d529146fce370,26,55),(0x32a4af86ed89322f59bc72,27,42),(0xf5bba8d4a948092e5793d0,27,53),(0x12295d8891469c2cf163192,28,50),(0x81925d8d7788907b4ce414,28,53),(0x3f15794396ac51df9fa544,28,54),(0x11a5b52742ce5b94c4fb00,29,30),(0x2bc917f0f979753e0d1d2a,29,39),(0x12f0c36952d28f67e1dc72,29,41),(0x7508e2fd73ea953a388948,31,43),(0x7ba4c686e82c6abbfc4bbe,31,44),(0x4b1f2a377e466461bc90d4,31,53),(0xe082a48a88981dfe67dca,32,39),(0x462b531515d07c749550,33,39),(0x19c31e59f44665829e10d9a,33,50),(0x26a913936e3a8d693b6f12,33,52),(0x4628d36b4aaf895f8074f2,34,38),(0x3629910cbd6930052054fa,35,38),(0x2de3dfc988d4076452fc46,35,39),(0x9337af8c478a8f82e212c,35,40),(0x103b23861f7188f26549d2,35,41),(0x53ffe775a88296fc44eb4c,36,38),(0x37af98180f7fa420d3fda2,36,39),(0x1c0f1e51a880a0a9ac4569,38,53),(0x34e50240cd58deb3c11a2,39,42),(0xf303d7ec08aa1016e693f,39,51),(0x1633f871939f99471b4fa0,39,52),(0x3355e011319221cb978cba,39,53),(0x5d82bd9cf62a7b422a87d,39,54),(0xb0138e43fe48126014f3fd,39,55),(0x64958c51af2aa48605d1b,40,44),(0x6801686f2a409b584c3b6,40,48),(0x9a3585cf9e462dba32130,40,50),(0x113fd749c1a55fffbe900f,40,52),(0x8ae416a98ba5c77ac2e5,40,53),(0x3477b2dcc6ce32ca55a3a7,40,55),(0x3714eafc0c332d96ba3d04,41,47),(0x498d13ec368cc122c1c7ee,41,48),(0x4ff4b16c49c6bfd9daa4b,41,52),(0x47e9cee4a77ba199a8d0,42,42),(0x185d21bb3d69ee62c600ad,42,44),(0x1b1bf6675dbca66ae1144,42,53)]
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
theorem conclusion : AffineWireTree.Solves t10456 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10456

namespace W113Vega13.C00.N10457
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10457.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4b130baa17472548552,0x1002010111000,[.raw 2 0x1ff757f 8 0x12f020137020204]⟩,⟨2,0x80ac5f2c7f9b8b157de,0x1001010211000,[.raw 2 0x1f77d7f 19 0x12f020f370f361e2432230221061b020e140f]⟩,⟨2,0x8b0a4042c287051a02e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13602012b020b04]⟩,⟨2,0x13a505a59e4d1e76800,0x1000200111100,[.raw 2 0x1fff55f 25 0x136020a3705350532052f052d0a24021f061b02190a0b1415]⟩,⟨2,0x16aa2259291af27b30,0x1000210111000,[.raw 2 0x1ff757f 10 0x12f0224040137020204]⟩,⟨2,0xf9e3da15a2337cbb7e,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x136020537053505330532052f14230a22041f041b02190a0b0f17]⟩,⟨2,0x1860638323cd5622fc8,0x1001010120111,[.raw 2 0x1f777d5 8 0x131020004013202]⟩,⟨2,0x2579567b50f22e93134,0x1001010120110,[.raw 2 0x1f777d7 8 0x131020132020004]⟩,⟨2,0x21f266ed90dfbff008,0x120101011000,[.raw 2 0x37ddd7f 10 0x13202012b0222020206]⟩,⟨2,0x15d7e713d46c9b3c7d4,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201320222020206]⟩,⟨2,0x3b9603bdac73a34e844,0x1021010100111,[.raw 2 0x1f777d5 10 0x12b0222020206013202]⟩,⟨2,0x32b75826803ac21033e,0x120101011001,[.raw 2 0x37ddd7d 10 0x1320200040135020204]⟩,⟨2,0x5296eb843ae2568bc0,0x120100111100,[.raw 2 0x37df55f 10 0x1320222020206012b02]⟩,⟨2,0x5a0977c573f1006576,0x1021010100011,[.raw 2 0x1f777f5 10 0x12b0222040132020204]⟩,⟨2,0x867c4d3ad5a0158b4,0x111011200011,[.raw 2 0x3575ff5 27 0x537053505330532052f14230a22041f041b02190a0b0f17013602]⟩,⟨2,0xaa9061c7002352fa30,0x112101000111,[.raw 2 0x35ddfd5 8 0x137020204012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10457.length) := [(0x95fc9797b7c6fdce84,2,39),(0x4e6583af2b588366d94,7,39),(0xc968f613d3609377a2,11,40),(0x241211a12aac8e77684,13,31),(0xc9f88f579d5b96cf10,13,44),(0x942c6b4956a168e242a,13,48),(0xbb2798bd845866fd530,13,52),(0x3e33bcbe141e10ea504,14,14),(0x1133c3bb48e0f81346c,14,16),(0x14bd3daa8501b7ba0c,14,25),(0x23ca86d4c4c25d87962c,14,35),(0x6b262fbeb5a4f1359a,14,39),(0x15d3351133c9ebc18,14,40),(0x6baa2a75a5a7519bd8,14,43),(0x610dffc1c66ebadf244,14,44),(0x61c37e7f8a576252a4,15,39),(0x11444c2055d2d4554f38,15,48),(0xf15b021e110b7af3f8,16,22),(0x4ffbdf7b226cc9e7a50,16,26),(0x4737dbea1bde4534fb0,16,31),(0x1821690c919bb0b485c,16,33),(0x467a6f71052d875dd8,18,49),(0x7f3bfd85b606dace006,19,49),(0x62391c3c17819850800,19,54),(0x20c95c8556df869050,21,48),(0x2109350a370fb261618,21,52),(0x1c4c9225f716ff09668,22,25),(0x2109350a370fb261618,22,53),(0x3c82e3e764d7cd1a614,22,54),(0x1c0b5254276bf4d212,24,42),(0x44d687911618bc69f9a,24,46),(0x246fb088f260475055c,25,26),(0x29c9cab8f4207c6d260,25,27),(0x114d34f9b13742cc56ac,25,48),(0x75f7616e9f9f1894b8,25,55),(0xc9c4a96ffe06ca00650,26,36),(0x67fbfe7da6c5a952c4c,26,48),(0x33f2ee1c03836daf3a0,26,52),(0x19cc44201d8c0d8696c,27,42),(0xaa5b8d82b9be5bc6c34,27,47),(0x462b95a518fb5594cd0,28,36),(0x3828071dcd2312c08f0,29,29),(0x23f3082e3c96c83f708,29,32),(0x1626a5a4fe200157548,29,50),(0x380f554967614a04a4,31,41),(0x19fdc81d170d5999834,32,50),(0x25b63854b2a9cb361ec,32,52),(0x7831402b32c4e129b6,32,55),(0xacec56e3cc4960f4e6c,33,35),(0x1c8b96919dac276bc1f0,33,36),(0x6f0435503a81bffe672,33,52),(0x2142dae8e6dbc76d360,33,53),(0x51059b3d79e983b4f30,33,54),(0x2941715cfcd14671a0,34,38),(0x3db80df6d3da3f9091a,35,38),(0x1500ff4ef1464a439f0,35,39),(0x2e7420e5d2c144cdf06,35,40),(0x215f43eee09d9093b86,35,42),(0x7bb9a595ad0c820c290,36,38),(0x648d8f0c43999ef128,36,42),(0xbd05c9f38db5572574,38,48),(0x511e48594631b0a15c,38,50),(0x215b54dec5d3408212,38,53),(0x186eb6097ca6804f549,38,55),(0x4f6dd04869cbbaf058,39,45),(0x216246f79a7fa1c1ab1,39,49),(0x93dfacfe9c7ec56ec3,39,51),(0xfdc1beb4359d70c9f6,39,54),(0x1311853e4206a9d5852,41,48),(0x1afb6ba8be6f9e3aec,41,52),(0xdabe182254fa16ed60,41,55),(0x1558d7015784d9803bc,42,49),(0x294ee0d0145e18d3a0,42,51),(0x1b1294a77cc9bcfa2b9,42,54)]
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
theorem conclusion : AffineWireTree.Solves t10457 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10457

namespace W113Vega13.C00.N10458
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10458
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10458.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x25320f88f534281867468,0x1001020111000,[.raw 2 0x1f7f57f 10 0x12f0201360224020206]⟩,⟨2,0xb81050f0cd7ccfce80a4,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020136020204]⟩,⟨2,0x4a917d5d3fb96dbdd058,0x1001000111002,[.raw 2 0x1f7f57f 10 0x1300201360224020206]⟩,⟨2,0xd5fc6101b76293d6a29a,0x1001010120011,[.raw 2 0x1f777f5 14 0x136013101300224080132020204]⟩,⟨2,0x4d600ef61e98616cbdec,0x110101021100,[.raw 2 0x35ddf5f 14 0x132020204013601310130022408]⟩,⟨2,0x124c4dcadc373b7b465c,0x1001010120111,[.raw 2 0x1f777d5 8 0x131020004013202]⟩,⟨2,0x260481cddf681ba83c10,0x112011000111,[.raw 2 0x35f5fd5 8 0x136020204012e02]⟩,⟨2,0xc49e5362a4d65b925ede,0x120101011000,[.raw 2 0x37ddd7f 10 0x13202012b0222020206]⟩,⟨2,0x71f660e20bb58d325268,0x110121000011,[.raw 2 0x35ddff5 10 0x136022404012f020204]⟩,⟨2,0x90d6f2c6226a09833a68,0x1000120111100,[.raw 2 0x1fdf55f 10 0x12f0224020206013602]⟩,⟨2,0x3da6ceb107e872ae3dca,0x1001000121001,[.raw 2 0x1f7f77d 14 0x13002013601320131022402020a]⟩,⟨2,0x4f155a261c126a792526,0x110211000111,[.raw 2 0x35f5fd5 10 0x1360224020206012e02]⟩,⟨2,0x49e2d996eea966a7616e,0x1021010100011,[.raw 2 0x1f777f5 10 0x12b0222040132020204]⟩,⟨2,0x52166b1aba636000393c,0x1021010100111,[.raw 2 0x1f777d5 10 0x12b0222020206013202]⟩,⟨2,0xc1b0356e76dbebf930f6,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201320222020206]⟩,⟨2,0x1ac182f6f3824a1ac8b6,0x120100111100,[.raw 2 0x37df55f 10 0x1320222020206012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10458.length) := [(0x22473867e6d5e126b147c,13,48),(0x166ba43f83a51d2985bfe,13,52),(0xd1cd1a40bb8b964e4d00,14,14),(0x269f340f2fa3f6abce4,14,21),(0xbaed6176fe1939c6e9e8,14,22),(0x8d11f66254cd6f213e50,14,31),(0x2b14c55dd328a88e4cf64,14,35),(0x34ccd52f1045dded58a6,14,39),(0x27b6200298f89f3ebde8,15,16),(0x3da505b1b1f5ea3b2369c,15,48),(0x1515d5acce698d19ddeec,16,26),(0x18bc49e9d131af8562ea0,16,31),(0x2d2346ce67399167bbf8,16,33),(0xcd059c6bc876e84e1a1c,16,48),(0xbd5d63152b01c6659ce,16,52),(0x5b617e1c0a6c5297ed30,17,32),(0xa74e3df522b55b788f96,17,49),(0x11ef2fbf02dd18c4ed452,17,51),(0x997bdd765816c8c8661c,18,36),(0x430de08a0f6d4773910,19,24),(0x4a7c29222461bfdc184,19,46),(0x1036925f50e713386976,19,49),(0x5570bf3f94afd4698aba,19,52),(0x29bfb88ead922476b1480,20,36),(0x1655159fb75d2a365e2,20,51),(0x17aa2ab46a830593667fc,21,48),(0x39ad1f7fa967b8beb64,21,52),(0x51d5ed479a1958dd9f56,22,52),(0x5926a5b23e2e307a88ac,24,29),(0x110bbe699f785965dc51c,24,46),(0x16fb9bdb6373b58644ed4,24,49),(0xba7f139468eab556303e,24,51),(0x9649d703879201355b70,25,27),(0x67da98773302ac86048,25,29),(0xc68ea00cfcdb1c39b588,25,34),(0x4cf3c16dd75e0181d48,25,44),(0x41b37f28926f42d652816,25,48),(0x110836a45fccc38b8e2be,25,53),(0x4bba35137d49296404734,26,36),(0x2e1a0dff3c3524f6a7422,26,47),(0x674c5f51897d19d46a28,26,48),(0x1ca7a0b922adde0ede9ce,26,52),(0x17a53a0cb45d23bb3bc6a,26,53),(0x38e9d847dae1d39d13da,27,42),(0x451234d88428da0ee7c8,27,51),(0x75ec274a025def253b5e,27,53),(0xc68ea00cfcdb1c39b588,28,36),(0x43d92e35ef8c210aeb6,29,39),(0x134dd74e75e62379b0232,29,51),(0xc154700d333f60a8a758,30,34),(0x15713cb19ba6daadf95f8,30,53),(0x577179d52bbd71b680f6,30,54),(0xbaca361d34ebf00f2328,32,32),(0xcf4beee1418071f44948,32,50),(0x4dc9055f137e1ecbbea7c,33,36),(0x184e5dfd9e88a015856f8,33,47),(0x1b2cee078e6794cd930e0,33,48),(0x18cac46e35e94e74ffba2,33,50),(0x218cfe9ed81b6b94b3094,33,52),(0xaa5414a51e84bc2dd258,34,38),(0xc547f8df1792b385f8a0,34,39),(0x15bbaf6b41302cef796c,35,38),(0x1751dc200d6debc20f2b6,36,39),(0xae1cb347692495129ffa,36,40),(0x1f63b02503abfce7ed20,38,50),(0x33564699c58024be0066,38,53),(0x490b3016fca7223c5b5c,39,49),(0x3d7acdbd8f66adefc44c,39,50),(0x72b22181bfb25e5499a1,39,51),(0x21734545ea3930ecf6a1,39,52),(0x1f00d9b141b0165e6a9e,39,53),(0x30464cee418257794f2,40,53),(0x47876fd820f0e3607fb9,41,47),(0x404a14b2465ed34a9a76,41,52),(0x297025c29c14961d69ec,42,54),(0x13eba9c9d4cab416e650f,53,54)]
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
theorem conclusion : AffineWireTree.Solves t10458 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10458

namespace W113Vega13.C00.N10464
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10464
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10464.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x61eb7170c9d74c247b32002,0x1001010120001,[.raw 2 0x1f777fd 10 0x1380201320202020106]⟩,⟨2,0x203eda195c53745e305a730,0x110201011000,[.raw 2 0x35fdd7f 23 0x132020a3905370a351424041b02190216020e0a010f13]⟩,⟨2,0x19b7e4fd41514015ffaf532,0x110101012000,[.raw 2 0x35dddff 10 0x1320201350202020106]⟩,⟨2,0x36bf37b293a220046b9446c,0x120100111100,[.raw 2 0x37df55f 25 0x539053705360a340a320530142204210220040e1415012b02]⟩,⟨2,0x1da80d7091975bebf2115b6,0x1001010120110,[.raw 2 0x1f777d7 8 0x131020132020004]⟩,⟨2,0x1a019705a01f0c0e9945684,0x1001200110100,[.raw 2 0x1f7f5df 17 0x1390205350532041f021d021902100a0d]⟩,⟨2,0x106f53a0b7099c6e3f3bf50,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x13302053705360534021f021e021d021602100f11]⟩,⟨2,0xeb22d98c545e65b7668a34,0x10110201100,[.raw 2 0x3dd7f5f 19 0x134020537053205300a2302190413040e0f0f]⟩,⟨2,0x9ec6aec73fdfea72fd72c8,0x10110201110,[.raw 2 0x3dd7f57 10 0x1340201040133020b04]⟩,⟨2,0x2238a9dda3ed9cb54e68f6,0x110121001001,[.raw 2 0x35ddf7d 23 0x5360a35053405330a320a24061f021d020e0f13013102]⟩,⟨2,0xdf7c3599d4e0aa0784f8ea,0x1001100210100,[.raw 2 0x1f5fddf 19 0x13902053505321423041f021d021902100a0f]⟩,⟨2,0x4ed967c19708fd190ad5c2,0x1101001210011,[.raw 2 0x177ddf5 19 0x537053205300a2302190413040e0f0f013402]⟩,⟨2,0x100a6ef586e155f99db2d4e,0x110011201011,[.raw 2 0x35f5f75 19 0x53505321423041f021d021902100a0f013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10464.length) := [(0xc4d51674e5060ced4f51cc,14,14),(0x201784f5926bd3f0deccbe8,14,16),(0x49fa7731b7283a975370e58,14,18),(0x46fc6893fc49d4055cec34,14,31),(0x3b9ba59ddb0e90f3a997fb8,14,33),(0x161aed64079a5509b06bfa,14,39),(0x3180b519126784c88f7aae,14,42),(0x57a1918bc2b1a39467cd774,14,44),(0xab63d933ce33ced0a9a340,15,53),(0x64de96c75ef41ae2d3bfc0,16,24),(0x31382d3b545a4d0662dcf7e,16,55),(0x1827da3d049c877891b908,17,33),(0x95882fe4c5d07904b9ef6,17,48),(0x1ca56db520bef0571780a84,17,50),(0x1946d304d15a5cad7800ae2,17,51),(0x64de96c75ef41ae2d3bfc0,19,29),(0x12e727c4eb333452790f758,19,33),(0x6899c9cc4ecc5ffff44838e,19,50),(0x3c57b509449a59899c3f7e0,19,57),(0xe8aa14c2e439e05168b0c2,20,55),(0x25913803142995901a91018,21,57),(0xd316cd5c44617c9777c4fa,22,50),(0x2498c39b4d3f0b2bc03da5a,23,57),(0xb9ab92e827601800d8b9614,24,34),(0x9971cfe347c79d6acd746,24,44),(0x995c2bc028f6e61a12216ce,24,48),(0xf5887a045d0a5718d3a332,24,53),(0x24cbd74fefcfc32a0426e6c,24,54),(0x1e9f760ccf16c426fa2d0e4,25,25),(0x22ef0c08de8d48905759e6c,25,27),(0x838f65620576713beefec8,25,29),(0x4dcdab85390a002d5bf2676,25,54),(0x166bec078d2c4449e83f7c8,25,57),(0xa12afa7e0a3a08af71c99ac,26,36),(0x88180211921ff238919b6d2,26,53),(0x62ad21c2653549a5e04dd38,26,54),(0x8afcafdfb67c8061d6df130,26,55),(0xa467eba6552ca32cd5dbc,27,42),(0x62ff216b5ac579f11c97f72,27,43),(0x10d63aec91aefe0e993ff08,27,44),(0x6a466d781578c358fc377ca,27,53),(0x407804d6c7376da6bbe9e64,27,54),(0xab93f5daf11582a1bb44fba,28,50),(0x1787ada86a66b1aaa68abba,28,55),(0x64de96c75ef41ae2d3bfc0,29,31),(0x265fc286f2095c56059cf4,29,39),(0x3d4b0f84e85a8181452a47a,29,55),(0xc98a5d4cfe4af0cc563fbe,31,42),(0xfa52fed692ac04290a4404,31,44),(0x893a8d5c0ae16a760a1ef12,33,46),(0x435f3d9bb39abdc5db5c9c6,33,48),(0x7bd7728646b279585970452,33,55),(0x2cf3325e44aa0cb625bea46,35,39),(0x1294d12243f1f44e0d4d718,36,38),(0xc713a6376cce23afd7e189,38,53),(0x604028a999c2cd7803765d,38,55),(0xb25bfbc36af15ade309d88,39,44),(0xb3756b4ff72bc23ba34288,39,49),(0xced7520ae6275f54f15e18,39,50),(0x863ac822eaedc5febbbb8f,39,52),(0x87d87fc96b989e0ec1e84b,39,55),(0x18f5c42ae6aedf70cc08f4d,39,57),(0x3e75e56dcf375304cfb6e6,40,53),(0xad67c335fc36b634c1c83,40,54),(0xb801f5cd9fef9d55e477fd,41,50),(0x19d36406295396d94e95f46,41,53),(0xbd379cff6f0d3e2ba61b62,41,55),(0x54645f1e670794f7b01559,41,57),(0x5c6d2eac7b1d6b5d5ec904,42,43),(0x1423e00ea17fd68fcf06ab3,42,49),(0x1169be22627e0b0327ba24f,42,50),(0x268a4f5ff1e9e7c914b71a,42,52),(0x9aba628fc2660c2683c5eb,42,57),(0xd2a078620165e01b3ff47c3,44,44),(0x25d0381176c4eb81e43c49d,47,54),(0x6d91b72b5eb1c5fe3d72526,52,52),(0x4c27015ee241615c7d0b414,54,54),(0x959ade2bb1fb7f36c7e32f,55,55)]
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
theorem conclusion : AffineWireTree.Solves t10464 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10464

namespace W113Vega13.C00.N10465
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10465
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10465.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x7dabdacdc5e8a5b25ac098,0x1001010120001,[.raw 2 0x1f777fd 10 0x1380201320202020106]⟩,⟨2,0x479e77572396cf63e3b894,0x110101012000,[.raw 2 0x35dddff 10 0x1320201350202020106]⟩,⟨2,0xf7dce9232bdeeb25d744,0x120101011000,[.raw 2 0x37ddd7f 21 0x132020534053305310a240a22021d0416040e0f11]⟩,⟨2,0x6864cced3f40bfd72ce9f0,0x1001100112000,[.raw 2 0x1f5f5ff 8 0x12e020139020204]⟩,⟨2,0x505c2bc819ce44ea4074de,0x120100111100,[.raw 2 0x37df55f 10 0x1320222020206012b02]⟩,⟨2,0x17c0b458a74ecc8ac1d04a,0x1001010120110,[.raw 2 0x1f777d7 8 0x131020132020004]⟩,⟨2,0xb1ccc5cc5c0b7bb55d238,0x1001020110110,[.raw 2 0x1f7f5d7 23 0x13102053905380f350f3214240220021f041b020e1413]⟩,⟨2,0x3b3a26d02844e60f02354,0x1001001210001,[.raw 2 0x1f7ddfd 30 0x1330219393237193632340e1e0c1d021c0c1b041a0a161810020f018c19]⟩,⟨2,0x1c7495dfaa229c761b06d0,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201320222020206]⟩,⟨2,0x2b8142e206a65e02977208,0x1021010100011,[.raw 2 0x1f777f5 10 0x12b0222040132020204]⟩,⟨2,0x4389926d5497eb4154b0a6,0x10110201100,[.raw 2 0x3dd7f5f 30 0x134021e395f3705366433053214300a2c01273c2324131a0e140d01b419]⟩,⟨2,0xd47dda8b8c74c093363c2,0x110121001001,[.raw 2 0x35ddf7d 23 0x53905380f350f3214240220021f041b020e1413013102]⟩,⟨2,0x21f146040f6930705f735c,0x110011002011,[.raw 2 0x35f5ff5 8 0x13902012e020204]⟩,⟨2,0x72bceb60eeed4b170afe0,0x110011002111,[.raw 2 0x35f5fd5 8 0x139020204012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10465.length) := [(0x46c953aed472ff907bc250,2,16),(0x119bb1deff34a3dcb3422c,2,39),(0x7e9057a4ddb34ca816ca24,12,33),(0xc8b86125062516944d3e1e,13,53),(0x31dffd32cb9dd63a741024,14,14),(0x5ce8fba0ef1cab53839b08,14,16),(0x19252f9f2f104cf829fe00,14,18),(0x179049f8cc271468373f84,14,22),(0xd0437b5f4c205f3380b18,14,23),(0x1f89870755cbe72d5bc1c0,14,24),(0x5613b5c58a181a022ac2b0,14,31),(0x1e47a356fe0b2afb7a492,14,42),(0x48a1878be1b367088a79f4,14,44),(0x54cd05f065f81ede1a9f8c,15,53),(0x78c5066026505b429ae148,15,55),(0x2e31054e64f9e8cdfdf88c,15,57),(0x3a990ba1b9313698c0a3c,16,55),(0x25662e8420ec1e66c86020,17,29),(0x3d7a8159b82f0f40f0ede8,17,35),(0x22e714786e4a0f504d9cee,17,51),(0x73d496bc5c7615e84de88,19,49),(0x412ce1bed6deaf45d58c1c,19,50),(0x12d7658e3bb0ee7eb886c0,19,55),(0x2727d36d9fc67131b9a76,20,55),(0x22e81a7f8005b16a03e83c,22,24),(0x4c1a4d8e6c52a574a8bb8,24,29),(0x1b22870147a4c1694e04b0c,24,34),(0x4b555fec2104a3b76e59fc,24,35),(0xe7d3b889aa4f7d4323e61a,24,48),(0x7e0b3682222446c2c995b4,24,54),(0x910447478adfc24feb16f8,24,56),(0x1aea42153861b7474df428,25,27),(0x69ec6af9354de6c7763ae0,25,54),(0x121bb40ccfdb973210334c8,26,36),(0x43fc471865bd9100aa80bc,26,48),(0x5ff7885362df4dd48d7a1a,26,54),(0xd100bdcff2800533c05142,26,55),(0x1a8f5358a8812d7d457f20,27,29),(0x6e430c00d032744e6d1748,27,36),(0x28fe94e3f22a476be4ec4,27,42),(0x3a418947cfa9cac7d9ba72,27,43),(0x168994ba7a536f23ee6458,28,36),(0x53336d47e69b99a3fa85c,28,50),(0x31d5fec0804bd75883bb30,28,54),(0xde8588288d98fd2866a9c,29,31),(0x5c88aebf0b5a0c4a004c,29,39),(0x9d07b7aa92ed896e2a4d4a,29,46),(0x14073f9b484d4911ace816,29,53),(0x275aad573ef3161a87fa76,29,55),(0x1aa8a2c4df94e0755ff5fc4,31,36),(0xe67ea1ad3ac0cc5223fae,31,44),(0xf353bfa666f97d9a289fbc,31,48),(0xb944bcba07f923df9017c,31,56),(0x9b586f548c07a2cab24bd0,32,36),(0xdb274f212d527bfbdad184,32,50),(0x197753f0afb3576c124124,32,55),(0xc73231460ec0f3d8afde0,33,33),(0x5adf4162daf8062d545274,33,50),(0x75dd7885a71063d28a7264,33,55),(0x1473f7c7019bbd97d02ed6,35,39),(0xfc86b8d166a981d5c31de,36,38),(0x12215e449ab730e1c3689c2,36,57),(0x5261005f5e8eda6d28a62,38,48),(0x1dc083e38d35d91cbd47bb,39,46),(0x80c2efdea37a0efaa93ba,39,49),(0x90f9124692a030dfe7033,39,51),(0xe5016cf77cc386b1c4266,39,52),(0xd2c09eec9f66c56b68e2e,39,55),(0x10a65c3c9620b4409dc15,41,50),(0x9e0e43ed05d42dda550d6,41,53),(0x765a52473a8f3ef9b5fb5,41,55),(0xfda13b15216c1aceafd6e,42,49),(0x121c236bf6305cb022319d,42,50),(0x5be592cb0f50bf733d29d,42,52),(0x47966bd72419ebb9d57a1,42,57),(0x11a2bb5893f71166af6ca5f,44,44),(0x2090fabf2edb693b8a38703,52,52),(0x17efb73d11831ec8e9eecd,56,56)]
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
theorem conclusion : AffineWireTree.Solves t10465 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10465

namespace W113Vega13.C00.N10466
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10466
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10466.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x84d33d6d92e397eddc59b7e,0x1001010112000,[.raw 2 0x1f775ff 21 0x12f020f380a3505330a240a220621021b020e1411]⟩,⟨2,0xa74d0bf83f27b8bd240efca,0x120101011000,[.raw 2 0x37ddd7f 21 0x132020534053305310a240a22021d0416040e0f11]⟩,⟨2,0x8ae085fbd55ef6fa00ed6b2,0x1001010211000,[.raw 2 0x1f77d7f 21 0x12f020f380f331e2414231e220221061b020e1411]⟩,⟨2,0x13ba6bff1cdfb06f55b12f6,0x110101021000,[.raw 2 0x35ddf7f 8 0x132020131020004]⟩,⟨2,0x19d5df7f9c1c1225293ab94,0x110101012001,[.raw 2 0x35dddfd 12 0x13202000401380135013106]⟩,⟨2,0x3a592af578838cd88bd76e,0x1001010102110,[.raw 2 0x1f777d7 12 0x13801350131060132020004]⟩,⟨2,0x32e07a13c57e0119e963478,0x120100111100,[.raw 2 0x37df55f 10 0x1320222020206012b02]⟩,⟨2,0x7577a52a6bcd4152593cf4,0x1001000112001,[.raw 2 0x1f7f5fd 25 0x1300214380a3605341e321e31052b01271c1f021902184b15]⟩,⟨2,0x36c2f7fe359a659d653e382,0x20110101100,[.raw 2 0x3fd775f 27 0x134020a3805330a320a31143014240a23061d0210080e040d1917]⟩,⟨2,0x2b60abda97d8a674f45659e,0x10110201100,[.raw 2 0x3dd7f5f 21 0x134020538053605300a23022102190413020e0f11]⟩,⟨2,0x4433b8cae92c0c2fefc6570,0x2000100111001,[.raw 2 0x3fdf57d 27 0x13002240419380f36053405331e3223310a2b012702181e0e5015]⟩,⟨2,0x1bd6f268f16b48c3ff29fca,0x110201001110,[.raw 2 0x35fdf57 27 0x138020a360534053305310f30052d052b2824021d061b02181417]⟩,⟨2,0x81ddbb9406c34111189a068,0x1001012110001,[.raw 2 0x1f775fd 19 0x53605340f33041f02190218020d0f0f013802]⟩,⟨2,0x606ab75de04846682f143ac,0x110101002111,[.raw 2 0x35ddfd5 21 0xf380a3505330a240a220621021b020e1411012f02]⟩,⟨2,0x20253b76bfe82689b9743ac,0x112101010001,[.raw 2 0x35dddfd 29 0x536053405330a320a300a24041d041b020e0a020f1501380135013106]⟩,⟨2,0x1064b80865890a84a480924,0x112101010010,[.raw 2 0x35dddf7 31 0x233814360a34053323322831052e0a2b0127261d021902185f190135020204]⟩,⟨2,0x8327e0b9e2ea65888ab078,0x1000210101110,[.raw 2 0x1ff7757 31 0x138013501310224080536053405330a320a300a24041d041b020e0a020f15]⟩,⟨2,0x25671dd3b2b9824018608be,0x110112001110,[.raw 2 0x35d7f57 25 0x14380a3605341e321e31052b01271c1f021902184b15013302]⟩,⟨2,0x6e80b8d1dd22bf0e10aa4fe,0x1021010100011,[.raw 2 0x1f777f5 10 0x12b0222040132020204]⟩,⟨2,0x5cc1a5e924fea29a4e60160,0x1100100211000,[.raw 2 0x17dfd7f 33 0x138013601300224080a3814340f3305310a2b28230221021d0a1b041a02191e17]⟩,⟨2,0x66ee5a30c999400e9a4e6c,0x1101001210011,[.raw 2 0x177ddf5 21 0x538053605300a23022102190413020e0f11013402]⟩,⟨2,0x17188a8217d11663e348422,0x11011200011,[.raw 2 0x3d75ff5 29 0x53805350a34052b1423041d021b04190f11013801360130022402020a]⟩,⟨2,0xc0adb6eb010096ee10bed0,0x111011200010,[.raw 2 0x3575ff7 27 0x14380f3605350a34052b1423041d021b04190f1301300224020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10466.length) := [(0x787dcb7f50f628845c91050,14,14),(0xabafe344e8c5a56b67408a8,14,16),(0x927d989a1dbe7a9f473b710,14,18),(0x216a5ee3c97992f4144b904,14,31),(0x3a04ba9eb8e3c62827d09f4,14,33),(0xf094b754b25c981a8b1d1a,14,40),(0x5d6457fe7c333c3665fe5f2,14,44),(0xe28efc16e0590fe54e1250a,15,53),(0x10de3b0c96d5682197f464b0,15,55),(0x5b5dca11e37369bf4bbd0,16,26),(0x3f84f3264a1d0cea07ea90,16,31),(0x6f235210ced8408e4f35ad8,16,33),(0x101526c04a6f476283563f4,17,19),(0x4a71db9a72ae1589abcd620,17,29),(0x7257cd8d1a7d28fdb9b31f4,17,49),(0x665788eed6f6c45c0d77a7a,17,55),(0xd51cc12a73d9927f699096,18,54),(0x54b52a84110c9e2c8b8378,19,19),(0x261ee08358d0613ede611e8,19,49),(0x2814bf15849f11cebaf6534,19,55),(0x9f540762d8979b7302db0f4,21,43),(0x2a0b8bee2e41c83a09cfb18,22,24),(0xee3a2155dbba44e0784a564,22,43),(0x148f6a69930f39170b19af08,22,53),(0x4fd961ee37005c7bdc350c4,24,32),(0x680de25920bec34e2b1cf34,24,34),(0x9a5715b4c14a58a9889176,24,42),(0x1fa49917bb74b5f9153af764,24,48),(0x596a78a65f9f5b9d18f81fe,24,54),(0x8b2bb8d3647521db024c9c,25,29),(0x20122635ffe0438548c3aea,25,42),(0x3e0a4251b89b990cdc0587c,25,51),(0x8687bb65bcfbda1032ce77a,26,46),(0x174c394eff6d6581b1f29298,26,54),(0x3fbb362789d63e2e01246c8,27,29),(0x9f7702c4039134936e1484,27,42),(0x53c70bc74ea34c4151c4d60,27,54),(0xecaf2251835cb770af07d38,28,36),(0xa3dfd6cff2fefbe8d0bcb34,28,50),(0x1307116f8f70f6e2e217358,29,38),(0xab898ca917ef8c21898c8,29,40),(0xb6beefeceede2565017b78,29,41),(0x8599bb86acd13114b42fc36,31,44),(0x78dd4b3b8524cfa1191370c,33,33),(0x27917228644638f8b9c0394,33,50),(0xc53bbd0c69654afa6c06248,33,56),(0x45a01bbb1d125ba59ba62a6,36,38),(0x6e2ad0896e2f47f651e61ac,36,40),(0x17344c2ea64b862fa80c6d2,38,48),(0x1329d944d137a2383861550,38,51),(0x199d6fe1d8b98996815302a,38,52),(0x2ef46393cb6780eb8e97a02,39,49),(0x480c7615e61f521ee6127e,39,51),(0x4bc640fc4a7d90794cc22d7,39,52),(0x39d3eb3050e39c8a7ffb74e,39,54),(0x4de3a90bfde44eb0dc1f32,40,50),(0xe61bb015236ef9ea08d1fb,40,52),(0x397cfa11ae45eaf4a3539d8,40,54),(0x38097cb2cd15f7514cd8011,41,48),(0x2e0f97b2856cad0162d9d6b,41,51),(0x175110bc8a7e8d2c336f8c1,41,53),(0x2d6dfa3adcd62e9f87bd4b,41,55),(0x5201a657f441f45bcd68d7b,41,56),(0xd9b342eb163290fb2767c7,42,43),(0xfbb6c867ad2f36e0708e2a,42,49),(0x879691544dd55d71510522,42,50),(0x2e572ec296bc8c0db883169,42,52),(0x14dedfe08d22e7030155c6e4,52,52),(0xdc026b017bcc3fea0157189,54,54)]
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
theorem conclusion : AffineWireTree.Solves t10466 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10466

namespace W113Vega13.C00.N10470
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10470
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10470.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x67a0facbe61ef3c81f6522,0x1001010121000,[.raw 2 0x1f7777f 19 0x12f02053a14240a230421041d020e14020f0f]⟩,⟨2,0x4c21113c55d203e6ce54b1e,0x1001020111000,[.raw 2 0x1f7f57f 19 0x12f02053a14240a230221021f041b020e0f0f]⟩,⟨2,0x218a73e2ea0af1b1a194124,0x1001010120000,[.raw 2 0x1f777ff 20 0x13a02012a01290128012701265a21141a01af0f]⟩,⟨2,0xfb1163b5a2902d57931d44,0x1001010120100,[.raw 2 0x1f777df 19 0x13a020204053505320421021d021902100a0d]⟩,⟨2,0x3b5ef3000245ecdfd675ff8,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053a14240a230221021f041b020e0f0f]⟩,⟨2,0x669771127936dc8d0208776,0x1001010120001,[.raw 2 0x1f777fd 10 0x1380201320202020106]⟩,⟨2,0x120cd237eeca2dbda13b48e,0x1001010102001,[.raw 2 0x1f777fd 10 0x1350201320202020106]⟩,⟨2,0x1073e433285ab3b9bd7af4f6,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13a02012a01290128012701261421461f141a01af11]⟩,⟨2,0x82e963e5a253b4db08e026,0x110101021000,[.raw 2 0x35ddf7f 23 0x13202053805330a310a240a220221021b041a020e1413]⟩,⟨2,0xa595051252ff27e83178b5a,0x120101011000,[.raw 2 0x37ddd7f 21 0x132020534053305310a240a22021d0416040e0f11]⟩,⟨2,0x142659a0eecf467a3b681a2,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x133020134020b020106]⟩,⟨2,0xa40f54d5db0fcecb291ea,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1330201040134020b04]⟩,⟨2,0x7bc78455f5ed1f9be6305e6,0x1021010100001,[.raw 2 0x1f777fd 12 0x13702220401320202020106]⟩,⟨2,0x26fbc188b26a72895757df0,0x1021010100011,[.raw 2 0x1f777f5 10 0x12b0222040132020204]⟩,⟨2,0x820558993bfb4130ff860c,0x1101001210001,[.raw 2 0x177ddfd 10 0x133020b040134020104]⟩,⟨2,0x548c05331deda8c1f4d7f0e,0x1001000111002,[.raw 2 0x1f7f57f 19 0x13002053a14240a230221021f041b020e0f0f]⟩,⟨2,0x58afe84459d561f96abad40,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x12e02053a142428230221021f041b020e0f0f]⟩,⟨2,0xd81892064bb5128e230886,0x110101012000,[.raw 2 0x35dddff 10 0x1320201350202020106]⟩,⟨2,0xde8368c356cf340960a954,0x10110201100,[.raw 2 0x3dd7f5f 10 0x134020133020b020106]⟩,⟨2,0x315b387b46f687508a53ed2,0x10110201110,[.raw 2 0x3dd7f57 10 0x1340201040133020b04]⟩,⟨2,0xcbc4308e8b9abcfd31dc80,0x20110101100,[.raw 2 0x3fd775f 23 0x13402053a0533053205300221021d0210040e0a010a13]⟩,⟨2,0xa6bd77d907555232523884,0x120100111100,[.raw 2 0x37df55f 10 0x1320222020206012b02]⟩,⟨2,0x16d24c30b08d817d8d1a07e,0x1021011000001,[.raw 2 0x1f75ffd 12 0x13702013202220202020108]⟩,⟨2,0x30a3271f9936ddfcaeded64,0x110011200111,[.raw 2 0x35f5fd5 19 0x53a142428230221021f041b020e0f0f012e02]⟩,⟨2,0x1989624ef99593df0eff33e,0x110110201100,[.raw 2 0x35d7f5f 10 0x134020b040133020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10470.length) := [(0xb5d688dc539927fef4d65c,13,29),(0x5bf4cd6e537904e10ab6b04,14,14),(0x7a365091eb3cfccfcdf3b4c,14,18),(0x181e5bd51d93a92c8354558,14,19),(0x278ca366d7fea8a4d4c3ecc,14,26),(0x1c69022b39dd2996c13d824,14,29),(0x27c66ab8ff16bc16b08ae80,16,16),(0x1e70cff9cdf31f0ab698fe0,16,17),(0x38dcb6a4e61dac96b3cf0ec,16,26),(0x37afa7bafb40a3e6a582ce8,16,31),(0x31a88a0f67996b42af48c0c,16,33),(0x23abc5d26c32bdd0aa8a78,16,39),(0x76bde600048bd9bfacebff0,17,19),(0x716c652f259722a759e502c,17,32),(0xf91f62cdb85ec918100ae7c,18,57),(0x29dbad4593a95bad3468a34,19,25),(0x15aead4d933f2db3b423010,19,26),(0x2dbee51e04e7fdefdd79c8,19,38),(0x107bd795cea34017ae7e1fc,21,39),(0x62aaa1b352ffab9a1f917c,22,44),(0x145396abe3b3e96b2d88962c,22,57),(0x45b379ecf0a9daa4e413bc4,23,48),(0x91f921734806896d514304,24,42),(0x1907172a1c02fcbae6b35cea,24,48),(0x1709ba5ceec47e2a47f66b4,24,51),(0x2097aa6ef033dbcab9250bc,25,25),(0x17ed3fee13c19f85e63172c,25,29),(0xf07f94dfb8b9c8a46f80ec,25,39),(0xab95d66bdb0289c8b67c76,25,42),(0x496908b5c3972eaf8d75a62,25,53),(0x335aa462f1d37073bd11ca,25,54),(0x45698f96077f452d3cf7c8,26,42),(0x1c720f1e1fa7f996db6a21ee,26,48),(0x275355a7ebae642974d2bacc,26,58),(0x24bb328ca0e61150d011b78,27,42),(0xc6e0159cfb71ac7172b6880,28,36),(0x93e17588b2924f702b57d48,28,58),(0x4f8cd571fe2d782d6115d00,29,32),(0x3a364d6f6bd1760a39ea0c,29,41),(0x213d2e26c626a4ffd0fb968,31,44),(0x3c3d2e276f0db86225972d0,31,55),(0xba02476ac71cfcf23ac25e8,31,57),(0x2f79079bf04f0fe12d51f0,33,39),(0x898542d5303a8e6ab8830b6,34,39),(0x1630dae8bd480db427e68f4,35,38),(0xeb6c0c812c35e9799945da,35,39),(0x84b1aaa5ddd9247a37b798,35,41),(0x468cc86b4172180b197ad4,36,38),(0x17c06a909084685b15d7d46,36,39),(0x118b9a8804d68ece5c0ae20,36,40),(0xc2ceec298b55e49d676f,38,50),(0x4a069118401545cb3a1b25c,38,58),(0xb12406cb50196f4b0da5d,39,41),(0x1f7e5b0b3d17aaadc15d7d8,39,52),(0x16845e368803154220dbf24,39,57),(0xfc221da3449cc45f135ea9,40,48),(0x73344d497e5da2258b8d96,40,57),(0x37af0493ba36540f3e2bc8f,41,48),(0x455188eae4743c1f4e11eb,41,53),(0x1169da957668c9639b7a624,41,58),(0xd3d78f7e0cf00c2b0a71c8,42,44),(0x165b1ee049b37af6a4181a4,42,47),(0x1ea9c46a235012f2d7ee92,42,52),(0x1546f2df921b2452ed373a8,42,53),(0x11f3a88b976f22f8ee177e2,42,55),(0x86d192512855c3464e8c61f,54,54)]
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
theorem conclusion : AffineWireTree.Solves t10470 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10470

namespace W113Vega13.C00.N10471
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10471
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10471.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x551bd,0x1001010120001,[.raw 2 0x1f777fd 10 0x13802013a0132013106]⟩,⟨2,82176,0x1001010120011,[.raw 2 0x1f777f5 10 0x1380201040132020204]⟩,⟨2,53715,0x1001010102001,[.raw 2 0x1f777fd 10 0x13502013a0132013106]⟩,⟨2,0x4c7f8,0x1001010112000,[.raw 2 0x1f775ff 6 0x12f02013a02]⟩,⟨2,63015,0x120101011000,[.raw 2 0x37ddd7f 21 0x132020534053305310a240a22021d0416040e0f11]⟩,⟨2,69744,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x133020134020b020106]⟩,⟨2,49734,0x10110201100,[.raw 2 0x3dd7f5f 10 0x134020133020b020106]⟩,⟨2,3388,0x1101001210011,[.raw 2 0x177ddf5 10 0x133020b020106013402]⟩,⟨2,15182,0x1101001210001,[.raw 2 0x177ddfd 10 0x133020b040134020104]⟩,⟨2,1104,0x120100111100,[.raw 2 0x37df55f 10 0x1320222020206012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10471.length) := [(6338,0,0),(9939,0,1),(10565,0,2),(11489,0,3),(9643,0,4),(8830,0,5),(10259,0,6),(8067,0,7),(11073,0,8),(9449,0,9),(11137,0,10),(9238,0,11),(10506,0,12),(5686,1,1),(0x24772e,1,2),(10688,1,3),(10878,1,4),(10409,1,5),(11472,1,6),(8160,1,7),(10336,1,8),(9752,1,9),(9454,1,10),(11109,1,11),(10939,1,12),(5257,2,2),(9821,2,3),(9925,2,4),(10272,2,5),(11148,2,6),(9548,2,7),(11036,2,8),(10245,2,9),(9384,2,10),(9457,2,11),(10247,2,12),(0x7d8dc,2,50),(0x161a6a,2,57),(5957,3,3),(7790,3,4),(9202,3,5),(11122,3,6),(8712,3,7),(11964,3,8),(9634,3,9),(10801,3,10),(10339,3,11),(11407,3,12),(5546,4,4),(11550,4,5),(10122,4,6),(11272,4,7),(9375,4,8),(10287,4,9),(8785,4,10),(11361,4,11),(10029,4,12),(5522,5,5),(10291,5,6),(10511,5,7),(9154,5,8),(10245,5,9),(9314,5,10),(11268,5,11),(10066,5,12),(4399,6,6),(10276,6,7),(9788,6,8),(10338,6,9),(10110,6,10),(8813,6,11),(9945,6,12),(5813,7,7),(8937,7,8),(10645,7,9),(10374,7,10),(10949,7,11),(9257,7,12),(0xb8c4b,7,46),(5292,8,8),(10155,8,9),(11389,8,10),(8633,8,11),(10266,8,12),(5279,9,9),(10184,9,10),(9415,9,11),(9566,9,12),(5323,10,10),(8709,10,11),(9919,10,12),(6573,11,11),(10962,11,12),(5467,12,12),(32674,13,46),(0x3ac3c,14,19),(0x2ca99,14,22),(35718,14,25),(37519,14,26),(91889,14,29),(0x5b4ae,14,31),(0x33343,14,33),(327,14,41),(0x7dad3,14,48),(0x1f2fa,14,52),(0xe62f1,14,56),(0x1c230,14,58),(0x3e697,15,46),(9707,16,39),(0x1e664,17,35),(75689,17,48),(0x69087,17,51),(83903,17,57),(38451,24,42),(0xcb533,26,46),(22628,27,46),(62066,27,49),(0x71b08,27,51),(0x3dbf1,27,53),(0x714d2,27,54),(81922,27,57),(0x32430,28,46),(0x5a3b1,29,36),(7280,29,39),(0x524d6,29,46),(93829,29,49),(0x1ca51,29,51),(0x4219b,29,53),(15255,30,46),(0x19970,31,46),(3026,32,39),(0xc8d4b,33,46),(2277,34,39),(46583,35,39),(41707,36,42),(0x288cf7,36,48),(0xeac36,36,53),(0x55f0e,36,57),(0x2147e6,36,58),(7,39,39),(3131,39,42),(96576,39,49),(91884,39,50),(20632,39,52),(16914,39,54),(40776,42,44),(12562,42,47),(77220,42,49),(0x1a851,42,50),(6183,42,54),(12176,42,55),(0x98ea9,46,47),(0x3bb49,46,52),(0x7dd77,46,54),(0x39fb52,48,49),(0x4c3e5e,48,50),(0x199f5f,49,53),(0x42d64,49,54),(0x21a9f,50,57),(0x339ae,52,54),(0x2db25c,53,53),(0x3feaf,53,54),(0x9a595,53,55),(0x2155a,54,55),(51365,57,57),(0x564cb,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(628,![9,39,8,18,11,11,2,-29,-3,-18,-23,40,27]),(527,![27,26,-36,-23,-28,14,-3,33,35,-3,-40,-10,3]),(733,![3,21,12,16,-2,4,-40,16,-17,3,3,-15,-3]),(412,![9,-32,-39,23,-16,-14,-25,17,-6,-16,15,40,13]),(413,![40,4,8,40,-34,-28,7,-35,33,-6,23,-34,9])]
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
theorem conclusion : AffineWireTree.Solves t10471 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10471

namespace W113Vega13.C00.N10473
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10473
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10473.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x21294e8ad41dd6fb17261d4,0x1001010120001,[.raw 2 0x1f777fd 10 0x1380201320202020106]⟩,⟨2,0x1c0c9149a21f70ab67596e4,0x2100100111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x5b48106d6e5e966224d254,0x1001010102001,[.raw 2 0x1f777fd 10 0x1350201320202020106]⟩,⟨2,0x9c3ef9aeecfd0233db59f4,0x1001010120110,[.raw 2 0x1f777d7 8 0x131020132020004]⟩,⟨2,0x853bda742a7e004eb9ffe4,0x120101011000,[.raw 2 0x37ddd7f 21 0x132020534053305310a240a22021d0416040e0f11]⟩,⟨2,0xf20af5cb14ee99d7d3379e,0x110101012000,[.raw 2 0x35dddff 10 0x1320201350202020106]⟩,⟨2,0x3fb07df20ac42d3f0a6310,0x1001020110110,[.raw 2 0x1f7f5d7 21 0x13102053705360a3505320a240220061f021d0f11]⟩,⟨2,0x8ef73580e34735c5335a1a,0x1100200111100,[.raw 2 0x17ff55f 23 0x13a020f3905380a3705340a2c0a24041f021d041b1913]⟩,⟨2,0x639f68e124a04993e43f6,0x1001000211001,[.raw 2 0x1f7fd7d 29 0x1300214390f360f340a315a24322306200e1e041d081b0210100e4619]⟩,⟨2,0xdf0759e812418aff13afe,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x133020134020b020106]⟩,⟨2,0x4d372da5e04bed9c64e016,0x120100111100,[.raw 2 0x37df55f 10 0x1320222020206012b02]⟩,⟨2,0x49572e8ae19b3a61132870,0x110101021001,[.raw 2 0x35ddf7d 8 0x132020004013102]⟩,⟨2,0xee1c2ced0a79698bda0b90,0x110121001001,[.raw 2 0x35ddf7d 21 0x53705360a3505320a240220061f021d0f11013102]⟩,⟨2,0x787ccf0139f269662e6eba,0x1101001210011,[.raw 2 0x177ddf5 10 0x133020b020106013402]⟩,⟨2,0x502f9370636cd81b047756,0x11211000011,[.raw 2 0x3d75ff5 23 0xf3905380a3705340a2c0a24041f021d041b1913013a02]⟩,⟨2,0x25cac736aff5bf48bea33e,0x110110201100,[.raw 2 0x35d7f5f 10 0x134020b040133020104]⟩,⟨2,0xbb5b0fc72a3d0b0ea1bee,0x110110201110,[.raw 2 0x35d7f57 10 0x134020b020106013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10473.length) := [(0x142c5d55ef13fd95723ab50,2,39),(0x15841b6fb5b89676a9ca0f0,2,42),(0x119f4dd398b8d592906b3f2,13,46),(0x2184d5d22d8abc6145d5fac,13,48),(0x190e033832478ed01760138,13,53),(0x31dda8872e9f873f15f42c,14,14),(0x9d81d5fe8687bb9c78334,14,16),(0x2c39c2eab05a985684a9ec,14,19),(0x67085f244a0f0f3aa0bdfc,14,29),(0x13183db6204bceb6a0ab260,14,31),(0x269e2a13cfc04a6ac161310,14,44),(0x3916eb1d13ff07e583face,15,53),(0x1d67d4db5856755a467f4,16,44),(0x24d6c54e4ac883569928966,16,46),(0x1e15253dcc779cf747661b0,17,29),(0x273710051aef127bf18b2c0,17,58),(0x1b88688e70d64bb9a5852c8,18,50),(0xb7425e2a92eb06b07d3a0e,18,54),(0x7acc79a708cb2d994e180,19,44),(0x1ce7fe0a8d7099205bad8,20,39),(0x23dcad63cdeb3d6035e9320,20,57),(0x1dfc55bf21802e70b3a47cc,21,55),(0x1a9942557c8808bd948fffc,21,57),(0x2d4a79af8249d19d4bfdb7a,22,44),(0x57802ada49a798d051a6058,24,34),(0x8679b4a56015170d970fd8,24,35),(0xcd824aecec412a70fc649e,24,48),(0x790c965f2b258b8a742c42e,24,53),(0x29a1c07b53225e61a75d190,24,54),(0xa49a0cf2ce7a3c23e1efec,24,58),(0x1b01ed114bef422e2e25c48,25,49),(0x26ca1e6ff4dc1e9a83ca35a,25,55),(0x7b318d47cf00bc78e42178,25,57),(0xd9fd0e8ee63af68036dec4,27,31),(0x43a71b235e7a0a57f37ae16,27,53),(0x363b971b586abe21097448,27,54),(0x26146af6164292d15065cd6,28,50),(0x8d5bf034d325dd2242852c,29,29),(0x31941c3ee2eff4e5b7e4068,29,31),(0x174d2567e24a510e3d651f2,29,47),(0x12927a4fba1618d252adb20,29,50),(0xdbfaf5f9c3106e3292460,29,53),(0x1de866b80c6254bd93d0014,29,54),(0x1d3aba01783abb479139c56,29,57),(0x8b0ef61e61566cdf81e76,31,42),(0x3158e1bc04a4bca52e6f444,31,54),(0x1a53f0e05cb72663fec7228,31,58),(0xbcc2e1e46d7c5f23777d6,32,39),(0x1422757d20e8ba1f4380c56,32,46),(0x3efe58ab989a57a4469b13e,32,55),(0x31bf7924e59125f7f0ba5b8,33,46),(0x59be36a1bff7ee1a77a63a6,33,58),(0x638132bb00dcff988880ae,35,39),(0xb7ce6308599995d02300e6,36,38),(0x1f540b28e3ade6b48d558,38,50),(0x1bfd5c083bd20eda5e7837,38,57),(0x3344f7d9e2327a02bb940c,39,44),(0x3a96a4613a1a0434a9741,39,46),(0x1d45fcc626e43a50b9b37c,39,49),(0x36e663cb6f54d59861e652,39,50),(0x44b4de811d216538559c8d,39,52),(0x5db4b074209285925eed43,39,58),(0x9f5c39075a9446cdf9ae9,40,50),(0x9d8511f8b0424f695ffe5,41,50),(0x2cb3f8ee71319c8e4bc44b,41,53),(0x38fdd9ea270088c0ab86d,41,57),(0x37f4c71f315b44a64d8737,42,50),(0xd518cd4b09630bfe9d88c,42,55),(0x1021401e06ce5286e660620,44,44),(0x8fa6808e4488a8938d740f,44,49),(0x26771346b5a25b8b78b5f6e,51,55),(0x3049e6bf6cf54bb264cfadc,52,52),(0x39fba61aa510d06bd342372,54,54),(0x255dd372cb6283a40c1c577,57,57),(0x8adbeb164cc889ed272d57,58,58)]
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
theorem conclusion : AffineWireTree.Solves t10473 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10473

namespace W113Vega13.C00.N10474
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10474
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10474.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x34c914c8c9a5dd1e6f4deb8e,0x1001020111000,[.raw 2 0x1f7f57f 23 0x12f02053a05361e240a230221021f041b020e0a021413]⟩,⟨2,0x1a8a67dd1e30c06327615016,0x1001010120001,[.raw 2 0x1f777fd 10 0x1380201320202020106]⟩,⟨2,0x116b2cb04bbc16568141524,0x1002100111000,[.raw 2 0x1fdf57f 10 0x12e02013a020b020206]⟩,⟨2,0x13f85b1849ddf2cfa4996e6c,0x1001200111000,[.raw 2 0x1f7f57f 23 0x12e02053a05361e240a230221021f041b020e0a021413]⟩,⟨2,0x10d989629c5484a687e4263a,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f0224020206013a020b04]⟩,⟨2,0xb45ac77ee78047ee1b0a578,0x1001010120110,[.raw 2 0x1f777d7 8 0x131020132020004]⟩,⟨2,0x18ccfa4b1faf93560cf93784,0x120101011000,[.raw 2 0x37ddd7f 21 0x132020534053305310a240a22021d0416040e0f11]⟩,⟨2,0x5cf916e53edbeee14465c8a,0x21011000011,[.raw 2 0x3f75ff5 12 0x13a0201320222020c020208]⟩,⟨2,0x5397cdff08254bd7b71ebc0,0x12011000111,[.raw 2 0x3df5fd5 10 0x13a020204012e020b04]⟩,⟨2,0x815682674f29c9dfed58ef4,0x1021010100001,[.raw 2 0x1f777fd 12 0x13702220401320202020106]⟩,⟨2,0x562b720cf4177b4f783a4ae,0x1021010100011,[.raw 2 0x1f777f5 10 0x12b0222040132020204]⟩,⟨2,0xcf11296244f69bfda2e888,0x110101021100,[.raw 2 0x35ddf5f 10 0x1320202040138020104]⟩,⟨2,0xb2cd7dfe754edea900b5e8e,0x110101012000,[.raw 2 0x35dddff 10 0x1320201350202020106]⟩,⟨2,0x119af6f51d945657ff27a2de,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x133020134020b020106]⟩,⟨2,0x1217fc9fae69dce24037bf44,0x120100111100,[.raw 2 0x37df55f 10 0x1320222020206012b02]⟩,⟨2,0xa2bad8cc1508adcecde6c02,0x10110201100,[.raw 2 0x3dd7f5f 10 0x134020133020b020106]⟩,⟨2,0xb48b419be6297a74da8ff10,0x110121001001,[.raw 2 0x35ddf7d 21 0x53705360a3505320a240220061f021d0f11013102]⟩,⟨2,0xaee936c92f92908ad2e4b22,0x110211000111,[.raw 2 0x35f5fd5 23 0x53a05361e240a230221021f041b020e0a021413012e02]⟩,⟨2,0x3e3c1a4e0e0241376ed4240,0x112011000111,[.raw 2 0x35f5fd5 10 0x13a020b020206012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10474.length) := [(0x9174b05a120b53be080cf38,2,42),(0x550f0d6d314598c741f270,13,44),(0x861885c95c5ec0a79f00d4de,13,48),(0x978177f65d398bf8dcc8f58,13,54),(0x5c5298f07eea96bbd6795fc,14,14),(0x15cfcdc97236458f10167c40,14,31),(0x7c9fa0b3ccf0e29524b6264,14,39),(0xd122e87b3f7b073a03a280,14,41),(0x1bbd26870c28f471e2ef8f6,14,42),(0x1bb299f4e0fe62158ac14560,14,53),(0x213f2d701ea1943dc7bab042,15,48),(0x5f33186180fd1fd89cdb73a,15,53),(0x5fd9371d757396fe7b91258,16,16),(0x76224d466453b74cde34dd4,16,17),(0x1717ade5b7d3bc27340ff07c,16,24),(0x234256dde8bb752ff7b879ac,16,26),(0x2fcb312006591234795406f8,16,33),(0x985f29349954d3edc5aed4,16,39),(0x514ff6d786280869762138,17,19),(0x17f8d17529dc5b4ed57aa760,17,29),(0x3713d332de44056b20254f0,17,32),(0x321433ed1512ff6e53d3d074,17,36),(0x15e16c86824f399d9d0e3af0,17,46),(0x573c90e78a64daec6ea74ea6,17,51),(0x4c34997deef7535afaf275c,17,57),(0x147d9c2d268c926c97971c20,19,33),(0xe9267c6d3d5b9a150615aa2,23,48),(0x3c7c42b2f5429cb42de71f08,24,34),(0xcab8f5388324a28bfb3a42,24,46),(0x3034c6b43a1b5b46890c242e,24,48),(0x38ac046468949bfb4bf7b9f8,24,49),(0xad12d80d48de24720622182,24,57),(0x7701d927554a809a111279c,25,44),(0x458825445e4afb19ec3d018,25,49),(0x16514decc3976888a4ff88bc,26,36),(0x3f9a22bd6bd126bc14b9c452,26,48),(0x2c6e608ef668797783463f2c,26,54),(0x29facfddcef03700b7caa94,27,42),(0x2259c08f8fd79ebac56861b6,27,54),(0xb8869962df47c860ef54f1c,27,55),(0x36c7a55975441b7a340b7e14,28,36),(0xc0ef664793d80f6b4a0a7f0,29,51),(0x28f4362fd9157af915b675e2,30,54),(0x77b579a48d2ce8bea490884,32,32),(0xdb0b1f5f3dc14f4b442662,32,39),(0x22870e2a3d19a3a01b9ceb8,33,33),(0x2eedece0642b71e3cd4c1ebc,33,50),(0x294b4ca5903f32d40926a5a2,34,39),(0x12e95ddf6c476b3ec35efce,35,38),(0x9b1866f3a97b222e0a2c1e,36,38),(0x1ac7fe1dee1bf9be4a81fa28,36,39),(0x135d3761f580419213b39d84,36,40),(0xa28e3b18f4c322c251bb198,38,48),(0x3d4438b739b08cdd4d342a2,38,50),(0x2edc9dc84fd315f7d8f0bd4,38,54),(0x2a07c7fb8c7f8b615c1f780,38,57),(0x3bf43b87fc33bcfd585daa,39,42),(0xbb43adef1bc579d786c10c5,39,49),(0xf89b783946e96fc092f5959,39,50),(0x466df41647052a46374f3d7,39,55),(0x1eafbe4f01bb0fead8587f8,40,50),(0x6de160560c23420989883b,40,54),(0x7bf7f6d6577ac8a19014cd1,41,48),(0x11000e86f44f3039433b047,41,50),(0x3a3c870e0c54a5dca43c95e,41,54),(0x22523069cbd4fede5dadda6,42,52),(0x6bfd662c7ae0e280497c88b,42,53),(0x862d05e2678f7d6b56c1af8,42,58),(0x4b2c18ffdb2fa6e3a811a922,52,52),(0x29939d3b8cf70f3dbc8052f0,54,54),(0x25614929791633157a713e91,55,58),(0x4357efe85f47465eb07270f8,57,57),(0x24535f230a88879ea5c6beb8,58,58)]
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
theorem conclusion : AffineWireTree.Solves t10474 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10474

namespace W113Vega13.C00.N10475
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10475
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10475.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x4e3fb5cb37972126843256,0x1001010112000,[.raw 2 0x1f775ff 21 0x12f020f380a3505330a240a220621021b020e1411]⟩,⟨2,0x1133993c1517b0fd7842230,0x1001010102110,[.raw 2 0x1f777d7 25 0x1380135013106053705360a3505320a2406210220021d0f11]⟩,⟨2,0x43c4f7efa7cfc0e66422236,0x120101011000,[.raw 2 0x37ddd7f 21 0x132020534053305310a240a22021d0416040e0f11]⟩,⟨2,0x128d0ccd79582612e068434,0x110101012001,[.raw 2 0x35dddfd 25 0x53705360a3505320a2406210220021d0f1101380135013106]⟩,⟨2,0x18942e449559b02f2a6a910,0x1002010101110,[.raw 2 0x1ff7757 27 0x13801350131060537053605320a300a240220041d041b0a020f13]⟩,⟨2,0x79a2874d695c5410bb2f04,0x120101011100,[.raw 2 0x37ddd5f 10 0x132020204012b022204]⟩,⟨2,0x31f82b551cdc5e42e36a1ee,0x1001010211000,[.raw 2 0x1f77d7f 21 0x12f020f380f331e2414231e220221061b020e1411]⟩,⟨2,0x243d2b232a73d41a5bd4c46,0x1002010101001,[.raw 2 0x1ff777d 17 0x13502053805310220041d0218020e0a0d]⟩,⟨2,0x4087ea0fa89c2002bcb217a,0x1001012110001,[.raw 2 0x1f775fd 29 0xa370f3605341e33052d02210220081f021b0a190418020f2d19013802]⟩,⟨2,0x1090d3b7688e6b21eb4890e,0x1001000112001,[.raw 2 0x1f7f5fd 25 0x1300214380a3605341e321e31052b01271c1f021902184b15]⟩,⟨2,0x363b362e3e54d44b5975bc,0x1000210101110,[.raw 2 0x1ff7757 29 0x138013501310224080537053605320a300a240220041d041b0a020f13]⟩,⟨2,0x1a93c70e73e5fa9b10e07d0,0x10110201100,[.raw 2 0x3dd7f5f 21 0x134020538053605300a23022102190413020e0f11]⟩,⟨2,0x12d935e1042be329f4047fc,0x2000100111001,[.raw 2 0x3fdf57d 21 0x1300224040a380537053619321e310127160e3c0f]⟩,⟨2,0x49f588ec0bcf9191566b2c,0x1001002110001,[.raw 2 0x1f7f5fd 25 0x1330214380a3605341e321e31052b01271c1f021902184b15]⟩,⟨2,0xbd32d64fa8c4a43938e756,0x1021010110001,[.raw 2 0x1f775fd 25 0xf37053605340531053014220421021d0219020f0f15013802]⟩,⟨2,0x14ba32481906c4db68b0808,0x120100111100,[.raw 2 0x37df55f 10 0x1320222020206012b02]⟩,⟨2,0xbd022cafcbbeb0136d6ca0,0x1021010100011,[.raw 2 0x1f777f5 10 0x12b0222040132020204]⟩,⟨2,0x24cd3588337d9caaeeb4dc0,0x110101002111,[.raw 2 0x35ddfd5 21 0xf380a3505330a240a220621021b020e1411012f02]⟩,⟨2,0x657de4a99d5022af6d81a8,0x110121001001,[.raw 2 0x35ddf7d 21 0x53705360a3505320a240220061f021d0f11013102]⟩,⟨2,0xece0e90d8dcd15dd6f4c7c,0x112101010001,[.raw 2 0x35dddfd 27 0x537053605320a300a240220041d041b0a020f1301380135013106]⟩,⟨2,0x53ac8730cfcb6baece3e9e,0x110112001110,[.raw 2 0x35d7f57 25 0x14380a3605341e321e31052b01271c1f021902184b15013302]⟩,⟨2,0x421419bdb84fdfc7d36f76,0x112101010110,[.raw 2 0x35dddd7 17 0x53805310220041d0218020e0a0d013502]⟩,⟨2,0xee56e80a9ce0153ec0fa18,0x1100100211000,[.raw 2 0x17dfd7f 35 0x1380136013002240814380a371e340f3305313c230221061d0e1b081a061904153219]⟩,⟨2,0x791710791170ca798913f6,0x1100100211100,[.raw 2 0x17dfd5f 29 0x13801360130022402020a053805350a34052b1423041d021b04190f11]⟩,⟨2,0x1125a2872e827fa45775f3a,0x11011200011,[.raw 2 0x3d75ff5 29 0x53805350a34052b1423041d021b04190f11013801360130022402020a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10475.length) := [(0x56627a627fd4b8a2da6d4,13,14),(0x22315bfb845ea37aea11e54,14,14),(0x1accb47e318ac51b12e9ad4,14,16),(0x5335ba51c3b599371dd6438,14,18),(0x88a384356eddbb556f31e4,14,19),(0x26a9dcac4b3986b59111b38,14,31),(0x2a341b6a2d39c9b4315abd2,15,53),(0x380c10f7fb149de85d0b64,16,16),(0x52366954adc5561d1310604,16,26),(0x12ec742168d207dfdcd61d0,16,31),(0x1153399fbe338f127691630,16,33),(0x108994b779fa1187a9788c4,17,19),(0xdab7293d718b7cdb1afe84,17,29),(0x339750272842849cd007c8,17,33),(0x8f7302f9db35c24ef6e0e8,17,49),(0x320f687f44b054601f1bdd6,19,49),(0x557281c1bba9a504fd29b4,21,25),(0x67794ad65fc6fbd55920e42,21,55),(0x264e30ed4f12f621d2aa3a,22,44),(0x5b1ff2ca3f17d019a8ab1e6,22,53),(0xafd09aa7192b0ecb1f1400a,22,55),(0xd9e505b8689b3bdf19a928,23,29),(0x1a77153c32faf5170de9672,23,48),(0x28c86f2fb013792e0bba6d4,24,26),(0x2b416d30f7515468f5357b8,24,32),(0x5f06860ea324677c5ab2188,24,48),(0x2d529a6daa9e5925e7dc334,24,51),(0x1ddd0497fcb87e4f6cb010,25,42),(0x2341fd252806ee0ec11616,25,49),(0x48797889aab10dd4dd38f6a,25,51),(0x231e42d2db34369f94707d0,26,48),(0xd3f7c7f6601489460b941cc,26,54),(0x8b4f063f047db9be2c2490,27,29),(0x5f81171adc01659eddf9ea,27,41),(0x2cc489590a0b7e5900504e,27,42),(0x24ce9294a2e438f6da0ee6,27,54),(0x1b27756448e8b6b4f2f566c,28,36),(0x45d2ae47294cf55db869c50,28,50),(0x2479879ae3ec0f11a9d8b30,28,55),(0x41c0a0c00ac29097e96494,29,38),(0x215464e32b69319364e140,29,41),(0x448c50fd8a8b78ed534e8c,29,42),(0x948c9942ade75a2b00da94a,31,55),(0x1258fbd8eb47630393aeaf8,32,32),(0x39db24ef3f85dfd08de4d50,33,33),(0x1421b523642a5b84950bae2,34,38),(0x15bb23f39cb3fe721b5068,35,39),(0x264e733989827f94f00d0ca,36,38),(0x45761480ae4d7d5f3f1be50,36,40),(0xd63c0979aba9fa4f4ede11,38,48),(0x9a608193f023bb93d7759e,38,51),(0x4ffb6db6d67679cfe39661,38,52),(0x10114dbb47fe80608309211,38,54),(0xe49a9fd94bf0b3493f21b3,38,56),(0xfee60100fca3799dc90cd6,39,49),(0x20805d4c14574c674981332,39,52),(0xb52867be4a66a04c1ace75,39,54),(0x21564158f219eb60f5b1972,40,54),(0x4c0c35baea423a5ec5ff8b,40,55),(0xd0000dd2be0aa5a9f38522,41,48),(0x17df7a894cb42c7e69d0867,41,51),(0x179dd4518601dacec0c2089,41,56),(0x192345c6ba678a855c43252,42,49),(0x952a73b1a619407ab7aa6b,42,50),(0x9885d295bd328f46a8b064,42,52),(0x439a389a9ab0892c30f361,42,55),(0x13cabb1bd136284a3973394,52,52)]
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
theorem conclusion : AffineWireTree.Solves t10475 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10475

namespace W113Vega13.C00.N10478
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10478
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10478.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x220e12ec3ede87b7b87e6,0x1001010112000,[.raw 2 0x1f775ff 8 0x12f020136020b04]⟩,⟨2,0xdc34331362c8f8b9f58e,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0xa26fbcbb7910e05bfdb6,0x120101011000,[.raw 2 0x37ddd7f 30 0x132023737373437333731032a6e221e1d081a1e160815080f160e01cd19]⟩,⟨2,0x1858fe6dd7a351a042a,0x1001010120110,[.raw 2 0x1f777d7 8 0x131020132020004]⟩,⟨2,0xc18805d6f1df9133faa2,0x110110201100,[.raw 2 0x35d7f5f 10 0x134020b040133020104]⟩,⟨2,0x23e751571b3378fc35da,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,0x4c62912bd0662fe0403a,0x1001010102111,[.raw 2 0x1f777d5 12 0x13601350131020b08013202]⟩,⟨2,0x377b7eee6e36f045c990,0x120100111100,[.raw 2 0x37df55f 10 0x1320222020206012b02]⟩,⟨2,0x93fa27da4f979e78bb92,0x1001010102001,[.raw 2 0x1f777fd 12 0x13502013601320131020b08]⟩,⟨2,0x468bc25841e76f48970e,0x110101012000,[.raw 2 0x35dddff 12 0x13202013601350131020b08]⟩,⟨2,0x2e1203e4fdf1cdfb4c4a,0x1121001010011,[.raw 2 0x177ddf5 25 0xa37053314320a310a300a23061d04130210080e1915013402]⟩,⟨2,0x42786870da461624a674,0x1101001210001,[.raw 2 0x177ddfd 10 0x133020b040134020104]⟩,⟨2,0xa9348f814e9dcd799ac,0x1021010100011,[.raw 2 0x1f777f5 10 0x12b0222040132020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10478.length) := [(0xf8ec193071298ac0fa4,7,39),(0x194337ba1ea707776af8,13,17),(0x4aa0378b852863f95998,13,29),(0x1fb7445dfcf6b9083fb0,13,39),(0x761af450586149825a18,14,14),(0x66565f6bf68f83f1ec80,14,18),(0x5f202275267da5d27c,14,25),(0x1726142b91fff0d940c8,14,31),(0x41ac327efdfce14f8a8,14,39),(0x68b182839210d81417e,14,40),(0x88441d0b86570284039e,14,53),(0x19abc34ee38f10bb5f4,15,39),(0x6085fdb3cf92a8c0b172,15,53),(0x5b447f9432d5478e0564,16,29),(0x177a4bf40a390e62e328,16,31),(0xe862826ee5678421b390,16,33),(0xe364658dfc22017dcd72,16,53),(0x208b785d2aec55c13f2a,16,54),(0x21a17345cd1a75836cb18,16,56),(0x45fe10225c476195060c,17,19),(0x2efa9924792f10294164,17,24),(0xd0eb5f6c9972aa1cdb0,17,25),(0x3b85e3fc754b95d2816,17,41),(0x721bff2cfa16da75fdfa,17,49),(0xed4b0b9633bc30210f52,17,56),(0x7dabf7f4fd901761c158,18,56),(0x1dd68f1f96866fa03ce4,19,27),(0xcb5c9354b5bf2e17abc,19,29),(0xdc0f670870b6795e3796,19,49),(0x130c9dca6632a21f15126,19,56),(0x19b317da013775149d0a,21,51),(0x507e72c17db970f34742,21,54),(0x126143284210aaa78552e,22,55),(0xa0e050f222f032a78c6c,24,29),(0x41966f89a4f0b98514d5c,24,34),(0x7d6610a8d6931b86041c,24,35),(0xa7e119bb75774eb8727c,24,47),(0x39439e8380f56e22fc5b2,24,48),(0x89eff634256147218348,24,49),(0x18aafdd116683573df6e2,24,51),(0x35d4408d83749aee3d64,25,27),(0x9762f4a06fe196456efc,25,29),(0x7914117cdbd48a835b0,25,39),(0xff68df6c7f26879c9b18,25,49),(0x249cdda4bbd2cbc3a32e4,25,51),(0x41aa692604c7369db1b14,25,54),(0x956f3c52e5d80d59f60,26,29),(0x1e59d1a2d713e76050810,26,53),(0x5dc71a9d14e6b52ee98,27,41),(0x1ad0d0415c58f15863ec,27,42),(0xc13a00e412da18e05dae,27,47),(0x8ee3d206fef30c11cc1e,27,53),(0x193343ad8b904a24b6d9c,27,56),(0x1b038e2a4c2b7737d898a,29,47),(0x2bf46f4d6c31ddf709d8,29,49),(0x3083148ebb77bb8b3c20,31,53),(0xea5f0426a5cfe2d88ebc,31,56),(0x27bd751c68f9cdd19e8ae,32,50),(0xb802977984676910ce1e,32,54),(0x5e9dfab3f83e08f165f8c,33,36),(0x1d7c0506692742391f684,33,50),(0x27d8efa719be81fce3a88,33,56),(0x9419e1d56fab327b5446,36,39),(0xe9bf2a87af4eacfcfde,38,50),(0x13fad12e25367808de87,38,53),(0x38442a31f1b94e92acfd,39,47),(0x85281fb0357bd3fdeecf,39,49),(0x1a4c3f55d413ef9fe71e,39,51),(0x8c71d57375fe0e8ab62c,39,52),(0x17dd6d19a1e110a3d98c,40,53),(0x66669968e367a6c69cd6,41,48),(0x7bfa62f109ea933e65a,41,54),(0x206e8409aecbd68483e4,42,50),(0x3f2e6d261f1dab7fd94f,42,52),(0x1ade91f4568c1bf00c49,42,54),(0x30938769133b1a90b35d,44,44),(0xf978375f8c43ebc2f2b7,52,52),(0x1c9b3f1d86ed1f55d9fc4,54,55),(0xe934ad94001e386b37fb,55,55)]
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
theorem conclusion : AffineWireTree.Solves t10478 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10478

namespace W113Vega13.C00.N10479
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10479
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10479.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xa7a7f20440ae0bd66ffa7f4,0x1001020111000,[.raw 2 0x1f7f57f 12 0x12f0201380224020b020208]⟩,⟨2,0x9a14e4e1292e6334b6cd6f2,0x1001200111000,[.raw 2 0x1f7f57f 12 0x12e0201380224020b020208]⟩,⟨2,0xb52c4048f45a128467f8518,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f02240202060138020b04]⟩,⟨2,0x83f8a48c552bc8b09ae2436,0x1001010112000,[.raw 2 0x1f775ff 8 0x12f020136020b04]⟩,⟨2,0x72dfba010847260cfbe085e,0x1001010120011,[.raw 2 0x1f777f5 16 0x138013101300224020b0a0132020204]⟩,⟨2,0x80ace138934cf88b416def6,0x120101011000,[.raw 2 0x37ddd7f 30 0x132023737373437333731032a6e221e1d081a1e160815080f160e01cd19]⟩,⟨2,0x354f9e9e62bde1369f7b54a,0x12011000011,[.raw 2 0x3df5ff5 10 0x13802012e020b020206]⟩,⟨2,0x32005740dc8695c637c9516,0x112011000011,[.raw 2 0x35f5ff5 10 0x138020b04012e020204]⟩,⟨2,0x40a0c471149e6e0b447a8d2,0x21011000011,[.raw 2 0x3f75ff5 27 0x1380205370a32053105300a2e142414220420060e0a0b0a020f17]⟩,⟨2,0x5bd92b155d7d3bd42de26a2,0x10211000111,[.raw 2 0x3df5fd5 12 0x1380224020206012e020b04]⟩,⟨2,0x2696b6bad67717e395b290a,0x112011000111,[.raw 2 0x35f5fd5 10 0x138020b020206012e02]⟩,⟨2,0x44c4df8afbcdc4f75ed5752,0x1021010100111,[.raw 2 0x1f777d5 30 0x3737373437333731032a6e221e1d081a1e160815080f160e01cd19013202]⟩,⟨2,0x22ed3ee0f23de15ee67fffe,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1330201040134020b04]⟩,⟨2,0x32581d03f0bea786e083d92,0x110101002111,[.raw 2 0x35ddfd5 8 0x136020b04012f02]⟩,⟨2,0x662cfb5241d9d011479a6bc,0x10110201100,[.raw 2 0x3dd7f5f 10 0x134020133020b020106]⟩,⟨2,0x10022252a74921d670f985a,0x110121001001,[.raw 2 0x35ddf7d 16 0x138013501320224020b02020c013102]⟩,⟨2,0x1e4c8fb631edbc0133da73a,0x1021010100011,[.raw 2 0x1f777f5 10 0x12b0222040132020204]⟩,⟨2,0xade7a0cbfc84dba6004ec9a,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x133020134020b020106]⟩,⟨2,0xcd0464631e119c3c98bf7e,0x110101012010,[.raw 2 0x35dddf7 10 0x1320201040135020204]⟩,⟨2,0x664a894ab4192394dbdec16,0x120100111100,[.raw 2 0x37df55f 10 0x1320222020206012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10479.length) := [(0x187594800530caa5b2c5d3c,11,40),(0x1d00f3b4b26ca86c6a7210,13,19),(0x1e5144f22a74c44db39792c,13,44),(0x301b393b413b4c059448b9ae,13,48),(0x6d6bad43607246df0b7f1c0,14,14),(0x7b8a9e0adf1f75b65f05bc,14,31),(0x1ea5190d0fc65202009dbce,14,39),(0xcc963f332079da3eb9bd8ca,14,53),(0x3c5cc2a5c352daec8214d00,15,48),(0x4f904d24dfccb210b24973c,16,16),(0xd8cfdf8983bfff52c83c008,16,26),(0x719d8400d2a790e2abe2374,16,55),(0x53b7dc959785eb965214310,17,19),(0x45cc94970f06b8af5c1b388,17,29),(0x4a29a4f722a9f4be02867f4,17,32),(0x22a4079aad77fb59481e3428,17,51),(0x8ee8871ef48081e1b32f4e6,18,49),(0x161ab32c61bf14763734830,19,19),(0x2bbbd9e09e3a4d6d7ac385c,19,26),(0x937f106fe1a6be5764dfbe8,19,33),(0x1aec0365927db9edc8cb710,19,49),(0xfc5cccce620adaef991ad7c,20,36),(0x22917d04978b2d6bf5b3b1e,22,55),(0xd83c06334fffdb59fa6f824,23,48),(0x106ebb8f51df21b509f27ae4,23,51),(0x1dc98bb3fee5cad06d18966,23,55),(0x12b1f79998c4c6385b1ba014,24,34),(0x2f6bbe5189e9ed13c2a4fe34,24,46),(0xdaa4c3f720d1137cb838bf6,24,49),(0xce5af7e25ca83c31a256f4,25,25),(0xbf4e2a586e57180acabb4d4,25,29),(0x10f743f25b921bd6317b0332,25,48),(0x53d3f84cd3c1c6123ec9a0e,25,55),(0x38475d94a14f6244759fe60,26,48),(0x10f764f8181124c24dc9010e,26,49),(0x8c11437b88be65a085d71ca,26,55),(0x9e0c421974547ffa154956c,27,35),(0x7f8108fdd1636a4a9af376,27,42),(0x1d5fc264fd42af08a88955b4,28,36),(0x18a184e2e6fdbf5da32722e,28,49),(0x6e0af5dc291330e88ecbba,29,39),(0x7bed48de441f32b7ab0d7bc,29,47),(0x35f0c1f754b687e027972e6,31,55),(0x9aaa6fdd74eade8edb8fe18,32,46),(0xa40ec82559fc6cb1cd09c76,32,50),(0x3a98556b7c7e92769729eabc,33,36),(0x1e9ab86db95b31ab806d2062,33,50),(0x1c0228d2528b84c533c7c846,33,55),(0xb370b5ff761fce9bf299d28,34,38),(0x3f9b7ebeac9ae7073b260dc,34,39),(0x3675aa4785bdeff703956e8,36,39),(0x3308b3a4f4c52d1fe1e1c7c,38,50),(0x39b19b641e6f96c45d1fcda,39,49),(0xfade8a246dda31fdc9af36,39,50),(0xa5a61231262657b8bec823,39,51),(0x6309d0e50bae2c43a63901,39,52),(0x10e5071b2e1e6ac97de0f9,39,55),(0x4c2030c79ab3218c1bd2b6,39,56),(0x508b8b83b728ed605f85ac,40,49),(0x231e2cb15d9abc72d15557e,40,55),(0x2e47582094f0e620b3603a,41,48),(0x5916a19803f39a01edca24,41,53),(0x2e76e80db8504698f6310,41,55),(0x58b794e563a138d4382268,42,49),(0xa77293872b43e78179f673,42,52),(0xce7a63dd260d97ba869155,42,53),(0x2c9fbe041f76a160717ee68,42,56),(0x69e21341e929227de2697b8,44,55),(0x2ba67f63d086306f1e4c368b,51,54),(0x19d1579a15d22f492912197d,52,52),(0x3ec921142cc115fb1a07372,54,54),(0x266051b40c58fc91afab5f89,56,56)]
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
theorem conclusion : AffineWireTree.Solves t10479 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10479

namespace W113Vega13.C00.N10480
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10480
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10480.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x61e67,0x1001010112000,[.raw 2 0x1f775ff 8 0x12f020136020b04]⟩,⟨2,0x20dca,0x120101011000,[.raw 2 0x37ddd7f 23 0x132020534053105300a240a22021d02160215040e0f13]⟩,⟨2,20007,0x1001010102101,[.raw 2 0x1f777dd 10 0x1350202040132020104]⟩,⟨2,29480,0x1001010102111,[.raw 2 0x1f777d5 12 0x13601350131020b08013202]⟩,⟨2,19024,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1330201040134020b04]⟩,⟨2,59908,0x1101001210011,[.raw 2 0x177ddf5 10 0x133020b020106013402]⟩,⟨2,0x1fdd6,0x20110101100,[.raw 2 0x3fd775f 25 0x13402053314320a31143014240a23061d02100c0e14011915]⟩,⟨2,31,0x10110201100,[.raw 2 0x3dd7f5f 10 0x134020133020b020106]⟩,⟨2,62005,0x1121001010011,[.raw 2 0x177ddf5 25 0x53314320a31143014240a23061d02100c0e14011915013402]⟩,⟨2,14902,0x1010010201111,[.raw 2 0x1df7f55 12 0x12c02240223020208013702]⟩,⟨2,99891,0x1010210001111,[.raw 2 0x1df7f55 10 0x12c0224020206013702]⟩,⟨2,28633,0x1012010001111,[.raw 2 0x1df7f55 8 0x12c020204013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10480.length) := [(7036,0,0),(12494,0,1),(12023,0,2),(13980,0,3),(12671,0,4),(11895,0,5),(13452,0,6),(12242,0,7),(12766,0,8),(12396,0,9),(12714,0,10),(12622,0,11),(13001,0,12),(6839,1,1),(13632,1,2),(12385,1,3),(13576,1,4),(13012,1,5),(12944,1,6),(13056,1,7),(12907,1,8),(12390,1,9),(11768,1,10),(12764,1,11),(13365,1,12),(0x26c649,1,14),(0x6569c6,1,36),(0x4386b9,1,48),(7034,2,2),(11767,2,3),(13197,2,4),(13494,2,5),(12505,2,6),(13188,2,7),(12954,2,8),(12738,2,9),(12500,2,10),(12194,2,11),(12755,2,12),(0xe7c91,2,16),(0x560856,2,35),(0xc3183,2,36),(0xac16b,2,43),(12885,2,44),(0x1836e0,2,50),(7019,3,3),(12412,3,4),(11922,3,5),(13328,3,6),(12594,3,7),(12853,3,8),(12311,3,9),(12775,3,10),(13101,3,11),(13099,3,12),(7068,4,4),(13068,4,5),(12939,4,6),(12339,4,7),(12155,4,8),(13228,4,9),(11792,4,10),(12930,4,11),(13294,4,12),(6744,5,5),(12393,5,6),(13043,5,7),(12760,5,8),(13229,5,9),(12840,5,10),(12750,5,11),(12660,5,12),(6564,6,6),(12622,6,7),(12687,6,8),(12537,6,9),(12482,6,10),(12778,6,11),(13087,6,12),(6811,7,7),(13464,7,8),(12196,7,9),(12642,7,10),(13184,7,11),(12915,7,12),(57673,7,39),(6746,8,8),(12041,8,9),(12895,8,10),(12862,8,11),(12753,8,12),(7011,9,9),(13368,9,10),(12607,9,11),(12389,9,12),(7180,10,10),(12246,10,11),(11887,10,12),(7106,11,11),(13297,11,12),(0x215762,11,35),(0xf13545,11,36),(0x478e77,11,49),(0x445cfe,11,50),(0xe98c5,11,51),(6714,12,12),(17,13,39),(0x1c857,13,46),(0x33e9a,13,54),(0x63af7,14,14),(4791,14,25),(0x430a6,14,26),(0x38388,14,29),(0x575b0,14,31),(0x201a47,14,36),(82113,14,44),(0x94c8b,14,47),(0x18c1cb,14,48),(0x66ba6,14,53),(89470,16,31),(3336,17,29),(0x5ff72,24,48),(0x1981a,26,48),(0x43235,27,51),(38080,29,36),(9252,29,39),(0x22ee3,29,46),(0x2e5a6,29,48),(21558,29,51),(49328,29,53),(0x26fea,31,34),(0x86940,31,35),(0xa2715,33,48),(0x1666db,34,36),(0x97d75,34,50),(0x370a31,34,53),(0x2fd5a,34,54),(0x1bfad7,35,53),(0x10daca,35,54),(0x2006b3,36,36),(0x1146b0,36,44),(0x5867dc,36,48),(0x7b3434,36,54),(42130,39,49),(15171,39,50),(32745,39,52),(36834,42,49),(0x20523,43,53),(0xa7dd7,45,46),(92630,46,47),(0x1b4af3,46,49),(0x1288cf,46,53),(0xeae06,47,54),(0xd50a0,48,48),(0x1b986f,48,49),(0x2400cb,48,50),(56519,49,53),(0x12929b,49,54),(0x7f617,50,54),(0x40b40,51,53),(0xcc6d2,51,55),(0x55afd,52,53),(0x28184,52,54),(0xff4fe,53,53),(62536,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(668,![13,23,-1,13,21,-10,13,4,0,-21,-40,17,27]),(1263,![10,40,-22,3,-5,16,-13,3,-16,-9,7,3,-22]),(1180,![17,11,18,1,-1,-7,8,-7,3,-10,1,-40,-3]),(797,![36,-25,-38,40,-23,-28,13,-10,2,-9,15,5,-1]),(674,![11,-4,-11,-1,37,0,7,-39,-40,40,-4,-8,2])]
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
theorem conclusion : AffineWireTree.Solves t10480 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10480

namespace W113Vega13.C00.N10481
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10481
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10481.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x142d5212f99ea10,0x1001010121000,[.raw 2 0x1f7777f 8 0x12f020135020004]⟩,⟨2,0x1a85bf6d348ff0,0x120101011000,[.raw 2 0x37ddd7f 23 0x132020534053105300a240a22021d02160215040e0f13]⟩,⟨2,0xdb0dcf2e0f260,0x1001000121001,[.raw 2 0x1f7f77d 8 0x130020135020704]⟩,⟨2,0xd325fc8d2c538,0x20110101100,[.raw 2 0x3fd775f 27 0x1340214350a321930052c052b0a23021d04130210080e040d2317]⟩,⟨2,0x17fa52c3aeb3a0,0x10110201100,[.raw 2 0x3dd7f5f 10 0x134020133020b020106]⟩,⟨2,0xa15864626c3e0,0x110110201100,[.raw 2 0x35d7f5f 10 0x134020b040133020104]⟩,⟨2,0x1a25f1750289c0,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013501340130020b08]⟩,⟨2,0x15c16b0e187298,0x1121001010011,[.raw 2 0x177ddf5 27 0x14350a321930052c052b0a23021d04130210080e040d2317013402]⟩,⟨2,0x54a490306fbf60,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x133020134020b020106]⟩,⟨2,0x11c10b9045288,0x120110101100,[.raw 2 0x37d775f 12 0x134020b0401350130012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10481.length) := [(0x2db7d5332b1ef0,0,39),(0x3cac7efedb4be0,2,51),(0x48d19a70576fa0,7,39),(0x2e25f480ca9f720,11,11),(0x1e57d8a4d061f6c,11,14),(0x24887f420cdaa0,11,15),(0x6c0236a80312c0,11,16),(0x1985a32dca7be0,11,26),(0x908ab5ea0fed60,11,27),(0x4d4d322485a750,11,31),(0x30f86f094ced10,11,33),(0x1e3253d067c2c0,12,31),(0x269bf2738a0fae8,12,48),(0x177398249b6a8,13,39),(0x4de950aab7855e,14,22),(0x910dc1305ea0bc,14,24),(0x1f7564d0aa32ea,14,26),(0x464f64659418d8,14,27),(0x10f609598e2842,14,28),(0x371009566f4176,14,29),(0x2721a16dfaa38,14,32),(0xe920a345facc6,14,33),(0x53b9a3395f2b54,14,34),(0x8d043569cabc1,14,39),(0xc55932c6a31e7b,14,44),(0x120c0951995bf74,14,48),(0xe61440b49cebf0,15,48),(0xd7912f376567e0,16,34),(0xfd95134a491880,16,48),(0xefeaf4c5b5fa0,17,25),(0x36d07d419f380,17,29),(0x4c1d5a158475a0,17,35),(0x3b05da9c7beb630,17,36),(0x571f7c054974e0,17,51),(0x44f871b6156890,17,53),(0x6b8d752df7a800,19,48),(0x73b15fcdc524f0,19,49),(0xc2b20604d54c90,24,34),(0x17c8c1e7519148,24,51),(0x257cb63ee46f10,25,47),(0x133dc41510a3e00,25,48),(0x17275fa524c7710,26,36),(0x34980ba3dd3170,26,48),(0x890939240e0c0,26,49),(0x13cc370ab0c79a8,27,46),(0x194f03cbd5ccf8,27,49),(0x22af307e602f6a8,27,51),(0x90a2fba096a00,29,42),(0x2712390adf4cc0,29,46),(0x16eb27e4f018c0,29,53),(0x29c816ff94bf4e0,31,35),(0x2852e99de8402f0,31,36),(0xe2cd234210c730,31,47),(0x30131b90ae4ef0,31,49),(0x30d3d3101665b0,31,51),(0x2be68d9285cb40,32,35),(0x2dd64fc9e03180,33,36),(0x2e300d39616c268,33,48),(0x1a1415846b65170,33,53),(0x19771e844936250,34,34),(0x42bfc0c94358,34,39),(0x5922b8ac39c24b0,34,46),(0x1dcad1380ec54e0,34,52),(0x1c2c56fcba6e18,35,39),(0x1a45f66eb720770,35,47),(0x37a06895b50420,36,39),(0x90e1746981863b8,36,44),(0x37838b875bfaab8,36,48),(0x31f9bded29228d0,36,50),(0xfc4275eaf1cc8,39,49),(0x46632c3a91900,39,52),(0x267fe06b218d94,39,53),(0x15c6a2df65b040,42,47),(0x992694e786248,42,49),(0x214d5f116c4760,42,53),(0x75486b945e6c040,47,47),(0x4e4da4a9409edfc,48,51),(0x6c8d74493fb3d0c,48,53),(0x1bf7eee4c3767b4,51,51),(0x7321388add4788,52,52),(0x3af50ec951fdc88,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t10481 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10481

namespace W113Vega13.C00.N10485
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10485.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 3 → CachedRows.Data := ![⟨2,0x1167f0e2c461407a528,0x1001010121000,[.raw 2 0x1f7777f 23 0x12f020a3305320a311e240a2308210220061d040e2313]⟩,⟨2,0xa6de226a42e881fcbc,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13502012b020b04]⟩,⟨2,0x156fa20b67e086b7b0,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10485.length) := [(0x4c36f6ec05f7251d28,12,33),(0x367b0288cf288975c,13,39),(0x113fb584a0578436a4,13,43),(0xa937af638a0ea972fc,13,44),(0x5e8ce073708707e2c0,14,14),(0x7ddc9160c6a46f60,14,19),(0x77868eaf27852c6918,14,29),(0x1d84dd16a013a26838,14,33),(0x1e4e7daadc4f96597c0,14,35),(0xc3625776d4726b5d8,14,39),(0xd13c558067667a8e90,14,48),(0x2a32f71b4ec9190d70,15,36),(0x151cda087f26ad4b2b4,15,48),(0x5bd0ae99b44fbbafd0,18,35),(0x1cc42925822a335dc0,18,53),(0xb81aa0f00ddae2580,19,29),(0x415cfc31d0a310f4d8,19,33),(0x16817599dccd013320,19,52),(0x3772234021fece58d8,21,35),(0xc44e6defe0068e470,21,48),(0x1311985a60e3ed5e58,22,35),(0x1b2465ff1bae335ab8,23,35),(0x187e7e26d298159ef0,24,34),(0xbde6cc93921dbfc958,24,36),(0x448568382fad130c6,24,42),(0xaff51767fcfdd8d76c,24,46),(0x110795e36d4f3ffdb0,25,27),(0x116716611f7cc86f00,25,29),(0x4d6eb311f9ea98728,25,39),(0x7176b85d520aa98e04,25,43),(0x1b48b411ea58928260,25,47),(0x162528a9a0b48fd40fc,25,48),(0x6874d10de52eac55c4,25,52),(0x1839dd0956b19fdc160,26,35),(0x3ae136c9541f62513c8,26,36),(0x29647dd45450197e20,26,52),(0x27af5c8957fe7075e,27,42),(0x5d4f2b18800c4c19dc,27,47),(0x183be90bb35891bf4b0,27,50),(0x9a1f4c0ac1ab0d7ed8,28,36),(0x11f634fc0f415db04a,28,53),(0x9d81846644be52c490,29,29),(0xa257400b9139833708,29,32),(0x28043b30a4baa84a4,29,42),(0x873f6526dc74864be4,29,49),(0x13fd76b8be32977026a,29,53),(0x17a17cdda07924d290,30,43),(0x68780db9fda065a4a0,30,44),(0x1cc42925822a335dc0,30,46),(0x126bff3789052b6a090,30,47),(0x20df57a38f743c2680,31,32),(0x1649df83a0bbd54a18,31,39),(0x8a96c48ed1d962f98,31,40),(0x2aff9a2b9ba0674b6c,31,43),(0x66ebb26a934e1bd89c,31,52),(0x4dac967fae296e5b0,32,39),(0x126540ec56eb974518,32,42),(0x344a1e1a4321841d70,32,43),(0x10e59d6d828056c990,32,48),(0xc03e065982bf49322,32,53),(0x4ec4cba686e593c0f0,33,33),(0x38bcb6c531f70324688,33,35),(0x350456cf777bd70ada0,33,36),(0x868769a7622ce0c68,33,39),(0x953a81946a599005c,33,43),(0x1f73bdf825c9f6a7128,33,48),(0xa7ddaa261082b9fa26,33,53),(0x4f2370faa77affbc34,35,39),(0x1a47ee1f3dbd72debc,35,40),(0x2606cbf898f9e9ddf0,35,41),(0x69c65a0b2d428e594,36,38),(0x7509fdfc13a627ad70,36,39),(0xf925dec153825f998,36,40),(0x397b83a6958a91216c,39,49),(0x1e91dc0800ab0e3b3a,39,51),(0xb9543927668e9c1e0,39,52),(0x8f34a8d60e5d76daf,39,53),(0x170e62cb1ee0940b2c,40,47),(0x2b1035f212499d3ad2,42,46),(0x711af996e04cca2df,42,47),(0x16dce03b2a623c7972,42,48),(0x96195b7d67e2a5b22,42,50),(0x21bee3ba17da89f330,44,52),(0x2f67a86a6f796c7667a,47,47),(0x2a0d15e7c89d3c87ae2,48,49),(0xf56ea74802509aeb78,52,52)]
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
theorem conclusion : AffineWireTree.Solves t10485 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10485

namespace W113Vega13.C00.N10486
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10486
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10486.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x27244d77be0d60,0x1001010121000,[.raw 2 0x1f7777f 23 0x12f020a3305320a311e240a2308210220061d040e2313]⟩,⟨2,0x3bc0cdbdd9fdfdc,0x1001020111000,[.raw 2 0x1f7f57f 23 0x12f020a350a33053205311e24041f021e021b020e1e13]⟩,⟨2,0x163077630f69c0,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013502]⟩,⟨2,0xa919493c91a9f4,0x1000120111100,[.raw 2 0x1fdf55f 10 0x12f0224020206013502]⟩,⟨2,0x900e03edfa0d2c,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020135020204]⟩,⟨2,0x45c616aa358668,0x1001200111000,[.raw 2 0x1f7f57f 23 0x12e020a350a33053205311e24041f021e021b020e1e13]⟩,⟨2,0x2418e46a595700,0x110101020101,[.raw 2 0x35ddfdd 8 0x13302012f020104]⟩,⟨2,0x120c72352cab80,0x112011000011,[.raw 2 0x35f5ff5 8 0x13502012e020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10486.length) := [(0xb47c7613beb300,1,17),(0xcf74545e86d48,12,18),(0x19619324bafe8480,12,33),(0x3be4ab643d736dc0,12,47),(0x62f226fd4842fec,12,48),(0x6991fa972c0b6d0,13,35),(0x6f39720af35140,13,46),(0xe074487eb95c28,14,14),(0xa1ad2ed8284f8,14,39),(0x353000a88f5a8c,14,42),(0x68a1c55d235c80,14,43),(0x26b99731e566b0,14,44),(0x89e5f75f56cb80,14,52),(0x19b9639367afc90,15,35),(0x13b9c7caac365fe,15,46),(0x9e4eff679c6900,17,35),(0x1de6ddfa5b74850,17,36),(0x19c251ebfcf968,17,48),(0x451701d0ff4e74,17,49),(0x7171ef2943e274,20,50),(0xc1cf8c95363f4,20,51),(0x16457c638b480,21,42),(0x162d76ac224a00,21,52),(0x30fe7970536a38,22,32),(0x1b1c3afe29d4690,23,35),(0x497a919b8db030,24,32),(0x2617820ef908e90,24,46),(0x4eecbedf3885e0,24,50),(0x1cfdafe2f90e8f2,25,46),(0x99627a51b7ecc50,26,35),(0x311f76c242fb178,26,36),(0xee80874871388,26,49),(0x7e45e92bc6498,27,49),(0xb824cb21e8f098,27,50),(0x6133f1e8fae000,28,36),(0x1370c9fb656000,29,29),(0x37a9ad72ad498,29,32),(0x3d37671b0877b6,29,46),(0x55e275be540c60,29,49),(0x1b0d49881d16b18,31,35),(0x143ae001d00b28f8,31,36),(0x2f281e808f2988,32,32),(0x48c8a650d44498,32,33),(0x10581c8c7b9fd8,32,42),(0xb4eddff21e2934,32,46),(0x29cc0cb9f2afb0,32,48),(0x17b10cd43e7390,32,50),(0x1201613fee5670,32,51),(0x9c683e81376c8d0,33,35),(0x319fdfd2caac44c,33,46),(0x3315e362ca6be0,33,48),(0x3771a8ae55b900,34,49),(0xadfedbc9b02280,34,50),(0xe570847805db80,34,51),(0x12a96f652b4e28,35,38),(0xbbc62f9f1e42d0,35,39),(0x8b9352686f8950,35,40),(0x27377c91390dfc,35,41),(0x5c8e82709e560,36,38),(0x1c8e36028de4d5c,36,39),(0x93f3800455328,36,40),(0x4cc7cdc4d0f45fc,36,44),(0x31759a3265f838,36,47),(0x229f974c97e1c91c,36,48),(0x11c7705c21a2,39,39),(0xa7e5d873154d0,39,49),(0x37adb6f8dc340,39,52),(0x9cfb7aff89e4f6,41,46),(0x4183f2b60dc1e,42,42),(0x92acc8ada55cc,42,50),(0x134f089827f08a,42,51),(0x3771a8ae55b900,43,43),(0xce67730c92a2e07,46,49),(0xc0c5bdebb51b149,46,51),(0x9100b0335367a2,46,52),(0x138533147385630,47,47),(0x3771a8ae55b900,47,52),(0x113769d8d6eeaf0,48,49),(0x183c92871ce5bc,49,50),(0x6d32edd637ae2e,50,50)]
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
theorem conclusion : AffineWireTree.Solves t10486 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10486

namespace W113Vega13.C00.N10488
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10488.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 3 → CachedRows.Data := ![⟨2,0x2f468,0x1001010121000,[.raw 2 0x1f7777f 23 0x12f020a3305320a311e240a2308210220061d040e2313]⟩,⟨2,0x85e1b,0x1001010112000,[.raw 2 0x1f775ff 8 0x12f020134020b04]⟩,⟨2,0x3efbd,0x1021010000011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10488.length) := [(21182,0,0),(43603,0,1),(42222,0,2),(43003,0,3),(43401,0,4),(43085,0,5),(43333,0,6),(42891,0,7),(42749,0,8),(42692,0,9),(42870,0,10),(42939,0,11),(42937,0,12),(0x1e0b63,1,1),(43957,1,2),(43468,1,3),(42182,1,4),(42572,1,5),(42424,1,6),(42998,1,7),(43150,1,8),(43197,1,9),(42795,1,10),(42945,1,11),(43198,1,12),(0x5f864,1,52),(20886,2,2),(42413,2,3),(43679,2,4),(43232,2,5),(43610,2,6),(42928,2,7),(42643,2,8),(42664,2,9),(43049,2,10),(42950,2,11),(42713,2,12),(21523,3,3),(43285,3,4),(42768,3,5),(43377,3,6),(42887,3,7),(42726,3,8),(42762,3,9),(42652,3,10),(42903,3,11),(43083,3,12),(21270,4,4),(42770,4,5),(42409,4,6),(42877,4,7),(43149,4,8),(43036,4,9),(42827,4,10),(42871,4,11),(43024,4,12),(21485,5,5),(42673,5,6),(42926,5,7),(43037,5,8),(43038,5,9),(43044,5,10),(42927,5,11),(42831,5,12),(21316,6,6),(42989,6,7),(43070,6,8),(43077,6,9),(42813,6,10),(42954,6,11),(43128,6,12),(21473,7,7),(42943,7,8),(42970,7,9),(42980,7,10),(42973,7,11),(42940,7,12),(90822,7,39),(21424,8,8),(42867,8,9),(42987,8,10),(42930,8,11),(42838,8,12),(21456,9,9),(43020,9,10),(42937,9,11),(42871,9,12),(0x4e045,9,53),(21575,10,10),(42949,10,11),(42766,10,12),(21475,11,11),(0x360fad,11,12),(0x5d657,11,16),(0x63b86,11,18),(0x1f87d,11,19),(0x433ce,11,25),(14736,11,31),(0x442a4a,11,35),(0x6e6588,11,36),(90629,11,39),(1375,11,42),(0x78be2,11,48),(0x17d65f,11,50),(0x73eea,11,52),(21531,12,12),(0x619c8,12,29),(2374,14,19),(27484,14,29),(0x3d003,14,31),(13857,14,39),(0x58712,14,48),(0x82db8,14,50),(0x66923,14,52),(0x1c30a,14,53),(0x4394b,16,35),(0x7018a,16,36),(0x291e1,17,29),(0x1f271,17,31),(0x1c6a4,17,50),(0x9d9bc,18,36),(0x55390,18,53),(44371,19,29),(0x62544,19,35),(0x57061,19,49),(0x87b86,19,51),(0x483aa,19,53),(0x24ef3,22,36),(84760,22,53),(26165,25,39),(13897,25,42),(0x26afb,25,46),(0x99b73,25,48),(29070,26,53),(0x96bc6,27,36),(2580,27,39),(0x67a02,27,53),(0x42438,28,35),(10617,28,53),(0x5e03f,29,35),(0x3e037,29,46),(0x193b3,29,49),(10739,30,35),(0x18eaf7,31,35),(0x1b8f5b,31,36),(35215,31,46),(0x3d382,31,48),(0xbe7e0,32,35),(0x211f6,32,36),(0x4518b,32,50),(0x114c59,33,35),(0x1034dc,33,36),(0x9fc3d,33,48),(0x235b9,33,52),(5807,35,42),(0xb0a48,35,48),(0x35ddb0,35,52),(0x3562d,36,39),(0x53a197,36,48),(0x70e15f,36,52),(0x28a3a,39,47),(7051,39,49),(38572,39,51),(0x18f9e,42,47),(81890,42,50),(0xa136f,44,53),(0xd9c0d,46,50),(0x4037f4,47,48),(0x23b2bc,47,50),(0x104f80,48,49),(0xfd378,48,51),(0x35007,49,50),(0xac77e,49,52),(3770,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1b09d,![1,-2,-3,1,-2,1,1,4,1,1,-2,0,-3]),(993,![17,16,-6,40,1,-22,16,-1,-8,-8,-28,0,24]),(93,![25,-35,40,14,-27,-10,-23,1,10,10,-2,0,6])]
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
theorem conclusion : AffineWireTree.Solves t10488 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10488

namespace W113Vega13.C00.N10489
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10489
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10489.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x4f3ac,0x1001010121000,[.raw 2 0x1f7777f 23 0x12f020a3305320a311e240a2308210220061d040e2313]⟩,⟨2,0x60779,0x1001010112000,[.raw 2 0x1f775ff 8 0x12f020134020b04]⟩,⟨2,0x2424a,0x100102111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x1e484,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12b02013502]⟩,⟨2,8268,0x1101010112000,[.raw 2 0x17775ff 8 0x12f020b04013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10489.length) := [(3928,0,0),(6156,0,1),(6999,0,2),(6142,0,3),(6612,0,4),(6935,0,5),(7193,0,6),(6622,0,7),(6904,0,8),(7056,0,9),(7188,0,10),(7029,0,11),(6892,0,12),(3974,1,1),(7042,1,2),(8009,1,3),(7324,1,4),(6641,1,5),(6577,1,6),(7140,1,7),(6659,1,8),(6662,1,9),(6571,1,10),(6829,1,11),(7158,1,12),(3934,2,2),(7046,2,3),(7120,2,4),(6897,2,5),(6932,2,6),(6094,2,7),(6919,2,8),(6921,2,9),(6887,2,10),(6912,2,11),(6840,2,12),(0x2194da,2,36),(0x2b5e9,2,39),(4305,3,3),(7107,3,4),(6471,3,5),(6555,3,6),(7368,3,7),(6481,3,8),(6437,3,9),(6470,3,10),(6862,3,11),(7464,3,12),(3473,4,4),(6897,4,5),(6863,4,6),(6941,4,7),(6853,4,8),(6908,4,9),(6820,4,10),(6869,4,11),(6993,4,12),(3543,5,5),(6982,5,6),(6730,5,7),(7094,5,8),(7063,5,9),(7020,5,10),(6917,5,11),(6688,5,12),(3518,6,6),(6743,6,7),(6990,6,8),(6998,6,9),(6979,6,10),(6923,6,11),(6815,6,12),(3903,7,7),(6749,7,8),(6711,7,9),(6739,7,10),(6894,7,11),(7114,7,12),(3548,8,8),(7100,8,9),(7026,8,10),(6907,8,11),(6698,8,12),(3522,9,9),(7024,9,10),(6906,9,11),(6662,9,12),(3551,10,10),(6950,10,11),(6733,10,12),(3465,11,11),(6933,11,12),(0x8a31b,11,14),(0xa4a87,11,16),(30889,11,17),(0xd64ea,11,32),(0x87117,11,33),(0x2e5f1b,11,35),(32746,11,42),(0xdefc4,11,48),(0x1b29ba,11,50),(0x194cc8,11,52),(0x144375,11,53),(3601,12,12),(0x283e2,12,29),(81794,13,48),(71382,14,25),(0xb31ad,14,29),(30457,14,39),(2939,14,42),(0x48288,14,44),(0x229ec,14,47),(0x1d7c9,15,48),(30193,16,25),(0x410dd,16,35),(0x30624,16,36),(0x7729b,17,35),(86160,19,29),(3724,19,52),(0x3995a,20,36),(94275,22,36),(0x57453,25,46),(18609,27,35),(0x6961d,27,36),(0x7d009,28,35),(16248,29,29),(0x3684c,29,32),(0xb2a17,29,35),(0xb6592,29,36),(0x167d72,29,46),(0x29171,29,48),(0x208dd,29,52),(3370,31,39),(0x87c4a,31,46),(0x2044c,31,48),(0x1b072,31,50),(0x44cb1,32,35),(22341,32,50),(0x121139,33,35),(0x327aed,33,36),(0x54393,33,48),(0x2ec6e,34,34),(0x265d85,34,47),(0x3fe4a,34,48),(51570,34,51),(0x79499,34,53),(32922,35,39),(18559,35,42),(0x4a0ff,35,51),(0x55c71f,35,52),(0x793f8,36,39),(98640,36,42),(0x1e756e,36,44),(0x77a65d,36,48),(0x217abc,36,51),(0x2cd055,36,52),(0x40a01,39,47),(6149,39,49),(19151,39,50),(52691,39,51),(35251,40,50),(97520,42,47),(40614,42,49),(73053,42,50),(0xd9972,46,51),(0xa5c23,46,53),(83640,47,47),(0x47e251,47,48),(0x789c3,47,50),(0x2b0d77,48,49),(0x15f8e8,48,51),(51719,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(787,![1,37,-40,3,23,-11,-9,6,-11,-11,3,1,17]),(1798,![40,-17,5,22,-12,-19,11,2,-18,-18,-7,7,30]),(4907,![1,11,40,6,10,0,0,-35,0,0,-1,0,-2]),(736,![24,-30,0,-40,-7,10,10,-16,10,10,12,2,-12]),(272,![40,-10,9,31,-39,-17,-17,0,-17,-17,39,19,9])]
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
theorem conclusion : AffineWireTree.Solves t10489 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10489

namespace W113Vega13.C00.N10495
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10495
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10495.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0x6c240a4f4a9f9afa6ffc48,0x1001000112001,[.raw 2 0x1f7f5fd 19 0x130020538053505330220041f021d020e050f]⟩,⟨2,0x151f00897111b2cad233492,0x1001000111002,[.raw 2 0x1f7f57f 19 0x13002053814240a230221021f041b020e0f0f]⟩,⟨2,0x1b832daf8da3f0f69526ca8,0x1001010200111,[.raw 2 0x1f77fd5 32 0x1320219380f36193432330f2c0a2b022878243c233e20101f181d020d018c1b]⟩,⟨2,0xe2a90ec3008df523c7d0d0,0x2000100111100,[.raw 2 0x3fdf55f 29 0x13502323802c53402c52b012a09296424322301821f141d780e04d815]⟩,⟨2,0x2a85d2dcc62899eae1598da,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13802012a01290128012701261421461f141a01af11]⟩,⟨2,0x73cf0c2d68454aee409d0a,0x1000100211100,[.raw 2 0x1fdfd5f 25 0x1350232387d33022a0329052805ee23461f461d501b02f713]⟩,⟨2,0x4545a1d14a4cc8b4247306,0x1000010121101,[.raw 2 0x1ff775d 34 0xf380a3505300a230221061f020e0a000a110538053505330220021f041d020e050f]⟩,⟨2,0x3f593a0352e2c3014384946,0x2001010110000,[.raw 2 0x3f775ff 29 0x13802233623351e34232c022a1e2408210e20141f02120210080e3719]⟩,⟨2,0x624221ee2b8809f6f23c9a,0x1001010101020,[.raw 2 0x1f7777f 19 0x13302053805320a2404210220021d020e0a0f]⟩,⟨2,0x4e70633191060b7ca0a5e2,0x1021010001011,[.raw 2 0x1f77f75 17 0x12c02053805320a240620021d020e0a0d]⟩,⟨2,0x3498538a797ba6f42fe65e,0x1001001020011,[.raw 2 0x1f7dff5 19 0x13602053805370220021f021d0216020f0a0f]⟩,⟨2,0xdaa869876ae30fe7594aca,0x2001001010011,[.raw 2 0x3f7ddf5 29 0x13602193814351434142c012a14240a220a200e1f021b020f040e1e19]⟩,⟨2,0x7483a35d70fe5180bb8a0c,0x1001002010011,[.raw 2 0x1f7fdf5 19 0x1360223380a300f2d012a01271420181f320f]⟩,⟨2,0x7d0edddc280017be32ca78,0x2001000111001,[.raw 2 0x3f7f57d 21 0x130020538053505330a240220021f021d040e0511]⟩,⟨2,0x122e0e9d33500a809e5d0a,0x2101000111000,[.raw 2 0x377f57f 23 0x1340205380a350a2b14240221021f021b0215020e0f13]⟩,⟨2,0x9d4af83a929eb2795ec72,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x12e020538142428230221021f041b020e0f0f]⟩,⟨2,0xc7428032a5cf13c874c94,0x111011002011,[.raw 2 0x3575ff5 29 0xa3805360a3405330530052c052b0a2304200a1f021d041b0f19013502]⟩,⟨2,0x7447b6563bc37183af8ff4,0x111011200011,[.raw 2 0x3575ff5 25 0x32387d33022a0329052805ee23461f461d501b02f713013502]⟩,⟨2,0x1cf823d3d9d8babb8fbfda,0x10110121100,[.raw 2 0x3dd775f 19 0xa3805350220041f021d0216050d0136020b04]⟩,⟨2,0x260b5fea1502917f6dc088,0x110101012101,[.raw 2 0x35ddddd 19 0x538053505300220041f021d020e050f013302]⟩,⟨2,0xaa15794dc999bbf51784fa,0x110112101100,[.raw 2 0x35d775f 19 0x23380a300f2d012a01271420181f320f013602]⟩,⟨2,0x77c29a6943ccb8aef231bc,0x1101001020011,[.raw 2 0x177dff5 19 0x136020b040a3805350220041f021d0216050d]⟩,⟨2,0x19a38e7cbe7a8c645da646,0x1000210101010,[.raw 2 0x1ff7777 23 0x1330224040538053505300220021f021d021b020e0511]⟩,⟨2,0x475aeaf4ae6d3948d9511a,0x11011020111,[.raw 2 0x3d75fd5 21 0xa38053602210220021f021b0216050f0134022404]⟩,⟨2,0x31205eaed7f7adcd1cf9cc,0x111101020010,[.raw 2 0x355dff7 34 0x538053505330220021f041d020e050f0f380a3505300a230221061f020e0a000a11]⟩,⟨2,0x1736634d86c44ab674f3480,0x1100100121000,[.raw 2 0x17df77f 21 0x1340224040a38053602210220021f021b0216050f]⟩,⟨2,0x3be1654eef13715cde2f8c,0x110011020111,[.raw 2 0x35f5fd5 19 0x19380a2414230a21041f021b040e0f0f012e02]⟩,⟨2,0x32360f4379697ec4d553d2,0x110121010001,[.raw 2 0x35dddfd 21 0xa3805300a240220041f021d020e050f0133020204]⟩,⟨2,0xf275ec6fca1018dc5ebcdc,0x1011020001011,[.raw 2 0x1d7ff75 21 0x12c020a380536053405320a240420041f021b0511]⟩,⟨2,0x3758a4a267b75592ff78ea,0x100121011100,[.raw 2 0x37ddd5f 21 0xa380536053505340220061f021b050f012b022204]⟩,⟨2,0x4e4f4bd1c7ff469fd18004,0x1010120001011,[.raw 2 0x1ddff75 21 0x12c0224040a380536053405320420041f021b050f]⟩,⟨2,0x2dd85dbf79077aa6e67b24,0x111201010101,[.raw 2 0x357dddd 23 0x538053505300220021f021d021b020e05110133022404]⟩,⟨2,0x2a4f658a57972e371b7ffc,0x1111000121000,[.raw 2 0x157f77f 21 0x134020a040a380536053505320220061f021d050f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10495.length) := [(0x160c39dbb052de50b5dcd60,13,14),(0x4508df2b68fff0908ac04,13,39),(0x1794f61fe920e4cd9899c70,14,14),(0x8fb85b6bf6e545d82a49a0,14,16),(0xaa4960ccdc75c639f63bb4,14,22),(0x972f066eb516a347e34238,14,33),(0xffc5e56d9d634093edcc70,16,16),(0x1cb400a63e155417aa716ac,16,22),(0x785ff50cec562cbc77102c,17,19),(0x1cad0a4bb7462c7a1a5eb4,19,29),(0x5f717ca1338469d6a980530,19,54),(0x22e872d6834b693bedafcc,20,42),(0xe3538f035a447b7396bda4,21,21),(0x605342d989d2ebd77a383a,21,54),(0x12d231d591f4032f29e87d8,22,23),(0x1c687e949c0a2eac2a2333c,22,25),(0x15db95c59607060651f046,22,42),(0x77e28d3cddf6bde26f4a48,23,52),(0x260c87ac53632c829ad0be,23,56),(0xc4bd77d59734bcd246c924,24,24),(0x33adc88bf18056a24e29d6,24,42),(0x49f5e59baaaa15152405f6,25,39),(0x3897265e88e41e803e99798,26,48),(0xfd9c751590a77d76055eb4,26,52),(0x189289b2ae4284b00136ade,26,53),(0xa264dba3faa3ad2d80c000,27,30),(0x5a9f4152afde9c95b5598c,27,41),(0x10dfc66f8eda801ca8e806,27,42),(0xdbbe5855201d480ad95922,28,53),(0x4216e993470e18c8de4778,29,32),(0x5ea55160a441e136def540,29,33),(0x2efee5724a5c3c3a83681e,29,38),(0x1e4aeab36813a200302524,29,41),(0x526fcc16aa0427726bdd62,29,42),(0x1bc826e2b9aed9ce74c9f6,30,39),(0x29c9d84a580042ca924068,31,39),(0x6e43e2c70e0c41e8f1bc00,31,40),(0x9c870cb6c4523831623aa0,31,42),(0x9fc8634030226758196c42,32,38),(0x550bcc274f864611b327ae,32,41),(0x1a612b058d5631b5d918ae,33,39),(0x777f7b3c51081d5e6d8ee,33,42),(0x18ea453e9dc846a6790de,34,38),(0x36ed4385f979fbafbed6a4,35,39),(0x49aa67b78f933549b72884,35,40),(0xe8685b679ee8acc0f5aaa6,36,38),(0x100d5b2cf4ebede49cc908c,38,48),(0xc56e1bf1d3d7531b900cee,38,51),(0x23c396bcdf4380a5edb9a2,38,53),(0x1a0cea2382504cd5ed5b0b,39,55),(0x3b07ec095da940111c5517,39,56),(0x7ddcecc1a3f2dc9112661a,40,56),(0x177ca6e5268db37a94dec29,41,48),(0x3c3879aef963962bcd288,41,53),(0xb3fd050f56266c542d2055,41,54),(0x6387d2e8b62667563cdab1,41,56),(0x4e6202ed5d0f1e80203081,42,49),(0x832377f50ac9db01469276,42,55),(0xaf3ed1736db02c5ef3f648,42,56)]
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
theorem conclusion : AffineWireTree.Solves t10495 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10495

namespace W113Vega13.C00.N10496
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10496.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x38f37cd05f8639dfb679de,0x1001010112000,[.raw 2 0x1f775ff 6 0x12f02013802]⟩,⟨2,0x4460fcada7111a1f02a7a6,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13502012b020b04]⟩,⟨2,0x1fece6a31b94ccd64ba66a,0x1001001020011,[.raw 2 0x1f7dff5 8 0x136020137020a04]⟩,⟨2,0x1740e6f8d224ccc03225c4,0x2100100111000,[.raw 2 0x37df57f 10 0x134022404012b020204]⟩,⟨2,0xc9de7d37017310b0ce512,0x110101002111,[.raw 2 0x35ddfd5 6 0x13802012f02]⟩,⟨2,0x4cd1670fd6f0709001ea2,0x1011021000011,[.raw 2 0x1d7dff5 6 0x12b02013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10496.length) := [(0x3b9817ca2f1009839e53f0,13,44),(0x7b53a2387f75763ae70ed8,13,52),(0xbccbd5020adbac1e41670,14,14),(0x2554e3dcae7725ec2d614,14,31),(0xa54b16eaf23d5be55e8220,14,35),(0x1908e51e4f6e0ef538964a,14,43),(0x4520a58f9182a60c1ec92,14,44),(0x12b6029784abad391d80ac,14,51),(0x38e45625a632cdd880878,15,31),(0x5baccc358ab7d8c97cd96,15,44),(0x23f0f9882eb3e6e4cb393e,15,48),(0xed612f62449282e2553bc,16,31),(0x189344b5630616ee15b238,16,33),(0x368c38d3b84f1215a73a84,16,36),(0x28098a578b8a93d04d6736,16,53),(0x11e71f988cf8bf5fd3072,16,56),(0x254b3080f9802ae290f8,17,29),(0x4e7dd7fe4d7fe9dc9ae30,18,31),(0x8f6a2639a8387a2345e98,18,49),(0x5d3af6b5d555ee3b0fd18,19,33),(0x15e2a23a63d6ba931f367a,19,53),(0xcc250d8cba1540fc6a4ee,19,54),(0xad721a83465e74aaa55ec,20,32),(0x1132bea4b5bafbe063281c,21,21),(0x10ff6bed3c9661ea2604ac,21,25),(0x4a3b9827aeeeb3f93a1c,21,32),(0x35b996496ab1600a60900,21,35),(0x4945a64054648a1002d88e,21,43),(0xae56a0fadbedb139dd784,22,32),(0x1c8335d4c0f44971c4bbd8,23,32),(0x24fa3b384899a338bce508,23,34),(0x383764c73c0e5c5262e78,24,32),(0x6a6be86df90f0b88bcbe3e,24,46),(0x5c4dd9534888429c42b4,25,28),(0x347c0d67058fac2f41ab64,25,29),(0x2757a44ad676d55ba463c0,25,31),(0x3fd83e994f29fbc8e5f1fa,25,51),(0x27fb588732760d0a5d4428,25,56),(0x4b79d768f71b62bde179d0,26,36),(0x7168157fa2e84abecddc16,26,48),(0x352ef3aa1b9b49c38e5506,26,51),(0x24d7914b8625daa25f81c,27,38),(0x139d242c6ad33a8e4a1bc,27,40),(0x206ab75087560bceac629c,27,47),(0x9300528d8e3dcb9490bd8,27,55),(0xb98eba6e00e95a4c57984,28,49),(0x326b4a17bfd9abcfe41d12,28,53),(0x69a9454efd79fe207f2a0,28,55),(0xb8f27ef7294470ffe2068,29,32),(0xb221c843819e50733474,29,38),(0x2da4441b2f63a26155e02,29,41),(0x10e45ca9a7d8710b3ce766,29,53),(0x2a67e969400187adabc074,30,54),(0x8a91c62eb61cf77206a4c,31,31),(0x21de667e7f577fefcab0a,31,40),(0x6dd4735bd76225b5e718,31,42),(0x7d9ff20cd4c3f01ca0fd4,32,33),(0x362830b8d6731eaebe48e,32,40),(0x3b25e058e285545ab5d04,32,41),(0x87a40c544e47b170c8f8f4,33,35),(0x3b35b50d02a4022b749df0,33,36),(0x68ce570ad9c726fe380dba,33,56),(0x6e9ab24ef0e93ad1fe470,34,38),(0x997c721a0f6cec38e73b8,34,39),(0x4b93b73a1d593479d360e,34,42),(0xa5a9da1c61f7d978df1aa,35,39),(0xab7bed158b0233a5476b8,35,40),(0xffa57df3c30ec03710,36,41),(0x81ff270d834b61e9c164a,36,42),(0x240573ddd8ef7fefc19a5,38,47),(0x43a6993edee4181d962f2,38,51),(0x20e5b010c41cfba4c2f36,39,49),(0x5d21b25cd805e2a2c0da,39,50),(0x31b269b83bd68c0104a92,39,55),(0x1356dc7ef2a4ddeb3f76b,40,43),(0x3e286fe0d065c4e2f57aa,40,44),(0x1c4b03e4f8d166b8d33e,40,47),(0x86f832fc43276e691a473,40,55),(0xf0faa2dc704fe76454d63,41,48),(0x12947efa319c3b7c66e8b,41,53),(0x4f5ac660cc95d56588e7d,41,54),(0x5c736ebb639fea1b15fab,42,44),(0x532e89b0c160ae266bd75,42,49),(0x1048290615084764823313,42,55),(0x1b086e19ddbf5282a5f8ad,46,55)]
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
theorem conclusion : AffineWireTree.Solves t10496 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10496

namespace W113Vega13.C00.N10497
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10497
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10497.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1bcc147ab26f7b237dfa,0x1002010111000,[.raw 2 0x1ff757f 21 0x12f0205370535053405320220021f021d041b0a11]⟩,⟨2,0x137dd9bafc5fda922d52,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13502012b020b04]⟩,⟨2,0x35f1a7855d1c248202c,0x2001010111000,[.raw 2 0x3f7757f 23 0x12f020f370a3505321e2402210220021b040e1e0b1413]⟩,⟨2,0x36dd7b9b2d12a046eb4,0x1000200111100,[.raw 2 0x1fff55f 21 0x13502053705340a2f14240a23021f021d061b0a11]⟩,⟨2,0xb2ecd205a3f761be004,0x1000210111000,[.raw 2 0x1ff757f 23 0x12f02240405370535053405320220021f021d041b0a11]⟩,⟨2,0x8811773f8d587b054e0,0x1000100211100,[.raw 2 0x1fdfd5f 21 0x13502053705340a2f14241e23021f021d061b0a11]⟩,⟨2,0x134a6a508e6931d882f4,0x1001010200111,[.raw 2 0x1f77fd5 23 0x13202053705340a2f14240a230420021f021d021b0a13]⟩,⟨2,0x4cfc22bc69e34820b8,0x2100100111000,[.raw 2 0x37df57f 10 0x134022404012b020204]⟩,⟨2,0x14ef13b0283f0c74794,0x1000110211000,[.raw 2 0x1fd7d7f 23 0x12f022404053705340a320a230420021f021d021b0a11]⟩,⟨2,0x60a53f66a8579274098,0x110101211000,[.raw 2 0x35ddd7f 23 0x53705340a2f14240a230420021f021d021b0a13013202]⟩,⟨2,0x779fcf1dd331757ee4,0x110101002111,[.raw 2 0x35ddfd5 19 0x5370535053405320220061f021d0a0f012f02]⟩,⟨2,0x3067cb675d82314fb60,0x112101000111,[.raw 2 0x35ddfd5 21 0x5370535053405320220021f021d041b0a11012f02]⟩,⟨2,0x70e9b783c8dddb84be4,0x111011200011,[.raw 2 0x3575ff5 21 0x53705340a2f14241e23021f021d061b0a11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10497.length) := [(0x738390c69be51b9912a,0,41),(0x81696314fc36aac374,2,39),(0x43dc7d25240dbea70be,4,39),(0xd6b2cad719d48d86fae,7,39),(0x36ad45602872e3dcc00,13,13),(0xdd33e42f8d54ef8b14,13,14),(0xabbd80cc94bfb97ee4,13,22),(0x21acefff5bc7e93fab4,13,25),(0x1ee787642976d4b5bf9c,13,31),(0x4b3ca156db0432a9c234,13,35),(0x3fe165f68a1dd25dec2c,13,52),(0x3b0d76fe22306d742516,13,55),(0x238e20cb45cdf8888d4,14,25),(0x2914fd994fa2cba06e2c,14,35),(0xb6ed7ff810a39a82670,14,51),(0x43779a6eeb50a2bbd94,15,16),(0x535f503a9cd82d56ac4,15,31),(0x996c832d17e6c4f07c,15,48),(0xcf382ed29fe195e46cc,15,52),(0xf070f1ae8052f623818,15,55),(0xa03365f2b3dc63ed808,16,26),(0x12b5479de0176751127c,16,33),(0x528e27f63f9a4e37826,16,45),(0xdbc74a073e01a51610,17,36),(0x180ecadae117068a398,17,52),(0x4399e3f12ebf530226c,17,53),(0xb55ed0e117b6787938,18,25),(0x5e62085943717f0f9c8,18,32),(0x68dce28f66e55f2205c,18,49),(0x354275976e7cbddd4c8,19,25),(0x107fbe289ce59991810,19,29),(0x5b545d7043950f2cdc,19,33),(0xb38a0b2b315cc3cd3f0,22,31),(0xdd80b50dde4905f1088,24,29),(0x34af6dc1ec4e81832758,24,51),(0x898178161d6090bb4ac,25,26),(0x682e21b4e1ae31ab058,25,29),(0x113d32095518bed66504,25,33),(0x14a27f8b30c35f451cf2,25,44),(0x6f63745e8ac1300c50e,25,52),(0x29d69599abc928504c0,26,31),(0x31d443961372a1e0093c,26,36),(0x2e1592d5d2ae2269bdc0,26,48),(0x91fca95ace95e42f93c,26,51),(0x5fe62f1a69e988f68f4,26,54),(0x6aa4fa07637a8b0321c,27,29),(0x29fa34ef10a478342fe,27,42),(0x3011867280bb0143c48,28,36),(0x12f1521af06a17025368,29,29),(0x17d0488ac554b6ea2ca8,29,32),(0x14e95720e77c3e2510,29,41),(0xcf0c9f8716266a7f5e,29,42),(0x491117b18702b655b00,31,31),(0x228cf7b925e4f5f98de,31,40),(0x3210197d166ae96957a,32,38),(0x180a1be751723c2de2,32,39),(0x3e49fefe42aefaf3fa,32,40),(0xa5b63e2aa10d7153f4,32,42),(0x22ec67449f567dab1ac,32,46),(0xb98bc178a1036406698,32,55),(0x1915b2a7690673ee3066,33,52),(0xd3eec3bfae5b6ac62d6,35,39),(0x5f3ae81a62f1174c61e,35,40),(0x1129a2d20c15b48bd8c,35,42),(0x161def3d45ef9fe5a8b4,36,38),(0xa7f7623cbc3df22a3c,36,40),(0x221dcb8a5cd68dd09ca,36,42),(0x2314b7d093224ed80ef,38,47),(0x3eb459608296019de83,38,52),(0x41f219c939ef21c871,38,54),(0x4626c2cd73745808975,38,55),(0x12bde773c3d99155c0d,39,49),(0x827d834b4230ae7a414,40,47),(0x397c5391b41d9017208,41,48),(0x174f71fbd740675aad9,41,50),(0x43a0f6a18a27a990ba,41,54),(0x27ecf229159862f11cc,42,49),(0x106283666813d6dd50e6,49,55)]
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
theorem conclusion : AffineWireTree.Solves t10497 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10497

namespace W113Vega13.C00.N10499
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10499
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10499.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xf50bbad7adaf199d76a0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13502012b020b04]⟩,⟨2,0x1cc1e91264988b075ec4,0x2100100111000,[.raw 2 0x37df57f 10 0x134022404012b020204]⟩,⟨2,0x44e712238a46df85c282,0x1001000112001,[.raw 2 0x1f7f5fd 24 0x1300203c23704290b2702de2428216e1f461d6e1805d511]⟩,⟨2,0x39ddc6c384d5a5c39d20,0x1001010200111,[.raw 2 0x1f77fd5 34 0x132027d37323401af334b30322f322b0129092804a62401c82301d2206e1d04bf19]⟩,⟨2,0x37d937a75e75e781d3a4,0x1001010100121,[.raw 2 0x1f777dd 32 0x13202783755351e341e330530052f192c052b01280182240c203c1d0a19781b]⟩,⟨2,0x208e739599bf0f96c268,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013502]⟩,⟨2,0xc8276690c775f468330,0x1000100112001,[.raw 2 0x1fdf5fd 10 0x1300224040137020904]⟩,⟨2,0xd808025d27c43d28f82,0x110101211000,[.raw 2 0x35ddd7f 34 0x7d37323401af334b30322f322b0129092804a62401c82301d2206e1d04bf19013202]⟩,⟨2,0xd384e171056a3a9f1e6,0x110101011020,[.raw 2 0x35ddd7f 32 0x783755351e341e330530052f192c052b01280182240c203c1d0a19781b013202]⟩,⟨2,0xf7563fc8172eed22a22,0x110111002110,[.raw 2 0x35d5fd7 24 0x3c23704290b2702de2428216e1f461d6e1805d511013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10499.length) := [(0x545ed4f4d2776bf43da,2,39),(0x23dea15e968d77b91e80,4,41),(0x77d5e8596e9495d9e4,10,40),(0x22bb84f5db9b315d80e4,13,13),(0x9400acbcf1c41e01540,13,33),(0x58c8392785559b11916,13,40),(0x1297eea97df4c9955cf94,13,48),(0x21f6a64b970975e246e30,13,55),(0x563f8544ae1c53b2ac14,14,14),(0x20687c56483829a7ee348,14,35),(0xb2362a80b64744ebae8,14,43),(0xe8a0ef9ed3376c47af42,14,48),(0xdea6a376909356c3a3b0,14,51),(0x311f0dbd459e9e78bba6,14,52),(0x34a1db97acb51fe4ad5c,15,31),(0x17ba4ab988626ce072ac,15,36),(0x12d314d254235f0532c,15,40),(0x99a57cea25eb8ebc584,16,33),(0xbfb2cf75f3f6185b47c,16,53),(0x12a6fa3250d592a976a,17,52),(0x36d8a8255421e89c265c,18,29),(0x2572d89bf28e6ed4174,18,52),(0x11baffc0127ef4a7b02c,19,33),(0x2af9b2ed7cd21a7e77cc,19,52),(0x65492122cac97f94939a,19,53),(0x2bae1dde4c7656441e4,20,24),(0x1297b9a426d0243c2044,21,25),(0x5c4ec49d5c281de1ba6e,21,43),(0x2d850c9871b5a749a4a,21,47),(0x91006072833cedd1210,23,29),(0xaf7a57f0305bf6d001c,24,28),(0x3847391d5c340d082190,24,30),(0x15f2ec554a3104160d40,24,32),(0xddef4c181f27fb589dcc,24,46),(0x202e2551607f2ac08eb4,25,27),(0x18224a098a5e0f8db064,25,55),(0x20572bc9ca02bffb58e4,26,29),(0x21666940dd05c6f5cd818,26,36),(0x3528a9e4fce09a8d2246,26,44),(0x25a6a765c0dc103824ae,26,46),(0x62bf235a26e84de705c6,26,48),(0x1612c85ceb3a3bb2cb866,26,51),(0x7fbe35292c80ac0eb8ac,26,53),(0x23d4833a878b45f1cc4c,27,43),(0x1b6da37bbf27fc3687a2,27,51),(0x24517591f5b5909d5054,27,53),(0x4fd414bedb53042f434,28,29),(0xcf6a5ddfe6a6199a4c1e,28,47),(0x957bffeaee8ebb75d84,29,32),(0xe8f7c04ef11f5c2f2bc,29,33),(0x62ee633609ce2713adc,29,40),(0x9334469e91285eb0556,29,41),(0x35cd3fc7fc9bcc22c0e4,31,33),(0x7472744f6fe6883a62ac,31,53),(0x15cee24cf60d1495792e,32,39),(0x17c7bab3a81b9f78744,32,40),(0x3653198821edf3b7b9b0,32,43),(0x5307d9193767016d843a,32,51),(0x12d70e826438ec2100d0,33,36),(0x3a5ac31885ef5880e1a,33,52),(0x212115d6e125d4619fe0,35,38),(0xd140a54af8ba7579470,35,40),(0xcdad92c4cc4fc5deefe,35,42),(0x5b538baf5aa680df8692,36,38),(0x2902084a3380c781472,38,47),(0x5f5f795ce613a894bc4,38,48),(0x26171eb4b6eeda86651,38,55),(0x11fd21e9cfff0dc6b3ed,39,55),(0x2018eb66b6683fc6a69,40,47),(0x1eceeebb2ed16d96487b,40,48),(0xc325759d38979ce1b9b,40,49),(0x223f7950f6cd7ea6027,40,54),(0x62c6ca22d6edee67277,41,47),(0xcee02fd9e59f0a94c4e,41,49),(0xaf8a22ead9748c19e25,41,53),(0xbf280367d4ab536efac,41,55),(0x79d57c7b45fce7e310e,42,47),(0xfdf294b13291b61ba6f,42,50),(0x127df745a7477934881d5,49,51),(0xc7ead9a90799cb004d6,52,52)]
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
theorem conclusion : AffineWireTree.Solves t10499 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10499

namespace W113Vega13.C00.N10502
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10502
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10502.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2f2821192720c33bbe,0x2000100111100,[.raw 2 0x3fdf55f 27 0x1350205390f3405330f2b052514240a23061f041d080e020d2317]⟩,⟨2,0xb1c35b31097dbb480,0x1000200111100,[.raw 2 0x1fff55f 17 0x13502053905330525041f041d021b0f0d]⟩,⟨2,0x8533ff5e489255798,0x1000100211100,[.raw 2 0x1fdfd5f 19 0x135020539053305251e23041f041d021b0f0f]⟩,⟨2,0x110ca7e81f2279c5e,0x2100100111000,[.raw 2 0x37df57f 10 0x134022404012b020204]⟩,⟨2,0x14f0e7f2a35594dd50,0x1001010200111,[.raw 2 0x1f77fd5 21 0x13202053905340533052b0a240620021f021d0a11]⟩,⟨2,0x42aadac70bcf3c388,0x2111011000011,[.raw 2 0x3575ff5 27 0x5390f3405330f2b052514240a23061f041d080e020d2317013502]⟩,⟨2,0x456802ec0a81b860a,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13802013602]⟩,⟨2,0x43f6159326f1dd70c,0x110101211000,[.raw 2 0x35ddd7f 21 0x53905340533052b0a240620021f021d0a11013202]⟩,⟨2,0x13e59bc699e02f1068,0x1001010201010,[.raw 2 0x1f77f77 25 0x133020f390a370a3214240a2302210e20041f041d060e1915]⟩,⟨2,0x137b5fcbc7066db50,0x111011200011,[.raw 2 0x3575ff5 19 0x539053305251e23041f041d021b0f0f013502]⟩,⟨2,0x171071e357488363c,0x110101210101,[.raw 2 0x35ddddd 25 0xf390a370a3214240a2302210e20041f041d060e1915013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10502.length) := [(0x103684df15b38908,2,18),(0x2a06d1ea80144cf64,2,40),(0x82521acc4ea0ef272,2,42),(0xac8950e5ea557f1f0,13,13),(0x58b9407187b1a1ed0,13,14),(0x160b45913862333578,13,44),(0x234ccc964f4e7bb8d8,13,52),(0x4b9745353308d7378,13,56),(0x163de9e7c1a63c0040,14,14),(0xc3af01acb3f2c1bc0,14,25),(0x13395a066b4b54deb4,14,31),(0x50084770d4ddf3c88,14,33),(0xdf191dfc5eacee2334,14,35),(0xf0786aed74fcf9a96,14,44),(0x3217efd5502d245ebe,14,48),(0x19d4c80712dab37676,14,51),(0x5bb62ab6c1f1c1b14,15,31),(0xdebc8327556fc9ff8,17,53),(0x37846f6d371a4cf24,18,33),(0x14e772417047fa9da,18,49),(0x9251a63ab1124398,19,29),(0x2469b2fb4b974e43e,19,49),(0x333cbc9531e34c032,19,52),(0x68def10989e98844,21,31),(0x22028af369c914da4,21,43),(0x7d546c4d0490cb9e2,21,47),(0xb979d4fa6fedb508,21,56),(0x23a8edf45c9094214,22,31),(0x18fbf825c5389dedf8,22,36),(0x3951253cbbdf48e18,22,51),(0x5a29254c255ff9fa,22,56),(0xfcb20e099fc426b8,23,32),(0x2dfba7b566f084ad4,24,29),(0x44d92600bd7c8354,24,42),(0x136e0cbe18f0ef4ffc,24,55),(0x40a989d0e22b712bc,25,27),(0xf672f12cd88353708,25,29),(0x22028cf0c88e71130,25,44),(0x182ad2de1bf6d0a95c,25,56),(0x16344876d299db6300,26,31),(0xc8cf170e2b48718118,26,36),(0x4f9cb533d956613dc,26,43),(0x1ad496ee9bb95c737a,26,48),(0x807b2bba7c22a984ce,26,51),(0x1944fdc49073dae534,26,55),(0x52f9fd20e4123ea60,27,27),(0xcd28fab9f2aec8234,27,29),(0xb6a27103f0dc7899c,27,30),(0xc327d91fcdeb03244,27,31),(0x900dbcd4bf79180c,27,42),(0x12cac50273df4384c2,27,51),(0x2270ed991e9825fae6,27,55),(0x3b6abbdc4ec0060624,28,57),(0x4363be873c3a6fc6c,29,29),(0xc2559550216680f04,29,30),(0x102a2375d69e717eb8,29,51),(0x597dfd93101733d8,31,31),(0x20c210558a79ed8a2,31,38),(0x5f493ace5de7835a,31,40),(0x65f5cfbbf612cdea,32,38),(0x3298c17a124c4e8be,32,39),(0x540e3acd34ada7b32,32,40),(0x4f9cb533d956613dc,32,43),(0x6f7fc070e0747c54a,32,46),(0x359b47dcfe32c7710,32,53),(0x15b315bb03e7664890,32,56),(0x35df8b85e91d3afa2,33,40),(0x5c862371b24b9f14e,33,52),(0x1db8db38cbcbf539e,35,39),(0x3c6301ff05f1c3b3a,35,40),(0x5425ba17efeaa5bdd,38,51),(0x1d0861dbe8e561e1e,38,53),(0x184622e68b2144421,39,57),(0x2a2caadfc8c8fc392,40,47),(0x54dee5a19de953637,40,57),(0x81c0a0bc5cd69c991,41,47),(0xb23ba7fb0672fa96,42,48),(0x43b58360011b637f6,42,53),(0x16bd4e93f4e5b4c31,42,54),(0x1ac5981b46f58b6823,49,51)]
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
theorem conclusion : AffineWireTree.Solves t10502 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10502

namespace W113Vega13.C00.N10503
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10503
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10503.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x172c2f04dd5ad1da499ca,0x1001010112000,[.raw 2 0x1f775ff 19 0x12f020f390a3705300a230221061f020e140f]⟩,⟨2,0x27a639c5a4fa04c363b8a,0x1002010111000,[.raw 2 0x1ff757f 21 0x12f020a390537053205300220021d041b020e0f11]⟩,⟨2,0x77c019204aa09258c4882,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13502012b020b04]⟩,⟨2,0x135e4412764b4407c7d6,0x1000210111000,[.raw 2 0x1ff757f 23 0x12f0224040a390537053205300220021d041b020e0f11]⟩,⟨2,0x3f8ab4e45bec0e35b3954,0x1001010110021,[.raw 2 0x1f775fd 8 0x138022204013902]⟩,⟨2,0xad41d304d83a8a5e7b80,0x2100100111000,[.raw 2 0x37df57f 10 0x134022404012b020204]⟩,⟨2,0x1b5981166340086662246,0x1001000112001,[.raw 2 0x1f7f5fd 10 0x1300201390138013606]⟩,⟨2,0x171f7234b3964418a825e,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13802013602]⟩,⟨2,0x11a597828a1134cfaa184,0x110110201100,[.raw 2 0x35d7f5f 21 0x136020a390537053505300a23021d0619020e0f11]⟩,⟨2,0xa84e3847f41ec9dedb6a,0x1001011010021,[.raw 2 0x1f75dfd 8 0x138020139022204]⟩,⟨2,0xaf2b0577709ccbea6278,0x1001210110001,[.raw 2 0x1f775fd 10 0x1380137013606013902]⟩,⟨2,0xbfb7801906ab4580f860,0x110101002111,[.raw 2 0x35ddfd5 19 0xf390a3705300a230221061f020e140f012f02]⟩,⟨2,0xd909f8ccbf0a829a7bb8,0x110101001120,[.raw 2 0x35ddf5f 8 0x139020138022204]⟩,⟨2,0x10e4257f1e18b345a2d96,0x110100101120,[.raw 2 0x35df75f 8 0x139022204013802]⟩,⟨2,0x1b4551ccc9a5a2b6889e,0x111201000111,[.raw 2 0x357dfd5 23 0xa390537053205300220021d041b020e0f11012f022404]⟩,⟨2,0xfb819499dbcff36e3d36,0x1001201010011,[.raw 2 0x1f7ddf5 10 0x1390138013706013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10503.length) := [(0x122eec011d1bad0bb3802,2,42),(0x2ad597600efb28aaba840,13,13),(0x2dd6ac9078e6494449470,13,14),(0xf26bf0410b855e046e0ae,13,48),(0x7b0c8ff13ce26e7c2cd4,13,52),(0x1c10ce9c7ad577e6c8dac,14,14),(0x1cb01d20875b01b56ee80,14,28),(0xea20b4a5cf184078e320,14,33),(0x16e2df3ba044a39327e18,15,16),(0x125cf92b7ae5840f483f0,15,44),(0xabd3923f3010cf413280,16,31),(0x871343d34a3c4defd988,17,29),(0x580ae811153e61325008,17,52),(0x221d55d12021695179e5c,18,33),(0xef3e47c050c6468b435c,19,29),(0x15586058ce2eba4f0ae38,19,52),(0x41fab764d6a0c11f1ef86,19,53),(0x1f70df8be34ff9d52c472,20,53),(0xb6e43de681d4230147ec,21,25),(0x10ecbfa709854196a0d3c,21,29),(0x1b4b8317a40faadb56b40,21,43),(0x10a25e59561efef944e62,21,56),(0x55bc216f29e226d2b41c,23,32),(0x4cc3fd3b374c2d8849778,24,32),(0x7d31ddbefe73e6b3d25c,24,34),(0x10a60c03e6d05d9afad8,24,42),(0x10bc626b5f73b726867f5e,24,55),(0x334ed087dd14e6375fb4c,25,25),(0x1f1968d9e2603cac40974,25,29),(0x171b95230a3f22e7d2e0,26,42),(0x2f217fc31d43ad73d3a44,26,44),(0x12811417f0cf1f9cce5ac8,26,48),(0x3a91dfe00c8bf5dd27e0,26,52),(0x21a0cd885b02cb36e6b4,27,40),(0x1d491fbd0194e5ba6d80,27,42),(0xe3b47cea172656edbbb8,27,48),(0x5cebbc5ff5f18cc74a966,28,53),(0x14d61331a2d8c4f5702dc,28,56),(0x141caba6aa1a17fac002c,29,29),(0x45443b65487fefaefc180,29,32),(0x39b7bff9ca7c2d157a7e,29,41),(0xa3d6bfd3fc1f15376f4c,29,55),(0x101b939b177d325c01130,30,51),(0x9388dca1daa9dffe1e8a,31,39),(0x55b2c97fcaeb7b029ce,31,40),(0x2780f88f243cb92bc136,32,39),(0x4f5f3962d669b49a0b1e,32,40),(0x4a601dfb78d7d9b30964,32,41),(0xc8ff27d1e88b32a7430,32,42),(0x243d1871e66082ecd8cce,32,43),(0x5303b108768ef8772104,33,33),(0x27af562667450009ca2c0,33,43),(0x19fc3addbfa65208df07c,33,44),(0xb9fa999901de746e6d34e,33,53),(0x1e3f26bb23051020b0922,33,55),(0xf234423665d7f7d02ada,35,38),(0x9c6e427aaf842884e3d2,35,39),(0x454fe98745aa4af9b39e,35,41),(0x486b9d5226affa249b80,36,38),(0x3cbef4ff9f2fac85ca80,36,39),(0x145ff2ed3f16e8607bc3,38,44),(0x1411ef10d3fee7c329a33,38,48),(0xe3fc6525b9e994fa2dfc,38,51),(0x839814e56ea49a1ccb09,39,47),(0x147855ea1f83fbdf64bf4,39,49),(0x4805b77d01b0dc805e33,39,53),(0x2e9ea92d3672fcb16e82,39,54),(0x2ee98c2b4b86322e0b4d,40,49),(0xab80ab37ef46c6205b1e,40,54),(0x1ce952361b519d7a707ed,41,48),(0x3e8d43bf83c94d269cab,41,49),(0x1cc39e26d124834f9a6b,41,53),(0xfec1a68d1e7277284d74,42,49),(0x4b6ec0611b3e025d22bc,42,54)]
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
theorem conclusion : AffineWireTree.Solves t10503 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10503

namespace W113Vega13.C00.N10504
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10504.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x60978c2b38eaa322e306,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13502012b020b04]⟩,⟨2,0x20b22142af2ba43088aa,0x120100111100,[.raw 2 0x37df55f 8 0x138020404012b02]⟩,⟨2,0x1c2888b49879cb150b08,0x1000100211100,[.raw 2 0x1fdfd5f 23 0x13502053805360534052b0a23021f021d021b04190a13]⟩,⟨2,0x846c987ade3de18e47b4,0x1001010211000,[.raw 2 0x1f77d7f 21 0x12f020f3805320a240221021d0419020e0a060a11]⟩,⟨2,0x3aa82158d8da9de390c4,0x1001010200111,[.raw 2 0x1f77fd5 23 0x1320205380534052f052b0a240420021f021d02190a13]⟩,⟨2,0x3b9534b89b5293ccd82a,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020138020404]⟩,⟨2,0x32ed55da9fb483d6c3a6,0x110100201100,[.raw 2 0x35dff5f 22 0x13802012a01290128012701261421141a461901af11]⟩,⟨2,0x5f2d7d0e6aa407100da,0x110101211000,[.raw 2 0x35ddd7f 23 0x5380534052f052b0a240420021f021d02190a13013202]⟩,⟨2,0xd6cb3b0b809fe3308c6,0x120100101100,[.raw 2 0x37df75f 8 0x13802012b020404]⟩,⟨2,0xf1abd6fc4fffb2f16bc,0x110101200111,[.raw 2 0x35ddfd5 21 0xf3805320a240221021d0419020e0a060a11012f02]⟩,⟨2,0xa894c22e860a73d7c76,0x111011200011,[.raw 2 0x3575ff5 23 0x53805360534052b0a23021f021d021b04190a13013502]⟩,⟨2,0x25d22a3cc4d4fd0a438,0x2010111000111,[.raw 2 0x3dd5fd5 10 0x12b0224020206013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10504.length) := [(0x3aaaa40b176e64149550,2,39),(0x283576db2d9a9d36b18,6,38),(0x260f4b201775438863bc,13,14),(0x5e7398421f56942380d2,13,44),(0x1909807ff7db6a9962c6,13,48),(0x5a4a371ec427ab1adb8c,13,52),(0x2b454b822a6c47fae878,14,14),(0x3d7f33f5e487c4f7a50,14,18),(0x14638b6277c7e53ae78,14,33),(0x7db7b27734bb53b5cbb8,14,44),(0x84752cb254671f7b6728,14,52),(0x176b96de73863de054a0,15,31),(0x39a4b64bcc336d496036,15,48),(0x7a0ea5d6179e0d3f1f0c,15,51),(0x2bb4f6a7037a57aec4a2,15,52),(0xd2edb69e1b0c3b830d9c,15,56),(0x167ca5f6a4257fe60834,16,31),(0x44d444711ec8a4e1ee48,16,33),(0x3f7926b33a6a88506a94,17,25),(0x25b80147796a936124,17,32),(0x9f18dacd821483c9f20,18,25),(0x1d95a2d24d5d1f44d3dc,18,33),(0x288ba2e12bdf52b2a1e8,19,26),(0xce7089616a9546b3428,19,27),(0x373fd7c9c3578f8ed9c,19,31),(0xbd1ad32fd828f133518,21,43),(0x16bc13aadd00eec61418,21,48),(0x16bc13aadd00eec61418,21,51),(0x37ef1e83aac14713ee40,22,25),(0x37d478c45f5c5010b8dc,22,31),(0x215136b870a72ca3250,22,33),(0x5e1317267e0a332477cc,22,50),(0xb73612fcad304a2c23e,22,53),(0x26d57b8cc9290cb0fa9c,24,29),(0x1ba86be24ffd36c5afc,24,42),(0x64b2273b45718a9f04c4,24,51),(0x79630a52e6b85b96914e,24,55),(0x26625601c7fd6e6721f4,25,29),(0x63a18bc611e7bf450ac,25,39),(0xbd1ad32fd828f133518,25,46),(0x426698ab143c464e9426,25,48),(0x29daad698c998d8c9be0,26,31),(0x21e29e72b4c35dff96718,26,36),(0x34f5630b8c9225a138e4,26,48),(0x189b473cc844802bf2ae,26,50),(0x3af52490aeac8a1ccbe8,26,51),(0x11a71e2c9e43bb390e22,26,53),(0xce36d14b7bf6afd6c1a,26,55),(0x1245003d41a929ce4f0c,27,30),(0x25a798e2d8ad3f971f8,27,41),(0x569f5e6b92806d6428c,27,42),(0x1dadcab1e1565052c1f8,28,32),(0x246c4ae9b49f04135ad4,29,32),(0x6b930835231f05e8c6c,29,41),(0x4c8f16a64f9e7097134,30,55),(0x471444e011cfb95d670,31,40),(0x17ee80bb89b19e7cbec,31,41),(0x4ae3c29dd3130aee1c2,31,42),(0xc5460ecf36b009a4004,32,32),(0x235253045d40ff7e984,32,38),(0x1c600761bb5cd60f862,32,39),(0x450af66c5329030f2814,33,33),(0x3644548a34d240da656,33,42),(0x1aa1d28b937d642c544a,33,48),(0x362b2b402f90e45424fc,36,38),(0x5a31cf80467746150fb,38,43),(0x12da014e4cf843a3439,38,46),(0x2c6921b14978f7c9f8c,38,51),(0x2dfb54927d92982f446,38,52),(0x11240fc26fa39d4a21b4,38,56),(0x7a7e8aa3b2971a8b52,39,49),(0x1dfbe4b50b9f8be98ec,40,53),(0xa6109754318fbbb6917,41,48),(0xaa796b109efd784bc30,41,53),(0x16d9acdb0945e6e82a3,41,56),(0x41834088a32b84eab47,42,49),(0x36d957716cff9c69825,42,50),(0x8cb8de029f479e6f6c,42,51),(0xdda4f59a73fd066a9c,42,53)]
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
theorem conclusion : AffineWireTree.Solves t10504 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10504

namespace W113Vega13.C00.N10505
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10505
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10505.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x9337d40e19ed333d58,0x1000120111100,[.raw 2 0x1fdf55f 10 0x12f0224020206013502]⟩,⟨2,0x442bdd669343d64e794,0x1001020111000,[.raw 2 0x1f7f57f 10 0x12f0201350224020206]⟩,⟨2,0x77fa7c4fa321afdd6a,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020135020204]⟩,⟨2,0x11796d29526005f04dc,0x1001010200111,[.raw 2 0x1f77fd5 30 0x1320223351e341e330530052f192c052b01280182243c200c1d0a197819]⟩,⟨2,0x17fa49ec40381f2046a,0x1200100111000,[.raw 2 0x1fdf57f 10 0x1340224040135020204]⟩,⟨2,0x5fc6aa751a27a025d0,0x2100100111100,[.raw 2 0x37df55f 10 0x1340224020206012b02]⟩,⟨2,0x2819398847076400ae,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12b0201340224020206]⟩,⟨2,0x8f85ccc78577f93002,0x111021000011,[.raw 2 0x357dff5 10 0x13502012f0224020206]⟩,⟨2,0x10eb9e6a26e6b2c9fc6,0x110101211000,[.raw 2 0x35ddd7f 30 0x23351e341e330530052f192c052b01280182243c200c1d0a197819013202]⟩,⟨2,0x57509d7d059536da5a,0x112011000011,[.raw 2 0x35f5ff5 8 0x13502012e020204]⟩,⟨2,0x6b5353a363b0bfa26,0x112011000111,[.raw 2 0x35f5fd5 8 0x135020204012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10505.length) := [(0x56edfea860c06238300,12,33),(0x39f72e89cecd1a955c,13,14),(0x280d31a79b3e05674c0,13,32),(0x5018fd48ff2df43b1c0,13,43),(0x1feb481082a54c6311e,13,47),(0xbfb907de16d9bdd6c6,13,48),(0x36276162b835000fabe,13,51),(0x6360392abc089aaf510,13,52),(0x13b834350e0dd45ad8c,14,14),(0x5b889ebe824a48b850,14,25),(0x126ff1bf2fdf83c5470,14,31),(0x23e2cce34c0921a613a,14,51),(0x369489c8f7434a0f58,15,16),(0xfbd7a50696ca39d4c,15,31),(0x111c3aeab91e42a136c,15,33),(0x23953801ea4bbf53556,15,48),(0x25c4ad0d84d30608496,15,51),(0x106442ee880b038edc8,16,33),(0x2eb4092672d3e191502,16,48),(0x9e47b66e463cf7b204,17,29),(0x921d2887798d92c7a8,17,32),(0x19583074a2e6bb58b6e,17,49),(0x573f89f7e1ee03f9ba,18,52),(0x13285be013b9956bbaa,19,48),(0x2501fe9fb03fd10c6bc,21,43),(0x7d278a6a05f1bcd35c,21,47),(0xb117d27ec8684b50a,21,51),(0x283d36fa3d77ee56600,22,36),(0x21414ef3906ec4e8306,22,47),(0x1c498f2a74c28559430,24,29),(0xd5993b2c8f74a5f944,24,34),(0xb83cd3a7c40eb8414,24,42),(0x47a2c1e05b3febdc268,24,49),(0x32ad5c883bb3af310c,24,50),(0x10214f90daa782642b0,25,29),(0x16cd2ead71bc560d478,25,33),(0x887358766a2839265c,25,44),(0x2227f5869731524d93c,25,46),(0x4d6e3e160dc1a6d5b76,25,48),(0x23410aee0cea699ec4c,25,49),(0x3133ce7e883a352ca2,25,52),(0x116842cc34a5b9e4f4,26,26),(0x164a7c486412064ddf18,26,36),(0x659c1d33dc50f63f37e,26,48),(0x1149cf714f8030affaa,26,49),(0x1a89ef0cb4041a052e,26,50),(0x2cbc9a998a65bf4a1d8,26,51),(0x8393c76162cb58c3d4,27,27),(0xd9c96bb0bcc676000,27,29),(0x23dc32ce6a164a3022,27,42),(0x2f6520f8f19c49dca0c,27,51),(0x46b7e5ea23e64d5f278,27,53),(0x72eb62fb5500844178,29,29),(0xd0e9949c0b02eaf26,29,42),(0x199a66b54c4077cea8,31,31),(0xbd966b4c8ec0e37ac8,31,44),(0xe4df412ff24e4e6f8,32,32),(0x7d9616866e123d4d94,32,33),(0x1e944b4931884f51ca,32,38),(0x2258e2aefc64ba13ec,32,39),(0x252a031472fa7bf79c,32,40),(0x288f51131e634987690,32,43),(0x1e95f840b1dd3ff8ad2,32,46),(0xe8cbdc92be79fbc08c,33,33),(0x2be483da29147e6271c,33,35),(0x1aa7bc147028240e78c,33,36),(0x20d2a68233d1797dfce,33,52),(0xf96589dc78762f12a,35,38),(0x107de01488d21a8f37a,35,39),(0x31ddfe49f46ff81be4,36,38),(0x2e7ff9fec238814ef02,36,39),(0x1dd2ad4914c4077a6b8,36,40),(0x42bcef7fd1a407d7a,36,42),(0x5ea9587132a47fe966,38,47),(0x60d834cb600c6aa9b9,38,48),(0x26f86105817a4e05f8,38,52),(0x4ab9a83d848635b54d,39,49),(0x1139d0ea09623680,40,52),(0x2c10780521aa51ce37,41,48),(0xd0e4eebc9e7feafb3,41,52)]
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
theorem conclusion : AffineWireTree.Solves t10505 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10505

namespace W113Vega13.C00.N10510
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10510
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10510.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3840837190787690fd788e,0x1001020111000,[.raw 2 0x1f7f57f 27 0x12f0223380537283605352d34012a6424142204200e1f180e7d17]⟩,⟨2,0x66a16fbe6daf1220989538,0x1002010111000,[.raw 2 0x1ff757f 23 0x12f0205380a37053405300220021d0214040e0a020f13]⟩,⟨2,0x5bc29b2a98ced4f7fe2f32,0x1001011200011,[.raw 2 0x1f75ff5 25 0x53705350533053014240a2304190215040e0a061415013802]⟩,⟨2,0x68252fa851e7809a332020,0x1021011000011,[.raw 2 0x1f75ff5 6 0x12b02013802]⟩,⟨2,0x9afd70aef975ac06d6fcc,0x1000210111000,[.raw 2 0x1ff757f 25 0x12f02240405380a37053405300220021d0214040e0a020f13]⟩,⟨2,0x581b487a41e8e695ea856c,0x1000210111100,[.raw 2 0x1ff755f 14 0x12f022402020601380137012b06]⟩,⟨2,0x6da99ce1dd0b1b3cbba5aa,0x120100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x276f38d85ae2ad5f57b6be,0x1001010200111,[.raw 2 0x1f77fd5 28 0x1320219371e351e331e30192c052501822428234220041d1e0d7317]⟩,⟨2,0x65a102320673f43db2ae8,0x110100211100,[.raw 2 0x35dfd5f 25 0x13802053705350533053014240a2304190215040e0a061415]⟩,⟨2,0x3124c63ed52976278cc0d4,0x110101211000,[.raw 2 0x35ddd7f 28 0x19371e351e331e30192c052501822428234220041d1e0d7317013202]⟩,⟨2,0xafdbbcfaefafe8112623c,0x111201000011,[.raw 2 0x357dff5 14 0x1380137012b06012f0224020206]⟩,⟨2,0x1c5a80f97f011ed9006a54,0x112101000111,[.raw 2 0x35ddfd5 23 0x5380a37053405300220021d0214040e0a020f13012f02]⟩,⟨2,0x523ffefee7d58e2c32ac0,0x1000110211000,[.raw 2 0x1fd7d7f 21 0x12f022404053705320a230420021d0216020e0a0f]⟩,⟨2,0xda87131ec20e4cd31b1d2,0x110121000111,[.raw 2 0x35ddfd5 27 0x23380537283605352d34012a6424142204200e1f180e7d17012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10510.length) := [(0x2cff2adb4504fbe3f42012,2,42),(0x1553ce65dc7e9146b87908,13,33),(0x4ef92612aacdd8115416,13,39),(0x31602b8b0673572cd07948,13,44),(0x6dfd1ba1cf9ac549d845b8,13,46),(0x437e3b65c3514b665df7b8,14,14),(0x4004b17345cfee88049cc8,14,18),(0x12cdf2fb3fd6dcfa7a2a30,14,19),(0x2064d7a83d432c49deef2c,14,29),(0x1fbca5020d4b8d371a368c,14,33),(0x59fe5bb10c7f84fbc1038,14,39),(0x64d601bb090445b19f792c,14,44),(0x8d893cebb2e17a4f921240,15,15),(0x2a7d8b3c3b370139beeb0c,15,16),(0x3a4cd1fd5cf431218eabb2,15,47),(0x2b1814d41be782c4d85218,15,48),(0x1222207e46dcbe34c07630,16,24),(0x12d16ee23a600a148c9dec,16,26),(0x2c53714365b9a081f7d814,16,31),(0x78864e05e51f4d9a0c5a50,16,48),(0x513bfc5eaa251897449190,16,54),(0x54c50a7f70dcf277a0d75e,17,49),(0x7e1ad845265dce09d8ad08,19,33),(0x31ab7fd7c168810da4be28,19,49),(0x848b4e6adf20180372720,21,35),(0x3aec98cdf23f89d13fca9e,21,55),(0x1c6e34ad276e597d4b815a,22,52),(0x78864e05e51f4d9a0c5a50,23,48),(0x757cf1b93160ee6c254b28,24,35),(0xab8bcef56b3eb714078980,24,48),(0x512248080f1eb8a4fcecc2,24,55),(0x16bcf8b8e5dd598feb9930,25,32),(0x495fd4f593f594c3b3ee6c,25,33),(0x173c56b968cf7dbeba7c4f6,25,48),(0xb5afaa6d3d34a2ae3e540a,25,51),(0x6fba607f74f648eb38dad4,25,55),(0x1f22b16db63a5f5224cdde4,26,36),(0x3e554adb539a17b0c57e88,26,48),(0x57d1cd79987d32cd82c9a,26,50),(0x187527dbde78ec63c902024,26,51),(0x2fed2295e8341ad1744a0e,26,55),(0x14b1b0ad8d029523c65658,27,35),(0x1c6e34ad276e597d4b815a,27,55),(0xa2553268b042f6540db9a4,29,32),(0x17695a4023ecee6617460,29,39),(0x18eebb769ceb808c897168,29,43),(0x88a91bf611e1c977c24c3c,29,55),(0x1d4182c80db8e5a03c5050,30,35),(0x4e71106de38eb916c9d66c,31,31),(0xc41aa912b8e4ceb8f8980e,31,48),(0xc7e8ca49718962e09a9450,32,32),(0x34fcffb2ae1227dba209ac,32,35),(0x440307a0e0720dd29bacf4,32,49),(0xb2b49dd8ae6c0390e91628,32,53),(0xcb54f0a6983169451281c8,33,48),(0x772f838f60ada4e1c5082a,33,51),(0x21b4e4176c3dc33e4bff0a,33,55),(0xe085a36e72ee409dca514,35,38),(0x21fb26f970623cfea0212a,36,38),(0x2a3c33a307fa198d6068ba,36,39),(0x3c20270aa23ac6744a9f2,36,40),(0xf7ff7157d3d9abe25a5e9,38,48),(0x23c9eb4b0857de14b93a9a,38,51),(0x1b45723ba7444c494f1eb7,38,55),(0xb78e4741a1e69b7167110,39,43),(0xdd975fd13788270349995,39,52),(0x20951300a27ea351dc8eb,40,44),(0x4b43b97a55d5c7ca02bd1,41,46),(0x15210542912fc99cff435e,41,48),(0x1df7c0ff39383d21c2b9ab,41,55),(0x71efcb7ef5107c9ec8105,42,48),(0x15d94ae21216478c3bfd95,42,49),(0x22987b11fda4d7b2ed064c,42,52),(0xe3ba818607d61d4d75b31,42,53),(0x7b63a3f5198d9ea5ec2d5,42,55),(0x4c3bfa51fb0af8d1e2b72a,43,43),(0x2af29695ceccd25f120973,49,55),(0x4bbc2230bd2c638204bf99,50,50)]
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
theorem conclusion : AffineWireTree.Solves t10510 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10510

namespace W113Vega13.C00.N10511
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10511
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10511.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x898849deaeb23a9dc7240,0x1001020111000,[.raw 2 0x1f7f57f 23 0x12f02053705360a340a240a220220021f020f040e1413]⟩,⟨2,0x8bd239fcd1474639fa9f6,0x1002010111000,[.raw 2 0x1ff757f 23 0x12f020a370534052e052c0a220420021d040e14020f13]⟩,⟨2,0x6ce91a83cd86e6c413454,0x1002010111100,[.raw 2 0x1ff755f 10 0x12f0202040137020a04]⟩,⟨2,0xfa858fe9b80c3f03952c6,0x1001012000011,[.raw 2 0x1f77ff5 22 0x13802012a012901280127012614214620141a01af11]⟩,⟨2,0x317f223f5f595289212cc,0x1001012000111,[.raw 2 0x1f77fd5 30 0x13802020419371e351e331e30192c052501822428234220041d1e0d7317]⟩,⟨2,0x17614a0b1fa835b0961682,0x1001010200011,[.raw 2 0x1f77ff5 24 0x138022204012a012901280127012614214620141a01af11]⟩,⟨2,0x17155ed60f8afa68571f8,0x1001200111000,[.raw 2 0x1f7f57f 23 0x12e02053705360a340a240a220220021f020f040e1413]⟩,⟨2,0x3202f519bf25a4108b196,0x10102111100,[.raw 2 0x3ddf55f 21 0x138023401310130012e012c0220030f0138020b04]⟩,⟨2,0x87d0ce294690ceb140c48,0x110102111100,[.raw 2 0x35df55f 22 0x12a012901280127012614214620141a01af11013802]⟩,⟨2,0x8832fe482dfaa2563e65c,0x111201000011,[.raw 2 0x357dff5 12 0x137020a04012f0224020206]⟩,⟨2,0xa2e59d4df3cea20075a2,0x1001000211001,[.raw 2 0x1f7fd7d 33 0x13002283805372336373528343231012a0182246e233420141d20101c0e01821b]⟩,⟨2,0x3b9ea40222ef73e6bb7a,0x110121000111,[.raw 2 0x35ddfd5 23 0x53705360a340a240a220220021f020f040e1413012f02]⟩,⟨2,0x3d85a862daa54b2bbb566,0x1000110211000,[.raw 2 0x1fd7d7f 21 0x12f022404053705320a230420021d0216020e0a0f]⟩,⟨2,0x211ec59fc67caaf520dcc,0x1000100211001,[.raw 2 0x1fdfd7d 21 0x130022404053505310a230220021e021d040e0a0f]⟩,⟨2,0x191ae863ebc40f23323f4,0x10121000111,[.raw 2 0x3dddfd5 8 0x13402012f020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10511.length) := [(0x5bbe433ca7c2f26ceed3c,2,42),(0x117e6cbfc027f355fdfec,10,39),(0x9cb345546ef2b9717c44,13,13),(0x3eb9ab501afd90878d2b0,13,14),(0x9b2adce8675a75b250df0,13,16),(0x1412cd936de36119937a8,13,19),(0x2abd019c20e1ce19f54f0,13,33),(0x17526bfd25881d75a97b18,13,56),(0x1cc8297cf8e12195295b0,14,15),(0x5d09eb5cff54b9c72f74,14,20),(0x877f4fbf4d55183564144,14,33),(0x3167ce044e00a7139436,14,38),(0x1d40fe2f53755c444d90,14,40),(0x19790c04c5eef4c723fe,14,41),(0x130727542d0a70aecc2e4,14,42),(0x4b49e61d09c40bb6e49f8,15,16),(0x1f6afa2d820929a965c9c,15,18),(0x914a76810417959b3158,15,39),(0x313fd83d6bff047af7b6,15,40),(0x178ade6d2cd7aaa478ca8,16,21),(0x18936e8056442cc07568,16,25),(0x49eef4c515d6bb007c2b4,16,26),(0x6a2779b94a6a7a0f0d2ac,16,31),(0x68b7266a0b14f1a34c5a8,16,33),(0xb89e1c42e508f8f2dab8,16,40),(0x20e8ff4126ac100763f2c,19,29),(0x14c23f966c104c0e3f4bf6,19,49),(0x131d7467adc56b4b90dea,20,56),(0xe0fdd980f94ab446c328,21,24),(0x512dcf01bf69a7a495dc0,21,29),(0x36b96acd690d69cc1b75e,21,46),(0x4a20b56e5296c0acc136,21,49),(0x7e983748f3de1420bf0c0,22,50),(0x497c4182d44589f2137fc,23,51),(0x527830c6a42c9b2b035f8,24,35),(0x3755ba8adfcef34521c64,24,56),(0x41b876a9bb3f730a9dd18,25,29),(0x56b8d02b181322d819df8,25,44),(0x28bcdbee4f6a9314aa805a,26,48),(0xb2b64d1ee5ab7c6a016d8,26,51),(0xd56960fb514d4719b6ea,27,53),(0x8c5c4cc252d5b8954d454,27,55),(0x22cc70f832e8da1a2d84e,28,49),(0x87a155528239cd593b174,29,29),(0xb7f9c29c386040e41ae04,29,32),(0x2772ac61c19451a7802e,29,42),(0x6614441e98a20f98182ee,30,53),(0xc315b78fbbe3226168bb2,31,44),(0x83632fe373180847028ee,31,50),(0xf190a9aade00b2ca3de86,31,56),(0x211bf5f7bbf8f84923cc30,32,32),(0x121b0fcd949547b5a470a,32,38),(0x36d1c581f716a6c53dca,32,39),(0x35b6c6d58dc6220812f0,32,42),(0xa3f18e2d5e283a080932a,32,46),(0x1c054a958ccb18cdba6f50,32,53),(0x108800c25d0dca6d40698,32,55),(0x2b9afa197a6b97dd4cc93c,33,48),(0x11b64b5f002730a5836c28,33,51),(0xb6b16217c6e80b3d87576,33,55),(0x20115561d1e71bb1721a,34,39),(0x18e65afc193769a4eb212,34,42),(0xd3bdea841ca22d435282,38,46),(0x3669da836abadae435e02,38,48),(0x853b594328853967aac2,38,56),(0x3d5355fde0f7a1d826624,39,49),(0x121e436cd118d75b33ac0,39,52),(0x23fb3bb801e7e1b029a4d,40,56),(0x2fd62267ad8a34cf7999d,41,44),(0x5b84acca0e1b71bf0f3cd,41,48),(0x1824e573780409589240,41,49),(0x6077852db7ee235396459,41,55),(0x1dfe0eb0b70f722d84bc5,41,56),(0x280ad58ed8a6efc2cc88,42,49),(0x24486e3b24e8082f75a2b,42,52),(0x1e85df9630d0970e90fb8,42,53)]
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
theorem conclusion : AffineWireTree.Solves t10511 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10511

namespace W113Vega13.C00.N10513
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10513
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10513.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x97c2ebced041f9c37a0,0x1001020111000,[.raw 2 0x1f7f57f 21 0x12f020536053414240a220220021f021b040e1411]⟩,⟨2,0x182d0b6a21848e10dda,0x1000120111000,[.raw 2 0x1fdf57f 23 0x12f0224040538053605350a2302210220021b040e0f11]⟩,⟨2,0x1ec5c7f9603a7e33a68,0x1012010000111,[.raw 2 0x1df7fd5 19 0x138020536053505330420021d021202110f0f]⟩,⟨2,0xd2cbfdb6821c1f9040,0x1002100111000,[.raw 2 0x1fdf57f 21 0x12e020538053605350a2302210220021b040e0f11]⟩,⟨2,0x711768a835ce953628,0x102101111000,[.raw 2 0x37dd57f 19 0x536053505330420021d021202110f0f013802]⟩,⟨2,0x3b5ed71b980e990470,0x112011000111,[.raw 2 0x35f5fd5 21 0x538053605350a2302210220021b040e0f11012e02]⟩,⟨2,0x8bf3b16e84ae934f04,0x101021010011,[.raw 2 0x377ddf5 23 0x136020a3805370a35053305301e240620040e0a0c0f13]⟩,⟨2,0x1ce4b67129a9ffdcf04,0x1010120101100,[.raw 2 0x1ddf75f 23 0xa3805370a35053305301e240620040e0a0c0f13013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10513.length) := [(0x4f1216715a212cadb2,2,39),(0x38e9cfcbcc62226b79c,12,17),(0x4daa05fcdb36947911c,12,26),(0xc535c41b18b1d8f05b4,12,33),(0x8a249570f26dbf3c864,12,54),(0x2e6dc0be93e6b75ce34,13,32),(0x1940061754b6abf39c6,13,47),(0x689afaef7ada607dce6,13,48),(0x53009693801f0c1b804,13,49),(0x1c39fd0aacf377c356c,13,51),(0x42032400f602300a05e,13,54),(0x5ee2549f443437f2eec,14,14),(0xa16a88814eb9e921a4,14,19),(0x3b3ef9dc4384675489c,14,30),(0x28a7369e481aca3fd50,14,35),(0x2f259d15d444b5fb92,14,42),(0x198fc0530d16f458c3a,14,49),(0x2da1f3c9a88e2bbd56c,14,54),(0xc6578bb44387838bc84,15,48),(0x3f782c1642c6280f5ca,15,51),(0xac763fc3cddd2e3a98,16,33),(0x15ac1a9235b9421230,17,17),(0xdb9c77cf5b3bef63c4,17,19),(0x5094da52ec9ffa4a94,17,25),(0x9374b81d028479b52b0,18,36),(0x10968af60de11d0e932,18,48),(0x1daec0e37086383fed6,19,48),(0x1f13a5564fc9853f7ce,19,54),(0x2d314a6865dca1bc30,20,32),(0x365bea83cc7e7aa16ba,20,56),(0x12d2a8d142b0730dd70,22,36),(0x3a7f8eb8e8fe133a7f4,23,51),(0x153e1e6450c30221804,24,32),(0xce011d574cf4809bc2,24,46),(0x27ccb577bcf739350c,25,29),(0x864d6bdf8a5ff67c4c,25,35),(0xe5b37d9a331901d80a,25,46),(0xc6578bb44387838bc84,25,48),(0xc631fe5d751520fb0,25,51),(0x35be69518eede622f80,26,32),(0x103a830f5d05148401cc,26,35),(0x161064245cbed73f4188,26,36),(0x12f850a0306887cd64c,26,51),(0x4ead7160da0132dc60,27,32),(0x85bdaadc3606f1ee770,27,35),(0x7c9622c7fea43eedbc8,28,36),(0x10c2d736b6c67486a60,29,29),(0x23949f8ee06a5c35a60,29,32),(0x4fd98abbd69405aee4,29,42),(0x1d1f5459db49edb0a2a,29,52),(0x2cf5fe0a17e73c74afc,29,53),(0xc9fa4037d46a2c1695c,31,35),(0x1db39217e32d00a68a20,31,36),(0x161414eb2dbe178631c,31,51),(0x23214afa1bc3655a28,32,38),(0x9187572a838d22120,32,39),(0x23c21097bd4a118a8a,32,41),(0xebf82423743a4986f0,32,49),(0x7a4dba8e01420ce7cc4,33,35),(0x7a571c188ff8a153734,33,36),(0x8b43e0da019cc72abbc,33,48),(0x5de8610e41d2bc7c502,33,51),(0x289123a11a2dbc702ba,35,39),(0x2c9958fb57d0621c76,35,42),(0x5abc417e6376f20a6d8,36,39),(0xf975e88a1c0d6f3b12,36,40),(0x2126d14067fe65176e,38,49),(0x86ec18d5bc275ed4fa,39,54),(0x592db32c93d88c7b43,41,48),(0xa35a9d840cbb3ff0c9,42,50),(0x11243ff64ba4cb4f14c,42,53),(0xa7e0c6d76cf7f41b5f,43,49),(0x1ed5054241faad53ce9a,46,49),(0xa2efc55a8a76d83d473,48,54),(0x68c6896723c8676dce5,49,49),(0xe917655de313d0953cc,51,54),(0x12e7727a9c8c756b37f,51,55),(0x14fc18daed9efe836be,52,53),(0x77d46f0bce77e257711,52,56),(0x7a53a034569beda29e,53,53),(0x2c10788cd5f267b5ac9,53,56),(0x9aad4033c2c147d1e20,56,56)]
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
theorem conclusion : AffineWireTree.Solves t10513 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10513

namespace W113Vega13.C00.N10514
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10514
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10514.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x30cf20a20d80a1fdcec292,0x1001020111000,[.raw 2 0x1f7f57f 21 0x12f020536053414240a220220021f021b040e1411]⟩,⟨2,0x300e999eeff3729aaaf0c,0x1001010200111,[.raw 2 0x1f77fd5 19 0x132020f38052c0a2b0a220620021d020f140f]⟩,⟨2,0xeed831d7b57802ba04b1c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020138020204]⟩,⟨2,0x75dff8fcc9742f64ad8be,0x100102111100,[.raw 2 0x37df55f 8 0x138020204012b02]⟩,⟨2,0x1699c5200868729bec50e,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b0222040138020204]⟩,⟨2,0x1e5ba898a8a714dda6ee4,0x1011010002111,[.raw 2 0x1d77fd5 8 0x12c020204013802]⟩,⟨2,0x616267df044af8b895cbc,0x110101211000,[.raw 2 0x35ddd7f 19 0xf38052c0a2b0a220620021d020f140f013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10514.length) := [(0x12e7947fddc4035d53dd4,2,42),(0xc5f33e105022a1c80f124,11,17),(0x81db550c207c8b2585fa,11,39),(0x947e71c81c4f69b04ff74,13,13),(0xe834b0111361432c267c4,13,47),(0x1029183c38a5f537e7cfdc,13,55),(0x72caa6fcbf868102320,14,15),(0x27dd54000f9d5f01f9a54,14,16),(0x132aab2fc1dee79b340e4,14,18),(0x5669d0329147e93de52c8,14,23),(0x2da8517a714c2448a7fc8,14,24),(0x1229259122795962e7aee8,14,31),(0x50ce943ebc08f55f4d7cc,14,33),(0x1d4e7617c276c53c8cdf0,14,39),(0x4e154ddfca3151680664,14,40),(0x3c06ced7c4fdc34a96112,14,42),(0x73403bdccc4b895347552,15,44),(0x959f0733891a0daa920d4,15,46),(0x2a3431a8ed5939e57f292c,15,48),(0xccc6d762eba24b9bedea2,15,51),(0x1caf4a0d5e858e3622c38,16,31),(0x109ffdcf02179dd7ed36ac,16,33),(0x10469cd4a43a386f3fcc0,16,54),(0x27e53240cc62efcced2f4,17,17),(0x1927488c76bc269456deae,17,49),(0x39e5c8fe01bea022df8ea,17,56),(0x2f7163d93d0ac02197fad4,18,36),(0x3e8da449f43d1b21635c4,19,33),(0x1ef14855e74a0877147a26,19,48),(0xdd137f01434c019b8aa50,19,49),(0x48f8153737eace085d9a4,20,35),(0x7dc4707198d7ea53283de,20,49),(0x308de0b8645499ca578ce8,22,35),(0xa41d4afb0f1b0bed11544c,22,36),(0x1f1314c776256bd1d332cc,23,36),(0x1fbcf7c8d0e035f5873e,24,42),(0x8fd40dd5a18ef13cbd164,24,49),(0xb07be9e94ab39b8e4eef8,25,29),(0x1b3329e291869c10f6792a,25,48),(0x148e161fab17c4105bc614,26,34),(0x17f6a06b9f9236a415cc24,26,35),(0x12895bfcefafead8cee698,26,48),(0x160ad0b6dcab6dbcbd7e8c,27,34),(0x1ac9b0db3891905ff31824,27,35),(0xd32c33b224ec6eeeb944,29,38),(0x1be431130b96136b9dabc,29,42),(0x10469cd4a43a386f3fcc0,29,54),(0x896ac557e203c91a5d2a2,29,56),(0x174c7f508dfb6a0b3cfeec,30,35),(0x82d6d9df0e0e5ee40c040,30,48),(0x1c0ab8de8f0e363f543dac,31,34),(0x34386ef17a95df10aa484,31,35),(0x53978bc92ea5892f4c1f2c,31,36),(0x165c3142e4b353f2f0615c,32,32),(0x2c3bc3f2157347937c278,32,51),(0xb7615c18bd52dc30537e6,32,53),(0x942fb0a14aa327e0e89de,32,56),(0x202e1173734ba93e520ec6,33,48),(0xfee75d6f1c684af8b52ae,33,50),(0x16a3abd27658b68df35f8e,33,56),(0x2cc1f9836b6320f8423da,34,38),(0x1f48466a2b02546120c88,34,39),(0x342101950ea4a6b4d5dfa,35,38),(0x1ebccf61bfb7103ba6008,35,39),(0x1690e28212733529116756,36,39),(0x75a46b1292865cad1d9ce,36,40),(0x32b8f22cc5f98e17d402,38,47),(0x2084b278c0e799126940f,38,48),(0x3e6d97bd0a0aed3134c3b,39,54),(0x1e5e20be7e213fad09cd5,41,46),(0x556480fdb1e03b1bcf55,41,47),(0xa584e5f08aea17f14c2,41,48),(0x1adc7dd6022c49ee7e5bb,42,49),(0x63d9a9e26b1da4be3f2b8,42,53),(0x16704de13fcd89cb5022fc,44,54),(0x4c834aa4f150eb761f8d31,46,49),(0x278ec79b995d9eadf0c803,46,54),(0x162ae6cbbb467b9be9b6df,47,55),(0x20f062d19e7fdd542d2f31,48,54),(0xcae0791a508236a396f5,49,49),(0x1a16d997a0040d90c70978,50,50),(0x19442ae19872b7f43e1be9,51,52),(0x21d9f485729d630b5c08d4,51,54),(0x527e3ce0c5da7ce8ff8d83,51,55)]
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
theorem conclusion : AffineWireTree.Solves t10514 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10514

namespace W113Vega13.C00.N10515
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10515
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10515.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 3 → CachedRows.Data := ![⟨2,0xd3da0,0x1001020111000,[.raw 2 0x1f7f57f 8 0x12f020134020b04]⟩,⟨2,0x1aaf4,0x110211000111,[.raw 2 0x35f5fd5 8 0x134020b04012e02]⟩,⟨2,22956,0x111011200110,[.raw 2 0x3575fd7 21 0x53505310a230220021e021d040e0a0f0130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10515.length) := [(1269,0,0),(2676,0,1),(2546,0,2),(2516,0,3),(2755,0,4),(2561,0,5),(2565,0,6),(2581,0,7),(2580,0,8),(2573,0,9),(2614,0,10),(2690,0,11),(2620,0,12),(1311,1,1),(2532,1,2),(2634,1,3),(2431,1,4),(2596,1,5),(2491,1,6),(2611,1,7),(2615,1,8),(2579,1,9),(2532,1,10),(2514,1,11),(2490,1,12),(1315,2,2),(2591,2,3),(2622,2,4),(2580,2,5),(2642,2,6),(2577,2,7),(2585,2,8),(2593,2,9),(2599,2,10),(2590,2,11),(2626,2,12),(77482,2,25),(0x151e81,2,29),(0xf3bf2,2,47),(0x3792cf,2,54),(1266,3,3),(2701,3,4),(2563,3,5),(2575,3,6),(2595,3,7),(2588,3,8),(2577,3,9),(2628,3,10),(2675,3,11),(2628,3,12),(0x7d018e,3,36),(1186,4,4),(2560,4,5),(2811,4,6),(2472,4,7),(2551,4,8),(2582,4,9),(2592,4,10),(2465,4,11),(2505,4,12),(0x63866,4,25),(0x1ab842,4,48),(0x352484,4,51),(0x4b5a28,4,54),(1299,5,5),(2569,5,6),(2619,5,7),(2599,5,8),(2612,5,9),(2603,5,10),(2593,5,11),(2591,5,12),(1356,6,6),(2485,6,7),(2559,6,8),(2534,6,9),(2595,6,10),(2620,6,11),(2696,6,12),(1338,7,7),(2600,7,8),(2594,7,9),(2558,7,10),(2566,7,11),(2551,7,12),(1288,8,8),(2577,8,9),(2591,8,10),(2579,8,11),(2586,8,12),(1299,9,9),(2567,9,10),(2581,9,11),(2585,9,12),(1277,10,10),(2541,10,11),(2607,10,12),(1240,11,11),(2547,11,12),(0x10ed4e,11,14),(0x1d19d5,11,32),(0x20ec86,11,34),(26571,11,42),(0x3dd3cc,11,48),(0x18e21f,11,49),(0x13a0e0,11,52),(0x30459,11,53),(1286,12,12),(0x10280a,12,13),(0x26303,13,13),(0x2be60,13,33),(0x4b4ab,13,48),(0x26907,13,51),(0x23b33,13,54),(0xbac23,14,14),(10329,14,29),(0xa2ead,14,32),(0x785a2,14,33),(0x281bf0,14,36),(0x24b28e,14,50),(0x16396f,14,51),(0x1b69cb,14,53),(81044,17,29),(0xd5566,17,36),(0x374f3,17,49),(0x3f64f,19,35),(0x55de3,20,35),(0x58bb9,21,35),(1189,22,49),(0xa40b9,23,35),(96690,25,29),(31840,25,33),(0x3af36,25,34),(0x331a8,25,48),(0x9b9f8,26,35),(40696,27,29),(20597,29,32),(2141,29,38),(38371,29,42),(0x49802,29,49),(38490,29,52),(0x244ea,29,53),(0x2982f,30,35),(0x1af3b7,31,35),(0x322aec,31,36),(0x8b8ec,32,48),(0x645c3,32,49),(0x93303,32,51),(0xf2b58,33,35),(0x118b7a,33,36),(10654,33,49),(0x21c01,34,47),(75056,35,39),(0x48a2a,35,48),(0xc78c0,35,51),(0x134743,35,53),(0x14700d,35,54),(0x4903d,36,39),(0x5a86fe,36,48),(0x54911e,36,50),(0x19b749,36,51),(0x22a12,36,52),(0x47cca3,36,53),(0x1e3db5,36,54),(0xbaa0f,47,48),(0x558f5,47,49),(0x720c6,47,50),(0x84a0b,47,52),(0x7a9fc,48,48),(0x1dae49,48,49),(0x12244d,49,49),(28129,49,51),(0x1a7ecf,49,53),(0x1dd37,51,52),(0x452bd,52,54),(22623,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2249,![17,-4,-2,12,-40,2,-1,4,2,2,-4,-17,-16]),(0x1ae97,![1,4,1,4,2,-3,-1,0,-3,-3,-2,1,-1]),(2692,![9,14,-11,6,-40,6,-28,17,6,6,-8,-13,-19])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t10515 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10515

namespace W113Vega13.C00.N10517
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10517
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10517.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x262373cb2c58bd359aec,0x1001010121000,[.raw 2 0x1f7777f 23 0x12f0205360a35053405320a2402210220061d0a021913]⟩,⟨2,0x54ef276c5c4cd5dc0414,0x1001020111000,[.raw 2 0x1f7f57f 21 0x12f020536053414240a23021f021d021b040e1411]⟩,⟨2,0xdfbbb028da735b0620c,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12e020536053414240a23021f021d021b040e1411]⟩,⟨2,0x82a3666e631b720d5d4,0x100120111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x96a375671b2712a42d4,0x110211000111,[.raw 2 0x35f5fd5 21 0x536053414240a23021f021d021b040e1411012e02]⟩,⟨2,0x197093d900c121db091e,0x1011021000011,[.raw 2 0x1d7dff5 6 0x12b02013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10517.length) := [(0x28fd7a972946e21aa4c,11,17),(0x33803a27b54d94bc44c,11,29),(0x8035ab8c541bc20e0ae0,11,49),(0x4f32fd1917f717cfee32,13,51),(0x100dafecc675c0bedc4e,13,53),(0x99242020b05e2818abc,14,16),(0x8cbc0cc16c54a8f68e4,14,25),(0x189b0575753e5972df4,14,26),(0x1c9161596c91a827dd14,14,27),(0x73670b07a37cb658c64,14,30),(0x6fb0542f7e28417bc4c,14,31),(0x15390d58fa623b22afa,14,39),(0x5311b1d1bfd1bc59c6,14,42),(0xfe62b99320837f2e14,15,17),(0x215bb76a0ec9cc80e9ac,15,47),(0x5c2ac14afa0207d1e4d0,15,48),(0xa8bfafc00f2858f2fa4,15,51),(0x11051141b009fb6f9014,15,54),(0x198664922f8244ece4e2,16,48),(0x19306455df69e3f83ce0,16,53),(0x56996f76b1fc368542c8,16,54),(0xfe62b99320837f2e14,17,19),(0x1959bfc47a3a5dce71c,17,42),(0x2356e770580bd0250a0c,17,46),(0xcca722c70b64b655f08,17,49),(0x141c9d7a8070ce58b670,17,53),(0x37ef99bf130c009daec8,18,36),(0x10f302a8ddc46281b574,19,29),(0x117f081ca438c10b565a,19,48),(0x56312be3c86feedf1d4,20,32),(0x201b5fd98ceb817db89c,20,35),(0x69b27bdb0204d023bd48,21,35),(0x3235ae4186c1f5a2d0ec,22,35),(0xdc66b2d5e771cce05834,22,36),(0xc7dfc45efc60df2ab8,24,42),(0x210884644e6a41ff317c,25,32),(0x1b5845294adaf7212312,25,43),(0x8a1a7d9076a33595a568,25,48),(0x31640631573fef31a1de,25,51),(0x39877bcf2ac8609a6f3c,26,35),(0x15c335e9a99abc9ac880,27,35),(0x566ba84b2d64f30f7aa,27,42),(0x2de603550990b19dcf94,28,36),(0xc9b673b713b083d640,29,29),(0x327551ba9b53e420c984,29,32),(0x3fd51fd0619bb0baad2,29,42),(0x35470c6f50ccac7c607a,29,49),(0x435aacca452c472ecb6,29,53),(0x7712cc6e6bc8bc4f190,30,48),(0x76dc9a26ab22d5c5dac,31,31),(0xf6a55e2a3206e414c264,31,35),(0x1306c428b37126cb31b88,31,36),(0xef8d6a18c752c41fdb8,31,48),(0x4af8d0f4205ecb3b1c50,31,51),(0xf75c3a2740b9d6bf2a8,32,32),(0xb0383c2fbcd27218244,32,43),(0x1f353c4f3b607dc8ed14,32,44),(0x684f06c80db2c237117c,33,35),(0xcdf28585c7ae8b3ffcb4,33,36),(0x2f74745aaaf524de581e,33,48),(0x58cae46490a96ed690a6,33,53),(0x44a293d92c5c37bc1bfa,34,49),(0xa71e644932308cab7c2,35,38),(0x134e51175fffede3c29c,35,39),(0x1bef1a7da5508ea60be,35,41),(0x2fa239117dbf16a79bfc,36,39),(0x6bba5b06ddc3d06b87e,36,40),(0x4c02d525618d86d1d3,38,47),(0x2c9ac442ddcc316d129,38,49),(0x20229984b3f6d630edf,39,47),(0x7811cae59d6a8ad6895,39,53),(0x3cef529fb669af3fd11,41,47),(0x7335745dad282dca9c7,41,48),(0x21ac1327a4ba77fa5f8,42,47),(0x7a731e3ab81f2956c6,42,48),(0x5470c57c55f9e784d8,42,49),(0x488915ada84849f0f22,42,50),(0xddfe1f5405fd9c4f070,43,43),(0x4ec60f755648d7d08b8e,43,52),(0xf01832fcede3db4754dd,46,49),(0xe78970b78df4339caaa,46,54),(0x1106bc43177f923469c70,48,53),(0x9072451a11672e815129,48,54),(0x526aeb5eb79d09bc981d,49,49),(0x7c64b07c54d714b3f0ee,51,52),(0x26ee58b9101650080253,51,53)]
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
theorem conclusion : AffineWireTree.Solves t10517 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10517

namespace W113Vega13.C00.N10518
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10518
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10518.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2d9a55caa1ad8022f3c82,0x1001020111000,[.raw 2 0x1f7f57f 8 0x12f020134020b04]⟩,⟨2,0x1b8969e1a48d7e01c58c,0x1001000111002,[.raw 2 0x1f7f57f 8 0x130020134020b04]⟩,⟨2,0x1f8c6eaf0290c4089034,0x2001010111000,[.raw 2 0x3f7757f 12 0x12f0201360224020b020208]⟩,⟨2,0x526120e54be477ab9322,0x2000110111000,[.raw 2 0x3fd757f 12 0x12f0224040136020b020206]⟩,⟨2,0x244b2566384ab12d4bf6,0x2000110111100,[.raw 2 0x3fd755f 12 0x12f02240202060136020b04]⟩,⟨2,0xc1653e32ae6c1b1afbc,0x2100110111100,[.raw 2 0x37d755f 12 0x12f0224020b020208013602]⟩,⟨2,0x3c2c52e952f9d39fe0f8,0x110211000111,[.raw 2 0x35f5fd5 8 0x134020b04012e02]⟩,⟨2,0x4808d3f7daee96be3a6e,0x2011001000011,[.raw 2 0x3d7dff5 12 0x13602012f0224020b020208]⟩,⟨2,0x41f4dc88de0c8074d996,0x2111001000011,[.raw 2 0x357dff5 12 0x136020b04012f0224020206]⟩,⟨2,0x23215354d7778c522096,0x10211000111,[.raw 2 0x3df5fd5 8 0x13402012e020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10518.length) := [(0xa829fd10c09dba8d61f4,11,13),(0xcbaac7d4b3ef6ea2ad6c,11,19),(0x114fc55c068b9e4a5f80,11,25),(0xeb89a3a15c6aff0e980,11,41),(0x45a3a9d014b751c8670,13,29),(0xaf492f5ea446f960dc88,13,32),(0xc209c8c789fdae8e64c0,13,51),(0x9082b338b0c08f9ee328,13,53),(0x17557f36f97b0eea0899a,13,54),(0x5bd9ea6ec7a0ecbd64cc,14,14),(0x31bd3a85a58a3eaddf7c,14,31),(0x77cf19d87703153423b2,14,51),(0x2d8e7f15f168608fa55c,15,33),(0x21bb01513134020f3aa3e,15,48),(0xaa7b7974bec7b1241e44,15,51),(0x5e8af9e97223079b9998,16,47),(0x86b563e48de7f144df4a,16,53),(0x19b35ba3d6ac7dafec18,17,19),(0x46e85ae0db6af3152f88,17,29),(0x198ddd7ec5eb66a0c6a0,17,49),(0x3698011575a0e35dee944,18,36),(0x24038c989d05ef029ecc,19,29),(0x44fb5ad07437ee7da1f4,19,32),(0xb6a11524fb87b2d88994,21,35),(0x19765009e743f247f6484,22,35),(0x531554c8e2fa22ffaff70,22,36),(0x1d0ed324fe70891c58b46,24,46),(0x1802ac21960aecf9fbf4,25,29),(0x1c828ed499703892d450,25,32),(0x8080ca33315e746f9c78,25,34),(0x30f6add2fb564829cd1e8,25,48),(0x184a864129b00ac2c7f4e,25,51),(0xeefe10cb8e9bfae622ee,25,54),(0x358c6b992682de27eed5c,26,35),(0x1629f6e490a2792cc53fc,26,53),(0x17c2b4b7a525e051c4430,27,35),(0x479b30fad2bec5a16c02,27,42),(0x9144fd253eb958660df2,27,51),(0xf62e111948e0b3f91498,27,54),(0x3874850cfbab17b68f08,28,36),(0x6a7b215e1012656997c6,28,53),(0x6f31e47e53b4aa85609c,29,32),(0x3b1e01f893e62f9b62c,29,41),(0xbec0adf9644007dbcfb8,29,47),(0x131ae98146137d6b4ff58,29,49),(0xf90a4f31cf037e507a50,29,54),(0x76bb88c27f0a14435d8,30,48),(0x9f9682f334f772361cc8,31,31),(0x3641217bd759f99d658b0,31,35),(0x5f71f2fe097210c2ffb20,31,36),(0x11a04037486a3791469fc,31,51),(0x576060f2e4b8ea207de0,32,32),(0x57a1e1f1d9932e117de,32,41),(0xdb16e9dd833a1b83b6ba,32,46),(0xf95a3084fa1097541216,32,48),(0x1a53a4b51cc8e428e6456,32,54),(0x2d7cb91cf95b5b0a77440,33,35),(0x34bcde0d5af6c387f0af4,33,36),(0x8b82d3642b08d4f9da1e,33,47),(0x12a38f4b97332a15081ca,33,48),(0x73f2ccddc539cb00400c,33,53),(0xd5ededb6c1c887147a7e,33,54),(0x2cc5c70465b50ffd0a12,35,38),(0xb3dfd31d2af5341e61ae,35,39),(0x2f10de66302a83d4370a,35,40),(0xc25e38842ad27371bc2,35,41),(0xe79167f47019aac68554,36,39),(0x262f56c2a7fdac307422,36,40),(0x17dd2d3640670b85f8b7,38,49),(0x44c92a71519b6b5fdb59,39,53),(0xdb0bfaeb4ba5cbedfc3,40,51),(0x167ad104bec715917f76,40,54),(0x3969f77283db53ab4022,41,48),(0x16d19c7a5da0ccca5cd,41,54),(0x271885faea9c68d36396,42,47),(0x54f8c5a85dfc55bd6850f,46,49),(0x5178c629e8e1d5eaca8bf,48,53),(0x168d0056e0a0ca1ce60a7,49,49),(0x5fd468bcbf7f5631a11b,50,50),(0x271e11333903d9bc76316,51,52),(0x134e1f668642bc49d88dc,51,53),(0x27c4efba7ea4975a012b0,52,54)]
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
theorem conclusion : AffineWireTree.Solves t10518 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10518

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve10518 : AffineWireTree.Solves t10518 goal := N10518.conclusion
theorem solve10517 : AffineWireTree.Solves t10517 goal := N10517.conclusion
theorem solve10516 : AffineWireTree.Solves t10516 goal := AffineWireTree.combine t10516 l10516 goal solve10517 solve10518
theorem solve10515 : AffineWireTree.Solves t10515 goal := N10515.conclusion
theorem solve10514 : AffineWireTree.Solves t10514 goal := N10514.conclusion
theorem solve10513 : AffineWireTree.Solves t10513 goal := N10513.conclusion
theorem solve10512 : AffineWireTree.Solves t10512 goal := AffineWireTree.combine t10512 l10512 goal solve10513 solve10514
theorem solve10511 : AffineWireTree.Solves t10511 goal := N10511.conclusion
theorem solve10510 : AffineWireTree.Solves t10510 goal := N10510.conclusion
theorem solve10509 : AffineWireTree.Solves t10509 goal := AffineWireTree.combine t10509 l10509 goal solve10510 solve10511
theorem solve10508 : AffineWireTree.Solves t10508 goal := AffineWireTree.combine t10508 l10508 goal solve10509 solve10512
theorem solve10507 : AffineWireTree.Solves t10507 goal := AffineWireTree.combine t10507 l10507 goal solve10508 solve10515
theorem solve10506 : AffineWireTree.Solves t10506 goal := AffineWireTree.combine t10506 l10506 goal solve10507 solve10516
theorem solve10505 : AffineWireTree.Solves t10505 goal := N10505.conclusion
theorem solve10504 : AffineWireTree.Solves t10504 goal := N10504.conclusion
theorem solve10503 : AffineWireTree.Solves t10503 goal := N10503.conclusion
theorem solve10502 : AffineWireTree.Solves t10502 goal := N10502.conclusion
theorem solve10501 : AffineWireTree.Solves t10501 goal := AffineWireTree.combine t10501 l10501 goal solve10502 solve10503
theorem solve10500 : AffineWireTree.Solves t10500 goal := AffineWireTree.combine t10500 l10500 goal solve10501 solve10504
theorem solve10499 : AffineWireTree.Solves t10499 goal := N10499.conclusion
theorem solve10498 : AffineWireTree.Solves t10498 goal := AffineWireTree.combine t10498 l10498 goal solve10499 solve10500
theorem solve10497 : AffineWireTree.Solves t10497 goal := N10497.conclusion
theorem solve10496 : AffineWireTree.Solves t10496 goal := N10496.conclusion
theorem solve10495 : AffineWireTree.Solves t10495 goal := N10495.conclusion
theorem solve10494 : AffineWireTree.Solves t10494 goal := AffineWireTree.combine t10494 l10494 goal solve10495 solve10496
theorem solve10493 : AffineWireTree.Solves t10493 goal := AffineWireTree.combine t10493 l10493 goal solve10494 solve10497
theorem solve10492 : AffineWireTree.Solves t10492 goal := AffineWireTree.combine t10492 l10492 goal solve10493 solve10498
theorem solve10491 : AffineWireTree.Solves t10491 goal := AffineWireTree.combine t10491 l10491 goal solve10492 solve10505
theorem solve10490 : AffineWireTree.Solves t10490 goal := AffineWireTree.combine t10490 l10490 goal solve10491 solve10506
theorem solve10489 : AffineWireTree.Solves t10489 goal := N10489.conclusion
theorem solve10488 : AffineWireTree.Solves t10488 goal := N10488.conclusion
theorem solve10487 : AffineWireTree.Solves t10487 goal := AffineWireTree.combine t10487 l10487 goal solve10488 solve10489
theorem solve10486 : AffineWireTree.Solves t10486 goal := N10486.conclusion
theorem solve10485 : AffineWireTree.Solves t10485 goal := N10485.conclusion
theorem solve10484 : AffineWireTree.Solves t10484 goal := AffineWireTree.combine t10484 l10484 goal solve10485 solve10486
theorem solve10483 : AffineWireTree.Solves t10483 goal := AffineWireTree.combine t10483 l10483 goal solve10484 solve10487
theorem solve10482 : AffineWireTree.Solves t10482 goal := AffineWireTree.combine t10482 l10482 goal solve10483 solve10490
theorem solve10481 : AffineWireTree.Solves t10481 goal := N10481.conclusion
theorem solve10480 : AffineWireTree.Solves t10480 goal := N10480.conclusion
theorem solve10479 : AffineWireTree.Solves t10479 goal := N10479.conclusion
theorem solve10478 : AffineWireTree.Solves t10478 goal := N10478.conclusion
theorem solve10477 : AffineWireTree.Solves t10477 goal := AffineWireTree.combine t10477 l10477 goal solve10478 solve10479
theorem solve10476 : AffineWireTree.Solves t10476 goal := AffineWireTree.combine t10476 l10476 goal solve10477 solve10480
theorem solve10475 : AffineWireTree.Solves t10475 goal := N10475.conclusion
theorem solve10474 : AffineWireTree.Solves t10474 goal := N10474.conclusion
theorem solve10473 : AffineWireTree.Solves t10473 goal := N10473.conclusion
theorem solve10472 : AffineWireTree.Solves t10472 goal := AffineWireTree.combine t10472 l10472 goal solve10473 solve10474
theorem solve10471 : AffineWireTree.Solves t10471 goal := N10471.conclusion
theorem solve10470 : AffineWireTree.Solves t10470 goal := N10470.conclusion
theorem solve10469 : AffineWireTree.Solves t10469 goal := AffineWireTree.combine t10469 l10469 goal solve10470 solve10471
theorem solve10468 : AffineWireTree.Solves t10468 goal := AffineWireTree.combine t10468 l10468 goal solve10469 solve10472
theorem solve10467 : AffineWireTree.Solves t10467 goal := AffineWireTree.combine t10467 l10467 goal solve10468 solve10475
theorem solve10466 : AffineWireTree.Solves t10466 goal := N10466.conclusion
theorem solve10465 : AffineWireTree.Solves t10465 goal := N10465.conclusion
theorem solve10464 : AffineWireTree.Solves t10464 goal := N10464.conclusion
theorem solve10463 : AffineWireTree.Solves t10463 goal := AffineWireTree.combine t10463 l10463 goal solve10464 solve10465
theorem solve10462 : AffineWireTree.Solves t10462 goal := AffineWireTree.combine t10462 l10462 goal solve10463 solve10466
theorem solve10461 : AffineWireTree.Solves t10461 goal := AffineWireTree.combine t10461 l10461 goal solve10462 solve10467
theorem solve10460 : AffineWireTree.Solves t10460 goal := AffineWireTree.combine t10460 l10460 goal solve10461 solve10476
theorem solve10459 : AffineWireTree.Solves t10459 goal := AffineWireTree.combine t10459 l10459 goal solve10460 solve10481
theorem solve10458 : AffineWireTree.Solves t10458 goal := N10458.conclusion
theorem solve10457 : AffineWireTree.Solves t10457 goal := N10457.conclusion
theorem solve10456 : AffineWireTree.Solves t10456 goal := N10456.conclusion
theorem solve10455 : AffineWireTree.Solves t10455 goal := AffineWireTree.combine t10455 l10455 goal solve10456 solve10457
theorem solve10454 : AffineWireTree.Solves t10454 goal := AffineWireTree.combine t10454 l10454 goal solve10455 solve10458
theorem solve10453 : AffineWireTree.Solves t10453 goal := N10453.conclusion
theorem solve10452 : AffineWireTree.Solves t10452 goal := N10452.conclusion
theorem solve10451 : AffineWireTree.Solves t10451 goal := AffineWireTree.combine t10451 l10451 goal solve10452 solve10453
theorem solve10450 : AffineWireTree.Solves t10450 goal := N10450.conclusion
theorem solve10449 : AffineWireTree.Solves t10449 goal := AffineWireTree.combine t10449 l10449 goal solve10450 solve10451
theorem solve10448 : AffineWireTree.Solves t10448 goal := AffineWireTree.combine t10448 l10448 goal solve10449 solve10454
theorem solve10447 : AffineWireTree.Solves t10447 goal := AffineWireTree.combine t10447 l10447 goal solve10448 solve10459
theorem solve10446 : AffineWireTree.Solves t10446 goal := N10446.conclusion
theorem solve10445 : AffineWireTree.Solves t10445 goal := N10445.conclusion
theorem solve10444 : AffineWireTree.Solves t10444 goal := AffineWireTree.combine t10444 l10444 goal solve10445 solve10446
theorem solve10443 : AffineWireTree.Solves t10443 goal := N10443.conclusion
theorem solve10442 : AffineWireTree.Solves t10442 goal := AffineWireTree.combine t10442 l10442 goal solve10443 solve10444
theorem solve10441 : AffineWireTree.Solves t10441 goal := AffineWireTree.combine t10441 l10441 goal solve10442 solve10447
theorem solve10440 : AffineWireTree.Solves t10440 goal := AffineWireTree.combine t10440 l10440 goal solve10441 solve10482
theorem solve10439 : AffineWireTree.Solves t10439 goal := N10439.conclusion
theorem solve10438 : AffineWireTree.Solves t10438 goal := N10438.conclusion
theorem solve10437 : AffineWireTree.Solves t10437 goal := AffineWireTree.combine t10437 l10437 goal solve10438 solve10439
theorem solve10436 : AffineWireTree.Solves t10436 goal := N10436.conclusion
theorem solve10435 : AffineWireTree.Solves t10435 goal := N10435.conclusion
theorem solve10434 : AffineWireTree.Solves t10434 goal := AffineWireTree.combine t10434 l10434 goal solve10435 solve10436
theorem solve10433 : AffineWireTree.Solves t10433 goal := AffineWireTree.combine t10433 l10433 goal solve10434 solve10437
theorem solve10432 : AffineWireTree.Solves t10432 goal := AffineWireTree.combine t10432 l10432 goal solve10433 solve10440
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
    have v8833 : Valid t8833 x := by
      refine push_valid 38 t8832 ⟨l8832, false⟩ x v8832 ?_
      change 0 ≤ evalLinear l8832 x
      rw [e8832]
      exact hpos 5771 (by decide)
    have e8833 : evalLinear l8833 x = signedMass w 4793 := eval_mask w 4793 l8833 (by decide +kernel)
    have v8834 : Valid t8834 x := by
      refine push_valid 38 t8833 ⟨l8833, false⟩ x v8833 ?_
      change 0 ≤ evalLinear l8833 x
      rw [e8833]
      exact hpos 4793 (by decide)
    have e8834 : evalLinear l8834 x = signedMass w 3271 := eval_mask w 3271 l8834 (by decide +kernel)
    have v10430 : Valid t10430 x := by
      refine push_valid 38 t8834 ⟨negLinear l8834, true⟩ x v8834 ?_
      change 0 < evalLinear (negLinear l8834) x
      rw [evalLinear_neg, e8834]
      exact neg_pos.mpr (hneg 3271 (by decide))
    have e10430 : evalLinear l10430 x = signedMass w 4792 := eval_mask w 4792 l10430 (by decide +kernel)
    have v10431 : Valid t10431 x := by
      refine push_valid 38 t10430 ⟨l10430, false⟩ x v10430 ?_
      change 0 ≤ evalLinear l10430 x
      rw [e10430]
      exact hpos 4792 (by decide)
    have e10431 : evalLinear l10431 x = signedMass w 4665 := eval_mask w 4665 l10431 (by decide +kernel)
    have v10432 : Valid t10432 x := by
      refine push_valid 38 t10431 ⟨l10431, false⟩ x v10431 ?_
      change 0 ≤ evalLinear l10431 x
      rw [e10431]
      exact hpos 4665 (by decide)
    exact solve10432 x (fun j => hw.nonneg _) (weights_mass w hw) v10432
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
