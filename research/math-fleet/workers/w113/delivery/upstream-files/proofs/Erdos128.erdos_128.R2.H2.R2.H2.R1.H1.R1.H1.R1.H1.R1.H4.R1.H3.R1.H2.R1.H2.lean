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
def t10519 := AffineClosure.negative t10431 l10431
def l10519 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t10520 := AffineClosure.positive t10519 l10519
def l10520 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t10521 := AffineClosure.positive t10520 l10520
def l10521 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,-1,1,-1,-1,1]
def t10522 := AffineClosure.positive t10521 l10521
def l10522 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t10523 := AffineClosure.positive t10522 l10522
def l10523 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t10524 := AffineClosure.positive t10523 l10523
def t10525 := AffineClosure.negative t10523 l10523
def t10526 := AffineClosure.negative t10522 l10522
def t10527 := AffineClosure.negative t10521 l10521
def l10527 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t10528 := AffineClosure.positive t10527 l10527
def t10529 := AffineClosure.negative t10527 l10527
def t10530 := AffineClosure.negative t10520 l10520
def l10530 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t10531 := AffineClosure.positive t10530 l10530
def l10531 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t10532 := AffineClosure.positive t10531 l10531
def l10532 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t10533 := AffineClosure.positive t10532 l10532
def t10534 := AffineClosure.negative t10532 l10532
def t10535 := AffineClosure.negative t10531 l10531
def t10536 := AffineClosure.negative t10530 l10530
def l10536 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t10537 := AffineClosure.positive t10536 l10536
def t10538 := AffineClosure.negative t10536 l10536
def l10538 : Linear 13 := ![-1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t10539 := AffineClosure.positive t10538 l10538
def l10539 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,1,-1,1,-1,1,1]
def t10540 := AffineClosure.positive t10539 l10539
def l10540 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10541 := AffineClosure.positive t10540 l10540
def t10542 := AffineClosure.negative t10540 l10540
def t10543 := AffineClosure.negative t10539 l10539
def l10543 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t10544 := AffineClosure.positive t10543 l10543
def t10545 := AffineClosure.negative t10543 l10543
def t10546 := AffineClosure.negative t10538 l10538
def l10546 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t10547 := AffineClosure.positive t10546 l10546
def l10547 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t10548 := AffineClosure.positive t10547 l10547
def t10549 := AffineClosure.negative t10547 l10547
def l10549 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10550 := AffineClosure.positive t10549 l10549
def t10551 := AffineClosure.negative t10549 l10549
def t10552 := AffineClosure.negative t10546 l10546
def t10553 := AffineClosure.negative t10519 l10519
def l10553 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t10554 := AffineClosure.positive t10553 l10553
def l10554 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t10555 := AffineClosure.positive t10554 l10554
def l10555 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t10556 := AffineClosure.positive t10555 l10555
def t10557 := AffineClosure.negative t10555 l10555
def t10558 := AffineClosure.negative t10554 l10554
def l10558 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t10559 := AffineClosure.positive t10558 l10558
def t10560 := AffineClosure.negative t10558 l10558
def t10561 := AffineClosure.negative t10553 l10553
def l10561 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t10562 := AffineClosure.positive t10561 l10561
def l10562 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,-1,-1]
def t10563 := AffineClosure.positive t10562 l10562
def l10563 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t10564 := AffineClosure.positive t10563 l10563
def t10565 := AffineClosure.negative t10563 l10563
def t10566 := AffineClosure.negative t10562 l10562
def l10566 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,-1]
def t10567 := AffineClosure.positive t10566 l10566
def t10568 := AffineClosure.negative t10566 l10566
def l10568 : Linear 13 := ![1,-1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t10569 := AffineClosure.positive t10568 l10568
def t10570 := AffineClosure.negative t10568 l10568
def l10570 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t10571 := AffineClosure.positive t10570 l10570
def l10571 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t10572 := AffineClosure.positive t10571 l10571
def t10573 := AffineClosure.negative t10571 l10571
def l10573 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,-1,-1,-1]
def t10574 := AffineClosure.positive t10573 l10573
def t10575 := AffineClosure.negative t10573 l10573
def t10576 := AffineClosure.negative t10570 l10570
def t10577 := AffineClosure.negative t10561 l10561
def l10577 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t10578 := AffineClosure.positive t10577 l10577
def t10579 := AffineClosure.negative t10577 l10577
end W113Vega13.C00

namespace W113Vega13.C00.N10524
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10524
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10524.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x4508fad4d2b60,0x1001020111000,[.raw 2 0x1f7f57f 10 0x12f0201320130012b06]⟩,⟨2,0x1d58052bd5140,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x85308cea9b00,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x16b09a8c65b0,0x110211000111,[.raw 2 0x35f5fd5 10 0x1320130012b06012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10524.length) := [(0x6514c5a3fec80,2,18),(0xb682710254d0,2,39),(0xde23b1cbd60,2,42),(0x218dad29aa8e0,2,44),(0x14d3a38f11b730,2,46),(0x49fc3e8a534d0,4,44),(0x2991c252c1c1c0,4,46),(0x2c8fc6c79ff20,11,50),(0x2b7332861f9d0,13,47),(0x1b98786565a40,13,49),(0x104a071760450,13,51),(0x1883c122b3040,13,53),(0x11d9014f4740,14,14),(0xb76870bdc820,14,44),(0x23e6be8d859c0,14,49),(0x268acedd233d6,14,52),(0x20d85e4f684b0,15,44),(0x340e956704e40,15,46),(0x2fdb2f33d3f0,16,50),(0x61f89a710a80,17,29),(0x1617d5cf1cca0,17,36),(0x97fcaab697e0,18,36),(0x4985ea6d420,18,48),(0x137c57dbdaad0,19,53),(0x718d28d59a40,20,35),(0x381f21d120590,21,43),(0x51baf0fb02f0,21,46),(0x443c9a4212f2c,22,35),(0x5422e5a6da2c0,22,36),(0xa960e00bb5e0,23,35),(0xaac6152ff4aa0,24,35),(0x68e71bb55020,24,52),(0x7bab4fc0a380,25,29),(0x33e463267e40,25,33),(0xdcb4d8b65ffc0,25,35),(0x241f972d12cc0,25,44),(0x4d2316bb605d0,25,46),(0x81baf7e03ba0,25,47),(0x34738ddaa810,25,51),(0x127d031bcd20,25,53),(0x1de9fc6b2e51c,26,36),(0xfeb43514530,26,53),(0x2270da734210,27,42),(0x187517eb54c6e,27,52),(0xb28a1a332640,28,36),(0x1197fa0910f40,29,29),(0x51b544ab5040,29,32),(0xbbd0048b790,29,42),(0x2bfbf116aa620,29,47),(0x4333a05a3ced0,29,53),(0x1ddd919185840,31,35),(0xc066bc351c408,31,36),(0x24d2c9487ce30,31,50),(0x962d1c694df14,32,35),(0x178037e337f0,32,42),(0x174388a44f1f0,32,43),(0xc046a10546c00,33,35),(0xe7867a29e440,33,36),(0x2a14037689780,33,43),(0x23bbbff403f00,33,44),(0x10f8216208ac0,33,49),(0x10f8216208ac0,33,51),(0x35779699bae0,35,38),(0x43d1dfcd48d60,35,43),(0x1068f6845ac9e2,35,44),(0xd1aff994e686,36,39),(0x79469ed95c7b4,36,44),(0x150e8db097fcd2,36,46),(0x1113d1119c9602,36,49),(0x35ef90fd8c204,36,50),(0x116b40dd97ff14,36,51),(0x1f744df85380,39,48),(0x53ec162aa68,39,52),(0x1c479d4b5948,42,48),(0x274fdcae6b38,42,50),(0x2f479a8d24d1,42,52),(0x23ee1697b75d8,43,51),(0x358a670f93748,46,48),(0x167c39023119b,46,52),(0x7cd89359d6e10,47,53),(0x4963b5309d520,48,50),(0x260580536ceb8,49,49),(0x59576cca7cf0,49,50),(0x56be2d96a8e98,49,53),(0xbb8f9af1ffb18,50,53),(0x47fe0034ed588,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t10524 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10524

namespace W113Vega13.C00.N10525
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10525
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10525.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x200ac9d399b1063c,0x1001020111000,[.raw 2 0x1f7f57f 28 0x12f02373537323730012a6e240a210a1f0a1b0a190a0f160e01a017]⟩,⟨2,0x7323e82c34edeb0,0x11021000011,[.raw 2 0x3d7dff5 12 0x1350201320130012f020c08]⟩,⟨2,0x64de46142ea66fa,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f02240202060135020b04]⟩,⟨2,0xb5ad5cb5776fbc,0x100120111100,[.raw 2 0x37df55f 10 0x1320130012f06012b02]⟩,⟨2,0x778bbaf850dafa0,0x1002100111000,[.raw 2 0x1fdf57f 23 0x12e020535053405320531052f0220021d021b040e0f13]⟩,⟨2,0xe480b3e1eeca82,0x1102100111000,[.raw 2 0x17df57f 10 0x12e020b040135020204]⟩,⟨2,0x7c36bbf965b63a,0x1102100111100,[.raw 2 0x17df55f 10 0x12e020b020206013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10525.length) := [(0x9f9ea5e1a52ac18,1,32),(0x267c9ef3f4c5c90,2,18),(0xf8095304ed1490,2,42),(0x6b42f18a7237c98,2,51),(0x28284040acd89cfe4,4,46),(0x4cbd86349b0f464,11,50),(0x66e5f8b0e63d270,12,15),(0xb0b0883818cdd7c,12,17),(0xe2fea149ffc7494,12,24),(0x2607415802f95ccc,12,26),(0x2f8d3fd842275d14,12,33),(0x3a6e82bbfa19c3fa,12,44),(0xc9a829ab3f957820,12,47),(0x829736c4e193fbc4,12,50),(0x57ad5581465c232c,12,51),(0x6397e1ff00003b60,13,35),(0xa297ae795f06ed4,14,14),(0xa970294b717e4,14,21),(0xc951547aebd12d8,14,29),(0x15eec3391f04040,14,33),(0x1039e2839088ae6,14,39),(0x85d5eeedcc4a786,14,43),(0x1600e9fa9f209348,14,48),(0xae1d8551cb428f6,14,49),(0xaabc6b00e45430,17,33),(0x31010213e8726840,17,34),(0x59e32e168b65240,17,36),(0x312d69e9625ca6c,19,46),(0x113feecfd0f110,19,49),(0x1cb1401b254db900,20,35),(0x14f90e0be31457c,20,52),(0x36788be909073910,22,35),(0x27884384c6609404,22,36),(0x4636b4e44e49e94,22,52),(0x14125d048ef37bd4,23,35),(0x347c69d779489c,24,46),(0x19938393702c266,24,52),(0x3b5803c2ea4fe68,25,33),(0xf1c08a68246eedc,25,35),(0x864fd287149bcb4,25,46),(0x1f3e8b7dda46341c,26,35),(0x190b9fd58f916cf6,27,52),(0x20f8f048430c9924,28,36),(0x351cc58ca1499b8,29,32),(0x5e02697ab38d0,29,39),(0x8446a3ce185c46,29,42),(0xcdb14b26970b210,29,46),(0x67aa4f30b2fd6d0,29,51),(0x4d42eeaa1f7982c,29,52),(0xa57f0153d3e6d00,30,35),(0x190a520aa40f41f4,31,35),(0x40ad550c3c403608,31,36),(0x3494e4d6e690ae0,32,33),(0xbfc19b8478cdbbc,32,36),(0x517362f4ec2680,32,39),(0x3299b371c5caf4c,32,43),(0x16d1348daa0e200,32,52),(0x30589d05fe5dd048,33,35),(0x2c0875e6e446eec8,33,36),(0x6643219b73e117a,33,47),(0x9e9e44a1425f964,33,49),(0xb23def69cae0bb4,33,51),(0x294810ecf475f4f0,34,50),(0x48e0302ed4ef3e2,35,38),(0xd80df5d905f036,35,39),(0xde7c77bd38a3246,36,39),(0xdc324ce17a890f50,36,44),(0x44a4b2bab99ab8e2,36,50),(0x104a8548ef54aa2a,36,51),(0x5c8d6ef7cfaaf3,38,52),(0x112ae7235a9716c,42,52),(0x208593eba0947a3,46,46),(0x625f28a232fe08da,46,48),(0x1d1a3ad74016b8b6,46,52),(0x1528d0e19e27497e,48,50),(0x82ede1a51c0f9d8,49,50),(0x114e6192e0fec9c6,50,50),(0x4c4a5eab6fb06f2,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3e3a8b666fcd4a4,![1,1,0,1,1,-1,4,-2,-1,-1,0,-2,2]),(0x27ff58225212540,![1,4,-2,-1,-1,0,1,1,0,0,-2,0,-4]),(0x66965043b5ee5c0,![0,2,0,3,4,-2,-4,1,-2,-2,1,1,1])]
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
theorem conclusion : AffineWireTree.Solves t10525 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10525

namespace W113Vega13.C00.N10526
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10526.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x86ec0,0x1001020111000,[.raw 2 0x1f7f57f 10 0x12f0201320130012b06]⟩,⟨2,0x44518,0x120100111100,[.raw 2 0x37df55f 10 0x1340222020206012b02]⟩,⟨2,15560,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e0201320130012b06]⟩,⟨2,97928,0x1001100112000,[.raw 2 0x1f5f5ff 10 0x12e0201320131012b06]⟩,⟨2,16082,0x1021010100111,[.raw 2 0x1f777d5 10 0x12b0222020206013402]⟩,⟨2,37956,0x110011002111,[.raw 2 0x35f5fd5 10 0x1320131012b06012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10526.length) := [(4224,0,0),(8412,0,1),(8485,0,2),(8755,0,3),(9129,0,4),(8611,0,5),(8491,0,6),(8528,0,7),(8633,0,8),(8702,0,9),(8620,0,10),(8704,0,11),(8533,0,12),(0x3f53d,0,49),(3922,1,1),(8915,1,2),(8363,1,3),(8183,1,4),(9100,1,5),(8599,1,6),(8600,1,7),(9059,1,8),(9077,1,9),(8612,1,10),(8252,1,11),(8193,1,12),(0xb23e0,1,14),(0x7983d,1,36),(0x9c3fd,1,47),(0x30dac,1,52),(3974,2,2),(8996,2,3),(10056,2,4),(8164,2,5),(8409,2,6),(8389,2,7),(8258,2,8),(8484,2,9),(8639,2,10),(0x35a56f,2,11),(8734,2,12),(70582,2,19),(0xeac3e,2,34),(0x2ebfb,2,39),(12150,2,42),(0x714c1,2,50),(3232,3,3),(6728,3,4),(9852,3,5),(8921,3,6),(8837,3,7),(9721,3,8),(9715,3,9),(8975,3,10),(8729,3,11),(8434,3,12),(0x12ddc1,3,36),(2480,4,4),(10290,4,5),(9348,4,6),(9123,4,7),(10128,4,8),(9605,4,9),(8825,4,10),(0x29bd61,4,11),(8198,4,12),(0xc93241,4,46),(0x2773ce,4,50),(3837,5,5),(8430,5,6),(8608,5,7),(7769,5,8),(7954,5,9),(8596,5,10),(9122,5,11),(9130,5,12),(4250,6,6),(8567,6,7),(8456,6,8),(8584,6,9),(8630,6,10),(8814,6,11),(8678,6,12),(4210,7,7),(8651,7,8),(8669,7,9),(8564,7,10),(8620,7,11),(8409,7,12),(3910,8,8),(8036,8,9),(8602,8,10),(9076,8,11),(9163,8,12),(4024,9,9),(8595,9,10),(8865,9,11),(9000,9,12),(4282,10,10),(8476,10,11),(8523,10,12),(3927,11,11),(8143,11,12),(0x262c6,11,29),(4004,12,12),(0x1740e1,12,47),(0x598ec,12,50),(0xd0838,12,52),(0x74921,13,49),(0x2a746,13,50),(14300,14,19),(57730,14,29),(15701,14,42),(0x75cc8,14,44),(33468,14,49),(0xb1309,14,51),(15450,19,32),(5606,19,48),(0x5d8a4,21,34),(0x9993e,22,36),(92446,24,34),(0x8b84e,24,35),(0x1ca8f,25,34),(0x2bf0e,25,35),(0x453d4,25,46),(16219,25,48),(0x2d60ff,26,35),(0x3ff43,26,36),(33345,26,50),(0x25614,28,36),(0x4aa76,29,35),(0x469f9,29,36),(1830,29,42),(0x278e4,29,46),(34293,29,47),(21566,30,34),(0x35a97,30,35),(0xbd092,31,35),(0x1f93b0,31,36),(0x12bbd0,32,35),(20609,32,46),(0x403ac,33,35),(0x21dd2,33,49),(0x1b972,33,50),(40107,34,42),(0x1c048b,34,46),(0x2c407,34,48),(0x21edf,34,50),(0x26b72,34,51),(0x1cde92,35,46),(0x6fd8e,35,49),(0xcb261,35,50),(0x492619,35,52),(0x210d7,36,39),(0x1e5e38,36,44),(0x30a160,36,46),(0x403431,36,49),(0x362774,36,50),(0x36db8b,36,51),(1353,42,42),(0x2c7b4,43,46),(0x2bb30,43,49),(0x42709,44,49),(0x2f4b5,44,50),(42947,46,46),(0x7b21e,46,52),(58586,47,52),(78365,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(446,![2,-2,0,1,-4,1,0,0,1,0,1,-3,-1]),(23859,![3,1,-1,4,2,-2,2,-2,-2,-3,1,-2,2]),(35771,![1,2,-2,-4,0,2,4,-2,2,-2,0,0,-2]),(608,![12,12,10,-2,-40,19,12,-7,19,3,-8,-28,-18]),(544,![4,27,-15,26,40,-26,-3,0,-24,-21,0,18,19]),(413,![11,-4,37,40,-30,-10,8,19,-13,-20,-4,-22,14])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t10526 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10526

namespace W113Vega13.C00.N10528
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10528.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xa27a959a27664,0x1001010100120,[.raw 2 0x1f777df 21 0x134020531052f052c14240a230421041d02120f11]⟩,⟨2,0x1117fe36231c9c,0x1001020111000,[.raw 2 0x1f7f57f 23 0x12f0205330532052b0a240220021f021b0219020e0f13]⟩,⟨2,0x92ed7d6b152a,0x100120111100,[.raw 2 0x37df55f 10 0x1320130012f06012b02]⟩,⟨2,0x4eaf4814e6898,0x110011002111,[.raw 2 0x35f5fd5 10 0x1320131012b06012e02]⟩,⟨2,0x4611506652474,0x1011021000011,[.raw 2 0x1d7dff5 10 0x12b0201320130012f06]⟩,⟨2,0x63fffcc0ee0c,0x100100211101,[.raw 2 0x37dfd5d 12 0x132020130012e012b022308]⟩,⟨2,0x4a25dbc5ddbb6,0x100100111102,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0xfa0875e17eb4,0x110101011021,[.raw 2 0x35ddd7d 21 0x531052f052c14240a230421041d02120f11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10528.length) := [(0x29d66db7f23a80,2,18),(0x561ffa779714a8,2,35),(0x25da9830938b18,2,51),(0x3c7c5052df4f48,4,46),(0x257d7cf034190c,10,47),(0x1f7056a54b76d0,11,14),(0x576cd5ce2d2518,12,33),(0x5e3530ce9e7220,12,47),(0x7a5019ab6b320,12,52),(0x37c5a8100518,13,13),(0x98105ed986f8,13,14),(0x2a114214b77b8,13,29),(0xd7ed4f9acf8,13,33),(0x23fa1cb2d34338,13,46),(0x15f4f9be6c763c,13,47),(0x542bd03356e18,13,49),(0x71a582b286ab0,14,19),(0xc2f527c81248,14,25),(0x1d75df03ece800,14,35),(0x1a1ac3da8d85ec,14,44),(0x4fb92522a1f2c,14,49),(0x24a7191583c58,14,52),(0x1fc81524c99fc,15,52),(0x15e5691ff9b644,16,50),(0x27a7560723e390,17,36),(0x9580733c1adf4,17,46),(0x96ea4891c5ffc,17,51),(0x16eb4ba051000,18,25),(0xfe7d68c2e320,18,32),(0x277c89ddfd25e0,21,35),(0x1a81f160aa8cf8,22,36),(0xd02624602cc10,22,47),(0x133179732a04dc,22,51),(0x44b9d8deb453d8,24,35),(0x1236fca0e2fe38,24,36),(0x369ee6c9ab44,24,42),(0xbccc3692bb5ec,24,46),(0xf95e22db83ddc,24,51),(0x16d944f7b9e00,25,29),(0x1bc61d4c6e8d40,25,35),(0xe8fef8d9e3ef8,25,44),(0x75579925b774c,25,46),(0x666f518182e6c,25,52),(0x14ca52fd0bc50,26,35),(0x817c2d7443b26,26,50),(0x124532a573d410,27,36),(0x3f21fdd995b0,27,42),(0x1129d15781e1c,28,50),(0x3a770877d90d0,29,29),(0x281b63821a440,29,47),(0x27f55b13cece4,29,50),(0x17d344e2325e8,30,50),(0x84af4bfc78ec0,31,36),(0x9d1ee2bbf5352,31,43),(0x17b64cf36f0af0,32,35),(0x30a5b53daf18,32,42),(0x97931fc387f10,32,44),(0x1ae17a38fff81c,32,46),(0xdc40b499eb198,33,35),(0x6a0e31a9845c8,33,47),(0x17e9c02c1e7a10,33,49),(0xdb873f13c4fbc,33,50),(0x4246d377445448,35,49),(0x1a46273857994,36,39),(0x7c7ecb5e86b0d0,36,44),(0x20b9f494c541e0,36,49),(0x4635ab5381f4,36,52),(0xe87e7bf70190,38,52),(0x4d7ea5f46155,40,50),(0x6816b70053c2,41,50),(0x15457d1e3808,42,42),(0x18f0f6bf40fc,42,52),(0x6698411dd4f55,43,49),(0x110e2e96122242,44,47),(0x30cd90e49dd3c,44,51),(0x4954cfa7d0736a,46,47),(0x2629230b9075ea,46,50),(0x1c18a6c822b476,46,51),(0x24a15ed5daa80a,46,52),(0x27d40c4e30a7c7,47,50),(0x1c51301d85718a,49,51),(0xc0e9877262823,50,50),(0x10ea13edc2bcc,51,52),(0xbaa38aca233f8,52,52)]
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
theorem conclusion : AffineWireTree.Solves t10528 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10528

namespace W113Vega13.C00.N10529
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10529
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10529.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x7aa21,0x1001020111000,[.raw 2 0x1f7f57f 25 0x12f0205340533053205300a24021f021b02190215020e1415]⟩,⟨2,0x51056,0x120100111100,[.raw 2 0x37df55f 14 0x1340133012e022302020a012b02]⟩,⟨2,5475,0x1021011000011,[.raw 2 0x1f75ff5 14 0x12b0201340133012e022302020a]⟩,⟨2,0x209b0,0x1001100112000,[.raw 2 0x1f5f5ff 10 0x12e0201320131012b06]⟩,⟨2,5766,0x1021010100110,[.raw 2 0x1f777d7 14 0x133012e012b022302020a013402]⟩,⟨2,21041,0x110011002111,[.raw 2 0x35f5fd5 10 0x1320131012b06012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10529.length) := [(24739,0,0),(49277,0,1),(49890,0,2),(48814,0,3),(49952,0,4),(50412,0,5),(49313,0,6),(49502,0,7),(50449,0,8),(51033,0,9),(49535,0,10),(50323,0,11),(49920,0,12),(25034,1,1),(50056,1,2),(49174,1,3),(49690,1,4),(49898,1,5),(50540,1,6),(49979,1,7),(49922,1,8),(49837,1,9),(50178,1,10),(50162,1,11),(48917,1,12),(0x36d15,1,14),(40703,1,51),(24974,2,2),(49783,2,3),(49729,2,4),(49817,2,5),(50129,2,6),(50006,2,7),(49836,2,8),(49706,2,9),(50044,2,10),(49981,2,11),(49762,2,12),(0x198acb,2,18),(79474,2,39),(96546,2,42),(0x4dde2,2,44),(0x70eb6,2,50),(0x215aab,2,51),(24616,3,3),(50782,3,4),(50204,3,5),(49553,3,6),(49322,3,7),(50158,3,8),(50707,3,9),(49498,3,10),(50147,3,11),(48927,3,12),(0x33280f,3,36),(25191,4,4),(49803,4,5),(49605,4,6),(49689,4,7),(49727,4,8),(49692,4,9),(49658,4,10),(49427,4,11),(49951,4,12),(0x9eb35c,4,46),(0x259ea9,4,49),(0x19863a,4,50),(24950,5,5),(49523,5,6),(49959,5,7),(49870,5,8),(49910,5,9),(49763,5,10),(49790,5,11),(50730,5,12),(25555,6,6),(50295,6,7),(49551,6,8),(49085,6,9),(50520,6,10),(50066,6,11),(48573,6,12),(24965,7,7),(49972,7,8),(49938,7,9),(50068,7,10),(50110,7,11),(49292,7,12),(0x1d3c19,7,35),(24937,8,8),(49892,8,9),(49808,8,10),(49825,8,11),(50717,8,12),(24968,9,9),(49583,9,10),(49535,9,11),(51599,9,12),(25109,10,10),(50059,10,11),(49139,10,12),(24842,11,11),(50159,11,12),(0x1939b,11,29),(8409,11,33),(0x1cd90b,11,52),(25407,12,12),(0x72efa,12,44),(0x22b202,12,46),(0x1f471b,12,49),(17635,14,19),(1882,14,25),(0x2d0d7,14,31),(54106,14,46),(0x61b2e,15,35),(0x23c67,15,46),(0x18a81,17,43),(75061,17,44),(0x1cba8,18,25),(11322,18,29),(17679,19,25),(2392,19,29),(56849,19,52),(44395,21,36),(1242,21,42),(61920,21,50),(0x1eeac,21,51),(0x492ea,22,36),(366,23,36),(0x1637e1,24,35),(0x23b91,24,46),(0xb9059,25,35),(56078,25,36),(1713,25,39),(8972,25,44),(0x103cf7,25,46),(5317,25,49),(0x57629,25,50),(0x543ef,25,51),(0xbced0,26,35),(0x256ad,26,36),(0x19dc1,26,50),(0x4165f,27,36),(0x557e9,27,51),(0x6cfa3,28,36),(0x4dc8c,29,46),(0x78d56,30,35),(0x2627e0,31,36),(0xd666e,32,35),(48080,32,44),(0xdf57b,32,46),(0x63d11,32,50),(0x220694,33,35),(16306,33,47),(0x23f74,33,49),(0x535e5,33,50),(25303,33,51),(0x736c0,34,46),(13920,35,41),(0x90a51,35,50),(0xbbe9c,35,51),(0x408467,36,46),(0x340478,36,49),(0x1b4185,36,50),(723,42,42),(0x1d86b,44,47),(0x1203e1,46,50),(0x23fab9,46,51),(0x42f74,47,49),(0xba22a,47,50),(0x5ca89,49,51),(0x1028ed,50,51),(99924,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1862,![12,-3,11,0,-40,20,8,-5,20,4,1,-29,-10]),(955,![29,15,-2,40,-6,-14,2,11,-14,-29,5,-15,27]),(1258,![17,-19,-6,3,4,12,-36,-11,12,27,-18,-2,40])]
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
theorem conclusion : AffineWireTree.Solves t10529 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10529

namespace W113Vega13.C00.N10533
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10533
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10533.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x40e0786be9293190,0x1001010121000,[.raw 2 0x1f7777f 19 0x12f02053505330a2404210220021d020e0a0f]⟩,⟨2,0x591d8354ff1b30b8,0x1001010120001,[.raw 2 0x1f777fd 19 0x133020535053105300a2e06210220020d0f0f]⟩,⟨2,0xce0ba94f4b74bac,0x1001020110001,[.raw 2 0x1f7f5fd 19 0x1330205311e30192f052e01270a210c1f3c0f]⟩,⟨2,0x65990e01a26961d8,0x1001010100120,[.raw 2 0x1f777df 21 0x135020531052f052c14240a230421041d02120f11]⟩,⟨2,0x25d1e179cd88ad30,0x1001010200110,[.raw 2 0x1f77fd7 21 0x135020533052c0a240a230420021f021d02120a11]⟩,⟨2,0x1b649ebbfef513ac,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12e020534053305300a240220041f021d020e0f11]⟩,⟨2,0x7fc33bd31cc6c4fc,0x1001100112000,[.raw 2 0x1f5f5ff 8 0x12e020131020004]⟩,⟨2,0x5536ecd107f0018,0x1001100211000,[.raw 2 0x1f5fd7f 23 0x12e020534053305300a241e230220041f021d020e0f13]⟩,⟨2,0xc8ff57e24957b18,0x1021010001011,[.raw 2 0x1f77f75 17 0x12c02053505330a240620021d020e0a0d]⟩,⟨2,0x2237e59e3ef7f79c,0x110011020111,[.raw 2 0x35f5fd5 21 0x5350f330a310a2404210220021d020e0a11012e02]⟩,⟨2,0xa679022a33cbec,0x110011200111,[.raw 2 0x35f5fd5 23 0x534053305300a241e230220041f021d020e0f13012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10533.length) := [(0x2d3f0f33f61a1558,2,13),(0x5394a61894ab49e8,2,15),(0x250662b748050c70,2,16),(0x593abd8f14905c50,11,17),(0x139dd055316fcb2d8,11,18),(0x143aaac4dd26a3428,11,22),(0x151af02724b376920,12,26),(0x352d8c4609daf9c90,12,33),(0x679875f5ffb975d0,13,14),(0x2fecdaaec010a048,13,44),(0x459d1bf46ea2234c,13,46),(0x7926ff5c1636048,14,16),(0x19c65832e3407bd8,14,19),(0x1b62f1c551f7d880,14,32),(0x2aa6df7699319350,14,33),(0xa5fdd0d2d67cfa38,14,35),(0x197d936c9ef973058,14,36),(0x1b5617c715c52c1c,14,46),(0xcc5107077659004,14,47),(0x38af74176a1bb00,15,17),(0x4785b1953ab73a0,15,33),(0x1c54e5dd3b41b9540,15,35),(0x34a04ee2fd7d937c,15,44),(0x1b463c547a767e60,16,32),(0x7fafd5af83726914,16,49),(0x178b8ebe0d7fd200,17,32),(0x5789c97ea9d27ff8,17,34),(0x150651675bbcb5400,17,35),(0x368c3c9c5d0d63a0,17,36),(0xe7d2197f596416b0,17,46),(0x4c994580e5f13c2c,17,50),(0x8173ac3da9bf8938,18,50),(0x378a2e397bb05b0,19,32),(0x10edb9cf6c2b395c,19,53),(0x8292f462b8f191ac,20,51),(0xe8812748844349b0,21,35),(0x6eb3cdd9360ee4e4,21,49),(0x26d8347c36f62198,21,53),(0xb51209bc85779eb8,22,36),(0xa6566674631f57e4,22,50),(0x3d57b94dd6299a10,22,53),(0x447a1661ffc4a21c,23,49),(0x42a9c0e0f7d6d780,23,51),(0x9bad49409206f120,24,34),(0x1e2f235c26ce27080,24,35),(0x25912bc46b4105278,24,36),(0xa121802e3a4856ec,26,51),(0x38d395104e7a7b0,27,29),(0xd60f969ed23cbb10,27,34),(0x21e05e9e57f26f60,27,36),(0xb622a0acd87fe064,27,51),(0x12b233160daad8020,28,36),(0xc3b82167f691108,28,48),(0x6b07cb4f691e5d88,28,50),(0x1c4202f274c4ef38,28,51),(0x3f0d16aed20521d0,29,29),(0x439224e60d1e10e8,29,32),(0xa733f95958ab3e80,29,46),(0x61b1a33dba039964,29,53),(0x2c7906d2a56cf47c8,31,36),(0x4c3c7c43dc3d21b8,31,49),(0x76a7e2e3329e9f0,31,50),(0x5c18a693d217038,32,32),(0x228ffad4a24ba6f8,32,33),(0x854b97ed8953148,32,42),(0x674566db35c2c46c,33,33),(0x1206ed6dafb862c88,33,35),(0x74f02593c77b73a8,33,51),(0x476cef162940eb0,36,38),(0x8e3a501a3bd4cca4,36,49),(0x5e11abe7542ea7a,38,46),(0x59671dfa8965088,39,50),(0xfacde029f438702,39,51),(0x448991e882635d,40,40),(0x22de101673efd66c,40,51),(0x3cf1bbe013fc1e8,41,51),(0x1c366f4fceec34d6,41,53),(0x67249d786bd14e0,42,49),(0x1d00d83c23ef056,42,53),(0xf8d1adb00aabb593,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t10533 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10533

namespace W113Vega13.C00.N10534
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10534
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10534.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x408ba,0x1001020111000,[.raw 2 0x1f7f57f 21 0x12f020534053305300a240220041f021d020e0f11]⟩,⟨2,0x39874,0x1001020110001,[.raw 2 0x1f7f5fd 19 0x1330205311e30192f052e01270a210c1f3c0f]⟩,⟨2,0x18760,0x1001010200111,[.raw 2 0x1f77fd5 12 0x1340201350130012e022308]⟩,⟨2,0x1aca6,0x1001010100112,[.raw 2 0x1f777d7 6 0x13402013502]⟩,⟨2,0x3082b,0x1001100112000,[.raw 2 0x1f5f5ff 10 0x12e0201350134013106]⟩,⟨2,24440,0x110101211000,[.raw 2 0x35ddd7f 12 0x1350130012e022308013402]⟩,⟨2,66921,0x110011002111,[.raw 2 0x35f5fd5 10 0x1350134013106012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10534.length) := [(11336,0,0),(22046,0,1),(22578,0,2),(22260,0,3),(21742,0,4),(23175,0,5),(22502,0,6),(24001,0,7),(23214,0,8),(22753,0,9),(23182,0,10),(0x72904a,0,11),(21962,0,12),(11009,1,1),(23030,1,2),(22032,1,3),(21832,1,4),(23381,1,5),(22540,1,6),(23991,1,7),(23386,1,8),(23031,1,9),(22846,1,10),(23476,1,11),(22148,1,12),(11767,2,2),(22507,2,3),(22687,2,4),(22937,2,5),(22862,2,6),(22835,2,7),(22895,2,8),(23044,2,9),(22454,2,10),(22726,2,11),(0xce8150,2,12),(38285,2,34),(0x107139,2,46),(11376,3,3),(22229,3,4),(23212,3,5),(22714,3,6),(23370,3,7),(23220,3,8),(22883,3,9),(22906,3,10),(23173,3,11),(22541,3,12),(11151,4,4),(23409,4,5),(22606,4,6),(23652,4,7),(23432,4,8),(23020,4,9),(22944,4,10),(23357,4,11),(22141,4,12),(0x328f74,4,46),(11252,5,5),(23021,5,6),(22098,5,7),(22474,5,8),(22778,5,9),(22693,5,10),(22403,5,11),(23343,5,12),(11394,6,6),(23002,6,7),(22998,6,8),(22915,6,9),(22762,6,10),(22888,6,11),(22794,6,12),(0x6670c,6,34),(10948,7,7),(22082,7,8),(22576,7,9),(22797,7,10),(22287,7,11),(23328,7,12),(11246,8,8),(22756,8,9),(22677,8,10),(22389,8,11),(23320,8,12),(11446,9,9),(22664,9,10),(22676,9,11),(23085,9,12),(0x154e74,9,34),(11532,10,10),(22794,10,11),(22584,10,12),(11261,11,11),(23078,11,12),(0x10f07d,11,14),(0x743d2,11,17),(18124,11,18),(83316,11,21),(0x32556,11,29),(0x113e82,11,32),(0x159ee0,11,46),(0x38e80,11,53),(11455,12,12),(0x4d642,12,29),(0x3fee9,12,33),(0x95aaf,12,44),(0x318eca,12,46),(0x2e4745,12,47),(0x20b781,12,51),(88527,12,53),(23076,14,19),(0x5e5eb,14,29),(0xa72d5,14,35),(0x256b7b,14,36),(0x536ae,14,44),(0x101443,14,49),(0x5f298,14,50),(0x3ca00,14,51),(0x56294,14,52),(0x12b13e,15,35),(0xb2242,17,35),(0x224b4,17,50),(63918,18,36),(0x3d645,18,50),(0x28c27,21,35),(0x19f25,22,50),(0x44585,24,34),(0x7c8d5,24,35),(59262,24,50),(0x52dd4,25,35),(0x4a24c,26,35),(0x20843,26,51),(57549,27,34),(0x3109c,27,50),(0x43e3d,28,50),(0x59c2e,29,34),(0x69577,29,46),(0x65a30,29,51),(0x21ae37,31,36),(58532,31,50),(0x48c81,32,36),(0x2722d,32,50),(45854,33,34),(0x4e113,33,35),(0x8dd47,33,51),(0x2a9a37,34,46),(0x1bf677,34,49),(0xf519a,34,52),(0x9c56e,35,43),(0x18f2d7,35,48),(47069,35,49),(0x106fcb,35,50),(0x4fb45,35,52),(83298,36,39),(0x157129,36,44),(0x1573d9,36,49),(0x6301b,36,53),(0x5ae23,44,49),(0x67aae,44,51),(0x258cb6,46,48),(0x1ca7ba,46,51),(0x1245f0,48,52),(0x640c1,49,52),(0x112f96,51,51),(0x61d4e,51,52),(0x64233,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(284,![5,-33,-12,5,-40,13,0,16,13,-6,12,2,-1]),(1190,![30,15,-27,40,-5,-15,-4,-1,-15,-13,-4,9,14]),(661,![31,40,1,22,37,-24,8,-38,-24,-6,-5,-20,22]),(10472,![1,2,-2,-4,0,2,2,-4,2,3,-2,2,-1]),(43,![36,3,-33,-5,2,-13,-10,15,-13,-16,30,10,-40]),(1219,![30,29,40,-25,-29,-7,-7,21,-7,3,-12,2,3])]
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
theorem conclusion : AffineWireTree.Solves t10534 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10534

namespace W113Vega13.C00.N10535
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10535
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10535.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x365cc,0x1001020111000,[.raw 2 0x1f7f57f 21 0x12f020533053014240a230221021f041b020e1411]⟩,⟨2,64607,0x1001010120001,[.raw 2 0x1f777fd 10 0x1330201340202020106]⟩,⟨2,0x1e5cc,0x1001020110001,[.raw 2 0x1f7f5fd 28 0x1330219343c3123300a2e02270a21221f0a1d0a1914180a1001aa17]⟩,⟨2,0x36963,0x1001100112000,[.raw 2 0x1f5f5ff 8 0x12e020131020004]⟩,⟨2,43798,0x110101021100,[.raw 2 0x35ddf5f 10 0x1340202040133020104]⟩,⟨2,48117,0x110101021000,[.raw 2 0x35ddf7f 10 0x1340201330202020106]⟩,⟨2,96269,0x1021010100111,[.raw 2 0x1f777d5 23 0x53305320a241422021d04160215020e14021413013402]⟩,⟨2,0x18c24,0x120100111100,[.raw 2 0x37df55f 10 0x1340222020206012b02]⟩,⟨2,9024,0x110121001110,[.raw 2 0x35ddf57 28 0x19343c3123300a2e02270a21221f0a1d0a1914180a1001aa17013302]⟩,⟨2,66155,0x110011002111,[.raw 2 0x35f5fd5 8 0x131020004012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10535.length) := [(8159,0,0),(17485,0,1),(15150,0,2),(15824,0,3),(15701,0,4),(15378,0,5),(16232,0,6),(15337,0,7),(15430,0,8),(15454,0,9),(14918,0,10),(0x13efee,0,11),(0x295b3b,0,12),(0x11aebb,0,50),(0x315a4,0,51),(8278,1,1),(15127,1,2),(16455,1,3),(16992,1,4),(14618,1,5),(15672,1,6),(14100,1,7),(14646,1,8),(15260,1,9),(16347,1,10),(15879,1,11),(15912,1,12),(0x6f1c07,1,35),(8363,2,2),(15712,2,3),(15243,2,4),(15440,2,5),(15222,2,6),(16645,2,7),(15428,2,8),(15732,2,9),(15412,2,10),(0x26bdf4,2,11),(16407,2,12),(0x3cb412,2,36),(0x474c2b,2,46),(0xc2cd6,2,48),(0xca70c,2,49),(7327,3,3),(15857,3,4),(16525,3,5),(15578,3,6),(15115,3,7),(16495,3,8),(16387,3,9),(14076,3,10),(15510,3,11),(15182,3,12),(0x59f246,3,36),(7855,4,4),(16099,4,5),(15367,4,6),(15982,4,7),(16036,4,8),(15705,4,9),(13979,4,10),(14883,4,11),(14993,4,12),(0x2fa6ed,4,46),(7645,5,5),(15098,5,6),(15577,5,7),(15265,5,8),(15192,5,9),(16440,5,10),(15521,5,11),(16057,5,12),(7775,6,6),(16056,6,7),(15152,6,8),(15293,6,9),(16286,6,10),(15651,6,11),(15508,6,12),(7122,7,7),(15561,7,8),(16026,7,9),(16823,7,10),(16759,7,11),(16598,7,12),(7647,8,8),(15169,8,9),(16441,8,10),(15575,8,11),(16034,8,12),(7687,9,9),(15967,9,10),(15551,9,11),(16093,9,12),(46520,9,35),(7332,10,10),(15226,10,11),(14454,10,12),(7806,11,11),(0x5c07c,11,12),(0x2ccfa,11,19),(58374,11,26),(0x15c4c0,11,33),(0x2597a6,11,46),(0x13e286,11,51),(7838,12,12),(0x68cd3,12,26),(0x219713,12,46),(10669,14,17),(30707,14,19),(0x1b5cd,14,24),(31081,14,25),(42072,14,26),(28053,14,27),(14962,14,31),(0x4017a,14,34),(17247,14,39),(1123,14,42),(0x83dad,14,49),(0x7f27a,15,35),(0x2e441,16,35),(0x63ca0,17,35),(0x47699,17,36),(10605,17,50),(0x77cf7,18,34),(51089,18,36),(0x32e9d,18,50),(0x22fbd,18,51),(0x22741,19,49),(49542,19,50),(0x4549d,19,51),(0xd8abe,24,34),(0x13de44,24,35),(0x353c7,26,51),(0x345b0,27,34),(0x7459c,27,36),(0x51f4a,29,46),(0x2b83e,31,34),(0x18abe9,31,36),(76357,32,34),(0x5300d,32,35),(0x370b2,33,35),(64613,34,42),(0x15f856,34,49),(0x573aa,34,50),(0x1a040,34,51),(0x3141f,34,52),(18600,35,38),(0xbdb5d,35,46),(20729,35,48),(0xc84ae,35,52),(0x1a899c,36,49),(19473,42,48),(13132,42,50),(0x22d3ef,46,48),(0x85a22,46,51),(77092,46,52),(97441,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(6472,![1,-4,0,-1,-3,1,-1,1,1,-1,4,-2,-1]),(345,![27,-24,3,20,37,-21,-9,-40,-21,-5,38,19,28]),(446,![12,10,-15,40,-18,-13,-13,29,-13,-21,-4,-2,15]),(26,![28,27,-40,-6,5,-2,10,-18,-2,-6,7,-15,-27]),(1502,![31,16,18,-40,-25,-32,24,26,-32,18,15,25,8]),(525,![40,38,5,25,38,-16,-8,-28,-16,1,-18,5,14]),(911,![6,9,8,-40,0,21,16,-31,21,24,-17,13,-6]),(34811,![1,-3,-4,0,3,0,2,-1,0,-2,0,2,-2]),(224,![40,11,-24,-33,-7,-1,-33,39,-1,10,-12,-11,-12]),(2510,![26,29,21,-20,-33,-24,40,9,-24,-28,34,32,-18])]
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
theorem conclusion : AffineWireTree.Solves t10535 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10535

namespace W113Vega13.C00.N10537
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10537
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10537.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x6eed26d91cfa,0x1001020111000,[.raw 2 0x1f7f57f 8 0x12f020130020004]⟩,⟨2,0x46738a9fa842,0x1001010112000,[.raw 2 0x1f775ff 8 0x12f020133020004]⟩,⟨2,0x4a66a84cf0e2,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x33a84c677f8,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,0x2fc9b3229f8,0x110101002111,[.raw 2 0x35ddfd5 8 0x133020004012f02]⟩,⟨2,0x24d26480650,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e020130020004]⟩,⟨2,0xa7224651594,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x50fbd1d609e,0x110011002111,[.raw 2 0x35f5fd5 8 0x131020004012e02]⟩,⟨2,0x60ae17b89ca,0x110211000111,[.raw 2 0x35f5fd5 8 0x130020004012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10537.length) := [(0x7fdd51c2573c,0,13),(0x119a5933b84308,0,36),(0x1112f34d15004,0,45),(0x207789ca58a48,0,49),(0xebe43c61ace4,2,18),(0x8e2ff9e6368,2,42),(0x38f23ddcbfa0a,2,44),(0x22ea768a1320,2,50),(0x20d77d42adb08,2,51),(0x1edb5dfd3390,4,44),(0xe1e8cc9183dfa,4,46),(0x183fd57c4a9ee,4,51),(0x391a7ac0a030,9,52),(0x2e7b57c5dcf84,11,11),(0x294d26f8bf294,11,52),(0x2257761967f8,13,33),(0x4b851cac1074,13,35),(0x1577c6063ef4,13,46),(0x15ef7e1a8758,14,26),(0x17569167eac0,14,29),(0x38331e4067ac,14,33),(0x10feeec3e5a8,14,34),(0x8a50a26520c,14,46),(0x25d423edbaee,14,51),(0x31de37d22de,14,52),(0xc8f235d631c,15,35),(0x4f4c57e9778,18,29),(0x3f837185c98,18,32),(0x46678d48b440,18,36),(0x298c193b3f2,18,52),(0x8511bc9f1d04,20,35),(0x1934404d27d50,21,35),(0xc819c22c6aec,22,36),(0xc3f081f9e56c,23,35),(0xf4477e41f40,23,36),(0x87eeb9aca294,24,35),(0xdbbbe7e6312,24,42),(0x3f837185c98,25,29),(0x859aa82e18,25,33),(0x23043c20188c,25,35),(0x1f52622cb7ca,25,46),(0x13d91379cef8,25,51),(0x128b10d55bbc,26,52),(0x17346c233a8,27,27),(0x5ed47f39dbd8,27,34),(0x3ea7014c450,27,42),(0xc794bd8def8,29,29),(0x1763bc5d2820,29,52),(0x92dce390231c,31,36),(0x113d0e30e880,32,36),(0x140e9fcdb18c,32,43),(0x9ec89bce77c,32,44),(0x2b3b4c48542e,32,46),(0xda105565e9c,32,50),(0x9f6b1b43e48,33,33),(0x33bd4ce8916b0,33,35),(0x27120cca71d8,33,44),(0x187e03bd26fa,33,45),(0x8656487876,33,47),(0xe8816aa0e22,33,50),(0x29ffefa5730,34,42),(0x128669ff53a0,34,49),(0x148c8dc65420,35,41),(0x1201f7fc3014e,35,43),(0xffcf003378c0,35,44),(0x6f6b0720382a,35,46),(0x5f3948b48fa8,35,50),(0x64941e11dbba,36,44),(0x3a3a4bbceccda,36,45),(0x200f7a0ba4ae2,36,46),(0xc9f6df5db246e,36,51),(0x1d1e2df16e,42,42),(0x1f2ab1a3861c5,43,43),(0x2659b72e48fc,43,50),(0x15012d309e9bc,44,47),(0x67de3f141dd,44,52),(0x83ace563ed2,45,52),(0x907d16d90fe3,47,52),(0x9c45992dbfe7,49,49),(0x438796503b59,49,52),(0x73a966d38d7,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10537 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10537

namespace W113Vega13.C00.N10541
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10541
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10541.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x27d7c24e91cabcb60524,0x1001020111000,[.raw 2 0x1f7f57f 8 0x12f020130020004]⟩,⟨2,0x33ca8c95b4ca187e618,0x12011000011,[.raw 2 0x3df5ff5 10 0x13402012e020b020206]⟩,⟨2,0x19ee2357a5e5451bb37e,0x1001010112000,[.raw 2 0x1f775ff 8 0x12f020133020004]⟩,⟨2,0x620bb8118ebede58502,0x112011000111,[.raw 2 0x35f5fd5 10 0x134020b020206012e02]⟩,⟨2,0x3721355bd0fd5717d1e,0x112011000011,[.raw 2 0x35f5ff5 10 0x134020b04012e020204]⟩,⟨2,0x502b43daef56afde660,0x110211000110,[.raw 2 0x35f5fd7 8 0x13002012e020004]⟩,⟨2,0x253b72dabea94e18fae,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02013002]⟩,⟨2,0x5e41b5172d4c989404e,0x1002100111000,[.raw 2 0x1fdf57f 10 0x12e020134020b020206]⟩,⟨2,0x9d0fdf80f694f8873b6,0x110101001020,[.raw 2 0x35ddf7f 21 0x13502053705360a240a22021d041a04191e021411]⟩,⟨2,0x1853ad025c2094eb104,0x1100120111100,[.raw 2 0x17df55f 12 0x12f0224020b020208013402]⟩,⟨2,0x10ff8080fbf571eabbe2,0x1021010000111,[.raw 2 0x1f77fd5 24 0x137027d35192f642d042901283224322364200a1d029313]⟩,⟨2,0xd22b16883f1039e42bc,0x120101111000,[.raw 2 0x37dd57f 24 0x7d35192f642d042901283224322364200a1d029313013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10541.length) := [(0xac1571aabfc0a8d9f2e,0,40),(0x1a6b976dac240a4cd406,0,44),(0x3d85e960a03e978b6c8,2,39),(0x328efc2b566361c8288,2,42),(0x5e7a88b70af1b59ceea4,12,26),(0x9d8dd37bb3e38cc43a58,12,33),(0x122096c268dbe1b9ad28,13,46),(0xabcae5ad2706a3da5ea,13,55),(0x18233fce3ee9af9bf33c,14,14),(0x1b3774c5d04200e9c70,14,19),(0x2ae8a88f43c3c8b7490,14,25),(0x103e1f3f8426d1eb590a,14,55),(0x1d85ddc7b59b1ee299b2,15,53),(0x4ed7151880671f8340,16,51),(0xc38c3b6beb7b180ebac,16,55),(0x62538ff282a6e6e8bd4,17,19),(0x9eb0812db9af0364514,17,25),(0x57933b696ce10e06cb88,17,36),(0xdbea18a63e4f1c6413e,17,51),(0x3c7d7ac53d6f926aca3c,17,54),(0x1ea68ddb0dadbba0538,18,25),(0x9172f3291788bde04420,18,36),(0x158c4076b63e64a31ebe,18,54),(0x188a037cede02def7a5e,18,55),(0xd5b9dbea3c54efdee4,19,19),(0x2766363c74374d5396,19,42),(0x4533714415cc165c1b8,19,55),(0x93386ab479c0446fe5f0,22,36),(0x367093dfa9f2c87d3938,22,54),(0x1e6482a29ca228707420,23,55),(0x1d17f91398ccaf719930,24,34),(0x231b0a0837a66b151938,24,46),(0x7a35b4b8d0458bee8d6,24,55),(0xc45a5b01c3ed41776e0,25,29),(0x593c34abea2c8e6fe40,25,32),(0x30278d567b1fda13dbc4,25,35),(0x5d3227bd9a77acd26882,25,46),(0x12fa900ca63f19a6dfb2,25,53),(0xac6cd5bed25a1349154,26,34),(0x6cf14c0e0716bcb8a474,26,35),(0xfa42afa61ff91ac4a4c,26,53),(0xa5f8d9e5a0cd3d4efca,26,54),(0x20d93d8865bf22135d24,26,55),(0x6ed581926a12e1299e4,27,36),(0x7ddd1fddbd86dfe960,27,42),(0xe2cafbe38d22653a3ac,27,54),(0x8acc4d900482e25c4ec,28,35),(0x211e4c467db791279c44,28,36),(0x6231735c1300350c43a,28,54),(0x4f7de72d55a7a07dc00,29,29),(0x1e32fa966e2926c35aba,29,46),(0x1992a365c62f45a92b72,29,54),(0xe03fcdc30eba35cf2d8,30,34),(0x50492803c00d9ba5df88,30,35),(0x22a9da76318c539c39c4,31,34),(0xc41b798f749f0a7394a0,31,36),(0x3fd9abf3397b1fb140fe,31,53),(0x4be096ed46673f71f5c,32,32),(0x2ac739503f993f683a4,32,33),(0x1ebc78b8a61ab0ed4afe,32,46),(0x148dbe57a9f95122442c,33,33),(0xe5a26774cf2751948ca0,33,35),(0x3b6475e2e18fb6268052,33,46),(0x123c2df37d839938e6c2,33,53),(0x179fead53e7e324e37a,34,40),(0x559a746aa1521dabae4,35,38),(0x5103d0b2f410a087802,35,40),(0x912f66198ea38c8dcba,35,41),(0xbe3fbc565b4204d2a40,36,39),(0x37bb101c8ea98a221cc,38,46),(0x13dea5d76733ed4f4dd,39,54),(0x57167198aed390cffaf,39,55),(0x2e733bd675cf3b16987,40,53),(0x100dba61bff6cfaa564,41,46),(0x3f45343c7723ac00d,42,42),(0x1dba4a6912693546eeb,42,48),(0x1401aac740322b4e495,42,51),(0x702929fb655ede8c621,42,52),(0x13e4c3f65d34759731c3,44,45),(0x13015f29d7f97457a4b2,52,52)]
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
theorem conclusion : AffineWireTree.Solves t10541 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10541

namespace W113Vega13.C00.N10542
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10542
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10542.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x6bc4252b0df179953e,0x1001020111000,[.raw 2 0x1f7f57f 8 0x12f020130020004]⟩,⟨2,0x5889bcfce20fbf8532,0x1001010112000,[.raw 2 0x1f775ff 8 0x12f020133020004]⟩,⟨2,0xc0f74b0ea116263e,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02013002]⟩,⟨2,0x2fd284707ff316a5d2,0x100102111000,[.raw 2 0x37df57f 8 0x13702012b020204]⟩,⟨2,0x1d1d86f201370753a6,0x100102111100,[.raw 2 0x37df55f 8 0x137020204012b02]⟩,⟨2,0x24cc66cf11a98d564,0x1100120111100,[.raw 2 0x17df55f 12 0x12f0224020b020208013402]⟩,⟨2,0x17807149602b411898,0x11012000011,[.raw 2 0x3d77ff5 10 0x134020137020c020206]⟩,⟨2,0x120cd10f5e9cd96470,0x110101002011,[.raw 2 0x35ddff5 10 0x135020004012f020204]⟩,⟨2,0x794440ee96d804daa,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,0x48352cdfc26463192,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f02240202060134020b04]⟩,⟨2,0x39573a9a45d8c79c8a,0x1002100111000,[.raw 2 0x1fdf57f 10 0x12e020134020b020206]⟩,⟨2,0x169ea330d6bdb0ac42,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013702]⟩,⟨2,0xdd611cfe7b5b8282e,0x1011010002011,[.raw 2 0x1d77ff5 8 0x12c020137020204]⟩,⟨2,0x3b164f190a7b6488e,0x1011010002111,[.raw 2 0x1d77fd5 8 0x12c020204013702]⟩,⟨2,0x155516e804d0ee524,0x100101112000,[.raw 2 0x37dd5ff 8 0x13702012c020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10542.length) := [(0x813ffe15c5ec89cc04,0,31),(0x2aab28006edc8c142,0,40),(0x31e6797af0ae4d3b26,0,45),(0x19e75b84ab986412a0,2,17),(0xa996fa87eab661c9ac,2,24),(0x441e8a781af37f00,2,39),(0x3476212eb1045a252e,2,42),(0x7bf15800ce74382f30,12,26),(0x37c3190f9f30f4e6ce8,12,33),(0x1935be1c77230f7756,12,44),(0xbdb654d16fb1ced6e4,13,46),(0x5a5bd08aae3286dc28,14,14),(0x4440e99a6de60cf190,14,25),(0x266bb219e9ba5b19e8,14,26),(0x462daee9fcde6c9bba,14,50),(0xba87b7bc0a8e2a511c,14,54),(0x5a2de17b6ab2f4ebf4,15,46),(0x21ae227a7c322ea19c,15,53),(0x9dfc78216c902b102,16,53),(0x5ee6fd0bd3709e3d32,17,54),(0x1f31d8f8845a9ece2f8,18,36),(0x4f1e9934a7fc26e33e,18,54),(0x1fd93e10d0c9d6f6e6,18,55),(0x7582366ee0d8457af8,19,46),(0x7c363f100ac7fe4bdc,22,35),(0x2d675cb1765d49d9ffc,22,36),(0xcbe881cd0c0e53c032,22,54),(0x708d1db92a922401a8,24,46),(0x1e295e1e51000db52c,25,29),(0x3c0612aa0af1dfd2d4,25,34),(0x891093c8614accfb18,25,35),(0x7fbebde3ded9abc2,25,42),(0xe9844fa5c74f00e342,25,46),(0x24cdbe45fbd19bacc6,25,52),(0x12dbce0b0c9da757cb0,26,34),(0xe1b8442391444ed6d0,26,35),(0x16a96d002ccc840f5a,26,44),(0x1001a8f20e1027a4136,26,46),(0x3a3dfa44e8b0c45fa4,26,53),(0x86cea6cb49f4aececc,27,34),(0x1a14d9eba499890a3a,27,54),(0x67a0015c0d2bdba18,28,35),(0x868b71bb03814741b8,28,36),(0x1c2e2681313508778c,28,54),(0xabbedac4fa12bb2ec,29,29),(0x291d3dee877462b830,29,34),(0x5f86fc1f99dda2c870,29,36),(0x3d7a22c7c7fc22b4,29,42),(0x58deffaa141f4edd5a,29,46),(0x3841afcba82fbedee,29,50),(0x5dacc69d8fa6d08e42,29,52),(0x3db3b68349ee276024,29,54),(0xde20ebe6dedcbc5c2c,30,35),(0x1bb1dafca4059bd95c8,31,36),(0x409fff0ae2f644e602,31,53),(0x91a8dac3edddaf0768,32,35),(0x1555f9fb8fe57b08d58,32,46),(0x5c7d76db469487fcdc,33,33),(0x32ace4704249f80c748,33,35),(0x172dea9472acb480b0,34,38),(0x2586367c0b63b7f8,34,39),(0x1579d1b65aa5056f82,35,40),(0x60734acef108b6de2,35,41),(0x2c86748cf8de6b789c,36,39),(0x6bc561f78d2c2f1ac,36,42),(0x1b5ee95b28336bea6c,36,52),(0x10ed41664aeda789d0c,36,53),(0x14fcf62b5c221fbed4,42,52),(0x4adf4ac3ca0017d6,42,54),(0xcba7cd2a59e7f97525,44,45),(0x40fe3164f55bdd054c,46,54),(0xbc4ebf75deec902fc,50,50),(0x16e8568d2b1b81c9b3,51,54),(0x3f6c374d4be1e90a4a,53,54),(0x516c775a93ebbd890e,53,55),(0xc12f60fc778f88e8c,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10542 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10542

namespace W113Vega13.C00.N10544
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10544.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xface7f29b5a1ac6,0x1001020111000,[.raw 2 0x1f7f57f 8 0x12f020130020004]⟩,⟨2,0xc61fadc13368562,0x1001010112000,[.raw 2 0x1f775ff 8 0x12f020136020b04]⟩,⟨2,0x7b356fca785657a,0x1001010200111,[.raw 2 0x1f77fd5 24 0x137027d35192f642d042901283224322364200a1d029313]⟩,⟨2,0x8260516fd7f143e,0x1001010100121,[.raw 2 0x1f777dd 8 0x137020135020404]⟩,⟨2,0x6db3695f75fdd52,0x12011000011,[.raw 2 0x3df5ff5 10 0x13402012e020b020206]⟩,⟨2,0x367ac298fa94206,0x112011000011,[.raw 2 0x35f5ff5 10 0x134020b04012e020204]⟩,⟨2,0x49d146676afda7c,0x11021000011,[.raw 2 0x3d7dff5 12 0x13402012f0224020b020208]⟩,⟨2,0x81250a949adf8f8,0x111021000011,[.raw 2 0x357dff5 12 0x134020b04012f0224020206]⟩,⟨2,0xca4728f33579ae2,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f02240202060134020b04]⟩,⟨2,0x2f01e775a5b20f6,0x110101211000,[.raw 2 0x35ddd7f 24 0x7d35192f642d042901283224322364200a1d029313013702]⟩,⟨2,0x1cb8e8700179966,0x112011000111,[.raw 2 0x35f5fd5 10 0x134020b020206012e02]⟩,⟨2,0x28e3e0da7507abc,0x1002100111000,[.raw 2 0x1fdf57f 10 0x12e020134020b020206]⟩,⟨2,0x2db055e5aede17a,0x1002100111100,[.raw 2 0x1fdf55f 10 0x12e0202040134020b04]⟩,⟨2,0x49403fcb20c0b3e,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e020130020004]⟩,⟨2,0x176ecb44028856c,0x1102100111100,[.raw 2 0x17df55f 10 0x12e020b020206013402]⟩,⟨2,0x311b89c82ad0a9c,0x110101011020,[.raw 2 0x35ddd7f 8 0x135020404013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10544.length) := [(0x1e5d8e31705bcec,0,40),(0x158dbd5fa258a2b6,0,50),(0x351feacbb68cb24,2,24),(0xda41158c4df0572,2,49),(0x692c72857763a38,11,16),(0x18801c25114cefd8,11,18),(0x48000de4d0966bc,11,19),(0x100d411e3e342690,12,13),(0x8eab0cbd92e8120,12,15),(0x4f161e489022a7fc,12,26),(0x98370c388af6310c,12,33),(0x2b44bba643720d0c,13,35),(0x258017d939a26230,13,46),(0x8d86c8ffd091c64,13,53),(0x684b81c96d02998,14,14),(0x61cea718f8caba0,14,25),(0x8406507ea471e7f8,14,35),(0x16f9037caf199e2,14,40),(0x6e2ff05b4e0e5b4,14,44),(0xe034fb66d7c3ff6,14,45),(0x8640fb5461ec4e6,14,47),(0x22ef37c389ec90d2,14,50),(0x18c5c94125b3778,14,52),(0x1dc0e9b186277022,14,53),(0x62f5ab68d331ac,15,36),(0x1008a8eea75fd1e,15,46),(0x659c1ce16f162b4,15,47),(0x8ddac39f5829148,15,53),(0x4f500499b020db0,17,32),(0xc6480b803852238,17,55),(0x7d09066dd540c1c,18,29),(0x26fa0721a8f03f88,21,35),(0x10e91c0f7c3b36d8,22,35),(0xb9ea3781716d210c,22,36),(0x17e21e574b41d9fc,22,47),(0xdd1e27930cf068,24,32),(0x1a38fb09dc64bcdc,24,34),(0x5a2f0c2897bff91e,24,46),(0xa361a454a3023e,24,51),(0x3e1d77333737dbc,25,29),(0x1e4742dc50bd004,25,33),(0x680f98ca9b782b4a,25,46),(0x12260ab8d04818dc,26,33),(0x420dcce08acb93a0,26,35),(0x454a3ae91966a5e,27,55),(0x483912ab69aee928,28,35),(0x3715ce56367a2338,28,36),(0xdc2e1003979df2,29,53),(0x2bed6dd705b893a0,31,34),(0x3f6943a544671fa8,31,36),(0x6f82a3e3c3547c0,32,32),(0x27027d1725e0feb0,32,36),(0x1ea87e184b7c2d62,32,46),(0x2008107eae5a9f3c,32,50),(0x254ce986a65c4a8,32,51),(0xd708726b78f8e0e,32,53),(0x34129084123b62b8,33,36),(0x115d10870055a306,33,47),(0x18d5deb04f6392c4,33,53),(0x97c4fdef727685c4,34,47),(0x302beb94a313e96,35,38),(0x5df2595f6d9bbc,35,39),(0x9d880f1726b7c0,35,40),(0x7725d0a0819c7a4,36,38),(0xf2cf564a3ce9bc,39,55),(0x84919db65822e3,40,53),(0x2c151e1205f8a,42,42),(0x8e460f808795e2,42,52),(0x162a2e90e5c66b34,44,45),(0x2816aee4030ba025,44,47),(0x6b2e900e5d6f235a,48,55),(0xa886304cea65987,50,54),(0x393a31d6b1968c87,52,52),(0x596c34251f299008,55,55)]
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
theorem conclusion : AffineWireTree.Solves t10544 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10544

namespace W113Vega13.C00.N10545
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10545
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10545.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,73663,0x1001010112000,[.raw 2 0x1f775ff 8 0x12f020136020b04]⟩,⟨2,24096,0x12011000011,[.raw 2 0x3df5ff5 10 0x13402012e020b020206]⟩,⟨2,77900,0x12011000111,[.raw 2 0x3df5fd5 10 0x134020204012e020b04]⟩,⟨2,0x64fef,0x1001020111000,[.raw 2 0x1f7f57f 8 0x12f020130020004]⟩,⟨2,78799,0x120101011000,[.raw 2 0x37ddd7f 10 0x13702012b0222020206]⟩,⟨2,26136,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,8648,0x1120100111100,[.raw 2 0x17df55f 12 0x1370222020c020208013402]⟩,⟨2,80905,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f02240202060134020b04]⟩,⟨2,56323,0x1002100111000,[.raw 2 0x1fdf57f 10 0x12e020134020b020206]⟩,⟨2,25732,0x1102100111100,[.raw 2 0x17df55f 10 0x12e020b020206013402]⟩,⟨2,45093,0x112011000111,[.raw 2 0x35f5fd5 10 0x134020b020206012e02]⟩,⟨2,40189,0x1021010100111,[.raw 2 0x1f777d5 10 0x12b0222020206013702]⟩,⟨2,48838,0x120100111100,[.raw 2 0x37df55f 10 0x1370222020206012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10545.length) := [(0x1c73d6,0,0),(2873,0,1),(2728,0,2),(2968,0,3),(2886,0,4),(2664,0,5),(2685,0,6),(2777,0,7),(2666,0,8),(2685,0,9),(2676,0,10),(2892,0,11),(2808,0,12),(6027,0,25),(16085,0,26),(0xab36d,0,44),(0xad99c,0,53),(1569,1,1),(2748,1,2),(3356,1,3),(3041,1,4),(2487,1,5),(2584,1,6),(2866,1,7),(2484,1,8),(2502,1,9),(2529,1,10),(3131,1,11),(2913,1,12),(0x956fc,2,2),(2780,2,3),(2764,2,4),(2795,2,5),(2741,2,6),(2762,2,7),(2763,2,8),(2750,2,9),(2765,2,10),(2717,2,11),(0x91723,2,12),(0x61d14,2,26),(0x514b65,2,46),(0x1de44e,2,51),(1854,3,3),(3152,3,4),(2322,3,5),(2477,3,6),(2974,3,7),(2374,3,8),(2362,3,9),(2394,3,10),(3442,3,11),(3099,3,12),(0x356f3a,3,36),(1459,4,4),(2552,4,5),(2638,4,6),(2869,4,7),(2595,4,8),(2585,4,9),(2634,4,10),(3106,4,11),(2936,4,12),(0x42e038,4,46),(0x9f79d,4,53),(1499,5,5),(2879,5,6),(2683,5,7),(2982,5,8),(2933,5,9),(2941,5,10),(2489,5,11),(2661,5,12),(1434,6,6),(2676,6,7),(2894,6,8),(2874,6,9),(2891,6,10),(2546,6,11),(2626,6,12),(1411,7,7),(2653,7,8),(2672,7,9),(2658,7,10),(2869,7,11),(2816,7,12),(1497,8,8),(2927,8,9),(2917,8,10),(2491,8,11),(2606,8,12),(1465,9,9),(2933,9,10),(2482,9,11),(2621,9,12),(1442,10,10),(2496,10,11),(2637,10,12),(1578,11,11),(0x2832b8,11,12),(0x3943e,11,19),(74411,11,26),(0x47b26,11,33),(0x13ad08,11,46),(1431,12,12),(0x18fbbd,12,26),(63440,12,45),(0x181f5a,12,47),(4130,12,49),(0x4b23ce,12,55),(0xc1656,13,35),(0x1d6af,14,14),(55862,14,24),(0x34ebf,14,26),(0x33690,14,35),(21224,14,36),(26206,14,42),(0x20409,14,49),(0x21644,14,50),(0x252fd,14,52),(0x366df,14,54),(0x3affe,16,35),(11449,17,25),(37525,17,34),(81082,17,35),(0xd09d5,17,36),(10976,18,25),(0x1cb63,18,34),(0xb3872,18,36),(19583,19,29),(0x8f5d9,21,35),(0x168e9e,22,36),(0x1429ea,24,34),(22549,25,34),(0x128629,25,46),(0x45e00,26,34),(0xd8ab0,26,35),(0x3ac87,26,36),(0x227a4,26,55),(34354,27,35),(0x4f743,28,35),(0x2e084,29,46),(0x7737e,31,34),(0xe57c9,31,36),(0x3289c,32,35),(41331,33,33),(0x16b1c3,33,35),(71254,34,42),(0x283163,34,47),(0xa1a60,34,53),(0x1674cd,34,54),(0x34ad1,35,37),(26306,35,42),(0x9f727,35,49),(0x13acae,36,51),(0x7447f,36,53),(0x1bad4a,36,54),(2399,42,42),(0x7b225,46,55),(0x30898,47,54),(0xcfe9e,50,54),(71720,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(491,![8,24,-1,40,18,-17,-13,8,-17,-17,-16,26,12]),(19194,![3,-2,-1,2,-1,-1,-1,2,-1,-2,3,-4,-1]),(16252,![3,-1,-4,-1,4,0,1,-4,0,0,2,2,0])]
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
theorem conclusion : AffineWireTree.Solves t10545 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10545

namespace W113Vega13.C00.N10548
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10548
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10548.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4e22d,0x1001020111000,[.raw 2 0x1f7f57f 21 0x12f020535053014240a23041f021d021b020e1411]⟩,⟨2,0x37f9f,0x1001010112000,[.raw 2 0x1f775ff 10 0x12f0201370134013306]⟩,⟨2,0x20767,0x1100120111100,[.raw 2 0x17df55f 10 0x1370130012f06013402]⟩,⟨2,50581,0x1000120111100,[.raw 2 0x1fdf55f 14 0x1350133012f0224080134020b04]⟩,⟨2,1545,0x11021000011,[.raw 2 0x3d7dff5 10 0x1340201370130012f06]⟩,⟨2,0x18f5e,0x1002100111000,[.raw 2 0x1fdf57f 12 0x12e02013501340133020b08]⟩,⟨2,44735,0x1102100111000,[.raw 2 0x17df57f 12 0x12e020b0401350134013306]⟩,⟨2,32662,0x1102100111100,[.raw 2 0x17df55f 12 0x1350133012e020b08013402]⟩,⟨2,7392,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,35260,0x112011000011,[.raw 2 0x35f5ff5 12 0x134020b0401350133012e06]⟩,⟨2,42123,0x112011000111,[.raw 2 0x35f5fd5 12 0x13501340133020b08012e02]⟩,⟨2,1172,0x110211000111,[.raw 2 0x35f5fd5 21 0x535053014240a23041f021d021b020e1411012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10548.length) := [(6939,0,0),(14364,0,1),(14370,0,2),(14340,0,3),(14751,0,4),(14075,0,5),(14365,0,6),(14306,0,7),(14125,0,8),(14129,0,9),(14251,0,10),(14431,0,11),(14501,0,12),(0x3b1a3d,0,36),(0x20310,0,50),(6982,1,1),(14231,1,2),(14349,1,3),(13934,1,4),(14400,1,5),(14310,1,6),(14354,1,7),(14454,1,8),(14353,1,9),(14216,1,10),(14240,1,11),(14217,1,12),(0x1c517,1,32),(7106,2,2),(14271,2,3),(14262,2,4),(14311,2,5),(14110,2,6),(14263,2,7),(14294,2,8),(14361,2,9),(14343,2,10),(14351,2,11),(14090,2,12),(7051,3,3),(14146,3,4),(14309,3,5),(14208,3,6),(14343,3,7),(14302,3,8),(14364,3,9),(14366,3,10),(14370,3,11),(14196,3,12),(6583,4,4),(14653,4,5),(14597,4,6),(14410,4,7),(14658,4,8),(14451,4,9),(14181,4,10),(13997,4,11),(14293,4,12),(0x1944fd,4,35),(0x464020,4,46),(0xa223e,4,51),(7081,5,5),(14225,5,6),(14290,5,7),(14113,5,8),(14207,5,9),(14297,5,10),(14364,5,11),(14364,5,12),(6854,6,6),(14212,6,7),(14230,6,8),(14489,6,9),(14442,6,10),(14585,6,11),(13774,6,12),(0x25a6d,6,50),(7091,7,7),(14268,7,8),(14299,7,9),(14276,7,10),(14246,7,11),(14259,7,12),(7054,8,8),(14189,8,9),(14316,8,10),(14333,8,11),(14334,8,12),(7073,9,9),(14215,9,10),(14230,9,11),(14523,9,12),(7109,10,10),(14202,10,11),(14369,10,12),(6987,11,11),(14461,11,12),(0x4bc8a6,11,34),(0x25794a,11,51),(6902,12,12),(69010,12,32),(0x14068b,12,44),(0xe4818,12,47),(0x1421d9,12,49),(0x8393c,13,35),(0x3294a,13,55),(0x29e74,14,17),(86736,14,24),(93261,14,25),(0x27760,14,35),(78486,14,53),(0x5cdfa,15,46),(0xaaa6d,17,34),(0xdf6f3,17,36),(0x3d081,17,51),(0xc92f1,18,36),(35846,19,32),(15116,19,46),(0x98290,20,35),(1481,20,46),(0xa50f8,21,35),(0x10aa81,22,36),(0xd0214,23,35),(0xd2424,24,46),(0x3bf63,25,35),(0x13ed58,25,46),(41428,25,51),(0x3f72a,26,35),(0x1fd30,26,36),(44848,29,29),(8078,29,32),(0x59f99,29,46),(0x21833,29,55),(0x1ac1c9,31,36),(15817,32,33),(0x7b77c,32,46),(48694,32,50),(0x25400,32,51),(64441,32,53),(0x1b8ff6,33,35),(0x114389,33,50),(0x180657,33,55),(54675,35,38),(0x269841,35,43),(0xb150a,35,52),(0xcf7d0,35,54),(15518,36,42),(0x295398,36,46),(0x3f9302,36,51),(0x16f221,36,52),(1091,42,42),(84113,42,53),(31523,42,54),(0x5a1c3,43,50),(0x84d8f,44,50),(0x61baf,44,53),(0x210fa,44,54),(0x489ed,46,53),(0x7f9ad,46,54),(0x59a7c,47,51),(0x24aa81,47,55),(0x57e66,50,52),(0x60344,51,53),(0xabac6,52,54),(0x3ce2c,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(379,![36,40,-1,4,10,0,1,-31,0,1,5,-33,0]),(587,![18,-16,-1,2,-40,14,12,3,14,5,-6,-15,0]),(18995,![2,-3,-3,1,1,-1,0,0,-1,-2,4,-1,1]),(100,![18,-5,-15,-9,-2,6,-40,-3,6,20,10,16,-40]),(0x499c3,![0,0,2,2,0,2,-2,0,2,-4,0,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t10548 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10548

namespace W113Vega13.C00.N10550
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10550
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10550.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x41deb6117f9cf8b4,0x1001020111000,[.raw 2 0x1f7f57f 21 0x12f020535053014240a23041f021d021b020e1411]⟩,⟨2,0x2cd56f851a777d60,0x1001010112000,[.raw 2 0x1f775ff 8 0x12f020133020004]⟩,⟨2,0x1aadc34ac6a810e,0x1100120111100,[.raw 2 0x17df55f 14 0x1350133012f0224020b0a013402]⟩,⟨2,0x13221699824212a2,0x1002100111100,[.raw 2 0x1fdf55f 12 0x1350133012e060134020b04]⟩,⟨2,0xae66c4de7564f0c,0x110211000110,[.raw 2 0x35f5fd7 8 0x13002012e020004]⟩,⟨2,0x6e1456755201bc0,0x12011000111,[.raw 2 0x3df5fd5 12 0x1350134013306012e020b04]⟩,⟨2,0x4004cdfb9d68b54,0x112011000111,[.raw 2 0x35f5fd5 12 0x13501340133020b08012e02]⟩,⟨2,0x169f8c726df2dcc,0x110101002110,[.raw 2 0x35ddfd7 6 0x13302012d02]⟩,⟨2,0xa8485eab0325b64,0x110101002111,[.raw 2 0x35ddfd5 8 0x133020004012f02]⟩,⟨2,0x10ae429cba1a3a3a,0x1000120111100,[.raw 2 0x1fdf55f 14 0x1350133012f0224080134020b04]⟩,⟨2,0x256dfaaf939a8d26,0x1002100111000,[.raw 2 0x1fdf57f 12 0x12e02013501340133020b08]⟩,⟨2,0x14d237639d63ef1a,0x1021010000111,[.raw 2 0x1f77fd5 25 0x1380200040537052f052c14240a230620021d02120a0b0f13]⟩,⟨2,0x65ac56503e3b10c,0x120101111000,[.raw 2 0x37dd57f 25 0x537052f052c14240a230620021d02120a0b0f130138020004]⟩,⟨2,0x2a8df9cd99b2f9e,0x1021010000110,[.raw 2 0x1f77fd7 25 0x138020534052d052c14240a230620021d02120a0b0a000f15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10550.length) := [(0x15cca68623707e2a,0,47),(0x64cfc932a8d94c74,11,14),(0x10ac9a0ebc290a8c,11,16),(0x3d30e461c9857488,11,17),(0x2a3a218be61f3144,11,22),(0x44ccb60953411580,11,26),(0x67810761278e1c,11,42),(0x3f7b79595abf3280,12,26),(0x17dd6dae6ea131904,12,33),(0xdcbe4877e1f1aa94,12,44),(0x433957f9648c69d2,12,47),(0xbe209064fec08e60,13,35),(0x10fca5d253262478,13,44),(0x8d878a0f44a029b6,13,46),(0x48633d031b7ef818,14,14),(0x4642cde950c83bac,15,46),(0x60a40f7154f8108,17,17),(0xacc96e40aeaf0b8,17,19),(0x5e1b075ddeb128,17,26),(0x5f5ab4e51e7ab634,17,34),(0xd6bb67bfcdfb8024,17,36),(0x3afe28ac5652b84a,17,51),(0x19de00c6bd6af582,17,56),(0x20bc48fbcc14fe50,18,25),(0x8f68da01538a4018,18,36),(0x3ea8b388e205ce08,18,47),(0x2453cff1b0dc21fe,18,53),(0xc3ccc66e47e750,19,19),(0x76fed5ef571b364,19,29),(0x22057c156118d1b0,21,35),(0x3ec0f6f72a0e1b28,22,35),(0x136e3ade5c77e67d0,22,36),(0x50d455c08acd7164,24,34),(0xbed2e6a5bcaf1e2a,24,46),(0x435683318c3c0a70,24,56),(0x2f6f7c60510072c,25,29),(0x58f30592356aea5a,25,46),(0x1dd43cbc99abd6f8,25,51),(0x350a5b1f3b4f0ea8,25,56),(0xc3ccc66e47e750,26,32),(0x15da4ecaabb923028,26,35),(0x706002236f30df1c,26,36),(0x588ab3c17b7500ca,26,56),(0x404d73d0b7f45c98,27,34),(0x7bd901c3e5676ccc,28,36),(0x1235662ccd6272ec,29,29),(0x10670171f13d9718,29,55),(0x2ccca0c90146ff0,30,35),(0x35fb553d807f8df4,31,35),(0x1ee483d9cda58e4d0,31,36),(0x7b47760e9b84976,31,56),(0x2eb33697a4790b36,32,46),(0x272e2dcae73e6d90,33,33),(0x23a708795ccf603b0,33,35),(0xfddf748441758718,33,36),(0xbb0d18e2de0b6d3a,33,46),(0x4fa5ec74e80d0068,33,47),(0xc880a02bfcbfba0,33,49),(0x1d3ac1d1b2b88f74,33,56),(0xda82dbe5373d40e,34,42),(0xb93261e7b1148a0,35,38),(0x17bf6af5fd7b4108,35,39),(0x12304bc680d6121c,35,40),(0xf57537b0c7ad4b6,35,41),(0x17b8e690322f6cc2,36,39),(0xe4fa8e29ce4086d2,36,51),(0x2ccdc5fdab7ff71,38,56),(0x44c9a9cfdc5f2d,39,53),(0x928705c35755c69,42,53),(0xc52ce74b02b21f2,42,55),(0x1d6fac5ddb88c12,44,44),(0x1944d518ed77335d,44,45),(0xd2bf922c33308cf,44,47),(0x1a39c4dc11082f72,46,46),(0xd1d29b214e8badcb,46,53),(0x5f900fd6df8c5bfd,49,56),(0x3dada96293b9ce10,51,53),(0x23f0b2cbf8290109,55,56)]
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
theorem conclusion : AffineWireTree.Solves t10550 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10550

namespace W113Vega13.C00.N10551
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10551
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10551.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x94492,0x1001020111000,[.raw 2 0x1f7f57f 21 0x12f020535053014240a23041f021d021b020e1411]⟩,⟨2,0x19818,0x1100120111100,[.raw 2 0x17df55f 14 0x1350133012f0224020b0a013402]⟩,⟨2,26618,0x1001010112000,[.raw 2 0x1f775ff 8 0x12f020133020004]⟩,⟨2,34429,0x1001012110001,[.raw 2 0x1f775fd 10 0x1380135013206013302]⟩,⟨2,4225,0x12011000011,[.raw 2 0x3df5ff5 12 0x1340201350133012e020b08]⟩,⟨2,53623,0x12011000111,[.raw 2 0x3df5fd5 12 0x1350134013306012e020b04]⟩,⟨2,16626,0x1002100111100,[.raw 2 0x1fdf55f 12 0x1350133012e060134020b04]⟩,⟨2,13957,0x1102100111100,[.raw 2 0x17df55f 12 0x1350133012e020b08013402]⟩,⟨2,0x1deb5,0x1102100111000,[.raw 2 0x17df57f 12 0x12e020b0401350134013306]⟩,⟨2,11468,0x1011012000010,[.raw 2 0x1d77ff7 10 0x1320201380135013306]⟩,⟨2,4654,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13501330132022208013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10551.length) := [(3289,0,0),(6598,0,1),(6633,0,2),(6944,0,3),(7040,0,4),(6093,0,5),(6966,0,6),(6183,0,7),(6108,0,8),(6962,0,9),(6740,0,10),(6798,0,11),(7177,0,12),(0x32ea4,0,14),(0x63462,0,55),(3052,1,1),(6667,1,2),(6704,1,3),(7026,1,4),(6387,1,5),(7524,1,6),(6349,1,7),(6389,1,8),(6521,1,9),(6372,1,10),(6784,1,11),(6997,1,12),(3335,2,2),(6553,2,3),(6504,2,4),(6614,2,5),(6373,2,6),(6613,2,7),(6620,2,8),(6782,2,9),(6641,2,10),(6679,2,11),(6554,2,12),(3660,3,3),(7551,3,4),(5996,3,5),(6462,3,6),(6232,3,7),(5972,3,8),(6494,3,9),(6777,3,10),(6910,3,11),(0x4e7d3c,3,12),(0x65c4a,3,36),(3812,4,4),(5907,4,5),(5844,4,6),(6242,4,7),(5878,4,8),(6509,4,9),(6960,4,10),(6888,4,11),(6938,4,12),(0x881241,4,35),(0x97180d,4,46),(3442,5,5),(7239,5,6),(6615,5,7),(6898,5,8),(7030,5,9),(6407,5,10),(6336,5,11),(6585,5,12),(2299,6,6),(7398,6,7),(7229,6,8),(5868,6,9),(6954,6,10),(6206,6,11),(5461,6,12),(3217,7,7),(6675,7,8),(7065,7,9),(6458,7,10),(6529,7,11),(6842,7,12),(3431,8,8),(7045,8,9),(6416,8,10),(6235,8,11),(6634,8,12),(2933,9,9),(6484,9,10),(6730,9,11),(5863,9,12),(23130,9,19),(3272,10,10),(6774,10,11),(6811,10,12),(82526,10,53),(3440,11,11),(6819,11,12),(0x3e63d,11,19),(0x13f879,11,34),(0x5c347e,11,36),(0x1e16fb,11,46),(0x14cfcd,11,51),(3052,12,12),(94672,12,26),(0x1313e6,12,33),(0xd1266,12,44),(0x37a668,12,46),(0x11a5d7,12,47),(0x3404d1,12,49),(0x5e183,12,50),(0x6ecbc,12,53),(0x1d0251,12,55),(0x3da7e,13,46),(31765,13,53),(36145,14,19),(0x20647,14,29),(23791,14,42),(0x7203c,14,51),(0x95fc9,14,52),(0x170ec7,14,53),(34845,17,19),(0xa44d8,17,34),(0x144068,17,35),(0xaabf1,17,36),(0x4f4d2,17,51),(0x3bb7a,17,53),(24737,18,19),(0x169a0d,18,36),(4965,19,28),(1086,19,29),(0x3a08b,19,46),(60946,19,55),(0xb16e0,21,35),(0x383fa9,22,36),(0x1f2da,22,53),(20967,23,35),(0x64d7c,24,36),(0x4996d,25,34),(0x776ba,26,35),(0x6b8cf,28,35),(0x688ce,29,46),(37244,29,53),(0x850f7,31,36),(0x2157a,32,35),(0xee0b1,33,35),(0xb094f,34,48),(0x1266b0,34,49),(0x1553f0,34,53),(0x9d010,34,55),(0x111f4f,34,56),(4354,35,38),(0x70b0e,35,43),(0x4d8b61,35,44),(0x299da0,35,53),(0x1989db,35,55),(0x11190d,36,56),(0x1a42e,44,53),(0x65df4,46,48),(65764,46,50),(0x2f2f2a,46,53),(87317,48,51),(0x2989f,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(415,![2,-24,0,1,17,-2,40,-3,-2,-18,-15,5,8]),(40493,![2,1,0,3,4,-3,-1,-1,-3,-1,1,2,2]),(662,![19,7,0,33,40,-26,-12,-13,-26,-8,10,15,16]),(84,![17,9,0,4,0,12,-40,17,12,-29,2,2,-27]),(3724,![2,1,0,7,20,-9,10,-4,-9,-9,-3,1,7]),(4345,![2,-12,1,12,15,-5,-5,5,-5,-5,-14,40,5]),(55,![10,20,1,40,11,-22,-22,8,-22,-22,12,-22,23]),(1172,![1,10,16,-1,-10,3,-40,1,3,23,10,10,-10])]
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
theorem conclusion : AffineWireTree.Solves t10551 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10551

namespace W113Vega13.C00.N10552
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10552
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10552.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5cf531034943c,0x1001020111000,[.raw 2 0x1f7f57f 21 0x12f020535053014240a23041f021d021b020e1411]⟩,⟨2,0x1e602c5cc8a38,0x1001010112000,[.raw 2 0x1f775ff 8 0x12f020133020004]⟩,⟨2,0xc8bc7454b9bc,0x12011000011,[.raw 2 0x3df5ff5 10 0x13402012e020b020206]⟩,⟨2,0x121e9a38fc520,0x11012000011,[.raw 2 0x3d77ff5 14 0x1340201360131012e022402020a]⟩,⟨2,0x1bd5ffb5e354,0x110121000111,[.raw 2 0x35ddfd5 21 0x535053014240a23041f021d021b020e1411012f02]⟩,⟨2,0xe7680c174dc4,0x110101002111,[.raw 2 0x35ddfd5 8 0x133020004012f02]⟩,⟨2,0x108d1a67bcd68,0x1000120111100,[.raw 2 0x1fdf55f 14 0x1350131012e0224080134020b04]⟩,⟨2,0xc6d52e5d0bbc,0x1100120111100,[.raw 2 0x17df55f 14 0x1350131012e0224020b0a013402]⟩,⟨2,0x22cfea0237bac,0x1002100111000,[.raw 2 0x1fdf57f 10 0x12e020134020b020206]⟩,⟨2,0x3e9019029264,0x1002100111100,[.raw 2 0x1fdf55f 10 0x12e0202040134020b04]⟩,⟨2,0x67b99ea23f2c,0x1100102111100,[.raw 2 0x17df55f 14 0x1360131012e022402020a013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10552.length) := [(0x5b0e94b8a453ba,4,46),(0x30bdf4f4eda468,12,33),(0x947c04fdd6cc8,12,44),(0x269752909ef0c,12,46),(0x5ca323a6db13c4,12,47),(0x21b0b91d1f768,12,51),(0x1fd00963b1f10,13,34),(0xdd4bc282afac8,13,35),(0xded957f915b8,13,44),(0x1ff53a2c4808c,13,54),(0x2db9b33b0ab40,14,14),(0x482fc7f0da748,14,35),(0x1b69fa664314e,14,53),(0x251f6f6cb3ba8,15,35),(0x373b64cc5c94c,15,46),(0x4a07969310bf0,16,35),(0x355b44720eb2c,16,51),(0x77929b49015ec,17,34),(0x99e802d0f4088,17,51),(0x7ea53b6afffe,17,53),(0x2cdd8010ab668,17,54),(0x41ec94311daf8,18,35),(0x177ae766317e5c,18,36),(0x1c48fa9a1f974,19,34),(0x2bba31c771848,19,46),(0x9f2902de1d48,19,51),(0x11c8cbd6e6dd0,19,53),(0x815890c4995f0,21,35),(0x2a077d7149730,21,50),(0xcdb5b35836f30,22,35),(0x1f1099d35ab24c,22,36),(0x264b4f176ef0,22,50),(0xad34ed75285ec,24,34),(0x10a521971345c,24,54),(0x30e29417aa578,25,34),(0x4f61840f1426e,25,46),(0x86ae7760aec60,25,51),(0x9959f6cce428,25,52),(0x34e4903369744,25,54),(0x437578dcc6abc,26,34),(0x49505504ebb20,26,35),(0x3687b7f061704,26,53),(0x136bf393ded90,26,54),(0x3a2469bb77294,27,34),(0x4a119372f56c,28,36),(0x64882497c990,29,29),(0x44fefd60ef730,29,34),(0x790423d94f90,29,54),(0x831107252ba0,30,34),(0xd746edd1e5dc,31,34),(0x114ee74f3bb0f0,31,36),(0x9d65ae290f584,32,36),(0x43e0510a2916a,32,46),(0x1c408ed5ef210,33,33),(0x1fdb786acd0ae0,33,35),(0x661e9572d890,33,44),(0x12943777daa34,33,46),(0x8f9a93e4ef716,34,47),(0x11b9c50766aff2,34,49),(0x1214fe1d7a750,35,40),(0x11a790baeb4c,36,39),(0xe93842f76d752,36,44),(0x218af13080a156,36,51),(0x3f1d47b8f52ce,36,52),(0x7dbc376ef1f0,39,53),(0x7bd60be1b3e,42,42),(0x351533ba7edb,42,53),(0x1888bcf49fe0,44,44),(0x43bc7e33de13c,44,49),(0x61fb58cdeac76,46,50),(0x131f9e4b9aa54e,46,53),(0xc5b333270c98,48,54),(0x84d24261e718,50,52),(0xf77cc6b9ff42,51,53),(0x4f1bd904ec610,52,52),(0x2068f7cb41b67,52,53),(0x5ae4eb1e4605c,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t10552 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10552

namespace W113Vega13.C00.N10556
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10556
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10556.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1905a039f714a760,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e0205320a310f300a230221061f020e140f]⟩,⟨2,0x199cf2cc4f159574,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x132020130020304]⟩,⟨2,0xebdfcfdd2897564,0x1001010121000,[.raw 2 0x1f7777f 17 0x12f0205340a310a300a230821020e0f0d]⟩,⟨2,0xbdb390cbb28535e,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13402012a01290128012701261421461f141a01af11]⟩,⟨2,0x185eda7e89b339a2,0x1001010120000,[.raw 2 0x1f777ff 20 0x13402012a01290128012701265a21141a01af0f]⟩,⟨2,0x45646958e2e08d0,0x1001010120100,[.raw 2 0x1f777df 24 0x1340202044133412c022914240a233021041d020d018211]⟩,⟨2,0xd740d93b9a666be,0x100102111000,[.raw 2 0x37df57f 8 0x13302012b020204]⟩,⟨2,0x11bc96f2ec0e34be,0x100101112000,[.raw 2 0x37dd5ff 8 0x13302012c020204]⟩,⟨2,0x10e2201f24e902f8,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x12e0205320a310f3032230221061f020e140f]⟩,⟨2,0x433bc63480a1e4e,0x100201111000,[.raw 2 0x37fd57f 12 0x1330201310130012c020208]⟩,⟨2,0xb90b38c6c7a285e,0x110101021011,[.raw 2 0x35ddf75 24 0x4133412c022914240a233021041d020d0182110134020204]⟩,⟨2,0x6f9a296034283ee,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b0222040133020204]⟩,⟨2,0x8dc41e486b121fc,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020133020204]⟩,⟨2,0x50892cf757593b2,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10556.length) := [(0x176f0045d9ce9c08,1,21),(0x82c1ac320b57642,2,39),(0x18e36cbafae04dcc,3,16),(0x2778e1b146f8da1c,11,14),(0x660bf20d910ce60,11,18),(0x2c195ddea99f468,12,17),(0x3274243b902e20c,12,26),(0x9ee14c380d606d34,12,33),(0x806a42416873124,13,14),(0x4ffee17637da830,13,44),(0xe120c43c1e08ac2,13,49),(0x1bdb39f76306cb6c,14,14),(0x251829485d655e0,14,17),(0x186dcf58fd5cefb4,14,18),(0x24cddf91dd2ac800,14,26),(0x12f1a53625428cec,14,33),(0x37f26fbcdc1c0696,14,46),(0x7fe7342dd0441f8,14,52),(0x21e687ce7fefc0d0,15,46),(0x120f68be4b48c388,16,26),(0x78a8872679eafd8,16,33),(0x5bdf524f08cf6ee6,16,44),(0x5538e658126d81c,17,17),(0x358aaa447f1e9c8,17,33),(0x5b3e753af4b1a5ec,17,52),(0x125ee95fe0e31030,18,51),(0x192c935d479d80cc,19,33),(0x545798d540e73ce0,19,46),(0x5a29df19d02184d0,20,35),(0x868f324dc4d29b8,21,29),(0x6682626f1c59f66,21,46),(0xf103900a81cde54,21,48),(0x26393317c2ab05e2,21,49),(0xb509ee0655bde94,23,36),(0xf427618d69e13f6,23,52),(0x5220fa0633d72d90,24,34),(0x29ed3d12132428,25,29),(0x529b7ada1c81628,25,35),(0x785c720e024610c,25,49),(0x3007bc5cef7e9768,25,52),(0x485df9db3162e40,26,32),(0x275ea8cbb331f4a4,26,35),(0x72d1c6da35f4a22,26,46),(0x47b2e74dc0bbb63e,26,49),(0x4c54bb1f962f1fe0,26,52),(0x1f8dc3094285a6cc,28,34),(0x5ca2abc9d70efeec,28,36),(0x1286ef285e3632fc,29,29),(0x1046932a5c6d9320,29,35),(0x160caeef54cfa34,29,49),(0xa6eed80b2013724,30,35),(0xa6df08cbdba609c,31,31),(0x43cd0f9cffdf81a0,31,36),(0x485df9db3162e40,32,32),(0x70ed39957f8cac8,32,33),(0x137595767f4c17d8,32,34),(0x1cc2a1e2b18f9580,33,33),(0x1265026a003dcb57c,33,35),(0x3a3a1a4489cc5838,33,46),(0x51c67ccd3fc9dc08,33,49),(0x195deb1c9478be6,34,38),(0x554c03149e3c9ce,35,39),(0xf81b6086a678188,35,41),(0xa1e92146e94e41c,36,39),(0x3683741e3aa9e3f,38,49),(0x9624edbe0624c8,38,52),(0x740f16c874e4134,39,51),(0x12bf336b14a549a,40,44),(0x747955e75507701,40,52),(0x3cdbd8c4be0cbf6,41,44),(0x1090ae7e16f0452,41,46),(0x86fa296b8178ab,42,46),(0xccd78216cbb744f,42,48),(0x793ce0654df2aac,42,52),(0x2c567f4b5e8b7eb8,44,50)]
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
theorem conclusion : AffineWireTree.Solves t10556 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10556

namespace W113Vega13.C00.N10557
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10557
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10557.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1646c9d0,0x1001020111000,[.raw 2 0x1f7f57f 19 0x12f0205320a310f300a230221061f020e140f]⟩,⟨2,0x8ead796,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1320201340130012f06]⟩,⟨2,0x55c05f,0x1001010110002,[.raw 2 0x1f775ff 6 0x13202013402]⟩,⟨2,0x1efbb82,0x1001010112000,[.raw 2 0x1f775ff 6 0x12f02013402]⟩,⟨2,0xaa3032e,0x100102111000,[.raw 2 0x37df57f 8 0x13302012b020204]⟩,⟨2,0x365ba9f,0x100102111100,[.raw 2 0x37df55f 8 0x133020204012b02]⟩,⟨2,0x41f356,0x110121001110,[.raw 2 0x35ddf57 10 0x1340130012f06013202]⟩,⟨2,0x8ce0ca1,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020133020204]⟩,⟨2,0x30aeef5,0x110101201110,[.raw 2 0x35ddf57 12 0x1340130012e022308013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10557.length) := [(0x1d0ff,0,0),(0x3a19a,0,1),(0x3a1ae,0,2),(0x3a220,0,3),(0x3a130,0,4),(0x3a281,0,5),(0x3a1ba,0,6),(0x3a245,0,7),(0x3a206,0,8),(0x3a1f0,0,9),(0x3a1b0,0,10),(0x3a1cf,0,11),(0x3a1b9,0,12),(0x1d10a,1,1),(0x3a213,1,2),(0x3a231,1,3),(0x3a3a5,1,4),(0x3a203,1,5),(0x3a1a1,1,6),(0x3a0f5,1,7),(0x3a138,1,8),(0x3a1cc,1,9),(0x3a25f,1,10),(0x3a1bc,1,11),(0x3a20f,1,12),(0x34a15a3c,1,14),(0x6acb27e,1,17),(0x4227a74,1,29),(0x7c10ab1,1,32),(0x9eecb4a,1,33),(0xaf02e32e,1,35),(0x9a66daa2,1,46),(0x3b8d6d4a,1,47),(0x7c966c8,1,51),(0x1d0c8,2,2),(0x3a22f,2,3),(0x3a37b,2,4),(0x3a1e2,2,5),(0x3a1a9,2,6),(0x3a160,2,7),(0x3a14a,2,8),(0x3a1e3,2,9),(0x3a236,2,10),(0x349f449e,2,11),(0x3a20d,2,12),(0xb0a82a9d,2,46),(0x36b5eb81,2,49),(0x1d0b7,3,3),(0x3a0e5,3,4),(0x3a13a,3,5),(0x3a282,3,6),(0x3a28d,3,7),(0x3a29c,3,8),(0x3a1fd,3,9),(0x3a1de,3,10),(0xa720bd43,3,11),(0x3a1e6,3,12),(0x1d397,4,4),(0x39fa2,4,5),(0x3a282,4,6),(0x39f28,4,7),(0x3a05a,4,8),(0x3a210,4,9),(0x3a3ca,4,10),(0x3a242,4,11),(0x3a346,4,12),(0x767ef674,4,35),(0x15077a08,4,44),(0x9f010566,4,46),(0x1d075,5,5),(0x3a2c8,5,6),(0x3a353,5,7),(0x3a315,5,8),(0x3a23a,5,9),(0x3a165,5,10),(0x3a274,5,11),(0x3a20c,5,12),(0x1d0ae,6,6),(0x3a192,6,7),(0x3a179,6,8),(0x3a1bc,6,9),(0x3a1f4,6,10),(0x3a192,6,11),(0x3a1af,6,12),(0x1d19a,7,7),(0x3a2e6,7,8),(0x3a1ca,7,9),(0x3a0df,7,10),(0x3a1bf,7,11),(0x3a12d,7,12),(0x1d10c,8,8),(0x3a1ca,8,9),(0x3a160,8,10),(0x3a1a9,8,11),(0x3a165,8,12),(0x1d0eb,9,9),(0x3a1ec,9,10),(0x3a1cd,9,11),(0x3a1ee,9,12),(0x1d142,10,10),(0x3a1f0,10,11),(0x3a232,10,12),(0x1d0d9,11,11),(0x3a1ba,11,12),(0xf54651b,11,14),(0xe54b046,11,17),(0x1087d2bd,11,26),(0x1cbad9f8,11,33),(0x47e9aee5,11,44),(0x5afe18c7,11,52),(0x1d11d,12,12),(0x121130c7,12,26),(0x47367788,12,44),(0xbc85eb17,12,47),(0x2e5efd0c,12,50),(0x1857a78,13,44),(0xcc7679,14,14),(0x4121b2d,14,29),(0xe3d0a98,14,48),(0x2a64a4c6,14,49),(0x7cc73c1,16,35),(0x30aa6a5,17,49),(0x289b39,19,29),(0xbc9e55b,21,34),(0x3fb4097,22,34),(0x113f785c,22,36),(0x380b4d16,24,34),(0xb26a5c6,25,49),(0x1b7ee63,26,29),(0x75edc75,26,35),(0x5813412,27,36),(0x13c4933,29,33),(0x1a9472b7,29,35),(0x19307577,29,46),(0xdb06ae6,29,49),(0x11b6afea,31,34),(0x8121cdf,32,49),(0x109e0138,32,51),(0x1f53c60,33,33),(0x40234fa1,33,35),(0x16016abd,33,46),(0xe44f8db,34,44),(0x25bd27c5,34,46),(0x4ec9680f,34,51),(0x41c549dd,35,36),(0x5a5ab2fc,35,46),(0x2736b6be,35,47),(0x67cdecd6,35,48),(0x3320a1ef,35,51),(0x51831d,36,39),(0x1a18a21b,36,43),(0x93367562,36,44),(0xb340ee78,36,46),(0x2fe687e1,36,51),(0x133dce5d9,36,52),(0x58f4c3e,42,48),(0x3addb34a,44,48),(0x1860b6c3,44,50),(0x37b1c799,46,48),(0x447439b6,46,50),(0x682fcbf7,46,51),(0x5b5ca5fb,47,49),(0x11302e1e,48,49),(0x2e3729bc,48,51),(0x604aa82,48,52),(0x26b618f6,49,49),(0xc5d01e,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x106e62,![5,-10,-8,5,-40,12,-1,21,13,-1,-12,0,-9]),(0x1b1fef,![2,-2,40,1,-9,12,-1,-21,13,-2,-2,4,-2]),(0x2838fbc,![2,-2,0,4,0,-2,-1,0,-1,-1,0,3,2]),(0x329789,![7,14,9,-21,-13,-40,24,8,17,7,2,15,9])]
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
theorem conclusion : AffineWireTree.Solves t10557 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10557

namespace W113Vega13.C00.N10559
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10559
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10559.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x182e51f5a104a,0x1001020111000,[.raw 2 0x1f7f57f 19 0x12f0205320a310f300a230221061f020e140f]⟩,⟨2,0x103bb8ac5e80a,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x132020130020304]⟩,⟨2,0x15c51247fa3a0,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e0205320a310f300a230221061f020e140f]⟩,⟨2,0x6a2c35be181c,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x6606af15a2b8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x228d6ba3c630,0x110211000111,[.raw 2 0x35f5fd5 19 0x5320a310f300a230221061f020e140f012e02]⟩,⟨2,0x17b47d270ec8,0x110121001110,[.raw 2 0x35ddf57 8 0x130020304013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10559.length) := [(0xe7c905207f90,1,27),(0x2588769faf0,2,14),(0x18cf71034e870,2,19),(0x12dbf47ccab98,2,29),(0x22654590ad96a4,3,36),(0xf68c1b140232,11,52),(0x14f286847445c,12,33),(0x3e3ec54598134,12,46),(0x94beaa06b478,13,33),(0x29f19e5c79fd4,13,35),(0x2b63057d590d6,13,46),(0x27aa32247e3e2,13,47),(0x4500a35546fc,14,14),(0x72f27317b14,14,17),(0x575e0566f0c4,14,25),(0x35cf56a230ac,14,26),(0x57779b11e6c4,14,29),(0x145e173fd98,14,47),(0x34272abf39ae,14,50),(0xfd8ddd83a798,15,35),(0x38bca0a3c772,15,46),(0x6c6eb362488,17,29),(0x106d0c312124,17,43),(0x943013c7ab28,17,49),(0x116d7ee08bc26,17,52),(0x1cdf19c263b0,18,33),(0x6f85e0782604,18,51),(0x32dcf8a050430,20,35),(0xf07544d19250,21,35),(0xa062abc6c1b4,21,51),(0x14921295ca668,22,36),(0x777844ad6f2c,22,48),(0xd07b35b7c114,22,51),(0x1b3b0d40fe954,24,35),(0x18c15d4298840,24,49),(0x3f66cb92bfa0,25,29),(0x72487c1284c58,25,35),(0x1ed1dbe20678,25,43),(0x60f5553f9b10,25,44),(0x6a4122ce0ee24,25,46),(0x75357a29c4d8,25,47),(0x867a48d1772c,26,35),(0x179ea08e0e648,26,52),(0x2a42ddcc53acc,27,48),(0x27fa8b2b9528,28,51),(0x67848961c770,28,52),(0x34cbe2759a90,29,29),(0x2c75589b72ac,29,48),(0x36102e4214c74,29,49),(0x1cec818c9f1de,29,52),(0x34ae5497e170c,31,35),(0x9b48c61e8df68,31,36),(0x10a8dc7cf1538,32,43),(0x38faca1405e8,32,44),(0x5b87837f2b71a,32,46),(0x5ab4a4517b6c,33,33),(0x914a1c4e1d59c,33,35),(0x1a6dc4552f8,33,40),(0x2a921a35fb5ca,33,43),(0xebe8be0ae61c,33,44),(0x869139421e44,33,47),(0xc6b27f0f3b80,33,50),(0x20596aee8e530,34,48),(0x9380ec037506,35,38),(0x4c734cbbda2e,35,41),(0x4cfee8d9f3e90,35,48),(0xf01df70480c,36,39),(0xf5e0b83847,39,39),(0xacf2c32bde6,42,48),(0x524642b0944d6,43,43),(0x3b85e9b498e27,44,47),(0x4c65a9175db43,44,52),(0x40cfe62b9baec,46,46),(0x580de33ba8640,46,48),(0x9dcfd559811e5,46,51),(0x5884557cbbc39,46,52),(0x70a15e69cb89d,47,49),(0x2782c95bd88f,47,50),(0x1d56900615b0d,47,51),(0x27236eb2b46a2,47,52),(0x25849a1c16557,48,49),(0x34d7f43e81940,50,51),(0x43dc54e0e493f,52,52)]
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
theorem conclusion : AffineWireTree.Solves t10559 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10559

namespace W113Vega13.C00.N10560
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10560
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10560.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1a25195a64614ab440d4d941b4a,0x1001020111000,[.raw 2 0x1f7f57f 19 0x12f0205320a310f300a230221061f020e140f]⟩,⟨2,0x13604b4c83c658b04d2bb7c698,0x12011000011,[.raw 2 0x3df5ff5 10 0x13402012e020b020206]⟩,⟨2,0x3651e7fdb1fbe303ca401da8c8,0x112011000011,[.raw 2 0x35f5ff5 10 0x134020b04012e020204]⟩,⟨2,0x7318eb906ff1091c7ed392e89a,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x132020130020304]⟩,⟨2,0x9e08cd92dc92c944fd90ece42e,0x1002100111000,[.raw 2 0x1fdf57f 10 0x12e020134020b020206]⟩,⟨2,0x1c0203549f162e1f9eb5fc0520,0x1100120111100,[.raw 2 0x17df55f 12 0x12f0224020b020208013402]⟩,⟨2,0x4d1b669dec39685d115e5c2938,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f02240202060134020b04]⟩,⟨2,0xfb59b542ac6ad644c54415f7c,0x112011000111,[.raw 2 0x35f5fd5 10 0x134020b020206012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10560.length) := [(0x3b76383fcf990ad7b8314ccd3c,1,18),(0x952dd19928cea2d8b3216ae1e8,1,32),(0x1ac9e47a1fa9cf2bc101735b62,1,33),(0xbcb76be8c308bc9bed5cecb3f0,2,17),(0xe95986670f6d6558a5d6b70a88,3,12),(0x716f9ace2660af0da628e97210,3,33),(0x16fa5f3c60019652afb4b54479f4,4,46),(0x3dd62e844437cfdeb58681b53c,11,16),(0x5a532e715026913123b7dd988c,11,18),(0x41924644b43913e90bf6ef0dd0,11,19),(0x49c34ccc87ee3fab71020bed5c,11,31),(0x849745ea6e354a6d9121d562ea,11,49),(0xf30eb9b56aad714db697c11b3c,12,17),(0x7daea4d689267995e2926fa474,12,18),(0x36a91f07a950db49b0b02591af4,12,26),(0x32e57e69363e366a1252a23ef0,12,28),(0x483c69bb95d147ddf0e0f2465fa,12,33),(0x3fb2e80bb43fdb643042797762c,12,44),(0x192b4caa99c1f8a6bbc9fb407ec,12,45),(0x83ea73ded1cc5dc8cb925098326,12,47),(0x100b7d5b5dd9442d73822350dd8,12,52),(0x71042601923d5150f1e45fa90a8,13,35),(0x67fd31a6a3a8678c5bab294daa,13,46),(0xeb2e91e0f24f1450933c9bdcb8,14,14),(0x9486b61dccc84e4c39bf2041e8,14,29),(0x1647821643c1edb6bf04f51c28,14,32),(0x5c0e98a4dccbcd065374ee5ea8,14,35),(0x36d0f7de0df7b956e0bde6850,14,39),(0x7311d6a59aec52c1f05bfd2bd4,14,48),(0x2e62d260ea3ae1f53735cad190,15,35),(0x16ada68c06808118754981493de,15,46),(0x562abbce04ad006ea20956c50,16,31),(0x1039c6eb1822b425cc5f2e014a,16,33),(0x20c8efa3c7503bf982942b0134,16,34),(0x464f817e05423062d5a2830c,16,39),(0x48459384f90590d24a017663f28,17,36),(0xb8430db710b0c8ead545acc75e,17,49),(0x7160c7dac98737d95723c5f7aa,18,48),(0x2698a1bd58d366658c69f3060,19,29),(0x2b9b62c9f947c759ab3d42fe3c,19,32),(0xdd9319e8b4cd59d459a322f88,19,33),(0x2249006164f54774de1dec54fa8,20,35),(0x40aff04d63f5cf718a85bead4c,21,35),(0x2d7c6c2134b7bbdb654719f1ac4,22,36),(0x114d8a487bffa9e82c7c9faabb8,23,35),(0x4ffa6731f3ce7fc1fda73c6fb8,24,35),(0xadee27eecc0b732aa4c7d997ae,24,46),(0xf53af3c6c14c44fb0352d9e0fc,24,49),(0x4d84f134fd0e183dc8cde6fa10,24,51),(0x23d5928c20169e04a961c624ea,25,33),(0x2c442e4379d0b2282b111efcf24,25,46),(0x61aa8fb646c2811591f53734ac,25,51),(0x4221029e0ebac10eabe7c44d400,26,35),(0x1b20c28bc95fc994159682b60e6,27,51),(0xc18a1318a47119e4d3aa7994ec,28,36),(0x1685e831a770fcddd007fa7a2c6,29,49),(0xe97e77ba5da13faa2f8fb8b784,31,35),(0x67ef4847a66b108f21b12224fd0,31,36),(0x63d318541664889106cf41ec50,32,36),(0x5f238d32e5c1aaf2c04ee1486,32,39),(0x3a0671c828a9e6add3f3f7619c,33,33),(0x4801f3bfe02568c35885abf188e,33,35),(0xacabb7304c235ba3d499f2ae0,33,44),(0x1190cd61bec28056d2ee8243eaf,33,46),(0x1043375bf92b4efc15ed548637d,33,47),(0x657905874e1157f3c9a936ba88,35,38),(0x4bce7f477764f94655a3c4e7dc,35,42),(0x1f12bc29ac9a94c4dd9a3a16a2,36,39),(0xaeedecbfa0f43f9d22ff76a498a,36,44),(0x2100d14042528d6145f6c93d79,39,48),(0x8ab48d1ff0d9deb46aac45c1e2,44,48),(0x3e861d59771a9960701ba78288,46,48),(0x55828f12359e9ddc4b00377987,47,49),(0x2143a4ca07e2b93c08a24f6346d,47,51),(0x2f7b6666c7e348751c13bdc386b,48,49),(0x1beca83b4014913dd19c743af6,50,51),(0x72cf7d48ed88506794da8291fa,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x30a6ce44a1d45f5dac96e43c10,![0,0,0,0,4,-2,-1,2,-2,-1,-2,1,1]),(0x31c05e83b219e573ffc9ebd8,![23,-26,-26,23,8,-22,35,-29,-22,-24,37,-10,40]),(0x496499f545440c9ef52395594,![0,1,2,0,3,0,1,-2,0,0,0,-4,-3]),(0x1c54d21c371c6062d82f0f64,![2,-32,40,2,-5,11,-1,9,11,-29,-9,-4,14]),(0x3a9ecc894a720940bbc20330,![11,7,40,11,14,0,7,-17,0,5,-14,4,7]),(0x1212e413104eb3ec0ab3d5ca4,![11,-10,-12,10,40,-24,-9,-3,-24,-13,15,5,8])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10560 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10560

namespace W113Vega13.C00.N10564
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10564
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10564.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x12e29500fac516,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x25db0dcfb139a,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013202]⟩,⟨2,0x210f385c8946c8,0x1001020111000,[.raw 2 0x1f7f57f 8 0x12f020130020004]⟩,⟨2,0x1ead15cbb6e366,0x1001010112000,[.raw 2 0x1f775ff 8 0x12f020132020004]⟩,⟨2,0x99bda921f2c88,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e020130020004]⟩,⟨2,0xa5f67b693fbd6,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x6d3c8668b8792,0x110211000111,[.raw 2 0x35f5fd5 8 0x130020004012e02]⟩,⟨2,0x4946ac65ee71a,0x110101002110,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10564.length) := [(0x1fcb5d6fbc598c,2,19),(0x16a97e35cb226c,2,39),(0x3915004e83ebbc,2,44),(0x986acacc7e104,4,18),(0xe1077d84b373ac,4,46),(0x1af17a4a1ad47c,4,50),(0x31201b8951345c,11,27),(0x719c9224cc7ac6,11,48),(0xa36075835a2d4,13,14),(0xc70fdbd987ac8,13,18),(0x12bdc29952c0b8,13,29),(0x3e21dafc7ef8c,13,32),(0x24b30058228d8,13,33),(0x338cda86e4ffe0,13,35),(0x177eb6f69b7e8e,13,46),(0x21267d2e8096a,13,47),(0x3079de0bebf76,13,49),(0x519e986dabce08,13,52),(0x5805948f5df20,14,14),(0x1fc68474c0124,14,22),(0x91c381372d3e8,14,25),(0xb05e2627a640c,14,29),(0x6664c009bbd84,14,35),(0x60bdafe1556a4,14,43),(0x32fe4d0e162a6,14,44),(0x5e864710ee2118,14,45),(0x4facae436e2c4,15,35),(0x3f47a03a3180ba,15,44),(0x2fadd3026dad96,17,47),(0x3eebb2912e9d8,18,32),(0xb6583d264e7524,18,36),(0x24dd1b9daa29c6,20,35),(0x25adbce1b010a,20,49),(0x5032cfe6c146d2,21,35),(0xde84e7b0f48c0,21,49),(0x84454678ddb0e8,22,36),(0x854c2090dacafa,23,35),(0x219571cf798220,24,34),(0x320ba2a1fd6c78,24,49),(0x113254adb21510,25,29),(0x3f47a03a3180ba,25,44),(0xce1e071c9e7e0,25,46),(0x2b4f80f77cce76,25,49),(0x1b29b74cfc3cba,25,50),(0x1d5ef204d26816,25,52),(0x1d5ef204d26816,25,53),(0x468f9d07837ece,26,35),(0x754ff21829822,26,49),(0x1df7abaa671b26,27,48),(0x3577ddabe6d7c4,27,49),(0x20da7375c53ddc,28,36),(0x250bf7e1fffec,29,29),(0xc04d7c3522b00,29,32),(0xf0ffb7f8a2eee,29,47),(0x3d4223ff5b0674,29,49),(0x4c32f34712f2fa,29,53),(0x68527ae9b2d78,31,31),(0xcfc6e3b1095174,31,36),(0x9d4d3e6af489c,32,44),(0x64c42c78240c2,32,50),(0x33dd0690e3eb2e,32,52),(0x2b1615850c28c,33,33),(0xc3ba7247e2cce0,33,35),(0x1861605f048434,33,36),(0x2121875b2178e6,33,44),(0x163a19daa48a,33,52),(0x26aa892de3f62a,33,53),(0x13c6fcfc28f7c,34,48),(0x5e932330878bf,35,38),(0xee4a451dbe8db,35,41),(0xad595116705a30,36,52),(0x1287fc2d9d359,38,47),(0x688a368e03743,38,49),(0x47d527eacfc29,39,48),(0x5193e510ff5c1,41,47),(0x1cf8956c317b3,42,48),(0x7233405b87bea5,43,52),(0x19475aa6a0cf6a,44,45),(0x5cf8ce8a1828ed,46,47),(0x65bf6742d5961,48,51),(0x3c5158c03c789f,49,52),(0x226dd2ea52bfa0,52,52),(0xd917c3b09ded41,53,53)]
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
theorem conclusion : AffineWireTree.Solves t10564 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10564

namespace W113Vega13.C00.N10565
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10565
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10565.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x9b40d00c25e31bdc,0x1001010112000,[.raw 2 0x1f775ff 8 0x12f020132020004]⟩,⟨2,0x13f6530e0a94df7f,0x12011000011,[.raw 2 0x3df5ff5 10 0x13502012e020b020206]⟩,⟨2,0x3d9301a362d621d,0x112011000011,[.raw 2 0x35f5ff5 10 0x135020b04012e020204]⟩,⟨2,0x5c25f7a67d472064,0x1002100111000,[.raw 2 0x1fdf57f 10 0x12e020135020b020206]⟩,⟨2,0x24a046c0b3dac94,0x1002100111100,[.raw 2 0x1fdf55f 10 0x12e0202040135020b04]⟩,⟨2,0xb9b92c03a468140,0x11021000011,[.raw 2 0x3d7dff5 12 0x13502012f0224020b020208]⟩,⟨2,0x5e2e59d5d703fca8,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f02240202060135020b04]⟩,⟨2,0x4ae1c50f35bb1e9,0x12011000111,[.raw 2 0x3df5fd5 10 0x135020204012e020b04]⟩,⟨2,0xe2fd7ba93dfe324,0x110211000011,[.raw 2 0x35f5ff5 12 0x1350224020b06012e020204]⟩,⟨2,0xe463fb8a3e78e8f,0x112011000111,[.raw 2 0x35f5fd5 10 0x135020b020206012e02]⟩,⟨2,0x861bf3189d79450,0x110101002110,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0xdab58787ffe6998,0x111021000011,[.raw 2 0x357dff5 12 0x135020b04012f0224020206]⟩,⟨2,0x10cad5a58602ebbc,0x110121000011,[.raw 2 0x35ddff5 12 0x1350224020b06012f020204]⟩,⟨2,0x6330da38762db0,0x111201000011,[.raw 2 0x357dff5 16 0x13501320131020b08012f0224020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10565.length) := [(0x4e74856dcc5f4d8,1,33),(0x88b51d329ce1cb0,2,19),(0x69508c239ee356e,2,39),(0x8e878556503beee8,11,19),(0x7ab29a2401eff140,12,13),(0x451b9eeacc19ec98,12,26),(0x3f2c4e1a28128cd1c,12,33),(0x227909d401a75984,13,33),(0x28a1d87132cc30468,13,35),(0x6cbb72edffce83c,13,44),(0x18096f6796edf858,13,46),(0x44661073b2d4c1c4,13,49),(0x235f5fda9eed2b68,13,52),(0x85a11c186cc31578,14,14),(0x9a520de8b4f628a8,14,35),(0x1076b484738134c42,14,47),(0x40f5863bce6b62c0,14,53),(0x1701381053683d24,15,44),(0x526d8e67d8225068,15,46),(0x6a09fc6bba9c782c,15,50),(0x3ec39df1704c3e0,16,26),(0x30db6ffe44fb7700,16,36),(0x3ce5886cc70075b0,17,46),(0x7efd0e06dd2308d4,17,47),(0xdf04b0594dce21e8,18,36),(0x2e3d09bcafdd5a96,18,47),(0xaa3104607e34ee0,19,51),(0x54562e12fdd42748,22,35),(0x2752077f970138f20,22,36),(0x683e7394072ffed0,22,47),(0x1524003fc6a67c48,24,24),(0x7790e7b81271ff60,24,34),(0x1b8b7e55e17581610,24,49),(0xca43e102623544c8,24,51),(0x18bc4f949709dc88,25,34),(0x149db09807a3478b0,25,46),(0xd3890b9dfa4a8444,25,49),(0x119aea5392bb63064,25,50),(0x12759b5ba15094f0,25,52),(0x1231e67348837d78,26,34),(0x33d14c16aaa002fa0,26,35),(0x79ecc043c0fe793e,26,52),(0x65a5bcd4ebaf0400,27,35),(0x94e05bd7ab876d48,28,36),(0x56da300f68274164,29,49),(0x1a5f515c96417be40,31,36),(0xdd6e43cc1725f94,31,49),(0x8ba6251bf226d1fc,32,46),(0x84f1cf691e4cf43c,32,50),(0x40f5863bce6b62c0,32,52),(0x4486443b46ab79f4,33,33),(0x8340f7cda696c604,33,34),(0x2f20b028126ee13b8,33,35),(0x20a4cdaa55ed8d844,33,36),(0x1201e484a030ec016,33,46),(0x32644d6de18070cc,33,49),(0x2026492c1f581a04,35,38),(0x988032137a7e2c,35,39),(0x3885cbac970b0a00,35,40),(0x5d03611afb34772e,35,42),(0xdc310e4ab70f898,36,39),(0x140956f839f581b0,36,40),(0x1519930641d4e820,36,44),(0xdf967d1d7866f6,38,47),(0x1408b2bef85d23ee,38,49),(0x88bd9f5f806aa25,38,52),(0xe7d6132681aefd2,39,47),(0x1e3f39722faf73e,40,44),(0x6eb5df6b6ad20b7,42,48),(0x44320623ffd1d63,42,51),(0x4a80561e007cdd70,44,45),(0x182017d9b9f98da2c,44,47),(0x19fccf846cc054235,46,47),(0x2b94f2a443b089c6,48,49),(0x945ac88f7eb747ae,48,52),(0x81de097781f42ef2,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t10565 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10565

namespace W113Vega13.C00.N10567
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10567
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10567.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x3a113,0x1001020111000,[.raw 2 0x1f7f57f 8 0x12f020130020004]⟩,⟨2,0x462d8,0x1001010112000,[.raw 2 0x1f775ff 8 0x12f020132020004]⟩,⟨2,0x21eb3,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e020130020004]⟩,⟨2,46286,0x110101002110,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x23c49,0x120100111100,[.raw 2 0x37df55f 8 0x135020b04012b02]⟩,⟨2,79298,0x110211000111,[.raw 2 0x35f5fd5 8 0x130020004012e02]⟩,⟨2,63689,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10567.length) := [(13434,0,0),(26996,0,1),(27150,0,2),(27553,0,3),(27734,0,4),(27215,0,5),(27467,0,6),(26582,0,7),(27219,0,8),(27179,0,9),(27270,0,10),(27448,0,11),(27096,0,12),(0x2689b,0,13),(0x131b28a,0,36),(0x1cbfe,0,53),(13612,1,1),(27255,1,2),(27294,1,3),(27624,1,4),(27158,1,5),(27269,1,6),(26864,1,7),(27186,1,8),(27293,1,9),(27294,1,10),(27380,1,11),(26924,1,12),(13613,2,2),(26940,2,3),(27225,2,4),(27171,2,5),(27231,2,6),(27328,2,7),(27169,2,8),(27466,2,9),(27336,2,10),(27212,2,11),(0xb6468,2,12),(0x2fa0d,2,29),(0x5fe3c,2,44),(0x322a2,2,53),(13545,3,3),(27690,3,4),(26661,3,5),(27386,3,6),(27084,3,7),(26629,3,8),(27762,3,9),(27505,3,10),(27385,3,11),(0xf751a,3,12),(0x350017,3,36),(13976,4,4),(26659,4,5),(27155,4,6),(26688,4,7),(26669,4,8),(27301,4,9),(27091,4,10),(27597,4,11),(27792,4,12),(0x39ba2e,4,46),(0x1a37e9,4,49),(0x40cd3a,4,50),(13630,5,5),(27279,5,6),(27809,5,7),(27259,5,8),(27586,5,9),(27230,5,10),(27052,5,11),(27273,5,12),(13452,6,6),(27430,6,7),(27287,6,8),(26881,6,9),(27362,6,10),(26938,6,11),(26996,6,12),(0x60a49,6,51),(13670,7,7),(27804,7,8),(27011,7,9),(27026,7,10),(27160,7,11),(27094,7,12),(13626,8,8),(27561,8,9),(27218,8,10),(27058,8,11),(27260,8,12),(13272,9,9),(26967,9,10),(27155,9,11),(27243,9,12),(0x28a622,9,36),(13487,10,10),(27396,10,11),(27774,10,12),(13572,11,11),(37562,11,12),(0x799b6,11,13),(0x1185d4,11,53),(13086,12,12),(0x810cc,12,17),(0x18eba1,12,47),(0x1eec5a,12,50),(0x460de,13,46),(0x3a0f5,13,50),(58270,14,25),(89122,14,26),(0x2f12e,14,27),(6199,14,39),(0x78d45,14,44),(0x37918,14,46),(0x2737b,14,47),(0xbe58b,14,49),(0x3999d,14,51),(75676,14,52),(0xf5a2e,15,35),(0x20dce,17,49),(0x58543,19,35),(0x23647,20,35),(0x44e20,21,35),(0x57d3c,23,35),(0xbc7af,24,34),(0x52248,24,49),(0x5ce59,24,51),(0x30ce1,25,34),(86146,25,44),(0x4a454,25,46),(0x2bc3c,25,49),(0x4189d,25,50),(34383,26,32),(0xd928f,26,35),(41306,26,52),(0xedda2,27,35),(42564,27,36),(47842,27,48),(91626,28,35),(0x44054,29,49),(0x38537,30,35),(0x33bdd,31,48),(34590,31,51),(0x551ec,32,49),(0x1ccd05,33,35),(0x67b6f,33,52),(0x96604,34,52),(29393,35,41),(0x48544,35,53),(0x105688,36,44),(0x61322a,36,50),(0x19ded4,36,51),(16008,38,47),(1702,40,47),(0x2a65b,44,52),(68800,44,53),(0x5486f,45,47),(0xf7307,46,53),(53353,47,47),(0x2360fa,47,49),(75962,47,52),(0x11bc11,48,49),(0x1269af,49,49),(0xd8cf7,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(695,![40,-4,-17,28,0,-15,-1,-3,-15,-23,16,-12,20]),(35205,![1,1,0,2,4,-2,0,-3,-2,0,0,1,0]),(1191,![12,13,0,19,40,-21,-3,-28,-21,4,2,15,4]),(704,![40,8,-8,10,1,-6,-34,23,-6,-19,20,-30,-21]),(358,![18,12,8,13,-17,-2,-1,3,-2,-16,-17,4,40]),(691,![17,8,-10,-32,-10,-26,10,22,-26,40,8,3,14])]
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
theorem conclusion : AffineWireTree.Solves t10567 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10567

namespace W113Vega13.C00.N10569
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10569
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10569.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 3 → CachedRows.Data := ![⟨2,0xaccaddd8e,0x1001020111000,[.raw 2 0x1f7f57f 8 0x12f020130020004]⟩,⟨2,0x6ddb675fe,0x1001010112000,[.raw 2 0x1f775ff 21 0x12f0205360f320a310a230221041f021a020e1411]⟩,⟨2,0x1e482d6c0,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e020130020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10569.length) := [(0x29d679b0e4,2,46),(0x6982a43864,4,46),(0x47ddd00bc2,4,50),(0x38c7552a80,12,33),(0x12ccaa7bfa,12,46),(0x85e185694,13,46),(0x47ce0c236,13,47),(0x3e0c1cd32,13,49),(0x12d3c6f8,14,16),(0x190963b9c,14,18),(0x190963b9c,14,22),(0x7044c828,14,24),(0x7044c828,14,25),(0x5afc0c7ae,14,26),(0x1d33505f0,14,34),(0x4f22f0d6,14,39),(0x9ccd5b2f,14,40),(0x949abc4a,14,42),(0x483fab7f7,14,45),(0x1eae23e98,14,47),(0x23157e8c8,15,35),(0xe0ae634cc,15,46),(0x20d9ba6ae,15,50),(0x47ce0c236,17,47),(0x4930075d4,18,35),(0x600c9c3a8,18,36),(0x242ad30ec,18,47),(0xe5b737ae4,19,35),(0x12ee73f0b8,20,35),(0x600c9c3a8,22,36),(0x6bf8df322,22,47),(0x3b9e196ca,22,48),(0x23157e8c8,23,35),(0x96de74958,24,35),(0x3b9e196ca,24,48),(0x15b01b9c0a,24,49),(0xe0ae634cc,25,46),(0x20d9ba6ae,25,50),(0x1f0b952638,26,35),(0x5954ccce20,26,36),(0x1d33505f0,28,36),(0xdc8e1c546,29,49),(0x138382b2e8,31,36),(0x3242d96b28,33,35),(0x24cf51240,33,36),(0x46053a7a,35,38),(0x40c260b28,35,40),(0x1fe090222,35,42),(0x600382b00,36,39),(0xdac3fb7478,36,54),(0x17707e162,39,47),(0xa003ecab,39,48),(0x1b2c31e6a,39,49),(0x670c00f5,41,49),(0x23e5260d0,42,48),(0x5eb9ebcc2,46,48),(0x12d1b5b2c2,48,50),(0x950b3f8f9,48,53),(0x950b3f8f9,48,54),(0xf0ba7da72,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x24802476c,![1,-1,-1,1,-4,1,-1,2,1,1,-1,-1,-1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t10569 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10569

namespace W113Vega13.C00.N10572
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10572
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10572.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x621b5291ed872f9a58a,0x1001010211000,[.raw 2 0x1f77d7f 19 0x12f020f321e310f3032230221061f020e140f]⟩,⟨2,0x1dfadbf396ad9a1ac24,0x1001010112000,[.raw 2 0x1f775ff 8 0x12f020132020004]⟩,⟨2,0x9ac8014e712014a6f72,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013202]⟩,⟨2,0x147cb95933a7a1732f1e,0x1001020111000,[.raw 2 0x1f7f57f 8 0x12f020130020004]⟩,⟨2,0x13956e3cd81e8775b0ac,0x120101011000,[.raw 2 0x37ddd7f 10 0x13802012b0222020206]⟩,⟨2,0xaf12270992961342f4c,0x110101021000,[.raw 2 0x35ddf7f 8 0x138020136020004]⟩,⟨2,0x2855ca358f91272ba3e,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e020130020004]⟩,⟨2,0x89524d9dc8d5a3e28f4,0x110211000111,[.raw 2 0x35f5fd5 8 0x130020004012e02]⟩,⟨2,0x18fe07efdb1212da77c,0x1021010100011,[.raw 2 0x1f777f5 10 0x12b0222040138020204]⟩,⟨2,0x80eae4283e1b3848d9e,0x1021010100111,[.raw 2 0x1f777d5 10 0x12b0222020206013802]⟩,⟨2,0x6866c0af9740eb4620,0x110101200111,[.raw 2 0x35ddfd5 19 0xf321e310f3032230221061f020e140f012f02]⟩,⟨2,0x1352a15ab4d9de51e96,0x1001201110001,[.raw 2 0x1f7d5fd 8 0x131020604013302]⟩,⟨2,0x3290aa7fa623c9fee8,0x110210001110,[.raw 2 0x35f7f57 8 0x133020131020604]⟩,⟨2,0xe0a4c9d6fc877f6408,0x110211000110,[.raw 2 0x35f5fd7 10 0x1300201320131012d06]⟩,⟨2,0x7be4e071a83cbb42b38,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201380222020206]⟩,⟨2,0x19b494218a9fcd18d80,0x1201010110001,[.raw 2 0x1f775fd 6 0x13402013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10572.length) := [(0x13df8d8251381586b928,2,16),(0x2598b4d153ba1f372582,13,46),(0x66adcb32f8f76a36bec,13,49),(0x153d8f380a21006d2dde,13,53),(0xc2e8b041621a08f6618,14,18),(0x5d371ab35ee59b54f70,14,22),(0x3a2d90d1938af432cf4,14,23),(0x5036a109446afc390e0,14,31),(0x1145ac4896880a2942e,14,39),(0xcd5577450833b57d98,14,44),(0xb2d0db0b397060047e4,14,47),(0x931adb4702924727b76,14,53),(0x13c579037b991ba59cf6,15,44),(0xc425e5b33656a1ad35c,15,45),(0x45ff437fd5d5b0b75d4a,15,50),(0xa6adb81a771d71055be,15,51),(0x156a251fe0c9debf0b9c,15,53),(0x324afbfbb136787c344,16,22),(0x275ebd13e7f9c47405d4,17,34),(0x2058fc81030f5b980d14,17,36),(0x3407d2260c99dcafa238,17,54),(0x16abdf42c75d7a1dd0c,18,34),(0x425d3e121c7c6f7bb16c,18,36),(0x3e3079e8e12a5573014,18,44),(0x12e202a9a30a6756cf7e,18,49),(0x7ca5610a7e89a156eb4,18,54),(0x881963442ae13875d7c,18,55),(0x3815e895ab206e98b88,20,35),(0x100b17e6998b35aa100e,21,53),(0x1937f37b80679a43d9c8,22,35),(0x7020d3e9ec42fffdead0,22,36),(0x17a880a209abc0fccd0a,22,44),(0xc49570652d70bf6feb8,22,53),(0x1dd65a57dd327591822,23,44),(0x198056f23326bb1e11ce,23,49),(0xa6adb81a771d71055be,23,51),(0xb5d6a0913e5d6fac73c,24,51),(0x1219429ebdba2fa87e2,24,53),(0x27f3e65382ee807224,25,27),(0x22c3169cba2830aa0004,25,50),(0x2b31c7dd2d9cb668a308,26,34),(0x2064072ccf7e25c5bd10,26,35),(0x874a461049b2185d07a,26,49),(0x4a99211261e826c2c22,26,52),(0xb96b755d5dcb91ea6b6,26,55),(0xcb7590102afca954d8c,27,35),(0x2016526c488808fd814,27,42),(0x21f29b4e64dde4acfdee,27,43),(0xedb28152e4b1ef739b0,28,35),(0xd655ecb47b620852644,29,49),(0x1506436010028a7dee42,29,53),(0x155e7d1a68a6deaeae68,31,34),(0x3315c5f9413bdbe8c67c,31,36),(0x277d6c91017e000ab64a,31,51),(0x11c5bea55b77d6fdc584,31,52),(0x1439d462de7afcb328ee,32,51),(0x3dcde03ae96befdbf2ca,32,56),(0x162b0fa72c58fe4ab14c,33,35),(0x8d0d040de4cdf6e773e,33,53),(0x27409532d1c8906ea2f8,33,55),(0x2147dfbe0853c79ed890,33,56),(0xae2ef86a54a34d92394,35,38),(0x4a51557c09f4be41ac0,35,39),(0x3b7efab697c0a4d02e4,35,41),(0x68f37bd9752aa618044,35,42),(0x7ef13bbb04df351ebd9,38,49),(0x2e96e5191e0aef6186,39,43),(0x3b46b86b40de0ba6b3d,39,48),(0x3d5710d3175e3c7fad9,39,49),(0xa39ae7233e9a845322,40,49),(0x4495ce181ee755543a,40,56),(0x66c4c219f2fddd835,42,42),(0x474370ba5d8f1d08e3e5,45,52),(0xdd0c9a690725268eef5,46,54),(0x216f44f343ae2232d2,55,55)]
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
theorem conclusion : AffineWireTree.Solves t10572 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10572

namespace W113Vega13.C00.N10574
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10574
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10574.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x1b288,0x1001010211000,[.raw 2 0x1f77d7f 25 0x12f0205380a320f3105300a241e230220041f021d020e0f15]⟩,⟨2,0x30105,0x1001010112000,[.raw 2 0x1f775ff 8 0x12f020132020004]⟩,⟨2,0x71b64,0x1001020111000,[.raw 2 0x1f7f57f 8 0x12f020130020004]⟩,⟨2,0x28627,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e020130020004]⟩,⟨2,21590,0x110211000111,[.raw 2 0x35f5fd5 8 0x130020004012e02]⟩,⟨2,39122,0x1101001010021,[.raw 2 0x177ddfd 8 0x137020139020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10574.length) := [(2730,0,0),(5589,0,1),(5394,0,2),(5529,0,3),(5756,0,4),(4950,0,5),(5310,0,6),(4814,0,7),(4881,0,8),(5171,0,9),(5193,0,10),(5289,0,11),(0x4e346a,0,12),(0x238829,0,36),(2916,1,1),(5430,1,2),(5853,1,3),(6232,1,4),(4681,1,5),(5401,1,6),(4355,1,7),(4656,1,8),(5074,1,9),(5044,1,10),(5236,1,11),(5729,1,12),(2658,2,2),(5421,2,3),(5601,2,4),(5053,2,5),(5188,2,6),(5023,2,7),(5072,2,8),(5201,2,9),(5216,2,10),(5246,2,11),(0x31e88a,2,12),(0x1fe0f,2,16),(2940,3,3),(6250,3,4),(4642,3,5),(5427,3,6),(4320,3,7),(4677,3,8),(5137,3,9),(5038,3,10),(5259,3,11),(5742,3,12),(0x988523,3,36),(3439,4,4),(4271,4,5),(5424,4,6),(3797,4,7),(4263,4,8),(4973,4,9),(4955,4,10),(5320,4,11),(6051,4,12),(0x2ad2a0,4,46),(0x17c28e,4,50),(2934,5,5),(5084,5,6),(6180,5,7),(5891,5,8),(5422,5,9),(5494,5,10),(5272,5,11),(4759,5,12),(2803,6,6),(4932,6,7),(5082,6,8),(5302,6,9),(5027,6,10),(5139,6,11),(5397,6,12),(3343,7,7),(6201,7,8),(5467,7,9),(5643,7,10),(5291,7,11),(4492,7,12),(2953,8,8),(5434,8,9),(5500,8,10),(5268,8,11),(4784,8,12),(2643,9,9),(5271,9,10),(5223,9,11),(5113,9,12),(2688,10,10),(5272,10,11),(5088,10,12),(0xc74d8,10,32),(0x6c264,10,47),(0x30a09,10,53),(2617,11,11),(5226,11,12),(2808,12,12),(0x249dd,12,32),(0x17d415,12,45),(98275,13,14),(0xb3305,13,46),(0x63de7,13,50),(91019,14,20),(0x1f5b2,14,24),(42807,14,25),(85052,14,26),(60217,14,27),(0x3a260,14,29),(64040,14,30),(10782,14,38),(6924,14,39),(18869,14,41),(0x3d3b7,14,54),(0x3dc2c,15,50),(0x24d5c,17,49),(0x1d99ce,18,36),(0x86698,19,35),(0x603df,20,35),(0x47ff3,20,49),(0xd3d64,22,36),(0x9ae98,24,49),(0x1db51,25,49),(0x2036ac,26,35),(0xc6495,27,35),(53909,27,43),(50522,27,48),(0x6e02d,28,36),(0x1016a1,29,49),(0x2156a,29,55),(0x1cc48,31,36),(19270,32,32),(0x400f5,32,43),(0xa8032,32,46),(0x7e50d,32,47),(0x47194,32,48),(0x36086,32,50),(0x53089,32,54),(0x5cd87,32,55),(0x1b53c2,33,35),(0x26cca,34,43),(67741,35,38),(29241,35,39),(0x2094f,35,40),(62029,35,41),(0x283b1,35,51),(0x317d28,36,44),(0x434fbf,36,50),(0x102a2e,36,57),(11456,38,49),(2513,39,43),(1703,42,43),(0x726bc,43,44),(0x332d0,43,50),(0x317dd,43,51),(0x4d192,43,53),(0x22fc1,43,57),(0xff406,44,47),(0x72381,44,54),(0x2ef25,44,55),(0xd8d6c,46,47),(0x29593f,46,54),(0xa3776,47,49),(0x10a51a,47,55),(0x106e04,48,49),(0x829d7,48,53),(0x1b7ce9,48,57),(0x2ea47,49,54),(0x5ce62,53,54),(12492,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(962,![14,22,11,21,40,-21,-11,-28,-21,-10,0,4,17]),(25424,![3,-2,1,2,-2,1,-2,2,1,-4,-2,2,3]),(693,![9,22,2,24,33,-24,22,-40,-24,-2,-16,-5,19])]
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
theorem conclusion : AffineWireTree.Solves t10574 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10574

namespace W113Vega13.C00.N10575
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10575
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10575.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xc07af5cec194782,0x2001010111000,[.raw 2 0x3f7757f 12 0x12f02013901380132022408]⟩,⟨2,0xadf610209b87005c,0x1001010112000,[.raw 2 0x1f775ff 8 0x12f020132020004]⟩,⟨2,0x60faa85094dd776,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013202]⟩,⟨2,0x95b92b8afe24812c,0x1001020111000,[.raw 2 0x1f7f57f 8 0x12f020130020004]⟩,⟨2,0x676f97ca5cf8abbc,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e020130020004]⟩,⟨2,0x1c5c17e515246520,0x110211000111,[.raw 2 0x35f5fd5 8 0x130020004012e02]⟩,⟨2,0x311034df08203d4c,0x2110101011000,[.raw 2 0x35ddd7f 12 0x1390132012f022408013802]⟩,⟨2,0x82931534dc0e768,0x1201010110001,[.raw 2 0x1f775fd 6 0x13402013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10575.length) := [(0x617e118f584f51e0,2,26),(0x1bda6b7bec2c79edc,2,54),(0x24fb0d10eaf78b964,12,33),(0xbfe0db9e7c8b111c,13,46),(0x5afab2aadced8f16,13,50),(0x712a749eee25d9fe,13,57),(0xa166e8eebd380084,14,35),(0x1faf4708ac30afb4,15,35),(0x74b5cfffbc1f5afc,15,44),(0x1be267aed79ff727a,15,50),(0xa090fca456f72a8,16,32),(0x3b0fa50a802be13c,17,34),(0xe35f17931cef2234,17,47),(0x9188e57a5a1917dc,17,51),(0x17093ffbbbad3132,17,54),(0xed46bbb11620826e,17,57),(0x547154202964b157c,18,36),(0x9b24974de417017c,19,35),(0xd76cd8527dfb616,21,57),(0x3e6f51b61e9c866bc,22,36),(0x9d1ec7378e7cf832,22,47),(0x7c54745b75e67b78,24,49),(0x3befe17d62580ca4,25,46),(0x19f3f7c126af3dfd0,25,50),(0x3f5cf7cb28100ea,25,57),(0x21186654a094e154,26,34),(0x3f8918dc028fcb300,26,35),(0x5314b436b13c8e5e,26,55),(0x177ff556f7ae1c32,26,56),(0xb518497a4f91e7dc,26,57),(0x17fcf6da958b35e74,27,35),(0x50700e7d6d88fe2,27,42),(0x15736dce2daf66048,27,48),(0x57195a2ec8cf69a,28,48),(0x952cd0274ba934b8,28,57),(0x1602026a0ac82aec0,29,49),(0x1ae343290a9822a8,29,57),(0x7aa8a3dd499a29bc,31,35),(0x3e005b32c1fc9b700,31,36),(0x61b439805d7644d6,31,51),(0x12df2d7ad51557178,32,36),(0x5b1033d5456d6c9e,32,46),(0x209ff399200ee3e06,32,50),(0x2df6d67e4bb280990,33,35),(0x9be61d0b44039334,33,36),(0x2782984231fa1382,33,44),(0x34487d405cd3270a,33,46),(0x1f406f58cb9f78ea,33,47),(0x86d990176e02dc28,33,55),(0x3cc6e83a16f16e40,35,38),(0x2e1fba8d92a9045c,35,40),(0x346a66bd1c2c0112,35,41),(0x19a287d0c0b0260e,35,42),(0x128c3509302a9edf4,36,44),(0x190d58048d61517a4,36,50),(0x119185d6f1c8fafe,38,47),(0x3d4ef3bed054ff0b,38,49),(0x57154b20c11720c,38,57),(0x1be0fb362a34580,39,43),(0x4968d852806133d,39,47),(0xe5c0d84bac4f250,39,48),(0x124a20978e3f22e0,39,57),(0x14c468a4310d7a3c,40,47),(0x1f15f1933d5fae,41,50),(0x22319c15c8b7879,41,57),(0x399326fbea4c0e,42,42),(0x68809e1c581f2d5,42,43),(0x263ead9b0dacd2f6,42,47),(0x91e343ffab2731bb,43,53),(0x91e343ffab2731bb,44,44),(0x4d417d23a59ceea9,45,51),(0x5acf75a2d3a1f7aa,45,54),(0x587f6a9feb021961b,46,54),(0x13bcbc4902f492b86,46,55),(0x9cfe2f9c99657eac,48,53),(0x113f6f2ed94bf1a5,49,54),(0x7badde417273db2c,52,56),(0x18abceaea5be930d,54,55),(0xde0340c7291cc8d,54,56),(0x105ecdaeac14c132b,56,56)]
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
theorem conclusion : AffineWireTree.Solves t10575 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10575

namespace W113Vega13.C00.N10576
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10576.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x339e241cce678,0x1001020111000,[.raw 2 0x1f7f57f 8 0x12f020130020004]⟩,⟨2,0xacb1931547e8,0x1001010112000,[.raw 2 0x1f775ff 8 0x12f020132020004]⟩,⟨2,0x11fa6c0a8148e,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013202]⟩,⟨2,0x2ff14d8926,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e020130020004]⟩,⟨2,0xa8c31e72784e,0x110211000111,[.raw 2 0x35f5fd5 8 0x130020004012e02]⟩,⟨2,0xf101d5b7a44e,0x10120111100,[.raw 2 0x3ddf55f 8 0x137020404013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10576.length) := [(0x124eee10f2404,2,13),(0x4a632d40f06c,2,15),(0x64d3c0337c2a0,2,16),(0x41ffe3576904c,9,54),(0x129fa34c487b4,12,17),(0x568e8b49a8ac,12,18),(0x4a5e9e04170ac,12,33),(0xb2b4912587d02,12,45),(0x4d872642fd498,13,35),(0x6b88d4a325dfc,13,46),(0x118b16c582f96,13,49),(0x48f1c84392040,13,50),(0xf55002b52690,14,14),(0x6c922a674c78,14,17),(0x10ea187a928b4,14,22),(0x478bd4f805dc,14,26),(0xbde25d10e304,14,27),(0x126925063114,14,28),(0x1ea839de0ab0c,14,29),(0xaa0acacbf2a,14,38),(0x338e6090780,14,39),(0xc748b85f6a4,14,42),(0x247ac3a73edf0,14,47),(0x714bad41ad42,14,54),(0x5ae0ca1a3d16,15,44),(0x913aeba6e566,15,53),(0x1346760c2b44,17,32),(0x2faa05568284,18,32),(0xc65f6d5644b1c,18,36),(0x6448fc8bc07d0,19,35),(0xcaae656e50cec,22,36),(0x108196c781bb0,22,47),(0x5ae0ca1a3d16,23,44),(0x4bb4fc213c8c,24,47),(0x6eea3629a2b6c,24,49),(0xc62347a9ccf8,24,55),(0xa7c0f64ad62a,25,53),(0x7e457b7d33b0,25,55),(0x988183fb120b8,26,35),(0x14ecf1efa3ba,26,47),(0x5e4723a9980f4,27,35),(0x2039facddfe4,27,48),(0x299eb4e796a0a,27,49),(0x633f53e500ce,27,54),(0x110451e050da6,27,55),(0x589d39512c13e,29,49),(0x6b0dde48d562,29,54),(0xac5b947ab240,31,53),(0x1e326dcf6224,32,32),(0x1e351bfe90c,32,33),(0x9796e1e134b1a,32,46),(0x30f2af87975ea,32,50),(0x43a812d155dc8,33,35),(0x73b4a903ccc2,33,44),(0x11866bff7884,33,46),(0x111d843cb0984,33,47),(0xe1a7e014fb4e,35,38),(0x34587a871a70,35,41),(0x9761b5a3a2236,36,44),(0x272fc6f919a69c,36,50),(0x2efd1c121bd0,38,49),(0x14463095c41b,40,44),(0x75dc9e62cf,41,53),(0x8e99a2eb8154,42,53),(0x7425c74375b8,42,55),(0x2f5a5b1fd3352,44,45),(0x103ac0936d1eb7,46,54),(0x6d19776b0aa5a,48,50),(0x44b5e8ba97430,48,53),(0x8ab1426358bba,48,55),(0x14752760a1291,49,54),(0x8026ce1258d4f,50,54),(0x13badb4b90138,51,55),(0x384f1a99d9ea,52,53),(0x384f1a99d9ea,53,55),(0x7ef28668dbd7,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t10576 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10576

namespace W113Vega13.C00.N10578
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10578
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10578.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x208928898ea,0x1001020111000,[.raw 2 0x1f7f57f 8 0x12f020130020004]⟩,⟨2,0x3c35b4be5aa2,0x1001010112000,[.raw 2 0x1f775ff 8 0x12f020132020004]⟩,⟨2,0x18319ac8e38,0x1102100111100,[.raw 2 0x17df55f 10 0x12e020b020206013402]⟩,⟨2,0x1612c0e53e1c,0x11021000011,[.raw 2 0x3d7dff5 12 0x13402012f0224020b020208]⟩,⟨2,0x1b4da5fcbf0,0x111021000011,[.raw 2 0x357dff5 12 0x134020b04012f0224020206]⟩,⟨2,0x214c16892780,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f02240202060134020b04]⟩,⟨2,0x108f0911aa4,0x1100120111100,[.raw 2 0x17df55f 12 0x12f0224020b020208013402]⟩,⟨2,0x3fc674474b4,0x12011000011,[.raw 2 0x3df5ff5 10 0x13402012e020b020206]⟩,⟨2,0xdb6d868f20,0x1100102111100,[.raw 2 0x17df55f 16 0x1330132012f0224020b02020c013402]⟩,⟨2,0x123252c49b0c,0x1001012110001,[.raw 2 0x1f775fd 8 0x133020704013202]⟩,⟨2,0x868872503c,0x112011000011,[.raw 2 0x35f5ff5 10 0x134020b04012e020204]⟩,⟨2,0x22eb1dd34758,0x1002100111000,[.raw 2 0x1fdf57f 10 0x12e020134020b020206]⟩,⟨2,0xcdc84d841a0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x12e0202040134020b04]⟩,⟨2,0x5b3425192f4,0x112011000111,[.raw 2 0x35f5fd5 10 0x134020b020206012e02]⟩,⟨2,0x6e9ad63eb98,0x110101002111,[.raw 2 0x35ddfd5 8 0x132020004012f02]⟩,⟨2,0x3d942e37388,0x110101002110,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0xd04aafdaaec,0x112101000111,[.raw 2 0x35ddfd5 14 0x13401320131020b02020a012f02]⟩,⟨2,0xa9acd35168,0x110211000011,[.raw 2 0x35f5ff5 12 0x1340224020b06012e020204]⟩,⟨2,0x311a182a290,0x1001002110001,[.raw 2 0x1f7f5fd 17 0x1330205321e301e2f01270a210c1f3c0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10578.length) := [(0x205fd1bca830,2,16),(0x298a563625e14,4,46),(0xa455ee5d348,11,18),(0x15f6bca0bb8,11,19),(0x267c9ce28350,12,26),(0x245e771dfe8f0,12,33),(0x29fe2371be0,13,13),(0xe21f5438038,13,33),(0x9fa862da4f8,13,34),(0x11519e5050b08,13,35),(0x238f79c29bc,13,44),(0x467f8443ea64,13,51),(0x3f06b04dfa48,14,14),(0x708068e9728,14,16),(0x51702cb2b540,14,34),(0x97daa46458,14,42),(0x11e8e609d180,14,44),(0x58d3b3e035aa,14,47),(0xa7d276abf158,15,34),(0x133e4e7141a8,15,44),(0x1f4580f06fb0,15,46),(0x1399609e2606,16,47),(0x95bdb6773c38,17,34),(0x237ee93e9870,17,49),(0x1489c887c808,18,36),(0x509883de5c9e,18,47),(0x93ef2f5b8328,21,35),(0x2a124267af88,22,35),(0x1473885223a70,22,36),(0x406daa66e894,22,47),(0x13458ac5ca70,24,24),(0x12c81928f070,24,48),(0x5e309bfc26f8,24,49),(0x36af9f270594,24,50),(0x2ffe26d9933e,25,46),(0x5f960207515a,25,49),(0x7e62ade7066a,25,50),(0xc58ea25e5dc,25,51),(0x33d9c0464bc8,26,34),(0xdcd9f00e2520,26,35),(0x2a4e99af77da,26,46),(0x21620893d56a,26,49),(0x305b5f8089ba,26,50),(0x79909a1865d8,27,34),(0x2f899d131130,27,35),(0x4aec7e2afcc8,28,36),(0x268b0857bae8,28,51),(0x5f639ce4248,29,29),(0x38a6d5268f4,29,51),(0x3a744a4168d0,31,36),(0x524454f7cef8,32,49),(0xba06b2f70b20,32,50),(0x1b440c788208,33,33),(0x7d68a52a8b78,33,34),(0x853dfee1ec38,33,35),(0x8a67949660c8,33,36),(0x443a63c38390,33,50),(0xa7cec2a7328,35,40),(0x64b90928918,35,41),(0xa9480dee84c,35,42),(0x1422d18a9780,36,40),(0x51a7458398a,38,51),(0xc39f43177e0,39,47),(0x36b7d5c6d2c,39,51),(0x815320fc52c,42,48),(0x6208156275f3,44,47),(0x6593fdbbc532,44,51),(0x4b99a56189d,46,47),(0x627ca856b134,48,49),(0x87bc159d2b60,48,50),(0x431b8d7e9ac8,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10578 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10578

namespace W113Vega13.C00.N10579
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10579
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10579.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x33bc3547cc050da,0x1001020111000,[.raw 2 0x1f7f57f 8 0x12f020130020004]⟩,⟨2,0x8f5bfca07e7948,0x1001010211000,[.raw 2 0x1f77d7f 21 0x12f0219330f3205310f3032220221061f020e1411]⟩,⟨2,0x1d26fbc9694968a,0x1001010112000,[.raw 2 0x1f775ff 8 0x12f020132020004]⟩,⟨2,0x17880f3ca13a746,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x4fb63f2437f57a,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e020130020004]⟩,⟨2,0x86a80f701d639c,0x110211000111,[.raw 2 0x35f5fd5 8 0x130020004012e02]⟩,⟨2,0x8e75cf02170b4e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x254976bec9e4f8,0x110101002111,[.raw 2 0x35ddfd5 8 0x132020004012f02]⟩,⟨2,0x3cab3ee030d542,0x110121000111,[.raw 2 0x35ddfd5 8 0x130020004012f02]⟩,⟨2,0xcad52db3fdfca,0x110110201110,[.raw 2 0x35d7f57 23 0x53205300a2f1e220221021f021e021b02101413013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10579.length) := [(0xbf8084be1daf00,2,19),(0xec2cf083707570,2,39),(0x556ad6a685cf8e,2,41),(0x2398dc0e93f4698,4,29),(0x2a5f7e2ba1fe34b6,4,46),(0x53f0a6d24f0e468,11,27),(0x99cb0ccb2a4b9da,11,52),(0x264ce759392300,13,26),(0xb85e0445db2840,13,29),(0x86771a1a80eb3c,13,33),(0x1b34cad056af74e,13,46),(0x1304968dc2dd8d0,13,47),(0x20abd8e1c4f655e,13,51),(0x11bc1858b13588c,13,52),(0x760ef17608c91c,14,26),(0x17ab3b13e89be54,14,27),(0xf5ed9799da9f8,14,31),(0x3e6ce4ca6540e42,14,45),(0x3f378e3ea4b0f94,15,44),(0xfd2ad55e7d6408,15,47),(0x7253fa70f3ceab6,15,50),(0x2324abeedbc2e4,16,26),(0x9e5891e04e4b3e0,18,36),(0x31442bd3cac873c,20,35),(0x133a9e42a40c346,20,47),(0x3da27ae131def86,20,51),(0x2aecddc3b53606,21,44),(0xc8ce223ac0c9b8,21,51),(0x36b30567a66690c,22,35),(0xa55326e5e5bdbec,22,36),(0x2912f840fdcc41c,22,43),(0x348e8dc5ae5e820,22,48),(0xcf0e8e0aa19c,23,34),(0x85a97a276ce258,23,35),(0x8fe1cf46bee05c4,24,34),(0x13f6ca59ae8750,24,47),(0x38042c8b777ac18,24,49),(0x3abfe2303092706,25,44),(0x2a5e5b3355b588,25,49),(0x5ab1cb585bfef70,25,50),(0x3d27712bb20b6b8,25,51),(0x2eaa15696102068,26,34),(0x8372ab399899728,26,35),(0x67d864fe11611c,26,44),(0x1494c018e37da86,26,52),(0x423331771f63424,27,34),(0x61c87ac9c4572,27,42),(0x15dc97de1771992,27,48),(0x3424f5ec6ba8380,28,36),(0x3f1177b9a2bcdc,29,29),(0x1fe3aecccaea01c,29,48),(0x37624eb4b498cc8,29,49),(0xae990aac67aefe,29,51),(0x2d7b75e5f37b708,29,52),(0x1203da36566f172,30,49),(0xac46d75c0ef8c4,31,31),(0x578f9d28181530,31,34),(0x121174d47d56c428,31,36),(0x19f5ead930ad68e,32,43),(0x8f31e112f39850,32,51),(0x11a8be9e75efc004,33,35),(0x1a003d105a3f89c,33,36),(0x4768eed98487594,33,44),(0x4f97a3fdbfa8ffa,33,50),(0x3080ab00434d478,33,51),(0x1e1c4e0f1443818,33,52),(0xeca46a34bdfc4,34,41),(0x25d2e2bb9058be,34,42),(0x11b66b01c60af1a,35,40),(0xec8ec5d9f54184,35,41),(0x1f23f163b1b4cf,38,47),(0x529e5c69776c28,38,49),(0x222c520b519e3e,38,51),(0x8e25564e2d5449,39,48),(0xd3f6fb3c18d01,39,49),(0xe0a1c621c2364,39,51),(0x40e6cb1ef9b1863,43,44),(0x3612061df6e0acb,45,52),(0x3fafe0415966f1b,46,48),(0x1d8fd17e2239e85,48,50),(0x9a400761e3b5195,52,52)]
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
theorem conclusion : AffineWireTree.Solves t10579 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10579

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve10579 : AffineWireTree.Solves t10579 goal := N10579.conclusion
theorem solve10578 : AffineWireTree.Solves t10578 goal := N10578.conclusion
theorem solve10577 : AffineWireTree.Solves t10577 goal := AffineWireTree.combine t10577 l10577 goal solve10578 solve10579
theorem solve10576 : AffineWireTree.Solves t10576 goal := N10576.conclusion
theorem solve10575 : AffineWireTree.Solves t10575 goal := N10575.conclusion
theorem solve10574 : AffineWireTree.Solves t10574 goal := N10574.conclusion
theorem solve10573 : AffineWireTree.Solves t10573 goal := AffineWireTree.combine t10573 l10573 goal solve10574 solve10575
theorem solve10572 : AffineWireTree.Solves t10572 goal := N10572.conclusion
theorem solve10571 : AffineWireTree.Solves t10571 goal := AffineWireTree.combine t10571 l10571 goal solve10572 solve10573
theorem solve10570 : AffineWireTree.Solves t10570 goal := AffineWireTree.combine t10570 l10570 goal solve10571 solve10576
theorem solve10569 : AffineWireTree.Solves t10569 goal := N10569.conclusion
theorem solve10568 : AffineWireTree.Solves t10568 goal := AffineWireTree.combine t10568 l10568 goal solve10569 solve10570
theorem solve10567 : AffineWireTree.Solves t10567 goal := N10567.conclusion
theorem solve10566 : AffineWireTree.Solves t10566 goal := AffineWireTree.combine t10566 l10566 goal solve10567 solve10568
theorem solve10565 : AffineWireTree.Solves t10565 goal := N10565.conclusion
theorem solve10564 : AffineWireTree.Solves t10564 goal := N10564.conclusion
theorem solve10563 : AffineWireTree.Solves t10563 goal := AffineWireTree.combine t10563 l10563 goal solve10564 solve10565
theorem solve10562 : AffineWireTree.Solves t10562 goal := AffineWireTree.combine t10562 l10562 goal solve10563 solve10566
theorem solve10561 : AffineWireTree.Solves t10561 goal := AffineWireTree.combine t10561 l10561 goal solve10562 solve10577
theorem solve10560 : AffineWireTree.Solves t10560 goal := N10560.conclusion
theorem solve10559 : AffineWireTree.Solves t10559 goal := N10559.conclusion
theorem solve10558 : AffineWireTree.Solves t10558 goal := AffineWireTree.combine t10558 l10558 goal solve10559 solve10560
theorem solve10557 : AffineWireTree.Solves t10557 goal := N10557.conclusion
theorem solve10556 : AffineWireTree.Solves t10556 goal := N10556.conclusion
theorem solve10555 : AffineWireTree.Solves t10555 goal := AffineWireTree.combine t10555 l10555 goal solve10556 solve10557
theorem solve10554 : AffineWireTree.Solves t10554 goal := AffineWireTree.combine t10554 l10554 goal solve10555 solve10558
theorem solve10553 : AffineWireTree.Solves t10553 goal := AffineWireTree.combine t10553 l10553 goal solve10554 solve10561
theorem solve10552 : AffineWireTree.Solves t10552 goal := N10552.conclusion
theorem solve10551 : AffineWireTree.Solves t10551 goal := N10551.conclusion
theorem solve10550 : AffineWireTree.Solves t10550 goal := N10550.conclusion
theorem solve10549 : AffineWireTree.Solves t10549 goal := AffineWireTree.combine t10549 l10549 goal solve10550 solve10551
theorem solve10548 : AffineWireTree.Solves t10548 goal := N10548.conclusion
theorem solve10547 : AffineWireTree.Solves t10547 goal := AffineWireTree.combine t10547 l10547 goal solve10548 solve10549
theorem solve10546 : AffineWireTree.Solves t10546 goal := AffineWireTree.combine t10546 l10546 goal solve10547 solve10552
theorem solve10545 : AffineWireTree.Solves t10545 goal := N10545.conclusion
theorem solve10544 : AffineWireTree.Solves t10544 goal := N10544.conclusion
theorem solve10543 : AffineWireTree.Solves t10543 goal := AffineWireTree.combine t10543 l10543 goal solve10544 solve10545
theorem solve10542 : AffineWireTree.Solves t10542 goal := N10542.conclusion
theorem solve10541 : AffineWireTree.Solves t10541 goal := N10541.conclusion
theorem solve10540 : AffineWireTree.Solves t10540 goal := AffineWireTree.combine t10540 l10540 goal solve10541 solve10542
theorem solve10539 : AffineWireTree.Solves t10539 goal := AffineWireTree.combine t10539 l10539 goal solve10540 solve10543
theorem solve10538 : AffineWireTree.Solves t10538 goal := AffineWireTree.combine t10538 l10538 goal solve10539 solve10546
theorem solve10537 : AffineWireTree.Solves t10537 goal := N10537.conclusion
theorem solve10536 : AffineWireTree.Solves t10536 goal := AffineWireTree.combine t10536 l10536 goal solve10537 solve10538
theorem solve10535 : AffineWireTree.Solves t10535 goal := N10535.conclusion
theorem solve10534 : AffineWireTree.Solves t10534 goal := N10534.conclusion
theorem solve10533 : AffineWireTree.Solves t10533 goal := N10533.conclusion
theorem solve10532 : AffineWireTree.Solves t10532 goal := AffineWireTree.combine t10532 l10532 goal solve10533 solve10534
theorem solve10531 : AffineWireTree.Solves t10531 goal := AffineWireTree.combine t10531 l10531 goal solve10532 solve10535
theorem solve10530 : AffineWireTree.Solves t10530 goal := AffineWireTree.combine t10530 l10530 goal solve10531 solve10536
theorem solve10529 : AffineWireTree.Solves t10529 goal := N10529.conclusion
theorem solve10528 : AffineWireTree.Solves t10528 goal := N10528.conclusion
theorem solve10527 : AffineWireTree.Solves t10527 goal := AffineWireTree.combine t10527 l10527 goal solve10528 solve10529
theorem solve10526 : AffineWireTree.Solves t10526 goal := N10526.conclusion
theorem solve10525 : AffineWireTree.Solves t10525 goal := N10525.conclusion
theorem solve10524 : AffineWireTree.Solves t10524 goal := N10524.conclusion
theorem solve10523 : AffineWireTree.Solves t10523 goal := AffineWireTree.combine t10523 l10523 goal solve10524 solve10525
theorem solve10522 : AffineWireTree.Solves t10522 goal := AffineWireTree.combine t10522 l10522 goal solve10523 solve10526
theorem solve10521 : AffineWireTree.Solves t10521 goal := AffineWireTree.combine t10521 l10521 goal solve10522 solve10527
theorem solve10520 : AffineWireTree.Solves t10520 goal := AffineWireTree.combine t10520 l10520 goal solve10521 solve10530
theorem solve10519 : AffineWireTree.Solves t10519 goal := AffineWireTree.combine t10519 l10519 goal solve10520 solve10553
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
    have v10519 : Valid t10519 x := by
      refine push_valid 38 t10431 ⟨negLinear l10431, true⟩ x v10431 ?_
      change 0 < evalLinear (negLinear l10431) x
      rw [evalLinear_neg, e10431]
      exact neg_pos.mpr (hneg 4665 (by decide))
    exact solve10519 x (fun j => hw.nonneg _) (weights_mass w hw) v10519
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
