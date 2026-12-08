import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
def t1794 := AffineClosure.positive t1793 l1793
def l1794 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1795 := AffineClosure.positive t1794 l1794
def l1795 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1796 := AffineClosure.positive t1795 l1795
def l1796 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1797 := AffineClosure.positive t1796 l1796
def l1797 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1798 := AffineClosure.positive t1797 l1797
def l1798 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1799 := AffineClosure.positive t1798 l1798
def t1800 := AffineClosure.negative t1798 l1798
def l1800 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t1801 := AffineClosure.positive t1800 l1800
def t1802 := AffineClosure.negative t1800 l1800
def t1803 := AffineClosure.negative t1797 l1797
def l1803 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1804 := AffineClosure.positive t1803 l1803
def l1804 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t1805 := AffineClosure.positive t1804 l1804
def t1806 := AffineClosure.negative t1804 l1804
def t1807 := AffineClosure.negative t1803 l1803
def l1807 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1808 := AffineClosure.positive t1807 l1807
def l1808 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t1809 := AffineClosure.positive t1808 l1808
def t1810 := AffineClosure.negative t1808 l1808
def t1811 := AffineClosure.negative t1807 l1807
def l1811 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1812 := AffineClosure.positive t1811 l1811
def l1812 : Linear 13 := ![1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,1]
def t1813 := AffineClosure.positive t1812 l1812
def l1813 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t1814 := AffineClosure.positive t1813 l1813
def l1814 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1815 := AffineClosure.positive t1814 l1814
def l1815 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,-1,-1,1]
def t1816 := AffineClosure.positive t1815 l1815
def t1817 := AffineClosure.negative t1815 l1815
def l1817 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t1818 := AffineClosure.positive t1817 l1817
def l1818 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t1819 := AffineClosure.positive t1818 l1818
def t1820 := AffineClosure.negative t1818 l1818
def l1820 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t1821 := AffineClosure.positive t1820 l1820
def t1822 := AffineClosure.negative t1820 l1820
def l1822 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t1823 := AffineClosure.positive t1822 l1822
def t1824 := AffineClosure.negative t1822 l1822
def l1824 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t1825 := AffineClosure.positive t1824 l1824
def l1825 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t1826 := AffineClosure.positive t1825 l1825
def t1827 := AffineClosure.negative t1825 l1825
def l1827 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t1828 := AffineClosure.positive t1827 l1827
def l1828 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,-1,-1,1]
def t1829 := AffineClosure.positive t1828 l1828
def t1830 := AffineClosure.negative t1828 l1828
def t1831 := AffineClosure.negative t1827 l1827
def t1832 := AffineClosure.negative t1824 l1824
def t1833 := AffineClosure.negative t1817 l1817
def l1833 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t1834 := AffineClosure.positive t1833 l1833
def t1835 := AffineClosure.negative t1833 l1833
def t1836 := AffineClosure.negative t1814 l1814
def t1837 := AffineClosure.negative t1813 l1813
def t1838 := AffineClosure.negative t1812 l1812
def l1838 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1839 := AffineClosure.positive t1838 l1838
def t1840 := AffineClosure.negative t1838 l1838
def l1840 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t1841 := AffineClosure.positive t1840 l1840
def t1842 := AffineClosure.negative t1840 l1840
def l1842 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1843 := AffineClosure.positive t1842 l1842
def t1844 := AffineClosure.negative t1842 l1842
def t1845 := AffineClosure.negative t1811 l1811
def l1845 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t1846 := AffineClosure.positive t1845 l1845
def t1847 := AffineClosure.negative t1845 l1845
def l1847 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1848 := AffineClosure.positive t1847 l1847
def t1849 := AffineClosure.negative t1847 l1847
def l1849 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t1850 := AffineClosure.positive t1849 l1849
def t1851 := AffineClosure.negative t1849 l1849
def t1852 := AffineClosure.negative t1796 l1796
def l1852 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t1853 := AffineClosure.positive t1852 l1852
def l1853 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t1854 := AffineClosure.positive t1853 l1853
def l1854 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1855 := AffineClosure.positive t1854 l1854
def t1856 := AffineClosure.negative t1854 l1854
def t1857 := AffineClosure.negative t1853 l1853
def l1857 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1858 := AffineClosure.positive t1857 l1857
def t1859 := AffineClosure.negative t1857 l1857
def l1859 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1860 := AffineClosure.positive t1859 l1859
def l1860 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t1861 := AffineClosure.positive t1860 l1860
def t1862 := AffineClosure.negative t1860 l1860
def t1863 := AffineClosure.negative t1859 l1859
def t1864 := AffineClosure.negative t1852 l1852
def l1864 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t1865 := AffineClosure.positive t1864 l1864
def l1865 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1866 := AffineClosure.positive t1865 l1865
def t1867 := AffineClosure.negative t1865 l1865
def t1868 := AffineClosure.negative t1864 l1864
def l1868 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1869 := AffineClosure.positive t1868 l1868
def t1870 := AffineClosure.negative t1868 l1868
end W113Vega13.C04

namespace W113Vega13.C04.N1799
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1799
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1799.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x90a21d065762e,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1300224020b06012802]⟩,⟨2,0x138bbeb215454,0x1001010121001,[.raw 2 0x1f7777d 23 0x133020d2b0129072602ac240a213c203c1d3c0d02c511]⟩,⟨2,0xbecdf997fef56,0x1110010000112,[.raw 2 0x15f7fd7 8 0x132020c04012802]⟩,⟨2,0x6dc1a24079fa6,0x1000120111100,[.raw 2 0x1fdf55f 13 0x1933012b012632241909012c02]⟩,⟨2,0x5abd8564e9b18,0x110101020110,[.raw 2 0x35ddfd7 23 0xd2b0129072602ac240a213c203c1d3c0d02c511013302]⟩,⟨2,0x921c24db60f28,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13002240223060128020b04]⟩,⟨2,0x5bc7a550df2be,0x111021000011,[.raw 2 0x357dff5 13 0x12c021933012b012632241909]⟩,⟨2,0x23fabc39c9e0,0x110010000112,[.raw 2 0x35f7fd7 8 0x132020128020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1799.length) := [(0xe80b097f616e18,3,3),(0x8695d848b6bb3c,3,7),(0x24f89d4b6f10ac,3,13),(0x2cc57001a7b148,3,25),(0x285b5a0be5cca0,3,32),(0x20352117f8628,3,38),(0x193c0f08b015a,3,48),(0x4497e40a6c0e6,6,39),(0x7f13a3f4014818,7,10),(0x51ee9c8b01422c,7,35),(0xe4dd221a49518e,7,48),(0x1a65e63088bc6,10,38),(0x2bfc3f06da2d8,10,43),(0x40f1b1394d83ee,10,44),(0x1188d71e5e55f8,12,43),(0x36e2d532d4db9c,13,35),(0x4418d3b757cbb8,13,36),(0x362332d5214fc4,13,48),(0x9a34c511d64de,14,44),(0x3e33ca50f37ac8,15,36),(0xa390d97be0770,16,32),(0x22c10a479bc46,16,43),(0x174fc87a936a8,18,39),(0x17ba6e1150e26c,18,50),(0xc75085808124,21,44),(0x1ec5f11a7bf080,22,36),(0x5ac9d3454eec,22,43),(0x581db2bd259a0,22,44),(0x1352934b654782,22,50),(0x1b4aca771ff52,23,47),(0x2da0056ff688c,24,29),(0x120b594b0f62ea,24,45),(0x10470c692d3300,25,35),(0x5e0f1613e07b1c,25,36),(0x50c0301bcd12,25,48),(0x3ff7d25f2d00,28,38),(0x5c195e5aca98,28,43),(0x4fbdd2bd8e8e4,28,44),(0x1215d92b9bed7c,28,50),(0x114a3dc119eb78,29,32),(0x9c471d98d4b4,29,43),(0x138d63659e62e0,30,35),(0xe3f9f2f17b724,30,36),(0x373a6a47712d70,30,48),(0x8f1fb4508b3ae,30,50),(0x11ea37e765caf0,31,35),(0x39bb237699cbac,31,36),(0xc6d76dff85410,31,50),(0x97bca30c65370,32,32),(0xdac27a6cfcf9c,32,34),(0x1aaf326515fd04,32,35),(0x2f6615bcf9ba70,32,36),(0x279cbb4c207f8,32,43),(0x2f9e5bda261624,32,44),(0x16936a4af53116,32,48),(0x34dfece8b7590,32,50),(0xca203bd357d2e,32,51),(0x2efca8c192f870,33,36),(0x68bb5e3b6409c,33,50),(0x11c5dcdb0c140,35,38),(0xa28824cc6d9e,35,43),(0x618f96dc0cf83c,35,51),(0xc2d13c5624fd98,36,48),(0x88a640d987d608,36,51),(0x2f1a6de1d07f8,38,45),(0x28d81d08cf69,39,40),(0x687c85bcc75,39,43),(0x8f5030dc4c6c,39,45),(0xf4f869f1836a,39,49),(0x789d3c47585a9,40,47),(0x6b8143a94bf,42,43),(0x78ff7f24eef4,42,50),(0x2e04babb1f4f2,43,47),(0x7330985a086fb,43,48),(0x4f09e934dc4f3,43,50),(0x16c840da25a58b,44,44),(0x178620517eb1ed,44,48),(0x5b9827b5bf9d9,45,50),(0x2c2ace408416eb,47,47),(0x375616d0861fea,47,49),(0x2dfa1fca647401,47,51),(0x45fb2e8adfa689,48,48),(0x6e2c3aa775cc14,48,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t1799 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1799

namespace W113Vega13.C04.N1801
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1801
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1801.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4bfa05cd5dd4e49f2e0,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1300224020b06012802]⟩,⟨2,0x8f2bdda5b598d987762,0x111011000021,[.raw 2 0x3575ffd 38 0x12c02048d3401c8307d2f102b012708cc24322306d22201a0201e190182181e12461005d51b]⟩,⟨2,0x45daca72747a93ea646,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13002240223020b08012802]⟩,⟨2,0xac6d1fc7816af9adbf2,0x1110010000112,[.raw 2 0x15f7fd7 8 0x132020c04012802]⟩,⟨2,0x30d838cc79f53863c46,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13002240223060128020b04]⟩,⟨2,0x9abd3ed7ee04d0a44de,0x110101000210,[.raw 2 0x35ddff7 30 0x133025f3401cd32372e372d3728052601be230c1a36181617161201dc17]⟩,⟨2,0x1af960aa68a30132800,0x110101000120,[.raw 2 0x35ddfdf 10 0x1330201340222020706]⟩,⟨2,0x359c21ed00331fc77da,0x110100100120,[.raw 2 0x35df7df 10 0x1330222040134020704]⟩,⟨2,0x16e2e31f61be7d33524,0x1012010000110,[.raw 2 0x1df7fd7 8 0x130020128020b04]⟩,⟨2,0xefcd0f3429708f9168,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x2158a9fe12b86a19aa6,0x1001001011021,[.raw 2 0x1f7dd7d 23 0x134020f3305320a2c0a241e22021e02190418020f1413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1801.length) := [(0x16a1f2a3588c8b6dcd74,10,24),(0xf6ad5082abdae170fd2,11,45),(0xf24567c840df26e77ee,12,43),(0x4ef4dd574ab1efab3ec,13,32),(0x1ad89aa889ccdea4b21a,13,48),(0x145276e2739e0d4e6a4a,13,52),(0x18b596a3e2610b1070a,14,47),(0x2b85a736c5c18f762dc,15,15),(0x1646fc60ef60b2692b4,15,24),(0x1ffa5636c7e1ead5268,15,32),(0x59080815ee67dd1178,15,43),(0x108a3e8c203b47452b50,15,45),(0x171bfb6453d4d73f027c,15,50),(0x248331effd621b410fac,15,52),(0x1863e4504af7122a5864,16,35),(0x6a3b20b21820a2d90a,16,43),(0x3b9e7d35dd6f4fc0994,16,45),(0x11f7665ebd77ee4fc5d0,16,50),(0x328ae4379d1931da9b8,17,18),(0x9dd9345e2c15dadc0ca,17,51),(0x5ceb53a01a4e395391c,18,18),(0x41bd76e71ade6a5e48,18,43),(0x11fa10f8889c9532bb7e,18,51),(0x931a99a984f7a4e35a,20,50),(0x1ecd5d6461a22f708254,21,36),(0x29a2bf13f52283dd034,22,24),(0x205a82220e7793417b74,22,50),(0x129e87b72ab9e83a9f78,23,34),(0x1e8ac489ac1e938a6c04,23,36),(0x7bf97f535f3e457384,23,41),(0x2e33df6b8dabe47ad38,24,28),(0x1a8afc365ede4771dc78,24,45),(0x286876cd390fae889aa2,24,48),(0x53d25d551526837d140,25,28),(0x20ed9cbbb7fc8ae65ece,25,48),(0x7b5317b3130080b1a12,25,52),(0x9ed5a7b3584f5ad2eac,26,35),(0x6c520c7e81327adaee0,26,36),(0x8692ef0a8cbbeebd976,28,44),(0x85e5dee8c3c596c9a24,29,32),(0x202ca6a1e66777f1e50,29,35),(0x6df17b9578533512b8,29,38),(0x16a8f56b8d01cbc0e480,29,50),(0x1169eece32bb9d77d3b4,30,32),(0x2be7fb32d70c83e21dc,30,36),(0x1c14f9d682ead63f2d6c,30,48),(0x149ebe3aa4eb2a8572ba,30,52),(0x17274ebe2f309b9c090,31,34),(0x4eef6e0970f3bdd6c54,31,35),(0x2ec4f236029c1dc1e10c,31,36),(0x2d5e9247f289660e99ec,31,48),(0x394cddc1602585297f4,31,52),(0x43df7682283d35371c,32,38),(0x3ed9f2e3d420675ca44,32,44),(0x2c7b8983744084b825c,32,47),(0x14b7634f5889f220bbda,32,50),(0x923b285917676cbf538,33,35),(0x12fe4703c6f78b30b34e,33,50),(0x6cdd9348ba35b2ca5b8,34,38),(0xa6f4ea547217d6cfe6,34,42),(0x3b052e4ab564caeedfe,34,43),(0x1ea8041644e19043ad2,35,39),(0x4bf0ed9155e2cd89efc,35,41),(0x22beacee2de6a2dc760,35,43),(0x7a24cfadb0d80488696,36,38),(0x2311ea48fe5dbb6a718,36,39),(0x73251c585cf0817ee60,36,41),(0x399d554868fa676e044,38,48),(0x4838b2c7df90c9d2e7,39,48),(0x1a65ac566a3d9107ebf,41,48),(0x3728145f36cd271fc79,41,50),(0x67dbd0fa628ff2df3c,42,47),(0x249d174cf52a4936df7,43,47),(0x23ec7379e44413f3c0c,43,48),(0x39c3b785a575a3fbfb7,43,50),(0x1d563611551c3d5e71d0,44,45),(0x1b29d2f8ce481194c54f,44,48),(0x3a177409663d2ac55b1,45,47),(0x1ac713f481d0afff53de,51,51),(0x1e2b6f394e65cbf02d25,52,52)]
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
theorem conclusion : AffineWireTree.Solves t1801 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1801

namespace W113Vega13.C04.N1802
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1802
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1802.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x747a4572584b02cd90,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1300224020b06012802]⟩,⟨2,0x6450fad5bc6a350578,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13002240223020b08012802]⟩,⟨2,0x100cb9df2441b124e24,0x1110010000112,[.raw 2 0x15f7fd7 8 0x132020c04012802]⟩,⟨2,0x365a5ae8a2dcf1d558,0x210110101100,[.raw 2 0x3dd775f 8 0x134020304012f02]⟩,⟨2,0x9b78245544d10c7f8,0x210110100100,[.raw 2 0x3dd77df 8 0x13402012f020304]⟩,⟨2,0x78a6421bb8eabeaee0,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13002240223060128020b04]⟩,⟨2,0x66da079014e7d11788,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x12f020134020304]⟩,⟨2,0x101544e7bd24a2cec4,0x12110100100,[.raw 2 0x3dd77df 12 0x1340130012806012f020304]⟩,⟨2,0x5acd63e18cf27206f4,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x477ed7c924d5eab8fa,0x110010000112,[.raw 2 0x35f7fd7 8 0x132020128020c04]⟩,⟨2,0xceb8cc7fdb8a2579e,0x110010000211,[.raw 2 0x35f7ff5 31 0x1320201a530052d062b05280621402004194217021504143c120c1101b919]⟩,⟨2,0xecc62a28c20d5f23c,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x130012f0128022402230a0134020304]⟩,⟨2,0x1fc5a3cbc7683dfd90,0x1102001011011,[.raw 2 0x17fdd75 12 0x12f02030401340130012806]⟩,⟨2,0x23651f2a93fc068b5c,0x1201001011011,[.raw 2 0x1f7dd75 8 0x12f020304013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1802.length) := [(0x94154dde71e7bbd238,3,21),(0xf0730b2b1ac4ba41a8,3,23),(0x3ed7b9a8ffb2097de18,3,26),(0x718545169cf0518490,3,31),(0x6bd7506e9be8371b90,3,38),(0x8480ad5d0e06764b88,10,24),(0x1778e90686b4ab4f540,10,25),(0x1b278e953d7008a2ed8,12,43),(0x8b3ac1ba916b940450,13,32),(0x5bcfc538d2394a54a4,13,45),(0x545ef1e87a0a21e7f80,13,48),(0x7d06348ebdb78b3c2c,13,49),(0x18c3d37822952df5e76,13,50),(0x64d4927fe90e78d500,15,35),(0x2605799f0ac03fe3be0,15,36),(0x62ec5e7ab6866de45c,15,45),(0xb066a1cbc50b571ce,16,43),(0xeb179ad71e148b39e,18,43),(0x34a85d60c33561d6804,18,47),(0x1f9181529d00ed00e00,21,36),(0x14ce0ce5024c517b4c0,21,50),(0x2c61b2d933bb012850,22,36),(0x11abd208df76f0bd090,22,50),(0x1dfbb74d432143b70,23,23),(0x1cd5baba9abf730ef30,23,25),(0x15a701e34704f3eb3e4,23,36),(0x10ecd285e9c5950c6d0,24,32),(0x23bf9255ddf9ff9ae00,24,35),(0x36abcec6fc73cb59610,24,45),(0x5ff53f7ae2ffdb17250,24,48),(0x24dd9a19d8ab41253c,24,49),(0x2f49828f0450f72d1b4,24,51),(0x16b4410485c9a9e750,25,31),(0x512d7530a22290c250,25,32),(0x4ccfcd7feb21eb2a64,25,45),(0x24ab2d9a4cb97fefe80,25,48),(0x223bd8caa15100d9c08,26,36),(0xe9beb9bf1f5d4d49e8,26,50),(0xf6141785db807cf2a,27,50),(0x21ab63b58c353109f0,29,32),(0x283a44414e5ce77ba0,29,40),(0x12a895f5521548b43fc,29,51),(0xaab0e35d2a47c5a630,30,32),(0x2dcfbed763c8961bcf0,30,36),(0x32726630cf5d3df668,30,45),(0x22e10d513a36d149d78,30,48),(0x1d6edbd758aa650cf6,30,50),(0x209812a2278062b6e3c,31,36),(0x29491eee4e2c6ccf1a0,31,48),(0x8be99620bf1203cd68,32,32),(0x2a141787301be3a7dd0,32,44),(0x32a78c9836211385fc,32,47),(0x421c0c080155dce612c,32,50),(0x5c28b0f6fb1aee60b4,33,36),(0x4a500436bf78f952d8,35,38),(0x4011dd2df72a029d50,35,39),(0x384c1440f3e614c0f4,35,41),(0xb615169ec8955f3b22,35,43),(0x17bc816fc9bfb855bc,36,38),(0x14d481801a738737d2,36,39),(0x31be0c893264bfd1c,36,41),(0x9f4bb96df09a6e9c7,37,43),(0x275fb48e339aed1f38,38,40),(0xd91de07368ab280b4,38,45),(0x11a7b806c18723858,39,43),(0xcf9b6918e7784f482,39,45),(0xad210a377e4037162,39,48),(0x15baa4cd26c6c4fceba,40,44),(0x424ce0046c914154e72,40,52),(0x1bc915cb4a0e5fba86,41,48),(0x2cdec45334108de944,41,50),(0x104f741f98b0581583,43,44),(0x228e69346d9df7edf7,43,47),(0x290f39c182aaca525a,43,48),(0x6ca0375f5656ae4a39,43,50),(0x3c2bcac9ce6413c2e6,43,51),(0x2aed83a03c4bc4583e4,44,48),(0x1b4bbcff00ec8e96034,50,50)]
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
theorem conclusion : AffineWireTree.Solves t1802 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1802

namespace W113Vega13.C04.N1805
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1805
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1805.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x569d9,0x111011000012,[.raw 2 0x3575ff7 6 0x12c02012d02]⟩,⟨2,0x2d89a,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1300224020b06012802]⟩,⟨2,0x63a99,0x1110010000112,[.raw 2 0x15f7fd7 8 0x133020b04012802]⟩,⟨2,50484,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13002240223060128020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1805.length) := [(3833,0,0),(7642,0,1),(7756,0,2),(7696,0,3),(7700,0,4),(7664,0,5),(7632,0,6),(7684,0,7),(7662,0,8),(7639,0,9),(7710,0,10),(7741,0,11),(7714,0,12),(3855,1,1),(7454,1,2),(7734,1,3),(7678,1,4),(7832,1,5),(7876,1,6),(7692,1,7),(7922,1,8),(7743,1,9),(7598,1,10),(7445,1,11),(7524,1,12),(3807,2,2),(7713,2,3),(7940,2,4),(7689,2,5),(7482,2,6),(7418,2,7),(7763,2,8),(7679,2,9),(7744,2,10),(8189,2,11),(7846,2,12),(3822,3,3),(7642,3,4),(7654,3,5),(7681,3,6),(0x2163a0,3,7),(7609,3,8),(7682,3,9),(7680,3,10),(7655,3,11),(7706,3,12),(14544,3,13),(0xecafe,3,15),(0xead59,3,23),(0x26bfc,3,24),(0x8441b,3,26),(83682,3,27),(32945,3,28),(0x85d93,3,29),(0x89af6,3,30),(29797,3,41),(0x287c83,3,48),(0x1df575,3,52),(3877,4,4),(7557,4,5),(7434,4,6),(7527,4,7),(7537,4,8),(7591,4,9),(7715,4,10),(8006,4,11),(7833,4,12),(0xaaa1a,4,32),(34111,4,38),(2294,4,39),(0x2042c7,4,44),(0x91513,4,49),(58719,4,52),(3838,5,5),(7777,5,6),(7801,5,7),(7642,5,8),(7707,5,9),(7617,5,10),(7428,5,11),(7621,5,12),(4013,6,6),(7996,6,7),(7753,6,8),(7787,6,9),(7586,6,10),(7049,6,11),(7462,6,12),(3958,7,7),(7761,7,8),(7787,7,9),(7642,7,10),(7249,7,11),(7534,7,12),(0x123f2a,7,29),(0x81b22e,7,34),(0x77403c,7,50),(0xaf997c,7,51),(3803,8,8),(7675,8,9),(7614,8,10),(7442,8,11),(7595,8,12),(3845,9,9),(7660,9,10),(7484,9,11),(7611,9,12),(3874,10,10),(7851,10,11),(7776,10,12),(0xbf78e,10,35),(27006,10,43),(4323,11,11),(8055,11,12),(0x140294,11,32),(0x90867,11,50),(0x285b7d,11,51),(3900,12,12),(17585,13,32),(0x4f225,13,34),(5601,13,43),(29721,13,51),(45402,14,43),(77475,15,32),(69641,15,34),(0x1dfb63,15,36),(0x197b7,15,40),(44340,15,43),(0x48b0f,15,51),(59587,16,43),(11123,18,43),(0x67545,18,47),(2475,19,43),(0x2c00f,20,35),(0x66c8f,21,35),(0x59a79,21,36),(0x2f42e,23,35),(53363,24,24),(0x2387b,24,25),(0x352a5,24,47),(0x13ea6c,24,48),(0x2a129,25,36),(0x4c74a,25,48),(0x20bc3,25,51),(36793,26,35),(0x1da87,28,35),(0x61348,29,35),(0xc747b,29,36),(17727,29,43),(0x84cd5,29,44),(2411,29,52),(0x20f09,30,51),(31112,32,32),(0x4827a,32,35),(15497,32,43),(0x583fd,32,44),(54853,32,51),(0x30591,33,35),(62384,34,48),(68354,35,40),(7031,35,41),(0x4f9f3,35,52),(23483,36,38),(0x29d6da,36,40),(0x27f168,36,46),(0x14953b,36,48),(0x28a5c0,36,50),(0x1c54c9,36,52),(87024,40,48),(0x1f203,43,47),(26970,43,51),(0x1cf1b5,47,50),(0x21610d,47,51),(0x2c12e7,48,52),(0x99f71,49,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(94768,![1,1,0,0,4,0,-2,2,0,0,2,0,-4]),(366,![3,-12,16,0,15,-8,-24,-18,-7,-7,7,40,15])]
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
theorem conclusion : AffineWireTree.Solves t1805 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1805

namespace W113Vega13.C04.N1806
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1806
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1806.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x28b19228d720731e,0x112011000011,[.raw 2 0x35f5ff5 25 0x12c020f3405322330142d012b0a280620041c0a1808123c15]⟩,⟨2,0x5f0f6d522802d496,0x121011000011,[.raw 2 0x3775ff5 21 0x12c02053414330a320a220620021d02180a030f11]⟩,⟨2,0x7c2564635c357328,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1340133013106012802]⟩,⟨2,0x1265d5be9fb1a5a2,0x1002100111100,[.raw 2 0x1fdf55f 25 0xf3405322330142d012b0a280620041c0a1808123c15012c02]⟩,⟨2,0x1172b46f51ce565a,0x110211000110,[.raw 2 0x35f5fd7 17 0x192c012b01263224190901340133012806]⟩,⟨2,0x164ff510732c4780,0x1010010000112,[.raw 2 0x1df7fd7 10 0x1330201340131012806]⟩,⟨2,0x9bc678dcb0f75f4,0x1010010000211,[.raw 2 0x1df7ff5 25 0x13302692c042b2c20021e021d021b041a2a182a1204117315]⟩,⟨2,0x51a589fcd1298868,0x1110210000110,[.raw 2 0x15f7fd7 12 0x13401310130022408012802]⟩,⟨2,0x228e20d57238280e,0x2010010000111,[.raw 2 0x3df7fd5 10 0x1330201340132013106]⟩,⟨2,0x200be78a88c945ca,0x1000100111120,[.raw 2 0x1fdf55f 29 0xa340a330f32012b14240f22022101200319020f050414031919012c02]⟩,⟨2,0xb7138b7ceadea4a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013202]⟩,⟨2,0x10ea04bfd52b488e,0x1110010200110,[.raw 2 0x15f7fd7 14 0x13401310130022402230a012802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1806.length) := [(0x1b0b764da54088110,3,13),(0x189f98a28d15c1ef4,3,15),(0x318684f3629a70134,3,24),(0x1ae19f6139212f9ac,3,25),(0x1053e4193beceeec4,3,26),(0xc72b7dc3c80c8b5c,3,27),(0x125bf121262a35c48,3,29),(0x77f092e968402994,3,30),(0x25fd4570f90509f88,3,31),(0x997f009dbab3b534,3,32),(0x7231973b9b279cc,3,38),(0x2ab64f0f318ca6cd7,4,4),(0x1df881c2615f3dc6e,4,32),(0x8e2786de295406bce,4,34),(0x3b801baf558ce7eec,7,29),(0x150c63ee70e6899c,7,32),(0x476e7f2bb569e23b8,7,40),(0x14c2e91a63d73c6f02,7,48),(0x552342e179ea99aa6,7,51),(0x86fae783ffdc9c6c,13,35),(0x13db01a95b8a2f8ee,13,51),(0x830a1e3fe72990a0,14,35),(0xe18aec2067fc068,14,43),(0x481203c84d768a4,15,32),(0x64ca2e5115d4b9bc,15,35),(0x27bed6b82df66ed90,15,36),(0x13997bdc7afb74c4,15,43),(0x597e99a0637635fc,15,51),(0x5dc03731a7c1f06,16,43),(0x6b8b6f903ef30e,17,43),(0x23b43a91c8a490e8c,23,36),(0x267a48cd7c898266,23,48),(0x465e0096c3345b80,24,25),(0x4cc6e24908fb260,24,36),(0x103d454a1e4d67fc8,24,48),(0x246f0154a0e18dd9,25,25),(0x1bbb9b2165e36aa54,26,35),(0x304cfad5912bbf5b8,26,36),(0xd467c2fb2d3c1694,27,36),(0x15ed68a66ba8ee162,28,44),(0x1e6d722d32e60610,29,32),(0x126a323f82671efa,29,43),(0x165084075cc10b35a,29,44),(0xe5899461859ad4b4,30,35),(0x94448b4fa4f91a48,30,51),(0x1d99b212c5bc7661c,31,35),(0x1000c834a18a0c54c,31,36),(0x115d92ae98e683c,31,43),(0x3961f87b5e28457f,32,32),(0x7b634e2919da2626,32,34),(0x25844995a6205c39c,32,36),(0x959cbf44773537e,32,43),(0x1b96b6d1a68424bd4,32,44),(0x823fdb7dc3909852,32,52),(0x443d850f6a76d128,33,36),(0x11b4ab3a6640bd4,33,43),(0x2388c9fae1da9e70f,34,34),(0x3fb6f1d12c66cecf6,34,44),(0x282da84f1569ef26,35,38),(0x1d280fe5887c872a,36,38),(0x22d5da40feb76af8,36,41),(0x3bbacf0a5f7ab0,39,39),(0x2414b5e54e40d89,39,43),(0x119cf8e809da5e97,39,47),(0x47b415685466d91,39,49),(0x1bc5190aa08d02599,40,48),(0x9e6bb4de8c4f2561,40,52),(0x1c5574b69beee0,43,43),(0x1bc0443636c63dbf,43,47),(0x400cfd9966d45d24,43,51),(0x160c1fc47e574f2a,43,52),(0x1876af78c8cfc9c8,44,44),(0x1527129ff861146e8,44,51),(0x1aff09a6c13bdf4af,47,47),(0x9e5b11bc3b313f41,47,50),(0x2588c66a1575c87d5,48,49),(0x1019bfc9eb2e4486e,49,51),(0xfda1473801add5b6,49,52)]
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
theorem conclusion : AffineWireTree.Solves t1806 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1806

namespace W113Vega13.C04.N1809
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1809.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,97308,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013202]⟩,⟨2,79204,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,0x75494,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,52688,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1330130012d06012c02]⟩,⟨2,0x1c88d,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12e02013302]⟩,⟨2,0x1b312,0x110210000110,[.raw 2 0x35f7fd7 10 0x135020132012d012c06]⟩,⟨2,43658,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201330130012d06]⟩,⟨2,18483,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13002240223060128020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1809.length) := [(5857,0,0),(11674,0,1),(11631,0,2),(11707,0,3),(11449,0,4),(11789,0,5),(11630,0,6),(11511,0,7),(11784,0,8),(11900,0,9),(11613,0,10),(12045,0,11),(11778,0,12),(6003,1,1),(12383,1,2),(11754,1,3),(11457,1,4),(11611,1,5),(11132,1,6),(11691,1,7),(11596,1,8),(11008,1,9),(12223,1,10),(12383,1,11),(11486,1,12),(6318,2,2),(11811,2,3),(11072,2,4),(11657,2,5),(11587,2,6),(12579,2,7),(11654,2,8),(10223,2,9),(11790,2,10),(11382,2,11),(11951,2,12),(5880,3,3),(0x4523b5,3,4),(11729,3,5),(11705,3,6),(11676,3,7),(11731,3,8),(11724,3,9),(11678,3,10),(11680,3,11),(11722,3,12),(11640,3,19),(0x639a0,3,21),(0xe8fc5,3,23),(0x29517,3,25),(0x6a38f,3,26),(77447,3,32),(0xf232d,3,33),(0x569881,3,40),(18591,3,41),(0x90090,3,45),(0x2b5d25,3,49),(5611,4,4),(12040,4,5),(12691,4,6),(11872,4,7),(12041,4,8),(12321,4,9),(10498,4,10),(10934,4,11),(12493,4,12),(0x812d58,4,35),(0x2b656,4,36),(0xc7880,4,44),(0x13d339,4,48),(5859,5,5),(11440,5,6),(11232,5,7),(11717,5,8),(12155,5,9),(11998,5,10),(12073,5,11),(11341,5,12),(6185,6,6),(11291,6,7),(11431,6,8),(12358,6,9),(11541,6,10),(11845,6,11),(11980,6,12),(5387,7,7),(11235,7,8),(11676,7,9),(11918,7,10),(13150,7,11),(11694,7,12),(0x98285,7,29),(0x5902a,7,34),(0xfe577,7,36),(0xe49aef,7,48),(5872,8,8),(12150,8,9),(12005,8,10),(12078,8,11),(11330,8,12),(6589,9,9),(11399,9,10),(10921,9,11),(11682,9,12),(5610,10,10),(11662,10,11),(11959,10,12),(0x21cc89,10,53),(5183,11,11),(11903,11,12),(5938,12,12),(0x41e4d,12,43),(70606,13,13),(7760,13,25),(0x1985d9,13,40),(0x93de7,13,45),(0x5c816,13,49),(84191,15,40),(14151,15,43),(33695,18,43),(0x2fa2b,20,35),(0xfec19,24,35),(0x2a8122,24,36),(0x2d0d0,24,48),(0x19bd30,25,36),(0x72a99,26,35),(0xb6f36,26,36),(0x28811,26,48),(83379,27,35),(0x106759,28,35),(0x7e7f6,29,44),(31953,29,49),(0x4552a,29,53),(0x586be,31,35),(27782,32,32),(16199,32,43),(0x2fab7,32,44),(0x4de6f,32,52),(0x34e9d,32,53),(0x188aec,33,53),(0xc46b6,34,40),(0x2204f,34,49),(0x87aec,34,53),(0x23f6b5,35,40),(0x1c695,35,43),(0x2ad63c,35,44),(0x320af,35,48),(0x4d1d03,35,49),(0x1666a9,35,53),(0x5c7ce7,36,40),(0x74a49,36,45),(0x81510e,36,49),(0x431ac,40,48),(0xd78b2,40,53),(45949,43,47),(0x2d53f,43,48),(0x19459,43,51),(39343,43,52),(0xe4acb,45,48),(0xdc264,45,50),(0x40168,45,53),(0x2e0f8,47,47),(56255,47,49),(0x61f7e,47,52),(0xeb05f,48,48),(0x2ca438,48,49),(36026,49,52),(0x7b488,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(473,![18,2,-6,0,40,-6,-4,25,-6,-10,36,-23,-19]),(782,![11,11,-27,0,-27,24,-40,-9,24,19,19,5,-36]),(28312,![0,1,-2,0,-2,1,1,3,1,-1,-2,-4,1]),(435,![3,10,-17,0,-25,14,12,33,14,-10,-16,-40,11]),(3983,![1,22,31,0,-22,-6,-20,12,-6,-40,12,12,-1])]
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
theorem conclusion : AffineWireTree.Solves t1809 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1809

namespace W113Vega13.C04.N1810
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1810
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1810.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3c945,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201330130012d06]⟩,⟨2,0x42208,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,6181,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013202]⟩,⟨2,90631,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13402013302]⟩,⟨2,73555,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12e02013302]⟩,⟨2,0x3082d,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1330130012d06012c02]⟩,⟨2,77831,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1300224020b06012802]⟩,⟨2,34112,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13002240223060128020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1810.length) := [(15319,0,0),(30160,0,1),(28618,0,2),(29588,0,3),(29643,0,4),(29633,0,5),(29442,0,6),(29792,0,7),(29649,0,8),(29606,0,9),(28581,0,10),(28285,0,11),(30480,0,12),(0x1f0afd,0,48),(15067,1,1),(29674,1,2),(29489,1,3),(29331,1,4),(29349,1,5),(29618,1,6),(29310,1,7),(29364,1,8),(29367,1,9),(28635,1,10),(29051,1,11),(30214,1,12),(15095,2,2),(29412,2,3),(29601,2,4),(29581,2,5),(29341,2,6),(29215,2,7),(29601,2,8),(29683,2,9),(29838,2,10),(29852,2,11),(28785,2,12),(0x5977ff,2,36),(14750,3,3),(0x1cdd16,3,4),(29510,3,5),(29537,3,6),(29592,3,7),(29502,3,8),(29534,3,9),(29617,3,10),(29569,3,11),(29500,3,12),(3200,3,15),(0x2cbec,3,21),(0x6adff,3,23),(0x8eb67,3,24),(0x62746,3,26),(0x481dc,3,27),(0x6a98c,3,28),(0xe56d0,3,33),(16344,3,38),(0x266f7,3,45),(0x9d608,3,46),(0x22d130,3,49),(14569,4,4),(29496,4,5),(29540,4,6),(37972,4,7),(29487,4,8),(29497,4,9),(29403,4,10),(29813,4,11),(29688,4,12),(0xa39ec,4,34),(0x1f7e44,4,44),(18977,4,52),(14683,5,5),(29704,5,6),(29626,5,7),(29340,5,8),(29346,5,9),(29727,5,10),(29789,5,11),(29564,5,12),(14656,6,6),(29533,6,7),(29728,6,8),(29709,6,9),(29465,6,10),(29285,6,11),(29433,6,12),(14790,7,7),(29628,7,8),(29610,7,9),(29368,7,10),(29516,7,11),(29860,7,12),(0x1d798,7,29),(0xcad504,7,34),(0x5e582c,7,36),(0x75f6c,7,45),(0xd144f6,7,48),(0x4481e1,7,53),(14650,8,8),(29335,8,9),(29749,8,10),(29826,8,11),(29567,8,12),(14659,9,9),(29724,9,10),(29795,9,11),(29557,9,12),(15164,10,10),(30490,10,11),(28758,10,12),(15043,11,11),(28382,11,12),(10504,11,43),(0x181c14,11,53),(15170,12,12),(0x3bcdd,13,49),(24601,15,43),(45726,15,49),(20231,16,43),(0x24eb2,16,53),(41412,17,43),(49252,18,35),(36393,18,43),(0x59bc3,19,36),(0xaede9,23,36),(73511,24,32),(23756,24,45),(0xe6269,24,53),(0x22f595,26,36),(0x11bf4a,28,35),(0x5d560,28,36),(0x621ba,29,35),(0xef277,29,44),(0xe522e,31,35),(0x93c7a,32,34),(0x6e23c,32,35),(0x168cc3,32,36),(16544,32,43),(0x95351,32,44),(0xabac7,33,36),(0x81b4c,34,34),(0x551c5,34,40),(25600,34,43),(0x273ff,35,43),(0x3c5e10,35,44),(0x108bd8,35,48),(0x318803,35,52),(0x4f05e9,35,53),(11953,36,38),(0x2f6911,36,49),(0xb31d8,36,51),(0x1eb07,40,48),(195,43,43),(29694,43,47),(0x36480,43,48),(25355,43,52),(0xfadba,44,52),(0x68fd3,45,47),(0xcf527,45,48),(55939,46,48),(0x124ad8,47,53),(0x114e1a,48,49),(0x141797,48,53),(0x119b17,51,53),(14738,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(92511,![3,1,0,0,0,-1,2,1,-2,-2,-2,-3,4]),(478,![0,21,-28,0,-3,24,-27,-8,27,27,-29,-40,4]),(46823,![1,-2,1,0,-4,0,1,-2,0,0,-2,3,2]),(516,![13,-19,12,0,-40,-4,5,-22,-4,-4,-21,29,22]),(70607,![3,3,-2,0,2,0,0,-3,0,0,-2,4,-4]),(789,![38,25,-25,0,-1,2,-3,4,2,2,-37,-40,34])]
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
theorem conclusion : AffineWireTree.Solves t1810 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1810

namespace W113Vega13.C04.N1816
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1816
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1816.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x51bda54b0e227f604c,0x1002100110100,[.raw 2 0x1fdf5df 14 0x1370130012d020b08012c020304]⟩,⟨2,0x79aaa9551bf325230e,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020306012c02]⟩,⟨2,0x79b0970411f6f07076,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1330130012d06012c02]⟩,⟨2,0xd4838c51719629f3aa,0x1000010200110,[.raw 2 0x1ff7fd7 27 0x13902012a0329012703261e210a1f01881c1e1a0a160a1202d415]⟩,⟨2,0xae8b712cdb61e16922,0x1000010100120,[.raw 2 0x1ff77df 25 0x1390205330421021f0a1d021c021a04140212040d28032315]⟩,⟨2,0x2cc99ea852df4a1fe8,0x1000010101120,[.raw 2 0x1ff775f 26 0x1390203040329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x3cffc30176335e7572,0x1000102110100,[.raw 2 0x1fdf5df 14 0x1370135012d020c08012c020304]⟩,⟨2,0x4fc4968cbf019e0d72,0x1012010000110,[.raw 2 0x1df7fd7 8 0x130020128020b04]⟩,⟨2,0x6007b2cd836829060,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12e02013302]⟩,⟨2,0xb6219bb9a2ad0258ae,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013202]⟩,⟨2,0x2cfde077f6f4de9c12,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1300224020b06012802]⟩,⟨2,0x24614dcb259f7849c6,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013402]⟩,⟨2,0xfb55729cd44b3a89e,0x110012000110,[.raw 2 0x35f7fd7 8 0x135020128020c04]⟩,⟨2,0xb58e3d0e147c07b0f8,0x1011010000210,[.raw 2 0x1d77ff7 10 0x1300201330131012d06]⟩,⟨2,0x1a62a4bacaa4af144a,0x1011010001210,[.raw 2 0x1d77f77 14 0x13002030401370131012d020b08]⟩,⟨2,0x36f906df372ecea6e,0x1011010001211,[.raw 2 0x1d77f75 14 0x12e02030401370135012d020b08]⟩,⟨2,0x5c1da62698aacc6e30,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020131020c04]⟩,⟨2,0xa57c4023275dee0dee,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201380224020306]⟩,⟨2,0x3d4ee9c4f80e6eeae6,0x1001020110100,[.raw 2 0x1f7f5df 10 0x13802012c0224020306]⟩,⟨2,0x830fa5208287fb40f0,0x1101001010021,[.raw 2 0x177ddfd 16 0x12f020134013101300224022202030c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1816.length) := [(0x1090d7234f18375df68,3,23),(0x38c5eb41159b72966ec,3,26),(0xb76289a9a5d2a8fbf4,7,22),(0x1189acd17b5949a8868,10,24),(0x37de970f7313c40f8e,11,43),(0xfea2e2f1ed4091f78c,13,13),(0x82b64a0d7562e64c68,13,26),(0x5dc2eb374746d30934,14,35),(0xef6aebfb11cfc5bbe2,14,53),(0xffc97c17aef9c5a638,15,34),(0x2812171feb8c1a1b67c,15,35),(0x30d69e9d2c1dc216cc0,15,36),(0x1ecfc537a96b21f7c08,15,45),(0x9fc0563949aa9338a,15,54),(0x1babe94dc4a8a2bf46,15,57),(0x17d170d6449835db0fa,16,45),(0x4fd23eebc930d6048e,16,49),(0x27a0e7f8ad99a49797a,16,53),(0x1a7d8f82a1299608a4c,17,45),(0x1ed20107ff2c822b24,18,18),(0x68b1055571e924e594,18,35),(0x2ef69ac8aa309656b4,18,43),(0xa032a2683d6a5daefa,18,52),(0xb463157f8333249dbc,19,45),(0x76028908cb7afa94d4,20,57),(0x6611bd41f58468c820,22,24),(0x33eea83c95d9abde24,22,31),(0x92d5d4a9ecd97d7cf8,22,53),(0x157e1afc69ea7edd54,22,57),(0x54bb9d88c00aef4fd0,23,23),(0x32bfa48dde7f22d24fc,23,34),(0x5a0e667e38dd1dd3d8,23,48),(0xa3396f07df845e6480,24,29),(0xb33586f3caead77b84,24,34),(0x62a763f21093af5bfb4,24,36),(0x307d5f3ec3c9c1f20a4,24,48),(0x6399bd8adde0788076,24,52),(0x45e6a15b91aafad89a4,26,36),(0x157f8ce424761ad4ffc,26,45),(0x22495f45bd9d1515510,26,48),(0x2e2c2d618737daf8ffc,26,57),(0x1741fa7ecea0b157c2c,28,57),(0x2484203580897091398,29,36),(0x1258ff0d9d4a53f25e6,29,53),(0x877293cfdc1bba0d2e,29,54),(0x1e1b3be1dff8b71be4,29,56),(0x2c9c8fd965ee9c377c,31,31),(0x32d99d530c8cfa9e30,31,46),(0xace9962337536ac8c4,31,48),(0x5e5b272e06b158c228,31,54),(0xfccb35000b557bb886,32,53),(0x6f10d5b0acb7b1b0c4,32,54),(0x517c9c03ed55cb76ee0,33,36),(0xd10c87448cb91cbde,33,53),(0x4dc9806ac77189b58,34,38),(0x4ac4d640b8e861d22,36,41),(0x7b96cbaeedef50f688,36,43),(0x1b0076cee6c5f6a12b,38,57),(0x346d9da3db9dcb578,41,45),(0xb6e17b6b68273b7c8,41,57),(0x4b2cf8c5e8a495916,42,44),(0x4bf3cab7d5228598e1,42,57),(0x741d2a4e80d8b7832f,43,48),(0x2c2b23880bb5b488a9,43,53),(0x3413cac49ff07a0464,43,57),(0xce9d2e57744f46ce85,44,44),(0x210a9936550e8076f19,47,47),(0x2062bf447c92f66c22d,49,49),(0x380da6bdfd6fb610257,49,54),(0x15ed543b8967f62b807,54,54),(0xc850a341fee3c6a4ae,54,55),(0xa5a8676116f229aba1,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1816 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1816

namespace W113Vega13.C04.N1819
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1819
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1819.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0xdbd4e7ac56880e6eec04,0x12011000011,[.raw 2 0x3df5ff5 12 0x13b0201330130012d020b08]⟩,⟨2,0x8589feba24363d7c9caf2c,0x11011000021,[.raw 2 0x3d75ffd 29 0x13b0214341433372f142d022b1e241e220221021a12100e0f14034b19]⟩,⟨2,0x14496f35e73100ffd3d130,0x1100100111102,[.raw 2 0x17df55f 8 0x12d020b04013b02]⟩,⟨2,0xf2b752e870fee1a020cb0,0x11021001011,[.raw 2 0x3d7df75 12 0x13b02030401380224020b06]⟩,⟨2,0x8bf31f26720124827af10,0x111021001011,[.raw 2 0x357df75 10 0x12c0203040138022404]⟩,⟨2,0x25783149d5987a5fe848c8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12e02013302]⟩,⟨2,0x162bb2a4261e9089e62660,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013402]⟩,⟨2,0xecbe1f0d46a2f8987603c,0x1100102110100,[.raw 2 0x17df5df 27 0xa3a05380f371e35052f142d0a2202200812280c1915013b020304]⟩,⟨2,0x13da8a974e74a3569aa3cc,0x1000120110100,[.raw 2 0x1fdf5df 10 0x138022404012c020304]⟩,⟨2,0x5594fcd071d3bae85d21f4,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020306012c02]⟩,⟨2,0x45355b1a9249077943cf8c,0x1101001010021,[.raw 2 0x177ddfd 29 0x12f02283b0a34012b282428220620021f061802160810040f1e032d19]⟩,⟨2,0x24d8a4e675567c91548820,0x1101001011021,[.raw 2 0x177dd7d 41 0x12f02030407e83b01af3a03db3702de3601c834292b0129058a2407e822461e018210028e0f0ac619]⟩,⟨2,0x26faf6cb7aa739beb74938,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013202]⟩,⟨2,0x1b9d972cbe9f4a06c3fac,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13002240223060128020b04]⟩,⟨2,0x19d1f2726d89a7c6dd83c0,0x1010010200111,[.raw 2 0x1df7fd5 10 0x12e0224022306013302]⟩,⟨2,0x1cdcb756e53673700c1ed8,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1350222020c06012802]⟩,⟨2,0x193eca7db314265a0e3d90,0x110110000120,[.raw 2 0x35d7fdf 37 0x13a02463b019b3201962f462d032b01962402ac2304211e1d22192216021203c20302b61b]⟩,⟨2,0x8bafe1d8170112e59d124,0x110110001120,[.raw 2 0x35d7f5f 21 0x13a020304193b1932192f192d012b01293223320f]⟩,⟨2,0xa3eeb743a90b54292bf60,0x110011000211,[.raw 2 0x35f5ff5 10 0x1310201330130012d06]⟩,⟨2,0x110b31b2153aa81288c98,0x110011001211,[.raw 2 0x35f5f75 14 0x13102030401370130012d020b08]⟩,⟨2,0x61a23aee3b764f5bb2ed8,0x121101011001,[.raw 2 0x375dd7d 10 0x1390201300224022306]⟩,⟨2,0x83d8a96b94823572628d8,0x1001100110200,[.raw 2 0x1f5f5ff 14 0x1370130012d020b080131020304]⟩,⟨2,0x22ca7b9cffae22b7454b78,0x110012000110,[.raw 2 0x35f7fd7 23 0x135020a3b14320f2d0221021d04170216021508122d13]⟩,⟨2,0x51798028931300ef20b5c,0x110012001110,[.raw 2 0x35f7f57 27 0x135020304053b143714360a32142f0a2d021d0217021504122d15]⟩,⟨2,0x29375b16cb334831c4bf2c,0x1102110000,[.raw 2 0x3f5f5ff 10 0x137020131020c020306]⟩,⟨2,0x11e6f7d978cfc444cc61d4,0x1101210000,[.raw 2 0x3f5ddff 12 0x1370201310222020c020308]⟩,⟨2,0xf52d2452099789a2d66e4,0x1101210001,[.raw 2 0x3f5ddfd 16 0x137012d012c0601350222020c020308]⟩,⟨2,0xcd89aecdf61d534b60140,0x100101110200,[.raw 2 0x37dd5ff 14 0x1370135012d020b08012e020304]⟩,⟨2,0x45627452761262c2f2c6d4,0x1101002010011,[.raw 2 0x177fdf5 12 0x12f02013601350134020308]⟩,⟨2,0x23d3c5945bf1b7d5ccd25c,0x1010010100120,[.raw 2 0x1df77df 16 0x1300224022306013a012f0128020308]⟩,⟨2,0xeff7be13eabd58204dfa0,0x1020010100110,[.raw 2 0x1ff77d7 10 0x1300224022306013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1819.length) := [(0x3a5abc6caa7f58472c6050,13,13),(0x763ac374a2a703bfe856c,13,45),(0xe69825f555132269f8bd9c,13,47),(0x37d65cf86960cce991d848,15,15),(0xb43b49698e3b55027788,15,16),(0x826a357fffe7e6d2c6ca,15,43),(0x8bd91df7e5049125cb4fb0,15,45),(0x6493d6b4ccf82490655920,15,58),(0x5163bb226659eb8bc30d4,16,43),(0x4c00f0638a2c4a19955cd0,18,18),(0x1d995aef1885b9acc74778,18,32),(0x2de6e7706ea1ce3fbfbc72,18,43),(0x3d1a68fd158a4b0ae7e390,18,47),(0x1592a0b36731fde943d0d1c,18,52),(0x9202f5e21efd746968afbc,18,55),(0x952db14db29c314db22f98,19,45),(0x66c1b900f5186d12b80604,20,45),(0x118231890b82f0b67388210,23,34),(0x895aa25a09e4366e32ce68,23,48),(0xdb76d08f59ae835204ea,24,43),(0x32d895c75acac9bf2fcc38,24,48),(0x4ff3bcf14b6b1fa9839124,24,58),(0x11fa209941d9667ecb35f0c,25,48),(0x93386de2e30fda339b26a8,26,34),(0xd2f96ea6ae7d3d7e724bb4,26,45),(0x26458b41c27f8873491b8cc,28,53),(0x22695400bffec4b3c8c26e8,29,36),(0x5e7adf54eb4bb26e1c8d28,30,34),(0xbfcbe96a0fb8d8dbae4348,30,58),(0xefc8c05897e5f9ef46cc4,31,57),(0x3c1dcf5710ac660a18afe4,31,58),(0x79f7d6e63cb838e60242dc,31,59),(0x2872841237744fe9aea590,32,47),(0x2f8fff513d83b2bd71da2c,32,53),(0xf720ca328840e51ff65530,33,45),(0x5c1ef1e15dd76fa426164,34,39),(0x24e60b0a189381f95c3b8,34,41),(0x9ac924f8b69625b0e2604,35,39),(0x28b8cce8abb5211caf1efc,35,41),(0x3ece6794cd48f1bf09e680,35,42),(0x6755449ca9da1eb5cb6d8,36,38),(0x15aa4f51eb79d6af7812e2,38,45),(0x9d92fae355a9cfb575b82,38,58),(0xa2b7931e9c7da1328144e,38,59),(0x101ad7c275ea1a6932a3d,39,43),(0x25b674325dc1ee51a5406,39,59),(0x2bf3142e2a2eff1eedf152,41,45),(0x1ed2321db383f4f89231cc,42,45),(0x6a9eabccc9ae868edd0e,42,53),(0x2b6a8246140bf4d661294a,42,58),(0x2565d0cfd7bb064415605e,42,59),(0x12d2da9a63379df5f28b58,43,45),(0x3f05aa9568e9c8804020e8,43,48),(0x5ab53dbe950fe7f4dfe912,43,53),(0x8a41a1cee66677b90daf1,43,54),(0x1e6ca920591d3b5779ddf,43,56),(0x10e89c424d2c313666d65f,43,58),(0x5d05abfdfe79e6f472e3ee,48,48),(0x26070682074236bb30dc03e,55,55),(0x66a0313752684fbebffdd2,59,59)]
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
theorem conclusion : AffineWireTree.Solves t1819 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1819

namespace W113Vega13.C04.N1821
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1821
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1821.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x1460b79c5d14721f81856,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013402]⟩,⟨2,0x25b6d3c559b533bdc68a,0x112011000011,[.raw 2 0x35f5ff5 23 0x12c02143b0f3405322830142d012b0a1c0a1808124113]⟩,⟨2,0x1899d2f9a04eb24cf83dc,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201380224020306]⟩,⟨2,0x1d36a96b45d27e7aa347c,0x110210000110,[.raw 2 0x35f7fd7 19 0x13a02053c0a32052d021d041702160212140f]⟩,⟨2,0x3d925c4d3c97f0658c04,0x110110001120,[.raw 2 0x35d7f5f 31 0x13a0203040a3c05340a3205300a2f052d0a240a230a22021d061902161919]⟩,⟨2,0x6ef0f005712f2882a36,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013202]⟩,⟨2,0x6461d276d40111b56376,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13b02012c02]⟩,⟨2,0x4729826603c7f5ae3ea2,0x1002100110100,[.raw 2 0x1fdf5df 12 0x13b0137012e06012c020304]⟩,⟨2,0xc46d786fdc66db7062aa,0x1002100111100,[.raw 2 0x1fdf55f 23 0x143b0f3405322830142d012b0a1c0a1808124113012c02]⟩,⟨2,0x18a2905550b7dc7e03ece,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020306012c02]⟩,⟨2,0xdea442b9b70246b25bec,0x1112010000111,[.raw 2 0x15f7fd5 10 0x13b012e012c06013402]⟩,⟨2,0x1510276f977084039d9b6,0x110101000210,[.raw 2 0x35ddff7 14 0x13c013a01320601380203020006]⟩,⟨2,0x12f4a114e4c1e9b320600,0x110101001210,[.raw 2 0x35ddf77 14 0x13c013a01320203080138020004]⟩,⟨2,0xb3623632158c91fe7a9e,0x1010010200110,[.raw 2 0x1df7fd7 14 0x1300224022306013b012c012806]⟩,⟨2,0x192716276da5081fdeea,0x1010010201110,[.raw 2 0x1df7f57 18 0x13002240223020308013b0137012c020008]⟩,⟨2,0xced8b5e3373df3ab0a00,0x101201010010,[.raw 2 0x377ddf7 12 0x13a0134012f060136020304]⟩,⟨2,0x203e1c5b1e3d70e4b8c4,0x101201011010,[.raw 2 0x377dd77 12 0x13a0134012f020308013602]⟩,⟨2,0x63f6838dbac6504f99f8,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020131020c04]⟩,⟨2,0x9c8f96a6eefa8c13352,0x101101210001,[.raw 2 0x375ddfd 18 0x13b0137012c020008013002240223020308]⟩,⟨2,0x23833c0dbcfe10dad468,0x110001000121,[.raw 2 0x35fdfdd 29 0x13c02143a19341430142f282432220619041804170210040d50032319]⟩,⟨2,0x305e4e092fabb9e320c6,0x110001001121,[.raw 2 0x35fdf5d 31 0x13c020304143a19341430142f282432220619041804170210040d0a032319]⟩,⟨2,0xcc2b806f683a9d40e11a,0x1020010100110,[.raw 2 0x1ff77d7 10 0x1300224022306013902]⟩,⟨2,0x14f5d073e9cff7c1cf7bc,0x1101001010021,[.raw 2 0x177ddfd 16 0x12f02013a0134012e0224022302030c]⟩,⟨2,0x4964862be5ec806ef3e4,0x1101001011021,[.raw 2 0x177dd7d 16 0x12f020304013a0134012e022402230a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1821.length) := [(0x20cdb4e0f6baf6fc6cedc,3,38),(0x81b2fbc24b530be9a7ce,3,42),(0x197f93edb1d3e64e71bda,12,43),(0x20b9c5e5bb7ca4a160590,13,13),(0x18ccf46a93c74da6e155c,13,15),(0xe24e3a345018ccfe9708,13,35),(0x1b2897d8fcc64b5fcc23c,13,45),(0x7245a7c70661607513f4c,13,60),(0x561774b1c297b06d11628,14,34),(0xb45ac0db09ef8477fd7a,14,48),(0x34884595ec8a21660c058,14,60),(0x8805611f0fb061b246834,15,45),(0x4850a05fd6508871f4ee8,16,35),(0x16fc67d1692da7504ada0,16,56),(0x1048552acf467b01a714c,17,34),(0x798c45904c79fa2447b6a,18,45),(0x8697e1066120b943515c,18,52),(0x853f8582bea61907829b8,18,55),(0x2b8b39804234e2fcab664,18,56),(0x2c3aa48b9f4b746cb4ed0,20,53),(0x2dde300752b4e93b3da44,22,36),(0x12283bb61fac1e3fec0a4,23,34),(0xa59c09a96504d99f16fd0,24,36),(0x12a36e54df64b563be4a80,24,48),(0x9b3c9df77207ce0db7ddc,25,48),(0xad994f020d2b56a22fe94,26,34),(0x14a96309ef9fb0d3d4df8,26,36),(0x18359f2262b4e768c1978,27,36),(0xfe0523c6d8ed63283378,29,53),(0xc2bf181627e98b439e94,29,56),(0x3cfa5eb2ae7a7ef95d90,30,36),(0xa10cee6a1b2f387c93f2,30,58),(0x9c679af28a384ea86892,30,60),(0x244d7bf45b040799ce7c0,31,48),(0x91deb95fed6e6f0419a6,31,54),(0x1618a6833110a537191c4,31,55),(0x1167a7715cbbfa46129ae,31,58),(0xd24f8dc9c5c9312efb96,32,44),(0x504d45f88768570c6a0de,32,58),(0x10308a66b542faab80022,34,38),(0x566286a89807ea1e6c2c,34,43),(0x25d33a7c31f86cdd9e7c,35,39),(0xc00789daf5ee3432cf26,35,41),(0x10aa3bf15f86036265c56,36,38),(0x53aafd34d89f0e93492a,36,41),(0x44584a965561fc272dfc,38,48),(0x49a5f8991d004c9742d6,38,52),(0x91e88a4089a2137df5d3,38,60),(0x187fdf2be27acd4e6ba2,39,48),(0x2615d40ca5bf87a118af,39,53),(0xf59a94d15fc6939fb64a,39,60),(0xae86ef209bce2712c2ae,41,53),(0x1d02ea89f2ba8483ff89,42,60),(0x33576307bd50b32bef8b,43,44),(0x96efad149f1f7a43b3f,43,47),(0xa311e7d99e17bf4981d,43,48),(0x33da8212185914d19fe4,43,58),(0x668a302d05df82c7268c,43,59),(0xb90263eff1221efabc38,43,60),(0x15e1cfa1a7ffb6e88f5ac,45,45),(0x1cc31a90c300af25a4303,47,47),(0x3cac9b253f166dd46f9,47,56),(0x19d1b5eadc282661833ac,47,59),(0x70db7605760126b77e9f6,54,54),(0x501d225b208767c09483f,54,58),(0xc4a29ec4be90ed0b3edd3,55,55),(0x7d908151eb17e61ecd3a,55,57),(0x1e6ddbc3763c7dc290c72,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1821 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1821

namespace W113Vega13.C04.N1823
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1823
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1823.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0x7e8358b4bee05d906300,0x2000110101100,[.raw 2 0x3fd775f 10 0x13d020304012f020a04]⟩,⟨2,0x6172ecf3330fe8a96caf0,0x1000210100100,[.raw 2 0x1ff77df 29 0x13d02323c032728210a1f561d141c141a0a160a12140d029803028917]⟩,⟨2,0x5174fbdff4e4aab1848,0x1000210101100,[.raw 2 0x1ff775f 26 0x13d0203040329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x35fc83bcb726ddd2a8650,0x1000110200100,[.raw 2 0x1fd7fdf 21 0x13d02032b4623041d281c0a190a10140d78035511]⟩,⟨2,0x31322abf53c95b0dac80,0x1001010200110,[.raw 2 0x1f77fd7 40 0x1913d01873c28387330142f01912c0c2b022701e623282208190c16321202d41b01390224022306]⟩,⟨2,0x7b16b574f45d2d38d8e0,0x1000120110100,[.raw 2 0x1fdf5df 10 0x138022404012c020304]⟩,⟨2,0x10c482910a78c83dbb50,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0135012d06012c02]⟩,⟨2,0xa137c96dc8c10a817780,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13b02012c02]⟩,⟨2,0x6bce99440a30e6963758,0x1112010000111,[.raw 2 0x15f7fd5 10 0x13b012e012c06013402]⟩,⟨2,0x462804aee632d285043e8,0x1002010100110,[.raw 2 0x1ff77d7 36 0x1913d01873c28387330142f01912c0c2b022701e623282208190c16321202d41b013902]⟩,⟨2,0x1a06258917e36c8966a70,0x1020010100110,[.raw 2 0x1ff77d7 10 0x1300224022306013902]⟩,⟨2,0x27f8e0813b0b00a0a0668,0x1002100111100,[.raw 2 0x1fdf55f 23 0x143b0f3405322830142d012b0a1c0a1808124113012c02]⟩,⟨2,0x1cdf3cda54005687140b0,0x1010010200110,[.raw 2 0x1df7fd7 14 0x13002240223060133012d012c06]⟩,⟨2,0x1d757d7f985a40748a70,0x10102110100,[.raw 2 0x3ddf5df 18 0x1370135012d020a08013d012f012c040308]⟩,⟨2,0x10f151eab5737f1d7e2f8,0x1012010000110,[.raw 2 0x1df7fd7 10 0x130020133012d012c06]⟩,⟨2,0x16263e924d9cedf0e238,0x1012010001110,[.raw 2 0x1df7f57 14 0x130020304013b0137012d022c08]⟩,⟨2,0x1b8282a112b5da8dc5f20,0x1001012100010,[.raw 2 0x1f777f7 24 0x13d01340130012f012c0224022302031001390135012d06]⟩,⟨2,0x73d91e90603264de0f10,0x1001001211011,[.raw 2 0x1f7dd75 22 0x134012f012e0224022302030c013d013a0139022308]⟩,⟨2,0xdcfc7f1342b11f2b2300,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013202]⟩,⟨2,0x3402177ea50f13e29e18,0x110012001110,[.raw 2 0x35f7f57 17 0x135020304013702360132022f0128030b]⟩,⟨2,0xb7d2c95383d9c47dc2c8,0x110012001111,[.raw 2 0x35f7f55 10 0x1310203040137020c04]⟩,⟨2,0xa449dafd40fa61783d78,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x12f02013d013a0139022302030a]⟩,⟨2,0x4d3d9696daa736b4ad0,0x110021000110,[.raw 2 0x35fdfd7 10 0x13502013c012d012c06]⟩,⟨2,0x28c44101560470cb34150,0x1102110000,[.raw 2 0x3f5f5ff 10 0x137020131020c020306]⟩,⟨2,0x1de4b9438eb9ab2a1870,0x1001012000110,[.raw 2 0x1f77fd7 20 0x13d01350134012f012e02030c01390224022306]⟩,⟨2,0x687cfeca4c34bd315be0,0x111001010211,[.raw 2 0x357ddf5 29 0x2839283819310a2f0a2e0f2d062b0a20261c0c0e1c0d7817013d020304]⟩,⟨2,0x24b767b84a6f6b3249e0,0x111001210011,[.raw 2 0x357ddf5 33 0x482b25290dd62314200a1e05da1c141a0a160a130a0e02f20d0ea117013d020304]⟩,⟨2,0xaae8eab51e3dab561ea0,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12e0201350133012d06]⟩,⟨2,0xe3ed3cc75745f10ab6a8,0x1011010001211,[.raw 2 0x1d77f75 12 0x12e020304013b0137013106]⟩,⟨2,0x236b68ebdfc16fdbd4420,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013c0135012d06]⟩,⟨2,0x2172a24dbc3c1e98ccb18,0x110101011201,[.raw 2 0x35ddd7d 40 0x1390135012d0601913d01873c28387330142f01912c0c2b022701e623282208190c16321202d41b]⟩,⟨2,0x3edda51b072508717af8,0x1001020111100,[.raw 2 0x1f7f55f 10 0x138020304012c022404]⟩,⟨2,0x72c107d4ad19181897c0,0x1101001010021,[.raw 2 0x177ddfd 16 0x12f02013a0134012e0224022302030c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1823.length) := [(0x5d086591fba84dbab9150,3,38),(0x662add92daaa1cd6d7e0,3,41),(0x2304b62846fe4bfd78fc0,13,13),(0x40ad120fac4021bf95880,13,14),(0x15d5225032aef675c26a0,13,22),(0x3e1d604905497ace0eb4,13,43),(0xcac6da10d617806df6a38,13,53),(0x1b5b4936d3342d5b3082,14,43),(0x1229baf7c7802bf2531c0,15,15),(0xfc26e426cb8be469450,15,43),(0x8528a2bdf519fea2acb20,15,45),(0x3631ac1aa4236316018,15,61),(0x3ed38c59ab80ab8f19f2,16,43),(0x75e9fd326d96a13b2e548,16,56),(0xf744219f2e44506b17cc,18,43),(0xc0a8cc07c6ab5658020b8,18,47),(0x5f76afbb87bc4a0e8fd8,18,52),(0x18cfeabf6827e390dd950,22,26),(0x1fb78aef125d2bee8ebe0,22,31),(0x2b55f15f20d8e03a1fca8,22,46),(0x49095df5fe5dade08be8,22,58),(0x2e7eb548c19249cbf9a60,22,61),(0x33bb1c846d6c0f62b7a6,24,43),(0x1e5fabf8094c5d8383240,24,52),(0x6bf92228da50700ab6580,25,45),(0x1dc016747aaf6975ff188,25,46),(0x13381599624dc9f70d5c8,25,47),(0xa7569f194684ee85dc618,25,56),(0x4a12a77f206d8946ee30,26,26),(0x57eb9d20cb3c622f55880,28,29),(0x1abb0f131d851bb429350,29,29),(0x1180b3482d35da66b7350,29,31),(0x269a1fee824f292c96f00,29,32),(0x42a1dcfabc231e952e0,29,43),(0xd419378c26350b68a4c60,29,52),(0x5bf8ed7f1714592e2c1b8,29,53),(0x2f8173f46d01c4a734cd0,31,32),(0x70578b432353e9315ab2,31,43),(0x33d125515dff58c19fb80,31,49),(0x200a4be3afcf6ff0cde18,31,54),(0x220fe3ce8080f9e877de0,32,33),(0xdb97e5fdd93962e5ad06,33,43),(0x30e526e85292f12d23b8,34,38),(0x3f6f498e9a7ffb56f2560,35,38),(0x2aeca7bd6e5fa107b14c0,35,42),(0x2d555c067d387d250b814,38,61),(0x6ebfa6baa7bb90c3ca0,39,43),(0x2da326e772848e7f40cc,39,48),(0x2c8b5082415477cfadf4,41,45),(0x40bda9901ed09939298c,41,46),(0x4ad6e4a091c4bf6c81c8,41,49),(0x18e3197017eb0f5d6aa0,41,56),(0x4d928751bba5b026b248,41,57),(0xd5ffdf9c42ce639a0634,41,61),(0xe4053835434c6e7e2b38,42,61),(0x2fd92e862da17d1faaa59,43,48),(0x65de4276a90115bb7a7b,43,59),(0x1b57f7a674fdec8be56b8,43,61),(0x3d363711543c80484f924,52,55)]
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
theorem conclusion : AffineWireTree.Solves t1823 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1823

namespace W113Vega13.C04.N1826
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1826
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1826.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x29e44e6ff9f2eab9ce72cfa,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013b02]⟩,⟨2,0xdf2c7c2c666f00df6c41d8,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013c0135012d06]⟩,⟨2,0x48cd37b56b90be776b8b0b0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13b02012c02]⟩,⟨2,0x3e52eb5b10b605e54f3cafe,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0135012d06012c02]⟩,⟨2,0x1c141757bebcd83cbdec274,0x11011200011,[.raw 2 0x3d75ff5 38 0xa943f05bc3705bc3604bf2c1c2b052a1c290cf22301fa225a1e5a1c5a19281610b41b013b02]⟩,⟨2,0x49466bbf8da0c849ccfd6f2,0x1101001010021,[.raw 2 0x177ddfd 38 0x12f0207e83f01af3a7d3702de3604a634292b0129058a2407e822461e018210028e0f0ac619]⟩,⟨2,0x6ceea9c7c1a191efe7732,0x1100100110120,[.raw 2 0x17df5df 11 0x193b012b01291907013f02]⟩,⟨2,0x1158a194687afb48d334d56,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013202]⟩,⟨2,0x277c1bfae32f3d20da38e5a,0x110210001110,[.raw 2 0x35f7f57 27 0x13a020304053f193719360a32192f0a2d021d0217021504123215]⟩,⟨2,0x12d2a26a62a1e12a4cbf0b0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12e02013302]⟩,⟨2,0x1a0d698bebfc38e255a506c,0x1010010201110,[.raw 2 0x1df7f57 39 0x1300224022302030802933e193802933719361935192f01af2c012a04290a1d46121e0e03c219]⟩,⟨2,0x10758fb9ed8d2305cb0292a,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013402]⟩,⟨2,0xf82a1f73b6e3ba3b7788f0,0x1112010000111,[.raw 2 0x15f7fd5 10 0x13b012e012c06013402]⟩,⟨2,0xc2c0499e8f115249c8068e,0x1110010201111,[.raw 2 0x15f7f55 12 0x1310222020c020308013702]⟩,⟨2,0x11887cc5a3e1704ff1e7366,0x1110210001111,[.raw 2 0x15f7f55 14 0x13a012d012c020c02030a013702]⟩,⟨2,0x9fa0580fb28d27630f06aa,0x110110001120,[.raw 2 0x35d7f5f 31 0x13a0203044b3f32371936323219307d2f4b2d032b0329322401c82301af17]⟩,⟨2,0x14885964c0e380a16749bd2,0x1011010000211,[.raw 2 0x1d77ff5 23 0x12e02143e143b28350f340533012b0a200a1708124113]⟩,⟨2,0x2428248b9fc6fadeb655e72,0x1101002010011,[.raw 2 0x177fdf5 12 0x12f02013601350134020308]⟩,⟨2,0x31ae40dda2233de0be6e4c4,0x1102110000,[.raw 2 0x3f5f5ff 10 0x137020131020c020306]⟩,⟨2,0xc7717705eee8b8ebba29da,0x1101210000,[.raw 2 0x3f5ddff 12 0x1370201310222020c020308]⟩,⟨2,0x3860e7aa04ea567a05844a,0x101201010010,[.raw 2 0x377ddf7 12 0x13a0134012f060136020304]⟩,⟨2,0x5a9d7f799806b3f7d3c6a2,0x100101110200,[.raw 2 0x37dd5ff 12 0x13b0137013106012e020304]⟩,⟨2,0x8a90cf41d147217e509a62,0x100101111200,[.raw 2 0x37dd57f 23 0x143e143b28350f340533012b0a200a1708124113012e02]⟩,⟨2,0x1069e57f046faf618e16444,0x101101010021,[.raw 2 0x375ddfd 35 0xf3f143e053c233a1437282f052c012b021f0a1d081708124119013002240223020308]⟩,⟨2,0x7b5c3a3a460b2bf3da127e,0x1010010100120,[.raw 2 0x1df77df 33 0x1300224022306143f143e053d193c143a1434282f012b0a1f081d0a121e034119]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1826.length) := [(0x1e0f016048eab4fc69fb004,12,43),(0x42e74cb0c6415ff62fd3464,13,13),(0x98262adaf4b74a0abd1f234,13,45),(0x46d3d33b062a0c67bbdce46,13,47),(0x1e589a1a589cb9573c61450,15,15),(0x4cdd3c429a2a698d4032cea,15,45),(0x5260811539c71ce50c8400,16,43),(0x7a134f816f8bc62e864e532,16,45),(0x1242d60eb53869e036d7abc,16,56),(0x74def391549c3f34923118,18,32),(0x6284416ecbc043d3a92722,18,43),(0x151c6e600f90d6f6698837a0,18,45),(0x15137ae437206dc350737fa2,18,55),(0x4463edcec2c611059696e66,20,45),(0x197fd4a707e6a3121697940,22,45),(0xed416eabf011932bb52bb64,22,63),(0x31d78d733fa51ddc3105e0,23,34),(0x13b0c06dca7d0520fc417b0,23,48),(0x260fbde267789ecf536a780,23,63),(0xae4837925559d5dbefcf02e,24,48),(0x8c386fe508fdc4dfa4a50a,24,54),(0x25767f6fcd5bd5da378bd94,25,34),(0x8c386fe508fdc4dfa4a50a,25,47),(0x10423b9188307a1117c85d8c,25,48),(0x47c7c3441ad87a162c57d70,26,45),(0x2e68c812ae8fb0afb1ed8ac,26,63),(0x11791b5705939e7e21eb60bc,27,63),(0x7a45258a32640635f1f2494,28,53),(0x8849e3273a090c5e571381c,29,36),(0x11508c206c8626504a06f010,29,53),(0x55cb48e43614a3b5328598e,30,58),(0x3207f62524722d1a1f99cbc,30,62),(0xf48cf611d7836b16723678,30,63),(0x414d71d2ac97830fdfaca92,31,58),(0x36d5f8d9d0981461db8ecbc,31,62),(0x9a7e0edbba984da844daa30,31,63),(0x386050c82cde870879a11e2,33,45),(0x7ef3b9fc8cfa4e9de675c,34,38),(0x29280f9fb57ad0e623193ce,34,41),(0x26d2710eeb4fa8aea51c38,34,42),(0x1d4dc2d8a2481a6c10dad4a,35,38),(0x114fa37131c693e044d7fd4,35,39),(0x10f5aeca25671c71d7b0484,35,41),(0x48a9fd03aa847e2232dcec,35,42),(0x2a77bfc71281a0aaa5463e,35,43),(0x3f671d2cbc878ae795ff708,36,38),(0x3429e6e81952c11f385286c,36,41),(0x52157910737b20564ebbae,36,43),(0x17a10145959e62192b2fc31,38,63),(0x103198761038ccf5140bd9,39,43),(0x68dfff9db2d02271e74981,39,53),(0x1a95ece5014db7366272c6,39,63),(0x1556bb55ffbbf725d67172e,41,45),(0x150d3944c200c20a1d32027,41,62),(0x2b732370fc0452809c84092,41,63),(0x182ce7dc72c54d933e7430a,42,48),(0xc6b59a665e777e01288c41,42,53),(0x134ad1ad3b070b3beb6106b,42,62),(0x397aa003e92efb7d2f659,43,43),(0xe237a2b8d6461c078ffa7e,43,53),(0x1910c698eb4c590c893845f,43,54),(0x35194cd38ff24515d91d8b,43,59),(0xcca8a4f54a788efc99aee5f,47,47),(0x721f7fac844c55ab554e9af,54,54),(0x23cebd427c5be408503bebd6,55,55),(0x2dceef3208f22ef0f4bb23d,58,58)]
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
theorem conclusion : AffineWireTree.Solves t1826 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1826

namespace W113Vega13.C04.N1829
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1829
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1829.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0xeffb684925c085d1fadfbc,0x2011011000011,[.raw 2 0x3d75ff5 6 0x14002013b02]⟩,⟨2,0x25c4f2efeedc88dc7aeda64,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,0x94636b619a65a6cf7dc2c0,0x1010010200110,[.raw 2 0x1df7fd7 29 0x13002240223060f3e14330a2c0a28021f041c021b021a021908123715]⟩,⟨2,0x164b5e487b6efeafef1bd40,0x1011012000011,[.raw 2 0x1d77ff5 23 0x14002143e143b28350f340533012b0a200a1708124113]⟩,⟨2,0x1ec4e0be92bcc2c37c21790,0x1001010200110,[.raw 2 0x1f77fd7 44 0x79d4101963f02de3c03a93701af3501af30192f0d2b122708fe2301fa2232196e100af81b01390224022306]⟩,⟨2,0x160ecccd8666b843048a640,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013c0135012d06]⟩,⟨2,0xd0c367e04c7287b77c6ac4,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12e02013302]⟩,⟨2,0x477eb997d9436c2f899364,0x1000210100110,[.raw 2 0x1ff77d7 33 0x1af41193f323c643719351930022b022703c22401c8230a19281001fa19013902]⟩,⟨2,0x94a8816db11cf4df80b6d0,0x1002010100110,[.raw 2 0x1ff77d7 40 0x79d4101963f02de3c03a93701af3501af30192f0d2b122708fe2301fa2232196e100af81b013902]⟩,⟨2,0x36eef33ed9fb1fa30fb957c,0x1020010100110,[.raw 2 0x1ff77d7 10 0x1300224022306013902]⟩,⟨2,0x4adaf85ffc61933f1a4248,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13b02012c02]⟩,⟨2,0x10b826b5c08a2dcaeb14550,0x100102111100,[.raw 2 0x37df55f 23 0x143e143b28350f340533012b0a200a1708124113014002]⟩,⟨2,0x1a9243008afc28ed218ccc,0x1100010201111,[.raw 2 0x17f7f55 16 0x14102240223020b02030a0137020a04]⟩,⟨2,0x1b09a3a770cb52f169a1344,0x1000120110100,[.raw 2 0x1fdf5df 10 0x138022404012c020304]⟩,⟨2,0x1b2a846652752047b292938,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0135012d06012c02]⟩,⟨2,0x1011bf99b505928020ccd18,0x1001010000211,[.raw 2 0x1f77ff5 24 0x14102012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0x15821e50ec8ebce8ffa46d4,0x100120111100,[.raw 2 0x37df55f 10 0x13e013c013506014002]⟩,⟨2,0x5f10bea0a29f0074b835d4,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013202]⟩,⟨2,0x1c093884a57d22c26a04190,0x110210001110,[.raw 2 0x35f7f57 28 0x13a0203043c405f372336232f552d012a01260a1d0a19181201b415]⟩,⟨2,0x4c0ab0a7b7b79dfd974d28,0x110012001111,[.raw 2 0x35f7f55 15 0x1310203040140013f013701320209]⟩,⟨2,0x23b5d721937db81155687bc,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020131020c04]⟩,⟨2,0x12f76c4c6d1d255df9b0160,0x1101002010011,[.raw 2 0x177fdf5 12 0x12f02013601350134020308]⟩,⟨2,0x3634ead3d44ec7b952cedc0,0x111001021011,[.raw 2 0x357df75 8 0x13d020138022404]⟩,⟨2,0x4b9ef94b0a5287222d1a38,0x1001001110021,[.raw 2 0x1f7d5fd 35 0x64400f375532412f552d042b1e24028e231e22221d221908130612028e1b013a020304]⟩,⟨2,0x19c015864d3b36066f2eea4,0x1000020100111,[.raw 2 0x1fff7d5 14 0x1410224022306013c0139013506]⟩,⟨2,0x15281c8fd96d487fc6bbe00,0x1010010100210,[.raw 2 0x1df77f7 27 0x13002240223060f41053e0a390a35053402210220021804120f13]⟩,⟨2,0xa3ae0ce9cc79cbcba2d80,0x1010010101210,[.raw 2 0x1df7777 35 0x130022402230203087341283f233e503946372d351e3101260c21042002170e126e19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1829.length) := [(0x25d5dfcb0fa095cdb7782b4,12,43),(0x111d7151df675dc6d59bbf8,13,13),(0x6c748f783bc0a6e9578a42c,13,64),(0x14a6256bf97a8d56c7bfa58,15,15),(0x1a4d0507777b67ecd1fa98,15,16),(0x9e419ef8def2d80005b90,15,43),(0x42a8cfcd1e542163718005c,15,62),(0xd360eac03499ac4981210,18,45),(0x6ff03e2bc0aba82f7b3a3c0,18,55),(0x795eb3a176b1f82672a6630,18,63),(0x234ccfe3c989edb456e898,22,25),(0x7e1c1a767af5c87a9f46e50,22,53),(0x6cf105fed322723d4678ed0,23,45),(0x39abd396ac2e45bd619c48,23,55),(0x37f0b5ede27908c673e4768,23,65),(0x935263ae6b452d6119bc840,24,60),(0x1567cc858cf37d1385781e4,24,65),(0x2c6d1435ef6ab9ddb3b7cb8,25,45),(0x82233df6eb44a7118678084,25,48),(0xaf7bc4a6eec2b2cd525f30,25,54),(0xfedbe6ad8e69ef117a8b0,25,56),(0x9bc71889d74acbe5b055030,26,36),(0x43b66e1a112edb435474b78,26,60),(0x13d35fc0a2ad1b94da75e90,27,36),(0x2907b9602f0e9c141edf1f0,28,36),(0x4e512c57c646e978580d9f4,28,53),(0x296845a3564cbc1e88597ec,28,55),(0x33c01674c6f9dffe82aa178,29,31),(0x28addb5204d9b9607c32a14,29,53),(0xb5a2a89518c057199d7d68,31,32),(0x2884c0a3843bc9c2689fa68,31,48),(0x2ba1c67240d85ef84921ec0,33,36),(0x263a3980fe4111e06b3b3c8,33,53),(0xd09252c6f8876a06bd5d61c,33,58),(0x3111ee1c0b191f074be0bb0,35,38),(0x19325543d0696ceafb85bc4,35,42),(0x4f8cd802cfb9cf1bba5d510,36,38),(0x11fbb60d88205f9ff7c88b4,36,41),(0xfc6996bf03901531375f54,36,42),(0x9c2f86057ce238043cb504,36,43),(0x1158e0601952eac5a081f5e,38,53),(0x1183ce19d107713667bd230,38,65),(0x122f7adf66d864d4e4b138,39,48),(0x71fc96098c575a12ab0a50,39,52),(0xa094d06377d01b8a34cd96,39,53),(0x1a1cd431ec96537a4d90da,39,55),(0xeffe3c07010bd53020ff94,39,65),(0x5adbb3d5fe967441649460,41,45),(0x707e3b814303001bf22e06,41,53),(0xe10d2727acb6803624a5c0,41,65),(0x7b49e09a859dd664bc7250,42,45),(0xc57f1cff41cbdcd2a8f82c,42,53),(0x17f377b31cafa2fdb1693be,42,65),(0x282dceeadb3fb5c017fc00,43,47),(0x72f3242b7ae53b10bc5790,43,48),(0xde9581f3b0c8b512fddb84,43,53),(0x155db498f88ac070503fab0,43,59),(0x458afd99e9a2ef9e13fa4c,43,60),(0x1457d780043192124b9673c,43,65),(0x108bdb28243572fe24577aae,47,47),(0x146f1ef386d23b83c409bfb,52,52),(0x15809d15706065f983fbe72,54,62),(0x19454dece89a98eda93c4e33,55,55),(0x9980bf11d157ac98e374373,59,59),(0x37f4e83e4e59235d799fbc9,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1829 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1829

namespace W113Vega13.C04.N1830
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1830
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1830.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x527c8da,0x2100100111100,[.raw 2 0x37df55f 6 0x13b02014002]⟩,⟨2,0xa6622e3,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13b02012c02]⟩,⟨2,0x22746a8,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013c0135012d06]⟩,⟨2,0x1f4bcf5,0x2100100110100,[.raw 2 0x37df5df 8 0x13f020140020304]⟩,⟨2,0x16dcbeb,0x1021011000011,[.raw 2 0x1f75ff5 10 0x140020141013e013006]⟩,⟨2,0x3c9df82,0x120100111100,[.raw 2 0x37df55f 10 0x141013e013006014002]⟩,⟨2,0x44efddf,0x1000120110100,[.raw 2 0x1fdf5df 10 0x138022404012c020304]⟩,⟨2,0x1b737e5,0x111001021011,[.raw 2 0x357df75 8 0x13d020138022404]⟩,⟨2,0x1bc64c8,0x110210000110,[.raw 2 0x35f7fd7 25 0x13a020a4014320f2d0a280221021d04170216021508123715]⟩,⟨2,0x26e01b5,0x1010010200110,[.raw 2 0x1df7fd7 29 0x13002240223060f3e14330a2c0a28021f041c021b021a021908123715]⟩,⟨2,0x2130af3,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1310222020c06013402]⟩,⟨2,0x5046291,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013402]⟩,⟨2,0x4611cb0,0x1110210001111,[.raw 2 0x15f7f55 12 0x13a020c0203020008013702]⟩,⟨2,0x59e4842,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,0x4349036,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13702013a020c0203020008]⟩,⟨2,0xf54239,0x1101210000,[.raw 2 0x3f5ddff 12 0x1370201310222020c020308]⟩,⟨2,0x247ee13,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020131020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1830.length) := [(74175,0,0),(0x241e1,0,1),(0x23c43,0,2),(0x23e65,0,3),(0x23d40,0,4),(0x23d85,0,5),(0x23dbf,0,6),(0x23f83,0,7),(0x23dc3,0,8),(0x23e05,0,9),(0x23fd5,0,10),(0x23ecb,0,11),(0x23fa3,0,12),(0x5ea0ea9,0,53),(0xd5543ab7,0,58),(74440,1,1),(0x238d6,1,2),(0x23e69,1,3),(0x23d51,1,4),(0x23eba,1,5),(0x23ef6,1,6),(0x23d26,1,7),(0x23ed2,1,8),(0x23efa,1,9),(0x23ee4,1,10),(0x23c44,1,11),(0x23c3e,1,12),(74258,2,2),(0x23e65,2,3),(0x23f55,2,4),(0x23d8e,2,5),(0x23d8e,2,6),(0x240ae,2,7),(0x23d3a,2,8),(0x23d26,2,9),(0x23ee6,2,10),(0x23f48,2,11),(0x23fda,2,12),(73520,3,3),(0x23e75,3,4),(0x23e7d,3,5),(0x23e71,3,6),(0x23e77,3,7),(0x23e6f,3,8),(0x23e82,3,9),(0x23e4b,3,10),(0x23e57,3,11),(0x23e8c,3,12),(0x4e7ee83c,3,15),(0x137b750b,3,30),(0x14c6b08c,3,31),(0x821f7ed,3,43),(0x6c5063ec,3,49),(0x26d15422,3,53),(0x58962ed5,3,54),(0x35a8791e,3,56),(0x82412ced,3,62),(73480,4,4),(0x23f25,4,5),(0x23ed9,4,6),(0x23e2f,4,7),(0x23f0b,4,8),(0x23ed5,4,9),(0x23d77,4,10),(0x23dd5,4,11),(0x23d21,4,12),(73509,5,5),(0x23e69,5,6),(0x23d1a,5,7),(0x23e43,5,8),(0x23e7e,5,9),(0x23e11,5,10),(0x24029,5,11),(0x23f36,5,12),(73539,6,6),(0x23d8e,6,7),(0x23e91,6,8),(0x23e96,6,9),(0x23e1f,6,10),(0x23f4b,6,11),(0x23e32,6,12),(73572,7,7),(0x23d40,7,8),(0x23d9c,7,9),(0x23e98,7,10),(0x23fac,7,11),(0x24350,7,12),(73504,8,8),(0x23e8a,8,9),(0x23e38,8,10),(0x24016,8,11),(0x23f5c,8,12),(73558,9,9),(0x23e6c,9,10),(0x23f46,9,11),(0x23e58,9,12),(73575,10,10),(0x23efa,10,11),(0x23e82,10,12),(73876,11,11),(0x232ea,11,12),(0xb3f94af,11,43),(0x72dadc9a,11,48),(74427,12,12),(0xcc646ba0,12,53),(0x50c8a12,15,35),(0xf1fbd91,16,62),(0x4d2b21,18,43),(0x49fb713f,18,45),(0xed13dca,20,35),(0x123c4083,26,34),(0x476100e,26,35),(0xfb68f5c,31,34),(0x40dc4424,32,34),(0x4e364c0,33,35),(0x1874803ac,34,45),(0x67151269,34,53),(0xdc2a0985,34,56),(0x646a59e,34,59),(0xf806b45,34,62),(0x1cc4a792,35,46),(0x680742d2,35,57),(0x5a7bd80c,36,48),(0x3c043751,36,51),(0x2a0c3a5d,36,52),(0xb9454e9a,36,53),(0x1c7b41da,36,55),(0xf4399486,36,56),(0x325954a2,36,57),(0xb048a94d,36,58),(0x631074d0,36,61),(0x1e36dcd7e,36,62),(0x816168,37,43),(0x877b681,43,48),(0x5ad5476,43,53),(0x24f0247,43,54),(0x96e3da,43,58),(0x645e6f6,43,59),(0x1ee89c,43,60),(0x2684e2ce,44,45),(0x15484c03,44,46),(0xdeac0139,44,48),(0x5b3282bc,45,53),(0x2a6c425f,45,58),(0x331e4a1,45,60),(0x8c82b0,46,53),(0x2c3fc3f5,47,62),(0x14d4486a,48,54),(0x5d11b1fb,48,60),(0x41d94d23,48,62),(0x22247248,53,54),(0x9ed6295,53,57),(0xd7aaf368,53,64),(0x350f29ff,54,58),(0x15a8cc38,58,64),(0x670785c3,58,65),(0x10f5fa546,62,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(40821,![2,5,-12,0,-8,15,8,12,15,8,0,-40,-35]),(0x77c9e,![31,-23,39,0,-8,-18,-15,20,-18,-15,9,28,40]),(0x51343b,![4,9,-9,0,-1,2,-1,5,2,-1,-5,-40,38]),(0x2aa4ef,![31,40,-35,0,-7,1,2,-2,2,3,7,0,-18]),(0x9d966b,![9,7,-3,0,-8,-4,-2,12,-2,1,7,-39,40]),(0xdfd34,![13,-13,40,0,-28,-4,-4,-9,-4,-3,-14,16,17]),(0x1cb6e7,![27,16,-18,0,10,-16,-16,20,-16,-18,23,40,29]),(0x729fe,![16,10,-3,0,-25,4,4,-7,4,6,19,19,-40])]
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
theorem conclusion : AffineWireTree.Solves t1830 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1830

namespace W113Vega13.C04.N1831
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1831
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1831.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,45598,0x1000120110100,[.raw 2 0x1fdf5df 10 0x138022404012c020304]⟩,⟨2,68018,0x200100111100,[.raw 2 0x3fdf55f 8 0x14002012c020c04]⟩,⟨2,0x1a2ca,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13b02012c02]⟩,⟨2,0x29952,0x100100111200,[.raw 2 0x37df57f 10 0x1400201320131012e06]⟩,⟨2,16347,0x100100211100,[.raw 2 0x37dfd5f 14 0x140020132012e012c022402230a]⟩,⟨2,18334,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013202]⟩,⟨2,75633,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013402]⟩,⟨2,0x18c1e,0x110210000110,[.raw 2 0x35f7fd7 15 0x13a0201360132012f01280203020b]⟩,⟨2,23684,0x1010010200110,[.raw 2 0x1df7fd7 29 0x13002240223060f3e14330a2c0a28021f041c021b021a021908123715]⟩,⟨2,96224,0x1112010000111,[.raw 2 0x15f7fd5 10 0x13b012e012c06013402]⟩,⟨2,5193,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13702013b012e012c020308]⟩,⟨2,37011,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13702013a0136012f040308]⟩,⟨2,545,0x1101210000,[.raw 2 0x3f5ddff 12 0x1370201310222020c020308]⟩,⟨2,47290,0x1102110000,[.raw 2 0x3f5f5ff 10 0x137020131020c020306]⟩,⟨2,7601,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013b02]⟩,⟨2,18890,0x2101111000,[.raw 2 0x3fdd57f 10 0x13402013b012e012c06]⟩,⟨2,10525,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020131020c04]⟩,⟨2,43973,0x1101211000,[.raw 2 0x3f5dd7f 10 0x1340201310222020c06]⟩,⟨2,12105,0x111001021011,[.raw 2 0x357df75 8 0x13d020138022404]⟩,⟨2,94093,0x1020010100110,[.raw 2 0x1ff77d7 10 0x1300224022306013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1831.length) := [(2894,0,0),(3981,0,1),(5048,0,2),(4515,0,3),(5085,0,4),(3319,0,5),(4317,0,6),(4389,0,7),(4047,0,8),(3947,0,9),(4286,0,10),(5485,0,11),(5226,0,12),(0x306928,0,36),(2058,1,1),(4427,1,2),(4546,1,3),(3394,1,4),(5338,1,5),(4518,1,6),(5032,1,7),(4865,1,8),(4807,1,9),(4777,1,10),(4076,1,11),(3967,1,12),(2533,2,2),(4564,2,3),(4431,2,4),(4071,2,5),(4203,2,6),(4593,2,7),(4182,2,8),(4136,2,9),(4660,2,10),(5335,2,11),(5030,2,12),(2167,3,3),(4469,3,4),(4364,3,5),(4362,3,6),(4360,3,7),(4345,3,8),(4335,3,9),(4382,3,10),(4361,3,11),(4367,3,12),(0x4f791,3,15),(0x8aa52,3,26),(0x23809,3,33),(15552,3,41),(55646,3,57),(0x16bfbc,3,58),(0x13b310,3,61),(1682,4,4),(5338,4,5),(4400,4,6),(4966,4,7),(4720,4,8),(4724,4,9),(4625,4,10),(4298,4,11),(4155,4,12),(0x4904cc,4,36),(1768,5,5),(4931,5,6),(3422,5,7),(4348,5,8),(4426,5,9),(3748,5,10),(4189,5,11),(4693,5,12),(2051,6,6),(4584,6,7),(4404,6,8),(4456,6,9),(4772,6,10),(4113,6,11),(4041,6,12),(1753,7,7),(4066,7,8),(4258,7,9),(4053,7,10),(4940,7,11),(5141,7,12),(2154,8,8),(4394,8,9),(4392,8,10),(4303,8,11),(4429,8,12),(2247,9,9),(4362,9,10),(4061,9,11),(4183,9,12),(1868,10,10),(4397,10,11),(4602,10,12),(2290,11,11),(4263,11,12),(0x3aff5,11,48),(0x11610f,11,53),(2033,12,12),(0x14e6d9,13,34),(0x8efc3,14,48),(10344,14,53),(4555,16,43),(0xf6e08,16,45),(0x4b61d,16,48),(0x91088,16,53),(47533,16,64),(8965,18,43),(0xa1c0f,18,45),(0x1b998,18,48),(0x24e2d,18,53),(93015,23,36),(0x2b4da,23,48),(0x22fc3,25,34),(11904,25,48),(0xdeab6,26,36),(0x560a1,26,48),(0x6cba5,29,64),(64483,31,48),(0x1b067,31,53),(25606,32,64),(0x4237a,33,44),(0x3b80e,34,45),(0x344a4f,34,48),(0x14ac9a,34,52),(0x3301f,34,61),(0x2d1532,34,64),(69961,35,43),(0x2f3da8,35,45),(0x18d9fd,35,60),(0x1d9467,36,54),(0xad6d7,36,57),(0x18eb5b,36,58),(0x972ba,36,60),(0x4ca8e,36,61),(8306,37,43),(926,39,43),(6665,43,53),(43044,43,54),(10047,43,58),(10956,43,64),(0x60921,44,45),(45714,44,47),(0xdffb8,44,49),(0x1efac,44,57),(0xf1ded,44,61),(0x17a74f,48,49),(0x5cd3c,52,54),(0x7e2bf,53,54),(0x7f868,53,59),(0x37cc4,54,60),(0x29fa4,58,58),(0x842d0,58,61),(0x7437a,61,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(983,![10,-17,20,0,-40,4,10,-15,5,9,-7,8,8]),(143,![13,18,4,0,18,-24,-9,-34,-21,-10,-1,40,40]),(168,![5,2,15,0,-33,6,10,7,5,5,-40,-4,0]),(1529,![40,-7,28,0,2,-19,-12,-2,-14,-14,1,32,22]),(2170,![21,-21,-1,0,-24,40,-21,24,2,2,25,-1,-12])]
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
theorem conclusion : AffineWireTree.Solves t1831 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1831

namespace W113Vega13.C04.N1832
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1832.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x41996,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13b02012c02]⟩,⟨2,12857,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013b02]⟩,⟨2,99246,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0135012d06012c02]⟩,⟨2,7558,0x2011011000011,[.raw 2 0x3d75ff5 8 0x13e020004013b02]⟩,⟨2,0x23505,0x1000120110100,[.raw 2 0x1fdf5df 10 0x138022404012c020304]⟩,⟨2,22000,0x111001021011,[.raw 2 0x357df75 8 0x13d020138022404]⟩,⟨2,0x2cec2,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013402]⟩,⟨2,2869,0x1110012001111,[.raw 2 0x15f7f55 10 0x131020c020306013702]⟩,⟨2,0x2361f,0x1112010000111,[.raw 2 0x15f7fd5 10 0x13b012e012c06013402]⟩,⟨2,57722,0x1101210000,[.raw 2 0x3f5ddff 12 0x1370201310222020c020308]⟩,⟨2,45642,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020131020c04]⟩,⟨2,9838,0x1012010001111,[.raw 2 0x1df7f55 12 0x12e020304013b0137012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1832.length) := [(5323,0,0),(10342,0,1),(11240,0,2),(10796,0,3),(10899,0,4),(10696,0,5),(10754,0,6),(10780,0,7),(10441,0,8),(10958,0,9),(10754,0,10),(11224,0,11),(10918,0,12),(5718,1,1),(9806,1,2),(10855,1,3),(11607,1,4),(10644,1,5),(10640,1,6),(10476,1,7),(10831,1,8),(10798,1,9),(10376,1,10),(11456,1,11),(11134,1,12),(5830,2,2),(10903,2,3),(10211,2,4),(10987,2,5),(10929,2,6),(11432,2,7),(10733,2,8),(10750,2,9),(11430,2,10),(10060,2,11),(10564,2,12),(5406,3,3),(10746,3,4),(10765,3,5),(10785,3,6),(10811,3,7),(10740,3,8),(10792,3,9),(0x1036af,3,10),(10814,3,11),(10843,3,12),(0xb38ff,3,16),(0x44e21,3,21),(68190,3,30),(0x28ce8,3,43),(0x29b9bc,3,48),(0xdc6db,3,49),(0x8a079,3,53),(0xdb7b7,3,54),(0x3408a1,3,62),(5722,4,4),(10531,4,5),(10516,4,6),(10807,4,7),(10554,4,8),(10448,4,9),(10679,4,10),(11317,4,11),(11235,4,12),(0x50f383,4,34),(0x2888b1,4,36),(5471,5,5),(10931,5,6),(10526,5,7),(10737,5,8),(11018,5,9),(10665,5,10),(11115,5,11),(10543,5,12),(5476,6,6),(10518,6,7),(10729,6,8),(11024,6,9),(10683,6,10),(11113,6,11),(10508,6,12),(5516,7,7),(10645,7,8),(10714,7,9),(10846,7,10),(10798,7,11),(11354,7,12),(5608,8,8),(11081,8,9),(10610,8,10),(10575,8,11),(10840,8,12),(5396,9,9),(10853,9,10),(10374,9,11),(10424,9,12),(5365,10,10),(10938,10,11),(11112,10,12),(0x597c71,10,36),(5197,11,11),(10178,11,12),(0x2e1f5,11,43),(0x641024,11,45),(0xaa519,11,48),(0x3822e2,11,53),(5592,12,12),(0xbed36,12,35),(0x249dd5,12,45),(0x20165,15,45),(60189,16,35),(0xd54f9,18,35),(13009,18,43),(75707,18,45),(0x218e2,18,53),(91088,20,35),(0x42739,22,35),(8495,24,43),(0x2572b,25,34),(0x6c0bc,32,34),(290,32,43),(0x25638,34,38),(0x2d83fc,34,45),(0xf3f8b,34,49),(0x15d059,34,56),(928,35,38),(1390,35,41),(0xe9c1a,35,45),(0x2e8ca3,35,46),(0x8b502,35,57),(0xf5eb2,35,59),(0x8a068,35,60),(0x216122,36,40),(0x22ff9e,36,49),(0xf0f46,36,52),(0x3c142a,36,56),(0x72cb4,36,57),(0x8d514,36,61),(3253,43,43),(27446,43,48),(49738,43,53),(0x269ae,43,54),(6802,43,57),(76716,43,59),(0x27b2ef,44,48),(83243,45,54),(0x11cf5f,45,59),(0x2a2a53,45,60),(0x3b09dc,45,62),(0xd160d,47,48),(87055,48,62),(28123,49,62),(0x27e3a,53,54),(0x8397e,53,57),(0x15bc1e,53,59),(0x369367,53,62),(0x1a80e6,54,58),(0x5211f,54,59),(0x360dab,56,62),(89953,58,59),(0x2173c,58,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16871,![0,2,-2,0,4,-1,-1,2,-1,-1,0,-1,0]),(24991,![0,2,-2,0,4,-1,-1,-1,-1,-2,2,1,1]),(888,![1,-17,25,0,-1,-14,-14,1,-14,2,-7,40,34]),(2997,![40,6,5,0,-12,-1,-1,19,-1,-24,17,-8,11]),(2225,![5,-18,12,0,25,11,11,-25,11,-22,-34,-40,39]),(583,![6,29,-18,0,40,-20,-20,8,-19,-21,-4,31,39]),(3460,![18,-31,40,0,-11,-9,-9,21,-13,-7,13,5,24]),(1125,![18,-3,7,0,2,16,16,-15,-34,-2,0,40,-30])]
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
theorem conclusion : AffineWireTree.Solves t1832 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1832

namespace W113Vega13.C04.N1834
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1834
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1834.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x12b46e48d56002946c487fe,0x11011000021,[.raw 2 0x3d75ffd 29 0x13b0214341433372f142d022b1e241e220221021a12100e0f14034b19]⟩,⟨2,0xabccd74229fe0ed309906,0x11021001011,[.raw 2 0x3d7df75 12 0x13b02030401380224020b06]⟩,⟨2,0x12c2d3b154beddbb5ab804,0x111021001011,[.raw 2 0x357df75 10 0x12c0203040138022404]⟩,⟨2,0x50265ca908dc11b039c38a,0x1000120110100,[.raw 2 0x1fdf5df 10 0x138022404012c020304]⟩,⟨2,0xc8398ab007324e68de4478,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020306012c02]⟩,⟨2,0xd4a0ef65cd1415dac170cc,0x1101001010021,[.raw 2 0x177ddfd 29 0x12f02283b0a34012b282428220620021f061802160810040f1e032d19]⟩,⟨2,0x6575f937266829311ce838,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12e02013302]⟩,⟨2,0x3abdeafce65199d6666ba,0x1012010001111,[.raw 2 0x1df7f55 10 0x12e0203040137020b04]⟩,⟨2,0x59fd3b084c6e52f471402,0x1112010001111,[.raw 2 0x15f7f55 10 0x12e020b020306013702]⟩,⟨2,0xecec6a407919fc180af42,0x110110200110,[.raw 2 0x35d7fd7 31 0x32377d35012b0129642402de220a1f0a1d1e1b0a181e100a0f01e119013a02]⟩,⟨2,0x4e75d0713a9628954e6da0,0x2110110000110,[.raw 2 0x35d7fd7 10 0x1300224020b06013a02]⟩,⟨2,0x6190de71c1a5be33f227b8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013202]⟩,⟨2,0x5756477c073959a35a48e,0x110012001111,[.raw 2 0x35f7f55 10 0x1310203040137020c04]⟩,⟨2,0x2c095da57fb1d6b76dc8b8,0x1100102110100,[.raw 2 0x17df5df 27 0x538053714350a30052f0a2d14240a22022008120f15013b020304]⟩,⟨2,0xfe14b726b999a96265716,0x1010010201111,[.raw 2 0x1df7f55 14 0x12e022402230203080137020b04]⟩,⟨2,0x555e1eab72076282b16332,0x110011000211,[.raw 2 0x35f5ff5 10 0x1310201330130012d06]⟩,⟨2,0x80d87cc4e493309c1159b0,0x1102110000,[.raw 2 0x3f5f5ff 10 0x137020131020c020306]⟩,⟨2,0x146ccbe3e19d425874dc3c,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020131020c04]⟩,⟨2,0x29b58f6a8eff11030945cc,0x1101211000,[.raw 2 0x3f5dd7f 10 0x1340201310222020c06]⟩,⟨2,0x275c9ed212d96542804d86,0x1101001011021,[.raw 2 0x177dd7d 34 0x12f020304693b4b37193605350530042b4624782202200a1f021814101c0f01871b]⟩,⟨2,0x1aa47aae0063b46c22afbc,0x110012001110,[.raw 2 0x35f7f57 30 0x135020304323a64377d363232642f192d012b012a141d14170a1201fa17]⟩,⟨2,0xbadc8fe99606f86b35978,0x1101211001,[.raw 2 0x3f5dd7d 10 0x1280201350222020c06]⟩,⟨2,0x698fb527d841ba0e5bdc0,0x101101211001,[.raw 2 0x375dd7d 12 0x128020b0401300224022306]⟩,⟨2,0x67eb88ed3da49003f89654,0x1011010000210,[.raw 2 0x1d77ff7 10 0x1300201330131012d06]⟩,⟨2,0xdb439deb2922330ca09a,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12e0201350133012d06]⟩,⟨2,0x199423371bf01122cd7282,0x1100100111102,[.raw 2 0x17df55f 8 0x12d020b04013b02]⟩,⟨2,0xadecce4d2d467f5ff7f004,0x1101002010011,[.raw 2 0x177fdf5 12 0x12f02013601350134020308]⟩,⟨2,0x5f5b5df5d8dfeaa78bbc5e,0x1020010100110,[.raw 2 0x1ff77d7 10 0x1300224022306013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1834.length) := [(0x51585507008d7681268eb0,13,13),(0x1e7b8733f0d27009dc8502,13,45),(0x1cddd76d325c08c75fa5102,13,47),(0x5e3b0c0ba23d49b62d5178,13,58),(0x9063c9acd3e9ebc87162b8,15,15),(0xab1729d8cfd1de41d19a6,16,43),(0x14b111e3905abdf7a80254,16,53),(0xb0f5a224f4812feac1160,17,43),(0x43a27034f3696f6bb1131a,18,43),(0x31f3ae904d2efc98cd00378,18,52),(0x1715140075741114fbaf7a8,18,55),(0x3f60936a192af426443d5a,19,45),(0xd4728461681cd935514292,20,45),(0x2504c3017e47c3db8d1af0,21,59),(0xc6c367e94b065ec4eb564,22,24),(0x3eee09bde5e74023de1a488,23,34),(0x12edc64e5bf15c13b4024,23,45),(0x171599bf5c3af776645d90,24,24),(0x49deb8cac0bcb17adac50,24,43),(0x20d749404d163f3a7fdefb6,24,48),(0x1e16ba2c7efdee5a09f68a8,25,48),(0x39b6005e66936aa7fae9e8,25,57),(0x112d21bbff0dfbbde05150a,26,45),(0x147215da39fba2e96d8c8c,26,46),(0x19eeb7893975ba88e697b7c,27,34),(0x15a80d97ecc7fc1baa0e04,28,31),(0x12f1d8c2200337680304104,28,36),(0x35619379431c4c9ac22d850,28,53),(0x5a78d151804c11f09d14a0c,29,36),(0x2087a8a003b30308d3d97f2,29,53),(0x3b3eea337bba1e34fc2b440,30,34),(0xaff28390acd7c3711729b8,31,31),(0x3ac65d943dd8b20060276c,31,34),(0x72ef2b8dbb11f984b81242,31,49),(0x79d4e9345365fa03d04454,32,36),(0xc44504b6376fed4486b17a,32,53),(0x1c122f9400a5911973112e6,33,45),(0xd20955d20c0bdc6d1260a,34,38),(0x128d3ba140a8c89c8681c8,34,39),(0x61dba1e227be7db7710638,34,41),(0x64f4f78c5d8d957b548f56,34,42),(0x94528c45e18176978cfefe,36,38),(0xefc11332d3ec62cca8f7a,36,42),(0x454e68c1d51aa2a6add832,36,43),(0x1d9d41a2ebea744f549370,38,45),(0x2a033bf9273569c290e256,38,59),(0x2fdd23647f55708a8274c,39,43),(0x348c828e3982de5de1cf2,39,53),(0x2c041d5b3cb8a8aca9c88b,39,59),(0x8ec247f18d683f46986a74,41,45),(0x10c37ae4345b8c1ccd7010,41,47),(0x17d5d637295daa6d23106a,42,45),(0x42df6a3e6bd9da7dcaf20c,42,53),(0x2363bb3b14cc1aaa42d119,42,59),(0x8ba5575a7bdafe4d855b,43,43),(0x5c0852b2ce8a2da087e98f,43,48),(0x65a0c5af5245ff2a935acf,43,53),(0x2bf6b18334041fea15472d,43,54),(0x224ec3c126785a576bba3ae,45,45),(0x128b6c854a49fea2782890,46,46),(0x3b102376126298f6fc14d21,47,58),(0xb20e4b43574cb215d15ca8,51,51),(0x3e35c5eb875584476092d5f,55,55),(0x519f9e017f8af0e685616b4,59,59)]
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
theorem conclusion : AffineWireTree.Solves t1834 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1834

namespace W113Vega13.C04.N1835
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1835
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1835.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x23d0b0e,0x111021001011,[.raw 2 0x357df75 10 0x12c0203040138022404]⟩,⟨2,0xf1e599,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013b02]⟩,⟨2,0x14c9cee,0x2011011000011,[.raw 2 0x3d75ff5 12 0x13a0130012c022408013b02]⟩,⟨2,0x4f77164,0x1000120110100,[.raw 2 0x1fdf5df 10 0x138022404012c020304]⟩,⟨2,0x8d703e0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020306012c02]⟩,⟨2,0xda4f6c2,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13b02012c02]⟩,⟨2,0x79c2efd,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013402]⟩,⟨2,0xe30a61,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12e0224020b06013402]⟩,⟨2,0xc3524f,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1300224020b06012802]⟩,⟨2,0x115e834,0x110112000110,[.raw 2 0x35d7fd7 28 0x1e135022b02290327022602ac24141f1e1d1e1b1e1802de15013a02]⟩,⟨2,0x1d745c0,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13002240223060128020b04]⟩,⟨2,0x8ff8d56,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,0x1caa3fe,0x1101210000,[.raw 2 0x3f5ddff 12 0x1370201310222020c020308]⟩,⟨2,0x427825d,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020131020c04]⟩,⟨2,0x8a6312,0x101101211001,[.raw 2 0x375dd7d 12 0x128020b0401300224022306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1835.length) := [(0xbde79,0,0),(0x17b721,0,1),(0x17baaa,0,2),(0x17b994,0,3),(0x17b970,0,4),(0x17b83f,0,5),(0x17b818,0,6),(0x17bb23,0,7),(0x17b7e7,0,8),(0x17b9d4,0,9),(0x17bafc,0,10),(0x17b9d3,0,11),(0x17bdb0,0,12),(0x5f20ef5c,0,58),(0xbdbb8,1,1),(0x17bbd3,1,2),(0x17ba0f,1,3),(0x17b6a5,1,4),(0x17ba1e,1,5),(0x17ba44,1,6),(0x17b936,1,7),(0x17b9fd,1,8),(0x17bb0f,1,9),(0x17b973,1,10),(0x17b9d8,1,11),(0x17ba91,1,12),(0xbdbe5,2,2),(0x17ba35,2,3),(0x17b88e,2,4),(0x17b9d8,2,5),(0x17ba08,2,6),(0x17ba35,2,7),(0x17ba07,2,8),(0x17b91f,2,9),(0x17ba38,2,10),(0x17ba07,2,11),(0x17ba02,2,12),(0xbdc94,3,3),(0x17b9a1,3,4),(0x17b92d,3,5),(0x17b923,3,6),(0x1297aca,3,7),(0x17b913,3,8),(0x17b931,3,9),(0x17b94b,3,10),(0x17b90e,3,11),(0x17b92f,3,12),(0x35e14003,3,15),(0x17d597d8,3,21),(0x16d98cb6,3,22),(0x60bc80,3,38),(0x88bb741b,3,53),(0x4c420f7f,3,54),(0xbdb90,4,4),(0x17bbca,4,5),(0x17bbb9,4,6),(0x17b87f,4,7),(0x17bbe8,4,8),(0x17ba6d,4,9),(0x17b8f4,4,10),(0x17b8d9,4,11),(0x17b60c,4,12),(0xbdc41,5,5),(0x17b863,5,6),(0x17b90a,5,7),(0x17b89c,5,8),(0x17b93c,5,9),(0x17b8e4,5,10),(0x17ba90,5,11),(0x17b992,5,12),(0xbdc28,6,6),(0x17b90a,6,7),(0x17b882,6,8),(0x17b920,6,9),(0x17b8ca,6,10),(0x17ba73,6,11),(0x17b981,6,12),(0xbdd1b,7,7),(0x17b8fa,7,8),(0x17b95c,7,9),(0x17ba1f,7,10),(0x17b86a,7,11),(0x17bb0d,7,12),(0x911c1075,7,48),(0xbdc3b,8,8),(0x17b90f,8,9),(0x17b8c6,8,10),(0x17ba5c,8,11),(0x17b9ac,8,12),(0xbdc2c,9,9),(0x17b946,9,10),(0x17b94d,9,11),(0x17b953,9,12),(0xbdcf2,10,10),(0x17b8c1,10,11),(0x17bb5e,10,12),(0xbdbef,11,11),(0x17b5eb,11,12),(0xc7918098,11,53),(0xbdd06,12,12),(0x87d8c2dc,12,53),(0x46594ec4,15,34),(0xc4b03e,16,43),(0x332ba569,16,45),(0xf589ef,18,35),(0x10b004f,18,43),(0x12894b8f,18,45),(0x122e0829,18,53),(0x3002f4b,23,34),(0x10193925,24,34),(0x45848421,24,36),(0xc49e9,24,43),(0x1c400aac,24,58),(0x9cfb6d,25,57),(0x16f289f,26,34),(0x2d6d26da,27,34),(0xc2e9ab2,31,48),(0x15bf6c74,33,34),(0x4a2cd697,34,36),(0x200fefdf,34,40),(0x2c70386,34,41),(0x35a202eb,34,54),(0x877aef4e,34,56),(0x76988616,34,57),(0x425478f,35,43),(0x32735bc3,35,45),(0x1e774557,35,54),(0x758f2df,35,57),(0x9e1268fe,35,59),(0x7e8ace25,36,36),(0xeb45be,36,43),(0x2b0eeeaa9,36,45),(0x5af90cb1,36,52),(0x1c7b5a6fb,36,53),(0xd42f2e8,36,55),(0x1e4536dec,36,56),(0x119fb4005,36,57),(0xc52c79,37,43),(0x17679e,39,43),(0x394caca,43,48),(0x2e18c80,43,53),(0xe56b35,43,54),(0x4404204,43,59),(0xa6423982,44,45),(0x276594ac,44,49),(0xaebf8ecd,44,53),(0x51b81c4a,45,47),(0x52f2530a,45,48),(0x6bdacf4e,48,49),(0x33291af4,48,53),(0x7f7ec17,48,54),(0xa71d5319,48,56),(0x16cffaed,48,59),(0x5829bca4,53,54),(0x33d206b8,53,57),(0x7d3c7c9b,56,58),(0x1b9d1ee1,58,58),(0x21079161,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4ddbf,![12,-28,25,0,-40,11,11,-6,11,15,1,-10,-15]),(0xf718f,![6,35,-40,0,-13,23,23,4,23,-17,3,-38,-34]),(0xa78b3,![29,12,0,0,-21,-9,-9,25,-9,-3,23,-24,40]),(50635,![33,-23,32,0,-40,-3,-3,-5,-4,-3,-8,37,30]),(0x348fac5,![1,2,-2,0,2,1,1,0,-3,-3,1,0,4]),(0xc00e4,![40,39,-28,0,-14,-12,-12,8,8,7,13,14,-16]),(0xe00ce,![40,-28,39,0,-27,-9,-9,-2,-10,8,1,25,23]),(0x86580f3,![1,2,-1,0,1,-1,-1,1,-1,-2,1,0,4])]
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
theorem conclusion : AffineWireTree.Solves t1835 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1835

namespace W113Vega13.C04.N1836
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1836
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1836.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x7becf794e1713f6d04,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201330130012d06]⟩,⟨2,0x319075e552bd1b4a38,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013402]⟩,⟨2,0xc4f0579410a39bec0,0x1110012001111,[.raw 2 0x15f7f55 10 0x131020c020306013702]⟩,⟨2,0x246f1ef391da1b683a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013202]⟩,⟨2,0x124f1045c633f40c68,0x1110210001110,[.raw 2 0x15f7f57 16 0x1300224020b0203080137012d012c06]⟩,⟨2,0xcd420c377b4887cdc,0x1110210001111,[.raw 2 0x15f7f55 14 0x1380130012d020b02070a013702]⟩,⟨2,0x3965d4667e622d0fc4,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1330130012d06012c02]⟩,⟨2,0x11bfa627e77da9f4,0x1010010201110,[.raw 2 0x1df7f57 18 0x130022402230203080137012d012c020b08]⟩,⟨2,0x1384fba272c60f4f26,0x1110010201111,[.raw 2 0x15f7f55 12 0x1310222020c020308013702]⟩,⟨2,0x13b6335f8387bcf2d2,0x1000100111120,[.raw 2 0x1fdf55f 31 0x5380f3405320f300f2f0a2d012b28240a2314220219060f1e031e1b012c02]⟩,⟨2,0x13ec591a274a36ff0c,0x110201001011,[.raw 2 0x35fdf75 30 0x138023237323619351931322f012b012932220a1d46180a0f0a0e019619]⟩,⟨2,0x18122e7ffecc19dc56,0x110101001021,[.raw 2 0x35ddf7d 21 0x138020d2b0729012602ac230a1a78183c0d02c50f]⟩,⟨2,0x303583cbd546aac59e,0x1001010110120,[.raw 2 0x1f775df 21 0xd2b0729012602ac230a1a78183c0d02c50f013802]⟩,⟨2,0x268aabcc84f6a6ba9c,0x1101001010021,[.raw 2 0x177ddfd 18 0x12f020138013501340130012d022202070e]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1836.length) := [(0x157bf8b5fdcd448a6c,4,15),(0x5ec3b09218495abd80,7,54),(0x19ea713883d9b312f2,11,43),(0x663da657320642e238,13,13),(0x1304f96cf68e0b11a40,13,35),(0x131c138d542ab2d47f0,13,44),(0x48a7929baf56c414bc,13,45),(0xa47c7ac8afca9c5e58,13,56),(0xfa4a6a4c5b962d6390,14,35),(0x57eb9af1941fac4f1c,14,48),(0x22abc93ae87b1f6518,14,53),(0x1f8bb741cc0e8bcdf8,15,26),(0xe0d898b2166804988,15,34),(0x1ef7d1ebce5d9dbc8c,15,35),(0x180e87a6ba9f4f8e2,15,43),(0xa5a8529eecefe918dc,15,45),(0x1dd22d5badcc2a9638,15,49),(0x59678fe2a5b8e09994,15,53),(0xe88591ab429ce650c,15,56),(0x10b80609c7cba8df660,16,35),(0x767eeddbe47e6ffbfe,16,48),(0x8cf5f4ff47313fb048,17,35),(0xd49dc0948665af5bd2,17,56),(0x14e83f6f93078e56b4,18,43),(0xf4f3f6e84824af539a,18,53),(0x2a4c56b6e61d071598,18,55),(0x620762f64ea42f624a,18,56),(0x2fa56b54cdb1eeaf0c,19,35),(0x83fc68499ad768f8b8,22,36),(0x13852e8b0b295e2885e,23,45),(0x153194a8a494bb8f3ae,24,45),(0x21950c4703631c55118,24,48),(0x7b2b67e043266836ae,24,52),(0xb8f5fcd907101c2dec,25,34),(0x3bc974c35c46357ade,25,45),(0x1a5af7c6b2cb396c396,25,48),(0x13041b8b41642c5890,26,34),(0x1f5389406bba1cc1cb8,26,35),(0x1f14cbe7f4f26e6e608,26,36),(0x1fde66abbeba0f407c,26,48),(0x2b738c4a1a5680d85c,26,56),(0x8f94ff41ec840731a0,27,35),(0xa6cbe2ba2bac7d6198,27,56),(0x11f77204ba72eb32cc4,28,35),(0x1122665460ac1a2997c,29,34),(0x5a8b7afa85ead13000,29,53),(0x1481d5aacbc51b0ee80,31,34),(0xac5580e2e1d3c1f0f0,31,36),(0x475eddec5f5bb7b24c,31,45),(0x22c5d169eb1615a5da4,31,48),(0xd1303a96d4f60f8e0a,31,56),(0x2ba23f6fa088c06c96,32,47),(0xb0fe644942a3fce4c6,32,53),(0xca8a6e2242d425ea5c,33,34),(0x139554e6172d8c977c0,33,36),(0x2b738c4a1a5680d85c,33,56),(0x40627a84b7856c8692,34,49),(0x228f2e9d812ecf44398,34,54),(0x5232cfa7379b8bf48,35,42),(0xcbd83c2ac2233cd68,35,43),(0x7355a4a2386a59f4a4,36,40),(0x13f20b38af2d159efda,36,54),(0x154f122c6ae9260d7,38,45),(0x7134b22ff3ef0ea4f,38,56),(0x19a4bc68fc3b38b7dc,39,45),(0x110a2c89b23d174a88,43,45),(0xa402f67a0d75e18bc,43,47),(0x1f8cecece1483fcbb3,43,48),(0x3c93b2246140a77bf8,43,53),(0x44e491e4161406ef5fe,45,47),(0x8ff2f8b6e0a6e92f96,47,47),(0x8f151d19edd946632c,47,48),(0xbacadb30d5fb226ddf,47,55),(0x923dfd2ca0404fa9a4,48,53),(0x19060dd762ff965b219,49,54),(0xbcf63b8015cab2ad55,51,55),(0x13695d1815586dfd508,53,54),(0x1c9a0d98ff9bfc23ad8,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1836 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1836

namespace W113Vega13.C04.N1837
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1837
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1837.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,69224,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013202]⟩,⟨2,0x42645,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13702013402]⟩,⟨2,0x25407,0x1110012000111,[.raw 2 0x15f7fd5 17 0x1370136013501320131012f020d013402]⟩,⟨2,0x19e8e,0x1110010001121,[.raw 2 0x15f7f5d 11 0x137021934012b01291907]⟩,⟨2,55032,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,5236,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12e02013302]⟩,⟨2,0x18fc6,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13002240223060128020b04]⟩,⟨2,31616,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201330130012d06]⟩,⟨2,25087,0x111012000011,[.raw 2 0x3577ff5 10 0x12c0201350132012d06]⟩,⟨2,0x287c6,0x1000100111120,[.raw 2 0x1fdf55f 30 0x463778341e323230322f232d042b01be2432235a220e0f080d7319012c02]⟩,⟨2,14984,0x1101001010021,[.raw 2 0x177ddfd 18 0x12f0201370135013401300128022402220e]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1837.length) := [(7899,0,0),(14724,0,1),(14448,0,2),(14425,0,3),(14563,0,4),(15589,0,5),(14982,0,6),(15766,0,7),(15105,0,8),(15079,0,9),(15599,0,10),(15111,0,11),(14760,0,12),(66477,0,13),(0xb4bd7,0,47),(7600,1,1),(15197,1,2),(15320,1,3),(15289,1,4),(14831,1,5),(14783,1,6),(14282,1,7),(15180,1,8),(15203,1,9),(14905,1,10),(15307,1,11),(14922,1,12),(7730,2,2),(15578,2,3),(15438,2,4),(14611,2,5),(15164,2,6),(14496,2,7),(14998,2,8),(15000,2,9),(14470,2,10),(14980,2,11),(15357,2,12),(7726,3,3),(15348,3,4),(14606,3,5),(15192,3,6),(14680,3,7),(14894,3,8),(14883,3,9),(14536,3,10),(14794,3,11),(15327,3,12),(0xd6443,3,15),(0x5087b8,3,45),(0x12aca9,3,48),(0x1f9919,3,53),(7648,4,4),(14679,4,5),(15094,4,6),(14695,4,7),(14923,4,8),(14941,4,9),(14690,4,10),(14896,4,11),(15221,4,12),(0x5c480,4,29),(0x229da5,4,36),(0x368ba4,4,44),(0x17b73d,4,48),(0x1080b5,4,52),(7730,5,5),(14941,5,6),(15508,5,7),(15117,5,8),(15068,5,9),(15471,5,10),(15090,5,11),(14795,5,12),(7932,6,6),(15850,6,7),(14705,6,8),(14675,6,9),(14509,6,10),(14406,6,11),(15680,6,12),(8315,7,7),(14815,7,8),(14747,7,9),(14991,7,10),(14477,7,11),(15573,7,12),(0xa2655,7,29),(0x243c2c,7,35),(0x858582,7,36),(0xc7e64e,7,48),(7565,8,8),(15114,8,9),(15301,8,10),(15215,8,11),(14719,8,12),(7571,9,9),(15332,9,10),(15252,9,11),(14713,9,12),(7897,10,10),(15552,10,11),(14413,10,12),(0x2e7863,10,34),(0xd186e,10,55),(7749,11,11),(14429,11,12),(7856,12,12),(0x2b49e,12,43),(0x9baa7,13,45),(19073,15,43),(0x9916e,15,45),(0x7cfd2,15,52),(83863,18,43),(0x1fd9c,18,53),(20727,22,55),(0x202b4,24,32),(0x1d62cf,24,35),(0x684af,24,45),(0x6a578,24,52),(69632,25,25),(0xb9ee2,25,35),(0x18f1f,25,48),(0x1f0e66,26,36),(0x346f0,26,48),(0xb1cae,26,55),(0x7c60d,28,34),(0x87f95,28,53),(0x1aa1f,28,55),(0x10c2a9,29,34),(58087,29,44),(0xee760,29,53),(0xf8193,32,34),(0x2e775,32,52),(0xff631,32,53),(0x47412,33,52),(13222,33,55),(17142,34,34),(0x2b018,34,43),(0x66cfc1,34,45),(0x1d32f2,34,49),(0x25228,34,54),(0x8c67d,34,55),(20492,35,43),(0x21bcd1,35,44),(0x1e6b13,35,53),(0x14e724,35,55),(0x4111ef,36,36),(0xe921b,36,40),(31424,36,43),(0x5f0fa3,36,45),(0x30d180,36,46),(0x25c825,36,49),(0x2fab13,36,53),(0x34b5d,43,48),(0x30f66,43,53),(0x2b858b,45,47),(0x1860c0,45,48),(0x280894,45,52),(0x1f5de8,45,53),(0xd3699,46,48),(0x2e81d,47,47),(0xb4ef3,48,49),(0xba07a,48,52),(0xbc81c,48,53),(0x239cd5,49,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(62921,![1,1,-1,0,4,-1,-1,1,-1,-1,2,-1,-1]),(98189,![1,-2,-1,0,0,1,3,4,-1,-1,-1,-2,2]),(794,![10,-17,-6,-1,-3,6,30,40,-9,-11,-13,-21,22]),(462,![40,-14,-34,-31,-23,30,-15,21,10,9,36,15,-24]),(26002,![2,3,0,-3,1,4,-1,-2,-3,-3,-3,0,1])]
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
theorem conclusion : AffineWireTree.Solves t1837 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1837

namespace W113Vega13.C04.N1839
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1839
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1839.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xcd31108dbe6a31c4b87f02,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013202]⟩,⟨2,0x40db3d65bd4d02d5d9836,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013402]⟩,⟨2,0x268b05cf24e0596eb5a358,0x1110010002111,[.raw 2 0x15f7fd5 8 0x137020c04013402]⟩,⟨2,0x69201328135c6d0f1cce50,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12e02013302]⟩,⟨2,0x3ff787bab7bc254785dfe,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1300224020b06012802]⟩,⟨2,0x1f01427225eabb6c42fd9e,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12e0201350133012d06]⟩,⟨2,0xb3b543794d77bfe7a9afbe,0x1002100111100,[.raw 2 0x1fdf55f 29 0xa37053619344630232d012b0a241e220c20041d10181a125a19012c02]⟩,⟨2,0x3c615d4011d3e7230022f8,0x110010001121,[.raw 2 0x35f7f5d 11 0x137021932012b01291907]⟩,⟨2,0x391747f5ddc2969ac02646,0x1010010200110,[.raw 2 0x1df7fd7 25 0x130022402230605370a330a310a280a22021d021806121911]⟩,⟨2,0x2fec3f3887680d8621b1b6,0x1011010000120,[.raw 2 0x1d77fdf 27 0x1300214370f36012b46240a220220021e0a1c0c190a1202102817]⟩,⟨2,0x36895a71fae6a21a68da42,0x110011000210,[.raw 2 0x35f5ff7 23 0x13502142e1e2d012b021d0a1c0c1802160a12020e3713]⟩,⟨2,0xf9647f7e4abb4724a2b84,0x100101111200,[.raw 2 0x37dd57f 10 0x1350133012d06012e02]⟩,⟨2,0xb7a90d3d4233a99d1e4070,0x1101001010021,[.raw 2 0x177ddfd 32 0x12f026937373501a0345030012b022902c0246e220a200a1e0a182a1601b919]⟩,⟨2,0x5304c6384f96ef537d5d0a,0x1010010100120,[.raw 2 0x1df77df 34 0x13002240223065a375a360a2c052b28240e1f401d12182e17041436120a1001d719]⟩,⟨2,0xcaf659b924457fa28d9ae,0x1000100211101,[.raw 2 0x1fdfd5d 30 0x12d0219366435643419307d2c0329022719250196230196220a1001e117]⟩,⟨2,0x12d9c3930e33b96fd547b2,0x110011000120,[.raw 2 0x35f5fdf 29 0x1350214360f30052e0a2d052832241e22041d02190217061606121919]⟩,⟨2,0xb2e8c0a50adb81d479016,0x1100100011120,[.raw 2 0x17dfd5f 22 0x1360130012d0224020b0a0130012c0128022402230a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1839.length) := [(0x1500589bac63b4d396cec6,0,41),(0xa9b908a81a3c62a2e87d34,10,23),(0x4a1e9e1795b2cd96a6ba60,10,24),(0x7b71919d58ad775860b2f0,12,43),(0x743dd563cae4970329e714,13,13),(0x66478da53289528e436e08,13,25),(0x7b081cd56fa7ca6f412104,13,55),(0x225ae7e8face446f7f40c78,14,34),(0x355fa3c5fa40cb0e1da19c,15,29),(0x2fe4bec789835750e99e50,15,33),(0x533c6715aee5d48d0a3784,15,45),(0xfc29e1296d6324f2d3d75e,15,54),(0x79233fa38b7748c24b2b74,15,55),(0x71f7449a5381bc1040202,16,43),(0x2afb7b1ddcbbf377581b3b2,16,45),(0xa12054d195f62ba8a4ca70,18,18),(0x202dc0bf4f76acefa4d802,18,43),(0x1903639f38f53788e92645c,18,54),(0x8330b785a541dff9fa2de4,19,45),(0x1406fa9c9126258e78fe1ec,21,55),(0x3447a6ec5fb6d26ade99e8,22,24),(0x477abd4313d7bb36fe6858,22,25),(0x1392e6441547cd8951883d0,22,55),(0x27f5678dc36800f3717154,23,48),(0x7ba953c0e9424a4b7c1136,23,52),(0x1fe81c962a4c02685eb168,24,32),(0x1613091b87fd104a6881250,24,45),(0x1e413c283f104f23e9dbb4,25,25),(0xfcf161492c0fd8af99b6c,25,29),(0x4644873da1c260448c384,25,41),(0x3b8f729391bb0ed373307b4,26,36),(0x55c4f39ce165e98908d31e,26,45),(0x21ec2167e5493b230f4ad8e,26,48),(0x36216591c2d8cf205a939c0,27,36),(0x21311106534d230ce2053f4,27,48),(0x205264ca97397893b86a9a,27,53),(0x7a60040d45991c47553ee8,28,36),(0x13ed70e17a70d5c373a8fc,28,53),(0x3ba72bee4dcf301ae6049c,29,29),(0x18c90d79b4208ba601c5ba0,30,55),(0x388bbb35c69db69e77b474,31,48),(0x3702d13713474c270d245a,31,55),(0x6938587535d572671de08,32,32),(0x3bd0d380b82559097d2e6,32,43),(0x1160b2cc74fddc87e0453dc,32,53),(0x66a6a24bd53c224564cc28,32,54),(0x12cfdba5deb03550313af08,33,36),(0x5ae5b3e79f87c218d1a730,33,55),(0x130f724caecdaeb65a5128,34,39),(0x39070da59caa5ed5384988,34,42),(0xdb7f166e563a333c8d7fe,34,43),(0x4ac63b50dba34650710e1e,35,38),(0x1a7581e0ec918bd373a292,35,39),(0x2bdeb644ba16b761bed784,35,41),(0x55c184b26167fe66ce18c4,35,42),(0x6e2a6185bf678bf53f8fcc,36,38),(0x41586529213167b9b20944,36,39),(0x1b43e7f7e9b08f79572fa6,36,41),(0x71381b8d4579d98eefa69a,36,42),(0x201464a9e620bd49d0b452,38,48),(0xa426e07f80f80438f17d0,38,55),(0x2eddd3e07d92b0e6835226,39,48),(0x3804193409a44b45e56cc2,39,52),(0x20f00e6cf113a9c4697603,40,41),(0x5b0c260c4b8c708b11c20,41,44),(0x4e120c6e40f1db735c4c,41,49),(0x112066a7aa83fb2e51f256,41,55),(0x18827c37ff2152a1b10919,42,48),(0x1e5d06247aaf86d2b8844e,42,52),(0x2aef7e391d08fe4c655bfc,42,53),(0x1cc87ac4ba8619bb96a63d,43,48),(0x3f8ffd230894a5efb1ac7f,43,53),(0x22d084d0207d88999a0d1e,43,54),(0x66f8d9be869d60e01777,43,55),(0x14224ff776706f88d60531,47,47)]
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
theorem conclusion : AffineWireTree.Solves t1839 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1839

namespace W113Vega13.C04.N1841
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1841
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1841.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2cdae36ad40a1587c0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013202]⟩,⟨2,0xc22a881c01c857368,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013402]⟩,⟨2,0xe9130c15ca5cce5a,0x1000102111100,[.raw 2 0x1fdf55f 26 0x64384b371935642d022b022632240a191e170a0f019615012c02]⟩,⟨2,0x41c35a9fd90caf5c50,0x1002100111100,[.raw 2 0x1fdf55f 32 0x4b38283705365f305a2d022b50220420101d121c44180214261201e11b012c02]⟩,⟨2,0x323a315632152ac6e2,0x1000100111120,[.raw 2 0x1fdf55f 31 0xf381e36143419303c2d012b012928240a22061902140810040f3c1b012c02]⟩,⟨2,0x112a71ce189634c964,0x1012010000110,[.raw 2 0x1df7fd7 8 0x130020128020b04]⟩,⟨2,0x1423845131facd6e08,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12e02013302]⟩,⟨2,0xbb53b9027ca08b960,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12e0201350133012d06]⟩,⟨2,0x149fb64726f4cbdb18,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1350222020c06012802]⟩,⟨2,0x98108d323554635e6,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1300224020b06012802]⟩,⟨2,0x2e1c8375ed874988c,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1310222020c06013402]⟩,⟨2,0x83f52e270db9d509e,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12e0224020b06013402]⟩,⟨2,0x10091068e6d7a62e6c,0x110011000210,[.raw 2 0x35f5ff7 23 0x13502142e1e2d012b021d0a1c0c1802160a12020e3713]⟩,⟨2,0xbeb9cdd0e095964f0,0x112011000011,[.raw 2 0x35f5ff5 32 0x12c024b38283705365f305a2d022b50220420101d121c44180214261201e11b]⟩,⟨2,0x33f6bb95f86573d744,0x110001001120,[.raw 2 0x35fdf5f 39 0x1380201963601962f02ac2e01962c0b2b10290784240784223c1d321a0a19781801aa1705d51b]⟩,⟨2,0x257fa3f42e218d01a8,0x1101001010021,[.raw 2 0x177ddfd 16 0x12f020138013001280224022202070c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1841.length) := [(0xd08ca7f138b6ee1db8,3,15),(0xcca79c754429f8658,3,32),(0x6292c9d39af0156d0,3,33),(0x29a4571d330bffeeb8,4,15),(0xa3810e5ea137ec940,11,43),(0x440039506569432c58,13,13),(0x145569ff4e4a24e210,13,25),(0x8bb1508394660ade88,13,35),(0x1916ec6cb12384c9e0,13,48),(0x6a6b6c67754b396268,14,35),(0x231abb5670bfedffb0,15,40),(0xab50e38803182f9b2a,15,45),(0x19235658b65e98f670,15,46),(0x59a3e4e6e8042a2ad2,15,54),(0x953e90ebeae9d02058,16,35),(0x9382310ae5617bb05e,16,45),(0x2a5d1b9fd4db8fc65c,16,53),(0xa25cd6717c93b2136,17,56),(0x3746d334409ca32598,18,35),(0xf2bc68d196c6c1f9c,18,43),(0xb9d48fe98f062b9af6,18,45),(0x39e351dc67b640c450,18,52),(0x84d3136d31907ec544,18,54),(0x1ff55cd34bc1adec0e,22,45),(0x9eaef85d04be26e3f8,23,36),(0x26171d0629cdf186ee,23,45),(0x22fca6e2b193a033fc,24,36),(0x338b451478907d31e4,24,45),(0x4d9c6b38615697c594,24,52),(0x134eb4eb5a631b6038,25,25),(0x45aba32ea2893ece04,25,36),(0x135fb93703d26b441c,25,48),(0xe0eeb72c94af13aec8,26,34),(0x14524a05dac44747850,26,36),(0xc413b76208f86c274c,26,45),(0x12fe67fdd1704b1d0ac,26,48),(0x80646ed2135e47d866,26,56),(0x85bebbf8a5a750cfe4,27,36),(0x21f4eec88877587bf4,27,48),(0xd3f2b1f1cbbf2c7504,31,34),(0x414bbc29257fe70204,31,45),(0xea0a771751c321733c,31,48),(0x515384e3f7868d8d90,31,53),(0x47c9d9200cbb396ad4,31,56),(0x82cb57a837efaa079c,32,36),(0x44bc8ed967ec4f3676,32,54),(0x15ac0b16cbe2bdb6a40,33,34),(0x1f24cab2cda72cdc5d4,33,36),(0xabfa34d0d06ab2a2,33,56),(0x3ce7cd3bc83aad3bb8,34,38),(0xd4225045d8c7dac2c,34,39),(0x2770e9e60edd97b9c2,34,41),(0xd3861be9ac9ed8030,34,42),(0x2d80322e3ba9327cdc,34,43),(0x42db04ef0ae14fd28a,36,38),(0xf03b1f811857514aa,36,41),(0x42d97fedb214a4b24e,36,43),(0x212df0522bda8e21e0,38,48),(0x11f75f0247bc881b39,38,56),(0xab3149028cbe1ea8c,39,45),(0x3568ba718a5a711de,41,53),(0x88ead772cc4a03f00,42,53),(0x277224ea7de355901,43,44),(0x2993720b7fce87c73c,43,48),(0x716aa76e8b33a6c38,43,53),(0x5a4186d444537434a,43,54),(0x3ac6d31ff071fac11,43,56),(0x86cbe4a884047cb326,45,54),(0x7dff6ff5436d0a5319,47,54),(0x8f773cbbb19ef9890,48,49),(0x40f866c60264554273,50,54),(0xc17eeb93353a85b75c,52,52),(0x83f6400e4be547483,54,54),(0x69d6f8a84f538f687e,54,56),(0x436aab33783f87d400,55,55),(0xc6a138ca31773dc50c,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1841 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1841

namespace W113Vega13.C04.N1843
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1843
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1843.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2f7ff32abbcf4afa,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13902013402]⟩,⟨2,0xc819c01da699694,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,0x19eb6d9158eedf6c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013402]⟩,⟨2,0x335c54de2106a94,0x2110010001111,[.raw 2 0x35f7f55 6 0x13902013702]⟩,⟨2,0x7c45749eb6652ec,0x1110010001121,[.raw 2 0x15f7f5d 11 0x139021934012b01291907]⟩,⟨2,0x1345c4c219b3d98e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013202]⟩,⟨2,0xfb28c7c814d1b8e,0x1012010000110,[.raw 2 0x1df7fd7 8 0x130020128020b04]⟩,⟨2,0x2b5dbd6a36fc7994,0x1000100111120,[.raw 2 0x1fdf55f 34 0x7836193441323c3001af2d062b012901be244622181922100c0f780a01f01b012c02]⟩,⟨2,0xa00e7d3e6a6aa0,0x1011010000210,[.raw 2 0x1d77ff7 10 0x1300201330131012d06]⟩,⟨2,0x3fdb75c5a799d8a,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12e0201350133012d06]⟩,⟨2,0xc4b2c0ae443e2ca,0x111001021010,[.raw 2 0x357df77 12 0x136020a0401380135012d06]⟩,⟨2,0x40c0f3d98ee8844,0x100101111200,[.raw 2 0x37dd57f 10 0x1350133012d06012e02]⟩,⟨2,0xb62c0ca859216f0,0x1101001010021,[.raw 2 0x177ddfd 16 0x12f020139023401310130022402220c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1843.length) := [(0x16cdbe88ccc0e7fb4,4,10),(0xcde73027571331c,10,33),(0x6fdd2c184ea791fa,10,49),(0x76a4a63fda5e98,11,43),(0xe7752660d34114c,13,35),(0x39c8b9a755000d58,13,44),(0x2464fe99d6343c1a,13,46),(0x28a96d9b121c61fe,13,49),(0x42f8de9b8bb2d612,13,54),(0x22fd603d6e634b34,14,34),(0x328ac171869add20,14,35),(0x72a26d063cac63f8,15,36),(0xe34bdd657fed807c,15,45),(0xd38259d1aac5a4,15,48),(0x599a8f5e29f39336,15,52),(0x4638d0a572e8a7d0,16,35),(0x273067856d3d0462,16,45),(0x1fb41075f5cbb584,16,53),(0x1516a649b9c5f192,18,43),(0x12666c26868d667a,18,45),(0x4a10dcf0acc8edce,19,45),(0x83084a507f64f1e,20,53),(0x25f9834915648768,21,36),(0xaec70930471722c,22,53),(0x28bad5b0fa3f3ce8,22,57),(0x6c7f9d7492651040,23,36),(0x3967a05f30127160,23,45),(0x14215ea7f3d8d3434,24,35),(0x90f18daa2228d930,24,36),(0xdd967c7342a79580,24,48),(0x4eaa6245c6814d38,24,52),(0x15ac5b35b6200908,25,25),(0x670babbd006aed58,25,35),(0x36436a159c40bbd2,25,45),(0x15520bd6cf415938,25,48),(0x278e35661389bae8,26,35),(0x1f1c222d229f7bde4,26,36),(0x321f718fd059984,26,45),(0xeb8515fa9e56b3a8,26,48),(0x5e360ec6858db690,26,57),(0x7d7c45b70063a4b0,27,36),(0x12c095ae6290f25bc,28,34),(0x5d47cbe293dcd822,28,54),(0x571912c7b77f20,29,29),(0xd01ef2b06b54dd84,29,34),(0x40c757571d624d54,29,48),(0x6b9d9f9bfde7aa62,29,53),(0xd427133535cf2e6,29,54),(0x4498330ebcfe562,30,48),(0x134490e888570b1c,31,32),(0x9fa9f453e17f2bdc,31,48),(0xde75198346d84f64,32,34),(0x51185327edb6c1c4,32,48),(0x6878510fd34a0c1c,32,52),(0xc4c2c7e985b5c124,32,53),(0x842c477e21efbae,32,54),(0x3561749c7cb6c5aa,32,57),(0x34ea9d7e7462f4bc,33,34),(0x11403e8e281917994,33,36),(0x324ff7a899053cb2,34,43),(0x1c9c3deecaa7c0d58,34,57),(0x493d00ce8358fd94,35,57),(0x71f9a0ed32576e,36,41),(0x123685ca3c422cc2,36,43),(0x62e655bfbeb4668,38,54),(0x25d023fa53557f,41,45),(0x27dd60618b0dad,41,53),(0x1e0aed360b01c86b,43,48),(0x24656829e7dc46b4,43,53),(0x3117d262655e527,43,54),(0x3f9885700146004,43,57),(0x2f1e3756a2af096,44,44),(0x254a89ab17197cb4e,45,54),(0x1fbfb4f89c2c75a8,47,54),(0xbea047326310812d,48,53),(0x133c8e9006b9d1564,49,57),(0x381f7d4a154fbf5d,52,52),(0x6cc014ad6c55c25,53,53),(0xa478271bb41762c7,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1843 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1843

namespace W113Vega13.C04.N1844
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1844
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1844.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x12bce69e,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1330130012d06012c02]⟩,⟨2,0x774980a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12e02013302]⟩,⟨2,0x44cecd6,0x1112010001111,[.raw 2 0x15f7f55 10 0x12e020b020306013902]⟩,⟨2,0xa4e50c5,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013202]⟩,⟨2,0x440a41,0x1110012001111,[.raw 2 0x15f7f55 10 0x131020c020306013902]⟩,⟨2,0x47f601,0x1110010201110,[.raw 2 0x15f7f57 16 0x1350222020c0203080139012d012c06]⟩,⟨2,0x26fba6e,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12e0201350133012d06]⟩,⟨2,0x2bd9e41,0x1110210001111,[.raw 2 0x15f7f55 12 0x12e0224020b020308013902]⟩,⟨2,67715,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13902012e0224020b020308]⟩,⟨2,0x877db9e,0x1101210000,[.raw 2 0x3f5ddff 12 0x1390201310222020c020308]⟩,⟨2,0x49bd0aa,0x101001011021,[.raw 2 0x377dd7d 33 0x136012d012c064b397d30022b02290390243223322214161e151e10140f01fa17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1844.length) := [(0x39ba3,0,0),(0x7379e,0,1),(0x734e6,0,2),(0x73638,0,3),(0x736e6,0,4),(0x73509,0,5),(0x734ec,0,6),(0x736e1,0,7),(0x73504,0,8),(0x734fa,0,9),(0x7367b,0,10),(0x73500,0,11),(0x735de,0,12),(0x4ff7331,0,47),(0x39b59,1,1),(0x733fc,1,2),(0x73618,1,3),(0x736e2,1,4),(0x73571,1,5),(0x735ba,1,6),(0x73633,1,7),(0x73556,1,8),(0x7357c,1,9),(0x73623,1,10),(0x73512,1,11),(0x735de,1,12),(0x39ba5,2,2),(0x735a9,2,3),(0x73426,2,4),(0x7360e,2,5),(0x7364d,2,6),(0x73457,2,7),(0x73601,2,8),(0x73621,2,9),(0x734bd,2,10),(0x73814,2,11),(0x73570,2,12),(0x8076c8fc,3,3),(0x73613,3,4),(0x73596,3,5),(0x73568,3,6),(0x73608,3,7),(0x735ab,3,8),(0x73594,3,9),(0x735e2,3,10),(0x7358f,3,11),(0x735d7,3,12),(0x6094fdef,3,15),(0x8dd44dc,3,32),(0x64ee53be,3,45),(0x12cc1b57,3,48),(0x2665eca8,3,52),(0x147f424e3,3,53),(0x39b8d,4,4),(0x73572,4,5),(0x73561,4,6),(0x736ad,4,7),(0x73583,4,8),(0x73567,4,9),(0x7369d,4,10),(0x7347e,4,11),(0x735e8,4,12),(0x39af4,5,5),(0x735dc,5,6),(0x73585,5,7),(0x735f8,5,8),(0x735e5,5,9),(0x735ab,5,10),(0x7359a,5,11),(0x735a6,5,12),(0x39ae9,6,6),(0x73554,6,7),(0x735d8,6,8),(0x735d5,6,9),(0x7357b,6,10),(0x73574,6,11),(0x73577,6,12),(0x39b6c,7,7),(0x7357f,7,8),(0x73579,7,9),(0x73660,7,10),(0x73505,7,11),(0x73613,7,12),(0x39b00,8,8),(0x735dd,8,9),(0x735a5,8,10),(0x73598,8,11),(0x735a4,8,12),(0x39ade,9,9),(0x735b4,9,10),(0x735b3,9,11),(0x735a0,9,12),(0x39af8,10,10),(0x7350b,10,11),(0x73615,10,12),(0x1d245a6,10,56),(0x39bb3,11,11),(0x73588,11,12),(0x2bb648be6,11,35),(0x1bd2eb709,11,36),(0x17beb6d33,11,48),(0x39af5,12,12),(0x964482d,13,44),(0xe008f3b,14,48),(0x1493170d,15,34),(0x193ba793,15,36),(0x43bd44,15,43),(0xad63671,15,44),(0x123e9712,15,46),(0x123e742,15,48),(0xccb9f0d,16,34),(0x4bc999f0,16,45),(0x1d6c167,16,54),(0x4afa73d3,17,36),(0xed7d95d,17,45),(0x12730abe,17,48),(0xfe7951d,17,54),(0x60de7d,18,43),(0x29fa5a63,18,45),(0xed70c0,18,53),(0x42664790,18,54),(0x63095a,24,43),(0x11740230,24,48),(0xc2f901,24,54),(0x9cab75e,25,35),(0x7816161,26,35),(0x11623dc3,26,48),(0x6305868,27,35),(0x3ee7428d,27,36),(0x3b6eb501,28,34),(0x126a2453,28,53),(0x16d6808a,29,34),(0x88f9239,29,36),(0x408c108,30,34),(0x4c195922,31,34),(0x2b3d5dcc,31,48),(0x2d50bed,32,45),(0x156dd8bf,32,53),(0xada4235,32,54),(0x1a47951c,34,34),(0x2b3e93fe,34,44),(0x1303523a,34,52),(0x82d74eb3,34,54),(0xb29a925,34,56),(0x284e61,35,41),(0x6050d1b,35,42),(0x3ef9358,35,43),(0x9c156c0,35,44),(0x16da6fc6,35,47),(0xbee6458f,35,48),(0xf6da576,35,49),(0x70179d78,35,56),(0xa6ab24a,36,43),(0x100672982,36,49),(0x96e9a557,36,51),(0x34f779fe,36,53),(0x3e78acc7,36,54),(0x898f4783,36,56),(0x3b264a9,36,57),(0xdd4afa,39,54),(0x72f1af5,43,48),(0x17e7211,43,53),(0x79583304,44,47),(0x42571f05,45,45),(0x23e7771a,45,50),(0x4be3306d,45,54),(0x27f3986d,53,54),(0x29afa7d1,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x18a320,![32,26,-40,7,32,-6,-6,22,-6,-6,17,-29,5]),(0x232de8,![28,11,22,17,0,-17,-17,7,-17,-17,10,40,1])]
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
theorem conclusion : AffineWireTree.Solves t1844 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1844

namespace W113Vega13.C04.N1846
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1846
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1846.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3e6f5,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021935012b01261907]⟩,⟨2,0x3bfa9,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1935012b01261907012c02]⟩,⟨2,0x28eb9,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12e02013302]⟩,⟨2,1064,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,0x220b5,0x1101001010021,[.raw 2 0x177ddfd 39 0x12f0207cf3603a930152b01290ed3240ed32201be2001b91e051b01be1805150f14140f0baa1b]⟩,⟨2,0x21d9b,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013402]⟩,⟨2,22027,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013202]⟩,⟨2,29798,0x11011001021,[.raw 2 0x3d75f7d 15 0x13602192f012b012632243222190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1846.length) := [(1679,0,0),(2348,0,1),(2477,0,2),(2169,0,3),(1489,0,4),(1481,0,5),(493,0,6),(2844,0,7),(1503,0,8),(1481,0,9),(2905,0,10),(3370,0,11),(3428,0,12),(972,1,1),(1767,1,2),(1953,1,3),(1955,1,4),(1959,1,5),(1609,1,6),(2156,1,7),(1982,1,8),(2004,1,9),(2199,1,10),(2178,1,11),(2230,1,12),(569,2,2),(1778,2,3),(2228,2,4),(2180,2,5),(1385,2,6),(2367,2,7),(2164,2,8),(2227,2,9),(2386,2,10),(2167,2,11),(2215,2,12),(0x3d04d4,2,35),(905,3,3),(2448,3,4),(1974,3,5),(1877,3,6),(2253,3,7),(1946,3,8),(1981,3,9),(2130,3,10),(1971,3,11),(1885,3,12),(0x75ac6,3,24),(0x1bd84,3,43),(0x310052,3,45),(434,4,4),(2215,4,5),(2320,4,6),(1489,4,7),(2220,4,8),(2221,4,9),(1776,4,10),(2075,4,11),(2307,4,12),(0x80c8f,4,47),(1010,5,5),(2689,5,6),(1678,5,7),(2026,5,8),(2019,5,9),(1613,5,10),(1532,5,11),(1434,5,12),(1710,6,6),(1127,6,7),(2686,6,8),(2675,6,9),(1098,6,10),(623,6,11),(653,6,12),(1249,7,7),(1666,7,8),(1657,7,9),(2565,7,10),(2966,7,11),(3000,7,12),(0x17fa7f,7,45),(0x29fd25,7,48),(1012,8,8),(2019,8,9),(1606,8,10),(1543,8,11),(1455,8,12),(1006,9,9),(1579,9,10),(1492,9,11),(1436,9,12),(1282,10,10),(2911,10,11),(2909,10,12),(1602,11,11),(3130,11,12),(0x18ad77,11,45),(1499,12,12),(0x30a81a,12,45),(0x8d27d,13,34),(0x21b3a,13,35),(0xa47f9,13,47),(0x6ea2b,13,54),(0x59a79,15,35),(0x10748e,15,36),(0x6ca82,15,54),(0x3b2be,16,45),(0x3f7c1,16,54),(0x1ab60,18,35),(49762,18,43),(28559,20,54),(0x3f26a,21,35),(46463,21,54),(0x1b93d,22,54),(0x3305a,23,35),(0x797fb,23,53),(0x75b96,24,36),(3228,24,43),(0xbf005,24,48),(0x77b8c,24,53),(1962,25,32),(1388,25,47),(0x1b3ba,25,48),(0x374a9,25,53),(0x127a8d,26,36),(0x22c7a8,27,36),(68398,27,54),(0x343fd,28,54),(0x442aa,29,34),(47897,29,36),(54780,29,44),(87750,29,47),(0x68322,29,49),(70646,29,54),(0x23e90,30,35),(24095,30,36),(0x170f4e,31,35),(61815,31,54),(0x6a6df,32,36),(0x7f2bd,32,44),(0x107c72,33,36),(0x3e40d8,34,34),(0x1169d8,34,36),(0x2279bd,34,47),(0x140388,34,48),(0x382a62,34,49),(96067,35,37),(10662,35,38),(69655,35,41),(0x2be43,36,40),(0x8dd0f,36,46),(91966,36,49),(369,38,43),(3190,39,43),(11150,41,54),(50309,43,45),(0x1892f,43,48),(90821,43,52),(0xf9aa8,44,54),(0x8d6f3,45,45),(0x1c8bf4,45,48),(0x17e39c,45,49),(0xd737e,46,48),(0x58de4,46,54),(0xc6fe4,47,49),(0x4deb2,48,48),(0x39e455,48,49),(0x2c42e,49,53),(0x238b84,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2756,![1,0,-1,-2,4,-1,0,1,-1,-1,0,-1,-2]),(403,![9,4,-5,-18,40,-6,-5,12,-6,-6,2,-9,-17]),(397,![40,6,7,2,-5,-14,-40,26,-14,-14,26,36,36]),(1507,![0,14,40,4,0,-19,14,-7,-19,-19,-9,1,-6])]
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
theorem conclusion : AffineWireTree.Solves t1846 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1846

namespace W113Vega13.C04.N1848
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1848.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,34501,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1300224020b06012802]⟩,⟨2,0x3df11,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1935012b01261907012c02]⟩,⟨2,76341,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370136013406012c02]⟩,⟨2,0x19493,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13702013402]⟩,⟨2,0x33f69,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013402]⟩,⟨2,56850,0x1112010000111,[.raw 2 0x15f7fd5 29 0x373737361930322e502c012b021d0a1c0c1802160a12020e6e19013402]⟩,⟨2,97210,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12e02013302]⟩,⟨2,0x19bd2,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201370136013406]⟩,⟨2,36874,0x110211000110,[.raw 2 0x35f5fd7 13 0x192c012b012632241909013502]⟩,⟨2,22674,0x11011000211,[.raw 2 0x3d75ff5 14 0x131013001280601370136013406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1848.length) := [(2904,0,0),(5755,0,1),(3629,0,2),(4690,0,3),(4902,0,4),(4633,0,5),(5289,0,6),(5252,0,7),(4572,0,8),(4614,0,9),(3990,0,10),(3503,0,11),(5165,0,12),(0x298ba,0,34),(3113,1,1),(3740,1,2),(4625,1,3),(4747,1,4),(4537,1,5),(5226,1,6),(5349,1,7),(4554,1,8),(4599,1,9),(4101,1,10),(3360,1,11),(5074,1,12),(2837,2,2),(4673,2,3),(4461,2,4),(4680,2,5),(4189,2,6),(4240,2,7),(4775,2,8),(4736,2,9),(5273,2,10),(5754,2,11),(4536,2,12),(0x1af37e,2,55),(2360,3,3),(4744,3,4),(4703,3,5),(4684,3,6),(4649,3,7),(4715,3,8),(4660,3,9),(4664,3,10),(4695,3,11),(4679,3,12),(0x108562,3,32),(82218,3,38),(0x6a2d6d,3,45),(0x20e0d6,3,48),(2776,4,4),(4464,4,5),(4997,4,6),(4554,4,7),(4469,4,8),(4440,4,9),(3964,4,10),(4303,4,11),(5985,4,12),(0x5464cc,4,44),(0xeec8f,4,48),(0x16cc6f,4,52),(2401,5,5),(4547,5,6),(4702,5,7),(4807,5,8),(4801,5,9),(5037,5,10),(4922,5,11),(4114,5,12),(2565,6,6),(4845,6,7),(4518,6,8),(4554,6,9),(3965,6,10),(3964,6,11),(5480,6,12),(2535,7,7),(4684,7,8),(4696,7,9),(0x8560a,7,10),(4115,7,11),(4390,7,12),(0x9d6db,7,29),(0x17c739,7,48),(0x2fc4f7,7,53),(2406,8,8),(4769,8,9),(5018,8,10),(4901,8,11),(4140,8,12),(2411,9,9),(4998,9,10),(4881,9,11),(4122,9,12),(3035,10,10),(5745,10,11),(2753,10,12),(0x2555b6,10,34),(3083,11,11),(3716,11,12),(3823,12,12),(0x1fda6,13,35),(0x3dda1,13,55),(0x52b01,14,35),(0x43402,14,55),(0x1a062a,15,36),(8828,15,43),(0x4bb3b,15,52),(0x1e48b,15,55),(11128,16,43),(21766,18,43),(67061,21,55),(0x3c587,23,35),(0x5567e,23,36),(40334,24,35),(0x47bbd,24,36),(0x18674b,24,48),(0x43600,24,52),(0x2f7ea,24,53),(69966,24,55),(0x58d00,25,48),(0x2c615,25,53),(0x19c67f,26,35),(0x298fa6,26,36),(0xae227,26,55),(51294,27,35),(0x1afcb,27,36),(67162,28,34),(0x483f9,29,34),(11344,29,43),(0x23012,32,34),(0x15aff2,32,36),(16267,32,43),(0x66275,33,34),(51719,33,36),(0x31194,33,44),(58922,34,49),(0x2842b,35,38),(0xc2849,35,44),(0xe4448,35,46),(0x32c77e,35,49),(0x104b3e,35,53),(0x13252e,35,54),(78375,36,38),(0x31b6c2,36,45),(0x24aa0e,36,46),(0x6dbcfc,36,49),(2750,39,43),(11568,43,47),(52352,43,48),(46499,43,50),(35967,43,51),(42279,43,54),(35256,43,55),(0x93189,45,47),(0x24db5e,45,48),(0x52853,45,51),(0x9f1ef,45,52),(0x1b3269,45,54),(0xa448d,48,48),(0x4f3c44,48,49),(0x2e898,48,55),(0x68fe6,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(615,![2,11,-7,0,40,-8,-7,9,-8,-8,18,-10,-14]),(908,![26,20,-17,0,9,-9,23,10,-9,-9,-38,-34,40]),(38670,![2,-3,2,0,-4,1,1,2,1,1,-3,-1,1]),(1574,![23,26,-25,0,-19,7,2,21,7,7,14,-17,-40]),(501,![24,31,-23,0,24,-7,15,5,-7,-7,-29,-32,40])]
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
theorem conclusion : AffineWireTree.Solves t1848 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1848

namespace W113Vega13.C04.N1850
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1850
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1850.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,69713,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020136020304]⟩,⟨2,9540,0x211011001011,[.raw 2 0x3d75f75 8 0x12c020304013602]⟩,⟨2,9358,0x1200100111100,[.raw 2 0x1fdf55f 8 0x136020304012c02]⟩,⟨2,2912,0x1200100110100,[.raw 2 0x1fdf5df 8 0x13602012c020304]⟩,⟨2,76792,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1935012b01261907012c02]⟩,⟨2,0x1b2a4,0x1000100111120,[.raw 2 0x1fdf55f 32 0x19b385f357834192d0a2b018c2446230a210a193a103e0f4603029319012c02]⟩,⟨2,58253,0x1002100110100,[.raw 2 0x1fdf5df 19 0x193719361935192e012b0126320d012c020304]⟩,⟨2,0x33334,0x1001001010021,[.raw 2 0x1f7ddfd 31 0x1380246344b2c032b0196221e1f041e021d021c021a021820101e0f01a019]⟩,⟨2,81792,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013402]⟩,⟨2,13162,0x110211000110,[.raw 2 0x35f5fd7 13 0x192c012b012632241909013502]⟩,⟨2,0x26b0b,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12e02013302]⟩,⟨2,93914,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013202]⟩,⟨2,26132,0x1001100111200,[.raw 2 0x1f5f57f 11 0x1935012b01261907013102]⟩,⟨2,22514,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020131020c04]⟩,⟨2,28185,0x1101210000,[.raw 2 0x3f5ddff 12 0x1370201310222020c020308]⟩,⟨2,4040,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x137020c040131020304]⟩,⟨2,14750,0x2101111000,[.raw 2 0x3fdd57f 8 0x13402012e020b04]⟩,⟨2,9487,0x1201111000,[.raw 2 0x3f7d57f 10 0x13402012e0224020b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1850.length) := [(2339,0,0),(4453,0,1),(4004,0,2),(4522,0,3),(4596,0,4),(4596,0,5),(4719,0,6),(4388,0,7),(4640,0,8),(4619,0,9),(4339,0,10),(4670,0,11),(4253,0,12),(2296,1,1),(4487,1,2),(4486,1,3),(4423,1,4),(4494,1,5),(4509,1,6),(4497,1,7),(4534,1,8),(4517,1,9),(4474,1,10),(4505,1,11),(4418,1,12),(2942,2,2),(4459,2,3),(4190,2,4),(4163,2,5),(3816,2,6),(4922,2,7),(4170,2,8),(4131,2,9),(5053,2,10),(4062,2,11),(5301,2,12),(2241,3,3),(4511,3,4),(4489,3,5),(4481,3,6),(4499,3,7),(4469,3,8),(4479,3,9),(4496,3,10),(4518,3,11),(0x3940f2,3,12),(0x4bc94,3,15),(28933,3,18),(0x5ac1c,3,22),(0x440dc,3,23),(0x2d9d6,3,26),(0x1ddb7,3,31),(0x259233,3,45),(2287,4,4),(4590,4,5),(4630,4,6),(4408,4,7),(4550,4,8),(4594,4,9),(4381,4,10),(4624,4,11),(4453,4,12),(0x2e345,4,35),(0x204d8e,4,53),(0xfbc74,4,56),(2320,5,5),(4631,5,6),(4347,5,7),(4592,5,8),(4589,5,9),(4334,5,10),(4564,5,11),(4325,5,12),(2429,6,6),(4267,6,7),(4675,6,8),(4692,6,9),(4223,6,10),(4692,6,11),(4061,6,12),(2309,7,7),(4394,7,8),(4404,7,9),(0x4aff9,7,10),(4416,7,11),(4723,7,12),(0x19924b,7,36),(0xc4721,7,44),(0x1941de,7,46),(0x9676b,7,48),(0x79ee0,7,53),(0x1323b5,7,56),(2278,8,8),(4510,8,9),(4377,8,10),(4607,8,11),(4266,8,12),(2324,9,9),(4324,9,10),(4563,9,11),(4270,9,12),(2310,10,10),(4453,10,11),(4802,10,12),(2239,11,11),(4225,11,12),(0x3bf239,11,35),(0x177351,11,45),(2508,12,12),(0x45215,12,45),(0x417ca,15,35),(0x2b26d,15,48),(0x5630e,15,56),(0x18a290,18,34),(28857,18,43),(6642,21,34),(0x919d6,22,34),(0x3ec77,23,34),(0xb278a,24,35),(0x18dfbf,24,36),(0x4a07a,24,48),(16043,28,36),(0x6e7a5,31,34),(0x51160,31,36),(8065,31,43),(12478,32,35),(0x6f10e,32,36),(13730,32,43),(0x9bf2b,33,35),(0x107190,33,36),(0x478101,34,35),(0xa495b9,34,36),(0x515c95,34,48),(0x12d555,34,56),(0x13d2b2,35,40),(0xa8ff7,35,45),(0x269560,35,49),(88363,35,54),(0x101a86,36,40),(0x317918,36,45),(0x4f0fad,36,49),(0x13dcee,36,51),(2471,39,43),(12385,43,45),(56107,43,48),(3211,44,44),(0x951d4,44,49),(0x1dac9,44,55),(37525,45,47),(0x1f8728,45,48),(0xacf89,45,54),(0xc94da,46,49),(0x6bbd6,48,48),(0x2b0368,48,49),(52196,48,54),(0x49ce1,49,53),(0x105c4a,52,53),(0x146e2b,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(29981,![0,0,1,0,-2,2,1,0,2,1,0,-4,-4]),(1138,![7,3,-10,0,16,0,4,12,0,0,27,-40,-13]),(1488,![40,-10,-9,0,10,-7,-2,4,-7,-7,9,13,23]),(1036,![13,4,-40,0,6,10,20,-13,10,10,-16,11,-25])]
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
theorem conclusion : AffineWireTree.Solves t1850 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1850

namespace W113Vega13.C04.N1851
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1851.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x18fb9,0x1200100110100,[.raw 2 0x1fdf5df 8 0x13602012c020304]⟩,⟨2,0x3d20b,0x1200100111100,[.raw 2 0x1fdf55f 8 0x136020304012c02]⟩,⟨2,62852,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1935012b01261907012c02]⟩,⟨2,0x1d9c2,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12e02013302]⟩,⟨2,43633,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,24345,0x1110010201111,[.raw 2 0x15f7f55 12 0x1310222020c020308013702]⟩,⟨2,4389,0x210110101100,[.raw 2 0x3dd775f 6 0x13802012f02]⟩,⟨2,8526,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020136020304]⟩,⟨2,0x1b64b,0x110012000111,[.raw 2 0x35f7fd5 6 0x13102013202]⟩,⟨2,6102,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021935012b01261907]⟩,⟨2,40325,0x1110012000111,[.raw 2 0x15f7fd5 8 0x131020c04013402]⟩,⟨2,35501,0x1110210001111,[.raw 2 0x15f7f55 12 0x12e0224020b020308013702]⟩,⟨2,18,0x110011000211,[.raw 2 0x35f5ff5 11 0x131021935012b01261907]⟩,⟨2,39933,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13702012e0224020b020308]⟩,⟨2,0x242d8,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12f02013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1851.length) := [(2275,0,0),(1621,0,1),(1720,0,2),(3598,0,3),(5687,0,4),(4059,0,5),(4119,0,6),(1674,0,7),(4109,0,8),(4613,0,9),(1458,0,10),(4650,0,11),(4532,0,12),(0x2f6459,0,36),(2226,1,1),(4593,1,2),(4079,1,3),(1498,1,4),(3226,1,5),(3504,1,6),(5561,1,7),(3048,1,8),(2824,1,9),(5677,1,10),(3701,1,11),(4035,1,12),(2711,2,2),(4069,2,3),(2023,2,4),(3135,2,5),(3345,2,6),(4370,2,7),(2757,2,8),(2801,2,9),(4482,2,10),(4222,2,11),(4134,2,12),(1674,3,3),(3566,3,4),(3344,3,5),(3351,3,6),(3332,3,7),(3357,3,8),(3356,3,9),(3309,3,10),(3322,3,11),(3390,3,12),(0xf7b50,3,15),(0x3d6e3,3,21),(0x87513,3,25),(0x9ea3c,3,26),(0xee7b0,3,28),(0x4a61eb,3,35),(0x4f89ba,3,45),(0x1860f7,3,53),(0x9afde,3,54),(0x7b5af,3,55),(0x4b80f,3,56),(2693,4,4),(4142,4,5),(3836,4,6),(2405,4,7),(4261,4,8),(4235,4,9),(2297,4,10),(3711,4,11),(4193,4,12),(0x904dc,4,35),(0x818da8,4,36),(0x4f2d53,4,44),(0x190b0d,4,48),(0x8e44e,4,53),(1942,5,5),(3560,5,6),(2847,5,7),(4039,5,8),(3803,5,9),(2801,5,10),(3413,5,11),(3101,5,12),(1761,6,6),(3731,6,7),(3499,6,8),(3619,6,9),(3721,6,10),(2349,6,11),(3871,6,12),(2108,7,7),(2757,7,8),(3113,7,9),(4226,7,10),(3254,7,11),(2784,7,12),(2120,8,8),(4054,8,9),(2760,8,10),(3450,8,11),(2949,8,12),(1906,9,9),(3018,9,10),(3574,9,11),(3359,9,12),(2129,10,10),(3412,10,11),(2734,10,12),(20474,10,24),(0x356d8c,10,34),(36145,10,56),(1900,11,11),(3218,11,12),(1666,12,12),(39373,12,43),(7199,14,43),(31600,15,53),(88688,18,43),(0x2e615,18,45),(0xa3f7e,24,35),(0x1f6916,24,36),(0xaa0d0,24,53),(0xa59f2,25,35),(0x4c2ec,25,48),(0x71aaa,26,48),(0x9f30b,28,36),(0x7d30a,32,34),(1268,32,43),(17131,33,56),(0x12116b,34,44),(0x124908,34,49),(0x34bba0,35,36),(0x873ec3,35,45),(0x14a65a,35,47),(0x2b1f66,35,48),(0x1d5680,35,52),(0x50a448,35,54),(0x37676,36,43),(0x9cf0c2,36,45),(0x1ea3b,36,49),(0x219055,36,54),(0xaa8cf,36,55),(0x81953,36,56),(126,39,43),(8164,39,45),(1624,43,43),(30389,43,44),(1679,43,47),(0x254ba,43,48),(0x18f0c,43,56),(0x1e6bf9,44,45),(0xfb45b,45,47),(0x3265d4,45,48),(0x3aaff,47,48),(0x13e191,47,53),(0x1bbfe2,48,49),(0x21c04,48,52),(0x1238b0,49,56),(0x6db3e,52,53),(0x115673,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(245,![15,3,-9,0,-6,12,-13,9,12,12,16,-27,-40]),(1535,![27,-40,-28,0,40,22,2,-39,22,22,-40,1,1]),(977,![1,13,-5,0,17,-13,-4,-11,-13,-13,-3,23,40]),(0x56ea5,![4,3,-3,0,-1,-1,3,1,-1,-1,1,2,-3]),(197,![27,-3,34,0,5,-15,-20,-12,-16,-17,-16,40,34]),(87,![16,-7,0,0,-18,6,-40,16,18,7,28,29,-34]),(1351,![9,-31,-25,0,15,16,-26,3,12,22,3,-14,40]),(1660,![6,-5,15,0,16,-18,12,-11,-20,-8,-13,13,40]),(931,![40,-11,17,0,-20,-8,-24,37,0,-20,38,8,14]),(760,![27,-27,-40,0,16,8,4,0,14,17,-2,1,14])]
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
theorem conclusion : AffineWireTree.Solves t1851 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1851

namespace W113Vega13.C04.N1855
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1855
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1855.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x7784f4adfa9d7288,0x2110010000111,[.raw 2 0x35f7fd5 8 0x134020131020604]⟩,⟨2,0x3ab3cab3a18b5c14,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x67cee90545ab80be,0x1110210000110,[.raw 2 0x15f7fd7 37 0x3f43403a93301af3104d83001af2f02de2c0d2707260da4241e1d1e181e0d079d19012802]⟩,⟨2,0x1d69174ccdca3caa,0x1210010000111,[.raw 2 0x1df7fd5 12 0x1340201330131012c020608]⟩,⟨2,0x6c9ad3e7e72c8dc8,0x1002100111100,[.raw 2 0x1fdf55f 28 0x293317d2e01962d0b2b06260a1d321c3c180a163c1104bf15012c02]⟩,⟨2,0x39efd462f7433e08,0x1200100111100,[.raw 2 0x1fdf55f 8 0x133020c04012c02]⟩,⟨2,0x9ceb31db4e62fd20,0x100100111200,[.raw 2 0x37df57f 8 0x13302012e020604]⟩,⟨2,0x4688a87cb01948c2,0x110211000110,[.raw 2 0x35f5fd7 17 0x192c012b01263224190901340131012806]⟩,⟨2,0x3badf184cc13a7c8,0x112011000111,[.raw 2 0x35f5fd5 30 0x32331932322e692c012b192816200c1b021a0a190a18200e01a019013102]⟩,⟨2,0x486b8d8840976422,0x1012010000111,[.raw 2 0x1df7fd5 12 0x12e0201330131012c020608]⟩,⟨2,0xdb30ba418d84ae0,0x1110010200110,[.raw 2 0x15f7fd7 36 0x3903403db334b3104a6304b2f01962c02290d274b2509e2240bdc23500d06eb19012802]⟩,⟨2,0x17fb28f863230112,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12e020133020604]⟩,⟨2,0x21cfe380d8728b56,0x1011010000210,[.raw 2 0x1d77ff7 12 0x13002013401330128020608]⟩,⟨2,0x7e73623d08e7db3e,0x1001001110021,[.raw 2 0x1f7d5fd 22 0x130012f0128022402230a01330130012c022402030a]⟩,⟨2,0xa62b4403529f040,0x1001000110120,[.raw 2 0x1f7f5df 41 0x1af3301c83102ac307d2f01962d0d2b022a0129052603c2230a203c1d461903db1b012c0224020306]⟩,⟨2,0x1514965e6dc75e1c,0x1001001111021,[.raw 2 0x1f7d57d 22 0x130012f01280224022302030c01330130012c022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1855.length) := [(0x3d86bddbb2b431a50,3,13),(0x393a2e6ebb1aee580,4,10),(0x3323cd76985d88af0,4,25),(0x250b7a52f5ce946d0,4,29),(0x2a649da49eff7ca0,4,33),(0x1784fb87dbc68e46f0,10,34),(0xba2be973327d242,12,43),(0x1357eb61c8933a8a4,13,35),(0x1473cb3eb3557afe,13,50),(0x235ed413d63c7fd7e,14,49),(0x1254f1170cd62cd2e,14,52),(0x26ce0796b5f705a4c,15,36),(0x22cfcb84a5e29235e,15,48),(0x7223af8dff9574a0,15,50),(0x99bc556cfe45710a,16,45),(0xb49bb2c8cf1319d8,16,50),(0xd4c8010538f5d8,17,43),(0x11231ee31622bf608,18,50),(0x1e322ce77ab69340,20,50),(0x1444abd91e4f3b326,22,48),(0x81bcf265ad5bf57e,22,51),(0x3feae4ab924002264,23,49),(0x16f6c7d8be763c46e,23,50),(0x2c6c02163a867a460,24,35),(0x329045b01dd5a35c4,24,36),(0x19b7b6d881b040708,24,48),(0xed18935ccaa64f26,24,49),(0x25c6a728a952d7b10,25,35),(0x3e5038cd9f572ec1c,25,36),(0x79dc2c01c5784f8a,25,45),(0x15c0a0f6a4e04c8fe,25,48),(0x29fc7bee5c46b1188,26,35),(0x239d9d9bd037ae928,26,36),(0xa58d4c64ad0df8a4,26,48),(0x6b4d51f66036732c,29,35),(0xd82d4c7de90ff7e4,29,36),(0x23d6d23943baaecaa,29,44),(0x5c05d3d865e1938a,29,51),(0x157393a3c9539a06,30,45),(0x50da93ea438d7164,31,31),(0xb4fa4f11be79ddd4,31,36),(0x1339c6a5e0f27247a,31,45),(0x494bc03f2fa8b925a,31,48),(0x4404c792b0a00714,32,34),(0xe8427a9a806d6094,32,35),(0x82549571bf7d3834,32,36),(0x9455fbf2f9ced83a,32,44),(0x15681bead42322a3a,32,51),(0x1772b7051490647f4,33,35),(0x2f528c9b75564c5ac,33,36),(0x91f8223503351364,33,44),(0x1adfe3ed09b6d918,33,49),(0x16f6c7d8be763c46e,33,50),(0x22b0fdb3856136a0e,33,51),(0x2e9805d0d142f6b2a,36,40),(0x23ced4fe228b727,38,43),(0x41d78b44a883c84,39,43),(0x2e56595628519da,39,51),(0x1931a6a6073b1ee31,40,49),(0x14d01dcff04e971b,41,48),(0x29d239085db7b8,43,43),(0x2c05e28da87f5d06,43,47),(0x493c7e79c68fe3c,43,48),(0x386330c55b8d9568,43,49),(0x2d000dd276d36bb5,43,52),(0xd7c67e615fc34c0d,44,46),(0x395056aaaad26f86c,45,49),(0xc41202f444298869,47,47),(0x5d7995d54a720d2ab,47,49),(0xdecbea44583f811c,47,51),(0x386586290ab33b000,47,52),(0xa6f6e0564d302d409,49,51),(0x4cad1995047f1284b,51,52),(0x1b66a6ab1ab4e9749,52,52)]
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
theorem conclusion : AffineWireTree.Solves t1855 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1855

namespace W113Vega13.C04.N1856
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1856
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1856.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1ca3d,0x1200100111100,[.raw 2 0x1fdf55f 8 0x133020c04012c02]⟩,⟨2,0x4bae2,0x200100111100,[.raw 2 0x3fdf55f 8 0x13302012c020c04]⟩,⟨2,0x1e6c4,0x100100111200,[.raw 2 0x37df57f 8 0x13302012e020604]⟩,⟨2,31582,0x100100211100,[.raw 2 0x37dfd5f 16 0x133020134012e012c02240223020c0c]⟩,⟨2,30926,0x110011002111,[.raw 2 0x35f5fd5 6 0x13202013102]⟩,⟨2,45942,0x110211000111,[.raw 2 0x35f5fd5 23 0x5330532052e052c1e240220041b0219020e1413013102]⟩,⟨2,70261,0x110211000110,[.raw 2 0x35f5fd7 15 0x192c012b0126322419090131020004]⟩,⟨2,0x22e77,0x1012010000111,[.raw 2 0x1df7fd5 33 0x12e0203a93403a93332314b2f02ac2c07270326642432234612320d320305a319]⟩,⟨2,2380,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013402]⟩,⟨2,67646,0x1001200111000,[.raw 2 0x1f7f57f 23 0x1310205330532052e052c1e240220041b0219020e1413]⟩,⟨2,56388,0x1001001110021,[.raw 2 0x1f7d5fd 22 0x134012f012e022402230a01330130012c022402030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1856.length) := [(10524,0,0),(19369,0,1),(20012,0,2),(20538,0,3),(20262,0,4),(20449,0,5),(19782,0,6),(20998,0,7),(20473,0,8),(21022,0,9),(21000,0,10),(21060,0,11),(20398,0,12),(10406,1,1),(19989,1,2),(20567,1,3),(21149,1,4),(20438,1,5),(21027,1,6),(19919,1,7),(20362,1,8),(19607,1,9),(19759,1,10),(19117,1,11),(19963,1,12),(10130,2,2),(20885,2,3),(20697,2,4),(20174,2,5),(20434,2,6),(20076,2,7),(20110,2,8),(20314,2,9),(20008,2,10),(20460,2,11),(20553,2,12),(10125,3,3),(19997,3,4),(20201,3,5),(19930,3,6),(20456,3,7),(20225,3,8),(20412,3,9),(20498,3,10),(20480,3,11),(20183,3,12),(0x12cf61,3,13),(0x1bf88c,3,35),(13796,3,41),(0x35356,3,45),(0x33d05b,3,47),(0x1a7f56,3,51),(10268,4,4),(20595,4,5),(19983,4,6),(20968,4,7),(20615,4,8),(20030,4,9),(20845,4,10),(19123,4,11),(19067,4,12),(0x5238b0,4,35),(0xc4939b,4,36),(0x7ecd11,4,44),(9932,5,5),(20287,5,6),(19873,5,7),(19885,5,8),(20321,5,9),(20218,5,10),(21300,5,11),(21264,5,12),(10595,6,6),(19548,6,7),(20298,6,8),(19833,6,9),(19608,6,10),(20008,6,11),(20661,6,12),(10272,7,7),(19897,7,8),(20686,7,9),(20864,7,10),(21552,7,11),(20980,7,12),(23398,7,29),(0x1960e0,7,35),(9953,8,8),(20332,8,9),(20236,8,10),(21290,8,11),(21276,8,12),(10461,9,9),(20746,9,10),(21204,9,11),(20594,9,12),(10507,10,10),(21062,10,11),(20497,10,12),(0x26960e,10,35),(0x40be60,10,36),(0x59834,10,45),(0x3b182,10,48),(9886,11,11),(19221,11,12),(9599,12,12),(52902,13,13),(0x44718,13,51),(0x1ae67,15,48),(0x42f7e,16,45),(0x1c8e9,16,48),(6314,16,49),(0x4911a,16,51),(0x270ac,18,45),(0x6a6f2,22,45),(0xbb1dc,22,48),(0x1bebd,22,51),(0xb1006,23,49),(0x92894,24,36),(0xb4fbc,24,49),(0x121149,25,36),(5582,25,43),(0x24979,25,48),(0x90b52,25,49),(0x40e95,25,50),(34534,26,51),(0x3b478,27,49),(0xa4b4a,28,36),(4749,29,43),(0x2e8f1,29,44),(74264,29,46),(0x43659,30,48),(0xba825,31,31),(0x1ecb7,31,32),(0xc64a9,31,48),(0x89245,31,52),(0x2b9ad,32,45),(0x7ca79,32,49),(0x146f52,33,49),(0x1772dd,34,35),(0x237e4a,34,52),(0x667ad1,35,36),(0x259aed,35,40),(0x2c118f,35,45),(0x3bff3e,35,48),(0x457447,35,50),(0x2d63d4,35,51),(0x414501,35,52),(0x9f34e,36,40),(0x1f6564,36,45),(0x8aacf,36,46),(0x29e7c8,36,51),(42437,37,43),(0x4344d,37,50),(520,38,43),(71302,38,49),(6012,39,45),(28266,41,50),(595,42,43),(24082,43,45),(14009,43,47),(6866,43,48),(53451,43,51),(0xd9e2c,44,45),(0xf0c74,44,52),(0x9212d,45,50),(0x49ea5,48,50),(0x893d3,49,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(741,![0,15,-12,0,40,-4,-13,12,-4,-12,17,-14,-14]),(438,![0,9,-5,0,24,-26,-5,-23,-26,-5,-8,40,40]),(534,![33,-40,-3,14,1,1,-36,30,1,30,30,32,-1])]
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
theorem conclusion : AffineWireTree.Solves t1856 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1856

namespace W113Vega13.C04.N1858
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1858
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1858.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x11ce3c65d4f19f7c01b8,0x1002100111100,[.raw 2 0x1fdf55f 28 0x293317d2e01962d0b2b06260a1d321c3c180a163c1104bf15012c02]⟩,⟨2,0x4adb474b4e41c3f68b8,0x110211000110,[.raw 2 0x35f5fd7 15 0x192c012b0126322419090131020004]⟩,⟨2,0x8ae88f89a4dcadca9ac,0x110211000111,[.raw 2 0x35f5fd5 17 0x53414240220041b0219020e0f0d013102]⟩,⟨2,0x7b0e970e73294053b2c,0x112011000111,[.raw 2 0x35f5fd5 29 0xa34322c012b05280a230c20021d041b02190c18100e28004619013102]⟩,⟨2,0x14dabf8f937cecb8bc4,0x1020100111100,[.raw 2 0x1fdf55f 25 0x53405330f310f300f2d14240a230820020d0a0a1915012c02]⟩,⟨2,0x52bf37dcf73cc27f54,0x110011002111,[.raw 2 0x35f5fd5 6 0x13202013102]⟩,⟨2,0x84b17b8e105b11ca12c,0x1012010000110,[.raw 2 0x1df7fd7 8 0x130020128020b04]⟩,⟨2,0x9a3ab99bfa76c58bc70,0x1101001010021,[.raw 2 0x177ddfd 32 0x12f023c3437315a30322c012b3c2801dc2464230a220c200e1e02190a185a1b]⟩,⟨2,0x2c419f8a8afef510498,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1300224020b06012802]⟩,⟨2,0x7ce22116346fded9094,0x1001001110021,[.raw 2 0x1f7d5fd 49 0x3f43302933101962f01fa2d152b012a322406a02364206e1d01d2191e136e1208811b19341931192c012b01263224190d]⟩,⟨2,0x3f04504dbca421c05b8,0x100100111120,[.raw 2 0x37df55f 32 0x3c345531142c042b0f285f240f221920021e051d1519091801b40b5a1b013302]⟩,⟨2,0x10cfed836cc410052c,0x1011010000120,[.raw 2 0x1d77fdf 25 0x130021e341931142c012b32240a20021e021d0c190c121e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1858.length) := [(0xa3ba0e708191711ca78,13,13),(0x85ccd81fc70373fd2e,13,32),(0x24fe598c90b9b57c3e00,13,35),(0x1931fb048b4fac163eac,13,52),(0x962c71d7d563ae894c,14,43),(0x135d762b3a78998ce1d8,14,49),(0xc44b8def2d17b02c498,14,52),(0xb1f746ba55571cb81c,15,43),(0x196d0fa36010e1288224,15,45),(0x9320ce5b94b3afea828,15,51),(0x14a59ae55964b12d11cc,15,52),(0x1582194490f6dbaaaa0,16,43),(0x1763c09869f8fa7f6670,16,45),(0x3a030c9c1703f94882e,17,32),(0x8e0204644a954a11ac,17,43),(0x29fba7a262b4f6a1f8d8,17,49),(0x3fb838c39735ce9238,18,18),(0xd238c1f936a0d7f3f00,18,32),(0x1540f6a40fdefad803e0,18,35),(0xe94948c9b3d3a4428,18,43),(0x106f9025d2db38bf9714,18,45),(0x53126aff5361e310438,19,32),(0x6cdb0d82d5a499842d8,20,36),(0x17f422ce31f9111d5518,21,35),(0x184bed3680b4855b1a48,21,48),(0x135fcd10c6eae7ef074c,21,52),(0x24d2a76bd5496575560,22,24),(0xbc8c68c3ede5d8ea20,22,25),(0xc037f704392a2cf9028,22,36),(0x2d5b2b2d7a55d113b668,23,49),(0x1ea0f63f8dad3f4b24,24,42),(0xa3a43ff43469a9f6798,24,46),(0xf701d976a87bda40a4,24,51),(0x23246efa0743ab820b8,25,25),(0xac84271b501e703ac58,25,29),(0xe3ca62e6cbade99c620,25,35),(0x26e8dba15aedef44bdc,25,51),(0x121462ed799e3b9107e8,26,35),(0x306a4f7e689df7eb9f68,26,36),(0xa92db3da6318a645e70,26,45),(0x180e4dab83541a8dcdc,26,52),(0x3a99b727aed57a6ee6f8,27,36),(0x22b14e41ee67872fa94,27,48),(0x245322eafe7920f84b8,27,49),(0x552a067c5ca33f5848,29,29),(0x840d17b9831090c3358,29,32),(0x35a89431761341a8e8,29,41),(0x5ba91dd3d7bb89e3bd0,30,32),(0xfcaa773f28062c5678,31,32),(0x7536412e51cbced6b5,32,38),(0x7ce179ab9819d25df4,32,39),(0x32033ec7b3096666239,32,47),(0x4ec6dfed2cc65041638,33,36),(0xe1498b54e1d82cadba0,33,52),(0x3b72980b68ea1acd604,34,38),(0x70ba94ed8567fee5f8,34,42),(0x511ffdf17538060148c,35,38),(0x1e91e75e717a27e0994,35,39),(0x4d33743d180f7a046f4,35,41),(0xa70d247c79cdaa36154,36,38),(0x13379531f328bf598c0,36,39),(0x300ebbef4d552420278,36,41),(0x435fb3604f9c05670,38,40),(0x84f1acb5fc692e1e56,38,44),(0x6187762440a882cfb18,38,48),(0x2c4ad11461ed44fd300,38,49),(0xb114d0eff9319b2716,38,52),(0xeb45a062d86c623d14,39,40),(0x2a08e0cf9235c4b0ee,39,43),(0x35c6f3ad1e71ae2a87c,39,52),(0x1574a03fb41ec2be5a6,41,44),(0xd1549983221a15df8,42,43),(0x2e1a905bd7017d6c252,42,44),(0xea2bcfc00f80711462,42,48),(0xa8cb3cab7134992cf2,42,52),(0x20c7ad2795d4e2c49e6,43,45),(0x17a6881fa3438ef32b6,43,46),(0x215522257f8ea48619e,43,49),(0x12751c9caad338ded24,43,52),(0x295e981bf492c8370b14,47,47)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1858 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1858

namespace W113Vega13.C04.N1861
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1861
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1861.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,18347,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013501320131022408]⟩,⟨2,50237,0x112011000011,[.raw 2 0x35f5ff5 28 0x12c020293317d2e01962d0b2b06260a1d321c3c180a163c1104bf15]⟩,⟨2,0x29c2f,0x1002100111100,[.raw 2 0x1fdf55f 28 0x293317d2e01962d0b2b06260a1d321c3c180a163c1104bf15012c02]⟩,⟨2,0x2c1cf,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13501320131022408012c02]⟩,⟨2,21723,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1300224020b06012802]⟩,⟨2,8756,0x110012001111,[.raw 2 0x35f7f55 6 0x13202013402]⟩,⟨2,38370,0x110211000110,[.raw 2 0x35f5fd7 17 0x192c012b0126322419090131012d012c06]⟩,⟨2,12385,0x110011200111,[.raw 2 0x35f5fd5 34 0x1963501963201962d02c52c062b062a052902de2404d8233c20321f03c217013102]⟩,⟨2,11876,0x110211000111,[.raw 2 0x35f5fd5 33 0x2ac3501962d02c52c062b0b2a058a243c2001e61f3c1d0a0e320d05ee17013102]⟩,⟨2,59454,0x112011000111,[.raw 2 0x35f5fd5 23 0x193519321e2c012b02200a1c0c1b021a0c0e5513013102]⟩,⟨2,10075,0x1001200111000,[.raw 2 0x1f7f57f 33 0x1310202ac3501962d02c52c062b0b2a058a243c2001e61f3c1d0a0e320d05ee17]⟩,⟨2,15526,0x1001200111001,[.raw 2 0x1f7f57d 17 0x131012d012c06192c012b012632241909]⟩,⟨2,46111,0x1001102110000,[.raw 2 0x1f5f5ff 6 0x13402013202]⟩,⟨2,0x2f9b5,0x1001001010021,[.raw 2 0x1f7ddfd 31 0x1360246314b2c032b0196221e1f201e021d021c021a021804101e0f01a019]⟩,⟨2,0x27291,0x1012010000110,[.raw 2 0x1df7fd7 8 0x130020128020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1861.length) := [(6880,0,0),(12343,0,1),(12348,0,2),(13525,0,3),(13451,0,4),(13789,0,5),(14154,0,6),(13389,0,7),(13771,0,8),(13779,0,9),(13442,0,10),(13141,0,11),(12914,0,12),(99652,0,53),(6147,1,1),(13057,1,2),(13768,1,3),(13214,1,4),(13853,1,5),(13710,1,6),(14042,1,7),(13865,1,8),(13923,1,9),(13837,1,10),(13524,1,11),(13777,1,12),(7172,2,2),(13647,2,3),(13141,2,4),(13411,2,5),(12687,2,6),(13713,2,7),(13468,2,8),(13479,2,9),(13620,2,10),(14049,2,11),(14180,2,12),(0xb1949,2,49),(6591,3,3),(13256,3,4),(13234,3,5),(13329,3,6),(13170,3,7),(13267,3,8),(13235,3,9),(13199,3,10),(13084,3,11),(12997,3,12),(0x25069f,3,45),(0x1b2bca,3,53),(6640,4,4),(13560,4,5),(14041,4,6),(13424,4,7),(13539,4,8),(13523,4,9),(13353,4,10),(12342,4,11),(12537,4,12),(0x45793,4,36),(0x6ee29,4,54),(6531,5,5),(12936,5,6),(13047,5,7),(13061,5,8),(13028,5,9),(13169,5,10),(13812,5,11),(13653,5,12),(6998,6,6),(12738,6,7),(12921,6,8),(12964,6,9),(12929,6,10),(13779,6,11),(13536,6,12),(6801,7,7),(13042,7,8),(12998,7,9),(13543,7,10),(12778,7,11),(13427,7,12),(0x35504,7,45),(6525,8,8),(13008,8,9),(13156,8,10),(13800,8,11),(13629,8,12),(6507,9,9),(13149,9,10),(13794,9,11),(13601,9,12),(6747,10,10),(12837,10,11),(13258,10,12),(0x2a1fee,10,36),(0x207c33,10,50),(37288,10,53),(6550,11,11),(12027,11,12),(0x3f8ac7,11,35),(18492,11,43),(0x130737,11,45),(6035,12,12),(0x34747a,12,34),(0x3ef4d5,12,50),(0x67dd2,15,35),(66843,15,45),(0x2de8a,15,48),(0x377d6,15,49),(0x3ddc4,16,35),(0x65bd0,17,49),(0x20249,18,34),(24892,18,49),(13225,18,50),(0x9752c,23,34),(15810,23,44),(0xd3024,23,49),(0x169ede,24,36),(5406,24,43),(0x22d4f,26,35),(0x3d594,26,49),(0x97815,27,35),(0x89728,28,35),(0x4fd6b,28,36),(0x196b9,28,49),(0x26dff,29,35),(0x1258dd,29,36),(0x1ec2a,30,35),(0x7c9f7,31,31),(0xe29d7,31,35),(14295,31,43),(0x5e302,31,49),(0x70528,32,36),(4851,32,43),(0x33d08,32,49),(0x42294,32,51),(68813,33,35),(0x55c56,33,49),(0x91477,34,36),(19120,34,39),(0x21dca,34,43),(0x330f72,34,51),(19232,35,41),(0x1e942,36,40),(30506,36,43),(0x2c2cf7,36,45),(0xe036d,36,53),(1850,38,43),(3200,39,43),(99554,40,44),(67715,43,45),(0x21114,45,48),(0x11d540,45,53),(0xac3f0,48,48),(0x2b7f2,48,54),(0xaaf65,50,51),(0x6cda9,50,52),(0x3d69e,50,53),(0xb658d,50,54),(0x12ffad,51,53),(0x126564,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(18446,![0,1,-1,0,4,-1,0,2,-1,-1,3,-3,-1]),(648,![19,6,-17,5,25,-16,-18,-5,-16,-16,0,38,40]),(56,![15,-10,-15,3,15,-3,40,-18,-3,0,-14,2,-9]),(1029,![3,-3,6,0,-15,7,-1,-23,7,7,-17,40,-2]),(1985,![7,13,-40,-2,9,-2,27,-5,-2,-2,-6,5,0])]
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
theorem conclusion : AffineWireTree.Solves t1861 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1861

namespace W113Vega13.C04.N1862
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1862
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1862.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x58deeb9840b93ec,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13501320131022408012c02]⟩,⟨2,0x79b03ada1376e74,0x1002100111100,[.raw 2 0x1fdf55f 28 0x293317d2e01962d0b2b06260a1d321c3c180a163c1104bf15012c02]⟩,⟨2,0x2e4ddd6ec418088,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12f02013602]⟩,⟨2,0x17457f13d4ed828,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1300224020b06012802]⟩,⟨2,0x1d9138f66cb8fc,0x1001020110100,[.raw 2 0x1f7f5df 12 0x1350201320131012c022408]⟩,⟨2,0xa4bdcbe3cc3bb8,0x1112010000110,[.raw 2 0x15f7fd7 8 0x130020b04012802]⟩,⟨2,0x232fb268d204e80,0x1001102110000,[.raw 2 0x1f5f5ff 6 0x13402013202]⟩,⟨2,0x3c17a9fa2c5004,0x110012001111,[.raw 2 0x35f7f55 6 0x13202013402]⟩,⟨2,0xe6ebdc7d294276,0x110211000111,[.raw 2 0x35f5fd5 33 0x2ac3501962d02c52c062b0b2a058a243c2001e61f3c1d0a0e320d05ee17013102]⟩,⟨2,0x1ce7c0bf9c42ace,0x112011000111,[.raw 2 0x35f5fd5 23 0x193519321e2c012b02200a1c0c1b021a0c0e5513013102]⟩,⟨2,0x2d901512e3c5cb0,0x1001001210011,[.raw 2 0x1f7ddf5 34 0x53401aa3355312d2f552d072b0a24028e232020241d44190e13241202d91b013602]⟩,⟨2,0x3033daa04e0e1f0,0x1012010000110,[.raw 2 0x1df7fd7 8 0x130020128020b04]⟩,⟨2,0x273db7a7d77dc8,0x110021001111,[.raw 2 0x35fdf55 12 0x1320201350131012c022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1862.length) := [(0x38d633480331190,3,25),(0x553f1db850861b8,3,33),(0x300551870d297dc,3,38),(0x13ef92f0023046cb8,4,36),(0x2624d710f46f65b8,4,48),(0x5c6063d6363ef58,10,53),(0x3f33959ecf673f88,12,45),(0x240906f576565488,13,35),(0x26192bfc1360dcc,13,48),(0xf0dc8dc12606e6c,13,50),(0x4b0924b4e014dd0,13,51),(0x10c1b34a8901b1a8,14,35),(0x6416d32540bb90,14,43),(0x21fd7953de624b0,15,45),(0x831676e5bdd83e8,15,48),(0x2cd70b1ca1ec2da,15,49),(0x612fc4df462a7f8,16,45),(0x2f688d547f30248,16,50),(0x2e4f44ed2d27dd0,17,45),(0xd92494fa67b186,17,49),(0xae8ead209d92100,18,35),(0x56545ce6715884,18,43),(0xd5344e587a6d1c,18,47),(0x5c55a6a64da79c6,18,49),(0x349c5a3461daa00,19,49),(0x2b1567db7120a2c,22,50),(0xb6f234a9602e008,24,45),(0xcb587cebfd5bb0,25,44),(0xcdb470dd2de7c40,25,49),(0x1c32678898a69c4,25,51),(0x1073b657e14a8df0,26,35),(0x7e7db8d92eb9f20,26,36),(0x1bd5975bef1b458,26,45),(0x1616bad3b75661e4,26,49),(0x153a0ecb5b92c50,26,50),(0x1feea5506a5116c,26,51),(0x9b1679e465ea900,27,35),(0xb212d422b0c97e0,28,35),(0x42c39080c39f0d0,29,35),(0x88918be29663b90,29,36),(0x43ee7128f5d568,31,43),(0x763df06e59ea30,32,32),(0x27ae9c1475a8718,32,40),(0x101fb80f0c42d8,32,43),(0x62a95b604763f60,32,54),(0x4f53cce1608a00,33,35),(0x118407b957afe170,33,49),(0x19e9c4e1b5933370,34,36),(0x12a2cf42fd25f70,35,39),(0x196cab7eb20dd38,35,41),(0x5787795b8b5d95a0,36,40),(0x3cd3e0dfe43aeb60,36,54),(0x1d5bdb6aaa3699d,38,49),(0x1cb4c71e5d41bc,39,43),(0x13144c240f5df6,39,50),(0x14848a5b925e83d0,40,40),(0x4c7c6324772108,40,43),(0x3c6a9a375facbac,40,51),(0xd2d8529a34612,43,43),(0x2734b1e57363f90,43,45),(0x704b1d36b03484,43,50),(0x1cbb1c3bf56a070,43,51),(0x879900fd8eb254,43,52),(0x1e197d11086f770,43,54),(0x5ec9e13802c5230,44,47),(0xb59932fcaea9d58,44,51),(0x5c6727d5ba68df0,45,47),(0x1baf16e45c41588,45,48),(0xf0b8c5a2bca74d,45,49),(0x216ba720c99e733e,45,50),(0x64a99ff94540762,46,51),(0x1826f57367afb82e,47,47),(0x220c134a204c0bc,48,48),(0x32631f2f0650e30,48,53),(0x8ba7ba2f3d0f884,50,50),(0x3012f61c1c07726,51,51),(0xbd7ebf98e1118ac,51,53),(0xe5dbaf6105b4460,53,54),(0xbef915d3f77a208,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1862 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1862

namespace W113Vega13.C04.N1863
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1863
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1863.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,21181,0x110211000110,[.raw 2 0x35f5fd7 17 0x192c012b0126322419090131012d012c06]⟩,⟨2,0x4c32a,0x1002100111100,[.raw 2 0x1fdf55f 28 0x293317d2e01962d0b2b06260a1d321c3c180a163c1104bf15012c02]⟩,⟨2,0x35739,0x112011000011,[.raw 2 0x35f5ff5 28 0x12c020293317d2e01962d0b2b06260a1d321c3c180a163c1104bf15]⟩,⟨2,0x30323,0x110211000111,[.raw 2 0x35f5fd5 27 0x532192d322c012b6e240a200e1b0219020f0a0e28075517013102]⟩,⟨2,64281,0x110011002111,[.raw 2 0x35f5fd5 6 0x13202013102]⟩,⟨2,0x2d6e3,0x1001010110120,[.raw 2 0x1f775df 23 0xd2b0129072602ac220a1a3c193c183c0d02c511013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1863.length) := [(5408,0,0),(9985,0,1),(10106,0,2),(10602,0,3),(10673,0,4),(10775,0,5),(10715,0,6),(11040,0,7),(10735,0,8),(10804,0,9),(10602,0,10),(10483,0,11),(10441,0,12),(0xea7de,0,35),(0x8c8139,0,36),(5131,1,1),(9963,1,2),(9897,1,3),(10440,1,4),(10887,1,5),(10972,1,6),(11133,1,7),(10830,1,8),(10912,1,9),(11079,1,10),(10838,1,11),(10910,1,12),(5204,2,2),(10872,2,3),(9207,2,4),(11227,2,5),(11101,2,6),(11823,2,7),(11244,2,8),(11331,2,9),(10589,2,10),(10426,2,11),(10267,2,12),(0xbfab59,2,35),(0x2db998,2,36),(5539,3,3),(9277,3,4),(11247,3,5),(10853,3,6),(12279,3,7),(11280,3,8),(11207,3,9),(10053,3,10),(9610,3,11),(9207,3,12),(0x2bc5a5,3,45),(0x90949,3,48),(0x24332,3,49),(6305,4,4),(10130,4,5),(10653,4,6),(0x14a744,4,7),(10133,4,8),(10189,4,9),(11530,4,10),(11489,4,11),(11818,4,12),(0x2e2a93,4,36),(0x3a1583,4,44),(0xdf0e7,4,51),(5270,5,5),(10392,5,6),(10569,5,7),(10587,5,8),(10524,5,9),(10176,5,10),(10251,5,11),(10133,5,12),(5159,6,6),(10103,6,7),(10391,6,8),(10312,6,9),(10346,6,10),(10519,6,11),(10558,6,12),(5338,7,7),(10578,7,8),(10526,7,9),(9687,7,10),(9734,7,11),(9555,7,12),(0x3f964d,7,34),(0x1d4591,7,35),(0x787403,7,36),(0x306d57,7,45),(0x5e9295,7,48),(0x8a7c8,7,53),(5302,8,8),(10537,8,9),(10173,8,10),(10252,8,11),(10144,8,12),(5239,9,9),(10099,9,10),(10172,9,11),(10092,9,12),(5394,10,10),(10859,10,11),(11033,10,12),(5532,11,11),(11240,11,12),(0xb660e,11,32),(16643,11,43),(0x24f0e7,11,45),(0xd588b,11,48),(5722,12,12),(0x103161,12,32),(0x26551d,12,45),(0x7d959,12,48),(0x1b13c6,12,53),(17565,13,13),(0x1ed025,13,35),(0x5271e,13,44),(12533,13,47),(15626,13,51),(0x5330e,14,48),(0x80518,14,53),(0x69873,15,35),(7232,15,48),(75064,17,35),(0x483f6,21,35),(0x385ed,23,35),(10289,24,32),(0x8c5a0,24,36),(13968,24,43),(0x9aafe,24,45),(0x85622,24,48),(0x823b7,24,49),(0x2d793,25,34),(0x85941,25,49),(0x108562,29,36),(0x31e67,32,35),(0x141eed,32,36),(3698,32,39),(20153,32,43),(0x13925e,32,49),(37138,34,43),(0x2aa442,34,44),(71997,35,41),(43268,35,42),(0x7b8df,35,45),(0x1e3e81,35,50),(0x6150f,36,40),(95167,36,43),(0xf36fb,36,44),(0x25e5cc,36,46),(0x246763,36,50),(54944,38,49),(46505,38,53),(3054,39,43),(13538,39,45),(8497,39,53),(557,43,43),(72473,43,45),(0x73dc9,44,44),(0xb6403,45,49),(72521,46,48),(0xc22cc,47,47),(0xde299,47,48),(0x4eada,47,49),(0xb171b,47,53),(97687,48,48),(0x7997e,48,50),(0x2e367,49,50),(0xf04db,50,53),(0x1ad1a,51,51),(37137,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(563,![7,17,-17,12,40,-7,-13,23,-7,-7,15,-28,-26]),(500,![5,-8,18,36,-40,13,0,30,13,13,-19,-23,-31]),(228,![10,31,29,40,1,-15,-19,-37,-15,-15,-11,2,7])]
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
theorem conclusion : AffineWireTree.Solves t1863 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1863

namespace W113Vega13.C04.N1866
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1866
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1866.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xcfd7231a28595da0,0x1002100111100,[.raw 2 0x1fdf55f 28 0x293317d2e01962d0b2b06260a1d321c3c180a163c1104bf15012c02]⟩,⟨2,0x1aef3b5d73ad1992e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x133020c04012c02]⟩,⟨2,0x2b6cf27dafa28a00c,0x2110010001111,[.raw 2 0x35f7f55 8 0x134020132020604]⟩,⟨2,0x126962481774f81fe,0x1110210000110,[.raw 2 0x15f7fd7 19 0x13402330330012f012c01250624030f012802]⟩,⟨2,0x2e7c5bf8d0f37fe7c,0x100100111200,[.raw 2 0x37df57f 8 0x13302012e020604]⟩,⟨2,0x1c1df1568856511ca,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12e020133020604]⟩,⟨2,0x122773669ca02ca38,0x110211000110,[.raw 2 0x35f5fd7 17 0x192c012b01263224190901340132012806]⟩,⟨2,0x1b14cb7f655d26c9a,0x112011000111,[.raw 2 0x35f5fd5 30 0x3233322e692c012b192816200a1f021b021a0a190a18200e018719013102]⟩,⟨2,0xaccd5449fecc90e,0x110211001110,[.raw 2 0x35f5f57 17 0x192c012b012632243203190b0132020004]⟩,⟨2,0x7c65b04d6e738392,0x1000100111120,[.raw 2 0x1fdf55f 31 0x323401f031232d0b2b64242a2122203e190e172a100e0f460c02b619012c02]⟩,⟨2,0x18d615a546afeca0,0x1110010200110,[.raw 2 0x15f7fd7 21 0x13402330330012f012c0125062406230311012802]⟩,⟨2,0xb5f7ec5046dcaa1a,0x1012010000110,[.raw 2 0x1df7fd7 34 0x1300201873301822c052b021f021e021d381c021b041a021934173812021102981b]⟩,⟨2,0x66ce3cbf3b6a4958,0x1011010000210,[.raw 2 0x1d77ff7 10 0x1300201330206020006]⟩,⟨2,0x3d8e6075e6514680,0x1001000110120,[.raw 2 0x1f7f5df 32 0x2ac32192f102b012601c8232820281a28161e11460d039015012c0224020306]⟩,⟨2,0x27c0678873beb5248,0x1001001110021,[.raw 2 0x1f7d5fd 22 0x130012f0128022402230a01330130012c022402030a]⟩,⟨2,0x1e4015ddab197d76,0x1001001111021,[.raw 2 0x1f7d57d 22 0x130012f01280224022302030c01330130012c022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1866.length) := [(0x69a7c14e132f50a74,3,33),(0x2add282a278fd8098,3,38),(0x108ab9de1fc55fe160,4,4),(0x14dc99b4b7c934ef48,4,10),(0xabddf9d639a12b928,4,25),(0x69c273eefc3787538,4,29),(0x172c5d98cb1f19abe4,4,36),(0x1cd6932f2cbadd6b6,6,43),(0x31ffddd29257159c,7,10),(0x2351d37960d4960c84,7,36),(0xeb02f834758e9619e,7,48),(0xf468a0be5c4f2c4a8,10,34),(0x1a0997ceb552025ee,12,43),(0x75c7124e228ca12f6,13,49),(0xdda89ce4f1f9638,14,43),(0x390be3d3ce40a1882,14,49),(0x5965b6ec940b2c8ec,14,50),(0x772ba11cef81ed22a,14,52),(0xe28910631fed93a84,15,35),(0xaa76579304bbf8784,15,36),(0x657f623c4e7317bac,15,48),(0xd0d299a941488190,16,45),(0x4b834e13e8a54bd52,22,48),(0xcc81bf2891308c710,23,49),(0x5768a7f573f44d4a2,23,50),(0xbe62bb13a4be46ca,24,48),(0x1fffea205da85fc,25,25),(0x66b5a5487f28fcb50,25,35),(0x8653217d0be3710cc,25,36),(0x439c54eb9dc21ff7e,25,40),(0x7ed499b60a91d48c,25,45),(0x80234e732fd06f08,25,50),(0x11da08f7a1914a440c,26,35),(0x12ba25cd29727f799c,26,36),(0x8a86a906d147f4162,26,48),(0x3995fd998abcf7082,29,44),(0x503ed7eec9fd4c01e,29,51),(0x741b85c2fcf09d74,30,48),(0x378f240d0b747cd68,31,31),(0x46aa4f279d8a90e04,31,45),(0x13f9218fe909681bc6,31,48),(0x890aac75f0f11230c,32,35),(0x1059bf183f7f8bbdfc,32,36),(0x33331033c90d66,32,43),(0x4f898c3ba2406102,32,49),(0x4c21fee8c7bf1cbe2,32,51),(0xcb103481a38a24a80,33,35),(0xec8a77badb6a2dd30,33,36),(0xe3019dbccb5b16466,33,44),(0x87840e87833077f88,33,51),(0x41352fb2fdfc22882,33,52),(0x76ac86e32c1049970,34,36),(0x1eb787b2a5d1a7e5ae,34,46),(0x938981cd9d4e04562,35,48),(0x87668c89fd5af7e48,36,36),(0x726e4d1cae4898b3e,36,40),(0x8e83e5982ccd05976,36,45),(0x129c0aab4aead2a58e,36,46),(0x6a079240f63716b,38,43),(0xab274b50acf068a,39,43),(0x178968967ff07dae0,40,40),(0x17c28cfc55154fe,43,43),(0x5d0cf108c9cde213,43,47),(0x224c0ab22e205f5a9,43,50),(0x670cf298013be9f8,43,51),(0x1745997c7b8fe2a4f0,44,46),(0x157f12479efeeeaf26,45,49),(0x626f5c832dbc627e1,45,52),(0x3776493ed211c5242,47,47),(0x20f460928f898982,47,50),(0x7bbd8b6106b7a8aa,47,51),(0x12d138a1d57f6b3aba,47,52),(0x6dd0b487f0be185f4,48,51),(0x1ffc4463ed718f3644,49,51),(0x169962d10121cafbbf,51,52),(0x74aaea14bed543a5,52,52)]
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
theorem conclusion : AffineWireTree.Solves t1866 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1866

namespace W113Vega13.C04.N1867
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1867
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1867.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2c700,0x200100111100,[.raw 2 0x3fdf55f 8 0x13302012c020c04]⟩,⟨2,20387,0x100100211100,[.raw 2 0x37dfd5f 16 0x133020130012c012802240223020c0c]⟩,⟨2,0x367fb,0x100100111200,[.raw 2 0x37df57f 8 0x13302012e020604]⟩,⟨2,32230,0x1002100110100,[.raw 2 0x1fdf5df 35 0x2ac3402ac3305d53202ac2e03a92d112b052a1626321d321a780e08fe17012c020304]⟩,⟨2,60360,0x1002100111100,[.raw 2 0x1fdf55f 28 0x293317d2e01962d0b2b06260a1d321c3c180a163c1104bf15012c02]⟩,⟨2,0x1f245,0x1200100111100,[.raw 2 0x1fdf55f 8 0x133020c04012c02]⟩,⟨2,1590,0x1011010000211,[.raw 2 0x1d77ff5 8 0x12e020133020604]⟩,⟨2,44170,0x1012010000111,[.raw 2 0x1df7fd5 36 0x12e0203a93403a93301af3101c82f03a92c0227082664243223321e461207840306a019]⟩,⟨2,57189,0x1012010001111,[.raw 2 0x1df7f55 17 0x12e02030402340233012f012c0125030b]⟩,⟨2,14089,0x1112010000111,[.raw 2 0x15f7fd5 10 0x12e020b040134020304]⟩,⟨2,0x1e4db,0x1001001110021,[.raw 2 0x1f7d5fd 22 0x130012f0128022402230a01330130012c022402030a]⟩,⟨2,55400,0x110211000110,[.raw 2 0x35f5fd7 15 0x192c012b0126322419090131020004]⟩,⟨2,57661,0x110211000111,[.raw 2 0x35f5fd5 23 0x533052e052c14240220021f021b0219020e0f13013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1867.length) := [(15876,0,0),(30394,0,1),(30324,0,2),(31400,0,3),(31637,0,4),(31437,0,5),(31423,0,6),(31418,0,7),(31427,0,8),(31425,0,9),(31402,0,10),(31393,0,11),(31443,0,12),(15384,1,1),(31516,1,2),(31554,1,3),(30195,1,4),(31671,1,5),(31709,1,6),(31312,1,7),(31647,1,8),(31687,1,9),(31378,1,10),(31621,1,11),(31627,1,12),(15774,2,2),(31402,2,3),(31143,2,4),(31383,2,5),(31295,2,6),(31569,2,7),(31352,2,8),(31318,2,9),(31450,2,10),(31349,2,11),(31301,2,12),(15515,3,3),(31304,3,4),(31070,3,5),(31131,3,6),(31135,3,7),(31060,3,8),(31154,3,9),(31136,3,10),(31137,3,11),(31082,3,12),(92072,3,14),(0xe5e0e,3,15),(0x40946,3,21),(0xebe72,3,25),(0x6f620,3,26),(0x6fe29,3,27),(0x506c3c,3,35),(0x2a118,3,38),(15011,4,4),(31582,4,5),(31814,4,6),(30770,4,7),(31592,4,8),(31770,4,9),(31055,4,10),(31612,4,11),(31558,4,12),(0x5e018f,4,35),(0xb2ffd1,4,36),(0x635520,4,44),(15452,5,5),(31022,5,6),(31117,5,7),(30903,5,8),(31028,5,9),(31048,5,10),(31291,5,11),(31282,5,12),(15476,6,6),(31288,6,7),(31021,6,8),(30963,6,9),(31239,6,10),(30998,6,11),(31010,6,12),(52578,6,43),(15409,7,7),(31132,7,8),(31261,7,9),(30858,7,10),(31393,7,11),(31391,7,12),(3325,7,32),(0x1133bc,7,49),(15462,8,8),(31045,8,9),(31038,8,10),(31309,8,11),(31337,8,12),(15480,9,9),(31229,9,10),(31024,9,11),(31018,9,12),(15403,10,10),(31437,10,11),(31512,10,12),(15250,11,11),(30559,11,12),(15255,12,12),(69514,12,43),(0xcd6eb,12,51),(9845,13,33),(0xaeb88,13,36),(0x2dfe8,13,49),(16187,15,51),(0x3e097,16,45),(0x3b159,16,51),(5829,17,43),(523,18,43),(46985,18,45),(0x93198,18,48),(0x77a68,22,45),(2474,23,43),(66155,23,45),(0x97c36,23,49),(0x12a529,24,50),(765,25,33),(0x18e42,25,51),(99297,30,45),(0x11800f,31,31),(0x12dafb,31,35),(0x501c8,31,45),(0x3b70b1,31,48),(23119,31,49),(0x114d4b,31,50),(0x1ebd9c,31,52),(4265,32,36),(0x59401,32,45),(98711,32,48),(0x5662b,32,49),(0x1d2dd,32,51),(86210,33,35),(0x2aec2,33,36),(0x5d1a6,33,44),(67368,33,47),(0x174b8b,33,49),(0x294c4,33,50),(0x20c27,33,51),(0x3a944b,35,35),(0xc33707,35,36),(0x3c0f94,35,40),(7069,35,43),(0xb2ef9,35,45),(0xd1a36d,35,48),(0x115387,35,51),(0x5e60f1,35,52),(0x270b30,36,45),(0xb20a2,36,48),(0x9096a,36,51),(0x26f114,36,52),(33,38,43),(322,39,43),(3192,39,45),(31298,42,45),(22321,43,49),(26690,43,51),(0xdf355,44,52),(0x2af031,48,48),(0x4e1b11,48,50),(0x3a7ad9,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(836,![0,15,-12,0,40,-4,-13,17,-4,-12,12,-14,-14]),(76,![0,9,-6,0,23,-25,-6,-8,-25,-6,-22,40,40]),(2531,![2,0,2,0,-1,3,1,1,-4,-2,1,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t1867 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1867

namespace W113Vega13.C04.N1869
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1869
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1869.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1d903f7,0x1002100111100,[.raw 2 0x1fdf55f 28 0x293317d2e01962d0b2b06260a1d321c3c180a163c1104bf15012c02]⟩,⟨2,0x28c7f18,0x1002100110100,[.raw 2 0x1fdf5df 31 0x1af3403db3201af2d072b012a01263c200a1d3c1b3c0e03f415012c020304]⟩,⟨2,0x1a9eb59e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404012c02]⟩,⟨2,0x2c6908b,0x111021000011,[.raw 2 0x357dff5 8 0x12c020134022404]⟩,⟨2,0x38745d9,0x112011000011,[.raw 2 0x35f5ff5 28 0x12c020293317d2e01962d0b2b06260a1d321c3c180a163c1104bf15]⟩,⟨2,0x77a0efa,0x110211000111,[.raw 2 0x35f5fd5 27 0x192c012b64240a20021f0c1b0219020f0a0e280732005017013102]⟩,⟨2,0x35e970,0x112011001011,[.raw 2 0x35f5f75 31 0x12c02030401af3403db3201af2d072b012a01263c200a1d3c1b3c0e03f415]⟩,⟨2,0x396d618,0x1001200111000,[.raw 2 0x1f7f57f 27 0x13102192c012b64240a20021f0c1b0219020f0a0e280732005017]⟩,⟨2,0x150ba7f,0x1001200111001,[.raw 2 0x1f7f57d 15 0x131020004192c012b012632241909]⟩,⟨2,0x9b131ee,0x1012010000110,[.raw 2 0x1df7fd7 8 0x130020128020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1869.length) := [(0x9b00a,0,0),(0x1363e4,0,1),(0x13627e,0,2),(0x136342,0,3),(0x13647a,0,4),(0x136091,0,5),(0x136696,0,6),(0x13641c,0,7),(0x1360b1,0,8),(0x1361f2,0,9),(0x136771,0,10),(0x136627,0,11),(0x136091,0,12),(0x9b02e,1,1),(0x13648c,1,2),(0x1362b4,1,3),(0x136122,1,4),(0x13656b,1,5),(0x13635e,1,6),(0x1361fa,1,7),(0x1364fd,1,8),(0x1364c6,1,9),(0x13622b,1,10),(0x136547,1,11),(0x135fd9,1,12),(0x9b0e7,2,2),(0x1362ac,2,3),(0x136418,2,4),(0x136151,2,5),(0x13629a,2,6),(0x1366a8,2,7),(0x1360f7,2,8),(0x13620c,2,9),(0x1365af,2,10),(0x13618f,2,11),(0x13672f,2,12),(0x9b1c0,3,3),(0x12986a61d,3,4),(0x136301,3,5),(0x136367,3,6),(0x13633a,3,7),(0x136338,3,8),(0x13632a,3,9),(0x136371,3,10),(0x13635e,3,11),(0x136313,3,12),(0x20860c81,3,13),(0x1cc5695b,3,14),(0xdcacce9,3,17),(0x31f9a66,3,26),(0x39cbdd2e,3,27),(0x4575b87f,3,31),(0x85aa50e,3,33),(0x23ff5a86,3,47),(0x9b251,4,4),(0x1367cc,4,5),(0x1360ba,4,6),(0x1360fa,4,7),(0x1367fd,4,8),(0x136641,4,9),(0x135f47,4,10),(0x136101,4,11),(0x1358f3,4,12),(0xfdef43ff,4,36),(0x159384be,4,48),(0x9b15f,5,5),(0x136184,5,6),(0x135fef,5,7),(0x1362d2,5,8),(0x13616e,5,9),(0x13612d,5,10),(0x136176,5,11),(0x1366cf,5,12),(0x9b47a,6,6),(0x1362a4,6,7),(0x136197,6,8),(0x136335,6,9),(0x1360f3,6,10),(0x1365df,6,11),(0x13623b,6,12),(0x9b2bc,7,7),(0x135ff2,7,8),(0x136203,7,9),(0x136b4b,7,10),(0x1365fb,7,11),(0x136435,7,12),(0xa32d4c58,7,45),(0x9b17b,8,8),(0x136177,8,9),(0x13613e,8,10),(0x136188,8,11),(0x1366d4,8,12),(0x9b0ad,9,9),(0x13634a,9,10),(0x136213,9,11),(0x13668e,9,12),(0x9b524,10,10),(0x136292,10,11),(0x1362a6,10,12),(0x4e058ccb,10,36),(0x3479a614,10,52),(0x9b0f3,11,11),(0x13653e,11,12),(0x2c9c220d,11,45),(0x139276bb,11,49),(0x9afc6,12,12),(0x37eedf59,12,35),(0x43f39f55,13,35),(0xcec400,14,43),(0x2735c203,15,35),(0xf54794,15,43),(0x646a7f,15,51),(0x1493af,17,43),(0x3371cc9a,18,35),(0xb1ef53,20,43),(0x13f9bb13,21,35),(0xb11db9,21,43),(0xa4d3aab,23,35),(0xc89b9112,24,36),(0xa256a4,24,43),(0x28c62960,26,35),(0xf5b3a6,27,43),(0xd8476ea,28,35),(0x261a6f9a,28,36),(0x139225ab,30,35),(0x458dc409,31,35),(0x6547a6,31,43),(0x14bff23,31,49),(0x185db5fc,32,36),(0xa6e0c0,32,43),(0x1f6383f,32,44),(0xf2a7af9,32,48),(0x316312af,32,49),(0x47383a6c,33,35),(0xc2e3000d,33,36),(0x2630443f,33,49),(0xfdfed99d,34,36),(0x593e616,34,40),(0x225f230c,34,51),(0x27e66eb4,34,52),(0x36c0500,35,39),(0x24d8d88,35,41),(0x56248b8f,36,40),(0x1c3ac66,36,41),(0x3e0bb8ef,36,50),(0x5f91763,40,44),(0x566d95c4,40,49),(0x82f65e5,40,50),(0x2a904,42,43),(0xe397ab,43,45),(0x2a05f7ad,45,48),(0xc98374e,45,49),(0x2da1cf51,46,52),(0x5351ba82,47,49),(0x9629b25,48,51),(0x73e1a4d,48,52),(0x10146ed61,49,52),(0x1e140d6,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1641,![5,10,-9,0,40,-3,-13,22,-3,-3,16,-29,-29]),(0x20bf4,![13,10,-16,0,11,5,28,-28,5,5,-34,13,-40]),(0x1f309,![4,-28,24,0,-40,12,27,-10,12,20,-19,-5,-14]),(0x2cb10ea,![2,1,-1,0,1,-1,1,-4,-1,0,-2,3,1]),(1939,![17,7,-6,0,8,-9,9,-40,-9,3,-21,35,10]),(0xc8ca0,![32,4,13,0,-23,-36,35,32,-36,-7,40,26,-1]),(0x6422c,![7,30,-26,0,40,-18,-7,29,-18,-18,11,-36,24]),(0x13512b,![27,11,-12,0,15,-7,28,-36,-7,-7,-40,12,15]),(0x6ed72,![4,-5,1,0,-25,17,4,5,17,17,1,-17,-40]),(0x24175,![21,40,-40,0,31,-2,-25,39,-2,-2,-22,-27,-11]),(0xc83cf,![11,6,5,0,-27,-12,8,40,-12,-12,37,-1,9]),(0x6967c,![15,-19,18,0,-37,25,-9,23,25,25,-19,-10,-40]),(0x4c42f,![40,-1,4,0,-7,-2,9,-16,-2,-2,-25,-4,22])]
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
theorem conclusion : AffineWireTree.Solves t1869 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1869

namespace W113Vega13.C04.N1870
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1870
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1870.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x40641461c5b09e6a2,0x1002100111100,[.raw 2 0x1fdf55f 28 0x293317d2e01962d0b2b06260a1d321c3c180a163c1104bf15012c02]⟩,⟨2,0x38a0acac8bab456fa,0x112011000011,[.raw 2 0x35f5ff5 28 0x12c020293317d2e01962d0b2b06260a1d321c3c180a163c1104bf15]⟩,⟨2,0x21c1a6c401243d86a,0x110201001111,[.raw 2 0x35fdf55 27 0x19340530142e012b02210a200c1f02160c12280337150132020704]⟩,⟨2,0x2693eae66c99f3d90,0x110201001110,[.raw 2 0x35fdf57 17 0x1934012b01263203190901320207020006]⟩,⟨2,0x7d635946040ee582,0x1000100111120,[.raw 2 0x1fdf55f 27 0x1431052d012b0a240421022006190410020f0a0c0a031e17012c02]⟩,⟨2,0xbd89673a4158f17c,0x1001010110120,[.raw 2 0x1f775df 25 0xd2b0129072602ac220a1a3c193c183c0d02c5110134020304]⟩,⟨2,0x997fab69970c9a2,0x1001210110100,[.raw 2 0x1f775df 27 0x3232012b0a20021b02190c18020f0a0e5a07320037150134020304]⟩,⟨2,0x1804cbc4df66f6692,0x1001210110001,[.raw 2 0x1f775fd 17 0x13202070200061934012b012632031909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1870.length) := [(0x9a5f9ad85c747bb90,3,15),(0x4f1fdb33a2b7fd520,3,33),(0x10fc0082f2f447fa,3,47),(0x67cf2d0bc47eb9cc8,7,22),(0x36e05ba58cf10acd0,7,29),(0x47ed13e6ba58009a,7,41),(0x5d7b5d38df6d6d18,11,14),(0x47288b9ab6526fb0,12,43),(0x2a5550fb5f6cef3c0,13,13),(0x3a042976195ff0b8,13,15),(0x115db5460a43f84b4,13,22),(0x10b87c1bc433e9f5b8,13,35),(0x61b65e70fd8ef6ea,13,48),(0x39706f07e994cc580,13,49),(0xdad0d62cddbbf065c,13,52),(0xe44d184ecda47cf0,14,15),(0x10a6bb09f7477a6bb4,14,35),(0xa564a118eda654f8,14,49),(0x51ae64e6123abbd72,14,52),(0x1ada9bdf794295700,15,31),(0x28fabe61ba01a8904,15,32),(0x1c2e94b26701c37e0,15,46),(0x18794ae8c61f91c8a,15,48),(0x232e337b97418358,16,32),(0x12214cf4e7edfb398,16,35),(0x22f33511c9a6f61e,16,43),(0xa695203b01b5b704,16,45),(0x155f4cb7c2e3a158,17,45),(0x1b1c0c21988c81f4,18,43),(0x3dbb3cd3610e76a16,18,45),(0x14d2a4076036b6e08,21,36),(0x15a34c824ab27916,22,43),(0x9a704481a4e261b4a,23,50),(0x19ce5a655a4f5ca70,24,24),(0x1ca9366e60b67207a,24,45),(0x7382b79ecdbaf84a6,24,48),(0x43f4574c18ef8ca62,24,50),(0x2913183e1d5c02150,25,32),(0x34a7df9b2d215546a,25,48),(0x47f9e732166adf51c,25,50),(0x2697e6b6171d1eee4,25,52),(0x30fe937e70ced9dc,26,32),(0x68e51387a471fe1ec,26,35),(0x73424793895d16a54,26,45),(0xa9fab9eecbe69236,26,48),(0x15e909c3303e810bc,27,35),(0x21cbd259eded3d514,27,36),(0x16d261e75da1d6232,27,50),(0x305ec5ba01a5cd0fe,27,52),(0x3d0ad05eac011e388,28,36),(0x1e0a43bb4ad24439c,30,32),(0x4413df6389c94bd32,31,45),(0x34de393669c462f9c,31,48),(0x7c794db023c54bac8,31,50),(0x232e337b97418358,32,33),(0x42ab1ea37fb98468c,32,34),(0x7913164e37854102,32,43),(0x347185fff07e47938,32,47),(0x12e0be82eb6bbbcd5e,32,49),(0xe573f758a429667ca,32,52),(0x72d559143fdb8e794,33,35),(0x95a192c99d5fd7060,33,36),(0xfa9dd4b16ef58664,35,38),(0xe090aea0fd5c3f50,35,39),(0x19ea9df01cde667aa,35,41),(0x13670ea31f5954ca,35,43),(0xaba4b968af428368,36,38),(0x47b5911b0026cba,38,49),(0x6b3ca2db1c474f18,38,50),(0x64bb263c16ed6b7,39,43),(0x67eaa9fe70f3eea7,39,45),(0x20b3f92aee43e5e0,41,44),(0xb74708532cbd5aa,43,43),(0x219e5888c9ae4083,43,47),(0xca0ece91e0c4c36c,43,49),(0x2077b5c2ae0a5e6,43,50),(0x19a02d22b98c6901,43,51),(0x13d12947cee972124,43,52),(0x7913772a90371e8a7,44,52),(0x5c84fe5d88258dd39,45,45),(0x7bce2bb767c7266ae,47,47),(0x7bce2bb767c7266ae,47,48),(0xa470bf5182f4a40f4,47,49)]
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
theorem conclusion : AffineWireTree.Solves t1870 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1870

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve1870 : AffineWireTree.Solves t1870 goal := N1870.conclusion
theorem solve1869 : AffineWireTree.Solves t1869 goal := N1869.conclusion
theorem solve1868 : AffineWireTree.Solves t1868 goal := AffineWireTree.combine t1868 l1868 goal solve1869 solve1870
theorem solve1867 : AffineWireTree.Solves t1867 goal := N1867.conclusion
theorem solve1866 : AffineWireTree.Solves t1866 goal := N1866.conclusion
theorem solve1865 : AffineWireTree.Solves t1865 goal := AffineWireTree.combine t1865 l1865 goal solve1866 solve1867
theorem solve1864 : AffineWireTree.Solves t1864 goal := AffineWireTree.combine t1864 l1864 goal solve1865 solve1868
theorem solve1863 : AffineWireTree.Solves t1863 goal := N1863.conclusion
theorem solve1862 : AffineWireTree.Solves t1862 goal := N1862.conclusion
theorem solve1861 : AffineWireTree.Solves t1861 goal := N1861.conclusion
theorem solve1860 : AffineWireTree.Solves t1860 goal := AffineWireTree.combine t1860 l1860 goal solve1861 solve1862
theorem solve1859 : AffineWireTree.Solves t1859 goal := AffineWireTree.combine t1859 l1859 goal solve1860 solve1863
theorem solve1858 : AffineWireTree.Solves t1858 goal := N1858.conclusion
theorem solve1857 : AffineWireTree.Solves t1857 goal := AffineWireTree.combine t1857 l1857 goal solve1858 solve1859
theorem solve1856 : AffineWireTree.Solves t1856 goal := N1856.conclusion
theorem solve1855 : AffineWireTree.Solves t1855 goal := N1855.conclusion
theorem solve1854 : AffineWireTree.Solves t1854 goal := AffineWireTree.combine t1854 l1854 goal solve1855 solve1856
theorem solve1853 : AffineWireTree.Solves t1853 goal := AffineWireTree.combine t1853 l1853 goal solve1854 solve1857
theorem solve1852 : AffineWireTree.Solves t1852 goal := AffineWireTree.combine t1852 l1852 goal solve1853 solve1864
theorem solve1851 : AffineWireTree.Solves t1851 goal := N1851.conclusion
theorem solve1850 : AffineWireTree.Solves t1850 goal := N1850.conclusion
theorem solve1849 : AffineWireTree.Solves t1849 goal := AffineWireTree.combine t1849 l1849 goal solve1850 solve1851
theorem solve1848 : AffineWireTree.Solves t1848 goal := N1848.conclusion
theorem solve1847 : AffineWireTree.Solves t1847 goal := AffineWireTree.combine t1847 l1847 goal solve1848 solve1849
theorem solve1846 : AffineWireTree.Solves t1846 goal := N1846.conclusion
theorem solve1845 : AffineWireTree.Solves t1845 goal := AffineWireTree.combine t1845 l1845 goal solve1846 solve1847
theorem solve1844 : AffineWireTree.Solves t1844 goal := N1844.conclusion
theorem solve1843 : AffineWireTree.Solves t1843 goal := N1843.conclusion
theorem solve1842 : AffineWireTree.Solves t1842 goal := AffineWireTree.combine t1842 l1842 goal solve1843 solve1844
theorem solve1841 : AffineWireTree.Solves t1841 goal := N1841.conclusion
theorem solve1840 : AffineWireTree.Solves t1840 goal := AffineWireTree.combine t1840 l1840 goal solve1841 solve1842
theorem solve1839 : AffineWireTree.Solves t1839 goal := N1839.conclusion
theorem solve1838 : AffineWireTree.Solves t1838 goal := AffineWireTree.combine t1838 l1838 goal solve1839 solve1840
theorem solve1837 : AffineWireTree.Solves t1837 goal := N1837.conclusion
theorem solve1836 : AffineWireTree.Solves t1836 goal := N1836.conclusion
theorem solve1835 : AffineWireTree.Solves t1835 goal := N1835.conclusion
theorem solve1834 : AffineWireTree.Solves t1834 goal := N1834.conclusion
theorem solve1833 : AffineWireTree.Solves t1833 goal := AffineWireTree.combine t1833 l1833 goal solve1834 solve1835
theorem solve1832 : AffineWireTree.Solves t1832 goal := N1832.conclusion
theorem solve1831 : AffineWireTree.Solves t1831 goal := N1831.conclusion
theorem solve1830 : AffineWireTree.Solves t1830 goal := N1830.conclusion
theorem solve1829 : AffineWireTree.Solves t1829 goal := N1829.conclusion
theorem solve1828 : AffineWireTree.Solves t1828 goal := AffineWireTree.combine t1828 l1828 goal solve1829 solve1830
theorem solve1827 : AffineWireTree.Solves t1827 goal := AffineWireTree.combine t1827 l1827 goal solve1828 solve1831
theorem solve1826 : AffineWireTree.Solves t1826 goal := N1826.conclusion
theorem solve1825 : AffineWireTree.Solves t1825 goal := AffineWireTree.combine t1825 l1825 goal solve1826 solve1827
theorem solve1824 : AffineWireTree.Solves t1824 goal := AffineWireTree.combine t1824 l1824 goal solve1825 solve1832
theorem solve1823 : AffineWireTree.Solves t1823 goal := N1823.conclusion
theorem solve1822 : AffineWireTree.Solves t1822 goal := AffineWireTree.combine t1822 l1822 goal solve1823 solve1824
theorem solve1821 : AffineWireTree.Solves t1821 goal := N1821.conclusion
theorem solve1820 : AffineWireTree.Solves t1820 goal := AffineWireTree.combine t1820 l1820 goal solve1821 solve1822
theorem solve1819 : AffineWireTree.Solves t1819 goal := N1819.conclusion
theorem solve1818 : AffineWireTree.Solves t1818 goal := AffineWireTree.combine t1818 l1818 goal solve1819 solve1820
theorem solve1817 : AffineWireTree.Solves t1817 goal := AffineWireTree.combine t1817 l1817 goal solve1818 solve1833
theorem solve1816 : AffineWireTree.Solves t1816 goal := N1816.conclusion
theorem solve1815 : AffineWireTree.Solves t1815 goal := AffineWireTree.combine t1815 l1815 goal solve1816 solve1817
theorem solve1814 : AffineWireTree.Solves t1814 goal := AffineWireTree.combine t1814 l1814 goal solve1815 solve1836
theorem solve1813 : AffineWireTree.Solves t1813 goal := AffineWireTree.combine t1813 l1813 goal solve1814 solve1837
theorem solve1812 : AffineWireTree.Solves t1812 goal := AffineWireTree.combine t1812 l1812 goal solve1813 solve1838
theorem solve1811 : AffineWireTree.Solves t1811 goal := AffineWireTree.combine t1811 l1811 goal solve1812 solve1845
theorem solve1810 : AffineWireTree.Solves t1810 goal := N1810.conclusion
theorem solve1809 : AffineWireTree.Solves t1809 goal := N1809.conclusion
theorem solve1808 : AffineWireTree.Solves t1808 goal := AffineWireTree.combine t1808 l1808 goal solve1809 solve1810
theorem solve1807 : AffineWireTree.Solves t1807 goal := AffineWireTree.combine t1807 l1807 goal solve1808 solve1811
theorem solve1806 : AffineWireTree.Solves t1806 goal := N1806.conclusion
theorem solve1805 : AffineWireTree.Solves t1805 goal := N1805.conclusion
theorem solve1804 : AffineWireTree.Solves t1804 goal := AffineWireTree.combine t1804 l1804 goal solve1805 solve1806
theorem solve1803 : AffineWireTree.Solves t1803 goal := AffineWireTree.combine t1803 l1803 goal solve1804 solve1807
theorem solve1802 : AffineWireTree.Solves t1802 goal := N1802.conclusion
theorem solve1801 : AffineWireTree.Solves t1801 goal := N1801.conclusion
theorem solve1800 : AffineWireTree.Solves t1800 goal := AffineWireTree.combine t1800 l1800 goal solve1801 solve1802
theorem solve1799 : AffineWireTree.Solves t1799 goal := N1799.conclusion
theorem solve1798 : AffineWireTree.Solves t1798 goal := AffineWireTree.combine t1798 l1798 goal solve1799 solve1800
theorem solve1797 : AffineWireTree.Solves t1797 goal := AffineWireTree.combine t1797 l1797 goal solve1798 solve1803
theorem solve1796 : AffineWireTree.Solves t1796 goal := AffineWireTree.combine t1796 l1796 goal solve1797 solve1852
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
    have v1794 : Valid t1794 x := by
      refine push_valid 38 t1793 ⟨l1793, false⟩ x v1793 ?_
      change 0 ≤ evalLinear l1793 x
      rw [e1793]
      exact hpos 5767 (by decide)
    have e1794 : evalLinear l1794 x = signedMass w 6739 := eval_mask w 6739 l1794 (by decide +kernel)
    have v1795 : Valid t1795 x := by
      refine push_valid 38 t1794 ⟨l1794, false⟩ x v1794 ?_
      change 0 ≤ evalLinear l1794 x
      rw [e1794]
      exact hpos 6739 (by decide)
    have e1795 : evalLinear l1795 x = signedMass w 5766 := eval_mask w 5766 l1795 (by decide +kernel)
    have v1796 : Valid t1796 x := by
      refine push_valid 38 t1795 ⟨l1795, false⟩ x v1795 ?_
      change 0 ≤ evalLinear l1795 x
      rw [e1795]
      exact hpos 5766 (by decide)
    exact solve1796 x (fun j => hw.nonneg _) (weights_mass w hw) v1796
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
