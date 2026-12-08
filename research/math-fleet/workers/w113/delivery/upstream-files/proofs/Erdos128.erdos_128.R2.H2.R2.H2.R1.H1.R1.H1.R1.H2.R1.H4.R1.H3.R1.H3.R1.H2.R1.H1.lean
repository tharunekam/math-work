import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
def t2282 := AffineClosure.positive t2281 l2281
def l2282 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2283 := AffineClosure.positive t2282 l2282
def l2283 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t2325 := AffineClosure.negative t2283 l2283
def l2325 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2326 := AffineClosure.positive t2325 l2325
def l2326 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2327 := AffineClosure.positive t2326 l2326
def l2327 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2328 := AffineClosure.positive t2327 l2327
def l2328 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t2329 := AffineClosure.positive t2328 l2328
def t2330 := AffineClosure.negative t2328 l2328
def l2330 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,1]
def t2331 := AffineClosure.positive t2330 l2330
def l2331 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t2332 := AffineClosure.positive t2331 l2331
def l2332 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t2333 := AffineClosure.positive t2332 l2332
def t2334 := AffineClosure.negative t2332 l2332
def t2335 := AffineClosure.negative t2331 l2331
def t2336 := AffineClosure.negative t2330 l2330
def l2336 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,1,-1,1,1]
def t2337 := AffineClosure.positive t2336 l2336
def l2337 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t2338 := AffineClosure.positive t2337 l2337
def l2338 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t2339 := AffineClosure.positive t2338 l2338
def t2340 := AffineClosure.negative t2338 l2338
def t2341 := AffineClosure.negative t2337 l2337
def t2342 := AffineClosure.negative t2336 l2336
def l2342 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t2343 := AffineClosure.positive t2342 l2342
def l2343 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t2344 := AffineClosure.positive t2343 l2343
def t2345 := AffineClosure.negative t2343 l2343
def t2346 := AffineClosure.negative t2342 l2342
def t2347 := AffineClosure.negative t2327 l2327
def l2347 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t2348 := AffineClosure.positive t2347 l2347
def l2348 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2349 := AffineClosure.positive t2348 l2348
def l2349 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t2350 := AffineClosure.positive t2349 l2349
def t2351 := AffineClosure.negative t2349 l2349
def t2352 := AffineClosure.negative t2348 l2348
def t2353 := AffineClosure.negative t2347 l2347
def l2353 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,1]
def t2354 := AffineClosure.positive t2353 l2353
def l2354 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t2355 := AffineClosure.positive t2354 l2354
def t2356 := AffineClosure.negative t2354 l2354
def l2356 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,1,-1,-1,-1,-1]
def t2357 := AffineClosure.positive t2356 l2356
def l2357 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t2358 := AffineClosure.positive t2357 l2357
def t2359 := AffineClosure.negative t2357 l2357
def t2360 := AffineClosure.negative t2356 l2356
def l2360 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t2361 := AffineClosure.positive t2360 l2360
def l2361 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2362 := AffineClosure.positive t2361 l2361
def t2363 := AffineClosure.negative t2361 l2361
def t2364 := AffineClosure.negative t2360 l2360
def l2364 : Linear 13 := ![1,-1,1,-1,-1,1,-1,1,-1,1,1,-1,1]
def t2365 := AffineClosure.positive t2364 l2364
def l2365 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t2366 := AffineClosure.positive t2365 l2365
def t2367 := AffineClosure.negative t2365 l2365
def t2368 := AffineClosure.negative t2364 l2364
def t2369 := AffineClosure.negative t2353 l2353
def l2369 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2370 := AffineClosure.positive t2369 l2369
def l2370 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t2371 := AffineClosure.positive t2370 l2370
def t2372 := AffineClosure.negative t2370 l2370
def t2373 := AffineClosure.negative t2369 l2369
def l2373 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,1,1]
def t2374 := AffineClosure.positive t2373 l2373
def l2374 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,1,1,-1,1]
def t2375 := AffineClosure.positive t2374 l2374
def l2375 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2376 := AffineClosure.positive t2375 l2375
def t2377 := AffineClosure.negative t2375 l2375
def t2378 := AffineClosure.negative t2374 l2374
def t2379 := AffineClosure.negative t2373 l2373
def l2379 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2380 := AffineClosure.positive t2379 l2379
def l2380 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,1,-1,1]
def t2381 := AffineClosure.positive t2380 l2380
def l2381 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t2382 := AffineClosure.positive t2381 l2381
def t2383 := AffineClosure.negative t2381 l2381
def t2384 := AffineClosure.negative t2380 l2380
def l2384 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t2385 := AffineClosure.positive t2384 l2384
def t2386 := AffineClosure.negative t2384 l2384
def t2387 := AffineClosure.negative t2379 l2379
def l2387 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,1,-1,1]
def t2388 := AffineClosure.positive t2387 l2387
def t2389 := AffineClosure.negative t2387 l2387
def l2389 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t2390 := AffineClosure.positive t2389 l2389
def l2390 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t2391 := AffineClosure.positive t2390 l2390
def t2392 := AffineClosure.negative t2390 l2390
def l2392 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,-1,-1,1]
def t2393 := AffineClosure.positive t2392 l2392
def l2393 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,-1]
def t2394 := AffineClosure.positive t2393 l2393
def t2395 := AffineClosure.negative t2393 l2393
def t2396 := AffineClosure.negative t2392 l2392
def t2397 := AffineClosure.negative t2389 l2389
end W113Vega13.C04

namespace W113Vega13.C04.N2329
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2329
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2329.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1ed6d,0x210010000111,[.raw 2 0x3df7fd5 10 0x13402012e020c020906]⟩,⟨2,0x24ae1,0x110010000112,[.raw 2 0x35f7fd7 8 0x134020128020c04]⟩,⟨2,0x2046a,0x110020000111,[.raw 2 0x35fffd5 8 0x134020131020604]⟩,⟨2,0x1ae35,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x3d324,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x2ac35,0x1000010101120,[.raw 2 0x1ff775f 24 0x135020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,4041,0x1001121111000,[.raw 2 0x1f5d57f 8 0x131020604013402]⟩,⟨2,11885,0x1201101111000,[.raw 2 0x1f5d57f 10 0x12e020c020906013402]⟩,⟨2,3572,0x100101211000,[.raw 2 0x37ddd7f 17 0x12e0205330a22021d0218021604150f0d]⟩,⟨2,35793,0x111101010021,[.raw 2 0x355ddfd 24 0x329012702261e21661d0a1b141a0a160a12029813013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2329.length) := [(39312,0,0),(76771,0,1),(76030,0,2),(78877,0,3),(79507,0,4),(77531,0,5),(78073,0,6),(77901,0,7),(77546,0,8),(77531,0,9),(78455,0,10),(77586,0,11),(78264,0,12),(38356,1,1),(77369,1,2),(78654,1,3),(79246,1,4),(77954,1,5),(76898,1,6),(78296,1,7),(78117,1,8),(78202,1,9),(77310,1,10),(77823,1,11),(77813,1,12),(39511,2,2),(77487,2,3),(76755,2,4),(78392,2,5),(77875,2,6),(78418,2,7),(78462,2,8),(78446,2,9),(77605,2,10),(78011,2,11),(77673,2,12),(38514,3,3),(77604,3,4),(77801,3,5),(77154,3,6),(78275,3,7),(77843,3,8),(77799,3,9),(77764,3,10),(76846,3,11),(76906,3,12),(0x7621e,3,36),(39357,4,4),(76698,4,5),(77648,4,6),(77300,4,7),(77445,4,8),(76894,4,9),(77347,4,10),(77861,4,11),(78519,4,12),(38946,5,5),(79042,5,6),(77666,5,7),(77867,5,8),(77555,5,9),(78546,5,10),(77732,5,11),(77723,5,12),(38012,6,6),(78076,6,7),(77522,6,8),(79315,6,9),(77692,6,10),(78123,6,11),(77179,6,12),(38244,7,7),(77216,7,8),(77610,7,9),(77642,7,10),(78958,7,11),(78363,7,12),(38853,8,8),(77908,8,9),(77273,8,10),(78429,8,11),(77757,8,12),(38583,9,9),(78494,9,10),(77616,9,11),(77851,9,12),(39460,10,10),(78061,10,11),(77735,10,12),(0xa6d0f,10,24),(0x769d8,10,45),(38268,11,11),(77357,11,12),(0x6df788,12,12),(0x1db41e,12,35),(5188,12,43),(0x103313,12,45),(0x12466a,12,46),(0xe9626,12,47),(0x4e676,13,36),(91703,14,52),(0xaa7e0,15,47),(15630,16,47),(34294,17,47),(0x33cfb,18,46),(0x21efd,18,47),(0x236f4,19,47),(3099,20,38),(0x30909,21,49),(0x2f941,21,53),(8470,22,38),(0x38df7,22,46),(49588,23,29),(42686,23,36),(0x248fb,23,44),(0x7b2b8,23,47),(0x5beb7,23,49),(0x2d192,23,53),(0x2c513,24,36),(0x19d8e,24,44),(0x2e6e5,24,53),(56817,25,29),(0x4bd11,26,47),(0x7ad65,29,36),(56507,29,43),(0xc6ea7,29,45),(0x347c9,29,46),(0x3087b,32,36),(22087,32,39),(74055,32,52),(0x2cb16,33,47),(0x93661,35,46),(0x365fc,35,53),(56859,36,38),(0x246f13,36,40),(0x38534d,36,44),(0x1177fd,36,49),(0x37d818,36,52),(31,37,43),(0x2a8a9,37,48),(118,38,42),(5138,38,43),(1290,38,44),(1188,38,48),(14923,39,40),(3309,39,43),(887,39,48),(11551,39,50),(25202,39,52),(0x37d31,40,49),(0x361a3,40,53),(54901,43,49),(54305,43,51),(54074,43,53),(0x3173ef,44,48),(32964,45,46),(0x45c0d,45,47),(0x388532,45,53),(13912,46,47),(0x406e5,47,53),(0x639dc,48,49),(0x798e6,48,53),(0xe40db,50,53),(0x4cef0,52,52),(1139,52,53),(0x134586,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1215,![7,-3,3,16,-4,11,-26,-33,-20,17,-13,40,8]),(710,![15,17,-16,-2,40,-23,-14,-1,-2,-17,-15,-2,17]),(69,![5,14,-13,36,2,-2,-7,-6,11,-4,2,-6,-40]),(196,![5,-18,-8,-18,12,18,-40,23,3,25,-7,-12,-16]),(50,![27,-12,-26,6,6,8,9,0,-14,6,40,-1,8])]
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
theorem conclusion : AffineWireTree.Solves t2329 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2329

namespace W113Vega13.C04.N2333
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2333
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2333.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x2da900ce5b4b192d9ab153a,0x110020000111,[.raw 2 0x35fffd5 8 0x134020131020604]⟩,⟨2,0x3b2a222f4afa9b626eda8d2,0x110010000112,[.raw 2 0x35f7fd7 8 0x134020128020c04]⟩,⟨2,0x1a2aa2bc5a8392fd34a1c7a,0x210010000111,[.raw 2 0x3df7fd5 10 0x13402012e020c020906]⟩,⟨2,0x20bf934a0534efe5ef1c266,0x110010000211,[.raw 2 0x35f7ff5 13 0x13402012b19280126320c1909]⟩,⟨2,0x3779c6e62cf1dee9ea340,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x25b0b98ca12119b3c7c038c,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202013102]⟩,⟨2,0x7d7bce7a2b8ace3e61abac,0x1110001020011,[.raw 2 0x15fdff5 27 0x138020c04053819341431192c012b19280820021e021c1a183715]⟩,⟨2,0x140cf8e56bd8a0fdf3cb22,0x1200100111100,[.raw 2 0x1fdf55f 13 0x1937012b012632221909012c02]⟩,⟨2,0x67edd3193a313a83bfc65ae,0x110001020011,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x359157e70447f1b13e84ee4,0x110010000121,[.raw 2 0x35f7fdd 17 0x1340219381931012b19280127320c190d]⟩,⟨2,0x1b6bfb4ac8c238063e4b396,0x1110100001120,[.raw 2 0x15dff5f 27 0x13602053819341431192c012b19280820021e021c161904183717]⟩,⟨2,0x1b714c25c11045f2e3ba70c,0x111011000021,[.raw 2 0x3575ffd 36 0x12c02193805d53603f43103db2f05d52e03f42d312b09295a215a1a02a21964140da419]⟩,⟨2,0x34f9ec2754e7847a4870ede,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x2c2233bf19231e66a3b03c4,0x1200101011001,[.raw 2 0x1fddd7d 13 0x13702192c012b012632221909]⟩,⟨2,0x564e939d0db801c664e91d4,0x110001010021,[.raw 2 0x35fddfd 25 0x1380203a931112b062a06273c1f0a1a32160a143c1203c213]⟩,⟨2,0x50acd4ce44de47dbdf25640,0x100101211000,[.raw 2 0x37ddd7f 21 0x12e0219351933012b012932220a18141614156411]⟩,⟨2,0xadbf644a3ed336973324c,0x200101111000,[.raw 2 0x3fdd57f 8 0x12e020133020904]⟩,⟨2,0x14181f5264ae6e4705668d0,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013002]⟩,⟨2,0x477fdc3666b3316ef2b960,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13102013202]⟩,⟨2,0x2164fb70a6c5e8f5afa3a88,0x1200010101110,[.raw 2 0x1ff7757 17 0x193719341931012b01273223190d013502]⟩,⟨2,0x3dfcc801d4e2c8be6b1701c,0x1011010200111,[.raw 2 0x1d77fd5 21 0x19351933012b012932220a18141614156411012e02]⟩,⟨2,0x2c4f7470b0ef2e4c5ceebce,0x101011020011,[.raw 2 0x3775ff5 29 0x1e3819370a351934232e5a2c022b041a0a1920180612040d4b19012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2333.length) := [(0x126b1b5f896464e4a9cb8e4,13,22),(0x38db24860abec522633188,13,43),(0x87bc56dc0ea9c00178fa320,13,55),(0x1dbe79fb31c8a21cc3398,14,39),(0x974815bb189f3702e7902ac,14,56),(0x68965c8bf26859cf1b3637c,15,35),(0xd887d3945ef21ed047fb4,15,43),(0x3bb96c5096b207afa6e6fe8,15,47),(0xb6fe1f56f986a1a999b2e4,16,22),(0x31ddbd7192e2ef4f5476ee8,16,47),(0x208a9142ee48f90f4f26ef4,16,55),(0xccc02345c3c20533cf9c0c,17,43),(0x185797dd6f62418d69b23754,17,46),(0x30bf6a1431b41190459dbd0,18,18),(0x1c0299f66a2ac68b28c6d2da,18,54),(0xd904b035e011db113477eb2,19,56),(0x62eeab4cbdcbcacb7a694cc,20,31),(0x311ab72cc2b0dcb8f7151b4,21,25),(0x490e043875b34f897d0024a,21,37),(0x88a2bbb7809981659ac8ac,21,39),(0x52c42be76b4ad9d1587420,21,41),(0x50c99d3605bf9f4e7733460,22,22),(0x189b86a0e3f2d50d1215530,22,26),(0xbae1d1161eb5a2d945400,22,29),(0x95c651f04d6aa7b60fdecc4,22,34),(0x371e53d55d5b803aafde73c,22,49),(0x648e9aae7eb93e65aa46678,22,52),(0xa201f0df409fa08d2d3b51a,22,54),(0xb2f9ebd8279bb0b4fddfefc,23,49),(0x465cce9e436f7963f098e00,24,24),(0xc5d02f3dade8fd0b435806c,24,40),(0xc2cb8fad73bfa35409092e,24,43),(0x2a374a6ff3e555a23e4d8c0,25,25),(0xebe8539c7848fa1595800e,26,52),(0xc441dea1e48fa5358a1b9ee,26,55),(0x51e9cf843d02c34021896e,27,43),(0x9495bcb49b27c252bfbb84,27,44),(0x4e70be92b77383b42fbde50,29,40),(0xa40c2453583ce735569478e,29,44),(0xc2fd9e37a57378432f25e64,31,36),(0x2a84969f5109c5b93ed1f68,32,32),(0x18d8a1319a2d0fc7e6aa8e,32,38),(0x11f80fb96858763e6f96354,32,54),(0xd3c858e75afecc7ce1251be,33,52),(0x16ab24ca7a23a5e7e7c7e4bc,33,56),(0x6d6e0c2bcbb1fb9ebfdd14,35,41),(0xcdcedff74023e695f442c4,36,39),(0x3c1fb6cebcaa2ecb1edc7,38,38),(0x816ea144d32ded7fec1af,38,43),(0x1850108ea2f4b343791514e,38,55),(0x53219a7f63fc43536f45a,39,39),(0x2d2668f269ac244d1e3913,39,43),(0x636ec95bd0c0f21d97223,39,48),(0xeacf2ea42a281448a740f4,39,52),(0x21496235c91764a31f873b1,39,53),(0x1028438a8a8e95f5526c87,39,54),(0xc4031520ecb7837ed9fc0d,39,55),(0x233650c7a6f98c038e23c8c,40,41),(0xaefdd426ebe58a8b53677,41,43),(0x16bf202016875fd13601eda,41,48),(0x21cfb3fa6d909828195bb0e,41,52),(0xa07ad7e78d6a76916e8973,41,55),(0xbec20a7bd44eaabfff22a3,41,56),(0x127c2fc2c2aa78cb37a1edc,42,46),(0xc44aa97b6510095df01535,42,47),(0x1c35203f89d260e117a14a8,42,49),(0x3bb5accdce29c5fa32f4e6,42,56),(0x1eea555b41c3a16b2a60121,43,51),(0x2959ae79c94c71cd4709ff,43,52),(0x1beed96ae9e772c3110999,43,54)]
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
theorem conclusion : AffineWireTree.Solves t2333 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2333

namespace W113Vega13.C04.N2334
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2334
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2334.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1c27f18104bd34805208,0x110020000111,[.raw 2 0x35fffd5 8 0x134020131020604]⟩,⟨2,0x2f7378673040fec7b694,0x110010000112,[.raw 2 0x35f7fd7 8 0x134020128020c04]⟩,⟨2,0x101070b1d2e2015fce24,0x210010000111,[.raw 2 0x3df7fd5 10 0x13402012e020c020906]⟩,⟨2,0x125c3a89d5bcf24b2668,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202013102]⟩,⟨2,0x6888760fb42009c72f3c,0x1200100111100,[.raw 2 0x1fdf55f 13 0x1937012b012632221909012c02]⟩,⟨2,0x16fbbbff6d28108f5ea8,0x1110100001120,[.raw 2 0x15dff5f 27 0x1360237343231372c022b37281620021e021d021a2e1902187317]⟩,⟨2,0x4d445bd994292e365cb0,0x110201010011,[.raw 2 0x35fddf5 29 0x1e37053623340532052f232e012b462402211e1d1019780a6e19013802]⟩,⟨2,0x10ff8848a139e8f77c00,0x1200010101110,[.raw 2 0x1ff7757 17 0x193719341931012b01273223190d013502]⟩,⟨2,0xaf47d4185f2e79c6d28,0x200101111000,[.raw 2 0x3fdd57f 8 0x12e020133020904]⟩,⟨2,0x2b3ca094cd5afcacf564,0x100101211000,[.raw 2 0x37ddd7f 21 0x12e0219351933012b012932220a18141614156411]⟩,⟨2,0x5c2d603975fa4b12f78,0x1211010000111,[.raw 2 0x1d77fd5 8 0x133020904012e02]⟩,⟨2,0x229cf9362797dd1800c,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13002012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2334.length) := [(0x1174ec7c22ccd399f500,3,42),(0x29fde072fc739cbc1e390,10,23),(0x7b2d1bad0888e76e4c88,10,40),(0x59fdb96ad300dbd279ba,13,55),(0x22faa838b622767253d8,16,48),(0x1bf4f404986fdf2274,18,48),(0xd4310e6fd97fe7a9e60,19,47),(0x123ff91a25d456f7f0ac,19,52),(0x463fe6ee86ab2165780,21,43),(0x1d9fc2b755edee61916c,21,52),(0x4ed894773445fb504af8,22,25),(0x54b6e4ad33fe3f6dc950,22,29),(0x3b54dc2c53063decd518,22,35),(0x126fc40b4d9c7be230234,22,47),(0x1cfd8391b63af2617638,22,48),(0x9184c12f1ef4beed54d0,22,49),(0xe51e94fc5e929ebfb04c,22,52),(0x373de217a8e05bde878c,23,44),(0x2fd02e2432d6ba5638ec,23,46),(0x5c7f4e388aa8eea7261c,24,46),(0x2ba34814da5f5d2e1bd0,24,54),(0x2f3da16d374b3158b270,25,25),(0x3484449149d6e50782f0,25,36),(0x344d66ab6363f9856d7c,25,40),(0x628907b46221e761d74,25,43),(0xcbe71e6fc3d96918b45e,25,55),(0x397c0fbe7e94bec277c,27,44),(0xdf739d82870f340b8658,28,54),(0x373b14a3b06f4c56e348,29,29),(0xbe8ecf8fe2a3cadd1f50,29,35),(0x5e8dc2e1ba43697b9f38,29,40),(0x3d732872b1efa43bf60,29,43),(0xfff24b4c6d9f1bd2843c,29,44),(0x4cf1ec0f4def17a1d964,29,46),(0x69950f320dba08b6de28,29,52),(0x938c127b082c477d8cfe,29,55),(0xe64bb074cdfb3f5d38dc,31,44),(0x354a4931d74d049287f4,31,48),(0x130e073da68a97b80a78,31,52),(0x5a04f4c3e0a991611c4,32,39),(0x11ab87a56b6dc839f4dc,32,54),(0x20bcf73a51b16697f7e8,32,56),(0x1353acfd5dde725d21a94,33,46),(0xc5481afeefa049e0d0ac,33,52),(0x6419213bea6a458d16948,35,35),(0x628c6ae8c4073a8f514,35,43),(0x368b669aefc07bb5a4390,35,54),(0x4424703587aad67c7b6cc,35,55),(0x176960aaeae19015fbc68,36,36),(0xc86ac79fabbc91ea850,36,43),(0xf0d14f0d9b96d7703518,36,47),(0x15188ad9131d8ff08998,37,43),(0x4175dd65c92b391890,38,39),(0x4d1f31675ae3c505b3c,38,54),(0x2eaabed0c36571ded52,38,56),(0xd0cf843ed4adb8a67e,39,52),(0x5a6889095dffdf3c04a,40,44),(0x6ec2b531440d064b10a8,40,49),(0x10969cf050b4cc3e3c5c,41,46),(0x11717d47a909396d0762,41,47),(0x9b7dbf0b43e78fcf26c,41,52),(0x94e417c2c48152d3c20,42,46),(0xe356e132751fb2e9008,42,47),(0x3d63e752179b56ca12,43,43),(0x12886579578bf29ea1fc,43,44),(0xac7869cbb631a93fef8,43,47),(0x9ae7236e3ee3ca5595a,43,51),(0x24979bac4d15bef0559e,43,54),(0x13def8733ada6bb6236,43,55),(0x5fd1690ee53637f4cd5a,44,53),(0x2b89b1651b7717c1065cc,45,46),(0x7fc5792c565b9d2a35de,45,48),(0xca50bcf3df8f611970e3,47,55),(0x14416995a13430f8b3828,48,54),(0x916b32d6b4dff2d7d777,48,55),(0x33dc3361fb648b8fb106,48,56),(0x5c8f4377faf3ccf731b,49,55),(0xd1c6550d14173df8bbb,52,55),(0x24ab0989a4df99eeac3fe,54,55),(0x6faeeb01b8d304f878c0,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2334 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2334

namespace W113Vega13.C04.N2335
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2335
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2335.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x309276d19f7a13d85030,0x110020000111,[.raw 2 0x35fffd5 8 0x134020131020604]⟩,⟨2,0x9b2518ee17e63fdfbb0,0x210010000111,[.raw 2 0x3df7fd5 10 0x13402012e020c020906]⟩,⟨2,0x28c7797497d0655724d8,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x81bca3ba21db4e5c7eb0,0x110010000112,[.raw 2 0x35f7fd7 8 0x134020128020c04]⟩,⟨2,0x5fc4abe8fbf7d978c68,0x110010000211,[.raw 2 0x35f7ff5 13 0x13402012b19280126320c1909]⟩,⟨2,0x17d04969d9c82ff15038,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202013102]⟩,⟨2,0x495f9ddb724abc1d31c0,0x1110100001120,[.raw 2 0x15dff5f 21 0x1360205370534052e052c05280221061902180f11]⟩,⟨2,0x6a90d4736ab78b5d95d0,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x2ceaa940468ad9fd8030,0x1011010200110,[.raw 2 0x1d77fd7 12 0x137020c04012e012d012c06]⟩,⟨2,0x7a8e92ed6f6fe30e2f8,0x100101211001,[.raw 2 0x37ddd7d 12 0x12e012d012c060137020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2335.length) := [(0x39d5b40eb8e45f61d83f8,3,47),(0x4aaa821fffea7072460,13,25),(0x794f64fa894705e4ea00,13,35),(0xa89761b6f567dcf6a44,13,43),(0x129a902da667de9f37f4,13,47),(0xbcbcb5d53c0c38abff38,13,48),(0x1a4d1740071db850269a8,15,47),(0x1b0f1e755336dff8be08,15,52),(0x407c12ff4df45324572,16,43),(0x6a092b4cbc244248144,16,47),(0x51e9c1d1fc3100d70fd0,16,48),(0x9fb5e9aaf3a0e29cab60,17,46),(0x29620fa74057058d460c0,18,35),(0xbe09c9998b94e151e690,18,54),(0x220ed40146ecb5f33b00,22,52),(0x1d1d2905098ecb2fdbb0,23,55),(0x49c615844def053273a0,24,52),(0xfea5bc7f78abfbf16638,24,54),(0x50cbdfe6fcc535ee4384,24,55),(0x50dd527f727ce716ec30,25,25),(0x1be21899010d06f7d0834,25,47),(0x96fe74846411a5904080,25,49),(0x4fe7c20660d90591ed0,26,49),(0x157e443838e9700ccc70,26,52),(0x40f31fedaf86bf107520,26,54),(0x2bcd3d3d508e97643dec,27,55),(0x5a83e674e59f91a81bf0,28,46),(0xf864652d0410f8ae13c8,28,52),(0x1526dfedab12de06c74d8,28,54),(0x1a82bbb663ff2695bdf0,29,29),(0x3e2f662fbad891573820,29,34),(0xe90506c28da825a4c690,29,40),(0x3400d544a9e434f5e900,29,49),(0xa957e3f683bc9c23c40,29,53),(0x97b80d7ad32a01615bbc,30,47),(0xe3f542dbf0a028bc410,30,48),(0x147a9c6fe3f046f033580,31,36),(0xe237b4fc3bdafdd46b30,31,44),(0x6fab083c3af997d46400,31,48),(0x5a9e8e9662fde756e79c,31,55),(0xa0f75463f1e687f25c,32,43),(0x5439737e6d6b0f3d6550,32,44),(0x14eeab7c037d3935fe0,32,54),(0x394a2411b7618683252c,32,55),(0xae3c725bedc962ae1a28,33,46),(0x8866f5e9b7808f4b2c60,34,34),(0x1a0f6704cec6bb3b2f78,34,53),(0x100f030d85b88a72293a,35,43),(0x207ca0bd74d6fa8ff868,35,54),(0x1f0a9a97f788b8630b70,36,38),(0x1804da1a4eb20531af378,36,48),(0xffd35cc67747a0f7b7,38,43),(0x14e07080075baaa6e3dc,38,44),(0x6b6957decb8ed82081c,38,46),(0x5ae2bd6706a931c4304,38,47),(0xb8e2a3dee8247d7122a,38,55),(0xff3cc923145f71d662,39,43),(0x133ba2b2589c2ae8f194,39,48),(0x27f43862d5a216c836908,40,49),(0x159d7a4698297667e5b74,40,55),(0x3e7a2f682f28a76c81,41,43),(0x12d3a11cb42175aea508,41,52),(0x1b77e469590dfc7e2a54,42,46),(0x461c13233157dad8e2c,42,52),(0xaf4b46cf38ec76df8f,43,43),(0x24874e4ac8913225d214,43,46),(0xdedc9d637ca74658134,43,47),(0x413d91703b6833251997,43,51),(0x1fe6dcfe5c58bbf47458,43,54),(0x1a78998698b32914f816,43,55),(0xbefa0abdaa36801e12b0,44,53),(0x94d2ff56a2e61209f82c,45,46),(0x46dc3224eef25efab680,45,49),(0x27ffefd213bbdf0c93ea,46,47),(0x105b65f2696a69930eaa8,46,53),(0x112010a98d9e8f6083dfe,47,49),(0x24691b6491c444f4d088,48,49),(0x2b5b864c962ef49064e8,48,54),(0x9df474b4719391ef96f4,50,55),(0x17d7668c47b424e087d60,53,54),(0x119c82ae94a662980415e,53,55),(0x129edce13a380b6c8beee,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2335 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2335

namespace W113Vega13.C04.N2339
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2339
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2339.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xa99cdea8fa3f4ce8d5308,0x200100111100,[.raw 2 0x3fdf55f 16 0x13701360134012f012e0a012c020c04]⟩,⟨2,0x3b25cb2df3dca733c8cf8,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380134013106012c02]⟩,⟨2,0xd743818afcd3d6ff3f330,0x1010210101100,[.raw 2 0x1df775f 27 0x13902143705360f351434142e012b0a1d04190a170213020d2d17]⟩,⟨2,0x8da40cc260fe6691a9170,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x139020f360f2e0f2c022b14231e22021d041c02130a12080d2d17]⟩,⟨2,0xa365751d65882decd0fe0,0x210010000111,[.raw 2 0x3df7fd5 31 0x134024b371931642e3228012704266423141d0a1914120a0d01c80c01e119]⟩,⟨2,0xdbfe6566f4e3f7276c2ac,0x110010000112,[.raw 2 0x35f7fd7 8 0x134020128020c04]⟩,⟨2,0x479341d5e26c4c1099e4c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x60f3fd16967c84a36b564,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x2183e60bad6d659726f1c,0x110020000111,[.raw 2 0x35fffd5 8 0x134020131020604]⟩,⟨2,0xeb9d780f2af03132fb7f4,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1370136012f06012c02]⟩,⟨2,0x160c5d102faee899630c,0x1001101111002,[.raw 2 0x1f5d57f 8 0x128020c04013402]⟩,⟨2,0x7617f1c11ae1448da83b8,0x110100201110,[.raw 2 0x35dff57 38 0x1fa397d370196341933192f02c52e072b022701c82332226e1d0a1c461602c51b0136020c04]⟩,⟨2,0x189c1aee54b4ea1187574,0x100101211000,[.raw 2 0x37ddd7f 21 0x12e0219351933012b012932220a18141614156411]⟩,⟨2,0x46c455721f5987067f82c,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013002]⟩,⟨2,0x4b87ab8235578cfe29b58,0x1011010200111,[.raw 2 0x1d77fd5 21 0x19351933012b012932220a18141614156411012e02]⟩,⟨2,0xa32d36e40f28386f4f5cc,0x101201010011,[.raw 2 0x377ddf5 27 0x143705360f351434142e012b0a1d04190a170213020d2d17013902]⟩,⟨2,0x2c3a9042e566a0f44090,0x1011010001121,[.raw 2 0x1d77f5d 11 0x13002192e012b01291907]⟩,⟨2,0x512eea608c3a8d9e7598c,0x100101110020,[.raw 2 0x37dd5ff 11 0x192e012b01291907013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2339.length) := [(0x3e7f9ca57e7b76338fdc90,3,33),(0x10ebcd5c24119f052772c,3,41),(0xedec205852693062f0450,12,17),(0x154348238a52ce33d2788,12,38),(0xbac6343cfed22a3b054f0,13,14),(0x8b6493bcbe50e3e8c9970,13,47),(0x371d0dbe349bf628f9ea48,13,48),(0x16bd2ab51bb0e6a732042,14,43),(0xeb03c69b22dc193c2399c,14,51),(0xb272119a15cd8e1e18500,15,46),(0x1bf8a90117f0b7a17a376,16,43),(0x34314187ce06f6b01a5518,16,47),(0x27a22d96b6359bd0bdfe6c,17,46),(0x63512a8f6805f1f81d4b8,18,18),(0x28679f8eb65c35cad58f24,18,55),(0x3ed591b98c3749f7eac90,19,48),(0x2e5c6083a7ae8d4e4a3fa8,20,40),(0x2195e6d83052a8c17806f0,20,52),(0x37ffbcbb70ff0e4d276d4,20,54),(0xcba38700264494daf44f4,21,49),(0xdc54aba517af6ac67bf28,22,23),(0x73514554c30c5ab478ef0,22,26),(0x57f0fa7323fed089c458,22,33),(0x10dcf707d7d2c362f20cbc,22,45),(0xe11f93bd6de61eae232f8,22,49),(0x42f3ee5f1c5e3169ca1748,22,52),(0xe5fe91a194ed7fdedb6d4,22,55),(0x4c59828cc56415a4faeb8,23,25),(0x13a74b8708cccaab9ff78,23,35),(0x56470eafb36fe0f040c68,24,29),(0x379d7ce41d07f7469f3420,24,47),(0x9c0169f77cf8fa283a8a8,25,25),(0x9b6d56241b2a39866b4d0,25,40),(0x328e8f6789e9de58ee6d0,25,45),(0x15ba9191287671b09aee4,25,54),(0x388d7de2a08b54ae7de934,26,46),(0xcd3255fbfedef8a32aaf0,26,47),(0x163cb1fee6a880a5a354e,27,43),(0x2523185d61a51b88b8354,27,57),(0x25dbbc35f0e909c9410b40,28,29),(0x23a0ad84c474069e1e2de,28,43),(0x18baebce13cb3c2a3b590c,28,46),(0x595740266d105f925289c,28,49),(0x6f8db677324ef047a7240,29,29),(0x9029920b17ef2ac33132,29,43),(0x193fd9cbe04873bbd37808,29,49),(0x135c31eb74bc67eb9e4c68,29,52),(0x254f6d82c4e647c0c96b08,31,47),(0x1750ab4dda235b73998284,31,52),(0x13bcb02dbc1425cdd3e0fc,31,57),(0x28c0e647b602acfa55a90c,33,46),(0xc4ee8cc5899e514a66854,33,52),(0x72df65a0781558339c4688,35,55),(0x6855da007bb7f48e60c8,36,38),(0x4d17e3a64980347784a3,38,43),(0x4893c24703084ba6256e2,38,44),(0x22c3f1a259f3edb2a70b8,38,46),(0x9ca9d101204ad2acf64f2,38,57),(0x1643d68f2a80d2e2fa8e,39,43),(0x552d2397df62cb9fda27e,39,48),(0x1a83a9b40003c0cfc2b7a,39,53),(0x2d07a690f95a4de2f3904,40,41),(0x4b6dfb13a9aa9f4ae1d2,41,43),(0x45290a33ac52a4fe69be2,41,46),(0x4ecc53c5d96a141ae067c,41,52),(0x24dd024eaa68e2e6b5e8,41,54),(0x186ce5523f91d4047c1e,42,43),(0x59fcee490544e43c191e2,42,46),(0x412bca86940c17868f66,43,43),(0x950dc367c6a274e50c99,43,52),(0x57adbdb80ac350fb2be68,43,55),(0x340ff130580c3a95ec6a,47,49),(0x43ef2f78f40a1da3eeefe,47,55),(0x354b4016c2e567f56141c6,54,57)]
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
theorem conclusion : AffineWireTree.Solves t2339 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2339

namespace W113Vega13.C04.N2340
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2340
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2340.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,67406,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x18d39,0x110010000112,[.raw 2 0x35f7fd7 8 0x134020128020c04]⟩,⟨2,46796,0x110020000111,[.raw 2 0x35fffd5 8 0x134020131020604]⟩,⟨2,51691,0x210010000111,[.raw 2 0x3df7fd5 26 0x13402323919371931322f322e032702260a1928120a0d01af15]⟩,⟨2,85215,0x1001101111002,[.raw 2 0x1f5d57f 8 0x128020c04013402]⟩,⟨2,7971,0x1201101111000,[.raw 2 0x1f5d57f 26 0x323919371931322f322e032702260a1928120a0d01af15013402]⟩,⟨2,50749,0x200100111100,[.raw 2 0x3fdf55f 16 0x13701360134012f012e0a012c020c04]⟩,⟨2,13546,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380134013106012c02]⟩,⟨2,0x20645,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1370136012f06012c02]⟩,⟨2,0x2150f,0x101001010021,[.raw 2 0x377ddfd 21 0x1390219311930192f192c012b0127642432233211]⟩,⟨2,19777,0x1000110121100,[.raw 2 0x1fd775f 14 0x13801340131060139012f012c06]⟩,⟨2,46054,0x1110100201110,[.raw 2 0x15dff57 14 0x137012f012c022402230a013602]⟩,⟨2,18782,0x1010110101120,[.raw 2 0x1dd775f 21 0x19311930192f192c012b0127642432233211013902]⟩,⟨2,16336,0x100101121000,[.raw 2 0x37dd77f 29 0x12e0205360f3519341930192f052d012b041d06190c1802150e0d3719]⟩,⟨2,95808,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013002]⟩,⟨2,49657,0x100101010021,[.raw 2 0x37dddfd 21 0x13902240419311930192f192c012b01273223320f]⟩,⟨2,59382,0x1011010101120,[.raw 2 0x1d7775f 21 0x19311930192f192c012b01273223320f0139022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2340.length) := [(14449,0,0),(27738,0,1),(26902,0,2),(28222,0,3),(28928,0,4),(28395,0,5),(28188,0,6),(28394,0,7),(28358,0,8),(28341,0,9),(28394,0,10),(28080,0,11),(28412,0,12),(13761,1,1),(27450,1,2),(28856,1,3),(28904,1,4),(28317,1,5),(28290,1,6),(28390,1,7),(28294,1,8),(28397,1,9),(28412,1,10),(28228,1,11),(28438,1,12),(14583,2,2),(28846,2,3),(27422,2,4),(28067,2,5),(28452,2,6),(28132,2,7),(28162,2,8),(28293,2,9),(28107,2,10),(29020,2,11),(28442,2,12),(13925,3,3),(27917,3,4),(27901,3,5),(27969,3,6),(27952,3,7),(27978,3,8),(27968,3,9),(27931,3,10),(28143,3,11),(28058,3,12),(95665,3,22),(14675,4,4),(27863,4,5),(27684,4,6),(28070,4,7),(27904,4,8),(27885,4,9),(28043,4,10),(27832,4,11),(28380,4,12),(14316,5,5),(28399,5,6),(28319,5,7),(28474,5,8),(28371,5,9),(28444,5,10),(27459,5,11),(27551,5,12),(14195,6,6),(28222,6,7),(28298,6,8),(28263,6,9),(28256,6,10),(27896,6,11),(27794,6,12),(14107,7,7),(28256,7,8),(28235,7,9),(28261,7,10),(27846,7,11),(27912,7,12),(14167,8,8),(28329,8,9),(28303,8,10),(27752,8,11),(27859,8,12),(14131,9,9),(28328,9,10),(27747,9,11),(27766,9,12),(14141,10,10),(27630,10,11),(27831,10,12),(46659,10,24),(0x19acbf,10,40),(77513,10,45),(0x4f2e5,10,54),(14679,11,11),(28878,11,12),(0x15f063,11,47),(14362,12,12),(0x22fa7e,12,46),(0x1d23e8,12,48),(0xc47f6,12,52),(0x1a23a7,12,57),(17350,13,56),(67535,15,46),(0x6755b,18,47),(95161,21,49),(0x1cf39,22,22),(0x34fcc,22,46),(80310,22,47),(0x35d97,22,49),(0x3de1f,24,36),(4884,24,43),(8220,24,47),(2811,25,40),(0x1b723,25,57),(0x27bdc,26,47),(0x4b375,27,36),(0x5e0bb,28,46),(15739,29,36),(0x2d304,30,47),(0x208b0,31,36),(0x1e743,31,46),(11678,31,47),(0xadc9a,32,36),(4878,32,43),(0x448de,33,36),(26033,33,46),(24595,34,47),(0x91620,34,48),(0x94fc9,35,48),(0x8547d,35,55),(0xe5ce9,36,40),(14245,36,43),(0x8d1e9,36,48),(0xff9e0,36,49),(0x110ddc,36,57),(6378,37,43),(592,38,43),(4182,39,43),(1298,39,49),(0x166904,40,49),(71,42,43),(7803,42,46),(48547,43,45),(44020,43,52),(33162,43,53),(99535,44,45),(0x71832,44,53),(0x69fc0,45,46),(0x1d688,46,47),(0x2a114,46,48),(0x6910e,46,51),(0xac901,46,55),(0x2ed96,47,52),(0x7ecee,47,55),(0xf0402,48,51),(0x71aa4,48,55),(0x5b803,49,56),(0x1f184,51,51),(0x27ed8,51,52),(26887,52,55),(0x137425,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(30485,![2,2,-2,0,-3,3,-4,-4,2,2,-1,2,0]),(642,![17,13,-23,0,40,-16,-17,-5,-11,-11,-7,5,18]),(491,![11,7,-27,-5,13,20,6,9,11,11,14,-40,-22]),(0x36a1c,![0,0,0,0,1,-2,0,-1,0,0,4,2,-2])]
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
theorem conclusion : AffineWireTree.Solves t2340 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2340

namespace W113Vega13.C04.N2341
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2341
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2341.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1175b9b5169d6447000,0x110020000111,[.raw 2 0x35fffd5 8 0x134020131020604]⟩,⟨2,0x64dab5e7367a471a8644,0x110010000112,[.raw 2 0x35f7fd7 8 0x134020128020c04]⟩,⟨2,0x1271fb7ab82782cb4f574,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0xd8ca85b4ff7dbcb4a3a8,0x200100111100,[.raw 2 0x3fdf55f 17 0x1938192e192d012b0126190b012c020c04]⟩,⟨2,0x116fc31844be1271db000,0x1210010000111,[.raw 2 0x1df7fd5 27 0x133026438643701c82e032b7d28082632230a1d141c1e1902ac15]⟩,⟨2,0x3a4023b6615526b47cc0,0x110120000110,[.raw 2 0x35dffd7 19 0x1938012b01263224190901360130012e020c08]⟩,⟨2,0x6c41ef51033a2789e1c8,0x110120001110,[.raw 2 0x35dff57 19 0x19381930192e012b01263224190d0136020c04]⟩,⟨2,0x67958c1f1ed30f238864,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1370136012f06012c02]⟩,⟨2,0x6adae8f9f33fa0367f08,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13102013202]⟩,⟨2,0xbaa1bf95429d1bf68900,0x1011010200110,[.raw 2 0x1d77fd7 21 0x19381936192f012b0127320c190d012e012d012c06]⟩,⟨2,0x6d3d26e1b0b63541b190,0x1110100021110,[.raw 2 0x15dff57 34 0x4b3801af374b34643002ac2f01e12e062b012601c82414210a186e0d02c519013602]⟩,⟨2,0x1f3f27de4310ef16ac04,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013002]⟩,⟨2,0x4ef93b663e7d3a0a3450,0x1001101111002,[.raw 2 0x1f5d57f 8 0x128020c04013402]⟩,⟨2,0x2e017760670440039fa0,0x110100200110,[.raw 2 0x35dffd7 21 0x1938192f192e012b012a190b01360130012e020c08]⟩,⟨2,0x41066580de972a2b6510,0x210100111000,[.raw 2 0x3ddf57f 31 0x138012f012e0614370f360a340f33192e012b021902180a170212160e3217]⟩,⟨2,0x5b0afc18deb33528e0,0x100121110000,[.raw 2 0x37dd5ff 19 0x19381936192e012b01263224320c190f013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2341.length) := [(0x3d31fc01d0fce5d564,3,38),(0x6ae2eabc297ac64ddfc8,3,41),(0x13e26a9df4f4c5b6ea1a0,6,13),(0x8d1be902f024e6f4a96c,12,38),(0x1774be5ac46253f74e40,13,13),(0x3592fe52e59734c0c1a8,13,43),(0x8cd59a573f409227a194,13,44),(0x2d4e61344204b9182a214,13,48),(0x7ad715a4f6604db73378,14,14),(0x451d2cf933d8c1a7408,14,39),(0x178d22057dd281b0974c,15,43),(0x39379a9a6d9bbd00638,16,43),(0x1c5a3002a83066bb2c47c,16,48),(0x2943fb5e00b4fffdda038,17,46),(0x1662c76e0816fbe014b64,17,47),(0x227de4cfad2c3cc6be2a4,18,55),(0x18d807b13decf79e2480,20,20),(0x4913d32c4634ab7d2120,20,40),(0xb23459f97a0bb60da6e4,20,56),(0xe044c500fe6e91a16d20,23,25),(0x3a252a7ddc5ca658a5bb0,24,47),(0x99826be7e31a2dc32680,25,25),(0xc6ca4e65ad5cd9826a8,25,29),(0x8d9618a36ce46d71f4c8,25,49),(0x230fd0a0a4212e2889930,26,47),(0xc4eb02697af1e2eb2830,27,36),(0x1a444ee68b31fcd386f08,27,47),(0xe952a624f4d066cd743a,27,56),(0x7b185aa6a0bea293f36f4,28,46),(0x3662989ef419cba3eb850,28,47),(0x74df3b094efe92d6b20da,28,56),(0x87fce58a0a578e1cf900,29,29),(0x7f9e625a2631a1f78630,29,46),(0x154925c8f2f06c50027dc,29,54),(0x139f4a594a7eb042fd748,30,36),(0x3f83c6e24cb5aee265194,30,47),(0x159516555a45958fa7578,30,48),(0x6c108c25b7c094daddb6,30,56),(0x427a06b5ab19744dbd98,31,31),(0x21375c36f9083c4398348,31,36),(0x4e230b29b6c1b0ea99d4,32,43),(0x15700e74f946ceff586a8,33,47),(0xecb4185f0701a146746e,33,56),(0x5d776bd36bad1a1d86c4,35,43),(0xac165877fe58e8dac9ec,35,55),(0xb0eab93a8ebc2d6c5914,36,38),(0x2e76e1370b06e240b0e4,36,41),(0x1f57ab9b3a63c69da0cc,36,42),(0x4e632c39fcc546c85ff,38,39),(0x9cf9c925b6a29d09d6e4,38,44),(0x3b7a3bae03f5396d2c76,38,46),(0x3f14fcebfe96441ec68c,38,47),(0x6b82b79e9d31fd4405e1,38,56),(0x5afe608e91bf40aa8a87,39,40),(0xb9ec71d71b75a7c19,39,42),(0xb4c06156cdc81dde078,39,43),(0xb50eb9b8cb07490427f,39,45),(0x47d232aef851d71e222,39,48),(0x3f8717cd35dc4c9b01ea,39,52),(0x2f34ec5763449e42b961,39,53),(0x332fd3958fb4c9097917,39,54),(0x9299a5b74b668cc9a910,40,49),(0x659260fa83df2b1aaaa,41,43),(0x2b1e69221a8df704e9ca,41,46),(0x597f87ad571fa2e6fad8,41,47),(0x766ac51984c3f72068e5,41,56),(0x3477dea2caff7421e078,42,46),(0x187dcba86b269d988d78,42,56),(0xaa64d540bcb8d96dbc,43,43),(0x23f7fe638960e13711f0,43,46),(0xeb78e2e3c67fc0c4dd8,43,47),(0x4bbf1f71c0fba5b1b9f0,43,51),(0x760845dd8782c658808c,43,55),(0x977be36b7d763fd556fc,43,56),(0x105bd73641be04e0a85a8,51,55),(0x2f35d6134ce86e5140a4,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2341 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2341

namespace W113Vega13.C04.N2344
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2344.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x140bb2daf518a525b275c,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x139020f360f2e0f2c022b14231e22021d041c02130a12080d2d17]⟩,⟨2,0x13343b28b94c7e5b78c78,0x110010000112,[.raw 2 0x35f7fd7 8 0x134020128020c04]⟩,⟨2,0xece99add23070528d286,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0xe9f9f0f2c90c4f4f6ed2,0x210010000111,[.raw 2 0x3df7fd5 10 0x13402012e020c020906]⟩,⟨2,0x2f9b5e4d6cdb60fe1612,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0xe45312b904d811c61ca8,0x110020000111,[.raw 2 0x35fffd5 8 0x134020131020604]⟩,⟨2,0x1e7f7881938b1d15d6c0c,0x1000120111100,[.raw 2 0x1fdf55f 25 0x1439143814371433142e012b282418180217020f4115012c02]⟩,⟨2,0x4f9bf589d1aada0140b6,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0xc878bfe5c568b5068f9a,0x100101211000,[.raw 2 0x37ddd7f 21 0x12e0219351933012b012932220a18141614156411]⟩,⟨2,0x2b0d9dc1e96ec190d1a0,0x100101121000,[.raw 2 0x37dd77f 27 0x12e020a370a350a330a30052f052d012b041d0a1804160a0d2317]⟩,⟨2,0x1c5595901a96aed627970,0x101001010211,[.raw 2 0x377ddf5 29 0x37383c3637353c34052b0221021c021b021a02121a11040d7d19013902]⟩,⟨2,0xaf2da5a9390a821df942,0x101001210011,[.raw 2 0x377ddf5 27 0xf360f2e0f2c022b14231e22021d041c02130a12080d2d17013902]⟩,⟨2,0x12418a1d7c7f040e501a,0x100101110020,[.raw 2 0x37dd5ff 11 0x192e012b01291907013002]⟩,⟨2,0xc42e28f35869a9280f62,0x1000010121110,[.raw 2 0x1ff7757 38 0x3903904f13804f13704bf3307cf3101af3004bf2e402b092602de23141a1410088119013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2344.length) := [(0x7e9561769ff8bce754c8,13,14),(0x1545ac3bc45dbcfac7468,13,53),(0xd9c2b12607b221e611ea,13,55),(0x2cef8563b8abef8a434c,13,56),(0x2edc02a0eba3ee2844e4,14,43),(0x1f7cca9f1a3d3780bdc8a,14,56),(0x156e4f37f2c9cd1d7948,15,43),(0x24b0b462f67adf371ecd4,15,46),(0x152af4b085615d6a85514,15,47),(0xe6f2d2749f883b74368,16,43),(0xb116352486f7f34fe9ce,16,46),(0x4b02bd97364f08c6eb36,16,52),(0x267d4650c9fb203c674a6,17,56),(0xa357563c00f7ecb23398,18,29),(0x2adb1439214c733083c84,18,34),(0x27733806d2a0f64ecea4,18,35),(0x118de97500ce2e97b43ba,18,46),(0x3929b1ff4173fe7f2b470,18,56),(0x298bb1eb4b93168ee81e,19,43),(0x1ccbc62215cb27bc1468c,19,46),(0x20fb9335202d27b008e58,20,40),(0x1d98ab13b58bb4e738200,20,48),(0x24195a4cc734968f693f6,20,57),(0x3b98b7f6c1e179f56e2ea,21,44),(0x3f7ed17f0e29760c431c,22,22),(0x1914f50cc03b4ead0de4,22,31),(0x39f492c4de82fa28b3d58,22,36),(0x14395e39fd2967eec88f4,22,49),(0x2ea0ea78ef5393224d262,22,52),(0x865fec1e2160bde04dd8,23,25),(0xbf658ac6c5a51301dac,23,43),(0x1be305548fd6154124008,23,46),(0x3adc69f43011b265c5de,23,49),(0x75041dbfe61d895b49e0,24,43),(0x26df0056429e02e4e5816,24,47),(0x40e8852e591f379106040,24,55),(0x14a5e40e3d5f9b041c73a,24,57),(0x5c0d28fc36156ab79a50,25,25),(0x1f48beb440741ea9bdfae,25,54),(0x2b445c9e46dc12f5b1496,25,56),(0x36838b9ba7aa17e2438f0,26,56),(0x287db6229183cadec534,28,29),(0x5d72e1f9c0154784da0,29,29),(0x773fb0d5bb742cc1e8dd6,29,40),(0x12b9a64865b2292d25ebc,29,45),(0x1b9e366084b5ca9949a4a,29,53),(0x1714199c3e1637eb8d2fe,30,48),(0x2837d6e35fbfea962cc1c,31,35),(0x142496b97ae103ce42f2,31,43),(0xb010cdd2b29459edd814,31,55),(0x1fc458282db197a7baf2c,32,46),(0x20c7e5890388e628089c,33,43),(0x51ee4a94dccaaa124cabc,33,46),(0x408d110fceeaf92b2b2c4,33,52),(0x306dd0096c76bd802a9ac,33,56),(0x737d468fe51298a7cb54e,34,45),(0x748c6ef75b8b3360aa1e,35,42),(0x3662218f26fb9e9c5b4e,38,47),(0x25d50d4d240a2e15dbd,39,40),(0x86ac8acf883b0c143d9,39,43),(0x291a13091e31520a1661,39,48),(0x42e579bd441099cd7e16,39,53),(0x10875c366d1baf105088,39,54),(0x7fff2a07e2bf545069d,39,55),(0xa7db4d28587380265e41e,40,49),(0x3e8a6a21b81ec476e07,41,43),(0x3ebd38d6bcb440193798,41,45),(0x22fa77866d1c9f8ec5ee,41,48),(0x1cb3609ff3af3c8c6a3b,41,52),(0x3db2093e641751d5f2b,42,43),(0xa6b2bad4536469656913,42,46),(0x11f2b48f8498732310e,43,43),(0xbd604bd744f5dd3adfff,45,49),(0xc8e09d474c01fbd4a3be,47,49),(0xc6b6c1f4ef84fd967bab,47,52),(0x2480e0458f084fefe528,49,55),(0x70f11bd357047f4f5e107,49,57),(0x476d5c940c730d12a1dfd,54,56)]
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
theorem conclusion : AffineWireTree.Solves t2344 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2344

namespace W113Vega13.C04.N2345
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2345
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2345.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xaa6983b49c3054aeeabfde,0x110010000112,[.raw 2 0x35f7fd7 8 0x134020128020c04]⟩,⟨2,0xa6fc597fa088dc1e34bc32,0x210010000111,[.raw 2 0x3df7fd5 26 0x134024b393231322f322e0427012628120a110a0d320c01c815]⟩,⟨2,0x2cafd232ac7825014e87d0,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x1e1c64d7fcc1008f2b5ce,0x201101111000,[.raw 2 0x3f5d57f 8 0x12e020904013302]⟩,⟨2,0x4a87591eed725b1c473b2,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013002]⟩,⟨2,0xea9237707aba4b8a6621c,0x100101211000,[.raw 2 0x37ddd7f 21 0x12e0219351933012b012932220a18141614156411]⟩,⟨2,0xa554566beff6dc5ca4e92c,0x1000120111100,[.raw 2 0x1fdf55f 34 0x643701963319316430192f01e12e062b012601c8247818141701960c02de19012c02]⟩,⟨2,0x707310aa0f862d24af142,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907013302]⟩,⟨2,0x1c9ea8bd1ac22bb6f97826,0x101001020011,[.raw 2 0x377dff5 17 0x1390205370a2f021f04180210020d0f0d]⟩,⟨2,0xd76142a7c69be7e1c70430,0x101001010021,[.raw 2 0x377ddfd 25 0x1390219373230192f192e012b012764240a19141414107d15]⟩,⟨2,0x75fbec79dbbeec22689fb2,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013302]⟩,⟨2,0x1af0e6dfa33a462c7b713c,0x111001020011,[.raw 2 0x357dff5 38 0x139012f012c06643701963319316430192f01e12e062b012601c8247818141701960c02de19]⟩,⟨2,0x4da61f48b74f75ec2300cc,0x1011010101120,[.raw 2 0x1d7775f 21 0x19311930192f192c012b01273223320f0139022404]⟩,⟨2,0x303b9e2adf4598df2b2bc8,0x1010110101120,[.raw 2 0x1dd775f 25 0x19373230192f192e012b012764240a19141414107d15013902]⟩,⟨2,0x106176f57c65d379030c7a,0x100101010021,[.raw 2 0x37dddfd 21 0x13902240419311930192f192c012b01273223320f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2345.length) := [(0x4c36ce0d1ede3dcd56a66,3,42),(0x14d1fbc2fe123381d7cd2c,12,17),(0x35d10ced80ff9f37959d68c,12,18),(0x21556fc88cedad995fda7e4,12,26),(0x8c50e8e457f90f870815c8,13,14),(0xbe75cf214cd974b97505c,13,45),(0x1c5ffc4391de4f66d49a90,13,57),(0x13773c2c31b1c3bfef53a0e,15,47),(0x8fd6fb07d4ee067d929a04,16,45),(0x257f3e1a684399c6bd4e18,17,36),(0x5403ba48eb8f1470abfcfc,17,46),(0x5d6189a3787ee424ab03b0,18,29),(0x98e7e00aa77879affe09c,18,43),(0x6d9cdaaecf74e6bfde3a68,18,46),(0x613c1faf0d289cc10df98,18,47),(0x239c5bacd1c2394ee0b6c0,19,46),(0x23f92700c7f29292d1437b0,20,40),(0xd4e3349ee61ba84162eb58,22,22),(0x8570e162d03483bee66730,22,34),(0x8db39dd3de2390292e174c,22,36),(0x1050e7a3477b2f7553ab3aa,22,46),(0xc22a9db127185c6ee412e,23,49),(0x6e1fafba67508e13a60f44,24,36),(0x25a8c4b6547ba3e0433ed6,24,43),(0x1cb06df691cf50513c8df2,24,47),(0x11dad59340d7b7c27cde260,24,55),(0x6e9bea20fe3ee472ff651e,26,46),(0x6497faad65e5b5eac9a15e,26,55),(0xb51e7183435931959f6ba,27,43),(0x196c38530b4e2f5205cb2c8,27,55),(0x3a0da34871cfdaaa39f1bc,28,36),(0x1dd35a241e3f20a2ccff2ce,28,46),(0x10fc43c218dad85c3a67a64,29,40),(0x79e11dd5fc2a350c82b7a,29,43),(0x61ef737b795ee82677ab6a,29,45),(0x23516fe407e5fcc0e11c34,29,47),(0x73f0d695a79b2ca7d666bc,29,53),(0x206ee0071cce1d4f2505e18,31,36),(0x18c4b9eb77c56560b6276,31,39),(0x136057403ff4ded49d2f4,31,43),(0xf3235f607d8817e5ef5b26,31,47),(0x15b354033f4fc0c7bb5b912,31,48),(0x92c5a628ca0283712ba0f0,31,52),(0x7f2d0268f4d2076000b64e,31,55),(0x15612257e4ef4c52cf43098,33,46),(0x954c8db7f1a4526eb70d8,36,38),(0x12ab186e229f92ffa20646,36,39),(0xe42d1d8c0765e1de68a72,36,43),(0x42f963acbc0d7772a7ca,38,38),(0xc5954e840eb5013bdc3c4,38,47),(0xaf004f090847a2aad60ed,38,48),(0x2ed166cd0e2349ff27903,39,39),(0x1a6bd872359eef013cb587,39,40),(0x3e89da5df458232e99be3,39,43),(0x1356d85e79365b379dde37,39,45),(0x8910de11866d08e6e6124,39,47),(0x3c4702fa8ade65fc45050,39,48),(0x2316c290d3b6d133c6e681,39,52),(0xd56fbf34f6297315fff5a,40,41),(0x40aec236670388f566312e0,40,49),(0x8feeeefdfd861580917d2,41,48),(0x13e732398d55d900be5a3c,42,46),(0xba01c036b6747d5f7c7d,43,43),(0x123e659aa49ab38e7af860,43,46),(0x3f4606fd03ea6f5e867d98,43,51),(0x2f70e4aa90afcc08663ed5,43,53),(0x2db67d7bce28fd230a6302,43,57),(0x8d7aeca5a7c49d0860410c,44,55),(0x320bf8b0bd55f42d6231965,45,46),(0x2542d7331b550d752d88846,45,49),(0x45fb05279e28abfacb5e190,47,57),(0x57d9e504dc20d344a8c7b9,51,51),(0xa4b3c80d0c7e7bd19da0f7,51,56),(0x11a2dd4769b3ecb2cd78a38,55,56),(0x1b23f48b2909fb4178b3609,55,57),(0x108960623714e048e208cb,56,56),(0x2ff077e8abe674da85dc149,56,57)]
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
theorem conclusion : AffineWireTree.Solves t2345 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2345

namespace W113Vega13.C04.N2346
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2346
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2346.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x401255860d4e3f23a596,0x1000120111100,[.raw 2 0x1fdf55f 34 0x643701963319316430192f01e12e062b012601c8247818141701960c02de19012c02]⟩,⟨2,0x536bfe204e915a3b0d90,0x10110201100,[.raw 2 0x3dd7f5f 31 0x1380130012e06072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x4d3d7882206512e915c,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907013302]⟩,⟨2,0x3fefc22b159a0055f8d0,0x110010000112,[.raw 2 0x35f7fd7 8 0x134020128020c04]⟩,⟨2,0x276a1007b78533c06ce6,0x210010000111,[.raw 2 0x3df7fd5 10 0x13402012e020c020906]⟩,⟨2,0x933b53015837e5e019e,0x100101110200,[.raw 2 0x37dd5ff 34 0x1af384b3601af3501af3302de2e322d0c2b022628194611140e320c02de19013002]⟩,⟨2,0x55d91d1ab4cbc3810ec,0x100201111000,[.raw 2 0x37fd57f 29 0x12e020f380a3505330a310f300a2c012b0a24021d021704121e0c1419]⟩,⟨2,0x9a1e45234a35705ae5e,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x1cfa2bbea1ee7cda026,0x1100101121000,[.raw 2 0x17dd77f 29 0x12e020c040a370f350a340a310f30052e012b0a23021d0418020d1417]⟩,⟨2,0x14d0ad4023c6b89a78c2,0x100101110020,[.raw 2 0x37dd5ff 11 0x192e012b01291907013002]⟩,⟨2,0xf537a8478dc3f39c678,0x101001210011,[.raw 2 0x377ddf5 33 0xf360f2e0f2c022b14231e22021d041c02130a12080d2d1701380130012e020c08]⟩,⟨2,0x7740970a2f6054a525c,0x1101001210011,[.raw 2 0x177ddf5 31 0x72b02de230420021e041a02164c134812020e4a0d02ed1501380130012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2346.length) := [(0x13e30614f03a622669e,3,39),(0x45df959ee31f71a6702,3,41),(0x8f69a9e44f69504c05a,3,42),(0xb45b153902a641de524,12,38),(0x35bd33023155c8ea818,13,13),(0x15728ef03926c9d7bdbc,13,14),(0x39ef0ccf5c91eff5130,13,23),(0x3c65692a6dac86ce45de,13,45),(0x62fda5309d7885d7420,13,51),(0x61596fd107872decb96,13,55),(0x583643510a3048b245c6,14,44),(0x43ca156941a5cd5f3c4,15,43),(0x69230982033232411b1a,15,47),(0xc463f683e2119f57e64,16,18),(0x3c4c51441257ba0e84a,16,43),(0x2a60bb7e5d12f4dce74,17,43),(0x7f57c825d1e687ce7052,17,46),(0x448ca7a17dc253c3d0f4,18,18),(0x17b6ff0516fd51bf7470,18,25),(0xd5872b82790c8fdac850,18,34),(0x7e4d30d13a2fcccf6d6,18,43),(0x343629d7b1b475ca2776,18,49),(0x7884540d677d2b91e11e,18,51),(0x8c5c736632da96ff938,19,43),(0x392dcf2cc3602436d4d6,19,46),(0x160b6633c97109f7d68c,20,40),(0x15b8e1b402e15027d97a,20,47),(0x8bb1cce3abc359143b4,22,22),(0x68ba8a0ec4acb5cc54ec,22,49),(0x6c474901c82b33b4661a,23,46),(0x7bcad06d2cbc339c7b4,24,43),(0x3ea44bb3a2b0edd91b1a,24,46),(0x8e6db20fe121e95bc322,24,47),(0x69a037378da34edb9f0,24,55),(0x1f15242f32b68dc5afc8,25,25),(0x39faeb86d577411265e,25,43),(0x495c1a83996f64b7826,25,45),(0x7347eb6aa4f7381d417a,25,49),(0x1de3b183bd7b6072c20,26,46),(0x2c2912b585e532c42862,26,51),(0x95aefe0534447b945c,28,29),(0x769cb2c59d524523ae7c,28,36),(0x6b468ffcfeaab74b57e0,28,49),(0x184bc7a7cadaec4c3398,29,29),(0xcd66194e3f932d3c320,29,33),(0x3d9eb74115bf467086c8,29,40),(0xae0ef2da5da29da1935c,29,45),(0xec40a088719449aa938,29,47),(0xb4a39a6dbbb619f8430,29,53),(0x14f43ab1af1efd2814bc,29,56),(0xf9ac2d91bcc086996a,30,43),(0x2b12c2ebaa501874641e,30,48),(0xb774c7676b0982bd97d0,31,35),(0x347c61967ee911a3d4e,31,43),(0x140b053d6847fa4f9cd0,31,46),(0x7d61fd84c42c16a07540,31,47),(0x74487fad9f4c18b3ac3e,31,48),(0x14337bd0b763150b35e2,31,55),(0x11b58ba1921138047b2e,32,49),(0xc9d3d47fcfcee1b3836,32,56),(0xaa6af6cc1085857849b8,33,46),(0x72f58d222f326c32c5e,35,39),(0x34005a5cd0ce09b7938,35,42),(0x44fe22cb716fce85e90,38,44),(0xca96c036ddb65b698f,39,43),(0x7d2fd5364adbd39eeaf,39,48),(0x17c607525beebac40fb8,39,53),(0x5d6ecad8d9a7c0f68ae,41,45),(0x14e28eaf0da5e2574c19,41,46),(0x4a88794d74d86ce213,42,43),(0x5e70071c6fcea26635,42,46),(0x5d216a33385b8889f4d,43,46),(0x10043d2b86de32a0efe7,43,52),(0x500c463eb1bc701dc9a9,47,47),(0xc2dc63618ab8e2eb1745,47,49),(0x43d023688207b7c5d713,47,56),(0x6b93c2c4c6ad38d10e83,49,55),(0x85ec1c0153a5ff4d71a4,52,55),(0x9ff6fffce0f5a09cad,55,56),(0xb46abf19c3bd520c94ca,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2346 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2346

namespace W113Vega13.C04.N2350
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2350
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2350.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2b24f,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩,⟨2,0x3ba1c,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x30bb4,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1330201370134012c06]⟩,⟨2,0x3eae7,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370134013306012c02]⟩,⟨2,66622,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013402]⟩,⟨2,34623,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402013202]⟩,⟨2,20436,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201370134013306]⟩,⟨2,1001,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1340133012c06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2350.length) := [(2197,0,0),(4730,0,1),(3641,0,2),(4485,0,3),(3734,0,4),(3977,0,5),(3414,0,6),(3045,0,7),(3541,0,8),(2904,0,9),(2504,0,10),(4217,0,11),(3846,0,12),(0xb9eff,0,29),(0x4adcb8,0,53),(2934,1,1),(4226,1,2),(3528,1,3),(3976,1,4),(3216,1,5),(3246,1,6),(2874,1,7),(2757,1,8),(2956,1,9),(2406,1,10),(3193,1,11),(3541,1,12),(2396,2,2),(2892,2,3),(3311,2,4),(3536,2,5),(3192,2,6),(3452,2,7),(3520,2,8),(4087,2,9),(4126,2,10),(3327,2,11),(3197,2,12),(0x2bdba4,2,51),(2253,3,3),(3759,3,4),(3450,3,5),(4142,3,6),(4512,3,7),(4428,3,8),(3415,3,9),(3140,3,10),(3273,3,11),(4173,3,12),(2159,4,4),(3167,4,5),(4476,4,6),(4561,4,7),(3824,4,8),(3265,4,9),(3470,4,10),(2837,4,11),(4098,4,12),(2323,5,5),(3422,5,6),(3394,5,7),(4419,5,8),(4250,5,9),(3102,5,10),(4461,5,11),(3893,5,12),(2073,6,6),(4616,6,7),(3679,6,8),(3458,6,9),(4858,6,10),(3273,6,11),(3677,6,12),(1960,7,7),(3015,7,8),(3754,7,9),(4688,7,10),(4193,7,11),(4135,7,12),(1709,8,8),(4117,8,9),(4207,8,10),(5242,8,11),(3846,8,12),(2418,9,9),(5010,9,10),(4017,9,11),(3529,9,12),(2474,10,10),(3389,10,11),(4131,10,12),(30176,10,39),(1950,11,11),(3572,11,12),(1858,12,12),(0x73fb3,13,36),(0x7450e,13,51),(0x336f9,13,52),(0x61725,13,53),(71022,14,51),(39787,14,53),(18420,15,29),(0x84cb9,21,49),(0x65e90,21,51),(20626,21,53),(0xac803,22,46),(0x60ac9,22,49),(0x25f57,24,29),(0x4179d,24,36),(0x121946,24,53),(0x66595,25,52),(0x18ea4,26,29),(0x46291,26,51),(36342,27,29),(4054,28,36),(73638,29,32),(87882,29,33),(0x80b0e,29,40),(34402,29,41),(0x84bec,29,50),(0x61e00,29,53),(0xccfaa,29,54),(0x57213,29,55),(23784,32,39),(0xc1ecf,34,46),(0xcdc20,34,47),(0x42a2e7,35,36),(0x16d5e2,35,53),(0x459dd,36,40),(0x3c4e4,36,44),(0xe3e51,36,49),(0x1e58cf,36,54),(0x36749,36,55),(29189,37,43),(0x19381,37,47),(0x483d5,37,48),(533,38,43),(30820,39,40),(5742,39,43),(24617,39,47),(22358,39,50),(8685,39,54),(0xac5c6,40,52),(545,43,43),(25677,43,46),(45247,43,47),(31132,43,49),(3625,43,51),(8303,43,55),(0x7e196,44,47),(0x1bac04,44,48),(0x5cceb,45,49),(0x342465,45,51),(0x3e1b56,45,52),(0x163451,45,53),(0x188e4f,46,47),(0xc0cac,47,49),(0xc0e35,47,51),(0x620a1,47,53),(0xfeb68,48,49),(0xd9a8d,48,51),(0x13ddb1,48,53),(0x3ca18,50,51),(0x2f2c79,50,53),(0x9572f,51,51),(0x6c12e,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(460,![2,0,1,2,-2,2,-3,-4,0,2,-1,4,0]),(448,![18,0,6,24,-23,20,-25,-40,1,15,-14,39,-2]),(1694,![5,4,-7,-19,-5,-17,11,39,30,-8,-5,-40,-1]),(1021,![34,23,-26,16,14,5,-5,-6,-5,-30,-40,0,6]),(386,![3,5,-9,8,9,21,-38,10,7,-31,40,-4,-36]),(5504,![1,0,-1,2,2,-4,3,3,0,-1,1,-3,1]),(191,![6,3,-12,23,16,-40,27,31,1,-14,9,-33,8]),(1469,![12,-31,-14,4,-12,8,-4,23,40,-34,8,23,-19])]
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
theorem conclusion : AffineWireTree.Solves t2350 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2350

namespace W113Vega13.C04.N2351
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2351
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2351.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x8b3a8a94b734f97eae086a4,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩,⟨2,0x6a0641f18de9b78b8544938,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x3c93658cd49c46203d4785c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x12f453e2dc3984d8943fa378,0x1110010000121,[.raw 2 0x15f7fdd 33 0x133027d360196350293347d3101962e0b2b7d280627781d0a1a32190a1703a919]⟩,⟨2,0xc97a1804feb9b4d000fe53a,0x111012000011,[.raw 2 0x3577ff5 15 0x12c021937192e192d012b0126190b]⟩,⟨2,0x2f96dade26ecb057a6e2306,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13002012e02]⟩,⟨2,0xc554909b59cd6dde775de5e,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1937012b012632221909012e012d012c06]⟩,⟨2,0x87110b6e24813e6f8ffb29e,0x1011021000011,[.raw 2 0x1d7dff5 19 0x13702053605330a320f2e0a22021d08180f0f]⟩,⟨2,0x66b6afa81a38546cfe0d692,0x100120111100,[.raw 2 0x37df55f 19 0x53605330a320f2e0a22021d08180f0f013702]⟩,⟨2,0x99a56757f4a0ec3a6d66594,0x100102111100,[.raw 2 0x37df55f 28 0x46324b2e032b1e20021b021a1a1802171c120211020f019617013702]⟩,⟨2,0x2e21b9af61d26cdd8bd9e96,0x1110010200110,[.raw 2 0x15f7fd7 17 0x19371933192e012b01263222190d012802]⟩,⟨2,0x351866e599c95fe1df43e22,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202013102]⟩,⟨2,0xc52497c58c483161241a5e,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x2bec17bbe12d8309a7197c0,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13102013202]⟩,⟨2,0xd3aa6d74f9ea1bdbd99978,0x100100111120,[.raw 2 0x37df55f 31 0x373601912e082b4622241d081c161a161808130e121610160f01c819013702]⟩,⟨2,0x32014f110c9b8ebcb547a90,0x1101101010021,[.raw 2 0x175ddfd 27 0xf370f3305310f2e012b0a24081d06180a12020e020d1917013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2351.length) := [(0xa66c2e66eb1f37e6bc907d0,13,29),(0x214197cefba8f569e02da34,13,43),(0xc7986947807334190605340,13,53),(0x3f8b4118925e818019bd4e,13,54),(0x3822f80b2542fb459a2b010,15,29),(0x373cd08d7190545732800a0,15,32),(0x182e4a9b89dd0aba76dca2ac,15,53),(0x1982dec5edd43342722e6ba8,15,54),(0x26562078a82c01d83609b88,16,24),(0x20cca3941d0a4a8ffe6495e,16,43),(0x1f8d3d749c00b623d8f195ca,16,45),(0x38791c0085636d85890ab9e,17,43),(0x12da665bc2f56933b52c64a6,17,46),(0x15f419a3e9cc66f9ebd2c7f0,18,18),(0x2b2a7c1ea368b4f3de7bbdc,18,43),(0x2cc10c5fd376e9ce15a2dd4,19,45),(0x1323adc249187f242c497c6c,20,24),(0x16897e02f6a11e84ba3c0c60,20,50),(0xb865b8bef9fbb8e788cc434,21,36),(0x231bcb9204dac85eba46881a,21,53),(0x271cdd09e28d592b173d7558,22,46),(0x20092fdaca8d06a5459251a4,22,54),(0x14fcc81cd933caf86ecc6688,23,49),(0x357a98f7bea06033ff3ffb78,23,55),(0x5febcfc07033c6e45dc0304,24,28),(0x668ab1cffaa7e642186bdb8,24,29),(0x143f68196d619061d2ee35a,24,41),(0x6d5f1a9f6bc2f7227763fec,24,47),(0x114d864a9af296b0944c8ae0,25,34),(0x168462c72d30ffec643b3c42,25,47),(0x33843480df8981279a741346,25,55),(0x3c9e2ee0ad09e671ae3fe88,26,29),(0xd6c198620fa0bca7a13414,26,43),(0x4d7a57d097b494571c574d8,26,45),(0xa0bcdb526674b7d1300940,26,47),(0x2c707b1793ff974323d6df42,26,49),(0x264228e381571c6d22c71c64,27,53),(0x6032b6f5ad1dbf4262e7fc2,27,55),(0x31808a97f5c9acd02152b908,28,46),(0x134f9e977bb3fc476cd2a118,29,30),(0x40972d0127793dbe876c12c,29,31),(0x254dc9373e38a307c179454,29,33),(0x2c9adb51076cee6a12a1932,29,41),(0x688994a5e6e0a9a213a8f5e,29,49),(0xf924bc7640912fb9500936,30,51),(0x9a63f13c8f57feac436bc54,31,47),(0x827c6f1f7574a24d2fb626,31,55),(0x465b584f0b45603bd9c579c,32,32),(0x44b6f35e2f5eb78eb52ea,32,38),(0x9d412cd6dcd94ce842fd254,33,34),(0x1f9910544df706b5c82648,33,43),(0x540ca48e83184fddf1820ac,33,49),(0x9adc42ee9afe47d11b7f7ee,33,53),(0x248551cbc6a87bdc5f32b0ac,33,54),(0x3a44f1febe42c96abf4173a,34,38),(0x60272fc1d8e6a9b0c86745c,36,38),(0x8735393f6b03031c5ad468,36,41),(0x5882a16d0e1fc153c457210,38,46),(0x346804b1ce8d83a1bf217d,38,51),(0x2727f390d16d4d7f9a936c,39,43),(0x279b33cb3096e0fd240c455,39,55),(0x46efb215ca73b4993369d62,41,45),(0x27a945412d1cc5378f28cda,41,53),(0x4069ac10952b2e157201ae5,41,54),(0x896f7eb47dd9366902738f,42,46),(0x382cd6f8a1723e982bc9e1,42,50),(0x19c6afaa9a5cd59a956c84,42,51),(0xc17f2b3754dafc2aeb01f5,42,55),(0x6d6abffcbd9984da069a6,43,43),(0xede7238b2a2a7240004df9,43,46),(0x27474d88f2aea1293499833,43,47),(0xf6aaa53193468b9793623f,43,52),(0x761f65af19a05d95a3bf975d,45,46),(0x3d35cff93dcfb1159b3c9f00,45,49),(0x3c13d5ba803fdf2e9550c998,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2351 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2351

namespace W113Vega13.C04.N2352
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2352.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xf12c78619606b678,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x17825c6101da52aca,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x9a17bf8a65f4b8,0x1110010000121,[.raw 2 0x15f7fdd 33 0x133020196350196347d317d3002932e0b2b7d280627781d0a1a32190a1703a919]⟩,⟨2,0xc57a83a0bfbf7cea,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩,⟨2,0x11175edcb972e3f14,0x1011010200110,[.raw 2 0x1d77fd7 25 0x3236193519331930192c012b0126322232110133012e012806]⟩,⟨2,0xbae62a3d24fd9080,0x1010010200110,[.raw 2 0x1df7fd7 29 0x136013501330619331e2e192c012b19280c1c021b021a0a180c123c15]⟩,⟨2,0x567ed44afcc54270,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13102013202]⟩,⟨2,0xe815f308041b14b4,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0xa53ba66ded31508c,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x28452283eb538780,0x101101211001,[.raw 2 0x375dd7d 29 0x19331e2e192c012b19280c1c021b021a0a180c123c1501360135013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2352.length) := [(0x15ff82cd9138c5ccc,12,43),(0xbb92f76494af4490,13,13),(0x3195f51f76cae638,13,24),(0x5907e2891a99c940c,13,36),(0x35d0de183f06ea5a,13,43),(0x14321c58b83e0c9c,13,45),(0x26cb27a602a2f2e22,13,47),(0x48484df1872f80a8,13,48),(0x51c9fa6dedddcbc6,13,49),(0x85ae58f3bda92322,13,51),(0x90c61e31c4af9cde,13,53),(0x15548b6ae24c45608,14,46),(0xea2f412d889f7264,15,47),(0x219d1069a66312bdc,15,51),(0x8fefc2aba6db9c20,16,48),(0x2a9c941e4f3db0d0,17,43),(0x99b7d7a2f54801b8,18,35),(0x36da3ae957ac36e28,18,46),(0x27d84d8902dab8ed0,21,51),(0x487a9989545b4da40,22,51),(0x77e7b36674dc5210,23,36),(0x5929d46f44bca0006,23,48),(0x139236fb9f337a2ec,23,53),(0x5796bc99f38432d9a,23,54),(0x16be72e551a27c3c8,24,29),(0x874ca79eb0b115de8,24,36),(0xafec2a4856ea7134,24,48),(0x84557f50fd7f36a20,24,53),(0x1cd71c2026ac06b28,24,54),(0xabeab7e8b87f2ac,25,25),(0x1184a0d40caf4710,25,36),(0x322f00d9cf36a0bfe,25,48),(0x222b8f8a17651fed0,25,49),(0x2282839eac69d2c9e,25,54),(0xb69f6d9d1a1790e6,26,48),(0x1e6378d286a5a49c2,26,51),(0x52ba7cd5e8844f7a,26,54),(0xb562a2c6630c6ae0,27,29),(0xc607b1465519c95c,29,29),(0x628e21a5fc1abcb0,29,34),(0x286ce0d66fa7b2710,29,36),(0x79a67aa4146b0e010,29,53),(0xdfeb26f5cff900b2,31,48),(0x2b803fb2726ee2ecc,31,53),(0x64d321eb47a8d888,32,46),(0xd848585827f88b46,32,54),(0x16d06801bdf806002,33,51),(0xe5b72d6606e7018,34,43),(0x3e76f15e125c30e8,35,43),(0x9728adaafe6afa524,35,46),(0x8cc1506ce6a16e2b0,36,36),(0x3afb15c5b88075130,36,47),(0x1446f81ffcdc5e6928,36,50),(0x19d6b09c50c0537,38,38),(0xb9f730c990b0f,38,43),(0x56da7d954eea91,38,46),(0x51539609f7e5f42,39,43),(0x103832c45f1177b,39,48),(0x179f92fa0792b1a,43,43),(0x6abf3929e312cb61,43,47),(0x1038f096c0638284,43,48),(0x22ae581afdcc24d7,43,49),(0x1246c6c04f3395d0,43,52),(0x1d2285389b7649e3,43,54),(0x23f7888642d80ba,44,44),(0x1512d48d502ca93494,45,46),(0xb15b391d412bda6b8,45,49),(0x6021faeda171e4ab1,45,51),(0x42af99d6fb4f4800a,45,52),(0x448683b5aa71c0ae7,45,54),(0x633714fe47f28efd9,46,48),(0x5b1de43655318952a,46,54),(0x70535a0f56ae9baa,47,47),(0x1fd94a9dd96f5e842,47,49),(0x708bfbdb0502cb0e0,47,51),(0x91556f27a04b128fe,47,53),(0x263599d22adb71f39,48,49),(0x1106fa9c0bc2e4b1b,48,53),(0x410d75adaf2a0816,49,50),(0xc03ee5846f68fd75a,50,53),(0xb7d1d8102e26a0d2c,53,53),(0x92425bad63c5cbba4,53,54)]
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
theorem conclusion : AffineWireTree.Solves t2352 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2352

namespace W113Vega13.C04.N2355
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2355
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2355.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x6933649fd91421cbdd42,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x351bd9b5205498f41266,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x51c02fac791196372008,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x5f62ab3b15848059845a,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x7cc20532f79467cb1d2a,0x1000100111120,[.raw 2 0x1fdf55f 25 0x233705351431192f052e052d012b0621061d06133215012c02]⟩,⟨2,0x11fc262b4112f28ee1da,0x1211010000111,[.raw 2 0x1d77fd5 8 0x133020904012e02]⟩,⟨2,0x4cbcbc6200f7965de600,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩,⟨2,0x57ea960f1747b7826c36,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202013102]⟩,⟨2,0x93bd134f702a88ed6e36,0x1000010101120,[.raw 2 0x1ff775f 24 0x137020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x3db729ce05d1425ba684,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d012e02]⟩,⟨2,0x1053ab852afc927e0bb4,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2355.length) := [(0x3d62cdeb60d8df225dcc,4,29),(0x5299be683b8438def116e,4,47),(0x546c5600405d0dd9e2194,10,24),(0x37d8a283309754fd0474,13,13),(0xee89ac517b363a6bd7a,13,43),(0xba2db7d2ad6dbd607e1c,13,45),(0x51ecdd7e74088fc9224a,13,50),(0x250b9ababb67d641bf94e,14,55),(0xbbde107ad8f6d08628d6,16,48),(0xc575e792cc8d8ebf7cc,18,48),(0x6b553b5e293a8d588b8a,18,55),(0x66066ea13e180b325680,22,36),(0x1b3317eaf4bd218f9898c,22,44),(0x9ff55ac61f124d9f1bba,22,51),(0x10463781980e90377bac,22,55),(0x25359ee3b21dcddba748,23,48),(0xc8dd163c0b2522285104,23,55),(0x56d9b56a0b0f099a87b0,24,24),(0x16c57950526f20f645e60,24,34),(0x514095a9b26c095cc7524,24,36),(0xd9d9faa6cfe50d175cc4,24,44),(0x88de240b7a83019f0e6c,24,51),(0x22f00fc623310ed3269c,24,54),(0xd612c08a86feda403a0,25,29),(0xf3f5b8274197cd83c294,25,36),(0x118030c6545ac9e0a7dbe,25,47),(0x1089abf6e9606dd88ca88,25,55),(0x22ff451b92f9ba7470a74,26,47),(0x1662ed126b6cef59c8ec6,26,55),(0x88eb91cab1c165670a26,27,51),(0x4172dadddedd049bfa00,29,29),(0x30cf702ac2ea178d4c58,29,34),(0x29bb63d031a9793b7cc38,29,36),(0x16cbe559562950d878e,29,43),(0x408bbbaafe30561070af4,29,45),(0x476a3afe828bef38d19e,29,50),(0x987beee673edb14bf17a,32,46),(0x2dc14c474b003309669f4,32,54),(0x1b4b0c2e165527a72839a,32,55),(0x3cdc18cebc1476382eb6,33,47),(0x135c3366f3d180ab91e10,34,34),(0xf02ee744fcefb329fc66,34,49),(0x2bcf0aee5d75bedde624a,35,46),(0x8d087d0230475193d52c,35,52),(0x8223fae5546f9d29654d0,35,53),(0x2488f7e86b56c542f3ee2,35,54),(0x107b996807df2d1d75274,36,36),(0x16836ab9045bc0402eb76,36,40),(0x508ba8064efb3361b85ba,36,47),(0xa6ea372d6d6fa2c637370,36,50),(0x5b3f40dbc69b517a363,37,43),(0x24136c4fd54eb4807606,37,48),(0x4448f5cfe05eaea8339,38,43),(0x3a8cfff6b3d497ca895,39,48),(0x4c82dfec009cbd9dced9,40,47),(0x31b64fa6bdce9d49a4357,40,49),(0x1a793407aa37e01d52e,41,48),(0x22c2bef26723422808d,41,50),(0x5ef7b896842c57ff06d,43,43),(0x93071550c36da5dadab9,43,44),(0x38d190b8790f75adab05,43,46),(0x4da01c3093791baf7a00,43,49),(0x3a07c050167bb70e227,43,51),(0x1fe0a57672bb3087b700,43,53),(0x4917c0d5251e25ca1502,43,54),(0x86bb9913daaf2fff197d2,44,50),(0xf951b054c8767f898c03,45,46),(0x147bb23bd15c75c17b204,45,49),(0x354769627eee3d2bf221,45,52),(0x32799c485af133cb35044,45,54),(0xe4f9f49dd87b63019b544,45,55),(0x3d1a70df47b4b601589c,46,48),(0x23626ee1ef148ecac2767,46,53),(0x2a2595a6a93cac7aaae9f,47,49),(0x7e2e554945cc20c01138a,47,50),(0x9f35ff9ce5da5bac3130,48,49),(0x2a25122fb303da5af0a5b,48,53),(0x19428cb9be75611e37c3f,51,51),(0x3cb909c79bf574acbc880,53,53),(0xb64288205d8563592238,54,54),(0x225d0077ef491abf6f90a,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2355 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2355

namespace W113Vega13.C04.N2358
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2358
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2358.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x41304,0x1200100111100,[.raw 2 0x1fdf55f 29 0x5370a361435193305310f300a2f2d2e012b14230a2208182819012c02]⟩,⟨2,35757,0x1000100111120,[.raw 2 0x1fdf55f 31 0x1434193314310a300f2f232e0a2d022b0a24061d0419041602102d1b012c02]⟩,⟨2,82198,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x29a98,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,11117,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x1f090,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩,⟨2,86719,0x1010210101100,[.raw 2 0x1df775f 29 0x139020538143505330a310f2e0f2c012b0528021f0a1d041a02122819]⟩,⟨2,0x20970,0x101201010011,[.raw 2 0x377ddf5 29 0x538143505330a310f2e0f2c012b0528021f0a1d041a02122819013902]⟩,⟨2,85941,0x1000210101110,[.raw 2 0x1ff7757 14 0x138013401330130012e0a013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2358.length) := [(6901,0,0),(14506,0,1),(15641,0,2),(15116,0,3),(14881,0,4),(15006,0,5),(15198,0,6),(15045,0,7),(14874,0,8),(15569,0,9),(15412,0,10),(15181,0,11),(15491,0,12),(0x113fec,0,47),(7303,1,1),(15397,1,2),(15054,1,3),(15227,1,4),(14986,1,5),(14892,1,6),(14291,1,7),(14958,1,8),(16007,1,9),(15302,1,10),(15457,1,11),(15191,1,12),(7381,2,2),(15059,2,3),(15030,2,4),(15279,2,5),(15277,2,6),(15766,2,7),(15329,2,8),(14292,2,9),(14837,2,10),(14846,2,11),(15138,2,12),(7553,3,3),(15115,3,4),(15110,3,5),(15134,3,6),(15141,3,7),(15106,3,8),(15107,3,9),(15146,3,10),(15129,3,11),(15097,3,12),(0x8faf4,3,22),(19685,3,39),(35260,3,42),(0x30199f,3,44),(0x24aef5,3,51),(7483,4,4),(15171,4,5),(15069,4,6),(15534,4,7),(15141,4,8),(15324,4,9),(15183,4,10),(14826,4,11),(14636,4,12),(7510,5,5),(14962,5,6),(14789,5,7),(15018,5,8),(15219,5,9),(15334,5,10),(15335,5,11),(15165,5,12),(7527,6,6),(14197,6,7),(14952,6,8),(15887,6,9),(15136,6,10),(15553,6,11),(15117,6,12),(6614,7,7),(14797,7,8),(16026,7,9),(15929,7,10),(16394,7,11),(15386,7,12),(0x1249be,7,48),(7501,8,8),(15287,8,9),(15378,8,10),(15321,8,11),(15137,8,12),(7601,9,9),(14245,9,10),(13814,9,11),(14466,9,12),(7704,10,10),(14771,10,11),(14651,10,12),(0x5cdfe,10,50),(0x19d91,10,56),(7310,11,11),(15374,11,12),(33367,11,43),(7746,12,12),(0x86bdae,12,35),(5230,13,43),(0x4eb61,13,48),(36679,14,43),(0x2ff91,14,46),(0x2929b,14,48),(12218,19,43),(0x1eb33,19,46),(0x5e505,21,46),(0x1e89e,22,46),(0x22639,22,55),(0x9a570,23,35),(0xd1b00,24,35),(0x1e3918,24,36),(6559,24,44),(0x3f6e0,24,47),(0x2b267,24,54),(0x22b9e,24,57),(912,25,43),(0x36bd8,25,48),(0x3a0ea,26,48),(15552,27,43),(21524,28,43),(0x5c298,28,46),(0x92939,29,45),(0x6f46d,29,46),(9969,30,43),(0x3af34,30,48),(0x1a867,32,46),(0x19f92,32,57),(0xad917,33,46),(72604,34,43),(0x158312,34,50),(0xca27b,34,55),(0x1c782b,35,35),(23826,35,43),(0x27a0ae,35,46),(0x43635,35,48),(0x14df51,35,49),(0x2be90e,35,51),(0x10f476,35,53),(0x136071,35,56),(0x1e9a6,35,57),(0x1a3cc8,36,51),(8689,38,48),(28928,38,57),(1987,39,43),(3293,39,48),(0xda50d,40,49),(0x5b56f,40,54),(21735,43,44),(0x156b76,44,45),(29088,44,47),(0x13a870,44,50),(0x4dfc29,44,55),(0x71c29,44,56),(0x1f2683,45,52),(0xcccd1,45,54),(0x8c04c,46,54),(0xf904c,47,51),(74846,47,53),(0x504e8,50,51),(0x180193,50,57),(0x686b7,51,51),(0x22cf3,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(80,![13,13,-15,0,23,7,-40,16,10,-4,14,-3,-40]),(649,![18,27,-22,0,9,3,29,40,6,-38,-27,-36,14]),(1907,![7,7,-8,0,-3,-4,8,0,-5,-2,-40,2,35]),(73141,![1,2,-2,0,-1,1,0,4,1,-2,-1,-2,-2]),(107,![14,16,-17,0,-12,11,4,40,11,-21,-11,-17,-22]),(2196,![40,12,-7,0,12,-1,-16,-20,3,-3,-2,12,-10]),(2575,![2,-10,12,0,-10,3,-13,8,2,-40,14,23,19])]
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
theorem conclusion : AffineWireTree.Solves t2358 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2358

namespace W113Vega13.C04.N2359
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2359
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2359.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x107811fe,0x1200100111100,[.raw 2 0x1fdf55f 23 0x143914362833142f282e012b10180a12020f4113012c02]⟩,⟨2,0x558d992,0x1210010000111,[.raw 2 0x1df7fd5 23 0x133023239193619344b2e322c012b0127141c1e187d13]⟩,⟨2,0x9a573ff,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x42f8e17,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩,⟨2,0x3269e8,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402013202]⟩,⟨2,0xcac991,0x101001010021,[.raw 2 0x377ddfd 21 0x1390219311930192f192c012b0127642432233211]⟩,⟨2,0x34036d8,0x100101010021,[.raw 2 0x37dddfd 21 0x13902240419311930192f192c012b01273223320f]⟩,⟨2,0x89c685e,0x201001010011,[.raw 2 0x3f7ddf5 10 0x1390201360132013106]⟩,⟨2,0x33de922,0x1011010101120,[.raw 2 0x1d7775f 21 0x19311930192f192c012b01273223320f0139022404]⟩,⟨2,0x382fde,0x200101111000,[.raw 2 0x3fdd57f 21 0x12e02053905360a33052c021d04180216020e0f11]⟩,⟨2,0x54c1415,0x100101211000,[.raw 2 0x37ddd7f 21 0x12e0219371933012b012932220a18141614156411]⟩,⟨2,0x1a97447,0x1000210101110,[.raw 2 0x1ff7757 14 0x138013401330130012e0a013702]⟩,⟨2,0xaf684f,0x1000210100110,[.raw 2 0x1ff77d7 14 0x138013401330601370130012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2359.length) := [(0xae53d,0,0),(0x15d88c,0,1),(0x15e1fa,0,2),(0x15da28,0,3),(0x15d756,0,4),(0x15da76,0,5),(0x15de91,0,6),(0x15d8a6,0,7),(0x15d5f5,0,8),(0x15e460,0,9),(0x15d454,0,10),(0x15d208,0,11),(0x15dc15,0,12),(0xaeaa1,1,1),(0x15dd08,1,2),(0x15d6e8,1,3),(0x15d806,1,4),(0x15db30,1,5),(0x15da39,1,6),(0x15db72,1,7),(0x15d8b3,1,8),(0x15d78e,1,9),(0x15dbb2,1,10),(0x15dd56,1,11),(0x15de4d,1,12),(0xaeb8e,2,2),(0x15d6c6,2,3),(0x15dadc,2,4),(0x15d9b1,2,5),(0x15d945,2,6),(0x15d950,2,7),(0x15da93,2,8),(0x15d765,2,9),(0x15db14,2,10),(0x15dbea,2,11),(0x15d5fd,2,12),(0xaedc6,3,3),(0x15da9c,3,4),(0x15dab9,3,5),(0x15dac5,3,6),(0x15db16,3,7),(0x15da9a,3,8),(0x15dafc,3,9),(0x15dafc,3,10),(0x15dabe,3,11),(0x15dadf,3,12),(0x93254511,3,36),(0x2c35aa5,3,39),(0xdc10660,3,48),(0x7e91ecca,3,51),(0xaec61,4,4),(0x15d993,4,5),(0x15d97f,4,6),(0x15da98,4,7),(0x15dab6,4,8),(0x15dba6,4,9),(0x15da2e,4,10),(0x15d9da,4,11),(0x15da89,4,12),(0xaed12,5,5),(0x15d94b,5,6),(0x15d9a5,5,7),(0x15d95f,5,8),(0x15d90f,5,9),(0x15da4c,5,10),(0x15daee,5,11),(0x15d86c,5,12),(0xaeac4,6,6),(0x15dab7,6,7),(0x15dbae,6,8),(0x15d2bd,6,9),(0x15de85,6,10),(0x15dfa3,6,11),(0x15d98e,6,12),(0xaec35,7,7),(0x15d9b0,7,8),(0x15dc80,7,9),(0x15da84,7,10),(0x15d87e,7,11),(0x15d717,7,12),(0xaecc2,8,8),(0x15de5b,8,9),(0x15d7d6,8,10),(0x15d6e8,8,11),(0x15db79,8,12),(0xae5f7,9,9),(0x15dbfb,9,10),(0x15e0ff,9,11),(0x15e275,9,12),(0xaec5f,10,10),(0x15d5da,10,11),(0x15d95f,10,12),(0x7a307bd2,10,45),(0x83526d84,10,50),(0x58e36224,10,56),(0xae940,11,11),(0x15d6fb,11,12),(0xae777,12,12),(0x196666b,14,43),(0x8e780ea,15,48),(0x9203d12,16,48),(0x263599,17,43),(0xcab7c5,18,43),(0xc5cf26c,18,46),(0x269e848,19,46),(0x1acaafdb,21,46),(0x22e16a,22,43),(0x15531db6,22,48),(0x8cd6d8,23,43),(0xf42ab85,23,47),(0x32467f6,23,48),(0x1bfea73d,24,35),(0x7d6c658c,24,36),(0x2587ce,24,43),(0x209a0f3,24,44),(0x495b906,24,54),(0x232cee61,25,36),(0x13d7b504,25,48),(0x502b9e,26,43),(0x744e238,29,46),(0x325d3e,31,43),(0x4e40fa9,32,44),(0x266f8379,33,46),(0x1cfe2890,35,36),(0x15145dd,35,43),(0x6a75b0bf,35,45),(0x345c59f2,35,47),(0x76d6ebd7,35,49),(0x27955be7,35,54),(0x4523f4c6,36,45),(0xc056fb6,36,47),(0x9c37235b,36,50),(0x144dd345,36,51),(0x4143c4cb,36,56),(0xe61068,38,48),(0x2a857,39,43),(0x5a2f76,40,44),(0x4cedcba0,40,49),(0xc87c0,42,43),(0x6b2761,42,46),(0x40c20bc,43,54),(0x20cf18b,43,56),(0x8077d0ce,44,45),(0x740c50b2,44,50),(0x1fc427a4,44,55),(0x6113d820,45,52),(0x359dfaf3,45,54),(0x49bbeaaa,46,54),(0x5b82ed,47,48),(0x4792e325,47,51),(0x1b483f09,47,54),(0x80aea60,47,56),(0x45ab28a,48,48),(0x17bd73ce,48,50),(0x508aff5,48,56),(0x1ef313ae,49,50),(0x180bd3c1,50,54),(0x20aecce,50,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x258d988,![4,1,-1,0,3,-2,-2,-2,-1,-1,-1,2,2]),(19888,![40,19,-20,0,14,-3,-19,-18,11,3,0,-2,-22]),(0x1201db,![11,-4,3,0,2,25,-17,-13,-13,1,-40,-8,31]),(0xcdf4d,![16,-10,3,0,-13,7,-20,12,8,-40,16,28,14]),(0x135ed1b,![2,1,-1,0,0,-3,0,-1,2,1,3,2,-4]),(0x23dd00,![18,9,-10,0,-4,-26,-5,-15,23,12,32,17,-40]),(0x95ec8,![38,-8,-12,0,10,-2,-17,6,1,-40,10,30,29]),(0x56eed,![38,-5,-32,0,37,-20,-7,-19,35,37,-39,-40,25]),(0x7b0aa,![9,4,-3,0,-13,-6,-12,12,1,-13,33,32,-40]),(0x4f263,![40,25,-21,0,15,-10,-1,4,17,-24,-13,-12,-2]),(0x100996,![0,16,-19,0,-3,3,20,1,-8,40,-8,-17,-36])]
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
theorem conclusion : AffineWireTree.Solves t2359 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2359

namespace W113Vega13.C04.N2362
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2362
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2362.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4152d99e1ba8efd4818,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0xce066c0d6b8de61ed60,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0xede103accbd5f26180,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x8900f84d4cb2e566828,0x100101211000,[.raw 2 0x37ddd7f 21 0x12e0219371933012b012932220a18141614156411]⟩,⟨2,0xee595c02aec5f4fa90,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩,⟨2,0x33d464a54d3104b7c20,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0xd87eea0e7f3aab457d0,0x1200100111100,[.raw 2 0x1fdf55f 32 0x2838323628353c330a316e2e142d052b3c2204191c180a12120f01af1b012c02]⟩,⟨2,0x72555c6c76a9df9e0a8,0x211011000011,[.raw 2 0x3d75ff5 32 0x12c022838323628353c330a316e2e142d052b3c2204191c180a12120f01af1b]⟩,⟨2,0x3341fc61ec875de7b90,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0xca5e62f54bf802c1fd0,0x110201011001,[.raw 2 0x35fdd7d 11 0x13a021931012b012a1907]⟩,⟨2,0x7719a9ac5d5685ab5c0,0x110101021001,[.raw 2 0x35ddf7d 21 0x13a020d2b0729012602ac230a1a78183c0d02c50f]⟩,⟨2,0x7ca56d69b1f83232f48,0x1000100111120,[.raw 2 0x1fdf55f 40 0x4f139323601c83504d83406d23103902f01c82e06a02d5b2b102932245a1902b61010821b012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2362.length) := [(0x2f67614d2eea2c85f540,3,29),(0x96192ca49708ed93e,13,43),(0x8be9d9ac6f9f7d25e58,13,46),(0x8c0d063537fcb8981e0,15,36),(0x29c62010e247eea9e96,15,43),(0x1360f7872855c35653e0,15,54),(0x1626467856f0cf419350,16,34),(0x596140da162ad47c48,17,43),(0x1c189542af43f10dd040,18,35),(0xeddf8cf98aa4cdd272,18,43),(0x2ed7c3ec2d721f01b4e8,18,46),(0x151cae2b519700585748,18,47),(0x1e7c272ed8fd8cbef8e,19,43),(0x95d972b2663acb10c10,19,46),(0x196a6d543a59007a3090,20,44),(0x4f1ea7bcd8efd4a44d8,20,49),(0x7437dd0b76eae167ed0,22,34),(0x2fa80eb7b1241f75a8e0,22,47),(0x1abe466e3e590b9c1e38,22,51),(0xc002e933826642eda2,23,43),(0x2e9ebf03224656f59fd0,23,47),(0xda9ea38f8c5944448,24,39),(0x50b3f791f8e4c4ae58,24,41),(0x59a2d8038dc541a8fe,24,43),(0xaaca4797d9deaa83b28,24,46),(0x1e505692ad23619f12b0,24,52),(0x1743dc7916e1953231e0,24,54),(0xa152c02bcb0d5dbcb40,25,25),(0xa40dbbbb4c8a0a6090,25,38),(0x51c4a6de6269e4aea50,25,45),(0x4b07e4fb1bfc1ed1920,25,47),(0x8b8f8fa0614164d0938,25,52),(0x200f8ef95f0bc080df58,25,53),(0xd6b6a83b2728c1b2458,26,46),(0x2b38f64ee93011b54fe0,26,49),(0x9e87108003374f3c4e8,26,54),(0x6a134a0535683594300,26,57),(0xa4fd09f0e17b1f58958,27,44),(0x85d8703827dc06a48d8,28,49),(0x5c00abb71699d8468a0,29,31),(0xa6ffef4ae3697b333e8,29,40),(0x17318b624cf3e3264e90,29,46),(0xc82332c23e6d76e6ea8,29,49),(0x61f67e6c662cde921a8,30,49),(0x259b8d161d9ea9a5b828,31,49),(0x7a88d0e9c68f7d28e010,32,36),(0x1ffed3e9d8aa89c655c8,32,54),(0x164e7194dfdb6df5c380,33,34),(0x1af1628b65a56f7f6ce,33,43),(0x462ef518924299b01a08,34,57),(0x2a9001f5b0dabe3b410,35,39),(0x679743032164d682ab8,36,38),(0x6431fb0dc0af86f9048,36,41),(0xe2b51014a61ea2e4f,38,43),(0x455d5ba552e36e14030,38,44),(0x26291f5f4f831d5f808,38,52),(0x159c27e7bba729432b8,38,54),(0x552f47f343b3bde083,39,43),(0x54eefe3197f600bcb4,39,47),(0x3b3935b19f5fd798d28,41,45),(0x113edefe40e5231f704,41,58),(0x1042e68a3aff1857821,43,47),(0x280273b78391b4c3f72,43,52),(0x4bf7a884055ba96c7d,43,53),(0x8d174385a5ce2813ebec,44,55),(0x2b346f2d4eecea4b86c0,44,58),(0x504fde834a44cf44df8,45,51),(0x2096c6e995ad3c33abf8,45,54),(0x11353c2734e5d8f75c28,45,57),(0x63d9131cdc8b87d01874,46,47),(0x455e6e5aa2bcd3f27ea8,46,56),(0x1428e253acbeb00f1a20,47,51),(0x54800321a36d6bb6e9a8,49,49),(0x25ed31634d6cb623b064,49,57),(0x28582d15e4dc9b1d4258,51,56),(0x563c6d590d32e9ef22fc,51,57),(0x2ff9bbcc8975c9bce434,53,54),(0x3e8047f59f4516b8eaec,53,56),(0x30792c6884065c8bd13c,54,56),(0x1ae771e28b08648eaa78,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2362 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2362

namespace W113Vega13.C04.N2363
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2363
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2363.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x572345338108ca28dca4,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x405c23fbe35d05250d9e,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0xb339ff353397097bf890,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩,⟨2,0x2d371d9a36d00b8e868a,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202013102]⟩,⟨2,0x3a6f2cab750ba5810ffe,0x1110010000121,[.raw 2 0x15f7fdd 27 0x1330205390a340a31052f0f2e0f2c012b0a28021d021904141917]⟩,⟨2,0x13dabaa5c8fedd950dc62,0x1002100111100,[.raw 2 0x1fdf55f 29 0x53a0a3805370a36053505340531052f012b0a280a2208182319012c02]⟩,⟨2,0x2bfb0ca55b40bc5d43ba,0x1200100111100,[.raw 2 0x1fdf55f 33 0x143a3c383c363c355033143101a02e282d072b502220180e121e0f01ff1b012c02]⟩,⟨2,0x22681a474fa992fc780e,0x110101011021,[.raw 2 0x35ddd7d 25 0x193905340531052d0a240221041f081d021704102815013a02]⟩,⟨2,0x7df2b7238f543cd41a1e,0x110101211001,[.raw 2 0x35ddd7d 19 0x539053314240a230220061c0217140f013a02]⟩,⟨2,0x74c650ca5b52c9118014,0x110101010021,[.raw 2 0x35dddfd 21 0x539053314240220061d0219140d013a0130012e06]⟩,⟨2,0x23ab434a2caa314ce4ba,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x1542c0ba1154e2ef2d4a,0x100101211001,[.raw 2 0x37ddd7d 14 0x12e012d012c06013a012f012c06]⟩,⟨2,0xa9d0d7d0c5cd1d625c54,0x1001010200110,[.raw 2 0x1f77fd7 19 0x13a020539053314240a230220061c0217140f]⟩,⟨2,0x2cb1ca7f39e56989e260,0x1001010100120,[.raw 2 0x1f777df 25 0x13a02193905340531052d0a240221041f081d021704102815]⟩,⟨2,0x2692865bb29ec41eb80,0x111201010001,[.raw 2 0x357ddfd 12 0x13702013a0130012e022408]⟩,⟨2,0x76de41d0a7d00fa82764,0x111001010021,[.raw 2 0x357ddfd 16 0x13a0139013706013a0130012e022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2363.length) := [(0x3011d89e1780a0163fa0,3,43),(0xbed358a9a6cba3461f86,13,51),(0x7eb6bf06616883f1ad0e,13,57),(0xc8753c3987f85db4064,14,25),(0x5e0cb060ac98f9c501e2,14,57),(0x8e73aa0c854ca844a664,15,45),(0x584d914cb5550b52af32,15,57),(0x887bea43a6b6e32b3b80,16,45),(0x59fd62ab0746e46f3aa,17,46),(0x48beefd7af99187605cc,17,54),(0x21465bdcb93bbe9b610be,18,46),(0x19d23051acacf291bbfd0,18,47),(0x35492d58f0a331c23fa2,18,51),(0x2163abd6b11b4585d7b92,18,56),(0xe3c64d5e5a4643aa76c2,18,57),(0x1a7fb6edf602859571e,22,39),(0x1294cb3922b8c0356226,22,46),(0xe2b80803beadb1c71a68,22,49),(0x1014b97fcd7590ea68cce,22,58),(0x81a42bb26a33ed95914,23,43),(0xee9a72a12d31a0c9df3c,23,47),(0xbda3e9aaecca74a49b7a,23,49),(0x128e270a598bd31961f0,24,29),(0xffc63b20ff6d9ffb37a,24,43),(0x15e65a03bc892ea375546,24,46),(0x17df18a9439b63fc7cca2,24,49),(0x40b0d89920f6dbf9729c,25,25),(0x52a1d4fa9220fec6a0,25,48),(0x16cf531a6c8000c00eb4a,25,53),(0x29891b15d433747a838a4,26,36),(0x25ac6c26458fe23cf476,26,49),(0x1146f2a4f99136f87e6e0,26,51),(0x14d76df9a491288151ab2,26,57),(0x523f7c74ebd211007bff0,27,36),(0x9d1a89fcc8e4e0ea9102,27,44),(0xdd99721bbe701598792c,27,46),(0x2ca3796929a65570a17a,27,57),(0x44132206e0dff25818f2,28,46),(0x3e50667a4221695832c0,29,31),(0x780493d388cbb5845fd8,29,44),(0x1b23143f4181dcff70680,29,46),(0xd3384213d80a3da05236,29,49),(0x187ff3ab49ed5a80d5fb8,29,55),(0x3f80ab4da8d0d562b95b8,31,47),(0x1928e3b12a0f01a46b0c,32,32),(0x5665131e3034e3279c98,32,54),(0x67aa84412b113f90c484,33,36),(0x25079857b25f57bd8f280,33,46),(0x13df020f8bc412fa9951e,33,51),(0x111555345fa4b3882fa4,35,39),(0x4a11dfd96303a8a6045e,35,42),(0x94d0b90947a2f5262282,36,38),(0x10ca2212771e5f0d6d72,36,41),(0x252e74118675fbed7eb8,38,54),(0x2a23c5b637c1a523199,39,43),(0x16b5a378a9c75fe0fcaf,39,48),(0xf571d8b070148bff757,39,58),(0xba73cb9afc905517f67,40,41),(0x31701a03cdf8153d11b84,40,49),(0xd9ff04d9be97027ea8f,41,57),(0xc7ab665126a2577c87b,42,46),(0x55a64dfec7385358afa,43,43),(0x1c764c0698b3bcc51267,43,46),(0x602c7353ee1a5a14f19d,43,49),(0x1ef9db9c806a3d00be51,43,52),(0x459f63a15996a19f4dd3,43,53),(0x3fc119c1760f3956ef79,43,54),(0x9d063f2fb645e46a74b,43,56),(0x4a005cbb3152f65e687,43,58),(0x156572078409ccc002e18,44,44),(0x1cdbec67c3ef5fb70f070,45,46),(0x18ae2dee53aa1115f85f0,45,54),(0x3c5062ac84b81efe06cb6,50,50),(0x9b6e78184bd036bf955e,51,57),(0x13d0d8ba034849df61855,52,52),(0x16fda0ba68a626231a15e,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2363 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2363

namespace W113Vega13.C04.N2366
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2366
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2366.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xa25b4d5375220f3e7c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x372413876c0f945824,0x1210010000111,[.raw 2 0x1df7fd5 36 0x1330201e13902933801e13105bc2e02f72c182b04276423281d01821c6418281206a019]⟩,⟨2,0x170bbce0ee2a75daf4,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x401da57d11974f8e62,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩,⟨2,0x17e8d12b9804213c9a,0x1010210101100,[.raw 2 0x1df775f 29 0x13b02233505330f31192e192c022b05281422041f0e1d041a04173c19]⟩,⟨2,0x3fa549860e3c9650c4,0x1000100111120,[.raw 2 0x1fdf55f 31 0x23380a3605343231142f232e192d052b3c24081d0e1906160c105f1b012c02]⟩,⟨2,0x7b133bd5fe1feef652,0x1002100111100,[.raw 2 0x1fdf55f 29 0xa3919380f3605350f340a2f022b0f281e22041d141802124b19012c02]⟩,⟨2,0x93aad4b1e4819ef2a2,0x1200100111100,[.raw 2 0x1fdf55f 32 0x2838323628353c330a316e2e142d052b3c2204191c180a12120f01af1b012c02]⟩,⟨2,0xbd3dce06bed18fbe74,0x101201010011,[.raw 2 0x377ddf5 29 0x233505330f31192e192c022b05281422041f0e1d041a04173c19013b02]⟩,⟨2,0x18cbc97ff144255522,0x110201000111,[.raw 2 0x35fdfd5 31 0xa3b143a1938143719360f350a32142e372c042b142878240215461b013102]⟩,⟨2,0x250eadf087daf75de4,0x101001010211,[.raw 2 0x377ddf5 29 0x143a19381e37193505330f32372e232c042b0c1a021908183c19013b02]⟩,⟨2,0x235d18112b52d071fa,0x100101211000,[.raw 2 0x37ddd7f 24 0x12e0203c23a122b052a172905263221321a01e616088111]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2366.length) := [(0x5518cb451a4c1df74c,0,25),(0x39cf0750ed75f80a34,3,28),(0x48da7b2b03a2e354ee,13,48),(0x1f4a33825cbb5988a,14,48),(0x3a37336ae31abbcd3c,15,56),(0xb2ea8eef9edc4e8d14,16,35),(0x6ee4f390b6139347ec,16,40),(0x30eaf4ae2f34a0aa92,16,56),(0xad1cc3110834bcc3e,17,43),(0xb753f17c2cc3900a7e,17,56),(0xdc0722a8d1ed3b7d4c,18,40),(0x38339b6e440d703f70,18,43),(0x6a5eb72b43dc3512ba,18,45),(0xfc79cb2736cae7e612,18,56),(0x12c662207485780d5fc,19,46),(0x1569cfc579d292c51a,20,43),(0x83e744c934f19f610,21,48),(0xa358533ea7d5a782e8,22,23),(0xc5f8cac6b7815c7b8,22,24),(0x154cb255192e9e34fe,22,43),(0x15e7e4394f1995bc16,22,44),(0x3d155da85254ef7992,22,45),(0x11d17163909d0ee91da,22,46),(0x178c6a5c18c0d0df282,22,51),(0x437d5cf61973c867ac,22,53),(0x206e312cee570bf2ca,22,58),(0x387c8f76b71ff05b4,23,43),(0x13192299c8a503d1d0e,23,56),(0x4f410baa6362fb84d84,24,36),(0x4f1a5b1d2af080605e,24,56),(0x2a22df2d7002c58dd6a,24,59),(0x6041fcb54a93d80338,25,25),(0x20f4d5da719bb414c6c,25,45),(0x1390897581d70a1d7f8,25,48),(0x4753e5611874938d2,25,51),(0xc5a8afd52dc051dc22,25,53),(0x1e69fec9e74cfe30c54,26,34),(0x14b872b20cc73d255a0,26,36),(0x8917b7d1692da3a3c,26,43),(0xdd37e8f937f69f8136,26,56),(0x1f641dcc38f31898ec,27,43),(0x817b27a19a06cd9fae,28,48),(0x15e9e3846247cabbce8,29,34),(0x2df0695fb4fc8b18d34,29,40),(0x18309ac248da6950a96,29,44),(0xc837ef72ea4058543e,29,48),(0xd30aebc9195a4f0540,29,51),(0xd440f90031f76a6584,29,55),(0x2ebf5280905fb994a9c,31,36),(0xf752167baea8dab0,31,43),(0x75b619c17b9b77f8f8,31,44),(0xecccb2b362f0b05158,31,56),(0x1983334a309ee85aace,32,59),(0x26a523782dae1ce38dc,33,34),(0xd9f554201d40df218,33,43),(0x13a6af71de93ade62f8,33,44),(0x1e91463eaa7d4c1e8d6,33,46),(0x98fe7ced80ce569112,33,56),(0x3a8301a1d972ad0ab9a,34,55),(0x3b968955580afdace2,35,39),(0x14f735bdc2c674abb1a,35,49),(0xb5451f0248d14d9988,36,40),(0x7802b9c078829f2d796,36,50),(0xb3b68872977ae9c6,39,43),(0x4a328cc94b079216f6e,40,44),(0x339f10b38e03f420b49,40,46),(0x87dbfaf7a3b3e0c6d75,40,49),(0x192835b07e061da159,40,54),(0x3099690311ae4bd994,41,46),(0x16db033a4c435065,42,43),(0x16e70f760192ab70bd,42,46),(0x3b38b02d7515a057,43,43),(0xec1b559b2b59ce054,43,48),(0x6afd111e151330cc43,44,45),(0x45954453e341fabb53e,44,58),(0x2753c06d9dbbcf13f3e,45,46),(0x6a09065413915326dac,45,54),(0x20cc81435c88a05be41,46,54),(0x2abe3d3bd64cd17291,49,58),(0x1d6cfda0a7cbcd6236d,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2366 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2366

namespace W113Vega13.C04.N2367
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2367
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2367.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1a48a0d86c1e55f4bdff0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩,⟨2,0x2132fcdca273510f66e9c,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x16e93c9ec15024c91cff4,0x1210010000111,[.raw 2 0x1df7fd5 26 0x13302323b193919381931642e192c022b02271e1c1418019615]⟩,⟨2,0x2d01e8546de1268352f58,0x1200100111100,[.raw 2 0x1fdf55f 31 0xf3b0538193605350f330531192e0a2d012b021908180212060f321b012c02]⟩,⟨2,0x41a06068cc3bbf8d41dfc,0x1002100111100,[.raw 2 0x1fdf55f 27 0x53b053a0a380f360f34052d012b05280a22041d0e182d17012c02]⟩,⟨2,0x2b8b8872deaea5b5cf0cc,0x110201000111,[.raw 2 0x35fdfd5 30 0x1e3a1938143719360a35142e372c042b0f28018224021f14064619013102]⟩,⟨2,0x11fc4d1516a1f017aa804,0x102001010011,[.raw 2 0x37fddf5 12 0x13b020139012f012c020308]⟩,⟨2,0xdfb24ecee9877e5216e8,0x101001010021,[.raw 2 0x377ddfd 21 0x13b0219311930192f192c012b0127642432233211]⟩,⟨2,0x3f443f12d27f614763ab8,0x201001010011,[.raw 2 0x3f7ddf5 8 0x13b020136020704]⟩,⟨2,0x2091e8fb4f9b24584a3b4,0x100101010021,[.raw 2 0x37dddfd 21 0x13b02240419311930192f192c012b01273223320f]⟩,⟨2,0x6daf0d340b4a5cfa6f8,0x110201010011,[.raw 2 0x35fddf5 14 0x13b012f012c0224080139020304]⟩,⟨2,0x1224cbe3c9590dbde81b0,0x1011010201110,[.raw 2 0x1d77f57 25 0x19311930192f192c012b01273223320f013b013a012e022408]⟩,⟨2,0x81c833e0ba44401862c4,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013002]⟩,⟨2,0xdc6b8c902cdb3fc63f20,0x110101211000,[.raw 2 0x35ddd7f 35 0x12f012e012c061e3b053a32392333142e052d012b0a280a22041f0c1914160212501b]⟩,⟨2,0x2564281de13d8d79cb30,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13402013302]⟩,⟨2,0x18ad037611340d3ea9694,0x100101210001,[.raw 2 0x37dddfd 25 0x13b013a012e02240819311930192f192c012b01273223320f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2367.length) := [(0x1a5f69edcde719d08a28,13,43),(0x2b95e587448de0cf5bf8,13,58),(0x5841ad1491ace69af8cf8,15,36),(0x4bdd1b7bc37afb1599070,15,46),(0x775e6707790db31d85354,16,56),(0x21e9206fc2983d090bc48,18,35),(0x290286875d5dc506365a,18,43),(0x8936d3c071e166a4ae0bc,18,56),(0x834d6e4c9c79da55a1d70,19,46),(0x271f5c264fb72fb5a5a50,22,22),(0x16aa41d646a5e51219228,22,25),(0x3b4b17d0b800315629ed8,22,35),(0x127df27f1d391b6a244d6,22,43),(0x683614a04e545ddfb722c,22,44),(0x3d339103a0ab2bd4558c4,22,56),(0x1090765291ec3a1272b8,22,58),(0x698fcaffa3179126de658,23,52),(0x504c47f4f2a733f06ffa8,24,46),(0x4506931e7eaaf91c3bac4,24,47),(0x111c94312298492a27080,25,25),(0x12b3a428a74dedd006338,25,45),(0x1a46d1ca90adfef5d2020,25,54),(0x733fbb2061d8e8be52074,25,56),(0x105f2172e320d2a2d6a5c,25,58),(0x2224c4fd61dcf46c5c8d68,26,36),(0xc516bbc481b7d95f1814,26,56),(0x316a6a0f621d2165ac358,27,46),(0x4a119335aea297cdcb824,28,44),(0x430926932e477dbbbc66,29,43),(0x99475cd3d7c9f0b2ca2dc,29,44),(0x653a30f7b17f787e66810,29,55),(0x1093be0d84b063e32c7f4,29,58),(0x662cd5a5b12881fba8088,30,36),(0x6db4b4f4a4e960f6da8e8,31,34),(0x10881bc915fdf850b49270,31,36),(0xb231a5e859ca5c2b4c40,31,46),(0xb54865216332938320eb4,31,47),(0x303793ed1f0f84f583fcc,32,47),(0x25a98a80dffe527dcae30,32,48),(0xa7fe3438b47182cc8f4fc,33,46),(0x9be3cab4571d085adc020,34,40),(0x800efb1f25a647fcff50,35,42),(0xf9401d4470a867162c8a8,35,51),(0x1d15c6056272d9f0c67bc0,35,54),(0x2388fdfde2d72484d0c4,36,38),(0x4e49db696e7c8d8287dc,36,39),(0x22c373dc523a3926b48bc,36,42),(0x3424e9d6fb5b23c4a1d8,38,48),(0x17f37258920918384173,39,43),(0x67f77da49058012ff92,39,56),(0x1e851adbd006df51a5892,40,44),(0x80dd7bd0f94371edee1a,40,49),(0x185939797b8e6eb656d,41,43),(0x291917aea45529f7c1d4,41,46),(0x717e1eb864acf5172546,41,58),(0xc7902441b30e8399e230,42,46),(0x43912784eb210263dff,43,44),(0x34b4b6854ed6be42118a,43,49),(0x8b46b87cdaf75491cc,43,51),(0xafbf626c4a2a1e9c5eca,43,53),(0xd0af93ce04af96a1f748,43,54),(0x172ec183dfaff3e57593d,43,57),(0xa8314285e62a499cbe80,43,59),(0x353f0686d6f0ffcc61022,44,44),(0x16c8768b23285bb696d4d8,44,50),(0x1ef5ba0f6eefc97fc8228,45,46),(0x2d4eecb50f44859560018,45,51),(0x14890aad8592a8238f65cc,45,54),(0x189f01c8e52662a4417a50,45,59),(0xf8d158cfd0af72e96e2d8,47,54),(0x21faae014ce2ca1c38ea50,49,58),(0x1621d123305a3fc7955c1e,50,51),(0xd2d544fddef4858247f88,51,51),(0xd864344cce36c3e7c5f9e,51,56),(0x6272b41ccf3d3b0c0452,52,52),(0xb8b43d3ee6959564ac6ac,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2367 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2367

namespace W113Vega13.C04.N2368
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2368.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1b550,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,99633,0x1210010000111,[.raw 2 0x1df7fd5 36 0x1330201e13902933801e13105bc2e02f72c182b04276423281d01821c6418281206a019]⟩,⟨2,0x3a7ef,0x1200100111100,[.raw 2 0x1fdf55f 32 0x2838323628353c330a316e2e142d052b3c2204191c180a12120f01af1b012c02]⟩,⟨2,0x1ce88,0x1002100111100,[.raw 2 0x1fdf55f 31 0xa3919380f3605351434052f052d022b0a281e22041d021c14184b1b012c02]⟩,⟨2,0x1c4a5,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩,⟨2,0x1c2e1,0x110201011011,[.raw 2 0x35fdd75 12 0x13a012f012d022c08013902]⟩,⟨2,2448,0x112001011011,[.raw 2 0x35fdd75 12 0x13a01370130022308013902]⟩,⟨2,51555,0x1002010101110,[.raw 2 0x1ff7757 12 0x13a01390130022308013702]⟩,⟨2,48613,0x1001010201110,[.raw 2 0x1f77f57 16 0x13a0139013002230801370224022306]⟩,⟨2,16696,0x100101211000,[.raw 2 0x37ddd7f 21 0x12e0219371933012b012932220a18141614156411]⟩,⟨2,79795,0x112101010001,[.raw 2 0x35dddfd 12 0x13702013a01390130022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2368.length) := [(4148,0,0),(7407,0,1),(7197,0,2),(8462,0,3),(7585,0,4),(7984,0,5),(7483,0,6),(8642,0,7),(7985,0,8),(7842,0,9),(8641,0,10),(8015,0,11),(7527,0,12),(0x16e652,0,47),(4212,1,1),(8218,1,2),(9411,1,3),(6842,1,4),(7522,1,5),(6988,1,6),(8855,1,7),(7555,1,8),(7589,1,9),(9086,1,10),(8546,1,11),(8012,1,12),(4235,2,2),(8199,2,3),(7978,2,4),(7078,2,5),(7946,2,6),(7171,2,7),(7114,2,8),(7802,2,9),(7196,2,10),(8320,2,11),(9594,2,12),(4471,3,3),(7517,3,4),(7180,3,5),(6563,3,6),(8116,3,7),(7284,3,8),(7223,3,9),(8751,3,10),(7829,3,11),(7371,3,12),(3557,4,4),(8256,4,5),(7886,4,6),(8603,4,7),(8286,4,8),(8036,4,9),(8258,4,10),(7978,4,11),(7100,4,12),(0x294874,4,36),(4296,5,5),(8223,5,6),(7645,5,7),(8485,5,8),(7888,5,9),(8025,5,10),(7475,5,11),(6495,5,12),(4239,6,6),(7449,6,7),(8138,6,8),(7999,6,9),(7408,6,10),(7870,6,11),(7468,6,12),(3459,7,7),(7641,7,8),(7523,7,9),(8263,7,10),(7803,7,11),(7311,7,12),(4167,8,8),(7658,8,9),(8138,8,10),(7770,8,11),(6671,8,12),(3780,9,9),(7875,9,10),(8155,9,11),(7664,9,12),(3378,10,10),(6040,10,11),(7528,10,12),(41952,10,43),(0x5dab9,10,45),(0x285dfc,10,46),(0xed530,10,50),(0x68ba7,10,51),(3134,11,11),(8598,11,12),(4610,12,12),(0x2cd69b,12,35),(0x6665a,14,35),(26372,22,24),(0x56171,22,47),(28169,22,55),(0x785e3,23,35),(0x5ad32,23,47),(0x6757d,24,35),(0x1066a3,24,36),(0x2cc27,24,54),(0x3be35,25,35),(0x7b424,25,36),(0x41021,25,45),(0x224ae,25,46),(0x23ce8,25,56),(0x1ce07,31,47),(0xdbcfc,34,44),(0x1f2b07,34,46),(0xff67f,34,50),(0x137a0e,34,55),(87617,35,43),(0x2022b5,35,45),(0x5cbf4,35,48),(0x1afd5f,35,51),(0x3685e,35,53),(0x5b61a,35,56),(51112,35,57),(0x26cab,36,47),(0x3825f8,36,50),(0xd8cdd,36,51),(0x20b744,36,55),(477,37,43),(206,38,43),(4702,39,43),(61221,40,49),(57511,43,46),(15509,43,47),(42340,43,51),(2241,43,54),(32393,43,57),(29044,43,58),(0xc74b3,44,46),(0xdfaee,44,47),(0x155e7c,44,50),(74997,44,51),(0x1b5a44,44,55),(0x1191c8,45,54),(0x6dc66,45,57),(0x205cbc,45,58),(0x95029,46,52),(0x1ea9b9,46,54),(0x3640a,46,58),(0x18a1d8,47,54),(0x147bb9,47,57),(0x1461ed,48,51),(94397,48,57),(0xd52fe,50,54),(0x5d7b0,50,58),(0x35da9,51,51),(0x34e76,51,54),(57381,51,56),(0x632ac,54,55),(0x82d0b,54,56),(0xcaf80,55,58),(0x4073a,56,57),(0x41621,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(78282,![3,1,-1,-2,1,0,-2,-4,1,1,1,1,-1]),(902,![17,28,-23,10,40,-10,7,-2,-17,-18,-24,-21,35]),(529,![2,0,5,13,-6,-14,-14,5,-24,-22,19,40,17]),(663,![20,33,-24,38,1,11,-24,22,11,-9,30,-15,-40]),(1532,![15,9,-21,-5,28,-6,4,-40,-6,-4,13,18,0]),(340,![12,10,-16,16,17,2,1,-2,2,6,-40,-27,18]),(119,![8,30,25,30,-11,-36,-28,4,-36,-18,4,20,40])]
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
theorem conclusion : AffineWireTree.Solves t2368 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2368

namespace W113Vega13.C04.N2371
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2371
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2371.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xbfbb1b9a7b18bfe45f0,0x1000120111100,[.raw 2 0x1fdf55f 25 0x283814361433282e142d012b10180217020f080d4115012c02]⟩,⟨2,0x3d6185e64798938c8d8,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13701340133022208012802]⟩,⟨2,0x9e8bcde50b51d4c96d0,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x1f79391fea5749c9f00,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x1b52395e3a2a57ad578,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩,⟨2,0xcd856b8fd0c7dd8ec,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13402013302]⟩,⟨2,0x3f2c49f50654e07f284,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907013302]⟩,⟨2,0x60fab1b547cbca5a00,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013302]⟩,⟨2,0x62be6f9d55a4ea5a4c,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013002]⟩,⟨2,0x6de55b25227c19b08ac,0x100101211000,[.raw 2 0x37ddd7f 17 0x12e0205330a22021d0218021604150f0d]⟩,⟨2,0x58d799c3ab7c30c4,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402013202]⟩,⟨2,0x2cfe50992a6c765f6f0,0x101021010011,[.raw 2 0x377ddf5 8 0x136020b04013802]⟩,⟨2,0x5faf9c590edcf2cc4b0,0x101201010011,[.raw 2 0x377ddf5 29 0xa360a3505330a310a2e052c012b0a22021f081d021b06122319013802]⟩,⟨2,0xd901052111d4eb74a4,0x100101110020,[.raw 2 0x37dd5ff 11 0x192e012b01291907013002]⟩,⟨2,0x1944404a4df25e885f0,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d012e02]⟩,⟨2,0x4a52051f29558afd45c,0x1010210101100,[.raw 2 0x1df775f 29 0x138020a360a3505330a310a2e052c012b0a22021f081d021b06122319]⟩,⟨2,0x586c2637c6d7ab88ec,0x100121110000,[.raw 2 0x37dd5ff 16 0x138013701360135012e02220c013002]⟩,⟨2,0x52cc694c2134762a30,0x1011020001111,[.raw 2 0x1d7ff55 16 0x130020138013701360135012e02220c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2371.length) := [(0x87a0a334ab251328e68,3,33),(0x547d5b4580ac13f274,13,43),(0x7af2982668837860424,13,45),(0x81b327367f9375a6020,13,48),(0x23f997509e549354d5a4,15,46),(0x2cd432bc83936a220f8,15,47),(0xc0d5b925b4cb9dfa68,16,43),(0xbc67129c58f058dd008,16,45),(0xa431616df7e9b36b974,16,48),(0x9ce9236acd94536c0c,17,43),(0x9f7ceddb5c251d42958,18,35),(0xa9107da1c819871838,18,43),(0x1df0e52023cbb9a52bb8,18,46),(0x7c9fd73096c22d7204,19,43),(0xb1849335920eeb673f0,19,46),(0xb16c56d2e8daa4cafd0,20,46),(0x7d6c7d6be671f0f8720,20,54),(0x256788d6e56e7ed9c24,20,56),(0x5e7b3b9ffec06a630e,21,54),(0x1dac23efeb40203da670,22,34),(0x33563d1e9cba6081550,22,48),(0xca1b83cec07d389d5f4,23,54),(0x1c01a87f834d58950330,24,36),(0x63fee89929847fab78,24,43),(0x2bd031eb2587d72eab4c,24,47),(0x6369b6aac6f1b895b38,24,56),(0xbc085c5f6b6617983f0,25,45),(0xbac1c798807e1d95af8,26,48),(0x59cfa1b0139d91b604,27,43),(0xb15942bd0a9c5dc39d8,28,29),(0x5c60d6b5d52ec9de820,28,46),(0x19d780397018aa106c0,28,48),(0x3db7fce895f7187a7f8,29,31),(0x9f8fd2bdbc044f63928,29,32),(0x30f5a2f89a1d57e3ee48,29,34),(0xab6d9c87bbc3de6594,29,43),(0x69c3789edc496bb941c,29,45),(0x364999c83500a6eae44,29,46),(0x8ea5e72b59828ee7c78,29,48),(0xa0bcc50994e2bf3c376,29,54),(0xc1c2569b77743a0f9b4,29,56),(0x40ce410ad041a1b5c30,30,56),(0x12604d9047ec93910,31,43),(0x742838753297128eb2c,32,56),(0x3fc1c80fd2c5d83658,33,43),(0x129f2881fbb3f66d1738,33,46),(0x523e1f609aed10d9c30,33,51),(0x13528628228a53112ec,35,39),(0x50cfa5dc747649673348,35,49),(0xa54fe83deb318df817c,35,52),(0x2c44e0eb07035d001294,36,45),(0xa0a82c808c4560514f,38,54),(0x2fae4526dced1f423a,38,55),(0xff0480aad5e5a83bc,39,43),(0x2e3c6299e3716a4b2dd4,40,49),(0xdd64e2fab9bc4f56c,41,43),(0x1d7e4f7b77e617eabc9,41,54),(0x53243704c348bddf44,41,56),(0x6fee1c684315e9d2d0,42,46),(0x1e847492af4ee0ddf12,45,46),(0x281e7b9fc2a239cf54ea,45,51),(0x1bcbf7be3d16f442d962,46,47),(0x986d1474ade8f39077c,47,49),(0x1059be09723e303d1df2,47,51),(0x13028c1f9bb4bd6cc941,47,54),(0xd273938b88ad9a4b948,47,55),(0x9420b6a72ba0b2c36c2,51,51),(0x4e713f6e39e01748dc3c,52,53),(0x382cce878c7221bf783d,52,54),(0x16b1cd048f755fe9374,52,55),(0x433ec2e3c2d12359d6e,53,55),(0x1e410efff344928e1ac4,54,56),(0x24e0f0c8cb74fdcc1d5a,55,55),(0x5420c2d48f03a87e7b00,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2371 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2371

namespace W113Vega13.C04.N2372
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2372
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2372.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,43493,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13701340133022208012802]⟩,⟨2,0x2c2e3,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x19e98,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,47950,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402013202]⟩,⟨2,66011,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370131012d06012c02]⟩,⟨2,334,0x200101111000,[.raw 2 0x3fdd57f 8 0x12e020133020904]⟩,⟨2,0x26c51,0x100101211000,[.raw 2 0x37ddd7f 17 0x12e0205330a22021d0218021604150f0d]⟩,⟨2,68781,0x1000110121100,[.raw 2 0x1fd775f 12 0x1370131012d060138020a04]⟩,⟨2,50465,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13402013302]⟩,⟨2,69751,0x1011010101120,[.raw 2 0x1d7775f 19 0x19311930012b01273223320a320d0138022404]⟩,⟨2,0x18d18,0x101001020011,[.raw 2 0x377dff5 23 0x13802053705360a2f0a24021802170216040f0a0a1413]⟩,⟨2,0x19cbb,0x101001010021,[.raw 2 0x377ddfd 21 0x13802053705360534052f14240416021404101411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2372.length) := [(8462,0,0),(15284,0,1),(13753,0,2),(14539,0,3),(15089,0,4),(14673,0,5),(13766,0,6),(15440,0,7),(14596,0,8),(14322,0,9),(14094,0,10),(14238,0,11),(15388,0,12),(0x2a0a59,0,36),(0x3cc56,0,47),(7064,1,1),(13255,1,2),(15563,1,3),(14909,1,4),(15081,1,5),(14720,1,6),(15252,1,7),(14955,1,8),(14991,1,9),(14608,1,10),(15006,1,11),(15380,1,12),(6863,2,2),(15454,2,3),(14846,2,4),(15120,2,5),(15511,2,6),(14815,2,7),(15144,2,8),(15326,2,9),(15217,2,10),(15233,2,11),(14945,2,12),(7780,3,3),(14182,3,4),(14682,3,5),(14353,3,6),(13461,3,7),(14098,3,8),(14300,3,9),(14261,3,10),(15839,3,11),(14279,3,12),(0x24d90,3,51),(0x2cbacf,3,55),(7425,4,4),(14517,4,5),(14447,4,6),(14857,4,7),(14615,4,8),(14518,4,9),(14615,4,10),(14295,4,11),(14769,4,12),(7294,5,5),(14553,5,6),(14384,5,7),(14493,5,8),(14513,5,9),(14554,5,10),(14802,5,11),(14464,5,12),(7484,6,6),(14358,6,7),(14645,6,8),(14689,6,9),(14916,6,10),(14606,6,11),(14224,6,12),(7887,7,7),(14886,7,8),(14609,7,9),(14582,7,10),(13132,7,11),(14784,7,12),(7343,8,8),(14667,8,9),(14706,8,10),(14130,8,11),(14512,8,12),(7304,9,9),(14705,9,10),(14347,9,11),(14381,9,12),(7464,10,10),(14508,10,11),(14398,10,12),(0x1ea1be,10,40),(8206,11,11),(14342,11,12),(7360,12,12),(0x18f62,14,54),(6801,17,43),(18732,21,54),(0x2c355,23,54),(0x4d341,24,35),(0x12f384,24,36),(6538,24,43),(0x6384c,24,47),(0x59678,24,48),(0x34174,24,52),(0x265c6,24,54),(0x7fe35,24,55),(24163,25,35),(2251,25,43),(78188,28,47),(14061,29,29),(24244,29,43),(0x50510,29,44),(0x7dbbd,29,46),(0x1ecba,29,48),(0x37002,31,46),(0xa1f24,31,47),(679,32,43),(92686,32,44),(0x7950e,32,46),(7968,32,48),(0xe8d22,34,40),(0xd6be3,34,47),(0xe9e1c,34,48),(0x10d38f,34,55),(0x6696d,35,35),(0x4f824,35,36),(22913,35,43),(0x1e5d7d,35,49),(0x15839f,35,51),(0x1611ed,36,44),(0x1a0791,36,50),(0x270570,36,51),(0x9b91b,36,53),(115,39,43),(3924,40,43),(40454,40,54),(1505,42,43),(521,43,43),(34560,43,46),(42009,43,52),(14681,43,54),(0x60dad,44,47),(0x14d870,44,54),(0x3499c,45,46),(0x1e323d,45,49),(0x146a4e,45,52),(0xaa7fd,45,55),(0x3f9c0,46,48),(0x13e3ae,46,53),(0x9e7c0,46,55),(0xa47ab,46,56),(0xb392d,47,51),(0xed7f1,47,56),(0x1962a4,48,51),(0x9b26c,48,54),(0x3ed36,51,51),(0x14b4ee,51,55),(0x127a47,51,56),(0xca2db,52,54),(0xd276b,53,54),(29,54,54),(0x46b8f,54,55),(0x983b9,55,55),(90832,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1f6e0,![1,0,0,0,1,1,-3,0,0,0,3,0,-4]),(1529,![40,22,-14,28,0,4,-23,-13,-13,-13,-20,26,11]),(1328,![6,-15,11,-32,40,-17,-4,-25,-17,-12,9,15,20]),(137,![34,12,-11,-28,10,-6,-13,35,6,-2,-6,-40,12])]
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
theorem conclusion : AffineWireTree.Solves t2372 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2372

namespace W113Vega13.C04.N2376
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2376
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2376.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4b3bdb78b5e90928a83850,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0x157bc309b98d7d223b9ab8,0x1200100111100,[.raw 2 0x1fdf55f 15 0x19371933192e012b0126190b012c02]⟩,⟨2,0x6e0dda60568f87ee8c05b0,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013002]⟩,⟨2,0x60673c0d54b0f7466ef81c,0x100101211000,[.raw 2 0x37ddd7f 17 0x12e0205330a22021d0218021604150f0d]⟩,⟨2,0xe001389754e05003206e1e,0x110201011001,[.raw 2 0x35fdd7d 11 0x13a021931012b012a1907]⟩,⟨2,0x4e8d9fa9a1bb0435d64bf4,0x211011000011,[.raw 2 0x3d75ff5 15 0x12c0219371933192e012b0126190b]⟩,⟨2,0x145e12f0b39cf9deb7175b0,0x111021000011,[.raw 2 0x357dff5 23 0x12c0214391433142e012b5024282318180217020f4113]⟩,⟨2,0x8b02c321ae6c14568f790e,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0xba525a1f1a0a6c2cf4cb6,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩,⟨2,0x24b3722eba2cdf140186ac,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x3463da831a44d08561114c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x21f078a68c03c2898ca3cc,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13302012b192801261907]⟩,⟨2,0x6becb20563b29f26e62b66,0x110101021001,[.raw 2 0x35ddf7d 21 0x13a020d2b0729012602ac230a1a78183c0d02c50f]⟩,⟨2,0xd50b97e8dd40a4e2f90144,0x1100100121100,[.raw 2 0x17df75f 19 0x19371933192e012b0126190b0136012f012c06]⟩,⟨2,0x2239459a82561200be5728,0x110101001120,[.raw 2 0x35ddf5f 36 0x193a012b01271907019637019636019633019631062b012904d8220a1a78193c0d04f115]⟩,⟨2,0x54f12076eebad6b9826c18,0x110100121100,[.raw 2 0x35df75f 15 0x193a012b0126322219090136020c04]⟩,⟨2,0x61368847db418c3675b7f4,0x1001010120110,[.raw 2 0x1f777d7 21 0xd2b0729012602ac230a1a78183c0d02c50f013a02]⟩,⟨2,0x2d8447820f965267ef38c,0x1001210100110,[.raw 2 0x1f777d7 11 0x1931012b012a1907013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2376.length) := [(0x22e39181a7ea369cd1f2ee,13,43),(0x16292accab01037bfe99092,13,44),(0x58bbe662296fff25487b76,13,51),(0x608ea8c5b5302739e1b574,13,54),(0x208c525838defd70304b4ee,13,55),(0x142e1e707d7dff9a1906e8,14,43),(0x3138725eed94684995ab370,14,44),(0xad5ccb9c2447621ad52faa,15,51),(0x7050d6174fda158d7dba4c,16,22),(0x59a8eb8ca809c594eeab70,16,43),(0x89449f9f0a5b17cac3c9c8,16,57),(0x46ce1d4ff5158b69992736a,16,58),(0x63de24c55279d90a7d21da,17,46),(0x27b44780225f31f18ce11c,18,43),(0xe1eee940606a8a6a1a50b2,18,56),(0x13c6d2259acc01deea8364,19,43),(0x246ec55b4801f137ced1e8,20,22),(0x12fc038746bc5bb027c1a,20,43),(0xe4693579efa2f242fd51a0,20,46),(0x345e30cf1a4e7d99331bc0c,21,36),(0xeea374fb0c87d4ff245fc,21,37),(0x3f2ee1b469a641dc3c2d50,22,29),(0x1db86f376822ba4c3aeb364,22,34),(0x21e4be2c7e76c118eed65f2,22,47),(0x386c193bd739c69a68749ea,22,49),(0x2c09869bf884e1859130d4,23,29),(0x5db7bd715855a31df1556,23,43),(0x67d68eb2f072150473fae0,23,49),(0x5783e0427971e863a8626a,24,43),(0xa1d26941008a319471cf72,24,49),(0xa89a40da883de11ce14ffc,25,25),(0x2d102269fbbb1785b5b734,25,52),(0x7d224cce0cad8ab872e220,26,51),(0x168acbe64f837faaa9c444c,29,31),(0x7ef6eed50f3cb1133fa7d8,29,40),(0xa3180ee9e1b21ce988a79a,29,44),(0x50fedc58fe8756518faf496,29,46),(0x12ab668b5368c693ba158bc,29,54),(0x4d1e33d31670e327b42018,30,36),(0x659dfc23337f518c15492a0,31,34),(0x20476725b25ff9efd04f5e,31,47),(0x1230dbbe90884e45032210a,31,49),(0xfe710964049377e079852e,31,51),(0xbd6569733ad570371680c,32,36),(0xc093ed8c6c9daae94416ce,32,51),(0xa0a13aca813a914f8af0d2,32,55),(0x1ea1e7b2916cb7bab3be04,35,42),(0xd9747d8a830d192d29b01c,36,38),(0x355e9f19fcae0ed1a2d73a,36,41),(0x24ea6b00e56d22978a5642,37,42),(0x41306feef072437432be9,38,39),(0x2cf8b88179420b7390b4e9,38,46),(0x2598a99033565d8434c435,38,55),(0x3cd26e5c72ee9aee278c,39,39),(0x39b0f29556e597bd9f0cb,39,43),(0x40702870aa64f73e8a6207,39,44),(0x36e4ecc3df8623ceec84f6,39,54),(0x352a8b9745894ccb742b01,41,54),(0x2710b4dd829eacd8a952cf,41,55),(0x2b3f6a26812d75e7b7fa87,42,47),(0x1a2a2ed8776656f8839343,42,52),(0x217f1f0ddf5a229e5c88b,43,43),(0x20bb27b6175735956de92e,43,53),(0x54cdd1dc92102153a81f7d,44,48),(0xd4a808c4f5868c4f17a7d5,44,57),(0x390bf004190f7d847289fa,46,47),(0x9442b453a4332a8ab4b56b,46,55),(0x33633597a3a9dd596ff5d7d,46,56),(0xb565d1e6e2ea6354fe0047b,49,49),(0x43b7658d1247fd9e13978a,50,51),(0x31de5c60f72744f10dee938,51,57),(0x36b801adb6440f41f04ee9c,53,56),(0x1ae6edd3aa2fd6550cd1e0,54,55),(0x3f49b5dfd436ee544de23b,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2376 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2376

namespace W113Vega13.C04.N2377
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2377
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2377.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x205cd427039613c6a4ce0,0x1000120111100,[.raw 2 0x1fdf55f 23 0x14391433142e012b5024282318180217020f4113012c02]⟩,⟨2,0x4af88ab11db614fddde40,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0x6d35092a0e8466383820,0x1001010100120,[.raw 2 0x1f777df 27 0x13a021939053714330a30372e012b1e24021f101d081602102817]⟩,⟨2,0x67e1b715babd27143ff60,0x1001010200110,[.raw 2 0x1f77fd7 19 0x13a0205390533052e1e2414230221081c190f]⟩,⟨2,0x11c481173e7ef26ce3b40,0x1011010200110,[.raw 2 0x1d77fd7 14 0x13a012f012c06012e012d012c06]⟩,⟨2,0x25d8c2d0a07b8b0799f80,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x276c269a7fd225f7a3c00,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0xbb09f92c6bc1008029c0,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x94a22de0ac71b4243d40,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩,⟨2,0x45a7b2396ebdf1a69d380,0x111021000011,[.raw 2 0x357dff5 23 0x12c0214391433142e012b5024282318180217020f4113]⟩,⟨2,0x3b26fefeec54228f9220,0x1110010000121,[.raw 2 0x15f7fdd 36 0x1330203903603903406a02e102b01270a2101a01d0a1c0a1a0a1901961601aa1406b919]⟩,⟨2,0x16aa8674bbfec62ebfc00,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402013202]⟩,⟨2,0x74ca8ac6b34695d0f55a0,0x110101010021,[.raw 2 0x35dddfd 34 0x1963901963301962e062b012904d82402ac230a2101b41d03db13013a0130012e06]⟩,⟨2,0xa4c8659c52d6414d1960,0x110101211001,[.raw 2 0x35ddd7d 19 0x5390533052e1e2414230221081c190f013a02]⟩,⟨2,0xc875da57c510d19a700,0x100101211001,[.raw 2 0x37ddd7d 14 0x12e012d012c06013a012f012c06]⟩,⟨2,0x18f7e5d6a9f0b32562a80,0x1100100121100,[.raw 2 0x17df75f 19 0x19371933192e012b0126190b0136012f012c06]⟩,⟨2,0x7c2c145de6b9060b8464,0x100102111000,[.raw 2 0x37df57f 11 0x12e021939012b012a1907]⟩,⟨2,0x1b2ed8ee60fbe06e345dc,0x100101211000,[.raw 2 0x37ddd7f 17 0x12e0205330a22021d0218021604150f0d]⟩,⟨2,0xd57682232b9875911e20,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2377.length) := [(0x2ef32f6cc9433c8d55200,12,43),(0x5f0dd65f987dc5add5454,14,46),(0x6f7215b703617fee1b720,14,56),(0x4704feb03a68bae6f0b60,15,55),(0x40ba2e6dcbec65660bc0,16,22),(0x663fe47b4beefce983320,16,55),(0x4d1c44084bf6e51fba020,16,57),(0xb7aa296b01aac64d28ae4,17,46),(0x84328b03f85e58b20a3a0,17,56),(0x35d8f6aa17ac6a00ab80,18,43),(0x2845fb6530befd5ceaae8,18,46),(0x4209488e58d13791f5040,18,56),(0x3f5858727472210b164c0,18,57),(0x1b3ae79a6f4fecb366300,22,22),(0x1289a8fdd8bbf995f5800,22,49),(0x18bbad5c8aeb6c231a840,22,58),(0xc0abe916d002104c1b20,23,43),(0x144833a5fa1a1c9fecbac0,24,36),(0x298b0fef0ca5fb4aa0,24,43),(0x708ab8a76e9b6094e5272,24,46),(0xe75f0a89f5ecd7c5b7a60,24,47),(0x61812916a1fac2e3d100,24,52),(0x1fc589fd94dc551a81a0,25,43),(0x898bf606eba0a2b02f340,25,51),(0x4dff8937bb4b2ad90eba0,25,53),(0xaf200f9f9241531319600,25,55),(0xa1dc3448a5f17c1e77740,25,57),(0xb3d9804e61c566bdb700,25,58),(0xa459fd0f9fe00d2639062,26,46),(0x716af67da4dc22b3da780,26,51),(0x6309af0a081566a9b79a0,26,57),(0x231101da7c19619c11500,27,29),(0x162a108eee9c6430360980,27,36),(0x249ccd0ad4f837a7644a2,27,46),(0x44f19e959fd8bc9cfa280,28,36),(0x84519a2632589eb129b28,28,46),(0x2d4093c823974f0619580,29,29),(0xdccafbf10bba478bb1c0,29,32),(0x1376664f92dca7112b60,29,38),(0xc9df11fec0c3902c8c4ec,29,46),(0xa699e4304f07d5e598e60,31,47),(0xa151ce34aa85cb6d66f80,32,36),(0x4254c53d0442901babaa0,32,47),(0x1abd79e09a99214f1b5540,33,36),(0x501084829a0d325bf8420,33,46),(0xbfc78ed73135269bed060,33,51),(0x136723855030caeea3ae0,35,39),(0x24397194fd2cc45f6dae0,35,42),(0x7d016879080a8cdc03e40,36,38),(0x2b3ee864df74cd21ea660,36,41),(0x18fbf9a3e66c938380f40,38,44),(0x19766ec391b8d9ac9bf0,39,43),(0x1011584976357b9d7fbc0,39,44),(0x358eb0d750d6f29883a0,39,56),(0x8ddbd15b9435a3b969b0,39,57),(0x1c65a3a490036d7f46b00,39,58),(0x1be8cce743be168df7e00,41,54),(0x8a791bcdfb27cf14b650,42,47),(0x284ccc9cd52fca3b01b0,43,43),(0xfae1e25f59b35ffded97,43,46),(0x2f3231dd432fb00b4ae40,43,49),(0x1df9c06f2bde469dd3a60,43,51),(0xcfdafa4d871bbb8154b0,43,53),(0x392ac8b0141b797854d0,43,58),(0xb8b73aa7dcee5c941f577,45,46),(0xde711441fbb0d3d22e6f0,45,47),(0x2e3d00b582fe700086ed0,49,49),(0x1e1bcba6ab05dc94040c90,49,55),(0x69e696f3169cac34afeb0,49,57),(0x83d3f53f61d0c71c260f0,50,51),(0xbd4169534af540cad5780,51,51),(0x58dc6fc7d558a4d4e78b0,54,54),(0x90fea0bde3cb77196e40,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2377 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2377

namespace W113Vega13.C04.N2378
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2378
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2378.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x106d8ba2a36a2ef29850,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0x1ba9a33eea2062e59ac,0x1200100111100,[.raw 2 0x1fdf55f 23 0x143914382833142f282e012b10180a12020f4113012c02]⟩,⟨2,0x7cda9c0cd229e86fe2a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩,⟨2,0x4ba82bd73fc96de30ea,0x1210010000111,[.raw 2 0x1df7fd5 25 0x1330232393238193619344b2e322c012b0127141c1e187d15]⟩,⟨2,0x37d1f6912f0e4a3348c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x205666685c0eb8498f0,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013302]⟩,⟨2,0x3dfdfcd950fa459f09a,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13102013202]⟩,⟨2,0x4b02f10ed25ce28a52a,0x100101010021,[.raw 2 0x37dddfd 25 0x1390138013602240819311930192f192c012b01273223320f]⟩,⟨2,0x2d9ab54e43aeb4aff92,0x200101111000,[.raw 2 0x3fdd57f 21 0x12e02053905380a33052c021d04180216020e0f11]⟩,⟨2,0xd9458a9773947edc664,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013002]⟩,⟨2,0x3dfac4c5efa21ef0366,0x101001020011,[.raw 2 0x377dff5 14 0x139013801360601320131012f06]⟩,⟨2,0xf9f018c2ad11ba7276a,0x101001010021,[.raw 2 0x377ddfd 25 0x139013801360619311930192f192c012b0127642432233211]⟩,⟨2,0x4c5ff6f91088172b7fe,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13002012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2378.length) := [(0x1a02533a1185321aef06,13,54),(0x1e1b2caf6f648378f84,13,55),(0xe039fd68fbbb2c1c692,13,56),(0xfb1d9119fafa9eeff1c,14,36),(0x17aa5ea0fb4e586a062,14,43),(0x66d50d6d1739ecac924,15,48),(0xfa58f3116f3987f7fa2,15,56),(0x2f0a245e47e5c5a6618,16,54),(0x38f340728c934d321620,18,36),(0xc33b31ba85a150f55e,18,43),(0x8ac71cda1e8ab8fd69c,18,46),(0x7731bd153fa4851596,22,43),(0x559b54878ed477c3c74,22,44),(0x1e1c4539a5265bb4a4bc,22,48),(0x1e697a41af5fb4cfe20,22,49),(0x91211547914e00e1dcc,22,51),(0x2f78d69c9ac4b6595a02,22,55),(0x66b1a50738cae0fe60c,24,36),(0x101374dbdea9c886510,24,43),(0xce903e28492b9e801be,24,47),(0x14a9c052a67ebc80a4a,24,48),(0x8a2b56e5738ceb0192c,24,54),(0x21f673ffa7635baf09dc,25,35),(0x3f1fe3b57ebf0b5b39c,25,55),(0xe6822c3f36cf46e6912,25,56),(0x3611b495ad7d011d4080,26,36),(0x324aaaea2f0fbcf9c10,26,54),(0x266a5b194857ca8bb1d0,27,36),(0x8d17695bd595e71ec64,27,47),(0xaf491045df1c41f2ed2,27,54),(0x1eaf9f43ea7b61e9444,28,29),(0x30dc58a892de51876af6,28,47),(0x3b2cd50e7a120c76410,29,34),(0x2bde3715dd5b1132ee2,29,40),(0x6e963e257257bced7ee,29,44),(0x49288647eac721616c6,29,46),(0x2e979d3371ebf4992774,29,54),(0x23ea9abe04aeacb04a48,29,55),(0xc06539ab4a6eec1f404,31,36),(0x36443ee11a8b9cba44,31,43),(0x1a779360fe9e3d1d4358,31,47),(0x5cf56aa6afe4e9e3594,31,51),(0x296fc7e32f8dbdb91ad6,33,46),(0x73f108cca9ef61a287a,33,51),(0xea130e84e7a8a0c3375c,34,44),(0x373f77242298dd198854,34,48),(0x1a7c7d34c36e75823120,35,51),(0x11250dac4ff8917cc9ae,35,53),(0x1fc6365c36a82bb49416,35,55),(0x1aaf89a81653a879bea,36,38),(0xa59c51873dbe372136,36,42),(0x6ed21d5b9a98d42b3362,36,50),(0x59300a94f6247d4c138a,36,57),(0x23b26bc1789c66b546,39,43),(0x477003181e147138385,40,49),(0x2d6ff8052c244cddc7,41,54),(0x3cdde6aa425025d1386,43,45),(0xc743bc07c798fec449,43,48),(0x14e53dab0260c6e529d,43,51),(0x10cb9decdf3307fa791,43,55),(0x5d580a31b112959fc5a,43,56),(0x472e0688a47984c7e5b,43,57),(0x1d7e246ed0d09cc41091,44,44),(0xa5f109a37ec686b47f2,45,47),(0xb58acef5bcd705b875ab,45,49),(0x32fd17ddb1e5b38d01d8,45,51),(0x20e70b2bc1425fac90ad,45,56),(0x134ce667e38f24d7ee3f,46,51),(0x66e053087e98cc5b6dc9,46,55),(0x1d2eacf6018c403041cc,46,56),(0x60f5c99231a5922b345c,47,57),(0x44db5a90a98f04ee5e6,48,49),(0x20b856fba476d428f170,51,51),(0x1746ec8243dc760996f7,51,54),(0x4293996a11fcd14d0b7f,51,56),(0x179f6b53133572e08906,52,52),(0x3e66d2ccd8532eb05b82,53,56),(0x19b7401db893ea1de443,54,57),(0x1530017c60a09f05fe84,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2378 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2378

namespace W113Vega13.C04.N2382
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2382
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2382.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x62f9bc4a30b70517d01a26,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0xf409676cc4f76929ae24c,0x1200100111100,[.raw 2 0x1fdf55f 15 0x19371933192e012b0126190b012c02]⟩,⟨2,0xf9763bf5360294b9c2ee8,0x201101111000,[.raw 2 0x3f5d57f 8 0x12e020904013302]⟩,⟨2,0x504c7bb7b94139459a24e8,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x4216f11eb93a55c1f12f3e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩,⟨2,0x1a4434a11ad31e58c9552a,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902013402]⟩,⟨2,0x2104d69bd6c767d546082,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x4d6d3ad002e1912c57abe,0x210010001111,[.raw 2 0x3df7f55 21 0x13902193a32351931192e192c012b012732233211]⟩,⟨2,0x12ae67e5bd7fcdba0547ee,0x200101111000,[.raw 2 0x3fdd57f 8 0x12e020133020904]⟩,⟨2,0x2f522f523e254eb0a0d4e8,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13402013902]⟩,⟨2,0x53e7eae60d31151d9626b6,0x110100121100,[.raw 2 0x35df75f 23 0x193b1939322f192e192c012b0126322232110136020c04]⟩,⟨2,0x232453cd92b75aa9a26154,0x1001101110020,[.raw 2 0x1f5d5ff 11 0x1934012b01291907013902]⟩,⟨2,0x45855dbaa7088e5a8a4e24,0x102101010001,[.raw 2 0x37dddfd 19 0x13b0219311930192f192c012b01273223320f]⟩,⟨2,0x19a0f18bbdebf259ef4a20,0x101201010001,[.raw 2 0x377ddfd 21 0x13b0219311930192f192c012b0127642432233211]⟩,⟨2,0x291453ec07622f45478a0,0x111201010001,[.raw 2 0x357ddfd 14 0x13b012f012c060138020c020306]⟩,⟨2,0x273db10be516ea0c3e56fc,0x1012010101110,[.raw 2 0x1df7757 19 0x19311930192f192c012b01273223320f013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2382.length) := [(0x12c0e008d63646d1c3e0d4,12,25),(0xb4544dc596f75968d58b0,13,43),(0x3634fb8054ceb3b87d29c4,13,48),(0x3c73ea538fc8c2daca7356,13,52),(0xfcda3b33056411883113ae,13,54),(0xce632995de03828958b93c,13,55),(0x4d53976a7703c2563e5e0,14,43),(0x1b96c42cc3993a2fe58c7e,15,47),(0x401be4f3607c70fc52e4c2,15,58),(0x147f4fdcc820339d5e08db8,16,47),(0xd696d3680af5caf17178a,18,43),(0x393eee8313590db28556d6,18,46),(0x3e011884194b333456acfa,18,51),(0x4bb4e2d77c3e48bfd4f0da,18,55),(0x30e54bbd5584524422d2b2,19,46),(0x37c6bf8447c7cf5f62dbaa,20,46),(0xb3770afee21f7b442d1f36,20,47),(0x137f55a2727ad53f25f51de,20,54),(0x304b87712f94ca16b12b46,20,57),(0xb5b4a341287c1e5913381c,21,49),(0x29a95f0904564f3f1812c,22,43),(0x7260a23e6eb3668bb8f3b8,22,57),(0x905abba71b16c4aaf53180,23,46),(0x9b2ec24675bcd038f7f414,24,36),(0x6250125e8ec41b3531f6c,24,43),(0x183d7b5468fc05dd13804dc,24,46),(0x2ddfa13fa37037a2342af2,24,58),(0x48a2c6ff5d9f9805ae6a40,25,48),(0x2760fb6c2a92ba040e44ba,25,52),(0x19b417652e9691e3a8aef6,25,55),(0xcd6df2d692c3b89f86a2e6,27,58),(0xf570a0a1ba8686bfae34b0,28,58),(0x702231fe6def4c0f54abc,29,29),(0x23c5c75a85bd37454e9470,29,44),(0xd9ff14545f8a34291e2998,29,46),(0x2655685b2d2c5b38132442,29,54),(0x108652f80d99aca1edb4e0,29,58),(0xd650ff64269310528631a0,29,59),(0x87fc2d521f2da9bd3ac02,30,58),(0xd573d6ab6738bf65c97710,31,36),(0x49d68240f04f81e97a5448,31,49),(0x4b846b2045314fdb9c81c6,31,56),(0x81c719c0dcf3e7c4f34a8a,31,57),(0x621cc45d60be23635720f6,31,58),(0xde57b630fcfbcc0848540,32,39),(0x153c8db67f414659237e2de,33,46),(0x15d03a82ee7afd58c9305f8,33,57),(0x987a58eab1966be8b44d74,33,58),(0x13466a6a75af4597cab4e60,35,55),(0x3aaaaa16acd52deecd9c6,36,38),(0x445fe07f437069d918aae70,36,54),(0x1f6637eb4f4633b84ca886,38,48),(0xb17ff0de4dcc88416a3bc,38,58),(0x1f59e0ec3c0c3f7170165,39,43),(0xd980e910644d0142db09e,39,48),(0x1ae9726a391ac1fa0e7414,39,59),(0x35ee56533e4f56299bdcac,40,49),(0x1792a234aa05af13dbb805,41,46),(0x14f25987d6ec47d60d148d,41,54),(0x60792817146ae1500e75d,42,46),(0x4aa311ad1593e071cb5b4,42,59),(0x8b5bec6e9565670afab7,43,43),(0x14f3502d04ebd739d209b1,43,45),(0x1b5cb284f7f6f0dfd263b,43,47),(0x100d4197f02bf2df8cedbe,43,51),(0x1851de5c53072e135df512,43,58),(0x1413131eb2eb0939ad7d749,44,44),(0x142c7339c868ef2ee5e6399,45,49),(0x2fa587d192c01e1b7f59297,46,53),(0x3bb803c968054eca344c29,47,49),(0x127b016d2c27fb2f18b7169,51,51),(0x2086569df6534bf519dacca,51,53),(0xdf2c8bcc9baf9cc2c9fe73,52,52),(0x17357eb9b638d4cdba3691d,55,55),(0xef26f93583383dedf5d96d,56,56),(0x169a6d452382e1a8386cc7,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2382 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2382

namespace W113Vega13.C04.N2383
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2383
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2383.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2deaf380e5ad2ba99060128,0x1200100111100,[.raw 2 0x1fdf55f 15 0x19371933192e012b0126190b012c02]⟩,⟨2,0x2386aa642e584359144a674,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0x120d87ff54c7cb1f14976a0,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x166cdffeabe9b3483f1a68,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x13a5798f454cdfd5517ea68,0x110010002111,[.raw 2 0x35f7fd5 6 0x13902013402]⟩,⟨2,0x78509aead287afe070e9e4,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x1ad50b1085c5a4bcc18a524,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩,⟨2,0xe6271f45986bf870fe4ef0,0x110010001121,[.raw 2 0x35f7f5d 11 0x139021934012b01291907]⟩,⟨2,0x464e4264b259494bb9a81c,0x110011000211,[.raw 2 0x35f5ff5 11 0x132021937012b01261907]⟩,⟨2,0x12e120de3f0d4117e2a7e48,0x1011010200111,[.raw 2 0x1d77fd5 21 0x193a0536142c012a0a22081a0c16020e3711012e02]⟩,⟨2,0x5d02957a1d5f33f0e7cb00,0x200101111000,[.raw 2 0x3fdd57f 8 0x12e020133020904]⟩,⟨2,0x13b293d90a48d8ba7aa2f60,0x101101010021,[.raw 2 0x375ddfd 30 0x37390f38373646353731372e0f2c052b321d101b10131c1201eb19013b02]⟩,⟨2,0x1ca19ac3ec69e250c6bdfe4,0x101101210001,[.raw 2 0x375ddfd 24 0x193964381936019635012b0126019623321c019611013b02]⟩,⟨2,0x4afc751490a625a03c0d70,0x101011020011,[.raw 2 0x3775ff5 8 0x136020b04012f02]⟩,⟨2,0x5e6447e937b2ac4cdb98,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021937012b01261907]⟩,⟨2,0x12dfef8e284cbf802ef30b8,0x1010010201110,[.raw 2 0x1df7f57 24 0x13b02193964381936019635012b0126019623321c019611]⟩,⟨2,0x975851e337bc4b8900aff8,0x1010010101120,[.raw 2 0x1df775f 30 0x13b0237390f38373646353731372e0f2c052b321d101b10131c1201eb19]⟩,⟨2,0x56f5fdf0afeaa6ab08f3cc,0x2010010101110,[.raw 2 0x3df7757 6 0x13b02013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2383.length) := [(0x27a5f9097ed0a2028d16ee4,13,48),(0xa046e8596ef734026ede38,14,14),(0x26194ef0700abd12f2f8d20,14,51),(0x4cd4626634ef3f8d9a89f88,15,36),(0x8b22d0e3533d6bc983cfc0,15,47),(0x23ee72fa13caf2c3309f634,16,47),(0x47368e6809490303c47853c,16,58),(0x537486528b1ccf314ce0890,17,46),(0x32a35db7d1cdeaf09bad14,17,53),(0x16be3636d56fd3295fa05e,18,43),(0xb5fdacb73abc99cb8c64874,18,46),(0xb2d61fc13ba3c36ccc55ab4,18,51),(0x7fb04e94cb2f2cbad94ae60,18,53),(0x2aaff01091a6f2f1a2e2370,18,55),(0x1a9a2e970e6af3baef2db54,19,55),(0x3139e89098b8bfd756f1b58,19,58),(0x207823fc4af8279836fcb9c,20,54),(0x80524d9e28de04a4067c00,22,59),(0xd961a734122ce04a033844,23,49),(0x142bb231e47fea671e32990,23,59),(0x79ef387bf62e081486e328,24,36),(0x223df0c8b9216c192d180a,24,43),(0xb244bed130177cf8e42494,24,58),(0x62383c65a11f43380ab68,25,43),(0x65d17b6ff8ed5e2e2decc8,25,48),(0x79ffdf361862decb770f178,25,53),(0xce1028eadb8e2c439d0b7c,26,58),(0xc3479c80d000bdf4a2919bc,26,59),(0xf21446c0b7e27bcb8801e0,29,29),(0x1722ad5cddccc230e238400,29,32),(0xfc4b1a01cba4b318cdbf78,29,46),(0x6d18a03b825a0893fbeab34,29,54),(0x78c693baded803b558bf8,29,56),(0x526234019f40ff256d0e644,29,57),(0x28ff3efec3619ef6c2537a4,29,58),(0x4cf5b6489f1522436e3423c,30,58),(0x23877a1403dfbb0ef463ee0,31,36),(0x1143bdc7c6170cc3d75c44,31,38),(0x44763c5e9bcdff916ae0154,31,54),(0x3b622c102bcb82fd0f82518,31,56),(0x3f25285e23cc24e3bbfa084,31,57),(0x47c9281881993d697c35a4,32,39),(0x29938fd7edd4bbad6d275e8,32,53),(0x11c9652ef80025d904128a8,33,36),(0x102192297320bc3943622f0,33,46),(0x1102134799a35584f161c94,33,49),(0x5f717c0b748638b9c959de4,33,57),(0x12dd706085fa720c68b0ea,35,43),(0x1408d148b1e26ebce1dc960,36,38),(0xa423a025372e6aaa7dd298,36,41),(0x465021f14c182b9008e002,38,48),(0x9b225a157af418d6652f58,38,52),(0x176e6ebc04b2af49b15124,39,40),(0xf4c12242fa2ab12dc220c,39,43),(0x599b86462e9e7e19b96ec0,39,48),(0x9ba7462008fb3a76beb3098,40,49),(0x12e160c9f2fbc20a08c757e,41,54),(0xa0959bb8dab75f7851966e,41,57),(0x1583343b654fbcf8203646,41,58),(0x2b6a32374b1db8fb577e68,42,44),(0x78bff19a442fa24bde456a,42,46),(0x138eef9d8e5f9aaffa411,43,43),(0x8b4747add2fc849d6d461,43,45),(0x7d8686ad58e8354995d3c1,43,46),(0x18fe6e860d5ceaff3df3299,43,51),(0xb9f5f23f9ec72d285b784d,43,52),(0x11c087f01b5d0e5ece57cee,43,53),(0x48eaf0dc1e34c5921004c7,43,56),(0x21edfe74253254ff76e85e,43,58),(0x23171581fd801a491fc1666,45,49),(0x1c501c6beec92365e05f1f2,46,53),(0x124a73942a3bb0f1cf6b12a,46,58),(0x11850efef64e9410714ca14,54,54),(0x29f01b22d84c5c8c4b18af0,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2383 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2383

namespace W113Vega13.C04.N2385
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2385
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2385.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,13206,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0x2e283,0x1200100111100,[.raw 2 0x1fdf55f 15 0x19371933192e012b0126190b012c02]⟩,⟨2,81072,0x100101211000,[.raw 2 0x37ddd7f 17 0x12e0205330a22021d0218021604150f0d]⟩,⟨2,1699,0x200101111000,[.raw 2 0x3fdd57f 8 0x12e020133020904]⟩,⟨2,41403,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013002]⟩,⟨2,6083,0x1100100121100,[.raw 2 0x17df75f 19 0x19371933192e012b0126190b0136012f012c06]⟩,⟨2,19779,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,16655,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩,⟨2,0x36bfe,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,24023,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x19d1b,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402013202]⟩,⟨2,41121,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13402013302]⟩,⟨2,0x2c860,0x111001010021,[.raw 2 0x357ddfd 10 0x13b020138020c020306]⟩,⟨2,53522,0x1000110101120,[.raw 2 0x1fd775f 10 0x138020c020306013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2385.length) := [(10966,0,0),(21984,0,1),(21966,0,2),(21934,0,3),(22071,0,4),(21827,0,5),(21878,0,6),(21786,0,7),(21844,0,8),(21853,0,9),(21911,0,10),(21965,0,11),(21827,0,12),(10964,1,1),(22078,1,2),(21550,1,3),(21575,1,4),(22195,1,5),(22012,1,6),(21954,1,7),(22044,1,8),(22087,1,9),(22031,1,10),(21967,1,11),(22127,1,12),(11100,2,2),(21510,2,3),(21531,2,4),(22133,2,5),(21982,2,6),(21954,2,7),(21992,2,8),(22049,2,9),(21987,2,10),(21931,2,11),(22081,2,12),(11128,3,3),(22003,3,4),(21965,3,5),(22046,3,6),(22174,3,7),(22042,3,8),(21987,3,9),(21929,3,10),(21927,3,11),(21989,3,12),(0x52cc8,3,47),(0x25b9a0,3,55),(11111,4,4),(21922,4,5),(21959,4,6),(21879,4,7),(21947,4,8),(21964,4,9),(22068,4,10),(22104,4,11),(21912,4,12),(10881,5,5),(21839,5,6),(21867,5,7),(21812,5,8),(21797,5,9),(21826,5,10),(21858,5,11),(21784,5,12),(10928,6,6),(21952,6,7),(21874,6,8),(21883,6,9),(21865,6,10),(21821,6,11),(21879,6,12),(11032,7,7),(21940,7,8),(21889,7,9),(21765,7,10),(21801,7,11),(21881,7,12),(10933,8,8),(21842,8,9),(21835,8,10),(21837,8,11),(21871,8,12),(10915,9,9),(21848,9,10),(21874,9,11),(21848,9,12),(10951,10,10),(21930,10,11),(21846,10,12),(0x3e277e,10,45),(0x183522,10,57),(10951,11,11),(21852,11,12),(10887,12,12),(54241,13,54),(0x3b68f,15,47),(49086,16,57),(14169,17,43),(6040,18,43),(0x19d6b,18,46),(16764,22,43),(0x210cd,23,47),(10192,24,43),(0x2039f,25,47),(0x157596,28,36),(0x1ba68,28,46),(0x68477,29,54),(0x4fa7b,29,57),(7694,31,43),(34554,32,36),(3337,32,43),(0xad8f7,32,44),(0x53b7f,32,46),(0x2d786,33,46),(40798,34,43),(0x5bdad,35,36),(2667,35,43),(0x5ea32,35,47),(0x2bbfb4,35,49),(0x2162db,35,55),(0x77470,35,56),(0x45c85,36,40),(55377,36,44),(0x13bdc0,36,49),(0x86aa6,36,54),(0x296d70,36,56),(0x8b44a,36,57),(18751,38,54),(20671,39,46),(43378,39,47),(0x16ff42,40,49),(0x1dc1a,40,56),(1552,42,43),(2963,42,46),(9006,43,45),(67466,43,46),(569,43,56),(3241,43,57),(0x12cd88,44,54),(0x14d07c,44,57),(0xdcc64,45,46),(0x5a7dc,45,49),(0xee571,45,52),(0x2248c,45,55),(0x59716,46,51),(0xdedba,46,53),(0xc2815,46,57),(0xb9812,47,51),(0x81988,47,58),(0x25569,48,54),(0xe22a4,48,56),(0x28097,49,54),(0x812d0,49,57),(0x1a71e6,51,55),(0x18aa5f,51,57),(0x9757c,52,54),(0xd76f2,52,55),(0x5ce74,52,56),(0x5323f,53,54),(0x3eb83,54,54),(0x667fd,55,55),(0x1c70e,55,56),(0xa85b2,55,58),(26897,56,58),(0x2f27c,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x27cd6,![0,1,0,1,2,-1,1,0,-3,-2,-2,1,4]),(1568,![23,-1,-5,-35,32,-5,-11,-40,-13,-3,25,25,-7])]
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
theorem conclusion : AffineWireTree.Solves t2385 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2385

namespace W113Vega13.C04.N2386
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2386
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2386.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xb7184e1403037c28350750,0x1000120111100,[.raw 2 0x1fdf55f 25 0x1e3b14360a2f0a2e0a2d012b041806170e0f040d4115012c02]⟩,⟨2,0x337e95f0a2ba796c2f1360,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0x1c5e37dba821f583cbd0470,0x1000210101100,[.raw 2 0x1ff775f 24 0x13b020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x422b8038d51ffdf6a5f2c0,0x1010100211100,[.raw 2 0x1ddfd5f 25 0x12f02133a05380e3605350b2e052c012a20231622060b2615]⟩,⟨2,0xfa8bf03b59aaa5395560,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13b02482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x356e0b05c2b3f9bea9e1a0,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013002]⟩,⟨2,0x3a833e096df0ced334d310,0x100101211000,[.raw 2 0x37ddd7f 17 0x12e0205330a22021d0218021604150f0d]⟩,⟨2,0x5078e77bccf11cfd08d9a0,0x200101111000,[.raw 2 0x3fdd57f 8 0x12e020133020904]⟩,⟨2,0x78b8407fa5765977bbf0c0,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13302012b192801261907]⟩,⟨2,0x828e6d6817c6d775cec7c0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩,⟨2,0x3e9787a3b2c22a161a5480,0x1100100121100,[.raw 2 0x17df75f 19 0x19371933192e012b0126190b0136012f012c06]⟩,⟨2,0x3392e8693a45ded40b040,0x1100120101100,[.raw 2 0x17df75f 12 0x13b020b040136012f012c06]⟩,⟨2,0x22874a657d2093a0a5200,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13402013302]⟩,⟨2,0x48079cc026a9063b8e6ad0,0x100201111000,[.raw 2 0x37fd57f 17 0x12e020a3b05330530061d021802150a0d]⟩,⟨2,0x4c0dbfa3cd5c96c7a1e740,0x111001010211,[.raw 2 0x357ddf5 36 0x1af3601963501af337d30192f112b072601fa233220281d6e1c0a0e140d02de1b013b02]⟩,⟨2,0x2d2a81aa12bbfa6e0319b0,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013b02]⟩,⟨2,0x93d6c5de88ef4d5a79ffc0,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013b02]⟩,⟨2,0x2727b6e616a809429e0d40,0x1001010200111,[.raw 2 0x1f77fd5 36 0x463b053a01963750365033412c062b052a01e623201802160e0e01eb19012f012e012c06]⟩,⟨2,0x1e4f6e4e7d178437ba1240,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5330a22021d0218021604150f0d012e02]⟩,⟨2,0xa99ea10926ac18c8607f10,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13002012e02]⟩,⟨2,0xbb6ae270eea9f13a9dab0,0x110011000211,[.raw 2 0x35f5ff5 11 0x132021937012b01261907]⟩,⟨2,0xef0d2c0d53b6e954a10d0,0x1100100101120,[.raw 2 0x17df75f 19 0x19371933192e012b0127190b0136012f012c06]⟩,⟨2,0x387a6b8fbce2670d0ea260,0x110211000110,[.raw 2 0x35f5fd7 13 0x192c012b012632241909013702]⟩,⟨2,0xe97c0901ca15c038c230,0x110011200110,[.raw 2 0x35f5fd7 31 0x323b4b3819331932192e4b2c022b022701962332200a15280d01af19013702]⟩,⟨2,0x265efb38cf27211fe1df30,0x100101110020,[.raw 2 0x37dd5ff 11 0x192e012b01291907013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2386.length) := [(0x36b9afd13a3af942cbf990,3,38),(0xd9f8062a86c973ed448fe0,10,42),(0x19df062c1aa1ad91ddc5360,13,14),(0x11f6f3e23110bf14ce4af20,13,18),(0x62cf47be08f66ddabece20,13,32),(0x18336ac040cc3ab2e686220,13,35),(0x75fc10c31703c2c74affc,13,43),(0xaeee0fb46e5a7d601f29a0,15,47),(0x1ae82fe0995003c4770b40,15,57),(0x579eb27fbcfaaa9ced5220,16,32),(0x1bd50f9d843a82ff7a81e80,16,45),(0x25585d796f66ab7f144dd0,17,43),(0x5bc34d2094dd4cec0a28e0,17,46),(0xa15d7b97aa1787b975af20,17,52),(0xbfef4e815d2f3bf7cff3c0,18,18),(0xfe68ca9458dd8d0bf3472,19,43),(0xd0d55855c010509a1637c0,20,40),(0x9844976183c73e833c4a0,20,57),(0x61efe96e987a0d0d182000,21,58),(0x7ef7a632e575a1f313e620,22,22),(0x10324fb9e250e1dda6dfe0,22,24),(0x43a6225105253a0e8ab40,23,43),(0xf26fb9bb49980b9afe5a6,24,43),(0xda4abef7d0a86246a09d0,24,58),(0x2f964b37d550ffaf256c50,26,47),(0x1e62beeb98337e0c21f2c40,26,48),(0x3f1a64c6199a56903609b0,26,54),(0x1f0c0a61cc9c6614f7cd650,26,55),(0x14bb097dd4060be153c7120,26,57),(0x17d2b4bb2ffe72b17fc176,27,43),(0x1c4db1f1c87f359f0e5c20,27,59),(0x3d7ba82bafc625473eb8300,28,29),(0x870e93e723d927997c5be0,29,29),(0x5c67bc7cca2c1aa4497c0,29,42),(0x2d87c870ce8677184a8800,29,43),(0x2350927ba503373f441e0c0,30,47),(0xc01a6ae63f825cff7b5260,30,57),(0xfc4b04ecd6e732c6b72e6,31,43),(0x29ae739d024f1b1de1c1080,31,57),(0x28f0f91411744f7df68a500,33,35),(0x821ae9c3c7ad634b3a2190,33,46),(0x27148adf8d3e3e8720e4f0,35,39),(0x899643dc2efe22589d8bd0,35,41),(0x9a7884fce1a59de4c72ad8,38,46),(0x1c347cd36f867950a3dc10,38,47),(0x33409ad90f79e3e3684bc8,38,54),(0xfa8937804e3fde57019c8,38,57),(0xb0713200b9cd1b8fa1c008,38,59),(0x45bcdf48954c2f59548c0,39,43),(0x752a3a17e17a2ef6796b30,39,44),(0xb2506dfcd8d4362b01c58,39,53),(0x48967e7cbedfd4bc9f920,39,54),(0x25d990c377367732b73bf8,39,55),(0x48ef648f6bb98d03714738,40,41),(0x347f326e718d874b7af23,41,43),(0xdba975a30e9f03c2cc0a8,41,47),(0x71d45203ad3d5805428d10,41,54),(0x3caefcddd3a13fac4890f0,41,57),(0x7d23df80e2d9d0afd15c48,41,59),(0x15368d9a74ec466a02d7a0,42,46),(0x54ebc46f6129dce07ba18,42,47),(0xd11683a5c5f91d36a0860,42,57),(0x2aaf3620fcd22ad3cb1710,42,59),(0x5315cfabc4fd06bd7de2,43,43),(0xb6355923988848525a36a,43,53),(0x8ccce1f764152101bf409,43,58),(0x3357c75e1f60d90b8a94e90,45,46)]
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
theorem conclusion : AffineWireTree.Solves t2386 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2386

namespace W113Vega13.C04.N2388
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2388
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2388.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x174bcc3894ad7651ef508,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x1103c8e727806163eeee,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x5e52bb6aaed63449ba66,0x1110010000121,[.raw 2 0x15f7fdd 36 0x1330203903603903406a02e102b01270a2101a01d0a1c0a1a0a1901961601aa1406b919]⟩,⟨2,0x5b667af38aa0a2ee9eb0,0x1200100111100,[.raw 2 0x1fdf55f 15 0x19371933192e012b0126190b012c02]⟩,⟨2,0x11e9cd4dc8276616bcd68,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0x90dec71ada8fd62e7164,0x1001100111200,[.raw 2 0x1f5f57f 11 0x1937012b01261907013202]⟩,⟨2,0x46f8fcb2048bde90b46c,0x2110010001111,[.raw 2 0x35f7f55 10 0x1330130012e06013902]⟩,⟨2,0xa98b426253c0884dc864,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13102013202]⟩,⟨2,0x194506841a5faa665d5c,0x110211000110,[.raw 2 0x35f5fd7 13 0x192c012b012632241909013702]⟩,⟨2,0xbf4aa8cdc757341ce764,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩,⟨2,0xb721f40940ba31d28b44,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202013102]⟩,⟨2,0x6bfe4a813d8cccd91aa8,0x1101111020,[.raw 2 0x3f5d57f 36 0x3903603903406a02e102b01270a2101a01d0a1c0a1a0a1901961601aa1406b919013302]⟩,⟨2,0x9fd60e22d280ff504bc4,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13002012e02]⟩,⟨2,0x19fd14f4df74d369eea28,0x100101211000,[.raw 2 0x37ddd7f 17 0x12e0205330a22021d0218021604150f0d]⟩,⟨2,0x2b9b297528eae39fd678,0x100102111000,[.raw 2 0x37df57f 10 0x12e0201390132013006]⟩,⟨2,0xa4df06413d6dec7a1300,0x1011010200110,[.raw 2 0x1d77fd7 27 0x193a1939193819331930192c012b012632233213012e012d012c06]⟩,⟨2,0xfec4da8bbd94b5ebb04,0x1001010200111,[.raw 2 0x1f77fd5 16 0x13801350130022308012f012e012c06]⟩,⟨2,0xf54d605842e2919353c,0x211011000011,[.raw 2 0x3d75ff5 15 0x12c0219371933192e012b0126190b]⟩,⟨2,0x85591987146a5e047bd8,0x1101110020,[.raw 2 0x3f5d5ff 43 0x2933a01fa3902933801fa3602932e162b19280c270a2001821d641c0182190a1806d21b01330130012e06]⟩,⟨2,0x678df16a8abebdc402e0,0x101011020011,[.raw 2 0x3775ff5 8 0x136020b04012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2388.length) := [(0x30ba91ae976f6e40d6c0,13,43),(0x10a6176a94b82ba303b70,15,36),(0x258dd922745bc1bd17edc,15,47),(0x87f5061317a5d212d060,15,48),(0x26e14ed11240da191714c,15,54),(0x1c36815d986e42d2a8a0,15,56),(0x4d4d6496b0835d51c7b0,15,58),(0x241fe963599aadbaf8d1c,16,45),(0x110a01374c0337fdf1a2c,16,47),(0x626e9f27d8ff490e6f8c,17,43),(0x898bc853562d507e4da70,17,46),(0x2beb52696a4d2a7981758,18,46),(0x2243cfbac529311b0481e,18,51),(0xefca9e2741eb0d3275c,19,51),(0x4dc6ec2815c340909eafc,20,54),(0x12f0bd7d5024b0c8d9c0c,20,56),(0x40c422d01bf903f19310,22,43),(0x392ba5c29270f219eef44,22,49),(0x32815b68c73248de1cc4e,22,51),(0x13f73e050e8824f0b65a4,22,56),(0x1127bee1fae3ff2d33c18,23,54),(0x1ec08ccdb59e8df2b6a4,24,43),(0x51e53d49abd194a880e8,24,46),(0x4cf15aa314614080e7b4,24,47),(0x6a120638134ae8e443658,24,58),(0x572d5ec21e578d69a2f0,25,48),(0x2aac922c03211f1971330,25,55),(0x14ffe9d4e3861166f4998,26,36),(0xc6c2b5f36aa551ae0bc,26,43),(0x473b7e495930810705f8,26,46),(0x20930367819499d382978,26,51),(0x168e177758f6952c3f1e4,26,54),(0x542733c6931f441341030,26,58),(0x243125e5cc224ddbf2634,27,46),(0x7dc0218032f81b115eda8,28,44),(0x46a59a486f915a2c604cc,28,46),(0x24141bb8c9090ee3ad374,28,51),(0x355c61946e30a01888020,28,56),(0xc298d5f68abd0bf545724,28,58),(0x15f70209cb02c84308ee8,29,35),(0x2663f6cd924c9b1e5884,29,43),(0x47665a763f6d877b16e8,29,56),(0x24ed24ece3f32bf01c4c8,30,58),(0x3081d40863e0e0a725ca0,31,47),(0x1120e987109a82af70736,31,51),(0x2858fd2604c38860d118c,31,54),(0x202cd5296148125b7b1e4,31,56),(0x16758a449a6591d769000,32,44),(0x3f4811dc0882614f5f0e0,32,56),(0x2f92c0e2a09615e84ca78,32,58),(0x437b610a7eeae97d4cec8,33,36),(0x460c6192d4e6296ca6328,33,46),(0xba9e2e4fca186a11136c,33,58),(0x330cfea86b7197458138,35,53),(0x11886e0e785826d06a0,38,43),(0x16ead96e81e6e22ffcc,39,43),(0x1f7da057b0289a433390,39,47),(0xc43e72f83cd37957292d,39,51),(0x1eed2b9a9d730405a5c8,41,48),(0x3fc5e7a87b6c6c6cedc5,41,51),(0xe1720d31f83b7fdd446a,41,54),(0x3529966b6ddbe6bd70c8,41,58),(0xcf4de348301c62a3bfe,42,46),(0x48d4267db5381d9f45f4,42,58),(0x54fc4751741ab57670,43,43),(0x70c2345ca6aab7272262,43,44),(0x913916a63da14f8fdb0c,43,58),(0x3523a77e74f9fc7d83150,45,49),(0x9593ba2cccecc813762,52,57),(0x769b6df16a0cf59f97b3a,55,55),(0x8962824244c02f52d73c0,56,56),(0x6d2cd986a1287c66b1ce6,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2388 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2388

namespace W113Vega13.C04.N2391
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2391
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2391.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x149cea197bcf9211b790,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x4bb171baca10c20c7058,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x3cbf71f19e44c3af6c10,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩,⟨2,0x8294b79cce2a3a74380,0x1001100111200,[.raw 2 0x1f5f57f 11 0x1937012b01261907013202]⟩,⟨2,0x24d08758f44fafd46638,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0131012f06012c02]⟩,⟨2,0x59c91c3d60076b591ab0,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0xd31ec12cf2d198cee2c,0x100012000111,[.raw 2 0x37f7fd5 8 0x13a020134020a04]⟩,⟨2,0x44740fa9c97fa11481e0,0x1001010200111,[.raw 2 0x1f77fd5 40 0x3a93a02f7397d3804d83703a93303a92c132b092a04d823141901be1801aa1608b319012e020a04]⟩,⟨2,0x2a26ba0072a254f3f6b4,0x100102111000,[.raw 2 0x37df57f 10 0x12e0201390132013006]⟩,⟨2,0x1d3a073e22f7fed77da4,0x2100010001111,[.raw 2 0x37f7f55 12 0x13c013a0130060139020a04]⟩,⟨2,0x75b265d91c78e172ba4,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402013202]⟩,⟨2,0x1932bd2cc95f5379aa20,0x1011102111000,[.raw 2 0x1d5f57f 8 0x134020a04013a02]⟩,⟨2,0x3b0ede467282c997bea4,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13102013202]⟩,⟨2,0x1305de53c6fbf5a9e554,0x100101211000,[.raw 2 0x37ddd7f 17 0x12e0205330a22021d0218021604150f0d]⟩,⟨2,0x272f50814f418e13d9f8,0x1101001010021,[.raw 2 0x177ddfd 16 0x13b013901330601380130012e020a08]⟩,⟨2,0xdcdd74714451a342854,0x1110010200110,[.raw 2 0x15f7fd7 35 0x3903c4b3903903805d5334b2c0d2b02290d270d26089a23500d06a00a089a19012802]⟩,⟨2,0x419f2a2dd52e9fb9b528,0x110101211000,[.raw 2 0x35ddd7f 40 0x12e020a0403a93a02f7397d3804d83703a93303a92c132b092a04d823141901be1801aa1608b319]⟩,⟨2,0x15f439492483f1bad530,0x100101110020,[.raw 2 0x37dd5ff 11 0x192e012b01291907013002]⟩,⟨2,0x12f96450cdc19232c32c,0x111001011021,[.raw 2 0x357dd7d 38 0x13b020a0401c83c7d3a02ac3903db3801fa3301e130642f022b072701c82428191417058a19]⟩,⟨2,0xc34af7881fdd6ead774,0x2011101110000,[.raw 2 0x3d5d5ff 12 0x139020a04013c013a013006]⟩,⟨2,0xd526b98bbaaa4a09a24,0x1010100211100,[.raw 2 0x1ddfd5f 33 0x12f02193c193b4b3a01e13803902c012b012702de230a1a0a1914186e12039019]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2391.length) := [(0x1302da3c63c820d0d69e,13,43),(0x46dac7b98f629fa6566,14,43),(0x17bac4fb7134ff17beb0,15,36),(0x2cf0008dfef944085ec0,15,46),(0x3608a9c2cfc3d34016b0,15,48),(0x9ceafc8b1ba79b3502,16,43),(0x142ff76ee0e4c6c9a1f4,16,56),(0x30e54b203e25e83c3b6,17,43),(0x2d977df5b5a9fffb8dfc,18,47),(0x19e7a81257bb8303bb4cc,18,60),(0x1cd16bcb351d9223ef6,19,43),(0x7d5f5f456a678adbdc28,19,54),(0x4222da853f8229cd4150,20,45),(0x81f7b92688780177c6e8,20,55),(0xc1e91f1e0aa09e53db94,20,56),(0x23ee3494c0e428c7e478,22,29),(0x7997e7e5cb429bcc20f8,22,55),(0x15a33ef08932a235a7f0,22,56),(0x1002d2543bfb543d48934,23,47),(0x1b541f729ffd756165930,23,54),(0x79dc7acc8ea1006556f8,23,60),(0xbbbfc768998ebe4daa70,24,36),(0xe3d732f51df6325e37e,24,43),(0xaaec0e1bbcea0ca33828,24,46),(0x8e3dd958e1abc9ed15d4,24,47),(0x461439d3bec87f610468,24,60),(0xda480c11c9f4bc248298,25,55),(0x7498552e23a33b4f960,26,36),(0xc3a2e66fe8ffaf5b33f8,26,48),(0x7f5524e47fac5ef3637c,26,54),(0x94c49e64875da4ea548,26,56),(0x1d8dd12d450b5e2ad31bc,26,60),(0x55a8895c68f07b51a28,27,43),(0x4f7420a7ce0f25a16ce0,28,29),(0xf0c4953f1d5df6d7a040,28,36),(0x79c93469459257ba3b4,28,44),(0x93cf3928b9870eec4870,28,56),(0xbdfaf0faae733dd0871c,28,60),(0x2352d2faacdcd18fc020,29,40),(0x1563b81ac997d9a6b77f0,29,46),(0x25634f3eee22ffec1658,31,31),(0x3b1501d97da55a786c40,31,32),(0x2b7f1566a16106f22978,31,51),(0x46936e2f939570285e4,31,54),(0x53449bfc194cff5bbe3c,31,56),(0x8efa45728ce63085270,32,39),(0x2c1906293de174407da8,32,46),(0xb164f97133c654dbc098,32,60),(0x120489c320a4cbb6f89a8,33,47),(0x7979a6898cc5e2506114,33,54),(0x149524bbd95ffa2f20200,33,60),(0x1757d68d4d60a53cbd30,35,39),(0x11cb374f7fffdd1fe2e2,38,46),(0xed561e317ccbb674fbc,38,47),(0xf98ba533c9a52a9496a,38,54),(0x2753c8e14f56e788f3,39,43),(0x1f427b8b646474d30e46,39,47),(0x72bafea05f3f7f779d0,39,54),(0x12e4fa7f0068f7a73ba0,41,54),(0x303376cf3762401deb,42,43),(0x4820709bd257df8b1e,42,47),(0xf37fb301316a127b6b2,42,54),(0x3267aacae6000c6d36,42,56),(0x13e6fa50fdaf4339074,43,43),(0x62c251a26c3a6cbe362,43,53),(0x14aee0ba875b22050047,43,58),(0x1e31d745ecae482779b9,43,60),(0x245e756a377ea4dffbe5e,45,56),(0x8e53530b606dbb6bc9b0,45,60),(0x1418c42caf6d92b990566,56,56),(0x9fa0a6387bfb832c10c2,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2391 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2391

namespace W113Vega13.C04.N2394
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2394
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2394.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x81b8224c3de2f94664c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0131012f06012c02]⟩,⟨2,0x35a10744a55b8f059a6,0x1200100111100,[.raw 2 0x1fdf55f 15 0x19371933192e012b0126190b012c02]⟩,⟨2,0x110f2b3ee1c9dc724f12,0x100100121100,[.raw 2 0x37df75f 14 0x13e0203040136012f012c020c08]⟩,⟨2,0x4297f047176646dee18,0x100100111200,[.raw 2 0x37df57f 10 0x13e020304013c020c04]⟩,⟨2,0x52ab850499b6a2fd944,0x200100111100,[.raw 2 0x3fdf55f 10 0x13e020304012c020c04]⟩,⟨2,0x17c980193bd5c24bdee,0x110100121100,[.raw 2 0x35df75f 14 0x13e012f012c0203080136020c04]⟩,⟨2,0x73f6dcb119dc23fa24c,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x139020133020304]⟩,⟨2,0x114c44319441947d52a,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0xaba1614183210b84040,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0xa4168f4302dfcd497c,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x1fff78a440e64345b04,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907013302]⟩,⟨2,0xe36905d5a64775c788,0x11101110200,[.raw 2 0x3d5d5ff 27 0x53e0a3c0a39052f052c0420021d021802160f13013d0133012e06]⟩,⟨2,0xb7d092e517f79a7bb5e,0x1101001010021,[.raw 2 0x177ddfd 16 0x13b01390133060138012f012c020308]⟩,⟨2,0x90b18b1c35f9352f364,0x101001011021,[.raw 2 0x377dd7d 12 0x13b020138012f012c020c08]⟩,⟨2,0x285dd11c2297ad29fca,0x1010110100120,[.raw 2 0x1dd77df 12 0x138012f012c020c08013b02]⟩,⟨2,0x9714b0ebba125e6ab42,0x1001010200111,[.raw 2 0x1f77fd5 34 0x5f3e5f3d0f3a1e390a380a370f330f2c032a0a2320192c1601c819012f012e012c06]⟩,⟨2,0x4a7da032e89e7414954,0x1211010000111,[.raw 2 0x1d77fd5 29 0x323e643d19391937019633322c012704263223281d141601af17012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2394.length) := [(0x93b38fda4f72075f2e3e,12,54),(0x256e2ac90aef8dfd7fa,13,47),(0x2af8da924704a89614bc,13,54),(0x7f6481b7d0652466ce8,13,59),(0x167957e7fd16d73668b0,13,61),(0xc761a14a5b99145afc8,15,46),(0x1190d777e27c0e4566be,15,61),(0xae5174dcbc168645eac,16,36),(0x1b431f096aacf0baf688,16,61),(0x55b86c24a2b9f3bb76c,18,47),(0x86453f8694225ebc7d6,18,61),(0x41c341bb4d6e6afc35a,19,61),(0x794b90a700890dd9524,20,55),(0xec3c52ec41973a2d2be,21,56),(0x1a275e77eb8d7bd6023e,22,56),(0x1b3ac4a4c402ac7445a,22,57),(0xb96161b0005f3d7da90,23,55),(0x25f663221bdf2a9dab2c,24,36),(0x2f98a2ce11b150c8fd1a,24,46),(0x691c0facde9d9f0398c,24,47),(0x24f1956e4e947b40aa56,25,55),(0x1da74114586e4cfba04,25,61),(0xf87a340c8536cbbeeac,26,36),(0xcef49ade90d3d2618c2,26,47),(0xf87a340c8536cbbeeac,27,36),(0x6c9de112713b3e5452c,27,47),(0x4d933afa56ac63a310c,28,29),(0xd660585644aef82f324,28,36),(0xcf58b517c1d75e58466,28,47),(0x772e5796b108778cb1c,29,44),(0x1e75d1d6275eb87ac234,29,46),(0x68f89de1f8ccd93522,29,47),(0x67f687277e3351e636,29,54),(0x5f52c3b59b81a1a9300,31,46),(0x5d903823491d6095d70,31,55),(0x140120321fbe13198e8c,31,56),(0x1e0e2c7a8f6210dafc8a,33,46),(0x30985df8ee79b831944,33,51),(0x47b5358b4045e759dbc2,35,49),(0x4db85667a7e583159fc,36,41),(0x31e6dd584a673dbcfc0,36,42),(0x1646dce235e7903a8d0,36,56),(0x5434b48e9b9c3d9c311e,36,62),(0xeef9e740c0bfe0dc3d,38,46),(0x13167ae78c50effb94e,38,47),(0x142541e9f2f47d38e3,39,43),(0x283bb39e1cea1f0d4fe,39,47),(0x6238ee2792e9ca083fc,39,60),(0xb59b46fb1c5ecc1bdb1,40,56),(0x2b45e9ca3c38714f62d,41,47),(0x1c14551a47b247fa7ec,41,55),(0xef0da942db200524ea,42,47),(0x1a2890f18f3a1548875,42,56),(0x543bdcfd1c2eb6cd7c9,43,46),(0x489342f9da2568c3219,43,51),(0x4a9011d08b2e9bae62,43,53),(0x19f62419ed49872b62e,43,55),(0x183c81c5e701d2dfbae,43,57),(0x5c0fb1b88a156f6228e,43,61),(0x310f2a30d8320e1087a,43,62),(0x711d7ea4f17d60c1cfc9,44,54),(0x3cd9a83c454b58297a64,44,60),(0x2e41300463e4cd04c17b,46,46),(0x1223196568d89c1f8eb1,46,54),(0x18c6357c7a67188685a0,47,59),(0x81629a23010a668f14d,47,62),(0x676e7086cfe746595a13,48,55),(0x16817a220b41e2399415,51,51),(0x3abfc92d6443f9242c77,52,54),(0x479387a81168b1ca45f5,54,55),(0x10a9f8308c279622ea52,54,59),(0x4e41bb6878c80ae978b2,56,57),(0x41182361e945b3458db7,56,60),(0x3574ea22f3a47012728e,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2394 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2394

namespace W113Vega13.C04.N2395
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2395
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2395.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1d7c9b02f47a66a530de29e2,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0131012f06012c02]⟩,⟨2,0x37269b4aebb95164cee6e2a0,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0x4437cb00d1c19a1c3e4a0cac,0x1200100111100,[.raw 2 0x1fdf55f 15 0x19371933192e012b0126190b012c02]⟩,⟨2,0x1f01fea841a466b40961edca,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x1463fc56d64349151ff6ba,0x1110020000111,[.raw 2 0x15fffd5 10 0x13302013c0131012e06]⟩,⟨2,0x1f35fbc775d858c5d417ad8c,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13302012b192801261907]⟩,⟨2,0x90459cc28942bc0b7bba538,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x2469d9f62a21c31a5a1529a8,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13002012e02]⟩,⟨2,0x27daf08af25b01f9f9e70390,0x1110010000121,[.raw 2 0x15f7fdd 27 0x13302053e0a360a340531192e012b041d041c0219021606141e17]⟩,⟨2,0x4f5f7011cf6f814846660d8,0x2100010001111,[.raw 2 0x37f7f55 14 0x13d0133012e060139012f012c06]⟩,⟨2,0x35bdbb1c8908acbb5d9764f0,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013a0131012f06]⟩,⟨2,0x4b4b09179952d2e848454042,0x1001010101120,[.raw 2 0x1f7775f 32 0x193d1931012b01273223320b013e013a01360233022f022e04240223021d0513]⟩,⟨2,0x16aaea3bd1e20268ff581b72,0x110101010021,[.raw 2 0x35dddfd 32 0x13e013a01360233022f022e04240223021d0513193d1931012b01273223320b]⟩,⟨2,0x1a565d337d6441497b4eb4a,0x1001010001211,[.raw 2 0x1f77f75 35 0x13d02323c02ac39323801fa36323503a933082a022602de22038620321d1e1805d519]⟩,⟨2,0x309caf90552e2f847675acbe,0x1101001010021,[.raw 2 0x177ddfd 16 0x13b01390133060138012f012c020308]⟩,⟨2,0x47c1b4dd49b0c54a5d924de,0x1100100121100,[.raw 2 0x17df75f 19 0x19371933192e012b0126190b0136012f012c06]⟩,⟨2,0x2afb80a8304971f47c7e0a26,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013002]⟩,⟨2,0x206210b5d915f5a0ad13e36,0x100201111000,[.raw 2 0x37fd57f 14 0x12e02013801350130012f012c0a]⟩,⟨2,0xc4aef6a6550c6e6c91ec9a8,0x101001011021,[.raw 2 0x377dd7d 19 0x13b02193e32381933322f012b012919254b0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2395.length) := [(0xfd0cfc74b4e4b4127fff126,13,51),(0x5aeae06c8288baf1e8b2c838,13,54),(0x49372925ac743a0bfb9ac956,13,58),(0x791a942e2b77830113377fc2,15,47),(0x21c628b456cb69e21f9f291c,16,22),(0xd9289fb2a630734b5dd9ee4,16,28),(0x17b898374686ab4bd724e358,16,32),(0xd5d94a287e03603c96731d70,16,45),(0x48cabe0ab09eda1f832c5594,16,61),(0x7a736a52e4784668abf44ce8,17,46),(0x537ace13b3afb1c4ee83e366,17,47),(0xbbe9a7c7d764f1bc00a2a774,20,56),(0x1d730becf5156041eac984c8,22,34),(0x84e08db415170b17ed260fb4,23,47),(0x2f4f8462676d88f2aaa68e6,24,47),(0x9dd26fe37d755b35ae9742bc,24,55),(0x47572aff875a8b7a96a1ca74,24,56),(0x3c325c40bbbd1dba699dbb68,24,57),(0x52bfafd028fb8b05b25d0c38,24,62),(0x7a20ac6f36746091430f5b54,25,35),(0x5add7f23a4960b4e716273d0,25,45),(0x8766fa928c0c795d5c449020,25,55),(0x15af463ad351aa3a58f783aa,25,57),(0x57abdb8bc90ff7a2eac66952,25,61),(0x508dc5801b24db7dd4d78a34,26,46),(0x99ff9ec0bd605b5a7df8e28e,26,47),(0x603139613a660a68fac749e6,26,51),(0x8ba7af12d7a72b3d9b627dd4,26,55),(0xd4ae019eccb1a86734d4f5ea,26,62),(0xb9dc39281ce65574a5dedffe,27,56),(0x4dfda3f815a7c7ee690723de,27,62),(0x321c55e19aa08d9ecd4bf90,28,46),(0x208469c53c48661a6e266546,28,56),(0x4e0af7910d64478967be21bc,29,29),(0x10322567e2940158d2115d4c,29,31),(0x1cb8d629f74f7c2f113de950,29,32),(0x68fea184ace0edae61c46c6,31,62),(0x6792fa5ea6f5474eabee8ef6,32,56),(0xeab58b9a1e38c75d3a2fde70,33,36),(0x38351cfe17a89eec1fc9b380,33,46),(0x223cb407070cbc6403d872ae,33,51),(0x190c3ebcb45d4c57c2373762,33,62),(0x25fe8b9c8177d8e5e0c9a448,35,39),(0x64073b994726df782fab196,35,42),(0x8bd8d9b52f3b3916599019e,35,43),(0x10d673ec8f468880dcbabcbc,36,38),(0x12210ac86e36570188ba007,38,43),(0x1ec2cd7344f06db85483c94f,38,46),(0x4e7e3baa179abb9dcd2212e,38,47),(0x2bf8a1e645ca2cfae189a6f,38,54),(0x66a39acfde50801538b795a,38,56),(0x3a3458517d34ae54d2d7c5e,38,57),(0x1642e1b59c70b681d5b892c2,38,62),(0x4fed7bcf0669bf34ec0603,39,43),(0x76209eff265ec45ef4930e5,39,55),(0x12fa7d86e25c6824109c6dc7,39,60),(0x728a8b2641d2e829fee2b48,41,47),(0x8d09f695ab998958b78de76,41,51),(0x2044028b183a1fee86bdde1c,41,54),(0x1ca711e87a8615948c794b,42,46),(0x8853d295e11f6db5d5a48d8,42,47),(0x5a4684ad2783714825e240,43,43),(0x29808e2ff16854d1afd90615,43,46),(0x6207d7ca6efc468fa39fcf4,43,47),(0x2728659aa0b8f5366dc9becb,43,51),(0x2651fa47b362b8531b71c95a,43,57),(0x2606c3c2bc4649ff3b96a95d,43,61),(0x222f2a722d082a5e9df7b8b,43,62),(0x10670bc64bad6c86dc65745a,45,49),(0xc3322efebebbaeac5cd470b,45,52),(0x9e6172b7b157fce63134f169,53,57),(0x8cb41cd17393c8020a47d78,57,57),(0x236af7100fe65698e2994d39,58,62)]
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
theorem conclusion : AffineWireTree.Solves t2395 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2395

namespace W113Vega13.C04.N2396
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2396
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2396.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xb2fc599662f4057d4,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0131012f06012c02]⟩,⟨2,0x1313af198f98b455c,0x1200100111100,[.raw 2 0x1fdf55f 15 0x19371933192e012b0126190b012c02]⟩,⟨2,0x8f86104109d08ebfc,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x6b0ddd8fdb5662f94,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13302012e020904]⟩,⟨2,0x1a83e2f93ec5da808,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13402013302]⟩,⟨2,0x56289c05964942748,0x1011010201110,[.raw 2 0x1d77f57 21 0x19311930012b01273223320a320d013d013a013706]⟩,⟨2,0x67f33018ba5d9dbc8,0x101001011021,[.raw 2 0x377dd7d 12 0x13b02013801340133020a08]⟩,⟨2,0x65f1ff4797cea528,0x1100100121100,[.raw 2 0x17df75f 17 0x19371933192e012b0126190b0136020a04]⟩,⟨2,0x12b0368e5b9dc5a78,0x1101001010021,[.raw 2 0x177ddfd 14 0x13b01390133060138020a020306]⟩,⟨2,0x58af23a645e8b4280,0x100101210001,[.raw 2 0x37dddfd 21 0x13d013a01370619311930012b01273223320a320d]⟩,⟨2,0x17b6a239ae6ba9600,0x110101211000,[.raw 2 0x35ddd7f 40 0x12e020a0403a93a02f7397d3804d83703a93303a92c132b092a04d823141901be1801aa1608b319]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2396.length) := [(0x62ebd32b9bbc61634,12,45),(0x4433eb4fefafac858,13,45),(0xbd518ed973ac89e1c,13,47),(0x269b8e31184dd12ae,13,54),(0x1ea6a793ed0cc72974,15,36),(0xa5d02c7d00a760be,15,43),(0x8a49be60fd309ae18,16,47),(0x9a643bbb615ae3d8,18,55),(0x218fdf2a7a5dd0074,22,36),(0x46bbc51f10054b3a6,22,54),(0x45e77e93711276800,22,56),(0x350d6e308d6b70d4e,23,54),(0x283503f669168a13e0,24,36),(0x214ea737946e43d4,24,43),(0xdec777a9305b99d10,24,46),(0x160a48e636f8cf250,24,47),(0x6d9788577060a0a18,24,55),(0x53e2bcc196fe5f13c,24,57),(0x1fbcdeb2876e50fe98,25,51),(0x17160c46eef200e4a,25,54),(0x27f9b02a12477ada0,25,55),(0x3a947279c87bcbbfc,26,47),(0x918e7d310f17eb4d4,28,36),(0x20e42af0522a4ffb90,28,61),(0xa5cb8fb34a365ade,29,43),(0x3e456bcdead102638,29,46),(0x332f1ae9bc5827f08,29,55),(0x72d40320849748e14,31,36),(0x5b15981f54aee9c34,31,61),(0x1ab38dea20889b6998,32,36),(0x10e80622c04aef48,32,43),(0x864eea85cb654b9f8,32,46),(0x518ed3004a651e2e0,33,51),(0x8cf07e441cff5c7b8,33,54),(0x264a41e16bedf6e4,34,43),(0x31f7040f27d2feeb98,35,49),(0x65952cf38cc7d7108,35,53),(0x3a70a4a8534f3b1c4,35,57),(0x26fd748b599a13f53e,36,45),(0xc477a472f342950ae,36,56),(0x38daea1a5aa5bd4710,36,58),(0x8e8ed51ca16755452,36,60),(0x18c08099466249af,38,43),(0x22a14cf4fb107f0e,39,43),(0x150b3fc9b5df56644,39,47),(0x1c15a0ffcddf0441,43,43),(0x1aa8972b41aac1a22,43,46),(0x1edaf7de2ee2f5dbc,43,47),(0x3a37f8e17c10996eb,43,55),(0x172e473c5d45330c0,43,61),(0x4eaf1890e3bbbc41ac,44,56),(0x5be7c4f61e83e253c4,45,46),(0x1c2a941d6519c841d4,45,51),(0x20382065d49b303006,45,57),(0x5e55b2b5578a06e0c,46,46),(0x2860abeff39791526c,46,53),(0x3c24027a4180e555da,46,59),(0x1e2e8428b975f193f2,47,48),(0x608142fa710ae47d08,47,49),(0x8500076466a45744e,47,54),(0x13957cd4eeda89893d,48,54),(0x2c331a2162e4c03ae6,48,56),(0x1a9265fb72d2b0e8d6,48,57),(0x21389303505fe88c68,49,54),(0xbb79a81a514fd5618,49,55),(0x24713d3f199e7ed442,51,51),(0x3a3f3127093b7c13a,51,57),(0x1540452b40d0324f84,51,58),(0x40e1c3a53f36086154,51,59),(0x4c7dd8770fdc814a6,51,61),(0x5b169995eef53f8c86,52,54),(0x7df23fc3ca38ddc54,52,56),(0x78e41ce160752ce44,53,55),(0x2871d0fd03216bd4b0,54,59),(0x22c56197e9e2682664,55,55),(0x44d92a22ce3dd83b2,55,57),(0xfad57c8b883e41da8,55,59),(0x1e9dc9b0a2f31aa514,56,56),(0x395f0ac08f23a81568,56,57),(0x4c6683de97daac5224,57,57),(0x5999ec27d7ed8a506c,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2396 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2396

namespace W113Vega13.C04.N2397
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2397
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2397.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x239f59dbb91c88f71e34e6,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1937012b01261907012c02]⟩,⟨2,0x2688ea75bd8f943caccf6,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0131012f06012c02]⟩,⟨2,0x22adcaab1e15d21c67e374,0x1000120110100,[.raw 2 0x1fdf5df 33 0x2d3b0a3928360f351e33052f232e0a2d012b0a230a220c18060f411b012c020304]⟩,⟨2,0x2aeb5d4b1fca2e84dd364,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13302013402]⟩,⟨2,0x51b34e8d14e055c455b50,0x2110010001111,[.raw 2 0x35f7f55 8 0x133020304013902]⟩,⟨2,0x1ef8c277d75b8d579ba2bc,0x1110010000121,[.raw 2 0x15f7fdd 36 0x1330203903603903406a02e102b01270a2101a01d0a1c0a1a0a1901961601aa1406b919]⟩,⟨2,0x27bf820f71a9fe6490d70,0x110012000111,[.raw 2 0x35f7fd5 6 0x13202013402]⟩,⟨2,0x1fa4cfea5777c23f0b6b4e,0x1010210101100,[.raw 2 0x1df775f 36 0x13b02030406a03a05ee31192e1f2b0127141f059e1d141a1e18141302c0120a0d0d8b19]⟩,⟨2,0x3946a6237cbc6731f6412,0x1100100121100,[.raw 2 0x17df75f 19 0x19371933192e012b0126190b0136012f012c06]⟩,⟨2,0x3a565fb05dce80acd4022,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907013302]⟩,⟨2,0x439a89234565a54e7140c,0x1010210100100,[.raw 2 0x1df77df 31 0x13b023c3a4131052e052c032b041f361d021a02181e12020d028403018c19]⟩,⟨2,0x21cdc1ffa45f2b4c6df34,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402013202]⟩,⟨2,0x222b635d547943e1ccb84c,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013002]⟩,⟨2,0x44d79007fdf04b1bc9a96,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013302]⟩,⟨2,0x60a0a12092c6c938038d6,0x2011010001111,[.raw 2 0x3d77f55 10 0x1300201390133012e06]⟩,⟨2,0x104b57ad327cb05209e842,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13002012e02]⟩,⟨2,0x100b96637f7f4564041d08,0x1011012000111,[.raw 2 0x1d77fd5 10 0x1390132013006012e02]⟩,⟨2,0x98e05aea094fa094478dc,0x110101211000,[.raw 2 0x35ddd7f 42 0x12f012e012c0603a93a02f7397d3804d83703a93303a92c132b092a04d823141901be1801aa1608b319]⟩,⟨2,0x2523c70dda8288bda5c362,0x101201010011,[.raw 2 0x377ddf5 36 0x6a03a05ee31192e1f2b0127141f059e1d141a1e18141302c0120a0d0d8b19013b020304]⟩,⟨2,0xe31c9fbc535a82cf5d42e,0x101021010011,[.raw 2 0x377ddf5 10 0x136020b04013b020304]⟩,⟨2,0x43c2a40acb1ca26559480,0x1101110020,[.raw 2 0x3f5d5ff 29 0x1e390a3814361e2e012b14230c1d021c021902160a1437170133020304]⟩,⟨2,0x33f193901c4db228eaa14,0x1101111020,[.raw 2 0x3f5d57f 36 0x3903603903406a02e102b01270a2101a01d0a1c0a1a0a1901961601aa1406b919013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2397.length) := [(0x86bcec535859af1244952,3,38),(0x4c977a2c0e848b00c7c844,13,35),(0x7e8cfd50315988f4111fbe,13,58),(0x63909142d9c29037274a08,14,51),(0x30dde6235f568654049c66,15,47),(0x267a91ee13e73fab63694,16,35),(0x19e2cc53725ad209b2af10,16,45),(0x57a5ce7b311ec65870acdc,17,46),(0x4007694de7e4b9a6c5bb8,18,43),(0x3bd1c6fc5f17c311565f6,19,43),(0x10441a49018c2a5faebb8,19,46),(0x356eb4bb5bcd2d3e9bc9b0,19,55),(0x7825a1e1293b47fd7059c,20,54),(0x77bd8ef428b9ccae3d2fa,20,59),(0x392c939aadc5d18ce22a2e,21,54),(0x5053b36042741f8fed586,22,48),(0xb75f0311cf46cf2f06cbc,22,49),(0x751ad6d535f0bf0f6bd2e,22,54),(0x25db07d43327cd8f23aa02,22,55),(0x5f4b3bbb8e51a6bff7db8,23,43),(0x48693f967ea5a8dc1637e0,24,36),(0x393a5d67441645d4df78a,24,43),(0x7063e0d5b7314fa184b3e0,24,47),(0xb8d55557201c7df322086,25,45),(0x5da56a4a9b490592d07f8a,25,55),(0x209102f1bf495793ce0ec,26,51),(0x58ace01926b5e3434dc4aa,26,55),(0x4668c145623d80e8b7ab6,27,43),(0x5b9414af48d1b46c1ca2fc,28,29),(0x24b9ef2e0ce1aec0cd8404,28,44),(0x2e071b91311b5942a178da,28,46),(0x1fd9ae96618d08dfd3f03a,28,56),(0x79766ad1e86bc6f6ab4c6,29,43),(0x389258432f81996b892670,29,44),(0xdb8f203273d20ca59ff0a,29,59),(0x5a982f3d62c3cbd923c,31,43),(0x4179f184c5db10fd534770,31,55),(0x6733a581df5c1a7c901ce6,31,59),(0x112ea75f6964d1d9773b40c,32,36),(0x24ee87e0fa65085e989710,32,54),(0x947ef265304e4f5939c0,33,43),(0x794e069e04c49e12cb577e,33,46),(0x198f775c38806b2de20ee6,35,39),(0xc78ae20e77cc3ea72e6e,35,49),(0x6280a6bcee0a43c334bc,38,47),(0xff24bbd3be015d8b82d5,38,48),(0x117562d962a52427d752e7,38,52),(0x7b6404166b3d1494be64f,38,54),(0xde6e06aad57d999811633,38,59),(0x913857de361fff6a8824,39,43),(0x6c0c48b3c8272b60dd1e5,39,48),(0x4389dfea464d9a0321971,39,54),(0x48c12818219f2c61cd4d6,39,58),(0x23538bc4ea26fcb20392b,39,59),(0xe37c68d1e75c9971b8d51e,40,49),(0x13dbb046787db93fc2c55c,41,54),(0x7941ab5420672c3aed546,41,55),(0x3d2f9d741caec6247a89e,41,59),(0x33f5f523bb4587bb9d37,42,43),(0xb53c2bd450a66fae395e7,42,46),(0xbff3fd8078d60f1de49f,42,54),(0x472f8000446044f2a4461,42,55),(0xb8a2c804b4ec9b4332d3,43,43),(0x95b7347545802824814d,43,53),(0xa9a379b6ffb1f97a4a2178,52,53),(0xbab1ce5705ff6af114e828,52,58),(0x809fd6875d2f89434c3f83,53,57),(0x17ff0cc4048835dd6fb071,55,56),(0xd756c7e7b0438b7d969111,56,59)]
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
theorem conclusion : AffineWireTree.Solves t2397 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2397

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve2397 : AffineWireTree.Solves t2397 goal := N2397.conclusion
theorem solve2396 : AffineWireTree.Solves t2396 goal := N2396.conclusion
theorem solve2395 : AffineWireTree.Solves t2395 goal := N2395.conclusion
theorem solve2394 : AffineWireTree.Solves t2394 goal := N2394.conclusion
theorem solve2393 : AffineWireTree.Solves t2393 goal := AffineWireTree.combine t2393 l2393 goal solve2394 solve2395
theorem solve2392 : AffineWireTree.Solves t2392 goal := AffineWireTree.combine t2392 l2392 goal solve2393 solve2396
theorem solve2391 : AffineWireTree.Solves t2391 goal := N2391.conclusion
theorem solve2390 : AffineWireTree.Solves t2390 goal := AffineWireTree.combine t2390 l2390 goal solve2391 solve2392
theorem solve2389 : AffineWireTree.Solves t2389 goal := AffineWireTree.combine t2389 l2389 goal solve2390 solve2397
theorem solve2388 : AffineWireTree.Solves t2388 goal := N2388.conclusion
theorem solve2387 : AffineWireTree.Solves t2387 goal := AffineWireTree.combine t2387 l2387 goal solve2388 solve2389
theorem solve2386 : AffineWireTree.Solves t2386 goal := N2386.conclusion
theorem solve2385 : AffineWireTree.Solves t2385 goal := N2385.conclusion
theorem solve2384 : AffineWireTree.Solves t2384 goal := AffineWireTree.combine t2384 l2384 goal solve2385 solve2386
theorem solve2383 : AffineWireTree.Solves t2383 goal := N2383.conclusion
theorem solve2382 : AffineWireTree.Solves t2382 goal := N2382.conclusion
theorem solve2381 : AffineWireTree.Solves t2381 goal := AffineWireTree.combine t2381 l2381 goal solve2382 solve2383
theorem solve2380 : AffineWireTree.Solves t2380 goal := AffineWireTree.combine t2380 l2380 goal solve2381 solve2384
theorem solve2379 : AffineWireTree.Solves t2379 goal := AffineWireTree.combine t2379 l2379 goal solve2380 solve2387
theorem solve2378 : AffineWireTree.Solves t2378 goal := N2378.conclusion
theorem solve2377 : AffineWireTree.Solves t2377 goal := N2377.conclusion
theorem solve2376 : AffineWireTree.Solves t2376 goal := N2376.conclusion
theorem solve2375 : AffineWireTree.Solves t2375 goal := AffineWireTree.combine t2375 l2375 goal solve2376 solve2377
theorem solve2374 : AffineWireTree.Solves t2374 goal := AffineWireTree.combine t2374 l2374 goal solve2375 solve2378
theorem solve2373 : AffineWireTree.Solves t2373 goal := AffineWireTree.combine t2373 l2373 goal solve2374 solve2379
theorem solve2372 : AffineWireTree.Solves t2372 goal := N2372.conclusion
theorem solve2371 : AffineWireTree.Solves t2371 goal := N2371.conclusion
theorem solve2370 : AffineWireTree.Solves t2370 goal := AffineWireTree.combine t2370 l2370 goal solve2371 solve2372
theorem solve2369 : AffineWireTree.Solves t2369 goal := AffineWireTree.combine t2369 l2369 goal solve2370 solve2373
theorem solve2368 : AffineWireTree.Solves t2368 goal := N2368.conclusion
theorem solve2367 : AffineWireTree.Solves t2367 goal := N2367.conclusion
theorem solve2366 : AffineWireTree.Solves t2366 goal := N2366.conclusion
theorem solve2365 : AffineWireTree.Solves t2365 goal := AffineWireTree.combine t2365 l2365 goal solve2366 solve2367
theorem solve2364 : AffineWireTree.Solves t2364 goal := AffineWireTree.combine t2364 l2364 goal solve2365 solve2368
theorem solve2363 : AffineWireTree.Solves t2363 goal := N2363.conclusion
theorem solve2362 : AffineWireTree.Solves t2362 goal := N2362.conclusion
theorem solve2361 : AffineWireTree.Solves t2361 goal := AffineWireTree.combine t2361 l2361 goal solve2362 solve2363
theorem solve2360 : AffineWireTree.Solves t2360 goal := AffineWireTree.combine t2360 l2360 goal solve2361 solve2364
theorem solve2359 : AffineWireTree.Solves t2359 goal := N2359.conclusion
theorem solve2358 : AffineWireTree.Solves t2358 goal := N2358.conclusion
theorem solve2357 : AffineWireTree.Solves t2357 goal := AffineWireTree.combine t2357 l2357 goal solve2358 solve2359
theorem solve2356 : AffineWireTree.Solves t2356 goal := AffineWireTree.combine t2356 l2356 goal solve2357 solve2360
theorem solve2355 : AffineWireTree.Solves t2355 goal := N2355.conclusion
theorem solve2354 : AffineWireTree.Solves t2354 goal := AffineWireTree.combine t2354 l2354 goal solve2355 solve2356
theorem solve2353 : AffineWireTree.Solves t2353 goal := AffineWireTree.combine t2353 l2353 goal solve2354 solve2369
theorem solve2352 : AffineWireTree.Solves t2352 goal := N2352.conclusion
theorem solve2351 : AffineWireTree.Solves t2351 goal := N2351.conclusion
theorem solve2350 : AffineWireTree.Solves t2350 goal := N2350.conclusion
theorem solve2349 : AffineWireTree.Solves t2349 goal := AffineWireTree.combine t2349 l2349 goal solve2350 solve2351
theorem solve2348 : AffineWireTree.Solves t2348 goal := AffineWireTree.combine t2348 l2348 goal solve2349 solve2352
theorem solve2347 : AffineWireTree.Solves t2347 goal := AffineWireTree.combine t2347 l2347 goal solve2348 solve2353
theorem solve2346 : AffineWireTree.Solves t2346 goal := N2346.conclusion
theorem solve2345 : AffineWireTree.Solves t2345 goal := N2345.conclusion
theorem solve2344 : AffineWireTree.Solves t2344 goal := N2344.conclusion
theorem solve2343 : AffineWireTree.Solves t2343 goal := AffineWireTree.combine t2343 l2343 goal solve2344 solve2345
theorem solve2342 : AffineWireTree.Solves t2342 goal := AffineWireTree.combine t2342 l2342 goal solve2343 solve2346
theorem solve2341 : AffineWireTree.Solves t2341 goal := N2341.conclusion
theorem solve2340 : AffineWireTree.Solves t2340 goal := N2340.conclusion
theorem solve2339 : AffineWireTree.Solves t2339 goal := N2339.conclusion
theorem solve2338 : AffineWireTree.Solves t2338 goal := AffineWireTree.combine t2338 l2338 goal solve2339 solve2340
theorem solve2337 : AffineWireTree.Solves t2337 goal := AffineWireTree.combine t2337 l2337 goal solve2338 solve2341
theorem solve2336 : AffineWireTree.Solves t2336 goal := AffineWireTree.combine t2336 l2336 goal solve2337 solve2342
theorem solve2335 : AffineWireTree.Solves t2335 goal := N2335.conclusion
theorem solve2334 : AffineWireTree.Solves t2334 goal := N2334.conclusion
theorem solve2333 : AffineWireTree.Solves t2333 goal := N2333.conclusion
theorem solve2332 : AffineWireTree.Solves t2332 goal := AffineWireTree.combine t2332 l2332 goal solve2333 solve2334
theorem solve2331 : AffineWireTree.Solves t2331 goal := AffineWireTree.combine t2331 l2331 goal solve2332 solve2335
theorem solve2330 : AffineWireTree.Solves t2330 goal := AffineWireTree.combine t2330 l2330 goal solve2331 solve2336
theorem solve2329 : AffineWireTree.Solves t2329 goal := N2329.conclusion
theorem solve2328 : AffineWireTree.Solves t2328 goal := AffineWireTree.combine t2328 l2328 goal solve2329 solve2330
theorem solve2327 : AffineWireTree.Solves t2327 goal := AffineWireTree.combine t2327 l2327 goal solve2328 solve2347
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
    have v2282 : Valid t2282 x := by
      refine push_valid 38 t2281 ⟨l2281, false⟩ x v2281 ?_
      change 0 ≤ evalLinear l2281 x
      rw [e2281]
      exact hpos 5436 (by decide)
    have e2282 : evalLinear l2282 x = signedMass w 5775 := eval_mask w 5775 l2282 (by decide +kernel)
    have v2283 : Valid t2283 x := by
      refine push_valid 38 t2282 ⟨l2282, false⟩ x v2282 ?_
      change 0 ≤ evalLinear l2282 x
      rw [e2282]
      exact hpos 5775 (by decide)
    have e2283 : evalLinear l2283 x = signedMass w 3143 := eval_mask w 3143 l2283 (by decide +kernel)
    have v2325 : Valid t2325 x := by
      refine push_valid 38 t2283 ⟨negLinear l2283, true⟩ x v2283 ?_
      change 0 < evalLinear (negLinear l2283) x
      rw [evalLinear_neg, e2283]
      exact neg_pos.mpr (hneg 3143 (by decide))
    have e2325 : evalLinear l2325 x = signedMass w 3271 := eval_mask w 3271 l2325 (by decide +kernel)
    have v2326 : Valid t2326 x := by
      refine push_valid 38 t2325 ⟨l2325, false⟩ x v2325 ?_
      change 0 ≤ evalLinear l2325 x
      rw [e2325]
      exact hpos 3271 (by decide)
    have e2326 : evalLinear l2326 x = signedMass w 7303 := eval_mask w 7303 l2326 (by decide +kernel)
    have v2327 : Valid t2327 x := by
      refine push_valid 38 t2326 ⟨l2326, false⟩ x v2326 ?_
      change 0 ≤ evalLinear l2326 x
      rw [e2326]
      exact hpos 7303 (by decide)
    exact solve2327 x (fun j => hw.nonneg _) (weights_mass w hw) v2327
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
