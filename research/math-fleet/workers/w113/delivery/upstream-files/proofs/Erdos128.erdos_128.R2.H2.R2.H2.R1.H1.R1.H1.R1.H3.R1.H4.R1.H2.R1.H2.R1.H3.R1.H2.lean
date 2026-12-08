import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
def t565 := AffineClosure.negative t1 l1
def l565 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t643 := AffineClosure.negative t565 l565
def l643 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t644 := AffineClosure.positive t643 l643
def l644 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t692 := AffineClosure.negative t644 l644
def l692 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t730 := AffineClosure.negative t692 l692
def l730 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,1,1]
def t731 := AffineClosure.positive t730 l730
def l731 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t817 := AffineClosure.negative t731 l731
def l817 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t818 := AffineClosure.positive t817 l817
def l818 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t819 := AffineClosure.positive t818 l818
def l819 : Linear 13 := ![-1,1,-1,-1,1,1,-1,1,-1,1,-1,1,1]
def t820 := AffineClosure.positive t819 l819
def l820 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t821 := AffineClosure.positive t820 l820
def l821 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t822 := AffineClosure.positive t821 l821
def t823 := AffineClosure.negative t821 l821
def l823 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t824 := AffineClosure.positive t823 l823
def t825 := AffineClosure.negative t823 l823
def t826 := AffineClosure.negative t820 l820
def l826 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t827 := AffineClosure.positive t826 l826
def l827 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t828 := AffineClosure.positive t827 l827
def t829 := AffineClosure.negative t827 l827
def t830 := AffineClosure.negative t826 l826
def l830 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,1,-1]
def t831 := AffineClosure.positive t830 l830
def t832 := AffineClosure.negative t830 l830
def l832 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,1,1]
def t833 := AffineClosure.positive t832 l832
def t834 := AffineClosure.negative t832 l832
def t835 := AffineClosure.negative t819 l819
def l835 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t836 := AffineClosure.positive t835 l835
def l836 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t837 := AffineClosure.positive t836 l836
def t838 := AffineClosure.negative t836 l836
def l838 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t839 := AffineClosure.positive t838 l838
def t840 := AffineClosure.negative t838 l838
def l840 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t841 := AffineClosure.positive t840 l840
def l841 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t842 := AffineClosure.positive t841 l841
def l842 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t843 := AffineClosure.positive t842 l842
def t844 := AffineClosure.negative t842 l842
def t845 := AffineClosure.negative t841 l841
def l845 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t846 := AffineClosure.positive t845 l845
def t847 := AffineClosure.negative t845 l845
def l847 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t848 := AffineClosure.positive t847 l847
def t849 := AffineClosure.negative t847 l847
def l849 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,1,1,-1,-1]
def t850 := AffineClosure.positive t849 l849
def t851 := AffineClosure.negative t849 l849
def l851 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,1,1]
def t852 := AffineClosure.positive t851 l851
def t853 := AffineClosure.negative t851 l851
def l853 : Linear 13 := ![-1,1,1,-1,1,1,-1,-1,1,-1,-1,1,-1]
def t854 := AffineClosure.positive t853 l853
def t855 := AffineClosure.negative t853 l853
def t856 := AffineClosure.negative t840 l840
def t857 := AffineClosure.negative t835 l835
def l857 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t858 := AffineClosure.positive t857 l857
def l858 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t859 := AffineClosure.positive t858 l858
def l859 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t860 := AffineClosure.positive t859 l859
def t861 := AffineClosure.negative t859 l859
def l861 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t862 := AffineClosure.positive t861 l861
def t863 := AffineClosure.negative t861 l861
def t864 := AffineClosure.negative t858 l858
def l864 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t865 := AffineClosure.positive t864 l864
def t866 := AffineClosure.negative t864 l864
def l866 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t867 := AffineClosure.positive t866 l866
def t868 := AffineClosure.negative t866 l866
def l868 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,1,1]
def t869 := AffineClosure.positive t868 l868
def t870 := AffineClosure.negative t868 l868
def t871 := AffineClosure.negative t857 l857
def t872 := AffineClosure.negative t818 l818
def l872 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t873 := AffineClosure.positive t872 l872
def l873 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t874 := AffineClosure.positive t873 l873
def l874 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t875 := AffineClosure.positive t874 l874
def t876 := AffineClosure.negative t874 l874
def l876 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t877 := AffineClosure.positive t876 l876
def t878 := AffineClosure.negative t876 l876
def t879 := AffineClosure.negative t873 l873
def l879 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t880 := AffineClosure.positive t879 l879
def t881 := AffineClosure.negative t879 l879
def l881 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t882 := AffineClosure.positive t881 l881
def t883 := AffineClosure.negative t881 l881
def t884 := AffineClosure.negative t872 l872
def t885 := AffineClosure.negative t817 l817
def l885 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t886 := AffineClosure.positive t885 l885
def t887 := AffineClosure.negative t885 l885
end W113Vega13.C08

namespace W113Vega13.C08.N822
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t822
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t822.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2cde7,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013102]⟩,⟨2,0x222bf,0x1001000210001,[.raw 2 0x1f7fdfd 25 0x138021937032a022902280326282101b41e281a0a1403a913]⟩,⟨2,25378,0x1001000110002,[.raw 2 0x1f7f5ff 27 0x138021937032a022902280326282101aa1f0a1e281a0a1403a915]⟩,⟨2,0x20f88,0x1001000111002,[.raw 2 0x1f7f57f 37 0x1380203041932192f192c0f2b042a012605bc241421141f01961e01a01b780e0a0d06b91b]⟩,⟨2,0x28ba1,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,97949,0x1101001011012,[.raw 2 0x177dd77 27 0x137020f38053505330531052c05270220021f021e021d021b0a17]⟩,⟨2,71684,0x1000210101100,[.raw 2 0x1ff775f 23 0x1330201290a21201d051c051b051a05140511050d6913]⟩,⟨2,21680,0x111201010001,[.raw 2 0x357ddfd 23 0x5380535053305310220061d020e0a030a110133020104]⟩,⟨2,0x1ba5b,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913013302]⟩,⟨2,44451,0x2111001010011,[.raw 2 0x357ddf5 29 0xa382d3705360a2d322c01260a2528230620161d0210020e4119013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t822.length) := [(19002,0,0),(38923,0,1),(38301,0,2),(39676,0,3),(37645,0,4),(38268,0,5),(38801,0,6),(38304,0,7),(39471,0,8),(38563,0,9),(38520,0,10),(37842,0,11),(39155,0,12),(20225,1,1),(37148,1,2),(40059,1,3),(37112,1,4),(38771,1,5),(38826,1,6),(38601,1,7),(38096,1,8),(38682,1,9),(38787,1,10),(37219,1,11),(38574,1,12),(0x236ae4,1,14),(0x17292c,1,29),(67230,1,56),(19807,2,2),(37113,2,3),(39219,2,4),(37915,2,5),(38092,2,6),(38179,2,7),(39141,2,8),(38204,2,9),(38061,2,10),(39379,2,11),(38505,2,12),(0x329719,2,53),(19983,3,3),(37957,3,4),(38208,3,5),(38522,3,6),(38071,3,7),(38485,3,8),(38283,3,9),(38261,3,10),(36811,3,11),(38679,3,12),(10617,3,43),(0x489230,3,44),(0xa8c9a,3,48),(0x2286c3,3,51),(0x155c82,3,54),(0x3535c4,3,55),(19548,4,4),(38555,4,5),(38475,4,6),(38619,4,7),(38731,4,8),(38553,4,9),(38546,4,10),(39312,4,11),(38527,4,12),(19815,5,5),(38674,5,6),(39319,5,7),(36561,5,8),(38884,5,9),(39169,5,10),(38931,5,11),(37607,5,12),(19225,6,6),(38603,6,7),(37906,6,8),(38481,6,9),(38595,6,10),(38363,6,11),(38191,6,12),(19544,7,7),(37028,7,8),(38776,7,9),(38984,7,10),(38958,7,11),(37759,7,12),(20546,8,8),(37634,8,9),(37151,8,10),(37603,8,11),(39550,8,12),(19287,9,9),(38687,9,10),(38612,9,11),(38062,9,12),(57068,9,14),(0x3d393,9,17),(0x1e7b65,9,35),(0x2470a9,9,45),(55991,9,52),(24014,9,53),(19464,10,10),(38708,10,11),(37862,10,12),(20000,11,11),(37806,11,12),(0x20a02,11,54),(19461,12,12),(0x8f066,13,56),(0x7809b,14,44),(0x619d9,14,52),(0x51cfc,14,54),(42152,17,52),(17608,17,54),(49660,19,56),(0x46045,20,56),(36404,24,55),(0x1b2ee,25,56),(17724,26,29),(0x86862,26,56),(0x7d04f,27,29),(34045,27,32),(15277,27,38),(1907,27,53),(1935,29,31),(0x110227,29,35),(23064,29,43),(0x90b9c,29,44),(0x2742b,29,47),(0xc453b,29,51),(71955,29,54),(0x8cb79,29,55),(0x1ffce,29,56),(0x6dfa8,30,52),(0x3ee1e,30,54),(0x50b4f,30,55),(15984,31,44),(0x3972d,31,53),(0x28714,31,54),(914,32,43),(0x24015,32,54),(0x5f9ad,32,55),(47994,35,53),(0x90fab,36,56),(4818,38,43),(4730,43,53),(70068,43,55),(70332,43,56),(0x389c3,44,44),(0x17f2e4,44,49),(0x134e4a,44,51),(60943,44,53),(49723,45,52),(67457,45,55),(0x115734,47,53),(0x22bc6,48,49),(0xf6a81,48,51),(10568,48,56),(0x1ca1d,50,51),(0x7f348,51,52),(0x1efc9b,51,54),(0x48d44,51,55),(4683,53,53),(0x1d79c,53,55),(0x7e74b,54,55),(0x9bb99,54,56),(0x3958a,55,55),(0x4b9f5,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(59287,![3,-3,-4,2,-1,-2,-4,2,0,-2,1,4,0]),(410,![9,40,-38,32,-17,24,10,14,-38,9,16,-22,-11]),(139,![24,19,-10,28,-10,-28,-4,-24,40,-12,-18,-36,21]),(0x1b37f,![4,1,1,-4,-2,-2,-1,-1,-2,-2,4,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t822 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N822

namespace W113Vega13.C08.N824
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t824
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t824.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xf0c08a40efa5ecd62a8,0x1000100121100,[.raw 2 0x1fdf75f 31 0x13002323819363235053419310f2c012b5a23201d0416020e140928034b1b]⟩,⟨2,0x11720b33d741796d7d44,0x2010010000111,[.raw 2 0x3df7fd5 29 0x12c02283914370f35192d0f250a230a1e041d021c02120c1132095f19]⟩,⟨2,0x1634ad5973303eacbb38,0x1001010121100,[.raw 2 0x1f7775f 17 0x134020539052c0220021f041d02190a0d]⟩,⟨2,0x4d405117ec9f1ec42d6,0x2100101111000,[.raw 2 0x37dd57f 10 0x139020604012c020904]⟩,⟨2,0x4054b570e3c6eba18c,0x2101101111000,[.raw 2 0x375d57f 29 0x283914370f35192d0f250a230a1e041d021c02120c1132095f19012c02]⟩,⟨2,0xc25a9bac1e5e8b41588,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x135022204013802]⟩,⟨2,0x5ce8e939ec48b189be2,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x17e0b6b2b9a38ef32f4,0x2100100111000,[.raw 2 0x37df57f 10 0x13902012c0209020606]⟩,⟨2,0x4e592c86fafa844b862,0x1001200110001,[.raw 2 0x1f7f5fd 34 0x1963903903302932e7d2c062b012a01fa2201aa1d0a180a1603f40903a917013802]⟩,⟨2,0xb3e8abc6098d1a27ea2,0x1000210101100,[.raw 2 0x1ff775f 26 0x13302012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x68adbdb075ad42e8e8,0x110201010011,[.raw 2 0x35fddf5 19 0x539052c0220021f041d02190a0d0133020904]⟩,⟨2,0x8d2356cc01ec13709a0,0x111021010011,[.raw 2 0x357ddf5 31 0x323819363235053419310f2c012b5a23201d0416020e140928034b1b013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t824.length) := [(0x538787df2c3ca4662ff2,1,45),(0x1729c1ca47e822744e0,2,32),(0x1ee24a6160f68552c568,3,22),(0x278e29470063f8836a8,3,25),(0x6d041b79c025a3b34734,3,31),(0x12df870ff96337415c6,3,40),(0xe6f61938b228ddfc216,3,41),(0xbfc512ef7a19b94c600,3,43),(0x97fca1eb9b751276e554,9,24),(0x959090ea545e809144a0,9,25),(0x5bfd619118b7af098244,9,30),(0x379e89af385ce9b0293e,9,39),(0xc84ccf6c5424e0e7a40,9,43),(0x328de866ed812c0da732,13,35),(0x1ff770f075e82cd4adc,14,32),(0x1020a3d2750093d2533e,14,52),(0x17af85b56272f8bf47ce,14,53),(0xa98999504a3ea4c63e6,14,55),(0x438388f4e129bb567f0,17,17),(0x24d2a8cd3c5c79438ee,17,48),(0x19655b525d711e18561e,17,55),(0x7327729e2458cda81a6,18,55),(0x5c629130c861a4f7dbc,20,22),(0x53c366d3860af7d0b0,20,29),(0x6776a33cb6526a404b2,20,35),(0xddde7fd997797a238,22,29),(0x3735b576676fac976de8,22,44),(0xe48a93005096661a1c6,22,53),(0x1255132d968472dc834c,22,57),(0x4e8d45acdf594cc9966a,24,35),(0x33687ba73751c1539b76,24,51),(0xe1ab94ea1d452b3cb94,25,29),(0x3330eb0cc02b5be663a4,25,35),(0x268ca98639ad4285b68,25,45),(0x292f4f59dfde7ff5c1ae,25,51),(0xb6997b3ceb444cfb2a,25,54),(0x8ca34ff1b996395acd0,25,55),(0x6f85d9b0ff68bbe191c,25,57),(0x905ea7c06c47af539de,27,45),(0x184158906596f0287b8c,27,53),(0x293463d97a636c124f96,27,57),(0x2712e03f9f3c2f111b48,29,29),(0xb48c52d99c69b0d4660,29,35),(0x318d7891742ff00fb92,29,37),(0xe5c25c2b5c38fdcdb2,29,40),(0x1ab880513512f4ceb568,29,51),(0x17618b2d001d9a276ad0,30,51),(0x1b60201d86b2465bf3d2,30,55),(0x79b5657edf4ac1d6e58,31,57),(0x7dde9110bb835c5f4eae,33,35),(0x8536e416d172b5b7dea,35,38),(0x926fed38c82f93501f4,35,41),(0x2af4935b0f998cb57c7b,35,47),(0x2bd9d0cb6586e6a80f3d,35,54),(0x436330627b2fd010446,35,56),(0x8cd89bbb09f1dcdd3,38,43),(0x69537f0b7ad9d7f0951,38,51),(0xaca6debd6690410e6a,38,55),(0xe1c9f2cafbe0473f55,40,53),(0x10c23aebb0caf0fdab0,40,54),(0x6804784352491cb5b4,40,57),(0x36ae20f4a205d4734b7,43,44),(0x47082f493d0de3820d7,43,45),(0x51f7a33970bdf5f20e4,43,53),(0x8eaab192bf427208870,43,57),(0x758e97fe9f4d087da75,44,44),(0x198b6ceadb8bc6b11294,44,52),(0x103793ca2d22a8c0b48d,45,51),(0x7494d0e6ca553e9c9d1,46,54),(0x3acf1d8fe0f137eef66d,48,48),(0x2d5207186e0d39284ada,51,54),(0x4061fe1b9a013f7b142a,51,56),(0x4f57d3547c02b76d08d,52,52),(0x19b70ae2cffc4e713f8a,53,53),(0xe17244ba8ac125fc8cc,53,54),(0x210f7a20f957b84243d2,53,55),(0x584dbc6ab7cfb33e604,54,54),(0x15fb88a702115a093824,54,57),(0xdc4e7d83a788ffc3995,55,55),(0x580c37466683a3b2aa79,55,57)]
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
theorem conclusion : AffineWireTree.Solves t824 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N824

namespace W113Vega13.C08.N825
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t825
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t825.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xbf28d94402ac5874e52,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020139020b04]⟩,⟨2,0x51b55ce81256ae4ea3a,0x1000100121100,[.raw 2 0x1fdf75f 27 0x1300219391938193614351431012b2823101d021c0a0d28034617]⟩,⟨2,0x2dceeb5e5b2583a2bbc,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013102]⟩,⟨2,0x1fb072cef53d25a6540,0x1101001011012,[.raw 2 0x177dd77 31 0x137027d3902de3302933101962e7d2c062b012a192701c823018c1d029315]⟩,⟨2,0xbc4530fa42a72a952b8,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x674b816e0c5a162b920,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x135022204013802]⟩,⟨2,0x918908d6c462606157c,0x1000210101100,[.raw 2 0x1ff775f 26 0x13302012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0xcd7a212ebad031f68c,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x7d74d502d10c5c577c,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x285288491b7ab70ac28,0x1001002110001,[.raw 2 0x1f7f5fd 6 0x12e02013802]⟩,⟨2,0x2d36eca1071e0b8ecac,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013302]⟩,⟨2,0x2ad262a0b10c339dc1a,0x111021010011,[.raw 2 0x357ddf5 27 0x19391938193614351431012b2823101d021c0a0d28034617013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t825.length) := [(0x37ec6b1e47003db892f0,1,9),(0x21a3fe2d3d2070825384,3,14),(0x28e50c56af3775d0a1c,3,16),(0x2f16a67aae7a339a19e8,3,22),(0x304d2dabb684bfd6cc4c,3,31),(0x2bf3a5ea09d869b3d58,3,40),(0x410677ae0a4e3e14858,3,41),(0xd0ce17dcf6742cd8f6,3,42),(0x4a4b6982524c0420bce,3,43),(0x38de642ad60fbf638dc8,3,44),(0xce0df93330e213f14a8,9,20),(0xcfd6157ec2e3fe022d0,9,25),(0x1a081af7752497ae8e8,9,26),(0x247b95109d1c350eeb54,9,30),(0x13f7e89dc5824d5ee8dc,9,39),(0x3464dd0cabe950c269ac,9,57),(0x2939aed759e8fec8e324,16,35),(0x6674b98e031b0ebc94,17,17),(0x12d35838e81d75a84f0c,17,29),(0xcf80097fb67ed029a16,17,55),(0xa3d63a8dcc9a46c7be2,18,54),(0x1671238a6b05897736b4,20,35),(0x6eddb0ff72b2a02653a,22,54),(0x108f3002546789de78a,24,45),(0x1c5d02135ca3d6b9834e,24,51),(0xbbaa1efc392881d7db6,24,55),(0x33bcee899d5d81810b48,25,35),(0x739124966ade90b273e,25,51),(0xfa2caec60e11a6a9760,26,51),(0x73a7a24fd68b938f824,27,29),(0x4676f355f2e1b773f7c,27,55),(0x2c530755be2b13d5bf0,28,29),(0x69e4d499550d91a6544,28,51),(0x9c744e4bdaef78f850,29,29),(0xe67dfbf9aac39acff7c,29,30),(0x192634de6cdf4ea02ac,29,32),(0x36ec4214dac7b137af6e,29,39),(0x21c7296203cbde50ae2,29,43),(0x101c9c8bece276ef85f4,29,51),(0x50619fb053baec7d7ec,29,57),(0x95893ed054e808ad46c,30,35),(0x4ff05e734ad81b437a74,30,51),(0x181667e6880efc18e312,30,55),(0x4977d55ec4fdaf8ce1e8,33,35),(0x86325e0a5b525563622,35,38),(0xf7d9138af3d4b4e960,35,41),(0x19a7ab919db7f33354e,35,42),(0x2bd539532e33d2f8c822,35,44),(0x17375a3b6d7147a8cf0a,35,56),(0x287f23793febb2238d28,37,57),(0x58f3dc39903912c585d,38,51),(0xd794cffde96543ccc,38,55),(0x2a88d1f3066b8805ef,40,43),(0x134c4e571176ede7728,40,54),(0x5416da552f0cfa6763,42,57),(0x1e4ca75c7a203411,43,43),(0x10d50a719e3200f6f9a,43,44),(0x3d8dd8b9223435ed420,43,45),(0xf96d45109647ffc3e2,43,48),(0x5892871b0b0f76babd,43,53),(0x127435ce019a0708d27,43,54),(0x43166fa36de9e10598f8,44,44),(0x226c00e30990629db025,44,49),(0x2f6affc6262abd7a300,44,53),(0xedc3e175627afecddd6,45,48),(0x1ebd7cd8078c46d2b3b9,45,55),(0x386f63ca8eb0122accb9,45,57),(0x209302b774a7fe848784,46,54),(0x163cd0783c2546d890ad,48,48),(0x5272f04898a5e85fad5f,48,52),(0x18fe1a84ec74c007666,48,54),(0x17e5ff90d95b7ef58ccd,49,56),(0x101c9035b6d1a44fc80,51,54),(0x1c3d552490184969883,51,55),(0x5b10bc1899ac9b6be5,53,53),(0xd6ab5933d869770a992,53,55),(0xa261d19857ed3e42c24,54,54),(0x44f35dfac6dd4df5c3,54,55),(0x150d027587c0d0c170ed,55,55),(0xb748f97c733e521cf46,57,57)]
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
theorem conclusion : AffineWireTree.Solves t825 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N825

namespace W113Vega13.C08.N828
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t828
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t828.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x8405090fe22a2a3e242e0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020139020b04]⟩,⟨2,0xb84e78d2c85370f0eb1c,0x1101021010011,[.raw 2 0x177ddf5 10 0x12f020b040137020304]⟩,⟨2,0x5b2c16579c87077af3fbc,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x48cdc0777ee89dd5f3d76,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x135020131020104]⟩,⟨2,0x26c861cc1114c7d3b8348,0x1000210101100,[.raw 2 0x1ff775f 26 0x13302012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x23545890dc6f740014f7a,0x1001000111002,[.raw 2 0x1f7f57f 35 0x138021932192f192c0f2b042a012605bc241421141f01961e01a01b780e0a0d06b91b]⟩,⟨2,0x5f5f4f79c315ea35d6dd2,0x1001000211001,[.raw 2 0x1f7fd7d 23 0x138020a370536052f052c0420081e021b0413020e1913]⟩,⟨2,0xf56bfc681fd8e1bfed02,0x2111011000011,[.raw 2 0x3575ff5 8 0x139020b04013002]⟩,⟨2,0xda1b4d33e90fdc641436,0x111201010001,[.raw 2 0x357ddfd 21 0x5380535053305310220061d020e0a0f0133020104]⟩,⟨2,0xf3d6e995b38001887f32,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t828.length) := [(0x1b4e1c46a6a0d93ebbce4,1,38),(0x4ce3e8a6283e1cb7864f8,1,45),(0x114e13845b036f93fbfb28,3,13),(0x9aed89981a9321cf811fc,3,16),(0xc9c5774f522c0a21c59e0,3,30),(0xef3f41fba57776ad5246,3,40),(0x10775284a71dd107c6146,3,41),(0x306b1edc9e7855be754a6,3,43),(0x2ae5dc93ea3e189954c30,9,27),(0x1d8db6d282b2397e28cfa,9,42),(0x29804a40c9cc224584648,11,43),(0x7b736005a7a162511a094,13,35),(0x544c4b32ab547dad6478,13,43),(0x1d3d9dad680d25e13d910,14,14),(0x59017ef73b6371eb0e200,14,35),(0x1112466451334a477e9ee,14,54),(0xc62f09fbc16bf12f537c,14,57),(0x2943b724f462e4ac179e,15,54),(0xe0c68e782d1367df7a90,16,44),(0xa0d5e30d153b2ea094eae,16,54),(0x970ac3397ef4f0e76edb2,16,56),(0x1bab79db1419882bff4a4,17,17),(0x1fb4b1ed6c493f08b028c,17,25),(0x19f99e1644bcd875a0bd8,17,29),(0x2cc9477a37edd4ea7fd72,17,51),(0xfe024c9f43587b3b8860,17,54),(0x162ac40b24c9d337915f6,18,54),(0x212987401a4e8f72c6ac6,20,39),(0x875813923ec5c32a9034,20,55),(0x27f30b1c74647ab4737b8,21,29),(0x1bd358ae7da8e22a46356,21,54),(0x2ee545ac0bffa69cd8046,21,56),(0x5f245ce112ea825d7497a,22,44),(0xb20321ad16791123ec62e,24,51),(0x20f9d97fba9ef43226a86,24,55),(0x4584a6fba8033cefef83c,25,29),(0x10a4860e517a3d22b618ee,26,45),(0x46fbca818906c2615401e,26,54),(0x2d4528d373d38bd4c88f0,26,56),(0x520ea4c1ae351e0f3ad4,26,57),(0x57f61b2362122d770675c,27,29),(0xced37a3f1e2b87518628,29,29),(0x1c5be407b432f02a430e8,29,33),(0x11a86d7f6d54c4250185a,29,43),(0xfcd833f86b2eaae4336,29,47),(0x179adc470a6966854de682,29,48),(0x98628b051d1ce5b135488,29,55),(0x27c4cce19e416b3d63c5e,30,56),(0x1984ed9dbc03a3b15d028,31,32),(0x715831e9e23503fb6d8b6,31,44),(0x96e63785d504548efd150,31,48),(0x3eeca990fd3d87a028564,31,54),(0x88654576d5c558ae80a,32,43),(0x63f22a0b6bf9c9c975254,32,51),(0x86093328f1e1ed9d6d5ca,32,53),(0x30cc6e073d696fc7c745c,32,56),(0x1c8f60e579fb04cc31b54,33,56),(0x28b83091dfa12ea148226,33,57),(0x10fca7deacfb6b6df1ef4,35,38),(0x2bfd016658274f4148a6fc,35,57),(0x688e5fd99306712ed6a,38,43),(0x159f356277fd195b0628,40,44),(0xe8c4e9abc3964d2ee858,42,52),(0x4ee4b1d92c701a5c400c,42,54),(0xb5a8f2a33059b4eade67,42,56),(0x1d3ccbd688161c76488be,43,51),(0xb9bb96fddf37c97b44a,43,53),(0x10cc100e2d6695f4fb64e,43,54),(0x3c4b5b9597675cd1c59cc,43,56),(0x16bb04a4a634e341ba665,43,57),(0x150843ef44267420770f2a,44,44),(0x1b4f087b7e4ca8e438869b,44,49),(0xa72a0802139c9d12d8bb3,44,57),(0xc55f275577893ff86b069,47,53),(0x2a6f7e120840dd8e80aa87,48,51),(0x856e559c5015a31439550,48,56),(0x523913ecf2f3aa5ac4a4b,49,51),(0x37192cefb943cd1dac40f,50,51),(0x4545838cdbc6b14e5b12a,50,54),(0xe9b13c37fc8d6e54ee72b,52,57),(0x1306e4c691dee90c8f9749,53,53),(0xaa4d7bcd12792957bd3e2,55,55)]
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
theorem conclusion : AffineWireTree.Solves t828 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N828

namespace W113Vega13.C08.N829
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t829
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t829.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xaca06f26a3cf41a777bc,0x1000100121100,[.raw 2 0x1fdf75f 25 0x130020539053705360a35052c0a23021e061d020e1e030a15]⟩,⟨2,0x11048ba3fda4caa91297a,0x100100111200,[.raw 2 0x37df57f 10 0x13902012c0209020606]⟩,⟨2,0x15206b607c7d3a3fba0bc,0x100100121100,[.raw 2 0x37df75f 23 0x139020535052f052d052c05270220021d0216040d0f13]⟩,⟨2,0xf27fcc93b97df0d08446,0x1001021010001,[.raw 2 0x1f7ddfd 23 0x135020539053605310527021f021e021d021602101413]⟩,⟨2,0x9a46f4ba58ba719d36b2,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x7ffeb875b2da908e8170,0x1101021010001,[.raw 2 0x177ddfd 8 0x135020b04012702]⟩,⟨2,0x35c1d9bc8bcb0810fa08,0x1101021010011,[.raw 2 0x177ddf5 10 0x12f020b040137020304]⟩,⟨2,0x116ec5fd48b2043e5ddb0,0x1001000211001,[.raw 2 0x1f7fd7d 25 0x1380205390a370a360f2f052c012a022106200c1e021d2815]⟩,⟨2,0xceb73332989608d28c46,0x1001000111002,[.raw 2 0x1f7f57f 35 0x138021932192f192c0f2b042a012605bc241421141f01961e01a01b780e0a0d06b91b]⟩,⟨2,0x1a63a1b78aee5d8573734,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0xbe8475921854ee3b8e80,0x1000210101100,[.raw 2 0x1ff775f 26 0x13302012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x90ba467d75bb2ef0c314,0x1000210101110,[.raw 2 0x1ff7757 21 0x13302010405380535053305310220061d020e0a0f]⟩,⟨2,0x12d1d92c6ad09a554c76,0x1001011021011,[.raw 2 0x1f75f75 27 0x12f02030414390a380f370a36142c05250820081d0211020e1e15]⟩,⟨2,0xe0ddf62fa127b0509ac,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12c0209040139020604]⟩,⟨2,0x33e2defc18ebf6add008,0x1000120101100,[.raw 2 0x1fdf75f 25 0x133020539053705360a35052c0a23021e061d020e1e030a15]⟩,⟨2,0x8d3eae6d149fbfc6556,0x10120100100,[.raw 2 0x3ddf7df 10 0x13702012f020b020306]⟩,⟨2,0x64447602ada44a955bb0,0x10120101100,[.raw 2 0x3ddf75f 10 0x137020304012f020b04]⟩,⟨2,0x828bd359dbbc535a0fe2,0x110210000111,[.raw 2 0x35f7fd5 25 0x53905380537053605330a2c041f041d021b0a0b0f15012d02]⟩,⟨2,0x25d9b4bacbf754dd0316,0x110111000112,[.raw 2 0x35d5fd7 35 0x1932192f192c0f2b042a012605bc241421141f01961e01a01b780e0a0d06b91b013802]⟩,⟨2,0x3366c04a3ccb383bd320,0x110111200110,[.raw 2 0x35d5fd7 25 0x5390a370a360f2f052c012a022106200c1e021d2815013802]⟩,⟨2,0x566410542a5ca2ada00a,0x111201010001,[.raw 2 0x357ddfd 21 0x5380535053305310220061d020e0a0f0133020104]⟩,⟨2,0x23b9148299819fa57520,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t829.length) := [(0x54fd8859d4583189495e,1,38),(0x29c53a6df0c2f9338aa8,3,38),(0xc3e07a5f16e1dafc467a,3,40),(0x8eeb70889307960037c4,3,41),(0xcdcd28fbf1cbf999f09e,3,43),(0x130958b01d58f572bd878,9,32),(0xd1f5006e75fd3502c432,9,42),(0x4301d6750e8dfa2eccb0,11,43),(0x1afd2db59eeeeecd2f20c,13,31),(0x1b7fb39507f6b9c53f550,13,54),(0x35c5e3d9bd8c0837ac5c,13,57),(0x94b3763c8609630d1874,14,14),(0xfa27570c21ea87e6ecc,14,43),(0xd7feaeef739b7a8dd48,14,44),(0x6e65121f70a2f73aa2c02,16,44),(0x369e563e72543ad303c8,16,54),(0x5d5d56fd43e6aa3c21974,16,57),(0xb051094bd96cdbce66c0,17,17),(0xb400c74706d575da88be,17,47),(0x48392a10aab6734a62dd8,17,57),(0x289d9cff1fbdd1b6f074,19,52),(0xf058534f9b5424e5225c,20,20),(0x3cee6f403f3fae1419d40,20,35),(0x217524728c61231c8372a,20,39),(0x1687e2a655fc79e20584a,20,56),(0x1257a690d39b86ab4483a,21,45),(0x8e4aceaab56f2b1168a2,21,56),(0x228522b444781a347fcea,22,44),(0x94ee32d89c20f6a9b9b4,22,45),(0x1440a12f4216848ba9046,24,51),(0x8c55b00804bff387c24,24,57),(0x1974aa2703b6d6b4742e4,25,35),(0x120233a00132711911918,25,45),(0x135d9213ff3c690ab13f8,26,45),(0xee006aa655f927e2769e,26,51),(0x11e117361231f54137284,27,29),(0xb1fa68ac3ae9d1dbb9da,27,44),(0x1c893821ca281d0e983b0,27,48),(0xaff1d1f2a208b0f62ec8,29,29),(0x44800e88f2ab2827b0ec,29,30),(0x13dc9c219052397e9aff4,29,32),(0x2b1b900fd4490d6754a2,29,42),(0x3694c104b4f1d292221c,29,43),(0x1d457db981f13c3ad0966,29,55),(0x20084530de319f31fcb6,30,45),(0xaf3a23c73c1fac32ea7e,31,44),(0xbd986f5e6a61b2fc598e,31,54),(0x5149826ff2e57d7f788e,32,47),(0x35e556d59282fba8d0e2a,32,53),(0x12430a76afc9c1b86986a,33,56),(0x1990645c806c7cfdbd994,33,57),(0x22a842c7ade2849060c0,35,38),(0x1d6a180e01766b0ef381,38,47),(0xde271e7691a5c507c19,38,51),(0x377dc7b667e4398af38c,38,56),(0x3bc22426a017044bfc81,38,57),(0x3a74cb406c277a85b3cb,40,44),(0x2e2e8b4e96707a7be15e,40,53),(0x7d4ea6db61d6ccf43a05,41,56),(0xca2cc16f53e40e8cfa5,42,52),(0x59e1ab628c1cd792089b,42,53),(0x1b4168a6b957e2333344,43,44),(0x4012364d2afdbb062ed,43,51),(0x40e212410ede0b6d2086,43,53),(0x2d4c24fc6cb4dd6d9004,43,54),(0xd10fd02144e04c873a95,43,56),(0xdd0427437fc221ee07af,44,49),(0x1e5568f8fe74a98d1adfe,44,54),(0x8f5ee09996b65a0f3c6f8,47,54),(0x6d75eca0aed8a4c608558,55,55)]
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
theorem conclusion : AffineWireTree.Solves t829 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N829

namespace W113Vega13.C08.N831
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t831
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t831.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x53c1b,0x1000100121100,[.raw 2 0x1fdf75f 19 0x130020539053505270a23021f041d040d0f0f]⟩,⟨2,59894,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,29439,0x1010010000112,[.raw 2 0x1df7fd7 21 0x12c0205390a33052e0a23021f061d02120a030a11]⟩,⟨2,20912,0x1010010001112,[.raw 2 0x1df7f57 21 0x12c02030405390f330a2e0a23021f081d0a0b0a0f]⟩,⟨2,69076,0x101101110002,[.raw 2 0x375d5ff 21 0x5390f330a2e0a23021f081d0a0b0a0f012c020304]⟩,⟨2,0x21daf,0x1000210101100,[.raw 2 0x1ff775f 26 0x13302012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,43128,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,84032,0x110210000111,[.raw 2 0x35f7fd5 19 0x5390f330a2c0a23021f081d0a0b0a0f012d02]⟩,⟨2,0x1e7e3,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1350222040138020304]⟩,⟨2,41371,0x1001002111001,[.raw 2 0x1f7f57d 8 0x12e020304013802]⟩,⟨2,45511,0x111021010011,[.raw 2 0x357ddf5 19 0x539053505270a23021f041d040d0f0f013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t831.length) := [(3075,0,0),(5551,0,1),(6667,0,2),(6452,0,3),(6797,0,4),(6359,0,5),(6434,0,6),(5442,0,7),(6432,0,8),(6412,0,9),(6370,0,10),(6386,0,11),(6851,0,12),(3675,1,1),(5951,1,2),(6365,1,3),(4744,1,4),(6403,1,5),(6622,1,6),(7232,1,7),(6402,1,8),(0x104743,1,9),(6825,1,10),(0x13b12d,1,11),(6229,1,12),(775,1,34),(0x6d9f1,1,37),(0x286ec,1,46),(1986,2,2),(6360,2,3),(5878,2,4),(5534,2,5),(6664,2,6),(8717,2,7),(5518,2,8),(7095,2,9),(5832,2,10),(7096,2,11),(6155,2,12),(3059,3,3),(6448,3,4),(6131,3,5),(6118,3,6),(6093,3,7),(6117,3,8),(6136,3,9),(6107,3,10),(6101,3,11),(6112,3,12),(0x122f54,3,13),(21542,3,14),(0x116f17,3,16),(0x59d26,3,21),(0x48376,3,22),(0x3009d,3,26),(0x25421,3,27),(0x13f79a,3,29),(43718,3,33),(0x1eb8f,3,43),(3951,4,4),(6535,4,5),(5197,4,6),(5811,4,7),(6518,4,8),(5363,4,9),(5685,4,10),(7207,4,11),(6110,4,12),(3285,5,5),(6306,5,6),(6123,5,7),(6556,5,8),(6015,5,9),(6103,5,10),(7050,5,11),(5079,5,12),(2832,6,6),(7223,6,7),(6304,6,8),(4886,6,9),(6198,6,10),(5430,6,11),(6738,6,12),(1913,7,7),(6143,7,8),(7358,7,9),(7011,7,10),(4447,7,11),(7422,7,12),(3276,8,8),(5994,8,9),(6101,8,10),(7040,8,11),(5058,8,12),(2599,9,9),(6520,9,10),(5472,9,11),(6789,9,12),(0x1083f8,9,39),(0x23c3f,9,45),(0x27c3c5,9,48),(0x22538,9,56),(3331,10,10),(6274,10,11),(5764,10,12),(2305,11,11),(5726,11,12),(23878,11,43),(3691,12,12),(0xdf692,15,35),(10071,16,43),(97915,16,57),(0x65287,20,35),(64059,22,55),(0x2b2c9,24,35),(0x4e749,29,29),(0x2bc87,29,30),(0x7f548,29,35),(48974,29,43),(0xb9aa7,29,51),(0x8d5ef,29,54),(0xe16d5,29,55),(0x4efed,29,57),(64928,31,54),(0x36d0a,32,51),(0x1976a6,34,47),(0xbb989,34,56),(0xdb7c3,34,57),(5285,35,38),(31193,35,40),(47380,35,43),(0xece38,35,44),(0xf3189,35,48),(0x40d77,35,49),(0x1e05f7,35,54),(0x25f94,35,55),(0xa8afc,39,51),(573,40,43),(15306,43,45),(1379,43,51),(10251,43,54),(96445,44,44),(147,44,47),(0x30601,44,51),(0xa9340,44,53),(0x678b1,44,54),(0x97c5a,44,57),(0x5f561,45,46),(0x13735d,45,57),(0x4878f,46,54),(98353,46,56),(0x36d6d,47,51),(0x1a3f44,48,51),(0x8b47a,51,55),(0xb8385,51,56),(0x1d008d,51,57),(0x70679,53,54),(99302,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(175,![12,-6,-40,0,0,2,-12,29,2,-14,-4,9,-5]),(111,![0,6,7,0,4,-6,2,-9,-6,-21,-20,40,15]),(596,![20,-39,0,0,19,-12,8,-2,-12,-13,-26,-36,40]),(3219,![5,-9,-32,0,25,-3,40,-23,-3,36,-8,16,-12]),(1707,![6,-4,-30,0,-10,1,3,40,1,8,4,-9,-18]),(33,![7,-8,-14,0,-1,-5,40,-1,-5,-9,-27,20,13]),(482,![17,-40,-7,0,30,-1,-15,-7,-1,-7,-9,-3,-13]),(318,![15,-8,18,0,-2,-31,-10,25,-31,7,-6,-20,40]),(1109,![17,-9,-23,0,0,-20,-1,40,-20,-3,-15,34,1]),(978,![5,-10,5,0,40,-1,-13,-32,-1,-10,-21,25,-3]),(1029,![23,-25,-2,0,13,-8,-13,6,-8,-7,-6,-40,18])]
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
theorem conclusion : AffineWireTree.Solves t831 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N831

namespace W113Vega13.C08.N833
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t833
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t833.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x467b8239ed43bc9a,0x1000100121100,[.raw 2 0x1fdf75f 25 0x13002053805360a3505340531052c1423021f081d14030f15]⟩,⟨2,0x5275a52e7bfe69ee,0x1001010121100,[.raw 2 0x1f7775f 22 0x13402019639019632062b01290a213c1e781d02c50f]⟩,⟨2,0x2f167734ef1ee2f8,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0xb00d02bfec34886,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0xd6803457454572e,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x211ccfd19b5d5baa,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,0x10ff8abd91d852c0,0x1101001210011,[.raw 2 0x177ddf5 12 0x12e020b0201060137020304]⟩,⟨2,0x154f4e61a749620c,0x1000210101100,[.raw 2 0x1ff775f 23 0x1330201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x1feee4e3db5eb56c,0x1001020110001,[.raw 2 0x1f7f5fd 40 0x5d53a05bc3702de3605bc3502ac33112b012a01286e1d0a1b01961978161e140baa1b0138020304]⟩,⟨2,0x221bceda0fb8957c,0x1001020111001,[.raw 2 0x1f7f57d 10 0x13a0135012706013802]⟩,⟨2,0x215e80506f94798,0x110201010011,[.raw 2 0x35fddf5 24 0x19639019632062b01290a213c1e781d02c50f0133020904]⟩,⟨2,0x1090699834cb2e4,0x111201010001,[.raw 2 0x357ddfd 23 0x53a0537053505330220061d020e0a030a110133020104]⟩,⟨2,0x1346ba821114626a,0x111021010011,[.raw 2 0x357ddf5 25 0x53805360a3505340531052c1423021f081d14030f15013302]⟩,⟨2,0xd35898ec0311c22,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t833.length) := [(0x379631b4f2734604,1,17),(0x1efed428a82892a,1,38),(0x10e2fc775db4a98d4,1,45),(0x87a7b32f563a6084,3,14),(0x1600455bf808a3978,3,16),(0xdfafe3cb3618bd50,3,31),(0x2498cd740febe5a4,3,40),(0x1c2bc00f9198da86,3,41),(0xf93e086ec163060,3,42),(0x4f09499c3fe47ff6,3,43),(0x1a11d43ed72bfeec,9,20),(0x17938f9d87402acde,9,45),(0x59ef2b8416745dfec,9,47),(0xa051b20d664e7650,9,48),(0x2b0176f29e087b2a,9,52),(0x3e54ca61dd892d926,9,55),(0x1cac6ef37dc3f5584,9,56),(0x1c46d829f5b0f6710,13,35),(0x8ef27d6778ba8824,14,35),(0x39d8d18d15a4cfbe,16,35),(0x2c665ed3ce6e43b4,17,17),(0x87939e762a3a7df2,17,35),(0x2013fe173c6c5ea,19,35),(0xfa8259e0f1a99526,20,35),(0xc1fe9a1985ae17e,20,51),(0xea3dcbe65a1f056,20,55),(0x4cc4d1983e4c932a,22,54),(0x23f6f2a771be22d0,22,55),(0xef0b9095609d3d80,24,35),(0x6fe9da0802c37984,25,45),(0x3c4551562171b368,25,54),(0x166275accfcbeb2e,25,55),(0x8443da94f1b63450,26,45),(0xa77c70f656373ca,27,45),(0x29bec0e5a8869f5c,27,54),(0x863ec8c8f2d1e2cc,29,29),(0x144483486154ce03e,29,35),(0xc60c7d3127b948,29,40),(0xab7c0c3646a8beb0,29,51),(0xa0f26ea84c9f42fe,29,53),(0x9d03d444a22b3c28,29,54),(0x42eab5bdbc7d4d82,29,55),(0xb213093d7db1b488,29,57),(0xbd2be16450251fc8,29,58),(0x3970e815c22e283a,30,57),(0x80b8a2311502338a,31,54),(0x4a0a01c838bcba64,31,57),(0x8afa26d6a89e13c8,32,58),(0x5cb17af4a1167898,33,35),(0x3f255db8c0112c5,35,43),(0x56bdfc2a203348ce,35,48),(0xc63b8607fd5d4999,35,54),(0x32a2386961feafb,38,51),(0x13a9198136afb7f6,43,45),(0x78eb8619b38fc9d,43,55),(0x160f4aef31d54068,43,58),(0x1ffe0f5c400f33a99,44,44),(0x15d09430a6435ef71,44,52),(0x275372dea6830cf53,44,58),(0x10976ce89db1dd1c,45,46),(0xf09b7d68b607180d,45,51),(0x2f928fb826303c81,48,48),(0x2c0432cf1865834c8,51,52),(0x1131984d020ddef3,51,54),(0xe8414d1a6110ccd,51,55),(0x10ae620ef27c4f288,51,56),(0x156b0cc6ca67a2f5,52,57),(0x1122a4cbaa6e29bb4,53,53),(0x831de35e2aee75a7,53,54),(0xb3af9e766d5af222,53,55),(0xc2572186f2581f6,53,57),(0x47e96f628eaa1185,53,58),(0x7f56f7442e3e2115,54,55),(0x756156f5d80bd32,54,57),(0x21687e1b18b33312d,54,58),(0x10d512e1e448f6971,55,55),(0x2520cb2eeddf3dc4,56,57),(0xdafb75ea73ff946b,56,58)]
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
theorem conclusion : AffineWireTree.Solves t833 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N833

namespace W113Vega13.C08.N834
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t834
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t834.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,96608,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x3471f,0x1000100121100,[.raw 2 0x1fdf75f 34 0x13002503a55365a3519345531032b01c8230e1f501d02161c0e0a0d02ac0301c81b]⟩,⟨2,0x307b1,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,57315,0x1001010121100,[.raw 2 0x1f7775f 22 0x13402019639019632062b01290a213c1e781d02c50f]⟩,⟨2,28347,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1350222040138020304]⟩,⟨2,0x25368,0x1001020111001,[.raw 2 0x1f7f57d 10 0x1350222020306013802]⟩,⟨2,0x1c8db,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,80109,0x1101001210011,[.raw 2 0x177ddf5 12 0x12e020b0201060137020304]⟩,⟨2,44462,0x1000210101100,[.raw 2 0x1ff775f 23 0x1330201290a21201d051c051b051a05140511050d6913]⟩,⟨2,2250,0x110110200100,[.raw 2 0x35d7fdf 12 0x137020b04012e0203020106]⟩,⟨2,1049,0x110101020011,[.raw 2 0x35ddff5 22 0x19639019632062b01290a213c1e781d02c50f013402]⟩,⟨2,7089,0x111021010011,[.raw 2 0x357ddf5 34 0x503a55365a3519345531032b01c8230e1f501d02161c0e0a0d02ac0301c81b013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t834.length) := [(2570,0,0),(4483,0,1),(3395,0,2),(3533,0,3),(4219,0,4),(3161,0,5),(4148,0,6),(3136,0,7),(3070,0,8),(3521,0,9),(3235,0,10),(3505,0,11),(4305,0,12),(2066,1,1),(3240,1,2),(3675,1,3),(4094,1,4),(3000,1,5),(3081,1,6),(5051,1,7),(3049,1,8),(3674,1,9),(5300,1,10),(0x1dcbf8,1,11),(3004,1,12),(3324,1,38),(0x3a9c1f,1,45),(2133,2,2),(3889,2,3),(3859,2,4),(3453,2,5),(3301,2,6),(4649,2,7),(3537,2,8),(3872,2,9),(4438,2,10),(3716,2,11),(3761,2,12),(1966,3,3),(3737,3,4),(3897,3,5),(3909,3,6),(3887,3,7),(3910,3,8),(3902,3,9),(3893,3,10),(3910,3,11),(3910,3,12),(0x23fc0,3,14),(0xa363a,3,15),(71837,3,17),(0xd9719,3,18),(0x390d9,3,21),(0x8b095,3,23),(0x3e246,3,26),(0x19d1b,3,30),(0x662a9,3,33),(61609,3,42),(0x308430,3,44),(0xb19e3,3,50),(1984,4,4),(3646,4,5),(4287,4,6),(2898,4,7),(3654,4,8),(3700,4,9),(2970,4,10),(4060,4,11),(4219,4,12),(2717,5,5),(4474,5,6),(2959,5,7),(5468,5,8),(3894,5,9),(2387,5,10),(4337,5,11),(3337,5,12),(1437,6,6),(3702,6,7),(4393,6,8),(3905,6,9),(3789,6,10),(3845,6,11),(3011,6,12),(2452,7,7),(2947,7,8),(3877,7,9),(5263,7,10),(3345,7,11),(4410,7,12),(2735,8,8),(3909,8,9),(2430,8,10),(4364,8,11),(3292,8,12),(1948,9,9),(3922,9,10),(3900,9,11),(3892,9,12),(0x29a58,9,20),(58653,9,38),(0x190453,9,45),(0x2d0522,9,46),(0x1d116f,9,48),(0x96e49,9,51),(0x1780a2,9,53),(0x2007a7,9,55),(0x24007e,9,57),(0x35d7f5,9,58),(2977,10,10),(3624,10,11),(4238,10,12),(0xf8a98,10,35),(2154,11,11),(3364,11,12),(0x1769dc,11,29),(2051,12,12),(31292,13,35),(0x49fa6,17,51),(0x9cb1f,18,54),(99512,20,35),(0x73552,22,54),(34903,25,54),(0x2a5e9,26,54),(0x19179,27,29),(0x3486e,27,45),(0x3a403,27,54),(46298,27,57),(89850,29,29),(0x1c754,29,31),(0x19c37b,29,35),(3812,29,43),(50143,29,53),(0x193dc,31,54),(45595,32,35),(0xa480b,32,51),(0x1854aa,34,58),(93927,35,38),(0x1c9bb6,35,44),(0xe294e,35,48),(0x178d1b,35,52),(0x9cfbf,35,54),(0xee141,35,57),(379,38,43),(2470,40,43),(22752,40,58),(0x1bf71,43,45),(3587,43,53),(19810,43,54),(48545,43,57),(0x154529,44,44),(0x9e14a,44,55),(0x7442e,45,51),(0xd2989,45,58),(0x2b07b,46,54),(0x585da,50,54),(0x4988c,51,54),(0x83ba8,51,58),(0x41348,53,54),(56776,53,55),(0x55d2c,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(86,![1,3,34,0,30,-21,-40,-21,-21,0,21,-8,12]),(370,![30,-37,-35,0,12,-8,-31,40,-8,0,16,-16,-20]),(1216,![20,-36,-7,0,24,2,10,-27,2,0,-40,-3,25]),(832,![25,14,-40,0,-27,-4,-5,37,-4,0,21,-22,-1]),(3521,![11,2,12,0,17,-1,-40,-4,-6,0,14,-11,-11]),(309,![10,11,13,0,4,-40,-15,25,-40,0,35,-14,17]),(236,![17,3,-26,0,-10,15,-36,25,15,0,25,1,-40]),(757,![32,35,-38,0,25,-17,29,-40,-17,0,16,37,-18])]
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
theorem conclusion : AffineWireTree.Solves t834 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N834

namespace W113Vega13.C08.N837
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t837
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t837.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x25236,0x2101001010011,[.raw 2 0x377ddf5 8 0x138020133020a04]⟩,⟨2,0x33529,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13802013102]⟩,⟨2,0x3b9d9,0x1001010110002,[.raw 2 0x1f775ff 14 0x135022204013801360127020b08]⟩,⟨2,4621,0x1100010121100,[.raw 2 0x17f775f 19 0x1320205360534052d052c0527081d02190f0f]⟩,⟨2,46602,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913013302]⟩,⟨2,9993,0x2111001010011,[.raw 2 0x357ddf5 8 0x138020a04013302]⟩,⟨2,46348,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,28777,0x1000210101100,[.raw 2 0x1ff775f 23 0x1330201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x1ed47,0x2000110101100,[.raw 2 0x3fd775f 8 0x133020138020a04]⟩,⟨2,17871,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x1b95c,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t837.length) := [(1504,0,0),(3465,0,1),(5520,0,2),(4283,0,3),(4890,0,4),(5128,0,5),(5625,0,6),(4735,0,7),(5310,0,8),(5159,0,9),(4505,0,10),(5233,0,11),(4783,0,12),(2404,1,1),(5493,1,2),(4598,1,3),(3997,1,4),(5008,1,5),(5114,1,6),(4714,1,7),(4896,1,8),(0xcc7698,1,9),(4430,1,10),(5142,1,11),(4940,1,12),(1912,2,2),(5335,2,3),(4068,2,4),(4693,2,5),(4127,2,6),(5047,2,7),(4357,2,8),(4626,2,9),(5003,2,10),(4329,2,11),(4765,2,12),(1989,3,3),(5197,3,4),(4762,3,5),(4948,3,6),(4318,3,7),(4428,3,8),(4557,3,9),(4498,3,10),(4872,3,11),(4336,3,12),(0x2b553e,3,34),(0x160146,3,35),(0x1f4a08,3,44),(91882,3,53),(2405,4,4),(4776,4,5),(4839,4,6),(5011,4,7),(4978,4,8),(4753,4,9),(4685,4,10),(4889,4,11),(4923,4,12),(2197,5,5),(4329,5,6),(4570,5,7),(4284,5,8),(4017,5,9),(4780,5,10),(4841,5,11),(4816,5,12),(1701,6,6),(4558,6,7),(4343,6,8),(4546,6,9),(4932,6,10),(3826,6,11),(5378,6,12),(2147,7,7),(4428,7,8),(4521,7,9),(4770,7,10),(4770,7,11),(4512,7,12),(2371,8,8),(5372,8,9),(5170,8,10),(3955,8,11),(4170,8,12),(2565,9,9),(4470,9,10),(3964,9,11),(4579,9,12),(0x219790,9,13),(0x2a3025,9,29),(0xd6d9a,9,32),(0x168e3f,9,44),(0x337546,9,45),(0x2cd1cc,9,47),(0x44e8a,9,48),(0x2b6b30,9,52),(0x13ba28,9,56),(1473,10,10),(4388,10,11),(5392,10,12),(2181,11,11),(5382,11,12),(0x2f5fc4,11,35),(0x209afb,11,39),(0x1fdef,11,43),(0xd9e5a,11,52),(0xc4136,11,55),(1564,12,12),(0x9c9e4,13,35),(89929,20,35),(0x751c1,20,51),(0x1e7ea0,24,35),(0x1876a,27,55),(79258,29,29),(0x13ccb0,29,35),(8216,29,39),(35231,29,43),(50444,29,48),(0x3266e4,29,51),(0x74f5f,29,54),(0x1f03e2,29,56),(90066,31,49),(0x481adc,34,35),(26264,34,43),(0x29fbae,34,44),(0xbf135,34,48),(0x175f19,34,51),(0x457a9,34,52),(67760,34,53),(0x8c4ed,34,54),(0x249df0,35,47),(0x416cc5,35,51),(0x1d6cbf,35,53),(0x4e8fb1,35,56),(1954,37,43),(3314,38,43),(74319,38,56),(44939,39,40),(0x12581d,39,54),(0x79b99,39,56),(2407,40,43),(32641,43,45),(14757,43,54),(38109,43,56),(0xc0db2,44,44),(25790,44,51),(0x5c20f,44,53),(14671,44,54),(0x1b59bb,44,56),(0xd1789,47,54),(0xafae4,49,56),(0x3afd4a,51,52),(0x153e73,51,53),(0x265564,51,55),(0x1fd02,52,53),(0x2221b3,52,54),(0x84cc1,52,56),(0x2640e,53,54),(0xbb7d6,53,56),(0xc759d,54,55),(0x3d6959,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(317,![7,10,-24,12,-21,12,40,31,11,0,-29,7,-29]),(218,![40,19,-38,32,-17,-6,-32,11,-7,-3,15,-16,16]),(44353,![1,0,1,1,-1,-4,1,0,2,-2,0,2,0]),(3172,![10,-3,11,10,-7,-40,9,-3,20,-24,5,16,0]),(1347,![6,-10,-4,-7,1,-20,2,-4,33,40,2,-32,-10]),(11693,![7,8,-6,-4,6,-2,7,-6,-14,7,40,12,-39]),(97904,![2,3,-2,0,-4,0,1,2,0,0,0,-1,0]),(1347,![8,14,-10,-7,17,-11,-35,6,-13,0,16,-40,16])]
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
theorem conclusion : AffineWireTree.Solves t837 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N837

namespace W113Vega13.C08.N839
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t839
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t839.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3c9b1,0x1000100121100,[.raw 2 0x1fdf75f 25 0x13002053905370a3505320531052c0a23021e061d021b0f15]⟩,⟨2,0x464a5,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x1bbb2,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12e020104013102]⟩,⟨2,37353,0x1101001210011,[.raw 2 0x177ddf5 10 0x12e020b020106013802]⟩,⟨2,41442,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,0x20889,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,8558,0x1100010121100,[.raw 2 0x17f775f 21 0x1320205390a36052c02200a1d0419021802141411]⟩,⟨2,0x1fa76,0x1001010110002,[.raw 2 0x1f775ff 12 0x1350222040136020b020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t839.length) := [(906,0,0),(3475,0,1),(4344,0,2),(4256,0,3),(3388,0,4),(4111,0,5),(4026,0,6),(3563,0,7),(4133,0,8),(4050,0,9),(3908,0,10),(4305,0,11),(3223,0,12),(1452,1,1),(2986,1,2),(4018,1,3),(4097,1,4),(4216,1,5),(3926,1,6),(3273,1,7),(4212,1,8),(3792,1,9),(3535,1,10),(3684,1,11),(3041,1,12),(0x13cde5,1,34),(14115,1,40),(0x1f0ee,1,44),(0xe9c8f,1,55),(1157,2,2),(3638,2,3),(3867,2,4),(4153,2,5),(3695,2,6),(3780,2,7),(4163,2,8),(3683,2,9),(3814,2,10),(2678,2,11),(2499,2,12),(1572,3,3),(3797,3,4),(2923,3,5),(4147,3,6),(3324,3,7),(3149,3,8),(3883,3,9),(3500,3,10),(2730,3,11),(4031,3,12),(1544,4,4),(3428,4,5),(3646,4,6),(4232,4,7),(3505,4,8),(3623,4,9),(3806,4,10),(3851,4,11),(3402,4,12),(1512,5,5),(3365,5,6),(3919,5,7),(2901,5,8),(3453,5,9),(3493,5,10),(3735,5,11),(4478,5,12),(1921,6,6),(3556,6,7),(3394,6,8),(3155,6,9),(3194,6,10),(4115,6,11),(4148,6,12),(0x77a4b,6,57),(1293,7,7),(3820,7,8),(3769,7,9),(3315,7,10),(3367,7,11),(4043,7,12),(1445,8,8),(3464,8,9),(3539,8,10),(3754,8,11),(4518,8,12),(1624,9,9),(3604,9,10),(4097,9,11),(3993,9,12),(0x5f119,9,16),(95808,9,30),(0x1f8d5,9,32),(0x3c1b1b,9,35),(0x2321cc,9,36),(40557,9,48),(0x1530a7,9,51),(1835,10,10),(3635,10,11),(4081,10,12),(1253,11,11),(3061,11,12),(0x52a3c,11,17),(0xf3da8,11,35),(0x25587,11,43),(0x9ecf5,11,55),(1132,12,12),(26709,12,43),(0x150983,12,57),(10030,16,43),(30422,16,57),(0x1873c,17,29),(0xa13eb,17,51),(24183,17,57),(48909,18,29),(0x680f8,18,57),(99233,19,57),(0x777de,21,57),(20441,24,51),(0x2aa3f,27,29),(0x26b7a,27,37),(0x253e9,27,44),(0x11f108,27,45),(24548,28,29),(0x4b844,29,30),(44835,29,31),(7657,29,32),(0xccb7f,29,35),(36680,29,43),(0x3584e,29,46),(0x45464,29,53),(0x88399,29,54),(96397,29,55),(0x25025,30,51),(4909,31,57),(0x959d3,32,51),(0x44f9d,32,54),(0x1c422,33,57),(0x341f51,34,35),(6186,34,43),(0x1d4342,34,44),(88547,34,48),(73169,35,38),(28747,35,40),(0x1e7100,35,44),(0x167e87,35,48),(0x203581,35,53),(49666,35,55),(0x1553ef,36,57),(12258,37,43),(472,40,43),(0x217c7,43,45),(4953,43,46),(36214,43,51),(0x51e69,44,44),(0x15f179,44,54),(0x8e4ff,44,55),(0xd7dc3,45,57),(0x53a29,46,55),(0x5d21e,48,54),(0x52488,50,54),(0xcf1f6,51,56),(0x8b025,53,54),(0x31c83,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(371,![19,-12,-6,5,25,7,2,-40,7,-12,-33,5,21]),(0x1b977,![1,-1,-2,0,-1,0,4,0,1,0,-3,0,1]),(2653,![40,11,-17,-9,-18,-17,-14,36,-14,-10,2,-2,2]),(741,![7,7,6,40,4,-24,11,-8,-6,-6,6,-9,3]),(1547,![2,-9,12,-8,-10,5,1,-3,-1,-6,1,-40,4]),(1933,![10,-1,-10,4,5,-6,-40,25,-6,-18,32,-1,-23]),(743,![15,27,38,-31,1,-37,-18,0,-37,-3,2,-2,40]),(1351,![2,8,16,-23,-10,-18,-40,28,-18,7,39,-9,-3]),(438,![40,22,-5,16,0,-10,-13,-5,-10,-28,-8,-2,8]),(767,![18,-1,-20,-24,6,2,9,-9,2,10,1,-40,-14])]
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
theorem conclusion : AffineWireTree.Solves t839 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N839

namespace W113Vega13.C08.N843
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t843
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t843.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4e5b674a04e,0x1101021010011,[.raw 2 0x177ddf5 8 0x12f020b04013802]⟩,⟨2,0x8a63a22cac0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002013c020b04]⟩,⟨2,0x1d5673d74f4,0x1101001210011,[.raw 2 0x177ddf5 23 0xa3b0532052c2823041d02190a130211020e2813013802]⟩,⟨2,0x7022d6e9ca0,0x1000010121100,[.raw 2 0x1ff775f 26 0x13a02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x5eef0844380,0x1000210101100,[.raw 2 0x1ff775f 26 0x13302012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x4f17dadfd8e,0x1101201010011,[.raw 2 0x177ddf5 23 0xa3b14330532052f052c0c1d04130211020e1913013802]⟩,⟨2,0x286e3f93960,0x110110201100,[.raw 2 0x35d7f5f 8 0x13102012e020104]⟩,⟨2,0xeae208a5c0,0x111001012011,[.raw 2 0x357ddf5 6 0x13702013302]⟩,⟨2,0x708e7e750d0,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x413ba44abb2,0x1001010110002,[.raw 2 0x1f775ff 12 0x135022204013b0139012706]⟩,⟨2,0x58e06ec60e,0x1001010111002,[.raw 2 0x1f7757f 14 0x13b013801350222080139020104]⟩,⟨2,0x10e67bfc450,0x2111011000011,[.raw 2 0x3575ff5 8 0x13c020b04013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t843.length) := [(0x8666d03d6a40,1,9),(0x466c38525270,1,29),(0x7891065d81c,1,37),(0x314946c420,1,40),(0x4060dc528ec4,1,45),(0x8310675ba39c,1,57),(0x32dc52be210,9,20),(0x25c3a2b99e30,9,21),(0x146114ff85f0,9,25),(0x1a5d9d06c1f0,9,29),(0x13bbaf9eb0a0,9,30),(0x9f10245d0100,9,45),(0x286bb7df04d0,9,48),(0x1ac3191fd2d0,11,31),(0xb85290b5400,13,35),(0x7bcc4371684,13,59),(0x21455ef8d08,14,54),(0x24d6e871d5c,16,55),(0x78043528846,16,59),(0xa2a5449fe70,19,51),(0x17627e3972e8,19,59),(0x1d669d6d490,20,35),(0x23760ac9237e,20,51),(0x2519d99bfd8,20,54),(0xda954e728d0,24,35),(0x14cca20d3c10,24,51),(0x209e10af7c0,24,54),(0x2f12dd5cebc0,25,35),(0x1e2f0c153dd6,25,51),(0x118681b9cee0,25,59),(0x193cd737666c,26,59),(0x9339003f30,26,60),(0x24e729fb97a0,27,35),(0x2519d99bfd8,27,57),(0x2e9ed70bed80,29,29),(0x1070744fac0,29,30),(0x88c081334ad0,29,35),(0x4a727705af8,29,39),(0x62ac2cb73ce4,29,51),(0xf22e30fd268,29,54),(0x206fb2029a8,29,59),(0x344387b12d90,30,35),(0x273793502aca,30,51),(0x6444ecc793a,30,59),(0x9a9e2d41300,31,35),(0xdbc2679d57a,32,51),(0x2c3804de59a,32,59),(0x1fdc43213b0,33,35),(0xa30b920429a,33,51),(0xc8e00a6d390,33,59),(0x7e5886ad34c0,34,34),(0x68e7f48a7a10,34,44),(0x3f2c43569a60,34,48),(0x6f81983ba4f0,34,58),(0x16db4004648,35,38),(0x3fe93119508,35,41),(0x104510f4014,37,43),(0x8a2fc580,38,43),(0x6c010436f8,38,54),(0x1fe3512edde,39,57),(0x29f59dd28d92,39,60),(0x1604734280,40,43),(0x22e9af6a62,41,51),(0x87ea0688f6,41,59),(0x12711cd55a6,42,59),(0x2f9d81a00fc,43,45),(0x1644656f252,43,51),(0xe106c5c618,43,57),(0x38cc9e2a14,43,60),(0x111947b7fdd8,44,44),(0x1be3f998fd20,44,55),(0x2cca32886318,44,60),(0x6973b241f93,48,51),(0x15c4f8966077,49,55),(0x12ff2c6e713c,49,56),(0x23c751769530,52,60),(0x26265a56a891,55,55),(0x3f6e85a8e7f,56,60),(0x15763d9c4258,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t843 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N843

namespace W113Vega13.C08.N844
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t844
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t844.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x10801116d70db231d5c94,0x1000210101100,[.raw 2 0x1ff775f 26 0x13302012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x116cb39b13a4f3a87e58e,0x100100121100,[.raw 2 0x37df75f 32 0x13c0214381437193614352d2f142d282c012b1220081d12191c142e0d019b1b]⟩,⟨2,0x312b227a80b5a5e3422c,0x1101021010011,[.raw 2 0x177ddf5 8 0x12f020b04013802]⟩,⟨2,0x1434b96143ab9b5025788,0x1000110201100,[.raw 2 0x1fd7f5f 19 0x133021937012a012978230a20181d0a1a550f]⟩,⟨2,0x1c8af017f55ec361e218,0x10120101100,[.raw 2 0x3ddf75f 8 0x13802012f020b04]⟩,⟨2,0xc8d95198dd67167a49c,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013102]⟩,⟨2,0x5d0dff8f8ca17c389954,0x10210101100,[.raw 2 0x3df775f 25 0x13802053c0a3b1433052f052c0a1d04130211020e020d1915]⟩,⟨2,0xc5633133cd6670d7faf6,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x53687e8ea6a37eeb1cf8,0x1000010121100,[.raw 2 0x1ff775f 26 0x13a02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x17d0cc1bf0139e2d5f96,0x110120101100,[.raw 2 0x35df75f 6 0x13102012f02]⟩,⟨2,0xeafb81cc9008588c920c,0x1001010110002,[.raw 2 0x1f775ff 27 0x135022204053c0a3b0a390a36021f021e021d0216021014011915]⟩,⟨2,0x1ba2bdf8d504f3e141ba,0x101101111002,[.raw 2 0x375d57f 23 0x53c0a3b0a3805350a331423061d021b02120a13012c02]⟩,⟨2,0xca64b2b3c63f3261ff22,0x100101111200,[.raw 2 0x37dd57f 10 0x13c020604012c020904]⟩,⟨2,0x5c1c1f865306f7140992,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013302]⟩,⟨2,0x3326bfb00b9a7659c030,0x1000010111200,[.raw 2 0x1ff757f 10 0x13a0201390209020106]⟩,⟨2,0x2b48e8afea971966d388,0x1001010111200,[.raw 2 0x1f7757f 8 0x134020139020104]⟩,⟨2,0xd565315d6ef281820e58,0x1010010000112,[.raw 2 0x1df7fd7 23 0x12c02053c0a3b0a3805350a331423061d021b02120a13]⟩,⟨2,0x151484a477b5d99eb8e,0x1010010001112,[.raw 2 0x1df7f57 23 0x13b0138012c06053c05350a331423061d021b02120a0f]⟩,⟨2,0x3b1e2bd14884c03c1e78,0x1101001021011,[.raw 2 0x177df75 17 0x13b020a3a05380a330a23081d020e050d]⟩,⟨2,0x16affdff0966ab89b424,0x110101001112,[.raw 2 0x35ddf57 27 0x53c0a3b0a390a36021f021e021d02160210140119150135022204]⟩,⟨2,0x225d1aacb92b97447be0,0x2010010000111,[.raw 2 0x3df7fd5 13 0x12c02013c013b012d01250209]⟩,⟨2,0x39c426b2f5b8a7a15374,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t844.length) := [(0x320b2a3388df78376b48,3,40),(0x3ed37288a23c9e593ffdc,9,25),(0x63827343466bc2b13530,9,33),(0x3a70142d889e8a5ff27e,9,41),(0x869b43a49a94a650d220,13,35),(0x13d5264c00ef9b5542fae,13,55),(0xaaac050d1bdb4ddfd994,14,14),(0x3cbc7d99738c0d404234,14,31),(0x1802ba21da24632c93f10,14,59),(0x222fcbaca53e5d75806bc,15,59),(0x12c652cc584bf968503f4,16,53),(0x399a3650c3417ada0564,17,59),(0x2655f91e97a4091c186ce,18,59),(0x12614f18f4acb3bc25e8,19,60),(0xaf0baba31b3ebefae420,20,20),(0x1aea1065c78abef8c04d0,20,22),(0x8f3b5f5d104937d90cd0,20,29),(0xe9c34162d9e7fa4613ac,20,34),(0x2fc5daa0adb10459328c,20,46),(0x3e5ceffda2afefdf42a68,20,60),(0xc6dd534f2b6bef49cf00,22,44),(0x71f8df8291f9b81b8d5dc,24,35),(0xf9f2db4f88c0f8fa9556,24,45),(0x1e75c884e1e6855b0d360,24,54),(0x2f01c8946fc849edc3d3c,25,35),(0x3eb2d3c341f870227b778,25,45),(0xdf12b312124a5b273cf0,26,45),(0x4e17b330c558cc75ae2,26,54),(0xbc810dd456cd8d8dbb76,26,59),(0xfbfd46c600dae2d68fe8,27,35),(0x10399460b872b5adb4a5c,28,29),(0x1c4a11bdc0098d98781f0,29,29),(0x3135d42f2797664f57ccc,29,45),(0x149cfa850dcfbd2dad572,29,46),(0x1f98a403ee80d2b45525c,29,54),(0x20614df277446272b93a0,30,55),(0x20231a5e7fcb8930c3544,31,35),(0x8b51e864e3648d4895fe,32,54),(0x19db59bc034f224dc27f0,33,59),(0x3dadb3c1809912034001c,33,60),(0xcb8255ed661ea12ff352,34,43),(0x804282f047dc4d77a0f2,35,38),(0xed7fc153fd4aae63ec84,35,41),(0xa8280f6cfff11001c8a2,35,43),(0x4b22bedf9390c941ca5c2,35,47),(0x2b91d821ecde610b95bf2,37,47),(0x516718c992ac07a0489,38,47),(0x620e9d76b34dae1c7a75,38,51),(0xb8bc4a0085f41614e84,38,53),(0x1cea3286f4f55a4d14e0,38,54),(0x651008eec58f6161ca8,38,56),(0x8f917e0cbd6446dfbfe1,38,60),(0x202417a0f3be28ec161e3,39,45),(0xf69a7e6b979c6202200,40,44),(0x381979c57627947c32ba,40,53),(0x2d51713a0742b48bb06d,40,55),(0x455124ca8bdd4d8851b9,40,56),(0x3a8d3331aee616352251,41,51),(0xacb31f6e67ad82d590c,41,54),(0x559201a9d0e52e43870,41,56),(0xf746adbe4ed473e2b17,41,60),(0x1fba98ccecfe1f402255,42,54),(0x3d3e5b3a7c277e0623ae,42,60),(0x1dceb29e0c0202f2a80,43,44),(0x3ad2544bb8c1aa3b4e89,43,51),(0x21a64e42aec736e0e3f9,43,57),(0x667642ff6015a7a578e6,43,59),(0x39055e2ab3f4c233b1e67,44,49),(0x2444483badd809aef792f,45,60),(0x1ea50b8ee7c9cf535dec1,47,57)]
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
theorem conclusion : AffineWireTree.Solves t844 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N844

namespace W113Vega13.C08.N846
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t846
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t846.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1d3038206186570,0x1000100121100,[.raw 2 0x1fdf75f 12 0x13002013b0137012f020b08]⟩,⟨2,0xf5801c221c69e,0x1100100121100,[.raw 2 0x17df75f 12 0x130020b04013b0137012f06]⟩,⟨2,0x3ee5a023c0aa60,0x1001010111200,[.raw 2 0x1f7757f 8 0x134020139020104]⟩,⟨2,0x962dc84ea63a44,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x135020131020104]⟩,⟨2,0xddfebec7ad3a1e,0x1101021010011,[.raw 2 0x177ddf5 8 0x12f020b04013802]⟩,⟨2,0x1824ef5c9b8a58,0x1001010111210,[.raw 2 0x1f77577 8 0x134020104013902]⟩,⟨2,0x587640d35ee7b2,0x1001010110002,[.raw 2 0x1f775ff 14 0x135022204013901370133020108]⟩,⟨2,0xe92c29ad29890,0x1121001011011,[.raw 2 0x177dd75 8 0x137020c04013b02]⟩,⟨2,0x91553c33e7f28c,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x9cdaaf7e397452,0x111011020011,[.raw 2 0x3575ff5 12 0x13b0137012f020b08013002]⟩,⟨2,0x98496dab2f7fd6,0x1000210101100,[.raw 2 0x1ff775f 26 0x13302012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0xa8cd1816ed56c,0x1000210101110,[.raw 2 0x1ff7757 26 0x1330201044b3c4b3919351931022b022805265a1d141b029313]⟩,⟨2,0x1464f97000583b2,0x1000120101100,[.raw 2 0x1fdf75f 12 0x13302013b0137012f020b08]⟩,⟨2,0x1382bfa938b0d6e,0x1000010121100,[.raw 2 0x1ff775f 26 0x13a02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x38cb95d281d2ae,0x110120101110,[.raw 2 0x35df757 8 0x131020104013502]⟩,⟨2,0x18bbe0bb3c30da,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x1605abaed493c3a,0x1001000211001,[.raw 2 0x1f7fd7d 23 0x13c020a3b0532052c081e041d021902130211020e1413]⟩,⟨2,0x77a9dcaee57d4a,0x1001000111002,[.raw 2 0x1f7f57f 39 0x13c0201c83901af3201af2f01c82c072b052a072902de243c21461f01961e01dc1b0a1308b31b]⟩,⟨2,0x12684f04766584,0x111201010001,[.raw 2 0x357ddfd 26 0x4b3c4b3919351931022b022805265a1d141b0293130133020104]⟩,⟨2,0x7524f7f3ded54,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t846.length) := [(0xf7d87b3e724d8d0,1,17),(0x2498adfd7a1af8,1,21),(0x5e6d634bdc33c00,1,22),(0x1e67314740d578,1,38),(0x20a76d1a5ad8d2,1,42),(0x31dc9b4be8cf2,1,43),(0x1c5acc754b37100,9,20),(0xa83e042d4e21f0,9,25),(0xbeaa0f35af90e4,9,42),(0x13df118feb677396,9,46),(0x3da2118750065c2,9,59),(0x837a5210e5546aa,11,44),(0x981b13c88701060,13,35),(0x62642a3cb371224,13,55),(0x400c8c2a5aca8c,14,26),(0x13ee74a63d3fc,14,43),(0x401bae66b06ab1e,14,44),(0x5e6562899563552,14,58),(0x961463243339ac,14,59),(0x1cbb7192b8ab146,14,60),(0x7afc3fd9d3fb18,15,51),(0x2d974316bf163cc,15,60),(0x11b6dc8addb23c4,16,50),(0x42f665cc640da46,16,55),(0x1c907b02c3f7416,16,60),(0x16f38abd0f0e054,17,17),(0x356d1043e0d9e8c,17,35),(0x1392124c30e04e,17,43),(0x52d83329743736,17,48),(0xc3916e4ae20db6,17,54),(0x2da74386c1184b0,17,57),(0x13198517bf94baa,17,58),(0xf46e4a6bcd5cbc,20,35),(0x27a0002bab9d3fc,20,51),(0x253e0133fc3a130,20,59),(0x88bd17ff823176,20,60),(0xd163c04d7815d4,21,60),(0xeb9aa98123e4dc,22,44),(0xdee77546ab960e,22,51),(0x2f004b1c605fb8,22,60),(0x2b78596bfc80920,24,35),(0x36c9d3671165c6,26,44),(0x2d005b16899c2c0,26,60),(0x8fc2a63692279e,27,60),(0x21e0c187630911a,32,60),(0x1661ca02246ca30,33,60),(0x12057cd7a38fd6,35,38),(0x1cd47b99b4cfd2,35,40),(0x2f823e0aaf3cce,35,41),(0x6a5de7d10c54ca8,35,45),(0x68ed150ace5112d,39,51),(0x1f441ca4618e9a,42,60),(0x2d35e21f94064c,43,45),(0x191dc07de1fc43,43,51),(0xc2ac5f3114b116,43,60),(0x7c20adbfe63def,44,44),(0x5085212019cc675,44,50),(0x3d2156c1c4f0e8e,45,47),(0x8d239b3ad090414,45,52),(0x186f048631fa5a8,45,53),(0x4ddf4ec28b8e60b,45,55),(0x3089720fad0415d,48,54),(0x3cd5054557e9b2a,48,57),(0x240f2f1c50b0f8,49,51),(0x3874d25dfc3e5f1,50,50),(0x841a25c90b0c99d,50,51),(0x82352403a80088e,51,52),(0x1fc12e2eef84a9e,51,59),(0x38f071648ddadf4,53,53),(0xafbe8d64dec276,53,55),(0x1ffea22cc93d822,54,54),(0x199d89c79822a24,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t846 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N846

namespace W113Vega13.C08.N848
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t848.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x851735f9299ef544,0x1000210101100,[.raw 2 0x1ff775f 23 0x1330201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x6e66038d54bc81d0,0x1000100121100,[.raw 2 0x1fdf75f 12 0x13002013c01370135022208]⟩,⟨2,0x1eb263ec146ae6c6,0x1000120101100,[.raw 2 0x1fdf75f 12 0x13302013c01370135022208]⟩,⟨2,0x2ff9e83982ca9f1a,0x100100121100,[.raw 2 0x37df75f 27 0x13d02143b143719362d2f142d142c012b0a200a191414260d7317]⟩,⟨2,0xc7e7d36112a8fd92,0x100100111200,[.raw 2 0x37df57f 23 0x13d020a3605340f2f052c0220021d04150414080e2313]⟩,⟨2,0x6b08ab345f04892e,0x10120101100,[.raw 2 0x3ddf75f 8 0x13802012f020b04]⟩,⟨2,0x5f760f27c08f8c62,0x1000110201100,[.raw 2 0x1fd7f5f 19 0x133021937012a012978230a20181d0a1a550f]⟩,⟨2,0x41c76aba762adbec,0x10110200100,[.raw 2 0x3dd7fdf 14 0x13b0201370133012e020b02010a]⟩,⟨2,0x3ebd763625921fe8,0x10110200110,[.raw 2 0x3dd7fd7 14 0x13b02010401370133012e020b08]⟩,⟨2,0x11dca65aca902cfa,0x110120100100,[.raw 2 0x35df7df 12 0x13b020b0401370133012f06]⟩,⟨2,0x2f15712e31a7b9a,0x1000110120100,[.raw 2 0x1fd77df 27 0x53c0a3b0a3a0535053305320530052c041d021804131417013702]⟩,⟨2,0x3c3f34f94b43c12c,0x101101110002,[.raw 2 0x375d5ff 23 0x53d05350a331423061d021b02120a0f01370133012c06]⟩,⟨2,0x8a2fa102258bf30,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0xc89771b0d584140,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,0x226636afb1a5162c,0x100101110200,[.raw 2 0x37dd5ff 16 0x13d013c012e0601370133012c020908]⟩,⟨2,0x2173a5f953fc524c,0x100101111200,[.raw 2 0x37dd57f 10 0x13d020604012c020904]⟩,⟨2,0x7a7e83a38040f1e6,0x1010010000112,[.raw 2 0x1df7fd7 21 0x12c02053d0a37053514331423061d021b02120a11]⟩,⟨2,0x3c8a212b5583a3e2,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0xba4579f6b046dbe,0x110101021110,[.raw 2 0x35ddf57 12 0x13c01370130060135022204]⟩,⟨2,0x32fae1d216af034a,0x1001010110002,[.raw 2 0x1f775ff 14 0x135022204013901370133020108]⟩,⟨2,0x1f19fb81b84705e8,0x1001010111002,[.raw 2 0x1f7757f 14 0x137013501330222080139020104]⟩,⟨2,0x4b4158948a77529e,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x3e2ef682bfa935a6,0x111001010211,[.raw 2 0x357ddf5 21 0x53d053a053605340a23061d040e0a010a11013302]⟩,⟨2,0x3a3678e2c9c6afe,0x1001002110001,[.raw 2 0x1f7f5fd 10 0x12e02013c0137013306]⟩,⟨2,0x40974814e992dcb2,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x135022204013c0137013306]⟩,⟨2,0x1e22e4a851e4752a,0x111002011011,[.raw 2 0x357fd75 10 0x13702013c0133012e06]⟩,⟨2,0x1a19bc2d2cb1e35e,0x1001020111001,[.raw 2 0x1f7f57d 12 0x13701350133022208013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t848.length) := [(0x227466bb1759b544,1,17),(0x4fa51f8377ea35468,1,20),(0x4b814bb85636aca0,1,42),(0x35388d6dd63e0662,3,43),(0x3363e7cf29c960734,9,20),(0x101fb7d050e94f44c,9,25),(0x59e479f103abb3f08,9,29),(0x3b4d6f94f987ba1fe,9,45),(0x52c527d08408fe168,9,48),(0x2652530d7dc1971cc,13,55),(0x2a52aeeb3ac9fe3ce,13,61),(0xb75fa2585b39dcc0,14,14),(0x9e20c5781271b10a,14,44),(0x7900318f9b6a330,14,55),(0x44f549458de421e4,16,53),(0x61c22f3d1e4ec2ae,16,54),(0xdde97df3f68c732,16,55),(0xb5eed3037e3f9d74,16,61),(0xd54548fc58291838,17,54),(0x14fa36e4b0e0f7fd8,17,61),(0x14d1ea16ead0fd438,18,47),(0x1544234857473c31c,18,53),(0x2d51ad25e5e27570,18,54),(0x142d46545b80b94bc,18,61),(0x1898af3fca6f1c5a,19,54),(0x9350f3294c38e8f0,19,61),(0x1800343b200491cc,20,20),(0x40ffc21b87202120,20,22),(0x1f852f527c1c3e08,20,35),(0x2154f177303cf16bc,20,51),(0x134c6ea828396bf30,20,54),(0x18f635a844f94d528,20,61),(0x262b212122970120,21,51),(0x897264a237ae1e60c,24,35),(0xb1220c84a185c7e0,25,29),(0x1c1a10d3efad5f318,25,35),(0x2d59309d4917d9a62,25,45),(0xc401c674cf2ce216,27,45),(0x77754872114da2fc,29,29),(0x16084ab12d0a9d50c,29,35),(0x206f49c79045024ce,29,45),(0x1cd43ccee78a57c7e,29,54),(0xed51bdda5ee84712,29,55),(0x3b34d6eefc67760c2,29,59),(0x2d7b6c2752da29842,29,61),(0x19244b1f8b3653cb4,30,35),(0xe1c52ade74c4d3c4,31,55),(0xa991c341381ceb16,33,55),(0x259f262c16e405502,33,61),(0x59064dd4355268e8,34,43),(0x1b18fff66680bc4f6,35,39),(0x2faa814b9123d506,35,41),(0x52d6fa62250bf2fa6,35,47),(0x64947c2e0d8074cb,38,51),(0x13834bcead4a084b9,39,45),(0x54b8f6b4ee6a08e,40,53),(0x29c4cbbb9114c710,40,55),(0x169934c547cf5a21,42,54),(0x34c86001e7cfc552,43,51),(0x17f230f45a9afdf47,45,54),(0x3e737925c05502f3d,45,61),(0x304952bf470b2a19c,48,61),(0x2406b0ba36f99090,54,54),(0x24ef7ad4dcc3219e0,56,56),(0x100bc0e323c01d977,59,59)]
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
theorem conclusion : AffineWireTree.Solves t848 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N848

namespace W113Vega13.C08.N850
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t850
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t850.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x3fc8f12277c972bb960a4,0x1000100111200,[.raw 2 0x1fdf57f 14 0x13002013e0139012f0223020b0a]⟩,⟨2,0x3b8e69e586d9abaaef710,0x1000100121100,[.raw 2 0x1fdf75f 31 0x13002193e193c1e37193505321e31012b32230c1d021b0c190c0d280b551b]⟩,⟨2,0x3d343f6dd0d491b73d3b8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002013d020b04]⟩,⟨2,0x10b093e19d693754cc3f0,0x1100100111200,[.raw 2 0x17df57f 14 0x130020b04013e0139012f022308]⟩,⟨2,0x602beef5063753ccb4108,0x1000210101100,[.raw 2 0x1ff775f 23 0x1330201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0xabe23f5c58196a139fa0,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x352276846c76f0e71daf6,0x20110100100,[.raw 2 0x3fd77df 8 0x13b020137020c04]⟩,⟨2,0x921911d0a382f59adac7e,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0xead820aae49b98e7be52,0x1020010000111,[.raw 2 0x1ff7fd5 12 0x12c02013b0137012d020b08]⟩,⟨2,0x34c7b8f785759595f0774,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x939cae351e313ae6f44c,0x10110200110,[.raw 2 0x3dd7fd7 14 0x13b02010401370133012e020b08]⟩,⟨2,0x12ee8e59a1b1d9dffb2c8,0x110110200110,[.raw 2 0x35d7fd7 12 0x13c02220401370133012e06]⟩,⟨2,0xa63f3c7fcc7e57651842,0x1000110120100,[.raw 2 0x1fd77df 27 0x53c0a3b053505330a320a30052c041d0219021802131417013702]⟩,⟨2,0x3f8978f8193f59aa6e30,0x10120101110,[.raw 2 0x3ddf757 8 0x127020135020b04]⟩,⟨2,0x2190ddb81eeb89a8f2d4,0x1000120101110,[.raw 2 0x1fdf757 14 0x133020104013b01370135020b08]⟩,⟨2,0xd97739fcd10c7eaac25a,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x135022204013c0137013306]⟩,⟨2,0xc3b8c9f5fa090b4b50f2,0x2111011000011,[.raw 2 0x3575ff5 8 0x13d020b04013002]⟩,⟨2,0x11623557887d7caf0147e,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12e020104013102]⟩,⟨2,0x15d3d34d3a079b4cd6ba,0x1101001210011,[.raw 2 0x177ddf5 10 0x12e020b020106013802]⟩,⟨2,0x2c46dc1adb3eb57904066,0x1001002110001,[.raw 2 0x1f7f5fd 10 0x12e02013c0137013306]⟩,⟨2,0x1171ffa7235345a5ce522,0x111011020011,[.raw 2 0x3575ff5 31 0x193e193c1e37193505321e31012b32230c1d021b0c190c0d280b551b013002]⟩,⟨2,0xaf55aa4d78f5132429e6,0x110112000110,[.raw 2 0x35d7fd7 10 0x13c0201370133012e06]⟩,⟨2,0x16d9130e3a5eb3458318e,0x121101111000,[.raw 2 0x375d57f 12 0x13b0137012d020b08012c02]⟩,⟨2,0x13470ed718785591917d6,0x1001021011011,[.raw 2 0x1f7dd75 12 0x1370133012f06013b020b04]⟩,⟨2,0x1916e9b8653822ad5e3b4,0x1101021010011,[.raw 2 0x177ddf5 8 0x12f020b04013802]⟩,⟨2,0x1775e5664e85058959a26,0x1001002111001,[.raw 2 0x1f7f57d 10 0x1370133012e06013c02]⟩,⟨2,0xc5e677e5a57adf78200,0x1001020111001,[.raw 2 0x1f7f57d 12 0x13701350133022208013c02]⟩,⟨2,0x1047e92a3ff7a993fe10e,0x1001010110002,[.raw 2 0x1f775ff 14 0x135022204013901370133020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t850.length) := [(0x57a8b0ead8f1f57752570,1,20),(0x1797f1e7266feee680e64,3,43),(0x19abaaeb68f7cf52a0bf8a,13,55),(0x1181e090a7b2e31178ae8,14,55),(0xfc25db23c6de7ad3edd0,16,43),(0x38131afdc6049bf036852,16,44),(0x83d2c46724723f84d83ec,16,50),(0x63d91d12061ec8171d36,16,54),(0x145ac0271aac0af99876c,16,55),(0x8a68bebffa6227ac6a584,16,62),(0x227a686102815109ddebc,17,17),(0x73272b0c73d6ba8dd7e74,17,19),(0x3e2b643a915d940326b86,17,45),(0x972f675fbca41e0dd748,19,19),(0x13a586ec5391bbaf0b708,19,62),(0xe760647c304a42a5c3240,20,35),(0x4f8cdcda81123b88b604,20,48),(0x9fca2156c9b4c15fbbc2a,20,62),(0x649b53a1c860f70c1c1d4,21,62),(0x2891ebfb036c043e75078,22,51),(0xb4886f656003a01f64764,22,62),(0x360496897d55a6df9ff3e,25,46),(0x10a3e76df0b24446550a00,26,45),(0x349459960cbae1b59bf0c,27,45),(0x12ce0b0ffe19d76ff67f16,28,51),(0x11fd8cc6b3c5738a2d878c,29,29),(0x444b222945ab14a783030,29,30),(0xd1ff329a5b3134a08a70,29,32),(0xc3845655ab76b2b17a7a,29,43),(0x11db568c7358576863c3c8,29,51),(0x5e8af0207eed4329b4604,29,54),(0x4dc37960e9ee58c62af52,29,57),(0xe03d445125bc60b076e34,29,59),(0x1461fa564cc0124d4ae24,30,54),(0x278b8298e04c866a64884,30,62),(0x7cb6b170cffcfa3c7d89e,31,55),(0x642e8b438e179743042ae,32,48),(0x386bcca7de423c572e6d6,32,54),(0x17994d521746e29b935004,32,62),(0x11dfa58cf548e9cf2c5784,33,35),(0x48a554de144528214cc84,34,43),(0x2da44dedc171253f7e13c,35,38),(0x951c5db222c10bb726a00,35,41),(0x2cbb0e4d7e09c9a0f8b6e,35,42),(0x2129da2322868ee05a7fd,38,51),(0x3a53a3b71e2afdb6498,38,54),(0x14b2af5de40e69279608a,39,62),(0x15a9765350353c273115,40,43),(0xde199fe670539836cf0b,40,44),(0x7a96723c8ddb254f2476,40,55),(0x1d7ed1ed907850f7b4eb4,41,51),(0x17a326a0ebc6c0be69352,41,62),(0x4894701882dfbc415e89,42,51),(0x934eed7184568b61acd2,42,62),(0x36cbe9aa6a421120d6b36,43,45),(0xd10c73f5e356f6b47879,43,55),(0x6863b86b935934a364c3,43,58),(0x37ad2908968af8febca33e,44,44),(0x9eb857f211b345de06d3a,44,50),(0x22987475f9c22b64f44d9,46,47),(0x7117be8e3150793afe45b,48,48),(0x672b1d3d696a22a2a283e,50,50),(0xf26e80a53f5883b71c435,53,53),(0x1c8ae8d88c2ea2816e6cb,54,59)]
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
theorem conclusion : AffineWireTree.Solves t850 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N850

namespace W113Vega13.C08.N852
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t852
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t852.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x20cdb705a869c422f384c,0x1000100121100,[.raw 2 0x1fdf75f 14 0x13002013f013c013b0137012f0a]⟩,⟨2,0x39ab7be609ac58832ea4e,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13002013f013d013c06]⟩,⟨2,0x170554fd95d6b18ac65ea,0x1001010121100,[.raw 2 0x1f7775f 19 0x13402053e053a0537052c1424021e081d140f]⟩,⟨2,0x4db04bab8ab8b54472a6,0x1101021010011,[.raw 2 0x177ddf5 10 0x13f013c012f06013802]⟩,⟨2,0x371c4dff32cee1bd256c,0x2101101111000,[.raw 2 0x375d57f 10 0x13f013c012d06012c02]⟩,⟨2,0xc5c8c22f6d1d6932afc2,0x1001010111002,[.raw 2 0x1f7757f 12 0x13f0138012f060139020104]⟩,⟨2,0xbd9b392d05417eb679b4,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x12e02013f013c012706]⟩,⟨2,0xec386c3e513cc1b3bfe,0x1101001210001,[.raw 2 0x177ddfd 10 0x13f013c012e06012702]⟩,⟨2,0xc6399d0187b0d0c93644,0x1121001011011,[.raw 2 0x177dd75 8 0x137020c04013b02]⟩,⟨2,0x145334d6c891dfa85988a,0x1000210101100,[.raw 2 0x1ff775f 23 0x1330201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x4befc626826c6c3d9b3a,0x1000120101100,[.raw 2 0x1fdf75f 14 0x13302013f013c013b0137012f0a]⟩,⟨2,0x737b7c1bae8a4cdad7f0,0x1000120101110,[.raw 2 0x1fdf757 16 0x133020104013f013c013b013701350a]⟩,⟨2,0x967d294de0da1d2ffd92,0x110110200100,[.raw 2 0x35d7fdf 14 0x13f013c013b06012e0203020106]⟩,⟨2,0x9fa1fab36bd4df242f6,0x110121001110,[.raw 2 0x35ddf57 12 0x13c020304013f013b012f06]⟩,⟨2,0x9069c26c177c7819688,0x110101000211,[.raw 2 0x35ddff5 8 0x139020104013402]⟩,⟨2,0x166a7fa317bc752582994,0x2010010000111,[.raw 2 0x3df7fd5 10 0x12c02013f013c012d06]⟩,⟨2,0x495c2120478e5d85c11c,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13f013c012c06012d02]⟩,⟨2,0x323d72b9c5c892cb9906a,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x13f013b012f06013c020304]⟩,⟨2,0xe0485ce6e7039773078c,0x110201010011,[.raw 2 0x35fddf5 21 0x53e053a0537052c1424021e081d140f0133020904]⟩,⟨2,0x5c8cbb6a64c70286a370,0x111201010001,[.raw 2 0x357ddfd 40 0x3f43f01e13b02f73901e1360293350d2b0d28232605bc1d141c6e1b14181416109b1b0133020104]⟩,⟨2,0x5e81385ef18498b2f54a,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x12e02013c020304]⟩,⟨2,0x5ae8d3fbfbc551d0311e,0x121001011011,[.raw 2 0x377dd75 13 0x13702013b0130012c01250209]⟩,⟨2,0x99e8feb613cf647ab83e,0x111021010011,[.raw 2 0x357ddf5 14 0x13f013c013b0137012f0a013302]⟩,⟨2,0x5564c62fa8bb3fd495f6,0x110101000201,[.raw 2 0x35ddffd 8 0x139020134020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t852.length) := [(0x92577a94d68d02c1a0354,1,17),(0x4f33e038b288ec3b3918,1,42),(0x13ec08d2fed8a97a9b36c,9,24),(0x364157f28b75b05fc486,9,38),(0x92313e517e62fab86ddc,9,42),(0x125908fc635ddefe127b40,13,35),(0x37c91072bdd6598bfd1ea,13,55),(0x4f727b68545cac60bc80a,13,63),(0x1ce32604c3ab8bff39f38,14,14),(0x6ae42c49db8b0bfd86ddc,14,55),(0xd60df7f68f0ff938db9e,14,61),(0x181dd85e806a16dfb94c2,15,51),(0xc003d8b3af06e2bc1748,15,63),(0x40713f899ca66efd3c8a,16,54),(0x12dad96a5d05a5c538a64,17,17),(0x4574c4940110f3ab2ec84,17,46),(0xa12619f8b1cab9c12e78,20,22),(0x325e9a017c9f3c7ad0f58,20,35),(0x59b5da8692db5967bcb2,20,51),(0xe2a0e357a38ee9e990f0,24,29),(0x2938633cdeaf05f0b0e98,24,35),(0xaf347915bc1560951696,24,51),(0x27343f549a47813fc666a,24,59),(0x320ef4f916ee693804f26,24,63),(0x167e8edd7f24dbea1f02a,25,45),(0x13f958ac557c5382331da,25,52),(0x80c413a884a8cc3d19ebe,26,45),(0x5b9cddccb6917735dd6b6,26,51),(0x1ba6634fb7c2b93390b88,27,35),(0x17c33f0bddea15e4045e6,27,45),(0x1aca8812d62ad1c2c16dc,29,29),(0x6cc29961b78e46ce6d08,29,32),(0x3d7d6a2878736f174996,29,38),(0x7beb5c3dc80e285a1fbc,29,43),(0x7910debf0f1fe7ca67580,29,45),(0xa8f64587067cc1793960,29,46),(0x3fd5e446072604ad2f318,29,63),(0x17d6dd1fd9d0175fc9516,31,58),(0x1a4885871254f57c08c12,32,54),(0x3b561dd5e9b16301a5800,33,51),(0x40dca41350329a074e04,33,54),(0x6d0e9d8ebb0c10c038a1e,33,63),(0x13af1ca593f560fd7cfda,35,38),(0xd68044a096f65cfe8b5e,35,41),(0x240248cd34bee2890f99c,38,51),(0x806b47a8acffb057047,38,54),(0x10f7c3b5168d41086d8d,40,53),(0xa61ffe496cde314af085,40,55),(0x58da359faac6e78b349d,41,55),(0x6c6e78f9763c1fb4c674,43,45),(0x5e0c3b72863b3078b2c5,43,51),(0x5dec2c47d35bf26e009d,43,61),(0x87b64953162bee8f7270,43,63),(0xa9a77d22caf8356bad0e8,44,44),(0x1f146e7e2ba166414e8ba,44,54),(0x55a0fca9617c86d82416a,44,63),(0x34532594a14b4b1fdfaa,48,54),(0x233c59844b2d7315337fa,48,63),(0x3c443463e6d8836f8da66,50,63),(0x30d477fd1402acf1db22a,52,61),(0x97a04cc1d70b0f308dece,53,53),(0x11d2b7c07dd968133b7b1,53,59),(0x22f338932d0e005d50c51,54,54),(0x49664d312a3cca982ad94,54,60),(0x45ec7e083e3088198034,56,56),(0xf4663200e33b838fb7880,58,61),(0x1d65b7873a1d7c510f2481,58,63),(0x2afcc75e8da337b05593b,60,63)]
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
theorem conclusion : AffineWireTree.Solves t852 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N852

namespace W113Vega13.C08.N854
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t854
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t854.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xa0d929afc72464ec0,0x1000100121100,[.raw 2 0x1fdf75f 12 0x13002013b0137012f020b08]⟩,⟨2,0x1e90fbe112181c0160,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002013d020b04]⟩,⟨2,0xf3939e46cb3d9c660,0x1020110100100,[.raw 2 0x1fd77df 13 0x13b0130012c01250209013702]⟩,⟨2,0xaf561e9a2fca07050,0x20110100100,[.raw 2 0x3fd77df 8 0x13b020137020c04]⟩,⟨2,0x3bcd548007ab06e80,0x10120100100,[.raw 2 0x3ddf7df 10 0x13b02012f020b020306]⟩,⟨2,0x531adc1f9d7c792c,0x1000210101100,[.raw 2 0x1ff775f 23 0x1330201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x4b026a95d48ff3e28,0x1001210101100,[.raw 2 0x1f7775f 25 0x133020904143f143e0f37052d012b1424021f101d0a103713]⟩,⟨2,0xda697eb97363a0d1e,0x1000110201100,[.raw 2 0x1fd7f5f 23 0x1330232403237012901a023161d141c14150a0d019b11]⟩,⟨2,0x17479a9309f45fe5e,0x1000110120100,[.raw 2 0x1fd77df 38 0x3f44002f73f02de3e323b193a7d3503db334b3003a92c102b1229122602a2180ac61b013702]⟩,⟨2,0x2d1ac5cf321084318,0x1010010000112,[.raw 2 0x1df7fd7 23 0x12c0201400139023504330623021d020b020908030213]⟩,⟨2,0x77c9ba81480589ca8,0x1010010001112,[.raw 2 0x1df7f57 25 0x12c02030401400139023504330623021d020b020904030213]⟩,⟨2,0x84b98840dd63e18b0,0x110101020011,[.raw 2 0x35ddff5 23 0x143f143e0f37052d012b1424021f101d0a103713013402]⟩,⟨2,0x4af0a11db124ccb90,0x1001010110002,[.raw 2 0x1f775ff 12 0x13502220401390203020106]⟩,⟨2,0x4a785545ed6d49db8,0x1101001210011,[.raw 2 0x177ddf5 10 0x13e0209020106013802]⟩,⟨2,0x7553957cd945b21e0,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,0x16e9852c46599bdf8,0x1100001210011,[.raw 2 0x17fddf5 10 0x13e0201040138020904]⟩,⟨2,0x1fb264bb9c1218360,0x1121001011011,[.raw 2 0x177dd75 8 0x137020c04013b02]⟩,⟨2,0x4f62eef34a5940340,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x9bf3e55ceec6a2df0,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0xcc26d241ad22e62b0,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x135022204013c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t854.length) := [(0x409894092943a17bc,3,38),(0x22af7059dbcc9e16c,3,42),(0x2cec6aaba3304e2c50,9,16),(0x7e2ad6101cda25770,9,17),(0x6486478edbeaba4140,9,20),(0x22283b822a5785480,9,38),(0x4018499aeaed94bd0,9,41),(0xea8a5ddcbc39e5ace0,9,45),(0x89cd7d6808dd90b500,11,58),(0x54bd149595260082b0,13,35),(0x3f0f41975330109ce4,13,55),(0x109731081bac7c3160,14,14),(0x798a7605668c8ae90,14,63),(0xffde3a39940daec88,16,54),(0x15d67926a6cc227ce4,16,55),(0x2f65ad00be2064a638,16,64),(0x1208db17a0270a77b8,17,54),(0x1247333c6cbad05f30,18,64),(0x16cd556761f08c350,19,64),(0x5f05ccbda71f8862f0,20,35),(0x568a9f1ff66b587648,20,51),(0x1ff5888cf1e85365d8,20,54),(0x32adbd739e23cccbd0,21,51),(0xdfb49377c47f2d30,22,63),(0x1183ebe7700c0d1ef4,23,51),(0x1d7954ddbcbbeb460,24,35),(0x228dab5685f4c835d0,25,45),(0x1e6fe74bc850dba04,26,51),(0x73429cdbac5d6ba3e0,27,35),(0xd3a5614dbbefd0600,27,45),(0x264709530634b5ff10,29,29),(0x10f474c6cde796f988,29,45),(0x2942b73a22cc21bd98,29,54),(0x775eceae490897f488,29,56),(0x1d264d4579a2ce8438,29,59),(0x31bcfb82930d525528,29,64),(0x9cae6db489aa0be90,30,54),(0x99ce5d54aa355718,30,64),(0x174b1fce4e1a454c10,31,35),(0x15b3fecb9ee0f89ea,31,55),(0x8dbee6c77ce36cda80,32,51),(0xcf6540b6feebdd88,32,54),(0x3a60eb1e8fcf7c70aa,33,55),(0x888d506377c639370,34,43),(0xf64e4d387cee81994,34,56),(0x149b379425979011760,34,58),(0x21807d11878d0aeac,34,59),(0x69d08ba4f1ffe6478,35,38),(0x1274a6286c9a9ed920,35,41),(0x6a8abc68b5da4c8dd0,35,63),(0xbe2c9fec83074e0,38,51),(0x2544ed65ca8240038,40,53),(0x1affea1412e34c072,40,55),(0xda0cd9d99b531e9,41,55),(0x287f50a607e562993,42,55),(0x22d9329573341c0,42,63),(0x7a47d55fc1f8f425c,42,64),(0x325e87a066c494960,43,45),(0xb262902ae0da9bde,43,51),(0x41dddd572029fc8fd0,44,44),(0x9b6aba46c30741038,44,61),(0x7286a2a6772d8f13d0,45,53),(0x4125ac9951c1b82184,45,54),(0xe664124d3664035cd8,45,64),(0xca8aa48905ce46ecc,49,54),(0xa39140c0b97916760,49,56),(0x5d968070eceb692ea0,52,61),(0x123f3cc28127c800e8,53,62),(0x17163452a7c0cc06a2,56,56),(0x66bd4681b513e6758,57,63),(0x1885ed8803f33e0b2e,59,59),(0x145154c56d4a02fdc8,61,61)]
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
theorem conclusion : AffineWireTree.Solves t854 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N854

namespace W113Vega13.C08.N855
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t855
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t855.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1c6b0,0x1000100121100,[.raw 2 0x1fdf75f 12 0x13002013b0137012f020b08]⟩,⟨2,0x375dd,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002013d020b04]⟩,⟨2,18862,0x1000210101100,[.raw 2 0x1ff775f 23 0x1330201290a21201d051c051b051a05140511050d6913]⟩,⟨2,23591,0x1000210101110,[.raw 2 0x1ff7757 27 0x1330201041940193b1939022b01280126281d0a11320b32097d15]⟩,⟨2,14096,0x1000120101100,[.raw 2 0x1fdf75f 12 0x13302013b0137012f020b08]⟩,⟨2,21824,0x10110200100,[.raw 2 0x3dd7fdf 12 0x13b02013e02090203020108]⟩,⟨2,73898,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13802013e0209020106]⟩,⟨2,36682,0x20110100100,[.raw 2 0x3fd77df 8 0x13b020137020c04]⟩,⟨2,12663,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,57016,0x1101001210011,[.raw 2 0x177ddf5 10 0x13e0209020106013802]⟩,⟨2,11642,0x1101001211011,[.raw 2 0x177dd75 12 0x13e02090203020108013b02]⟩,⟨2,92280,0x110101020011,[.raw 2 0x35ddff5 23 0x143f143e0f37052d012b1424021f101d0a103713013402]⟩,⟨2,20470,0x111101020001,[.raw 2 0x355dffd 27 0x1940193b1939022b01280126281d0a11320b32097d15013a020104]⟩,⟨2,48746,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x135022204013c020304]⟩,⟨2,9065,0x111011020011,[.raw 2 0x3575ff5 12 0x13b0137012f020b08013002]⟩,⟨2,61987,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x12e02013c020304]⟩,⟨2,31150,0x1121001011011,[.raw 2 0x177dd75 8 0x137020c04013b02]⟩,⟨2,65646,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,57202,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t855.length) := [(780,0,0),(2610,0,1),(3226,0,2),(2541,0,3),(2019,0,4),(3232,0,5),(3548,0,6),(2197,0,7),(3238,0,8),(3631,0,9),(2549,0,10),(2965,0,11),(1832,0,12),(1391,1,1),(2666,1,2),(2551,1,3),(2203,1,4),(2562,1,5),(2128,1,6),(2765,1,7),(2566,1,8),(2485,1,9),(3357,1,10),(0x187f8e,1,11),(2196,1,12),(0x17695e,1,34),(0x6471d,1,45),(0xe3e43,1,64),(1440,2,2),(2604,2,3),(2331,2,4),(2101,2,5),(2403,2,6),(2283,2,7),(2102,2,8),(1699,2,9),(2975,2,10),(2218,2,11),(3148,2,12),(1299,3,3),(2561,3,4),(2607,3,5),(2581,3,6),(2584,3,7),(2576,3,8),(2605,3,9),(2586,3,10),(2596,3,11),(2612,3,12),(0x2f4d0,3,16),(0x8a9c7,3,17),(9076,3,38),(1508,4,4),(3234,4,5),(2280,4,6),(2580,4,7),(3219,4,8),(2966,4,9),(2466,4,10),(3236,4,11),(1645,4,12),(1126,5,5),(1789,5,6),(2747,5,7),(2260,5,8),(1722,5,9),(2473,5,10),(2514,5,11),(2953,5,12),(1204,6,6),(2981,6,7),(1752,6,8),(2080,6,9),(3037,6,10),(1935,6,11),(3239,6,12),(1555,7,7),(2721,7,8),(3648,7,9),(1990,7,10),(2605,7,11),(2609,7,12),(1126,8,8),(1739,8,9),(2527,8,10),(2513,8,11),(2972,8,12),(1254,9,9),(2068,9,10),(2004,9,11),(3715,9,12),(0xb81ca,9,34),(0x2b0273,9,45),(0xea9cb,9,62),(1256,10,10),(2227,10,11),(3135,10,12),(1469,11,11),(2899,11,12),(26169,11,30),(0x1f625,11,35),(0x198c2,11,43),(0x1325f6,11,58),(0x4a3b7,11,62),(0x4465f,11,63),(835,12,12),(0xfd762,12,35),(0x1b7b2,13,35),(0x67171,13,55),(0x465ac,14,34),(26272,14,55),(0xd2dae,16,35),(0x21ffe,16,54),(33181,16,55),(0x2ed25,17,34),(0x50f15,17,51),(0x2da48,18,55),(0x3b21f,20,51),(0x1b5ea,26,34),(25930,27,45),(0x33352,27,55),(0x63874,29,35),(0xac811,29,48),(2654,29,49),(22313,29,52),(0x50739,29,56),(0x9e817,29,58),(0x34aa4,29,60),(15432,31,48),(0x2bf0c,31,55),(0x80944,32,51),(0x19707,33,55),(0x1665bf,34,35),(0xb7432,34,44),(0xa0a53,34,52),(0x126cdc,34,54),(0x58806,35,45),(0x2431c9,35,47),(0x1f801a,35,50),(0x1040a3,35,53),(0x41e46,35,62),(0x2e088,37,55),(97474,43,45),(20276,43,64),(0xaeea2,48,51),(0x12c900,51,52),(0x1a2c57,51,58),(0x7066c,51,63),(0x616b8,52,64),(2122,55,55),(0x261dd,55,64),(0xa814f,58,64),(0x8b636,63,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(652,![11,3,-39,0,34,-2,-40,32,-2,-6,-12,0,1]),(0x2bb17,![0,2,0,0,1,0,2,-1,0,1,-4,0,3]),(878,![0,17,-1,0,14,-1,19,-8,-1,7,-40,1,29]),(0x1e22a,![3,0,2,0,-2,-4,-1,2,-4,0,1,0,4]),(676,![38,1,-31,0,27,-24,-40,23,-24,-35,-4,-15,28]),(624,![4,-6,-11,0,-1,-9,25,22,-9,40,-38,-5,26]),(45770,![0,1,1,0,-4,-2,1,2,-2,1,4,-4,0]),(63,![3,12,7,0,-39,-17,8,22,-17,9,40,-40,1]),(830,![3,-40,-13,0,10,1,16,-5,1,-5,4,-21,-16])]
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
theorem conclusion : AffineWireTree.Solves t855 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N855

namespace W113Vega13.C08.N856
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t856
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t856.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x513b8,0x1000200111100,[.raw 2 0x1fff55f 8 0x13002013a020704]⟩,⟨2,0x1f025,0x1000210101100,[.raw 2 0x1ff775f 23 0x1330201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x1f64a,0x1001010110002,[.raw 2 0x1f775ff 12 0x1350222040136020b020106]⟩,⟨2,8199,0x1101021010011,[.raw 2 0x177ddf5 8 0x12f020b04013802]⟩,⟨2,47914,0x111211000011,[.raw 2 0x3575ff5 8 0x13a020704013002]⟩,⟨2,16395,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,81447,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013102]⟩,⟨2,65585,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913013302]⟩,⟨2,13666,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13802012e020b020106]⟩,⟨2,25750,0x110110201100,[.raw 2 0x35d7f5f 8 0x13102012e020104]⟩,⟨2,46570,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,44178,0x110101000112,[.raw 2 0x35ddfd7 14 0x139020104013701350133022208]⟩,⟨2,18510,0x110101001112,[.raw 2 0x35ddf57 12 0x136020b0201060135022204]⟩,⟨2,33690,0x111001011012,[.raw 2 0x357dd77 11 0x137021933012b012a1907]⟩,⟨2,9770,0x1000110100102,[.raw 2 0x1fd77df 11 0x1933012b012a1907013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t856.length) := [(5543,0,0),(12112,0,1),(13350,0,2),(12956,0,3),(12333,0,4),(12984,0,5),(12879,0,6),(11946,0,7),(12988,0,8),(13090,0,9),(13316,0,10),(13075,0,11),(13591,0,12),(6343,1,1),(11780,1,2),(12742,1,3),(12459,1,4),(13268,1,5),(13635,1,6),(13532,1,7),(13268,1,8),(13454,1,9),(11306,1,10),(12679,1,11),(11865,1,12),(0x52d26,1,14),(0x4602d,1,47),(0xc5db8,1,53),(0x3e813e,1,58),(5221,2,2),(12536,2,3),(13111,2,4),(13221,2,5),(13753,2,6),(13732,2,7),(13243,2,8),(13200,2,9),(10664,2,10),(12487,2,11),(11757,2,12),(0x341c7b,2,35),(0x44130e,2,51),(6256,3,3),(12737,3,4),(12518,3,5),(12545,3,6),(12550,3,7),(12554,3,8),(12530,3,9),(12534,3,10),(12539,3,11),(12539,3,12),(29088,3,38),(0x18df93,3,39),(0xb3761,3,44),(0x23af7c,3,50),(0x15a9aa,3,52),(6383,4,4),(12519,4,5),(12420,4,6),(13161,4,7),(12515,4,8),(12595,4,9),(13077,4,10),(12622,4,11),(12488,4,12),(6107,5,5),(12036,5,6),(12745,5,7),(12188,5,8),(12206,5,9),(13148,5,10),(12369,5,11),(12443,5,12),(5788,6,6),(13343,6,7),(12038,6,8),(12135,6,9),(13465,6,10),(12824,6,11),(11782,6,12),(5362,7,7),(12681,7,8),(12974,7,9),(11902,7,10),(12197,7,11),(13493,7,12),(0x139481,7,35),(6083,8,8),(12182,8,9),(13154,8,10),(12391,8,11),(12415,8,12),(5944,9,9),(12858,9,10),(12767,9,11),(12251,9,12),(0x206e4,9,30),(0xd174f,9,58),(5726,10,10),(12653,10,11),(13207,10,12),(5878,11,11),(12874,11,12),(0x608b7,11,54),(6035,12,12),(69688,12,55),(0xe277d,13,35),(12571,13,43),(0x9a81f,13,51),(19111,13,54),(0x4bfe1,13,55),(0x5f48c,15,51),(68460,16,54),(47099,17,50),(17208,17,53),(0x4c51f,17,58),(0x3d90b,18,55),(0x296ee,20,35),(696,20,43),(13757,20,51),(8536,22,55),(0x25906,23,35),(55019,23,55),(0x7dee2,24,35),(97857,25,35),(24632,25,55),(0x7f9d1,26,35),(0xa22c6,27,58),(0x21ddf,30,53),(0x11f517,30,58),(68502,31,52),(0x228ea,31,55),(325,33,51),(0x42183,33,55),(0x254cf,34,54),(0xf72c1,35,39),(95686,35,41),(0x134400,35,50),(0xdb894,35,52),(590,38,43),(0x8448c,39,51),(22612,43,45),(24969,43,53),(0x272f2,43,58),(0xbdcf1,44,50),(0x63902,44,54),(0xedc23,45,48),(0x1583c4,47,52),(0x17b113,48,50),(0x74836,48,53),(0x6209d,50,50),(30246,50,53),(0x78089,51,52),(0x37841,51,56),(0x39954,52,53),(0x369202,52,58),(0x6b4a0,54,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(97,![6,-18,5,0,-8,-8,-17,-40,-8,-14,36,3,39]),(21538,![2,-2,-2,0,1,1,-4,1,1,0,1,-1,-3]),(0x25fe9,![0,1,1,0,0,0,0,-4,0,-1,0,0,4]),(90,![0,11,13,0,-3,-3,5,-40,-3,-10,1,-2,36]),(993,![1,-18,-35,0,14,14,37,-9,14,5,-40,-6,9]),(1169,![11,2,-3,0,-9,-9,7,5,-9,11,6,-40,4]),(512,![15,-3,-40,0,23,19,-38,-28,19,-31,10,-5,0]),(294,![12,-12,-40,0,3,13,16,35,13,13,-36,3,-24]),(583,![21,16,3,0,-13,-15,-20,40,-15,-31,16,6,-18])]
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
theorem conclusion : AffineWireTree.Solves t856 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N856

namespace W113Vega13.C08.N860
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t860
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t860.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2bfa0c287adb7c4b7cba6e,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013102]⟩,⟨2,0x101df85c9408d653afa9b2,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13a02013102]⟩,⟨2,0x4c0695b96401c4a7e8e3ba,0x1101001010012,[.raw 2 0x177ddf7 37 0x13a027d3903c23703903604f1311b2b07280390275a1f6e1c461b4619141701c8160a941b]⟩,⟨2,0x2e908b58249d4bcc335672,0x2101001010011,[.raw 2 0x377ddf5 32 0x13a026439193864374b361933192d7d2c03287d2707260a200a1d321002de1b]⟩,⟨2,0xc1917ec55f8c3d1ed2c9c,0x1101201010001,[.raw 2 0x177ddfd 30 0x1fa3a19397d377d361935323304280126461d281802ac0b029317012702]⟩,⟨2,0x4f0a2864de153326e2f062,0x1001010110002,[.raw 2 0x1f775ff 12 0x1350222040136020b020106]⟩,⟨2,0x2b861768b577c35b83451e,0x111201010001,[.raw 2 0x357ddfd 36 0x1fa397d377d3601fa3502de31042b0926322002fc1d28125a0e320b06b9190133020104]⟩,⟨2,0x141aab546abdacf6cbe964,0x111201011001,[.raw 2 0x357dd7d 25 0x19390536053505310126081f0e1d0a0b140323130137020104]⟩,⟨2,0x513d0b16408e2fabda58a,0x2111001010011,[.raw 2 0x357ddf5 33 0x1a53a50392338552c01260f2528233220301d12140e100c0e1e0d01f51b013302]⟩,⟨2,0x11b5ca01440a48c5430dac,0x1100010121100,[.raw 2 0x17f775f 19 0x1320205360534052d052c0527081d02190f0f]⟩,⟨2,0x66a8327159b91a2d608a8a,0x1001000211001,[.raw 2 0x1f7fd7d 15 0x1390205370532041e041d02150a0b]⟩,⟨2,0xc77d47054286bdfcb35d2,0x1001000111002,[.raw 2 0x1f7f57f 21 0x139021937012b01290a210a1f0a1e0a1b0a0e4b11]⟩,⟨2,0x227225e08dc67b3c7774a4,0x1000210101100,[.raw 2 0x1ff775f 23 0x1330201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0xfe53607f1f35d5bf5b402,0x1000210101110,[.raw 2 0x1ff7757 36 0x13302010401fa397d377d3601fa3502de31042b0926322002fc1d28125a0e320b06b919]⟩,⟨2,0x2cb5f3320c2001beba4340,0x2000110101100,[.raw 2 0x3fd775f 33 0x1330201a53a50392338552c01260f2528233220301d12140e100c0e1e0d01f51b]⟩,⟨2,0x1cbbafcfd8719108f8666,0x1000210100110,[.raw 2 0x1ff77d7 25 0x13702010419390536053505310126081f0e1d0a0b14032313]⟩,⟨2,0x85334e1113d1c1f7a4036,0x10110101102,[.raw 2 0x3dd775f 37 0x7d3903c23703903604f1311b2b07280390275a1f6e1c461b4619141701c8160a941b013a02]⟩,⟨2,0x2feaa698f2f0de5839652e,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t860.length) := [(0x11bcbbf39e77e628094370,1,38),(0x206719149ee21d05ee63e6,3,38),(0x14f2a47a7ba5bcdd7731304,9,21),(0xf6e062c64d12d9097fac2c,9,25),(0x3d98dd7cae93631633ed2,9,38),(0x9c9a83a6a2ac1ea711cbc,9,41),(0x17b14e18ee95caeb413876,13,54),(0x38f3e05969d972607a208e,13,57),(0x122b7f735ee39227a7f8c4,14,29),(0x7b9c9f65831cd7e3defe6,14,43),(0x4ca0dda019199dfbef06f0,14,44),(0x7ff9191f67f9a44b6d18e,14,56),(0x8723acee4af9c71d13a64,16,16),(0xe6cef305808c9465f2b498,16,44),(0x5404041ec8b2a832712cc8,16,49),(0x7c79a30621b03c2af7adc8,16,51),(0x1d2a0f4b3d180d20777b48,17,29),(0x845e51f2e7109e65666b56,17,52),(0x18f44b49061bf76b1468a8,19,52),(0x1b76f5143fc6d06dc11198,20,20),(0xd31bd2abdabd17261182b0,20,54),(0x3788fc820a6cb0e4e7b558,20,55),(0x8b536c4bd61d6023c10fee,20,57),(0x2690397e3a45f62a9e1cfe,21,52),(0x117907bb88720b188b9afa,21,53),(0x2a28d6c7b69490406cbb84,21,58),(0x7ff0ac4c92d5f2d5c1120a,22,44),(0x1d48cca499744e7db42b9c,22,56),(0x687ffcf95b5eab9f64c89e,23,58),(0x6e3fc7901835258d8360c,24,32),(0x4868fe4e9e29622f2bd804,24,45),(0xa1c8fcd5e59a4c8b753556,24,48),(0xc8973485ec13f747de1c74,25,35),(0x352c6536e74e0ad3971808,25,52),(0x17b14e18ee95caeb413876,25,53),(0x1b927fe93fd370c3da3474,25,58),(0x2027c6ccf3c17490eca410,26,45),(0x57c41325ffd883b8ecb1d4,26,53),(0xe93d50f43fb7878657000,26,56),(0x2e6507909da089abf16c1c,27,29),(0x4aa663bdbfa50fe89ea858,27,32),(0xd94ec057c31be4005c92a8,27,53),(0x2667b106a3aabeb6f1f0,28,29),(0x2a03030d118a6422ad050c,29,32),(0x1286287315f9aa6bd8ba02,29,42),(0x66ffb46ede97f8461c2d8,29,43),(0x5bdaad4965906866690d24,29,54),(0x386e2091d403344b39ac9c,30,30),(0x2f9c5a94fcd5fb048ef1a6,31,50),(0x341f400fb8f97c12fd1374,32,52),(0x2efc37285472c4e73efece,32,58),(0x449b1880f0178adb08ce2e,33,57),(0xfde7888b615899fb81fa94,33,58),(0x2bb2a01761239d26268120,35,38),(0x163ec29d83f2dfbb425a1a,35,41),(0xc366919e9d20a333621e9,38,39),(0x1e3168a0b74279019221b,38,43),(0xe4b243a2b63e3cb8a270d,38,52),(0x13a7cf35c9091d1a9e1ff5,38,54),(0x21e74ff95b77159073ee,38,57),(0x1e06f19de2a8e56990ddd,40,44),(0x1184b3625261e8c4d89705,41,55),(0x1947210922b4039506c8e1,41,57),(0x2ae43b56ddde5f9a095f04,42,52),(0x5e415e4c7684b2f21bafe,43,44),(0x21b2b265f9b458aef23cf7,43,49),(0x343f2c90074b26b71215f,43,50),(0x33df0ddebe3d0737156a6,43,53),(0x2617562f4507488604f78a,43,54),(0x44a983cb0256d36f166bf5,43,57),(0x110f209e9be86da4b0644d,43,58),(0x9f588e5039bbf29f7026b,44,44),(0xb7f7c78ccb1bc460a06ce2,50,50),(0x153bf1fa7404626e5af376,55,55)]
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
theorem conclusion : AffineWireTree.Solves t860 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N860

namespace W113Vega13.C08.N862
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t862
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t862.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x1a9f8fa79fb25bd3b146e,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x135020127020b04]⟩,⟨2,0x4b7778604b534d5eb5dc,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013102]⟩,⟨2,0x1d1ac2227320fb2d9c828,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x224acf0dde32f84806bbc,0x1000100121100,[.raw 2 0x1fdf75f 26 0x130027d3b052b0220341e321d021c041b041a300e080d018c15]⟩,⟨2,0x16e2a027ed088ce29431a,0x1001000111002,[.raw 2 0x1f7f57f 21 0x139021937012b012a0a210a1f0a1e0a1b0a0d4b11]⟩,⟨2,0x699099786d309c4c2fb6,0x1001000111012,[.raw 2 0x1f7f577 41 0x13902010404a63702933604bf3504bf310c2b072a01fa23782001e61f01dc1d01aa0e04a60b08fe19]⟩,⟨2,0x4d78fd4950a176e89a20a,0x1001000211001,[.raw 2 0x1f7fd7d 15 0x1390205370532041e041d02150a0b]⟩,⟨2,0xc268c0bdf14ed35e174,0x1020010000111,[.raw 2 0x1ff7fd5 31 0x12c02233b1939053805360a310a250c200c1e161d021c02140611040e3c1b]⟩,⟨2,0xf5d5abf8a9198ebf0e20,0x1000200111100,[.raw 2 0x1fff55f 25 0x130020a3b05390a380f370a23041f021e0a1d041b140b1415]⟩,⟨2,0x137cf63307ad547c0007a,0x1001010211000,[.raw 2 0x1f77d7f 28 0x13b0228372836032a01822332221e210a1e101d0a131e0b1e017317]⟩,⟨2,0x1f0f3a83e13d741de53c0,0x1000210101100,[.raw 2 0x1ff775f 23 0x1330201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x7ed43ce16ca51e44fb28,0x1100010121100,[.raw 2 0x17f775f 27 0x13202053b0f3605340530052f052c05270220121d061904142317]⟩,⟨2,0x1c3b225e09e84c4f06b66,0x1100010121110,[.raw 2 0x17f7757 21 0x132020104323b19373236012b0126281d0a154b0f]⟩,⟨2,0x17096c0c9b02d72f945ec,0x1001010110012,[.raw 2 0x1f775f7 29 0x323b192c012b3222021d0a1b021a0c190a130210280150170136020b04]⟩,⟨2,0xe3c41330e1c99ae8eb9e,0x101101111002,[.raw 2 0x375d57f 19 0x53b053905370a23041f041d0211050f012c02]⟩,⟨2,0xc6cdd4fd231ada83d536,0x111011020011,[.raw 2 0x3575ff5 26 0x7d3b052b0220341e321d021c041b041a300e080d018c15013002]⟩,⟨2,0x11e8618ccdb18421c0fe6,0x111011200011,[.raw 2 0x3575ff5 25 0xa3b05390a380f373223041f021e0a1d041b140b1415013002]⟩,⟨2,0x1628149628f4547425ec6,0x1000100211100,[.raw 2 0x1fdfd5f 25 0x130020a3b05390a380f373223041f021e0a1d041b140b1415]⟩,⟨2,0x10e87d28ec9dcbe4a4ea,0x111211000011,[.raw 2 0x3575ff5 25 0xa3b05390a380f370a23041f021e0a1d041b140b1415013002]⟩,⟨2,0xbd1ecbe03beef9dbe0be,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x158a2aa4830c579954f30,0x1000210100100,[.raw 2 0x1ff77df 25 0x13702053b05380221021f081d021c021a021102100a031415]⟩,⟨2,0x185ca7a98c701355c56e,0x111011200001,[.raw 2 0x3575ffd 27 0x193b053814370f363223041f0c1d021b020e280b0f150130020104]⟩,⟨2,0xf3cb88b86d2a507c7e94,0x1010020000111,[.raw 2 0x1dfffd5 17 0x12c020a3b05370a23041f041d0211050d]⟩,⟨2,0xfbe36293079ed60ed38,0x110101001112,[.raw 2 0x35ddf57 15 0x136020b020106193b012b012a1907]⟩,⟨2,0xdc55135fa0ca84dc3496,0x111201010001,[.raw 2 0x357ddfd 38 0x1fa397d377d3601fa3502de31042b04280526322002fc1d28115a0e320b06b91b0133020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t862.length) := [(0xddf54bff107e91f0de0a,1,38),(0x29b1300a350fd32d6c3e,1,41),(0x1537049fc8a7b36a73a7c,1,42),(0x219f38091c40eb5714d2e,9,42),(0x1ab9c2f77a87924c7d914,11,43),(0x12caeac49306ff79bcc74,13,31),(0x3109aa314be3563fb50b0,14,14),(0x31579179cb9860188f050,14,16),(0x2028c53d5474ef37ec668,14,21),(0x28c280336a3e1a4430750,14,25),(0x3c0765e74b0b47a60c60,14,30),(0x923f3b3b277c0e7a2548,14,33),(0xa60af704ffa44f1739ca,14,43),(0x5d302fb6db1109ba1634,16,16),(0xc83d31e907713385c6dc,16,26),(0x203ae36e4a2f14ac7475c,16,31),(0x1f2579b3d62b76935bffe,16,44),(0x6d0ca50dd4c65921a90b4,16,50),(0x391fbfea0f43f935d6ec8,17,17),(0x91bfd9c7d64d6f1a1b8,17,19),(0x2815e8e9f73627ba385c0,17,25),(0x139c845444aa752cd401c,20,20),(0x103687059c8f88b76b84e4,20,35),(0x25d796c8917f9b49c117c,20,55),(0xb5c60260cf3c06c582f8,22,44),(0x6436c648ea0763518ce60,23,35),(0x156813eaec37e6446d02c,23,59),(0x437f6c5fdef87a3e9d8cc,24,55),(0x44fbe945b09b98f3abd4,25,25),(0xdace7864f8bd39bed04,25,29),(0x164f9aeeeb6c80c33fdaa,25,56),(0x4d32d1479b88db6b1a96a,26,45),(0x39c4b89651760d8eab102,26,59),(0x286b8ea6d4695425366c0,27,29),(0x379d46cfb091c27ba6ea8,27,35),(0x7e85e9e0d920ddb796574,27,55),(0x2b186ea74d43aca477354,27,59),(0x23f1eed768de4719a2dcc,28,29),(0x8fa37d6ffab9d0db8a94,28,55),(0x5308b74b390ba33136d04,29,29),(0x4d7475eab66b7d32052f0,29,30),(0x828f912de70393f5770,29,41),(0xadf6551d169cc07c5666,29,42),(0xaec3631b34cb0c76fcae,29,43),(0x263dafcc1db909e3b296e,30,44),(0x61fad70fca2ef2434d194,30,59),(0x8d12c5932f1403b6ffb4,33,57),(0x10fc80189711eecdb8abe,35,38),(0x266314839cbf746823e6,35,40),(0x1aa8224f83b73814b9558,35,41),(0x1206e034f650b3660c5b,37,43),(0xb5db5bb1802b0155690a,38,54),(0x51cefe8cfb82052e3f68,38,55),(0x937307556871c6fd6c28,38,57),(0x26fede4ea27bd6432c1c,38,59),(0x95e7b6c1b167cd893370,40,54),(0xa76f01de1f40471f8739,41,54),(0xf54f445d1893661ae7,41,57),(0x2280e6d8809c0b62f90cd,41,59),(0xa4cc02084b2db808b7bb,42,55),(0x617536afadad96a92ae1,42,57),(0xc3c023949c9545050295,42,59),(0x5799ff6c86d1a977420f,43,45),(0x1222f92de40fc546f30d3,43,55),(0xc20f382fc078e29983c9,43,56),(0x32ae36caf0e0cfe18eb15,43,57),(0x3a73b3f4f4e8319b2061,43,59)]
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
theorem conclusion : AffineWireTree.Solves t862 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N862

namespace W113Vega13.C08.N863
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t863
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t863.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,64334,0x1101021010011,[.raw 2 0x177ddf5 8 0x12f020b04013a02]⟩,⟨2,0x2d762,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013102]⟩,⟨2,58856,0x1001010110002,[.raw 2 0x1f775ff 10 0x135022204013b020304]⟩,⟨2,5132,0x1001010111002,[.raw 2 0x1f7757f 8 0x139020704013b02]⟩,⟨2,0x30dd4,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013b02]⟩,⟨2,16705,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x2785f,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,0x1f4e1,0x1000210101100,[.raw 2 0x1ff775f 23 0x1330201290a21201d051c051b051a05140511050d6913]⟩,⟨2,7116,0x1000210101110,[.raw 2 0x1ff7757 38 0x13302010401fa397d377d3601fa3502de31042b04280526322002fc1d28115a0e320b06b91b]⟩,⟨2,56137,0x1001000211001,[.raw 2 0x1f7fd7d 15 0x1390205370532041e041d02150a0b]⟩,⟨2,42349,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,72901,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t863.length) := [(810,0,0),(1956,0,1),(2027,0,2),(3176,0,3),(1492,0,4),(2611,0,5),(942,0,6),(2004,0,7),(2303,0,8),(478,0,9),(1956,0,10),(2497,0,11),(2302,0,12),(947,1,1),(1902,1,2),(0x20deac,1,3),(1982,1,4),(1952,1,5),(1927,1,6),(1907,1,7),(1948,1,8),(1908,1,9),(1912,1,10),(1918,1,11),(1907,1,12),(0x7d5f0,1,13),(0x1079bb,1,14),(0x823fd,1,20),(0xa67db,1,29),(0x9bcb5,1,32),(71677,1,33),(0x4122a0,1,35),(0xe1fb5,1,56),(926,2,2),(1398,2,3),(2241,2,4),(1700,2,5),(2619,2,6),(2021,2,7),(1792,2,8),(2571,2,9),(1615,2,10),(1560,2,11),(1717,2,12),(715,3,3),(1542,3,4),(1416,3,5),(1608,3,6),(1611,3,7),(1677,3,8),(1682,3,9),(2342,3,10),(0x54c23f,3,11),(1895,3,12),(31176,3,16),(0x201d2,3,30),(41812,3,34),(0xce408,3,55),(1120,4,4),(1787,4,5),(2586,4,6),(2108,4,7),(1761,4,8),(2794,4,9),(1814,4,10),(1411,4,11),(1878,4,12),(0x63898c,4,57),(746,5,5),(1887,5,6),(1705,5,7),(1718,5,8),(2167,5,9),(2253,5,10),(2175,5,11),(1847,5,12),(1204,6,6),(1886,6,7),(1799,6,8),(3066,6,9),(2042,6,10),(1053,6,11),(1846,6,12),(863,7,7),(1795,7,8),(2339,7,9),(2206,7,10),(1837,7,11),(1854,7,12),(923,8,8),(1976,8,9),(2189,8,10),(2105,8,11),(1931,8,12),(1642,9,9),(1358,9,10),(663,9,11),(1759,9,12),(94015,9,13),(48678,9,25),(0xe7cce,9,29),(0xa9164a,9,35),(0x80bc4,9,36),(0x33f3fc,9,45),(0x1e91d0,9,47),(0x88aac,9,53),(0x29daa6,9,55),(0x3c993,9,56),(0x8cc05,9,58),(700,10,10),(2049,10,11),(1942,10,12),(0x2067d,11,11),(2147,11,12),(0x10638b,11,35),(17331,11,43),(0x68d28,11,50),(950,12,12),(40738,14,35),(0x2b11d,14,39),(11637,14,43),(60631,14,44),(88721,14,50),(0x5f955,14,52),(1635,15,57),(0x98587,16,51),(0x72a70,17,29),(0x376b8,17,45),(0x1d2e3,17,47),(0x8ecca,17,50),(0x1cf3f,17,53),(67844,17,58),(98610,20,54),(0x2bd25,20,55),(0x254dc,25,57),(75274,26,57),(46215,27,29),(68297,29,31),(0x127304,29,35),(0x36d1c,29,47),(0x1dea4,29,51),(0x2d62c,32,57),(0x80c15,35,51),(0x239a73,35,55),(0x61418,35,56),(0xa6b35,35,57),(0xde47e,39,57),(60929,43,45),(4518,43,57),(0xbdf40,44,57),(85707,45,47),(0x1ec92,45,55),(47472,48,57),(0x659c9,50,57),(0x150c5a,52,55),(0x7568d,52,56),(0x927c5,52,57),(51682,54,56),(0x28376,55,56),(0x99ff2,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(236,![15,0,-26,0,-4,5,34,21,8,-11,-40,1,-7]),(96149,![3,0,-1,2,-2,0,-3,-1,0,-4,1,3,1]),(431,![26,0,-15,16,-20,3,-28,-5,4,-40,7,29,6]),(28095,![1,0,4,2,3,-2,3,-4,-2,-3,-1,2,1]),(2146,![40,0,-13,-35,-2,-27,5,-10,-15,18,13,8,-6]),(0x482fd,![0,0,1,0,-1,0,-4,1,-2,1,3,0,0]),(0x325ca,![0,0,1,0,1,-1,2,2,-4,0,0,0,1])]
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
theorem conclusion : AffineWireTree.Solves t863 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N863

namespace W113Vega13.C08.N865
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t865
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t865.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xd61b8ed4aca954,0x1001010121100,[.raw 2 0x1f7775f 31 0x13402233a0a390f36052e192c012b042102200e1e181d06190213060d4b1b]⟩,⟨2,0x161ba233f56bec,0x1001010210011,[.raw 2 0x1f77df5 16 0x12f022204013a01390136022302090a]⟩,⟨2,0x1a332adda3be48,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x2734a6fcc8687a,0x2101101110000,[.raw 2 0x375d5ff 29 0x143a05390f370a350a2d1e23021e0a1d0411040e14091e17012c020304]⟩,⟨2,0xdea9460152fce,0x110101020001,[.raw 2 0x35ddffd 36 0x1a53a5f390f37733678354631322c032b012801c8230c205c1d0c0e01f01b0134020104]⟩,⟨2,0x39041d5ee13288,0x2010010000111,[.raw 2 0x3df7fd5 27 0x12c02193a05380a350a2d0a23061e041d02120611020e1e092817]⟩,⟨2,0x1682af978c6088,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x96a6db8c69a5a,0x1100100121000,[.raw 2 0x17df77f 29 0x13a021e39053814362d340f2f012b0f272823121d021a0215060e2d19]⟩,⟨2,0x244f5fef25610c,0x1100100211000,[.raw 2 0x17dfd7f 21 0x13a020536053405271423021d041b021902150f11]⟩,⟨2,0x2677a5c8c46cc2,0x110101001112,[.raw 2 0x35ddf57 12 0x136020b0201060135022204]⟩,⟨2,0x1872d051553122,0x1101200111000,[.raw 2 0x177f57f 36 0x13a02090405ee394b3704bf364b2c1b2b072a4b27641f1e1d1e1b01e61901aa1408fe19]⟩,⟨2,0x10a2487680a964,0x111201011001,[.raw 2 0x357dd7d 30 0x193a193619351931012b01261e1d0a1c0a0e320901960364170137020104]⟩,⟨2,0x328af2b37fd6f0,0x111201011011,[.raw 2 0x357dd75 32 0x323a6438032614211e1f0a1e01b01d1e1c3c1a1411141002fc03039f19013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t865.length) := [(0x6ef9e2e12de9660,1,45),(0x36aedbfa416389c,3,13),(0x6a841d7cc8b1fc,3,16),(0x303c3aa8348bf0,3,25),(0x1ab7a096df93038,3,33),(0x37c69a0d4cae546,3,44),(0x298651d383f610a,3,57),(0x17e689d7c24ecec,9,13),(0x1456011277d0e4,9,24),(0x84e84d2d31652c,9,25),(0x90e2e39c0d4e65a,9,39),(0x29421d703730f4,9,43),(0x93daeef9d8fe85a,9,53),(0x20ba882ce7252de,9,57),(0x1bf5054bc528060,13,35),(0x3f883a2df87378,14,35),(0x7e91b10b2aa310,14,45),(0x2f71777de12fae,14,52),(0xce1dbea090e34,14,53),(0xd201b629007d24,14,57),(0x8204d70f95e6c,16,58),(0xec4ff6f981510,17,17),(0x4b9d56d542b5f2,17,47),(0x64f053f34af226,17,53),(0x5c991b47af0d40,18,53),(0xc0b408658c0090,18,58),(0x2acb596cecd60f8,20,35),(0x3f9847159ae53c,21,35),(0x139071fb3aedc10,23,35),(0x5a0bf14f815032,27,53),(0x14a03064d2a6fc4,29,29),(0x123ecfb8b1c09ec,29,35),(0xf7c2a44f12dc62,29,46),(0x3f381e2a0f3a4c,29,54),(0x25a61b80e8a3368,29,55),(0x27c7ccc29ea0c18,29,56),(0xd6388eb63ca222,29,58),(0xd524a1f5e26b2,31,56),(0x752c8b5ae89e46,31,58),(0xa32f5ef380e024,32,54),(0x92efb75b8185e0,33,35),(0x9bfb6588ac0fbe,33,58),(0x323dc03be0f31fa,34,56),(0x1a4090b6fc6392,35,38),(0x283b0e368281fe,35,42),(0x47261d91e1c1d4,35,43),(0x3c1536824c967a2,35,47),(0x13c4370d5ac4592,35,54),(0x1aca02a01a644f,38,51),(0x877357f6f4b11,38,55),(0x284a0adc27354f5,39,51),(0x1395547c8179806,39,54),(0xb4436726289611,39,55),(0x4db8a72260c9b,40,58),(0x23bb0babcf94b,42,58),(0x18a6944c7e37,43,54),(0x1be8bc40da8846,43,56),(0x107eba57e7418b,43,58),(0x2a21c5667ce5b57,44,44),(0x54fba8ede07c11,44,52),(0x63bdde2fd66b39,44,58),(0x4701b3ff627086,45,51),(0x15fb927aa1cb74,45,54),(0x19325a028a20828,45,55),(0xf58cf10bba5ac,47,54),(0x204ae12a3c5aacf,51,52),(0x284f461dee89e67,51,53),(0x1110e6427d79492,51,57),(0x4c5d72bd8c0a3a,52,52),(0xbe5c713118403f,52,55),(0x1745a3f28c4ee6a,53,53),(0xb8d015a1edb51c,53,54),(0x456da539b2e6d4,53,55),(0x39b00bea7e0fe7,54,54),(0xfa687a3478f42b,54,56),(0xfcac9e3dfaf534,54,58),(0x267bc41dbc2475d,55,56),(0x1ba7b2d3ca01059,56,56),(0x187936e499eccc,58,58)]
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
theorem conclusion : AffineWireTree.Solves t865 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N865

namespace W113Vega13.C08.N867
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t867
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t867.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x70fb1d2ba5273edb64,0x1101002010011,[.raw 2 0x177fdf5 19 0x13b020139013601350131012d01270223020f]⟩,⟨2,0x1b048f062cadf219f6,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13b02013102]⟩,⟨2,0x1f9553f48615632cfa,0x1101001010012,[.raw 2 0x177ddf7 29 0x13b0205380f370a3605331431012b0a27021f061c021b021906162819]⟩,⟨2,0xb2dca094dac9a1d60,0x1101001011012,[.raw 2 0x177dd77 42 0x13b02030402c53a07e83702c53605bc312a2b0e2a0d2802de2704d82302841d0a1c01821614150adf1b]⟩,⟨2,0xfb5beb2b76107eb284,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13002013a020b04]⟩,⟨2,0x79ac88a26079acece,0x1001010110002,[.raw 2 0x1f775ff 12 0x1350222040136020b020106]⟩,⟨2,0x8886a141cd7ae22b58,0x1001010111002,[.raw 2 0x1f7757f 16 0x1350222020306013b01390136022208]⟩,⟨2,0x3929a9e410143b5e01,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1350222040139020304]⟩,⟨2,0x102cd0fa68fcd9ca11,0x1001020111001,[.raw 2 0x1f7f57d 10 0x1350222020306013902]⟩,⟨2,0x19c60696957f584ba2,0x2111001010011,[.raw 2 0x357ddf5 8 0x13b020a04013302]⟩,⟨2,0x1e44cd812eed7f49dc,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913013302]⟩,⟨2,0x384fe8b0a3867eff54,0x111201011011,[.raw 2 0x357dd75 32 0x32380228012614210a1f0a1e01881d0a1c281a1411141002fc0302bb19013702]⟩,⟨2,0x3e7cdbf7b8b913abe0,0x110120101100,[.raw 2 0x35df75f 6 0x13102012f02]⟩,⟨2,0x27c22532bcd6f11e2,0x2010110100100,[.raw 2 0x3dd77df 10 0x137020a04013b020304]⟩,⟨2,0x8d16656ab3ebf56104,0x1000210100100,[.raw 2 0x1ff77df 32 0x1370232380228012614210a1f0a1e01881d0a1c281a1411141002fc0302bb19]⟩,⟨2,0x10925beb17bc8c3bc,0x10110100102,[.raw 2 0x3dd77df 42 0x2c53a07e83702c53605bc312a2b0e2a0d2802de2704d82302841d0a1c01821614150adf1b013b020304]⟩,⟨2,0xa12ef76e4b3ba40d32,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0xa51c944ba2c6dabbe,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t867.length) := [(0xdc83c63db3f08ff65c,3,31),(0x59e0b13a5979d42fc6,3,33),(0x74d983ba04fab6d6a0,3,40),(0x1ebe18a04a0e5a9bd,3,41),(0x3bd3811cfe96ef92ef,3,43),(0x277108300f0645f4f6c,9,20),(0x5589bf3042f39224bac,9,25),(0x2e7a989003cf42e6d84,9,27),(0x57ae04b27aa77af4534,9,30),(0x3084d983d17c28007fc,13,35),(0xf8470e0e49a9f6c422,13,51),(0x35f4a59f0582adbfa,13,59),(0x4259b644b6402194d0,17,29),(0xb57476cbfb7e95a42,17,52),(0x2c172c2c241be85ca8,18,39),(0x669385d5cead33ae74,18,52),(0x17d946ac521da0f7c1c,20,34),(0x2ea06b61e2453a28f98,20,35),(0x133b5d7f9c996494640,24,34),(0x4f28db8eca1a12a4,24,35),(0x17d0a909988919d2fc,24,55),(0x2644c16e37e802d9a0,24,59),(0x21b9e4abef5c00ff340,25,35),(0x5742e5fa46d6113dba,25,55),(0x15e9f3ed04f5c311d02,25,59),(0x3c8a3106ce38c7c2d4,26,29),(0x10855d28a0dca6f3040,29,29),(0x1f4959f2362ddce8a18,29,30),(0x6561f7a8d5ff9ca34,29,43),(0xb43e01b869fa8853c7,29,51),(0x2f01945bd3ce69a4142,29,54),(0x235dc23648e012034f3,29,55),(0x12ec0d6aebef186ff94,29,58),(0x27e74e4e09f26ebfc0,30,30),(0x573f5e90c4f5c281a30,30,35),(0x7c4b36541bb67285084,30,51),(0x2a19fce885f7893c48,30,59),(0x3f9dc7394c2f71ffb48,31,35),(0x1055ed42b4e39edbe8,31,49),(0x71b5ef523434bc29c,32,43),(0x1d5b7015883a57b1f86,33,59),(0x1aff0df0170aa0d938,34,38),(0x6a7f6abeef3001676e,34,43),(0x1732bc4b8e2ff63c586,34,48),(0x54d3fa58292ff6450e,35,38),(0x1512ca66aed4244a4c,35,41),(0x2b80acc126917eef56,35,43),(0x3ad29fb58e36182b09,37,58),(0x8bba617d3c4ee75c2,38,52),(0x1367b7b02f1c91c6fb,38,55),(0x216d8a0e410e2f20e9,38,59),(0x14aca8afadb9c3eb6b,39,40),(0x1dc646f36050d685a11,39,45),(0x176d2abdb58586b9a68,39,54),(0x292def75339e23f7e,40,43),(0xf581d8128417c690,40,44),(0x1718cd9aed0bb8981e,41,59),(0x4c3f117faf77d4620d,43,45),(0x3b6e53e0aa5c7d5363,43,49),(0x4532d32cff2a3517648,44,44),(0x12cc29e22a315978f06,44,49),(0x1d5e5b8acc499d4de3,44,56),(0x3fd5bcd25f76ca4ff48,45,52),(0x9cbf494c87bf4323b,47,54),(0x109609b490942f739ac,48,48),(0x43d337ce9e5197b325a,48,52),(0x75e3e2880e17fafc56e,49,57),(0xa7c0c9b84c69695f0,50,54),(0x4e9e259228160c0e729,52,54),(0x1fe9e62a4cb995f0a9f,52,55),(0xff94a6b440c7030771,53,54),(0x6067c7be3b1869c3743,53,55),(0x457a3967c858141b900,54,57),(0x28f3282c617b870237b,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t867 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N867

namespace W113Vega13.C08.N869
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t869
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t869.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4b151,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13002013c013a013906]⟩,⟨2,98815,0x1101021010011,[.raw 2 0x177ddf5 10 0x13c0139012f06013b02]⟩,⟨2,0x25adb,0x1001010110002,[.raw 2 0x1f775ff 14 0x135022204013c01390136020108]⟩,⟨2,0x18988,0x1000210101100,[.raw 2 0x1ff775f 26 0x13302012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,5914,0x2101101111000,[.raw 2 0x375d57f 10 0x13c0139012d06012c02]⟩,⟨2,19789,0x2010010000111,[.raw 2 0x3df7fd5 10 0x12c02013c0139012d06]⟩,⟨2,60553,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13c0139012c06012d02]⟩,⟨2,26239,0x110110201100,[.raw 2 0x35d7f5f 8 0x13102012e020104]⟩,⟨2,0x1c9e9,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1350222040139020304]⟩,⟨2,0x1a933,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t869.length) := [(16879,0,0),(33269,0,1),(33560,0,2),(33161,0,3),(33446,0,4),(32108,0,5),(33528,0,6),(33280,0,7),(32104,0,8),(33366,0,9),(33447,0,10),(32788,0,11),(33478,0,12),(16560,1,1),(33164,1,2),(0x97665a,1,3),(33011,1,4),(33163,1,5),(32987,1,6),(33202,1,7),(33136,1,8),(0x24eae7,1,9),(33230,1,10),(33285,1,11),(33122,1,12),(0xa4acc,1,13),(0x53162,1,14),(0xad87a,1,17),(0x321ef3,1,29),(0x2cd273,1,52),(0xcf617,1,53),(16596,2,2),(33142,2,3),(32880,2,4),(33054,2,5),(33568,2,6),(33382,2,7),(33050,2,8),(33867,2,9),(32825,2,10),(33068,2,11),(32946,2,12),(16569,3,3),(33163,3,4),(33136,3,5),(33181,3,6),(33154,3,7),(33164,3,8),(33188,3,9),(33183,3,10),(33162,3,11),(33144,3,12),(0x70898,3,14),(0xee24b,3,16),(0x53bdc,3,20),(0xb821f,3,45),(0x32496a,3,54),(0x395a8a,3,55),(0xe1e4f,3,56),(0x6cccd4,3,60),(16030,4,4),(33842,4,5),(30874,4,6),(33428,4,7),(33910,4,8),(32458,4,9),(34211,4,10),(33838,4,11),(32310,4,12),(16847,5,5),(33701,5,6),(32641,5,7),(33692,5,8),(32458,5,9),(32727,5,10),(33205,5,11),(33635,5,12),(16204,6,6),(33456,6,7),(33665,6,8),(32998,6,9),(33387,6,10),(35348,6,11),(32990,6,12),(16515,7,7),(32647,7,8),(32937,7,9),(33263,7,10),(33258,7,11),(33570,7,12),(16835,8,8),(32461,8,9),(32695,8,10),(33157,8,11),(33627,8,12),(0x13f8bb,9,9),(33839,9,10),(34730,9,11),(34049,9,12),(0x311a2,9,20),(0x16e1e3,9,29),(16562,10,10),(31677,10,11),(32917,10,12),(16011,11,11),(33266,11,12),(0x7a078,11,47),(16222,12,12),(0x940fe,13,35),(72570,13,54),(1826,17,29),(0x2fcd7,17,35),(28300,17,56),(0x6a44f,19,35),(0x123807,20,35),(0x28be1,20,51),(0x2b0bf,24,35),(12014,29,43),(0x498c0,29,45),(0x44feb,29,48),(0x36eb6,29,51),(0xf6c5b,29,54),(0xa8875,29,55),(0x1755dd,29,60),(0x4d8e6,32,60),(19289,35,42),(0x95f96,35,44),(0x9e7d4,35,45),(0xc6c54,35,47),(0x5d245,35,48),(0x6a64b,35,51),(0x4ad0b,35,55),(0x2aa832,35,60),(0x40603,36,53),(72769,43,45),(1535,43,48),(38582,43,60),(0x66342,44,44),(0x29bc4,44,50),(29968,44,51),(0xc147f,44,55),(0x17b4cc,44,60),(0x3943b,45,47),(16324,45,50),(0x1d0c74,45,52),(0x6c890,45,53),(0x1b1e5,46,50),(14907,47,57),(0x6cbb1,48,48),(0x7c69f,48,50),(0x4868a,48,53),(0xc7740,50,60),(0x81478,51,56),(0x17051a,52,54),(0x20e2b3,52,55),(0x1a862f,52,60),(0x147e6d,53,60),(0x18f7d,54,56),(0xd0642,54,57),(0x25e7b,55,57),(0x6c2ed,55,59),(0x228f5,56,57),(0xc4862,56,58),(0x974f9,57,58),(0x182135,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1064,![0,0,16,0,-31,0,40,3,0,18,-25,34,12]),(663,![12,-1,-14,0,-17,18,-8,17,18,40,-11,-19,-33]),(237,![10,-4,4,0,-38,9,-40,4,9,-19,21,39,-7]),(1497,![40,3,11,0,-8,-40,-3,13,-40,19,20,-6,-1])]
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
theorem conclusion : AffineWireTree.Solves t869 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N869

namespace W113Vega13.C08.N870
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t870
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t870.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x174b9439,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13002013a020b04]⟩,⟨2,0xde0642,0x111011000211,[.raw 2 0x3575ff5 8 0x13a020b04013002]⟩,⟨2,0x2d99b,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x12e020104013102]⟩,⟨2,0xeaaf41,0x1101001210011,[.raw 2 0x177ddf5 10 0x12e020b020106013b02]⟩,⟨2,0x4d65866,0x1000210100100,[.raw 2 0x1ff77df 30 0x137023238032614210a1f0a1e01881d0a1c281a1412141002fc0302bb17]⟩,⟨2,0x6d0eb50,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x1387c49,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x42cca45,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13b02012e020b020106]⟩,⟨2,0xe36e9f,0x110110201100,[.raw 2 0x35d7f5f 8 0x13102012e020104]⟩,⟨2,0xe1618b,0x1101001211001,[.raw 2 0x177dd7d 12 0x12e020b020306013c022204]⟩,⟨2,0x1b2ea97,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x12e020139020304]⟩,⟨2,0x2e58d80,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1350222040139020304]⟩,⟨2,0x3547729,0x1001002111001,[.raw 2 0x1f7f57d 8 0x12e020304013902]⟩,⟨2,0x7c55cfc,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t870.length) := [(0x17f32d,0,0),(0x2ff42d,0,1),(0x2ff2fb,0,2),(0x2ff288,0,3),(0x2ff4c2,0,4),(0x2ff9c6,0,5),(0x2ff749,0,6),(0x2fecea,0,7),(0x2ff9bc,0,8),(0x2ff257,0,9),(0x2ff224,0,10),(0x2ff1f6,0,11),(0x2fef26,0,12),(0x17f841,1,1),(0x2ff248,1,2),(0x1a288d098,1,3),(0x2ff313,1,4),(0x2ff254,1,5),(0x2ff1c3,1,6),(0x2ff29b,1,7),(0x2ff265,1,8),(0xd2ecbc54,1,9),(0x2ff2b9,1,10),(0xef231c8d,1,11),(0x2ff1ad,1,12),(0x51574a96,1,29),(0x437e121d,1,34),(0x922fc2da,1,46),(0x17f81e,2,2),(0x2ff278,2,3),(0x2ff6d4,2,4),(0x2ff2b3,2,5),(0x2ff23d,2,6),(0x2ff108,2,7),(0x2ff2ce,2,8),(0x2ff1ed,2,9),(0x2fefd1,2,10),(0x2ff226,2,11),(0x2ff317,2,12),(0x17f943,3,3),(0x2ff2d7,3,4),(0x2ff29b,3,5),(0x2ff25c,3,6),(0x2ff27b,3,7),(0x2ff289,3,8),(0x2ff262,3,9),(0x2ff26b,3,10),(0x2ff28b,3,11),(0x2ff29a,3,12),(0x45679a56,3,17),(0x18843f0d,3,20),(0xbdaa074,3,29),(0x108c878f,3,33),(0xfe9803,3,38),(0x62542248,3,39),(0x4fb2cb0,3,41),(0x5c0f04c,3,45),(0x39817e7d,3,50),(0x128889e7,3,52),(0x17f237,4,4),(0x2ff1f1,4,5),(0x2ff6d9,4,6),(0x2ff6fd,4,7),(0x2ff1e8,4,8),(0x2ff557,4,9),(0x2ffa46,4,10),(0x2ff4f4,4,11),(0x2fed55,4,12),(0x17f64e,5,5),(0x2fef14,5,6),(0x2ff6a7,5,7),(0x2fec75,5,8),(0x2ff4b4,5,9),(0x2ff196,5,10),(0x2ff25a,5,11),(0x2ff89a,5,12),(0x17f517,6,6),(0x2ff43a,6,7),(0x2fef19,6,8),(0x2fecd8,6,9),(0x2ff389,6,10),(0x2ff191,6,11),(0x2ff5f4,6,12),(0x17f6c9,7,7),(0x2ff6f9,7,8),(0x2ff09e,7,9),(0x2ff28a,7,10),(0x2ff1b5,7,11),(0x2fee7d,7,12),(0x17f63f,8,8),(0x2ff4a1,8,9),(0x2ff18c,8,10),(0x2ff24f,8,11),(0x2ff88b,8,12),(0x17f3c6,9,9),(0x2ff801,9,10),(0x2ff1a7,9,11),(0x2fed3e,9,12),(0xcb3358b0,9,29),(0xcb175b2d,9,35),(0x592c6c6,9,54),(0x17f393,10,10),(0x2ff16c,10,11),(0x2ffb54,10,12),(0x17f8ad,11,11),(0x2ff487,11,12),(0x2b0d2e8,11,17),(0x1003b48eb,11,35),(0x8d5ca7e,11,43),(0x1436401,11,48),(0x17f263,12,12),(0x20c7526a9,12,35),(0x3087b65,13,51),(0xe9cac05,17,29),(0x12e55313,18,35),(0x2410b57d,20,35),(0x172f6bec,24,35),(0xf8febb8,26,35),(0x2514638c,29,35),(0x31d344a,29,43),(0x6655b486,29,51),(0x112dc97a,29,52),(0x35dc900,29,57),(0x1445a93a,29,60),(0x37e0dba2,34,35),(0x53c2a62,34,43),(0x2b39fdf,34,48),(0x69ad99a4,34,60),(0x19992b85,35,47),(0x3e0b632b,35,52),(0x413ae38b,35,53),(0x1b7efe3,38,51),(0x6c22db5,43,45),(0x2baf6c3,43,56),(0xe30dfe8,45,51),(0x1122ec68,45,52),(0x2555f680,46,50),(0x1b7e0d1f,46,52),(0x60f17d3,46,60),(0x1d800e0,47,48),(0x2f85eabb,48,50),(0x927c503,48,51),(0x1b2615f,48,53),(0x2a58bf45,50,51),(0xf8fa111c,51,52),(0x166b8479,51,60),(0xc6ed1ec,54,56),(0x5e82a09,54,59),(0x4975b96,54,60),(0x19ae0b1e,55,60),(0x4a84afa,56,58),(0x1adf904,56,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x94288,![4,-4,-7,0,38,-7,-40,-12,-7,-38,18,-14,2]),(0xe80c5,![40,-3,13,0,-36,-33,-7,30,-33,22,15,0,20]),(0x91709,![5,-19,7,0,-20,9,-7,0,9,-13,33,7,-40]),(0x6cddf,![11,3,3,0,10,-17,-40,18,-17,-19,34,-29,-5]),(0x129406,![8,3,0,0,-30,15,12,-3,15,-30,22,12,-40]),(0x5053510,![2,-2,-1,0,3,0,-2,0,0,-3,-2,4,0]),(0x6704b,![24,2,26,0,-3,-28,-35,14,-28,-40,32,8,-3]),(0x2d9d7a,![1,-18,-8,0,40,0,-12,-14,0,-12,-8,-16,0]),(9795,![20,-2,-2,0,13,-15,-13,16,-15,20,-40,38,38]),(0x55321,![40,-6,-12,0,20,-20,-30,17,-20,-15,-16,-7,21]),(0x26bdb85,![0,2,2,0,-4,-3,3,3,-3,3,0,-1,4]),(0xecfa0,![2,-16,-13,0,20,5,25,-14,5,29,-40,3,11]),(0x37170,![40,3,-25,0,-3,-17,28,-10,-17,12,24,15,-39])]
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
theorem conclusion : AffineWireTree.Solves t870 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N870

namespace W113Vega13.C08.N871
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t871
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t871.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xd92ff39def0,0x100100110200,[.raw 2 0x37df5ff 19 0x1380205360a2f022002160214040e14030f0f]⟩,⟨2,0x1a615e50cc48,0x100100120100,[.raw 2 0x37df7df 33 0x1380246362d344b2f5f2d2d2c012b5f2728230220121d0c16600d02fc0301f01b]⟩,⟨2,0xed7d098b788,0x100100121100,[.raw 2 0x37df75f 25 0x1380203040535052f052d052c05270220021d0216040d0f13]⟩,⟨2,0x1fdc0ad8b5b8,0x1000210100100,[.raw 2 0x1ff77df 29 0x13702012614210a1f0a1e5c1d0a1c141a14141412140d02e80301ff17]⟩,⟨2,0x27537be7b3f8,0x1000210101100,[.raw 2 0x1ff775f 23 0x1330201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x4b835ca3d30,0x110120101100,[.raw 2 0x35df75f 6 0x13102012f02]⟩,⟨2,0xdab12caeee8,0x101101110002,[.raw 2 0x375d5ff 23 0x53805350a331423061d021b02120a030a11012c020304]⟩,⟨2,0x2a0276bd088,0x101101111002,[.raw 2 0x375d57f 21 0x53805350a331423061d021b02121e030a11012c02]⟩,⟨2,0x6ad7d033bb0,0x100101110200,[.raw 2 0x37dd5ff 12 0x138020604012c0209020306]⟩,⟨2,0xc7cab826d20,0x1010010000112,[.raw 2 0x1df7fd7 21 0x12c02053805350a331423061d021b02121e030a11]⟩,⟨2,0x325291382d0,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0xb0267e90900,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x165a3509c760,0x1001010110002,[.raw 2 0x1f775ff 12 0x1350222040136020b020106]⟩,⟨2,0x47486bd1700,0x110101001112,[.raw 2 0x35ddf57 12 0x136020b0201060135022204]⟩,⟨2,0xd706a9e89c0,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x611868b3840,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0xa1182efce20,0x111201011011,[.raw 2 0x357dd75 29 0x12614210a1f0a1e5c1d0a1c141a14141412140d02e80301ff17013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t871.length) := [(0x99ce4514d8b0,1,9),(0x30de3ceba00,1,14),(0x60af91502480,1,17),(0x7e84966757c0,1,20),(0x78a1adba3160,3,17),(0xb48e369e3bc0,3,19),(0x7af4f983fcc,3,20),(0x31ffd568578,3,38),(0xd745bc7288e,3,43),(0x9b731a811220,9,20),(0x225ab0119e50,9,25),(0x9f348a05e3e0,9,29),(0x82e8f40eece0,9,39),(0xd9c95db9ec30,9,45),(0x2f687c6fc778,9,47),(0x10ea94d77c698,9,54),(0x25abdbf051a70,11,47),(0xa0d29f69e9d0,11,54),(0x18cc990c0f50,14,14),(0x69156157c120,14,56),(0x1e1bf2ed0068,15,51),(0x3d8e34cc0d8,15,56),(0x52ce9c0b0,16,53),(0x193a2bd0d558,16,56),(0x12a70dc95e70,17,54),(0x721b091a9e88,17,56),(0x11a9917bd6c0,18,53),(0x6c8c24cf040,19,54),(0xf99320b19380,20,35),(0x181980f10e80,20,39),(0x14305006e2fa,20,51),(0x200a9e6d9b10,20,54),(0x27a5584c2348,20,56),(0xc10f7cf58d20,24,35),(0x5968d00cde00,24,51),(0x1c800ba02a80,25,29),(0x1129631539a00,25,35),(0x7e253e6aa4a0,25,45),(0x9faf2872890,25,51),(0xa3741936a570,25,55),(0x1d07ef6b9680,27,45),(0x2e85e04327a0,29,29),(0xbeb799646bc0,29,35),(0x90f0b30fca00,29,39),(0xa2a6a4cd890,29,43),(0x882107ff4230,29,45),(0x5a92882dda00,29,52),(0x5faf07898ad0,29,54),(0xaf65ef6fc3e0,29,56),(0x43f7a4dbaf0,30,30),(0x1f37acc610d0,30,54),(0x6cf3098f822,30,55),(0x381336a33cd0,33,56),(0x26dc523a0c0,34,43),(0x164d7b0360c0,35,38),(0x10bd707545de0,35,39),(0x309e8cf366c0,35,43),(0x170294441cb0,35,47),(0x10f5e5c058a0,37,54),(0x150e54cad720,38,51),(0x343429649ec,38,56),(0x2e071a2727e4,39,39),(0x4ae0f2a6b413,39,55),(0xc1069adaf4,40,55),(0x7a4542e4c8,43,45),(0x1287e4a51e39,43,51),(0x2680818d97e4,44,44),(0x8078f2987664,44,51),(0x32bd92fde170,45,54),(0xb9e3cbde44c8,48,51),(0x25f785b72bfc,48,56),(0x15c5bea88088,50,55),(0x9874befc1f4,53,55),(0x4bfdb4f2508c,55,55),(0x4de47cd9ab58,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t871 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N871

namespace W113Vega13.C08.N875
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t875
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t875.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x81e3b210f9e9b876c40,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x252e21d5d1edf0775e52,0x1000100121100,[.raw 2 0x1fdf75f 26 0x130027d38052b0220341e321d021c041b041a300e080d018c15]⟩,⟨2,0x2238165d050a6a8684f8,0x1001010211000,[.raw 2 0x1f77d7f 25 0x138023235322e192c012b012a0a200a1f0a1e0a1b0a134b15]⟩,⟨2,0x19526d988bfad25a4874,0x1000200111100,[.raw 2 0x1fff55f 17 0x1300205380a330a23021f061d020e050d]⟩,⟨2,0x1c0850caf7ee047322ae,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x71c864e3f3d4a0d9ba2,0x1001010210001,[.raw 2 0x1f77dfd 13 0x1938012b012a19070135020604]⟩,⟨2,0x98cc28a23fe7839964e,0x1000210101100,[.raw 2 0x1ff775f 23 0x1330201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x164c19cc0dac29f4a0e4,0x1001001110002,[.raw 2 0x1f7d5ff 25 0x12e02283828362835232c022b221f101b02140210020e5515]⟩,⟨2,0x26fdad338e5baaa9e43c,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x12e02193719351e31012b0c1e021d0a1b021a0c105513]⟩,⟨2,0x108cfbb81a6a2c660e0c,0x121101111000,[.raw 2 0x375d57f 23 0xf38053505310a2d0420021e061d041c040e1913012c02]⟩,⟨2,0xf01e2d0ed08ec9bab8,0x1021011010001,[.raw 2 0x1f75dfd 21 0xa380533052e052c0220021f041d020e0511013502]⟩,⟨2,0x329f3dcaa99a3f86260,0x110110001112,[.raw 2 0x35d7f57 25 0x283828362835232c022b221f101b02140210020e5515012e02]⟩,⟨2,0x8d00a95e0544fb17e0,0x110110201100,[.raw 2 0x35d7f5f 10 0x131020135012f012e06]⟩,⟨2,0x7375d47da17481d663c,0x110101200111,[.raw 2 0x35ddfd5 25 0x3235322e192c012b012a0a200a1f0a1e0a1b0a134b15013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t875.length) := [(0xdda308dbb825be7b14c8,3,13),(0x486d243d7a153358c8a,3,41),(0x1c56b9814c203395dbbe,3,43),(0x144d61c72af85f42476e,9,38),(0xee022448a5ff3f7c726,9,42),(0x9150bf2417e8f48b078,13,14),(0x32c8b52096ba3f73f6a,13,43),(0x219bcd18161e6d939240,13,53),(0x1c56679eee89099c6e50,14,16),(0x7dd9d9672bdde9c4f3c,14,19),(0xdf4f15ac56f483c6a10,14,33),(0x693aaab3baffca22162c,14,44),(0x8736071a6710f6371a2,14,48),(0x21dedb351e7b22a97a50,14,54),(0x20d70f98209f8f6b00,14,55),(0x2d387d85577ee4484eaa,15,44),(0x7f3ad068d0a0c48d4b8a,15,53),(0x2eff72c3af6e0a005564,16,53),(0xa464a93e981ee947914,17,17),(0x1009bee6f5b7c0c66394,17,19),(0x775190309264232e358,17,45),(0x15d60e4240871cd96546,17,53),(0x110ebd0412867a2e48c2,17,55),(0x41bc070193c081faae0,18,43),(0x3a5a1db47e0f81569a76,18,47),(0x1503962e2948b47d4076,18,50),(0x443195bc1da148779d3a,19,53),(0x340044c48bca681e720,19,54),(0x85e6186d3299a13b100,20,35),(0x245e719f1e2c2344cf4,20,52),(0x6251e86dc4934c4744fc,20,53),(0x24196d4c01a20d938bc,21,27),(0x7386b2da2d989ed4814,21,29),(0x2116356104c39ed7ea5e,21,46),(0x1321cd60d0653a64dfac,22,44),(0xb5664b65ff10b38d2a8,22,48),(0x10117cee4b87d30ee812,22,55),(0x1e851afcba627fdcae36,24,51),(0x2df480b0e3bee1d93dc,24,53),(0x21265dc64810ee929b88,25,29),(0x7bea8e673eefef07c7c,26,44),(0x64e035aaac8c57620358,26,45),(0x1b965316917aad296ab0,26,53),(0x9a2fd4e509273bcc8a4,26,55),(0x22f90b7a9534b1c62d1c,26,56),(0x7d6249cbd18db47b558,27,27),(0x25cd282d50fc453597d0,27,29),(0x21ead7ee762dd41c429c,27,30),(0x4697cd8dc3a9412a1c7c,27,46),(0x1fe5b5f71e40c0a4ea3a,27,51),(0x13c46dddf63fcff0b058,28,29),(0x6e1f9ff7a781ad55144,28,47),(0xc05dc1a1401fd7ba668,28,56),(0x201c4d3b1325ef4480bc,29,29),(0x3a4f4f077ba127fd1b18,29,30),(0x47f9ae6a6d98288513c,29,32),(0x29ac42be3b9ecfbc940,29,42),(0x4abcff6d23200552b24,29,43),(0x251fe42a9f793cfeb728,30,56),(0x6881baa662b02f176b4,31,31),(0x1994a259ae3c0474cb8,31,40),(0x3c8adc040f36314bd43a,31,51),(0x5f49a149698478f3051c,32,45),(0x612fb6940af9c901d34,33,54),(0x47e2ff0bf4a4ab230f3,37,43),(0x223bf1afee9ec3882ac,38,46),(0x37e86f9baf0aefca015,38,51),(0x1537fb6adc9b76fa40,40,43),(0x12e78aa885ccaa7a9caa,41,56),(0xa0d63b52deed98c1f97,42,46),(0xad937507b56f2c5843f,42,56),(0xff18c4aaad78bb70035,43,44),(0x947742b5924d9952350,43,45),(0x78cddc895e8954fd177,43,46),(0xb5fbf6582f0b34f3c68,43,53),(0x626544824f6220e9c3b,43,54),(0x8ff86bfde28dbc1805,43,56),(0x4d76330501ec3a2d3c40,50,54)]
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
theorem conclusion : AffineWireTree.Solves t875 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N875

namespace W113Vega13.C08.N877
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t877
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t877.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x52e986cca20e95bd006c,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c020136020604]⟩,⟨2,0x375598c0fb41cf9e398,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x20fdb538c6c5d689af70,0x1001010111002,[.raw 2 0x1f7757f 11 0x1939012b01281907013802]⟩,⟨2,0x2df762e94afa2607dcf8,0x1001011020011,[.raw 2 0x1f75ff5 11 0x12f021935012b01261907]⟩,⟨2,0x3246078c8987f4f00c,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x459e1c435a4c25dda284,0x1000210101100,[.raw 2 0x1ff775f 26 0x13302012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x3696aede9a41a8610768,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x133021935012a039a2314200a1e5c1d141c1e1a0a150a131e0d029817]⟩,⟨2,0x13e6e82c22b66d9e09bc,0x1001010201110,[.raw 2 0x1f77f57 30 0x1390232383231322e032b01290228192501962401962314201e1d01af17]⟩,⟨2,0x5866ef1ffac52b535e80,0x1001010101210,[.raw 2 0x1f77777 11 0x139021938012b01261907]⟩,⟨2,0x1513fd6b656f70c7b72c,0x1001001110002,[.raw 2 0x1f7d5ff 25 0x12e02283928362831232c022b221f101d02140210020e5515]⟩,⟨2,0x8503841eea07731dbd8,0x1001011010021,[.raw 2 0x1f75dfd 6 0x12f02013502]⟩,⟨2,0x79df0855ae368e1686c,0x111001210011,[.raw 2 0x357ddf5 29 0x1935012a039a2314200a1e5c1d141c1e1a0a150a131e0d029817013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t877.length) := [(0x16dafefc59db37ea46e8,3,23),(0x2dd5344253647c558cd4,3,40),(0xf7d700b977b50c7d3a8,3,41),(0x14018df50888ac356396,3,43),(0x403134ac816c9cfc32e4,9,41),(0x3dc8b98aefaf413ee308,13,14),(0x2449f79cd99069ced5d0,13,31),(0x11614d934df3f6820fe2,13,43),(0x2425493beff242e5cd2c,13,51),(0x3bb33976acbc405292f0,14,16),(0xccb06f49f17692a510,14,25),(0x48e4c4d319243e833b00,14,30),(0x55db211b2a0d0423f14c,14,44),(0xa868c400bf23c60c0ec,14,50),(0x9752a03eb64bb83b27b0,14,55),(0x80363a04d631cc3b1d38,15,44),(0x8183ef091a13d094c2c,16,50),(0x23e957ffdd1cb8344c2c,16,51),(0x104ad916fe7382de8ac,16,54),(0x2608048fe5d4b9d32558,17,17),(0x1df37fef09c14ea46214,17,47),(0x1a74e6d1762eaf1acbb0,17,50),(0xd0a745ba13d75a26350,17,51),(0x30a832f7814ad191bb1c,17,55),(0xf7925fe3cb053fc62e,18,43),(0x8cabb8d0b27e8888ca90,18,50),(0x6465408c9c422b7038c,18,51),(0x177b23698438f44c2b80,19,54),(0x16eef13a8aaea4347380,20,35),(0x298ef599ce7b8647774c,20,49),(0x31828d6db6f5b8f346ac,20,57),(0x34c61aa89ffa516a00,22,22),(0x805be449193efe65da00,22,44),(0x92931600babc372ed5c,25,45),(0x91b3311cfabf5851a48c,25,57),(0x670f66da39e055aebf24,26,57),(0x773eab8178cbca8718,27,38),(0x12fb7d2878fba0d7364c,27,45),(0x61b46bb43d18c9f268b8,27,46),(0x1786566a7a1cf8013cc0,28,29),(0x629c3a810534799818,28,40),(0x38d29b98498cd3509b94,28,46),(0x166ad76b2e046a9170c0,29,29),(0x7e2d0ee6aee81f741b0,29,42),(0x33f48f9802d8548eee8,30,43),(0x21fa4281788671bae384,30,45),(0x1eac568286beec276c28,31,31),(0x36ed8d26838c9296e4,31,40),(0x2c93dbb9650f36ba14b8,31,45),(0x16aac64dafa56d99da8,31,47),(0xdf3912303f4ca10ab30,31,50),(0x190d68d622f20810c0c0,32,32),(0x28e09ee8ed9af792be34,32,33),(0x2bc78cfedfcd2bbf570,32,38),(0x9152545f0f9cef1bca,32,42),(0x524015b6b000ff4480e,32,43),(0x78b68afe19c59f22f740,32,44),(0x2f6adc7155360ab7fdea,32,56),(0x14de15a7b0f2abca0e78,33,51),(0x2a059e762e0133e650e0,35,38),(0x359022aaf694fb16d644,35,40),(0x949327098378d0bcde8,35,42),(0x1b5754cf50f126777208,35,43),(0x18ac1cd38d155654f1f2,36,43),(0x43bb68737737b557d70,38,39),(0x2eaa61f30e6c7d08e32,38,44),(0x84a2dd09b8a6f91908e,38,53),(0xf165c5b32e2abeef96a,38,57),(0x125876ac564e14470,40,40),(0x9b60ce3748ef5d1c1b,40,43),(0x8f7867758ef5cb821d8,40,49),(0x1c35887339e3cfd17060,40,51),(0x5f907e290a9df38036c,41,46),(0x6cb1cf0d85772ec1252,41,57),(0x319708ad4eb72fdf58,42,54),(0xfa8a5036a253fcaf2c7,43,44),(0x127fec8898bfde7d1700,43,45),(0x50067441c1c4eef4ccd,43,46),(0x103b6d50e697f024628d,43,53),(0x9889786d618fcd8fed2a,50,51)]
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
theorem conclusion : AffineWireTree.Solves t877 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N877

namespace W113Vega13.C08.N878
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t878
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t878.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x30d8b,0x1001010121110,[.raw 2 0x1f77757 10 0x1380137013406013902]⟩,⟨2,80345,0x1001010121100,[.raw 2 0x1f7775f 10 0x1340201390138013706]⟩,⟨2,0x34f90,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c020136020604]⟩,⟨2,35473,0x2101101111000,[.raw 2 0x375d57f 8 0x136020604012c02]⟩,⟨2,0x1bc0f,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013802]⟩,⟨2,0x25004,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,48492,0x2101100111000,[.raw 2 0x375f57f 8 0x13602012c020604]⟩,⟨2,0x1e5fe,0x1000210101100,[.raw 2 0x1ff775f 26 0x13302012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,3027,0x110101020001,[.raw 2 0x35ddffd 10 0x1390201380137013406]⟩,⟨2,2034,0x111001210011,[.raw 2 0x357ddf5 29 0x1935012a039a2314200a1e5c1d141c1e1a0a150a131e0d029817013302]⟩,⟨2,23930,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t878.length) := [(7929,0,0),(16948,0,1),(17899,0,2),(17147,0,3),(17683,0,4),(17047,0,5),(18065,0,6),(16739,0,7),(17022,0,8),(16953,0,9),(16679,0,10),(16713,0,11),(16661,0,12),(0x8f4a8,0,35),(7746,1,1),(15169,1,2),(17202,1,3),(17391,1,4),(18367,1,5),(18047,1,6),(15645,1,7),(18378,1,8),(17440,1,9),(16105,1,10),(16715,1,11),(16795,1,12),(7210,2,2),(17150,2,3),(17162,2,4),(18183,2,5),(16560,2,6),(15846,2,7),(18166,2,8),(17290,2,9),(16238,2,10),(17644,2,11),(17138,2,12),(8486,3,3),(17076,3,4),(16714,3,5),(16631,3,6),(17131,3,7),(16710,3,8),(16710,3,9),(17176,3,10),(16794,3,11),(16842,3,12),(0xa9d6d,3,25),(0x1ca7dc,3,29),(0xc8407,3,30),(0x37458,3,32),(0x32b23c,3,44),(0x4efb25,3,50),(0x46f7d9,3,57),(8211,4,4),(16223,4,5),(15322,4,6),(17854,4,7),(16180,4,8),(16494,4,9),(17756,4,10),(17624,4,11),(17304,4,12),(8035,5,5),(16674,5,6),(17986,5,7),(16070,5,8),(16802,5,9),(17722,5,10),(16502,5,11),(17072,5,12),(8246,6,6),(17842,6,7),(16643,6,8),(17009,6,9),(18148,6,10),(15766,6,11),(17174,6,12),(7865,7,7),(17993,7,8),(17338,7,9),(15880,7,10),(17244,7,11),(16812,7,12),(8033,8,8),(16808,8,9),(17763,8,10),(16483,8,11),(17089,8,12),(8590,9,9),(17135,9,10),(16849,9,11),(17135,9,12),(0xa23b2,9,25),(0x10ca0f,9,29),(0x11644f,9,30),(0xf3d8f,9,37),(0x23aadb,9,44),(0x85bfe,9,55),(0x24c211,9,57),(8048,10,10),(16958,10,11),(16750,10,12),(9155,11,11),(17032,11,12),(517,11,55),(8420,12,12),(0x272a2,13,35),(0x40a12,13,51),(0x33407,14,52),(0x51ddb,14,55),(18654,17,17),(0xdcc55,17,51),(0x7890f,17,55),(79095,20,51),(70284,20,55),(0x3efbc,22,35),(0x5df90,22,51),(0x60347,23,51),(0x231e7,24,35),(0x28eff,24,51),(0x2c289,24,55),(0x6f7c0,26,55),(0x1154c8,27,35),(0x98332,27,55),(0x1c5ca,28,51),(0x802e0,29,46),(0x1ff0f,29,54),(0x4734d,30,46),(75301,30,51),(0x30cd7,30,53),(0xc6997,31,51),(0x29d42,32,46),(36878,32,51),(0x3de4f,32,53),(0x1ef8b,33,35),(80563,35,40),(50587,35,43),(0x330b06,35,44),(0x956e4,35,47),(0x32f8c9,35,52),(0x1c9ae2,35,54),(0xcb90a,36,53),(16827,37,43),(230,38,43),(10485,38,46),(45632,38,51),(0x4cdc0,39,44),(23339,43,44),(47172,43,45),(58401,43,54),(0xec1f0,44,44),(27108,44,49),(0xa5821,44,52),(0x69fa7,44,53),(0x9c954,45,47),(0x25320,48,50),(0x2454f,50,53),(0x134f1c,51,55),(0x60a50,52,55),(0x1cc01,53,53),(0xb9ce6,53,55),(0x28360,53,57),(0x7b42e,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(646,![5,24,2,14,-9,-4,16,-13,-4,-17,-37,40,28]),(884,![35,-13,-40,6,-18,3,-40,3,3,-6,10,16,10]),(9623,![0,1,-4,1,-2,3,4,-1,3,1,-1,-2,-2]),(1491,![32,3,-27,34,6,-4,-8,-8,-4,-40,15,-30,-12]),(306,![3,-8,-13,-40,0,14,-35,3,14,9,18,-23,-14]),(277,![7,-16,-4,6,14,-7,-39,1,-7,-10,-3,40,5]),(1328,![5,40,36,-6,-24,-30,-23,35,-30,-9,28,-6,5])]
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
theorem conclusion : AffineWireTree.Solves t878 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N878

namespace W113Vega13.C08.N880
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t880
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t880.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2bf6d,0x1000210101100,[.raw 2 0x1ff775f 23 0x1330201290a21201d051c051b051a05140511050d6913]⟩,⟨2,43723,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x133021935012a039a2314200a1e5c1d141c1e1a0a150a131e0d029817]⟩,⟨2,0x1f1b0,0x100100111200,[.raw 2 0x37df57f 10 0x13802012c0209020606]⟩,⟨2,0x18dc3,0x100100121100,[.raw 2 0x37df75f 8 0x13802012f020a04]⟩,⟨2,22504,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x135012f012e06013102]⟩,⟨2,0x23200,0x1001010111200,[.raw 2 0x1f7757f 10 0x1340201370135012f06]⟩,⟨2,2741,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0x22e6a,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,68681,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,62154,0x1101201010001,[.raw 2 0x177ddfd 10 0x1370136012f06012702]⟩,⟨2,13788,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12c0209040138020604]⟩,⟨2,19914,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,3366,0x110101000102,[.raw 2 0x35ddfdf 10 0x13702012f0222020306]⟩,⟨2,37196,0x110101001102,[.raw 2 0x35ddf5f 10 0x137020304012f022204]⟩,⟨2,29794,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t880.length) := [(2115,0,0),(5105,0,1),(5187,0,2),(5326,0,3),(5866,0,4),(6135,0,5),(5685,0,6),(5362,0,7),(5903,0,8),(5617,0,9),(5302,0,10),(5547,0,11),(4181,0,12),(2261,1,1),(5632,1,2),(5351,1,3),(5867,1,4),(5190,1,5),(5396,1,6),(5091,1,7),(5140,1,8),(5864,1,9),(4615,1,10),(6062,1,11),(5622,1,12),(2573,2,2),(5354,2,3),(5225,2,4),(5134,2,5),(5236,2,6),(5871,2,7),(5106,2,8),(6050,2,9),(5449,2,10),(4984,2,11),(5800,2,12),(2669,3,3),(5338,3,4),(5369,3,5),(5365,3,6),(5358,3,7),(5350,3,8),(5353,3,9),(5325,3,10),(5346,3,11),(5365,3,12),(0xe4828,3,13),(0xaa6f2,3,15),(0x78bcd,3,19),(0x43531,3,21),(0x4ff8c,3,23),(0x3673b,3,31),(0xa79f9,3,33),(0x3ffa10,3,36),(7935,3,40),(7593,3,41),(224,3,43),(29948,3,55),(2013,4,4),(5571,4,5),(6247,4,6),(5388,4,7),(5633,4,8),(4827,4,9),(5856,4,10),(4919,4,11),(5291,4,12),(2412,5,5),(5194,5,6),(5375,5,7),(4994,5,8),(5040,5,9),(5011,5,10),(4930,5,11),(6138,5,12),(1818,6,6),(5505,6,7),(5246,6,8),(4760,6,9),(5841,6,10),(4874,6,11),(4744,6,12),(0x2abb38,6,51),(0x26489,6,53),(2198,7,7),(5501,7,8),(4623,7,9),(4984,7,10),(6191,7,11),(5319,7,12),(2508,8,8),(5292,8,9),(5007,8,10),(5014,8,11),(5904,8,12),(0x5dbe3,9,9),(5619,9,10),(5986,9,11),(5564,9,12),(0x598a8a,9,35),(0x26b7d9,9,45),(0x77206,9,54),(2102,10,10),(5981,10,11),(6173,10,12),(0x30aa72,10,35),(2210,11,11),(5892,11,12),(1869,12,12),(0x239aa,21,51),(0x32ba2,23,51),(73872,24,51),(0x50907,25,45),(3612,25,55),(0x815fc,29,39),(0x340b1,29,44),(0x882d7,29,45),(0x621f7,29,46),(0xebf28,29,47),(3708,29,52),(0xdc2cd,29,55),(0x5afca,30,56),(36983,31,46),(4715,32,53),(0x1d43f,32,56),(0x52d45,34,45),(16016,35,38),(0x24270d,35,39),(27239,35,40),(85447,35,43),(0x2966f8,35,44),(0x1c3e0f,35,45),(0x88601,35,46),(0x4a009a,35,47),(0x1254eb,35,55),(50959,38,51),(1702,38,56),(45705,43,54),(7692,43,55),(0x2183d6,44,51),(0x51d8e,44,54),(0xa7c98,45,51),(36606,45,53),(0x15169d,45,56),(5229,46,49),(0x63d56,46,51),(77367,46,54),(0x60e48,47,51),(0x11471e,47,54),(95036,48,53),(0x2af9e,50,56),(53446,51,51),(0x21faa,51,55),(0x2bd48,53,53),(42185,53,55),(0x3034e,53,56),(0xe538f,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(29529,![4,1,-1,0,-1,-1,-3,-2,-1,-4,2,0,2]),(490,![5,-6,12,0,-22,-2,40,-27,2,-12,-19,22,24]),(180,![40,17,-3,0,3,-27,-26,-8,-13,-40,2,-17,29]),(1157,![1,3,2,0,-19,3,40,3,3,-15,-24,25,1]),(30,![40,-17,17,0,-20,-11,-14,-5,-11,-11,6,9,3]),(402,![29,-14,-30,0,25,10,13,1,10,-40,-9,-34,-21]),(61015,![1,-2,-1,0,1,-2,1,2,-2,3,-3,-1,4]),(925,![12,-19,-15,0,15,-19,11,16,-19,26,-28,-13,40]),(855,![12,28,-14,0,-40,1,17,24,1,9,26,-33,8])]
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
theorem conclusion : AffineWireTree.Solves t880 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N880

namespace W113Vega13.C08.N882
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t882
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t882.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4919979246179f6c,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13902013102]⟩,⟨2,0x797a09ac22e88584,0x1101001010021,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,0xc5d5011cd9cfe33c,0x1001010111200,[.raw 2 0x1f7757f 8 0x134020137020104]⟩,⟨2,0x105fa3e76fa0ae078,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020138020b04]⟩,⟨2,0xaa1514b19f34f420,0x1000210101100,[.raw 2 0x1ff775f 26 0x13302012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0xe2bb12512296644,0x1101201010001,[.raw 2 0x177ddfd 10 0x1370136012f06012702]⟩,⟨2,0xa1fe17cd23feb688,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c020136020604]⟩,⟨2,0x3d386ef8110d7f8,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x17644328377569e4,0x110101000211,[.raw 2 0x35ddff5 8 0x137020104013402]⟩,⟨2,0x2978e4d065567248,0x110110201110,[.raw 2 0x35d7f57 8 0x131020104012e02]⟩,⟨2,0x17437bba43d86c3c,0x110101001102,[.raw 2 0x35ddf5f 10 0x137020304012f022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t882.length) := [(0x26b99efc2dbfcaef0,3,13),(0x1cdbbeef6b07bfdd8,3,14),(0xeff68bcfbfb97ce0,3,25),(0x11989676059a931d8,3,26),(0x7b919208d2c6f11d0,3,33),(0x106a63f1f3c6fafc,3,38),(0xaa3437a27e7f9860,3,41),(0x1904bea3071c5b228,9,20),(0x29a4b9baafc4bd540,9,24),(0x33f7d5ecfcb0aa898,9,25),(0x3e5f638aadf63acc0,9,32),(0x69dcc578e9c5238,9,38),(0xacc3af562ebc6228,9,39),(0x407fe73d51b2764ec,9,45),(0x1b858edfdb2fb7498,13,35),(0x159d10c414c804970,14,35),(0x8e88b68c263ba58,17,29),(0xb578178c608f66e6,17,51),(0x3d5b2e839039e3a8,18,57),(0xb34149883954dba2,19,51),(0x31e704691541939e,20,53),(0x8a6737394d32256c,22,56),(0x2447226685487c03a,23,51),(0x9c552931b0a31ad6,24,51),(0xf44e6388dc52ae48,25,29),(0x166a72ef127b038e8,25,35),(0x11c84a54596af53ac,25,46),(0x7a4cf3c0ea637c00,25,55),(0x32d708dfed92173a0,26,35),(0xc06c085694b4580,26,54),(0x284cbc4e48710530,27,29),(0xb8b771d161560aa8,27,56),(0x84b9bbc86b481c18,29,29),(0x115621c1eaced6db8,29,33),(0x53bc2499ab4cbd68,29,45),(0x7e080c60db9f6a7c,29,46),(0x67e6f6e8c239d316,29,53),(0x19d1bb60b678451c4,29,55),(0x2a7e0d9720ee2560,30,35),(0x115155ce539d7a874,30,51),(0x12393caad6d88ee4,30,55),(0x731d4e3df6d47980,31,31),(0x68db04b5fb0bd40f8,31,35),(0x51e3b69876427264,31,55),(0x13248560b97a9988,32,43),(0x61ea7160cd4496de,32,51),(0x2c84fd5fedf326148,33,35),(0x3bde63e42d786c388,33,51),(0x418f7933823fab10,35,38),(0x6c6d8e27db8bb2c4,35,41),(0x342c5a6b6ae070,35,43),(0x3530efeb33539b8d5,39,54),(0x15a8f6032df4e4b72,39,56),(0x11a0e3e0fe0906,40,43),(0x1a9182b48b120c28,40,53),(0x18db56260ee06f31,42,51),(0x175692076a3beb53,42,53),(0x18d8beec7a119e4,43,43),(0x1c510631da9e297c,43,45),(0x2251f7cebd8f922c,43,49),(0x41fdb5988031c46,43,51),(0x693f68cd9e0d32a2,43,54),(0xd559ede1f2e1f4,43,55),(0x591bb7f174008c2c,43,56),(0x37d1dcd6adbe29a3a,44,44),(0x164969e51e4f555de,44,54),(0x1f9ac236f6d959e74,44,56),(0x28a3bb9b65adb8f2,45,45),(0x7a0090780076e89a,45,53),(0xb24d0cc710bd34d9,46,53),(0x223e47b677e5fef3b,47,54),(0x978146b386ee4154,48,51),(0x1682d2324ee528722,48,53),(0x28a3bb9b65adb8f2,48,54),(0x68fb1ca6996d94a6a,52,54),(0x6e9ddd6e4917fe89a,52,56),(0x2967e02bbf13b22ae,53,53),(0xee1689bb4f3f8506,53,55),(0x2aa0e15c1bfd1a785,54,57),(0x131c0616249f8b600,57,57)]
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
theorem conclusion : AffineWireTree.Solves t882 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N882

namespace W113Vega13.C08.N883
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t883
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t883.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2849f,0x1001010111200,[.raw 2 0x1f7757f 8 0x134020137020104]⟩,⟨2,0x521fc,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020138020b04]⟩,⟨2,78312,0x1000210101100,[.raw 2 0x1ff775f 26 0x13302012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,19737,0x1001010110012,[.raw 2 0x1f775f7 10 0x12f0222040137020304]⟩,⟨2,0x22f43,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c020136020604]⟩,⟨2,13961,0x2101101111000,[.raw 2 0x375d57f 8 0x136020604012c02]⟩,⟨2,34755,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13902012e020b020106]⟩,⟨2,9721,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020131020104]⟩,⟨2,59074,0x1101201010011,[.raw 2 0x177ddf5 12 0x1370136012f020108013902]⟩,⟨2,9470,0x1101021010011,[.raw 2 0x177ddf5 8 0x12f020b04013902]⟩,⟨2,93728,0x110110201110,[.raw 2 0x35d7f57 8 0x131020104012e02]⟩,⟨2,36669,0x110101001102,[.raw 2 0x35ddf5f 10 0x137020304012f022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t883.length) := [(2299,0,0),(4032,0,1),(2526,0,2),(3218,0,3),(2840,0,4),(2580,0,5),(3303,0,6),(3215,0,7),(2600,0,8),(2933,0,9),(4140,0,10),(3922,0,11),(2548,0,12),(2104,1,1),(2703,1,2),(3180,1,3),(3214,1,4),(2727,1,5),(3999,1,6),(2894,1,7),(2752,1,8),(3472,1,9),(4156,1,10),(3202,1,11),(2133,1,12),(0x36669,1,29),(0x83a58,1,51),(0x22d1dd,1,54),(0x28624,1,55),(0x8b307,1,56),(1782,2,2),(3209,2,3),(3312,2,4),(3483,2,5),(3017,2,6),(3253,2,7),(3529,2,8),(3258,2,9),(2708,2,10),(2984,2,11),(3618,2,12),(0x6b1f7,2,51),(61622,2,54),(1605,3,3),(3194,3,4),(3171,3,5),(3226,3,6),(3193,3,7),(3201,3,8),(3218,3,9),(3225,3,10),(3199,3,11),(3195,3,12),(71100,3,13),(0xda17c,3,15),(0x91e5e,3,16),(0x30698,3,19),(87553,3,30),(5764,3,31),(0x1246e5,3,33),(0x167d6b,3,36),(22291,3,40),(0x2bd10f,3,47),(0x142491,3,50),(0x18406e,3,55),(1763,4,4),(3390,4,5),(3463,4,6),(2941,4,7),(3372,4,8),(3273,4,9),(3066,4,10),(2730,4,11),(2892,4,12),(1764,5,5),(3093,5,6),(3207,5,7),(3476,5,8),(3204,5,9),(2652,5,10),(2884,5,11),(3558,5,12),(2081,6,6),(2740,6,7),(3077,6,8),(3647,6,9),(3801,6,10),(2649,6,11),(2171,6,12),(0x5f2fc,6,29),(0x1d7421,6,51),(1743,7,7),(3133,7,8),(3039,7,9),(3047,7,10),(3547,7,11),(3713,7,12),(1762,8,8),(3196,8,9),(2714,8,10),(2900,8,11),(3534,8,12),(1826,9,9),(3398,9,10),(2896,9,11),(2829,9,12),(0x22451,9,30),(0x26f052,9,45),(0xb0a57,9,47),(2120,10,10),(3400,10,11),(2260,10,12),(1968,11,11),(3562,11,12),(0x49f30,11,55),(2274,12,12),(0xf317b,13,35),(53945,14,53),(87726,15,35),(0x782f5,16,53),(0x1a9ca,17,29),(0x6d7de,17,35),(0xc63ab,17,51),(99292,19,35),(61316,20,35),(0x872b8,23,35),(0xadfce,26,35),(0x4babc,27,53),(62514,29,35),(32070,29,43),(0xc412a,29,45),(0xacec9,29,48),(12662,30,53),(0x36477,31,46),(0x3f88b,31,56),(0x2397c,33,35),(0x1faf6,33,54),(2751,35,38),(0xcd844,35,45),(0x10f249,35,47),(0x8a30e,35,48),(82442,39,57),(18809,43,45),(67486,43,51),(86288,43,54),(4580,43,55),(43176,43,56),(43346,43,57),(0x68061,44,44),(0xa3922,44,56),(0x16d1cd,45,51),(57791,46,51),(0x39eb7,47,51),(0x20335,47,54),(0x179558,48,51),(0x3057c,49,53),(0x31c73,50,56),(0x279e4,51,51),(0x1d9798,52,54),(0x1d7e45,52,56),(0x682fc,52,57),(25214,53,53),(0x4b216,53,55),(53856,53,56),(84139,53,57),(0x104c93,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(36687,![3,0,2,0,-3,1,4,-2,1,1,-4,2,0]),(84,![35,-4,-12,0,-24,-14,-31,19,-14,-20,7,40,22]),(1256,![19,-4,-12,0,20,8,0,-16,8,-40,-15,-9,-6]),(358,![35,38,-20,0,0,-18,28,-11,-18,8,37,2,-40])]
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
theorem conclusion : AffineWireTree.Solves t883 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N883

namespace W113Vega13.C08.N884
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t884
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t884.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x6aa43,0x1000100111200,[.raw 2 0x1fdf57f 10 0x130020136020b020906]⟩,⟨2,0x31fbc,0x1000210101100,[.raw 2 0x1ff775f 26 0x13302012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,3488,0x1100010121100,[.raw 2 0x17f775f 30 0x1320204f13604f12d1a2b0126142104921d0a190a170a15028e140aad15]⟩,⟨2,11701,0x110011000211,[.raw 2 0x35f5ff5 10 0x136020b040130020904]⟩,⟨2,0x1ffb5,0x110012000111,[.raw 2 0x35f7fd5 8 0x136020b04012d02]⟩,⟨2,13955,0x110110201100,[.raw 2 0x35d7f5f 10 0x131020135012f012e06]⟩,⟨2,81094,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013302]⟩,⟨2,33414,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,26836,0x110110201110,[.raw 2 0x35d7f57 10 0x1350131012f06012e02]⟩,⟨2,23118,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x135012f012e06013102]⟩,⟨2,33861,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t884.length) := [(4270,0,0),(8761,0,1),(9113,0,2),(8757,0,3),(8633,0,4),(8651,0,5),(8266,0,6),(8844,0,7),(8592,0,8),(8346,0,9),(8698,0,10),(8823,0,11),(8823,0,12),(4407,1,1),(8472,1,2),(8661,1,3),(8882,1,4),(8820,1,5),(8933,1,6),(8473,1,7),(8837,1,8),(9057,1,9),(8613,1,10),(8652,1,11),(8628,1,12),(8070,1,43),(4324,2,2),(8659,2,3),(9002,2,4),(8506,2,5),(8487,2,6),(8777,2,7),(8531,2,8),(8455,2,9),(8737,2,10),(8736,2,11),(8704,2,12),(4364,3,3),(8748,3,4),(8700,3,5),(8770,3,6),(8713,3,7),(8713,3,8),(8738,3,9),(8718,3,10),(8737,3,11),(8702,3,12),(0x109f34,3,13),(0x13dbee,3,15),(0x95d5e,3,17),(61136,3,19),(0x13f339,3,26),(0x3b295,3,28),(0x42ed9,3,33),(33909,3,41),(0x38871,3,45),(0x148b13,3,46),(0xc4527,3,48),(4157,4,4),(8703,4,5),(8637,4,6),(8855,4,7),(8652,4,8),(8543,4,9),(8851,4,10),(8474,4,11),(8594,4,12),(4445,5,5),(9104,5,6),(8532,5,7),(8902,5,8),(9046,5,9),(8611,5,10),(8656,5,11),(8603,5,12),(4600,6,6),(8404,6,7),(9111,6,8),(9258,6,9),(8522,6,10),(8719,6,11),(8705,6,12),(4437,7,7),(8549,7,8),(8414,7,9),(8754,7,10),(8931,7,11),(8871,7,12),(4461,8,8),(9061,8,9),(8630,8,10),(8665,8,11),(8614,8,12),(4728,9,9),(8556,9,10),(8641,9,11),(8651,9,12),(0x327e94,9,29),(0x104795,9,47),(0x17b60f,9,53),(0xf2abd,9,54),(4371,10,10),(8893,10,11),(8885,10,12),(4350,11,11),(8668,11,12),(0xf9558,11,35),(0x239481,11,53),(0x36c576,11,54),(4338,12,12),(0x9100bf,12,35),(0x68c36,13,35),(2675,13,43),(54134,13,53),(0x8ceef,14,35),(4345,16,43),(0x2ef1c,17,29),(0x1b387,17,35),(0x7823a,18,35),(0x36ae5,22,35),(0x133352,24,35),(8412,25,43),(0x19e6c,25,53),(97462,26,35),(57983,26,53),(46450,27,53),(0x3c8cd,28,53),(0x135281,29,35),(67583,29,43),(0x1a477,29,45),(0x1b3299,29,51),(0x32e80,29,52),(0x9c37b,29,53),(2603,30,43),(52119,30,46),(0x5cef6,30,53),(0x17ff93,34,35),(0xbb983,34,52),(0x773be,34,53),(0x24bed5,34,54),(21333,35,43),(0x3fd84,35,52),(46702,36,43),(6279,39,43),(0x6712f,39,51),(624,40,43),(37704,43,45),(15613,43,50),(0x3139f,44,50),(0xc73b6,44,51),(0x1d75d,44,52),(0x52e08,44,54),(0x40ff8,46,47),(0x12b0b1,46,50),(0x374be,46,52),(0x113ce6,49,51),(0x19e95d,50,51),(0x3e1d7,50,53),(0x3d7a51,51,52),(0x4a30e,51,54),(0x58e69,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(7997,![4,1,1,0,-4,1,2,0,1,1,-4,3,-1]),(0x19666,![0,4,2,0,-4,-2,3,2,-2,0,2,-3,0]),(39594,![1,-1,-1,0,-3,2,4,1,2,1,-1,0,-3]),(131,![13,-13,-7,0,-30,19,40,10,19,9,-10,1,-34]),(911,![24,15,16,0,-40,-18,-21,37,-18,20,15,14,4]),(4305,![1,0,2,0,-3,-1,2,-1,-1,1,-2,4,2]),(1217,![22,-1,0,0,-40,-1,20,20,-1,2,19,-17,-25]),(315,![16,-22,15,0,2,-19,-31,23,-19,-40,12,9,5]),(0x3e5be,![2,1,1,0,-4,-1,2,1,-1,2,0,1,0]),(0x1b807,![1,1,-3,0,0,2,3,-1,2,0,0,-4,-3])]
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
theorem conclusion : AffineWireTree.Solves t884 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N884

namespace W113Vega13.C08.N886
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t886
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t886.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3e0be,0x1000200111100,[.raw 2 0x1fff55f 10 0x1300201340209020706]⟩,⟨2,0x1ee2f,0x1001200111100,[.raw 2 0x1f7f55f 10 0x1300209040134020704]⟩,⟨2,0x1bba0,0x110201010001,[.raw 2 0x35fddfd 15 0x1934012b0126190701330209020106]⟩,⟨2,14991,0x111201010001,[.raw 2 0x357ddfd 15 0x1934012b0126320919090133020104]⟩,⟨2,0x1eb42,0x110201010011,[.raw 2 0x35fddf5 26 0x1963401962f062b01290a213c203c1d3c1002c5110133020904]⟩,⟨2,34662,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013102]⟩,⟨2,60621,0x111211000011,[.raw 2 0x3575ff5 10 0x1340209020706013002]⟩,⟨2,32151,0x1001210101100,[.raw 2 0x1f7775f 26 0x13302090401963401962f062b01290a213c203c1d3c1002c511]⟩,⟨2,60104,0x1001010111102,[.raw 2 0x1f7755f 31 0x1af3502ac317d2e0e2b022a0226018c1a321846164611320e058a17013402]⟩,⟨2,14808,0x110211000011,[.raw 2 0x35f5ff5 10 0x1340207040130020904]⟩,⟨2,66854,0x110110201100,[.raw 2 0x35d7f5f 8 0x13102012e020104]⟩,⟨2,7245,0x110101000112,[.raw 2 0x35ddfd7 10 0x1340202040135022204]⟩,⟨2,13228,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,28544,0x2011010000111,[.raw 2 0x3d77fd5 12 0x12c02090401340132012d06]⟩,⟨2,46806,0x1001010110102,[.raw 2 0x1f775df 23 0xd2b072a012602ac230a1a78183c0e02c50f0134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t886.length) := [(14870,0,0),(28237,0,1),(27054,0,2),(27810,0,3),(28878,0,4),(27955,0,5),(26897,0,6),(28054,0,7),(28014,0,8),(27803,0,9),(27663,0,10),(28006,0,11),(27018,0,12),(0x1962fe,0,35),(14282,1,1),(27865,1,2),(27987,1,3),(29252,1,4),(27904,1,5),(28084,1,6),(26743,1,7),(27873,1,8),(28008,1,9),(27594,1,10),(87175,1,11),(29115,1,12),(5339,1,14),(0x1b1e3a,1,53),(14584,2,2),(28188,2,3),(27256,2,4),(27910,2,5),(29235,2,6),(28148,2,7),(27913,2,8),(28108,2,9),(28509,2,10),(27980,2,11),(28574,2,12),(0x416ae9,2,52),(0x61884,2,53),(14083,3,3),(27950,3,4),(28109,3,5),(28144,3,6),(28173,3,7),(28142,3,8),(28168,3,9),(28126,3,10),(28133,3,11),(28150,3,12),(0x6140b,3,13),(0xd5406,3,15),(8452,3,16),(0x10e191,3,30),(94632,3,37),(0xc067e,3,39),(30167,3,40),(16713,3,41),(0xb7916,3,44),(0xe0471,3,47),(0x10172d,3,50),(14319,4,4),(28014,4,5),(27395,4,6),(27366,4,7),(28097,4,8),(27978,4,9),(27535,4,10),(28269,4,11),(28006,4,12),(14102,5,5),(27850,5,6),(28139,5,7),(28223,5,8),(28153,5,9),(28173,5,10),(28025,5,11),(28234,5,12),(14624,6,6),(27475,6,7),(27799,6,8),(28099,6,9),(28544,6,10),(28074,6,11),(29243,6,12),(0x59a6a,6,53),(14182,7,7),(28166,7,8),(28145,7,9),(29165,7,10),(28037,7,11),(28208,7,12),(14073,8,8),(28162,8,9),(28090,8,10),(27941,8,11),(28267,8,12),(14058,9,9),(0xd2ae7,9,10),(28184,9,11),(28211,9,12),(0x8b5a0,9,29),(0xb741d,9,32),(0x24d89,9,38),(9361,9,41),(0x24709d,9,47),(14111,10,10),(28216,10,11),(27243,10,12),(14305,11,11),(28091,11,12),(79429,11,29),(0x56be5,11,32),(14114,12,12),(8140,13,17),(0x43a53,13,35),(17266,13,43),(0x317c4,14,30),(0x5d00f,14,51),(0x45070,15,35),(0x322ee,17,34),(0x2f639,17,35),(0x4101c,17,50),(0x280be,17,53),(0x7541a,21,35),(0x4ae43,26,35),(0x8192e,27,35),(34137,28,35),(6072,29,43),(0x9fef5,29,51),(0x1b0642,29,52),(80316,32,34),(0x10b3ca,32,51),(0x9761f,32,52),(0x14eb53,33,35),(0x827a7,33,52),(0x4a7d6,33,53),(0x19550,35,41),(14728,35,43),(0x348c0,35,50),(0x855dc,35,53),(791,38,43),(15473,38,51),(0x1c3cb5,39,52),(23526,43,49),(59069,43,52),(66604,43,53),(0xeee2d,44,50),(0x165af8,44,51),(0x8b378,44,52),(0xf6dab,45,48),(0x72d09,45,50),(0x722ae,45,53),(0x1fb9c,46,53),(0x79a29,47,52),(0x1733f0,48,50),(0x1af027,50,52),(0x1234c4,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(43,![8,-24,-4,0,-4,-7,-24,-35,-7,-2,36,-2,40]),(98,![28,-25,-29,0,5,7,-40,25,7,1,8,1,-30]),(39,![11,37,-33,0,40,7,-20,-28,7,2,-33,2,15]),(3255,![2,1,14,0,2,-7,2,-40,-7,0,2,-3,34]),(79354,![3,-2,3,0,-4,-3,-2,3,-3,0,4,0,1]),(1830,![20,4,-9,0,23,-13,-2,-11,-13,0,8,40,-13])]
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
theorem conclusion : AffineWireTree.Solves t886 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N886

namespace W113Vega13.C08.N887
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t887
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t887.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1e2da,0x1000200111100,[.raw 2 0x1fff55f 10 0x1300201340209020706]⟩,⟨2,0x2312e,0x1001200111100,[.raw 2 0x1f7f55f 10 0x1300209040134020704]⟩,⟨2,74947,0x111211000011,[.raw 2 0x3575ff5 10 0x1340209020706013002]⟩,⟨2,77271,0x1001010110102,[.raw 2 0x1f775df 23 0xd2b072a012602ac230a1a78183c0e02c50f0134020304]⟩,⟨2,77969,0x1001010111102,[.raw 2 0x1f7755f 33 0xf32062b01aa23141f061c061a4a1806171a160e120611280e460301d71b013402]⟩,⟨2,0x28bd4,0x1000210101100,[.raw 2 0x1ff775f 26 0x13302012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,28126,0x1001210101100,[.raw 2 0x1f7775f 26 0x13302090401963401962f062b01290a213c203c1d3c1002c511]⟩,⟨2,14497,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,30329,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x12f02013102]⟩,⟨2,68287,0x110201010011,[.raw 2 0x35fddf5 26 0x1963401962f062b01290a213c203c1d3c1002c5110133020904]⟩,⟨2,44673,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013302]⟩,⟨2,50263,0x2100101111000,[.raw 2 0x37dd57f 12 0x1340132012d06012c020904]⟩,⟨2,59877,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,34149,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,5471,0x110110201100,[.raw 2 0x35d7f5f 8 0x13102012e020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t887.length) := [(1951,0,0),(3834,0,1),(3981,0,2),(4382,0,3),(4408,0,4),(4248,0,5),(4050,0,6),(4007,0,7),(4224,0,8),(4555,0,9),(4290,0,10),(3859,0,11),(4445,0,12),(2405,1,1),(4689,1,2),(4186,1,3),(3030,1,4),(3752,1,5),(4224,1,6),(4207,1,7),(3830,1,8),(3927,1,9),(4898,1,10),(4455,1,11),(4797,1,12),(0x92bdd,1,52),(2518,2,2),(4063,2,3),(2943,2,4),(4050,2,5),(3557,2,6),(5406,2,7),(4158,2,8),(2828,2,9),(4571,2,10),(5344,2,11),(3502,2,12),(0x2ce23,2,13),(0x3cdd0,2,50),(0x1e3d7d,2,52),(2045,3,3),(4265,3,4),(4085,3,5),(4102,3,6),(4121,3,7),(4068,3,8),(4124,3,9),(4081,3,10),(4058,3,11),(4123,3,12),(0x3307b,3,15),(0xa8198,3,16),(0x9c897,3,33),(0x3ef252,3,36),(0x3fa72,3,39),(0x1d5c6,3,40),(22896,3,43),(0xff43a,3,44),(0x2ea398,3,47),(0x56484,3,48),(0x1aebca,3,50),(3176,4,4),(4402,4,5),(4098,4,6),(2339,4,7),(4392,4,8),(5253,4,9),(3508,4,10),(2825,4,11),(4753,4,12),(2068,5,5),(4589,5,6),(3652,5,7),(4128,5,8),(4293,5,9),(4032,5,10),(4118,5,11),(4318,5,12),(2790,6,6),(4395,6,7),(4515,6,8),(4989,6,9),(3590,6,10),(4487,6,11),(3255,6,12),(2960,7,7),(3654,7,8),(3526,7,9),(4839,7,10),(4546,7,11),(4406,7,12),(2036,8,8),(4299,8,9),(3982,8,10),(4010,8,11),(4282,8,12),(2884,9,9),(3413,9,10),(2606,9,11),(4426,9,12),(0x12e406,9,24),(89404,9,32),(0x188ded,9,39),(4538,9,43),(0xdb2de,9,45),(0x219f6f,9,47),(0x1af900,9,51),(2175,10,10),(4673,10,11),(3731,10,12),(3244,11,11),(3304,11,12),(2019,12,12),(0xad7bc,13,35),(33748,13,43),(0x93140,14,35),(0xc0ac4,15,35),(0x1c982,17,35),(0x3c683,17,45),(0x1b66c,17,50),(0x6f480,20,35),(0x1f141,20,47),(0x83baf,21,35),(0x4f459,23,35),(0x1338d2,24,35),(0xe5967,24,51),(0xa33b5,24,52),(0x101426,26,35),(2770,26,40),(0x292f3,27,35),(1952,29,51),(58709,30,35),(0xe91ea,30,52),(0xda2eb,32,51),(0xae55c,33,35),(14603,35,42),(100,38,43),(12784,38,47),(36241,38,51),(0x20311,39,52),(27258,40,53),(34404,43,45),(7949,43,51),(0x1a31c,43,52),(0x26ef4d,44,51),(0x2d9cd,45,47),(44350,45,48),(0x2814b,46,50),(0x140a19,47,51),(0x1d1fe,47,52),(70935,47,53),(0x8eaf3,48,50),(0x1462bc,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(6103,![0,0,1,0,0,-1,-2,-4,-1,0,2,0,3]),(45,![3,-6,-30,0,26,4,24,-20,4,40,-13,-34,9]),(66693,![1,-1,-2,0,0,1,-1,3,1,0,1,-2,-4]),(59,![18,16,-3,0,11,-14,-40,-2,-14,-2,9,-29,19]),(975,![10,-5,-30,0,40,11,-1,-40,11,6,-21,1,-11]),(91,![10,18,-25,0,13,14,-15,21,14,2,-19,7,-40]),(772,![16,3,8,0,-3,-11,-40,10,-11,-2,25,-18,-3]),(933,![0,30,11,0,-29,-10,10,10,-10,-12,20,40,-11]),(291,![5,-36,6,0,31,1,-17,-40,1,-35,15,38,-24]),(0x1ad43,![2,0,-2,0,0,0,1,4,0,1,-1,0,-4]),(214,![25,-3,-21,0,-1,1,7,40,1,11,-11,-1,-37]),(12178,![1,2,3,0,-4,-2,-3,4,-2,-1,3,1,1]),(521,![8,25,34,0,-40,-24,-25,37,-24,-9,34,12,7]),(43126,![0,0,0,0,0,1,-2,-2,1,1,2,4,-4])]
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
theorem conclusion : AffineWireTree.Solves t887 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N887

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve887 : AffineWireTree.Solves t887 goal := N887.conclusion
theorem solve886 : AffineWireTree.Solves t886 goal := N886.conclusion
theorem solve885 : AffineWireTree.Solves t885 goal := AffineWireTree.combine t885 l885 goal solve886 solve887
theorem solve884 : AffineWireTree.Solves t884 goal := N884.conclusion
theorem solve883 : AffineWireTree.Solves t883 goal := N883.conclusion
theorem solve882 : AffineWireTree.Solves t882 goal := N882.conclusion
theorem solve881 : AffineWireTree.Solves t881 goal := AffineWireTree.combine t881 l881 goal solve882 solve883
theorem solve880 : AffineWireTree.Solves t880 goal := N880.conclusion
theorem solve879 : AffineWireTree.Solves t879 goal := AffineWireTree.combine t879 l879 goal solve880 solve881
theorem solve878 : AffineWireTree.Solves t878 goal := N878.conclusion
theorem solve877 : AffineWireTree.Solves t877 goal := N877.conclusion
theorem solve876 : AffineWireTree.Solves t876 goal := AffineWireTree.combine t876 l876 goal solve877 solve878
theorem solve875 : AffineWireTree.Solves t875 goal := N875.conclusion
theorem solve874 : AffineWireTree.Solves t874 goal := AffineWireTree.combine t874 l874 goal solve875 solve876
theorem solve873 : AffineWireTree.Solves t873 goal := AffineWireTree.combine t873 l873 goal solve874 solve879
theorem solve872 : AffineWireTree.Solves t872 goal := AffineWireTree.combine t872 l872 goal solve873 solve884
theorem solve871 : AffineWireTree.Solves t871 goal := N871.conclusion
theorem solve870 : AffineWireTree.Solves t870 goal := N870.conclusion
theorem solve869 : AffineWireTree.Solves t869 goal := N869.conclusion
theorem solve868 : AffineWireTree.Solves t868 goal := AffineWireTree.combine t868 l868 goal solve869 solve870
theorem solve867 : AffineWireTree.Solves t867 goal := N867.conclusion
theorem solve866 : AffineWireTree.Solves t866 goal := AffineWireTree.combine t866 l866 goal solve867 solve868
theorem solve865 : AffineWireTree.Solves t865 goal := N865.conclusion
theorem solve864 : AffineWireTree.Solves t864 goal := AffineWireTree.combine t864 l864 goal solve865 solve866
theorem solve863 : AffineWireTree.Solves t863 goal := N863.conclusion
theorem solve862 : AffineWireTree.Solves t862 goal := N862.conclusion
theorem solve861 : AffineWireTree.Solves t861 goal := AffineWireTree.combine t861 l861 goal solve862 solve863
theorem solve860 : AffineWireTree.Solves t860 goal := N860.conclusion
theorem solve859 : AffineWireTree.Solves t859 goal := AffineWireTree.combine t859 l859 goal solve860 solve861
theorem solve858 : AffineWireTree.Solves t858 goal := AffineWireTree.combine t858 l858 goal solve859 solve864
theorem solve857 : AffineWireTree.Solves t857 goal := AffineWireTree.combine t857 l857 goal solve858 solve871
theorem solve856 : AffineWireTree.Solves t856 goal := N856.conclusion
theorem solve855 : AffineWireTree.Solves t855 goal := N855.conclusion
theorem solve854 : AffineWireTree.Solves t854 goal := N854.conclusion
theorem solve853 : AffineWireTree.Solves t853 goal := AffineWireTree.combine t853 l853 goal solve854 solve855
theorem solve852 : AffineWireTree.Solves t852 goal := N852.conclusion
theorem solve851 : AffineWireTree.Solves t851 goal := AffineWireTree.combine t851 l851 goal solve852 solve853
theorem solve850 : AffineWireTree.Solves t850 goal := N850.conclusion
theorem solve849 : AffineWireTree.Solves t849 goal := AffineWireTree.combine t849 l849 goal solve850 solve851
theorem solve848 : AffineWireTree.Solves t848 goal := N848.conclusion
theorem solve847 : AffineWireTree.Solves t847 goal := AffineWireTree.combine t847 l847 goal solve848 solve849
theorem solve846 : AffineWireTree.Solves t846 goal := N846.conclusion
theorem solve845 : AffineWireTree.Solves t845 goal := AffineWireTree.combine t845 l845 goal solve846 solve847
theorem solve844 : AffineWireTree.Solves t844 goal := N844.conclusion
theorem solve843 : AffineWireTree.Solves t843 goal := N843.conclusion
theorem solve842 : AffineWireTree.Solves t842 goal := AffineWireTree.combine t842 l842 goal solve843 solve844
theorem solve841 : AffineWireTree.Solves t841 goal := AffineWireTree.combine t841 l841 goal solve842 solve845
theorem solve840 : AffineWireTree.Solves t840 goal := AffineWireTree.combine t840 l840 goal solve841 solve856
theorem solve839 : AffineWireTree.Solves t839 goal := N839.conclusion
theorem solve838 : AffineWireTree.Solves t838 goal := AffineWireTree.combine t838 l838 goal solve839 solve840
theorem solve837 : AffineWireTree.Solves t837 goal := N837.conclusion
theorem solve836 : AffineWireTree.Solves t836 goal := AffineWireTree.combine t836 l836 goal solve837 solve838
theorem solve835 : AffineWireTree.Solves t835 goal := AffineWireTree.combine t835 l835 goal solve836 solve857
theorem solve834 : AffineWireTree.Solves t834 goal := N834.conclusion
theorem solve833 : AffineWireTree.Solves t833 goal := N833.conclusion
theorem solve832 : AffineWireTree.Solves t832 goal := AffineWireTree.combine t832 l832 goal solve833 solve834
theorem solve831 : AffineWireTree.Solves t831 goal := N831.conclusion
theorem solve830 : AffineWireTree.Solves t830 goal := AffineWireTree.combine t830 l830 goal solve831 solve832
theorem solve829 : AffineWireTree.Solves t829 goal := N829.conclusion
theorem solve828 : AffineWireTree.Solves t828 goal := N828.conclusion
theorem solve827 : AffineWireTree.Solves t827 goal := AffineWireTree.combine t827 l827 goal solve828 solve829
theorem solve826 : AffineWireTree.Solves t826 goal := AffineWireTree.combine t826 l826 goal solve827 solve830
theorem solve825 : AffineWireTree.Solves t825 goal := N825.conclusion
theorem solve824 : AffineWireTree.Solves t824 goal := N824.conclusion
theorem solve823 : AffineWireTree.Solves t823 goal := AffineWireTree.combine t823 l823 goal solve824 solve825
theorem solve822 : AffineWireTree.Solves t822 goal := N822.conclusion
theorem solve821 : AffineWireTree.Solves t821 goal := AffineWireTree.combine t821 l821 goal solve822 solve823
theorem solve820 : AffineWireTree.Solves t820 goal := AffineWireTree.combine t820 l820 goal solve821 solve826
theorem solve819 : AffineWireTree.Solves t819 goal := AffineWireTree.combine t819 l819 goal solve820 solve835
theorem solve818 : AffineWireTree.Solves t818 goal := AffineWireTree.combine t818 l818 goal solve819 solve872
theorem solve817 : AffineWireTree.Solves t817 goal := AffineWireTree.combine t817 l817 goal solve818 solve885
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
    have v565 : Valid t565 x := by
      refine push_valid 38 t1 ⟨negLinear l1, true⟩ x v1 ?_
      change 0 < evalLinear (negLinear l1) x
      rw [evalLinear_neg, e1]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e565 : evalLinear l565 x = signedMass w 3470 := eval_mask w 3470 l565 (by decide +kernel)
    have v643 : Valid t643 x := by
      refine push_valid 38 t565 ⟨negLinear l565, true⟩ x v565 ?_
      change 0 < evalLinear (negLinear l565) x
      rw [evalLinear_neg, e565]
      exact neg_pos.mpr (hneg 3470 (by decide))
    have e643 : evalLinear l643 x = signedMass w 4819 := eval_mask w 4819 l643 (by decide +kernel)
    have v644 : Valid t644 x := by
      refine push_valid 38 t643 ⟨l643, false⟩ x v643 ?_
      change 0 ≤ evalLinear l643 x
      rw [e643]
      exact hpos 4819 (by decide)
    have e644 : evalLinear l644 x = signedMass w 3779 := eval_mask w 3779 l644 (by decide +kernel)
    have v692 : Valid t692 x := by
      refine push_valid 38 t644 ⟨negLinear l644, true⟩ x v644 ?_
      change 0 < evalLinear (negLinear l644) x
      rw [evalLinear_neg, e644]
      exact neg_pos.mpr (hneg 3779 (by decide))
    have e692 : evalLinear l692 x = signedMass w 4691 := eval_mask w 4691 l692 (by decide +kernel)
    have v730 : Valid t730 x := by
      refine push_valid 38 t692 ⟨negLinear l692, true⟩ x v692 ?_
      change 0 < evalLinear (negLinear l692) x
      rw [evalLinear_neg, e692]
      exact neg_pos.mpr (hneg 4691 (by decide))
    have e730 : evalLinear l730 x = signedMass w 6332 := eval_mask w 6332 l730 (by decide +kernel)
    have v731 : Valid t731 x := by
      refine push_valid 38 t730 ⟨l730, false⟩ x v730 ?_
      change 0 ≤ evalLinear l730 x
      rw [e730]
      exact hpos 6332 (by decide)
    have e731 : evalLinear l731 x = signedMass w 3667 := eval_mask w 3667 l731 (by decide +kernel)
    have v817 : Valid t817 x := by
      refine push_valid 38 t731 ⟨negLinear l731, true⟩ x v731 ?_
      change 0 < evalLinear (negLinear l731) x
      rw [evalLinear_neg, e731]
      exact neg_pos.mpr (hneg 3667 (by decide))
    exact solve817 x (fun j => hw.nonneg _) (weights_mass w hw) v817
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
