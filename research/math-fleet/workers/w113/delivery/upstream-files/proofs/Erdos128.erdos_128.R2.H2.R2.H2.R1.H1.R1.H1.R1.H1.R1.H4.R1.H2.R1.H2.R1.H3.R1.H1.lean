import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
def t3090 := AffineClosure.positive t3089 l3089
def l3090 : Linear 13 := ![1,-1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t4450 := AffineClosure.negative t3090 l3090
def l4450 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t5302 := AffineClosure.negative t4450 l4450
def l5302 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t5303 := AffineClosure.positive t5302 l5302
def l5303 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5304 := AffineClosure.positive t5303 l5303
def l5304 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5305 := AffineClosure.positive t5304 l5304
def l5305 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5306 := AffineClosure.positive t5305 l5305
def l5306 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,1]
def t5307 := AffineClosure.positive t5306 l5306
def l5307 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t5308 := AffineClosure.positive t5307 l5307
def l5308 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t5309 := AffineClosure.positive t5308 l5308
def t5310 := AffineClosure.negative t5308 l5308
def t5311 := AffineClosure.negative t5307 l5307
def t5312 := AffineClosure.negative t5306 l5306
def l5312 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t5313 := AffineClosure.positive t5312 l5312
def l5313 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5314 := AffineClosure.positive t5313 l5313
def t5315 := AffineClosure.negative t5313 l5313
def l5315 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t5316 := AffineClosure.positive t5315 l5315
def l5316 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t5317 := AffineClosure.positive t5316 l5316
def l5317 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t5318 := AffineClosure.positive t5317 l5317
def l5318 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5319 := AffineClosure.positive t5318 l5318
def t5320 := AffineClosure.negative t5318 l5318
def l5320 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t5321 := AffineClosure.positive t5320 l5320
def l5321 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t5322 := AffineClosure.positive t5321 l5321
def t5323 := AffineClosure.negative t5321 l5321
def t5324 := AffineClosure.negative t5320 l5320
def t5325 := AffineClosure.negative t5317 l5317
def l5325 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t5326 := AffineClosure.positive t5325 l5325
def l5326 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t5327 := AffineClosure.positive t5326 l5326
def t5328 := AffineClosure.negative t5326 l5326
def l5328 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t5329 := AffineClosure.positive t5328 l5328
def t5330 := AffineClosure.negative t5328 l5328
def t5331 := AffineClosure.negative t5325 l5325
def t5332 := AffineClosure.negative t5316 l5316
def t5333 := AffineClosure.negative t5315 l5315
def t5334 := AffineClosure.negative t5312 l5312
def l5334 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t5335 := AffineClosure.positive t5334 l5334
def l5335 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t5336 := AffineClosure.positive t5335 l5335
def l5336 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t5337 := AffineClosure.positive t5336 l5336
def t5338 := AffineClosure.negative t5336 l5336
def t5339 := AffineClosure.negative t5335 l5335
def t5340 := AffineClosure.negative t5334 l5334
def l5340 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t5341 := AffineClosure.positive t5340 l5340
def t5342 := AffineClosure.negative t5340 l5340
def l5342 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t5343 := AffineClosure.positive t5342 l5342
def t5344 := AffineClosure.negative t5342 l5342
def t5345 := AffineClosure.negative t5305 l5305
def l5345 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5346 := AffineClosure.positive t5345 l5345
def t5347 := AffineClosure.negative t5345 l5345
def l5347 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t5348 := AffineClosure.positive t5347 l5347
def t5349 := AffineClosure.negative t5347 l5347
def t5350 := AffineClosure.negative t5304 l5304
def l5350 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t5351 := AffineClosure.positive t5350 l5350
def l5351 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t5352 := AffineClosure.positive t5351 l5351
def l5352 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,1,-1,1]
def t5353 := AffineClosure.positive t5352 l5352
def l5353 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5354 := AffineClosure.positive t5353 l5353
def l5354 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t5355 := AffineClosure.positive t5354 l5354
def t5356 := AffineClosure.negative t5354 l5354
def t5357 := AffineClosure.negative t5353 l5353
def t5358 := AffineClosure.negative t5352 l5352
def l5358 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5359 := AffineClosure.positive t5358 l5358
def t5360 := AffineClosure.negative t5358 l5358
def t5361 := AffineClosure.negative t5351 l5351
def l5361 : Linear 13 := ![1,-1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t5362 := AffineClosure.positive t5361 l5361
def l5362 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t5363 := AffineClosure.positive t5362 l5362
def t5364 := AffineClosure.negative t5362 l5362
def l5364 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5365 := AffineClosure.positive t5364 l5364
def t5366 := AffineClosure.negative t5364 l5364
def l5366 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1,1]
def t5367 := AffineClosure.positive t5366 l5366
def t5368 := AffineClosure.negative t5366 l5366
def t5369 := AffineClosure.negative t5361 l5361
def l5369 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t5370 := AffineClosure.positive t5369 l5369
def t5371 := AffineClosure.negative t5369 l5369
def l5371 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5372 := AffineClosure.positive t5371 l5371
def t5373 := AffineClosure.negative t5371 l5371
def l5373 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5374 := AffineClosure.positive t5373 l5373
def t5375 := AffineClosure.negative t5373 l5373
def t5376 := AffineClosure.negative t5350 l5350
def l5376 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t5377 := AffineClosure.positive t5376 l5376
def l5377 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5378 := AffineClosure.positive t5377 l5377
def l5378 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5379 := AffineClosure.positive t5378 l5378
def t5380 := AffineClosure.negative t5378 l5378
def l5380 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t5381 := AffineClosure.positive t5380 l5380
def l5381 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,-1]
def t5382 := AffineClosure.positive t5381 l5381
def t5383 := AffineClosure.negative t5381 l5381
def t5384 := AffineClosure.negative t5380 l5380
def t5385 := AffineClosure.negative t5377 l5377
def l5385 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t5386 := AffineClosure.positive t5385 l5385
def t5387 := AffineClosure.negative t5385 l5385
def l5387 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t5388 := AffineClosure.positive t5387 l5387
def t5389 := AffineClosure.negative t5387 l5387
def t5390 := AffineClosure.negative t5376 l5376
def l5390 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t5391 := AffineClosure.positive t5390 l5390
def l5391 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5392 := AffineClosure.positive t5391 l5391
def t5393 := AffineClosure.negative t5391 l5391
def l5393 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5394 := AffineClosure.positive t5393 l5393
def l5394 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t5395 := AffineClosure.positive t5394 l5394
def t5396 := AffineClosure.negative t5394 l5394
def t5397 := AffineClosure.negative t5393 l5393
def l5397 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t5398 := AffineClosure.positive t5397 l5397
def l5398 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t5399 := AffineClosure.positive t5398 l5398
def t5400 := AffineClosure.negative t5398 l5398
def t5401 := AffineClosure.negative t5397 l5397
def t5402 := AffineClosure.negative t5390 l5390
end W113Vega13.C00

namespace W113Vega13.C00.N5309
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5309
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5309.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,86168,0x200100111100,[.raw 2 0x3fdf55f 35 0x12b0201af35323401c82f192e032a0228019622141d32160a14280e280d320c02f71b]⟩,⟨2,0x4fb3a,0x100100111200,[.raw 2 0x37df57f 8 0x12b020134020904]⟩,⟨2,18526,0x1011010100112,[.raw 2 0x1d777d7 19 0x5341422021d021802160215020e0f0f013602]⟩,⟨2,0x68035,0x100101011002,[.raw 2 0x37ddd7f 19 0x1360205341422021d021802160215020e0f0f]⟩,⟨2,0x22ddc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5309.length) := [(33340,0,0),(66511,0,1),(66500,0,2),(66406,0,3),(66320,0,4),(66027,0,5),(66298,0,6),(66298,0,7),(66466,0,8),(66530,0,9),(66489,0,10),(66733,0,11),(66622,0,12),(33257,1,1),(66346,1,2),(66360,1,3),(66474,1,4),(66381,1,5),(66509,1,6),(66404,1,7),(66432,1,8),(66428,1,9),(66471,1,10),(66392,1,11),(66360,1,12),(0x27587,1,20),(0x1ed9c0,1,34),(0x26ba40,1,36),(33356,2,2),(66534,2,3),(66244,2,4),(66133,2,5),(66126,2,6),(66376,2,7),(66514,2,8),(66627,2,9),(66400,2,10),(66802,2,11),(66800,2,12),(33251,3,3),(66412,3,4),(66381,3,5),(66332,3,6),(66436,3,7),(66476,3,8),(66497,3,9),(66416,3,10),(66544,3,11),(66564,3,12),(0x241f62,3,36),(0x65d7c,3,53),(33256,4,4),(66722,4,5),(66666,4,6),(66506,4,7),(66380,4,8),(66282,4,9),(66487,4,10),(66215,4,11),(66213,4,12),(0xf6c127,4,34),(0x622362,4,54),(33589,5,5),(66925,5,6),(66637,5,7),(66347,5,8),(66184,5,9),(66481,5,10),(65805,5,11),(65965,5,12),(33396,6,6),(66552,6,7),(66335,6,8),(66201,6,9),(66421,6,10),(65913,6,11),(65970,6,12),(33248,7,7),(66420,7,8),(66391,7,9),(66438,7,10),(66284,7,11),(66312,7,12),(87148,7,54),(33239,8,8),(66488,8,9),(66416,8,10),(66547,8,11),(66509,8,12),(33280,9,9),(66388,9,10),(66693,9,11),(66654,9,12),(33185,10,10),(66334,10,11),(66338,10,12),(33493,11,11),(66924,11,12),(33469,12,12),(0xf61cd,12,50),(0x4709b,13,24),(0x19b6d,13,43),(0x11c692,14,52),(0x35a50,16,50),(85015,16,51),(20287,16,53),(45824,17,24),(0x317d0,17,43),(0x23585,19,50),(0xb3b6b,20,36),(0x32132,20,43),(78405,20,45),(0xa7663,20,50),(0xa7025,20,51),(0x3d863,20,53),(0xc296d,21,43),(28767,22,46),(0x88ceb,22,47),(14816,22,51),(13463,23,24),(0x1e222,23,43),(45997,24,28),(0x4ce5f,24,30),(17144,24,38),(26155,24,39),(0x10afba,24,46),(0x6075d,24,50),(0xa4f87,24,54),(0x2adfe,25,29),(0x84796,26,53),(45116,27,29),(46639,29,30),(0x3ab08,29,32),(38660,29,37),(21010,29,38),(0x89a8e,29,44),(0xf09c8,29,46),(68338,29,47),(0x84549,29,51),(0xa41cc,29,52),(0x4341c,29,54),(23472,30,43),(0x2819f,30,53),(93690,31,43),(0xd28e7,32,46),(0x1056ee,32,52),(0x578830,34,46),(0x4f4836,34,51),(0x18c14d,34,52),(0x84513,35,46),(69367,36,45),(0x54d73e,36,54),(2313,38,43),(67969,38,52),(2654,38,53),(32361,39,53),(0x18956,43,46),(0x23ae32,43,51),(40212,43,53),(0x1354d7,44,51),(0x128047,45,47),(0xa3f51,46,46),(0x40b40b,46,52),(0x159f17,46,54),(0x20ac6b,47,47),(0x6395f,47,50),(0xd5005,47,51),(0x1973de,47,53),(0xd6621,50,50),(0x135fc1,50,53),(0x764a5,50,54),(0x14b8d3,51,53),(0x25909b,51,54),(0xbd1a2,52,52),(0x141b3e,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(53301,![1,-4,2,-3,-3,2,3,-4,1,2,-1,-1,1]),(148,![17,-3,24,7,-17,-40,-32,-10,7,17,-4,38,34])]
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
theorem conclusion : AffineWireTree.Solves t5309 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5309

namespace W113Vega13.C00.N5310
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5310
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5310.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1b00543e9e193207e8,0x200100111100,[.raw 2 0x3fdf55f 32 0x12b021936019635193401af2f042a012832220a1d32160a0e280d320c02ac19]⟩,⟨2,0x14df315aff2807e868,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3c92b59f225cf6be2,0x100101010021,[.raw 2 0x37dddfd 10 0x1320224040136020304]⟩,⟨2,0x165df84ceb63b0b1a4,0x1011010200110,[.raw 2 0x1d77fd7 12 0x136020131012e012b020008]⟩,⟨2,0xccb4a5dbda5468d58,0x120101011001,[.raw 2 0x37ddd7d 6 0x13102013602]⟩,⟨2,0x19ba9b88935c4782e4,0x110102011001,[.raw 2 0x35dfd7d 21 0x13102053405320f2e052d0a2b04180415020e1411]⟩,⟨2,0x2d4b0346b4cc329afe,0x101001010021,[.raw 2 0x377ddfd 10 0x1320201360224020306]⟩,⟨2,0x1c9a30bf5864d3b72,0x1011010200111,[.raw 2 0x1d77fd5 23 0x5341422021d021802160215020e0f0f0131012e012b06]⟩,⟨2,0x4aa5bbd3b1296aba8,0x1011012000111,[.raw 2 0x1d77fd5 12 0x1340209040131012e012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5310.length) := [(0x2f6552eebdee3d52c,0,25),(0x315d0216cadb1ba42,0,41),(0x6cdb697f30cc19bb0c,12,48),(0x127af9332052eda9c30,12,53),(0x239724f28bd7e0164c,13,24),(0x152526bdc427f30c50,13,36),(0x53a374ae6cfaa3eb58,13,47),(0xe9f4f6d077dd6e4fa,13,50),(0x24e0ced61e4b24b56c,14,22),(0x9cd47e4e6e0a08def8,14,36),(0xaa61657f512d2e5e4,14,50),(0x5c87a811d1207ffa14,14,52),(0x5945dd9f0ab8321660,15,36),(0x5582fb8469e12a7580,15,43),(0x2072efc9da864fb8fe,15,47),(0x23b569e3f54c86e40e,15,52),(0xa04319f37b8a71cd6,16,45),(0x2ba4fd2fa4326313c4,16,47),(0x10991256f8d0533b0e,16,53),(0x295dcc8e14294b7598,17,36),(0x11b21a6ba8af4a82a,17,43),(0x3a2a71cc809e65e37c,18,24),(0x4201898d2b57a5cbc,18,32),(0x8c471ef647f66bcd90,18,34),(0x2dd803c24b9a909564,18,35),(0xcef9f986db99e3ec34,18,43),(0x45b9c5ab195cc22136,18,46),(0x9f8f05eef2a7e22e7c,18,52),(0x33b5b694c45e993c0,20,20),(0x47df7e75bb70a8268,20,22),(0x347d60eeec67d8b42c,20,45),(0x1b753d184f11721cee,20,49),(0x587699cb07763780,21,42),(0xf24c146ea27ed3e68,22,22),(0x1bf0435e36fa9be464,22,24),(0x8c03ba30f3763d068c,22,34),(0x3c41d851a0d7a02ed4,22,36),(0x8863798179ce5968,22,40),(0x3a446d90666d105e32,22,47),(0x91e136092e2da1cda0,22,53),(0x41bf6b4ae9e53b6ec,23,24),(0x1367aa892b5d4975a0,23,29),(0x82fec003d63477808,24,25),(0x1026ee66ad2d677454,24,29),(0x1f3ff89cf155fb790,24,39),(0x305033f08096803f6,24,40),(0x4e7077c8489e96c108,24,46),(0x3b0831d9035db26368,24,47),(0x12a36383cff2611b60,24,50),(0x4d9475a48f53eee42,24,53),(0x28c77a9c3c464b6610,25,43),(0x1cb930a45164bf9f22,25,52),(0x177540bb1284fd2a7c,27,45),(0x1665c372838a182da0,29,36),(0x2232dd3ba97b1e7192,29,45),(0x27f05e1e89dfdc6d30,29,46),(0xe8212b4184ef38ab4,29,47),(0x5a0b57c102bdff742,30,49),(0x81f3d6df37b8832d6,31,43),(0x104acdb495c628260,32,42),(0xb53c84d1224367810,32,43),(0x104040136d23660e84,33,36),(0x26818ea1b7b1efa286,33,47),(0x35fd79ea28772fa56c,34,45),(0x9a2852d3eb5c05216c,35,52),(0x8b55473879717ef18,36,38),(0x52dd0b7bf2f95e9f4,38,49),(0xe67f5ddde461ffdec,40,49),(0xe14882e43e3958bb1,40,50),(0x28db55c677621e53d,40,52),(0x1b1420a30992d2e54,41,50),(0x6ff65f586883a8179,42,46),(0x319d526aaadf7031c,42,52),(0x37f3c251b475b57697,43,43),(0x9651f5770cb570f0e1,43,52),(0x2eb38e847c3539feb7,43,53),(0x61eb17cc62b1a77e0d,47,51),(0x5d710101372619d7d1,47,53),(0x15222dab2e5d7c5b5b4,48,50),(0x7b19230f4ade7d7a9,48,53),(0x140edc747511d22d42f,50,50),(0x2b30a231e77ec0aa0e,50,52),(0x905fd9691cef1aad9e,53,53)]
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
theorem conclusion : AffineWireTree.Solves t5310 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5310

namespace W113Vega13.C00.N5311
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5311
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5311.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,85617,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x3d64f,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,27387,0x100100211100,[.raw 2 0x37dfd5f 24 0x12b0201963401962e0429012832220a1d321c3216029311]⟩,⟨2,0x5e348,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020135020c04]⟩,⟨2,46340,0x1011011000211,[.raw 2 0x1d75ff5 8 0x134020904012b02]⟩,⟨2,92008,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,2379,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,3640,0x1001010100112,[.raw 2 0x1f777d7 8 0x135020c04013102]⟩,⟨2,33208,0x110101011200,[.raw 2 0x35ddd7f 8 0x133020135020c04]⟩,⟨2,72085,0x1011010200111,[.raw 2 0x1d77fd5 23 0x5341422021d021802160215020e0f0f0131012e012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5311.length) := [(3846,0,0),(7608,0,1),(7114,0,2),(7042,0,3),(6570,0,4),(7145,0,5),(7330,0,6),(7635,0,7),(6381,0,8),(7138,0,9),(7301,0,10),(7279,0,11),(7362,0,12),(3808,1,1),(7214,1,2),(6808,1,3),(6519,1,4),(7283,1,5),(7424,1,6),(7737,1,7),(6120,1,8),(7239,1,9),(7074,1,10),(7083,1,11),(7358,1,12),(3548,2,2),(7487,2,3),(7300,2,4),(7264,2,5),(7201,2,6),(7205,2,7),(7175,2,8),(7307,2,9),(7192,2,10),(7082,2,11),(7094,2,12),(3628,3,3),(7312,3,4),(7033,3,5),(7041,3,6),(6960,3,7),(7843,3,8),(7069,3,9),(7434,3,10),(7776,3,11),(7017,3,12),(0x2ef68,3,29),(4114,4,4),(7269,4,5),(6996,4,6),(6538,4,7),(8735,4,8),(7286,4,9),(7128,4,10),(7182,4,11),(7133,4,12),(0xc55a8,4,36),(3790,5,5),(7400,5,6),(6901,5,7),(7025,5,8),(7107,5,9),(7325,5,10),(6763,5,11),(7178,5,12),(3822,6,6),(7042,6,7),(6490,6,8),(7041,6,9),(7071,6,10),(7235,6,11),(6895,6,12),(4055,7,7),(6416,7,8),(7516,7,9),(6913,7,10),(7123,7,11),(7605,7,12),(4987,8,8),(7232,8,9),(7637,8,10),(7225,8,11),(7543,8,12),(3823,9,9),(6878,9,10),(6950,9,11),(7291,9,12),(4056,10,10),(7180,10,11),(7458,10,12),(0x54754,10,18),(0x316e1,10,20),(0x57e20d,10,36),(0xfc766,10,45),(0x411056,10,47),(4120,11,11),(6624,11,12),(4061,12,12),(0xf5318,12,45),(0x2d41bb,12,50),(0x1ef95c,12,52),(70082,13,18),(51553,13,24),(0x68283,13,36),(0x1a3f7,13,47),(21907,14,50),(91450,15,20),(0x47808,15,22),(5542,15,24),(0x43502,15,50),(76512,15,53),(71849,16,24),(94459,18,46),(0x28bb3,18,51),(66329,18,52),(35193,20,48),(32379,20,49),(0x4f382,20,51),(0x6a1b7,22,29),(67578,22,34),(17909,23,29),(0x56933,24,29),(0xff836,24,34),(0xca633,24,46),(0x668f6,24,47),(0x10d51b,24,49),(0x5600d,24,50),(15692,29,29),(29383,29,36),(0x6d82c,29,45),(0x13bf3c,29,46),(0x153fb6,29,47),(0x132150,29,49),(0xb0886,29,50),(0xdece0,29,52),(0x2d396,32,36),(0xdbe8cd,34,36),(0x1a4f70,34,49),(0x40c5af,34,50),(0x7e444,34,52),(0x1326c6,34,53),(0x1a9f7a,36,46),(0x148fa7,36,48),(0x12d70f,36,49),(0x4d389,36,50),(0x75757f,36,51),(50022,36,52),(1191,38,45),(12677,40,50),(3960,42,46),(0x188910,43,46),(0x1a771f,43,50),(0x6824c,43,53),(0x206fa,45,52),(93684,46,47),(0x9c3d9,46,53),(0x3d711,47,50),(0xfd49c,47,51),(0x19fc29,47,52),(0x8c2a1,48,50),(0x2a1da,50,50),(0x6255f,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(29067,![1,-3,-4,0,0,-2,3,4,2,-1,-1,-1,0]),(6139,![16,26,2,-25,-30,5,-3,38,-40,20,-7,-33,28]),(39540,![1,0,-1,3,-1,-4,-3,4,1,1,0,4,1]),(667,![13,3,-14,35,-9,-40,-28,36,15,9,1,36,9]),(3213,![0,1,1,0,1,-1,0,-2,0,-1,0,1,4]),(561,![25,19,-6,-3,-35,2,14,4,-40,-25,23,11,5]),(0x26dbf,![0,1,-3,4,1,-1,-1,1,0,0,0,0,0]),(790,![2,9,-26,40,8,-11,-7,10,0,4,-2,3,-2]),(2938,![2,-5,12,17,-14,12,-9,-13,-9,2,40,0,-25]),(1939,![5,11,2,-2,-14,-3,13,7,-40,3,-22,15,-25])]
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
theorem conclusion : AffineWireTree.Solves t5311 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5311

namespace W113Vega13.C00.N5314
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5314
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5314.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x26d83669a628,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020536053105300a2e052c0a240a22021d021606151415]⟩,⟨2,0x6b4d3f40b8f0,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b02053605350530052f052e052c0a240a22021d0216060e1417]⟩,⟨2,0x113bc06b6ff8,0x110101020111,[.raw 2 0x35ddfd5 12 0x1320224020a020208013602]⟩,⟨2,0x3a4fe4c4640,0x1001020111000,[.raw 2 0x1f7f57f 10 0x13602012c0224020206]⟩,⟨2,0x767007f7a8,0x1001010121100,[.raw 2 0x1f7775f 12 0x13602020401320224020a06]⟩,⟨2,0x6b6e76dd358,0x110101002111,[.raw 2 0x35ddfd5 8 0x12d020004013602]⟩,⟨2,0x139f9ea8e24,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1fe06055cb1c,0x110101002110,[.raw 2 0x35ddfd7 8 0x12d020136020004]⟩,⟨2,0x14defb148406,0x101001020011,[.raw 2 0x377dff5 12 0x1320201360224020a020208]⟩,⟨2,0x23663d880290,0x110121000111,[.raw 2 0x35ddfd5 10 0x12c0224020206013602]⟩,⟨2,0x52855afad41c,0x110102011001,[.raw 2 0x35dfd7d 8 0x13102012e020204]⟩,⟨2,0x2b58b017ddba,0x111001020011,[.raw 2 0x357dff5 12 0x132020a0401360224020206]⟩,⟨2,0x90546c9c694,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201360224020206]⟩,⟨2,0x109f98fc4140,0x1011010121100,[.raw 2 0x1d7775f 12 0x136020a0202060132022404]⟩,⟨2,0x8d66741fa8c,0x1001012100110,[.raw 2 0x1f777d7 8 0x12e020204013102]⟩,⟨2,0x5c345b75630,0x1010110121100,[.raw 2 0x1dd775f 12 0x1360224020a020208013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5314.length) := [(0x869ea47324828,0,10),(0xaa8881a2f8794,0,34),(0x10fb01a273258,2,34),(0x1d5e783cfc28,2,42),(0x2dbce53db55c4,2,52),(0x387f388d9880,10,18),(0x3a32830f4c78,10,22),(0x172c1217c6180,10,45),(0x52de4f7d7b428,10,49),(0xa7ef625e1fb0,12,50),(0x2ccd8973ad94,13,22),(0xba00911bcdc0,13,36),(0x80eba82f0c0,13,45),(0x7552399f9240,13,47),(0x70606a3eb630,14,14),(0x218c24c0f7a84,14,36),(0xeac75ba1cbc,14,43),(0xf7df384a210c,14,45),(0x690e767604d8,14,53),(0x106d451943cc,15,22),(0xcae2598f700,16,22),(0xab295f879130,16,36),(0x6f582b1b49c6,16,43),(0x55aafaffe4ac,16,45),(0x10b83c26cc56c,17,36),(0xabb040b74df4,18,36),(0x47472f560ffa,18,51),(0x15299eaac4874,21,46),(0x9cbf6ab44d4,22,22),(0xab0a224f784c,22,35),(0x9b8e4b9360aa,22,51),(0xfb121d12716,22,53),(0x4edfb7d38c46,22,54),(0x4af605c9d204,24,34),(0x8d338654878,24,42),(0x48d018524424,24,47),(0x47e07ffd5ca8,24,52),(0x3edee9acb064,24,53),(0x713b86f4ee48,24,54),(0x1a70c8e2542a,25,43),(0x4b939da3387a,26,43),(0x2e8fcae1471c,26,53),(0x1025844965a74,29,45),(0x19a7a6aa9a51c,29,46),(0x2529483f9a8,29,47),(0x2b42b7f77d498,32,36),(0x6a53a9d7b0b0,33,45),(0xc1cac53fdc1e,33,47),(0x7d67f6f8a738,33,53),(0x4b610baa1a52e,34,50),(0x76e2ebfa0ccc,35,36),(0x29a5f464b4c58,35,43),(0x24ef46292c424,35,45),(0x76e0180a97e4,35,50),(0x38e53515b1a,36,39),(0x78904bf7b98,36,40),(0x3a16f64d5d626,36,47),(0x3f6c1dd0baf4c,36,53),(0x187f14de2a,42,43),(0x24cacb0a2e8,42,50),(0xff0c0df81d8,42,51),(0x4071a5b1b9d8,43,43),(0x27da63dc6380c,43,46),(0xb84940b0af30,45,45),(0xe67fcb73e0dd,47,50),(0x35390e80f5f8,47,51),(0x29d2a481667d4,47,54),(0x33009b50a7b4c,48,50),(0xd28431b8f686,49,51),(0x1971633f75814,50,50),(0x28938d0b6351b,51,52),(0xf54b3f3f0c2,53,53),(0x385250855926c,53,54)]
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
theorem conclusion : AffineWireTree.Solves t5314 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5314

namespace W113Vega13.C00.N5319
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5319
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5319.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x28e5d452e7944690e,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b0205370a35052f052e0a2c0a240a220416040e020d1915]⟩,⟨2,0x183f311813c8282e,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b0205370a310f2e052c0a240a22021904160415140a1915]⟩,⟨2,0x17f2ee79f99c5b230,0x210101011000,[.raw 2 0x3dddd7f 23 0x13a020537052f052e0a2b0a241422021a0216060e0f13]⟩,⟨2,0x77d60b6d012cc23a,0x110101012000,[.raw 2 0x35dddff 23 0x13a0205380536052f052e052b021a021806160a0c0f13]⟩,⟨2,0x1aa8d675efe1eb7fe,0x110102000111,[.raw 2 0x35dffd5 21 0x136020a3a0538052e0a23021904180216020e0a11]⟩,⟨2,0x1d01c277815858c,0x1001012111000,[.raw 2 0x1f7757f 21 0xa3a0538052e0a23021904180216020e0a11013602]⟩,⟨2,0xc9f52264c819e24,0x1001010102111,[.raw 2 0x1f777d5 23 0x5380536052f052e052b021a021806160a0c0f13013a02]⟩,⟨2,0x1bb1818be6399b10,0x1011011200011,[.raw 2 0x1d75ff5 25 0x5370a310f2e052c0a240a22021904160415140a1915012b02]⟩,⟨2,0x4a8a476670048646,0x100102011001,[.raw 2 0x37dfd7d 10 0x13802012e020a020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5319.length) := [(0x27cade4e1aa77b94,2,42),(0x5b88b143806011da,10,39),(0x11bc6528524c5d51c,13,20),(0xab8092a9c9984748,13,22),(0x66176309ffadd31c,13,26),(0xd360e380f1d6b9a8,13,36),(0x4d63806a8ebb6eeac,13,47),(0x4df48936e44228a68,13,53),(0x539e859fc093a42c0,13,56),(0x163062ab5b450e390,14,14),(0x146c2f14d057a8b9c,14,20),(0x60c1f042531dccb8,14,24),(0x41e3c45c2a53bb80,14,29),(0x2e21fd6dc0c1b3b4,15,20),(0x19cec32bc0292c04,15,36),(0x44ef9bdc6dcbaf10,15,46),(0x8a60c6c2b4fb8bb8,15,50),(0x1f0fa0aa6be75a8d0,16,26),(0x82e46bc3bb6485d2,16,57),(0x32308edebb8f957c,17,29),(0x93881480d78ba30c,17,43),(0x88384c5d74299d3c,18,24),(0xd4bf3c700225f808,18,58),(0x2835b1c792dd2ea8,21,36),(0x14bc578600d0c56,21,42),(0x9108cc5586b9bbc,21,55),(0x62126670e454f60c,22,22),(0x3cda82149437a43c,22,24),(0x2ed890ea284d1430,22,29),(0x8453659b2569bf6,22,40),(0xed71a77df32682a2,22,56),(0x520f79ab07914b7e8,23,34),(0x30b25eac4d24fd2dc,23,58),(0x1fda151052540814,24,24),(0x2d96b5acda6e8600,24,25),(0x297f96a72309c00a,24,39),(0x23d4a35674dc7580,24,40),(0x2797fb82240ed8a12,24,46),(0x14b7c322449fc6d5a,24,47),(0x15ca61d6b6074c920,25,25),(0x3766f23cd1e17168,25,29),(0x3d8fa4c8b9642ec4,26,26),(0xa777deedb7a84d84,26,29),(0x43d773ac39b6243bc,26,34),(0x1e386cf7029d4fce,26,50),(0x25cb1b3e91e00ba4c,26,52),(0x1a989bf604e73c902,26,56),(0xc09013ac815b9cc0,28,34),(0x14c5d98629f3b9fd0,29,35),(0x1cfa3fc6d40451a6,29,38),(0x136c20de6bf3b7646,29,46),(0x7d79652cd4e6f5b6,29,47),(0x114ef0f76fe400ea0,30,34),(0xcbaeafaaa9ba5c4c,31,58),(0x6092c0c19aafa7a34,32,34),(0x1c94721c03d6929b4,32,36),(0x25b0eb7fd0e856e28,32,46),(0x1025273926e352c2,32,52),(0x15308ea9ee8ece702,32,54),(0xdd4ac6378603330e,32,56),(0xaef4a748882e4480,33,43),(0x16f9de507a0518ec,33,50),(0x182c220e411ef4a,33,53),(0x1e37bc59f783cd5a,34,38),(0x72292c77cda182b0,34,39),(0x1df7bd04d60897b2,34,40),(0x1073061672b8d1e28,36,38),(0xc161107208f7a5,38,47),(0x3e0299073d1958bb,39,51),(0x2b76df9c29b1c73f,39,54),(0xd06c0343db9484f,39,58),(0xca625a597f45a32,40,50),(0x92d0b2f852b37b6,40,58),(0x2564eb0552286014,42,51),(0x1f31eed9d4900063,42,54),(0x2441d816cc413577,42,57),(0x11bbf082644133b09,43,43),(0x15df1b8a6f7fce881,47,51),(0x513e62b6ea8be4812,51,52)]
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
theorem conclusion : AffineWireTree.Solves t5319 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5319

namespace W113Vega13.C00.N5322
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5322
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5322.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x673a607dd0ebd1ad9770,0x210101010001,[.raw 2 0x3ddddfd 23 0x13c0205350532052f052e0a2b021804160210020e0a13]⟩,⟨2,0x4f850ac5e1fbde6552aa,0x110201010001,[.raw 2 0x35fddfd 25 0x13c020a3a0a390a38052f052e021a02180c14021302101e15]⟩,⟨2,0x2f66ab73de449781046a,0x100101011002,[.raw 2 0x37ddd7f 8 0x13802013a020a04]⟩,⟨2,0x48ff0e762fb51787f2a8,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b020f3c053728352d2f0a2e012a0a22121602140210060e0e0d5a19]⟩,⟨2,0x181edae83d8ae2277dc0,0x100100211100,[.raw 2 0x37dfd5f 17 0x12b02053c19311e2e01290c160a15370d]⟩,⟨2,0x258f3d1ae229fe64a4c6,0x110101011200,[.raw 2 0x35ddd7f 6 0x13302013a02]⟩,⟨2,0x46bf3a4eaf283c0fc86c,0x101002010011,[.raw 2 0x377fdf5 17 0x132020f3c0a390a2e021806160210050d]⟩,⟨2,0x3bd1d388d2e64b0f5b68,0x110102001110,[.raw 2 0x35dff57 21 0x12d020a3c0538052e0a23021904180216020e0a11]⟩,⟨2,0x16573669073aba4a0264,0x110201001110,[.raw 2 0x35fdf57 23 0x12d020f3c0532052f052e0a240a22061804160a0c0a13]⟩,⟨2,0x103c79c1781aa3119ce4,0x100101210000,[.raw 2 0x37dddff 26 0x13c012e012b06012a01290128012701261421141a461601af11]⟩,⟨2,0xaa4fb67a6372c5ff6d8,0x1001010100211,[.raw 2 0x1f777f5 6 0x13a02013302]⟩,⟨2,0xab8a373ab8319ad0ca6,0x1001010101112,[.raw 2 0x1f77757 25 0x233a053923380532052e01270a1a0218121602104615013c02]⟩,⟨2,0x5f88e5331700155eea2,0x201011000011,[.raw 2 0x3f75ff5 25 0x12f02053c053b0a350a2b1422022002180216040e0a0c1415]⟩,⟨2,0x21379672b3ebb7cc6894,0x1010112101100,[.raw 2 0x1dd775f 17 0xf3c0a390a2e021806160210050d013202]⟩,⟨2,0x257bd76839de1bd37958,0x1001011200011,[.raw 2 0x1f75ff5 21 0x53c053a1e38232e012a0a190c163c0f0133022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5322.length) := [(0xe99877a763fa3662472,4,40),(0x4d303b327c4733ceb30,7,40),(0xb31b888ec4b2f3f9f64,10,40),(0x18fd789c728cacd7face,10,42),(0x1df9202c3c0bfccf85a8,13,14),(0x1e6b277fca8736bc904,13,31),(0x11e39ff4ddf646a6b92,13,40),(0x8be138515e83f338eb46,13,55),(0x4512594ba0f44947308a,13,56),(0x27a46bd917f9f290c1e8,14,14),(0x350e9557912828b76ad0,14,16),(0x2094c0331011ddfaa0e4,14,20),(0x6144a15bc75f70fab10,14,22),(0x2a1be1022cac5198b7d4,14,31),(0x1f581e2fe6f54fdf1164,15,16),(0x2ce4c9024f6bc055750,15,22),(0x31d129ab5dd741c80cb4,15,26),(0x174e3f2958f86321714,15,31),(0x350867a6bce1610279e,15,40),(0x68e4c12660da2b96d1e2,15,43),(0x29c7120acfbbeaf2f70,15,47),(0xd180b192d4ec4806dc22,15,56),(0x22325d57d52b2ec937d0,16,16),(0x585f2e9406c403b70820,16,26),(0x316b083529dee4667a8,16,33),(0x1bbfb4348a0a3a33b926,16,43),(0x2856835ec51b55521598,17,43),(0x970d84054ebc9cd4cd0,18,25),(0xffe4ae35b6595dbadca,18,59),(0x883b289d8c6a905061ba,19,57),(0xaa7b63ac497d034b1f8,20,39),(0x4406b33128bd554f0e8,21,42),(0x107bb5afd5a48422b178,22,22),(0x6b773d7ee1aed226c1c,22,38),(0x99c46cd49d0d5d17a80,22,40),(0x5c95fd8da9e22b7e20ae,23,50),(0x14afb4c3efe2723b07b4,23,52),(0x2ec04c6804ad14b26484,24,25),(0x223f814953e2bbd0c398,24,28),(0x8871266dbcb5239bdc,24,29),(0xc24b2097b284b8c36b0,24,38),(0x97068b170006db6a6b4,24,39),(0x1b242f32ba3f972b082,24,41),(0x1241aca4d615cfb918a0,24,52),(0xce29c10017d82477074,25,25),(0x1331d23f898c1d76ce,25,40),(0xde12e7786fba648de98,27,29),(0x903294e9d895418f20,29,31),(0x13495be523061aacbf2,29,39),(0xa7bbbbecdeb4ea46c6e,30,43),(0xddc7cbc9bca70d1fb60,31,44),(0xc2698781f3b4a4e095c,32,32),(0xa33f90521f723969b46,32,43),(0x3346bfc44b26e05940a2,32,56),(0x3ea91ca1024012231406,33,47),(0xb5154b86fcfed102ee36,33,56),(0x14bba3ac5805da748b70,34,38),(0x6f210fc62a4bc4d922e,34,42),(0x287c95080da34a222346,35,42),(0x46f5dceb1d1faec53a9c,36,38),(0xd34313442b792455532,38,47),(0xfeee18b48a640911cee,38,56),(0x4673cda26870e11deef,39,45),(0x2fd0fc2fdbc5234d629b,39,51),(0x290f44e1a31b7b50f8a,39,59),(0x95acdd39de293ca8384,39,60),(0x1179cb062c92e5ba9e5,40,53),(0x3e2d9774b4ac2f7db3d,40,59),(0x179d25b4c56d4b4ca150,40,60),(0x26093786063231bc21fd,41,46),(0xb15022f124b7f683372,41,47),(0x6d1812574b20c06a47b,41,56),(0x16c7489df919febebba5,41,57),(0x3f167ef1e034296b5ea,41,60),(0x31e9504e7a5e454b54b,42,46),(0xeb15a722e808e4acee0,42,59),(0xe11fb44e767e4b5fe08,42,60)]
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
theorem conclusion : AffineWireTree.Solves t5322 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5322

namespace W113Vega13.C00.N5323
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5323
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5323.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x6c5765d65c51900f0dbe,0x110101010021,[.raw 2 0x35dddfd 10 0x1320224020a06013c02]⟩,⟨2,0xa144cc3566762e93e6ce,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b0205370a35052f052e0a2c0a240a220416040e020d1915]⟩,⟨2,0x73b349e998db4936ebde,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b0205370a310f2e052c0a240a22021904160415140a1915]⟩,⟨2,0x83044f0ed6af173792e,0x100101010021,[.raw 2 0x37dddfd 10 0x132022404013c020a04]⟩,⟨2,0x39328e5fa92dc8c9aff6,0x100101011002,[.raw 2 0x37ddd7f 8 0x13802013a020a04]⟩,⟨2,0xb77f4cf9ea3ab9c22afc,0x101001010021,[.raw 2 0x377ddfd 10 0x13202013c0224020a06]⟩,⟨2,0x186a3b404b5a63c45052,0x111001010021,[.raw 2 0x357ddfd 10 0x132020a04013c022404]⟩,⟨2,0x4ccc8b9acc898a95cc,0x110100211100,[.raw 2 0x35dfd5f 25 0x1330222040a380537052f0f2e0a240a220219041604151913]⟩,⟨2,0x71413eec99a5a2ee1f32,0x110101011200,[.raw 2 0x35ddd7f 6 0x13302013a02]⟩,⟨2,0x209950dfebb1365a9c00,0x110102011100,[.raw 2 0x35dfd5f 23 0x133020a380537052f0f2e0a240a220219041604151913]⟩,⟨2,0x3222ebdbab5cdea4658e,0x1001010100211,[.raw 2 0x1f777f5 6 0x13a02013302]⟩,⟨2,0x1de7c5ea98e0b8e1958c,0x1001010101120,[.raw 2 0x1f7775f 10 0x13c0201320224020a06]⟩,⟨2,0x3fb677cd6d65f88f474,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x29b371f3659ddab3c714,0x100101012001,[.raw 2 0x37dddfd 8 0x13802013c020a04]⟩,⟨2,0x41640170b031bef0b06,0x110101012001,[.raw 2 0x35dddfd 6 0x13102013c02]⟩,⟨2,0x16e8eaf02788b607498c,0x110101211000,[.raw 2 0x35ddd7f 12 0x1330131012e022208013a02]⟩,⟨2,0x1285800d797a25359312,0x1011011200011,[.raw 2 0x1d75ff5 25 0x5370a310f2e052c0a240a22021904160415140a1915012b02]⟩,⟨2,0x1a7ddb2931e4d6b3942e,0x100102011001,[.raw 2 0x37dfd7d 10 0x13802012e020a020206]⟩,⟨2,0x10e8ccb9b88c16d7d4aa,0x1000110101120,[.raw 2 0x1fd775f 10 0x13c0224040132020a04]⟩,⟨2,0xe1138c73c02fcb69d10,0x101011000021,[.raw 2 0x3775ffd 6 0x12f02013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5323.length) := [(0x347919fe34a1d3ba04c2,4,40),(0x4d55b48066e180d51b28,10,40),(0x448733f98a365f23fcc6,10,42),(0x4fed057403df51018214,13,13),(0x89695d3179c3713aafa4,13,53),(0xbc07c893701f2805af96,13,56),(0x3c0a44aa9d12225e8894,14,14),(0x287320973fc569a73e30,14,16),(0x126fcae03488de83bc4c,14,22),(0xea4835defaa4e8c21e4,14,31),(0x19bf47bc948d1d498a9c,14,53),(0x35d9a5b1aae91e524590,15,16),(0xa4f9e197289c7d7f34a6,15,43),(0x6238482921ef86edf5a0,15,47),(0x1654ccddcbc1a5bef99fa,15,50),(0x2cdf5f12e8cf2d7af1440,15,56),(0x52baaf90aef2ec1c07ec,16,16),(0x8dda1058675d29c9c2dc,16,22),(0x1967c1d09fb74b7c1734,17,56),(0x593f384d785cbf8d3d14,19,36),(0x654f8e135e9edcbe3130,19,43),(0x8deae4e3582d492210cc,19,57),(0x2172636e12b322ec9b0c,20,20),(0x2bc3a3e31322e499c100,20,22),(0x28a0bf4f8e2a1efe27a8,20,53),(0x17b8cb2aa933197accc0,21,21),(0x364583497dc41de41a4,21,24),(0xa66b3216bb5f6802b74,21,42),(0x3c0eac55cca05b4c7e34,22,22),(0x2b004d5f5abdedbb7aa,22,42),(0x2e4fa0e87c6b6fe719b4,23,29),(0x21ae302a000d3c61cc7c,24,28),(0xbb1df0b033fb118a03d0,24,35),(0x11234d4278055c08ec9c,24,39),(0xde78a54dc477a7c517c,24,40),(0x7c8ef2465e161ce37a86,24,44),(0xee0ac4689290e1c3926,24,46),(0x1dd52385527f271b1a18,24,48),(0x82de47a0ae4b5fdffa82,24,50),(0x1489e009c19e8683f3d8,24,53),(0x45876e5ec94f1e4ab5ac,25,25),(0xc382033e3f09e7cb45b4,25,29),(0xfd24dd0ff41658c48de,25,40),(0x42f1560745de4b2d54be,25,52),(0x31745ea3caf55d03b90,25,55),(0xd3a511c1fdd3462e34d4,26,43),(0x71570b9a3dc701968ee8,26,47),(0x83bd51364442c8b205a8,26,55),(0xbb9a969555c8e0dea4dc,26,56),(0x364ee74cdd7248467a98,27,51),(0x193dce6fd887ed67b456,27,53),(0x33606dc515d255a22b38,28,36),(0x7f225780b960ad885838,29,29),(0x5cab3933dec25bc08674,29,31),(0x9e926475a328a5b5b3ba,29,46),(0x84ec8f1f3c6cf3257e72,29,53),(0x2d26d3e00ab7cb147a9a,31,47),(0x754ed9202641172c7874,32,32),(0xf5a225335b2c6dc24670,33,47),(0xd54de0ed892c36cbbc30,33,53),(0x2814c800b9bb65143ce8,33,55),(0x24d4d7f6302f6ace0f180,33,56),(0x6645e5e340927e36be8a,36,38),(0x2a8da279dc7245b93cec,36,39),(0x223f6f4ca3510f5f1cea,36,41),(0x3173ef114a44af7aa5b0,36,42),(0xacb2a3cac7ea592420a,38,56),(0x2c2e70b7594c7f17b83d,39,51),(0x4a0b8c76040c016f13f,39,53),(0x6266bba78190870bfb1,40,59),(0x393d96f2d88481208675,41,57),(0x4ba6f7d969fd79db228,42,59)]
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
theorem conclusion : AffineWireTree.Solves t5323 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5323

namespace W113Vega13.C00.N5324
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5324
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5324.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xc6999ea77b201dbe906,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b02053b0530052e021d02160210020e020d0f11]⟩,⟨2,0x6f1b14f9fcde755085e,0x201001010011,[.raw 2 0x3f7ddf5 29 0x13202143b0a360f350a24142204200618061602150810040f0a0c2319]⟩,⟨2,0x60bc0a3623272ce7d96,0x110100211100,[.raw 2 0x35dfd5f 29 0x133022204053b2338053705362d2e012a0a240a220e19101602155017]⟩,⟨2,0xac14005e7530d2d71da,0x100101011002,[.raw 2 0x37ddd7f 8 0x13802013a020a04]⟩,⟨2,0xcf84595bb9ca79fb034,0x110101011200,[.raw 2 0x35ddd7f 6 0x13302013a02]⟩,⟨2,0x86f1b79a7f7bcc0424e,0x101002010011,[.raw 2 0x377fdf5 23 0x13202053b05350533052e142402200218041602150a13]⟩,⟨2,0x7c6c74ceb45af253c04,0x1001010100211,[.raw 2 0x1f777f5 6 0x13a02013302]⟩,⟨2,0x15b2415f8877dcf4e666,0x100102010011,[.raw 2 0x37dfdf5 23 0x132022404053b05350533052e02200218041602150a11]⟩,⟨2,0x292f3a3d121a2d8754,0x100101211000,[.raw 2 0x37ddd7f 12 0x131012e012b06013a020a04]⟩,⟨2,0x5bf0cac7899687de68,0x110101211000,[.raw 2 0x35ddd7f 12 0x1330131012e022208013a02]⟩,⟨2,0x19c74c3847b770db09a,0x1200110101100,[.raw 2 0x1fd775f 27 0x193b0539052e142b1e240220041806160810320c23150132020a04]⟩,⟨2,0x149ee0f4c381003a278,0x1011210100011,[.raw 2 0x1d777f5 23 0x53b052e14240a22041d021804160a0c0a0a0a13013902]⟩,⟨2,0x92afc1db58cc8af7d2a,0x1001011200011,[.raw 2 0x1f75ff5 29 0x53b2338053705362d2e012a0a240a220e191016021550170133022204]⟩,⟨2,0x376c425ea9405dc71d8,0x1011012101100,[.raw 2 0x1d7775f 23 0x53b05350533052e02200218041602150a110132022404]⟩,⟨2,0x295b85b66851da472ac,0x210101001110,[.raw 2 0x3dddf57 12 0x12d02013b0222020c020408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5324.length) := [(0x3a6136a3bea5a6681b6,4,40),(0x1e2b3bb06f417764c96,10,38),(0x5bfdefa85bcd8d3c412,10,40),(0x2ec17ac53476e90cbd8,10,42),(0x548d41a5018c7574894,13,20),(0xa275a761617f452ea58,13,22),(0xe98d7e8e3bc9e1416c,13,24),(0x6e0dbd1d9cfba93fc9e,13,48),(0x51ba31d8149a3a06924,13,53),(0x11b62ea0da00025a48da,13,56),(0xbfc7eef5b195e3465c2,13,59),(0x79404346f8560f9b1f8,14,14),(0x2b12f2edef420ebfe74,14,16),(0xdfb6b3077aa32178ec,14,22),(0xcd2f2a5c14d9b5e7690,15,15),(0x2147f9198d2c4eed778,15,22),(0xcd9cc886067ed35ab38,15,43),(0x101c2f8faf6e96eb42,15,48),(0x74b3f1c69e87293e2da,15,56),(0x61ed69333059ae7af16,15,59),(0x449598087452166fb60,16,16),(0x1ec5e4371beeac5fd7f8,16,22),(0x3179fce777ae4812446,16,48),(0x2f71a952bdb47cf9f8e,16,53),(0x1421182ee0affa27ad60,16,57),(0x4673d63c4045c8dcdb4,18,24),(0x653cb59764e5d75c038,18,26),(0x4a3694bdffabc5c52a8,19,53),(0x33a0a2d67c8510112d8,20,29),(0x1a3cc3e20cc13f0fef6,20,46),(0x46e7bfadc087e34c76c,20,50),(0xb0219796a0ae7628242,20,59),(0x67f670962f8c3645f54,21,21),(0x9bb0e17a955cde9341c,21,29),(0x19c2fa1d635c184f076,21,46),(0x115ef6a3b4ebeeb75900,22,26),(0x33f301b832f83da39dc,22,27),(0x29673a41341ba52bee8,23,46),(0x542af8289029a9f9df0,24,25),(0x25338c73f290760a968,24,28),(0x72c71d209343b275e80,24,32),(0xe4e13f607fd2dee862,24,38),(0xee05afdf234ec532b2,24,39),(0x1f58977244ce6cb154c,24,40),(0x3f1589a85659af62fd0,26,48),(0xde52c1c4dd0cf17214e,26,55),(0x32d7a4460ee53396f34,26,56),(0x1d0497ca9aff97575f02,26,59),(0x2e5b4f5184023dc138,29,38),(0xe0cfc995a0dbb8d1bc,29,39),(0x4a3694bdffabc5c52a8,31,53),(0xc73c9a7283ae375f760,32,32),(0x3c818ca0f8b4f1de90,32,41),(0x3aa22c37cb092dba35c8,33,53),(0x42c0247c92fff75bc66e,33,59),(0x12014bd230c6304cb14,35,40),(0x2c38fd4bb264a485a20,35,42),(0x81bf28395f5d995520a,36,38),(0x1a91c994a3c1c67ad24,36,39),(0x1f1dfef693910ee0fdc,36,42),(0xd7cb0177de7a6f193e,38,59),(0x459b18bf418494429b,39,45),(0x294b654db98b4c2266,39,46),(0x476e3d3ae7b6c653d3,39,51),(0x7ebcb560abac4e930b,39,53),(0x29d4bf81c02e43e5a3f,39,57),(0x220f0540dad4a87d414,40,50),(0xa15f3e4528cc902bf7,40,51),(0xf36bfdfce107f6428d,41,46),(0x53e7ed6c0adcb9c003b,41,53),(0x30956ef00a657c8c882,41,57),(0x60e4adda179ac928eb2,41,59),(0x1d16687f2a169cf41cb,42,46),(0x1dbc5337f09fd7f349a,42,58)]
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
theorem conclusion : AffineWireTree.Solves t5324 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5324

namespace W113Vega13.C00.N5327
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5327
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5327.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x98825f1596fff263e2a,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b021e39053519301e2f01270c0e0a0d550f]⟩,⟨2,0x12b76161758d42a35814,0x100100211100,[.raw 2 0x37dfd5f 17 0x12b021e3905311e2e01280a210c153c0d]⟩,⟨2,0x1496e85201058ed837ac,0x101001020011,[.raw 2 0x377dff5 10 0x13202013b0224020206]⟩,⟨2,0x82a9cb727f46418d718,0x110201000111,[.raw 2 0x35fdfd5 19 0x13602053b05390a38052e021d061802100f0f]⟩,⟨2,0x6ed13b92455d29675d2,0x1001210111000,[.raw 2 0x1f7757f 19 0x53b05390a38052e021d061802100f0f013602]⟩,⟨2,0xf80ed991bfe2af09e10,0x100101011002,[.raw 2 0x37ddd7f 8 0x138020139020204]⟩,⟨2,0x6e3314bedb64f04ade4,0x120101011100,[.raw 2 0x37ddd5f 6 0x13302013902]⟩,⟨2,0x7c65658e67f653bc1e2,0x110102011100,[.raw 2 0x35dfd5f 23 0x133020a380537052f0f2e0a240a220219041604151913]⟩,⟨2,0x5239ec1ab14fd178eaa,0x100101020011,[.raw 2 0x37ddff5 10 0x132022404013b020204]⟩,⟨2,0x201d1293f383c128ca,0x1010120111100,[.raw 2 0x1ddf55f 10 0x13b0224020206012f02]⟩,⟨2,0x3fc2c9b1c115e46f840,0x1021010100011,[.raw 2 0x1f777f5 6 0x13902013302]⟩,⟨2,0xca3644ad00423eaf96,0x1001012111000,[.raw 2 0x1f7757f 23 0xf3b14380a33142e0a23021a04180215020e1913013602]⟩,⟨2,0x171f45bb638f0c4408a,0x1011010200111,[.raw 2 0x1d77fd5 23 0x139020204053b1938142e0a2b0a220620021d02101e11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5327.length) := [(0x69f2fe989c356e5a760,13,22),(0xeeac1bdad30f8a39c98,13,47),(0x17c8c9216542e94fb7b0,13,53),(0xe3c32b2318e0126d604,13,56),(0x1080220ed1dc427f4d4,13,57),(0x253f5b99ffafcff205c,14,14),(0x70656c3523ff0680f70,14,15),(0xb6dfb536ac008a706ac,14,16),(0x154048cc4b360881da0,14,22),(0x56333bc3f52dcb92f28,14,24),(0x24ab967a83c283dc884,14,31),(0x49e7bf8203bdaaebd3c,15,22),(0x167b844e47a41e400ec,15,35),(0x135340779733c0221bfa,15,43),(0x1c671c1d97ea5595a968,15,56),(0xa640f7d75c2db6901f4,16,16),(0x3a891c95b91c6bc8d3c,16,22),(0x7392a92188a50642b08,16,26),(0x146c8736e4bf8ec70d8c,16,43),(0x24071d83c1b91e328ad8,16,50),(0x1d553f9ac969c4ef4180,16,56),(0x32337e0937b8c11a5ce,18,43),(0xc300f127a9f5739c352,18,50),(0x77891643c08f2bc521c,19,50),(0x5eadea0662b8cae409c,20,45),(0xdccd0aeb00f75f6522,21,42),(0x4e02d45a90bb2afe3fda,21,57),(0x42a71f5e269478d0774,22,27),(0x6a4155a3b13b68caba8,23,50),(0x113e6668dc363ac5fbe,24,38),(0x1465ac5ecaf5e528f06,24,39),(0x328086a795d738d7f7c,24,40),(0x1bdab5eb225f4b2424,24,42),(0x115b35627a5fd5f32178,24,46),(0x492a5fd057ff5360d08,24,58),(0x1bdaf87f2967d9c109fc,25,46),(0x32337e0937b8c11a5ce,25,55),(0x1092b7cd6655d0427e26,25,57),(0xd9947860df71e6706aa,25,58),(0x261099ba62a36abfc7a,26,47),(0x7f414d300618454da20,26,50),(0x1e85f85f31a137b1f5c0,26,52),(0x1afd3606c3f1dc54f312,26,53),(0xf12da0a8cae179afd28,26,56),(0x546791112b89be577e8,29,29),(0x297a91e333211a255bc,29,33),(0x9dd054971b86cd74468,29,45),(0x1b08351bb5087b81bb98,29,46),(0x32337e0937b8c11a5ce,29,53),(0x28fc5bf4328ec4583fe,30,56),(0x16cbd8574a23d607bb3c,31,50),(0x6340b7f2e0f0fb04f80,32,32),(0x16d3f1d61dcbc6ca0528,32,36),(0x28bf18756d3f2b8e77c,32,43),(0x32b09c3e16d7854f14c,33,47),(0x11c134c3fd5f37b5c188,33,50),(0x452d93704bd85bec6aa8,33,56),(0x1aa636e0c9de9590568a,33,57),(0x178f68d29eca3a078e8,35,41),(0x2ddfe9a28701f8d2404,35,42),(0x385ffefc75afc808eb8,36,38),(0xafeb75e154ee036256e,36,39),(0xe57abaf1c7abc6c0606,36,40),(0x49327de67355b401448,36,42),(0x35c9601778cff5675f2,38,57),(0x92ae59ea0f0a0f7221,39,47),(0x26092da08ade0aa850a,39,50),(0x53b791d012449d5010c,39,51),(0x4549a79b55861f50ce,39,59),(0x9e0cc121419cbb74f,40,43),(0x511a93968af26ee4ee,40,47),(0x45ad5841c15567398c2,40,51),(0x56893e530fe0ce961e7,40,59),(0x18d516e61abc8d989af,41,46),(0x30ecc9dc4b339329b0a,41,50),(0x11b15906206e3df1304,41,53),(0x4ec4b7d531e5d33819a,41,56),(0x2b6e368222e85b590ac,42,51)]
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
theorem conclusion : AffineWireTree.Solves t5327 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5327

namespace W113Vega13.C00.N5329
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5329
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5329.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x38510bfc862f28dd4e0,0x110201010001,[.raw 2 0x35fddfd 30 0x13c023c3b373805370534192f232e0227221a2018441408130c1001e119]⟩,⟨2,0xbd4c28335aa8fc7ade,0x110101010002,[.raw 2 0x35dddff 27 0x13c020a3b0a38052f0a2e052b061a04180e1602120210020e2817]⟩,⟨2,0x858a0c121c2bb1a77d4,0x210101010001,[.raw 2 0x3ddddfd 23 0x13c0205350532052f052e0a2b021804160210020e0a13]⟩,⟨2,0x30663627846fccdd4fa,0x100100211100,[.raw 2 0x37dfd5f 17 0x12b0205391e311e2e01290a160c153c0d]⟩,⟨2,0x6284e8d1f6562d9cc18,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b021e39053519301e2f01270c0e0a0d550f]⟩,⟨2,0x1becaaab155b33492da,0x100101011002,[.raw 2 0x37ddd7f 8 0x138020139020204]⟩,⟨2,0xa7be4c1e6cac2e8b2,0x120101011100,[.raw 2 0x37ddd5f 6 0x13302013902]⟩,⟨2,0x5912d72f00e46936464,0x110102001110,[.raw 2 0x35dff57 21 0x12d020a3c0538052e0a23021904180216020e0a11]⟩,⟨2,0x1880c70099fc2fa235c,0x1001210110001,[.raw 2 0x1f775fd 21 0x53c053b053a0f39053802190618020f0f11012d02]⟩,⟨2,0xa07900ed65f44f17dc,0x1211011000011,[.raw 2 0x1d75ff5 19 0x1e39053519301e2f01270c0e0a0d550f012b02]⟩,⟨2,0x23195650b861316def6,0x1001011200011,[.raw 2 0x1f75ff5 30 0x3c3b143919384b2e02280a231619041816160415020e018c170133022204]⟩,⟨2,0x1782c6128b768368a4,0x1011011200011,[.raw 2 0x1d75ff5 17 0x5391e311e2e01290a160c153c0d012b02]⟩,⟨2,0x21e0b1a31d0ed73052a,0x100101211000,[.raw 2 0x37ddd7f 12 0x131012e012b060139020204]⟩,⟨2,0x25080e4bbf706507c26,0x1001010101112,[.raw 2 0x1f77757 27 0xa3b0a38052f0a2e052b061a04180e1602120210020e2817013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5329.length) := [(0xad83309a5d90676954,13,13),(0x362e342a57d8f609d64,13,16),(0x1a5678ec07fa7dc6070,13,24),(0x3a5052c0dae746ac5c,13,29),(0x2be7efd4acf49a247fc,13,31),(0x8091117951c683e55aa,13,47),(0xf6a6b41880455a8b378,13,55),(0xf66c06987ee865a90e6,13,56),(0x29191d0bcf4a37c5c86,13,59),(0x37d955562ab666925b4,14,14),(0x146089758fde9697e8c,14,16),(0x4ddc0b738d9895b5b94,14,20),(0xe1e884f74e11a5e438,14,22),(0x28ad3b4e05696190b8,14,31),(0x1a7b2548814d11e8d68,14,33),(0xebe8df9bfbb84583dc,15,16),(0x27280c51eb75b540a60,15,20),(0x29e91764182c0292b74,15,26),(0x37124cec8028afe2b14,15,52),(0x748c3fe7387f535a2c,16,16),(0xc03a65ee9dec4f9de8,16,24),(0x43a89ce1a13285aea88,16,26),(0x25fa78e837615b56d90,17,26),(0x277d483a38dfb792b20,17,43),(0xf99607f845833dd9bc,18,24),(0x5bd544e90a42781efa4,18,43),(0x6dbddffc531919310c8,18,51),(0x65b114430d8773e9cc,19,50),(0x32f1af5580a63d94b8,20,38),(0x59290a9c7100e9214b0,20,46),(0xd7034d1ea69662e59c6,21,46),(0x6e23bb9f4dc863b3c84,21,57),(0x445d9dee7a1e1446b88,22,22),(0x514dd2ffaaa718fd88,22,40),(0x312ce3247d560c7d8a8,22,44),(0x420f546987c3766eb6,23,50),(0x39291be0c6967be5998,24,25),(0x49b54882c63c0d7a64,24,38),(0xeb346165f84e96cf9e,24,39),(0x77b17bc7c68ae5156,24,40),(0x911520e270fc6425f4,24,41),(0x1eada6334cc12c5f67e,24,47),(0x2c676797e0c59527e38,24,52),(0x27df7bb621e74bf25fc,25,25),(0x1f6b9c74d42de0c00c,25,53),(0xd8ff2d8ccb0ac877c0,26,26),(0x64f72cc4c7ced26b59c,26,43),(0x33082266843e623a4e2,26,47),(0xa8096bface4569add5a,26,50),(0x3df6410dff814177016,26,53),(0x3d1cbb54af465eaf380,26,56),(0x78ae886b49cc9fcd87c,29,46),(0x7b00c217c506da670ec,30,43),(0x65b114430d8773e9cc,30,52),(0xac1c174f610cc256194,32,59),(0x3313bc6d7d76040cc48,33,47),(0x18ffbf6e7333919eca4,36,38),(0xf8a4a013aad96aef39,38,43),(0x54dd89ee1127d027a2,38,47),(0x6333a5a0d57bffa7e3,38,52),(0x22782adefad8338bde4,38,56),(0x2ef2759b74610aa5d77,38,57),(0xa82e5624a8124f7f2,38,59),(0x98c2528463bf5a5618,39,43),(0xddc884881d1049d938,39,45),(0x4d391badabf65d6eb0,39,50),(0x397c1d61a3c71d05fe3,39,51),(0x5e1123897460dcf8c5,40,51),(0xfcfaf26cc7c2c9e3e3,40,60),(0x1a35601b38c32f3f872,41,46),(0x10c94160c22a32bac53,41,50),(0x5ab8a93f4099f1c072,41,53),(0x3fece654880d8a8025,41,57),(0x3f30435a8d9ca342b0,41,60),(0x1d0fec673bd7176441,42,45),(0x68164a5a78cf9b9d97,42,51)]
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
theorem conclusion : AffineWireTree.Solves t5329 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5329

namespace W113Vega13.C00.N5330
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5330
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5330.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x29dd2caa4cb3aab2c36c8,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b021e39053519301e2f01270c0e0a0d550f]⟩,⟨2,0x93f1fa4fb12e8538ae0c,0x100100211100,[.raw 2 0x37dfd5f 17 0x12b0205391e311e2e01290a160c153c0d]⟩,⟨2,0x15496db9538ccabecaf5a,0x110101010021,[.raw 2 0x35dddfd 10 0x1320224020a06013c02]⟩,⟨2,0x24868321678c72d72ef6c,0x101001010021,[.raw 2 0x377ddfd 10 0x13202013c0224020a06]⟩,⟨2,0x6ddaeebf89e6509906e4,0x120101011100,[.raw 2 0x37ddd5f 6 0x13302013902]⟩,⟨2,0x18822df64667116752f0a,0x110102011100,[.raw 2 0x35dfd5f 28 0x133023c3b143919384b2e02280a231619041816160415020e018c17]⟩,⟨2,0xd18fc85377c7b451e49e,0x100101011002,[.raw 2 0x37ddd7f 8 0x138020139020204]⟩,⟨2,0x11252f655e5910bbaf16,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1cd8f2902fe3a45011c8,0x1021010100011,[.raw 2 0x1f777f5 6 0x13902013302]⟩,⟨2,0x8a488e08908f53e5e94e,0x100101012001,[.raw 2 0x37dddfd 8 0x13802013c020a04]⟩,⟨2,0x8b4bb45c931ebcd9bb0,0x110101012001,[.raw 2 0x35dddfd 6 0x13102013c02]⟩,⟨2,0xbaa93be0415e452f2c08,0x100101211000,[.raw 2 0x37ddd7f 12 0x131012e012b060139020204]⟩,⟨2,0x2ed692d82f93fa858c56,0x1001010101120,[.raw 2 0x1f7775f 10 0x13c0201320224020a06]⟩,⟨2,0x8f91e423219330c8185c,0x1001010102011,[.raw 2 0x1f777f5 10 0x13c0139013806013302]⟩,⟨2,0xe776d6c60671b7738874,0x102101010001,[.raw 2 0x37dddfd 8 0x13a02013c020a04]⟩,⟨2,0x5a6187d0b7a9e1d1fff4,0x1011011200011,[.raw 2 0x1d75ff5 17 0x5391e311e2e01290a160c153c0d012b02]⟩,⟨2,0xf6034377852df14b696,0x1010110101120,[.raw 2 0x1dd775f 10 0x13c0224020a06013202]⟩,⟨2,0xb332bb97a936807cb994,0x1000110101120,[.raw 2 0x1fd775f 10 0x13c0224040132020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5330.length) := [(0x4df8a3e65f6d3b168356,4,40),(0x137908477692575045bb4,13,13),(0x7f6e23bf9a4c845ad5ac,13,24),(0x19719bdb2a1e475216254,13,47),(0x2fc573c6cf058b41f35cc,13,53),(0x44803858c12a92a23626,13,55),(0x2d9078c859c4435919a5a,13,56),(0x1289327d28736ee28ab64,14,14),(0x4b81f406b005b5d19434,14,16),(0x209477d95c69c885534c,14,24),(0x26be4a8512f28ae80a3c,14,26),(0x24caf55a751d5ce7274,14,31),(0x112c978fe7a6508438cf8,15,26),(0x40ebbf1941cbb36f3eee2,15,43),(0x17775db7d24b62a2051e2,15,47),(0x1364e1997ad85f2c9bf42,15,50),(0x846b6316ab71158506452,15,56),(0xd90a23feb8b51a2b4ee8,16,16),(0x11e1e97ae4c1a2e7c88c4,16,22),(0xba2446addb05a2c591c,16,26),(0xbcc4e210b80e468bf282,17,56),(0x1183e8561b21830ba7c12,17,59),(0x1a3fe00bced523b1beb7c,18,43),(0x11d00ee6503e6d3170a4,19,25),(0x122fe6362bb0d41cb1b18,19,36),(0x4cf06e9dfacd653bbb14,20,20),(0xbcc4e210b80e468bf282,20,53),(0x43dcd621418097e0ac60,21,21),(0x211cbbdd53299578008,21,24),(0x577f511ea48c9dc3e8c,21,42),(0x4d233f3350ea3d6cbe74a,21,57),(0x13ed159d92f5dc6924360,22,22),(0x8bfb70f1a96048b55d7e,23,50),(0x172334a78957af1704520,24,28),(0x9a1034b51236bfda8954,24,32),(0x44a7c7c075757d46a1c0,24,39),(0x1db1b4cf4961eb628918,24,40),(0x25eeb5bfab3f6036a5306,24,50),(0xc6e66ee2432eb51412e0,25,25),(0x265ad3ddab3baecc28c0,25,41),(0xd3c294fd32c61a4e28ac,25,43),(0x34cd9587a77361b40839a,25,52),(0x40721bad7a967b9d3b3f8,25,58),(0x89c0c55fc0c21c5888a6,26,47),(0xc4439535d876fe3e7620,26,53),(0x35251d8857ff7c4104848,26,56),(0x55b9ecfad7bd53aa6b6e,27,47),(0x248b4d9047fce6691ad34,28,36),(0xf95316f108c569912184,29,29),(0xa71a249e704c3425fbdc,29,31),(0x58959c219ebe5571af8,29,46),(0xbbcab1c0518ef9243150,29,53),(0x13bb694b5435e54ce8e88,32,32),(0xcea4ddf4454f4526afe6,32,43),(0x13858bcb9bb051b1f1402,32,59),(0x40c4110628d5e42f7b542,33,47),(0x1395303d72a5e2baa2938,33,53),(0x17eea42732b1e9957edda,33,55),(0x6d280f57a65baa212b25e,33,56),(0x136e0d3c41f3c5d179a8,35,42),(0xbd4be8ff5241c4880f82,36,38),(0xc887c9bd6a62795e18ac,36,39),(0x7bace5153797b9a97166,36,41),(0xc979c49eb0ceb1ce30d8,36,42),(0xf3193e38f2d1c38d02,38,46),(0x14515f59a5e4a2c75f9c,38,56),(0x8072b53e68013bc82509,38,57),(0x1ed88c4edef686f67a56,38,59),(0x999b8c16d97d9dfb118f,39,51),(0x90d53e35aee524cea751,40,51),(0x2e0e5dd6f7f76a83ac5a,41,46),(0x5276e723c194eaee470,41,47),(0x803bb90febb5aa71f4af,41,56),(0x7a5edad33aad4b44b6ae,42,51)]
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
theorem conclusion : AffineWireTree.Solves t5330 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5330

namespace W113Vega13.C00.N5331
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5331
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5331.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x9114e2adf89741a03b2d0738,0x100100211100,[.raw 2 0x37dfd5f 17 0x12b0205391e311e2e01290a160c153c0d]⟩,⟨2,0xb340047603ca0910be689bc4,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b021e39053519301e2f01270c0e0a0d550f]⟩,⟨2,0x123f8ae89eee1c1c1877d46d8,0x101001010021,[.raw 2 0x377ddfd 23 0x13202193a322404210219021702150e140410020f4113]⟩,⟨2,0x4b2e0d68bcf7e22dab8fc186,0x110201000111,[.raw 2 0x35fdfd5 23 0x13602053a0a390a3805350534052e021d08180a071413]⟩,⟨2,0x16422e975517680abc5cd4f6,0x110100211100,[.raw 2 0x35dfd5f 29 0x1390133012b0605390a380537052f0f2e052b0a240219041604151915]⟩,⟨2,0x499c9a319a9aa1c78305fcc0,0x110102011100,[.raw 2 0x35dfd5f 25 0x1330205390a380537052f0f2e052b0a240219041604151915]⟩,⟨2,0x8f59d319737a890c378c237e,0x100101010021,[.raw 2 0x37dddfd 23 0x1320224040a3a05340533052e021d02180416020e0f11]⟩,⟨2,0x4cd04ee38cd86be423bfcdb8,0x1001210111000,[.raw 2 0x1f7757f 23 0x53a0a390a3805350534052e021d08180a071413013602]⟩,⟨2,0x405237b35d3b356c94e9047a,0x100101012001,[.raw 2 0x37dddfd 21 0x138020a3a05340533052e021d02180416020e0f11]⟩,⟨2,0x552b0d9f84468f2c7c1601a4,0x100101011002,[.raw 2 0x37ddd7f 8 0x138020139020204]⟩,⟨2,0xf98d1d15524c120cec6bcf2,0x1210100111000,[.raw 2 0x1ddf57f 12 0x1390135012b06012f020204]⟩,⟨2,0x33e729d9d2b2ac1a85c7ae9e,0x100101211000,[.raw 2 0x37ddd7f 25 0x53a053919380534142e0a2b0620021d020f1e130139020204]⟩,⟨2,0x4dbe2e0821e2e6e55a4a3676,0x1021010100011,[.raw 2 0x1f777f5 6 0x13902013302]⟩,⟨2,0x1ffee48e53452675ec7a5848,0x1011010101120,[.raw 2 0x1d7775f 23 0xa3a05340533052e021d02180416020e0f110132022404]⟩,⟨2,0xc8c467ba7c29f3352595b16,0x1010110101120,[.raw 2 0x1dd775f 23 0x193a322404210219021702150e140410020f4113013202]⟩,⟨2,0x1b4d19b41718df9b44c93ec8,0x1011012100110,[.raw 2 0x1d777d7 19 0x53a052e0220021d02180215020e0a0f013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5331.length) := [(0xfcaf0cd68e40cccaadf247e,7,40),(0x6ceb3635459d1bb29595c6a8,13,13),(0x78c3878977fdf002afccf6fe,13,53),(0x6df7b42e914b3f5242b5cf40,13,55),(0x8cf2f8fbd05b94492cdc5d48,13,56),(0x29380aaa58e51a621e6b8534,14,14),(0xcb9e0f7aff7965537cf639dc,14,16),(0x287de4fbe3b64aa4d3636864,14,26),(0x3d76cf0e3e2199bf479531e8,14,31),(0x160e5290124d29bad50e11390,15,43),(0x12fdb1ed28f11b9caa9fc3b74,15,50),(0x47aa2ffbab17456216f5abb6,15,52),(0x296180bea641c4f14d21e8fa4,15,56),(0x253b945187c6d432d5fefda0,16,16),(0xcdebac25a9e6a72bb9aa7910,16,43),(0x5f4b69ba36c14939ea1c2008,16,50),(0x544cb321005a5b7ec8c34eda,16,53),(0x9fd79f6deb06c6e97c517d88,16,58),(0x29c8324e9625c413f208f3c4,17,43),(0x4d2311db68063fe0a706c0e6,17,55),(0x427d5fe2676a41bad5e436bc,18,36),(0x457296b94747226d82cad854,19,43),(0x5e4e133fae6af53985d5f80,19,55),(0x503b7414a9e1ac49dfbae4ea,19,56),(0x2364597457c6b1fe94c5679c,21,29),(0x8b285ccfc3b1c15d14016c6,21,42),(0xe2e5e67bc96829d628c3c4ba,21,57),(0x5667f5ef97769f5136057430,22,22),(0xae14fe056450744c4a5060,22,31),(0x10b8441284a256a8501035494,22,58),(0x1389ac1c4c5786b3326447638,23,50),(0x7022ab053b2362d2270823c,24,38),(0x1de4cd867e39d4744668166c,24,39),(0x2a3954101afadb0c3a73eada,24,40),(0xbfa5c3fc9b388881a5e21bc,24,42),(0xf11c68df055f3b34af75d6fc,24,46),(0x8a5268c1397bdc69cad99f50,25,25),(0x36ed95823d50ae182a81564,25,29),(0x973236753112e48f6c3bebc,25,40),(0xa13a4b38cfc149c54650fcc,25,42),(0xe8aaa776d88df16bdded73c8,25,52),(0xc3877c28ddc742003d971af2,25,55),(0x1272108b730e7cf97e5036c72,26,43),(0x73a4a1ce2accb6967aef7f3a,26,50),(0x9e6228b2702615aff5beae06,26,53),(0x1c9dfbd5c810a9894bf51b0c,27,29),(0x1c124c829b946f5b28545cb6,27,53),(0xec96e04650dfda7905c211c0,28,36),(0x728f5487de4438c18278d494,29,29),(0x8ca3066e9043b90e48fc20c,29,38),(0xe38d7bb63c338cbd7d2bce12,29,46),(0x2bd386233a400e19549bae1c,31,44),(0x14cd139957e0c84e61c9c112,31,53),(0x7411e35c655afc51349b9c60,32,32),(0xe42c8268332806ad2d210ec,32,42),(0x14e73284db7478a9fe75c16b2,33,47),(0x39f9d506a873d19867d57602,33,52),(0x3cd6e4fc68c204ff8d30f604,33,53),(0x3d821f2bcc6b3e39a1e6620d8,33,56),(0x74389d54346b68849b597010,36,39),(0x3e147d6fd8d0a136d85ea36e,36,42),(0x5c8f9eb9e4cd8fb4ca7a917,38,46),(0x1a07905e79220636ddbbe16f,38,47),(0x225037485e08bee4f9f0f3d4,38,56),(0x300898d748bf3f5d05b8d083,38,57),(0xf25d00da4a47ab9a9f4cc4b,39,45),(0x12458b236190435e4feaffb3,39,51),(0xe2fa3f7afb37994300bd798,39,56),(0x260d3739495b57e46deb4b40,39,58),(0x13c2d3494c30a9e817351367,40,49),(0x11de712672fd0fbab7b07a24,40,51),(0x73b9075b7740bcf6dbb1572,40,56),(0x3b2386a0bff909c8caa498eb,40,58),(0x3f8dd9bf3d9f5a2671369338,41,56),(0x74b22b17fbe0602b2c2c0cb,42,51),(0x1c1a84b3c5c95bd70438feca,42,58)]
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
theorem conclusion : AffineWireTree.Solves t5331 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5331

namespace W113Vega13.C00.N5332
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5332
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5332.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,90716,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b0205370a35052f052e0a2c0a240a220416040e020d1915]⟩,⟨2,0x1a7f5,0x120101011001,[.raw 2 0x37ddd7d 6 0x13102013802]⟩,⟨2,0x28ced,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b0205370a310f2e052c0a240a22021904160415140a1915]⟩,⟨2,0x2f170,0x110102011001,[.raw 2 0x35dfd7d 8 0x13102012e020204]⟩,⟨2,60286,0x110102011100,[.raw 2 0x35dfd5f 8 0x13302012e020004]⟩,⟨2,37843,0x1001012100110,[.raw 2 0x1f777d7 8 0x12e020204013102]⟩,⟨2,23868,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1f123,0x100101010021,[.raw 2 0x37dddfd 10 0x1320224040138020304]⟩,⟨2,0x1fe6b,0x1211011000011,[.raw 2 0x1d75ff5 25 0x5370a35052f052e0a2c0a240a220416040e020d1915012b02]⟩,⟨2,57845,0x101001010021,[.raw 2 0x377ddfd 10 0x1320201380224020306]⟩,⟨2,2947,0x1011010200111,[.raw 2 0x1d77fd5 12 0x1380200040131012e012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5332.length) := [(20470,0,0),(43105,0,1),(41551,0,2),(42185,0,3),(41739,0,4),(41931,0,5),(42442,0,6),(41956,0,7),(42475,0,8),(42509,0,9),(41884,0,10),(42089,0,11),(41562,0,12),(0x1b6ddf,0,56),(20959,1,1),(42690,1,2),(42132,1,3),(42110,1,4),(41864,1,5),(42081,1,6),(42337,1,7),(41872,1,8),(41896,1,9),(42549,1,10),(42496,1,11),(42471,1,12),(20738,2,2),(42490,2,3),(42105,2,4),(42337,2,5),(42231,2,6),(42168,2,7),(42392,2,8),(42407,2,9),(41972,2,10),(41897,2,11),(41516,2,12),(0x20736,2,47),(20942,3,3),(42427,3,4),(41957,3,5),(42039,3,6),(41970,3,7),(42022,3,8),(42029,3,9),(41888,3,10),(42757,3,11),(43222,3,12),(0x50f70,3,15),(0x7a456,3,29),(0x9b76a,3,43),(0x50a25b,3,56),(20999,4,4),(42084,4,5),(42263,4,6),(42353,4,7),(42433,4,8),(42412,4,9),(42330,4,10),(42105,4,11),(41855,4,12),(21207,5,5),(42451,5,6),(42165,5,7),(42321,5,8),(42312,5,9),(42324,5,10),(42033,5,11),(42129,5,12),(21098,6,6),(42156,6,7),(42124,6,8),(42106,6,9),(42188,6,10),(41925,6,11),(42084,6,12),(20972,7,7),(42151,7,8),(42094,7,9),(41805,7,10),(42438,7,11),(42730,7,12),(21044,8,8),(42071,8,9),(42142,8,10),(42312,8,11),(42650,8,12),(20999,9,9),(42156,9,10),(42298,9,11),(42629,9,12),(20842,10,10),(42195,10,11),(42499,10,12),(0x4d1c4,10,47),(20973,11,11),(41564,11,12),(20328,12,12),(0xe44be,12,47),(79896,13,36),(0x187ff,13,47),(0x45681,14,46),(73104,14,47),(63489,14,54),(488,15,22),(0x3d73c,15,36),(0x40ec9,15,47),(0x830b3,17,36),(91442,19,36),(99148,21,50),(0x1e5cc,22,43),(0x9f5a5,22,51),(0x4c544,22,53),(0x6013a,22,56),(20814,24,24),(42381,24,25),(74816,24,29),(0x405c9,24,36),(621,24,38),(8366,24,40),(6611,24,41),(0x67dac,24,46),(0x1fd53,24,47),(0x61e71,24,50),(0xbc01e,24,53),(0x1e8c0,24,55),(1894,25,55),(0x1d849,26,43),(0x9be0a,26,47),(0x33557,26,49),(0x21f76,26,52),(0x50841,26,55),(0x85e3f,29,46),(0xcbef4,29,47),(13630,33,47),(0x242577,35,50),(0x1fd70,36,41),(0xc38b6,36,46),(0x23aa39,36,50),(0x49ad87,36,51),(0x38b19,36,53),(0x119da2,36,55),(0xfe88b,36,56),(7907,38,47),(0xfd5e7,43,43),(0x7468a,43,45),(0x19c33,43,46),(0x2343d,43,56),(0x5fda6,45,53),(0x5e465,46,50),(0x19e95,46,51),(19922,46,54),(0x11fdab,46,56),(0x30249,47,48),(0x926f1,47,51),(0x2277d3,49,50),(0x2830db,49,53),(0x116e0f,50,51),(0x5eb68,50,53),(0x1ddda6,50,55),(0x1aa577,51,52),(0x134882,51,54),(0x76ebe,51,55),(0x31bb8,52,53),(0xe52be,54,56),(0x1b4583,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1328,![3,22,-3,35,1,-40,-31,16,-3,-3,-7,26,16]),(932,![27,-17,23,-20,11,1,-2,-7,-13,-13,-2,16,40]),(0x1999e,![4,2,-4,1,4,3,-2,-1,-1,-1,-3,-2,-1]),(18,![37,18,-40,10,38,30,-20,-8,-14,-14,-30,-18,-7]),(718,![40,-28,15,24,-3,0,-8,25,-2,-2,31,-12,-25])]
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
theorem conclusion : AffineWireTree.Solves t5332 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5332

namespace W113Vega13.C00.N5333
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5333
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5333.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x2908b,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2e20d,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x5b8f4,0x110102011001,[.raw 2 0x35dfd7d 8 0x13102012e020204]⟩,⟨2,0x1c2b2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1d1e5,0x100101010021,[.raw 2 0x37dddfd 23 0x1320224040537053505320a23021802160414020e0f11]⟩,⟨2,33307,0x101001010021,[.raw 2 0x377ddfd 19 0x13202053705351424021a021504140210140f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5333.length) := [(10832,0,0),(19234,0,1),(19633,0,2),(19617,0,3),(19923,0,4),(19326,0,5),(19870,0,6),(20214,0,7),(20104,0,8),(20331,0,9),(19819,0,10),(19310,0,11),(19114,0,12),(0x23c3b,0,29),(0x40795,0,34),(0x14e004,0,50),(10049,1,1),(19757,1,2),(19741,1,3),(19668,1,4),(19723,1,5),(19743,1,6),(19500,1,7),(19571,1,8),(19470,1,9),(19747,1,10),(19984,1,11),(19940,1,12),(9931,2,2),(19979,2,3),(19767,2,4),(20022,2,5),(19617,2,6),(19667,2,7),(19591,2,8),(19609,2,9),(19769,2,10),(19843,2,11),(19424,2,12),(10054,3,3),(19709,3,4),(20124,3,5),(19476,3,6),(19686,3,7),(19513,3,8),(19559,3,9),(19761,3,10),(19915,3,11),(19228,3,12),(0x10b8a9,3,29),(0x6b8a17,3,34),(9879,4,4),(19711,4,5),(19810,4,6),(19876,4,7),(19868,4,8),(19907,4,9),(19813,4,10),(19657,4,11),(19800,4,12),(10197,5,5),(19523,5,6),(19521,5,7),(19438,5,8),(19442,5,9),(19765,5,10),(19899,5,11),(19255,5,12),(9981,6,6),(19810,6,7),(19927,6,8),(19913,6,9),(19695,6,10),(19556,6,11),(20182,6,12),(10037,7,7),(20070,7,8),(20090,7,9),(19742,7,10),(19588,7,11),(19865,7,12),(10052,8,8),(20145,8,9),(19751,8,10),(19501,8,11),(20184,8,12),(10086,9,9),(19739,9,10),(19518,9,11),(19967,9,12),(9850,10,10),(19690,10,11),(19754,10,12),(0x30cb0e,10,47),(9939,11,11),(19744,11,12),(0x247339,12,12),(0x6ebd5,12,14),(0x8375d,12,46),(0x2973a4,12,47),(0x307cd3,12,50),(37820,13,18),(0x6cd1d,13,36),(0x344a9,13,47),(84304,14,18),(33708,14,46),(0x53dad,14,47),(0x5cc5f,14,54),(0x19b98,15,18),(92235,15,22),(1899,15,24),(19974,18,34),(0x1c13a,18,50),(0x80311,18,55),(0x40240,19,24),(73653,21,46),(83579,22,47),(0x820f9,22,51),(0xabb60,22,53),(0x4424f,22,55),(20311,24,24),(72729,24,30),(0x22574,24,37),(2970,24,38),(2924,24,39),(5466,24,41),(2891,24,42),(0x27898,24,43),(0x5ce31,24,46),(0xf7684,24,47),(0xffbed,24,53),(0x558b1,25,36),(0x1a55a,25,50),(0x5ee3d,29,45),(0xbf559,29,46),(49319,29,47),(0x50fec,34,46),(0x2910f1,36,36),(0x24d07,36,38),(96164,36,41),(0x244086,36,43),(41101,36,46),(0x6572db,36,50),(0x24748b,36,53),(0x307d76,36,55),(148,38,54),(0x1bd65,40,50),(4247,42,50),(52484,42,54),(0xd6581,43,43),(82053,43,45),(0x67fa0,43,49),(0x15d5d1,43,50),(0x8da91,43,53),(0xfc38f,43,54),(0xb09f0,45,51),(0xe1046,45,53),(0x479e9,45,55),(0xbb665,46,54),(0x20992,46,55),(0x1227fb,47,50),(0x16f957,47,51),(0x10c71e,47,53),(0x1c62f6,47,55),(0x245d6,48,53),(0x205cd7,49,53),(0x3299a,49,55),(0x26807b,50,50),(0x1070c2,51,52),(5855,52,55),(0x9355d,53,53),(0x2ef17,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1531,![0,15,-2,24,-5,-40,-34,25,1,1,-3,24,0]),(1090,![40,-14,-8,-12,7,-19,9,17,18,22,0,-15,6]),(692,![24,-11,10,17,1,16,-13,1,-9,-2,0,-2,-40])]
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
theorem conclusion : AffineWireTree.Solves t5333 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5333

namespace W113Vega13.C00.N5337
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5337
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5337.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x15d96b429040fbd1641a,0x110201010001,[.raw 2 0x35fddfd 27 0x138020a370a35052f052e0a2d021a0618081402130210140c1e17]⟩,⟨2,0xb9938ee69963a80a24,0x110101010002,[.raw 2 0x35dddff 27 0x1380223372335052f052e052d052b01270c1a02181216500c4b17]⟩,⟨2,0x33b2a154e12172977e2a,0x110102010001,[.raw 2 0x35dfdfd 21 0x1380205370a2e052d0220021a02180216020e0a11]⟩,⟨2,0x73e389bef3406b551c4,0x100100211100,[.raw 2 0x37dfd5f 17 0x12b02053819311e2e01290c160a15370d]⟩,⟨2,0x2f8bf375824e93e1d68c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x13591f27d6f185c41e08,0x100101011002,[.raw 2 0x37ddd7f 10 0x137020135020c020a06]⟩,⟨2,0x199271bd734080ba7cdc,0x110101011200,[.raw 2 0x35ddd7f 8 0x133020135020c04]⟩,⟨2,0x1ab52df89a97254d9d2c,0x1001010101112,[.raw 2 0x1f77757 27 0x23372335052f052e052d052b01270c1a02181216500c4b17013802]⟩,⟨2,0x7a16a410c89ed02fb66,0x100101211000,[.raw 2 0x37ddd7f 14 0x131012e012b060135020c020a06]⟩,⟨2,0x25ed00c1b6e2ec917e94,0x110102001110,[.raw 2 0x35dff57 21 0x12d020a380537052e0a23021904180216020e0a11]⟩,⟨2,0x17c9f7b93d118e250de,0x1001012110001,[.raw 2 0x1f775fd 21 0xa380537052e0a23021904180216020e0a11012d02]⟩,⟨2,0x61617b830b6fc6c5e38,0x1001210110001,[.raw 2 0x1f775fd 23 0xf380532052f052e0a240a22061804160a0c0a13012d02]⟩,⟨2,0x3c64c6f5134a90f012c,0x1011011000211,[.raw 2 0x1d75ff5 8 0x136020c04012b02]⟩,⟨2,0x5dbbf85c979d62e9ccc,0x1011200011,[.raw 2 0x3f75ff5 14 0x1350131012e06012b020c020a06]⟩,⟨2,0xed809f57039e66ec668,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020c04]⟩,⟨2,0xa0d83b353f926a19e62,0x1001011200011,[.raw 2 0x1f75ff5 23 0x5381e370535232e012a0a190c160a0c3c11012b020a04]⟩,⟨2,0xc775fc30227fc61f34c,0x1011011200011,[.raw 2 0x1d75ff5 17 0x53819311e2e01290c160a15370d012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5337.length) := [(0xca3158efc49284f5f30,10,42),(0x468a6f6ad3749d5f510,12,41),(0x21eca1626ffc1bc637f4,13,13),(0xd4c619ecc485c31c660,13,14),(0x888811e86056e8d6ad8,13,16),(0x6a41303fa6304b2b628,13,19),(0x374ab1ace5f82f620258,13,24),(0x1b0396fc9b8902ba8668,13,29),(0x1d45c30efc9a8f38e68a,13,47),(0xdb309d547542a842bce8,13,55),(0x28bfda021f63a9c4bbfc,14,14),(0x205b99216f9c5fd2aa40,14,16),(0x278341d458aa2d92a9b4,14,20),(0x1f544d0d244e6c9271cc,14,22),(0x522053e1bc18b973fce,14,47),(0x2ec6bce063ea28e494,15,20),(0xdaa3338b53086756c8e,15,46),(0xb78b4b371d6cf91293c,15,50),(0x24f696cb054dbeaa2330,15,52),(0x3ab7033f061373fec160,15,55),(0x135fb7cc2fa838e484f8,16,16),(0x70731a4b1bf77711fe8,16,20),(0x25385e9c3cd46b07d74c,16,24),(0x3261ac4b621935ae85e4,16,26),(0x2ad986f3efae98c4eb8,16,33),(0x7b6e76fb5d1a84e82ee,16,45),(0x1642fc79fc4541dd6506,17,50),(0x164f68be03a29f7a340c,18,24),(0x1b2d480f7dd5fcc5091e,18,51),(0x4c02b53ad366bb07e98,19,24),(0x4040c3ccd9853e50a380,19,50),(0x37985bc98094174a588,20,38),(0x199f7045aef579a31e2,20,46),(0x7d3e191418d086608404,21,46),(0x1c38d0887b3c35851160,22,22),(0x43b7e31b05a90bfc752,22,40),(0x145ebc7c1463557771a8,22,47),(0x2eb2425614518fdcc58,24,24),(0x2aad1a442ee032977490,24,25),(0x44c2dcca26bbe397d22,24,39),(0xf7d40838e8a346bcb6,24,41),(0x189eea6fd417453ec8de,24,47),(0x4ab2ba7bf69b8876f4fa,24,52),(0xea38a20cbc068c614a6,24,55),(0x69ae3aa906d546334da2,26,43),(0xc2a1309c6023220f164,26,46),(0x1568c42e65063adf2986,26,47),(0x18557366382b28b221e0,29,31),(0x6be67c3502d3b220f10c,29,46),(0x41adfd23871163765dc,29,55),(0x81f283a6ad3a75e4f9c,31,45),(0x19ae1fc7495e9a70b3d6,31,50),(0x8f486f6505abae3ce7c,32,46),(0x11cd98c326648f115ef4,32,53),(0x57d24168be776b83de,33,45),(0x43df4ccaf33b1f20b13c,33,55),(0x12c22aaec49f80341bfa,34,38),(0x1b3d61010d88e1b7e0d0,36,38),(0x50f66b19fd8cb252595,38,52),(0x15fba9cbf109d937d60,38,53),(0xda1160e145097447a04,38,55),(0x600e111a309ec110f66,39,43),(0xa1aa4229c13d8201e8,39,45),(0x18cfd580a711fbb3d6f0,39,51),(0x1115f8a05fdb7b04882,40,50),(0xcfea6c3de1f72307f6,40,54),(0x5cde039c980b8f030c1,40,56),(0xc33cbcc52d03f3812da,41,46),(0x6aa861b9dc55f93ed5,41,50),(0x37e61be9727670c2bce,41,56),(0x2fadc22d85a0d3d3696,42,51),(0x4c837fa181cf93e7fb,42,54),(0x32acae30aa1d00d6382,42,56)]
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
theorem conclusion : AffineWireTree.Solves t5337 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5337

namespace W113Vega13.C00.N5338
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5338
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5338.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1123305629cd80e30bd54,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x93f524bb4a157bb7d5c4,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201350130012e020a08]⟩,⟨2,0x14876c35c137d8751e56c,0x101001010021,[.raw 2 0x377ddfd 10 0x1320201380224020a06]⟩,⟨2,0xcb9a5864ad3980f2988,0x1010110101120,[.raw 2 0x1dd775f 10 0x1380224020a06013202]⟩,⟨2,0x248ba9df6f9cee381fe2,0x1000110101120,[.raw 2 0x1fd775f 10 0x1380224040132020a04]⟩,⟨2,0x5514d2f70fd95a3413a,0x1011011000211,[.raw 2 0x1d75ff5 8 0x136020c04012b02]⟩,⟨2,0x34caf776694a4762ede2,0x1001010101120,[.raw 2 0x1f7775f 10 0x1380201320224020a06]⟩,⟨2,0xc36899defedfa079b782,0x110101010021,[.raw 2 0x35dddfd 10 0x1320224020a06013802]⟩,⟨2,0x358201eb5d51277f7784,0x100101011002,[.raw 2 0x37ddd7f 10 0x137020135020c020a06]⟩,⟨2,0x98b403ee9035ed061d8a,0x100101012001,[.raw 2 0x37dddfd 8 0x137020138020a04]⟩,⟨2,0xb4ac6c94cfa0f5f43062,0x110101011200,[.raw 2 0x35ddd7f 8 0x133020135020c04]⟩,⟨2,0x17f45a06a6d396dfc,0x11011200011,[.raw 2 0x3d75ff5 14 0x1350131012e020a08012b020c04]⟩,⟨2,0x2b5db9d94770b4e0aeb0,0x1011011200011,[.raw 2 0x1d75ff5 12 0x1350130012e020a08012b02]⟩,⟨2,0x3a4c7d236276098a4932,0x1001010100211,[.raw 2 0x1f777f5 8 0x135020c04013302]⟩,⟨2,0x15f55e93eac66e660cf2,0x1100101011002,[.raw 2 0x17ddd7f 10 0x137020c040135020a04]⟩,⟨2,0x1be8a9e73f2f4cfc75b0,0x1100100111200,[.raw 2 0x17df57f 8 0x12b020c04013602]⟩,⟨2,0x3bfb43b748068ea270ce,0x11011000211,[.raw 2 0x3d75ff5 8 0x13602012b020c04]⟩,⟨2,0x1706762fc102e63849c,0x11012000111,[.raw 2 0x3d77fd5 10 0x136020130012e012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5338.length) := [(0x12ee3c4e6bd7f29c2e0,4,40),(0x14000b13c39ac9ab9a6e,10,39),(0x765b07ec26bfbcfd925c,10,40),(0xeecbef3bf7f9f252ad44,13,13),(0x48c2352cf5f6836bd758,13,14),(0x3220f55178a179145028,13,24),(0x19b97f3d7781da6e46c4a,13,55),(0x1cec177bbbaf8dc067ac,14,14),(0x3ddb3864b0f4009905b0,14,16),(0x2256f4e3349ebadd9ff8,14,22),(0x4b56720a1b4a85f0bbcc,14,33),(0x8d94b336c53138b6e1fe,14,45),(0x16d6fb8fb7b367d96354,15,16),(0xb41f8a94f6aa0eea770,15,22),(0x1b20303cc52b93791eaa0,15,43),(0x1c5af36ea52f0ed9ddce4,15,50),(0x334ec8d8a1603b9370c8,15,52),(0x22c17ee367a98822c72fc,15,55),(0xa123d0e6acf7473dcfd0,16,16),(0x7457fcad08520d6cb99c,16,22),(0x51ca694769ec1f93fe30,18,25),(0xcd31a7e9531e8019535c,19,36),(0x39bcb0bf6090e61217fc,19,43),(0xabaf21a5e6c5a3be6744,20,20),(0x4e17ec5afef2c13e875c,21,21),(0x4f6ce2077529214050dc,21,46),(0x3a92086cd0a12dde6bfc,22,22),(0xcc665e753323c59b500,22,42),(0x115484b40261ed4f3644,23,46),(0x685f13625cd1d67ca28,24,28),(0xfdb8df982bdb62b2c30,24,32),(0x208e052c86d84d5eabf3c,24,35),(0x14095136554cc349c472,24,39),(0x2be8839618904e72a8ee,24,40),(0x7953f3fd4f07761d2280,24,46),(0x2884a4e2de075690cb9ca,24,50),(0x124389249f9cf6da21e4c,25,29),(0xb55b38f9d94441c4ed14,25,32),(0x468ceb8633e3c13a598,25,40),(0x5227c4189f288ff8401e,25,52),(0xc4e5df3471e35f012f3e,25,55),(0xb008b2771698f15b4d6,26,40),(0x10e7796da30b53c7ccbca,26,47),(0x12d3d9452c98bbb8a3f0,26,52),(0xfa6a8fa81bf22aac52d0,26,55),(0x3336c6029de8bd08bfbc,28,46),(0xa5c68e84d25395c1aaa8,29,29),(0x215991f78d73685c06648,29,36),(0x19b2b044003b11b48cef8,29,46),(0x2d07114ba2c14649e24a8,29,51),(0xbe1d79b0d240a12df34c,29,54),(0x859c2999e288701a041c,32,32),(0x39bcb0bf6090e61217fc,32,53),(0x1f8121545c45b163ebf6,32,55),(0x76043b6fbb220d57d324,33,47),(0x266d4f6f4c8fb18f97d0,33,52),(0x5689bcb3f51b916eb3a5e,33,55),(0x15b2de146771e8d3e858,35,40),(0x1564bae07001612c9092,35,42),(0x127affcb36e7d63d9c812,36,38),(0x1f22a303499f7d551876,36,39),(0x413c3096c0c8ab3452b4,36,41),(0x522eb9baae7482c934c6,36,42),(0x29045f4939a6a0e46852,38,50),(0x4d36fa07291c6276232a,39,51),(0x189fde97e59778466c1,39,54),(0x3d858222ee11bb241f8a,40,51),(0x1f879fc5225cbed59f28,40,54),(0xbd5d01f4ed8b3bb7564,41,50),(0x5afeac0d9b8c693b4cab,41,55),(0x1c34aa6ec0a50f3c17a0,42,51),(0x2b3a82c095c80d3a67ef,42,54),(0x1401a0f1b4b259fb82433,43,43),(0x11fd0c554eca43dbf99e,44,54)]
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
theorem conclusion : AffineWireTree.Solves t5338 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5338

namespace W113Vega13.C00.N5339
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5339
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5339.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x26239,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201370130012f06]⟩,⟨2,14197,0x100101010021,[.raw 2 0x37dddfd 10 0x1320224040137020304]⟩,⟨2,45985,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201360130012e022208]⟩,⟨2,0x20123,0x110101011200,[.raw 2 0x35ddd7f 8 0x133020135020c04]⟩,⟨2,5506,0x1001010100112,[.raw 2 0x1f777d7 8 0x135020c04013102]⟩,⟨2,0x25695,0x101001010021,[.raw 2 0x377ddfd 10 0x1320201370224020306]⟩,⟨2,0x30b44,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020135020c04]⟩,⟨2,48939,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,72295,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,69320,0x1011010200110,[.raw 2 0x1d77fd7 14 0x13702013501310130012e012b0a]⟩,⟨2,96167,0x1011011000211,[.raw 2 0x1d75ff5 8 0x136020c04012b02]⟩,⟨2,7281,0x11012000111,[.raw 2 0x3d77fd5 10 0x136020130012e012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5339.length) := [(23365,0,0),(46993,0,1),(47187,0,2),(47038,0,3),(46659,0,4),(46749,0,5),(47179,0,6),(46982,0,7),(47168,0,8),(47190,0,9),(47317,0,10),(46726,0,11),(46964,0,12),(23520,1,1),(46928,1,2),(46979,1,3),(47018,1,4),(46894,1,5),(46862,1,6),(47013,1,7),(46888,1,8),(46934,1,9),(46880,1,10),(47071,1,11),(46957,1,12),(23370,2,2),(46807,2,3),(47303,2,4),(47192,2,5),(46825,2,6),(46913,2,7),(46723,2,8),(46754,2,9),(46608,2,10),(47182,2,11),(46949,2,12),(23521,3,3),(47107,3,4),(46919,3,5),(46731,3,6),(47046,3,7),(46867,3,8),(46837,3,9),(0x3cceed,3,10),(47178,3,11),(46968,3,12),(0x9ffa0,3,29),(0x36f90,3,34),(0x8e49f,3,36),(0x12bca3,3,52),(23259,4,4),(46634,4,5),(47190,4,6),(47016,4,7),(47275,4,8),(47282,4,9),(47472,4,10),(46623,4,11),(46948,4,12),(0x119b9c,4,49),(23416,5,5),(47404,5,6),(46893,5,7),(47236,5,8),(47264,5,9),(47412,5,10),(46567,5,11),(46933,5,12),(23471,6,6),(46812,6,7),(46738,6,8),(46755,6,9),(46644,6,10),(46995,6,11),(46997,6,12),(23525,7,7),(46938,7,8),(46901,7,9),(46897,7,10),(47103,7,11),(46982,7,12),(0x110d5f,7,49),(23365,8,8),(46717,8,9),(46576,8,10),(47198,8,11),(47005,8,12),(23338,9,9),(46558,9,10),(47201,9,11),(46991,9,12),(23188,10,10),(47319,10,11),(47000,10,12),(0x2420fe,10,45),(23410,11,11),(46944,11,12),(0xc10b2,11,36),(0x3687d3,12,12),(0x51d64,12,14),(0x6657e,12,22),(0x70f03,12,26),(0x1256ed,12,50),(0x99fa8,12,53),(0xb5296,12,54),(21258,13,18),(0x2a05c,13,24),(0xcd607,13,36),(0x5b6f1,13,47),(0x3d12e,13,49),(9780,13,50),(81239,14,22),(0x3da16,14,36),(91428,14,50),(0x2aea3,15,36),(70236,15,45),(47804,15,46),(990,16,45),(0xbbc10,17,36),(0x4f035,18,51),(0x654f9,20,49),(84913,22,22),(0x20cc7,22,24),(0x1e423,22,36),(92999,22,45),(0x53304,22,47),(51510,24,24),(96886,24,29),(0x9f9e1,24,46),(0x3c97e,24,47),(0x8da6e,24,49),(0x2c484,24,50),(0x3b632,24,52),(78062,25,50),(0x565ba,26,52),(0x1f95d,28,36),(0xa84c2,29,46),(0x2696e,29,47),(0x6b5d6,29,49),(0x5b1fb,29,54),(0x10655d,33,36),(0x3be46,33,47),(28854,34,46),(0x1f486,35,43),(10807,36,38),(26772,36,39),(37209,36,42),(0x25f7a0,36,52),(5268,38,50),(43187,40,50),(7486,42,54),(0x5bbce,43,43),(44457,43,46),(43679,45,51),(0x4260d,45,55),(28099,46,55),(0xd511e,47,51),(0x9cc71,47,54),(0xa6d49,47,55),(0x652d5,48,50),(0x97900,49,49),(0x2c9ef,49,52),(0x14e08c,50,50),(0xa27a7,53,55),(73021,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1008,![3,-21,5,-29,4,40,38,-29,2,2,3,-28,0]),(526,![23,-4,-23,-11,33,28,-22,-4,-26,-26,-40,25,2]),(0x1ce4c,![4,-1,-1,-1,-2,1,-1,4,0,0,1,-3,0])]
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
theorem conclusion : AffineWireTree.Solves t5339 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5339

namespace W113Vega13.C00.N5341
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5341
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5341.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3466baf5b2bd7a37850,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x112a9e85dcecbc8392a8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3e8df1a779a5297a172,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201350130012e020a08]⟩,⟨2,0x4d01aae7bfa61f4ecd8,0x110101012001,[.raw 2 0x35dddfd 10 0x131020137012e012b06]⟩,⟨2,0x2d8e78aab8f72772bd4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x55b46888ca9127bfed4,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020135020c04]⟩,⟨2,0x4aeeaeba98221ea3d3c,0x1001010101120,[.raw 2 0x1f7775f 14 0x137012e012b0601320224020a06]⟩,⟨2,0x5600ca4a04bde384a02,0x110101010021,[.raw 2 0x35dddfd 14 0x1320224020a060137012e012b06]⟩,⟨2,0x3cb36974a0a7b25c3ca,0x110101011200,[.raw 2 0x35ddd7f 8 0x133020135020c04]⟩,⟨2,0x18ef7ebcc7dbdca7334,0x110102011100,[.raw 2 0x35dfd5f 10 0x1330201350130012e06]⟩,⟨2,0x3c0be142c8cdfab06cc,0x101001010021,[.raw 2 0x377ddfd 14 0x132020137012e012b0224020a0a]⟩,⟨2,0x728fbfe88daf20a83c6,0x1011010200111,[.raw 2 0x1d77fd5 14 0x135020c020a060131012e012b06]⟩,⟨2,0x3285c0351bb5302c37a,0x1001010100211,[.raw 2 0x1f777f5 8 0x135020c04013302]⟩,⟨2,0x7229b9b3eb1a910af2,0x1010110101120,[.raw 2 0x1dd775f 14 0x137012e012b0224020a0a013202]⟩,⟨2,0x7649f5eece50d9d388,0x1100100112000,[.raw 2 0x17df5ff 14 0x136020137013501330131012e0a]⟩,⟨2,0x1116b45ee62cd6c7b1c,0x1000110101120,[.raw 2 0x1fd775f 14 0x137012e012b0224080132020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5341.length) := [(0x362ee5359f8ffe1688e,10,40),(0x9694cc05f83ffa514c,12,14),(0xf29ef5d3b1e8e915958,13,24),(0x53bd63024b37a6ef160,13,36),(0x18950c67e8b9c4e29540,13,47),(0xae1e3233cc4c83f4ba4,13,48),(0x1cebd36f9fd3a8ca1a18,13,49),(0x1b29bab8ab262706d974,13,50),(0x166e625815e639e29c84,13,55),(0x55a92414c655151f59c,14,14),(0x348f0fa67d5f013a00a,14,45),(0x85714f0858bbd90e178,14,55),(0x97d099a985bcab2d8cc,15,45),(0x125963b58ab39c8d6454,15,47),(0x2e2e6da5161c1a6d7d4,15,49),(0x30ed78a9dc466a8541c,15,54),(0x61435edd5472d81a93e,16,45),(0x7bbe37300e3e1cf9db2,16,55),(0xcfb1a5d42e7a1a3ee90,17,54),(0x9e1fd0efe7aecb9bc04,18,51),(0xdb256065a148334106c,19,36),(0x18ec6f3eafe92e92bb0,20,47),(0x1223b2bc195077daf522,20,55),(0x4fa273babc96385af1c,21,21),(0x556594dc1708982b820,22,22),(0x5740734d8820dcd239c,22,24),(0x8712caabd8be1da5b6c,22,53),(0x19e73f5044fe5663ef0,23,25),(0x2a02b66305befa1052c,23,35),(0x2c3c32d0bd9c3d177f2,23,50),(0x36705e785a09aad859c,24,25),(0xbdc74f4bb61d98e21f4,24,28),(0x6cb7da5fc7d081e8f08,24,30),(0xd6da388fbaaf55616a,24,40),(0x1b588cef3cbf70a97e8,24,44),(0xaf3e6e06c302c8069a0,24,46),(0x9b061a17e5f480a2048,24,50),(0x88d0ab9c827f9be691c,24,52),(0x9adbc1f0d89b6e8ae74,25,50),(0x1dd62197e078eb61bfd8,26,36),(0x118df0c668d42b7e84e8,26,47),(0x28b50141eed71dfa2108,26,54),(0x2b749d17fe734ef1e18,28,36),(0x6719b3c81fe81f50624,29,29),(0xfce6856affcd1a5f030,29,36),(0x1e7affa0c44d5aec712e,29,46),(0x18d17b9487c02a7c6192,29,47),(0x106488ae5c25fb04de12,29,49),(0x1bfba79524fbd57adec,29,51),(0x365000f84f3948d6b00,30,53),(0x10b477af9a08d0f2ce5c,31,51),(0xdfea827b14a2f111ed8,31,55),(0x4ac6b19da57c60c5e04,32,32),(0x90bf9261911d9a02048,32,43),(0x8d817d2d8414ebeb526,32,49),(0x149c86e7505be29c69ce,32,53),(0x275364d9b6ab1f4c6848,33,36),(0x10c084c0009488b6ca0,33,48),(0x8ad2b13d5686c0e0f62,33,49),(0x1d0d457cb43c4ffba5a,35,40),(0xd510197b974db126ed2,36,38),(0x7d8f52de3747ea8b1f4,36,41),(0x42cf898d09ae0aa3a58,38,46),(0x183d0853790415e102b,38,50),(0x2a13795821c6559875e,38,54),(0xbbcde22d491892bc11,39,43),(0x184b0cf316e7c6972c,39,45),(0x35c961efa54fbcd41ab,39,51),(0x11ce74d2217b1795c39,39,53),(0x68ecd6ee306ad3d13d,39,55),(0x1b4234c1bf8c4a6e7ed,40,49),(0x2bbaefd156ae295b6ad,40,51),(0x19bae6713afe89ed1b1,40,53),(0xb0e9a24d05f9c57734,40,55),(0x188b8a1e261cd4eb9,41,49),(0x1d2b6fb395d07670829,41,55)]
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
theorem conclusion : AffineWireTree.Solves t5341 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5341

namespace W113Vega13.C00.N5343
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5343.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xdbb9c1e4d56d9c08a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2e5f1fdbc6ce53680,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xf0af67fb7da0024aa,0x110101011200,[.raw 2 0x35ddd7f 8 0x133020135020c04]⟩,⟨2,0xa844af924b6a9e33e,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020135020c04]⟩,⟨2,0x6c4925952d305d01c,0x111001020011,[.raw 2 0x357dff5 10 0x132020a040138020c04]⟩,⟨2,0x42fd7a53b4297127c,0x111021000011,[.raw 2 0x357dff5 8 0x12c020138020c04]⟩,⟨2,0xf1e0c09d98769fbe,0x1111021000011,[.raw 2 0x157dff5 8 0x12c020c04013802]⟩,⟨2,0x23e9119a64d2b0a4,0x110100211100,[.raw 2 0x35dfd5f 12 0x12b020a0401350130012e06]⟩,⟨2,0x92b913d697cf8934,0x110101211000,[.raw 2 0x35ddd7f 27 0x5380a36053414310f2e0a230620021e021d1e0a23150135020c04]⟩,⟨2,0x25fd733a87ffac878,0x110102011001,[.raw 2 0x35dfd7d 8 0x13102012e020204]⟩,⟨2,0x3af0c18616e884d0,0x1011011200011,[.raw 2 0x1d75ff5 12 0x1350130012e020a08012b02]⟩,⟨2,0x4493b086b4397fd06,0x1001010200111,[.raw 2 0x1f77fd5 27 0x135020c0405380a36053414310f2e0a230620021e021d1e0a2315]⟩,⟨2,0xfd542ef1ec905d10,0x1011010200111,[.raw 2 0x1d77fd5 14 0x135020c020a060131012e012b06]⟩,⟨2,0x1183d61c6e44049b2,0x10110121100,[.raw 2 0x3dd775f 10 0x138020a040132020c04]⟩,⟨2,0x1fd1cdc6fbb80f00,0x1010110121100,[.raw 2 0x1dd775f 10 0x138020c020a06013202]⟩,⟨2,0x1012e39f4db939df4,0x1200100111000,[.raw 2 0x1fdf57f 17 0x136021e3505331e2c01260a210c0e3c0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5343.length) := [(0x2ae1132aa941f7560,3,15),(0x536fa84208ba62c7ec,3,29),(0x2b27e125d3fbe72614,10,23),(0x42267e2df9747e4c8,12,14),(0x3e85ecf9b8ddb75a2,12,42),(0x110efc6e5cb8bd8f8,13,24),(0xa3b8ddf7cbbbe7e,13,46),(0x32ff5daeb26f97f08a,13,47),(0x19424723bb883eac38,13,48),(0x39654eb6ed64b2732,13,50),(0x19b0bcfe338d7c30,14,14),(0x1b4248f84d4676a84,14,21),(0x369337f63279935bf4,15,45),(0x1c326be16088c99986,15,49),(0x28db49afe6dc6f3c2,18,51),(0x4b4868aae2cf10ea6,18,54),(0x96a0b8c3d69a76a,20,47),(0x4c371765bb56c87fa,20,50),(0xe08f9a0c5c47e274,21,21),(0xb30a2bd076a9609f8,21,55),(0xcc014a96c03666c80,22,22),(0x3e6cc778f83931dc8,22,27),(0x82c7a766d4c063f48,22,31),(0x9445861480f45c672,22,47),(0x8c5fb371e40230e88,22,52),(0xfcb33eb94d75f4d88,23,29),(0x249b1f2089fcd924d6,23,51),(0x5725e17c7c0baade,23,54),(0x34cc46d2675df09ea,23,56),(0x59e9815760270bc38,24,25),(0x7316c4e974417c814,24,26),(0xd16eaa13e4f4b7a4,24,40),(0xd1093093da865efba,24,46),(0x138c11228548645460,24,47),(0x9584aac900d40e12e,24,54),(0xcc2b4a0fe7e244c48,24,56),(0x81019baf6ec721a76,25,50),(0x1f21f02a74df9197f4,26,36),(0x361b418be2e69d62e,26,47),(0x41c7916b26c304db26,26,54),(0x10cda0b5d7ea0cac5a,26,56),(0x71acc1a67125ae494,28,36),(0x286ab1f2a29f25d68,28,54),(0x33880844781624d8c6,29,45),(0xff7defc347809cfba,29,46),(0x2e4050b3242010778,29,47),(0x78f4b54381daa00ec,29,49),(0x12fa5f2110fa02c478,29,50),(0x8b1cde3702f9209e0,31,51),(0x1322a8a8222b07c1e,32,45),(0x163f8f38dad35976be,32,55),(0x425aad6310666d654,33,36),(0xa0fda0f5ee7da4c76,33,45),(0x1648444231db0e3cbe,33,47),(0x75b969f6443fc4078,33,50),(0x85911ff4a97c8903e,33,54),(0x4cd04cb70968d6f0c,36,38),(0x101999ccd429a3506,36,40),(0x3ce74b6763b68b1f0,36,41),(0x1bc656109ad4b36dc,36,42),(0xe2f7f3afad50fb3c,38,46),(0x2c512f26ab7cd3bc,38,54),(0x291acb8d83d2e4569,39,51),(0x4f66d1363006c3d3,39,54),(0x230d8def5e6363b60,40,54),(0x11f2dc67d8b54038b,40,56),(0xc32d4cddd05ade99,41,50),(0x27474d402b068fb4c,42,53),(0x884922149cd69b714,46,51),(0x29657e6b408b02eb2d,47,56),(0x1dbe23ddc8b19e9740,49,56),(0x42a54275fc989e685,50,56),(0x13295cb7dc60eb123d,52,56),(0x94f43386a33ac690f,53,53),(0x12a0552a3c04bfede4,55,55)]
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
theorem conclusion : AffineWireTree.Solves t5343 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5343

namespace W113Vega13.C00.N5344
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5344.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1ae18,0x200100111100,[.raw 2 0x3fdf55f 27 0x12b020a380530052f052e0a2c0a2402180216020f020e020d1917]⟩,⟨2,98087,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b02193819357d3101962e0429012832240a1932163215640a02ac17]⟩,⟨2,0x32004,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020135020c04]⟩,⟨2,0x1f9f5,0x110101011200,[.raw 2 0x35ddd7f 8 0x133020135020c04]⟩,⟨2,81968,0x110100211100,[.raw 2 0x35dfd5f 12 0x12b020a0401350130012e06]⟩,⟨2,73334,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x22b85,0x1211001000011,[.raw 2 0x1d7dff5 8 0x13802012b020704]⟩,⟨2,0x1bb7a,0x1001010100112,[.raw 2 0x1f777d7 8 0x135020c04013102]⟩,⟨2,34181,0x1211011000011,[.raw 2 0x1d75ff5 27 0xa380530052f052e0a2c0a2402180216020f020e020d1917012b02]⟩,⟨2,12254,0x200110111100,[.raw 2 0x3fd755f 8 0x12b020704013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5344.length) := [(15526,0,0),(32731,0,1),(31605,0,2),(31569,0,3),(32873,0,4),(34024,0,5),(33758,0,6),(31521,0,7),(31845,0,8),(31863,0,9),(32538,0,10),(30688,0,11),(31643,0,12),(16001,1,1),(32641,1,2),(31857,1,3),(31979,1,4),(31900,1,5),(31907,1,6),(32049,1,7),(32419,1,8),(32471,1,9),(32297,1,10),(32597,1,11),(32715,1,12),(0x2415a5,1,36),(0x20f7de,1,50),(15767,2,2),(32786,2,3),(32628,2,4),(32919,2,5),(32701,2,6),(32685,2,7),(32015,2,8),(32042,2,9),(32180,2,10),(31592,2,11),(31523,2,12),(15299,3,3),(0x196114,3,4),(33769,3,5),(33345,3,6),(30441,3,7),(32212,3,8),(32171,3,9),(0x3e6a6a,3,10),(30824,3,11),(32797,3,12),(0x4a6a5,3,24),(0xe9bc2,3,29),(0x10a827,3,54),(15938,4,4),(31175,4,5),(31435,4,6),(32593,4,7),(32456,4,8),(32387,4,9),(32082,4,10),(33200,4,11),(32617,4,12),(0xd2ccd,4,46),(0x1ef4ce,4,47),(0x20a30a,4,49),(14630,5,5),(29858,5,6),(33936,5,7),(32740,5,8),(32713,5,9),(31619,5,10),(34915,5,11),(32818,5,12),(15174,6,6),(33575,6,7),(32674,6,8),(32698,6,9),(31802,6,10),(34438,6,11),(32733,6,12),(15172,7,7),(32113,7,8),(32106,7,9),(32778,7,10),(30692,7,11),(32614,7,12),(16036,8,8),(32072,8,9),(32297,8,10),(31780,8,11),(31947,8,12),(16047,9,9),(32285,9,10),(31788,9,11),(31972,9,12),(16047,10,10),(32852,10,11),(32190,10,12),(0x4344a8,10,45),(0x245c24,10,49),(14938,11,11),(31684,11,12),(0x12be4f,11,36),(15741,12,12),(0x42e25,13,36),(0x283d8,13,45),(11345,14,53),(0x2f809,15,53),(90644,16,53),(93914,18,51),(0x1db7e,20,49),(0x2b284,21,53),(23365,22,22),(0x2cb58,22,24),(48948,22,31),(0x48cff,22,45),(64580,22,53),(0x24a32,22,54),(25470,23,51),(0x39eb5,24,25),(21885,24,28),(0x217c4,24,29),(20982,24,41),(46501,24,44),(0xa281f,24,45),(0x31e08,24,46),(0x7111c,24,49),(0x2b8c9,24,54),(33846,24,56),(38438,26,45),(0x71834,26,54),(0x31d0d,28,36),(0x2193b,29,36),(17997,29,45),(0x78f28,29,46),(0x40be2,29,47),(0xda156,29,49),(0x1c7fe,29,51),(0x4b796,30,36),(0x6dd21,31,51),(0x1279a5,32,36),(0x36b24,32,53),(0x7c48b,33,36),(0x55222,33,47),(0x1a6df0,34,54),(0xb3fd7,35,53),(0x2a5d5,36,43),(0xe4e18,36,44),(0x15884c,36,51),(0x3efef,36,53),(16907,40,51),(27710,42,53),(0x6b1eb,43,54),(0x2385d,45,51),(0x178b59,46,51),(0x72238,46,53),(0x75d09,46,55),(0x107f5a,47,51),(0x29cda,49,54),(0x23f5c,50,50),(0x3501e,50,52),(0x425201,51,54),(0x1b206,51,55),(0x89e63,53,54),(36156,55,55),(0xbb42e,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(417,![6,8,-29,40,7,-8,-9,38,0,0,0,7,-28]),(28,![33,-16,22,3,-17,-40,-35,7,12,12,-3,36,22]),(34716,![1,1,-1,4,-1,-4,-3,4,0,0,-1,4,-1]),(368,![13,7,-5,38,-11,-40,-29,40,1,1,-15,36,-6]),(71020,![1,-3,-4,2,2,2,1,2,-2,-2,0,-1,-4]),(0x7b9d7,![1,1,-4,-1,0,1,-1,1,0,0,-2,-1,4])]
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
theorem conclusion : AffineWireTree.Solves t5344 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5344

namespace W113Vega13.C00.N5346
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5346
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5346.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x946537246ce4,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b0205331e311e2e01290a160c150a0a3c0f]⟩,⟨2,0x5a5d11a154070,0x1001010101120,[.raw 2 0x1f7775f 14 0x1340133012d0601320224020a06]⟩,⟨2,0x1dc9f2588d0aa0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x26413d10531a0,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020133020204]⟩,⟨2,0x75b1541e0f62c,0x110101010021,[.raw 2 0x35dddfd 14 0x1320224020a0601340133012d06]⟩,⟨2,0x4d2397b575892,0x1001010121100,[.raw 2 0x1f7775f 10 0x1340201320224020a06]⟩,⟨2,0x1c0e4cc9edaa8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x6fed18c7e1900,0x110101020011,[.raw 2 0x35ddff5 10 0x1320224020a06013402]⟩,⟨2,0x31fb67398903c,0x100101211000,[.raw 2 0x37ddd7f 14 0x131012e012b060133020a020206]⟩,⟨2,0xa6111ce75882,0x110101211000,[.raw 2 0x35ddd7f 14 0x131012e012b020a080133020204]⟩,⟨2,0x748d4e647f492,0x110101012001,[.raw 2 0x35dddfd 10 0x1310201340133012d06]⟩,⟨2,0x2d843be1c9f4a,0x1001010102110,[.raw 2 0x1f777d7 10 0x1340133012d06013102]⟩,⟨2,0x1e7b22287d55a,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013402]⟩,⟨2,0x6ba6b06979ea2,0x1001010200111,[.raw 2 0x1f77fd5 14 0x1330202040131012e012b020a08]⟩,⟨2,0x25bca53525b16,0x101001020011,[.raw 2 0x377dff5 10 0x1320201340224020a06]⟩,⟨2,0x54df233b0e6,0x101001010021,[.raw 2 0x377ddfd 14 0x1320201340133012d0224020a0a]⟩,⟨2,0x7f6881fd1aa16,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020133020404]⟩,⟨2,0x11b2a082bdf0,0x110101002011,[.raw 2 0x35ddff5 10 0x1330131012d06013402]⟩,⟨2,0x353f313254f0a,0x1001010112001,[.raw 2 0x1f775fd 10 0x1340133013106012d02]⟩,⟨2,0x8e59cc6b1c4c8,0x111021000011,[.raw 2 0x357dff5 8 0x12c020134022404]⟩,⟨2,0x4011275bece8c,0x111001020011,[.raw 2 0x357dff5 10 0x132020a040134022404]⟩,⟨2,0x18ed5075427d0,0x1011011200011,[.raw 2 0x1d75ff5 19 0x5331e311e2e01290a160c150a0a3c0f012b02]⟩,⟨2,0x1f38a166fca04,0x1000110121100,[.raw 2 0x1fd775f 10 0x1340224040132020a04]⟩,⟨2,0x34de4cd94fd68,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404012c02]⟩,⟨2,0x7b1bdd8e2e0c,0x1001010110021,[.raw 2 0x1f775fd 8 0x133020404012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5346.length) := [(0x314fdd970aea,2,39),(0x49e476a23ba60,2,40),(0x9aeea9dd14fd0,13,45),(0x26b33ce239fd84,13,47),(0x4371683524b4d4,13,48),(0x6fb81d369da00,13,50),(0x1ad00a21ef884e,13,51),(0x680323b91e118,14,14),(0x5bfa243c88b10,14,31),(0x14ef5c33ef2976,14,45),(0xe9dfc457421a4,14,46),(0x1345f5d8fc5f8,15,22),(0xd34eae8552b10,15,36),(0x63ed52e7f5d9e,15,51),(0x2fa8a56f0b684,16,43),(0x22065a88a1a15c,16,45),(0x136dc9bc56acaa,16,52),(0x1d88e16e8f708,17,24),(0x5bfa243c88b10,18,32),(0x31fb67398903c,21,21),(0x94bc602a9106,21,46),(0x1a017a29c675be,21,51),(0x69f73a7e604f0,22,31),(0x8291bb4768cb8,23,32),(0x1cb0bfa5c8f38,24,38),(0x126dbc9e3a900,24,40),(0x21e276d22727b4,24,46),(0x3c54b386fd17c,24,50),(0x10564025d5068a,25,43),(0x5ee55afcae24,25,50),(0x547361d8d3e8,25,51),(0x11f3d898f13ff8,26,43),(0x108ea123bf0c58,26,48),(0xd3e38d6271e56,26,51),(0xbe425d8f1c56e,27,49),(0x11073f78a190,28,32),(0x1261fdae1d9140,28,36),(0xb7f250e6904e0,29,29),(0x342dc047b85f60,29,36),(0x499c7bdda28cc8,29,46),(0x9c1b2702ef214,29,48),(0xb3ab26e7f9c6e,29,49),(0x6d9a87fa7b680,29,50),(0xa44ed838ffc4a,31,45),(0x27aefd083963a,31,49),(0x17472951354d34,32,32),(0xc2b2a3f95edae,32,46),(0x2a11a2e5670caa,32,51),(0x12f8afd82b7ca6,33,43),(0x1cbe2b52eab750,33,48),(0x160b63abcc5c4c,33,51),(0x6eeb0ded0667e,36,38),(0x3f13f89b71996,36,42),(0x1b8d61bc28a78,38,45),(0x3409a45ed77a3,38,49),(0x109df2d05f3e7,39,45),(0x5cd514658aa7,39,52),(0x2499da1153a36,40,49),(0xfe4348683590,40,52),(0x2723934f3a1ad3,43,43),(0xa41645ebd6e6b,44,45),(0x177cde289614d8,46,50),(0x23df906d4e75ef,47,52),(0x71af91022ad6e,50,50),(0xc8cb0cb3cfbfd0,51,52)]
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
theorem conclusion : AffineWireTree.Solves t5346 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5346

namespace W113Vega13.C00.N5348
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5348
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5348.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2a5e34f865433f19e2b272,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13502012b02]⟩,⟨2,0xfcb8f23539fcc8953adb54,0x1011011200011,[.raw 2 0x1d75ff5 25 0x19340f2e012804200a190a160a150414040d0a0a4115012b02]⟩,⟨2,0x474ff8bcb2546980a61378e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xd15f44757cf4b003e8c0f0,0x1001010100112,[.raw 2 0x1f777d7 10 0x1350133012b06013102]⟩,⟨2,0xf1222df1a65970582f88b0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x219abeaa96a1baf5ca069ae,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,0x6ae9f4774eee316268b6ae,0x1001011200011,[.raw 2 0x1f75ff5 10 0x12e020004012b020a04]⟩,⟨2,0x2865ae47fdcdafde20499be,0x1201011000011,[.raw 2 0x1f75ff5 10 0x12f020c04012b020a04]⟩,⟨2,0x5c432ba2235d5563d74136,0x1011012000111,[.raw 2 0x1d77fd5 10 0x135020131012e012b06]⟩,⟨2,0xa681f2538b1f36f79dac3c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xbf15e1c2776f29df0d1d76,0x1001010200111,[.raw 2 0x1f77fd5 16 0x1350133012b060131012e012b020a08]⟩,⟨2,0x3e0075a1508fe08f311fc94,0x110101011002,[.raw 2 0x35ddd7f 10 0x1310201350133012b06]⟩,⟨2,0xf930433ef34344258bd9bc,0x110101211000,[.raw 2 0x35ddd7f 16 0x131012e012b020a0801350133012b06]⟩,⟨2,0x4d51cacc057f5794b698bae,0x110201000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x158fe7121bb7529a907eaba,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020133020404]⟩,⟨2,0x17dd558955341b31ac421fc,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0x2822a09db070cddfddd0a4,0x1011010200111,[.raw 2 0x1d77fd5 12 0x1350222040131012e012b06]⟩,⟨2,0x175ac935acfafb9b228bb60,0x201011000011,[.raw 2 0x3f75ff5 10 0x12f02012b020c020a06]⟩,⟨2,0x10af8b498429d79b75fd54,0x1001010110021,[.raw 2 0x1f775fd 8 0x133020404012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5348.length) := [(0xc28718594d9bfbb837ba8e8,3,13),(0x1bba08b19fa2f56c6b3af6c,10,24),(0xf2fe26128a08aff3feecc48,10,31),(0x4899c9886e13b83351b7cd0,12,13),(0x4527d9961d55e144c8f9cd4,12,33),(0xff8068f7e82e118d90063c,13,22),(0x1945fec04d5880dffcfd680,13,24),(0x38f199461edde91ef9bcdce,13,45),(0x896b0d89244019af3c64f24,13,48),(0x4ed332db6a787cddd15381a,13,50),(0x6d62e63c7aa1f6df7c36b20,13,51),(0x8c8c8e753e90e5d2ebc68,14,50),(0x437c29ddd3fb44460725990,14,53),(0x4dbe851f652989155aa802e,15,45),(0x1a2694118d2c875a67e2368,15,50),(0x6a956229a7b3aad27374086,15,51),(0x2423b11423f59ab6d58b7c0,17,45),(0x76ebde411e2aef15f016ce,17,50),(0x129e7c51f2c463f1e515ef2,19,50),(0x1b4efbcbbd455cfb7cdeb08,20,45),(0x8893a4277147118ecec8500,20,49),(0x4e9b457d57340b45cbbe894,22,36),(0x61ea6692b7ff0ac599c879c,22,45),(0xa327e45f06b30c5c6164b8,24,29),(0x29b13c9f4120f62fcdea02c,24,35),(0xaf3569db99b87370fc37be,24,38),(0x13df9f18175b26635120d6,24,39),(0x4a9d8f8fbe0836dd135776,24,40),(0xf58bc44ce778446d8fc84b8,24,46),(0x4c29a9b3fafa6b2d1e687d4,24,48),(0x44228ced44d4f48a4391b4c,24,49),(0x27a7712c16a92a8c3b471a8,24,50),(0x84668806a42784808aac196,25,50),(0x6bf247a2dc24e92a0e9f752,25,51),(0x153a63beb3b1e700c4597e4,25,52),(0x274da2beab9a05a2e5df44a,26,52),(0x34099bb6d37feaea0f45c1e,29,45),(0x110f11a2cf2fefd3452bd212,29,46),(0x7db3adea72bf4071ac8839c,29,47),(0x11fc69080177881a3fbd755c,29,49),(0x37350b3f6c127ee2b759cba,31,50),(0x4d9d55609ce32df2626240,31,52),(0x4a15f3dd2170fd792aff208,32,32),(0x8b7987e5c7b4df2a8794a4,32,47),(0xb169f652264bd9d5be1b6e0,32,51),(0xc6b7a52cc3a111ffd8cadba,32,52),(0x53ea8c6c58178ed7a08842,33,39),(0x2bf87016a08abf29b3ee382,33,45),(0x2875a88cd9b131bc3eb7afe,33,47),(0x48212b4256c183527cde5a8,33,48),(0x288ecad97409f63fdc6b40e,33,51),(0xadbabca20bd1f959da863f8,33,52),(0x8e3eae404521a14eb6c120,38,45),(0x89dfd690bdd98128146916,38,49),(0x33b24f18ffbd4cebdfbf7c,39,53),(0xcb419c4517698eb6fd192,40,45),(0x2a52ae7fede599bbd7d9c,40,53),(0x5c003f75e60d083c5cb172e,43,43),(0x282918e31684803da5066bc,44,53),(0x3d866e999b6a735ef109548,45,48),(0xc79a64f6d36e714ab14f16a,47,53),(0x1cf082180c5215b98e7c8b8,48,48),(0x35f4295b26955ae0fa71444,48,49),(0x128299bf995b0174ec860c5,48,50),(0xde1dd7f24fc1900cf11c5d2,49,49),(0x26bd1dc2a1e1ff63cafb42fb,51,53),(0x8e991acf742be7dd1acfe86,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xd0434ea62b280c613c8678,![0,0,2,-2,1,-2,-1,-1,1,0,0,2,4]),(0x1471d8a8da94f5359bc5c,![40,3,20,17,-22,15,-23,3,-23,-27,32,-5,12]),(0x2e15622c3d26721532a311c,![0,1,1,-3,-4,-3,2,4,-1,3,2,-1,1]),(0x6325e2ce535a15d17aa70,![5,4,-22,27,4,-36,-35,40,5,7,3,36,-3]),(0x147d1d67442a71ada7d98,![16,-7,-20,40,4,16,1,-3,-6,-5,7,-26,-40])]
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
theorem conclusion : AffineWireTree.Solves t5348 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5348

namespace W113Vega13.C00.N5349
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5349
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5349.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x127d8632,0x110201000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x4b97d3a,0x110201000111,[.raw 2 0x35fdfd5 21 0x134020204053505330a31052e06180214020d0f0f]⟩,⟨2,0x13f3b406,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b02053505330a30052e0a2c0214060e020d1911]⟩,⟨2,0x3fabffc,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020133020204]⟩,⟨2,0x30c231c,0x110101011120,[.raw 2 0x35ddd5f 8 0x12d020404013302]⟩,⟨2,0x1f26ea2,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013302]⟩,⟨2,0x3598c82,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0x34cf75a,0x1001010100112,[.raw 2 0x1f777d7 8 0x133020204013102]⟩,⟨2,0x1a75a7e,0x110101211000,[.raw 2 0x35ddd7f 30 0x503519345031372e01283e200a190a161414140d0a0a01b9170133020204]⟩,⟨2,0x617d300,0x1201011000011,[.raw 2 0x1f75ff5 10 0x12f020c04012b020a04]⟩,⟨2,0x3a03bf8,0x1211011000011,[.raw 2 0x1d75ff5 21 0x53505330a30052e0a2c0214060e020d1911012b02]⟩,⟨2,0x373bcc,0x1211011000111,[.raw 2 0x1d75fd5 22 0x12a01290128012701261421141a460e01af11013502]⟩,⟨2,0x3c2ec90,0x1001010200111,[.raw 2 0x1f77fd5 30 0x133020204503519345031372e01283e200a190a161414140d0a0a01b917]⟩,⟨2,0x2c433a4,0x200100111000,[.raw 2 0x3fdf57f 22 0x13502012a01290128012701261421141a460e01af11]⟩,⟨2,0x4fcf0e8,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13302012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5349.length) := [(0x4a24168,3,13),(0x6edce88,3,15),(0x33898f7c,10,24),(0xbd8ff1c,10,31),(0x1b56fcd2,10,46),(0x1a91ae8c,12,26),(0x24f44d8,12,32),(0xb4238bc,13,13),(0x93d2af8,13,22),(0xd714fac,13,24),(0x269ba2c8,13,45),(0x2a40b300,13,47),(0x2c8ff7d8,13,48),(0xa91a58c,13,49),(0x376e744,13,50),(0x59d3920,14,14),(0x48622f8,14,22),(0x14cb1128,14,24),(0x7640f8,14,31),(0x40ed12a,14,33),(0x49e89b0,14,36),(0x25a58ad2,14,45),(0x2e8b538e,14,52),(0xb4f576c,20,49),(0x550561c,22,31),(0x6970d64,22,32),(0xe24b2ce,22,33),(0x5d78b42,22,45),(0x431007a,24,38),(0x24cc1162,24,45),(0x2a8beb54,24,46),(0x127a26c,24,48),(0x2dc172a8,24,49),(0xc2134da,24,52),(0x25141f2a,24,53),(0x577cc2a,25,50),(0x577cc2a,25,52),(0xd1dd6e,26,45),(0x2c34a9aa,29,46),(0x258b40fa,29,49),(0x7d10b1c,31,45),(0x127a26c,31,49),(0x105368e8,32,32),(0x122715d4,32,35),(0x1bc8f8e6,32,46),(0x29254882,32,52),(0x1bc8f8e6,32,53),(0x12009701,33,45),(0xca5b886,33,46),(0x194bf0f,33,47),(0x3e403e7,33,48),(0x7d10b1c,33,50),(0x436f33d3,33,52),(0x3e522e5a,33,53),(0x1a0facc,38,45),(0x2a2b7c6,38,49),(0x10a785b8,45,48),(0xafbee65,45,49),(0x37e9ceab,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5349 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5349

namespace W113Vega13.C00.N5355
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5355
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5355.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x13e4a652f19053003bb2,0x120101010001,[.raw 2 0x37dddfd 8 0x137020135020304]⟩,⟨2,0x7e4faa64bf696024ff2,0x110201010001,[.raw 2 0x35fddfd 23 0x13702052f052e052d052b0a24021d041804160a0c0a13]⟩,⟨2,0x67b8ab296636a591d34,0x110102011100,[.raw 2 0x35dfd5f 8 0x13602012e020004]⟩,⟨2,0x718e6ba42a624177802,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b02053705351e33232f012a0c160a0d0a0c3c11]⟩,⟨2,0x2f0edd16d8b9d28e8c8,0x100100211100,[.raw 2 0x37dfd5f 17 0x12b02053719311e2e01290c160a15370d]⟩,⟨2,0x8648534a6b0f3955c74,0x100101211000,[.raw 2 0x37ddd7f 12 0x131012e012b060135020004]⟩,⟨2,0x396693212d23e881e88,0x1001012101110,[.raw 2 0x1f77757 10 0x12e0203020206013702]⟩,⟨2,0x4b13e28f947224c067e,0x1021010101110,[.raw 2 0x1f77757 8 0x135020304013702]⟩,⟨2,0x2a68eaa6bbc4c86d7dc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1738697d28d95bfb750,0x1011010201110,[.raw 2 0x1d77f57 14 0x1350203040137012e012b020008]⟩,⟨2,0xce40f008fa8c43352,0x11010201111,[.raw 2 0x3d77f55 21 0x534052f0220021d06160a0b0137012e012b020c08]⟩,⟨2,0x482cfbae11ac419416,0x1011010201111,[.raw 2 0x1d77f55 26 0x12a01290128012701261421141a461601af110137012e012b06]⟩,⟨2,0x65ead307a1f8bf54058,0x111021000011,[.raw 2 0x357dff5 8 0x12c020134020c04]⟩,⟨2,0x4c81365709f1768b3e,0x1010120101100,[.raw 2 0x1ddf75f 21 0x13202053605340f2f052b021d021a0219040d1411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5355.length) := [(0x11b97550f5d05b226494,0,32),(0x2d67294cd84752ab32,0,38),(0x18718a0b5d56daaeb8e,3,38),(0xe8fffd04eef038b3f58,12,13),(0x8217880bc884097e148,13,18),(0x68a49d9f45e6a657fc0c,13,36),(0x3711eb5459db479c9dca,13,47),(0x17ad4cb974f377c692e2,13,48),(0xc3463e95530e8db6edc,14,22),(0x517d98740c6b127d25c,14,33),(0x4186549e9053c10b9e,14,51),(0xc41fa95b110255d6f78,15,43),(0x127f21d8cd08992e41a4,15,45),(0x15414a6cf3dc7fb7d9c,16,22),(0x7eed7af585c6a552d18,16,24),(0x1457d5240a8d3391e58,16,26),(0x9e0477ab687bfd8ff6e,16,45),(0x53ace05f90b7ff3d8,18,26),(0x37785819b3fc817b6fe4,18,35),(0x13bbcbf897bc71f916a0,18,43),(0x2753b8e960c1e0b7230,18,46),(0x37d226617cae8385080,18,51),(0x2dde83c36988fb587fa,18,53),(0x1aabf666ae12d6972286,18,54),(0x88b17696775bb2e46d4,19,24),(0x688ab16fb0a3b65bddc,19,26),(0xc00f71fb3abdfbb8d4,19,29),(0x50055256529861a752c,19,46),(0xb4fcc05651e67fd9f5a,19,51),(0x31982d4d05433ed4d6c,20,24),(0x9a6106f40ebd4bb67de,20,46),(0x68216f19dc140abe69c,22,22),(0x262133c96b8ffe1cec,22,39),(0x682356afbb41310b84,22,40),(0x28ad41498c5af39534,22,42),(0x207318327f9265a18498,22,50),(0x10014f5fb2f6ac7ead4,23,29),(0x3a82ee8cf63bb0a3a8c,23,35),(0x172c87a40f4305e34c4,23,43),(0xa79ab31d1eaf03b4bc,23,46),(0x8fb1aa7086a177a1d6e,23,52),(0x491876a413d57e4cc3c,24,24),(0x4b9098196bcbe09340e,24,25),(0x3207556f1afa0492880,24,29),(0x14a3afc64171d8a939f,24,39),(0x19a9a0fc659bd857aa,24,40),(0xb98692ca9bf00a8ce8,24,41),(0x6b942aec9fab3349283,24,46),(0x145f7e6a3cbd79c0aba0,24,51),(0x14bf01d08ffc583d830,25,25),(0x20433abe93916968e9a4,26,36),(0x1537e1b1beb126000674,26,43),(0x167f6611d0c5cc7ec618,26,47),(0x8e0cf6da57e06d477d6,26,48),(0x5db3d542a204c1bce8,27,51),(0x60435d67447a0fa80bc,29,29),(0x2a60b7c45212a91f538c,29,36),(0x111732f5bd970b79072e,29,46),(0x13c4527363a5c5815c24,29,47),(0x154155eba4f0e54d4cb2,31,43),(0x5741fef31dd33fa1584,31,51),(0xef97f37a81b8c471f8,31,54),(0x381e3a76ef8ade609e50,32,36),(0xc379534e7644072dd20,32,47),(0x13ea8f4063ac84598fbe,32,55),(0x26e24eedbc169f5b8a8,33,33),(0x197a1a7f9b6ce473482,33,43),(0x12fa19b8fff44599267c,33,47),(0xeed285de8593a46d252,33,51),(0x202625f2801f6f4954e,36,38),(0x3755c94f82b9dcbc7c8,38,47),(0x3517e144116dd190aca,39,45),(0xc3ad5c5f98a0d64a05,39,51),(0x286b2402089824c3e0,41,45),(0x1428dce4cef62bc56d6,42,43),(0x2aeb64ca42a66437e50,42,45),(0x3a63d63b620e0cc9b04,42,46),(0xaae34b0ada881e440ab,52,52)]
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
theorem conclusion : AffineWireTree.Solves t5355 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5355

namespace W113Vega13.C00.N5356
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5356
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5356.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1fa47,0x110101012001,[.raw 2 0x35dddfd 6 0x13102013702]⟩,⟨2,0x30bfa,0x110102011001,[.raw 2 0x35dfd7d 8 0x13102012e020204]⟩,⟨2,0x2e1d4,0x1001010102110,[.raw 2 0x1f777d7 6 0x13702013102]⟩,⟨2,74484,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020532053105300a2e052c0a22021d0219021604151415]⟩,⟨2,0x36d76,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b020533053205300a2f052e0a22021d0216040e020d1415]⟩,⟨2,10157,0x1210101011000,[.raw 2 0x1dddd7f 12 0x133020135012f012b020008]⟩,⟨2,48405,0x1010120101100,[.raw 2 0x1ddf75f 21 0x13202053605340f2f052b021d021a0219040d1411]⟩,⟨2,12674,0x1211011000011,[.raw 2 0x1d75ff5 25 0x533053205300a2f052e0a22021d0216040e020d1415012b02]⟩,⟨2,46945,0x1011011200011,[.raw 2 0x1d75ff5 25 0x532053105300a2e052c0a22021d0219021604151415012b02]⟩,⟨2,64541,0x111021000011,[.raw 2 0x357dff5 8 0x12c020134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5356.length) := [(15609,0,0),(32367,0,1),(0x1fc004,0,2),(30899,0,3),(0x32e924,0,4),(31424,0,5),(31817,0,6),(30791,0,7),(31971,0,8),(32127,0,9),(31173,0,10),(31944,0,11),(31756,0,12),(0x2e291,0,35),(35442,0,51),(0x39de16,0,53),(0x1f329c,0,54),(15861,1,1),(31009,1,2),(31326,1,3),(32660,1,4),(32142,1,5),(31284,1,6),(31323,1,7),(31615,1,8),(31457,1,9),(31056,1,10),(31403,1,11),(32164,1,12),(0xa1a49,1,24),(15779,2,2),(32322,2,3),(31200,2,4),(31762,2,5),(31555,2,6),(32378,2,7),(31370,2,8),(31272,2,9),(32126,2,10),(31472,2,11),(31421,2,12),(0x2000c,2,34),(0x1b8b0b,2,36),(16134,3,3),(30411,3,4),(31088,3,5),(32020,3,6),(32139,3,7),(31562,3,8),(31729,3,9),(32477,3,10),(32021,3,11),(30840,3,12),(16576,4,4),(31899,4,5),(31541,4,6),(30223,4,7),(32007,4,8),(32032,4,9),(30429,4,10),(31834,4,11),(32330,4,12),(15817,5,5),(31664,5,6),(31301,5,7),(31991,5,8),(31882,5,9),(31287,5,10),(31463,5,11),(32107,5,12),(15815,6,6),(31812,6,7),(31383,6,8),(31468,6,9),(31838,6,10),(31853,6,11),(31231,6,12),(0x400ce,6,29),(16396,7,7),(31797,7,8),(31651,7,9),(32448,7,10),(31081,7,11),(31714,7,12),(15849,8,8),(31471,8,9),(31438,8,10),(31206,8,11),(32155,8,12),(15713,9,9),(31564,9,10),(31597,9,11),(31710,9,12),(16238,10,10),(31751,10,11),(30926,10,12),(16347,11,11),(30497,11,12),(0x20c8ca,12,12),(0x70d59,12,13),(0x23899,12,25),(0x1e831,12,29),(0xf47e3,12,48),(17773,13,18),(0x3b5da,13,47),(1728,13,55),(26130,14,18),(27262,14,22),(0x7344b,14,36),(0x24139,14,45),(95646,14,46),(0x8020d,14,47),(16786,14,55),(0x3143e,18,43),(0x526e5,18,52),(74618,21,36),(0x3b038,22,36),(20726,22,50),(72042,22,51),(29584,23,29),(0x25ec8,24,29),(0x1164c6,24,34),(16587,24,45),(0x32ff8,24,46),(0x8cf76,24,47),(0xfc997,24,51),(0x65500,24,52),(0xa028e,24,53),(0x74886,24,55),(0x69d1e,26,47),(0x33f01,26,51),(0x4007b,29,45),(0xcb5c0,29,46),(0x63e7d,29,47),(0x3d5c8,29,50),(34636,29,51),(0x2592b,29,55),(83099,33,36),(0x7d30f,33,47),(9290,33,50),(43780,33,51),(0x117a53,34,54),(0xd874a,35,36),(0x8fc0b,36,44),(0x4deaa,36,45),(0x1cd2d,36,47),(0x1cb568,36,52),(0x13b318,36,53),(0x23dfe8,36,54),(0xa7b5d,43,43),(0x82060,43,45),(16348,43,46),(0xc7ccd,43,47),(0x7960c,43,49),(0x7dc0c,43,55),(0x31848,45,50),(0x173246,45,51),(0x1dd4a4,45,53),(0xc552d,46,52),(0x13701c,47,51),(0xb7d9b,47,53),(0x5c094,48,51),(0x14c20d,49,49),(92907,52,55),(0x116c6c,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x20a30,![1,-4,1,-3,-1,3,4,-1,0,0,0,-1,0]),(1076,![14,21,-15,-29,40,12,-8,-27,9,5,-30,-6,26]),(494,![40,-28,-29,23,18,21,-15,18,-19,-24,2,-8,-1]),(19,![10,-1,-7,4,13,-7,9,-30,-13,2,-2,40,-38])]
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
theorem conclusion : AffineWireTree.Solves t5356 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5356

namespace W113Vega13.C00.N5357
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5357
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5357.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x17d25e8,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b021e36053319301e2c01270c0e0a0d550f]⟩,⟨2,0x20c3968,0x110101011120,[.raw 2 0x35ddd5f 8 0x12d020404013602]⟩,⟨2,0x23b4b40,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013602]⟩,⟨2,0x23fed30,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020136020204]⟩,⟨2,0xf08e8,0x1001010200111,[.raw 2 0x1f77fd5 29 0x1360202040a340f330f310f2e052d052c0a231e220620021d021c2317]⟩,⟨2,0xbc8f40,0x1001010110021,[.raw 2 0x1f775fd 8 0x136020404012d02]⟩,⟨2,0x2c108e8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134020c04012c02]⟩,⟨2,0x42f25e8,0x1211011000011,[.raw 2 0x1d75ff5 19 0x1e36053319301e2c01270c0e0a0d550f012b02]⟩,⟨2,0x45cfb8,0x111021000111,[.raw 2 0x357dfd5 21 0x534052f0220021d0216040e0a0d01360134013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5357.length) := [(0xfca684,2,29),(0x80cca8,2,42),(0x26140c0,2,43),(0x4e5782f0,2,54),(0xbf95b40,3,29),(0x6867d050,4,54),(0x205fd71c,6,29),(0x132c480,13,24),(0x517a598,13,47),(0x17d1058,13,49),(0x6dcb9e0,13,51),(0x26b8760,14,14),(0x4e55930,14,22),(0xd1f240,14,24),(0xd4d1400,14,45),(0x32dc9b0,14,47),(0x2126dd8,14,50),(0x80d04,15,24),(0xba6d00,15,45),(0x98c07e0,15,49),(0xd06538,16,49),(0x4d11b0,18,52),(0x840ae4,20,24),(0x50f5d48,20,49),(0x465b252,20,51),(0x7c65adc,20,52),(18380,21,24),(0x3ecf560,22,22),(0xa4a6320,22,45),(0xaa15a68,22,47),(0x3f9f8c8,22,50),(0x585ea80,22,52),(0x7c538,23,24),(0x27059d4,23,29),(0x57b764,24,24),(0x1550900,24,26),(0x246f968,24,33),(0x30bfae,24,38),(0x1a3f9e,24,42),(0x5be596,24,48),(0x2d1e41a,24,51),(0xe4bc90,26,26),(0x26c9fb0,26,29),(0x1889e0,26,33),(0xa5c6d18,26,43),(0x14c9933e,26,51),(0x46f6f7c,26,52),(0x9ff6c80,26,54),(0xfdc3c50,29,45),(0x261d080,29,47),(0x477c546,29,48),(0x1e315ec,29,52),(0x4400598,31,49),(0x4c3ed5e,31,51),(0x230279c,31,52),(0x52e7ca0,32,32),(0x7496180,32,36),(0x11701c8,32,43),(0x11701c8,32,46),(0x37d3e50,32,54),(0xbec5f08,33,43),(0x4f35bc0,33,49),(0x18f9ff48,36,53),(0x1deb2e,39,51),(0x1815003c,43,45),(0x9930cc,45,49),(0x39f641c,45,50),(0xf31e8e5,45,51),(0xe718b4a,45,52),(0xf48970c,45,53),(0x17e249d,47,51),(0x52a79b6,47,52),(0x7e68988,47,53),(0x14b1f94,49,52),(0x6b5088c,51,51),(0x32f4308,51,52),(0x14cb1114,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5357 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5357

namespace W113Vega13.C00.N5359
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5359
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5359.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xe3143403eb00,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b020533053205300a2f052e0a22021d0216040e020d1415]⟩,⟨2,0xc6a2c5f5040,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x10c4fc226e3c0,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020532053105300a2e052c0a22021d0219021604151415]⟩,⟨2,0xecc48a06dee0,0x210101011000,[.raw 2 0x3dddd7f 12 0x13602012f0222020c020208]⟩,⟨2,0x309e5a34e4140,0x110102011000,[.raw 2 0x35dfd7f 10 0x13602012e0202020006]⟩,⟨2,0xb924a4e8c780,0x1010120101100,[.raw 2 0x1ddf75f 23 0x13202053605340a2f052b021d021a0219020e020d0f13]⟩,⟨2,0x4221ced08e20,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134020c04012c02]⟩,⟨2,0x95a9576a5dc0,0x120111100,[.raw 2 0x3fdf55f 25 0x134020533053205300a2f052e0a22021d0216040e020d1415]⟩,⟨2,0x97e1961aed90,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x132020a35052f0a2e0f2b28230a1d041a02150213020e1e15]⟩,⟨2,0x21ffa7819a60,0x100102011001,[.raw 2 0x37dfd7d 10 0x13502012e020a020206]⟩,⟨2,0x118450cb9a540,0x111021000011,[.raw 2 0x357dff5 8 0x12c020134020c04]⟩,⟨2,0x212143604a50,0x101001210011,[.raw 2 0x377ddf5 25 0xa35052f0a2e0f2b28230a1d041a02150213020e1e15013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5359.length) := [(0x142ca51a33860,2,18),(0x214980c88b020,2,42),(0x452179d65490,4,53),(0x5af87e801ba60,12,13),(0x64655ac6740,12,26),(0x13ff9c9adc830,13,45),(0x68a8ed0a80da0,13,47),(0xd23c1b5e0590,13,53),(0x16b98b6d3d000,14,22),(0x50204b9d1780,14,45),(0x2d25d87670b60,14,46),(0x964bed194b00,15,22),(0x303bbea2f9e30,15,45),(0x5e9f925fb7fd0,15,53),(0x9e4381ab7d80,16,26),(0x8388bc81bcd0,16,51),(0x1a537b6f029b0,16,54),(0x14fee4d9a4dc0,19,26),(0x349d1833e520,19,29),(0x1a4617d4ecb20,19,43),(0x5a773440acc0,20,22),(0xbb77cdfd71e0,20,24),(0x14468b722ac34,20,29),(0x17a8851d841e0,20,34),(0x3e8d0f3c6d760,20,36),(0x321a5024e8b0,20,43),(0x146cf103e10d0,20,50),(0x164f6afeb300,20,52),(0x4a0a957812a90,20,54),(0x2b62e27930c0,21,21),(0x1f9fd664699b4,21,29),(0x5c94f9e57c8a0,21,36),(0x29ac1fc21200,21,42),(0x49336a85c3480,21,46),(0xfe7c49fac6e0,22,22),(0x1aafe78ecc540,22,24),(0x1bdec554f34e0,22,29),(0x214040155f8e0,22,31),(0x256aedafefbf0,22,50),(0x531d1598b9320,22,54),(0x144710e41d8f2,23,29),(0x1845d8af4890,23,43),(0x1a15650832f00,24,25),(0xadadfd3e729a,24,29),(0x235c172d6520,24,32),(0x242ed3f7254e0,24,52),(0x1a4178a5c96c0,24,53),(0xbb6f8bff2600,25,25),(0x2fce0322ea420,25,34),(0x2cee464ae8520,25,36),(0x119ff06a5b900,26,26),(0x65b1f6c48026,26,29),(0x1758a52526b80,26,34),(0x4fbe5540dcc50,26,43),(0x2a8aeb0dd4640,26,51),(0x10711790379a0,29,36),(0xc319ae1a707,29,42),(0x25df4cd5d8b40,29,43),(0x5c039dbddbcee,29,45),(0x429717f8b8481,29,46),(0x8c62def284fc4,29,53),(0x25dbe384e60a0,31,34),(0x1b129f6c80b90,31,43),(0x34babe87daea0,32,36),(0xa16f591774a0,32,47),(0x3e93862d430a0,32,53),(0x8c42a44d4db0,33,43),(0x3115b838fbbd0,33,47),(0x1c3d4814665c0,33,53),(0x331881ef8310,34,41),(0x3bf385ea9930,36,41),(0xa9d5ed2d6ee8,39,43),(0x633c95317f50,41,43),(0xbb3dd3052950,45,51),(0x1cc4d1eccc1d8,46,52),(0x35fe37d876568,47,51),(0x302c4ecca3530,47,54),(0x3fb12a82ed088,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5359 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5359

namespace W113Vega13.C00.N5360
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5360
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5360.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1bf520be541c,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b020533053205300a2f052e0a22021d0216040e020d1415]⟩,⟨2,0x1818121c7c6a,0x110101011002,[.raw 2 0x35ddd7f 6 0x13102013602]⟩,⟨2,0x8c4f446b62,0x110101211000,[.raw 2 0x35ddd7f 27 0xa340f330f310f2e052d052c0a231e220620021d021c2317013602]⟩,⟨2,0x4e76a887968,0x101201010011,[.raw 2 0x377ddf5 29 0xf3614350533052f0f2e052d0f2b0a24121d041a0418040e2819013202]⟩,⟨2,0x63c4397cc52,0x1010210101100,[.raw 2 0x1df775f 29 0x132020f3614350533052f0f2e052d0f2b0a24121d041a0418040e2819]⟩,⟨2,0x26f9a11706c,0x1001010100112,[.raw 2 0x1f777d7 6 0x13602013102]⟩,⟨2,0xef2403bb162,0x1001010200111,[.raw 2 0x1f77fd5 27 0x136020a340f330f310f2e052d052c0a231e220620021d021c2317]⟩,⟨2,0x35ebce37ef4,0x101021010011,[.raw 2 0x377ddf5 8 0x12f020404013202]⟩,⟨2,0xc4d242cda8a,0x120111100,[.raw 2 0x3fdf55f 25 0x134020533053205300a2f052e0a22021d0216040e020d1415]⟩,⟨2,0xd4ac385551c,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201360134013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5360.length) := [(0xfd86c6dba74,1,26),(0x1bc5a9b16b94,2,21),(0x26af67b11a6f0,2,36),(0x19de2b19d53ea,2,46),(0x9292d21e6782,2,54),(0x1510792e6258,3,43),(0x147bde5050a,3,53),(0x2457b9fdfe64,12,26),(0x2fc2b23de4c0,13,47),(0xf1934a11466,13,51),(0x1195a6f7ff6a,13,53),(0x6c7d7ecd7bc,14,14),(0x1441c4b05510,14,22),(0x2da9c38d15c2,14,45),(0x191ca835830,16,45),(0xb2ad18b232c,16,51),(0x96d37a88e30,17,29),(0x15e302d9f22c,20,29),(0x3b1ed7b5058c,20,51),(0x52afe2da6904,20,52),(0x7c307c1a5c6,20,53),(0x16b5b9d41f20,22,22),(0x17fc9bb275a0,22,24),(0x19b6451fc08c,22,29),(0xb2ad18b232c,22,43),(0x3003789be8c,22,44),(0x203c0f43cae0,22,45),(0x2029985f2d46,22,47),(0x2d06a4692008,22,51),(0x1b59595da26e,22,52),(0x1b4a803af154,24,29),(0xf00e9c8278,24,34),(0x43fdbf484c88,24,35),(0x4112e86190c2,24,46),(0x1f5028e533b8,24,51),(0x1f5028e533b8,24,52),(0x127f49f4be08,25,29),(0x7eef716e654,26,26),(0x3df8a39e270,26,29),(0x49b156a14f18,26,34),(0xf4d767edfec,26,36),(0x1bc235c2a7fa,26,43),(0x16e1b303d27e,26,51),(0x433682986dc6,26,53),(0x5a3008b5c6,27,45),(0x9508b50eca4,29,29),(0x1201a4f13e48,29,32),(0x2d49b787d4c0,29,45),(0x326b8c478518,29,46),(0x7ca6b4ef8760,29,53),(0x1dfc7b3aa0f8,31,51),(0x8a7b5a6fcd8,32,32),(0x35700f882c5a,32,43),(0x22fb466d1582,32,50),(0x176ff867080c,32,53),(0x401dc830214c,33,34),(0x3016541951a0,33,47),(0xb9e0252dcac,33,54),(0x37d617b7afdc,34,52),(0x3a7f7647790,35,42),(0x10b304da8ddc2,35,46),(0x127e716f40c6,35,54),(0x531de4615b6,38,53),(0x21a493cfead,39,45),(0x109b7270fa4,39,53),(0x282dd9ef38,40,45),(0xf29971e120,40,51),(0x1ad1efb1b0d,40,52),(0x17fe91937b76,43,45),(0x1beb0bdbd7ee,43,53),(0xa1202e684d,44,51),(0x13c096d913c6,45,53),(0x15dba614c9c6,47,52),(0xc89e618da54,49,49),(0xb46f5543151,49,51),(0x161bfdfc27e8,50,52),(0x35bcae2c30f3,51,51),(0x4f5c00de16a5,51,53),(0x684cf3e306fe,52,53)]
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
theorem conclusion : AffineWireTree.Solves t5360 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5360

namespace W113Vega13.C00.N5363
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5363
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5363.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xa0d4b6eebd25fa2,0x110101010002,[.raw 2 0x35dddff 25 0x1360205350534052f052e052b0a24041a021804160a020f15]⟩,⟨2,0x125b6bc228d61dc0,0x200100111100,[.raw 2 0x3fdf55f 32 0x12b0232353c340a323c2f192e012a01280a170a160a1414101e0e400d02a71b]⟩,⟨2,0x65a0264fe4c1060,0x110102010001,[.raw 2 0x35dfdfd 19 0x1360205350a2e052d0220041a0218020e0a0f]⟩,⟨2,0x40edbb92d5a7e7a,0x1001010101112,[.raw 2 0x1f77757 25 0x5350534052f052e052b0a24041a021804160a020f15013602]⟩,⟨2,0x37da3f572df56b0,0x1001210101110,[.raw 2 0x1f77757 32 0x193528342d2f282e2d2d282b012a6424021d221a26182414021301961b013602]⟩,⟨2,0x328369e3d36e128,0x101021010011,[.raw 2 0x377ddf5 8 0x12f020404013202]⟩,⟨2,0x1377b6a46cfed24,0x1211011000011,[.raw 2 0x1d75ff5 32 0x32353c340a323c2f192e012a01280a170a160a1414101e0e400d02a71b012b02]⟩,⟨2,0x7058b8a56e7a4e6,0x110102001110,[.raw 2 0x35dff57 17 0x12d02053605350a2304190418020e0a0d]⟩,⟨2,0xad7381d0594f3e,0x1001012110001,[.raw 2 0x1f775fd 17 0x53605350a2304190418020e0a0d012d02]⟩,⟨2,0x2264d0bd61ee734,0x1001210110001,[.raw 2 0x1f775fd 21 0xa360534052f0a240a220219061802160a11012d02]⟩,⟨2,0x2a5d981d2e0d69a,0x1201011000011,[.raw 2 0x1f75ff5 10 0x12f020c04012b020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5363.length) := [(0x9ada0f5fa7f63c0,2,19),(0x59b115ed6e5d224,2,39),(0xc845fd3513966,2,41),(0x33c9c611f40b065c,4,19),(0xf24c65353f230,4,39),(0x3971acc0b9798c,13,20),(0x62f89746bbab03c,13,24),(0x45a6cf3d2507300,13,31),(0x1b5e0067af6edb98,13,36),(0x2b0162be20cf44ba,13,47),(0x10be9ae8702df902,13,51),(0x198d4cde2cdeaf46,13,52),(0x5af9233aa3f51cc,13,53),(0x658751b7668053c,14,20),(0x6d38929809d3674,14,26),(0x15cf1034e384ed8,14,31),(0xc07e3980dd8058,14,33),(0x17326290e9e22540,14,36),(0xa1b6ee99bdb9e26,14,45),(0xa92ab29fdab0562,14,52),(0x816d61533b7a11e,14,53),(0x5b1ba7a21eddd18,15,47),(0x81812218bbd540,16,24),(0x2f63f08b3e48b28,17,47),(0x1b3a36cad05da8,18,51),(0x38de368e6647774,19,35),(0x57cf1752a1c04e,19,47),(0x16f3fdbad714dee,19,51),(0x2be6b48f66f1cf4,20,32),(0xacf29a955808c,20,45),(0x6d444b857c2a928,20,51),(0x5b1ba7a21eddd18,21,47),(0x7451893b8972fc4,22,22),(0x23db1376225d714,22,24),(0x1355bc5930f6348,22,26),(0x24563b2d9744dac,22,31),(0xb960d021a2e1600,22,32),(0xacf29a955808c,22,53),(0x7a25f14e8d5a78,24,39),(0xc18aa11bf4c396,24,40),(0x25279024e5c42a0,24,41),(0x62c7f9b35779da4,24,44),(0x17d941804252eb4a,24,46),(0x8c6e4798db63b76,24,53),(0x2d2afd5608faac54,25,35),(0x9cc582b2a8dddac,26,26),(0x14b1d3f8be8a0e2,26,38),(0x16957eab047d562a,26,43),(0x1225db36c361069a,26,47),(0x145837576ccca986,26,51),(0x4a845c068c2482a,26,53),(0x3d2ec35c8d8df90,27,45),(0x4d7d0916ef31658,29,32),(0x21f7eb3d3e8f716,29,45),(0x231bb9b3b286387e,29,46),(0x2cb9c2e5dd47128,29,47),(0x21d7f6de74b0a35e,29,54),(0x1228a3e35d4cc10,31,51),(0x21da5f53733388e0,32,36),(0x3757122aedd14ddc,32,43),(0x20c1937fe953f7b2,32,46),(0x210f0f824e9e46f6,32,53),(0xc863b08ae08e254,33,43),(0x65722758b87b7a4,33,47),(0x1710cef556d0894,35,42),(0xb053c454a5800d,38,45),(0x176892313e2c45d,38,53),(0xb4af956a539a76,39,45),(0x19a0e0b98c19547,40,54),(0x135c6807fbdf5e,42,45),(0x73f4bbd6a3f8dd8,48,51),(0xcb5b9ee9c029acf,49,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 83
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5363 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5363

namespace W113Vega13.C00.N5365
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5365
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5365.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x782da016c8d4,0x200100111100,[.raw 2 0x3fdf55f 32 0x12b0232353c340a323c2f192e012a01280a170a160a1414101e0e400d02a71b]⟩,⟨2,0x8994553f6164,0x110102011100,[.raw 2 0x35dfd5f 27 0x137020f350a340a2f0f2e052b14240a22041a0619041806152317]⟩,⟨2,0x3503081764b0,0x110100211100,[.raw 2 0x35dfd5f 29 0x12b020a040f350a340a2f0f2e052b14240a22041a0619041806152317]⟩,⟨2,0x3e8ae608a11c,0x110101012001,[.raw 2 0x35dddfd 6 0x13102013602]⟩,⟨2,0x10fa9c54418,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x11dc4f1a5fdc,0x210101011100,[.raw 2 0x3dddd5f 10 0x13702012f0222020c06]⟩,⟨2,0xfc8f928cffc,0x1001010102110,[.raw 2 0x1f777d7 6 0x13602013102]⟩,⟨2,0x5e7485f26840,0x1010120101100,[.raw 2 0x1ddf75f 8 0x13202012f020404]⟩,⟨2,0x1bb94056034c,0x101021010011,[.raw 2 0x377ddf5 8 0x12f020404013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5365.length) := [(0x2e89f921e10,2,14),(0xce9f1b2a82d8,2,27),(0x11192d8c16c,2,39),(0x1cb130827810,2,42),(0x53888859d0404,2,53),(0x43b2abba6710e,4,47),(0x39c321fd9cd58,4,51),(0xac7337421e408,4,53),(0x52412895d0e84,10,47),(0x53969a6a45e0,13,24),(0xddf421f91c98,13,26),(0x132a44913278,13,33),(0x3dd575fc9710,13,43),(0x179502a750950,13,47),(0x11798cfdeed1c,13,51),(0x3485cee94548,14,45),(0x71ec2f49ea5c,14,52),(0xbf01768880ec,15,45),(0x1ad176687718,15,47),(0x55fbfe90fa24,15,53),(0x17df8bddbe5c,16,24),(0x3a1fe6c75a10,16,33),(0x2cae5790dbe8,18,36),(0x8ecb49721bb0,18,43),(0x278f893cdd3c,19,36),(0x207410942d6c,19,43),(0x75572970a8c0,20,24),(0x750c0a8b34b4,20,45),(0x17472e4b7d50,21,36),(0x104d0f11196cc,21,53),(0x4553e66aac60,22,22),(0x58ddddd57dd4,22,24),(0x72dfa960610,22,27),(0x3dba6fb0b3c4,22,29),(0x2680e6985020,22,31),(0x755dd7a39774,22,45),(0x11fcefc7b944,22,50),(0x209febc14fac,23,29),(0x22f4e822ee94,24,25),(0x3bd3e51e41b4,24,26),(0x83e72f796cac,24,32),(0x1d1219b29d1c,24,33),(0xa047c0bf34,24,39),(0x37d02c7942a,24,40),(0x3c21af455ae,24,41),(0x2a1ef066dc92,24,51),(0xb0293ec36a80,25,25),(0x2ab5153b1af4,25,29),(0xbed3aad58aee,25,36),(0xca10d06ec034,25,43),(0x1ab8dbfb2d64,25,46),(0x19d85795dcd4,26,29),(0x2938861a3b02c,26,43),(0x6ce6e2198300,26,51),(0x44090c19eafc,27,50),(0x3d4b648c7e8c,28,29),(0xbb5231f01254,28,36),(0x1517d40b0234,29,30),(0x17355481e780,29,32),(0xceeac258275e,29,45),(0x7dce0b026dc0,29,46),(0x946de39dd204,30,43),(0xa6731dcc1064,32,36),(0x737862cd8540,32,43),(0xb50b0876f69c,33,43),(0xfd75c398288,33,45),(0x249198f21cfc,33,54),(0x83685c6022d,36,39),(0x8782b7aa288,36,41),(0x498151d616,36,42),(0xd03b0c1c1f11,36,46),(0x17228cdde6f0,38,43),(0x3342a81734c,40,43),(0x771ba61c399e,45,55),(0x1afb8c460be94,47,55),(0x2ae7a4b8e01ea,49,53),(0x5831d043f530,50,50),(0xd43ca21d32c,51,51),(0x187ed65fb4510,52,55),(0x1598473af1a3e,53,55),(0xe3354e4fd780,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5365 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5365

namespace W113Vega13.C00.N5367
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5367
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5367.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x35a8a18198,0x200100111100,[.raw 2 0x3fdf55f 22 0x12b024b371935323402280327141f1e0e3c0d029311]⟩,⟨2,0x3c63e3244,0x1001010110021,[.raw 2 0x1f775fd 8 0x137020404012d02]⟩,⟨2,0x5b7c761a4,0x111021000011,[.raw 2 0x357dff5 8 0x12c020138020204]⟩,⟨2,0xec27909d0,0x110101011102,[.raw 2 0x35ddd5f 8 0x131020204013702]⟩,⟨2,0x12b9febe4,0x1010120101100,[.raw 2 0x1ddf75f 8 0x13202012f020404]⟩,⟨2,0x1a74d12178,0x2111001000011,[.raw 2 0x357dff5 8 0x134020138020204]⟩,⟨2,0xbd47bf6f8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138020204012c02]⟩,⟨2,0x2489460c84,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩,⟨2,0x2573fd7c8,0x110101012001,[.raw 2 0x35dddfd 6 0x13102013602]⟩,⟨2,0x11381ea358,0x1001010102110,[.raw 2 0x1f777d7 6 0x13602013102]⟩,⟨2,0x4b082ee40,0x1211011000011,[.raw 2 0x1d75ff5 22 0x4b371935323402280327141f1e0e3c0d029311012b02]⟩,⟨2,0x1c758a6b18,0x2000110111000,[.raw 2 0x3fd757f 8 0x138020134020204]⟩,⟨2,0x14dd2133c8,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020137020404]⟩,⟨2,0x13d8133c4,0x110101001102,[.raw 2 0x35ddf5f 10 0x1350202040137020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5367.length) := [(0x188cbe5370,13,26),(0x1539564c0,13,45),(0x299d6a99bc,13,47),(0x586922c4fc,13,51),(0x30b69c2638,13,52),(0x195e19da94,13,53),(0xc465519e4,13,54),(0x6d28cb710,14,14),(0x237a046e38,14,22),(0x463b0d83fc,14,45),(0x4595444af0,14,47),(0x15d41a2234,14,52),(0x239211750,15,53),(0x1cab153d40,16,33),(0x53934a968,18,24),(0xde0dc33b0,19,24),(0x278062c788,20,24),(0x8148fca98,20,45),(0x239211750,21,53),(0xd6f866810,22,31),(0x19c9cd0598,22,33),(0x5d8d083a0,22,45),(0x44a21c174,22,51),(0xc9883efd8,22,56),(0x14a9f99c90,23,24),(0x12bfb9f488,24,28),(0x4a5d31a8,24,29),(0x13e3c4c140,24,32),(0x22d7ee69c8,24,33),(0x33a8f00768,24,43),(0x7aae055c84,24,45),(0x12f58e2454,24,56),(0x20e5fbcc88,25,29),(0x747e4f288,26,26),(0x747e4f288,26,29),(0x15116ad08,26,51),(0x1bfb9795ac,26,52),(0x8a4a471754,26,55),(0x2fc12a28bc,27,53),(0xb91d42260,29,32),(0x2d9a47df68,29,33),(0x661293b778,29,46),(0x5da1f9b74,29,47),(0x5da1f9b74,29,51),(0x12331b9e10,29,53),(0x3a1ba893b0,32,32),(0x3cc0dc74,32,38),(0x1237820fac,32,43),(0x1237820fac,32,46),(0x48e69acc,32,51),(0x2f78438df0,32,52),(0x398d7c4f40,32,53),(0x9e96dfa194,32,55),(0x70a5d41dac,33,43),(0x2e824a2af8,33,51),(0x31000a2680,33,52),(0x7ebb68d082,33,53),(0xef132d804,33,56),(0xb1e654388,35,38),(0x49f4cfd90,38,53),(0x2ba42e367,40,53),(0x1d429e0944,43,54),(0x7762e965d6,44,45),(0x42512f4ffc,45,45),(0x4badb9909e,45,54),(0xe1d4472eb,49,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5367 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5367

namespace W113Vega13.C00.N5368
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5368.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3cd4a0d2f73a873550,0x200100111100,[.raw 2 0x3fdf55f 22 0x12b024b371935323402280327141f1e0e3c0d029311]⟩,⟨2,0xc6c40a42ae10b7340,0x110101011102,[.raw 2 0x35ddd5f 8 0x131020204013702]⟩,⟨2,0x6d73c4d9bec81da04,0x101021010011,[.raw 2 0x377ddf5 8 0x12f020404013202]⟩,⟨2,0x20244265918b981698,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020137020204]⟩,⟨2,0x591d682dc1f9abdac,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩,⟨2,0x4bdc528e730bd695c,0x1001010100112,[.raw 2 0x1f777d7 8 0x137020204013102]⟩,⟨2,0x258ba6e6c0b32dc4d8,0x1001010100021,[.raw 2 0x1f777fd 8 0x13702012d020404]⟩,⟨2,0x7cd6e8be80089c968,0x1001011200011,[.raw 2 0x1f75ff5 21 0xa370535052e021f041902150211140f012b020a04]⟩,⟨2,0x1c405db53168ea028c,0x1001010102110,[.raw 2 0x1f777d7 6 0x13602013102]⟩,⟨2,0x4e8aae18c2d908674,0x1201011000011,[.raw 2 0x1f75ff5 10 0x12f020c04012b020a04]⟩,⟨2,0xf825341a639ae62d4,0x1211011000011,[.raw 2 0x1d75ff5 22 0x4b371935323402280327141f1e0e3c0d029311012b02]⟩,⟨2,0x8031544e3fbf270bc,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020137020404]⟩,⟨2,0x145b63ffa91d41f188,0x1010120101100,[.raw 2 0x1ddf75f 8 0x13202012f020404]⟩,⟨2,0x9df9c0d2639883c8,0x1211001000011,[.raw 2 0x1d7dff5 8 0x13402012b020704]⟩,⟨2,0x2d83d256cc1e08c4,0x200110101100,[.raw 2 0x3fd775f 12 0x132012f012b060134020404]⟩,⟨2,0x7d4fec25bf5f12b58,0x1200110111000,[.raw 2 0x1fd757f 12 0x1370133012b020708013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5368.length) := [(0xe3a223a77251bf8a28,2,55),(0x2cfe79a2e88fbcbb40,10,31),(0x123b517cdd25f63c68,13,24),(0x257e075e48afe93a8,13,25),(0x2dd60c2710b0896488,13,26),(0x15a192828b6a92ce0,13,31),(0x300b92e44626722cec,13,46),(0x710a31e3f50b887304,13,47),(0x61ff78c48f83ba974c,13,51),(0x392df02351fe707dc4,13,53),(0x207b9643418256a868,14,14),(0x9968e68b2a2b6ee50,14,26),(0x22b54b92a1fe6a3168,14,33),(0x506a90b45c9fa96720,14,36),(0x113dd7b66d24b3e3a4,14,45),(0x3e897bc74fe7ef1950,14,55),(0x37020680f2893a638,15,33),(0x9c913dbef1c265d2c,15,47),(0xb0b6d6bce461f1950,15,51),(0x2e499d71ef80ad2860,15,53),(0x2428bc7f78c08a9ca8,16,24),(0x27c60043eb40346fe0,18,24),(0x295bd41d6fe6865b24,21,47),(0x1cc917ad72116df050,22,24),(0x2599b45f77ae2e5d8,22,47),(0xed34181499bfafc38,24,25),(0xdabf9984e8f3dff30,24,28),(0x31166476e586c2cae8,24,30),(0x26acd08acdb68db258,24,33),(0x7e5da0b1a9167c10,24,39),(0xac5ed26a302b2f58,24,40),(0x3dc03836151e180c28,24,51),(0x1aa77386d0f83c11c8,24,52),(0x914aa4024e0a6c0b8,25,25),(0x113be36c87115b6028,25,29),(0x4d883d1c574cef6690,25,43),(0x319896786863d1c50,25,49),(0x12c30f4c7a9c6a8c70,25,55),(0x23876daacdc60ab3b8,26,29),(0x32e8a61554b6671948,26,36),(0x1aab08946c95b14270,26,43),(0x2994c588c9dc9c1780,26,47),(0xdc0a826a934ebca9c,26,51),(0xe13025e658c753d98,29,31),(0xb07c2e5eac33216f8,29,32),(0x188bb7845163676a8,29,33),(0x2e499d71ef80ad2860,29,45),(0x7e340da66a14ac9c90,29,47),(0x87d9c66dfc89f0dd38,29,51),(0x1419c41bfabd91e874,31,50),(0x3cb92fc829e74d4b2c,31,51),(0x54b73363e60d945d40,32,36),(0x876965eb7167a8fac8,32,43),(0x17fa222ab9a4a9e20c,32,47),(0x3988ebe1a45a995870,32,53),(0x43e490822d094937cc,32,55),(0x4e8b86297189760b18,33,36),(0x16e70ff1e6a6ca6e08,33,47),(0x1b70ac6c6eed2f3748,33,50),(0x120c3128e11ba5ce8a,33,51),(0x50d6d5a4582fed8b08,33,53),(0x94f57b2f330f01a5,40,51),(0xc19c1cd0cc5a0646,41,51),(0x793f8ed242baae2d8a,44,50),(0x86ad3488f120948024,45,45),(0x7f5ea67b398c94e966,45,56),(0x2bf04907ad2ff7ac12,47,56),(0xb94f4027d91149b6e,48,51),(0xa260ff4973739a7d,49,51),(0x97a3535869fcf72efa,49,53),(0x5e343e7439fcbb0c8,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xff32bfe0ca60d298,![2,0,3,0,-1,-4,1,-2,2,3,1,-2,3]),(0x2094549ed93f03e100,![1,3,1,4,0,-3,-3,2,-1,-1,0,2,1]),(0x28d36316e2502780,![4,-8,0,10,5,20,4,-11,-35,-36,-40,23,24]),(0x15bcac6016a22548,![7,-29,7,9,-34,23,-13,24,5,-20,4,13,-40])]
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
theorem conclusion : AffineWireTree.Solves t5368 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5368

namespace W113Vega13.C00.N5370
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5370
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5370.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x760ed3017b165aa6,0x110201010001,[.raw 2 0x35fddfd 27 0x1360205340a2f052e0a2d052b1424021a08180416041402131917]⟩,⟨2,0x43ffc9f00bf17094,0x210101010001,[.raw 2 0x3ddddfd 33 0x13602283528345033782f2d2e052d01a02b01270c1a121832161010100e019b1b]⟩,⟨2,0x520f370816806c5c,0x110101020001,[.raw 2 0x35ddffd 8 0x136020135020304]⟩,⟨2,0xae0cb3fd4a384c4c,0x200100111100,[.raw 2 0x3fdf55f 33 0x12b0201aa344632782f192e012a0328141f0a170a160a1414101e0e580d03d11b]⟩,⟨2,0x5d6a130486350268,0x110201001110,[.raw 2 0x35fdf57 21 0x12d020a360534052f0a240a220219061802160a11]⟩,⟨2,0x335b8d03c63916fc,0x1201010101110,[.raw 2 0x1f77757 33 0x283528345033782f2d2e052d01a02b01270c1a121832161010100e019b1b013602]⟩,⟨2,0x28f7a9e9268c9af4,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xcbe2a9689b12aaa,0x1001210110001,[.raw 2 0x1f775fd 21 0xa360534052f0a240a220219061802160a11012d02]⟩,⟨2,0x1fd5823008e2e082,0x100101210000,[.raw 2 0x37dddff 26 0x136012e012b06012a01290128012701261421141a461601af11]⟩,⟨2,0x18514f9ab875de9a,0x1011010201111,[.raw 2 0x1d77f55 26 0x12a01290128012701261421141a461601af110136012e012b06]⟩,⟨2,0x6e628c7af8c8c78,0x110121001001,[.raw 2 0x35ddf7d 10 0x1320131012f06013502]⟩,⟨2,0x1e7a25beb4dbed0,0x101021010011,[.raw 2 0x377ddf5 10 0x1350131012f06013202]⟩,⟨2,0x184e0e358823b806,0x1001020110110,[.raw 2 0x1f7f5d7 10 0x1350201320131012f06]⟩,⟨2,0x14e805fd5be15ce8,0x1010120101100,[.raw 2 0x1ddf75f 10 0x1320201350131012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5370.length) := [(0xf5e117bc50f63a0,3,38),(0x24693b69e17a49f0,13,24),(0x25f1f884e1954c5e8,13,36),(0x19bd27068582e3e70,13,47),(0x7f91819b1d1462ca,13,48),(0xad943538fd75a582,13,52),(0x29447cde1e12e760,14,16),(0x158d6523c8c7ff94,14,22),(0x7f4acab8c818f40,14,26),(0xa50f4c30ad4dec0,14,29),(0x1d4951be4cfcdd01c,14,36),(0xe9005b9bc43b394,14,43),(0x544b1d0961799538,14,49),(0xab6f2a00a3c0540c,14,52),(0x6e628c7af8c8c78,15,22),(0x503b6e8b4b3f8100,15,26),(0x113f65f336df5f2c,15,47),(0x1bc48aaa5b91f3a,15,51),(0x2320cfea56976554,16,24),(0x86faa3d83e525530,16,45),(0xf831d4891263ff2,16,51),(0xe098f40967f76c8,16,53),(0x2908b8e0d03b8bdcc,18,35),(0x476c6244caed2c5c,18,51),(0x31ce4a47c474d15e,18,53),(0x6c50c5b1357f8dd4,19,24),(0x5b4181602c0e5fec,19,51),(0x75b244967e7847f0,19,53),(0x2a684712f72d8dc0,22,22),(0xafffe2e1a2c2d28,22,32),(0x23a74bc94f254200,22,35),(0xb90ebad36c07068,22,38),(0x10c4719e12f77a406,22,44),(0xb8439311f54e933c,22,50),(0xd04cb863bfd64626,22,54),(0x84c4dcd6c05fb64,23,24),(0x9dbd48990e3d926c,23,35),(0x23d95c930b2480a4,24,24),(0x462e8b1d47ccb8c,24,25),(0x18bb2d56b383da2c,24,39),(0xe13dae7578970c2,24,40),(0xf4ba9ac8261dc42,24,41),(0x2d65a4e61001166a,24,47),(0xa3a3ee1df23ab0a6,24,51),(0x5feec22972eb2dd0,26,26),(0x943f57a0c7a4b116,26,43),(0xcf62c26870024248,26,47),(0x2b8df68064696d58,26,51),(0xffa443e7e4d58342,28,54),(0x518cd7847d9b8b76,29,45),(0xd65c7d595943c0d4,29,46),(0x8e294c8165bdcc8a,29,47),(0x14849723913dbfbe,31,51),(0xc2a1d91832e6d04c,32,34),(0x3b3274f37ace8b118,32,36),(0xfc3cb73efc9e3258,32,43),(0x87b45ba650a07c18,32,46),(0x877dd90cd224f79e,33,43),(0x15520d703350d076,33,45),(0x59ffabb389ca8838,33,47),(0x32c149feb1ff9086,33,51),(0xec65b2c4edfb2efa,33,52),(0x1f134db7fcfed65a,35,42),(0x3133c77c7a00b284,36,53),(0x2b35fd60ec4e727f,38,47),(0x200b495b855759a4,39,45),(0x1dad355dc58ce2d6,40,54),(0x2ad8a5ad1fa13275,41,45),(0xa2f4272515dc336,41,47),(0x5c3989377bf53d0,42,45),(0x1748a7fbe140c7dec,46,53),(0x9cb08c9ee3831191,48,51),(0x7a49ac16335c5ea9,52,54)]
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
theorem conclusion : AffineWireTree.Solves t5370 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5370

namespace W113Vega13.C00.N5372
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5372
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5372.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x29188,0x200100111100,[.raw 2 0x3fdf55f 33 0x12b0201aa344632782f192e012a0328141f0a170a160a1414101e0e580d03d11b]⟩,⟨2,0x19fb6,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b0205340a322331232e052c01290a22021d04190c160e154b17]⟩,⟨2,81966,0x110102011100,[.raw 2 0x35dfd5f 8 0x13702012e020004]⟩,⟨2,0x2d825,0x1001010102110,[.raw 2 0x1f777d7 6 0x13602013102]⟩,⟨2,90521,0x110101012001,[.raw 2 0x35dddfd 6 0x13102013602]⟩,⟨2,23595,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,0x27f26,0x110102011001,[.raw 2 0x35dfd7d 8 0x13102012e020204]⟩,⟨2,34600,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,36105,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,22772,0x1211011000011,[.raw 2 0x1d75ff5 33 0x1aa344632782f192e012a0328141f0a170a160a1414101e0e580d03d11b012b02]⟩,⟨2,399,0x101001210011,[.raw 2 0x377ddf5 27 0xa340a2f052e192b14230221061d021c021a061902151e17013202]⟩,⟨2,842,0x101021010011,[.raw 2 0x377ddf5 8 0x12f020404013202]⟩,⟨2,30418,0x1010120101100,[.raw 2 0x1ddf75f 8 0x13202012f020404]⟩,⟨2,54004,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x132020a340a2f052e192b14230221061d021c021a061902151e17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5372.length) := [(24102,0,0),(47800,0,1),(47919,0,2),(48071,0,3),(48213,0,4),(48308,0,5),(48259,0,6),(48152,0,7),(48113,0,8),(48055,0,9),(48197,0,10),(47962,0,11),(47933,0,12),(0xaa668,0,13),(34474,0,14),(24467,1,1),(48316,1,2),(48504,1,3),(48066,1,4),(47535,1,5),(47413,1,6),(48157,1,7),(48106,1,8),(48092,1,9),(48113,1,10),(48402,1,11),(48442,1,12),(24498,2,2),(47635,2,3),(47640,2,4),(47996,2,5),(48299,2,6),(47743,2,7),(48258,2,8),(48288,2,9),(47859,2,10),(48353,2,11),(48640,2,12),(0x2993b,2,29),(0x175840,2,47),(0x211458,2,50),(0xc2ea5,2,52),(24304,3,3),(48372,3,4),(47821,3,5),(47603,3,6),(48362,3,7),(47978,3,8),(48010,3,9),(48207,3,10),(48119,3,11),(47971,3,12),(0x3dd36,3,43),(24203,4,4),(48122,4,5),(47975,4,6),(48319,4,7),(47985,4,8),(47992,4,9),(48212,4,10),(47992,4,11),(47834,4,12),(0x17ddde,4,24),(0x10311f,4,47),(24256,5,5),(48578,5,6),(48087,5,7),(48095,5,8),(48141,5,9),(48168,5,10),(47890,5,11),(47896,5,12),(24377,6,6),(47958,6,7),(48199,6,8),(48145,6,9),(48060,6,10),(47959,6,11),(48049,6,12),(24122,7,7),(48081,7,8),(48037,7,9),(48206,7,10),(48042,7,11),(47909,7,12),(24057,8,8),(48157,8,9),(48047,8,10),(48155,8,11),(48222,8,12),(24078,9,9),(48079,9,10),(48143,9,11),(48204,9,12),(24065,10,10),(48039,10,11),(48037,10,12),(0xa9baf,10,47),(24137,11,11),(48335,11,12),(24222,12,12),(0x1e1c5,13,36),(0x1cbfd,13,47),(0x8f84d,13,49),(0x2c959,13,54),(0x69f96,14,36),(0x2f812,14,45),(66812,14,52),(0x1a397,15,24),(19730,15,43),(55012,15,45),(36903,15,47),(0x1ba8b,17,43),(0x231d3,18,43),(22175,20,24),(27833,22,47),(0x2cd53,22,50),(0x59bbc,22,55),(72887,24,29),(76538,24,30),(39522,24,32),(0x125721,24,34),(68610,24,44),(0xa2402,24,46),(0x5bae6,24,51),(95448,24,53),(8901,25,29),(0xaa0c3,25,36),(31092,26,43),(64900,26,51),(0xa6806,29,36),(0x606b9,29,45),(0x73a9b,29,46),(0x58654,29,47),(0x81dd2,29,54),(0x4a63f,32,43),(0x1a8c8,32,49),(0xaf0ea,33,43),(0x276be,33,51),(0x218c9e,35,36),(0x274156,36,53),(0x2e52d1,36,55),(9871,40,49),(0x64bc6,43,43),(81119,43,48),(31448,43,49),(0x3fc2f,43,50),(0x1f1b8c,45,50),(25308,45,55),(32713,46,52),(0x525f0,46,55),(45998,47,50),(0x1718aa,47,53),(0x14636e,47,55),(37827,49,49),(0x9acd9,49,51),(0x2d332,49,55),(0x2fb41,50,50),(0x18a11,52,52),(0x191790,52,53),(0xd9525,52,55),(0x1adcf8,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(594,![9,-40,14,-32,-11,28,40,-11,5,5,-5,-9,-3]),(40817,![0,0,3,0,-2,0,-1,1,1,1,3,-1,-4]),(464,![12,-19,-40,13,21,13,2,15,-7,-7,9,-15,-26]),(36994,![4,-2,2,2,-4,2,-2,4,-3,-3,-2,2,1]),(98600,![2,-2,0,-4,3,4,2,-2,0,-2,0,-3,0]),(35345,![3,-2,0,0,-4,1,-2,1,4,2,4,-3,-3])]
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
theorem conclusion : AffineWireTree.Solves t5372 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5372

namespace W113Vega13.C00.N5374
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5374
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5374.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1e81a76a6196c9680c,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b02233719340a330a2c012801270a1f0e0e140d7813]⟩,⟨2,0x75194e361f962c2cc,0x1001010112001,[.raw 2 0x1f775fd 10 0x1380137013106012d02]⟩,⟨2,0x2e6c211b5735ebdd0,0x1001010100112,[.raw 2 0x1f777d7 8 0x137020204013102]⟩,⟨2,0x52337b5b3eaf75184,0x1001010102110,[.raw 2 0x1f777d7 6 0x13602013102]⟩,⟨2,0x7d37dcdde8d86cd7c,0x1001010120110,[.raw 2 0x1f777d7 6 0x13502013102]⟩,⟨2,0x14dca27cc866a9bf24,0x1001010112100,[.raw 2 0x1f775df 10 0x1380201370131012d06]⟩,⟨2,0x1a4f2b461afb39d74,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013802]⟩,⟨2,0x5432a340ddd9e6714,0x2110101000011,[.raw 2 0x35ddff5 8 0x134022404013802]⟩,⟨2,0x795c8323aa92130d8,0x110101002011,[.raw 2 0x35ddff5 10 0x1370131012d06013802]⟩,⟨2,0xa606958f4430c4d84,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020137020204]⟩,⟨2,0x764da2fe41af35038,0x1001010100012,[.raw 2 0x1f777f7 8 0x137020131020204]⟩,⟨2,0x62b79d91c4e5d6fe0,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩,⟨2,0x3966ac39e52c7403c,0x1001010200111,[.raw 2 0x1f77fd5 14 0x1370202040131012e012b020a08]⟩,⟨2,0x4c52018485914ca14,0x1011011200011,[.raw 2 0x1d75ff5 19 0x5371e311e2e01290a160c150a0a3c0f012b02]⟩,⟨2,0x266ece8684050c188,0x1211011000011,[.raw 2 0x1d75ff5 23 0x233719340a330a2c012801270a1f0e0e140d7813012b02]⟩,⟨2,0xfd666f366bb8a6ce8,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0201370135013106]⟩,⟨2,0x7b50a9800f06086bc,0x111021000011,[.raw 2 0x357dff5 8 0x12c020138022404]⟩,⟨2,0x3b592259847df8cdc,0x1211001000011,[.raw 2 0x1d7dff5 8 0x13402012b020704]⟩,⟨2,0x136c5616a1e6b542a8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404012c02]⟩,⟨2,0x149e3560074157558,0x101001210011,[.raw 2 0x377ddf5 21 0x537052f052b14230221041d021902110f11013202]⟩,⟨2,0x71c5a57d821778054,0x101021010011,[.raw 2 0x377ddf5 10 0x1350131012f06013202]⟩,⟨2,0x297dda4118ce81530,0x211011000111,[.raw 2 0x3d75fd5 12 0x12c02020401370133012b06]⟩,⟨2,0x18c0e1f552ba22a4,0x1200100111000,[.raw 2 0x1fdf57f 12 0x1370133012b06012c020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5374.length) := [(0x50ec803bfdc34035c,2,42),(0x1770448be94ae1950,13,26),(0x205f165a18a4a7b640,13,49),(0x1d36ae70c5bd9d8118,13,51),(0x3eefbdd78b18d40b04,13,52),(0x426ee2a8b4d0017fcc,13,54),(0x167cc087e436fdd128,14,31),(0x1975c77613eee42dc4,14,47),(0x3414b96f845f8cdae8,14,52),(0x5d0cfabdbb2d227da0,14,55),(0x1145032b921d174a10,15,43),(0x1361eb86828f9b9ad0,15,49),(0x42abf2a2b4cd5cd18,15,51),(0x19b407c6a8e269ed54,16,45),(0x1eedeb94aae05efc8,17,24),(0xbcf5087b4f598eefc,17,51),(0x828eb3db12a800f98,18,32),(0x44378be1b623859cc,18,43),(0xc9b53257298049bf8,19,43),(0x1366e55699f6e7d4f0,20,24),(0x238849eba7668ab30,21,21),(0xaca278c016261ee00,21,36),(0xde3cde4b65d3cdf68,21,47),(0x1058a8aec570ad2c6c,21,50),(0x2eb9c71859ebf3440,22,31),(0x47d47c84d53fcc718,22,36),(0x28f7e2a4357375d000,22,50),(0xe6eafed179ee620b0,23,29),(0x7e3e180211ad67888,24,28),(0x41aca44a5df7c40,24,32),(0x178c20133e00692f4,24,38),(0x1b136a625fdfae5e40,24,46),(0x28acee4e2b3a5d970c,24,51),(0xdaab4f1efb390c4e4,24,52),(0xe80e0aa15654c2278,25,29),(0x22ed58f26fa44fa244,25,52),(0x514377903391799a30,25,55),(0x29e3344d080e31be20,26,43),(0x3d56d9e54d3bb898,26,51),(0x473d5beb484f9a60ba,26,55),(0xed02eca9c2e6d1058,27,47),(0x986be270ce25855c,27,50),(0x6a5a2dbd8baace780,29,32),(0x3dfb1c116594bbd748,29,46),(0x22bf92a305deffc340,29,49),(0x744ba1ee8d128191c,29,51),(0x18c4f0f54addab5cc,29,56),(0x13741586f3fb86660,31,31),(0x3465ab3513d9b14b8c,31,45),(0xf81b75ee34810c05c,31,50),(0xf8b0aa73bc1f41078,32,32),(0x1e349b5e50a5af074,32,42),(0x30079cf3d674911f3c,32,46),(0xafedc2e11db4576b8,33,33),(0x6558bd771ae3a54c68,33,51),(0x1688ce878e2466cb08,33,52),(0x5aee9d934fdee559cc,33,55),(0x7aa4d7f88387d7000,36,42),(0x1ea7a930307bcd974,38,46),(0xa73541e28db71b5fd,38,55),(0x6d25ac9c569f3c2e,39,47),(0x777cf72b59644bfee,40,49),(0xe284a36f88c052f8,40,56),(0x101218545f52fe11a,42,50),(0x5d549aac345869c6e,44,47),(0x2924c628dacbb76e6,46,46),(0x2bd33552982cb314ce,52,53),(0x368647c80d0166226,53,55),(0x5a9c81b0e30be68e77,55,56)]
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
theorem conclusion : AffineWireTree.Solves t5374 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5374

namespace W113Vega13.C00.N5375
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5375
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5375.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3227e857c13ce,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x37973bec9e4c0,0x110101010021,[.raw 2 0x35dddfd 10 0x1380135013106013602]⟩,⟨2,0x368c9838dcd0b4,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b02233719340a330a2c012801270a1f0e0e140d7813]⟩,⟨2,0x3d250a80428a8c,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x34fb3272154b2,0x1001010101120,[.raw 2 0x1f7775f 10 0x1360201380135013106]⟩,⟨2,0x26b92cb99f446,0x1001010102110,[.raw 2 0x1f777d7 6 0x13602013102]⟩,⟨2,0x153a75805e8e0,0x1001010120110,[.raw 2 0x1f777d7 6 0x13502013102]⟩,⟨2,0x105a975e332d8a,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩,⟨2,0x10da0552cb45d4,0x1001010100021,[.raw 2 0x1f777fd 10 0x1370201350131012d06]⟩,⟨2,0x82a4a15925450,0x1001010200111,[.raw 2 0x1f77fd5 14 0x1370202040131012e012b020a08]⟩,⟨2,0x252a89aab95a4,0x1211011000011,[.raw 2 0x1d75ff5 23 0x233719340a330a2c012801270a1f0e0e140d7813012b02]⟩,⟨2,0x7259ebca3c460,0x110101211000,[.raw 2 0x35ddd7f 14 0x131012e012b020a080137020204]⟩,⟨2,0x865c5804a10ec,0x101021010011,[.raw 2 0x377ddf5 10 0x1350131012f06013202]⟩,⟨2,0x13fd0cc116484,0x1200100111000,[.raw 2 0x1fdf57f 12 0x1370133012b06012c020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5375.length) := [(0xf1064a0559d2,4,40),(0x8884e57adf8dc,10,20),(0x646859a1705f4,13,13),(0x6d17183809338,13,22),(0x162c3be97d91c,13,23),(0x3d8ddf7080d98,13,24),(0x69d09c0d424d0,13,29),(0x3bc7f6bf26b114,13,47),(0x3330156ccd6c7c,13,49),(0x4bf7b67b2ea1d8,13,51),(0x2c7b7b1218260,14,14),(0x21ea04475e49d8,14,31),(0x2bfc9b8cb7b6,14,39),(0x2062290f8b99d4,14,45),(0xe67237b1dcc2a,14,46),(0x8d80ea4a31de2,14,50),(0x784c1606b2cc4,14,51),(0x36d57599a1a480,14,52),(0x35c577abce3ce,14,56),(0x149f09cdeec5c,15,26),(0x957b4a3c675a6,15,47),(0x1554f6341509b6,15,51),(0x553e7971c9d3c,16,33),(0xd8354a4ea58b0,17,51),(0x18b980d5d40684,20,44),(0x165b63498d7692,20,51),(0x18396672c2554,21,29),(0x37c3bcc48a508,22,22),(0x1b3c012c75cd4c,22,33),(0x1d021ed6e5bb9a,22,50),(0x1beb6f90a1fc64,24,32),(0x901536257aa68,24,38),(0x9830be730436,24,40),(0x33cb418d9f5cf4,24,44),(0x2848638d04b7ba,24,46),(0x2988a58439d48e,24,50),(0x54b39a84111a8,24,51),(0x265aea4976e83c,24,52),(0xf61d31979d7ba,24,56),(0x9350c6c5b7384,25,29),(0x22ac102ac8628,25,35),(0x957b4a3c675a6,25,47),(0x1554f6341509b6,25,52),(0x326e59fdc5054c,26,35),(0x1537055a492f4,26,43),(0x36ab74a552f19c,26,47),(0x3550230d0c988c,26,51),(0xb8867d46a5e8a,27,51),(0x20b12bf0355bb8,29,44),(0x5779941e438fe,29,46),(0x1ae6f1afc29aaa,29,51),(0x444272bd6fc6e,30,47),(0x27c6c4ae88e774,32,32),(0x7b7d65c5fb1e,32,39),(0x21c2e380b2afc,32,40),(0x189200f9154c,32,42),(0x17f5d1bc0af528,32,43),(0x28be7e124e1d04,32,46),(0x32dbb3ac2ec52,32,50),(0x1179f29b7ee3c0,32,56),(0x639e59602501e6,33,47),(0x568743f420a7b8,33,51),(0xa2407bf049cc4,33,52),(0x144b8d68b43b92,33,55),(0x5377d608a058f8,33,56),(0x170ebbd796187,38,44),(0x388d3f65c7fb4,38,47),(0x3b79b50734faf,38,51),(0x1df9d11cfee93,40,49),(0x155a850dbb150,41,47),(0x8bf5b9ca05b3,41,49),(0x3805880fc0c144,53,55)]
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
theorem conclusion : AffineWireTree.Solves t5375 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5375

namespace W113Vega13.C00.N5379
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5379
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5379.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3edd6,0x110101011002,[.raw 2 0x35ddd7f 10 0x1310201350133013206]⟩,⟨2,0x2dc83,0x100100211100,[.raw 2 0x37dfd5f 30 0x12b020a3405330a323c31462e052c02290a23041d02191a161615018219]⟩,⟨2,10442,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350132012c06]⟩,⟨2,55416,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350132012b06012c02]⟩,⟨2,61800,0x2010110101100,[.raw 2 0x3dd775f 6 0x13202013502]⟩,⟨2,77195,0x1010210101100,[.raw 2 0x1df775f 23 0x132020a350533052f052d052b0a24061d021802171413]⟩,⟨2,29599,0x1001010100112,[.raw 2 0x1f777d7 10 0x1350133013206013102]⟩,⟨2,52126,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201350132012b06]⟩,⟨2,17347,0x101201010011,[.raw 2 0x377ddf5 23 0xa350533052f052d052b0a24061d021802171413013202]⟩,⟨2,62940,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1350132012c06012b02]⟩,⟨2,0x1ff67,0x110101011200,[.raw 2 0x35ddd7f 10 0x1360201350133013206]⟩,⟨2,33219,0x1110101010002,[.raw 2 0x15dddff 8 0x134020133020304]⟩,⟨2,23979,0x1010101112,[.raw 2 0x3f77757 8 0x133020304013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5379.length) := [(25556,0,0),(51112,0,1),(50771,0,2),(51521,0,3),(51050,0,4),(50907,0,5),(51031,0,6),(51273,0,7),(51107,0,8),(51104,0,9),(51068,0,10),(51022,0,11),(50844,0,12),(25630,1,1),(50613,1,2),(51140,1,3),(51242,1,4),(51015,1,5),(51029,1,6),(51025,1,7),(51017,1,8),(50786,1,9),(50760,1,10),(51388,1,11),(51494,1,12),(0x6b1a4,1,24),(0x33bef,1,49),(25449,2,2),(52011,2,3),(50762,2,4),(51495,2,5),(51687,2,6),(51130,2,7),(51292,2,8),(51966,2,9),(51816,2,10),(49444,2,11),(49229,2,12),(90055,3,3),(50654,3,4),(49791,3,5),(49908,3,6),(52165,3,7),(51049,3,8),(50930,3,9),(51069,3,10),(52221,3,11),(51398,3,12),(0xa2142,3,13),(0x35037,3,16),(0x1d996,3,24),(0x36c04,3,29),(0x480a99,3,34),(0x1689e7,3,43),(25692,4,4),(51235,4,5),(51120,4,6),(50720,4,7),(50969,4,8),(50647,4,9),(50675,4,10),(51473,4,11),(51861,4,12),(0x9ab6c,4,24),(0x9a4e1,4,36),(0x26c1e8,4,47),(0x1ad007,4,49),(25841,5,5),(51387,5,6),(50179,5,7),(50972,5,8),(50920,5,9),(50984,5,10),(51112,5,11),(51682,5,12),(25610,6,6),(50457,6,7),(50967,6,8),(50980,6,9),(51097,6,10),(51249,6,11),(51548,6,12),(26057,7,7),(51211,7,8),(51227,7,9),(51234,7,10),(51274,7,11),(50461,7,12),(25519,8,8),(51157,8,9),(51130,8,10),(51055,8,11),(50974,8,12),(25780,9,9),(51633,9,10),(50708,9,11),(50316,9,12),(25830,10,10),(50566,10,11),(50161,10,12),(0x17bb19,10,36),(0x4adcf,10,45),(0x2c3093,10,47),(25492,11,11),(51239,11,12),(26042,12,12),(24244,13,18),(60212,13,24),(40837,13,46),(0x39a30,14,51),(37787,15,24),(0x54b26,15,45),(0x1c913,15,49),(0x783eb,18,54),(0x31d50,20,49),(0x3f5cc,22,45),(42844,22,50),(4620,24,24),(0x2f6d1,24,29),(0x10e9df,24,34),(38592,24,43),(0x9f3b5,24,46),(0xa5fd3,24,49),(0x3be94,29,36),(0xc34b7,29,45),(0x9073f,29,46),(0x1d89e,29,47),(0x1165e9,29,49),(93895,29,51),(96187,32,36),(0x427863,34,36),(0x45c9b,34,45),(0x2ee9c,34,47),(0xd30cb,34,49),(0x2f16fa,34,51),(0x131212,35,36),(79836,35,47),(0x24606b,36,46),(0x1878a4,36,49),(0x384ac,36,52),(0x5ba01,36,53),(0x3f46c4,36,54),(0xe431f,43,43),(0x305c5,43,49),(0x973ef,43,51),(0x14bd51,43,53),(0xcde6c,43,54),(90350,45,50),(0xc9b24,45,51),(0xed884,45,54),(0x4f49a,46,46),(0x1d490d,46,51),(0xa3df1,46,52),(0x46052,46,53),(0x138104,46,54),(0xa7fe2,47,51),(0x1726b3,47,54),(0x8650c,49,49),(0xe4fd7,50,50),(0x136b64,50,54),(0x8a1ef,51,51),(0x1cba71,51,52),(0x4e844,52,52),(0x2bdff,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(977,![10,9,-19,40,-1,-33,-25,36,1,-11,-11,26,7]),(51436,![1,0,4,-3,-1,-2,-2,0,0,-1,0,3,2]),(185,![8,0,40,-34,-7,-15,-19,3,-3,-5,1,29,22]),(1331,![3,-12,32,12,-20,-14,-8,20,5,23,25,-16,-40])]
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
theorem conclusion : AffineWireTree.Solves t5379 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5379

namespace W113Vega13.C00.N5382
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5382
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5382.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x10d7cc7fbf78,0x200100111100,[.raw 2 0x3fdf55f 30 0x12b0201af380293364b3201af304b2f04280b27281f6e0e01b40d078415]⟩,⟨2,0x17ccdcda1fd8,0x110201000011,[.raw 2 0x35fdff5 24 0x138022404012a01290128012701261421141a461801af11]⟩,⟨2,0x7e8c0d25170,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013602]⟩,⟨2,0xaaeef44d774,0x1001010110021,[.raw 2 0x1f775fd 8 0x136020404012d02]⟩,⟨2,0x23bb37929a8,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020136020404]⟩,⟨2,0x1bcecde760,0x110101011002,[.raw 2 0x35ddd7f 10 0x1310201350133013206]⟩,⟨2,0x58be714a4e0,0x1001010100012,[.raw 2 0x1f777f7 8 0x136020131020204]⟩,⟨2,0x6d32d7bdec8,0x1001010100112,[.raw 2 0x1f777d7 10 0x1350133013206013102]⟩,⟨2,0x79877824200,0x1211011000011,[.raw 2 0x1d75ff5 30 0x1af380293364b3201af304b2f04280b27281f6e0e01b40d078415012b02]⟩,⟨2,0x1370e1643138,0x112001000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x49335292b48,0x110100201100,[.raw 2 0x35dff5f 26 0x1380132012b06012a01290128012701261421141a461901af11]⟩,⟨2,0x1410570ddd0,0x110102011001,[.raw 2 0x35dfd7d 8 0x13102012e020204]⟩,⟨2,0x1483b52c98,0x110101211000,[.raw 2 0x35ddd7f 16 0x131012e012b020a0801350133013206]⟩,⟨2,0x3793d25f450,0x1001010200111,[.raw 2 0x1f77fd5 16 0x13501330132060131012e012b020a08]⟩,⟨2,0x1a8ce7c4778,0x210100101100,[.raw 2 0x3ddf75f 23 0x1380132012b060a35052f021f02190218020f020d0f0f]⟩,⟨2,0x2abc72cdff0,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x67b843298d4,0x1001210110001,[.raw 2 0x1f775fd 27 0x14360f340a3305320a31052f0220041d02190a18020f1917012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5382.length) := [(0x12c74767ab8,2,42),(0x5ec9388b890,13,22),(0x407c1568f80,13,31),(0x6a769456688,13,45),(0x14aa350dd178,13,47),(0x478b782d1248,13,48),(0x3bd624495288,13,56),(0x1f11b3f6d30,14,14),(0x128239369e0,14,16),(0x12bc0d800d0,14,20),(0xdd6e5ed2ac0,14,24),(0xe2b56e93650,14,31),(0x71dfd66b00,14,39),(0x81f20b8f30,14,42),(0xf0569639ac0,14,52),(0x26a98936d9f0,14,54),(0x16e41d72b6a0,15,35),(0x8b110089a0,16,33),(0xb816d06810,20,32),(0x2ed621c0208,20,49),(0x2ed621c0208,21,46),(0x1e8d5270460,22,47),(0x1e8d5270460,22,50),(0x1a4346903980,23,24),(0x2d681c9f5d0,24,32),(0x122955c11d0,24,38),(0x2b033acc5cc8,24,46),(0x2ed621c0208,24,47),(0xa6db650a608,24,48),(0x7cd1c624fa8,24,49),(0xce69baec908,24,52),(0x77318870ac0,25,25),(0x375b9476b00,25,29),(0x152ea603b80,25,46),(0x4404c7c3d88,25,52),(0x2ed621c0208,25,53),(0x37bf4489bdc8,25,54),(0x1e8d5270460,26,48),(0x45c460d50b0,26,49),(0x72dae983f90,27,46),(0x75882ccf9c0,27,49),(0x193e4351620,29,32),(0x1a66a43cbc78,29,46),(0x1a3bd0080248,29,49),(0xd39414b2d78,31,45),(0xd0e6d167348,31,49),(0x2411806445a0,31,50),(0x2411806445a0,31,56),(0x15e6049c3bd0,32,32),(0x4b99b250630,32,43),(0x1474ff861860,32,46),(0x1466efe36d08,32,52),(0x1fb59a8fa6f0,32,54),(0x12f262edff50,32,56),(0x251e0cb7419e,33,45),(0xa9bece27290,33,46),(0x1869f6b3c220,33,47),(0x1e8ea0670e10,33,48),(0xce69baec908,33,52),(0xe94ebcc8588,33,53),(0x226529882970,33,54),(0x3938ec47168,38,46),(0x7a9849b92b,39,45),(0x27cafc9d2bc,40,49),(0xe335fd5d1df,45,45)]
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
theorem conclusion : AffineWireTree.Solves t5382 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5382

namespace W113Vega13.C00.N5383
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5383
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5383.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,35154,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350132012c06]⟩,⟨2,7666,0x1001010100112,[.raw 2 0x1f777d7 10 0x1350133013206013102]⟩,⟨2,4588,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040136020604]⟩,⟨2,33334,0x110101011002,[.raw 2 0x35ddd7f 10 0x1310201350133013206]⟩,⟨2,19342,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1350132012c06012b02]⟩,⟨2,31044,0x111001020011,[.raw 2 0x357dff5 6 0x13702013802]⟩,⟨2,4450,0x1001010110021,[.raw 2 0x1f775fd 10 0x1380137013606012d02]⟩,⟨2,1892,0x1001210110001,[.raw 2 0x1f775fd 27 0x14360f340a3305320a31052f0220041d02190a18020f1917012d02]⟩,⟨2,13270,0x110101011102,[.raw 2 0x35ddd5f 8 0x131020204013602]⟩,⟨2,21664,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0201380137013606]⟩,⟨2,22898,0x1001010200111,[.raw 2 0x1f77fd5 16 0x13501330132060131012e012b020a08]⟩,⟨2,27902,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5383.length) := [(0x43d5a,2,54),(0x48af8,3,13),(0x1d254,3,15),(0x5af46,4,52),(0x462e4,6,29),(0x235d2,9,56),(51150,13,47),(51150,13,53),(30908,14,14),(21416,14,22),(0x3d540,14,36),(40070,14,45),(3410,14,50),(15130,14,54),(10020,15,49),(19120,20,49),(2188,22,22),(36360,22,45),(12790,22,49),(50670,22,50),(66524,24,24),(52712,24,25),(3808,24,32),(48920,24,43),(0x53872,24,45),(17340,24,46),(0x443fe,24,49),(5470,24,53),(0x27286,24,54),(18670,25,52),(52660,26,43),(8490,26,47),(3020,26,53),(18670,26,54),(17690,29,45),(30940,29,46),(84850,29,49),(4870,31,50),(40460,32,36),(0x232bc,32,43),(0x232bc,32,46),(84550,32,50),(86650,32,51),(81180,32,52),(0x1a3f6,33,43),(75140,33,45),(16750,33,47),(3550,33,53),(0x28974,33,54),(12800,35,50),(27350,35,52),(5520,38,56),(0x1afd6,43,45),(0x1a068,43,49),(0x2a012,43,56),(0x43396,45,45),(0x6c967,45,49),(0x2ea31,45,50),(46675,45,52),(0x53598,45,55),(57350,46,46),(0x21278,46,51),(89125,46,52),(21100,46,55),(0x30f98,47,50),(32975,47,56),(0x4df5d,49,49),(0x30638,49,50),(0x2e99b,49,55),(60250,50,50),(29000,50,51),(0x4313e,52,56),(0x761d8,54,55),(0x4f5a1,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5383 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5383

namespace W113Vega13.C00.N5384
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5384.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xcb42b8,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350132012c06]⟩,⟨2,0xa5d774,0x2000110101100,[.raw 2 0x3fd775f 8 0x137020135020a04]⟩,⟨2,0x4721c6,0x111021010011,[.raw 2 0x357ddf5 8 0x12c020404013702]⟩,⟨2,0x52aef2,0x111021000011,[.raw 2 0x357dff5 8 0x12c020137020404]⟩,⟨2,0x37a418,0x1001010100112,[.raw 2 0x1f777d7 10 0x1350133013206013102]⟩,⟨2,0x6809c6,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020404012c02]⟩,⟨2,0x6a82f4,0x1001010200111,[.raw 2 0x1f77fd5 16 0x13501330132060131012e012b020a08]⟩,⟨2,0x9e88a2,0x110101011002,[.raw 2 0x35ddd7f 10 0x1310201350133013206]⟩,⟨2,0x1b4b72,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1350132012c06012b02]⟩,⟨2,0x3387a0,0x110101011102,[.raw 2 0x35ddd5f 8 0x131020204013602]⟩,⟨2,0x6d8d26,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13602012a012901280127012614214620141a01af11]⟩,⟨2,0x2e0dd8,0x1001210110001,[.raw 2 0x1f775fd 27 0x14360f340a3305320a31052f0220041d02190a18020f1917012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5384.length) := [(0x84dc9f4,2,46),(0x13873e4,2,50),(0x2e7cd48,2,52),(0x6848d6a,2,54),(0x34f8d3e,2,55),(0x8540b0c,3,13),(0x2354f10,3,24),(0x47f5a18,3,49),(0xbc08126,4,53),(0xc9b904,4,55),(0x27500c4,6,29),(0x1610ee4,9,33),(0xbaad60,10,25),(0x11afc01a,10,55),(0x25526c,13,13),(0x68eeb8,13,14),(0xa58b4,13,26),(0x15278ac,13,49),(0xc496e,13,53),(0x7c2064,14,14),(0x114104,14,21),(0x67d7e4,14,33),(0x5b0342,14,45),(0xc496e,14,51),(0x8a838c,20,24),(0xe64538,20,49),(0x88793a,21,51),(0x83e008,22,33),(0x182ddd0,22,45),(0x2b228a,22,46),(0xc7bb22,22,49),(0xa29af8,23,24),(0x3fd2e4,24,24),(0x323114,24,25),(0xd810f4,24,29),(0x1c3e8fc,24,43),(0x202da6c,24,45),(0x6386a2,24,46),(0x23b56b2,24,49),(0x20fe0f4,24,55),(0x88793a,25,53),(0x288c078,26,34),(0x212abe0,26,54),(0xe8c13c,29,32),(0x7c2fcc,29,45),(0x1c69336,29,46),(0x242c302,29,49),(0x7ec034,32,32),(0xa9f27c,32,43),(0xd51506,32,46),(0x40525e,32,50),(0x1f9474a,32,55),(0x21a0a0c,33,43),(0x414eac,33,47),(0x226064,33,48),(0x1eee48,33,53),(0x13f5c18,33,55),(0xa9f9ca,35,38),(0x1d5c185,43,45),(0x1d5c185,43,49),(0x378f318,45,45),(0x247939b,45,49),(0x34dfa9b,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5384 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5384

namespace W113Vega13.C00.N5386
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5386
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5386.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x493473d2,0x110101010002,[.raw 2 0x35dddff 10 0x136020133020c020306]⟩,⟨2,0xdd807acc,0x110201010001,[.raw 2 0x35fddfd 23 0x13602052f052e052d052b0a24021d041804160a0c0a13]⟩,⟨2,0x393f695a,0x110102010001,[.raw 2 0x35dfdfd 10 0x13602012e0203020206]⟩,⟨2,0x1c461420,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020133020c04]⟩,⟨2,0xbfb79016,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa3905ef4,0x1001010101112,[.raw 2 0x1f77757 10 0x133020c020306013602]⟩,⟨2,0x7f978d6a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x6351794a,0x110101211000,[.raw 2 0x35ddd7f 14 0x131012e012b020a080133020c04]⟩,⟨2,0x6f613842,0x1010120101100,[.raw 2 0x1ddf75f 8 0x13202012f020404]⟩,⟨2,0xab59e74,0x1011010200111,[.raw 2 0x1d77fd5 14 0x133020c020a060131012e012b06]⟩,⟨2,0x1682b05c,0x1011010201111,[.raw 2 0x1d77f55 26 0x12a01290128012701261421141a461601af110136012e012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5386.length) := [(0xc9aa5d7cc,2,6),(0x62879e374,2,46),(0xd7beef88,3,13),(0x96a1bcb0,3,38),(0xa73695794,4,47),(0xc75cccf5a,10,47),(0x1954e50e8,10,50),(0x9b65df2e,10,53),(0x4e86da71c,12,13),(0x688ecc00,12,14),(0x2a04c7be0,12,26),(0x930d2a80,12,33),(0x931458,13,18),(0xee27eb58,13,22),(0x3415ea30,13,24),(0x4e47cc70,13,29),(0x43e31a76c,13,36),(0x6da50f1a,13,45),(0x3b5225b60,13,47),(0xd6ed08f6,13,48),(0x47094060,14,22),(0x7b0ab5ec,16,24),(0x2a78022e,16,45),(0x17ddf1ba4,17,35),(0xd5154674,18,35),(0x140ae72c,20,24),(0x12d4360c4,20,45),(0x6adb8804,20,54),(0x2a78022e,21,45),(0x7c0b08ac,22,49),(0x2b3eb4384,22,53),(0x21e55bafc,23,35),(0x90073a9c,24,24),(0xd639b2c4,24,29),(0x228e1d1a4,24,36),(0xba7caea,24,39),(0xd26ac6,24,40),(0x1a5abc6c,24,41),(0x351c3784c,24,46),(0x866004b0,24,47),(0x1462c4d26,24,48),(0x35668296,24,52),(0xd6086d68,26,26),(0x26b195fb0,26,43),(0xc8a103ec,26,45),(0x4cf0ae32,26,46),(0x27df5c312,29,46),(0x358c1844,29,49),(0x288c30c5a,29,54),(0x6036e88,30,45),(0x403337a00,32,36),(0x21e28b17e,32,43),(0xbec9f78e,32,47),(0x1857c372,32,50),(0x35794d22,32,51),(0x697e525c,32,53),(0x5fcd1194,33,43),(0x9af1bf0e,33,45),(0xb1afa454,33,48),(0x54af52400,35,46),(0x2d438a5f,39,45),(0x1b0fbb38,40,54),(0x30d5bffd,41,45),(0x747c555,42,45),(0x82b27f00,48,49),(0xdeb97c90,49,49),(0x8858fa51,50,54),(0x91bb1354,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5386 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5386

namespace W113Vega13.C00.N5388
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5388
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5388.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2aeb55e,0x110101011002,[.raw 2 0x35ddd7f 10 0x1310201360134013306]⟩,⟨2,0xbd3910e,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201360134012c06]⟩,⟨2,0xa100cbe,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x342069e,0x110101012001,[.raw 2 0x35dddfd 6 0x13102013602]⟩,⟨2,0x9f99ea,0x110101010021,[.raw 2 0x35dddfd 8 0x137020404013602]⟩,⟨2,0x343c9da,0x10120101100,[.raw 2 0x3ddf75f 23 0x1350205360a340a2f052e052b0221021a0218040d0f13]⟩,⟨2,0x9f99ea,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x34733b8,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1360134012c06012b02]⟩,⟨2,0x25a7522,0x1001010101120,[.raw 2 0x1f7775f 8 0x136020137020404]⟩,⟨2,0xe76642,0x110101211000,[.raw 2 0x35ddd7f 16 0x131012e012b020a0801360134013306]⟩,⟨2,0x3040f74,0x1001010200111,[.raw 2 0x1f77fd5 16 0x13601340133060131012e012b020a08]⟩,⟨2,0x4d24ac,0x101021010011,[.raw 2 0x377ddf5 8 0x12f020404013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5388.length) := [(0xfabf48c,2,35),(0x4e458a5a,2,46),(0x1d9c1d74,10,24),(0x4a6b782c,10,47),(0x78894cc,10,53),(0x655c8c0,13,13),(0x4c8ffc,13,16),(0x1cc854,13,22),(0x5e59870,13,24),(0xe19743c,13,45),(0x8672d54,13,47),(0xa7b2e60,13,48),(0xec4d660,13,49),(0x21204ba,13,50),(0x19e19038,13,54),(0xd45cc9a,13,55),(0x55d6abc,14,14),(0x1a284,14,22),(0x991ff8,14,25),(0x156ace4,14,26),(0xa54888,14,31),(0x1be27f4,14,33),(0x302839a,14,50),(0x9334ce,14,52),(0x7af69bc,14,55),(0x495f048,15,24),(0x70548ec,15,45),(0xc83822,15,49),(0x58cd898,17,32),(0x113cd04,22,33),(0x1aebf4e6,22,45),(0x1fc995e,22,49),(0xee24b3c,22,52),(0xee24b3c,22,53),(0x19be13c,24,29),(0xdf77e6,24,38),(0x8f2426,24,39),(0xcb95738,24,45),(0xc3640aa,24,46),(0x10a0086,24,48),(0x6aecb20,24,49),(0x2c9f5520,26,35),(0x1052f142,26,43),(0x12b9d752,26,49),(0x9e23d4,29,45),(0x11e5b9f4,29,46),(0xc46ccfe,29,49),(0x1956df92,32,43),(0x1a164788,32,46),(0x2f5888e,32,47),(0x416310a,32,49),(0x5b5453c,32,51),(0x1125f3ee,32,52),(0x1551431a,32,53),(0x152b70a4,32,55),(0x12ffaa5c,33,35),(0x13f8c6,33,43),(0x73a1586,33,47),(0x5b7d70c,33,48),(0x85c53ca,33,49),(0x3963f86,33,52),(0x26ee9a5a,33,55),(0x57e473,38,45),(0x3766cd8,38,49),(0x1920a8be,43,45),(0x161504f3,45,45),(0x299014f,45,53),(0x299014f,49,53),(0x12a44dc4,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5388 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5388

namespace W113Vega13.C00.N5389
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5389
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5389.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x409ed45c06c14eaba8,0x110101012001,[.raw 2 0x35dddfd 6 0x13102013602]⟩,⟨2,0x42af330d88e237afdc,0x1001010102110,[.raw 2 0x1f777d7 6 0x13602013102]⟩,⟨2,0x2ba210ac051397c7f4,0x110101011002,[.raw 2 0x35ddd7f 10 0x1310201360134013306]⟩,⟨2,0x249f5c7f9120c73068,0x1001010100112,[.raw 2 0x1f777d7 10 0x1360134013306013102]⟩,⟨2,0x5765708ae601883dca,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201360134012c06]⟩,⟨2,0x10389d6f41c31cb072,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b020a350f345031052f5f2e03290a23041d02192616201501b417]⟩,⟨2,0x40958e3a5907e37472,0x10120101100,[.raw 2 0x3ddf75f 23 0x1350205360a340a2f052e052b0221021a0218040d0f13]⟩,⟨2,0x30a899d2d86cff726e,0x110101001210,[.raw 2 0x35ddf77 10 0x12d0201370134013306]⟩,⟨2,0x279011676b3677c242,0x1001010111200,[.raw 2 0x1f7757f 10 0x1370201340133012d06]⟩,⟨2,0xe9882c99b8930ec5e,0x1001010110201,[.raw 2 0x1f775fd 10 0x1370134013306012d02]⟩,⟨2,0x309e8bce8fec78b9e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x203e5a3e6e6610c2ba,0x110101211000,[.raw 2 0x35ddd7f 16 0x131012e012b020a0801360134013306]⟩,⟨2,0x2e0095b93fd2e833da,0x111021000011,[.raw 2 0x357dff5 8 0x12c020137022404]⟩,⟨2,0x9ec378bfdd35deb22,0x1011011200011,[.raw 2 0x1d75ff5 28 0xa350f345031052f5f2e03290a23041d02192616201501b417012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5389.length) := [(0x3826d5188a07c509b8,13,24),(0x10a00e88432cb493560,13,47),(0x1321a86a9d72cb65bc6,13,48),(0x1b57378cbbcd7795e34,13,54),(0xad1cbfcd0a3757c7c,14,16),(0x2e8582f36cfbae841c,14,22),(0x77d11babe817bad758,14,34),(0x10157d511869c666a80,14,36),(0x117108c2b23e2fd4e0,14,45),(0x8fdd7639504818ef56,14,47),(0xa8c787ac03eea64fc,16,22),(0x7d9e613b2dd09f8e84,16,45),(0x6aa2b751e737d39cb4,16,55),(0x35f6c8c8c40eb3d88,17,29),(0x2c0aa92706bf8a788,17,34),(0x98b8cf988168acd4c6,17,46),(0x90f530f969d91dccc2,17,53),(0xeee33ded5d651b448,18,29),(0xb0df779811406e9154,18,43),(0x1009e56b580f7a98f2,18,51),(0xb4fd124ef89462488c,18,52),(0x8bd739c89150e0a7ee,18,53),(0xadbab23b71297d7e7c,18,55),(0x409fc4f3ec0c9aa344,19,43),(0x7516085d89942e71ec,19,55),(0x4a281f888d975536e4,20,24),(0x890e1cb41d556a81b6,21,46),(0x34d0a419df1d3892e8,21,51),(0xfbada21b37d0d35148,21,52),(0x163f83b373ec72a2c,22,22),(0xcbd8dd13f2125b058,22,24),(0x1592f2cc54410dfff0,22,31),(0x176a1611e0fdf00dfc,22,54),(0xa7a37c72dcb5f2760,23,29),(0x42f093de6a735652c4,23,53),(0x1c5d44ba82cd0c658,24,24),(0x2f9bac71036ee62b28,24,29),(0x204d7dfd85c78e726a4,24,34),(0x13f4c33335988190c,24,40),(0xb9a1636c0ef4298fe6,24,46),(0x27ab1ed19ae8f3744c,24,54),(0x655f3cbdf650577d2,25,43),(0x214ab0910599e696e0,25,51),(0xe2221f3a0ac44ec938,26,43),(0x196525a0dec9e96ef6,26,55),(0x5e77639a003d4afcc,29,29),(0xee49f3f6b4ebb68b4,29,45),(0x17563d1268c6dbe58fe,29,46),(0x7bf7dd413118739b7e,29,47),(0xbab10bf0537c827412,29,48),(0x2521fbdcd3e2e165d8,30,43),(0x9864fb662d9bb6bcaa,31,52),(0x35bc479b4435ea001c,31,53),(0x68601e3b77691ab6e0,32,36),(0x65809cfe87f27b31d4,32,43),(0x7d7e2badb503d6ec0e,32,45),(0x625c5fa15f034b4ab6,32,46),(0x1015acd04ce755c3e48,32,47),(0x2098bc26fb1959d7d2,32,51),(0x110277a816b0c3082a6,32,52),(0x15d15a53d0598a4350,33,49),(0x83d4d725baa1caf236,33,52),(0x756c625f69ee8b1b8,35,42),(0x16e01249a16df022fcc,35,51),(0x157dda33649ee5704,38,49),(0x8a8cd1f78624277bc,39,45),(0x9c9f9523b697e0ec,39,52),(0x211ba38e9edb1820c,40,43),(0x19a40933b7f0cf0788,40,49),(0x45ac24bcb5b36e103,40,52),(0xefa255f76a013cf07,42,45),(0x603599a509ef45858,42,51),(0x8ac68ba0ce0091477,42,52),(0x6a2accb0248231f8fe,45,45),(0xcf4b9bcc380d821e3c,45,53),(0x72085ffd151540517b,46,51),(0x77e851cdade233d2b7,51,51),(0x1aa5c8a597c3904f163,53,53)]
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
theorem conclusion : AffineWireTree.Solves t5389 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5389

namespace W113Vega13.C00.N5392
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5392
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5392.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x215d9,0x1001010100112,[.raw 2 0x1f777d7 8 0x133020c04013102]⟩,⟨2,17894,0x1001010102110,[.raw 2 0x1f777d7 8 0x134020c04013102]⟩,⟨2,0x26da5,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,96183,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b020532053105300a2e052c0a22021d0219021604151415]⟩,⟨2,0x2fe1a,0x110101012001,[.raw 2 0x35dddfd 8 0x131020134020c04]⟩,⟨2,20618,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020133020c04]⟩,⟨2,0x1c3df,0x1010120101100,[.raw 2 0x1ddf75f 8 0x13202012f020404]⟩,⟨2,0x1bf2b,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x20562,0x110101011200,[.raw 2 0x35ddd7f 8 0x136020133020c04]⟩,⟨2,10773,0x110100211100,[.raw 2 0x35dfd5f 12 0x12b020a0401330130012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5392.length) := [(5563,0,0),(10866,0,1),(11049,0,2),(10844,0,3),(11021,0,4),(11251,0,5),(11295,0,6),(10919,0,7),(11063,0,8),(11116,0,9),(11067,0,10),(10981,0,11),(11051,0,12),(0x4b978,0,13),(5980,1,1),(10860,1,2),(12077,1,3),(11291,1,4),(10028,1,5),(10047,1,6),(11708,1,7),(10957,1,8),(10914,1,9),(11175,1,10),(11569,1,11),(0x1c8c48,1,12),(5538,2,2),(10890,2,3),(11043,2,4),(11271,2,5),(11244,2,6),(10922,2,7),(11103,2,8),(11066,2,9),(11030,2,10),(10962,2,11),(11068,2,12),(6028,3,3),(11266,3,4),(10015,3,5),(10011,3,6),(11733,3,7),(10918,3,8),(10936,3,9),(11107,3,10),(11505,3,11),(11073,3,12),(53895,3,13),(0x2b24f,3,29),(5540,4,4),(10833,4,5),(10848,4,6),(11192,4,7),(11032,4,8),(11025,4,9),(11077,4,10),(11139,4,11),(11052,4,12),(0x88256,4,46),(0x190a91,4,47),(0x1966af,4,49),(6083,5,5),(12104,5,6),(10379,5,7),(11193,5,8),(11186,5,9),(10978,5,10),(10564,5,11),(11039,5,12),(6064,6,6),(10360,6,7),(11190,6,8),(11185,6,9),(11000,6,10),(10590,6,11),(11029,6,12),(5763,7,7),(10983,7,8),(10982,7,9),(11112,7,10),(11370,7,11),(11072,7,12),(5530,8,8),(11094,8,9),(11019,8,10),(10974,8,11),(11065,8,12),(5536,9,9),(11058,9,10),(11007,9,11),(11043,9,12),(5524,10,10),(11082,10,11),(11067,10,12),(0x2364f3,10,47),(5626,11,11),(11067,11,12),(0x28de2f,12,12),(0xb0545,12,26),(0x1a3bba,12,43),(0x578bb,12,51),(49278,13,23),(0x2fdfd,13,24),(0x61884,13,47),(0x4a646,13,48),(75791,13,49),(0x1c4a1,14,36),(0x64762,14,45),(67883,14,53),(22693,15,24),(0x4df1e,15,45),(61666,15,52),(81714,16,24),(24965,16,45),(13955,16,52),(0x1e191,17,36),(0x372c9,17,43),(29139,18,43),(0x3ae9c,18,54),(99583,20,52),(0x1aca6,22,29),(0x2dd3d,22,47),(0x72668,22,50),(0x20924,22,52),(83355,23,29),(16978,24,24),(0x428a6,24,29),(0xca0e4,24,34),(17194,24,36),(0xc1501,24,46),(59595,24,47),(0xba5fd,24,49),(0xaf9c6,24,50),(0x59ab9,24,52),(60810,25,29),(0x634a5,25,36),(53213,25,49),(0x82f9e,26,43),(67521,26,46),(0x39a66,29,36),(0xd3521,29,45),(0x425fb,29,46),(0x25bd1,29,47),(0x52820,29,49),(90067,29,52),(0x1009f5,32,36),(74608,32,49),(0x1f040,34,47),(0xc858b,34,51),(0x5e189,34,53),(0x7a656,35,49),(184,36,38),(0xa074e,36,54),(6382,40,51),(0xb5a31,43,43),(0x4c04b,43,45),(0x55544,43,46),(0xa5f23,45,50),(0xc72ba,46,54),(0xae3ff,47,51),(0x910b4,47,54),(0x13e479,49,49),(0x9a9e8,49,50),(0x2d58c,50,50),(0x213b9,50,51),(0xee91c,50,53),(42922,52,52),(98728,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(930,![8,-38,7,-39,-8,40,40,-26,5,5,-3,-18,-1]),(40017,![4,-3,3,-1,-1,-1,-2,2,0,0,0,2,0])]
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
theorem conclusion : AffineWireTree.Solves t5392 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5392

namespace W113Vega13.C00.N5395
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5395
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5395.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x267c3dfb68867b5b852855c04,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201370132012c06]⟩,⟨2,0xa95aeba32649e4208d79d6ec,0x100100211100,[.raw 2 0x37dfd5f 19 0x12b0205361e311e2e01290a160c150a0a3c0f]⟩,⟨2,0x995c618dac779cc6a2eb9218,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370132012b06012c02]⟩,⟨2,0x1ca4d73cbce38781f4cba3c02,0x1001010102110,[.raw 2 0x1f777d7 10 0x1370134013206013102]⟩,⟨2,0x411f69e56d1a6af0101651e6,0x1001010100112,[.raw 2 0x1f777d7 10 0x1380136012b06013102]⟩,⟨2,0x137d5ec76f5f61348f3e1ef26,0x110101011002,[.raw 2 0x35ddd7f 10 0x1310201380136012b06]⟩,⟨2,0x1b303ebb70e7093e2099c820,0x101021010011,[.raw 2 0x377ddf5 8 0x12f020404013202]⟩,⟨2,0x9791b61e93a08504a2e1fbf0,0x2101001010011,[.raw 2 0x377ddf5 6 0x13702013202]⟩,⟨2,0x12f93006a443e7488744d11ac,0x110101012001,[.raw 2 0x35dddfd 10 0x1310201370134013206]⟩,⟨2,0x14b35f5c49bb1138e27e9981c,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1370132012c06012b02]⟩,⟨2,0xf5bb91bd0dfa5359e6ef5410,0x1010120101100,[.raw 2 0x1ddf75f 8 0x13202012f020404]⟩,⟨2,0x7282cc9d2ea0bd28881f902c,0x210110101100,[.raw 2 0x3dd775f 10 0x132012c012b06013702]⟩,⟨2,0xa277b2f8e7384cccef0cd4e4,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020136020404]⟩,⟨2,0xbfc4a6a066f50d5b04c70ee,0x110102011001,[.raw 2 0x35dfd7d 10 0x131020138012e012b06]⟩,⟨2,0x4f81ec1a8d219ef15596a50c,0x1001011200011,[.raw 2 0x1f75ff5 10 0x136020604012b020a04]⟩,⟨2,0x752462c96b3d7a5600d9404c,0x1001010110021,[.raw 2 0x1f775fd 8 0x136020404012d02]⟩,⟨2,0x17651cfc173065cf1c89c30c,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13602012a012901280127012614214620141a01af11]⟩,⟨2,0xe2c2aef42eaab3f8b71d9d28,0x1001010100021,[.raw 2 0x1f777fd 8 0x13602012d020404]⟩,⟨2,0x49e9478d5d96e5b91a7c6f4,0x1011012000111,[.raw 2 0x1d77fd5 10 0x138020131012e012b06]⟩,⟨2,0x99f361d308ce0a5e52ea3234,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13802012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5395.length) := [(0x1b7fd701bd3e4be487e5c51e00,10,47),(0x50f1a7f9c709a51c9ef246c0,13,22),(0x67d5867f4a78474da5749510,13,26),(0x4bed1c5571bcc5261e028e140,13,47),(0x1fedfcdfde3208ca303767090,13,48),(0xd4992a996ba6a6d552726c2c,13,50),(0x27cf8fcf7fa64b42a8519a958,13,54),(0xc71526cd098cab7d254b8f70,14,14),(0x12d8ccd38dda09d698162e8b0,14,26),(0x66e091530acd02c5a1e6519d8,14,36),(0x5eb122a84a1736bac48ef98c8,14,45),(0x4f6737764d13f0ae8bf696dc,14,56),(0x21a5d7e449e441753f205f678,16,24),(0x17e687330dfe484345613bd84,19,43),(0x106cc79f92b3116a298a7d38,20,24),(0x19365fe331a082e7e3cd85a68,20,52),(0x33098e25df85f942c34e531f8,22,24),(0x69c2eb3e43ec28cf0e2bbf808,22,36),(0x6d4bb25f2c01e3541ecf639c,22,46),(0x7d3457c5c4953684a908e278,22,47),(0x2fbca672fea754003daa177cc,22,56),(0x1acfa632ddf58cc81adbb0720,24,25),(0x26d0354e5819c7218975ba08,24,28),(0x1aa672918f6aa29c18a0ef248,24,29),(0x817f02732ff580f652452698,24,32),(0x1ae02e218137ba052dd7e2e4,24,39),(0x2a4ec6e55f8187ca0fd9cd18,24,40),(0x2ab7b5811fd8f7b1a2e7a98c,24,41),(0x224471b9eddaaa3ef2ae79a4c,24,45),(0x4780f6854c7dfe10d007e8a04,24,46),(0x1a94a293392c392bd267accb8,24,48),(0xb4ed17fc2a82598a545b5748,25,43),(0x1306217b9f620ca09d63c8860,25,55),(0x138a6a3687e74e6ddf8219480,26,55),(0x6b688fb3f53b4dd4e19a82618,29,36),(0x330e3eb8d5d01b8a366b309dc,29,45),(0x7c05338dbe016313feebec604,29,46),(0xe725cdc503310c9b06be4b28,29,47),(0x7ea5639d2de8ce30f9b66e22c,29,49),(0x2b963266d481907e2f95488d0,29,52),(0x65b0d11143cf4dda46562b43c,29,56),(0x5549640ee46a1f369cbf6b208,32,36),(0x5905d952423640aa363bbb30,32,47),(0x3869047b6ac3dad4ed5bc73ce,32,49),(0x3c2d5b6a7b38fab8e4ca134c0,32,51),(0x45317e3e3c0e616d3a64dbb10,32,54),(0x923163c1f5cb9a8a4dc57e8,33,40),(0x21317eb184ac0c8ba953f7560,33,47),(0x3c85a787ae0a974073a333778,33,48),(0x55b28ed1c258c43787c78bb7c,33,50),(0x371cc22fde4aacc2258906694,36,43),(0x610110e3ec5b277b6ab14beee,36,49),(0x933857c55fc126913ae539b7,38,49),(0x1d699524128d6646c98c1580,39,52),(0x3447557a9d8a5a06061893f2,40,56),(0x7597eba0bc7f13c2013e42,42,52),(0x9c3ad7f0937caeb07ff3b09f0,43,43),(0x62b3aa01eb7cb16fb5a016d4a,43,46),(0x18fb6c6df1ae53b14307e7166,43,53),(0x4aa50e807fc5f32e53d608f06,45,45),(0xa201fe4c44ca6677234949e06,47,56),(0xa80abb4704b9ceafeada2dd95,49,49),(0x3ff5697f018931a616e754,51,55),(0x1210dd8c42762f6ba196fd620,54,55),(0xc14f6b7839cf5a3ae2372092a,54,56),(0x80fa0d5606c5998fb6adcc4d8,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x102f6e2b37c26ecb0267368,![40,-23,-2,-15,1,-11,-3,32,-3,3,13,-8,24]),(0x7774b0d04d5cf13dc1b8cd08,![1,-1,-2,2,-1,4,-2,1,-2,-2,1,-1,-3]),(0x4adcf6d432e0edf7beccc40,![16,5,-21,-10,24,-5,-1,1,-12,22,-40,9,-15]),(0x4542f4da1769c4f68492208,![3,-29,3,-32,1,33,40,-17,-2,-4,-6,-22,-5]),(0x289dc886a29801a509fb0b8,![40,-9,-17,-4,3,12,-16,18,-23,-5,-3,4,-5])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5395 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5395

namespace W113Vega13.C00.N5396
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5396
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5396.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2cab0d3cc,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b02053805360a30052e0a2c0214060e020d1911]⟩,⟨2,0xe2699e24,0x1001010102110,[.raw 2 0x1f777d7 10 0x1370134013206013102]⟩,⟨2,0x20589b23a,0x110201000111,[.raw 2 0x35fdfd5 19 0x13502053805360a31052e06180214020d0f0f]⟩,⟨2,0x2b2ae556,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040136020604]⟩,⟨2,0xa1f114b2,0x1001210111000,[.raw 2 0x1f7757f 19 0x53805360a31052e06180214020d0f0f013502]⟩,⟨2,0xbb766fc2,0x110101011002,[.raw 2 0x35ddd7f 10 0x1310201370133013206]⟩,⟨2,0x23d0b3d0,0x1201001010011,[.raw 2 0x1f7ddf5 25 0x137020f38053405330f320531052c0220021b020f040e1415]⟩,⟨2,0x1214b22c,0x210110101100,[.raw 2 0x3dd775f 25 0xf38053405330f320531052c0220021b020f040e1415013702]⟩,⟨2,0x47f70f16,0x1211011000011,[.raw 2 0x1d75ff5 21 0x53805360a30052e0a2c0214060e020d1911012b02]⟩,⟨2,0x122e01d84,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13602012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5396.length) := [(0x901cf5ae4,2,22),(0xe3189fd48,2,53),(0x118e11914,2,54),(0x916458822,2,56),(0x44c35fb24,4,22),(0xd8e2982e,4,46),(0x2a5ae6c6a,4,54),(0x437306566,7,49),(0x4b532d9a8,10,24),(0x17498c20c,10,36),(0x437306566,10,46),(0x27b8859a0,10,47),(0x1f932e498,12,33),(0x9e1e6e5c,13,13),(0x15af7f0fc,13,14),(0x121a5ccc0,13,22),(0x2e367eb30,13,24),(0x567997fc,13,29),(0x48268d34c,13,45),(0x8b3260c8,13,46),(0x3e77d88c8,13,47),(0x2f2bb730e,13,48),(0x384694f2e,13,49),(0x23926049a,13,55),(0x1a343144,14,16),(0x64c80910,14,20),(0x40104b50,14,29),(0x8f42cf40,14,33),(0x3890e9354,14,45),(0x310881c5c,14,50),(0xd7d67aae,14,52),(0x387c63b46,14,56),(0xd7d67aae,15,50),(0x13013b2b8,20,45),(0x7bba6960,21,32),(0x772a33a8,22,24),(0x20c412e0,22,36),(0x4976c1e2,22,50),(0xa76e4298,24,29),(0x520fe01c,24,38),(0x214e2a4e,24,39),(0x935de9c,24,40),(0x10828b17c,24,45),(0x52931a9ec,24,46),(0x1afacf55c,24,48),(0x6b79b0a38,24,56),(0x45b9103c,25,29),(0xd7d67aae,25,46),(0x1b3cc4908,26,50),(0x10620970,26,52),(0x8dd10942,26,55),(0x2663fdafa,26,56),(0x125f73354,29,32),(0x94c1ab3a,29,46),(0xec73e3ac,32,32),(0x34c4e1c46,32,46),(0x238878504,32,49),(0x27f75db00,32,50),(0x6b49067c,32,51),(0x7bfb6795e,32,56),(0x45c7900bc,33,45),(0x1cb66cca,33,50),(0x890c2ec8,33,53),(0x4c6fbb09c,33,54),(0x3a9502eca,33,56),(0x295de28f2,36,49),(0x158ad18e,38,49),(0x1ad2419f,38,50),(0x13b906b86,45,45),(0x55723b96c,46,49),(0x21b9832b3,47,52),(0xd385b4b5,48,50),(0xc318a47dc,49,49),(0xa6aed2aeb,49,50),(0x33b8b86b9,49,56),(0x50ab61a1b,50,52),(0x861b481b,52,54),(0x861b481b,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5396 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5396

namespace W113Vega13.C00.N5399
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5399
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5399.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1ab3a6a0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x39beb8610,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2aec40e2b6,0x1001010100112,[.raw 2 0x1f777d7 8 0x133020c04013102]⟩,⟨2,0x31ad7e9942,0x1001010102110,[.raw 2 0x1f777d7 8 0x134020c04013102]⟩,⟨2,0xbc2215732c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5ec2ab0cf0,0x111021000011,[.raw 2 0x357dff5 8 0x12c020139020404]⟩,⟨2,0x4ed0f35f84,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x6fb9807f88,0x1000120101100,[.raw 2 0x1fdf75f 17 0x139020537052f0220021d021a040d0a0d]⟩,⟨2,0x1681cbe2ec,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013902]⟩,⟨2,0x1a07c3c8d0,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020133020c04]⟩,⟨2,0x53ad0c2510,0x110101012001,[.raw 2 0x35dddfd 8 0x131020134020c04]⟩,⟨2,0x387d87035c,0x1001010200111,[.raw 2 0x1f77fd5 14 0x133020c040131012e012b020a08]⟩,⟨2,0x1d0552454,0x1011010200111,[.raw 2 0x1d77fd5 12 0x1380222040131012e012b06]⟩,⟨2,0x42c5a437a0,0x110101011102,[.raw 2 0x35ddd5f 10 0x1380131012b06013602]⟩,⟨2,0x31e7b64ad0,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13602012a012901280127012614214620141a01af11]⟩,⟨2,0x1a8108404c,0x1001010110021,[.raw 2 0x1f775fd 8 0x136020404012d02]⟩,⟨2,0x57f8cc3d0,0x1001011200011,[.raw 2 0x1f75ff5 25 0x5390a360531052f0a2e02210219041502121913012b020a04]⟩,⟨2,0x378ec36dc,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020136020404]⟩,⟨2,0x1852224b1c,0x1011012000111,[.raw 2 0x1d77fd5 10 0x138020131012e012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5399.length) := [(0x4824a396eb4,3,13),(0x99969cd5a8,3,26),(0x4158981054,10,47),(0xa1fa962eecc,10,57),(0xc128525eec,12,13),(0x10b048240,12,17),(0xc2eb862adc,12,26),(0xd919434a70,13,14),(0x7da082bb58,13,26),(0x6224aff2d6,13,52),(0xec465d6a8,14,14),(0x5a3b94fea0,14,33),(0x104fbc4e7e8,14,35),(0x1574553b748,14,45),(0x85824120,14,48),(0x2426a970f50,14,57),(0x46a1991848,15,45),(0x85824120,15,52),(0x381fa31c70,16,43),(0xa2cd5eb7d0,17,29),(0x11e0bfce70,17,35),(0x473b4a8d0,18,24),(0x3de3a39548,18,32),(0x8007f849f0,20,24),(0x1c03421430,20,43),(0x13da0d6b30,22,22),(0x12c1321fb0,22,26),(0x4f7299c0f8,22,33),(0xd4196cd8cc,22,45),(0x8720b4871c,22,52),(0xcc5204049c,22,57),(0x5ee7c72350,24,33),(0xc4c461b7a8,24,43),(0x8cd013f7c4,24,45),(0x24528d1571c,24,46),(0x161ab872f2c,24,48),(0xaee1b88072,24,49),(0x164e76f703c,24,52),(0xc798aeec4,24,54),(0x2449b7ace20,24,57),(0x4231ab1370,25,29),(0x36fb7fa620,25,35),(0x1e2ec2bff04,26,43),(0x1baf8d0836,26,48),(0x193de72608c,26,54),(0x27d81fcd10,29,29),(0x2da6e75600,29,32),(0x40538ee210,29,33),(0x51e5f1dc90,29,46),(0xaa67ced2a6,29,49),(0x1980c714dc8,29,52),(0xbb336224a8,32,32),(0xa4b47d5eac,32,51),(0x1a17b824d6c,32,54),(0x16a8441e480,32,57),(0x246800f94c,33,47),(0x2d5860e084,33,48),(0x137ea94203c,33,49),(0xfca8167970,33,57),(0x3a36877ed4,35,38),(0x19f67be71d,38,49),(0x10d1bbcca4,39,43),(0x164d2260ca,40,49),(0x6a066b0c0,40,56),(0x13a4489528,42,56),(0x4794b83770,43,46),(0x3378657ef52,43,57),(0x3955da5690a,45,45),(0xc005c56e3d,49,49),(0x21aaa600d62,54,56),(0x14dc5a2d0,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5399 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5399

namespace W113Vega13.C00.N5400
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5400.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xec2fde4f7637d2b066,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xcaf0c1a6e7b11c7c66,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b020539053605321e311e2e01290a160c153c11]⟩,⟨2,0x861f87a260e3ae2eba,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020133020c04]⟩,⟨2,0x3c31bf6200daf89d98,0x1001010102110,[.raw 2 0x1f777d7 8 0x134020c04013102]⟩,⟨2,0x149acbce67a1fce06e,0x110101010021,[.raw 2 0x35dddfd 10 0x1390224040134020c04]⟩,⟨2,0x6a8e56035139b6d0c4,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xa902c8c3cb39f5d98e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x105ee672b491076855a,0x110101012001,[.raw 2 0x35dddfd 8 0x131020134020c04]⟩,⟨2,0x48a7849ee41ae39958,0x1001010100112,[.raw 2 0x1f777d7 8 0x133020c04013102]⟩,⟨2,0x3d32ebc99bcd01015e,0x20110101100,[.raw 2 0x3fd775f 8 0x137020139020c04]⟩,⟨2,0x52c4e9339a0e332100,0x1001010101120,[.raw 2 0x1f7775f 10 0x134020c040139022404]⟩,⟨2,0x141ee5474901e2c798,0x1011011200011,[.raw 2 0x1d75ff5 21 0x539053605321e311e2e01290a160c153c11012b02]⟩,⟨2,0x2bfd149e5fda813c02,0x1001010110021,[.raw 2 0x1f775fd 8 0x136020404012d02]⟩,⟨2,0xa35ffb29579e00cefe,0x10120101100,[.raw 2 0x3ddf75f 19 0x137020a2f052b022102190218040d140c0f0f]⟩,⟨2,0x5cb960e50444677ed2,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020136020404]⟩,⟨2,0x451d05972bab3136da,0x1001011200011,[.raw 2 0x1f75ff5 12 0x13602060401390132012b06]⟩,⟨2,0xbbabfd99b6481d66ba,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13602012a012901280127012614214620141a01af11]⟩,⟨2,0x1a154be5bc08488b98,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13802012b02]⟩,⟨2,0x176ff832d4d3a9a81a,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013802]⟩,⟨2,0x9677aab1483ae43a4,0x1101001210011,[.raw 2 0x177ddf5 25 0xa390536052f052b142302210219041302111e0c1915013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5400.length) := [(0x11051d985cc63d5e700,12,14),(0x2682156eb5abbb9528,13,24),(0xa05bad9fbefb096b10,13,26),(0xab96af98961711b5ba,13,47),(0x1663e765722915c50fe,13,48),(0x2ad08489feb103b6ba4,13,54),(0x29321c5f3120bf8c18,13,56),(0x9d902b1fcd4efbf324,14,14),(0x78f9e3b55f8c90b1f8,14,16),(0x6542453af89e0c7924,14,33),(0x14b54626aa022d09514,14,36),(0xfe19a886ee2bb199e4,14,45),(0x1f3782489049e77f16,14,56),(0x1560d11eb702ab43a06,15,47),(0xda90fe442411ca382c,16,24),(0x343d7ec0fa926245ce,17,43),(0x15fc6ed6a2b5ad3e74e,20,45),(0xb74b5ab561b0d48818,22,24),(0x28ae89a83dd19385f4,22,31),(0x627cd778493f0b04b6,22,46),(0xd293fbe28d71000e94,22,47),(0x842020ebab1e9b6908,22,50),(0x47a78e73fc9e59928c,22,56),(0x1a697331d5a62b7f7e,23,55),(0xd9ed2ebef1a159d358,24,25),(0x821db7f5dcdb03d73c,24,29),(0x2fe736ad3f6481b9fa,24,39),(0x11b924602f61f430b2,24,40),(0x1729efc0410db66b50,24,41),(0x54aa0fb435f5b87b1a,24,46),(0xbac9f826ea7e161874,24,52),(0x3c9b22dad643528cdc,24,54),(0x25c66cd6ddb616b5f0c,24,57),(0x1fac56d9226ef3dcb0,25,29),(0x1338ccc5dcec13c642,25,51),(0x29615c9a8c96735ace,25,54),(0x115c608a33f5399db6,25,57),(0x508a805299e7f2272a,26,47),(0x211739f2fb7f620a108,26,54),(0xd552c279020d954afc,28,36),(0x22455cc13f8d5aa5f44,29,36),(0x1e3f44e48acf83703aa,29,45),(0x3aa95d57e5c13ea01e4,29,46),(0xd0ff9ebad534dd1f92,29,47),(0x39998d5c6da2c020264,29,49),(0x2f9bd8f7ce155932dc4,29,56),(0x963ee2bf61cc0ea3a8,31,55),(0x1293ddd1d4739807f18,31,56),(0x14d203434d1d23ee24,32,36),(0x270a4cad9e2a6873bc,32,43),(0x1c1ec916353d9f35ef4,32,54),(0x1b85bfab0384823aa,33,40),(0x2d71b98ac51019ddd0c,33,48),(0x3f65a5d1575f657516,33,49),(0x1bdcef989561a7e78a,33,54),(0x37a011a3156711fba30,36,57),(0x14773ad527bdfdfa40,38,45),(0x434127c116dd8134a0,38,49),(0x1d83e711e85a32d81a,39,45),(0x35e39ec05cf6bae86a,40,49),(0x115aa40cd53762bea1,40,55),(0x24b826cfcb98003f89,40,56),(0x209f38c82a0d45755,42,45),(0x5f5afd23fee1ab9d30c,43,43),(0x171c67202e722765eaf,46,57),(0xa92a0daaa787cc99a4d,47,57),(0x2fa4945278003f4e2b,50,52),(0x7c0f7d827d57ed6e98a,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xf6fc59fdbd53738a28,![0,3,-1,3,0,-3,-4,2,0,0,1,2,1]),(0xabc921844946f690,![40,3,2,-19,-30,-33,26,33,-30,27,40,-11,-16]),(0x7af3233d49ab7205b0,![3,0,-2,-1,4,-2,1,-1,-2,4,-4,1,3])]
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
theorem conclusion : AffineWireTree.Solves t5400 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5400

namespace W113Vega13.C00.N5401
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5401
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5401.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6c03c2,0x110201000111,[.raw 2 0x35fdfd5 19 0x13502053805360a31052e06180214020d0f0f]⟩,⟨2,0x98803c,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b02053805360a30052e0a2c0214060e020d1911]⟩,⟨2,0x1eddd6,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020133020c04]⟩,⟨2,0x1e3aca,0x1001210111000,[.raw 2 0x1f7757f 19 0x53805360a31052e06180214020d0f0f013502]⟩,⟨2,0x37d9bc,0x110101012001,[.raw 2 0x35dddfd 8 0x131020134020c04]⟩,⟨2,0xbe0aa,0x1001010102110,[.raw 2 0x1f777d7 8 0x134020c04013102]⟩,⟨2,0x36fc68,0x10120101100,[.raw 2 0x3ddf75f 19 0x137020a2f052b022102190218040d140c0f0f]⟩,⟨2,0x1aad4c,0x1211011000011,[.raw 2 0x1d75ff5 21 0x53805360a30052e0a2c0214060e020d1911012b02]⟩,⟨2,0xcc696,0x10120111100,[.raw 2 0x3ddf55f 10 0x137020404012f020c04]⟩,⟨2,0x38d7e,0x1011010200111,[.raw 2 0x1d77fd5 14 0x133020c020a060131012e012b06]⟩,⟨2,0x178b62,0x1001010100021,[.raw 2 0x1f777fd 8 0x13602012d020404]⟩,⟨2,0x4c92ee,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13602012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5401.length) := [(0x707768,6,29),(0x335fe14,10,24),(0x107d40a,10,47),(0x9526d0,12,26),(0x2d4704,12,33),(0x12d874,13,13),(0x60f9a0,13,14),(0x498e3c,13,24),(0x38473a,13,45),(0x87901a,13,46),(0x991d44,13,47),(0x1dff1d2,13,48),(0x4cdb64,13,49),(0x11faf76,13,52),(0x20033c,14,14),(0xfe77c,14,15),(0x6ba6c,14,16),(0x93e108,14,22),(0x16a1e8,14,29),(0x281928,14,33),(0x78a23a,14,45),(0xd9eea,14,52),(0xd68b70,14,56),(0xa4a344,15,45),(0x434a90,18,32),(0x2a34b0,20,45),(0xbe744,20,52),(0x2dd598,22,24),(0x371e8c,22,33),(0x9d3104,22,36),(0x4c734a,22,45),(0x205f8,22,47),(0x488d70,22,55),(0x20300,23,32),(0x10f23e,24,38),(0xdd94e,24,39),(0x236ec,24,40),(0xbbf9e0,24,46),(0x256d72,24,48),(0x1191828,24,56),(0x1edc50,25,29),(0x54e3a4,25,35),(0xbe744,25,48),(0xef9fc,25,49),(0x1f7034,26,26),(0x36c9fa,26,54),(0x156a530,26,56),(0x1d9944,29,33),(0x684304,29,45),(0xfe876,29,49),(0x6ca7a,31,45),(0x1b3dd4,32,36),(0xec78b8,32,46),(0x1e1b9e,32,49),(0xca8906,32,53),(0x9a9b7e,32,55),(0x1a38224,32,56),(0x232e4,33,33),(0x5cafbc,33,45),(0x1c68da,33,48),(0xa16cce,33,54),(0x3ddd80,33,56),(0xb5e28,38,49),(0x10c117d,45,45),(0x111318,45,55),(0xf9188e,46,49),(0x1dc22a,48,56),(0x2b45b2a,49,49),(0x1356bea,49,50),(0x3fcf73,49,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5401 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5401

namespace W113Vega13.C00.N5402
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5402
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5402.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x584b189ce48,0x1001010100112,[.raw 2 0x1f777d7 8 0x133020c04013102]⟩,⟨2,0x721d76af06c,0x1001010102110,[.raw 2 0x1f777d7 8 0x134020c04013102]⟩,⟨2,0x184e5f2adbe,0x110101211000,[.raw 2 0x35ddd7f 21 0x5350f310a2e0a220620021d0210140f0133020c04]⟩,⟨2,0xb2e8b4c56ee,0x110101011002,[.raw 2 0x35ddd7f 8 0x131020133020c04]⟩,⟨2,0x23e490fedd8,0x110101012001,[.raw 2 0x35dddfd 8 0x131020134020c04]⟩,⟨2,0x13711e5d135c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xbc1af1c13d2,0x1001020111000,[.raw 2 0x1f7f57f 19 0x13502053314240220021f021b020e020d0f0f]⟩,⟨2,0x6b3a9bd48dc,0x110101002111,[.raw 2 0x35ddfd5 10 0x1330130012d06013502]⟩,⟨2,0x79ac9e9fc5e,0x1010120101100,[.raw 2 0x1ddf75f 8 0x13202012f020404]⟩,⟨2,0x3ece32fe2e,0x1011010200111,[.raw 2 0x1d77fd5 14 0x133020c020a060131012e012b06]⟩,⟨2,0x27004b1966,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1350224020206012c02]⟩,⟨2,0x7fdbd6e46f0,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201350224020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5402.length) := [(0x242e5a625f0,2,18),(0x972a39aafd5c,2,34),(0x6b06e683f934,2,46),(0xf99d309ec6a,10,47),(0x2baa456ce59c,12,13),(0x221093a6f8e0,12,14),(0xb7475a63138,12,24),(0x316e935edf98,12,25),(0x3e5b043f350c,12,26),(0xea182649ed4,12,33),(0x2102f246db18,13,45),(0x20441c6c5e96,13,47),(0xf942606270e,13,48),(0xaa2a91b5a08,14,18),(0xc0630518148,14,22),(0xbaaa9ea0b28,14,45),(0x12f63bf4bb2e,14,47),(0x50f89ee97b8,14,51),(0x18e044c46b92,15,45),(0x34be3dfa4c6,15,47),(0x36ebfc47a08,17,29),(0x444df03a9c9c,17,36),(0x3745131b5dc,17,46),(0x191fbadd55c,18,29),(0x14b7f0d63254,18,32),(0x1057b9270ee0,18,36),(0x6c035115aa2,18,43),(0x3c05d1960a6,21,51),(0xc6cd0b8cdb0,22,33),(0x34389dfc1b74,22,36),(0x697c7bf498c,22,43),(0x76dbc7ae74e,22,47),(0x5a9cdce8c64,22,53),(0x98da1861690,23,29),(0xa6834965a8c,24,29),(0x4bfb246eaecc,24,34),(0x6a5a2507ee,24,39),(0xb2d3600a834,24,45),(0x14abd74be2f8,24,46),(0xb9a5b306f32,24,47),(0x1f54749384a0,24,50),(0xbd80f06cbe,24,53),(0x2ae77c5eea0,25,51),(0x1c2f640d8bc,26,29),(0x19859e770c4e,26,43),(0x1fe137990b6e,26,53),(0x106ae435ac6e,29,45),(0x135e8337cf0e,29,46),(0x5c5086b0166,29,52),(0x1de840bf0fea,29,53),(0xaac23829464,32,36),(0x174c932944,32,42),(0xe05d70bcfa8,32,46),(0xe783b024646,32,50),(0xd37f0d45ff0,32,51),(0x2a0db8df3fdc,33,34),(0x1955e822b968,33,36),(0xdbe0eac093e,33,45),(0xf2200a2243a,33,47),(0x98f08dbcc5c,33,53),(0x228b2bf11a98,34,49),(0x2650f76398cc,35,36),(0x461d333b0e48,35,43),(0x66ece48e7d20,35,51),(0xe5ca3f677bc8,36,49),(0x46743889bd20,36,52),(0x8d314b39df,42,51),(0x2f19cfe1f5c4,43,53),(0x2512590c0aa9,44,49),(0x391de5585863,45,45),(0x656c7bad7c1,45,50),(0x2db52408514f,46,51),(0x2d7f3f472f2a,47,50),(0x41ba29c6fc3a,48,53),(0x3c13b0a781ef,49,49),(0xe948169f3b0,49,50),(0x4a8a802fa62a,50,50),(0x746d4c146166,53,53)]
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
theorem conclusion : AffineWireTree.Solves t5402 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5402

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve5402 : AffineWireTree.Solves t5402 goal := N5402.conclusion
theorem solve5401 : AffineWireTree.Solves t5401 goal := N5401.conclusion
theorem solve5400 : AffineWireTree.Solves t5400 goal := N5400.conclusion
theorem solve5399 : AffineWireTree.Solves t5399 goal := N5399.conclusion
theorem solve5398 : AffineWireTree.Solves t5398 goal := AffineWireTree.combine t5398 l5398 goal solve5399 solve5400
theorem solve5397 : AffineWireTree.Solves t5397 goal := AffineWireTree.combine t5397 l5397 goal solve5398 solve5401
theorem solve5396 : AffineWireTree.Solves t5396 goal := N5396.conclusion
theorem solve5395 : AffineWireTree.Solves t5395 goal := N5395.conclusion
theorem solve5394 : AffineWireTree.Solves t5394 goal := AffineWireTree.combine t5394 l5394 goal solve5395 solve5396
theorem solve5393 : AffineWireTree.Solves t5393 goal := AffineWireTree.combine t5393 l5393 goal solve5394 solve5397
theorem solve5392 : AffineWireTree.Solves t5392 goal := N5392.conclusion
theorem solve5391 : AffineWireTree.Solves t5391 goal := AffineWireTree.combine t5391 l5391 goal solve5392 solve5393
theorem solve5390 : AffineWireTree.Solves t5390 goal := AffineWireTree.combine t5390 l5390 goal solve5391 solve5402
theorem solve5389 : AffineWireTree.Solves t5389 goal := N5389.conclusion
theorem solve5388 : AffineWireTree.Solves t5388 goal := N5388.conclusion
theorem solve5387 : AffineWireTree.Solves t5387 goal := AffineWireTree.combine t5387 l5387 goal solve5388 solve5389
theorem solve5386 : AffineWireTree.Solves t5386 goal := N5386.conclusion
theorem solve5385 : AffineWireTree.Solves t5385 goal := AffineWireTree.combine t5385 l5385 goal solve5386 solve5387
theorem solve5384 : AffineWireTree.Solves t5384 goal := N5384.conclusion
theorem solve5383 : AffineWireTree.Solves t5383 goal := N5383.conclusion
theorem solve5382 : AffineWireTree.Solves t5382 goal := N5382.conclusion
theorem solve5381 : AffineWireTree.Solves t5381 goal := AffineWireTree.combine t5381 l5381 goal solve5382 solve5383
theorem solve5380 : AffineWireTree.Solves t5380 goal := AffineWireTree.combine t5380 l5380 goal solve5381 solve5384
theorem solve5379 : AffineWireTree.Solves t5379 goal := N5379.conclusion
theorem solve5378 : AffineWireTree.Solves t5378 goal := AffineWireTree.combine t5378 l5378 goal solve5379 solve5380
theorem solve5377 : AffineWireTree.Solves t5377 goal := AffineWireTree.combine t5377 l5377 goal solve5378 solve5385
theorem solve5376 : AffineWireTree.Solves t5376 goal := AffineWireTree.combine t5376 l5376 goal solve5377 solve5390
theorem solve5375 : AffineWireTree.Solves t5375 goal := N5375.conclusion
theorem solve5374 : AffineWireTree.Solves t5374 goal := N5374.conclusion
theorem solve5373 : AffineWireTree.Solves t5373 goal := AffineWireTree.combine t5373 l5373 goal solve5374 solve5375
theorem solve5372 : AffineWireTree.Solves t5372 goal := N5372.conclusion
theorem solve5371 : AffineWireTree.Solves t5371 goal := AffineWireTree.combine t5371 l5371 goal solve5372 solve5373
theorem solve5370 : AffineWireTree.Solves t5370 goal := N5370.conclusion
theorem solve5369 : AffineWireTree.Solves t5369 goal := AffineWireTree.combine t5369 l5369 goal solve5370 solve5371
theorem solve5368 : AffineWireTree.Solves t5368 goal := N5368.conclusion
theorem solve5367 : AffineWireTree.Solves t5367 goal := N5367.conclusion
theorem solve5366 : AffineWireTree.Solves t5366 goal := AffineWireTree.combine t5366 l5366 goal solve5367 solve5368
theorem solve5365 : AffineWireTree.Solves t5365 goal := N5365.conclusion
theorem solve5364 : AffineWireTree.Solves t5364 goal := AffineWireTree.combine t5364 l5364 goal solve5365 solve5366
theorem solve5363 : AffineWireTree.Solves t5363 goal := N5363.conclusion
theorem solve5362 : AffineWireTree.Solves t5362 goal := AffineWireTree.combine t5362 l5362 goal solve5363 solve5364
theorem solve5361 : AffineWireTree.Solves t5361 goal := AffineWireTree.combine t5361 l5361 goal solve5362 solve5369
theorem solve5360 : AffineWireTree.Solves t5360 goal := N5360.conclusion
theorem solve5359 : AffineWireTree.Solves t5359 goal := N5359.conclusion
theorem solve5358 : AffineWireTree.Solves t5358 goal := AffineWireTree.combine t5358 l5358 goal solve5359 solve5360
theorem solve5357 : AffineWireTree.Solves t5357 goal := N5357.conclusion
theorem solve5356 : AffineWireTree.Solves t5356 goal := N5356.conclusion
theorem solve5355 : AffineWireTree.Solves t5355 goal := N5355.conclusion
theorem solve5354 : AffineWireTree.Solves t5354 goal := AffineWireTree.combine t5354 l5354 goal solve5355 solve5356
theorem solve5353 : AffineWireTree.Solves t5353 goal := AffineWireTree.combine t5353 l5353 goal solve5354 solve5357
theorem solve5352 : AffineWireTree.Solves t5352 goal := AffineWireTree.combine t5352 l5352 goal solve5353 solve5358
theorem solve5351 : AffineWireTree.Solves t5351 goal := AffineWireTree.combine t5351 l5351 goal solve5352 solve5361
theorem solve5350 : AffineWireTree.Solves t5350 goal := AffineWireTree.combine t5350 l5350 goal solve5351 solve5376
theorem solve5349 : AffineWireTree.Solves t5349 goal := N5349.conclusion
theorem solve5348 : AffineWireTree.Solves t5348 goal := N5348.conclusion
theorem solve5347 : AffineWireTree.Solves t5347 goal := AffineWireTree.combine t5347 l5347 goal solve5348 solve5349
theorem solve5346 : AffineWireTree.Solves t5346 goal := N5346.conclusion
theorem solve5345 : AffineWireTree.Solves t5345 goal := AffineWireTree.combine t5345 l5345 goal solve5346 solve5347
theorem solve5344 : AffineWireTree.Solves t5344 goal := N5344.conclusion
theorem solve5343 : AffineWireTree.Solves t5343 goal := N5343.conclusion
theorem solve5342 : AffineWireTree.Solves t5342 goal := AffineWireTree.combine t5342 l5342 goal solve5343 solve5344
theorem solve5341 : AffineWireTree.Solves t5341 goal := N5341.conclusion
theorem solve5340 : AffineWireTree.Solves t5340 goal := AffineWireTree.combine t5340 l5340 goal solve5341 solve5342
theorem solve5339 : AffineWireTree.Solves t5339 goal := N5339.conclusion
theorem solve5338 : AffineWireTree.Solves t5338 goal := N5338.conclusion
theorem solve5337 : AffineWireTree.Solves t5337 goal := N5337.conclusion
theorem solve5336 : AffineWireTree.Solves t5336 goal := AffineWireTree.combine t5336 l5336 goal solve5337 solve5338
theorem solve5335 : AffineWireTree.Solves t5335 goal := AffineWireTree.combine t5335 l5335 goal solve5336 solve5339
theorem solve5334 : AffineWireTree.Solves t5334 goal := AffineWireTree.combine t5334 l5334 goal solve5335 solve5340
theorem solve5333 : AffineWireTree.Solves t5333 goal := N5333.conclusion
theorem solve5332 : AffineWireTree.Solves t5332 goal := N5332.conclusion
theorem solve5331 : AffineWireTree.Solves t5331 goal := N5331.conclusion
theorem solve5330 : AffineWireTree.Solves t5330 goal := N5330.conclusion
theorem solve5329 : AffineWireTree.Solves t5329 goal := N5329.conclusion
theorem solve5328 : AffineWireTree.Solves t5328 goal := AffineWireTree.combine t5328 l5328 goal solve5329 solve5330
theorem solve5327 : AffineWireTree.Solves t5327 goal := N5327.conclusion
theorem solve5326 : AffineWireTree.Solves t5326 goal := AffineWireTree.combine t5326 l5326 goal solve5327 solve5328
theorem solve5325 : AffineWireTree.Solves t5325 goal := AffineWireTree.combine t5325 l5325 goal solve5326 solve5331
theorem solve5324 : AffineWireTree.Solves t5324 goal := N5324.conclusion
theorem solve5323 : AffineWireTree.Solves t5323 goal := N5323.conclusion
theorem solve5322 : AffineWireTree.Solves t5322 goal := N5322.conclusion
theorem solve5321 : AffineWireTree.Solves t5321 goal := AffineWireTree.combine t5321 l5321 goal solve5322 solve5323
theorem solve5320 : AffineWireTree.Solves t5320 goal := AffineWireTree.combine t5320 l5320 goal solve5321 solve5324
theorem solve5319 : AffineWireTree.Solves t5319 goal := N5319.conclusion
theorem solve5318 : AffineWireTree.Solves t5318 goal := AffineWireTree.combine t5318 l5318 goal solve5319 solve5320
theorem solve5317 : AffineWireTree.Solves t5317 goal := AffineWireTree.combine t5317 l5317 goal solve5318 solve5325
theorem solve5316 : AffineWireTree.Solves t5316 goal := AffineWireTree.combine t5316 l5316 goal solve5317 solve5332
theorem solve5315 : AffineWireTree.Solves t5315 goal := AffineWireTree.combine t5315 l5315 goal solve5316 solve5333
theorem solve5314 : AffineWireTree.Solves t5314 goal := N5314.conclusion
theorem solve5313 : AffineWireTree.Solves t5313 goal := AffineWireTree.combine t5313 l5313 goal solve5314 solve5315
theorem solve5312 : AffineWireTree.Solves t5312 goal := AffineWireTree.combine t5312 l5312 goal solve5313 solve5334
theorem solve5311 : AffineWireTree.Solves t5311 goal := N5311.conclusion
theorem solve5310 : AffineWireTree.Solves t5310 goal := N5310.conclusion
theorem solve5309 : AffineWireTree.Solves t5309 goal := N5309.conclusion
theorem solve5308 : AffineWireTree.Solves t5308 goal := AffineWireTree.combine t5308 l5308 goal solve5309 solve5310
theorem solve5307 : AffineWireTree.Solves t5307 goal := AffineWireTree.combine t5307 l5307 goal solve5308 solve5311
theorem solve5306 : AffineWireTree.Solves t5306 goal := AffineWireTree.combine t5306 l5306 goal solve5307 solve5312
theorem solve5305 : AffineWireTree.Solves t5305 goal := AffineWireTree.combine t5305 l5305 goal solve5306 solve5345
theorem solve5304 : AffineWireTree.Solves t5304 goal := AffineWireTree.combine t5304 l5304 goal solve5305 solve5350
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
    have v3090 : Valid t3090 x := by
      refine push_valid 38 t3089 ⟨l3089, false⟩ x v3089 ?_
      change 0 ≤ evalLinear l3089 x
      rw [e3089]
      exact hpos 3406 (by decide)
    have e3090 : evalLinear l3090 x = signedMass w 3357 := eval_mask w 3357 l3090 (by decide +kernel)
    have v4450 : Valid t4450 x := by
      refine push_valid 38 t3090 ⟨negLinear l3090, true⟩ x v3090 ?_
      change 0 < evalLinear (negLinear l3090) x
      rw [evalLinear_neg, e3090]
      exact neg_pos.mpr (hneg 3357 (by decide))
    have e4450 : evalLinear l4450 x = signedMass w 5436 := eval_mask w 5436 l4450 (by decide +kernel)
    have v5302 : Valid t5302 x := by
      refine push_valid 38 t4450 ⟨negLinear l4450, true⟩ x v4450 ?_
      change 0 < evalLinear (negLinear l4450) x
      rw [evalLinear_neg, e4450]
      exact neg_pos.mpr (hneg 5436 (by decide))
    have e5302 : evalLinear l5302 x = signedMass w 7513 := eval_mask w 7513 l5302 (by decide +kernel)
    have v5303 : Valid t5303 x := by
      refine push_valid 38 t5302 ⟨l5302, false⟩ x v5302 ?_
      change 0 ≤ evalLinear l5302 x
      rw [e5302]
      exact hpos 7513 (by decide)
    have e5303 : evalLinear l5303 x = signedMass w 3417 := eval_mask w 3417 l5303 (by decide +kernel)
    have v5304 : Valid t5304 x := by
      refine push_valid 38 t5303 ⟨l5303, false⟩ x v5303 ?_
      change 0 ≤ evalLinear l5303 x
      rw [e5303]
      exact hpos 3417 (by decide)
    exact solve5304 x (fun j => hw.nonneg _) (weights_mass w hw) v5304
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
