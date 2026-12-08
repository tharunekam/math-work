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
def t5403 := AffineClosure.negative t5303 l5303
def l5403 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t5404 := AffineClosure.positive t5403 l5403
def l5404 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5405 := AffineClosure.positive t5404 l5404
def l5405 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t5406 := AffineClosure.positive t5405 l5405
def l5406 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,1,1,-1]
def t5407 := AffineClosure.positive t5406 l5406
def t5408 := AffineClosure.negative t5406 l5406
def t5409 := AffineClosure.negative t5405 l5405
def t5410 := AffineClosure.negative t5404 l5404
def l5410 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t5411 := AffineClosure.positive t5410 l5410
def l5411 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t5412 := AffineClosure.positive t5411 l5411
def l5412 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5413 := AffineClosure.positive t5412 l5412
def t5414 := AffineClosure.negative t5412 l5412
def l5414 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5415 := AffineClosure.positive t5414 l5414
def l5415 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t5416 := AffineClosure.positive t5415 l5415
def t5417 := AffineClosure.negative t5415 l5415
def t5418 := AffineClosure.negative t5414 l5414
def t5419 := AffineClosure.negative t5411 l5411
def l5419 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5420 := AffineClosure.positive t5419 l5419
def t5421 := AffineClosure.negative t5419 l5419
def l5421 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5422 := AffineClosure.positive t5421 l5421
def l5422 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t5423 := AffineClosure.positive t5422 l5422
def t5424 := AffineClosure.negative t5422 l5422
def t5425 := AffineClosure.negative t5421 l5421
def t5426 := AffineClosure.negative t5410 l5410
def l5426 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5427 := AffineClosure.positive t5426 l5426
def l5427 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5428 := AffineClosure.positive t5427 l5427
def t5429 := AffineClosure.negative t5427 l5427
def t5430 := AffineClosure.negative t5426 l5426
def l5430 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5431 := AffineClosure.positive t5430 l5430
def t5432 := AffineClosure.negative t5430 l5430
def t5433 := AffineClosure.negative t5403 l5403
def l5433 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5434 := AffineClosure.positive t5433 l5433
def l5434 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t5435 := AffineClosure.positive t5434 l5434
def l5435 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t5436 := AffineClosure.positive t5435 l5435
def l5436 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5437 := AffineClosure.positive t5436 l5436
def t5438 := AffineClosure.negative t5436 l5436
def l5438 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5439 := AffineClosure.positive t5438 l5438
def t5440 := AffineClosure.negative t5438 l5438
def l5440 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t5441 := AffineClosure.positive t5440 l5440
def t5442 := AffineClosure.negative t5440 l5440
def t5443 := AffineClosure.negative t5435 l5435
def l5443 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t5444 := AffineClosure.positive t5443 l5443
def t5445 := AffineClosure.negative t5443 l5443
def l5445 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5446 := AffineClosure.positive t5445 l5445
def t5447 := AffineClosure.negative t5445 l5445
def l5447 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5448 := AffineClosure.positive t5447 l5447
def l5448 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5449 := AffineClosure.positive t5448 l5448
def t5450 := AffineClosure.negative t5448 l5448
def t5451 := AffineClosure.negative t5447 l5447
def t5452 := AffineClosure.negative t5434 l5434
def l5452 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5453 := AffineClosure.positive t5452 l5452
def l5453 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5454 := AffineClosure.positive t5453 l5453
def t5455 := AffineClosure.negative t5453 l5453
def t5456 := AffineClosure.negative t5452 l5452
def l5456 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5457 := AffineClosure.positive t5456 l5456
def t5458 := AffineClosure.negative t5456 l5456
def l5458 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t5459 := AffineClosure.positive t5458 l5458
def t5460 := AffineClosure.negative t5458 l5458
def l5460 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t5461 := AffineClosure.positive t5460 l5460
def l5461 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5462 := AffineClosure.positive t5461 l5461
def t5463 := AffineClosure.negative t5461 l5461
def t5464 := AffineClosure.negative t5460 l5460
def t5465 := AffineClosure.negative t5433 l5433
def l5465 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t5466 := AffineClosure.positive t5465 l5465
def l5466 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t5467 := AffineClosure.positive t5466 l5466
def t5468 := AffineClosure.negative t5466 l5466
def t5469 := AffineClosure.negative t5465 l5465
def l5469 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t5470 := AffineClosure.positive t5469 l5469
def l5470 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t5471 := AffineClosure.positive t5470 l5470
def t5472 := AffineClosure.negative t5470 l5470
def t5473 := AffineClosure.negative t5469 l5469
def l5473 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,1,-1,1]
def t5474 := AffineClosure.positive t5473 l5473
def l5474 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5475 := AffineClosure.positive t5474 l5474
def l5475 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t5476 := AffineClosure.positive t5475 l5475
def t5477 := AffineClosure.negative t5475 l5475
def t5478 := AffineClosure.negative t5474 l5474
def t5479 := AffineClosure.negative t5473 l5473
def l5479 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5480 := AffineClosure.positive t5479 l5479
def l5480 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t5481 := AffineClosure.positive t5480 l5480
def l5481 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,-1,1,-1,1,-1]
def t5482 := AffineClosure.positive t5481 l5481
def l5482 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,1,-1,1]
def t5483 := AffineClosure.positive t5482 l5482
def t5484 := AffineClosure.negative t5482 l5482
def l5484 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t5485 := AffineClosure.positive t5484 l5484
def t5486 := AffineClosure.negative t5484 l5484
def t5487 := AffineClosure.negative t5481 l5481
def l5487 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,1,-1,1]
def t5488 := AffineClosure.positive t5487 l5487
def t5489 := AffineClosure.negative t5487 l5487
def l5489 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5490 := AffineClosure.positive t5489 l5489
def t5491 := AffineClosure.negative t5489 l5489
def t5492 := AffineClosure.negative t5480 l5480
def t5493 := AffineClosure.negative t5479 l5479
def l5493 : Linear 13 := ![1,-1,1,1,1,-1,1,1,1,-1,1,1,-1]
def t5494 := AffineClosure.positive t5493 l5493
def l5494 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t5495 := AffineClosure.positive t5494 l5494
def t5496 := AffineClosure.negative t5494 l5494
def l5496 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t5497 := AffineClosure.positive t5496 l5496
def t5498 := AffineClosure.negative t5496 l5496
def t5499 := AffineClosure.negative t5493 l5493
end W113Vega13.C00

namespace W113Vega13.C00.N5407
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5407
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5407.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x10379ae1,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1310205320530052f1e24142302210220061c0a001913]⟩,⟨2,0x199052,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201310130012c06]⟩,⟨2,0x63c9b94,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b020f3505320a30192e0a2c28241423021d02190a1606152d17]⟩,⟨2,0x24fbe38,0x112101011001,[.raw 2 0x35ddd7d 8 0x135020304013102]⟩,⟨2,0xa6533ce,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1310130012b06012c02]⟩,⟨2,0xf09717e,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020004013102]⟩,⟨2,0x19280f2,0x110101011200,[.raw 2 0x35ddd7f 8 0x133020131020004]⟩,⟨2,0x40bd5c4,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1310130012c06012b02]⟩,⟨2,0x26bc898,0x112101010001,[.raw 2 0x35dddfd 8 0x135020131020304]⟩,⟨2,0x1448069,0x101021000011,[.raw 2 0x377dff5 10 0x12f0201320224020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5407.length) := [(0x28e15,0,0),(0x51b10,0,1),(0x519a9,0,2),(0x51b69,0,3),(0x51e9b,0,4),(0x51bd9,0,5),(0x51b70,0,6),(0x51a99,0,7),(0x51bcf,0,8),(0x51bc9,0,9),(0x517e4,0,10),(0x51b52,0,11),(0x51953,0,12),(0x140379219,0,48),(0x2a388de0,0,50),(0x6ad13b40,0,51),(0x3497cf5,0,53),(0x28da7,1,1),(0x51a59,1,2),(0x51c6b,1,3),(0x51999,1,4),(0x51a79,1,5),(0x519fc,1,6),(0x51e3d,1,7),(0x51bcd,1,8),(0x51c3b,1,9),(0x51fda,1,10),(0x51b44,1,11),(0x519c5,1,12),(0x28ed5,2,2),(0x51cd4,2,3),(0x51823,2,4),(0x51dfc,2,5),(0x5194c,2,6),(0x51e26,2,7),(0x519d4,2,8),(0x51a3d,2,9),(0x51e09,2,10),(0x519bf,2,11),(0x51c7e,2,12),(0x3630f059,2,36),(0x28d68,3,3),(0x51a5d,3,4),(0x51c6c,3,5),(0x51ba6,3,6),(0x51ab6,3,7),(0x51a8c,3,8),(0x51a6d,3,9),(0x51ee1,3,10),(0x5188f,3,11),(0x51e06,3,12),(0x374fa868,3,13),(0x61d7920,3,24),(0x2c29720d,3,43),(0xe2d6214e,3,49),(0x82a241ed,3,50),(0x7d0f97a3,3,51),(0x290016cd,3,53),(0x28f36,4,4),(0x51aed,4,5),(0x51cc6,4,6),(0x51c21,4,7),(0x51ae9,4,8),(0x51ac0,4,9),(0x517d9,4,10),(0x51e29,4,11),(0x519d1,4,12),(0x2bc98f65,4,47),(0x48f3fcbb,4,48),(0x28ef0,5,5),(0x51a46,5,6),(0x51bf4,5,7),(0x5193f,5,8),(0x518fa,5,9),(0x51733,5,10),(0x51c37,5,11),(0x51cea,5,12),(0x28de0,6,6),(0x51bc6,6,7),(0x51c86,6,8),(0x51c78,6,9),(0x518f6,6,10),(0x51e02,6,11),(0x5187a,6,12),(0x28a1e,7,7),(0x51bf3,7,8),(0x51be6,7,9),(0x51b3f,7,10),(0x51909,7,11),(0x51f9c,7,12),(0x28e64,8,8),(0x51c99,8,9),(0x51d83,8,10),(0x51bc9,8,11),(0x51a32,8,12),(0x28e47,9,9),(0x51d41,9,10),(0x51b83,9,11),(0x51a1d,9,12),(0x28c7f,10,10),(0x51e1e,10,11),(0x51c49,10,12),(0x34804e71,10,47),(0x28baa,11,11),(0x51bc5,11,12),(0x28cbf,12,12),(0x5063a82e,12,43),(0x9f12d4e,13,47),(0x3694ca,13,52),(0xbf62ded,14,47),(0xd149a11,17,36),(0x2f764ac,18,51),(0x22190ac,20,36),(0xa06c20f,21,36),(0x1837aa8,22,49),(0x19ca447,22,50),(0x43994e1,22,51),(0xd66d1ee,23,53),(0xf87a945,24,29),(0x176ad3b5,24,34),(0x2c9a0641,24,35),(0x236a6195,24,36),(0x1161531b,24,43),(0x8dfc643,24,45),(0x16a81e5f,24,46),(0x1c8bbe23,24,47),(0x18cf6d37,24,50),(0x80bdec3,25,36),(0x1c568db9,25,48),(0x35a3ef04,26,36),(0x6dc29cd,26,47),(0x1765c4d3,28,51),(0x1a4ecd19,29,36),(0x93ea714,29,46),(0x153ac4a3,29,47),(0xefc627,29,52),(0xed379f,32,36),(0x1b64eb01,32,53),(0x339da64f,33,36),(0x3db87a,33,40),(0x23f10990,33,47),(0x25a7326,33,48),(0x525434e,35,48),(0x55b6b063,35,53),(0xc59a00e,36,38),(0x31efe68f,36,51),(0x27d1814,43,43),(0x29144612,43,45),(0x7010600,43,46),(0x311d627a,43,48),(0x1ec9b436,43,51),(0xa3461b2,45,49),(0x10062db1,45,51),(0x10a1643f,45,53),(0x1aecc1a0,47,51),(0x53d158c7,47,53),(0x581c959,48,50),(0x6a1901d6,48,51),(0x47fb749e,48,53),(0x28e314db,49,52),(0x4c31720a,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4885f,![16,-40,12,-14,-29,26,11,3,-4,-4,17,6,-5]),(94153,![9,-2,22,16,-7,9,-14,-18,-8,-8,-40,30,18]),(0x4ae7553,![3,-4,0,-2,0,3,3,1,-2,-2,1,-1,-3]),(0x1296a2,![5,8,-3,10,-22,-10,-14,19,11,11,40,-6,-26]),(0x7b4254,![2,0,4,3,-2,0,-1,1,-2,-2,-1,2,1]),(0x601cc,![7,9,8,-30,-23,-14,32,-2,-5,-5,29,-11,40]),(0x7040c,![15,-24,-6,7,-23,3,-9,40,-4,-4,22,18,-27]),(0x2b19f49,![2,-2,0,-1,0,3,1,-3,0,0,4,-2,0]),(0x5bb02,![19,-23,3,-14,2,30,6,-31,-2,-2,40,-18,3]),(0x18e04c,![32,-20,-23,-1,39,16,-2,-11,-2,-2,-40,13,-30]),(0x104da8,![3,-8,40,30,-14,39,-34,-3,-25,-25,-25,8,22])]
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
theorem conclusion : AffineWireTree.Solves t5407 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5407

namespace W113Vega13.C00.N5408
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5408.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x25e5b,0x110101011021,[.raw 2 0x35ddd7d 21 0xa3505320530052f0a240421041d021c0f11013102]⟩,⟨2,33788,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020004013102]⟩,⟨2,0x24583,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201310130012c06]⟩,⟨2,0x1c65a,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x30498,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1310205320530052f1e24142302210220061c0a001913]⟩,⟨2,0x24f47,0x1001010100120,[.raw 2 0x1f777df 21 0x131020a3505320530052f0a240421041d021c0f11]⟩,⟨2,0x21b4d,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1310130012b06012c02]⟩,⟨2,2995,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1310130012c06012b02]⟩,⟨2,10212,0x111101010021,[.raw 2 0x355ddfd 22 0x12a01290128012701261421461d141a01af11013502]⟩,⟨2,15473,0x101021000011,[.raw 2 0x377dff5 10 0x12f0201320224020206]⟩,⟨2,29912,0x101021000111,[.raw 2 0x377dfd5 10 0x12f0202040132022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5408.length) := [(2149,0,0),(4427,0,1),(3390,0,2),(3991,0,3),(5240,0,4),(4726,0,5),(4972,0,6),(4689,0,7),(4731,0,8),(4724,0,9),(4711,0,10),(4127,0,11),(0x2a8bf3,0,12),(0x219e1,0,40),(0xf419d,0,47),(0x88668,0,48),(29319,0,50),(2312,1,1),(5193,1,2),(4960,1,3),(4029,1,4),(4553,1,5),(3911,1,6),(4520,1,7),(4325,1,8),(4312,1,9),(4854,1,10),(5302,1,11),(4836,1,12),(2443,2,2),(5561,2,3),(4248,2,4),(4745,2,5),(4536,2,6),(3691,2,7),(3730,2,8),(3728,2,9),(4413,2,10),(4977,2,11),(5423,2,12),(62092,2,36),(2623,3,3),(3772,3,4),(4406,3,5),(3628,3,6),(4178,3,7),(4533,3,8),(4508,3,9),(5568,3,10),(5087,3,11),(5214,3,12),(2407,4,4),(4720,4,5),(4821,4,6),(5013,4,7),(5140,4,8),(5140,4,9),(4823,4,10),(4102,4,11),(4085,4,12),(0xa1c13,4,48),(0x6072c,4,52),(2420,5,5),(5437,5,6),(4190,5,7),(4612,5,8),(4557,5,9),(4101,5,10),(3920,5,11),(4452,5,12),(2963,6,6),(4085,6,7),(4652,6,8),(4680,6,9),(4187,6,10),(3731,6,11),(4309,6,12),(2593,7,7),(5039,7,8),(5011,7,9),(5054,7,10),(4548,7,11),(4380,7,12),(2125,8,8),(4310,8,9),(3713,8,10),(4900,8,11),(4370,8,12),(2140,9,9),(3756,9,10),(4968,9,11),(4346,9,12),(1472,10,10),(5716,10,11),(4500,10,12),(2294,11,11),(4860,11,12),(2360,12,12),(6861,13,47),(0x53e36,13,52),(0x2a270,13,53),(49963,14,22),(0x3f9cf,14,36),(0x35406,14,45),(0x68f42,14,47),(0xa0a19,14,53),(0x65aa2,17,36),(33185,20,36),(0x4b384,20,51),(0x2c823,21,36),(2718,22,47),(0x20fdb,22,50),(22238,22,51),(43642,24,28),(0x6d390,24,29),(0x762bc,24,34),(0xf957b,24,35),(0x38d65,24,36),(64984,24,40),(96076,24,43),(0x65762,24,45),(0x40016,24,46),(0x1c299,24,47),(0x1cf1d,24,48),(0x11b538,24,53),(0xee66a,26,36),(0x686ef,27,36),(0x32907,27,51),(0x55d06,29,36),(33534,29,43),(0x21818,29,45),(0x120acb,29,47),(0x54ca6,29,48),(0x676eb,29,50),(0x31369,29,52),(91591,29,53),(0x26e40,33,36),(8230,33,40),(0x18f5d,33,48),(0xa24e3,34,51),(86808,34,53),(14117,36,41),(0xc429c,36,49),(0x302150,36,51),(48636,40,51),(22235,40,53),(0x7ecae,43,43),(0x5f627,43,45),(0x51306,43,48),(0x1e9ee,43,51),(0x6b52d,43,52),(0x9bb3f,43,53),(16014,45,51),(0x404c3,47,48),(0xa734e,47,50),(0x18e68b,47,51),(0x6c010,48,48),(0x7151d,48,50),(0x149755,48,51),(0xd96c0,49,52),(0x615cd,49,53),(0x736fe,50,52),(0x546b7,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(472,![5,-21,7,-25,2,33,40,-24,-3,-3,-10,-22,1]),(278,![19,1,40,-2,-22,-5,-6,-3,17,17,20,-9,-4]),(1462,![13,-40,15,-26,-8,39,12,-13,-11,-11,-7,15,6]),(447,![1,17,-14,-7,27,-2,14,-38,-7,-7,-24,-12,40]),(1800,![15,2,3,17,4,-10,-3,14,-14,-14,-40,20,-9]),(1026,![15,-14,-40,-26,26,0,10,22,11,11,-9,-11,-18]),(49985,![1,3,2,-4,-4,0,0,3,0,0,-2,-2,2])]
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
theorem conclusion : AffineWireTree.Solves t5408 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5408

namespace W113Vega13.C00.N5409
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5409
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5409.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x24a7e,0x110101011021,[.raw 2 0x35ddd7d 25 0xa340f30052f052b0a240221061d021928030a011915013102]⟩,⟨2,85521,0x110101011201,[.raw 2 0x35ddd7d 8 0x133020004013102]⟩,⟨2,74571,0x1001010200110,[.raw 2 0x1f77fd7 23 0x131022d340f30052f052b01280c21041c02170e122d13]⟩,⟨2,7947,0x110101211001,[.raw 2 0x35ddd7d 23 0x2d340f30052f052b01280c21041c02170e122d13013102]⟩,⟨2,24278,0x110101011200,[.raw 2 0x35ddd7f 8 0x133020131020004]⟩,⟨2,3955,0x200100111100,[.raw 2 0x3fdf55f 33 0x12b027d34643201c83002c52f4b2e04280127501d28161e106e0e03f40c04d819]⟩,⟨2,76365,0x100100211100,[.raw 2 0x37dfd5f 28 0x12b024b3464307d2e022a03280a1f1e1d0a1c1e1932161e15029317]⟩,⟨2,96256,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x32aa3,0x1001010101120,[.raw 2 0x1f7775f 25 0x1310203040a340a30052f052b0a240221061d02190a0c1413]⟩,⟨2,36395,0x11010200111,[.raw 2 0x3d77fd5 14 0x13402090200060130012e012b06]⟩,⟨2,29427,0x1001120111100,[.raw 2 0x1f5f55f 26 0x12a01290128012701261421141a461801af1101340130012f06]⟩,⟨2,48234,0x1201100111100,[.raw 2 0x1f5f55f 14 0x12b020c02090601340130012f06]⟩,⟨2,29300,0x1211011000011,[.raw 2 0x1d75ff5 33 0x7d34643201c83002c52f4b2e04280127501d28161e106e0e03f40c04d819012b02]⟩,⟨2,0x1fc26,0x110021000011,[.raw 2 0x35fdff5 26 0x1340130012f06012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5409.length) := [(0xf4967,0,0),(20494,0,1),(20733,0,2),(20698,0,3),(20557,0,4),(20851,0,5),(20574,0,6),(20653,0,7),(20344,0,8),(20371,0,9),(20334,0,10),(20892,0,11),(20727,0,12),(0x53dea,0,18),(0xdeaee,0,36),(0xb1396,0,43),(0x76ed38,0,52),(10915,1,1),(20644,1,2),(20229,1,3),(21039,1,4),(19650,1,5),(20290,1,6),(20184,1,7),(20730,1,8),(20493,1,9),(20502,1,10),(20736,1,11),(20838,1,12),(10602,2,2),(20201,2,3),(20274,2,4),(20776,2,5),(21029,2,6),(20108,2,7),(20496,2,8),(20212,2,9),(20271,2,10),(21209,2,11),(20988,2,12),(10593,3,3),(20944,3,4),(21030,3,5),(20191,3,6),(21091,3,7),(20182,3,8),(20406,3,9),(20396,3,10),(20580,3,11),(20357,3,12),(0x2daf5f,3,24),(0x2baabf,3,34),(0x15bc3e,3,43),(10598,4,4),(20445,4,5),(19827,4,6),(20851,4,7),(20325,4,8),(20379,4,9),(20392,4,10),(20498,4,11),(20559,4,12),(10834,5,5),(20691,5,6),(20810,5,7),(20023,5,8),(20077,5,9),(20049,5,10),(21119,5,11),(20806,5,12),(10680,6,6),(20443,6,7),(20980,6,8),(21065,6,9),(21050,6,10),(20486,6,11),(20563,6,12),(10544,7,7),(20551,7,8),(20845,7,9),(20785,7,10),(20317,7,11),(20300,7,12),(10860,8,8),(21678,8,9),(21653,8,10),(19519,8,11),(20389,8,12),(10919,9,9),(21824,9,10),(19426,9,11),(20099,9,12),(10910,10,10),(19462,10,11),(20063,10,12),(10952,11,11),(21095,11,12),(10621,12,12),(0x12338a,12,22),(0x141b45,12,45),(0xacbad,12,47),(0x19272,13,36),(0x23a10,14,18),(0xc98fa,14,36),(0x41838,14,47),(59451,18,18),(28124,18,24),(0x26007,18,43),(72646,18,48),(59333,22,22),(90970,22,43),(89743,22,45),(0x79795,22,47),(0x61cee,22,48),(0x732b3,22,52),(41209,23,29),(0x22a2d,23,48),(60827,24,25),(0x2f53d,24,29),(0x161c12,24,34),(0x168117,24,36),(0x252d7,24,46),(0xda3c7,24,47),(0x2d568,24,48),(0xbe228,24,52),(0x8403e,25,36),(5582,25,40),(0x84544,26,48),(0x335ea,27,48),(68612,27,52),(0x23607,28,48),(0x1d81a,29,29),(0x9a15f,29,36),(6116,29,40),(0xaf00c,29,47),(0x2872b,29,48),(20910,29,51),(22012,29,52),(0x6b4d1,31,48),(0xc28a3,33,47),(0x8cdbd,33,48),(0xf43a0,34,51),(832,35,40),(12953,35,42),(0xeb28f,36,43),(0x438ca9,36,51),(11749,40,50),(6373,40,51),(851,42,46),(17624,42,52),(0x98417,43,45),(0x22915,43,47),(0x75ee7,45,45),(0x6de97,45,47),(0x6edb9,45,50),(0x2a09bf,45,52),(0x108441,47,47),(0x1649be,47,48),(0x1cfc0b,47,52),(0x3eff2,48,48),(0x136858,48,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(554,![4,-40,25,-12,-39,31,39,-6,5,6,6,8,4]),(45123,![1,-1,1,-3,4,0,3,-1,-1,-1,-1,-3,-2]),(605,![9,0,13,7,5,21,-12,-5,-36,-40,-40,39,17]),(470,![4,-40,-27,37,13,28,-13,32,-13,3,3,-11,-24]),(55709,![1,1,-1,0,-1,-3,2,1,-2,0,0,3,-4]),(808,![6,8,-6,1,-10,-26,22,8,-24,5,5,28,-40])]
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
theorem conclusion : AffineWireTree.Solves t5409 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5409

namespace W113Vega13.C00.N5413
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5413
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5413.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,79300,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1310205320530052f1e24142302210220061c0a001913]⟩,⟨2,0x1a82c,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13402012b02]⟩,⟨2,60085,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b02053305320a30052f052e052c021d0210060e1913]⟩,⟨2,0x1ddb7,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1310130012b06012c02]⟩,⟨2,0x2fbdc,0x1001010101120,[.raw 2 0x1f7775f 12 0x13102030401360224020a06]⟩,⟨2,9718,0x110101010021,[.raw 2 0x35dddfd 12 0x1360224020a060131020304]⟩,⟨2,54351,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013402]⟩,⟨2,0x2ebbd,0x110101011021,[.raw 2 0x35ddd7d 23 0xf360a330f3205300a2d1e240621021f021c1913013102]⟩,⟨2,8302,0x101001020011,[.raw 2 0x377dff5 12 0x1360201340132012b022408]⟩,⟨2,28535,0x110101011120,[.raw 2 0x35ddd5f 25 0xa350a32192d142b0a240821021d04190218040d2315013302]⟩,⟨2,36572,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013302]⟩,⟨2,0x19b44,0x1211011000011,[.raw 2 0x1d75ff5 23 0x53305320a30052f052e052c021d0210060e1913012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5413.length) := [(7263,0,0),(14369,0,1),(13409,0,2),(14580,0,3),(14974,0,4),(15061,0,5),(14104,0,6),(14125,0,7),(14307,0,8),(14512,0,9),(0x188b65,0,10),(14416,0,11),(13911,0,12),(0x4e040,0,14),(0x383c68,0,36),(72882,0,40),(0x1bb5ae,0,50),(0x70414,0,52),(0x194b50,0,53),(7218,1,1),(14720,1,2),(14541,1,3),(14237,1,4),(14330,1,5),(14567,1,6),(14594,1,7),(14560,1,8),(14453,1,9),(14638,1,10),(14385,1,11),(14512,1,12),(7267,2,2),(13959,2,3),(14148,2,4),(13110,2,5),(15356,2,6),(15453,2,7),(15942,2,8),(15438,2,9),(16083,2,10),(13074,2,11),(13717,2,12),(0xc161d,2,36),(0x9f3b2,2,51),(6722,3,3),(15738,3,4),(14188,3,5),(14343,3,6),(14098,3,7),(14418,3,8),(14441,3,9),(13602,3,10),(14735,3,11),(14486,3,12),(0x85fcd,3,14),(0x3520c,3,22),(0x48e4a3,3,43),(0x1fe4d4,3,51),(6903,4,4),(15820,4,5),(13884,4,6),(14048,4,7),(13660,4,8),(14061,4,9),(14351,4,10),(14926,4,11),(14484,4,12),(7741,5,5),(13660,5,6),(13501,5,7),(13663,5,8),(14101,5,9),(13171,5,10),(15176,5,11),(14303,5,12),(7492,6,6),(15026,6,7),(14982,6,8),(14633,6,9),(15029,6,10),(14102,6,11),(14684,6,12),(7480,7,7),(14954,7,8),(14592,7,9),(14825,7,10),(14210,7,11),(14772,7,12),(7360,8,8),(14387,8,9),(14716,8,10),(14474,8,11),(15141,8,12),(7117,9,9),(14331,9,10),(14739,9,11),(15015,9,12),(7024,10,10),(14705,10,11),(15477,10,12),(0x87f3e,10,32),(7070,11,11),(13608,11,12),(6800,12,12),(0x114d1d,12,51),(0x18fc8,13,47),(0x1aa60,13,48),(0x82344,14,36),(0x3ebbc,14,47),(0x2de85,14,51),(0x1ae5c,16,24),(0x49f2f,22,36),(0x1e829,22,43),(0x1f85f,22,47),(0x1d755,22,51),(0x1971e,24,29),(0x367f8,24,32),(0x17a68d,24,36),(0x20204,24,43),(0x1e6d7,24,45),(0x3e8dd,24,46),(0x7baa9,24,47),(0xdb52b,24,48),(0x12974a,24,50),(0xacff8,24,51),(0xce4f3,24,54),(0x2fc6d,26,51),(0x32a5b,27,36),(35232,28,50),(25501,28,53),(69045,29,32),(0x16878b,29,36),(0x11558b,29,47),(0x56a1d,29,48),(64184,29,50),(0x458bc,29,53),(0x51166,29,54),(0x1ca93,31,31),(48545,31,45),(0x1b916,31,48),(0x3bf5b,31,50),(14414,32,32),(0x3833f,33,36),(0x2ccc9,33,47),(0x68097,33,48),(0x463bf4,36,43),(0x241d4,36,45),(0x254968,36,48),(0x154fa8,36,54),(20573,40,52),(0xb6bb2,43,45),(72689,43,49),(0x4a7bb,43,53),(0x117884,45,48),(0x1143d6,45,50),(0x1b44f9,45,53),(0xf74bd,47,50),(0x1a297,47,53),(0x3c378,48,48),(0x209918,48,50),(0xa1d9a,48,51),(0x5c5fb,48,53),(0x1502ac,48,54),(0x21bd1c,51,53),(0x6faa8,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(97395,![1,-2,1,-2,-1,3,4,-3,1,1,-1,-2,0]),(1338,![15,-1,40,-2,-9,-4,-1,-5,-19,-19,-29,27,35]),(48,![3,-4,7,40,-39,23,-4,4,-8,-3,21,-2,-2]),(1187,![17,-6,-39,11,22,40,-25,-25,-25,-10,-25,17,-9])]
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
theorem conclusion : AffineWireTree.Solves t5413 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5413

namespace W113Vega13.C00.N5416
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5416.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,15952,0x110101011120,[.raw 2 0x35ddd5f 21 0x53805320a2d052b042102190218020d0f11013302]⟩,⟨2,26604,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013302]⟩,⟨2,0x2dba9,0x110201000110,[.raw 2 0x35fdfd7 23 0x138020a3305320530052b021f021d041802170a000f13]⟩,⟨2,0x18f1b,0x110101000120,[.raw 2 0x35ddfdf 31 0x1380205370f330f32052f052b0f240321021d061a02190117011019031e1b]⟩,⟨2,28828,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b020a3305320530052e0220021f021d04150f11]⟩,⟨2,2448,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13402012b02]⟩,⟨2,33669,0x1011011200011,[.raw 2 0x1d75ff5 21 0xa3305320530052e0220021f021d04150f11012b02]⟩,⟨2,0x239de,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1310205320530052f1e24142302210220061c0a001913]⟩,⟨2,60160,0x110101211001,[.raw 2 0x35ddd7d 23 0x5320530052f1e24142302210220061c0a001913013102]⟩,⟨2,0x26b07,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370136012b06012c02]⟩,⟨2,35050,0x1001010111021,[.raw 2 0x1f7757d 31 0x5370f330f32052f052b0f240321021d061a02190117011019031e1b013802]⟩,⟨2,27985,0x1001210111001,[.raw 2 0x1f7757d 23 0xa3305320530052b021f021d041802170a000f13013802]⟩,⟨2,12518,0x2101001010011,[.raw 2 0x377ddf5 6 0x13702013602]⟩,⟨2,48857,0x110101010120,[.raw 2 0x35ddddf 10 0x1380204040133020304]⟩,⟨2,0x1bdaf,0x1211011000011,[.raw 2 0x1d75ff5 23 0x5381e3305321e30052f192c01270c0e0a0d5513012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5416.length) := [(24008,0,0),(47898,0,1),(48149,0,2),(47909,0,3),(48006,0,4),(47604,0,5),(47414,0,6),(48101,0,7),(47832,0,8),(47914,0,9),(48034,0,10),(48188,0,11),(48038,0,12),(0x6084a,0,35),(0x53a50,0,47),(0x20e5d4,0,48),(0x18aaa7,0,54),(23827,1,1),(47993,1,2),(47997,1,3),(48034,1,4),(47800,1,5),(47578,1,6),(48043,1,7),(47998,1,8),(47960,1,9),(47932,1,10),(47994,1,11),(48024,1,12),(24198,2,2),(47900,2,3),(48076,2,4),(47361,2,5),(47052,2,6),(48213,2,7),(47786,2,8),(47933,2,9),(48088,2,10),(48318,2,11),(48118,2,12),(0xdbdf9,2,48),(0x2a70c5,2,51),(23902,3,3),(47808,3,4),(47845,3,5),(47854,3,6),(47855,3,7),(47827,3,8),(47854,3,9),(47860,3,10),(47844,3,11),(47830,3,12),(0x150118,3,14),(0xa22ab,3,43),(0x1e3273,3,50),(23933,4,4),(47690,4,5),(47598,4,6),(47965,4,7),(47789,4,8),(47864,4,9),(47934,4,10),(48018,4,11),(47916,4,12),(0x39e44,4,22),(24166,5,5),(48674,5,6),(47498,5,7),(47959,5,8),(47795,5,9),(47611,5,10),(47374,5,11),(47605,5,12),(24617,6,6),(47333,6,7),(47990,6,8),(47829,6,9),(47506,6,10),(47118,6,11),(47518,6,12),(0x1bf5a5,6,50),(24023,7,7),(47803,7,8),(47847,7,9),(48056,7,10),(48227,7,11),(47971,7,12),(23893,8,8),(47852,8,9),(47772,8,10),(47728,8,11),(47832,8,12),(23912,9,9),(47898,9,10),(47919,9,11),(47846,9,12),(0x351f98,9,36),(24030,10,10),(48166,10,11),(47995,10,12),(24219,11,11),(48088,11,12),(23946,12,12),(0x7689f,12,43),(0x23800,13,48),(0x20769,13,50),(57842,14,24),(75484,14,33),(73993,14,36),(0x5c2ae,14,54),(27907,21,48),(15586,22,26),(64293,22,33),(0x1f818,23,48),(0x44ae9,23,50),(44035,24,24),(0x1ac10,24,29),(747,24,38),(7596,24,40),(0x405ea,24,43),(0x264c7,24,47),(0x1c5cf,24,48),(0x19076,24,55),(0x4ce0c,24,56),(0x385de,25,48),(12558,25,50),(46768,26,43),(0x2a406,27,48),(0x5dc8b,29,32),(0x441cc,29,35),(0xff6aa,29,47),(0x31ce5,29,48),(0x498d2,29,53),(0x5aa46,31,47),(0x2c3bb,31,50),(0x59bd1,32,47),(0x910f5,32,48),(25562,32,51),(0x6c153,32,54),(0x3e428,33,50),(0xe528d,33,56),(0x295eb8,35,43),(0x9d19b,35,51),(0x69a0a,36,43),(0x1c46a,36,48),(0x15c518,36,56),(6392,40,48),(0x114014,43,45),(0x8d579,43,46),(0x7c5d9,43,49),(0x6e158,43,54),(0x322a8,44,47),(0xfad84,45,53),(0x28db1,46,50),(0x40149,47,47),(0x1c8f3,47,50),(0xebb6e,47,52),(30221,50,50),(0x12ffcb,50,53),(0x1f9ef,51,52),(0x351a60,51,53),(0x5f131,51,55),(0x1b5e97,53,56),(0xb194b,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1305,![15,8,25,0,8,-25,-40,17,-5,2,13,25,11]),(68251,![3,-4,0,-3,0,1,-1,1,4,3,2,-1,-3]),(5295,![4,-1,-2,-2,0,4,-2,-1,-2,-2,-1,1,1])]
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
theorem conclusion : AffineWireTree.Solves t5416 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5416

namespace W113Vega13.C00.N5417
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5417
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5417.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3294e,0x1001010200110,[.raw 2 0x1f77fd7 21 0x1310205380a330530052c0a2402210620021c0f11]⟩,⟨2,0x1a3f6,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b02053305320a30052f052e052c021d0210060e1913]⟩,⟨2,58577,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b020a3305320530052e0220021f021d04150f11]⟩,⟨2,86893,0x110101211001,[.raw 2 0x35ddd7d 21 0x5380a330530052c0a2402210620021c0f11013102]⟩,⟨2,28638,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13402012b02]⟩,⟨2,44886,0x1001020111100,[.raw 2 0x1f7f55f 12 0x1380135012b06012c022404]⟩,⟨2,21674,0x1001020111001,[.raw 2 0x1f7f57d 12 0x138020135012c012b022408]⟩,⟨2,10399,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020133020404]⟩,⟨2,94642,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013802]⟩,⟨2,64170,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370136012b06012c02]⟩,⟨2,32044,0x1211011000011,[.raw 2 0x1d75ff5 23 0x53305320a30052f052e052c021d0210060e1913012b02]⟩,⟨2,44314,0x2101001010011,[.raw 2 0x377ddf5 6 0x13702013602]⟩,⟨2,0x1dc78,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1380135012b022408012c02]⟩,⟨2,32144,0x111021000011,[.raw 2 0x357dff5 12 0x12c0201380135012b022408]⟩,⟨2,44951,0x110121000110,[.raw 2 0x35ddfd7 12 0x135012c012b022408013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5417.length) := [(4886,0,0),(10209,0,1),(9911,0,2),(9975,0,3),(10231,0,4),(10383,0,5),(10211,0,6),(9651,0,7),(10416,0,8),(10061,0,9),(9932,0,10),(9641,0,11),(10348,0,12),(0x18c63b,0,47),(0x5d6cf,0,48),(0x487d4a,0,54),(4617,1,1),(10528,1,2),(10346,1,3),(10528,1,4),(9798,1,5),(9822,1,6),(10534,1,7),(9825,1,8),(9946,1,9),(10459,1,10),(10420,1,11),(10555,1,12),(4894,2,2),(9916,2,3),(9944,2,4),(10280,2,5),(10220,2,6),(9730,2,7),(10303,2,8),(10148,2,9),(9841,2,10),(9796,2,11),(9917,2,12),(5007,3,3),(10074,3,4),(10134,3,5),(10030,3,6),(9958,3,7),(10112,3,8),(10099,3,9),(9965,3,10),(9944,3,11),(10105,3,12),(71634,3,43),(0x6b92f,3,49),(0x1a51ff,3,50),(4856,4,4),(9946,4,5),(10030,4,6),(10192,4,7),(9877,4,8),(10096,4,9),(9979,4,10),(10350,4,11),(9543,4,12),(4974,5,5),(10094,5,6),(10328,5,7),(9910,5,8),(10119,5,9),(10195,5,10),(10306,5,11),(9901,5,12),(5127,6,6),(10102,6,7),(10108,6,8),(10113,6,9),(10159,6,10),(10148,6,11),(10021,6,12),(4809,7,7),(10401,7,8),(10044,7,9),(9851,7,10),(9598,7,11),(10291,7,12),(4918,8,8),(10132,8,9),(10206,8,10),(10436,8,11),(9750,8,12),(5045,9,9),(10087,9,10),(10001,9,11),(10147,9,12),(0x5168d,9,36),(4969,10,10),(9919,10,11),(10006,10,12),(4798,11,11),(10497,11,12),(4642,12,12),(0x1b5f14,12,56),(0x1a305,13,45),(0x3daad,13,48),(3270,14,33),(21095,14,36),(0x42e99,14,45),(85575,14,48),(0x39d65,14,56),(81913,16,45),(0xb1e4c,17,36),(0x54dfb,22,36),(27345,22,51),(74226,22,55),(0x3525e,23,29),(69674,23,54),(3342,24,29),(7846,24,32),(0x5adb8,24,36),(0x5e7c0,24,43),(0x3aec0,24,46),(0x97e94,24,50),(88107,24,54),(0x3ac51,26,43),(82808,26,45),(0x21458,26,51),(0x24c06,26,55),(0x41851,27,45),(93852,28,32),(50920,28,47),(0x1f18f,28,48),(29976,29,32),(12430,29,45),(0x42c72,29,47),(40266,29,48),(65551,29,56),(0x1cbfc,32,32),(0x5188a,32,48),(0x2d2e8,33,43),(0x44a9f,33,45),(0x68b8f,33,48),(0xa7c55,33,51),(0x47183,33,54),(7654,33,55),(0x2c4bd,35,48),(0x2c468f,36,43),(0x2b58bc,36,53),(0xc1836,36,54),(0x7b707,43,43),(0x2a97ca,43,45),(0x94182,43,48),(0x2bea99,43,51),(0xc2b5e,43,55),(0xa5043,45,47),(0x391d3,45,50),(0x31d223,45,53),(0x52847,47,47),(0x6e1b1,47,48),(53780,47,54),(0x19fa9,48,48),(0x20200,48,55),(44634,50,52),(0x53da6,50,53),(0x30a4fb,51,53),(0x81f89,51,56),(0xe52c7,53,55),(0x5912c,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(449,![20,-33,16,-15,-20,22,40,-12,19,16,-1,-17,-16]),(381,![32,-37,27,13,-7,-23,-8,40,-29,1,20,40,-16]),(30,![9,33,-14,-4,-28,-2,4,0,-8,5,-9,12,-40])]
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
theorem conclusion : AffineWireTree.Solves t5417 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5417

namespace W113Vega13.C00.N5418
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5418
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5418.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,95775,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13402012b02]⟩,⟨2,20956,0x1011011200011,[.raw 2 0x1d75ff5 30 0x1e3719333730372e192c01290a2308200c1d0a1914161615018719012b02]⟩,⟨2,0x19c2b,0x1211011000011,[.raw 2 0x1d75ff5 23 0x53305320a30052f052e052c021d0210060e1913012b02]⟩,⟨2,0x2fe48,0x1001010200110,[.raw 2 0x1f77fd7 29 0x131020a3723330f30052f052b01280a230c210e20021d021c02192d19]⟩,⟨2,78519,0x110101211001,[.raw 2 0x35ddd7d 29 0xa3723330f30052f052b01280a230c210e20021d021c02192d19013102]⟩,⟨2,0x2a2db,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1310130012b06012c02]⟩,⟨2,0x2b697,0x110101011120,[.raw 2 0x35ddd5f 25 0xa350a320a2e0f2d142b0a240c21021d0218040d2315013302]⟩,⟨2,93697,0x10120101100,[.raw 2 0x3ddf75f 21 0x137020a310a300a2f052b022102190218040d0f11]⟩,⟨2,58791,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020133020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5418.length) := [(4960,0,0),(9892,0,1),(10116,0,2),(9957,0,3),(9658,0,4),(9693,0,5),(9876,0,6),(9721,0,7),(9965,0,8),(9885,0,9),(9754,0,10),(9960,0,11),(9948,0,12),(0x1bb374,0,47),(0x226552,0,48),(4909,1,1),(10095,1,2),(9936,1,3),(9633,1,4),(9758,1,5),(9888,1,6),(9758,1,7),(9970,1,8),(9842,1,9),(9762,1,10),(9918,1,11),(9909,1,12),(5428,2,2),(10211,2,3),(8998,2,4),(9545,2,5),(9896,2,6),(9520,2,7),(10165,2,8),(9942,2,9),(9689,2,10),(10003,2,11),(10353,2,12),(0x4d0fd0,2,51),(4955,3,3),(9500,3,4),(9691,3,5),(9931,3,6),(9759,3,7),(9983,3,8),(9897,3,9),(9782,3,10),(9924,3,11),(9936,3,12),(0x74681,3,14),(0xdc7a6,3,29),(0x1bda6f,3,43),(0x3ec6e,3,53),(5302,4,4),(10086,4,5),(9822,4,6),(10095,4,7),(9515,4,8),(9921,4,9),(9763,4,10),(9707,4,11),(9530,4,12),(4893,5,5),(9913,5,6),(10081,5,7),(9815,5,8),(9741,5,9),(10028,5,10),(9824,5,11),(9402,5,12),(4861,6,6),(9751,6,7),(9789,6,8),(9819,6,9),(9788,6,10),(9846,6,11),(10048,6,12),(0xfdd18,6,29),(4910,7,7),(9706,7,8),(9756,7,9),(9906,7,10),(9688,7,11),(9815,7,12),(4955,8,8),(9843,8,9),(9816,8,10),(9860,8,11),(10079,8,12),(5049,9,9),(9462,9,10),(9954,9,11),(10099,9,12),(0x216a5,9,33),(0x11cb7d,9,36),(0x2cf4bd,9,55),(5164,10,10),(9698,10,11),(9549,10,12),(0xc53ae,10,48),(4933,11,11),(10111,11,12),(4933,12,12),(0xde9b6,12,24),(73294,14,33),(0x3ecc2,14,45),(0x7a74f,14,47),(69071,14,48),(0x291eb,14,51),(0x84a03,14,55),(55009,16,24),(15183,16,43),(41192,22,36),(57427,22,48),(97335,22,51),(35668,23,29),(0x26b7b,23,43),(70299,24,29),(0x4f055,24,35),(83722,24,37),(17175,24,43),(0x7522b,24,45),(24672,24,46),(0x37558,24,47),(28417,24,48),(0xa4bd8,24,50),(70711,24,51),(0x422ee,27,48),(0x31f19,28,48),(42394,28,55),(55454,29,32),(0x3ce2f,29,33),(0xf26a6,29,47),(19632,29,52),(97303,29,53),(0x25d89,29,55),(26374,31,43),(0x5d92e,32,48),(36506,32,55),(0xb884c,33,43),(0x747d4,33,47),(0x7ac5e,33,48),(0x29567,33,50),(0x9c434,33,53),(0xb00d9,33,54),(0x65c73,33,55),(0x24a8e2,36,43),(0x7f44e,36,50),(0x35e3a,36,53),(5340,38,48),(0x8dc0b,43,43),(0xa842b,43,45),(0xa0b50,45,53),(3741,45,55),(0x20b12,47,47),(0x1d1760,47,50),(0x626e3,47,52),(0x84bbf,47,55),(0x12b166,48,50),(0xd1842,48,52),(0x23339,48,55),(0x1b4b7a,51,53),(26698,52,55),(0x169497,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23382,![1,-3,1,-3,-1,3,4,-2,1,0,-1,-2,0]),(47287,![1,0,1,0,-1,2,-2,-1,-3,-1,-1,2,4]),(73754,![0,4,4,3,1,-4,-3,2,-1,-1,0,2,2]),(346,![5,9,-2,11,-2,27,-21,-23,-10,-4,0,-16,40]),(687,![2,-2,-10,-3,25,-9,3,-1,-5,30,-40,10,16]),(64057,![1,-3,1,-4,0,1,2,0,2,-1,-1,-1,0]),(35682,![1,1,4,1,-3,-1,0,-1,1,1,-1,1,2]),(104,![12,11,40,15,-32,-14,2,-13,13,7,-10,9,22]),(52898,![4,-2,-1,1,-1,3,-2,2,-4,-3,-2,2,2])]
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
theorem conclusion : AffineWireTree.Solves t5418 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5418

namespace W113Vega13.C00.N5420
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5420
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5420.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xa452dc5e506a4c94abddf5e720,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13402012b02]⟩,⟨2,0x17b6664344a3c7c5079ddd3f90c,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b02053305320a30052f052e052c021d0210060e1913]⟩,⟨2,0x48ef043befd1bb4a7bc6d58204,0x110100211100,[.raw 2 0x35dfd5f 12 0x12b020a0401350134012e06]⟩,⟨2,0x4be577a1d07c6cca27a543c0e8,0x1001010100120,[.raw 2 0x1f777df 25 0x13102053505330a320530052f0a2d0a240621021d02191415]⟩,⟨2,0xca00ac152ed8c83cd37d26407c,0x1001010101120,[.raw 2 0x1f7775f 12 0x13102030401360224020a06]⟩,⟨2,0x5768ff0c6f540c8ab0d7168d14,0x1211011000011,[.raw 2 0x1d75ff5 23 0x53305320a30052f052e052c021d0210060e1913012b02]⟩,⟨2,0xff694d9811a12daf638e9c30c8,0x110101011021,[.raw 2 0x35ddd7d 25 0x53505330a320530052f0a2d0a240621021d02191415013102]⟩,⟨2,0x4974cf6f39608c2d638948c928,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1310130012b06012c02]⟩,⟨2,0x53e3085d6294b2b9c52a1d1ad8,0x101001020011,[.raw 2 0x377dff5 12 0x1360201340132012b022408]⟩,⟨2,0x1660aa2379dece90866b04f11c,0x1001010200111,[.raw 2 0x1f77fd5 27 0x13501340131060a350a3205300a2e052d052c0a240820021d1913]⟩,⟨2,0x6ab765fdf42d41508d293a223c,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020133020404]⟩,⟨2,0x972fe41c7d05ef5d1874e1f2e4,0x1001010110021,[.raw 2 0x1f775fd 8 0x133020404012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5420.length) := [(0x1b8dfcbb8b494b3974553d40a80,3,14),(0xeebd72c34bd0803f6f67b931d4,3,49),(0x62d3b815f79b82d0fe7ccc75ac,4,53),(0x1211b4cadbe09dd5c82aec26d10,10,47),(0x27cb4bbe20e36d99653f5857b84,12,47),(0xcccd06b2bbd292978a0f79c570,13,48),(0x17530d0819937e9f97c0b5ec10,13,50),(0x63948e39aafb04e5ae21ba05a8,14,31),(0x53c48ec2817cbcade761b6f2900,14,36),(0x78d3de62d8f490202b8dd8184a,14,50),(0xd522ce72f44f989f61468277c2,16,24),(0x9af79b3d5771d523aadcb579c6,18,50),(0x299ce2bffec9a00c2447cbdd14,19,24),(0x25c9d5cf2017f6b1c787fabbb8,22,24),(0x27180fd0589c0de1e9cc5d0858,22,31),(0x17cd144c8f4b628d98f630e8718,22,36),(0xdc0a133ebeed6b71566fc7dfd0,22,47),(0xf0cd60def972e0d095a7cde34a,22,50),(0x4ca8c1dbf6a98563573b2edb9c,22,52),(0x4fcb236f4d60378899e3e21cf4,24,28),(0xd2b85edf583aff6435171bfa52,24,29),(0x19c4d8f5cd9b2a0500b058bbd9e,24,32),(0x257d452977051bb4f27d20bac14,24,35),(0x5851292b1fdbaa4ca57df3e62,24,39),(0x3f5ba086144510258c56ccdd7ac,24,46),(0x46fc63d57c3f46f25581073b3c2,24,48),(0x1fc1c49b2d8973f0d9fa61e16d,24,50),(0x4814146e97bd0bf921e0a91c536,24,51),(0x35dfd6dcace0751ad7fc728adc7,24,53),(0x10a7b04921d1ca56980bbb77b8,25,43),(0x33fc04b388665e4f3e885b515d0,28,36),(0x194972428b518c208eafa733f0,28,52),(0x11b731cebc1a7bf199f9c4de660,29,32),(0x2e257a8c5525656a01dc26bdee0,29,36),(0xf32cc8da82003d7d2d21598c20,29,45),(0x91e8c34953928945a6ec476880,29,46),(0x434ac47cd930fc5876764e416a4,29,47),(0x1c37edb55057d4be3d68514427c,29,48),(0x14d1b694d57c74520e94e7e05f4,29,52),(0xea495ef3b2ea943076d5090c60,29,54),(0x1be40d37956715de5580f69acd4,31,43),(0x80f127909921083a52ca6c45b4,31,48),(0x3b151b49af3d64bfde4f01f8bc,32,45),(0x1c7b46e842174e04846752c6484,32,51),(0x2dd71fb61e400199cb58a6c1f40,32,53),(0x1e3034797b3bf853eaf001dc718,33,48),(0x140ddbabf1ae09e6a893d7541e4,33,51),(0x7dde874f5353ba148d94a37bc,33,53),(0x3947798e30b5b2a5cf3be05580,36,40),(0xe0112afd5dbd234401f5729b8,36,42),(0x4d9aec53dd63dbe422a941f1eb4,36,48),(0xf9e0db35cd89c095a9ed6304e68,36,53),(0x1c0fd1b5cf2696a6acd4af4fcc,39,52),(0xa66e28832a716302b13e88cfa,40,45),(0x361293034a07e1e58e2a5dd274,40,50),(0x7060dc52b0b4ea6ccfee89e38e,40,52),(0x296a1e1d3822140bb560b275ce,40,54),(0x345fc47017808f4a93a49bea714,43,46),(0x135d25b8b3567672ac704fa71a9,45,45),(0x5be1c7bb89e21940d7e99652790,45,48),(0x25d1368b4969ce068174257980,47,50),(0xe68c4861a0ad41ec1bdf0d025c,47,52),(0xbc67a7e78ff2e33ced56897ab6,48,49),(0x2a8b97dc74fb694df58408ca06b,48,50),(0x7705343e81fe4399a14d531878e,48,54),(0x18926c6fffe364ab945a6ff0dab,50,51),(0xacf126e179e3950e02e34f7166a,50,53),(0x171e5aac84ea50390e6ac1f2c23,50,54),(0x9ef4e4aafbf89af9dafac3990ac,51,52),(0xd28121ad3f23af59e97ca73c86a,51,54),(0x2d127ff159c011ed2860e9ead80,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xaa76a2da35d04886a1d612ebc,![3,0,-3,0,4,-4,-2,1,1,2,-1,0,0]),(0x5c9971d9e5b05aaec7fe0ea0fe,![0,2,-1,3,-2,-3,-4,4,1,0,-1,3,0]),(0x58143d7605024866db814dd004,![4,-1,4,1,-2,3,-2,-1,-3,-2,-2,3,3]),(0x4aac34a41c01a7eb8a4f55198c,![1,1,1,2,-4,1,-4,1,-1,-2,-1,3,4]),(0x4e90f78fee4c2e31ad2823149c,![4,1,-4,-4,4,-1,-2,-1,0,0,-3,0,4]),(0x4556ccb5f6c833326bb5d25dc,![5,-3,5,17,7,-40,4,15,18,11,18,2,4]),(0xad8cb503a242c31f9e4be2ece0,![3,-1,-3,-2,4,-1,0,0,0,1,-3,1,1]),(0x15d78b75e6fa9ce9cb4ad572a,![17,15,20,-40,-25,-4,17,29,-16,23,2,-40,29])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5420 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5420

namespace W113Vega13.C00.N5423
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5423
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5423.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,15810,0x1001010200110,[.raw 2 0x1f77fd7 25 0x131020a350a3305320a300820041f021d021c021902151915]⟩,⟨2,0x30c46,0x1001010100120,[.raw 2 0x1f777df 25 0x13102053505330a320530052f0a2d0a240621021d02191415]⟩,⟨2,0x1d96e,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b02053305320a30052f052e052c021d0210060e1913]⟩,⟨2,0x1f38b,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13402012b02]⟩,⟨2,90037,0x1211011000011,[.raw 2 0x1d75ff5 23 0x53305320a30052f052e052c021d0210060e1913012b02]⟩,⟨2,0x28f78,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,89379,0x110101011021,[.raw 2 0x35ddd7d 25 0x53505330a320530052f0a2d0a240621021d02191415013102]⟩,⟨2,38565,0x110101211001,[.raw 2 0x35ddd7d 25 0xa350a3305320a300820041f021d021c021902151915013102]⟩,⟨2,73100,0x110101011120,[.raw 2 0x35ddd5f 8 0x12d020404013302]⟩,⟨2,45005,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013302]⟩,⟨2,29794,0x1001010110021,[.raw 2 0x1f775fd 8 0x133020404012d02]⟩,⟨2,1680,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020133020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5423.length) := [(14541,0,0),(29111,0,1),(29194,0,2),(29229,0,3),(28815,0,4),(29404,0,5),(29497,0,6),(29392,0,7),(29401,0,8),(29427,0,9),(29228,0,10),(29295,0,11),(28796,0,12),(14841,1,1),(29144,1,2),(29685,1,3),(29326,1,4),(28834,1,5),(28746,1,6),(29516,1,7),(29164,1,8),(29200,1,9),(29365,1,10),(29498,1,11),(29312,1,12),(14616,2,2),(29204,2,3),(28959,2,4),(29402,2,5),(29464,2,6),(29298,2,7),(29372,2,8),(29365,2,9),(29245,2,10),(29262,2,11),(28946,2,12),(0x1f7510,2,36),(0x706f3,2,47),(0x212a42,2,51),(0x2972bc,2,54),(14841,3,3),(29600,3,4),(28826,3,5),(28687,3,6),(29376,3,7),(29139,3,8),(29096,3,9),(29382,3,10),(29449,3,11),(29556,3,12),(0x1611e6,3,14),(0x18ab8a,3,24),(0x95654,3,29),(0x8efc9,3,50),(14198,4,4),(29141,4,5),(29280,4,6),(29705,4,7),(29415,4,8),(29509,4,9),(29269,4,10),(29574,4,11),(28323,4,12),(14870,5,5),(29802,5,6),(29046,5,7),(29350,5,8),(29359,5,9),(29163,5,10),(29042,5,11),(29180,5,12),(14959,6,6),(28932,6,7),(29404,6,8),(29350,6,9),(29147,6,10),(28970,6,11),(29316,6,12),(0xb5387,6,29),(14615,7,7),(29120,7,8),(29119,7,9),(29347,7,10),(29282,7,11),(29728,7,12),(14635,8,8),(29230,8,9),(29269,8,10),(29204,8,11),(29438,8,12),(14611,9,9),(29261,9,10),(29158,9,11),(29543,9,12),(14646,10,10),(29313,10,11),(29269,10,12),(0x33e2f,10,54),(14653,11,11),(29528,11,12),(14146,12,12),(0x5d2c9,13,48),(31760,14,46),(0x5f01c,14,47),(0x2cb9d,14,51),(0x436bb,14,54),(57555,14,56),(10300,18,50),(0x4885d,22,47),(19856,22,48),(84462,22,54),(45631,22,56),(0x20197,23,29),(0x3bb07,23,50),(15818,23,52),(62588,24,29),(0x2376b9,24,36),(0x46730,24,45),(0x2cc86,24,46),(79946,24,47),(0x9da82,24,50),(7132,24,51),(0x236b2,24,52),(0xadd19,24,55),(74866,26,53),(31077,29,33),(0x42ca3,29,45),(0x81621,29,47),(0x1918b,29,48),(7384,29,52),(0x334db,29,56),(0x2af22,31,45),(0x2405a,32,54),(0x53b03,33,45),(56697,33,47),(0xbf974,33,48),(65861,33,53),(0x2c43b,33,54),(0x10ac87,35,49),(0x18d24b,36,43),(0x64c1d,43,43),(0xab5d9,43,45),(0x36b9b,43,46),(0x32fe2,43,53),(0x80b74,44,54),(0x96ec1,45,50),(0x3fec1,45,54),(95602,46,50),(0x73380,47,48),(0x6f68f,47,50),(0x48703,47,52),(0x36dba,48,50),(86841,48,51),(47188,48,52),(0x683fe,49,55),(0x2a7dc,49,56),(0x12d179,50,53),(0x6f031,50,54),(0xae97a,51,52),(0x1d713,51,55),(0x2cc38,51,56),(0x85647,52,54),(0x14e1ec,53,56),(0x32899,54,54),(0x3d2b0,55,55),(0x30da4,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1059,![10,-31,10,-32,-9,32,40,-16,8,7,-7,-16,-6]),(48335,![2,-2,3,0,-3,0,-1,1,-2,0,-1,4,2]),(197,![18,2,11,-9,38,0,-6,-16,-8,-11,1,-9,40]),(0x1bf4c,![4,3,-3,-2,0,-4,4,-2,-2,0,2,3,-1])]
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
theorem conclusion : AffineWireTree.Solves t5423 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5423

namespace W113Vega13.C00.N5424
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5424
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5424.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xac3d2f1dafd8530c,0x1001010110021,[.raw 2 0x1f775fd 8 0x133020404012d02]⟩,⟨2,0x9e30860869d52b8,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110138022404]⟩,⟨2,0xb12fa16a5ff97160,0x110201000011,[.raw 2 0x35fdff5 24 0x138022404012a01290128012701261421141a461801af11]⟩,⟨2,0x4bfb191987604364,0x110201000111,[.raw 2 0x35fdfd5 31 0x1380134012b022408053505330a320530052f052e052d0a24021d08181415]⟩,⟨2,0xcd69d64c7d6484d8,0x200100111100,[.raw 2 0x3fdf55f 30 0x12b0201af384b3602933301af304b2f04280b27281f6e0e01b40d078415]⟩,⟨2,0x3a900f2674334690,0x1001010100120,[.raw 2 0x1f777df 25 0x13102053505330a320530052f0a2d0a240621021d02191415]⟩,⟨2,0x53fab331b30dc3c,0x1001010101120,[.raw 2 0x1f7775f 12 0x13102030401380224020406]⟩,⟨2,0x13921725e69e4154,0x1001210111000,[.raw 2 0x1f7757f 31 0x53505330a320530052f052e052d0a24021d0818141501380134012b022408]⟩,⟨2,0x3797beea098736d8,0x1001010100021,[.raw 2 0x1f777fd 8 0x13302012d020404]⟩,⟨2,0x1cdc56c9ecc6faf8,0x1211011000011,[.raw 2 0x1d75ff5 30 0x1af384b3602933301af304b2f04280b27281f6e0e01b40d078415012b02]⟩,⟨2,0xa7fc5380b76bfac,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040133020604]⟩,⟨2,0xbd9a3b9ca68093a8,0x112001000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x39f9ce693a02a084,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013302]⟩,⟨2,0x11ecb498741c684,0x2101001010011,[.raw 2 0x377ddf5 6 0x13702013602]⟩,⟨2,0x45b90a77c9c7120,0x1010120101100,[.raw 2 0x1ddf75f 8 0x13602012f020404]⟩,⟨2,0x73c1b2be2cffd68,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602013702]⟩,⟨2,0x13975d6d224e1bb0,0x210110101100,[.raw 2 0x3dd775f 10 0x136012c012b06013702]⟩,⟨2,0x4b79f4fe50007f8,0x1020110101100,[.raw 2 0x1fd775f 8 0x136020138020404]⟩,⟨2,0x1cc5da7c74dcc30,0x102100111000,[.raw 2 0x37df57f 31 0x3c3805371935193205300a2f0f2e0a2d282b1e24041d18180210371b013402]⟩,⟨2,0x16e6cd4fb64dfc78,0x110100201100,[.raw 2 0x35dff5f 26 0x1380136012b06012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5424.length) := [(0x7556ed49a810ff80,6,29),(0x647a05eb8c7bb824,13,47),(0x26f4091a9e1712a2c,13,48),(0x28bd9fb93ecd0ab54,13,56),(0x141b0ee3e7a65cf0,14,16),(0x75c777f8df8a0b70,14,31),(0xe8f302d489eca170,14,45),(0xe0077564dc3aae00,14,51),(0x747d38a15549e384,14,54),(0x23ddb238dca59b50,14,56),(0x1ee08872ae1637910,15,35),(0x1873cdb206716418,17,55),(0xe248f98734da068,18,32),(0x2a639b7405e61d68,20,47),(0xdd7138a3d1f321c,20,48),(0x91446098ffd1dac,20,52),(0x3eec55d2752fcdd0,21,36),(0x31552fb2751f7434,22,47),(0x7cfca311327fd0a0,23,24),(0x216545d7aa7d718,24,29),(0x212f8b8182276a28,24,32),(0x12b5cdfb1c3484a8,24,38),(0x6a69a4474949398,24,40),(0x1ff2d29c7b7ea0908,24,46),(0x11c734e97d4565428,24,48),(0x197110f1bd514330,24,56),(0x79bb5dbfa8ef0378,25,25),(0x11ea0c7f1b923dd8,25,29),(0x7b84273c5cca8220,25,50),(0x122d1b38698c2d11c,25,51),(0x8e0eae2ace341824,25,53),(0x2e73147eab35ad10,25,56),(0x557dbca2f1959d30,26,49),(0x1ccb9f2c1a71084,26,55),(0x18a1b96d944042f8,27,47),(0x21739bc36803640,28,36),(0x4fe6290007c517f8,29,32),(0x1f762ae93a97e6e8,29,46),(0x1c2d7964cfd94ac0,31,31),(0xf9b1c30ee39bd884,31,45),(0x5f2c540b44ade36c,31,47),(0xd3facec8c1b1e234,31,48),(0x4b0e16cf8c4e69b8,31,50),(0x1bb755561deae05c,31,54),(0x76d879c7eb6e810c,31,56),(0xa99262f7b949b778,32,32),(0x5908a02d81f8098,32,40),(0xc353f9233c15e288,32,46),(0x1e84e95edb0cf64c8,32,51),(0x71301f7fb241b444,32,53),(0x2e80be26d49c247c,32,56),(0x71b7e2cf3150507a,33,45),(0x238a0941f29944a0,33,46),(0x247b64933e30ebc20,33,48),(0x19afc3c22e7b9d8e8,33,51),(0x1156b5e96d8ee4ea0,33,56),(0x53fab331b30dc3c,36,42),(0x112ae08f91b84ace,38,46),(0xad0360528626b60,38,48),(0x4aa0920344807db,39,45),(0x5c2506289cc0242,39,47),(0x8a8fec71abfcb3a,39,48),(0x11e7f9d83797fb18,39,52),(0x85513fe134fed4,39,55),(0x33459938bb5b52a,40,47),(0x581eb0f2e9fc824,40,50),(0x49bbc3b4af8e20c,40,52),(0x224e63cf55140ec6,43,43),(0x867fae261a80118d,45,45),(0xee163a28cf902234,55,55)]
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
theorem conclusion : AffineWireTree.Solves t5424 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5424

namespace W113Vega13.C00.N5425
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5425
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5425.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x361e1628cfb051e,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b02053305320a30052f052e052c021d0210060e1913]⟩,⟨2,0x2ae575aa0134748,0x1001010100120,[.raw 2 0x1f777df 25 0x13102053505330a320530052f052e052d0a240821021d1415]⟩,⟨2,0x6437de7ff658ac4,0x1211011000011,[.raw 2 0x1d75ff5 23 0x53305320a30052f052e052c021d0210060e1913012b02]⟩,⟨2,0x409dd2d5f99f13c,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13402012b02]⟩,⟨2,0x157da9524f341a4,0x110101211001,[.raw 2 0x35ddd7d 27 0x5370f350f30052c0620021e021d021c0419021602151e17013102]⟩,⟨2,0x3fcac2521e05912,0x10120101100,[.raw 2 0x3ddf75f 21 0x137020a310a300a2f052b022102190218040d0f11]⟩,⟨2,0x20b2877e25c169a,0x110101011120,[.raw 2 0x35ddd5f 8 0x12d020404013302]⟩,⟨2,0x3c7f671b8f410a8,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013302]⟩,⟨2,0x4e41077ec3c953a,0x110101011021,[.raw 2 0x35ddd7d 25 0x53505330a320530052f052e052d0a240821021d1415013102]⟩,⟨2,0x2cb326bf156204a,0x1001010110021,[.raw 2 0x1f775fd 8 0x133020404012d02]⟩,⟨2,0xebb671cd214d2e,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020133020404]⟩,⟨2,0x4bf9962f1d0cfe,0x1101001210011,[.raw 2 0x177ddf5 23 0x14310f30052f052b14230221041d021902120f13013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5425.length) := [(0x3cbcc938edf8f78,3,13),(0x6db94b5877d9584,3,14),(0xa471c90b507bb98,3,15),(0x3ba662b9bc597738,6,29),(0x7998d6673ab904,13,22),(0x53cdcdbbdee2e76,13,48),(0x136eed6a2a5e610,13,50),(0x24080bef92f56fe,13,51),(0xd7c14a9ea9b6086,13,53),(0x611b9d83f5840b4,14,31),(0x900e33562512028,14,36),(0x6fe7cc535ec7d82,14,45),(0x9279b05088a51f0,14,47),(0x8fc9d0ea32ed340,14,48),(0x531f92976066858,14,51),(0xfdb48c937b5cfbe,14,52),(0x702dbee4edfcf6a,14,54),(0xfba50e26dc34dc,15,47),(0x38ed22ed0630fc,15,48),(0xc98d6a7d13c272,15,53),(0x322e5236004ce80,20,24),(0x3db1ee238555132,20,55),(0x2cf4ed9d52739d8,22,24),(0x5a466c6f1918700,22,36),(0x261c1a026965c4e,22,47),(0x8bd40d4ac4a35f8,24,29),(0x19e45da2078ec6c,24,31),(0x620aaf905b3b9e0,24,45),(0x9869720c0140566,24,46),(0x51aedf1e74c0b1c,24,47),(0x1dde8506985c8a80,24,48),(0xc09b538fdc73778,24,50),(0xddb90f6d4c93732,24,51),(0x632480e2affe5c4,25,29),(0xb4583ace5bc226,25,50),(0x49c6f8bd979947c,25,53),(0x28309ef8cdedea,26,43),(0x480f6e9336a9e7c,26,49),(0x2e9cfa092f23cd8,29,33),(0x192e51a9c07b5766,29,45),(0x1d321d0174905010,29,47),(0x1c89f41e9cdb7b80,29,48),(0x17442fdac76217e,29,50),(0x8548711d81c3b80,29,52),(0x116c8db2fa712a9c,29,55),(0x3b0b68c99b4be1a,31,43),(0xe99de7a4ec161d8,31,48),(0x5af346b58b0773a,31,50),(0x8b49cca62e7f64,31,55),(0x331d7eca98d34c8,32,47),(0xe0adcee63877c0,32,53),(0x2dde36b19cc6be8,33,45),(0x7b9785090a57318,33,47),(0xdaef14b3827b0d8,33,48),(0xb33ec4d67c8e86e,33,50),(0xd9428115ff52064,33,53),(0x6f23029a4a970c6,33,55),(0x3398da5d5b0ef164,36,43),(0xef6aa1bb2620c6e,36,50),(0x6f9cf760b17d6c,36,53),(0x2f2f29335b48a9,40,55),(0xe1af32e9060d,42,55),(0x1d0e8cafc2d6fcd4,43,43),(0x2d03edff638bce6,43,45),(0x7f7380eb600ca75,43,46),(0x179482235502258c,45,45),(0x11958b7d18170012,45,48),(0x203adaab07cd1f58,45,55),(0x1a7a16e5b872ad5a,47,49),(0x3b37943f2ee4568c,47,50),(0x13373da62336c981,47,52),(0x25a65f820abd1d6d,48,50),(0x439d6a032bc93f0,48,55),(0x66fc86c336c7d92,50,50),(0x25aa3d49fbe38f85,51,52),(0x3df7509ded6e382,54,55),(0x230a03d170ff7e0a,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xb086bbdb7f480,![5,30,6,34,-4,-32,-40,11,1,3,1,20,6]),(0xa64a8a29d440a0,![4,-1,-1,-1,1,1,-1,3,-1,-1,-1,0,-2])]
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
theorem conclusion : AffineWireTree.Solves t5425 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5425

namespace W113Vega13.C00.N5428
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5428
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5428.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x24f4477a615c72a2,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013302]⟩,⟨2,0x5c818ace128a887e,0x110101011021,[.raw 2 0x35ddd7d 23 0x534053305320530052d0421021f021d02190f13013102]⟩,⟨2,0x1feb4871d709c45a,0x110101011201,[.raw 2 0x35ddd7d 6 0x13502013102]⟩,⟨2,0x95c18860deed576c,0x200100111100,[.raw 2 0x3fdf55f 31 0x12b02053423330a322330052f052e052d1e2c01270a24021d140e0a0d691b]⟩,⟨2,0x93a9433ad3aa8250,0x1001010100120,[.raw 2 0x1f777df 23 0x131020534053305320530052d0421021f021d02190f13]⟩,⟨2,0x6d196cdbe7084f66,0x110101002111,[.raw 2 0x35ddfd5 10 0x1350133012d06013602]⟩,⟨2,0x41517b679b20a044,0x200100111000,[.raw 2 0x3fdf57f 22 0x13402012a01290128012701261421141a460e01af11]⟩,⟨2,0x39b41c705452de44,0x100100211000,[.raw 2 0x37dfd7f 22 0x13402012a01290128012701261421141a461501af11]⟩,⟨2,0x5c2f98cb3fd7c98,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020133020404]⟩,⟨2,0x737e0f8f4af6fc,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040133020604]⟩,⟨2,0x3537a4def49e7cbc,0x1001010211000,[.raw 2 0x1f77d7f 23 0x1360205350a340533052d052b0a24021d0615020e0a13]⟩,⟨2,0x51b08b8eeb9663f0,0x1001020111000,[.raw 2 0x1f7f57f 12 0x1360201350131012c022408]⟩,⟨2,0x61ec535764fdb34,0x1200100111000,[.raw 2 0x1fdf57f 14 0x134013101300601350131012c06]⟩,⟨2,0xec71d14c69afed6,0x110101200111,[.raw 2 0x35ddfd5 23 0x5350a340533052d052b0a24021d0615020e0a13013602]⟩,⟨2,0x1392d3396851b468,0x1011010200011,[.raw 2 0x1d77ff5 10 0x133020a04012b020604]⟩,⟨2,0x722476f87f2cd784,0x111021000011,[.raw 2 0x357dff5 12 0x12c02013601350131022408]⟩,⟨2,0x2fc27557615584b0,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13601350131022408012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5428.length) := [(0x55dd6aeac7543058,3,13),(0x13fa8e26d473e3750,12,26),(0x67828ec44efcfac,13,18),(0x4856627a9b076d78,13,22),(0xa2b7d83b3cbf7b06,13,45),(0xabdf21e3f535e81a,13,47),(0x2c5e18c823ad1df9c,13,48),(0x9c7eb7fe8cc112a,13,51),(0x97c1cc0de2c6f7a8,13,52),(0x1ea322e2cf7df280,13,54),(0x25b9b49b6457c444,14,14),(0xdceaabf169d8b28c,14,45),(0x15d90827d63b8a91e,14,47),(0x77c58edd699e231c,14,48),(0x1667d02ee91776fe8,14,51),(0x280ca291ef3956c8,15,22),(0x11138b989395215fe,15,45),(0x6cf57e7139d0dc58,15,51),(0x3a540c0d3f424f78,17,29),(0xbb6ad713f680953c,17,36),(0x77c10a287cdd837a,17,49),(0x751bdb31d8e228dc,18,32),(0x2f2fa89b02f378a8,19,49),(0x13d660d4ffb1efa0,20,24),(0x150ffca24ef57a0a,20,45),(0x9a8ddf5379492558,21,21),(0xcfc4a5572f451eb8,21,36),(0x1a7ff5ec4661fb00,22,31),(0x6fda6f9dbeafa3c0,22,33),(0x3185fbf6b96b200c,22,36),(0x2dd7dc2e0d7f2180,23,29),(0x4643cb8bef574678,23,36),(0x226457e200ea81b4,24,24),(0x2e1c04342b1e2528,24,36),(0x7327429c6f40c0c,24,40),(0xd713b101a156690,24,41),(0x1064cab13563c4098,24,48),(0x10a2d294f44af62b2,24,50),(0x7a68c58a307e2684,25,29),(0xbd5c271129cff5a,25,51),(0x5f9ca9d13d21b31c,25,52),(0x9a793af9d6fe3b92,26,49),(0x78e42264b30953ac,26,51),(0x1b0552b840d44c5a0,26,52),(0xd7c44d9fa5e3510,26,54),(0x9db1af479426702a,27,45),(0x1651374868bd1594,28,32),(0x176fc5d630995e4b0,28,36),(0x1d43c37f7d143e4c,29,29),(0x9ae9540f48807e1c,29,45),(0x12118f6ff70353422,29,46),(0x14172f27fe836d3b8,29,47),(0x90e6193172eba292,29,48),(0x4bea614473d17a82,29,54),(0x18e33af176e12438,31,31),(0x297f6a4d1664cdd4,31,45),(0x9cbb81ed569397e,32,42),(0xcf4254a4bb0e50b2,32,51),(0xf75e75df1fe8aac4,32,52),(0x8b8bed8e420c7b88,33,33),(0xf182ebde341c034a,33,45),(0x1eb96525486d639bc,33,48),(0x1c35ab770ce507a6,33,51),(0x33dea2f629b8fb90,36,39),(0x2ce56bb05e471f2,36,42),(0x24e692604c0ac66c,38,45),(0xae6217411baec48,38,52),(0xadaef03a850a35,39,53),(0x1037c014e8ab22,40,47),(0xe88204c1e249361,40,53),(0xa29084e42d3408e,40,54),(0x2552cef8e20e46b2,41,53),(0x4f0b8f48e018ee54,47,48),(0x11c10c6480f532096,52,53)]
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
theorem conclusion : AffineWireTree.Solves t5428 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5428

namespace W113Vega13.C00.N5429
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5429
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5429.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x20cb4eada0,0x1001210111000,[.raw 2 0x1f7757f 21 0x534053305320530052e021f021d06180f11013602]⟩,⟨2,0x31794c89dc,0x1001010100120,[.raw 2 0x1f777df 23 0x131020534053305320530052d0421021f021d02190f13]⟩,⟨2,0x449b15b3fc,0x110201000111,[.raw 2 0x35fdfd5 21 0x136020534053305320530052e021f021d06180f11]⟩,⟨2,0x688776f840,0x200100111100,[.raw 2 0x3fdf55f 31 0x12b02053423330a322330052f052e052d1e2c01270a24021d140e0a0d691b]⟩,⟨2,0x51c13354,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a040133020604]⟩,⟨2,0xf6ecfdf5a,0x110101011021,[.raw 2 0x35ddd7d 23 0x534053305320530052d0421021f021d02190f13013102]⟩,⟨2,0x1c2669b31e,0x110101011201,[.raw 2 0x35ddd7d 6 0x13502013102]⟩,⟨2,0x101caf4a0,0x1001010100021,[.raw 2 0x1f777fd 8 0x13302012d020404]⟩,⟨2,0x113004d048,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13302012a012901280127012614214620141a01af11]⟩,⟨2,0x14817e9fc0,0x1211011000011,[.raw 2 0x1d75ff5 31 0x53423330a322330052f052e052d1e2c01270a24021d140e0a0d691b012b02]⟩,⟨2,0x79c45c14,0x110100211000,[.raw 2 0x35dfd7f 14 0x134020a04013501330131020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5429.length) := [(0x9aefc61918,2,22),(0x2762c3be5a8,2,52),(0x4efed09538,3,15),(0xd81aba138,12,14),(0x5b19e8e6c,12,26),(0x268ca60c80,13,22),(0x235d158a58,13,24),(0x2a0e5af180,13,29),(0xab717575fc,13,45),(0xbf84861bc4,13,47),(0x15ad75c5cb4,13,48),(0x9837b1c20,14,22),(0x18a67d6f50,14,24),(0x35a359bd8,14,26),(0x2a4a1bdc78,14,31),(0x11fb36e180,14,45),(0x79188ac4a6,14,49),(0x12e777bec0,14,51),(0x21fbfae7dc,14,52),(0x21609e8e88,15,45),(0x2806f2f854,15,49),(0x28852b8678,17,36),(0x3e843b9b84,20,53),(0x5577756288,21,32),(0x208a3c7180,22,33),(0xa2b7609d20,22,36),(0x919568836a,22,49),(0x2962442718,22,50),(0x1bdcd4c218,23,32),(0x180bf56748,23,50),(0x15dc9c54e8,24,29),(0x6dde5ae168,24,36),(0x5eab04676c,24,37),(0x70f887ba4,24,38),(0x420514ae28,24,44),(0x8116ab3ce4,24,45),(0xaaabcc1018,24,46),(0x9ada6ad9c8,24,48),(0x6239203820,24,50),(0xc6b15d4468,24,52),(0xb356d4820,25,25),(0x37669d418,25,29),(0x180bf56748,25,52),(0xfeffd86ea,26,48),(0x17b92c9edc,26,50),(0x67e8cfa74c,26,52),(0x9b775df8,28,36),(0xa0d4f4908,29,32),(0xbbb755c98,29,33),(0x5be2a2a600,29,46),(0x3343bc8f60,29,47),(0x839ba2db0,31,31),(0x12c8ccce20,31,45),(0x168d1f58bc,31,50),(0x2ed83dd900,32,36),(0x2591999c40,32,48),(0xb6612130,32,51),(0x1555aa9aab4,32,52),(0xaedaa7f54c,32,54),(0xf067b4fd8,33,33),(0x63e3e95ec,33,47),(0x54f07b169c,33,48),(0x3aa367ad1c,33,52),(0x2d775148bc,33,54),(0x9f0058094,36,43),(0x97fc6d26dc,36,47),(0xa237d6944,38,50),(0x166db0fd2,40,50),(0xd8a02efe7c,45,45),(0x1f40a1f810,45,52),(0x37db9737c8,47,48),(0x9016493742,47,50),(0x472cb9a3c,48,48),(0x11f17c3ab09,49,49),(0xf4be40fc46,49,51),(0x891c9b75c1,49,52),(0x28a09ed586,50,50),(0x193aba03a44,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5429 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5429

namespace W113Vega13.C00.N5431
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5431
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5431.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1830c063138,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13602012c022404]⟩,⟨2,0x195c1424142,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b02053519331e301e2c01270c0e0a0d550f]⟩,⟨2,0xd826f2e426,0x1001010100120,[.raw 2 0x1f777df 23 0x131020f35053405320a300a21041f021d021c02191913]⟩,⟨2,0x55da97e45c,0x200100111000,[.raw 2 0x3fdf57f 22 0x13402012a01290128012701261421141a460e01af11]⟩,⟨2,0x23e3b9e8c8,0x1011010200111,[.raw 2 0x1d77fd5 12 0x133020a0202060134020604]⟩,⟨2,0x113c4302a12,0x1211011000111,[.raw 2 0x1d75fd5 22 0x12a01290128012701261421141a460e01af11013402]⟩,⟨2,0xf5af509fb2,0x110101011021,[.raw 2 0x35ddd7d 23 0xf35053405320a300a21041f021d021c02191913013102]⟩,⟨2,0xeb7fce9470,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404012c02]⟩,⟨2,0x11a54ba7830,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013302]⟩,⟨2,0x8fd16ee76c,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020133020404]⟩,⟨2,0x1eeacc6c24,0x110101001121,[.raw 2 0x35ddf5d 10 0x12d0200040135020404]⟩,⟨2,0x1272fb448ba,0x111021000011,[.raw 2 0x357dff5 8 0x12c020136022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5431.length) := [(0x2b343fdfb1c,0,15),(0x456572666d0,0,21),(0x3eeda493c8,2,22),(0xc2ee84d4b26,2,51),(0x4bb222d02d0,3,29),(0xdaab8937568,3,50),(0x11abb59cac62,10,45),(0x46254ba215a,13,48),(0x65b9c20ffc,14,14),(0xd6b76c0674,14,31),(0x5c6231ca91e,14,45),(0x1b94d805054,14,47),(0x1c6898e0ea8,14,48),(0xb13d6902,14,52),(0x64fb3d9aa0,15,22),(0x78bd90de5a,17,52),(0x1c3f4dafbf6,17,53),(0x3004ee2ef0,18,25),(0x1f2281a79c8,18,36),(0x73f4cbadfc,21,21),(0xc10d10e07c,21,51),(0x22dda74a44,22,22),(0x1143c84add0,22,31),(0x95c9ea78d0,22,33),(0xdc611705c6c,22,36),(0xc73f7d06de,22,43),(0x36579ece9ec,22,54),(0x64962523d4,23,24),(0x26daed351d4,23,29),(0xd67d3cc3a8,23,32),(0x1c30259a06c,23,52),(0x1ad3fe2a10,24,24),(0x4f8a4c8bf0,24,25),(0x1092478188,24,31),(0x6611a7509c,24,33),(0xf33bf6e2984,24,36),(0x25f95e8cb36,24,45),(0x13299667df4,24,47),(0x40f31a64bf6,24,48),(0x22dcecb0504,24,50),(0x8b7c396268,25,29),(0x7df3a49932,25,48),(0x2d0046224c,25,51),(0x2b69f6aaf06,25,53),(0x28572aefd18,26,48),(0x3713fcc2578,26,54),(0x324bb1cbcf8,27,45),(0xb4de1497c,27,48),(0x40f5116fc4,28,32),(0xcf6469083c,28,36),(0xca70218f44,29,33),(0x3b88913e468,29,46),(0x1c878764520,29,47),(0x2ef4b0ca8e,29,53),(0x1578add5544,29,54),(0x8d1c1a4d34,31,31),(0x1c9415da4dc,32,32),(0x598752c0390,32,36),(0x168ccb98f08,32,45),(0x298feb8aea4,32,52),(0x1c3af3564b8,33,33),(0xf8db7c0cde,33,45),(0xa0102b50a7e,33,48),(0xb2825f11000,33,52),(0x89d9b186ab4,33,53),(0x22e6dc2b1c,36,42),(0xba23d109092,36,45),(0x4bf57333f4,38,48),(0x192cbe711a7,43,43),(0x2047eb58603,43,45),(0x1392601f878,43,48),(0x5f1e3d88e18,43,49),(0x469ff0415a6,43,51),(0x355acf12acf,47,48),(0x2bc8bd35e29,47,50),(0x1432f07c6e1,48,54),(0x2c27aca0b9f,51,54),(0x2047eb58603,52,54),(0xc44c378bc11,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5431 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5431

namespace W113Vega13.C00.N5432
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5432.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x155507d56e93c,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0xd4f6aeb7a776,0x110201000111,[.raw 2 0x35fdfd5 27 0x1360202040a350a3405320530021f021d081804170214020d1e15]⟩,⟨2,0x480254661a68,0x1001010100120,[.raw 2 0x1f777df 23 0x131020a363c3505340a320530052f0228342102174b13]⟩,⟨2,0x1f10ef437af5a,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b023236193519333230322f022803271416280e320d029315]⟩,⟨2,0x2455268f5a26,0x200100111000,[.raw 2 0x3fdf57f 22 0x13402012a01290128012701261421141a460e01af11]⟩,⟨2,0x424467d1c386,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0xcbdfe599ef3a,0x1211011000011,[.raw 2 0x1d75ff5 26 0x3236193519333230322f022803271416280e320d029315012b02]⟩,⟨2,0x2d0937f6ece0,0x1001210111000,[.raw 2 0x1f7757f 27 0xa350a3405320530021f021d081804170214020d1e150136020204]⟩,⟨2,0xc9b88a6712b0,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13302012a012901280127012614214620141a01af11]⟩,⟨2,0x52cd5c876154,0x1001010110021,[.raw 2 0x1f775fd 8 0x133020404012d02]⟩,⟨2,0x47bcae8ab2f6,0x110101011021,[.raw 2 0x35ddd7d 23 0xa363c3505340a320530052f0228342102174b13013102]⟩,⟨2,0x2146e9aa3218,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013502]⟩,⟨2,0x6118266944b2,0x110101211000,[.raw 2 0x35ddd7f 26 0x4b364b344b32192d0328022714213c201e1901e1130133020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5432.length) := [(0x589b8c0bcf810,3,13),(0x11a985d5b6c4,6,18),(0x7c320735f0fd8,6,29),(0x5a8d5226d9c,6,40),(0x4f6a39bda298,13,22),(0x149a8012db380,13,29),(0x1b50475adbfd0,13,47),(0x511f7db690502,13,48),(0x25a8b71a81ac,13,50),(0x1bee93597bed4,13,53),(0xac624ea53180,14,14),(0xb3d7c8f88410,14,24),(0x171cb5395004c,14,31),(0x3502875bcc5be,14,45),(0xf90baa1a838,14,47),(0xc67606ddaf48,14,48),(0x634e03740b30,14,52),(0x15b6bd0101fa6,14,53),(0x11011c5ef1b8,18,32),(0x36be9a5eaa8,18,33),(0x3d9758559c4,20,50),(0x207a69054264,21,47),(0xee9481605e0,22,31),(0x1e5c6eb7a3d4,22,32),(0x17a9e71217344,22,33),(0x11415858a979c,22,36),(0xd4a1fdab8104,23,32),(0x112c98b4c334,23,47),(0x3a7bc4a4e0fa,23,50),(0xa3683026e30,24,29),(0x5573f2374554,24,32),(0x3f9a145e175a,24,38),(0x25bedc448062,24,40),(0x4449767e0fcee,24,45),(0x1a0c2e5ca566c,24,47),(0x32b41e38e3926,24,48),(0x31a701ba0598,24,52),(0x3040e08a41038,24,53),(0x60e8eb8f870e,24,54),(0x17d7bf67e162,25,48),(0x3edf78b982dc,25,53),(0x1ec84490d9984,26,35),(0x66b647d47ae2,26,48),(0x4b76440c29ce,26,52),(0x891f09f17e56,26,53),(0x88d855416994,27,50),(0x146bad40ac16c,28,36),(0x1213dff8db42c,29,47),(0x415890cef37c,31,31),(0xc8da3e826df6,31,45),(0x257cd47d0d40,31,48),(0x23bca04dee64c,31,50),(0x10fa7f6748d4,31,52),(0x161f546f52f82,31,54),(0x1d8aa5314a71c,32,32),(0x1248ad97cd1aa,32,45),(0x3e8c1dfb57e2,32,48),(0x25f0b3e38ec58,32,52),(0x1c3f243244d70,32,53),(0x23725458ed318,32,54),(0xb3c2680782e2,33,45),(0x1129b4d1a789e,33,47),(0x272656aa384ac,33,48),(0x3bc6f4d18887e,33,52),(0x1937a37b65832,33,53),(0x398fd2650956e,33,54),(0x3a3f81e964f7,38,50),(0xe5062e6afb2,40,50),(0x4c0ffd2951e,43,49),(0xef6eaf2ee39e,45,45),(0xbca619ba2a80,45,47),(0x239a44378e4fc,45,48),(0x284e70a1ed205,47,48),(0x14a35944a015e,48,48),(0x479260bfc590,50,50)]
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
theorem conclusion : AffineWireTree.Solves t5432 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5432

namespace W113Vega13.C00.N5437
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5437
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5437.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,65849,0x110101011021,[.raw 2 0x35ddd7d 14 0x1360135012b0224020a0a013102]⟩,⟨2,0x1faf8,0x1001010100120,[.raw 2 0x1f777df 14 0x1310201360135012b0224020a0a]⟩,⟨2,0x2534d,0x110101010021,[.raw 2 0x35dddfd 14 0x1360224020a0601350131012b06]⟩,⟨2,88787,0x1211011000011,[.raw 2 0x1d75ff5 15 0x13501340131012c020b020b012b02]⟩,⟨2,39103,0x1011011200011,[.raw 2 0x1d75ff5 34 0x323519347d2e192c0129042801c824019623281d0a1932163c15320a02de1b012b02]⟩,⟨2,0x2fe59,0x200100111100,[.raw 2 0x3fdf55f 15 0x12b02013501340131012c020b020b]⟩,⟨2,92100,0x111001020011,[.raw 2 0x357dff5 10 0x136020a040133022404]⟩,⟨2,19068,0x111021000011,[.raw 2 0x357dff5 8 0x12c020133022404]⟩,⟨2,97686,0x1001010101120,[.raw 2 0x1f7775f 14 0x1350131012b0601360224020a06]⟩,⟨2,27014,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1310130012b06012c02]⟩,⟨2,37477,0x110101000211,[.raw 2 0x35ddff5 8 0x132020a04013302]⟩,⟨2,54549,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020132020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5437.length) := [(26350,0,0),(51401,0,1),(52072,0,2),(52515,0,3),(51886,0,4),(51608,0,5),(51563,0,6),(52476,0,7),(51963,0,8),(51182,0,9),(51660,0,10),(51870,0,11),(51439,0,12),(0x4ccb7,0,45),(26068,1,1),(51601,1,2),(51398,1,3),(51820,1,4),(51715,1,5),(51849,1,6),(51382,1,7),(51776,1,8),(52048,1,9),(51918,1,10),(51804,1,11),(51735,1,12),(0xb94a8,1,52),(25968,2,2),(51671,2,3),(51586,2,4),(51847,2,5),(52002,2,6),(51805,2,7),(51731,2,8),(51728,2,9),(51699,2,10),(51933,2,11),(51904,2,12),(26299,3,3),(52180,3,4),(51602,3,5),(51628,3,6),(52363,3,7),(52077,3,8),(51441,3,9),(51661,3,10),(51811,3,11),(51434,3,12),(0x2f13f8,3,51),(0x19c8aa,3,53),(26116,4,4),(51655,4,5),(51741,4,6),(51841,4,7),(51933,4,8),(51806,4,9),(51507,4,10),(51645,4,11),(51586,4,12),(0x70cf9,4,47),(0x153251,4,52),(25982,5,5),(51914,5,6),(51651,5,7),(51686,5,8),(51875,5,9),(51750,5,10),(51795,5,11),(52028,5,12),(25933,6,6),(51606,6,7),(51654,6,8),(51856,6,9),(51503,6,10),(51707,6,11),(51997,6,12),(26203,7,7),(52012,7,8),(51337,7,9),(51967,7,10),(51933,7,11),(51505,7,12),(0xb6099,7,52),(25957,8,8),(51661,8,9),(51886,8,10),(51788,8,11),(51600,8,12),(26056,9,9),(51753,9,10),(51682,9,11),(51963,9,12),(0x414db4,9,36),(26280,10,10),(51948,10,11),(51700,10,12),(0x185d34,10,36),(8507,10,40),(0xda7dc,10,47),(0xd4226,10,50),(0x55c92,10,53),(25909,11,11),(51770,11,12),(26074,12,12),(0x64031,13,47),(0x2a836,13,50),(0x2cf73,13,52),(0x477dc,13,53),(0x751fa,14,36),(0x64ed2,14,53),(82907,15,50),(0x1fddd,15,53),(0x23464,16,52),(0x36c55,20,47),(40896,21,46),(0xc6121,22,35),(0x27a05,22,36),(0x45ef0,22,46),(0x5614b,22,49),(0x24f5e,22,53),(49929,23,29),(18491,24,25),(0x35160,24,36),(0xbaad5,24,46),(0x31c65,24,47),(0x70277,24,52),(55991,24,53),(87860,24,54),(74903,26,47),(0x3ccdb,26,52),(3975,27,36),(63649,28,32),(0x53923,28,36),(70993,28,46),(37308,29,32),(8807,29,40),(8689,29,46),(0x36aea,29,47),(0x38e46,29,52),(0x30e0a,29,53),(0x39e9a,31,43),(0x2acfa,31,45),(37229,31,48),(64197,31,53),(0x643b4,32,34),(0x1d138,32,35),(0x4f955,32,46),(48364,33,47),(0x3c1be6,34,51),(63761,35,45),(0x1c8efb,35,50),(0x1c6ee0,36,43),(0xbb063,36,44),(0xa1f3f,36,45),(0x14d5f2,36,52),(47113,40,51),(16999,40,54),(0xf3be8,43,51),(47039,44,53),(0x4934c,45,50),(0x27c53,46,50),(0x4908c,46,54),(0x11ccc0,47,49),(69,49,52),(0x2899c,52,54),(0xa5588,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(40083,![1,-2,0,-2,0,2,3,1,2,2,1,-4,-3]),(1040,![17,-19,40,-14,-37,17,11,7,-15,-18,-8,9,23]),(793,![40,-16,2,34,9,-11,-10,31,12,-23,0,4,-19]),(1650,![3,-5,5,10,16,2,11,-9,-4,4,-40,-10,5])]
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
theorem conclusion : AffineWireTree.Solves t5437 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5437

namespace W113Vega13.C00.N5439
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5439
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5439.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x41c35,0x1001010100210,[.raw 2 0x1f777f7 8 0x131020137020004]⟩,⟨2,0x194ec,0x101201010011,[.raw 2 0x377ddf5 21 0x5320530052f052e052b061d021a02180f11013602]⟩,⟨2,14218,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201310130012c06]⟩,⟨2,2836,0x111021000011,[.raw 2 0x357dff5 8 0x12c020133022404]⟩,⟨2,32461,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1310130012c06012b02]⟩,⟨2,0x26b53,0x110101011201,[.raw 2 0x35ddd7d 8 0x137020004013102]⟩,⟨2,0x3343a,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1310130012b06012c02]⟩,⟨2,16045,0x1011011200011,[.raw 2 0x1d75ff5 35 0x32367d35323401e12e322c0329072802de2402de235a1d14195a16781505bc1b012b02]⟩,⟨2,0x1b498,0x110101000211,[.raw 2 0x35ddff5 8 0x132020a04013302]⟩,⟨2,34391,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133022404012c02]⟩,⟨2,5555,0x1010210101100,[.raw 2 0x1df775f 21 0x1360205320530052f052e052b061d021a02180f11]⟩,⟨2,41174,0x110101011200,[.raw 2 0x35ddd7f 8 0x137020131020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5439.length) := [(1782,0,0),(3651,0,1),(2379,0,2),(3620,0,3),(3099,0,4),(1833,0,5),(1875,0,6),(2094,0,7),(3451,0,8),(2705,0,9),(2129,0,10),(2108,0,11),(2744,0,12),(0x48b41,0,35),(38530,0,47),(0x306606,0,52),(1968,1,1),(2352,1,2),(3617,1,3),(3152,1,4),(1815,1,5),(1820,1,6),(1979,1,7),(3429,1,8),(2824,1,9),(1967,1,10),(2011,1,11),(2847,1,12),(1314,2,2),(2173,2,3),(2465,2,4),(2959,2,5),(2914,2,6),(2688,2,7),(2244,2,8),(2613,2,9),(2734,2,10),(2724,2,11),(2544,2,12),(1846,3,3),(3222,3,4),(1574,3,5),(1869,3,6),(2265,3,7),(3547,3,8),(2864,3,9),(2020,3,10),(2247,3,11),(2785,3,12),(1464,4,4),(2020,4,5),(2156,4,6),(2508,4,7),(3113,4,8),(2720,4,9),(2304,4,10),(2361,4,11),(2752,4,12),(0x58f217,4,43),(0xa0f6f,4,48),(0x436032,4,53),(1697,5,5),(3363,5,6),(2767,5,7),(1761,5,8),(2408,5,9),(3144,5,10),(3093,5,11),(2205,5,12),(1555,6,6),(2859,6,7),(1971,6,8),(2372,6,9),(3064,6,10),(2869,6,11),(2511,6,12),(1533,7,7),(2379,7,8),(2466,7,9),(2743,7,10),(2857,7,11),(2504,7,12),(1700,8,8),(2825,8,9),(2145,8,10),(2242,8,11),(2845,8,12),(1303,9,9),(2532,9,10),(2553,9,11),(2670,9,12),(0xd7680,9,54),(1459,10,10),(2943,10,11),(2447,10,12),(26411,10,28),(1367,11,11),(2743,11,12),(1252,12,12),(99292,13,43),(0x823e8,13,53),(58171,17,54),(3652,18,54),(46123,21,47),(0x45092,22,35),(0x67a7e,22,36),(0x2ae52,22,46),(0x3a260,22,47),(56611,23,29),(0x343d9,24,29),(0xb685a,24,34),(0x264d0,24,35),(0x569f6,24,45),(0xc2811,24,46),(84512,24,47),(4173,25,40),(0x6c307,25,47),(0xc160c,25,52),(0x490a3,26,43),(57327,28,29),(67490,28,32),(0xb753a,28,35),(0xaa160,28,36),(0x1ca10,28,55),(0xcbbcd,29,47),(8430,29,51),(0xa57cc,29,55),(0x496dd,31,47),(0x61408,32,47),(0x7c3c1,32,52),(0x6eb30,33,47),(0x40cdb,33,52),(0x6b616,33,53),(0x61c24,34,47),(0x7575e,34,53),(0xcd829,35,43),(0xebefa,35,48),(0x23933b,35,50),(0xd2d0c,35,52),(0x12fcde,35,54),(0x2b9d4f,35,55),(1887,36,40),(0x30b2cf,36,43),(0x2ed43d,36,52),(0x5855b8,36,55),(10325,40,49),(31097,40,51),(0x1d87b9,43,51),(0x8403c,43,52),(0x75eee,43,53),(0x87e8f,45,50),(0x3eb19,45,55),(47802,46,55),(51175,47,50),(0x141adf,47,54),(0x7e878,48,51),(63618,50,52),(0x70de8,50,54),(0x4d9c4,50,55),(0x1f09e,51,52),(0x6150b,51,54),(0x5b62b,52,55),(0x59861,53,55),(0x113db5,54,54),(0x1a1f18,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1019,![31,-13,-7,-1,4,13,6,21,11,-24,8,-31,-40]),(56499,![3,0,3,1,-2,-1,-2,1,-2,-4,1,3,2]),(1158,![13,23,10,-7,-12,20,7,-40,-8,-1,7,-5,-10]),(75,![36,40,-12,39,21,-34,-28,-15,33,8,-21,-17,8]),(1976,![11,8,-8,-19,5,-30,21,-2,-1,5,-18,40,-38])]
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
theorem conclusion : AffineWireTree.Solves t5439 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5439

namespace W113Vega13.C00.N5441
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5441
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5441.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x283ce1569245cd2c,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b020a380f37053414300a2f0f2c01270a23040e080d3c15]⟩,⟨2,0xf7622c47eac80fa,0x1211011000011,[.raw 2 0x1d75ff5 25 0xa380f37053414300a2f0f2c01270a23040e080d3c15012b02]⟩,⟨2,0xeaee019c61340f2,0x1011211000011,[.raw 2 0x1d75ff5 29 0xa3805370f3614350a3405320f2e14240a1d041b041802172819012b02]⟩,⟨2,0x42c789c34fc50748,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020137020404]⟩,⟨2,0x3fdb1d9ebbe3c6e,0x1001010111200,[.raw 2 0x1f7757f 21 0x133020a380a3705340a32052d0620021f021d1411]⟩,⟨2,0x9f6dbd666ce2f94,0x1001010110021,[.raw 2 0x1f775fd 8 0x137020404012d02]⟩,⟨2,0x3e6a9c986f4aad1e,0x2001010100110,[.raw 2 0x3f777d7 6 0x13102013002]⟩,⟨2,0x1f971042b5b7a32,0x1010210101100,[.raw 2 0x1df775f 21 0x1360205320530052f052e052b061d021a02180f11]⟩,⟨2,0x3a9cc21ecd7a0f8e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133022404012c02]⟩,⟨2,0x588ed0a593e74fa,0x1001010201011,[.raw 2 0x1f77f75 33 0x1370135012b0619380f3714341431142f052b14242220061d04190418020f2d19]⟩,⟨2,0x147a46f53877d2a8,0x1001010100021,[.raw 2 0x1f777fd 8 0x13702012d020404]⟩,⟨2,0x1b46c66a94276d08,0x101201010011,[.raw 2 0x377ddf5 21 0x5320530052f052e052b061d021a02180f11013602]⟩,⟨2,0x1a8b3ebac0e1ec5c,0x1011010000211,[.raw 2 0x1d77ff5 29 0x138020a330a320530052f052e052d142b0a20021f0419021702112819]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5441.length) := [(0xa1de2826d6bb0c6,0,40),(0x44ec83285cf4798,3,31),(0x1d97f1fdbf0113c,13,13),(0x4b88bbe4b835a764,13,35),(0x25f7cbe34d65413a,13,48),(0x50bbf7d50a0b2712,13,51),(0x10a97ef0c2aa7d46,13,52),(0x2692273cb0a6c2c4,13,53),(0x2135b00fff8030e8,14,43),(0x35cd5fb948f66d32,14,47),(0xc8b1d753697558a,14,48),(0x28755f0a42daf306,14,55),(0x2220bc450f216e68,15,35),(0xfca304b3b0291cc,16,47),(0x55e0ceb6e97c5b3c,16,48),(0x620608ab7ca69bc0,16,51),(0x49bf92b20402e372,16,56),(0x127fa6a509b1037c,18,24),(0x2711fb75b894e28,19,52),(0xc859561e934ed16,20,53),(0x613a629398027ac2,22,47),(0x37762ba84ce15cd0,22,53),(0x2719970c0441a4ec,23,29),(0x1df097ee0e41848,23,40),(0x1ca006f708d372f6,23,43),(0x1c22b557b74b55f0,24,24),(0x1b79dcc8ce0a2310,24,43),(0x6ac9bcc7935a0af4,24,45),(0x39bcffb77119e67c,24,48),(0x620318a967189dac,24,53),(0x254da9ec9be0fd0,25,29),(0x9a5d3a47153d35e0,25,52),(0x45561bbfac6019e0,25,55),(0x3c962827d6fc00aa,26,48),(0x327cfbcc80301824,26,52),(0x99a33caf3beec98,29,29),(0x206a641432a4fe9a,29,50),(0x60d05b79972f739c,29,53),(0x56b676c7a2553352,31,43),(0x43a57eb452f07b48,31,54),(0x8ea5c67172cc5842,31,56),(0x48a9849ac936a5c,32,40),(0xde16dc502f4d2578,32,54),(0xa029746a978e4640,32,55),(0x4d388a8c71a32538,33,43),(0x375e064649e85b72,33,45),(0x447fdc782bd76ba,33,55),(0x4fa24a5104c89d8,33,56),(0xc91a3df3ec5ca4c,35,40),(0xb076845e01653b4,36,38),(0xb82195ea4e6e1d0,36,39),(0xe5ef517f10a4b42,36,40),(0x7e927292f67880e,39,47),(0x2174803eac827eb,39,53),(0x395d3a9d9017758,40,53),(0xdea87ab83b95e1b5,43,48),(0xa1f4a452f5f52110,44,47),(0xad2441ff05b141f4,45,45),(0x16720fb0d0cf6274e,45,47),(0x1b0fd716262caf65d,45,48),(0x9f7049c40494141c,45,50),(0x3a1673ceefa49ed5,46,51),(0x11dcffa486806ae7,47,47),(0xda628ee54b2c466d,47,48),(0xc6abb7b0fb7f122e,47,52),(0xccd033df5b27adb0,47,53),(0x11c790101c6f57620,47,55),(0xe721d354655e8940,48,48),(0x1e29130fb3cc4cd58,48,56),(0xae14e6f8d4dcf56,50,52),(0xa4604fc28898e785,50,54),(0x1862fe35751a900c2,50,55),(0x25399493a6fb987,50,56),(0x307d7e70b975b9bb0,51,55),(0x4790116996109f67,53,53),(0x6c3035dd346021a9,53,56),(0x888134711721cf6b,54,54),(0x205bd4ec510db60df,55,56),(0x6e8235662aebcd80,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5441 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5441

namespace W113Vega13.C00.N5442
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5442
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5442.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2c5c4,0x1001010200110,[.raw 2 0x1f77fd7 10 0x131020138020a020006]⟩,⟨2,0x22747,0x200100111100,[.raw 2 0x3fdf55f 15 0x12b02013501340131012c020b020b]⟩,⟨2,9951,0x100100211100,[.raw 2 0x37dfd5f 30 0x12b02463705363c350534052e052c02291a20021d021918150a0a018219]⟩,⟨2,25007,0x110101000211,[.raw 2 0x35ddff5 8 0x132020a04013302]⟩,⟨2,9604,0x111021000011,[.raw 2 0x357dff5 8 0x12c020133022404]⟩,⟨2,36354,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020132020a04]⟩,⟨2,70527,0x101201010011,[.raw 2 0x377ddf5 21 0x538053205310530052f061d021a02180f11013602]⟩,⟨2,85910,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020137020404]⟩,⟨2,61997,0x110101011120,[.raw 2 0x35ddd5f 8 0x12d020404013702]⟩,⟨2,15235,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,51877,0x1211011000011,[.raw 2 0x1d75ff5 15 0x13501340131012c020b020b012b02]⟩,⟨2,50435,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1310130012b06012c02]⟩,⟨2,12024,0x1011011200011,[.raw 2 0x1d75ff5 30 0x463705363c350534052e052c02291a20021d021918150a0a018219012b02]⟩,⟨2,23337,0x110101211001,[.raw 2 0x35ddd7d 10 0x138020a020006013102]⟩,⟨2,0x25b89,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133022404012c02]⟩,⟨2,2572,0x101021010011,[.raw 2 0x377ddf5 8 0x12f020404013602]⟩,⟨2,67839,0x1011010200111,[.raw 2 0x1d77fd5 10 0x137020a020206013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5442.length) := [(28116,0,0),(58462,0,1),(57071,0,2),(57234,0,3),(58255,0,4),(56904,0,5),(57111,0,6),(56374,0,7),(57402,0,8),(57755,0,9),(56614,0,10),(56881,0,11),(58531,0,12),(0x1bc455,0,43),(0x252844,0,52),(0x24cd2,0,56),(27740,1,1),(57137,1,2),(57114,1,3),(56275,1,4),(58248,1,5),(58091,1,6),(57798,1,7),(57402,1,8),(57087,1,9),(57956,1,10),(56791,1,11),(55297,1,12),(28513,2,2),(57101,2,3),(57512,2,4),(57677,2,5),(57740,2,6),(56749,2,7),(57524,2,8),(57597,2,9),(57155,2,10),(56466,2,11),(57076,2,12),(0x116334,2,55),(28597,3,3),(57451,3,4),(57562,3,5),(57595,3,6),(56910,3,7),(57475,3,8),(57562,3,9),(57248,3,10),(56581,3,11),(57023,3,12),(0x445e6,3,32),(0x75a2c,3,44),(0x2b3495,3,51),(28193,4,4),(57339,4,5),(57078,4,6),(58175,4,7),(57036,4,8),(56803,4,9),(57891,4,10),(57876,4,11),(56228,4,12),(0x20c2f,4,24),(28116,5,5),(56171,5,6),(57670,5,7),(56825,5,8),(56800,5,9),(57084,5,10),(58631,5,11),(58435,5,12),(28058,6,6),(57917,6,7),(56755,6,8),(56636,6,9),(57223,6,10),(58916,6,11),(58238,6,12),(28039,7,7),(57661,7,8),(58030,7,9),(56650,7,10),(55889,7,11),(57809,7,12),(28527,8,8),(56924,8,9),(57396,8,10),(57987,8,11),(57434,8,12),(28436,9,9),(57605,9,10),(58244,9,11),(57169,9,12),(0x42f939,9,36),(0x5bacc,9,47),(93034,9,53),(28446,10,10),(56897,10,11),(57961,10,12),(0x70a5c,10,53),(27393,11,11),(56504,11,12),(27561,12,12),(50922,13,24),(0x2139e,13,51),(0x52c8c,14,53),(92826,16,51),(73352,21,55),(0x1abab,22,47),(0x323c0,22,55),(68872,24,24),(84143,24,29),(77325,24,51),(0x9c1f0,24,56),(58055,25,52),(29308,28,47),(41136,28,53),(14921,28,56),(1882,29,29),(0x5d345,29,43),(0x2c2ff,29,47),(0x91924,29,53),(18158,29,55),(0x47613,29,56),(0x2fb94,31,45),(16923,32,40),(0xb88b4,32,43),(0x1acdc,32,54),(0x294ce,33,43),(0x6cfbe,33,45),(76578,33,48),(0x5b23e,33,52),(0x8dd68,33,54),(0x97604,33,55),(0x1ba187,34,50),(0x607d4,35,52),(0x1516c7,36,51),(0x74328,36,52),(41455,43,47),(37103,43,50),(0xdb3c6,43,51),(0xdf6db,43,53),(0xcb30f,44,53),(0x1741ce,45,50),(0x1af67e,45,51),(0x3da19,45,54),(0x66134,47,48),(0x8d7cb,47,50),(0x159d4b,48,51),(0x6c2b2,48,53),(0x230ce,49,49),(40293,49,55),(0x3cc4a,50,52),(0x4cc71,50,54),(0x95af5,50,55),(0x32839f,51,55),(0x38a18,52,52),(3274,52,53),(0xb8015,52,56),(0x119c2e,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(663,![15,-34,-11,-10,-8,32,32,-7,11,10,7,-38,-40]),(19660,![3,-3,1,1,-4,-1,-1,4,-1,-2,2,4,-3]),(342,![34,-28,14,9,-35,-6,-15,40,-12,-24,22,38,-28]),(8628,![2,0,1,4,3,-2,-2,-1,1,3,3,-1,-1]),(441,![21,-2,10,40,25,-19,-25,-9,12,34,29,-14,-11])]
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
theorem conclusion : AffineWireTree.Solves t5442 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5442

namespace W113Vega13.C00.N5444
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5444
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5444.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x9f8b9b2,0x110101011021,[.raw 2 0x35ddd7d 10 0x1360224020a06013102]⟩,⟨2,0x1124e26a,0x1001010100120,[.raw 2 0x1f777df 10 0x1310201360224020a06]⟩,⟨2,0x8c2cee0,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201310130012c06]⟩,⟨2,0xe66a7e,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b0205340a2e052c0a24021c0219041602150a0a1413]⟩,⟨2,0x5185281,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1310130012b06012c02]⟩,⟨2,0x2afff6e,0x111021000011,[.raw 2 0x357dff5 8 0x12c020133022404]⟩,⟨2,0x6de8aa6,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1310130012c06012b02]⟩,⟨2,0x20019dc,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020132020a04]⟩,⟨2,0x218e287,0x210101001110,[.raw 2 0x3dddf57 12 0x12d0201340133012f022208]⟩,⟨2,0x251b1a6,0x110101000211,[.raw 2 0x35ddff5 8 0x132020a04013302]⟩,⟨2,0x1c269e8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133022404012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5444.length) := [(0xf0bda,0,0),(0x1e16f8,0,1),(0x1e196e,0,2),(0x1e1891,0,3),(0x1e173f,0,4),(0x1e18b4,0,5),(0x1e173e,0,6),(0x1e1799,0,7),(0x1e1964,0,8),(0x1e1698,0,9),(0x1e183f,0,10),(0x1e1820,0,11),(0x1e1723,0,12),(0x1ef56ad4,0,46),(0xf09d0,1,1),(0x1e1ce8,1,2),(0x1e1a6d,1,3),(0x1e1a4d,1,4),(0x1e1bb0,1,5),(0x1e14e6,1,6),(0x1e13c1,1,7),(0x1e1ca0,1,8),(0x1e12cc,1,9),(0x1e16d4,1,10),(0x1e1870,1,11),(0x1e1461,1,12),(0xf0996,2,2),(0x1e164a,2,3),(0x1e156d,2,4),(0x1e1243,2,5),(0x1e1b0a,2,6),(0x1e1c13,2,7),(0x1e146c,2,8),(0x1e1c7f,2,9),(0x1e19e0,2,10),(0x1e185e,2,11),(0x1e1a63,2,12),(0xda7e0823,2,36),(0xf0aa6,3,3),(0x4b610b92,3,4),(0x1e14c5,3,5),(0x1e1bed,3,6),(0x1e1d3d,3,7),(0x1e176f,3,8),(0x1e1b28,3,9),(0x6ab83196,3,10),(0x1e1949,3,11),(0x1e19bd,3,12),(0x244a901b,3,29),(0x64f50605,3,48),(0xa6dc1024,3,51),(0x487025d9,3,52),(0x244ff60d,3,53),(0xf09ef,4,4),(0x1e1aab,4,5),(0x1e1d24,4,6),(0x1e1888,4,7),(0x1e0e2c,4,8),(0x1e1cfe,4,9),(0x1e182d,4,10),(0x1e177d,4,11),(0x1e1e6f,4,12),(0xb7e766,4,40),(0xf0ad8,5,5),(0x1e1a29,5,6),(0x1e196a,5,7),(0x1e112d,5,8),(0x1e1cc1,5,9),(0x1e15e7,5,10),(0x1e16cb,5,11),(0x1e1bc8,5,12),(0xf09ee,6,6),(0x1e148f,6,7),(0x1e1bfc,6,8),(0x1e13cc,6,9),(0x1e1512,6,10),(0x1e1751,6,11),(0x1e1498,6,12),(0xf0b21,7,7),(0x1e1f58,7,8),(0x1e1311,7,9),(0x1e1890,7,10),(0x1e18b9,7,11),(0x1e1362,7,12),(0xf0c27,8,8),(0x1e1c58,8,9),(0x1e1e83,8,10),(0x1e1909,8,11),(0x1e18f2,8,12),(0xf0963,9,9),(0x1e1528,9,10),(0x1e1796,9,11),(0x1e1470,9,12),(0xf0c79,10,10),(0x1e1839,10,11),(0x1e13b4,10,12),(0x8917725,10,22),(0x1469910d,10,23),(50684,10,40),(0x7cae27,10,46),(0x1e64c298,10,47),(0xf0bf1,11,11),(0x1e176a,11,12),(0xf0b54,12,12),(0xb2027cd,13,45),(0xb646299,13,47),(0x10ca42d0,13,48),(0x4eddd6f,13,52),(0x427ec51,14,22),(0x23c629b,21,22),(0x14bbc3d,21,46),(0xcc33e10,21,47),(0x3826089,21,49),(0x302d0d9,22,31),(0x16326131,22,35),(0x57e58522,22,36),(0x8897b0b,22,46),(0x25bb6d0b,22,51),(0x494cb1c,22,52),(0xdf027c0,23,53),(0x15b143ef,24,35),(0x149d6b04,24,36),(0x396fa343,24,46),(0x4e8d61c,24,47),(0xdb42541,24,48),(0x12ee17ea,24,52),(0xf35bfcb,24,54),(0x1ddc7a,25,45),(0x7942b79,25,47),(0xe65e888,25,52),(0xd7f5136,26,52),(0xb7e5e99,27,36),(0x21ceb97d,29,36),(0xd904da,29,40),(0x7f52483,29,46),(0x16a99572,29,47),(0x1255085d,29,48),(0xa4e7fe6,29,51),(0x712e1fc,31,47),(0x6d48947,31,52),(0x1ffc708f,32,36),(0x434df,32,40),(0x52b87f,33,36),(0x2d2c8f,33,40),(0x6cbd983,33,46),(0x32a5738,33,47),(0x8199946,33,52),(0xca9d01fd,34,51),(0x4676ae38,35,49),(0x635af48f,35,50),(0x37b4d1d,36,38),(0x24357043,36,45),(0x4db12923,36,51),(0x6f53640e,36,52),(0x3947c15a,36,53),(0x3915133,40,51),(0x3eb8c3a,45,51),(0x1e8d682a,45,54),(0x508527f,46,50),(0x221f554,46,53),(0x23513f32,47,51),(0x39b21e0,48,48),(0x3d5b8ec,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x14e1aa9,![1,1,2,1,-2,-1,-2,1,-2,-4,-2,4,3]),(0x15f42d,![6,4,2,30,-30,-28,-2,24,40,-4,28,7,-21]),(0xb949e,![7,34,-34,-31,-36,-27,32,33,-38,40,19,1,29]),(0x17eb4e,![10,19,-24,38,40,-39,-15,11,10,6,-15,-6,-12]),(0x90777,![13,19,40,13,-29,-38,-12,11,-4,-30,-1,27,21]),(0x555c86a,![3,2,-3,-4,-1,-2,1,3,-4,4,-1,-1,4])]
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
theorem conclusion : AffineWireTree.Solves t5444 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5444

namespace W113Vega13.C00.N5446
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5446
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5446.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x36167,0x1001010100210,[.raw 2 0x1f777f7 8 0x131020137020004]⟩,⟨2,50843,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b0205360a340f2e052c0220021f021d021c041908161915]⟩,⟨2,0x24d42,0x110101011201,[.raw 2 0x35ddd7d 8 0x137020004013102]⟩,⟨2,0x1fe9a,0x101201010011,[.raw 2 0x377ddf5 23 0x5320530052f052e052b061d021a02180f110136020304]⟩,⟨2,7642,0x1010210101100,[.raw 2 0x1df775f 23 0x13602030405320530052f052e052b061d021a02180f11]⟩,⟨2,90808,0x110101000211,[.raw 2 0x35ddff5 25 0x5370a3605341432052d052c0a230221041d04161e15013302]⟩,⟨2,0x33552,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1310130012b06012c02]⟩,⟨2,5651,0x111021000011,[.raw 2 0x357dff5 8 0x12c020133022404]⟩,⟨2,37154,0x210101001110,[.raw 2 0x3dddf57 12 0x12d0201340133012f022208]⟩,⟨2,65028,0x110101011200,[.raw 2 0x35ddd7f 21 0x137020535053405320531052f0219021806160f11]⟩,⟨2,23579,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1310130012c06012b02]⟩,⟨2,5929,0x1011011200011,[.raw 2 0x1d75ff5 25 0x5360a340f2e052c0220021f021d021c041908161915012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5446.length) := [(2359,0,0),(4257,0,1),(4501,0,2),(4612,0,3),(4790,0,4),(4592,0,5),(4643,0,6),(5179,0,7),(4680,0,8),(4448,0,9),(4633,0,10),(4485,0,11),(4397,0,12),(0x36033,0,29),(2221,1,1),(4559,1,2),(4582,1,3),(4681,1,4),(4452,1,5),(4432,1,6),(5235,1,7),(4542,1,8),(4750,1,9),(4390,1,10),(4752,1,11),(4999,1,12),(2309,2,2),(4598,2,3),(4642,2,4),(4569,2,5),(4513,2,6),(4960,2,7),(4553,2,8),(4687,2,9),(4543,2,10),(4647,2,11),(4778,2,12),(2335,3,3),(0x5c6049,3,4),(4635,3,5),(4644,3,6),(0x165465,3,7),(4678,3,8),(4649,3,9),(4666,3,10),(4664,3,11),(4629,3,12),(0x641dd,3,13),(0x720a4,3,15),(0x11f3ae,3,51),(0xe61f5,3,54),(0x22abf7,3,55),(2316,4,4),(4701,4,5),(4743,4,6),(4456,4,7),(4659,4,8),(4619,4,9),(4725,4,10),(4579,4,11),(4484,4,12),(2288,5,5),(4618,5,6),(4911,5,7),(4689,5,8),(4549,5,9),(4648,5,10),(4606,5,11),(4525,5,12),(2332,6,6),(4861,6,7),(4714,6,8),(4606,6,9),(4628,6,10),(4592,6,11),(4607,6,12),(1836,7,7),(4607,7,8),(4411,7,9),(4899,7,10),(4409,7,11),(4074,7,12),(0x16b052,7,47),(2335,8,8),(4665,8,9),(4697,8,10),(4632,8,11),(4635,8,12),(2360,9,9),(4599,9,10),(4816,9,11),(4791,9,12),(2310,10,10),(4558,10,11),(4591,10,12),(2420,11,11),(4981,11,12),(2455,12,12),(0x26e3d,18,54),(65909,22,36),(3048,22,40),(78704,22,45),(80156,22,46),(81132,23,29),(3921,23,40),(53260,23,47),(0x36730,23,52),(0x18928,23,53),(81136,24,29),(0xa9f96,24,34),(0x785dc,24,45),(0x849bd,24,46),(89266,24,47),(0x1a102,24,52),(13485,25,40),(80013,25,47),(0x89eb2,25,52),(80730,25,53),(81274,28,29),(52462,28,32),(0x89f20,28,35),(0xa2725,28,36),(26256,28,45),(11055,28,46),(44790,28,55),(0xd7b7f,29,47),(78112,29,51),(0xb76c5,29,55),(0x29605,31,47),(0x19b09,32,47),(11427,32,50),(46155,32,52),(0xc84b1,33,47),(0x8f146,33,48),(0x6315c,33,52),(0x6c2a1,34,55),(0x61100,35,43),(0x2a01d7,35,48),(0x27cd9f,35,50),(0xfa5a3,35,54),(0x1d763a,35,55),(0x18d7ef,36,43),(0x1ac3c,36,47),(0x19b36,36,48),(0xfa246,36,52),(0x4f5683,36,55),(3336,40,50),(41825,40,51),(93456,43,43),(0x1e9b47,43,51),(0x89095,43,52),(0x6a5f6,45,50),(0x4f928,45,55),(0xbc5c7,47,54),(0xcd93a,47,55),(0x6b28b,48,51),(0x67fc0,48,52),(0x22e45,48,53),(0x69cb2,48,54),(0xc3b8b,48,55),(69294,50,53),(0x2ffb7,50,54),(0x113338,54,54),(0x1f04c6,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(888,![29,-16,-3,0,8,12,8,20,3,-21,12,-28,-40]),(756,![33,-4,18,2,-25,7,-29,13,-10,-40,-7,32,18]),(1051,![17,28,13,-1,-10,9,7,-40,-4,-2,9,-5,-11]),(40782,![2,1,-2,0,2,1,-3,-1,2,1,-4,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t5446 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5446

namespace W113Vega13.C00.N5449
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5449
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5449.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,40580,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b0205360a340f2e052c0220021f021d021c041908161915]⟩,⟨2,0x2170e,0x1001010100210,[.raw 2 0x1f777f7 6 0x13102013902]⟩,⟨2,63970,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x22a6d,0x110101011201,[.raw 2 0x35ddd7d 6 0x13902013102]⟩,⟨2,85837,0x101201010011,[.raw 2 0x377ddf5 29 0xa38053705320a2f052d0a2b02210a1d04180213021223170136020304]⟩,⟨2,59911,0x1011011200011,[.raw 2 0x1d75ff5 25 0x5360a340f2e052c0220021f021d021c041908161915012b02]⟩,⟨2,0x24e49,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2a802,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020138022204]⟩,⟨2,0x21dd9,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133022404012c02]⟩,⟨2,922,0x1011011020011,[.raw 2 0x1d75ff5 8 0x138020a04012b02]⟩,⟨2,5966,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5449.length) := [(7292,0,0),(14309,0,1),(14034,0,2),(14170,0,3),(14560,0,4),(14538,0,5),(14610,0,6),(13644,0,7),(14683,0,8),(14489,0,9),(14462,0,10),(14216,0,11),(15065,0,12),(7429,1,1),(14828,1,2),(14582,1,3),(14015,1,4),(14301,1,5),(14125,1,6),(14874,1,7),(13929,1,8),(14444,1,9),(14171,1,10),(14539,1,11),(13503,1,12),(7322,2,2),(14597,2,3),(14000,2,4),(14546,2,5),(14337,2,6),(14284,2,7),(14252,2,8),(14786,2,9),(14066,2,10),(14322,2,11),(13859,2,12),(7250,3,3),(0x1007d4,3,4),(14444,3,5),(14279,3,6),(14448,3,7),(14285,3,8),(14502,3,9),(14247,3,10),(14344,3,11),(14097,3,12),(0xbda92,3,13),(0x8df60,3,15),(0xf4999,3,29),(0x2815d,3,32),(0xd2979,3,43),(0x363a4e,3,45),(0xe2de0,3,53),(0x1c5b4e,3,57),(7359,4,4),(14381,4,5),(14608,4,6),(13929,4,7),(14709,4,8),(14281,4,9),(14577,4,10),(14298,4,11),(15116,4,12),(7112,5,5),(14148,5,6),(14912,5,7),(14092,5,8),(14060,5,9),(14482,5,10),(14557,5,11),(14063,5,12),(7161,6,6),(14753,6,7),(14311,6,8),(14023,6,9),(14580,6,10),(14520,6,11),(14418,6,12),(6650,7,7),(14871,7,8),(15417,7,9),(13904,7,10),(13878,7,11),(14619,7,12),(7145,8,8),(13874,8,9),(14700,8,10),(14605,8,11),(14532,8,12),(6990,9,9),(14428,9,10),(14673,9,11),(13592,9,12),(0x1f39d,9,22),(0x527fc,9,55),(7234,10,10),(14256,10,11),(14945,10,12),(7108,11,11),(14575,11,12),(7596,12,12),(2569,14,22),(23714,18,22),(53947,22,22),(0x6bf06,22,45),(0xa8067,22,47),(8997,22,50),(0x3b6fd,22,54),(3908,23,28),(85627,23,29),(18885,24,32),(0x61f29,24,43),(0x932c2,24,45),(0x42830,24,51),(73839,24,53),(17530,25,28),(0x42bd1,26,52),(39940,28,32),(0x2c00b,28,35),(0x29a54,28,36),(0x3b99e,28,54),(0x583c7,28,56),(0x1ee31,28,57),(75562,29,29),(0x20ff6,29,32),(0x20316,29,36),(13756,29,46),(0x83541,29,47),(68855,29,50),(96387,29,56),(15652,32,40),(0x3c2e9,32,43),(53081,32,54),(0x22126,32,55),(0x4b133,33,48),(0x260036,35,52),(0x96cae,35,57),(0x1cbf0f,36,52),(11894,40,54),(25175,40,57),(0x9ebd1,43,43),(0x327dc,43,45),(0x89386,43,48),(0x7ff6c,43,51),(0xc7460,44,50),(0x428b4,45,47),(90248,45,48),(0x8f44a,45,50),(0xf36bd,45,54),(2977,45,57),(0x4b1ce,46,53),(0x5e328,47,47),(0x45a4a,47,48),(1523,47,50),(0x117b51,48,51),(0x21797,48,53),(0x68f26,50,52),(0xd41ad,50,53),(0x3ffd21,51,55),(0x4687b,52,55),(0xd6342,52,56),(0x454bb,53,54),(0x3ed65,54,54),(0x802ec,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(61303,![2,-1,-1,0,0,2,2,0,2,-1,0,-4,-4]),(1020,![16,-12,7,1,9,-16,-13,40,-17,-28,11,15,-16]),(77661,![4,2,1,0,-1,1,-1,-3,-2,-1,0,1,0]),(626,![40,21,9,0,-5,15,-15,-29,-17,-12,4,6,-1]),(53098,![2,-3,-2,-1,3,-1,1,-1,1,-2,2,0,4]),(169,![19,-28,-23,-12,26,-5,8,-12,14,-18,17,1,40])]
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
theorem conclusion : AffineWireTree.Solves t5449 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5449

namespace W113Vega13.C00.N5450
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5450
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5450.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1d87baca8953b93b58,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b02053919371e301e2c01270c0e0a0d550f]⟩,⟨2,0x774bfe36c7852bf80,0x101201011011,[.raw 2 0x377dd75 19 0x539052f0421021d021802120a030a0f013602]⟩,⟨2,0x179800244829f7fb60,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020138022204]⟩,⟨2,0x9f42ea9a8e54f14a4,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13302012c022404]⟩,⟨2,0x18165a36c64d94be04,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020132020a04]⟩,⟨2,0x159ca2338ae83f4928,0x111021000011,[.raw 2 0x357dff5 8 0x12c020133022404]⟩,⟨2,0x8975ac58c0026fd44,0x1011011020011,[.raw 2 0x1d75ff5 8 0x138020a04012b02]⟩,⟨2,0xc29e489ccc138e4e0,0x110101000211,[.raw 2 0x35ddff5 8 0x132020a04013302]⟩,⟨2,0x1abfb13896bdbc9e2c,0x110101010121,[.raw 2 0x35ddddd 28 0x3c365535022a7021181d18190a180a150e0e140d01ff150139020304]⟩,⟨2,0x80af4468f67e03e00,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,0x128e69bff5f7120c,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013902]⟩,⟨2,0x113845b2b7ea442918,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩,⟨2,0x159417fa90caf99448,0x1011010200011,[.raw 2 0x1d77ff5 31 0x137020a040a330a320530052f0a2e142b02210a20021f0219021702112819]⟩,⟨2,0x2100d9fe6a7cc8cff8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133022404012c02]⟩,⟨2,0x8e407403d5f434420,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xb0ec62bb0d523e97c,0x110101210101,[.raw 2 0x35ddddd 29 0x53805365a350534052c03281e210a20021d2215320069170139020304]⟩,⟨2,0xb15778a9de3bd8,0x110101211101,[.raw 2 0x35ddd5d 28 0x1af3501af32022a172801a02101a0205a1a4616461504bf13013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5450.length) := [(0x158b471fb3afa11848,3,38),(0x737a323d86717da14,9,38),(0x4aa83d4f6ebcddde20,13,48),(0x29160c255caae3ef18,14,22),(0x61c696a5a868540414,14,47),(0x37123572def62bd268,14,48),(0xcbeb22930ecfc43ec,14,50),(0x1c9584f3363ab02454,14,57),(0x29de2cc1d1684eb58,15,22),(0x1ad82b9c381b72f214,15,48),(0x5f807914db0c054218,17,53),(0x2251da901f68b69d90,18,51),(0x7e9c62f5ad1803b4,18,52),(0x423ade165535c00a0,21,28),(0x1004206362840efdc,21,52),(0x53ad97120b9460ed1c,21,57),(0x1959899f24d3425340,22,22),(0x84798ab26fbdb34b8,22,26),(0x26872c08dcd52dafa0,22,31),(0x1c0af9d072a10bc728,22,43),(0x11f6026a63b1ea3c40,22,53),(0x1558ce92f3481fb280,23,29),(0xa23ef52481b027fd8,23,52),(0x2d357f71d1f33e82c8,24,24),(0x7d83c154e3e2e1dd8,24,28),(0x8f35025df1e4bd878,24,29),(0x16a544ac5058456668,24,32),(0xfb9006ed5d17dfa30,24,51),(0xd65022f26fa0d6208,25,28),(0xeff821fe7de289a90,25,29),(0x443fad7cd8e371d224,25,48),(0x788365cead63082000,25,57),(0x3e7a0688c8977eb614,26,43),(0x942856f3ced2732ff0,26,48),(0x305f1a5548f39f4742,26,57),(0x13a858ff56acede740,27,47),(0x1b0bb8a0d3432af9cc,27,54),(0x80a177d6807c83fd8,28,31),(0x1bd5fb3f254a6db4a8,28,32),(0xae5bc8a955df679e0,28,33),(0x127e6024e25d444ddc,28,50),(0x40dacba27f29dc5460,28,56),(0x294a15fcae23c6e1b4,29,46),(0xadcbb2c9321b2f27c,29,51),(0x4d76757fec2ea8218,29,57),(0x13671151f33ea49430,31,54),(0x6a357fb05ff86f2c0,32,40),(0x53c586c291edbd4d4,32,43),(0x7f3b24ad9c082b418,32,53),(0x3f8830343b765e8dcc,32,54),(0x6fb6dfd9224ea8994,32,57),(0x22b5d9251ff3f9727c,33,43),(0x55a9a70ad0791f92bc,33,48),(0x984c122561b7f5c104,33,57),(0xa21eff00f8bc85e2,38,43),(0x7c3c8a04076c8d6a8,38,45),(0x3d26954f49d8eb25c,38,47),(0x90173d1854a1b980c,38,48),(0x37b4662a52d192324,38,50),(0x2e3014280841f613c,38,54),(0x34ccacb61fe4f86b1,38,57),(0x45470b8353ce83378,39,50),(0x3adb8a7c555208ec4,40,45),(0xe59b76880fd368d6,40,48),(0x72b7c80e377052b0,40,54),(0x12e6add7cc65a5820,42,52),(0x2a74c8c748236c92,42,53),(0x3cc0f52d4045ba082e,44,47),(0xb535d2716803e13dfa,45,45),(0x6eaf83aa1f6d1f9d6a,45,50),(0x6d3b99a5936c745404,45,54),(0x2abd3806d5f062018bb,51,57),(0x5ef0c61db5f412764e,54,54)]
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
theorem conclusion : AffineWireTree.Solves t5450 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5450

namespace W113Vega13.C00.N5451
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5451
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5451.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x199818eba717a3e92,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020137020404]⟩,⟨2,0x7d69630af2c3e0be,0x110101210100,[.raw 2 0x35ddddf 30 0x23363c35012a01260a2134200e1d0e190a15040e0a0d019b170137020304]⟩,⟨2,0x38f14c2ccc63a6ca,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,0x1d16bab33e847b5c,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b0205360a340f2e052c0220021f021d021c041908161915]⟩,⟨2,0x15d87b6ddb32c2f2a,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b02053805370a30052f052e052c0214040e040d1913]⟩,⟨2,0x12d2fadefd1e2845c,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020132020a04]⟩,⟨2,0x13d72633531de462,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1310130012b06012c02]⟩,⟨2,0xfed685c283b0740,0x1010210100100,[.raw 2 0x1df77df 23 0x1360205320530052f052e052b061d021a02181e030f13]⟩,⟨2,0x6dd38bcb9ee55d9c,0x101201010011,[.raw 2 0x377ddf5 23 0x5320530052f052e052b061d021a02180f110136020304]⟩,⟨2,0xe3fb7730f9c0ac24,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133022404012c02]⟩,⟨2,0x3a0c59ac5b33e292,0x110101200011,[.raw 2 0x35ddff5 17 0x14370534052d0620021f021d0a0d013302]⟩,⟨2,0xbe12a772d1211fca,0x2001010100110,[.raw 2 0x3f777d7 6 0x13102013002]⟩,⟨2,0x203ef81c1eacbff6,0x2001010101110,[.raw 2 0x3f77757 10 0x1370133012d06013402]⟩,⟨2,0x44de03354a22a2fa,0x1001010201011,[.raw 2 0x1f77f75 30 0x13702030423363c35012a01260a2134200e1d0e190a15040e0a0d019b17]⟩,⟨2,0x15a64ed3ec9a616c,0x1011010200011,[.raw 2 0x1d77ff5 31 0x137020a040a330a320530052f052e052d142b0a20021f0419021702112819]⟩,⟨2,0x5abad2ef24df45e6,0x1011011200011,[.raw 2 0x1d75ff5 25 0x5360a340f2e052c0220021f021d021c041908161915012b02]⟩,⟨2,0xa75f4520d61a3766,0x111021000011,[.raw 2 0x357dff5 8 0x12c020133022404]⟩,⟨2,0x30b353f755da394a,0x1001010100021,[.raw 2 0x1f777fd 8 0x13702012d020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5451.length) := [(0xb5e53f137ce4f24,3,24),(0x51b853703cf28cee,3,38),(0xf4f7f2b6abfd5358,6,29),(0x16dd8f3252ed950a6,13,48),(0x24ef852d6da518ca2,14,45),(0x211485b5c7bb77530,14,47),(0x1290fe5155dff78e6,14,48),(0x13ac1028d6d97c026,14,52),(0x2b9bf720a9fc7a0dc,14,55),(0x117b7794554c4daa,14,56),(0x1ae364eea955b75ac,15,48),(0x2e4366701fddad486,16,51),(0x3224d468f477c118,17,29),(0x4aea8d6ebf9b49d4,18,51),(0x18756f285aee7cb28,18,53),(0x2b7bd81d6b73f6d8,21,47),(0x256bf8a5e4fa9f038,21,54),(0xf687dd06a2e0fd26,21,55),(0x5ca7a58e2b78065c,22,22),(0x1782fc3f742b6c10,22,24),(0x35d6a441474ebdb0,22,31),(0x237676cbcb3769602,22,47),(0x9282ee0e7d7c998c,22,48),(0xcbe79ea3784a2bd0,22,54),(0xabbd97d8645deebc,23,23),(0xae0d254ec6f888b8,23,29),(0x1bd20909a5cf1cc,23,40),(0xd34b6b2ae898854e,23,54),(0x104c6268c0c1a89d0,24,24),(0x28d82bf8edb9c53f6,24,45),(0x3334d1e13de75f2cc,24,56),(0x59d944dd1f75d46e,26,48),(0x143f60638ef2deb96,26,56),(0x16a65db5863fb5154,27,47),(0x154fdb3c32e36c8e4,27,48),(0x3093cdad4285a8e8,29,29),(0xeea99bd8f8ff44f0,29,32),(0x8a13c0fd77ae4af0,29,33),(0x58c5daf16c41e072,29,45),(0x38d9856563e3243a8,29,46),(0x326cc7673bcdc43c,29,50),(0x151efff186a410cde,29,51),(0xeb3eb120794bfb2a,30,52),(0x556ba7634ba804992,31,45),(0x1c7da5073169cb8,31,47),(0xd3a820285360673e,31,50),(0x116af0a31228340f4,31,54),(0x36109198dafb737ac,31,56),(0x1f6d2cd861f5f4ba,32,40),(0x32f0c00cc5bcb97fe,32,46),(0x6e98906f5eb9c1ce,32,52),(0x3cd190de76cbe8c32,32,56),(0x58bd64cfbc7469c32,33,48),(0x5a09983096650f41a,33,55),(0x356d0384b0a09bfe8,33,56),(0x15c4ae9ec1687d70c,34,51),(0x99e83ce97b76b9f6,35,53),(0x3786566b4291c109,39,52),(0x948fff002c844b35,43,43),(0x23d718cb437678b1b,43,51),(0x30a261394980fbdce,44,47),(0x2b567261196ae2a30,45,45),(0x10afdb5c89c7ee1f3,45,50),(0xb7283689e6703330,45,54),(0x64c69ce2f5cf8735,46,46),(0x289151547b6b57913,47,54),(0x4533b0f12fbcf35f,50,50),(0x5f6397b834499174,50,54),(0x6f52fdac07fcdfc35,50,55),(0x57887699121a32642,50,56),(0xae9ef2e43a32d9d2d,51,55),(0xaf03d98244c00938,53,56),(0x102345d6b8b1cf3dc,54,54),(0x6ebf39413bff59f09,54,56)]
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
theorem conclusion : AffineWireTree.Solves t5451 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5451

namespace W113Vega13.C00.N5454
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5454
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5454.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,75835,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x1c614,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201310130012c06]⟩,⟨2,0x286ba,0x1001010100120,[.raw 2 0x1f777df 14 0x131020136013401300224020a0a]⟩,⟨2,73538,0x1001010101120,[.raw 2 0x1f7775f 14 0x134013101300601360224020a06]⟩,⟨2,46036,0x110101011021,[.raw 2 0x35ddd7d 14 0x136013401300224020a0a013102]⟩,⟨2,0x24736,0x110101011201,[.raw 2 0x35ddd7d 8 0x135020004013102]⟩,⟨2,94419,0x101001020011,[.raw 2 0x377dff5 10 0x1360201330224020a06]⟩,⟨2,0x19145,0x111001020011,[.raw 2 0x357dff5 10 0x136020a040133022404]⟩,⟨2,29155,0x110100211100,[.raw 2 0x35dfd5f 10 0x135022204012e020004]⟩,⟨2,14328,0x110101011200,[.raw 2 0x35ddd7f 8 0x135020131020004]⟩,⟨2,50165,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1310130012c06012b02]⟩,⟨2,64016,0x110101000211,[.raw 2 0x35ddff5 8 0x132020a04013302]⟩,⟨2,18676,0x111021000011,[.raw 2 0x357dff5 8 0x12c020133022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5454.length) := [(21481,0,0),(43850,0,1),(43836,0,2),(43422,0,3),(42821,0,4),(43302,0,5),(44072,0,6),(43375,0,7),(43696,0,8),(43895,0,9),(43964,0,10),(43331,0,11),(44159,0,12),(0x1382b7,0,48),(21840,1,1),(43454,1,2),(43616,1,3),(43793,1,4),(43486,1,5),(43310,1,6),(43541,1,7),(43396,1,8),(43383,1,9),(43432,1,10),(43679,1,11),(43239,1,12),(21789,2,2),(43496,2,3),(43603,2,4),(43696,2,5),(43442,2,6),(43585,2,7),(43397,2,8),(43372,2,9),(43538,2,10),(43663,2,11),(43309,2,12),(0x37ac1,2,48),(21809,3,3),(43546,3,4),(43452,3,5),(43557,3,6),(43535,3,7),(43617,3,8),(43629,3,9),(43510,3,10),(43526,3,11),(43609,3,12),(0x8fb6b,3,43),(0x95d83,3,53),(21377,4,4),(43273,4,5),(44126,4,6),(43396,4,7),(43796,4,8),(44084,4,9),(44033,4,10),(43303,4,11),(44312,4,12),(0x28a42e,4,48),(21794,5,5),(43818,5,6),(43495,5,7),(43632,5,8),(43675,5,9),(43720,5,10),(43441,5,11),(43793,5,12),(21545,6,6),(43699,6,7),(43390,6,8),(43205,6,9),(43172,6,10),(43679,6,11),(43017,6,12),(21770,7,7),(43606,7,8),(43673,7,9),(43643,7,10),(43488,7,11),(43742,7,12),(21782,8,8),(43472,8,9),(43388,8,10),(43591,8,11),(43394,8,12),(21667,9,9),(43211,9,10),(43630,9,11),(43161,9,12),(0x2910ba,9,36),(0x24cda,9,46),(21609,10,10),(43655,10,11),(43069,10,12),(55222,10,40),(0x124fdd,10,48),(21742,11,11),(43736,11,12),(21479,12,12),(0x6ae06,13,47),(0x4f008,13,48),(0x37a09,13,50),(39873,14,22),(0x144783,14,36),(0x2c2d2,14,45),(16,14,46),(1986,14,47),(0x21742,14,52),(0x3730c,15,52),(0x3871f,22,35),(2663,22,40),(0x5dd33,22,44),(64808,22,45),(71185,22,46),(0x41c13,22,47),(0x1925f,23,54),(39644,24,35),(0x6e4c5,24,36),(8322,24,40),(68205,24,45),(0x56def,24,46),(0x29b24,24,47),(6487,25,40),(0x5d1a5,25,47),(0x2626b,26,48),(0x245ee,27,48),(24562,29,36),(0x46de3,29,46),(0x9c714,29,47),(0x35b21,29,48),(0x544c8,29,53),(15294,31,47),(92403,32,48),(7701,32,51),(10797,33,47),(0xf4d84,34,46),(0x56b5e,34,53),(0x1de9d4,35,50),(15049,35,51),(0x126fca,35,53),(0x28858,36,40),(0x132283,36,43),(0x5b26a,36,47),(0x23ae9d,36,50),(0x3ccabd,36,53),(0x71d6c,36,54),(2513,38,52),(22434,40,46),(63359,40,51),(23326,40,53),(0x6574a,43,43),(0xb4fec,43,51),(0x39a22,43,52),(0x29a89,44,53),(4063,45,51),(0x6fe94,45,53),(0x3a122,46,49),(0x3eb59,46,50),(0x1d9493,47,53),(0x4b71f,48,51),(0x94059,48,53),(16382,48,54),(0x82391,49,52),(0x20750,53,54),(0x34476,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1cc9d,![0,0,1,1,-2,-1,-2,2,-2,-2,-1,4,3]),(795,![18,-39,35,-37,-20,40,22,4,-13,-18,19,2,-2]),(644,![33,-15,-11,3,40,14,-29,9,-9,-22,-24,11,-34])]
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
theorem conclusion : AffineWireTree.Solves t5454 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5454

namespace W113Vega13.C00.N5455
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5455.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x24d3b,0x110101011201,[.raw 2 0x35ddd7d 8 0x135020004013102]⟩,⟨2,68662,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b020a360530052f052e0a23041d0219021602150f13]⟩,⟨2,51397,0x1010210101100,[.raw 2 0x1df775f 21 0x1360205320530052f052e052b061d021a02180f11]⟩,⟨2,0x356de,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1310130012b06012c02]⟩,⟨2,0x3712f,0x1001010100210,[.raw 2 0x1f777f7 8 0x131020135020004]⟩,⟨2,72213,0x101201010011,[.raw 2 0x377ddf5 21 0x5320530052f052e052b061d021a02180f11013602]⟩,⟨2,0x1f02f,0x110101000211,[.raw 2 0x35ddff5 8 0x132020a04013302]⟩,⟨2,17618,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133022404012c02]⟩,⟨2,58554,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1310130012c06012b02]⟩,⟨2,9260,0x111021000011,[.raw 2 0x357dff5 8 0x12c020133022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5455.length) := [(1696,0,0),(3918,0,1),(3299,0,2),(3807,0,3),(4313,0,4),(3827,0,5),(3507,0,6),(3681,0,7),(3245,0,8),(4442,0,9),(3439,0,10),(3260,0,11),(3315,0,12),(37181,0,29),(0x19969b,0,35),(0x11168d,0,36),(0xd72a0,0,47),(0xe2a77,0,48),(1669,1,1),(3197,1,2),(4267,1,3),(4715,1,4),(3923,1,5),(3811,1,6),(3195,1,7),(3938,1,8),(4143,1,9),(5079,1,10),(2854,1,11),(2793,1,12),(1532,2,2),(3807,2,3),(4253,2,4),(4152,2,5),(3670,2,6),(3907,2,7),(3472,2,8),(4677,2,9),(4228,2,10),(3055,2,11),(3595,2,12),(1154,3,3),(3243,3,4),(3652,3,5),(5762,3,6),(2566,3,7),(4409,3,8),(4409,3,9),(5186,3,10),(2231,3,11),(1692,3,12),(0x7627e,3,34),(1134,4,4),(2363,4,5),(4729,4,6),(4203,4,7),(4120,4,8),(2964,4,9),(4190,4,10),(3591,4,11),(2613,4,12),(0x4723b,4,47),(0x6aa575,4,48),(1402,5,5),(3543,5,6),(4609,5,7),(3531,5,8),(2447,5,9),(2787,5,10),(4800,5,11),(5191,5,12),(606,6,6),(4560,6,7),(2535,6,8),(3733,6,9),(2402,6,10),(4821,6,11),(4162,6,12),(750,7,7),(4582,7,8),(3183,7,9),(3752,7,10),(3355,7,11),(4222,7,12),(1477,8,8),(4306,8,9),(2754,8,10),(3949,8,11),(3730,8,12),(837,9,9),(4098,9,10),(4699,9,11),(4231,9,12),(1335,10,10),(4299,10,11),(2838,10,12),(0x12b893,10,48),(0x35e93,10,52),(1330,11,11),(3635,11,12),(1682,12,12),(81205,13,47),(27803,13,48),(0x84432,13,52),(62598,14,52),(0x2b18b,21,48),(0x226c8,22,45),(0x3eb3c,22,46),(58255,23,29),(0x1c054,23,43),(0x13b35d,24,34),(0x8fbc4,24,45),(0x6fd46,24,46),(0x638a1,24,47),(11843,25,40),(0x2dbf1,28,35),(0x5e3a8,28,36),(62445,28,46),(0xa065e,29,47),(96265,29,48),(0x24929,29,50),(0x58695,29,52),(0x6c11c,29,53),(0x522e5,32,48),(0x410a3,32,50),(0x7c440,33,47),(0xe355a,34,52),(0x1aaaa6,34,53),(0x179aa1,35,43),(0x173cc9,35,48),(0x20c5ad,35,50),(0x1bef7,35,53),(24338,36,40),(0x6b7c6,36,47),(3906,36,48),(0x47b130,36,53),(13742,40,49),(3078,40,50),(15958,40,51),(45758,40,53),(9519,43,43),(71936,43,46),(0x9dbbc,43,51),(0xbaa3c,43,54),(0x2ef57,45,50),(0x2af96,45,52),(0xa91c9,45,53),(0x40acf,46,53),(7910,47,47),(0x406fb,47,53),(0x466eb,48,48),(0x501f8,48,50),(0x6f0ec,49,52),(0x1fd97,49,54),(0x2292c,50,54),(0xfa44d,51,54),(0x11c7a6,52,53),(0x2b9be,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(8673,![3,-3,0,-2,1,3,1,2,-1,-3,2,-2,-4]),(16,![13,13,1,35,10,-26,-38,40,-21,-25,-5,24,-16]),(12,![10,-30,-1,-23,-22,29,-13,16,0,-28,-36,30,40]),(360,![27,30,29,-7,-40,-9,8,-14,-1,-26,19,0,4]),(807,![15,-23,-11,-34,-4,29,26,-2,17,6,29,-22,-40]),(464,![40,21,2,29,11,-3,-6,-15,-17,-16,17,5,-28]),(1317,![16,3,11,-9,-40,-27,24,15,15,-35,15,13,12]),(312,![14,-30,-3,-1,25,24,-12,-39,29,-40,2,11,35]),(31640,![2,0,-2,-1,3,0,-1,1,2,-2,0,-1,-4]),(354,![25,-4,-19,-9,30,3,-7,11,16,-16,-4,-14,-40]),(430,![16,-9,5,23,-5,7,-40,25,-12,-21,-28,34,9]),(952,![13,11,24,-13,-5,1,10,-40,13,-32,-16,16,-4]),(1777,![20,2,5,5,-28,-19,18,19,-11,-16,40,19,-20]),(158,![14,-25,-10,32,32,2,-3,-24,8,-20,40,-1,35])]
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
theorem conclusion : AffineWireTree.Solves t5455 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5455

namespace W113Vega13.C00.N5457
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5457.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x22186,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201310130012c06]⟩,⟨2,53196,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b020a3505300a2e021f021c021904151e0a1911]⟩,⟨2,21158,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1310130012b06012c02]⟩,⟨2,49625,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133022404012c02]⟩,⟨2,23763,0x110100211100,[.raw 2 0x35dfd5f 31 0x12b020a041e3514320f300a2f282e1423021f021c06190817041608155f19]⟩,⟨2,71944,0x110101010021,[.raw 2 0x35dddfd 14 0x1360224020a0601340131013006]⟩,⟨2,71702,0x1001010100120,[.raw 2 0x1f777df 14 0x131020136013401300224020a0a]⟩,⟨2,83100,0x1001010101120,[.raw 2 0x1f7775f 14 0x134013101300601360224020a06]⟩,⟨2,87471,0x110101011021,[.raw 2 0x35ddd7d 14 0x136013401300224020a0a013102]⟩,⟨2,70461,0x111001020011,[.raw 2 0x357dff5 10 0x136020a040133022404]⟩,⟨2,22223,0x1001011200011,[.raw 2 0x1f75ff5 31 0x1e3514320f300a2f282e1423021f021c06190817041608155f19012b020a04]⟩,⟨2,97716,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1310130012c06012b02]⟩,⟨2,3474,0x1001010121100,[.raw 2 0x1f7775f 10 0x1330201360224020a06]⟩,⟨2,65021,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020132020a04]⟩,⟨2,13996,0x110101000211,[.raw 2 0x35ddff5 8 0x132020a04013302]⟩,⟨2,86586,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,38908,0x111021000011,[.raw 2 0x357dff5 8 0x12c020133022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5457.length) := [(10257,0,0),(21744,0,1),(20865,0,2),(21857,0,3),(20999,0,4),(19773,0,5),(21639,0,6),(22476,0,7),(21521,0,8),(22219,0,9),(21415,0,10),(21410,0,11),(21393,0,12),(0x3e843,0,32),(0x26bc0,0,45),(0x5b288,0,46),(10399,1,1),(22134,1,2),(21148,1,3),(20612,1,4),(21858,1,5),(21788,1,6),(20916,1,7),(21244,1,8),(21017,1,9),(21178,1,10),(21437,1,11),(21803,1,12),(10194,2,2),(21807,2,3),(22592,2,4),(20936,2,5),(20581,2,6),(21309,2,7),(21517,2,8),(21257,2,9),(21879,2,10),(21024,2,11),(20112,2,12),(10486,3,3),(21960,3,4),(23081,3,5),(20524,3,6),(19812,3,7),(21063,3,8),(20160,3,9),(21471,3,10),(21057,3,11),(20727,3,12),(0x2c0db,3,24),(0x877c1,3,43),(0x2939d,3,48),(9535,4,4),(20791,4,5),(22885,4,6),(22027,4,7),(20930,4,8),(22185,4,9),(21077,4,10),(21786,4,11),(22909,4,12),(9780,5,5),(21828,5,6),(22623,5,7),(21397,5,8),(22596,5,9),(22053,5,10),(21427,5,11),(21178,5,12),(10143,6,6),(20687,6,7),(21148,6,8),(20678,6,9),(20890,6,10),(21069,6,11),(20647,6,12),(0xd116d,6,53),(10192,7,7),(21426,7,8),(20288,7,9),(20811,7,10),(21206,7,11),(21245,7,12),(10896,8,8),(21138,8,9),(21730,8,10),(21168,8,11),(21060,8,12),(10199,9,9),(20795,9,10),(21268,9,11),(21223,9,12),(0x540fab,9,36),(11056,10,10),(21007,10,11),(20686,10,12),(89950,10,23),(0xd0c1b,10,36),(36465,10,40),(0x14abeb,10,47),(54443,10,50),(10615,11,11),(21256,11,12),(10499,12,12),(0x6c5d8,13,48),(15337,14,14),(0x1db95,14,22),(12644,14,31),(87532,14,45),(0x2567f,14,46),(98542,14,47),(87010,14,50),(57519,15,45),(0x28cbd,15,48),(20013,15,50),(99678,21,47),(0x35ca9,21,53),(11879,22,22),(29281,22,31),(0x45d2b,22,35),(0x3001c,22,45),(1190,23,40),(0x2dd67,24,32),(12903,24,40),(87766,24,46),(79452,24,47),(0x401ab,24,48),(97137,24,51),(0x4ed21,24,54),(6000,25,40),(54606,28,36),(97451,29,36),(0x512b2,29,46),(0x5eed5,29,47),(0x40971,29,48),(22522,29,54),(0x27b15,31,45),(0x2c212,32,32),(98578,32,43),(0x1b081,32,52),(0x5237a,32,53),(13798,33,40),(0x5f1e2,33,48),(0x260b5,34,36),(0x126f0c,35,50),(0x75df9,36,43),(0x674d8,36,48),(0x19fb69,36,50),(3759,38,52),(27631,40,51),(0x76c4f,43,45),(0x3b4bc,43,48),(0x8d109,43,51),(28877,45,47),(0x4f332,45,51),(0x43142,48,52),(0x2a561,49,50),(0x3148b2,51,53),(0xb672d,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(391,![18,-27,37,-9,-40,25,21,-12,-3,-8,-6,6,28]),(72641,![2,0,1,2,-1,-1,-4,3,-2,-3,-1,4,0]),(533,![27,-1,-5,-33,34,40,-27,-34,-2,-32,-9,-7,-15]),(504,![20,-3,-4,-34,-17,-15,-8,25,40,-4,14,-7,-8]),(425,![12,-1,-20,-27,13,-14,10,13,-14,12,-40,8,29]),(7008,![2,4,-2,-2,-2,0,1,-1,-4,0,4,0,1])]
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
theorem conclusion : AffineWireTree.Solves t5457 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5457

namespace W113Vega13.C00.N5459
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5459
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5459.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x16438a8aa30,0x1010210101100,[.raw 2 0x1df775f 27 0x136022d372d320f2f052b012914241e1d021916180613020d7d17]⟩,⟨2,0xe197c152b40,0x1001010100120,[.raw 2 0x1f777df 10 0x1310201370224020a06]⟩,⟨2,0x39eacbb08d8,0x110101011021,[.raw 2 0x35ddd7d 10 0x1370224020a06013102]⟩,⟨2,0xdac8e4a644,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b02053605350530052e052c0220021d0219021602150f15]⟩,⟨2,0xf20fa154512,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201310130012c06]⟩,⟨2,0x9317467a8e,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020132020a04]⟩,⟨2,0x575aff2fea0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133022404012c02]⟩,⟨2,0x11016464bd6,0x101001012011,[.raw 2 0x377ddf5 6 0x13702013602]⟩,⟨2,0x1657c349a38,0x101021010011,[.raw 2 0x377ddf5 8 0x12f020404013602]⟩,⟨2,0x1c950991332,0x101201010011,[.raw 2 0x377ddf5 27 0x2d372d320f2f052b012914241e1d021916180613020d7d17013602]⟩,⟨2,0x135c7f41450,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1310130012c06012b02]⟩,⟨2,0x73db90e194a,0x110101000211,[.raw 2 0x35ddff5 8 0x132020a04013302]⟩,⟨2,0xde3ab304f4,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0x93e0df0974,0x111021000011,[.raw 2 0x357dff5 8 0x12c020133022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5459.length) := [(0x444189c4d06,2,46),(0x500e9cb842,13,45),(0x977f98864d4,13,47),(0x170febe44898,13,48),(0xa4c832c1c06,13,55),(0xd18ac3a8eb0,14,45),(0x54827fdb30c,14,46),(0x12a85386fe76,14,47),(0xc18f1212cf6,14,48),(0x5580672ecce,14,50),(0xe28e5151492,14,54),(0x24d5227fc94,15,48),(0x41a461bf2c4,15,55),(0x21c2a4c304,16,48),(0x1e3513640562,16,51),(0x4315304fbfe,17,54),(0xe8f6681298,18,25),(0xa05206e4d4,18,32),(0x16b4d720bce4,21,35),(0x5d3d7de7fe6,21,50),(0x8c1e107cb0e,21,53),(0xb838c3d124,22,46),(0x353d3241aec,22,47),(0x6380dcd77e4,23,29),(0x147889751c,23,32),(0x3c499ca043c,24,29),(0x12bb3a326a28,24,32),(0x1b2c8d528580,24,36),(0xf7bd0b20ea,24,40),(0x7765479f5a,24,43),(0x14cb0b82a376,24,46),(0x1482dc06c9ee,24,48),(0x83f99f6a7bc,24,52),(0xfcd397beede,24,55),(0x28acc8911c,25,48),(0x3976e53990,25,53),(0x980635930fc,26,43),(0x523e504804,26,48),(0xfaa67bcb706,26,54),(0xbf2cec5ed66,27,54),(0x25421fbe1e8,28,32),(0xced0ac7e594,29,46),(0x52057f95872,29,52),(0x10b7e37cfb40,29,55),(0x3230838ce16,30,48),(0x8135d451ffa,31,45),(0x2f0f93df4b8,31,54),(0xea6ccc0c498,32,32),(0x1dac11be32f2,32,50),(0x29a769b73236,32,53),(0x62701f25b56,32,54),(0x934797f43c2,33,45),(0x174d5911bd46,33,47),(0x270eb7f0aec8,33,48),(0x360df891096,33,54),(0x1d7b08c02eac,35,35),(0x4e03194b0ec8,35,50),(0x2785af84e944,35,51),(0x21d25a12c70,36,38),(0x2c2d4a75a62c,36,43),(0x9651d86b1,39,48),(0xaaecf2a1e52,43,43),(0xe19b7a9bd8c,43,51),(0x5d3d2ae1446,44,47),(0x203c1dfeef1,44,52),(0xe5c967ebbab,45,45),(0x67a5aa6c9eb,45,51),(0x515b3e769c2,46,50),(0xf953a770685,46,51),(0x545bb72a9a1,48,49),(0x34925fddee8,48,50),(0x1f85de766785,50,50),(0x59608b3409c3,50,53),(0x54bf3f556f6,50,54),(0x79d8b2b5fb17,51,53),(0xa5d87c1009a,51,55),(0x189921237035,55,55)]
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
theorem conclusion : AffineWireTree.Solves t5459 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5459

namespace W113Vega13.C00.N5462
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5462
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5462.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,16314,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b020f370a351430192e0f2c0620021f061d021c08190c1604153719]⟩,⟨2,58542,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1e983,0x110101011201,[.raw 2 0x35ddd7d 6 0x13902013102]⟩,⟨2,0x231ee,0x1001010100210,[.raw 2 0x1f777f7 6 0x13102013902]⟩,⟨2,0x18715,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,78288,0x101201010011,[.raw 2 0x377ddf5 21 0x5320530052f052e052b061d021a02180f11013602]⟩,⟨2,35684,0x110101000210,[.raw 2 0x35ddff7 8 0x138020133020004]⟩,⟨2,0x1e3e6,0x110101000120,[.raw 2 0x35ddfdf 12 0x13802013501340130020408]⟩,⟨2,17803,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,50771,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2ac98,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133022404012c02]⟩,⟨2,74179,0x1011011200011,[.raw 2 0x1d75ff5 29 0xf370a351430192e0f2c0620021f061d021c08190c1604153719012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5462.length) := [(7831,0,0),(16711,0,1),(16694,0,2),(17032,0,3),(17003,0,4),(16191,0,5),(16868,0,6),(17223,0,7),(16984,0,8),(17365,0,9),(16625,0,10),(16904,0,11),(17377,0,12),(0x4aabc,0,56),(8983,1,1),(16734,1,2),(17954,1,3),(16380,1,4),(16195,1,5),(17449,1,6),(16327,1,7),(16968,1,8),(16747,1,9),(16528,1,10),(17185,1,11),(15269,1,12),(8299,2,2),(17031,2,3),(17003,2,4),(16599,2,5),(16919,2,6),(17262,2,7),(16816,2,8),(16629,2,9),(16832,2,10),(16643,2,11),(16294,2,12),(8857,3,3),(16165,3,4),(16352,3,5),(17097,3,6),(16155,3,7),(16731,3,8),(16636,3,9),(16536,3,10),(17545,3,11),(15681,3,12),(0x55d57b,3,51),(0x18afbd,3,55),(0x3acbe,3,56),(8406,4,4),(17074,4,5),(16280,4,6),(16913,4,7),(16517,4,8),(16735,4,9),(16933,4,10),(16954,4,11),(17729,4,12),(0x2531fd,4,48),(8566,5,5),(16854,5,6),(16699,5,7),(17224,5,8),(17371,5,9),(16773,5,10),(16132,5,11),(17799,5,12),(8540,6,6),(15904,6,7),(16959,6,8),(17040,6,9),(16601,6,10),(16942,6,11),(16540,6,12),(0x38008,6,28),(0x23d9c,6,29),(8728,7,7),(16062,7,8),(16403,7,9),(17053,7,10),(17578,7,11),(17784,7,12),(0x7cd30,7,48),(8514,8,8),(17002,8,9),(16702,8,10),(16555,8,11),(16838,8,12),(8323,9,9),(16899,9,10),(16186,9,11),(16373,9,12),(0x29eba,9,46),(8425,10,10),(16799,10,11),(17317,10,12),(0xbdc1a,10,50),(0x105068,10,52),(8519,11,11),(15266,11,12),(8588,12,12),(0x757fe,13,48),(0x520a3,13,52),(27280,14,55),(12856,15,48),(0x24e53,15,52),(0x1fa37,22,22),(61315,22,45),(0xb5188,22,47),(0x47837,22,56),(6374,23,28),(93627,23,29),(21296,23,56),(56210,24,24),(36949,24,32),(0x55b89,24,43),(73515,24,46),(0x5e156,24,56),(66576,25,28),(20495,25,29),(41995,25,48),(0x37138,26,48),(88124,28,32),(0x6fa55,28,36),(17822,28,47),(39012,28,51),(0x274ad,28,57),(11689,29,29),(79669,29,46),(81427,29,47),(63420,29,50),(62991,29,51),(0x6e968,29,52),(69349,30,48),(64928,32,43),(0x2fc74,32,54),(24896,32,55),(0x9319b,33,48),(37666,33,52),(0x419b2,34,57),(0x13f981,35,48),(0xec988,36,43),(12183,40,57),(0x6c765,43,43),(0x5629b,43,50),(0x10d4f1,43,51),(41447,43,57),(0x9bebc,47,47),(0x25da0,47,55),(0xc43c6,47,56),(0x8305a,47,57),(79469,48,52),(0x6d68e,50,56),(0x499b7,51,52),(0x3a657b,51,53),(0x643a8,51,54),(0x7549e,52,56),(41973,53,56),(0x5bc85,53,57),(0x42d97,54,54),(0x612dc,54,55),(0xc1891,54,56),(0x63b77,54,57),(0x450c6,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(791,![18,-9,-15,2,13,10,9,18,3,-19,8,-29,-40]),(488,![4,-3,9,3,8,-24,-20,40,-25,-21,5,30,-4]),(66870,![4,1,1,-1,-2,2,-1,-2,-1,-2,0,1,0]),(205,![40,6,13,-13,-15,20,-11,-21,-12,-16,5,10,-1]),(1096,![2,-38,-3,-34,17,19,-15,18,-2,1,10,-20,40])]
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
theorem conclusion : AffineWireTree.Solves t5462 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5462

namespace W113Vega13.C00.N5463
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5463
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5463.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x612dd21d5adfa884,0x110101010121,[.raw 2 0x35ddddd 23 0x537053202210220021d021a020d0a0f01390134013006]⟩,⟨2,0x7357d71efd2512a,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013902]⟩,⟨2,0x335e0befac14393e,0x110101211101,[.raw 2 0x35ddd5d 17 0x192b01280a2102200a150a001e0d013902]⟩,⟨2,0x3a25c58d97e997f6,0x110101000210,[.raw 2 0x35ddff7 8 0x138020133020004]⟩,⟨2,0x4140d3751a276f88,0x110101001120,[.raw 2 0x35ddf5f 8 0x12d020135020404]⟩,⟨2,0x7d1a3f0340f56d42,0x200100111100,[.raw 2 0x3fdf55f 19 0x12b02053919351e301e2c01270c0e0a0d550f]⟩,⟨2,0xa3988d24f791012,0x110101210101,[.raw 2 0x35ddddd 23 0x537052b0420021d0219020e14000a0f01390134013006]⟩,⟨2,0x103b5e729b820692,0x110101000211,[.raw 2 0x35ddff5 8 0x132020a04013302]⟩,⟨2,0x2ff32cf31c74b2c,0x1001010101020,[.raw 2 0x1f7777f 23 0x13901340130060537053202210220021d021a020d0a0f]⟩,⟨2,0x4ed17fb6b540e9be,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13302012c022404]⟩,⟨2,0x1f8aeffb7c224ece,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020132020a04]⟩,⟨2,0x15320e1661ffbd02,0x1001010100020,[.raw 2 0x1f777ff 20 0x13902012a01290128012701265a21141a01af0f]⟩,⟨2,0x88ae6bf820f42b0a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133022404012c02]⟩,⟨2,0x131a71baac9a7434,0x1011011200011,[.raw 2 0x1d75ff5 29 0xa3905370a30052e052c0220021f021d021c0419041604151919012b02]⟩,⟨2,0x48b4e7a8bd25a0d4,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x33d69357488c4f56,0x1011010200011,[.raw 2 0x1d77ff5 31 0x135020a040a330a320530052f0a2e142b02210a20021f0219021702112819]⟩,⟨2,0x13de9dbfdfc7aa6e,0x1211011000011,[.raw 2 0x1d75ff5 19 0x53919351e301e2c01270c0e0a0d550f012b02]⟩,⟨2,0xe73e00769866e5e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x116cdc58b5fdafb2,0x101201010011,[.raw 2 0x377ddf5 25 0xa390a320a2f052b06210a1d021906180412020d2315013602]⟩,⟨2,0xe21ecb7495994d2,0x101201011011,[.raw 2 0x377dd75 21 0x53905340530052f0421021d021802120a11013702]⟩,⟨2,0x5502af510e0012ee,0x111021000011,[.raw 2 0x357dff5 8 0x12c020133022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5463.length) := [(0x17f7bbe28c205ad8,3,38),(0x1e9a29349546467ac,13,48),(0xd669384f021b96b0,14,22),(0x378985333d02ec6,14,40),(0xf9f905d0e275278e,14,47),(0x2a353b9d11ea3c08,14,48),(0x915b905e00b0105e,14,50),(0x76ce051f7e2602a4,14,57),(0x1a6b51b686745e60,15,22),(0x5128d83d098a20da,15,43),(0xc1c95fb577502ea,16,43),(0x5b0d6ef8eedf158,17,29),(0xb84c1203c3f92648,17,43),(0x16bd70da1a52c6a8,18,29),(0x294e3f8ce9234a24,21,48),(0x1523e9c2ac25f7ace,21,57),(0x2ebe874b37401e38,22,22),(0x13d8a3d63feb1e0c,22,26),(0x982bb40401805b28,22,31),(0x18fa578312d71694,22,43),(0x2aabcb76fe6a6442,22,47),(0xaf0f42248cd9eb68,23,29),(0x939b8d73ad10e804,24,24),(0x57ff86cbb8e1b814,24,32),(0x9f3fdb3b2e206876,24,55),(0x70d2d53c0d343838,25,28),(0x17c0b90c7f64776c,25,29),(0x8efdd276dad5dc24,25,48),(0x1aef5fcae71a132be,25,57),(0x1800249fc588f1b92,26,43),(0x25f00098fdbd71010,26,48),(0x6b4f14f105b3397a,26,57),(0x4c4f15cb4c8be098,28,32),(0x34dd911545276a64,28,33),(0x218f0bdb29c8acba,28,50),(0x8378da0a1f99d8c4,28,55),(0x59a44204a3facd4a,29,46),(0x1f4e61be8268f564,29,47),(0xd51a053d94bbd868,29,51),(0x9c69b4d6624b5ac0,31,48),(0x3ad6fdc4a26b04e2,31,52),(0x39cd65581b277f42,31,54),(0x185e6240d09bfb68,32,40),(0xf7e6374f429e311a,32,54),(0x39d6478d6d3a668a,32,57),(0x2e5a2cf04a98a14,33,40),(0x68e6e8f08cfe4286,33,43),(0xb7e6fc0ed9abc7ea,33,48),(0x2032cd86eef19b94c,33,57),(0x1b3a626f2012d6e5,38,45),(0x1d26f4181caa7071,38,48),(0x25391c51e77d6b27,38,50),(0x31bdc6b4845d590,38,54),(0xac30e16a07fa940,39,47),(0x1806f61e8a5a7dbe,40,47),(0x1705c72349d7a9e1,40,48),(0x2cfc89c779266b98,40,51),(0x1194cad6030c4686,40,55),(0x27b26fd19d012353,40,56),(0x14d87a459e3fa0f,41,48),(0x59cfa107b0cd320,43,43),(0x1a8973a0906c13a42,44,47),(0xb22bf42f34b5b52c,45,45),(0x66c924716d723cff,45,56),(0x67921236fbd06a95,50,55),(0x16762c7006812e17f,50,56),(0xa802adb6434090c21,51,57),(0xce69ad905788f7bb,54,54),(0xc28a86c84983427c,54,55),(0x389ce23de454afe5f,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5463 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5463

namespace W113Vega13.C00.N5464
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5464
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5464.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2c206,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201310130012c06]⟩,⟨2,50482,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1310130012b06012c02]⟩,⟨2,67908,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b020f370a351430192e0f2c0620021f061d021c08190c1604153719]⟩,⟨2,0x3666c,0x1001010200110,[.raw 2 0x1f77fd7 21 0x1310205380530142414230220021f021d041c1411]⟩,⟨2,0x32f2c,0x110101000112,[.raw 2 0x35ddfd7 8 0x132020a04013802]⟩,⟨2,19948,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1310130012c06012b02]⟩,⟨2,76821,0x101201010011,[.raw 2 0x377ddf5 21 0x5320530052f052e052b061d021a02180f11013602]⟩,⟨2,0x233bb,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133022404012c02]⟩,⟨2,16888,0x101021010011,[.raw 2 0x377ddf5 8 0x12f020404013602]⟩,⟨2,11384,0x111021000011,[.raw 2 0x357dff5 8 0x12c020133022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5464.length) := [(15957,0,0),(30678,0,1),(32485,0,2),(32317,0,3),(32029,0,4),(30867,0,5),(32221,0,6),(34074,0,7),(32384,0,8),(33171,0,9),(33141,0,10),(32126,0,11),(31351,0,12),(16998,1,1),(31526,1,2),(31910,1,3),(33177,1,4),(32095,1,5),(31621,1,6),(31018,1,7),(31668,1,8),(31668,1,9),(31447,1,10),(32474,1,11),(33633,1,12),(16527,2,2),(31967,2,3),(32263,2,4),(30760,2,5),(31247,2,6),(33581,2,7),(31472,2,8),(32051,2,9),(33087,2,10),(33090,2,11),(31968,2,12),(0x3d0f5,2,48),(15999,3,3),(31933,3,4),(32502,3,5),(32305,3,6),(31813,3,7),(32436,3,8),(32072,3,9),(32021,3,10),(31892,3,11),(31906,3,12),(0x45137,3,47),(16220,4,4),(32203,4,5),(31533,4,6),(31501,4,7),(31491,4,8),(31337,4,9),(31695,4,10),(32634,4,11),(32918,4,12),(16299,5,5),(33311,5,6),(31698,5,7),(33038,5,8),(33132,5,9),(31758,5,10),(31122,5,11),(32114,5,12),(16668,6,6),(31250,6,7),(33224,6,8),(32721,6,9),(31664,6,10),(30831,6,11),(31355,6,12),(16370,6,47),(16549,7,7),(31522,7,8),(31375,7,9),(32869,7,10),(32919,7,11),(31348,7,12),(16403,8,8),(32614,8,9),(31774,8,10),(31143,8,11),(31411,8,12),(16015,9,9),(31832,9,10),(31458,9,11),(31295,9,12),(0x1099ae,9,36),(16297,10,10),(32471,10,11),(31540,10,12),(16594,11,11),(32772,11,12),(16773,12,12),(0x1d3a2f,12,51),(76704,13,45),(0x467f9,13,48),(0x3e912,13,51),(0xc317b,14,45),(50980,14,50),(54928,18,29),(0x266af,18,33),(52604,22,47),(79324,22,53),(0x35083,22,55),(67198,23,29),(4540,23,40),(40524,23,55),(2505,24,29),(0x4340f,24,32),(0x21df4,24,43),(0x50887,24,45),(11808,24,46),(0x1b400,24,55),(44563,25,48),(0x28ea9,27,45),(761,28,29),(16626,28,47),(27872,29,32),(706,29,40),(13477,29,45),(87699,29,46),(0x42405,29,50),(0x28961,29,52),(0x1deb9,29,55),(8709,31,48),(0x21be1,32,32),(5124,32,40),(0x64b8c,32,43),(21542,32,47),(0x271cd,32,48),(0x8645f,32,54),(96622,32,55),(0x38e5a,32,56),(0x2491e,33,43),(0xd601d,33,45),(90645,33,48),(0x8fda3,33,53),(0x54ff4,35,50),(0x2c132e,36,51),(0xb2037,36,55),(53840,38,56),(2115,39,50),(9135,40,48),(14027,40,50),(0x308af,43,45),(0x4833c,43,48),(0x1298b0,43,50),(0xb902c,43,51),(0x38825,44,56),(0xcadaa,45,49),(0x14f98c,45,50),(0x1da854,45,51),(0xe2d21,45,55),(0xb7de1,47,50),(0xa8b21,48,50),(0x412e1,48,51),(0x6c377,48,55),(0x8b82b,48,56),(0x18227c,50,53),(0x1d1552,50,55),(0x5217f6,51,53),(0x5dfd6,53,55),(0x35703,54,55),(0x2e4e2,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(29080,![2,-4,0,1,-2,1,2,1,2,2,1,-2,-4]),(154,![24,-40,2,5,-24,6,22,15,20,19,12,-19,-38]),(13937,![2,-2,4,-1,0,-3,-3,4,-2,-1,2,3,0]),(457,![23,-16,37,-6,1,-33,-32,40,-24,-13,24,31,-3]),(765,![40,6,13,-8,-14,25,-7,-28,-7,-28,-11,3,-7]),(1230,![10,9,-5,40,-9,1,16,9,-34,7,-8,1,3])]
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
theorem conclusion : AffineWireTree.Solves t5464 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5464

namespace W113Vega13.C00.N5467
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5467
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5467.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x6b34aa54a66114f23c2,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,0x8e472301391f6fe6f688,0x1211011000011,[.raw 2 0x1d75ff5 26 0x32344b334b313230322f032802273223140e280d01e115012b02]⟩,⟨2,0x121f6808c6b49189e505a,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b0232344b334b313230322f032802273223140e280d01e115]⟩,⟨2,0xe1953c58656c1bf3c304,0x1001010100120,[.raw 2 0x1f777df 10 0x1310201330204020306]⟩,⟨2,0xb188c830cd02ebea6bce,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x3422d8994ed549660dc4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5467.length) := [(0x638c76e4ef8d311a3fe26,2,43),(0x54df6af9808315f274b90,2,46),(0x80ba71d9ce31462cdd4c0,2,53),(0x18a9fd34efc77c8ed71e8,3,4),(0x4b34af8c6b65cc5c2340,3,13),(0xd4f1f424cf245268e1f8,3,14),(0x7b602c6957230c9af414,3,24),(0x2e5b1cd3f904dbeeb8208,3,32),(0x134e34b8c727a8e8074d0,4,45),(0x2b74d7fc62527279d5ec0,4,46),(0x2056c93592c8f931071ec,6,29),(0x1ad26c1c3625ffc673252,6,51),(0x12f474f9db58e855e42f4,9,25),(0x50fcff57e19300579e90,12,47),(0x2715753f3f1b0fa1f8c4,13,13),(0x77737a7bf550afefe3b4,13,24),(0xeaaede0aa36b74829f0,13,29),(0xbf00a8ef204cfa8ca4,13,40),(0xd11c2db2c782b23384dc,13,47),(0x1e48e2d9778f2f754a5dc,13,48),(0x13d812e47de1973d981ae,13,51),(0x15f04e73bd23a0f44e7a8,13,52),(0xa46f49ade1d675684528,14,46),(0x16901f75ae2b5c67efc80,14,47),(0x3936113fc13121835724,14,48),(0x2f9c39eb1996aee60f1a,14,52),(0x10564b825d71eb93046aa,14,53),(0x2863891a6d3d54f58f4c,16,24),(0xace3916c0b17a469bba8,16,52),(0xad614f37699a020735c8,21,53),(0x228aa5918982739a08bbc,24,35),(0xddebdbdd82c9fc590,24,39),(0x2c214a7d8b8b8d48dbf6,24,40),(0xfa6f21876f8d192b950c,24,45),(0x21f3c4c08ca8abde4720c,24,46),(0x4144a7c26f4477de6230,24,48),(0x9083e4912ee705889ae6,24,51),(0x303be7190bb2d9eee6bc,24,52),(0x15762bfdd018d822bb8d0,25,35),(0x700605ee67222e33a58,25,39),(0x3bbeac695ac77e3803c,25,40),(0x7b4b79995a1561dc6a04,25,43),(0xacb3516e6f9dfb72780,25,45),(0xa0adaa4f45db00acb8a4,25,51),(0x3dfcbf24861f7c42e132,25,52),(0xa1ae1394e182701ec1e4,26,35),(0x20cf4259c542abcbb706,26,52),(0x795fd90c12c9b1096c0c,27,53),(0xace3916c0b17a469bba8,29,36),(0x163b1d7830ece97c16854,29,47),(0x3d2f8e2541ac137f8390,29,53),(0x15ddce9faf1d2af6e2e7e,31,52),(0x33ab254aa87f955362c,32,32),(0x1ca08f202e34c9e27f168,32,35),(0x119753f0ff716ddd13b92,32,43),(0x52fb8cf2977abfa5f3e4,32,46),(0x1c94e59dfcbe9e0d8c118,32,51),(0xcd3eb069fcce741a131c,32,53),(0x1af46e774da9cd8b8e4,33,40),(0xc7bedac267515016d460,33,48),(0x1ae22b141bb4261f5112a,33,51),(0x1cf210202d9b51f50feac,35,35),(0x9284e87fb216dc6d381fc,35,50),(0x10274f89b076c79f953aa,43,48),(0x1751803b36d0a5b7dea93,43,50),(0x2b029653d7e59971354aa,43,53),(0x2bb22cd9a06b3f3fdda68,45,47),(0x12ff3117995642feef3ea,45,48),(0x1d4f90ec9e93f7265915c,46,52),(0x17fe61561267d5a9bc22a,47,48),(0xa92b1e917606b30bc3ef,47,52),(0x7f7b3f357103f707809c,48,49),(0x31799a07d6f4eb4b8f508,48,52),(0xe2a18a09f71908a5de86,50,50),(0x1394463ffe93f88487c1b,50,52),(0x12cf5a2952673645d8dcf,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x24d338f7235dcf4fa718,![1,0,0,1,2,-4,3,-3,2,2,-1,0,2]),(0x719f5cb721d6c9780a0,![1,1,-1,2,4,2,1,-3,-4,1,1,-1,0]),(0x1f4c3a1c086965f21410,![4,-3,3,0,-4,4,3,-1,-2,-1,-1,-2,-1]),(0x2108f3beb466b67ce4,![18,-16,-1,-34,-5,13,-40,16,5,-31,9,15,27]),(0x4d7da7a26af5de1599ac,![1,1,2,-1,-3,-3,1,-2,4,-1,-3,1,1]),(0x3ed1d4687561019d60,![26,21,-31,-40,2,-4,16,10,-31,28,-37,4,10])]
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
theorem conclusion : AffineWireTree.Solves t5467 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5467

namespace W113Vega13.C00.N5468
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5468
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5468.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x29b90585841f1dc6ec,0x1211011000011,[.raw 2 0x1d75ff5 26 0x32344b334b313230322f032802273223140e280d01e115012b02]⟩,⟨2,0x3a0bae0999569b197c,0x200100111100,[.raw 2 0x3fdf55f 26 0x12b0232344b334b313230322f032802273223140e280d01e115]⟩,⟨2,0x12477d663fd2c2096c,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,0x22b1153304e75ecbfa,0x1001010100120,[.raw 2 0x1f777df 10 0x1310201330204020306]⟩,⟨2,0x2d3d78d0964ae8d372,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x40a5c54bb5673b57e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5468.length) := [(0x91d0f875ba72718aba,2,46),(0x30325794b333f76090,3,13),(0x4949388ea6816d0098,3,14),(0x372c8509089c0c132c,3,25),(0x276a472d0f973cde74,3,32),(0x675d0e21ab6cc8b6b0,3,33),(0x279eb4791a6656fb00c,3,53),(0xe5deb19b11dea6e1c,6,22),(0x11b612befee33b526,6,40),(0x44800c46f3465089395,6,51),(0x2d3c581158d4aa454c,10,31),(0x13315f851be3d509404,10,47),(0x2832083a5d6dbed37e,13,47),(0x54d99b327acc5e2bf6,13,48),(0x40d116c4d8fd509493,13,51),(0x107c3edce2fcda80f4,13,52),(0x95c5bebd3d10be058,14,24),(0x1b5b209182f809ab20,14,36),(0x240e7c34bd303c025a,14,46),(0x1d869ac133b03286cc,14,47),(0x41f8d052afb76032a8,14,52),(0xc9d15b65b4217ebda,15,50),(0x4d9daad8197c697bb2,16,52),(0x33dc15ca51bcf17b58,17,36),(0x1defdacf0270e9f8c,21,24),(0xda299ebe58a58a9d0,21,47),(0x25bc5425513f3c4e5c,22,32),(0x9543a93811e3b95cd0,22,36),(0xdb534350f0e729e0,23,32),(0x6f283dcef1a66f9e4c,23,52),(0xa7edfe770caf07874,23,53),(0xa586680e9d9543870,24,25),(0x2f3f0c94d17ef8c71c,24,32),(0x13571141f01f767812,24,35),(0x8e823e95702bed343,24,40),(0xc62ee75abdc102f5b,24,44),(0x11bc1034e70dd7501ac,24,46),(0x66d65ad9a95926e5c,24,47),(0x4a918b9c93d0866669,24,48),(0xe58202c73d01f5648,24,53),(0x149c94274c4760360,25,40),(0x4027a4c9adc4e88864,25,46),(0x3628975d1edb2ad099,25,51),(0xcc898c422d1aa7064,28,36),(0x338a9d4177be7b74c4,29,47),(0x1ce68e988b62ff60,31,32),(0x520702e7309d2c2c,31,35),(0x26190dbf5b705ce7de,31,52),(0x2de80dd96d8fcb3e74,32,32),(0x6c44591b788af8b88,32,36),(0x405795308bc9ca84e,32,40),(0x5e5428463688954068,32,43),(0x70faa24e9d533c6aa2,32,46),(0x70ff2751337003c73,32,51),(0xbf8460e0da8e48f4,33,40),(0x4be43cefff55b1703b,33,51),(0x2002943b76408fdd44,35,49),(0x4e65c29de3f7231b68,35,50),(0x95534739fea6c10d4,36,38),(0x6bd616a88fe272e20,36,40),(0x1912a58ed921c27a194,36,43),(0x133815e801e26cf42d8,36,51),(0x3ee27f0435ba33ab5,38,47),(0x829ccdb7618d47b88,38,52),(0x228c071d30495e6ae,39,52),(0x2e064af758bf20e11,40,53),(0x640502b986f4fd1114,43,50),(0x255837b0a80f19c19e,45,48),(0x1736c6ec9031d60d95,46,49),(0x54e33576b61279a4df,46,52),(0xd4b8477ab55e193a3a,46,53),(0x1e15e7f21d1f334bdc,47,48),(0x2c280d6dfc2f130f4c,47,49),(0x38b1a470699dcd685a,48,49),(0x37d85fc1bd6564ce0a,48,52),(0x8afd444e2fd7de0e78,48,53),(0x56daa127108e937f09,49,50),(0x250ec620f2f8a2c04b,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4980ac76f9594190c,![3,-4,4,-1,-4,2,3,-2,-1,0,-2,1,2]),(0x19ab0ab1fd679dff40,![1,1,0,0,1,4,-1,0,-3,-1,0,-2,-1]),(0x46a3a4eb770cc794,![4,2,-3,0,4,-1,-1,-3,0,0,-3,-1,2]),(0xe45ed847f1bae21fc,![2,0,4,1,-4,3,2,-3,-1,0,-4,-2,-2])]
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
theorem conclusion : AffineWireTree.Solves t5468 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5468

namespace W113Vega13.C00.N5471
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5471
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5471.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x12b9861d1dcf49a5542156c,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201310130012c06]⟩,⟨2,0x53b20a26d18a5f55a14734,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1310130012c06012b02]⟩,⟨2,0xe015858e4ad105f2de4b1c,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x696c3e4e01c232404b7786,0x1001010100120,[.raw 2 0x1f777df 12 0x1310201350133012b020408]⟩,⟨2,0x6825053bc7a03c05e1b212,0x1201011000011,[.raw 2 0x1f75ff5 12 0x1310130012f06012b020a04]⟩,⟨2,0x8532346916898202e850ca,0x110101011021,[.raw 2 0x35ddd7d 12 0x1350133012b020408013102]⟩,⟨2,0x48b34e2311ec31e914789c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x44036bd362c228b60abec,0x1001011200011,[.raw 2 0x1f75ff5 10 0x12e020004012b020a04]⟩,⟨2,0x159f246026e5809fbee780,0x110101211000,[.raw 2 0x35ddd7f 14 0x1350134012b020a080131020004]⟩,⟨2,0x20de580e25cb3d8e419fd4,0x1001010200111,[.raw 2 0x1f77fd5 14 0x13102000401350134012b020a08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5471.length) := [(0xba85f7fc2cfc7aa6666d188,2,35),(0x2e299d98700e5defda86f4,2,47),(0x3fc929981a0a49a69708054,2,49),(0x301b7a24976aa03a03e0f46,2,51),(0x1660f199c54e0b415b4430a,2,52),(0x148023d9073ed2ee4cec9e8,3,33),(0x623c1f685363f12d8039e,4,40),(0x5d1b31f00cab05f8fed21b4,4,43),(0xf8f437a5c3a58417c88bcd4,4,51),(0x827cecbc9719def83b1524,7,22),(0x1950439a7b701e3fddcb5c,7,29),(0x13c37a178d39147e5bd6584,10,31),(0x2022df39b78686b71c6ca68,10,52),(0xb6f3bb24b205fb3e9f6984,13,24),(0x784ff182996b5b641f2bc8,13,47),(0x1bd890546caa8dd1ac0b6d4,13,48),(0x2ec891583d87c3ba0e39dbe,13,53),(0x11c19585c11018eebe93992,13,54),(0x7110b31e06fefc2e9e12e4,14,14),(0x5418837a1feb1ca136b40,14,15),(0xf281b84204a45f1c511fc4,14,36),(0x8e59cb695ab04233d1ae00,14,47),(0x79ad96cc3be43297fbad50,14,49),(0x249d8ce93900e421ccf53fe,14,51),(0x13c745d7be4dd9185c9efc8,14,53),(0x38c9305d9f6e477812e2e4,15,48),(0x238968c06e2305635d5e74,15,53),(0x121c1a6e5435a787aa1562,15,54),(0x2d547802ea497c8db5347c,22,25),(0x1539f5019cddc55fa98b6a8,22,36),(0x4955a86b02f5c18c703fc,22,52),(0x7f093ea80a7657c1b4c766,22,53),(0x2dc1a9c8668c680692f06b8,24,35),(0x41f81f7fc56648b6f7de9c,24,38),(0x15bf0200889c5ba042918,24,39),(0x1874ced534d554664754a,24,40),(0x32441d005d7fa01cf245a4,24,45),(0xee67526b004dcb22ca81e6,24,48),(0x16e9c53faf9097165cc4424,24,51),(0x1e285b2bcfd59526cf12cd4,24,52),(0x24935fb2625d81585876dac,24,53),(0x51e2d013fdfa3518c3162c,24,54),(0x5aaef912b7c18aea5fde4,25,35),(0x78ea1ff3ace54a7cb40044,25,43),(0xb2af119eaf207faeae1b8,25,47),(0x54e7d4067377157ea62daa,29,47),(0x2e8e95506849a40db5a2218,29,52),(0x33da5a06e5b2c579403a6de,29,53),(0x48dd141c03deba098ab5410,32,35),(0xa785aea6d9ee7622ffe02c,32,43),(0x16d8717c4363f2434ae502,32,44),(0x5795f5c11aa6d2044449ea,32,47),(0x2f4c85c883fb2b3032266fc,32,51),(0x399e44eb2adf787cdd29c4,32,52),(0x12fff1caacb48198fe9eea,33,40),(0x134e562f126dd594a5a81c6,33,43),(0x10c958601336e11b3cb5418,33,45),(0xa16f8a479eb33cda3b4c0e,33,48),(0x15577738146425e1e46540c,33,51),(0x1be42914eb917ee2c3d84c,33,54),(0x2fcc0adaa6961f8418c5c18,35,35),(0x15f309fe10532282a3d0248,36,54),(0x157490d12b956398e5147ec,43,48),(0xed6a596b32eaee77d8acc,43,52),(0x258947ae45174fecabdcadf,43,53),(0x185e96f4d17abc398de9e9,43,54),(0x3031156c9504458f7fb6e1,44,52),(0x31a7ce1642e238b0fc6171,45,45),(0xa2e9726236ef201c5e7482,45,48),(0xc7524bda40a1776b85cefb,47,48),(0x1b5457875b1fdf7e487ca87,47,49),(0xb86240093e98ce8894cc20,48,49),(0xaf65bcbe65c0dc2cad7aae,49,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3890783bc6371d49dc9c,![28,17,-26,-6,40,13,-20,-16,-21,-1,-14,-13,5]),(0x93a996d1852b93ca62db8,![1,1,2,-4,-1,-2,-1,0,0,1,-1,1,2]),(0xa0416b559c19dffcd4dc,![16,-10,10,-14,-10,30,40,-27,-7,-1,-16,-34,0]),(0x5cfaa8410e15f4a5ad70ec,![2,0,-3,-4,4,0,-1,1,-2,2,-3,1,1]),(0x2e5baa5c103a820c3df4,![8,-28,19,-8,-31,-22,4,40,18,-8,32,12,17]),(0x11b9a2106bcb6e5a65a68,![3,14,10,-40,-4,2,-12,6,-18,10,-10,5,16])]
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
theorem conclusion : AffineWireTree.Solves t5471 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5471

namespace W113Vega13.C00.N5472
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5472.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x71dacc,0x110101011021,[.raw 2 0x35ddd7d 12 0x1350133012b020408013102]⟩,⟨2,0x142fef4,0x110101010021,[.raw 2 0x35dddfd 12 0x13302040401350131012b06]⟩,⟨2,0x17ba470,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201310130012c06]⟩,⟨2,0x7a0008,0x1001010100120,[.raw 2 0x1f777df 12 0x1310201350133012b020408]⟩,⟨2,0x142fef4,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1310130012c06012b02]⟩,⟨2,0xe69038,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x947488,0x1001010200111,[.raw 2 0x1f77fd5 14 0x13102000401350134012b020a08]⟩,⟨2,0xe75860,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5472.length) := [(0xf8d40,2,18),(0x41a4718,2,35),(0x2ec5ffc,2,46),(0x9209be0,2,52),(0x6743f0,4,22),(0xddf9c8,4,29),(0x3a1844,4,40),(0x2e5ce58,4,47),(0x194302b0,4,48),(0x9fbe498,4,51),(0x3970718,10,24),(0x1f8ae5d4,10,47),(0x1cbb33a4,10,54),(0x64fcd50,12,14),(0x367720,13,13),(0x1197098,13,22),(0x10be450,13,24),(0x16727e8,13,29),(0x27e030e,13,43),(0x25099dc,13,47),(0x258607c,13,48),(0x94cb68,13,53),(0x2f1aef8,14,36),(0x26c2314,14,43),(0x62cfb4,14,45),(0x32fad48,14,47),(0x1f590c8,14,49),(0xfff94c,14,50),(0x3312894,14,53),(0x2090c48,14,54),(0x2a18996,15,43),(0x1fd7c20,15,53),(0x399360,22,32),(0xecbb98,22,33),(0x1f36488,22,53),(0x8ff070,22,54),(0x74ec2d8,24,35),(0x348ea8,24,38),(0x84cf0,24,39),(0x11721c,24,40),(0x2b24ec,24,46),(0xb97c60,24,49),(0x12f68a8,24,51),(0x59f8468,24,52),(0x399360,25,29),(0x10d7f68,26,53),(0x739ed4,28,53),(0x5bf0a54,29,52),(0x35806f8,29,53),(0x1627c70,32,32),(0xf7f3c8,32,35),(0x23bde70,32,43),(0x6a0efa0,32,51),(0x1c3ca98,33,43),(0x35ee07c,33,51),(0xdcb720,33,53),(0x25719628,35,35),(0xb65b78c,35,50),(0x7a838e,38,53),(0xb8fe2,39,53),(0x19a21a7,43,53),(0x34659ad,43,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5472 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5472

namespace W113Vega13.C00.N5476
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5476
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5476.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2bd6d,0x110101011201,[.raw 2 0x35ddd7d 6 0x13702013102]⟩,⟨2,64583,0x110101011021,[.raw 2 0x35ddd7d 10 0x1330204020306013102]⟩,⟨2,0x1a43d,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201310130012c06]⟩,⟨2,64981,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,1029,0x1001010100120,[.raw 2 0x1f777df 10 0x1310201330204020306]⟩,⟨2,30552,0x1001010200110,[.raw 2 0x1f77fd7 12 0x131020134020a0203020008]⟩,⟨2,51135,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,73202,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1310130012b06012c02]⟩,⟨2,0x243fc,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1310130012c06012b02]⟩,⟨2,45281,0x1210010001111,[.raw 2 0x1df7f55 8 0x138020134020904]⟩,⟨2,7474,0x1010120111100,[.raw 2 0x1ddf55f 8 0x136022404012f02]⟩,⟨2,0x207b5,0x1001010101120,[.raw 2 0x1f7775f 10 0x1310203040133020404]⟩,⟨2,93094,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5476.length) := [(9160,0,0),(20869,0,1),(20155,0,2),(18905,0,3),(19685,0,4),(20974,0,5),(18958,0,6),(18585,0,7),(20606,0,8),(19152,0,9),(19591,0,10),(19923,0,11),(20079,0,12),(9730,1,1),(20376,1,2),(20146,1,3),(19656,1,4),(19545,1,5),(20721,1,6),(20590,1,7),(19771,1,8),(20121,1,9),(20274,1,10),(19928,1,11),(19746,1,12),(9682,2,2),(20675,2,3),(20549,2,4),(19224,2,5),(19953,2,6),(20030,2,7),(19692,2,8),(20321,2,9),(19940,2,10),(20306,2,11),(19940,2,12),(9134,3,3),(0x20ad4a,3,4),(21509,3,5),(19385,3,6),(18803,3,7),(20717,3,8),(18840,3,9),(19786,3,10),(19594,3,11),(19945,3,12),(0x801fb,3,24),(0xdac00,3,45),(0x24b0ca,3,52),(0x90728,3,53),(0xb3385,3,54),(0x3f674,3,56),(9669,4,4),(20599,4,5),(20013,4,6),(19789,4,7),(20297,4,8),(19576,4,9),(20018,4,10),(19766,4,11),(19973,4,12),(0x3db4b8,4,48),(9248,5,5),(20579,5,6),(21205,5,7),(19318,5,8),(21164,5,9),(20200,5,10),(20326,5,11),(20109,5,12),(9595,6,6),(19051,6,7),(20278,6,8),(19453,6,9),(19655,6,10),(19931,6,11),(20033,6,12),(9310,7,7),(20656,7,8),(19060,7,9),(19650,7,10),(19860,7,11),(20016,7,12),(9755,8,8),(20541,8,9),(20017,8,10),(20031,8,11),(20004,8,12),(9555,9,9),(19840,9,10),(19728,9,11),(19948,9,12),(0x1253e8,9,36),(0x4c070,9,46),(9906,10,10),(19926,10,11),(20038,10,12),(0x23d1a0,10,45),(0x2116de,10,47),(9890,11,11),(19924,11,12),(9965,12,12),(0x32d74,13,24),(0x7109d,13,47),(62992,13,48),(0x6bd53,13,51),(0x2eee1,14,51),(45223,14,56),(93352,16,24),(0x1d192,22,32),(0x52e0a,22,36),(0x4094b,22,46),(0x39305,22,52),(0xa41f7,22,54),(0x53adb,22,56),(94171,24,29),(12834,24,40),(0x34a5f,24,43),(1455,24,44),(0x6c858,24,45),(0x8b462,24,46),(0x4f98b,24,52),(0xa766b,24,54),(0x6d8ec,24,56),(38780,25,29),(0x25f03,25,47),(0x7c336,25,48),(87590,29,46),(0x2bc4f,29,47),(0x365df,29,52),(0x1a847,32,32),(0x32b21,32,35),(0x246b9,32,36),(25240,32,43),(25065,32,51),(91168,32,53),(1900,33,40),(0x323c0,33,47),(0x5ddaf,33,52),(0xc695f,35,53),(0x4c2b4,36,43),(0xa4a03,36,45),(0x51869,36,53),(12316,40,54),(0x495f1,43,52),(0x22f07,45,46),(0xec7bf,45,51),(0xb5709,45,56),(0x9ef8b,46,49),(0x31bbb,46,50),(0x33c9d,46,53),(1829,47,49),(0x10f027,47,54),(0x117ed4,48,54),(0x5acd8,48,55),(0x1ce41,48,56),(0x57132,49,49),(81393,50,52),(0xe5cf9,51,54),(0x15d536,51,55),(0x46e31,52,55),(4186,55,56),(0xa6cf6,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(541,![29,-40,36,-25,-32,18,29,19,5,-11,13,-15,-7]),(47914,![1,-1,2,2,-1,1,1,-3,-3,-2,-4,3,4]),(572,![40,8,-8,-2,35,24,-8,-9,-19,-20,-6,-17,-20]),(28273,![2,-1,-2,-4,2,-2,0,-1,2,1,-1,0,3]),(311,![36,-15,-12,40,14,-38,22,37,-20,30,7,6,0])]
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
theorem conclusion : AffineWireTree.Solves t5476 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5476

namespace W113Vega13.C00.N5477
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5477
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5477.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2085cc6b9a884,0x110101011201,[.raw 2 0x35ddd7d 6 0x13702013102]⟩,⟨2,0x356c90d2b38e4,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201310130012c06]⟩,⟨2,0x8361039d785c,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,0x13d5fe9b5898e,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x115bf386fa96a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x1a8ce0d23d0ea,0x1001010100120,[.raw 2 0x1f777df 10 0x1310201330204020306]⟩,⟨2,0x177c63ee98b58,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1310130012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5477.length) := [(0x3262247e87fd98,3,4),(0x1cf3c9d12adcc,3,13),(0x8db1bfb8226c0,3,25),(0xaab43607802f4,3,33),(0x2a854778b9f2c,3,43),(0x4c5d134955ee6,3,52),(0x15c571a0e77452,3,53),(0x35a7e2478d804,3,54),(0x8c1e6238d2c04,4,48),(0xa82c16c7c8174,4,56),(0x134699d7c3608e,6,51),(0x2af5eff32c340,7,22),(0x2348809ab5bb8,7,48),(0xc7a7397b7c,13,13),(0x2d4566be6b69c,13,24),(0x92686ae5c08c8,13,47),(0x84cc7081140f8,13,48),(0x35836d7122406,13,51),(0x1ad302620166,13,56),(0x1eff57b3e730,14,14),(0x2ce17c321ca4,14,31),(0x353bf123cdbe2,14,36),(0x1342d5954a68,14,45),(0x27eecfcdc34c,14,49),(0x248ca1d72d1fc,15,45),(0x1201a6aaba676,15,49),(0xf92eeaf80b70,16,24),(0x1062a911119e,16,54),(0x5035d48f14af2,22,36),(0x497c7dcc4c9d6,22,45),(0x29ac7bd250bd0,22,46),(0x351b7128e9798,22,52),(0x4a86df8135714,22,54),(0x104e3450c0688,24,24),(0x1e099b8defd0,24,39),(0x5cf029d0983c,24,40),(0x496ce5c340e16,24,45),(0x4d567d65b2fa8,24,46),(0x309b88cb9f9be,24,47),(0x290407c8f06b6,24,48),(0x14dc6f0c876ec,25,48),(0xb9fe1dde222e,25,51),(0x8d80517f0cce,26,48),(0x57f099856efc,28,36),(0x27693fb3db7f8,29,46),(0x123107eaeedc4,31,45),(0x2b892e82654fe,31,51),(0x1699e95bfad94,31,54),(0x342e9cad4ac34,32,36),(0x348faaa2308c,33,40),(0x3e6fa678a55b0,33,48),(0x435bf16b030ba,33,51),(0x3c53a10db79e2,33,52),(0x161c56e87fa8c,35,35),(0x710aa52026dea,35,36),(0x9bf713ff85e52,35,43),(0x11ed6505a945d4,35,53),(0x670c191389626,35,55),(0x4105480f3627,36,38),(0x2189ed0f85a19,36,43),(0x19392fb07901cb,36,53),(0x1de5b3bbd145d,36,54),(0x8f9caef74aa1,40,54),(0x3146d424bd9f0,43,43),(0x188a42d9464f1,44,45),(0x5cbefe65141d4,45,45),(0x27a812737ac92,45,47),(0xe1fe3e8411dc,45,49),(0xf2aaf4bcf835,46,54),(0xc9f3542ff3b1,46,55),(0x74617036947b,47,48),(0x830880f080541,47,51),(0x7f3fccf008189,47,54),(0x40386ac11528,48,55),(0x5875bb27b3550,49,49),(0x463244a3da9ca,51,54),(0x66f676280d876,51,55),(0x27ec5b82d5e2f,52,55),(0x1088b8a0a6ee28,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x13416c614d4dc,![0,3,-3,0,4,-1,-2,0,0,0,0,-1,-1]),(0x1f7c988de5d0,![3,3,-2,1,-3,-2,3,1,-4,3,0,0,0]),(0x139c09d6393ac,![4,-2,2,0,0,2,1,0,-1,-1,0,-2,-2])]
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
theorem conclusion : AffineWireTree.Solves t5477 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5477

namespace W113Vega13.C00.N5478
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5478
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5478.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1041c274354c,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013702]⟩,⟨2,0x5a1c6bbe1fe,0x110101011120,[.raw 2 0x35ddd5f 19 0x537052d042102200218020d0a0d0137020004]⟩,⟨2,0x1f35877daa56,0x200100111100,[.raw 2 0x3fdf55f 28 0x12b02323732332330232f02280227061f14160612280e2e0d01fa17]⟩,⟨2,0x22b53275616,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0201370204020006]⟩,⟨2,0x7a90abb6844,0x1001010100120,[.raw 2 0x1f777df 10 0x1310201330204020306]⟩,⟨2,0x7cd19e33814,0x1001010200111,[.raw 2 0x1f77fd5 27 0x53705350532021902180416020e0a000f11013601340133020308]⟩,⟨2,0x1515dc6990ea,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x12d3a42eefe8,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x1389ec7e61c8,0x1211011000011,[.raw 2 0x1d75ff5 28 0x323732332330232f02280227061f14160612280e2e0d01fa17012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5478.length) := [(0x1133106151f6c,3,4),(0x369cfba9b680,3,13),(0x2267f2222a50,3,15),(0x1fb290dc5a5c,3,25),(0x56dba0199e20,3,33),(0x445d7684bf44,3,48),(0x14851a78c121a,3,53),(0x62e83e83922e,3,54),(0x2ee54b0b0338,6,28),(0x45dd13a8baac,6,29),(0x6c092e289828,9,13),(0x4026ec661b8,9,25),(0x79d2ff084890,9,36),(0x4fa3b645b79a,13,48),(0xbce285f013e,14,14),(0x91699ba28b4,14,24),(0x19414aa85c74,14,31),(0x31ab1e664720,14,55),(0x1f5bcb3cdc0,15,24),(0x162eed27cb44,22,24),(0x1069e95742bc,22,31),(0x173007ac4434,22,32),(0x9bcebb447d4,22,33),(0x274dcb9d1896,22,54),(0x40940c035d0,24,31),(0x1a0a9e894e38,24,32),(0x681472a7dae,24,38),(0xc944b18f5e,24,40),(0xc77fbc95084,24,45),(0xbe9d81a0ce8,24,47),(0x562e14350a0a,24,48),(0x2354dfc0d1c0,24,55),(0x59a8be4b198,25,28),(0x1d42358ff54,25,29),(0x39c5e056b78,25,43),(0xb08b2991f36,25,48),(0x29be0ccc2e84,25,55),(0xc7ad2d41184,26,43),(0xba37a36cc6,26,48),(0x150a1cf61cac,26,55),(0x1b7ada6c6ba8,29,36),(0x1972b7e93930,29,47),(0x1b3d88d3841c,29,52),(0x8914a96c4ca,31,31),(0x13184f34c040,31,45),(0x11ef6921d80,31,48),(0x4d0967c7b1a,31,51),(0x2efb27fe604,31,53),(0x1cd8cc904932,31,54),(0x1e44495dd67a,32,32),(0x2cf7771f7674,32,36),(0x15bde6eb6702,32,43),(0xc4a81d5acdc,32,45),(0xd3fba8970b8,32,50),(0x2b0d25d5eaaa,32,51),(0x19205f8ecea,32,53),(0xc299459d4d0,32,55),(0x93f73c881e,33,40),(0x2c6739f45e08,33,43),(0x6309647ff546,33,48),(0x314ec78d1598,33,51),(0x143f06b2806e,33,55),(0x314c4019dbc0,35,53),(0x2ada5f6d6938,36,43),(0x30ca5ce45578,36,50),(0x143c113c62,40,47),(0x26de025f7a1,40,54),(0xa359a85324b,46,48),(0x8505269b59f,47,47),(0x75b58ccd271c,47,48),(0x6cd48a35d641,47,54),(0x50eb902825db,47,55),(0x9b9b65300493,48,54),(0x2dcf2f352bf0,48,55),(0x1321d5c584295,50,55),(0x5ead8c3903a3,51,54),(0x1d6256a553c0c,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x8ed4e36f86e,![1,-3,0,-3,2,4,0,-1,-1,-2,0,0,-2]),(0x906eb0d8cac,![2,-1,4,0,-4,2,-1,-1,0,-3,0,1,4])]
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
theorem conclusion : AffineWireTree.Solves t5478 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5478

namespace W113Vega13.C00.N5483
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5483
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5483.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1195ab7f966d47a6212,0x110101010021,[.raw 2 0x35dddfd 10 0x1330204040131020304]⟩,⟨2,0x438c50bdcc370e69d8,0x110101011201,[.raw 2 0x35ddd7d 6 0x13702013102]⟩,⟨2,0x54301374970a1f812,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b024b3a0196337d2e0329062801271e2028195a163c1503c215]⟩,⟨2,0x1629bf213597b2486ee,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb762e0551f6404643c,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0xa7f1b1fdb3373e1e6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x843b086df3082511c,0x112001001011,[.raw 2 0x35fdf75 29 0x139020a0401963a01af3532331931042a0128018c180a150a0e02c513]⟩,⟨2,0x82aa22f23d021fd070,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x93a5bdaaeefd9ce4c2,0x1201011000011,[.raw 2 0x1f75ff5 10 0x12f020c04012b020a04]⟩,⟨2,0x385c68bc8d5eeb0686,0x1011011020011,[.raw 2 0x1d75ff5 6 0x13a02012b02]⟩,⟨2,0x295c64d83cf40fc21c,0x1001010101120,[.raw 2 0x1f7775f 10 0x1310203040133020404]⟩,⟨2,0x1fba080423f74d7d5c,0x201001001011,[.raw 2 0x3f7df75 29 0x1390201963a01af3532331931042a01280a180a1501820f0a0e02c515]⟩,⟨2,0x21757d65ccc985024a,0x101001010021,[.raw 2 0x377ddfd 16 0x13a013901350601310224020a020308]⟩,⟨2,0x1e91f6af1243825b76,0x1011011010021,[.raw 2 0x1d75dfd 17 0x13a0201360131012d012b02220203020d]⟩,⟨2,0x15f2fa365d0c29714,0x100101211000,[.raw 2 0x37ddd7f 31 0x13402030401963a01af3532331931042a01280a180182160a150a0e02c515]⟩,⟨2,0xfdf043251726f0a16,0x110102011101,[.raw 2 0x35dfd5d 6 0x13702012e02]⟩,⟨2,0x41634bec138c797cb0,0x1001010200111,[.raw 2 0x1f77fd5 21 0x5360535021902180416020e0a0d0134020a020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5483.length) := [(0x1b48622601c9e9f91f0,10,31),(0x27091dff7330f87460,13,13),(0x13413c57d1210c1c41c,13,24),(0x62106b537e8f22cbf0,13,31),(0x161c2a13f24458680d4,13,47),(0x306c37f0d31f4e3e976,13,48),(0x51d7c35ef721ee6cf4,13,54),(0xb6fa39e620215d73b2,13,57),(0x5e441a902b7f627a94,14,14),(0x871bcfd2c800e4ecc,14,16),(0x3a60c72437a7f6c4c,14,20),(0x92e208ace8fc7c7ecc,14,22),(0x5b8792a26a6d9f8248,14,31),(0xc52ae2710baa593590,14,45),(0xe5edeedd2c28b519c8,14,46),(0x79fbf890e3cc96fe74,14,49),(0x2582c41bc601c2bdbc,15,15),(0x21dd40dbf8235b0a40,15,24),(0x1bc6c5d0e8bd56268c,15,31),(0x7a6c0ba2fea1dfbb48,15,48),(0x7266bc82426276a43c,20,45),(0x7e324781be2bf1cf6c,20,46),(0x177124299fd118b04,21,32),(0x80be2d0da042a5f558,22,31),(0x14923446914b0f755a0,22,32),(0x77f4ffe2e8bd759f90,22,46),(0xb5b6a6c03eec5a71f8,23,32),(0xac45796269a3501e2a,23,53),(0x8eab9000f64936ff0,24,35),(0x2c654f2ab51354ded4,24,38),(0x1a6082e3d8b45d58dc,24,40),(0x1c58888bb49db09bf60,24,46),(0x34fb1d18b8c8885aea,24,47),(0x29ebd546f720d471ac,25,25),(0x5f86e0e564a329f2ac,25,55),(0x2e592599a9fd011452,25,57),(0x4ea9a20cbfe51f0952c,26,35),(0x1e5e0051c06cee774b8,26,48),(0x1d481bf3ba9690ec724,26,54),(0xc31f615984f46f5268,26,57),(0x462265a5dedb16c80c,28,32),(0x71534919125c61c048,28,35),(0x195682804465e83ee4,29,36),(0x3cd613832618ba35aa,29,46),(0x34fb1d18b8c8885aea,29,48),(0x23d910d40bf2bc5a0f4,29,52),(0x1791cf98f16b6593408,29,54),(0x38951ac410e131bc9ce,29,58),(0x9074a98d3443bcfbfc,31,51),(0x17711c8eba14783a7a8,32,32),(0x1f09a82a10f92bc006e,32,51),(0xb0e8f0dbfeb286ba7e,32,52),(0x1f19df35279243c414,32,53),(0x142f1b09eed9e821b88,32,54),(0x78fdf4bad88f37008,33,40),(0xff7e20ee71a37d306e,33,48),(0x9d3907089724bf3992,33,52),(0x2d01ae136960aa2d2bc,33,54),(0xdb0eb4991ae3e5c9b,38,45),(0x1066dba5cbd0d40e56,38,48),(0x49c4330d84f69610df,38,54),(0x1ce3e44a184d81715a,38,57),(0x282b2de38dbd47c7a,39,45),(0x55bfeb1b4997e2a1b,40,53),(0x734284d1397db79ae,40,55),(0xd0719ce246501c234,40,57),(0x425f221e4ecf2a1b5b,40,58),(0x2aab83c0a5b57d779,41,48),(0x210e738414b6d41fb,41,54),(0x23c0f5477192d24ee42,48,53),(0x2ff389695a2eb93740d,52,53),(0x1435e94cd2e84f5ad9,56,57)]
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
theorem conclusion : AffineWireTree.Solves t5483 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5483

namespace W113Vega13.C00.N5485
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5485.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2af97d0898f0504,0x110101011201,[.raw 2 0x35ddd7d 6 0x13702013102]⟩,⟨2,0x9e37f8ecb263c04,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b02053a05330530052e052c02180216020e040d0f13]⟩,⟨2,0x1fd248a78f3eee2,0x110101011021,[.raw 2 0x35ddd7d 10 0x1330204020306013102]⟩,⟨2,0x14e2aea5dd1bb60,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b0219330f2e012804200a190a160a150414040d0a0a4115]⟩,⟨2,0x662dee0130f9dea,0x110100211100,[.raw 2 0x35dfd5f 29 0x12b020a044b3a019636642e032802276e191e173c161e151e0e03c215]⟩,⟨2,0xce069c76469dac,0x110101010021,[.raw 2 0x35dddfd 10 0x1330204040131020304]⟩,⟨2,0x5838f82eda142fc,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0xca5a760e5147e96,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x5918cca03077ec,0x1211011000011,[.raw 2 0x1d75ff5 23 0x53a05330530052e052c02180216020e040d0f13012b02]⟩,⟨2,0x1eb902ae7a01fba,0x1001010100120,[.raw 2 0x1f777df 10 0x1310201330204020306]⟩,⟨2,0x5181bff79317278,0x1001010101120,[.raw 2 0x1f7775f 10 0x1310203040133020404]⟩,⟨2,0x3f5680cfee3e560,0x1201011000011,[.raw 2 0x1f75ff5 10 0x12f020c04012b020a04]⟩,⟨2,0x124d32a9216017e,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af11013a020a04]⟩,⟨2,0x66b6ad4e6a9e362,0x1201011010011,[.raw 2 0x1f75df5 25 0x53b0a360a2f041a021902180211020f080d1913013a020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5485.length) := [(0x479343797bbffaa,4,40),(0x925b4273eaeb2b82,4,48),(0x75bbe5f97344df2,4,57),(0x4added0d2a9b530,7,14),(0xb6978c974a15948,7,57),(0x131776354e3542dc,10,29),(0x4e387692fbdd0,10,38),(0x2bc2cfedb16c0e,10,44),(0x1470544cef7d270,13,13),(0x4a140e59afe69e0,13,14),(0xcf549abb1194d50,13,24),(0x76d2e3535862e98,13,29),(0x14b14fcfc8bd0ae4,13,48),(0x4815f0b0240a0a,13,51),(0x1e7e8d32f709e0e4,13,57),(0x6341d5c0fee6098,13,59),(0x4dc565a3985d660,14,14),(0x210bb26e789d3bc,14,31),(0x273a00cb98dad214,14,36),(0x5bbb62962d53038,14,46),(0x5c0f09e0cb19f2a,14,47),(0x32099c0221b4884,15,24),(0x4f4cf96d8802a5e,15,59),(0x26f0e0a57eaf674,21,25),(0x19031def5a2046c,21,31),(0x5b64ad74843e51a,21,46),(0xca590cf109f50c0,22,31),(0x2f04c10942b8a778,22,35),(0x70b403b19a43232,22,46),(0x2007c4c386602fd0,22,59),(0x26fdd7826d9f934,24,31),(0x1a551d940bfdaba,24,38),(0xbd0430d3655554,24,40),(0x34379b423d6f1fe0,24,46),(0xb1a8e6df4aad29e,24,47),(0x14860b73a6c5ccb2,24,48),(0x84c6f6ca1457140,24,57),(0x5a61d6a83012064,25,25),(0x127ed2bd588bd02,25,54),(0x15c25cc9e913bebe,25,57),(0x454f694f0b6649c,26,35),(0x178bac8054c53a90,26,58),(0x74229fb81fc748,29,32),(0xe047c4892c7c7f2,29,46),(0x6816126ad962c8,31,31),(0xe002ab9ede3f8c,31,55),(0x8f007feb41d7d84,31,57),(0xc093fd7023fb640,32,32),(0x87af9b78bd717ba,32,51),(0x33b5f37971af862,32,52),(0x15fec0341814b6f0,32,54),(0x9d7571d37781090,32,57),(0x114673a10f650f06,32,58),(0xa525624490a30,33,40),(0xef8f44cdb275dca,33,46),(0x197218bd63a300c4,33,48),(0x18ebcca956d1de42,33,51),(0x96ed9a6eb105b9c,33,52),(0x4290668d4033d9a,33,54),(0x6fc6f7e1aeb4d98,33,58),(0xcafe5ef637c2d98,35,35),(0x822e3ea27d9f33,40,55),(0x2f930fb3fdd1b4,40,59),(0x80a6697403763ce,45,45),(0x1ca125f0fe4e8f9,46,49),(0x78cb781d7d69d5,46,57),(0x2320a74718304d10,47,51),(0x519fdbfa547473b,47,54),(0xe68eae72c1dac84,47,59),(0xbe5648c97ce4112,48,49),(0x1e3b9c3bb72b1bd,49,54),(0x599d6709c26e242,54,59),(0x6b62b1c983d22e5,57,59),(0x10a98bc5ec51b506,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2c3bc0cc42688f8,![3,-2,1,-2,1,2,4,-4,1,2,0,-4,-1]),(0xa0a9fb7b70ec54,![3,-3,1,2,1,1,-3,2,1,0,1,0,-4])]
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
theorem conclusion : AffineWireTree.Solves t5485 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5485

namespace W113Vega13.C00.N5486
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5486
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5486.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x117dda1aae,0x110101011120,[.raw 2 0x35ddd5f 10 0x12d020404013b020c04]⟩,⟨2,0x16d6f49f4c,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af11013b020c04]⟩,⟨2,0x267548b7aa,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x8bccb3382,0x110101011102,[.raw 2 0x35ddd5f 8 0x13702013b020c04]⟩,⟨2,0x1e1db99836,0x110101011201,[.raw 2 0x35ddd7d 6 0x13702013102]⟩,⟨2,0xf211c1288,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d02013b020c020406]⟩,⟨2,0x78a7dce86a,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b02053b053a0a30052e052c0214040e040d1411]⟩,⟨2,0x13064b573a,0x210100111100,[.raw 2 0x3ddf55f 10 0x12b020a04012f020c04]⟩,⟨2,0x836c04f318,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x1bfa6c68b0,0x1001010100210,[.raw 2 0x1f777f7 6 0x13102013702]⟩,⟨2,0x151799558a,0x1001010200011,[.raw 2 0x1f77ff5 24 0x13b020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x151988f1f2,0x1201011000011,[.raw 2 0x1f75ff5 10 0x12f020c04012b020a04]⟩,⟨2,0x472f523fc,0x1211011000011,[.raw 2 0x1d75ff5 21 0x53b053a0a30052e052c0214040e040d1411012b02]⟩,⟨2,0x4a31a511a,0x1001010200111,[.raw 2 0x1f77fd5 21 0x5360535021902180416020e0a0d0134020a020306]⟩,⟨2,0x5e843db98,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af11013a020a04]⟩,⟨2,0x2ee3fa23ca,0x1211011010011,[.raw 2 0x1d75df5 22 0x12a01290128012701261421141a460d01af11013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5486.length) := [(0x150e4f6d8f4,3,15),(0x456d5feb6c4,4,48),(0xf53929933c,4,57),(0x87bdbfe38,10,13),(0x93af3e3490,10,14),(0x1d1b5787a0c,10,31),(0x186adb7ecbc,10,45),(0x5f17f5bfc4,10,46),(0x6b22ab7a24,13,13),(0xdc786acf20,13,24),(0x103e387a90,13,31),(0x20029e17aa,13,44),(0xd06995c1b4,13,48),(0x1349a3bf3ba,13,51),(0x11c14849834,13,57),(0x3bc28130a0,14,14),(0x1a6e44e0e8,14,22),(0x18872cd388,14,31),(0x54777810d8,14,36),(0x2b509bf624,14,45),(0x16bcd4400e,20,45),(0x62c228cc4,21,32),(0x1406ede9fe,21,46),(0x9899343f0,22,31),(0x158ba56798,22,32),(0x2ec2df7f0,24,32),(0x1f8c8aa424,24,38),(0xdc806dea,24,40),(0x93095dc22,24,45),(0x31904133f6,24,46),(0x4a797a66ce,24,48),(0x8c99127e3a,24,51),(0x8beb4b4c8c,24,57),(0x3cdc22664,25,25),(0x1418d028a8,25,29),(0x49295f4480,25,32),(0x1509111408,25,35),(0x982655ffa,25,48),(0x270bb8a9f2,25,57),(0x982655ffa,25,59),(0x17d7f029d8,26,48),(0x37f7b7b838,29,32),(0x12e71eb5afa,29,46),(0x4a797a66ce,31,45),(0x581452e8bc,31,49),(0x7815567704,32,32),(0x11a5a95d402,32,48),(0x5c721a44,32,52),(0x52b5a2ba54,32,53),(0x7e24aa5ada,32,58),(0xcfe11b6d34,32,59),(0xd21c1e88f6,33,48),(0xeeea7d0ee0,33,51),(0xd664c5b35a,33,57),(0x11b18c4a2aa,33,58),(0x3d2929bb5a,33,59),(0x106c879426,38,45),(0x19dd3ff740,40,55),(0x63728ea177,45,45),(0x34f2a9084f,46,55),(0x1757fa76fe8,48,49),(0x15dcc3c3f5e,49,58),(0x32fb8a4cc0d,51,55),(0x20e2d9d6f1,55,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5486 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5486

namespace W113Vega13.C00.N5488
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5488.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5ecd887d56f8ad76f0,0x110101010021,[.raw 2 0x35dddfd 10 0x1330204040131020304]⟩,⟨2,0x1e3fa5525039d6f4a,0x110101011021,[.raw 2 0x35ddd7d 10 0x1330204020306013102]⟩,⟨2,0x1acce81108a1eefe96,0x110101011201,[.raw 2 0x35ddd7d 6 0x13702013102]⟩,⟨2,0x7c9e5ca56dd21f1578,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x446a0087a65d9b822,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xe06241a9df04aae8,0x1001010100120,[.raw 2 0x1f777df 10 0x1310201330204020306]⟩,⟨2,0x14df9196fcd8183a7a,0x1001010101120,[.raw 2 0x1f7775f 10 0x1310203040133020404]⟩,⟨2,0xf9ac91a3cbf06372,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x2fd2d4bfe533e2af2c,0x1201011000011,[.raw 2 0x1f75ff5 10 0x12f020c04012b020a04]⟩,⟨2,0x75ae48c649bd11654,0x101021000011,[.raw 2 0x377dff5 8 0x12f020139020304]⟩,⟨2,0xea5229497ffe5b4ea,0x101001021011,[.raw 2 0x377df75 6 0x13802013902]⟩,⟨2,0x392ae8ac6bc1a9b69c,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x11b9802341e3e68f82,0x1001010200111,[.raw 2 0x1f77fd5 21 0x5360535021902180416020e0a0d0134020a020306]⟩,⟨2,0x339c2d462fdb114d3a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x1358b418ee0278f3f6,0x1011011020011,[.raw 2 0x1d75ff5 6 0x13a02012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5488.length) := [(0xbf609049303b7fa69c,3,13),(0x5c9feffb45a31c8efc,3,15),(0x7dec4592d198c3ee,3,38),(0x2008315f42bb4c95e4,10,31),(0x5e145b58e1c565b9e0,13,24),(0xef866f9bd0fd36efc,13,31),(0x66f4066bbfaaa510ae,13,45),(0x9c2dcdc86a25415c2c,13,47),(0x10f5586d2782c0c3380,13,48),(0x561a8194632f019a,13,54),(0x2f2453d56e7df29514,14,14),(0x33a4392f530eb262a8,14,22),(0x137f7b62b0e7dcbadc,14,31),(0x1160c99362aba724de,14,45),(0x5d3f7b983fdaed1d0c,14,46),(0xed9cdce7e056787ea,14,47),(0x18cc9a0b08dc19181e,14,54),(0x965f63d7262e1fccc,15,24),(0xf85fee96bebd9a38,15,31),(0x18cbc5427d034e7084,15,48),(0xce15d7cdfed3ba0c,15,55),(0x65304a2b83737c5e,15,56),(0x117e7695d12ac27dbe,16,47),(0x1302942cb011dcd808,17,46),(0x2d65dbb161254c43ba,20,45),(0x2522aefe0c3a327194,22,31),(0x987453cdd16d52abbc,22,32),(0x17293f211f2e6788b8,22,45),(0x402cbd77e68d3a85c0,22,46),(0x3686dde83b5441f5d8,23,32),(0x3e4ff17295c991e208,23,35),(0x1600a1033b9eb2d902,23,53),(0xd60128b67a821991a,24,38),(0x9252f7d6f23ca233c,24,40),(0xcd147dbca0f0752b2a,24,46),(0x941d67c4a1a78f594,24,48),(0x20843891f6f3c678b2,25,54),(0xbdc8d0bf3a81d307c,25,55),(0x351127ae39490d4636,25,56),(0x1ceb162f3ece8880d58,26,35),(0x96bd070ad8920bfd08,26,48),(0x7dd32c32e4cd8d8c06,26,54),(0xf3592737d4fa1fe84,28,32),(0x6e69994a1cb61f3fe,29,46),(0xf21bd09f845e0044f0,29,52),(0x5f9271791e5c115a60,29,54),(0x1046a63347513bddbe,29,57),(0x1265db56d27873f568c,29,58),(0x4e05ed832fbb1f13a,31,44),(0x5b230b57e488179fa,31,51),(0xa17e269313887cd524,32,32),(0x4c68d9dcb072f230c6,32,51),(0x325b878116449f4f3e,32,52),(0x1144a0df1919ed32316,32,54),(0x11dc067d5b38a2698,33,40),(0x58ff92e0fa3db87e9c,33,48),(0x13eec82e8caafbddee2,33,54),(0x77c196e4ccd2fff1f,38,45),(0x48738fb692e8c8875,38,48),(0x17f7502a1c0ca0f265,38,54),(0xea2ed656c1afbbcd,39,45),(0x2214aa39c7323f02,40,45),(0x6bcc03b7da6385bcf,40,53),(0x8142a4aaa6c58c887,40,55),(0x308481a40ba221dbc,40,56),(0x192004b49d2be020e4,40,58),(0x37019288150cbf1e85,43,43),(0x762d0addcb1facc6de,43,48),(0x3ca49f92d41c1e1b9,44,45),(0x9efd45ad0cb6a663a8,48,53),(0x127e52842ec6bedc53,51,57),(0x959c3fa43a98be9fbd,51,58),(0xe3e183af6a9a320e3a,52,53),(0xf449d34982816f676,53,54),(0x8217a4acb5fd99d452,55,57),(0x239d40a670eb955d68,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5488 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5488

namespace W113Vega13.C00.N5490
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5490
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5490.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2cf1800245510efa2ef578,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b02053a05330530052e052c02180216020e040d0f13]⟩,⟨2,0x169ce2f0d6a3f0016a0a98,0x110101010021,[.raw 2 0x35dddfd 12 0x13901380133060131020304]⟩,⟨2,0x3a0e3369e1e3db496f8716,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x1f20c58ac27050a25f4f78,0x110100201100,[.raw 2 0x35dff5f 24 0x13a020a04012a01290128012701261421141a461901af11]⟩,⟨2,0x26c9c839b51fbce1d6e0d8,0x210101011100,[.raw 2 0x3dddd5f 27 0x13b0201fa3a01af3601af31032907286422321a3216780d02ac13]⟩,⟨2,0x34eacaa4f4869bb8ebbc8,0x110101011200,[.raw 2 0x35ddd7f 17 0x13b0205360535021902180416020e0a0d]⟩,⟨2,0x9b5f717dd368cae30167e,0x100101010021,[.raw 2 0x37dddfd 14 0x13901380136060131020a020306]⟩,⟨2,0x61e9a86a21e1ca9d292e2,0x1010120111100,[.raw 2 0x1ddf55f 8 0x139020304012f02]⟩,⟨2,0x9cafe8b35c477f9d6730,0x110101001021,[.raw 2 0x35ddf7d 12 0x13302030401390138013106]⟩,⟨2,0x194fc78169067bcbd4e1e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1dd0f202335c62607a1e28,0x100101000021,[.raw 2 0x37ddffd 14 0x13602013901380131020a02030a]⟩,⟨2,0xca15389e232cb9b7a1348,0x101021000011,[.raw 2 0x377dff5 8 0x12f020139020304]⟩,⟨2,0xa7e85702833dfac56b8da,0x110100210100,[.raw 2 0x35dfddf 23 0x135020a04053a053805300a2e021f0219021704160f11]⟩,⟨2,0x57b5b1bc8e41cd73238a2,0x1001010200110,[.raw 2 0x1f77fd7 12 0x131020134020a0203020008]⟩,⟨2,0x7a670501a2185ce43995c,0x1001010101120,[.raw 2 0x1f7775f 12 0x13102030401390138013306]⟩,⟨2,0x107841efef507417bf932c,0x100101210000,[.raw 2 0x37dddff 22 0x13402012a01290128012701261421141a461601af11]⟩,⟨2,0x7d33d7a8896c49cbd3004,0x110101210000,[.raw 2 0x35dddff 33 0x134020a047d3a0538783605300f2e0427021f018a1a06182c176416300e03e019]⟩,⟨2,0xad52b859e1b60a0a8be52,0x201001011011,[.raw 2 0x3f7dd75 25 0x13802143a0f3905330530052e052c02180216020e040d0f15]⟩,⟨2,0x15a857da97824127a86a5c,0x100200101100,[.raw 2 0x37ff75f 17 0x13a02053b0a33021904180216020d050d]⟩,⟨2,0x113c2dc9625544167625e,0x1001010100211,[.raw 2 0x1f777f5 17 0x5360535021902180416020e0a0d013b02]⟩,⟨2,0xaee0609d61df448343486,0x1001210100011,[.raw 2 0x1f777f5 27 0x196364b3319310429012832220a1950183c160a0d01af15013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5490.length) := [(0x36a1f83a34753f299cb0e,10,39),(0x13d013aebef3c3d1d2d280,13,13),(0x81a54929c19544b5644ac,13,16),(0x2e20aa390af32f8f5893ac,13,24),(0x1e91d54ea13c7ae9e5acc,13,29),(0x19c958f7df683cf792c3e0,13,31),(0x28daf34582dc2b4084a0,13,39),(0x1e66488339ce723d3b0b8,13,40),(0x4193a3208dc433f7c41416,13,48),(0x63d4f64c867bdaa2c5ae90,13,56),(0x1b2762d0bcafff525d9394,14,14),(0x43cca8fe06a01f5ee54d0,14,16),(0x3b76e25f7268bea161010,14,31),(0x1338cb49151f51668efa4,14,39),(0xd17e2fb7b12cb8df5dfb8,15,15),(0x3a7cacb88f3045fabbe88,15,31),(0x124e36ebca0aeaf1def79a,15,48),(0xcbf1fe41f368ccb0de4ea,15,58),(0x23e3adb6be3f7194eb234,17,48),(0x37fede4af4df5dff01720,18,25),(0x6a16f504093ed5d0f147e,19,48),(0x8bec0beeba2f955654982,19,54),(0x8e73cdd461a6bca6caa5c,20,21),(0x82e4eaa0aa0c23c61fdc2,20,44),(0x76ff7ddb03de71057d8c0,21,21),(0x51918fbb4fbe54861538,21,29),(0x11318c12c1624ccddc646,21,40),(0x8da7ef4476bd2682a521c,21,46),(0x265c75ec4e6cfc031fdf98,22,22),(0x21614e64ee7c37186e0c4,22,31),(0x25510e998dc30a0379b78,22,40),(0x484bbb9a50d7094f26e2dc,23,52),(0x14b5858f2376574f235b94,24,25),(0x5b7ac217ca61593e606f8,24,32),(0xa13d82e1f69b77cd2f778,24,38),(0x49e00a4bc13ef1f5b5c4a,24,40),(0x673ac3015602b2267a9b0c,24,46),(0x3612e1f94db6bb1dd4a890,25,25),(0x8910edf5b73164784780,25,40),(0x35826ae624c457b99e3a8,26,40),(0x7756f1b31275fb51fe41e,26,48),(0x2e7efc9c3fb215b98da926,26,54),(0x5e8426a535dd453ff80a98,26,58),(0x11c44b4df3f9b8cd52a66,27,48),(0x16272841106491d5ad5cc8,27,51),(0x17e31bc7f9e6640f5a230,28,32),(0x4dba5b6c38d0bd138b3e0,29,29),(0x19eadf70867bc4979dfba,29,38),(0x2ed84b867e677f3140fb4,29,40),(0x13ffc9acdca00fd6a4a7da,29,46),(0x6ae9333d687952d96176,30,58),(0xf038d74a3e582772a84,31,31),(0xf07860d714e15a4928074,32,32),(0x89e31860ec0d40f319637e,33,54),(0x4c5a1f0b0ee1d02778de4,33,56),(0x3e77ba0d401191f7bafb46,33,58),(0xff599f13f199c884708fc,38,51),(0x58d9422cfd8e305955972,38,54),(0xfdf0277b3a15be5dd6b85,38,58),(0x171c0cb3ec85cb3799c3d,39,49),(0x12af6ccebe15a3ff08862,39,57),(0x674fb7f29cab112e6f2eb,39,59),(0x1982b9ce262811d64429b,40,44),(0x14becc2a5a9b1b81f8014,40,55),(0x58b538f09cf9d7dd219f7,40,57),(0xe7918acb055947c3f6e58,40,59),(0x2c3230f1e1331b628a39b,41,46),(0x12309b7639876c0cefe673,41,54),(0x11afb7010c9ffd273fc87b,41,59),(0x775ca9156375248322e12,42,51),(0xdc9d34e6cbcc896b5a0a,42,59)]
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
theorem conclusion : AffineWireTree.Solves t5490 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5490

namespace W113Vega13.C00.N5491
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5491
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5491.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3d3745fa708,0x110101011201,[.raw 2 0x35ddd7d 6 0x13702013102]⟩,⟨2,0x4ebb12d03a6,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0xc34b2a6430,0x110101011102,[.raw 2 0x35ddd5f 6 0x13702013b02]⟩,⟨2,0x1b122254890,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d02013b0139013806]⟩,⟨2,0x69695ea9228,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013b02]⟩,⟨2,0x9ea4d51d9b6,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b02053b053a0a30052e0a2c0214040e040d1911]⟩,⟨2,0x531f2e6a838,0x1211011000011,[.raw 2 0x1d75ff5 21 0x53b053a0a30052e0a2c0214040e040d1911012b02]⟩,⟨2,0x8cb3debd618,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x34186ba7276,0x1001010100120,[.raw 2 0x1f777df 12 0x13102013901380133020308]⟩,⟨2,0x120d299fd38,0x1001010101120,[.raw 2 0x1f7775f 12 0x13102030401390138013306]⟩,⟨2,0x31406f32632,0x1201011010011,[.raw 2 0x1f75df5 21 0x538053602190218020f020e020d0a0f013a020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5491.length) := [(0x1b1de42b9de2,2,58),(0x28939e9035a8,3,13),(0xde193f90060,3,15),(0x290846cb2b50,3,26),(0x25d164bbc988,10,24),(0x28ab42feae00,10,31),(0x261e00b718,10,33),(0x1b0a1f5bb424,10,45),(0x1c349109ba78,10,47),(0x2cc505d76576,10,55),(0x64112c6ca10,13,13),(0x130d8d9bd4,13,22),(0x12f77442e130,13,24),(0x3578114b258,13,29),(0x7953dc62170,13,44),(0x8901d15d4e2,13,45),(0x223ef8dc0240,13,48),(0x78e2d178208,13,51),(0x47f0a66f674,14,14),(0x1299d901920,14,22),(0x31c7eb04e90,14,31),(0x58da0d22c00,14,44),(0x3be12e1d92a,14,46),(0x3be12e1d92a,14,58),(0x28156122fd0,15,45),(0xdd9e1d82cbe,20,45),(0x1ae33402616,21,57),(0x150f0b5f2f24,22,57),(0x1bdaa0269e6,24,38),(0xdab61ecc72,24,40),(0x149b949b1cb8,24,46),(0xd54dd8af068,24,48),(0x12fb937a8018,24,58),(0x852f9033f8c,25,29),(0x34002413940,25,35),(0xe582d6c5c8,26,35),(0x11a9abe4920e,26,58),(0x2d610ad4650,28,32),(0x15bc9542cb8,29,32),(0x148e72b8e934,29,46),(0x9385faf974,29,56),(0x6acf5af37e8,31,49),(0x8815bd31c1c,32,32),(0xd54dd8af068,32,48),(0x175229bc3cf6,32,51),(0x8ef80ff9e48,32,52),(0x1a001209ca0,32,58),(0x1aa9bb15e0d0,33,48),(0x28156122fd0,33,51),(0x17b4355c7604,33,58),(0x4fce0aeae8f4,35,35),(0x16ca726f0bc8,36,56),(0x13e77148ff,38,45),(0x2254f49c68d,40,55),(0x4f7739fa0a,40,56),(0x22e330b9e322,44,45),(0x4e9777d86aa,45,45),(0x18f06de8a1e,45,48),(0x21d4d3bc6e0b,45,58),(0xa27d82d8d4a,46,49),(0x3effce050ca,46,55),(0x14adbcc158bc,46,57),(0x3204901164c8,48,49),(0x66beffdee0c,49,54),(0xdf2df0efed1,49,58),(0x56407036f8c4,51,55),(0x1e8d3d574b65,51,56),(0x1a794c18a3,52,56),(0x1bec7ab7eec7,54,57),(0x9f46a441642,56,56),(0x18e13ce1b7f3,57,58)]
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
theorem conclusion : AffineWireTree.Solves t5491 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5491

namespace W113Vega13.C00.N5492
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5492
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5492.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4edfe3368,0x110101011201,[.raw 2 0x35ddd7d 6 0x13702013102]⟩,⟨2,0x9ef62ffcc,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x98369bf5e,0x1001010100120,[.raw 2 0x1f777df 10 0x1310201330204020306]⟩,⟨2,0x453964b08,0x1001010101120,[.raw 2 0x1f7775f 10 0x1310203040133020404]⟩,⟨2,0xeca0967f2,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201310130012c06]⟩,⟨2,0x513693d8c,0x210100111100,[.raw 2 0x3ddf55f 12 0x12b020a0401310130012f06]⟩,⟨2,0x38f693786,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x453964b08,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1310130012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5492.length) := [(0x26446fdcf8,2,35),(0x3b7e7789d6,2,56),(0xc52513854,3,13),(0x8695d989a8,3,14),(0x4c5df51190,3,26),(0x246caca61c,3,33),(0x4bc06c3962,3,45),(0x1b5cb380ae,3,49),(0x319a521e,4,38),(0x6f7b597c8,4,43),(0x4994a3c964,4,48),(0xfd46c16f8,9,25),(0x15f56147c4,10,24),(0x6c29ad53c8,10,47),(0x27019a704,13,13),(0xd69cc6fc,13,24),(0x61b808dbc,13,29),(0x1165341e00,13,45),(0x126bb26d62,13,47),(0x1569435106,13,48),(0x8ee5db618,14,14),(0x8eb25e10,14,25),(0x7c183824,14,26),(0x9d6d32b6c,14,35),(0x2e567a6be,14,47),(0x225e642636,14,56),(0x7a3dab4c0,15,24),(0xc52fb8084,15,45),(0x61fe65a08,20,45),(0x2121b0a8a,21,55),(0x138ef33774,22,32),(0x274bf0b0a,22,45),(0x15a1ef7728,22,56),(0x8eb25e10,23,32),(0x1a7ff20a64,24,34),(0x5199691384,24,35),(0x1d6efcd56,24,38),(0x288b612a,24,39),(0x1cac009e4,24,40),(0x12c0e43644,24,45),(0x21be59b43a,24,46),(0x18293ce6,24,48),(0x4cc37120e,24,52),(0x8dc228ad2,25,55),(0xe4ba0d92c,26,35),(0xaee3d955c,26,43),(0x11cd0e159e,26,56),(0xdf4cdc60,28,32),(0xdb7b96bac,29,46),(0x18293ce6,31,45),(0x148a72d578,32,32),(0x18293ce6,32,48),(0x324128631a,32,54),(0x1547e2ead0,32,56),(0x2fb6d0bc,33,40),(0x913436e0a,33,47),(0x94395e7d6,33,48),(0x1666baa,33,54),(0x6ae7e0676,33,56),(0xe20d799434,35,35),(0x225a12814a,35,50),(0x83b6edb72,35,55),(0x148fe60e8,40,55),(0x37bdacbe4,43,49),(0x73d8320db,48,49),(0x7011c089c,48,55),(0xe6ab94317,49,49),(0xa24622953c,49,54),(0x33f73b3a5,49,56),(0x923c2fcb27,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5492 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5492

namespace W113Vega13.C00.N5495
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5495
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5495.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x677cd92f4,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013702]⟩,⟨2,0xd5ffdf38d,0x1001010101120,[.raw 2 0x1f7775f 10 0x1310203040133020404]⟩,⟨2,0x2b37b9703c,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b020a3719360a300a2c012801270a160e0e140d5f13]⟩,⟨2,0x10ddbc1db0,0x110201010011,[.raw 2 0x35fddf5 10 0x1330204040139020904]⟩,⟨2,0x26f318fbb3,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x6a64016f2,0x1001010200111,[.raw 2 0x1f77fd5 21 0x5360535021902180416020e0a0d0134020a020306]⟩,⟨2,0x15960f44bf,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139020404012c02]⟩,⟨2,0x14de35c283,0x1001010200011,[.raw 2 0x1f77ff5 24 0x137020004012a012901280127012614214620141a01af11]⟩,⟨2,0x28b1b81da,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13902012c020404]⟩,⟨2,0x677cd92f4,0x1211011000011,[.raw 2 0x1d75ff5 23 0xa3719360a300a2c012801270a160e0e140d5f13012b02]⟩,⟨2,0x3c61d3b01,0x1001010110021,[.raw 2 0x1f775fd 10 0x1370204020006012d02]⟩,⟨2,0x350a154c5,0x1001010101020,[.raw 2 0x1f7777f 23 0x1370203040f3514240c21041d02180615020e040d2311]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5495.length) := [(0x42eda93c8,2,40),(0x5a8af3d86c,3,13),(0x3838730da0,3,22),(0xad852fa20,3,26),(0xf45eb934,3,30),(0x3e04ddb174,3,31),(0x930ecc979,3,38),(0x32c7a5aab,3,39),(0x1662350cf0,6,29),(0x84584006,13,13),(0x6f00e0e7e,13,29),(0x3838730da0,13,47),(0x7731af7848,13,48),(0x14667b424a,14,14),(0xe34e07c9c,14,22),(0xd5078893,14,39),(0x8a59f1b8,14,40),(0x1f7c9e3554,14,44),(0x3edb18e51f,14,45),(0x15e76c8ba6,14,51),(0x767f7b0b6,14,54),(0x20b30fb5d5,14,55),(0x3028b80035,14,57),(0xc983f4888,17,32),(0x159c1df68,20,32),(0xcef9b25e8,22,31),(0x3ccbc7fe4,22,33),(0xcdaa0168,24,31),(0x75a636ba6,24,38),(0x25db6e415,24,40),(0xa6d9142ff,24,45),(0x217ec738d8,24,48),(0x1c1c3986d0,24,54),(0x41df7f19f5,24,55),(0x1cce6bd876,24,57),(0x8759089b8,25,29),(0x8a4fcfefca,26,35),(0x8df0af4a5,26,47),(0x48b2ad08bd,26,48),(0x133d2e922b,26,54),(0x385a19e6cc,26,55),(0x139f7a5582,26,57),(0x107d641b70,28,32),(0xe495d0550,32,32),(0x196885d22,32,38),(0x13a32c693,32,39),(0x208ae5963,32,40),(0x29aa93ca73,32,55),(0x6786ad55e6,32,57),(0x205703dec4,33,43),(0x1ed4a058f,33,45),(0x1f7c9e3554,33,48),(0x251c30b6e6,33,51),(0x259c10c68a,33,54),(0xd36c10dd4,33,55),(0x1ed094dbfa,33,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5495 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5495

namespace W113Vega13.C00.N5497
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5497
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5497.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x76537f0f0bec,0x110100211100,[.raw 2 0x35dfd5f 32 0x12b020a041e3a05375a361e2f732e012a3c232219241722161a150c1202c519]⟩,⟨2,0x5c718f7a0f4c4,0x1001010200111,[.raw 2 0x1f77fd5 21 0x5360535021902180416020e0a0d0134020a020306]⟩,⟨2,0x2610da81ecae4,0x110101011120,[.raw 2 0x35ddd5f 19 0x537052d042102200218020d0a0d0137020004]⟩,⟨2,0x7c55032d9a11c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x8b6d20a6be2c,0x1001010100120,[.raw 2 0x1f777df 10 0x1310201330204020306]⟩,⟨2,0x1f2fe382e4304,0x1001010101120,[.raw 2 0x1f7775f 10 0x1310203040133020404]⟩,⟨2,0xaaaa78212eb0,0x110101011021,[.raw 2 0x35ddd7d 10 0x1330204020306013102]⟩,⟨2,0x12ab812ef19524,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b020a370f360a330a300a2f012801270a160e0e140d5f15]⟩,⟨2,0x11114ae136f094,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x2fa17b9da235c,0x1001010110021,[.raw 2 0x1f775fd 10 0x1370204020006012d02]⟩,⟨2,0x40771445e1c6a,0x1001010200011,[.raw 2 0x1f77ff5 24 0x137020004012a012901280127012614214620141a01af11]⟩,⟨2,0x10c2882ba368e,0x1001011200011,[.raw 2 0x1f75ff5 32 0x1e3a05375a361e2f732e012a3c232219241722161a150c1202c519012b020a04]⟩,⟨2,0x302b1b3799ce8,0x110101010121,[.raw 2 0x35ddddd 23 0xf3514240c21041d02180615020e040d23110137020304]⟩,⟨2,0x4db3b533139f4,0x1210010000111,[.raw 2 0x1df7fd5 19 0x13a020537052f0420021d021802120a030a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5497.length) := [(0x403821dc785c0,3,14),(0x27585bc702b50,3,22),(0x1d97ca86711bb8,3,26),(0x122e3d35605e48,3,31),(0x89ee6ead025a0,3,33),(0x1d498da91b5c4,3,38),(0x240455109a6220,3,56),(0x34864f49bca40,3,58),(0x1d062bad8df58,6,22),(0xe3b5d46a67c4,6,40),(0x26d95fb4f42770,10,31),(0x4ffb1ea53f98,13,14),(0x767cdda28d5e0,13,24),(0x3ae15232a0c8,13,40),(0x6958161b88c28,13,47),(0x272be09dbd11b0,13,48),(0xb7e95af507160,13,57),(0x152fbe5274e50,14,14),(0x7281c424a8250,14,24),(0xca133a72237a0,14,31),(0x6879b2c1d2b8,14,38),(0x18c77adb60cbc0,14,45),(0x70d7d6afab26a,14,46),(0xf47d183d3484c,14,48),(0x2805590b8ca9ce,14,55),(0xc36d655372f9e,14,58),(0x72b3460a70a28,17,58),(0x6847972674de8,18,32),(0x8e456ff254ed0,20,32),(0x29f7d95ccfb0,21,21),(0x4728d261406d4,21,46),(0x2df56f8b35160,22,25),(0x68eb9f680738,22,47),(0x4728d261406d4,22,56),(0xdd59f4533706c,22,58),(0x963cfbd3a04e0,24,32),(0x286a0338920cc,24,38),(0xe73b866802a4,24,39),(0x1b0eff9600fb4,24,40),(0x104b2f9e0242c4,24,48),(0x4650e940e8588,24,51),(0x5c3aa22e87db8,24,54),(0x2fa46d01a1a3c8,24,55),(0x4c60ad147fc06,24,58),(0xcf20390a8c928,25,54),(0x1a83b95a62b2c,25,57),(0x132f3d6f4d9510,26,35),(0x1526a8637e50d0,26,48),(0xd1d73ed00e70,26,54),(0x20cd468ce46b44,26,55),(0x55941be13426,26,58),(0x117cab774d5930,29,57),(0x72b3460a70a28,31,58),(0x1056c33a2db478,32,32),(0xc55d4997d78,32,39),(0xa9e111ff9ae4,32,40),(0x6f0905351cbbc,32,43),(0x52baf4ed9bb78,32,54),(0x15198d4883f7bc,32,55),(0x8a5fb0128dc0,33,40),(0x104505b409eb10,33,45),(0x104b2f9e0242c4,33,48),(0x1999459cca98a8,33,54),(0x193020452e49e8,33,55),(0x248486e979a54,40,57),(0x4815ae542f9ad,43,58),(0xb22634797f3f1,50,58),(0x390f12ccce1234,55,57),(0xec3b3a24b5348,57,57),(0x23905435aa22a,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5497 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5497

namespace W113Vega13.C00.N5498
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5498
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5498.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x38260e2,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b020a370f360a330a300a2f012801270a160e0e140d5f15]⟩,⟨2,0x3ff03e,0x110101011120,[.raw 2 0x35ddd5f 19 0x537052d042102200218020d0a0d0137020004]⟩,⟨2,0x2b71e55,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x68f083,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0201370204020006]⟩,⟨2,0x20e5bb7,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x17be804,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013702]⟩,⟨2,0xa669ea,0x1001011200011,[.raw 2 0x1f75ff5 28 0x5373c36372e012a3c2316191817161602150c0e01af15012b020a04]⟩,⟨2,0xb7f241,0x1201011000011,[.raw 2 0x1f75ff5 25 0xa3705360f300f2f052e052b021a0218060e1913012b020a04]⟩,⟨2,0x9c551d,0x1211011000011,[.raw 2 0x1d75ff5 25 0xa370f360a330a300a2f012801270a160e0e140d5f15012b02]⟩,⟨2,0x866028,0x1001010110021,[.raw 2 0x1f775fd 10 0x1370204020006012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5498.length) := [(0x698c78a,2,22),(0x107df2d9,2,43),(0x20be4ab3,2,48),(0x32e51d2,2,55),(0xf4ea638,3,15),(0x120e7024,3,33),(0x636de35,3,56),(0x1c2dfd4,4,22),(0xef427d,4,40),(0x1633e98b,4,43),(0x1357603f,4,48),(0x1e39c42a,4,55),(0xcf57394,6,58),(0xe33ffa,10,24),(0x1fee47a,10,31),(0x8137cdb,10,45),(0x23397c9,10,46),(0x3279c7,13,44),(0x19d7f5f,13,47),(0xad8c75f,13,48),(0x70b7f5,13,54),(0x51d4b4c,13,57),(0x6681509,13,58),(0x29e9556,14,14),(0x712582,14,15),(0x2d3db80,14,24),(0x31dda50,14,31),(0x32f9e7,14,45),(0xbe3f9e9,14,55),(0x53fc190,15,35),(0x55352,22,24),(0x27b785a,22,25),(0x3d196b2,22,32),(0x20e3754,22,56),(0x7e4aa9,24,38),(0x6b4203,24,40),(0x20f1f5c,24,43),(0x77b8c14,24,45),(0x13e2c71,24,48),(0x7e0842,24,53),(0x57a3f19,24,55),(0x44fe8af,25,53),(0x2557c27,25,54),(0x2557c27,25,57),(0x4f87cbd,25,58),(0x34c63c5,26,48),(0x698c78a,26,55),(0x39c7e9b,32,43),(0x1b4b9a9,32,45),(0x13e2c71,32,48),(0xc463320,32,51),(0x5960dd9,32,53),(0x267a39d,32,54),(0xc79f39,32,55),(0x53fc190,32,58),(0x1334d6,33,40),(0xb7fcc8,33,43),(0xf06a63,33,45),(0x13e2c71,33,48),(0x584c3df,33,51),(0x3f32c28,33,54),(0x36c1765,33,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t5498 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5498

namespace W113Vega13.C00.N5499
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5499
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5499.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2fb91700,0x1002100111100,[.raw 2 0x1fdf55f 17 0xa3805300221021c061814020f0d012c02]⟩,⟨2,0x5e4d623d,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x13f5c2bb,0x110101011120,[.raw 2 0x35ddd5f 19 0x537052d042102200218020d0a0d0137020004]⟩,⟨2,0x18a95e44,0x1001210110100,[.raw 2 0x1f775df 17 0x535053306180215020d0a0b0133020304]⟩,⟨2,0x584816f3,0x1001010110021,[.raw 2 0x1f775fd 10 0x1370204020006012d02]⟩,⟨2,0x14dbf1b09,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x309e4375,0x1201011000011,[.raw 2 0x1f75ff5 25 0x53805360a300f2f052e021a0218020f040e1413012b020a04]⟩,⟨2,0x37e654ba,0x112011000011,[.raw 2 0x35f5ff5 17 0x12c020a3805300221021c061814020f0d]⟩,⟨2,0x1576ac252,0x200100111100,[.raw 2 0x3fdf55f 22 0x12b0219383236032802270a1f14161e0e320d01c811]⟩,⟨2,0x14ab1918,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0201370204020006]⟩,⟨2,0x2090fa68,0x1001010200111,[.raw 2 0x1f77fd5 21 0x5360535021902180416020e0a0d0134020a020306]⟩,⟨2,0xe40e571a,0x1001010200011,[.raw 2 0x1f77ff5 24 0x137020004012a012901280127012614214620141a01af11]⟩,⟨2,0x17b19380,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013702]⟩,⟨2,0xc3efe7f,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110137020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5499.length) := [(0x7f0b104c,0,25),(0x2a64fb674,3,13),(0x1aff43ef8,3,15),(0x2272b589e,3,33),(0x1a7c8f5d4,3,45),(0x4dc6faf,4,40),(0x22eff4f44,10,31),(0xa5806114,13,13),(0x37e654ba,13,23),(0x8f4ff1ac,13,29),(0xc0f9b58,13,40),(0x1393598c5,13,44),(0x1a46e8787,13,48),(0x19ae42be0,13,56),(0xc8d8bdf0,14,14),(0xec22fd20,14,24),(0x2241db598,14,31),(0x1435f3dc4,14,35),(0x80fe16b,14,38),(0x1f61ddad8,14,48),(0x3642c6b24,14,56),(0x3c07a3a0,15,26),(0xf157708c,15,35),(0x25ca11ea,22,24),(0xe90228a,23,32),(0xc2c05180,24,31),(0x602ce24a,24,35),(0x472c87a8,24,38),(0x41c56e5,24,39),(0x1a72a98d,24,40),(0x1329cd96f,24,46),(0x5e792cc9,24,47),(0x1d233d27b,24,48),(0x2794340b0,24,56),(0x312f294e,25,26),(0x56640c98,25,28),(0xad87a52,25,29),(0x10122c84,25,35),(0x1177fa7a2,25,56),(0x7b6f9cfa,26,35),(0x7b6f9cfa,26,36),(0xa1af9ee2,26,48),(0x4cedd41e,26,56),(0x10f6128b6,31,33),(0xa5884d34,32,32),(0x25a7a78b,32,38),(0xc97d2d9,32,40),(0x9237270,32,45),(0x82633526,32,48),(0x1d398efde,32,51),(0x183b9e57c,32,56),(0x19ec2bc4,33,40),(0x173baa5b2,33,48),(0x1177fa7a2,33,54),(0x6e33c65b,33,55),(0x338d55ab7,33,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5499 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5499

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve5499 : AffineWireTree.Solves t5499 goal := N5499.conclusion
theorem solve5498 : AffineWireTree.Solves t5498 goal := N5498.conclusion
theorem solve5497 : AffineWireTree.Solves t5497 goal := N5497.conclusion
theorem solve5496 : AffineWireTree.Solves t5496 goal := AffineWireTree.combine t5496 l5496 goal solve5497 solve5498
theorem solve5495 : AffineWireTree.Solves t5495 goal := N5495.conclusion
theorem solve5494 : AffineWireTree.Solves t5494 goal := AffineWireTree.combine t5494 l5494 goal solve5495 solve5496
theorem solve5493 : AffineWireTree.Solves t5493 goal := AffineWireTree.combine t5493 l5493 goal solve5494 solve5499
theorem solve5492 : AffineWireTree.Solves t5492 goal := N5492.conclusion
theorem solve5491 : AffineWireTree.Solves t5491 goal := N5491.conclusion
theorem solve5490 : AffineWireTree.Solves t5490 goal := N5490.conclusion
theorem solve5489 : AffineWireTree.Solves t5489 goal := AffineWireTree.combine t5489 l5489 goal solve5490 solve5491
theorem solve5488 : AffineWireTree.Solves t5488 goal := N5488.conclusion
theorem solve5487 : AffineWireTree.Solves t5487 goal := AffineWireTree.combine t5487 l5487 goal solve5488 solve5489
theorem solve5486 : AffineWireTree.Solves t5486 goal := N5486.conclusion
theorem solve5485 : AffineWireTree.Solves t5485 goal := N5485.conclusion
theorem solve5484 : AffineWireTree.Solves t5484 goal := AffineWireTree.combine t5484 l5484 goal solve5485 solve5486
theorem solve5483 : AffineWireTree.Solves t5483 goal := N5483.conclusion
theorem solve5482 : AffineWireTree.Solves t5482 goal := AffineWireTree.combine t5482 l5482 goal solve5483 solve5484
theorem solve5481 : AffineWireTree.Solves t5481 goal := AffineWireTree.combine t5481 l5481 goal solve5482 solve5487
theorem solve5480 : AffineWireTree.Solves t5480 goal := AffineWireTree.combine t5480 l5480 goal solve5481 solve5492
theorem solve5479 : AffineWireTree.Solves t5479 goal := AffineWireTree.combine t5479 l5479 goal solve5480 solve5493
theorem solve5478 : AffineWireTree.Solves t5478 goal := N5478.conclusion
theorem solve5477 : AffineWireTree.Solves t5477 goal := N5477.conclusion
theorem solve5476 : AffineWireTree.Solves t5476 goal := N5476.conclusion
theorem solve5475 : AffineWireTree.Solves t5475 goal := AffineWireTree.combine t5475 l5475 goal solve5476 solve5477
theorem solve5474 : AffineWireTree.Solves t5474 goal := AffineWireTree.combine t5474 l5474 goal solve5475 solve5478
theorem solve5473 : AffineWireTree.Solves t5473 goal := AffineWireTree.combine t5473 l5473 goal solve5474 solve5479
theorem solve5472 : AffineWireTree.Solves t5472 goal := N5472.conclusion
theorem solve5471 : AffineWireTree.Solves t5471 goal := N5471.conclusion
theorem solve5470 : AffineWireTree.Solves t5470 goal := AffineWireTree.combine t5470 l5470 goal solve5471 solve5472
theorem solve5469 : AffineWireTree.Solves t5469 goal := AffineWireTree.combine t5469 l5469 goal solve5470 solve5473
theorem solve5468 : AffineWireTree.Solves t5468 goal := N5468.conclusion
theorem solve5467 : AffineWireTree.Solves t5467 goal := N5467.conclusion
theorem solve5466 : AffineWireTree.Solves t5466 goal := AffineWireTree.combine t5466 l5466 goal solve5467 solve5468
theorem solve5465 : AffineWireTree.Solves t5465 goal := AffineWireTree.combine t5465 l5465 goal solve5466 solve5469
theorem solve5464 : AffineWireTree.Solves t5464 goal := N5464.conclusion
theorem solve5463 : AffineWireTree.Solves t5463 goal := N5463.conclusion
theorem solve5462 : AffineWireTree.Solves t5462 goal := N5462.conclusion
theorem solve5461 : AffineWireTree.Solves t5461 goal := AffineWireTree.combine t5461 l5461 goal solve5462 solve5463
theorem solve5460 : AffineWireTree.Solves t5460 goal := AffineWireTree.combine t5460 l5460 goal solve5461 solve5464
theorem solve5459 : AffineWireTree.Solves t5459 goal := N5459.conclusion
theorem solve5458 : AffineWireTree.Solves t5458 goal := AffineWireTree.combine t5458 l5458 goal solve5459 solve5460
theorem solve5457 : AffineWireTree.Solves t5457 goal := N5457.conclusion
theorem solve5456 : AffineWireTree.Solves t5456 goal := AffineWireTree.combine t5456 l5456 goal solve5457 solve5458
theorem solve5455 : AffineWireTree.Solves t5455 goal := N5455.conclusion
theorem solve5454 : AffineWireTree.Solves t5454 goal := N5454.conclusion
theorem solve5453 : AffineWireTree.Solves t5453 goal := AffineWireTree.combine t5453 l5453 goal solve5454 solve5455
theorem solve5452 : AffineWireTree.Solves t5452 goal := AffineWireTree.combine t5452 l5452 goal solve5453 solve5456
theorem solve5451 : AffineWireTree.Solves t5451 goal := N5451.conclusion
theorem solve5450 : AffineWireTree.Solves t5450 goal := N5450.conclusion
theorem solve5449 : AffineWireTree.Solves t5449 goal := N5449.conclusion
theorem solve5448 : AffineWireTree.Solves t5448 goal := AffineWireTree.combine t5448 l5448 goal solve5449 solve5450
theorem solve5447 : AffineWireTree.Solves t5447 goal := AffineWireTree.combine t5447 l5447 goal solve5448 solve5451
theorem solve5446 : AffineWireTree.Solves t5446 goal := N5446.conclusion
theorem solve5445 : AffineWireTree.Solves t5445 goal := AffineWireTree.combine t5445 l5445 goal solve5446 solve5447
theorem solve5444 : AffineWireTree.Solves t5444 goal := N5444.conclusion
theorem solve5443 : AffineWireTree.Solves t5443 goal := AffineWireTree.combine t5443 l5443 goal solve5444 solve5445
theorem solve5442 : AffineWireTree.Solves t5442 goal := N5442.conclusion
theorem solve5441 : AffineWireTree.Solves t5441 goal := N5441.conclusion
theorem solve5440 : AffineWireTree.Solves t5440 goal := AffineWireTree.combine t5440 l5440 goal solve5441 solve5442
theorem solve5439 : AffineWireTree.Solves t5439 goal := N5439.conclusion
theorem solve5438 : AffineWireTree.Solves t5438 goal := AffineWireTree.combine t5438 l5438 goal solve5439 solve5440
theorem solve5437 : AffineWireTree.Solves t5437 goal := N5437.conclusion
theorem solve5436 : AffineWireTree.Solves t5436 goal := AffineWireTree.combine t5436 l5436 goal solve5437 solve5438
theorem solve5435 : AffineWireTree.Solves t5435 goal := AffineWireTree.combine t5435 l5435 goal solve5436 solve5443
theorem solve5434 : AffineWireTree.Solves t5434 goal := AffineWireTree.combine t5434 l5434 goal solve5435 solve5452
theorem solve5433 : AffineWireTree.Solves t5433 goal := AffineWireTree.combine t5433 l5433 goal solve5434 solve5465
theorem solve5432 : AffineWireTree.Solves t5432 goal := N5432.conclusion
theorem solve5431 : AffineWireTree.Solves t5431 goal := N5431.conclusion
theorem solve5430 : AffineWireTree.Solves t5430 goal := AffineWireTree.combine t5430 l5430 goal solve5431 solve5432
theorem solve5429 : AffineWireTree.Solves t5429 goal := N5429.conclusion
theorem solve5428 : AffineWireTree.Solves t5428 goal := N5428.conclusion
theorem solve5427 : AffineWireTree.Solves t5427 goal := AffineWireTree.combine t5427 l5427 goal solve5428 solve5429
theorem solve5426 : AffineWireTree.Solves t5426 goal := AffineWireTree.combine t5426 l5426 goal solve5427 solve5430
theorem solve5425 : AffineWireTree.Solves t5425 goal := N5425.conclusion
theorem solve5424 : AffineWireTree.Solves t5424 goal := N5424.conclusion
theorem solve5423 : AffineWireTree.Solves t5423 goal := N5423.conclusion
theorem solve5422 : AffineWireTree.Solves t5422 goal := AffineWireTree.combine t5422 l5422 goal solve5423 solve5424
theorem solve5421 : AffineWireTree.Solves t5421 goal := AffineWireTree.combine t5421 l5421 goal solve5422 solve5425
theorem solve5420 : AffineWireTree.Solves t5420 goal := N5420.conclusion
theorem solve5419 : AffineWireTree.Solves t5419 goal := AffineWireTree.combine t5419 l5419 goal solve5420 solve5421
theorem solve5418 : AffineWireTree.Solves t5418 goal := N5418.conclusion
theorem solve5417 : AffineWireTree.Solves t5417 goal := N5417.conclusion
theorem solve5416 : AffineWireTree.Solves t5416 goal := N5416.conclusion
theorem solve5415 : AffineWireTree.Solves t5415 goal := AffineWireTree.combine t5415 l5415 goal solve5416 solve5417
theorem solve5414 : AffineWireTree.Solves t5414 goal := AffineWireTree.combine t5414 l5414 goal solve5415 solve5418
theorem solve5413 : AffineWireTree.Solves t5413 goal := N5413.conclusion
theorem solve5412 : AffineWireTree.Solves t5412 goal := AffineWireTree.combine t5412 l5412 goal solve5413 solve5414
theorem solve5411 : AffineWireTree.Solves t5411 goal := AffineWireTree.combine t5411 l5411 goal solve5412 solve5419
theorem solve5410 : AffineWireTree.Solves t5410 goal := AffineWireTree.combine t5410 l5410 goal solve5411 solve5426
theorem solve5409 : AffineWireTree.Solves t5409 goal := N5409.conclusion
theorem solve5408 : AffineWireTree.Solves t5408 goal := N5408.conclusion
theorem solve5407 : AffineWireTree.Solves t5407 goal := N5407.conclusion
theorem solve5406 : AffineWireTree.Solves t5406 goal := AffineWireTree.combine t5406 l5406 goal solve5407 solve5408
theorem solve5405 : AffineWireTree.Solves t5405 goal := AffineWireTree.combine t5405 l5405 goal solve5406 solve5409
theorem solve5404 : AffineWireTree.Solves t5404 goal := AffineWireTree.combine t5404 l5404 goal solve5405 solve5410
theorem solve5403 : AffineWireTree.Solves t5403 goal := AffineWireTree.combine t5403 l5403 goal solve5404 solve5433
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
    have v5403 : Valid t5403 x := by
      refine push_valid 38 t5303 ⟨negLinear l5303, true⟩ x v5303 ?_
      change 0 < evalLinear (negLinear l5303) x
      rw [evalLinear_neg, e5303]
      exact neg_pos.mpr (hneg 3417 (by decide))
    exact solve5403 x (fun j => hw.nonneg _) (weights_mass w hw) v5403
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
