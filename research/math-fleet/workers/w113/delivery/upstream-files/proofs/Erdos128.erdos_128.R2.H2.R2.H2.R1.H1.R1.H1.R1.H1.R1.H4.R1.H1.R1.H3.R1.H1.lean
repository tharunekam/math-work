import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
def t2 := AffineClosure.positive t1 l1
def l2 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1746 := AffineClosure.negative t2 l2
def l1746 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1747 := AffineClosure.positive t1746 l1746
def l1747 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t1748 := AffineClosure.positive t1747 l1747
def l1748 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t1749 := AffineClosure.positive t1748 l1748
def l1749 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1750 := AffineClosure.positive t1749 l1749
def l1750 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1751 := AffineClosure.positive t1750 l1750
def l1751 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t1752 := AffineClosure.positive t1751 l1751
def l1752 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,1,-1,1]
def t1753 := AffineClosure.positive t1752 l1752
def t1754 := AffineClosure.negative t1752 l1752
def t1755 := AffineClosure.negative t1751 l1751
def l1755 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1756 := AffineClosure.positive t1755 l1755
def t1757 := AffineClosure.negative t1755 l1755
def t1758 := AffineClosure.negative t1750 l1750
def l1758 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t1759 := AffineClosure.positive t1758 l1758
def t1760 := AffineClosure.negative t1758 l1758
def l1760 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1761 := AffineClosure.positive t1760 l1760
def l1761 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1762 := AffineClosure.positive t1761 l1761
def l1762 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1763 := AffineClosure.positive t1762 l1762
def t1764 := AffineClosure.negative t1762 l1762
def l1764 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1765 := AffineClosure.positive t1764 l1764
def t1766 := AffineClosure.negative t1764 l1764
def t1767 := AffineClosure.negative t1761 l1761
def t1768 := AffineClosure.negative t1760 l1760
def l1768 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1769 := AffineClosure.positive t1768 l1768
def t1770 := AffineClosure.negative t1768 l1768
def l1770 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t1771 := AffineClosure.positive t1770 l1770
def l1771 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,-1,-1,-1,1]
def t1772 := AffineClosure.positive t1771 l1771
def t1773 := AffineClosure.negative t1771 l1771
def l1773 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t1774 := AffineClosure.positive t1773 l1773
def t1775 := AffineClosure.negative t1773 l1773
def t1776 := AffineClosure.negative t1770 l1770
def t1777 := AffineClosure.negative t1749 l1749
def l1777 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1778 := AffineClosure.positive t1777 l1777
def l1778 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t1779 := AffineClosure.positive t1778 l1778
def t1780 := AffineClosure.negative t1778 l1778
def t1781 := AffineClosure.negative t1777 l1777
def l1781 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t1782 := AffineClosure.positive t1781 l1781
def l1782 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1783 := AffineClosure.positive t1782 l1782
def t1784 := AffineClosure.negative t1782 l1782
def l1784 : Linear 13 := ![1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,-1]
def t1785 := AffineClosure.positive t1784 l1784
def t1786 := AffineClosure.negative t1784 l1784
def t1787 := AffineClosure.negative t1781 l1781
end W113Vega13.C00

namespace W113Vega13.C00.N1753
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1753
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1753.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x2808e75ec84e1a688612,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053014240a23021f021d041b020e0f0f]⟩,⟨2,0x26eaf3c90692e675510e,0x1000010121100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x13f0f375036dbc61dae2,0x100101021001,[.raw 2 0x37ddf7d 23 0x1330205341930052d0a230a22081d041b0414040e0f13]⟩,⟨2,0x73095c2f76797bfd18a,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x12e02053014242823021f021d041b020e0f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1753.length) := [(0x1d433a86699006baa510,3,16),(0x354e21e47902c35c152,9,42),(0xc01d277520e274aacc0,13,14),(0x38e14c4d583c4bf2830,13,16),(0x12942db867019f8151ac,13,22),(0x245d4172c66c37b00b22,13,45),(0x18ec8db168c7aa2a1be6,13,46),(0x32babcd3878246848cee,13,51),(0x1ad564d7a6dbb8d9a546,13,52),(0x4ba18e85f60a46f9fcc,14,14),(0x114e7acbfc29d8d6fb60,14,18),(0x13c6f12ef3fa278b2350,14,22),(0x17f4ffbe8461dd66cacc,14,35),(0x8d62c6ac6903bcf586,14,39),(0x1ddb4c8ff9640e9e59f8,14,43),(0x4579e507685b8960d6ac,14,46),(0x1a991e60f06c0a89ec22,14,47),(0x75a0502f69614b79e5e,14,51),(0x10c94480b765ca52f2f2,15,45),(0x28d14ea18916f569475c,15,51),(0x93642e56cceb182f8f8,16,26),(0xe5395c54e11cff2fb5c,16,33),(0x10c94480b765ca52f2f2,16,43),(0x377140e2b640e6fd0c42,16,47),(0xafa14e0f424b11ca56,16,51),(0x14d345b842d5267cd4d0,17,45),(0x1540303cb20fbe58cf36,17,52),(0x173a5ffbfdb178c9a1c4,18,34),(0x280647c185383952fb60,18,43),(0x2576f9d5af097490494c,18,45),(0x8be8958735516ea4b38,18,52),(0xa227cb2499824fda118,19,45),(0xfa64f962205f238d424,20,35),(0xc06c66e25e344ba8c56,20,45),(0x12fa9c21696826d5475c,21,48),(0xf98d06cb5517ad2fc,22,42),(0x2692c297df87576d7f5a,22,43),(0x287c4d1cd78bb934ed94,22,45),(0x1c8b346b7fb3f35d9e68,22,52),(0x1cd00aeedd490f0d7f48,23,35),(0x47ae17ec009b726f74a,23,48),(0x1b8507e97b201abcc752,24,48),(0x973d860aa3b4ddce842,24,50),(0x1bd6e75c6f650023ad24,26,34),(0x304404acd149f47341fc,26,35),(0x122247e848ab3f9d098,26,45),(0x3f1571ca0a4e68a118ea,26,48),(0x165de2b58efaeb6f370,26,50),(0x14d687c6077d23d7fcd6,26,51),(0x11d6f923371be0e11dbe,26,52),(0x7c67ed1694b0382d9488,27,35),(0x1600310387d91f7bc8,27,39),(0x15cb1628e937f9eef70,27,42),(0xfc4d9b52a5b35c529d4,28,50),(0x175b9c73205ed23c9f00,28,52),(0x16c22976bc4f58d855a4,29,29),(0x23e6f0ea08664bccc18,29,39),(0x17757da02971ddfc3ea6,29,45),(0x1bc0fc5a1d88dfad2308,29,46),(0x2b70e376c4a6d087ab68,29,51),(0x22c36a6dce811f69df5c,29,52),(0x4d755ccd2b75f17432c,30,31),(0x738f5cb65e71487d8420,30,36),(0x79a9b413f4b590d7d1a8,31,36),(0x28d173cde1c70bf6b9fa,31,48),(0x8f683b2b7fa83c68ce9c,33,35),(0x34507074773d7e61b92,33,51),(0x60576455bf27c8b2ce8,33,52),(0xa793058f38d3686178,34,39),(0xc326c5239fd01bbc30,34,40),(0x1bf262835c554f36b7e,35,38),(0x3d7ebbdb6c54bb151b0,35,40),(0x90d405e07ce0a691880,35,41),(0x29bab3467f395da3cd4,35,42),(0x7a900423f29ea9aead9,38,48),(0x29202f8288346b2247,38,50),(0x2897661a88ec83d686,39,39),(0x3778e339aa5f01f3345,39,43),(0x21e0251cb200ae5ff1,39,47),(0x243c42e194908f773ce,39,48),(0x2edafdef2c42b8fb68a,39,50),(0x56326c6da4ff7983d8,39,52),(0x217d1fac3771ee769e2,42,47),(0x3a4b61b8edfd6c23d96,42,48),(0x9ba4f72f07d32e5cf254,46,46),(0x447bd61c28de142995a5,46,52),(0x3100e0c3c3ff0d824a5,48,48)]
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
theorem conclusion : AffineWireTree.Solves t1753 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1753

namespace W113Vega13.C00.N1754
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1754
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1754.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x189b82025e18c08090bba,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020134020a04]⟩,⟨2,0x27c5f83afa4134c358dbe,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020134020a04]⟩,⟨2,0xb279327c2846ec93bb3e,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053014240a23021f021d041b020e0f0f]⟩,⟨2,0x6cb002e5ec0894f12cda,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c020a3405320a300a2f0a23041f021e0a1d040d1913]⟩,⟨2,0x1ce99b5f1609d455f42d2,0x100101021001,[.raw 2 0x37ddf7d 21 0x133020f30052d0a22041d021b0214020e0a0a0a11]⟩,⟨2,0x1b1bc3055f544cd0acbe6,0x1000010121100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x6cc3376048cac3731dbc,0x1011010120110,[.raw 2 0x1d777d7 21 0xf30052d0a22041d021b0214020e0a0a0a11013302]⟩,⟨2,0x86ea5b53bbcddbf156b4,0x1011020111000,[.raw 2 0x1d7f57f 8 0x12f020134022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1754.length) := [(0x1d7f3691afa53062b8780,13,16),(0x17801fdf4e2346c60700c,13,22),(0x3673e13dcb53522b02174,13,45),(0x738feacc07ccc36be62b8,13,51),(0x1cd21ac04c424071d5624,14,14),(0xa7fbd693aa35886cab314,14,35),(0x3563991fd464df944fd4,15,22),(0xf03bce8e73bb76e00af4,15,45),(0x4673d4f436d84c8ac14da,15,48),(0xac6869dbca5107f92d9c,16,22),(0x1f760ae02acb4140be4b8,16,33),(0x134a272e6bc9a6cbcb14c,16,43),(0x1000817f5ffcc11d3543e,16,45),(0x278239c1dd263829875a0,16,47),(0x244ba54fa0d681da108be,16,51),(0xb77b7a50ceb7a9696bc,17,35),(0x32e1e836921554535f6e0,17,46),(0x34d4d8078d09bb8f635a4,18,35),(0x821f7e5209a1e93a37a,18,43),(0x28b75267c648e986632ea,18,48),(0x32b804ef93ec77310e94,19,45),(0x1af9e3fda12ff3aa5ab8,19,46),(0xb9d3343fc2e19ef210ea,19,51),(0x4810faf58897fcc48fa4,20,30),(0x249d2ca78cb63370ebb6,20,39),(0x2419ada1ef93396a2b292,21,48),(0x91b4fa80bc2a8bbf9b34,22,29),(0x1f2c8bf1bba6405de3c88,22,43),(0x82d9e2ed2c9da4060f2c,22,48),(0xbba1739db6ed1bf6ade6,23,45),(0xe57bfc143bbb3a5bf33a,23,48),(0x4cbadee32a28369f84890,24,35),(0xab796a5af9ef0ff55c0c,24,36),(0x30d817148f54c0e99c744,26,34),(0x1e9321a26137f8e09c4b8,26,35),(0x25052a57a7d5b0e0059f0,26,36),(0xbd83c99edfceffaefc60,26,45),(0x474b1f496e1deb21adce4,26,46),(0x4c9e2293beed117ce239e,26,48),(0x8fcbe5ade9a384c4a634,27,30),(0x1090a0ae50351b76d8250,27,34),(0xeea0764f381ed43e144d8,27,36),(0x49e5368c058bbe49c438,28,29),(0xeed08abce8a1cbd1a79c,29,29),(0x11c228b20b7dd7809196,29,39),(0x1aae7e04884a92829d96,29,40),(0x114a50939f21f7a8fc7a,29,42),(0x3b7a218f05677f6bad10c,29,46),(0x4c6a9c3a295413d800e0,30,30),(0x65e7be2eea630ab1f7348,30,36),(0x225fab4adbc7a0eb659a8,30,46),(0x1c28b2e4f5ea8fd6ce0f4,30,50),(0x4eb968ddc764d8237c878,31,34),(0x5b97fdcd17377a0f6660c,32,36),(0x4d94eb537bc796254da,32,42),(0x447796d8b3a62a38a8ec,32,50),(0x12ec4a89184ed53a4c7c2,32,51),(0xc5eecf335b4329e761334,33,35),(0x1702fafcdc6c3d88b3784,33,44),(0x39cafbe8e93424ec91362,33,45),(0x1a888b6dd815f2eea727c,33,46),(0x4803320903a6777ad6c,33,51),(0x12addc62b414f817c1e8,34,39),(0x302271762adb82499ec8,35,38),(0xc89666919513ca4988c2,35,41),(0x1a185be31fece24a57bf2,35,42),(0x8b58e2df7a6d1ff311c,36,38),(0xccfa0d60c380132066b,38,48),(0x1bc509225594504f17d,39,39),(0x563f9879d019745109db,39,43),(0x1459889752ff0b84496,39,46),(0x130738b1787bd2fb5d77,39,47),(0x57accb9ccb015f815ffe,39,48),(0x15609b5296dca9982436,39,50),(0x38dc69f42daa7df69bd1,39,52),(0x6b98e57bd494b581cbb,40,43),(0x14a161a0120228078de0,40,48),(0x11ccc6bef061f2130643,41,45),(0xaa9da2cb0d23aa015dc4,41,46),(0x1f18c07efe3104620b4c,41,47),(0x2fc50051c7f64f18c74e,42,47),(0xb7ba4113ac18b30f8680,42,52),(0x4d8a9c04b20d2d5c06dfd,43,46),(0x84999239ca72b3ffc4808,43,51)]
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
theorem conclusion : AffineWireTree.Solves t1754 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1754

namespace W113Vega13.C00.N1756
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1756
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1756.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x1a8fb02f5f8,0x1001020111000,[.raw 2 0x1f7f57f 19 0x13402053014240a23021f021d041b020e0f0f]⟩,⟨2,0x14a9284582c,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053014240a23021f021d041b020e0f0f]⟩,⟨2,0xf5854f9d60,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02053405300a23021f041d021b020d0a0f]⟩,⟨2,0x6493c2d696,0x1001010121000,[.raw 2 0x1f7777f 19 0x134020530052b0a240221041d0215020e0a0f]⟩,⟨2,0x672c8aafa,0x1000010121100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1756.length) := [(0x921d90350bc,3,13),(0x16874a65edb0,3,36),(0x427eadb96e,3,41),(0x205480a7950,3,48),(0x514c55ae874,12,14),(0x7590e3d02c,12,29),(0x25142739cf0,12,33),(0x6c609b4548,13,13),(0x4139e11d310,13,35),(0x31f0a516fcc,14,35),(0x13564767844,14,44),(0x2b093c2892c,14,46),(0x471fa819474,15,46),(0x6dc90ee98f0,16,35),(0x1f07692ea88,17,36),(0x20e683d784a,17,44),(0x60708a5540,18,44),(0xafb29de54c,18,48),(0x1f07692ea88,22,36),(0x26ed8c7cd8a,22,44),(0xafb29de54c,22,48),(0x6dc90ee98f0,23,35),(0x12db24bee1c,24,46),(0x471fa819474,25,46),(0x262ff1f3b8c,26,35),(0x2d6c756fe0,26,36),(0x844e5f4146,26,46),(0x38e1c9fa94,27,42),(0x2d6c756fe0,28,36),(0x50b07ca4c4,29,29),(0xf3d7115ee,29,41),(0x1d06cd235c,29,42),(0x783a8afbe4,29,44),(0x2fedd5d4bb4,29,46),(0x10317a62410,31,31),(0x111a01d08f0,31,35),(0xceacee0e9d8,31,36),(0x844e5f4146,32,46),(0x5b9652d75c,33,33),(0xc0663654198,33,35),(0x38bfe90f186,33,46),(0x2e1b343976,35,38),(0xefe4ee618,35,39),(0xefe4ee618,35,40),(0xe25b3e432c,35,42),(0x48ad88b30,36,39),(0x9a4daa220,39,44),(0x1191dc96ee,39,48),(0x466ac78d31,41,52),(0x21012ea537,42,46),(0x2857b6d91d,42,52),(0x3bbb5b46ae9,44,46),(0x105173f0bc0,48,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1756 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1756

namespace W113Vega13.C00.N1757
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1757
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1757.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x2de93820c3905b7c,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12e020a34053205300a24021f021e041b020d1411]⟩,⟨2,0x3f7f389a856e6c7c,0x1001010110002,[.raw 2 0x1f775ff 8 0x132020134020304]⟩,⟨2,0x396fc1affd6551cc,0x1001010111200,[.raw 2 0x1f7757f 8 0x130020904013402]⟩,⟨2,0xf66bd01941926d4,0x1000010121100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x376e2857aa5e3e5c,0x1001100211000,[.raw 2 0x1f5fd7f 21 0x12e020f340a3205301e23021f041e021b020d1411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1757.length) := [(0x741b09c224e1ee0,3,12),(0x1b5c09b6738831fc8,3,13),(0x1fc3e48bdff5e230,3,16),(0x51ad464c43721e3d8,3,36),(0xfba59e546396ae18,3,52),(0x13bdc9ec1141a05a8,12,33),(0x3e42cb74d8d5a568,13,14),(0x1b78f1435914c90,13,18),(0x107b90b23a535aa8,13,29),(0xa8027d96eed9078,13,33),(0x13628edea9d22ffa8,13,35),(0x1d2f72b1facf9c,13,40),(0x1686e6dcb161596c8,13,46),(0x4249c77342a273f4,13,52),(0x961fc17620e16f0,14,14),(0x2b8781d618ceea0,14,32),(0x12e9633e17de3410,14,33),(0x2fa628f369de0138,14,35),(0x34911f97707d068,14,43),(0x4bf7df00ad5b1c6c,14,48),(0x852030df4130484,14,51),(0x4585ea8637157390,15,35),(0x110c3a645d1a6f44,15,46),(0x4314ff7c5fb6d68,16,45),(0x2f48d40ddfed41b0,17,35),(0xa7a6faa87690f16,17,45),(0x33ec896619bf32a8,17,48),(0x2c0404ff78758bc,18,46),(0x678a6173a50468f4,18,48),(0x180db9b330ca1bd4,19,46),(0x31e73f88a8893f08,20,35),(0x4f9496ff97c168,20,45),(0x10ac39f0165d2f8,22,32),(0x8b4bfd5afdb6993c,22,48),(0x5b1a14298b5b4aa8,23,35),(0xcdcce824afd12570,24,35),(0xa3628247782e37c,24,43),(0x12002f3cd73ffdc2,24,45),(0xa6063bc52648264,24,50),(0x938add4421d69730,26,35),(0x58067b8c801cf390,26,46),(0x16f1a12b34307844,27,37),(0x91755dae2443d78,27,51),(0x31568bb6094b0780,29,29),(0xa51c3e8d153168,29,38),(0xd107e28324a46240,29,44),(0x7ca07185fbd1a46,29,45),(0x7e70d73bdf39b200,29,50),(0xdcf1fed57f10b94,29,51),(0x25bfd0ccfb4ada2a0,31,36),(0x69d649f745048ac8,32,46),(0x1717a46fc01bd8b30,33,35),(0x31264e12bc71b4c4,33,48),(0x696a8b35230840,34,39),(0x56dfde1d34166e0,35,38),(0x64ff2f2585c898,35,39),(0x376cd4bc74c25c4,35,40),(0x23ab402373531f54,35,41),(0x6855cd391529af2,37,39),(0xfcfbe1ef84bb0e,38,43),(0x2ccb97683ee7186,38,50),(0x6915d6171a03c6,38,51),(0x2a88701745f8dc,38,52),(0x147456bd36fba72,39,43),(0x269b41772b3665f,39,45),(0x129a64fa1b5e6736,39,50),(0x63132c3d25eff9c,39,51),(0x235c0c69404047c,41,46),(0x3c69e275be53ae0,42,43),(0x27cd4194b56514b,42,45),(0xbcb3e4b77439f86,42,50),(0x18b4991063f6445e,43,43),(0xe395124f501b2da,43,45),(0x297b019a6e3d0942,43,51),(0x8fdc9d18064302b,44,45),(0x1b78d21865b08799e,44,46),(0x61ab78317425bc8e,44,47),(0xd636cd16218606c0,44,48),(0x20234a0f79cd84a6,45,46),(0x1fb6444f6edd7593,45,51),(0x8d03499ebc8dcce8,46,50),(0x12930354fb856b16a,50,50),(0x6afbcc8b31fec226,50,51),(0x10c6688a0a46c4e4,51,51)]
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
theorem conclusion : AffineWireTree.Solves t1757 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1757

namespace W113Vega13.C00.N1759
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1759
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1759.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x120de557a7840c,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053014240a23021f021d041b020e0f0f]⟩,⟨2,0x8b96d20ffc02c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13102013202]⟩,⟨2,0x4b92ba1d0e118,0x110101002110,[.raw 2 0x35ddfd7 6 0x13202013102]⟩,⟨2,0x458dcebd46b90,0x1001010121110,[.raw 2 0x1f77757 10 0x1300209020106013302]⟩,⟨2,0x89ca42633b04,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x12e02053014242823021f021d041b020e0f0f]⟩,⟨2,0x5d0b0b7ba785c,0x110101020001,[.raw 2 0x35ddffd 10 0x1330201300209020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1759.length) := [(0xecc781b065298,0,13),(0x10daf2cb76bde0,3,12),(0x493a0e4b2eb8,9,34),(0x2df42114a4d38,11,26),(0x1454d63ca840a0,11,33),(0x748514f8ea83f8,12,49),(0x5bc07e89c4b48,13,14),(0x16c00d581a158,13,18),(0x15649682c82868,13,35),(0x7c0dbe8932aec,13,44),(0x1af995f1641fe,13,45),(0x86874fe719060,14,14),(0x59d895b405178,14,22),(0x8b659e75fb748,14,29),(0x18698e28fbba98,14,35),(0xff3cedca08878,14,43),(0x48022dec8660,14,45),(0x5855b0dee9ba64,14,46),(0x20a62eb8e942f8,16,35),(0xb4b2cee0bb5dc,16,49),(0x2a3d771bb789c4,16,50),(0xaac65cd9bedf0,17,34),(0x82785a0e2cb6a,17,45),(0x17f097a04b2270,18,35),(0xd1f1fce6b17cc,18,46),(0x1a3e09b7a7ed38,18,48),(0x4e2b56926e278,19,29),(0x62118871e0520,19,48),(0x757a1232f4c20,19,49),(0x10cc95fecf1a18,20,35),(0x19ceb23da5d7a,20,45),(0x6e074529055f8,22,35),(0x489e34df7c966,22,45),(0xae9ad82f18ce4,22,48),(0x2c6f63a94d528,22,49),(0xf2db32559c9cc,22,51),(0x24c1282988234,23,48),(0x3574bce19d6668,24,34),(0x8e434fc920a54,24,43),(0x9a9d6ef2b0ab0,25,27),(0x13fb383421bf8,25,39),(0x20bbe1ff595fc,25,43),(0x5b9d8eaeec230,26,34),(0x4db1b7a09dd58,26,43),(0x252844f893dca,26,45),(0x8e83aae3102c0,26,48),(0x13853bc16cf738,27,34),(0xa11fc48c4cec,27,39),(0x2515db859790,27,42),(0x6ff51e1bfa9a8,28,34),(0x1dd3a10a7b7144,28,51),(0xfa3a7297f78c0,29,34),(0x1c086632325c,29,42),(0x93eaf34f32f48,29,43),(0xc2ce442677618,29,44),(0x87d9562fda840,29,45),(0x54af231c54040,31,31),(0xbaac754e713ec,31,48),(0x499becc2c4308,31,51),(0xb59df3b2a68ca,33,45),(0x1b1e4dee4d9368,33,48),(0x20a4f195cf2ff0,34,49),(0x80aa6d20c40d34,36,50),(0xaa713769e6c,38,46),(0x1b65853c7a7a,39,39),(0x14a508decb4e4,39,43),(0x35183948aa356,39,48),(0x1d936112e57ee,39,51),(0x29794e4ea3cc,40,46),(0x14e55026c494e,40,51),(0x1627f53d5fdaa,42,43),(0x172df761c27f2,42,47),(0x97b052a62d091,43,45),(0x1e703aa602a73c,44,48),(0xe98607a48c787,45,45),(0x93dea09a1fc2c,45,46),(0x642ab2eef7974,45,47),(0x29cd3e60729170,45,50),(0x739260f66fa54c,46,46),(0x2907f37528adf4,46,47),(0x11afa2d266e8ac,46,51),(0x5ac0a9381f4b2,47,51),(0x1fe5ed252e3f2,49,49),(0x1681224302fe52,50,50),(0x43bfd8a6b9c7ba,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1759 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1759

namespace W113Vega13.C00.N1763
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1763
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1763.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x8ad100a23bd7ecc4,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053014240a23021f021d041b020e0f0f]⟩,⟨2,0x2ff35d6cfa302590,0x1001010112001,[.raw 2 0x1f775fd 6 0x13102013202]⟩,⟨2,0x572ce73aa1b2d238,0x1000010121100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x2e911461f9242e60,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x12e02053014242823021f021d041b020e0f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1763.length) := [(0x1be78773cc2feed0,13,16),(0x8b7915176b409b0,13,23),(0x287e6ded64dc1390,13,33),(0x7d0c1ae0b50668c,13,39),(0x380215f1dceeced8,13,45),(0x28438d35ab2871c8,13,50),(0x37e924ffc8948294,13,52),(0x1cce9530b2fd6d68a,13,54),(0x279907c06e7784a8,14,24),(0x1b4377c1f46d7450,14,25),(0x1be0770cbb1abc4,14,38),(0x19b42c4374e51c4,14,39),(0x1739df93f8416b14,14,45),(0x8f1df3f681a62b60,15,48),(0x47ecb7044b2663e0,15,54),(0x502a329082ae0050,16,29),(0x3020b53d8e182348,16,47),(0xb314cd5f2db0a172,16,50),(0xddb7a603aa8d4e8,16,51),(0x3020b53d8e182348,16,53),(0x83045b80c7b196fa,19,54),(0x83045b80c7b196fa,20,54),(0x669808aea8e7f938,23,35),(0x22ff6e8f8082fed08,26,35),(0x19bbaeb6193b9eeb0,26,36),(0x868e5ce1f2078154,26,48),(0x22eac72660ad1be0,27,34),(0x3f09fc5a22717548,27,35),(0x2651a1e4cfc6cf8c,27,37),(0x16eb042de86b8890,29,29),(0x362ec90cc99f6c18,29,32),(0x60e6ee974a5dd00,29,41),(0xb158f6b49e4b5c90,29,45),(0x139fc38fa442f72,29,54),(0x27d61c780fd7c1c90,30,36),(0xb12eaab158220f44,31,35),(0x2d08c269aa7a41768,31,36),(0x98032022a07ffae8,31,48),(0x5755b4fb7197a65c,32,50),(0xe9e6d05a7d94ba50,33,35),(0x2d2be6bd19c94562,33,45),(0xabd34fa2406ab07e,33,48),(0x3c1e8a57d5a54ecc,33,54),(0x1552d16e05b07744,34,38),(0x33771f06c047fa0,34,40),(0x9ccdb9e4da481f2,35,38),(0x2ae51ba6823a5b68,35,39),(0xc1237edd8cdce12,35,40),(0x1ba2553a327df1e,35,41),(0x81ba024ec0ca594,35,42),(0x11fb5525071dcad4,36,38),(0x816824a6693e94,36,39),(0x275cb567fdf2faa,37,38),(0x64ef4600697956e,37,39),(0x8661868c6fdc81a,38,45),(0x12e91c51a9c7e4f4,38,48),(0x91dbf426588ffd5,38,54),(0xcfa85bdb8e8467d,39,45),(0x21748d4dc652ceed,39,48),(0x27c49d66bff0474,40,45),(0x31deca82698854c,40,48),(0x3e8afc83ac7a1bb,41,54),(0x135e584dd5adeab6,42,43),(0xd90d9b4b3e61d8,42,45),(0x135e584dd5adeab6,42,47),(0xff95deb02603c0,42,48),(0x1007c15b4a643ef0c,44,45),(0x100d7610001c2b812,44,46),(0x28eb08c30d689de4,44,47),(0x28eb08c30d689de4,44,53),(0x243cf40d1e348379d,44,54),(0xd6496f4d371816fe,46,46),(0x3b52739328ff8284,46,54),(0x79d888232dccd82a,50,50),(0x9632dd3d88c27637,50,52),(0xd29abcb97de45244,52,52)]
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
theorem conclusion : AffineWireTree.Solves t1763 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1763

namespace W113Vega13.C00.N1765
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1765
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1765.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1ffeaa5e5dff18a6ed6fa,0x1001020111000,[.raw 2 0x1f7f57f 8 0x137020136020004]⟩,⟨2,0x2af9b62660d72861563c,0x1001010121000,[.raw 2 0x1f7777f 19 0x137020530052b0a240221041d0215020e0a0f]⟩,⟨2,0x1bf1529524e895bc95a48,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e020136020004]⟩,⟨2,0x1ba402a3f72d43b103730,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c02053705300a23021f041d021b020d0a0f]⟩,⟨2,0xf0a3c8f2623e42e154a0,0x1001010112001,[.raw 2 0x1f775fd 6 0x13102013202]⟩,⟨2,0xcfc9bb03d0107e8366c2,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013402]⟩,⟨2,0x21b5a7038950d044123c,0x1001100211000,[.raw 2 0x1f5fd7f 10 0x12e0201360223020006]⟩,⟨2,0xa9c9efabadfbdad8ac46,0x110101012001,[.raw 2 0x35dddfd 6 0x13402013302]⟩,⟨2,0x198cbafe11d2f9690022,0x110011020111,[.raw 2 0x35f5fd5 19 0x5360f300a23021f061d020e0a000a0f012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1765.length) := [(0x79f90623936275b800d0,0,40),(0x32475bce6962fca5131c,12,22),(0x3647a8bf2455a9b41974,13,18),(0xc446dcb038ce97cc8170,13,22),(0x203ca7ae1b36c69f65f08,13,35),(0xe52ae6a65015bd1420ec,13,50),(0x1a5070b3ffed5ca09b694,13,53),(0x3027092ad876d3a2ca1c,14,18),(0x6aa473790d23effdd13c,14,22),(0x3465b64231510a1e4752,14,40),(0x35e45420af2d1d655aa94,14,44),(0x8bdd4905f723d76299c2,14,45),(0x51d571054b6c9dd8b9fc,15,53),(0x8526f791c52ec1f10d0c,16,22),(0x16771f8409992f9520600,16,35),(0x2e6d42220b68410c4ffa4,16,50),(0x6b5c05aff317afcbc88e,16,51),(0xedc0d420f880b632e2c6,16,53),(0x147bcf4f6abb359f47c3a,17,44),(0x8917d0b29683c5e2c9cc,17,45),(0x1dd997d7840a9ee572dc,17,53),(0xc8c996126910c143d408,18,29),(0x6adaba396def8391732a2,18,48),(0x522f3c8a112a4b807450,19,29),(0x14f3ffc9316bf5f63b4ce,19,53),(0x2d7daedb4732fcdf7e1b8,20,35),(0x3c711cb44ca17f119d1a,20,45),(0x58af0a6c14022ff9fec,21,36),(0x1279e2cd2a91e7d69126,21,52),(0x262fcab5764bce34cd38,22,22),(0x23fa571b612a5640136c,22,25),(0x2351807388683018e60ae,22,44),(0x2d3ae36cd143bd0f13bf2,22,48),(0x278464fa2c757a43d44bc,22,53),(0x34d511a908da913c6e620,24,34),(0x34873971ed4c6818b38b4,24,35),(0x4a1b2b82d26a3fdd0df8,25,29),(0x42a498bb784740703650,25,52),(0x2a1c1cff7181a343a6130,26,34),(0x33dc302f6defe3f937f1e,26,46),(0xebccc7689d9525ec3fba,26,55),(0x16cfce8e75ad31c51a5ec,27,34),(0x567e353900f263381abe,27,42),(0x121d0d6f8bcf527b2225c,27,55),(0x927d46de3e0a41f8b2630,28,36),(0x16a8a0d9a1e7e00e136a,28,42),(0x9672e4a6af8d47a7bef8,29,29),(0x5ff0452ad811dc06654,29,39),(0x182b6cdda099ec125e90,29,40),(0x237cf0b94d3023f13014,29,42),(0x4f5580f9c3d2c29c5a1da,29,46),(0x51cfc34d78524c260f90,31,31),(0xf679d6c65a575ad56c080,31,36),(0x12d9cbb47d90da19441a6,31,52),(0x16933777899bdce69ddc8,31,54),(0x196d91254e1a58370868,32,36),(0x4e785c657903f66ed31c,32,50),(0x14ed70e41a9efb77ea316,32,53),(0xd0299b2ab7c8cc5d461d0,33,35),(0x723e9f1bfe79232e3bbc,33,36),(0x1c67ded37a5933b44866a,33,45),(0x28214dbcd44453772323a,33,48),(0x1a27990a0e14f91f34a60,33,52),(0x669873050ffa619d2df2,35,38),(0x35872835cb54ffc41082,35,39),(0x150f22b3e2144e2f167ba,35,40),(0xa7f158cca8f13a7c8a6,35,41),(0x14108972c61cfea5c9390,35,42),(0x62f44ffb6e0296c827a2,36,38),(0xbd8e5027b53c7ed339cd,38,46),(0x29795a10f64038ddbb8,39,45),(0x7bef6129b93fbbb2484b,39,48),(0x34efda0f34994817538a,39,54),(0x6587a69b303d7473ad3c,40,52),(0x25979533687d1a8117a,41,43),(0x33078da4e55434171eb3,41,46),(0x25bc482b6ca1e9c0b352,41,50),(0x5871c64ffb0011373ae7,41,51),(0xb96a277da530c85634b3,41,55),(0x4a7aec5365f86fe62f1c,42,46),(0x7c57b744b0f9a2795862e,44,44),(0x1ad45211e4c085618460f,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1765 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1765

namespace W113Vega13.C00.N1766
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1766
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1766.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0xb60d9d82a846,0x1001010111002,[.raw 2 0x1f7757f 6 0x13102013702]⟩,⟨2,0x12b8388c51040a2,0x1001200111000,[.raw 2 0x1f7f57f 25 0x12e0205370536053405300a240a22021f041b0219020e1415]⟩,⟨2,0x40d40144d340fa,0x1001010111200,[.raw 2 0x1f7757f 8 0x130020904013702]⟩,⟨2,0x1d14d90b6e34ce,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013402]⟩,⟨2,0x3486564bf654b2,0x1001100211000,[.raw 2 0x1f5fd7f 27 0x12e0205370536053405300a2428230a22021f041b0219020e1417]⟩,⟨2,0x5b1b64b12678b6,0x1000010121100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1766.length) := [(0x12c76d9b2ba4944,3,53),(0x52b6bef450a868,13,14),(0x43fd0aa21c9ce0,13,22),(0x1d048efab04fdc,13,32),(0x1bb7fbf8a684b98,13,35),(0x28f660a1623c892,13,46),(0x961082846688cc,13,48),(0x5f348d3b7c4e42,13,49),(0xc0a1c25e0b0ecc,13,50),(0x342f34de20cbca,13,51),(0x16a612865f7164c,14,35),(0x27ee256b52cca30,14,46),(0x4bd8f7ed4dc42,15,48),(0x9a452fddc097d8,16,35),(0x12960ac5adbad30,16,48),(0x6ca41d46ac5cbe,16,52),(0x23938981456890,16,53),(0x1471bd3cf87e360,18,48),(0x59689280e69c2,19,48),(0x114c04e63f5bfa4,20,35),(0xe0239e61abf596,20,48),(0x6577172c904fb4,21,48),(0x6ca41d46ac5cbe,22,52),(0x9f442e74bab2c,22,53),(0x16246aae7bbb354,23,35),(0xd2387a41d7e896,23,48),(0x427c4aa0031fac,24,34),(0x1d1ea7eb3d15f48,24,35),(0xaad04dbad9426,24,45),(0x2796ddfab65620,24,47),(0x63f01c0bedbe50,25,47),(0x6aaa04961ba3a0,26,35),(0x58b7b8f46bf25c,26,45),(0x880862081d6e88,28,34),(0x259031b4c5b68d0,28,36),(0x3bb3107ed8130,29,34),(0x17d6674e4a08514,29,36),(0xeb586e7172540,29,41),(0x40ccdfcebf13e,29,42),(0x450bfc0ef97a8a,29,44),(0xfa2c201654beda,29,46),(0x18b0fff31bb4a0,31,34),(0xbb1b3c0e69fd2c,31,35),(0x9a54fabcbc60474,31,36),(0x5522a4e125609a,31,45),(0x56604613466f8c8,33,35),(0xc73bbd226ac394,33,36),(0x8fa20ab115354,33,45),(0xd4cf2e19f3a55c,33,48),(0x1c2ce1d0e8c808,33,52),(0x26f958e2550f54,33,53),(0x1612a60131082d6,34,43),(0x1612a60131082d6,34,49),(0x1e9ed9dfc85b614,34,51),(0x1eaabff668acb6,35,39),(0x338581f98b3358,35,40),(0x6aa442d4fb0aa6,35,42),(0x5d5a125d05b04e2,36,51),(0x636b815ff3d9a,39,47),(0xf4eef545917c,39,48),(0xc0922367b5300,40,46),(0x598a868afb195,40,48),(0xa8cc1b74b5059,40,53),(0x1e4e061a6b233,41,47),(0x1d48f358fdbdbf,42,46),(0xddcb4e630ddde6,43,45),(0x5e804bf7e557be,43,47),(0x7a4d61ecf3ddb49,44,46),(0x1a40b8867f4bd16,44,48),(0x98ff6d2d4a4948,45,52),(0xa3840acc100f4b,45,53),(0x1b7b5636e71e2c5,46,47),(0x7cf8112973078a,47,53),(0x400e3080f0597a,49,53),(0x26191383622e972,52,52),(0x787ac187aead8f,52,53),(0xd0cc5ba010ad8a,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9149d0a2919440,![2,1,4,-1,-1,-3,1,4,-3,-4,2,2,-2]),(0x238ea8c384ddac,![0,4,1,4,-1,-1,-1,-4,-1,-1,2,0,2])]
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
theorem conclusion : AffineWireTree.Solves t1766 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1766

namespace W113Vega13.C00.N1767
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1767
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1767.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x6a25cf71c0053188,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e020535052b0a24021f021d0219040e0a0f]⟩,⟨2,0x1b6c6d3a8f42534c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13102013202]⟩,⟨2,0x2029a6891ad94ade,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013402]⟩,⟨2,0x15ee143207d399be,0x110101012001,[.raw 2 0x35dddfd 6 0x13402013302]⟩,⟨2,0x2a370f4fb98d894c,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13502012d020b020006]⟩,⟨2,0x723721cdd8863be,0x110110201100,[.raw 2 0x35d7f5f 10 0x135020b04012d020004]⟩,⟨2,0x22241b35e58e64d6,0x1000010121100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1767.length) := [(0x4d52333e4ce0b494,0,25),(0x275a7098dc7dfc528,9,34),(0x1e5d87e83d098bc4,11,26),(0x6d8f99d2d3e28bb8,12,26),(0x7b84b6d29bf5ff8,13,22),(0x15b75a874d94c8ec,13,35),(0x9b8017024be9372c,13,51),(0x155a7dc6fa818f4,14,18),(0x131adee49668315c,14,22),(0x1781014db80fd0e4,14,28),(0x142d90b1e4569bc8,14,35),(0x1afa6acd18c1350,14,38),(0x62b86b5af73c006,14,40),(0x2414048400ea7bc,14,42),(0x19a0a2165ee9a36,14,43),(0x16e357b36292520c2,14,46),(0x95de37c3a1e232c,14,49),(0xfbda5d22f1cbb2c,15,48),(0x3341442cbdd346c,16,35),(0x38944f126a8bf590,16,48),(0x89da1801d37633a0,16,50),(0x78c4a67c3c47b84,16,52),(0x2016fdabb9cedf6c,17,36),(0x4496dfbe8e5fddf6,17,45),(0x167cc62d17a2e70,18,25),(0x41a0dab93e81150a,18,43),(0x1d67a4382fe1c284,18,45),(0x7d333e4909242d0e,18,48),(0x40236ed51636c2a8,19,43),(0x1c4246a08ac4c320,19,45),(0x5ef1898e9a29d21a,19,49),(0x3a8bff2343e079b0,20,35),(0x15001f23b0b39af4,21,52),(0x65bc353c6e7f2fea,22,48),(0x547100a7b0788b6,22,52),(0x40fa4c9b0f997c94,23,36),(0xe43360c3e9fe4298,24,35),(0x23b13a9053a9f2b6,25,45),(0x58230b2e601a6750,26,35),(0x2e8f4d230cf68968,26,36),(0x227160096da07c28,26,44),(0xa152e11454387a,26,45),(0xb4034c47398bce08,27,35),(0x141662ad21970a44,27,36),(0xff8120dd494877e,27,43),(0x271a5e04f04ef590,27,45),(0xf128a54b5c6872f4,28,36),(0x3692f0e77d1a77e,29,42),(0x5f554363afc955b2,29,46),(0x13912fd2a09e0682,29,50),(0xc000d49c1598ee4,29,53),(0x2cbbf36f9a2ca840,31,35),(0xb23db3b9296bcd7c,31,36),(0xc8eee9937ef84a4,31,45),(0x94a734f202ea7a94,31,48),(0x41e7d85e0491be3c,33,35),(0x23a5261a5727ceea,33,44),(0x3c2ea6869083000e,33,48),(0xee5c263a4c03eb28,34,51),(0x3ada2703b86534a,35,38),(0x84e5e06628ed7c2,35,39),(0x1f47a3624ed85d5a,35,40),(0x1d374891be69f14d6,36,50),(0xa4726790baff5ef0,36,51),(0x3c6b42f962a2ecbb,37,53),(0x1a6a66f5b901a,38,44),(0x9f5fb2e895f18b2,38,48),(0xcdd77370642330,39,43),(0x1c971c3709dacb8,40,46),(0x88f24fcde338,40,48),(0x2c60c9f4fe046fb,40,52),(0x5ab72695267a32,41,43),(0x3b1df8e89ae8b8c,41,52),(0x41436dd2dfaa849,42,43),(0xad737e0a1fd0575,42,46),(0x85f5fff932b6e8e,42,52),(0x58da47cbfacba2a0,44,47),(0x91c1e5bb1d59a2b0,44,48),(0xa44c29e39bf5e747,45,50),(0x4c429b48a9922bd,45,51),(0x3a9185e9e52af8aac,46,46),(0x12ce5faa392c5bdd8,46,47),(0x8994b4eb1aa0c39,50,50),(0x207b3b194db865018,52,52),(0xcb458780bb9d98f9,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1767 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1767

namespace W113Vega13.C00.N1769
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1769
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1769.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x6c7d01b6,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053014240a23021f021d041b020e0f0f]⟩,⟨2,0x7d4709e4,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020604]⟩,⟨2,0xb781ea36,0x1001010112001,[.raw 2 0x1f775fd 6 0x13102013202]⟩,⟨2,0x3de86ed6,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x12e02053014242823021f021d041b020e0f0f]⟩,⟨2,0x12cee3e2,0x1001010121001,[.raw 2 0x1f7777d 19 0x13102053405320a300a240220061d020e0a0f]⟩,⟨2,0x1de5cc08,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13502012b020604]⟩,⟨2,0x2aee16aa,0x1000010121100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1769.length) := [(0x1aab19738,0,13),(0xeaefa5fc,0,14),(0x3058c3b08,0,29),(0x93c86a958,0,48),(0x11d26f6f6,0,53),(0x56cf9ba0c,3,36),(0x1ee9e7448,11,13),(0x3c069b90,11,14),(0x8c18ef70,11,45),(0x18e037674,11,48),(0x1220fb04,11,49),(0x9f227f78,12,29),(0x25f57fd58,12,45),(0x554c236a8,12,48),(0x113899a2c,12,49),(0x7e5eb928,13,35),(0x3a4177d0,13,43),(0x4d9eb054,13,46),(0x1d7ecb8e0,13,50),(0x40db436c,14,18),(0xe6cfe3d8,15,46),(0x72dc40ac,16,50),(0xc317157e,17,46),(0x6afe48c8,18,29),(0x6d806c,18,43),(0xed4eaf1e,18,48),(0x12dd1efc4,18,49),(0xa224288e,18,53),(0x12d61b24,19,46),(0x2d9ac9b4,19,48),(0x19dc3c708,20,35),(0x6379e00,21,40),(0xda14262c,21,52),(0x5719ed38,22,36),(0x77827284,23,36),(0x22a0bb7c,23,52),(0x1823ff5ec,24,35),(0x4d5d710c,24,46),(0x36fbd5ae8,25,35),(0x1bbb551a,26,46),(0x5f4b940,27,40),(0x1028ac016,27,52),(0xb8e426dc,28,36),(0x16cd64da,28,52),(0x79c0fe34,29,29),(0x1cc719d50,29,34),(0x23d9c1c30,29,35),(0x204dc3cb8,29,36),(0x92e4ae84,29,44),(0xa134f4e4,29,50),(0x2542e74c,29,53),(0xb181fe14,31,35),(0x5aa5894a4,31,36),(0xbf24b98,31,40),(0xb7cd212c,31,52),(0x16f8d9bc,32,32),(0x25c0e13e4,32,36),(0x12a4497bc,33,35),(0x18695330,33,43),(0x7b9142f6,33,46),(0x6e2fa310e,34,48),(0x1e883c464,34,53),(0x3df5e316,35,38),(0x2a46c2d4c,35,47),(0x8cababdaa,35,50),(0x1e19c6eb2,36,45),(0x4a1df78c,36,47),(0x3d53d9702,36,50),(0x56fbb724e,36,51),(0x2a747749,41,46),(0xf3302124,43,43),(0xad23a96c,43,45),(0xbcec760d,43,48),(0x68da878,43,49),(0x16a072fe,43,50),(0x2059d9d22,45,46),(0x125172da4,45,50),(0x5f08bf6,47,50),(0x5691d4b6,47,52),(0x68404a053,48,50),(0x112d21023,49,49),(0x244576cf0,49,53),(0x33bce899b,50,50),(0xa1188331,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1769 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1769

namespace W113Vega13.C00.N1772
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1772
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1772.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3f05fe3f61f13daf38,0x1001200111000,[.raw 2 0x1f7f57f 20 0x12e024b37032a022914213c1f0a1d141b01c80f]⟩,⟨2,0x18b14b4bde5f8f0310,0x1001010112001,[.raw 2 0x1f775fd 6 0x13102013202]⟩,⟨2,0x29bbb25b37e1e76c72,0x1001010121001,[.raw 2 0x1f7777d 15 0x131021e37053201270a210c1d1e0b]⟩,⟨2,0x4842a1cc3baedb9056,0x1001010200110,[.raw 2 0x1f77fd7 21 0x134020536053201281e2428230621021d041c2311]⟩,⟨2,0x11f0371a2f4f805864,0x1001010110200,[.raw 2 0x1f775ff 10 0x1370209040132020004]⟩,⟨2,0x337359aec5ebb711cc,0x100101211000,[.raw 2 0x37ddd7f 20 0x135023737032a1e1d081a34160815080f01960f]⟩,⟨2,0x621dec56d7a2b89902,0x1001100211000,[.raw 2 0x1f5fd7f 23 0x12e024b37032a022903902314213c1f0a1d141b01c811]⟩,⟨2,0x13d735271c9ea40842,0x1000010121100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x34e08b2397af0f6d0,0x100121101,[.raw 2 0x3fdf75d 21 0x136020537053505340a32052f052e021b080d0f11]⟩,⟨2,0x15241a99df6260151a,0x100101121000,[.raw 2 0x37dd77f 19 0x1350205370530052e021f041d0216020e050f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1772.length) := [(0xdc56ad43a442c0fac,3,13),(0x3e1c7d68cce7f11540,12,33),(0x73573aed9b87834bc,13,13),(0x57b915e2c7f8329e4c,13,14),(0x69494c3ab4e05cd2fc,13,33),(0x1e5c8cdb7035c7e682,13,43),(0x1e5c8cdb7035c7e682,13,45),(0xc5d932bb78af94a4c0,13,46),(0x105e8da55f7a61ac80,13,48),(0x586dd42021c0e78e38,13,49),(0x38b968098c85cb190,14,14),(0x11c622ea8d8f875760,14,18),(0xf8a896601dda1e6fdc,14,35),(0x1d74b3ae98b23d88e,14,40),(0x5b807822130bbbad0c,14,53),(0xc3bec71e1de83e41df,16,48),(0xa1cfb34d91492fbb77,16,49),(0x12c9708747d75f1f539,16,50),(0x566caff8b5505c528,16,51),(0x2431789795559458db,17,55),(0x8cc001a6ded44555e4,18,48),(0x1e5c8cdb7035c7e682,18,50),(0x3c97d746883c75847c,18,53),(0x5ae420dd8bb1d7c9c,19,48),(0x6bfaa2d9f51299ecc,20,55),(0x4ea9f6daeef2725500,22,22),(0x31675d007578ca3968,22,29),(0x3cb919b6e06b8fcd04,22,36),(0x1ced2213f01817ccc4,22,46),(0x10d05edc4630bff3591,22,55),(0xc3bec71e1de83e41df,23,55),(0x15958d14450d81abd54,24,35),(0xedfd23591e9ab78a1,24,55),(0x1cda7cce2c3dfc9ae4,25,31),(0x566caff8b5505c528,25,52),(0xccb4f572802b6904c,26,29),(0x2a24adc772af2cf354,26,36),(0x67cced3606bf553af2,26,46),(0x12add547a1be54969ec,27,36),(0x5ed1bedda92842c4f5,27,55),(0x4879e913744d6e771c,28,29),(0x6722173dc36c19efac,28,36),(0xc5282ec153a73480,28,40),(0x511e191527d8ddf9e4,28,55),(0x35ccd5ac298c1d1ebc,29,32),(0xeb4a4c7083114196,29,38),(0x2f7183f64b3444ade,29,39),(0x6809d06a5671fe110,29,41),(0x7aa4cdd2c2b5b2c08,29,42),(0x4b26b9ea49c687b574,30,36),(0x7e0bfc7ec3e27b5e70,31,31),(0x90447006dd35ef0674,31,34),(0x1eee7f9eb88b8387a8,31,54),(0x14399d1b677501fad50,32,36),(0xf0bb02fdbe6d0bc10,32,50),(0xe10e2054264faa0a80,33,35),(0xe32517761f8d48babe,33,44),(0x9048d0f208ad668c74,33,55),(0x2e3890331fddda0d14,35,38),(0x65c4f7e49469580e8,38,55),(0xdc029d803f8bf23b,39,46),(0x305edd78267115c99,39,53),(0x83536a6089cc0e397,39,55),(0x145c85f1cd1706960,40,40),(0x1908afa0e8db3c847c,40,50),(0xca91f21cda10ac4b7,40,54),(0x16e4760b1dcd93082a,41,49),(0x1092bcd520bb4520f7,41,51),(0x14158326af1440f60a,41,52),(0x94d42855620e8bcd9,42,47),(0x4e33a01d5f36bb15,42,54),(0x15af254e14e6fe59065,45,50),(0x4f2ac4fe7c5aea4b4c,46,47),(0x2e3f6b5a7f75668aaf,52,52)]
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
theorem conclusion : AffineWireTree.Solves t1772 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1772

namespace W113Vega13.C00.N1774
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1774
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1774.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1e5231e65eebdca064bc,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053014240a23021f021d041b020e0f0f]⟩,⟨2,0x409eee05796330a7e34,0x1001010112001,[.raw 2 0x1f775fd 6 0x13102013202]⟩,⟨2,0xcc63acf78af6fcfdb90,0x1001010200110,[.raw 2 0x1f77fd7 23 0x134020537053601281e24282306210220021d021c2313]⟩,⟨2,0x124185bae5b4c55ba268,0x100101211000,[.raw 2 0x37ddd7f 23 0x1350205360534052f0a240a22021d02160215040e0f13]⟩,⟨2,0xbeff13599cc63fa644,0x1001010121001,[.raw 2 0x1f7777d 19 0x13102053405320a300a240220061d020e0a0f]⟩,⟨2,0x645d53e56b17188d050,0x110101211000,[.raw 2 0x35ddd7f 10 0x135020a040134020004]⟩,⟨2,0x55b93ed1d73657dbf00,0x110101020110,[.raw 2 0x35ddfd7 19 0x53405320a300a240220061d020e0a0f013102]⟩,⟨2,0x264d333cbaed6ea1188,0x110101002110,[.raw 2 0x35ddfd7 6 0x13202013102]⟩,⟨2,0x12fa50580d45a117caf8,0x1000010121100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x349534daf2bbeed2034,0x1000010112100,[.raw 2 0x1ff75df 6 0x13002013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1774.length) := [(0x15fcfd38a9dcc9b41dcc,13,45),(0xa2c24f59c9c6147c6ac,13,49),(0x3c9ad926cea72caef58c,13,50),(0x72f35681b9338385d78,13,54),(0x906973aadb54c35d4b0,13,55),(0x632c271fd4c57f79dd0,14,33),(0x22e8949d896872df5dc,14,40),(0x13a1af8b525e213b1c28,14,45),(0x3ad9257e6b38c7a4e318,14,46),(0xbc07e78ea555bcae668,14,47),(0x5adcd86066f7c95f83c,14,48),(0x259dec3bab935805b2c,14,49),(0x1a54d66463df8b4f9930,14,53),(0x192d57b53924ba6e6b9c,14,56),(0x5c9a0058562ab747180,15,48),(0x337e633411e56f6c9f6c,16,48),(0x3b93c392744553140dc,16,50),(0x1452e43bf3f81b9bc876,17,56),(0xf0894aa2f8c3383d738,18,29),(0x42783db9be2c9aa46258,18,48),(0xae0248de1e8b99f7cb8,20,47),(0x6a5d6ed409fff18c4dc,20,52),(0xa003e2d09923de70bb4,21,54),(0x13ef64b6a7b67169e4f0,22,22),(0x1db1f29f2193621a2cf0,22,29),(0xd30ebb3ef4e3d9d7fa8,22,44),(0x4254ead6d0ba2ae1c4,22,47),(0xcfbab5e0fce9de2d280,22,52),(0xce22dc37307e5338548,23,35),(0x1635d2b5e39803ef6f48,24,35),(0x88baed9a65915f3b8e,24,56),(0xca477d1fa68ecefcf0,25,25),(0x18374f5c871bd82b98c0,25,52),(0x1f42dd00b6197190d5c8,26,36),(0x295a773fa52f90423034,26,48),(0x2798780b554b79f26572,26,56),(0x171f72088899bb60c348,27,35),(0x216fe3823a91931d06b8,27,36),(0x6cae281948c77bfb6f0,28,29),(0x1c37762e537d58d9bae0,28,36),(0x5f3f6fbeadabcbf2908,29,29),(0x1cb57ec49d7ef77f7f28,29,35),(0x265b7a0afe253127268,29,40),(0x2b485081e75205c4f750,29,45),(0x78c2b607004784d53d0,29,55),(0xe0001c1a38ac707e218,29,56),(0x1429ba20e59e4d91b718,30,36),(0x937f4567711070d8c00,31,31),(0x1ccc2d07eb6c08de1ac0,31,35),(0x60b0b824779ee59cdaf8,31,36),(0x1b84c3f62ad9221f20e0,31,52),(0x51134906f77938d08178,32,36),(0x35228fd581078ee42c0c,32,50),(0x351b95263d5a00bee58,33,48),(0x149ce5baad043dabd7a0,33,56),(0x772575084557694f308,35,38),(0xd1c3e80aec01f93c24,35,40),(0x18cd614e13d418d4b21a,37,53),(0x7e92c150940c2ee5fa,38,45),(0x6c923d70623cdcb22a,39,52),(0x483a6a762e40d5ddf6,40,40),(0x60230852d0d13aa3efc,40,48),(0x12bd1252ae35c3aab14,40,53),(0x28efdfd3bc0fba3f80c,40,54),(0x1a5675eccd6462717cc,41,46),(0x113cd9f4842e5e0ed44,41,50),(0x19abf7c27dd09a39e0,41,54),(0x4403f445dcba2e79de4,42,46),(0xba095eed5dd997392e,42,47),(0x4f6d6cac227928a9da,42,53),(0x19e35421f4a399b3b57e,44,44),(0x2f49304264ed9bf9e70e,44,45),(0x2fd9a9ae6241abc98db6,44,47),(0x8a1fa6da02d4e4b4988,45,45),(0xd92393ba5fe4ad8f664,45,56),(0xa177db77f554d25de998,46,46),(0xadda0a4b8bf886f1a0c,46,47),(0xdbdea87c35bf38b04f7,46,56),(0x253d015a3bedfa2c7ec3,47,56),(0x3e3269412b5171d0b49e,53,53),(0x1597b43e134d77033406,54,54),(0x9b8d637298ba793881e8,55,56)]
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
theorem conclusion : AffineWireTree.Solves t1774 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1774

namespace W113Vega13.C00.N1775
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1775
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1775.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4075719393e1e4aef9df6,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12e020538052b1e240a23021f041b020e020d1411]⟩,⟨2,0xc50d4cf0774f46fac6224,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020138020b04]⟩,⟨2,0x7e8fc3356de0e4e621a78,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020138020b04]⟩,⟨2,0xbc5dcf5d1bed82d504d7a,0x100100111200,[.raw 2 0x37df57f 8 0x12b020138020c04]⟩,⟨2,0xa9b822a66e00ff7585b18,0x1001010112001,[.raw 2 0x1f775fd 6 0x13102013202]⟩,⟨2,0x768b03c0a489b012d73c6,0x100102111000,[.raw 2 0x37df57f 8 0x135020138020c04]⟩,⟨2,0xce27c9cadbe04820b14ac,0x1001010200110,[.raw 2 0x1f77fd7 23 0x134020537053601281e24282306210220021d021c2313]⟩,⟨2,0xe0bdb78be182597b2f86,0x100101211000,[.raw 2 0x37ddd7f 23 0x1350205360534052f0a240a22021d02160215040e0f13]⟩,⟨2,0x10142ece7888d40faa50a,0x110101211001,[.raw 2 0x35ddd7d 23 0x537053601281e24282306210220021d021c2313013402]⟩,⟨2,0x50e2de7831ef9adef5a86,0x1001010121001,[.raw 2 0x1f7777d 19 0x13102053405320a300a240220061d020e0a0f]⟩,⟨2,0x36552e37efb333a9b4dfe,0x1001100211000,[.raw 2 0x1f5fd7f 21 0x12e020538052b1e243223021f041b020e020d1411]⟩,⟨2,0x39af307c8df4158abb62,0x110101002110,[.raw 2 0x35ddfd7 6 0x13202013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1775.length) := [(0xc453085ce168cffc01e1c,13,13),(0x11bfab38122c95d91e714,13,14),(0x7ccae9cd5831233a5b444,13,16),(0xf7cccbb25477450b68520,13,18),(0x7672b3f996af994e25e2c,13,22),(0x1888b6def1ddbf287aa7d6,13,43),(0xb3c5cc28f439bdda0b004,14,14),(0x3a47443e221f1fa34c368,16,29),(0x91b22a9b554dcf183e884,16,48),(0x19489c30659d1c5bce130c,16,50),(0x9b572c90a0e34175238bc,16,51),(0x58872ad4d1d2e8dc33f10,17,46),(0xbcbb04c419c3239520e4,18,29),(0x228f1822df0a8dd0b2ad8e,18,48),(0x4596cd7561a0799b6ab0c,19,29),(0x44aee2824f41bc7e3ecbe,19,48),(0x9770d3d4d6ffb09dd7cf0,20,34),(0x1f4c2312e8aa048f0bab4,20,52),(0x11b5c760607fa437a0c120,21,35),(0x463b495bb678bbf67ed9e,21,47),(0x12ccdbbffdafd66ce044c,22,29),(0x3641f260e26fe9661ab4,22,45),(0x1d12a4fac220a8405c2732,22,48),(0x530a0a461ccbcc83c6e36,23,53),(0x3ce40230615b3a11b396f0,24,34),(0x9b3bf9c5b607ea4015016,24,49),(0x14c71efc34f3a8ccd50dc4,24,53),(0x17114763c107919c8e61a,25,51),(0x209aaa186c8e550fd7215c,25,52),(0x4370455b628ee64aeeef0,26,29),(0xf9d07065def0c00797850,26,34),(0x385f776e21ca8c54378314,26,36),(0x231893e048f20faa3b5584,26,46),(0x69965d1cdf3a789db4358,26,49),(0x1eaa4651cdc05788ec01c,27,36),(0x80549c9d8390a691e80ac,28,29),(0x1c25fb151247c373aafcc0,28,36),(0x504e8bb84fcb590af6340,28,44),(0xe41b5a8ca9bdb41b4e24,29,30),(0x35f423d7c62257e5494d0,29,32),(0x1f8f4af822a1c53e82924,29,33),(0x2cc558321d75a1694d3900,30,36),(0x5d819ed2070905d2abc4c,31,31),(0xbd119a0e431d35634acb6,31,52),(0x8bac49dac189786d6bd9a,32,44),(0xc961117f083d54ebca1c,32,45),(0x40a3deb0ede80e6a84c0c,32,46),(0x881bea723d7743c55b22,32,47),(0x6296283a877ce1568e3e,32,50),(0x242ad4122656c2f6b5278,33,34),(0xee737493a178e20a36d50,33,35),(0x257264b9a2d74a618925d4,33,44),(0x80ed0e08f347f73288e34,33,46),(0x2b4e7cf1c8bbb926eff28a,33,48),(0x188b1959da733c8fe61c68,33,53),(0x73e276026b5afa8c20afa,35,38),(0x57e715ae7184dab31a3ce,36,38),(0xc2b1fe429fe1ae20997e,36,39),(0x8aa64e4d0bffdefe59fe,38,46),(0x58b6269917934095c08c,38,53),(0x252f683c109ce09912c64,39,46),(0x2050d10f74c37eb1889cd,39,47),(0x1fb1aab4531abf1110a63,39,48),(0x2af2f079fc004a5408ec0,39,53),(0x29f63a6183dec80b43c3,40,40),(0x347d5557d333860ff156a,40,54),(0x9a73633a7e413c2338a6,40,56),(0xbe9fd181cfd188081d5e,41,43),(0x3b5ab67908abdcb2a09bf,41,46),(0x11fb585eee33a25dddb59,41,50),(0x27abce327cd2359b23fc,41,51),(0x1a4697bd9c84bfc057905,41,54),(0x128ca42c9b6375a6a48d7,41,55),(0x24b7226957d3344f82bf9,41,56),(0x37a950322a141f32c4cb3,42,56),(0xd4d79d34e92dc9ae8dae6,45,47),(0x2018ec265dae0970cc3578,45,50),(0x19d235aea905837dde3d,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1775 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1775

namespace W113Vega13.C00.N1776
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1776
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1776.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x893747e669fc4741ea,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020136020004]⟩,⟨2,0x5a148eb0dc26e1474e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b020136020004]⟩,⟨2,0x5327f181ba40238b90,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053014240a23021f021d041b020e0f0f]⟩,⟨2,0x6b18d1194dccd4dcde,0x1001010121001,[.raw 2 0x1f7777d 19 0x13102053405320a300a240220061d020e0a0f]⟩,⟨2,0x4ca2bda7e6870cb71a,0x1001010112001,[.raw 2 0x1f775fd 6 0x13102013202]⟩,⟨2,0x26f61eb7a6adb99122,0x100101211000,[.raw 2 0x37ddd7f 10 0x135020134020a020006]⟩,⟨2,0xc75cdf79260746a4ce,0x1001010200110,[.raw 2 0x1f77fd7 10 0x134020135020a020006]⟩,⟨2,0x24381af873bcafc18,0x1001010200111,[.raw 2 0x1f77fd5 10 0x1340200040135020a04]⟩,⟨2,0x834fed8d2b3374908,0x110101211000,[.raw 2 0x35ddd7f 10 0x135020a040134020004]⟩,⟨2,0x79ef6c07168d28dea0,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x12e02053014242823021f021d041b020e0f0f]⟩,⟨2,0x5a9e9b79018a92bc8,0x110101002110,[.raw 2 0x35ddfd7 6 0x13202013102]⟩,⟨2,0x2ba71bd9a0461e38e6,0x1000010121100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1776.length) := [(0x1158fe07a85c4e666d0,0,14),(0x3637ca868bc2f917cbc,3,13),(0x1b1d2ed0ebe8e24b84,3,41),(0x1af7b74c10f575cd9d8,12,33),(0x7bbe2b3111b0b5a40c,13,14),(0x11150fff91b943ed80,13,18),(0x35d51693b12ebfa90c,13,35),(0x143a5d14ff3d9dbd9f8,13,46),(0x5b9bbdf0a6b0bbda30,13,49),(0xee74356083f90790e2,13,54),(0x370c9ff815d70fe588,14,14),(0x19b5ac4c0e502d5a34,14,18),(0x199124642759ae28d2c,14,35),(0x87ede935824fdc1ac,15,22),(0x7146425741ed376ba,16,45),(0x2a7a58e0b8b8f4c85c,16,48),(0x15e8c5edfed489822da,16,50),(0x45bb07be63f39188cc,17,36),(0x4ee48cdae46b659a4c,17,53),(0x153d2c705c5c7a642e,18,43),(0x1ee2e3ce2722b84942,18,44),(0x2b2f1e8aba6d290ba00,18,48),(0x4590a600891ae222e4,19,29),(0x1b0aa9b8dde7a968be,19,50),(0x5a300d1fe6d2e80880,22,29),(0x263b5f25c31e6b720,22,42),(0x83049d1967ea9847bc,22,44),(0x37b051541d08285dfe,22,47),(0x27ac1dc2d4997937596,22,48),(0x4ced7dc47964a2c22c,22,52),(0x1d8b375eda53dc6419c,24,35),(0x292622828bc69b980d0,24,36),(0x1024783723527dc52,24,40),(0x3090730ed55a865548,24,53),(0xe4c32faceac5e0cc18,25,52),(0x1d7af27a4bdc96885a4,26,34),(0x3be222abd921f6d4bc4,26,36),(0x6896fd156ed0ff1bc0,26,46),(0x5c63665c8c458b5a48,26,54),(0x91fc976c151ad1a30,27,31),(0x1c519095d07b4ddae8,27,34),(0x15b59b68f9c26c537e4,27,36),(0x12480cc2962a56cc82,27,40),(0x1a81705442f86b700,27,42),(0x1da70e88893daac66c,28,29),(0x5642352ee4e8db40c,28,40),(0x51d9f2d92c4fb8e36,28,42),(0x16d38c0718e68127d0,29,29),(0xdc19bc7219bccbf0e8,29,35),(0x241b8b63a339d714e,29,42),(0x153d2c705c5c7a642e,29,43),(0xe29c0899af70336602,29,52),(0x7cc6e766be8114c9aa,30,52),(0x8e00632b41e12ee358,31,31),(0x41ceb8abe53ad2dae,31,42),(0x291433d1e53e215292c,31,48),(0xb6c49a538a63f57b0,32,32),(0x3ca4b1c9e8b2524ae1c,32,36),(0x7b800f21fbedb9c9e,32,40),(0x2f24eca5cef7f276f8,32,50),(0x10420e9134c036c174c,33,35),(0xebd793d25ee4b442d2,33,45),(0x1f19ad6de938cbc8a0,33,53),(0x3b220589bcb202b042,33,54),(0xa413330a4d0185b39c,35,38),(0x3548eb9b71a9cee7a6,36,38),(0x2d19cfb2a044cdec06,38,46),(0x13f9a6db5ac53adf4,40,49),(0xcf3f37e50591916e6,41,46),(0x1f2cd4bda1a8b686f9,41,49),(0xb1d00135eb9fa15a06,43,54),(0x11b2fa5da24d10a8d1,45,45),(0x11ec3fba1e3f9b9b014,45,50),(0xb1d00135eb9fa15a06,45,54),(0x297eab98e087fb04849,48,54),(0x141c7a879b68458d3cb,49,49),(0x2f28af15373a6f31270,51,52),(0x18401a60cce4e979d15,52,52),(0x6177656938f37aaefd,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1776 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1776

namespace W113Vega13.C00.N1779
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1779
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1779.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xd249da0c4,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053014240a23021f021d041b020e0f0f]⟩,⟨2,0x1feb2663e,0x1001210111001,[.raw 2 0x1f7757d 10 0x12e0207020006013102]⟩,⟨2,0xa9b9dbd66,0x110101000210,[.raw 2 0x35ddff7 10 0x1310201300209020006]⟩,⟨2,0x49123ac72,0x1001010111200,[.raw 2 0x1f7757f 10 0x1300209040131020004]⟩,⟨2,0xa9cdb84ae,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x12e02053014242823021f021d041b020e0f0f]⟩,⟨2,0xadc613a,0x110101000211,[.raw 2 0x35ddff5 10 0x1310200040130020904]⟩,⟨2,0xbb317b38e,0x110100201100,[.raw 2 0x35dff5f 22 0x13302012a01290128012701261421141a461901af11]⟩,⟨2,0x51d5365d2,0x1000010121100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x2b00e24b2,0x1000010111200,[.raw 2 0x1ff757f 10 0x1300201310209020006]⟩,⟨2,0x1258cfcf8,0x1000010111201,[.raw 2 0x1ff757d 10 0x1300200040131020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1779.length) := [(0xfcd8d3d8,0,26),(0x102a0926dc,0,29),(0x2117c66be,0,39),(0x15026c2584,2,13),(0x16377af240,3,12),(0x2df1db6bbc,3,13),(0xa5b6c81c0,3,14),(0x3f6be8cec0,3,16),(0x343fb3ffb0,3,36),(0x74cc6c0e1c,3,44),(0x1731205e98,9,13),(0x3d0946488,9,41),(0xc7e944d28,13,14),(0x120f25c148,13,35),(0x2656a76620,13,46),(0x136932d44,13,51),(0x264705b60,14,14),(0xbed3bf588,14,26),(0xfae0c2f0,14,29),(0x1657c2ea8,14,35),(0x3dac4b3fe,14,43),(0x48c6c2f74,14,45),(0x89b35372c,14,46),(0x3dac4b3fe,14,47),(0x166be2cc1a,14,51),(0x3780197938,16,35),(0xebf01d114,16,48),(0x62a3e25bc,16,49),(0x23a84feab8,16,50),(0xe27840f32,18,46),(0x217f316ece,18,48),(0x19200caa6,18,50),(0x1f1b22710,19,46),(0x217f316ece,20,48),(0x1019363642,21,46),(0x19200caa6,22,50),(0xd6fb5e700,23,25),(0x4cf3e3eb4,23,51),(0xed2759f14,24,34),(0x13bab2e86e,24,48),(0x1da968a242,24,51),(0x13a98b61c,25,25),(0xcafb6a138,25,27),(0x175d024cb0,25,31),(0x3c47e73974,26,34),(0x145a37aa8c,26,44),(0x1e3398552,26,46),(0x53991fff8,26,48),(0x1315f4f2ea,27,51),(0x683ec5606,28,46),(0xebf01d114,29,44),(0x1242ab8a2a,29,46),(0x1b60557136,29,51),(0x642564080,30,49),(0x9305f158c,31,31),(0x23566e01d0,31,36),(0x1e101b9bc,31,48),(0x18ca18ff0a,31,49),(0x1a6c2ba30,31,51),(0x954f721c0,32,36),(0x3faa08c2c8,33,35),(0xad38623d2,33,48),(0x2008d21e46,33,50),(0xccc333438,33,51),(0x3a246be,35,39),(0x7d26560,38,51),(0x17d43e5d,39,48),(0x18e1c1d64,39,49),(0x264541fc4,39,51),(0x24bbed31b,40,51),(0x304bb99c9,42,51),(0x429c588b42,45,45),(0xdcae6c2fb,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t1779 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1779

namespace W113Vega13.C00.N1780
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1780
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1780.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xf257d9fe29efb18,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053014240a23021f021d041b020e0f0f]⟩,⟨2,0x69e567b1bd57ce4,0x1001210111001,[.raw 2 0x1f7757d 10 0x12e0207020006013102]⟩,⟨2,0x114ef4176afc826e,0x1001010111200,[.raw 2 0x1f7757f 10 0x1300209040131020004]⟩,⟨2,0x17878fb9a753a64e,0x100100121100,[.raw 2 0x37df75f 25 0x12b020f330532053105300a2f0a24041d02160215020e1415]⟩,⟨2,0xcd29b577644a2a8,0x1001010111021,[.raw 2 0x1f7757d 10 0x1330222020306013102]⟩,⟨2,0x68588f0ca1f0e26,0x110201000110,[.raw 2 0x35fdfd7 10 0x13102012e0207020006]⟩,⟨2,0x12331260ddacd3ee,0x110101000210,[.raw 2 0x35ddff7 10 0x1310201300209020006]⟩,⟨2,0xb38debf6a7558e0,0x110101021001,[.raw 2 0x35ddf7d 14 0x13202013301310130022202090a]⟩,⟨2,0x2305d51806500692,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x12e02053014242823021f021d041b020e0f0f]⟩,⟨2,0x213cf88f2804a48,0x110101001120,[.raw 2 0x35ddf5f 10 0x1310203040133022204]⟩,⟨2,0x239896b3e4f19a6,0x1001010120110,[.raw 2 0x1f777d7 14 0x13301310130022202090a013202]⟩,⟨2,0x19c9bb4eb94fd7a,0x110100121100,[.raw 2 0x35df75f 8 0x12b020a04013302]⟩,⟨2,0x4eeb7770bc4a090,0x110100101120,[.raw 2 0x35df75f 10 0x1310222020306013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1780.length) := [(0xd0fc02fe49d022cc,3,13),(0xa4ec4e95a62b83d0,3,16),(0x8595d347c2f2a3ac,3,36),(0x1c3cfe0db4cb070,7,27),(0xfc0ffcd3f61614e8,9,34),(0x478b191f02607e8c,11,22),(0x1d5c52db5ab009d0,13,14),(0xe9c8881c8092a4,13,22),(0x11b7ccba04262006,13,45),(0x6d8a888da617ab42,13,46),(0x37ba31bd22c369f2,13,50),(0x403df1608e956fc4,13,51),(0x1c57916c717ca348,14,14),(0x9e5dd79a1d89f18,14,29),(0x96897641d5eae540,14,34),(0x69b6bed64e3d86c4,14,43),(0x2b989409599ddf4,15,46),(0x22c5061ebec03526,16,48),(0x3a6c5930b13971b4,16,50),(0x6453ec633679458,17,34),(0x1d66dd65d970bac,18,29),(0x7015ff3485427928,18,48),(0xbcc9cfe4ec1e7f8,19,29),(0xc8eb4e25bb4536a,19,46),(0x4505cf32877b92f0,20,35),(0x80f0a8899e8f362,20,49),(0x187dc4ac52190c2c,21,46),(0x5dee6cf66999f9a8,22,34),(0x1ef45428f6313a54,22,35),(0x2f470bcde6e0ed32,22,48),(0x204833e2a9981624,22,50),(0x291542d6906b0fc0,23,35),(0x76b7c98654b8d8,23,40),(0xc0530a4dd63213c8,24,34),(0x1ab77074940668a0,24,43),(0x1243eb709fe01b8,25,25),(0xac68a34740a47f0,25,27),(0x2c80ebe59016bc,25,28),(0x1f89fb3d25ed290,25,31),(0x200371a790ce0da,25,39),(0x54a144e632ebe,25,40),(0x42d70555a6d9c018,26,48),(0xcd228e3867d2fc8,27,27),(0x1e8884a1c7683ce4,27,34),(0x4e40ea18072504c,27,40),(0x4acbf07f14492830,28,36),(0x4421cb15c7c6fc88,29,43),(0x162525a69ad4e512,29,44),(0x7474e7169ffb370,29,48),(0x11d99c1e5689b984,31,35),(0xefd43e2906dc2bfc,31,36),(0x1182366c3413e6,31,40),(0x23b847fdd6954f8c,31,48),(0x52aeff7e25efa8e0,31,49),(0x3ca6425b3c035c16,32,46),(0x29df9c7e1565f23c,33,34),(0xe24c4680c0fcb708,33,35),(0xc120cebd82d851da,34,51),(0x5681dc7e0dc2264,35,39),(0x4ca4fad1fee2af6,35,40),(0x16cb323e853b7716,35,41),(0x2d3ad9ef0154cfd6,36,47),(0x650b5c357e575,39,40),(0x75d4d08b4f11332,39,48),(0x806a551fa0b7025,39,49),(0x30147479c960684,40,46),(0x33051a38075f5c3,40,47),(0xf7401fb830a7e0,41,46),(0x1bf12c68fcdfd2e,42,46),(0x1a97898a60d521b,42,49),(0x596ddf66c2f89e2f,43,43),(0x1dd5a778e7fbcde5,43,44),(0x5651e465b5582634,43,48),(0x32d7d92cc1043dab,44,46),(0x446e0c744bb2cae0,44,50),(0x18c1c184cfcded4a,45,46),(0xc4152caac199026,45,50),(0x1d577238f1e0e406,46,48),(0x74033dfd5e7a74d7,50,50)]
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
theorem conclusion : AffineWireTree.Solves t1780 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1780

namespace W113Vega13.C00.N1783
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1783
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1783.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xf458e513014,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12e020531053014240a23021f061b020d0a001411]⟩,⟨2,0x1bbd4c9dbdc,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e0207040131020004]⟩,⟨2,0x12173bbd8c88,0x1001010111200,[.raw 2 0x1f7757f 10 0x1300209040131020004]⟩,⟨2,0x750b6ff004c,0x1001010111201,[.raw 2 0x1f7757d 10 0x1300209020006013102]⟩,⟨2,0x4a5ca4a1338,0x1001210111001,[.raw 2 0x1f7757d 10 0x12e0207020006013102]⟩,⟨2,0x113e6d5b0ad8,0x100100111200,[.raw 2 0x37df57f 8 0x12b020134020604]⟩,⟨2,0x908c6c6451c,0x1001100211000,[.raw 2 0x1f5fd7f 21 0x12e020531053014243223021f061b020d0a001411]⟩,⟨2,0x24bcc5a8f9c,0x110201000110,[.raw 2 0x35fdfd7 10 0x13102012e0207020006]⟩,⟨2,0x263c3430408,0x110101000210,[.raw 2 0x35ddff7 10 0x1310201300209020006]⟩,⟨2,0x19eef19f854,0x1000010121100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1783.length) := [(0xe914052ac404,0,0),(0x6105d08e760,0,34),(0xe519c3f01be,0,52),(0xce83a62ba388,3,13),(0x1ade30712630,3,16),(0xc0b6c89f278,3,33),(0x312fa502ff480,3,36),(0xc57f18e8c8,3,40),(0x14c7727af26c,3,43),(0xb3b3d586689c,3,44),(0x696d308b7a4d,3,48),(0xa53aa18d9434,3,49),(0x16c1280e51dc,11,29),(0x88dbc0175262,11,48),(0x23190eb9f42a,11,52),(0x9b8c13b7990,13,13),(0xfe20a415248,13,18),(0x711a189065c,13,29),(0x1f48f9f875a8,13,35),(0x19ef87ca54dc,13,43),(0x10f2a16d154c,13,46),(0x50e2f61b8e4,13,48),(0x1646280eb486,13,52),(0x155262d677f6,15,35),(0x16cc49877608,15,46),(0x958d1a26a47,16,48),(0xb6a203fcd80,18,46),(0x2035aaa25800,18,48),(0xb6a203fcd80,18,52),(0x196d847c1fe0,20,35),(0x17c6e757524a,22,48),(0x50bdcf3d3f0,23,25),(0x4b6961daa488,23,34),(0x55763c2488,23,40),(0x1e1850cd2bc,24,40),(0x2a98ef0c884,25,25),(0xa667cc01ec0,25,28),(0x1f506889bfde,25,35),(0x296c7e3884c,25,46),(0x38b471a2b94,25,51),(0x2f4ebe12c32,25,52),(0x43d4767428fc,26,46),(0x26876c0b92a7,26,48),(0x1342a56d278,27,40),(0x26bc80e72648,27,50),(0x17ed2f891aa0,28,34),(0x213e12a3a4,28,40),(0xb48692bb7bf,28,48),(0x5d80059a4ab0,29,34),(0x2a212c0ea782,29,43),(0x1e76a338670,30,35),(0x11e4dbe0e210,31,31),(0x540a43be6558,31,35),(0x7f6fb8591738,31,36),(0xa3051d9b6c,31,40),(0x22aeeab33600,32,46),(0x9e8a43bcb738,33,35),(0xf10492b9798,33,36),(0x1cad71a3c600,33,46),(0xb3be37c953a7,34,48),(0xb5bf5020b208,34,52),(0x30ba016c19c,35,38),(0xadc70423acc,35,39),(0x5bec665d229,35,41),(0x20d1a937767,35,48),(0x3d1ae3ab5ed8,35,51),(0x135beb5d06b0,36,36),(0x3082e8473b0,36,45),(0x1798e8441e2d0,36,49),(0x192584fe836,38,46),(0x876be3ccc,40,40),(0x27885cf5896,40,46),(0x213f1d9183e,40,52),(0x367e5b09be0,41,46),(0x2e15d7fc7bd5,43,43),(0x2c4197ef51a0,43,48),(0x3285c419d256,45,46),(0x1596ca1a619a,45,49),(0x33f29e335e0e,47,49),(0x144aa1583158,47,50),(0x30bc136a17ab,50,50),(0xf677d66d147,50,52)]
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
theorem conclusion : AffineWireTree.Solves t1783 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1783

namespace W113Vega13.C00.N1785
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1785
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1785.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x86f2f9c580,0x1001210111001,[.raw 2 0x1f7757d 10 0x12e0207020006013102]⟩,⟨2,0x40cd1b4f612,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053505330531041f021b0219020d0f0f]⟩,⟨2,0x267ba4ef40c,0x1001010111201,[.raw 2 0x1f7757d 10 0x1300209020006013102]⟩,⟨2,0x23e1d502488,0x1001010111200,[.raw 2 0x1f7757f 10 0x1300209040131020004]⟩,⟨2,0x137d42e5358,0x1001010200110,[.raw 2 0x1f77fd7 10 0x132020134020a020006]⟩,⟨2,0xe0c63ed580,0x110101211001,[.raw 2 0x35ddd7d 10 0x134020a020006013202]⟩,⟨2,0xa3112564c2,0x1001100211000,[.raw 2 0x1f5fd7f 21 0x12e020535053305311e23041f021b0219020d0f11]⟩,⟨2,0x1055cdde020,0x100101211000,[.raw 2 0x37ddd7f 19 0x13402053505330532021d04160215020d0f0f]⟩,⟨2,0x3dded7fe58,0x1000010121100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1785.length) := [(0x5b7235a31d0,0,13),(0x221f9bf48f44,0,53),(0x1228ea487e0,2,13),(0x27f5819cff38,3,13),(0x2cac8d8f0f0,3,34),(0x235507338810,3,35),(0xea3b44e85980,3,36),(0x4e75b91c1ec,3,53),(0x1d44d9d46120,9,34),(0x91178593c00,11,52),(0x4974c84d810,13,14),(0xac13c65ee8,13,28),(0x23cb25d6740,13,33),(0x19682868ea8,13,35),(0x50cb411fc4,13,44),(0x1368af82d02c,13,46),(0x8663f996bc,13,48),(0x1172e54fbc8,13,53),(0x32f86cace30,14,29),(0x151398092d68,14,35),(0x9e5abaa674e,14,46),(0xd2faf349cc,14,53),(0x28e58f78b84,16,52),(0x7912713a884,17,46),(0x2bb88766060,17,48),(0xac11812ed6c,18,48),(0x31eb0f00538,19,48),(0x19b2b3158a4,20,48),(0x60156abfb0,21,25),(0x18474f5988,21,40),(0xd81f36e780,22,29),(0xaa4e0b33438,22,36),(0x8c6e63bf2b2,22,46),(0x6ba9ce4d088,22,48),(0x831e766848,23,48),(0x27ddac82eb8,24,48),(0x9b4ef6fab0,25,25),(0x5bf53e5020,25,27),(0x41c2428b970,25,29),(0x4bc0d13dcc,25,40),(0x4ccb78cb56c,25,50),(0x2747af451f0,25,53),(0x19a4f3bc3b6,26,46),(0x56d2d6fdc14,26,48),(0x4328f0b300,27,40),(0x68eff817b00,28,46),(0x33adc8cc4a8,29,35),(0x302a03bc80,29,40),(0x11089fc8192e,29,46),(0x1e18052e50,29,47),(0x51289784e0c,29,48),(0x2c5abe1639c,29,50),(0x7bbd80f8c50,29,53),(0x5a01cc81bc8,31,34),(0x4524835e528,31,35),(0x5928b957d10,31,36),(0x1d4c6539868,32,36),(0x17a088ea5908,33,35),(0xd78a7ed9784,34,47),(0x156ffd6f81b4,34,50),(0x1116af4d6d0,35,38),(0x5411cc120c,35,39),(0x1d5b7605ebe8,35,46),(0x13ba66d7b750,35,47),(0x34a3d4c0626c,36,49),(0xb25c2f44,39,52),(0x878f5ba92,40,40),(0x81acf8b78a,40,48),(0x59d9277a8a,40,49),(0x4b4765db7c,40,50),(0x7d1a72c724,40,53),(0x4c96734adf2,43,46),(0x8ba37cad0d3,44,46),(0xcae57acc31e,44,48),(0x16fb23da0dc4,46,46),(0x1c3094ff47f,46,47),(0x362ccc8ae6a,47,50),(0x659919103c,47,53),(0xa0f60416c4c,49,49),(0xd99ffe44b88,49,52),(0x12f51ad14f94,50,50),(0x647e4b036aa,50,52),(0x89fe5c1e3cc,52,52)]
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
theorem conclusion : AffineWireTree.Solves t1785 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1785

namespace W113Vega13.C00.N1786
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1786
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1786.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x7bd00d04992e3e443a,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e0207040131020004]⟩,⟨2,0x28ccc0228e0e5516bb6,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053014240a23021f021d041b020e0f0f]⟩,⟨2,0x21e7736c79913ed655e,0x1001010111200,[.raw 2 0x1f7757f 10 0x1300209040131020004]⟩,⟨2,0x3d49ad2aba05d15869c,0x1001010111201,[.raw 2 0x1f7757d 10 0x1300209020006013102]⟩,⟨2,0x6806c598473056b5d54,0x100100121100,[.raw 2 0x37df75f 19 0x12b02053505330a30061d0219020e0a000a0f]⟩,⟨2,0x653329867c4e736f5f2,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x12e02053014242823021f021d041b020e0f0f]⟩,⟨2,0x58758d350ab65038914,0x1001010200110,[.raw 2 0x1f77fd7 10 0x132020134020a020006]⟩,⟨2,0xd048578d98469d92d4,0x1000010121100,[.raw 2 0x1ff775f 22 0x13002012a01290128012701261421461d141a01af11]⟩,⟨2,0x10061cc7f449b69716,0x1000010121101,[.raw 2 0x1ff775d 29 0x13002000432351934323219317d30192b0327022601961d0a1001e115]⟩,⟨2,0x160b9507e20db659f70,0x110201000110,[.raw 2 0x35fdfd7 10 0x13102012e0207020006]⟩,⟨2,0x19ad7547c4b1f20d60a,0x110101000210,[.raw 2 0x35ddff7 10 0x1310201300209020006]⟩,⟨2,0x13e337af26e3e9cc390,0x110101000211,[.raw 2 0x35ddff5 10 0x1310200040130020904]⟩,⟨2,0x1aaabd31a3452f6a12a,0x100101211000,[.raw 2 0x37ddd7f 23 0x134020533053205300a22041d02160215020e0a000f13]⟩,⟨2,0x10fb1aff36a25d4ae4c,0x110101211000,[.raw 2 0x35ddd7f 10 0x134020a040132020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1786.length) := [(0x9d06b2ce9cec421838,0,40),(0x356e4c934e4a79374b9c,3,13),(0x1166427b3e9bcd815e70,11,14),(0xbcecfc9eca8501bdde4,11,33),(0x38a88cc62baedf5a9b8,12,33),(0x11d9d5777895525f3a0,13,13),(0x531e6eb3ff6e3aecb10,13,14),(0x25c258d71f516239a8c,13,18),(0x276470378bd99b05f54,13,26),(0x2d067847194ddb1ce9c,13,29),(0x2f1b6ccab71f69102e0,13,43),(0xce3dbbf8632df18b31a,13,46),(0x13f767c3f631af491c28,14,34),(0x28e12691af2aab709d0,14,36),(0x3979cbee58b4312765e,14,52),(0x111ed4fe0efd10ee730,16,33),(0x985051822112187fb86,16,48),(0x7c6731aae33492acc78,16,53),(0x680f1344da256d59150,17,36),(0x2c6b529b066e253d148,17,52),(0x19ee4a528eb42520528,18,29),(0x5b0862617866c888fc6,18,43),(0x6ed137875af6047f72,18,44),(0x101405df7f8fa483d490,18,48),(0x149e0de0acc480c0a7dc,20,35),(0x869272d79a55064ee04,21,34),(0xa62175a71bff3340564,21,35),(0x64e6bbc6b9fb3f9573c,21,36),(0x69f03b488fa9851402,21,40),(0x1ddc5beff31d16dd4ac,21,46),(0x21e03044e7b00b3b3c,21,52),(0x501c9cc35d187499988,22,36),(0x4ed303f3c531f695a7c,22,44),(0x1948632d18147f83cbc,23,25),(0x32cf96b69b7b3566ab34,24,34),(0x36b81d4a52a05eb7e42,24,52),(0xa488fc4f8b036d1848,25,25),(0x7ff624eb7b98c90aa4,25,27),(0x352cf6947b8f1dd769c,25,29),(0x574527ad7c2020dfa9c,25,50),(0x1aba02890d47ac6ae08,25,53),(0x116473b1e737dbfa0d30,26,34),(0x2815060e92b091a94c2,26,46),(0xd82c44ea45714efe52c,26,48),(0xa3ce60baedbdf02998,27,34),(0x3642ca71b084c6cd75c,27,36),(0x5bc968fb6e80cfa930,27,40),(0x6e21c23ceed9d054b8c,27,50),(0x1424b1e54686cb28f4c0,28,36),(0xc38af47af31d06818e,28,40),(0xe62a78d2af5db45dd0,29,29),(0xfa8c5a4c134f4116388,29,34),(0xc04eb5f44996dd3cce0,29,35),(0x87b9f576e05e96d352,29,40),(0x1da4aabaec1beafee92,29,50),(0x47585c5974ff8721de4,30,49),(0x4ed44548203cea10ad8,31,31),(0x1da5edae08d1d1b3e95c,31,36),(0x3928f2f614162ba80fc,31,48),(0x1a0da22bfff5253ea48,31,49),(0x17c798d82ab06685534,32,35),(0x6ea6c73d2077120dfd4,32,36),(0x98859f3bbcbc610df6,32,49),(0x6160070ac001f4597ac,33,34),(0x14bc4fb4cf2c83411258,33,35),(0xb862bbbd73b2f8afa2e,33,44),(0x5194a63334b68c20788,33,48),(0x55659cef884d0a386e,38,46),(0x3f86410033454c5910,38,48),(0x64688172f66f4fe6ed,38,52),(0x13ba78130611d9f2f2b,39,48),(0xc632a008d107e30a92,39,49),(0x6f4b602c4ac60390d,40,40),(0x20d4d996d2e38364842,40,48),(0xe4e4390d22d115da6b,41,53),(0x69e2918e1867f26e6e8,44,52),(0xbe1e16f92eed13f2244,45,53),(0x13ae2a184a2c34822662,49,52)]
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
theorem conclusion : AffineWireTree.Solves t1786 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1786

namespace W113Vega13.C00.N1787
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1787
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1787.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1aac72c8c79c28a199f4,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053014240a23021f021d041b020e0f0f]⟩,⟨2,0x31504118a9c2cd63014,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e0207040131020004]⟩,⟨2,0x1cb6728eba59957a63c2,0x1001210111001,[.raw 2 0x1f7757d 10 0x12e0207020006013102]⟩,⟨2,0xfc2a33929811c67eb82,0x1001010111201,[.raw 2 0x1f7757d 19 0x5330a30021c04180216020e14000f0f013102]⟩,⟨2,0x2af5e14ff3b7221e2688,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c0205330530052f0a23021f041d021b020d0a070f13]⟩,⟨2,0x1975dedd767b9608ebec,0x1001010111200,[.raw 2 0x1f7757f 10 0x1300209040131020004]⟩,⟨2,0x1611c1c42547cf51ce32,0x110101011021,[.raw 2 0x35ddd7d 12 0x1330224020a020308013202]⟩,⟨2,0x3bd5502b3511302010d6,0x1001010100120,[.raw 2 0x1f777df 12 0x1320201330224020a020308]⟩,⟨2,0x20226524d3af38b50dce,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x12e02053014242823021f021d041b020e0f0f]⟩,⟨2,0xd33a80718ffa12f2ca0,0x110101010021,[.raw 2 0x35dddfd 12 0x1330224020a060132020304]⟩,⟨2,0x107ea8a8114892d8150,0x1001010110021,[.raw 2 0x1f775fd 16 0x1330132012f022402000a0131020304]⟩,⟨2,0xf56ba6a60e62724b0fa,0x110201000110,[.raw 2 0x35fdfd7 10 0x13102012e0207020006]⟩,⟨2,0x111ab3a617b140edbc26,0x1001010100121,[.raw 2 0x1f777dd 16 0x13202000401330131012f022402030a]⟩,⟨2,0x36171823414a2df8d4a,0x110101001120,[.raw 2 0x35ddf5f 16 0x13102030401330132012f022402000a]⟩,⟨2,0x9d8f2a69d7ce7693c,0x101001010021,[.raw 2 0x377ddfd 27 0x1330205310a300a2f0a2d3c240221041f061602150a1406103717]⟩,⟨2,0xcc0609d0b4afc19565a,0x1010110101120,[.raw 2 0x1dd775f 27 0x5310a300a2f0a2d3c240221041f061602150a1406103717013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1787.length) := [(0x5119adf5a2f64b9bb84,0,42),(0x1c3f20e497f04d770eda0,3,13),(0xd76e4cee7faf3c73c0e8,3,16),(0x3eac6c2150f8eae62d8,3,41),(0x11732133713ffda39ad0,12,13),(0x82b8464abe28d4045d58,12,33),(0x2a31d2854213f0a470dc,13,14),(0x293d06ca43c646ae27c0,13,22),(0x222462ceffa98985aac,13,33),(0x87857e1996ae853ac2c,13,40),(0x7e8ff0c756f106d679ea,13,44),(0xc2604110d4812065dbc4,13,51),(0x81681cf5f0e3221390,14,22),(0xe46c3dcdbba3b0d9cf1c,14,35),(0x2f40065030071b43fea,14,40),(0x4af986bfceafe28ca58c,14,44),(0x280f6d9d2bd59000816e,15,51),(0x15410f0d71fbacbe206c,16,22),(0x29573f4d255fec0d6f0,16,31),(0x3cdc0af7dc0f4b15b290,16,48),(0xceb43c81badf9c432b0,17,34),(0x27994db2fbd29cf8fcc4,17,35),(0x47605c0e35a0b8de8f46,17,48),(0x27bfda8f7b680c20e018,17,51),(0x22fca00a190faf2e87b2,18,44),(0x8321789acd7fa52077e0,18,48),(0x4643c9cf199ec537cd0,19,22),(0x1cc543071f673d502810,20,51),(0x358ba2df07c1b456ac,21,36),(0x14809acbffa269b5f7a0,21,48),(0x2e817f0239d65a6232f2,21,50),(0x69a7b0efe39df8a2cc0,22,40),(0xcc2fb1c202e7c39236,22,41),(0x80e224ba665ef6ee264c,22,48),(0x3388baa04ca7e2b4bd4,23,40),(0x69d96206348a2f8b648,23,47),(0x220424983deff7d834c2,23,50),(0x505466dd36b2e1b55988,24,34),(0xf004a14ab40b7e77cc60,24,35),(0x46108251daa9fb6f09a,24,40),(0x5163eecde116f242075a,24,50),(0x4d28b4b7e68d7e83570,26,40),(0x44b9b9b2a20e2615656c,26,48),(0xa84956a5cfc3e64750a,27,40),(0x2124bd660b73276c028c,27,50),(0x9f495442846d689b81b8,28,36),(0x32a281776c73d1ae5360,28,46),(0x17899eb5d3feca169fe4,29,29),(0x275a3f271ecba4ca30d4,31,31),(0x1194ced904cfa64f88410,31,36),(0x16451f05c8eab353c,31,40),(0x89dbe297eede615ca9e0,31,49),(0x7f78722ce28c6fc07cac,33,44),(0x540088bdfa453dd54e14,33,48),(0x955cd8c4fd2d6fea4be,34,38),(0xd7d48b79aee23acb804,34,42),(0x15a83f6e6bdd7a612216,35,38),(0x1011cef5901b85351698,35,39),(0x1bfce6ad145dbdffa95c,35,42),(0x3ec0feb6313de65b6918,36,38),(0xa3aa04f8b514233f4a,38,40),(0xf879c66d5abd14e5920,38,46),(0x5a284a7bebcfb2f130e,38,49),(0x1d5a38f9b384b55ddb2,38,51),(0x2f037def2b25be83fe,39,40),(0xb69c0aa920b5df3bc74,39,47),(0x798cfdd5722b5bf1a59,39,48),(0x15ea49ff8faf48f19caf,39,49),(0x758f36441de3f5faa16,39,51),(0x5137634cde6e7c4741,40,40),(0x604786c562d98e019be,40,51),(0x4b949f1d88f2fc8367,41,46),(0xb7e08ec387bd7a46dd4,41,51),(0x1270c00292999a7af786,42,50)]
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
theorem conclusion : AffineWireTree.Solves t1787 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1787

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve1787 : AffineWireTree.Solves t1787 goal := N1787.conclusion
theorem solve1786 : AffineWireTree.Solves t1786 goal := N1786.conclusion
theorem solve1785 : AffineWireTree.Solves t1785 goal := N1785.conclusion
theorem solve1784 : AffineWireTree.Solves t1784 goal := AffineWireTree.combine t1784 l1784 goal solve1785 solve1786
theorem solve1783 : AffineWireTree.Solves t1783 goal := N1783.conclusion
theorem solve1782 : AffineWireTree.Solves t1782 goal := AffineWireTree.combine t1782 l1782 goal solve1783 solve1784
theorem solve1781 : AffineWireTree.Solves t1781 goal := AffineWireTree.combine t1781 l1781 goal solve1782 solve1787
theorem solve1780 : AffineWireTree.Solves t1780 goal := N1780.conclusion
theorem solve1779 : AffineWireTree.Solves t1779 goal := N1779.conclusion
theorem solve1778 : AffineWireTree.Solves t1778 goal := AffineWireTree.combine t1778 l1778 goal solve1779 solve1780
theorem solve1777 : AffineWireTree.Solves t1777 goal := AffineWireTree.combine t1777 l1777 goal solve1778 solve1781
theorem solve1776 : AffineWireTree.Solves t1776 goal := N1776.conclusion
theorem solve1775 : AffineWireTree.Solves t1775 goal := N1775.conclusion
theorem solve1774 : AffineWireTree.Solves t1774 goal := N1774.conclusion
theorem solve1773 : AffineWireTree.Solves t1773 goal := AffineWireTree.combine t1773 l1773 goal solve1774 solve1775
theorem solve1772 : AffineWireTree.Solves t1772 goal := N1772.conclusion
theorem solve1771 : AffineWireTree.Solves t1771 goal := AffineWireTree.combine t1771 l1771 goal solve1772 solve1773
theorem solve1770 : AffineWireTree.Solves t1770 goal := AffineWireTree.combine t1770 l1770 goal solve1771 solve1776
theorem solve1769 : AffineWireTree.Solves t1769 goal := N1769.conclusion
theorem solve1768 : AffineWireTree.Solves t1768 goal := AffineWireTree.combine t1768 l1768 goal solve1769 solve1770
theorem solve1767 : AffineWireTree.Solves t1767 goal := N1767.conclusion
theorem solve1766 : AffineWireTree.Solves t1766 goal := N1766.conclusion
theorem solve1765 : AffineWireTree.Solves t1765 goal := N1765.conclusion
theorem solve1764 : AffineWireTree.Solves t1764 goal := AffineWireTree.combine t1764 l1764 goal solve1765 solve1766
theorem solve1763 : AffineWireTree.Solves t1763 goal := N1763.conclusion
theorem solve1762 : AffineWireTree.Solves t1762 goal := AffineWireTree.combine t1762 l1762 goal solve1763 solve1764
theorem solve1761 : AffineWireTree.Solves t1761 goal := AffineWireTree.combine t1761 l1761 goal solve1762 solve1767
theorem solve1760 : AffineWireTree.Solves t1760 goal := AffineWireTree.combine t1760 l1760 goal solve1761 solve1768
theorem solve1759 : AffineWireTree.Solves t1759 goal := N1759.conclusion
theorem solve1758 : AffineWireTree.Solves t1758 goal := AffineWireTree.combine t1758 l1758 goal solve1759 solve1760
theorem solve1757 : AffineWireTree.Solves t1757 goal := N1757.conclusion
theorem solve1756 : AffineWireTree.Solves t1756 goal := N1756.conclusion
theorem solve1755 : AffineWireTree.Solves t1755 goal := AffineWireTree.combine t1755 l1755 goal solve1756 solve1757
theorem solve1754 : AffineWireTree.Solves t1754 goal := N1754.conclusion
theorem solve1753 : AffineWireTree.Solves t1753 goal := N1753.conclusion
theorem solve1752 : AffineWireTree.Solves t1752 goal := AffineWireTree.combine t1752 l1752 goal solve1753 solve1754
theorem solve1751 : AffineWireTree.Solves t1751 goal := AffineWireTree.combine t1751 l1751 goal solve1752 solve1755
theorem solve1750 : AffineWireTree.Solves t1750 goal := AffineWireTree.combine t1750 l1750 goal solve1751 solve1758
theorem solve1749 : AffineWireTree.Solves t1749 goal := AffineWireTree.combine t1749 l1749 goal solve1750 solve1777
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
    have v2 : Valid t2 x := by
      refine push_valid 38 t1 ⟨l1, false⟩ x v1 ?_
      change 0 ≤ evalLinear l1 x
      rw [e1]
      exact hpos 4412 (by decide)
    have e2 : evalLinear l2 x = signedMass w 3469 := eval_mask w 3469 l2 (by decide +kernel)
    have v1746 : Valid t1746 x := by
      refine push_valid 38 t2 ⟨negLinear l2, true⟩ x v2 ?_
      change 0 < evalLinear (negLinear l2) x
      rw [evalLinear_neg, e2]
      exact neg_pos.mpr (hneg 3469 (by decide))
    have e1746 : evalLinear l1746 x = signedMass w 4920 := eval_mask w 4920 l1746 (by decide +kernel)
    have v1747 : Valid t1747 x := by
      refine push_valid 38 t1746 ⟨l1746, false⟩ x v1746 ?_
      change 0 ≤ evalLinear l1746 x
      rw [e1746]
      exact hpos 4920 (by decide)
    have e1747 : evalLinear l1747 x = signedMass w 5816 := eval_mask w 5816 l1747 (by decide +kernel)
    have v1748 : Valid t1748 x := by
      refine push_valid 38 t1747 ⟨l1747, false⟩ x v1747 ?_
      change 0 ≤ evalLinear l1747 x
      rw [e1747]
      exact hpos 5816 (by decide)
    have e1748 : evalLinear l1748 x = signedMass w 4284 := eval_mask w 4284 l1748 (by decide +kernel)
    have v1749 : Valid t1749 x := by
      refine push_valid 38 t1748 ⟨l1748, false⟩ x v1748 ?_
      change 0 ≤ evalLinear l1748 x
      rw [e1748]
      exact hpos 4284 (by decide)
    exact solve1749 x (fun j => hw.nonneg _) (weights_mass w hw) v1749
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
