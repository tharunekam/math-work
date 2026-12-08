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
def t1977 := AffineClosure.negative t1747 l1747
def l1977 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1978 := AffineClosure.positive t1977 l1977
def l1978 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1979 := AffineClosure.positive t1978 l1978
def l1979 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1980 := AffineClosure.positive t1979 l1979
def l1980 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1981 := AffineClosure.positive t1980 l1980
def l1981 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t1982 := AffineClosure.positive t1981 l1981
def t1983 := AffineClosure.negative t1981 l1981
def l1983 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t1984 := AffineClosure.positive t1983 l1983
def t1985 := AffineClosure.negative t1983 l1983
def l1985 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1986 := AffineClosure.positive t1985 l1985
def t1987 := AffineClosure.negative t1985 l1985
def t1988 := AffineClosure.negative t1980 l1980
def l1988 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1989 := AffineClosure.positive t1988 l1988
def l1989 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t1990 := AffineClosure.positive t1989 l1989
def t1991 := AffineClosure.negative t1989 l1989
def t1992 := AffineClosure.negative t1988 l1988
def l1992 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t1993 := AffineClosure.positive t1992 l1992
def l1993 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t1994 := AffineClosure.positive t1993 l1993
def l1994 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t1995 := AffineClosure.positive t1994 l1994
def l1995 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,-1]
def t1996 := AffineClosure.positive t1995 l1995
def t1997 := AffineClosure.negative t1995 l1995
def t1998 := AffineClosure.negative t1994 l1994
def l1998 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1999 := AffineClosure.positive t1998 l1998
def l1999 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t2000 := AffineClosure.positive t1999 l1999
def t2001 := AffineClosure.negative t1999 l1999
def t2002 := AffineClosure.negative t1998 l1998
def t2003 := AffineClosure.negative t1993 l1993
def t2004 := AffineClosure.negative t1992 l1992
def l2004 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t2005 := AffineClosure.positive t2004 l2004
def l2005 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,1,-1,-1,1,-1]
def t2006 := AffineClosure.positive t2005 l2005
def l2006 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t2007 := AffineClosure.positive t2006 l2006
def t2008 := AffineClosure.negative t2006 l2006
def l2008 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t2009 := AffineClosure.positive t2008 l2008
def t2010 := AffineClosure.negative t2008 l2008
def t2011 := AffineClosure.negative t2005 l2005
def l2011 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t2012 := AffineClosure.positive t2011 l2011
def t2013 := AffineClosure.negative t2011 l2011
def t2014 := AffineClosure.negative t2004 l2004
def t2015 := AffineClosure.negative t1979 l1979
def l2015 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t2016 := AffineClosure.positive t2015 l2015
def l2016 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t2017 := AffineClosure.positive t2016 l2016
def l2017 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2018 := AffineClosure.positive t2017 l2017
def t2019 := AffineClosure.negative t2017 l2017
def l2019 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2020 := AffineClosure.positive t2019 l2019
def t2021 := AffineClosure.negative t2019 l2019
def t2022 := AffineClosure.negative t2016 l2016
def l2022 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2023 := AffineClosure.positive t2022 l2022
def t2024 := AffineClosure.negative t2022 l2022
def t2025 := AffineClosure.negative t2015 l2015
def t2026 := AffineClosure.negative t1978 l1978
def l2026 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2027 := AffineClosure.positive t2026 l2026
def l2027 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2028 := AffineClosure.positive t2027 l2027
def t2029 := AffineClosure.negative t2027 l2027
def t2030 := AffineClosure.negative t2026 l2026
def l2030 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t2031 := AffineClosure.positive t2030 l2030
def l2031 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2032 := AffineClosure.positive t2031 l2031
def l2032 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,1,-1,1,1,-1]
def t2033 := AffineClosure.positive t2032 l2032
def l2033 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2034 := AffineClosure.positive t2033 l2033
def l2034 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t2035 := AffineClosure.positive t2034 l2034
def t2036 := AffineClosure.negative t2034 l2034
def l2036 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t2037 := AffineClosure.positive t2036 l2036
def l2037 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2038 := AffineClosure.positive t2037 l2037
def t2039 := AffineClosure.negative t2037 l2037
def t2040 := AffineClosure.negative t2036 l2036
def t2041 := AffineClosure.negative t2033 l2033
def l2041 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2042 := AffineClosure.positive t2041 l2041
def t2043 := AffineClosure.negative t2041 l2041
def t2044 := AffineClosure.negative t2032 l2032
def l2044 : Linear 13 := ![1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,-1]
def t2045 := AffineClosure.positive t2044 l2044
def l2045 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t2046 := AffineClosure.positive t2045 l2045
def l2046 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2047 := AffineClosure.positive t2046 l2046
def l2047 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,-1]
def t2048 := AffineClosure.positive t2047 l2047
def t2049 := AffineClosure.negative t2047 l2047
def t2050 := AffineClosure.negative t2046 l2046
def l2050 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2051 := AffineClosure.positive t2050 l2050
def t2052 := AffineClosure.negative t2050 l2050
def t2053 := AffineClosure.negative t2045 l2045
def t2054 := AffineClosure.negative t2044 l2044
def t2055 := AffineClosure.negative t2031 l2031
def l2055 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2056 := AffineClosure.positive t2055 l2055
def t2057 := AffineClosure.negative t2055 l2055
def t2058 := AffineClosure.negative t2030 l2030
def l2058 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2059 := AffineClosure.positive t2058 l2058
def l2059 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t2060 := AffineClosure.positive t2059 l2059
def l2060 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2061 := AffineClosure.positive t2060 l2060
def t2062 := AffineClosure.negative t2060 l2060
def t2063 := AffineClosure.negative t2059 l2059
def l2063 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t2064 := AffineClosure.positive t2063 l2063
def l2064 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t2065 := AffineClosure.positive t2064 l2064
def l2065 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2066 := AffineClosure.positive t2065 l2065
def t2067 := AffineClosure.negative t2065 l2065
def t2068 := AffineClosure.negative t2064 l2064
def l2068 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t2069 := AffineClosure.positive t2068 l2068
def t2070 := AffineClosure.negative t2068 l2068
def t2071 := AffineClosure.negative t2063 l2063
def t2072 := AffineClosure.negative t2058 l2058
def l2072 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t2073 := AffineClosure.positive t2072 l2072
def t2074 := AffineClosure.negative t2072 l2072
def l2074 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t2075 := AffineClosure.positive t2074 l2074
def t2076 := AffineClosure.negative t2074 l2074
def l2076 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2077 := AffineClosure.positive t2076 l2076
def l2077 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t2078 := AffineClosure.positive t2077 l2077
def t2079 := AffineClosure.negative t2077 l2077
def t2080 := AffineClosure.negative t2076 l2076
end W113Vega13.C00

namespace W113Vega13.C00.N1982
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1982
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1982.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x65a617492b36bea1784,0x1001010111002,[.raw 2 0x1f7757f 10 0x133020704012f020a04]⟩,⟨2,0xc083eb01462e76c2242,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020a04]⟩,⟨2,0x619a17ae6f86e8391a2,0x1001000111002,[.raw 2 0x1f7f57f 21 0x133020531052f14240a23041f041b020d0a0a1411]⟩,⟨2,0x3b74cec18d7104330b6,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12e020531052f14240a23041f041b020d0a0a1411]⟩,⟨2,0x2c8ba5fb64b78be38f4,0x110101021001,[.raw 2 0x35ddf7d 8 0x132020131020104]⟩,⟨2,0x263216010d35efca782,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,0x146a7fd00af51eb5d3c,0x111011020011,[.raw 2 0x3575ff5 8 0x134020a04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1982.length) := [(0xc304110fcd611f61658,3,13),(0x14df1ec8ececf3cc740c,3,15),(0x39e469c921a41f68d6a8,3,16),(0x21cf98dbef500c16a6a,3,40),(0xc99956ff68d7fe5c0a0,3,45),(0x10c4f5d2d58461455624,7,30),(0x25ec676969eced75dd8,10,39),(0x21a90efcab2c256550e,10,40),(0x450420ac20d366579ac,13,13),(0x10ad61424a0604801b4,13,16),(0x245a54c2052f24a23f58,13,35),(0x14aae1514a7e6738fa,13,39),(0xf74deeb0467e568782,13,45),(0x3904a5d7b4021c59424,13,50),(0x2c064172fb359761f22,13,51),(0x2f5021c0bc904215fcc,14,14),(0x9591a8cd6bb43357f8,14,16),(0x1ea3ad5d19cd7c78997c,14,44),(0x4b326c4dc501465a188,14,47),(0xfa445a7d2695cd78b72,15,51),(0x3485c375d1060dcf1d4,16,35),(0x2eaad17e529e4677ef6,16,43),(0x2eaad17e529e4677ef6,16,45),(0x2ec392ea68fb0b051ac,16,48),(0x29f13a609424bc69e58,16,52),(0x1dde14ccab6e4b53600,18,35),(0x7051304e175815eefb0,20,49),(0x4f33f2041012fbc340,20,52),(0x248b78bcaf9781be93f0,22,36),(0x60c7272d7961f2f25f4,22,46),(0xfe90ea1e3d9fa98fe2,22,47),(0x1df907c455abbe2cbb2,22,49),(0x9143b1c986307d35e92,22,51),(0x81ca5ceb5a354ca07f6,24,46),(0x4c23ea4ce8022736124,24,49),(0x2ea4b93cdb4bff03e68,25,35),(0xc306f28db091a381f76,25,46),(0x589c0bdee6c302e1d4e,25,52),(0x1f5186d626f28e574f48,26,35),(0x116c5bf83880971b086,26,51),(0xab108e4ae02ecf09f42,27,49),(0x131247f331dc0c853b6,28,46),(0x4efab3ac21e9e7a4cee,28,49),(0x36c86490844a96cc480,29,29),(0x122fc9e698440be6ff58,29,34),(0x12aa72f1e42469e63dc0,29,36),(0xc81397147b4d425a090,29,37),(0x280fcac0353e71ec48,29,42),(0x69de126db18d94e1e1a,29,46),(0xe03b31718137b603042,30,46),(0x3c4361e76f4a20b0688,30,52),(0x100b69a9ce69470e0ad0,31,36),(0x14deaf7c59b680abf3ec,32,36),(0x12236fe1935bdc5dde6c,32,44),(0x9b75622b8234d322956,32,51),(0x10c010b8896e1196540e,33,45),(0x51f23e13f4ad043c1f4,35,39),(0x3c19765dffd2b3e71b2,35,40),(0x2d22e65e7d60470a97e,36,39),(0x449b8514d372cbc6f0bc,36,48),(0x15da81598d2eb5debbe2,36,52),(0x19757c3b71303e9c1,38,39),(0x4f7c671f781c6b416,39,39),(0xeecf8687c8400261,39,40),(0xe968cab97c2169eb3b,39,45),(0x264572ae06f7f92e106,39,49),(0x55eba8c76ebb5fdc06,40,46),(0x58123dd8aca1e132e5,40,52),(0x838388dc334ed371fe,41,52),(0x1c800e1c86384f5b219,42,49),(0x2415e661bf3edf543706,43,44),(0x7ba16fca890c2a38556,43,49),(0x1369ba31c73d79d7eadd,44,44),(0x4b1a6e2b5430b7827d1,44,45),(0xff3af111cd162dad0bd,44,51),(0x1ae262a2a54d5e70a712,45,48),(0x369b3933ee3df07017f9,45,51),(0x97c755c96760c0699b8,46,49),(0x2a46b8a9090a67d45759,46,52),(0x3426c2655c23e9d4fd5,47,47),(0x1449079a4cb172cea878,47,49),(0x45dd262f7be76d29e179,48,51),(0xeab69d74872003d86ea,51,51)]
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
theorem conclusion : AffineWireTree.Solves t1982 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1982

namespace W113Vega13.C00.N1984
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1984
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1984.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x1cfab5b54,0x1001010110002,[.raw 2 0x1f775ff 27 0x135020a340f330a32142f01270a230c210a1f041d0416020e3c17]⟩,⟨2,0x4f6f206c,0x1001010111002,[.raw 2 0x1f7757f 10 0x135020304012f020a04]⟩,⟨2,0xbcfe0b64,0x1001010210001,[.raw 2 0x1f77dfd 31 0x135020f341e33232f142d02271e230e210e201a1e0c1d021c08160810781b]⟩,⟨2,0xba798b10,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,0xba798b10,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053114240a23041f021d021b020e0f0f]⟩,⟨2,0xdcda51c,0x1001000211001,[.raw 2 0x1f7fd7d 19 0x13302053505340531052f061e021d020d0a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1984.length) := [(0x230f1afcc,7,14),(0x2118f82d0,7,39),(0x8bfc7e620,7,51),(0x1511455094,7,53),(0x93c03e92,13,14),(0xf067590,13,17),(0x5f5a3d5e,13,19),(0xf7c79e8e,13,22),(0xd10518b2,13,29),(0xe8c128fe,13,32),(0x230112122,13,33),(0x3515ee40,13,39),(0x8db05fb2,13,43),(0x8db05fb2,13,45),(0x15526a3ad,13,47),(0x76101ae92,13,51),(0x8b55b64f,13,52),(0x43a6e14bc,14,36),(0x1e31add0,14,46),(0xb869a6e6,14,48),(0x22f5c0748,14,49),(0x2b9fa6ca0,15,35),(0x7a3ba60,15,39),(0x1d4ca9560,16,46),(0x2db592ee0,19,46),(0x1f68ae970,22,46),(0xff51daec,22,49),(0x2af8f85c0,24,51),(0xff51daec,28,49),(0xbefd3360,29,43),(0xbefd3360,29,45),(0x17d98d4f0,29,46),(0x55874bc8a,29,49),(0xbb04609e,29,52),(0x1e9a06320,30,35),(0x13c0005e0,31,44),(0x3cb557ed0,32,46),(0x2212fdd20,33,44),(0x3f8d2c2,33,52),(0x445d8b1e0,35,35),(0x6d0f20f90,35,45),(0x3ab109ab0,35,46),(0xa83d9a656,35,49),(0x131951f0,39,45),(0x5e4a34d3,39,49),(0xc427cf8,42,46),(0xc26d998,42,49),(0x25c6fde3a,43,48),(0x2745e9469,43,49),(0x1d38af18b,44,44),(0x9ee0ee5,44,47),(0x64ee3a013,44,48),(0x493fa7570,45,46),(0x25c6fde3a,45,48),(0x2745e9469,45,49),(0xbefd3360,46,51),(0x245f1bc7d,46,52),(0x37c0178ac,47,48),(0x64b78617a,48,51),(0x5ce834801,48,52),(0x13a5efc1e,49,49),(0xc2596236,49,51),(0x809791dd0,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1984 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1984

namespace W113Vega13.C00.N1986
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1986
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1986.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x8153b397e7788a6729a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩,⟨2,0x57283c180cbf1c3d6e2,0x2000110101100,[.raw 2 0x3fd775f 31 0x136020a3514342833052f142d0a2b062104200c1d021304100e0e1c0d551b]⟩,⟨2,0x546fa839e226f93b76,0x1001010111002,[.raw 2 0x1f7757f 21 0x1330207040a3405310a2f0a23041f041d020d0f0f]⟩,⟨2,0x3ff4adc66e7833d7f56,0x1001010110201,[.raw 2 0x1f775fd 8 0x131020004013502]⟩,⟨2,0x846b49eb7d50386448,0x1001210110001,[.raw 2 0x1f775fd 23 0xf360533053205310a22041d021b0219020d0a13013502]⟩,⟨2,0x358e4ea9df8f8450014,0x1001000111002,[.raw 2 0x1f7f57f 19 0x13302053114240a23041f021d021b020e0f0f]⟩,⟨2,0x3f9494ef52792595198,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13602012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0xb1e6ef29c3f87a9bf8,0x1001010120110,[.raw 2 0x1f777d7 8 0x131020104013202]⟩,⟨2,0x33437aa2f2b6d9261bc,0x2001000111001,[.raw 2 0x3f7f57d 21 0x133020a36053505340531052f021e021d060d0a11]⟩,⟨2,0xb02ebf0f074e667a80,0x110101001210,[.raw 2 0x35ddf77 8 0x135020131020004]⟩,⟨2,0x1d5efc69afb151e6f3e,0x110201001110,[.raw 2 0x35fdf57 23 0x135020f360533053205310a22041d021b0219020d0a13]⟩,⟨2,0x64595c928bda8bd55e,0x110111200110,[.raw 2 0x35d5fd7 19 0x53605310a240a23041e041d020e0a0f013302]⟩,⟨2,0x359a8333b9f48ac1d30,0x111001210011,[.raw 2 0x357ddf5 27 0x12a02b62314200a1e481d0a1c141a0a160a13140d01cd15013602]⟩,⟨2,0x5f8725938fb81d5f1ae,0x1001010210100,[.raw 2 0x1f77ddf 19 0x131020f36053505331423021f061d020d050f]⟩,⟨2,0x8d0e90c192469c1122,0x110111200011,[.raw 2 0x35d5ff5 19 0xf361423021f061d020d050b01350133013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1986.length) := [(0x55aef7f11cf2982324,10,39),(0x1eeda3d970c36a20d00,13,13),(0xa0c685cbc13024ee6b4,13,14),(0x2b1bf370c5cc3d26fa0,13,18),(0x5fdcfd4613737b5dd4,13,25),(0x1f53ad586b0c34e7558,13,30),(0x468f275a6b739b389ec,13,32),(0x1c116a8bbc942baac630,13,35),(0x110eb01d463d68c83d8,14,15),(0x351efd8f54633465500,14,16),(0x1727cff994c307806d0,14,22),(0x2c3bba6108602fd1234,14,25),(0xf1ddc7c5bccf3a27a0,14,26),(0x62f0bff4e8d5db391a0,14,31),(0x2f6d9b157c735f87ab8,14,33),(0x10d1b465e6b90d66e64,15,31),(0x3c6356567a2c28c93e,15,51),(0x6f2a38762745cadd5a2,15,53),(0xc57dbdc29136630430,16,16),(0x8ecef2f831f74ab1b4,16,31),(0x204bff535a1c9bd6d00,16,32),(0x3bd2d6e0d5df5e6ade0,16,33),(0x2c9d0f59ffc19a8ac8,17,32),(0x3f0f857f0ba51ca120,17,43),(0x8e7138444d706ba32a,17,44),(0x1ac6ad7b590bcf8afb4,18,52),(0x4d276a567f9b5cd9d8,19,32),(0x1aeaad4e75f62dae958,19,43),(0x2331d29fa8807323c18,19,49),(0x414f82b0da4afedac4,22,47),(0x23adc0ff9de2d6452de,22,54),(0x31e258a9fa970620608,24,43),(0xbe44bf71750ce0fe9c,25,27),(0x46a102b80a717b13364,25,29),(0x1edba5a666b07f78a78,25,43),(0x145b0958dfc92cddd71c,26,35),(0x12c0bcf85aaccdd33d0,26,43),(0x1777751951011b1f4156,26,51),(0x5137a4054ab5e23cd24,27,29),(0x1e4069ace64209b7ec,27,42),(0x8e74b67d19cc32f79dc,27,54),(0x4548a6ea59487bfb220,28,29),(0x98cabc960c30fe62c18,29,29),(0x977d11ec3524977c73c,29,32),(0x69f62c55425889d914,29,39),(0xefc2c03437674222e4,29,42),(0xcdcc041a25187f2b9a,30,39),(0x261975d5afb9c2f52e,31,40),(0x765c586062adeffac0,31,41),(0x5d80f963199b585072,31,42),(0x23adc0ff9de2d6452de,31,52),(0x5a5822c4098d3fe959c,32,33),(0x22b95d5cf34d42144808,33,35),(0x7874a9987b74356b888,33,45),(0x9d13b4b76e417f93fca,33,47),(0x106aa6332cd5ab00c54c,33,51),(0x1c6dce234b378903d04,33,52),(0x488ac1991de87dc47c8,35,38),(0x3cdcbd7dd8c52ccaa84,35,39),(0x4b534eafd52ffe7af4e,35,41),(0x21f5f4cb75c4629668a,36,39),(0x6be4a38432010fdb0,38,45),(0x2aa12538612d87c35c,38,47),(0x8030957be7d8289ed4,38,50),(0x307acd6c83c66436df6,38,51),(0x354a5c4ee19dd10052f,38,54),(0x166a97683987a720d62,39,45),(0x5908d6e9c69c4c9f07,39,49),(0x8c4d71a0de2f257ea3,40,49),(0x1d6c2c1f3e5884a6aa,40,50),(0xa9679725dbf270f282,41,48),(0x111cb032a0d554c57cb,41,49),(0x47820a663729a4f22e9,41,51),(0x1b7c00358f55c672d3f,41,53),(0x2a1e6a6e67107ad303c,42,49),(0x4f08a894414a483850,42,51),(0xeb6726530cd4ed5212,42,54)]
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
theorem conclusion : AffineWireTree.Solves t1986 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1986

namespace W113Vega13.C00.N1987
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1987
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1987.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xac4e5e500f2542cfdde4c,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020136020704]⟩,⟨2,0x34ef57682bc8dc525f102,0x1000110121100,[.raw 2 0x1fd775f 8 0x130022404013602]⟩,⟨2,0x35e35b1630ab00cd6102e,0x1001010112001,[.raw 2 0x1f775fd 8 0x133020704013502]⟩,⟨2,0x36a7ffae60036a884fb40,0x1001010111002,[.raw 2 0x1f7757f 25 0x133020704193614340531142f1e240a23041f041b020e2813]⟩,⟨2,0x2a24c85b98beb4d2cf368,0x1001000112001,[.raw 2 0x1f7f5fd 8 0x133020135020704]⟩,⟨2,0x6d1eca280f9ff9bb93778,0x1001000111002,[.raw 2 0x1f7f57f 19 0x13302053605311e240a23041f041b020e140f]⟩,⟨2,0x27bb856818b226da04884,0x1001010110201,[.raw 2 0x1f775fd 8 0x131020004013502]⟩,⟨2,0x57530dcb3e65123fe1f50,0x111001020011,[.raw 2 0x357dff5 8 0x136020130022404]⟩,⟨2,0x6e532f65371a07fb0fb90,0x1020110101100,[.raw 2 0x1fd775f 8 0x134020704013602]⟩,⟨2,0x2a418fdb869278f1c6552,0x121001010011,[.raw 2 0x377ddf5 8 0x136020134020704]⟩,⟨2,0x2a43327efc8990869d330,0x110101021001,[.raw 2 0x35ddf7d 8 0x132020131020104]⟩,⟨2,0x1ec709f6cbc234fba9958,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053605311e240a23041f041b020e140f]⟩,⟨2,0x57db892389477e95b12a,0x101201010011,[.raw 2 0x377ddf5 14 0x136012f012e0207080134020704]⟩,⟨2,0xb4f894231103ed61429a,0x1001010120110,[.raw 2 0x1f777d7 8 0x131020104013202]⟩,⟨2,0x4aef99827fdd94c28795a,0x110101002110,[.raw 2 0x35ddfd7 8 0x135020133020704]⟩,⟨2,0x26431c65d6f5d408e3852,0x110111002110,[.raw 2 0x35d5fd7 8 0x135020704013302]⟩,⟨2,0x12bb0ad5248a12afe26f8,0x101011210011,[.raw 2 0x3775df5 14 0x136012f012e022304070a013402]⟩,⟨2,0x25d434939a5b55a95cae2,0x110211000111,[.raw 2 0x35f5fd5 19 0x53605311e240a23041f041b020e140f012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1987.length) := [(0x332b598e6b0bb93ae3b88,7,39),(0x75125b2f8113547b6914c,13,13),(0x66c7d6a32fa1a60796556,13,14),(0x750af3378731e947e5ada,13,31),(0x44b42f91d7388e48efd12a,13,35),(0x24bf66692070ab90bf99,13,39),(0x8ef44298292f950779353,13,51),(0xc1df42ea55b35039bb268,13,53),(0x3d355faf569e8fb02c1f8,14,15),(0x2e75b72caf572fcbdb680,14,16),(0x290ab9a1a650e2fcae1fa4,14,44),(0xc07eca3caa07e94a81f66,15,43),(0x8571007b189862096b88,15,47),(0x18aaefe0852fa6a1e04ae4,15,51),(0x18da65616da447986cd76,15,53),(0xcab6f1f88d79e1013a1dc,16,31),(0x2a7a505b8a61eccb4ea9a4,16,35),(0xd2c97c89845204c367c28,16,48),(0x1b04208c056136c3930c5c,16,53),(0x8571007b189862096b88,17,45),(0x7db965e786e49bda59090,17,51),(0x12c6676a19b40b897f8caa,18,49),(0x2745cac795165ce79cb00,20,47),(0x15e07e8e3d9d4fa0b426ac,20,49),(0x18597b375384e8a12b34,21,40),(0x19be5cd6a6e9a85b5c5c2,21,46),(0x1f3711e48e3a0b1de8ad4,21,51),(0x8ce773f0c16d55061190,22,40),(0x84ed00f14bc8ba5708dd8,22,52),(0x7470fb9e10f1d37fd2ea4,23,35),(0x2456f56149e9edb298aeb8,24,35),(0x134449ad83b0839b3a3c74,24,49),(0xc07eca3caa07e94a81f66,25,43),(0xcfcdaf64d835dd80a10f4,25,54),(0xb4d0dd03014b76a08dbca,26,47),(0x2641b4e7ab41b77886e612,26,51),(0x6e9cc24b3ed06a27c84c4,27,27),(0x210b9f95d527ee63ad8,27,40),(0xc88667ba7e92d11959188,27,49),(0x12929fb74979c020f30774,28,46),(0xcd882d5aadb1878499f54,29,29),(0xfb94026f5bb17bb4f26,29,40),(0x25027d447a3282e91a40,30,39),(0x305538ff59523adbee7c,31,40),(0x867a96ece2cadb2ed1b8,31,41),(0x439022f756e37625452e0,31,52),(0x18cf9a824eac98b0a391e,32,44),(0xc6e4be73bb01de479054,32,45),(0xc39cf01ac56c768e87616,32,46),(0x162de47f0e1d886ac384ba,32,53),(0xd64fdf4f2b33eb064a704,33,35),(0xd0462b9c00cbb22b3fbbe,33,45),(0xbd20895ac8747b699428a,33,47),(0x20a33f63d52a7cc214faa,35,38),(0x1c014bec0a585aa63fb98,35,39),(0x3201d4acc6e6773e38122,35,41),(0x8bd23ced504c2d7931828,36,38),(0xa9255c319aa521aed978,36,39),(0x5e1b7a5565f54c016b98,38,43),(0x4c755ac7366cffbc530a,38,47),(0x104fc263da9daff41ea80,38,50),(0x25458bd819d05d4896c5e,38,51),(0x45c49667d05c013a3e105,39,45),(0x5ab9c3bda9768b98aa7,40,40),(0x280083d5696f11df5866,40,50),(0x9e96ec15ff92ec14c263,40,54),(0x7057b916cee3f9054bca,41,43),(0x118ad127dba2204084d,41,47),(0x1a6b48b871ef469574dce,41,51),(0x113ec67cd802ad2c54,42,46),(0xb13c5e6a52348e72c894,42,47),(0x1b8d3ff8956d0764d86db,42,49),(0x399c80d1ce4799f6c60eb1,43,44)]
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
theorem conclusion : AffineWireTree.Solves t1987 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1987

namespace W113Vega13.C00.N1990
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1990
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1990.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x20e83,0x1001010111002,[.raw 2 0x1f7757f 8 0x13402012f020a04]⟩,⟨2,0x1e7b6,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,0x3ff42,0x110100201100,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,0x1eb20,0x110101021001,[.raw 2 0x35ddf7d 8 0x132020131020104]⟩,⟨2,99576,0x1001020111001,[.raw 2 0x1f7f57d 6 0x13402013302]⟩,⟨2,3585,0x110101000112,[.raw 2 0x35ddfd7 8 0x12f020a04013402]⟩,⟨2,0x2c7c7,0x1001200111000,[.raw 2 0x1f7f57f 25 0x12e02053305320531052f0a240a22041f021b0215020d1415]⟩,⟨2,32647,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013502]⟩,⟨2,34654,0x1001100211000,[.raw 2 0x1f5fd7f 27 0x12e020535053305320531052f14230a22041f02190215020d0f17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1990.length) := [(7629,0,0),(15120,0,1),(15088,0,2),(15395,0,3),(15095,0,4),(15410,0,5),(15213,0,6),(14873,0,7),(14650,0,8),(14721,0,9),(14865,0,10),(14718,0,11),(15076,0,12),(7782,1,1),(15312,1,2),(15396,1,3),(15405,1,4),(14786,1,5),(14577,1,6),(14559,1,7),(14426,1,8),(14809,1,9),(14831,1,10),(15540,1,11),(15390,1,12),(25518,1,39),(0xab78b,1,47),(7595,2,2),(15204,2,3),(15239,2,4),(14910,2,5),(14819,2,6),(14813,2,7),(14674,2,8),(14899,2,9),(14923,2,10),(15282,2,11),(15227,2,12),(7814,3,3),(15274,3,4),(15369,3,5),(15130,3,6),(14664,3,7),(14234,3,8),(14520,3,9),(14723,3,10),(14892,3,11),(15294,3,12),(0x110862,3,13),(0xc0273,3,16),(0x4e29d5,3,35),(0x744442,3,36),(0x1b2b0f,3,43),(0x125f0e,3,44),(7696,4,4),(14747,4,5),(14522,4,6),(14617,4,7),(14607,4,8),(14953,4,9),(14894,4,10),(15527,4,11),(15406,4,12),(7957,5,5),(15905,5,6),(15256,5,7),(14793,5,8),(14581,5,9),(14913,5,10),(14018,5,11),(14774,5,12),(8020,6,6),(15472,6,7),(15204,6,8),(14769,6,9),(15078,6,10),(13915,6,11),(14555,6,12),(7773,7,7),(15678,7,8),(15238,7,9),(15236,7,10),(14557,7,11),(14612,7,12),(8071,8,8),(15656,8,9),(15433,8,10),(14969,8,11),(14585,8,12),(7767,9,9),(15258,9,10),(15364,9,11),(14951,9,12),(7599,10,10),(15023,10,11),(14871,10,12),(0xde956,10,46),(0x7c712,10,47),(0xf8748,10,53),(8152,11,11),(15478,11,12),(7701,12,12),(0x5892f,12,29),(0x3768d,13,14),(0x1f84c,13,22),(0x25b41,13,44),(0x2b844,13,45),(0x705fe,13,46),(48448,13,47),(0x51826,13,48),(0x95f26,13,50),(0xf5df3,13,53),(6707,14,29),(0x1d49f,14,43),(0x41465,14,44),(0x211f6,14,45),(0x241c8,14,53),(0x47bb3,15,46),(0x234e2,16,48),(0x6cb0c,18,49),(42825,20,46),(70676,21,51),(0x55867,22,36),(0x40681,22,49),(0x1f07f,22,50),(41140,23,49),(0x22ac6,23,51),(0x29f98,24,35),(0xbf7f4,24,45),(0x7372f,24,52),(62531,25,25),(0x759cd,25,45),(0x449d2,26,45),(44439,26,49),(0x8782d,27,49),(21370,28,49),(0x3e893,29,47),(0x4b928,29,49),(0x6c6f9,29,50),(0x10fe5a,31,36),(29484,31,45),(0x6a78f,31,52),(15298,32,46),(71956,33,45),(18859,33,53),(906,34,39),(0x1c2594,34,46),(0xaeb6f,34,47),(0x10d067,34,49),(0x208b1d,36,47),(35645,39,51),(14875,40,46),(0x43c4a,44,44),(0x2c42e,44,45),(0x19ee02,44,48),(0x1328f3,44,50),(0x9af62,44,53),(0x13b7fc,45,46),(0x7bb83,45,47),(0xac746,45,50),(0x4c0f5,46,46),(0xd1980,46,53),(0x103d62,47,49),(0x37ce5,47,51),(0x903c8,48,52),(0xcd952,48,53),(0xbc211,50,53),(0x41b4c,51,52),(0x14ded2,51,53),(0x17196e,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(287,![2,-25,-13,-9,-23,27,37,25,21,0,7,-40,-22]),(10217,![2,-3,1,-2,3,-2,1,-4,0,-1,4,-2,2]),(345,![20,13,7,33,6,29,16,-14,-40,-30,-15,-22,7])]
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
theorem conclusion : AffineWireTree.Solves t1990 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1990

namespace W113Vega13.C00.N1991
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1991
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1991.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3c01f,0x1001010111002,[.raw 2 0x1f7757f 8 0x13402012f020a04]⟩,⟨2,0x20b26,0x1001200111000,[.raw 2 0x1f7f57f 25 0x12e02053305320531052f0a240a22041f021b0215020d1415]⟩,⟨2,0x1a03f,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,0x18df6,0x110101021001,[.raw 2 0x35ddf7d 8 0x132020131020104]⟩,⟨2,78362,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13502012b020a04]⟩,⟨2,51727,0x1001100211000,[.raw 2 0x1f5fd7f 25 0x12e020a330a320531052f1e231422041f02190215020e1415]⟩,⟨2,0x425b8,0x100100121100,[.raw 2 0x37df75f 8 0x12b020135020a04]⟩,⟨2,9957,0x110100121100,[.raw 2 0x35df75f 8 0x12b020a04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1991.length) := [(19493,0,0),(39488,0,1),(40100,0,2),(39473,0,3),(39100,0,4),(39306,0,5),(39493,0,6),(39181,0,7),(40178,0,8),(38749,0,9),(39169,0,10),(39388,0,11),(39189,0,12),(19576,1,1),(39640,1,2),(39003,1,3),(39714,1,4),(39157,1,5),(39223,1,6),(38715,1,7),(39387,1,8),(39359,1,9),(39913,1,10),(39768,1,11),(39575,1,12),(0x71403,1,47),(19278,2,2),(39341,2,3),(39846,2,4),(39280,2,5),(39083,2,6),(39921,2,7),(38232,2,8),(40591,2,9),(39431,2,10),(39688,2,11),(39723,2,12),(19535,3,3),(39793,3,4),(39381,3,5),(39256,3,6),(38788,3,7),(39204,3,8),(39497,3,9),(40112,3,10),(39597,3,11),(0x301246,3,12),(0xfad6c,3,16),(0xb1338,3,35),(0x42bc05,3,36),(0x2bc64,3,49),(19714,4,4),(39161,4,5),(39463,4,6),(39029,4,7),(39634,4,8),(38772,4,9),(39205,4,10),(39518,4,11),(39615,4,12),(0x24bd56,4,46),(19930,5,5),(39835,5,6),(39571,5,7),(39814,5,8),(39179,5,9),(39598,5,10),(39010,5,11),(39137,5,12),(19978,6,6),(39204,6,7),(39396,6,8),(39025,6,9),(39982,6,10),(38941,6,11),(39432,6,12),(0x18b5d2,6,34),(0x55331,6,43),(19684,7,7),(40357,7,8),(39604,7,9),(39578,7,10),(39483,7,11),(38922,7,12),(19165,8,8),(40658,8,9),(39592,8,10),(39141,8,11),(39401,8,12),(19573,9,9),(38580,9,10),(39664,9,11),(38860,9,12),(0x3496a,9,13),(0x1b5ef8,9,36),(0x2025be,9,49),(19483,10,10),(38977,10,11),(39428,10,12),(93158,10,40),(0xbc5ae,10,46),(0x52fca,10,47),(19901,11,11),(39657,11,12),(0x452a8,11,22),(0x57ae4,11,48),(0x26357,11,49),(19898,12,12),(0x20f72,13,14),(70602,13,22),(0x2e25c,13,46),(0x391c6,13,50),(0x2700a,13,53),(0x7f113,14,43),(22846,14,50),(53234,14,51),(0x242b1,15,46),(0x37eb7,16,53),(0x4a5bb,20,35),(108,20,40),(89158,20,46),(0x1b4bc,21,34),(6086,21,43),(0x1403fc,22,35),(0xddaa7,22,36),(2497,22,40),(56425,22,45),(0x42921,22,46),(0x4fa8c,22,49),(0xe7d09,24,35),(25810,25,46),(0x44982,25,53),(2693,29,40),(0x38280,29,45),(0x45d9e,29,47),(44924,30,46),(0x8e48e,31,36),(0xd8fde,32,35),(91488,32,43),(2228,34,39),(0x41b00,34,49),(0xc6eb7,34,53),(0x16cb79,35,48),(0x43c8c,35,50),(0x31e0bf,35,53),(23173,36,39),(0x65067,36,45),(48858,39,49),(1647,39,51),(20884,39,53),(29043,40,53),(53461,41,46),(27654,42,51),(0xe9bd5,43,44),(0x575fb,43,49),(0xd590d,43,50),(0x70fc1,44,47),(0xa3558,44,50),(0x40f85,45,45),(0x89b2b,45,46),(0xd90da,45,50),(0x24571c,46,48),(0xb1cf1,46,49),(0x26628f,47,49),(0x2203d,47,53),(0x2bbb6,49,52),(81670,50,50),(73864,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(393,![4,-23,-20,-18,-26,40,28,32,29,6,9,-38,-38]),(926,![2,-32,8,-38,8,-1,-11,-31,8,10,40,11,1]),(167,![0,5,-18,13,12,12,34,-25,-12,-40,26,-19,17]),(39227,![1,4,-2,-3,-2,-2,1,-2,3,2,-1,-2,2]),(784,![23,3,-34,-5,14,5,-2,15,-40,32,11,-2,9])]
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
theorem conclusion : AffineWireTree.Solves t1991 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1991

namespace W113Vega13.C00.N1996
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1996
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1996.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x81760faeb4075e43506,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13502012a01290128012701261421461f141a01af11]⟩,⟨2,0x25d2dbfcde3d9c6f638,0x110101001210,[.raw 2 0x35ddf77 10 0x1340203040131020004]⟩,⟨2,0x6ac6917ff8b84ed9f2,0x1001210110001,[.raw 2 0x1f775fd 12 0x13502070200060134020304]⟩,⟨2,0x428783ce553b48bde08,0x1001100210000,[.raw 2 0x1f5fdff 23 0x13502012a022802982314212e1f141e141a0a0e01a511]⟩,⟨2,0x43ec50589d845687d9c,0x100121100,[.raw 2 0x3fdf75f 24 0x13802030402290128012701261421141a0a0e3c0d01af11]⟩,⟨2,0xb6b327844bb43682ae,0x1001200110001,[.raw 2 0x1f7f5fd 10 0x1350200040133020304]⟩,⟨2,0x10794a80c6d8aa318a0,0x1001010110201,[.raw 2 0x1f775fd 10 0x1310200040134020304]⟩,⟨2,0x1271fb146c30c7e1bac,0x110101020001,[.raw 2 0x35ddffd 8 0x137020130020104]⟩,⟨2,0xe5e617a351f24b5cb4,0x110101021001,[.raw 2 0x35ddf7d 8 0x132020131020104]⟩,⟨2,0x3b8a57c81ed0fce1bd2,0x200110100,[.raw 2 0x3fff5df 23 0x13802192f322e012801271a1f0a16061406121a0d4113]⟩,⟨2,0x7a734539c78dd8a042,0x1001010120110,[.raw 2 0x1f777d7 8 0x131020104013202]⟩,⟨2,0x3702b184701a7ef3c,0x1001010121110,[.raw 2 0x1f77757 8 0x130020104013702]⟩,⟨2,0x938fd8a361863f0dd6,0x1111011020011,[.raw 2 0x1575ff5 24 0x2290128012701261421141a0a0e3c0d01af110138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1996.length) := [(0x17a36d6949f106300c0,3,41),(0x53a4d0d662dad1347c,7,40),(0x3fd92047fa5299b42a,11,40),(0xd436dabe24421e2e30,13,18),(0x24ee33ffd4217cc9eec,13,25),(0x12ca63ceddae0f3dc48,13,26),(0xb3244192a5529f00c6,13,39),(0x8aa0cb970d1ac832d6,13,40),(0xaf5f522aa546bbc958,13,41),(0x1271fb146c30c7e1bac,14,22),(0x429b3d88b9207bf9a8,15,31),(0xd7a7881c92d918f714,16,33),(0x108b09ba897da135fe,16,39),(0x455ae76aa31594c78,16,41),(0xa68419d5ced135f024,16,45),(0x28686150b9b56b74384,17,34),(0x3e8764fa299cf0b92f4,18,35),(0x814e04358577be40b4,19,25),(0x9408620faca9bd32b14,19,35),(0x2e1cf3b30e79f3b452e,19,46),(0xb8a703ff24a76ff1a9c,20,35),(0x75c62ea39ca9e0a282,22,40),(0x14d0833ab9da26be048,23,54),(0x4782fec4d879913ad06,23,56),(0x47971ca5804e6b293d0,25,26),(0x169baeecf7c2cfa1554,25,29),(0x9984849dcdeabf72c0,25,33),(0x526129877951b6d832,25,39),(0x2c490d4c3d7dc38956,25,41),(0x1e8b05f2cf3eb04686f0,26,34),(0x61c0aa6dbb3af5872f0,26,43),(0x187d743ec182c4ecda,27,40),(0x7d8ee11001da0023e4,29,55),(0xd30382482a10e73d7d4,30,31),(0x78584fbe073bdf2c5a0,30,51),(0x4e0b09a9272c5a7dc30,30,55),(0xc7d1b89a2b6173ecf8,31,32),(0x10b5869dd6c8d55aa0,31,38),(0x67db64f282e0ac6950,31,40),(0xad649a1a4f80994a364,31,56),(0x65e19b557707080f65e,32,46),(0x6c2ffa2fe7328e62070,32,50),(0x16a86e323feabf039bf4,33,35),(0x175a64a7a7b63ba71e,33,50),(0x71b6c3f097bfcfcc02,33,56),(0x1682f468727bc3bd608,34,38),(0xef17d31d4769a43316,34,41),(0x3ec96b1a904bb8ad44,34,42),(0x3086f2ea90313707b9c,35,38),(0x2a845258fe1f8aaa9f4,35,39),(0x6330a2980c11cc2162,35,41),(0x1bd18e9eb7bf0e47e60,35,42),(0x23220d13b60515ff47a,38,46),(0xbcbaf82359bc453545,38,47),(0x10b7ffac40d14b1cdf,38,53),(0x11587fba139ad73e25,38,54),(0x2a91936c30ca72b652,38,56),(0x4be919b18ad4a4c26,39,39),(0x48c5617e40a1228eb1,39,45),(0x890cdec9acabfa9ba5,39,49),(0x153ed568edc83b7ab06,39,53),(0x94136a33d8c1b68971,39,56),(0x3ad9a849d228e579,40,40),(0x7f3fa92850b1d165cc,40,48),(0x1d91d414be8aae92a1,41,43),(0x487562ba9ef69925b2,41,46),(0x1d0596655dae4aaa478,41,50),(0xf9749ac6df17462677,41,56),(0x568b334a9ecd186c69,42,53),(0xe71f350585fd8f6258,42,56),(0x1a04a4096850b06d85a,45,45)]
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
theorem conclusion : AffineWireTree.Solves t1996 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1996

namespace W113Vega13.C00.N1997
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1997
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1997.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x414b3d489cd7b064,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13502012a01290128012701261421461f141a01af11]⟩,⟨2,0x334ba53638ff4a0,0x1001210110001,[.raw 2 0x1f775fd 12 0x13502070200060134020304]⟩,⟨2,0xc0ff1c3bcbc0ee8,0x1001210111001,[.raw 2 0x1f7757d 12 0x13801360135020008013402]⟩,⟨2,0x2793247b322fbbec,0x1001100210000,[.raw 2 0x1f5fdff 23 0x13502012a022802982314212e1f141e141a0a0e01a511]⟩,⟨2,0x1dabafcf34ddaea6,0x110101020001,[.raw 2 0x35ddffd 8 0x137020130020104]⟩,⟨2,0x115bac2e3b1bcf42,0x110101021001,[.raw 2 0x35ddf7d 8 0x132020131020104]⟩,⟨2,0x13abe2cb6b7564d4,0x110101001210,[.raw 2 0x35ddf77 10 0x1340203040131020004]⟩,⟨2,0x613d807e63adc54,0x1001010120110,[.raw 2 0x1f777d7 8 0x131020104013202]⟩,⟨2,0x1b5c3bbe10cabad0,0x110211100,[.raw 2 0x3fd7d5f 33 0x1360202e83801cd3702b63501ff34692f012a0682236616281314120a0e03cc17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1997.length) := [(0xa018755474b673c,3,41),(0x1247e24fa1723ddc,12,22),(0xb1c30e414199b78,13,14),(0x29d37771fa3f48c4,13,18),(0x160157ddef2fc88,13,19),(0x70f265d54b72454,13,25),(0x2de0e331625f1a88,13,26),(0x1d62695549c781a,13,39),(0x1e3d4758d76a8d0,13,42),(0x1d64a1762de616d2,13,47),(0x271b68a302afca8,14,14),(0x8b3e1dc92a39c80,14,22),(0x17a139d98c7fab04,14,44),(0x4e47661afb91bec,14,49),(0x6c936adac56029c,15,56),(0x3704e3f971c6db0,16,32),(0x1d6c55107206f98,16,43),(0x1e84d00322b40616,16,45),(0x375d47760a76b784,16,50),(0xe42a48c9e0d7d0,16,51),(0x7385fb9af5ffc,16,52),(0x13fae79737ee2bd0,16,54),(0x70995e78ae145de,16,55),(0x177dc1d8f50073d0,17,43),(0x19548729fc20e368,17,53),(0x3594f5fccb65ad14,20,55),(0x236fa70b3be9aae,22,44),(0x177dc1d8f50073d0,22,47),(0x17d2edbce6914490,22,55),(0xab20f49b26f5f0a,22,56),(0x28b090381da2300,23,35),(0x16e2924501d636bc0,24,35),(0xc58bc7935b36f094,24,53),(0x201d1554a04f1586,25,54),(0x945d0932f60424f4,26,35),(0x8559c52653fc7088,26,43),(0x10619245e5e0d6a0,26,46),(0x168c5dc222cba3c4,26,47),(0x1131873df38e2470,29,36),(0x1cae0ab21b93967e,29,45),(0x3ba4b5640aa755fe,29,55),(0x192a836af6a7be8,30,31),(0x63451eb700e8f4d0,30,52),(0x5640bcf08569c0e8,31,35),(0xfa32f329c202e1aa,31,54),(0x18ee1c2ef6a48420,31,55),(0x2526d997b7cf8f40,32,46),(0x52eb424fddda45f0,32,50),(0x1260e40a1bb1202dc,33,35),(0xb5d6b0be3af450c,33,45),(0x2e45ae9fb65cf6c,33,46),(0x21ea1504ddf5e6c0,33,53),(0x20944b95741de20,34,38),(0x32e974e0ee6bf50,35,38),(0x7246b87044630ce,35,39),(0x14a118f7274928d6,35,40),(0xe0f77536ebe1fc4,35,41),(0x23b7c0da80674c58,35,42),(0x4795483f01c6da8,38,53),(0x37b931fbc35f546,38,56),(0x3774f17697acb1a,39,43),(0x4176ca722d45818,39,52),(0x5c14605765fcb3d,39,54),(0x3da06287f5c3808,40,52),(0x173b6281b9a08ad,40,54),(0x117487fd513f532,41,52),(0x4ac9de155dfc66,41,54),(0x13bb3fcf3da16d08,43,45),(0x157de90d7071ad8c,44,44),(0x498ed4a91d116fc,44,46),(0x17ca5fb2b95a390a,44,47),(0x5b6e5a8c82926543,45,45),(0x2b981219b8b0cb7c,45,47),(0x144e11742a138d6b,45,52),(0x59ce849abd76e756,46,49),(0x3f961e37b820c018,47,49),(0xefc54c12e5a424b0,47,52),(0xb4c81b25bf547b94,47,54),(0x44cc1c2c96c83378,50,52),(0x4d123a2be94da3b5,50,55),(0x540f273263c6360b,52,55),(0x54b6e6712aacb6c8,54,56),(0xbc1053438f5ecb38,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1997 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1997

namespace W113Vega13.C00.N2000
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2000
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2000.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2f0a71a71355a856dfc,0x1001010120110,[.raw 2 0x1f777d7 29 0x5380f370a360f341431052d0a22041d061a02190210060d2819013202]⟩,⟨2,0x1ddb7e2bfd48dfb30ec,0x1001010110201,[.raw 2 0x1f775fd 12 0x13102000401370134013206]⟩,⟨2,0x14c2c90396a1d118f1c,0x1001010110200,[.raw 2 0x1f775ff 19 0x131020537053423321e2f01270a210c163c0f]⟩,⟨2,0x43ee5ed9226d350cf1a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x311d8ea935f47634a7c,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13502012a01290128012701261421461f141a01af11]⟩,⟨2,0x240a308c8e20eab9e4,0x110101010201,[.raw 2 0x35dddfd 27 0xa38053419320f31052f0a23021f021d021b0216020e1417013702]⟩,⟨2,0x8d3b02b788a41c5f48,0x110101021001,[.raw 2 0x35ddf7d 29 0x1320205380f370a360f341431052d0a22041d061a02190210060d2819]⟩,⟨2,0x1c3fb85bd16a65cf394,0x2110101010001,[.raw 2 0x35dddfd 25 0xa3905380a3505341432052f0a230216020e060d0f15013702]⟩,⟨2,0x4bee6d7bb3d58bda2e,0x110201000110,[.raw 2 0x35fdfd7 10 0x13402012e0207020006]⟩,⟨2,0xbc122e5952a259d8,0x1001010101210,[.raw 2 0x1f77777 27 0x137020a38053419320f31052f0a23021f021d021b0216020e1417]⟩,⟨2,0x18e71c490c84394facc,0x1001100210000,[.raw 2 0x1f5fdff 23 0x13502012a022802982314212e1f141e141a0a0e01a511]⟩,⟨2,0x645aca7a487adcdc16,0x110101010200,[.raw 2 0x35dddff 12 0x13401320131060137020004]⟩,⟨2,0x2fe92c2bcc14937433a,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13902012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x78908e231c4931656c,0x110101001210,[.raw 2 0x35ddf77 12 0x13701340132060131020004]⟩,⟨2,0x1396247a5b82e6c0d2,0x100101210001,[.raw 2 0x37dddfd 16 0x1350132012f022302070a0137020a04]⟩,⟨2,0x450e7da5fd18f68d26,0x111001210011,[.raw 2 0x357ddf5 27 0x12a02b62314200a1e481d0a1c141a0a160a13140d01cd15013902]⟩,⟨2,0x55a43e4bbeae400074,0x2001010101110,[.raw 2 0x3f77757 25 0x137020a3905380a3505341432052f0a230216020e060d0f15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2000.length) := [(0x17a50639dd997a7a74,9,40),(0x281a01e8bab0c7f23b4,13,14),(0x2104c9e3b1183ee8c58,13,17),(0x208bf5d719a1d6e898,13,22),(0x247757acc4cece8e588,13,32),(0x122d532bcd69def36dc,13,35),(0x53dc18e7613388c2b08,13,48),(0x4a170d35cd4d48b00fc,13,55),(0x97dcdaf767ab17b45c,14,15),(0xfddbde480201cfee60,14,22),(0x22f31bfea7dc30e3e6,14,40),(0x29ae8a39e627f09ca6,14,41),(0x17e276441824e2e1554,14,56),(0x2f75046d506577685cc,15,35),(0x17ba8236a832bbb42e6,15,47),(0x1a69fd3f0c6c96159a8,15,50),(0x1d847285500091e6796,15,57),(0x91049a350003bdb90c,16,22),(0x3765a005471d9237ddc,16,48),(0x1316b59ff2c0a2a1584,17,50),(0x49d600ea3435a61df7c,19,48),(0x1661584c60cae445bf6,19,49),(0x7efeb4170e8c4da5d8,21,57),(0x272c48f4b705cd81a4,22,22),(0x223943cc0644c1e890,22,34),(0x2f214ca71c53a46dc6,22,40),(0x2972f5d0f6796e7c5a6,23,49),(0x167251173c643b57f694,24,35),(0x19e07d29714daa5c40e,24,43),(0x2a174f25978d916458e,24,53),(0x2998ca27ae4b1874138,24,54),(0xeccaa50e8f95e54e6e4,26,35),(0x2d4f097a874a88c04a4,26,43),(0x4b5b3b1ee3900e47978,26,48),(0x633c715fef60b277542,26,49),(0x411926df9b29e87a978,27,35),(0x7323b40f58b9068f8aa,27,54),(0x433ba4fdc57944a1050,28,29),(0x1f90622596f761cd632,28,53),(0x38d2847f2c2db7e97a8,29,29),(0x539351e9c1c1a4c2278,29,53),(0x7d568acaf207b0dca4,30,31),(0x33a9bdcd40fd0ae050a,30,52),(0x1f89ed2f41a86fbcbb4,31,31),(0x15ff94fc8b200e5a2c,31,32),(0x1fff688fade69278828,32,47),(0xbf5219f77cd9fb6aea8,32,50),(0x1224eeab812c4fd78de,32,52),(0x1fcd2b0e51d87a6e8140,33,35),(0x471c86b3320c19795c8,33,47),(0x493c7968bd05b9d06e,33,52),(0x89a5a5cdf176aa64554,33,56),(0x202e7853d0818a6c8fc,35,38),(0x13ccf753f175cb97bf8,35,39),(0x24d82f724f191121930,35,40),(0x14334895ed68feb7798,35,41),(0x25be082a7ac51dbaa8a,35,42),(0x2989db13fe432c94b0,38,50),(0x12cc8193bade872692a,38,53),(0x1131d17ed2a47ed06b9,38,57),(0xe21f674c6b21f68096,39,52),(0xb549619b003cd79af5,39,54),(0x9c067bd144f862ff,40,40),(0x164f1a6c72a710bcde8,40,50),(0xa9d9962be3810cbe3f,41,47),(0x38ffd795c711b7a3d5,41,48),(0x881c27ff5ca7dfaa,41,55),(0x85670abd4fc1ebfc38,42,49),(0x839d08c3cbeecbfc03,42,50),(0x37a26e783df801954f,42,52),(0x50045c7e23b979b993f,46,46),(0x112b52d7a9c88cfbbe8,47,54),(0x112b52d7a9c88cfbbe8,47,56)]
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
theorem conclusion : AffineWireTree.Solves t2000 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2000

namespace W113Vega13.C00.N2001
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2001
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2001.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x7caff5140ee3a94f4670,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020139020704]⟩,⟨2,0x171d1050ba11dbe2a4cee,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13502012a01290128012701261421461f141a01af11]⟩,⟨2,0x36ebdb539ae5b4d65b88,0x1001210110001,[.raw 2 0x1f775fd 14 0x135020702000601370134013206]⟩,⟨2,0x43cfc8e76bbf7a7a3942,0x110121100,[.raw 2 0x3fd775f 8 0x136020139020c04]⟩,⟨2,0x369c8cb3efbc286e3a24,0x110101021001,[.raw 2 0x35ddf7d 29 0x1320205380f370a360f341431052d0a22041d061a02190210060d2819]⟩,⟨2,0xa7715da12e80ed72939a,0x110101010021,[.raw 2 0x35dddfd 8 0x139022404013702]⟩,⟨2,0xbdd3375eb643f2fdd9b4,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013702]⟩,⟨2,0x1d4eb0a3bffd89b823626,0x110111200,[.raw 2 0x3fd757f 23 0x13602053905340532052f0a2e052c0a230216080e0f13]⟩,⟨2,0x7e767e1c0e9d0ac00860,0x1001010110201,[.raw 2 0x1f775fd 12 0x13102000401370134013206]⟩,⟨2,0x85a696564267c5e10130,0x111001020011,[.raw 2 0x357dff5 8 0x139020136020c04]⟩,⟨2,0x1fe008dfeb5182dbed692,0x1001100210000,[.raw 2 0x1f5fdff 23 0x13502012a022802982314212e1f141e141a0a0e01a511]⟩,⟨2,0x321154bd0f8953b3bd34,0x110201000110,[.raw 2 0x35fdfd7 10 0x13402012e0207020006]⟩,⟨2,0x6cf8ccbe010371d0a834,0x110101000210,[.raw 2 0x35ddff7 8 0x134020130020004]⟩,⟨2,0x8e2a64af88c5183971f4,0x110101001210,[.raw 2 0x35ddf77 12 0x13701340132060131020004]⟩,⟨2,0x5286c4fee377a44ce8f6,0x1001010120110,[.raw 2 0x1f777d7 29 0x5380f370a360f341431052d0a22041d061a02190210060d2819013202]⟩,⟨2,0x8d4d9f9380bdfc5defaa,0x1000110101120,[.raw 2 0x1fd775f 8 0x137022404013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2001.length) := [(0x2f654d9aa6d59f21d304,13,13),(0x8465f3ba1becb7a1e778,13,18),(0xd36e037fd0552684c8b0,13,25),(0x67bf5a7cf58927c6f41bc,13,35),(0x128895084ebb0bb2a6982,13,47),(0x2f7d2817e8c856978f8e6,13,55),(0x5d1e4e72a2c046645754,14,14),(0xdc25f0122e97cbbce238,14,22),(0x1fe0771119a07ab947b4,14,40),(0x8e214e6f19d1eb630fa,15,40),(0x556ce5988e2fda6b8da6,15,43),(0x16076caddcdebc07666fa,15,47),(0x159ee41c97f38f9fe1978,16,35),(0x7fe9f9822798d163a0a,16,38),(0x2b6e4fb5de99f72711a4,16,45),(0x18413f51f280026762e14,16,48),(0xe88d8cc3904667aea434,18,56),(0x248b857d3d3ed25fb7a6,19,50),(0x4ec109bc9aea5f0c6af10,20,35),(0xd6fa390978e60f4576da,20,53),(0x17dbb59f5b94d5ce37956,21,47),(0x7de29000ef7de78a084a,21,53),(0x98b1572f16ebbec163bc,22,22),(0xea1626157a108bda744,22,40),(0x3aa5d002ec1199b8584a,22,56),(0x29e7c3dc2ede9429e7474,23,35),(0x38285680a2ce3dfe7b4a,23,43),(0x18b9099dabcde5868da96,23,54),(0x48d637503095db5ce78fc,24,35),(0x3b39a4f28eeaafea29c0,24,43),(0x10810e25b62203bb661dc,24,53),(0xfa80f0b83e939740372c,25,29),(0xa7dfba0921bbc190fb354,26,35),(0x5bea85b7906f2bb1140d6,26,43),(0xbedcff97ab6cb2d76948,26,46),(0x340a452efeedee012a88,26,53),(0x1423035bf60449ee2d5c8,26,56),(0x1a55edddab3fe280e51c6,27,54),(0x1dae72cf9d807d71e494c,28,50),(0x6e7f89d17878b44c6dd4,29,47),(0x63a45e8190f90e70ca62,29,52),(0x2b95aba5422de86e4079e,29,53),(0x12ea14829ec6398b56bb8,30,31),(0x24a6cb5aa7d5d79f0bd2a,30,52),(0x1181517e599cabd647876,30,54),(0x12fedb4f9e25386ac91c,31,40),(0x6cafdea7dd3cf7cf2cb6c,32,36),(0x2c331a78d9458014a4e2a,32,47),(0x3a7d8968ee5b7fbfad9c0,32,50),(0x1163089627119d68270d2,32,53),(0x6be9ab1c8caeed96a693c,33,35),(0x1e94ca55b4395c6c9a0c2,33,50),(0xefc051ff62bdc0cd7956,35,38),(0x113e8972b304d51019c5e,35,39),(0x52975ef4433aea542e44,35,40),(0xd827a4d5c90e2089ad54,35,41),(0xb54e3536b8f8ed937928,35,42),(0x71b3231dcc3b0ad93592,38,46),(0x33da343d608b238dcf3c,38,53),(0x760763cec8a886420674,39,52),(0x87d8c321dca01529757,39,55),(0x8a23d8c720fb49e593,40,40),(0x581e87bae3666a06878c,40,48),(0x3c1eed4b4d54b3cc3ec,40,54),(0x22d6ea947fc8f826336a,41,47),(0x9f8064848361f0c433ce,41,50),(0x5b2cfbeb5efffb450be,41,52),(0x47cb5e6657a2977dafa,41,53),(0x10aa73f763778727e6d2,42,50),(0xcbea3098a030baf2f7,42,52),(0x2368618ae00ce2d0fe34,45,45),(0x2c7f61cd16dd83e6cbd70,45,46),(0x20bc525d79e3ad055c804,47,49),(0x1a1649eb86a75e61f0011,47,56),(0x1f087c6b2225367895c5e,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2001 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2001

namespace W113Vega13.C00.N2002
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2002
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2002.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1be442bd52494a48bbf52,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c020a380536053405320a31052f0a23021d021b0216040e1417]⟩,⟨2,0x5a5f618d2bc295fe485f0,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c0205380a360a23041d020e040d0f0d]⟩,⟨2,0xe45e9b785dac05acd63e,0x1001210111001,[.raw 2 0x1f7757d 10 0x12e0207020006013402]⟩,⟨2,0x23f31b8233db7459938a,0x1001210111000,[.raw 2 0x1f7757f 27 0x12e0207040f340f3205310f2f0a240a22021d04160215020e1e15]⟩,⟨2,0x1cc7e757ed9da47e2d59c,0x1000120110100,[.raw 2 0x1fdf5df 8 0x131022404013802]⟩,⟨2,0x181c718144d4bba990768,0x1002100111000,[.raw 2 0x1fdf57f 27 0x12e020a380536053405320a31052f0a23021d021b0216040e1417]⟩,⟨2,0x4ce154791c90fb16047d0,0x110201000110,[.raw 2 0x35fdfd7 10 0x13402012e0207020006]⟩,⟨2,0x1f15b91e82e2dd55e1164,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13502012a01290128012701261421461f141a01af11]⟩,⟨2,0x12003eb245ad096cfe086,0x1001010110201,[.raw 2 0x1f775fd 12 0x13102000401380134012c06]⟩,⟨2,0xe069246c6b78dbd71aaa,0x1001010111201,[.raw 2 0x1f7757d 8 0x130020004013402]⟩,⟨2,0x186243c909140ba28ea60,0x110101021001,[.raw 2 0x35ddf7d 29 0x132020a370a36053514341431052d0a22021d081a02190210060d2819]⟩,⟨2,0x30cd46386b41a515ff3fa,0x110201011001,[.raw 2 0x35fdd7d 23 0x1320205370a350533052f021b02190218021602100f13]⟩,⟨2,0x1e1a832de3d3411fcdb26,0x112101010001,[.raw 2 0x35dddfd 27 0xa38143505341e320f31052f0a23021d041b0216020e1917013702]⟩,⟨2,0xba2ec8ed8d79867f3d0c,0x110101210000,[.raw 2 0x35dddff 14 0x135013301320223080137020004]⟩,⟨2,0x249f0c5fefef7015ea1ac,0x1001100210000,[.raw 2 0x1f5fdff 23 0x13502012a022802982314212e1f141e141a0a0e01a511]⟩,⟨2,0x12eaccbbd888ecb296c4,0x1001010102110,[.raw 2 0x1f777d7 6 0x13702013202]⟩,⟨2,0x297c7aeb0553b0a07534,0x101201010001,[.raw 2 0x377ddfd 18 0x138013501320131012f0a01370224020a06]⟩,⟨2,0x10a8fb5a20eec21869d4a,0x102101010001,[.raw 2 0x37dddfd 16 0x138013501320131012f0a0137020a04]⟩,⟨2,0x1563d89b282896fe9a916,0x110211100,[.raw 2 0x3fd7d5f 36 0x136025a3801cd35283401a532018c2f642d032802ca23041d381628103c0e060d01d71b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2002.length) := [(0x92e57bc0a5bcd7e87f58,13,13),(0x5026dbeeb424436b74d60,13,16),(0x785f5cbb9a9a718fe5ff8,13,18),(0x52e45b31261d5c4217ea8,13,25),(0x1d6b770c44c41cf2c3bb20,13,35),(0x54f6586b3817c2571d948,14,14),(0x4176e8863163bfb2bfcc4,14,22),(0x4c652aca67626c1c8900,14,40),(0x4df1cba0d5d09165398b6,15,44),(0x2070575e0bf760c171b0e,15,47),(0x71eedb440dc0ba9a80ea0,16,32),(0x40fae53764266a3314eb2,16,45),(0x174c87e4eb65decd5a4c4,16,48),(0xb30a0e912f6504240f464,17,35),(0x81cf3a8b184ba2122ad4e,17,44),(0x32dc916498b269b89f764,18,43),(0xa7e0ce86363f3ce24f110,18,49),(0x1af53c89b744d43d94028,19,35),(0x190c695bb9cfceb1381cd0,20,35),(0x59edbd55ec6c6ec23a96e,21,53),(0xcf9bc8c04c959e6fa46c,22,22),(0x2d88cd64c9cf1c528cca,22,38),(0xd5e5fd2d6e60a3f9ec,22,39),(0x803d51146427214689a6,22,40),(0x2354bde3248736a6dd8f0,23,34),(0x13c0be54a7c9d915653474,23,35),(0x73fe90b96ebe2c9c41912,23,54),(0x2428f8434e09233322584,24,53),(0x3d1a7d7d83f0bd16443a0,26,35),(0xd1583e27a0563f5eb64a8,26,43),(0x1e4278d40d5393fd0f6aa,26,44),(0x3a2be407461f421b131be,26,53),(0x4b77e409d98c231a3f030,27,36),(0x5abe0e99c4919d088fb44,27,47),(0xf5e569f2fa370c034e1aa,27,53),(0x5473fe55600729f59e320,27,54),(0xb0eda0210f6e24876e918,28,50),(0x39a28aca8a6a67ba7c5b8,28,53),(0x367de664eec0b14bead34,29,36),(0x4781834f5fb165cb0cd18,29,47),(0xfec02f640e242552d85c,29,53),(0x31d9fd33b1c17504794ea,31,51),(0x127706d53da9358c0a4b6,32,46),(0xb7cc3671497fdc492f4c0,32,47),(0x784bd9f0ac087ed1e1b98,32,50),(0xdb7314b0a8b2f5504eba0,33,35),(0x16e793ae412e3ad64bda,34,38),(0x9fa496c754ecfb1c2c14,35,38),(0x486b342e24d628be207f4,35,42),(0x218d6c1d63ea0fc00f644,36,38),(0x992f5c2ed98451c9240,36,41),(0x2040aaf6327c15cf825b,38,47),(0x2cabf40d5271d9cbb971f,38,53),(0x15d768ee596c4e40bca2d,38,56),(0x18ef227b3ef1932c3aad,39,50),(0x196bb31d5c5ffb196a885,39,52),(0x1740dc1b674611e9566b5,39,54),(0x168faeb5558571994e35a,39,56),(0xc4159d1755fcc46e15d6,40,47),(0x251af3763ef929d7d4e3f,40,49),(0x1f8f8fd210ed89a2de00e,40,50),(0x185c1d037fb13c63bb7,40,54),(0x1062ae583b536f59eb863,40,56),(0xe22ca4e1fdf7ef090670,41,47),(0x1d25298f6986dc629476c,41,50),(0x1464488e964e78d90dddc,41,52),(0x1494b4e63796eae296e44,41,53),(0xe7ec5a84539bb564c2c6,41,54),(0x1d76f7ffd18ed13fd4380,41,56),(0x5d02f926655db98c8268,42,50),(0xb986943c53b1ddcda872,42,54),(0xce9d2a6668090dd0493e9,45,45),(0x8866e1440461bc4ad1c46,45,46)]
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
theorem conclusion : AffineWireTree.Solves t2002 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2002

namespace W113Vega13.C00.N2003
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2003.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x381c6ed4fd0172da,0x1001210110001,[.raw 2 0x1f775fd 12 0x13502070200060134020304]⟩,⟨2,0x140720a03b922a8a0,0x1001210111001,[.raw 2 0x1f7757d 10 0x12e0207020006013402]⟩,⟨2,0x2a417895ab5598a4c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b020136020704]⟩,⟨2,0x2af38dc59557d3b1c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c020136020704]⟩,⟨2,0x1dd710195f32769ec,0x110101021001,[.raw 2 0x35ddf7d 8 0x132020131020104]⟩,⟨2,0x10cfb3461215cdbc,0x1001200110001,[.raw 2 0x1f7f5fd 10 0x1350200040133020304]⟩,⟨2,0x88b883f829e907b0,0x110101000210,[.raw 2 0x35ddff7 8 0x134020130020004]⟩,⟨2,0x13a02c9659b62b26c,0x110201000110,[.raw 2 0x35fdfd7 10 0x13402012e0207020006]⟩,⟨2,0x303f4dd399e757280,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13502012a01290128012701261421461f141a01af11]⟩,⟨2,0x1489dcb9428857f14,0x110101001210,[.raw 2 0x35ddf77 10 0x1340203040131020004]⟩,⟨2,0xf0e9f521bc1bcd8,0x1001010120110,[.raw 2 0x1f777d7 8 0x131020104013202]⟩,⟨2,0x630d5532c4344410,0x1001100210000,[.raw 2 0x1f5fdff 23 0x13502012a022802982314212e1f141e141a0a0e01a511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2003.length) := [(0x128f25706b20e253d4,3,13),(0x351665d523911dca0,3,15),(0xdc64ee8017c2ecf88,7,24),(0xcd9e351c63a260874,7,25),(0x6986d3fe7d58e1a1c,7,26),(0xcac6c73ec53c3518,11,13),(0xc16027a3feadbaec,11,26),(0x1c0bb7c60656712a4,13,13),(0x1084c5d2878fe07ec,13,48),(0x40fff085ba48302d2,13,54),(0x339f5f9b2a6e03ef6,15,46),(0x2366df2d6dfb0f3ac,15,47),(0xc585ddbe396fe05c,16,35),(0xd756eed6903a2e54,16,43),(0xa74d231e89bdf960,16,48),(0x2d04e5df0f32f8a42,16,50),(0x1bba867a4d0b6a548,17,34),(0x261ad927463e3b18,21,34),(0x67e69ebdbe6a7f98,22,22),(0xcac6c73ec53c3518,22,35),(0x35d3d2ef991cc9a0,22,40),(0x103c08cda5c0a3efc,22,47),(0x13599dd896387a042,22,49),(0xdb803e5288a70394,23,34),(0x3e4feb92f105f8392,23,53),(0xa22dda3dc37e80bcc,24,34),(0x2838a887dd4fabdc,25,25),(0x10bae9e9742c98f0,25,36),(0x3d88ba8ec35275718,25,43),(0x39ece8dec679e0e88,25,51),(0x11c2428202013baad8,26,34),(0xaa73e58d189f1790,26,35),(0x17dd002d70b0b6a2,26,40),(0x1fd1e5e4fa71e8a44,26,43),(0x11559d32b2c13d4d2,26,47),(0x1e38ba9fafb1e6fc,27,35),(0x358952eb0d5b830,29,40),(0xcef979e1d623e1dc,29,43),(0x23ecb67cb99c74024,29,47),(0x27ca7cc61ae508d92,29,50),(0x39635d9c6f8711a48,29,53),(0x7f32e1f5a2953970,30,30),(0x7ddb7f24e43ff8554,30,50),(0x4ab95887abe903dc6,30,51),(0x62097277d8610406c,30,52),(0x621837eaf6c19adc,31,31),(0x44f6f670696355dec,31,32),(0x2175d3d2e85931e00,31,36),(0x2b8a6f062367f4bb8,31,50),(0x709457525a48be4f0,32,34),(0x358143932496b6cea,32,46),(0x2cb8aa083b9d20682,32,53),(0x129e35eb9b16a8e8cc,33,35),(0x6dc35efa75212dc50,33,53),(0x68a7ebc0441c64ce,33,54),(0xca972225c5f14bcc,34,38),(0x2e9ef7de87a4886,34,42),(0xafd6e310c65b0752a,34,49),(0x120483e2de4511a7e,35,39),(0x168b8bf509de8b7a6,35,41),(0x4485b1b046337340,35,42),(0xd285f7567748337a,38,46),(0x18cd15a539650597,38,53),(0x529e3ff81f92b844,39,43),(0x1a4ab39b37ac522,39,45),(0x69f163023d7e8a1f,39,49),(0x18e92c6503ec78ca4,40,49),(0xa8b44fc56e6dd47a,40,50),(0xc486f35d312a1186,41,50),(0x4be7faf3e5885c9b,42,53),(0x29dca2c62f57cd2e9,44,46),(0xe60a1049fd6536e4,44,54),(0x7c9a3913d37bd8222,45,45),(0xa091609635965cdb5,45,46),(0xfbb2f9e4cdcd22091,47,49),(0xec4013c9babded6bb,49,54),(0x773c0bcc3d6e69415,50,50)]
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
theorem conclusion : AffineWireTree.Solves t2003 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2003

namespace W113Vega13.C00.N2007
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2007
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2007.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x95ce92d11069c53366,0x110101020001,[.raw 2 0x35ddffd 8 0x138020130020104]⟩,⟨2,0x24341e3a95c81894ca,0x110101021001,[.raw 2 0x35ddf7d 8 0x132020131020104]⟩,⟨2,0x4e3cd2c5ea3e7d84a2,0x1001010111200,[.raw 2 0x1f7757f 17 0x130021e381e341e2f012a0a210c16550d]⟩,⟨2,0x379c2e1985163cdc6e,0x1001200111001,[.raw 2 0x1f7f57d 25 0x28380a370531282f552e01280a230a1a1416020d4b15013302]⟩,⟨2,0x1a8b3a18c06dbd3b6c,0x1001100211000,[.raw 2 0x1f5fd7f 34 0x12e0201963802933519337d317d2f012a042902ac2302ac22321e0a19321503a919]⟩,⟨2,0x612e9c65e4f7570a3e,0x100101211000,[.raw 2 0x37ddd7f 33 0x1370134012e02230801af3801af3403a93101af2f032a11291e21039a1606d211]⟩,⟨2,0xf16ea51c0a1dc289c,0x1001200111000,[.raw 2 0x1f7f57f 24 0x12e027d387d331931192f042a01293c1f281a0a16029313]⟩,⟨2,0x276c02f90b0dafeb34,0x1001010121100,[.raw 2 0x1f7775f 8 0x130020138020104]⟩,⟨2,0xb673bd004e93e0dde,0x110101001210,[.raw 2 0x35ddf77 29 0x1350134012e0628380a375031282f0a2e01280a230a1a1416020d4b15]⟩,⟨2,0x76395cc938464e3cac,0x110201000110,[.raw 2 0x35fdfd7 26 0x1340232387d371931322f7d2e042901280a1a1e18461601c815]⟩,⟨2,0x1220977c986225ea88,0x1001010120100,[.raw 2 0x1f777df 8 0x131020132020104]⟩,⟨2,0x6d066615b61386cf6,0x1001010121110,[.raw 2 0x1f77757 8 0x130020104013802]⟩,⟨2,0xb2c486360574bc35e,0x110211000110,[.raw 2 0x35f5fd7 25 0x1330228380a370531282f552e01280a230a1a1416020d4b15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2007.length) := [(0x46a7509c38131d435c,3,41),(0x6f16761045efa119e6,7,39),(0x115572c4ab87451e8a,7,40),(0x813f4c91edae80d71c,10,14),(0x30da0638509df089ac,10,40),(0x11f3268d499f727e58,13,14),(0x61c0057b2ee67236d4,13,18),(0x1b0884ad731f7b259c,13,25),(0xdc0dc72c166192d6c,13,28),(0x2684b191b2a0a95020,13,29),(0x4178e965c987051f18,13,45),(0xb2545491efc0853dae,13,47),(0xf9e2a2b904d5224f8,13,50),(0x6894d10e10a9a2332,13,53),(0x4a74c8fc22b43fe110,13,55),(0x2534e450082eab1a64,14,16),(0x34c86e9c221d767c20,14,22),(0x14fb7284a91ebe949c,14,34),(0x7f160482c3f240c900,16,53),(0xc0e4ce2202aa489b2e,17,54),(0x10ee771e0ca9ab0954c,19,35),(0x31e0e49a57f360e29e,19,53),(0xc5b1b724573d298dc,21,52),(0xf5993aa1f24a407a6,21,56),(0x68a08fe96e3b092a80,22,22),(0x676b7bcb4734ece1b4,22,54),(0x1f03fc16f5a0f046e6c,22,56),(0xa29dea135216f3941c,23,35),(0x1de5c7978ff2416b00,24,46),(0x39643c2a5a5fcb5256,25,48),(0x5e4806545a94df9450,25,49),(0x103ace6c1a95190e1c,25,53),(0x5f444423bdd5382bee,25,55),(0xb5ab0d735f91268928,26,35),(0x1b74ed848ea34a55888,26,48),(0xb6c017201a3c4b1c8e,26,49),(0x678567f9517397b270,26,54),(0xb2d8b87f6cac0ca238,27,35),(0x20e4f80474c02ad4fe2,27,49),(0x33c2b3fca8b9cbd938,28,54),(0x14b447fea9e3eb23b0,29,29),(0x6908aae39f1e3be6f2,29,45),(0x25b69e5a12bb8fe042,29,55),(0x162641e1aed1367fc04,30,52),(0x2a9c152483335cf150,30,55),(0xda214c669768f8cbf0,31,35),(0x3514921124278b85fc,31,53),(0xa64ce78f5329104fdc,33,52),(0x5997e3c5fcc45fa670,33,53),(0x15fb7d28955d6fc2f56,33,54),(0x6ddbd08660f713b6,34,38),(0x7d323218a7451d5ac,34,39),(0xc4a46e1a9875ab75a,35,38),(0x1691ca6b49e3ab1322,35,39),(0x1ac8862ebf8f6138b8,35,41),(0x1ba139db4aebd129c3,38,46),(0x3c7985e22c8dd79b2,38,55),(0x5680e2798af34a392,38,56),(0x553cbe3e570719af9,39,45),(0x116ee8019a977fbd0b,39,46),(0x4dbbc67008c7688e3,39,51),(0x694adc31fdf33fb6b,39,54),(0x1a641172bcd2431ce6,39,55),(0x188fe4cdf8a50a9193,40,49),(0x359f03c30983481ac8,40,56),(0xfb2be03f1a6e00494,41,46),(0x248802ae1f88d0ed5f,41,52),(0x25d4542d2b69923637,42,46),(0xb0e4d3f2e9dfae59ea,43,55),(0x852ee94167fb182251,45,45),(0x1d3a8e30fbf4ef1977,45,47),(0x4ddc0951380655eee4,45,52),(0x852ee94167fb182251,45,54),(0x1a865611f8ab0dc56c,47,48),(0x39b2e4a59e1f67597a4,48,54),(0x227040eccfd5a9e079,48,55),(0xa18f1fb6691a210ce3,50,56),(0x9608b1196621b904ab,52,52),(0xa046fdbafe9db30ccc,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2007 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2007

namespace W113Vega13.C00.N2009
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2009
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2009.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x7db15,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013802]⟩,⟨2,21129,0x1001200111000,[.raw 2 0x1f7f57f 25 0x12e02053305320531052f0a240a22041f021b0215020d1415]⟩,⟨2,0x36707,0x1001210111001,[.raw 2 0x1f7757d 23 0xf391e370531142e0a2c01290a24041812162d13013402]⟩,⟨2,76263,0x1001010111201,[.raw 2 0x1f7757d 21 0x5370a320f310530052f021a061602121411013402]⟩,⟨2,0x1ce39,0x1002010101110,[.raw 2 0x1ff7757 8 0x138020139020a04]⟩,⟨2,27327,0x100101211000,[.raw 2 0x37ddd7f 25 0x1370134012e02230805310a240a22021d04160215020e0f0f]⟩,⟨2,19132,0x110101000210,[.raw 2 0x35ddff7 21 0x1340205370a320f310530052f021a061602121411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2009.length) := [(2770,0,0),(3419,0,1),(3161,0,2),(3919,0,3),(4166,0,4),(4446,0,5),(3820,0,6),(3497,0,7),(3115,0,8),(3706,0,9),(3650,0,10),(3438,0,11),(4297,0,12),(1935,1,1),(4728,1,2),(4652,1,3),(4369,1,4),(3645,1,5),(3793,1,6),(3444,1,7),(3818,1,8),(3509,1,9),(4239,1,10),(3465,1,11),(3574,1,12),(2086,2,2),(3308,2,3),(4013,2,4),(2876,2,5),(4047,2,6),(3646,2,7),(4552,2,8),(3968,2,9),(3289,2,10),(3793,2,11),(4052,2,12),(2569,3,3),(4365,3,4),(3813,3,5),(3722,3,6),(4608,3,7),(2976,3,8),(4188,3,9),(3897,3,10),(4059,3,11),(4068,3,12),(0x30b82e,3,49),(0x364d7b,3,54),(2284,4,4),(3753,4,5),(3981,4,6),(3571,4,7),(3249,4,8),(3514,4,9),(3466,4,10),(3548,4,11),(3975,4,12),(0x4959e,4,54),(1913,5,5),(3571,5,6),(4034,5,7),(4082,5,8),(4753,5,9),(4270,5,10),(3774,5,11),(4532,5,12),(1883,6,6),(3447,6,7),(4204,6,8),(4010,6,9),(4044,6,10),(3516,6,11),(4073,6,12),(2220,7,7),(4035,7,8),(4609,7,9),(4919,7,10),(4069,7,11),(3862,7,12),(2193,8,8),(3446,8,9),(3609,8,10),(4411,8,11),(3285,8,12),(1796,9,9),(3984,9,10),(4536,9,11),(3301,9,12),(1684,10,10),(4740,10,11),(3743,10,12),(0x2aced4,10,14),(0x1c1d8,10,35),(0x1d346,10,40),(0xb5137,10,54),(1950,11,11),(3969,11,12),(1764,12,12),(0x21308,13,14),(0x446e6,13,25),(12769,13,36),(29326,13,40),(0x8ae28,13,46),(0x1ec51f,13,47),(53093,13,49),(0x7eaf2,13,56),(0x165adb,14,34),(0x109884,14,36),(0x6e938,14,49),(0x825f8,14,50),(0x43fc8,14,55),(0xc9a5f,18,49),(0x2bbe9,20,54),(0x23f64,21,35),(0x1a1910,22,49),(0x93bea,22,55),(0xe1c26,25,46),(0x1259ae,25,49),(0x106001,25,50),(0x3dc45,25,52),(0x645fe,26,49),(0x27af4,26,54),(0x36e92,27,35),(80065,29,35),(0x3b1cb,29,54),(0x406f6,29,56),(0x5f16c,31,55),(29092,33,54),(0xe93d0,34,35),(0x208e9f,34,45),(0x346e98,34,46),(0x246fe8,34,55),(0xb4aedc,35,36),(0x2ca30a,35,49),(80735,35,51),(0xa8b7cd,35,52),(0x190278,35,57),(0x518804,36,46),(0x5a9557,36,52),(0x35b9d4,36,55),(57603,40,45),(31681,40,46),(0x2356f,40,50),(62144,40,55),(6106,41,46),(38304,43,54),(0xcfac8,44,52),(0xdc819,45,50),(0x17529e,45,53),(0x17f2c1,45,57),(0x3f459,46,46),(0xa9019,46,51),(0x3282a8,46,52),(36012,46,54),(0x43b816,47,50),(0x8a529,47,52),(0x1604cf,47,55),(27247,48,49),(0x3612e6,48,54),(0xf5292,49,50),(0x27d647,49,55),(0x28a9b9,49,57),(0x26516f,50,50),(0x438db,50,55),(0xe0919,50,57),(0x10ba02,52,55),(0x76a3e,52,56),(76074,54,54),(0xccce3,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(64105,![4,0,0,-4,0,0,-3,-4,0,0,-4,2,-2]),(1528,![26,-29,-13,-40,-22,17,3,-8,15,0,-1,3,3]),(1506,![26,12,13,-12,27,-13,9,-40,-11,-25,-26,-28,8]),(230,![1,36,-32,-19,-3,-13,8,21,0,12,-40,16,17]),(246,![2,-1,-18,1,9,-34,-19,-18,28,40,26,-26,32]),(7399,![40,-8,-31,30,10,19,-8,9,-33,6,6,-4,11])]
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
theorem conclusion : AffineWireTree.Solves t2009 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2009

namespace W113Vega13.C00.N2010
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2010
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2010.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2b0a7b5b3f33cbe12efc30,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013802]⟩,⟨2,0x20238296e321bf22d4ca8d8,0x1001200111000,[.raw 2 0x1f7f57f 25 0x12e02053305320531052f0a240a22041f021b0215020d1415]⟩,⟨2,0x16018ae42cf3119c09cb61c,0x110101021001,[.raw 2 0x35ddf7d 23 0x13202053905380536053405330f31041d041a02191413]⟩,⟨2,0x31c4b29b93b003e451857c,0x1001210111001,[.raw 2 0x1f7757d 31 0x196373231192f01962e0429012832240a1d1e18461601960001fa17013402]⟩,⟨2,0x50deb58e373e1d846d1bb0,0x1001010111201,[.raw 2 0x1f7757d 21 0x5370a320f310530052f021a061602121411013402]⟩,⟨2,0x1297c959303f3ca81324584,0x1001010111200,[.raw 2 0x1f7757f 25 0x130020f340f3205310f2f0a240a22021d04160215020e1e15]⟩,⟨2,0x10c0ef9186adef0c8dace44,0x100101211000,[.raw 2 0x37ddd7f 25 0x1370134012e02230805310a240a22021d04160215020e0f0f]⟩,⟨2,0x5e4943f14b576d727cbb2c,0x101101010021,[.raw 2 0x375ddfd 25 0x28381e370a361431232f052d281d021a021906125a15013902]⟩,⟨2,0x6fa3b137b6ecb4677085e4,0x1001010120110,[.raw 2 0x1f777d7 23 0x53905380536053405330f31041d041a02191413013202]⟩,⟨2,0xea24c04ad7a491ca7add0,0x1010010101120,[.raw 2 0x1df775f 25 0x1390228381e370a361431232f052d281d021a021906125a15]⟩,⟨2,0x3931e9fe1450fa0a9db9dc,0x110101010200,[.raw 2 0x35dddff 31 0x134013201310619380f370531142f052e0a22041a021912160412020e3c17]⟩,⟨2,0x1213e8c013a85b79d51eebc,0x1010010201110,[.raw 2 0x1df7f57 31 0x1390214370a342d31462f2d2e052b02285a2314220e1d0e1c0a1b06195f1b]⟩,⟨2,0x16836235ae1247d8bcbe3d8,0x110201000110,[.raw 2 0x35fdfd7 31 0x134020196373231192f01962e0429012832240a1d1e18461601960001fa17]⟩,⟨2,0x43c35c3e3292608c7e5ca4,0x1001010120100,[.raw 2 0x1f777df 21 0x131020539053805360a320221021f041d02190f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2010.length) := [(0x424deb6a516b60cc65b560,3,41),(0xa87bd7243e31a5959b52b0,13,26),(0x3cd75dc91ab5b99f3942638,13,45),(0x6f803518c7a7c8c1355160,13,46),(0x1b36312ed45d6cd7a55358,13,47),(0x2f0072facdaef48f51c5f0,13,48),(0x387b219944c429d63b15ec0,13,50),(0x7a0f430e80b1461b1da8bc,13,54),(0x5434b647dc9958a3ea4fcc0,13,56),(0xcd553f30a3207cb8ba6d88,14,29),(0x13e1a5ed3b3bc84236e0408,14,54),(0x10c68755a2e51a6fafb9814,14,55),(0x78f53305d7ba5038725ef4,15,53),(0x4215d70713d6a349ea85eb0,17,54),(0x3848d8fb04afab55b65328,17,55),(0x3fa23f210087b6de225c040,18,49),(0x9c44919e271e5a1900e424,18,55),(0x5639c692b2f3e2d36114f8,19,55),(0x7dd8a4b0b154d62ed1f158,21,29),(0x43b03167d7dce6a127d890,22,22),(0x1cbf17e13fcd97ae8d8c978,22,34),(0x3c127c6141b69ff0907cee4,22,57),(0x42a98755eeddb9f6a10f2e8,23,35),(0x20ddc4f27e5dc1f12c2c9a4,23,49),(0x1bbf997dc7c906f1f61eb64,24,49),(0x1b63a7f72d2c11324539f0,25,38),(0x17fbadb1e764a494f94f4,25,40),(0x3400233de17362c8ff04410,25,47),(0x21a49fa70c60053dcfb0bf4,25,52),(0x7cae7982ea70ec260851c0a,26,49),(0xbce9d941081d450bb82fe0,26,54),(0x31040a2330290bc1fde02f0,27,49),(0x264d0816e0fbcc963b3881c,28,49),(0x15900022c2958415782b9c,29,38),(0x98333585e5285661ae8264,29,45),(0x2c97833cff96c1405835ec,29,57),(0x56e4e129b2cc2bbe6dbfe9c,30,52),(0x37c958b5dd2262df65297dc,30,55),(0x21650f59aa24b9d0cf05cf4,31,57),(0x1ccb2059522ff6020adfaa8,33,35),(0x36c7b4381b5cee4722bc574,33,50),(0x4c91d95bae14b2a88025b3c,33,54),(0x2745ff7d61970d7d43a417c,33,57),(0x2a6bf2564d37e4cef9dac8,34,38),(0x105e584371b4f333832500,34,39),(0x83cfc1bf16c5e22c31fc864,34,53),(0x256cd14b95bd50feb7b730,35,41),(0x6d3aa84ba7da5f3d385cec,35,42),(0x1d99dcdb57aae160f77f5c,36,39),(0x546123bf36b7d118ebdc8a,39,46),(0x7d9060ac80d9f84403e749,39,49),(0x4a64c321ecb344be787ce2,39,52),(0x147cafdaddececc69e2bba,39,55),(0x5f9303210047778d7b6e76,39,57),(0x6a4d324f6d76bf526f5f2,40,40),(0x1e339318fbd4d9b2ce82ea,40,46),(0x66ff958e47d3bec85733c,40,47),(0x2d93fbc4a5da6b95ce2c5c,40,50),(0x1fc68fd8c16943b3a263d4,41,46),(0x14314fb6dd9ff0edae160c,41,47),(0xa6ce55db8b6415ff8bd52,41,52),(0xbef6352cbb0b659e46bcc,41,55),(0x1b6309988452db7d422db8,41,56),(0x3bef8db461debfb25babf6,42,55),(0x63f101ef626b1da299cd88,45,45),(0x265b3023d7b83849c13bb20,45,46),(0xd36bca07e16400c3765456,45,54),(0x64bff17749c75fd279a7b12,46,46),(0x123540c73e11d2089cef108,47,47),(0x42f704e9c86195368b036f2,48,54),(0xc15dbed6cf996ef194e9df,49,56),(0x2b7e715a885a0affe68d290,53,54),(0x16b34724b854af171c0605c,53,57),(0x6f7ac8187ef8e320dc86ce,54,54),(0x625e7c41b6b437dbf2708e2,54,56),(0x15b2df33023384e1ad5888a,55,55),(0x23db65c562e7376ab23f052,56,57)]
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
theorem conclusion : AffineWireTree.Solves t2010 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2010

namespace W113Vega13.C00.N2012
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2012
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2012.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5e9233591b4f2cbbdc8,0x1001210111001,[.raw 2 0x1f7757d 10 0x12e0207020006013402]⟩,⟨2,0x359f3481018d46eb84bc,0x1001100112000,[.raw 2 0x1f5f5ff 6 0x12e02013502]⟩,⟨2,0x266bb15fd63211d114602,0x1001200111000,[.raw 2 0x1f7f57f 25 0x12e02053305320531052f0a240a22041f021b0215020d1415]⟩,⟨2,0x7e7a0fe3ffade525ebce,0x1001100110200,[.raw 2 0x1f5f5ff 27 0xa3819371e31192f0a2e142c01280a240a1d0818040e3717013502]⟩,⟨2,0x466254338e6edd2281f6,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12e020004013302]⟩,⟨2,0x27faeb2b32920e074de3c,0x100121100,[.raw 2 0x3fdf75f 22 0x1380202290128012701261421141a0a0e3c0d01af11]⟩,⟨2,0xc1d430dd2fa8f10a0104,0x110201011001,[.raw 2 0x35fdd7d 12 0x132020137012f012e040708]⟩,⟨2,0x16bbe6eeb5930ddb78c9c,0x120101011001,[.raw 2 0x37ddd7d 8 0x132020137020704]⟩,⟨2,0x29d870869754527e03c86,0x110201000110,[.raw 2 0x35fdfd7 10 0x13402012e0207020006]⟩,⟨2,0xee37dfb135e69baca3e,0x1001100211000,[.raw 2 0x1f5fd7f 27 0x12e02053305320531052f0a2428230a22041f021b0215020d1417]⟩,⟨2,0x4c43e068433e64b556da,0x1001010110200,[.raw 2 0x1f775ff 23 0x13102053705351e321e2f052e01270a21021f0a163c13]⟩,⟨2,0x940ca135e4e11c2360e,0x110211000110,[.raw 2 0x35f5fd7 8 0x13302012e020004]⟩,⟨2,0x22779e9fb206ce929dc96,0x100211100,[.raw 2 0x3fdfd5f 27 0x138021935322f0529022803270196231e160a120a0e140d01af15]⟩,⟨2,0x33e3fb92cabb2f1919fe,0x1021010100110,[.raw 2 0x1f777d7 8 0x137020704013202]⟩,⟨2,0xa8742568dce587f9208c,0x100101211001,[.raw 2 0x37ddd7d 27 0x14380f361435142f052e01280a23021d041c061923150137020704]⟩,⟨2,0x102326d1f9e6d32d48032,0x1001010120110,[.raw 2 0x1f777d7 8 0x131020104013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2012.length) := [(0xb77d90c0eda36acd866a,3,41),(0x9d6400f7278828ef5930,13,18),(0x17420f4844afe24d6546c,13,25),(0x9ae4158a92b6f15c13b8,13,29),(0x723cfa03518bbb31dbf8,13,39),(0x25225ef37999a7aac662,13,45),(0x1781b5bf984f7c8aafa26,13,53),(0x3a6eb8b8403364d0be128,13,54),(0x12ab33912bfdd8d16cc40,14,22),(0x6853c651216c8f41b6e4,14,40),(0xb23a239af2866dc85780,15,35),(0x107afee81f877b3cd5716,16,53),(0xc99a0d9545c57a795cd4,17,35),(0x1c12aac54eaff204a26a,17,54),(0xeb9d43bca9c7c1c8b4ac,18,54),(0x2c88693090a8b5561df4,19,35),(0x4c19a3ad9bdd36b8a0cc,20,46),(0x3d745cbcc3068694030c,20,55),(0x10b0bffa42ad353b1b978,22,22),(0xf705bcc2c84c1aa18190,22,54),(0x60882d75f23936e17a7e,22,55),(0x982e8b7652c5f556bd10,23,34),(0x3cef229d2d97a290a682c,23,35),(0x559927b2ffd355af6daa,23,49),(0x6151d39fbc1b247be9a0,24,25),(0x234415424be815219924,24,56),(0x251a2fca8a3907efae6c,25,25),(0xb76e818b3e10b11a34d8,25,29),(0x51821917f03ef720feba,25,38),(0xf154162936178cf39b2,25,39),(0x4024a3ea383bcdb18c92,25,41),(0x10aa31bf302b992bd586,25,43),(0x4e3cf59a078d7b5f9eb30,26,34),(0x10086f973203251a51070,26,35),(0x5a95f76c26d51502e3d98,26,54),(0x893639e1b2b89399884,27,42),(0x433f586e30476d8aef28c,27,49),(0x1ca9443dc1b29bac1841c,28,54),(0xb76e818b3e10b11a34d8,29,29),(0x31f900fedb9def36a9be,29,41),(0x1c8f88f505606d5cf1d84,29,50),(0x1b9ea121ceafe2195ae96,29,55),(0x26c8f7edd3a66422839c0,30,31),(0x24a8ee80ded68325bd1d8,31,32),(0x298b563016cfc1ca1664,31,38),(0x16b7d14d434201e12e8d8,31,49),(0x678c059aa84dee29c0ea8,31,51),(0x6b03e9b96d51efd2d247c,33,35),(0x6759ff355fa17666ec968,33,54),(0x250eb3f68c923f627d1ec,34,38),(0x7bee3e4cd0a8a57bf89a,34,42),(0x1368e1fe825aa13dbadca,35,42),(0x5da50782fe967f06aff8,36,40),(0x17dc5f5fd9ed1bc00cdc7,38,46),(0x2369443320d866c2b029,38,47),(0x3418a27ac2020555b04e,38,54),(0x3bce543d67ca90977238,38,56),(0x94f76c345930d6d314,39,39),(0x8cee3fce0d89ee8f44a9,39,46),(0x58a8ef4d171860a6b161,39,49),(0xbeb5070d2d94e6711827,39,51),(0x72bc6b320848ed2505c5,39,54),(0xb2967bc434e162e54c58,39,55),(0xa9b91d936b52c4c0c22,40,40),(0x24ba72805225fb93d678,40,47),(0x90001d9773621581a747,40,49),(0x828a61d62092d02a289e,40,50),(0x4a74198b2d3901a60705,40,52),(0x177d68b74191afd028a2,40,55),(0x213fdc946471eb22e474,40,56),(0x2bec36d33137cf106170,41,50),(0x6987533f47767e467b60,41,53),(0x23794634f85c5c88f4b9,41,56),(0x52f6088906bf477eb4ee,42,47),(0xbdeac5ca99d8c481c2af,42,56)]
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
theorem conclusion : AffineWireTree.Solves t2012 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2012

namespace W113Vega13.C00.N2013
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2013
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2013.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x62e25c70c48e823a9016a,0x1001010111201,[.raw 2 0x1f7757d 8 0x130020004013402]⟩,⟨2,0x12f2e7173478cb92a5f168,0x110201000110,[.raw 2 0x35fdfd7 10 0x13402012e0207020006]⟩,⟨2,0x21f33f55d226835994190,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12e020004013302]⟩,⟨2,0x293dbe46c7f2a1c911b70,0x1001010111200,[.raw 2 0x1f7757f 27 0x130020a3705340f3205310f2f0a240a22041f021d0215020e1e17]⟩,⟨2,0x125c91cdf96a06d72748bc,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013802]⟩,⟨2,0xc6b15d01c5e987aef50b6,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013802]⟩,⟨2,0x39935d2675de31ee97850,0x1001010110201,[.raw 2 0x1f775fd 12 0x13102000401350134012e06]⟩,⟨2,0x1855beb6cb12245f972b80,0x120101011001,[.raw 2 0x37ddd7d 8 0x132020137020704]⟩,⟨2,0x2e49de15f1e876cb60b66,0x1001010120100,[.raw 2 0x1f777df 8 0x131020132020104]⟩,⟨2,0x16ad6310d6227dea5ad0,0x110101021001,[.raw 2 0x35ddf7d 8 0x132020131020104]⟩,⟨2,0x7fc35c40ac92474ac610,0x110211000110,[.raw 2 0x35f5fd7 8 0x13302012e020004]⟩,⟨2,0x14287dc1c3e3eb83b805a,0x110101001210,[.raw 2 0x35ddf77 12 0x1350134012e060131020004]⟩,⟨2,0xa14f1ad26e835e5557e62,0x1001010120110,[.raw 2 0x1f777d7 8 0x131020104013202]⟩,⟨2,0x1047c91822a0b92ca4f06a,0x1001200111000,[.raw 2 0x1f7f57f 25 0x12e02053305320531052f0a240a22041f021b0215020d1415]⟩,⟨2,0x27ea3ee01472b2eab6c42,0x100101211001,[.raw 2 0x37ddd7d 16 0x132012f012e022302070a0137020704]⟩,⟨2,0x2f0ffb47fd07e3928591a,0x2111011000011,[.raw 2 0x3575ff5 6 0x13802012c02]⟩,⟨2,0x1603e289cd681cd1ebfa6,0x110211000111,[.raw 2 0x35f5fd5 25 0x53305320531052f0a240a22041f021b0215020d1415012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2013.length) := [(0xb4dbd7b29f199e76edd904,3,13),(0x2ef91b7195bc4d43972ec,3,41),(0x575c9963ca2dd3f166616,7,39),(0x6b822d22211fdb7216000,9,13),(0x1674c7ec02c1790fa928c,13,13),(0x961568eecc2d272b302d8,13,45),(0x451f31fdd41cd59dc0146,13,48),(0x6eafb416fbedbd31b4c8c,13,53),(0x1f654c049901cb1b7a86e4,13,56),(0x1e14c4a4b54938822950d6,14,56),(0x5d757d0b448c5ba08f084,15,35),(0x5dfcf57d118d16ddf66c0,15,46),(0xe172d6aad69072f56bc4c,15,47),(0x6ee708579ee142314e710,16,53),(0x13ac73c847ec0f7a3f96e8,17,34),(0x41b34034655db75b0e166,17,54),(0x73c4444f24beb296a724,20,31),(0x397c5f842dfd35e105826,20,46),(0x1df9f061b3e380b619d74,21,31),(0x7a8b4317ffcf1b4b1d6dc,22,22),(0x38d5f124e34ce9e1d1ba8,22,24),(0x72c0c5a2cdf7adbb0c4ac,22,34),(0x2fcf3e338693eb1c1486,22,40),(0x64033b70d864a4f47691e,22,43),(0x35e193ef3a2c28a3c8ffc4,22,49),(0x4878f21f2641580ccf424,22,54),(0x8549dc07a24e9cb1bece8,23,34),(0x29ab4ee5727079668cc8c,23,36),(0x82bb14cdb51d3165aab84,24,25),(0x18527abc5208e37a2024ac,24,34),(0x39e7b364b0e77e51a01f8,25,25),(0x12e74f8b15114ae5a357e8,25,29),(0x60a397aac41ffafb71dd8,25,32),(0xe677347e73dce73fcc74,25,38),(0x596bfca7653be7039236,25,40),(0x31f5562a4cad04bbf0733a,25,49),(0x21a33234dc7b3dd40404bc,26,34),(0x10ea600a8b0b81f25bb8a8,26,35),(0x99ee42db2473ba5cba98c,26,49),(0x1a0b66be1cad9cf7c7774a,26,54),(0x474e472894e089ccf9cbb4,27,49),(0xdedb83749a07d9a408bec,28,34),(0x15e3d947345ba29163b68,28,36),(0x18456c903bbdf3760a079a,28,50),(0x5bd93a27dff10e3824fb4,29,29),(0x30c92d59d8098c07b6116,29,45),(0xdaad24c015acd243aa98e,29,54),(0x7f17868049d0ebf6bf30c,30,30),(0x3db5211e52fcb644b7b0c,30,31),(0x18c4ad4616632cc87cfff8,30,51),(0xa1a97bfb15582035d71b0,31,32),(0x12260f0d309f2566c2ecdc,31,49),(0x1912069d98e9d5c0b96bb6,31,51),(0x482a8ac6fe7d7782d8e84,31,55),(0x2a4b528a155e8c4022c684,33,35),(0x3b24840270ffe4826f578a,33,54),(0x973279cff7f3433a711b6,34,38),(0x3f5ce24cf34326bb80c44,35,41),(0x8758a77625b821d3a86da,35,42),(0x332b7d867f9a376f6ea82,36,39),(0x9775d6d442614f08748ed,38,46),(0x2b5490dbf89ab916d3438,38,54),(0x4395789e6a7070199ba06,39,46),(0x2fe146295b943e9c62ef8,39,51),(0x401e74035b0615f408dc7,39,55),(0x46cdec2a853edfdb5bbd,40,47),(0xd94c8124f239205356e6c,40,49),(0x731c0926ecd0ac5d1e4ed,40,50),(0x22a04e86c5a140b635f89,41,46),(0x37b5e67523628bc6ac9bf,41,47),(0x6abfded02146a38301465,41,50),(0x15f650db46f6b7c09303b7,45,45),(0x222b0dbe036300da92a7e3,45,54),(0x59d418b4913e5e672b0cdd,47,49),(0x7ce42a46030ad0a009c5ea,48,54)]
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
theorem conclusion : AffineWireTree.Solves t2013 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2013

namespace W113Vega13.C00.N2014
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2014
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2014.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x81d3f0fa64ca8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020b04]⟩,⟨2,0x6bd53388b4f30,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020c04]⟩,⟨2,0x8d73572194f10,0x110101021001,[.raw 2 0x35ddf7d 8 0x132020131020104]⟩,⟨2,0x37cfeba2ddcf8,0x1001010111201,[.raw 2 0x1f7757d 8 0x130020004013402]⟩,⟨2,0x315f4fc3c037a,0x110101000210,[.raw 2 0x35ddff7 8 0x134020130020004]⟩,⟨2,0x2ec8973b58056,0x110201000110,[.raw 2 0x35fdfd7 10 0x13402012e0207020006]⟩,⟨2,0x2519333e0c224,0x1001200111000,[.raw 2 0x1f7f57f 30 0x12e027d361933193219317d2f012a0429322432223c1f280f0a0d02ac19]⟩,⟨2,0x3116675cdcf54,0x1001210111000,[.raw 2 0x1f7757f 27 0x12e0207040f340f3205310f2f0a240a22021d04160215020e1e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2014.length) := [(0x1bf49018871dfc,7,24),(0x196805dce8aff4,7,25),(0x285262aa97a130,11,13),(0x1af0cdccf51702,11,49),(0x348428246b47c,13,13),(0x19a876ee327720,13,35),(0x8724c0b272f50,13,36),(0x982c30c42530,13,40),(0x772afa81e4d0e,13,43),(0xfeb8d5016b858,13,44),(0x2cc1b71714210e,13,46),(0x13820b041b66ca,13,47),(0x1a10e8bae3e9a,13,50),(0x20947f0b0da586,13,53),(0x471223091cd9c,14,34),(0x2c2fd011363d4,14,35),(0x35d70a21ed53e,14,49),(0x19e63d1cba5410,15,46),(0x85ede88f70f58,16,48),(0x3169fd3c89740,16,50),(0x1cf208e1cabdd8,16,53),(0x46e8cbd27b9bc,17,34),(0x3685ff35288fc,17,46),(0x7b2effc9a2ad0,18,34),(0x531afbb855088,20,35),(0x111808f363584c,21,35),(0x225fe5ee9d48,22,40),(0x5613c11b29ea,22,49),(0x73e174ffe27c4,23,34),(0x16b75508ba770c,24,34),(0xa3b89b11d0242,24,46),(0xa3287c4b52218,25,43),(0x9afca04e00628,25,45),(0x893105d64905c,25,46),(0x9ddbaf01ddc28,25,51),(0xb349dd938f020,26,43),(0x851007c9fac38,26,46),(0x20ec3d46df6d4,27,34),(0xcc182808e910,29,36),(0x1b567c12b6760,30,36),(0xbb4e7e96f103a,30,46),(0x65e75e7bee26,30,51),(0x17cfd8a6c58f26,30,52),(0x1a2e6df6ab61d2,31,35),(0x1a0ef7bee1b304,31,51),(0x3d4acb58a29c6,31,52),(0x5677c42208e4e,33,34),(0x21b050a1c7ada8,33,35),(0xe1495af5485dc,33,46),(0x259f3001a46a5,34,40),(0x2123a688b9d47b,34,50),(0x3bb2f398b02e2e,34,54),(0x51c2fb2d78b49a,35,36),(0x2c49a8bc80b8f,35,41),(0x30943a7eb0f469,35,44),(0x48b4777ebb9de,35,54),(0x4c5f69d7a88ff8,36,43),(0xf840574120608,36,45),(0x614a8f1a76a318,36,50),(0xed04680121128,36,52),(0x1520adaa0e316,38,46),(0xeb90a502c90,39,40),(0x3c325233c7f8,39,54),(0xdb9afd889fc,40,40),(0x1fe2403bc4180,40,49),(0xdcea499a1ef9,40,51),(0x10ea90825bf00,40,52),(0x38d30de434b2c,40,54),(0x970e2dfa3e6c,41,46),(0x272ed31ddf6b50,43,43),(0x3c4938f67db3ce,43,46),(0x1354da556b3720,43,53),(0x1cd843a19296fc,45,46),(0x2e408bad47005c,46,51),(0x344a45b01d26fc,47,49),(0xb4999958c8b28,47,51),(0x828b94f88a214,47,52),(0x282df14fea8ea4,47,54),(0x22cdbff07ecb6f,49,53),(0x34c84cb6636ca8,50,50),(0x22ede62206950,50,52),(0x1b30b64779647e,52,52),(0x3d7c231e071c,52,54),(0xff1e320b2354,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2014 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2014

namespace W113Vega13.C00.N2018
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2018
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2018.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x28b92,0x1001010111002,[.raw 2 0x1f7757f 8 0x13502012f020a04]⟩,⟨2,14805,0x1001010211001,[.raw 2 0x1f77d7d 25 0x135020a340532052f052d0a240220021e021d0215020d0f15]⟩,⟨2,0x3972c,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,0x2ceb0,0x1001200111000,[.raw 2 0x1f7f57f 25 0x12e020a340a31052f1424081f021d021b02190215040d1915]⟩,⟨2,93316,0x110101000112,[.raw 2 0x35ddfd7 8 0x12f020a04013502]⟩,⟨2,2977,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,34075,0x1001100211000,[.raw 2 0x1f5fd7f 25 0x12e020f340a31052f0a241e23081f021d04190215040d1415]⟩,⟨2,0x419bc,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2018.length) := [(9605,0,0),(19105,0,1),(19130,0,2),(18997,0,3),(19133,0,4),(19180,0,5),(19088,0,6),(19019,0,7),(19176,0,8),(19097,0,9),(19183,0,10),(19135,0,11),(19099,0,12),(9587,1,1),(19167,1,2),(19166,1,3),(19124,1,4),(19091,1,5),(19149,1,6),(19164,1,7),(19121,1,8),(19110,1,9),(19172,1,10),(19190,1,11),(19116,1,12),(9591,2,2),(19175,2,3),(19110,2,4),(19129,2,5),(19140,2,6),(19166,2,7),(19118,2,8),(19112,2,9),(19143,2,10),(19137,2,11),(19134,2,12),(9670,3,3),(19127,3,4),(19123,3,5),(19165,3,6),(19243,3,7),(19119,3,8),(19186,3,9),(19071,3,10),(19140,3,11),(19177,3,12),(0x116455,3,13),(0x99cc6,3,15),(0x82f2e,3,16),(90715,3,35),(0x40759c,3,36),(41430,3,40),(2629,3,43),(0x37a91a,3,44),(0x2a6a67,3,45),(0x1caa40,3,53),(9583,4,4),(19152,4,5),(19119,4,6),(19142,4,7),(19132,4,8),(19160,4,9),(19139,4,10),(19136,4,11),(19152,4,12),(9606,5,5),(19108,5,6),(19114,5,7),(19158,5,8),(19143,5,9),(19124,5,10),(19093,5,11),(19140,5,12),(9573,6,6),(19183,6,7),(19140,6,8),(19135,6,9),(19145,6,10),(19173,6,11),(19151,6,12),(0x12887c,6,13),(0x174191,6,36),(0x11294e,6,43),(0x1590c9,6,50),(0x3acfb,6,53),(9603,7,7),(19124,7,8),(19154,7,9),(19114,7,10),(19162,7,11),(19146,7,12),(0x110213,7,47),(0x13ae80,7,51),(0x318f9,7,53),(9576,8,8),(19154,8,9),(19130,8,10),(19118,8,11),(19154,8,12),(9582,9,9),(19130,9,10),(19145,9,11),(19150,9,12),(53149,9,13),(9567,10,10),(19128,10,11),(19134,10,12),(11821,10,14),(22966,10,40),(0x13314a,10,44),(0x2d227,10,47),(9577,11,11),(19152,11,12),(9576,12,12),(0x72966,12,46),(86619,13,14),(71170,13,22),(0x1e089,13,29),(0x4219b,13,46),(92020,13,47),(0x3b502,13,48),(0x161067,13,52),(0xac633,14,36),(5906,14,46),(0xc1fcc,14,49),(0x32c1b,14,52),(28582,15,46),(61848,19,46),(0x94a4b,22,36),(0x377c0,22,45),(0x2abab,22,49),(0x93481,24,52),(0x3e659,25,45),(28199,25,46),(0x2f1a2,29,44),(0x298f4,29,45),(0xcb569,29,49),(0x5679a,29,52),(0xb09ac,31,35),(0x1d0a4,31,45),(0x2cfe3,31,51),(0x54481,31,52),(0xb3d03,32,44),(68074,32,45),(0x2b0de,32,50),(34473,32,53),(33205,33,44),(0x9805c,35,46),(0x345cca,35,48),(0x2630b8,36,47),(0x1aec5b,36,48),(9148,40,46),(44181,41,46),(47840,43,52),(0x188d8,43,53),(0x9495c,44,46),(56224,44,48),(0x87bcc,45,46),(0x420d5,45,47),(0x84c32,45,53),(0x2ee78f,46,49),(0x9c8d6,47,49),(0x7da5f,48,50),(0xfa489,48,53),(0x157241,49,50),(79479,50,51),(0x5560c,50,52),(41051,51,51),(0x263279,52,52),(0x83866,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(62727,![0,2,2,1,3,-4,-4,-4,-3,0,2,3,4]),(16287,![3,-1,-1,-4,0,1,-1,-3,1,-1,1,-1,-1]),(104,![32,-12,-6,-40,5,14,-12,-27,7,-6,8,-9,-6]),(47591,![3,4,2,2,-4,2,-3,0,0,-3,-4,-3,1])]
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
theorem conclusion : AffineWireTree.Solves t2018 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2018

namespace W113Vega13.C00.N2020
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2020
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2020.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1e4bf,0x110101000210,[.raw 2 0x35ddff7 8 0x135020130020004]⟩,⟨2,87437,0x110201000110,[.raw 2 0x35fdfd7 10 0x13502012e0207020006]⟩,⟨2,0x5009a,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,26340,0x110101011201,[.raw 2 0x35ddd7d 8 0x136020004013202]⟩,⟨2,0x19d4e,0x1001010111200,[.raw 2 0x1f7757f 8 0x130020135020004]⟩,⟨2,3726,0x110211000110,[.raw 2 0x35f5fd7 10 0x135020704012e020004]⟩,⟨2,38336,0x1001010110200,[.raw 2 0x1f775ff 10 0x1310201350203020006]⟩,⟨2,0x312f7,0x1001200111000,[.raw 2 0x1f7f57f 25 0x12e020a340a31052f1424081f021d021b02190215040d1915]⟩,⟨2,84963,0x110101011200,[.raw 2 0x35ddd7f 8 0x136020132020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2020.length) := [(16084,0,0),(31477,0,1),(31726,0,2),(31699,0,3),(31633,0,4),(32038,0,5),(31708,0,6),(31844,0,7),(31749,0,8),(31611,0,9),(31658,0,10),(31551,0,11),(31679,0,12),(0xfc50c,0,46),(0x12bee2,0,48),(0xfcae8,0,49),(0x3e57f,0,51),(0x40ade,0,52),(16289,1,1),(32331,1,2),(31806,1,3),(31334,1,4),(32067,1,5),(31267,1,6),(31700,1,7),(31162,1,8),(31846,1,9),(31413,1,10),(31480,1,11),(31718,1,12),(16135,2,2),(31716,2,3),(31559,2,4),(32338,2,5),(31292,2,6),(31683,2,7),(31059,2,8),(31831,2,9),(31182,2,10),(31471,2,11),(31589,2,12),(15692,3,3),(31646,3,4),(31896,3,5),(31588,3,6),(31875,3,7),(31579,3,8),(31922,3,9),(0x19d486,3,10),(31515,3,11),(31968,3,12),(0x23eee8,3,13),(0x311ca,3,22),(0x3eba3,3,25),(56025,3,34),(0x80508e,3,36),(10395,3,40),(0x2ddb5e,3,44),(0x1382b8,3,49),(16407,4,4),(31319,4,5),(32483,4,6),(31187,4,7),(31788,4,8),(31590,4,9),(31401,4,10),(32380,4,11),(31166,4,12),(0x73a65,4,47),(16352,5,5),(31094,5,6),(31838,5,7),(31061,5,8),(31677,5,9),(31150,5,10),(31233,5,11),(31663,5,12),(16196,6,6),(31434,6,7),(32111,6,8),(31669,6,9),(31848,6,10),(32273,6,11),(31551,6,12),(16046,7,7),(31919,7,8),(31787,7,9),(32075,7,10),(31452,7,11),(32081,7,12),(0x46d5f,7,23),(0x134fd4,7,47),(0x1b484c,7,49),(0x6e3ce,7,54),(16247,8,8),(31780,8,9),(32483,8,10),(31938,8,11),(32068,8,12),(15862,9,9),(31809,9,10),(31724,9,11),(31760,9,12),(16309,10,10),(31727,10,11),(32249,10,12),(77160,10,47),(16087,11,11),(31528,11,12),(9864,11,49),(16058,12,12),(0x1c252,13,14),(0x207c8,13,47),(0x8e10b,13,48),(98942,13,51),(0x159533,13,52),(0x607a7,13,54),(0x96f3c,14,46),(0x67585,14,52),(0x47059,22,43),(1132,22,44),(0x24156,22,48),(7409,22,51),(0x24969,22,52),(0xb5752,23,36),(12861,23,43),(0x7f634,24,52),(14248,29,40),(0x381a1,29,44),(22508,29,46),(0x10c4e0,31,35),(0x1f280,31,44),(61433,31,51),(0x90c91,31,52),(0xbbd1b,34,47),(0xe7ae9,34,48),(0x2d3c2,34,51),(0x7e91a,35,44),(0x3d907b,35,46),(0xbb445,35,47),(0x339b7,35,50),(0x9c679,35,53),(0x187542,36,47),(0x1b554f,36,54),(33887,40,46),(27822,40,54),(0x53dab,43,46),(0x100a25,43,54),(0x6b445,44,50),(0xae620,44,52),(0x33149,45,45),(3800,45,53),(0x2cbc6,45,54),(0x1c30d4,46,46),(0x6f885,46,47),(0xdb791,46,48),(0x172295,46,49),(0xdffee,46,54),(0x605c0,48,49),(0x269c6,49,52),(54136,51,52),(0x29b417,52,52),(0xc02f8,53,54),(5212,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(7345,![3,0,1,0,1,-2,-4,-2,-1,0,1,2,2]),(808,![27,-3,13,1,14,-21,-40,-15,-9,4,6,24,23]),(2803,![4,-3,-1,0,0,2,0,1,0,-1,0,-1,-1]),(844,![40,-28,-7,-4,0,22,2,6,3,-11,-4,-8,-8]),(31219,![1,2,-1,0,0,1,2,-4,-1,-4,2,-2,3]),(703,![2,-3,-14,4,-40,-7,-15,26,24,5,38,-17,30]),(144,![2,31,33,8,-30,40,-36,7,-33,2,-23,-26,2]),(4737,![0,2,-8,-40,7,0,1,5,-8,13,-6,-10,13])]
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
theorem conclusion : AffineWireTree.Solves t2020 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2020

namespace W113Vega13.C00.N2021
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2021.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x9266de22a7d010,0x1001010110021,[.raw 2 0x1f775fd 10 0x1360204040135020304]⟩,⟨2,0xc490fffa0e5d6c,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020136020a020606]⟩,⟨2,0x15b5e7f6b7ffb2,0x110201000110,[.raw 2 0x35fdfd7 10 0x13502012e0207020006]⟩,⟨2,0x10b6a84f5e41bfa,0x110101001120,[.raw 2 0x35ddf5f 10 0x1350203040136020404]⟩,⟨2,0x1a13fceb57f0f9c,0x1001010111200,[.raw 2 0x1f7757f 8 0x130020135020004]⟩,⟨2,0x83752f794229c,0x110101210100,[.raw 2 0x35ddddf 35 0x19357d340293317d2f0429012802ac24322301c8203c1d3215320d048d190136020304]⟩,⟨2,0x179b8f6c6afabe,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013602]⟩,⟨2,0xd20f2abd9508fc,0x1001200111000,[.raw 2 0x1f7f57f 38 0x12e023236323502933404d83102932f08290228058a24322303cc1f01821d6e15780d08fe1b]⟩,⟨2,0x64acc1d0a61be,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013402]⟩,⟨2,0x2f71bc5070cd1e,0x110211000110,[.raw 2 0x35f5fd7 10 0x135020704012e020004]⟩,⟨2,0x3494ff2802fbfc,0x110011200111,[.raw 2 0x35f5fd5 39 0x3236323502933404d83102932f08290228058a2412ae2303cc1f01821d6e15780d08fe1b012e02]⟩,⟨2,0x131a4fbe2916a4e,0x110100201100,[.raw 2 0x35dff5f 22 0x13402012a01290128012701261421141a461901af11]⟩,⟨2,0x4b602a6b83cc00,0x1001100211000,[.raw 2 0x1f5fd7f 39 0x12e023236323502933404d83102932f08290228058a2412ae2303cc1f01821d6e15780d08fe1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2021.length) := [(0x15a8c7711612f4,0,13),(0x17b9dd27aa31fe4,0,44),(0x3ed82701e17cd0,3,14),(0x967766dbe88bec8,3,15),(0x59f1f7225fea14,3,18),(0x50a5de0b3d2a90,3,33),(0x152859d543333574,3,44),(0x33b23a8c805f01e,6,51),(0x8c806846bd1aa8,7,28),(0x12cbb4328a8aa94,7,32),(0x69cc76c057626,7,40),(0x230f1b304ecbdb0,13,14),(0x1db660db4ff850c,13,33),(0x7d738d1675802,13,40),(0x14cfa4e79f68744,13,44),(0x3c8b59d7277b1c2,13,46),(0x3ac45ddb6e330b2,13,48),(0x1e6d5c9b4a28f1e,13,52),(0x3c3dad7fa795b70,14,43),(0x2da69363a503afa,14,52),(0xa2c19dd3349fba,14,54),(0x26a9df5d2a57c6,15,47),(0x4a4d06510e64e4,15,48),(0x3495a8ed0ae0b4a,15,52),(0x5fb62de8b156b2,17,46),(0xe91d2fcb002aec,18,44),(0x3046e7c2916ae0c,21,51),(0x1524d00f08a869e,21,54),(0xa77d69e77bd10,23,25),(0x4c98cfeab3b24,23,40),(0x1423f9c2650879c,24,35),(0x3f1d28a2a8908,24,40),(0x201827028806b64,24,52),(0x1364605efb86f24,25,25),(0x284d0746a15fdc,25,32),(0x7891194f100a3c,25,45),(0x7190ceaaed2de6,26,44),(0x11ee85b66c9add2,26,48),(0x32bd32578161a8,27,51),(0x78878c71b9ee86,28,49),(0x1949441bd414f0,28,51),(0x51c753b83374664,29,35),(0xdab3f1e48ce82,29,40),(0x76658c28db142,29,45),(0x2849cc582faaa76,29,46),(0x29a23a2baff2c7a,29,49),(0x999ca29e1ea74,30,53),(0xfe21dfbc6f3f58,31,31),(0x16bf13ace88be2,31,40),(0x33bc70905fb395c,31,53),(0x126b977f5a13864,31,54),(0xc53644e80f0cc,32,40),(0x74fb5570e70cbc,32,45),(0xea757d3040d7c0,32,46),(0x10cb5249554b7ae,32,54),(0x28d4f52b70e485c,33,35),(0x2268da84add1848,33,44),(0x25d783091f5d964,33,52),(0xe20a5dfa64d166,33,54),(0x5f04f5238a1549e,36,47),(0x45d39d338aef4b,38,46),(0x3d49b0cdcd8ca,38,49),(0x17cc67950600d7,39,53),(0x287539c620218,40,43),(0x2985a862f05a73,40,49),(0x879addb889a04,40,53),(0x20e00494efadca8,43,43),(0x12d6abf45a81996,43,44),(0x208e03656955192,43,48),(0x58cd9b399cbdfa0,43,52),(0xbe10282055a87c,44,44),(0x26a56ff74003bd8,44,46),(0x5afbb0434b6979f,46,49),(0x1b02eadf557587c,47,54),(0x61f42c8954f90f,48,49),(0x9c5a6e6edd1e201,48,54),(0x36d02bf82eb25d5,49,49),(0x666bf62cbc3f1b8,49,50),(0x9e25fcc6bc3b21,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2021 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2021

namespace W113Vega13.C00.N2023
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2023
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2023.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x40483,0x1001010111002,[.raw 2 0x1f7757f 8 0x13502012f020a04]⟩,⟨2,0x2f919,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,0x29931,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053114240a23041f021d021b020e0f0f]⟩,⟨2,44205,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13402012b020a04]⟩,⟨2,50883,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x12e02053114242823041f021d021b020e0f0f]⟩,⟨2,0x43803,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2023.length) := [(12725,0,0),(24414,0,1),(24586,0,2),(24510,0,3),(24881,0,4),(24783,0,5),(24434,0,6),(24508,0,7),(25433,0,8),(24070,0,9),(25035,0,10),(24459,0,11),(24564,0,12),(12756,1,1),(24372,1,2),(24510,1,3),(24671,1,4),(24879,1,5),(24936,1,6),(24578,1,7),(24143,1,8),(25080,1,9),(24917,1,10),(24353,1,11),(25164,1,12),(12470,2,2),(24945,2,3),(24683,2,4),(24612,2,5),(24731,2,6),(24898,2,7),(24778,2,8),(24813,2,9),(24527,2,10),(25046,2,11),(24548,2,12),(12890,3,3),(24557,3,4),(24369,3,5),(25179,3,6),(25059,3,7),(24962,3,8),(24270,3,9),(24011,3,10),(25226,3,11),(24578,3,12),(0x1c201c,3,13),(0x4952a,3,16),(0x532454,3,35),(0xaa36b9,3,36),(0x3842c8,3,44),(0x123d0d,3,53),(12418,4,4),(24764,4,5),(24613,4,6),(24673,4,7),(24741,4,8),(24716,4,9),(24768,4,10),(24638,4,11),(24689,4,12),(12418,5,5),(24616,5,6),(24604,5,7),(24624,5,8),(24856,5,9),(25005,5,10),(24545,5,11),(24809,5,12),(12518,6,6),(24847,6,7),(24537,6,8),(24697,6,9),(24381,6,10),(24837,6,11),(24840,6,12),(0x558f6,6,34),(0xd10d6,6,35),(0x38666e,6,36),(12442,7,7),(24652,7,8),(24777,7,9),(24427,7,10),(24980,7,11),(24656,7,12),(0x52599,7,14),(0x51a93,7,22),(0x8a891,7,47),(12886,8,8),(23748,8,9),(24847,8,10),(24756,8,11),(24394,8,12),(12897,9,9),(24717,9,10),(24754,9,11),(24919,9,12),(0x1670dc,9,36),(0x97900,9,50),(12678,10,10),(24272,10,11),(24817,10,12),(0x2f3f33,10,35),(0x300cc,10,40),(0x1b4c2,10,47),(0x132851,10,50),(12587,11,11),(24511,11,12),(0x91efa,11,52),(12476,12,12),(0x18b85,13,14),(57093,13,22),(96474,13,29),(0xc8063,13,46),(2928,13,52),(0x6a75d,14,43),(0x50660,14,49),(0x3b7cf,15,46),(0x289e4,16,52),(3088,21,43),(81300,21,50),(0x84e8c,22,35),(0xcd59f,22,36),(0x215ea,22,43),(0x20d03,22,45),(0x1e26b,22,46),(0x25f5b,22,49),(0x85cbe,24,35),(0x82981,24,46),(0x1c0df,25,53),(0x3f059,26,46),(0x524ba,28,35),(0x56c20,28,46),(42548,28,49),(0x2951e,29,35),(0x677f1,29,36),(55966,29,44),(0x701c5,29,45),(0x19f14,29,47),(0x623c1,29,49),(0x26879,30,51),(0x1b0e2,30,53),(0x4d5f8,31,53),(0x56228,32,35),(0x3014b,32,43),(0x338c2,32,44),(0x2ad53,32,46),(0x23873,33,46),(0x4c2b7,34,49),(0x45e8be,35,48),(0x3869a3,35,52),(0x145ef6,36,47),(18566,39,49),(2237,39,51),(9544,39,53),(6790,40,49),(8782,40,50),(9036,40,51),(61875,40,52),(0x95aae,43,44),(0x6d23c,43,51),(0xb4fe3,45,46),(0x250fd5,46,49),(0x49065,46,52),(0x12b294,46,53),(0x1960b2,47,49),(0xf0692,50,51),(0xb190f,50,52),(0x28a88,50,53),(0x1cbdc,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68156,![1,0,2,1,3,-3,-2,-4,-2,-1,1,2,4]),(27807,![3,1,-2,-4,1,1,-2,-2,1,-1,4,-3,0]),(373,![28,7,-15,-40,7,14,-20,-19,14,-9,37,-28,4]),(74428,![0,4,-3,3,0,0,3,-1,0,-3,0,-2,2]),(76,![4,40,-28,27,-4,-2,28,-5,1,-31,-5,-20,23]),(515,![25,-29,4,20,2,-8,-3,2,40,-38,-5,8,-15])]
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
theorem conclusion : AffineWireTree.Solves t2023 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2023

namespace W113Vega13.C00.N2024
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2024
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2024.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,15293,0x1001200111001,[.raw 2 0x1f7f57d 10 0x12e0200040135020704]⟩,⟨2,0x3680c,0x100100121100,[.raw 2 0x37df75f 8 0x12b020134020a04]⟩,⟨2,22300,0x110100121100,[.raw 2 0x35df75f 8 0x12b020a04013402]⟩,⟨2,0x2d8e8,0x1001010111200,[.raw 2 0x1f7757f 8 0x130020135020004]⟩,⟨2,78341,0x1001010110021,[.raw 2 0x1f775fd 10 0x1340222040135020304]⟩,⟨2,35337,0x1001010111021,[.raw 2 0x1f7757d 10 0x1340222020306013502]⟩,⟨2,0x20599,0x110101000120,[.raw 2 0x35ddfdf 10 0x1350201340222020306]⟩,⟨2,0x3a2f4,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053114240a23041f021d021b020e0f0f]⟩,⟨2,26123,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13402012b020a04]⟩,⟨2,34690,0x1001011010021,[.raw 2 0x1f75dfd 10 0x1340201350222020306]⟩,⟨2,7243,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x12e02053114242823041f021d021b020e0f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2024.length) := [(1812,0,0),(1900,0,1),(2445,0,2),(1456,0,3),(3189,0,4),(2957,0,5),(1634,0,6),(2285,0,7),(2581,0,8),(2587,0,9),(2892,0,10),(2524,0,11),(1879,0,12),(0x286cf,0,36),(0x63bd2,0,43),(1300,1,1),(2539,1,2),(3596,1,3),(2133,1,4),(1901,1,5),(2398,1,6),(2953,1,7),(2037,1,8),(3091,1,9),(2704,1,10),(2818,1,11),(3309,1,12),(1493,2,2),(2609,2,3),(3053,2,4),(2473,2,5),(2376,2,6),(2030,2,7),(2274,2,8),(2306,2,9),(1913,2,10),(2646,2,11),(2330,2,12),(2685,3,3),(1556,3,4),(1390,3,5),(3522,3,6),(2756,3,7),(2492,3,8),(1933,3,9),(2108,3,10),(2609,3,11),(3205,3,12),(0x73fcc,3,13),(0x34f2c,3,34),(0x6443c6,3,35),(0x700c5b,3,36),(362,3,40),(0x34ac50,3,44),(21299,3,49),(1905,4,4),(2598,4,5),(1896,4,6),(1403,4,7),(2438,4,8),(2187,4,9),(2229,4,10),(3017,4,11),(1634,4,12),(23831,4,40),(1623,5,5),(2227,5,6),(2538,5,7),(2807,5,8),(2391,5,9),(2485,5,10),(2380,5,11),(1689,5,12),(1653,6,6),(2697,6,7),(2880,6,8),(2293,6,9),(2064,6,10),(2993,6,11),(2269,6,12),(0xd1058,6,34),(0xe2dff,6,36),(2022,7,7),(1994,7,8),(3312,7,9),(2633,7,10),(1503,7,11),(3450,7,12),(0x5233b,7,14),(1718,8,8),(1680,8,9),(2440,8,10),(2878,8,11),(1601,8,12),(1660,9,9),(2758,9,10),(1570,9,11),(3570,9,12),(0x5dead,9,49),(1877,10,10),(1940,10,11),(3457,10,12),(0x31f606,10,35),(0x254f3,10,40),(0xf8726,10,46),(0x12a135,10,50),(1261,11,11),(2075,11,12),(2078,12,12),(43516,13,14),(0x2241b,13,22),(0xaeec0,13,46),(0x5e91a,13,52),(0x4a301,14,35),(0x5ffb4,14,43),(0x9776d,14,46),(12596,15,22),(0x5be0b,21,34),(0x37548,21,35),(0x5d827,22,35),(0x6688c,22,36),(56579,22,43),(0x2a73d,22,46),(0x19e60,22,49),(95538,23,34),(251,26,40),(0x213d4,27,49),(0x2b186,28,35),(0xa61f9,28,36),(0x71834,28,46),(0xe308d,29,35),(0x4670e,29,46),(9004,29,49),(8714,31,51),(0x3e248,32,34),(84716,32,35),(10036,32,50),(4695,33,40),(0xa37e5,34,44),(0x136238,34,48),(0x2a640,34,51),(0xbc1df,34,52),(0x3850bc,35,48),(0x3494ae,35,52),(5529,40,44),(33028,40,48),(18309,40,52),(9455,40,53),(0xef296,43,44),(0x42b57,43,52),(0xa0532,44,46),(0xb6428,45,46),(0xadd73,46,46),(0x141e3e,46,48),(0x21016c,46,49),(0x9aa45,46,52),(0xa0600,47,49),(0x71727,47,51),(77850,49,50),(0x30998,50,51),(0x2cc5c,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(137,![40,-15,-10,-33,18,22,-17,-15,19,-16,11,-8,-24]),(8977,![4,0,-1,3,0,0,-1,3,-1,1,-1,-1,0]),(349,![3,9,-22,-40,10,-17,1,10,-12,37,3,-8,18]),(655,![14,9,24,7,40,-28,-28,-38,-24,1,15,21,21]),(454,![19,33,-12,13,-2,-3,20,-20,12,-40,-4,-33,22]),(884,![14,11,1,38,-8,-13,-7,40,-25,22,-9,-13,22]),(527,![1,20,-20,-28,-9,23,16,-1,21,-15,-6,-40,-20]),(539,![6,-23,17,-40,25,16,-14,0,-12,16,-21,11,-28]),(1944,![18,4,-40,-8,25,-23,31,-1,-8,17,-10,9,7]),(12,![6,0,-13,-34,-15,9,-26,33,-23,40,39,-25,38])]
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
theorem conclusion : AffineWireTree.Solves t2024 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2024

namespace W113Vega13.C00.N2025
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2025
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2025.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4ec46,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020133020a020706]⟩,⟨2,3773,0x1000110121100,[.raw 2 0x1fd775f 10 0x1300224040133020a04]⟩,⟨2,0x293d0,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,0x19304,0x101001020011,[.raw 2 0x377dff5 10 0x1330201300224020a06]⟩,⟨2,39658,0x101001010021,[.raw 2 0x377ddfd 12 0x1330201320224020a020308]⟩,⟨2,82280,0x110101011021,[.raw 2 0x35ddd7d 12 0x1330224020a020308013202]⟩,⟨2,0x26f56,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053114240a23041f021d021b020e0f0f]⟩,⟨2,36254,0x1001010101120,[.raw 2 0x1f7775f 12 0x13202030401330224020a06]⟩,⟨2,24243,0x110201000111,[.raw 2 0x35fdfd5 10 0x12f020a04012e020704]⟩,⟨2,59504,0x110211000111,[.raw 2 0x35f5fd5 19 0x53114240a23041f021d021b020e0f0f012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2025.length) := [(7148,0,0),(14334,0,1),(14511,0,2),(14353,0,3),(14421,0,4),(13996,0,5),(14218,0,6),(13949,0,7),(13944,0,8),(13914,0,9),(14380,0,10),(14259,0,11),(14948,0,12),(0x32a1f,0,35),(7151,1,1),(14354,1,2),(14254,1,3),(14464,1,4),(14054,1,5),(14279,1,6),(14154,1,7),(14116,1,8),(14116,1,9),(14368,1,10),(14282,1,11),(14535,1,12),(6946,2,2),(14363,2,3),(14426,2,4),(14233,2,5),(14249,2,6),(14366,2,7),(14230,2,8),(14336,2,9),(14208,2,10),(14390,2,11),(14151,2,12),(7168,3,3),(14359,3,4),(14208,3,5),(14316,3,6),(14058,3,7),(14122,3,8),(14089,3,9),(0xb00c7,3,10),(14123,3,11),(0x35077f,3,12),(0x13115e,3,13),(0x568ce,3,14),(0x6844d,3,32),(0x22f217,3,44),(0x4a51e,3,45),(0x25c3ef,3,46),(0x21a49a,3,51),(7196,4,4),(14107,4,5),(14229,4,6),(14013,4,7),(13927,4,8),(14047,4,9),(14393,4,10),(14070,4,11),(14738,4,12),(57314,4,40),(7224,5,5),(14196,5,6),(14485,5,7),(14467,5,8),(14444,5,9),(14088,5,10),(14523,5,11),(14008,5,12),(7131,6,6),(14225,6,7),(14238,6,8),(14201,6,9),(14265,6,10),(14393,6,11),(14354,6,12),(23694,6,16),(0x73911,6,34),(7250,7,7),(14545,7,8),(14475,7,9),(14134,7,10),(14410,7,11),(13848,7,12),(70699,7,40),(0x34b5e,7,46),(7245,8,8),(14470,8,9),(14123,8,10),(14564,8,11),(14060,8,12),(7219,9,9),(14093,9,10),(14514,9,11),(13994,9,12),(7157,10,10),(14362,10,11),(14508,10,12),(0x95d84,10,31),(8987,10,39),(0x2c3cc,10,40),(0x23340c,10,46),(0xca85f,10,50),(0x18b03f,10,51),(6888,11,11),(13703,11,12),(0x3e4f26,11,35),(7204,12,12),(0x2bc700,12,35),(0x2d833,12,48),(5632,13,40),(0x40e51,13,51),(0x63e75,14,35),(0x8c0c7,14,36),(0x5b550,14,44),(50948,15,35),(0x7c997,21,35),(59958,21,50),(9869,22,30),(0x32718,22,35),(0x6a51a,22,36),(2604,22,39),(13286,22,45),(4893,22,50),(52053,23,46),(1559,25,39),(2560,25,40),(0x8f80b,26,35),(0xc13a6,28,36),(0x4a92d,28,46),(1505,29,30),(0x1c20c,30,31),(25858,30,51),(86900,31,31),(52353,31,32),(0xa0e16,31,35),(0x1d746e,31,36),(0x6758b,31,46),(0xe6550,32,36),(149,32,43),(0x8d278,32,46),(0x1b4b7,32,51),(0x113607,33,35),(0xcde81,34,45),(82844,35,38),(51925,35,42),(0x3366e,35,47),(0xa5081,36,43),(0x3d67b0,36,51),(5309,38,44),(22603,39,44),(39203,40,45),(6873,40,48),(11628,40,49),(13454,40,51),(0x135c92,44,44),(15437,44,47),(0x3df59,45,50),(0xc4411,45,51),(0x23c93e,46,49),(0xbd8f9,46,51),(0x5dfb6,47,49),(0x66484,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(418,![8,0,-1,-8,-5,18,6,12,18,17,2,-32,-40]),(667,![16,9,0,14,19,-23,0,-24,-23,-23,10,2,40]),(1684,![28,10,-40,17,11,-1,-4,11,-1,6,-12,11,-14]),(0x2318f,![1,-3,3,4,0,1,-2,1,1,-3,0,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t2025 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2025

namespace W113Vega13.C00.N2028
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2028
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2028.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x63768,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020132020a020706]⟩,⟨2,0x19d31,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e02012f020a020706]⟩,⟨2,30441,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,0x3f044,0x1001010111002,[.raw 2 0x1f7757f 8 0x13302012f020a04]⟩,⟨2,0x1cb7e,0x101001020011,[.raw 2 0x377dff5 10 0x1320201300224020a06]⟩,⟨2,40421,0x110211000111,[.raw 2 0x35f5fd5 10 0x12f020a020706012e02]⟩,⟨2,40216,0x110101000112,[.raw 2 0x35ddfd7 8 0x12f020a04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2028.length) := [(50304,0,0),(0x18cf5,0,1),(0x1899d,0,2),(0x18837,0,3),(0x18a38,0,4),(0x188a7,0,5),(0x18d96,0,6),(0x18bda,0,7),(0x1883b,0,8),(0x18d9f,0,9),(0x18bd5,0,10),(0x189ca,0,11),(0x18b9b,0,12),(50202,1,1),(0x18bb8,1,2),(0x18a80,1,3),(0x18b37,1,4),(0x18c72,1,5),(0x187a7,1,6),(0x188f9,1,7),(0x18c4a,1,8),(0x18808,1,9),(0x18976,1,10),(0x18a6f,1,11),(0x1892c,1,12),(50424,2,2),(0x18b25,2,3),(0x18975,2,4),(0x18a61,2,5),(0x18bb2,2,6),(0x18bd5,2,7),(0x18aba,2,8),(0x18adc,2,9),(0x189a2,2,10),(0x18ab0,2,11),(0x189ba,2,12),(49962,3,3),(0x18a5a,3,4),(0x18a22,3,5),(0x18cf9,3,6),(0x18aed,3,7),(0x18a25,3,8),(0x18e34,3,9),(0x18d62,3,10),(0x189c0,3,11),(0x18a2a,3,12),(0x891d81,3,35),(0x106524,3,36),(0x3c4707,3,44),(0x73a57,3,51),(50492,4,4),(0x18a30,4,5),(0x18b4f,4,6),(0x18b14,4,7),(0x18a19,4,8),(0x18ba4,4,9),(0x18acf,4,10),(0x189f8,4,11),(0x18a6f,4,12),(50131,5,5),(0x18cb3,5,6),(0x18aea,5,7),(0x187a5,5,8),(0x18bfa,5,9),(0x18c01,5,10),(0x18b55,5,11),(0x18d3a,5,12),(49924,6,6),(0x18856,6,7),(0x18ccc,6,8),(99840,6,9),(0x1886f,6,10),(0x18b1c,6,11),(0x1896f,6,12),(50296,7,7),(0x18ae6,7,8),(0x1884d,7,9),(0x18a5b,7,10),(0x18b30,7,11),(0x18acd,7,12),(97652,7,39),(0x1a00f,7,40),(0x35a572,7,49),(0x20a3b3,7,51),(50165,8,8),(0x18beb,8,9),(0x18c1d,8,10),(0x18b76,8,11),(0x18d36,8,12),(49891,9,9),(0x1884c,9,10),(0x18b6a,9,11),(0x18a74,9,12),(0x92247,9,45),(50270,10,10),(0x18ab3,10,11),(0x189a6,10,12),(0x4b3bb,10,14),(0x1fbb8,10,39),(87169,10,40),(0x1072f5,10,46),(0xaa0cb,10,47),(0x114607,10,50),(0x52dcc,10,51),(50414,11,11),(0x1892f,11,12),(50100,12,12),(0x1d1af9,12,35),(923,13,22),(0xd98fb,13,35),(0x8b201,13,49),(0x32b85,13,50),(0x25de8,13,51),(17099,14,22),(14453,14,25),(0xa5ac4,14,44),(0x21c47,14,45),(0x83a91,14,48),(11252,14,50),(0xfaaef,15,35),(0x1967b,15,49),(19782,16,32),(27783,16,51),(62403,21,48),(0x8c9ac,22,35),(0xffb17,22,36),(0x20de6,22,44),(0x1eca6,22,45),(0xb6096,24,34),(0x3ed70,25,34),(5400,25,38),(1630,25,39),(3121,25,43),(0x35bc6,25,46),(0x6d39a,27,34),(7517,27,45),(77584,29,46),(0x175866,32,36),(0x5323c,32,44),(0x8b951,32,46),(0x1eb26,32,49),(0x119d68,34,50),(0xfe16b,35,35),(26072,35,38),(18664,35,39),(0xf5242,35,45),(0x82808,35,46),(0xa9361,35,48),(0xc22de,35,50),(0x1bb04e,35,51),(0x3446d,36,43),(0x85f2b,36,48),(0x213741,36,50),(0x54f8c,36,51),(0x7ddfa,37,50),(11781,40,45),(28727,40,48),(5503,41,50),(99627,43,47),(0x98899,44,46),(0x517b0,44,47),(0xee161,44,48),(0x119400,45,50),(0x2772a,45,51),(0x1ed124,46,48),(0x9451f,46,50),(0x23a6b,47,48),(0xea59c,49,50),(0xb8ffa,49,51),(21493,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(976,![1,10,3,30,5,-29,-6,-11,-29,-23,-4,22,40]),(810,![0,29,-37,40,-14,4,13,30,4,0,-32,-7,-15]),(0x1c44a,![1,-1,-4,1,3,0,-1,-1,0,2,2,-1,1]),(1085,![12,-8,-40,7,29,-2,-12,-8,-2,17,21,-9,7]),(119,![28,-27,5,25,8,25,-40,-16,25,-39,-22,3,-14])]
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
theorem conclusion : AffineWireTree.Solves t2028 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2028

namespace W113Vega13.C00.N2029
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2029
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2029.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x64470,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c020132020a020706]⟩,⟨2,0x1a10b,0x101001020011,[.raw 2 0x377dff5 10 0x1320201300224020a06]⟩,⟨2,29054,0x111001020011,[.raw 2 0x357dff5 10 0x132020a040130022404]⟩,⟨2,54558,0x110201000110,[.raw 2 0x35fdfd7 10 0x13302012e0207020006]⟩,⟨2,33462,0x110101000210,[.raw 2 0x35ddff7 8 0x133020130020004]⟩,⟨2,68604,0x110211000111,[.raw 2 0x35f5fd5 10 0x1330207020006012e02]⟩,⟨2,63989,0x1001210111001,[.raw 2 0x1f7757d 10 0x12e0207020006013302]⟩,⟨2,76226,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e0201330207020006]⟩,⟨2,93298,0x1001010111201,[.raw 2 0x1f7757d 8 0x130020004013302]⟩,⟨2,63311,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2029.length) := [(34625,0,0),(66519,0,1),(67392,0,2),(67574,0,3),(67812,0,4),(68230,0,5),(66911,0,6),(68101,0,7),(68190,0,8),(67506,0,9),(67240,0,10),(67577,0,11),(66959,0,12),(21022,0,40),(34359,1,1),(68536,1,2),(67406,1,3),(67236,1,4),(67053,1,5),(67693,1,6),(66886,1,7),(67173,1,8),(67373,1,9),(67438,1,10),(67327,1,11),(67650,1,12),(34741,2,2),(67398,2,3),(67038,2,4),(67551,2,5),(67145,2,6),(66510,2,7),(67694,2,8),(66800,2,9),(66756,2,10),(67036,2,11),(67012,2,12),(33757,3,3),(67480,3,4),(67946,3,5),(67761,3,6),(67760,3,7),(67905,3,8),(67746,3,9),(67560,3,10),(67366,3,11),(67138,3,12),(0x1a8485,3,47),(33796,4,4),(67924,4,5),(67611,4,6),(68060,4,7),(67920,4,8),(67942,4,9),(67640,4,10),(67513,4,11),(67186,4,12),(0x29c8f,4,22),(33647,5,5),(67215,5,6),(67377,5,7),(67266,5,8),(67045,5,9),(67581,5,10),(68201,5,11),(68447,5,12),(33924,6,6),(67502,6,7),(67173,6,8),(67538,6,9),(67819,6,10),(68117,6,11),(68290,6,12),(0x1cc495,6,34),(34139,7,7),(67331,7,8),(67790,7,9),(68110,7,10),(68190,7,11),(68117,7,12),(0x1ead1f,7,22),(47451,7,31),(0x406f4,7,32),(0x366e82,7,50),(33604,8,8),(67002,8,9),(67540,8,10),(68151,8,11),(68374,8,12),(33921,9,9),(67988,9,10),(68129,9,11),(68691,9,12),(0x321e76,9,36),(33956,10,10),(67880,10,11),(67630,10,12),(41231,10,22),(9497,10,39),(96813,10,40),(0x3a42ac,10,46),(0xf4890,10,47),(0x8ca85,10,49),(33470,11,11),(66515,11,12),(33113,12,12),(0x43b58a,12,48),(40241,13,22),(0x138207,13,35),(0xe6f6e,13,49),(0x80223,13,50),(0xece87,14,35),(0x1b8cd,14,44),(37326,16,31),(19759,16,32),(0x9903b,16,35),(2838,21,43),(47090,21,46),(29088,21,49),(22118,22,25),(74604,22,32),(0xecb5c,22,35),(7722,22,40),(0x78c9d,22,44),(8180,22,46),(0x37a59,22,48),(0x3a3a8,22,49),(32369,25,40),(0x231ea,25,48),(0x32213,25,49),(0x28d7a,25,50),(0x108980,26,35),(0x6171f,29,35),(0x2376d,31,34),(0x50e24,31,35),(0xc0f96,31,36),(0x1c133,31,43),(0x6ba21,31,46),(0x43cfc,31,49),(34174,32,34),(0xc21e4,32,46),(0x23642,33,35),(12112,33,49),(59859,34,40),(0x186200,35,44),(0x270014,35,46),(29934,35,49),(0x2f8eb6,35,50),(0x4f2919,35,51),(13495,36,38),(0xe62d5,36,48),(0x25a675,36,50),(0x19fc42,36,51),(5902,39,44),(3984,39,48),(419,40,40),(49549,40,44),(59800,40,48),(0xf4efb,43,44),(70190,43,47),(0x3b73c,44,48),(0xef0c6,46,48),(0x2fbd5d,46,50),(0x28c5b,47,48),(41047,49,49),(0x5fb3d,49,50),(0x930cc,49,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(182,![6,-1,5,10,6,-21,-21,-11,-21,-20,-7,36,40]),(1425,![13,-8,4,14,19,-23,0,-14,-23,-19,15,8,40]),(1550,![40,-18,12,2,4,10,-20,1,10,-14,-12,2,-10]),(2742,![14,-17,-40,-2,13,-2,0,36,-2,18,21,13,-2]),(4580,![11,12,1,-15,4,-8,-28,-2,-8,40,-14,-26,22])]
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
theorem conclusion : AffineWireTree.Solves t2029 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2029

namespace W113Vega13.C00.N2035
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2035
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2035.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,5131,0x1001210111001,[.raw 2 0x1f7757d 16 0x1350133012e02000801370133013106]⟩,⟨2,0x88aa3,0x1000200110100,[.raw 2 0x1fff5df 12 0x13602013501330131020908]⟩,⟨2,43508,0x110101011201,[.raw 2 0x35ddd7d 8 0x134020004013302]⟩,⟨2,68289,0x1001010111200,[.raw 2 0x1f7757f 25 0x130020a3705360a310a2f0a22021f021d02160215020e1915]⟩,⟨2,0x25277,0x1001010111201,[.raw 2 0x1f7757d 12 0x13002000401370133013106]⟩,⟨2,40796,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12e0205370532052f0a22041f021b0219020d0f11]⟩,⟨2,70429,0x110101000210,[.raw 2 0x35ddff7 12 0x13701330131060130020004]⟩,⟨2,57546,0x110201000110,[.raw 2 0x35fdfd7 16 0x137013301310601350133012e020008]⟩,⟨2,2338,0x1001200111001,[.raw 2 0x1f7f57d 14 0x12e020004013701350233013108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2035.length) := [(4204,0,0),(9760,0,1),(10722,0,2),(10384,0,3),(9785,0,4),(10812,0,5),(10703,0,6),(10243,0,7),(10816,0,8),(10566,0,9),(9767,0,10),(10283,0,11),(8501,0,12),(5037,1,1),(10648,1,2),(9904,1,3),(9677,1,4),(10446,1,5),(10143,1,6),(9381,1,7),(10422,1,8),(8616,1,9),(11179,1,10),(9677,1,11),(10789,1,12),(4799,2,2),(10320,2,3),(10373,2,4),(9748,2,5),(10326,2,6),(10620,2,7),(9691,2,8),(10778,2,9),(9859,2,10),(10103,2,11),(10015,2,12),(0xfa024,2,51),(4601,3,3),(10333,3,4),(9924,3,5),(10217,3,6),(9074,3,7),(9946,3,8),(9042,3,9),(10967,3,10),(9689,3,11),(11363,3,12),(4564,4,4),(10725,4,5),(10233,4,6),(10580,4,7),(10722,4,8),(9149,4,9),(11214,4,10),(9804,4,11),(10418,4,12),(4909,5,5),(9734,5,6),(9819,5,7),(9822,5,8),(11053,5,9),(9405,5,10),(10363,5,11),(9953,5,12),(4818,6,6),(10130,6,7),(9735,6,8),(9853,6,9),(10147,6,10),(10235,6,11),(11034,6,12),(5081,7,7),(9816,7,8),(10211,7,9),(10368,7,10),(10534,7,11),(10303,7,12),(0x50f89,7,29),(0x5936ba,7,49),(4926,8,8),(11063,8,9),(9438,8,10),(10406,8,11),(9921,8,12),(5349,9,9),(10095,9,10),(10681,9,11),(8621,9,12),(4601,10,10),(10400,10,11),(10844,10,12),(5102,11,11),(9256,11,12),(0x1b9814,11,54),(5847,12,12),(91702,13,25),(0x1e5b54,13,35),(0xab6fd,13,46),(0x87a9f,13,54),(0xa461f,14,34),(22461,14,51),(0x640a2,14,54),(0x5b3bd,15,35),(0x2820e,16,35),(0xd8489,18,35),(0x95bf1,20,35),(99525,20,51),(19948,21,51),(15753,22,40),(26928,22,51),(0x25a08,23,35),(20995,23,43),(30409,24,40),(0x4b610,24,49),(0x6426f,25,34),(3818,25,40),(87641,25,43),(86803,25,46),(28466,26,40),(0x5fcee,27,51),(35303,29,40),(0x48fae,29,49),(0x2f59f,29,53),(17160,31,40),(0x29766,31,49),(0x36aa7,31,51),(0x389a1,32,49),(0x79f23,34,47),(0x4ddbee,34,48),(0x3b083f,34,49),(0x1f5d6e,35,36),(52718,35,39),(42789,35,41),(0xc8106,35,46),(0x213fb9,35,49),(0xdcfb7,35,54),(5305,40,43),(33991,40,48),(15728,40,53),(0x1c1d8,40,55),(0x2dba7,43,45),(0x74460,43,46),(31246,43,49),(0xd98cb,43,50),(0x37af8,43,55),(0x4d43c,45,46),(0x33ee6,46,46),(0x86e03,46,53),(0x23476e,46,54),(0xde0b9,49,53),(0x3acd08,49,55),(0xaddd8,50,51),(0xbde74,50,54),(0xbc2be,51,52),(0x1d71de,51,55),(0xa8e7c,54,54),(31078,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(219,![12,29,-13,40,8,-10,-19,26,-10,28,-36,17,-8]),(1206,![6,-38,-15,-17,15,-1,3,40,-1,24,0,-4,24]),(450,![27,-18,0,-16,-18,12,-7,6,12,35,-18,10,-40]),(25458,![4,-4,3,-2,-3,0,0,-1,0,-3,0,-2,3]),(992,![40,14,-23,-16,28,-23,-19,-20,-23,24,0,-3,21]),(57649,![1,4,-1,3,-4,1,-1,-4,1,-1,-1,-1,0]),(74497,![1,1,-1,0,0,1,-2,1,1,3,0,1,-4]),(1613,![7,14,-14,-3,3,8,-16,11,8,32,-1,9,-40]),(54666,![3,-1,0,1,4,-2,-2,2,-2,1,0,-1,1]),(155,![17,40,-39,40,-10,9,-14,-21,9,-1,-26,-38,22]),(1036,![8,13,-29,10,-18,13,11,27,13,34,10,-17,-40]),(23222,![4,-2,1,-2,-3,1,-2,0,1,-1,1,0,1]),(508,![40,-19,7,-15,-32,11,-19,3,11,-10,15,-1,6]),(4926,![4,1,-2,-2,2,-1,1,0,-1,2,-4,1,0]),(349,![40,7,-15,-21,18,-13,7,4,-13,16,-38,9,4]),(974,![9,25,-20,14,-4,9,-13,-40,9,-4,-7,-26,12])]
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
theorem conclusion : AffineWireTree.Solves t2035 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2035

namespace W113Vega13.C00.N2038
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2038
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2038.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x491d1,0x1001010111002,[.raw 2 0x1f7757f 8 0x13902012f020a04]⟩,⟨2,81434,0x1001010112001,[.raw 2 0x1f775fd 10 0x1390201340133013106]⟩,⟨2,0x2832f,0x1000200110100,[.raw 2 0x1fff5df 12 0x13602013501330131020908]⟩,⟨2,98844,0x1000210110100,[.raw 2 0x1ff75df 12 0x13601350133060131020904]⟩,⟨2,0x20186,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,0x367bd,0x1000100210100,[.raw 2 0x1fdfddf 14 0x13602013501330131022302090a]⟩,⟨2,967,0x110101002110,[.raw 2 0x35ddfd7 10 0x1340133013106013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2038.length) := [(15870,0,0),(31908,0,1),(31932,0,2),(31796,0,3),(31795,0,4),(31837,0,5),(31788,0,6),(31730,0,7),(31809,0,8),(31786,0,9),(31783,0,10),(31797,0,11),(31712,0,12),(15996,1,1),(31980,1,2),(31812,1,3),(31745,1,4),(31674,1,5),(31850,1,6),(31874,1,7),(31654,1,8),(31734,1,9),(31839,1,10),(31829,1,11),(31968,1,12),(61692,1,35),(15821,2,2),(31761,2,3),(31758,2,4),(31923,2,5),(31812,2,6),(31931,2,7),(31876,2,8),(31958,2,9),(31902,2,10),(31679,2,11),(31651,2,12),(15918,3,3),(31832,3,4),(31884,3,5),(31786,3,6),(31781,3,7),(31897,3,8),(31866,3,9),(31816,3,10),(31773,3,11),(31679,3,12),(0x11d959,3,46),(15921,4,4),(31827,4,5),(31835,4,6),(31815,4,7),(31825,4,8),(31809,4,9),(31830,4,10),(31860,4,11),(31843,4,12),(15872,5,5),(31830,5,6),(31829,5,7),(31736,5,8),(31695,5,9),(31773,5,10),(31916,5,11),(32065,5,12),(15900,6,6),(31762,6,7),(31870,6,8),(31860,6,9),(31805,6,10),(31795,6,11),(31700,6,12),(15897,7,7),(31811,7,8),(31774,7,9),(31748,7,10),(31773,7,11),(31800,7,12),(0x7618d,7,40),(0x51910,7,46),(0x8bc8e,7,47),(0x8d943,7,49),(15875,8,8),(31751,8,9),(31810,8,10),(31954,8,11),(32045,8,12),(15848,9,9),(31793,9,10),(31943,9,11),(31986,9,12),(15889,10,10),(31832,10,11),(31802,10,12),(16965,10,29),(15875,11,11),(31583,11,12),(0x24ee22,11,35),(15697,12,12),(46325,13,13),(0x1f7e3,13,14),(38385,13,29),(0x25a62,13,34),(0x12cf76,13,35),(12461,13,40),(0x23888,13,47),(0x5d9ec,13,49),(0xab26a,13,54),(0x2bbcf,13,55),(0xdb22b,13,56),(26526,13,57),(0x3bf60,14,54),(0x6d349,15,51),(0x2f9cb,16,35),(19412,22,40),(0x19e46,22,57),(0x60da2,23,51),(57202,24,51),(10545,25,40),(75058,25,56),(0xe0581,26,35),(12780,27,40),(0x6b83e,27,51),(0x42c67,29,29),(41994,29,40),(0x71747,29,46),(0x1af78,29,49),(0xccc57,29,51),(42793,29,53),(0x1fd6b,29,55),(0x376c1,30,51),(11968,31,40),(0x16d308,31,51),(0x1eabe,35,39),(93862,35,40),(0xefbaf,35,45),(0x39c8b4,35,46),(0x2e69a6,35,52),(0x256e5e,35,55),(0x7e05c,35,56),(0x1066af,35,57),(0x146607,36,51),(0x3c4271,36,56),(80294,40,48),(66129,40,52),(0x1a09c,40,54),(3304,41,51),(85043,43,45),(0x12c186,43,46),(0x2effb,43,49),(0x1c23f,43,50),(0x72d88,43,53),(33257,45,45),(0x81aa1,45,46),(0x2373c,45,49),(70245,45,54),(0x22fe5,45,57),(0x33537,46,46),(0x157599,46,48),(0x8f05b,46,57),(78774,47,50),(0x1e1f0,47,53),(0x1a9b2,48,49),(0x470bf,49,52),(0x577862,49,53),(0x2155c2,49,54),(91015,50,54),(0x53eae,50,56),(0x75335,54,54),(0x3026e,54,55),(0x859f0,54,56),(0x90587,55,57),(0x27a13,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1e89c,![3,-4,2,-3,-2,0,0,0,0,2,-1,1,-2]),(570,![2,-13,23,10,-2,-20,6,0,-20,-20,-4,18,40])]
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
theorem conclusion : AffineWireTree.Solves t2038 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2038

namespace W113Vega13.C00.N2039
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2039
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2039.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,81356,0x1001010111201,[.raw 2 0x1f7757d 8 0x130020004013902]⟩,⟨2,0x29c42,0x1001010111021,[.raw 2 0x1f7757d 8 0x137020404013902]⟩,⟨2,0x28b1b,0x1000200110100,[.raw 2 0x1fff5df 12 0x13602013501330131020908]⟩,⟨2,0x1929d,0x1000210110100,[.raw 2 0x1ff75df 12 0x13601350133060131020904]⟩,⟨2,0x28715,0x1001010111200,[.raw 2 0x1f7757f 8 0x130020139020004]⟩,⟨2,13718,0x1001200111000,[.raw 2 0x1f7f57f 27 0x12e0205390a3605350532052f0a230a22081f061b0219040d1e17]⟩,⟨2,54239,0x110201000110,[.raw 2 0x35fdfd7 25 0x1390214370f360a35052f0128021f061d041a081802162315]⟩,⟨2,0x3b9ef,0x1000100210100,[.raw 2 0x1fdfddf 14 0x13602013501330131022302090a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2039.length) := [(851,0,0),(1398,0,1),(1911,0,2),(907,0,3),(2291,0,4),(1456,0,5),(2447,0,6),(1918,0,7),(1470,0,8),(2305,0,9),(2008,0,10),(2194,0,11),(2412,0,12),(1164,1,1),(1469,1,2),(1845,1,3),(2331,1,4),(1926,1,5),(1977,1,6),(1696,1,7),(1832,1,8),(2101,1,9),(2158,1,10),(1548,1,11),(1598,1,12),(1105,2,2),(1690,2,3),(1764,2,4),(1814,2,5),(1898,2,6),(1720,2,7),(1691,2,8),(1848,2,9),(1841,2,10),(2467,2,11),(1986,2,12),(529,3,3),(2762,3,4),(1623,3,5),(2550,3,6),(1918,3,7),(1664,3,8),(2480,3,9),(2147,3,10),(2029,3,11),(1824,3,12),(0x4dae37,3,35),(0xd7246,3,53),(644,4,4),(2231,4,5),(1326,4,6),(1967,4,7),(2277,4,8),(1432,4,9),(1735,4,10),(1367,4,11),(1591,4,12),(0x359c06,4,55),(908,5,5),(2107,5,6),(1895,5,7),(1851,5,8),(2057,5,9),(1950,5,10),(1882,5,11),(1767,5,12),(720,6,6),(1935,6,7),(2151,6,8),(1488,6,9),(1697,6,10),(1659,6,11),(1777,6,12),(978,7,7),(1941,7,8),(1897,7,9),(1894,7,10),(1914,7,11),(1892,7,12),(2176,7,39),(0x556b1,7,40),(0x1084de,7,49),(941,8,8),(2123,8,9),(1992,8,10),(1922,8,11),(1795,8,12),(756,9,9),(1741,9,10),(1567,9,11),(1735,9,12),(912,10,10),(1584,10,11),(1748,10,12),(0xa5462,10,13),(62163,10,40),(0x26115,10,43),(0xed99a,10,55),(1188,11,11),(1888,11,12),(0x36751,11,50),(1129,12,12),(0x16ac9e,12,35),(72688,13,13),(9960,13,25),(38485,13,29),(0xfc651,13,35),(0x20d21,13,53),(0xba057,13,54),(0x53731,13,55),(0xe0118,13,56),(14045,14,54),(0x48e0e,15,35),(17372,15,56),(0x48daa,16,35),(0xd5c08,17,35),(76596,19,35),(0x7e534,20,35),(7483,22,40),(4080,24,40),(13337,25,40),(81431,25,43),(11985,27,40),(0xd773b,27,51),(84357,28,51),(0x29aca,29,29),(54467,29,40),(0x60d22,29,43),(0x3708b,29,46),(0x71a35,29,55),(18076,30,51),(32084,31,40),(0xc5296,31,51),(0x734f3,34,45),(0xf0265,34,53),(88305,34,55),(0xe26bb,34,56),(65309,35,40),(0xc46ea,35,45),(0xe2b91,35,46),(0x1d4e71,35,55),(0xb9fc8,35,56),(970,39,51),(0x18838,40,48),(17325,40,53),(82398,40,54),(0xd78bf,43,46),(0x8d775,43,50),(0x7e7ae,43,51),(0x748bf,43,53),(0x9d247,45,46),(0x12169a,46,48),(0xecbd4,46,56),(0x50879,47,50),(42201,48,49),(0x2095ab,48,55),(0x243cdb,49,53),(0x28b2c,49,54),(0x5a5ef,50,50),(0x45305,50,51),(0x48ba7,50,54),(0x97b25,50,56),(0xb0416,50,57),(0x6d5b8,51,55),(2718,52,55),(0x511f9,53,55),(0x1c6134,53,56),(30944,54,54),(0xf9180,54,55),(0x1b71f9,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1969d,![2,-2,1,-2,-1,1,-1,0,1,3,1,-1,-4]),(611,![29,-40,34,-19,-24,-13,0,0,-13,-8,-13,39,27]),(768,![32,11,5,40,-35,14,-29,0,14,-25,-11,-13,-7]),(416,![40,-1,-32,-12,2,-11,4,0,-11,8,10,-35,36])]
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
theorem conclusion : AffineWireTree.Solves t2039 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2039

namespace W113Vega13.C00.N2040
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2040
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2040.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x69aec,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020138020904]⟩,⟨2,95256,0x1000210110100,[.raw 2 0x1ff75df 12 0x13801360130060131020904]⟩,⟨2,55682,0x1001200111001,[.raw 2 0x1f7f57d 12 0x12e02000401380134013306]⟩,⟨2,79501,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,0x26768,0x1001010100120,[.raw 2 0x1f777df 8 0x133020131020404]⟩,⟨2,51022,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e020a3805360220021f021b021a020e0f0f]⟩,⟨2,92762,0x1001210111000,[.raw 2 0x1f7757f 12 0x1350133012e06012f020a04]⟩,⟨2,35357,0x110211000111,[.raw 2 0x35f5fd5 19 0xa3805360220021f021b021a020e0f0f012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2040.length) := [(12004,0,0),(23243,0,1),(23602,0,2),(23439,0,3),(23315,0,4),(23885,0,5),(23803,0,6),(23673,0,7),(23869,0,8),(23684,0,9),(23512,0,10),(23569,0,11),(23593,0,12),(0xd60a7,0,55),(11822,1,1),(23457,1,2),(23550,1,3),(23732,1,4),(23890,1,5),(23806,1,6),(23766,1,7),(23946,1,8),(24217,1,9),(23713,1,10),(23694,1,11),(23034,1,12),(11881,2,2),(23816,2,3),(23805,2,4),(23671,2,5),(23719,2,6),(23665,2,7),(23753,2,8),(23616,2,9),(23576,2,10),(23675,2,11),(23595,2,12),(12231,3,3),(23910,3,4),(23525,3,5),(23880,3,6),(24216,3,7),(23475,3,8),(23759,3,9),(23685,3,10),(23766,3,11),(23384,3,12),(27451,3,13),(59936,3,40),(0x473f2a,3,51),(0x231f7a,3,54),(11738,4,4),(23767,4,5),(23940,4,6),(24152,4,7),(23765,4,8),(24123,4,9),(23595,4,10),(23642,4,11),(22794,4,12),(0x501e84,4,35),(11701,5,5),(23370,5,6),(23292,5,7),(23411,5,8),(23150,5,9),(23753,5,10),(23687,5,11),(24365,5,12),(11742,6,6),(23580,6,7),(23332,6,8),(23255,6,9),(23735,6,10),(23714,6,11),(24276,6,12),(0x46923,6,43),(11931,7,7),(23276,7,8),(23291,7,9),(23853,7,10),(23820,7,11),(24162,7,12),(11694,8,8),(23194,8,9),(23711,8,10),(23645,8,11),(24367,8,12),(11529,9,9),(23968,9,10),(23823,9,11),(24597,9,12),(75577,9,43),(11842,10,10),(23651,10,11),(23359,10,12),(11823,11,11),(23484,11,12),(0x1a453,11,35),(0x1ff85d,11,54),(11068,12,12),(0x5fe5b0,12,35),(68120,13,25),(0x94f52,13,35),(0xdb079,13,46),(0xba073,13,48),(0x33324,13,52),(0x27871,14,43),(0x53685,14,54),(0x1b307,14,55),(0x36bd8,15,49),(0x8a520,16,48),(0x37df8,17,35),(0x2f944,18,46),(26109,22,40),(0x30e68,22,49),(0x2a6cb,22,51),(0x3b98e,22,55),(3398,24,40),(84551,24,51),(0x2c68e,25,46),(0x2e5b9,25,51),(28626,26,46),(0xa78f6,26,49),(0x5618e,27,35),(0x55abb,29,46),(0x6b298,29,56),(0x78683,31,35),(11037,31,40),(0xf52d8,31,51),(2848,32,40),(0x468ad,32,51),(5596,33,40),(0x40d9c,33,49),(38362,33,55),(0xeab3f,34,45),(53876,35,39),(0x1984b,35,42),(21366,35,47),(2618,38,54),(17837,40,43),(10086,40,44),(90907,40,48),(8214,40,52),(36825,40,53),(0xb3fc9,43,46),(0x819ce,43,47),(0x5faf3,43,49),(70862,43,50),(0x653aa,43,55),(0x179b99,44,50),(0xf7be0,45,46),(53156,45,50),(73223,45,56),(93279,46,46),(0x4fcca,46,48),(0xc1117,46,54),(0x7ff7f,47,50),(9429,48,51),(0x1b7286,48,54),(0x31e6c,48,55),(0x30a2e8,49,52),(0x128b18,49,53),(0x8d9ae,50,51),(0x7d739,50,52),(0x8ea5f,50,54),(0x59ba5,51,53),(0x49cb7,52,55),(0x1ce9e,53,56),(0x11ed96,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1785,![6,13,1,4,18,-17,-15,-14,-17,-26,7,4,40]),(41,![35,-40,12,2,-16,7,10,-2,7,-22,-17,-6,13]),(0x31ddc,![1,0,1,1,1,-1,2,-2,-1,-3,-2,-1,4]),(1951,![10,5,-5,-40,-20,10,-9,-25,10,0,-3,-7,5])]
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
theorem conclusion : AffineWireTree.Solves t2040 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2040

namespace W113Vega13.C00.N2042
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2042.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,39880,0x1001010112001,[.raw 2 0x1f775fd 10 0x1370201340133013106]⟩,⟨2,0x3fb5c,0x1001010111002,[.raw 2 0x1f7757f 8 0x13702012f020a04]⟩,⟨2,0x69e2d,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02013602]⟩,⟨2,79473,0x1010210101100,[.raw 2 0x1df775f 21 0x1320205360a2f052e052b041d02190218020d0f11]⟩,⟨2,86930,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,14168,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x1320205370a3605330a2f052d142b28230a1d06190212020e2317]⟩,⟨2,28127,0x1001200111000,[.raw 2 0x1f7f57f 12 0x12e0201350133012f020a08]⟩,⟨2,56758,0x110101002110,[.raw 2 0x35ddfd7 10 0x1340133013106013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2042.length) := [(22080,0,0),(43548,0,1),(46578,0,2),(45811,0,3),(44798,0,4),(45734,0,5),(45420,0,6),(45645,0,7),(45717,0,8),(43738,0,9),(46326,0,10),(44582,0,11),(46490,0,12),(0x162531,0,54),(22205,1,1),(45818,1,2),(45287,1,3),(45258,1,4),(45869,1,5),(46012,1,6),(45223,1,7),(46052,1,8),(44692,1,9),(46452,1,10),(44040,1,11),(45124,1,12),(22460,2,2),(44666,2,3),(45110,2,4),(44228,2,5),(45327,2,6),(45421,2,7),(44422,2,8),(46032,2,9),(44911,2,10),(46079,2,11),(45196,2,12),(22754,3,3),(44673,3,4),(45382,3,5),(45296,3,6),(45988,3,7),(45340,3,8),(45589,3,9),(45750,3,10),(44524,3,11),(44823,3,12),(22893,4,4),(45126,4,5),(45652,4,6),(44781,4,7),(45135,4,8),(45618,4,9),(45212,4,10),(45258,4,11),(45132,4,12),(0x1cfb6e,4,46),(0xe9054,4,54),(22312,5,5),(45699,5,6),(45724,5,7),(44576,5,8),(45932,5,9),(45642,5,10),(45122,5,11),(45538,5,12),(22010,6,6),(44271,6,7),(45616,6,8),(45026,6,9),(43506,6,10),(46144,6,11),(44340,6,12),(22724,7,7),(45613,7,8),(44609,7,9),(44699,7,10),(45373,7,11),(45077,7,12),(0x20c012,7,47),(0x16b196,7,50),(0x29df84,7,54),(22257,8,8),(45835,8,9),(45571,8,10),(45039,8,11),(45399,8,12),(22085,9,9),(45166,9,10),(45036,9,11),(45634,9,12),(21610,10,10),(46264,10,11),(44018,10,12),(80609,10,13),(22352,11,11),(46058,11,12),(0x1c607a,11,55),(22210,12,12),(0x47cfd9,12,35),(0x20ac5,12,52),(25009,13,14),(79472,13,21),(2057,13,22),(0x125f62,13,35),(83575,13,45),(0x1a5c6,13,46),(0x67751,13,52),(0x1f403,13,54),(0x3a4b2,13,55),(85163,14,55),(56669,15,51),(0x4366b,15,54),(0x4b7fb,16,35),(0x21f5c,17,35),(0x58666,17,51),(0x3d756,20,51),(58359,21,43),(0x1d515,22,51),(10252,25,34),(5216,25,40),(0x2df03,25,43),(0x3a7ba,25,49),(0x21d21,25,54),(17881,27,40),(0x29dd4,27,51),(98937,27,54),(12225,28,43),(0x9e7b8,28,51),(0x322b5,29,29),(27556,29,40),(0x5076a,29,43),(82882,29,47),(0x18b5c,30,51),(0x26732,31,35),(17237,31,40),(0x78019,32,43),(0x3602e,32,51),(0x18d4d,34,54),(68102,35,39),(0x188e79,35,45),(0x243136,35,46),(0x1198d1,35,47),(0x21db92,35,48),(0x208c1e,35,49),(0x4448cb,35,53),(0x3ae732,35,55),(0x27689f,36,54),(30071,39,51),(19931,39,52),(64931,40,48),(52862,40,52),(3605,40,53),(0xacb29,43,46),(0x9c430,43,50),(82954,43,51),(0xc6567,45,46),(0x29e302,46,53),(0x1ee8f4,46,55),(0x24bf9,47,47),(0xa419c,47,53),(9010,47,54),(0xce8cf,48,49),(78366,48,50),(0x20f807,49,52),(0xc6c7c,49,53),(0xf6918,50,53),(0xd2913,50,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1051,![16,-26,5,-32,-8,19,5,6,19,23,4,-16,-40]),(46244,![3,-4,4,-2,-1,-2,-1,1,-2,-1,-1,3,3]),(36,![35,-40,35,-23,-9,-15,-6,6,-15,-9,-8,34,30]),(424,![38,33,-20,0,1,-6,-26,-7,-6,18,-40,28,-25]),(67,![31,-6,-9,40,-36,9,-20,39,9,-15,13,-15,2]),(8,![24,14,-32,-16,-5,-36,38,25,-36,40,33,-11,15])]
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
theorem conclusion : AffineWireTree.Solves t2042 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2042

namespace W113Vega13.C00.N2043
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2043
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2043.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x7082b,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02013602]⟩,⟨2,30147,0x1001210111001,[.raw 2 0x1f7757d 12 0x1350133012e020008013702]⟩,⟨2,0x2acf0,0x110201000110,[.raw 2 0x35fdfd7 12 0x1370201350133012e020008]⟩,⟨2,36813,0x110101011201,[.raw 2 0x35ddd7d 8 0x134020004013302]⟩,⟨2,0x1e2f1,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,59716,0x1001010111201,[.raw 2 0x1f7757d 8 0x130020004013702]⟩,⟨2,81608,0x1010210101100,[.raw 2 0x1df775f 21 0x1320205360a2f052e052b041d02190218020d0f11]⟩,⟨2,30844,0x101201010011,[.raw 2 0x377ddf5 21 0x5360a2f052e052b041d02190218020d0f11013202]⟩,⟨2,1051,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x132020a36053305300f2f052e0f2b32230a1d06190212020d2317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2043.length) := [(5925,0,0),(13659,0,1),(12743,0,2),(13309,0,3),(13614,0,4),(13809,0,5),(15253,0,6),(13709,0,7),(13778,0,8),(13004,0,9),(13212,0,10),(13244,0,11),(13093,0,12),(47927,0,40),(6994,1,1),(13680,1,2),(14382,1,3),(14063,1,4),(12858,1,5),(12122,1,6),(13284,1,7),(12989,1,8),(12961,1,9),(13915,1,10),(13795,1,11),(14332,1,12),(6631,2,2),(13500,2,3),(13517,2,4),(13545,2,5),(14109,2,6),(13441,2,7),(13675,2,8),(13151,2,9),(13266,2,10),(13404,2,11),(13139,2,12),(6900,3,3),(14015,3,4),(12976,3,5),(12744,3,6),(13289,3,7),(12939,3,8),(13387,3,9),(13366,3,10),(13496,3,11),(14035,3,12),(7047,4,4),(12929,4,5),(12395,4,6),(13255,4,7),(12866,4,8),(13250,4,9),(13854,4,10),(13672,4,11),(14273,4,12),(64395,4,54),(6891,5,5),(13888,5,6),(13541,5,7),(13760,5,8),(13680,5,9),(13385,5,10),(13355,5,11),(12970,5,12),(6427,6,6),(13147,6,7),(13820,6,8),(13676,6,9),(14045,6,10),(13701,6,11),(12850,6,12),(6850,7,7),(13556,7,8),(14223,7,9),(13020,7,10),(13270,7,11),(13424,7,12),(0x5977e,7,14),(0x1abe0c,7,46),(84606,7,49),(0x56dba,7,50),(0xdbb93,7,54),(6851,8,8),(13668,8,9),(13319,8,10),(13299,8,11),(12980,8,12),(7472,9,9),(12582,9,10),(12856,9,11),(13369,9,12),(6862,10,10),(13668,10,11),(13428,10,12),(6794,11,11),(13578,11,12),(7127,12,12),(0x7566a4,12,35),(0x1028ba,13,35),(0x287d9,13,46),(68499,13,48),(0x3b66b,13,54),(704,14,40),(72525,14,53),(0x4685d,15,54),(0x4a1ec,16,35),(0x73fd4,19,35),(38362,21,43),(32811,21,51),(0x789f1,21,54),(0x29190,22,43),(0x6562b,22,51),(67603,24,34),(0x353af,24,43),(49473,25,29),(0x1906b,25,35),(842,25,40),(0x351ac,25,43),(0x36b2a,25,46),(0x56741,25,54),(0x24ff8,26,35),(0x624c5,26,54),(0x83fe1,27,34),(9028,27,40),(30106,27,49),(1609,27,54),(54790,28,34),(35776,29,34),(34137,29,40),(71447,29,43),(0x67bb8,29,46),(0x6692d,29,47),(0x52556,31,35),(30930,31,40),(0x643ff,32,43),(88676,32,49),(0x24b2b,33,54),(0x11c534,34,47),(0xb8d75,34,48),(0x6f079,34,52),(0x179767,34,54),(26478,35,41),(0x383c13,35,46),(0xc2527,35,49),(0x1a22ab,35,51),(0x12d9c5,35,53),(0x61951,36,52),(0xa98b5,36,54),(0x198b2b,36,55),(2488,40,47),(0x2e3f6,40,48),(22905,40,53),(0x53156,43,50),(0xba10c,46,53),(0x18005d,47,51),(0xbf7e5,47,54),(0xa63b5,48,49),(0xb4213,48,51),(0x1f09ff,49,52),(0x10213b,49,53),(0xf94a7,50,51),(0x20d002,51,52),(0xafd1f,51,55),(0x22aec6,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1db74,![0,0,1,2,0,-2,0,-1,-2,-1,-1,2,4]),(310,![40,-18,17,-4,-14,0,-37,-5,0,14,10,5,0]),(1444,![16,-3,8,-11,-32,14,18,16,14,-40,-4,7,0]),(341,![15,-40,6,-27,-34,22,23,7,22,24,-8,-9,-33]),(827,![40,-26,35,17,-15,-13,-8,21,-13,-21,2,-8,24]),(633,![40,19,-4,-22,12,-7,-3,-19,-7,3,-28,1,-5]),(54690,![1,-3,-4,-3,3,-1,2,1,-1,2,3,-2,4]),(1820,![7,-3,1,-8,1,3,22,-21,3,-40,25,14,-12])]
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
theorem conclusion : AffineWireTree.Solves t2043 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2043

namespace W113Vega13.C00.N2048
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2048
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2048.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x142c89956669b195edc35a,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,0x15c3219c748c7a16361730,0x1001010110120,[.raw 2 0x1f775df 8 0x133020404013102]⟩,⟨2,0x148627f6c7f572df4005f6,0x110101012100,[.raw 2 0x35ddddf 10 0x1340201380133013106]⟩,⟨2,0x33f0e8ac3fee60ae9c26a,0x110101011200,[.raw 2 0x35ddd7f 23 0x134020a3805360f3305320a2f021d02190416020e1913]⟩,⟨2,0x37374a358fb52f843a80e,0x110101002110,[.raw 2 0x35ddfd7 10 0x1340133013106013802]⟩,⟨2,0xf2c489a46aecc525edbc0,0x200110101100,[.raw 2 0x3fd775f 29 0x139020f3705361e3514310a2c012808210220041d0215020e180d3719]⟩,⟨2,0x1b0b7582edfb9e4984ab76,0x110110201100,[.raw 2 0x35d7f5f 33 0x139020a0423370f3632352831052f0f2d0f2c02281021061d26190815060d731b]⟩,⟨2,0x1fa7c03af2b1ae1f4d98e,0x110101200110,[.raw 2 0x35ddfd7 29 0x53923351932192f05251e2428230c200c1e101d0215080d4119013802]⟩,⟨2,0xca490b87131fd81990a7c,0x110101000112,[.raw 2 0x35ddfd7 8 0x12f020a04013802]⟩,⟨2,0x922546d0edee52934b3c0,0x101201010011,[.raw 2 0x377ddf5 21 0x53905310a300a2f052e061d0219020d0f11013202]⟩,⟨2,0x1906e6f0e9f1d25c1cd98,0x1001010200110,[.raw 2 0x1f77fd7 31 0x1330201af3801af3602de3104290b28282101b4204619281601960a04f115]⟩,⟨2,0x10ae2e7aff4baf06aff4d4,0x1010210101100,[.raw 2 0x1df775f 21 0x13202053905310a300a2f052e061d0219020d0f11]⟩,⟨2,0x35688a9058341029a941a,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e02012f020a020706]⟩,⟨2,0x120d6b184437545bf0a582,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012f020a04]⟩,⟨2,0xfd11385148e85ed3daf6,0x1001001210011,[.raw 2 0x1f7ddf5 33 0x23370f3632352831052f0f2d0f2c02281021061d26190815060d731b0139020a04]⟩,⟨2,0x3b7ba137cf20b4c8c2b08,0x1011001210011,[.raw 2 0x1d7ddf5 32 0x1e3705353731142d642c01286423281d181908161e15140d780a019b1b013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2048.length) := [(0x19817f19dc421fd3e5f1a6,7,40),(0x80bead8fb1969fe5fec14,13,14),(0x10b966428c995a728c23cc,13,16),(0x13ee5dc1980edf76db9afc,13,22),(0x89f9e4a93217779261e8,13,31),(0xb81c07d1a2e444efb1ee,13,39),(0x1a2ffbcaba877443e4524,13,40),(0x134e5152763b822248b2c2,13,49),(0x5a8b1abd97ff42afe088f4,13,55),(0x8e163a3940b59e987c944,14,15),(0x5a2183bdca1ba03e8c3f8,14,16),(0x1306b20ed2093be72cdda4,14,36),(0x4a30881f211760aef4991c,14,49),(0x25a3bb3a98eeb98ec5ea52,15,49),(0x5c186e7d894b00ea076866,15,55),(0x3e30af9351ba8912d1e8a,15,56),(0x5a321afb0656d2536d298,15,57),(0x95ba9a9d90aa56ee5e0f2,16,44),(0x2c30c8b44bbfc183ee30de,16,57),(0x6b3b510c603fea6afd022,17,49),(0x2b8df1634c9369e00dbcbc,18,44),(0x1521b4241a6fcb76e80ece,19,49),(0x10cc6177f7632144e7b406,19,53),(0x1118c7ba7d3fb20fa23da0,19,55),(0x195e987a6cd405f65a2ed2,21,50),(0x557caa42b76351a1a44fee,22,57),(0xe277469f6dbc59baf9140,23,29),(0x291e276918f0a2f82b50da,23,45),(0x5a4a5b9bc5df132f223a5c,24,35),(0x285e469518725722071a8,24,40),(0x4bc99a4ab0c2e7e62ec64c,24,53),(0xff75fd3d7adfef3af4b5c,25,25),(0xc19790987a927633e5a54,25,32),(0x5836cbcc8d5d13671422,25,39),(0x145d98563315c96e1682c2,25,45),(0x31dec9b46caf69325f4c0e,26,53),(0x5036cbc311231565908e26,26,56),(0xf6c5ebe473fb80b23d5ce,26,57),(0x7f43834d9d65bc5176fbc,27,29),(0x5b3e88dd2cd5cfce0d4468,27,35),(0x2bc474b020fdf8e083cf68,27,53),(0x1a544914bfb339ea9103f8,29,29),(0x434f4ebe4b0c367c781a6,29,40),(0x22fcfb3b3cbeab8967c3f8,29,53),(0x244f3bbf759f2292a50694,31,50),(0x129cf5dd7cb6de9969e87a,32,47),(0xe08adf9e02b4f10fe52c6,32,52),(0x34fb46410b232180e6602c,32,57),(0x4249702295605852aa3836,33,44),(0x61d02a11a77ea9a0f84d4a,33,49),(0x30946543bbd0b70e50a09a,33,53),(0x5348b53180fe001441a44,36,39),(0x9f2e73723449059f481fe,36,40),(0x1fc2a429c774509768c8,36,42),(0x40dd2857d421d0630a8d5,38,52),(0x31c75173c6e1c939b1d6e,38,57),(0x5e4a403a18029429287d,39,52),(0x16c31a6c5da3477b390d,40,40),(0x68f4c8eae814c88d30b6,40,54),(0x43913492cdbfbb2d5e2ba,40,56),(0xf137d1309ec07ec51e95,40,57),(0x1120e1dc7b8e9ab1ca95e,41,47),(0x529462751e8329843fdd2,41,52),(0x4c579b8e8eb9ac8fd9754,41,53),(0x999f60291e13653463208,41,55),(0x67acf6f34eaf9159ac304,41,57),(0x31486b5642a4ea555eb84,42,50),(0x5425dd76766e34f468cf,42,57),(0x3073006a426d8ae45f4763,43,55),(0xbe709ba41eb538e17b289,45,45),(0x156c12909a5d52e7ca4cb,46,46),(0x85f0ce27dc53d31767f160,46,55),(0x1de47be3453cb26cdc0b8e,47,49),(0x68d4ce2e8b07c363f86ffd,47,54),(0x5504142012ddb7378eb5b8,50,50),(0x6eae019b6524fcd8a46f5,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2048 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2048

namespace W113Vega13.C00.N2049
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2049.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xd4ad82f2c8d1646,0x1001010111002,[.raw 2 0x1f7757f 8 0x13802012f020a04]⟩,⟨2,0xe2fb708584d3978,0x1001010112001,[.raw 2 0x1f775fd 10 0x1380201340133013106]⟩,⟨2,0x5771ca9d6bf201fc,0x100100121100,[.raw 2 0x37df75f 8 0x12b020139020704]⟩,⟨2,0x2009896bb78dd80c,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e02012f020a020706]⟩,⟨2,0x2a1fad33d09e054,0x100110121100,[.raw 2 0x37d775f 8 0x12b020704013902]⟩,⟨2,0xf10b7820ab7870c,0x1011001020011,[.raw 2 0x1d7dff5 8 0x13902012b020704]⟩,⟨2,0x127d19aae5fb6b32,0x1001000111200,[.raw 2 0x1f7f57f 10 0x13702012f020a020706]⟩,⟨2,0x233384cc2c56091e,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,0x128939a8e9596180,0x110101011021,[.raw 2 0x35ddd7d 8 0x131020404013302]⟩,⟨2,0x162af668b77d76,0x110101011201,[.raw 2 0x35ddd7d 8 0x134020004013302]⟩,⟨2,0x60c35c5844f96dc,0x1001010100120,[.raw 2 0x1f777df 8 0x133020131020404]⟩,⟨2,0x1f44d4b6873a50c8,0x110101002110,[.raw 2 0x35ddfd7 10 0x1340133013106013802]⟩,⟨2,0x78a2f18ba138af8,0x110101000112,[.raw 2 0x35ddfd7 8 0x12f020a04013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2049.length) := [(0x1444eab70cbf396,7,38),(0x18f076a9fc161b78,7,39),(0x860d17fd878c5e0,7,40),(0x588380283430ec6c,13,13),(0x13a45319dcfdaff0,13,14),(0x24981eb4c96a510,13,16),(0x3cadf3843b49d3c8,13,24),(0x57487a3784ef4928,13,46),(0x460a3e2cb979cf06,13,47),(0xd11493a26e9abee4,13,49),(0x1dceee99ee4d0216,13,55),(0x30256850a0042474,14,36),(0x7ce0f931e4231e7e,14,43),(0x567f7c75f59f951c,14,53),(0x1c2369966eb72200,14,56),(0x90fc18255c298a8,15,31),(0x199ae8f494b6620c,15,47),(0x705c6fcc383b5588,15,49),(0x72c52bd7501c9446,15,55),(0x4cb5d73bc6bd5d18,15,56),(0x4c6bfa4f3b22868,16,31),(0x38f0a34e410d4a4c,16,49),(0x2f7b14b6e1c974a6,16,52),(0x9cffb0db39b66fa4,16,55),(0x6f5fea387b1155e,18,56),(0x395bac3225908308,20,35),(0x33dd5053a8edbcac,21,50),(0x270eb2b6211a27e0,22,35),(0x49d24b04eb9dd544,22,36),(0x75cce2f0d76b22c,24,36),(0xdb38b9eeef8359a,24,40),(0x13418253235de9962,24,43),(0xaf5a805eda7c8198,24,53),(0x233524aa8e2406d4,25,29),(0x1993e09bc1b4b478,25,32),(0x9d8b4341ff840be0,25,35),(0x6bcc8e61bd5fd710,25,46),(0x2e3f8b4714eadd6a,25,49),(0x17ff82ae0edcf66c,25,50),(0x2a210c89d0e558a,27,40),(0x5b40c5a59ba5b35e,27,53),(0x1c820eb92054d90c,29,32),(0x10e447ac7cfa0edc,29,35),(0x3653589244999b6,29,40),(0x1cccf267fe4fc008,29,51),(0x19eb8a98f8854eec,30,35),(0x36f402982811a61e,30,45),(0x2e5634b814c58fac,30,50),(0xc865a386aad89f0c,31,35),(0x1a3621b9fd3de8920,31,36),(0x43fc6821358952c,31,43),(0x30ebf8c55c92f24,32,32),(0x502f95c9a91711f4,33,36),(0x22b3de5a9c411846,33,49),(0x2a1e87e2de168c314,35,57),(0x1155f78c5225f93a,36,39),(0x2472138b4a626d2,39,52),(0x19a6099724a15ec,40,50),(0x406e7aa68b0cb69,40,52),(0x263b386a415af33,40,54),(0x2a6670c0c25482e,40,57),(0xc7816dcbfdd52a8,41,50),(0x9dece033d90fad25,43,44),(0x586f5aaa4cfda543,43,47),(0xd3aa3a5321133a94,43,52),(0x1292693d8a52b6053,43,55),(0x741aba53501a7001,43,57),(0x2c28d310f9a5c3eb,44,46),(0x7a4248737faea7fc,44,49),(0x4e54d4b58f272cc2,45,45),(0xfaf484aaae8d59f,45,49),(0x2a46641e6d1e5efb9,46,57),(0x2dad386109c9306a,47,47),(0x2dfeeb29804177d,47,54),(0x1214ea780b960aaed,49,52),(0x173db289b7a4f211,51,57),(0x25c5e59dc0f3433f,54,54),(0xeea5a64b79747fb1,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2049 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2049

namespace W113Vega13.C00.N2051
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2051
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2051.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,68091,0x1001210111001,[.raw 2 0x1f7757d 10 0x12e0207020006013802]⟩,⟨2,0x88fc4,0x1000200110100,[.raw 2 0x1fff5df 10 0x1390201310209020706]⟩,⟨2,9489,0x1000210110100,[.raw 2 0x1ff75df 10 0x1390207040131020904]⟩,⟨2,0x191a0,0x110201000110,[.raw 2 0x35fdfd7 10 0x13802012e0207020006]⟩,⟨2,62480,0x1001010111201,[.raw 2 0x1f7757d 8 0x130020004013802]⟩,⟨2,0x20a08,0x1001000111200,[.raw 2 0x1f7f57f 19 0x13702053805360532041f021b0219020d0f0f]⟩,⟨2,62392,0x110101011201,[.raw 2 0x35ddd7d 8 0x134020004013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2051.length) := [(4422,0,0),(6922,0,1),(8555,0,2),(6276,0,3),(5050,0,4),(7436,0,5),(7245,0,6),(7160,0,7),(7389,0,8),(6617,0,9),(6149,0,10),(6955,0,11),(6674,0,12),(0x4dea9,0,53),(2914,1,1),(5689,1,2),(7672,1,3),(9468,1,4),(7281,1,5),(8155,1,6),(7190,1,7),(7312,1,8),(6065,1,9),(7447,1,10),(7925,1,11),(7164,1,12),(2459,2,2),(6215,2,3),(7899,2,4),(7744,2,5),(8959,2,6),(7169,2,7),(7778,2,8),(6970,2,9),(7740,2,10),(6616,2,11),(6845,2,12),(3368,3,3),(8462,3,4),(6670,3,5),(7711,3,6),(7140,3,7),(6683,3,8),(8109,3,9),(6837,3,10),(6817,3,11),(7516,3,12),(0x408df8,3,35),(0x3dc1ab,3,57),(4180,4,4),(6187,4,5),(5224,4,6),(7148,4,7),(6177,4,8),(8193,4,9),(6893,4,10),(7211,4,11),(7216,4,12),(48248,4,40),(3396,5,5),(6654,5,6),(7138,5,7),(6796,5,8),(7899,5,9),(6603,5,10),(7141,5,11),(7854,5,12),(2370,6,6),(7125,6,7),(6663,6,8),(8126,6,9),(7077,6,10),(7277,6,11),(7754,6,12),(3577,7,7),(7123,7,8),(7157,7,9),(7155,7,10),(7130,7,11),(7125,7,12),(0x7e553,7,21),(0x24263,7,27),(0x25038,7,37),(79449,7,40),(0x4f0e68,7,49),(0x14690c,7,56),(3402,8,8),(7926,8,9),(6609,8,10),(7137,8,11),(7824,8,12),(2496,9,9),(7422,9,10),(8014,9,11),(6175,9,12),(0x4f9c1a,9,35),(3688,10,10),(7264,10,11),(8083,10,12),(0xf6609,10,51),(0x1fd621,10,53),(3175,11,11),(6799,11,12),(3038,12,12),(36916,13,13),(0x2350ff,13,35),(0x30678,13,43),(0x96f0b,13,46),(0x129680,13,57),(0x27a8e,14,34),(0xc0af4,14,35),(0x195e0,15,57),(0xab30f,16,35),(0x20b30,16,57),(0x50246,18,35),(79200,21,51),(12868,22,40),(31028,22,53),(0x706a9,25,34),(0x2a628,25,43),(8807,25,46),(10779,25,50),(7438,25,51),(0x4845e,25,53),(4960,26,40),(0x1f87b,27,34),(63418,29,40),(0xd4058,29,49),(56853,29,51),(0x141604,31,34),(36819,31,40),(14764,31,43),(0x635b1,31,51),(0x5da3d,31,53),(4434,32,40),(0x45851,32,53),(36198,34,40),(0x1737ae,34,55),(9700,35,39),(15585,35,40),(0xf3766,35,43),(0x2a900f,35,46),(0x469134,35,49),(0x1e2317,35,51),(65570,35,53),(0x3084d,36,56),(0x2fe9b,40,48),(0x258e2,40,57),(0x68466,43,44),(0x3ef13,43,49),(0xfe65b,43,50),(0x1a170,43,52),(0xc6e23,43,57),(0xe4883,44,57),(66920,46,46),(0x2e680,46,55),(0x578a0,46,57),(0x2f8c2d,49,52),(13368,49,56),(0xa5e74,49,57),(0xf706d,51,52),(0x3ce04,52,53),(0x4374dd,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3559,![1,0,0,-1,-1,1,-1,0,1,3,1,-1,-4]),(103,![34,-7,13,14,-10,-9,-40,0,-9,3,8,14,15]),(71836,![1,4,-3,4,4,-1,-1,0,-1,0,-1,-1,-1]),(13680,![2,0,0,4,-3,1,2,0,1,-4,3,-3,-2]),(0x4b393,![1,-1,1,0,0,-1,1,0,-1,-4,1,-1,4]),(542,![40,-16,11,-12,-35,12,3,0,12,-4,-24,-1,-11]),(413,![40,4,-10,-6,30,-21,-17,0,-21,15,-12,3,13]),(281,![9,27,-31,4,-14,18,-7,0,18,27,34,-40,-35]),(48172,![4,-2,1,-2,-4,0,0,0,0,-1,2,0,1]),(318,![40,-19,14,-17,-40,1,-4,0,1,-10,21,-1,13]),(1154,![37,-2,-35,-29,32,-24,3,0,-24,40,-9,-8,30]),(1968,![17,-40,-37,5,33,19,37,0,19,-36,18,9,-16])]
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
theorem conclusion : AffineWireTree.Solves t2051 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2051

namespace W113Vega13.C00.N2052
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2052
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2052.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5d340,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02013902]⟩,⟨2,74142,0x1001010111201,[.raw 2 0x1f7757d 8 0x130020004013802]⟩,⟨2,57668,0x1010210101100,[.raw 2 0x1df775f 21 0x1320205390a2f052e052b041d02190218020d0f11]⟩,⟨2,33568,0x1010110201100,[.raw 2 0x1dd7f5f 23 0x1320205390535052f0a2b0a23021d021c0419020d0f13]⟩,⟨2,56557,0x110101011201,[.raw 2 0x35ddd7d 8 0x134020004013302]⟩,⟨2,0x23628,0x110201000110,[.raw 2 0x35fdfd7 10 0x13802012e0207020006]⟩,⟨2,26190,0x110101000210,[.raw 2 0x35ddff7 8 0x138020130020004]⟩,⟨2,0x22ea0,0x1001010111200,[.raw 2 0x1f7757f 8 0x130020138020004]⟩,⟨2,13740,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e0207040138020004]⟩,⟨2,17006,0x1000100110120,[.raw 2 0x1fdf5df 10 0x1350224020406013902]⟩,⟨2,51425,0x101201010011,[.raw 2 0x377ddf5 21 0x5390a2f052e052b041d02190218020d0f11013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2052.length) := [(1602,0,0),(3458,0,1),(5577,0,2),(3179,0,3),(1546,0,4),(2875,0,5),(1057,0,6),(3262,0,7),(2788,0,8),(4804,0,9),(3401,0,10),(3367,0,11),(3396,0,12),(28431,0,40),(1675,1,1),(1979,1,2),(3265,1,3),(4266,1,4),(3327,1,5),(4761,1,6),(3244,1,7),(3658,1,8),(2076,1,9),(3323,1,10),(3363,1,11),(3066,1,12),(1460,2,2),(3286,2,3),(3577,2,4),(3359,2,5),(3315,2,6),(3251,2,7),(3627,2,8),(2619,2,9),(3830,2,10),(3228,2,11),(3207,2,12),(1713,3,3),(3403,3,4),(3227,3,5),(3129,3,6),(3289,3,7),(3129,3,8),(3387,3,9),(3106,3,10),(3334,3,11),(3601,3,12),(0x481cba,3,35),(1563,4,4),(3067,4,5),(3201,4,6),(3308,4,7),(2964,4,8),(3988,4,9),(2781,4,10),(3361,4,11),(3320,4,12),(1702,5,5),(3141,5,6),(3334,5,7),(3299,5,8),(3619,5,9),(3300,5,10),(3219,5,11),(3147,5,12),(1869,6,6),(3250,6,7),(3117,6,8),(3439,6,9),(2804,6,10),(3400,6,11),(3196,6,12),(1639,7,7),(3252,7,8),(3306,7,9),(3263,7,10),(3257,7,11),(3324,7,12),(90502,7,40),(0x36ccf9,7,47),(0x517cc,7,49),(0x514639,7,50),(0x464ad7,7,52),(0xc9909,7,53),(0x202097,7,54),(0x78a90,7,55),(0x401e72,7,57),(1611,8,8),(3562,8,9),(3255,8,10),(3152,8,11),(3093,8,12),(1522,9,9),(3501,9,10),(2857,9,11),(3056,9,12),(1720,10,10),(3214,10,11),(3175,10,12),(1718,11,11),(3639,11,12),(0x7c3e4d,11,35),(1969,12,12),(0x4d3021,12,35),(702,13,22),(27352,13,25),(51768,13,26),(5596,13,49),(0x5d50f,13,55),(0x52fed,13,57),(84402,15,55),(0x1e757,21,57),(0x37820,22,43),(0x531d7,22,57),(8051,24,40),(0xad666,24,43),(72093,24,53),(45738,25,25),(0x2b344,25,29),(0x92950,25,34),(18166,25,40),(70158,25,43),(5781,25,49),(0x19f6a,25,53),(68310,25,54),(0x4bcd4,25,57),(93790,26,57),(8526,27,40),(0x69e49,27,53),(19437,29,29),(0x257b7,29,34),(41059,29,40),(0xcc0de,29,43),(0x4cbc6,29,53),(0x2b275,29,57),(16049,31,40),(0x511cc,31,43),(0xd7920,31,53),(0x7da53,31,57),(0x259cc,32,51),(0x271b9,32,53),(0xe2517,34,52),(8338,35,39),(0x2a16a8,35,44),(0x156adc,35,46),(0xd89e4,35,47),(0x82e43,35,49),(0x28d3a,35,50),(0xe9890,35,51),(0x3051a,35,56),(0x220790,36,57),(0x2038f,40,48),(49990,40,52),(16929,40,54),(58022,41,57),(25458,43,43),(62855,43,46),(54156,43,55),(0x2491f,47,47),(0x742d2,47,49),(0x4e070,47,54),(0x111a97,48,53),(0x334fa2,49,52),(0x938e1,49,54),(14806,51,52),(57820,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1388,![4,3,5,15,-2,-15,-4,0,-15,-22,-7,25,40]),(78799,![4,-3,2,0,-2,0,-3,0,0,1,1,0,0]),(436,![40,-25,24,0,-18,-1,-32,0,-1,13,11,-2,1]),(1386,![5,-4,-6,26,40,-17,-11,0,-17,37,-31,-17,5]),(1049,![40,-28,-32,3,27,9,23,0,9,-27,6,-5,0])]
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
theorem conclusion : AffineWireTree.Solves t2052 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2052

namespace W113Vega13.C00.N2053
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2053
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2053.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x704a9,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020137020904]⟩,⟨2,0x1d61b,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,39497,0x1001010111201,[.raw 2 0x1f7757d 12 0x13002000401370135013406]⟩,⟨2,29999,0x110101000210,[.raw 2 0x35ddff7 12 0x13701350134060130020004]⟩,⟨2,80039,0x110101011021,[.raw 2 0x35ddd7d 8 0x131020404013302]⟩,⟨2,90707,0x110201000110,[.raw 2 0x35fdfd7 16 0x137013501340601370130012e020008]⟩,⟨2,8093,0x1001210111001,[.raw 2 0x1f7757d 16 0x1370130012e02000801370135013406]⟩,⟨2,0x1f904,0x1001210111000,[.raw 2 0x1f7757f 12 0x1370130012e06012f020a04]⟩,⟨2,42089,0x110111010021,[.raw 2 0x35d5dfd 12 0x13702040401350131013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2053.length) := [(21370,0,0),(42845,0,1),(42737,0,2),(42630,0,3),(42837,0,4),(42832,0,5),(42817,0,6),(42767,0,7),(42897,0,8),(43058,0,9),(42717,0,10),(42767,0,11),(42550,0,12),(22176,1,1),(43874,1,2),(43929,1,3),(42394,1,4),(42215,1,5),(42594,1,6),(43332,1,7),(42122,1,8),(42263,1,9),(42906,1,10),(42968,1,11),(42533,1,12),(0x27e8b4,1,35),(21817,2,2),(43747,2,3),(42284,2,4),(42525,2,5),(42708,2,6),(43412,2,7),(42406,2,8),(42485,2,9),(42994,2,10),(42852,2,11),(42431,2,12),(21926,3,3),(42285,3,4),(42396,3,5),(42759,3,6),(43427,3,7),(42393,3,8),(42242,3,9),(42941,3,10),(42967,3,11),(42552,3,12),(21593,4,4),(42963,4,5),(42840,4,6),(42524,4,7),(42964,4,8),(43321,4,9),(42648,4,10),(42843,4,11),(42829,4,12),(0x2b9da9,4,49),(21510,5,5),(42867,5,6),(42551,5,7),(43058,5,8),(42869,5,9),(42826,5,10),(42714,5,11),(43089,5,12),(21442,6,6),(42726,6,7),(42864,6,8),(42595,6,9),(42736,6,10),(42836,6,11),(43103,6,12),(0x49e6c,6,35),(21517,7,7),(42586,7,8),(42253,7,9),(42936,7,10),(42862,7,11),(42865,7,12),(74,7,40),(0x326088,7,49),(0x8249f,7,54),(21528,8,8),(42878,8,9),(42851,8,10),(42740,8,11),(43096,8,12),(21572,9,9),(42855,9,10),(42720,9,11),(42944,9,12),(21477,10,10),(42740,10,11),(42461,10,12),(0x1cab3,10,40),(0x2c3fe5,10,49),(0x4855b,10,51),(0x97391,10,53),(0x2738f5,10,55),(21490,11,11),(42818,11,12),(0x857e9,11,31),(21434,12,12),(0x304750,12,35),(0x1e784,13,25),(0x71dcf,13,35),(71805,13,44),(0x14d861,13,46),(0xcbb70,13,48),(0x91704,13,52),(0x9f190,14,35),(0x29665,15,44),(0x723d3,15,48),(0x33c99,15,49),(0x43bdc,16,35),(0xab6f3,19,35),(40961,21,43),(8086,22,40),(0x19a28,23,43),(31858,24,40),(89426,24,53),(0x8ee95,25,46),(61602,26,35),(32263,26,40),(64396,27,43),(17717,27,55),(12097,28,43),(0x2be3d,28,55),(4610,29,40),(0x4565d,29,43),(36835,29,55),(25597,32,40),(0xf5d6f,33,35),(0x7ec12,33,53),(49660,34,47),(28438,35,39),(5061,35,41),(27890,35,45),(0x2aa593,36,52),(9070,38,43),(26850,40,43),(11791,40,48),(6310,42,43),(0xd8520,43,46),(0x2b7e3,43,50),(0x61e88,43,52),(0xb605e,43,53),(0xaa933,44,44),(0xd840a,44,46),(0x13f8d0,44,48),(0x33938c,44,49),(0x6569a,44,53),(0x1171b1,46,52),(0x68769,47,50),(0x23f91d,48,50),(0x826f9,48,53),(0x56713,48,54),(85428,49,49),(0x18016f,49,52),(0x9878b,49,55),(0x14f6e2,50,53),(0x43638,51,52),(0x8d219,51,53),(0x67a93,52,53),(38491,52,55),(0x2de51,53,53),(0xb2260,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(936,![3,-6,3,-5,-1,5,-15,0,5,33,20,-12,-40]),(8349,![4,-3,2,-2,-2,0,-2,0,0,-1,0,0,1]),(45602,![4,2,-2,0,3,-1,-2,0,-1,1,-4,1,-1]),(2462,![16,-6,8,1,11,-12,-7,-19,-12,-31,5,3,40]),(529,![12,26,-10,2,40,-22,-13,-16,-22,29,-14,23,-11]),(932,![5,-40,-33,-38,18,15,4,-21,15,19,-6,-5,12])]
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
theorem conclusion : AffineWireTree.Solves t2053 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2053

namespace W113Vega13.C00.N2054
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2054
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2054.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2b3c97f3792a6,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,0x29a5812c57360,0x100100112100,[.raw 2 0x37df5df 8 0x12b020136020004]⟩,⟨2,0xa337e0fbc1cc,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e02012f020a020706]⟩,⟨2,0x153d0e22791c,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012f020a04]⟩,⟨2,0x75146a5ada36,0x110101011021,[.raw 2 0x35ddd7d 8 0x131020404013302]⟩,⟨2,0x5e293cfda9f2,0x110101011201,[.raw 2 0x35ddd7d 8 0x134020004013302]⟩,⟨2,0xa7cb7b702d52,0x110201000111,[.raw 2 0x35fdfd5 10 0x12f020a04012e020704]⟩,⟨2,0x4d68946c67b8,0x110211000111,[.raw 2 0x35f5fd5 10 0x12f020a020706012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2054.length) := [(0x845173518d65e,0,13),(0x412c47a7522248,0,35),(0x3adc7cc5b3fc14,0,36),(0xfb69d3fd36ad8,4,46),(0x65767774484f5,4,54),(0x3b86adf49b244,7,24),(0x41c436fc1d608,7,51),(0xf7bd418b6534c,10,34),(0x39a38cc791a10,11,13),(0xf2e34f6d2374,13,13),(0x7d77d70a86cc,13,14),(0x19905dad5c341,13,43),(0x175c8a7711312,13,44),(0x51234e2cb6294,13,46),(0x1f9a8fc2e14b8,13,47),(0x6e35bc41fa973,13,48),(0x8a287f115af49,13,49),(0x70be5a6050d4,14,14),(0x405bb59406221,15,54),(0x5cf4ba4bea978,21,36),(0xe1d5f6428f3e,21,54),(0x48df0e61e640,22,34),(0x272877e736930,22,35),(0x340c3f61c80,22,40),(0x18585c13f339c,22,50),(0x2edb83da5592,24,40),(0x203c5b940ce6c,24,51),(0xab330a115fb5,24,54),(0x15b7ace414b0,25,25),(0x145664acf4f44,25,29),(0x497c65beaf68,25,32),(0xb2bb40dd7abd4,25,35),(0x1571ac26469d4,25,36),(0x378853bab790,25,40),(0x1f83c614b4b18,25,46),(0x10546c3a13988,25,50),(0x313f53b6a9d42,25,53),(0x2ed9a32c39f2b,25,54),(0x43ccc47d7439,26,54),(0x15170bf254c3e,27,50),(0x1aa41d9521a18,27,53),(0x78a1b8d3eeb0,28,36),(0xb0ca5b51fcd50,29,35),(0x79e605f7e6d68,29,36),(0x43950fe453a8,29,40),(0x418ab9502c882,29,46),(0xb7d62307f600,29,51),(0xecfa1428307e,29,53),(0x6483f8b6f6cb,29,54),(0x90e4ff435a010,31,35),(0xc7be317648318,31,36),(0x41f1bb7ca2cfe,31,49),(0x319b9e7463071,32,54),(0x29d92ecc18b48,33,35),(0x12892eb376c78,33,36),(0x142ed5219b3a,33,43),(0x216d1c8beb7f9,33,54),(0x6a9f63b1b887a,34,44),(0xc618f3711b758,34,48),(0xee3cf51e06cb8,34,52),(0xe1e4e8d90e5b8,35,44),(0xc89c38183b51e,35,50),(0x318ee9f1275a6,36,47),(0x13ab41dfff016,36,49),(0xbcd1df87af71c,36,52),(0x1a508ac36e15,38,53),(0x3a07dddcf315,40,44),(0x511a442093b5,40,48),(0xdaf311b267ce,40,50),(0x8c398e1dad7c,40,52),(0x1029d02ebcbd07,43,44),(0x1438d835646fe,43,52),(0xd685c7c4431b9,44,44),(0xc76a11d553fe3,44,49),(0x6e04f4483bc63,44,54),(0x6778ecb3cdb29,46,48),(0x602654ac46721,47,50),(0x7196840fb3fa1,49,50),(0x95f5a46d68702,50,51),(0x8cd7f88cb2ec3,50,53),(0x4c49c109b95e,51,51),(0x1cb9bdab9fc7e,51,54),(0x17204ca8a68c5,52,53),(0x2811dde9f1675,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2054 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2054

namespace W113Vega13.C00.N2056
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2056
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2056.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x223d7,0x1000200110100,[.raw 2 0x1fff5df 10 0x1350201310209020706]⟩,⟨2,0x232b9,0x1000210110100,[.raw 2 0x1ff75df 10 0x1350207040131020904]⟩,⟨2,0x4a0d5,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020134020a020606]⟩,⟨2,0x3b806,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,12737,0x110101011021,[.raw 2 0x35ddd7d 8 0x131020404013302]⟩,⟨2,64082,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12e02053505340220041f021b020d0a0d]⟩,⟨2,17477,0x1000100210100,[.raw 2 0x1fdfddf 12 0x13502013102230209020708]⟩,⟨2,32638,0x110201000111,[.raw 2 0x35fdfd5 10 0x12f020a04012e020704]⟩,⟨2,41726,0x110211000111,[.raw 2 0x35f5fd5 17 0x53505340220041f021b020d0a0d012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2056.length) := [(6203,0,0),(12810,0,1),(14140,0,2),(12604,0,3),(14109,0,4),(14116,0,5),(12997,0,6),(14378,0,7),(12936,0,8),(14083,0,9),(13137,0,10),(12797,0,11),(13946,0,12),(0xa4e0b,0,49),(0xbd6f3,0,51),(6441,1,1),(14408,1,2),(12680,1,3),(13787,1,4),(13948,1,5),(12937,1,6),(13786,1,7),(13014,1,8),(13815,1,9),(12827,1,10),(13105,1,11),(13898,1,12),(5605,2,2),(14922,2,3),(13753,2,4),(12444,2,5),(14533,2,6),(12966,2,7),(14422,2,8),(13287,2,9),(14885,2,10),(14131,2,11),(12536,2,12),(6053,3,3),(13755,3,4),(14337,3,5),(12681,3,6),(14540,3,7),(12443,3,8),(13853,3,9),(12667,3,10),(12585,3,11),(14514,3,12),(0x71ab3,3,48),(0x28116b,3,53),(6318,4,4),(13138,4,5),(13536,4,6),(12583,4,7),(13698,4,8),(12818,4,9),(13250,4,10),(13928,4,11),(13075,4,12),(0xba0d2,4,46),(0x1700b2,4,49),(6459,5,5),(14058,5,6),(12878,5,7),(14103,5,8),(13179,5,9),(14066,5,10),(13885,5,11),(12763,5,12),(6408,6,6),(13799,6,7),(12916,6,8),(13844,6,9),(12798,6,10),(12878,6,11),(13763,6,12),(6057,7,7),(14244,7,8),(12963,7,9),(13527,7,10),(14417,7,11),(12632,7,12),(6378,8,8),(13835,8,9),(12976,8,10),(12583,8,11),(14025,8,12),(6523,9,9),(13668,9,10),(13616,9,11),(12945,9,12),(6297,10,10),(13008,10,11),(13709,10,12),(0x1a3343,10,45),(0x4fdbe,10,46),(0x28743,10,49),(6526,11,11),(14585,11,12),(0x1eb75f,11,43),(0x19fb3c,11,53),(6680,12,12),(0x7008e,12,43),(18002,13,25),(48228,13,32),(0xbaf10,13,35),(25564,13,43),(16942,13,45),(0x7c864,13,46),(0x7d83b,13,48),(0x3505a,14,35),(97977,16,48),(10471,19,35),(0x3baed,20,35),(69042,21,50),(16218,21,51),(0x4a753,22,35),(1400,22,38),(0x57b03,22,50),(0x53987,22,51),(0xd1bb9,23,35),(0x21640,23,50),(43052,25,45),(0x87b63,25,46),(0x3b3e9,25,49),(0x2f96f,25,52),(0x3b57a,26,35),(0x40fc3,28,50),(73970,28,52),(0x351d7,29,35),(29408,29,40),(0x30fe7,29,45),(0x2b1aa,29,46),(0xbb702,29,49),(0x89e36,29,52),(29348,31,39),(17084,31,40),(0x5de2b,31,49),(48716,31,50),(0xe0e22,31,52),(12201,32,39),(0x9a860,32,49),(999,32,51),(0x8d193,32,52),(0x96069,33,35),(7538,33,40),(0x7b2e0,33,49),(0xf9f7c,35,44),(0x56596,35,45),(0xd4a86,35,46),(0xe26e2,36,48),(94945,38,53),(29124,39,48),(588,40,43),(90236,40,48),(0x918d9,43,48),(0x93095,43,53),(0x1b6a3,45,45),(0xbc81d,45,48),(0x1496b5,46,48),(0x67158,46,53),(0x4462f,47,50),(0xcbdf8,47,51),(0x1fde73,48,49),(0x726a7,48,52),(0x2dded2,49,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(13980,![0,0,0,1,0,-1,-1,-1,-1,-2,-2,4,4]),(558,![3,-1,-1,-6,1,12,12,6,11,20,17,-37,-40]),(1497,![29,23,-40,39,-14,-27,23,-32,27,-16,21,28,-28]),(56646,![0,1,-1,1,3,-2,-4,0,-1,-3,0,3,3]),(634,![14,-9,40,-5,-30,3,-14,-31,-1,-15,-32,14,-1]),(2351,![34,20,1,-18,-21,-9,24,21,-11,-40,13,-15,18]),(5200,![9,3,1,30,-6,-19,22,-2,3,-12,20,40,-40])]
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
theorem conclusion : AffineWireTree.Solves t2056 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2056

namespace W113Vega13.C00.N2057
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2057
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2057.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x3c95e,0x1000100211100,[.raw 2 0x1fdfd5f 15 0x12c0205350f340620021b020d0a0b]⟩,⟨2,0x3feb1,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b020134020a020606]⟩,⟨2,0x4183d,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,18239,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e02012f020a020706]⟩,⟨2,90139,0x101201010011,[.raw 2 0x377ddf5 21 0x5350a2f052e052b041d02190218020d0f11013202]⟩,⟨2,43295,0x110201000111,[.raw 2 0x35fdfd5 10 0x12f020a04012e020704]⟩,⟨2,70012,0x110211000111,[.raw 2 0x35f5fd5 10 0x12f020a020706012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2057.length) := [(20140,0,0),(40545,0,1),(40820,0,2),(40225,0,3),(39965,0,4),(40168,0,5),(40490,0,6),(40392,0,7),(40310,0,8),(40112,0,9),(40422,0,10),(40523,0,11),(40140,0,12),(0x60aac,0,51),(0x309f8,0,53),(20253,1,1),(40263,1,2),(40326,1,3),(40470,1,4),(40237,1,5),(40401,1,6),(40263,1,7),(40365,1,8),(40279,1,9),(40345,1,10),(40308,1,11),(40155,1,12),(19749,2,2),(40667,2,3),(40967,2,4),(40276,2,5),(40083,2,6),(40164,2,7),(40334,2,8),(40354,2,9),(40138,2,10),(40365,2,11),(40590,2,12),(0x70abc,2,53),(20210,3,3),(40192,3,4),(40135,3,5),(40262,3,6),(40251,3,7),(39983,3,8),(40125,3,9),(40141,3,10),(40888,3,11),(40867,3,12),(19931,4,4),(40280,4,5),(40500,4,6),(40417,4,7),(40242,4,8),(40281,4,9),(40403,4,10),(40514,4,11),(40367,4,12),(0x1b2bd,4,49),(0x2cf43a,4,53),(20314,5,5),(40462,5,6),(40500,5,7),(40611,5,8),(40605,5,9),(40566,5,10),(39835,5,11),(39927,5,12),(20127,6,6),(40294,6,7),(40454,6,8),(40432,6,9),(40355,6,10),(39928,6,11),(40074,6,12),(0x8aef7,6,32),(0x2c88f9,6,35),(0x11f873,6,50),(20197,7,7),(40486,7,8),(40466,7,9),(0x1fabf0,7,10),(39991,7,11),(40088,7,12),(0x3521c,7,22),(0x1a2f1c,7,46),(0x126d29,7,53),(20313,8,8),(40549,8,9),(40580,8,10),(39615,8,11),(39663,8,12),(20311,9,9),(40500,9,10),(39869,9,11),(39982,9,12),(20246,10,10),(39743,10,11),(39852,10,12),(20785,11,11),(41651,11,12),(20855,12,12),(19496,13,13),(0x83486,13,35),(0x76fa0,13,43),(0x44a9f,13,44),(0x93261,13,48),(0x8bd99,13,49),(0x67c36,14,35),(0x3786f,14,43),(67324,15,53),(26297,21,50),(0x27f28,21,52),(1017,22,45),(0x56077,22,51),(0x2a7d5,22,52),(3241,23,50),(0x2cecc,23,52),(9914,25,40),(0x1cd47,25,45),(0x4421f,25,49),(90959,25,50),(0x620ee,25,52),(84152,25,53),(0x3ae2e,27,53),(27451,29,40),(0x18d2e,29,43),(0xb6dc6,29,45),(19720,29,46),(0x52b46,29,52),(0x4e6b1,31,35),(3544,31,38),(8368,31,39),(2396,31,40),(0x6c8e8,31,47),(44097,31,49),(0x519b9,31,50),(17835,32,32),(175,32,38),(0x9b72a,32,46),(0x24eeb,32,47),(0x6bd89,32,50),(56711,32,51),(0xa2120,32,52),(0xb0c4a,33,35),(443,33,39),(20966,33,40),(71328,33,45),(0xd2661,33,49),(0x27b82,33,52),(0x78f57,34,53),(0x1977f5,35,44),(0x148b31,35,48),(0x237718,35,49),(0x11701a,35,50),(0x646c9,36,53),(13574,39,48),(50187,40,48),(0x1f7227,43,43),(61082,43,46),(0xcd096,44,49),(0x172e43,45,48),(0x1824e6,46,48),(0x1df22,47,47),(0x75137,47,49),(0x12bfca,47,51),(0x5405d,47,53),(0x3c24a,48,49),(0x6952e,48,52),(0x2cff1,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(825,![1,-1,6,16,2,-16,-9,-9,-21,-14,-16,40,39]),(16548,![2,0,1,2,-1,2,4,1,-1,-3,-3,-2,1]),(359,![19,-7,-40,16,27,2,-12,-6,7,3,-5,-7,4]),(29992,![2,-2,1,1,-2,0,-4,3,3,0,-3,2,-3])]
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
theorem conclusion : AffineWireTree.Solves t2057 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2057

namespace W113Vega13.C00.N2061
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2061
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2061.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x22bec7866956a93906,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,0xfb640321401048d850,0x1001010121100,[.raw 2 0x1f7775f 8 0x130020135020104]⟩,⟨2,0x23920c8683ce738035a,0x1001200111000,[.raw 2 0x1f7f57f 23 0x12e0205350a340a22081f021e041b0219020e020d1913]⟩,⟨2,0x8b5433d9f5ab1b7fb8,0x1001200110100,[.raw 2 0x1f7f5df 10 0x1340209040131020704]⟩,⟨2,0xa8a86668ce981c4300,0x1001010112100,[.raw 2 0x1f775df 6 0x13002013102]⟩,⟨2,0x384d0639c94c5e7b0d2,0x2000100111000,[.raw 2 0x3fdf57f 22 0x13602012a01290128012701261421141a460e01af11]⟩,⟨2,0x901d4851c96a19df72,0x1000200111000,[.raw 2 0x1fff57f 22 0x13602012a01290128012701261421461b141a01af11]⟩,⟨2,0x324444304510dec744c,0x1000210110100,[.raw 2 0x1ff75df 10 0x1340207040131020904]⟩,⟨2,0x570f1a7557527e9e98,0x1000100211000,[.raw 2 0x1fdfd7f 25 0x13602012a022902fc231420141e141c561b281a1e0e028913]⟩,⟨2,0x1595b4f126795c4e28a,0x1001010121110,[.raw 2 0x1f77757 8 0x130020104013502]⟩,⟨2,0xb98ef510a9149999ca,0x110101020001,[.raw 2 0x35ddffd 8 0x135020130020104]⟩,⟨2,0x6d039264b98e9ccb24,0x2001010111100,[.raw 2 0x3f7755f 29 0x1300228360f351431052f052d0a22021d041b021902150410100e2319]⟩,⟨2,0x2aad6c6e278f4a1898,0x110201001011,[.raw 2 0x35fdf75 25 0x131021e34052514230a22021d0a1b02191418060d0a073715]⟩,⟨2,0x57c9f140cc5356630,0x110211001011,[.raw 2 0x35f5f75 10 0x1310207040134020904]⟩,⟨2,0x1ba5999fb4d35d1fce,0x111201001011,[.raw 2 0x357df75 10 0x1310209040134020704]⟩,⟨2,0x89bc8f5b9a26c9af4e,0x2110011000111,[.raw 2 0x35f5fd5 17 0x53605340a23041f040e020d0a0d012e02]⟩,⟨2,0x1367d1352881cb31e92,0x110101200011,[.raw 2 0x35ddff5 29 0x283614351931052f0a2d32232822041e101b02190215060e2819013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2061.length) := [(0x16bd8638c919344b3da,7,39),(0x4ad2f511dce0789e52,7,40),(0xb72fd1cb2aad869a,10,40),(0x4d8ff5b47ab484121d4,13,14),(0x189490506c0d9454ad8,13,26),(0x12b16f3a78813e41f64,13,33),(0x7bd6062c182a240c234,13,35),(0x113396655bd508f66c0,13,45),(0x11271e786afdceddbac,14,14),(0x6e16f5bbe5536c8f80,14,16),(0x46e8ae8a87a6c776a8,14,22),(0x45f2ac8a7a76b2209dc,14,32),(0x11f65e3ece7ab69d270,14,33),(0x11790ed838f82c76204,15,31),(0x10aa5b40f496b29e428,16,26),(0x9e80b99f90a4f00624,16,33),(0x113396655bd508f66c,16,47),(0x113396655bd508f66c,18,45),(0x173beff1a0216ee47b4,18,48),(0x140243be9ee97d36470,19,35),(0x11e725cdf4dd7fe2afc,21,31),(0x86efedb950f8582458,22,32),(0x113396655bd508f66c,22,52),(0xdf528271cf20e9df98,22,53),(0xa56228fb4efa26cf1c,24,24),(0xc7355a35acbfc68934,25,26),(0x4a51c9355b009a23ec,26,26),(0x10e4095947e171693e34,26,35),(0x9b73936d290e353102,26,43),(0x4206a41ccf3f272410,26,45),(0x61ddb32fdeabcc84c78,26,54),(0x67e2fbabbca9d6e540,27,27),(0x2ff9289e16ecfcc0298,27,30),(0x90e2970df4587a5c0,27,40),(0x3791f025aca8ad64280,28,29),(0xa0121df4f74be9b238,28,52),(0x35e04d5efd310665292,28,53),(0x3ff138b13e0b3aa6d08,29,29),(0xc201d3e2df938e8094,29,32),(0x5fa26eba18ad8ed4fe,29,39),(0x8a3c001e8820d19f06,29,45),(0x15740fe6d19609f57bc,30,31),(0x11f08e35b7ca30bc0e,30,40),(0x1ee85d3fa0e53cc88dc,31,31),(0x26448897b1d18243694,31,32),(0x3a59f9778694ab610,31,41),(0x3912aeb52b914aabc3c,32,49),(0x21b0b138bb31b67030,33,33),(0x282170749ea2cccbb268,33,35),(0x36c30062339e7e51dae,33,47),(0x4ef1a656bbd7990af68,33,49),(0x15b684f97188b8dc281c,33,54),(0x370b7addf2a9b647c0,34,38),(0xca5cf486a468c4171a,35,38),(0x230f7a36ccd8f861162,35,39),(0x275403464f9c9a4c586,35,40),(0x3145841bb07741dca8,35,41),(0x24eca10ac717a39fc24,35,42),(0x7833f309369a962e17,38,48),(0x20f610c8f48c630d55f,38,54),(0x2f8f2e55825d674225,39,43),(0x31478a2c71f2b4f463,39,45),(0x4f80d59a55bb0305b5,39,48),(0xb7f7595c2b34ea0140,39,52),(0x10eb166bcdf382d4f,39,53),(0x14c014511ebf9097c9,39,54),(0x83d94f008c896aba4,40,48),(0x1316ef90abe9a8cc9b,40,50),(0x37f00166ba9f79e66f,40,52),(0x54d2df2257de22f71d,40,53),(0x1662fd3605328ec040a,41,54),(0x9c6ebbc85b5dde8d0a,42,48)]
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
theorem conclusion : AffineWireTree.Solves t2061 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2061

namespace W113Vega13.C00.N2062
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2062
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2062.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x161b09ef,0x1000100111200,[.raw 2 0x1fdf57f 6 0x12c02013602]⟩,⟨2,0x27edaed,0x1001210111000,[.raw 2 0x1f7757f 12 0x12e02070401360134013106]⟩,⟨2,0xab402cb,0x1000210110100,[.raw 2 0x1ff75df 10 0x1340207040131020904]⟩,⟨2,0x29dd5a3,0x110101020001,[.raw 2 0x35ddffd 8 0x135020130020104]⟩,⟨2,0x7bf4a43,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053605350534041f021b021902100f0f]⟩,⟨2,0xc1d702c,0x1001010111200,[.raw 2 0x1f7757f 10 0x1300201360134013106]⟩,⟨2,0x148a57f,0x110201000111,[.raw 2 0x35fdfd5 12 0x1360134013106012e020704]⟩,⟨2,0x89acc8,0x110211000111,[.raw 2 0x35f5fd5 19 0x53605350534041f021b021902100f0f012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2062.length) := [(0x366ab,0,0),(0x6cd33,0,1),(0x6cd90,0,2),(0x6cd3d,0,3),(0x6cd5f,0,4),(0x6cd52,0,5),(0x6cd9a,0,6),(0x6cd24,0,7),(0x6cd41,0,8),(0x6cd28,0,9),(0x6ccf1,0,10),(0x6cd58,0,11),(0x6cd3b,0,12),(0x36686,1,1),(0x6ce63,1,2),(0x6cd90,1,3),(0x6cbfa,1,4),(0x6cd80,1,5),(0x6cda5,1,6),(0x6cd34,1,7),(0x6cdd7,1,8),(0x6cfb1,1,9),(0x6cc4e,1,10),(0x6cd03,1,11),(0x6cb4a,1,12),(0x131ca12,1,39),(0x27962f7c,1,50),(0x36719,2,2),(0x6cf89,2,3),(0x6cdef,2,4),(0x6cc41,2,5),(0x6cc6e,2,6),(0x6cd53,2,7),(0x6cc90,2,8),(0x6ce3a,2,9),(0x6cb57,2,10),(0x6ce1e,2,11),(0x6cd95,2,12),(0x367df,3,3),(0x6cca6,3,4),(0x6cd1d,3,5),(0x6cd03,3,6),(0x6cdce,3,7),(0x6cd08,3,8),(0x6d149,3,9),(0x6c9e4,3,10),(0x6ccb3,3,11),(0x6cac0,3,12),(0x6ad12780,3,36),(0x1488429b,3,52),(0x36635,4,4),(0x6ce33,4,5),(0x6ce6f,4,6),(0x6cd51,4,7),(0x6cdee,4,8),(0x6cf0d,4,9),(0x6ccf2,4,10),(0x6cbff,4,11),(0x6cb0e,4,12),(0x221c53371,4,46),(0x36c419a7,4,49),(0x3669a,5,5),(0x6cd30,5,6),(0x6cd8d,5,7),(0x6cd16,5,8),(0x6cb53,5,9),(0x6ce6b,5,10),(0x6ce68,5,11),(0x6cfc7,5,12),(0x366b0,6,6),(0x6cd3d,6,7),(0x6cd2d,6,8),(0x6cb54,6,9),(0x6ce9b,6,10),(0x6cd34,6,11),(0x6ced5,6,12),(0x366dd,7,7),(0x6cd6e,7,8),(0x6cd9c,7,9),(0x6cd4e,7,10),(0x6cd42,7,11),(0x6cd86,7,12),(0x2545b52,7,20),(0x124f30a3,7,21),(0x153063dc,7,23),(0x2e054f57,7,27),(0x197d9a29,7,30),(0x1368f3e,7,45),(0x36680,8,8),(0x6cb2c,8,9),(0x6ce5e,8,10),(0x6ce61,8,11),(0x6cfb2,8,12),(0x3671f,9,9),(0x6c9bd,9,10),(0x6cfe8,9,11),(0x6cfd3,9,12),(0x368da,10,10),(0x6cd75,10,11),(0x6cf6a,10,12),(0x66614c8b,10,46),(0x365ba,11,11),(0x6c9e5,11,12),(0x36459,12,12),(0xa509851b,12,35),(0x48dacc59,13,35),(0x50206cb,13,46),(0x2a9187f,13,53),(0x14e236b2,16,35),(0x2a8b461b,16,48),(0x88e0699,16,53),(0x2177cd4,17,35),(0x3788782d,18,35),(0x5336e37,19,35),(0x3bb6a51e,20,35),(0x39022,20,39),(0xf2c75f4,20,47),(0x158f52,22,39),(0x716c6c7,22,49),(0x1a26e218,23,35),(0x1bc503a6,24,49),(0x426b3a,25,31),(0x9e85546,25,43),(0x1323c79,25,48),(0x13359146,26,35),(0x19d23270,29,36),(0x11b482,29,39),(0x2399c997,29,46),(0x5c17216,29,47),(0x31823e58,29,49),(0xf8f6270,29,52),(0x198516f,30,30),(0x864a942,30,34),(0x6f05469,30,47),(0xe4a4dba,31,35),(0x33ad690,31,46),(0x29ee83b,31,47),(0x4409803c,31,49),(0xea0a14e,31,50),(0x2246e7a7,31,52),(0xefd7188,32,49),(0x83aa82b3,33,35),(0xda0b97,34,39),(0x1a986fa,34,45),(0x10db0f3f,34,49),(0x1d284e7f,34,53),(0x651cc5,35,39),(0x440b743,35,42),(0x41993094,36,43),(0x24837775,36,48),(0x1ba4ae,40,45),(0x41ceeca,40,48),(0x49996d3,43,45),(0x2161668c,43,49),(0x5bbbe77,43,50),(0x13fcc376,43,52),(0x1263c352,43,53),(0x2ce3533a,45,46),(0x7c60bc2,45,53),(0x6236dc70,46,48),(0x4d05167,46,53),(0x8d7a010,47,48),(0x3a486805,48,52),(0x2b2feb74,49,53),(0xe915572,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x146a6df,![0,1,0,1,2,-2,0,0,-2,-2,-1,3,4]),(92595,![0,8,-3,13,16,-17,-2,0,-17,-21,-13,27,40]),(83945,![3,3,-5,-40,6,-7,3,-38,-7,6,3,3,6]),(0x90b3d,![5,26,-15,22,33,-12,-20,0,-12,-40,10,4,36]),(0x68e502d,![1,1,0,2,4,-2,2,0,-2,-4,-1,-1,4]),(86879,![5,6,-1,25,36,-19,20,0,-19,-40,-11,-12,39]),(0x1520468,![3,3,-1,1,0,3,-2,0,3,-4,-3,-2,-3]),(0x1d440bf,![0,1,2,3,0,-1,-1,0,-1,3,-4,1,-1]),(0xb40b3,![0,11,19,30,2,-12,-10,0,-12,30,-40,7,-9])]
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
theorem conclusion : AffineWireTree.Solves t2062 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2062

namespace W113Vega13.C00.N2066
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2066
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2066.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x427ee052e4fa584bbb7ca,0x1001000111002,[.raw 2 0x1f7f57f 17 0x1370205340a240a23041f041b020d0f0d]⟩,⟨2,0x8961756a0af97d10bd40,0x1001010111002,[.raw 2 0x1f7757f 10 0x137020704012f020a04]⟩,⟨2,0xbfbb201a20d771dbbaf4,0x1001010121100,[.raw 2 0x1f7775f 17 0x13002053805340a23041f041d020d0a0d]⟩,⟨2,0x228caf1ff71a73e27438e,0x1001000112100,[.raw 2 0x1f7f5df 8 0x136020131020704]⟩,⟨2,0x3ac2d9a1ae50c15595ae,0x2000100111000,[.raw 2 0x3fdf57f 22 0x13802012a01290128012701261421141a460e01af11]⟩,⟨2,0x11d2ac56bd4ec3be4345c,0x1000200111000,[.raw 2 0x1fff57f 22 0x13802012a01290128012701261421461b141a01af11]⟩,⟨2,0x324475e1169dd497ef388,0x1000100211000,[.raw 2 0x1fdfd7f 25 0x13802012a022902fc231420141e141c561b281a1e0e028913]⟩,⟨2,0xb9d42bc70cc72fdb7070,0x1000200110100,[.raw 2 0x1fff5df 10 0x1340201310209020706]⟩,⟨2,0x9310f52a8facea13a282,0x1000210110100,[.raw 2 0x1ff75df 10 0x1340207040131020904]⟩,⟨2,0x1d183bc0b357571e5760,0x1001210100110,[.raw 2 0x1f777d7 21 0xf380a350534052d0a22081b020e0a070f11013302]⟩,⟨2,0x172afc14073f4b73e12ba,0x110101010021,[.raw 2 0x35dddfd 17 0x53805340a23041f041d020d0a0d013502]⟩,⟨2,0x10c1f2dc017f597925cc,0x2001000111100,[.raw 2 0x3f7f55f 23 0x136020f3805320531052f0a23041b020e040d0a070a13]⟩,⟨2,0x2e58d7d590c4d6df1e1a,0x111011200111,[.raw 2 0x3575fd5 25 0x12a022902fc231420141e141c561b281a1e0e028913013802]⟩,⟨2,0x16013f53db8e0257835dc,0x110111200110,[.raw 2 0x35d5fd7 17 0x53805340a23041e041b020d0a0d013702]⟩,⟨2,0x311ab1c801936b203f12,0x111201001011,[.raw 2 0x357df75 10 0x1310209040134020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2066.length) := [(0x46a7d5f3e72e2f6bd0f8,7,39),(0x19ebd746a56a9049c3fc,7,40),(0x6392c07652b2aec547da,10,40),(0x97d0770f916ee661eeac,13,14),(0x256f62e0e749bdde643c0,13,16),(0x129479d0e1175e74e6db8,13,18),(0x710dc7b954866249bbf4,13,21),(0x341a1d48f841b4f47b484,13,25),(0x20b0ac16284ef59f859f4,13,30),(0xccfc9b3b9480c3157a88,13,31),(0x11695b302f7b0d1bad074,13,32),(0x3d8196d907684c07f093c,13,33),(0x289cffd55eb3145513bbc,14,14),(0x1bbd59140020da2476150,14,15),(0x1d296eb71617060b69dc,14,21),(0x11b0d20e3986c7ad2198,15,22),(0x82b40e7b47ca1609c520,15,26),(0xdda1ebb12a4c10843548,15,31),(0x42f2b44e87f0c890cabc,16,32),(0xfea86d67e489d177b4bc,16,33),(0x1a8f62d85e643dabdde9c,17,56),(0x1534a3bf263c803fdf9ac,18,32),(0xd266536d32a4a0de21994,18,35),(0xa75ec2c453d9f569fad6,19,43),(0x2de8e8c0244c3be486844,19,54),(0x10a18353b2d56261b5a70,20,30),(0xb8d0d5752f848e870ce38,20,35),(0xa75ec2c453d9f569fad6,20,43),(0x11b0d20e3986c7ad2198,22,25),(0x1573253627a7813d0be98,25,29),(0x9aaf3762a25b47f36a8c,25,31),(0x1c659b9af6d1409e9ea2,25,40),(0x32d996bdcfaf976ee6c4,26,26),(0xb8567662519f9e5ddb6bc,26,35),(0x240eb71a953aa449367ba,26,54),(0x26fd4dbb8685fec522f80,26,55),(0x3ffbb4345ea888e35dc86,26,56),(0x22a2f6ab9807fe4f4f8f8,27,27),(0x35532de7df79f476bad94,27,29),(0x10de7ec35a2833f6386c,27,38),(0x586677812e8aaaf08a500,27,52),(0x6bfb81939e406437b008,28,29),(0x180ba62542c99041ef82c,29,29),(0x18342b8415052d6b3336,29,38),(0x37b98b8d509addabb53e,29,40),(0x3676ddb6e0de7f6980cc,29,41),(0x146016e2268ef0debcdc,29,42),(0x17cbc20625672e78d0aa0,29,43),(0x22478b2928b328672fec,30,31),(0x1c77b38ba9941d2f0dff4,31,31),(0x1221e6e0e5df7444f40c8,31,32),(0x2031e057445a25521c15c,32,33),(0x2ec0bbcd807f155d713c,32,39),(0x6f025384037ebafaf4,32,40),(0x144d755362042504d7f0,33,33),(0x6457f5158bc95700b82b8,33,35),(0x2cef03dfc908108fbd504,33,47),(0xafe5eced4212f2a295010,33,56),(0xcf56114475fb4e1dfbba,34,38),(0xfea73b54e20bf3e4f594,35,39),(0x797e2a06779e741a0286,35,40),(0x124c81adcd9c7778a7cf,38,50),(0x5079ca47cb3d03d54935,38,56),(0x57bab2170b0753b0bf44,39,45),(0xc5fe645e09991a83e20,39,48),(0x43999363d94ceebd85ab,39,52),(0x29193078b026d634231f,39,56),(0x92dc498e05198ab968,40,40),(0xaf04f3c84c968f821850,40,48),(0x15fdd5ea813f62879596,40,51),(0x503508eb52565c916422,40,52),(0xc2cc78376830ab9b75c5,40,56),(0x271cc275f858becdcda6,41,43),(0x3285238b267934a9d726,41,48),(0x4c6081541cf8052463b3,41,54),(0x46796285c308433867ea,42,48)]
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
theorem conclusion : AffineWireTree.Solves t2066 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2066

namespace W113Vega13.C00.N2067
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2067
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2067.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2286c,0x1001010111002,[.raw 2 0x1f7757f 10 0x137020704012f020a04]⟩,⟨2,0x35ef8,0x1001000111002,[.raw 2 0x1f7f57f 17 0x1370205340a240a23041f041b020d0f0d]⟩,⟨2,0x702e3,0x1000100111200,[.raw 2 0x1fdf57f 6 0x12c02013802]⟩,⟨2,9500,0x1000200110100,[.raw 2 0x1fff5df 12 0x1340201380131012e020708]⟩,⟨2,29757,0x1000210110100,[.raw 2 0x1ff75df 12 0x13402070401380131012e06]⟩,⟨2,79291,0x1001000111200,[.raw 2 0x1f7f57f 17 0x1360205340a240a23041f041b020d0f0d]⟩,⟨2,53635,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,5986,0x110111000112,[.raw 2 0x35d5fd7 17 0x5340a240a23041f041b020d0f0d013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2067.length) := [(35068,0,0),(69730,0,1),(69573,0,2),(69636,0,3),(69906,0,4),(69851,0,5),(69509,0,6),(69858,0,7),(69790,0,8),(69797,0,9),(69684,0,10),(70025,0,11),(69703,0,12),(35100,1,1),(69982,1,2),(69763,1,3),(69470,1,4),(69790,1,5),(69595,1,6),(69785,1,7),(69790,1,8),(69509,1,9),(69778,1,10),(69759,1,11),(69934,1,12),(35068,2,2),(69751,2,3),(69416,2,4),(69783,2,5),(69803,2,6),(69706,2,7),(69808,2,8),(69713,2,9),(69794,2,10),(69545,2,11),(69787,2,12),(35011,3,3),(70013,3,4),(69699,3,5),(69904,3,6),(69747,3,7),(69692,3,8),(69696,3,9),(69759,3,10),(69726,3,11),(69852,3,12),(0x62d892,3,35),(0x157cf7,3,51),(0xe49b2,3,55),(35111,4,4),(69770,4,5),(69841,4,6),(69828,4,7),(69753,4,8),(69803,4,9),(69738,4,10),(69963,4,11),(69817,4,12),(0x7084a9,4,46),(0x231811,4,55),(34901,5,5),(69708,5,6),(69752,5,7),(69789,5,8),(69819,5,9),(69737,5,10),(69778,5,11),(69729,5,12),(35078,6,6),(69807,6,7),(69729,6,8),(69948,6,9),(69915,6,10),(69602,6,11),(69828,6,12),(34884,7,7),(69775,7,8),(69768,7,9),(69787,7,10),(69806,7,11),(69769,7,12),(0x847b0,7,17),(19303,7,38),(0x111456,7,43),(0x218bde,7,49),(34891,8,8),(69847,8,9),(69759,8,10),(69798,8,11),(69730,8,12),(35010,9,9),(69837,9,10),(69722,9,11),(69639,9,12),(34933,10,10),(0xfc2ab,10,11),(69816,10,12),(0x16e646,10,36),(0x2c56f,10,43),(0x2c35f,10,47),(0x103027,10,49),(0x7608e,10,55),(34989,11,11),(69763,11,12),(0x6a000,11,29),(34975,12,12),(0x498361,12,35),(0x355f0,13,21),(19514,13,24),(30653,13,25),(60192,13,27),(57999,13,29),(0x1cb7f,13,32),(4035,13,40),(43271,13,51),(0x2baa3,13,55),(0xa5ab9,15,35),(31001,16,29),(0x85522,16,48),(0x58c69,17,35),(24819,20,35),(0x48d58,22,35),(70517,23,35),(0x5e90a,26,35),(0x2508b,29,36),(18334,29,39),(2704,29,40),(0x3e447,29,46),(0xac35e,29,52),(56430,30,52),(0x8ff36,31,52),(0x316a9,32,52),(0x23538,33,52),(25045,35,38),(28712,35,40),(0xf6b0b,35,45),(0x251526,35,46),(0x72a53,35,53),(0x409c5f,36,48),(0x19ec6d,36,51),(0x363e9,36,54),(24987,38,53),(18142,39,56),(4764,40,45),(11048,40,48),(28283,40,53),(0xa8a8c,43,45),(0x6429b,43,46),(51012,43,50),(0xba10e,43,51),(0x520f3,43,55),(0xa3254,45,48),(0x68ce4,45,51),(0x609f7,45,52),(0x7d32c,45,54),(0x9f0ed,45,55),(0x28722,45,56),(0xf43a0,46,48),(0xd2ca3,47,53),(0x20dd3,47,56),(0x109b3f,48,50),(0xdba77,48,55),(0xa116c,49,51),(0x5622e,50,54),(0x4017b,51,51),(96748,51,55),(27578,52,54),(0x4d656,53,56),(0x5183f,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1792,![13,-29,9,-37,-29,16,-2,0,16,40,1,-8,-34]),(0x1f52f,![1,-3,4,-2,0,-3,0,0,-3,0,0,3,2]),(1182,![14,19,2,-13,-11,2,-20,0,2,-11,-3,10,1]),(272,![32,-27,-35,5,40,4,-19,0,4,2,-15,23,-12])]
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
theorem conclusion : AffineWireTree.Solves t2067 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2067

namespace W113Vega13.C00.N2069
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2069
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2069.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x29fa7d857ba5e6,0x1000200110100,[.raw 2 0x1fff5df 10 0x1340201310209020706]⟩,⟨2,0x4dcf6bf4a1cfce8,0x110100201100,[.raw 2 0x35dff5f 22 0x13802012a01290128012701261421141a461901af11]⟩,⟨2,0x1147e8702bdc260,0x1000210110100,[.raw 2 0x1ff75df 10 0x1340207040131020904]⟩,⟨2,0xc4abb617e88c78,0x110211000110,[.raw 2 0x35f5fd7 8 0x13702012e020004]⟩,⟨2,0x122001c2757fb9c,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013502]⟩,⟨2,0x2249e3d43f84b20,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,0x244578361691e46,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12e0205380534041f021b0219020d0a0d]⟩,⟨2,0x5066645772f36c,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012f020a04]⟩,⟨2,0x112720b24c56916,0x110111000210,[.raw 2 0x35d5ff7 8 0x137020136020004]⟩,⟨2,0x17a343c29255ef8,0x1000100210100,[.raw 2 0x1fdfddf 12 0x13402013102230209020708]⟩,⟨2,0xab1abb1c4c4bc2,0x110201000111,[.raw 2 0x35fdfd5 10 0x12f020a04012e020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2069.length) := [(0x20d5bf048900be8,7,24),(0x657c6e44e15318,10,40),(0x30f0471eb0579c,13,13),(0x107e81b5d621454,13,14),(0x1161a7931741400,13,16),(0xd39152e8d04bc,13,40),(0x23b5e06e40db70a,13,43),(0xf847ef82d887b0,13,46),(0xf11da0b0834644,13,49),(0x5f65652588ffb0e,13,54),(0xcab1e75977d7e8,14,49),(0x1be7fa3e684d90a,14,51),(0xd2beef522056ce,14,56),(0x2a395dc012f028,15,15),(0x119b1067ed72c84,15,31),(0x38867d54640222,15,48),(0x48c3627aa1c352a,15,49),(0x233090b5a253dcc,15,51),(0xa3751f7d605b94e,15,54),(0x5088b99b35624e0,15,56),(0xf23b12e4ac97f4,16,16),(0x11cc3de20439e88,16,31),(0x8400620a050aaa,16,43),(0x44769a357966fa4,16,54),(0x38d3297475104e,16,56),(0x4035a29b06e7fe,17,56),(0x27f6e89626baa22,18,51),(0x12f8c526053ad1c,18,52),(0x3656dec1d8ba81e,18,56),(0x6ccf30462c5ae18,19,54),(0x4ad93b450d2df80,20,35),(0x39aefefb5f4dd90,20,48),(0x5e73d350cacf24,22,47),(0x250fea41c397ee4,23,25),(0xafce121354e40a,23,52),(0x13006b916fe5b48,24,25),(0x664d46120e446c,24,29),(0x19a9a23de17932c,24,35),(0x3046a28c9889ef2,24,48),(0x23ffac7e4a8be08,25,25),(0xb3351948a90068,25,29),(0x67b94ac2c36f75c,25,31),(0x35785a78d7d7aca,25,45),(0x513455f67a62aa6,25,46),(0x429a3f0c2979ac6,25,47),(0x31d61f8ac926e28,25,52),(0x2527ae5373a6f42,26,54),(0x4035a29b06e7fe,26,56),(0x13ab5aa4b6228c8,27,29),(0x84fd4ff1689fdb8,27,56),(0xda4d5cdd279f2,29,40),(0xf6a50dc8c3197e,29,43),(0x518b78759df801c,29,46),(0x1702c8a64b380d0,29,53),(0x56fc718980fffb8,31,35),(0xa5701888f56677c,31,36),(0x137156f6c4c7092,31,50),(0x19d33977f6a0fc,31,52),(0x229193a02f01b5a,32,46),(0x5e73d350cacf24,32,47),(0x55c3a37b7db0d6e,32,49),(0x5d6fddc1382a978,33,35),(0x1fb05b101f892ce,33,47),(0x8daf4863164d2a2,33,49),(0x314ab35054710ec,33,56),(0x2c6527b0f80e5b2,35,47),(0x97ffb89f02f8b5,38,46),(0x147fd5370fad34,40,51),(0x2460e8b8392161,40,52),(0x26e32a866e6e4f,40,55),(0x70292a0c213ea3,42,56),(0x285e1b434f4f74d,45,45),(0x245176a3ee2ee09,45,46),(0x3e586edcc9d8751,46,54),(0xc0bc488dc99043,47,49),(0xec219049fb05da,50,50),(0x22b3e0c918758df,52,53),(0xb58542de0b8789,54,54),(0xae0afd716aeaa46,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2069 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2069

namespace W113Vega13.C00.N2070
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2070
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2070.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xbf543ea1cd5138,0x100100121100,[.raw 2 0x37df75f 8 0x12b020138020a04]⟩,⟨2,0x8d0fd09886aa8,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013502]⟩,⟨2,0x3d8c91c0bd1f1c,0x110100121100,[.raw 2 0x35df75f 8 0x12b020a04013802]⟩,⟨2,0xc68e49a23ddf14,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,0x7c4e158c06174c,0x110101021001,[.raw 2 0x35ddf7d 12 0x13302013801370136022208]⟩,⟨2,0x626ddd932d6acc,0x110211000110,[.raw 2 0x35f5fd7 8 0x13702012e020004]⟩,⟨2,0xf2a9a985f6a90c,0x1001200111000,[.raw 2 0x1f7f57f 27 0x12e0205370a3405330532052f0a230a22081f061b0219040d1e17]⟩,⟨2,0xf7b60f3f2d1c8,0x110101001120,[.raw 2 0x35ddf5f 12 0x13701360131060138022204]⟩,⟨2,0x3de21c255ea1b0,0x1001010110021,[.raw 2 0x1f775fd 12 0x13802220401370136013106]⟩,⟨2,0x60383c25e7d950,0x1001011010021,[.raw 2 0x1f75dfd 12 0x13802013701360131022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2070.length) := [(0x20368857f9a9260,7,24),(0x58e2b400a39720,7,25),(0xb65c732cc1e50,10,40),(0x30908bb2865d1d0,11,13),(0x17ac94dc885e3a4,11,54),(0x88a7e3a664158,12,13),(0x46aafeb494af80,13,13),(0x82c5ec608af40,13,26),(0xa011dd6862e64,13,40),(0x13342f75d64e95e,13,46),(0x10a71f975845ef4,13,49),(0xc582d13896f65c,13,53),(0x32988b67526cf38,13,54),(0x1d58b2d00b30044,13,56),(0x358df6d0579b988,14,34),(0xe203ca34a004d0,14,43),(0x20480960eb5592,14,52),(0xedf7b9ddf93d78,14,54),(0x1a446fc5ce66d84,15,49),(0x20884ff071ea7a4,16,48),(0x2143417e0ec2308,16,49),(0xb5eed904f5ef88,16,50),(0x2c14f12faa1548,16,53),(0xabc6a4524080a8,16,54),(0xdba817a870756c,18,52),(0x4d6075fcf60778,20,35),(0x28e846ac4700ac8,21,35),(0x142553ac113763c,21,46),(0x469859fabfa030,22,34),(0x12c1b59a089c820,22,35),(0x3587ee091babc,22,40),(0xfaddc1356f8f7c,22,52),(0xb692a771fd2a48,23,35),(0x26b45ffaa06f7e0,24,34),(0xaaf6d8e9ee7000,24,35),(0x8eb8bcc076b1f4,24,43),(0x47537282629bf0,25,25),(0x319c78f7075ff88,25,35),(0xce569944753de,25,46),(0x1b5cab985d3138,26,34),(0x1240d437d6e96bc,26,43),(0x52d2087d83feaa,26,46),(0xcc2a7b279fc7fe,26,52),(0x20e3c2f63a830,27,40),(0x13cc361917a02da,27,46),(0xec103172e181ec,27,55),(0xb5eed904f5ef88,28,52),(0x53176077d6fe600,29,35),(0x1ebd0eac7f7214,29,40),(0x12d3a7b4239ea10,29,46),(0x5605d1269c4570,29,47),(0x111bf40c3a4850,31,34),(0x772a2d3f5b8c7a8,31,35),(0x16c906c37f31f78,32,35),(0x2241138b7e520,32,47),(0xd1ff4112699ad6,32,52),(0x5259eb5266e38,33,35),(0x173d62fd411f9b4,33,49),(0x32a5655a13aab4,34,38),(0x15de739f6a48078,34,48),(0x1b6fff99705519c,34,56),(0x32ef58207bcf38,35,50),(0x1ac5ed3c2cf2f9,38,46),(0x67f04caef22a8,40,48),(0x28d24bf48d5e42,40,50),(0x1cca15fd81841e,40,51),(0x55be668af71494,40,54),(0x67fa45790e97a2,43,44),(0x283ef8bd45cadf2,43,52),(0x5ca335334247bc6,43,54),(0xe2498ee365a5ce,43,56),(0x412d6b1030d6d7a,44,49),(0x6cc57410013246c,45,46),(0x4a6c7113495d181,46,48),(0x16840fa4f8179a7,46,56),(0x14b3f4e3f6ca052,47,54),(0x27c888d325933ca,47,55),(0xc06e201e253556,49,51),(0x1af12750bba7b1d,52,54),(0x4d236f3e7c7a540,54,54),(0x1fea12bee11d008,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2070 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2070

namespace W113Vega13.C00.N2071
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2071
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2071.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x8d798,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020136020904]⟩,⟨2,93447,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013502]⟩,⟨2,0x205d6,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,68597,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e0205360534052b041f021b0215020d0f0f]⟩,⟨2,48172,0x1001210111000,[.raw 2 0x1f7757f 12 0x1360130012e06012f020a04]⟩,⟨2,77739,0x110201000111,[.raw 2 0x35fdfd5 12 0x12f020a0401360130012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2071.length) := [(14850,0,0),(29260,0,1),(29417,0,2),(29630,0,3),(29489,0,4),(29215,0,5),(29227,0,6),(29587,0,7),(29164,0,8),(29288,0,9),(29346,0,10),(29321,0,11),(29528,0,12),(0x21dbc0,0,35),(14808,1,1),(29071,1,2),(29468,1,3),(29693,1,4),(29263,1,5),(29541,1,6),(29295,1,7),(29382,1,8),(29508,1,9),(29138,1,10),(29627,1,11),(29276,1,12),(15084,2,2),(29305,2,3),(29008,2,4),(29233,2,5),(29422,2,6),(29042,2,7),(29382,2,8),(28529,2,9),(29919,2,10),(29082,2,11),(29747,2,12),(14682,3,3),(29355,3,4),(29323,3,5),(29257,3,6),(29369,3,7),(29282,3,8),(29372,3,9),(29284,3,10),(29283,3,11),(29544,3,12),(24401,3,35),(0xa620d,3,52),(0x38e1b,3,54),(14842,4,4),(29285,4,5),(29304,4,6),(29274,4,7),(29202,4,8),(29541,4,9),(28947,4,10),(29404,4,11),(29551,4,12),(0x12709c,4,49),(14778,5,5),(29416,5,6),(29520,5,7),(29550,5,8),(29678,5,9),(29412,5,10),(29461,5,11),(29059,5,12),(14757,6,6),(29196,6,7),(29355,6,8),(29329,6,9),(29197,6,10),(29254,6,11),(29451,6,12),(14894,7,7),(29481,7,8),(29927,7,9),(29335,7,10),(29486,7,11),(28883,7,12),(0x248fe,7,53),(0x370500,7,54),(14770,8,8),(29609,8,9),(29381,8,10),(29422,8,11),(28984,8,12),(15307,9,9),(28922,9,10),(29805,9,11),(28366,9,12),(14950,10,10),(29149,10,11),(29586,10,12),(2179,10,40),(0x17eb31,10,46),(0x332c4,10,47),(0x69179,10,54),(14752,11,11),(29011,11,12),(0x1e811a,11,44),(0x141dee,11,48),(0x13f783,11,51),(15331,12,12),(0x2067b8,12,35),(0x91399,12,43),(20716,13,25),(0x161a28,13,35),(0xc4086,13,46),(0xcf20d,13,48),(62127,13,51),(0x55a50,14,43),(20190,14,52),(0x21967,15,35),(0x31794,15,49),(0x818b9,15,53),(0x5036a,16,35),(0x1fcfb,16,48),(27002,19,35),(0x39386,20,35),(0x1b9aa,21,35),(10855,22,39),(770,22,40),(0x7d408,23,35),(0x2b75d,24,50),(0x2b54f,25,53),(0x7af9d,26,49),(84108,26,53),(0x3e14f,27,49),(4723,29,39),(0x21371,29,45),(0xc9aca,29,54),(0x3e71e,30,53),(12030,31,39),(4829,32,39),(14114,32,40),(0x29947,32,53),(0x4545b,32,54),(0x1bd159,33,35),(18121,33,40),(0x46ade,33,46),(0x58e45,33,49),(0x2c2eb,34,45),(86773,35,40),(81937,35,42),(25227,40,44),(59702,40,48),(6826,40,51),(26504,40,52),(0x82a40,43,45),(0xeef5d,43,49),(35919,43,50),(0x11adeb,43,52),(0x33420,43,53),(0x154fac,45,46),(0xb8432,45,54),(0x321e5d,46,48),(0x7ab02,46,50),(0x1ff7aa,46,51),(0xdb1de,46,52),(0xad4ee,47,50),(0x3b39b,48,49),(0x99a0e,48,54),(0x49d74,49,52),(0x2d133,50,50),(0x2ffeb0,51,54),(0xd337f,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(750,![12,-23,40,-1,-23,-3,-10,0,-3,-32,33,-17,12]),(56891,![0,1,0,0,1,-1,-2,-1,-1,-3,1,0,4]),(368,![4,10,0,4,13,-14,-18,-11,-14,-27,15,2,40]),(242,![40,-1,-17,33,28,-18,-12,31,-18,17,-15,8,-9]),(0x5a389,![0,0,1,1,1,-1,1,-2,-1,-3,0,-1,4]),(756,![5,2,13,6,8,-13,12,-20,-13,-33,-4,-13,40]),(2336,![2,4,0,-1,3,-3,-2,-4,-3,3,-4,2,-1]),(117,![3,-10,1,40,30,-14,6,25,-14,0,-2,13,-6])]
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
theorem conclusion : AffineWireTree.Solves t2071 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2071

namespace W113Vega13.C00.N2073
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2073
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2073.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x460bd,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02013402]⟩,⟨2,0x394ca,0x1001010111002,[.raw 2 0x1f7757f 10 0x135020704012f020a04]⟩,⟨2,0x1ee0b,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e02012f020a020706]⟩,⟨2,6103,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012f020a04]⟩,⟨2,0x19cf8,0x1010210101100,[.raw 2 0x1df775f 21 0x1320205340a2f052e052b041d02190218020d0f11]⟩,⟨2,99991,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,94620,0x1010110201100,[.raw 2 0x1dd7f5f 29 0x132020f351934142f0f2d322b05253c230a22101d021b1019060e4619]⟩,⟨2,45484,0x110101000112,[.raw 2 0x35ddfd7 10 0x12f020a040135020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2073.length) := [(4939,0,0),(9760,0,1),(9635,0,2),(10003,0,3),(9471,0,4),(9308,0,5),(9612,0,6),(9811,0,7),(9567,0,8),(9618,0,9),(10059,0,10),(10010,0,11),(9326,0,12),(0x62363,0,45),(4623,1,1),(9201,1,2),(9571,1,3),(9961,1,4),(9363,1,5),(9704,1,6),(9285,1,7),(9534,1,8),(10098,1,9),(10039,1,10),(9944,1,11),(9800,1,12),(4141,2,2),(10692,2,3),(10404,2,4),(9330,2,5),(9711,2,6),(9096,2,7),(9731,2,8),(9557,2,9),(10893,2,10),(9494,2,11),(10114,2,12),(4631,3,3),(8996,3,4),(8920,3,5),(9343,3,6),(0x18eb89,3,7),(8977,3,8),(10511,3,9),(9757,3,10),(10792,3,11),(9566,3,12),(4638,4,4),(10497,4,5),(9637,4,6),(10112,4,7),(9820,4,8),(9399,4,9),(8274,4,10),(8979,4,11),(9645,4,12),(0x72d42,4,46),(4361,5,5),(9698,5,6),(8494,5,7),(9078,5,8),(10444,5,9),(10537,5,10),(10228,5,11),(10445,5,12),(4696,6,6),(9652,6,7),(9755,6,8),(10026,6,9),(9733,6,10),(9782,6,11),(9332,6,12),(4471,7,7),(9224,7,8),(10399,7,9),(11072,7,10),(10687,7,11),(9713,7,12),(0x6a8f1,7,14),(0x5d730,7,31),(0x5762b,7,32),(0xf7fb28,7,35),(0x1d5ddb,7,44),(0x23bb78,7,47),(0x136f81,7,48),(0x25d0e1,7,50),(0x288d2,7,53),(4743,8,8),(10171,8,9),(10065,8,10),(10300,8,11),(9615,8,12),(4066,9,9),(8917,9,10),(8630,9,11),(9446,9,12),(3995,10,10),(9411,10,11),(8694,10,12),(4614,11,11),(8749,11,12),(0xa2344,11,45),(0x337bcf,11,48),(5101,12,12),(0x149905,13,35),(53219,13,43),(61296,13,45),(0x2496d,13,46),(62898,13,49),(67697,13,51),(0xa7535,13,52),(0x4afbd,13,53),(0x1be44,15,52),(0x266b1,16,35),(0x242a1,16,48),(34235,25,29),(0x1f136,25,34),(3460,25,39),(29087,25,43),(0xaa462,25,46),(0x5b56a,25,47),(82039,25,49),(0xd486c,25,52),(0x1b376,27,45),(0x31555,29,43),(33965,29,45),(11849,29,46),(51280,29,52),(0x1ffd2,29,53),(2646,31,45),(0x1bda7,32,52),(74055,33,46),(0x8b2e5,34,45),(0x259f0,34,48),(0x4e6bc,34,51),(0xa5de3,34,52),(97245,35,39),(0x48fff4,35,44),(0xce641,35,45),(0x2de43,35,46),(0x2be022,35,47),(0x46f698,35,48),(0x3e6450,35,53),(0x18ca65,36,48),(0xd3f38,36,52),(0xe535e,36,53),(84232,37,43),(1581,40,47),(20672,41,43),(8346,41,45),(7561,41,52),(11149,42,43),(0x2f714,43,45),(0xaed26,43,46),(0x3ff09,43,47),(0x2f04ac,43,49),(0x33954,43,53),(0x2adc8,45,47),(0x78f5c,45,51),(0xbf4c2,45,52),(0x37d64c,46,48),(0x5208b,46,51),(31600,46,52),(0x179125,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(40749,![0,1,0,3,1,-2,0,0,-2,-3,-1,2,4]),(963,![6,-13,5,-35,-8,9,-12,1,9,40,-10,16,-22]),(132,![17,-18,4,28,-10,-8,29,-1,-21,-28,-24,2,40]),(257,![12,-11,40,-39,-10,-17,5,1,-18,30,-33,21,-7]),(2191,![28,0,4,33,-30,-21,2,25,2,-6,22,34,-40]),(0x1cd05,![1,0,1,4,-1,-1,0,0,-3,-2,-1,-1,4]),(94,![5,-2,12,36,-5,-9,5,-5,-26,-21,-6,-6,40]),(1290,![4,-10,-40,29,13,12,3,2,18,-11,14,-20,-6]),(73,![3,13,20,8,-24,32,0,32,15,-26,-40,-23,-17])]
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
theorem conclusion : AffineWireTree.Solves t2073 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2073

namespace W113Vega13.C00.N2075
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2075
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2075.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x50d2d,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02013402]⟩,⟨2,85560,0x110201010001,[.raw 2 0x35fddfd 23 0x136020a340f2f052e052d021908180216041404101913]⟩,⟨2,14310,0x110101020001,[.raw 2 0x35ddffd 8 0x136020130020104]⟩,⟨2,0x1f056,0x110102010001,[.raw 2 0x35dfdfd 14 0x13602013401320130012f012d0a]⟩,⟨2,61731,0x101201010011,[.raw 2 0x377ddf5 21 0x5340a2f052e052b041d02190218020d0f11013202]⟩,⟨2,48132,0x1000102110100,[.raw 2 0x1fdf5df 14 0x13601320130012f012d0a013402]⟩,⟨2,5650,0x1001200111001,[.raw 2 0x1f7f57d 8 0x12e020004013502]⟩,⟨2,19854,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12e021e361e35052f012a0a1f0a1a02160a073c11]⟩,⟨2,0x32e06,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012f020a04]⟩,⟨2,1164,0x1010210101100,[.raw 2 0x1df775f 21 0x1320205340a2f052e052b041d02190218020d0f11]⟩,⟨2,34120,0x1010110201100,[.raw 2 0x1dd7f5f 21 0x132020534052f052e0a2b1423041d0419020e0f11]⟩,⟨2,62975,0x110211000110,[.raw 2 0x35f5fd7 8 0x13502012e020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2075.length) := [(2421,0,0),(4107,0,1),(4864,0,2),(4836,0,3),(4623,0,4),(4613,0,5),(4025,0,6),(4899,0,7),(4538,0,8),(4633,0,9),(4572,0,10),(4807,0,11),(4352,0,12),(0x767d04,0,35),(2825,1,1),(4043,1,2),(3543,1,3),(4730,1,4),(4334,1,5),(5688,1,6),(4094,1,7),(4369,1,8),(4982,1,9),(4413,1,10),(3972,1,11),(5119,1,12),(0x9d2bd,1,47),(2416,2,2),(5232,2,3),(4429,2,4),(4706,2,5),(4015,2,6),(4838,2,7),(4753,2,8),(4241,2,9),(4756,2,10),(4993,2,11),(4220,2,12),(2900,3,3),(3995,3,4),(5043,3,5),(3503,3,6),(4764,3,7),(5026,3,8),(4045,3,9),(5034,3,10),(5273,3,11),(3778,3,12),(10107,3,39),(2485,4,4),(4356,4,5),(4726,4,6),(4745,4,7),(4317,4,8),(5084,4,9),(4323,4,10),(4404,4,11),(4801,4,12),(0x2d98fe,4,46),(2376,5,5),(4380,5,6),(4560,5,7),(4749,5,8),(4300,5,9),(4726,5,10),(4752,5,11),(4417,5,12),(2856,6,6),(4013,6,7),(4379,6,8),(5044,6,9),(4399,6,10),(3894,6,11),(5165,6,12),(2466,7,7),(4543,7,8),(4580,7,9),(4548,7,10),(4841,7,11),(4297,7,12),(0x2da45,7,32),(87538,7,48),(0xabcc7,7,53),(2383,8,8),(4277,8,9),(4757,8,10),(4755,8,11),(4408,8,12),(2386,9,9),(4229,9,10),(4252,9,11),(5081,9,12),(2382,10,10),(4709,10,11),(4414,10,12),(0xed0a7,10,47),(2498,11,11),(4213,11,12),(0x16d7b2,11,48),(2429,12,12),(73830,13,45),(0x2d395,13,46),(0x997f9,13,52),(0x1c4c2e,14,35),(0x6dcc8,15,35),(86908,15,52),(0x7bfc6,16,35),(0x3610c,16,45),(0x66aad,16,48),(0x5f0e1,16,54),(66514,18,35),(0x96350,20,52),(0x5a2d4,20,53),(0x38903,22,35),(0x4dd9c,22,46),(0x1e471,23,52),(0x6af88,24,35),(0x293cf,24,53),(0x9f1e9,25,43),(0x7f902,25,45),(87792,25,48),(0x854ef,25,52),(0x20886,25,54),(0xab4fb,26,35),(36157,26,46),(25569,26,53),(0x26937,27,35),(0x4dc44,28,54),(0x10fb13,29,35),(0xae5eb,29,46),(0xb8768,29,47),(0x2dc35,29,54),(0x42ef9,30,52),(39731,30,54),(1947,32,52),(0x20554,33,46),(0x57552,33,47),(0x49336,33,52),(41336,33,54),(0xc5ac3,34,43),(0x38471,34,45),(0x206577,34,46),(0x22eea0,34,53),(0xd67f4,35,43),(0x34f777,35,44),(0x163e3e,35,51),(0x870ab,37,45),(0x1f952,37,48),(40606,39,43),(20370,39,44),(8789,39,48),(54032,40,48),(31298,41,52),(0x7c395,43,47),(0x1f569c,43,49),(0x88412,43,53),(77363,45,47),(0x39a594,46,48),(0x40ce6,46,53),(0xd0aa0,46,54),(0x1a2662,47,48),(0x86508,49,54),(20987,50,52),(75437,50,53),(88001,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(20255,![0,1,-1,2,1,-1,1,0,-1,-3,-1,2,4]),(74672,![1,1,0,2,2,-3,-1,-1,-3,-1,0,2,4]),(588,![14,6,-11,29,16,-9,13,12,-9,-40,-11,-4,32]),(1125,![26,-18,3,-23,40,-20,-23,35,-20,26,-24,7,3]),(127,![14,-36,21,40,-12,11,-38,13,11,-19,10,23,-23])]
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
theorem conclusion : AffineWireTree.Solves t2075 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2075

namespace W113Vega13.C00.N2078
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2078
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2078.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x42026e06568d4bb8,0x1000100211100,[.raw 2 0x1fdfd5f 15 0x12c020f380534021b0619020d0a0b]⟩,⟨2,0x3846b1f5a5cf41a0,0x110100201100,[.raw 2 0x35dff5f 22 0x13802012a01290128012701261421141a461901af11]⟩,⟨2,0x2dbaed036cdedec,0x1010210101100,[.raw 2 0x1df775f 21 0x1320205340a2f052e052b041d02190218020d0f11]⟩,⟨2,0x2090535fc8723d4c,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013602]⟩,⟨2,0x11126bc6fb001ae4,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012f020a04]⟩,⟨2,0x10eeea01a74b744e,0x110201000111,[.raw 2 0x35fdfd5 10 0x12f020a04012e020704]⟩,⟨2,0x335e6f75a7592eaa,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,0x156a786a6bf37154,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013802]⟩,⟨2,0x24c7ccc45b32072,0x110211000110,[.raw 2 0x35f5fd7 8 0x135020137020904]⟩,⟨2,0xa5955a265512082,0x110211000111,[.raw 2 0x35f5fd5 8 0x135020004012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2078.length) := [(0xf9a9beb00677b7d0,3,13),(0x1028ddf876c52463a,7,47),(0xb3c443687c26070,13,13),(0x3f8ab1bf769d414c,13,14),(0xb99863b45e562fc,13,43),(0xd637319f39c69aa4,13,44),(0x302f985d8118d9e6,13,48),(0x208ff0c4b78f08d2,13,54),(0x43b2df969d80070,14,26),(0x82439c76eeecaaa0,14,35),(0x2b399ad1c96fd598,14,43),(0x1ed416103d9b13aa,14,55),(0x42fc779e75238672,14,56),(0x5844b48907b2e274,15,52),(0x2a1b1c442aa7ecdc,15,54),(0xa91e3d2ac849fa28,15,56),(0x271fca9b25f2bf8,16,48),(0x112dd6dbc36d09e8,21,25),(0x843ae0ba9cc8e50,21,52),(0x13215c6a8e9e5618,21,53),(0x121b73fca7e7dae,22,39),(0x1a907360065c18a,22,40),(0x389c97f5bce7af94,23,25),(0xbe771310b005aa0,23,35),(0x42e78368f2652e4,23,53),(0x66ec3cfb874cdc0,24,24),(0x233d6d572b0ede7c,24,25),(0x1065e03e3dec8002,24,53),(0x4c607cca24d85f32,24,56),(0x3917b38f82109d0,25,25),(0x20a0a8cbccb55174,25,45),(0x3ae835fa808e4706,25,47),(0x50d0d04ea89cf11a,26,54),(0x27afa570a001a512,27,53),(0x13c50e78f05cb2e6,27,56),(0x5d7b59d0875285c,29,40),(0x2eb404be034fba3e,29,45),(0x8716a9d465b233e8,29,46),(0x1a821ce208082d4a,29,47),(0x39a7d30d039a398,29,56),(0x22ac10b654f8d8bc,30,45),(0x27f9fc9309e1f6da,31,47),(0x697cef08b4b2e16a,31,50),(0x3ed63691fa56414a,31,52),(0x1da0048ffe8c067c,32,46),(0x1b0c45bd7139152,32,47),(0x1feb567c3a801548,32,49),(0x113a990860f8df5c,32,53),(0xf606fb40a5203e18,33,35),(0x57180d485a02cafa,33,47),(0x2aeca2ff83145086,33,49),(0x55f420f2134bcde4,33,52),(0x16b4e3bc6d23aeb4,33,55),(0x7136581b86ad70b8,34,47),(0x43ab06f28bd109de,35,44),(0x108c67e8855c09c12,35,46),(0xdfe989afecb70f9e,35,47),(0x56d206113870dd66,35,49),(0x10a27ab70714ed468,35,55),(0x5cc7960bbcefff1,38,56),(0x44ca9c684d16137,39,48),(0x3bb810c1a48475,39,56),(0x104734f06f2494f6,40,48),(0x96dbd516bd84b77,40,51),(0xbf64a8f5ef4e0f4,41,52),(0x71fcdf382b4d1dc,42,56),(0x2d9c1517eb950d71,43,44),(0x10b523f9075c84b7,43,45),(0xb6bf4f43889c2408,43,46),(0x516110bc58634485,43,48),(0x10065cc81404d5428,44,44),(0x1110fbe30d0985c20,44,49),(0x5ced7035597f233c,45,51),(0x3b056b49d6fa9d41,45,55),(0x2b627e8ab4c5dff0f,46,48),(0x1b5b210a9ef129f22,46,53),(0x9c2583d7427d8d40,47,51),(0x9a3ac14c76b6ce8f,47,53),(0x490ecf2434c40507,51,51),(0xcababc4eb5db2202,51,55),(0x6ebf230784123793,52,53)]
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
theorem conclusion : AffineWireTree.Solves t2078 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2078

namespace W113Vega13.C00.N2079
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2079
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2079.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x22aec,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02013402]⟩,⟨2,47670,0x101201010011,[.raw 2 0x377ddf5 21 0x5340a2f052e052b041d02190218020d0f11013202]⟩,⟨2,0x251dd,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013602]⟩,⟨2,15611,0x1001200111001,[.raw 2 0x1f7f57d 8 0x137020904013502]⟩,⟨2,0x1d970,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,0x18bc5,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e020135020004]⟩,⟨2,34754,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012f020a04]⟩,⟨2,0x1ded0,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13802012b020a04]⟩,⟨2,12772,0x110201000111,[.raw 2 0x35fdfd5 10 0x12f020a04012e020704]⟩,⟨2,0x3d09c,0x100100121100,[.raw 2 0x37df75f 8 0x12b020138020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2079.length) := [(39221,0,0),(78123,0,1),(78525,0,2),(78327,0,3),(78100,0,4),(78294,0,5),(78131,0,6),(78390,0,7),(78308,0,8),(78358,0,9),(78146,0,10),(78359,0,11),(78070,0,12),(39200,1,1),(77902,1,2),(78220,1,3),(78425,1,4),(78191,1,5),(78134,1,6),(78363,1,7),(78145,1,8),(78351,1,9),(78317,1,10),(78056,1,11),(78989,1,12),(0x7bda3,1,52),(39431,2,2),(78416,2,3),(77959,2,4),(78224,2,5),(77802,2,6),(78393,2,7),(78380,2,8),(78267,2,9),(78017,2,10),(78470,2,11),(78165,2,12),(0x376927,2,35),(39232,3,3),(78245,3,4),(78103,3,5),(78114,3,6),(78055,3,7),(78271,3,8),(78033,3,9),(78377,3,10),(78614,3,11),(78341,3,12),(39211,4,4),(78218,4,5),(78309,4,6),(78180,4,7),(78174,4,8),(78256,4,9),(78414,4,10),(78199,4,11),(78582,4,12),(0x5a16e,4,46),(39260,5,5),(78613,5,6),(78390,5,7),(78465,5,8),(78356,5,9),(78267,5,10),(77952,5,11),(77800,5,12),(39259,6,6),(78453,6,7),(78657,6,8),(78303,6,9),(78513,6,10),(77596,6,11),(78291,6,12),(0x11163f,6,43),(39311,7,7),(78010,7,8),(78764,7,9),(77904,7,10),(78135,7,11),(77894,7,12),(0x7cef6,7,45),(39324,8,8),(77970,8,9),(78419,8,10),(78286,8,11),(77472,8,12),(39422,9,9),(77928,9,10),(78013,9,11),(78256,9,12),(39287,10,10),(78421,10,11),(78178,10,12),(0x39c135,10,35),(0x7c74b9,10,46),(0x1f2c15,10,47),(39309,11,11),(78937,11,12),(0x2bc1a4,11,48),(39329,12,12),(71914,13,46),(0x5d351,13,52),(10187,13,55),(0x22399,13,56),(0x1c4f9,14,35),(87843,14,43),(18794,14,55),(0x49327,21,35),(0x288d5,21,53),(0xdbf2c,22,35),(20034,22,40),(0x1874a,22,47),(0x287cc,22,49),(0x52d02,25,45),(95380,25,53),(0x19ed6,26,49),(0x63428,29,35),(26461,29,40),(0x21197,29,45),(57608,29,46),(0x97feb,29,47),(0x2f32f,29,52),(0x38fba,31,49),(0x3440c,32,47),(0x72401,34,46),(0x31421,34,50),(0x12d854,34,52),(0x21339,34,54),(0x164970,34,56),(0x7d7e6,35,44),(0x1077c4,35,47),(0x140f78,35,50),(0x435f9b,35,51),(28765,36,50),(0x5ebc5,36,56),(5405,40,44),(27228,40,48),(71393,40,51),(48683,40,56),(0x20167,43,44),(0x168cdb,43,46),(0x191228,43,47),(0x62fb7,43,48),(0xd6911,43,50),(51424,43,51),(0xa379b,43,56),(0x1e7ae,44,46),(0xc3f94,44,47),(0x161cee,44,52),(0xe4d6f,45,46),(0x329ee,45,51),(0x198c3,46,46),(0x188bcc,46,48),(0x6f184,46,53),(0x916f3,47,51),(69749,48,49),(0x449f0,48,55),(0x506d5,49,53),(0x1ac94,49,54),(0x19b67c,49,56),(0xf2b56,50,53),(0x6eb61,51,51),(71122,51,53),(0x171587,52,53),(0x38c2b,52,56),(91136,53,55),(0x88a91,54,55),(0xe3dac,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(951,![4,-14,-2,-14,-8,25,24,16,23,9,-2,-31,-40]),(171,![21,-19,40,7,-19,-4,-26,13,-1,9,-19,15,-15]),(424,![2,-27,-9,4,-6,6,-28,20,23,0,12,-29,40]),(5006,![2,-19,4,18,-5,0,1,-28,32,-40,25,17,-15])]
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
theorem conclusion : AffineWireTree.Solves t2079 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2079

namespace W113Vega13.C00.N2080
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2080
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2080.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,13107,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02013402]⟩,⟨2,0x827ff,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020137020004]⟩,⟨2,55321,0x110201000111,[.raw 2 0x35fdfd5 10 0x12f020a04012e020704]⟩,⟨2,50558,0x101201010011,[.raw 2 0x377ddf5 21 0x5340a2f052e052b041d02190218020d0f11013202]⟩,⟨2,0x2b0cd,0x110101012001,[.raw 2 0x35dddfd 6 0x13302013602]⟩,⟨2,4695,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012f020a04]⟩,⟨2,85648,0x1001010111200,[.raw 2 0x1f7757f 8 0x13002012f020a04]⟩,⟨2,79810,0x110211000110,[.raw 2 0x35f5fd7 8 0x13502012e020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2080.length) := [(25638,0,0),(51258,0,1),(51297,0,2),(51365,0,3),(51222,0,4),(51236,0,5),(51206,0,6),(51303,0,7),(51170,0,8),(51271,0,9),(51283,0,10),(51284,0,11),(51405,0,12),(25605,1,1),(51141,1,2),(51133,1,3),(51412,1,4),(51278,1,5),(51288,1,6),(51171,1,7),(51302,1,8),(51323,1,9),(51223,1,10),(51240,1,11),(51187,1,12),(25542,2,2),(51128,2,3),(51419,2,4),(51286,2,5),(51327,2,6),(51188,2,7),(51336,2,8),(51344,2,9),(51240,2,10),(51261,2,11),(51168,2,12),(25617,3,3),(51261,3,4),(51403,3,5),(51291,3,6),(51366,3,7),(51389,3,8),(51308,3,9),(51320,3,10),(51161,3,11),(51098,3,12),(25540,4,4),(51312,4,5),(51208,4,6),(51329,4,7),(51228,4,8),(51261,4,9),(51335,4,10),(51190,4,11),(51197,4,12),(0x6c954,4,45),(0x2f1d32,4,49),(25551,5,5),(51267,5,6),(51203,5,7),(51119,5,8),(51162,5,9),(51191,5,10),(51412,5,11),(51533,5,12),(25620,6,6),(51281,6,7),(51275,6,8),(51245,6,9),(51253,6,10),(51246,6,11),(51243,6,12),(25627,7,7),(51201,7,8),(51232,7,9),(51228,7,10),(51343,7,11),(51434,7,12),(0x13518c,7,46),(0x281124,7,55),(25578,8,8),(51174,8,9),(51219,8,10),(51450,8,11),(51521,8,12),(25584,9,9),(51214,9,10),(51307,9,11),(51370,9,12),(25621,10,10),(51317,10,11),(51344,10,12),(0xb15f9,10,49),(25543,11,11),(50933,11,12),(25402,12,12),(0x446aa1,12,35),(0x9910c,12,51),(52848,13,13),(0x83d34,13,44),(0x1de41,13,45),(0x8bb27,13,48),(0x513e2,13,51),(0x61312,13,54),(0xc1599,14,35),(48266,14,52),(0x1b02b,15,35),(0x9fd91,17,35),(0x5957e,19,35),(55775,20,43),(0x5ac41,22,35),(10322,22,39),(2668,22,40),(0x32ad7,22,43),(0x20c10,22,47),(0x252e8,22,49),(0x8cb9c,24,43),(0x7d1f2,24,46),(0x504ec,24,50),(0x16b9f8,25,36),(0x53898,25,43),(0x783cf,25,46),(0x335ab,26,35),(0x1d350,26,43),(0x50f2a,27,35),(0x25153,29,35),(40641,29,40),(77585,29,43),(0x9d9bf,29,46),(0xa2bba,29,47),(30978,31,40),(94059,31,47),(0x29105,31,50),(0x1acc8,32,36),(0x345aa,32,46),(0x43212,33,49),(0x825e5,34,43),(73230,34,44),(0x17e4e7,34,49),(0x218514,34,54),(0x24f968,34,55),(74389,35,40),(63660,35,41),(6162,35,42),(0x32e209,35,51),(0x2d0fd9,36,43),(0x2ae158,36,51),(5713,39,55),(81164,40,51),(22849,40,55),(0x5e625,43,43),(0x1e301e,43,44),(0x384f9,44,45),(0xaf99e,44,49),(0xc16dc,44,51),(22474,45,45),(0x73d93,45,48),(0x12907a,46,48),(0x1891f6,46,51),(0x2b8bd1,46,55),(0x1b5b9,47,47),(0x95481,47,49),(0xf1c87,47,51),(0x9dcef,47,52),(0x283067,47,55),(0x222b2,49,53),(0xf5712,49,55),(0x2bc7e,50,50),(0x11ccd9,50,55),(0xf2c49,51,54),(0xe8fba,52,55),(0x13041d,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1064,![9,-4,-6,-16,-5,22,-1,11,22,10,8,-25,-40]),(0x198bd,![4,-3,1,-2,-2,-1,0,0,-1,1,0,1,1])]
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
theorem conclusion : AffineWireTree.Solves t2080 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N2080

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve2080 : AffineWireTree.Solves t2080 goal := N2080.conclusion
theorem solve2079 : AffineWireTree.Solves t2079 goal := N2079.conclusion
theorem solve2078 : AffineWireTree.Solves t2078 goal := N2078.conclusion
theorem solve2077 : AffineWireTree.Solves t2077 goal := AffineWireTree.combine t2077 l2077 goal solve2078 solve2079
theorem solve2076 : AffineWireTree.Solves t2076 goal := AffineWireTree.combine t2076 l2076 goal solve2077 solve2080
theorem solve2075 : AffineWireTree.Solves t2075 goal := N2075.conclusion
theorem solve2074 : AffineWireTree.Solves t2074 goal := AffineWireTree.combine t2074 l2074 goal solve2075 solve2076
theorem solve2073 : AffineWireTree.Solves t2073 goal := N2073.conclusion
theorem solve2072 : AffineWireTree.Solves t2072 goal := AffineWireTree.combine t2072 l2072 goal solve2073 solve2074
theorem solve2071 : AffineWireTree.Solves t2071 goal := N2071.conclusion
theorem solve2070 : AffineWireTree.Solves t2070 goal := N2070.conclusion
theorem solve2069 : AffineWireTree.Solves t2069 goal := N2069.conclusion
theorem solve2068 : AffineWireTree.Solves t2068 goal := AffineWireTree.combine t2068 l2068 goal solve2069 solve2070
theorem solve2067 : AffineWireTree.Solves t2067 goal := N2067.conclusion
theorem solve2066 : AffineWireTree.Solves t2066 goal := N2066.conclusion
theorem solve2065 : AffineWireTree.Solves t2065 goal := AffineWireTree.combine t2065 l2065 goal solve2066 solve2067
theorem solve2064 : AffineWireTree.Solves t2064 goal := AffineWireTree.combine t2064 l2064 goal solve2065 solve2068
theorem solve2063 : AffineWireTree.Solves t2063 goal := AffineWireTree.combine t2063 l2063 goal solve2064 solve2071
theorem solve2062 : AffineWireTree.Solves t2062 goal := N2062.conclusion
theorem solve2061 : AffineWireTree.Solves t2061 goal := N2061.conclusion
theorem solve2060 : AffineWireTree.Solves t2060 goal := AffineWireTree.combine t2060 l2060 goal solve2061 solve2062
theorem solve2059 : AffineWireTree.Solves t2059 goal := AffineWireTree.combine t2059 l2059 goal solve2060 solve2063
theorem solve2058 : AffineWireTree.Solves t2058 goal := AffineWireTree.combine t2058 l2058 goal solve2059 solve2072
theorem solve2057 : AffineWireTree.Solves t2057 goal := N2057.conclusion
theorem solve2056 : AffineWireTree.Solves t2056 goal := N2056.conclusion
theorem solve2055 : AffineWireTree.Solves t2055 goal := AffineWireTree.combine t2055 l2055 goal solve2056 solve2057
theorem solve2054 : AffineWireTree.Solves t2054 goal := N2054.conclusion
theorem solve2053 : AffineWireTree.Solves t2053 goal := N2053.conclusion
theorem solve2052 : AffineWireTree.Solves t2052 goal := N2052.conclusion
theorem solve2051 : AffineWireTree.Solves t2051 goal := N2051.conclusion
theorem solve2050 : AffineWireTree.Solves t2050 goal := AffineWireTree.combine t2050 l2050 goal solve2051 solve2052
theorem solve2049 : AffineWireTree.Solves t2049 goal := N2049.conclusion
theorem solve2048 : AffineWireTree.Solves t2048 goal := N2048.conclusion
theorem solve2047 : AffineWireTree.Solves t2047 goal := AffineWireTree.combine t2047 l2047 goal solve2048 solve2049
theorem solve2046 : AffineWireTree.Solves t2046 goal := AffineWireTree.combine t2046 l2046 goal solve2047 solve2050
theorem solve2045 : AffineWireTree.Solves t2045 goal := AffineWireTree.combine t2045 l2045 goal solve2046 solve2053
theorem solve2044 : AffineWireTree.Solves t2044 goal := AffineWireTree.combine t2044 l2044 goal solve2045 solve2054
theorem solve2043 : AffineWireTree.Solves t2043 goal := N2043.conclusion
theorem solve2042 : AffineWireTree.Solves t2042 goal := N2042.conclusion
theorem solve2041 : AffineWireTree.Solves t2041 goal := AffineWireTree.combine t2041 l2041 goal solve2042 solve2043
theorem solve2040 : AffineWireTree.Solves t2040 goal := N2040.conclusion
theorem solve2039 : AffineWireTree.Solves t2039 goal := N2039.conclusion
theorem solve2038 : AffineWireTree.Solves t2038 goal := N2038.conclusion
theorem solve2037 : AffineWireTree.Solves t2037 goal := AffineWireTree.combine t2037 l2037 goal solve2038 solve2039
theorem solve2036 : AffineWireTree.Solves t2036 goal := AffineWireTree.combine t2036 l2036 goal solve2037 solve2040
theorem solve2035 : AffineWireTree.Solves t2035 goal := N2035.conclusion
theorem solve2034 : AffineWireTree.Solves t2034 goal := AffineWireTree.combine t2034 l2034 goal solve2035 solve2036
theorem solve2033 : AffineWireTree.Solves t2033 goal := AffineWireTree.combine t2033 l2033 goal solve2034 solve2041
theorem solve2032 : AffineWireTree.Solves t2032 goal := AffineWireTree.combine t2032 l2032 goal solve2033 solve2044
theorem solve2031 : AffineWireTree.Solves t2031 goal := AffineWireTree.combine t2031 l2031 goal solve2032 solve2055
theorem solve2030 : AffineWireTree.Solves t2030 goal := AffineWireTree.combine t2030 l2030 goal solve2031 solve2058
theorem solve2029 : AffineWireTree.Solves t2029 goal := N2029.conclusion
theorem solve2028 : AffineWireTree.Solves t2028 goal := N2028.conclusion
theorem solve2027 : AffineWireTree.Solves t2027 goal := AffineWireTree.combine t2027 l2027 goal solve2028 solve2029
theorem solve2026 : AffineWireTree.Solves t2026 goal := AffineWireTree.combine t2026 l2026 goal solve2027 solve2030
theorem solve2025 : AffineWireTree.Solves t2025 goal := N2025.conclusion
theorem solve2024 : AffineWireTree.Solves t2024 goal := N2024.conclusion
theorem solve2023 : AffineWireTree.Solves t2023 goal := N2023.conclusion
theorem solve2022 : AffineWireTree.Solves t2022 goal := AffineWireTree.combine t2022 l2022 goal solve2023 solve2024
theorem solve2021 : AffineWireTree.Solves t2021 goal := N2021.conclusion
theorem solve2020 : AffineWireTree.Solves t2020 goal := N2020.conclusion
theorem solve2019 : AffineWireTree.Solves t2019 goal := AffineWireTree.combine t2019 l2019 goal solve2020 solve2021
theorem solve2018 : AffineWireTree.Solves t2018 goal := N2018.conclusion
theorem solve2017 : AffineWireTree.Solves t2017 goal := AffineWireTree.combine t2017 l2017 goal solve2018 solve2019
theorem solve2016 : AffineWireTree.Solves t2016 goal := AffineWireTree.combine t2016 l2016 goal solve2017 solve2022
theorem solve2015 : AffineWireTree.Solves t2015 goal := AffineWireTree.combine t2015 l2015 goal solve2016 solve2025
theorem solve2014 : AffineWireTree.Solves t2014 goal := N2014.conclusion
theorem solve2013 : AffineWireTree.Solves t2013 goal := N2013.conclusion
theorem solve2012 : AffineWireTree.Solves t2012 goal := N2012.conclusion
theorem solve2011 : AffineWireTree.Solves t2011 goal := AffineWireTree.combine t2011 l2011 goal solve2012 solve2013
theorem solve2010 : AffineWireTree.Solves t2010 goal := N2010.conclusion
theorem solve2009 : AffineWireTree.Solves t2009 goal := N2009.conclusion
theorem solve2008 : AffineWireTree.Solves t2008 goal := AffineWireTree.combine t2008 l2008 goal solve2009 solve2010
theorem solve2007 : AffineWireTree.Solves t2007 goal := N2007.conclusion
theorem solve2006 : AffineWireTree.Solves t2006 goal := AffineWireTree.combine t2006 l2006 goal solve2007 solve2008
theorem solve2005 : AffineWireTree.Solves t2005 goal := AffineWireTree.combine t2005 l2005 goal solve2006 solve2011
theorem solve2004 : AffineWireTree.Solves t2004 goal := AffineWireTree.combine t2004 l2004 goal solve2005 solve2014
theorem solve2003 : AffineWireTree.Solves t2003 goal := N2003.conclusion
theorem solve2002 : AffineWireTree.Solves t2002 goal := N2002.conclusion
theorem solve2001 : AffineWireTree.Solves t2001 goal := N2001.conclusion
theorem solve2000 : AffineWireTree.Solves t2000 goal := N2000.conclusion
theorem solve1999 : AffineWireTree.Solves t1999 goal := AffineWireTree.combine t1999 l1999 goal solve2000 solve2001
theorem solve1998 : AffineWireTree.Solves t1998 goal := AffineWireTree.combine t1998 l1998 goal solve1999 solve2002
theorem solve1997 : AffineWireTree.Solves t1997 goal := N1997.conclusion
theorem solve1996 : AffineWireTree.Solves t1996 goal := N1996.conclusion
theorem solve1995 : AffineWireTree.Solves t1995 goal := AffineWireTree.combine t1995 l1995 goal solve1996 solve1997
theorem solve1994 : AffineWireTree.Solves t1994 goal := AffineWireTree.combine t1994 l1994 goal solve1995 solve1998
theorem solve1993 : AffineWireTree.Solves t1993 goal := AffineWireTree.combine t1993 l1993 goal solve1994 solve2003
theorem solve1992 : AffineWireTree.Solves t1992 goal := AffineWireTree.combine t1992 l1992 goal solve1993 solve2004
theorem solve1991 : AffineWireTree.Solves t1991 goal := N1991.conclusion
theorem solve1990 : AffineWireTree.Solves t1990 goal := N1990.conclusion
theorem solve1989 : AffineWireTree.Solves t1989 goal := AffineWireTree.combine t1989 l1989 goal solve1990 solve1991
theorem solve1988 : AffineWireTree.Solves t1988 goal := AffineWireTree.combine t1988 l1988 goal solve1989 solve1992
theorem solve1987 : AffineWireTree.Solves t1987 goal := N1987.conclusion
theorem solve1986 : AffineWireTree.Solves t1986 goal := N1986.conclusion
theorem solve1985 : AffineWireTree.Solves t1985 goal := AffineWireTree.combine t1985 l1985 goal solve1986 solve1987
theorem solve1984 : AffineWireTree.Solves t1984 goal := N1984.conclusion
theorem solve1983 : AffineWireTree.Solves t1983 goal := AffineWireTree.combine t1983 l1983 goal solve1984 solve1985
theorem solve1982 : AffineWireTree.Solves t1982 goal := N1982.conclusion
theorem solve1981 : AffineWireTree.Solves t1981 goal := AffineWireTree.combine t1981 l1981 goal solve1982 solve1983
theorem solve1980 : AffineWireTree.Solves t1980 goal := AffineWireTree.combine t1980 l1980 goal solve1981 solve1988
theorem solve1979 : AffineWireTree.Solves t1979 goal := AffineWireTree.combine t1979 l1979 goal solve1980 solve2015
theorem solve1978 : AffineWireTree.Solves t1978 goal := AffineWireTree.combine t1978 l1978 goal solve1979 solve2026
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
    have v1977 : Valid t1977 x := by
      refine push_valid 38 t1747 ⟨negLinear l1747, true⟩ x v1747 ?_
      change 0 < evalLinear (negLinear l1747) x
      rw [evalLinear_neg, e1747]
      exact neg_pos.mpr (hneg 5816 (by decide))
    have e1977 : evalLinear l1977 x = signedMass w 4796 := eval_mask w 4796 l1977 (by decide +kernel)
    have v1978 : Valid t1978 x := by
      refine push_valid 38 t1977 ⟨l1977, false⟩ x v1977 ?_
      change 0 ≤ evalLinear l1977 x
      rw [e1977]
      exact hpos 4796 (by decide)
    exact solve1978 x (fun j => hw.nonneg _) (weights_mass w hw) v1978
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := W113Vega13.PhysicalCase.solution
