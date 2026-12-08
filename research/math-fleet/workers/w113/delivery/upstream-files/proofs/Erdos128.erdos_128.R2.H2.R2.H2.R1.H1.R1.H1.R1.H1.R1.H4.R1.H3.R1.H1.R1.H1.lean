import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
def t8835 := AffineClosure.positive t8834 l8834
def l8835 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t8836 := AffineClosure.positive t8835 l8835
def l8836 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t8837 := AffineClosure.positive t8836 l8836
def l8837 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t8838 := AffineClosure.positive t8837 l8837
def l8838 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t8839 := AffineClosure.positive t8838 l8838
def l8839 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8840 := AffineClosure.positive t8839 l8839
def t8841 := AffineClosure.negative t8839 l8839
def l8841 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t8842 := AffineClosure.positive t8841 l8841
def t8843 := AffineClosure.negative t8841 l8841
def t8844 := AffineClosure.negative t8838 l8838
def l8844 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8845 := AffineClosure.positive t8844 l8844
def t8846 := AffineClosure.negative t8844 l8844
def l8846 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t8847 := AffineClosure.positive t8846 l8846
def t8848 := AffineClosure.negative t8846 l8846
def t8849 := AffineClosure.negative t8837 l8837
def l8849 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t8850 := AffineClosure.positive t8849 l8849
def l8850 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t8851 := AffineClosure.positive t8850 l8850
def l8851 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t8852 := AffineClosure.positive t8851 l8851
def l8852 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t8853 := AffineClosure.positive t8852 l8852
def l8853 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8854 := AffineClosure.positive t8853 l8853
def l8854 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t8855 := AffineClosure.positive t8854 l8854
def t8856 := AffineClosure.negative t8854 l8854
def l8856 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t8857 := AffineClosure.positive t8856 l8856
def l8857 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8858 := AffineClosure.positive t8857 l8857
def t8859 := AffineClosure.negative t8857 l8857
def t8860 := AffineClosure.negative t8856 l8856
def l8860 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8861 := AffineClosure.positive t8860 l8860
def t8862 := AffineClosure.negative t8860 l8860
def t8863 := AffineClosure.negative t8853 l8853
def l8863 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t8864 := AffineClosure.positive t8863 l8863
def l8864 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8865 := AffineClosure.positive t8864 l8864
def t8866 := AffineClosure.negative t8864 l8864
def t8867 := AffineClosure.negative t8863 l8863
def l8867 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t8868 := AffineClosure.positive t8867 l8867
def l8868 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t8869 := AffineClosure.positive t8868 l8868
def t8870 := AffineClosure.negative t8868 l8868
def t8871 := AffineClosure.negative t8867 l8867
def l8871 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8872 := AffineClosure.positive t8871 l8871
def t8873 := AffineClosure.negative t8871 l8871
def t8874 := AffineClosure.negative t8852 l8852
def l8874 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8875 := AffineClosure.positive t8874 l8874
def t8876 := AffineClosure.negative t8874 l8874
def l8876 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t8877 := AffineClosure.positive t8876 l8876
def t8878 := AffineClosure.negative t8876 l8876
def t8879 := AffineClosure.negative t8851 l8851
def l8879 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t8880 := AffineClosure.positive t8879 l8879
def l8880 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8881 := AffineClosure.positive t8880 l8880
def l8881 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t8882 := AffineClosure.positive t8881 l8881
def t8883 := AffineClosure.negative t8881 l8881
def t8884 := AffineClosure.negative t8880 l8880
def l8884 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,-1]
def t8885 := AffineClosure.positive t8884 l8884
def l8885 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t8886 := AffineClosure.positive t8885 l8885
def t8887 := AffineClosure.negative t8885 l8885
def t8888 := AffineClosure.negative t8884 l8884
def t8889 := AffineClosure.negative t8879 l8879
def l8889 : Linear 13 := ![-1,1,1,1,1,-1,-1,1,1,-1,1,1,-1]
def t8890 := AffineClosure.positive t8889 l8889
def l8890 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t8891 := AffineClosure.positive t8890 l8890
def l8891 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t8892 := AffineClosure.positive t8891 l8891
def t8893 := AffineClosure.negative t8891 l8891
def t8894 := AffineClosure.negative t8890 l8890
def l8894 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t8895 := AffineClosure.positive t8894 l8894
def l8895 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8896 := AffineClosure.positive t8895 l8895
def t8897 := AffineClosure.negative t8895 l8895
def l8897 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t8898 := AffineClosure.positive t8897 l8897
def t8899 := AffineClosure.negative t8897 l8897
def t8900 := AffineClosure.negative t8894 l8894
def l8900 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t8901 := AffineClosure.positive t8900 l8900
def t8902 := AffineClosure.negative t8900 l8900
def t8903 := AffineClosure.negative t8889 l8889
def l8903 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t8904 := AffineClosure.positive t8903 l8903
def l8904 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t8905 := AffineClosure.positive t8904 l8904
def l8905 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t8906 := AffineClosure.positive t8905 l8905
def t8907 := AffineClosure.negative t8905 l8905
def t8908 := AffineClosure.negative t8904 l8904
def t8909 := AffineClosure.negative t8903 l8903
def l8909 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t8910 := AffineClosure.positive t8909 l8909
def t8911 := AffineClosure.negative t8909 l8909
def t8912 := AffineClosure.negative t8850 l8850
def l8912 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8913 := AffineClosure.positive t8912 l8912
def t8914 := AffineClosure.negative t8912 l8912
def l8914 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t8915 := AffineClosure.positive t8914 l8914
def l8915 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t8916 := AffineClosure.positive t8915 l8915
def l8916 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8917 := AffineClosure.positive t8916 l8916
def t8918 := AffineClosure.negative t8916 l8916
def l8918 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8919 := AffineClosure.positive t8918 l8918
def t8920 := AffineClosure.negative t8918 l8918
def t8921 := AffineClosure.negative t8915 l8915
def l8921 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t8922 := AffineClosure.positive t8921 l8921
def t8923 := AffineClosure.negative t8921 l8921
def l8923 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t8924 := AffineClosure.positive t8923 l8923
def l8924 : Linear 13 := ![1,-1,-1,-1,1,-1,-1,1,-1,1,1,-1,1]
def t8925 := AffineClosure.positive t8924 l8924
def t8926 := AffineClosure.negative t8924 l8924
def t8927 := AffineClosure.negative t8923 l8923
def t8928 := AffineClosure.negative t8914 l8914
def l8928 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t8929 := AffineClosure.positive t8928 l8928
def t8930 := AffineClosure.negative t8928 l8928
def t8931 := AffineClosure.negative t8849 l8849
def l8931 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t8932 := AffineClosure.positive t8931 l8931
def l8932 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8933 := AffineClosure.positive t8932 l8932
def l8933 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8934 := AffineClosure.positive t8933 l8933
def t8935 := AffineClosure.negative t8933 l8933
def t8936 := AffineClosure.negative t8932 l8932
def l8936 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t8937 := AffineClosure.positive t8936 l8936
def l8937 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t8938 := AffineClosure.positive t8937 l8937
def t8939 := AffineClosure.negative t8937 l8937
def l8939 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8940 := AffineClosure.positive t8939 l8939
def t8941 := AffineClosure.negative t8939 l8939
def t8942 := AffineClosure.negative t8936 l8936
def t8943 := AffineClosure.negative t8931 l8931
def l8943 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t8944 := AffineClosure.positive t8943 l8943
def l8944 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t8945 := AffineClosure.positive t8944 l8944
def t8946 := AffineClosure.negative t8944 l8944
def l8946 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8947 := AffineClosure.positive t8946 l8946
def l8947 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8948 := AffineClosure.positive t8947 l8947
def t8949 := AffineClosure.negative t8947 l8947
def t8950 := AffineClosure.negative t8946 l8946
def l8950 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8951 := AffineClosure.positive t8950 l8950
def t8952 := AffineClosure.negative t8950 l8950
def t8953 := AffineClosure.negative t8943 l8943
end W113Vega13.C00

namespace W113Vega13.C00.N8840
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8840
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8840.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x516809534e1716a5a92e,0x1001020111000,[.raw 2 0x1f7f57f 21 0x133023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x2dc933fa0f5ba9e4f0,0x1001010121000,[.raw 2 0x1f7777f 30 0x1330201a53101a52e032a32210a20561d0a1a14190a18140f0a0e028917]⟩,⟨2,0x25265e90d8d1c26c107c,0x2000100111100,[.raw 2 0x3fdf55f 10 0x131020130012e012b06]⟩,⟨2,0xf7a2711133ad2c8159a,0x1000100121100,[.raw 2 0x1fdf75f 24 0x131026933692e01280a200a1e341d0a1b141a140d019b13]⟩,⟨2,0xd5342e527319369586,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904013102]⟩,⟨2,0xe7b3449ade67ae7253c,0x1000010121100,[.raw 2 0x1ff775f 26 0x1330131012e06012a01290128012701261421461d141a01af11]⟩,⟨2,0x7bb55c564ae828ba06,0x110011000112,[.raw 2 0x35f5fd7 26 0x12e0203f42f042a0127039024281f501d50181e141e1203db13]⟩,⟨2,0x335710c006e03dec016,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12b0201310130012e06]⟩,⟨2,0x11700b39c7a3a092047e,0x1001000111002,[.raw 2 0x1f7f57f 21 0x12f023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x4e863f29ae43315a7ac,0x1001000121001,[.raw 2 0x1f7f77d 25 0x12f02233305322831412e01271424021e161d0618020f1e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8840.length) := [(0x27350b815212cccf979c,1,13),(0x365b42c40c571b86652,1,41),(0xa37c431a1e51930b358,13,13),(0x1d509a5ccc2db9511c48,13,33),(0xdc3b88130b2cecf1eaa,13,44),(0x7d6d3db51313a40ffcb4,13,46),(0x6d1b02018ad551083fb2,13,47),(0x3b39b9a28883b91d024,13,50),(0x24605e4be06529bb9994,14,35),(0x39492ad194d4ba97836,14,39),(0x6d6d8ce9481e10bc2f6,14,46),(0x7f9a391178c4327922e,15,39),(0x278613de6f18c2dbbbf6,15,47),(0x81e0a46537cf0f9844,16,16),(0xcada01c5c8a49ae3da4,16,33),(0x82031115fce0eaf7106,16,48),(0x61a9ad1b6fe90e826d2,17,48),(0x1d47760cac98f7d5baa0,18,35),(0x13b030f291ed9753cac,18,46),(0x150e98aa8be015f4f8c,19,19),(0x19ff79d2fc5e4799496,19,49),(0x1380515d1f27e6520b38,20,36),(0xecd29ae76e84fe36f4,21,35),(0x3236f55db8734f3278,21,39),(0x6a6528fa54c7f0352be,21,43),(0xb85ea52332c36763ce4,21,47),(0x13899ab0759ea582a1bc,22,35),(0x9edd2fa324ee1cb8dc0,24,29),(0x57bdde7f37ffbcc1220,25,29),(0x150e98aa8be015f4f8c,25,32),(0xd9ca44c69e6559fabb0,25,33),(0x89ded604ad57720ebcc,25,39),(0x48ef975a2e689154388,25,44),(0x28a23e854d9719cea16c,25,47),(0x895e744136ed551013ac,26,35),(0x58d1be036e05e8b3e1cc,26,36),(0xa197aa175678b5b98,26,39),(0x32539188b2be0fbdc336,26,47),(0x3f1ccf84788637f540c,26,48),(0x6e0af6d9b0245e3e1bf2,26,49),(0x15a103d1d1cf82baa932,26,51),(0x31f1305005e9506af8,27,39),(0x7986683e439b51d1ff2,27,42),(0x4b5b812245fc4c1de6dc,28,36),(0x18a29c014ef6b6859bd0,28,49),(0x1a15798c6d438865cc14,29,29),(0x18ecf1d42d952508394c,29,32),(0x35c9e12c24565f4173a,29,38),(0x6b8580d02520ad3a018,29,41),(0x7154432d61b5d30520,30,39),(0x1a15514800ddc196b0,30,40),(0x259160e42665150de8e,30,43),(0xc65a75f2990b118e1a4,30,44),(0x9c9d73a63809f5ac59a,30,47),(0xb9c34228f1edcfe3e8a0,31,36),(0x3837ef54b71a919792,31,43),(0x2e3bb5f7abf6a2d8c104,31,51),(0x4460b3a49b938b23372,32,39),(0x8cf206914c2ac6c2584,32,43),(0x144b19afd0b85a6fcaa,32,44),(0xa987c88a285d1c312d58,33,35),(0x124cdd528f4b263e721c8,33,36),(0x72144943fcf99b91320,33,39),(0xbf56001f42bbaf66ea3a,33,47),(0xa54073fc4839c36f8d8,35,40),(0x6dcea1a5cb096d43c90,35,41),(0x7f66e1347630368eca,35,42),(0x788c6bcf466d2fe2108,36,38),(0x4ceda829d62b07759da,36,40),(0xe611f291a2df0cdc52c,38,47),(0x936386019454b0df049,38,49),(0xb5de5e680bbc02c5baf,38,51),(0x4822c5a66832016994,39,41),(0xe8d07c36664b24ec5,39,42),(0x8b711777214f20c98b2,39,46),(0x11b7562d92de8f57a2c7,40,46),(0x7acb9583ef4b876c91d,40,49),(0x1140a15f08a32b7b985e,41,47),(0x90d6602057735a062c2,41,49),(0x1fddd755a943ec8e1a2b,41,51),(0x54c8e7d6d99a62681d,42,42),(0x313c3dd7385d1273f67,42,49)]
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
theorem conclusion : AffineWireTree.Solves t8840 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8840

namespace W113Vega13.C00.N8842
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8842
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8842.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x24b126336cac12,0x2000100111100,[.raw 2 0x3fdf55f 10 0x131020130012e012b06]⟩,⟨2,0x20ffdf2cbd7780,0x1001010110002,[.raw 2 0x1f775ff 8 0x134020133020304]⟩,⟨2,0xf85ded375f84,0x2111011000011,[.raw 2 0x3575ff5 10 0x130012e012b06013102]⟩,⟨2,0xbca31c72a756e,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12b0201310130012e06]⟩,⟨2,0x1315dea358af20,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x3f0f0586cfede,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e020131020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8842.length) := [(0xc42bbfd27e68,1,12),(0x1b86c36e229f6,1,39),(0xc83418503a696,1,43),(0x1541c99775f7a58,1,48),(0x5d8f8cd123308e,1,49),(0xbf5f428bd1d48,1,51),(0x6fcfd18205fda0,3,3),(0x57fa2b8dacfb2e,3,47),(0x14d2ef5fe28e0bc,4,36),(0x35bc947a44e7c8,7,30),(0x82559a969575d2,11,48),(0x58739f4531283c,11,49),(0xdbcfa9e75bd3c,13,29),(0x3c58f627ec15f0,13,35),(0x20dfffc1a5fc8c,13,36),(0x46768d3c5e4a8,13,39),(0x11707acb45f6d8,13,44),(0xa3f1faddba136e,13,47),(0x40cca65a4bc4a,13,50),(0xb8b49b799538,14,39),(0x62b9a47944660c,14,46),(0xd0fe59adf9fca,17,46),(0xed6d182d489cc,17,47),(0x3e91c320d44a0,18,50),(0x4053117d3148,20,29),(0x13b202ea13ffa8,24,25),(0x16cb10205ca5a0,24,27),(0xee5ade20276f8,24,29),(0x48982b9cdc4634,24,34),(0xbd45e2f520dfd8,24,36),(0x94aad0ac1614e,24,39),(0xba3b4a1018b6,24,42),(0xd027beaa793ba8,24,47),(0x171758d96fad3c,24,51),(0x111a02d4e0b634,25,29),(0xacbe60b0f12594,25,35),(0x6f2dac00183fa,25,44),(0x66a9945792ad0,26,47),(0x20ed5649d02570,29,29),(0xc812eb370f19c,29,32),(0xf99b8720f958,29,38),(0x20ef50617f1f6,29,39),(0x106039ea99683c,29,43),(0x536a1ac80efe48,29,46),(0x636ffac6ddd4ae,29,49),(0x124cc527551e0,30,30),(0x20eeecd2e38108,30,44),(0xb761be0901e7e,30,52),(0x37c585c122378,32,32),(0x62656232283000,32,35),(0x59626e44b8270c,32,36),(0x16910b8de18d0,32,39),(0xe8f25d1bd22c2,32,43),(0xbc09b74219806,32,44),(0x171225228fe5e2,32,47),(0x8b6dce62d58ac,32,50),(0x2cafe39395ec70,33,44),(0x9db0de846958,33,47),(0x14ba62ef3efd70,33,48),(0x11fa8f11fa38a2,33,49),(0x15ea04aca5eeec,33,50),(0x1e61718b8a7984,34,34),(0xc464cfdf361734,34,52),(0x145bc2ff4e516,35,38),(0xb8cd720b3a38c,35,39),(0x2bd82de37a14c,35,40),(0x774d44c197624,35,41),(0xf9767f523b190a,35,44),(0xad78cf34cd196c,36,44),(0x4119dba19b4b50,36,50),(0x26a8c1787c20,39,44),(0x4d20110afcc5a,39,46),(0x3547b31585a30,39,49),(0x1643554d2d068,39,50),(0x5234a0ee4800f6,43,44),(0x4a9c448b656295,43,50),(0x589da2986015c7,44,46),(0x749cf1f764c86e,46,48),(0x2d8a7f4aa63b6f,46,49),(0x19ab0299d7671f,46,50),(0x5472f8f4f8bf79,46,51),(0x2897d53e1dafaf,47,48),(0x2acc97a3d5a9b7,49,49),(0xb29cc4a113feb,49,51),(0x5e89d71f91ed2e,50,51)]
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
theorem conclusion : AffineWireTree.Solves t8842 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8842

namespace W113Vega13.C00.N8843
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8843
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8843.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x7ec29857cf4057fb8e0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13102012e020904]⟩,⟨2,0x3d10d1bff7b97242c09a,0x2000100111100,[.raw 2 0x3fdf55f 10 0x131020130012e012b06]⟩,⟨2,0x3e1470d6d5f888e8490,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e020131020904]⟩,⟨2,0x72e509874ffe7e8ac22,0x1001011010021,[.raw 2 0x1f75dfd 8 0x132020134022204]⟩,⟨2,0xf8ed0809018955a1e0,0x110011000112,[.raw 2 0x35f5fd7 26 0x12e0203f42f042a0127039024281f501d50181e141e1203db13]⟩,⟨2,0x11f2086fdaba854d43ba,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013402]⟩,⟨2,0x5670e591659de325e20,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013302]⟩,⟨2,0x4493f0fdfc971e7471a,0x2111011000011,[.raw 2 0x3575ff5 10 0x130012e012b06013102]⟩,⟨2,0x1f7c9b3694f592133cf8,0x1001010110021,[.raw 2 0x1f775fd 8 0x132022204013402]⟩,⟨2,0x1ef8337e89c50e78e9e,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12b0201310130012e06]⟩,⟨2,0x842ace5005bd46f9c28,0x1001000111002,[.raw 2 0x1f7f57f 21 0x12f023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x86ecbe7425fa804607c,0x110100101120,[.raw 2 0x35df75f 8 0x134022204013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8843.length) := [(0x4bd4c0040ede516a0e0,11,42),(0x14b75248633ff7c7959c,13,13),(0x48af21273abe29e61ec,13,25),(0x180bf3b0acd6b93fd07c,13,35),(0x2fafe36b59b455bd1f0,13,39),(0xc8bd93e6e2325a87fa8,13,43),(0x6923ad1af9c32e1556e,13,44),(0x57867529a4540b97c612,13,47),(0x4fe0870f2b91383957e,13,52),(0x29e3b5be28b61a2e4f8,14,14),(0x6c3312789d711f148a4a,14,46),(0x1fb752d1b940da1f33e2,14,47),(0xb69d03752edb0ee94f0,14,48),(0x101d9dab4260d5be1254,14,52),(0x354cecebfb22bfe7628c,15,36),(0x209073ddb93ad22c231a,15,44),(0x94c730f8f48becde63c,15,48),(0x174400ce29f2135e3cde,16,48),(0x16662cf228d2e343baa,16,49),(0x4995d3997bf15f309e4,16,50),(0xbacc11138c446a7a3d2,18,46),(0x92bd78e31dca7a4b2da,19,48),(0x3df066fd138a1cf1d3c,20,25),(0x81b8895930ece1163c,21,44),(0x137acbd4b4cb1a2302a8,23,24),(0xcfbca9c710c875db348,23,29),(0xf94eec53a4a18a484c8,23,34),(0xa234788fe8bb79bed3c,24,24),(0x1a345206847b5d82c1bc,24,29),(0x13ce6b8f7d3dde206e50,24,30),(0xadae44196394e2ecf240,24,34),(0x808aeac7617225d5f3fc,24,36),(0x61a5142a87b48228b2c,24,39),(0x1ec9fcb7ede523a13a8,24,40),(0x88d7bab6854f7228de0,24,42),(0xe8e5f6b3d0af35e57c,25,29),(0x14fe1e53f29236c21b78,25,34),(0x1102bd01fa361d837794,25,35),(0x7eca3ab94286c7dfc0,25,38),(0x17bc4af7eac6fd3c7ace,25,49),(0x176bedb5d38f78440adc,26,36),(0x29dfc1aba1e30480e6c,26,43),(0xa98af9739ded417c5736,26,47),(0x651e54bbf1ec50173dc,29,29),(0x42909f036e2fd55f6c0,29,33),(0x10aad18b4a1913b33ea,29,38),(0x3d23a2ba5db3e20cfac,29,41),(0x16d025c3e77ed3fd5a8,29,42),(0x35bc5658200ef4f6be68,29,49),(0x174400ce29f2135e3cde,30,44),(0x157763c077086c728a5c,31,44),(0x761d6529b3bdb483eda,31,47),(0x4a53a22ea1f3d03e59fc,32,36),(0xaef7bdec0aff211974,32,39),(0x7eca3ab94286c7dfc0,32,40),(0xf0e046c05ef7ee1e67c,32,48),(0x59cd48061e2cff9e6a8c,33,36),(0xe29eefa0050dbb1ca0e,33,44),(0x1509035ae6a1bb0f8614,33,47),(0x16d40dfed8fc967566ac,33,48),(0x199c6271fa5a72ef7134,35,39),(0x5f5d02c3e3c683b549a,35,40),(0x206c6fd59b997ccb1b86,35,41),(0x75873c25d5cfb84256,38,44),(0x124faed240d14101c242,38,47),(0xba1aff8a1e440345d6b,39,46),(0x5963ae280d8cf63957a,39,49),(0x1ea935d7666fa850c0,39,50),(0xb681c7493e950f14a97,39,52),(0x39ccc4fee14de57cde7,40,46),(0x26f183ca68c0e4aa8ba,40,52),(0x3c2191a2874eca7887,41,44),(0x3d69426ef45404af7f9,41,47),(0x1dfa762777aabd1dcf5,41,49),(0x62919617e8fb6f20cb,41,50),(0x35d45a6b80d9dd56d76,42,44),(0x8bf8b33153894ce8ca0,42,46),(0x2481d79f797e2dfd6dc,42,52),(0x9ed390d12de8d9ef92e,44,46),(0x18b6df961558b1bbf78d,49,49)]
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
theorem conclusion : AffineWireTree.Solves t8843 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8843

namespace W113Vega13.C00.N8845
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8845
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8845.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x8857060e4ca66e0a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13102012e020904]⟩,⟨2,0x8fab80d68d14e2ca,0x2000100111100,[.raw 2 0x3fdf55f 10 0x131020130012e012b06]⟩,⟨2,0x25bbb39beffcf95c,0x110011000112,[.raw 2 0x35f5fd7 26 0x12e0203f42f042a0127039024281f501d50181e141e1203db13]⟩,⟨2,0x480d7bc1fc364b76,0x1001000211001,[.raw 2 0x1f7fd7d 28 0x12f0219336432193101962e0129042764240a201e1d28191e187d17]⟩,⟨2,0x2d54abf0bc89c8e6,0x1001000111002,[.raw 2 0x1f7f57f 21 0x12f023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x3cdb0508e136a9d2,0x1021011010011,[.raw 2 0x1f75df5 23 0x531052e052c052b0220021d02190218020d0a13013202]⟩,⟨2,0xb55b2ba03f6e930,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013202]⟩,⟨2,0x78e7726ad4f4620,0x120100111100,[.raw 2 0x37df55f 23 0x5330a320531052f0a2e0220041d0218020f0f13012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8845.length) := [(0x58f059c281aa9100,2,39),(0x23f40486ed173d70,6,39),(0x1341561ce4d64ec,9,39),(0x4efdb78ef0412624,13,13),(0x28e4ba8091b67c20,13,32),(0x3a98ecfdd5099dca,13,46),(0xc3018ac3164340a8,13,47),(0x6ed78d4e609f121c,13,49),(0x1b894cfde0d9f7d6,13,51),(0x37caf95dddf33eb4,14,14),(0x586e0ae77d5d6f16,14,47),(0x2903fe28e0e30100,15,44),(0x91c3e838c21a543a,15,47),(0x144aef1c1f2634d0,16,44),(0x799d565bb1240160,16,46),(0x38d638ad87bd6aba,16,51),(0x3b1f3a8ce71bbbc,17,39),(0xff169ebfc46eb444,17,47),(0x4b90a782c518bd40,18,35),(0x7bf320266ac14326,18,46),(0x92f53c5f10598f1a,18,49),(0x1d196400427193c8,18,51),(0x30bf8202e9f25ea0,19,29),(0x16a090d607fd4fede,19,46),(0x43ba4cac336542ba,19,49),(0x857521dc892ec980,21,47),(0x87e3e9ad440b92d4,23,29),(0x1fff9188cf742260,24,24),(0x80f38804b0fb45d0,24,25),(0x3b15941df49de134,24,27),(0x10b246b8f3b8d840,24,29),(0x2c346fcb685b12070,24,36),(0x6041a0ff5ad48ac,24,42),(0x812f1a46ed8ca2e0,24,50),(0x2cb3270f5038b844,25,26),(0x85a96ebf8e46654,25,27),(0x5f4ec5002b3ba404,25,29),(0x6814dbc946f2e16,25,39),(0x25c853c1628c5ea0,25,43),(0x178699839d7cd730,25,44),(0x13e843a45d5c62ea6,25,47),(0x14b4c606e0ad8e638,26,36),(0x4309052874b0f408,26,44),(0x8c199f079db637d2,26,47),(0x3997c79b0c22ae80,26,49),(0x25a4356b35620ad0,27,27),(0xd425d855845938a8,27,50),(0x47d71cda7e5dea14,29,29),(0x1ce1aaf387f11c28,29,30),(0x72884975fd678ec,29,32),(0xc5b4ec79ede11bc,29,39),(0x2dd6d6fc3f10cca,29,41),(0x19c7bedb862ff13c,29,48),(0x111b44dae415fe43a,29,49),(0x178699839d7cd730,31,44),(0x4de47fd0230c5f1c,31,49),(0x3a64ce24c517de44,32,32),(0x3c03fc34f3a3866fc,32,36),(0x3f5e9467b7f1dd4,32,39),(0x398aa85d6c9ef10c,32,43),(0x4a53fed66407a2d8,32,47),(0x13c2549c0a12926c,32,48),(0x722366e2e3601e78,33,36),(0xeb3c2ff925e36d56,33,47),(0x7f93629a6e1c5b00,33,51),(0x2ac5d05356efd926,35,39),(0x1ca277714746b718,36,44),(0x65a5c030ad4a677c,36,51),(0x375ba8479f57289,38,47),(0x15d97392a78e4189,39,46),(0x2ca99b14f6b5e4d4,39,51),(0x1072181783669141,40,47),(0x94bfd57ee964a2c,40,49),(0x5dc48d65442c9ad,40,50),(0x1bdb0a9002ef4c3f,40,51),(0xb80f6706a0fa2a5,41,47),(0xfd823d471f13d48,41,51),(0x78e7726ad4f4620,42,50),(0x31305a8513b1ce094,43,46),(0x2bc4094ddab1c585,44,51),(0x5ee1a0952fd0cd9d,48,51),(0x379d7ea41b5299448,49,51),(0x2f3a68b1bb2f7648,50,50)]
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
theorem conclusion : AffineWireTree.Solves t8845 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8845

namespace W113Vega13.C00.N8847
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8847
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8847.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x116caf0ec20916a60,0x2000100111100,[.raw 2 0x3fdf55f 10 0x131020130012e012b06]⟩,⟨2,0x116f35a59850690e8,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020104]⟩,⟨2,0x7fc969f524c40bd6,0x1021011010011,[.raw 2 0x1f75df5 25 0x534052e0a2c0a2b02210420021d04190418040d1415013202]⟩,⟨2,0x1ec4ed7e9b8cf09c,0x2010010000111,[.raw 2 0x3df7fd5 12 0x134012e012c060130020604]⟩,⟨2,0x25ee8018f12312c2,0x2111011000011,[.raw 2 0x3575ff5 10 0x130012e012b06013102]⟩,⟨2,0x487729dfd3b793d6,0x110100201100,[.raw 2 0x35dff5f 22 0x13202012a01290128012701261421141a461901af11]⟩,⟨2,0x43abda4be41dc668,0x110111200110,[.raw 2 0x35d5fd7 34 0x3903402de2e0b2907270726642301fa2202c01e461d5a1b141a321907cf19012f02]⟩,⟨2,0x2fcfc0ffb4da211c,0x110101000102,[.raw 2 0x35ddfdf 8 0x13302012d020104]⟩,⟨2,0x616bca2d70a4b2aa,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020104012d02]⟩,⟨2,0x1ac2f4c368c88176,0x120100101100,[.raw 2 0x37df75f 25 0x132020534052e0a2c0a2b02210420021d04190418040d1415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8847.length) := [(0x136d3526632bda8bc,1,14),(0x91ff99d955791e90,1,17),(0x33d827d05bc55da,1,38),(0x421827b385de5674,1,39),(0x1a1c0ff9053aa7a34,3,13),(0x468e44a2abada7494,3,25),(0x2fc5d451a784be4a,3,40),(0x8115522a282bf026,6,29),(0x1f0b9d4f4b8008858,7,50),(0x30137d7927c1dd04,13,13),(0x52b61ad94f6b6948,13,33),(0x18fb834a9f21cc18,13,39),(0x62f8e3a8630e1a6e,13,44),(0x37850024893af939a,13,47),(0xafafdf24b2bb3918,13,48),(0x13c266901b96999c,14,14),(0x4e7c9af723c6c026e,14,46),(0x2ce8452f36c8f16c,14,48),(0x2ce827ecfbdd26afe,14,52),(0xb3fc0b512c00a076,15,44),(0x190f8a00b152cb14,15,50),(0x5f9ab8d4e047579e,16,46),(0x5af457c3a0ca480,16,52),(0xdcecd1d632d1ba60,17,29),(0x7fe7edd8e86afc4,17,39),(0x99d8a37909c0b30c,17,48),(0x46a588af879ec004,19,24),(0x1adf5aede142c158c,24,25),(0x9f1e080cb7f2cb58,24,27),(0x2b4dddbb5917407e,24,29),(0x7f094fb6594148ac,24,31),(0x2da1ee42f80fea3a,24,39),(0x9c4f84fad736a14e,24,44),(0x217c6da5be0efb41e,24,47),(0x335d9df485d2f20a0,24,50),(0x23631474c999d8078,24,51),(0x2d896ff610f4a3328,24,52),(0x6733eb1acd4c5e,25,29),(0x1ad4d764813c76f0,25,32),(0x519194f60f3ad7bc4,25,35),(0x1a2367d8223fed6a,25,44),(0x1c2f8b750b16c60b2,26,44),(0x1476556bfd942a02a,26,48),(0x54168568be87ba42,27,29),(0x17a394fd6345d318,27,52),(0xc76be7c367213068,29,29),(0xcd34897ce72e5dc,29,32),(0x7e6260972b1da05,29,38),(0x284682c0728242a,29,39),(0x2be06d5007975ffe2,29,43),(0x4802fbca775497932,29,46),(0x346fc0c6bd7329a93,29,52),(0x72e4ac7b1461b03c,30,32),(0x8a819dd894762340,30,35),(0x110da308f95e3b96c,30,44),(0x78d06ef7782a945a,30,47),(0x363f13fd89476e8a,31,46),(0x9833589f58b83e74,31,50),(0xa0832cbc04b9748e,31,52),(0x214fdc5e8cb522a4,32,32),(0x196f0c1368652fe48,32,36),(0x114dc9831303b4c,32,39),(0x18a79713b1c59c982,32,48),(0xd81a3a3b8b90dfc8,33,36),(0x11d5a34cdf451044a,33,49),(0x13e60459420f6d44,35,39),(0x27899acccb07f204,35,40),(0x2c814d498760b2ad,38,44),(0x83c9a5d4491e7b,39,39),(0x55c9b75709fd6a83,39,46),(0x5b97d7b3f497d29,39,52),(0x5df662c11a8ef2,42,46),(0x17d856441af68f59d,44,46),(0xcbe833af50d2c886,46,48),(0x3e80e5055b5bb493c,46,50),(0x5e4a79e378228831,46,51),(0xa54a3a826598cc1,48,49),(0x4158839c559fd189,48,52),(0x7c0b8e8dfb461055,49,49),(0x34b2ab26c1b27bc41,50,50),(0xf65e2cee9a67abf0,52,52)]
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
theorem conclusion : AffineWireTree.Solves t8847 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8847

namespace W113Vega13.C00.N8848
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8848.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3acef,0x2000100111100,[.raw 2 0x3fdf55f 10 0x131020130012e012b06]⟩,⟨2,74206,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13102012e020904]⟩,⟨2,17978,0x111011002011,[.raw 2 0x3575ff5 6 0x13402013102]⟩,⟨2,98381,0x2111011000011,[.raw 2 0x3575ff5 10 0x130012e012b06013102]⟩,⟨2,7214,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12b0201310130012e06]⟩,⟨2,66933,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e020131020904]⟩,⟨2,0x36b25,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020133020104]⟩,⟨2,90894,0x110101000112,[.raw 2 0x35ddfd7 8 0x133020104012d02]⟩,⟨2,67510,0x1021011010011,[.raw 2 0x1f75df5 8 0x12b020404013202]⟩,⟨2,7653,0x110011000112,[.raw 2 0x35f5fd7 27 0x12e02053305321e2f052c1424021f041d06180217021404132317]⟩,⟨2,33610,0x120100101100,[.raw 2 0x37df75f 8 0x13202012b020404]⟩,⟨2,70703,0x110100201100,[.raw 2 0x35dff5f 22 0x13202012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8848.length) := [(41416,0,0),(82837,0,1),(83098,0,2),(82709,0,3),(82891,0,4),(82734,0,5),(82738,0,6),(82630,0,7),(82695,0,8),(83033,0,9),(82836,0,10),(83084,0,11),(83154,0,12),(41424,1,1),(82885,1,2),(82877,1,3),(82846,1,4),(82898,1,5),(82840,1,6),(82865,1,7),(82877,1,8),(82853,1,9),(82839,1,10),(82848,1,11),(82880,1,12),(0x3365d,1,13),(0x4f33b,1,14),(0x33553,1,17),(0xf2368,1,24),(0x19db4,1,29),(0x2454ec,1,36),(0xf1439,1,43),(1503,1,44),(0x1d8149,1,48),(0x212d99,1,49),(0x1fea9,1,51),(41006,2,2),(83371,2,3),(82950,2,4),(83358,2,5),(83160,2,6),(83537,2,7),(83361,2,8),(82230,2,9),(82862,2,10),(82082,2,11),(81867,2,12),(41276,3,3),(82781,3,4),(82537,3,5),(82743,3,6),(82462,3,7),(82592,3,8),(83239,3,9),(82907,3,10),(83329,3,11),(83418,3,12),(0x8353f,3,52),(41464,4,4),(82779,4,5),(82823,4,6),(82755,4,7),(82752,4,8),(82955,4,9),(82872,4,10),(82978,4,11),(82989,4,12),(0x1f5a2b,4,36),(0x7a3a6,4,44),(0xfd5bf,4,50),(41260,5,5),(82746,5,6),(82481,5,7),(82576,5,8),(83235,5,9),(82934,5,10),(83366,5,11),(83429,5,12),(41373,6,6),(82680,6,7),(82739,6,8),(83029,6,9),(82844,6,10),(83122,6,11),(83198,6,12),(0x78600,6,29),(41177,7,7),(82512,7,8),(83369,7,9),(82876,7,10),(83496,7,11),(83640,7,12),(0x12e020,7,44),(0xd3a16,7,50),(41305,8,8),(83225,8,9),(82900,8,10),(83310,8,11),(83410,8,12),(41193,9,9),(82870,9,10),(82294,9,11),(82145,9,12),(41404,10,10),(82814,10,11),(82864,10,12),(41049,11,11),(81972,11,12),(0x75e93,11,44),(0x2760db,11,46),(40875,12,12),(76709,13,29),(10766,13,39),(0x37a9f,13,44),(18593,13,46),(0x12dc1c,13,47),(1274,14,39),(47046,15,44),(0x7d669,24,25),(8516,24,27),(0xa6652,24,36),(15590,24,39),(0x7c8e7,24,44),(60992,24,47),(76322,24,49),(0xeb50a,24,50),(0x6e946,24,51),(0x2b9e5,25,29),(14576,25,32),(0x129c38,25,35),(30681,25,47),(0x8a9d4,25,49),(0x58b83,25,52),(0x24831,29,29),(75888,29,32),(0x3552a,29,36),(18378,29,39),(0x1fc66,29,43),(0x11dbac,29,46),(0x6d8a2,30,44),(0x3c1d4,30,47),(0xc3dca,32,36),(0x6963b,32,48),(0x2ef9a,32,50),(60069,32,52),(0x135c6d,34,49),(0x18d88a,35,35),(0x28f31c,35,36),(95437,35,39),(0x372ec,35,47),(75459,35,48),(0x21754,35,51),(0x3dc8fa,35,52),(0xb1e60,36,46),(0x23a113,36,52),(0x246d2,39,46),(4015,39,47),(0x15f84e,43,46),(47704,44,46),(51724,44,50),(0x663e9,44,52),(0x16757a,46,46),(0x1b1ae,46,52),(0xd6598,47,52),(0xd83c4,49,52),(0x5b1fd,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(47845,![3,0,3,-3,-3,1,-4,1,3,3,-3,-2,-3]),(455,![11,0,-35,20,5,20,11,27,19,-26,-1,-32,-40]),(22042,![1,0,-1,3,0,0,-3,1,1,-1,-1,4,-1]),(0x47015,![3,0,1,-1,0,0,-1,-1,-2,-4,1,0,0])]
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
theorem conclusion : AffineWireTree.Solves t8848 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8848

namespace W113Vega13.C00.N8855
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8855
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8855.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x7742c19c3f96045edc0,0x1021011000011,[.raw 2 0x1f75ff5 17 0x12b020536052f0420021d021802100a0d]⟩,⟨2,0xa7d4b0ac06628ddb04,0x1011011000012,[.raw 2 0x1d75ff7 33 0x12b0201c83701c83602ac2f042a01270390240196225020461f50181e11029317]⟩,⟨2,0x4a04ec8f9fbc0d78b66,0x120100111100,[.raw 2 0x37df55f 17 0x536052f0420021d021802100a0d012b02]⟩,⟨2,0x147cd763d09582c3258,0x102100111100,[.raw 2 0x37df55f 27 0x41373c360530502f032750241a20061d0a1b201802144117012b02]⟩,⟨2,0x27f5d932ee0686f65e6,0x1001011020011,[.raw 2 0x1f75ff5 17 0x133020536052f0420021d021802100a0d]⟩,⟨2,0x3d18bc773798ae97498,0x102001010011,[.raw 2 0x37fddf5 25 0x137020a3614320f2f052c01270220021f0a18041504141915]⟩,⟨2,0x24774de4ccedccff640,0x201001010011,[.raw 2 0x3f7ddf5 25 0x1370201af3601fa2f032a04270d2602de241e1f3c1002c511]⟩,⟨2,0x89c3afa2093083386ba,0x120010000111,[.raw 2 0x37f7fd5 21 0x1360205370530052f0f2b0a240620021802140a11]⟩,⟨2,0xc02d5cec3666b3b360,0x210010000111,[.raw 2 0x3df7fd5 29 0x136020a372d3505340a330a3237300f2f032714241620141704117d19]⟩,⟨2,0x47ba2d328f083278d9a,0x200101010011,[.raw 2 0x3fdddf5 30 0x13702240403f4364b344b3002de2f112717261e205a161e121e0e058a15]⟩,⟨2,0x3087a57e7fc8f8218fa,0x1001000121001,[.raw 2 0x1f7f77d 19 0x12f020a3705360a2b0a24042004180210050f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8855.length) := [(0xa860eff426b719a40bc,1,31),(0x22ee2747ece8ac8544c,13,47),(0x894821fa118963d16b4,14,44),(0x11471171f69cb628d208,15,36),(0x3571bf056bec17dbc74,15,47),(0x44bf9629a30d78a2c1e,15,54),(0x11a4ca5ceb195315c18,16,16),(0x15a49f2a4cca56aa690,16,17),(0x31a9b998d9b27a0830c,16,31),(0x7c4348260be2666bb66,16,47),(0x3715894027edf3b850a,17,53),(0x11210d98c05b1c2163c,18,32),(0x35696e2d5f140c8415c,18,33),(0x3cf7848ac8287ba295e,18,53),(0xc0b92ca86981174f9ba,18,55),(0xd0e610537e8f9d33d6c,20,23),(0x124dc12e16a65448340,20,31),(0xf4cd8090db7d948f8e,20,39),(0x4bd9ad8abdf95bfc80,20,42),(0x46a5b887e2080a6cbbc,20,46),(0x14ace9dd805538ffb18,21,24),(0x724e742b9ab91556f8,21,39),(0x1b43b6c19e187306f62,21,44),(0x2dba67dc17a103379c8,22,25),(0x1193b1e0cb2a4bbefc8,23,32),(0xa6b5b1edbe13a896a2,23,54),(0xcf9458e819b95829b64,23,55),(0xbc6808efe6e22ee618,24,25),(0x1dcf7a469f648470e8c,24,30),(0x1d352619ae17c44b7f0,24,32),(0x10d6a6a032f8f2dcd3e,24,38),(0x9543f68e28ed7f1042,24,40),(0x827ad657e9c701668e,24,41),(0x3f3eecc5220f2047a4,24,42),(0x105bef83046c7325310,25,27),(0x94ec3b1debbfd011c,25,31),(0x2de1bef3a3c58af9fdc,26,36),(0x459777132acd551da88,26,47),(0x579bc5369147d4bb6b0,27,43),(0x7107ef7d5ea2e12b61a,27,51),(0xc2e31899a0fce83f7f8,28,32),(0xeb922f440a4e24cdc80,28,51),(0x64870e3920e1dd2f7c,29,31),(0x6bc82b0ade57d736ac,29,39),(0x3301d988183f69ea2a2,29,43),(0x8a1b638207e11f85e7e,29,46),(0x507ac2405043fa95a04,29,50),(0xa77adb91b18ded31e7c,30,32),(0x2cc3580da9ce252e778,30,47),(0x1cb8055568e5d28f228,31,44),(0x531d7ac5a67f2f1713c,31,47),(0x22c1730f88b86968018,32,32),(0xaecaf31918fc0ca46,32,40),(0xaa7ca32f4fcf7f748c,32,42),(0x83b0d797d508ae5481e,33,52),(0x4b95c457be3bd897e8,33,53),(0xa8316ddd166d20627f0,33,54),(0x670ef36d91a794e7c8,33,55),(0x1b18de0207d09aea9b2,36,38),(0x658bb6b36b003a4d6d8,36,40),(0xea6df6f83fa1c17158,36,41),(0x244432b99a80e2f6dfe,36,42),(0x12ea61b16e67b235d98,38,47),(0x11072e6c955262deaab,38,50),(0xdeedd1d0d39feaffdc,38,54),(0xb4ff05d5b729d1838f,38,55),(0x7cfe11152e1b9c4d3,39,42),(0x7d653db26501f7f87b,39,43),(0x7a7433cb8e85b19a84,39,50),(0x281e5e54dfd83ba4a6e,39,53),(0x1431718d9309698bc19,39,54),(0x28ce2c21d0c36b675bd,40,43),(0x221e88a8e73f292d5d9,40,47),(0x109f69dfd94ba77062d,40,54),(0x1c7c033acfec62753ba,40,55),(0x262c1210b9c226f2cee,41,47),(0x206098022da7ccdc66a,41,54),(0xd552dc96df57e4cb68,42,43),(0xe2d59b97c24ebfd2c,42,53),(0x236ef27e6b6d3a49014,42,55),(0xb3b4dd2d7b0978aebee,53,53)]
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
theorem conclusion : AffineWireTree.Solves t8855 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8855

namespace W113Vega13.C00.N8858
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8858
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8858.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1e8240d5929da42961300a,0x1001010121000,[.raw 2 0x1f7777f 21 0x13902053605350a2402210220021d021802150a11]⟩,⟨2,0x4a9baa6ebd2a88c21ff39c,0x1001020111000,[.raw 2 0x1f7f57f 21 0x139023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x8b8020c179de790bcc928,0x110101020111,[.raw 2 0x35ddfd5 21 0x53605350a2402210220021d021802150a11013902]⟩,⟨2,0xbbf8a8ec27deb58b1151c,0x110020000111,[.raw 2 0x35fffd5 30 0x1360201e13901e13301290e2701c8240a215a20281d3218018c1704bf15]⟩,⟨2,0x1a8c78ee3e475598502c2a,0x210010000111,[.raw 2 0x3df7fd5 25 0x136020a3905350f330f3001270a240820021d0a1202113215]⟩,⟨2,0x7fdb9c0ceac2bcd4b279ae,0x120010000111,[.raw 2 0x37f7fd5 21 0x136020539052f0a2b0a240420021d021402110a11]⟩,⟨2,0x38e5079b8c7757eb9e0c70,0x2101001010011,[.raw 2 0x377ddf5 6 0x13502013702]⟩,⟨2,0x55cba435a7a611762a302,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224020206013102]⟩,⟨2,0x35c9b369d012ef018761a4,0x110101020011,[.raw 2 0x35ddff5 10 0x1320201040139020204]⟩,⟨2,0x3fda501ac777749c9d2bbc,0x1021011000011,[.raw 2 0x1f75ff5 17 0x12b020536052f0420021d021802100a0d]⟩,⟨2,0x33e1ac1ba2385340e3c420,0x1001010121110,[.raw 2 0x1f77757 10 0x1390202020106013202]⟩,⟨2,0x76175b4d7d65968abe570,0x1001011020011,[.raw 2 0x1f75ff5 17 0x133020536052f0420021d021802100a0d]⟩,⟨2,0xf32a69d20839fbd616864,0x1001010121010,[.raw 2 0x1f77777 10 0x1390201040132020204]⟩,⟨2,0x2b46ff4d6586935390902,0x1000121111000,[.raw 2 0x1fdd57f 12 0x13902240206060136020904]⟩,⟨2,0x1346e5e3b1e0e865c773ac,0x110101020001,[.raw 2 0x35ddffd 10 0x1320201390202020106]⟩,⟨2,0x2d357df7adea7e627d6cd8,0x120100111100,[.raw 2 0x37df55f 17 0x536052f0420021d021802100a0d012b02]⟩,⟨2,0xd71a04358299eb5526420,0x1001000112001,[.raw 2 0x1f7f5fd 8 0x12f020138020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8858.length) := [(0x6c4d24f78b945b539a4ee,1,39),(0x189317a0128079d1dc4056,1,40),(0x13e830da2596d22735700d4,13,47),(0x22740cb145e0b9de916654,14,44),(0x38bde5a7d0b75564804bc8,14,53),(0x272fb47f7fda372ac7182,15,47),(0x109e996eaf3f71cea79c8,16,16),(0x11c1a34dd61375486dce1c,16,22),(0x10e163461bda3dc8abab0c,16,26),(0x77d3f15afde6a6a03912c8,16,33),(0x3cc2a3ad0a0ff50181cc1a,16,54),(0x8e878eba6bdc7fbc69a08,16,56),(0x21661cdb58d077d0345b70,17,32),(0x2374b86ef156786fb87a74,17,35),(0x3ebb923cd7b31515c81ea4,18,32),(0x324908a32b65b52dd0968,18,53),(0x10e8961b510c0c3dba4a18,19,32),(0x9f8ce6107d580b1e2a3e0c,19,53),(0x26132ba18e349d7c41d56,20,38),(0x435b7312d5e1b1e385b12,20,39),(0x10e4d1f94675d464806a0,20,41),(0x1be7d24b088d911fd8b8c,20,42),(0x3f5b6ba65571dec9cbfc8e,20,55),(0x7fef4e2553e3e1725334,21,44),(0x1b0463c1b47e1886131be8,22,25),(0x16cd5a9a58753de632c6974,22,36),(0x523603418219007696d500,24,24),(0x21820efc5f52f0370e26d4,24,25),(0x79725e1ba6358005e9c16,24,39),(0x622a05a4baf19041ef52e,24,41),(0x63c737fcb6e36af76a62f4,25,26),(0x513f8bd9d159fdb6ff627c,25,27),(0x1cff4013563de64514a74c,25,28),(0x153295662683fe6516fd04,25,31),(0x26b68a287df2a8d335fe4,25,33),(0x2797233a88525035b9b64,25,39),(0x2316e459fb171cbfe5d3da,25,44),(0x6ceae96914b382ebff94ee,26,47),(0x8a893adfa6dbc9f243cca,26,53),(0x18ce9be421472fb29781f8,27,32),(0x9ce39a63ebdc3502f9da02,27,43),(0x5c4c3dfddcfe8f174e733c,28,32),(0x5318ff296c3d3909460e8,28,36),(0x8b5a9cb26b8709569a60,29,38),(0x23a878a6aa08c799d71a,29,39),(0xdc3ae490aeaa9dd287c52,29,42),(0x8546be57c4703e2d7ada8c,29,43),(0xf2d1084967ce4ce09ee73c,29,50),(0x422da838c9bb7e335900b0,30,32),(0xd904a9cfc8c4f9a6108f8,30,33),(0x4076c5a1c8230ea9bf7db0,31,35),(0xb24fc0fc8f11665302cc8,31,43),(0xa2c43c49914726db335992,31,44),(0x57df6e6e0c2a48f547119c,31,47),(0xdc95b7813bb6c4f0e120,32,42),(0x47ce1575b1a5710e8316d0,33,35),(0x95b538e0079405ac97e08,33,39),(0xb28edc385673dbe88921b6,33,53),(0xdbae9a5d641e8b4914bf2,36,39),(0x3ea2bdbcfb0cf67ecd8d44,36,40),(0x1f751187da1e9c1548e54,38,47),(0xee1b25973b22417f2b,39,39),(0x34017e20cc423b1c929c9,39,42),(0x3081cbf2d547974cab6749,39,51),(0xb9a53427cbee21411c232,39,53),(0x19d62341a196c9a0ae72a1,39,54),(0x13a638829d8c1f728b35d7,40,43),(0x25660b0771bcc6fd5c4c80,40,47),(0x9dd4e3438447a6c76a468,40,54),(0xbda55399e8bc856141140,41,47),(0x75b5606dba4357039f28,41,54),(0x1a7fe6130d709a1b4d6234,42,47),(0x13cf71f952b060f9cb1555,42,54),(0xcfd7b4d1b63dcad6afdb1,42,57),(0x90ced33270c1643a89a171,53,53)]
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
theorem conclusion : AffineWireTree.Solves t8858 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8858

namespace W113Vega13.C00.N8859
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8859
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8859.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xbbf067031183c90a6fc,0x2101001010011,[.raw 2 0x377ddf5 6 0x13502013702]⟩,⟨2,0x8d9f6865844e3552884,0x1021011000011,[.raw 2 0x1f75ff5 17 0x12b020536052f0420021d021802100a0d]⟩,⟨2,0x834b5d50cdfcdf2fd06,0x1001011020011,[.raw 2 0x1f75ff5 17 0x133020536052f0420021d021802100a0d]⟩,⟨2,0xa5885f3b8b56a716344,0x210010000111,[.raw 2 0x3df7fd5 8 0x136020130020604]⟩,⟨2,0x229c41bd224dc87b2dc,0x110010000112,[.raw 2 0x35f7fd7 31 0x1360219390a332d2f052b0127142402210620041d021904180c170211321b]⟩,⟨2,0x118a3bd3c90e9fc5b4e,0x110101000112,[.raw 2 0x35ddfd7 6 0x13902012d02]⟩,⟨2,0xc2e0e6fe9c11fe59e44,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013902]⟩,⟨2,0x42e41632f51581e008c,0x110110002110,[.raw 2 0x35d7fd7 8 0x13802012f020604]⟩,⟨2,0x74c24d95665a85f1e0e,0x120100111100,[.raw 2 0x37df55f 17 0x536052f0420021d021802100a0d012b02]⟩,⟨2,0x10df4b49dc7d5fae860,0x2010110101100,[.raw 2 0x3dd775f 6 0x13702013502]⟩,⟨2,0x4fd25769d05f5d68aea,0x1201010111000,[.raw 2 0x1f7757f 6 0x13402013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8859.length) := [(0x18579974a67c4ff02ec8,1,18),(0x214c0e2a7de7ddb5408,1,40),(0x365aff03da3477afeaa,13,54),(0x2445a3ee625264524da,13,57),(0x140c6f93511e67888714,15,36),(0x2be5299cca741c2c8166,15,47),(0x8adcb41e7764ffcb0be,15,54),(0x9c56f8faa2bfc919876,15,56),(0xf9e8fefa3b95fb68c,16,26),(0x14dcbdaf1c9b45cce9ca,16,47),(0xcef6d8cbb00b7c3f38e,16,53),(0xb347d9bfb60432b230a,16,54),(0x1055da81ffa4067a042e,16,56),(0xcae4d906ef7016a5f54,17,29),(0x5e988850faafa22a11c,17,32),(0xef221a1de67482599da,17,53),(0x931ee499cd730876100,20,24),(0x312303319faefcf0e0,20,38),(0x117980e461a1c28ea8,20,39),(0x20d1b66a9dd74aebc756,20,55),(0x3459a570bf4295e64d4,21,24),(0x3b895c903ba47a314dc,21,29),(0x35ed4af110f50313d0,21,39),(0x86926cf30c1ebeae76,21,47),(0x1981e6622a9c771a6e,21,48),(0x130760fdcb19155872ae,21,56),(0x385a806e25485eef824,22,25),(0x1451109c5e4599178c58,23,47),(0x354080e838b6c5b6cf4,23,54),(0x8d7c1c5add3e2393f98,24,32),(0x4c342bf1c3183732b2,24,38),(0x6f9fcea2a1e7b3ec42,24,41),(0x100f9596ab598418e0e,24,42),(0xc745ba8c0f617a1ce64,25,26),(0x87ec51d33fd1aed8cbc,25,28),(0x162345ae8b41adf3fa0,25,30),(0x31bb0c89a74014f4b90,25,31),(0x112448a0f4ce8b2587e,25,39),(0x2e3e4d59de5d89c9261e,25,47),(0x1933f37a68513504ec42,25,49),(0x2832cd36165b852b85e,25,52),(0x15057b297a71bfb5bdfe,25,56),(0x9a84d7d890f545a584,26,39),(0xb7ca7374fd327c85324,26,47),(0x182b856f3061e4341b3e,27,43),(0x7bac5fd9e25c9a0bc58,28,32),(0x3046a9a07e2152439c,29,38),(0x23aaa36152e2b89a8e,29,39),(0x28e53a70d196f7c9a4,29,42),(0x816d71795fd4ba1af2c,29,43),(0x10f1a9d57d2969b23054,29,50),(0xa0637c9a88f33c4438a,29,55),(0x140b72d5b337fae7c014,29,57),(0xa4a38195c7959d5c06c,30,32),(0xb59cb260c1b1b837744,30,47),(0x280191931ee7aa38cc7e,31,56),(0x7be31a135ca97e5745c,32,32),(0x1d41a880c86f9758d52a,33,47),(0x1bcbb9f351f0962c66,33,48),(0x14550749987b8b903b6c,33,53),(0xb2b6218d0b94107c07a,33,54),(0x12a75e9a9b71ee2d394,35,39),(0x1869e9d12883d21d040,36,40),(0x3b6a574a28e4b97ee6f,38,47),(0x271f3e33a404fb17415,38,54),(0xb4e4343f2d69c5390d,38,57),(0x8ab6554207a603964,39,39),(0x1734aba50346a3c814d,39,51),(0x262086e76927bb4f9c9,39,53),(0xef99a1296953cd42d9,40,44),(0x34816effd632bad1320,40,47),(0x651169341d64508440,40,56),(0x1a4afe6e6841adda60,41,54),(0x91f2713218dfce8a40,41,57),(0x5ab415a067937a4b4d,42,43),(0x22457c2bf35af187943,42,51),(0x10b75c40de2e44cb71d,42,54),(0xa225542eb32aa6392,42,56),(0x1486a5abaee4e5e8cbf9,44,44),(0x1451c64129da19660320,53,53),(0x305200def8bcb664730,53,57)]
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
theorem conclusion : AffineWireTree.Solves t8859 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8859

namespace W113Vega13.C00.N8861
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8861
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8861.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2419cc031bbbbdf28f2fc,0x1001010121000,[.raw 2 0x1f7777f 21 0x13902053605350a2402210220021d021802150a11]⟩,⟨2,0x94e15615fdef50d16828a,0x1001020111000,[.raw 2 0x1f7f57f 21 0x139023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x2cfa603f76405e57c69c0,0x2101001010011,[.raw 2 0x377ddf5 6 0x13502013702]⟩,⟨2,0x1e0a4f0c3a9c20c81cbf4,0x1001010121110,[.raw 2 0x1f77757 10 0x1390202020106013202]⟩,⟨2,0x4b122a2de7a280821873a,0x110101020011,[.raw 2 0x35ddff5 10 0x1320201040139020204]⟩,⟨2,0x2ef16f9508f9ffa20f838,0x1021010001011,[.raw 2 0x1f77f75 36 0x12c02643904d83805d5367d357d330129132705bc2402de20018c1d019618321404f119]⟩,⟨2,0x23a5dacfbab36d0154c36,0x210010000111,[.raw 2 0x3df7fd5 25 0x136020a3905350f330f3001270a240820021d0a1202113215]⟩,⟨2,0x927193b2f0b36ae143892,0x120010000111,[.raw 2 0x37f7fd5 23 0x1360205390538052c052b0a240420021d021402110a13]⟩,⟨2,0x8b65f1a00224a13c5c76,0x110121000011,[.raw 2 0x35ddff5 10 0x1310224040139020204]⟩,⟨2,0x48f71e921800f47e92ce4,0x1021011000011,[.raw 2 0x1f75ff5 17 0x12b020536052f0420021d021802100a0d]⟩,⟨2,0x233284212e02dd2266424,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224020206013102]⟩,⟨2,0x39333098e166832453b4a,0x110101020001,[.raw 2 0x35ddffd 10 0x1320201390202020106]⟩,⟨2,0x11156b376b6d266d52a8c,0x1001011020011,[.raw 2 0x1f75ff5 17 0x133020536052f0420021d021802100a0d]⟩,⟨2,0x15759e1ad2cfa5f12d60e,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x138020a360530052c142202210a1e021d041802101e13]⟩,⟨2,0x1b60bef89cb8e0a0152fc,0x1001001110002,[.raw 2 0x1f7d5ff 17 0x138020536052f041f021d021802100a0d]⟩,⟨2,0x125815a15902c4b3627a6,0x1000121111000,[.raw 2 0x1fdd57f 12 0x13902240206060136020904]⟩,⟨2,0x10c27075814df200e36,0x110110001112,[.raw 2 0x35d7f57 17 0x536052f041f021d021802100a0d013802]⟩,⟨2,0x21c3dfbf98b6e1c56ae84,0x1001001120001,[.raw 2 0x1f7d7fd 29 0x138024b394b360a350f33022746241a210a20101d1018041402104119]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8861.length) := [(0x24208b34641f92e668a6e,1,40),(0x30d42b3c277c497d48f18,13,33),(0xc486a83db667cade5ca46,13,47),(0x592fdc7c9736f0aac73c6,13,53),(0x1681c5439cde5ae01bbc8,14,29),(0x9a5f7aea226752d02fbdc,14,47),(0x142a7dd810d66aee6444aa,15,47),(0x37189040e2dcb202b9f34,16,16),(0x290dfe895de8ae31aadf4,16,22),(0x80b7f83642f0891a66498,16,33),(0x68be365aede7e55c8c260,16,47),(0x1ef3498256a3172058da4,17,32),(0x3bb8f1a798c4916f2d456,17,53),(0x1b721bde98209fed6b01c,18,32),(0x2a84460819fe0dc47a9e,18,53),(0x4b22b20c9797b7f22251e,18,56),(0xc94a2122cdfff4d5b24,19,39),(0xe6147904749d1b7b8d90c,19,53),(0x9ce45e08d18a06c0bd078,20,36),(0xb3622f56f0d62472be7c,20,41),(0x4cb123d07982485f0a38,20,42),(0x7b8aa51c794e5e38bf394,22,51),(0x4391cdcf3fbfb61021740,22,53),(0x2d1a04e0ac21dfdc673c,23,25),(0x363b0947890f0d358e46c,23,43),(0x80c66a6e781148f430c8c,24,24),(0x30bbfa6d044053a3225f8,24,25),(0x2545cfd1c3bd668d7720,24,32),(0x19aacdc6ee1f9aea511a,24,38),(0xbe2db10cfac33eae92c8,24,39),(0x1592a10a5978aa96ae54,24,41),(0x306cc74c636d6762d052,24,55),(0x56eafea320a9543f2ab20,25,26),(0xe75d952c79710c25a03c,25,27),(0x1c9163c8025482d457260,25,28),(0x21ff6e5fd0aad6340d550,25,29),(0x1a812baaa7d5944fca84,26,39),(0x78a809474ee52103fa324,26,53),(0x1efd5b1c7a66b67ecc674,27,32),(0x884f0df48d3bcd35c918,27,39),(0xb5152b5bd38ab6dc89b1e,27,43),(0xbd5b1b0a811824b27d010,27,56),(0x56e7ec00ee97a83a771e8,28,32),(0x1137ad1446e4f7a0da1c04,28,36),(0xb9f051d4a049a5be79bc,28,51),(0xee0af8d17a366f90536fa,28,56),(0x24c9ee9788f601d9bf7c4,29,32),(0x3617aff6891a0a417780,29,38),(0x4480acbcf967c4b8329c,29,39),(0xeb8f2d27790e0f9e1816,29,42),(0x111fc344087e3eeb9dfe66,29,50),(0x79e273c0ce16ea4da744c,30,32),(0x3c09b208bfbc5138d740,31,32),(0x8937870d5b22e8da6e5fa,31,44),(0x2c8b9b2b184120867f692,32,48),(0xa3aad6a1f86a49335626,33,39),(0x2a508030d12d924054a90,33,53),(0x2ea0955d43953770fb152,36,38),(0x2207d809f449d2390acd0,36,40),(0x1ad27b844240d792f409,38,54),(0x125ae2771e57f76ab2063,38,57),(0x32a7ab7d473b4007cf38,39,42),(0x2a5e7179e69deecf16ce,39,50),(0x1a9558a5503d31ab6e9ac,39,51),(0xe51f1aea4fc2ba100cbc,39,53),(0x17380df52e4fb15c27e56,39,54),(0x230d0baae232c6d1c65a,39,56),(0x18ef1e3dda98b5f593814,40,44),(0x21b64c20bc2cdaf9a0fd,40,47),(0x1803421a28f44bc9ba712,40,54),(0xbed7920a3a81dc2a0e6a,40,56),(0x1685f1bd730b82030584e,41,47),(0x31bbf4c8a50773afc031c,42,54),(0x255342fd5efdf00ffb585,42,57)]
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
theorem conclusion : AffineWireTree.Solves t8861 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8861

namespace W113Vega13.C00.N8862
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8862
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8862.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x716881a54433a76492fc,0x2101001010011,[.raw 2 0x377ddf5 6 0x13502013702]⟩,⟨2,0x3b703676ff5c508f372a,0x1021011000011,[.raw 2 0x1f75ff5 17 0x12b020536052f0420021d021802100a0d]⟩,⟨2,0x4eccc469b90587d4da66,0x1001011020011,[.raw 2 0x1f75ff5 17 0x133020536052f0420021d021802100a0d]⟩,⟨2,0x502da494c6d3e43dcb84,0x210010000111,[.raw 2 0x3df7fd5 8 0x136020130020604]⟩,⟨2,0x100efc971ec3c71d46d6,0x110010000112,[.raw 2 0x35f7fd7 27 0x136020a3914381e2f012714240821041d02180e17021402113717]⟩,⟨2,0x153b72d4fde5e29e9cf2,0x110010001112,[.raw 2 0x35f7f57 32 0x136020304643903db38192f042a0127039024501d501828171e141e1204bf17]⟩,⟨2,0x735acc5b8a5fed3a679a,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013902]⟩,⟨2,0x13552b1a7fe7a3173294,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x138020a360530052c142202210a1e021d041802101e13]⟩,⟨2,0x71c93d3adf4108061c2,0x1201010111000,[.raw 2 0x1f7757f 6 0x13402013902]⟩,⟨2,0xdadb86c1f2abaebc240,0x2010110101100,[.raw 2 0x3dd775f 6 0x13702013502]⟩,⟨2,0x219934cad131e617bd46,0x120100111100,[.raw 2 0x37df55f 17 0x536052f0420021d021802100a0d012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8862.length) := [(0x5c8dc02232ea81f44c1c,1,17),(0x2e097da33c10e37dbaf30,1,18),(0x60d2fdb2460c3574d18,1,38),(0x946742883a444ab51c94,13,57),(0x41129ec154cb499a5458,15,36),(0x13e2d4caa00d4e69bff04,15,47),(0x10f38b966e3e364c0902e,15,54),(0xaa4ec3619c2af345ac8,16,24),(0x39702266326ea899d060,16,36),(0xb6678017baf73579dcd4,16,44),(0x35ce69f9795534563014,16,53),(0x25adde182361031dc8c8,17,32),(0x17a31c971c527267462,17,39),(0x80897ab08e195cf8e470,17,53),(0xc77a9a9201e8da1e44,19,53),(0x3077becb48b49753ad4c,20,20),(0x24a1ea516a22c025c638,20,24),(0x7ef0e2a14817b693bbce,20,43),(0xc7abfbb268aa4709958,20,44),(0x601b02c1ad38730f0cf6,20,55),(0x2a8b05d51aa46a679ff8,21,24),(0x3f9abb66e763036bdc4,22,44),(0x3deff1a123d7b3d623fa,22,51),(0x3987712e5b57c64228c,23,29),(0x3135b8167409bbdc9b78,23,44),(0x346764d8cfe74e6dadc4,24,32),(0x5f67e17609c518cdde2,24,39),(0x55c90cefed6714d215a,24,41),(0x78c033b5b294d1d6e22,24,42),(0xe710dd4563fa9729816c,24,55),(0x1de254ccd04b524fbe30,24,57),(0x4a0e7f4a652fb6f03558,25,26),(0xcf9e747c9cb1b29b2e8,25,30),(0xdb63e8b6c84b2ba3ede,25,39),(0x2034146e34aee40f246d2,25,47),(0xf4709e15a37e5ab8af7a,25,49),(0x212204c1e8fafa00d114,26,32),(0xb5de08efda61e7ec7a6,26,44),(0x2d1c9e63dd5ecc621282,26,47),(0x1083b1b5deb7d800255c,27,43),(0x1182e0ccd4e88415f3d70,27,51),(0x19d86497a43cfee124b8,28,32),(0x20b7e766441995e137c8,29,31),(0xf19687d4031fbc532ea,29,38),(0x67b168cee3b327436a,29,39),(0x5a0e2bbbb8a9c428f94,29,42),(0x733c8291a694f8b788cc,29,43),(0x3d416093c39cf91a125c,29,55),(0x13198bdcab54c122f4bbe,29,56),(0x110930dde34ef81cd1578,29,57),(0xc1a5fb648c186ae9a30,30,30),(0x613fb4ffea0ab9651b8,30,32),(0x6f1b5b8884f02b1402e4,30,49),(0x4bfdbbf4bb7b36c99016,31,44),(0x2371ca6818c340befd0a,31,52),(0xeeef9c5b08e3cc59cce,31,54),(0x53de4a67aed390801c1c,32,32),(0x7d93d9b880232ea6298,32,39),(0x20ddbdfb573b40bb44c,32,47),(0x60c748db7ad70e088994,33,47),(0x31ba41e4a1e979903e74,33,52),(0x594d13cf87b5e92bb8b6,33,54),(0x1d274cae889ec9766d78,36,41),(0x6a6c5e4fddc353e8cc8,36,42),(0x9e7c94173db353e4ddfa,36,48),(0x1ee9b1742d91e76c09f1,38,47),(0x5a6ab9b4c5c6c8e5055,38,54),(0x2a785eab7b1ad1f2d0a,38,57),(0x9096992c4f1908a9c7,39,39),(0x70ae8a90e725e0b16fc,39,51),(0xa931b871fdfaf3b8c44,39,53),(0x24606fc65165682390c2,39,54),(0x12e42a651e03027cb880,39,56),(0x1816fc4491829b156a2,39,57),(0x241fe7df3c53c3e08dd8,40,47),(0x15a4dd2c3a09b146e02a,42,54),(0xe04ff3d5c495446d2179,43,54),(0x4b6cc582910587c6c19a,44,44),(0xd41540e03653c0d24ec0,51,54),(0x120317891189ee9119647,53,53),(0x3169b3bcc7449869e2c7,54,55)]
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
theorem conclusion : AffineWireTree.Solves t8862 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8862

namespace W113Vega13.C00.N8865
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8865
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8865.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1a3c3d258597271df09a,0x1001020111000,[.raw 2 0x1f7f57f 21 0x138023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x5ece8744bda028424e4,0x1001010121000,[.raw 2 0x1f7777f 10 0x1380201320202020106]⟩,⟨2,0x49894185b7a041b5058,0x11021000011,[.raw 2 0x3d7dff5 23 0x1370205350534052f0a2e14240220061802100a0b0f13]⟩,⟨2,0x464cc1490973be86c80,0x12011000011,[.raw 2 0x3df5ff5 8 0x137020130020204]⟩,⟨2,0x3d1aac181311cd2e0be,0x110101020011,[.raw 2 0x35ddff5 10 0x1320201040138020204]⟩,⟨2,0x56821efba0361ac589e,0x1100120111100,[.raw 2 0x17df55f 23 0x5350534052f0a2e14240220061802100a0b0f13013702]⟩,⟨2,0xde86c3be366d5c46cc,0x12011000111,[.raw 2 0x3df5fd5 8 0x137020204013002]⟩,⟨2,0x5ed4e27a2f8b1dcb5a8,0x111021000011,[.raw 2 0x357dff5 10 0x1310201380224020206]⟩,⟨2,0x8508339df6863bdd88,0x110101020111,[.raw 2 0x35ddfd5 10 0x1320202020106013802]⟩,⟨2,0xa876b5576f3d953cc1c,0x110101020001,[.raw 2 0x35ddffd 10 0x1320201380202020106]⟩,⟨2,0x14ab5511497a91a30c2,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013002]⟩,⟨2,0x3e37162b4dfb010bac6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8865.length) := [(0x206846d88356d3f87168,1,25),(0x4147b62ac3652e3b3a6,2,42),(0x23ceae5bc098025c9a20,13,36),(0x16b796e239bbb84e4374,13,47),(0xa3df1a9500cf358d16,14,42),(0x85351252951853b78fc,14,46),(0x1e138934ca7fc3a73b8e,15,47),(0x23b64555788b15de0c0,16,16),(0x21cc868b3c0c110f7e0,16,30),(0x326cc07bfccf129b348,16,31),(0x79d6b966e20fa02d890,16,32),(0xe7d33f134c0ee5b432c,16,33),(0xfe6b1200682ab4e74,16,40),(0xf811c463f439c9db8f6,16,47),(0x153d5d87d95fb69c9f6a,16,52),(0xe7ae59f8984a3113072,16,56),(0x69c9133ffcc9b4941f0,17,34),(0xd92088f15db0fa97de2,17,53),(0x551be2f8af374eb5f00,19,53),(0x477b585df6d7a9cc394,20,25),(0x15c1452286efbb40ba8,20,32),(0x189afa525740a106ab74,20,36),(0x4ba7b543d9b89ebe9c0,20,53),(0x407d57d70fb9b892cfc,21,32),(0xee3e7123dd375fc99e,21,39),(0x1c383d514a4a4bfbd3fe,21,47),(0xc1bf4c1f5bd3ac735fa,21,55),(0x1d4c6505c6c9a9f374c,22,35),(0x4445a3ba5b219f505c18,22,36),(0x21d9c3b93871d2663a2e,22,46),(0xca7d130c986df7794f4,24,24),(0x40d146ad0fe2d24910b8,24,34),(0x3a027f8b754d41ce28,24,39),(0xa886fae1f216bce3630,25,34),(0x636567671acff683a6,25,39),(0x360973f191b3d318b0ec,25,47),(0x6ae50e1e20259e036e6,25,55),(0x559020f131d9a4bf228,25,56),(0x73c0577c64a0388178c,26,35),(0x2bf01437b6bd5021ec16,26,53),(0x57d602862cba20b4f8,27,39),(0xcb1406cf0007d22f244,29,32),(0xb28f5aab5ab76d563c0,29,36),(0x109a06d01e1321be1a,29,39),(0x10901596a5330de63d6,29,42),(0x206bb261e8e122b248a0,29,53),(0x1c8d9127739d2dbbbd9a,31,46),(0x158a96632516f47a00d4,31,47),(0x1d56396bd5a7872ff90,32,32),(0x6f54c05e5f10b13cd44,32,33),(0x1cdc5e6ccf6f12822f7a,32,43),(0xbbc6e48c839e60a4832,32,47),(0x1604fde4ba55023b3ee,32,53),(0xf7033510c0068165c4c,32,54),(0x45598a70915c692360f4,33,35),(0x6916e9dabe2c8c4e3ad4,33,36),(0x18f85645a6555441b48,33,39),(0x304d709c65e9919d4890,33,47),(0xb3bd05fd856f2da4e20,33,53),(0xfefde16c4079e7ca02,34,38),(0x5e1b5e03e9f7fbbb77a,34,42),(0x59f12ad615a804642ae,35,40),(0xd60631d8710da42e22,36,38),(0x9d0025468d7de2000d6,36,39),(0x418445c9e3cf6d47626,36,40),(0x2aa5c8b771a7289028c4,36,44),(0x2ede04937b20c86d908,38,53),(0x3a0e9e0f4fcf7d7b95,39,42),(0x1e072050bc94f7e059f,39,46),(0xd58a8882c74064ff0f,39,50),(0x2c2366bff4d2aa3c5d1,39,51),(0x207cd84b48dbbb81ec,40,47),(0xdc62b2291f8db46f64,42,46),(0x118881f8069d8df7d38,42,55),(0x149d15f42a05b0eff56f,43,43),(0x2b84ef597a37d4e005d1,43,44),(0x25d1d83b2fa31d5f2bd4,43,50),(0x3900e07eb9efd5cb2e7,43,55),(0x107cec9eed9924d01bb9,44,50),(0x212bd77f948cb7b5643c,50,50)]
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
theorem conclusion : AffineWireTree.Solves t8865 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8865

namespace W113Vega13.C00.N8866
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8866
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8866.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x113ee798f3787bc64,0x11021000011,[.raw 2 0x3d7dff5 23 0x1370205350534052f0a2e14240220061802100a0b0f13]⟩,⟨2,0x12882fb026974ceb8,0x12011000011,[.raw 2 0x3df5ff5 8 0x137020130020204]⟩,⟨2,0x4b7c57cf7278f260,0x1100120111100,[.raw 2 0x17df55f 23 0x5350534052f0a2e14240220061802100a0b0f13013702]⟩,⟨2,0x12e2edbd40c9cea18,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013802]⟩,⟨2,0xaee1a1cc4c14ed44,0x110201000111,[.raw 2 0x35fdfd5 21 0x138020a3705360a34052f1424021d061802101411]⟩,⟨2,0x6a1cc263db6bc280,0x1001210111000,[.raw 2 0x1f7757f 21 0xa3705360a34052f1424021d061802101411013802]⟩,⟨2,0x142eb5dde0903a9c,0x110101000112,[.raw 2 0x35ddfd7 6 0x13802012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8866.length) := [(0xa9a57838044f9648,1,14),(0x22e890ef98ccf0370,1,21),(0x88886724b9cd660e8,1,32),(0xee663db2cec5f558,1,33),(0x646938b4d523ccc,1,39),(0x270b68080579eb3e,14,53),(0xcb0acc2883764f14,15,44),(0x28e6abd5d6b69f9c,15,47),(0x3dbba281af9ee3d8,16,16),(0x9be1605c1b3f3e78,16,26),(0x143c6cb7612780208,16,35),(0x454177db91b4394e8,16,36),(0x1566966b7cd3bb6c0,16,46),(0x4d257a5d62968654,16,51),(0x4e6b53edb887412e,16,53),(0x355046819e8858e70,20,35),(0xb088d2475baf96d8,20,51),(0x1fc8e0d29ac1963f0,21,55),(0x4c160bcc8bacc9e38,22,36),(0x76ee0318ee075ca0,24,24),(0x3a56148e29c0b1b8,24,27),(0x8d36877207c12ad10,24,34),(0x28ebc3ce1ec27368,24,39),(0x266da13fa37292f9c,24,48),(0xd04e75a99ca24e2,24,53),(0x17c24b98aff6913ac,24,56),(0x91481a1c67290550,25,34),(0x4bb5418807fddb0,25,39),(0x57e65de7a12b04fc4,25,47),(0x46f63acb3b717d92,25,53),(0x433f27f2f0c41430,26,44),(0x3bad7cb6c7c183ff4,26,53),(0x457d11bd682e17228,27,34),(0x6bd50f03eaee5a28,27,46),(0xddb9b1666a827958,29,35),(0x80a3419c79b3653e0,29,36),(0x7cd9d8fb4d1ed8a4,29,46),(0x35c11e118ca0ba542,29,53),(0xf3ebde3fe379cc,30,39),(0x12b24626b19ff0398,30,47),(0xf364160187cbc9a0,31,34),(0x15b97876c91864768,31,52),(0xb0871f139315d378,32,32),(0x773922a13af050628,32,35),(0x7948cf7509a3d7150,32,36),(0x38f95a6c47d508244,32,43),(0x1982eda2e0386f3ac,32,44),(0x34becdfa722c34648,32,47),(0x193fa5ac3a917604a,32,53),(0x1e939ca629e8f738,32,55),(0x38644fa3ccedeae8,33,53),(0x1a7201d471ca890,34,41),(0xd4762150a641ca784,34,46),(0x6146bc21c399fc55c,34,52),(0x51dbe4a7dd35df30,35,41),(0xf602bb21af8a9d9a8,35,44),(0xdeff9c1a934eba00,35,54),(0x2c095cbd9f9c2504,36,38),(0x7809c509cec67d60,36,39),(0x2389d4f80cef1efc,36,40),(0x2565bee13c39404c,36,41),(0x124963b7d36614c8e0,36,44),(0x41527b2a6b6b3ef5c,36,47),(0x7553be6c3994fc,38,55),(0x3df24f96dc0594,39,39),(0x41aa93f2a3314564,39,52),(0x487b089a6e339477,39,53),(0x825761f5c7b161a8,39,55),(0x3c7c3f9751c7606f,42,53),(0x792150d38b47622,42,55),(0x21b6ffbdc6a49271a,43,43),(0x416d3184b9f18c158,44,44),(0x403665a47565d457a,44,46),(0x545191e296838e1be,44,47),(0x451d02f45dc089e78,44,51),(0x1378017e8d6e97854,46,48),(0xc08a2fcc9bb3ec4,46,53),(0x65b1a0b80a491446,47,51),(0x6b074e89a0029576c,47,52),(0x2792572a3e97e8f38,48,52),(0x48ca600208a5a65e,50,50),(0x29e571290081a5a0c,50,55),(0x1655cd82385ad9d7a,52,52),(0x3258044219b85a6fc,53,56),(0x321cf0b67964e5eb0,55,55)]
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
theorem conclusion : AffineWireTree.Solves t8866 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8866

namespace W113Vega13.C00.N8869
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8869
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8869.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1085715ce7eb0f75920c,0x110001020011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0xb698e1113d6c307262,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13002012e02]⟩,⟨2,0x3d92308a5c638929936,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13702013102]⟩,⟨2,0x679228c07da9be0d1ec,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x2a0f92f3624f57b54e6,0x110011000112,[.raw 2 0x35f5fd7 27 0x12e02373801cd2f032a6e2408211e1d1e1808171614081001cd15]⟩,⟨2,0x15185c3ec677ba1f336,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013002]⟩,⟨2,0x210560b9b013602d5aa,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013602]⟩,⟨2,0x298591a48afdd800e74,0x211011000011,[.raw 2 0x3d75ff5 6 0x13102013702]⟩,⟨2,0x4bd93d7cc2ce0c375ec,0x100101011002,[.raw 2 0x37ddd7f 10 0x13802012b0222020206]⟩,⟨2,0x2bee6d6688c7647aaf6,0x1001000111002,[.raw 2 0x1f7f57f 21 0x12f023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x9600245897e374057a,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013702]⟩,⟨2,0x21a9147a709081baadc,0x1001000121001,[.raw 2 0x1f7f77d 26 0x12f0204d83903a92e0329112702de241e21461d02d41803a911]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8869.length) := [(0x19b37ad25f01f24ac64,1,42),(0x316e499a430657f5f4,2,39),(0x77a281b3e7aa826f838,2,42),(0x2999846cf19d8c49e4c,13,47),(0x4063cd2855d191f7880,13,57),(0x16069b05bf832f80d598,14,46),(0xbfbf3e24bf8908f8aba,15,56),(0x29840513cfbd707cf4c,16,22),(0x47701cbbd9efa667fc,16,31),(0x625d0af3c8fe6aab3c,16,33),(0x645540001c316010458,16,44),(0x85c740cddfae2e018c,16,55),(0x8eb192fa6575512d7e0,16,56),(0x5b09ff3d1044e6cc8a,17,39),(0xccbd7d56b65def72878,17,47),(0x3c2c2758588d8a12eb4,18,56),(0x7e40e43507ef637d3d8,19,34),(0x19ea376c2094366571a,19,53),(0x6a27a685b0f46a27f2e,19,56),(0x24aafe8b91b4962f57e8,20,35),(0x3873a574169826f42fa,20,46),(0x1978e91297c52cae993c,21,36),(0x8907898b76b820fa0ba,21,43),(0x113150414effd394e9cc,21,47),(0x10b598f9f2231e8e5ada,21,57),(0x60bad90f555c75245e2,22,53),(0x17fb0e844abcf920569c,22,57),(0x5e48ae0edf86ac3f5cc,23,36),(0xfceef5328cfd5d6e608,24,24),(0x27ae405f13220b01854,24,42),(0xa829445e727e94b08c0,24,46),(0x1e6096ef191272245b9c,24,49),(0x5c48ec69765eba534c8,24,52),(0x2ef915b6b2231b55f5ca,24,56),(0xa5dafc4d9d4e28efa4,25,32),(0x19e76db0dc762e1ea0,25,42),(0xbac6407bf98c58ce83a,25,47),(0x61eeca4d30b15d202d6,25,54),(0x18f83ebfc9adaba155e,26,52),(0x1403db4337fc531828c,26,55),(0xb0f7b6c755389323472,26,56),(0xeb2c62fb0842cc65c10,27,34),(0x21bccb590c471a0ec02,27,46),(0xf686a0a67d410482dde,27,49),(0x248b51dee0422ac49aa,27,52),(0x79a8b202e970d62f1f4,28,36),(0x21276932981f2a877ce,28,56),(0x5a70339d6824a53b52,29,39),(0xbfa139c61a0f1efcaa,29,42),(0x2d4b5e92d687ce8d8d8,29,53),(0x1ceb8b4b28f228d81266,29,56),(0x899f547a55ca1f59d4e,29,57),(0xb5284c7dce4f999ff38,30,36),(0x2a6f2754dbd57f9c1e4,32,36),(0x551a0f66304a1ed226,32,42),(0x10f32c64e99db2dd50e4,33,34),(0x1374af3846836b66fb8,33,39),(0x57e1ff95c6d9fb1f084,33,52),(0x197b603e2c31e83d3c58,33,56),(0x22449bf686a93175fb52,33,57),(0xca016d21a64bd261fc,35,38),(0x15efd58bd5ab79b4378,35,41),(0x140e7b3f0ac1505519c,36,40),(0x84c7e51146bd786ff8,36,42),(0xd704b0450f8ba3def2,38,47),(0x651d90217efd1c0b7,39,39),(0x183f54d27180fe0b42,39,42),(0xcaef2bd50beed0be24,39,47),(0xd153917d3a36aa4cbe,39,50),(0x350bdb842698440bfb,39,53),(0x167f24224a6929d4fea,39,54),(0x8eb402f3a288d8c49e,39,55),(0x28d2a8e6ce5a6eddcda,39,57),(0x129b71594d371090e6d,40,47),(0x238a473b70bd23e2b9,40,56),(0x73727ddee3374c582b,40,57),(0x3cab4a5af4292a00c06,41,57),(0x1af42d4e10de5a4ad34,48,53),(0x32384260d8bf887d67b5,55,55)]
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
theorem conclusion : AffineWireTree.Solves t8869 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8869

namespace W113Vega13.C00.N8870
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8870
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8870.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x38345,0x110201010011,[.raw 2 0x35fddf5 8 0x132020104013902]⟩,⟨2,0x278b5,0x110201010001,[.raw 2 0x35fddfd 8 0x132020139020104]⟩,⟨2,0x2485d,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13702013102]⟩,⟨2,92252,0x110101010002,[.raw 2 0x35dddff 12 0x132020139012f012e020108]⟩,⟨2,0x2a811,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x189c8,0x211011000011,[.raw 2 0x3d75ff5 6 0x13102013702]⟩,⟨2,91061,0x1001010101112,[.raw 2 0x1f77757 12 0x139012f012e020108013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8870.length) := [(9560,0,0),(18213,0,1),(18906,0,2),(18484,0,3),(18804,0,4),(18761,0,5),(18600,0,6),(18997,0,7),(18698,0,8),(18380,0,9),(18658,0,10),(18558,0,11),(18700,0,12),(10107,1,1),(18321,1,2),(18549,1,3),(18511,1,4),(19073,1,5),(18715,1,6),(17870,1,7),(19330,1,8),(18439,1,9),(19105,1,10),(19243,1,11),(18651,1,12),(0x4d1b69,1,35),(0x97c08,1,43),(0xe4617,1,44),(0x1d28b8,1,50),(0xfd750,1,53),(0x743d6,1,55),(9432,2,2),(18986,2,3),(18700,2,4),(18322,2,5),(18609,2,6),(18704,2,7),(18449,2,8),(18771,2,9),(18475,2,10),(18879,2,11),(18943,2,12),(0x83b2b9,2,35),(0x2333bb,2,36),(20506,2,39),(0xa75a7,2,53),(9624,3,3),(18618,3,4),(18331,3,5),(18623,3,6),(18498,3,7),(18611,3,8),(18892,3,9),(18481,3,10),(19179,3,11),(18995,3,12),(9572,4,4),(18959,4,5),(18490,4,6),(18721,4,7),(18919,4,8),(18329,4,9),(18646,4,10),(18586,4,11),(18432,4,12),(23819,4,39),(7582,4,42),(0xd31a6,4,53),(0x7e3a03,4,56),(0x313f63,4,57),(9515,5,5),(18715,5,6),(18576,5,7),(18907,5,8),(18445,5,9),(18897,5,10),(18343,5,11),(18456,5,12),(9559,6,6),(18777,6,7),(18501,6,8),(19070,6,9),(18895,6,10),(18263,6,11),(18716,6,12),(9741,7,7),(18267,7,8),(19110,7,9),(18552,7,10),(18180,7,11),(18507,7,12),(9500,8,8),(18316,8,9),(18779,8,10),(18899,8,11),(18601,8,12),(9740,9,9),(18679,9,10),(18579,9,11),(18659,9,12),(9459,10,10),(18460,10,11),(18645,10,12),(9948,11,11),(18929,11,12),(9581,12,12),(0x94ce3,12,35),(20051,16,47),(0x30351,21,53),(0x1d62b,24,25),(0x89b2d,24,36),(30564,24,39),(2744,24,42),(0x5050f,24,49),(0x18e80,24,53),(0x21ab5,25,32),(0x377b2,25,44),(60287,25,53),(39275,26,53),(10709,29,29),(0x886d0,29,46),(0x5da4a,29,49),(319,29,53),(0x62bdb,29,56),(0x7fe9a,30,46),(0x152c38,32,34),(0x297822,32,36),(52692,32,39),(11343,32,42),(0x10bf1e,32,46),(0x15f66b,32,47),(86434,32,53),(0x1f37f,32,56),(0xdea66,32,57),(14251,33,39),(0x236ed,33,46),(0x2da77,33,53),(33430,33,56),(0x2b4f8,34,44),(0x71090,34,51),(0x46561,35,36),(0x22ad6e,35,44),(0x1077ea,35,47),(0x34b524,35,51),(0x1bd841,35,55),(0x27ece7,36,44),(0xc175a,36,46),(0xddace,36,47),(0x29af1a,36,53),(23003,39,44),(37544,39,46),(3952,39,47),(2281,39,55),(6155,42,46),(0xeef93,43,46),(0x15dac9,43,47),(0x4a0e9,44,44),(0x15bc20,44,46),(0x53ca2,44,47),(0xdd59b,44,57),(0x12eb10,46,46),(0x1890f6,46,47),(0x63569,46,56),(0x5cb08,47,52),(0x714b0,47,53),(0x78299,49,51),(47328,52,56),(0x3bd71,52,57),(0x3214b,53,55),(0x4b3c8,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(970,![13,-4,13,5,-14,-1,19,-23,-3,-24,13,-27,40]),(1229,![7,11,-23,-34,15,29,8,6,10,-12,16,-40,-22]),(1355,![12,-40,7,-2,0,-7,6,28,-19,14,-7,-22,-1]),(1534,![34,-16,6,-8,21,2,-35,3,10,-40,-16,14,3]),(0x1ffb6,![3,-3,-3,2,1,0,1,-4,-2,0,2,1,-3])]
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
theorem conclusion : AffineWireTree.Solves t8870 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8870

namespace W113Vega13.C00.N8872
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8872
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8872.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x30b9bd8eb4da21ff2eb1c,0x1001020111000,[.raw 2 0x1f7f57f 21 0x139023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x58afd8b48ec2556a8312,0x1001010121000,[.raw 2 0x1f7777f 23 0x13902053805370532052e0a240421041d021914021413]⟩,⟨2,0x73bc8fbd57a8e86e634,0x110101020011,[.raw 2 0x35ddff5 10 0x1320201040139020204]⟩,⟨2,0x3af6e8902423ba5f396,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224020206013102]⟩,⟨2,0x1949a46cdff4a7eb2310,0x111021000011,[.raw 2 0x357dff5 10 0x1310201390224020206]⟩,⟨2,0x96cbf2a6f94b78c844c0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013602]⟩,⟨2,0x2ac4dedc69279dca947c,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x3ae2909baea648606616,0x120101011001,[.raw 2 0x37ddd7d 8 0x132020304013802]⟩,⟨2,0xef667218cf212ae312e,0x1001010121110,[.raw 2 0x1f77757 10 0x1390202020106013202]⟩,⟨2,0x3ba39df6a68c92cf3a9e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013702]⟩,⟨2,0x9ada3de2a5fa2c6eb16e,0x211011000011,[.raw 2 0x3d75ff5 6 0x13102013702]⟩,⟨2,0x1a4abfc8aa69e07d29590,0x120101010001,[.raw 2 0x37dddfd 8 0x132020138020304]⟩,⟨2,0x34873c26619b78790692,0x110010200111,[.raw 2 0x35f7fd5 8 0x12e022204013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8872.length) := [(0x1ff09c93131965156e488,13,47),(0x4c42c4252c2d190d24c,15,39),(0x2af8e38ef9d4e04d28afe,15,47),(0x60f94d3ea595478b4b48,16,31),(0xd46572c1dd4e86f99810,16,33),(0x3cc3fae3484ce666e9e,16,39),(0x2b06f791a2930dc3c2fe4,16,47),(0x1740c66e38bf0eb024890,16,55),(0x24da1ec2f9b4c3248ca7a,17,53),(0x7a9d935a54c4abc5aede,17,56),(0xaebe7c584a3873d254a0,18,35),(0x117cc71393e4cc346f612,18,56),(0x21eb5d77b5c5f4eeef56,19,53),(0x34090d63f972957cc568,20,25),(0x11d55ab6f90e46eafc7ac,20,36),(0x17ba28918d2d4325931e,20,39),(0x197a2ad638233f697c072,20,57),(0xe683cd8381f5fd4e2aa,21,39),(0x2338ab626f8f7d4f88042,21,47),(0x1ef78741a7212e2510f40,22,35),(0x51497a47b9d3b441773f0,22,36),(0x14a6806c5c10ce182fe,22,39),(0x3f770f9ab249c0c4bfaae,22,46),(0x7245c5f04fd175785050,22,53),(0x85506cfd01604c11f9e8,24,29),(0x10cf7674a69bdd56610a8,24,34),(0x21c0c0211b8bfd22c14,24,39),(0x8690a19f2b930363e38,25,25),(0x588128b881b234bbcf60,25,29),(0x298b95edd171a5fa9fc1a,25,47),(0x1514fa1226d22f848fbdc,26,35),(0x3d1a16b3dc2cc3fec20,26,39),(0x408dc9df1940d82b41bc,26,53),(0x2115c9f4358a0c7194fc,27,42),(0xfb8e77e7e40c83ab7ee0,27,56),(0xbe9e3ac0bafe86d50cee,28,53),(0x722d8fdb60520c123b70,29,29),(0x4c3f4ab37dff6922052c,29,32),(0x89d770c6d854b561cbc,29,38),(0x137f7027107462a83778,29,42),(0x4babecf117f5e13802e2,30,44),(0x15265b21725ebbf773e9c,31,35),(0x12ccdb13eea11b2fdda6,31,43),(0x147331b3aed51a73788a6,31,44),(0x20b160c4dff7ba906ccd6,31,46),(0xa06965124fc9f2e728e,32,39),(0x161de264cc3c73479d24,32,44),(0x13bb885a0a26a1897f046,32,47),(0xe11b6d40326f29b2bae,32,50),(0x120680a169f30db54acf4,32,54),(0x947d8b6c397f539ffa9dc,33,35),(0xa8dde2bb40e666750c0bc,33,36),(0x1c167363a5f2307272ca,33,39),(0x1dee5d8180126399182f2,33,47),(0x32203a3083d3b1f0674ec,33,50),(0x3ad4a7579b0b58da71ef2,33,53),(0xcc35f322cd639c0b6234,33,57),(0x81c9145d915e51f90dbe,35,40),(0x56eb2cf0536ff5f87fba,35,42),(0x166b581c33bebb9b63a94,36,39),(0xb2f6a13168b032aa7c7a,36,40),(0x1377900ffc4e6bee2e98,38,50),(0x3340b3fa57d55010bd1,39,42),(0x75341f6a91770041e0dd,39,46),(0x237df99352fba09fcb40,39,56),(0x52f1fd2d65131fa44b9,40,43),(0x262c9cbc184e125ad3ad,40,46),(0x647e2904e6ecdee4724,40,53),(0x3767dee84e875305539,40,57),(0x2a097e94228ac7e22d62,41,53),(0x5d22a844ee975734e997,41,57),(0x2ad7e033824ad690ad8,42,46),(0x32743f8e1369b4b98d8b,42,49),(0xa1be6c13f78706c9724,42,53),(0x396e298664f667e9c824,42,56),(0x43c21320dce1a6c19,42,57),(0x2d10419388dfa2453b062,43,44),(0x29618c695daa7f422b3a5,54,54),(0x123ec413d22dc147000fb,55,55)]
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
theorem conclusion : AffineWireTree.Solves t8872 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8872

namespace W113Vega13.C00.N8873
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8873
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8873.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x5bde8,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013902]⟩,⟨2,51064,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013602]⟩,⟨2,0x1f8e1,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13702013102]⟩,⟨2,0x24940,0x211011000011,[.raw 2 0x3d75ff5 6 0x13102013702]⟩,⟨2,0x1d123,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013702]⟩,⟨2,0x2a99b,0x120101010001,[.raw 2 0x37dddfd 8 0x132020138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8873.length) := [(24332,0,0),(49812,0,1),(49601,0,2),(49570,0,3),(49943,0,4),(50011,0,5),(49968,0,6),(48582,0,7),(49764,0,8),(49099,0,9),(48878,0,10),(49484,0,11),(49412,0,12),(24527,1,1),(49350,1,2),(49459,1,3),(48932,1,4),(48988,1,5),(49060,1,6),(49873,1,7),(49083,1,8),(49450,1,9),(49808,1,10),(49274,1,11),(49515,1,12),(0x43823,1,24),(0x11e4de,1,43),(0xc7d39,1,47),(0x1c836c,1,50),(0x28a78a,1,52),(0xf191b,1,53),(0x5ea52,1,55),(24788,2,2),(49135,2,3),(49600,2,4),(49066,2,5),(49563,2,6),(48864,2,7),(49277,2,8),(49404,2,9),(49472,2,10),(49420,2,11),(49550,2,12),(24077,3,3),(49383,3,4),(48789,3,5),(49616,3,6),(49197,3,7),(49634,3,8),(50255,3,9),(49809,3,10),(49811,3,11),(48639,3,12),(0x1804b7,3,44),(24410,4,4),(48980,4,5),(48663,4,6),(50103,4,7),(49109,4,8),(49366,4,9),(49791,4,10),(49421,4,11),(49457,4,12),(6859,4,39),(1534,4,47),(24128,5,5),(49707,5,6),(49478,5,7),(49096,5,8),(49945,5,9),(50526,5,10),(49356,5,11),(49045,5,12),(23795,6,6),(51080,6,7),(49171,6,8),(49264,6,9),(48934,6,10),(49490,6,11),(49572,6,12),(24094,7,7),(49837,7,8),(49654,7,9),(49571,7,10),(49333,7,11),(48904,7,12),(24548,8,8),(49333,8,9),(49729,8,10),(49167,8,11),(49518,8,12),(24457,9,9),(49058,9,10),(49126,9,11),(49802,9,12),(24107,10,10),(49456,10,11),(49497,10,12),(24566,11,11),(49731,11,12),(24615,12,12),(68559,17,56),(0x24a50,24,25),(0x41766,24,34),(0xd2509,24,35),(0x10d003,24,36),(33648,24,39),(48617,24,44),(0x80ab8,24,47),(0x9bd7b,24,49),(59631,25,29),(31032,25,33),(67796,25,46),(0x3cff4,25,47),(77233,25,51),(0x7ce3a,25,56),(10422,26,36),(0x2c9a7,29,46),(0x3a8fb,29,50),(0x2c4d5,29,54),(0x260d9,30,51),(83855,30,52),(39779,30,56),(0x1d583,31,35),(0x30051,31,56),(0x1b5dd2,32,35),(0x29f63f,32,36),(6495,32,39),(0xc7a33,32,47),(62448,32,50),(0x95913,32,53),(0x4181a,34,35),(0x5e1e21,35,36),(0x2307d,35,39),(0x4386f9,35,44),(0x1fccce,35,46),(0x46271a,35,47),(0xbbd6b,35,50),(0x4ad0f,35,52),(0x263ba,35,55),(0x66f9f5,36,44),(0x405da,36,46),(0xc17e0,36,47),(0x1c5f59,36,51),(0x4c24c,36,52),(0x151075,36,53),(0x318246,36,55),(14780,39,44),(9601,39,46),(45973,39,51),(35406,39,52),(30364,39,56),(0x43041,43,49),(0x32f3f,44,44),(0x504e5,44,46),(68530,44,47),(79332,44,52),(0xef876,46,49),(0xc1a18,46,52),(0x46abb,47,47),(0x3a0176,47,51),(0x2fd976,47,52),(0xa6efe,47,56),(0x3d7ae,49,49),(0x118ca1,49,51),(87559,49,56),(0x237029,51,57),(0x56c22,52,57),(0x55888,53,53),(44723,55,55),(0x1275f1,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(941,![4,-13,-5,40,-3,-12,25,-7,-19,-21,24,-26,22]),(49220,![2,0,4,-1,1,-1,-2,-4,-1,-1,-1,1,3]),(1033,![15,-3,40,-14,7,-14,-15,-36,-10,-11,-11,11,31]),(976,![18,-13,6,11,-21,0,-40,38,-11,-6,-2,-2,10]),(1371,![22,-14,-6,-29,-14,-40,6,0,-8,22,37,4,-13])]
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
theorem conclusion : AffineWireTree.Solves t8873 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8873

namespace W113Vega13.C00.N8875
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8875
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8875.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2a556,0x1001010121000,[.raw 2 0x1f7777f 10 0x1360201320202020106]⟩,⟨2,0x3d1b5,0x1001020111000,[.raw 2 0x1f7f57f 21 0x136023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,28251,0x110021000111,[.raw 2 0x35fdfd5 35 0x12e0202ac364b3519310196304b2c0229032702de24141f3c1d1e1978181e1704d81b]⟩,⟨2,44751,0x1101021010011,[.raw 2 0x177ddf5 8 0x133020b04013502]⟩,⟨2,87235,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020206013102]⟩,⟨2,69970,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013002]⟩,⟨2,0x2a999,0x110101020001,[.raw 2 0x35ddffd 10 0x1320201360202020106]⟩,⟨2,35464,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13002012e02]⟩,⟨2,0x213d5,0x10120101100,[.raw 2 0x3ddf75f 8 0x135020133020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8875.length) := [(2928,0,0),(6087,0,1),(6251,0,2),(6158,0,3),(6447,0,4),(6186,0,5),(5850,0,6),(4794,0,7),(6495,0,8),(5592,0,9),(6045,0,10),(6828,0,11),(5569,0,12),(0x6f9b8,1,1),(6122,1,2),(5933,1,3),(5929,1,4),(5852,1,5),(6246,1,6),(5863,1,7),(5760,1,8),(6128,1,9),(6029,1,10),(6107,1,11),(5819,1,12),(0x185b1b,1,17),(64409,1,25),(0x437432,1,36),(0x117efb,1,46),(18104,1,47),(2696,2,2),(4977,2,3),(5309,2,4),(6042,2,5),(6146,2,6),(7180,2,7),(5874,2,8),(6526,2,9),(5820,2,10),(4392,2,11),(5969,2,12),(0x4b644,2,16),(0x37c9eb,2,36),(0x4ec23,2,48),(3882,3,3),(5468,3,4),(4358,3,5),(6431,3,6),(7897,3,7),(4071,3,8),(5130,3,9),(6213,3,10),(5887,3,11),(0x261e58,3,12),(0x653e52,3,36),(2463,4,4),(5703,4,5),(6363,4,6),(7146,4,7),(5636,4,8),(6229,4,9),(6213,4,10),(4901,4,11),(5880,4,12),(0x3623bd,4,47),(2267,5,5),(7204,5,6),(6449,5,7),(5174,5,8),(8309,5,9),(6248,5,10),(5394,5,11),(7227,5,12),(2776,6,6),(4327,6,7),(7053,6,8),(5110,6,9),(5678,6,10),(6806,6,11),(5207,6,12),(3207,7,7),(6078,7,8),(4032,7,9),(4816,7,10),(7189,7,11),(5783,7,12),(2823,8,8),(8088,8,9),(6229,8,10),(5065,8,11),(6660,8,12),(2855,9,9),(5623,9,10),(6028,9,11),(4792,9,12),(3338,10,10),(6388,10,11),(5816,10,12),(2308,11,11),(5885,11,12),(0x366994,11,35),(17121,11,39),(2545,12,12),(0x115732,12,17),(0x20ded,12,24),(0xa9272,12,29),(0x1ef03,12,31),(0x4dbaf,12,33),(0x5ce99,12,44),(0xa3b73,12,48),(0xfa528,12,50),(0x122bdc,12,54),(37913,14,14),(75001,14,35),(0x33416,14,43),(0x2645f,14,44),(0x440cf,16,47),(69144,17,32),(55158,17,35),(39344,17,47),(19294,17,50),(73815,19,32),(0x1ffc2,21,48),(0x25df8,24,35),(27420,24,39),(0x800b5,24,47),(64891,24,54),(17287,25,39),(53251,25,44),(0x4e8cb,25,47),(14530,25,54),(0x35010,26,35),(86706,26,47),(6029,27,39),(0x134c6d,31,35),(7506,32,39),(0x3003e,32,47),(0x35f99,32,50),(0x30f76,33,36),(87157,34,39),(0x6d286,34,47),(2863,35,39),(0x1d5458,35,47),(0x19436d,35,48),(0x383605,35,51),(0x15554e,36,36),(73526,36,39),(0x1792e5,36,44),(0x1d7cf0,36,46),(0x180982,36,47),(0x1c8007,36,53),(0x16a808,36,54),(0x21c61,39,46),(11151,39,50),(29402,39,53),(0x2a3f6,43,48),(0x186eae,46,46),(0x2dcd2e,46,47),(0x22373,47,52),(0x1f973,50,50),(0x4fcf8,51,54),(4636,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(597,![1,-15,10,-40,-4,14,-15,-18,16,23,31,-17,-1]),(1262,![15,4,-27,21,-12,-6,23,-35,-3,-10,40,4,-2]),(8299,![1,-2,1,1,-2,-1,-4,2,0,-2,2,1,1]),(63,![3,5,-26,2,-18,26,-6,23,10,-23,-1,-40,-25]),(120,![13,-5,-17,-18,-16,-39,27,40,-34,31,10,-29,21]),(1057,![5,6,7,-35,1,19,12,-40,28,28,-4,4,-6]),(529,![14,3,-18,24,-6,-10,7,-38,-10,-11,28,40,0]),(524,![25,-40,-5,-10,-40,16,-1,8,-1,-1,23,-12,-17]),(930,![23,40,-27,-8,-22,-3,1,9,0,3,0,-13,15])]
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
theorem conclusion : AffineWireTree.Solves t8875 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8875

namespace W113Vega13.C00.N8877
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8877
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8877.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1d1cb,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x1330201360135013406]⟩,⟨2,26440,0x1101021010011,[.raw 2 0x177ddf5 10 0x1360134013306013502]⟩,⟨2,90902,0x1121001010011,[.raw 2 0x177ddf5 8 0x137020c04013502]⟩,⟨2,0x1cf7b,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13502013601330130022308]⟩,⟨2,0x1a4e2,0x1020110101100,[.raw 2 0x1fd775f 8 0x135020c04013702]⟩,⟨2,91334,0x1001210111000,[.raw 2 0x1f7757f 10 0x1350133013006013602]⟩,⟨2,0x1f942,0x110021000111,[.raw 2 0x35fdfd5 10 0x12e0201350133013006]⟩,⟨2,0x3b784,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013602]⟩,⟨2,11467,0x110101000112,[.raw 2 0x35ddfd7 6 0x13602012d02]⟩,⟨2,61283,0x121001010011,[.raw 2 0x377ddf5 8 0x137020135020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8877.length) := [(2993,0,0),(5242,0,1),(5286,0,2),(4628,0,3),(5717,0,4),(4484,0,5),(5315,0,6),(4576,0,7),(4832,0,8),(4545,0,9),(4925,0,10),(5801,0,11),(5496,0,12),(2487,1,1),(5982,1,2),(4608,1,3),(5582,1,4),(4913,1,5),(5148,1,6),(5327,1,7),(4340,1,8),(4718,1,9),(4671,1,10),(5922,1,11),(6143,1,12),(0xc24e0,1,14),(0xc5d67,1,17),(17821,1,31),(0x58690,1,36),(39711,1,39),(0x216989,1,47),(0x600ac,1,50),(0x5812f,1,51),(2589,2,2),(6174,2,3),(5127,2,4),(4097,2,5),(5081,2,6),(3774,2,7),(6673,2,8),(5349,2,9),(4581,2,10),(5420,2,11),(5434,2,12),(0x37ffa,2,50),(0xc5477,2,51),(2065,3,3),(4559,3,4),(6283,3,5),(4089,3,6),(5784,3,7),(4923,3,8),(5391,3,9),(4797,3,10),(5094,3,11),(5416,3,12),(2796,4,4),(4402,4,5),(5400,4,6),(4305,4,7),(5632,4,8),(5600,4,9),(4726,4,10),(5271,4,11),(4827,4,12),(13788,4,39),(0xfd021,4,47),(69428,4,54),(2682,5,5),(4965,5,6),(5549,5,7),(4928,5,8),(4432,5,9),(6259,5,10),(4430,5,11),(5091,5,12),(2572,6,6),(5043,6,7),(4786,6,8),(5487,6,9),(5360,6,10),(4914,6,11),(5105,6,12),(2788,7,7),(5199,7,8),(4889,7,9),(6051,7,10),(3926,7,11),(4766,7,12),(2190,8,8),(4997,8,9),(4772,8,10),(6253,8,11),(6095,8,12),(2996,9,9),(5375,9,10),(5188,9,11),(4829,9,12),(0x3b0f7,9,51),(2361,10,10),(4372,10,11),(3549,10,12),(2768,11,11),(5552,11,12),(2897,12,12),(0xee06d,12,24),(0x1896c,12,33),(29951,12,44),(0x60d89,12,46),(67270,13,47),(18144,14,24),(52011,14,51),(129,14,55),(0x9f3f1,15,47),(36071,16,24),(4179,16,44),(70760,17,51),(0x779ba,17,55),(52011,19,24),(0x26546,24,25),(0x41104,24,35),(1313,24,39),(0xb0b87,24,47),(30440,24,54),(55847,25,46),(0x1931f7,25,47),(0x6cceb,26,36),(12534,29,29),(0x2072f,29,47),(51198,29,54),(22214,29,55),(0x13fec0,31,35),(0x44df6,31,36),(0x6da96,32,47),(85690,33,50),(0x236ec,34,39),(0x3ec9d,34,44),(0x18ce8d,34,46),(60891,35,39),(0xde6d8,35,52),(0x19465,36,39),(0xecc8d,36,44),(68729,36,46),(0xc47cb,36,47),(0x1c0a6,39,51),(32263,39,52),(51385,39,53),(535,40,47),(0xe45f7,43,46),(0x71b60,44,44),(0x11a075,44,47),(0xa5ca3,44,53),(0x17da1a,46,52),(0x507d7,47,48),(0x16dcd7,47,52),(0x9f006,49,51),(15521,50,54),(0x822c3,51,54),(0x18d0a1,51,55),(55764,52,53),(0x3908b,52,54),(0x7bd88,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(78781,![0,0,1,-4,0,1,-2,-1,1,3,0,-1,-1]),(639,![0,1,-12,40,4,-12,20,6,-12,-29,-4,14,10]),(28401,![1,2,-4,0,-2,3,2,2,1,0,-3,-2,-4]),(97,![9,18,-36,5,-19,27,17,17,13,-4,-26,-25,-40]),(35293,![2,2,0,-1,-2,2,-4,0,2,-3,-2,2,2]),(1917,![40,0,-14,-15,18,-20,5,-32,6,-15,11,8,-23]),(950,![12,15,-8,18,-12,9,1,9,-1,-40,-17,10,22]),(434,![7,5,40,-3,21,-33,-9,-32,13,8,-12,34,38]),(43,![10,26,-38,30,-6,-30,0,-39,40,-1,28,-19,-5]),(1507,![26,27,-23,-31,25,-19,40,4,-18,5,-19,-5,-1])]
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
theorem conclusion : AffineWireTree.Solves t8877 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8877

namespace W113Vega13.C00.N8878
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8878
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8878.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x49f893617b251565c812,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020404013102]⟩,⟨2,0x3e24c5ea761ce2c2e470,0x1001010101102,[.raw 2 0x1f7775f 14 0x137012f012e0209080132020104]⟩,⟨2,0x184073485e607d74e320,0x1001010101112,[.raw 2 0x1f77757 14 0x137012f012e020902010a013202]⟩,⟨2,0x1372542a11cb722ac878,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013602]⟩,⟨2,0x1a4d505dc5955921f240,0x110201010001,[.raw 2 0x35fddfd 10 0x1320201370209020106]⟩,⟨2,0x2f99508caa494aa6ffe8,0x110201010011,[.raw 2 0x35fddf5 10 0x1320201040137020904]⟩,⟨2,0x381dfdaabba2237b654,0x110101010002,[.raw 2 0x35dddff 14 0x132020137012f012e020902010a]⟩,⟨2,0x2754aedcb22d1a1725e0,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0xa0169e179dfbd2c7258,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x1330201360135013406]⟩,⟨2,0x1f3accf8ed2fcbeac9b6,0x111021000011,[.raw 2 0x357dff5 8 0x131020137020404]⟩,⟨2,0x5b6f9d0afa1eda7775c,0x111021010011,[.raw 2 0x357ddf5 23 0x535053405330531052e0220041d021a020d0f13013702]⟩,⟨2,0x25709b2727010c907b8,0x1000120101100,[.raw 2 0x1fdf75f 23 0x137020535053405330531052e0220041d021a020d0f13]⟩,⟨2,0x501edf95fdbfef8b52e,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013002]⟩,⟨2,0x7250ac142f6e4b70974,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13502013601330130022308]⟩,⟨2,0x1e8cbcac897e369f04e6,0x110011000112,[.raw 2 0x35f5fd7 21 0x12e023737692f012a0a21201d0a180a170a106911]⟩,⟨2,0x4be431c2ff8aabf28c8,0x10210101100,[.raw 2 0x3df775f 10 0x1350201360133013006]⟩,⟨2,0x10ba60e557aeb08cde0e,0x1001011010012,[.raw 2 0x1f75df7 12 0x13302023601350134012f08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8878.length) := [(0xf44c457f7f9ef297b62c,1,17),(0xd8c59e48ef41328e9c,1,38),(0xc5cfb6632b179f582f0,2,39),(0x18fa77b17fba83a4dea0,9,39),(0xb31b103557b045a5b020,12,33),(0xd0f89ed78d39ec93c724,12,52),(0xfb8ddad6e88c07329d0,13,14),(0x17b7aa5286f63d52e1cc,13,33),(0xdf32f0725ff3d6f0953e,13,47),(0x2985cbb9e2a1d8cc21ee,13,55),(0x1ce0c7dda135bdbdd918,14,14),(0x1f7fc6973b00fe4d1de0,14,16),(0x11ff62e415477a302cf88,14,35),(0x38557725dece1f7488ac,14,46),(0x4958c3617a068f9636c,15,16),(0x419505a9705d655acca2,15,55),(0x87bda9270a8fdd80aec,16,16),(0x29e3751d4ca76d605ecc,16,33),(0x23f2f07de818b615e8b6,16,44),(0x11e741c905b86a670e5e,16,52),(0x1428636c472ed64ad104,17,26),(0xa007dacdf1c693deffc,17,32),(0x2d2f008bff607665368c,18,32),(0x48aa3fa56199d1e7acd0,18,35),(0x14887c0aa9a1218f908c,19,52),(0xd078863316c3e9e392d6,20,55),(0x114a3f895dae400341c8,21,52),(0x8adfb1b00a2781573e54,22,35),(0x3320600626037cf81b0,23,35),(0x16a708faff1ddc7284d0,24,24),(0x4af1210052bddbf17e0,24,25),(0x2cd3d4e009094fd42d28,24,29),(0x298d41b53027d243f620,25,29),(0x2017b1bcf41baa25cd5c,25,44),(0x5637e63ab99986867ddc,25,47),(0x17e4173826eccf3fc57c,25,49),(0x10be8e32649d066edb46,25,51),(0x3b4fbd71198bf8f1afc,26,32),(0x1f622eaa9d0ac67575e70,26,35),(0x5605b57dbf38a4cae330,26,47),(0x1731029ba9696fcae52f8,26,55),(0xde2f3d37804e8d74c3c,27,32),(0x23f7b290e8bc99fe6878,27,35),(0x275c5b137beb719ef1f4,29,29),(0xe2ebfeadfcf1e03290,29,39),(0x3369f5cb410999d8b20,29,42),(0x52e718badaded89489a6,30,47),(0xe415570c594fe475220,31,32),(0xc099e5d29c6a14307fe0,31,35),(0x56d034817fc0ed99bef6,31,44),(0x632d14e1a7269324fef4,31,46),(0x317cd37fdfb49799730,32,39),(0x199c928606b4c0209d2a,32,48),(0xc43fd3b83c61b488ac6,32,55),(0x10a1c6751a9fe90e85bc,33,33),(0x5b53ecb2d217b3d8bb5c,33,47),(0x5918b928c21d5e24d222,33,51),(0x48e6009b828b0747ab3c,33,55),(0x114b6243952b44a85118,35,38),(0x29f7d63e75e087fec4a0,35,39),(0x915dfd03323708ed1fa,35,40),(0x94d1d63bab12a894b27,38,47),(0x2557a1a1cd38b310bc37,38,55),(0x305bd9bd3886c87fc7,39,39),(0x8120f4712b59573b054,39,43),(0xb87a0b99a7a920aff48,39,49),(0x7bac5100b759bce6f36,39,51),(0x33f5facad63334c0e5e,39,53),(0xe86359105a77633e9f,40,44),(0x9466ed9e1acd7a4c56,40,46),(0xe99088caecb25fbbced,40,47),(0x142c92c631cff8e2aa2,42,46),(0x39cfbb46c52a14da7d11,44,46),(0x51336f2c872ef7113140,53,53)]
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
theorem conclusion : AffineWireTree.Solves t8878 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8878

namespace W113Vega13.C00.N8882
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8882
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8882.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x34b90f1fcb23f8e872,0x12011000011,[.raw 2 0x3df5ff5 8 0x137020130020204]⟩,⟨2,0x10d4119fbd1319d938,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0201340130012e06]⟩,⟨2,0x2a651efd354f27712,0x1102100111100,[.raw 2 0x17df55f 8 0x130020204013702]⟩,⟨2,0x40e44c9b3567f0dd2,0x1021010000011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x129fd6555ed1cb4a4,0x120101010001,[.raw 2 0x37dddfd 29 0x132020a361e3505340533052f012714230a20041a0618021114011e19]⟩,⟨2,0x12bc473abdc51616b8,0x110010001112,[.raw 2 0x35f7f57 26 0x136024b347d32642f022a0327281928180a130a120a1101af15]⟩,⟨2,0x1b53e8b97f78d449a,0x1100100111102,[.raw 2 0x17df55f 14 0x130012f012e022402020a013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8882.length) := [(0xb225b6ffc64e22a94,1,17),(0x35e04a9fc11c4f38cc,1,27),(0x1c798ceaeef75349d8,1,29),(0x760462c318a9c7e1a,1,38),(0x2c127ac096ab1044c,1,39),(0x71ee07da6eeb38530,2,39),(0x167659d3a98a84c860,11,19),(0x5797e929867f9cc0b8,13,35),(0x26816328bfe39a5d86,13,51),(0x2639660c420d9cea70,13,52),(0x4cd876b5794edbf830,15,36),(0x57ce1bff4f907c148,15,53),(0x2a71effbe0656ba3e6,15,54),(0xc8a1cbf1096c7b316,15,55),(0x200074b69dfe82fedc,16,51),(0x2eed034d8638d432a,16,52),(0x1bed097679631259c,16,53),(0x13cde477a645726a4a,17,48),(0x1bdcd541fdc6b896aa,18,48),(0x2b8f2af62b775957c,19,24),(0x13da1f92d5fd66d620,19,25),(0x1e43d0a065e3be3a18,19,46),(0x6f5750af77e5be1954,20,36),(0x11ed4bd67790c0398c,22,36),(0x6944f9f3c8b369718,22,54),(0x3c15d7cf4839e3dbc,24,24),(0x1e3b6a2b4578032e20,24,25),(0xd0371da0e06c41940,24,27),(0x2b5fb6d21dc8bfec18,24,34),(0x3c1bf5ea42bf1c12,24,39),(0xf4d2614d9e7e42520,24,48),(0x22f98fc146f1bf1d46,24,54),(0x15c931d8d25b9bc97e,24,55),(0xb9f720215646796f3c,25,34),(0x18def4baf6625574ae,25,52),(0xf81fb9b941f478b10,25,53),(0x8360e7236cfdebce0,26,48),(0x3b9bd82a19d9400dae,26,54),(0x1626dfd17d4bfd4240,27,34),(0x21e8ad67372f73acfa,27,48),(0x806388f07e46611fc,29,29),(0x6b7a8fab7819c0eb3c,29,36),(0x3e048b1e38b6ba2d38,29,46),(0x27dc4aff4d0d7fd44e,30,47),(0xa7ae6dfdf85603d2,30,52),(0x198c6f2588b406ee3e,30,53),(0xaa5ac5f3756c304f8,30,54),(0x13d8c71ba7a3480058,32,32),(0xe1670c6abbf6d7c5cc,32,35),(0x11a37623b41c304d7fc,32,36),(0x12a95864e20b238b2,32,39),(0x279fb53a53adc74e6e,32,44),(0x1ea68855b9f4b1594e,32,47),(0x3e5de1d7425ca6a1aa,32,51),(0xb3600bff73f40deb5c,32,55),(0x29b60718810d563c8,33,35),(0x34d9c4b14ff467c802,33,51),(0x53a384cdfd1134b86,35,39),(0x1a91351e0c3e3aef0,35,40),(0x1abc8d8a64a9522e640,35,44),(0x3ca4b9b791994b168,36,40),(0xdb58d98dfef0207e1c,36,44),(0x386cd4c6d2bc52353a,36,47),(0xe49ecb3f050e3d7826,36,53),(0x3f42f02d752dc6178,38,54),(0x576936ceb2ccf052e,39,51),(0xe3eba91be7a09d09,39,52),(0x2474126acb9e5d261,39,54),(0x3995c8206cd801a7,40,47),(0x46743ba3c588b391f,40,53),(0x1543974a434ca4af6,40,54),(0x183927819852428fd,40,55),(0x134863550ed7fd49f,42,46),(0x41470fd0336a075453,43,51),(0x5c3a10f6b33c4a08c,44,47),(0x3aa53a428bf39549b8,44,53),(0xb7f41bda4dee3e45a2,46,52),(0x3b98ab0ca04b02b3be,47,50),(0xe3c3ab4d95a1d2f0f0,47,51),(0x180f6525b56c14720,50,55),(0x2465199d5db43728cb,51,52),(0x42f24d3f3a37bf7b5f,51,53),(0x1d2c73cd4cc4543e441,53,55),(0x5ecff1bfee3755c683,54,54),(0x137d059336a3137f1f,55,55)]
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
theorem conclusion : AffineWireTree.Solves t8882 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8882

namespace W113Vega13.C00.N8883
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8883
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8883.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x91ad7b6bffd09ba33cfb0,0x211011000011,[.raw 2 0x3d75ff5 6 0x13102013702]⟩,⟨2,0x7fc51d6328b60cac578c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13702013102]⟩,⟨2,0x3913e08eef810debf39c8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013702]⟩,⟨2,0x480b950cd4c2949742154,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x946a923967caee4bbcd4,0x1021010101110,[.raw 2 0x1f77757 29 0xa361e3505340533052f012714230a20041a0618021114011e19013202]⟩,⟨2,0xfc2b4a327c5dc5bdc2464,0x1001011020011,[.raw 2 0x1f75ff5 19 0x133020537053605350a220620021d02180f0f]⟩,⟨2,0x609331a82fba7a856c22a,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0201340130012e06]⟩,⟨2,0x956a2e1dd3d293534aa,0x1000100111102,[.raw 2 0x1fdf55f 10 0x1370134012d06013102]⟩,⟨2,0x12cafcc21874218cda314,0x120101010001,[.raw 2 0x37dddfd 29 0x132020a361e3505340533052f012714230a20041a0618021114011e19]⟩,⟨2,0x8d6a4a51e08cead44b80,0x1001000111002,[.raw 2 0x1f7f57f 21 0x12f02193719343c2e02291424141f0e1b0a187811]⟩,⟨2,0xba105bf975b493aa2c2f8,0x110010001112,[.raw 2 0x35f7f57 26 0x136024b347d32642f022a0327281928180a130a120a1101af15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8883.length) := [(0x36571fc5e70847d966b830,1,14),(0x8c5952ed550f61f4469c,1,18),(0x41ac4c57281994392e4c8,1,23),(0xabe23dda1a50fee9e2aa,1,42),(0x130a0cbeb6fcff3b398fec,13,47),(0xe3d9bbd5729aafaf5f594,13,52),(0x8af787d08b0780342cde0,13,54),(0xf5656fba03e7d741a7358,14,34),(0x238ff29d9ded25ea5daff0,14,35),(0x1296975d327e1d7e32613c,14,54),(0xbc6018a5ba874c845e63a,15,47),(0xb2870f4a9d7f1d8418220,15,52),(0x2923921840ab99b7d88e00,15,53),(0x77790c99eea017254422,16,52),(0x6c20eeffd828cc7aa035c,17,29),(0x95dd5eb8d779030067fa,17,53),(0x57f7f5c85fa043a31f62c,18,29),(0x129adbe7cf2b5fecb150dc,18,35),(0x79c15858add8c28ad0740,20,25),(0xf6488f88c54e3fa47cdcc,20,36),(0xff5aed083ec23641e5ec,23,24),(0x13d07d47f8d82bac604db4,23,34),(0xacca5ee6bab0449f781c,23,48),(0xfbc50f4f4f6ec8f365654,23,53),(0x5437cb103d0e514553838,23,54),(0x53c22fc41f1157ab49e70,24,24),(0x8350eecdabaf87b7cd930,24,25),(0xcaa9e9278c0542914a14c,24,31),(0x14947e1d5e4f47d6a4534,24,39),(0x8a9444bd8e1b2d2f2670,24,42),(0x29833c7f7bdaf2739329a,24,47),(0x1fc16a7f7ebff138f510e4,24,49),(0x25ee76fd65edcc05d5662,24,52),(0x306d1d4263907f782856c,24,53),(0xd78d01dfe564dbcc3c6c0,25,25),(0x5e214d3c1aac8577d5288,25,29),(0x291ae69df5c7e621d0b00,25,30),(0x41ddde41e22fa004d7fc8,25,31),(0x33f3b43d6c29ea2648fac,25,44),(0x2797fd1d87c648ef77398,25,47),(0xabe6f83dc560aaef9da88,25,53),(0x379640d3478597efd2dda,26,53),(0x435c10b9aa55acf3b5edc,26,54),(0x449c421fad55af54e6e94,29,36),(0x100fe64f35beab05dc6fe,29,39),(0x14743aba8349545d0c712,29,42),(0xe941e12f2399ac7119b06,29,46),(0x13bb80dc9532604e9fa126,29,50),(0x26c0c572b6f39722a9664e,29,51),(0x54d7911299dcd8a1a170,30,30),(0xbf9a1233287ef0e935270,30,44),(0x1b92de40c6be57024196e0,30,47),(0x5ff3c1a85b6a582a2d298,31,35),(0x1899e1451ad3016a064bfe,31,54),(0xf1996a808df9fcfa3a8a4,32,32),(0x17977bd4740a09e87ff5e8,32,36),(0xc58f7ac8c2744371f75e,32,39),(0x1c0414d989aff7946727d4,32,47),(0x75f8640b4d67bec4a1f7a,32,50),(0x7a4bc0b4379e01ee9a2e4,33,54),(0xf5e013724197346a05cc,34,42),(0x5c4841abf59d282552996,34,51),(0x3d6435723521950c35d4,35,39),(0x94eb82025976430bcdfa,35,40),(0x2aa19ea7ec105140819ac,36,41),(0x12b3707a7c8aab8612f6d,38,47),(0x24b609bc00c938ee23753,38,54),(0x14c07da510f2e043bf7e,39,39),(0x43c07e05a17c841bf00bf,39,46),(0x6e2aa29aaabfaf9502a5,39,49),(0x1dc246d2c112b8abe11cd,39,51),(0xb5949f60baef305a1566,39,52),(0x4693dfe99ceb21ba6fba,41,52),(0xa8004e92528d7a22f0b94,44,47),(0x9e382ffeacb0d96d11a4f,44,54),(0x1603db35b6059285343bd3,45,47),(0x3026d56048bf6e5ca83720,46,52),(0x4633bbe9efcd5c4c23b24,48,51),(0x20c8c94f0ba3c5fb8fc272,51,54),(0x1711a037b173096a90fdd8,53,55),(0x7d68dd8630e28ee893f4a7,55,55)]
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
theorem conclusion : AffineWireTree.Solves t8883 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8883

namespace W113Vega13.C00.N8886
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8886
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8886.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x62327,0x1001010110002,[.raw 2 0x1f775ff 12 0x1380222040134020b020306]⟩,⟨2,6022,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020134020b04]⟩,⟨2,0x1fe95,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020136020304]⟩,⟨2,50413,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013002]⟩,⟨2,32193,0x1101210111000,[.raw 2 0x177757f 8 0x130020704013402]⟩,⟨2,0x1908e,0x1021010000011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x20245,0x111011000012,[.raw 2 0x3575ff7 10 0x13102012f0224020206]⟩,⟨2,0x2337c,0x1001011010002,[.raw 2 0x1f75dff 12 0x1380201340222020b020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8886.length) := [(7138,0,0),(14181,0,1),(14068,0,2),(14194,0,3),(14060,0,4),(14228,0,5),(14252,0,6),(14301,0,7),(14248,0,8),(14207,0,9),(14076,0,10),(14208,0,11),(14018,0,12),(7084,1,1),(14245,1,2),(0x5d752,1,3),(14326,1,4),(14148,1,5),(14137,1,6),(14101,1,7),(14131,1,8),(0x241ab,1,9),(14262,1,10),(14172,1,11),(14264,1,12),(0x9b4af,1,13),(5212,1,15),(0xf0946,1,17),(0x1a04f,1,28),(0x91fc1,1,32),(0xa18d6,1,33),(0x12393b,1,49),(0x52854,1,55),(7222,2,2),(14196,2,3),(14558,2,4),(14027,2,5),(14047,2,6),(13908,2,7),(13997,2,8),(14035,2,9),(14519,2,10),(14199,2,11),(14485,2,12),(0x63641,2,36),(95327,2,48),(7079,3,3),(14198,3,4),(14191,3,5),(14173,3,6),(14172,3,7),(14182,3,8),(14218,3,9),(14173,3,10),(14173,3,11),(14203,3,12),(7393,4,4),(13859,4,5),(14028,4,6),(13721,4,7),(13853,4,8),(13917,4,9),(14748,4,10),(14232,4,11),(14582,4,12),(16957,4,39),(0x2725ce,4,46),(0x7581c,4,47),(0x4b44e8,4,48),(0x6cffdb,4,52),(7162,5,5),(14273,5,6),(14401,5,7),(14357,5,8),(14307,5,9),(13943,5,10),(14207,5,11),(13994,5,12),(7110,6,6),(14330,6,7),(14275,6,8),(14295,6,9),(14015,6,10),(14157,6,11),(14071,6,12),(7272,7,7),(14444,7,8),(14349,7,9),(13779,7,10),(14181,7,11),(13833,7,12),(31451,7,53),(7176,8,8),(14347,8,9),(13900,8,10),(14168,8,11),(13991,8,12),(7141,9,9),(14000,9,10),(14206,9,11),(13996,9,12),(7317,10,10),(14184,10,11),(14590,10,12),(7084,11,11),(14218,11,12),(7251,12,12),(0x2f4f05,12,48),(0xd7d85,13,47),(11986,15,47),(7582,15,52),(53405,16,29),(0x23c2f,16,33),(0x138221,16,34),(0x61aaa,16,46),(47254,16,47),(0x54f24,16,53),(45385,16,55),(63605,17,55),(10317,18,53),(41116,19,48),(45275,23,53),(0x20e636,24,34),(0x14bbf3,24,35),(0x6405e,24,36),(24620,24,39),(0x4a0e2,24,47),(0x3dc17,24,53),(0x1eddc,24,55),(0x9e220,25,34),(0x5e65e,25,53),(0x73510,26,53),(0x3b6f5,29,47),(0x19b99,29,48),(0xaacc7,31,53),(837,32,39),(0x2d377,32,46),(0x47a37,32,47),(0xdd96b,34,46),(0xb3cf5,34,51),(0x218e51,34,56),(0x434582,35,35),(0x26e5b,35,46),(0x24ee30,35,48),(0x1b7e5,35,49),(0xa0549,35,51),(0x517ca,35,53),(0x54537,35,54),(0x206f3,36,39),(0x2381eb,36,47),(0x51926,36,52),(46390,39,53),(5221,39,54),(19134,39,55),(12905,39,56),(50672,42,53),(0x1cf8e,46,46),(51673,46,50),(0x3e308,46,52),(0xc14bc,47,48),(0x121600,47,55),(0x42ed3,48,48),(61246,48,50),(0x10daef,48,52),(0x672ce,48,54),(0x8db36,52,55),(0xf078d,52,56),(0x566c9,53,56),(0x4543d,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(622,![10,-7,-25,0,-40,19,12,31,21,16,-35,-1,-29]),(0x37ded,![0,0,3,3,0,-4,0,2,1,1,-2,1,1]),(58781,![3,-3,-3,4,0,-1,-3,0,1,-4,2,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t8886 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8886

namespace W113Vega13.C00.N8887
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8887
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8887.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,76476,0x1021010000011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x38355,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020136020304]⟩,⟨2,0x3720e,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020134020b04]⟩,⟨2,0x50288,0x1001011010021,[.raw 2 0x1f75dfd 6 0x13302013802]⟩,⟨2,58348,0x111011000012,[.raw 2 0x3575ff7 10 0x13102012f0224020206]⟩,⟨2,80813,0x110110201110,[.raw 2 0x35d7f57 27 0xa38053705320531052e0a22021e0418041014130136012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8887.length) := [(5465,0,0),(10807,0,1),(10682,0,2),(11244,0,3),(10719,0,4),(10709,0,5),(11098,0,6),(11014,0,7),(10942,0,8),(10864,0,9),(10974,0,10),(10580,0,11),(10639,0,12),(5763,1,1),(11639,1,2),(10117,1,3),(11866,1,4),(10848,1,5),(10531,1,6),(10353,1,7),(10629,1,8),(10829,1,9),(10845,1,10),(11357,1,11),(11754,1,12),(0xe2607,1,46),(0x7aed9,1,47),(5831,2,2),(10339,2,3),(11921,2,4),(10573,2,5),(10689,2,6),(10205,2,7),(10676,2,8),(10760,2,9),(11030,2,10),(11146,2,11),(11760,2,12),(0x61c3f,2,29),(0x1f2bc8,2,48),(0x63cb2,2,50),(5356,3,3),(9924,3,4),(11888,3,5),(10639,3,6),(11692,3,7),(11022,3,8),(11246,3,9),(10450,3,10),(11426,3,11),(10319,3,12),(6163,4,4),(10666,4,5),(10479,4,6),(10050,4,7),(10538,4,8),(10791,4,9),(10885,4,10),(0x1f0242,4,11),(12104,4,12),(0xa2c57,4,14),(0x1892f,4,17),(0x8fc91,4,24),(38836,4,50),(0x1f2337,4,52),(5038,5,5),(11532,5,6),(10782,5,7),(11104,5,8),(10670,5,9),(11379,5,10),(9961,5,11),(10473,5,12),(5324,6,6),(11275,6,7),(10923,6,8),(11093,6,9),(10594,6,10),(11318,6,11),(10696,6,12),(5682,7,7),(11124,7,8),(10902,7,9),(11018,7,10),(10318,7,11),(10059,7,12),(0x1130fc,7,53),(5490,8,8),(10972,8,9),(10840,8,10),(10924,8,11),(10663,8,12),(5399,9,9),(11030,9,10),(10588,9,11),(10707,9,12),(5330,10,10),(11396,10,11),(11059,10,12),(5105,11,11),(11097,11,12),(0xc9c62,11,33),(0x211b7c,11,56),(5918,12,12),(0x78fe2,12,50),(0xebc89,15,47),(29078,15,50),(0x697ae,15,53),(0x5e303,16,47),(0x419b5,16,53),(0x34255,17,48),(87291,19,53),(97546,23,53),(0x25bd2,24,24),(0x9eeff,24,34),(0x440b6,24,35),(0x175b02,24,36),(0x1b5dca,24,46),(0x19c37,24,51),(17104,24,53),(0xa4ef0,25,47),(0x2d120,26,46),(0x70ab6,26,53),(0x7b339,27,53),(37684,29,29),(0x684d4,29,46),(0x6d92d,29,47),(0x25da4,29,48),(0x79250,29,51),(31535,29,54),(18565,30,53),(43903,30,55),(0x2515a,31,34),(0x6b779,31,53),(38675,32,32),(0x573d8,32,47),(4586,32,48),(0x6bb5b,32,55),(0x9e5ee,34,36),(0x38760,34,39),(0x126091,34,46),(0x3ac6c6,34,47),(0x1a8ee,34,50),(20333,34,52),(0x8b607,34,53),(0xa4de2,35,47),(0x17cdf8,35,50),(0x13c74d,35,55),(0x1245b0,35,56),(0x7d512,36,46),(0x1371dd,36,47),(0x1bd232,36,49),(0x18352f,36,50),(0x22996c,36,55),(0x6a0341,36,56),(91212,38,56),(43003,39,55),(47754,39,56),(0x2a619d,46,46),(0x23a052,46,56),(0x9edfd,47,48),(0x286fdc,47,55),(0xb401b,48,48),(0xf8d94,48,52),(0x74308,48,53),(0x795a0,50,50),(0x81eca,50,52),(0x6c2e6,50,54),(0x288a3,51,52),(0x7c09e,51,56),(44033,55,55),(0x26a4f,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(729,![7,-28,-29,23,-40,11,9,26,9,5,-3,-10,-33]),(0x1ddac,![1,-2,-1,2,0,-1,-1,2,0,-4,0,2,3]),(370,![10,-10,2,-33,-8,40,-23,15,-4,12,-21,37,5])]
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
theorem conclusion : AffineWireTree.Solves t8887 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8887

namespace W113Vega13.C00.N8888
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8888
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8888.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x4a3a7,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0201340130012e06]⟩,⟨2,57422,0x1021010000011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x25e06,0x110101000112,[.raw 2 0x35ddfd7 10 0x1340130012e06012d02]⟩,⟨2,0x4c785,0x2001011010011,[.raw 2 0x3f75df5 8 0x133020137020304]⟩,⟨2,0x298bf,0x111011000012,[.raw 2 0x3575ff7 23 0x1310205370534142f0a2e1e240221021a041802111413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8888.length) := [(6904,0,0),(13472,0,1),(14489,0,2),(14737,0,3),(14341,0,4),(14715,0,5),(14065,0,6),(13984,0,7),(14591,0,8),(13485,0,9),(14707,0,10),(13850,0,11),(13681,0,12),(6513,1,1),(15190,1,2),(14122,1,3),(14550,1,4),(14806,1,5),(14327,1,6),(13203,1,7),(15598,1,8),(13178,1,9),(14679,1,10),(14026,1,11),(13230,1,12),(0x37538,1,17),(0xfac41,1,24),(0x104a50,1,32),(0x1c6ee,1,39),(0x701964,1,46),(0x33f64a,1,47),(0x1d7abd,1,48),(89016,1,49),(0xeead9,1,50),(0xf195a,1,55),(6802,2,2),(14692,2,3),(13426,2,4),(13444,2,5),(13527,2,6),(14948,2,7),(13906,2,8),(14299,2,9),(14801,2,10),(15092,2,11),(15097,2,12),(0xc08a7,2,50),(6580,3,3),(14620,3,4),(14042,3,5),(14255,3,6),(14192,3,7),(13908,3,8),(14933,3,9),(13307,3,10),(13904,3,11),(14601,3,12),(7281,4,4),(14607,4,5),(14816,4,6),(14826,4,7),(13030,4,8),(15119,4,9),(13531,4,10),(0x1d8060,4,11),(14137,4,12),(0xb51f2,4,46),(0x563510,4,47),(0x2a4459,4,52),(50953,4,55),(7172,5,5),(15247,5,6),(14303,5,7),(13080,5,8),(15034,5,9),(13335,5,10),(14099,5,11),(14142,5,12),(7626,6,6),(14915,6,7),(13049,6,8),(15744,6,9),(12730,6,10),(12076,6,11),(13772,6,12),(6110,7,7),(15498,7,8),(12323,7,9),(15222,7,10),(15721,7,11),(13029,7,12),(0x1b77f4,7,47),(7032,8,8),(15091,8,9),(14267,8,10),(14945,8,11),(15805,8,12),(6324,9,9),(15005,9,10),(14637,9,11),(12294,9,12),(6956,10,10),(14311,10,11),(15731,10,12),(6633,11,11),(15364,11,12),(0x20bad3,11,36),(0x8b71f,11,51),(0x1677ae,11,53),(0x8378e,11,55),(6786,12,12),(0x35bd7,13,47),(0x4d5fe,14,34),(0x68eaf,15,47),(1995,17,34),(93296,17,53),(7906,24,29),(20573,24,32),(212,24,33),(0x9abe1,24,34),(1004,24,35),(15318,24,39),(0x32dde,24,46),(0x38dfa,24,48),(0x1e5ad,24,49),(0x5c6f1,24,52),(0x86a05,24,55),(0x378f5,25,47),(0x73e16,29,46),(27410,29,50),(0x2f1f2,29,51),(0x3e38f,29,52),(0x54cc1,29,54),(0x6b434,29,55),(0x190a1,30,53),(0x1fdf7,31,34),(0x1a8e8,32,36),(0x77367,32,48),(0x5ade2,32,55),(61924,33,46),(0x30b48,33,55),(0x30b50,34,39),(0xaa7f8,34,44),(0xe58bc,34,47),(4190,34,52),(0xdb821,34,53),(0x85c14,34,55),(0xf9320,35,36),(0x1fb700,35,47),(0xe2092,35,48),(15146,36,39),(0x18d1c7,36,44),(0x19c209,36,48),(0x11fab3,36,53),(0x215dd,39,51),(33671,39,53),(0xa0cff,46,53),(0x1a8f14,46,55),(0x13e284,47,48),(0x1db44d,47,51),(0xf7b12,47,53),(0x1bebe,48,48),(0x77d6f,48,51),(74609,48,54),(0xf56dd,49,51),(0x1e73b5,51,52),(0x2a71f,52,53),(0x55fc7,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(5337,![4,-1,3,-4,-1,1,-3,0,2,2,-4,2,-2]),(1200,![10,-5,25,-40,12,-13,3,-16,11,12,-20,5,9]),(743,![4,-18,23,6,-5,-16,-40,-2,15,-29,30,15,16]),(863,![6,2,-10,7,17,-8,34,-40,2,-25,15,40,-21]),(47774,![2,-3,-1,-4,-1,1,-1,1,2,2,-1,0,-3]),(1267,![2,-15,-12,29,-25,38,-33,40,-22,-18,5,-14,-3]),(1351,![6,-9,-20,16,33,20,40,-14,-35,5,-15,-24,-25]),(684,![19,40,-26,-8,-11,-18,2,29,-34,40,-22,4,29])]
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
theorem conclusion : AffineWireTree.Solves t8888 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8888

namespace W113Vega13.C00.N8892
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8892
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8892.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x4880d,0x12011000011,[.raw 2 0x3df5ff5 8 0x138020130020204]⟩,⟨2,0x5c3bf,0x11012000011,[.raw 2 0x3d77ff5 8 0x138020135020c04]⟩,⟨2,0x1ad99,0x1100102111100,[.raw 2 0x17df55f 8 0x135020c04013802]⟩,⟨2,0x2aebe,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020134020b04]⟩,⟨2,39453,0x110101000112,[.raw 2 0x35ddfd7 8 0x134020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8892.length) := [(16943,0,0),(33334,0,1),(32790,0,2),(33142,0,3),(33366,0,4),(33141,0,5),(32682,0,6),(34005,0,7),(33452,0,8),(33538,0,9),(33784,0,10),(33397,0,11),(32622,0,12),(16722,1,1),(33502,1,2),(33428,1,3),(33404,1,4),(33424,1,5),(33574,1,6),(33279,1,7),(33395,1,8),(33394,1,9),(33360,1,10),(33417,1,11),(33540,1,12),(0x39151f,1,35),(0x4ac824,1,46),(0x1f2c3,1,49),(0x83441,1,50),(0x15b91b,1,56),(17048,2,2),(33725,2,3),(33507,2,4),(33725,2,5),(34403,2,6),(32589,2,7),(33255,2,8),(33228,2,9),(33046,2,10),(33375,2,11),(34428,2,12),(0x4aac1,2,14),(0x8699c,2,48),(0x540fd,2,52),(16782,3,3),(33428,3,4),(33574,3,5),(33763,3,6),(33127,3,7),(33387,3,8),(33339,3,9),(33204,3,10),(33415,3,11),(33824,3,12),(0x515a3,3,47),(16671,4,4),(33482,4,5),(33525,4,6),(33319,4,7),(33401,4,8),(33453,4,9),(33290,4,10),(33417,4,11),(33544,4,12),(16786,5,5),(33795,5,6),(33081,5,7),(33357,5,8),(33328,5,9),(33215,5,10),(33378,5,11),(33857,5,12),(17425,6,6),(32228,6,7),(33190,6,8),(33191,6,9),(32792,6,10),(33391,6,11),(34812,6,12),(17186,7,7),(33606,7,8),(33568,7,9),(33923,7,10),(33450,7,11),(32243,7,12),(16730,8,8),(33423,8,9),(33553,8,10),(33403,8,11),(33201,8,12),(16693,9,9),(33577,9,10),(33393,9,11),(33173,9,12),(16783,10,10),(33477,10,11),(32792,10,12),(0x40b23d,10,36),(16695,11,11),(0x12afe3,11,12),(0x329d8,11,48),(0x25022c,11,52),(17423,12,12),(0xa6ca5b,12,34),(0xfa105,12,46),(0x2df8b0,12,47),(0x769d3,13,36),(0xb99b3,13,46),(0x1d4f2,14,24),(0xb00d1,14,36),(16302,14,46),(0x1e802,14,51),(44091,14,54),(0x97b9c,14,55),(0x71cd6,16,24),(80572,16,47),(0x787db,16,50),(0x45dc4,16,54),(0x14d1f4,17,34),(59686,19,52),(30441,24,24),(0x29cf09,24,34),(0xc2787,24,51),(0x90da4,24,52),(0xfc8c7,24,55),(0x55e3b,25,54),(0xd6c39,29,36),(80651,29,51),(0x1d12c,29,52),(0x7584c,32,36),(0x75124,32,47),(0x19d87,32,51),(0xc6c9b7,34,35),(0x1db90,34,39),(0x19dead,34,51),(0x17c359,34,52),(0xa6818,35,35),(0x9cf879,35,36),(0x4e5388,35,44),(0x316e5f,35,50),(0x4f2966,35,55),(0x2407a5,35,56),(0x1cb7a,36,39),(0x3ca828,36,44),(0x4bb6a7,36,47),(0x44d3bf,36,48),(0x5b327b,36,52),(0x4f13b1,36,54),(24527,39,54),(0xfa66a,44,44),(0x6950f,44,46),(0xb3adb,44,51),(0x1c925,44,56),(0x13434b,46,47),(0xa2919,46,52),(0xf01f6,46,54),(0x7ecf9,47,47),(0x1c1416,47,51),(0x1a43a4,47,53),(0x119787,47,54),(8435,47,55),(0x21072,48,48),(0x39d03f,48,51),(0x3fcf12,48,55),(0x94c71,50,51),(0xe492b,50,52),(0x209bdc,51,52),(0x23ab02,51,56),(0x6d5c5,52,53),(0x305f4,52,54),(0x1c2d40,52,55),(0x173d04,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1a69e,![2,0,2,-1,-2,0,-1,1,2,2,-4,2,0]),(564,![18,-1,23,-10,-23,3,-8,7,17,17,-40,16,-1]),(4386,![22,-4,-28,-11,-3,-12,-40,33,6,6,17,1,-40]),(48277,![1,-2,-1,1,0,2,-1,0,0,0,-1,-4,0])]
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
theorem conclusion : AffineWireTree.Solves t8892 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8892

namespace W113Vega13.C00.N8893
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8893
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8893.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x56ec4,0x211011000011,[.raw 2 0x3d75ff5 6 0x13102013802]⟩,⟨2,48757,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,0x4a5f2,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x46f15,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020134020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8893.length) := [(15824,0,0),(31648,0,1),(31797,0,2),(31864,0,3),(31644,0,4),(31789,0,5),(31659,0,6),(31865,0,7),(31848,0,8),(31816,0,9),(31650,0,10),(31712,0,11),(31666,0,12),(15891,1,1),(31699,1,2),(31748,1,3),(31684,1,4),(31760,1,5),(31799,1,6),(31761,1,7),(31750,1,8),(31755,1,9),(31796,1,10),(31706,1,11),(31692,1,12),(0x230047,1,35),(0x20e45a,1,47),(0x1e7407,1,50),(0x1a5ccc,1,51),(0x8a445,1,53),(0xe6988,1,56),(15834,2,2),(31739,2,3),(31763,2,4),(31794,2,5),(31764,2,6),(31834,2,7),(31754,2,8),(31752,2,9),(31689,2,10),(31621,2,11),(31535,2,12),(15811,3,3),(31792,3,4),(31651,3,5),(31695,3,6),(31601,3,7),(31629,3,8),(31671,3,9),(31702,3,10),(31838,3,11),(31908,3,12),(15950,4,4),(31723,4,5),(31640,4,6),(31667,4,7),(31730,4,8),(31715,4,9),(31748,4,10),(31694,4,11),(31824,4,12),(15820,5,5),(31700,5,6),(31592,5,7),(31661,5,8),(31663,5,9),(31737,5,10),(31891,5,11),(31937,5,12),(15888,6,6),(31661,6,7),(31721,6,8),(31715,6,9),(31806,6,10),(31852,6,11),(31858,6,12),(15777,7,7),(31639,7,8),(31656,7,9),(31701,7,10),(31981,7,11),(32045,7,12),(0x2c031,7,44),(15840,8,8),(31675,8,9),(31731,8,10),(31817,8,11),(31838,8,12),(15853,9,9),(31714,9,10),(31830,9,11),(31845,9,12),(15922,10,10),(31716,10,11),(31734,10,12),(15723,11,11),(31292,11,12),(0x25bb6,11,55),(15576,12,12),(0x51475,13,36),(0x1e784,13,52),(0x68021,14,52),(0x51c41,14,55),(0x68b3b,16,36),(23161,16,52),(0xe52a6,20,36),(5555,20,52),(0x29915,24,24),(0x647e0,24,25),(0x2979d3,24,34),(32058,24,39),(0xf68de,24,44),(0xcb5c0,24,47),(61289,24,48),(0x1bed16,24,49),(0xed744,24,52),(0x673b8,24,55),(0x6e9b1,25,34),(0x157fca,25,35),(0x2ca76,25,36),(29414,25,39),(7297,25,42),(0x71871,25,43),(0x2db46,25,47),(0x300c6,25,49),(0x28cdd,25,50),(0x2bb57,25,52),(0xce431,29,35),(0x6f55e,29,36),(0x7b03b,29,55),(87415,32,32),(0x1b5f21,32,35),(0x181a7d,32,36),(41731,32,44),(0x12082d,32,47),(8516,32,50),(0x91087,32,51),(0x386fa,34,36),(0x228798,34,46),(0x5b896,34,49),(0x2e772e,34,55),(0x1b1d3c,35,35),(0x1080e6,35,36),(78366,35,39),(0xa1fb40,35,44),(0x168cff,35,47),(0xc55d5,36,44),(0x8772ba,36,47),(0x55f28f,36,54),(20255,39,47),(43753,39,52),(80955,39,54),(54520,41,52),(45842,43,52),(9924,43,54),(0x1c4c55,44,44),(0xe125d,44,46),(0x14f6f0,44,50),(0x112978,44,51),(94893,44,54),(0x7a48f,44,55),(0x72ac8,46,52),(0x1b31d6,47,51),(0x3f642,47,56),(0x4d3dd,48,55),(0x135458,49,49),(0x4a007,49,52),(0x85b21,49,54),(0x9e19a,51,52),(0x125a8a,51,55),(0xa1a7f,52,52),(0x29d3f,54,55),(0x226c4,55,55),(7676,55,56),(0x12e0f7,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(495,![37,-16,18,-1,-37,0,-11,20,8,8,-40,17,-11]),(817,![6,4,12,-13,-4,-15,-8,-23,-9,-9,1,29,40]),(0x33355,![2,0,-2,-4,2,0,-2,1,0,0,1,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t8893 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8893

namespace W113Vega13.C00.N8896
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8896.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3de98,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0201340130012e06]⟩,⟨2,0x3f6ba,0x1001010110002,[.raw 2 0x1f775ff 16 0x138022204013501340130012e012c0a]⟩,⟨2,46202,0x110012000111,[.raw 2 0x35f7fd5 23 0x12e020f390a380a350f340f3205300f2f012702181413]⟩,⟨2,49662,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13002012e02]⟩,⟨2,27381,0x1101210111000,[.raw 2 0x177757f 8 0x130020704013402]⟩,⟨2,48628,0x110101020001,[.raw 2 0x35ddffd 8 0x132020139020204]⟩,⟨2,4905,0x1000100111102,[.raw 2 0x1fdf55f 10 0x12f0224020206013102]⟩,⟨2,59597,0x100102111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x34496,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12b02013502]⟩,⟨2,17381,0x1101100121000,[.raw 2 0x175f77f 12 0x13002013801360134022308]⟩,⟨2,18716,0x110110021110,[.raw 2 0x35d7f57 12 0x13602013801340130022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8896.length) := [(8393,0,0),(16801,0,1),(16720,0,2),(16713,0,3),(16808,0,4),(16784,0,5),(16810,0,6),(16641,0,7),(16737,0,8),(16674,0,9),(16783,0,10),(16750,0,11),(16668,0,12),(8266,1,1),(16989,1,2),(16852,1,3),(16477,1,4),(16578,1,5),(16594,1,6),(17060,1,7),(16750,1,8),(16911,1,9),(16686,1,10),(16819,1,11),(16871,1,12),(8301,2,2),(16635,2,3),(16938,2,4),(16852,2,5),(16889,2,6),(16545,2,7),(16734,2,8),(16582,2,9),(16861,2,10),(16744,2,11),(16592,2,12),(8360,3,3),(16887,3,4),(16829,3,5),(16800,3,6),(16662,3,7),(16739,3,8),(16687,3,9),(16774,3,10),(16729,3,11),(16701,3,12),(0x3d182,3,48),(8256,4,4),(16568,4,5),(16566,4,6),(17091,4,7),(16725,4,8),(16992,4,9),(16603,4,10),(16810,4,11),(16944,4,12),(8303,5,5),(16650,5,6),(16949,5,7),(16772,5,8),(16916,5,9),(16686,5,10),(16809,5,11),(16863,5,12),(8328,6,6),(16952,6,7),(16755,6,8),(16860,6,9),(16710,6,10),(16785,6,11),(16858,6,12),(8195,7,7),(16763,7,8),(16493,7,9),(16856,7,10),(16673,7,11),(16523,7,12),(8364,8,8),(16755,8,9),(16778,8,10),(16759,8,11),(16776,8,12),(8303,9,9),(16801,9,10),(16674,9,11),(16650,9,12),(8393,10,10),(16799,10,11),(16791,10,12),(8364,11,11),(16720,11,12),(8329,12,12),(0x29270,12,24),(0xa29c7,12,34),(0x32248,13,48),(27830,14,14),(0xd146c,14,34),(0x411c6,14,51),(0x35dcd,14,52),(0x355da,14,56),(28194,15,47),(72257,16,34),(645,16,44),(0x494ef,16,49),(0x38412,16,56),(41265,18,48),(2945,18,57),(36387,19,56),(0x3d996,22,57),(7897,23,48),(23354,23,57),(0x1db4c4,24,35),(0x116f48,24,36),(91679,24,47),(0x75724,24,48),(0x3747c,24,52),(0x2033a,24,55),(0x2214e,25,47),(0x45b74,25,56),(50229,26,48),(12196,26,57),(0x2d385,27,48),(7396,29,29),(39957,29,35),(0x4835e,29,46),(0x879f9,29,48),(0x38d6a,29,52),(0x2ad7b,31,57),(0x8314a,32,34),(0x38d09,33,48),(0x2f2e11,34,35),(92632,34,39),(0x1eb9e8,34,44),(0x89f58,34,47),(0x3c54f,34,55),(0x104951,34,56),(0xbaa5c,34,57),(0x9bf5a,35,49),(0x1971d4,35,50),(0xd5393,35,53),(0x314cbf,36,44),(0x2d014,36,47),(0x128e6d,36,49),(0x3341b2,36,55),(41081,39,55),(76642,39,56),(89453,39,57),(29755,42,57),(0x1ea0b3,44,46),(0x544df,44,48),(0xb0c36,44,56),(0x345f2,44,57),(0x322d3,45,47),(0x16c6f3,45,57),(0x5c423,46,49),(0x902d1,47,47),(0x17cdc8,47,50),(0xb864f,47,53),(0x1abf33,47,55),(0x135909,47,56),(0x2327f2,47,57),(0x14715a,48,51),(0x1dcca,48,54),(0x18326b,49,55),(0x1decab,49,56),(0x5345a,49,57),(0x164a1e,52,54),(0x270c53,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(80159,![1,3,4,-1,2,-2,-1,-2,0,-1,-1,1,4]),(0x4c4b7,![0,0,1,-4,0,2,-1,0,1,2,-1,-1,-1]),(1620,![8,-32,26,13,-35,-23,-21,40,0,27,-11,9,21])]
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
theorem conclusion : AffineWireTree.Solves t8896 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8896

namespace W113Vega13.C00.N8898
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8898
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8898.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2aae6,0x1001010110002,[.raw 2 0x1f775ff 14 0x13802220401390135012c020108]⟩,⟨2,0x35f74,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020139020104]⟩,⟨2,0x2098b,0x1020110101100,[.raw 2 0x1fd775f 10 0x1370135012c06013a02]⟩,⟨2,0x2132d,0x121001010011,[.raw 2 0x377ddf5 10 0x13a0201370135012c06]⟩,⟨2,72411,0x100102111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,3861,0x111011000012,[.raw 2 0x3575ff7 10 0x13102012f0224020206]⟩,⟨2,64168,0x110101001112,[.raw 2 0x35ddf57 14 0x1390135012c0201080138022204]⟩,⟨2,91885,0x1001011020001,[.raw 2 0x1f75ffd 12 0x13802013601340130022308]⟩,⟨2,0x18883,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013002]⟩,⟨2,1829,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12b02013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8898.length) := [(4142,0,0),(7825,0,1),(7537,0,2),(7978,0,3),(7863,0,4),(7689,0,5),(7876,0,6),(7864,0,7),(7692,0,8),(7499,0,9),(7832,0,10),(7915,0,11),(8118,0,12),(3947,1,1),(8086,1,2),(7757,1,3),(8024,1,4),(7845,1,5),(7784,1,6),(7767,1,7),(7855,1,8),(8014,1,9),(7831,1,10),(7834,1,11),(7785,1,12),(66564,1,14),(0xaddc5,1,24),(0x48acd,1,44),(0x18509a,1,58),(4410,2,2),(7479,2,3),(8233,2,4),(7733,2,5),(7714,2,6),(7499,2,7),(7784,2,8),(8518,2,9),(7786,2,10),(7869,2,11),(7807,2,12),(0x17c934,2,48),(4094,3,3),(7534,3,4),(7792,3,5),(7917,3,6),(8092,3,7),(7917,3,8),(7245,3,9),(7937,3,10),(8052,3,11),(8300,3,12),(4077,4,4),(7788,4,5),(7879,4,6),(7582,4,7),(7682,4,8),(8441,4,9),(7754,4,10),(7737,4,11),(7624,4,12),(4032,5,5),(7935,5,6),(7936,5,7),(7976,5,8),(8088,5,9),(7887,5,10),(7724,5,11),(7460,5,12),(3918,6,6),(7941,6,7),(7890,6,8),(7785,6,9),(7851,6,10),(7824,6,11),(7833,6,12),(4043,7,7),(7991,7,8),(7485,7,9),(7945,7,10),(7930,7,11),(7914,7,12),(3973,8,8),(7858,8,9),(7905,8,10),(7864,8,11),(7849,8,12),(4515,9,9),(7732,9,10),(7475,9,11),(6955,9,12),(3951,10,10),(7909,10,11),(7937,10,12),(4034,11,11),(8302,11,12),(0x20698b,11,54),(4411,12,12),(0x72067,12,57),(6888,14,14),(62925,14,51),(1166,15,39),(39273,16,16),(15781,16,24),(20984,16,31),(40615,16,34),(0x564ee,16,36),(23784,16,39),(1798,16,46),(0x2940e,16,53),(0x1bff8,17,52),(0x78e92,24,35),(0xb7b6d,24,36),(21784,24,39),(0x40a57,24,46),(0xc79c5,24,47),(0x6ffd2,24,48),(88742,24,49),(0x536c3,24,52),(98845,25,35),(27354,25,55),(0x223f1,32,35),(0x1f9f0,32,47),(54911,32,48),(70552,32,52),(0x6abc14,34,35),(0x23e62,34,39),(0x1b052e,34,44),(0x2aec1,34,51),(0x1b2a59,34,56),(0x1e886a,35,35),(6890,35,36),(53607,35,39),(0x3c1eb6,35,47),(0x142bb0,35,48),(0xaaf43,35,53),(0x30e980,35,56),(84807,36,39),(0x5b901a,36,47),(0x66ec2,36,55),(31247,39,44),(17738,39,45),(663,39,47),(39171,39,48),(39,39,54),(72367,39,56),(0xf61fc,44,46),(0xfe234,44,47),(0x36508,46,54),(0x5042a,47,47),(0x218959,47,48),(0x20e72d,47,54),(0x1fd71,47,55),(0x204c1a,47,56),(0x26236,48,51),(0xd80b3,48,52),(0xfc65e,48,53),(0xf6ef4,48,56),(0x2d5b9e,48,58),(0x2fb22,49,51),(0x1bbc9b,49,56),(0x28fc2,52,55),(0xd07a9,52,56),(0x1e287f,52,58),(0x28541,53,55),(0xc02d7,54,57),(0x4287b,56,56),(0x395d4,56,57),(0x671b9,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(10782,![1,1,4,0,2,-2,-1,-2,-1,0,0,2,3]),(727,![5,8,40,-3,15,-24,-9,-18,-9,-4,-3,15,34]),(1444,![13,-7,-24,21,-17,-7,2,12,1,-40,4,12,29]),(0x29520,![2,-1,0,-4,-1,1,-3,1,2,0,-1,0,1])]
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
theorem conclusion : AffineWireTree.Solves t8898 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8898

namespace W113Vega13.C00.N8899
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8899
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8899.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x28ab525039191eab778c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a020404013102]⟩,⟨2,0x1196b8e1dadf1cf8b5a6,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020139020104]⟩,⟨2,0x28933ff302369695944,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12b02013502]⟩,⟨2,0x9d067fd215dc0425bc0,0x1001010101102,[.raw 2 0x1f7775f 14 0x13a012f012e0209080132020104]⟩,⟨2,0x2d7cd8cd23ecaf9ba6a8,0x111021000011,[.raw 2 0x357dff5 8 0x13102013a020404]⟩,⟨2,0x31d8abb22ef5a544a638,0x1001010110002,[.raw 2 0x1f775ff 14 0x13802220401390135012c020108]⟩,⟨2,0xa56932aaa788afa729e,0x1011010002011,[.raw 2 0x1d77ff5 6 0x12c02013502]⟩,⟨2,0xa2bee892be090406934,0x1011010200011,[.raw 2 0x1d77ff5 8 0x12b022204013502]⟩,⟨2,0x42475f4a3adbec72683a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x8d7bc1cedf4a3023bce,0x1001210101100,[.raw 2 0x1f7775f 10 0x13a0209040132020104]⟩,⟨2,0x4da6574ece049270b62,0x110101010002,[.raw 2 0x35dddff 14 0x13202013a012f012e020902010a]⟩,⟨2,0x1365f4ae53ebbf6ec0b0,0x110201010001,[.raw 2 0x35fddfd 10 0x13202013a0209020106]⟩,⟨2,0x265290975849dac82c02,0x110201010011,[.raw 2 0x35fddf5 10 0x132020104013a020904]⟩,⟨2,0x23939e6af1146d172a36,0x1001021010001,[.raw 2 0x1f7ddfd 16 0x13802013a013601340131013002230c]⟩,⟨2,0xa976b5dacddab48ccfe,0x100102111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x4c1f6e6e8b72accc5b8,0x1001011020001,[.raw 2 0x1f75ffd 12 0x13802013601340130022308]⟩,⟨2,0x125772d76c56c8a4715a,0x110101001102,[.raw 2 0x35ddf5f 12 0x1390135012c060133022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8899.length) := [(0x208b365f119d33580eee,9,39),(0x74b7659c9b86e1ae4782,13,47),(0x106157655bcd69af238a,13,51),(0x11453254b639b1f66a20,14,14),(0x1778d5a0b65d15f504e0,14,16),(0x1ddcd186e1e71234c00,14,19),(0x20565ec2feedd2955888,14,33),(0x1b6d317457d8a53ea28,14,39),(0x9250acd8aad1c415295e,14,46),(0x1245cc780a5d8c69ea5c,14,51),(0x97ea2cd4c9a2fcefbae,14,53),(0x1c12e53c93fa7c4249c8,15,47),(0x5f9d8422135ed5d8de8,15,58),(0x3820d0a691d1f53c606c,16,16),(0x9c35073804fdb4ef2dc,16,44),(0x1b8f9e50f25f76424d72,16,54),(0x1457dd1257c12080d268,17,17),(0x1eda0d10048fe39f9b00,17,51),(0x231b5b7b953eeaf15238,18,54),(0x97d4f2f4f69c0e347ce,19,54),(0x3fb4d275fc8ece60c2a,19,56),(0x7f532a80804837975554,20,58),(0x36094747df794f05d694,22,58),(0x12d5c756724279464838,24,24),(0x744093b9246f2dc2ad4,24,25),(0x28d016c4c3e312726324,24,29),(0x12c59e8a361374e78538,24,34),(0x2a83c4073bf2e1c536e,24,42),(0x1feaa6aef3f79cc5dbb2,24,52),(0xb4d2ad4126c61d51fba,24,58),(0x59ffb49705ec73e4fec,25,29),(0xa0070255679c61a948e,25,56),(0x9a83d1f9f1203dab3ea0,26,35),(0xa46230b7e4467c000b0e,26,47),(0xd833b2369a8f4b0ed66,27,52),(0x679bb9e02aa63bf996c,27,57),(0xae8446ff0baccddba20,28,49),(0x3c35fca25ef558c22d34,29,29),(0x45713ca3e0c800f2af54,29,32),(0x6acd62f3c917ec39734,29,39),(0x2d8040f4ccee2e7a40e,29,42),(0x1c9c64fafe2d3bfd09ba,29,52),(0x276d3e0ad7ba94f69ae2,29,53),(0x2b26213901b9bb75c3e,30,44),(0x29e64897548d101d3dc8,31,44),(0x1decbc8db122c671d308,31,47),(0x226266965a9ee4415a0a,31,57),(0x2985a8f6cbb6d5ea956,32,39),(0x2b3e3c4fe4ff6be642dc,33,33),(0xa101d565b02ee2a8d28a,33,47),(0x528a7631ebf1fd60cf6,35,38),(0x222c4af2e0cd62f26132,35,39),(0x644fb4584d8d219468a,35,40),(0x19eb2f959b56aee18dc6,35,41),(0xe2a6bb73fa22c6f372c,35,42),(0x1d527340f243518e6ac0,38,47),(0x30353a670e967d21510,38,49),(0x51e7c1f5eac887ad990,38,52),(0xd5f93cfe790cb21a25f,38,53),(0x2ada145e6731fb2cfa68,38,58),(0xd1310fc2a4d818e6e,39,39),(0x2d0c44c720ba0ca6cad,39,44),(0xf66007c719ac98be53f,39,49),(0xc18931a809362ab16a5,39,54),(0x11e5791d64c1a46a2306,39,56),(0x11d551b33c7d917de2c7,40,46),(0x59d6d287b080e703d06,40,47),(0x140ac9b6ab45f0ffcaf0,41,47),(0x4f614a295cc571308d8,41,52),(0x54239f0aed3b9ecb294,41,56),(0x10973d7f0622323ad4,42,52),(0x3b285c5ad205928aed99,49,49),(0x74be0bc6bdbaf6b5e0c7,54,57),(0x92dd951a91e1b4402359,54,58)]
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
theorem conclusion : AffineWireTree.Solves t8899 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8899

namespace W113Vega13.C00.N8901
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8901
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8901.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x49367,0x12011000011,[.raw 2 0x3df5ff5 8 0x139020130020204]⟩,⟨2,22405,0x11012000011,[.raw 2 0x3d77ff5 8 0x139020135020c04]⟩,⟨2,0x44283,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0201340130012e06]⟩,⟨2,0x2afea,0x1001011010021,[.raw 2 0x1f75dfd 6 0x13302013802]⟩,⟨2,99104,0x1100102111100,[.raw 2 0x17df55f 8 0x135020c04013902]⟩,⟨2,28147,0x1102100111100,[.raw 2 0x17df55f 8 0x130020204013902]⟩,⟨2,4887,0x10211000011,[.raw 2 0x3df5ff5 10 0x1390224040130020204]⟩,⟨2,31088,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013002]⟩,⟨2,59213,0x110100101120,[.raw 2 0x35df75f 6 0x13802013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8901.length) := [(29769,0,0),(59714,0,1),(59963,0,2),(59684,0,3),(59895,0,4),(59880,0,5),(60052,0,6),(59469,0,7),(59875,0,8),(59812,0,9),(59428,0,10),(59672,0,11),(59730,0,12),(29863,1,1),(59751,1,2),(59730,1,3),(59725,1,4),(59750,1,5),(59716,1,6),(59681,1,7),(59745,1,8),(59780,1,9),(59750,1,10),(59750,1,11),(59732,1,12),(29690,2,2),(59709,2,3),(59485,2,4),(59585,2,5),(59300,2,6),(59954,2,7),(59548,2,8),(59819,2,9),(60186,2,10),(59888,2,11),(59709,2,12),(0x223491,2,48),(29738,3,3),(59640,3,4),(59740,3,5),(59777,3,6),(59503,3,7),(59749,3,8),(60048,3,9),(59851,3,10),(59775,3,11),(59678,3,12),(0x322c1d,3,47),(0x13b038,3,56),(29782,4,4),(59625,4,5),(59521,4,6),(59800,4,7),(59611,4,8),(59835,4,9),(60038,4,10),(59846,4,11),(59717,4,12),(0xd4010,4,52),(29827,5,5),(59524,5,6),(59847,5,7),(59661,5,8),(59700,5,9),(59918,5,10),(59804,5,11),(59718,5,12),(29619,6,6),(60021,6,7),(59496,6,8),(59700,6,9),(60263,6,10),(59913,6,11),(59704,6,12),(29706,7,7),(59852,7,8),(60043,7,9),(59557,7,10),(59687,7,11),(59753,7,12),(29827,8,8),(59743,8,9),(59958,8,10),(59806,8,11),(59717,8,12),(29667,9,9),(59578,9,10),(59676,9,11),(59794,9,12),(29568,10,10),(59496,10,11),(59768,10,12),(29811,11,11),(59752,11,12),(29877,12,12),(0x35a37,12,46),(0x1865fb,12,53),(0x14778f,12,56),(45591,13,25),(0x3a06b,13,51),(92544,14,24),(0x6da22,14,36),(0x4132e,14,46),(0xadbbf,14,51),(28686,14,53),(0x9d632,15,47),(0x38ef8,16,24),(8216,16,39),(80720,16,46),(0xe2fee,16,47),(0x143d04,24,34),(66046,24,36),(87521,24,46),(4758,24,47),(0x30c11,24,48),(11815,25,32),(45276,25,44),(0xfee36,25,47),(0x1b116,25,50),(0x22731,25,54),(89374,25,55),(0x49fb9,26,47),(97281,29,29),(0x4798d,29,51),(0x5c1d7,29,52),(0x54430,30,47),(0x62dc2,32,36),(0xdb53e,32,47),(18342,32,51),(851,32,56),(86398,34,39),(0x1b572,34,44),(0x2210d1,34,48),(0x7772b,35,44),(0x5cc5b,35,50),(0x1214f9,35,52),(0x1fd713,35,56),(0x1ed063,35,57),(39062,36,39),(0x147a69,36,44),(0x1327b3,36,47),(0x3ce283,36,54),(0x17c738,36,55),(0x2e5c64,36,56),(43404,38,56),(47601,39,54),(27749,39,55),(36834,39,56),(0x2f14b,46,48),(0x12fd47,46,54),(0x19263b,46,55),(0x27487c,46,56),(0x204fc5,47,51),(0x65f27,47,52),(0x6e513,47,54),(0x91642,47,55),(0x7dca9,48,52),(0xa6285,48,53),(79424,50,51),(0x1fd05,50,52),(1010,51,52),(0xc3676,51,55),(0x1ed701,51,56),(0xe5229,52,55),(0x266a0,53,56),(0xceb30,54,57),(0x10f142,55,57),(0x4fe6a,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x19d58,![3,0,2,-1,-2,1,-3,2,2,2,-4,1,-1]),(97505,![2,0,4,0,2,-3,-1,-2,-1,0,0,3,3]),(310,![8,3,5,32,8,-2,-7,29,0,-40,-13,-6,5]),(2401,![22,0,-31,0,-20,-14,-37,19,-16,2,40,14,-2]),(42970,![4,-2,2,-2,-1,-1,1,-2,0,-2,1,-4,-1])]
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
theorem conclusion : AffineWireTree.Solves t8901 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8901

namespace W113Vega13.C00.N8902
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8902
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8902.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x45fd9,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0201340130012e06]⟩,⟨2,0x244c6,0x211011000011,[.raw 2 0x3d75ff5 6 0x13102013902]⟩,⟨2,0x26230,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13902013102]⟩,⟨2,0x2832c,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,839,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x35045,0x1001011010021,[.raw 2 0x1f75dfd 6 0x13302013802]⟩,⟨2,24526,0x1001011210001,[.raw 2 0x1f75dfd 14 0x137013501330131012f0a013802]⟩,⟨2,1259,0x110101000112,[.raw 2 0x35ddfd7 10 0x1340130012e06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8902.length) := [(40460,0,0),(80043,0,1),(81334,0,2),(81113,0,3),(80158,0,4),(81190,0,5),(79946,0,6),(80541,0,7),(81458,0,8),(80370,0,9),(80203,0,10),(81154,0,11),(80170,0,12),(39780,1,1),(81351,1,2),(81186,1,3),(80557,1,4),(81601,1,5),(80031,1,6),(79638,1,7),(81649,1,8),(80033,1,9),(80962,1,10),(81113,1,11),(80311,1,12),(40169,2,2),(80425,2,3),(80665,2,4),(80132,2,5),(81085,2,6),(81391,2,7),(80224,2,8),(81315,2,9),(80229,2,10),(80602,2,11),(80734,2,12),(40249,3,3),(80750,3,4),(80287,3,5),(80928,3,6),(81222,3,7),(80287,3,8),(80924,3,9),(80568,3,10),(80523,3,11),(80857,3,12),(0x9d86a,3,47),(0x3fc33,3,56),(40484,4,4),(80842,4,5),(80780,4,6),(80275,4,7),(80710,4,8),(80319,4,9),(81326,4,10),(80621,4,11),(80862,4,12),(39996,5,5),(81326,5,6),(81457,5,7),(79947,5,8),(81379,5,9),(80487,5,10),(80414,5,11),(80984,5,12),(40238,6,6),(79805,6,7),(81246,6,8),(80353,6,9),(81050,6,10),(80857,6,11),(80566,6,12),(0x16c1a9,6,56),(40028,7,7),(81683,7,8),(80067,7,9),(80638,7,10),(81249,7,11),(80165,7,12),(79271,7,56),(39982,8,8),(81491,8,9),(80133,8,10),(80430,8,11),(80898,8,12),(40371,9,9),(80342,9,10),(81055,9,11),(80230,9,12),(40807,10,10),(80251,10,11),(81315,10,12),(40274,11,11),(80758,11,12),(0x4be04,11,52),(40385,12,12),(76725,13,47),(0x40292,14,34),(0x1ceb9,14,51),(0x34b67,14,52),(0x700bb,15,47),(0xc0091,16,47),(0x74300,17,52),(0x28dda,20,47),(0x1da3b,24,24),(0x198ac,24,25),(0x1397cc,24,34),(0x1aa428,24,36),(53925,24,39),(4358,24,42),(0x33133,24,46),(0x1223dd,24,47),(0x1a1c47,24,49),(0x5481b,24,52),(93431,24,53),(85879,25,32),(0x3804f,25,35),(41737,25,44),(0x14af7d,25,47),(0x4aa69,25,52),(0x38ccc,26,47),(0x20e85,29,29),(0x616a4,29,34),(0x23e14,29,46),(0xad314,29,51),(0x5cc57,29,53),(33339,29,57),(84427,32,32),(88480,32,35),(0x3353f,32,36),(0x1ac2e4,32,47),(0x799b0,32,51),(0x6f2e6,34,44),(0x144878,34,49),(0x39a44,35,35),(0x4f0be0,35,36),(0x325d2,35,39),(0x6df4e,35,44),(0x6e2da,35,56),(0x15a2db,36,44),(0x2fb2bd,36,54),(0x5780c,36,55),(0x20f2cd,36,56),(16941,39,51),(7821,39,53),(89005,39,54),(4061,42,52),(0xcc6a7,43,56),(0x12f2dc,44,46),(0x15b6f6,44,47),(37261,44,54),(0xf822e,46,49),(0x9566a,47,47),(0x27d121,47,51),(0xaf645,47,54),(69896,49,49),(0x5f872,49,56),(0x3b551,50,52),(0x1c19b,50,56),(0x3807d,51,52),(0x9dbd6,51,55),(0x91471,51,57),(19313,52,53),(0xbbf4f,52,55),(2077,52,57),(0x2c945,54,55),(0x2676c,55,56),(0x1d774b,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(64716,![3,0,1,0,-2,0,-1,2,1,2,-4,1,-2]),(181,![29,-2,14,3,-24,1,-12,16,14,16,-40,13,-20]),(47245,![1,0,4,-3,1,-2,-3,-2,-2,2,1,3,3]),(302,![26,-5,-6,12,-2,-11,-31,26,-7,-40,15,0,8]),(906,![19,-11,-36,7,5,-22,6,-21,-1,11,18,40,-26]),(2333,![21,40,-24,-17,6,-31,25,36,-34,25,-8,-15,15])]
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
theorem conclusion : AffineWireTree.Solves t8902 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8902

namespace W113Vega13.C00.N8906
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8906
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8906.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4ae3e143a5c996d75d8,0x111012000011,[.raw 2 0x3577ff5 23 0x131020a3905360535052e052c0a240420041802100a13]⟩,⟨2,0x167974276936bab496de,0x111011000012,[.raw 2 0x3575ff7 23 0x13102053805350a340532142f0a2e0a24061804100f13]⟩,⟨2,0x1948a846dc4ac002bce0,0x2001001010011,[.raw 2 0x3f7ddf5 21 0x139020536053205300a2e052c0220041804100a11]⟩,⟨2,0x2f25cf78177a4b932a50,0x1001010110002,[.raw 2 0x1f775ff 16 0x137022204013501340130012e012c0a]⟩,⟨2,0x5d541c4cdad7f0e44ea,0x1000102111100,[.raw 2 0x1fdf55f 23 0xa3905360535052e052c0a240420041802100a13013102]⟩,⟨2,0x17ccaf9d322beb65a34a,0x1001001010012,[.raw 2 0x1f7ddf7 23 0x139020536053205300a2e052c14220220041f04180a13]⟩,⟨2,0x2a48317977eb5cb72b4,0x1000100111102,[.raw 2 0x1fdf55f 23 0x53805350a340532142f0a2e0a24061804100f13013102]⟩,⟨2,0xcc738b518d11bd9f136,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0201340130012e06]⟩,⟨2,0x309e2ea48e5ae8fc832,0x1001000111102,[.raw 2 0x1f7f55f 10 0x12f0202040131022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8906.length) := [(0x7fcd93204cb2b2e9144,1,42),(0x180bc12224b4185d096,4,39),(0x4720a41b0e2f0ce01b2,4,42),(0x1efc95563265ffe49582,13,47),(0x373a04ce7a8e84790be,13,50),(0x44c27a74db01cd780b18,13,52),(0xce63bdb5f4e53280f40,13,54),(0x16b8141d44a2047b9630,14,15),(0x82a9e4f6fe2bf193c78,14,16),(0x2037a1da9ba78e0f36b0,14,33),(0x3d4fe4a29445b459ff4,14,50),(0x64e9839ab418e4d5bec,14,56),(0x7010dba459da79af7a4,15,15),(0x19c277bd2abb24717300,15,16),(0x1199b4bf3ab3be5d56d0,15,29),(0xadbc42e7ab0ce2dfb39c,15,47),(0x6186dda64f0a0e193e2,15,48),(0x7075638362e318c139c,16,16),(0xfbd35501e09c9f72cc,16,26),(0x28ed1f848fc9afeaad4,16,29),(0x697e9142b35e4d25a60,16,44),(0x3cb70b50b3f513db3f6,16,47),(0x5ecb02733f0709be8c2,16,48),(0x3d7e10c1294474b6020,17,24),(0x8ded71e971f4c406f48,17,48),(0x39798ef60d4758cab392,17,57),(0x7f267fbe30127aaee0c,18,29),(0x1270c87c0edcf226f0c,20,24),(0x8ded71e971f4c406f48,20,53),(0x1f3851db6dffe32096dc,22,24),(0x22bb9c8d8ae371bde416,22,57),(0x1cdb868277eb73359d14,23,24),(0x9ae276587365bf5a6d8,23,29),(0x419a6fd60aa8e985c0,24,24),(0x92f77c66c084a9fd280,24,26),(0x14bf3427debd560a3468,24,30),(0x14665681465841187b6c,24,32),(0x183236885c6abb52c6c4,24,33),(0x99012c037f5e7546fe,24,39),(0x5a9ec1070926921f9ea,24,42),(0x1947872d1e9c4bc012a8,25,32),(0x2aa0eb87998f238d4fac,25,35),(0x871e65c7d996e213df0,25,44),(0x4330eea4ae1b6cb54996,25,47),(0x2e626241e800d6935528,25,49),(0x4390cc57f766165ded3e,26,47),(0x76d1482a8ec06bf9432,26,52),(0x33d74d3bca19138be342,26,54),(0x27d71728a56a3e9fbde8,27,36),(0x29ec3b38430414c2c448,28,57),(0x4fb3a53784653b26160,29,31),(0xe70cf0849d7b68030da,29,52),(0x268f5097820b09e8e2f0,29,54),(0x3718fb61a0f745fce240,29,55),(0x1ed718b4163d0bdd7068,30,44),(0xdc6e6d77c342aa07d10,30,54),(0x4073c1d06b01193f211a,31,44),(0x1a9517e112663a8789e8,32,32),(0x8fa504b5e64c1f5214,32,40),(0x1fd13d713e6162b57d1c,33,33),(0x306114caf1631e4bf0a8,33,48),(0x53982c71a92a698c3f4,33,52),(0xb489b8fcebf5bcefcee,34,38),(0xe091524fd58f7c7a6a2,34,39),(0xb80f7855119fc7b230,34,40),(0x10dbd6fd9ef2a9a57b74,34,41),(0x1ffcb2e1afe7b119678,34,42),(0x322768d960079073440,35,40),(0x148ba5f0ba727e1d48e,38,50),(0x13da917f17c8210a8c,38,53),(0x92456726d9fce876a5,38,57),(0x5e227717d02f8dabffd,39,49),(0x59d7ad5daadc74609d1,39,51),(0x2438c403f09eb952513,39,53),(0x4dcbe6b39840dcd3e5f,39,57),(0xefddae9a2d90c8e3ce,40,46),(0x8c930290dc26d56f28,40,49),(0x18aa73bb3721822fa95,41,44),(0x12c22ce3719346d2fed,41,57),(0x7537a0926961eb5dc69,42,46),(0x419fe3b12fc631e856,42,56),(0x80c636c2203241c1ba,42,57),(0x254b8f67f2a8036f6c46,51,54)]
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
theorem conclusion : AffineWireTree.Solves t8906 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8906

namespace W113Vega13.C00.N8907
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8907
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8907.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x28f0890f76e740,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013902]⟩,⟨2,0x5400c60b0c79f4,0x1001010110002,[.raw 2 0x1f775ff 16 0x137022204013501340130012e012c0a]⟩,⟨2,0xe23abe6cbd770,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13802013902]⟩,⟨2,0x2373c35b97308c,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0201340130012e06]⟩,⟨2,0x1992827a1cfe50,0x210110101100,[.raw 2 0x3dd775f 6 0x13902013802]⟩,⟨2,0x3c6248a2657a0,0x110101001112,[.raw 2 0x35ddf57 16 0x13501340130012e012c0a0137022204]⟩,⟨2,0x2117b78a060c28,0x111011000012,[.raw 2 0x3575ff7 23 0x13102053805350a340532142f0a2e0a24061804100f13]⟩,⟨2,0xf1502c1dc2e94,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12b02013502]⟩,⟨2,0x3539f6193f588,0x1000100111102,[.raw 2 0x1fdf55f 23 0x53805350a340532142f0a2e0a24061804100f13013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8907.length) := [(0x1d358c4a4e3148,1,29),(0xafe949d7157b0,1,39),(0xf77a2c9a7ec910,1,54),(0x16792cf22e79900,4,32),(0x14f302661c13808,4,47),(0xa3d34f7123be90,4,54),(0xac3e0f84bea6a8,13,34),(0x24024479a23800,13,47),(0x88fc9143a84648,13,52),(0x2021a4fa92238c,13,56),(0x267b80362e3530,14,36),(0xf75b0471369ac,14,46),(0x8c6adecb5ea00,14,55),(0x389bdcb73fba34,14,56),(0xe674e970db000,15,15),(0x1692c1fbe3920,15,24),(0x65d861a4baeac0,15,34),(0x96421708e8a826,15,44),(0x4b5e352279fd0,15,50),(0x491f479ef4c948,15,52),(0xc5d59f305c3094,15,56),(0x2e6790a2db664,16,24),(0x9c6ebf1bfd940,16,29),(0x9690b5c5ec0728,16,34),(0x2c0a64a7a2b0d8,16,44),(0x3f1ef2078d87d4,16,46),(0x1f3a1b0ca6e48,16,52),(0x5c2feddabdbec0,19,24),(0x57a115ab6f4a0,20,55),(0x3fb30bf02a8de0,21,24),(0xff7b068245124,22,24),(0x1a8f546b31c180,22,55),(0x279387dc2ff82c,24,26),(0x444b0f227f27ac,24,33),(0x192e36537eb42,24,41),(0x559a569b33ee,24,42),(0x54c8ce8a7d9b2,24,47),(0x4136e5e2fe5566,24,52),(0x17c992d337eaa,24,56),(0x8f8d5cc32c0dc,25,29),(0x159aba248b2fa48,25,35),(0x41d6b829e602ea,25,44),(0x17248d942654c8,25,49),(0x3c19eb78fd7d66,26,44),(0x3024608de6e7bc,26,56),(0x2493640c3997d4,27,46),(0x42f83ea87b814,29,32),(0x1721ed3a8531c0,29,36),(0xcb217f0e6bb0,29,39),(0x812953b6a3f55c,29,51),(0x67d28c7f92dbe6,29,52),(0x3f983cbc16dbc4,29,54),(0x6bb1d478f164d0,29,56),(0x74b615e4ac9bba,31,44),(0xa1f7621735b20,32,32),(0xb02d39678fc90,32,33),(0x536ceba33f19d0,32,47),(0x4de0a6548a13fc,32,56),(0x43f9ab93e398ac,33,44),(0x893ed26bad2018,33,52),(0xd2ec8063343494,33,56),(0xb2e8aeba02210,34,34),(0x7a8923c740ef4,34,41),(0x15ce67980fabc,34,42),(0x2194fc281344b4,34,48),(0x1f8e29518260b1c,34,54),(0xf7873734da2c54,34,57),(0x6d3f357d32a870,35,48),(0xe30f1d07237dc,39,51),(0x20621c96169b0,40,44),(0x589c17366710be,44,51),(0x7c0c4a254fb03,44,53),(0xb095b88a25c40f,44,56),(0x232959c77c1056,46,46),(0xcf2a7ff8172b78,46,52),(0x31c60201dababa,46,54),(0xfb5bb3c384bb0,47,48),(0xea1a17c1cfcaa0,47,51),(0x2bd952520600c8,51,52),(0x162b5b661a1dd7c,51,54),(0x46d7582528168,52,52),(0xdff2aef0cc9558,52,56),(0x193dbb69af4d302,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t8907 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8907

namespace W113Vega13.C00.N8908
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8908
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8908.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x24877,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x133020138020b04]⟩,⟨2,0x1fbef,0x1101021010011,[.raw 2 0x177ddf5 8 0x133020b04013802]⟩,⟨2,0x3f537,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020134020b04]⟩,⟨2,58432,0x1001210111000,[.raw 2 0x1f7757f 12 0x13801330130060134020b04]⟩,⟨2,0x282fe,0x110101001112,[.raw 2 0x35ddf57 14 0x1350134012c020b080137022204]⟩,⟨2,12771,0x10110201100,[.raw 2 0x3dd7f5f 12 0x138020136020b0204020108]⟩,⟨2,78514,0x111011000012,[.raw 2 0x3575ff7 10 0x13102012f0224020206]⟩,⟨2,48452,0x1011012000011,[.raw 2 0x1d77ff5 6 0x12b02013502]⟩,⟨2,98189,0x10120101100,[.raw 2 0x3ddf75f 8 0x138020133020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8908.length) := [(2984,0,0),(6389,0,1),(6054,0,2),(6310,0,3),(5631,0,4),(6978,0,5),(6037,0,6),(6692,0,7),(6161,0,8),(6403,0,9),(6284,0,10),(6030,0,11),(6113,0,12),(2864,1,1),(0x1fda0,1,2),(5574,1,3),(7007,1,4),(6760,1,5),(6676,1,6),(5406,1,7),(6316,1,8),(6355,1,9),(6187,1,10),(6857,1,11),(5582,1,12),(0x1427a7,1,14),(20764,1,16),(0x54100,1,17),(0x2293f,1,27),(0xe47a8,1,32),(0x3e72a,1,34),(12304,1,42),(2456,2,2),(4745,2,3),(5805,2,4),(6598,2,5),(7064,2,6),(6818,2,7),(6311,2,8),(7491,2,9),(6236,2,10),(6299,2,11),(5348,2,12),(0x380fb,2,29),(2468,3,3),(8097,3,4),(4300,3,5),(8921,3,6),(5641,3,7),(7387,3,8),(7459,3,9),(5910,3,10),(6175,3,11),(5629,3,12),(1677,4,4),(6674,4,5),(5063,4,6),(8066,4,7),(6288,4,8),(5965,4,9),(6997,4,10),(5429,4,11),(6810,4,12),(0x7c49e,4,14),(0x28bb89,4,47),(0x1d664f,4,48),(51948,4,52),(0x10a71b,4,54),(1979,5,5),(6697,5,6),(7340,5,7),(6246,5,8),(7705,5,9),(6512,5,10),(7239,5,11),(7312,5,12),(2515,6,6),(6388,6,7),(6309,6,8),(4756,6,9),(6747,6,10),(5793,6,11),(7011,6,12),(2240,7,7),(6114,7,8),(5800,7,9),(5910,7,10),(7111,7,11),(5476,7,12),(0x93e88,7,47),(3249,8,8),(5729,8,9),(6251,8,10),(5749,8,11),(6400,8,12),(2463,9,9),(6517,9,10),(6581,9,11),(6544,9,12),(2943,10,10),(6102,10,11),(6021,10,12),(2858,11,11),(6336,11,12),(0x54448,11,32),(2508,12,12),(0x5154e,12,24),(0x15cead,12,29),(0x19f394,12,46),(30052,13,47),(0x28b5b,14,34),(0x218a3,14,51),(0x5c394,15,47),(0x3bd84,16,24),(0x65060,16,44),(5971,17,24),(40339,17,29),(787,20,24),(54950,24,24),(19583,24,26),(14444,24,39),(0x7edbc,24,44),(0x79a31,24,52),(0x31bcb,24,53),(0x55979,24,54),(25125,24,55),(0x1e02c,24,56),(0x3bccd,25,44),(1514,29,32),(27811,29,33),(0x23d2b,29,51),(0x58903,29,52),(26321,29,53),(0x448d3,29,55),(79694,32,48),(0xc3f12,34,35),(0x18d95,34,39),(0x3af33,34,44),(0x573b1,34,54),(0x1a0050,35,47),(0xfc89d,35,48),(0x4174fa,35,51),(0x4a413,35,55),(18814,36,39),(0x106b64,36,44),(0x5e40f,36,48),(2379,39,51),(26483,39,55),(17201,44,46),(0x36b12,44,49),(89819,44,54),(0xa82a4,44,55),(0x41f4a,44,56),(0x368c3,46,52),(0x1145b4,47,48),(0xfd3eb,47,51),(0x224bf,47,55),(0xe543c,47,56),(0xd8269,48,51),(0x95244,48,53),(9832,48,56),(0x5a8eb,51,54),(0x35d91,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(6784,![1,0,3,-3,4,-2,-3,-2,0,-1,3,1,4]),(0x1c96f,![0,0,0,4,2,-2,2,-3,1,-1,1,-2,-1]),(690,![21,0,40,2,22,-31,-17,-10,-3,-4,0,24,24]),(35,![8,0,15,-38,-5,40,-26,3,-25,13,-5,21,-11]),(3027,![3,0,-6,-35,40,-12,31,-5,0,26,-22,-12,-5]),(667,![9,4,31,18,40,-40,6,-20,10,-31,8,7,33]),(97779,![1,3,-3,1,1,1,3,0,-4,0,-3,1,2]),(258,![5,-14,-23,-40,18,-32,33,-7,14,24,4,20,-12]),(415,![4,-21,8,-8,30,40,-3,-40,-6,-14,-9,14,-25])]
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
theorem conclusion : AffineWireTree.Solves t8908 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8908

namespace W113Vega13.C00.N8910
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8910
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8910.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x174d774b81d37e1cb088,0x211011000011,[.raw 2 0x3d75ff5 6 0x13102013802]⟩,⟨2,0x1dbd37c4f4384cce7d18,0x110101010002,[.raw 2 0x35dddff 23 0x132020a370a360533052e052c021f041a04180a0b0f13]⟩,⟨2,0x154384d0090133f22192,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013102]⟩,⟨2,0x193b26c1e74cf9c0bcae,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020134020b04]⟩,⟨2,0x23841a24a0845afb6e58,0x1001011010021,[.raw 2 0x1f75dfd 6 0x13302013702]⟩,⟨2,0xdfc26dff676036d7182,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,0xad8d0573f2fc8b7d314,0x1001011210001,[.raw 2 0x1f75dfd 24 0x4b364b324b2e192d02280326141a3c191e1801e113013702]⟩,⟨2,0x5d7356c4b23f4ff3610,0x1001010101112,[.raw 2 0x1f77757 23 0xa370a360533052e052c021f041a04180a0b0f13013202]⟩,⟨2,0x2d3cbd4e98ad4390426,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0xbeea35f563b767d1f7c,0x1001010101102,[.raw 2 0x1f7775f 25 0x5370a360a2f0f2e052c021f08180a0b0f1101370133013206]⟩,⟨2,0x9e686a1cd3b278e128,0x1011010002011,[.raw 2 0x1d77ff5 6 0x12c02013502]⟩,⟨2,0x7de7a1ea2231c64a0d6,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013002]⟩,⟨2,0x4118b08973f6f9620b4,0x110011000112,[.raw 2 0x35f5fd7 31 0x12e0205372d34323001eb2f052c022a6e24121f241d261812170e1001f019]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8910.length) := [(0x92ad0d9a8b9d0eb12c8,1,39),(0xaf4e3306feed6c8f3a,4,39),(0x1888e34bbc37dd73a7ca,13,47),(0x2de6ed1b753261107266,13,52),(0x3407c874961bcbf05794,13,54),(0x762da95d58eb51716f2,13,55),(0x51309810b80aff3c4622,13,56),(0x450555d0f25f16fdbf46,14,51),(0x152cd2d1bd8da7b6f28c,14,56),(0x24ad84a8b63e4c1a1824,15,34),(0xa41b8c6fe9ec8a157f8,15,36),(0x613d168829e1bf0107fe,15,44),(0x180d2dccf3feb55e4594,15,55),(0x1af4a91f1abc19eacb4,15,56),(0x1451ae01f64a9d1a4214,16,34),(0x198737e47ced4177ad9a,20,46),(0x19d3036fbffe2534ee3a,22,46),(0xcab6faa4df201ffe430,22,51),(0x1447e495f46daba10af2,22,54),(0x14393d1de1fe63d20898,24,24),(0x109d46dff36a135756e4,24,27),(0x1878624c5a9aa5827970,24,30),(0x7d910363c735993e628,24,31),(0x88eefe1978315ab732,24,39),(0x1376f82aa907d6d6a8,24,40),(0x3f564b4e42330368d8e,24,41),(0x7f904ed9b36f9944e478,24,49),(0xf2f8e21e198cc3102d8,24,53),(0x4bfb941869d78d6dff52,24,54),(0x2f747af6ac405c47e434,25,35),(0x3e9a77b5f5d64fc16c28,25,44),(0x78f20c791630b1fbd130,25,47),(0xf5360e23a6091d7e82c,26,35),(0x64dd1d27afd4fac78ce6,26,47),(0x3dc506de650225acb1e6,26,51),(0x127f00d1fe1b36025590,26,54),(0x327c4c11f80f771e14ec,26,56),(0x27c1823aae5d7cbbdbd0,27,46),(0x1e0e949c4af672d3ae08,29,29),(0x8d19b3f2a1e6a979aa48,29,36),(0x4237996fd045f65738e,29,39),(0xa55fbd869cf4cbdbe24,29,46),(0x2773c97116b3ef7a2ae4,29,50),(0xaa30fb9a1626fe95dfa6,29,51),(0x3067b87781d00448001c,29,53),(0x27f5e880aabaac0fd866,29,54),(0xafea0e157c2017efefe,29,56),(0x90ac29d6fa53ef8f6b2,30,55),(0x3ef469d505f513111c34,31,35),(0x44bf61235a8dd645625c,31,44),(0x1dbeaadd0dc0502fa4fe,31,55),(0x38b90270a2057c14a874,32,36),(0x2cdc40ddb234f5e524e2,32,44),(0x3e7550485424d19fb9c4,32,47),(0x6f6041e2aec768661b56,32,51),(0x558f44e7d486bd6ba132,32,53),(0x7ea2b42f561112052174,32,54),(0x57bbc955d39cfdf69690,33,35),(0x8cab266a64ee1b43bf2,33,47),(0x1da25c785ae959c6926,34,40),(0xfb8bcbe790507a2260,34,41),(0x81ca4bd08d326b1daa4,34,42),(0x142b75a81287d4ecc770,35,39),(0x378e0a8cbffeeb3ac8,36,38),(0x12e4e8176e234e7ab26,38,52),(0x9ad8e8dc1b667aac569,38,55),(0x921800a5f6b4bf9b143,39,47),(0x60da8e0c1ca88c1c143,39,52),(0x1681084eb5236fe2aaa,39,55),(0x27ed91014ea9da68cac,40,44),(0x2b3091a7996371cdd22,40,47),(0x372202a62ff2da3fd64,42,46),(0x29bc3c91fb5759ffe,42,50),(0x10a06079e7a17e60e207,44,45),(0x159e2f70172a4a34a55b,44,47),(0x1667e450a73cabd6646f9,49,49),(0x7c04138ab86d26cf8798,50,50),(0xc981e9ae5a568398e7d,52,52),(0xc58f3b3a0a651f673037,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8910 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8910

namespace W113Vega13.C00.N8911
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8911
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8911.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x216b6119f0e30b46,0x12011000011,[.raw 2 0x3df5ff5 8 0x138020130020204]⟩,⟨2,0xc49c038614bcd40,0x11012000011,[.raw 2 0x3d77ff5 8 0x138020135020c04]⟩,⟨2,0x1758d4b290232a3e,0x110101010002,[.raw 2 0x35dddff 23 0x132020a370a360533052e052c021f041a04180a0b0f13]⟩,⟨2,0xdb20364ebc5d772,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020134020b04]⟩,⟨2,0x65f7a1dd9dd7296,0x1001011210001,[.raw 2 0x1f75dfd 24 0x4b364b324b2e192d02280326141a3c191e1801e113013702]⟩,⟨2,0x6b2c77872916bf2,0x1001011010021,[.raw 2 0x1f75dfd 6 0x13302013702]⟩,⟨2,0x10fcbcc6563c94ec,0x1001011010012,[.raw 2 0x1f75df7 23 0x1330214370a360f320a2f0f2e052c021f08180a0b0f13]⟩,⟨2,0x103b0bfed816dda,0x1100102111100,[.raw 2 0x17df55f 8 0x135020c04013802]⟩,⟨2,0x8d0ea848ecc6b42,0x1001010101102,[.raw 2 0x1f7775f 25 0x5370a360a2f0f2e052c021f08180a0b0f1101370133013206]⟩,⟨2,0x2c1f886eb5f75f2,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13002012e02]⟩,⟨2,0x7c91a7b7269f496,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8911.length) := [(0x3cd1e9810804db1c,11,27),(0x2a36f6eb2c6e1f30,11,29),(0xc5269c85e03bd60,13,31),(0xd335a3cb790960e,13,47),(0x12e81d097246fb3e,13,52),(0x15dd1cda747fbbc,13,53),(0x3a590ac0893bd82c,13,54),(0x2f2294c9686568d8,13,55),(0x14d748ce22f6f98,14,26),(0x213e0332b8c8dfdc,14,34),(0x370086bfca401b0c,14,46),(0x40bec711548e87a4,14,48),(0x63a5904e856a04ec,14,51),(0x2bc53bf12171c0ac,14,53),(0x1660431d94066b8c,15,34),(0x478efb16c6ef474c,15,36),(0x2965cff8f209a7c8,15,44),(0x41a557cc0f35dda,15,46),(0xc01518b9dac0b48,15,50),(0x5d7083f38915df0,15,55),(0x214bbf4fd33c5b28,15,56),(0x83de67662a484cd4,16,34),(0x377ce4da40006046,16,44),(0x153b9942ae097ff6,16,46),(0x1cb228ce8c101fe2,16,47),(0x22f23baf0cb18e54,16,56),(0x4a282052f452a632,17,51),(0x1713d737e941602c,20,54),(0x21ac8fdada345d4c,22,46),(0xd3bb8ab81903610,24,24),(0xc2422ddaedbe020,24,25),(0x7ea13a6719bce0,24,27),(0x6b590f3f97260e,24,42),(0x542b46775f136324,24,46),(0x5272e67061f533cc,24,48),(0x6ff54063caeabd6,24,49),(0x71978e8f64cb65c,24,54),(0xfcbbe5e8c25c2b6,25,44),(0x708ba7077f5587b2,25,47),(0x3cad24e8c14ffca,26,46),(0x2ffd7aa5393a6570,26,47),(0x4ed3ae43d75b9514,27,34),(0x4d6c8af4bcc4bda,27,46),(0x7521c132382315a0,29,36),(0xa5b819893ffb60,29,39),(0x1c0c3fc9aeb4edaa,29,48),(0x2f1262cb9ab72a82,29,50),(0x5bb3460adc829e8e,29,51),(0x3b8910d3c2cb712,29,53),(0x2086c2f524d155d2,29,54),(0x235a519b9947834,31,34),(0x2d3ec0466355724e,31,47),(0x19fa8715133dcb74,32,33),(0x4b0edd4eb40dfe0,32,47),(0xd23eed05528e782,32,51),(0x5c35c4ae41c16c7c,32,54),(0x7350ff868d554d8,32,55),(0xa3bcec1eeb57f1a,33,47),(0xd24cc2e3b3e546,34,40),(0xbefbe5dcf03f796,34,46),(0x93125d8f9e14c5e0,34,49),(0x1be435238df2068,36,38),(0x1a244320659d4534,36,44),(0x111be4cd8e984be,38,54),(0x4ec50da67858e86,38,55),(0x8fb08de15aec6d0,39,47),(0x2b31c1e5eeb41b6,39,52),(0xa6105df9a9502e6,39,55),(0x2a406a4c8657fd08,44,44),(0x489a9cc438a739ed,44,46),(0x45201c58338649dc,44,50),(0xc7667faf15b43f8,46,48),(0xab4c38338367d3bf,47,47),(0x614824d8ae9e345f,47,53),(0x50450f36e6e7a515,48,53),(0x2d6892bcab82691,50,50),(0xffb46531df08301,50,56),(0xfc5c44113e015c15,51,55),(0x36f837c23fb1040a,52,52),(0xf80eb8701aba365b,53,55),(0xf0408c7e962566c4,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8911 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8911

namespace W113Vega13.C00.N8913
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8913
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8913.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xa651d43a1e5720bf8,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x64fee96f9901d560e,0x1001010121000,[.raw 2 0x1f7777f 10 0x1340201320202020106]⟩,⟨2,0x29a28279c163a3dee,0x1001010121010,[.raw 2 0x1f77777 10 0x1340201040132020204]⟩,⟨2,0x114de03181eb41220,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013002]⟩,⟨2,0x31699d9f38c406868,0x110011000112,[.raw 2 0x35f5fd7 26 0x12e0203f42f042a0127039024281f501d50181e141e1203db13]⟩,⟨2,0xaab6e0f1602b06c9c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340224020206013102]⟩,⟨2,0xc696c20d366319fc,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013302]⟩,⟨2,0x29602fc0b381cf41e,0x110101020001,[.raw 2 0x35ddffd 10 0x1320201340202020106]⟩,⟨2,0x22412ef6b0634e48e,0x110101020011,[.raw 2 0x35ddff5 10 0x1320201040134020204]⟩,⟨2,0x3ea37bf789d8ecfc4,0x110121000011,[.raw 2 0x35ddff5 10 0x1310224040134020204]⟩,⟨2,0x64594820f7a22379c,0x120100111100,[.raw 2 0x37df55f 8 0x133020404012b02]⟩,⟨2,0x436fd612b49477788,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020133020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8913.length) := [(0xd75493ae28c31d1b4,1,15),(0x28ba6a833c70b86974,1,16),(0x2b998df8f81aa4b948,1,17),(0xfe9300f693dce5764,1,19),(0x9108dfb6139c1be60,1,32),(0xc11918f7647c7c9e0,1,33),(0x80c0e7283863b41d0,2,19),(0x51c3b48d07bd33e20,12,17),(0xd2849bb54020e7ff0,12,29),(0x3e67cfce060ed1328,12,31),(0x1709e3bed25d1d4370,12,33),(0x4759fc41d1acbbb770,12,48),(0x226e0accb46bfca616,13,47),(0x56fd2f337c0ecf580,14,14),(0xf053c48be476ccc,14,39),(0x132e9dd06ba409d2a0,14,47),(0x1790fa17923cbb0ed0,15,47),(0x28360a25d4dd731eec,16,52),(0x6fe9235da041aae4,17,39),(0x2a1ea85ad095c1802,17,51),(0x3769b273bfcee5ee8,18,35),(0xb1523b0bff62dfc8,20,25),(0x2c71428ded75fef58,20,36),(0x9847249b768ac306e,21,47),(0x45d38194b07d34776,21,51),(0x50d73cb4fc707ad7e,22,47),(0x413fa3bfcffc8dc1a,23,51),(0x64092ce9af7469670,24,24),(0xf7c003d9c77155798,24,25),(0xee29579a2791bd70,24,39),(0x245d53f1a82863ae56,24,51),(0x801252d9161860670,25,25),(0x48cda1d316a765bf0,25,29),(0xa5f4d3215d81be3c,25,39),(0x2e2023c04dba72c9e8,25,47),(0x7b0b8d2615c436a9c,25,51),(0x9d3f2da0efaafeac0,26,36),(0x651c3ca9bbe91d3a,26,47),(0x926a8883e63e287d4,26,51),(0x7107488c38440054,27,39),(0x10c46289bbc94cb8,27,42),(0xbabeaf23c243be94,27,51),(0x2c71428ded75fef58,28,36),(0x32fdf940a2b7c7ca8,29,29),(0x64d1ef547fc81ef38,29,32),(0xa85a1d1a5e6520a0,29,39),(0x94fa2b260b18ba0,29,43),(0x12eb2b7496989c43e4,30,35),(0x2fe7464b8ee9945220,30,36),(0x52bb53d7f24d8e840,30,51),(0x17142c28f3958ec34,30,52),(0x1032b1412b0d7edf84,31,35),(0xfd2875b525437bfe8,31,36),(0x3226a3137a28a6ac,31,39),(0x8dfc72185177dff4c,31,46),(0x28f00b1f2c1180ab76,31,47),(0x58da3076e9a3045a8,32,32),(0x3d79e7ff2f6068d84,32,35),(0x1f16b418c730b00bb8,32,47),(0x10d35017f893a8c3c0,32,48),(0x51889ec065f818e9c,32,50),(0x8681845c2011d06dc,32,51),(0x32d420222449145cc4,33,35),(0x5d5c56e1d190a8b200,33,36),(0xc4d97e5ad1b8f760,33,39),(0xb3d40961791a9c17c,33,47),(0x72524009a597f8ed0,36,38),(0x4d5d6c3f29ab53b684,36,44),(0x41ca5ed453cbc586,38,51),(0xd9604bdbabe43c,39,39),(0x43b7f7683a42d6e98,39,43),(0x7e241ac2e345bed90,39,46),(0xd17873c3d4b5635e,39,50),(0xdd380c4563ce7fe,42,42),(0x2cbfa7f37738d8b03,42,51),(0x2e7bd143b65f0bbd12,44,46),(0x38d78a8e17952337d4,46,46),(0x5a356d1d9c4f3849,46,47),(0x1c8471aa65060341d4,52,52)]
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
theorem conclusion : AffineWireTree.Solves t8913 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8913

namespace W113Vega13.C00.N8917
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8917
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8917.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x581b7,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x24b6e,0x110101020001,[.raw 2 0x35ddffd 8 0x132020137020204]⟩,⟨2,0x1ad1d,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013002]⟩,⟨2,95351,0x110011000112,[.raw 2 0x35f5fd7 26 0x12e0203f42f042a0127039024281f501d50181e141e1203db13]⟩,⟨2,1083,0x1201100111000,[.raw 2 0x1f5f57f 6 0x13002012e02]⟩,⟨2,14018,0x1021011010011,[.raw 2 0x1f75df5 19 0x536052b0221021d02190218020d0a0f013302]⟩,⟨2,80093,0x1020010101100,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩,⟨2,0x226a4,0x120100111100,[.raw 2 0x37df55f 8 0x133020404012b02]⟩,⟨2,14262,0x120100101100,[.raw 2 0x37df75f 19 0x133020536052b0221021d02190218020d0a0f]⟩,⟨2,8220,0x110100201100,[.raw 2 0x35dff5f 22 0x13302012a01290128012701261421141a461901af11]⟩,⟨2,24886,0x1000100111102,[.raw 2 0x1fdf55f 10 0x12f0224020206013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8917.length) := [(19524,0,0),(37774,0,1),(36096,0,2),(37257,0,3),(38359,0,4),(37282,0,5),(36870,0,6),(37693,0,7),(37813,0,8),(37556,0,9),(37264,0,10),(36584,0,11),(37078,0,12),(19031,1,1),(37698,1,2),(38075,1,3),(38599,1,4),(37080,1,5),(37844,1,6),(36851,1,7),(37151,1,8),(37028,1,9),(37496,1,10),(37888,1,11),(38066,1,12),(0x10e051,1,53),(19561,2,2),(37938,2,3),(37566,2,4),(37858,2,5),(38367,2,6),(36884,2,7),(37051,2,8),(37277,2,9),(37853,2,10),(38659,2,11),(37863,2,12),(18953,3,3),(38483,3,4),(37513,3,5),(37932,3,6),(36759,3,7),(37100,3,8),(37117,3,9),(37633,3,10),(38035,3,11),(37720,3,12),(0xa4e83,3,25),(0x4575a8,3,36),(5220,3,50),(19839,4,4),(36412,4,5),(37982,4,6),(36396,4,7),(36796,4,8),(36646,4,9),(37306,4,10),(37960,4,11),(38633,4,12),(18783,5,5),(37589,5,6),(38258,5,7),(37800,5,8),(37938,5,9),(37595,5,10),(37591,5,11),(37889,5,12),(19018,6,6),(36970,6,7),(37180,6,8),(37197,6,9),(37674,6,10),(38186,6,11),(37807,6,12),(0x2051ae,6,36),(0x5e091,6,47),(0x71abb,6,48),(0x1dd4b7,6,50),(0x26e45e,6,55),(19244,7,7),(38237,7,8),(38221,7,9),(37584,7,10),(36834,7,11),(36593,7,12),(18994,8,8),(37999,8,9),(37556,8,10),(37078,8,11),(37150,8,12),(19003,9,9),(37585,9,10),(37159,9,11),(37100,9,12),(18820,10,10),(37756,10,11),(37659,10,12),(19220,11,11),(37931,11,12),(18609,12,12),(0x3a122,12,24),(84107,14,14),(12792,14,24),(0x21abd,14,36),(2483,14,39),(26185,14,48),(89210,16,24),(0x1d039,17,48),(0x7907f,17,51),(0x64472,17,55),(43844,19,24),(0x4529f,24,25),(0x44dc9,24,34),(10267,24,39),(27342,24,47),(0x360eb,24,48),(0xf0aac,24,51),(97067,24,55),(21755,25,39),(0xa680f,25,47),(0x1d894,25,53),(0x1916a,25,54),(0x66945,25,55),(39501,27,54),(0x22496,29,48),(75949,30,55),(2833,31,48),(0x33608,31,53),(0xa1c84,31,54),(0x790b1,31,55),(0x6a556,32,36),(0x98a21,32,47),(0x1f680,32,55),(0x6cfac,33,48),(10608,34,39),(0x73657,36,44),(0xcff46,36,46),(0x11c5fd,36,47),(0x1d5d4,36,49),(0x1bcf87,36,54),(0x2c8e0d,36,55),(2429,39,48),(66201,39,50),(21531,39,53),(63295,39,54),(0x8a759,43,48),(92369,43,49),(96319,44,44),(0x72781,44,49),(0x103e35,46,51),(0x597ef,47,47),(0x1432dc,47,50),(61617,47,51),(0x244510,47,53),(0x247c48,47,54),(0x1b770f,47,55),(0x12449f,48,52),(91569,49,50),(0x5bbce,49,54),(0xe1189,50,50),(0x1e5871,50,51),(0x81915,50,52),(0xb3797,51,53),(0x118b64,51,54),(0x29ed47,51,55),(0xf2583,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(65135,![0,1,2,-3,1,-1,-4,0,1,1,0,1,1]),(619,![12,-22,-24,-22,-40,12,-20,35,22,22,-1,-25,-20]),(875,![16,-8,6,14,-20,-30,6,18,1,2,-5,4,40]),(21148,![3,-1,3,2,-1,3,-3,3,-4,-4,-2,0,-2]),(1174,![40,11,-35,1,31,-15,-12,-5,0,-7,-8,-18,0])]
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
theorem conclusion : AffineWireTree.Solves t8917 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8917

namespace W113Vega13.C00.N8919
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8919
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8919.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x39f28,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x2c15b,0x110010001112,[.raw 2 0x35f7f57 29 0x138022d3705362d2f0f2b0127322406200c1d14191018061302114119]⟩,⟨2,88,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,60365,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013002]⟩,⟨2,0x1e3b5,0x120100111100,[.raw 2 0x37df55f 8 0x133020404012b02]⟩,⟨2,13754,0x1021010101110,[.raw 2 0x1f77757 10 0x1360209020106013202]⟩,⟨2,62471,0x1021010101100,[.raw 2 0x1f7775f 10 0x1360209040132020104]⟩,⟨2,0x206aa,0x1021011010011,[.raw 2 0x1f75df5 19 0x536052b0221021d02190218020d0a0f013302]⟩,⟨2,50839,0x110100201100,[.raw 2 0x35dff5f 22 0x13302012a01290128012701261421141a461901af11]⟩,⟨2,0x1cff0,0x120101010001,[.raw 2 0x37dddfd 10 0x1320201360209020106]⟩,⟨2,19184,0x1000100111102,[.raw 2 0x1fdf55f 10 0x12f0224020206013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8919.length) := [(1224,0,0),(2502,0,1),(2600,0,2),(2608,0,3),(2430,0,4),(2609,0,5),(2554,0,6),(2536,0,7),(2614,0,8),(2509,0,9),(2554,0,10),(2550,0,11),(2534,0,12),(1257,1,1),(2516,1,2),(2523,1,3),(2527,1,4),(2590,1,5),(2554,1,6),(2572,1,7),(2552,1,8),(2606,1,9),(2560,1,10),(2548,1,11),(2534,1,12),(0xe662b,1,14),(0x1b6d6,1,25),(0xdb2df,1,36),(28297,1,39),(44075,1,42),(0x2a4870,1,48),(0x1a7c18,1,55),(1158,2,2),(2455,2,3),(2453,2,4),(2730,2,5),(2536,2,6),(2672,2,7),(2496,2,8),(2615,2,9),(2545,2,10),(2375,2,11),(2366,2,12),(1345,3,3),(2824,3,4),(2645,3,5),(2602,3,6),(2405,3,7),(2451,3,8),(2346,3,9),(2509,3,10),(2543,3,11),(2359,3,12),(0x26ba40,3,36),(0x2adafb,3,53),(1231,4,4),(2877,4,5),(2550,4,6),(2527,4,7),(2494,4,8),(2290,4,9),(2572,4,10),(2419,4,11),(2232,4,12),(0x660bd,4,36),(0x260f9,4,48),(1164,5,5),(2570,5,6),(2359,5,7),(2507,5,8),(2417,5,9),(2527,5,10),(2725,5,11),(2663,5,12),(1279,6,6),(2561,6,7),(2529,6,8),(2497,6,9),(2561,6,10),(2569,6,11),(2527,6,12),(1280,7,7),(2606,7,8),(2701,7,9),(2563,7,10),(2665,7,11),(2756,7,12),(1260,8,8),(2584,8,9),(2556,8,10),(2505,8,11),(2537,8,12),(1379,9,9),(2617,9,10),(2592,9,11),(2728,9,12),(1261,10,10),(2552,10,11),(2611,10,12),(1213,11,11),(2431,11,12),(1226,12,12),(0x619dc,12,56),(58128,13,44),(0x38c33,13,47),(5012,13,56),(39872,14,14),(61098,14,29),(0x38ed1,16,24),(50033,17,29),(0x29a39,17,53),(20278,17,56),(12095,18,24),(54784,22,24),(0x51d1c,24,25),(77486,24,30),(34740,24,35),(9983,24,39),(3392,24,40),(0x7c20e,24,47),(25932,24,49),(0x4d6a6,24,51),(86392,24,53),(43168,24,54),(83691,25,25),(57617,25,29),(0x7c9d7,25,34),(25562,25,36),(29530,25,39),(0x3f2a2,25,44),(0x75ece,25,47),(0x1ff10,25,51),(93522,25,54),(0x71217,29,36),(8554,29,39),(0x6472e,29,47),(0x4d710,29,48),(0x2e71f,29,55),(0x31e9a,31,44),(0x92716,31,54),(0x1e48c,32,36),(0x2c509,32,48),(56645,33,44),(2290,33,53),(40819,36,36),(0x1ace7,36,44),(0xd4164,36,47),(0x3dd7d,36,53),(9983,39,49),(22766,39,53),(78959,39,54),(6658,39,56),(0x4e7c0,44,46),(24550,44,56),(0x596fb,46,47),(0x224476,47,53),(0x21ac84,47,54),(315,48,53),(0xbaa44,48,54),(25453,49,54),(62542,51,53),(0x96ab2,51,54),(0x116f43,52,53),(0x5552b,53,55),(0x76120,54,55),(0x64aab,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(28404,![0,1,3,1,1,4,-1,-3,-2,-3,-2,1,-2]),(39576,![2,4,0,3,-3,0,-2,3,-4,-1,0,-3,4]),(1839,![1,-1,-4,39,38,22,8,-27,-10,-40,-5,1,-29]),(748,![5,6,36,1,31,-40,0,-20,5,-6,-4,26,33]),(0x3280f,![2,-1,-4,-3,4,0,2,-2,0,2,-2,-2,2])]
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
theorem conclusion : AffineWireTree.Solves t8919 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8919

namespace W113Vega13.C00.N8920
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8920
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8920.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3a388,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x1eb5e,0x120101010001,[.raw 2 0x37dddfd 10 0x1320201360209020106]⟩,⟨2,0x1bd36,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020138020304]⟩,⟨2,0x1a2ac,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013802]⟩,⟨2,42341,0x110101000102,[.raw 2 0x35ddfdf 21 0x137020535052f052c0a24021e021d041a02190f11]⟩,⟨2,0x1b1e6,0x1021011010011,[.raw 2 0x1f75df5 19 0x536052b0221021d02190218020d0a0f013302]⟩,⟨2,42517,0x1021010101110,[.raw 2 0x1f77757 10 0x1360209020106013202]⟩,⟨2,13720,0x110110201110,[.raw 2 0x35d7f57 29 0x5350a330a2e052c0a240a22041e021d0418140114150138012f012e06]⟩,⟨2,0x1deb7,0x120100111100,[.raw 2 0x37df55f 8 0x133020404012b02]⟩,⟨2,54731,0x110100201100,[.raw 2 0x35dff5f 22 0x13302012a01290128012701261421141a461901af11]⟩,⟨2,1583,0x110100201110,[.raw 2 0x35dff57 31 0x1330201041e3705360535053205310a2f052e0f2d01261a19041802174119]⟩,⟨2,26064,0x1000100111102,[.raw 2 0x1fdf55f 10 0x12f0224020206013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8920.length) := [(6365,0,0),(12347,0,1),(11400,0,2),(12410,0,3),(12584,0,4),(12247,0,5),(12739,0,6),(11958,0,7),(12294,0,8),(12639,0,9),(12325,0,10),(12043,0,11),(12479,0,12),(6176,1,1),(12342,1,2),(12395,1,3),(12453,1,4),(12342,1,5),(12335,1,6),(12357,1,7),(12325,1,8),(12365,1,9),(12344,1,10),(12355,1,11),(12357,1,12),(0x74c8f,1,14),(0x3aad0,1,16),(0x22545,1,17),(0x7ea22,1,18),(0x261f6,1,22),(27447,1,39),(73802,1,42),(0x546b3,1,47),(0x16e6f3,1,53),(0x269f7,1,54),(0x37f4d,1,55),(6767,2,2),(11741,2,3),(12027,2,4),(12455,2,5),(12214,2,6),(12414,2,7),(13023,2,8),(12582,2,9),(12052,2,10),(12257,2,11),(13538,2,12),(6791,3,3),(12793,3,4),(12990,3,5),(13150,3,6),(11872,3,7),(12313,3,8),(11541,3,9),(12228,3,10),(12071,3,11),(11460,3,12),(20874,3,29),(0x2eec91,3,36),(0x20c433,3,53),(0x5940e,3,54),(5969,4,4),(12245,4,5),(12489,4,6),(12463,4,7),(12320,4,8),(12473,4,9),(12494,4,10),(11906,4,11),(12396,4,12),(0x12b814,4,47),(6549,5,5),(12257,5,6),(12568,5,7),(12268,5,8),(11806,5,9),(12339,5,10),(11936,5,11),(11634,5,12),(6114,6,6),(12570,6,7),(12043,6,8),(12028,6,9),(12494,6,10),(12418,6,11),(11723,6,12),(5976,7,7),(12737,7,8),(12543,7,9),(12104,7,10),(12089,7,11),(13074,7,12),(6141,8,8),(12184,8,9),(12484,8,10),(12926,8,11),(12052,8,12),(6354,9,9),(12573,9,10),(13191,9,11),(12456,9,12),(6148,10,10),(12202,10,11),(12621,10,12),(5820,11,11),(13852,11,12),(6133,12,12),(20577,13,14),(0x35d5c,14,44),(0x5a35c,14,46),(0x2c088,16,24),(0x22d4b,17,29),(0x27702,17,53),(28996,17,54),(0x1cfef,24,25),(0x5701a,24,34),(0x37a0e,24,36),(16652,24,39),(455,24,42),(38565,24,44),(0x5a590,24,46),(0x4e4aa,24,47),(0x267f4,24,49),(0x58ee7,24,51),(2062,24,52),(0x40e3c,25,44),(0x49b39,25,47),(66223,25,48),(8448,25,51),(58914,29,33),(0x733dd,29,36),(83994,29,44),(0x70932,29,48),(0x41bee,29,55),(0x1c79d,30,53),(5475,30,54),(0x5db6d,31,53),(0xb92dd,31,54),(0x460fa,32,36),(0x2503c,32,47),(32606,32,51),(79912,33,34),(40794,33,36),(0x95143,34,44),(0xc4eed,36,44),(0x91e28,36,47),(43336,39,54),(0x60cfc,44,46),(0x97954,44,49),(0x1cd85,46,47),(0x52b91,46,48),(0x107a6c,46,51),(0x2883f3,47,53),(0x19a910,47,54),(0x144aad,47,56),(40607,48,49),(0xebab7,48,54),(0x2c6a0,48,56),(0x941b1,51,53),(0xb86c9,51,54),(0x8c9f5,52,53),(50951,53,54),(0x6105d,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1109,![4,0,-29,12,2,40,5,-2,-10,-15,0,-26,-39]),(1543,![15,0,4,40,33,-14,-10,-29,2,-29,3,15,-2]),(186,![40,0,-38,3,-6,-29,-5,5,-17,21,13,-2,0]),(1189,![16,0,30,16,-17,-2,-20,40,-24,-21,-1,-5,-6]),(1003,![6,0,-15,40,10,5,14,-10,-2,-18,-2,-9,-17]),(361,![21,0,18,3,2,-12,-21,30,-26,-15,14,37,-40]),(564,![37,0,-22,30,-40,-35,-23,27,-12,27,15,-36,21])]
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
theorem conclusion : AffineWireTree.Solves t8920 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8920

namespace W113Vega13.C00.N8922
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8922
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8922.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x18b97,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020c04013102]⟩,⟨2,0x23e6c,0x120100111100,[.raw 2 0x37df55f 8 0x133020404012b02]⟩,⟨2,92193,0x1001210111000,[.raw 2 0x1f7757f 10 0x1370130012b06013402]⟩,⟨2,70094,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020133020404]⟩,⟨2,0x189d6,0x10110201100,[.raw 2 0x3dd7f5f 14 0x1370133012b0601360223020c06]⟩,⟨2,0x2b418,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,2932,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013302]⟩,⟨2,0x23126,0x1021011010011,[.raw 2 0x1f75df5 8 0x12b020404013302]⟩,⟨2,21326,0x111021000011,[.raw 2 0x357dff5 8 0x131020137020c04]⟩,⟨2,0x1c469,0x110021000111,[.raw 2 0x35fdfd5 10 0x12e0201370130012b06]⟩,⟨2,27663,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8922.length) := [(15005,0,0),(29626,0,1),(29667,0,2),(29819,0,3),(29222,0,4),(29811,0,5),(29659,0,6),(30064,0,7),(29279,0,8),(29296,0,9),(29140,0,10),(30021,0,11),(29617,0,12),(14842,1,1),(29656,1,2),(29564,1,3),(0x15cd42,1,4),(29546,1,5),(29628,1,6),(29633,1,7),(29645,1,8),(29641,1,9),(29632,1,10),(29685,1,11),(29688,1,12),(0x2514e,1,15),(0x1744ca,1,17),(0x34fc6,1,19),(0xec647,1,25),(0x2aee9,1,26),(0x37531,1,33),(0x3fa12c,1,36),(0xa6ff8,1,46),(0xf7d38,1,50),(0x42599,1,53),(0x12998c,1,55),(14894,2,2),(29444,2,3),(29578,2,4),(29593,2,5),(29441,2,6),(29627,2,7),(29665,2,8),(29720,2,9),(29539,2,10),(29724,2,11),(29831,2,12),(0x8273b,2,36),(15178,3,3),(29678,3,4),(29533,3,5),(29983,3,6),(29999,3,7),(29118,3,8),(29081,3,9),(29263,3,10),(30148,3,11),(29611,3,12),(0x21f84c,3,35),(15029,4,4),(29375,4,5),(29585,4,6),(29252,4,7),(29871,4,8),(29767,4,9),(30029,4,10),(29404,4,11),(29786,4,12),(0x3e271,4,36),(0x147375,4,47),(14924,5,5),(29644,5,6),(29737,5,7),(29563,5,8),(29654,5,9),(29507,5,10),(29507,5,11),(29412,5,12),(14973,6,6),(29757,6,7),(29387,6,8),(29429,6,9),(29586,6,10),(29707,6,11),(29404,6,12),(15097,7,7),(29113,7,8),(29249,7,9),(29015,7,10),(30201,7,11),(29697,7,12),(15054,8,8),(30106,8,9),(30146,8,10),(29040,8,11),(29622,8,12),(15061,9,9),(30045,9,10),(29082,9,11),(29649,9,12),(15178,10,10),(28940,10,11),(29463,10,12),(15291,11,11),(29977,11,12),(15060,12,12),(0x38709,12,24),(0x12eb24,12,47),(0x8e9c0,12,51),(0x102811,12,53),(0xc0bab,12,54),(0x380ba,13,47),(29245,14,14),(13080,14,39),(6010,14,44),(0x40b48,15,47),(0x5b58a,16,44),(59657,16,46),(15465,16,47),(26317,17,25),(0x29571,17,29),(0x227d7,23,47),(0x367fa,24,24),(0x3637c,24,25),(0xb3db8,24,36),(11854,24,39),(0x28a5c,24,44),(0x1b92d,24,48),(0x3711c,25,44),(0xcfd64,25,47),(0x4f652,25,51),(0x2c21e,25,54),(0x35040,25,55),(74699,26,47),(3565,29,32),(668,29,39),(17383,32,32),(0xda9c2,32,36),(0x6f4fc,32,47),(0x21109,32,51),(0x1f296,32,55),(0x680e4,33,36),(0x53340,33,47),(0x39a9c,33,51),(7344,34,39),(0x1ff95,35,39),(0x6135c,35,54),(0x1de52e,35,55),(0x12673a,36,44),(0xb32d5,36,51),(0x5f68b,36,53),(0x6d082,36,55),(11364,38,47),(23958,39,44),(21029,39,46),(17353,39,53),(24529,42,44),(0x5b4f6,43,54),(0x849c1,43,55),(0xd4b8c,44,44),(0x68166,44,47),(0xbc35c,44,55),(0xd6235,46,53),(0x13c284,47,53),(0x10b788,48,55),(0x3749d,51,53),(0x254896,51,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(863,![20,0,22,-40,-25,15,-28,6,8,13,-19,3,10]),(360,![24,0,0,29,-18,3,10,33,-32,-29,-36,40,5]),(759,![10,-7,-14,-1,-25,27,16,6,-5,-1,1,-26,-40])]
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
theorem conclusion : AffineWireTree.Solves t8922 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8922

namespace W113Vega13.C00.N8925
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8925
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8925.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x3f262,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x33413,0x120100111100,[.raw 2 0x37df55f 8 0x133020404012b02]⟩,⟨2,30466,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020133020404]⟩,⟨2,0x327f6,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,44192,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013302]⟩,⟨2,0x3c6bf,0x1021011010011,[.raw 2 0x1f75df5 21 0x5390a2b0221022002190218020d0a010f11013302]⟩,⟨2,2419,0x110100201100,[.raw 2 0x35dff5f 22 0x13302012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8925.length) := [(8652,0,0),(13216,0,1),(14676,0,2),(15160,0,3),(16958,0,4),(13631,0,5),(14242,0,6),(12825,0,7),(14369,0,8),(14324,0,9),(15299,0,10),(14712,0,11),(14923,0,12),(8223,1,1),(14157,1,2),(14669,1,3),(14463,1,4),(15452,1,5),(16895,1,6),(16479,1,7),(15560,1,8),(15531,1,9),(14037,1,10),(14919,1,11),(15434,1,12),(0x34ad6,1,14),(0x1a99dd,1,17),(0x4c9b4,1,25),(0x8fda7,1,46),(0x517c00,1,47),(0x7d0c7,1,53),(0x13b113,1,55),(8170,2,2),(14048,2,3),(15157,2,4),(14855,2,5),(14130,2,6),(14171,2,7),(15599,2,8),(15522,2,9),(15767,2,10),(14808,2,11),(14323,2,12),(0x6e542,2,25),(8274,3,3),(14473,3,4),(14893,3,5),(14616,3,6),(15509,3,7),(13975,3,8),(14016,3,9),(15307,3,10),(16174,3,11),(15231,3,12),(8228,4,4),(14784,4,5),(13752,4,6),(14236,4,7),(14377,4,8),(14270,4,9),(14745,4,10),(14488,4,11),(14344,4,12),(0x1423b6,4,47),(7737,5,5),(15471,5,6),(16140,5,7),(15126,5,8),(15107,5,9),(14710,5,10),(15549,5,11),(14780,5,12),(8345,6,6),(16357,6,7),(15525,6,8),(15496,6,9),(13821,6,10),(14130,6,11),(15735,6,12),(8585,7,7),(14754,7,8),(14979,7,9),(14044,7,10),(15891,7,11),(14998,7,12),(7937,8,8),(15844,8,9),(14875,8,10),(14141,8,11),(15133,8,12),(7927,9,9),(14940,9,10),(14264,9,11),(15092,9,12),(7912,10,10),(15043,10,11),(14834,10,12),(7890,11,11),(14781,11,12),(7874,12,12),(43813,13,54),(0x3abad,14,54),(0x38dff,14,57),(71763,17,36),(0x3a360,17,54),(0x53709,17,57),(0x31006,24,25),(28703,24,29),(0x90174,24,36),(5665,24,39),(6945,24,41),(12718,24,42),(69143,24,49),(0xa5aeb,24,51),(0x49092,24,53),(0x508d9,24,54),(0x56433,24,55),(36004,24,57),(1153,25,39),(0x56325,25,44),(3509,25,47),(0x1dbad,25,51),(52794,25,53),(0x66d19,25,54),(0x28318,25,55),(0x7bdc7,29,36),(83327,29,46),(0x409fd,32,36),(0x395ca,32,47),(0x612ab,32,48),(19004,32,51),(0x34374,32,54),(68012,33,36),(46945,33,48),(0x340a4,35,51),(0x1c0905,36,44),(0x151378,36,47),(0x505e0,36,48),(0x190229,36,51),(0x116f03,36,53),(0x7bbfd,36,55),(0x7b145,36,57),(49,39,39),(32387,39,44),(24554,39,46),(15425,39,49),(17013,39,53),(0xe9829,43,44),(0x7ca21,44,46),(0xc6185,44,53),(0x104b92,46,48),(0xa274f,46,51),(0xeb275,46,55),(0x5ee8b,47,47),(0x1b6cd3,47,53),(0x1d63f2,47,56),(0x127cec,47,57),(0x9f7d2,48,56),(0xc1346,50,54),(0x3aae0,51,56),(46890,52,57),(0x169f08,54,55),(0x22f73,54,56),(0x6b035,54,57),(0xf9920,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(34183,![2,0,1,-1,-4,-1,-2,3,1,1,-2,2,1]),(380,![20,-10,-31,40,2,-6,1,6,-26,-26,-3,21,11]),(111,![17,17,-28,-3,-22,-27,40,-24,15,15,-3,-29,40]),(0x1d3b7,![0,2,3,-2,-2,-4,-2,1,2,2,0,2,4]),(844,![24,14,1,4,-29,15,-40,34,-12,-12,-1,-10,-7]),(526,![30,-40,20,5,9,-19,-39,-40,-5,-5,29,1,-6]),(603,![11,6,-6,17,40,4,-16,-22,-13,-25,-3,8,13]),(914,![10,-6,13,-27,21,-13,25,-40,23,16,-5,-23,6]),(981,![23,26,13,-2,-5,-40,-26,18,14,3,0,-6,25]),(181,![1,40,24,10,-25,31,1,-21,-11,0,-15,-17,7])]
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
theorem conclusion : AffineWireTree.Solves t8925 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8925

namespace W113Vega13.C00.N8926
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8926
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8926.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3feeb,0x120100111100,[.raw 2 0x37df55f 8 0x133020404012b02]⟩,⟨2,0x3d53b,0x110101010002,[.raw 2 0x35dddff 23 0x132020a3905340a2f0a2e0a2c0a2202190618020e0f13]⟩,⟨2,27706,0x1001010101112,[.raw 2 0x1f77757 23 0xa3905340a2f0a2e0a2c0a2202190618020e0f13013202]⟩,⟨2,54131,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020133020404]⟩,⟨2,17043,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013302]⟩,⟨2,0x1b526,0x1021011010011,[.raw 2 0x1f75df5 8 0x12b020404013302]⟩,⟨2,0x2ab22,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,11259,0x110011000112,[.raw 2 0x35f5fd7 33 0x12e0205360534053301872f052c012a6e24081f141d161802170a140a12018c1b]⟩,⟨2,90006,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8926.length) := [(19543,0,0),(39414,0,1),(39244,0,2),(39351,0,3),(39172,0,4),(39077,0,5),(39814,0,6),(39247,0,7),(39801,0,8),(39635,0,9),(39413,0,10),(39177,0,11),(39593,0,12),(19678,1,1),(39409,1,2),(39350,1,3),(39419,1,4),(39386,1,5),(39282,1,6),(39366,1,7),(39312,1,8),(39296,1,9),(39393,1,10),(39457,1,11),(39332,1,12),(72450,1,14),(0xe9e39,1,47),(0x488b7,1,49),(0xc933a,1,50),(0xcc79a,1,55),(0x6f4bf,1,56),(0x146083,1,57),(19698,2,2),(39387,2,3),(39311,2,4),(39170,2,5),(39632,2,6),(39288,2,7),(39585,2,8),(39511,2,9),(39326,2,10),(39344,2,11),(39616,2,12),(19703,3,3),(39412,3,4),(39337,3,5),(39411,3,6),(39365,3,7),(39420,3,8),(39384,3,9),(39333,3,10),(39331,3,11),(39447,3,12),(19630,4,4),(39189,4,5),(39638,4,6),(39285,4,7),(39666,4,8),(39524,4,9),(39354,4,10),(39256,4,11),(39561,4,12),(0x34f179,4,36),(0x4fbdcf,4,47),(0x1ff22d,4,53),(0x4b1a56,4,57),(19657,5,5),(39845,5,6),(39352,5,7),(39748,5,8),(39656,5,9),(39421,5,10),(39039,5,11),(39328,5,12),(19267,6,6),(39617,6,7),(38676,6,8),(38908,6,9),(39365,6,10),(39753,6,11),(39051,6,12),(19678,7,7),(39499,7,8),(39469,7,9),(39399,7,10),(39279,7,11),(39346,7,12),(19385,8,8),(38978,8,9),(39334,8,10),(39694,8,11),(39093,8,12),(19552,9,9),(39366,9,10),(39538,9,11),(39117,9,12),(19714,10,10),(39368,10,11),(39267,10,12),(19685,11,11),(39689,11,12),(19789,12,12),(0x56c2b,12,54),(0x25666,13,24),(0x34616,13,36),(0x80419,13,54),(0x52fb8,13,55),(0x4814a,14,44),(0x22395,16,24),(3334,16,44),(0x2a2fd,16,46),(65906,24,25),(0x1adae,24,29),(90109,24,33),(0x846da,24,35),(0x22382,24,36),(24029,24,41),(0x3346e,24,48),(92143,24,53),(0x19cd0,24,55),(0x1f3c1,24,56),(0x1a378,24,57),(31476,25,33),(0x38323,25,44),(63633,25,56),(10010,26,53),(0xaff13,29,36),(0x65bda,29,50),(0x20e3c,29,55),(0x1b12b,29,56),(23028,29,57),(0x72171,32,36),(50717,32,47),(0x45059,32,49),(0x21c79,32,51),(39427,32,53),(0x2fbac,32,54),(65092,32,57),(0x5d163,33,36),(0x2c17e,33,53),(0x136310,35,47),(0x117120,35,51),(0x4a040,35,56),(0x18e37e,35,57),(0x1d15b4,36,44),(0xb5cd7,36,50),(0x1e6464,36,51),(0x11d2fb,36,53),(0x3d24f,36,55),(39592,39,44),(12389,39,46),(0xbae78,43,46),(0x1897a,43,54),(0x3af5e,44,44),(0xfe24e,44,46),(0xe57ef,44,47),(0x3e4eb,44,51),(0xab8a5,44,53),(69430,46,46),(0xc5a4f,46,53),(0x34e62,47,53),(0x16e479,47,56),(0x1b0bc,51,51),(0xdc18b,51,56),(25207,53,56),(0x5ee87,54,55),(0x5bf26,55,55),(0x46d10,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(62499,![1,0,2,0,1,-3,0,-1,0,-1,-1,2,4]),(64,![5,3,17,4,9,-26,-4,-10,-1,-7,-11,23,40]),(958,![23,-4,11,3,15,21,-40,8,-34,-21,-2,17,-14]),(71195,![0,1,4,-4,1,-1,0,0,-1,4,-1,1,-2]),(61269,![0,1,1,1,-4,-2,-1,4,-3,2,3,-1,2])]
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
theorem conclusion : AffineWireTree.Solves t8926 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8926

namespace W113Vega13.C00.N8927
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8927
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8927.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x328e6,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b020a380535052c0a22082002180a04140f]⟩,⟨2,34570,0x1001010210011,[.raw 2 0x1f77df5 21 0xa380535052c0a22081902180a04140f0133020604]⟩,⟨2,4253,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013302]⟩,⟨2,0x2be18,0x1021011010011,[.raw 2 0x1f75df5 8 0x12b020404013302]⟩,⟨2,5721,0x110011000112,[.raw 2 0x35f5fd7 21 0x12e0205380f2f0a24021d02180217021402121411]⟩,⟨2,0x1c0ed,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x45f9c,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x1d2e2,0x120100111100,[.raw 2 0x37df55f 19 0xa380535052c0a22082002180a04140f012b02]⟩,⟨2,13266,0x110100201100,[.raw 2 0x35dff5f 22 0x13302012a01290128012701261421141a461901af11]⟩,⟨2,620,0x1001000111102,[.raw 2 0x1f7f55f 10 0x12f0202040131022404]⟩,⟨2,33690,0x1000100111102,[.raw 2 0x1fdf55f 10 0x12f0224020206013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8927.length) := [(1354,0,0),(2882,0,1),(2066,0,2),(2659,0,3),(2301,0,4),(1936,0,5),(2248,0,6),(2242,0,7),(2782,0,8),(2541,0,9),(2289,0,10),(2285,0,11),(2999,0,12),(2223,1,1),(2567,1,2),(2896,1,3),(1923,1,4),(2376,1,5),(1859,1,6),(3050,1,7),(1637,1,8),(2245,1,9),(2223,1,10),(1464,1,11),(3717,1,12),(0x100697,1,17),(0x417f5,1,31),(18715,1,39),(0x83121,1,46),(0x1625ed,1,47),(0x1104eb,1,55),(0x1dbe1c,1,56),(1928,2,2),(1003,2,3),(2702,2,4),(2237,2,5),(2810,2,6),(2889,2,7),(1522,2,8),(2473,2,9),(2583,2,10),(2258,2,11),(3168,2,12),(2009,3,3),(1374,3,4),(2611,3,5),(1983,3,6),(2319,3,7),(3301,3,8),(2513,3,9),(2225,3,10),(2088,3,11),(2058,3,12),(65823,3,25),(0x9a196,3,53),(1399,4,4),(931,4,5),(3193,4,6),(1851,4,7),(3397,4,8),(3104,4,9),(2598,4,10),(2469,4,11),(3551,4,12),(0x112ed9,4,47),(1757,5,5),(2336,5,6),(3384,5,7),(1976,5,8),(2549,5,9),(2481,5,10),(2282,5,11),(1338,5,12),(1428,6,6),(2106,6,7),(2244,6,8),(2351,6,9),(2641,6,10),(2495,6,11),(2267,6,12),(78256,6,29),(0x2f491,6,44),(0x946a1,6,56),(1670,7,7),(1187,7,8),(2136,7,9),(2411,7,10),(2160,7,11),(2098,7,12),(1781,8,8),(2184,8,9),(2271,8,10),(2920,8,11),(2056,8,12),(1061,9,9),(2400,9,10),(2539,9,11),(2262,9,12),(1263,10,10),(2366,10,11),(2263,10,12),(1520,11,11),(1874,11,12),(2247,12,12),(0xad533,12,25),(0x329ac7,12,44),(0xb2328,12,54),(306,13,24),(0x38009,13,47),(0x3dff7,13,54),(55400,13,56),(51411,14,24),(0x26e0a,17,29),(27269,19,24),(0x25c07,20,46),(0x19a63,24,25),(0x90f91,24,36),(26291,24,39),(414,24,41),(0x4ddd5,24,43),(0x56891,24,48),(62520,24,53),(0x3b37f,24,54),(34059,24,55),(0x102f48,24,56),(0x57600,25,44),(60534,25,46),(0x28a5a,25,47),(0x5f04b,25,53),(0x6235f,29,36),(0x4fd29,29,46),(45941,31,53),(0x8ea50,32,36),(58784,32,50),(0x19452,32,54),(56579,33,47),(15056,33,50),(0x50cd9,35,36),(0x5698e,35,53),(0x2bd39,36,46),(0xa1a8a,36,47),(0x23d688,36,51),(0x14829b,36,53),(64361,36,54),(0x1bd39a,36,56),(59228,39,46),(0xf16a3,43,43),(0x605ee,43,44),(0x14fd4b,43,54),(0xed8fe,43,56),(0x75e28,44,46),(0xbc21a,44,53),(42541,44,54),(0x42897,45,53),(0xd8585,46,48),(21961,46,51),(0xa0722,46,53),(0x2d5f17,46,56),(0x754cb,47,53),(0x2291f,50,50),(0x4e352,50,54),(0x3bc28,53,53),(0x9711a,54,55),(36914,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1541,![8,5,21,-37,5,-33,-12,0,7,7,-12,18,40]),(0x1edfe,![0,1,0,-3,3,2,4,-3,1,1,-3,-1,-2]),(178,![4,7,22,-20,38,-31,17,-17,0,2,6,-11,40]),(97324,![1,0,0,2,4,2,-1,-1,-2,-3,0,0,-2]),(217,![9,1,3,20,40,21,-9,-13,-24,-26,0,1,-16]),(123,![20,34,-29,40,-5,-13,-18,-11,19,-3,-9,-13,23]),(668,![1,-40,-22,7,18,-16,7,-31,39,5,0,21,-17])]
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
theorem conclusion : AffineWireTree.Solves t8927 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8927

namespace W113Vega13.C00.N8929
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8929
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8929.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2a7a4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013102]⟩,⟨2,0x1af97,0x211011000011,[.raw 2 0x3d75ff5 6 0x13102013602]⟩,⟨2,0x2e806,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,78638,0x1021011010011,[.raw 2 0x1f75df5 17 0x535052c022002190218040d0a0d013302]⟩,⟨2,0x20492,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0x26acd,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,8402,0x120100101100,[.raw 2 0x37df75f 17 0x133020535052c022002190218040d0a0d]⟩,⟨2,0x1dc43,0x110100201100,[.raw 2 0x35dff5f 22 0x13302012a01290128012701261421141a461901af11]⟩,⟨2,11477,0x120100111100,[.raw 2 0x37df55f 8 0x133020404012b02]⟩,⟨2,13960,0x110011000112,[.raw 2 0x35f5fd7 33 0x12e0219351e3301b42f1e2c012a6e240a1f1e1d2a180a170c130a12081001d21b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8929.length) := [(7308,0,0),(14901,0,1),(14311,0,2),(15453,0,3),(15389,0,4),(15476,0,5),(15152,0,6),(14558,0,7),(15263,0,8),(14755,0,9),(15183,0,10),(14995,0,11),(14783,0,12),(7515,1,1),(15083,1,2),(0x7c6a3,1,3),(14932,1,4),(15071,1,5),(15036,1,6),(14948,1,7),(15055,1,8),(15072,1,9),(14845,1,10),(14796,1,11),(14974,1,12),(0xb2e5d,1,17),(0xab611,1,25),(28507,1,38),(7284,1,39),(59022,1,43),(0x1256d3,1,44),(0x40829,1,45),(0x23f9ca,1,46),(0x88ad1,1,47),(0x26debc,1,54),(7283,2,2),(15468,2,3),(14112,2,4),(16204,2,5),(15525,2,6),(15949,2,7),(14091,2,8),(15719,2,9),(15233,2,10),(13371,2,11),(14704,2,12),(7161,3,3),(14564,3,4),(13868,3,5),(14831,3,6),(15271,3,7),(15001,3,8),(14903,3,9),(15177,3,10),(15943,3,11),(14984,3,12),(0x8297e,3,25),(0x41fa48,3,35),(0x1d26d3,3,44),(0x127266,3,47),(0x19f238,3,50),(7351,4,4),(14273,4,5),(15839,4,6),(15340,4,7),(14532,4,8),(16011,4,9),(15356,4,10),(14506,4,11),(14915,4,12),(0x3090a4,4,36),(0x112d35,4,44),(7091,5,5),(14860,5,6),(15891,5,7),(14719,5,8),(15775,5,9),(14248,5,10),(14604,5,11),(15138,5,12),(7269,6,6),(14450,6,7),(15574,6,8),(15398,6,9),(13753,6,10),(14575,6,11),(15581,6,12),(0x68976,6,29),(6994,7,7),(15574,7,8),(12962,7,9),(15004,7,10),(15904,7,11),(14589,7,12),(0x5b776,7,44),(7035,8,8),(16115,8,9),(15327,8,10),(13999,8,11),(15321,8,12),(6643,9,9),(14651,9,10),(15257,9,11),(14433,9,12),(7405,10,10),(16330,10,11),(15563,10,12),(7830,11,11),(15337,11,12),(7033,12,12),(0x3dbd5,13,47),(0x6d859,13,53),(0x223a7,16,24),(0x274f6,19,24),(5015,24,25),(0x65d29,24,35),(0x94716,24,36),(8587,24,39),(63140,24,43),(0x29107,24,44),(0x67f62,24,47),(0x8300d,24,49),(0x59090,24,51),(0x7c951,24,53),(62678,25,25),(33197,25,29),(17648,25,32),(4208,25,39),(0x793d4,25,47),(0x2f26e,27,46),(96032,29,29),(0x8bb77,29,46),(0x389a4,29,53),(0x254af,30,44),(7787,31,46),(0x6cf3d,32,36),(0x57801,32,47),(76428,32,54),(13133,33,39),(0x2660a,33,48),(67442,33,51),(0xfe05b,35,36),(0x9a228,35,44),(0x49f05,35,54),(0x502e4,36,36),(0x17d915,36,44),(0x9118d,36,46),(0x126875,36,47),(0x1fd201,36,51),(0x10b50c,36,53),(12707,39,46),(25934,39,53),(0x1330c8,44,46),(94016,46,48),(0x200c5,46,49),(0xfe103,46,51),(0xb5e09,46,53),(0x2c70e,51,54),(0x5795b,53,53),(98844,53,54),(0x9584c,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16804,![2,0,2,-1,-2,-1,-3,2,3,2,-4,2,-3]),(16187,![0,0,4,-2,0,-3,2,-3,0,3,-1,1,4]),(19808,![1,0,-3,2,2,-1,4,-1,2,1,-2,0,-2]),(16,![14,0,-22,-12,-34,-25,18,40,-36,37,23,-14,2]),(19553,![2,0,4,-3,0,-4,-2,1,1,1,-3,2,2]),(623,![22,0,37,-30,4,-40,-23,7,10,10,-28,20,19]),(1368,![17,3,9,6,13,13,-10,-29,-28,-35,1,-8,40]),(878,![18,0,-35,-4,38,-25,24,-40,20,19,-5,-5,4]),(1258,![8,-6,-26,13,-2,-22,-16,10,-10,-10,29,40,5]),(1658,![1,-2,-23,21,8,2,-25,28,-18,40,-15,-25,30])]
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
theorem conclusion : AffineWireTree.Solves t8929 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8929

namespace W113Vega13.C00.N8930
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8930
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8930.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,20941,0x21011000011,[.raw 2 0x3f75ff5 10 0x136020133020c020406]⟩,⟨2,0x42350,0x12011000011,[.raw 2 0x3df5ff5 8 0x136020130020204]⟩,⟨2,0x2615b,0x1120100111100,[.raw 2 0x17df55f 10 0x133020c020406013602]⟩,⟨2,2618,0x1102100111100,[.raw 2 0x17df55f 8 0x130020204013602]⟩,⟨2,0x2a100,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013402]⟩,⟨2,0x23a6a,0x110101000112,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,19486,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013302]⟩,⟨2,30424,0x120100111100,[.raw 2 0x37df55f 8 0x133020404012b02]⟩,⟨2,60383,0x1021011010011,[.raw 2 0x1f75df5 17 0x535052c022002190218040d0a0d013302]⟩,⟨2,82969,0x110100201100,[.raw 2 0x35dff5f 22 0x13302012a01290128012701261421141a461901af11]⟩,⟨2,37687,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8930.length) := [(18204,0,0),(39281,0,1),(38157,0,2),(38208,0,3),(38304,0,4),(40898,0,5),(40624,0,6),(39455,0,7),(41431,0,8),(41463,0,9),(38815,0,10),(37705,0,11),(37310,0,12),(19655,1,1),(39318,1,2),(0xc8e13,1,3),(39286,1,4),(39282,1,5),(39306,1,6),(39293,1,7),(39299,1,8),(39285,1,9),(39326,1,10),(39321,1,11),(0x24d3a1,1,12),(0x1965f,1,14),(0x599ae,1,15),(0xb663f,1,17),(0x1f6a9,1,23),(0xa4155,1,25),(0x3b690,1,26),(0x5db00,1,33),(0x11fe96,1,35),(20222,1,38),(0x353d1,1,46),(0x199de,1,47),(20140,2,2),(38330,2,3),(39012,2,4),(39557,2,5),(40305,2,6),(38940,2,7),(40629,2,8),(40556,2,9),(38133,2,10),(38651,2,11),(39081,2,12),(0x2dc68,2,36),(19681,3,3),(38598,3,4),(40525,3,5),(39361,3,6),(39619,3,7),(39370,3,8),(39344,3,9),(40081,3,10),(38209,3,11),(38432,3,12),(36027,3,32),(0x2c24a8,3,35),(0x2436ec,3,47),(0x757d2,3,51),(19523,4,4),(39474,4,5),(40164,4,6),(38913,4,7),(40315,4,8),(40333,4,9),(39084,4,10),(38698,4,11),(38806,4,12),(0x2a02cb,4,36),(8017,4,39),(20093,5,5),(37821,5,6),(39036,5,7),(36386,5,8),(36376,5,9),(41057,5,10),(39177,5,11),(40075,5,12),(20312,6,6),(37638,6,7),(38636,6,8),(38619,6,9),(39151,6,10),(39899,6,11),(41253,6,12),(20583,7,7),(39565,7,8),(39546,7,9),(39278,7,10),(39746,7,11),(38677,7,12),(19772,8,8),(39480,8,9),(38249,8,10),(41450,8,11),(40868,8,12),(19729,9,9),(38254,9,10),(41427,9,11),(40853,9,12),(20182,10,10),(38750,10,11),(38643,10,12),(19413,11,11),(37959,11,12),(19336,12,12),(0xd85a4,12,36),(10454,13,44),(0x7b34d,13,47),(0x4aa4c,13,53),(72269,14,36),(58950,15,36),(0x41c27,16,24),(84116,16,44),(0x9b150,16,46),(75476,17,29),(78264,19,24),(0x90679,20,36),(92072,24,25),(4848,24,39),(0x40161,24,46),(0xbf0b5,24,47),(0x27663,24,49),(0x76558,24,51),(0x2e1fa,24,52),(0x38e1f,25,44),(0xa0b45,25,47),(0x42c2d,25,48),(53993,25,51),(17296,29,29),(54011,29,33),(0x4758b,29,36),(0x7bcc6,29,46),(99462,29,54),(4829,32,33),(0xfcf3f,32,36),(94206,32,44),(0x8425e,32,47),(0x41de9,32,48),(14869,33,39),(0x2378a,33,48),(0x25099,33,50),(9034,33,54),(0x62b87,34,46),(95164,36,44),(0x261fa8,36,47),(0xb0f96,36,51),(0x12c80a,36,53),(7636,39,47),(0x71c41,44,44),(0x7d4a2,44,46),(0x24666,46,48),(0x8366f,46,51),(0x988f3,46,53),(0xc3c96,51,54),(0x9f930,53,54),(0xb4d80,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(26146,![3,0,3,-2,-2,-1,-4,1,2,2,-4,2,-2]),(228,![3,0,15,-8,8,-32,40,-21,17,17,-18,1,30]),(730,![40,0,5,26,25,-15,-14,-4,-31,-31,-2,37,26]),(0x20ae4,![1,0,0,-2,-2,-3,1,1,-1,-1,4,1,-2]),(13130,![0,0,1,-2,0,-4,-1,2,4,4,-3,2,0]),(723,![4,0,13,-18,2,-40,-14,24,40,40,-31,24,-5]),(1608,![2,0,-38,25,-8,-3,-25,40,-3,-3,17,8,-8]),(293,![11,0,-40,6,28,-17,25,-33,4,4,7,37,-4]),(16,![40,0,23,3,5,-35,-20,-1,-23,-23,12,12,29])]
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
theorem conclusion : AffineWireTree.Solves t8930 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8930

namespace W113Vega13.C00.N8934
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8934
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8934.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x4910e5d0728ba2ea,0x1001020111000,[.raw 2 0x1f7f57f 21 0x135023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x51b0e616c4e6906,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0xeb0bbe6ef787aac,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013102]⟩,⟨2,0x14fce77c1c307fa,0x211011000011,[.raw 2 0x3d75ff5 6 0x13102013302]⟩,⟨2,0x1a1551e73ca54426,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8934.length) := [(0x7d586332cb1ca020,1,13),(0x23d7a3177bdd2ae4,1,16),(0x15a9eb11ce0788e0,1,20),(0x3eb3d03fb8ee67d0,1,32),(0x817ce3a4d495104,1,33),(0x13af69b202a6ac3a,1,44),(0x188cadcbbfa30e98,2,39),(0x81abac2f47aaa500,4,43),(0xc6afcca298c6394,12,53),(0x74f69452b6787d6,13,43),(0x881c5a0671cf0a0,13,50),(0xb3a566f0a203298,13,51),(0x19223855329ea3a4,13,53),(0x40b6db7de4fd5338,14,47),(0x451327f221bd37f4,15,47),(0xe215c0ebebe5c50,16,36),(0x21e085ce83123eda,16,47),(0x1a1d9caf6b440ebe,16,53),(0x9d1f8db750a1390,17,29),(0x1f5f71d2db4f66ce,17,50),(0x36716b7ddc4641d8,18,36),(0x23c9050f9c2c32b8,19,50),(0x62209b616042b00,20,25),(0x3b9dc7712cfac1c8,20,35),(0x75dbb688e960eee,20,50),(0x364c1e0a85e24e80,20,53),(0xc3c1e9aa5c22c38,21,47),(0x291aace20e5948be,21,50),(0xcd660ee64ad783cc,22,36),(0xbef82edd4abee3e,23,50),(0xcb0de7235b6fb78,24,29),(0x2f88e321e699acfc,24,34),(0x502fc72253666e,24,42),(0xbf3fc320a45b4dc,24,47),(0x23e3d485310a791c,24,51),(0x1215eb4d94bac33c,25,29),(0xf2f8f435e8a18ac,25,32),(0x10deb2937884d5fc,25,34),(0xc34cd3a37ad9fc4,25,35),(0x9d525b6a8d8aded0,25,47),(0xf551847370a6b80,25,51),(0x46d6ec87de915a8,27,29),(0x5b1edbac11c7f66,27,42),(0xbd78592a984610c,29,29),(0x2905f907e796818,29,30),(0x82710cdf04c65dc,29,32),(0xeff4976fad2c5a,29,38),(0x2c77840788b23ae,29,39),(0x20e3f6bbb27b246,29,50),(0x1b6bc110aa3fe6d6,29,53),(0x3ab8d74dabd8c9d0,30,36),(0x15ec822eb58abcf0,30,47),(0x437ecb70fde3e760,31,36),(0x2cc64ffbd0109168,31,46),(0xd6983b0450e7f8c,32,32),(0x1b3e8240afaee7e8,32,35),(0x115107689244a124,32,36),(0x11b0c4625b4cdb2,32,39),(0x77f4f5c82707694c,32,43),(0x16b1c256adf517aa,32,44),(0x2852291deb195724,32,47),(0x20cc7c0745f8164,33,33),(0x7ee5be7709a9cc7c,33,35),(0xabbf013eefb9cff4,33,36),(0xa8b38cf975ffc,33,39),(0x4479bd178f553c6,33,44),(0x883d1eead0a9e88c,33,47),(0x14b5ddb516c356e,34,41),(0x142d0db37c031d2,34,42),(0xae90d91c629a9e2,35,38),(0x97a4334988f1e0,35,41),(0x244b441893cb8a36,36,39),(0x58a2fea8143e9de,36,40),(0x12875c5d5403cefe,39,46),(0x329673e2f600cec,39,50),(0x274f7c6e5e497b3,42,46),(0x7f84b52ed017f7b,42,47),(0xdc78ab419cbf2fc3,43,43),(0x2862564efde751f8,43,50),(0x223e5090c42f9c56,44,46),(0x650302793646e92e,46,47),(0xf1a1d6317f959ff,46,52),(0x58b5f0f72098fd11,48,51),(0x50ae1753828dc7d2,51,51),(0x2b60561508529965,51,53),(0x3b6b1bea6040183b,52,52),(0x6d8362dbe1b2cc3d,53,53)]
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
theorem conclusion : AffineWireTree.Solves t8934 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8934

namespace W113Vega13.C00.N8935
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8935
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8935.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0xd30082d,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013102]⟩,⟨2,0x12d4350e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013302]⟩,⟨2,0x48cb4c0,0x211011000011,[.raw 2 0x3d75ff5 6 0x13102013302]⟩,⟨2,0x13b6d0e6,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013502]⟩,⟨2,0x353071e,0x110101000112,[.raw 2 0x35ddfd7 6 0x13502012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8935.length) := [(43304,0,0),(86684,0,1),(86240,0,2),(87448,0,3),(86892,0,4),(87054,0,5),(87004,0,6),(86982,0,7),(86680,0,8),(86732,0,9),(87271,0,10),(86493,0,11),(87021,0,12),(43048,1,1),(86923,1,2),(87181,1,3),(87478,1,4),(87402,1,5),(86762,1,6),(86328,1,7),(87015,1,8),(87014,1,9),(85760,1,10),(86986,1,11),(86635,1,12),(0x2cc8b32e,1,32),(42644,2,2),(87260,2,3),(86823,2,4),(86901,2,5),(86641,2,6),(88478,2,7),(87244,2,8),(87221,2,9),(87614,2,10),(87028,2,11),(85712,2,12),(0x74589540,2,36),(44016,3,3),(87165,3,4),(86918,3,5),(87181,3,6),(85116,3,7),(86015,3,8),(86007,3,9),(86376,3,10),(86840,3,11),(87654,3,12),(0x97c7c2f8,3,34),(0x4d2651eb,3,35),(43922,4,4),(87230,4,5),(86078,4,6),(86673,4,7),(86314,4,8),(86369,4,9),(86145,4,10),(88061,4,11),(86674,4,12),(0xb90a75ee,4,35),(0x1de37fa45,4,36),(0x1cb2d35,4,39),(0x2e64a29b,4,47),(0xd815c4f,4,49),(43380,5,5),(86487,5,6),(86582,5,7),(86477,5,8),(86461,5,9),(86855,5,10),(87461,5,11),(86955,5,12),(43821,6,6),(86813,6,7),(87233,6,8),(87174,6,9),(86794,6,10),(86016,6,11),(86472,6,12),(0x1c84704f,6,29),(0xac12d8e,6,50),(43243,7,7),(87253,7,8),(87247,7,9),(86375,7,10),(86663,7,11),(87383,7,12),(43740,8,8),(87437,8,9),(86675,8,10),(86678,8,11),(86301,8,12),(43702,9,9),(86663,9,10),(86666,9,11),(86324,9,12),(43681,10,10),(85988,10,11),(88011,10,12),(0x6d4d8fd9,10,36),(44075,11,11),(86659,11,12),(43564,12,12),(0x943088e,13,29),(0x34b1128,13,32),(0x1a07433,13,34),(0x3845be50,13,36),(0x39003643,13,47),(0x2115be9e,13,50),(0x49c8b70,14,50),(0x35af293,15,36),(0x49b3d4a,20,25),(0xb183429,24,29),(0x1c88d01a,24,34),(0x3851e950,24,35),(0x91b378ff,24,36),(0x110cae0,24,39),(0xc910a5,24,43),(0x12c1e56,24,44),(0x56db7a25,24,47),(0x5390454d,24,49),(0x426217cd,24,50),(0x167ced43,24,53),(0xfe85ce9,25,29),(0x440f0e3,25,30),(0xbe6c3b8,25,32),(0x19c75221,25,35),(0x24ecd75,25,39),(0x110571f6,25,43),(0x29d70dd8,25,44),(0x59829b6b,25,47),(0x3c302eb,25,49),(0xf1a420c,25,50),(0xf058149,25,53),(0x6813b02,26,36),(0xe8b281b,29,43),(0x485b4689,29,46),(0xaee3fb6,29,49),(0x7a7009b,32,35),(0x198c749f,32,44),(0x215384f4,32,47),(0x1ff69a1,32,48),(0xb2761368,34,36),(0x24fb9ca3,35,52),(0x2eb10242,36,44),(0x5c9f4839,36,47),(0x20e6de9c,36,50),(0x627a4db8,36,51),(0xd566df1,37,52),(0xd6feb0,38,50),(0x2791528,39,52),(0x8d9d03,40,52),(0x85c8e867,43,46),(0x141d5199,43,50),(0x553d4e8,44,46),(0x57428e66,44,52),(0x1d52e31e,46,50),(0x15efe400,47,48),(0x29c88b31,47,50),(0x13efc878,47,51),(0x20b12792,47,52),(0xe51fa43,48,52),(0xde6b5fa,49,52),(0x5c710bc1,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x159bff,![8,40,-3,-10,-20,-25,5,15,2,2,15,5,-11]),(0xd3178,![4,3,40,-24,-4,-7,12,-29,-1,-1,-6,-8,25]),(0x132310,![3,-4,-16,28,-25,-8,32,-9,-6,-6,32,-40,15]),(0x1b6bc3a,![2,1,-2,3,2,1,-2,-4,-2,-2,-1,2,3]),(0xbff8d,![22,8,-19,33,16,6,-24,-40,-21,-21,-13,17,28]),(0x1e6a24,![3,5,27,3,-23,24,-3,34,-40,-40,5,6,2]),(0x3fdae0c,![2,0,3,-3,0,-1,-2,-1,1,1,-4,2,0]),(0x2bc7b,![20,-3,33,-28,1,-5,-19,-13,6,6,-40,17,-3]),(0x5c0b1,![1,-14,12,-40,-25,-11,-5,21,9,9,30,-17,16]),(0x59c87,![16,-7,-23,27,-4,20,-12,-2,0,0,-40,17,-34]),(0x3c4fc83,![0,1,4,-2,3,-1,-1,-2,0,0,-4,3,1]),(0x2a494,![2,21,16,-34,-29,-30,28,7,40,40,-30,-12,-36]),(0xfad2c,![23,5,28,7,-25,-14,-18,40,-19,-19,-5,-3,0])]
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
theorem conclusion : AffineWireTree.Solves t8935 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8935

namespace W113Vega13.C00.N8938
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8938
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8938.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,26360,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0x3a110,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020f360a3405330f320f2e0a220620021d02181413]⟩,⟨2,36021,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013302]⟩,⟨2,0x385e9,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013102]⟩,⟨2,62913,0x211011000011,[.raw 2 0x3d75ff5 6 0x13102013302]⟩,⟨2,0x2f954,0x110101012001,[.raw 2 0x35dddfd 8 0x136020a04013202]⟩,⟨2,0x33885,0x1001010102110,[.raw 2 0x1f777d7 8 0x132020136020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8938.length) := [(27547,0,0),(55159,0,1),(55194,0,2),(55211,0,3),(55187,0,4),(55166,0,5),(55122,0,6),(55168,0,7),(55192,0,8),(55158,0,9),(55125,0,10),(55163,0,11),(55179,0,12),(0x8dc11,0,46),(27564,1,1),(55194,1,2),(55189,1,3),(55141,1,4),(55194,1,5),(55169,1,6),(55190,1,7),(55170,1,8),(55138,1,9),(55232,1,10),(55134,1,11),(55063,1,12),(27597,2,2),(55122,2,3),(55128,2,4),(55166,2,5),(55193,2,6),(55161,2,7),(55132,2,8),(55134,2,9),(55193,2,10),(55161,2,11),(55128,2,12),(0x4f76a7,2,35),(0x843f6c,2,36),(0x13e1ab,2,50),(27563,3,3),(55133,3,4),(55144,3,5),(55178,3,6),(55166,3,7),(55137,3,8),(55189,3,9),(55147,3,10),(55155,3,11),(55201,3,12),(27574,4,4),(55182,4,5),(55147,4,6),(55176,4,7),(55164,4,8),(55223,4,9),(55177,4,10),(55103,4,11),(55173,4,12),(0x194f6,4,14),(0x295090,4,34),(19161,4,42),(0x1a5b51,4,43),(0x6379e,4,44),(0xf172b,4,50),(0x7bc92,4,52),(27589,5,5),(55154,5,6),(55132,5,7),(55165,5,8),(55157,5,9),(55133,5,10),(55197,5,11),(55211,5,12),(27564,6,6),(55164,6,7),(55173,6,8),(55180,6,9),(55130,6,10),(55164,6,11),(55181,6,12),(27578,7,7),(55150,7,8),(55150,7,9),(55163,7,10),(55177,7,11),(55165,7,12),(27575,8,8),(55178,8,9),(55158,8,10),(55150,8,11),(55179,8,12),(27583,9,9),(55117,9,10),(55183,9,11),(55169,9,12),(27554,10,10),(55228,10,11),(55220,10,12),(0xdc065,10,54),(27545,11,11),(55104,11,12),(27552,12,12),(0xe18a7,12,47),(38677,13,36),(94655,14,25),(0x8545e,14,46),(0x1bf76b,15,36),(0x1a83b,15,46),(0x5d73f,15,47),(76701,15,54),(55247,16,24),(56456,19,24),(45419,24,25),(0x1c2ae,24,29),(0x6f70f,24,34),(0x34dc6,24,36),(0x25ada,24,44),(0x4485d,24,48),(0xf7974,24,49),(0xa5923,24,50),(0x26695,24,52),(0x883bd,24,54),(62906,25,29),(0x1be7c,25,44),(62108,29,29),(0xa8a71,29,34),(0x92a9f,29,36),(0xc63c7,29,46),(0x70e48,29,49),(0x12316a,29,50),(0x76b4c,29,52),(0x35c39,29,53),(0x15c1af,29,54),(0x2061f,32,32),(0xfb483,32,34),(0xab70f,32,36),(1882,32,42),(0x96855,32,46),(0x72f5f,32,52),(0xdd43f,32,54),(0x2a83d,33,36),(0x2b6f4,33,46),(0x212ce,33,52),(0x2634a,34,35),(64464,34,44),(0x2cce9,34,50),(0x27f32,34,53),(0x217c58,35,44),(0x82522,35,47),(0x28132e,36,43),(0x1e0ddf,36,46),(0x4cdbb4,36,47),(0x17609a,36,52),(0x15bd25,36,54),(47391,38,47),(78482,40,46),(0x9da1a,44,44),(0x47d2b,44,46),(6885,44,50),(0x2d1c9,44,53),(0x5903f,44,54),(0x349810,46,47),(0x18fe85,46,54),(0x1c0981,47,47),(0xcca38,47,51),(0x258e36,47,52),(0x80ead,47,53),(0x217926,47,54),(0x6e08e,50,50),(0x170f5a,50,51),(0x4c54c,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1041,![7,-34,-5,6,-14,21,6,8,7,7,34,-30,-40]),(35792,![0,4,1,-2,0,4,-3,0,0,0,0,-1,-1]),(1957,![1,-4,20,5,-13,10,7,-40,-2,-2,1,12,-5])]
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
theorem conclusion : AffineWireTree.Solves t8938 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8938

namespace W113Vega13.C00.N8940
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8940
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8940.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x62ff22b16e3f9e52891f0,0x1001010121000,[.raw 2 0x1f7777f 23 0x13702053605340533052f0f2e0a240421041d02180f13]⟩,⟨2,0xb87ebad9e2fc2ea9d3b20,0x1001020111000,[.raw 2 0x1f7f57f 21 0x137023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x5f81ecad04cf23a9c910,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224020206013102]⟩,⟨2,0x2d244c0234bf490b29b34,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013302]⟩,⟨2,0x2a71698e886ce3af84474,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0xb77c1a32918835fa4dc4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013102]⟩,⟨2,0x1da94668e3b5c969d5880,0x111021000011,[.raw 2 0x357dff5 10 0x1310201370224020206]⟩,⟨2,0x18baa1c38dfecdbf8bb80,0x2110010001111,[.raw 2 0x35f7f55 10 0x133012e012c06013402]⟩,⟨2,0x243ba96614e70a62ac260,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013402]⟩,⟨2,0x131691eeead4e0447a0d8,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13402012e020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8940.length) := [(0x145b64bb31491d0c14b80,13,29),(0x6fd34ee1166cb4269bad4,13,47),(0x1772746620580aad01128,13,54),(0x13484effe77d61471f088,14,14),(0x2bf71facdac155b73280,14,29),(0x301066a82e0e756937ea0,14,47),(0x100aa01ddada8de88e6e18,15,44),(0xa328d91d128a9171250c8,15,47),(0x6ad611d9e15a8fa0ddbec,15,50),(0x6aafa8c6b67b8214b3180,15,55),(0xbd75aaf9c5a0c986b958,16,16),(0x1f3572e094d7218d79280,16,32),(0x769bc0719966fce004700,16,33),(0x1b3232e1a8a8dd7c1bc8,16,47),(0x9043b38b0a0eb1588fa4,16,50),(0x2c617940e3331015a7f70,17,51),(0x71f8488b9a646a36fb9e0,17,52),(0x15e231e064bb4b11e16c8,17,54),(0x3d7ad5711841c80ef5c9c,19,51),(0x977f3f92e4ad2e83ae7f4,20,52),(0x6b00d75c808b9f33b148,20,54),(0x64b083a0ef58fbf630240,21,47),(0x55e941db554a7653d0140,21,52),(0xe5176e121c54b84971648,22,36),(0xbce2c43343ae7d0364398,23,36),(0x1a8fb7742db94f3353b300,24,34),(0x8ad35c948a07da5aeac0,24,39),(0x351e6140ac8d3057ed600,25,32),(0xa8a978603c429b5a072d4,25,44),(0xdf691a3db77ba4d6027ac,25,47),(0x81363799fa8c084281628,25,50),(0x70a0b26d1c5c024354508,25,52),(0x52ffd5943d0cf4903a4a4,25,54),(0x17e1a9c5122b8eff256a0,26,54),(0x72ac208070bf5f3a2ac0,27,42),(0xeb71cd64b7790d2a9aa54,28,46),(0x2883f2bae5e5077e9ad80,29,29),(0xf20e6333ee141d36568,29,38),(0x6d06d1e59d65847615d0,29,41),(0x10825fcdd3e17b62e85b40,29,51),(0x124356e9ac08ce858be2e8,29,52),(0xf1c293ca78541948c89b0,30,36),(0x6eb314e6c42cf6a19afa0,30,44),(0x5421e58f90717fc996e34,30,47),(0x95785ef4e37c505fd338,30,55),(0x2c2b1ef3d5ac99b0df1e8,32,32),(0x1ff623f2a48d1576a49c,32,41),(0xb71b9c75cd4ce5895ab68,32,44),(0x7f955f88c4746954f25dc,32,52),(0x27794acbba1fadf8bbc74,33,33),(0x28751ef4c6801e7e3da6a0,33,35),(0x75aa20da668d74b7b558c,33,43),(0xa745b5b7efd97db56e8c8,33,47),(0x1d2c787b28a14d96be1dc,33,51),(0x88c7285238ff5aa10934,33,52),(0x28af53f0250c0de928264,33,54),(0x32851bf437612d0e7904,34,38),(0x28df21a00ce522eda9ddc,34,42),(0x1d876657d5c1a7bd2bc78,35,38),(0x3ed2df940b94c11dcb58,35,40),(0x23726064fad27fcf8cb14,35,41),(0x1ed90125b055f060d9e5c,36,39),(0x36404236256344296e584,36,40),(0x260fb46b94fe6d70c1c2,38,55),(0x496a201f0b216c6438e1a,39,46),(0x1afde68f9357845947a2,39,47),(0x809ba54ec6d85d675d1a,39,51),(0x518de439f596dd2ffa64,39,52),(0x3975496c1e5167a349d2,39,54),(0xb6a499cce9e4d745eda,40,46),(0x11c9f8d5b61676f841ca4,41,47),(0x1448907edc60a3a8784ca,41,50),(0x1526ffb0729e4d1b0068,41,55),(0x1bdd861ffb78421e4ff,42,42),(0xa34c373396f2a3c6f372,42,49),(0x9eae226810d357cda09c,42,50),(0x151f34c340d6a45dd71c58,43,43),(0xb64be65537335971b903c,44,46),(0x1dc7d48c6eee3740ff2d6c,51,51),(0x1320d52401f884d7f1396,52,52),(0x35b55ee3d374c3a12f992,54,54),(0x1d66f447fc69b65cbaa435,55,55)]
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
theorem conclusion : AffineWireTree.Solves t8940 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8940

namespace W113Vega13.C00.N8941
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8941
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8941.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x3fbb06b,0x211011000011,[.raw 2 0x3d75ff5 6 0x13102013302]⟩,⟨2,0xda6f4dd,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013302]⟩,⟨2,0xdd6b322,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013102]⟩,⟨2,0x14409af7,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013702]⟩,⟨2,0x7e0d69e,0x110101000112,[.raw 2 0x35ddfd7 6 0x13702012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8941.length) := [(0x1f7db,0,0),(0x3ecb8,0,1),(0x3ee53,0,2),(0x3efc4,0,3),(0x3eb3b,0,4),(0x3ee21,0,5),(0x3e90b,0,6),(0x3f3ca,0,7),(0x3ed32,0,8),(0x3ed34,0,9),(0x3ecc9,0,10),(0x3eef4,0,11),(0x3ee42,0,12),(0x1f683,1,1),(0x3f36b,1,2),(0x3f060,1,3),(0x3ecd1,1,4),(0x3eed3,1,5),(0x3eb85,1,6),(0x3ed9e,1,7),(0x3ec66,1,8),(0x3ec5e,1,9),(0x3ed9d,1,10),(0x3eefe,1,11),(0x3ef42,1,12),(0x1f1c2,2,2),(0x3f0b7,2,3),(0x3f463,2,4),(0x3ee1c,2,5),(0x3f041,2,6),(0x3edfb,2,7),(0x3ee07,2,8),(0x3ee0a,2,9),(0x3f024,2,10),(0x3f091,2,11),(0x3e927,2,12),(0x1f3c3,3,3),(0x3ef8a,3,4),(0x3eb43,3,5),(0x3eb62,3,6),(0x3e9c2,3,7),(0x3f080,3,8),(0x3f079,3,9),(0x3ea97,3,10),(0x3f230,3,11),(0x3f08a,3,12),(0x1f509,4,4),(0x3ed39,4,5),(0x3e664,4,6),(0x3f243,4,7),(0x3ef0a,4,8),(0x3ef20,4,9),(0x3eca1,4,10),(0x3f19a,4,11),(0x3ee65,4,12),(0xe17c5fd,4,29),(0x13991c664,4,35),(0x1e9d46ab7,4,36),(0x6c376ae,4,39),(0x121e63662,4,47),(0x34b5fde8,4,48),(0xbb71a82e,4,49),(0x16166e42,4,52),(0x1f579,5,5),(0x3ea89,5,6),(0x3efb5,5,7),(0x3f009,5,8),(0x3f016,5,9),(0x3ee7e,5,10),(0x3ef37,5,11),(0x3f00f,5,12),(0x1f3c4,6,6),(0x3f66b,6,7),(0x3f476,6,8),(0x3f478,6,9),(0x3ef49,6,10),(0x3ee7a,6,11),(0x3ecff,6,12),(0x1f266,7,7),(0x3ea3c,7,8),(0x3ea26,7,9),(0x3ec81,7,10),(0x3e908,7,11),(0x3f2aa,7,12),(0x1f5d3,8,8),(0x3ebb0,8,9),(0x3efba,8,10),(0x3ea57,8,11),(0x3edc4,8,12),(0x1f5ca,9,9),(0x3efc3,9,10),(0x3ea62,9,11),(0x3edb8,9,12),(0x1f6b6,10,10),(0x3ec5f,10,11),(0x3ee13,10,12),(0x1f8f8,11,11),(0x3ee52,11,12),(0x1f4cf,12,12),(0xdcac86a,12,36),(0x4ae48d26,12,50),(0x1b692e5d,15,36),(0x27acec0,15,50),(0x12251f73,24,29),(0x23029150,24,34),(0x49775aee,24,35),(0x42229e58,24,36),(0x1e9da7,24,39),(0x9cf5f31,24,44),(0x973d86,24,47),(0x138d6e12,24,49),(0x2f082de3,24,50),(0x14fb6764,24,52),(0x1f4ed97f,24,55),(0x7582611,25,32),(0x12b1b2d6,25,34),(0x15c72c0,25,39),(0x30050b56,25,44),(0x22782ca5,25,47),(0x1342ae64,25,55),(0x2002876,29,29),(0x369e59f,29,43),(0x38f54a8c,29,46),(0x11af6d33,29,52),(0xd8d97ed,31,54),(0x11103485,32,35),(0x5e3b5805,32,36),(0x2e4e1fa8,32,44),(0x118aae7b,32,47),(0x7219094,32,50),(0x17f2452f,32,53),(0xcb4d568,32,54),(0xb9334f6,34,43),(0xfad8e0b,34,46),(0x2054b717,34,52),(0x2c86204,34,53),(0x4b66695,35,35),(0x5f664276,35,50),(0x23ce5cb7,35,53),(0x8a128934,36,44),(0x7e125987,36,46),(0xc58587a4,36,47),(0x95b72f67,36,50),(0x89f2973e,36,51),(0x527a9350,36,53),(0x1fa062a2,36,54),(0x23528,39,46),(0x17815691,43,50),(0x452bf54,43,54),(0x38f4b928,44,44),(0x4e8ad2b6,44,46),(0x2db770ae,44,47),(0xd833dea,44,54),(0x9516de1,46,48),(0x438b0ef6,46,49),(0x25b99f3d,46,50),(0x2bcb8889,46,52),(0x19e5825e,46,54),(0x1b43e33,46,55),(0x2ff80dfc,47,50),(0x27f45292,47,52),(0x8c85ab2b,47,53),(0x4ac319c,47,54),(0x7f44b8c,50,50),(0x7128c27d,50,53),(0x11ff12f,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3aa00,![4,2,27,-22,3,-20,-7,-23,0,0,3,-1,40]),(0xb400e,![14,10,-1,13,20,-4,-27,0,-8,-8,-20,40,-1]),(0xf182b,![8,0,40,-40,-4,-2,-12,-28,10,10,-23,8,15]),(0xadef2,![8,-10,21,20,13,20,36,-40,-33,-33,4,-22,13]),(0x5ebc9,![15,-9,-13,-28,-9,11,12,22,0,0,-6,-40,12]),(0xa87ba,![33,-6,14,18,-14,2,-40,25,-25,-25,-10,8,18]),(0x1482dd,![5,-21,-40,6,-21,-3,15,34,15,15,-2,-5,-28]),(0x28e86f5,![1,-2,-2,2,0,4,1,0,-4,-4,4,-2,1]),(0x4c6cd,![5,13,-23,36,20,-27,-29,0,-3,-3,24,40,-7]),(0x23850e4,![1,2,-4,-2,4,0,4,-3,0,0,0,0,-1]),(0x14cf63,![14,21,-40,-20,37,1,39,-34,1,1,0,-5,-6])]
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
theorem conclusion : AffineWireTree.Solves t8941 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8941

namespace W113Vega13.C00.N8942
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8942
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8942.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0xe6fa157,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013102]⟩,⟨2,0x9f9e62e,0x211011000011,[.raw 2 0x3d75ff5 6 0x13102013302]⟩,⟨2,0xad3352f,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013302]⟩,⟨2,0x113c1910,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020135020b04]⟩,⟨2,0x721f43c,0x110101000112,[.raw 2 0x35ddfd7 8 0x135020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8942.length) := [(0x67548,0,0),(0xce7b1,0,1),(0xce7a7,0,2),(0xcead4,0,3),(0xce8f5,0,4),(0xceabd,0,5),(0xce79a,0,6),(0xcea96,0,7),(0xce956,0,8),(0xce9e3,0,9),(0xcea1c,0,10),(0xce8e1,0,11),(0xce78b,0,12),(0x675db,1,1),(0xce74e,1,2),(0xceb97,1,3),(0xcec71,1,4),(0xce637,1,5),(0xce6f1,1,6),(0xce756,1,7),(0xce9cd,1,8),(0xcec6b,1,9),(0xceaca,1,10),(0xcea7f,1,11),(0xceb57,1,12),(0x9916bb1,1,25),(0x4a2e0fd,1,47),(0x67378,2,2),(0xcec55,2,3),(0xced33,2,4),(0xceb8e,2,5),(0xce836,2,6),(0xce654,2,7),(0xce9d6,2,8),(0xceb2a,2,9),(0xce998,2,10),(0xce72d,2,11),(0xce9cc,2,12),(0x672c3,3,3),(0xce538,3,4),(0xce62c,3,5),(0xcea91,3,6),(0xcec31,3,7),(0xce8e0,3,8),(0xce767,3,9),(0xce86b,3,10),(0xcebee,3,11),(0xce96d,3,12),(0xe944376d,3,35),(0x7fbe5b7f,3,44),(0x6738b,4,4),(0xce835,4,5),(0xced40,4,6),(0xce9a6,4,7),(0xce913,4,8),(0xce6a0,4,9),(0xce7ca,4,10),(0x63455fdb,4,11),(0xce959,4,12),(0x1dd10d169,4,36),(0x33b8266,4,39),(0x14d2bc811,4,47),(0x368b6f36,4,48),(0x828ff85e,4,50),(0x3654076c,4,51),(0x9a036133,4,52),(0x67581,5,5),(0xcea03,5,6),(0xce885,5,7),(0xcead2,5,8),(0xce9f3,5,9),(0xce3db,5,10),(0xce936,5,11),(0xce85d,5,12),(0x67462,6,6),(0xce581,6,7),(0xce9a5,6,8),(0xceb0b,6,9),(0xce7da,6,10),(0xce7cd,6,11),(0xcec3a,6,12),(0x6756b,7,7),(0xce8a0,7,8),(0xceac2,7,9),(0xceb84,7,10),(0xce9c3,7,11),(0xce9d4,7,12),(0x67588,8,8),(0xcea91,8,9),(0xce78e,8,10),(0xce913,8,11),(0xce699,8,12),(0x6745c,9,9),(0xce8ad,9,10),(0xcea2c,9,11),(0xce55b,9,12),(0x67589,10,10),(0xcec31,10,11),(0xced2f,10,12),(0x43134bee,10,36),(0x6748c,11,11),(0xce89e,11,12),(0x675fa,12,12),(0x35b4db3,13,25),(0x442b6d2,13,32),(0x1b595c1b,13,35),(0x3986957,13,46),(0x549f5a0,13,47),(0x15f5e108,13,53),(0x2e0453d6,15,36),(0x911d182,15,50),(0x267840f,16,24),(0xad66235,16,46),(0x56f267f,24,29),(0x3a59cdf1,24,34),(0x291f3086,24,35),(0x3ad09f36,24,36),(0x747157d6,24,49),(0x240a4f98,24,50),(0x29d6cd6b,24,53),(0x309567,25,29),(0x74fc3fc,25,32),(0x2d8ad446,25,35),(0x9e5b5f,25,39),(0x23cb36b4,25,44),(0xb32c9fd,25,47),(0x1c768cab,25,48),(0x20f02ae1,25,49),(0xe30dcee,29,29),(0x2b7a379,29,31),(0x18e5686,29,36),(0x5a85641c,29,46),(0x28eceed7,32,35),(0x43527c5d,32,36),(0x86eb8d8,32,43),(0xdabf348,32,44),(0x320d623,32,46),(0x96ab5c5,32,47),(0x368e23f,32,51),(0x1ffe40f,33,52),(0x548cd634,34,36),(0x30ba8e76,34,46),(0x27d8a95b,34,50),(0x1c75c64c,35,44),(0x5bd1db04,35,46),(0x44dff507,35,47),(0x102e24a6,35,51),(0x2bde4f34,36,44),(0xf9a5721c,36,47),(0x3cf119e6,36,50),(0x6f94042b,36,53),(0x111713b0,44,44),(0x175b6072,44,45),(0x6a34869f,44,46),(0xaa49600,44,47),(0x26b97c2f,46,46),(0x56a4ec04,46,50),(0x8ddf3ae7,46,53),(0x53df6f6e,47,50),(0x2a5ad0c0,47,52),(0x543c71ae,50,51),(0x4611245a,50,52),(0x36c4c973,50,53),(0x39cbebae,51,51),(0xcf10839,51,52),(0xa8258b3,51,53),(0x7e8c206a,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(12532,![25,-11,7,-15,-21,10,-17,10,26,26,-39,12,-40]),(0x2717b8d,![1,-1,4,-4,0,-2,-2,-2,0,0,0,-1,3]),(0x1d0a4b4,![2,-3,0,0,0,3,-4,3,-3,-4,2,1,0]),(0xe943c,![6,40,19,-19,-36,-15,20,31,-7,-26,19,15,-18]),(0x12e1e78,![4,-3,-4,-4,4,-3,4,-3,2,-3,3,3,-3]),(0x6f29579,![1,1,2,0,1,0,-1,-2,-2,-3,0,1,4]),(0x117388,![19,-7,21,-32,-21,-18,-6,7,12,11,-40,21,0]),(0x329c3,![20,-40,-9,5,-15,8,-13,23,-15,-14,7,-5,7]),(0x129b06,![8,40,-1,1,-27,-31,-5,35,-10,-11,36,22,-9])]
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
theorem conclusion : AffineWireTree.Solves t8942 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8942

namespace W113Vega13.C00.N8945
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8945
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8945.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x36d53,0x12011000011,[.raw 2 0x3df5ff5 8 0x133020130020204]⟩,⟨2,0x203ef,0x1100120111100,[.raw 2 0x17df55f 10 0x1340224020206013302]⟩,⟨2,0x5c575,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201340224020206]⟩,⟨2,21635,0x110021000111,[.raw 2 0x35fdfd5 21 0x12e0205340a330a30052c14240220021906181411]⟩,⟨2,0x3b706,0x10010002111,[.raw 2 0x3df7fd5 8 0x135020130020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8945.length) := [(39985,0,0),(81112,0,1),(80889,0,2),(80805,0,3),(81430,0,4),(80556,0,5),(81074,0,6),(80592,0,7),(80295,0,8),(80276,0,9),(80937,0,10),(80615,0,11),(80801,0,12),(0x1dc156,0,53),(40094,1,1),(80399,1,2),(80515,1,3),(80003,1,4),(80737,1,5),(80115,1,6),(80662,1,7),(81046,1,8),(81029,1,9),(80149,1,10),(80457,1,11),(80349,1,12),(11581,1,24),(0x17debd,1,34),(6872,1,42),(40315,2,2),(80273,2,3),(79929,2,4),(80776,2,5),(80392,2,6),(80770,2,7),(80957,2,8),(80986,2,9),(80264,2,10),(0x248dff,2,11),(80363,2,12),(85160,2,47),(0x2bf0d7,2,48),(0x3aa9b2,2,50),(40456,3,3),(80929,3,4),(80403,3,5),(80634,3,6),(80383,3,7),(80304,3,8),(80275,3,9),(81012,3,10),(80743,3,11),(80972,3,12),(40154,4,4),(80449,4,5),(80094,4,6),(80346,4,7),(80651,4,8),(80629,4,9),(80633,4,10),(80567,4,11),(80749,4,12),(0x2a2458,4,34),(40352,5,5),(80579,5,6),(80748,5,7),(80800,5,8),(80831,5,9),(80461,5,10),(80510,5,11),(80463,5,12),(40283,6,6),(80521,6,7),(80497,6,8),(80498,6,9),(80637,6,10),(81137,6,11),(80742,6,12),(0xb2bab,6,29),(40389,7,7),(80878,7,8),(80901,7,9),(80333,7,10),(80468,7,11),(80344,7,12),(40540,8,8),(81101,8,9),(80246,8,10),(80028,8,11),(80192,8,12),(40557,9,9),(80267,9,10),(80061,9,11),(80212,9,12),(40430,10,10),(81086,10,11),(80994,10,12),(0x30d22c,10,36),(40677,11,11),(81013,11,12),(40540,12,12),(0xfacf9,12,13),(0x110668,12,25),(0xe5bc4,12,32),(0x133544,12,35),(0x9ca412,12,36),(0x4f351,12,46),(0xf8e16,12,51),(0x627e3,12,52),(0xd3ca1,14,36),(0x2380f,14,50),(21067,15,29),(0x6b9f4,15,53),(0xcb388,16,53),(37475,17,29),(786,17,42),(0x1d326,20,25),(0x94a87,20,46),(16054,21,29),(0x2b54c,21,53),(51795,23,29),(0x338ed,23,53),(0xb3ec5,24,35),(0x1924b6,24,36),(13826,24,47),(0xd711d,24,48),(0x39c36,24,50),(0x1d7f3,25,29),(91298,25,32),(0x6a61a,25,34),(11532,25,42),(0x20ace,25,43),(0x43407,25,47),(0xab2f1,25,53),(0x1d345,26,29),(16474,27,47),(0x1a7f9,27,50),(73874,29,30),(0x1a90e,29,31),(52970,29,32),(0x89020,29,35),(0x1e95bc,29,36),(0xa7135,29,46),(24781,30,53),(96347,31,53),(11740,32,32),(0xe9604,32,35),(0xe1dcc,32,36),(0x35086,32,43),(0x2a0e1,32,46),(34438,33,34),(0x33564,33,53),(0xd83e34,34,36),(0x2513cc,34,46),(0x111648,34,47),(0x31418a,34,52),(0x1e774d,35,43),(69551,36,38),(35049,36,42),(0xbd34e,36,47),(0x35067,36,48),(0x1d61b6,36,53),(13476,41,53),(7156,42,47),(15613,42,50),(0x7d1ee,43,51),(0xe1595,46,47),(0x670da,47,50),(0x124510,47,51),(0x18dc28,48,48),(62448,48,50),(54234,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x29556,![1,0,1,-1,3,-2,-4,3,0,0,-2,4,0]),(179,![40,-36,-24,2,-38,0,-25,-6,10,10,-13,7,-2]),(387,![13,-22,-21,29,14,-15,16,-22,-40,-40,34,39,37]),(761,![4,0,-23,31,40,-6,-28,-16,9,9,-2,-40,10])]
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
theorem conclusion : AffineWireTree.Solves t8945 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8945

namespace W113Vega13.C00.N8948
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8948
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8948.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x39832,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201340224020206]⟩,⟨2,0x1cf30,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224020206013102]⟩,⟨2,0x70072,0x1001020111000,[.raw 2 0x1f7f57f 21 0x137023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,69324,0x1100120111100,[.raw 2 0x17df55f 10 0x1340224020206013302]⟩,⟨2,39448,0x1102100111100,[.raw 2 0x17df55f 8 0x130020204013302]⟩,⟨2,78217,0x210010001111,[.raw 2 0x3df7f55 6 0x13602013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8948.length) := [(7541,0,0),(14933,0,1),(14738,0,2),(15105,0,3),(14687,0,4),(15093,0,5),(15014,0,6),(14548,0,7),(14888,0,8),(14914,0,9),(14688,0,10),(14634,0,11),(14439,0,12),(7702,1,1),(14573,1,2),(14745,1,3),(15415,1,4),(15459,1,5),(14378,1,6),(14807,1,7),(14672,1,8),(14739,1,9),(14742,1,10),(14602,1,11),(0x882672,1,12),(0x14e14d,1,32),(0x106f98,1,47),(0x1677e9,1,48),(0xe2a86,1,54),(0x2739b,1,55),(7417,2,2),(15386,2,3),(14906,2,4),(14583,2,5),(15227,2,6),(14680,2,7),(14856,2,8),(14872,2,9),(14875,2,10),(14650,2,11),(15194,2,12),(0xbba43,2,16),(45340,2,32),(0x6e6c40,2,34),(0x25ae7,2,39),(89798,2,42),(0x4e02b9,2,47),(0xb41c7,2,50),(0x24d5dc,2,53),(7031,3,3),(13815,3,4),(14825,3,5),(15026,3,6),(15226,3,7),(15238,3,8),(15145,3,9),(15011,3,10),(15618,3,11),(15530,3,12),(7320,4,4),(15095,4,5),(15243,4,6),(15367,4,7),(15024,4,8),(14865,4,9),(15591,4,10),(14664,4,11),(0xbefab,4,12),(0xb16cf,4,32),(0x195013,4,47),(7806,5,5),(14582,5,6),(14613,5,7),(14824,5,8),(14808,5,9),(14682,5,10),(14508,5,11),(13740,5,12),(6761,6,6),(15126,6,7),(14801,6,8),(14821,6,9),(14143,6,10),(16169,6,11),(14639,6,12),(7439,7,7),(14677,7,8),(14724,7,9),(15099,7,10),(14405,7,11),(15145,7,12),(7451,8,8),(14847,8,9),(14662,8,10),(14894,8,11),(14758,8,12),(7438,9,9),(14729,9,10),(14898,9,11),(14794,9,12),(7341,10,10),(15239,10,11),(14767,10,12),(6934,11,11),(15549,11,12),(8020,12,12),(0xc5fde,12,32),(0x7e628,12,33),(0x2b5d13,12,48),(0xba369,12,53),(0x1a803a,12,55),(0xd9d45,13,47),(0x310a3,13,50),(4493,14,14),(0x61195,14,36),(9132,14,42),(0xbf73e,14,46),(0x4e347,14,50),(0x7f541,14,51),(0x53146,15,47),(0x9df69,16,46),(0x88c82,16,55),(0x1b35b,17,32),(0x9698b,17,34),(22517,20,46),(0x31f2a,21,47),(0x27dd53,22,36),(57098,24,29),(0x6d671,24,50),(28413,25,29),(0x7fec7,25,47),(0x892a5,25,50),(0x36143,27,50),(0x93ad9,28,36),(0x996a4,29,36),(0x8537b,29,46),(0xa12dc,29,50),(0x616e3,29,51),(0xc0248,29,53),(0x114607,30,36),(0x69e71,32,35),(0x20ecd,32,36),(0xa20cb,32,46),(0x7a85c,32,47),(0x19c14,32,52),(46871,32,53),(99225,32,55),(41234,33,50),(0x2963f,34,47),(0x3b0750,34,48),(39467,34,53),(0x105646,34,55),(70740,35,39),(0x22b706,35,44),(0x8a482,35,47),(0x456b8a,35,51),(1050,36,38),(686,36,39),(68269,36,41),(29144,36,42),(0x26b10,36,49),(0x165efc,36,54),(50376,39,46),(315,42,42),(21214,42,46),(39433,42,51),(0x19a1a9,46,47),(0xc71d7,46,50),(0x391d2,47,55),(987,50,51),(0x4c197,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1712,![21,-10,8,7,-40,5,10,-16,11,11,-16,11,-7]),(1379,![5,-6,10,-7,9,-2,-40,11,-1,-1,-17,37,-11]),(1183,![10,27,-10,-14,1,31,-7,-6,-1,-1,-2,-14,-40])]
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
theorem conclusion : AffineWireTree.Solves t8948 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8948

namespace W113Vega13.C00.N8949
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8949
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8949.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x29f86,0x12011000011,[.raw 2 0x3df5ff5 8 0x133020130020204]⟩,⟨2,0x5ec00,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201340224020206]⟩,⟨2,0x1c658,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013702]⟩,⟨2,76361,0x1001210111000,[.raw 2 0x1f7757f 21 0x5340a330a30052c14240220021906181411013702]⟩,⟨2,95451,0x1100120111100,[.raw 2 0x17df55f 10 0x1340224020206013302]⟩,⟨2,1248,0x110201000111,[.raw 2 0x35fdfd5 21 0x1370205340a330a30052c14240220021906181411]⟩,⟨2,0x1c4b5,0x110010001112,[.raw 2 0x35f7f57 25 0x136020f370f350a33142f052e052b14240220021906181415]⟩,⟨2,22168,0x110101000112,[.raw 2 0x35ddfd7 6 0x13702012d02]⟩,⟨2,12561,0x210010001111,[.raw 2 0x3df7f55 6 0x13602013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8949.length) := [(29407,0,0),(57846,0,1),(57718,0,2),(57495,0,3),(58745,0,4),(58196,0,5),(59101,0,6),(57640,0,7),(58141,0,8),(57816,0,9),(58804,0,10),(58110,0,11),(58002,0,12),(29219,1,1),(58422,1,2),(58793,1,3),(57988,1,4),(58199,1,5),(57901,1,6),(58567,1,7),(58205,1,8),(58365,1,9),(58116,1,10),(58192,1,11),(0xff64b,1,12),(0x57dc0,1,32),(0x80147,1,33),(29194,2,2),(58979,2,3),(57964,2,4),(58199,2,5),(58030,2,6),(58591,2,7),(58112,2,8),(58281,2,9),(58265,2,10),(58023,2,11),(58469,2,12),(29588,3,3),(57533,3,4),(58286,3,5),(56987,3,6),(59050,3,7),(58416,3,8),(58821,3,9),(57402,3,10),(58492,3,11),(58514,3,12),(0x142718,3,47),(29286,4,4),(58250,4,5),(58702,4,6),(57801,4,7),(58262,4,8),(58066,4,9),(58425,4,10),(58293,4,11),(0x5f7c67,4,12),(29257,4,16),(0x25542d,4,34),(0x234452,4,35),(0x5e162,4,47),(29112,5,5),(58328,5,6),(58234,5,7),(58201,5,8),(58196,5,9),(58330,5,10),(58174,5,11),(58263,5,12),(29276,6,6),(57615,6,7),(58476,6,8),(58153,6,9),(58159,6,10),(58625,6,11),(57835,6,12),(29395,7,7),(58213,7,8),(58521,7,9),(57917,7,10),(58193,7,11),(58504,7,12),(0x845e9,7,50),(29057,8,8),(58089,8,9),(58480,8,10),(58034,8,11),(58297,8,12),(29122,9,9),(58356,9,10),(58014,9,11),(58446,9,12),(28967,10,10),(58634,10,11),(57953,10,12),(0xbb491c,10,36),(28961,11,11),(58319,11,12),(29167,12,12),(7004,12,13),(0x8cc17,12,35),(0xa6834,12,44),(0x400a1,12,52),(0x10bb6b,12,54),(74352,13,36),(0x253a6,13,47),(73531,13,52),(3150,14,36),(58005,14,50),(80327,15,47),(0x5ccb1,15,54),(0x2b06a,17,29),(23788,17,50),(0x3f642,20,25),(0x2254f,22,50),(0x1aa05,23,47),(98385,24,29),(0x8b00d,24,34),(0x10f4a4,24,36),(86572,24,47),(0x27cc5,24,48),(0x44d15,24,50),(0x685f0,24,52),(0x69b3e,24,54),(0x2bd7f,25,29),(727,25,32),(86459,25,34),(0x735c6,25,47),(74448,25,53),(0x6a4d8,25,55),(44407,26,50),(0x3327b,27,36),(0x606d3,27,50),(89884,29,33),(0x6f27a,29,36),(0x8967c,29,46),(0xaa532,29,52),(0x3ab67,30,47),(27046,30,50),(0x84b7d,32,35),(9447,32,47),(0x56170,32,51),(0x68ef1,32,54),(0x52eef,33,34),(0x64ac3,33,55),(0x5d4002,34,36),(0x115475,34,46),(0x1861c0,34,52),(0x1e2cc5,35,35),(0x2d44c7,35,43),(0x17cc85,36,44),(0x10f11b,36,51),(0x1e0656,36,52),(0x4b042,36,54),(14100,38,50),(0xbef5a,43,51),(0x17e8e6,44,46),(0x4d0d8,44,47),(0x4bc36,46,50),(0x3f4a5,46,51),(0x9ea9c,47,51),(0x133dc6,47,52),(0x21a00,50,50),(0x12624d,50,52),(0x4ab08,50,54),(0x1090d3,51,51),(0xaac68,52,54),(0x8d5de,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1104,![20,4,19,-34,-3,7,-34,-2,21,21,-40,33,-12]),(99,![29,-17,-17,-40,21,1,29,-26,1,-12,14,2,-12])]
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
theorem conclusion : AffineWireTree.Solves t8949 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8949

namespace W113Vega13.C00.N8951
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8951
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8951.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x837a7,0x1001020111000,[.raw 2 0x1f7f57f 21 0x137023c2e012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x2d6fb,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201340224020206]⟩,⟨2,52279,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224020206013102]⟩,⟨2,0x20f7e,0x1100120111100,[.raw 2 0x17df55f 10 0x1340224020206013302]⟩,⟨2,14387,0x1102100111000,[.raw 2 0x17df57f 8 0x130020133020204]⟩,⟨2,73653,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8951.length) := [(18644,0,0),(37281,0,1),(37283,0,2),(37286,0,3),(37222,0,4),(37278,0,5),(37292,0,6),(37275,0,7),(37275,0,8),(37251,0,9),(37301,0,10),(37291,0,11),(37255,0,12),(18640,1,1),(37271,1,2),(37228,1,3),(37288,1,4),(37266,1,5),(37258,1,6),(37274,1,7),(37293,1,8),(37278,1,9),(37273,1,10),(37293,1,11),(37278,1,12),(0xe3369,1,32),(0x175839,1,44),(0x258f8a,1,47),(0x188f18,1,48),(0x12316f,1,50),(0xf219c,1,55),(18621,2,2),(37287,2,3),(37338,2,4),(37236,2,5),(37284,2,6),(37238,2,7),(37259,2,8),(37273,2,9),(37268,2,10),(0x1abdf4,2,11),(37242,2,12),(0x162790,2,34),(0xa6137,2,35),(0x27a9c,2,39),(0x38beea,2,48),(0x430eec,2,50),(18618,3,3),(37241,3,4),(37312,3,5),(37201,3,6),(37315,3,7),(37259,3,8),(37276,3,9),(37239,3,10),(37203,3,11),(37287,3,12),(18635,4,4),(37304,4,5),(37233,4,6),(37369,4,7),(37194,4,8),(37234,4,9),(37254,4,10),(37274,4,11),(37319,4,12),(0x5c6f1,4,16),(0x9e501,4,32),(0x7e3955,4,47),(18619,5,5),(37294,5,6),(37225,5,7),(37260,5,8),(37265,5,9),(37269,5,10),(37274,5,11),(37236,5,12),(18621,6,6),(37292,6,7),(37348,6,8),(37294,6,9),(37270,6,10),(37289,6,11),(37285,6,12),(18613,7,7),(37261,7,8),(37268,7,9),(37264,7,10),(37286,7,11),(37246,7,12),(18627,8,8),(37299,8,9),(37293,8,10),(37257,8,11),(37279,8,12),(18650,9,9),(37312,9,10),(37292,9,11),(37284,9,12),(18634,10,10),(37294,10,11),(37266,10,12),(18622,11,11),(37290,11,12),(18635,12,12),(0x2288a,12,17),(0x10410c,12,32),(0xc918e,12,33),(0x23fba,12,39),(0x2821e9,12,47),(832,13,47),(0x28e38,14,14),(0x427b6,14,36),(0x190c08,14,46),(0x2afd3,14,51),(0x37bc1,14,54),(0x567a8,15,47),(55455,16,24),(0x4df4b,16,29),(0x16a790,16,36),(0x172ad4,16,55),(0x1a0023,17,34),(0x506f8,19,36),(0x91a87,20,46),(0x4d323,21,36),(0x1ff96b,22,36),(55498,24,47),(4484,24,54),(6575,25,47),(0x5a62f,28,36),(56213,29,29),(0x56e59,29,34),(1680,29,39),(9021,29,42),(0x113c95,29,46),(0x5d367,29,50),(0x24c3f,29,53),(0x8e5bd,29,54),(0x3aade,31,36),(51231,32,34),(0xae845,32,35),(28031,32,36),(0x154c0c,32,46),(46002,32,55),(0x40ec5,33,35),(0x11823a,33,36),(0x30e54,33,48),(0x80b4b,33,54),(21141,34,39),(91376,34,42),(0x18bc80,34,47),(0x28b714,34,50),(0x1c6001,35,44),(0x1df5e3,35,51),(0x235e1,36,39),(4626,36,42),(0x9b7278,36,46),(0x311f4,36,47),(81438,39,46),(0x1b035d,43,47),(0x1a0b93,43,50),(0x7bec3,44,54),(0x4822af,46,47),(0x41ab72,46,50),(0x29a13f,46,51),(0x8c8a3,47,54),(0xde99c,47,55),(0x55b49,50,51),(0x148303,50,54),(0x121e13,51,54),(0x1e906f,54,54),(0x11df1c,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1909b,![1,0,0,0,-1,0,0,0,0,0,-4,4,0]),(2784,![15,-10,-3,9,-40,9,12,-11,11,9,5,-13,-10]),(1438,![17,-5,1,-40,-6,9,-27,15,16,5,-4,-6,5])]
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
theorem conclusion : AffineWireTree.Solves t8951 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8951

namespace W113Vega13.C00.N8952
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8952
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8952.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4f094,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201340224020206]⟩,⟨2,0x2c7ec,0x12011000011,[.raw 2 0x3df5ff5 8 0x133020130020204]⟩,⟨2,0x2a733,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02013702]⟩,⟨2,84867,0x1001210111000,[.raw 2 0x1f7757f 23 0x5360a340533052f052c1424021e021d06181413013702]⟩,⟨2,0x1e6f4,0x1100120111100,[.raw 2 0x17df55f 10 0x1340224020206013302]⟩,⟨2,9621,0x110021000111,[.raw 2 0x35fdfd5 23 0x12e0205360a340533052f052c1424021e021d06181413]⟩,⟨2,34940,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013602]⟩,⟨2,66053,0x110101000112,[.raw 2 0x35ddfd7 6 0x13702012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8952.length) := [(16920,0,0),(34068,0,1),(33864,0,2),(34449,0,3),(34086,0,4),(34072,0,5),(34529,0,6),(34000,0,7),(33890,0,8),(33861,0,9),(34393,0,10),(33812,0,11),(34175,0,12),(17022,1,1),(34074,1,2),(34215,1,3),(34126,1,4),(33997,1,5),(33989,1,6),(34137,1,7),(34058,1,8),(34036,1,9),(34097,1,10),(34250,1,11),(0x54e01a,1,12),(0x316ef,1,33),(0x1f6561,1,54),(16940,2,2),(34432,2,3),(34105,2,4),(34007,2,5),(34422,2,6),(34070,2,7),(33861,2,8),(33877,2,9),(34358,2,10),(33928,2,11),(34227,2,12),(0x3141f,2,36),(16358,3,3),(33850,3,4),(34582,3,5),(33841,3,6),(33635,3,7),(34602,3,8),(34649,3,9),(33378,3,10),(33664,3,11),(33546,3,12),(16999,4,4),(34203,4,5),(34219,4,6),(33949,4,7),(34114,4,8),(34134,4,9),(34026,4,10),(33812,4,11),(0x309fb0,4,12),(0x6984df,4,35),(0x241d1b,4,36),(0xa40b9,4,44),(16875,5,5),(33763,5,6),(34417,5,7),(33900,5,8),(33935,5,9),(34178,5,10),(34596,5,11),(34324,5,12),(16456,6,6),(34442,6,7),(34379,6,8),(34354,6,9),(33583,6,10),(35180,6,11),(34027,6,12),(16864,7,7),(34192,7,8),(34153,7,9),(34027,7,10),(33479,7,11),(33871,7,12),(16893,8,8),(33827,8,9),(34425,8,10),(34019,8,11),(34301,8,12),(16898,9,9),(34414,9,10),(34036,9,11),(34270,9,12),(16819,10,10),(34273,10,11),(33812,10,12),(16431,11,11),(33836,11,12),(0x16a9eb,11,24),(16922,12,12),(68805,13,32),(92420,13,47),(49937,14,25),(0xe57e9,15,36),(0x69410,15,47),(0x5c8fa,15,50),(39246,16,25),(0x90df3,16,46),(0x18983,20,47),(0x25101,23,47),(0x3978f,24,29),(0x360ff,24,34),(0x1da6d4,24,36),(0x2243a,24,46),(0x39c48,24,47),(29030,24,49),(0xf43c9,24,50),(0x23455,24,52),(13618,25,39),(0x2b1ac,25,44),(0xdfb89,25,47),(0x1a0fe,25,48),(0xb14b9,25,55),(0x517ba,29,33),(0x133402,29,36),(0x828f7,29,46),(32221,29,47),(63869,29,50),(0xa1f00,29,52),(0x38b79,29,54),(0x29c06,30,47),(5284,31,46),(0x2583d,31,50),(0x21475,32,34),(0x9cdec,32,35),(0x22c573,32,36),(0x49e3f,32,44),(0x4d273,32,46),(0x5563a,32,47),(59544,32,50),(0xf6796,33,34),(0x25921,33,46),(15500,33,47),(0x5016d,33,50),(0x86e1e0,34,36),(0x27b806,34,46),(0x2ac57d,34,50),(0x3d6309,34,52),(0x176e92,34,54),(0x150561,35,44),(0x3051c5,35,51),(0x63e0d5,36,44),(0x10c452,36,46),(0x26a865,36,51),(0x152dea,36,52),(0xbd1bd,43,51),(0x24e08,44,44),(0x1e1da6,44,46),(0x14ce7f,44,47),(0xa2d48,44,50),(0x29bbf,44,51),(0x4923b,46,50),(0x6b848,46,55),(0xc5acf,47,52),(0x26e90,47,54),(0x14cc90,50,51),(0x156e3f,50,52),(0x103a1c,51,51),(0xef186,51,52),(0x9b435,51,54),(0x53104,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1230,![21,0,19,-37,-1,3,-40,2,21,21,-30,22,-13]),(695,![1,-27,-19,-29,-8,-6,-31,40,0,0,39,-36,9]),(1754,![2,-6,-2,32,10,-23,-25,23,-8,-8,6,40,15])]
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
theorem conclusion : AffineWireTree.Solves t8952 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8952

namespace W113Vega13.C00.N8953
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8953
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8953.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 4 → CachedRows.Data := ![⟨2,0x96b8a,0x12011000011,[.raw 2 0x3df5ff5 8 0x133020130020204]⟩,⟨2,0x3e1e9,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d0201340130012e06]⟩,⟨2,76010,0x1102100111100,[.raw 2 0x17df55f 8 0x130020204013302]⟩,⟨2,52195,0x110101000112,[.raw 2 0x35ddfd7 10 0x1340130012e06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8953.length) := [(517,0,0),(2995,0,1),(1371,0,2),(2737,0,3),(3147,0,4),(2777,0,5),(3574,0,6),(1253,0,7),(1779,0,8),(2706,0,9),(2346,0,10),(2644,0,11),(2415,0,12),(693,1,1),(2042,1,2),(0x32cde8,1,3),(1571,1,4),(2171,1,5),(1407,1,6),(3107,1,7),(2144,1,8),(1738,1,9),(2604,1,10),(1476,1,11),(2511,1,12),(0x148dc9,1,24),(0x96e6a,1,32),(8227,1,38),(1756,2,2),(1292,2,3),(1078,2,4),(2533,2,5),(3171,2,6),(2271,2,7),(3436,2,8),(1505,2,9),(1907,2,10),(1391,2,11),(1426,2,12),(0x48e142,2,36),(1964,3,3),(2423,3,4),(2159,3,5),(871,3,6),(2605,3,7),(2062,3,8),(1153,3,9),(3009,3,10),(2801,3,11),(77122,3,12),(0x5852c6,3,34),(0x292178,3,47),(1305,4,4),(2354,4,5),(1838,4,6),(2510,4,7),(1009,4,8),(2653,4,9),(2417,4,10),(2039,4,11),(3237,4,12),(20679,4,14),(82326,4,44),(0x270342,4,46),(0x1c588f,4,48),(0x115a97,4,49),(953,5,5),(1709,5,6),(2289,5,7),(2257,5,8),(2416,5,9),(1908,5,10),(2558,5,11),(2304,5,12),(842,6,6),(2706,6,7),(2094,6,8),(2978,6,9),(1272,6,10),(2064,6,11),(2330,6,12),(873,7,7),(2668,7,8),(2224,7,9),(2506,7,10),(2500,7,11),(1585,7,12),(25456,7,47),(0x66058,7,50),(1760,8,8),(969,8,9),(2317,8,10),(1723,8,11),(1633,8,12),(1771,9,9),(2000,9,10),(1582,9,11),(2449,9,12),(1405,10,10),(2600,10,11),(1940,10,12),(967,11,11),(3380,11,12),(0x296da,11,47),(0x235a7d,11,48),(0x1f02c8,11,50),(1800,12,12),(0x2bcdd,12,24),(0xa0078,12,33),(0x1ab899,12,46),(0x11bc4b,12,50),(0x157080,12,51),(47436,13,32),(0x4ab2d,13,34),(2776,13,39),(47847,13,44),(0x9514d,13,47),(0x57256,13,48),(0x1032e2,13,51),(0x9561c,13,52),(0x140678,14,36),(0x265ac,15,25),(0x194f89,15,36),(0x153019,15,46),(0x24ec0,15,50),(0x69815,15,51),(0x6b9ab,16,25),(27501,16,46),(0x574af,17,47),(0xd9395,24,34),(78114,24,36),(0x9e51a,24,47),(0xe067e,24,48),(0x3485f,24,50),(0x2c896,24,52),(0x3d4d8,25,29),(11256,25,32),(0x2f3a2,25,34),(0x14b7b5,25,47),(0x63482,25,48),(50199,25,50),(0x86d99,25,52),(0x1eaa96,29,36),(0xfeedc,29,46),(21690,31,47),(0x174265,32,36),(0xb2081,32,47),(96135,33,48),(0x265871,34,51),(22610,35,50),(0x1ca6ff,35,51),(0xd6933,36,44),(0x3fec1e,36,47),(0xc6c89,36,48),(0x27a747,36,50),(26469,37,50),(2081,38,50),(0x38333,44,46),(0xfcec8,45,50),(0x16a35e,46,47),(0x39694,46,48),(0x226904,46,50),(0xb33e2,46,52),(0x1e7d1f,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(293,![37,-2,40,-16,0,-27,-32,2,14,14,-33,24,4]),(0x25541,![0,0,3,-2,1,0,2,-2,1,1,-4,2,1]),(1285,![0,4,35,-19,6,-4,21,-23,12,14,-40,25,10]),(4751,![9,8,-8,-17,3,1,12,8,-40,29,0,-2,0]),(447,![30,-39,-15,-4,-29,2,-32,39,-13,-20,25,-40,3]),(914,![7,-7,-28,40,18,7,-11,-8,-22,-10,9,27,29]),(33979,![1,-1,-1,-1,-1,0,-4,4,0,0,0,2,0]),(1484,![14,-12,-8,-5,-10,-3,-40,35,4,-3,-4,19,-2]),(862,![2,-1,18,17,15,1,-2,-16,0,-7,-17,40,14]),(57920,![1,0,1,-2,0,0,-3,1,2,3,-4,4,-1]),(411,![4,14,-14,35,21,-4,-13,-12,6,-15,-4,31,40]),(844,![13,1,-27,-15,25,1,15,-6,-40,40,-6,-1,12])]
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
theorem conclusion : AffineWireTree.Solves t8953 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8953

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve8953 : AffineWireTree.Solves t8953 goal := N8953.conclusion
theorem solve8952 : AffineWireTree.Solves t8952 goal := N8952.conclusion
theorem solve8951 : AffineWireTree.Solves t8951 goal := N8951.conclusion
theorem solve8950 : AffineWireTree.Solves t8950 goal := AffineWireTree.combine t8950 l8950 goal solve8951 solve8952
theorem solve8949 : AffineWireTree.Solves t8949 goal := N8949.conclusion
theorem solve8948 : AffineWireTree.Solves t8948 goal := N8948.conclusion
theorem solve8947 : AffineWireTree.Solves t8947 goal := AffineWireTree.combine t8947 l8947 goal solve8948 solve8949
theorem solve8946 : AffineWireTree.Solves t8946 goal := AffineWireTree.combine t8946 l8946 goal solve8947 solve8950
theorem solve8945 : AffineWireTree.Solves t8945 goal := N8945.conclusion
theorem solve8944 : AffineWireTree.Solves t8944 goal := AffineWireTree.combine t8944 l8944 goal solve8945 solve8946
theorem solve8943 : AffineWireTree.Solves t8943 goal := AffineWireTree.combine t8943 l8943 goal solve8944 solve8953
theorem solve8942 : AffineWireTree.Solves t8942 goal := N8942.conclusion
theorem solve8941 : AffineWireTree.Solves t8941 goal := N8941.conclusion
theorem solve8940 : AffineWireTree.Solves t8940 goal := N8940.conclusion
theorem solve8939 : AffineWireTree.Solves t8939 goal := AffineWireTree.combine t8939 l8939 goal solve8940 solve8941
theorem solve8938 : AffineWireTree.Solves t8938 goal := N8938.conclusion
theorem solve8937 : AffineWireTree.Solves t8937 goal := AffineWireTree.combine t8937 l8937 goal solve8938 solve8939
theorem solve8936 : AffineWireTree.Solves t8936 goal := AffineWireTree.combine t8936 l8936 goal solve8937 solve8942
theorem solve8935 : AffineWireTree.Solves t8935 goal := N8935.conclusion
theorem solve8934 : AffineWireTree.Solves t8934 goal := N8934.conclusion
theorem solve8933 : AffineWireTree.Solves t8933 goal := AffineWireTree.combine t8933 l8933 goal solve8934 solve8935
theorem solve8932 : AffineWireTree.Solves t8932 goal := AffineWireTree.combine t8932 l8932 goal solve8933 solve8936
theorem solve8931 : AffineWireTree.Solves t8931 goal := AffineWireTree.combine t8931 l8931 goal solve8932 solve8943
theorem solve8930 : AffineWireTree.Solves t8930 goal := N8930.conclusion
theorem solve8929 : AffineWireTree.Solves t8929 goal := N8929.conclusion
theorem solve8928 : AffineWireTree.Solves t8928 goal := AffineWireTree.combine t8928 l8928 goal solve8929 solve8930
theorem solve8927 : AffineWireTree.Solves t8927 goal := N8927.conclusion
theorem solve8926 : AffineWireTree.Solves t8926 goal := N8926.conclusion
theorem solve8925 : AffineWireTree.Solves t8925 goal := N8925.conclusion
theorem solve8924 : AffineWireTree.Solves t8924 goal := AffineWireTree.combine t8924 l8924 goal solve8925 solve8926
theorem solve8923 : AffineWireTree.Solves t8923 goal := AffineWireTree.combine t8923 l8923 goal solve8924 solve8927
theorem solve8922 : AffineWireTree.Solves t8922 goal := N8922.conclusion
theorem solve8921 : AffineWireTree.Solves t8921 goal := AffineWireTree.combine t8921 l8921 goal solve8922 solve8923
theorem solve8920 : AffineWireTree.Solves t8920 goal := N8920.conclusion
theorem solve8919 : AffineWireTree.Solves t8919 goal := N8919.conclusion
theorem solve8918 : AffineWireTree.Solves t8918 goal := AffineWireTree.combine t8918 l8918 goal solve8919 solve8920
theorem solve8917 : AffineWireTree.Solves t8917 goal := N8917.conclusion
theorem solve8916 : AffineWireTree.Solves t8916 goal := AffineWireTree.combine t8916 l8916 goal solve8917 solve8918
theorem solve8915 : AffineWireTree.Solves t8915 goal := AffineWireTree.combine t8915 l8915 goal solve8916 solve8921
theorem solve8914 : AffineWireTree.Solves t8914 goal := AffineWireTree.combine t8914 l8914 goal solve8915 solve8928
theorem solve8913 : AffineWireTree.Solves t8913 goal := N8913.conclusion
theorem solve8912 : AffineWireTree.Solves t8912 goal := AffineWireTree.combine t8912 l8912 goal solve8913 solve8914
theorem solve8911 : AffineWireTree.Solves t8911 goal := N8911.conclusion
theorem solve8910 : AffineWireTree.Solves t8910 goal := N8910.conclusion
theorem solve8909 : AffineWireTree.Solves t8909 goal := AffineWireTree.combine t8909 l8909 goal solve8910 solve8911
theorem solve8908 : AffineWireTree.Solves t8908 goal := N8908.conclusion
theorem solve8907 : AffineWireTree.Solves t8907 goal := N8907.conclusion
theorem solve8906 : AffineWireTree.Solves t8906 goal := N8906.conclusion
theorem solve8905 : AffineWireTree.Solves t8905 goal := AffineWireTree.combine t8905 l8905 goal solve8906 solve8907
theorem solve8904 : AffineWireTree.Solves t8904 goal := AffineWireTree.combine t8904 l8904 goal solve8905 solve8908
theorem solve8903 : AffineWireTree.Solves t8903 goal := AffineWireTree.combine t8903 l8903 goal solve8904 solve8909
theorem solve8902 : AffineWireTree.Solves t8902 goal := N8902.conclusion
theorem solve8901 : AffineWireTree.Solves t8901 goal := N8901.conclusion
theorem solve8900 : AffineWireTree.Solves t8900 goal := AffineWireTree.combine t8900 l8900 goal solve8901 solve8902
theorem solve8899 : AffineWireTree.Solves t8899 goal := N8899.conclusion
theorem solve8898 : AffineWireTree.Solves t8898 goal := N8898.conclusion
theorem solve8897 : AffineWireTree.Solves t8897 goal := AffineWireTree.combine t8897 l8897 goal solve8898 solve8899
theorem solve8896 : AffineWireTree.Solves t8896 goal := N8896.conclusion
theorem solve8895 : AffineWireTree.Solves t8895 goal := AffineWireTree.combine t8895 l8895 goal solve8896 solve8897
theorem solve8894 : AffineWireTree.Solves t8894 goal := AffineWireTree.combine t8894 l8894 goal solve8895 solve8900
theorem solve8893 : AffineWireTree.Solves t8893 goal := N8893.conclusion
theorem solve8892 : AffineWireTree.Solves t8892 goal := N8892.conclusion
theorem solve8891 : AffineWireTree.Solves t8891 goal := AffineWireTree.combine t8891 l8891 goal solve8892 solve8893
theorem solve8890 : AffineWireTree.Solves t8890 goal := AffineWireTree.combine t8890 l8890 goal solve8891 solve8894
theorem solve8889 : AffineWireTree.Solves t8889 goal := AffineWireTree.combine t8889 l8889 goal solve8890 solve8903
theorem solve8888 : AffineWireTree.Solves t8888 goal := N8888.conclusion
theorem solve8887 : AffineWireTree.Solves t8887 goal := N8887.conclusion
theorem solve8886 : AffineWireTree.Solves t8886 goal := N8886.conclusion
theorem solve8885 : AffineWireTree.Solves t8885 goal := AffineWireTree.combine t8885 l8885 goal solve8886 solve8887
theorem solve8884 : AffineWireTree.Solves t8884 goal := AffineWireTree.combine t8884 l8884 goal solve8885 solve8888
theorem solve8883 : AffineWireTree.Solves t8883 goal := N8883.conclusion
theorem solve8882 : AffineWireTree.Solves t8882 goal := N8882.conclusion
theorem solve8881 : AffineWireTree.Solves t8881 goal := AffineWireTree.combine t8881 l8881 goal solve8882 solve8883
theorem solve8880 : AffineWireTree.Solves t8880 goal := AffineWireTree.combine t8880 l8880 goal solve8881 solve8884
theorem solve8879 : AffineWireTree.Solves t8879 goal := AffineWireTree.combine t8879 l8879 goal solve8880 solve8889
theorem solve8878 : AffineWireTree.Solves t8878 goal := N8878.conclusion
theorem solve8877 : AffineWireTree.Solves t8877 goal := N8877.conclusion
theorem solve8876 : AffineWireTree.Solves t8876 goal := AffineWireTree.combine t8876 l8876 goal solve8877 solve8878
theorem solve8875 : AffineWireTree.Solves t8875 goal := N8875.conclusion
theorem solve8874 : AffineWireTree.Solves t8874 goal := AffineWireTree.combine t8874 l8874 goal solve8875 solve8876
theorem solve8873 : AffineWireTree.Solves t8873 goal := N8873.conclusion
theorem solve8872 : AffineWireTree.Solves t8872 goal := N8872.conclusion
theorem solve8871 : AffineWireTree.Solves t8871 goal := AffineWireTree.combine t8871 l8871 goal solve8872 solve8873
theorem solve8870 : AffineWireTree.Solves t8870 goal := N8870.conclusion
theorem solve8869 : AffineWireTree.Solves t8869 goal := N8869.conclusion
theorem solve8868 : AffineWireTree.Solves t8868 goal := AffineWireTree.combine t8868 l8868 goal solve8869 solve8870
theorem solve8867 : AffineWireTree.Solves t8867 goal := AffineWireTree.combine t8867 l8867 goal solve8868 solve8871
theorem solve8866 : AffineWireTree.Solves t8866 goal := N8866.conclusion
theorem solve8865 : AffineWireTree.Solves t8865 goal := N8865.conclusion
theorem solve8864 : AffineWireTree.Solves t8864 goal := AffineWireTree.combine t8864 l8864 goal solve8865 solve8866
theorem solve8863 : AffineWireTree.Solves t8863 goal := AffineWireTree.combine t8863 l8863 goal solve8864 solve8867
theorem solve8862 : AffineWireTree.Solves t8862 goal := N8862.conclusion
theorem solve8861 : AffineWireTree.Solves t8861 goal := N8861.conclusion
theorem solve8860 : AffineWireTree.Solves t8860 goal := AffineWireTree.combine t8860 l8860 goal solve8861 solve8862
theorem solve8859 : AffineWireTree.Solves t8859 goal := N8859.conclusion
theorem solve8858 : AffineWireTree.Solves t8858 goal := N8858.conclusion
theorem solve8857 : AffineWireTree.Solves t8857 goal := AffineWireTree.combine t8857 l8857 goal solve8858 solve8859
theorem solve8856 : AffineWireTree.Solves t8856 goal := AffineWireTree.combine t8856 l8856 goal solve8857 solve8860
theorem solve8855 : AffineWireTree.Solves t8855 goal := N8855.conclusion
theorem solve8854 : AffineWireTree.Solves t8854 goal := AffineWireTree.combine t8854 l8854 goal solve8855 solve8856
theorem solve8853 : AffineWireTree.Solves t8853 goal := AffineWireTree.combine t8853 l8853 goal solve8854 solve8863
theorem solve8852 : AffineWireTree.Solves t8852 goal := AffineWireTree.combine t8852 l8852 goal solve8853 solve8874
theorem solve8851 : AffineWireTree.Solves t8851 goal := AffineWireTree.combine t8851 l8851 goal solve8852 solve8879
theorem solve8850 : AffineWireTree.Solves t8850 goal := AffineWireTree.combine t8850 l8850 goal solve8851 solve8912
theorem solve8849 : AffineWireTree.Solves t8849 goal := AffineWireTree.combine t8849 l8849 goal solve8850 solve8931
theorem solve8848 : AffineWireTree.Solves t8848 goal := N8848.conclusion
theorem solve8847 : AffineWireTree.Solves t8847 goal := N8847.conclusion
theorem solve8846 : AffineWireTree.Solves t8846 goal := AffineWireTree.combine t8846 l8846 goal solve8847 solve8848
theorem solve8845 : AffineWireTree.Solves t8845 goal := N8845.conclusion
theorem solve8844 : AffineWireTree.Solves t8844 goal := AffineWireTree.combine t8844 l8844 goal solve8845 solve8846
theorem solve8843 : AffineWireTree.Solves t8843 goal := N8843.conclusion
theorem solve8842 : AffineWireTree.Solves t8842 goal := N8842.conclusion
theorem solve8841 : AffineWireTree.Solves t8841 goal := AffineWireTree.combine t8841 l8841 goal solve8842 solve8843
theorem solve8840 : AffineWireTree.Solves t8840 goal := N8840.conclusion
theorem solve8839 : AffineWireTree.Solves t8839 goal := AffineWireTree.combine t8839 l8839 goal solve8840 solve8841
theorem solve8838 : AffineWireTree.Solves t8838 goal := AffineWireTree.combine t8838 l8838 goal solve8839 solve8844
theorem solve8837 : AffineWireTree.Solves t8837 goal := AffineWireTree.combine t8837 l8837 goal solve8838 solve8849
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
    have v8835 : Valid t8835 x := by
      refine push_valid 38 t8834 ⟨l8834, false⟩ x v8834 ?_
      change 0 ≤ evalLinear l8834 x
      rw [e8834]
      exact hpos 3271 (by decide)
    have e8835 : evalLinear l8835 x = signedMass w 4665 := eval_mask w 4665 l8835 (by decide +kernel)
    have v8836 : Valid t8836 x := by
      refine push_valid 38 t8835 ⟨l8835, false⟩ x v8835 ?_
      change 0 ≤ evalLinear l8835 x
      rw [e8835]
      exact hpos 4665 (by decide)
    have e8836 : evalLinear l8836 x = signedMass w 6968 := eval_mask w 6968 l8836 (by decide +kernel)
    have v8837 : Valid t8837 x := by
      refine push_valid 38 t8836 ⟨l8836, false⟩ x v8836 ?_
      change 0 ≤ evalLinear l8836 x
      rw [e8836]
      exact hpos 6968 (by decide)
    exact solve8837 x (fun j => hw.nonneg _) (weights_mass w hw) v8837
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
