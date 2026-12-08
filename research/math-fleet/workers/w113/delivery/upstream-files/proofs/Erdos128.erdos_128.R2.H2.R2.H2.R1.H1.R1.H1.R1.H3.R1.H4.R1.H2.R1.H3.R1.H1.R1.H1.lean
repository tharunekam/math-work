import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
def t911 := AffineClosure.negative t643 l643
def l911 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t912 := AffineClosure.positive t911 l911
def l912 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t913 := AffineClosure.positive t912 l912
def l913 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t914 := AffineClosure.positive t913 l913
def l914 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t915 := AffineClosure.positive t914 l914
def l915 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t916 := AffineClosure.positive t915 l915
def l916 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,-1,1,-1,1,1]
def t917 := AffineClosure.positive t916 l916
def l917 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,1,1,1,-1]
def t918 := AffineClosure.positive t917 l917
def l918 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t919 := AffineClosure.positive t918 l918
def t920 := AffineClosure.negative t918 l918
def l920 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t921 := AffineClosure.positive t920 l920
def t922 := AffineClosure.negative t920 l920
def l922 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t923 := AffineClosure.positive t922 l922
def t924 := AffineClosure.negative t922 l922
def l924 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t925 := AffineClosure.positive t924 l924
def t926 := AffineClosure.negative t924 l924
def l926 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1]
def t927 := AffineClosure.positive t926 l926
def l927 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t928 := AffineClosure.positive t927 l927
def t929 := AffineClosure.negative t927 l927
def l929 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t930 := AffineClosure.positive t929 l929
def t931 := AffineClosure.negative t929 l929
def t932 := AffineClosure.negative t926 l926
def t933 := AffineClosure.negative t917 l917
def l933 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t934 := AffineClosure.positive t933 l933
def t935 := AffineClosure.negative t933 l933
def l935 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t936 := AffineClosure.positive t935 l935
def l936 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t937 := AffineClosure.positive t936 l936
def l937 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t938 := AffineClosure.positive t937 l937
def l938 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t939 := AffineClosure.positive t938 l938
def l939 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t940 := AffineClosure.positive t939 l939
def t941 := AffineClosure.negative t939 l939
def t942 := AffineClosure.negative t938 l938
def t943 := AffineClosure.negative t937 l937
def l943 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t944 := AffineClosure.positive t943 l943
def t945 := AffineClosure.negative t943 l943
def t946 := AffineClosure.negative t936 l936
def l946 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t947 := AffineClosure.positive t946 l946
def t948 := AffineClosure.negative t946 l946
def l948 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t949 := AffineClosure.positive t948 l948
def t950 := AffineClosure.negative t948 l948
def t951 := AffineClosure.negative t935 l935
def l951 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t952 := AffineClosure.positive t951 l951
def l952 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t953 := AffineClosure.positive t952 l952
def t954 := AffineClosure.negative t952 l952
def l954 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t955 := AffineClosure.positive t954 l954
def t956 := AffineClosure.negative t954 l954
def l956 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t957 := AffineClosure.positive t956 l956
def t958 := AffineClosure.negative t956 l956
def t959 := AffineClosure.negative t951 l951
def t960 := AffineClosure.negative t916 l916
def l960 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t961 := AffineClosure.positive t960 l960
def l961 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t962 := AffineClosure.positive t961 l961
def l962 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,-1]
def t963 := AffineClosure.positive t962 l962
def l963 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t964 := AffineClosure.positive t963 l963
def t965 := AffineClosure.negative t963 l963
def l965 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t966 := AffineClosure.positive t965 l965
def t967 := AffineClosure.negative t965 l965
def t968 := AffineClosure.negative t962 l962
def t969 := AffineClosure.negative t961 l961
def t970 := AffineClosure.negative t960 l960
def t971 := AffineClosure.negative t915 l915
def l971 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t972 := AffineClosure.positive t971 l971
def l972 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t973 := AffineClosure.positive t972 l972
def l973 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t974 := AffineClosure.positive t973 l973
def t975 := AffineClosure.negative t973 l973
def l975 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t976 := AffineClosure.positive t975 l975
def t977 := AffineClosure.negative t975 l975
def l977 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t978 := AffineClosure.positive t977 l977
def l978 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t979 := AffineClosure.positive t978 l978
def t980 := AffineClosure.negative t978 l978
def t981 := AffineClosure.negative t977 l977
def l981 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t982 := AffineClosure.positive t981 l981
def t983 := AffineClosure.negative t981 l981
def t984 := AffineClosure.negative t972 l972
def l984 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t985 := AffineClosure.positive t984 l984
def t986 := AffineClosure.negative t984 l984
def l986 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t987 := AffineClosure.positive t986 l986
def t988 := AffineClosure.negative t986 l986
def t989 := AffineClosure.negative t971 l971
def l989 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,1]
def t990 := AffineClosure.positive t989 l989
def l990 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t991 := AffineClosure.positive t990 l990
def l991 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t992 := AffineClosure.positive t991 l991
def l992 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t993 := AffineClosure.positive t992 l992
def t994 := AffineClosure.negative t992 l992
def t995 := AffineClosure.negative t991 l991
def l995 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t996 := AffineClosure.positive t995 l995
def l996 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t997 := AffineClosure.positive t996 l996
def t998 := AffineClosure.negative t996 l996
def t999 := AffineClosure.negative t995 l995
def t1000 := AffineClosure.negative t990 l990
def l1000 : Linear 13 := ![-1,1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1001 := AffineClosure.positive t1000 l1000
def l1001 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t1002 := AffineClosure.positive t1001 l1001
def t1003 := AffineClosure.negative t1001 l1001
def t1004 := AffineClosure.negative t1000 l1000
def t1005 := AffineClosure.negative t989 l989
def l1005 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t1006 := AffineClosure.positive t1005 l1005
def t1007 := AffineClosure.negative t1005 l1005
end W113Vega13.C08

namespace W113Vega13.C08.N919
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t919
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t919.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x12df1e7c4acb4a1b6c,0x1000100121100,[.raw 2 0x1fdf75f 25 0x13002143614340f320f2c012b2823081e0e1d021b040d2d15]⟩,⟨2,0x12350ea06d95376544,0x1001000110002,[.raw 2 0x1f7f5ff 20 0x13702012902260a214c1f0a1a0a160a1301a50f]⟩,⟨2,0x340c3c80f28d6e67e,0x1101021010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x988c35e74c7ba266,0x1201011010001,[.raw 2 0x1f75dfd 8 0x13202012f020104]⟩,⟨2,0xabe1b78da860ed61e,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,0x44ca1c908d1ba9850,0x1001010210001,[.raw 2 0x1f77dfd 14 0x1370132012706012f0206020106]⟩,⟨2,0x25f9397273bc3d66a,0x1021011010011,[.raw 2 0x1f75df5 31 0x6e34193301872c012b012802261421361d14190a151414140d01d219012f02]⟩,⟨2,0xb52dd49ef0057fd36,0x2010010000111,[.raw 2 0x3df7fd5 10 0x12c020131012f012d06]⟩,⟨2,0xe61b3d0f26c6582e,0x1020010000111,[.raw 2 0x1ff7fd5 26 0x12c02193555343c2f012801260a200a1e2c1d141c0a1401a015]⟩,⟨2,0x2c3e5835d87bf4310,0x110110001112,[.raw 2 0x35d7f57 26 0x2933702de36102b012a02841f0a160a12018c1005bc11012e02]⟩,⟨2,0x1bb3ef81105672ff8,0x110111201110,[.raw 2 0x35d5f57 22 0x12902260a210a1f421e0a1a0a160a1301a511013702]⟩,⟨2,0x390d7e715145624be,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020131012f012e06]⟩,⟨2,0x62e62c42ce9325e8,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,0x3138134f0c4941d4,0x2001101111000,[.raw 2 0x3f5d57f 10 0x12d020131012f012c06]⟩,⟨2,0x2b6821f68011b6d2a,0x121101111000,[.raw 2 0x375d57f 26 0x193555343c2f012801260a200a1e2c1d141c0a1401a015012c02]⟩,⟨2,0x11eac82c3e3031374,0x1002000110001,[.raw 2 0x1fff5fd 8 0x137020136020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t919.length) := [(0xa683cb6c9d0bd833c,1,14),(0xb9d422d41a0f5e7d8,3,43),(0x682d02dcac6cfc7dc,13,13),(0x16309d4d54bb64414,13,29),(0x4c5e2ed403da61ef0,13,47),(0x594e8f6f6bc92171a,13,51),(0x2a464272619356e86,13,54),(0x8cd11abbb82be32a8,14,29),(0x155b1486c72c3782e2,14,44),(0xe636e3b3078b21772,14,48),(0x157f3cec85fd92e46,15,44),(0x3d4c11fc0d15c1ef44,16,35),(0x4a7c867604fe6ed0,16,43),(0xcd7ce1236c802af62,16,44),(0xe0fc161df072d9a2a,16,47),(0x9b55b7d1ad215c438,16,51),(0xa43c3456d1b35fa1e,16,54),(0x134f8488256d09e154,17,48),(0x1ba27b1098c5d4b7c6,17,53),(0x18686e39b7bbfe0a6,18,53),(0x173e38d003c678082,18,54),(0xc336a4fb008e20fe8,19,54),(0x11d9ea37a54c3d52bc,19,55),(0x19c7afeeefe96f4e48,20,44),(0x3e7c2c78ed01443c4,20,52),(0x16cbede836ffca4e0c,20,54),(0x574ae852b978a533c,22,29),(0xf06378bff2d8f7ac8,22,44),(0x1d3ca52e04c40f0c94,22,52),(0xce5d07b551c7637ac,22,54),(0x3e1895a06c5315580,23,54),(0x9df5c6e18c47ca5e8,24,51),(0x1a6663ebd0a43dc44,25,29),(0x45e1af105e5c06508,25,47),(0x478e2033df75857216,25,55),(0xf4c2be4cb07e657d8,26,44),(0x23ce4daaa0345453d0,26,45),(0x29a60aa7542df25e42,27,45),(0xd87e39b65dc81dafc,27,48),(0x16ed39e3968e6d60c,28,29),(0x9a25c4dd66d34b138,29,29),(0x15c3b352741de84554,29,30),(0x8db3f7e1af27f2144,29,31),(0x1fda851c5f3a7c5fc,29,43),(0x16768a4acf3b484600,29,52),(0x3dfdef2c7ae5e5e54,31,44),(0x81f58bdc3fd5e1f06,31,48),(0xb53ba0011d158984a,31,49),(0x1e5070aeb3448906ae,31,50),(0xd41bf50899f057332,31,54),(0x808bd840a967fb258,31,55),(0x2bfa0d69669a7f0ef2,32,45),(0x189ab717a7039ff6c4,33,44),(0x3c41133b13bc482b0,33,48),(0x5bf06b6a2cbb77056,33,54),(0x101ebc0f7409a4854,36,43),(0x3deb6c0aa5fb3184c,38,55),(0x27fcdaa4b92afe70b,40,51),(0x22bcdbc5f744abe5,40,52),(0x1a20a589142e2ea47,40,54),(0x11dc90613061c94c1,41,51),(0x43cbf749cbb133b59,41,55),(0x179a68e498bba5b80,42,52),(0x330e453ad21e79825,42,54),(0x6afafd610a3a0eb42,43,44),(0x5e7565d059b629ffd,43,45),(0xaf3d9169fe355f9a5,43,47),(0x38a140fffc9728894,43,50),(0x44632e85c6150e679,43,54),(0x545f6b1ac339bc52a,43,55),(0xd86d5e7b8b851e45c,45,53),(0x33dea09398238e75db,49,50),(0x33a934dd1760ead227,49,51),(0x1d68d0643400d52205,49,55),(0x15bd241ed8b0a3ba80,51,51),(0x15bb5d739f7c24551e,51,54)]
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
theorem conclusion : AffineWireTree.Solves t919 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N919

namespace W113Vega13.C08.N921
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t921
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t921.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xe3b645da7020abab7356c,0x1001020110001,[.raw 2 0x1f7f5fd 11 0x1938012b012a1907013702]⟩,⟨2,0x208a580f492b0d8e866b96,0x1001002110001,[.raw 2 0x1f7f5fd 6 0x12e02013702]⟩,⟨2,0x1c3bf38f8738cdb2b330ba,0x1000100121100,[.raw 2 0x1fdf75f 25 0x130020f3805360534012b0a23081e081d021b060e040d1e15]⟩,⟨2,0x259834b5ab1e4a714b93e4,0x1001001210001,[.raw 2 0x1f7ddfd 24 0x12e02019636192f062b012901fa22781e0a1a3c1003c211]⟩,⟨2,0x285c2209c51383cb24c0de,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x23d55c6f1b7668ededf650,0x1020010000111,[.raw 2 0x1ff7fd5 26 0x12c02193555343c2f012801260a200a1e2c1d141c0a1401a015]⟩,⟨2,0x3d38147b4d327daa960ff8,0x1001010211000,[.raw 2 0x1f77d7f 21 0x138020a2f052e052c0221021e021b021902130a11]⟩,⟨2,0xef5b7a68b889426891fee,0x1001001110002,[.raw 2 0x1f7d5ff 25 0x12e020f3819360f2f142c012b0a22121f0613021202103215]⟩,⟨2,0x84259504c6feb2794b638,0x1001010210001,[.raw 2 0x1f77dfd 17 0x1938012b012a19070137012f012e020108]⟩,⟨2,0x16646550314068dd2dbfd0,0x1001001210011,[.raw 2 0x1f7ddf5 27 0x12e02010432381932642f192c012b01290a1f141e0a1b0a186415]⟩,⟨2,0x63ed0da5603ce2094ade4,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x17f8f96f018eb4b29ec742,0x110121001110,[.raw 2 0x35ddf57 11 0x137021938012b012a1907]⟩,⟨2,0x536c2b225402653927d2e,0x110110001112,[.raw 2 0x35d7f57 25 0xf3819360f2f142c012b0a22121f0613021202103215012e02]⟩,⟨2,0xb9f2aa9de2bd00530cd3a,0x110101201100,[.raw 2 0x35ddf5f 42 0x137012f012e0603db3803c236193503902c172b032a06a0220a1d02fc190a160a1401aa131e100af81b]⟩,⟨2,0x153f3030aec1575a664e6,0x110110201100,[.raw 2 0x35d7f5f 27 0x32381932642f192c012b01290a1f141e0a1b0a186415012e020104]⟩,⟨2,0xa27d83038193f4451dd26,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x19f81b5071942bd4cdd68c,0x121101010001,[.raw 2 0x375ddfd 40 0x19381932322f192e192d192c012b01260a1f1e1d0a1b4b1701380137012f012d022c02230201020f]⟩,⟨2,0x496a5c07b40bb0a91cd0,0x1021011010001,[.raw 2 0x1f75dfd 31 0x19384b341932322f192e192d642c012b01260a1f1e1d0a1b4b19012f020104]⟩,⟨2,0x1b191a970aec96b803ccea,0x1020010101100,[.raw 2 0x1ff775f 27 0x134012f012c0601290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x3e084d4692fc7f7b8f9da,0x110101020101,[.raw 2 0x35ddfdd 38 0x1fa320293307d2f7d2e01fa2c072b012a012601a0203c1f6e1d641b0a0e04a61b0138020104]⟩,⟨2,0x32e27897047466f0c7bb1e,0x1000100211100,[.raw 2 0x1fdfd5f 17 0x1300205380a2f021f021d0419020e050d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t921.length) := [(0x11d372e7d92f6cbf67318e,1,38),(0x19b611a4213f1d0fe3600e,3,43),(0x2be96f8510153140624382,9,38),(0x21b9ce13a40cb43969f8ba,12,43),(0xaf0ac3006daeb2dfdd58c,13,14),(0xf8c96df86a29e0ebcf5d8,13,31),(0x486b253b1d839634b09850,13,51),(0x1e60d1996e698ff3caabd0,14,14),(0x1c87d792c9b13c12f7150c,14,16),(0x174286a03d469180ec3dec,14,19),(0x7694baa6cc33881347e4e,14,43),(0x29fe91bb81e64433525d5a,14,44),(0x33ef228ac49461c543c650,15,47),(0x4ee95b83becca705371a5a,16,44),(0x35fea3de628d3b92f7e256,16,53),(0x7ed2ec995ca94e6c49988,17,17),(0x5e1ba7b288491dc50deb2,18,43),(0xdc29f237b658fc703b63a,18,49),(0x216fc95ed546c8b06658de,18,51),(0x4635a7627b9dc7f1e060ac,18,53),(0x4fbc6c42868d9bd2544308,19,53),(0x14d827cea841c61192792c,20,30),(0x2b3071d7a2f790e8b20f8,20,32),(0x24f6f37fa5d9bbce1b35a8,20,35),(0x3b2d5ced1fbda980bc235c,20,53),(0x282b30a146f2d844bd8b5e,20,54),(0x322d3ef70f51392ae63bc0,21,29),(0x2a9112b215efee73b577b8,21,45),(0x3a9e4596e8e58e2d56ff6,21,56),(0xa8a2e08c19090787f01bbc,22,44),(0x120d2e8feefec4f210694a,22,53),(0x385523c932b7b86b785e46,22,56),(0xf89f8d4606908830c61cc,25,29),(0x23b81a73f4d8dc47cdc962,25,45),(0x93feb168050c302d8b3678,25,46),(0x25af4ea438821e555c1dc2,26,56),(0x1e5de38562382e0b4e5fa8,27,27),(0x4590779ad3c49d4bf75b20,27,29),(0x7967209251a4dee4e11e8,27,30),(0xa02ad1700eb60d2cc2e88a,27,45),(0x2e4e3e8b7a6c7c0289d4a0,29,29),(0x48f58b10b1874c77b830e0,29,30),(0x4b93e35160a3f7c5ae738,29,31),(0x1522c621d4e76d000ec750,29,43),(0x884be9cda24441d6b506,30,45),(0x10ab3df305b277a98c922a,30,54),(0x46727dd7aa5d032141264,31,31),(0x33fc1e8c89a61b5942370,31,40),(0x17b84d73bff958c245c03a,31,50),(0x197ca50f4b582ce517d7ac,31,55),(0x251b8f7694c0c72384d970,32,51),(0x4668d6e73de3cd737c9a,35,38),(0x3025faea9f9e7d354bb6e,35,41),(0x557e1e57b650e0b2c1677,38,46),(0x18ffcbfba02118989d1758,38,47),(0x3279faee60245cadae2da,40,44),(0x587a8ac9d4db8b50f5e20,40,47),(0xc05a279edab6b0a550203,40,51),(0xf00760cb9cc07cc0b3114,41,47),(0x127e58ec088ddd57f35296,41,56),(0xb55c50deedcacca15aae7,42,44),(0x6674d2627afd925de209f,42,46),(0x365f08723a66f9772770,42,52),(0x1424158ab10e6f6a737f91,42,56),(0x1a5f3733a8701781254eb5,43,44),(0x14389369b0a98bb56dda78,43,45),(0x1541962d4f75a41a26dc5a,43,47),(0x273284b7f6bd1439eae15,43,53),(0x2470548140ba41404068e3,43,56),(0x45db3960541a5d797d7f85,44,53),(0xdf9f92e74ede18795b09b,53,53)]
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
theorem conclusion : AffineWireTree.Solves t921 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N921

namespace W113Vega13.C08.N923
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t923
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t923.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x212eb,0x1101001010021,[.raw 2 0x177ddfd 6 0x13902012702]⟩,⟨2,1927,0x2101001010011,[.raw 2 0x377ddf5 27 0x139020a34282f1e2d412c0128052705250a24021f081e0c184617]⟩,⟨2,90252,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x139020132012f012706]⟩,⟨2,0x39b11,0x1000100121100,[.raw 2 0x1fdf75f 25 0x13002143614340f320f2c012b2823081e0e1d021b040d2d15]⟩,⟨2,55658,0x1101001210001,[.raw 2 0x177ddfd 33 0x55391935019132782f01912e012b022a012801aa230a2018130a1202d419012702]⟩,⟨2,0x272e9,0x1001002110001,[.raw 2 0x1f7f5fd 6 0x12e02013702]⟩,⟨2,5033,0x120101010011,[.raw 2 0x37dddf5 42 0x1fa3901c83401c82f192d01fa2c0b2b012803c2240a206e1e01c81d0a10048d190134012f012c020908]⟩,⟨2,0x1cb00,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,43060,0x2010010000111,[.raw 2 0x3df7fd5 25 0x12c020a39053405320a2f0a2d021e021d0218021202101415]⟩,⟨2,0x1a4dd,0x121101010001,[.raw 2 0x375ddfd 36 0x7d347d3202932f01962d7d2c072b01280126781d3c1b0a0e02c5170134012f012c020108]⟩,⟨2,46116,0x110112001110,[.raw 2 0x35d7f57 6 0x13702012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t923.length) := [(8082,0,0),(14083,0,1),(14309,0,2),(15796,0,3),(15003,0,4),(14948,0,5),(15554,0,6),(14822,0,7),(15153,0,8),(15820,0,9),(16250,0,10),(14720,0,11),(15401,0,12),(7916,1,1),(15496,1,2),(14583,1,3),(14706,1,4),(15607,1,5),(15201,1,6),(15469,1,7),(15560,1,8),(15113,1,9),(14831,1,10),(15481,1,11),(14934,1,12),(0x150ce1,1,46),(0x16c907,1,47),(0x8d0f1,1,50),(7862,2,2),(15561,2,3),(14620,2,4),(15128,2,5),(15070,2,6),(15494,2,7),(14962,2,8),(14943,2,9),(14919,2,10),(15509,2,11),(15641,2,12),(8248,3,3),(14989,3,4),(14305,3,5),(14787,3,6),(14789,3,7),(14163,3,8),(15190,3,9),(15462,3,10),(14818,3,11),(16252,3,12),(7915,4,4),(15455,4,5),(15024,4,6),(15817,4,7),(15393,4,8),(14701,4,9),(14624,4,10),(15706,4,11),(15258,4,12),(7720,5,5),(15128,5,6),(15144,5,7),(15491,5,8),(15021,5,9),(14742,5,10),(15188,5,11),(14473,5,12),(7646,6,6),(14621,6,7),(15289,6,8),(15639,6,9),(15586,6,10),(14650,6,11),(14712,6,12),(7732,7,7),(14997,7,8),(14468,7,9),(14170,7,10),(15520,7,11),(15165,7,12),(7794,8,8),(15211,8,9),(14972,8,10),(15022,8,11),(14286,8,12),(7885,9,9),(16045,9,10),(14489,9,11),(14703,9,12),(0xdd4bb,9,44),(0x3675c9,9,45),(0x4261a,9,48),(8198,10,10),(14188,10,11),(14907,10,12),(7765,11,11),(15187,11,12),(8034,12,12),(0x25638,12,43),(0x1a920,13,47),(56181,13,57),(0x19e66,15,47),(0x51094,18,35),(19848,18,43),(0x4756c,18,52),(0x3c7e1,19,57),(27608,20,54),(0x5bd08,21,57),(0x7142b,22,44),(20979,22,57),(0x2692c,23,52),(83291,24,26),(0x37b3d,24,48),(0x7823d,25,29),(0x443d1,25,44),(0x109d23,25,47),(0xdf4d4,25,51),(0x9913f,25,52),(54677,26,47),(81200,26,57),(98211,27,48),(0x66575,27,52),(0x1b4d8,28,47),(0x2b526,28,54),(0x1a949,29,29),(30490,29,43),(0x979a7,29,44),(0x12d95d,29,47),(0x1146b0,29,50),(0xc2bb8,29,51),(0x4067c,29,54),(85502,30,47),(4092,31,43),(0x278d3,31,52),(0x72d3f,31,54),(0x3d671,31,55),(0x6c3bc,33,47),(0x25cb0,33,54),(0x214d6,33,57),(0x2bea2f,34,35),(0x2b8535,34,44),(0xe1ea6,34,57),(0x18d4b,35,36),(0x18e41,35,40),(0x113704,35,50),(3847,36,43),(5847,38,54),(21067,39,50),(1654,40,43),(6821,40,44),(12805,40,54),(25205,43,45),(30197,43,47),(6419,43,48),(73830,43,50),(75528,43,55),(0x505ac,44,44),(0xb5cb5,44,50),(0x3f1e7,44,51),(0xa6147,44,52),(0x24378,44,54),(0xf238a,45,54),(0x1ae6cf,46,48),(0x90be6,47,49),(0xa5170,50,52),(0x19539,50,55),(86613,51,54),(0x26c2a,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(692,![1,2,-40,-1,-8,5,-22,9,0,-6,12,9,8]),(438,![28,-17,-6,26,-22,-14,13,-23,-9,26,40,-23,8]),(217,![12,14,-14,27,-4,-3,40,14,-7,-32,2,14,-26]),(1951,![2,11,-17,-39,-4,19,18,-11,28,19,14,-11,-40])]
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
theorem conclusion : AffineWireTree.Solves t923 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N923

namespace W113Vega13.C08.N925
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t925
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t925.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x49022,0x1000100121100,[.raw 2 0x1fdf75f 27 0x130020a3a05390a3605340a32052c0a230420081d0619020d1917]⟩,⟨2,25838,0x1001001210001,[.raw 2 0x1f7ddfd 24 0x12e02019636192f062b012901fa22781e0a1a3c1003c211]⟩,⟨2,80830,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x2e5b5,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,35080,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13902012e020b020106]⟩,⟨2,27736,0x1101021010011,[.raw 2 0x177ddf5 6 0x13102013902]⟩,⟨2,79458,0x110110201110,[.raw 2 0x35d7f57 24 0x19636192f062b012901fa22781e0a1a3c1003c211012e02]⟩,⟨2,79852,0x121101010001,[.raw 2 0x375ddfd 34 0x7d397d3201962f01962d072b01280126781d0a1b3c0e02c5150134012f012c020108]⟩,⟨2,17491,0x110110201100,[.raw 2 0x35d7f5f 30 0x193a6439193664327d2f012b012932221e1e0a180a1001e117012e020104]⟩,⟨2,12233,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,36118,0x110010002111,[.raw 2 0x35f7fd5 6 0x13a02012d02]⟩,⟨2,75187,0x110010001112,[.raw 2 0x35f7f57 11 0x13a02192d012b012a1907]⟩,⟨2,24830,0x1201011010001,[.raw 2 0x1f75dfd 8 0x13202012f020104]⟩,⟨2,16429,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t925.length) := [(6225,0,0),(12246,0,1),(12393,0,2),(12289,0,3),(12468,0,4),(12178,0,5),(12502,0,6),(12250,0,7),(12256,0,8),(12466,0,9),(12135,0,10),(12277,0,11),(12332,0,12),(5902,1,1),(12215,1,2),(12391,1,3),(12128,1,4),(12142,1,5),(12372,1,6),(12268,1,7),(11980,1,8),(12732,1,9),(12761,1,10),(12433,1,11),(12586,1,12),(0x3ab74,1,14),(4095,1,42),(0x5e7e8,1,49),(0xc7341,1,50),(0x2bb6bc,1,54),(0x1ee2e6,1,55),(5762,2,2),(12310,2,3),(12227,2,4),(12630,2,5),(11969,2,6),(12408,2,7),(12266,2,8),(12049,2,9),(12667,2,10),(12441,2,11),(12462,2,12),(0x44d56,2,45),(0xe2b0e,2,47),(6142,3,3),(12303,3,4),(12316,3,5),(12259,3,6),(12308,3,7),(12342,3,8),(12255,3,9),(12313,3,10),(12319,3,11),(12274,3,12),(6195,4,4),(12206,4,5),(12410,4,6),(12232,4,7),(12210,4,8),(12492,4,9),(12339,4,10),(12365,4,11),(12370,4,12),(6036,5,5),(12410,5,6),(12210,5,7),(12158,5,8),(12609,5,9),(12454,5,10),(12334,5,11),(12348,5,12),(6100,6,6),(12340,6,7),(12320,6,8),(12136,6,9),(12335,6,10),(12303,6,11),(12278,6,12),(6122,7,7),(12251,7,8),(12412,7,9),(12456,7,10),(12366,7,11),(12292,7,12),(6051,8,8),(12589,8,9),(12653,8,10),(12437,8,11),(12437,8,12),(5905,9,9),(12011,9,10),(12185,9,11),(12116,9,12),(5936,10,10),(12156,10,11),(12106,10,12),(6135,11,11),(12218,11,12),(6079,12,12),(53134,14,51),(0x47926,14,58),(0xe082a,16,35),(21374,16,43),(0x3b997,16,58),(0x23dbb,17,48),(7116,18,43),(82162,18,58),(0x2e8b9,20,44),(9140,20,58),(0x6c313,23,52),(0x5c18e,24,45),(0x65d79,24,47),(0x2fcc2,25,25),(0x2a0ff,25,29),(71999,25,44),(0xd54bd,25,47),(0x7e029,27,45),(56040,27,51),(0x2d8c9,29,29),(0x39c46,29,34),(0xba680,29,36),(19384,29,40),(55668,29,44),(0x28593,29,52),(0x79ee7,29,57),(0x9fb84,29,58),(48682,31,52),(75402,31,58),(6255,34,43),(0xc3b29,35,36),(0x16842c,35,45),(0x201615,35,51),(3731,36,43),(0x135ff5,36,52),(41263,37,58),(0x13853f,39,44),(54717,40,58),(24125,43,44),(2516,43,50),(48839,43,51),(0x10469b,44,44),(17583,44,51),(0x15391e,44,52),(0xc854a,44,54),(0xb0b09,44,57),(0x481f7,44,58),(0x54fb8,45,58),(0x8e298,46,50),(0x443e4,47,48),(0xd1b83,47,55),(0x11e8fd,47,57),(0x152032,47,58),(0x2e1b5,48,48),(0x454af,48,53),(0x88209,48,54),(0x3afcb,48,55),(0x5c17f,48,56),(0x89b1d,50,51),(0x3b9df,50,58),(0xc37bc,51,52),(0xed61f,52,54),(0xee9e1,52,57),(0x19139,53,56),(0x7e408,54,55),(55636,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(301,![11,1,-40,-2,2,15,-15,4,1,-16,11,5,3]),(81806,![0,0,1,0,0,0,2,-3,-2,-3,-2,4,4]),(235,![3,-40,-10,2,-10,-19,4,-10,-28,34,39,14,16])]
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
theorem conclusion : AffineWireTree.Solves t925 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N925

namespace W113Vega13.C08.N928
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t928.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x31e17cebd2c0dee6a30,0x2110010000111,[.raw 2 0x35f7fd5 10 0x131012f012c06012d02]⟩,⟨2,0x5970c72a23132e31cc,0x2010010000111,[.raw 2 0x3df7fd5 10 0x12c020131012f012d06]⟩,⟨2,0xb7e6f0d8441aea5bf5c,0x1000100121100,[.raw 2 0x1fdf75f 31 0x130020f3c0f3b0537193619340f32022b3c23061f081e161d0a0e0a0d501b]⟩,⟨2,0x1139a6a4e1ab16c5358,0x2101101110000,[.raw 2 0x375d5ff 14 0x13a0131012f060133012f012c06]⟩,⟨2,0x5fc658fe7421f5da5bc,0x2101101111000,[.raw 2 0x375d57f 10 0x131012f012d06012c02]⟩,⟨2,0x4da0f1689480a23a5c0,0x1001002110001,[.raw 2 0x1f7f5fd 6 0x12e02013702]⟩,⟨2,0x6e35552673482a40060,0x1020010000111,[.raw 2 0x1ff7fd5 30 0x12c02193c19357334732f192d03260a20141e421d321c0a140a0d02a219]⟩,⟨2,0x1fe52b9a9c69802af0c,0x1001010111020,[.raw 2 0x1f7757f 6 0x13c02013802]⟩,⟨2,0x377e4f5415b00165494,0x1001001210001,[.raw 2 0x1f7ddfd 24 0x12e02019636192f062b012901fa22781e0a1a3c1003c211]⟩,⟨2,0xb408d2048faed68b8,0x1001010210011,[.raw 2 0x1f77df5 15 0x193c012b012a19070137012f012e06]⟩,⟨2,0x13885a51978db488c68,0x110010021111,[.raw 2 0x35f7f55 31 0x373c19370a360535282f052c042b06200a1f021e020f140e020d3c1b013a02]⟩,⟨2,0xe940ea8cb821aedf50,0x1001020111010,[.raw 2 0x1f7f577 28 0x13c0201af3b7d3a19380196327d2f062b0126781f0a123c0e02c515]⟩,⟨2,0x457960244c4dfa69c58,0x110112001110,[.raw 2 0x35d7f57 6 0x13702012e02]⟩,⟨2,0xb8fc150fbd79a81888,0x121101010001,[.raw 2 0x375ddfd 39 0x7d397d3201962f01962d072b01280126781d0a1b3c0e02c515013c0137012f012d022c0223020d]⟩,⟨2,0x4bf35776ba787af1e4,0x110101020101,[.raw 2 0x35ddfdd 11 0x1938012b01261907013c02]⟩,⟨2,0xb5c581f6f5f9a67014,0x110110201110,[.raw 2 0x35d7f57 24 0x19636192f062b012901fa22781e0a1a3c1003c211012e02]⟩,⟨2,0x547059207ff8da25a8,0x110101200101,[.raw 2 0x35ddfdd 28 0x193b3238193202c52f02c52e0b2b152a64206e1f0a1e04d815013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t928.length) := [(0x39b712a749844797594,3,40),(0x12457d1dc55000a9ada,13,29),(0x8818bb98825876c0490,13,47),(0x11402180a9e2aeaf9ed8,13,60),(0x27e2766c38a2949e9524,14,44),(0x21b13408b721c2af2cec,14,47),(0x8bd10209f30485da6fc,14,50),(0x9a7db204d7c7b4c227c,14,60),(0xb1e4e221b645a297c2,16,43),(0x9ea4ee3da0f140018,18,50),(0x46200fdcfa88ed2cc40,19,52),(0x7a10034faf4b206eb8e,20,54),(0xd9abe3f11f9d68d1d64,21,60),(0x21f44587e481c2e9da2,22,29),(0x13396aac0679c68bf598,22,44),(0xe46c97d731f212720a0,22,60),(0x3d03fb47b557f720444,24,52),(0x7bed56115c6e487e958,25,29),(0xf72583fc039705eef10,25,44),(0x865ede727a17a3a45e0,25,60),(0xdcf21f854daf6ede3ac,26,47),(0xa2d3c17790fc4e5cb58,26,52),(0x6138e0f09d158e830fc,27,29),(0x8fe79aa921fb04b414,27,44),(0x6d49eb69f26a193410c,27,45),(0x23883a8957c8c12c58c,27,52),(0x1594e1e268af397a668c,27,58),(0x95ea4975aed041848dc,29,29),(0xda0dbcbc06f09ee4c54,29,31),(0x335a88e1a13edd49a2f4,29,35),(0x363fdd0f9f45291ab1,29,40),(0xa6d37cfe94b7e147c1,29,43),(0x21a042a3656fdfbca811,29,50),(0x86a059ea9429420fda5,29,60),(0x1bb657fbf77b42305e,30,43),(0x6662d3b200379c33004,30,52),(0xae421fdd0554dd7db52,30,54),(0x4f0d37937637d30f8a,31,43),(0x78ab6b312b38732e058,31,47),(0x51efd7aadc0a39c8530,31,50),(0xc241aa40f48a040987c,31,52),(0x102e832f0f1e173203e0,32,54),(0x53c3848414e36b5ed20,32,58),(0x1ba39c3162b78548b80,33,52),(0x46596703022ce295acc,33,54),(0x379ceddc371dba012f4,35,40),(0x15bcec265521f031922c,35,44),(0x18482fff8e45a5068598,35,50),(0x1786ee6d4717ae6c0320,35,58),(0x1827746e22b711f567e,36,43),(0x5fdcbc38e4c2bd585c,38,47),(0x18ca906ff251d828b72,39,43),(0x1fd0c55301d9207351a0,39,52),(0x2327d0723bb80cc29439,39,54),(0x1a8b4e45a6603382cd,40,43),(0x362667421e0f936ace,40,51),(0x38741a161a2065a9a66,41,47),(0x1a7c1ff20887534f4b2,41,60),(0x587f4c4742c05dae4,43,43),(0x4597ae2598448baeae2,43,44),(0x3d67d3cbacfd6cebb35,43,45),(0x38755efa5e8299c7cff,43,47),(0x256034d960feb4840f6,43,60),(0x1f397603a0c859097718,45,59),(0x557013cf66c33bd1e120,46,58),(0x364b19151fe0a673cfc0,48,53),(0x1d9581875eb3f45fd3a0,48,55),(0xfca799860e52b2436de,50,50),(0x45dc272dbb8473a018fe,50,51),(0xadd7a833174de81dfe8,51,59),(0xa701209eb956440f4d6,53,53),(0x4ad296ed5bdc0370c6a,53,58),(0x8ef990f02b40bbebde4,54,57),(0x1198871abe703272d466,55,55),(0x1243215b93727c290604,57,59)]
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
theorem conclusion : AffineWireTree.Solves t928 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N928

namespace W113Vega13.C08.N930
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t930
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t930.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4dc22,0x1000100121100,[.raw 2 0x1fdf75f 31 0x130020f3b1437283619340f32022b5a23061f021e161d0619040e100d5f1b]⟩,⟨2,76920,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,82928,0x1020010000111,[.raw 2 0x1ff7fd5 26 0x12c02193555343c2f012801260a200a1e2c1d141c0a1401a015]⟩,⟨2,3665,0x1101021010011,[.raw 2 0x177ddf5 6 0x13102013902]⟩,⟨2,37440,0x2010010001111,[.raw 2 0x3df7f55 10 0x12c020304013a020b04]⟩,⟨2,52970,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13902012e020b020106]⟩,⟨2,0x23b60,0x1001010111012,[.raw 2 0x1f77577 8 0x133022204013c02]⟩,⟨2,35870,0x1001002110001,[.raw 2 0x1f7f5fd 6 0x12e02013702]⟩,⟨2,32072,0x1001001210001,[.raw 2 0x1f7ddfd 24 0x12e02019636192f062b012901fa22781e0a1a3c1003c211]⟩,⟨2,5392,0x110210001111,[.raw 2 0x35f7f55 25 0x143d14360f2c012b1e22101f081d021602101e033c15013a02]⟩,⟨2,90303,0x110110201110,[.raw 2 0x35d7f57 24 0x19636192f062b012901fa22781e0a1a3c1003c211012e02]⟩,⟨2,0x1cba4,0x121101010001,[.raw 2 0x375ddfd 40 0x1af3c01963632341932322f01962e192c062b0628052601961d0a1803f4190134012f012c020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t930.length) := [(686,0,0),(2487,0,1),(2690,0,2),(1569,0,3),(1056,0,4),(1427,0,5),(1096,0,6),(2171,0,7),(1381,0,8),(1318,0,9),(2157,0,10),(874,0,11),(1425,0,12),(741,1,1),(2047,1,2),(1548,1,3),(2051,1,4),(1894,1,5),(701,1,6),(1924,1,7),(1000,1,8),(1383,1,9),(2002,1,10),(287,1,11),(2114,1,12),(0x546bd,1,50),(1045,2,2),(1571,2,3),(1440,2,4),(1650,2,5),(1312,2,6),(1579,2,7),(958,2,8),(876,2,9),(1979,2,10),(956,2,11),(2671,2,12),(905,3,3),(1579,3,4),(1814,3,5),(1837,3,6),(1814,3,7),(1826,3,8),(1829,3,9),(1820,3,10),(1841,3,11),(1840,3,12),(0x180ef3,3,35),(76975,3,43),(0x330180,3,44),(0x1f0222,3,47),(0x2a29b1,3,50),(0x2f85eb,3,52),(0x7f3a0,3,53),(0x1d34ff,3,54),(0x41d365,3,55),(0x85e12,3,59),(0x48c84,3,61),(1110,4,4),(1193,4,5),(2716,4,6),(1009,4,7),(2637,4,8),(2136,4,9),(797,4,10),(3130,4,11),(633,4,12),(1233,5,5),(1405,5,6),(2205,5,7),(1277,5,8),(2005,5,9),(2232,5,10),(1147,5,11),(1785,5,12),(1172,6,6),(1147,6,7),(3149,6,8),(2540,6,9),(731,6,10),(2434,6,11),(1497,6,12),(1282,7,7),(435,7,8),(1157,7,9),(2786,7,10),(1653,7,11),(1770,7,12),(1716,8,8),(2499,8,9),(308,8,10),(3393,8,11),(1601,8,12),(1253,9,9),(1095,9,10),(2810,9,11),(1291,9,12),(1506,10,10),(825,10,11),(2008,10,12),(1320,11,11),(877,11,12),(0x77412,11,51),(1583,12,12),(14379,16,51),(15274,18,43),(50656,19,51),(0xa32e5,24,47),(0x405d9,25,52),(0x2499a,25,54),(0x51226,26,47),(0x50462,26,52),(0x4c7b0,27,52),(0x1eeb2,29,31),(0x13ddef,29,35),(18388,29,43),(0x8d1d3,29,54),(2246,30,54),(0x30bfa,31,44),(88033,31,45),(59292,31,47),(92542,31,52),(0x4d00f,31,58),(0x3a5f6,32,47),(0x27c0e4,34,35),(1612,34,43),(0xf3537,34,51),(0x3d7f4d,35,44),(0x488859,35,45),(0x8d0bc,35,54),(0x3b4b9b,35,61),(0x14509d,36,54),(0x6adcc,37,54),(668,40,43),(37231,43,44),(0x190e3,43,45),(4773,43,46),(25117,43,47),(15001,43,50),(5259,43,52),(0x6cb99,44,50),(0xa0be4,44,54),(0x5ff6e,44,55),(0x1da95,44,60),(0x191019,45,52),(0xf6f15,45,54),(203,45,55),(0x10e1be,46,52),(0x7b772,46,54),(0x42c22,47,54),(0x121bab,47,55),(0x63261,48,60),(10485,50,53),(0x52e88,51,61),(0x5296b,52,56),(0x23f90,52,61),(73292,53,60),(0x73a00,53,61),(0x45476,55,61),(0xd6e9d,58,60),(0x249c4,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(88824,![2,0,-4,1,-1,0,1,1,-2,-1,4,1,-2]),(527,![1,-4,-16,0,6,-7,12,13,-18,-15,8,40,-6]),(32871,![2,0,-2,0,0,2,-2,1,-2,2,2,-1,-4]),(513,![27,-1,11,0,7,27,-20,-37,-40,-12,-17,10,27]),(1379,![11,8,25,0,-27,-16,-25,40,-23,-27,25,-18,14]),(910,![16,15,-24,0,-11,0,20,0,-16,-15,12,40,-12]),(563,![23,13,24,0,-27,-18,-16,9,-20,-40,26,-22,27]),(1875,![18,0,-32,0,3,2,1,21,-18,-5,24,21,-40]),(519,![4,18,15,0,-26,25,-28,18,-40,-10,25,-34,14])]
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
theorem conclusion : AffineWireTree.Solves t930 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N930

namespace W113Vega13.C08.N931
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t931
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t931.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1484d66cf45572aa0ed02e,0x110110201110,[.raw 2 0x35d7f57 24 0x19636192f062b012901fa22781e0a1a3c1003c211012e02]⟩,⟨2,0x32cfcc0f0cdcd64c7f506a,0x1000100121100,[.raw 2 0x1fdf75f 41 0x1300208fe3d02933b0dd6360b9132472b01260dd62305bc1e01e61d781c0a1b01f01905c60d1dd81b]⟩,⟨2,0x1f3b4af7cec0126d700366,0x110112001110,[.raw 2 0x35d7f57 6 0x13702012e02]⟩,⟨2,0x255d090d70c7b30a17ad6,0x110110201100,[.raw 2 0x35d7f5f 35 0x193b03903901963603a93203c22f062b012801fa22781e0a1a3c1006eb17012e020104]⟩,⟨2,0x653caccf997d764f01e92,0x1101021010011,[.raw 2 0x177ddf5 6 0x13102013902]⟩,⟨2,0x9a11cd889803422a6e89e,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x1e050a8ca615267560fc2,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x1561408362d9930d9f6eec,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x10c1a2992db8070c29fcae,0x1020010000111,[.raw 2 0x1ff7fd5 26 0x12c02193555343c2f012801260a200a1e2c1d141c0a1401a015]⟩,⟨2,0x52db3537863de6e5fab6e,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,0x1f80a8cae188ae456643fa,0x1001002110001,[.raw 2 0x1f7f5fd 6 0x12e02013702]⟩,⟨2,0xaef4d4b75b8afe844e544,0x1001010111012,[.raw 2 0x1f77577 8 0x133022204013c02]⟩,⟨2,0x5f070460860b9f521ce6c,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0xfee6e938a9e7dc518a318,0x20110101100,[.raw 2 0x3fd775f 10 0x13902013d020c020b06]⟩,⟨2,0xa9bfdb520bbfc03a05fb6,0x1001001210011,[.raw 2 0x1f7ddf5 35 0x12e020104193b03903901963603a93203c22f062b012801fa22781e0a1a3c1006eb17]⟩,⟨2,0x243e655605961dcaf62206,0x110101020001,[.raw 2 0x35ddffd 16 0x13d0132012f022408013b0135013306]⟩,⟨2,0x8feada4b7047ddac4b83e,0x120101010001,[.raw 2 0x37dddfd 31 0x13d0132012f022408053d053605350a34052f0a2c14230814020e0a031e15]⟩,⟨2,0xa478c8004acc72d30cbf8,0x1121001010011,[.raw 2 0x177ddf5 10 0x13d020c020b06013902]⟩,⟨2,0x1645df09c17cc1b757c06a,0x110110200100,[.raw 2 0x35d7fdf 12 0x13b020b04012e0203020106]⟩,⟨2,0x43ac833edda5e1ca5b8e0,0x1001010111210,[.raw 2 0x1f77577 10 0x13b0135013306013c02]⟩,⟨2,0x6369907bb0cd63b82368c,0x121101111000,[.raw 2 0x375d57f 26 0x193555343c2f012801260a200a1e2c1d141c0a1401a015012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t931.length) := [(0xd9fec9306fce4776db336,3,38),(0xf1213688b8a7d551066cc,3,40),(0x20e9eabc357409f64e5be,13,43),(0x3fcd704b18f2eb9a5a4fce,13,44),(0x9ec7274d61c142dc534ebe,13,50),(0xecd95096124d9dc64d9ba,14,44),(0xf00471a550e603a4ba762,14,54),(0x40856d915c6beae17f97da,15,47),(0x31813172bd7ed3f351bbe,16,43),(0x78fdb1c65b2dd5aa9b9b94,16,44),(0x3973349e009de09144f0e0,16,50),(0xc2736139db8f4ef71d3f4e,17,48),(0x233abd757fe5117025ea,18,61),(0x4d380e8681a171f85b5516,19,53),(0xa3926765818a8426e240a,20,47),(0x3d9493545a8d4ed0ae7cf0,22,44),(0x2e0af96a96fe4cc05a4abc,22,50),(0x5005dc4cf72e284cca556c,22,54),(0x3f6008c51279bffbde6e9e,23,52),(0x67573d63765d002e45298,24,52),(0x103dd38f79a9088f1c1fcc,24,61),(0x18c405d4fe07ed5806d514,25,25),(0x57258c1dfa407dcf761a52,25,52),(0x5b69d7600e04870e75627e,25,58),(0x2d8bcabb0f0041c5e1a0c8,26,51),(0x23e56b7266b11546413ca,26,53),(0x1e2cdc9a608793cfa48870,27,45),(0x468e095e005f7abd96b01c,27,48),(0x327eab398d81c836608f44,27,58),(0x3e419bfd0a4184736cc918,27,61),(0x147da18be286add981b9f0,29,29),(0x95d90e23b78cb0acfa0216,29,50),(0x1728aebcb93846ac24827e,29,60),(0x353ccac8dc906fdb039f54,29,61),(0x738225d9b32c414c88173a,30,54),(0x766ca79f90a344293102d8,31,47),(0x20b5a3f5f4a9b516134eba,31,50),(0x1fdc87c15114b14cee08f6,31,52),(0xe504d8f68eabbd7a10b36,31,53),(0x1034032aac1e3bcf3f4fac,31,55),(0x4deb71431983a0dd382c92,31,61),(0x56830585f7a7e396577460,32,54),(0x849832a4938dcf64e5d5a,33,47),(0x48a632c3d98db5a827e106,33,50),(0x12e3a2c9ee9dfa463983cc,36,43),(0x27fb018502b3313805b4c26,36,61),(0x7b8b7ac3ee3f07dff0a1d,38,47),(0x444191beea46db76772a5,38,54),(0x7c832bab7aad06c70766,40,47),(0x3034dd2f79ec90ed4d6a1,40,61),(0x1fbe56662443923d1a910e,41,47),(0xac0e6117bf3700f2f66c4,41,61),(0xaf970d37559f6a16e749,42,51),(0xcdf5df65bf31a517904,43,43),(0x8d6d290a95f9f608d6b57,43,44),(0x333e7412631547e2482de,43,45),(0x202daf5b1433fda61fbcc3,43,47),(0xe949511284cb0e5739af8,43,51),(0xf0b644c08222dc66e1efd,43,52),(0x11d9445ad521068c9f199,43,61),(0x15c56e8c054c8fc1bffc20,44,53),(0x2605a331ec91f175774094,45,59),(0x8e932a68434b3f788cbecd,46,58),(0x6ae1c70ba52001f7c6af8d,48,60),(0x154c3c3b372b1704d03fee,50,51),(0x9040b71b1d4b8511185a45,52,59),(0x1fbd708bd95725ace13eef,53,53),(0x3526bb9e918cc5e65e1264,53,54),(0x40129de5875bd31c060a92,54,61),(0xeaec3615ba96480eb7e25e,55,55),(0x1bb78b29b0c1f0fd4f7e12,60,60)]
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
theorem conclusion : AffineWireTree.Solves t931 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N931

namespace W113Vega13.C08.N932
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t932
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t932.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,69076,0x1101001012011,[.raw 2 0x177ddf5 6 0x13b02013902]⟩,⟨2,0x4a960,0x1000100121100,[.raw 2 0x1fdf75f 29 0x130020a39143714360a340f32052c012b3c230e1d021b0419080d3719]⟩,⟨2,81754,0x1121001010011,[.raw 2 0x177ddf5 27 0x193b0a3a0535142f0a2e142c0420081d021502140e0d3217013902]⟩,⟨2,0x1b050,0x1101021010011,[.raw 2 0x177ddf5 6 0x13102013902]⟩,⟨2,0x1c39c,0x1001002110001,[.raw 2 0x1f7f5fd 6 0x12e02013702]⟩,⟨2,5980,0x2010010000111,[.raw 2 0x3df7fd5 25 0x12c020a3b0a3a053405320a2f021e021d0218021202101415]⟩,⟨2,54117,0x1020010000111,[.raw 2 0x1ff7fd5 26 0x12c02193555343c2f012801260a200a1e2c1d141c0a1401a015]⟩,⟨2,54402,0x121101010001,[.raw 2 0x375ddfd 34 0x7d397d3201962f01962d072b01280126781d0a1b3c0e02c5150134012f012c020108]⟩,⟨2,14959,0x121101111000,[.raw 2 0x375d57f 26 0x193555343c2f012801260a200a1e2c1d141c0a1401a015012c02]⟩,⟨2,15903,0x2101101111000,[.raw 2 0x375d57f 25 0xa3b0a3a053405320a2f021e021d0218021202101415012c02]⟩,⟨2,64235,0x110112001110,[.raw 2 0x35d7f57 6 0x13702012e02]⟩,⟨2,0x1a50a,0x2110010001111,[.raw 2 0x35f7f55 29 0x2d3b14360a3423322d2f4b2c012b1e230a1f0216101028035f19013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t932.length) := [(6165,0,0),(11037,0,1),(11180,0,2),(12145,0,3),(12562,0,4),(11915,0,5),(12093,0,6),(12131,0,7),(12293,0,8),(12066,0,9),(11861,0,10),(12132,0,11),(11763,0,12),(5462,1,1),(12339,1,2),(12730,1,3),(11657,1,4),(11302,1,5),(11410,1,6),(12024,1,7),(12632,1,8),(13095,1,9),(12126,1,10),(11255,1,11),(12456,1,12),(0xa1044,1,44),(0x2b47a0,1,46),(0x3286a8,1,50),(0x5dc92,1,59),(5723,2,2),(12432,2,3),(11232,2,4),(12169,2,5),(12471,2,6),(12679,2,7),(11931,2,8),(11731,2,9),(12421,2,10),(12250,2,11),(11303,2,12),(0xf09aa,2,58),(5583,3,3),(11467,3,4),(12179,3,5),(11716,3,6),(11323,3,7),(11308,3,8),(11500,3,9),(11894,3,10),(11957,3,11),(12369,3,12),(0x138f15,3,53),(0x516a3,3,54),(5778,4,4),(12265,4,5),(11885,4,6),(11521,4,7),(11425,4,8),(11928,4,9),(12673,4,10),(12306,4,11),(12641,4,12),(5680,5,5),(11436,5,6),(11726,5,7),(12192,5,8),(12486,5,9),(11798,5,10),(11353,5,11),(12116,5,12),(5530,6,6),(11194,6,7),(11788,6,8),(12559,6,9),(12086,6,10),(11227,6,11),(12838,6,12),(5508,7,7),(11502,7,8),(12216,7,9),(12066,7,10),(11469,7,11),(12964,7,12),(5538,8,8),(11399,8,9),(12344,8,10),(11985,8,11),(12166,8,12),(5371,9,9),(11583,9,10),(12456,9,11),(10964,9,12),(0x81308,9,48),(0x15467d,9,51),(0x109719,9,58),(5418,10,10),(11859,10,11),(11234,10,12),(5616,11,11),(12379,11,12),(0x22738c,11,44),(5062,12,12),(0xbb42b,13,59),(8193,14,44),(51418,14,47),(0x22e2f,14,59),(0x7e482,18,35),(90841,24,53),(0xb586c,25,29),(0x2318d,25,39),(0x5a8b5,25,44),(0x2e456,25,47),(0x3c03c,25,52),(0x3aefd,25,57),(0x46130,25,59),(0x2080a,26,44),(0x2da77,27,29),(0x6ed9e,27,52),(0x52453,27,59),(0x1e1b6,29,29),(58723,29,31),(32274,29,43),(0x14bf0c,29,47),(0x799f5,29,50),(0x588cf,29,54),(0x2c926,29,59),(0x4168f,30,59),(10167,31,43),(0x348a1,31,54),(0x2eb5f,32,54),(0x1a4a2,32,59),(0x4f6c1e,34,35),(0x931c8,34,44),(0x129198,35,36),(52412,35,40),(0x1b065c,35,44),(0x105e4a,35,50),(0x1968df,35,58),(0x2df2c,36,43),(0x1c9f8c,36,54),(0x7c914,39,54),(1351,40,43),(16947,40,54),(0x1b353,43,44),(22471,43,45),(0x31e5f,43,47),(0x1d4cd,43,50),(96577,43,52),(52304,43,54),(62068,43,58),(94417,43,59),(0xc645e,44,44),(0x107746,44,54),(14048,44,59),(0x5aa0e,45,54),(0x18e8d3,46,48),(0x7ad19,47,50),(0x131209,47,53),(0x2581c3,47,55),(0x111067,50,52),(0x23f5e,51,52),(0x78361,51,58),(0x5da64,52,54),(0xd224f,53,59),(0x5dff5,54,57),(0x38c7e,55,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(52618,![0,1,1,-1,0,2,-4,-3,1,4,-1,-2,2]),(1860,![9,-13,-37,13,-10,-2,-2,10,-17,3,40,-3,-4]),(928,![2,-26,17,-2,-6,-17,-29,-24,2,32,11,-22,40]),(133,![10,40,10,-36,-39,22,-2,-24,-36,-20,20,13,28])]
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
theorem conclusion : AffineWireTree.Solves t932 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N932

namespace W113Vega13.C08.N934
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t934
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t934.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x381c9,0x1000100121100,[.raw 2 0x1fdf75f 21 0x13002053705340532052c0a23021e061d02180a11]⟩,⟨2,99572,0x1101001210001,[.raw 2 0x177ddfd 25 0x536053514320f2f0f2e1423021d04130212020e2815012702]⟩,⟨2,17486,0x120101010011,[.raw 2 0x37dddf5 25 0x537053605300a24021e061d020d0f0f0134012f012c020908]⟩,⟨2,48382,0x1020010000111,[.raw 2 0x1ff7fd5 26 0x12c02193555343c2f012801260a200a1e2c1d141c0a1401a015]⟩,⟨2,85331,0x2010010000111,[.raw 2 0x3df7fd5 10 0x12c020131012f012d06]⟩,⟨2,75994,0x2110010000111,[.raw 2 0x35f7fd5 10 0x131012f012c06012d02]⟩,⟨2,20479,0x111011020011,[.raw 2 0x3575ff5 21 0x53705340532052c0a23021e061d02180a11013002]⟩,⟨2,97100,0x121101010001,[.raw 2 0x375ddfd 36 0x7d347d3202932f01962d7d2c072b01280126781d3c1b0a0e02c5170134012f012c020108]⟩,⟨2,3630,0x2101101111000,[.raw 2 0x375d57f 10 0x131012f012d06012c02]⟩,⟨2,41491,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,52267,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,13638,0x1101021010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,76233,0x110010001112,[.raw 2 0x35f7f57 11 0x13702192d012b012a1907]⟩,⟨2,24772,0x110110201100,[.raw 2 0x35d7f5f 12 0x132012f012706012e020104]⟩,⟨2,0x1bc7e,0x110110201110,[.raw 2 0x35d7f57 17 0x5370a22041e021d021802100f0d012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t934.length) := [(8371,0,0),(16505,0,1),(17140,0,2),(16976,0,3),(16774,0,4),(16713,0,5),(16838,0,6),(16999,0,7),(17145,0,8),(17384,0,9),(17135,0,10),(16748,0,11),(17031,0,12),(0xca276,1,1),(16755,1,2),(16916,1,3),(16656,1,4),(17587,1,5),(17491,1,6),(17046,1,7),(17130,1,8),(16289,1,9),(16716,1,10),(16603,1,11),(16555,1,12),(8432,2,2),(17199,2,3),(16777,2,4),(16954,2,5),(17190,2,6),(16815,2,7),(16808,2,8),(17372,2,9),(16810,2,10),(17127,2,11),(16814,2,12),(8051,3,3),(16485,3,4),(16648,3,5),(16637,3,6),(16840,3,7),(16965,3,8),(17157,3,9),(17577,3,10),(16731,3,11),(17433,3,12),(0x140f38,3,50),(8899,4,4),(16611,4,5),(15945,4,6),(16852,4,7),(16968,4,8),(16261,4,9),(17032,4,10),(17052,4,11),(17388,4,12),(3029,4,29),(8555,5,5),(17340,5,6),(17195,5,7),(17150,5,8),(16576,5,9),(17068,5,10),(16508,5,11),(16621,5,12),(8607,6,6),(16763,6,7),(16807,6,8),(17166,6,9),(17205,6,10),(16642,6,11),(17060,6,12),(8324,7,7),(16627,7,8),(16811,7,9),(16817,7,10),(17270,7,11),(17253,7,12),(8278,8,8),(16765,8,9),(16732,8,10),(17175,8,11),(17022,8,12),(9049,9,9),(17151,9,10),(16806,9,11),(16904,9,12),(8239,10,10),(17189,10,11),(16622,10,12),(8361,11,11),(17026,11,12),(8269,12,12),(0xb8fdc,13,55),(73336,14,53),(2041,15,29),(2502,15,55),(0x43caf,16,44),(0x24376,16,55),(82866,17,53),(37141,19,53),(43169,20,27),(7334,20,43),(57782,20,44),(0xa336d,20,52),(15829,20,55),(0x3d692,23,52),(0x26462,23,55),(49396,24,24),(12334,24,31),(0x1b6af,24,44),(33571,24,51),(0x1d62d,25,25),(62318,25,51),(32079,25,54),(68212,27,29),(1263,27,34),(0x1a2b2,27,44),(0x5bdc4,27,45),(74615,27,51),(0x4f67d,27,52),(708,28,29),(20911,29,29),(0x191da,29,31),(0x8bd7c,29,39),(26813,29,41),(13364,29,43),(43048,29,49),(0xa9c6a,29,50),(64752,29,51),(0x2435d,29,55),(0xdafbb,30,47),(1357,31,43),(55938,31,52),(94576,31,53),(0x37743,31,55),(0x174289,34,44),(0x6239e,34,54),(0x2207b6,35,36),(0x1e48e5,35,51),(0xb6921,36,52),(0x3897f,36,53),(16768,37,44),(0x99379,39,44),(31651,40,55),(84805,43,45),(0x1d6ce,43,47),(30949,43,50),(26331,43,51),(0x78b46,44,44),(12583,44,47),(0x92862,44,55),(0x145d10,47,53),(45676,48,50),(0x7037b,49,53),(0x3e3cc,50,51),(0x29ad4,50,53),(0x1dc59b,50,54),(0x463be,50,55),(0x41d15,51,52),(17769,51,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(88162,![1,-2,-4,-1,-1,3,-2,2,-1,1,2,-1,-2]),(175,![20,11,-11,-4,-8,27,-16,-40,-36,3,-10,30,25]),(258,![11,-17,13,9,-25,-6,11,-4,-4,40,7,-3,0]),(184,![9,-40,1,3,31,-28,-29,1,-2,3,0,14,13]),(111,![6,-5,-13,40,16,8,18,2,-5,3,-28,13,-25])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t934 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N934

namespace W113Vega13.C08.N940
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t940
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t940.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x7f8389cdcf5b636b3031c8,0x1001000111002,[.raw 2 0x1f7f57f 23 0x13a021931192c012b012a32240a200a1f0a1e141b6413]⟩,⟨2,0x11072609a8d726f5c8afe78,0x1001010121100,[.raw 2 0x1f7775f 27 0x13c020f3b14381436232c012b50240820101e281d0210020d6917]⟩,⟨2,0xf92cd2cab9938b21c38ac,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,0x3fa709e5034df01174d7da,0x2010010000111,[.raw 2 0x3df7fd5 30 0x12c02373b373855371e2f192d01280c1f0a1e0a1d0a1214110a1001b919]⟩,⟨2,0x2e11d43062c735a0342ef8,0x2110010000111,[.raw 2 0x35f7fd5 10 0x131012f012c06012d02]⟩,⟨2,0x15b99d4620f4be91b43480,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913012f02]⟩,⟨2,0x1c270f7d72bca1d62d8528,0x1021011010011,[.raw 2 0x1f75df5 31 0x3c344b3301872c012b012802261420361d14190a151414140d01d219012f02]⟩,⟨2,0x24c2dff4834bdbf775294e,0x110101020011,[.raw 2 0x35ddff5 27 0xf3b14381436232c012b50240820101e281d0210020d6917013c02]⟩,⟨2,0xecd9427148907685a5f46,0x1020010000111,[.raw 2 0x1ff7fd5 33 0x12c02323919381935028e3401c32f042619253220141e018a1d5a1c281404ba19]⟩,⟨2,0x818404a09d5ee05e070d68,0x1101001210001,[.raw 2 0x177ddfd 25 0x536053514320f2f0f2e1423021d04130212020e2815012702]⟩,⟨2,0x53fad533cea03aac2043ce,0x1121001010001,[.raw 2 0x177ddfd 32 0x193a4b38323719367d344b3201c82f01962c022b0226461d1e0e01af19012702]⟩,⟨2,0x141b41e4fe9cc921e98548,0x120101010011,[.raw 2 0x37dddf5 33 0xf3b14381436232c012b50240820101e281d0210020d69170134012f012c020908]⟩,⟨2,0x1e74e62466a2079bff7794,0x110010201111,[.raw 2 0x35f7f55 30 0x7d3901962f322c062b012a01fa23461f0a1e141b0a191e1601fa17013702]⟩,⟨2,0x5f15f9e093ba82fd393ce,0x2001101110000,[.raw 2 0x3f5d5ff 27 0x13702463b5f38462f018c2c012b261f0a160a100a0f0a0e01be15]⟩,⟨2,0x14dd7628c53572367ddde0,0x1001101210000,[.raw 2 0x1f5ddff 30 0x137027d3901962f322c062b012a01fa23461f0a1e141b0a191e1601fa17]⟩,⟨2,0x149e4fef46d7fe81754fd6,0x110110201110,[.raw 2 0x35d7f57 21 0x1439142f012b0f270a1e081b021408103c11012e02]⟩,⟨2,0x63467e1e2a1fae756ba3e,0x121101010001,[.raw 2 0x375ddfd 33 0x193a193719341932322f192c012b01260a1f1e1d0a1b4b170134012f012c020108]⟩,⟨2,0x1332fda2652698eb35170c,0x120101111000,[.raw 2 0x37dd57f 33 0x143b1438193673346e2f282c012b50240a20021f101e2e1d0410731b012c020904]⟩,⟨2,0x2cc27d6f56c20e3cbe678,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t940.length) := [(0x13692e80b5af14cc44f0ea,13,58),(0x21e44c5d39e5e200a00cc0,14,14),(0x114dee697db86ae2d2224ea,14,50),(0x6399abc12e8b68e9171904,14,53),(0x7dd2a3162d25608dd58faa,14,60),(0x837b69fd2bc341c1b5a15a,15,47),(0x1771d779f1311f26d88e9c0,16,44),(0xafe2038c08786e392c6272,16,47),(0x1c359d5dbc6fe498241f1e8,16,56),(0xb85da5cfdf0c68ea626ce8,16,59),(0xbc1e98735339fd5d91398,17,17),(0xbb1433b34ec16dbca9aa92,17,50),(0x110b2661e39ca1dfeb366,17,53),(0x96a95c05ae4e1a549fbf02,17,54),(0x35a3b8dde7340fa503604c,19,29),(0x28a04621ed5e6768685af46,20,44),(0x2a00a86a9671ac9fe81796,22,44),(0x6d87a00b670d0912387b44,22,52),(0x272ceb79916785855217fc,22,59),(0xee98d1212a0146289950c,23,29),(0x91c2c6216ee51bd0f6c0ee,23,52),(0x2df54e94ace44c860c5e3a,23,55),(0xd368e231eea9c57bb6d4f0,24,24),(0xfe762d6e7d16f1659983f0,24,54),(0x82fc04de0a7aabe7102f90,25,27),(0x238378ec765e407b28cc3c,25,52),(0x64143841a4dafd59d61726,25,60),(0xb64e3aff0f945cce456a74,26,52),(0xd239b29fb50f06bdac16a6,26,54),(0x3338045f718147d8f7deec,26,55),(0xfcfd9b8e17fb023bcbe452,26,59),(0x188f6878662c6d8e84e1154,27,44),(0x1252208bb2a5ceeacda9b24,27,50),(0xabb4a1b25384817b6c1a2c,27,55),(0x7ee8bda452eb25811f1cb0,29,29),(0x25e0a0bee5994c4f4373a8,29,31),(0x4bc440cd4122d40d93a6d0,29,36),(0xb44598bd730f7ddc68d6,29,40),(0x14937b540ae376dda82774,29,41),(0x9c80bda00b2e81b2c94d28,29,54),(0x3662916d1f36c3f8598220,29,58),(0x186844b1bb3f56cf8b6be04,30,47),(0xa9bba9600bdc4f0badef6a,30,60),(0x5731f45e383e15e29107ae,31,44),(0x111a73c6ae8d49c03d12ef6,31,59),(0x29378ab76fa1f97443e640,33,44),(0x8bd8975865f92fbeba94a,33,54),(0xb480686445c85f60be8730,33,56),(0x127abe9f0404c40e28a30dc,36,58),(0x95204ec5ea6483fde9614,38,50),(0x3808ebcff60ce86b08916,38,59),(0xf2069c29f622b22bd4de6,40,44),(0x8dedab0067b4a9fdcc374,40,56),(0x48ad6de149504d350622d,40,59),(0x4ec359dedcfdf3b204999e,41,58),(0xb51ff1eca4cf40e2df7bd,42,44),(0x12db607af8410b4550d69c,42,59),(0x138dce522f4d22ed8a2809,42,60),(0x7bf4a2fbe8046cf6949503,43,44),(0xa094a0b87b933ea9aff688,43,47),(0x3987c030b518ba1409d0e4,43,50),(0x44eabe39a39bac0313c700,43,52),(0xa4e4bba3c5ea9d39c86d9,43,54),(0x4215790b8d99be6264527,43,55),(0x6958f1ab803afa397661a4,43,56),(0x4e3c24896a59db41904fa,43,58),(0x270ec2eecbc2e24e8b8318,47,49),(0xb20b4c3026da9835b05f1e,48,56),(0x566ee330147933e08e6bf4,51,58),(0x3a87fdfe59d8b9b3e27fa8,53,53),(0x26184e4689ccd360bc2823e,54,56),(0xb41db713be47370fb3577f,56,56),(0x11de936a79c5c499e7f9655,60,60)]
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
theorem conclusion : AffineWireTree.Solves t940 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N940

namespace W113Vega13.C08.N941
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t941
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t941.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x8b69c175540355d800f7a6,0x1000200111100,[.raw 2 0x1fff55f 32 0x1300203a93c01e13b01af341933072b022819270a1d01be1b0a19501403f417]⟩,⟨2,0x1cab79bebd9631766f563fcc,0x2000100111100,[.raw 2 0x3fdf55f 31 0x1300201b93c6e3b3c341933232c02280e1d0a190a161414540e060d029d19]⟩,⟨2,0x4e5e80596b0e9c70ecb55a,0x1001210111000,[.raw 2 0x1f7757f 27 0x2ac3c7d3b1939019634062b01280182183c1402c511013c020204]⟩,⟨2,0x40b78c57c0286824b8e9e62,0x1001010110102,[.raw 2 0x1f775df 25 0xd2b072a012602ac230a1a78183c0e02c50f013c0133012f06]⟩,⟨2,0x1b5c40f323f21c3bd2dfeb8e,0x1001010210011,[.raw 2 0x1f77df5 36 0x643c643a01e13901c82c062b012a039022281d281b01aa1950180a14058a19012f020604]⟩,⟨2,0x6127bb0e6ea2ca6befc44f8,0x1001000111002,[.raw 2 0x1f7f57f 23 0x13a021931192c012b012a32240a200a1f0a1e141b6413]⟩,⟨2,0x101a3aa058412a39ff88688,0x1001211010011,[.raw 2 0x1f75df5 28 0x553c503750333731502c01292a1f201d16194c180a1301d717012f02]⟩,⟨2,0x37c8aef447db82e0c62026,0x2110011000011,[.raw 2 0x35f5ff5 36 0x1be3c5f3b19382d364634193201912c0126081f141e0810120e080d01d21b0130020904]⟩,⟨2,0x190e85ee7f3180f149d159e,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x12e021439142f012b0f270a1e081b021408103c11]⟩,⟨2,0xcb89a3350dff6c51ddfa10,0x2110010000111,[.raw 2 0x35f7fd5 27 0x283c143b28353c32282f782c012b081e081b0a10020e7d17012d02]⟩,⟨2,0x45ea8d789cc536d09d91b8,0x2100100111100,[.raw 2 0x37df55f 31 0x283c28353c325030282f012b081e081802110a106915013c0134012c020908]⟩,⟨2,0x3c07663e77b79e8ad8201ac,0x1000100211100,[.raw 2 0x1fdfd5f 38 0x1300204d83c03903b01fa344b2f192c012b062801af270baa23501d02b61b5a19501607b61b]⟩,⟨2,0x2935aa9e330ccfaa91e320e,0x2010010000111,[.raw 2 0x3df7fd5 17 0x12c021e3c053b19391e2d01281611550d]⟩,⟨2,0xcd7e3efb678e8600cc63e82,0x210101000011,[.raw 2 0x3dddff5 8 0x13c02013b020204]⟩,⟨2,0x110cf4631d57c5a6637928fe,0x110201000011,[.raw 2 0x35fdff5 26 0x13c02012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0xe2d7fe816a5e73a26ca3f8,0x110101001012,[.raw 2 0x35ddf77 25 0x13c0133012f060d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x14f16a5c725bd0b6ca348e,0x110201000111,[.raw 2 0x35fdfd5 27 0x13c02020402ac3c7d3b1939019634062b01280182183c1402c511]⟩,⟨2,0x4eae9c2fef345e044fec4a2,0x1021010000111,[.raw 2 0x1f77fd5 34 0x12c02090402c53c01963b193a01c834062b01281927019620141d32141410039017]⟩,⟨2,0x11eb7b13d7f5e29f9f87e530,0x120100111100,[.raw 2 0x37df55f 33 0x643501c82f092b4b27042628200a1e281d0a14280f039015013c0134012c020908]⟩,⟨2,0x3dc5f104155f695d3bf068,0x1101001210001,[.raw 2 0x177ddfd 25 0x536053514320f2f0f2e1423021d04130212020e2815012702]⟩,⟨2,0x5251d38d93d5af04b59277a,0x1101201010001,[.raw 2 0x177ddfd 19 0xf3c053a0a32052c021d041804110f0f012702]⟩,⟨2,0x127d8d7811a56636d6d64ec,0x111210000111,[.raw 2 0x3577fd5 29 0x143c193a2d392d2f2d2c012b0a1d301b121802105f15013c0134013006]⟩,⟨2,0x3f871f9271a73622127b8b2,0x1020011000011,[.raw 2 0x1ff5ff5 29 0x13c0134012c06193b1935322f012b012614201e1d0a1b141814166415]⟩,⟨2,0x5e1be038dea6b0e4eecbc36,0x1010010000112,[.raw 2 0x1df7fd7 31 0x12c02323c0a3b233a19382334322f022b0c1e021d141b0a190e180811371b]⟩,⟨2,0x2e7f4ed5117e4d7364a7716,0x10210101110,[.raw 2 0x3df7757 19 0x127020f3c053a0a32052c021d041804110f0f]⟩,⟨2,0x4ffb5b047c6cb4d4cf409ce,0x110100201100,[.raw 2 0x35dff5f 23 0x12f0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x75d1e4b6f68d756d6ea6a,0x1021010101110,[.raw 2 0x1f77757 24 0x13c01350234012f022c01270409020f193c012b01261907]⟩,⟨2,0x2801630c75a35d3f7f0f6e,0x110200101100,[.raw 2 0x35ff75f 28 0x12f02553c503750333731502c01292a1f201d16194c180a1301d717]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t941.length) := [(0xdc78ec7e677b6166b24226,13,43),(0x2b260388276388814d7974bc,13,56),(0x3bb8e1e300309973c26ab4e,13,58),(0x21204114c33b6a3aca4dac24,14,14),(0x5be7138170c63b06e9fb970,14,22),(0x2e02d047e8b9e11c971d1a,14,43),(0x2ee840dff94da037a9d0156,14,44),(0xae4f84906f2b78c436c44e,15,43),(0x45cde1a31ba23be13a12644,16,31),(0x5e349758a830cd50d989d0,16,43),(0xa7c2ae2d356f33f609a2a6c,16,53),(0x2dd283417cc2b437ac52dcc,16,57),(0x12b71e1ff37410922a3bf448,17,48),(0x5e39eac631d7fc9c57ddb92,17,54),(0xbb1d2f142eca0358bb3b89a,17,55),(0x4c4bf80683552e787f7c60,18,43),(0xeef90cca50537f7757a0e04,18,53),(0x926690df2c86eb300192ac,21,29),(0x9f95a3baa0fe8e3387d69b2,22,44),(0xaf31dbdab4e4f521cc1c4c0,22,57),(0x238683a7b91a47d65c19bcc,24,24),(0x52b2eed524716e4a10a6030,24,38),(0x1ecd00fd7518a81763af69c,24,42),(0x109dc4bc16fb073f94cef98e,24,55),(0x954a576de781acba2e61258,25,25),(0xcd17d7d2c88f6c71cc5f680,26,57),(0x1cda8aba733d121075ccb38c,26,58),(0x15abe578099516f99b07080,26,59),(0x16e7ecf9cd83e06460dcb54,27,40),(0x20c7abbee3c1b6062544e0,27,42),(0x27a78ce9ab169050d8daece,27,55),(0xaba149811a6a645e62e350,27,60),(0x9bcf9b1cd43e3077f6db298,28,29),(0x60f6ce3539266c4ea8debc0,28,30),(0x16895fae422da069f0e48e74,28,52),(0x19a6f726dcdb72f4dbe77f0,29,29),(0x9689debe57acf97bb0612,29,40),(0x8f8ebb6ec93f9a500f0296,29,41),(0x6f54e45121f644c9c54be0,29,43),(0x14c03bfbefde4249a8c4e0d2,30,47),(0x93879fc2e12d1377ae452,31,40),(0x1011cc314032d4e0aa4607c,32,59),(0x153f62ac6f435d08ea91de6,33,56),(0xa9382dea02696631b570d98,33,58),(0x104e51340a283b7b7c40b94e,33,59),(0x17f1a49793cce417f8726731,38,47),(0x13960981b79f917cb8bbf88,38,50),(0xe89ef9481759de207ee44c8,38,52),(0x107a0abff78be3ceeab26f18,38,60),(0x67dec29e8d764ad9f7c142,40,43),(0x3ab7d59ba79e44408d7c509,40,44),(0x666709af973ab1322d967e4,40,51),(0x1c501231acde11208495dee,40,52),(0x49fda99a3c40bf50b1026c9,40,53),(0x688e0f45ef36e5592baffec,41,47),(0x1524dc33d58fe57df027963,41,59),(0x3a072c0138c665ca84d884d,42,52),(0x91624e3fd5c536cb1f2c095,43,47),(0xb86de3089e002053bdd4fd,43,48),(0x67157ffb42adf00198e6547,43,55),(0x11c161fc868eae9926099c0,43,58),(0x2842502db47d24b5b06c9c7,43,59),(0x564a47c8aa425db1c4868af,43,60),(0x3b98a3e1523c03a14120cd8,53,57)]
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
theorem conclusion : AffineWireTree.Solves t941 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N941

namespace W113Vega13.C08.N942
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t942
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t942.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x5da98,0x1001010111002,[.raw 2 0x1f7757f 10 0x13a020704013b020b04]⟩,⟨2,3226,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913012f02]⟩,⟨2,0x1e60d,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,0x374bd,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,33606,0x1121001010001,[.raw 2 0x177ddfd 32 0x193a4b38323719367d344b3201c82f01962c022b0226461d1e0e01af19012702]⟩,⟨2,60583,0x120110101100,[.raw 2 0x37d775f 33 0x12f0207040f3b0a3a0f380a3705360a353234142f372c0220181d0214020e321b]⟩,⟨2,0x29058,0x121101010001,[.raw 2 0x375ddfd 37 0x643b4b3a32347d3201962f192c032b03280526781d1e1b0a1802de190134012f012c020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t942.length) := [(1933,0,0),(3348,0,1),(3144,0,2),(2896,0,3),(2578,0,4),(4208,0,5),(3000,0,6),(3962,0,7),(3462,0,8),(4427,0,9),(3382,0,10),(3324,0,11),(2828,0,12),(0x3265df,0,44),(1726,1,1),(3361,1,2),(3465,1,3),(3399,1,4),(3355,1,5),(3446,1,6),(3513,1,7),(3613,1,8),(3384,1,9),(3534,1,10),(3496,1,11),(3503,1,12),(0x25d67,1,24),(92802,1,52),(2254,2,2),(3401,2,3),(4264,2,4),(3194,2,5),(3798,2,6),(2699,2,7),(2573,2,8),(3279,2,9),(3429,2,10),(3375,2,11),(3314,2,12),(1710,3,3),(3426,3,4),(3123,3,5),(3622,3,6),(3780,3,7),(4081,3,8),(3415,3,9),(3749,3,10),(3535,3,11),(3755,3,12),(2163,4,4),(2657,4,5),(4058,4,6),(3093,4,7),(3420,4,8),(3050,4,9),(3705,4,10),(3535,4,11),(3845,4,12),(2237,5,5),(2828,5,6),(3689,5,7),(3046,5,8),(4380,5,9),(3131,5,10),(3209,5,11),(2606,5,12),(1897,6,6),(3140,6,7),(3474,6,8),(2879,6,9),(3596,6,10),(3526,6,11),(3852,6,12),(1781,7,7),(3556,7,8),(3152,7,9),(3215,7,10),(3425,7,11),(3519,7,12),(0xe0ad7,7,58),(2071,8,8),(2480,8,9),(3409,8,10),(3629,8,11),(4160,8,12),(1950,9,9),(2892,9,10),(3204,9,11),(2682,9,12),(0x1c978,9,43),(0xd3b02,9,50),(0x1fcbc5,9,55),(1711,10,10),(3534,10,11),(3749,10,12),(1746,11,11),(3633,11,12),(2082,12,12),(17348,13,44),(0x4af76,14,44),(11131,14,47),(51061,14,50),(17519,14,53),(0x3dc02,14,57),(0x51840,20,57),(0x2ac58,22,44),(31429,24,25),(31147,24,36),(0x4bfef,24,54),(0x6fc19,24,55),(0x3fa35,24,56),(41039,24,57),(0x102ef4,25,52),(0xa007d,25,57),(96223,25,58),(0x5d813,27,29),(0x206d1,27,50),(0xa1735,27,52),(72935,27,55),(0x1f001,29,29),(24701,29,43),(0x7fb90,29,44),(0x45e0d,29,47),(0x9353b,29,50),(0x99489,29,53),(0x9da1e,29,54),(0x36a5c,29,56),(25743,29,58),(0x24fd4,29,59),(0x1ac98,30,56),(0x5a650,30,58),(0x343f9,31,44),(0xa592d,31,52),(0x8f4aa,31,57),(0x4d05a,32,47),(0x1dc55,32,56),(0x2b91e4,34,44),(0x1bf60f,35,47),(0x13eaf5,35,50),(0xba013,36,52),(0x68049,39,58),(4533,42,57),(10022,43,44),(0x2969b,43,47),(29079,43,50),(17472,43,52),(49832,43,55),(95175,43,56),(67308,43,58),(27752,44,44),(0x71284,44,47),(0x152e8b,44,50),(0xfa620,44,56),(1118,44,58),(0x4b3c5,47,50),(0xc4ce2,47,52),(0x2f2db,47,53),(0x739cd,47,56),(0x2f4fb1,47,57),(0xcc05f,50,53),(0xab497,50,56),(0x24e3a,52,57),(0x345d0d,52,58),(0x2ca4c,53,53),(0x8f19b,53,55),(0xe5bcf,55,56),(0x131c96,56,57),(0x163e2e,57,58),(0x52d8f,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(269,![13,4,-40,11,-21,5,-11,18,25,-11,-3,3,10]),(207,![21,-4,-1,-20,-25,33,-18,10,-14,40,-6,-8,-31]),(4962,![2,0,-4,0,-1,2,-2,2,1,-1,0,-1,-1]),(1237,![19,-4,-40,-3,-13,18,-17,18,10,-8,-3,-8,-11]),(1738,![9,5,-15,28,13,-10,2,-16,-6,-40,-11,4,19]),(495,![5,11,-2,-18,17,-4,2,-15,23,8,-22,-40,11])]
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
theorem conclusion : AffineWireTree.Solves t942 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N942

namespace W113Vega13.C08.N944
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t944
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t944.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x377d09fbc6dad87a8b5c,0x110112001110,[.raw 2 0x35d7f57 8 0x13a020304012e02]⟩,⟨2,0x554b68f810e2062e5716,0x110112000110,[.raw 2 0x35d7fd7 8 0x13a02012e020304]⟩,⟨2,0xc40f55065060781f727a,0x110110201110,[.raw 2 0x35d7f57 21 0x1439142f012b0f270a1e081b021408103c11012e02]⟩,⟨2,0x1ec70206bb7ba60fdfc2,0x1101001210001,[.raw 2 0x177ddfd 25 0x536053514320f2f0f2e1423021d04130212020e2815012702]⟩,⟨2,0x233f5930f5e92ed991ff4,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x12e02013a020304]⟩,⟨2,0x206a5584db18a92ebd940,0x1001010121100,[.raw 2 0x1f7775f 54 0x2d3b0a3a143928340532142f192c012b1423041f0a1b0e1850190f3a053814360534052c012b0a240220021f021e161d0a101403371b]⟩,⟨2,0x140ab8651c1a9403d37f2,0x110101020011,[.raw 2 0x35ddff5 54 0xf3a053814360534052c012b0a240220021f021e161d0a101403371b2d3b0a3a143928340532142f192c012b1423041f0a1b0e185019]⟩,⟨2,0x49fd59f0db24cb315684,0x1001000111201,[.raw 2 0x1f7f57d 21 0x2ac3b092b042a281f321628120a1102c50f013a02]⟩,⟨2,0x1d6f06021d1151da42ff6,0x121101010001,[.raw 2 0x375ddfd 33 0x193b193719341932322f192c012b01280a1f1e1d0a1b4b170134012f012c020108]⟩,⟨2,0x8d1fb3a274542830bd8c,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,0x157ef8dccd3f5a8869628,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x15b75f9bc81bb0e03bbea,0x1001000111200,[.raw 2 0x1f7f57f 24 0x13b0203c23a122b172a05290526322101e61f321a088111]⟩,⟨2,0x2aaf362f3d0ec6250732,0x120110101100,[.raw 2 0x37d775f 27 0x12f0207040a3b0a38053614340a2f0a2d232c021e101d02151e15]⟩,⟨2,0x5a0b07d1a6822688743e,0x1020010101110,[.raw 2 0x1ff7757 33 0x134012f012c020108193b193719341932322f192c012b01280a1f1e1d0a1b4b17]⟩,⟨2,0x8262a90921e3bc6c81e,0x1001101210000,[.raw 2 0x1f5ddff 30 0x137027d3901962f322c062b012a01fa23461f0a1e141b0a191e1601fa17]⟩,⟨2,0x52eac7524495c2188140,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,0x6b05ad8eb40c30a92494,0x110100201100,[.raw 2 0x35dff5f 23 0x12f0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x792819f7da13b42b1a1a,0x110100102100,[.raw 2 0x35df7df 6 0x12f02013302]⟩,⟨2,0x75941cc6d853d9c9fb60,0x1101001021011,[.raw 2 0x177df75 29 0x1380201963a7d3402ac2f01962c072b192702263c1d46193c1801af15]⟩,⟨2,0x5f0c1ad098026531d3f4,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t944.length) := [(0x10b04582dcb8f473befa6,3,43),(0x1123639b37bdf9b0b0590,13,56),(0x27672ba920f8950b90638,14,50),(0xff34bba23f565ebc24c,15,44),(0x924ab10b3a6b22161e100,15,47),(0x96b32ca7e9bf1739b1e0,15,56),(0x34dd23dabc0e12369a4f2,16,44),(0x86ee7e275aa85967acf1a,16,56),(0x4f09de207b8477708afe,17,50),(0x3101404e03e46ba5ce7c,18,29),(0x32d63311d568082a17008,18,54),(0x429c2b4523b6994f342d0,19,55),(0x2a1d9675f0b840d8d9b78,20,44),(0x27a26a6e31e4676ac62de,20,54),(0x26bcfad182d5cf86c0ff4,22,50),(0x7b47df68719b21eed21e,22,57),(0x3cd08762b0655727a54de,23,52),(0x71ec95391ed9a318bff0,23,55),(0x22c170f591989aff93bc,24,24),(0x461e995e7ce4bb97bb08,24,38),(0x1c90f70d38ec8ae17206,24,43),(0xaae5790b981113d27b6c,24,44),(0x3f40ca4f2dbf2b6953618,24,52),(0x270005a1a759ca2e8761e,24,55),(0x2ca704a29afcf7dbeb7f4,24,59),(0x19ba03ac168edb88f11bc,25,25),(0x56abc926232db747253a,25,59),(0x11f187832330fead2f1d0,26,44),(0x2c105ecf36746b724b67a,26,50),(0x79fddbb0983a1aa64d7a,26,59),(0x19a043b793f918d99fb94,27,52),(0x44cbb337fb8ae6efbd6c,27,59),(0x6fc7e68d9d92d01ac7e4,28,50),(0x3094165be2d3f1e371f1c,29,29),(0x353471b343a27d228af0,29,40),(0x51ea0f33eebbd8da3be,29,42),(0x722b24d19478ffedc16,29,43),(0x31e7c0904ff05a71536f8,29,50),(0x915e9e35c5d72f488d12,30,47),(0x1b43e5329af07b73fbab8,30,59),(0x7350bfae8ca83c5a99888,31,44),(0x822afa6758d8786686e4c,31,47),(0x68f7fb2ff8fb6feadc67e,31,52),(0x36f75179c20b18785a8,31,54),(0x78963fb3438cf003844e8,31,58),(0x1c6550988ecd0756a4122,32,56),(0xe91a8b1ce9f5aee2e822,33,44),(0x6b3e073ccc23f257a128,33,50),(0x3ad5055b99e5f3b6ccc50,33,56),(0x1115624f2e7ce264f1d0,36,40),(0x1fc071254bff71ad16f9,38,50),(0x6f69a90d05acbfd96f6e,40,44),(0x336cc615b665c24b59e7,40,51),(0x9118093b2d39d91c5d8,40,57),(0x8842b17525200957a099,41,44),(0xd595f4de35e5301b4d80,41,47),(0x79c6eefa4c0d5694426c,42,44),(0x2f7ae3c2f74d830626bf,42,52),(0x3370e8b9bd7802ef126b,42,57),(0xe1a528c2254d2cc8d294,42,59),(0xa94bdc0220e89728cdc9,43,44),(0x1c6a0b18b982604856c0,43,45),(0x83816c3228c6ecc02ee1,43,47),(0x3f6a43e383070bde09e3,43,48),(0x8f4396a3db1308f12c92,43,50),(0x73a36b6eebbfa495a50b,43,52),(0xa8fae9ec74a3c3f6388e,43,56),(0xce248d863b9d97d7475,43,58),(0x6f46834b664242831124,43,59),(0xc6e40366f97673d3eb1a,54,56),(0x1683a4ad6e360912e41ff,56,56),(0x1ef8d5f33d7c4b6f73fb9,57,59)]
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
theorem conclusion : AffineWireTree.Solves t944 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N944

namespace W113Vega13.C08.N945
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t945
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t945.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1af6e1c20b730f1bd13a,0x121101010001,[.raw 2 0x375ddfd 36 0x7d347d3202932f01962d7d2c072b01280126781d3c1b0a0e02c5170134012f012c020108]⟩,⟨2,0xd1b9c36e2bc371f1120,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0xb613d2efe22a5b7cf90,0x2101001011011,[.raw 2 0x377dd75 29 0x13802143b193a2d37053614345a2f5f2c012b05271e25081914186419]⟩,⟨2,0x18f09e9529162269ad96,0x2010010000111,[.raw 2 0x3df7fd5 23 0x12c021e3b1e391e381e370532232f232d012816117813]⟩,⟨2,0xd426420d9b8325dcf1c,0x1001002111001,[.raw 2 0x1f7f57d 8 0x12e020304013a02]⟩,⟨2,0x38e42a30ea98207a3f8c,0x1000200111100,[.raw 2 0x1fff55f 8 0x13002013b020904]⟩,⟨2,0x48c633312179950b136,0x1001200111100,[.raw 2 0x1f7f55f 8 0x130020904013b02]⟩,⟨2,0xc98ff566e081c7b5216,0x120101010011,[.raw 2 0x37dddf5 38 0x193b193a1e382336053405330f2c022b0f271e240e202c1d121001871b0134012f012c020908]⟩,⟨2,0x4f512ebad66847a17fe,0x1101001210001,[.raw 2 0x177ddfd 25 0x536053514320f2f0f2e1423021d04130212020e2815012702]⟩,⟨2,0x89dd7f96d275b5f902,0x1001010211011,[.raw 2 0x1f77d75 12 0x133022204013a012f012e06]⟩,⟨2,0xb707c0a7df9c16e5832,0x1101001021011,[.raw 2 0x177df75 29 0x1380201963a7d3402ac2f01962c072b192702263c1d46193c1801af15]⟩,⟨2,0x15422fb0577f56f611b4,0x110112001110,[.raw 2 0x35d7f57 8 0x13a020304012e02]⟩,⟨2,0x4d4f055ebfb8d350d16,0x1201011010001,[.raw 2 0x1f75dfd 8 0x13202012f020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t945.length) := [(0xa4b758f6bd4452e787e,3,43),(0xbcd754a5f24f48cedb5a,3,57),(0x3c2786d4fbdb859a4824,9,25),(0xfca4f0221a1660cd1640,9,29),(0x2a6779db2286c5714c60,13,47),(0x1ceb43cc9c0df185b1c4,14,35),(0x4bc721ae3a722b9fb180,16,44),(0x72bd1022d477c41cf610,16,47),(0x67c115c5a24d5da48ac,16,52),(0x3f3697e85ca86b972c08,16,56),(0x5858fe4d84819a371ca,18,52),(0x55502b58b4efbf367b84,20,44),(0x55bb81752745e571f390,20,52),(0x28366b617c1b95331bcc,22,35),(0x28ffd99831f4e2852ba6,22,44),(0x2db58b089d669c24a6b4,24,52),(0xba63c7cd2aea654fe74,24,54),(0x5c43f27fe2e7bf83d32,24,55),(0x3a0468545c37862bc4b4,25,29),(0xb7fd6b295f9fc671b71c,25,35),(0xe992ead61e1f97593e,25,47),(0x2dd2fbfb7be6b4caacf0,27,29),(0x456b38db0f84f9bfcaa0,27,52),(0x2e10307e4e75812183d8,27,58),(0x1997d29f4464609800f4,29,35),(0x99505036c42e308c07c,29,43),(0x135c61a10bd58729420,29,50),(0xebf2df27188d278bf4e,29,57),(0x2c5cbb9d68417054768e,29,59),(0x65ed57181a0c6a12c1e2,30,47),(0x26f9fe4954dcefe24292,31,44),(0x324cbfe30756bdffb210,31,52),(0x26ab17422ba34d3335e6,32,56),(0x67356df2434e0c3adb4,33,44),(0x6d6a6efce49b8c6ff180,33,47),(0x7402c3388a0472dcdf2,33,57),(0x925cd5f6bc643949a28,35,42),(0xdd08502ee678be57628c,35,59),(0x765fcdfabd7fafd467a6,39,50),(0x69ede097e1a4d7cbc5d1,39,57),(0x37d712d74b4d5a68766c,39,59),(0x22ab0a0189372a4f389,40,44),(0x77387fa86314d643adc,40,52),(0x8eb8ca9f1c65e9ea4f8,41,47),(0x3731382f83094a2e31,43,43),(0x1e58fcc04971659547a5,43,44),(0x12a77a632343ca6f4b77,43,45),(0x2639fb8e0b30414f8cf4,43,47),(0x13aac8d9765a47657aed,43,50),(0x162228908ac7a3141e3c,43,52),(0x46b39329fc7c8a5cdcc,43,56),(0x6bfee06cade951ab8e7,43,57),(0x21d5ed93a5139a601cad,43,59),(0x1e7cc1973483a13c4937,44,44),(0x227b4c9b81ad3d1457c5,44,48),(0x641aa9e19143d50b91e,44,51),(0xa8da125bf3c3ee9623d1,44,54),(0x20fb73779b600a7b9f14,44,56),(0x3176635d8c06f44e026,45,57),(0x28dbbd245abd1facdfb0,47,51),(0x16b94d8c607bb5eabc72,48,48),(0xfd89c39469e6f07a1aef,48,55),(0xbf43dc7673f1b625e4b,48,56),(0x926562e7dded91a027d9,48,57),(0x44250146241ceaf1e0ec,50,51),(0xcda708d8adbce05f52de,50,53),(0x179962d3359c69f3f2f1,50,58),(0x4434d2fcea49a72965c5,51,57),(0x9d3fc282831560dd23e8,51,58),(0x13d7553f66ba3bba00190,52,59),(0x2dbd939789738b616f31,53,56),(0x85a12295e51f4ebde4d5,53,59),(0xa1ab4c8e1cbc5f88cdf8,54,55),(0x1320ad1b9280699460448,54,56),(0x9a04c32e07487d15a4ac,54,57),(0x41c58c2ad64bf3f167c3,56,56),(0x6dd0d31399103a70ffdb,56,57),(0x61179ad175815b712e15,56,58),(0x187c0c37b32d41a0b2fa3,58,59)]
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
theorem conclusion : AffineWireTree.Solves t945 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N945

namespace W113Vega13.C08.N947
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t947
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t947.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x2418a,0x1101012010011,[.raw 2 0x1777df5 12 0x1310201390134012f020108]⟩,⟨2,0x51045,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,0x30714,0x1001010111002,[.raw 2 0x1f7757f 16 0x13a0133012f0207080139020b020106]⟩,⟨2,96947,0x110101001112,[.raw 2 0x35ddf57 33 0x28392d380535232f052c0821141f061e021d0416041406131401641b013a020704]⟩,⟨2,0x23cba,0x121101010001,[.raw 2 0x375ddfd 33 0x19391932192f012b01280126261d081c0818080e0a0978170134012f012c020108]⟩,⟨2,639,0x1101001011012,[.raw 2 0x177dd77 19 0x13802193a1939192f012b012a19276407320f]⟩,⟨2,77681,0x2101001011011,[.raw 2 0x377dd75 12 0x138020137012f012c020708]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t947.length) := [(5682,0,0),(11521,0,1),(11466,0,2),(11214,0,3),(11191,0,4),(11570,0,5),(11392,0,6),(11408,0,7),(11389,0,8),(11536,0,9),(11286,0,10),(11383,0,11),(11194,0,12),(5758,1,1),(11743,1,2),(10677,1,3),(11036,1,4),(11923,1,5),(11517,1,6),(11455,1,7),(11148,1,8),(11887,1,9),(10969,1,10),(11194,1,11),(10907,1,12),(0x5c141,1,50),(0x5fe355,1,58),(5149,2,2),(11389,2,3),(11141,2,4),(11699,2,5),(10714,2,6),(11852,2,7),(11795,2,8),(11218,2,9),(11290,2,10),(11713,2,11),(11668,2,12),(6413,3,3),(12509,3,4),(9840,3,5),(11592,3,6),(10829,3,7),(11375,3,8),(10366,3,9),(12254,3,10),(11355,3,11),(12195,3,12),(6042,4,4),(10349,4,5),(11357,4,6),(11023,4,7),(11576,4,8),(10597,4,9),(12043,4,10),(11518,4,11),(11997,4,12),(0x7b719,4,58),(6431,5,5),(11410,5,6),(11791,5,7),(11169,5,8),(12509,5,9),(10458,5,10),(11233,5,11),(10449,5,12),(5461,6,6),(11624,6,7),(11653,6,8),(11142,6,9),(11432,6,10),(11549,6,11),(11686,6,12),(5705,7,7),(11143,7,8),(11843,7,9),(11074,7,10),(11221,7,11),(10998,7,12),(0xd30b9,7,56),(5575,8,8),(11391,8,9),(11407,8,10),(11206,8,11),(11301,8,12),(6032,9,9),(10717,9,10),(11394,9,11),(10877,9,12),(0x70b9e,9,24),(0x29ea03,9,25),(0x11aa9d,9,36),(0x1b98fa,9,39),(24869,9,43),(0x235e35,9,52),(5950,10,10),(11399,10,11),(11898,10,12),(5603,11,11),(11325,11,12),(5895,12,12),(30141,13,50),(0x3c846,13,56),(0xe316a,13,58),(0x23e37,14,29),(0x7463f,16,44),(74378,17,29),(11660,18,29),(0x1d5da,20,24),(0x40d54,20,44),(0x41e04,20,53),(0x21455,24,24),(0x384d9,24,29),(0x93dda,24,44),(0x21e74,24,47),(0xa961c,24,50),(0x34488,24,52),(0x2ff77,24,55),(0xd229a,24,56),(0x606e4,24,57),(0x5c826,24,58),(44534,25,50),(0x65c35,26,50),(0x4062e,27,29),(0xe1cf5,27,44),(26380,28,29),(41512,29,38),(3595,29,43),(0x2fee3,29,46),(52651,29,50),(0x129937,29,56),(0x12726a,29,57),(0x329d1,29,58),(0xdfd36,30,56),(14862,30,58),(0x7cee1,31,44),(0xaf7fd,31,52),(0x57a02,32,58),(0xbd41e,36,44),(0x9ed0a,36,53),(0x494d0,43,47),(37820,43,50),(50907,43,55),(0x1ac81,43,56),(69253,43,57),(79812,43,58),(0x50183,44,44),(0xd74cd,44,50),(0x17ffce,44,51),(0x1238b1,44,56),(0x357594,44,58),(0x2d61e,45,52),(0x21453,45,53),(0x537cb,47,47),(0x2afe5c,47,52),(0x2f0ff6,47,53),(0x14dc5f,47,57),(0xde124,49,50),(0x944a2,49,56),(0xd4cad,49,58),(0xb7807,50,51),(0x69727,50,53),(0x3acc4,50,56),(0x118612,51,52),(0x86ad6,52,56),(0xcc12b,52,57),(0x3fc9b0,52,58),(0x5913e,53,55),(0x1e3484,53,56),(0x1b3d56,53,57),(20573,53,58),(0x2c357,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(40342,![0,1,-4,1,-1,1,-3,2,2,-1,0,1,1]),(1474,![2,13,-40,6,-6,8,-25,16,17,-9,0,13,13]),(761,![6,17,3,-40,-28,40,-3,13,-3,28,-24,-2,-23])]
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
theorem conclusion : AffineWireTree.Solves t947 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N947

namespace W113Vega13.C08.N949
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t949
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t949.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x6887555912cad6df7e5e,0x1121001010001,[.raw 2 0x177ddfd 27 0x53923380537053532342d32552f1e2e502c0126201d4b17012702]⟩,⟨2,0x10b9d08685834bd17d5b8,0x110101020011,[.raw 2 0x35ddff5 24 0x1963a019636062b01290a21781d3c1002c50f013b020904]⟩,⟨2,0xe8790e46c4a10b1737f2,0x1001010121100,[.raw 2 0x1f7775f 24 0x13b02090401963a019636062b01290a21781d3c1002c50f]⟩,⟨2,0x171db372fdc8ae02854fe,0x110112001110,[.raw 2 0x35d7f57 6 0x13a02012e02]⟩,⟨2,0x8440bb55b6d94b98f218,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,0x12264654dce771e35702,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x1b2c5373be725ef50b11a,0x121101010001,[.raw 2 0x375ddfd 33 0x19391932192f012b01280126261d081c0818080e0a0978170134012f012c020108]⟩,⟨2,0x12230300bec37949bc930,0x1101001210001,[.raw 2 0x177ddfd 25 0x536053514320f2f0f2e1423021d04130212020e2815012702]⟩,⟨2,0x1eb88d4e41683f3274df6,0x110100201100,[.raw 2 0x35dff5f 23 0x12f0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x1891d8b7529ea1fe6ec0,0x1001011010211,[.raw 2 0x1f75df5 29 0xf3b053a14390f350a330a31052c041d041b06190418020e1e19012f02]⟩,⟨2,0x96decdd0639299eb486e,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913012f02]⟩,⟨2,0x15e9ae033262d1ce0920a,0x1001010111200,[.raw 2 0x1f7757f 12 0x13b0209040139020b020106]⟩,⟨2,0x8e5221970f51c391f38,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0x11cd1e0ba85d9e55ae3ce,0x1101001011012,[.raw 2 0x177dd77 10 0x1380201390222020706]⟩,⟨2,0x23f53a713b6180dd7adfe,0x1000010111200,[.raw 2 0x1ff757f 32 0x13b02463923383235192f052d012a041e161d261b081604140413021101961b]⟩,⟨2,0x63149cb7972e74570cf0,0x1001002110001,[.raw 2 0x1f7f5fd 6 0x12e02013a02]⟩,⟨2,0x281d87b6d76c9c7b7690,0x2010010000111,[.raw 2 0x3df7fd5 25 0x12c020a380a37053405320a2f021e021d0218021202101415]⟩,⟨2,0x1b5b4bc6b7b748fa9e15c,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t949.length) := [(0xb7724f54ae572a026cf2,9,42),(0x3029341409fc994bfcd0,13,44),(0x11cf014ff0a932bde91e,13,50),(0xe69fc2c6ad70183c533e,13,56),(0x1d8ae99505cd91b2a9f4,14,14),(0x10498f3a2563aaa449cc8,14,27),(0x136900a6cfebe46ea696e,14,56),(0xd6dbb7cad1b50dfc7f64,15,44),(0xce98ed172d9a96fa7e66a,15,47),(0x394c3cc5bed33b8732974,15,56),(0x4d3002a8cd39bfe2dbba6,16,44),(0x4da6058c22fc769ea8a5c,16,56),(0x207f1afb03066a5f894a8,16,59),(0xa16e3e7a750f3f0ba84c,17,56),(0x13e5bd0def800f4951d06,18,56),(0x7a00b2d0c26c1d97910,19,47),(0x324eed07c0af12b0031c6,19,54),(0xf40bb49ba2b6217bdb24,19,55),(0x138681ed2b132fbca93de,19,56),(0x5ed2bfb5625eb6cdd909e,20,44),(0x5114ac4a1f84b4c57be6,20,55),(0x29700ce45d1d50a068b50,22,50),(0x4d8481a58a75c61b041c,23,47),(0x2cb4ed640b21f338f21d0,23,52),(0x159bb169ae2100a0ed97c,24,24),(0xfc121ce6d9a1d43421e,24,38),(0x34bfc226fb620f8cbdc2,24,43),(0x381577bf9f871e98d7322,24,44),(0xe51be82130f4237485b2,24,47),(0x94ed5a3cf86d650681e1c,24,52),(0x72bc6105cbade9afea594,24,55),(0x2d36a4f428e0ece07a9e4,25,25),(0x2aabd6ad75d87f0179a8,25,46),(0xf3a3fbcaedeb24efc4bc,25,57),(0x6d696e8f182e6aad4f32,26,50),(0x1621576d48fb44f0eb1e8,27,35),(0x14c9ffd3b8621030f8afe,27,52),(0x44ff0d90aeb26d626a78,29,29),(0x39137ab021ce37c3fc1a,29,40),(0x677ddf31281304bed83e,29,43),(0x447dd5061f4970c5533ea,29,55),(0x230734c172ae99b282f72,30,47),(0xb37d946eb7d1162d22e6,30,57),(0x2da8284d7fc983df29b24,31,44),(0x43adc2f9a61523d2af0aa,31,47),(0x25cc30e1a801f5d0b54c2,31,52),(0x1a0b4fea8ab37ae523b74,31,58),(0x2c453f6b56739b517a1de,31,59),(0x2ced1ebe60249803a0318,32,56),(0x5b54d887502ac8ebca,33,47),(0x220eabfe7b42712e1dd84,33,50),(0xc27f0ba2f979e66b7f2a,33,56),(0x5350736e58c000f71af4,38,47),(0x22cfce63f072e1fd17ea,38,50),(0x63a2f45267690f26516a,40,44),(0x7497a727a5bc7f745240,40,51),(0x68d5ce0dda9c5f655bbc,41,44),(0x100d0e242567e2cd86e39,41,47),(0x1f0a034428f4428ddedc,41,57),(0x108440aacc70051bbd51,42,52),(0x1e6343bf764dc8ac5542,42,57),(0x155322d89dd16eb7b2a63,43,44),(0x1db192341563d93d0c605,43,47),(0xcc5df9d818863b5b9aba,43,50),(0x103ddde356111a43001df,43,52),(0x813c05243157a0eca413,43,55),(0x1386e611abc5d5ede2f47,43,56),(0x783fd158ad8a653a25ad,43,59),(0x4ed7bd4d6159ff0d9f71,48,48),(0xce214eb6fa477fcb0a5,53,53),(0x764443118486d28bf2d,53,54),(0x2babccbaaf4fa1c56dbb3,55,55),(0x2d5c264c2895db407f4dd,58,58),(0xd73438dd9c764e5a9,59,59)]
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
theorem conclusion : AffineWireTree.Solves t949 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N949

namespace W113Vega13.C08.N950
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t950
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t950.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x9191407d457a265bee2c68,0x2000100111100,[.raw 2 0x3fdf55f 12 0x13002013b0134012c020b08]⟩,⟨2,0x1a71bfce0c4e11aef6834c,0x1000200111100,[.raw 2 0x1fff55f 8 0x13002013b020704]⟩,⟨2,0x5f9942c0d94c47c278984,0x1121001010001,[.raw 2 0x177ddfd 27 0x53923380537053532342d32552f1e2e502c0126201d4b17012702]⟩,⟨2,0x2e669eabe493960ab861c,0x1101021010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x4d4fce907cb45aed92796a,0x110112001110,[.raw 2 0x35d7f57 6 0x13a02012e02]⟩,⟨2,0x1e766ad8ca86ab8f4ebd62,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,0x3c04d1f9bb4005045adaa,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0x2353a3f11ab8fd9affca4,0x1001002110001,[.raw 2 0x1f7f5fd 6 0x12e02013a02]⟩,⟨2,0x11e7e10d8c7c10d88503ac,0x110100201100,[.raw 2 0x35dff5f 23 0x12f0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xf1a8b18566bc9f55f6b32,0x1101201010001,[.raw 2 0x177ddfd 10 0x13b0132013006012702]⟩,⟨2,0x11065a995bb63cc4b89f48,0x1021011010011,[.raw 2 0x1f75df5 25 0x193914341933142c012b0a20081d0a1914141e0d5f15012f02]⟩,⟨2,0x5a8078f5a01415f1abd9c,0x1001011210001,[.raw 2 0x1f75dfd 13 0x1934012b012a1907012f020104]⟩,⟨2,0x14d0298b5fac76e53b0414,0x1201011010001,[.raw 2 0x1f75dfd 8 0x13202012f020104]⟩,⟨2,0x40e6dd58f70ebf4eec4d68,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913012f02]⟩,⟨2,0x1e00dc182c7fe00fa45994,0x1101010210001,[.raw 2 0x1777dfd 14 0x13202220401390134012f040108]⟩,⟨2,0x143ab8fb7017e0a952372,0x1101012010001,[.raw 2 0x1777dfd 12 0x1320201390134012f040108]⟩,⟨2,0x84fc6a65f897386358aa2,0x1001010111012,[.raw 2 0x1f77577 10 0x1330222040139020b04]⟩,⟨2,0x3ae52282c941ad780ceea0,0x121101010001,[.raw 2 0x375ddfd 17 0x193b012b012619070134012f012c020108]⟩,⟨2,0x3938665262ebdb6cb7b842,0x1000010111102,[.raw 2 0x1ff755f 31 0x1936143414320530232f142c012b0a1f021e101a06180210020f3c1b013b02]⟩,⟨2,0x1db0e1cdc1a794f39e6a3c,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x652d5f6655d9a10b963aa,0x1020010000111,[.raw 2 0x1ff7fd5 26 0x12c02193555343c2f012801260a200a1e2c1d141c0a1401a015]⟩,⟨2,0x78d0eb73e478b1cafad5c,0x111101000012,[.raw 2 0x355dff7 31 0x13b021936143414320530232f142c012b0a1f021e101a06180210020f3c1b]⟩,⟨2,0x36b02224a3ed992e66cdae,0x110101000102,[.raw 2 0x35ddfdf 10 0x139020b040133022204]⟩,⟨2,0x257274a4abfa01af6e4634,0x1101001011012,[.raw 2 0x177dd77 10 0x1380201390222020706]⟩,⟨2,0xb1eda1650ae9a98d50556,0x2101001011011,[.raw 2 0x377dd75 12 0x138020137012f012c020708]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t950.length) := [(0x2e1490430dfb44977e54be,3,38),(0x2f7d1149cb2e2afaf3c728,9,22),(0x9562d9b6cfec6aae512fd0,13,44),(0x7c2d1997aa12607e05c90e,13,56),(0x1401f1930db87b0a5f380,14,27),(0x8622ebcf126818710dbb1a,14,59),(0x5383682f606d229004c7f4,15,44),(0x257b408cec56c0ba5a16c16,15,47),(0x9ac22fe18deb68a1e08c64,15,56),(0x3c238808d58d953909148,16,43),(0x14ff831ff06b79836d5992,16,48),(0x786b9486fbff350eacbdf2,18,53),(0xa6862c89232a64a57a7e4,20,24),(0xa1aaf2500a3067f6ad4f08,22,44),(0x82d263c6a970fa1a369e0e,22,50),(0x2a1ad9e7059ed34326c602,22,53),(0x319ecfde8b4c05deb805a8,24,24),(0x657aaf26a591831101f56,24,40),(0xc661f565dd627e01ac844,24,47),(0x10e0504a319aba2151a3afa,24,57),(0x1e3aef6ff661b5c0e458a8c,25,35),(0x8111a2c2f3062850adc3ce,25,59),(0xaa71ec0d468bfd3db9cec2,26,44),(0xd777db9af1dbbdb7d9d42a,26,52),(0x8a55edc5d13149ef649a54,27,57),(0x15df68c5765da49d84539e,27,59),(0x54d12d523c3950985a02a,29,40),(0xb96a7fa7667703c7788c0,29,43),(0xbaf132ce0fef5ae2a1c9c8,29,52),(0xa8cb50ebf8d65f6182f5b4,29,55),(0xa0214a31d2b6ec37f7b670,29,59),(0x27744db4056a48974a7e68,30,47),(0x3357720263f2bc9ff67140,30,52),(0x13189ef34a9cd748b1e9d6,31,47),(0x547430c202e278bf03b41a,31,52),(0x3619a37564b90aedd25f86,31,58),(0x108fc456deb4e8b977910d8,32,59),(0x300ec31ded4665eb4606be,33,47),(0x188fbe6e935e3e40932a34,33,50),(0x221dab58c19fc4a877c06a,36,43),(0x675e42d18fe3b4d185137,38,47),(0x652e16b5d5375d47a92c,38,56),(0x1565784b65167873b625ec,38,59),(0x938d09631dbe30d3013b92,39,52),(0x23ab46b1b734770a4cd55,40,43),(0x145a64b0fca8821f990938,40,44),(0x3233e0ec3357e23c938b54,40,52),(0x7d9d9a6f68a4479ed596d,40,53),(0x2e5a146da21ce42582244,40,58),(0x11ed2f96e6ea580e03b3d3,41,44),(0xc1e8b3d6b2a88de695f97,41,47),(0x321cc48fd267980ef963b,43,44),(0x285081c24657c7d5bb5501,43,47),(0x1a29f3c3f8e08d082db58f,43,50),(0x30319fc5375be46aefcce,43,52),(0x52de70857e70f4b57cbd0,43,54),(0x1cdaff9816fb8dd04d6fb6,43,55),(0x221775da4349e351069e97,43,56),(0x1f34ecc586816928c5a5e0,43,59),(0x124d2f32cab00c2bcf1839c,47,58),(0x1ad8073c9dfc5eaf26500e1,48,48),(0x516384596671d6634ac2c1,49,57),(0x1360533854783e36de1efb3,50,53),(0x6aed2e379116d1e3c6f974,51,52),(0xa356dcfbb1a4f24fd82537,53,59),(0x2a177279ff17c87237df9ab,55,55),(0x30c3ab282c76b643be5b90,56,56)]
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
theorem conclusion : AffineWireTree.Solves t950 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N950

namespace W113Vega13.C08.N953
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t953
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t953.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1c42f,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,56026,0x2110010001111,[.raw 2 0x35f7f55 12 0x133012f012c020b08013702]⟩,⟨2,30684,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,82391,0x2001101110000,[.raw 2 0x3f5d5ff 12 0x137020133012f012c020b08]⟩,⟨2,0x3ebfd,0x1001010121100,[.raw 2 0x1f7775f 19 0x13902053a0536052c0a240221021e061d0f0f]⟩,⟨2,10131,0x1020010000111,[.raw 2 0x1ff7fd5 26 0x12c02193555343c2f012801260a200a1e2c1d141c0a1401a015]⟩,⟨2,78608,0x1101001210011,[.raw 2 0x177ddf5 27 0x53a0a360a3505331e23021f041d0a13040e281301380133012f06]⟩,⟨2,50974,0x10110201100,[.raw 2 0x3dd7f5f 27 0x1380133012f06053a0a360a3505331e23021f041d0a13040e2813]⟩,⟨2,0x1c2da,0x110101020011,[.raw 2 0x35ddff5 19 0x53a0536052c0a240221021e061d0f0f013902]⟩,⟨2,36588,0x120101010011,[.raw 2 0x37dddf5 25 0x53a0536052c0a240221021e061d0f0f0134012f012c020908]⟩,⟨2,70841,0x110110201110,[.raw 2 0x35d7f57 29 0x193a0535142f012b1e270a22021f0c1e021d0a1b0c101e015519012e02]⟩,⟨2,24728,0x1101001210001,[.raw 2 0x177ddfd 25 0x536053514320f2f0f2e1423021d04130212020e2815012702]⟩,⟨2,70831,0x121101111000,[.raw 2 0x375d57f 26 0x193555343c2f012801260a200a1e2c1d141c0a1401a015012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t953.length) := [(7082,0,0),(14031,0,1),(13961,0,2),(13722,0,3),(13433,0,4),(13824,0,5),(14185,0,6),(14377,0,7),(13851,0,8),(14012,0,9),(14236,0,10),(14262,0,11),(13611,0,12),(6941,1,1),(14049,1,2),(14008,1,3),(14036,1,4),(13976,1,5),(14020,1,6),(14047,1,7),(13624,1,8),(0x131eb5,1,9),(13815,1,10),(13875,1,11),(13567,1,12),(0x1120a7,1,29),(0x7dc62,1,35),(0x895d3,1,44),(0x17c2ec,1,47),(0xf1985,1,51),(0xe1ae7,1,52),(0x1611d8,1,58),(6660,2,2),(13599,2,3),(14208,2,4),(14763,2,5),(13112,2,6),(12826,2,7),(14384,2,8),(14047,2,9),(13839,2,10),(12659,2,11),(14752,2,12),(7199,3,3),(13452,3,4),(13479,3,5),(14427,3,6),(14619,3,7),(13809,3,8),(13949,3,9),(14472,3,10),(14732,3,11),(13470,3,12),(0x983f9,3,31),(62980,3,43),(0x111032,3,54),(6955,4,4),(13705,4,5),(13564,4,6),(13104,4,7),(14978,4,8),(13483,4,9),(13659,4,10),(13917,4,11),(15244,4,12),(7684,5,5),(13773,5,6),(13699,5,7),(13357,5,8),(14800,5,9),(13386,5,10),(12800,5,11),(13503,5,12),(7111,6,6),(14646,6,7),(13490,6,8),(14111,6,9),(14697,6,10),(14309,6,11),(13144,6,12),(7673,7,7),(13124,7,8),(14337,7,9),(15167,7,10),(14745,7,11),(12476,7,12),(7173,8,8),(13201,8,9),(13079,8,10),(13831,8,11),(14804,8,12),(7341,9,9),(14068,9,10),(13482,9,11),(12977,9,12),(0x144f88,9,44),(0x48d9a,9,54),(0x3846c8,9,56),(0x1e38f3,9,58),(7177,10,10),(14848,10,11),(12573,10,12),(7488,11,11),(13409,11,12),(0x21a5b8,11,51),(7787,12,12),(0xb0005,13,47),(11452,14,29),(929,14,43),(16261,14,53),(0x4448f,14,58),(4485,18,54),(0x23561,19,52),(23003,20,53),(53127,22,58),(67812,24,48),(0xf57c2,24,52),(33905,24,53),(0x2bb58,24,54),(0x24cdc,25,54),(0x39efe,25,55),(0x698c8,27,52),(0x63018,29,29),(0x5c0fc,29,31),(4974,29,42),(0x90608,29,44),(0x978b1,29,47),(0xf917f,29,51),(0xaea60,29,54),(0x7b136,29,58),(0x9a128,30,47),(0x69ffb,30,51),(0x134117,31,44),(73353,31,47),(0xb533f,31,52),(0xcf7d1,31,53),(0x407a2,31,54),(0x1c423,31,58),(0x36eb1,33,47),(0x193db7,35,44),(0x1bb461,35,58),(0x3c9594,36,47),(0x586a8,39,44),(1044,42,43),(16819,43,44),(33686,43,45),(75819,43,47),(31867,43,54),(95608,43,58),(0x19fd8c,44,44),(0xefdd6,44,47),(0x10f012,44,51),(0x693f9,44,53),(0x1c90c2,44,58),(0xc0014,47,47),(0x2604d4,47,58),(0x40628,49,51),(0x19c78b,51,54),(0x1b2f5c,51,58),(0x96646,53,55),(0xcd3ac,53,58),(8546,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1d7a2,![0,1,-4,0,-1,1,-1,-1,1,0,2,-1,1]),(198,![4,8,-40,3,-7,10,-12,-11,12,3,23,-14,11]),(503,![2,-6,-14,11,15,-40,2,2,14,-27,4,28,14]),(86367,![1,0,-2,2,-2,-1,2,4,-2,1,3,2,-4]),(5,![9,4,-19,16,-25,-5,22,40,-22,13,30,24,-40]),(0x4191c,![1,3,0,-2,0,1,0,-3,-2,1,0,4,0])]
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
theorem conclusion : AffineWireTree.Solves t953 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N953

namespace W113Vega13.C08.N955
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t955
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t955.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,68400,0x1101001210001,[.raw 2 0x177ddfd 25 0x53b0536053514320f2f0f2e142306130212020e2d15012702]⟩,⟨2,64202,0x1101001210011,[.raw 2 0x177ddf5 23 0x536053505331423021d0613020e0a0b19110138020304]⟩,⟨2,90933,0x1000100121100,[.raw 2 0x1fdf75f 10 0x13002013b0131012706]⟩,⟨2,71933,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,72276,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,7670,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,5409,0x2101101110000,[.raw 2 0x375d5ff 10 0x137020b04012c020304]⟩,⟨2,34101,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,75627,0x110101020001,[.raw 2 0x35ddffd 12 0x13b02240401380135013306]⟩,⟨2,68560,0x110101020011,[.raw 2 0x35ddff5 10 0x13b0224020106013902]⟩,⟨2,0x1bc96,0x1020110101100,[.raw 2 0x1fd775f 39 0x1af38643601af34643002de2f01fa2d048d2c0b2804266e1f46185014461007841b013b020104]⟩,⟨2,78136,0x1001010121100,[.raw 2 0x1f7775f 10 0x13902013b0224020106]⟩,⟨2,340,0x1001010111012,[.raw 2 0x1f77577 12 0x133022204013a0132012f06]⟩,⟨2,36633,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,82730,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,30356,0x121101010001,[.raw 2 0x375ddfd 41 0x2933b02933a01af3202932f082b1328042602ac1d281b6e182811280e08e5190134012f012c020108]⟩,⟨2,9276,0x121101111000,[.raw 2 0x375d57f 26 0x193555343c2f012801260a200a1e2c1d141c0a1401a015012c02]⟩,⟨2,19889,0x1001010111200,[.raw 2 0x1f7757f 8 0x13902013a020b04]⟩,⟨2,69716,0x110101000211,[.raw 2 0x35ddff5 8 0x13a020b04013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t955.length) := [(950,0,0),(1320,0,1),(1002,0,2),(1287,0,3),(971,0,4),(2149,0,5),(881,0,6),(1219,0,7),(747,0,8),(1639,0,9),(1233,0,10),(1383,0,11),(1273,0,12),(993,1,1),(1493,1,2),(1478,1,3),(1381,1,4),(1288,1,5),(1027,1,6),(1418,1,7),(897,1,8),(637,1,9),(1147,1,10),(1965,1,11),(1636,1,12),(0xe0e61,1,29),(0x1b6ff4,1,51),(295,2,2),(1445,2,3),(1438,2,4),(1056,2,5),(249,2,6),(2013,2,7),(881,2,8),(1286,2,9),(2355,2,10),(1473,2,11),(1498,2,12),(676,3,3),(1323,3,4),(1261,3,5),(1424,3,6),(1276,3,7),(1324,3,8),(1049,3,9),(1194,3,10),(1468,3,11),(1363,3,12),(63500,3,30),(0x4948c,3,31),(60894,3,43),(0x2dd165,3,44),(0x1ac636,3,49),(0xbcee2,3,51),(0x60e35,3,54),(810,4,4),(695,4,5),(1428,4,6),(1431,4,7),(1502,4,8),(1014,4,9),(1366,4,10),(1414,4,11),(1381,4,12),(1368,5,5),(836,5,6),(1047,5,7),(636,5,8),(1915,5,9),(1028,5,10),(1262,5,11),(1272,5,12),(363,6,6),(1982,6,7),(1314,6,8),(1582,6,9),(2628,6,10),(1048,6,11),(1128,6,12),(485,7,7),(1624,7,8),(913,7,9),(620,7,10),(1398,7,11),(1365,7,12),(895,8,8),(1518,8,9),(2068,8,10),(874,8,11),(1104,8,12),(1069,9,9),(1022,9,10),(616,9,11),(973,9,12),(98654,9,44),(0xd81fd,9,54),(85,10,10),(1136,10,11),(1166,10,12),(994,11,11),(1614,11,12),(51802,11,44),(0x10321f,11,51),(143,11,53),(771,12,12),(0x21d4b,15,47),(4380,16,43),(0xaafa4,16,47),(0x348ae,18,52),(0x33cb8,18,53),(0x48d55,18,54),(0x376e9,18,59),(38556,24,24),(0x21c8a,24,47),(62269,24,48),(0xb3b0b,24,52),(0x32ec8,24,53),(0x2650e,24,55),(0x4085b,26,44),(0x30ce3,26,47),(0x4f02b,27,52),(0x1e8cb,27,53),(0x3b2b9,29,31),(85463,29,54),(0x7e006,29,59),(0x2c648,30,51),(0x3a147,31,44),(0x3fd85,31,45),(0x4d3ec,31,47),(0x64354,31,50),(0x5c0b3,31,52),(0x3472d,31,53),(0x51014,31,59),(0x6de9e,33,47),(0x912dc,34,44),(0x96564,34,52),(0x9ba3e,34,53),(0xb6e18,34,59),(0xe5b24,35,44),(0x114f80,35,50),(0x30770,36,58),(0x78e12,36,59),(37478,43,45),(20987,43,47),(35993,43,50),(0xc6366,44,44),(0x4bf94,44,47),(0x11d98a,44,50),(53703,44,57),(1632,47,51),(0x5c4e8,49,53),(0x5ba5b,50,53),(17145,50,57),(0x22a8b,50,58),(0xd53c7,50,59),(22487,51,53),(0xaefa9,51,54),(33415,51,59),(0x37841,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1037,![6,0,33,-4,-1,3,34,-23,14,-8,-40,0,-1]),(281,![25,-4,-6,-3,-17,40,-10,-10,-17,20,-10,-4,-3]),(917,![8,40,11,8,3,7,-20,5,-30,-35,-13,40,21]),(399,![13,9,-31,16,-14,6,40,2,-1,-19,13,9,-18])]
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
theorem conclusion : AffineWireTree.Solves t955 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N955

namespace W113Vega13.C08.N957
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t957
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t957.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,74013,0x10110201100,[.raw 2 0x3dd7f5f 27 0x1380133012f060536053505311423021d04130212020e0a011913]⟩,⟨2,74602,0x2001101111000,[.raw 2 0x3f5d57f 10 0x12d020131012f012c06]⟩,⟨2,40043,0x2101101111000,[.raw 2 0x375d57f 10 0x131012f012d06012c02]⟩,⟨2,71797,0x2101101110000,[.raw 2 0x375d5ff 14 0x1370131012f060133012f012c06]⟩,⟨2,0x1fc73,0x110101020011,[.raw 2 0x35ddff5 15 0x53c0536021f061d02100a0b013902]⟩,⟨2,76382,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,0x36c59,0x1001010121100,[.raw 2 0x1f7775f 15 0x13902053c0536021f061d02100a0b]⟩,⟨2,15166,0x1101001210001,[.raw 2 0x177ddfd 25 0x536053514320f2f0f2e1423021d04130212020e2815012702]⟩,⟨2,0x1c729,0x1000210101110,[.raw 2 0x1ff7757 33 0x13b0201af3a323401c83201e12f192c062b0628052601961d0a1802ac0903f417]⟩,⟨2,0x1b415,0x2110010000111,[.raw 2 0x35f7fd5 10 0x131012f012c06012d02]⟩,⟨2,30194,0x110101000211,[.raw 2 0x35ddff5 10 0x13a0131012f06013902]⟩,⟨2,35136,0x1001010111200,[.raw 2 0x1f7757f 10 0x13902013a0131012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t957.length) := [(6467,0,0),(12111,0,1),(12568,0,2),(12169,0,3),(12123,0,4),(12719,0,5),(12188,0,6),(12365,0,7),(12407,0,8),(12754,0,9),(11925,0,10),(12242,0,11),(12188,0,12),(6242,1,1),(12243,1,2),(12449,1,3),(12604,1,4),(12176,1,5),(12471,1,6),(12352,1,7),(12334,1,8),(12195,1,9),(12564,1,10),(12459,1,11),(12477,1,12),(0x1fc539,1,51),(6210,2,2),(12406,2,3),(12375,2,4),(12419,2,5),(12302,2,6),(12369,2,7),(12389,2,8),(12384,2,9),(12263,2,10),(12258,2,11),(12288,2,12),(6082,3,3),(12236,3,4),(12499,3,5),(12428,3,6),(12417,3,7),(12413,3,8),(12447,3,9),(12395,3,10),(12514,3,11),(12411,3,12),(0x5b78f,3,30),(0x242a01,3,54),(6186,4,4),(12292,4,5),(12473,4,6),(12374,4,7),(12310,4,8),(12389,4,9),(12524,4,10),(12563,4,11),(12503,4,12),(6229,5,5),(12253,5,6),(12362,5,7),(12416,5,8),(12407,5,9),(12206,5,10),(12191,5,11),(12229,5,12),(6225,6,6),(12353,6,7),(12363,6,8),(12244,6,9),(12511,6,10),(12422,6,11),(12438,6,12),(0x1093de,6,47),(6195,7,7),(12376,7,8),(12331,7,9),(12390,7,10),(12363,7,11),(12357,7,12),(6206,8,8),(12407,8,9),(12348,8,10),(12337,8,11),(12347,8,12),(6193,9,9),(12217,9,10),(12214,9,11),(12218,9,12),(0x1908fe,9,35),(0x252c0c,9,52),(0x2764f8,9,56),(0x2ec375,9,60),(6314,10,10),(12511,10,11),(12541,10,12),(6177,11,11),(12444,11,12),(6214,12,12),(0x568de,13,47),(32412,14,29),(2068,14,43),(0x27319,14,50),(47809,14,59),(0xd7739,15,47),(0x7b6fa,16,51),(27778,17,50),(58862,17,54),(0x1e14b,17,59),(0x2db66,23,47),(37740,24,54),(0x95708,25,47),(0x1a0a5,26,44),(0xbfa82,27,52),(60125,29,29),(0x3deca,29,45),(0x90863,29,51),(0xa5a04,29,54),(0x74f78,29,58),(5208,30,53),(0x6ab89,31,44),(0x440f6,31,47),(84360,32,50),(0x9734d,33,47),(0x2dd193,35,44),(0x6dab7,35,53),(990,38,50),(6352,43,46),(25905,43,51),(0x254b7,43,52),(10135,43,53),(39460,43,54),(0xc1889,44,44),(24468,44,47),(0x1b4c82,44,51),(0xe7d60,44,56),(0x6805e,44,57),(0x2b985,44,59),(0x6fad0,44,60),(0x8ab5d,46,50),(0x179fe3,47,51),(0x85840,47,52),(0x2cd42,47,54),(4625,47,58),(0x11f628,47,60),(0x1b57e4,49,51),(0xad00b,49,53),(0x1d76e3,50,52),(0x7f627,50,53),(32427,50,54),(0x882b4,50,58),(0xc3356,50,60),(0xac24a,51,60),(0x38bca9,52,52),(0x27d8ba,52,58),(0x2fb728,52,59),(0x5efd9,53,56),(0xad421,53,59),(0xff8b0,54,59),(93682,55,55),(0x47add,55,58),(0x8673e,55,59),(0x42ba5,57,60),(0x1220a9,58,59),(0x22fbe,59,59),(0x1567fe,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1895a,![1,1,-3,0,-1,1,-4,2,-1,1,3,0,0]),(628,![40,-23,10,-3,-15,21,-14,0,5,18,-28,-16,-16]),(20124,![1,2,-4,1,-1,2,2,-2,2,-2,-1,1,0]),(948,![22,-9,-7,40,20,-24,-6,-6,-2,-21,6,-19,-5])]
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
theorem conclusion : AffineWireTree.Solves t957 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N957

namespace W113Vega13.C08.N958
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t958
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t958.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x14b36c0ccd71f0c45288d52e,0x2000100111100,[.raw 2 0x3fdf55f 14 0x13002013c01340131012f012c0a]⟩,⟨2,0x41995bc83209fb79e20afd6,0x1000200111100,[.raw 2 0x1fff55f 8 0x13002013c020704]⟩,⟨2,0x2609e1fd1d5c0b70bcd3912,0x2100100111100,[.raw 2 0x37df55f 19 0x13501320130012f0224020b013c0134012c06]⟩,⟨2,0xac3301d5cae1852284255a,0x1002010111100,[.raw 2 0x1ff755f 6 0x13902013c02]⟩,⟨2,0x32d848179414b8b1a6c1ac4,0x1001010111200,[.raw 2 0x1f7757f 10 0x13902013a0131012f06]⟩,⟨2,0x1689414a0cd03e3b93be68a,0x1121001010011,[.raw 2 0x177ddf5 27 0x536053505330a2f052d052c041d020e040d0f1301380133012f06]⟩,⟨2,0x35b4b8f20d8c1ab9da7a3cc,0x1101021010011,[.raw 2 0x177ddf5 10 0x1310201380133012f06]⟩,⟨2,0x190cd9988530a8abc228668,0x1101001210001,[.raw 2 0x177ddfd 25 0x536053514320f2f0f2e1423021d04130212020e2815012702]⟩,⟨2,0x11a37ef865711d68ed9b2a,0x10110200100,[.raw 2 0x3dd7fdf 36 0x1380201873c4b3601a03501a0330f2f022b01f02304210a1f141e3a1218100a0d02b11b]⟩,⟨2,0x366dc312bccaaa2230f5b6,0x20110100100,[.raw 2 0x3fd77df 23 0x13802053605351433192f052d052c041d020e040d0f13]⟩,⟨2,0x50bcbb1a32cf2658e704358,0x120100111100,[.raw 2 0x37df55f 31 0x643501c82f092b4b27042628200a1e281d0a14280f039015013c0134012c06]⟩,⟨2,0x323c61590c02cd94eb66c8,0x1101201010001,[.raw 2 0x177ddfd 10 0x13c0132013006012702]⟩,⟨2,0x36112204d4f9436c412c5a6,0x1101201011001,[.raw 2 0x177dd7d 16 0x13c013301320130012f0a0138020104]⟩,⟨2,0x6ca392a6b55c06fcd4ff324,0x1001010111012,[.raw 2 0x1f77577 12 0x133022204013a0132012f06]⟩,⟨2,0x5caed4470f749f97153df8a,0x1001211010011,[.raw 2 0x1f75df5 27 0x323b323732331932192c012b01290a1f141d0a1b0a186417012f02]⟩,⟨2,0x7ffed10b03e6f5db2f96078,0x1000210101110,[.raw 2 0x1ff7757 11 0x13b02193c012b01261907]⟩,⟨2,0x5edaa34851066ab738a0150,0x110110200100,[.raw 2 0x35d7fdf 39 0x1380131012f0601913c143a019136693501cd33502f552d012b3c277823021e101a0a16028e1b]⟩,⟨2,0x681b07bd111b1376cb427a6,0x2010010000111,[.raw 2 0x3df7fd5 10 0x12c020131012f012d06]⟩,⟨2,0x94b0e4c1dfb152a2278fe,0x1020010001111,[.raw 2 0x1ff7f55 37 0x133012f012c064b384b3719354b34323203902f01290e260196230a1e01d21d6e19048d19]⟩,⟨2,0xd06917b4b4e1658fdaf156,0x1000110201110,[.raw 2 0x1fd7f57 35 0x13b020196387d3401963202932f01962e0c2b072609e22301f01d01821c780e079d17]⟩,⟨2,0x18ee509f3e0a2eaecb5d538,0x1010010000112,[.raw 2 0x1df7fd7 27 0x12c02143c0a3b053514340532142f012b021f021b021902110f17]⟩,⟨2,0x1b81ceda357b08941e185ea,0x121101110000,[.raw 2 0x375d5ff 37 0x4b384b3719354b34323203902f01290e260196230a1e01d21d6e19048d190133012f012c06]⟩,⟨2,0xd6afef1dc7dc6fb604ed9f6,0x110101000211,[.raw 2 0x35ddff5 10 0x13a0131012f06013902]⟩,⟨2,0x2cfde7f89fcc78d04b15f16,0x110101000102,[.raw 2 0x35ddfdf 12 0x13a0132012f060133022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t958.length) := [(0xf4febcff7bddc2529ba3542,13,44),(0x393183c18323e76ba3ffbc0,13,50),(0x135fcab52e86027ca4f601b0,13,51),(0xc658276a9c1bd6aef7067b2,13,53),(0x855120e49bc64449317211c,14,44),(0x17dc73fcca1d125a94a2572c,14,50),(0x1df959c3d7a3febcc1eb492,14,60),(0x235e418c788928959422b48,16,43),(0x38f4404694cfd6918a42b84,16,51),(0x9c14a90dc55f4cb902451ac,16,53),(0xfce2bb362be07d9ab05171a,17,54),(0x3ee27a5290be12da453699c,17,59),(0x2610696463089c13f5c65808,17,60),(0x126217e5a64f270e7a86e4aa,18,53),(0x705ff9ea0f22d5e76749e66,18,59),(0x4a8bb89a76d2ac4035e25ec,19,54),(0x1305b261194e5de9a60af9ca,21,60),(0x1ecba1d9d027e2f679b85fdc,22,35),(0x1e51a225149da7d038840b54,22,44),(0x68e1f7d4fe943c450435720,22,51),(0xcdc5022d7c1c23aec495ae6,23,52),(0xa7b9d838d423180ada01cf4,24,24),(0x17860e400869e038c5d11780,24,47),(0xb636babbe639094f922fbfc,24,55),(0x5ab9ddc8111e9f2572ad34c,25,25),(0x66496c38d4e592382afb924,25,50),(0x17711b89973f96c2b4bc3b64,26,52),(0xde1df75488e92a18a05a2ba,26,59),(0x3b432cca692647bd4fda5bc,27,47),(0x9917da32577dfd582647946,27,52),(0x5f82419c65d5f618e3e2480,27,54),(0x35872ab50f804e6f7fcdd3ae,27,60),(0x13f7788ed8dd20284eda83a6,28,52),(0x30ec5cf7c7058f02e16d93c,29,43),(0xe1803fffb7db95a25989488,29,52),(0x1a1806dc275c32a57b71ff70,30,47),(0xc547a2a4a592cb23406011a,30,50),(0x776256f862c255744be4350,30,59),(0x6e99eb02156a1bb7a266450,31,31),(0x104f4d6ec48f58f9a0b25126,31,47),(0x277d7abf783d4c8a02368478,31,54),(0x387ae435cdc0c28f341416da,32,60),(0x14b1b051d0ab2d191202ed46,33,47),(0x146e393ad027cd572da7e4a6,33,50),(0xbb6b4c33c69fd091987f366,33,52),(0x1816cce0eab178de2154cc48,33,59),(0x96d81729a37f6f3105fa5d2,38,47),(0x16e440ac4b44eebb82edf95,38,52),(0x13c5da33012e73cf268472,40,43),(0x1f28624687ea6f4ed484ec8,40,51),(0x75390d2660041868dd5321,40,53),(0x5931c971d88db8ef0e3e8ef,41,47),(0x48e75f1803c934b2858deec,41,52),(0x394a8cbcdb9c35245b0c5c,43,43),(0x1c4b5fd1fd6060641ae8686,43,44),(0x34b5cec260ce9567423ef19,43,45),(0xe211657f94e12358e304e49,43,47),(0x5ebd8aa859d71525fe78631,43,50),(0x61ba620b932f09fbce3180b,43,52),(0x3290e010e48e59a8f428c67,43,54),(0xe8b36a86fa11529c681dce,43,55),(0x999ef459a0fd412d34c9cdf,43,60),(0x364ae64dfc8bc823e0108830,48,48),(0x27d8673b6a2bc0373e659884,50,53),(0x14be14c5dc92261b1d7eee8b,55,55),(0xbd6d4729a68c957e6496b94,56,56),(0x1255b302fba955ee66fe0b8d,57,60),(0x27f22f351b15ac8584387867,58,60)]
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
theorem conclusion : AffineWireTree.Solves t958 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N958

namespace W113Vega13.C08.N959
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t959
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t959.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x5e6d4b69aab44bbad7a218,0x2000100111100,[.raw 2 0x3fdf55f 14 0x1300201390134012c020b02090a]⟩,⟨2,0xa1b9240903c447cbc63e6,0x1001200111100,[.raw 2 0x1f7f55f 12 0x13002090401390132012706]⟩,⟨2,0x1bb0fec6cfde06d810148a,0x1001010110102,[.raw 2 0x1f775df 25 0xd2b072a012602ac230a1a78183c0e02c50f01390133012f06]⟩,⟨2,0x4e52282e710c144b5c200,0x1121001010011,[.raw 2 0x177ddf5 27 0x536053505330a2f052d052c041d020e040d0f1301380133012f06]⟩,⟨2,0xbdf86b0d9fe1f54054588,0x110101020001,[.raw 2 0x35ddffd 15 0x1939012b0126190701380135013306]⟩,⟨2,0x2582c40b22494684d1987e,0x1001010121110,[.raw 2 0x1f77757 15 0x13801350133061939012b01261907]⟩,⟨2,0x34b8ae813c373ba35daca4,0x110201000011,[.raw 2 0x35fdff5 26 0x13902012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x30cbf1788bd132d160366,0x110101001012,[.raw 2 0x35ddf77 25 0x1390133012f060d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x31d3351b4a65638bb8e978,0x210101000011,[.raw 2 0x3dddff5 14 0x139020138013501330132012f0a]⟩,⟨2,0xc35d39bc407968c7a1026,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,0x1a978daf35bcb77d40c62e,0x1001211010011,[.raw 2 0x1f75df5 28 0x5539503750333731502c01292a1f201d16194c180a1301d717012f02]⟩,⟨2,0x9bb6f3d92f755de7aa5e6,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0x13389411215ae89b72ed40,0x1101001210001,[.raw 2 0x177ddfd 25 0x536053514320f2f0f2e1423021d04130212020e2815012702]⟩,⟨2,0x23f36a3c546ac2d62e8914,0x2010010000111,[.raw 2 0x3df7fd5 27 0x12c020a3905350a340532052f052d021d02180212021102101417]⟩,⟨2,0x22b8a1595a03ea723c4b6,0x1020010000111,[.raw 2 0x1ff7fd5 26 0x12c02193555343c2f012801260a200a1e2c1d141c0a1401a015]⟩,⟨2,0x307dbd90dc76e561f23cc6,0x120101111000,[.raw 2 0x37dd57f 23 0x323964342d2f022b1620141d021c16106911012c020904]⟩,⟨2,0x2840fdfad023a7a7bffaa,0x120101110000,[.raw 2 0x37dd5ff 37 0x5a39413805372d35413414320f30142f012b0a20081d020f080d461b0133012f012c020908]⟩,⟨2,0x962c62f163fffed3b184e,0x110200101100,[.raw 2 0x35ff75f 28 0x12f025539503750333731502c01292a1f201d16194c180a1301d717]⟩,⟨2,0x12e65519ab95aec1f5ed30,0x110110200110,[.raw 2 0x35d7fd7 21 0x1390238013501310127020b020d0133012f012e06]⟩,⟨2,0x17ccc8534230fb8ddabb4,0x110100200110,[.raw 2 0x35dffd7 29 0x139013801350603a9340b2b052a01283c1f0a1a32160a153c1203c213]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t959.length) := [(0x429f6926f2a80027f337a,3,40),(0x25fd09c6eb3ed89cb52f10,13,13),(0x764680cfeb2e912d95f0c,13,22),(0x68e4f51699a1ec3289b63e,13,51),(0x581dc8cb052ca9341fee6,13,53),(0x4788cb519ede57e52c8600,14,14),(0xa79d5fee2e2606a2adcc4,14,22),(0xd96d4a5acf351fa300ba0,14,53),(0x3c8c809839fb423d3d9ffa,15,53),(0x6e6b29e457c4f8bc4118,16,43),(0x2b488779e89841df6c0c2a,16,44),(0x33d9543e333bef1b85995e,16,53),(0x16c4a4a45abf7088f71ea8,17,17),(0x1320f63c681db7e4e20080,17,25),(0x2b45e23d2de58c0eb5cece,17,54),(0x2b2d8488518f0e2181518,18,31),(0x128e6a9537a0032b26ec,18,43),(0x21c231fa7762bff1ef7c20,18,53),(0x7e6ac17cdffb2e57b6ffc,19,53),(0x32cf2c75a007cb192f37a,20,44),(0x40fa462a7a28f256c33ace,20,56),(0x35cf1535f4563321dc854,22,30),(0xfb9e4678e92e6c243870,22,31),(0x57a11a30482e2f7e73ab74,22,44),(0x157c5dea2575ca097a4d18,24,24),(0x10fd87e215ec4a219c2a0c,24,38),(0x57a3bf6d02e0e54f29e8d0,24,48),(0x1c919c4b23c31938bc4c38,25,25),(0x21213b0387f95d397a6e60,25,27),(0x99782e291218ceffc604,25,29),(0xf7c1f3b06cb0d079750c4,25,32),(0x13ade19a97d18a85d7493c,25,53),(0x25f727483708e883a0950,26,35),(0x4d1ec1eff2042ac7291ca0,26,50),(0xc9da2f115942e86e5738e8,26,52),(0x159522a21055cf58065d0e,27,50),(0x48690253d77dc211e3184c,27,54),(0x32d684ee81daa88a92f89a,28,52),(0xffdabb58acf7d627727e0,29,29),(0x218ea0f7b3fe87e6f348a,29,40),(0x3411df774e673c14ec5de,29,41),(0x49a3ac0cc0d68be427314,30,35),(0x14d254b0ca4cec01c2bd0c,30,47),(0x14b71d047a7a304c08939c,30,52),(0x2eb590c2362ad1c51940ae,31,47),(0x38afdc254875fe4de01638,31,53),(0x1e188b443d85e414dcc24e,33,52),(0x4060339f587147b1814ae4,33,57),(0x38e324aeb62dcbaa3f05db,38,47),(0x736d28eef6361713de18f,38,50),(0x5a99b5e102b19dbc4bda4,38,51),(0x2400ae092878f992e136d9,38,52),(0x3f06e97ffa5b085cf8e49f,38,57),(0x16072ac2a548524763c81,40,43),(0x6f73964ee5f1a227919a1,40,44),(0x94164f29dd7057b3da8be,40,51),(0x17cd54d62fb661b85d0029,41,47),(0x10d10c4370f4af69b4d7f5,41,52),(0x79cf402b81f7d7e194d99,41,53),(0x10b43b6345d6ddda35d396,42,52),(0x295fbe3af296da1aa0307,42,56),(0xa3e040779cfd657f91076,43,44),(0x68d7c14ae155b683cf018,43,45),(0x28e91355334876b01caeef,43,47),(0x7e9e8ea5b9d9d8c0f08b5,43,50),(0x1cbe3bdd52c2e151e126e3,43,52),(0xc0f8e398fec66bfa0fee4,43,53),(0xc3df1d2ed0c2875c4c7f5,43,54),(0xb334dccf4ba20ec13b621,43,55),(0x2b1b66db21c01e5bb9d78f,43,57),(0x76c4f6f376f65986612614,55,55),(0x35bdeac214a93448d5d8e4,56,56)]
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
theorem conclusion : AffineWireTree.Solves t959 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N959

namespace W113Vega13.C08.N964
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t964
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t964.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x49a35050148fd99cfa67924,0x1000200111100,[.raw 2 0x1fff55f 25 0x1300214390f350a2f021f041d061b02130212040e0a0b1915]⟩,⟨2,0xe3be6f0dbd12b8bf022657a,0x1000100121100,[.raw 2 0x1fdf75f 32 0x1300223393738233719351e341932032b28230420241e2e1d0c0e1a0d01aa1b]⟩,⟨2,0xed01c03f3d54526cda343a4,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x96c43a6a8564c18cab49f5a,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x72d721c7b17f100e0af2b2a,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x12e0214390538142f012b0a220e1e021d081b02180c103c15]⟩,⟨2,0x885b0ca0731ce1e0cc91c8a,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x12e020138022404]⟩,⟨2,0x817dbec1aaa38300df9c33e,0x1001001210011,[.raw 2 0x1f7ddf5 41 0x12e02010402f73906b93804a637079d35079d3214f32f212b0b29072805941e02ca1802ca101ac819]⟩,⟨2,0x43507821898431c31c9ea1a,0x110110001112,[.raw 2 0x35d7f57 8 0x138022404012e02]⟩,⟨2,0x3d7077f95fe4403b2c12448,0x111011020011,[.raw 2 0x3575ff5 32 0x23393738233719351e341932032b28230420241e2e1d0c0e1a0d01aa1b013002]⟩,⟨2,0x9fb040cdb2cc8503b007b0e,0x1001020110100,[.raw 2 0x1f7f5df 14 0x1370201350133012f020b02010a]⟩,⟨2,0x407cd0257ae656e9e1dc92a,0x111010001112,[.raw 2 0x3577f57 8 0x13802012e022404]⟩,⟨2,0xa210f2ddad5930dbaa03804,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x130020a390a380a3505321e2f0a23041e061d0c190212060e1917]⟩,⟨2,0x4c0e917f504ec5014c79ae6,0x1001200111100,[.raw 2 0x1f7f55f 12 0x1300209040135020b020106]⟩,⟨2,0x1ed0d38a94fe01a12f9986a,0x121101111000,[.raw 2 0x375d57f 26 0x323923343c2f192d02260a200a1e221d1e1c0a0e01a015012c02]⟩,⟨2,0xa9681c384abb0fe404168a,0x10110001112,[.raw 2 0x3dd7f57 14 0x13801350130020108012e020b04]⟩,⟨2,0x2a1625168c5b8ad38a0027a,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x409fc8a7da8cf88d1069016,0x1201011010001,[.raw 2 0x1f75dfd 8 0x13202012f020104]⟩,⟨2,0xd3c6c96cd597c13782a78a,0x1001211010011,[.raw 2 0x1f75df5 25 0xa390a3505330a310f30052d052c021d061b02131415012f02]⟩,⟨2,0x8348fef546b1d7fbdb894,0x1021011010001,[.raw 2 0x1f75dfd 36 0x4b384b3501e1341932192f4b2e4b2d02ac2c052b022808265a1d140e02de1b012f020104]⟩,⟨2,0x45bf7d8141fdbccd47d830,0x110110201110,[.raw 2 0x35d7f57 25 0x14390538142f012b0a220e1e021d081b02180c103c15012e02]⟩,⟨2,0x112ad5fc6696bff274e167c,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,0x7f806b6706b042f525cbd4,0x110121001011,[.raw 2 0x35ddf75 14 0x1350133012f020b02010a013702]⟩,⟨2,0x722a3a41a7c66699d72ba26,0x1020010001111,[.raw 2 0x1ff7f55 23 0x133012f012c06053705340a2f05250220061d02190f0f]⟩,⟨2,0x38650dff7945ea2c74bf5a,0x10120101100,[.raw 2 0x3ddf75f 13 0x1360135012f01270209013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t964.length) := [(0x1aa13800fa34964ec365a894,12,43),(0x1324daefdf928556e80725f4,13,14),(0x12e639e53cb20ca22c0f304,13,43),(0x1b4d8b4a453c4b3a9bf4df5e,13,44),(0x428388c066f3afb2c30690c,14,16),(0x1450d771ddd5894605113d8,14,22),(0x134f79ad1892cb1e4b4ee,14,38),(0x26d6f71833e5449dd0b23346,15,47),(0x19b798ff6fe917cc4e0fb12c,16,44),(0x1b0de133fa85ed2f434b80ac,16,56),(0xb07d871b38cf451163c0804,17,17),(0x12bcebf1ed7f17f37aef4a,17,42),(0x3864073c9c4f6c72033df4,18,43),(0x17affef650000fe46a387fa,18,49),(0x12cc1657079fcf8556abdd46,18,50),(0x3eb2d789ce63c4b76e6bd90,19,19),(0x276fa40e9a978a3af07b300,20,35),(0x83b1ac21886878014a2c256,20,52),(0x3058d68365f12b87815d886,20,55),(0xca0543c476b7debfdcda1c,20,57),(0x18ab24bd72dd3ac245d4c690,22,44),(0xa8baeb7e7de0aa5c922bbea,22,57),(0x19c7cb9101aa72ed8ca248c,23,52),(0x62c1154d60d5224321f8910,24,30),(0xdfb7cf07d48c3144a959684,25,25),(0x1f6e66d6685d34cdb345c554,25,29),(0x9c7b821140fde7c9be582f0,25,45),(0x7b122830a8eaf9e82c2652e,25,53),(0x12a84380042962d3797ad932,26,57),(0x9425c6dbbb0a6d85fda8d78,27,29),(0x1ad5180c150b15bd0ac422e4,27,45),(0x3a32648d0dc854cdfc1b3d90,27,53),(0xacca5ba4749d195935d37a8,28,29),(0xb637eadc2f551d3158eef94,28,53),(0x7cdb34a25086527d56c2548,29,29),(0x18d23d22f6bd2fbaca82dcec,29,30),(0x6653f87d62f2653cf1c934,29,38),(0x2f18f7ab8e4906ca0434d92,29,43),(0xcce7fa833ef26ec549dae26,30,45),(0x526b28f0924e3a11b067a4e,30,53),(0xffe93c7d7d5c3934ee3f226,32,53),(0x59841f724a116ce5c9843dc,33,44),(0xf5f17277d56a3d4f83d9432,33,47),(0x32ca1a9caa95d72f0cab19c,33,56),(0xe319c89403d15ef20136f20,33,57),(0xcdf6bae756804248dc2d32,35,40),(0x18c6ed836e162bdd94c6990,38,46),(0x33077e0bed122c1cbe6a12e,38,47),(0x37be81c02e4c3ef55f7f706,38,53),(0x9309d74a84458f5eae15db2,38,57),(0x262c731f08cce045e3861a0,40,51),(0xb76e4dd5861c4c429b9360,40,56),(0x352370676c2b0f15a51337f,40,57),(0x67bb9abc3900141b5f747bf,41,47),(0x1c6cec115e49e75398385ca,41,56),(0x60e06983a5c7e2067b87856,41,57),(0x41439521fa8acfbf4dc9dcc,42,46),(0x3d2965c5acf805c3241697b,42,47),(0x19d9e2c401a74589c8e012f,42,55),(0x4a0e0b50ceee16f63c1e21f,42,57),(0x1cb31867632ed99560cf133,43,45),(0x4d5f2be51075f97dd8fa45e,43,46),(0xc271d15d09d0c985b3b5578,43,47),(0x43d3036663c39c03be70c3c,43,50),(0x82b368a3c5fcbfb22e4b285,43,53),(0xc8147f0bfdfbe39a36a9fbe,43,57),(0x44dcfd689abaa62146d9cbb,45,55),(0xc3e32a8e008d8d924552c12,53,53)]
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
theorem conclusion : AffineWireTree.Solves t964 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N964

namespace W113Vega13.C08.N966
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t966
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t966.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5502d,0x1000200111100,[.raw 2 0x1fff55f 27 0x130021e3a0f382335053405320a2f041e061d081b0619060e3217]⟩,⟨2,0x1d987,0x1001010210011,[.raw 2 0x1f77df5 33 0x2933a0196387d377d3501962c062b012902ac2201b4190a1804d815012f020604]⟩,⟨2,0x2153f,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,62752,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,55452,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,84425,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,93565,0x10110201100,[.raw 2 0x3dd7f5f 24 0x1360135012f01270209013a01390131012e02230201020d]⟩,⟨2,1780,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,42876,0x1101201011011,[.raw 2 0x177dd75 16 0x13a013901330601370135012f020108]⟩,⟨2,50169,0x110101001102,[.raw 2 0x35ddf5f 35 0x1390133012f0602933a0196387d377d3501962c062b012902ac2201b4190a1804d815]⟩,⟨2,3042,0x121101010001,[.raw 2 0x375ddfd 43 0x2933901af384b354b3201962f01af2e4b2d0a2b0b280e2602fc1d46181e0e08e51b0134012f012c020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t966.length) := [(2487,0,0),(5669,0,1),(5493,0,2),(5229,0,3),(5218,0,4),(5101,0,5),(5538,0,6),(5513,0,7),(5269,0,8),(5734,0,9),(5875,0,10),(5072,0,11),(5089,0,12),(2221,1,1),(5167,1,2),(5236,1,3),(5518,1,4),(4816,1,5),(5185,1,6),(5361,1,7),(5495,1,8),(0x64f8df,1,9),(5260,1,10),(5799,1,11),(5229,1,12),(0x227583,1,14),(0x123bbd,1,46),(0x60fe8,1,51),(0xa33af9,1,53),(0x4c3aea,1,56),(0x857352,1,58),(2061,2,2),(5654,2,3),(5883,2,4),(4994,2,5),(6230,2,6),(5083,2,7),(6073,2,8),(4849,2,9),(5292,2,10),(5853,2,11),(4758,2,12),(2546,3,3),(5065,3,4),(5520,3,5),(4918,3,6),(5791,3,7),(4755,3,8),(5833,3,9),(5520,3,10),(5495,3,11),(5202,3,12),(2338,4,4),(5684,4,5),(5048,4,6),(5891,4,7),(4820,4,8),(5854,4,9),(5481,4,10),(5262,4,11),(5207,4,12),(2306,5,5),(5680,5,6),(5055,5,7),(6164,5,8),(5626,5,9),(5536,5,10),(5351,5,11),(5176,5,12),(2156,6,6),(5624,6,7),(4271,6,8),(5672,6,9),(5247,6,10),(5238,6,11),(5770,6,12),(2095,7,7),(6399,7,8),(4211,7,9),(4624,7,10),(4691,7,11),(6171,7,12),(1612,8,8),(5824,8,9),(5816,8,10),(5955,8,11),(5239,8,12),(1747,9,9),(4441,9,10),(5090,9,11),(6343,9,12),(0x1a91cc,9,53),(2149,10,10),(4913,10,11),(6086,10,12),(2053,11,11),(6111,11,12),(0x406cb7,11,51),(1955,12,12),(0x6f6ea,13,47),(0x2e9ac,13,56),(59174,14,24),(25757,14,43),(62181,14,55),(97327,14,56),(0xc218c,15,47),(69702,15,52),(0x26d4f,16,51),(49022,20,52),(0x68ebe,23,52),(90378,24,29),(0x5ded3,24,35),(0x1957c,24,46),(0x7b77f,24,47),(63180,24,52),(0x734da,24,53),(81157,25,29),(0x2ab01,25,53),(0x2d3ed,27,47),(0x21d95,29,30),(34882,29,43),(62139,29,47),(0x6304b,29,50),(0x28f7c,29,52),(0x7fec4,29,53),(0x47d59,29,56),(0x5ad94,30,53),(0x40960,31,47),(19707,33,47),(99743,33,52),(0x2ff1c,33,58),(0x2360f,35,43),(0x21e5ef,35,55),(0x17e90a,35,56),(0x3194d9,35,58),(0xc8474,36,52),(0x1c956,43,44),(76470,43,47),(97780,43,51),(0x2e243,43,53),(0x26d5a,43,58),(0x229f2d,44,44),(0x20afe7,44,47),(0x21459,44,48),(0x95d76,44,51),(0x2bdcd5,44,52),(0x2768d,44,56),(57437,44,58),(39783,45,52),(32268,46,56),(64741,47,50),(0x12180f,47,53),(0x176db0,47,56),(0x1c1768,48,58),(0x264fc6,51,54),(0x40773,51,55),(0x2f50f,51,56),(0x7454e,51,58),(0x1af295,52,53),(0x79be4,52,57),(10792,53,53),(0x159957,53,56),(0x9f992,54,58),(0x394d3,55,58),(0x865e4,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(345,![23,1,-1,-2,-32,27,4,15,24,11,-40,-5,-22]),(894,![23,-7,-24,1,9,15,1,5,-26,-32,-9,40,-3]),(82,![7,13,37,-6,-12,25,-34,-7,-30,-19,-19,-21,40]),(1940,![16,-40,7,-5,6,-19,-17,-4,6,14,-11,7,11]),(1097,![6,3,-15,17,16,-8,18,-36,40,-38,-24,-18,24])]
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
theorem conclusion : AffineWireTree.Solves t966 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N966

namespace W113Vega13.C08.N967
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t967
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t967.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x8aa6168a8691a720,0x1000100111200,[.raw 2 0x1fdf57f 12 0x13002013a020b0209020108]⟩,⟨2,0xe44a3e26ec876260,0x1000100121100,[.raw 2 0x1fdf75f 31 0x130020a3a193814370f351e34052f012b0a23081e121d0c0d320b3c01461b]⟩,⟨2,0x11b763198b826420,0x1000100121110,[.raw 2 0x1fdf757 45 0x13002010407b63a0da4380baa3708e535129534109b32158c2f442b032803f42303ae1e09ec1d068c0d25f21b]⟩,⟨2,0x57e36f4b951c740,0x1100100111200,[.raw 2 0x17df57f 12 0x130020b04013a0209020106]⟩,⟨2,0x576a613d83040580,0x10110201100,[.raw 2 0x3dd7f5f 17 0x1360135012f01270209012e020b020106]⟩,⟨2,0x48e132f6ad6f1a40,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x1d00a81a441fa620,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,0x1032d4d530bed60,0x1100100121110,[.raw 2 0x17df757 31 0x130020b020106193a1438143714353c34142f0f2c012b181d0214020d4117]⟩,⟨2,0x39e5eb83b1e1fa80,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12d02013a020b020106]⟩,⟨2,0x2330ab1a6eb26c00,0x110011000211,[.raw 2 0x35f5ff5 12 0x13a020b0201060130020904]⟩,⟨2,0x1cc3572a6ef884e0,0x111011020011,[.raw 2 0x3575ff5 31 0xa3a193814370f351e34052f012b0a23081e121d0c0d320b3c01461b013002]⟩,⟨2,0x183a2e717eec6200,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x60c3310efc230f40,0x1001010111012,[.raw 2 0x1f77577 8 0x133022204013902]⟩,⟨2,0xa1480536b0ab0620,0x110012000111,[.raw 2 0x35f7fd5 10 0x13a020b020106012d02]⟩,⟨2,0x5ddd64486d32c400,0x121101010001,[.raw 2 0x375ddfd 41 0x4b3a01fa397d384b3201962f7d2e4b2d082b0d280a2602f21d50181e0e089a1b0134012f012c020108]⟩,⟨2,0x1ee0bef6457ab00,0x121101010011,[.raw 2 0x375ddf5 27 0x1290a21201d051c051b051a05140511050d69130134012f012c06]⟩,⟨2,0x1c3a750c98825680,0x1201011010001,[.raw 2 0x1f75dfd 8 0x13202012f020104]⟩,⟨2,0x14a49ce43e6caba0,0x110110001112,[.raw 2 0x35d7f57 8 0x138022404012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t967.length) := [(0x374b2669f5ac66580,1,16),(0x3a64891fa110ac780,1,20),(0x2cc79dc70f7be6080,1,30),(0x1619e2893c320d20,1,40),(0x63ccbcfb4b0a0bc0,1,42),(0xa0246eb10aa34faa0,1,53),(0x1959f422b986be2c0,3,16),(0x8c3a3cd2373d2c980,3,51),(0x12745acf1e3895900,13,44),(0x30b14505319288276,13,47),(0x2e74b814e47ebc0c0,13,51),(0x17006765a0fc8620,14,58),(0x1dac45d5f1ea1402a,15,47),(0xd9496899eac30f00,16,29),(0x2099adc14a8aade0,16,43),(0x271b1ec043ed86f40,16,44),(0x18f1d8e84e4a08e76,16,47),(0x37c7da9489ee58ca0,16,52),(0x7fe4ef42d271c140,16,56),(0x1225eb0477123e5c0,16,58),(0x59f1f73d75ad900,17,17),(0x1b72706f2168d0ec0,18,35),(0x10ed04239dbba7c0,18,51),(0x800558e869977400,18,52),(0x252a389f14e917a0,19,56),(0x123bd3e4cc6484300,20,52),(0x1beedd02b08c4f020,20,56),(0x21e961b52aaee5eb6,23,47),(0x2dba92b0e0f10780,24,29),(0x7d574577a531be0,24,43),(0x9dd3d1ef7be3900,24,55),(0x1a312e8dd7d3dd920,24,58),(0x7ee4aced58799860,25,47),(0xc982e7148a1d01a0,25,56),(0x96d024875fd4acb6,26,47),(0x1082d50b6439aeb80,29,29),(0xac9515995ede43c0,29,34),(0x160adbddee2bf660,29,43),(0x18f2a09017cdd5cc0,29,48),(0xfe53dc53a3a0a700,29,50),(0x2612f4599a7b804c0,29,52),(0x2680056b296f2e720,29,53),(0x2aca4f1d18fad740,30,44),(0xa10a54a3d39e5760,31,47),(0x17ecd28d749308f40,32,51),(0x27d42f0f3bf2572b6,33,47),(0x5f79d2eca941faf40,34,34),(0x5da36c610625df80,34,43),(0xd5256193bba57b380,34,52),(0x803b3db4a8b7fa2e0,35,50),(0x511fd73bc8a276040,35,51),(0x44419074433b5c860,35,53),(0x1803b317e8c9ef5f,38,47),(0x194baea2f0ebc240,40,47),(0x1e3bbb6097f6c450,43,45),(0x5fff9c431c1a28d0,43,51),(0x1d7f2adb35fe42a0,43,53),(0xa89fb22643b969a0,44,50),(0x48804911867014a40,44,52),(0x1aac11a24f888d20,44,56),(0x329f9992701c15fb0,44,58),(0x841ce03481657bb00,45,52),(0x123b319c12a3aac50,46,50),(0xb4c676e6cfa9cde9,47,51),(0x2ac73404b08ae8b60,48,48),(0x10b674068deee1a60,48,51),(0x4367086089db38b80,49,51),(0x19be755d0a096d660,50,50),(0x246dd7ce7ed7bd770,50,51),(0x283d249508fd07c90,51,52),(0x6ef755ed3ae5332b0,52,53),(0x31ba213f5f5d43450,53,53),(0x4e6778ba935122b00,53,56),(0x1a6822bbbb9bf08e0,53,58)]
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
theorem conclusion : AffineWireTree.Solves t967 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N967

namespace W113Vega13.C08.N968
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t968
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t968.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,88606,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x204af,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,0x37d9a,0x1001010121100,[.raw 2 0x1f7775f 25 0x1360219380f2f012b0a2302210a1f0e1d0410080d1e013715]⟩,⟨2,6652,0x1001010121110,[.raw 2 0x1f77757 36 0x13602010401fa3801fa3501fa3203db2f0b2b012864210a206e1d0a100a0e5a0d068719]⟩,⟨2,0x1a349,0x110101020001,[.raw 2 0x35ddffd 36 0x1fa3801fa3501fa3203db2f0b2b012864210a206e1d0a100a0e5a0d0687190136020104]⟩,⟨2,0x202a7,0x10110201100,[.raw 2 0x3dd7f5f 17 0x1360135012f01270209012e020b020106]⟩,⟨2,34644,0x1020010000111,[.raw 2 0x1ff7fd5 30 0x12c0201b93401872f02260a200a1e5e1d1e1c0a1a0a160a111410028417]⟩,⟨2,76203,0x111211000011,[.raw 2 0x3575ff5 12 0x135020b0209020108013002]⟩,⟨2,49206,0x120101010001,[.raw 2 0x37dddfd 42 0x1fa3801fa3501fa3203db2f0b2b012864210a206e1d0a100a0e5a0d0687190134012f012c020902010a]⟩,⟨2,44746,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,36598,0x110211000011,[.raw 2 0x35f5ff5 12 0x135020b0201060130020904]⟩,⟨2,1678,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913012f02]⟩,⟨2,5829,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,12728,0x1021010101110,[.raw 2 0x1f77757 42 0x134012f012c020902010a01fa3801fa3501fa3203db2f0b2b012864210a206e1d0a100a0e5a0d068719]⟩,⟨2,17260,0x1000200111100,[.raw 2 0x1fff55f 12 0x130020135020b0209020108]⟩,⟨2,19669,0x1001200111100,[.raw 2 0x1f7f55f 12 0x1300209040135020b020106]⟩,⟨2,6060,0x121101111000,[.raw 2 0x375d57f 30 0x1b93401872f02260a200a1e5e1d1e1c0a1a0a160a111410028417012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t968.length) := [(2721,0,0),(4732,0,1),(3990,0,2),(4483,0,3),(4504,0,4),(4421,0,5),(3557,0,6),(5066,0,7),(3843,0,8),(4873,0,9),(6015,0,10),(4513,0,11),(4093,0,12),(0x105893,1,1),(4576,1,2),(4593,1,3),(4692,1,4),(4617,1,5),(4646,1,6),(4612,1,7),(4622,1,8),(4636,1,9),(4631,1,10),(0x2ed831,1,11),(4603,1,12),(0x7bd12,1,29),(0x2fe701,1,34),(0x1f22bd,1,35),(0x16c08d,1,44),(0x47907,1,49),(0x253f2e,1,51),(0x10e05e,1,53),(2975,2,2),(4815,2,3),(4136,2,4),(4582,2,5),(5321,2,6),(4970,2,7),(4866,2,8),(3930,2,9),(3721,2,10),(4049,2,11),(5627,2,12),(2401,3,3),(4689,3,4),(4663,3,5),(4536,3,6),(4657,3,7),(4675,3,8),(4447,3,9),(4376,3,10),(4566,3,11),(4970,3,12),(0x455b5,3,43),(2424,4,4),(4216,4,5),(4847,4,6),(4414,4,7),(4884,4,8),(5099,4,9),(5061,4,10),(5253,4,11),(4475,4,12),(2385,5,5),(3974,5,6),(5396,5,7),(4136,5,8),(4967,5,9),(5514,5,10),(3991,5,11),(4475,5,12),(3340,6,6),(3893,6,7),(5922,6,8),(4895,6,9),(3392,6,10),(5822,6,11),(5184,6,12),(2473,7,7),(4092,7,8),(3982,7,9),(4217,7,10),(3611,7,11),(4749,7,12),(2792,8,8),(4915,8,9),(3936,8,10),(5623,8,11),(4971,8,12),(2498,9,9),(4385,9,10),(4993,9,11),(3964,9,12),(0x98f69,9,30),(0x11d457,9,35),(2349,10,10),(4428,10,11),(3720,10,12),(2860,11,11),(4248,11,12),(0x22f841,11,35),(13638,11,43),(0x4921b8,11,51),(2805,12,12),(31090,12,43),(0xd4d86,13,47),(0x2fd2e,13,51),(3589,14,43),(8817,14,55),(3746,16,43),(0xe1006,16,47),(40536,16,55),(0x3c735,17,56),(0x5b606,18,52),(0xe2e91,24,35),(0xa6414,24,52),(80420,24,56),(23936,25,55),(26718,29,29),(0x31a27,29,49),(0x6d92f,29,51),(0xaecaf,29,53),(0x7799d,29,56),(0x59a84,30,47),(0x109590,30,51),(0x91e5c,31,47),(0x8647a,31,52),(0xa3306,33,47),(0x3132c,33,56),(0x6d6be,35,49),(0x139803,35,53),(0x221fa0,36,47),(13181,42,52),(10655,43,44),(3914,43,47),(19770,43,50),(916,43,56),(0x8d8e4,44,44),(0xb0de6,44,47),(0x21899e,44,51),(0x10bdcd,44,52),(0xb8af2,44,53),(0x9218c,47,53),(0x196a10,47,56),(0x2e3c7,48,56),(0xa63e3,49,51),(9006,50,55),(73322,51,53),(0x178545,51,56),(0xcb455,52,53),(0x47b65,53,54),(28829,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1646,![16,0,-38,2,25,7,17,-40,11,-7,-4,17,-17]),(339,![19,0,-32,0,3,8,-40,10,-20,7,39,-18,-22]),(656,![9,0,-32,-1,25,-7,15,-31,15,22,1,40,-23]),(998,![8,0,0,40,-2,-17,5,8,-4,4,4,3,4]),(320,![10,0,11,-5,5,21,7,-16,2,-10,-40,7,0]),(1720,![28,0,20,-7,-17,15,-33,19,-40,-5,4,-5,-4]),(98,![15,0,-9,33,9,-13,-2,1,-2,-40,-1,-13,12]),(88239,![1,0,-1,0,-2,0,-2,2,-1,1,4,-4,-2]),(565,![26,0,-13,11,8,-40,-8,-10,-2,-22,28,16,7]),(436,![9,0,32,-12,-16,0,-22,22,-40,15,3,36,10]),(1034,![10,0,-20,-39,-4,3,22,-22,3,26,16,30,-40])]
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
theorem conclusion : AffineWireTree.Solves t968 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N968

namespace W113Vega13.C08.N969
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t969
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t969.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x60082bc,0x1000200111100,[.raw 2 0x1fff55f 14 0x1300201350131012f020902010a]⟩,⟨2,0x465ff3,0x111211000001,[.raw 2 0x3575ffd 14 0x1350131012f0209080130020104]⟩,⟨2,0x670f27c,0x111211000011,[.raw 2 0x3575ff5 14 0x1350131012f020902010a013002]⟩,⟨2,0x35a4d6f,0x110121000011,[.raw 2 0x35ddff5 12 0x1350131012f020108013602]⟩,⟨2,0x663f10a,0x1001020111100,[.raw 2 0x1f7f55f 12 0x1360201350131012f020108]⟩,⟨2,0x58581a2,0x1001200111100,[.raw 2 0x1f7f55f 14 0x13002090401350131012f020108]⟩,⟨2,0x2dec9c0,0x2010010000111,[.raw 2 0x3df7fd5 10 0x12c020131012f012d06]⟩,⟨2,0x4dbbb5b,0x10120101100,[.raw 2 0x3ddf75f 13 0x1360135012f01270209013102]⟩,⟨2,0x742c353,0x10110201100,[.raw 2 0x3dd7f5f 19 0x1360135012f012702090131012f012e020108]⟩,⟨2,0xeadff6,0x2110010000111,[.raw 2 0x35f7fd5 10 0x131012f012c06012d02]⟩,⟨2,0x1ac8331,0x1201011010001,[.raw 2 0x1f75dfd 8 0x13202012f020104]⟩,⟨2,0x4944a3e,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,0x68fe4bd,0x2101101111000,[.raw 2 0x375d57f 10 0x131012f012d06012c02]⟩,⟨2,0x2e205c8,0x121101010001,[.raw 2 0x375ddfd 27 0x1935192f022b02261e1d0a120a0e320964110134012f012c020108]⟩,⟨2,0x45462,0x110100201100,[.raw 2 0x35dff5f 26 0x12f02012901260a210a1e141a40190a170a150a130a0d01d215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t969.length) := [(0x6a6e8,0,0),(0xd4f65,0,1),(0xd4e02,0,2),(0xd50c4,0,3),(0xd5210,0,4),(0xd4b93,0,5),(0xd4c85,0,6),(0xd4fe7,0,7),(0xd4f69,0,8),(0xd4de6,0,9),(0xd5174,0,10),(0xd4ea9,0,11),(0xd4f78,0,12),(0x6a744,1,1),(0xd4ee5,1,2),(0xd4de5,1,3),(0xd4d01,1,4),(0xd4efb,1,5),(0xd4eb0,1,6),(0xd5124,1,7),(0xd4e9b,1,8),(0x13a375ceb,1,9),(0xd5137,1,10),(0xd4d76,1,11),(0xd4da1,1,12),(0xcde470d8,1,34),(0x5543e0d5,1,35),(0x47c11c98,1,44),(0x6fd0f997,1,47),(0x4437bb75,1,50),(0x3cc1fb35,1,52),(0x3df4746a,1,53),(0x6a791,2,2),(0xd4cba,2,3),(0xd4cae,2,4),(0xd4f5b,2,5),(0xd508d,2,6),(0xd52fd,2,7),(0xd4ed9,2,8),(0xd50e6,2,9),(0xd50b4,2,10),(0xd4fd5,2,11),(0xd4bdc,2,12),(0x6a574,3,3),(0xd49e8,3,4),(0xd5415,3,5),(0xd5125,3,6),(0xd4eff,3,7),(0xd5071,3,8),(0xd5474,3,9),(0xd5100,3,10),(0xd4a45,3,11),(0xd49ee,3,12),(0xc7482710,3,44),(0x1aefa4d6,3,49),(0x370779ab,3,52),(0x3d394d2d,3,55),(0x6a3d5,4,4),(0xd5509,4,5),(0xd5293,4,6),(0xd4e19,4,7),(0xd50fd,4,8),(0xd5598,4,9),(0xd5158,4,10),(0xd4847,4,11),(0xd488a,4,12),(0x6a3c4,5,5),(0xd4a88,5,6),(0xd510c,5,7),(0xd4ea0,5,8),(0xd4b58,5,9),(0xd51ef,5,10),(0xd50f0,5,11),(0xd533f,5,12),(0x6a748,6,6),(0xd5186,6,7),(0xd4e48,6,8),(0xd4d23,6,9),(0xd4ecd,6,10),(0xd53d4,6,11),(0xd5095,6,12),(0x6a324,7,7),(0xd50f6,7,8),(0xd4b65,7,9),(0xd49af,7,10),(0xd4c82,7,11),(0xd56fb,7,12),(0x10a5cfd0,7,55),(0x6a661,8,8),(0xd4e5c,8,9),(0xd4d1f,8,10),(0xd541a,8,11),(0xd4dfd,8,12),(0x6a4e2,9,9),(0xd4aa2,9,10),(0xd52ff,9,11),(0xd564e,9,12),(0xba2f14d1,9,35),(0xe693fc6,9,52),(0x60881bc7,9,53),(0x6a3b9,10,10),(0xd52e7,10,11),(0xd537e,10,12),(0x6a232,11,11),(0xd4ead,11,12),(0xd5b7a644,11,35),(0x17188b8e,11,47),(0x5ae8f1b0,11,52),(0x6a26f,12,12),(0xc9c0011,13,55),(0x2c6a3cc,15,55),(0x502d3a,16,43),(0xdaef660,16,47),(0x2e98d55,16,54),(0x1471b912,24,35),(0xe06e395,24,52),(0x691ff5,25,43),(0x2a99c26d,25,51),(0x2ba0cfb,26,55),(0x21b5d9e4,27,35),(0x2345c6a,29,35),(0xaf79ed,29,43),(0x17fc81ac,29,48),(0x25af88e7,29,51),(0x7ba468e,29,53),(0x23aad2b6,30,55),(0x19a198b8,31,55),(0x791236b,32,45),(0x15442ec,32,46),(0x11fa00af,32,55),(0x4fd90,33,45),(0x75b525,33,46),(0x13cc799,33,55),(0x422378d,34,43),(0x78126aaa,34,51),(0x1249eeb1,35,47),(0x170392cd,35,53),(0x9620fb89,36,47),(0x7379c0,37,43),(0x35b09ac,43,44),(0x8e4ff8,43,45),(0x7d1317d,43,47),(0x28b4d5e,43,50),(0x3ae4a44,43,52),(0x2229ec4,43,55),(0x3a4939d3,44,44),(0x2f136098,44,47),(0x1a02d5e8,44,48),(0x2cf9eec1,44,52),(0x658eaa24,44,54),(0xf7d5874,45,48),(0x65ea773a,47,48),(0x204b0f4a,47,49),(0x4511038a,47,52),(0x6312c91e,48,52),(0x3d63a516,50,51),(0x5c4590ea,52,54),(0x460b5e19,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1a806,![4,1,-23,20,22,-12,-40,14,-12,-7,22,-7,-5]),(0x91fd0,![7,3,16,26,34,-13,-8,-33,-10,-32,-38,32,40]),(0x5b365,![20,-1,1,-20,-33,40,21,8,-14,13,-24,17,-28]),(0x145df8,![8,-15,-8,-7,-14,-17,-18,40,-14,10,40,-10,-28]),(0x49e1635,![1,4,1,2,-2,2,-2,2,-3,-4,0,-2,2]),(0x1fe01,![10,-4,15,-26,-35,23,33,-38,22,13,-8,-40,10]),(0x7a45d,![4,5,-11,-27,2,25,8,0,-2,37,-10,35,-40]),(0x10878c,![4,10,9,-22,-38,0,-5,40,-14,-9,27,-12,-15])]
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
theorem conclusion : AffineWireTree.Solves t969 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N969

namespace W113Vega13.C08.N970
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t970
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t970.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1cb63db0e815df007edc6,0x2000100111100,[.raw 2 0x3fdf55f 16 0x13002013601340131012f012c02090c]⟩,⟨2,0x176f56bb0949de1abc28,0x1000200111100,[.raw 2 0x1fff55f 17 0x13002013601350231012f01270409020d]⟩,⟨2,0x3f833e92addb60a70b52,0x1001200111100,[.raw 2 0x1f7f55f 17 0x130020904013601350231012f0127020b]⟩,⟨2,0xf317e701d9b13bb0445a,0x110201000011,[.raw 2 0x35fdff5 26 0x13602012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x109c976a2aa3323300ba4,0x110101000012,[.raw 2 0x35ddff7 35 0x1360201af3402933202932f152b032a0326461f018c1a6e18018c162815461106a019]⟩,⟨2,0x6017828b603a457c8584,0x2111011000011,[.raw 2 0x3575ff5 16 0x13601340131012f012c02090c013002]⟩,⟨2,0x27d02acca0266425c44c,0x1101021010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xa44939def247f066a5a4,0x1001211010011,[.raw 2 0x1f75df5 32 0x1fa360196334b314b304b2c022a0326141f321d0a1b3c19781802ac19012f02]⟩,⟨2,0x37d7d57a70c0616afd8c,0x110101001012,[.raw 2 0x35ddf77 25 0x1360133012f060d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x68633ac159a38cb01f0c,0x2010010000111,[.raw 2 0x3df7fd5 10 0x12c020131012f012d06]⟩,⟨2,0x1c9765f7e1db662f9010,0x1020010000111,[.raw 2 0x1ff7fd5 30 0x12c0201b93401872f02260a200a1e5e1d1e1c0a1a0a160a111410028417]⟩,⟨2,0x25ec7b1cc534fe26c09e,0x1001011210001,[.raw 2 0x1f75dfd 13 0x1934012b012a1907012f020104]⟩,⟨2,0x27eeff934419497ec8ae,0x1101001210001,[.raw 2 0x177ddfd 10 0x131012f012e06012702]⟩,⟨2,0xa7e7e06a75d6d0772804,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,0x1ec3a2bc4ffcfea6ea00,0x210100101110,[.raw 2 0x3ddf757 8 0x12f020104013202]⟩,⟨2,0x309f8f3c7a8dbee1e7ba,0x10210101110,[.raw 2 0x3df7757 12 0x12702013601320130020908]⟩,⟨2,0x56de0cce8c40ef635b92,0x120101111000,[.raw 2 0x37dd57f 23 0x323664342d2f022b1620141d021c16106911012c020904]⟩,⟨2,0x828b141ee435c84160e0,0x1021010000111,[.raw 2 0x1f77fd5 23 0x12c020904323664342d2f022b1620141d021c16106911]⟩,⟨2,0x732689a417ebaae40f28,0x1001010110102,[.raw 2 0x1f775df 25 0xd2b072a012602ac230a1a78183c0e02c50f01360133012f06]⟩,⟨2,0x37b3714f3d8b59b6ba02,0x1001010111102,[.raw 2 0x1f7755f 35 0x1af3402933202932f152b032a0326461f018c1a6e18018c162815461106a019013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t970.length) := [(0x900aad8d1c77a737a15c,1,40),(0x409d645c9cd7a3d0aa9b0,3,13),(0x4f71a3635d01f3cbb690,3,33),(0x5e9a5dd86a5ebb23b938,3,43),(0xe397dc0a9afc847894d8,13,13),(0x21ea778953bc1fb1d650,13,43),(0x1ae50deb6546167d4c08,13,50),(0x2b12435d6886d4d47316a,13,51),(0x10c33e6c179bdceb44e04,14,14),(0x3d410f8b9f8ea383b93c,14,22),(0x915197abd087bfed21a8,14,26),(0x17f6bfa785a6ac4e0c34,14,44),(0x14cd7f91a6cc1898eb976,14,50),(0xc0ba1a478802ff0d05e,14,51),(0x135d7ac309ee11b3012f0,15,47),(0x1360bb5f7895c20261c18,16,51),(0xa611885b7847b609b2dc,17,17),(0x33b40950b84433561794,17,24),(0x52f0399c87273fab90e4,17,25),(0x987cf31660e799fe1248,18,49),(0x42111a96dda429a8febc,20,29),(0x7bf94facadaab5149888,21,35),(0xdb2d5813d05452cc031c,22,35),(0x3c2b89e95db9d33dbe2,22,43),(0xa38d3fb75f6471026eaa,22,44),(0xcf58900751e21f2cea3a,22,51),(0x2b76e7f1debc5dd66414,24,24),(0x377507c35856320383d0,24,29),(0x5049db0b1f6a468265e,24,38),(0x2c11476aed2c43d767c72,24,48),(0x2fb2c7f5157c2d7c24e0c,24,53),(0x327ac2b22b4d14af5d30,25,25),(0x40c64b956eac30bf59cc,25,27),(0xa2f80942d8a60daa6f90,25,32),(0x3f9f8a99584348016346,25,46),(0x3d44e63e3d62ad2df2dc0,26,35),(0x1358ea732ba435ce1960c,26,52),(0x32583d0e022e493576712,27,52),(0x106aee1ce4bcbad1a2cde,27,53),(0x3b41d27d87a6ff3258d22,27,54),(0x221b0044e588eb42f7378,28,52),(0x1c44b237861d67f526d4,29,29),(0x4f6a3b30f2899fe183e,29,41),(0x729f7f577a5ffedefd02,29,53),(0x18df0b82ee213419f7cf0,30,35),(0x14bfb00656e3d46dc6fb4,30,47),(0x11de0acdb7ac8e3a91b0,30,52),(0x5e1be0731b72982323c,30,54),(0x12212d44be7fb807a2eac,31,35),(0x37006c7fdf2390e3cb1b6,31,47),(0xeaf968924f9073bce8cc,31,51),(0x45de7c02864bdaad1f05c,32,54),(0x140d0da0467c209e388c4,33,51),(0x1f5015abceecce5604e3c,33,54),(0x6a3da39244d849d2f322,34,43),(0x1e896b41d2d5d6666380,35,42),(0xb658db61a50cfcd9f3fa,38,47),(0x38a04cf1b90a595fce07,38,52),(0x55f2bd6a0c89eb0999c,38,53),(0x742f8032b77ec038039,40,44),(0x24104cab0adc6659776,40,47),(0x26abbe473a170dcd720c,40,51),(0x2b5ab9c7d55b3f0ebc8b,41,47),(0x71e4a55a9d8b3fcaf67,42,52),(0x16e014c2805a6bb1ece,43,43),(0xdf3cb0e17569ac4c448,43,44),(0x5edbbf345761f4f0b6f4,43,45),(0xdf33fd3a9ef9fd0b9d84,43,47),(0x6384bb4ce79c8e998713,43,50),(0x79a256620f9c08186a18,43,52),(0xc64345032ebe1d8ad2e6,43,54),(0x1d9a6dce1751a0be4860f,44,44)]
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
theorem conclusion : AffineWireTree.Solves t970 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N970

namespace W113Vega13.C08.N974
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t974
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t974.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x20bedfcab0827b8be0ab0,0x110102001110,[.raw 2 0x35dff57 10 0x137020132012e012706]⟩,⟨2,0xaf189b0e56d7dce27fc38,0x110101001210,[.raw 2 0x35ddf77 21 0x137020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x1b767b3d590d20458c9a04,0x210101001110,[.raw 2 0x3dddf57 8 0x137020132022204]⟩,⟨2,0x7888d745bdcad22312e0c,0x1101201010001,[.raw 2 0x177ddfd 10 0x1340132012d06012702]⟩,⟨2,0x85788f5dbc8e37522c10e,0x1101001210001,[.raw 2 0x177ddfd 27 0x53605340f32052f0f2e1e23021d021302120211020e2317012702]⟩,⟨2,0x291b43eefbb032a1e01e,0x1001012110001,[.raw 2 0x1f775fd 10 0x132012e012706013702]⟩,⟨2,0x198b2ae37b23384743d278,0x110100201100,[.raw 2 0x35dff5f 26 0x12f02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x131b646fdc1dd22587ae26,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,0x44978489775f2bfcaf71a,0x1101021010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x485d4f0f6422606539ac6,0x101101111200,[.raw 2 0x375d57f 23 0x28371432282f012b021e10190818021132091913012c02]⟩,⟨2,0x8163a70fbd9f1d46c5ee8,0x2101100111000,[.raw 2 0x375f57f 10 0x136020904012c020604]⟩,⟨2,0x29bfb21774ffe5e5509c2,0x2101101111000,[.raw 2 0x375d57f 33 0x2d375a36143228315a2d01260f253c230c1e061d16120c1101960901eb1b012c02]⟩,⟨2,0x1314073123e3e145a0d13c,0x110101020011,[.raw 2 0x35ddff5 13 0x1937012b012919070135020904]⟩,⟨2,0x1c971e0cebf7020d0f25a,0x1000010110201,[.raw 2 0x1ff75fd 13 0x1935012b012a19070137020904]⟩,⟨2,0x19a6c1e33df9a83b21b60c,0x1000010111200,[.raw 2 0x1ff757f 19 0x1350205370534052e021d041b021602110f0f]⟩,⟨2,0x56e4f97cab0bd0216b3a,0x1001010111200,[.raw 2 0x1f7757f 13 0x1350209041937012b012a1907]⟩,⟨2,0x870d36c0781ce6135ee88,0x1000010121100,[.raw 2 0x1ff775f 26 0x13502012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x8e2d324fe64105d77e526,0x1001010121100,[.raw 2 0x1f7775f 13 0x1350209041937012b01291907]⟩,⟨2,0x466956772c65bbb204664,0x111101001210,[.raw 2 0x355df77 13 0x1370209041935012b012a1907]⟩,⟨2,0xfd759e1277d72f34aafce,0x2010010000111,[.raw 2 0x3df7fd5 33 0x12c022d375a36143228315a2d01260f253c230c1e061d16120c1101960901eb1b]⟩,⟨2,0x4f1842f65af6d1e09e2c4,0x110100120100,[.raw 2 0x35df7df 21 0x537053505320f2f052c041d041902180511013302]⟩,⟨2,0xaa8a8d1650d936c419994,0x1010010000211,[.raw 2 0x1df7ff5 23 0x12c0228371432282f012b021e10190818021132091913]⟩,⟨2,0xeba37cfad184a97a349a,0x110210000111,[.raw 2 0x35f7fd5 10 0x1340132012706012d02]⟩,⟨2,0x7f7d9d1683de72c5717a0,0x110110000112,[.raw 2 0x35d7fd7 14 0x13401320127060133012f012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t974.length) := [(0x8f966c55f22d068204a2,3,40),(0x39321fc38c4ad662a5d58,3,41),(0x64168cebf2052777be3a,3,43),(0x7267c4de7803290dfae2c,13,13),(0xb39bf4788114f6e334b98,13,29),(0x37ff604b97f79321ef638,13,43),(0xfc0e565b3233af05cd272,13,51),(0x10ad6c9ca7f7c0a55563b6,13,52),(0x4dac2bf6f8de2524c8e3c,13,54),(0x8ef2734e3da0df32c6925a,13,55),(0x38df798cd3cac93a50954,14,14),(0x2461e4777c62012d58ce08,14,50),(0x364dcdd72487126d9ae1c0,14,51),(0x26f96382273670b5f5aaa8,14,52),(0xd08f4477e3b398eefb122,14,54),(0x69603cf1fbdd94d4524b4,15,44),(0x17c4c3e8523f98d7010a06,15,47),(0xd7c56eb44206c71f97dc,15,54),(0x1be4d0ab835eda816cf39e,16,44),(0x1613bf4e64cfcdda34f530,16,50),(0x94b79d0b5cbce3171b5a4,16,53),(0x33acfe42ebc53d2eac6d98,17,54),(0x3a63dfa1ab5371484c746c,18,50),(0x19370ef8e80c509fbf2bce,18,54),(0x26d38c0060e1503baaa9c,20,22),(0xaf4d3364df62a376027c,20,43),(0x182b603c74345ad4f1e480,20,46),(0x10fa8fbbc2ae724139b838,22,22),(0x306349357edd7ad3b9bb0,22,24),(0x16cced497bd5478e4194a,22,43),(0xc0971675082cd83c60e3c,22,44),(0x4305accae3ed6de4f587ee,22,52),(0x135db7ceaf4b77185827e,23,46),(0x453ce33f4b9338f78e72c,24,38),(0x1d13ca081eb2ef2b77632,24,40),(0x1f32318fbc412940a0690,24,42),(0xbe718227e6da327f0f792,24,53),(0x2074b9fa56f64aa0dc586c,25,25),(0x5921cb3e3a8bbb0523d88,25,29),(0x19e0ac918476be8205d9d4,25,45),(0x2350184f039d02669e1b9e,25,46),(0x1e48f82e282250dbe51088,26,50),(0x524a3079a246371e6c843a,26,53),(0x214db2f1901f42c233b784,26,54),(0x178ffeacf1ac9dceb4d57c,27,46),(0x1387d6dd8399188b6dacc,29,43),(0x605ff519bbeffeace4046e,29,46),(0xe41a540d1ac917e0d9c2,31,40),(0xa1d09bb2e402d31c0ef5a,31,47),(0x8f3b5dd45e0f98d7a44ad6,33,47),(0x1a91ac5b65a92c1491494a,33,54),(0x5730ae18d0c2b9f708f0,33,55),(0xd48934b24f74ef9efea5,38,39),(0x301159ab838d04f895dcc,38,51),(0x633e19362d8cd6d483bc5,38,52),(0xa4fb08b26dc89f3a9518,38,54),(0x1ba5c09c79dae98d6a98ae,39,46),(0x596bfac66fe82772134b,40,40),(0x345fcb5dcbb6cb4a60a72,40,44),(0xf9c6d56fdc446277a76b,40,51),(0xd54e288fd359fa404d82,40,52),(0x3e6c381667e3513ac25db,41,44),(0x662133dc1fa94cb90e63a,41,47),(0x8c9d35fe2644a1c4da8e3,41,55),(0x103061216c860a421712,43,43),(0x6d46c5641c83702ddc5c1,43,44),(0x919787db4e94941f0cd5f,43,51),(0xc6f749b3e9e86edbccf6e,43,54)]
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
theorem conclusion : AffineWireTree.Solves t974 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N974

namespace W113Vega13.C08.N976
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t976
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t976.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x118b48b8fbef833f2c,0x1001201111000,[.raw 2 0x1f7d57f 10 0x12d0201340132012706]⟩,⟨2,0x3929a69bf133ac8,0x2001101111000,[.raw 2 0x3f5d57f 25 0x12d021438143614341432142f282c012b081e0210120e4115]⟩,⟨2,0x5407fdf35aeb7d8a6,0x1001010110002,[.raw 2 0x1f775ff 12 0x1370201340133012f020608]⟩,⟨2,0x9ed5055a275499b2,0x2110010000111,[.raw 2 0x35f7fd5 25 0x1438143614341432142f282c012b081e0210120e4115012d02]⟩,⟨2,0x5245599a2f73e90c4,0x2100100111000,[.raw 2 0x37df57f 10 0x13602012c0209020606]⟩,⟨2,0x1065798f4dd95ce98e,0x2010010000111,[.raw 2 0x3df7fd5 25 0x12c02053805360532052f0a2d021e021d02120211020e1415]⟩,⟨2,0x1c83be510e21e20a4c,0x1001010121100,[.raw 2 0x1f7775f 19 0x1350209040536052c0220021f041d02190a0d]⟩,⟨2,0x82e5ffa05acc4be22,0x1000010121100,[.raw 2 0x1ff775f 23 0x1350201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x6f7ad4951bd398fd8,0x1000010111200,[.raw 2 0x1ff757f 10 0x1350201340209020606]⟩,⟨2,0xdaec55267e55552c0,0x1001010111200,[.raw 2 0x1f7757f 10 0x1350209040134020604]⟩,⟨2,0x61cca659b14fcec04,0x1001101121000,[.raw 2 0x1f5d77f 25 0x12d0205380f3505340532052f052c0a23021f061d021b0a15]⟩,⟨2,0x111ec7bb9542c09fbc,0x2100101111000,[.raw 2 0x37dd57f 10 0x136020604012c020904]⟩,⟨2,0x1c23e84cf2a63a566,0x1101201010001,[.raw 2 0x177ddfd 10 0x1340132012d06012702]⟩,⟨2,0x3003a37c77ad7ebe8,0x110010020111,[.raw 2 0x35f7fd5 25 0x5380f3505340532052f052c0a23021f061d021b0a15012d02]⟩,⟨2,0x18ccf0c8bf2f05ac2,0x1001001110002,[.raw 2 0x1f7d5ff 26 0x12e024b3864341932322f012b01283c1f14180a160a0d019615]⟩,⟨2,0x84f9380d69e79a124,0x1001001210001,[.raw 2 0x1f7ddfd 26 0x12e027d387d2f052b361e021d021c341b041a3610020f028915]⟩,⟨2,0x470620943353a1164,0x110101000112,[.raw 2 0x35ddfd7 12 0x13402060401370133012f06]⟩,⟨2,0x30fe7820ff87d430c,0x110101001112,[.raw 2 0x35ddf57 12 0x1340133012f020608013702]⟩,⟨2,0x33234b4da9022fd42,0x110110001112,[.raw 2 0x35d7f57 26 0x4b3864341932322f012b01283c1f14180a160a0d019615012e02]⟩,⟨2,0x3c1f7155d401cb092,0x110110201100,[.raw 2 0x35d7f5f 12 0x132012f012706012e020104]⟩,⟨2,0x2493960e1f795b75c,0x110111201100,[.raw 2 0x35d5f5f 16 0x132012f012702060801380134012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t976.length) := [(0x117e5c16e03f432b1a,3,41),(0x1c5af158c946f39484,3,43),(0x6935a64cdbd70909a,6,43),(0xebf8e71822ab8bc6a,9,38),(0x13790082ad341556e4,13,44),(0x2737dd33582400a6fe,13,51),(0x1932f8211c44135d38,13,56),(0x3d78a308da869ea44,14,14),(0x4b892386c1eef0fa8,14,17),(0x1d59d816d725f378d6,14,53),(0x4a57ed2c01595a4ec8,15,47),(0x3788c8d14e7cbbd440,15,56),(0x2a637c02834610af9c,16,47),(0x8e78c4b48de0142a,17,45),(0x44c9953b130acc1da6,17,53),(0x1436841add1385b518,17,54),(0x11a27d32f2d7d4124a,17,56),(0x50295d6d7a27c1508,18,50),(0x33ab77394100df3254,18,54),(0xa7abc786b9f0b0cce,19,45),(0x11a2fb6ba44be19fc8,19,56),(0x21c5bd0522eee8670e,20,56),(0x3a4de15c7629432f0,21,44),(0x157be17c132887a0d0,21,56),(0x7003ff9db167e6f4ae,22,44),(0x31dace11728f3bf5a4,22,56),(0x14ef0bafdf508dfd8,23,50),(0x181726d8552a154cac,24,30),(0xa3fc53f215ff186e0,24,35),(0x31ada60e8a88f8542a,24,46),(0x102b4b690a51b929cc,24,53),(0x17587fc1956f1db68,25,55),(0x2b5e0fe7c92df577e8,26,47),(0x29102e23366e07b244,26,56),(0x1f1584d70f81b58f12,27,46),(0x8b0dd8cd7e0d63ee6,28,47),(0x2768af87b5784b7448,29,29),(0x109b79841c3bd0b654,29,30),(0x74a8595278599fac,29,33),(0x414f1a60f4109f4bdc,29,35),(0x2462c02faebc4b3386,29,44),(0x829d28591d81dbe382,29,46),(0x3ee07a3bc6cfe1cd62,29,54),(0xadec5a2b65e12f3f2,30,47),(0x1793d663cc1d12e458,31,31),(0x3071d24a94c5e08666,32,44),(0x1e9e4f7c5522353900,32,51),(0x100d3167375d109c90,33,44),(0x2f135b44d74089cbe2,33,47),(0x35d7dd73ddd39a2030,33,54),(0x5e69874f0b1998932,33,56),(0x87512c5f851cbafd8,35,43),(0x359a5b16f11e735b0,38,44),(0x4222aabbeb09d68,38,51),(0xea937897a3926ff3,38,53),(0x2741a98e35e1cf23,38,56),(0x11e8d9ab007f96f16,40,46),(0x1f84e0d85a619b10d,40,47),(0xec853d0059afb316,40,55),(0x602007bead7a77eee,41,47),(0x92e227b0282297b9,42,45),(0x4715f90218ac78527,42,46),(0x2f2d8611cb4bc7bd8,42,56),(0xc6787e631fdca07ab,43,44),(0x743496a2f95ae2f6a,43,45),(0x2dc40715ed109eec2,43,47),(0x5cfb171a5718069b9,43,56),(0xaeb015532c362b95d8,51,54),(0x681147057729fe1d46,52,54),(0x1d9c8fc77ae98eb82,54,54),(0x77d81556198ac288af,55,55)]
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
theorem conclusion : AffineWireTree.Solves t976 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N976

namespace W113Vega13.C08.N979
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t979
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t979.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x357e8fcd642bd86b4,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13a0201390209020606]⟩,⟨2,0x523c7d07cdae2054,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x13a0209040139020604]⟩,⟨2,0x4c141c117bd54c6c,0x1001010111002,[.raw 2 0x1f7757f 12 0x1370133012f060138020104]⟩,⟨2,0x4b61c74cb2d97328,0x1001010210001,[.raw 2 0x1f77dfd 10 0x13702012f0206020106]⟩,⟨2,0x53d493422b5f2e54,0x2100100111000,[.raw 2 0x37df57f 10 0x13602012c0209020606]⟩,⟨2,0x602dc9968ff01720,0x1001010210011,[.raw 2 0x1f77df5 10 0x137020104012f020604]⟩,⟨2,0x5c74a407c8708034,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,0xb5f5fff83859bb6c,0x1101001210001,[.raw 2 0x177ddfd 27 0x53605340f32052f0f2e1e23021d021302120211020e2317012702]⟩,⟨2,0x144490c3acd13b2f4,0x1000010121100,[.raw 2 0x1ff775f 23 0x1350201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x1675e188d3b5f4624,0x1001010121100,[.raw 2 0x1f7775f 19 0x1350209040536052c0220021f041d02190a0d]⟩,⟨2,0xaa4d61c58f57f0a8,0x2010010000111,[.raw 2 0x3df7fd5 29 0x12c02193605330a32052f192d0a23061e041d02120411040e1e093219]⟩,⟨2,0xaa06f3dae72dbb00,0x1101201010001,[.raw 2 0x177ddfd 10 0x1340132012d06012702]⟩,⟨2,0x119c01d5e8edaa504,0x110101001112,[.raw 2 0x35ddf57 12 0x1380133012f020108013702]⟩,⟨2,0x6a5205d8d547ed0c,0x110101020011,[.raw 2 0x35ddff5 19 0x536052c0220021f041d02190a0d0135020904]⟩,⟨2,0x4d4a03c88defc990,0x110101201100,[.raw 2 0x35ddf5f 10 0x12f0206040137020104]⟩,⟨2,0x1a4551d16712173a4,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,0x79b495e215b694,0x110010020111,[.raw 2 0x35f7fd5 23 0xa39053723350f340a23021e0a1d041b040d1913012d02]⟩,⟨2,0x8e4fae470c284804,0x110010001112,[.raw 2 0x35f7f57 11 0x13902192d012b012a1907]⟩,⟨2,0x73794597bb0e3968,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,0x1019c222d8de0f48,0x110110201110,[.raw 2 0x35d7f57 17 0x5390a22041e021d021802100f0d012e02]⟩,⟨2,0xd5e0ff9411fdf174,0x110010200111,[.raw 2 0x35f7fd5 21 0x5390f37053514341e23061e021b020d1911012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t979.length) := [(0x4e57190092db19848,1,17),(0xba12c1a26bfc9b48,1,20),(0x25765a1966f3bf964,1,48),(0x369e4a776cafe01fc,1,58),(0x138f9a7f34a6b5b20,9,20),(0xa9d890806cf1db64,9,42),(0x60918e376ff89c278,13,44),(0x3820ecec4fb8b4db8,13,45),(0x29952ada6613fdbb4,13,46),(0x14d43f46d9a635850,14,14),(0x7406c403d818ad48,14,17),(0x34434bf98f30431a8,14,48),(0x1c509da60205f4db4,14,51),(0x1566e7e869531a7e4,14,53),(0x75b131e78bd04f49c,14,57),(0x17ad3708d5fa03910,15,47),(0xb39ab56c9849fdb4,16,47),(0xd3ecb180c2036aa0,16,57),(0xd70cf61e80dd4fb8,17,44),(0x56727357e46711a3c,17,54),(0x17d4ac1c143cd84f0,18,51),(0x2169f22e1efcd62ec,18,57),(0x53afc64ff1d844e38,19,35),(0x71647715b15ae740,19,45),(0x5187e4311b5c580dc,20,53),(0x2dd0fdd8fb08f7d7c,22,44),(0x14f1786430f8f8b18,24,47),(0x2dcf2cf882323eb8,25,25),(0x18099c8a513fd2d0,25,29),(0xa40f201435bbcec,25,43),(0x484202140cf2bb7c,26,44),(0x184d5523cc6854868,27,45),(0x3d27f11fe0747c028,29,29),(0xfac776d9cc4bb3aa8,29,44),(0x336da679bd7f7244,29,45),(0x5565e7853e933594,29,52),(0xe8bf608fbf22f21be,29,54),(0x2796ca880fe5d018c,29,58),(0x249ea96dbfde95074,31,47),(0x1c8e7458e2df46db8,31,57),(0x55c33d88320e8c144,33,47),(0x8e49c89c4aa0dcc8,33,54),(0x370fdc4c047351b44,35,44),(0x1465c2208ec6a68964,35,52),(0x8d829cfb095d223da,35,54),(0x9474cc10160868c2,38,45),(0x5f22cc958f274476,38,47),(0x6c0949c4cef29b894,39,39),(0x30237a05d638e218,40,46),(0x5e3f49a26687d58,40,50),(0x721fb978a4a76ac6,40,57),(0x51fbfd84762ae73c,41,45),(0x2bc313258127c1b2,41,47),(0x8e78976ca7a1044,42,47),(0xb122c84ba3e569d4,43,45),(0x6c3fa1ef31e9c8d4,43,54),(0x102ca9e23f711a8b5e,44,53),(0x58ccc3d60d78b0d9d,44,54),(0xd5e945ee5f8bbfc1e,44,57),(0x38471e9e6e6aff13a,46,54),(0x23bba05e0b53dad0e,48,54),(0xa8db89f679194e38,50,50),(0x1cbc77f96e562522e,50,56),(0x275054798aa1c9c18,51,54),(0x65a99fc597432804c,53,53),(0xc2798a8dbd183e74f,53,54),(0xc30665929fde37240,53,58),(0xdd9e454626427ce5,54,54),(0x116db28487a4138ed1,54,57),(0x642d9383c5c2fb9ba,55,55),(0x2539fb4262ff25d1a,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t979 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N979

namespace W113Vega13.C08.N980
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t980.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x2d00d393e2f2f293638a530,0x1000100121100,[.raw 2 0x1fdf75f 21 0x130020a3a053714350a23021e0a1d041b040d1911]⟩,⟨2,0xcecbd22118a138362248c,0x111011020011,[.raw 2 0x3575ff5 21 0xa3a053714350a23021e0a1d041b040d1911013002]⟩,⟨2,0x352a021d6274f8e21fc8276,0x1000100211100,[.raw 2 0x1fdfd5f 21 0x13002053a05390a2f05250a23021d021b06190f11]⟩,⟨2,0x1565d58ae8dc4078e58be90,0x1001010111002,[.raw 2 0x1f7757f 31 0x2d3a0a37193605350f2f142e0f2c012b06191018021704163c190138020104]⟩,⟨2,0xbbc905ec7b13cc54c8ef0c,0x2100100111000,[.raw 2 0x37df57f 10 0x13602012c0209020606]⟩,⟨2,0x4f58e4114c1a765712d6a18,0x1001010121100,[.raw 2 0x1f7775f 19 0x1350209040536052c0220021f041d02190a0d]⟩,⟨2,0x4796c26f6693fbf03f86f2,0x1000010111200,[.raw 2 0x1ff757f 10 0x1350201380209020106]⟩,⟨2,0x56bfbda68e7f2a9ba18954,0x1000010211100,[.raw 2 0x1ff7d5f 25 0x135020f3a0534322f0f2d012a041f0e1d1019041604133215]⟩,⟨2,0x1dc6c6a683911e65d119d46,0x1001010210011,[.raw 2 0x1f77df5 10 0x137020104012f020604]⟩,⟨2,0x2f63e5b75b251ca945f116,0x1001010111210,[.raw 2 0x1f77577 10 0x1350209020106013802]⟩,⟨2,0x1cc96cb0a03ac84372cf92,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,0x2f1f1db94528b5a31230b80,0x1101021010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x32ea5257c0ecfcbdf93f6be,0x110101001112,[.raw 2 0x35ddf57 12 0x1380133012f020108013702]⟩,⟨2,0x4c6385608d9e443b00de724,0x2010010000111,[.raw 2 0x3df7fd5 21 0x12c02233a2836232d01290525021d02191c116e11]⟩,⟨2,0x2c6c45c8acc491f142b22cc,0x1020010000111,[.raw 2 0x1ff7fd5 33 0x12c02783a41362d2f6e2d2d27072601f0231e20041e601d1e1c1a18081402f21b]⟩,⟨2,0x316d611e10834cb8ae666c4,0x1101201010001,[.raw 2 0x177ddfd 10 0x1340132012d06012702]⟩,⟨2,0x1a3e13857a7b28892a4cc6c,0x1000010111210,[.raw 2 0x1ff7577 10 0x1350201040138020904]⟩,⟨2,0x15016d67a323962b9f82178,0x121101111000,[.raw 2 0x375d57f 33 0x783a41362d2f6e2d2d27072601f0231e20041e601d1e1c1a18081402f21b012c02]⟩,⟨2,0x17e33fb6bc663c48b112576,0x1000010121110,[.raw 2 0x1ff7757 33 0x1350201044b3a7d3819324b2f4b2e192c042b0428052601961d32180a0e03a919]⟩,⟨2,0x16d863973d6d7b5beab7b3c,0x1000100110102,[.raw 2 0x1fdf5df 11 0x1930012b012a1907013a02]⟩,⟨2,0x13b29ca3a47c3f2b3699198,0x110101201100,[.raw 2 0x35ddf5f 10 0x12f0206040137020104]⟩,⟨2,0x3a1825b3df6e7483bca5112,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,0x8fa099772429f7290e740,0x110010020111,[.raw 2 0x35f7fd5 23 0xa39053723350f340a23021e0a1d041b040d1913012d02]⟩,⟨2,0x2fb148de3eabed5f1cfb5b2,0x110210000111,[.raw 2 0x35f7fd5 8 0x134020704012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t980.length) := [(0x4f081f63a245e06d902e900,13,44),(0x4acd1ca2fcbdd23d537665c,13,51),(0x2028c5d693d40071ac40edc,13,54),(0x3eff0ac8a384aa82cf66194,14,14),(0x85f5a00d205db5e4229494,14,17),(0xe034bc1aabec15bc15ca9de,14,51),(0x500f7fd2d4ce1a1289aae32,14,54),(0xbac993144007cd75335532c,15,44),(0xe4301b7bcc0dc07dd605d8a,16,57),(0x2b5fed9d047456f634ee178,17,17),(0x20ab71e389e0244f056af0,17,51),(0x21c77ddad885e0c7cdea9dc,17,53),(0x96d5925b6c27a2990125208,17,54),(0x51eaea1356a01442b3e93a0,18,54),(0x46a34e782f15a6bf9eeaaac,19,54),(0x1a0123852a662545a229dcc,20,20),(0x21dc8f68711fd877bff6c34,21,24),(0x97a6c7366ce948ed096a21c,22,44),(0x1d309e6a115a2b5453200,22,53),(0x147f9483bd99c8cf487b1f4,23,58),(0x54e09e646f1a04771665808,24,25),(0x104f07f015af9ddb63aede,24,38),(0x6415e2eb974d82423625d5a,24,39),(0xf624c910c87a4ce69968c,24,40),(0x557645892d3ca86945f29b2,24,46),(0x70bd6f69cf11346508d5758,24,47),(0x3062fac09639e25fbccc138,25,25),(0xfb92dad8e99610d3ad207c,25,27),(0x4c3a4bb16fb45f10bbd3cca,25,55),(0x8acba22b2cecdb1c14ac3c,26,51),(0x675d9d8cae599b5321614de,26,53),(0x7a7a02381c5bdead41c1aec,26,54),(0x2305f59511656ddd893d1f4,26,58),(0x56c3d41f21a58437dda3d4,27,39),(0x3183d54279d8e2e23cd239a,27,45),(0x354e0ba933fe7db5baf4f58,27,46),(0x38245ebeec99fe0ae313410,29,29),(0xf4deea34dd4ef0005936d8,29,32),(0x4d4366ad4f09cc96fdd07c,29,40),(0x2f2af2c62234c622209486,29,41),(0x66906e364c5d3e00dd0ed8,29,43),(0x1734741b57955557a660070,29,46),(0x4c5df5c0fa39bc9881e680,30,31),(0x765603f36c4fb22abb39c52,30,58),(0xebc95fee3d2236e0e0ebdf6,31,47),(0x7f476933dcedd4552d5eaf8,33,54),(0x5bef4ef04a809ae645f34a,33,57),(0xb52b692c541d241759d49,37,43),(0x3ce3aa5088d9019415a55,38,43),(0x17f5077b8612a04c3e8b03a,38,45),(0x3474b407bd84d8e9ab0952d,38,47),(0x1125be09604797be54dd16c,38,53),(0x4edf056cfc3ab4f38af32,38,56),(0xa2b5c65aaa56692c30eb15,38,58),(0x775ceb047918822f416ab97,39,39),(0xbf9c25f330b31407075205,40,53),(0x1fca1f3af011e73b92663f0,40,58),(0x1af3d9e129374639d0ccdf1,41,46),(0x1ca154a6daabd637f908295,41,47),(0xe0070d7803698a89f59d88,41,58),(0x25e1724234a0f096f195079,43,44),(0x27836f60f4a32de91adf7e8,43,45),(0x127a5075b8d3a89f8084efc,43,46),(0x188c679e6a7deffd0fa598f,43,47),(0x37697ad484b705e45a360c7,43,54),(0x344c374ec6781f0617703b,43,55),(0x424e7a6f3cd33ef70340dee,43,58),(0x5ae2df751c891d61a0da6a4,55,55)]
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
theorem conclusion : AffineWireTree.Solves t980 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N980

namespace W113Vega13.C08.N982
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t982
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t982.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0xb120a43d18e63fe33f0,0x1001200111000,[.raw 2 0x1f7f57f 28 0x13a0219383231322c032b022a012664240a210a1f281e281b01e117]⟩,⟨2,0xcbb07049a5f094c372a0,0x2001100111000,[.raw 2 0x3f5f57f 17 0x13a020536052c0220021f0219040e0a0d]⟩,⟨2,0x95a5a0c536a8688cfacc,0x1001010110002,[.raw 2 0x1f775ff 12 0x1370201380133012f020108]⟩,⟨2,0x9115cc879c3649d13298,0x1001010121100,[.raw 2 0x1f7775f 19 0x1350209040536052c0220021f041d02190a0d]⟩,⟨2,0x6778a724a1171fed0820,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13a02492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115]⟩,⟨2,0x317adb1935b13df1660a,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0xe0f4d1e33eb2affbb12,0x1001010210011,[.raw 2 0x1f77df5 10 0x137020104012f020604]⟩,⟨2,0x29c018423167c1562064,0x1000010121100,[.raw 2 0x1ff775f 23 0x1350201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x438e4828defc703dd548,0x1001211010011,[.raw 2 0x1f75df5 25 0x53a05390a330531052c1424021d041b021902181415012f02]⟩,⟨2,0x3a6fe439c215dce9380c,0x2100101111000,[.raw 2 0x37dd57f 10 0x136020604012c020904]⟩,⟨2,0x1c64fe5e988a4851a70a,0x2101101110000,[.raw 2 0x375d5ff 12 0x139020b040133012f012c06]⟩,⟨2,0x4dc22615fbb0069db14,0x2010010000111,[.raw 2 0x3df7fd5 29 0x12c020f3a0a3605330a32052f0a2d0a23061e041d02120411040e2319]⟩,⟨2,0xb41203c55753bdc597fc,0x1000010111200,[.raw 2 0x1ff757f 10 0x1350201380209020106]⟩,⟨2,0x3b2a724256162d64d9b4,0x1101201010001,[.raw 2 0x177ddfd 29 0x143a0a390f3805360f340a331932021f021d02130211020e2819012702]⟩,⟨2,0x38740f7089f281efef8a,0x1001000111012,[.raw 2 0x1f7f577 14 0x13a013401330223080138020704]⟩,⟨2,0x1745d0ffcfce60ca2086,0x1001001110002,[.raw 2 0x1f7d5ff 12 0x12e0201340133012f020708]⟩,⟨2,0x1c0aa4a7877dcc20fbfe,0x1101000110002,[.raw 2 0x177f5ff 16 0x13a0134013202230801380133012706]⟩,⟨2,0x4f4dc8b79eea8787a7b4,0x110011020111,[.raw 2 0x35f5fd5 29 0x4b350534032b022104201e1e1a1d041b021a02191c0e060d5519013a02]⟩,⟨2,0x10a70413a30cfc0150d0,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115013a02]⟩,⟨2,0xedd492d622a126b7f6e,0x110101000112,[.raw 2 0x35ddfd7 12 0x13802010401370133012f06]⟩,⟨2,0x781f910a7cd69a6bb48,0x110101001112,[.raw 2 0x35ddf57 12 0x1380133012f020108013702]⟩,⟨2,0x85b19a0fe91ea2c6b5e6,0x120100101100,[.raw 2 0x37df75f 24 0x12f02193964337d2c0128192704266423321d0a19019613]⟩,⟨2,0x16823398608f8461f162,0x110100120100,[.raw 2 0x35df7df 21 0x53919350a340a2f05250a23081d021b0f11013302]⟩,⟨2,0x5cba1fb55bfabe0d6fcc,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,0xea28aeb348cde27218e,0x1000010211100,[.raw 2 0x1ff7d5f 17 0x13502053a0a2f021f021d0419020e050d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t982.length) := [(0x8c83331a1f552893d406,3,41),(0x66a26124bb91d40c1704,9,42),(0x1685c1dd51cf9ec246aa8,13,14),(0x7c0356feb9123a8c8814,13,29),(0xe9181ab78ee622f43ff6,13,44),(0xae4108c88a6b3e1b374a,13,51),(0x5052cae5750135651c38,14,14),(0x19b309b69e3052d4f33c,14,26),(0xdcd25bfa7ce3e4687b0,14,43),(0x4ab95af480bb2a3b00c4,16,51),(0x7618050ea450a274b364,17,17),(0x20ba6c4b697eac49917b0,17,35),(0xa5b8230cd2bafdd854be,17,53),(0x1a9403339d7a3e4fe9266,17,58),(0xff1d34179ec94695d4ba,18,51),(0x8517ee401ecaef065b68,18,53),(0x34ec620e96125926ef0,21,29),(0x270c7704d89fc529b898,22,29),(0x3b11b3205ad8b5359644,22,44),(0x335497120ce03e6839674,22,53),(0x38b3d143474a1bd3335c,23,25),(0x40371cc8bd120c55052c,24,25),(0xf23bf1ee0a0306bc8b20,25,25),(0x9e99e1802e1ebcd1e300,25,27),(0x14f9854354b6a8ff9d8f2,25,58),(0x2d6f797604f3d8bf89cac,26,35),(0x2787b8077d7d529f64c84,26,44),(0x3125be9d1b493a468538,27,47),(0xbc8c9d3dfe3a31d51e8c,27,56),(0x4cf03ec53fc76f6b143c,27,57),(0xcd7946b633f45c14ddf4,28,44),(0x4146c5e7832806f6e234,29,29),(0x900f47df7893e3489494,29,32),(0x3ddf012842152632a3a2,29,44),(0x27eeefe0a051025ded606,29,46),(0x40a35f96cd33c827ba7a,30,56),(0x306506e3975c50817cac,32,32),(0x7a7e0d6db5c1600729c0,32,51),(0x6211eb35b724a60ce588,33,33),(0xd27e6a2abf8abb8ce8a8,33,35),(0xef6f17335a93ed223172,33,44),(0x18a4cee1a165653fbd0ba,33,47),(0x2acb0ad96fc491c4fae56,33,51),(0x249233c7814abbe403d5e,33,54),(0x4a88c45f8e6b2c4ef13a,35,38),(0x1f88e3f3c4979d55d730,35,41),(0x1f67f1915d6af4430b80,35,42),(0x2e192d63f6388e162f0a,35,43),(0x1a0dec660513fd49edb1,38,44),(0x3fb1a52fb158abfd3b97,38,47),(0x32d3aba94a2df4db000c,38,53),(0x76f2d5d6ebcddf36f3d,38,58),(0x1c11a744e0de577b783,40,50),(0x22ee9da1f6f1380450c7,40,51),(0x9417cacd726950ec361,40,56),(0x58392a964b973458fe09,41,47),(0x67dba5b0506557918cff,41,58),(0x132ae70a5004cfc1c3b9,43,44),(0x31a7cbb57c13d3d3549a,43,45),(0xbf4fc502b09767790f8,43,46),(0x3558370430bc130a8731,43,47),(0x25d1cffebd5e257dd9dc,43,50),(0x1db9566441a2b180b566,43,54),(0x3ca126c1b93f662bd72,43,57),(0x35c02c9d36ce508c5110,43,58),(0xa457404010c5faa931dc,51,54),(0x104625ec5335d9a2bbe32,54,54)]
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
theorem conclusion : AffineWireTree.Solves t982 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N982

namespace W113Vega13.C08.N983
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t983
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t983.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x621bad5dbd59456e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13002013a020904]⟩,⟨2,0x122d51e592febce9c,0x1000100110200,[.raw 2 0x1fdf5ff 16 0x1390135013406013a0133012f020908]⟩,⟨2,0x484a1874e1eedd68,0x1001100110200,[.raw 2 0x1f5f5ff 16 0x13901350134020908013a0133012f06]⟩,⟨2,0x49e76185336e066c,0x1101201010001,[.raw 2 0x177ddfd 10 0x1340132012d06012702]⟩,⟨2,0x59b826ed71769f18,0x1001010111002,[.raw 2 0x1f7757f 12 0x1370133012f060138020104]⟩,⟨2,0x39c828093273a83e,0x1101001210001,[.raw 2 0x177ddfd 27 0x53605340f32052f0f2e1e23021d021302120211020e2317012702]⟩,⟨2,0x9b59767888aea026,0x1001010121100,[.raw 2 0x1f7775f 19 0x1350209040536052c0220021f041d02190a0d]⟩,⟨2,0x140126437e219bda,0x2100100111000,[.raw 2 0x37df57f 10 0x13602012c0209020606]⟩,⟨2,0xcf33caaa28a7f2de,0x1000010121100,[.raw 2 0x1ff775f 23 0x1350201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x28da57cbe8368a5e,0x2101101110000,[.raw 2 0x375d5ff 12 0x139020b040133012f012c06]⟩,⟨2,0x2145c8a949a12ba,0x1001010210011,[.raw 2 0x1f77df5 10 0x137020104012f020604]⟩,⟨2,0x41a6fa9e0fecd1c0,0x1021011010011,[.raw 2 0x1f75df5 24 0x193964337d2c0128192704266423321d0a19019613012f02]⟩,⟨2,0x44d9360d71fb1ae0,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x995ecd794e2d60f4,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,0x1b74439fa58d0ea2,0x110101020011,[.raw 2 0x35ddff5 19 0x536052c0220021f041d02190a0d0135020904]⟩,⟨2,0x34574606ee015666,0x110101200100,[.raw 2 0x35ddfdf 12 0x13a0139012f060133022204]⟩,⟨2,0x3190c53978f0b4aa,0x110101000112,[.raw 2 0x35ddfd7 12 0x13802010401370133012f06]⟩,⟨2,0x5c324d71710a9002,0x110101001112,[.raw 2 0x35ddf57 12 0x1380133012f020108013702]⟩,⟨2,0x5d93c648b0fcfe86,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,0x3c8d9f1597ee2624,0x2010010001111,[.raw 2 0x3df7f55 12 0x133012f012c060139020b04]⟩,⟨2,0x67ca66d2ed8bac6a,0x110012001111,[.raw 2 0x35f7f55 10 0x13a0133012f06013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t983.length) := [(0x30205c415e0ed0d2c,1,17),(0x1626a78f1f52f9b98,1,29),(0x62366c9d6d6302cc4,1,48),(0x30f39bce49c3292ac,1,52),(0x78ef92eb484db274,3,41),(0x27c53365fd79dba18,9,20),(0x3fe8f82e4200ffa,9,42),(0x3cdbed898bb0631d4,13,44),(0x152980548bd27aff0,13,46),(0x1a4c46827b22e7596,13,47),(0x2b0e6b53333e8de8c,13,51),(0x70d072af640ac7f0,14,14),(0x892ae84b898dba58,14,17),(0xef3c382561fefd04,14,54),(0xa835b8b9e7777e04,16,51),(0x4a14becb0143c738,17,44),(0x3f1fde720b1bf016,17,53),(0x23b12f0b22405143e,17,54),(0x121532bbaa02cb234,18,35),(0xbf27a5960750e176,18,51),(0x182732b976de066f0,19,35),(0x1d295d769a18b0398,20,35),(0x2b75123cce85f9cd4,20,53),(0xce0419ec66d8eade,22,44),(0x1a0af685bde686610,24,35),(0x8588533af48b16,24,53),(0x1edcdeeef21d021d8,24,57),(0xc8cd81ec021efac4,25,25),(0x1db284bf5681c8d0,25,27),(0x6c12eeddd2d999ac,25,29),(0x2425aa0ec07aa955a,25,57),(0x11d5b4ee6a526cb14,26,44),(0xbf4e2b1a50621bc,26,54),(0xc18c7df7a8cc251a,26,57),(0x595872df970ac4fe,28,51),(0x1d07e31a1b6f7a790,29,29),(0x67148b4b72a5f019e,29,44),(0x141e8228d2a098ddc,29,45),(0x925908aa30142412,29,46),(0x7589ab3f81164cb36,29,54),(0x581e2a65c8999bdf8,29,57),(0x2418756434c7eb98,30,57),(0x15d19be4f15df5ec,31,31),(0xf02a5088f1b617ce,31,47),(0x54bcbd65f59eda8e,32,45),(0xaa3e26f09ef05886,32,51),(0x13855a441bf67bdf6,32,57),(0x341580f622618de84,33,47),(0x60a2b2d5aa948aa,33,51),(0x337f8ae37c1c3fac,33,54),(0x153dedbdf616c804,35,43),(0x1ed354fd2112ecb18,35,44),(0x3201d43196cc5b4b8,35,52),(0x723d09599dc048cd6,35,54),(0x34a9a43a2644eb1e,38,47),(0x10e1d5fda61af114,38,53),(0x2eb5e05b3e18d14d1,39,39),(0x2d018b22402ba3e1,40,47),(0x2fe965a247c63083,40,51),(0x3840fc60f8d597a,40,55),(0x674e14cd14f6e636,41,47),(0x2224558efa8343b5,42,47),(0x2b193be0cc9c6125,43,45),(0xa9e6de657240400,43,47),(0x420eb57a323fb64d,43,54),(0x6fd1ffb7f76703d51,44,53),(0x108fbe283587a2f06,44,54),(0xb8b39cab9e0017a4,46,50),(0x714e0c45d57685969,48,53),(0x806a72d23378ae30e,53,54),(0x2721b0abcf52a1dee,55,55)]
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
theorem conclusion : AffineWireTree.Solves t983 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N983

namespace W113Vega13.C08.N985
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t985
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t985.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1325293d,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1300201360131012f06]⟩,⟨2,0x3e48c61,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020131012f012e06]⟩,⟨2,0xedd410,0x110110201100,[.raw 2 0x35d7f5f 12 0x132012f012706012e020104]⟩,⟨2,0x12adbbc,0x110110201110,[.raw 2 0x35d7f57 17 0x5370a22041e021d021802100f0d012e02]⟩,⟨2,0x7b63b97,0x1101201010001,[.raw 2 0x177ddfd 10 0x1340132012d06012702]⟩,⟨2,0x47c45d3,0x120100101100,[.raw 2 0x37df75f 37 0x12f0201af36323302c52d01e12c072b012801962701261420141d1419141401d20d04d81b]⟩,⟨2,0x1c3326f,0x110100201100,[.raw 2 0x35dff5f 26 0x12f02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x320648b,0x1101021010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xdd07ac,0x1001011010211,[.raw 2 0x1f75df5 10 0x1360131013006012f02]⟩,⟨2,0x18e9e1,0x1001011011012,[.raw 2 0x1f75d77 11 0x13302192f012b012a1907]⟩,⟨2,0x1c43fb5,0x110100102100,[.raw 2 0x35df7df 6 0x12f02013302]⟩,⟨2,0x3ff0222,0x110010001112,[.raw 2 0x35f7f57 11 0x13702192d012b012a1907]⟩,⟨2,0xfb1b96,0x110101000211,[.raw 2 0x35ddff5 10 0x1340206040135020904]⟩,⟨2,0x1cc9a12,0x1001010111200,[.raw 2 0x1f7757f 10 0x1350209040134020604]⟩,⟨2,0x52ef02,0x110210000111,[.raw 2 0x35f7fd5 10 0x1340132012706012d02]⟩,⟨2,0x78e7424,0x2110010000111,[.raw 2 0x35f7fd5 10 0x131012f012c06012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t985.length) := [(0x7e3c1,0,0),(0xfc845,0,1),(0xfc78d,0,2),(0xfc777,0,3),(0xfc5da,0,4),(0xfc844,0,5),(0xfc9bc,0,6),(0xfc943,0,7),(0xfc878,0,8),(0xfc882,0,9),(0xfc7e5,0,10),(0xfc75f,0,11),(0xfc597,0,12),(0x7e377,1,1),(0xfc824,1,2),(0xfc76c,1,3),(0xfc919,1,4),(0xfc6e9,1,5),(0xfc73a,1,6),(0xfc6a0,1,7),(0xfc6e6,1,8),(0xfc76f,1,9),(0xfc6ef,1,10),(0xfc8ad,1,11),(0xfc867,1,12),(0x5e89474,1,16),(0xfa3b36c,1,25),(0xae3d4b5,1,30),(0x3c5a92eb,1,53),(0x7e42d,2,2),(0xfc7c6,2,3),(0xfc7d8,2,4),(0xfc6e5,2,5),(0xfc76b,2,6),(0xfc620,2,7),(0xfc70e,2,8),(0xfc7e7,2,9),(0xfc73f,2,10),(0xfc901,2,11),(0xfc966,2,12),(0x7e407,3,3),(0xfc7be,3,4),(0xfc7cf,3,5),(0xfc779,3,6),(0xfc7d4,3,7),(0xfc792,3,8),(0xfc78f,3,9),(0xfc775,3,10),(0xfc789,3,11),(0xfc7da,3,12),(0x18d2ff6,3,43),(0x963349bd,3,50),(0x7e3f9,4,4),(0xfc7fd,4,5),(0xfc8a4,4,6),(0xfc996,4,7),(0xfc8aa,4,8),(0xfc68a,4,9),(0xfc8c9,4,10),(0xfc57f,4,11),(0xfc54a,4,12),(0xd1b50feb,4,45),(0x7e3ee,5,5),(0xfc6fc,5,6),(0xfc7d5,5,7),(0xfc792,5,8),(0xfc7bd,5,9),(0xfc7b6,5,10),(0xfc75a,5,11),(0xfc7b3,5,12),(0x7e1ee,6,6),(0xfc3f5,6,7),(0xfc5f2,6,8),(0xfc776,6,9),(0xfc7eb,6,10),(0xfc9a7,6,11),(0xfcd19,6,12),(0x7e336,7,7),(0xfc734,7,8),(0xfc69b,7,9),(0xfc8d7,7,10),(0xfc65b,7,11),(0xfc962,7,12),(0x7e3b3,8,8),(0xfc72b,8,9),(0xfc813,8,10),(0xfc767,8,11),(0xfc87a,8,12),(0x7e447,9,9),(0xfc71f,9,10),(0xfc955,9,11),(0xfc98f,9,12),(0x36ecc11d,9,44),(0x14708d26,9,51),(0xce50488,9,52),(0x7e3c1,10,10),(0xfc63e,10,11),(0xfc581,10,12),(0x3be44b37,10,55),(0x7e538,11,11),(0xfc995,11,12),(0x7e26b,12,12),(0x56e6386f,12,55),(0x383738,13,51),(0xc894ad1,14,51),(0x992201a,14,55),(0x85ece13,15,47),(0x149bd263,15,55),(0x7963e7d,16,29),(0xdcd6c5,16,43),(0x235d76fd,16,53),(0x11c1d595,16,54),(0x49743ee,18,35),(0xd79d49c,18,47),(0x820fd82,19,47),(0x41e6ff9,20,53),(0x4fddd02,20,54),(0x865530b,24,29),(0x1a57df,24,43),(0xa3cb258,24,44),(0x13a0421f,24,45),(0x98d7fa7,24,47),(0x24d5802,24,53),(0xc337198,25,45),(0x3646013,25,46),(0xb7f2d53,25,51),(0x4064603,25,52),(0x107ffd88,26,45),(0x1b54a16,28,45),(0xefb690d,28,51),(0x4a88490,29,31),(0x22530d8d,29,36),(99425,29,42),(0x6de1222,29,44),(0xd8ec07a,29,45),(0x1057f5dd,29,47),(0x9cc274f,29,50),(0x64e27f8,29,51),(0x2a748e94,29,52),(0x10801d30,30,47),(0xf67fbcf,31,47),(0x9bddf6b,31,55),(0x14695f14,32,45),(0xd78856b,33,55),(0x21a5268,34,43),(0x27a9924a,34,45),(0x182bfd6a,34,47),(0x17a2233e,34,53),(0x2317c8e7,35,36),(0xc844114e,35,52),(0x101322b,37,54),(0x8b5f21,40,54),(0x2e63571,43,45),(0x2c79ae6,43,50),(0x6c440913,46,50),(0x2d99e6f9,50,52),(0x1329b975,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa10df1,![2,-2,-2,0,-1,2,0,3,1,0,1,-3,-4]),(90541,![20,-23,-23,0,-11,20,0,33,10,3,6,-31,-40]),(0x7a2aa66,![1,0,0,0,4,0,-1,-1,1,-4,-2,0,-2]),(0xddcea,![13,12,-5,0,-28,26,22,14,13,0,-5,-36,-40]),(0xed6a3,![6,-2,11,0,-40,4,28,-5,-4,28,-20,37,12]),(0x6aa26b,![3,2,-2,0,0,4,-2,-3,-2,-1,-1,1,1]),(23955,![22,-40,-2,0,15,0,0,7,-11,-5,-22,11,-23]),(0xe212a,![14,-3,-6,0,20,-5,-40,-27,-12,-13,9,1,36]),(0x5f052e,![2,-2,1,0,-3,-3,4,-3,-1,1,0,4,2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t985 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N985

namespace W113Vega13.C08.N987
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t987
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t987.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3d4fadd517d024f98,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020136020b04]⟩,⟨2,0x3176d1a2c23b08c72,0x2101001011011,[.raw 2 0x377dd75 14 0x1380201370132012f012c01270a]⟩,⟨2,0x10388e0c5c95594c8,0x1101201010001,[.raw 2 0x177ddfd 10 0x1340132012d06012702]⟩,⟨2,0x62d8957537b19a04,0x1101021010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1997cc5529f535024,0x1001211010011,[.raw 2 0x1f75df5 14 0x13701340133013201270a012f02]⟩,⟨2,0xf9bcc656050000d6,0x1021011010011,[.raw 2 0x1f75df5 37 0x1af36323302c52d01e12c072b012801962701261420141d1419141401d20d04d81b012f02]⟩,⟨2,0x215bbfa62b2d98b44,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,0x143b416c928315b54,0x110101000211,[.raw 2 0x35ddff5 10 0x1340206040135020904]⟩,⟨2,0x2c7a2584384bec12a,0x1000010121100,[.raw 2 0x1ff775f 23 0x1350201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0xe5ca7761b1cd25f4,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x1c31ac1823906f4f8,0x120100101100,[.raw 2 0x37df75f 37 0x12f0201af36323302c52d01e12c072b012801962701261420141d1419141401d20d04d81b]⟩,⟨2,0x26cf60b287b72718,0x110100201100,[.raw 2 0x35dff5f 23 0x12f0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x2158ffde250f5d82c,0x110110001112,[.raw 2 0x35d7f57 14 0x13401330132012f01270a012e02]⟩,⟨2,0x3660cecadb2c3362,0x111101020011,[.raw 2 0x355dff5 23 0x1290a21201d051c051b051a05140511050d6913013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t987.length) := [(0x1efbae69910eae610,3,38),(0x3e1e8a8bcaf3a484,3,43),(0x3565f0ae265af2750,9,20),(0x537d519df9754d77c,9,24),(0x155ba05c597c737b1e,9,55),(0xf9d0d56def161e5a0,13,44),(0x9ec7bb4a7e6280ece,13,51),(0x2f8579ff1c11818ca,13,56),(0x2e42cdda2381ca78e,14,52),(0x64f6573fafb35fdac,14,56),(0x2a7f02a1a79f2143c,15,47),(0x898a91a63075840c,15,53),(0x210bf9618c98f7bf0,16,53),(0x2be592a9bf7904d4a,16,56),(0x35d1d14244f86b19a,19,56),(0xd15dbfd1ea951d4c,20,24),(0x752f0d13aa13b08c4,20,44),(0x485e14e4d49dfa3fe,20,50),(0xc06019e5d7c48d24,22,44),(0x6661da2cdac19388,23,47),(0xbb1c0e4a790e71a4,23,54),(0x19ef52ff8785e069c,24,29),(0x1c2f0d92336df8544,24,35),(0x21a24e02fd96a4a8,24,40),(0xed67b82be2b23ec64,24,44),(0xd0f12f62eed796616,24,45),(0x16565e4bb3c76fc2a,24,47),(0xabf277401f3e7126a,24,53),(0x361c5ba26f9cc20ae,24,54),(0x29d4df3aeccdab98c,25,25),(0x7e38e38ea4ea146b4,25,46),(0x2081df8c4c77c112a,25,50),(0x334fffba9ec2b4412,25,52),(0x3a9d5239ce442146e,25,54),(0x13a865584305b900c,25,56),(0x23a2bc855947a78d4,29,29),(0x4b23011f2d13f08e,29,40),(0x46f2ec4130bddfa0,29,43),(0x8aed9ef7b06f80a64,29,44),(0x9ec724e717b7f100e,29,45),(0x5cf40457b80d630c,29,53),(0x97c798dc03e4b54de,29,55),(0x3c8f22e467ac68efc,30,52),(0x47547ca2c6c0a5b26,30,56),(0x42d67b937df3cf3ac,31,35),(0x2eb241802f145379c,31,47),(0x629d719e50b2f9174,31,54),(0x7ef8eafdbe8199b42,32,56),(0xca2d426702e16a6f0,33,47),(0xadd54e62889158ea,33,53),(0x1b66bff214563ef08c,34,44),(0x2dd19ecd212d53c32,35,52),(0xd6bf984a194480f08,35,55),(0x174a400310035a610,36,43),(0xc19963ed080a731ae,36,54),(0x99cfa0a2e577c805,38,47),(0xd2b14c9eb92115,40,43),(0x98a4f87351bbc7ef,40,51),(0x6dbc0b5335923656,40,53),(0x22d9a88a5a341980d,41,47),(0xa030d0fe966931ba,42,54),(0x2f93c6ae40745d,42,56),(0x1305c8d15b72d419f,43,44),(0x16effdcb04c70dfd9,43,45),(0x1d5a96f4e8646bcab,43,47),(0x1ebd8d8207899b22c,43,50),(0x2fb6d77f4838ab0a,43,53),(0x644c22e8ddb5375a,43,56),(0x9c45f8a13aa4e9c04,45,50),(0x57e98c9eb632b8f47,47,51),(0x83d02f982ccd7374c,48,53),(0x40035bd0422945eb8,49,55),(0xca5f2cbc031288554,49,56),(0x3c419acb5938b91f7,50,52),(0x3d8270ab358f4ba73,50,54),(0x24e042792bc18f2e8,50,55),(0x11603b97e961767d18,50,56),(0x142867a22090ed9107,52,56)]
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
theorem conclusion : AffineWireTree.Solves t987 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N987

namespace W113Vega13.C08.N988
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t988
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t988.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x67b83fa,0x1000100110200,[.raw 2 0x1fdf5ff 16 0x137013501340601360133012f020b08]⟩,⟨2,0xd43ad82,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020136020b04]⟩,⟨2,0x1283a20,0x10110200110,[.raw 2 0x3dd7fd7 14 0x1380201040133012f012e020b08]⟩,⟨2,0x1c2e508,0x10110201100,[.raw 2 0x3dd7f5f 16 0x1380133012f0601340131012d022308]⟩,⟨2,0x759e9a,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x1e7ef80,0x10120101100,[.raw 2 0x3ddf75f 10 0x1380133012f06013102]⟩,⟨2,0x5070d36,0x10120100100,[.raw 2 0x3ddf7df 8 0x138020133020b04]⟩,⟨2,0x477192b,0x1101021010011,[.raw 2 0x177ddf5 10 0x1310201380133012f06]⟩,⟨2,0x56b1a84,0x110110200110,[.raw 2 0x35d7fd7 14 0x138020b0201060133012f012e06]⟩,⟨2,0x7e9d77,0x1201011010001,[.raw 2 0x1f75dfd 8 0x13202012f020104]⟩,⟨2,0x40bc77e,0x1101201010001,[.raw 2 0x177ddfd 10 0x1340132012d06012702]⟩,⟨2,0x26f7e9,0x1101201011001,[.raw 2 0x177dd7d 16 0x13401330132012f012d0a0138020104]⟩,⟨2,0x2c6b120,0x110101000211,[.raw 2 0x35ddff5 10 0x1340206040135020904]⟩,⟨2,0xc9a94c,0x110110000112,[.raw 2 0x35d7fd7 14 0x13401320127060133012f012e06]⟩,⟨2,0x3d8809,0x110110001112,[.raw 2 0x35d7f57 14 0x13401330132012f01270a012e02]⟩,⟨2,0x18403c9,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x28a6f89,0x2010010001111,[.raw 2 0x3df7f55 12 0x133012f012c060137020b04]⟩,⟨2,0x279d654,0x110210000111,[.raw 2 0x35f7fd5 10 0x1340132012706012d02]⟩,⟨2,0x14bc23f,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x3565f26,0x1001010111200,[.raw 2 0x1f7757f 10 0x1350209040134020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t988.length) := [(58396,0,0),(0x1c014,0,1),(0x1c1cf,0,2),(0x1c297,0,3),(0x1c345,0,4),(0x1bda1,0,5),(0x1bf94,0,6),(0x1bff8,0,7),(0x1c56f,0,8),(0x1c219,0,9),(0x1c3de,0,10),(0x1c09b,0,11),(0x1c043,0,12),(57847,1,1),(0x1c2e0,1,2),(0x1c23c,1,3),(0x1c46c,1,4),(0x1c141,1,5),(0x1c1ee,1,6),(0x1c365,1,7),(0x1bf95,1,8),(0x1c06c,1,9),(0x1c34c,1,10),(0x1c64f,1,11),(0x1c3e7,1,12),(0x4b9530b,1,31),(0x8ad835e,1,54),(57687,2,2),(0x1c22d,2,3),(0x1c1e7,2,4),(0x1c0f6,2,5),(0x1c397,2,6),(0x1c2fe,2,7),(0x1c2ac,2,8),(0x1c2b1,2,9),(0x1c3af,2,10),(0x1c2a3,2,11),(0x1c1a0,2,12),(57636,3,3),(0x1c2a5,3,4),(0x1c255,3,5),(0x1c253,3,6),(0x1c257,3,7),(0x1c23e,3,8),(0x1c25d,3,9),(0x1c257,3,10),(0x1c24b,3,11),(0x1c259,3,12),(0x8866a4,3,41),(56419,4,4),(0x1c785,4,5),(0x1c637,4,6),(0x1c30a,4,7),(0x1c710,4,8),(0x1c944,4,9),(0x1c233,4,10),(0x1bc3e,4,11),(0x1bfff,4,12),(58066,5,5),(0x1bfa7,5,6),(0x1c21a,5,7),(0x1c353,5,8),(0x1c168,5,9),(0x1c06f,5,10),(0x1bf15,5,11),(0x1c4b2,5,12),(57823,6,6),(0x1c194,6,7),(0x1be4b,6,8),(0x1c0c3,6,9),(0x1c274,6,10),(0x1c9a3,6,11),(0x1c4fb,6,12),(58189,7,7),(0x1c00b,7,8),(0x1c016,7,9),(0x1c46e,7,10),(0x1c1da,7,11),(0x1c256,7,12),(0x13f6dc94,7,52),(57107,8,8),(0x1bed7,8,9),(0x1bf27,8,10),(0x1c666,8,11),(0x1c4f6,8,12),(0xb9a889fa,8,47),(57091,9,9),(0x1bf9b,9,10),(0x1c7ac,9,11),(0x1c521,9,12),(0x11bc74b0,9,44),(0x4d6ee322,9,45),(0x2054dc51,9,52),(0x91be6077,9,55),(57797,10,10),(0x1c5a5,10,11),(0x1c1cd,10,12),(57796,11,11),(0x1c00b,11,12),(0xd322174,11,52),(57616,12,12),(0x1d3880e0,13,51),(0x32b40dc4,13,52),(0x93f5cbc,14,51),(0x79ddcdc,16,29),(0x367e53d6,16,35),(0x27e9a6,16,43),(0x1173429a,16,47),(0x25385a12,16,53),(0x1ecb1cd6,16,54),(0x2aec075,17,55),(0x13b2ad3,18,29),(0xb8dc055,19,47),(0x8c43c43,24,29),(0x326635a,24,35),(0x146e355,24,44),(0x13c51b71,25,29),(0x7f6e8c0,28,51),(0x2cb2a65e,29,36),(0x5134974,29,44),(0x209724ab,29,45),(0x3ba91e43,29,47),(0xf2e059,29,52),(0x888de91,29,55),(0x790a6ab,30,52),(0xc939e05,31,47),(0x8d98d6,33,47),(0x1404846,34,43),(0x10450dc5,34,52),(0xab7cdf23,34,53),(0x19a33e6d,35,36),(0xa30049d1,35,50),(0x5b4afc9d,35,51),(0x64585977,35,52),(0x34ff920,36,47),(0x434813,36,53),(0xdc711bd,37,51),(0x247d8f4,37,52),(0x2bd92b,40,53),(0x70c053,43,44),(0x248b2f3,43,45),(0x83ba2c,43,50),(0x1005a74,43,55),(0x1e65f2b4,44,53),(0xd208073b,45,53),(0x208781b4,46,50),(0x10d0880,47,52),(0x1448793e,50,51),(0x41a9963,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1d33584,![1,0,2,0,-2,2,4,-1,1,0,-4,0,-1]),(0x1d435b,![3,-3,-6,0,40,-4,-2,-17,11,-35,-22,5,-3]),(0x316df99,![2,3,0,0,-1,-4,1,-1,2,-1,2,2,-2]),(0x106bed,![21,9,2,0,-40,30,21,-4,2,16,-18,-4,-9]),(0x1439ad,![25,-20,5,0,-9,-15,-13,15,7,-1,17,-40,-23]),(0x279e5,![29,-22,-11,0,30,30,-33,-32,5,-12,-40,-13,10]),(0x2bd6b0f,![4,-2,-2,0,0,-4,2,-4,2,2,1,4,-1]),(0x65774fe,![0,0,1,0,2,-2,-4,-1,0,0,0,1,2]),(0x46e37,![8,-17,7,0,6,-2,32,-40,-6,14,-26,38,8]),(0x1941124,![2,1,-1,0,0,4,3,-3,2,0,-4,0,-3]),(0x3af29,![15,-18,2,0,40,13,-25,-19,-36,-29,-31,39,24]),(0x6438b,![2,-40,-7,0,13,-8,3,2,11,-3,-2,-19,-2]),(0x75375,![40,0,0,0,-8,-35,-2,-14,6,-2,11,18,-13])]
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
theorem conclusion : AffineWireTree.Solves t988 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N988

namespace W113Vega13.C08.N993
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t993
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t993.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x11f7cd5299bbf6f79b6,0x1001010111200,[.raw 2 0x1f7757f 8 0x137020134020604]⟩,⟨2,0x194d1901afb35ccd240,0x1001010210011,[.raw 2 0x1f77df5 21 0x539053805340a2206190218020d0f0f012f020604]⟩,⟨2,0x1df9bea31125bf411bc,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,0xbd2c0685f0a10ec8f8,0x1001010111002,[.raw 2 0x1f7757f 16 0x13901380132012e01270a0134020604]⟩,⟨2,0x1b1463b6e14a50277f2,0x1000200111100,[.raw 2 0x1fff55f 10 0x1300201350132012706]⟩,⟨2,0x1562b933abf2e1fa250,0x1001200111000,[.raw 2 0x1f7f57f 19 0x139021936012b012a0a20141f0a1b0a194b0f]⟩,⟨2,0x27e6d50bb65e6b3cb4e,0x1001100112000,[.raw 2 0x1f5f5ff 8 0x139020138020604]⟩,⟨2,0x2214be04254080288,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115013902]⟩,⟨2,0x26a1c94ade3549b02,0x110211000111,[.raw 2 0x35f5fd5 19 0x1936012b012a0a20141f0a1b0a194b0f013902]⟩,⟨2,0x292889723df71c9abca,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x8b3485fa178d0eff4e,0x1000100211100,[.raw 2 0x1fdfd5f 12 0x13002013501320127022308]⟩,⟨2,0x26bafd652de2e9a6e9e,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x12e0205380a22041e021d021802100f0d]⟩,⟨2,0x2f11f7e70c1c1d4212,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x2278bc07666abd2188,0x1001000111002,[.raw 2 0x1f7f57f 23 0x1390138012e061936012b012a0a20141f0a1b0a194b0f]⟩,⟨2,0x1eed010f0f4b3ef9d8a,0x1001000211001,[.raw 2 0x1f7fd7d 21 0x1390138012e060536052f0220021e021b04190a0d]⟩,⟨2,0x349d730bec2be1021e4,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,0x16c29823fb4e7afeab6,0x110100201100,[.raw 2 0x35dff5f 26 0x12f02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x6df9b24265d74e3f88,0x110100001112,[.raw 2 0x35dff57 14 0x1340133012f060132012e012706]⟩,⟨2,0x21f834046c4737f87e,0x110110201100,[.raw 2 0x35d7f5f 12 0x132012f012706012e020104]⟩,⟨2,0x6692e947ef8281bc16,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0xf4686619075941949c,0x1000210111100,[.raw 2 0x1ff755f 38 0x1c839193301fa3202c53001fa2c0b2b0128322401d21e0a19018c180a100a0f058a1b013502]⟩,⟨2,0x180f9cf30e8f323212c,0x111011200011,[.raw 2 0x3575ff5 12 0x13501320127022308013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t993.length) := [(0x86902125c5b5111bc8,6,40),(0x25e52648767ae0c3a64,13,14),(0x80cdb802a4e8c63b738,13,44),(0x5ef0c20622638024338,13,51),(0x377810fc2d80ff3471e,13,56),(0x114dc5084ab0e1b0668,13,57),(0x11c5db50284afaddac,14,14),(0x29486e458d3c3979a54,14,17),(0x1e64850d4505338880,14,29),(0x5b0720270b480a6ceec,15,56),(0x5755a2169324a184832,16,56),(0x11fe3cc8da43d0c700c,17,17),(0xb139d6ea945193adb6c,17,35),(0x7d24e880c7ed371292e,17,49),(0x7eb00bca6bd96f8a05c,17,57),(0x477e5c6c40ec2900a5c,18,51),(0x408bbb4705bfd4a0524,20,55),(0x159d9fd49e3ce3af920,21,29),(0x2be2a459900871ba336,21,55),(0x1c98f1c4e6c4dd33758,22,25),(0x526db522fade5fb106e,22,44),(0x12ec20d058c686d080,22,55),(0x5e5294a246b73026c8,23,25),(0x7ef8e97e917fd2085c,23,30),(0x54a0b0da92800abd40,24,37),(0x12356cbf928218b8dd0,25,25),(0xe005fd7afdc502a0b8,25,26),(0x493fa90c4bd257fdeb8,25,27),(0x43721a1400ff7144368,25,53),(0x183760c06e933135c0c,25,57),(0x327e2633efc0440ff38,26,44),(0x106c7b9c434c97a82f58,26,57),(0x113560147e4cc20e018,27,27),(0x1c63a58f6f46267a19e,27,39),(0x2f6c20450c1728d264e,27,53),(0x30886733f9f68fb9018,29,29),(0x15f67a3935cfaf8af9c,29,32),(0x45528891951ed9a544,29,38),(0x20e4cecf38d96e55e4,29,42),(0x1acaf94a4909e0b8374,29,47),(0x11167fbeabacf6ea628,31,32),(0x1d77bcb101aa7779560,32,32),(0x751a6bd56ed7feb7bcc,32,45),(0x566db649b28850b5370,33,44),(0x4db1d3f44e65c6aa22,33,51),(0x923c68c8d8cd4b764de,33,56),(0x2ff49c9f7073b420884,33,57),(0xd1d314b095d76004e6,38,44),(0x5a22818663179bee03,38,47),(0x453825c0521695a954,38,53),(0x60fb690e0646273d53,38,55),(0xbd1a5c19efea0e9336,38,57),(0xad5a52f54b5e6e74,40,43),(0x4127304500fcbc2953,40,55),(0x12986da43966c5b298b,41,56),(0x189d4f11ec3d4231c3b,41,57),(0x4e3f8075e46abf3533,42,55),(0x86d3b2da7a4c6294,43,43),(0xeac48dea5ac91e35b5,43,44),(0x1c1b6d31f3d2b143df7,43,45),(0xf94eb0ee6aeb1d699a,43,46),(0xb786d4f5c3ebb098b7,43,47),(0x180696f195667bd33dd,43,50),(0x11830ca030cd2f55f78,43,53),(0x10f898c9281c5cce219,43,56),(0xbfa58df5bc097707c3,43,57),(0x29b67908cd7709ec892,46,51),(0x37eba2e1bc8b5d6be39,47,54),(0x64fb8a94aa224f49575,51,51),(0xdb7d9bd0458c8551e24,54,57)]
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
theorem conclusion : AffineWireTree.Solves t993 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N993

namespace W113Vega13.C08.N994
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t994
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t994.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x13141847,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020139020904]⟩,⟨2,0x536184f,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,0x2136aea,0x1101021010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xd31bea,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,0x947636,0x111211000011,[.raw 2 0x3575ff5 10 0x1350132012706013002]⟩,⟨2,0x5eac111,0x1101201010001,[.raw 2 0x177ddfd 10 0x1340132012d06012702]⟩,⟨2,0x17eb4d5,0x110110201110,[.raw 2 0x35d7f57 17 0x5380a22041e021d021802100f0d012e02]⟩,⟨2,0x7f6be1,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x42eaa33,0x110100201100,[.raw 2 0x35dff5f 26 0x12f02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x46d1050,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,0x229ccfe,0x110010001112,[.raw 2 0x35f7f57 11 0x13802192d012b012a1907]⟩,⟨2,0x4eb8153,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x1c73c7a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13902012d02]⟩,⟨2,0x1a0e869,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x4d38ce1,0x110101000211,[.raw 2 0x35ddff5 8 0x134020604013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t994.length) := [(0x104165,0,0),(0x207722,0,1),(0x207560,0,2),(0x207c48,0,3),(0x207f16,0,4),(0x207dea,0,5),(0x2079b1,0,6),(0x2078f8,0,7),(0x207ae3,0,8),(0x207be9,0,9),(0x207de9,0,10),(0x207ab4,0,11),(0x2079df,0,12),(0x103e9c,1,1),(0x207d0e,1,2),(0x207c6e,1,3),(0x2077a6,1,4),(0x207bd4,1,5),(0x2079a7,1,6),(0x207e2e,1,7),(0x207c8f,1,8),(0x207e15,1,9),(0x207fd7,1,10),(0x20790e,1,11),(0x207e3d,1,12),(0xe800296,1,50),(0x103f57,2,2),(0x207c46,2,3),(0x20788c,2,4),(0x207951,2,5),(0x207a29,2,6),(0x207d23,2,7),(0x207bdf,2,8),(0x207edc,2,9),(0x207ed6,2,10),(0x207d25,2,11),(0x2080f8,2,12),(0x103daa,3,3),(0x207c2c,3,4),(0x207b67,3,5),(0x207b79,3,6),(0x207b53,3,7),(0x207b6b,3,8),(0x207b74,3,9),(0x207b80,3,10),(0x207b7f,3,11),(0x207b68,3,12),(0x103e71,4,4),(0x207b8f,4,5),(0x207bfd,4,6),(0x207c90,4,7),(0x207d5c,4,8),(0x207cc5,4,9),(0x207ba3,4,10),(0x207b60,4,11),(0x207a95,4,12),(0x54594e54,4,45),(0x103e8b,5,5),(0x207967,5,6),(0x2079f8,5,7),(0x2079aa,5,8),(0x207d43,5,9),(0x207f50,5,10),(0x2079fb,5,11),(0x207bfa,5,12),(0x103a3f,6,6),(0x2079b5,6,7),(0x207730,6,8),(0x20820c,6,9),(0x2084ce,6,10),(0x207b7b,6,11),(0x208300,6,12),(0x103e92,7,7),(0x207ce7,7,8),(0x207a38,7,9),(0x207d1a,7,10),(0x2078ad,7,11),(0x207e33,7,12),(0x103f15,8,8),(0x207a0f,8,9),(0x207ec2,8,10),(0x2075f3,8,11),(0x207d59,8,12),(0x103c86,9,9),(0x207468,9,10),(0x208259,9,11),(0x2078e5,9,12),(0x1f2de925,9,51),(0x58973989,9,53),(0x10387a,10,10),(0x207cd1,10,11),(0x20733d,10,12),(0x1041cb,11,11),(0x207f38,11,12),(0x103c04,12,12),(0x48e1932,13,46),(0x1023e22b,13,48),(0xbd578a8,13,51),(0x1441a458,13,56),(0x8594384,15,56),(0x10b5b0af,16,55),(0x16297e3f,17,45),(0xaef9549,19,51),(0x29c603b,21,51),(0x8fd35cc,22,51),(0x1cdf02d,23,56),(0xaae9cc0,24,45),(0x9ba25f9,25,29),(0xe9b7ef,25,55),(0x9b999d,27,56),(0x5673979,28,51),(0x33cf8e03,29,36),(0x133c7a69,29,44),(0x22fd4751,29,45),(0x3c9ef12e,29,47),(0x16c241d4,29,48),(0x1ac4bbcc,29,53),(0x389c9de,29,56),(0x12e4fdf9,30,45),(0x2e4c9852,30,47),(0x14e9b23,31,35),(0x29a5305,32,45),(0x1c839924,33,56),(0xf97f97,34,43),(0x413a72be,35,36),(0x53eeada9,35,44),(0x9c5aa624,35,48),(0x29d47dff,35,50),(0xcb26bea,35,51),(0x57611de5,35,52),(0xa694c5d,35,54),(0x12ed2c2,36,43),(0x23655515,36,56),(0xf5da0,38,53),(92468,40,43),(0x95528c,40,46),(0x11952b0,40,56),(0xd0218f,42,56),(0x7dddf6a,43,45),(0x32a4799,43,47),(0x3a8342a,43,50),(0x2616037,43,54),(0x585aa4a,44,55),(0x6fbcdb1,44,56),(0x243653f6,45,49),(0x10a8b0b0,46,51),(0x2a19c3f,46,54),(0x4e33e9f9,47,48),(0x1eaa36d,47,49),(0x1ab5539e,50,52),(0x28cfc355,50,53),(0xd170d1c,53,55),(0x6f764c44,53,57),(0x7ef8a5d,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1683032,![2,-2,-2,0,-1,1,-1,3,2,2,1,-4,-4]),(0x3b748fc,![1,1,-1,0,4,0,-1,0,1,-3,-2,0,-3]),(0x3a4e7,![6,8,11,0,-16,19,37,20,15,-13,-37,-6,-40]),(0x9e08d4,![1,-1,2,0,2,-2,-3,-3,-2,2,-2,4,3]),(61634,![23,-17,-17,0,37,6,30,-16,-15,-40,-24,31,-37]),(0x63103,![14,-31,1,0,31,-33,-21,-40,-23,-3,6,39,38]),(0x1c101,![40,-10,-23,0,26,5,-29,-13,13,-24,7,-37,-25]),(0xf2538,![35,-4,-26,0,-19,40,26,-25,-34,20,1,27,-25]),(0x23d751,![0,2,1,0,1,1,3,-1,1,-3,-4,2,-2]),(0x61c86,![3,17,10,0,10,8,34,-6,5,-33,-40,23,-17]),(0x8faa8c,![1,-1,0,0,1,-1,-1,-2,-2,2,0,4,1]),(0x90476,![5,-15,2,0,14,-12,-5,-22,-19,17,-4,40,11]),(0x150ff3,![12,-6,-1,0,40,-3,-27,-11,-1,-25,0,-16,-5])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t994 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N994

namespace W113Vega13.C08.N997
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t997
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t997.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x37ef079ba369a43df6,0x1101001210001,[.raw 2 0x177ddfd 28 0x373a3c323c2f3c2e012b012a01296e2302130a120a1101aa17012702]⟩,⟨2,0xbe5b485f40325a6e58,0x1101001010021,[.raw 2 0x177ddfd 6 0x13a02012702]⟩,⟨2,0x5caee4c8ede7e0e57da,0x2101001010011,[.raw 2 0x377ddf5 12 0x13a02012f012d012c020708]⟩,⟨2,0x555ff016403300149f4,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13a02012f020704]⟩,⟨2,0x869d6a595bf9cb64718,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1300201390137013506]⟩,⟨2,0x538ae05a42d88b7ed6e,0x1001010111200,[.raw 2 0x1f7757f 8 0x137020134020604]⟩,⟨2,0x44205fcae480005dc2,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0x36f0198bf50f73aebf2,0x1000200111100,[.raw 2 0x1fff55f 8 0x130020135020704]⟩,⟨2,0x4ce5a8fafc8406514c,0x1101201010001,[.raw 2 0x177ddfd 10 0x1340132012d06012702]⟩,⟨2,0x6055d345ff773cc382,0x2101001011011,[.raw 2 0x377dd75 16 0x13a0133012f060138012f012c020708]⟩,⟨2,0xca3ed7bc475e6ce808,0x1001010211011,[.raw 2 0x1f77d75 12 0x13302220401390138012f06]⟩,⟨2,0x1b691df0f79bd7dff4a,0x1021011010011,[.raw 2 0x1f75df5 24 0x193864337d2c0128192704266423321d0a19019613012f02]⟩,⟨2,0x1b5c8ecd6e814243354,0x1201011010001,[.raw 2 0x1f75dfd 8 0x13202012f020104]⟩,⟨2,0xecb7e1b80175f15a44,0x1000210111100,[.raw 2 0x1ff755f 8 0x130020704013502]⟩,⟨2,0xedcb009596a9f29a88,0x110101000211,[.raw 2 0x35ddff5 8 0x134020604013702]⟩,⟨2,0x195d078595951d5c954,0x110110001112,[.raw 2 0x35d7f57 12 0x1340133012f020708012e02]⟩,⟨2,0x1a3a53a038105c7316c,0x110100001112,[.raw 2 0x35dff57 12 0x1340133012f06012e020704]⟩,⟨2,0xc6acf375a619a395f2,0x110102100100,[.raw 2 0x35df7df 10 0x1390138012f06013302]⟩,⟨2,0x2ec45fe112098466692,0x2110100100100,[.raw 2 0x35df7df 10 0x136012f012e06013302]⟩,⟨2,0x1095ca032a97760d420,0x110101200100,[.raw 2 0x35ddfdf 12 0x1390138012f060133022204]⟩,⟨2,0x33adda3d10a44b8b602,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,0x21c0310af834f9eec3e,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x14f7d9364731e48ec82,0x2010010001111,[.raw 2 0x3df7f55 12 0x133012f012c060138020b04]⟩,⟨2,0x30e90e82a214281507a,0x2110010001111,[.raw 2 0x35f7f55 12 0x133012f012c020b08013802]⟩,⟨2,0x2d64fec7dc5c2f7381e,0x112101000011,[.raw 2 0x35ddff5 6 0x13502013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t997.length) := [(0x2b06ae4e2e1156bef6e,3,38),(0x24b7b907353f0525600,3,41),(0x24135917f95a8721be6,3,43),(0x24a5126e4fd438f176,13,43),(0x10286fb75fd9dceca548,13,44),(0x3f89a78d45ada852618,13,51),(0xe61b9cdbb35807fb026,13,58),(0xf101f841da8679c4650,15,47),(0xf0dffe1c38ad79aa38e,16,44),(0xabe2af52746d1dff368,16,58),(0x6d6cdc2582d2331f3d8,17,35),(0x5e15308f066d7b6488,18,35),(0x6c74d12c210330614e4,18,58),(0xa889ed8451b4c502a60,19,35),(0x33d185f5deb6fe21362,19,51),(0xbfc071e0151efa6b8ae,20,44),(0x13c756b5080fcbb57114,20,55),(0xd812fbfe85c7b446734,22,44),(0x7a6c7b24d050ec92b5a,22,51),(0x7dd4888ce62af2d5848,24,35),(0xa1ffff4afcdf895c664,24,44),(0x21cfd6b06ca9d704a18,24,45),(0x1b922b1b140fc1e8dfe,24,47),(0x17891ff9949c3b17ab76,24,56),(0x78f266bc1adefe85f6c,25,25),(0x2a9f399cfab344b5918,25,27),(0x82424243930b0d689d4,25,46),(0x19da6652d5992c67d2,25,50),(0x89962223cf8770564c8,25,53),(0xe523612d386512cf5c,26,35),(0x1ee44da4422d7e681d60,27,53),(0xf02b53250d09ed96b2,29,40),(0x1827ae21b11c342561e0,29,44),(0xef335a8c5c5ae58a25e,29,45),(0x10ae0a507c215e263954,29,56),(0x5feff9f01dccea24554,30,31),(0x6a99673a5f8ce2cc2bc,30,47),(0x12af79ae7cc628039436,30,53),(0xd4255fa03846d6fa344,31,35),(0x12a567d916c81edae08,31,57),(0x8073061ab1fadabc2,32,43),(0x2968bfa046cef113008,32,50),(0xe62a945b812f80a960,32,58),(0x2b37abc1b48b9275ada8,33,47),(0x22614a8e68ed1addf32,33,51),(0x8b683de3fd46355742a,33,58),(0x160ca076add82ce31f2,35,42),(0xbadcb3564a9f08cb,38,43),(0x21ead9c6375b9f3b1bc,38,51),(0x11e45fe5e8a6a15623b,39,40),(0x244f1379fce26ed728,40,43),(0x6ca2d29ff7e5976260,40,44),(0xcff94c5acaf2692d59,40,51),(0x11d52d33970e3b3ecf6,40,55),(0x4e50ef3880edb8c9917,41,47),(0x648b353d4d00ffb61,43,43),(0xd8c15b46b7197fe4ac,43,44),(0x1bf73959eaa5a28942b,43,45),(0x6ceb4639e720f566be,43,48),(0x7354b8a19743fce9b7,43,50),(0x66dfefbb08c6b3333a,43,51),(0x17bf7ca433fef18455a,43,54),(0x18a39eb74a89e63810b8,45,55),(0xd318c24ae41f13e8a6b,47,54),(0x4b169e0347f55231708,48,55),(0xe1d6a26141797411364,48,58),(0x29ec7d964a7cf5a6edf2,58,58)]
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
theorem conclusion : AffineWireTree.Solves t997 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N997

namespace W113Vega13.C08.N998
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t998
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t998.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x11ddb59c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1300201390137013506]⟩,⟨2,0x128f0e6,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913012f02]⟩,⟨2,0x1a19899,0x1021011010011,[.raw 2 0x1f75df5 27 0x143a143805371e33192c06200a1d021904160215100d3c17012f02]⟩,⟨2,0x11b3f97,0x1001011011012,[.raw 2 0x1f75d77 11 0x13302192f012b012a1907]⟩,⟨2,0x463f169,0x1101021010011,[.raw 2 0x177ddf5 6 0x13102013a02]⟩,⟨2,0x50695ec,0x10120101100,[.raw 2 0x3ddf75f 6 0x13a02013102]⟩,⟨2,0x3fd1152,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13a02012e020b020106]⟩,⟨2,0x4cf071c,0x1001010211011,[.raw 2 0x1f77d75 12 0x13302220401390138012f06]⟩,⟨2,0xbd1963,0x111211000011,[.raw 2 0x3575ff5 8 0x135020704013002]⟩,⟨2,0x1b1a335,0x1101201010001,[.raw 2 0x177ddfd 10 0x1340132012d06012702]⟩,⟨2,0xf7af06,0x1101201010011,[.raw 2 0x177ddf5 10 0x1340131012d06013a02]⟩,⟨2,0x5796135,0x110101000211,[.raw 2 0x35ddff5 8 0x134020604013702]⟩,⟨2,0x99d972,0x121101110000,[.raw 2 0x375d5ff 27 0x53a0a38053705320a2f0a23021e061d020d0f130133012f012c06]⟩,⟨2,0x2007f6e,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,0x741908,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x37dd9a1,0x110012000111,[.raw 2 0x35f7fd5 6 0x13902012d02]⟩,⟨2,0x5ec6ef,0x110012001111,[.raw 2 0x35f7f55 10 0x1390133012f06013802]⟩,⟨2,0x3bcc11d,0x1020010000111,[.raw 2 0x1ff7fd5 25 0x12c02053a0537053305320f2f0a2d0a23021e061d020d0f15]⟩,⟨2,0x190b23,0x1020010001111,[.raw 2 0x1ff7f55 27 0x133012f012c06053a0a38053705320a2f0a23021e061d020d0f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t998.length) := [(0x5fcde,0,0),(0xc02d6,0,1),(0xc044c,0,2),(0xc01ae,0,3),(0xbfa54,0,4),(0xc030a,0,5),(0xc0334,0,6),(0xc0181,0,7),(0xbfe21,0,8),(0xc039a,0,9),(0xc0202,0,10),(0xc0386,0,11),(0xc06cd,0,12),(0x602e1,1,1),(0xc0242,1,2),(0xc007c,1,3),(0xbfb38,1,4),(0xc0409,1,5),(0xc03aa,1,6),(0xc03c5,1,7),(0xbfd38,1,8),(0xc0176,1,9),(0xbfec2,1,10),(0xc03b6,1,11),(0xbfd75,1,12),(0x343b75c1,1,44),(0x60083,2,2),(0xc0070,2,3),(0xbfff6,2,4),(0xbff2a,2,5),(0xbff88,2,6),(0xc021b,2,7),(0xbfea5,2,8),(0xbff74,2,9),(0xc01e8,2,10),(0xc0168,2,11),(0xbfe77,2,12),(0x60027,3,3),(0xc019e,3,4),(0xc0037,3,5),(0xc006a,3,6),(0xc0065,3,7),(0xc0058,3,8),(0xc0044,3,9),(0xc0080,3,10),(0xc006e,3,11),(0xc004b,3,12),(0xaf79ee0,3,32),(0x1f6d332,3,40),(0x2ee338,3,43),(0xc633678,3,50),(0x60081,4,4),(0xc03d8,4,5),(0xc0592,4,6),(0xc0079,4,7),(0xc0693,4,8),(0xc0150,4,9),(0xbfcee,4,10),(0xbfe32,4,11),(0xc0101,4,12),(0x176c60b0d,4,47),(0x600fe,5,5),(0xbfcea,5,6),(0xbfce0,5,7),(0xc00a4,5,8),(0xc00e4,5,9),(0xbffb4,5,10),(0xc0083,5,11),(0xc000f,5,12),(0x5fd1a,6,6),(0xbfc59,6,7),(0xc002f,6,8),(0xbfef4,6,9),(0xc0408,6,10),(0xc0098,6,11),(0xc026b,6,12),(0x5ff95,7,7),(0xbfc3b,7,8),(0xc00b3,7,9),(0xc05ab,7,10),(0xc02eb,7,11),(0xc0584,7,12),(0x601dc,8,8),(0xc0119,8,9),(0xbfed7,8,10),(0xbfe82,8,11),(0xc03fe,8,12),(0x600a8,9,9),(0xc005a,9,10),(0xbfffe,9,11),(0xbfe11,9,12),(0x13b67156,9,53),(0x60083,10,10),(0xc01dc,10,11),(0xbfe9b,10,12),(0x600a1,11,11),(0xbfdbd,11,12),(0x5fb5b,12,12),(0x4592b2,13,43),(0x21ebb7cd,13,51),(0x1d6c0943,13,52),(0x5d20de7,14,51),(0x1453dd92,15,51),(0xe27e330,16,35),(0xc5e3afe,16,55),(0x4d98d74,17,51),(0x2410cee7,18,35),(0xc0d4701,18,51),(0xbfba4e,21,51),(0x10e618c8,24,35),(0xbce0ccb,24,47),(0xaeca436,25,29),(0x10538869,25,35),(0xc1e3be1,25,51),(0x181e0a6b,26,51),(0x202c35c,27,53),(0x75909,29,43),(0x39308c5d,29,45),(0x13d63ef8,29,47),(0x1d185f79,29,48),(0x1fce1ff3,29,50),(0x4b3b61a,31,47),(0x4530d71,33,51),(0x2440efd,34,43),(0x1277915e,34,44),(0x2911b70c,34,52),(0x11b34915,34,55),(0x527dd98e,35,36),(0x1928a1ba,35,44),(0x1119cc32,35,48),(0x7f84f245,35,50),(0x281df6a,35,52),(0x137cac03,35,54),(0x35d6594c,36,47),(0x16bd10,39,44),(0x323d1f3e,39,53),(0x10fb69,43,43),(0x3f785f1,43,45),(0xdbde73,43,50),(0xa99eb7,43,51),(0x24c9d4a,43,54),(0x9e6478e,44,44),(0x268a2e2c,44,55),(0x13958e3c,46,49),(0x544707f,46,50),(0x1483898d,47,58),(0x2bebfd84,50,52),(0x251af1aa,52,53),(0x24bc24d9,53,53),(0x6a66d499,53,57),(0xad0935a,53,58),(0x1e736d29,54,55),(0x54a0f448,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2f5ea,![26,-11,-16,0,-7,3,-40,7,4,22,13,-22,-14]),(0x5d041,![11,-2,23,0,-40,-35,3,40,-35,-5,40,20,6]),(0xb8b2d,![11,-3,-10,0,-9,8,2,17,19,2,4,-40,-39]),(0xf0c45,![4,-19,-8,0,31,-31,-9,-1,8,-40,16,-12,6]),(0x140173c,![2,4,2,0,-2,1,-2,2,-4,-4,2,-1,0]),(0x3cca8,![1,-20,2,0,-21,16,40,31,8,1,-24,0,-30]),(0x4482640,![1,1,0,0,3,1,2,-4,0,-3,-4,3,0]),(0x111927c,![4,0,-1,0,1,-1,-2,1,1,-2,0,-1,-4]),(0x256ed,![39,2,-13,0,12,-11,-23,7,11,-16,2,-8,-40]),(0xd70fc,![12,40,11,0,-26,13,-4,7,-25,0,3,19,-8])]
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
theorem conclusion : AffineWireTree.Solves t998 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N998

namespace W113Vega13.C08.N999
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t999
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t999.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x8083bc77ced158f202c,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,0xcbbcb50e2f58fa7d090,0x1021011010011,[.raw 2 0x1f75df5 24 0x193864337d2c0128192704266423321d0a19019613012f02]⟩,⟨2,0x8baaa7707a8986cd086,0x1000200111100,[.raw 2 0x1fff55f 10 0x1300201350132012706]⟩,⟨2,0x179615f5a9e5358621bc,0x2001100111000,[.raw 2 0x3f5f57f 10 0x13902012c020b020606]⟩,⟨2,0x988f7c0981f2fd898ee,0x1001200111000,[.raw 2 0x1f7f57f 19 0x139021936012b012a0a20141f0a1b0a194b0f]⟩,⟨2,0x5760644fc4ca5cbdb76,0x1001010111200,[.raw 2 0x1f7757f 8 0x137020134020604]⟩,⟨2,0x6f833549c31c0bcf60a,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13902492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0xc11118e60bdf044eea6,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0x2f83f549bc4b6b581a0,0x110211000111,[.raw 2 0x35f5fd5 19 0x1936012b012a0a20141f0a1b0a194b0f013902]⟩,⟨2,0x2558c7974371048d28a,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0xeabe51949a9b5adbd6,0x2010010001111,[.raw 2 0x3df7f55 12 0x133012f012c060138020b04]⟩,⟨2,0x10073bb7a3c71f79c36,0x2101101110000,[.raw 2 0x375d5ff 12 0x138020b040133012f012c06]⟩,⟨2,0x57302e2eb339da82414,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x37d1abb700108873aa,0x1101201010001,[.raw 2 0x177ddfd 10 0x1340132012d06012702]⟩,⟨2,0x53d0087a388ee4ccf18,0x110110001112,[.raw 2 0x35d7f57 14 0x13401330132012f01270a012e02]⟩,⟨2,0x263357c2ebc7e211fda,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,0x61282a32d6bbec1d9f6,0x110110201100,[.raw 2 0x35d7f5f 12 0x132012f012706012e020104]⟩,⟨2,0x2f0314d3c6e25ee2ba4,0x1000210111100,[.raw 2 0x1ff755f 38 0x1c839193301fa3202c53001fa2c0b2b0128322401d21e0a19018c180a100a0f058a1b013502]⟩,⟨2,0x1551d0ea01780dada7ac,0x1002010111100,[.raw 2 0x1ff755f 6 0x13702013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t999.length) := [(0x4cb54e780311c940251c,3,32),(0x11674fd64cd28fff7862,3,43),(0x77419e5309d10fa8270,13,13),(0xeb0f4793585a0906e64,13,14),(0x68b22da257e227cbce0,13,29),(0x8e3f91eed321fac2dc,13,43),(0x40ff5c162ff1a1532c60,13,44),(0x23ac289119d89e253766,13,51),(0x344afc011838c47759f2,14,55),(0x1e6c2d3543f7cc98624c,15,35),(0x337a7c64ab3a443a4dec,15,47),(0x3d6cac277b4ed3378ef6,15,51),(0x49252a8a433a7eb6e1e8,16,51),(0xf46b98bb2b576bfcdf8,16,52),(0x583357860eda4d304a4,17,17),(0x5f27c7a85055b40f68c8,17,35),(0xd1f3db48510eb82f25e,17,48),(0xaee4deee3d0a2318d0a,18,51),(0xbabbe5f4513516c1cb2,19,57),(0x19cfbc53cd599a0fe258,25,27),(0x2bc0bec768c80ec67792,25,51),(0x138fe052a26710306f20,25,53),(0x6545adad705d984fc588,26,35),(0x4bf627813ee966f767a4,26,44),(0x1ae74476ee6dfc004054,26,50),(0x3b5ed24df832f0dde016,26,57),(0xf5344bac9c2fd67d310,29,29),(0x7d0e97bc122853e53b8,29,44),(0x14f02730463370c14616,29,50),(0x3d7b3eb16d285a5862d4,29,56),(0x1a38b88a951565382b7e,30,44),(0x4d5fb03f95345dcc809e,30,47),(0x397aaf1d2e9bad4f1f1c,30,53),(0x912abc16e125f04b27c,31,31),(0x5f6b6ac75495b6deccc,32,44),(0x4ca3114af023ab85722,32,46),(0x2a1e70f06b2c1fd31976,32,51),(0x6b3f033d47a0b36731e,32,52),(0x59c4a13f237c38509638,33,35),(0x703528ef821acab4bca,33,48),(0x4d0cfdec5531ac727c8,33,50),(0x132e8b6ede0f3cd92abe,33,51),(0x7128995a545b2335858,33,57),(0x35a045ac2856377b566,35,38),(0x924b953bc8918a0e6d0,35,41),(0x5730bb80274d5c77a3a,35,42),(0xaa833394ed89fabad84,36,43),(0x18756a7a28a6bce7295,38,44),(0x63a101ba01dffb03262,38,47),(0xbce4c58127c4be5a94,38,52),(0x19d92911397cc1ad85,38,53),(0x5b35273df4dbe8fac18,38,57),(0x2d68752547d268cc07e2,39,39),(0x2926df14335d500ae,40,43),(0x22525e64949e67c8f0b,40,55),(0x45cc3ae9dc57af32d92,41,47),(0x75a8bebd3e509827549,41,57),(0x5d3d4dd886578dbb31,42,55),(0xaa74a2bfe80480a22,43,43),(0x37e6435c5a6e31e853c,43,44),(0x6da268985badfbcbe79,43,45),(0x2f6403eb09a349feae2,43,46),(0xf308d55dac902fc9ce8,43,47),(0x2cc1562d3dc0b044ece,43,50),(0x9daac290f01e21686f2,43,53),(0x66906d2055913a7d50,43,57),(0x124d68a3c3db0114c4719,47,54),(0x4599953b48efe8c43a35,48,48),(0x9c08d99e1fb355cdd7a6,48,51),(0x296a6e503c95f5d8026a,49,49),(0x1b53c2d53989957be099,50,52),(0x5e74d25db8785c78402f,52,54),(0x79c89532f201f1f420c8,54,57)]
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
theorem conclusion : AffineWireTree.Solves t999 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N999

namespace W113Vega13.C08.N1002
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1002
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1002.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x7ca7813,0x1000100121100,[.raw 2 0x1fdf75f 10 0x1300201390132012706]⟩,⟨2,0x3d3a63b,0x1000200111100,[.raw 2 0x1fff55f 10 0x1300201350132012706]⟩,⟨2,0x6f571ac,0x111001020011,[.raw 2 0x357dff5 10 0x1390201320130012706]⟩,⟨2,0x21846c6,0x121001010011,[.raw 2 0x377ddf5 14 0x139020132012f012d012c01270a]⟩,⟨2,0x25e373c,0x1001200111100,[.raw 2 0x1f7f55f 12 0x13002090401370132012706]⟩,⟨2,0x43a5910,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,0x44f8d0c,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,0x11b8ff0,0x110110001112,[.raw 2 0x35d7f57 14 0x13401330132012f01270a012e02]⟩,⟨2,0x7c0b5a7,0x110101020001,[.raw 2 0x35ddffd 11 0x1937012b01261907013802]⟩,⟨2,0x113d0b0,0x110201000011,[.raw 2 0x35fdff5 26 0x13702012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x2d7a1a9,0x110101000012,[.raw 2 0x35ddff7 23 0x137021932192f192e012b01260a1f141a0a180a164b13]⟩,⟨2,0x2b90b07,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,0x13727bc,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x3cfe31f,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,0x277e633,0x1001210111100,[.raw 2 0x1f7755f 26 0x12a01290128032614210a1f1e1a66180a140a13029815013702]⟩,⟨2,0x661aa8,0x110210000111,[.raw 2 0x35f7fd5 10 0x1340132012706012d02]⟩,⟨2,0x4a10737,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1002.length) := [(15856,0,0),(31116,0,1),(31382,0,2),(31583,0,3),(31670,0,4),(31788,0,5),(31978,0,6),(31865,0,7),(31817,0,8),(32046,0,9),(31966,0,10),(31132,0,11),(31183,0,12),(16257,1,1),(32132,1,2),(31665,1,3),(32088,1,4),(31277,1,5),(31152,1,6),(30371,1,7),(31256,1,8),(31414,1,9),(30996,1,10),(32578,1,11),(32789,1,12),(15929,2,2),(31631,2,3),(31904,2,4),(31461,2,5),(31448,2,6),(30937,2,7),(31426,2,8),(31580,2,9),(31342,2,10),(32094,2,11),(32141,2,12),(0xbc1d847,2,55),(0x1c1440e3,3,3),(31611,3,4),(31655,3,5),(31675,3,6),(31564,3,7),(31660,3,8),(31699,3,9),(31651,3,10),(31623,3,11),(31598,3,12),(0x11b896ba,3,13),(0xe86044e,3,30),(0x2a4234c,3,43),(0x38e53583,3,44),(0xd8ae84ad,3,47),(0x4727f81f,3,50),(0x53ab663f,3,54),(15824,4,4),(31406,4,5),(31308,4,6),(31585,4,7),(31409,4,8),(31272,4,9),(31416,4,10),(32126,4,11),(31991,4,12),(15914,5,5),(31829,5,6),(32127,5,7),(31831,5,8),(31707,5,9),(31882,5,10),(31209,5,11),(31134,5,12),(15839,6,6),(32553,6,7),(31818,6,8),(31534,6,9),(31852,6,10),(31228,6,11),(31153,6,12),(16118,7,7),(32216,7,8),(32505,7,9),(32447,7,10),(30309,7,11),(30330,7,12),(0x1457f766,7,57),(15911,8,8),(31746,8,9),(31867,8,10),(31226,8,11),(31249,8,12),(15630,9,9),(31732,9,10),(31468,9,11),(31263,9,12),(0x31377a40,9,35),(15929,10,10),(30992,10,11),(31045,10,12),(16310,11,11),(32789,11,12),(0x2b3b62a,11,35),(16377,12,12),(0x117273ce,13,35),(0x7d4b94,13,43),(0x1d33e49a,13,50),(0x698a5dd,13,51),(0x385cf9f,14,48),(0x7eb8cd0,14,51),(0x12793d44,14,56),(0xc2ab890,15,35),(0xdef7e14,15,51),(0x11c87cc9,15,55),(0x153587a4,16,35),(0xb52d6c1,16,47),(0x53eb274,17,17),(0x6a02254,17,48),(0xfef91ed,18,35),(0x26c53976,22,35),(0xd9656a2,24,55),(0xe2da25f,26,35),(0xbde294e,26,51),(0x1137a597,30,47),(0x1a3f9f27,30,53),(0x10f200de,31,45),(0x703d237,31,51),(0x16d17130,31,55),(0x30607965,32,47),(0x99796e6,32,50),(0xbdffbf0,32,55),(0x22c06627,33,35),(0x19dcbd3a,33,51),(0x457b5467,34,51),(0x38997797,34,57),(0xb739af,35,40),(0x30b9b58c,35,52),(0xaec69d,35,57),(0x1ee65ec3,39,50),(0xed363d6,39,55),(0x10dfcdb,40,57),(0x33a866d,43,45),(0x8a536e9,43,47),(0x21d9dbe,43,50),(0x37b6918a,44,44),(0x4e384dde,44,47),(0x5596413,44,48),(0x2f1ccbc6,44,50),(0xc3749e1,44,52),(0x23fd563e,44,55),(0x315bf507,44,57),(0x8abfe8b,45,46),(0x1c4cd150,47,50),(0x86237e0d,47,54),(0xca18389,47,55),(0x28bda375,48,50),(0x76ea899,50,54),(0x1cec1226,50,57),(0x6eff5ce,52,54),(0xb536451,53,57),(0xb746268,55,56),(0xc8a2171d,55,57),(0x5836ef8,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6a24a,![15,-36,-18,0,-12,15,18,40,15,12,21,-37,-39]),(0x291b123,![1,0,-3,0,1,-1,-4,0,-1,1,3,0,1]),(0x144cf5,![18,8,7,3,-18,-3,-22,40,-5,-34,-11,11,4])]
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
theorem conclusion : AffineWireTree.Solves t1002 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1002

namespace W113Vega13.C08.N1003
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1003.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2577e,0x1000200111100,[.raw 2 0x1fff55f 10 0x1300201350132012706]⟩,⟨2,0x2b0bd,0x1001200111100,[.raw 2 0x1f7f55f 12 0x13002090401370132012706]⟩,⟨2,42106,0x111211000011,[.raw 2 0x3575ff5 10 0x1350132012706013002]⟩,⟨2,51673,0x110201010011,[.raw 2 0x35fddf5 26 0x19637019630062b01290a213c1e3c1d3c0d02c5110139020904]⟩,⟨2,0x1d9b6,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013902]⟩,⟨2,1128,0x110201000011,[.raw 2 0x35fdff5 26 0x13702012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,36613,0x110101020001,[.raw 2 0x35ddffd 11 0x1937012b01261907013802]⟩,⟨2,17141,0x1001010110102,[.raw 2 0x1f775df 25 0xd2b072a012602ac230a1a78183c0e02c50f01370133012f06]⟩,⟨2,82517,0x1001010111102,[.raw 2 0x1f7755f 34 0x1939019632192f0d2b032601fa23321f0a1b281a5a180a1778163c1103f41b013702]⟩,⟨2,18057,0x1001210111100,[.raw 2 0x1f7755f 26 0x12a01290128032614210a1f1e1a66180a140a13029815013702]⟩,⟨2,63423,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,36350,0x1001210101100,[.raw 2 0x1f7775f 26 0x139020904019637019630062b01290a213c1e3c1d3c0d02c511]⟩,⟨2,9447,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,39111,0x110100201100,[.raw 2 0x35dff5f 26 0x12f02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,51337,0x110110201100,[.raw 2 0x35d7f5f 14 0x132012f01270601380137012e06]⟩,⟨2,49778,0x2101101111000,[.raw 2 0x375d57f 8 0x12d020b04012c02]⟩,⟨2,50262,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1003.length) := [(18920,0,0),(37905,0,1),(36598,0,2),(36758,0,3),(35147,0,4),(35855,0,5),(36896,0,6),(37421,0,7),(35898,0,8),(35204,0,9),(38089,0,10),(37298,0,11),(36402,0,12),(19283,1,1),(35999,1,2),(36725,1,3),(35920,1,4),(36316,1,5),(37325,1,6),(36096,1,7),(36341,1,8),(36351,1,9),(37626,1,10),(37677,1,11),(35513,1,12),(19041,2,2),(36694,2,3),(36609,2,4),(36430,2,5),(35592,2,6),(36695,2,7),(36425,2,8),(36133,2,9),(36589,2,10),(35104,2,11),(38500,2,12),(18349,3,3),(36733,3,4),(36701,3,5),(36694,3,6),(36699,3,7),(36672,3,8),(36703,3,9),(36685,3,10),(36690,3,11),(36710,3,12),(0xf7e64,3,35),(77305,3,43),(0xea8b9,3,54),(0x478e5,3,56),(0x1617b8,3,57),(18916,4,4),(37431,4,5),(37561,4,6),(36046,4,7),(37446,4,8),(38099,4,9),(35558,4,10),(37597,4,11),(36881,4,12),(18726,5,5),(36909,5,6),(36720,5,7),(37412,5,8),(37811,5,9),(35878,5,10),(36643,5,11),(36288,5,12),(18924,6,6),(35079,6,7),(36902,6,8),(37680,6,9),(36541,6,10),(38480,6,11),(35518,6,12),(19346,7,7),(36703,7,8),(35846,7,9),(37262,7,10),(34677,7,11),(36339,7,12),(18702,8,8),(37799,8,9),(35829,8,10),(36620,8,11),(36265,8,12),(19387,9,9),(35297,9,10),(37538,9,11),(36083,9,12),(0x8bf0f,9,29),(0x123758,9,53),(18993,10,10),(36897,10,11),(36449,10,12),(19790,11,11),(35060,11,12),(0x1a0804,11,35),(0xd5db2,11,51),(19676,12,12),(16410,13,43),(0x3d91a,13,47),(22929,14,14),(21522,14,44),(25368,14,51),(0x3904d,14,57),(0x6d460,15,47),(0xcfa31,15,51),(0x2a9ea,17,35),(7924,17,51),(0xcac10,22,35),(29754,22,51),(0x449ea,24,50),(0xc47de,26,35),(0xa2893,27,35),(0x196e2,27,51),(0x64f9d,27,55),(0x22bd7,29,35),(0x4d370,30,47),(0x3c1fc,30,53),(0x29349,30,55),(0x2e8e6,31,55),(0xff9f5,32,47),(0x5f737,32,50),(0x3f33d,32,51),(0xdbe52,32,55),(0xfc7fc,32,57),(0xce243,33,35),(0x87790,33,51),(38773,34,43),(0x21f83,35,38),(17208,35,40),(41919,35,43),(0x96d79,35,52),(15855,38,52),(13601,39,50),(32405,43,45),(76102,43,47),(37677,43,50),(4168,43,54),(0x2135c,43,55),(0xf394e,44,47),(0xd9a3d,44,50),(0x798f1,44,57),(0x3fa7a,45,45),(0xb59e9,45,46),(0x37e13,45,48),(83447,45,50),(58636,45,56),(0x14b76d,46,56),(0x181e28,47,48),(0x4d722,47,50),(0x192ede,47,54),(0x661b6,48,50),(0x55e48,50,57),(0x58e33,51,56),(0xeae45,55,56),(0x184726,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(87326,![1,-2,0,0,-1,0,2,3,0,1,0,-2,-4]),(38,![27,-16,8,0,-15,-22,-23,23,-22,-40,25,-16,17]),(1482,![30,40,-23,0,-17,-13,23,-14,-13,-13,25,40,-32]),(83355,![0,0,2,0,0,-1,1,-4,-1,-1,0,1,4]),(550,![1,-2,-24,0,-4,13,-5,37,13,6,1,-8,-40]),(261,![40,-24,-15,0,32,-2,-39,-35,-2,-2,8,-31,-14]),(1542,![14,20,22,0,-36,-8,-25,24,-8,-27,16,-40,13])]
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
theorem conclusion : AffineWireTree.Solves t1003 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1003

namespace W113Vega13.C08.N1004
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1004
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1004.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x34d274f7ae36981e,0x2000100111100,[.raw 2 0x3fdf55f 14 0x13002013801360133022302090a]⟩,⟨2,0xc828f88baa6161e,0x1001200111100,[.raw 2 0x1f7f55f 12 0x13002090401380131012706]⟩,⟨2,0x1613fe962b40e70c,0x2110011000011,[.raw 2 0x35f5ff5 14 0x138013601330223080130020904]⟩,⟨2,0xf1ab5b4cea50cee,0x110101000102,[.raw 2 0x35ddfdf 10 0x1380202040133022204]⟩,⟨2,0x2265cdd979de70e,0x110101001002,[.raw 2 0x35ddf7f 35 0x1380133012f06193602de34012b0b2664230a200a1d018c1a0196192818140e03a917]⟩,⟨2,0x1b07f9b49a08e45c,0x110201000001,[.raw 2 0x35fdffd 27 0x13802053605330530041e061d061a021906180214021102101917]⟩,⟨2,0x31144b42ff138d8,0x110201000011,[.raw 2 0x35fdff5 24 0x13702012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xb5fcc8e343c3768,0x110201001001,[.raw 2 0x35fdf7d 33 0x1380133012f061436193414230620021e081d12191c1802140211040e32013719]⟩,⟨2,0x5fed62f50705b58,0x1101021010001,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x97f6bf42abf696c,0x1001010111012,[.raw 2 0x1f77577 10 0x1330222040138020204]⟩,⟨2,0xfc461179f89a116,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913012f02]⟩,⟨2,0xa3212a8aec000ae,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,0x2d957bf48d57a50,0x1101201010001,[.raw 2 0x177ddfd 10 0x1340132012d06012702]⟩,⟨2,0x12a7eb4f3bd9704,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x18a98e8f090e010e,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,0x11320720511474d0,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x4d12ed9893e8af0,0x1001010110102,[.raw 2 0x1f775df 25 0xd2b072a012602ac230a1a78183c0e02c50f01370133012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1004.length) := [(0x87459eca29c3f7d0,1,17),(0x12999cee85a979854,3,13),(0x1d2ffac03e57a4cc,3,43),(0x1435c1f555644fc8,9,14),(0x119e254a3b366d20,9,21),(0x23ee4d8aa3731544,13,13),(0x8fd70cc5cdfc2d8,13,29),(0x39937e616b3fd38,13,43),(0x1fc1167261ebcc22,13,44),(0x14e541fcfb323438,13,51),(0x158b30356e1af770,14,14),(0x5232f9c362fd24c0,14,35),(0x8a71d6d33a002d10,15,47),(0x283378d4a3e2f58,16,47),(0x4b82a7c159e8a4d2,16,51),(0xf817c38e69a3210,17,17),(0x31949ce60cab03d8,17,55),(0xa7364a73627a708,20,29),(0x900f755f321ad38,20,30),(0x8d95d9eaab62e8,20,38),(0x23e1cd0d1718d21e,20,44),(0x25c156b7bf63e2,20,56),(0x236eabfeaab7994,21,35),(0x11b755ff555bcca,22,51),(0x24f5113007dcef70,24,24),(0x2892998378ec2f60,24,29),(0x171c2cbce5ddadcc,24,45),(0x4c468e1bc304484a,24,48),(0x4581d478a16990a,24,56),(0x133dd171981a9440,25,29),(0xb1f009e0ae83a64,25,32),(0x4d6feef0284ddab8,26,35),(0x251c01257e23ace0,26,51),(0x2fea57cae132b02c,26,56),(0x3d84c9d5fc47726,27,39),(0x15acfe0fd86f80d0,27,44),(0x5fffc43411fce4d2,27,56),(0x2b63253173573c8c,28,35),(0x2c13ef2ab2766e96,28,51),(0x50c87b7cf45a7b0,29,29),(0x3460a40af486c62,29,45),(0x5901ae7f47014b2,29,54),(0x563d6288e94a1e2,29,56),(0x5485d1bc32be2e0,30,30),(0xddf2a10e66ecef0,30,45),(0xfb7923827b07350,30,47),(0xba6209c51c52906,30,51),(0x151abbb327f3760c,30,53),(0x11c0e9866b075ed8,30,56),(0x174c4138a38a520c,31,35),(0x9cdb875108384a6,31,47),(0x48c5ec255b90c90c,32,53),(0x1c228c862e249602,32,55),(0x14c2f809392794fa,32,56),(0x14235d554e8cbeb8,33,51),(0xbc0d90a042e18d8,33,55),(0x3fda8c7d2e481f82,33,56),(0x601740f0cda80fe,34,43),(0xcc864967e086970,35,40),(0x550acaa85a611a6,35,42),(0xf926629c7533602,35,43),(0x8c23cc9522ffa4,38,44),(0x297dbbdb292d078,38,56),(0x57206653d71c65fc,39,39),(0x25c92586970f958,40,51),(0x223be29767be7a,41,51),(0x7155195a2e72d0,43,44),(0xab60cdd1d4360b2,43,45),(0x512603c75a8de1,43,51),(0x81618804bc26995,43,54),(0x17cc09023ec1384a,43,56),(0x1eb7cee1179fdd7b,44,44),(0x2c4a56fe55657f9,45,49),(0x1ba61dcbc746525e,47,54),(0x5d29f4d991bc03e,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1004 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1004

namespace W113Vega13.C08.N1006
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1006.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x255ea71eaf21472e2e,0x1000100121100,[.raw 2 0x1fdf75f 10 0x1300201370132012706]⟩,⟨2,0x526d28ca1c04ff298,0x1201011010001,[.raw 2 0x1f75dfd 8 0x13202012f020104]⟩,⟨2,0x1723c281f833413b66,0x1000200111100,[.raw 2 0x1fff55f 10 0x1300201350132012706]⟩,⟨2,0x201bf69b429a5b3498,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,0x90f5cb970ea9aad82,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,0x7dc7c3f22b9841f1e,0x1101201010001,[.raw 2 0x177ddfd 10 0x1350132013006012702]⟩,⟨2,0x21678906c6f2c90de,0x111211000011,[.raw 2 0x3575ff5 10 0x1350132012706013002]⟩,⟨2,0x3665aa5d46a159a594,0x121001010011,[.raw 2 0x377ddf5 14 0x137020132012f012d012c01270a]⟩,⟨2,0x136174f57d270a89e2,0x1101001210001,[.raw 2 0x177ddfd 10 0x131012f012e06012702]⟩,⟨2,0xfeddfa8dfe3baac6a,0x1110010000112,[.raw 2 0x15f7fd7 25 0x131012f012c060f36053505340530021e021d021804171411]⟩,⟨2,0xef6f4ac10a030fe0c,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020131012f012e06]⟩,⟨2,0x11e7d7f59772d92530,0x110110201110,[.raw 2 0x35d7f57 10 0x131012f012706012e02]⟩,⟨2,0xa293fb10b2e79c79e,0x2001101111000,[.raw 2 0x3f5d57f 10 0x12d020131012f012c06]⟩,⟨2,0x8d61fce838d5ac10,0x101101111002,[.raw 2 0x375d57f 29 0x233614351e311e2f012b0a22021f0c1e041d021b0c1810124619012c02]⟩,⟨2,0x6deda4e6bfb282398,0x110110001112,[.raw 2 0x35d7f57 14 0x13401330132012f01270a012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1006.length) := [(0x2db1e03861b4dd2e68,3,43),(0x14e2f46cd4177d7492,13,47),(0x3e5212fd42089d9f50,13,50),(0x17ff34ee41c2026ece,13,51),(0x113bf0b08148fa20aa,13,52),(0x17724628120ac73ea0,14,17),(0x3957c2933023ade7c,14,24),(0x21e825c53686dcec8,14,31),(0x6b739f240651349ec4,14,51),(0x1a86fdf79367756a52,14,52),(0xf91987930eef1ab784,16,47),(0x1d3e745b4d7c0d42f2,16,49),(0x2ebfeabf4e1e52a54e,16,50),(0x208830309a3bf98d3c,17,17),(0x104e27239533072742,17,50),(0x713e21b28fa0a763a0,17,52),(0x574dfa453590a41d48,17,54),(0x120ff72d877a12cda,18,50),(0x1f234db26e86b8568c,18,51),(0x44842ce1a322611aba,19,44),(0x3e425facf8b907e36c,19,49),(0x1ca1affcc271753a70,19,50),(0xe5b4a3ea2982e126,19,51),(0xa2f7ad7c4a442eefc,19,52),(0x61adcca1302a74c8cc,19,54),(0x778279a746a05418,20,44),(0x1f679b66cb79a3ef1c,21,52),(0x23d3698658dbc93c02,22,44),(0x4b24279b6e5dad555e,22,51),(0x34fca42e05eea9cbf6,23,54),(0x127da822063dcc31b4,24,25),(0x5be487da16f2a48f4,24,27),(0x3085129a82a9e36ec,24,30),(0x40046f1b2222632460,24,44),(0x40830f250e12c9bb94,24,45),(0x78bf230d9f3a155c42,24,53),(0x190fa93a08cad3d7ac,24,54),(0x5dfbd53e7fc39af58,25,25),(0x13e6d8b0566368c28,25,26),(0x1a23be9cd457ff8358,25,49),(0x3e87cbf4861aa5150a,25,52),(0x86146fa001c95d5668,25,54),(0x3954df7c914fdeff06,26,44),(0x2401748a544346bfd4,27,53),(0x246d6f70a05844eb10,27,54),(0x299c914d0264bb5688,28,51),(0x2b6dc439f0925e3344,29,29),(0x5ee690d8a606e5ef56,29,54),(0x115ac2455a23c047b6,29,55),(0x3339b00e2bc2ecd70e,30,51),(0x8053edf5c3a4a0e590,30,53),(0x3085129a82a9e36ec,31,31),(0x1a2351851ba07045ac,31,47),(0xa645c32c6b46e9b96,31,54),(0x50c581ea893ed4a19e,32,47),(0x26ed40efb90dea0ba4,32,50),(0xcbb5978651b7babc8,32,52),(0xcfbd3f21db02fd374,33,51),(0x1602c89ce41379dcc0,33,52),(0x734c952587458d0594,35,49),(0x10ebe40b61739d90d4,38,54),(0x44305d3c5bfb53e93,42,44),(0xfe96cd88dda8532,43,43),(0x5279f79dcc0949287,43,44),(0x67ab8b108eaa0cb79,43,45),(0x1d5ce6e6f1f17a9808,43,47),(0x1bc400cd094b7628af,43,50),(0xbc38985c4bdce047c,43,53),(0xd35f087eb14f3754,43,55),(0xb4f3c7102fec9984e,44,48),(0x8c172f23252d85fcc1,46,52),(0xbf54cb06fcfc1b744f,48,48),(0xe31c402a618fee4c23,48,50),(0x23bd15c759ae9dae0c,49,49),(0x10fb5996a5f8d22d0b,50,55),(0x25a25e02bc089d6b8c,51,55),(0x3b84185359520e8d2e,53,55)]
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
theorem conclusion : AffineWireTree.Solves t1006 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1006

namespace W113Vega13.C08.N1007
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1007
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1007.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4923022234eb6a16,0x1000210101100,[.raw 2 0x1ff775f 26 0x13702012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x318ae679bbdfbc8e,0x1000200111100,[.raw 2 0x1fff55f 10 0x1300201350132012706]⟩,⟨2,0x2473d2f6f251672,0x1000210101110,[.raw 2 0x1ff7757 13 0x1370201041935012b01261907]⟩,⟨2,0xb179018bcb97d08,0x2001101111000,[.raw 2 0x3f5d57f 10 0x12d020131012f012c06]⟩,⟨2,0x8ac47360551f95a,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020131012f012e06]⟩,⟨2,0x213b0a38a84c666c,0x1001011210001,[.raw 2 0x1f75dfd 28 0x4b377d364b32322c062b052a032808266e190a1503a915012f020104]⟩,⟨2,0x1bcc55a1d3858b9a,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,0x28c807fcb9414876,0x1201011010011,[.raw 2 0x1f75df5 6 0x13102012f02]⟩,⟨2,0x424fc3aa4fafc918,0x111201010001,[.raw 2 0x357ddfd 13 0x1935012b012619070137020104]⟩,⟨2,0x1c591ffdcd0eafae,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013702]⟩,⟨2,0x4d78ba34bdb41e6,0x1010010000112,[.raw 2 0x1df7fd7 29 0x12c02233614351e311e2f012b0a22021f0c1e041d021b0c1810124619]⟩,⟨2,0xa439cbaeed64ca2,0x1110010000102,[.raw 2 0x15f7fdf 29 0x132012f012c060f360535053305300a27021f021d021804130a011415]⟩,⟨2,0x5c8b06cd6f91a16,0x101101111002,[.raw 2 0x375d57f 29 0x233614351e311e2f012b0a22021f0c1e041d021b0c1810124619012c02]⟩,⟨2,0xc5f97e269999308,0x121101111000,[.raw 2 0x375d57f 19 0x5360a2f052d021e021d0218040d0a0f012c02]⟩,⟨2,0x1133b42f8ffcec28,0x210100101100,[.raw 2 0x3ddf75f 6 0x12f02013102]⟩,⟨2,0x21fb9160575e810c,0x2010010000111,[.raw 2 0x3df7fd5 10 0x12c020131012f012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1007.length) := [(0x5226882fa25d9c74,1,17),(0x353b9e740f60ec70,1,19),(0x7d2699dd4bd2191c,1,29),(0x47030b5e883e9f7e,3,43),(0x93a7e2fd2bc27d8c,9,25),(0x2afbcef820bcf818,11,43),(0x70b322cae5d9ea4e,13,50),(0x58903f1935ccb016,13,51),(0x1b7904dcb38850d28,13,52),(0xac78d8888772f00c,13,54),(0xadae09978c4df0e2,13,55),(0x1f895c0d72007480,14,14),(0x17fcfccf7434e308,14,24),(0xf7233643e50344,14,25),(0x102b6d894134707c,14,27),(0x2dc2b834757b455c,14,29),(0x9aff471438b5f9c,14,32),(0x4535b24fbb34d540,14,44),(0x1ed76fcf26f3fbb4,14,51),(0x873170a815fcfaf8,14,54),(0x5464b24efb9b88ee,15,50),(0x23be028abdf577d4,15,51),(0x162c0ccdc49e85c08,16,35),(0xc32611c045bd5e9c,16,47),(0x99baae4f5905f8d8,16,51),(0x310f57793ea3e2e8,17,17),(0x1aba432c36e05b76,17,49),(0x86b71f2d450f3ca8,18,35),(0x69c9bea7d57d5c3e,18,51),(0x352ca289cbbd27ee,20,50),(0x5b0d3994796a5036,21,54),(0x6fd5bfa9c88ae52c,22,44),(0x1bac2746204bf494,24,25),(0xc109d9886cbaf34e,24,53),(0x4d714bbef25bf1ce,24,55),(0x34e020ff1ab21a3e,25,49),(0x1f23bbf50129e042,25,54),(0x1dbdaaffc9f03ad0,26,50),(0x233148b727180d64,26,51),(0x68fd7b3b014b1d38,26,54),(0xdfdfd6521fc5444,27,27),(0x863e3dfe45ba4b54,27,54),(0x1e9e069879b53c1c,29,29),(0x188746033ca9f9096,29,52),(0x298641156d6ff6c10,29,54),(0x6e6284d0ccf0be8a,30,47),(0x266e2f1132f5bdea,30,51),(0xdce9f4fc3afe5c70,30,53),(0x6ddb7d9c4785393c,30,55),(0x56ffacd2537c2314,31,35),(0x2b7fd66929be118a,31,51),(0x763de69a28eb532c,32,52),(0x7e07977ab645f6c,32,53),(0x1680298c5207929a,32,54),(0x356630e247e8120,32,55),(0x8ee545744080640,35,43),(0x2da08cb9c245381,38,50),(0x8ce163654fd0167,38,52),(0x1aa4849d516a6f07,38,54),(0x3ff3ff135a975e0,38,55),(0xaea80aa7826557,40,51),(0x233e5e3fa3629ca,43,44),(0x1887abbc9f51f174,43,46),(0x1fc6318b6610c1eb,43,47),(0xfe4a103b9bd3df2,43,50),(0x15392ce8bf740a27,43,53),(0x4b19c85ede43f20,43,54),(0x28147f0122c576df,43,55),(0xd19bfe33dea720f,44,44),(0x29f41e974c17f6a4,45,49),(0xc3a80c444043f006,47,47),(0x1912269fa11cb676b,47,55),(0xe134ee83d0835c1c,48,48),(0x1822ed304db33b025,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1007 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1007

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve1007 : AffineWireTree.Solves t1007 goal := N1007.conclusion
theorem solve1006 : AffineWireTree.Solves t1006 goal := N1006.conclusion
theorem solve1005 : AffineWireTree.Solves t1005 goal := AffineWireTree.combine t1005 l1005 goal solve1006 solve1007
theorem solve1004 : AffineWireTree.Solves t1004 goal := N1004.conclusion
theorem solve1003 : AffineWireTree.Solves t1003 goal := N1003.conclusion
theorem solve1002 : AffineWireTree.Solves t1002 goal := N1002.conclusion
theorem solve1001 : AffineWireTree.Solves t1001 goal := AffineWireTree.combine t1001 l1001 goal solve1002 solve1003
theorem solve1000 : AffineWireTree.Solves t1000 goal := AffineWireTree.combine t1000 l1000 goal solve1001 solve1004
theorem solve999 : AffineWireTree.Solves t999 goal := N999.conclusion
theorem solve998 : AffineWireTree.Solves t998 goal := N998.conclusion
theorem solve997 : AffineWireTree.Solves t997 goal := N997.conclusion
theorem solve996 : AffineWireTree.Solves t996 goal := AffineWireTree.combine t996 l996 goal solve997 solve998
theorem solve995 : AffineWireTree.Solves t995 goal := AffineWireTree.combine t995 l995 goal solve996 solve999
theorem solve994 : AffineWireTree.Solves t994 goal := N994.conclusion
theorem solve993 : AffineWireTree.Solves t993 goal := N993.conclusion
theorem solve992 : AffineWireTree.Solves t992 goal := AffineWireTree.combine t992 l992 goal solve993 solve994
theorem solve991 : AffineWireTree.Solves t991 goal := AffineWireTree.combine t991 l991 goal solve992 solve995
theorem solve990 : AffineWireTree.Solves t990 goal := AffineWireTree.combine t990 l990 goal solve991 solve1000
theorem solve989 : AffineWireTree.Solves t989 goal := AffineWireTree.combine t989 l989 goal solve990 solve1005
theorem solve988 : AffineWireTree.Solves t988 goal := N988.conclusion
theorem solve987 : AffineWireTree.Solves t987 goal := N987.conclusion
theorem solve986 : AffineWireTree.Solves t986 goal := AffineWireTree.combine t986 l986 goal solve987 solve988
theorem solve985 : AffineWireTree.Solves t985 goal := N985.conclusion
theorem solve984 : AffineWireTree.Solves t984 goal := AffineWireTree.combine t984 l984 goal solve985 solve986
theorem solve983 : AffineWireTree.Solves t983 goal := N983.conclusion
theorem solve982 : AffineWireTree.Solves t982 goal := N982.conclusion
theorem solve981 : AffineWireTree.Solves t981 goal := AffineWireTree.combine t981 l981 goal solve982 solve983
theorem solve980 : AffineWireTree.Solves t980 goal := N980.conclusion
theorem solve979 : AffineWireTree.Solves t979 goal := N979.conclusion
theorem solve978 : AffineWireTree.Solves t978 goal := AffineWireTree.combine t978 l978 goal solve979 solve980
theorem solve977 : AffineWireTree.Solves t977 goal := AffineWireTree.combine t977 l977 goal solve978 solve981
theorem solve976 : AffineWireTree.Solves t976 goal := N976.conclusion
theorem solve975 : AffineWireTree.Solves t975 goal := AffineWireTree.combine t975 l975 goal solve976 solve977
theorem solve974 : AffineWireTree.Solves t974 goal := N974.conclusion
theorem solve973 : AffineWireTree.Solves t973 goal := AffineWireTree.combine t973 l973 goal solve974 solve975
theorem solve972 : AffineWireTree.Solves t972 goal := AffineWireTree.combine t972 l972 goal solve973 solve984
theorem solve971 : AffineWireTree.Solves t971 goal := AffineWireTree.combine t971 l971 goal solve972 solve989
theorem solve970 : AffineWireTree.Solves t970 goal := N970.conclusion
theorem solve969 : AffineWireTree.Solves t969 goal := N969.conclusion
theorem solve968 : AffineWireTree.Solves t968 goal := N968.conclusion
theorem solve967 : AffineWireTree.Solves t967 goal := N967.conclusion
theorem solve966 : AffineWireTree.Solves t966 goal := N966.conclusion
theorem solve965 : AffineWireTree.Solves t965 goal := AffineWireTree.combine t965 l965 goal solve966 solve967
theorem solve964 : AffineWireTree.Solves t964 goal := N964.conclusion
theorem solve963 : AffineWireTree.Solves t963 goal := AffineWireTree.combine t963 l963 goal solve964 solve965
theorem solve962 : AffineWireTree.Solves t962 goal := AffineWireTree.combine t962 l962 goal solve963 solve968
theorem solve961 : AffineWireTree.Solves t961 goal := AffineWireTree.combine t961 l961 goal solve962 solve969
theorem solve960 : AffineWireTree.Solves t960 goal := AffineWireTree.combine t960 l960 goal solve961 solve970
theorem solve959 : AffineWireTree.Solves t959 goal := N959.conclusion
theorem solve958 : AffineWireTree.Solves t958 goal := N958.conclusion
theorem solve957 : AffineWireTree.Solves t957 goal := N957.conclusion
theorem solve956 : AffineWireTree.Solves t956 goal := AffineWireTree.combine t956 l956 goal solve957 solve958
theorem solve955 : AffineWireTree.Solves t955 goal := N955.conclusion
theorem solve954 : AffineWireTree.Solves t954 goal := AffineWireTree.combine t954 l954 goal solve955 solve956
theorem solve953 : AffineWireTree.Solves t953 goal := N953.conclusion
theorem solve952 : AffineWireTree.Solves t952 goal := AffineWireTree.combine t952 l952 goal solve953 solve954
theorem solve951 : AffineWireTree.Solves t951 goal := AffineWireTree.combine t951 l951 goal solve952 solve959
theorem solve950 : AffineWireTree.Solves t950 goal := N950.conclusion
theorem solve949 : AffineWireTree.Solves t949 goal := N949.conclusion
theorem solve948 : AffineWireTree.Solves t948 goal := AffineWireTree.combine t948 l948 goal solve949 solve950
theorem solve947 : AffineWireTree.Solves t947 goal := N947.conclusion
theorem solve946 : AffineWireTree.Solves t946 goal := AffineWireTree.combine t946 l946 goal solve947 solve948
theorem solve945 : AffineWireTree.Solves t945 goal := N945.conclusion
theorem solve944 : AffineWireTree.Solves t944 goal := N944.conclusion
theorem solve943 : AffineWireTree.Solves t943 goal := AffineWireTree.combine t943 l943 goal solve944 solve945
theorem solve942 : AffineWireTree.Solves t942 goal := N942.conclusion
theorem solve941 : AffineWireTree.Solves t941 goal := N941.conclusion
theorem solve940 : AffineWireTree.Solves t940 goal := N940.conclusion
theorem solve939 : AffineWireTree.Solves t939 goal := AffineWireTree.combine t939 l939 goal solve940 solve941
theorem solve938 : AffineWireTree.Solves t938 goal := AffineWireTree.combine t938 l938 goal solve939 solve942
theorem solve937 : AffineWireTree.Solves t937 goal := AffineWireTree.combine t937 l937 goal solve938 solve943
theorem solve936 : AffineWireTree.Solves t936 goal := AffineWireTree.combine t936 l936 goal solve937 solve946
theorem solve935 : AffineWireTree.Solves t935 goal := AffineWireTree.combine t935 l935 goal solve936 solve951
theorem solve934 : AffineWireTree.Solves t934 goal := N934.conclusion
theorem solve933 : AffineWireTree.Solves t933 goal := AffineWireTree.combine t933 l933 goal solve934 solve935
theorem solve932 : AffineWireTree.Solves t932 goal := N932.conclusion
theorem solve931 : AffineWireTree.Solves t931 goal := N931.conclusion
theorem solve930 : AffineWireTree.Solves t930 goal := N930.conclusion
theorem solve929 : AffineWireTree.Solves t929 goal := AffineWireTree.combine t929 l929 goal solve930 solve931
theorem solve928 : AffineWireTree.Solves t928 goal := N928.conclusion
theorem solve927 : AffineWireTree.Solves t927 goal := AffineWireTree.combine t927 l927 goal solve928 solve929
theorem solve926 : AffineWireTree.Solves t926 goal := AffineWireTree.combine t926 l926 goal solve927 solve932
theorem solve925 : AffineWireTree.Solves t925 goal := N925.conclusion
theorem solve924 : AffineWireTree.Solves t924 goal := AffineWireTree.combine t924 l924 goal solve925 solve926
theorem solve923 : AffineWireTree.Solves t923 goal := N923.conclusion
theorem solve922 : AffineWireTree.Solves t922 goal := AffineWireTree.combine t922 l922 goal solve923 solve924
theorem solve921 : AffineWireTree.Solves t921 goal := N921.conclusion
theorem solve920 : AffineWireTree.Solves t920 goal := AffineWireTree.combine t920 l920 goal solve921 solve922
theorem solve919 : AffineWireTree.Solves t919 goal := N919.conclusion
theorem solve918 : AffineWireTree.Solves t918 goal := AffineWireTree.combine t918 l918 goal solve919 solve920
theorem solve917 : AffineWireTree.Solves t917 goal := AffineWireTree.combine t917 l917 goal solve918 solve933
theorem solve916 : AffineWireTree.Solves t916 goal := AffineWireTree.combine t916 l916 goal solve917 solve960
theorem solve915 : AffineWireTree.Solves t915 goal := AffineWireTree.combine t915 l915 goal solve916 solve971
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
    have v911 : Valid t911 x := by
      refine push_valid 38 t643 ⟨negLinear l643, true⟩ x v643 ?_
      change 0 < evalLinear (negLinear l643) x
      rw [evalLinear_neg, e643]
      exact neg_pos.mpr (hneg 4819 (by decide))
    have e911 : evalLinear l911 x = signedMass w 4412 := eval_mask w 4412 l911 (by decide +kernel)
    have v912 : Valid t912 x := by
      refine push_valid 38 t911 ⟨l911, false⟩ x v911 ?_
      change 0 ≤ evalLinear l911 x
      rw [e911]
      exact hpos 4412 (by decide)
    have e912 : evalLinear l912 x = signedMass w 6867 := eval_mask w 6867 l912 (by decide +kernel)
    have v913 : Valid t913 x := by
      refine push_valid 38 t912 ⟨l912, false⟩ x v912 ?_
      change 0 ≤ evalLinear l912 x
      rw [e912]
      exact hpos 6867 (by decide)
    have e913 : evalLinear l913 x = signedMass w 6865 := eval_mask w 6865 l913 (by decide +kernel)
    have v914 : Valid t914 x := by
      refine push_valid 38 t913 ⟨l913, false⟩ x v913 ?_
      change 0 ≤ evalLinear l913 x
      rw [e913]
      exact hpos 6865 (by decide)
    have e914 : evalLinear l914 x = signedMass w 4827 := eval_mask w 4827 l914 (by decide +kernel)
    have v915 : Valid t915 x := by
      refine push_valid 38 t914 ⟨l914, false⟩ x v914 ?_
      change 0 ≤ evalLinear l914 x
      rw [e914]
      exact hpos 4827 (by decide)
    exact solve915 x (fun j => hw.nonneg _) (weights_mass w hw) v915
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
