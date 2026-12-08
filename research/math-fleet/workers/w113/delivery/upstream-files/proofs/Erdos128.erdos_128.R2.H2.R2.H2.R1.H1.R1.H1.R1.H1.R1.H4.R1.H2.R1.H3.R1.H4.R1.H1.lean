import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
def t5985 := AffineClosure.negative t3089 l3089
def l5985 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5986 := AffineClosure.positive t5985 l5985
def l5986 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t6680 := AffineClosure.negative t5986 l5986
def l6680 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t6962 := AffineClosure.negative t6680 l6680
def l6962 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t6963 := AffineClosure.positive t6962 l6962
def l6963 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t6964 := AffineClosure.positive t6963 l6963
def l6964 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t6965 := AffineClosure.positive t6964 l6964
def l6965 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t6966 := AffineClosure.positive t6965 l6965
def l6966 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t6967 := AffineClosure.positive t6966 l6966
def l6967 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t6968 := AffineClosure.positive t6967 l6967
def t6969 := AffineClosure.negative t6967 l6967
def l6969 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t6970 := AffineClosure.positive t6969 l6969
def t6971 := AffineClosure.negative t6969 l6969
def t6972 := AffineClosure.negative t6966 l6966
def l6972 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t6973 := AffineClosure.positive t6972 l6972
def t6974 := AffineClosure.negative t6972 l6972
def t6975 := AffineClosure.negative t6965 l6965
def l6975 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t6976 := AffineClosure.positive t6975 l6975
def l6976 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t6977 := AffineClosure.positive t6976 l6976
def l6977 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t6978 := AffineClosure.positive t6977 l6977
def t6979 := AffineClosure.negative t6977 l6977
def l6979 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6980 := AffineClosure.positive t6979 l6979
def t6981 := AffineClosure.negative t6979 l6979
def t6982 := AffineClosure.negative t6976 l6976
def t6983 := AffineClosure.negative t6975 l6975
def l6983 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t6984 := AffineClosure.positive t6983 l6983
def l6984 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6985 := AffineClosure.positive t6984 l6984
def l6985 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t6986 := AffineClosure.positive t6985 l6985
def t6987 := AffineClosure.negative t6985 l6985
def t6988 := AffineClosure.negative t6984 l6984
def t6989 := AffineClosure.negative t6983 l6983
def l6989 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t6990 := AffineClosure.positive t6989 l6989
def t6991 := AffineClosure.negative t6989 l6989
def t6992 := AffineClosure.negative t6964 l6964
def l6992 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t6993 := AffineClosure.positive t6992 l6992
def l6993 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t6994 := AffineClosure.positive t6993 l6993
def t6995 := AffineClosure.negative t6993 l6993
def l6995 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t6996 := AffineClosure.positive t6995 l6995
def t6997 := AffineClosure.negative t6995 l6995
def l6997 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t6998 := AffineClosure.positive t6997 l6997
def t6999 := AffineClosure.negative t6997 l6997
def l6999 : Linear 13 := ![-1,-1,1,1,-1,1,1,1,-1,1,-1,-1,1]
def t7000 := AffineClosure.positive t6999 l6999
def l7000 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t7001 := AffineClosure.positive t7000 l7000
def l7001 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t7002 := AffineClosure.positive t7001 l7001
def t7003 := AffineClosure.negative t7001 l7001
def t7004 := AffineClosure.negative t7000 l7000
def l7004 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t7005 := AffineClosure.positive t7004 l7004
def l7005 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7006 := AffineClosure.positive t7005 l7005
def t7007 := AffineClosure.negative t7005 l7005
def t7008 := AffineClosure.negative t7004 l7004
def t7009 := AffineClosure.negative t6999 l6999
def t7010 := AffineClosure.negative t6992 l6992
def l7010 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,-1]
def t7011 := AffineClosure.positive t7010 l7010
def l7011 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t7012 := AffineClosure.positive t7011 l7011
def l7012 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t7013 := AffineClosure.positive t7012 l7012
def t7014 := AffineClosure.negative t7012 l7012
def t7015 := AffineClosure.negative t7011 l7011
def l7015 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t7016 := AffineClosure.positive t7015 l7015
def l7016 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t7017 := AffineClosure.positive t7016 l7016
def t7018 := AffineClosure.negative t7016 l7016
def l7018 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t7019 := AffineClosure.positive t7018 l7018
def l7019 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t7020 := AffineClosure.positive t7019 l7019
def l7020 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t7021 := AffineClosure.positive t7020 l7020
def t7022 := AffineClosure.negative t7020 l7020
def l7022 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t7023 := AffineClosure.positive t7022 l7022
def t7024 := AffineClosure.negative t7022 l7022
def l7024 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t7025 := AffineClosure.positive t7024 l7024
def t7026 := AffineClosure.negative t7024 l7024
def t7027 := AffineClosure.negative t7019 l7019
def t7028 := AffineClosure.negative t7018 l7018
def l7028 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t7029 := AffineClosure.positive t7028 l7028
def l7029 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t7030 := AffineClosure.positive t7029 l7029
def l7030 : Linear 13 := ![-1,-1,1,1,-1,1,1,1,-1,1,-1,-1,-1]
def t7031 := AffineClosure.positive t7030 l7030
def l7031 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t7032 := AffineClosure.positive t7031 l7031
def l7032 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t7033 := AffineClosure.positive t7032 l7032
def t7034 := AffineClosure.negative t7032 l7032
def t7035 := AffineClosure.negative t7031 l7031
def t7036 := AffineClosure.negative t7030 l7030
def l7036 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t7037 := AffineClosure.positive t7036 l7036
def t7038 := AffineClosure.negative t7036 l7036
def t7039 := AffineClosure.negative t7029 l7029
def t7040 := AffineClosure.negative t7028 l7028
def t7041 := AffineClosure.negative t7015 l7015
def t7042 := AffineClosure.negative t7010 l7010
def l7042 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t7043 := AffineClosure.positive t7042 l7042
def l7043 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,1]
def t7044 := AffineClosure.positive t7043 l7043
def l7044 : Linear 13 := ![-1,-1,1,-1,-1,1,1,1,-1,1,-1,-1,1]
def t7045 := AffineClosure.positive t7044 l7044
def l7045 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t7046 := AffineClosure.positive t7045 l7045
def t7047 := AffineClosure.negative t7045 l7045
def l7047 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t7048 := AffineClosure.positive t7047 l7047
def l7048 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t7049 := AffineClosure.positive t7048 l7048
def t7050 := AffineClosure.negative t7048 l7048
def l7050 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,1,-1,1]
def t7051 := AffineClosure.positive t7050 l7050
def t7052 := AffineClosure.negative t7050 l7050
def t7053 := AffineClosure.negative t7047 l7047
def t7054 := AffineClosure.negative t7044 l7044
def l7054 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t7055 := AffineClosure.positive t7054 l7054
def t7056 := AffineClosure.negative t7054 l7054
def t7057 := AffineClosure.negative t7043 l7043
def t7058 := AffineClosure.negative t7042 l7042
end W113Vega13.C00

namespace W113Vega13.C00.N6968
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6968
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6968.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x82b11d3e14c1b29c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4e42260fc0d89fec,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x161d09c5d10e9646,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0xc070a8443aaf0df4,0x110101010002,[.raw 2 0x35dddff 10 0x1310201360134012c06]⟩,⟨2,0x11972a28f7ddb268,0x1001010101112,[.raw 2 0x1f77757 10 0x1360134012c06013102]⟩,⟨2,0x242fc77ba25b11a,0x100101211000,[.raw 2 0x37ddd7f 21 0x133020536052f052d0a22021d02160215040e0f11]⟩,⟨2,0x218b2c7843443d8a,0x111021000011,[.raw 2 0x357dff5 12 0x12c02012f012e012b020c08]⟩,⟨2,0xdd95b9dfd8d2506,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x21509ed157767256,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x390c79ae55c58330,0x100101011002,[.raw 2 0x37ddd7f 21 0x135020536052f052d0a22021d02160215040e0f11]⟩,⟨2,0x26e3089a18b42a8e,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0xd9e4199454b4fe4,0x1011010200111,[.raw 2 0x1d77fd5 21 0x536052f052d0a22021d02160215040e0f11013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6968.length) := [(0x89fc4344e4d4bdac,2,25),(0x11efdf294959ced4,3,13),(0x7bd84d8109670828,3,45),(0x6d1b907f2554d16c,9,13),(0x2dc5a9ddbb3b35cc,10,39),(0x20052fd4fb9fb795c,12,13),(0x68c05d9c864c00,13,22),(0xba72d22f3518425a,13,45),(0x5caa8b30a5062ea4,13,50),(0x29956e12133b8dc42,13,53),(0x435e860fda675270,13,54),(0x5e6c44bd61055af4,14,14),(0x67d92147e4b2e88,14,19),(0x5512af539a40a5c4,14,29),(0xd07ab7ada7922608,14,35),(0x8903b2dc9df3e26,14,39),(0x968c837b24e59264,15,54),(0x28cbcd283c82a70,16,29),(0x1f5be3a88cae54,17,53),(0xfa7ee5392704a0,19,29),(0x3880e44a8363fe0,19,43),(0x777238b10812af6c,19,50),(0x4bdb72fae4e2470c,20,24),(0x328b7a51c69f692e,22,46),(0xed0860bfa19aee5a,22,50),(0x63d75c31b3493bcc,24,36),(0xd77c66f3f887512,24,39),(0x9c650f969fa0ee9c,24,45),(0x4481f55fe21e52fa,24,47),(0x5433fb964811bd2e,24,51),(0x10f9502574e600124,24,53),(0xf82258f3f9d2940,25,29),(0x54cfaace3a55b054,25,32),(0xceab57b6fd4455a8,25,43),(0x6daaab00fa8dff9a,25,46),(0x1a5f26cc3fef37e6,25,50),(0x1b2746713149b5990,26,35),(0x69e9e9a05b00fac6,26,46),(0x49d5ded511189b08,26,53),(0x5f8803cdcfe5db56,26,54),(0x3ed9ad13a92de88,27,54),(0x36d091d3eb75db2e,28,46),(0x61751b96abb204a,29,38),(0x514dec6693588de,29,39),(0x44eef0fe70dd734,29,41),(0x3352bf051217260,29,42),(0xaf79e56c06c7fde,29,46),(0xb98b8048e0b13b38,29,49),(0x116b270fa66f14622,29,51),(0x8c3f109ba0de49c4,29,54),(0x31606f7e15f7d172c,32,34),(0x261beeefaa430a84,32,39),(0xd60e94a16d2356c,32,42),(0x2f98d4e662577372,32,45),(0xc157968616c835c4,32,52),(0x13af706ddafd147c0,32,53),(0x9bc8f718b8aa5514,32,54),(0x1974aebbf26aadc0a,33,53),(0x213fe3ccd231bf80,33,54),(0x17598c0d4394b4208,35,46),(0x804028861950d6be,35,50),(0x389826222d8444dd4,35,52),(0x12488ba8b045253b2,36,49),(0x3c23f476507d134,38,45),(0x1784d26da6d55f25,38,53),(0xd8f84e18a1520e2,38,54),(0x2b079461d964dc67,39,46),(0x27366993f10283f1,39,50),(0x1644022ac5b6e07b,41,46),(0x99b81d14ca791b4,41,54),(0x7d586192a490542,42,54),(0x1dd57425b19efe5b,43,45),(0x2a372e9f5e3e94cd4,43,53),(0x11b9007ab5dba0b00,43,54),(0x3bccf46408451c8,45,48),(0x3e22d877d01921477,47,49),(0x7af7436391c36f63,48,48),(0xb9784d6214da737f,50,50)]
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
theorem conclusion : AffineWireTree.Solves t6968 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6968

namespace W113Vega13.C00.N6970
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6970
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6970.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xd9283b9c09efc8f10e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1037ca2cea7247c58e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xeb1cbdd929a2ded6ca,0x110101010002,[.raw 2 0x35dddff 8 0x131020134020104]⟩,⟨2,0x1af0c63dc2107aede2,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x20c127dc746850e5fc,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x130c784349c4885886,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xca902679f14c9e744,0x111001020011,[.raw 2 0x357dff5 12 0x13702012f012e012b020c08]⟩,⟨2,0x65bffb951715a48b6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xa3eb1a6d684c13ec84,0x121001010011,[.raw 2 0x377ddf5 8 0x13702012f020c04]⟩,⟨2,0x19b9b82e5ea6db617c,0x1121001010011,[.raw 2 0x177ddf5 8 0x137020c04012f02]⟩,⟨2,0x6e782d79e507dcc38a,0x1001010101102,[.raw 2 0x1f7775f 8 0x134020131020104]⟩,⟨2,0x139f90979e1b58f77a,0x1000110121100,[.raw 2 0x1fd775f 12 0x12f012e012b020c08013702]⟩,⟨2,0x4cb2767b6863cbea1e,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0xb0d32fcf47f10a494,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x2d3dc131db12750e68,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6970.length) := [(0x23e2b9e2eaee4f9332,1,38),(0x2917d3b6d868f5d12c,2,25),(0x6d17f540cd95d6c388,2,39),(0x4392445cb3e394530,2,42),(0x2ba280c3c57ba6e6768,12,14),(0x33a9650652bab5714d4,12,16),(0xeafde20f6831cbec6e,13,46),(0x1f978c2c70a1b47d7ae,13,53),(0x3ea1ba2c4103c08b8,14,14),(0x1ab0b948c023c65e84,14,26),(0x52bbef7061f6c236cc,14,46),(0x79e7226e5d5af01276,14,50),(0x148f6c9496f6740b850,15,53),(0xf7919ab3756b111f6c,16,36),(0x1a539106023c49e06,16,50),(0x15638fdf67734c442f0,18,46),(0x3679a459df4a556b8,19,24),(0x61e449c9c3105f82c8,19,32),(0x578d9e15b2c3489946,19,43),(0x8fb0d5b117e495ce4,20,39),(0xe0844de4b5552a1244,20,53),(0x7072e544f07a76f246,21,52),(0x36e01cc452b18857ba,21,53),(0x7f7897009dbbd266c,22,39),(0x13f08119e20e123114,22,50),(0x16dca664220ed1f438,22,53),(0x7bd794c672c5d16c6c,24,25),(0x1fccfa971f7dc81f48,24,45),(0x392587a38caf37f9c2,24,48),(0xa7d374e9f1573cc6ca,24,51),(0x2211b24c24f1d4f13c,24,53),(0x52e37c2198fb02e28,24,55),(0x4f2e6cf15260ec5ae8,25,33),(0x1794d7936afaf76f01c,25,43),(0x57d9663843adb661838,26,35),(0x100283df03b5ceb0cbe,26,46),(0x142d9043df53c427288,26,52),(0x123e761bba965a63d98,26,53),(0xb789f11cb267b33df0,29,29),(0x60855e084f24974496,29,43),(0x14fec15237420c0ada0,29,46),(0x22cde693957cbf9aba,29,51),(0x4c7d494a31078479e4,32,34),(0x8ec1f1eb04898f2648,32,36),(0xe7702d3605e2f16c6,32,39),(0x7c5ff895e0cae8928,32,42),(0x256a5031698fd1a312,32,43),(0x356374a5e7bf47d5ba,32,51),(0x17d430865bee4809616,32,52),(0x270fb302d4ecae97ed0,32,53),(0x10d342e6a7d6ec22164,33,34),(0x3c83e797ca19597d10,33,35),(0x1194bdc4e2ac1c73f2c,33,36),(0x11c15ea81ee1a9b57e,33,39),(0x2b513665485bd1c8a,33,42),(0x26d6509d15aa29ff86,33,50),(0x12cd0ff2a89fcf156a4,33,52),(0x11f0e3dd256bc195c3e,33,53),(0x4a9b871ba9ec1eb54e,35,39),(0x2398062ca73826b2ca2,36,47),(0x140025845f3ae6bc5be,36,49),(0x5a7dd0d6b42d323d2,38,48),(0x25d5aeda5fabaac7e9,39,46),(0x158d8dd6839c404198,39,47),(0xc5a9c1c955d838dc8,39,50),(0x14bdc66c4cb37603b3,39,55),(0x1e9bcf1e844ab803e6,42,47),(0x1d847591747d79f84d5,43,43),(0x3317fc3d5ca9b73d5d,43,55),(0x3d65546e95abd3d0eb5,44,46),(0x49740635aa61913070,45,48),(0x83c0cc8678e4cd894,46,46),(0x19bc439207fd29f28e4,47,47),(0xd125f5732d28593827,47,51),(0x3beed5c918cc91c3fb,48,48),(0x6bfeb6e26b7710de2a,48,54),(0x18eb264b6feaabfabd3,50,50)]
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
theorem conclusion : AffineWireTree.Solves t6970 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6970

namespace W113Vega13.C00.N6971
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6971
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6971.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5b16df088877e7fa,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x37f8090bb242b28c,0x110101010002,[.raw 2 0x35dddff 8 0x131020134020104]⟩,⟨2,0x151d3cd77fe5c20a,0x1001010101112,[.raw 2 0x1f77757 8 0x134020104013102]⟩,⟨2,0x343eaa45357bb96a,0x110201010011,[.raw 2 0x35fddf5 10 0x1310201040137020904]⟩,⟨2,0x1e1814fcaf9e6276,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x318b45c43734e0ec,0x1001010101102,[.raw 2 0x1f7775f 8 0x134020131020104]⟩,⟨2,0xdc9891e75b1a4a6,0x111021010011,[.raw 2 0x357ddf5 19 0x532052c0220021d02190218020d0a0f013702]⟩,⟨2,0x25b408ae7dfe5b6,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x1dc1f9d0e83b34c6,0x1000120101100,[.raw 2 0x1fdf75f 19 0x137020532052c0220021d02190218020d0a0f]⟩,⟨2,0x46ea58bb0069588,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x107c0ddc8be59960,0x111021000011,[.raw 2 0x357dff5 8 0x12c020137020404]⟩,⟨2,0x2dfa87bc702def6,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x7218a39c96e4fd2,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0xed982c5d09a67c,0x1001021010011,[.raw 2 0x1f7ddf5 26 0x12e02193632324b2f4b2b012a01290128012701260a10019615]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6971.length) := [(0x3cd173256a7fe278,1,17),(0x66d31622a6bf568,3,21),(0x1eda5070d633cad0,12,13),(0xaa3b8fe23f5ed0ac,12,14),(0x449ab14d6ad43d8c,12,16),(0x6dc44ee24486c8e,12,40),(0x13958d51f655edac,13,14),(0xdeeb4012c75118,13,39),(0xb8df1ecc064eb36,13,46),(0x18dc024b165a9a30,13,50),(0x12d9fc7db57c3ff78,13,53),(0x1a3b870af33e087a,13,55),(0x30eee18eb33d4f8,14,14),(0x19b0f6de0db3fa54,14,22),(0x176d65316f98d4d0,14,26),(0x761ef1e2dd73702,14,39),(0x5cfbd0222fabb5d8,14,46),(0x33026f0762db0dd6,14,50),(0x46eba8d36cb99b8,14,53),(0x17416942d7dffe7c,15,48),(0xee064302ee9b392,16,48),(0x59e8b361f082c1a0,16,50),(0x1378e0144049f014,17,26),(0xeb247222f35dc58,19,32),(0x831fad672a28668,19,33),(0x1c278f127b0e9c68,19,43),(0x180757dea5aab89c,20,48),(0x14e643a9b9e5f69a,21,50),(0x105f154069e285f0,22,22),(0x1254e9aaea2ba3b4,22,25),(0x3c8bfa7690b6bf9c,22,32),(0x1df742ced6a94cc,22,38),(0x4951e47cb67fdd0,22,39),(0x36f3afb8401f8c04,22,50),(0x1d7041a7873147a2,22,52),(0x208dbe0e3095a4ca,22,53),(0xa8d5802f3c4326ea,22,55),(0x5c319509fec8360,24,39),(0xaab747f0e6570b12,24,45),(0xa6f63375fec59bfe,24,51),(0x23028c28833ea1fe,24,54),(0xe70976941f4df894,24,55),(0x2a947aee9ee03910,25,29),(0x69c7b2013d3e8c4,25,32),(0xcc1d3dbc284aaf4,25,33),(0x1a3ca9675ea2d88c,25,50),(0x28de85df1189780d0,26,35),(0x1b701d516bde5fa,26,39),(0x8a2e4731608099c2,26,46),(0xb340dc294e83cfa,26,50),(0x28cf24e9016e26a0,26,52),(0x83968e3ca4aa0dd2,26,53),(0x2e77a01d16abebd0,29,29),(0x1537ba488a5f7150,29,32),(0x81dd837edbfbd2,29,42),(0x11798d48344ef0cc,29,47),(0xad2601de773acb8,32,39),(0x699782d214e28da,32,42),(0x120f86566f60b1e4,32,44),(0xc1c27466fba5327c,32,51),(0xc92d5a2771bc32ea,32,52),(0x925298cd70bb8d32,32,53),(0x632fcc3fc2f7c6a8,32,55),(0x352261c69ff66534,33,35),(0x439fe029371f1f2a,33,50),(0x3dac5b39cb7cd8b0,33,53),(0x9040047cb2564704,33,55),(0x895ac0da0906706,35,38),(0x187387b261180f2,35,39),(0xc8479833649a89,38,46),(0xcf74117160919a7,39,46),(0xccd5d6dfaef11,39,50),(0x7b5755c2be5d05d,40,46),(0x21c06bd783f92b0,40,50)]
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
theorem conclusion : AffineWireTree.Solves t6971 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6971

namespace W113Vega13.C00.N6973
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6973
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6973.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,76015,0x110101010002,[.raw 2 0x35dddff 8 0x131020134020104]⟩,⟨2,0x225ee,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,47358,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,49527,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2d32c,0x120101010001,[.raw 2 0x37dddfd 10 0x1310201350132013006]⟩,⟨2,29792,0x1001010121110,[.raw 2 0x1f77757 14 0x13501320130012e012b0a013102]⟩,⟨2,0x23266,0x1021010101110,[.raw 2 0x1f77757 10 0x1350132013006013102]⟩,⟨2,6241,0x100101211001,[.raw 2 0x37ddd7d 25 0xf34193305320a310a240221021d0219021602131915013502]⟩,⟨2,62963,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,4293,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x2256a,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,7643,0x120010001111,[.raw 2 0x37f7f55 10 0x1320201350131013006]⟩,⟨2,27302,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013202]⟩,⟨2,33924,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,44404,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6973.length) := [(746,0,0),(2416,0,1),(2218,0,2),(2712,0,3),(2765,0,4),(3056,0,5),(3430,0,6),(2562,0,7),(3459,0,8),(3756,0,9),(2648,0,10),(2450,0,11),(2748,0,12),(1570,1,1),(2794,1,2),(2032,1,3),(3183,1,4),(3470,1,5),(3016,1,6),(2320,1,7),(3149,1,8),(2082,1,9),(2010,1,10),(2754,1,11),(0x396dfe,1,12),(0x9cc34,1,14),(46327,1,38),(0x171b47,1,43),(0x1443ab,1,47),(0xa74df,1,53),(1670,2,2),(2554,2,3),(3041,2,4),(3108,2,5),(3278,2,6),(1808,2,7),(2545,2,8),(3110,2,9),(1592,2,10),(3680,2,11),(3494,2,12),(0x1d3d1c,2,51),(1613,3,3),(2855,3,4),(2454,3,5),(2876,3,6),(2506,3,7),(2681,3,8),(3486,3,9),(2726,3,10),(2948,3,11),(3148,3,12),(0x37327,3,45),(0x5a1f8,3,46),(0x2bcdb,3,52),(1062,4,4),(2585,4,5),(2573,4,6),(3505,4,7),(2492,4,8),(2729,4,9),(3271,4,10),(2369,4,11),(2275,4,12),(797,5,5),(2414,5,6),(2394,5,7),(2323,5,8),(3258,5,9),(3498,5,10),(4022,5,11),(2702,5,12),(1178,6,6),(2872,6,7),(2152,6,8),(2421,6,9),(2842,6,10),(3072,6,11),(2796,6,12),(1012,7,7),(3516,7,8),(3181,7,9),(3076,7,10),(2972,7,11),(2810,7,12),(1351,8,8),(2162,8,9),(3672,8,10),(2218,8,11),(2129,8,12),(876,9,9),(2199,9,10),(2245,9,11),(3094,9,12),(1395,10,10),(1360,10,11),(2426,10,12),(1205,11,11),(3196,11,12),(1576,12,12),(0x6609f,12,36),(0x13b369,12,43),(0x4543f,12,46),(0xd537f,12,48),(0x2b636d,12,54),(0xbb4b0,14,48),(0x230d9,14,54),(0x3e27e,17,51),(0x6265b,18,46),(0x5b713,19,50),(0x3870f,19,53),(0x8a263,24,36),(0x641f8,25,50),(0x54804,29,46),(0x2b92c,29,47),(0x2dfe9,29,51),(0x1ce07,29,53),(0x166021,32,36),(8269,32,39),(0x2ab24,32,44),(42713,32,51),(0x4ce6a,32,52),(1479,33,39),(0x1a93d,33,51),(0xebc90,34,46),(14055,35,43),(0x608bb,35,51),(0x86bd5,35,52),(0x16f7b1,36,43),(0x2c051a,36,46),(0x1db25b,36,50),(0x1a32f1,36,53),(0x1b3b6,36,54),(376,39,39),(2910,39,43),(23925,39,46),(19765,39,47),(6857,39,48),(9362,39,53),(56421,39,54),(0xd84c6,43,51),(0x9b33c,43,52),(0x7a46f,44,46),(0x7f203,45,46),(0x1f7aa5,45,48),(90028,45,54),(0xbcd8f,46,46),(0x72a4f,46,50),(0xf8f2e,47,48),(0x44d3f,47,52),(74060,47,54),(0x1b823d,48,51),(0x16ca39,49,50),(0x13ca5e,49,51),(56344,50,50),(0x13590e,50,52),(0x215834,51,54),(0x247a05,52,53),(0x1c210,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(430,![28,-24,2,20,3,30,-9,21,-13,-40,-20,-34,5]),(75,![6,-34,1,40,-10,-21,9,1,0,30,4,-5,17]),(2012,![40,34,32,10,-38,-38,-31,36,-40,-9,40,11,-16]),(880,![11,-15,-40,3,7,-6,-12,21,23,-10,35,-37,-21]),(1276,![20,-40,2,35,-1,13,-6,10,-24,0,-16,-11,20]),(32495,![4,-1,-1,0,4,-3,-2,-3,0,-2,1,3,1]),(317,![40,-9,-12,-5,35,-29,-15,-34,-2,-15,10,33,8])]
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
theorem conclusion : AffineWireTree.Solves t6973 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6973

namespace W113Vega13.C00.N6974
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6974
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6974.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x49028755d7648fbcc199888,0x110101010002,[.raw 2 0x35dddff 8 0x131020134020104]⟩,⟨2,0x6f7d5660d3f178b96ae55c2,0x1021010101110,[.raw 2 0x1f77757 10 0x1350132013006013102]⟩,⟨2,0x4a5e1d0c8843aa3f146c3a,0x110101020001,[.raw 2 0x35ddffd 14 0x13102013501320130012e012b0a]⟩,⟨2,0x4e34664e8e44c9b6f46b5bb,0x120101010001,[.raw 2 0x37dddfd 10 0x1310201350132013006]⟩,⟨2,0x8d8cf5e113c5a54668e261,0x120101011001,[.raw 2 0x37ddd7d 10 0x1320131013006013502]⟩,⟨2,0x9d2ed55620f999226e9f08,0x1001010101112,[.raw 2 0x1f77757 8 0x134020104013102]⟩,⟨2,0x4ae7fb8f87271e466200952,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x16066d86672e27230b81ce8,0x1001010121110,[.raw 2 0x1f77757 14 0x13501320130012e012b0a013102]⟩,⟨2,0x1c95ba5f3f553d91f5d4108,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x477c2678d73761704b402a,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0xcfe4f5141e651a144b8738,0x201101110000,[.raw 2 0x3f5d5ff 10 0x1360209040132020c04]⟩,⟨2,0x2b7a7a6abb71a00cee760,0x210010001111,[.raw 2 0x3df7f55 10 0x132020136020c020906]⟩,⟨2,0x21b650dfab2d2594a840a80,0x110020001111,[.raw 2 0x35fff55 37 0x1320203db364b3501e13103903003902f06eb2e01962d0d2a0a290c270a2601be1809fb19]⟩,⟨2,0x14e1ee170e3339e7c159f60,0x1210010001111,[.raw 2 0x1df7f55 10 0x132020c040136020904]⟩,⟨2,0x20186adfb4b1d35070271ac,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x1884442bcdc1ad3bdc73eb4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1093553a4c5598812869adc,0x1001121110000,[.raw 2 0x1f5d5ff 37 0x3db364b3501e13103903003902f06eb2e01962d0d2a0a290c270a2601be1809fb19013202]⟩,⟨2,0x2abf202f77a60e87bebed74,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x2b0b88910169f370a603792,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6974.length) := [(0x10ec4d4a88fcb407c4498d34,1,14),(0x2a5ea066cb4a42869d14c4fc,1,24),(0x17e3b2cf660c5ee2786fbc34,1,32),(0x19e8677f349d9f33914e240a,1,49),(0x417c077ba5dba78e64ce296a,1,53),(0xb4266b6eef9ffc68193c6a,2,39),(0x2dac2f60a4d34017b41f5764,3,12),(0xbc87efe88ec2910f1be55b,3,40),(0x16d5784bdba9630585a5a2bc,12,26),(0x13b0e5a701ebfc5595fdf04,12,29),(0x426bb30e12a2bd8c326eb4fa,12,43),(0x2474d6ea16fceb56f7f2763f,12,46),(0x643b31b7bcb0c0aa45f03236,12,50),(0x482459a80986fa3297f7de2,12,52),(0x17cf6955bc83130237b5ef0,13,29),(0x559a47f1dad3a4edc3b6921,13,46),(0xa89759610feb0266eb2ee,14,39),(0xbb81c7a40b32b2e0966910c,14,46),(0xbff1360549d0b179260dc4d,14,48),(0x13e625fc986bbea815b86af9,14,50),(0x77dcd5189e1696605d9a290,14,51),(0x2d02a74091f9120fd6c4523,15,46),(0x29180266e847a4b78b7c134,15,50),(0xe3bdd8a2968e150be7fbdc,17,54),(0x734f2e3eba62e129b6a849a,18,50),(0xf038104f95f7bd6dab24c51,19,46),(0x185bbc1c56c547652c060a9,20,46),(0x6f63e8fd8e91cb856d2fb0a,22,46),(0x58562b115f7d111455d1c35,23,46),(0x236600a426678424e33406c8,24,36),(0x1f2606c241a58421d95e3a2,24,44),(0x4d98b5ae5ecd2c4f586f249,24,46),(0x1bee43f1d537d80c40e8690,24,48),(0xd98b29d2e9813d78c1626c1,24,51),(0x987dd6843c1a19f467a49ba,24,52),(0x5d6df7ee655f6f877f3ceaf,24,54),(0xda3d3f81571eaaffebd880,29,32),(0x313b4c225df2abbc9dba,29,38),(0x10b9891476ec170e5b55e8f8,29,53),(0x13c36a0d877c8a087e4b2428,29,54),(0xba0a6b400bd1f08b7a8b81e,31,50),(0x26b32a66b3b30ed247434424,32,36),(0xe3474568359a4aeab08c54e,32,52),(0x61832fad575a9c15cc31258,32,54),(0x7ac2ddf65098a684b6786a,33,39),(0x74de9cb01689e3e11ba0d9a,33,46),(0xec38f8be6e3626c493a492a,33,50),(0x21a6b9a095f149258dad47ce,33,54),(0x38007fd845599fd6ea72f566,35,43),(0x45ac744ad0fbb31ea7aa5158,35,52),(0x377407e4a4a5020c96477c56,36,53),(0x2182ee8c25c96ca727f6161,38,48),(0xc1aa91d8803100d0777dc,38,52),(0x7b7537786dfaf369cc4efd,39,48),(0x38326b226d38d369056d98b,39,53),(0x1a49547d660e2cd5312908,40,50),(0x36590e8878d78df47aecc2,41,46),(0x581e984577340188859583f,46,46),(0x3a33e07df8ba957ef87c5d5d,48,49),(0x18f6ae865f0aff896d12937e,48,51),(0x2cf3ea13a0c733c39ef5bfb5,48,52),(0x3b3f1601ca42cb8890962a7a,49,50),(0x2701b576bf4366ea678b256c,50,52),(0x23bc0a271b75b1e1151598ee,51,52),(0x72d81c39af26210e1b5bf863,52,53),(0xfd908f63833a117b427c8a4,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1e10fa39a9a70b7560771c,![1,-1,-3,0,1,-1,-4,1,2,1,1,0,-1]),(0x27bbcbfd5bb52e2686f37e4,![1,-2,-3,0,1,-1,-1,2,2,0,3,-4,-3]),(0x201b9e14427bc4f97870c,![0,1,12,-40,-10,4,-14,4,1,-9,9,-5,9]),(0x17c461f4fe4750de23930c4,![0,2,0,0,2,0,-4,-1,1,0,-2,2,2]),(0x3319cdc2dc262a5c3856eac,![1,-2,-2,0,2,3,-1,1,-3,0,-3,0,-4]),(0xd295a727688570bfa68a74,![3,-4,0,1,0,-1,-2,2,2,-3,1,-3,3])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6974 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6974

namespace W113Vega13.C00.N6978
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6978
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6978.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5eaa40d379770,0x100101112000,[.raw 2 0x37dd5ff 6 0x13302013702]⟩,⟨2,0x151e811d65304e8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xc12244eb52360,0x100100121100,[.raw 2 0x37df75f 27 0x12b020a370a3405310530052f0f2e052d022002160215040d1917]⟩,⟨2,0x3d384bdadad5c0,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013602]⟩,⟨2,0x2afb93f947166c,0x1001010121001,[.raw 2 0x1f7777d 12 0x1320130012d060134020204]⟩,⟨2,0x14c55cc989d37c4,0x110101001112,[.raw 2 0x35ddf57 6 0x13602012d02]⟩,⟨2,0xd12110bbff8b8,0x1001010120001,[.raw 2 0x1f777fd 12 0x12d02013401320130020208]⟩,⟨2,0x7df08f113858dc,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13702013302]⟩,⟨2,0x953f6c2e85c4b4,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0xaa1792cabd5e50,0x110101021010,[.raw 2 0x35ddf77 12 0x1340132013006012d020204]⟩,⟨2,0x98b3f139eedb50,0x1200100111000,[.raw 2 0x1fdf57f 8 0x13502012c020204]⟩,⟨2,0x38ff607dde958,0x110101020010,[.raw 2 0x35ddff7 12 0x1340201320130012d020208]⟩,⟨2,0xc0c6e55cc7301c,0x1001010121101,[.raw 2 0x1f7775d 12 0x1320130012d020208013402]⟩,⟨2,0x103a9534767be20,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0xb75be470b9cf20,0x1101021010011,[.raw 2 0x177ddf5 29 0x3735193201872e1e2c502b01270a1b0a190a12160e140d01a017012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6978.length) := [(0x33f9ff1ff36f0c8,1,14),(0x27526491f1e9dd4,1,52),(0x7bcf6a9032d91c,2,39),(0x2304af085d63326,3,49),(0x510a2ed92b987cc,12,53),(0x388db67bc421eb4,12,55),(0x9450e2e640980,13,46),(0x72100dac3f2c50,14,29),(0x32cbc70e7e0ca60,14,46),(0xc8dd2930b57264,14,48),(0x1caa59eb331a3e4,14,50),(0xef7084652e210c,14,51),(0x4e5e0c2d4fc72ec,14,54),(0xa5d4fe8b6106e8,18,47),(0x11ad60a2cb3d6e8,20,35),(0xbd386f0cba5f10,21,47),(0x32c5d71c0a58ac,21,52),(0xdb3999d5d84b0c,22,43),(0x4d2b0b9ae2043ac,22,52),(0x2fa1b46a5dc6550,22,55),(0x12181894484b874,23,47),(0x1bfb791ec4a168,24,35),(0x2b79e5cc375e978,24,48),(0xff5dbd3e7589fc,24,54),(0x38d6051c840bd10,25,35),(0x1acb4d4ed7d7290,26,35),(0x15d27163eec631c,26,53),(0x3624206f6c00c0c,29,49),(0x1f6a09eb538ee28,29,50),(0x1281021afe97294,29,52),(0x1658386154d8160,31,49),(0x2f7a353007618bc,31,55),(0x570e453aeb5d658,32,53),(0xa65b45d6278c,33,39),(0x1281021afe97294,33,53),(0xe50c143b66a940,35,45),(0xe1d33393ea9594,35,50),(0xee96bc6178b67a8,35,52),(0x92871e06d13fba0,35,53),(0x117d2bb33ae4e10,36,36),(0x2df14fbdd7a7338,36,43),(0x352179647aaedc,38,48),(0x5a2d55735c656c,39,43),(0x2def40ffa7b3e4,39,48),(0xb909baf0d200,40,46),(0x46f9246bd895e7,40,55),(0x30572f353275c,42,43),(0x6ab725937f4cb,42,55),(0x27a5aef254ca784,43,47),(0x43bb671d50de70a,43,53),(0xa47fc9b16e3ee1e,43,54),(0x59c0efc7286d66,44,44),(0x2de8df2cd410a12,44,46),(0x45ca82f2b372c5c,44,48),(0x427c5e442527dcc,44,49),(0x4a0281c3b01454a,45,45),(0x1440ba16e906be4,45,46),(0x189e2750c5e423e,45,47),(0x435693597dc3862,45,51),(0x7191846f3a69ccc,46,49),(0xa2bbeb82cf10bb6,46,53),(0x500585648018dc,46,55),(0x5f2c24bb51b83aa,47,47),(0x154d705c1b0669a,47,48),(0x13867ee800f9b22,47,49),(0x8ea6350988af4be,47,54),(0x689e57b6ddaae40,48,49),(0x912fa1b24b6b412,48,52),(0x4efbe8b243c09df,49,51),(0x9b942a1736afd78,49,53),(0x1a34614612a3414,50,50),(0x29ff2ed7e046b80,52,52),(0xa5a9d7f56b5b2d8,52,54),(0x44cc231f6b8f098,53,53),(0x8e26a1a45385fa4,53,55),(0x16f790d8f263889,54,55),(0x4dd9f81f4baade,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t6978 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6978

namespace W113Vega13.C00.N6980
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6980.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3b247cf4dd044,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1f27ca224eb56,0x100101210000,[.raw 2 0x37dddff 22 0x13702012a01290128012701261421141a461601af11]⟩,⟨2,0xfef5b3b23f14,0x210010001111,[.raw 2 0x3df7f55 21 0x132020a3705350530052d021d02140211040e0f11]⟩,⟨2,0x2a074cacef894,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013202]⟩,⟨2,0x2a79beddc0ec8,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x47c07592f0d32,0x110101021100,[.raw 2 0x35ddf5f 8 0x13802012d020104]⟩,⟨2,0x558a6791db668,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x279e4a0cef65e,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013702]⟩,⟨2,0x8207e0f7441a2,0x110101001112,[.raw 2 0x35ddf57 6 0x13602012d02]⟩,⟨2,0x38d82e5429520,0x110101020010,[.raw 2 0x35ddff7 12 0x1340201320130012d020208]⟩,⟨2,0x2a1e1083b17c2,0x1001010121101,[.raw 2 0x1f7775d 12 0x1320130012d020208013402]⟩,⟨2,0x10965f57c3f5a,0x1001020110001,[.raw 2 0x1f7f5fd 25 0x12d020a380a340a32052f0f2e052b0127081f021e02182815]⟩,⟨2,0x6352720681786,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x356930f6ebb10,0x1101021010011,[.raw 2 0x177ddf5 31 0x19373735193201872e1e2c372b01270a1b0a1a0a12160e140d01a019012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6980.length) := [(0x822b93d3f9ce4,2,20),(0x59a34d74b2e468,2,54),(0xc2f349816c3334,3,49),(0x341f5189dc540,12,14),(0xe7fda38e4c438,12,52),(0x2341596ec89ff2,12,53),(0x3e73d7d352bfe,12,56),(0x4103bf05e4e72,13,46),(0x34f5ae67f714e,13,53),(0x1e536822c2cf0,14,14),(0x105e0702273dc,14,20),(0x96137028664a8,14,48),(0x77d5e594f5272,14,50),(0x12d9578c671e96,14,54),(0x3213ed159f52c,14,56),(0x2044ccead82c2,15,53),(0x4e19e07a3b4da,18,47),(0x361af4041903c,20,22),(0x100da84f894c4c,20,35),(0x6e7056b32b32a,20,49),(0xb8c059f6553a6,20,54),(0x5338e1d077ec8,20,56),(0xa0ea61d340842,21,52),(0x3fb515c3b2368,22,22),(0x1f82b2f82e548,22,36),(0x2bc0ce6d22bfa,22,50),(0x1b930798aa265e,22,52),(0x256923a1124a,22,53),(0x164af0ef5cd73a,24,47),(0x15838d2104690a,24,48),(0x625712ce7c32c,24,50),(0xa782e72fe8e86,24,54),(0x402e3863cce3e,25,55),(0x27597c23333fcc,26,53),(0x286ead7ceb3b4,29,35),(0x4c5d99dcaad78,29,44),(0x116029213e650,29,48),(0x3189d96f19574,29,49),(0xa60a015f0cae2,29,51),(0xc3ec130c9735e,29,54),(0xb14c9ec48b892,29,55),(0xc3c318d193686,29,56),(0xa93e20b5b62e8,32,53),(0x6f2f11a3990b8,33,36),(0xca91037f71a64,33,53),(0x166c86850dfeb0,35,46),(0x276fa010cb7216,35,53),(0x1531ded8f0710e,36,43),(0xff3989280d8f,38,48),(0x1ea2db5a88eba,39,43),(0x1181fb2b0c5ad,39,56),(0x35b82dff6516,40,50),(0x107c5775642e8,42,43),(0x1086bb77f8d0a3,43,54),(0x2a7b378c2f72b3,44,46),(0xd254d6abceae1,44,48),(0x20e4f7cbfa3d36,45,45),(0x526379a79377f,45,46),(0xcff9b3c62aaa0,45,48),(0xbc8cf3cab3ec7,46,49),(0x4b1a88869f514,46,52),(0xc75fb33b7907a,46,53),(0x1b906efd17d550,47,47),(0x171316746234a,47,48),(0x8773d1fc55581,47,49),(0x3c7e5d5496af5c,47,54),(0x15e7078d77a894,48,52),(0x1fcf7efa9a38e7,49,49),(0x5d355de5a27df,49,50),(0xe6f5e9183bf7c,49,52),(0xefd7715ce57be,49,53),(0x1ca67a3d650a07,50,50),(0xb655988ae5158,52,52),(0x5c834ea95e65a,52,54),(0xb9a74d8bbe2c8,53,53),(0x3a40f4e4240f50,53,56),(0x59d249e186afe,54,56),(0x1866584a1d7e93,55,55)]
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
theorem conclusion : AffineWireTree.Solves t6980 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6980

namespace W113Vega13.C00.N6981
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6981
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6981.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x139b29c571a92f1a792,0x110101010002,[.raw 2 0x35dddff 12 0x13102013801320130020208]⟩,⟨2,0xf2e60462c39e6508ae,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1b481937d23b19c30c,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013702]⟩,⟨2,0x1b767538cdb3a15c82,0x100101211000,[.raw 2 0x37ddd7f 21 0x13302053805340531052b021804160215020e0a11]⟩,⟨2,0x1285bfc7bce8c34eec,0x1210010001111,[.raw 2 0x1df7f55 10 0x132020c040137020904]⟩,⟨2,0x86f0d151bb4559e34,0x1001101211000,[.raw 2 0x1f5dd7f 29 0x130020a382337233464320531052f1e2d282b012a46221c15040e6919]⟩,⟨2,0xf6a4f037614671e6,0x1001010101112,[.raw 2 0x1f77757 12 0x13801320130020208013102]⟩,⟨2,0x1e67ca23d24b85cdf2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x118e7d3cbfc6c4cedc,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013802]⟩,⟨2,0x3663dba4cacac74b6,0x110101021010,[.raw 2 0x35ddf77 12 0x1340132013006012d020204]⟩,⟨2,0x5ce666bba6f843af94,0x110101001112,[.raw 2 0x35ddf57 6 0x13602012d02]⟩,⟨2,0xbc01af3fdb37b5b16,0x110101021110,[.raw 2 0x35ddf57 12 0x13401320130020208012d02]⟩,⟨2,0x31724b1ecf3588cd7e,0x1001010120001,[.raw 2 0x1f777fd 12 0x12d02013401320130020208]⟩,⟨2,0x38d9537d8571f75a38,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x1ed8ea8d0927329eb2,0x110010020111,[.raw 2 0x35f7fd5 12 0x1340132012d020208013002]⟩,⟨2,0x1f54ecf1152629731c,0x110010200111,[.raw 2 0x35f7fd5 29 0xa382337233464320531052f1e2d282b012a46221c15040e6919013002]⟩,⟨2,0x4a5ae92c8c1dafc12,0x1101021010011,[.raw 2 0x177ddf5 31 0x193819372335323201c32e0a2c6e2b02270a1b1412180e280d01dc19012f02]⟩,⟨2,0x439d3893e4368a5da,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013602]⟩,⟨2,0xf7a68ed4786d16e8a,0x1001010121101,[.raw 2 0x1f7775d 12 0x1320130012d020208013402]⟩,⟨2,0x9216cf5bbd14f0c67a,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0xe240b300debd2cd8,0x1110020001111,[.raw 2 0x15fff55 14 0x132020c040137012f012e020908]⟩,⟨2,0xa5b8fd86f70a1821a,0x1001010101021,[.raw 2 0x1f7777d 12 0x13801320130060134020204]⟩,⟨2,0x86203edad45edbb2ba,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13802012a012901280127012614214620141a01af11]⟩,⟨2,0xedd772d6d4398295c,0x1001010201011,[.raw 2 0x1f77f75 29 0x138013201300605370a340a31052d0f2b0620021806150214040e1915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6981.length) := [(0xb42c8967ad418a0f82,2,39),(0xc2cee4ab33642a78bc,3,14),(0x4507a846f8b8ffa9cf8,10,31),(0x209f89f510582bbecda,13,53),(0x96a728b952d0b1e5c0,14,14),(0x20d72ab253de33839c,14,18),(0x878b25c9d5981dd498,14,22),(0xc0bd19b5a8af971e4,14,31),(0x1cd4d65f81448e9f8,14,39),(0xa8486486da0acc7052,14,44),(0x1cca33f41bcf5316dda,14,50),(0x126c305d16f3a4b35d2,14,54),(0x9497fa1d3d9f2aedd0,16,24),(0x68b4b88903f9de4fca,17,43),(0x360f1e69a021cff484,19,52),(0x5313be9a4a3f18f80,22,39),(0xb2eccd3fa8a6e2fc9c,22,47),(0x1192d605beb08840480,22,50),(0xe1150c12b1a667c31c,22,56),(0x5acb2fbadabf3eb00c,23,50),(0xde7368aef388a3d50,24,25),(0xae5e6dc0db0f60d8a0,24,31),(0x1e95ce31ab923868a4,24,33),(0x6cad5278aad82a1e6,24,41),(0x8d5b5582db2be2436,24,42),(0x1e4490879259f145152,24,49),(0x80fe4de44c25e7ac84,24,55),(0x118b6aa10748b3ea91a,25,46),(0x19687d9446b82efaa8,26,26),(0x60d7d7e343b70c050a,26,43),(0x103d1b65aab6c706f6c,26,46),(0x1753dd7368499df4456,26,50),(0x12ab4ac89c388a5f75a,26,53),(0xdbf0299bb530e6ecbe,26,56),(0x217c5b0fb080543fd8,29,29),(0x51dea39fd25a687248,29,46),(0x11cbb67eee95fbd600,29,48),(0x5b9bf0ec9cf9ea5946,29,54),(0xd6072ffea3c49f5c8,29,55),(0x13d57a275a068b2f6e,29,56),(0x74512fd5a2218b30ec,31,46),(0x1ed9640a6483079b686,31,49),(0x9156b981b678ff2e7a,31,50),(0xdf05dad376a4867ee2,31,52),(0xb80b9f0277089026a,32,39),(0x2b50994707ede500c26,32,43),(0x177f51a79aa8aca308c,32,47),(0x99bf1a8f3d503202cc,32,54),(0x91362c53e23606df0,32,55),(0x2ff4bb357baa5046272,32,56),(0x219e8ea9d78fdaa606a,33,53),(0x61f7e33bf878dea4ce,33,54),(0x7a85271ae6acd1b21a,38,48),(0x206f029569550d19c6,39,49),(0x2c0ca3e14a736457d7,39,50),(0xffa48dab4355e10d4,40,49),(0x138bdd08166644c3b0,40,50),(0x14a949fbbef112fe4,41,46),(0x25a2922b50a30983e,42,49),(0x3137a8b2ba8a4bf0f6,42,52),(0xb12881642d1f64ed1,43,43),(0xf9ed5ee835a577cb08,44,46),(0x25dce5082fc0d3f9bab,45,56),(0x258c577be51ca098518,49,49),(0x175b5d0409920ad3459,52,54),(0x163ea41eaa3b7acb80,53,53)]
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
theorem conclusion : AffineWireTree.Solves t6981 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6981

namespace W113Vega13.C00.N6982
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6982
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6982.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2b432af7bbdcb0,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013202]⟩,⟨2,0x512d5f25d2cec6,0x100101211000,[.raw 2 0x37ddd7f 21 0x1330205360a240a22021d04160215020e0a020f11]⟩,⟨2,0x8ee96ed187e0,0x1001010121001,[.raw 2 0x1f7777d 12 0x1320130012d060134020204]⟩,⟨2,0x59a4576e38cfa4,0x1001010121100,[.raw 2 0x1f7775f 29 0x136013201300202080a3405320a310a240221021d0219021602131913]⟩,⟨2,0xd5c39d94a5cb4,0x210010001111,[.raw 2 0x3df7f55 29 0x1320219360a350a340a3305310a30012a041d021302120a11040e3719]⟩,⟨2,0x134f2fe822f814,0x1001010121000,[.raw 2 0x1f7777f 29 0x136013201300605340531052b0a240221021d021a0215020e0a020f15]⟩,⟨2,0xd6a7ef27815d0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x135020204012c02]⟩,⟨2,0xa4e2aad5127f2,0x1011010200111,[.raw 2 0x1d77fd5 21 0x5360a240a22021d04160215020e0a020f11013302]⟩,⟨2,0x9aac0cf985ffc,0x1001010120001,[.raw 2 0x1f777fd 12 0x12d02013401320130020208]⟩,⟨2,0x29cad9b456ac62,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xd43aaab51bf52,0x110101020011,[.raw 2 0x35ddff5 29 0xa3405320a310a240221021d0219021602131913013601320130020208]⟩,⟨2,0x17b2afa3a2e6e2,0x110101021011,[.raw 2 0x35ddf75 27 0x53505340a3205310a300221021f021d021902160f150136020204]⟩,⟨2,0x5acc84b36e352,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013602]⟩,⟨2,0x2b07f73758ece2,0x1001120110000,[.raw 2 0x1f5f5ff 21 0xa360a24011d011b0118011401120a0f0132020604]⟩,⟨2,0x1d7044fb1109f2,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x16506d081e768,0x1200100111000,[.raw 2 0x1fdf57f 8 0x13502012c020204]⟩,⟨2,0x2809efb81f0fba,0x110121000111,[.raw 2 0x35ddfd5 35 0x1e360534053205310a2b012a1e240a21101f061b02190415040e3c1b01360132013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6982.length) := [(0x1ef420324f584bc,0,54),(0x145443bf456706,2,39),(0x7e95e0f7631b8a,3,49),(0x45b9c1a654bfb6,13,53),(0x29026ed7fd35e8,14,14),(0xf7b1e42fcd420,14,24),(0x17029b81b703d8,14,33),(0x4371631fdba8a,14,39),(0x3386d56295c7ba,14,46),(0x3583c1003e2c84,14,50),(0x3cf4ba077e84fa,15,53),(0x535194b54649f4,16,43),(0x43bfb0e16ebc1c,17,43),(0x5929504fd84628,18,54),(0xf91dd63a19190,19,29),(0x2f12101261e604,20,36),(0xae26850d39f0,20,42),(0xb6bbe19840b5e,20,43),(0x4ef09808336f4,21,24),(0x3c80f0f41fc6a8,21,29),(0x82b05437eae156,21,43),(0xdaf49664189330,22,22),(0x85e7a8cd349358,22,33),(0x1b49bf4e2105f6c,22,36),(0x2865e43932a8d8,22,43),(0x6c58a867ffd5f0,22,45),(0x5c022e21d43af2,22,49),(0x11a32f9626a555a,22,52),(0x3b047a4cb45568,22,53),(0x1a64599a698045e,22,54),(0xa2c491ff0dcb10,24,35),(0x5c022e21d43af2,24,47),(0x150c2d9837a2ac6,24,54),(0x1a92398a76996c,25,29),(0x42fe7fa670b1e4,25,48),(0x2b9be726ecc456,26,53),(0xb1d629f536c0a2,27,47),(0x6b50340cb264d8,27,48),(0x4aa95b41427a4e,28,53),(0x42b4c8d61a7e78,29,29),(0xce998fc7cb1668,29,35),(0xc55c677510a668,29,49),(0x923c143cff1f1c,29,52),(0x6be55b22d755cc,29,53),(0xdc37c1049bfda,31,47),(0x2bf18ba0bdbd22,31,49),(0x1b6daf28a5b184,31,54),(0x133f6a791bed7a0,32,36),(0x2ddd107b5cc04c,32,48),(0x18c0ae3f046160,33,35),(0x3f43c64c15128,33,39),(0x19033bd82f1428,33,43),(0x13dc4b5005f46ba,33,53),(0x4b39ffe277a148,36,43),(0x77462eddb4a81a,36,47),(0x190a7de90e6e6f,38,48),(0x62d37878170f2,39,43),(0xd106d38f0a001,40,50),(0x1d6abc1b8fab7,42,43),(0xbd470f1d485d3,42,48),(0x89475711d6668e,43,43),(0x15f68c64fb042ec,48,49),(0x30d7d921d6c86c,48,51),(0xe56a72dda84dff,48,52),(0xcd09ef819ef1a9,48,54),(0x63830fb463b582,50,50),(0x1e50e933a41934,50,53),(0x483917b293829e,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6982 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6982

namespace W113Vega13.C00.N6986
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6986
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6986.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xb357e9ff1228352,0x100101211000,[.raw 2 0x37ddd7f 21 0x13302053605340a2d052b041602150214020e0f11]⟩,⟨2,0x1235efbca0ea81a0,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x216edb4081f9ed70,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x179689c78685d550,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013202]⟩,⟨2,0x101eda6c62940640,0x110101021100,[.raw 2 0x35ddf5f 8 0x13702012d020104]⟩,⟨2,0x2288d17e1b915052,0x110101020010,[.raw 2 0x35ddff7 12 0x1340201320130012d020208]⟩,⟨2,0x3e9830588103374,0x1001101110002,[.raw 2 0x1f5d5ff 10 0x1360130012d06013202]⟩,⟨2,0x175b202ae28986d8,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0x38935eecfd3c914,0x110010001112,[.raw 2 0x35f7f57 10 0x1320201360130012d06]⟩,⟨2,0x1c5512da3c453cc2,0x1011010200111,[.raw 2 0x1d77fd5 21 0x53605340a2d052b041602150214020e0f11013302]⟩,⟨2,0x34f2ff6446eb5b8,0x101201010011,[.raw 2 0x377ddf5 10 0x138020104012f020c04]⟩,⟨2,0x20b2a0b9b14904ba,0x101201010001,[.raw 2 0x377ddfd 10 0x13802012f020c020106]⟩,⟨2,0x206caf21f25a5694,0x110101001112,[.raw 2 0x35ddf57 10 0x1360132013006012d02]⟩,⟨2,0xf9e3dcd52ddfa62,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d020137020104]⟩,⟨2,0x46f4b438fa5c68,0x1001010121001,[.raw 2 0x1f7777d 12 0x1320130012d060134020204]⟩,⟨2,0x86227f7ed7deca8,0x1011012000111,[.raw 2 0x1d77fd5 8 0x135020c04013302]⟩,⟨2,0xd9c86f07c2509b8,0x10210101100,[.raw 2 0x3df775f 10 0x12f020138020c020106]⟩,⟨2,0x1c971cf60763a20,0x1001010121101,[.raw 2 0x1f7775d 12 0x1320130012d020208013402]⟩,⟨2,0x1127a43419f38d0a,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6986.length) := [(0x121148c377e67cc9e,3,49),(0x4de36eccb8602f28,12,12),(0x76be3eb8079fbe0,12,15),(0x1050adf9d7067a590,12,24),(0x932056838ebfeb60,12,33),(0x1afd3629b915f7e5e,12,43),(0x1a59163d34e2816e0,12,49),(0x21d1d4646647521fa,12,50),(0x3fd36776df71f504,12,52),(0x875bc2146df9582c,12,55),(0x73b2382ae1bf0e9a,13,50),(0xcd101cb519906190,14,36),(0xdd0ebd8c89a6454,18,50),(0x3b805e2010fedbbc,20,35),(0x1df805258cb86bc8,20,54),(0x1e7267069c8608b8,20,55),(0x61f37702c97c2caa,21,52),(0xebd008b3f6e3a34,24,49),(0x3e0412b076ca54ba,24,50),(0x6a3183c4c0da2fba,24,51),(0x5405e93ac32fdf82,29,49),(0x2611ff33cddc5d74,29,50),(0x364d74eb43503a30,32,52),(0x1f413aeeaa35382,33,39),(0x66aea2232f0a8a3e,33,50),(0x43d7227707dbfa68,33,52),(0x1dcc7a0a0ee8e0a,33,56),(0xd044ea4f86807b2e,34,46),(0x1a06206e30d28d4a8,35,52),(0x1d23e9d5144115b94,35,56),(0x5bc3f75a24bb716,36,38),(0x825f4b99315512a,36,47),(0x17dfa86beb256b2c6,36,49),(0xeae55856c965ccb6,36,52),(0xb27a10c153a3dc,36,55),(0x74ad9333333dba1,38,48),(0x117b6d0097a4f04f,39,46),(0x6a4d50951ca6b94,39,54),(0xa9eb08992b0175e,39,55),(0x919f571758da34,40,46),(0x2ce2608bae68024,40,48),(0x60b2e451f81fa89b,43,43),(0xb368f59b32e73a8f,43,50),(0x11798f1f5beb8c638,43,51),(0x59ac4a68e5db84f1,43,54),(0x197b4bba9449b0e5,43,55),(0x8d1d57db38173066,44,46),(0x4a7f06602364f6f1,44,48),(0x76d3aa4600ae706e,45,45),(0x13f7d22ae86fbf6de,45,46),(0x506a41ad2560454a,45,48),(0x8f4beaaa7c3b63ab,45,49),(0x11bf1f6da7ee6f33f,45,51),(0x964b4b6113c6aeed,46,49),(0x47c70fb6dbce13cc,46,56),(0x197635cb383162b9d,47,47),(0x4ef8347bd1ff208,47,51),(0x28602d9ecd4add33,47,54),(0xd0bc5aa4954b0c13,48,52),(0x8050409ede8aef97,48,55),(0x1ec795886bbfd2170,48,56),(0x18c49fd12ce151c37,49,50),(0x1624947536283091,49,52),(0x11824b32d974fa505,49,56),(0x7ae05578a9c244d5,50,50),(0x8c548d22a54c69f5,50,56),(0x22a93cc0d8238ab0,51,51),(0x162bc7a9c02c841d,51,52),(0xa1f68aca96b24c22,52,52),(0x2ed0749168d35b68,52,54),(0x1070622b7e4e28188,53,56),(0xc2cd42221489a847,55,56),(0x9e50d5460be59267,56,56)]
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
theorem conclusion : AffineWireTree.Solves t6986 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6986

namespace W113Vega13.C00.N6987
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6987
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6987.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x3de959ec8d06f999e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x66db8b7905ed88c7c,0x110101020001,[.raw 2 0x35ddffd 12 0x131020138012e012b020908]⟩,⟨2,0x1ef9bad8d739cf2c86,0x120101010001,[.raw 2 0x37dddfd 8 0x131020138020904]⟩,⟨2,0x230fb7db4843b81076,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0xbfb2511188e9ca834,0x1010010201110,[.raw 2 0x1df7f57 14 0x1380201360130012d012c012b0a]⟩,⟨2,0x669b85f3044e9ae2,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013801360130012d012c0a]⟩,⟨2,0xf31cb62ccb731b886,0x100100111200,[.raw 2 0x37df57f 8 0x12b020135020c04]⟩,⟨2,0x61b1079a8f0cafa08,0x101101210001,[.raw 2 0x375ddfd 14 0x1360130012d012c012b0a013802]⟩,⟨2,0xdfb9f4517d4c1ab8e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2fb6cbfb207b630f2,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x159f12a69f0fde5a8,0x1021010101110,[.raw 2 0x1f77757 8 0x138020904013102]⟩,⟨2,0x8b1d1e9da2ce16d4,0x110101000112,[.raw 2 0x35ddfd7 10 0x1360201320130012d06]⟩,⟨2,0x48b037891477f2cbe,0x121101010001,[.raw 2 0x375ddfd 8 0x131020904013802]⟩,⟨2,0xa37a68bde92935c88,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53805360a2d052b021d021602150214020e0f13013302]⟩,⟨2,0xef06132aa7ac64c20,0x110101001112,[.raw 2 0x35ddf57 10 0x1360132013006012d02]⟩,⟨2,0xda3d25004b793e356,0x1001010111002,[.raw 2 0x1f7757f 10 0x1320130012d06013602]⟩,⟨2,0x7b81e94758de397b4,0x1001010120001,[.raw 2 0x1f777fd 21 0x12d02053805350f340a3205300421021804111411]⟩,⟨2,0x1352b51058c849ad8,0x110101021100,[.raw 2 0x35ddf5f 8 0x13702012d020104]⟩,⟨2,0x3ab997854adeddce4,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0xf761ec1b90910c52,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xe5b7544d62048fc4,0x1100100111200,[.raw 2 0x17df57f 8 0x12b020c04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6987.length) := [(0x66124e0e64a7dad28,3,40),(0xaecc4b9b97b24a8c4,12,14),(0x82fa3891036a7fda0,12,39),(0x1a605e1464ff04a04,13,18),(0x2dd318844231953650,13,36),(0x1d248706605e570318,13,50),(0x176f2dbd72e81df754,14,18),(0xdfb820f02ba25fa58,14,20),(0x19c85f11fedf578504,14,29),(0x5fe973b888f5db6de,14,46),(0x25303e24fbbe8aaf26,14,50),(0x487d5a4bd4a9e2f45c,14,54),(0x193ae8f4328b131a02,15,50),(0x81e3c2fb3fc9591d2,16,56),(0x3ba2e74b2d4e435562,17,43),(0x11aba1239514336bcc,17,50),(0x1dd746d11893c0dfc4,18,45),(0x193953cf4e77ed8d94,18,50),(0x3a15fd0148bb41b80e,18,55),(0x28a199ef817649c17c,19,43),(0x7ef968be9c024d8c6,19,52),(0x15bf204c84fdc2458e,19,56),(0x101290ed3399ee3eec,20,43),(0xe9a06ef8cc63942ce,20,50),(0x169e634cd767bb1f54,20,56),(0x17f04538599b6adeb4,21,50),(0xd341f4b948c8fe2,22,39),(0x3cc97eaf1a26ff71ec,22,50),(0x20374b36e68c9fe9fc,23,45),(0x25c25cec307ab4fba,23,52),(0x4269029f683874e44,24,39),(0x19e82cedb87ee3b996,24,51),(0x3bbadf9d24862e37d6,24,52),(0x3b71b14648e3808808,24,54),(0x34db9b9dd00d4092d8,25,45),(0x4149abb37dc87b4b54,26,36),(0x10cbcc0e288a7839a8,26,52),(0x125b3b86257db6014,29,32),(0x8b59ca2e98cf329ba,29,43),(0x2ecfc37c736603fde6,29,45),(0x175fc74cbe39566b16,29,47),(0x298eef6ca7762aec5c,29,49),(0x9a9d33913a5aa7b34,29,51),(0xf5256c63673bc87de,29,52),(0x31828adc823b4e56a,31,52),(0x261baa07ae3f6632fe,33,45),(0x53e2399f8c336ffb7a,33,50),(0x4c2378a6e356aea970,33,52),(0x5554be0cf35c0a601c,35,36),(0x25ff045e582b25336,36,38),(0x114f7b40372101bfd90,36,55),(0x622f3b73969c6ac46c,36,56),(0xeaa01e7b461be7c07,38,48),(0x501f12b21817f48c3,39,48),(0x5f27748627fcc77cd,39,53),(0x9df0ba9c275b5c446,39,54),(0x1f4d412063603c647,40,46),(0xa13ef204c09ee46c,40,50),(0x4f23f777ea5505c93,42,46),(0x1853d3300bbf4d799,42,52),(0xce3234d97590b9c1,42,53),(0x4f5c9b6190a318803,42,56),(0x1c7feb4bf5eb1fbc6,43,43),(0x1886eb00bf1e22b99d,44,48),(0x5fc94a39c075ec4e,44,49),(0x2fd90d7a3174927abc,44,53),(0x1f098bc7de18614979,45,51),(0x905cd82ded446ac889,47,47),(0x2aa6f8e4eccd8785a7,48,51),(0x5f44c584c9e3f78f28,49,51),(0xc5aab7e1afb77cea86,52,54)]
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
theorem conclusion : AffineWireTree.Solves t6987 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6987

namespace W113Vega13.C00.N6988
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6988
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6988.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xfc28543bf55b3a00,0x110101010002,[.raw 2 0x35dddff 12 0x13102013701320130020208]⟩,⟨2,0x1fcf4fe080a2ded4,0x110101011002,[.raw 2 0x35ddd7f 12 0x13201310130060137020204]⟩,⟨2,0x299523ee2a962cba,0x100101211000,[.raw 2 0x37ddd7f 21 0x13302053605340a2d052b041602150214020e0f11]⟩,⟨2,0x9080b5593670bff4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x24a43ea4a5380a8,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x16eab97051b9f8e,0x1001101211000,[.raw 2 0x1f5dd7f 27 0x130020f37053619342d32052f192d192b012a1423042008153217]⟩,⟨2,0x291a9b7a687e225c,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013202]⟩,⟨2,0x637bb70a83736c0e,0x11011020011,[.raw 2 0x3d75ff5 16 0x135013401320130012d0a012b020c04]⟩,⟨2,0x1c370e591e1c88da,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0xb2c2ce3dcf586c2,0x1001010101112,[.raw 2 0x1f77757 12 0x13701320130020208013102]⟩,⟨2,0x22e25b3547dc7692,0x1001010200111,[.raw 2 0x1f77fd5 32 0x1370202047d344b33323232314b30192f192b0428012764231e201e1601fa19]⟩,⟨2,0x5d0b9641ac887f04,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x5618d77b90108856,0x110101001112,[.raw 2 0x35ddf57 10 0x1360132013006012d02]⟩,⟨2,0x1d313a929e776ca,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201360132013006]⟩,⟨2,0x746611b132e88ae,0x1001010111002,[.raw 2 0x1f7757f 10 0x1320130012d06013602]⟩,⟨2,0x1f471a33d726226,0x1001201111000,[.raw 2 0x1f7d57f 34 0x1300201e13701c83601af3402c53201c831192f192b042a0127018c18140e02de17]⟩,⟨2,0x8384b1ca169f2472,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x22060d7c3f28a93a,0x110010020111,[.raw 2 0x35f7fd5 12 0x1340132012d020208013002]⟩,⟨2,0x105fa47c68bdaa6,0x1011011200011,[.raw 2 0x1d75ff5 29 0xf370534053237310a30052f0f2e022714230c19121604153c19012b02]⟩,⟨2,0xd9e8441983eb5c0,0x1001010121101,[.raw 2 0x1f7775d 12 0x1320130012d020208013402]⟩,⟨2,0x82b37b1f913c148,0x110010200111,[.raw 2 0x35f7fd5 27 0xf37053619342d32052f192d192b012a1423042008153217013002]⟩,⟨2,0x1db87549934392bc,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x64bbe0b3be178848,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6988.length) := [(0x197c753ad3e78d6c,3,13),(0x10ef3dab453c7a0fc,10,31),(0x9253ebab4ff8ea4a,13,46),(0xb064558f5854fcf2,13,48),(0x15982fe384e4bfe3a,13,55),(0x5d03a81f6c5b4a1c,14,14),(0x11721b858e722114,14,17),(0x3efbf2146949e46,14,39),(0x1c255d28cd2ab9c26,14,50),(0x40211f6409dc65ca,14,54),(0x1d0201a996f1d600,16,22),(0x5d871c3efc2b2260,16,24),(0x7eb55ee649804bc6,16,50),(0x8665714335480508,17,17),(0x142d0ad9dbd8375ee,17,43),(0x8bad854e209f07e,17,52),(0x1109f00cd89646a0,18,29),(0x1afa2e2af2d632be0,20,49),(0x35721724280ec4d8,22,31),(0x173669948a4f765c,22,39),(0xb5e2337197e1d73a,22,50),(0x16b3ff1744a4444a2,22,55),(0x91c310f8270978,24,25),(0xef2340805c4c3d0,24,30),(0x729f87e1ae410e94,24,31),(0x3960051d87642538,24,36),(0x137df360161e36f38,24,47),(0x1cea994b701dba76,24,49),(0x6f0b4149c94a31ce,24,51),(0xc89ad317301adf64,24,52),(0xd4d2b9d7b9fa14e4,24,55),(0x44038c480a23b6be,25,45),(0x7f01c3aed894130,26,35),(0x129b8701bcd4670e4,26,46),(0x1d8a4e528fe88b310,26,50),(0x15ab614211e680f46,26,55),(0x54e77ce93abf6760,27,49),(0x14672369c504f974,29,31),(0x89c0e9490c436938,29,36),(0x1ca4ed250638b7a4a,29,46),(0x13d86c54c297e414,29,49),(0x127140c066a61b59e,29,51),(0x4ecfaa7dc0f66006,29,54),(0x130135c88b6f7fbea,31,49),(0x1cebf800e358e8b60,31,52),(0xda6c7176f7919e94,32,36),(0x833119dca3625a68,32,43),(0x9566d73a7b776cf6,32,47),(0x34797f0b375e4358,32,54),(0x26611de19f365ad14,32,55),(0x4e11948f580372a,33,38),(0x12d873a4f141690ce,33,50),(0x68ea7b2f8a9902ad,38,48),(0xc3566e735f4d589,39,43),(0x483246e1c6f48ca,39,49),(0x20a60d2f689419f7,39,50),(0xdd06bf8c0a8b671,39,52),(0x4079eedb779b35a1,39,53),(0x21dc9bed46b6e389,40,49),(0x2eb0c58046e4f990,40,50),(0x8e52361b3669bb,41,48),(0x2c3586016a96306c,42,52),(0x23cc9714790fe238c,45,55),(0x9da45830ae381417,46,46),(0xf1a1a11a92f5050f,47,49),(0x2a91a7d8da45e71e7,47,53),(0xac31239b4f544386,53,53),(0x2ffb8190e5a88bd46,53,55)]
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
theorem conclusion : AffineWireTree.Solves t6988 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6988

namespace W113Vega13.C00.N6990
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6990
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6990.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x513aea3a11ed64,0x1001010121100,[.raw 2 0x1f7775f 42 0xa370a360535052e0a2b021d021a02180211020e14150a3405320a310a240221021d0219021602131913]⟩,⟨2,0x2125d7c7c996fa,0x110020001111,[.raw 2 0x35fff55 29 0x132020a3714360a35143419330f310f30052f1e2e052d022a0e183719]⟩,⟨2,0x1eac1ce77c97a4,0x1001020111000,[.raw 2 0x1f7f57f 33 0x136026e353734373237316e2b052a02ca240621481f321b32191c0f2c0e03d61b]⟩,⟨2,0x148bd3d3747b50,0x1001010121000,[.raw 2 0x1f7777f 23 0x136020534052d052b0a240421021d0215020e0a020f13]⟩,⟨2,0x12fb5c38e10698,0x1011010200111,[.raw 2 0x1d77fd5 10 0x1350222020c06013302]⟩,⟨2,0x3f3f88cbc4d330,0x100101211000,[.raw 2 0x37ddd7f 10 0x1330201350222020c06]⟩,⟨2,0x265588e0e0a454,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013202]⟩,⟨2,0x77ec50397c34d4,0x120101010001,[.raw 2 0x37dddfd 10 0x1310201370209020106]⟩,⟨2,0x378f16ec665fc0,0x110101021110,[.raw 2 0x35ddf57 23 0x53705350f340a3205300421021804110a011413012d02]⟩,⟨2,0x36e99c3a708b12,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x269a9d602d4718,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x273058ae248c00,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x12d0205370536053514340a320a2e052b012702200e1f041802112d19]⟩,⟨2,0x4e0d07fe6f2618,0x1020010101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x1f978a2810b954,0x110121000111,[.raw 2 0x35ddfd5 33 0x6e353734373237316e2b052a02ca240621481f321b32191c0f2c0e03d61b013602]⟩,⟨2,0x14cda352738480,0x11011000211,[.raw 2 0x3d75ff5 8 0x13502012b020c04]⟩,⟨2,0xb0527e56e2a4,0x1011011200011,[.raw 2 0x1d75ff5 23 0xa3705300a2c0a24021d02190216021502130f13012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6990.length) := [(0x3bf921d67425e8,0,25),(0x14feb418b131920,0,54),(0x1994c2fc2315b90,12,14),(0x14cd6e69026908,12,17),(0x6b9b1db687b3f8,12,26),(0x14af38d5358ca08,12,33),(0x37e500d2e188f0,14,18),(0x2098351cd96b60,14,19),(0x20160d8dcdde00,14,29),(0x96c03e29d6038,14,36),(0xc409f7cd9fafc,14,39),(0xff87cf6f98ab4,14,43),(0x94b542e12dccb0,14,50),(0x5e05a6ec605d82,15,50),(0xc254012c9c5038,16,43),(0x8e439e1cb01d1e,16,50),(0x732055823c5dc,17,39),(0xddc502845bd018,17,43),(0x256e4870ac6aec,18,43),(0x67ee511538f948,18,46),(0xbef1598a60680c,18,49),(0xd911378f05562a,18,50),(0x46e426ff80fd30,18,51),(0xc2f46cd4b44fe4,18,52),(0x1e0dd1cf39e4e5c,18,54),(0x25b7004fe08d60,18,55),(0x57f7a30f1929c0,19,22),(0x2970d187debe88,19,43),(0xb45b36fb16e58,20,39),(0x5ebd77d9cde930,20,55),(0x33587575b1f7f8,21,36),(0x22ab460fa07968,22,34),(0xf755f5801ac3b8,22,36),(0x85ea1ded05fc0,22,45),(0x137e13bd83fcd74,22,50),(0xd4f7fe81ad2314,22,55),(0xc837432898b14,24,44),(0x94edae87fac1e4,24,45),(0x1909b67362ff60,24,51),(0xc19529ccc228f4,24,53),(0xd9cab67e5f9914,24,54),(0x57ca5eb5bc23e4,24,55),(0x7e9cf21d2d6b50,26,36),(0x2bb2ddc7540c8,27,27),(0x45777f6c34064,28,43),(0x530fc3d1454be0,29,29),(0x35d404f2a07dcc,29,43),(0x32dab4a6704ba4,29,49),(0x7234d8d8565704,29,53),(0x8457396e8fd814,31,49),(0x9ec1933aea7738,33,43),(0x2d18eddb45397c,33,50),(0xa172a5a9a805f8,33,52),(0x24efaa0f4bd840,33,55),(0x366562a2827d28,36,38),(0x3863330a516c64,36,39),(0x42b2694c3ca,38,43),(0x18cd9c4114dc1e,38,48),(0x11b13cf7ca60ba,39,43),(0x21a4bab22dcaca,39,53),(0x7c387fb51f24a,42,43),(0x27e4639fb7cf14,42,48),(0x7ef6f33aff5e3,42,50),(0x19df4d8d86b8bc8,44,53),(0x7e95c87338d876,45,53),(0x24445a1388480cc,48,49),(0x4371706bbae132,48,51),(0x7ea0327edcc830,48,52),(0x4f5b833265814a,48,55),(0x1c2964dc2c1697e,49,50),(0x55a3896801f375,50,50),(0x1188ded051adda,51,53),(0x63b89a5e1f7448,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t6990 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6990

namespace W113Vega13.C00.N6991
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6991
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6991.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x16178b205ca43b0,0x1100100111200,[.raw 2 0x17df57f 8 0x12b020c04013502]⟩,⟨2,0xc35062001b1d9a8,0x100101211000,[.raw 2 0x37ddd7f 10 0x1330201350222020c06]⟩,⟨2,0x3cfd95e81f55a9e,0x11012000111,[.raw 2 0x3d77fd5 8 0x135020133020c04]⟩,⟨2,0x33ce1b56dbe1910,0x1001010121101,[.raw 2 0x1f7775d 12 0x1320130012d020208013402]⟩,⟨2,0xd33510786bc7942,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1118d5c077bb0e1a,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013202]⟩,⟨2,0x1b45391e0ef8bd6e,0x110101020001,[.raw 2 0x35ddffd 10 0x1310201360202020106]⟩,⟨2,0x296c3e0a4a76e50,0x110101021010,[.raw 2 0x35ddf77 12 0x1340132013006012d020204]⟩,⟨2,0x5f07e9e83734408,0x110101021110,[.raw 2 0x35ddf57 12 0x13401320130020208012d02]⟩,⟨2,0x5e5195d57db8f4,0x1011012000111,[.raw 2 0x1d77fd5 8 0x135020c04013302]⟩,⟨2,0x33b252c7e3f7d44,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xae26ba5fa00a132,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0xd449dd3aa8267d0,0x1001020111000,[.raw 2 0x1f7f57f 33 0x136026e353734373237316e2b052a02ca240621481f321b32191c0f2c0e03d61b]⟩,⟨2,0x583abe57830cd48,0x110121000111,[.raw 2 0x35ddfd5 33 0x6e353734373237316e2b052a02ca240621481f321b32191c0f2c0e03d61b013602]⟩,⟨2,0x533e6a0f66b098e,0x1010210101100,[.raw 2 0x1df775f 8 0x12f020c04013702]⟩,⟨2,0x92d62ad7bb256ec,0x1011010200111,[.raw 2 0x1d77fd5 10 0x1350222020c06013302]⟩,⟨2,0x2493acec4ff647a,0x1001010121110,[.raw 2 0x1f77757 10 0x1360202020106013102]⟩,⟨2,0x5f9450395d8b24c,0x101201010011,[.raw 2 0x377ddf5 8 0x13702012f020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6991.length) := [(0x89d4d0ded9662b7c,0,54),(0x5362a001e4bea46,2,39),(0x259de75ff7acb294,12,16),(0x145cb2979a58ca3c,12,17),(0xbf2746d27bf48c8,12,22),(0x2032d74fd65031b0,12,43),(0x19dbb320fd346b364,12,50),(0x8515537dcd4a4dc,13,36),(0xf339672391eac8,14,20),(0x2e959b0376319a4c,14,36),(0x50e670fa6390ef38,14,48),(0x8e0b3e637665854,14,55),(0x464e7f3d81da584,15,36),(0x13b5baabba27733a,16,43),(0xfe0a8b4249b3e64,16,50),(0x1fb1c8becfe51a2,17,39),(0x873cd41fdbe748,18,35),(0x17d75c1ad8e5f3ec,18,52),(0x34db5600dcb4f5e4,18,54),(0x67c18d921d72c3e,19,43),(0x23ac7c97934cbfcc,19,50),(0x1845f394e7172dca,19,55),(0x6bd8d0da7eaa5aa,20,52),(0x1137a6eb5e562852,21,50),(0x41c75a741be068c,22,22),(0x10c3fc2af89d91a0,22,34),(0x3f7a4dbfe2548284,22,36),(0x445c256159b875ce,22,45),(0x11ff970d285fa4fa,22,49),(0x1a68e18ee661b9c4,22,52),(0x927a2a4ce28ae04,24,25),(0xdee2931b76330e,24,39),(0x3ba208d1c2d11fbc,24,46),(0x2eddf2f127d72694,24,51),(0x13bcedb3d76e5eb2,24,54),(0x16fa98410e8623a8,25,50),(0x1c46dc11fd23787a,25,55),(0x5636bd0e99ab684,26,36),(0x62dc2e0581d69c8,29,33),(0x23a1ac5b4677006,29,39),(0x621e2af082d9166,29,49),(0x28e31a4477f9fd8,29,52),(0x416284b169986a0,29,53),(0x160005f4b97d8dee,31,52),(0x3349291b1b21b890,32,36),(0x2e751b6d54d44a10,33,34),(0x106322c3ca596acc,33,50),(0x2f5a940353439724,35,48),(0xb714dcbd08e6cb98,35,55),(0x3a937f5dea9c71e,36,38),(0xb3c4f237e2767aa,36,39),(0x2381adc091967a54,36,50),(0x305008f8afe3dfa6,36,52),(0xa650f1bf06b78f,39,43),(0xe79e3e3ee5e581,39,49),(0x6b053118d0c525d,39,53),(0x72a17f69953a7036,43,43),(0x602ccacd89e8ad10,43,48),(0xe203642fbff27d1,43,55),(0x696374a730798e34,44,49),(0x6dcb7662dd4c0eb,45,48),(0x6f77ad9980deba17,47,47),(0xc95ffe9cbc47d228,48,49),(0x5af2f13b76d40c24,48,51),(0x32dfb8a825665119,48,52),(0x27e9a2c33f4ef631,48,54),(0xc88d180332adca7f,49,49),(0x5f5ac0af5310dfe7,49,50),(0xcec760c930906f05,50,50),(0x138c4c36b72de464,52,55),(0x87fb7a09fde9e62,53,54),(0x4c3dfea5207eb52d,53,55),(0xbbbaff3c93384a,55,55)]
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
theorem conclusion : AffineWireTree.Solves t6991 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6991

namespace W113Vega13.C00.N6994
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6994
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6994.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,31557,0x100100211100,[.raw 2 0x37dfd5f 30 0x12b023234323364311930012a042732246423322228191416320c019619]⟩,⟨2,70085,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x1df03,0x100100111200,[.raw 2 0x37df57f 8 0x12b020133020604]⟩,⟨2,41641,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,35889,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1a14a,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,4100,0x1011011200011,[.raw 2 0x1d75ff5 30 0x3234323364311930012a042732246423322228191416320c019619012b02]⟩,⟨2,0x1918d,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x318af,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,12264,0x102101111000,[.raw 2 0x37dd57f 10 0x130012c012b06013302]⟩,⟨2,83087,0x120101010001,[.raw 2 0x37dddfd 12 0x13102013501330130022308]⟩,⟨2,60661,0x110101020001,[.raw 2 0x35ddffd 16 0x13102013501330130012e012b02230c]⟩,⟨2,3459,0x1001010121110,[.raw 2 0x1f77757 16 0x13501330130012e012b02230c013102]⟩,⟨2,0x19cda,0x1021010101110,[.raw 2 0x1f77757 12 0x13501330130022308013102]⟩,⟨2,16391,0x1001201111000,[.raw 2 0x1f7d57f 12 0x130020133012c012b022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6994.length) := [(1599,0,0),(3028,0,1),(2488,0,2),(1089,0,3),(3463,0,4),(2393,0,5),(2233,0,6),(2199,0,7),(1848,0,8),(1839,0,9),(1463,0,10),(1891,0,11),(1115,0,12),(1656,1,1),(2956,1,2),(2549,1,3),(2538,1,4),(1632,1,5),(1401,1,6),(2719,1,7),(1959,1,8),(2103,1,9),(1977,1,10),(2969,1,11),(2652,1,12),(0xad75e,1,14),(0x70c37,1,31),(0xfedc9,1,36),(0x2a7c49,1,44),(0x65b6d,1,45),(0x94689,1,46),(0x99070,1,49),(0x2475c4,1,50),(1342,2,2),(2442,2,3),(2489,2,4),(2136,2,5),(893,2,6),(3449,2,7),(2505,2,8),(2529,2,9),(1563,2,10),(1769,2,11),(2457,2,12),(981,3,3),(1768,3,4),(3229,3,5),(1454,3,6),(3866,3,7),(3129,3,8),(3088,3,9),(1605,3,10),(663,3,11),(1952,3,12),(0x5772b,3,25),(1513,4,4),(2160,4,5),(3482,4,6),(764,4,7),(1336,4,8),(1393,4,9),(2500,4,10),(3246,4,11),(1708,4,12),(0x314df2,4,36),(1072,5,5),(1608,5,6),(2711,5,7),(2622,5,8),(2637,5,9),(2509,5,10),(2026,5,11),(3180,5,12),(1782,6,6),(1490,6,7),(2778,6,8),(2489,6,9),(3152,6,10),(2982,6,11),(1406,6,12),(0x48daa,6,52),(0x1b1ac,6,53),(1419,7,7),(2031,7,8),(2427,7,9),(2434,7,10),(2414,7,11),(3930,7,12),(1190,8,8),(2431,8,9),(2925,8,10),(2656,8,11),(3124,8,12),(1260,9,9),(2695,9,10),(2423,9,11),(3099,9,12),(1246,10,10),(2050,10,11),(1608,10,12),(0x46d114,10,36),(1229,11,11),(682,11,12),(984,12,12),(0x4fb5e,12,25),(0x10bf0c,12,43),(0xb3ea5,12,46),(0x51d74,13,52),(0x245df,14,50),(0x38576,14,52),(33037,15,52),(0x34433,17,43),(0x41c7c,18,35),(0x48c97,18,53),(0x1a419,19,35),(74836,19,47),(0x28b8e,19,50),(0x3d025,20,43),(87043,21,52),(0x82aad,25,48),(0x93a2e,25,51),(22203,25,53),(0x4365b,29,36),(0x2d48b,29,46),(0x200d5,32,36),(88954,32,43),(49443,33,50),(0x30bf2f,34,46),(0x8210a,34,47),(0x13b3aa,34,51),(0x36edb7,35,36),(748,35,39),(40125,35,42),(0x2b80a9,35,43),(0x137357,35,45),(0x7a342,35,50),(0xf85c2,35,51),(0x1cc136,35,52),(0x20f066,36,47),(0x8684a,36,48),(0x266061,36,51),(0x17722a,36,53),(20328,38,52),(14,39,39),(29483,39,43),(0x211cf,39,48),(0x2d07f,39,51),(4314,40,52),(237,42,51),(0xe7813,43,48),(0x5e752,44,48),(0x83420,44,51),(0xb1125,45,48),(0xd2ed6,45,51),(0x69032,45,52),(0x5fb8a,46,46),(0x4b676,46,48),(0x1744d9,47,52),(0xa3265,49,52),(0xf86f9,50,51),(0x46a81,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(270,![20,-6,-3,40,4,-10,19,-10,-18,-16,-11,23,40]),(982,![3,-7,-22,-26,25,-15,40,-30,-1,-7,15,27,-26]),(160,![21,40,20,-12,13,-16,-17,6,-15,-13,-18,17,-12]),(1098,![40,-25,-22,13,39,-36,-29,-3,0,-1,6,7,13]),(39040,![2,0,0,1,-1,4,-3,2,-2,-2,-1,-2,1]),(321,![10,-5,21,40,-33,0,14,-29,-19,-12,26,35,40])]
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
theorem conclusion : AffineWireTree.Solves t6994 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6994

namespace W113Vega13.C00.N6996
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6996
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6996.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2bc24757dfeadfba14a04,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x27d646b803a92533ccdaf6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xd4cb97326167149d34334,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020135020b020106]⟩,⟨2,0xb1df8a254c10cfbb0426c,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201330130012b06]⟩,⟨2,0x940251696fe991308c48,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xf59cf0458c420315fa58c,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x961b0dc7bc415e255f02a,0x1011011200011,[.raw 2 0x1d75ff5 32 0x323601af35019634192f012a0729022732230a1d0a193215321002de19012b02]⟩,⟨2,0x8294fbcc112730390228e,0x1011211000011,[.raw 2 0x1d75ff5 29 0xa35193428330f3105300f2e0f2d02275a24081d021804123719012b02]⟩,⟨2,0x13610fd0e1b5da7b6f576,0x110211000011,[.raw 2 0x35f5ff5 12 0x12c02240401330130012b06]⟩,⟨2,0x4f1813a72207d9fdc74f2,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x1407f4c488d069cf3e06d6,0x110110001112,[.raw 2 0x35d7f57 19 0xa320a24011d011b0118011401120a0f013502]⟩,⟨2,0x7147b2cf780ae5dd8281c,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0xff5521b5ac2f58653078,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x864d2faa99d35dd2ad0ca,0x1001021010011,[.raw 2 0x1f7ddf5 28 0x12e02323219314b2f192d192c4b2b012a0128022701260a10019617]⟩,⟨2,0x8aa509111e95f1457b798,0x110100121100,[.raw 2 0x35df75f 8 0x12b020a04012e02]⟩,⟨2,0x1ab8a92910c4e6c2c8f4a,0x1012010000111,[.raw 2 0x1df7fd5 10 0x133020130012c012b06]⟩,⟨2,0x543abadb5ef0e8dae14aa,0x1101001210011,[.raw 2 0x177ddf5 10 0x135020b020106012f02]⟩,⟨2,0x4d36cdf5c9d4d94de0080,0x1101001210001,[.raw 2 0x177ddfd 10 0x135020b04012f020104]⟩,⟨2,0x1f6c0dbfde0031ae2afef6,0x1010020001111,[.raw 2 0x1dfff55 23 0x1360205350a310a2f142e0a2d0a2c192b0127021d0f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6996.length) := [(0x63310c1ee0a0bc7bcc164,1,39),(0x8a9d2595f3746a9dd3b8c,1,42),(0x116c594f70e2510e3bf67c,2,39),(0xbf2bdf1c0f87c844b0ca4,13,13),(0x244331109f3aaa76cfcbe8,13,46),(0x29f4992beb9512a498520e,14,43),(0xc8afd39b4d3cb224856b8,14,50),(0x96ccd3ee6f73f4e2bd1ba,14,52),(0x1df389a121b667edf47f7c,15,43),(0xd35ae2d32e2e0f68def2c,15,54),(0x12e6a2174d3104c4b10c84,16,51),(0x3ab3492b3fad9b5091713a,18,43),(0x506bebee029f73b54a5cc,19,25),(0x1cd38a61575235a6f6e4f4,19,43),(0x3d51edc209a46fd2180108,19,53),(0x14a198ab29fcc10dd9a8c,20,20),(0x2fb600790317d2a7dc764,20,29),(0x323d1871cedccfa05eac26,20,47),(0x13a4f53ea5936ecdc63124,21,43),(0x6a77d6dfff331006e07d10,22,36),(0x4d554c2040e3bbd582aff4,22,46),(0x5f5a19619e3a5bcf471fc,23,29),(0x980db3945139799ff105e,23,53),(0x49adaa05cb6fcd30380ccc,24,34),(0x18588f4f21304e6dcd0ae4,24,45),(0x24887cfb8327299e4f0b0e,24,48),(0x13b12c78ea03889f9e7fe4,25,25),(0x766ffe1169a6ebe635c54,25,29),(0x135adb7c6cc3007a5c048e,25,53),(0x3f68e7b781186e01c4e29e,26,54),(0x1f05e48328190b9b48fae8,27,29),(0x37ad791219d28abd845c0,27,39),(0x2aa07f02aecc7d938635ca,27,52),(0x208401938c08f29183df54,27,54),(0x46b0ff9e313385cb619a4,28,52),(0x341ba442ec58956144d64,29,29),(0x12854ccd53c624a0695b8c,29,30),(0x1ff218088993fa3afa01fc,29,31),(0x1332b081c30ec274ada40,29,38),(0x2c28495826f49bb323aba,29,41),(0x245e789bda1857a9658256,29,47),(0x26db9c522f5d2d907e0e60,29,52),(0x1f838f02c93223d275ceea,30,54),(0x1ad042123747964cc03b90,31,34),(0x1c2752ee634e4730e7450c,31,35),(0xd8fc918db0073b88ab46c,31,51),(0x14b16cc183ca7bb55c53a0,31,53),(0x1f9662ca618c27648ffa28,32,36),(0x2504f046efbb42d49be8,33,39),(0x22bbdcdb2fcf8c58b331d2,33,43),(0x42673abb77736bbe178ef0,35,46),(0x703844f1a5978cfd69fe0,36,39),(0x9a12feb676239d9d3d3b0,38,43),(0x31f3a20ff8ab67393cfac,38,48),(0xed09a8052f21f749c8f9c,38,52),(0x12ae6172d703e52c3cfc9,38,54),(0x9419f0c7ea9cd35ce999,39,39),(0x1a9e1d67d763350b4fdae0,39,43),(0x9a47be5234185345784ba,39,46),(0x3b019c837c9b606bc8443,39,51),(0x10d8aecb65ee61cd5bfaf4,39,53),(0xc610e0d83aa5c93f55315,39,54),(0xf6f371adee9f6abdf800,40,48),(0x6c84d496f1964908e24b,40,49),(0x6e4cf2d685023e9187943,40,54),(0xa2e520ee29295feb42682,41,43),(0x5ac541292aa1f8c77f9fb,41,53),(0x5229f2f3e85e6ca345b87,41,54),(0x3a67c4d9cdb5e6a76e779,42,43),(0x495e893d8df2ca60ce40e,42,51),(0x7b3e7681c6d6d70a9a201e,44,52),(0xbbbf10760fde261abc5a40,47,47),(0x1345e5129ba31f0d3546f,52,52)]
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
theorem conclusion : AffineWireTree.Solves t6996 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6996

namespace W113Vega13.C00.N6998
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6998
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6998.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,66606,0x100200111100,[.raw 2 0x37ff55f 35 0x12b021936193501c83402de337d3164307d2e7d2d012a0e2705bc24321d1e1203c21b]⟩,⟨2,33856,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x37313,0x100100111200,[.raw 2 0x37df57f 8 0x12b020133020604]⟩,⟨2,75657,0x1011011200011,[.raw 2 0x1d75ff5 34 0x2933501fa3432333231192f012a0729022732230a1d1e1946156e1003f41b012b02]⟩,⟨2,0x1c586,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x251b6,0x1101201010011,[.raw 2 0x177ddf5 12 0x13701360133022408012f02]⟩,⟨2,0x29750,0x10210101100,[.raw 2 0x3df775f 12 0x12f02013701360133022408]⟩,⟨2,19086,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,29127,0x10110201110,[.raw 2 0x3dd7f57 10 0x12f0201040135020b04]⟩,⟨2,86257,0x210010001111,[.raw 2 0x3df7f55 8 0x132020136020c04]⟩,⟨2,7563,0x110020001111,[.raw 2 0x35fff55 12 0x132020136012f012e020c08]⟩,⟨2,17880,0x1012010001111,[.raw 2 0x1df7f55 10 0x1330132013006013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6998.length) := [(3869,0,0),(7647,0,1),(7579,0,2),(7683,0,3),(7580,0,4),(7477,0,5),(7624,0,6),(7373,0,7),(7702,0,8),(7791,0,9),(7605,0,10),(7538,0,11),(7728,0,12),(3420,1,1),(6819,1,2),(7898,1,3),(8319,1,4),(7460,1,5),(6841,1,6),(8527,1,7),(7065,1,8),(7060,1,9),(7821,1,10),(7643,1,11),(7855,1,12),(0x41ebf,1,18),(73366,1,39),(5739,1,42),(0x7e81a,1,45),(84953,1,47),(0x41297,1,50),(0x594f2,1,53),(3430,2,2),(7866,2,3),(8317,2,4),(7482,2,5),(6839,2,6),(8604,2,7),(7071,2,8),(7014,2,9),(7866,2,10),(7679,2,11),(7819,2,12),(3862,3,3),(7267,3,4),(7536,3,5),(7861,3,6),(6814,3,7),(8117,3,8),(8066,3,9),(7548,3,10),(7593,3,11),(7695,3,12),(3464,4,4),(7769,4,5),(8372,4,6),(6803,4,7),(8008,4,8),(8089,4,9),(7337,4,10),(7546,4,11),(7342,4,12),(0x33fb4,4,53),(3839,5,5),(7459,5,6),(8108,5,7),(7313,5,8),(7276,5,9),(7644,5,10),(7657,5,11),(7491,5,12),(0x84cda,5,52),(3395,6,6),(8605,6,7),(7035,6,8),(7002,6,9),(7869,6,10),(7626,6,11),(7842,6,12),(3517,7,7),(7809,7,8),(7752,7,9),(7048,7,10),(7625,7,11),(6817,7,12),(0x22adee,7,52),(3795,8,8),(7574,8,9),(7903,8,10),(7584,8,11),(8086,8,12),(3783,9,9),(7910,9,10),(7575,9,11),(8085,9,12),(3715,10,10),(7615,10,11),(7585,10,12),(3811,11,11),(7558,11,12),(3861,12,12),(0x11eb6b,13,36),(63776,13,43),(0x3ce43,13,51),(0x58102,13,52),(0x2ea04,14,36),(0x67898,14,51),(0x4016d,15,36),(0xf3e50,15,43),(94677,15,52),(0x7ef2a,16,51),(0x1e187,17,43),(0x1a7e7,18,46),(0x453cb,18,51),(0x8d5ea,19,36),(0x1fdf1,19,51),(0x81549,19,53),(0xa8c42,20,36),(0x783e1,21,52),(0xd289c,22,36),(93757,23,52),(0x4909c,24,53),(0x50334,25,43),(87030,25,53),(0x30f50,26,52),(99656,28,36),(29920,29,29),(62008,29,33),(0x36357,29,36),(4261,29,49),(408,29,53),(0x23a83,29,55),(75318,30,43),(0x1b6df,30,52),(51665,30,53),(49465,31,53),(0x4a9cb,32,36),(70721,32,43),(0x31a91,32,52),(0x5b3ea,33,36),(0x3f6c1,33,44),(0x2ab0d,33,45),(24494,33,50),(12092,33,53),(0x4caafb,34,46),(44757,35,43),(0x1a102,35,52),(81549,36,51),(0x1f028d,36,55),(15219,37,43),(50492,38,52),(27040,39,43),(59358,39,46),(66815,39,51),(0x556c9,45,48),(0x16dc90,45,51),(0x8b61c,46,49),(0x36e6e,46,50),(0xe72ca,46,51),(0x22007,46,53),(20871,47,52),(0x1a547,48,48),(0x47882,48,55),(52137,50,50),(0x22ecb7,51,55),(0x14e48f,54,55),(0x1cbecf,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(159,![11,-1,-2,22,-5,-15,-2,-40,28,28,7,-3,22]),(0x1d1e9,![0,3,3,-1,-3,1,3,-4,2,2,-1,0,-1]),(340,![1,-30,-31,11,29,-7,-31,40,-22,-22,12,1,11])]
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
theorem conclusion : AffineWireTree.Solves t6998 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N6998

namespace W113Vega13.C00.N7002
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7002
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7002.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x31c8d,0x10210101100,[.raw 2 0x3df775f 8 0x12f02013a020104]⟩,⟨2,0x2792b,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x200a4,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,71291,0x1011011200011,[.raw 2 0x1d75ff5 33 0x193702de3502ac3419331931192c092901270a1d14196415018c1004d819012b02]⟩,⟨2,50796,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,9920,0x1011211000011,[.raw 2 0x1d75ff5 38 0x3c23a7d37323506d234089a334b3103db3001c82e062a152917270f9e24321d0ca71b012b02]⟩,⟨2,9407,0x10210101110,[.raw 2 0x3df7757 8 0x12f020104013a02]⟩,⟨2,0x2d869,0x1101201010001,[.raw 2 0x177ddfd 8 0x13a02012f020104]⟩,⟨2,67996,0x110102010001,[.raw 2 0x35dfdfd 8 0x131020138020104]⟩,⟨2,13786,0x210010001111,[.raw 2 0x3df7f55 8 0x132020136020c04]⟩,⟨2,93088,0x1201101110000,[.raw 2 0x1f5d5ff 8 0x136020c04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7002.length) := [(7492,0,0),(15265,0,1),(15716,0,2),(14791,0,3),(15167,0,4),(15935,0,5),(15797,0,6),(15465,0,7),(15019,0,8),(14744,0,9),(15577,0,10),(14884,0,11),(14811,0,12),(0x2ca824,1,1),(15315,1,2),(15308,1,3),(15424,1,4),(15422,1,5),(15264,1,6),(15400,1,7),(15308,1,8),(15187,1,9),(15326,1,10),(15275,1,11),(15304,1,12),(0x2ac46,1,33),(0x2a67b0,1,36),(0xb630d,1,46),(0x9a3eb,1,48),(0x1612c8,1,53),(7035,2,2),(15995,2,3),(16083,2,4),(14894,2,5),(14221,2,6),(15678,2,7),(15663,2,8),(15511,2,9),(15369,2,10),(15562,2,11),(15968,2,12),(0xf0426,2,52),(7381,3,3),(14834,3,4),(16025,3,5),(16024,3,6),(15557,3,7),(14884,3,8),(14836,3,9),(15452,3,10),(14801,3,11),(0x143e93,3,12),(0x1e9fd9,3,50),(0x297f8,3,53),(7466,4,4),(15532,4,5),(16086,4,6),(15070,4,7),(15099,4,8),(15198,4,9),(15350,4,10),(15159,4,11),(14816,4,12),(0xc2503,4,50),(7110,5,5),(14802,5,6),(14802,5,7),(15978,5,8),(16368,5,9),(14964,5,10),(16237,5,11),(16092,5,12),(7082,6,6),(15518,6,7),(15681,6,8),(15582,6,9),(15378,6,10),(15603,6,11),(16008,6,12),(0x3d5150,6,43),(0x3744fe,6,52),(7454,7,7),(15595,7,8),(15911,7,9),(15080,7,10),(15817,7,11),(15480,7,12),(7454,8,8),(14772,8,9),(15481,8,10),(14790,8,11),(14905,8,12),(7233,9,9),(15666,9,10),(14493,9,11),(14857,9,12),(7584,10,10),(15611,10,11),(15460,10,12),(0x6fad36,10,36),(7282,11,11),(14825,11,12),(7416,12,12),(0x71394,12,51),(0x36e1b7,12,53),(6857,13,43),(0x59433,13,52),(0x1d4c9,14,43),(0x354ba,16,43),(0x84820,17,53),(52727,19,53),(33688,20,57),(17719,21,52),(22342,23,57),(0x3a599,25,43),(0x4bddd,25,52),(0x51104,26,43),(43842,26,52),(0x40c26,26,53),(0x4a19e,28,57),(0x1e259,29,33),(0x1901f,29,36),(5612,29,39),(0x8f394,29,53),(51292,29,56),(0x2a6a7,30,43),(0x4ba54,30,57),(52581,32,36),(0x3a5e6,32,52),(18331,33,39),(34941,33,53),(0x3f989,33,58),(922,34,50),(0x1ffdc1,34,56),(0x19603e,34,57),(0x2abe80,35,36),(0x2ab494,35,43),(0xfda3e,35,51),(0x2c164f,36,43),(0x499ef,36,49),(0x9e2ad,36,51),(7498,38,52),(13230,38,57),(74183,39,51),(19279,40,51),(5924,40,57),(6798,41,57),(0x37c87,44,57),(88405,46,50),(0x2ac0be,46,51),(0x2d10c,48,58),(0x190b27,49,50),(0x5f3d5,49,51),(0x603bb,50,50),(0x1c1f27,50,51),(0xc02ac,50,53),(0xd9712,51,53),(0x24e74,51,58),(0x2c94e,52,55),(0xe4a87,52,56),(0x79ca2,52,57),(0xa20e0,53,53),(0x198bdd,53,58),(0x3ba9e,55,55),(0x58bf1,55,56),(0x39229,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(922,![6,4,40,-6,-24,-22,36,-34,7,29,-18,22,-6]),(33012,![3,0,-3,3,2,-4,-3,-1,2,3,-1,3,3]),(185,![26,1,-31,30,21,-40,-33,-12,24,31,-9,30,30])]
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
theorem conclusion : AffineWireTree.Solves t7002 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7002

namespace W113Vega13.C00.N7003
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7003.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x113afc21afa31bc8ff8f2,0x1021010101110,[.raw 2 0x1f77757 25 0x193a23331930142b01270a230a220416080d14033215013102]⟩,⟨2,0x1d8ced6814afdf9c47fa,0x1110010001112,[.raw 2 0x15f7f57 18 0x132020c040136013501340133012b02240c]⟩,⟨2,0x22c9b77b378681ee08370,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x2391dd719f49c970aef66,0x110210000111,[.raw 2 0x35f7fd5 12 0x133012c012b022408013002]⟩,⟨2,0x262c5dbf290e30c6c37b0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1ad678da3468906525d42,0x100200111100,[.raw 2 0x37ff55f 29 0x12b020537053519342d330f310a30142e0f2d02275a24081d06123c19]⟩,⟨2,0x1f64c84ee626f08f23898,0x100100121100,[.raw 2 0x37df75f 29 0x12b02553a32353c335531233001872e0128012614211e142c0d01dc17]⟩,⟨2,0x243540b944e4c24577694,0x1100100112100,[.raw 2 0x17df5df 8 0x12b020c04013402]⟩,⟨2,0x39fb6ba0163449f4b3da2,0x10010201110,[.raw 2 0x3df7f57 24 0x13a0201af3102932d0b2a0429282146136e126e1105d511]⟩,⟨2,0x16704527a2330089d4bd2,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x39d644762773cd485322,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x14fe77a3d0961a44fe634,0x210010001111,[.raw 2 0x3df7f55 8 0x132020136020c04]⟩,⟨2,0x1ba553c4cf72e5e4895e,0x1002101111000,[.raw 2 0x1fdd57f 10 0x130020133012c012b06]⟩,⟨2,0x2ed29da1ce76a071dcf90,0x110020001111,[.raw 2 0x35fff55 36 0x1320201af3701af364b35643002de2e192d032903280727072602de241e193c1804d81b]⟩,⟨2,0x1f9ff3ce699cb25ff974c,0x120010001111,[.raw 2 0x37f7f55 16 0x13202013a0136013301310130020c0c]⟩,⟨2,0x19ecda114af74a6a7b758,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020135020b020106]⟩,⟨2,0x36e828954c8426b3f3e30,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1330130012b06012c02]⟩,⟨2,0x2d467513a4901c36e406,0x1011011000211,[.raw 2 0x1d75ff5 33 0x53a41380a3714350534018c333c31462e03270a241e211415060e01d21b012b02]⟩,⟨2,0x18facdeecd45f40f9e462,0x1011011002011,[.raw 2 0x1d75ff5 8 0x134020c04012b02]⟩,⟨2,0x5a1c4bf13703aa9d71f58,0x120101010001,[.raw 2 0x37dddfd 25 0x13102193a23331930142b01270a230a220416080d14033215]⟩,⟨2,0x22e4f2a5082db9dbff144,0x110101020001,[.raw 2 0x35ddffd 29 0x13102193a05351e3314301e2e052d372b0127041a080d14030a012d19]⟩,⟨2,0xa7e520c787ce2c5c704a,0x1012010000111,[.raw 2 0x1df7fd5 10 0x133020130012c012b06]⟩,⟨2,0xdb436638833e4f006f1c,0x110102010001,[.raw 2 0x35dfdfd 8 0x131020138020104]⟩,⟨2,0x17827f1d98542203696c0,0x1001010210001,[.raw 2 0x1f77dfd 34 0x12d0202933a02ac357d32323101af2b022a172701fa246e21321d1413141203c219]⟩,⟨2,0x16c280c05546af1647dee,0x101101210001,[.raw 2 0x375ddfd 32 0x37390f370a3619350a310a2d0f2c502b032a0a1d0c1c1812018719013a020c04]⟩,⟨2,0x15014e05af5f4d099f32,0x1021101110000,[.raw 2 0x1f5d5ff 16 0x13a0136013301310130020c0c013202]⟩,⟨2,0x3453c39f12b8eaf329d44,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x37ea17f56f4695cfcd7e,0x101021010011,[.raw 2 0x377ddf5 12 0x12e012c012b06012f020c04]⟩,⟨2,0xc3b5e2d0b92dab429108,0x10110001112,[.raw 2 0x3dd7f57 14 0x1340133012b0224080135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7003.length) := [(0x12e2dc763e07c75ca1f48,1,42),(0x2b4e745da85b8d7efe38e,3,38),(0x3728faa930fbac5c0f2ec,13,29),(0xe9a1fe46c2241a8476772,13,50),(0x5393840d170adb36915a4,14,14),(0x1e76c395dedc1fa968a0c,14,18),(0x3064db9a193c2d38f79c0,14,50),(0x4d25c6b14d261213f0c66,15,50),(0x2eca612ccddb82565504c,16,33),(0x555ce7159d98bb1aad1aa,16,51),(0x7dc6a516a46a6314c98e,17,39),(0xb87d8b386d0e60cb71c72,17,43),(0x2e61c4d0e31999c747cba,18,53),(0x1e971720b98c5210f4e1c,18,56),(0x4f208fcffad4b246bc420,19,46),(0x11720869dc6cc8d3b8a74c,20,36),(0xc8c58f36659df8b0a02d4,20,55),(0x1dedc0e3b5c4ed32c35e2,20,57),(0xaaa8e71620ad5f901c106,20,58),(0x379ff8c97f3da6c9c5136,21,46),(0x646a4bd9e6cfa694c7e76,21,57),(0x44f61cc8fa53ff7d6fad6,22,45),(0xa5638d8d9f16abe1e419e,22,46),(0x53c43da07a55ac7d76f8,22,57),(0xe27ed679517c4c322316,23,53),(0x1a40e33373fb0b95cf0c2,24,48),(0x3302be541c025077f84ac,25,46),(0x1a2f6eaa897a919ebeabe,25,51),(0x4ace6758c9ce7aaaf7404,25,57),(0x1f157742bc2d9c3b70fbc,26,36),(0x38cb6669ec0533233fb58,29,31),(0xb2d4204cf70568e4c4aa,29,39),(0xb1597e8af1ccff7d4c9f0,29,49),(0x703159c62aff02b127b1a,29,57),(0x2bf6ba6f9d9efc6ea65f6,31,51),(0x133d7065393fa8e9c4b338,31,58),(0x10bba3e3ae60cdc817df10,32,36),(0xa4cad443bfe25cb1e67ac,33,36),(0x65476d48769e051513ca,33,39),(0x10808d3883ba26a319132,33,46),(0x53373f0f875b7cc1fcde2,36,38),(0x1c0e4ad20cfcd5f989e02,36,41),(0x900097b565280cb4443f,38,43),(0x2bed0c65d7aed47ea0672,38,48),(0x9ea5435131b8f3245b06,38,49),(0x1cc019355ceafd5cfea89,38,52),(0x1018e6b4f9c8906f5e55,39,39),(0x1e20ebcf83effe60d86e5,39,43),(0xa3f3ed39cfd297090ad0,39,48),(0x4ada346f703c43ae191ec,39,51),(0x14c31569563c4fa4faf55,39,53),(0xfe997ad96ece1ba2a496,39,56),(0x189137188f028ca08f806,40,50),(0xd0e31c1eecd31aad1136,40,51),(0xa9f9886c7b1270adad0e,40,52),(0x189db9bf4f5dcee1e9881,40,53),(0x102c4aab25a902be56a38,41,57),(0x9c3f26987ea21353939,41,58),(0x11ecdabc1b4180eb73533,42,43),(0xc6e6430381f82708fe04,42,53),(0x17f08249de507ff805016,42,58),(0x76629114a93c34506efda,52,55)]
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
theorem conclusion : AffineWireTree.Solves t7003 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7003

namespace W113Vega13.C00.N7006
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7006.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0xa175e132b05a21b0d361388,0x20110101100,[.raw 2 0x3fd775f 10 0x12f02013a020c020106]⟩,⟨2,0xeed5444f7e873a51940c7e6,0x1020110101100,[.raw 2 0x1fd775f 10 0x12f020c04013a020104]⟩,⟨2,0x8dfa417ac2b3e7e5e4c3f2e,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1330130012b06012c02]⟩,⟨2,0x38c00f892addc6a0bae5838,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x466d58dcf4d0987ad5e74cc,0x100100121100,[.raw 2 0x37df75f 25 0x12b02053b05340f3305310530052e0a2404200219040d1415]⟩,⟨2,0xf0447f3906730d9e94267c6,0x100100111200,[.raw 2 0x37df57f 31 0x12b02143805370a35053432330f31192e01270a240a2102200615040e4b1b]⟩,⟨2,0x7ed00b687c79acfe73c167e,0x100200111100,[.raw 2 0x37ff55f 29 0x12b020537053519342d330f310a30142e0f2d02275a24081d06123c19]⟩,⟨2,0x299b4a9bf162c0a720c0580,0x100100211100,[.raw 2 0x37dfd5f 33 0x12b02193702de3502ac3419331931192c092901270a1d14196415018c1004d819]⟩,⟨2,0x54e9360f3a129ae6f4698de,0x1000110121100,[.raw 2 0x1fd775f 14 0x12f012e012b020c08013a020104]⟩,⟨2,0x48e87e87df169c1cc7131de,0x1100100121100,[.raw 2 0x17df75f 33 0x12b020c040a3b0a3a14370f3405330532192e02210620061d021a0219020d281b]⟩,⟨2,0x138a6ff7e1608466f551360,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020135020b020106]⟩,⟨2,0xac53dade518aa86173ad2ec,0x210010001111,[.raw 2 0x3df7f55 8 0x132020136020c04]⟩,⟨2,0xadebfc117fc64e4e8f9082a,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x210bd008b2afbdbfd90d4bfc,0x120101010001,[.raw 2 0x37dddfd 29 0x13102233b0a3905380a342d33052b012714230c20061604140a014b19]⟩,⟨2,0xa5c53063867285fe9522daa,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x18037c4bd084f1deb585ce2e,0x110020001111,[.raw 2 0x35fff55 36 0x1320201af3701af364b35643002de2e192d032903280727072602de241e193c1804d81b]⟩,⟨2,0x44978d5b48a0b947fac1d64,0x1201101110000,[.raw 2 0x1f5d5ff 8 0x136020c04013202]⟩,⟨2,0x54c0572873a8bb3fc724e00,0x1021010101110,[.raw 2 0x1f77757 29 0x233b0a3905380a342d33052b012714230c20061604140a014b19013102]⟩,⟨2,0x83f0c5d605469e6788f97dc,0x1001010121100,[.raw 2 0x1f7775f 23 0x13b013a01380133012f012e022b020c02110131020104]⟩,⟨2,0xbdb93fb5b7008559270a2c4,0x1101001210001,[.raw 2 0x177ddfd 10 0x135020b04012f020104]⟩,⟨2,0xb785be8f7566f943cdc2c5a,0x1011011020011,[.raw 2 0x1d75ff5 25 0x53b05340f3305310530052e0a2404200219040d1415012b02]⟩,⟨2,0x95ac1eea2edde09b600466c,0x1011011200011,[.raw 2 0x1d75ff5 33 0x193702de3502ac3419331931192c092901270a1d14196415018c1004d819012b02]⟩,⟨2,0x4ad4ceec87d045e63fd469a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x15ecbda33793d46a2b6b9c3c,0x1012010000111,[.raw 2 0x1df7fd5 27 0x13302053b053a2336233405310f30052e372b01270812040d4b17]⟩,⟨2,0x10090f18ecc4f74467f8774,0x1101001210011,[.raw 2 0x177ddf5 10 0x135020b020106012f02]⟩,⟨2,0x39ec765183be8e789fc4f32,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x13502053b1e32052f1e2b01290a220e1e021d021b0a1404104b17]⟩,⟨2,0x2590149de306a8735277a,0x1001001110002,[.raw 2 0x1f7d5ff 19 0x135020a320a24011d011b0118011401120a0f]⟩,⟨2,0xc9f1e665ce4c0231e6df7fe,0x121001010011,[.raw 2 0x377ddf5 10 0x13a020104012f020c04]⟩,⟨2,0x4dcdbbf9ff35f1fc4619326,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x9341a866507868852b82c74,0x1001020111010,[.raw 2 0x1f7f577 16 0x13b02013801330131012c012b02240c]⟩,⟨2,0x6265c2e054fca1bd7bf48c,0x1001010121010,[.raw 2 0x1f77777 19 0x13b02053705350a31052b04210218040e0f0f]⟩,⟨2,0x5b127fbf0c03bd4fe12e7c0,0x1011210001,[.raw 2 0x3f75dfd 29 0xa3a05380a37053605350a34052e0a2d0f2b041f061919170139020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7006.length) := [(0x1288299ee324f3c277a838c2,1,42),(0x4d3e0452f704c0e13a03fe70,13,50),(0x399881ac62e2c22bd10724fc,14,50),(0x36eb31674b748339c65edb4a,14,51),(0x1fa3f4a0b217e22c0f291536,15,50),(0xdb78c3d86fa2d8505b27fba,15,57),(0x597da1aeed277a59d23f6bae,16,51),(0xa40dd112b47579d3fe7132a,17,56),(0x457cd244a142b3d58c541a,18,59),(0x1aa85213d61323c4d3deaf26,19,59),(0x1867c682522e80e9497d2f10,20,36),(0x434829abdc06dcef620e88c4,20,55),(0x38fb6dafa0ce57c78ffa3b14,21,52),(0x5ce058997ed52dd7df6af50,21,53),(0xaa67f26f54b9f9072580e5f0,22,36),(0x49a784ff5d21728a3ce1f0a0,22,46),(0x135eccdd83f6b13e3b939c04,22,50),(0x2dcd0548473cd992c7d840c8,22,55),(0x475d7facf45e93a00b0b0de8,23,53),(0x4b08567e30ff8371d048742a,23,59),(0x1233364a1b6686362d3c0a38,24,59),(0x5554c3e7970ab7a319eee33a,25,51),(0x111ed374f7550dd003b39958,26,53),(0xe72b6c73db7c195b241302c,29,29),(0x23ca8180f051c4fcc56773a,29,39),(0x40ec8a7c76575ebf69e4136,29,44),(0x71e314920ff5ccbbbe7a3594,29,46),(0x23a0b38cde588d85ac119464,29,49),(0x3a713980030df58a0662c64e,29,54),(0xb1428adc488034a67daf3ad0,32,36),(0xb0b713340ba7f751beab396,32,52),(0x893d12d76d8d02619c1594,32,56),(0x1f9094ac93ff2e3050ef0ee,33,39),(0x110f7bfd37f256f2b9a6e8e0,33,49),(0x102a6e352f4ecf7aa31d78da,36,38),(0x9ba0c1cfb9559165529d154,36,39),(0x103159794f9b5e83a564d26a,36,41),(0x7dbb3bcc99eff957b19c928,38,43),(0x51c4959efac46b92f621cb0,38,46),(0x212bd6933dd1c6efd27b91d,38,48),(0x753c5dbe983a483b1a8ce59,38,52),(0xd4e6f40f55a0b9d421c8de2,38,53),(0x614650ed15138d95e363f8,39,39),(0x12c9c844b7e5d9f5471dc45d,39,43),(0x2452a59e17d405d43f4a5b9,39,48),(0x165ae6392f5e1c18b6595750,39,51),(0x4724f0de0e217f4bccced45,39,52),(0xaee6955be4846bb7d35a5aa,39,56),(0x5966d29ddabe79e3e8d4f2,40,46),(0xab2b43535d04036ebf00ece,40,50),(0x29c6dad629057bf4bacc529,40,53),(0x1257f71ff1ad5f152cac38f,40,59),(0x9c7353c53a86e674c1cddbe,41,52),(0xd0af3531e95b59892ff150c,42,53),(0x18264f9b54ef4caab0fdf65,42,59),(0x753c6af6689155a903c59400,52,52),(0x6cd9220b082eeb4715ec5189,52,55),(0x469c9e1a57891423a7631aa4,52,58),(0x5ba46a3950bb1c0b2918112c,55,55),(0x52cc3c017a59dcdd08aab9d,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t7006 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7006

namespace W113Vega13.C00.N7007
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7007
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7007.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x87548bbe03bb6e14fa,0x20110101100,[.raw 2 0x3fd775f 10 0x12f02013a020c020106]⟩,⟨2,0x31d9f59067f7268a4cc,0x1020110101100,[.raw 2 0x1fd775f 10 0x12f020c04013a020104]⟩,⟨2,0x55fde978648687c89c,0x1000110121100,[.raw 2 0x1fd775f 14 0x12f012e012b020c08013a020104]⟩,⟨2,0x5785515b251c447935e,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020135020b020106]⟩,⟨2,0x3178848e86d10ca04b4,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x3000f24b3c9b364cc98,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1ccd0a5751483dfbc2c,0x100200111100,[.raw 2 0x37ff55f 33 0x12b02323b32350196340293334b307d2e642d03280c27058a24461d0a12039019]⟩,⟨2,0x2453c026007aee9ccd,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x377303df93b29092991,0x121001010011,[.raw 2 0x377ddf5 10 0x13a020104012f020c04]⟩,⟨2,0x38696af3e02479ed341,0x1121001010011,[.raw 2 0x177ddf5 10 0x13a020c020106012f02]⟩,⟨2,0x48d3a731f34c9fcdd2a,0x121001010001,[.raw 2 0x377ddfd 10 0x13a02012f020c020106]⟩,⟨2,0x159d506c3bdfe638e6e,0x1011011002011,[.raw 2 0x1d75ff5 8 0x134020c04012b02]⟩,⟨2,0x27b002955e1607be263,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1f8b1eb8f15ddb11f0e,0x1011011200011,[.raw 2 0x1d75ff5 33 0x193702de3502ac3419331931192c092901270a1d14196415018c1004d819012b02]⟩,⟨2,0x5a7f8eb31bd4435b6be,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d02013b0203020106]⟩,⟨2,0x3bb9c57a63d0ecf25a2,0x1001010111002,[.raw 2 0x1f7757f 10 0x12d020304013b020104]⟩,⟨2,0x21b7dccccfa8afaf7fc,0x110101001112,[.raw 2 0x35ddf57 10 0x13b0203020106012d02]⟩,⟨2,0x17bc677a92f0f9a99f4,0x10110201110,[.raw 2 0x3dd7f57 10 0x12f0201040135020b04]⟩,⟨2,0x2c1404f32ed293e80c,0x210010001111,[.raw 2 0x3df7f55 8 0x132020136020c04]⟩,⟨2,0x2c6a6cb7dc45b35bd9c,0x110020001111,[.raw 2 0x35fff55 36 0x1320201af3701af364b35643002de2e192d032903280727072602de241e193c1804d81b]⟩,⟨2,0x37542904f51f3e2cd6e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x2b3a2ad8673bc77d912,0x110010001112,[.raw 2 0x35f7f57 21 0x13202053b0f350a24021d02180217021402131411]⟩,⟨2,0x1364f9951185481d870,0x1012010000111,[.raw 2 0x1df7fd5 8 0x133020136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7007.length) := [(0x221fe8e050e6f716ed08,1,24),(0x2506d0f799c80346a1a,1,38),(0x44cb576baa8aa3ba292,1,39),(0x49519453176daf46f62,1,42),(0x2b7d07e3f096ba02780,13,36),(0x5a8752ddcbfd751c7f4,13,46),(0x10357879497dfbef6f74,13,50),(0x6067705e5b3cb415b3e,14,46),(0x7dd0d6ce43f8afdf98c,14,51),(0x70e6eeef2b3498862b2,15,50),(0x1311669a1c780239360c,15,57),(0x3fba853c17b61965046c,16,36),(0x119482500fe5220933c0,16,53),(0xe557e6f52f18f507ccc,17,43),(0x14210934da441e76eac6,17,46),(0x4afc8e862efa921071c,18,46),(0xc1074d8789f235c176,18,51),(0x6c70383554cf80ac596,19,51),(0xb3bf0ab5792fabb7a7a,20,52),(0x16bc7706d47715c158ac,22,36),(0x1250987aeb88d5ed89c8,22,46),(0x4a3041985010f0e5862,22,50),(0x5d93f92470927b60364,23,53),(0x2f7b1136eff8023e9464,24,53),(0xd53ebca7538245866b2,24,57),(0x12266dfa94affc69b68,25,25),(0x621fdb576dd6c183738,25,34),(0x77c85fd8f8a84eff2f4,25,35),(0x9eeb061c03ad48e39b8,25,53),(0x16a56737d1193f5e08f6,26,50),(0x274b2229616bc4feb74,27,51),(0x59e567fa11112b7db28,29,29),(0x1ba1242e8cb123afb2c,29,33),(0x210b367e549cefc21336,29,43),(0x2a643c1cd925c634ecb4,29,46),(0xab94f46d035be3453dc,29,51),(0xdee615bd7e2ac623eee,29,59),(0xd3d782744812940b86,31,51),(0xaf4f02f3ec8731e75a0,31,52),(0x967d943649d871e05fc,31,57),(0x77613fb319b5ff98b8,32,36),(0x525e4ec4ab53b013a2,33,39),(0x1e73ece0fbd7fb25e8e,33,46),(0x6ecfe28f4eb9d577da6,33,52),(0x933145795ba380494f0,33,58),(0x9e781f1bc71b6c75044,33,59),(0x5e401a80cfd90476c78,34,55),(0x1c27da4c96e80b2d40b,38,43),(0x2df074a36f43be930d6,38,52),(0x2fcee1ee37e0f757d0e,39,43),(0xb0a13251eb0e842e00,39,46),(0x110d5b4b039cb3cdc8b,39,48),(0x36d733d01079edd4cbd,39,51),(0x7e1e9962163e455a55,39,55),(0x15ccdaebca75f53cd2d,39,56),(0x137e2da2cc033843cfb,39,59),(0x6768178eec3b9b9345,40,52),(0x7a024636afa3a4c10e,40,53),(0x22823cf00da63e817bc,41,52),(0x2dfaae167b48ead234b,41,53),(0xdc4a870fabfdc7e95a,43,58),(0x6301116f67b32d881d0,47,52),(0x204c51221d665d4e09c4,48,58),(0x32e02e093b350b4e7b7,51,59),(0xffe0e0111955caf9f27,52,52),(0x1d91c413073b8ae42c00,52,55),(0x1ddf8d80588da21f66a0,55,55),(0x45835d5da5403df3b87,58,59),(0x853340348ffede6ebcd,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t7007 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7007

namespace W113Vega13.C00.N7008
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7008
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7008.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1c18448afdf0fae0ea018,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x2b3f7e259c71511b6f7a,0x100100111200,[.raw 2 0x37df57f 29 0x12b0214380a370a3505342d330f31192e01270c210615040e0a0c4b19]⟩,⟨2,0x2a618cc147cddc3ec2626,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x10b90b256e74e08ffe8ec,0x100200111100,[.raw 2 0x37ff55f 29 0x12b022d3a0537053519342d333c310a30142e0f2d0227081d06123c19]⟩,⟨2,0x4b6e64cbe559679a22d4,0x1011011200011,[.raw 2 0x1d75ff5 33 0x193702de3502ac3419331931192c092901270a1d14196415018c1004d819012b02]⟩,⟨2,0xd60d4861d9647c268bd2,0x1011211000011,[.raw 2 0x1d75ff5 29 0x2d3a0537053519342d333c310a30142e0f2d0227081d06123c19012b02]⟩,⟨2,0x9c9d4b3376235cb318ce,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x17b10d032b41201a55f82,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xe1f5b2a9498f40168640,0x1000210101110,[.raw 2 0x1ff7757 27 0x13a0205390538053405330f31052d052c052b061d021802111417]⟩,⟨2,0x2d5682ab2de64d045518a,0x1001010101112,[.raw 2 0x1f77757 31 0x1e3a053823351e3428331e32052e0a2d2d2b0127021a06130412371b013102]⟩,⟨2,0x27bf198abc76e431b445c,0x110201010001,[.raw 2 0x35fddfd 8 0x13102013a020904]⟩,⟨2,0x94e5da49de5170b3a3e,0x110102010001,[.raw 2 0x35dfdfd 8 0x131020138020104]⟩,⟨2,0x1a077f0da7d9bcc078126,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x8809a3fdeec45913ff28,0x1110010001112,[.raw 2 0x15f7f57 20 0x132020c04013a01360135013401330131012b0e]⟩,⟨2,0x171abb19508da5a357568,0x110020001111,[.raw 2 0x35fff55 30 0x13202323a32373236193519311930642e01290128012702260a18019619]⟩,⟨2,0x4f8020b0fa008a5c92e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x1b2f9d3cbeb45624804,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f020135020b020106]⟩,⟨2,0xa909fddd789a450fb760,0x10110201110,[.raw 2 0x3dd7f57 10 0x12f0201040135020b04]⟩,⟨2,0x15f0d5503f06db3ba0d1c,0x1012010000111,[.raw 2 0x1df7fd5 10 0x133020130012c012b06]⟩,⟨2,0x5fc8f5a87264173c58c6,0x1101001210001,[.raw 2 0x177ddfd 10 0x135020b04012f020104]⟩,⟨2,0x5d37b489feca9c64ab12,0x1011210001,[.raw 2 0x3f75dfd 31 0xa380f370f3514340a310f2e0f2d0f2c232b0220021b061928190139020104]⟩,⟨2,0x67d9b6528c75d89edd96,0x1110100201110,[.raw 2 0x15dff57 31 0x1390201040a380f370f3514340a310f2e0f2d0f2c232b0220021b06192819]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7008.length) := [(0x297094b996547fc8e3c8,3,40),(0x4b2db94755199fdc03c78,13,46),(0x98f6ea13504755aa234c,14,33),(0x8bb97d10ad75cf471c0f4,14,50),(0x2edc98664d7c3b849cb9c,15,36),(0x20d8d2b25892e0d4498f8,15,50),(0x72d3421f3e79963ca2e54,15,57),(0x510dac9a92da020f325e,15,58),(0x75a5980b4bf4fac2d698,16,24),(0xa4a2b15530a26b1342348,16,46),(0x3d20ada9beca03958f120,16,51),(0x4718371f46f42ce3849f8,17,53),(0x3d8669cced1ec3a4f299a,20,46),(0x28e0605fc4fa4e05e6876,20,49),(0x335e9d0785178f30c8824,20,55),(0x7729ca2edc1530ff42926,20,58),(0x36875ef4542fc1b18f072,21,52),(0x3fc014041828946832e1a,21,53),(0x453990ffa4141cd00ad48,21,58),(0x60f64c149d53a3b12265c,22,50),(0x34b16a67dd92af802028,22,52),(0x1740e71f713f7279feaf6,22,55),(0x1aaf235a31ca8d2ce5e00,23,53),(0x1329922be6e4e8046dd3c,24,25),(0x1e1e826f015c51bb6eaf8,24,45),(0x1735964897470d01a8850,24,48),(0x11a296f3a2bf78622a88e,24,58),(0xe3f2984e61afb55e67a6,25,48),(0x4ca5ba2c259a3c2e478f8,25,51),(0x32cf4f44158e0fce78796,25,52),(0x440a7a10cc3b262dd60d6,26,46),(0x15ac9df66957587ea22e,26,53),(0x6f3b31b39750a6665867c,26,58),(0x23adacbdd61a71ce7cc1a,27,52),(0xfab87fdb9b4ff46bbd0,29,29),(0x6b1c540b415b6f676e20,29,39),(0x3d055e79257d0ce552f90,29,46),(0x56880538de0f3812d2394,29,49),(0x813f6af4584a543693b64,29,55),(0x18519fe3d70f30d780f58,30,51),(0x2d250712b7b80ab7e6c4c,31,35),(0x486f2d4878604aeac5d56,31,57),(0xeae6d39a0e45e336b0722,32,58),(0xceaeff9101ce13ee0326a,35,56),(0x132b3bc969e23a3890cba,38,43),(0x7bae428e8259e0ca3156,38,50),(0x13a7cad3335d93a4e854b,38,52),(0xe23147b2901991bf532b,38,53),(0x46d7ceac4e0e695e5cf7,38,57),(0xbbb25fb66ed71c9d0fa8,38,58),(0xd2256816e26cfd3092f,39,39),(0x1c12526a64d15e373c96c,39,43),(0x9f11e3b3ab5100a42252,39,46),(0x1f6590345aa461584f5b5,39,51),(0x900d13d1a868bcaf35bb,39,56),(0x2e88b5e5f3b560a6d266,40,45),(0x16d13a3818b0f98398f5,40,46),(0x220d45c6a9533ffcbcd8,40,48),(0x3eef6788a200b58a6891,40,49),(0xff0dc37e46dd9bfc6ac8,40,52),(0x3ae19c5b8ed2fc994105,41,46),(0x4df1996c9ce44f7eef3d,41,51),(0x3cbae7b132d2f06c4d6e,41,52),(0xa5408327c7b5fb79b23d,42,53),(0x57b0ba9382b0f0d4ee017,45,45),(0x19610c70be5cd54d2a1d1,45,48),(0x8900957018fcafe59bfed,47,55),(0x130dde7c065bd8cf373a4,52,52),(0x1ccf77e40f965b2924f5f,52,55),(0x196e6e63d20b5bf925913,55,55)]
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
theorem conclusion : AffineWireTree.Solves t7008 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7008

namespace W113Vega13.C00.N7009
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7009
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7009.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4524f,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,31015,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x35b39,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x33faa,0x210010001111,[.raw 2 0x3df7f55 8 0x132020136020c04]⟩,⟨2,69700,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,87420,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,74940,0x1101001210001,[.raw 2 0x177ddfd 10 0x135020b04012f020104]⟩,⟨2,20842,0x1101001210011,[.raw 2 0x177ddf5 23 0x53828351432052e142b01270613060d1e012313012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7009.length) := [(5448,0,0),(11255,0,1),(10943,0,2),(11461,0,3),(11724,0,4),(11616,0,5),(10854,0,6),(11577,0,7),(10874,0,8),(10831,0,9),(11714,0,10),(10963,0,11),(11438,0,12),(5596,1,1),(11249,1,2),(11281,1,3),(11335,1,4),(11298,1,5),(11252,1,6),(11191,1,7),(11278,1,8),(11228,1,9),(11198,1,10),(11287,1,11),(11253,1,12),(0x2f65e,1,16),(0xbab75,1,30),(0x3bd06,1,37),(0x2ccd9,1,39),(27476,1,47),(0x1bc1c7,1,49),(0x1d8abd,1,55),(5401,2,2),(11444,2,3),(11821,2,4),(11669,2,5),(10785,2,6),(11654,2,7),(10769,2,8),(10770,2,9),(11773,2,10),(10866,2,11),(11459,2,12),(5581,3,3),(11011,3,4),(11083,3,5),(11467,3,6),(11080,3,7),(11469,3,8),(11494,3,9),(11015,3,10),(11420,3,11),(0x334abd,3,12),(0x160183,3,50),(5272,4,4),(10734,4,5),(11778,4,6),(10827,4,7),(11840,4,8),(11873,4,9),(10652,4,10),(11711,4,11),(11026,4,12),(5434,5,5),(11676,5,6),(10925,5,7),(11694,5,8),(11717,5,9),(10794,5,10),(11591,5,11),(11076,5,12),(5434,6,6),(11705,6,7),(10770,6,8),(10801,6,9),(11798,6,10),(10885,6,11),(11490,6,12),(5415,7,7),(11731,7,8),(11682,7,9),(10735,7,10),(11630,7,11),(11085,7,12),(0x9e55e,7,51),(5354,8,8),(10746,8,9),(11845,8,10),(10834,8,11),(11482,8,12),(5362,9,9),(11864,9,10),(10855,9,11),(11497,9,12),(5290,10,10),(11711,10,11),(11018,10,12),(5467,11,11),(11425,11,12),(5586,12,12),(0xb3fdc,13,36),(0x4b5ae,13,43),(0x250ac,13,50),(0xe26f1,13,52),(0x6bcf1,13,53),(0x6b601,13,56),(0xb4b67,15,36),(70067,16,43),(0x3f240,16,48),(0xede52,16,51),(0x31f9e,16,53),(0x3d530,17,43),(0x59aa5,18,56),(0x33a27,19,53),(0x75a49,20,43),(0x2449f,23,52),(0x7303b,24,36),(19995,24,43),(56837,24,51),(0xe86ad,24,52),(0x2577d9,25,43),(0x2a3f7,25,48),(0xf4a66,25,51),(0x137e97,25,52),(0xd4eff,25,53),(0x4e758,25,56),(98978,26,36),(0x1ef90,26,48),(36732,26,52),(0x63860,26,56),(0x550ba,27,52),(45652,30,43),(0x294eb,30,52),(0x2b42f,31,52),(0x7c252,31,56),(0x1db32,32,36),(3932,32,52),(28758,33,33),(36561,33,39),(84242,33,50),(0xcaa51,33,53),(0x49b56,33,56),(0x1f0e47,34,55),(0x3c2f2e,35,36),(0x2c436,36,45),(0x183d1a,36,46),(0x10abad,36,48),(0x27ef8,36,51),(0x1dd7f1,36,55),(0x17808b,36,56),(4889,38,43),(31257,38,52),(23825,39,43),(0x393be,39,46),(36784,39,51),(49895,39,53),(0x9cf6b,44,51),(0x13492a,45,46),(0x640f8,45,51),(0x1f306a,46,46),(0x1fb802,46,50),(0x23b2b8,46,51),(0x209184,46,53),(0x29bba6,46,56),(0xabca0,48,53),(0x934b6,50,50),(0x2ece3,50,56),(0x669e3,51,54),(0xc71a8,51,55),(0x8d5b0,52,52),(0x12b8a1,52,55),(0x496b5,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(576,![28,0,33,-15,-40,-30,33,-30,36,36,-40,28,-15])]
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
theorem conclusion : AffineWireTree.Solves t7009 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7009

namespace W113Vega13.C00.N7013
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7013
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7013.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xac8676c6f73580d4e6,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x437b941edae82d9988,0x1012010000111,[.raw 2 0x1df7fd5 10 0x133020130012c012b06]⟩,⟨2,0x474932dae7e64f58a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x30c14fed492f493822,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b0201330130012c022402230a]⟩,⟨2,0x5217abdc341294e1ce,0x100100121100,[.raw 2 0x37df75f 32 0x12b0201963719357d333231193001fa2e042801262820321d0a190a0d02ac19]⟩,⟨2,0x460fc8c6a093b79182,0x100100111200,[.raw 2 0x37df57f 8 0x12b020133020604]⟩,⟨2,0x129cf2632d0c7831bc,0x1002101111000,[.raw 2 0x1fdd57f 10 0x1300201350134012c06]⟩,⟨2,0x36bc1ce5193344588,0x210010001111,[.raw 2 0x3df7f55 10 0x1320201340130012c06]⟩,⟨2,0x276452ee024b252b60,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020136020604]⟩,⟨2,0x65a8df760b073212a,0x102101111000,[.raw 2 0x37dd57f 10 0x130012c012b06013302]⟩,⟨2,0xaf980bfdfd0730c62,0x112010000111,[.raw 2 0x35f7fd5 10 0x1350134012c06013002]⟩,⟨2,0x240c0c9429bab5a576,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1350134013006012c02]⟩,⟨2,0x2fa802f91e5689479a,0x120101010001,[.raw 2 0x37dddfd 27 0x1310219371e350f340f30052d01271423041d02180216040d2d17]⟩,⟨2,0x60520991149240c00c,0x110101020001,[.raw 2 0x35ddffd 31 0x1310219371e350f340f30282e052d282b01271423041d021a0218040d2d1b]⟩,⟨2,0x601e1f1adb796e428c,0x1021010101110,[.raw 2 0x1f77757 27 0x19371e350f340f30052d01271423041d02180216040d2d17013102]⟩,⟨2,0x13c0a99fa75a4f13aa,0x110121001110,[.raw 2 0x35ddf57 8 0x136020604012d02]⟩,⟨2,0x6524335ce085086adc,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x25d95b40da37f0403a,0x110120001110,[.raw 2 0x35dff57 8 0x13602012d020604]⟩,⟨2,0x1090351d321f871ab2,0x1020010101110,[.raw 2 0x1ff7757 8 0x137020131020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7013.length) := [(0xaa890101a703ade68,1,39),(0x571caa2d6ddf0d59ace,1,52),(0x66d3d7fec29220a0ec,2,39),(0xa83bcd433d68450d54,12,52),(0x8d4325743941c422c,13,46),(0x133bf76cd5c243af954,13,50),(0x51a6f5c48ff1eba17a,14,50),(0x70d8850c704141a546,14,55),(0x55de1771c78517cc3a,16,51),(0xe8ff4305cf13fcc9de,16,53),(0xb5a06fd26c886e7f20,17,43),(0x386e427d3157119dee,18,43),(0xe3767b3b2e87b21a62,18,46),(0x22526f5e56b2e5e6c86,18,50),(0x92b5f8e5536e3a7cf6,18,55),(0x5fc84d69f3c808e698,19,46),(0x8ddc7adff6ca3731b6,19,52),(0x49567c6d3d14597aa6,19,54),(0x3f9fc0dba4dacc0d44,24,36),(0xff36643cc03dd94dae,24,43),(0x6030a20f6ab7cfd55c,25,25),(0x87a5f5d752d5e7478a,25,46),(0xd79f56fbedb5a03fbc,25,47),(0xa4269b1f593ca9bd6e,25,53),(0xea71c5678f7e4eb8ca,26,50),(0xa795d6b1e83c6a84da,26,52),(0x5d7980a5293c8878f6,26,55),(0xc38c15584b1080ee8,29,29),(0x1e50da668a03eb2898c,29,36),(0xcf713461e17c6eee4a,29,44),(0x341d327588a5906d3a,29,45),(0x65858c908ad71819a,29,47),(0xa16d53bcfe04e65088,29,49),(0x89412279e784f78bcc,29,52),(0x2f4117b69c4e3d9c8e,29,54),(0x27f35623907e5aa16b4,31,55),(0x2ce51379ec5bc0e0f68,32,36),(0x84acfcaa59515c7be,32,46),(0x7b6504d6f935648a4,33,39),(0xa2f1fc690d737e8c6a,33,46),(0xe7de1332a37fe4f7f8,33,50),(0xb815c721695eac4800,33,54),(0x1ed2d4d4e79d69597c,35,46),(0x2e6876389f2dea72d6,36,38),(0x3260ed102e4119eec,36,39),(0x783d1b46bad40a491f0,36,47),(0x2c8b7583b3893d48a8,38,48),(0xf6435b402719c6f4,39,39),(0x95c99d0684b9cec8,39,42),(0x1c18939fd92b6a44c5,39,48),(0x12475fae8d90618f2a,39,51),(0x105a811305b74db28a,39,52),(0x33b64a9ca43ac5fc68,40,48),(0x18dff30020aae07d9,40,49),(0x13891f52ff6e1b22a0,41,46),(0x1505191ffdc93b301c,41,53),(0x2c1c776db27d8f58a,42,53),(0x643d2561d19a3a518,42,55),(0xf0436d0eb85102c79a,43,48),(0x2e10ab845fae8836092,44,53),(0x20ec0ff085e86390acc,45,48),(0x85469cf950e9f5d925,45,49),(0x11fe369948657ee3dc1,45,53),(0x3f7394109622164c911,45,55),(0x3c97ddbfea93f6e736,46,55),(0x45c323c5edfd1277e8,47,47),(0x3691a55376638f0e630,47,53),(0x1db662c0c44cf33ce5a,49,49),(0x42ab86a2e444c4f8c0a,49,50),(0x5ff33ebf2577684bdb,50,51),(0x207b0b6b336755a1a89,50,52),(0x14958e0f13d28de2869,51,55),(0x142d64b7c38b0ad37aa,52,55)]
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
theorem conclusion : AffineWireTree.Solves t7013 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7013

namespace W113Vega13.C00.N7014
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7014
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7014.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2519a,0x100100111200,[.raw 2 0x37df57f 8 0x12b020133020604]⟩,⟨2,64806,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,6680,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,90836,0x10210101100,[.raw 2 0x3df775f 10 0x12f020137020c020106]⟩,⟨2,0x3a6e6,0x120101010001,[.raw 2 0x37dddfd 12 0x13102013601330130022308]⟩,⟨2,40104,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013202]⟩,⟨2,22478,0x1021010101110,[.raw 2 0x1f77757 12 0x13601330130022308013102]⟩,⟨2,5905,0x1001010121110,[.raw 2 0x1f77757 16 0x136013501340130012e02230c013102]⟩,⟨2,2738,0x1002101111000,[.raw 2 0x1fdd57f 10 0x1300201350134012c06]⟩,⟨2,0x212fb,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,31856,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x12d020136020604]⟩,⟨2,44293,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,36354,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,6796,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201340132013006]⟩,⟨2,71020,0x1012010101110,[.raw 2 0x1df7757 12 0x13601330130022308013702]⟩,⟨2,48907,0x1001021010011,[.raw 2 0x1f7ddf5 26 0x12e0219343232642f322c4b2b012a0228012701260a1001af15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7014.length) := [(2326,0,0),(5479,0,1),(5714,0,2),(4540,0,3),(4813,0,4),(4558,0,5),(5394,0,6),(3319,0,7),(4116,0,8),(4952,0,9),(3843,0,10),(5935,0,11),(4945,0,12),(1632,1,1),(2909,1,2),(4801,1,3),(5368,1,4),(4629,1,5),(0x24bfc1,1,6),(5718,1,7),(5129,1,8),(4037,1,9),(5884,1,10),(3516,1,11),(0x247fd2,1,12),(0x151f50,1,55),(1253,2,2),(4710,2,3),(5800,2,4),(5079,2,5),(2093,2,6),(6425,2,7),(5349,2,8),(3777,2,9),(5649,2,10),(2863,2,11),(4135,2,12),(2349,3,3),(4528,3,4),(4643,3,5),(4871,3,6),(4665,3,7),(4727,3,8),(4769,3,9),(4703,3,10),(4699,3,11),(4675,3,12),(0x657f3,3,45),(21852,3,46),(0x2d73b,3,52),(2361,4,4),(4722,4,5),(5277,4,6),(3336,4,7),(3959,4,8),(4981,4,9),(3827,4,10),(5909,4,11),(5224,4,12),(2303,5,5),(4104,5,6),(5005,5,7),(5058,5,8),(4603,5,9),(4192,5,10),(4420,5,11),(5074,5,12),(2247,6,6),(4951,6,7),(5083,6,8),(4504,6,9),(6490,6,10),(4658,6,11),(3639,6,12),(0x1f1b38,6,48),(0x8d8cf,6,54),(2529,7,7),(4785,7,8),(5223,7,9),(3572,7,10),(4480,7,11),(5824,7,12),(2225,8,8),(4957,8,9),(4473,8,10),(4559,8,11),(5006,8,12),(2196,9,9),(5391,9,10),(4083,9,11),(4097,9,12),(2186,10,10),(5978,10,11),(4888,10,12),(62286,10,50),(2341,11,11),(3280,11,12),(2050,12,12),(0xcfa44,12,25),(0xe8dae,12,43),(0x20ada5,12,48),(0x55f382,12,50),(0x2487f,13,36),(0x2e3fb,13,50),(79721,18,46),(0x251f8,24,50),(24127,25,32),(0x1db02,25,46),(0x32ca2,25,51),(0x181c21,31,35),(0x55aa0,31,54),(0x106d34,32,36),(0x5637c,32,50),(0x797a1,32,55),(789,33,39),(0x50b66,34,43),(0x1b840a,34,46),(0x1fe873,35,36),(0x188ca9,35,43),(0x12a90d,35,46),(0x598d2,35,47),(0x1d8101,35,53),(12972,35,54),(0x48ccf,35,55),(26423,36,39),(0x283655,36,46),(0x1e33ff,36,51),(0x16300f,36,53),(0x3a8b66,36,54),(60505,38,48),(1304,39,39),(21358,39,48),(98371,39,51),(64934,39,53),(0x59582,43,43),(0x2b170,43,47),(27333,43,48),(0x1d084,43,54),(0x68c98,44,46),(0x47e04,44,53),(77215,45,46),(71004,45,50),(0x2e570,45,53),(0x8c545,46,48),(0xbf93f,46,49),(0x10db23,46,53),(0x137262,46,55),(0xd9dd6,47,48),(0x5176a,47,53),(0xd0472,48,50),(0x457f5,48,52),(0x8c634,48,55),(0xb987a,49,50),(0x11227d,50,51),(0x1cfe0f,50,53),(0x7b56e,51,55),(0x18815,53,55),(0xbc034,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(182,![11,-11,-40,1,16,4,-36,11,6,-5,16,-7,-7]),(835,![8,-3,3,1,-5,-6,-23,-10,1,6,-8,22,40]),(839,![19,0,-19,-1,22,-19,22,-39,-6,0,11,40,-18]),(488,![25,-40,-39,2,21,-2,-21,28,11,-20,28,-33,-22]),(359,![17,-9,15,-6,22,12,-40,-8,-7,-9,-28,4,19]),(1821,![9,2,-10,-3,28,-40,7,-20,25,-4,-8,28,-13])]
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
theorem conclusion : AffineWireTree.Solves t7014 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7014

namespace W113Vega13.C00.N7017
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7017
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7017.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 34 → CachedRows.Data := ![⟨2,0x784edc21c52f6c109a49040,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4701dc11e246a8ecce1f874,0x100100111200,[.raw 2 0x37df57f 8 0x12b020133020604]⟩,⟨2,0x298a89508d29c98766e300c,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b0205380a3605330a321431052f0127081904160a011415]⟩,⟨2,0x34f401fdbbe7014ffb94026,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x46dcc912e9d430de8b840fa,0x1001100112000,[.raw 2 0x1f5f5ff 8 0x138020132020604]⟩,⟨2,0x2e40a5e08d696e7d9ece380,0x120101010001,[.raw 2 0x37dddfd 27 0x1310219380a3519330a32052f142e01272823082004100a012817]⟩,⟨2,0x4ea7f9bac20a3c4335a74d2,0x110020001111,[.raw 2 0x35fff55 27 0x1320205380536053414310a2f0f2e052c052b0127061906181917]⟩,⟨2,0x485033490d23986a2f7183c,0x210010001111,[.raw 2 0x3df7f55 25 0x132021438053614341431052e142c052b0127061906112815]⟩,⟨2,0x2c8ad541d217c138616bfcc,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x3aa7e35a874fefc6117ded8,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x136021e35052f052c232b01290c1e021d021910104613]⟩,⟨2,0x3ae4b5862132c1cecd4e9a,0x1001000111002,[.raw 2 0x1f7f57f 23 0x1380136013206053405330531041f021e021b02190f0f]⟩,⟨2,0xb5f5c49e3724c377dedc9e,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x702a4e0f348fe0104c7db92,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x7f4ca4b7b5eba1ac3dbd74a,0x1001010101112,[.raw 2 0x1f77757 27 0x32386436323519336432322e4b2b012a042764240a194b17013102]⟩,⟨2,0x60a44ee8d1582a40a5a7a6e,0x1001021010011,[.raw 2 0x1f7ddf5 26 0x12e0219343232642f322c4b2b012a0228012701260a1001af15]⟩,⟨2,0x47b15efc2b527bacada52ec,0x110201010001,[.raw 2 0x35fddfd 27 0x1310232381936323519331932322e4b2b012a042764240a194b17]⟩,⟨2,0x92fb0f8da4c8acd832c3a,0x102101111000,[.raw 2 0x37dd57f 10 0x130012c012b06013302]⟩,⟨2,0x55512a569a5bbff12c5b9dc,0x1012010000111,[.raw 2 0x1df7fd5 10 0x133020130012c012b06]⟩,⟨2,0x31590bc744749eed4b1156,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x53ad1b0cb93e440cf3bcc00,0x121001010011,[.raw 2 0x377ddf5 8 0x13702012f020c04]⟩,⟨2,0x2dfa833920c7936f51332e,0x110211000111,[.raw 2 0x35f5fd5 19 0x53405330531041f021e021b02190f0f013802]⟩,⟨2,0x1a9e0fb214afae0868d0ac2,0x11011020011,[.raw 2 0x3d75ff5 12 0x137012f012e06012b020c04]⟩,⟨2,0x269eb322eb4280b9c7114c0,0x110121100,[.raw 2 0x3fd775f 12 0x12f012e012b060137020c04]⟩,⟨2,0x1289798f8b8dfff6a70cd9e,0x111001020011,[.raw 2 0x357dff5 12 0x13702012f012e012b020c08]⟩,⟨2,0x3f2d45490b85588a6996636,0x10110201110,[.raw 2 0x3dd7f57 10 0x12f0201040136020b04]⟩,⟨2,0x11d67704d0c44d61b5849ba,0x1001010021011,[.raw 2 0x1f77f75 21 0x1380132012e060534052f0420021d0219020e0a0d]⟩,⟨2,0xde4f8e0e6bcb78bb95b20e,0x1001020011011,[.raw 2 0x1f7fd75 16 0x1380132012e060134012f012c020608]⟩,⟨2,0xa116b238197f08d70795ac,0x11010001211,[.raw 2 0x3d77f75 8 0x135020134020604]⟩,⟨2,0x24cc52b0ef1b5f9b81569c,0x101001210001,[.raw 2 0x377ddfd 14 0x136012c012b06012f020c020106]⟩,⟨2,0x1f941816261a40e179563c,0x100101210001,[.raw 2 0x37dddfd 33 0x136012c012b02240819380a3519330a32052f142e01272823082004100a012817]⟩,⟨2,0x2c40fa2a32a2d1ab0f38b6,0x1011010200011,[.raw 2 0x1d77ff5 16 0x1380133012c022402230a012b020604]⟩,⟨2,0x875cbb2591fc9cb5dc985bc,0x1002011010011,[.raw 2 0x1ff5df5 27 0x12e020a380f3605350a330a320a31052f052c142b0127021d0f17]⟩,⟨2,0x287768eda54cabbd7465e12,0x110011200111,[.raw 2 0x35f5fd5 23 0x534053205311423021f021e021b021902150f13013802]⟩,⟨2,0x8059d41e40e92059c3bfd18,0x1002001110001,[.raw 2 0x1ffd5fd 27 0x136020a3805350a330a320a31052f0f2e052c142b0127021d0f17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7017.length) := [(0xa45344bb460f748874d15a6,1,42),(0x9470f0ef657d61c51b11ac0,13,14),(0x183bdbb8159a9e1bdd48614,13,29),(0x9e87f96986231e72c4de23c,13,31),(0x15ae71db8811ab5f10edcb2,14,39),(0x1c426118713fbca5967180a,14,44),(0x1707b36305945efbe08c43b2,14,50),(0x3a063ecdcdffe195ec5e38fe,15,50),(0x1888c994bedd0dd4989688ca,15,56),(0x5855fb6e31669632d4eb08,16,16),(0x2cdf63508fae1ca8fc7a674,16,33),(0x1c7a82eddd7b645cba02252a,16,51),(0x1773cf114e5985af84839e02,16,52),(0x1eb44bb2e6635a226a144a36,17,43),(0x34b1ffe6e887bf986ea141a,18,52),(0x4398d093ebe04e3bbe98ce2,19,52),(0x10a465c047b6765463853372,20,47),(0x34cfcd1bd77bdcd06deea42,21,53),(0x1394af32b5a72db6ff7970,23,32),(0x23fa5c0b9de80c2d88b0504,24,25),(0x18047eec1d98dae9746bb40,25,25),(0x129b3aa4f6032ba70ba45d8,25,29),(0x168b25897597fbc2c71aed32,25,53),(0x19d0a3c7354f942dbd21ad0,26,26),(0x1153db1afda992b914613e8a,26,56),(0x16ed028793073fde0607bdee,28,46),(0x63bb4dd4dec924ce653042a,28,54),(0x260a6db3b8e7a27f279bbc8,29,29),(0x3c4df9ba48553f3914dd36,29,39),(0x1e1bbd9eb4179c617930ff74,29,49),(0x1c5f42e6c136a2c6869914,30,39),(0x196914d9088d838925cab5ec,30,47),(0x6e079f3d5974d66d9d2e214,31,32),(0x12e5fd447c578af0a1b486c,32,39),(0x1d4e3c192ddb0d6eba7cd6,33,41),(0xad05460682ed19df1bae46,35,42),(0x581bbc7079c9abd0046fb8a,36,38),(0x15b6d58031e4bc90e3771e6,36,40),(0xafb71a2eafc4cc9e7b1e4a,38,50),(0x6e8e28c1aef931a1c981f93,38,54),(0x67a4de27b4c05f5798683f4,38,56),(0x2b4343a20c8dad45ff9182,39,39),(0x53ba0cf54ad5640f30c53e5,39,43),(0x2d8dc1d557df74d44184936,39,46),(0x560f84975f936c573ec8ac5,39,53),(0x99a83dc5d6dd5f622d7f56,39,55),(0xe12e25bcb521962aadcce7,40,49),(0x4befb2c5f12173fee9e1447,40,50),(0xd0ad20095037fcf59d0f9,40,51),(0x663a9cc28202c9bd28725e,40,53),(0x170ef593b90a29f9787f8b,40,54),(0xe941f5a1f17872d1783725,40,56),(0x1bc244c8a0fc2209adab999,41,54),(0x47af1ff85d0de3b7524ebc6,41,56),(0x1fce35899d6a8cc35b849d5,42,47),(0x244ac622ace9b7efc841c95,42,51),(0x109c38dc50311845cdd214,42,55),(0x1dcb5011389869102a8eb7f5,47,47)]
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
theorem conclusion : AffineWireTree.Solves t7017 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7017

namespace W113Vega13.C00.N7021
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7021.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x609eef0119d3fb2707e3c5e,0x1000110121100,[.raw 2 0x1fd775f 12 0x12f012e012b020c08013702]⟩,⟨2,0x8010aabeda4858098ddef7e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x115c73b0ef7959dcad8195a,0x1001010121110,[.raw 2 0x1f77757 27 0x1e3b0539193705350533192e232b0127061a04190c183717013102]⟩,⟨2,0xe3dbff8f0c14446de5af3a,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1330130012b06013802]⟩,⟨2,0x6c7233fc50e0358b6e02e62,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1330130012b06012c02]⟩,⟨2,0x4bfbb27272f24ed499fca1a,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x136021e32052f052c232b01290c1e021d02190c1404104615]⟩,⟨2,0x291619ce36a3d53cd712238,0x1021010101110,[.raw 2 0x1f77757 30 0x503b053a05393c370a360f350533032714221a1812160214019119013102]⟩,⟨2,0xcc706f7c579289ac283c9b2,0x110012000111,[.raw 2 0x35f7fd5 6 0x13802013002]⟩,⟨2,0xace355555d32da610745de,0x1101001012011,[.raw 2 0x177ddf5 6 0x13902012f02]⟩,⟨2,0x111750a57bdce5e33687bec,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201330130012b06]⟩,⟨2,0xd7e2ba8a628ed1ef314ed5c,0x120101010001,[.raw 2 0x37dddfd 30 0x13102503b053a05393c370a360f350533032714221a1812160214019119]⟩,⟨2,0x43999925dbbf26d64c40b52,0x110101020001,[.raw 2 0x35ddffd 27 0x131021e3b0539193705350533192e232b0127061a04190c183717]⟩,⟨2,0x350684253c04193210124,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x2a4ec21283d0131e53eb020,0x210010001111,[.raw 2 0x3df7f55 10 0x1320201340130012c06]⟩,⟨2,0xab6b9d584597eea39a0bd76,0x110020001111,[.raw 2 0x35fff55 25 0x13202053605340a3105300f2f192e0a2d0a2b0127021d1415]⟩,⟨2,0x2c836be16c815c5a7743fc6,0x1101021010011,[.raw 2 0x177ddf5 27 0x19397d34643202c52e7d2c642b012804271e121e0d02c515012f02]⟩,⟨2,0x431fa6e5ad045017dddbdd6,0x10110201100,[.raw 2 0x3dd7f5f 25 0x12f0219390a370a3450230220021a04191813060e020d5f15]⟩,⟨2,0x436b8a6f71e3521f65698c8,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013702]⟩,⟨2,0x2a39b603f6df17d8ce129c8,0x110110001112,[.raw 2 0x35d7f57 28 0x193503f432042a012703c2241e1f501d50181e14281203f415013602]⟩,⟨2,0x2bc4c64f3e54ed547906532,0x100100211100,[.raw 2 0x37dfd5f 23 0x12b02053b0a3619310a2c01270a240a190a1602142313]⟩,⟨2,0x226b3c391576507da14a4cc,0x121001010011,[.raw 2 0x377ddf5 8 0x13702012f020c04]⟩,⟨2,0x85222005870cc29faee4a4,0x1011211000011,[.raw 2 0x1d75ff5 12 0x1330130012c022408012b02]⟩,⟨2,0xb08bb7882bffe623dee804,0x1012010000111,[.raw 2 0x1df7fd5 10 0x133020130012c012b06]⟩,⟨2,0x3eabb4c0744b21b827d26c0,0x100200111100,[.raw 2 0x37ff55f 12 0x12b0201330130012c022408]⟩,⟨2,0x24f5d60c1d08161435a9a8e,0x110110201110,[.raw 2 0x35d7f57 25 0x1e32052f052c232b01290c1e021d02190c1404104615013602]⟩,⟨2,0x21d45afe451ddc86450db6a,0x1001021010011,[.raw 2 0x1f7ddf5 24 0x12e0219343232642f322c4b2b012a022802270a0f01af13]⟩,⟨2,0x21a70fd6b1e47dfdce365d0,0x1001011020011,[.raw 2 0x1f75ff5 23 0x12e02053b053a05310f2b0220021d02160214020f1413]⟩,⟨2,0x61182e0c7e7d3b5ebf04638,0x1010010201110,[.raw 2 0x1df7f57 27 0x13b020f360530052f052d0f2c142b0a24021d041b021302121917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7021.length) := [(0x17a85e1fc34588e170ae94a,1,42),(0x25d8a7d95471dc9ef037d960,14,50),(0x208caade0231a27f5032b0f0,15,50),(0x132171813a2496c62f5f6038,15,57),(0xc2b0b3215aa7b5ca99403f8,16,59),(0x16b11fa5216a8b2fe02d3422,17,43),(0xe2a0dcc95c99f42eb7903bc,18,43),(0xa32ea6417e729bd582f3d88,19,52),(0x3d8329095423c96ef10693e,20,52),(0x1a726814bebe0144971b41a4,21,46),(0x383423b873ad17d3a3cb6e0,22,36),(0x934fb0ffe178f720b7ec708,22,52),(0x52ca18fe04eeb916b796df8,24,47),(0x592f96ca31389020c8d65b6,24,53),(0x16245d37d1aae0222a3fd0fe,24,59),(0x3c96dc44a6a464a544c0dcc,25,25),(0xfa1679b4f2fe8df3414328,25,27),(0xb622e9affa99638a3e3b28a,25,46),(0xa2273d952e8ebcec07666e8,25,53),(0xf8a39a91b8ceff575ab954e,25,54),(0x12e29af33ee6da9ec45a7224,26,36),(0x83893c6894728018b5a2c2,27,39),(0x122e86dfb10a92f2a6ff4054,27,46),(0x7dcd45aa1da362e9034dff8,29,29),(0x141bea69d0b5c5a216083ea,29,39),(0x1ac0efbe40d680ac91cedd4e,29,49),(0x284b91dad304ff2095ff948,31,32),(0x1977d704aa5441b275dc7f6,31,46),(0x327e023de22ae2871d51f84,31,56),(0x120239de0b01b4d7faefa46a,31,58),(0x1fbdb6fb55656b489fb28ca0,31,59),(0x141c9bd78850217531ebd144,32,36),(0x793ea19c0ee07bd13261c10,32,48),(0x18a39d7a93e376b19d60c5c,33,39),(0xdc11624d846ca719b2f28d0,33,43),(0x43f18fca8c38e1f465381ea,33,57),(0x8d8ded27d7ce51744e8ce3e,36,38),(0x283d2edce42d044964bee90,36,39),(0x85b018833572120d9805092,36,41),(0x1bd7cd77d8bdd476ea3a43,38,46),(0x95fa1ea855f7badab83fd2,38,53),(0x5d3783084508258f9862b3,39,39),(0x26b434b2ddf23efef95f72a,39,51),(0x659e0b88d81e383915b2cfe,39,52),(0x8a0f6a71f9710b9fb2c4a93,39,53),(0x73349714b3760ae3cc963ce,39,54),(0x45af385d0238709c013d59,39,56),(0x10770b2f716c9f79813622e,40,43),(0x2443c789af6e091dd39f0df,40,48),(0x2e19a2157c879a44a274098,40,53),(0x3e158d2c86781ab3487a6cb,40,54),(0x1e6500e434080e4b168a282,40,57),(0x3b761495f2807f694381484,40,58),(0x39c2c4366eaac56b41effab,40,59),(0x2ab43d581cdbece325c1ca7,41,53),(0x4837c6f0885bc39d87eb0c4,42,43),(0x1eee4f6646212214acbfebb,42,53),(0x289329b01a0a8b264fee5e7,42,54),(0x3a65fd30bd81d79b7eba0c3,42,59),(0x5f3374001d2479086602c139,47,47),(0x2c50c5806e145ecb060e69cc,48,48),(0xe535e8ee8962497ec9b8c84,51,59),(0x8846eede6976bac6f0544ae,56,56),(0xb59bbf5427c2b3fdcdd9a70,57,57)]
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
theorem conclusion : AffineWireTree.Solves t7021 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7021

namespace W113Vega13.C00.N7023
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7023
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7023.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0xe5d2c1ee658fe37ce84,0x1101001012011,[.raw 2 0x177ddf5 6 0x13902012f02]⟩,⟨2,0xc328098e4afc8e17cbc94,0x1101021010011,[.raw 2 0x177ddf5 38 0x2c53b01af3902c53403db3204d82e01962b062813270a1f018c190a18018c0d07cf19012f02]⟩,⟨2,0xaff346f59b2b746ad9e36,0x1121001010011,[.raw 2 0x177ddf5 8 0x137020c04012f02]⟩,⟨2,0xffa61fb1572ca5939922,0x1001021010011,[.raw 2 0x1f7ddf5 24 0x12e0219343232642f322c4b2b012a022802270a0f01af13]⟩,⟨2,0x1421d33548ea7b15d1e432,0x110101020001,[.raw 2 0x35ddffd 27 0x13102143c0f3a05350a32052f142e0a2d0a2b01270a2302181417]⟩,⟨2,0x106d999e01c7d90cadee94,0x100100111200,[.raw 2 0x37df57f 8 0x12b020133020604]⟩,⟨2,0x15ab007ad36833d0f66ce,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0xf58216b876185e170b0e0,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x136021e32052f052c232b01290c1e021d02190c1404104615]⟩,⟨2,0x8ceb7b6edf4994b3078f0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x518c40d1179a36c2b820c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xeb04f44a917831a2b2a94,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1330130012b06012c02]⟩,⟨2,0x1e209d05d86a7dd917460,0x1001010121110,[.raw 2 0x1f77757 27 0x143c0f3a05350a32052f142e0a2d0a2b01270a2302181417013102]⟩,⟨2,0xdc2268baaacef0916c62e,0x121001010011,[.raw 2 0x377ddf5 8 0x13702012f020c04]⟩,⟨2,0x4f52be478a88f1bc28b28,0x1000110121100,[.raw 2 0x1fd775f 12 0x12f012e012b020c08013702]⟩,⟨2,0x110650aa0d80d79a2ab30e,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020137020c04]⟩,⟨2,0x1727d16d9707b368aaf80,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b0201330130012c022402230a]⟩,⟨2,0x64a79df4a5ab5da9af25a,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013702]⟩,⟨2,0x8fb79fdb36048cfdb3b9a,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x61cc55ebcb69f0b726940,0x1001011020011,[.raw 2 0x1f75ff5 23 0x12e02053c0a3a052f0a2b0220021d02160210020f1413]⟩,⟨2,0xa4a661b8797af387ff582,0x1110010001112,[.raw 2 0x15f7f57 14 0x132020c04013b0136012f020108]⟩,⟨2,0x1ec0c5be6b94405254ce0,0x1000120110100,[.raw 2 0x1fdf5df 12 0x134012f012e06012c020304]⟩,⟨2,0x3ee8bf5f54f4dcb2ac7f2,0x110110001112,[.raw 2 0x35d7f57 21 0x53b0a320a24021f021d0218021602100f11013602]⟩,⟨2,0x1c2d1a97fd06dfa54a0b0,0x110010001112,[.raw 2 0x35f7f57 21 0x13202193c1e3b3c361931012a0a240a170c145511]⟩,⟨2,0x29d771109977921baca3a,0x1001001110002,[.raw 2 0x1f7d5ff 21 0x13602053b0a320a24021f021d0218021602100f11]⟩,⟨2,0x320c4be2b2e4493d025e4,0x110110201110,[.raw 2 0x35d7f57 25 0x1e32052f052c232b01290c1e021d02190c1404104615013602]⟩,⟨2,0x14957d35d0cc246ea47e5e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13802013002]⟩,⟨2,0x93d2b0538592db77eec00,0x210010001111,[.raw 2 0x3df7f55 10 0x1320201340130012c06]⟩,⟨2,0xa57f1997f61c44488cee4,0x110020001111,[.raw 2 0x35fff55 31 0x13202053b053a0f3419310f301e2f282e0f2d0a2b0227021d08190418321b]⟩,⟨2,0x38ae3bf740d4080eb15de,0x1010010101112,[.raw 2 0x1df7757 12 0x13502240223020c08013b02]⟩,⟨2,0x25f58934c163f24f2e8f4,0x1010210101110,[.raw 2 0x1df7757 10 0x12f020c020106013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7023.length) := [(0x8ff1b1ff19b118738ae46,3,40),(0x3070337e612490c5a3f34e,13,57),(0x52f5b4254f88c348a35088,14,50),(0x6191b089bfeff39d0c8c44,15,50),(0x4b6c1037b407bbfba617e8,16,60),(0x731e27749d4baf473255c,17,43),(0x1578c10b56a53f8df726f0,17,57),(0x5e34163775619152c3a29a,17,60),(0x1d346714de3a786ae89c2,18,58),(0x71042b1dee14dc203fad0,18,60),(0x569a2254f8c565cf655a8,22,46),(0x21e5f34fad61b4120efa36,23,47),(0x9a72ea2f2ac07eaa04156,23,50),(0x1165b0d613168c3297109a,23,53),(0x1b16d0557cf4b2af252b70,24,60),(0x1b5b5b9727574217a48b68,25,25),(0x1193e4a45c9cef69b2aac,25,31),(0x20c87d3438ffbda99e33f8,25,53),(0xd53bf03779b7774a6ece0,25,56),(0x1ec6dcef320b26beaddcec,25,59),(0x113533e21296503b7b797a,26,46),(0x4fe65628adf52243e8fa4,28,46),(0x2a9bfbd4d5674354f6390a,28,60),(0x10ebdaabf003f1be57e4b0,29,29),(0x1b88316ef212f7f0e0dc0,29,39),(0x2a84314508f695d6c57ed0,29,49),(0x11776e8ebb3452cdfc07ac,30,43),(0x2a88c504191e4b0bfaaffa,30,47),(0x453dbe63a412c621778740,31,35),(0x590cde1064acc74d7fd08,31,50),(0x135c4e9f6db898ef5b05c0,31,53),(0x8ad1e142c209791845e38,31,55),(0x20b7b348328aa8fa66afec,31,58),(0x1791d043c28d596ff6fa88,32,43),(0x2a738c9c25de66163fa4e8,32,59),(0x7318a962bf7233eaf1be,38,53),(0x37e2bd3bd6b4dddb8c44b,38,54),(0x6fec775454af876600584,38,57),(0x6bb76162cbe7171191ad,39,39),(0xc3a2865d163fc19dee1e1,39,47),(0x5282df37bba8f5516af0d,39,51),(0x4e9a1e5c76f8fb7b5991a,39,53),(0x57d63948565822fcbee27,39,54),(0xd0304f5e4b6b4fdef86f9,39,56),(0x56b9d34b0374f6b3a3eee,39,58),(0x9b74cc193906a3806398f,39,59),(0x538cb7220dff468e193c5,39,60),(0x8fdd7b3df4dea9500a937,40,47),(0x311daca33c65aa8ebdfe1,40,49),(0xc557187bbcb7d7b7d2a,40,50),(0x90daddb0ec988a30405fa,40,54),(0x9a06ea94d0dbe8f27ae5f,40,58),(0x84222421a1a419a1738fc,40,60),(0x1ed8f07891dedf60eb74,41,47),(0x2132bd3e80641d165221b,41,54),(0x37bcb86793dbf7acaf6b8,42,53),(0x48892faecdc78510adb39,42,54),(0x78a8a14d3c21e2cfb28ec,42,60),(0xca93572f03bd4a118ac7cf,55,59),(0x3066c48e924d7e56638e60,56,56),(0x60710582d397edf6601acc,57,57),(0x272c4cb63ca72eff2ed70,57,59)]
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
theorem conclusion : AffineWireTree.Solves t7023 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7023

namespace W113Vega13.C00.N7025
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7025
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7025.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 35 → CachedRows.Data := ![⟨2,0x9b07aca2b8580a52f4236a,0x1001010121100,[.raw 2 0x1f7775f 10 0x13d0202040137022404]⟩,⟨2,0x74cf2a5134f2bfdf64f83a0,0x1101021010011,[.raw 2 0x177ddf5 27 0xa3d193b0f3919341932142e0127061f0c1902180c0d4117012f02]⟩,⟨2,0xb134a05e780917c91137160,0x1121001010011,[.raw 2 0x177ddf5 8 0x137020c04012f02]⟩,⟨2,0x393e81145c133f2800c007cc,0x110101020011,[.raw 2 0x35ddff5 10 0x137022404013d020204]⟩,⟨2,0x1a07d68ec933fa4b5ab62b9a,0x1001010121110,[.raw 2 0x1f77757 29 0x193d05361933052f192e1e2b01270a2304210420041a28012819013102]⟩,⟨2,0x46361b457a06c34828a89cd8,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x21d3807a3e12610e3e900d38,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b02053d0a370f36053305320a31052f052c01271e24061906161919]⟩,⟨2,0x1acbed0f72e5aac42525da1c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2eb98642fa8ab5e17a9f0162,0x1001021010011,[.raw 2 0x1f7ddf5 26 0x12e02193c32324b2f4b2b012a01290128012701260a10019615]⟩,⟨2,0x42eda01b61657a91a8d56eb8,0x121001010011,[.raw 2 0x377ddf5 8 0x13702012f020c04]⟩,⟨2,0x39529a713107caf8583be548,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x136021e32052f052c232b01290c1e021d02190c1404104615]⟩,⟨2,0x355d3cbf8177eda456f48484,0x1001001110002,[.raw 2 0x1f7d5ff 21 0x13602053b0a320a24021f021d0218021602100f11]⟩,⟨2,0x5c3b0851d01cc22d7784c08e,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13d023c38012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x4fb30b55a0cffdacce63e1ae,0x1001010121000,[.raw 2 0x1f7777f 30 0x13d021e38553419331e2f1e2e012942210a20181d0a1b0a190c1501c319]⟩,⟨2,0x62e22137dce9f00eb5b8e994,0x1001010211000,[.raw 2 0x1f77d7f 36 0x13d02323802933619341933019632642f642b032a072701c8241421321d01c80101af1b]⟩,⟨2,0x3dbcfaf9b5e9c50963e280b8,0x102101111000,[.raw 2 0x37dd57f 10 0x130012c012b06013302]⟩,⟨2,0xc4d7ab9120542523f219206,0x101201010011,[.raw 2 0x377ddf5 10 0x13b020104012f020c04]⟩,⟨2,0x438d9d5b7804ded31b17494,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1330130012b06012c02]⟩,⟨2,0x149470efd290b9c8fc6676a,0x1000110121100,[.raw 2 0x1fd775f 10 0x13d0224020206013702]⟩,⟨2,0xf620c721dbf8b22979e6512,0x111001020011,[.raw 2 0x357dff5 10 0x13702013d0224020206]⟩,⟨2,0x228ac616efb0eb61c6f858b6,0x101201010001,[.raw 2 0x377ddfd 10 0x13b02012f020c020106]⟩,⟨2,0xb469ffce120382f6f00f7a0,0x1100101011012,[.raw 2 0x17ddd77 16 0x13902240401360133012f012c012b0a]⟩,⟨2,0x16da0a6e64da1ab374fbaca8,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020137020c04]⟩,⟨2,0x1d7b5f10467f51d31be95e27,0x10210101100,[.raw 2 0x3df775f 30 0x12f024b3b01873932344b33322e032701dc24221d0e182213040e028e17]⟩,⟨2,0x5c4d1a90e487e62bd2dbcd6,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013702]⟩,⟨2,0x4b24786674128daa3616eeda,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1330201380130012b06]⟩,⟨2,0x1b86606794ecdc93bcbc31d6,0x1012010000111,[.raw 2 0x1df7fd5 10 0x133020130012c012b06]⟩,⟨2,0x31337508f470dd090333fff0,0x110020001111,[.raw 2 0x35fff55 29 0x132020a3d0a3b05360f343c310530192f192e0327021d181914185019]⟩,⟨2,0x15ca6b0e4dc0273e0bbe785a,0x210010001111,[.raw 2 0x3df7f55 35 0x132027d3d01e13b7d3a3239323602de344b3101af3006291327142032191e1305bc1b]⟩,⟨2,0x2694395c9e230495ba772048,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x1a4b163ec9c368710a48a910,0x110012000111,[.raw 2 0x35f7fd5 6 0x13802013002]⟩,⟨2,0x2851e8236be6d4b6fb40f7ef,0x1010210101100,[.raw 2 0x1df775f 10 0x12f020c04013b020104]⟩,⟨2,0xed5c2ab45eb78ff5c54379e,0x1002001110001,[.raw 2 0x1ffd5fd 29 0x136020f3d053b0f350f3314320a310a2e192b022714240a1d04182319]⟩,⟨2,0x92ff97a3ea13762783af5db,0x10210101110,[.raw 2 0x3df7757 10 0x12f020104013b020c04]⟩,⟨2,0x13b075b46f2083bcda62226f,0x1010210101110,[.raw 2 0x1df7757 10 0x12f020c020106013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7025.length) := [(0x3491b204ba2e352f9827795c,1,42),(0x12f9e4792bc41b2c4d808d8b4,13,57),(0x541803a1421a676a0d639f60,14,53),(0x9308ab7d9a1885cc1e344562,15,50),(0x1a1c4c6e9400468c89e5cb76,15,57),(0xc08730c4b0ae8d8ecf9c6b60,16,16),(0xd038b70a1173dc5e9e96aa4,16,33),(0x10e8aff6d4ff83e28daab67ac,17,52),(0x184f6b13b6bb6c2fe380260e,17,57),(0xbec7791eac98db8d7835d2da,18,57),(0xf615652f73fed8bad49e8c18,19,52),(0x4fc4404c1a3275525f889bae,20,52),(0x1019df5a47d657f98888775c2,22,46),(0x476e67ca8a98c92f5d7d3320,23,61),(0x123020f8854b8d9272462c7ae,24,54),(0x960ada88c7c17524d773e0f2,24,61),(0xc1afe6fa9ca97d35597c510,25,25),(0x1ecd0ef2810f215cdf0519d4,25,29),(0x16288cb3163aa4af0285cd0,25,39),(0x114c14d945a255773ebe404a0,25,48),(0xac5ece7005528d3412e26e2a,25,53),(0x518590e82c421e02c5c7c226,26,61),(0x1329158169df614ba37d578ac,27,54),(0x235d9b2c9e3bd264bd8aa504,28,36),(0xc8560c1858b90328a6a69fc4,29,29),(0xd0611ac6fec1d4c030de786,29,39),(0x22890595c3b914f5ecbf8c2,29,42),(0x42b8f874ca4b850b00215610,29,52),(0x3ffec29b0b6209ff55100dfc,31,50),(0x140051dd15531225f75ed960,32,33),(0x11b1384c9c7e854e300bf57be,32,48),(0x25a873f5d79d67eb691d8fe4,33,33),(0xaf3e1c399c7acaa4ee501c8a,33,57),(0x3bab659e98b8eb865db591c0,36,39),(0x8004f7f68504dc96f2a48432,36,40),(0x28c863083f1549d39a3aa03,38,43),(0x1395859d29cb67f4eb316a4c,38,53),(0x3bf851c5028135ce3ffd40f,38,54),(0x3d351e683548c9b3e387a2d,38,57),(0x58d2588e1d34297515ea503,38,58),(0x4976a50e2bba02a0b0daa46,38,59),(0x1ececb87c1dc8479b871fda,39,39),(0x1e02a6184abcf37e5adc7f19,39,43),(0x5126f42beb77eab5aa69a410,39,46),(0x490265563140e2cacab7aa52,39,47),(0x140db2602dc2a72eaa2dd59e,39,52),(0x1dd4c8078e7f173b693d258a,39,56),(0x27e89a8332b512b83ccc33a6,39,59),(0x11068370b3781638bef6bd75,40,49),(0xc5e12afbb7ca7601b5bc232,40,50),(0x196d84d560d4a8a247a2ab4a,40,61),(0x3431f3287b2b421aad9e7929,41,53),(0x4e8d28cd8a7528a0bd573782,41,54),(0x84ea135a7c5b7a0da859625,42,46),(0x10b681a42cf721303eb4e7ae,42,51),(0x25c5afa24098bd29c3548ff6,42,53),(0x4f21428cba6d2c69b8ee9f2,42,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t7025 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7025

namespace W113Vega13.C00.N7026
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7026
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7026.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xb60c7571be677319e1007e,0x1101021010011,[.raw 2 0x177ddf5 31 0xf3c193b1939193419322d2e0f2b0127041f0e19041806100e0d5a1b012f02]⟩,⟨2,0x1c2f5590701cf89a45099a,0x1121001010011,[.raw 2 0x177ddf5 8 0x137020c04012f02]⟩,⟨2,0xb3eed441d4f4f24e02f856,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201380133013006]⟩,⟨2,0x1b688af1fadb6290127f3e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3c3ccd703e43990fd3f8c8,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b020136012f012c020c02010a]⟩,⟨2,0x3a56289e9cda268677bcd0,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x1a4af098dd8c27acaa90304,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d02013d020304]⟩,⟨2,0x5b8ef332cce7d2565b21e4,0x1001021010011,[.raw 2 0x1f7ddf5 26 0x12e02193c32324b2f4b2b012a01290128012701260a10019615]⟩,⟨2,0xd1b73f797af48f88f425ce,0x121001010011,[.raw 2 0x377ddf5 8 0x13702012f020c04]⟩,⟨2,0xce35f3e8852f10f0855b28,0x101201010001,[.raw 2 0x377ddfd 10 0x13b02012f020c020106]⟩,⟨2,0x36d44f44b223ea8b67ef86,0x1101201010001,[.raw 2 0x177ddfd 10 0x13b020c04012f020104]⟩,⟨2,0x2b3358b0f84413874cebe2,0x1011011200011,[.raw 2 0x1d75ff5 14 0x136012f012c020c02010a012b02]⟩,⟨2,0x3fb44cece5735cb13e44a4,0x10120101100,[.raw 2 0x3ddf75f 31 0x12f020f3c193b1939193419322d2e0f2b0127041f0e19041806100e0d5a1b]⟩,⟨2,0x5d82ca04397b3dd33551e4,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020137020c04]⟩,⟨2,0x650c27dfb921768e81c7a0,0x1000110121100,[.raw 2 0x1fd775f 12 0x134012f012e020308013702]⟩,⟨2,0x1f2ae3728becbd337060e4,0x1010210101100,[.raw 2 0x1df775f 10 0x12f020c04013b020104]⟩,⟨2,0x421700f61c66ac9d6269b6,0x110010001112,[.raw 2 0x35f7f57 27 0x13202193d053b018736012a6e24141d14180a170c140a1201a015]⟩,⟨2,0x53efd9c5d30ae479c97a64,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x2004416e50fe49829ecf0c,0x112010000111,[.raw 2 0x35f7fd5 10 0x133012c012b06013002]⟩,⟨2,0x73d875cd0140c92aab7da,0x110020001111,[.raw 2 0x35fff55 30 0x13202323c4b3432314b30642f7d2e192b012904270a1d1e19141801af19]⟩,⟨2,0x11aea2810cf22afc54367e,0x1012010000111,[.raw 2 0x1df7fd5 10 0x133020130012c012b06]⟩,⟨2,0x272d9defe532d18c70b2a0,0x1010010101112,[.raw 2 0x1df7757 12 0x13302240223020308013b02]⟩,⟨2,0x1c8437358c1261bf1e63c2,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1330201380130012b06]⟩,⟨2,0x220a01b9b2dc8b447666c2,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1380133013006012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7026.length) := [(0x51a2ce28744fc11d43fd04,1,39),(0x28f892c93082568ac700d42,13,57),(0x8eb3e101560e6ac3b3d5be,14,50),(0x1939f47c0429219048b922c,14,57),(0x1cf946004133ac163c4a8ec,14,61),(0x1e9eef2a6b261f139ce9da4,15,36),(0x1bf02214867aea39d12ed7c,15,50),(0x39c7bd5fbddcc33e99da80,15,57),(0x4c025e0578c8495e5b0125c,16,36),(0x166c4e8fa2c8ab368bf6c00,16,52),(0x184618e2cecb64e6f36184a,17,43),(0x120e6775b80b6bc811378c4,17,57),(0x2f2902622024533a75d7e20,18,46),(0x10746a746ba881520762f14,19,43),(0x26d2a0d0f5c3e477a4c71c,20,20),(0x9b37c11db2426256a8c46,20,48),(0x18dddecf0a730892cfdde0,20,53),(0x1124ea9650c2a895c56095a,21,53),(0x1bd74440e91d5819e5c5b72,22,46),(0x29acbabaec88cc82b4d5786,23,53),(0x5345ca6e42e606c24603c46,24,54),(0xcbb1cb892e81b685992564,25,25),(0xf4c910e059da2b37fc3ac8,25,35),(0x1d51fa0232111eac023d0a6,25,43),(0x1ef928c45cd6c2cd07e5ebe,25,54),(0x1405d158fb6b4b0996acffe,25,60),(0x9ff8d3b5bf162356ee47b2,26,57),(0x7f583f58fbc5c0cf2ddc0c,27,53),(0x25131e531db722b3d11678,27,61),(0xa8a2f7e85a77980701faac,28,46),(0x4e71ef66fd68c9e9afa044,29,29),(0xf1f986965c6e3206816d14,29,46),(0x24e41b0f5e5918894714964,29,48),(0x8b361a2c325a1cdcb9add8,29,54),(0x1ac6de93e21022bd5f308a6,29,58),(0xd126059e6be9df5fe3c7ba,29,59),(0x759ad2eac785fd30b68020,30,54),(0x1a57dc14ed7f7dbecd9cca,31,61),(0xcb7102dca67b865f84598,32,43),(0x7dd26ec87f8b70f635b642,32,48),(0x9b975e95f9f8a35abcbb10,33,53),(0x1ef437f7b29f6e26c68d302,33,57),(0xfbf5cecbf683024600e1ba,33,58),(0x1fbb72e7215df1e6a950dd0,33,59),(0x72e03cfd66f3becebc5be0,33,61),(0x489759c8cdc5a38ca81f4c,36,40),(0x10c74bd962f85727508f92,36,42),(0x2985ffcb02e174c07e6c14,38,43),(0x48ab346dd94d93d7a08875,38,54),(0x2c5c9e1c191e0b1b720d26,38,57),(0x22b7ab0017a1ce62873f2,39,39),(0x1670e0dafc2292e4bd5261,39,43),(0xc214e65702dd5273b390de,39,46),(0xc7b0e0164cd2aa2e7fede8,39,47),(0x206d47a4cf3e7da22a740,39,51),(0x893294c352b6c68c881bc,39,53),(0xe4fd9365b3fef05569c28,39,54),(0x28940fe415b4be01268510,39,61),(0x1479d51a03414ff7f8cc41,40,47),(0x27a5df5a18fecf5ff426dd,40,50),(0x2d8f691ffcee5778984dc6,40,54),(0x6a077028c7fc8c76605dc5,41,54),(0x136fd3f9a09738e36fe1db,42,46),(0x18a907294d1337d5c45822,42,53),(0x60d7dcc0d55d28d664dfe23,46,61),(0x12313d2efe7c2d708171658,57,57),(0x9c90436813463d8319446e,59,59),(0x5793c5c6da8b5d7b2d3dd9,61,61)]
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
theorem conclusion : AffineWireTree.Solves t7026 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7026

namespace W113Vega13.C00.N7027
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7027
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7027.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xe6104f93741bb7232d76fe,0x1000110121100,[.raw 2 0x1fd775f 12 0x12f012e012b020c08013702]⟩,⟨2,0x1b57efdec6d5fa1bab15d2,0x1011011000211,[.raw 2 0x1d75ff5 8 0x133020604012b02]⟩,⟨2,0x4f63724dba67549dbfb3e2,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x20f45bd3e725c85a863fb1,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x46aa999e3dc9635ac77467,0x1121001010011,[.raw 2 0x177ddf5 8 0x137020c04012f02]⟩,⟨2,0x7640eee187405a0bcb1cfe,0x110101010002,[.raw 2 0x35dddff 28 0x13102553a2339553655353232232d232b022a02270c1a0612019617]⟩,⟨2,0xa73fbe382b4ed06c6dbc0,0x1101001012011,[.raw 2 0x177ddf5 6 0x13902012f02]⟩,⟨2,0x367ab4a8066c3a50e43076,0x1101021010011,[.raw 2 0x177ddf5 27 0x19397d34643202c52e7d2c642b012804271e121e0d02c515012f02]⟩,⟨2,0x949da560fd4d1c50bf08c0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x152cebb9a086eb999a17f6,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0xcf6e7d9d92831e87d00dd0,0x100100111200,[.raw 2 0x37df57f 8 0x12b020133020604]⟩,⟨2,0xb2ecd84d4d3f3e7eb58920,0x1001010101112,[.raw 2 0x1f77757 28 0x553a2339553655353232232d232b022a02270c1a0612019617013102]⟩,⟨2,0x36837ab56287e17ddf0808,0x1001210101110,[.raw 2 0x1f77757 28 0x7d3a193919364b35192d192b012a0427141d1e180a1301af17013102]⟩,⟨2,0xd82a0829c4092a9962762,0x10120101100,[.raw 2 0x3ddf75f 27 0x12f0219397d34643202c52e7d2c642b012804271e121e0d02c515]⟩,⟨2,0xaa964c9d06408a033446e,0x10110102100,[.raw 2 0x3dd77df 6 0x12f02013902]⟩,⟨2,0x6033404617df6fa50e51a7,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xff182cd4468db8319a8db,0x121001010011,[.raw 2 0x377ddf5 8 0x13702012f020c04]⟩,⟨2,0x67324d09649a532c0fb5cc,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020137020c04]⟩,⟨2,0x1f3002f169fcf177df85d2,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013702]⟩,⟨2,0xcd59adf2b32aed9ba210,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013802]⟩,⟨2,0xc2055889b8d823220b5cb8,0x110020001111,[.raw 2 0x35fff55 25 0x13202053605340a3105300f2f192e0a2d0a2b0127021d1415]⟩,⟨2,0x6b27fbb624f0fc2f175d0,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x48f7285748e8454a163660,0x110012000111,[.raw 2 0x35f7fd5 6 0x13802013002]⟩,⟨2,0x30a880e24533f050460000,0x1001021010011,[.raw 2 0x1f7ddf5 26 0x12e0219343232642f322c4b2b012a0228012701260a1001af15]⟩,⟨2,0x4550b960a4f07ac8b826b6,0x1012010000111,[.raw 2 0x1df7fd5 10 0x133020130012c012b06]⟩,⟨2,0x3d0822c9182b99675b35b8,0x10110201110,[.raw 2 0x3dd7f57 34 0x12f020104643902c53601c834193201c82c642b042801270196231e121e0e03db17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7027.length) := [(0x2f50b5a3cc4c5bf2e8d2fe,3,40),(0x47aa277eb8afcfa24918b8,12,13),(0x18102e4eb90d64bf8ab1d0e,13,45),(0x93f19a2f14024670237a6e,13,46),(0x14c5ca9089edb7c84d81a04,14,50),(0x9fd47db0311ec50a16567c,14,57),(0x484ca015190f166c25adaf6,15,50),(0xbefbe828fe7050f3302f30,16,49),(0x17100303990157d0601df6a,20,58),(0xc156ff4b73cc52c75c4b54,21,58),(0x2596123f4e2d57f16177e60,23,35),(0x40742f24e2118d13e33e078,24,35),(0x1f7f63307181970826d231c,24,48),(0x392ba0668914dc083838740,25,53),(0x140699b77a41995e54d5598,26,54),(0x32c56fbb100e63209ecb29c,26,58),(0xe1b8760af4629bdedab56e,28,54),(0xf97a8825e17e3c96b76240,29,29),(0x1bc14b7832bae1138f4b06,29,39),(0xd541ad7f5349c46712375e,29,48),(0x3c2645b10ce5b8aa484c756,29,49),(0x193b59047b8455bf1b61670,29,58),(0x1d619f0388d07dd63a8aecc,30,54),(0x2f39096732b523a9d531c0,31,32),(0x26584161334dbf3ef06b84c,31,35),(0x10942e2ad376f72a216b6f4,31,53),(0x6a690d4750db05337dfb7c,31,55),(0x186406a444af041ffa082e,32,39),(0x49ffd928542c3f2d30a4e8,32,43),(0xbc9c4c56ab80c3852d21cc,32,47),(0x2694e31b4067aa54f407044,32,54),(0x176f087f740b1891a206eda,32,58),(0x698c477f3b04b35c5349c,33,39),(0x3f422b026c95f9c35f85ca,33,49),(0xf384149dcd1c911f8ff114,33,50),(0x185cd4e8b8dfdaa9714537e,33,58),(0x17c791c5678fb30b6b5189,38,54),(0x2171a278f26f861fc66e74,38,57),(0x70910b4ddd82535b0217be,38,58),(0x12331db2cff3fc275cb82,39,39),(0xe3567deea40119af9e745,39,46),(0x2d3f2bc054c0c223021d33,39,51),(0x6ce4449311f083bb0db91,39,52),(0x3efb620a623eb1c47461c6,39,53),(0x11e58e256e28a9b975e29e,39,55),(0x4be6b032b138ce1cddbd02,39,56),(0xb6978da7d337f2af8e4a0,40,46),(0xfbbca50073aae71a3590c,40,47),(0x20d6c013f66ea713354a09,40,48),(0x1701ce8bf84432b72749d7,40,49),(0x7a691db91c91e10660e28,40,51),(0x2f37f47c41b2207c468887,40,53),(0x176b63abdc867847893a28,41,46),(0x2c77f7bf2152a94c13a69,41,47),(0x38476e4fb8c25bd2f150db,41,54),(0x26fa0f6cc930e19dcb05e6,42,53),(0x25f9e9104ec6da136e17f9,42,54),(0x72ff96ffff796301b0d48e,42,58),(0x1e34f50dab2ae2888f07456,43,43),(0x4d9abc10239b9e0feaad622,44,53),(0x45adb9e315515419f08a598,47,47),(0x144204a3175701829e2ac59,49,49),(0x22a16be3e8be96b0f3bcf5c,51,51),(0x1774f9f8f2397ca07e56a9a,52,57),(0xd11c5d14c7c8eb39aeca8,56,56),(0x3071e5a2feeeed7c0d855c7,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t7027 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7027

namespace W113Vega13.C00.N7033
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7033
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7033.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x6a431b58e9931b50aa46c,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013702]⟩,⟨2,0x7d3adf3938d3e9e1acd4a,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f020a3e0a3714360f32052e052d0f2b0127021a021908132317]⟩,⟨2,0x25b2d5d143a2ce79f9836,0x1101201011001,[.raw 2 0x177dd7d 8 0x13a020139020104]⟩,⟨2,0x245872231bfd3cbad4ad2,0x1000110121100,[.raw 2 0x1fd775f 25 0x193e0f3c0532052f052d052b3224021a101802102815013702]⟩,⟨2,0x12e36bad7d74667db59a0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x134020304012c02]⟩,⟨2,0x2874988f6b1945378c0,0x10110201110,[.raw 2 0x3dd7f57 31 0x12f020104053e0f3b233614341432052e052d0a2c0a2b0127041908123219]⟩,⟨2,0x687a72fa6649335803310,0x121001010011,[.raw 2 0x377ddf5 8 0x13702012f020c04]⟩,⟨2,0x386d153d66695e32ea5ec,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x24f2293a35f4fe1961c20,0x121001010001,[.raw 2 0x377ddfd 19 0x13b020a3e053c052f1424021a06140210140f]⟩,⟨2,0x21e6a94a70d97d8ae76ea,0x110102010001,[.raw 2 0x35dfdfd 10 0x13102013c020c020106]⟩,⟨2,0x51c6807a9b8b66eca27c,0x110101021110,[.raw 2 0x35ddf57 31 0x1e3e143d193c0a390f3505340f30052e142b0a240221081d0a01191b012d02]⟩,⟨2,0x87068b25487938e750362,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x12d020f3e2d3d2d3c05320531052f0a2e052b1e240221061e0c1d3719]⟩,⟨2,0x38a0b0233aeb8da92c3a,0x1001010120001,[.raw 2 0x1f777fd 31 0x12d021e3e143d193c0a390f3505340f30052e142b0a240221081d0a01191b]⟩,⟨2,0x1791b8c63e07508afc2aa,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1350134013006012c02]⟩,⟨2,0x34d9289ad5cf79587620,0x1101001210001,[.raw 2 0x177ddfd 31 0x53e0f3b233614341432052e052d0a2c0a2b0127041908123219012f020104]⟩,⟨2,0x409aee3f846b7ff1ac4e0,0x1110001020011,[.raw 2 0x15fdff5 37 0x13e0201a03c3239018732552f01872b02280a200a1f141e018a1d281a2c1901ca1803f91b]⟩,⟨2,0xe2769bdab89d9ec182a4,0x1001010210001,[.raw 2 0x1f77dfd 26 0x12d02283e143c23363735372b0427018c243c2304210e1d4115]⟩,⟨2,0x2f99a046bc09343a68d2e,0x100200111100,[.raw 2 0x37ff55f 12 0x12b0201330130012c022408]⟩,⟨2,0x4180132c9236eba742d0a,0x120010001111,[.raw 2 0x37f7f55 29 0x1320201963e193b0196397d3601963001270426321d0a183214029315]⟩,⟨2,0x289cef22111b6c07140ec,0x110020001111,[.raw 2 0x35fff55 27 0x13202193c3239193419313230642e192b0229012802270a187d17]⟩,⟨2,0x75cd92a47bf9215cdaa30,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0xf8a5b866df54044471b4,0x110012000111,[.raw 2 0x35f7fd5 6 0x13802013002]⟩,⟨2,0x567581feefe72727c9a,0x112010000111,[.raw 2 0x35f7fd5 10 0x1350134012c06013002]⟩,⟨2,0x18c82c8209a0888c96c0a,0x1012010000111,[.raw 2 0x1df7fd5 10 0x133020130012c012b06]⟩,⟨2,0xc2763f5fb4c0becd8d12,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013802]⟩,⟨2,0xcde67d7e002ebaec40c0,0x1001002110001,[.raw 2 0x1f7f5fd 29 0x136020f3e2d3d2d3c05320531052f0a2e052b1e240221061e0c1d3719]⟩,⟨2,0x1723419f6117b8eca7c04,0x1021101110000,[.raw 2 0x1f5d5ff 29 0x1963e193b0196397d3601963001270426321d0a183214029315013202]⟩,⟨2,0x13603ecc9bc54d0883354,0x1001121110000,[.raw 2 0x1f5d5ff 27 0x193c3239193419313230642e192b0229012802270a187d17013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7033.length) := [(0x398075b9f94c5b90529f2,1,39),(0x4f27d7c24fd62dde5d64a,1,42),(0x1fc6f0deaecbbd2cfb1fc,3,38),(0x5f21cf398bc68407c384,3,40),(0xdd7fae6b388f921e12562,14,53),(0x102bf9397873b51defec,15,50),(0x6380c445e449c53a0b1a,16,52),(0x126b8e7bae64cb19c11d6,16,62),(0x2fa85abc941b22af794f8,17,29),(0x7b25518fcda97cf587a8a,18,43),(0x1700f6278a45eb8b62099a,19,43),(0x4579c63d55ed76940e40,19,53),(0x9b7e631414835789a7d14,20,43),(0x45385dde3b52a6b5075a0,21,60),(0x84b06ba1147c452aa58f6,22,46),(0x15055cc3f62be7f473a71a,22,61),(0x470aece5350caeaaf50a,23,43),(0x42229c71315b73059ef670,24,54),(0x2f553f09c4ee645afbd7c,25,25),(0x4ca9ab2cb2bd1d124787a,25,60),(0xecc32c97e0555ee678c2c,26,43),(0x17135899a72acbc43dde38,26,46),(0x18d00703fcbaf1729a5ce,26,62),(0xd4934b70e1864ee9f3d8,27,54),(0xad419511a7350b3f2d41c,27,60),(0x10a0d5eabeda8968349e8c,29,29),(0x3457c53f87ce26f7198fc,29,51),(0x3a77428919813cdda1676,29,53),(0x178c0e39812a302c0487d6,29,60),(0x18d00703fcbaf1729a5ce,31,62),(0x208921300cd734186d012,33,43),(0x308314dc9c4cf5b5edfe2,33,52),(0x8f319173ee004a128bcda,36,39),(0x39a19a7da87a638c0c690,36,41),(0x22671b054f8b5bbb9ae8a,36,42),(0x1a3fcbbbdf20bf705e135,38,43),(0x15d8f72a0cab5791af029,38,48),(0x4084664663c9634c83bd,38,53),(0xe4bec5d27250b6b97e25,38,60),(0x599863bac41e6954286,39,39),(0x28835594d6b301fab0562,39,48),(0x207a2842286a4ffa4c95f,39,51),(0x47554e6542e4f4481fec8,39,52),(0x37673daed443d012de195,39,53),(0xc3bc0359f9fed8b0943b,39,54),(0x3f51d58d49f1b8e18448,39,57),(0x4eb5b0ec7378dafeae1c0,39,60),(0x1bfe4af7ab7f6061b6439,39,62),(0x36260fa38e6291023960,40,43),(0x176f22466c8aa9d2311f3,40,48),(0x2230741b9966fe536c222,40,53),(0x6ebf9d6d8c9ff8898761,40,60),(0x2a516620dc66e3dd4b5d7,40,62),(0x13a51b9bf7ef34dbe8a1d,41,53),(0x2d25410cbfc6732a1d121,41,54),(0xb55447769ccd80dbe200,41,60),(0xe0b8ebdf38df0941f364,42,53),(0x2bad07ee7b7c93f2300ed,42,62),(0x2a842e03d0e7d6d243bb0,46,55),(0x2e777641b493e36a020e38,46,59),(0x39c2796f62d884e68b59c1,47,47),(0xa5d51171348d09da0aec1,47,57),(0x7ba18233608d6ef476cef,58,59),(0x569251cfeb82d62e60027,60,60)]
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
theorem conclusion : AffineWireTree.Solves t7033 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7033

namespace W113Vega13.C00.N7034
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7034
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7034.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1d899f25cc060345c4,0x110201010001,[.raw 2 0x35fddfd 10 0x13102013e020c020106]⟩,⟨2,0x25e090e6c5a95aff4,0x110101010002,[.raw 2 0x35dddff 14 0x13102013e01360132020c02010a]⟩,⟨2,0x2d3467e76731f69e6c,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020137020c04]⟩,⟨2,0xfd6632840c9ee28f4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xc015b4dc109b273a4,0x10110201100,[.raw 2 0x3dd7f5f 17 0x12f02013a01360134012c02230401020d]⟩,⟨2,0xcad2c8841893b3a9c,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x5ec8b33b911113bec,0x1101201011001,[.raw 2 0x177dd7d 8 0x13a020139020104]⟩,⟨2,0x5fd30d5a5230d7506,0x1101201011011,[.raw 2 0x177dd75 8 0x13a020104013902]⟩,⟨2,0x95df82af8afea16cc,0x1001210101100,[.raw 2 0x1f7775f 10 0x13e020c040137022404]⟩,⟨2,0xab8d86e2f31d64d80,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020134020304]⟩,⟨2,0xbae396f6de7eb3b30,0x1001010101112,[.raw 2 0x1f77757 14 0x13e01360132020c02010a013102]⟩,⟨2,0xc3619eb50fea22754,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x12d02013d013c0137022408]⟩,⟨2,0x7682f3f1129aa476e,0x10110201110,[.raw 2 0x3dd7f57 17 0x12f020104013a01360134012c0223020b]⟩,⟨2,0x24195b13d7ef39800,0x1121001010011,[.raw 2 0x177ddf5 8 0x137020c04012f02]⟩,⟨2,0x1c4ddad8dcd0b799f2,0x121001010011,[.raw 2 0x377ddf5 8 0x13702012f020c04]⟩,⟨2,0x96b0db20e8b830414,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013202]⟩,⟨2,0xbb34d60b434254ab2,0x210010001111,[.raw 2 0x3df7f55 10 0x1320201340130012c06]⟩,⟨2,0x832383f02a0a2da3e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x365195229f294121e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13802013002]⟩,⟨2,0x1cda656a5db140f80,0x1012010000111,[.raw 2 0x1df7fd5 10 0x133020130012c012b06]⟩,⟨2,0xe8b008722d0cd14a0,0x1001010101102,[.raw 2 0x1f7775f 14 0x13e01360132020c080137022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7034.length) := [(0x1056b0148f4b564108,1,42),(0x13fbd2ef16bc340ff18,1,52),(0x2fec8053e0b52a8416,13,46),(0x28199ee8692342a54,13,50),(0xbeb3738da238b4b88,14,46),(0xe72b9b239c9c25458,14,50),(0x111639465de62bd362e,15,50),(0xc7c0bbf04cabd7dc96,15,54),(0x69d547f44d8be1f498,16,35),(0x4820a13637a68f215e,16,48),(0x972bcb1b956053cc4,16,60),(0x5ddd58cb59494a4ffa,16,61),(0x220dbcd3878e3364ce,17,43),(0x21a4c4d2786f965fa6,17,46),(0x292835338201bf3672,17,52),(0x191af07b6bcc83f1b2,17,54),(0x3482d1d9a5b9a814ae,18,54),(0xdd2df51b8832ea872,19,52),(0x1ec5bc531b4a31f548,21,50),(0x8589928b3fad8562d0,22,36),(0x20525246d3c2567d12,22,46),(0x1e0cc50667f08ec846,22,50),(0x24d8454557d3718d30,22,60),(0x4f832f69c57fdc2610,24,48),(0x19ed1c4e96e591620,25,35),(0x5c9e4123297ce5600,25,43),(0x4bc4e92ea76188e1e6,25,50),(0xce18b0b18f7e14ce2,25,57),(0x30fb891cf0c94eebde,25,60),(0x964e8ed82a01e04b3e,26,46),(0x15dd4f428c196a3040,26,50),(0x1ff57e96a28adfdbb0,26,52),(0xda4087da296acb9ec,26,54),(0x3db91f8deae67f4778,26,60),(0xa280abb2e397ddeda,27,54),(0x19263bd5c324f7a020,29,29),(0xacac40746e71c1320,29,33),(0x4fd7bda4fde2cfe030,29,46),(0x21098cd8e5f09ea104,31,50),(0x10e27011141cf3304d8,32,36),(0xa61d3cdda5066fca,32,39),(0x40180ad4d5ebb308a,32,50),(0x48a71066a9372a5c14,32,60),(0x1578de6c25a1445f08,32,62),(0x539799b13645afaee,33,39),(0x391a2eb63279a59b30,33,50),(0x5e4263d92ec9676170,33,54),(0x26da25a6728de167bc,33,58),(0x388dbf9ad78e964c3c,35,60),(0x2a64251493dc795ab70,35,62),(0x1188ae41574402fe70,36,57),(0x6396a71324af8731a,39,43),(0x7a7554661439f0d0a,39,46),(0xd862344422b2340ca,39,48),(0xd394d81f7ff1e4b20,39,51),(0x151c245ec32bea978,39,53),(0x45626d67c3c9c52e2,39,57),(0xabd96ed90a94c9231,39,60),(0x41c9fee50e5a388fd,39,61),(0x3821fa0e2e60a450b,41,60),(0xf3df48d8014d6bf6,42,54),(0x64e5b95d328ace4da7,43,43),(0xd3f44e53f92f42228,43,52),(0x76647b64b4e7baedff,45,48),(0x1eeb37e18f15b452a9,46,52),(0xcd8e37e86603ef474c,46,59),(0x15f12a64130f9b037c,48,52),(0x24683c76c01ea12f7,50,56),(0x779a44c00298b57442,55,60),(0x56eb8622389a50a7b3,57,57),(0x431f5710f234fa759e,58,59)]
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
theorem conclusion : AffineWireTree.Solves t7034 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7034

namespace W113Vega13.C00.N7035
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7035
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7035.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x123f6917f82cf9770bc,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020137020c04]⟩,⟨2,0x64ca3f4838c414e236,0x1101201011001,[.raw 2 0x177dd7d 8 0x13a020139020104]⟩,⟨2,0xb81c00b61f7f16129a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1e19ed2d86648cfb2,0x1020110101110,[.raw 2 0x1fd7757 10 0x12f020c020106013b02]⟩,⟨2,0x3cc599f7481a2168e,0x1020110100110,[.raw 2 0x1fd77d7 12 0x139020c020106013b020304]⟩,⟨2,0x1b9ea180634ff4260c,0x121001010001,[.raw 2 0x377ddfd 10 0x13b02012f020c020106]⟩,⟨2,0x1b9d78d0a0ddec86d06,0x121001010011,[.raw 2 0x377ddf5 8 0x13702012f020c04]⟩,⟨2,0x7beb0cfb1483e1f222,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x3e3818a23c5000354,0x1011011200011,[.raw 2 0x1d75ff5 14 0x136012f012c020c02010a012b02]⟩,⟨2,0x2f5d0926f1097baf10,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020134020304]⟩,⟨2,0x1a683255862495bfb2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x311cf088798fdcbb56,0x110102010001,[.raw 2 0x35dfdfd 10 0x13102013c020c020106]⟩,⟨2,0x3950c5b43bf73aeea6,0x1000110121100,[.raw 2 0x1fd775f 12 0x134012f012e020308013702]⟩,⟨2,0x67d4516f46ed130038,0x1001101110002,[.raw 2 0x1f5d5ff 30 0x233d233a01cd36032a01dc2408211e1d1e18081716140812028417013202]⟩,⟨2,0x37b392abff33103344,0x1001121110000,[.raw 2 0x1f5d5ff 31 0x193d4b3919346431323001962e322b0129022807271e19281801e119013202]⟩,⟨2,0x14d8ca5e0ab1e4bf18,0x1021101110000,[.raw 2 0x1f5d5ff 12 0x13901370130020c08013202]⟩,⟨2,0x2714df18d2b3bd67a8,0x1201101110000,[.raw 2 0x1f5d5ff 10 0x1340130012c06013202]⟩,⟨2,0xa26d6aee4384f20604,0x110020001111,[.raw 2 0x35fff55 31 0x13202193d4b3919346431323001962e322b0129022807271e19281801e119]⟩,⟨2,0xb4fc2bf1b69fe6daa,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x928bad96e608a6c2b4,0x11011000211,[.raw 2 0x3d75ff5 32 0x373d2d3c283928382835503314313c2e032718210a1d021501a5190134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7035.length) := [(0x3a1e1c517aa7c54a6c0,1,18),(0x45bae6f5243f9264280,1,24),(0x3b47ade00c9dc325340,1,27),(0xb02b490765497cba66,1,39),(0x608d8f8087d13ef1dc,1,42),(0x190ab2c1c77e2a6a56,13,46),(0x22f8eebe64871ab6804,14,46),(0x100a0f0567faa9aa0ac,14,50),(0x34dfd3fab52aed699a,14,51),(0x6ce9d63dec30c1679a,14,53),(0x5f809051c19102ee73e,15,50),(0x8f651d50f951e740fac,16,36),(0x1acfb84046e157a31f8,20,61),(0x15658a4fa8685e6ecf8,21,36),(0x8190a88e4560b426950,22,36),(0x7c2cf56a7ccd405c60,22,46),(0xbc4f83c7b64f2bfea,22,50),(0x1e7c37a3b2829403932,24,46),(0x12e72f8882533f653d0,24,48),(0x1474b91ce14c405df12,24,54),(0x39200e0765430d65724,24,61),(0x13fc073c9cffc0f73c2,25,48),(0xcde332921506e0ec28,25,53),(0x1dffc0bcc9ed9fa6274,26,46),(0x1e9cfacab39ff04ca26,26,50),(0x39c96f6841158fa565c,26,61),(0x2ee52ea6f525416a9f6,27,61),(0x289de71231e35113d82,28,61),(0x222e31b8e9e4b690d6c,29,33),(0x5c58077ca552df4eeb6,29,46),(0xeb54aa0ee51eb7b72a,29,61),(0x1eddff418bc586b4b1c,30,61),(0x5008ffdf7a82e94d098,32,36),(0xa373d76c914d443146,32,60),(0x2474ead35a54fc78,33,33),(0x26a2c0c5054c1e8c2a,33,39),(0x3d2ed7a82031f21696,33,49),(0x44d3f263c488b39d2,33,52),(0x245b60b1d4c41135b06,33,58),(0x193cc9b94058cde78bc,33,60),(0x225cb1a9a5d05659ec4,33,61),(0x10253ff1aa5f9230f61c,36,57),(0x1447adc17bfd5cde8e,38,46),(0x3be4a82a4fef8d864d,39,48),(0x1fd63d0b01c0e8cd26,39,51),(0x23235e2f6f05339751,39,52),(0x91de23823f8e2e4139,39,53),(0x59bcca232abbc54083,39,57),(0x29f63ec61935176254,39,60),(0x2122ff9c5d3961e624,40,46),(0x2ad86f545da9ab34d1,40,48),(0x409720170fd409d7a,41,48),(0x1195a7c5825c5b9f44,41,61),(0x1cb6f0e1f67b5ccb06f,43,43),(0x2033fe4c46543101c5b,43,52),(0x163bacea18c994da421,46,53),(0x1288fc3b6410370905,46,58),(0x271bbfaf987414ec6f8,46,59),(0xbb481cd3b96c5ab724,48,48),(0x7758b7a539f619bfb55,48,52),(0x211b54dd753f83ea7ad,49,49),(0x2c8142911103d8af596,50,51),(0x1330ae9f08bea29f4d4,51,51),(0xc223a39a93a8e4ffa6,51,54),(0x1d745ddfc63c7815e83,51,58),(0x1147adcf0f42bb4c585,51,60),(0x2df26eb828ee4890b4f,52,52),(0x33fb0b26bb8efa0dd9,52,58),(0x11aefbe1549417fcf56,53,54),(0x12a640f9135e1e715c0,55,60),(0x6a363843f7d8209a3a5,57,61),(0x174e08021b32dabb958,59,59)]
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
theorem conclusion : AffineWireTree.Solves t7035 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7035

namespace W113Vega13.C00.N7037
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7037
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7037.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xf6bae15b0369050018d02,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x156b91d2143c8521a62f4c,0x210010001111,[.raw 2 0x3df7f55 10 0x1320201340130012c06]⟩,⟨2,0x21a7d9cf766f6144425eca,0x110020001111,[.raw 2 0x35fff55 23 0x132020539143105300a2e052d052b0127061906181913]⟩,⟨2,0xdd7171e0ff2bbfbbdc31a,0x110010001112,[.raw 2 0x35f7f57 30 0x1320201fa3623352330042a028e240621281d281806170614141202ac17]⟩,⟨2,0x11cdb84ae50cb9441ffc04,0x110012000111,[.raw 2 0x35f7fd5 6 0x13802013002]⟩,⟨2,0x427130bd1fac657c6fb3e,0x1101201011011,[.raw 2 0x177dd75 8 0x13a020104013902]⟩,⟨2,0x10ba7775eee0be9a9989c,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201330130012b06]⟩,⟨2,0x5335de1b42e35587574a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x134020304012c02]⟩,⟨2,0x1f5ef2ed8f33e7d91eb478,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1330130012b06012c02]⟩,⟨2,0x29db755b897c1cc7ad242,0x1012010000111,[.raw 2 0x1df7fd5 10 0x133020130012c012b06]⟩,⟨2,0x1022d9f74732689274fd6a,0x100200111100,[.raw 2 0x37ff55f 12 0x12b0201330130012c022408]⟩,⟨2,0xaa85f4e9cf129b4892678,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xeca1ef1e232c1ed623002,0x100100121100,[.raw 2 0x37df75f 25 0x12b021e3d0539053619331931232e012608190c14020d3c15]⟩,⟨2,0x630fda9d8be35c76cb862,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201380133013006]⟩,⟨2,0x83de1338ac2c2a2e0a154,0x110001021011,[.raw 2 0x35fdf75 21 0x13d0205390a34021d021b02190a180215020d1911]⟩,⟨2,0x177471bedb5960f4b021c,0x1011011200011,[.raw 2 0x1d75ff5 36 0x7d3d643c0196390293363233019631642c03281127321f0196196e161e1404a61b012b02]⟩,⟨2,0x1087a8e9536903a946b744,0x1121001010011,[.raw 2 0x177ddf5 29 0x283d283c0f3b1e372336053423330a2e0227021a0c110a0d6e19012f02]⟩,⟨2,0x3d6c50b5bcd75ef42cb38,0x102101111000,[.raw 2 0x37dd57f 10 0x130012c012b06013302]⟩,⟨2,0x23be176911d9700f5d7736,0x121001010011,[.raw 2 0x377ddf5 8 0x13702012f020c04]⟩,⟨2,0x1811405e8080600aea90a,0x1101001210001,[.raw 2 0x177ddfd 31 0x53d0f3b233619341432052e052d0a2c052b0127041908123219012f020104]⟩,⟨2,0xdbecb10315335af1b165c,0x1101001211001,[.raw 2 0x177dd7d 25 0x143d053a19361432142d052b01270612061128130139020104]⟩,⟨2,0x58c056ee94092299c5df6,0x1000110121100,[.raw 2 0x1fd775f 12 0x134012f012e020308013702]⟩,⟨2,0x5b840d6c1e1629a3615b4,0x20110101100,[.raw 2 0x3fd775f 29 0x12f02283d283c0f3b1e372336053423330a2e0227021a0c110a0d6e19]⟩,⟨2,0x106c03656d3f0e86ba38c6,0x10110201100,[.raw 2 0x3dd7f5f 29 0x12f020a3d0a3714360a340f32052e052d052b0127021a021908132319]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7037.length) := [(0x1789c188166cc0d0823ad6,1,42),(0x1e19bf71be8b20e4fb6082,13,46),(0x31cbe6c698132c4f1d34b4,13,50),(0x17039272a73d45a072bde0,13,53),(0x337d673dfb54051bedf862,14,46),(0xef8f5aa70bab256485630,14,60),(0x4057ac7643d0a89e05a774,15,50),(0x3f8c5f507cb0be0ef0cf6,15,60),(0x43d1875daf1bace120a424,16,36),(0x4b08dbb62d7a5e22c65a8,16,61),(0x207a004ff77c1b94d1e12a,17,61),(0x35ec23f3fa7a83018ba55a,18,52),(0x1a0a6572d31b2f1b39316a,18,54),(0x26549d6ee252ebadb73284,19,52),(0x3fc84bb611058dd715f8d0,22,36),(0xfb3cd6bb3ed1e219682a0,22,60),(0x44358c3f8fb5ac4ae7666c,23,57),(0xa22c638de2c29bcabc23ea,24,48),(0xa7416ff5aaf60a968274,24,53),(0x1bcd58b39593f83c58077a,24,54),(0x1d9e7a109160d83483bce4,25,25),(0x2b74fd5c739c94d1baf0ac,25,29),(0x27d0f5d736338deb5efa12,25,53),(0x1eb698f48036827c69e322,25,57),(0xa40fec6221151f6a86926,26,46),(0xe31d10dd757961d476002,26,50),(0x2a61b7b6cdfd1260ad41c4,28,46),(0x33f8e874f38d39f1bed198,29,29),(0xff159cdda65de2528e6c,29,39),(0x2474eb451f32af64207112,29,43),(0x49375fbf5fea4cc226fd7e,29,54),(0x1f064f919cfcbd75e689d0,31,57),(0x1f3ce46b12d7d0e0f479f4,31,61),(0x7e8fea32f538c7ee2063e,33,39),(0x7ea768c20d0413783fbda6,33,43),(0x106ab60757983bf554d4,33,60),(0x7a01d3713e77c43f85c54,36,40),(0x202ef029fc2252a1d3c0ae,36,41),(0x1eafd0cb35bf64952efe2,36,42),(0x1677df3c83112a9481255,38,46),(0x7e8bc0e2fadb3e315fcf,38,48),(0xbebf6e61cf1bdd22747f,38,53),(0x62b392bfb42d70509e154,38,61),(0xa2de46b0d29fbe287d01,39,39),(0x1dd1bf21161f93f7ac685,39,46),(0x2c85bbce6c0bcbec78a7e,39,48),(0x371f570e512e3271c26c1,39,51),(0xc3a9fb50094e795856047,39,52),(0xd9886d45034aff8ead04b,39,53),(0x10d6e31ca9b3f31934e376,39,54),(0xa66c4ce4e41ae80206ce8,39,57),(0x4f3bb2031bb17a34fe5b3,39,61),(0x5fc5af28a4cbec95ad7e7,40,48),(0xfb1e97250b3e8c1c0f1f,40,51),(0x2445945abb27b42761789,40,53),(0x3d8aa8ae225716415b1fa,40,54),(0xbcaa8ac7cfe3126423e6,40,60),(0xf5ec9aaf059b866f9d62d,40,61),(0x1119456deccde6602f3395,41,53),(0x138b968e7dd35660489e74,41,54),(0x7c54ad0961c9c6e676fa5,41,61),(0x112332c479f2795b936374,46,55),(0x10845b72b84d6175d364d4e,47,57),(0x33ccc18586da56944711eb,48,48),(0x34b7429bf7e31fc07d829d,58,59),(0x20358b8274f7fe257b3f33,58,60),(0x2f6272c2a485dc1fa3043e,58,61),(0x1f50c1051351327a8509b6,60,60)]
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
theorem conclusion : AffineWireTree.Solves t7037 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7037

namespace W113Vega13.C00.N7038
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7038
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7038.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,64139,0x1001010100112,[.raw 2 0x1f777d7 14 0x13d013601320201080131020304]⟩,⟨2,64399,0x1001010101112,[.raw 2 0x1f77757 14 0x13d01360132020302010a013102]⟩,⟨2,0x1f943,0x110201010001,[.raw 2 0x35fddfd 10 0x13102013d0203020106]⟩,⟨2,34436,0x1001210101110,[.raw 2 0x1f77757 10 0x13d0203020106013102]⟩,⟨2,69083,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,44525,0x1101201011011,[.raw 2 0x177dd75 8 0x13a020104013902]⟩,⟨2,25236,0x1101001210001,[.raw 2 0x177ddfd 17 0x13a01360134012c0223020b012f020104]⟩,⟨2,77391,0x1121001010011,[.raw 2 0x177ddf5 8 0x137020c04012f02]⟩,⟨2,33695,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,14811,0x1101201011001,[.raw 2 0x177dd7d 8 0x13a020139020104]⟩,⟨2,0x21dd5,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020137020c04]⟩,⟨2,1584,0x10110201100,[.raw 2 0x3dd7f5f 25 0x12f020a3c0a3719361432142e0f2b01271e230a1302112d15]⟩,⟨2,83495,0x210010001111,[.raw 2 0x3df7f55 10 0x1320201340130012c06]⟩,⟨2,0x1d7f4,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,5816,0x110010001112,[.raw 2 0x35f7f57 35 0x1320201873d193c193902c5361930012a01aa242a212c1d2a1716140a13161203ae1b]⟩,⟨2,54241,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13002013202]⟩,⟨2,10579,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020134020304]⟩,⟨2,2587,0x1001021010011,[.raw 2 0x1f7ddf5 31 0x12e0203903903db3203902b032a10280d2703261e1e1e1c1e181e1007b617]⟩,⟨2,25108,0x1001011020011,[.raw 2 0x1f75ff5 23 0x12e02053c053b0537052f0f2b042002160214020f1913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7038.length) := [(4273,0,0),(8320,0,1),(8063,0,2),(8286,0,3),(8372,0,4),(8285,0,5),(8346,0,6),(8384,0,7),(8386,0,8),(8290,0,9),(8457,0,10),(8194,0,11),(8224,0,12),(4058,1,1),(8435,1,2),(8720,1,3),(8348,1,4),(8673,1,5),(8174,1,6),(8752,1,7),(8114,1,8),(8230,1,9),(8229,1,10),(7870,1,11),(8600,1,12),(0x1b2e2,1,39),(0x6c929,1,49),(0x4022de,1,52),(0x85e07,1,58),(0x69f81,1,59),(0x1076d0,1,61),(4351,2,2),(8595,2,3),(8323,2,4),(8332,2,5),(8227,2,6),(8291,2,7),(8177,2,8),(8537,2,9),(8164,2,10),(8599,2,11),(8721,2,12),(3492,3,3),(8190,3,4),(8089,3,5),(8270,3,6),(8170,3,7),(8828,3,8),(8010,3,9),(8495,3,10),(8682,3,11),(8168,3,12),(0x2d8d5c,3,35),(0x1cbd97,3,52),(0x6cef4,3,57),(4122,4,4),(8435,4,5),(8160,4,6),(8596,4,7),(8332,4,8),(8192,4,9),(8347,4,10),(8072,4,11),(8532,4,12),(3915,5,5),(8949,5,6),(7575,5,7),(8459,5,8),(8821,5,9),(8302,5,10),(9345,5,11),(7771,5,12),(4268,6,6),(9012,6,7),(8318,6,8),(7772,6,9),(8391,6,10),(7586,6,11),(7884,6,12),(0x9239b,6,46),(3625,7,7),(8438,7,8),(9026,7,9),(8309,7,10),(9632,7,11),(7722,7,12),(4137,8,8),(8388,8,9),(8411,8,10),(8144,8,11),(8406,8,12),(3877,9,9),(8359,9,10),(7552,9,11),(8800,9,12),(4235,10,10),(8303,10,11),(8241,10,12),(3411,11,11),(9070,11,12),(4547,12,12),(0x101c7a,12,43),(0x21ef2,14,46),(0x40356,17,46),(0x18b8b,21,46),(0x65b81,22,46),(36700,25,33),(0x31970,25,50),(0x7838e,26,46),(5303,29,60),(20760,32,39),(0x44554,32,43),(0x4cbe1,32,50),(26366,32,61),(0x36f0b,33,44),(0x3631d8,35,36),(0x25415,35,39),(0x1a38c1,35,43),(0x11bb19,35,46),(0x2bb9dc,35,50),(0x2bbf0f,35,53),(0x3f1d94,35,54),(0x3aaac3,35,61),(0x315e1,36,43),(0x15a561,36,51),(0x5af09,36,52),(0x1408cc,36,59),(14324,39,51),(16501,39,52),(0x1bcb1,39,53),(58640,39,54),(34188,39,57),(10487,39,60),(0x1cfb56,43,50),(0x66224,43,52),(0x278f04,43,54),(0x15c41e,43,57),(0x2e09b,44,46),(0x213db,44,54),(0x8433a,44,60),(92350,45,53),(0x35fac,45,54),(0x445e7,46,50),(0xc35d5,46,53),(0x4fe20,46,54),(0xe98b4,46,55),(0x112660,48,52),(0x1ad42a,50,50),(0x120710,50,54),(0xbdd8c,50,55),(0x1335e2,50,57),(0x1fc57d,50,60),(0x8b575,53,57),(0x56bd8,53,60),(0x15b8fd,54,57),(0x267c6c,54,59),(0x1dab85,54,60),(0x28438,58,60),(56747,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2883,![7,-3,-18,-1,-2,9,28,6,2,-8,5,-9,-40]),(497,![32,-18,-40,4,5,-23,-25,-11,27,-1,36,-12,8]),(1842,![1,13,-2,-9,7,-26,16,-34,5,21,0,40,-14]),(4743,![1,-10,-7,40,6,1,6,-3,-13,15,-4,1,2])]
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
theorem conclusion : AffineWireTree.Solves t7038 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7038

namespace W113Vega13.C00.N7039
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7039
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7039.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x20b537c9ac5657c10ee48,0x1000110121100,[.raw 2 0x1fd775f 12 0x12f012e012b020c08013702]⟩,⟨2,0x2be285bc12ff61677366,0x1100100121100,[.raw 2 0x17df75f 12 0x12b020c040137012f012e06]⟩,⟨2,0x8d024610f71faf834098,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x11325fcdba3eb010a191e,0x110101010002,[.raw 2 0x35dddff 29 0x13102413b0a3a4b3641353232192d192b0227061a0a130212060e6919]⟩,⟨2,0x1a8dad0985d4c4e94b798,0x1001010101112,[.raw 2 0x1f77757 29 0x413b0a3a4b3641353232192d192b0227061a0a130212060e6919013102]⟩,⟨2,0x760d9d3cddec77ca1e58,0x1001210101110,[.raw 2 0x1f77757 29 0x323b053a0a3623350533052e0a2d0f2b0227061d0a1808134b19013102]⟩,⟨2,0x3270848a10f3784ff9ea,0x1101021010011,[.raw 2 0x177ddf5 8 0x12e020b04012f02]⟩,⟨2,0x2ec0c12108916a482e40,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x1e95f2ee365b9731f4f1a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x190071809994b2160f94,0x1001010100112,[.raw 2 0x1f777d7 16 0x13b01360133012c012b0a0131020304]⟩,⟨2,0x615c787e2fce6f0b1a82,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020137020c04]⟩,⟨2,0x19c8d209663e1285992d8,0x121001010011,[.raw 2 0x377ddf5 8 0x13702012f020c04]⟩,⟨2,0x361b204b357c7dcfae40,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013702]⟩,⟨2,0xb4fb573645e967acfac0,0x1001021010011,[.raw 2 0x1f7ddf5 29 0x12e0203903903db3203902b032a102810271e1e1e1c1e181e0f07b615]⟩,⟨2,0x6c3fd3906b090b04f53e,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x4dc35eae0f00118a5ee4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x5ae6725985e1f8fe392a,0x210010001111,[.raw 2 0x3df7f55 10 0x1320201340130012c06]⟩,⟨2,0xe925f20f176b4dbf85f2,0x110020001111,[.raw 2 0x35fff55 23 0x132020539143105300a2e052d052b0127061906181913]⟩,⟨2,0x4f544535ea5639407bce,0x120010001111,[.raw 2 0x37f7f55 12 0x13202013901370130020c08]⟩,⟨2,0xa7e713d599edfdabf8f2,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x126cba48066c23236fb7a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13802013002]⟩,⟨2,0x2008c0ae58cc252c6292,0x1101001210001,[.raw 2 0x177ddfd 10 0x136020b04012f020104]⟩,⟨2,0x8492d569677387025586,0x1011011000211,[.raw 2 0x1d75ff5 10 0x1380133013006012b02]⟩,⟨2,0x843c3e679815b20598ba,0x1012010000111,[.raw 2 0x1df7fd5 10 0x133020130012c012b06]⟩,⟨2,0xd2de84fb27dcef4281fe,0x10110201110,[.raw 2 0x3dd7f57 10 0x12f0201040136020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7039.length) := [(0x5c1f3d80e12bbde2498a,3,38),(0x123f58de5558c1e370510,3,40),(0xaa2638643284bc9eb6ba,13,45),(0x44bf6b303683f10591ef6,13,46),(0x4d1b2044b18e0b257c01e,14,50),(0xbb696bd212b1ee8b94d80,15,50),(0x1fd4440ef3340ba646da,16,51),(0x11d3ab3d6494cba037fb8,17,35),(0xfa2fc7623091d3403438,18,35),(0x14378162ec7c41ca4cbc2,19,54),(0x2fec17b412106cdb422aa,20,57),(0x118a67f779e0e8c946de,20,59),(0x2a76054f7a1625ef48f36,21,50),(0x61415add7c147c96847a,22,49),(0x1eb2a51c26c5bdde6406c,23,35),(0x551b9bd314dd089df85bc,24,35),(0x9f076631042d3c687d96,25,43),(0x7c149ad7c7b0470937700,25,53),(0x7c1ee406e600ccaafc38,25,57),(0x6fa23c8c1d4ae98625b5e,26,54),(0x7eefdd6ab601afc25d8b4,26,59),(0x50b5920f50e0091100a8,28,54),(0x2ed911e777e31e3dd0310,29,29),(0x249962ebba33a82786f64,29,48),(0x1631f3ebd09e05f029180,29,57),(0x8ada8152e632ab6e2b7c,29,59),(0x3b0426fdb5004b3d1281c,30,54),(0x1d0ff0fb974dc85b1c22e,30,57),(0x532332d95d53fb9b4ef00,31,35),(0x300fe9e3729f5d30b65f6,31,53),(0x2865bdd0f82ae68c44fa,32,39),(0x1479b9b993542127c4258,32,43),(0x2b5d2e41b7354f2839e8e,32,54),(0xa4fcb573b601658a5196,32,58),(0x1608d47b1f3f0b0530f66,32,59),(0x405fe428b3f58d9ff9b8,33,39),(0x873fa7586edeb5edf49e,33,50),(0x4017dcf73483b9cb9042,33,54),(0x67f1f63e00c833d5a6882,33,59),(0x34bc7e4f4c72706b2a03,38,46),(0x12f0f58b503a92d2bff2,38,50),(0xdb52a890bc7fcc969c92,38,54),(0x11bd9a7ede89ff5709242,38,59),(0x6a7b4e6e73bf120b687,39,39),(0xa01f6952079dc4fffd09,39,43),(0x4e1c6325c63ae22728f3,39,46),(0xcb1d624ce5dd9ea81810,39,51),(0x34f12d9b5b522694351f,39,53),(0x2ef32e717166a9beaeb0,39,54),(0x2d3b6d0aef4250dfaeb9,39,55),(0x4f05d716a7e00c5ef88b,39,56),(0x5e3415642c2bb322f22f,40,48),(0xe2ab2228abb771522d3,40,51),(0x2082045cff15b3df5562,40,53),(0x8a8748db26a8d96798c1,41,54),(0x1a0a4367051e253a68c3,41,57),(0x1b3dd571fb42defd5b96,42,50),(0x47bfd3d20b069318524c,42,54),(0xe9c2922376732baaed14,42,59),(0x59955fa9b4de0b202d3fa,43,43),(0x827657494bbacb5142489,44,53),(0x2f946cfe0e61dce1b9c3c,44,55),(0xbeac890a13919f5bd199,45,45),(0x90539e805d565ce2562c0,47,47),(0xf4b042ec7e763eb386c7,47,57),(0xd7a9d93226194011773cb,49,49),(0x6cf2aff66a3fd6973a36d,55,58)]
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
theorem conclusion : AffineWireTree.Solves t7039 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7039

namespace W113Vega13.C00.N7040
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7040
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7040.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 35 → CachedRows.Data := ![⟨2,0x4043c1bc998a39b59adfc78,0x1000110121100,[.raw 2 0x1fd775f 12 0x12f012e012b020c08013702]⟩,⟨2,0x4eebd969b5fa83fad902234,0x1100100110200,[.raw 2 0x17df5ff 8 0x134020135020604]⟩,⟨2,0x48d29bc35d2cfbefae78b6,0x1011011000211,[.raw 2 0x1d75ff5 23 0x53a05360a330a30052f052e0221021f060e1413012b02]⟩,⟨2,0x138663547f8251966ba4474,0x1100100121100,[.raw 2 0x17df75f 37 0x12b020c0402ac3a19370293354b313230048d2e192c192b0928012650205a1d320304a61b]⟩,⟨2,0x679b3e5dac6a4aae85b223a,0x120010001111,[.raw 2 0x37f7f55 35 0x1320201fa3a7d370196367d3401af3303903103f4300228052703265a141e0d048d19]⟩,⟨2,0x8d22744b25037df8b614e0,0x110020001111,[.raw 2 0x35fff55 23 0x132020539143105300a2e052d052b0127061906181913]⟩,⟨2,0x4da218ee58ea907a8d1af54,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x28b369d2f87451f2374c968,0x110010001112,[.raw 2 0x35f7f57 30 0x1320201fa3623352330042a028e240621281d281806170614141202ac17]⟩,⟨2,0xbf9ee12529582c087b21bb0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13802013002]⟩,⟨2,0xd2d0059978621069b49bc8,0x1001010121110,[.raw 2 0x1f77757 29 0x193a0537193514301e2e052d322b0127061a060d3c0c0a032d19013102]⟩,⟨2,0x2f2789753baba7a8c315964,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13002013802]⟩,⟨2,0x7fbfc9986cfdd0dc4d25984,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b02053a0536193105300a2c01270a240a190c160a0c2315]⟩,⟨2,0x35729bac6510cd2ec953dce,0x111001020011,[.raw 2 0x357dff5 12 0x13702012f012e012b020c08]⟩,⟨2,0x1c392acfbbd4e4322e8290e,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1330130012b06012c02]⟩,⟨2,0x452a361259234dc2d7dabd0,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1330130012b06013802]⟩,⟨2,0xb40de3fa67c1e8c68cfb3be,0x120101010001,[.raw 2 0x37dddfd 27 0x13102193a053719351430052d142b01270616060d3c0c0a032d17]⟩,⟨2,0x655a2c4af3e5506bb49810e,0x110101020001,[.raw 2 0x35ddffd 29 0x13102193a0537193514301e2e052d322b0127061a060d3c0c0a032d19]⟩,⟨2,0x315555f38684156c6f5d400,0x1001010120110,[.raw 2 0x1f777d7 31 0x193a0f370f340f330a301e2e052d192b0127061a0418020d2d190131020304]⟩,⟨2,0x5dcb5815fc095f5291ea328,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020137020c04]⟩,⟨2,0x6544a8cfa0c6ffc2c4cb8c,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013702]⟩,⟨2,0xeb39e88643aaafc65374b2,0x11211001011,[.raw 2 0x3d75f75 12 0x1350130012c022408013402]⟩,⟨2,0xf93c0da09169992a3ee9bc,0x1000120111100,[.raw 2 0x1fdf55f 12 0x12f012e012b020c08012c02]⟩,⟨2,0x1ed32e8502616bfd8d2d096,0x121001010011,[.raw 2 0x377ddf5 8 0x13702012f020c04]⟩,⟨2,0x24105afab7bed7f2325fea4,0x100200111100,[.raw 2 0x37ff55f 12 0x12b0201330130012c022408]⟩,⟨2,0x4bfc4e77ad40a73b22fb1c,0x1012010000111,[.raw 2 0x1df7fd5 10 0x133020130012c012b06]⟩,⟨2,0x4383c31a7965f60f6c3882e,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d020f3a0a360532052b01270a240621021d04120a031415]⟩,⟨2,0x4b4181a156ad2c8509126f6,0x101101210001,[.raw 2 0x375ddfd 25 0x5390536052c0a2b021d021b021904120f11013a020c020306]⟩,⟨2,0x1595626c94126852b67fb5c,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x136021e35052f052c232b01290c1e021d021910104613]⟩,⟨2,0xc18bf6ea8ec260d16dd4a6,0x10110001112,[.raw 2 0x3dd7f57 10 0x1350224040136020b04]⟩,⟨2,0x5aab275ba72c0697afb91dc,0x1010110000112,[.raw 2 0x1dd7fd7 14 0x1330224040136012c012b020308]⟩,⟨2,0x15fc170bcdfe2c15f1d29c2,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x11b8bd5e24d2b389d35db4a,0x10010201110,[.raw 2 0x3df7f57 26 0x13a02030401af3102932d0b2a0429282146136e126e1105d511]⟩,⟨2,0x1ee8eaa4f141c38884265da,0x10110201110,[.raw 2 0x3dd7f57 10 0x12f0201040136020b04]⟩,⟨2,0xfb0ece9bd1cc141ac1e1de,0x1010010201110,[.raw 2 0x1df7f57 25 0x13a020c02030605390536052c0a2b021d021b021904120f11]⟩,⟨2,0x185198a76f0f068d70af8ee,0x1020010100110,[.raw 2 0x1ff77d7 14 0x13a020c04013501310130020b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7040.length) := [(0xdab499341a60109476675d2,3,40),(0xe6432fcd6dcf9b2e564d74,3,42),(0x1a6a26438627133e16ed0a0,13,29),(0x9bbe26ed8b1269f3c8500,13,33),(0x6376f919056a101c505f7d4,14,14),(0x133f6282df8748ed0dc79714,14,50),(0x1845f09a0aa5d327a68d063c,15,50),(0x50c5cc494e1bbc729ced74,16,16),(0x2753ad7ecea51ae07a969c,16,22),(0x818a579d380cdf282b8af98,16,33),(0xbe20a3f82d4469cbd7824c,17,18),(0x2de333c74740aeb509fb232,17,39),(0x1a15a3572258ec7f4c37804,17,43),(0x168df8b559db40023ed19cde,17,52),(0x53bd4dec644296523652fb0,18,29),(0x69ba3ab36c1a49a19a63b78,19,52),(0x269ae6c980691a5aa7e2beaa,20,58),(0x177cc0042b9cfba6b023a104,21,46),(0x18ad0918413ab416f38d475a,23,58),(0x17cb2ee0cc79b56e07f0740,24,26),(0x1e9f46da754581bdae3f304,24,54),(0x726b7cbc3cd697716c2518,24,58),(0x289493e33e66b7ab8baec,25,29),(0x24bc7f4eb59f01ac5e1736c,25,46),(0x57338ceda140e8c7a7482e4,25,53),(0x14ff4c5e6b0c4f9638eb4c6e,26,46),(0x840b9f33bbb7bd2f67975c,26,52),(0x8d108aedb8be641e895c1f4,27,46),(0x934d03bf0a8d5f3ff4f2610,29,29),(0x558d9fc3986e7efeadb2368,29,32),(0x1944d4be99989025ac0c1892,29,49),(0x3ee3fe6cb416ee52d2735fc,31,31),(0x1898a0846fc7876f1b13a79e,31,58),(0x3b13eaff04246ffbac2d11c,32,36),(0x72a798c9664d07bf6ef76c,33,39),(0x6393279a7a34b36e3f3596c,33,49),(0xc27896a005c4c4e78b9b590,36,38),(0x241119a27726e8e9126b828,36,41),(0x192a6929a7fbb737e6e6443,38,43),(0x1784462b84d458b131fdc9,39,39),(0x18dee957d19eb440d1a8ab0,39,47),(0x47a67d257df10d0157085f6,39,48),(0x3c3ea6b67b5dcbe55a9bc69,39,49),(0x3b382de4b88463a25cc6519,39,51),(0x5b5210528df1e57374a8b3a,39,53),(0x1e204dee6d1c5aed35fcddd,39,54),(0x63035aa6e77d9d0803f3cd,40,48),(0x219f71bb0f75e189bf30ce4,40,49),(0x3a57230743938eeb5392819,40,53),(0x9169948c627f575338979ab,40,54),(0x35d6ffbb572a58cacd872a,40,58),(0x2591e511c2e92255aa40a02,41,48),(0x1b5a9ddc9da852c35cd2a7,41,49),(0x1adf6f3127e3d671c0f92fa,42,46),(0x21dd9066d436a389ace838e,42,50),(0x6565e1185300a64a5d6d9c8,42,58),(0x226c638366c9e42d7299aa87,47,57)]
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
theorem conclusion : AffineWireTree.Solves t7040 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7040

namespace W113Vega13.C00.N7041
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7041.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x9b9a4fa19b6c83ceaeeb2,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b020136012f012c020c02010a]⟩,⟨2,0x16dcb9463d22820e650940,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x1fc6b88195dcea857395d0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x28e74d51105a147df0e024,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x34e45793cb9684822a4d20,0x1000120101100,[.raw 2 0x1fdf75f 19 0x137020532052c0220021d02190218020d0a0f]⟩,⟨2,0x2fe94d444aaf3b4aa6de,0x1001010101112,[.raw 2 0x1f77757 31 0x19371e361e3505341e320530052e052d052b0127041a081314012d1b013102]⟩,⟨2,0xb46936edd522e3d20df70,0x110201010001,[.raw 2 0x35fddfd 29 0x131021937193505340530052e052d052b0127021d0418061328012819]⟩,⟨2,0x16dbd08a3f4141196f0c7a,0x110101011002,[.raw 2 0x35ddd7f 20 0x13201310130060137013601350134012c02010c]⟩,⟨2,0x888537e2f4cc5566ee962,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,0x1a23d0ff9f400e38cbe4c,0x111201010001,[.raw 2 0x357ddfd 10 0x1310209040137020104]⟩,⟨2,0x24bcdb7104591b54b0068,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013702]⟩,⟨2,0x5e110bfb029f790dd610c,0x1011011200011,[.raw 2 0x1d75ff5 14 0x136012f012c020c02010a012b02]⟩,⟨2,0x46e9df062c185aed6fcb4,0x1100100110200,[.raw 2 0x17df5ff 8 0x134020135020604]⟩,⟨2,0x25e82f0feef6792ccb020,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201340132013006]⟩,⟨2,0xcd9f3d9c6f5870c1a4556,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x5775de69ed0b2daea230c,0x1001021010011,[.raw 2 0x1f7ddf5 26 0x12e0219343232642f322c4b2b012a0228012701260a1001af15]⟩,⟨2,0x1649cac4218dd72bbf2598,0x1001011020011,[.raw 2 0x1f75ff5 8 0x12e02012b020a04]⟩,⟨2,0x391e4cf366bcf697521bb2,0x1001010101102,[.raw 2 0x1f7775f 14 0x137013601320209080131020104]⟩,⟨2,0x13d3eb24db72c8eb2cc2b2,0x111001210011,[.raw 2 0x357ddf5 25 0x322c012902842328203e1d141a141614130a0d01cd13013702]⟩,⟨2,0xc9a668277b1a56ece849e,0x10110201110,[.raw 2 0x3dd7f57 10 0x12f0201040136020b04]⟩,⟨2,0x20dbe87bdebc0fe03dac66,0x210010001111,[.raw 2 0x3df7f55 10 0x1320201340130012c06]⟩,⟨2,0x9e26b609fea4106525de4,0x110020001111,[.raw 2 0x35fff55 25 0x13202053605340a3105300f2f192e0a2d0a2b0127021d1415]⟩,⟨2,0xed6e5524988a9ef1ca6d2,0x1012010000111,[.raw 2 0x1df7fd5 10 0x133020130012c012b06]⟩,⟨2,0x4235b63a6415cbc87c3c8,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13302012b020604]⟩,⟨2,0x8eed9ecfef5534f749e9c,0x1101001210001,[.raw 2 0x177ddfd 10 0x136020b04012f020104]⟩,⟨2,0x5b57bdb7b0fe953dcf65c,0x110010200111,[.raw 2 0x35f7fd5 23 0xa370a340f32052f052c1423061d021902150f13013002]⟩,⟨2,0x6451be9326d41eb78a88,0x1011011000211,[.raw 2 0x1d75ff5 8 0x133020604012b02]⟩,⟨2,0xf4b6b1d13cd7a8625692,0x1001011200001,[.raw 2 0x1f75ffd 14 0x1370136012c06012b020a020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7041.length) := [(0xc6113181162ccd3d98b52,1,38),(0x1aac0e510d4a1340134d6,1,39),(0x608f003192db5eb7cb430,1,40),(0x1216e958b40f8d46a3ed26,1,42),(0x1d2497bf48f7dfa31141ce,3,38),(0x1d2c0f2da270578c97650e,3,40),(0x29b6cb883aedf7ffd9cd04,13,13),(0x198467fda79bb60cc18550,13,46),(0x421f3d45bb676a6d1ca7a8,13,50),(0xef3d7a64662a820c27f0,14,39),(0x9062a833f9497d93b0ce08,14,50),(0x8a28f71db2bf5b61fa697c,15,50),(0x61d82908efc07b806bfa72,15,55),(0x14040c628aa00b0f7e8e68,16,51),(0x782767f4a66eb4a0e5d074,17,43),(0x32f89e0d066a6930621d04,19,54),(0xa5b911bbbcd3d18d35766,20,47),(0x91909171ee5f12cfaecbc6,20,55),(0x14b720e05f64eef4a65580,21,35),(0x2ed149c608a51daed4e16a,21,53),(0xe00dcaa763b252041b414,22,53),(0x14c6f3ca24141349ae8160,23,35),(0x14c2708def0539d32cbfb0,25,25),(0x19d9364eb6ca8ac0420b78,25,26),(0x2d9dd471cee10ec27d63a,25,39),(0x6f70c392c41389b32aa116,25,53),(0xf1f6abb7a393d8ed39658,26,26),(0x680d090e71b8f5105aa520,26,35),(0x374472750652b8b965d35c,29,29),(0x7cd7f20d9621ab1b28f22,29,39),(0x411740db134fe8addb76,29,40),(0x693fc35d2b6032ee205cbc,29,47),(0x7a9a460162e033c32b6600,29,49),(0x9e852d24e632591c43284,30,32),(0x389a512a7cb9342fd8ee00,30,53),(0x4927d32018c2c51aa2ac,31,32),(0x9e118c2fa32c4a1f24de4,32,39),(0x15d03794462f6c32a7414,32,42),(0x599f67c09ce8f514626190,33,35),(0x195fd4b1501afea43e094,33,39),(0x189b4e188c0684e09c8d46,33,50),(0x316bb059e38df33cb37804,33,54),(0xa5ebf3a31a8337c7b159c,35,38),(0x9bcfe5be47c83d3e93d78,35,42),(0x1b8c91c0085458d2667cf,38,43),(0x1f02e74107872c2eb92fc,38,46),(0xa78d5c5a5938d834e8f05,38,50),(0x2139f04a0cbcedefac2a38,38,54),(0x156c609a19aadf47b1caa8,38,55),(0xd198a85ad3c858063046,39,39),(0x15f1a4958c8595d763a71b,39,46),(0x4d328b80ca9902cc75cb0,39,51),(0x14c181417c94b5be06e0d7,39,52),(0x1af19ff8186239222d6a02,39,53),(0x956d11caed0679336b65,39,54),(0x117cc3952c598fd2dadbc,40,50),(0x5895208e2ac4a345881de,40,53),(0xdb3f06472601508b0350,41,48),(0x2f0541c8d60177cc13213,41,53),(0x8793f9f93ea59b226c38a,41,54),(0x4435357732cc9bdfa271f,42,51),(0xc7dad23978c5f8853fb8b,42,54),(0x3ed863b449b780d723531,42,55),(0xab6ae8c60b064bad6de901,47,47)]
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
theorem conclusion : AffineWireTree.Solves t7041 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7041

namespace W113Vega13.C00.N7046
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7046
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7046.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x3115b2aefce517743ddab8a0,0x1021010101110,[.raw 2 0x1f77757 27 0x19390f370f3305320f30052b01270a22061a0414020d2d17013102]⟩,⟨2,0x19c489810b3e9a8a925cedb3e,0x120101010001,[.raw 2 0x37dddfd 27 0x1310219390f370f3305320f30052b01270a22061a0414020d2d17]⟩,⟨2,0xdf0139092b066f0f059150,0x120101011001,[.raw 2 0x37ddd7d 35 0x1320131013006019b391e382d3755346e331930372d0527221d061a0c19081401c819]⟩,⟨2,0x1820ff7a3f81a5b3dc78fdd0,0x110101020001,[.raw 2 0x35ddffd 27 0x1310219390537193305321930232e322b01270a22061a060d2d17]⟩,⟨2,0x2030cbbaa327f844adb5705c,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020137020104]⟩,⟨2,0x17e4640d83d8f1a278e817e2,0x10120101100,[.raw 2 0x3ddf75f 29 0x12f02053705350f3419323c2e052d0f2c142b0127021d0612040d3719]⟩,⟨2,0x97ec9b9f82e84d424a76d5ae,0x120010001111,[.raw 2 0x37f7f55 29 0x132022339143819370a350f340a332d312d30052d0a1d041910143c19]⟩,⟨2,0x1f61c63ef40101a24bb88dae,0x210010001111,[.raw 2 0x3df7f55 29 0x13202053805370f3505340530052e0f2d0a2b0127081d021202112819]⟩,⟨2,0x124a586cd1cdc405ff9004f4,0x110020001111,[.raw 2 0x35fff55 30 0x1320232386435642f642e0129012802270126281d141928180a1701e119]⟩,⟨2,0xe9316faa5455e5b6ff793a26,0x110012000111,[.raw 2 0x35f7fd5 29 0xa390f3805360535053414320a31052e021f041d0219020e1919013002]⟩,⟨2,0x19cb869028012f5b5f46df2,0x1001102111000,[.raw 2 0x1f5f57f 29 0x130020a390f3805360535053414320a31052e021f041d0219020e1919]⟩,⟨2,0x7bfd835356a71c9355374d8c,0x110101001112,[.raw 2 0x35ddf57 6 0x13602012d02]⟩,⟨2,0x4d4c20fec70d44acfdba051e,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340132013006012c02]⟩,⟨2,0x3cdcbde9f953b853e8a92cae,0x1001010121110,[.raw 2 0x1f77757 27 0x19390537193305321930232e322b01270a22061a060d2d17013102]⟩,⟨2,0x72f9d00596b9747a68e89eb6,0x10010201110,[.raw 2 0x3df7f57 24 0x1390202933101af2d0b2a0428281a6e1346126e1105d511]⟩,⟨2,0x37aa353ee441705d3190997e,0x100100111200,[.raw 2 0x37df57f 30 0x12b020f392838193705365a330f311930282e01270e210e1f0e15018c19]⟩,⟨2,0x2a2481416bc669ea7978e8ba,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x42752f9ffb3d60a467ad2cea,0x100100211100,[.raw 2 0x37dfd5f 37 0x12b02643919381936019635643301c83101963001c82c012a04276424501901821602f71b]⟩,⟨2,0x3e0d74456fe8d04c5670654a,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1330130012b06012c02]⟩,⟨2,0x239b84d0f1cc9a4c295fdb0a,0x1001100111200,[.raw 2 0x1f5f57f 33 0x1330130012b060a390f3805360535053414320a31052e021f041d0219020e1919]⟩,⟨2,0x1a254842ab3e84cbbc7c0860,0x1110020000111,[.raw 2 0x15fffd5 18 0x13501330132060130012f012e012c012b0a]⟩,⟨2,0x636512a9a5f67e95f606fc58,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013602]⟩,⟨2,0x17985f32f0fa3bf510d6e700,0x1012010000111,[.raw 2 0x1df7fd5 10 0x133020130012c012b06]⟩,⟨2,0x3d429c367adb7aba7707515c,0x100200111100,[.raw 2 0x37ff55f 12 0x12b0201330130012c022408]⟩,⟨2,0x1e5ad6e4bbdbb72774e30296,0x1101021010011,[.raw 2 0x177ddf5 29 0x53705350f3419323c2e052d0f2c142b0127021d0612040d3719012f02]⟩,⟨2,0x7f7915373e0a8305c0b41a0,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201330130012b06]⟩,⟨2,0x1087084777802c29610bffa0,0x1011011000211,[.raw 2 0x1d75ff5 30 0xf392838193705365a330f311930282e01270e210e1f0e15018c19012b02]⟩,⟨2,0x1ec4154f708d5b190b20f5a2,0x1111001020011,[.raw 2 0x157dff5 12 0x137020104012f012e012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7046.length) := [(0x6a1d102bf87618168f166af8,13,51),(0xe50264716ed20523eeabb24a,13,54),(0x53d60da939e3bd22238ab514,14,14),(0x241f5f564d0823fa498ccb718,14,50),(0x11c23508982f629639b9c5c8c,15,50),(0x2520faf08c57fd012eeb3434,16,33),(0x1d66d0d6054bfbe2768d622ec,16,54),(0x5521291132bc1888a8b7bb8,17,29),(0x1674b28113f5ec5fd6b1fa1f8,17,43),(0xda5c19a1ce2dba0f8a03015a,17,53),(0xb0da15e53d18003c2df6244,18,40),(0x2dbaf326eb12826c711c59b6a,18,55),(0x1d08f64aee8c1f0cb71a40f4,19,24),(0x6badb51e147e7af4a73fde6,19,39),(0x1c8d169718d171be2e3dd2802,19,52),(0x72295281d67784b35a833b14,20,53),(0xfecb1723a1b05ff52f410768,20,57),(0x953595526b4fdba7446bcf1c,22,45),(0x22875af336f85369a57a3eea,22,50),(0xbbcff28301a680dcf4b976d8,23,57),(0x2d9d3a52456764af095665aa,24,43),(0x286835b9f46d38e5c6625518,24,54),(0x12bbe9f4b3651e839129d6de,24,57),(0x44ba70b8155abd791712ded8,25,25),(0x4ab23fb59c09f7cb792c96b8,25,29),(0xb525d09cf698290b428e97ae,25,46),(0xd8f9c855f0cf0d4a7fa2fab6,26,53),(0x42866dc888336152f2531400,27,29),(0xddcf33fd15902513e4ddc9d4,29,29),(0xbe5f85ad3d84a7c98b9cefb8,29,31),(0x19332d0f5f7f62da8e27e210,29,38),(0x126da4bc082829da403ff0da,29,39),(0x14e596f74272678a0255810fc,29,53),(0xa54652caab01b99dca77fc40,30,36),(0x725b1a25ab52ce619c07f148,31,33),(0xfe99487a0b8fc4329ec4d3ea,31,57),(0x9bb4ab8d05c4a56e0bec6a36,33,46),(0x120a33beeff94b10a8e70a94,33,50),(0x11544e5fb780c873b74f1c4c4,33,53),(0xf286403d788aef4178d89368,36,38),(0x24db33242474617b49a95c2,36,41),(0x44a668a197d9f1b247b9eb62,38,50),(0x1491342b592ee27a7035cca,39,39),(0xa9e6a29115d5444f897b8bea,39,43),(0x8f867235fb00fa527a6e7397,39,48),(0xfa974b89090a6a0d954bbe7d,39,51),(0x3c2ca7f126d088edb6e3311,39,52),(0x5ed29c3f4ca485c72417375b,39,54),(0x7d114048c42ca32be13c247d,39,56),(0x16a144f3172b56528b9e87be,40,44),(0xd5d53d9d29f32c57e075122,40,45),(0x654aba8304f6227e73021181,40,48),(0x19a3f651178bc2480257364,40,49),(0x14af0db60112b77f7ff0ece4,40,56),(0x48194216559d7569295844f4,40,57),(0x1845af8cad9d1d87414d791e,41,46),(0xab021a56030acea8f4b01c0,41,56),(0x2df1c07cba195c9a6e20ee3d,42,45),(0x4131c5ac2d338a3836256b5e,42,46),(0xea80d0fda525be6d72f6678,42,50),(0x42fcdaf80de8d07036d42d0,42,53),(0x7ba3409dae91653c5aa56b33,42,57),(0x489884d92589ce9848a5dff,47,47),(0x875e3c3191549416215e046b,55,55)]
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
theorem conclusion : AffineWireTree.Solves t7046 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7046

namespace W113Vega13.C00.N7049
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7049.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x95b5269ce4101aa38f546,0x120101010001,[.raw 2 0x37dddfd 8 0x13102013b020904]⟩,⟨2,0x194f93120bf2048ec6856,0x1021010101110,[.raw 2 0x1f77757 8 0x13b020904013102]⟩,⟨2,0x1df775be6f5cb006c551e,0x110012000111,[.raw 2 0x35f7fd5 23 0x53b14380535193205310a240221061d02191413013002]⟩,⟨2,0x5c18abf8d4bb860eea4aa,0x100100111200,[.raw 2 0x37df57f 25 0x12b02053b0a3805370f330530052e0221041f021d02151915]⟩,⟨2,0x3807d44c6b187b39d6694,0x1010210100100,[.raw 2 0x1df77df 12 0x1350133012f06013a020104]⟩,⟨2,0x1ebc4932667355821f024,0x10120101100,[.raw 2 0x3ddf75f 31 0x12f020f3a053705350f341932282e052d052c0a2b012704190213060d321b]⟩,⟨2,0x1edb330a66f5d3be1a3f8,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1350133013206013002]⟩,⟨2,0x3a612cf280042dcdd90d2,0x210010001111,[.raw 2 0x3df7f55 29 0x132020a3905380a371e3505340a301e2d142b02270e1d041906115019]⟩,⟨2,0x10d155f7664400aa6404e,0x110020001111,[.raw 2 0x35fff55 30 0x1320232386435642f642e0129012802270126281d141928180a1701e119]⟩,⟨2,0x14644b0be68b2f05edec0,0x120010001111,[.raw 2 0x37f7f55 25 0x132020a3b053805370a350a330f300a2f052d0220081d1415]⟩,⟨2,0x2e96f78e6527889780334,0x110101001112,[.raw 2 0x35ddf57 6 0x13602012d02]⟩,⟨2,0x2f424b5c7454654fa5da2,0x1001010121110,[.raw 2 0x1f77757 12 0x13b012e012b020908013102]⟩,⟨2,0x8fbaedc2800a7b361734,0x1210010000111,[.raw 2 0x1df7fd5 14 0x13501330132060130012c012b06]⟩,⟨2,0x58fbbbe8a634e665cc90,0x110102010001,[.raw 2 0x35dfdfd 10 0x1310201380203020106]⟩,⟨2,0x2c37c51792ab70bf6a00,0x1001100111200,[.raw 2 0x1f5f57f 27 0x1330130012b06053b14380535193205310a240221061d02191413]⟩,⟨2,0x487fcecb2d9c62efe65ae,0x1010010201110,[.raw 2 0x1df7f57 29 0x13b02193a0a380a310a2f052d192b012a14230a220a1d081904123219]⟩,⟨2,0x35495cc574188cb3db2b4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1b353a816342f852e1a6c,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1330130012b06012c02]⟩,⟨2,0x1f623d45fd77b542385ba,0x101201011011,[.raw 2 0x377dd75 12 0x13a02010401350133012f06]⟩,⟨2,0xe25f3d333fbded8b856a,0x2101101010001,[.raw 2 0x375ddfd 6 0x13902013b02]⟩,⟨2,0x45c4f83ae237dbf1ee91a,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013602]⟩,⟨2,0x18d0d5ee1e8c8eab25368,0x100100211100,[.raw 2 0x37dfd5f 25 0x12b02053b05380535053105300a2c0a24021d021906160f15]⟩,⟨2,0x16fe746be4fa7a76f1e26,0x1012010000111,[.raw 2 0x1df7fd5 10 0x133020130012c012b06]⟩,⟨2,0x22117db0c867fb9b68ba4,0x1101021010011,[.raw 2 0x177ddf5 31 0xf3a053705350f341932282e052d052c0a2b012704190213060d321b012f02]⟩,⟨2,0xcdb6b6114f646066d18,0x100200111100,[.raw 2 0x37ff55f 12 0x12b0201330130012c022408]⟩,⟨2,0x793bd86ae1290daa482,0x110102010011,[.raw 2 0x35dfdf5 23 0x53b0535053205310a240221061d021914110138020304]⟩,⟨2,0x3988528d4850645b969c,0x110012000101,[.raw 2 0x35f7fdd 12 0x13801320131060130020104]⟩,⟨2,0x11094e7289bc4f8ac8de8,0x1001011020011,[.raw 2 0x1f75ff5 21 0x12e02053b0537052f0f2b0220041d0216020f1411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7049.length) := [(0x3da613400471621110c50,1,39),(0x310c51625d5ba74fd64de,3,38),(0x69d35b67b332dca15a96,3,40),(0x1c20823b682758a410dcbe,14,50),(0xa321cb9e2e7b7395992a0,15,50),(0x74edd642e0995de3c7c4a,15,59),(0x15e11a3dc2efa804487d0,16,33),(0xee5b51b88f2853ed49cc6,17,43),(0x542bb098381f8fe5fc3a6,17,53),(0xbd78dac0fea106f6f342,18,46),(0xd2e336f5a8716258f8360,19,43),(0xb38e222be07b96599610a,19,46),(0x111c4a34b8090dd9c5036,19,56),(0xb52fcc57fb71e2477323a,22,45),(0x9d01234d978f675e7e94,22,46),(0x52ced895be632038fbb1c,22,56),(0x18b0cf3827dfd0d3fc734,23,35),(0x95505e06d0a5e059c80a0,24,59),(0xf12b2c575cf09759bbfc4,25,45),(0x8d685c14f7328e022de80,25,56),(0x37c552cff07d9e1a52ddc,26,53),(0x7468a145933543583c64,27,29),(0x574dea54987eaf3775dfa,28,56),(0x530f404e41ea0d97091e8,28,58),(0x525c3fc3580c387411c70,29,29),(0xf10a27d3420dccd5d744,29,30),(0x3222ed5ce0e9c04c1eb74,29,31),(0x1ef98833d370c30f916f0,29,32),(0x56a2e2be3e0234eafd08,29,39),(0x71c3797e5eff7a5af790,29,42),(0x648298419adf0cf21448,31,50),(0xe7ddf95e6578666688b58,31,59),(0xabd34f0ed2aad7e3a0382,32,58),(0x5fb87c3d2a48f236d620,33,33),(0x12c169a58df494e1f3c4,33,39),(0x80cb01c1c3bdac5d62a8,33,43),(0x11987133ab01e8f3f7a936,33,46),(0x6573e99bc09c384d7501c,33,50),(0xaf41e1343ebe87d978716,33,52),(0xb9565d6eea045a26db92,35,40),(0x4ac491cee44306102fc6c,36,38),(0x1ca07d918533e6a1dce12,36,39),(0x1afeee189cd4e8e0068f,38,50),(0x630bd40a65b6b7b8a44a,38,53),(0xee182177c6ffbb9bfdcb,38,58),(0x2ab6ca2c931527d0b3d35,39,43),(0x3ecd07b6f60a2f1b9893,39,47),(0x1fcbef6d130638084d953,39,48),(0x702e0dccb6bfdc52ea56f,39,51),(0x24ea645b51be7b56c75ff,39,54),(0x3f33c7d91380422da937d,39,56),(0x1f52cc8c86b81109257a,40,50),(0x3cf4f558f7f8dae6bdce,40,55),(0xaef3bf9ea7b74b6e43ca,40,58),(0x901a3aa293f75e6c03fb,41,56),(0x1fac41d9e820a1d2168,41,59),(0x186f5951536b2daf53a02,42,43),(0x31a5fe6cce07ff6ba3a6a,42,46),(0x8ab932236161ec196489,42,56),(0x2133541777ba2c98d68f1,42,59),(0x27442769b7cceefa3d80f0,47,47),(0x90c5bf7724fcd27a09d2f,52,52),(0x1798752216b070d9d0b2b,55,55),(0x7e8425a68bbbae8cccfb9,55,57)]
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
theorem conclusion : AffineWireTree.Solves t7049 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7049

namespace W113Vega13.C00.N7051
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7051
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7051.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x1cca05e1d8dd38ac,0x110101020001,[.raw 2 0x35ddffd 14 0x13102013c0138012b020302010a]⟩,⟨2,0xb06395f0c85c518,0x1010210101100,[.raw 2 0x1df775f 10 0x12f020c04013b020104]⟩,⟨2,0x1ff92faa3367d088,0x100100111200,[.raw 2 0x37df57f 29 0x12b0219380f37193637330a310530142f2d2e01271423082104155519]⟩,⟨2,0xc0ee116cda46bec,0x10210101100,[.raw 2 0x3df775f 8 0x12f020139020104]⟩,⟨2,0x189dde6ad525e098,0x10120101100,[.raw 2 0x3ddf75f 31 0x12f020a3b0537053505341932282e052d0f2b0127021902130212060d2d1b]⟩,⟨2,0xd18f95db2166a0,0x1012010000111,[.raw 2 0x1df7fd5 10 0x133020130012c012b06]⟩,⟨2,0xd8c22547e3269bc,0x1101201010001,[.raw 2 0x177ddfd 8 0x13902012f020104]⟩,⟨2,0x586482aeec0d388,0x1101201010011,[.raw 2 0x177ddf5 8 0x139020104012f02]⟩,⟨2,0xd0d2074af35fe04,0x101201010001,[.raw 2 0x377ddfd 10 0x13b02012f020c020106]⟩,⟨2,0x2dcef8b41888d80,0x1010210101110,[.raw 2 0x1df7757 10 0x12f020c020106013b02]⟩,⟨2,0x4b3e2ca5412a110,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x207d130772326b88,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013602]⟩,⟨2,0x7901be8ce3159b0,0x1011010000211,[.raw 2 0x1d77ff5 23 0x13302053a0a3805350f2b04210220021e02190a031913]⟩,⟨2,0x1f31db25853628c,0x1011010001211,[.raw 2 0x1d77f75 14 0x13302030401380131012b020108]⟩,⟨2,0xb0ed1a4eabbfbf0,0x1121001010011,[.raw 2 0x177ddf5 8 0x137020104012f02]⟩,⟨2,0x15a1885370cef2a4,0x110101001112,[.raw 2 0x35ddf57 6 0x13602012d02]⟩,⟨2,0x117d03903a4f11de,0x210010001111,[.raw 2 0x3df7f55 27 0x13202053b05370f35053405300f2d052b0127061d021904112817]⟩,⟨2,0x3c28a5c078935e,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x1125eec883f39e6c,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1350133013206013002]⟩,⟨2,0x6a3ba528a110c74,0x102101111000,[.raw 2 0x37dd57f 10 0x130012c012b06013302]⟩,⟨2,0xb3f24a0c0bd0f68,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b0201330130012c022402230a]⟩,⟨2,0x1a0c414732271be6,0x1001010120100,[.raw 2 0x1f777df 14 0x13c0138012b0601310203020106]⟩,⟨2,0x90633641096f652,0x1001010121100,[.raw 2 0x1f7775f 14 0x13c0138012b0203080131020104]⟩,⟨2,0x71fd9a050f9aefc,0x1001010121110,[.raw 2 0x1f77757 14 0x13c0138012b020302010a013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7051.length) := [(0x3afed33ab948305e0,1,1),(0x63a33055b047134,1,39),(0x383fe8a0429d7ded4,1,43),(0x164a0b167d83af0,3,19),(0x47929337045a14c,12,52),(0x3bf2e8fc9e67011c,15,48),(0xb9751982f6e40266,15,50),(0x5b188121ce02a370,16,35),(0x5c2043a710d9b80,16,43),(0x2e4797315f33be5c,16,48),(0x1a803f3e6122c210,16,50),(0x22c75a7543296ed4,16,56),(0x43ca8914bc058c6a,17,48),(0xb0b1e94743bd94a4,17,50),(0x55a7c251769308f0,18,48),(0x3691277d7a38c6d8,18,60),(0x17e64ef091cee27a,19,48),(0x6b258607a2160ec,19,56),(0xdb982a6027ed3d7c,22,46),(0x5e000ebf15ca7b50,24,48),(0x472c553b3753146c,24,56),(0x1a65712c72159d18,25,35),(0x97ab3c4725b15bd4,25,56),(0x68605a4d8324970,26,43),(0x11fa06837cfc21fc,26,50),(0xaa17ae14845e8ae,26,53),(0x12b0fa199a753c28,29,29),(0x6dc41f3803ecb4b8,29,48),(0x3de1379e68af18f8,32,36),(0x125592b1b3e6a992,32,48),(0xb72878227fb2076,32,53),(0x5ed8b83473d9174,33,39),(0x416b220fb04a0b9e,33,53),(0x491c80d6ee5c0778,34,46),(0x5c3794bde3038648,34,60),(0xa217a36a9f93a14,35,44),(0x219a554468439c9cc,35,45),(0x584b088b51bb5d2c,35,46),(0x522dbda8e228bdc4,35,53),(0x1715daf57cd75737c,35,59),(0x14592e7f70331c70,36,39),(0x20e7f0f1b62c32f0,36,43),(0x66b02b162718d09c,36,56),(0x4c8255afb96dc44,39,47),(0xb7ef2f072cacb02,39,51),(0x3e83dd36bc78cc,39,54),(0x15c84f4330c66b46,39,56),(0x2b49519622a66b6,42,50),(0x34b642a961c47204,43,43),(0x2e4ec5a83777ff6b,43,48),(0x2eff96d4c209541e,43,53),(0x1273d131a70bcf306,43,56),(0x427a63e59c25a529,46,53),(0x239e8cf4d5042086,46,56),(0x119fea308ce47e260,47,47),(0x3b03a4f98bcca56b,47,53),(0xbefe71d15b94679d,48,52),(0xa826c429ecf99f62,48,53),(0x39b64ec679b94429,50,52),(0xa75f8fb4c869a0b4,51,51),(0x660be78a8ab89bc4,51,53),(0x3c231c507c0ea8b0,51,55),(0xd9ace569a05666fe,52,52),(0xaa1e2ba2e4444c8,52,56),(0xeb771cb538909edb,53,60),(0xb1c6885d0a5a4250,54,55),(0x8f80cac5881cbc6c,55,59),(0x26cc6348e74fb24,56,59)]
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
theorem conclusion : AffineWireTree.Solves t7051 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7051

namespace W113Vega13.C00.N7052
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7052
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7052.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x7347f1a769830bfce3a0,0x110101010002,[.raw 2 0x35dddff 14 0x13102013c0133012e022202030a]⟩,⟨2,0x4e6b7a22bbabc919efe2,0x110101011002,[.raw 2 0x35ddd7f 14 0x131020304013c0133012e022208]⟩,⟨2,0x451f4bf99f030436885a,0x10120101100,[.raw 2 0x3ddf75f 31 0x12f020a3b0537053505341932282e052d0f2b0127021902130212060d2d1b]⟩,⟨2,0x46fa6b298c3a565736c0,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020137020104]⟩,⟨2,0x191e44588d21e0cbce2,0x101201010011,[.raw 2 0x377ddf5 10 0x13b020104012f020c04]⟩,⟨2,0x2fb3e918dc323bfbb312,0x101201010001,[.raw 2 0x377ddfd 10 0x13b02012f020c020106]⟩,⟨2,0xa3f0baf6106ff0a3f12c,0x100100111200,[.raw 2 0x37df57f 29 0x12b0219380f37193637330a310530142f2d2e01271423082104155519]⟩,⟨2,0x3ff645a312fe6d8e6410,0x1010210100100,[.raw 2 0x1df77df 12 0x1350133012f06013a020104]⟩,⟨2,0x4e7421dcff3d0fdd66e0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xdac6e472a5a2b1f0c92,0x1001010101102,[.raw 2 0x1f7775f 14 0x13c0133012d0203080131020104]⟩,⟨2,0x2ee23a66f9ef04d325bc,0x1001010101112,[.raw 2 0x1f77757 14 0x13c0133012e022202030a013102]⟩,⟨2,0x3a5b7c0ed6da4d9810a6,0x1101201010011,[.raw 2 0x177ddf5 8 0x139020104012f02]⟩,⟨2,0x54326a78011912dd724c,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013602]⟩,⟨2,0x2d87d49993ef045edaee,0x1121001010011,[.raw 2 0x177ddf5 8 0x137020104012f02]⟩,⟨2,0xe1d6f0393d4c9badd60,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x7e83667b8455bc426b0,0x1101201010001,[.raw 2 0x177ddfd 8 0x13902012f020104]⟩,⟨2,0x1b8d9b700e059dda10e6,0x112010000111,[.raw 2 0x35f7fd5 10 0x133012c012b06013002]⟩,⟨2,0x2e1a4ec83f7f13451fec,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1350133013206013002]⟩,⟨2,0x12bb0dc2533d4906ecae,0x110010200111,[.raw 2 0x35f7fd5 29 0xa3c0a3523340f334b32282f052c012a46230a22101d10194b19013002]⟩,⟨2,0x2af40a37818d81a9782e,0x110101001102,[.raw 2 0x35ddf5f 14 0x13c01330131020308012e022204]⟩,⟨2,0x3050474ce2a0ec054270,0x1001010210011,[.raw 2 0x1f77df5 10 0x12e022204013c020a04]⟩,⟨2,0x64db311e9cbdfaa9d46,0x1011011200011,[.raw 2 0x1d75ff5 14 0x1330130012c022402230a012b02]⟩,⟨2,0x71f5c7db72d8848769c,0x1010010100112,[.raw 2 0x1df77d7 10 0x1330224022306013a02]⟩,⟨2,0x15473ffffbe8e32e06d0,0x1010010101112,[.raw 2 0x1df7757 12 0x13302240223020308013b02]⟩,⟨2,0x77a659e9f960593bf3c,0x101021010011,[.raw 2 0x377ddf5 12 0x12e012c012b06012f020c04]⟩,⟨2,0x7df0a16e585fb5524f4,0x2011010001111,[.raw 2 0x3d77f55 8 0x133020304013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7052.length) := [(0x90ff39ce3f3529b3610,1,39),(0x11d186a86fc13de5764b0,3,17),(0x191fa278d87265c4a8d4,3,26),(0xd3a0f2ac33f0ce8f062c,13,36),(0x137989d9e76420931ca26,13,50),(0x139b7e271de5d3e4c4b2,14,46),(0x91e258fa0026cfefa944,14,50),(0x1b84fb3e4c2c4398efc8a,14,51),(0x3ef6c6c52ceeb0293dca,15,48),(0x2a05f2322a7ef91e3e02,15,53),(0xb9339b11b3d508047240,16,33),(0x7905dbdb0eb338bc34e8,17,46),(0x7d6b52baf37c8960dde0,17,50),(0x9c1da7bff64ddc2c04ec,17,51),(0xa919a8a8363bb156e9e2,18,46),(0x4a83b4dc552e91c9b264,18,50),(0x145de0c2c9331575c97d8,19,46),(0x53b8563025c2f02451f6,20,48),(0x71e31d9c4a0e0e752e3c,20,55),(0x10d78fe3212247515fb36,20,60),(0x1343b4cd870ab1f9964e,21,50),(0x1254db67e993ab3d00b76,22,46),(0x39140fe80daccdc15620,22,58),(0x21651ac5841346eea3b64,24,35),(0x23598af51ac5c07c58eb6,24,48),(0xc0e1eb0d4276e869273c,24,53),(0x5da9640447af344ee748,24,55),(0x1c2834c63a7283097218c,25,56),(0xab05cf233432ed686ada,25,60),(0x26eda3f65611b6911e6f0,26,35),(0x144f2ab744185cde1d470,26,43),(0x8971e5e76633c75261c2,26,50),(0xe69e0148c61c386f34b8,28,46),(0x3d78f367e5b5ac4a9454,29,29),(0xaada636d2d20ed7e4398,29,46),(0xfcacff279803dfe88748,29,48),(0x17566a12ccf3ea25b918,29,51),(0xf54d85e3adb24b7a1ad6,29,59),(0x728bb31a04d78f36aea2,29,60),(0x1444cd0ed0c062085ea8,32,36),(0xf8461879a091d5edf9e,32,39),(0x5940421e29df8d349c58,32,45),(0x216ed0d10515b6dcd2f2,32,58),(0x1cd994c7526ca4cd1829e,32,59),(0x21d78c4d6161ab9af8f76,32,60),(0x6d0ae1a905772b1b480,33,39),(0x438dfc9a1cf91ebee10e,33,50),(0xf53661f0842b0821bbba,33,58),(0x3cb67ec066b44fb356608,35,45),(0x1975128f4c4f517759e54,35,60),(0x372e531e6a7ed6944cce,36,38),(0x5a1d9204c821c2e496ec,36,55),(0x24c4b899ca107d2225fc,38,50),(0xc0d54deb75e70ac974d,38,60),(0x3b5f3ca5b00b72f271,39,39),(0x4f7bdb4291fd741c83,39,46),(0x25d7c0365efa131ba5c,39,50),(0x2afbfb56d68c81699d00,39,51),(0x1c2f20407d2b53b67c84,39,56),(0x142b4040828316a591c4f,44,47),(0x9935b951f41dea1ef5ab,44,56),(0x3187152581962bb17d13,46,55),(0x48c69a94bbda8262dccdf,47,47),(0x138ea501263f81e8e5d09,52,52),(0x613daddda211907786c5,55,57),(0x2705ebdb6b2bb00558521,55,58)]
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
theorem conclusion : AffineWireTree.Solves t7052 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7052

namespace W113Vega13.C00.N7053
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7053
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7053.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x65628191563241fc2e76,0x1021010101110,[.raw 2 0x1f77757 10 0x13a0209020306013102]⟩,⟨2,0x1766079c00bb62b04f98,0x120101011001,[.raw 2 0x37ddd7d 10 0x131020304013a020904]⟩,⟨2,0x26c69b60fa68722df3106,0x120101010001,[.raw 2 0x37dddfd 10 0x13102013a0209020306]⟩,⟨2,0xdbd9bed90243f8098cec,0x1021010100110,[.raw 2 0x1f777d7 10 0x13a0209040131020304]⟩,⟨2,0x2735d5f3191baa09c748,0x210010001111,[.raw 2 0x3df7f55 29 0x132020a3905380a371e3505340a301e2d142b02270e1d041906115019]⟩,⟨2,0x15be5d96d4e882884cff0,0x120010001111,[.raw 2 0x37f7f55 40 0x132020fd03a4b3809973704a63116893007842f02932d162a08266e2006a01d01dc185015189c1b]⟩,⟨2,0x7bc43c55dd76b6976594,0x110020001111,[.raw 2 0x35fff55 30 0x1320232386435642f642e0129012802270126281d141928180a1701e119]⟩,⟨2,0x1e668ce528a6e75e8751c,0x110012000111,[.raw 2 0x35f7fd5 23 0x53a0f380535143205310221021f041d02191413013002]⟩,⟨2,0x64c8f70594f8f20dbaf6,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1350133013206013002]⟩,⟨2,0xc29dda7de0e68fdf54de,0x10110201100,[.raw 2 0x3dd7f5f 10 0x12f0201390223020106]⟩,⟨2,0x14fb258e7115be4cef2c2,0x10120101100,[.raw 2 0x3ddf75f 29 0x12f020f39053705351932282e052d052c192b012704190213060d3219]⟩,⟨2,0x1641705546210b4135af4,0x110101001112,[.raw 2 0x35ddf57 6 0x13602012d02]⟩,⟨2,0x321688b6fff24ad1deda,0x1210010000111,[.raw 2 0x1df7fd5 14 0x13501330132060130012c012b06]⟩,⟨2,0xb6d733a6363ea1e4946c,0x1001010120110,[.raw 2 0x1f777d7 14 0x13a012e012b0209080131020304]⟩,⟨2,0x1e4d4999a3748bd12a8,0x1001010121110,[.raw 2 0x1f77757 14 0x13a012e012b020902030a013102]⟩,⟨2,0x36e688296f16f3649342,0x1020010100110,[.raw 2 0x1ff77d7 25 0x13a0205390538053705320531052f061d021c021828031415]⟩,⟨2,0xf285cebe3546eeb65678,0x2101101010001,[.raw 2 0x375ddfd 8 0x13902013a020304]⟩,⟨2,0xfb9feca794506d71fd86,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013602]⟩,⟨2,0x1020d5fbf55b74929aca4,0x2010010100110,[.raw 2 0x3df77d7 8 0x13a020139020304]⟩,⟨2,0x11d1bae266efef1d100fc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1a88f9e4701b4af4e484e,0x100100111200,[.raw 2 0x37df57f 25 0x12b02053a0a38053714330a30052e052c0421041f02151e15]⟩,⟨2,0xc90ae128e176fcdc8ee8,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1330130012b06012c02]⟩,⟨2,0x4c6886048465a1fdc562,0x100100211100,[.raw 2 0x37dfd5f 34 0x12b02643a19381936323501c83101963001c82c012a04276424501901821602f719]⟩,⟨2,0x3ca78c148d45909b2944,0x1012010000111,[.raw 2 0x1df7fd5 10 0x133020130012c012b06]⟩,⟨2,0x21c1d5699507c9f46824,0x1011010000211,[.raw 2 0x1d77ff5 25 0x133020a3805350530052c142b04210220021f02190a031915]⟩,⟨2,0x2c91a7cad8d49439dcc2,0x110012000101,[.raw 2 0x35f7fdd 12 0x13801320131060130020104]⟩,⟨2,0xb936ab4f818bdbbc655a,0x100200111100,[.raw 2 0x37ff55f 12 0x12b0201330130012c022408]⟩,⟨2,0x7668a68ad0cea13c7aa2,0x1101021010011,[.raw 2 0x177ddf5 29 0xf39053705351932282e052d052c192b012704190213060d3219012f02]⟩,⟨2,0x117ea9661671edff43b6,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201330130012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7053.length) := [(0xbc7789af0a45f01b6892,3,40),(0x2112a4ae5ced7d217b7e,13,54),(0x6865d343d87850ea8025c,14,50),(0x55fccc348778e495119e,14,58),(0x3ec85b9a6ea5d9126683a,15,50),(0x2a765e285d4ce7b48a198,16,46),(0x23eab4ab5550460729e80,16,51),(0x60c3b15b771ea5a19d41e,17,43),(0x34db43c06f922ffac2c1e,17,53),(0x11c0ea46c6c925cdfb0e6,18,55),(0x2e16173096ac9bdd279f0,19,43),(0xdcc65b614c1835568c8c,19,46),(0x6b4078cfbc4d9d44714a,21,50),(0x1df05483a86db05523f1c,22,45),(0x15c41c07cfb39160f4a98,23,29),(0x171e4d3a6396be819c94,23,44),(0x1cd748bed91eec9e859c,24,35),(0x24e856a33fb07d6183600,24,43),(0x4c65de76279e86fdaa220,24,48),(0x3a8db003f7624be94bc5c,24,54),(0x7ed78bdda26e9e4859274,24,58),(0x725b4830c40ac868b563a,25,45),(0x506ed408e78e8fc952844,25,56),(0x69af161fac3f1119cf6c,26,53),(0x2cd5764e8ba9752110f8,27,29),(0x17091800072373fc8bc0e,27,58),(0x7c710e77deeaccd221d4,28,56),(0x1f162c55f20dc3168b174,29,29),(0x1ddb1d1cab8c4f0b1ddac,29,31),(0xbb8f7bad407471c86604,29,32),(0x42c47c3b3d38b3acf344,29,38),(0x1e57d2ed6e9ff30ffe7e,29,39),(0x1ce09c0cf91e8a97f6f74,29,53),(0x5798568be7b4bbf84e3e,31,58),(0xc5016362a248230b3f318,32,36),(0x3752eaf1fb8965aee60c8,33,36),(0xd1bb22129417e913b4e,33,39),(0x7b562cd0ad1734365dd1a,33,46),(0x4b59540f7a862fbb1619a,33,50),(0x3050d6ff94d2cfd93bfb6,33,52),(0x175d3d7a1c926d54ce76a,33,53),(0xad7a2ebda5be92e3d96e,36,38),(0xb0301e669104f64e99c1,38,50),(0x86e3c7f5d516776d84,39,39),(0x1abc8fd43aa753cd36162,39,43),(0x8e5557fc58bb7116b788,39,46),(0x16afd097a01530e64f835,39,48),(0x23c6f4a5baa66f3d203ae,39,51),(0x1820c903713370643a42f,39,54),(0x110d581f279b2e3253355,39,56),(0x32c9e85adb9053f7298f,39,58),(0x90e326ccb7d0f09707b2,40,48),(0x4e022dd89d33ec6797bf,40,56),(0x3dcd2938694475a609ed,41,46),(0x1b0084ba1d5e2dab1bbd,41,48),(0x2b7d6deb9287e1af656f,42,43),(0x831cc2961ff109826334,42,46),(0x31edd237810ee7eb0893,42,50),(0xc11cf08d8a8fe61f858f,42,58),(0x7100d7dda992eed5a3de,44,47),(0x48153c7f34dbf2a7fd6f6,44,56),(0x105df3adcfeac775f3edf3,47,47),(0x86f3a57c2dc2982dafa8,51,53)]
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
theorem conclusion : AffineWireTree.Solves t7053 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7053

namespace W113Vega13.C00.N7055
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7055
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7055.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x6880bb0e94083588,0x100100111200,[.raw 2 0x37df57f 8 0x12b020133020604]⟩,⟨2,0x260cb4bf8b933b52a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x14444d95d1e441d08,0x110101001112,[.raw 2 0x35ddf57 6 0x13602012d02]⟩,⟨2,0x243afdcc5d19f2d90,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,0x9963566c95a571ae,0x102101111000,[.raw 2 0x37dd57f 10 0x130012c012b06013302]⟩,⟨2,0x20ad18559095e6554,0x120101010001,[.raw 2 0x37dddfd 12 0x13102013901330130022308]⟩,⟨2,0x5a5811519b780ad8,0x110020001111,[.raw 2 0x35fff55 21 0x132020f3505300a2f0a2e0a2c021d061802151411]⟩,⟨2,0x267c8036c4d98b174,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013602]⟩,⟨2,0x9622cbd4a6f95d32,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1350133013206013002]⟩,⟨2,0x3498b82ca7ee8dbc,0x1012010000111,[.raw 2 0x1df7fd5 10 0x133020130012c012b06]⟩,⟨2,0x8d442bb402e5e2d0,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020137020104]⟩,⟨2,0x18b32d32f5d4535fe,0x1021010101110,[.raw 2 0x1f77757 12 0x13901330130022308013102]⟩,⟨2,0xd5c2b4ea70e9542e,0x1121001010011,[.raw 2 0x177ddf5 8 0x137020104012f02]⟩,⟨2,0x2b2e0cd23f3e4bda,0x1001010121110,[.raw 2 0x1f77757 16 0x13901330130012e012b02230c013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7055.length) := [(0xed5bcd4cc0e0f5a,1,39),(0x1ad8bdf8ca934c30d0,1,43),(0x66dd1ab8e3085d2e8,1,52),(0x18f67a338255d71178,12,50),(0x7d98388173cebb636,14,48),(0x11307a5eeecc06920,14,51),(0x66ce0b3b9fb98668,14,56),(0x347657bbbc8835022,17,53),(0x2a1afc41f8abefd8,18,32),(0x3c44dda1454ac6450,18,35),(0x1cb3dbe6ac32789ee,18,48),(0x304186996b59a8f4c,18,57),(0x9c4856b397c523338,19,35),(0x18e2e9bb9497b096a,19,46),(0x5537db606c81c3274,19,51),(0x10961aa5eb2373b5c,19,57),(0x3225defca5e3b59f2,22,50),(0x75f465896d93fb888,24,35),(0x83fcb6cd187728354,24,48),(0x331e257855206efbe,24,53),(0x4d926d05de2dc6a6c,24,56),(0x653b38f5a41db29cc,25,47),(0x2776a4810652738cc,25,51),(0xd75e664272c6482c,25,57),(0xe9caadaa459c49c2,26,51),(0xa5ba61ece90dd330,29,29),(0x120de470bccf2d888,29,46),(0x19e51f4d046a28ff8,29,53),(0x288cd77363cf7852c,31,48),(0x5e65f42677fbf968,32,36),(0x1b5974493f247bd8,32,39),(0x331899eba406d4fe6,32,54),(0x30d70ef8d5147233c,33,53),(0x8bb9f6e123b23aa18,34,35),(0x353903906614df9e0,35,36),(0xdd14873331769926,35,42),(0x1e17b8a2a202e5d64,35,43),(0x168449c10a1474bf58,35,45),(0x1e3ea5fa0dca86e,35,51),(0x35c7da882836f0fa,36,47),(0x3a3c61b4e20ca5f,39,39),(0x12fb5fc6dcf4249d1,39,43),(0x70a4d87ed2e410f8,39,46),(0x43e2e246cc63f2e7,39,47),(0xdff958e7642a352f,39,48),(0x1fdf18af486ed476a,39,51),(0x554997fee9a0ec61,40,48),(0x9ca67d672692a6f,42,46),(0x2043c7108097023,42,48),(0xba9cfd614acd3a97,42,57),(0x55704b780cf3508,43,43),(0x2ad79f4d5c383fe25,43,52),(0x110b58541211dbcf9,43,53),(0x88747142c78487fa8,43,56),(0x10e832daecc8c46984,44,46),(0x336e8d5c71842e974,44,57),(0x7d104ddc626ad0fd2,45,48),(0x3884225b6555ed3bf,45,56),(0x2647f6f8effbc46aa,46,46),(0x13a424c753e346df13,46,51),(0x11145915375af70da3,46,53),(0xe25feb3ceb391c036,46,54),(0x8be6a2c0e648ffe0b,46,56),(0xb9b564a985bef75e1,47,47),(0x3b22da39568158815,47,50),(0x538875ff16212375c,48,53),(0x9b6472f27cf488f,49,49),(0x5ab52a123936c918d,49,56),(0x7ded0878ee9743f95,50,50),(0x4da145fd0fef39d4c,50,51),(0x4e76af1b4bab212f6,50,55),(0x1196df33b1c3d0de2,50,56),(0x7982adcefd48feb7d,51,51),(0x7c9fc5e1f9538230a,51,52),(0x14ae37f71ae4e763a,53,54),(0xd0a092031191cd470,54,55),(0x23dc231516d945e6a6,54,57),(0xa4e40f77295d4c8a6,55,56)]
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
theorem conclusion : AffineWireTree.Solves t7055 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7055

namespace W113Vega13.C00.N7056
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7056
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7056.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,54788,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340132013006012c02]⟩,⟨2,0x2a15f,0x1001010110002,[.raw 2 0x1f775ff 6 0x12d02013602]⟩,⟨2,0x1b0d7,0x1121001010011,[.raw 2 0x177ddf5 8 0x137020104012f02]⟩,⟨2,0x197ef,0x110101001112,[.raw 2 0x35ddf57 6 0x13602012d02]⟩,⟨2,20969,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1350133013206013002]⟩,⟨2,0x26886,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,65392,0x1101001210011,[.raw 2 0x177ddf5 29 0x193905380a3705341432142e0f2b01271e23021d0a1314012d19012f02]⟩,⟨2,63194,0x1012010000111,[.raw 2 0x1df7fd5 10 0x133020130012c012b06]⟩,⟨2,47908,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13302012b020604]⟩,⟨2,52515,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,89697,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020137020104]⟩,⟨2,37401,0x210010001111,[.raw 2 0x3df7f55 29 0x132020a3905370f350534052e052d052c0a2b0127061d041802122319]⟩,⟨2,2445,0x110020001111,[.raw 2 0x35fff55 25 0x1320205390a3514310a2f0a2e052c0127021d08190c182315]⟩,⟨2,20242,0x10110201110,[.raw 2 0x3dd7f57 33 0x12f0201043c390a3705350f341932052e052d142c192b012702130612040d411b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7056.length) := [(3242,0,0),(6363,0,1),(6253,0,2),(6162,0,3),(6361,0,4),(6085,0,5),(6588,0,6),(6113,0,7),(6291,0,8),(6564,0,9),(6517,0,10),(6538,0,11),(6251,0,12),(3160,1,1),(6226,1,2),(6423,1,3),(6538,1,4),(6754,1,5),(5847,1,6),(6690,1,7),(6391,1,8),(5926,1,9),(6082,1,10),(5971,1,11),(6288,1,12),(90602,1,18),(0x41a3a,1,24),(0x1fe85,1,36),(61609,1,39),(0x7b8fe,1,43),(0xf53fb,1,45),(0xbe3cb,1,47),(0x17c894,1,50),(0x111f0b,1,51),(0x286813,1,52),(3489,2,2),(6348,2,3),(6082,2,4),(5277,2,5),(7279,2,6),(5659,2,7),(6420,2,8),(6886,2,9),(6686,2,10),(7051,2,11),(6795,2,12),(3035,3,3),(5952,3,4),(5905,3,5),(7082,3,6),(5841,3,7),(6128,3,8),(7134,3,9),(6923,3,10),(6960,3,11),(6215,3,12),(0xbfbab,3,24),(76390,3,39),(0x12ce5d,3,44),(0x2d4ca,3,49),(0x144436,3,50),(0x73ad8,3,51),(0x3d79b,3,52),(0x5930f,3,53),(0x2aecbf,3,56),(3037,4,4),(6110,4,5),(6913,4,6),(5908,4,7),(6084,4,8),(7041,4,9),(6886,4,10),(6799,4,11),(6008,4,12),(3774,5,5),(5869,5,6),(6756,5,7),(5836,5,8),(6682,5,9),(6710,5,10),(6095,5,11),(5428,5,12),(2950,6,6),(6591,6,7),(7043,6,8),(5180,6,9),(5323,6,10),(5838,6,11),(7365,6,12),(3120,7,7),(5842,7,8),(7134,7,9),(7046,7,10),(6639,7,11),(5618,7,12),(3091,8,8),(6991,8,9),(6806,8,10),(6871,8,11),(6268,8,12),(2375,9,9),(5075,9,10),(5318,9,11),(7092,9,12),(2719,10,10),(5523,10,11),(6784,10,12),(2950,11,11),(7083,11,12),(3317,12,12),(0x168e8a,12,43),(0x1a0b08,12,51),(0x27823,13,50),(23420,18,46),(1736,24,48),(0x54306,24,56),(0x11fb3a,24,57),(80400,26,50),(23759,29,29),(1467,29,33),(1722,29,39),(0x92b45,29,46),(12020,29,48),(0x70746,29,54),(56712,31,50),(0x207ad,32,57),(23562,33,39),(61506,33,50),(0x37026,33,56),(0x46b4e,34,35),(0xd7f84,35,36),(0x93b87,35,43),(0x1f5b60,35,57),(0xaa233,36,48),(0xea12f,36,50),(0x196b0,39,43),(0x26154,39,46),(21696,39,47),(55611,39,48),(70954,39,51),(14564,39,54),(3385,39,57),(0x4edee,43,53),(0xc65ce,43,56),(98795,45,53),(0xb293d,46,46),(0x16d688,46,50),(41431,46,53),(0x32312,46,54),(0x5f3a2,46,55),(0x1492e6,46,56),(0x2f5abb,46,57),(0xc78a9,47,47),(0x8e38d,49,56),(86290,50,50),(0x93a8f,51,51),(81655,51,54),(0x9b508,51,56),(98035,51,57),(0x5bc17,52,56),(0x428ab,52,57),(0x723fe,53,57),(0x1eee4,54,56),(0xb0b70,55,56),(94231,55,57),(0x1a5525,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1242,![4,-11,32,10,2,-40,23,-18,12,0,-5,14,28]),(337,![5,-10,14,20,17,8,-29,20,17,-40,-31,-25,19])]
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
theorem conclusion : AffineWireTree.Solves t7056 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7056

namespace W113Vega13.C00.N7057
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7057
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7057.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1909c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,3262,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1340132013006012c02]⟩,⟨2,0x1a092,0x100100111200,[.raw 2 0x37df57f 8 0x12b020133020604]⟩,⟨2,0x1f241,0x100100121100,[.raw 2 0x37df75f 8 0x12b02012e020a04]⟩,⟨2,0x2e479,0x110201010001,[.raw 2 0x35fddfd 31 0x1310219370534193314321930052e052d052b0127021d041804130212281b]⟩,⟨2,5251,0x1011011020011,[.raw 2 0x1d75ff5 8 0x12e020a04012b02]⟩,⟨2,0x1a748,0x1001210100110,[.raw 2 0x1f777d7 18 0x137013401330130012c0a01320131013006]⟩,⟨2,12945,0x1210010000111,[.raw 2 0x1df7fd5 14 0x13501330132060130012c012b06]⟩,⟨2,842,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201340132013006]⟩,⟨2,67268,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,52351,0x210010001111,[.raw 2 0x3df7f55 10 0x1320201340130012c06]⟩,⟨2,40566,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013002]⟩,⟨2,3126,0x110210000111,[.raw 2 0x35f7fd5 39 0x2ac3702933402ac3302933201c83101af2c0428012701fa24321d281b0a180a1204a61b013002]⟩,⟨2,9927,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1350133013206013002]⟩,⟨2,0x19367,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f02012e020b04]⟩,⟨2,39122,0x2001101111000,[.raw 2 0x3f5d57f 10 0x1300201350133013206]⟩,⟨2,27397,0x1012010000111,[.raw 2 0x1df7fd5 10 0x133020130012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7057.length) := [(9143,0,0),(16236,0,1),(16132,0,2),(16212,0,3),(18063,0,4),(16246,0,5),(16027,0,6),(16412,0,7),(16193,0,8),(16184,0,9),(16216,0,10),(16148,0,11),(16399,0,12),(8432,1,1),(16845,1,2),(16754,1,3),(16257,1,4),(16703,1,5),(16877,1,6),(16723,1,7),(16660,1,8),(16843,1,9),(16773,1,10),(16816,1,11),(16698,1,12),(0x910c9,1,17),(25893,1,18),(21771,1,43),(0xdf9d5,1,46),(0x10ad35,1,51),(8515,2,2),(16764,2,3),(16296,2,4),(16754,2,5),(16794,2,6),(16467,2,7),(16787,2,8),(16934,2,9),(16743,2,10),(16953,2,11),(16781,2,12),(8380,3,3),(16241,3,4),(16765,3,5),(16827,3,6),(16701,3,7),(16810,3,8),(16778,3,9),(16837,3,10),(16836,3,11),(16765,3,12),(0x86af9,3,13),(0x1ffa6,3,17),(16780,3,39),(0xac897,3,45),(0x47268,3,51),(0x826c4,3,52),(8993,4,4),(16293,4,5),(16096,4,6),(16314,4,7),(16256,4,8),(16299,4,9),(16170,4,10),(16209,4,11),(16406,4,12),(0x21e597,4,55),(8390,5,5),(16755,5,6),(16750,5,7),(16837,5,8),(16748,5,9),(16804,5,10),(16806,5,11),(16751,5,12),(8539,6,6),(16836,6,7),(16700,6,8),(16859,6,9),(16764,6,10),(16783,6,11),(16612,6,12),(8498,7,7),(16735,7,8),(16646,7,9),(16802,7,10),(16637,7,11),(16675,7,12),(8454,8,8),(16687,8,9),(16833,8,10),(16777,8,11),(16822,8,12),(8407,9,9),(16696,9,10),(16788,9,11),(16629,9,12),(8394,10,10),(16747,10,11),(16777,10,12),(0x66669,10,18),(8407,11,11),(16739,11,12),(0x95e2d,11,50),(8348,12,12),(35647,12,39),(0x1c46d,12,43),(0x346e27,12,46),(5733,13,50),(81907,15,50),(5054,16,48),(24701,17,53),(0x37fc9,18,32),(45089,18,35),(95968,19,48),(49775,20,50),(0x695a6,20,55),(0x204b8,21,55),(0x1f31d,22,47),(0xc5791,22,49),(0x39db2,24,35),(0x36137,24,48),(1941,24,55),(0x2514d,25,48),(0x3cb72,25,55),(0x6454d,26,50),(9745,29,29),(34706,29,45),(0x2a8e8,29,46),(34258,29,55),(15388,32,39),(0x6fc39,32,55),(3959,33,39),(0x151aa5,34,46),(0x7cb6a,34,48),(0x1166ea,34,51),(0xda93e,34,55),(0x4715d,35,43),(0x11c3da,35,45),(0xb57cf,35,49),(0x51490,35,51),(536,38,50),(21575,38,55),(1214,39,39),(15186,39,46),(51848,39,48),(0x28a3a,39,51),(2326,41,55),(0x1c209d,43,53),(0x116f16,44,46),(0x8e2cd,45,46),(0x143de9,45,48),(0x1c4f3c,45,51),(0x62543,46,53),(0x6c891,47,49),(0x264e4,47,54),(0x384ea,47,55),(17526,48,52),(0x178648,49,49),(0xfc37e,50,51),(0x8a181,51,52),(0x109826,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(34531,![3,-2,3,0,-2,2,4,-3,-1,-3,2,-4,-1]),(183,![30,-25,-40,0,8,7,-26,28,16,-32,12,-19,13]),(250,![11,-8,30,0,18,5,-40,-35,13,-6,-2,8,14])]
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
theorem conclusion : AffineWireTree.Solves t7057 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7057

namespace W113Vega13.C00.N7058
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t7058
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t7058.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x965036d968d0f54,0x2001101111000,[.raw 2 0x3f5d57f 10 0x1300201350133013206]⟩,⟨2,0xba7656cd3fcdaf90,0x1201101110000,[.raw 2 0x1f5d5ff 24 0x64366435022a02270126281d0a1314122811029313013202]⟩,⟨2,0x1154258d0488f384,0x1001121110000,[.raw 2 0x1f5d5ff 25 0x536053519310530052f052e0127021b0a190a182315013202]⟩,⟨2,0x1b7616ed845bd4ee,0x1001010121100,[.raw 2 0x1f7775f 14 0x136013201300202080131020104]⟩,⟨2,0x36eb6bbf0f8f4f8a,0x110101021001,[.raw 2 0x35ddf7d 14 0x132013101300601360202020106]⟩,⟨2,0x4750b54d8cd6e3c,0x110101020001,[.raw 2 0x35ddffd 29 0x13102193614330f321430052f142e192b012714230821041a14012319]⟩,⟨2,0x68ecd5b744eb9e8,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13302012b020604]⟩,⟨2,0xa4d1e0fd3a7b2d0c,0x1012010000111,[.raw 2 0x1df7fd5 10 0x133020130012c012b06]⟩,⟨2,0x6edbedf6ba26da04,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013302]⟩,⟨2,0x1b464b8ac7bb90be,0x102101111000,[.raw 2 0x37dd57f 10 0x130012c012b06013302]⟩,⟨2,0x40b43b418960ca64,0x210010001111,[.raw 2 0x3df7f55 24 0x1320264366435022a02270126281d0a1314122811029313]⟩,⟨2,0x37a1e081c2969fa4,0x1210010000111,[.raw 2 0x1df7fd5 14 0x13501330132060130012c012b06]⟩,⟨2,0x4badee4fc9decc74,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xb2103615f8631e6,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1350133013206013002]⟩,⟨2,0xa2ea40c3ab064f70,0x110101020011,[.raw 2 0x35ddff5 14 0x131020104013601320130020208]⟩,⟨2,0x29d1042aba4fe0dc,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013602]⟩,⟨2,0x293bf8d0a2520f02,0x1001010121110,[.raw 2 0x1f77757 29 0x193614330f321430052f142e192b012714230821041a14012319013102]⟩,⟨2,0x83317ef8cea33516,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13602012a01290128012701261421461f141a01af11]⟩,⟨2,0x419cb9add7b8dcca,0x1001010120000,[.raw 2 0x1f777ff 20 0x13602012a01290128012701265a21141a01af0f]⟩,⟨2,0x99482c608b8a2f6,0x1001010121000,[.raw 2 0x1f7777f 29 0x136013201300605360a34053305310a21021e021d021b021902151915]⟩,⟨2,0x203f1c38178bf8fc,0x1001010121010,[.raw 2 0x1f77777 14 0x136013201300201080131020204]⟩,⟨2,0x24c0f78a247801ba,0x10120101100,[.raw 2 0x3ddf75f 29 0x12f020536053514341e324b2e142c192b0127021d0a12020e080d4b19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t7058.length) := [(0x73b04bfc29519b78,1,19),(0x658a64a8b4115894,1,26),(0x12199fa4c0aa4210,1,33),(0x4d70b245dad84a6fa,1,52),(0x2bef3c77640914a,2,39),(0x616e74a7129c4296,3,52),(0xad467f8223010f7c,14,51),(0x1744a73fa22ea1af0,16,36),(0xd1795adb118f1e38,17,48),(0x19d65d0b2e5bb5b8,18,35),(0x1d7eadff0fbb2aba2,18,48),(0xd268c90c01a091e8,18,49),(0x31e1231ccb338016e,18,50),(0xece5af9605dd375e,18,53),(0x22c4cc0520dc83e72,18,54),(0x2582781a291c326fc,19,35),(0x15673c45d2de9b096,19,48),(0x160b2b006dee0ffd4,20,35),(0x7b2a5405b85f1286,21,54),(0xa770035e527d62ac,22,22),(0xe6566daab2e2396c,22,29),(0x39dd11be433265610,22,36),(0x636d6da50431af5a,22,49),(0x108ef44a6790748c6,22,54),(0x1e1f95c24221cad2a,23,54),(0x4c192e66e22ef284,24,35),(0x29155709ac8ce0ec,25,36),(0x18a4a0f4869e1c030,26,54),(0x129c67de4dcd2fd0,27,39),(0x163347ed4c0c1ef88,28,36),(0x85f627c4349c45b8,28,48),(0xbdaa0f95ff068e54,29,29),(0x558d9ac158b2cd164,29,35),(0x3680aebd00db8edb0,29,36),(0xc817c393792a300e,29,44),(0x12006ac5e7c74ae88,29,48),(0x186d91675eebc1246,29,49),(0x126d888844c2d0d44,30,36),(0xddf73e10e16141ac,32,36),(0x5a12666cfd998c10,32,48),(0x4a1241b124461130,33,36),(0x4029c7af1f57886,33,39),(0x1169bf6596d9ce76,33,43),(0x65f739791476e6ba,33,50),(0x956310f21ed96bdc,33,53),(0x416fe5746305efed4,35,36),(0x5b1cfe7a0ff2e2552,35,43),(0x31261bd103fe48314,35,45),(0x7bb54398a7095ca9a,35,51),(0x148c165e8ce66d96,36,41),(0x1ce41a9597083a2a0,36,49),(0xa0c333539534d3,39,39),(0x4670339970c4dc56,39,43),(0x47444d3c6f9dcc16,39,46),(0x4bbafae72697343,39,48),(0x213f94cf42854a4c,39,51),(0x24efd1146de3db19,42,48),(0x3677e2dfbe42dcbba,43,43),(0x317b5a528fe63cfa3,43,46),(0x46b0a1c6051887317,43,48),(0x18a12e0186000e96,43,52),(0x4a465b48cffda3a50,43,53),(0x2cb8274add1481a27,43,54),(0x27325ed1584f8f2ec,46,46),(0x2fa090d82522a0417,47,47),(0xae1e5c720055974f,48,52),(0x3c8489f14efbe5368,50,50),(0x5f114fc0ce24b13a5,51,52),(0x2817ca1b17e70c07f,51,53),(0x4e7760512dfd4cac,52,52)]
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
theorem conclusion : AffineWireTree.Solves t7058 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N7058

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve7058 : AffineWireTree.Solves t7058 goal := N7058.conclusion
theorem solve7057 : AffineWireTree.Solves t7057 goal := N7057.conclusion
theorem solve7056 : AffineWireTree.Solves t7056 goal := N7056.conclusion
theorem solve7055 : AffineWireTree.Solves t7055 goal := N7055.conclusion
theorem solve7054 : AffineWireTree.Solves t7054 goal := AffineWireTree.combine t7054 l7054 goal solve7055 solve7056
theorem solve7053 : AffineWireTree.Solves t7053 goal := N7053.conclusion
theorem solve7052 : AffineWireTree.Solves t7052 goal := N7052.conclusion
theorem solve7051 : AffineWireTree.Solves t7051 goal := N7051.conclusion
theorem solve7050 : AffineWireTree.Solves t7050 goal := AffineWireTree.combine t7050 l7050 goal solve7051 solve7052
theorem solve7049 : AffineWireTree.Solves t7049 goal := N7049.conclusion
theorem solve7048 : AffineWireTree.Solves t7048 goal := AffineWireTree.combine t7048 l7048 goal solve7049 solve7050
theorem solve7047 : AffineWireTree.Solves t7047 goal := AffineWireTree.combine t7047 l7047 goal solve7048 solve7053
theorem solve7046 : AffineWireTree.Solves t7046 goal := N7046.conclusion
theorem solve7045 : AffineWireTree.Solves t7045 goal := AffineWireTree.combine t7045 l7045 goal solve7046 solve7047
theorem solve7044 : AffineWireTree.Solves t7044 goal := AffineWireTree.combine t7044 l7044 goal solve7045 solve7054
theorem solve7043 : AffineWireTree.Solves t7043 goal := AffineWireTree.combine t7043 l7043 goal solve7044 solve7057
theorem solve7042 : AffineWireTree.Solves t7042 goal := AffineWireTree.combine t7042 l7042 goal solve7043 solve7058
theorem solve7041 : AffineWireTree.Solves t7041 goal := N7041.conclusion
theorem solve7040 : AffineWireTree.Solves t7040 goal := N7040.conclusion
theorem solve7039 : AffineWireTree.Solves t7039 goal := N7039.conclusion
theorem solve7038 : AffineWireTree.Solves t7038 goal := N7038.conclusion
theorem solve7037 : AffineWireTree.Solves t7037 goal := N7037.conclusion
theorem solve7036 : AffineWireTree.Solves t7036 goal := AffineWireTree.combine t7036 l7036 goal solve7037 solve7038
theorem solve7035 : AffineWireTree.Solves t7035 goal := N7035.conclusion
theorem solve7034 : AffineWireTree.Solves t7034 goal := N7034.conclusion
theorem solve7033 : AffineWireTree.Solves t7033 goal := N7033.conclusion
theorem solve7032 : AffineWireTree.Solves t7032 goal := AffineWireTree.combine t7032 l7032 goal solve7033 solve7034
theorem solve7031 : AffineWireTree.Solves t7031 goal := AffineWireTree.combine t7031 l7031 goal solve7032 solve7035
theorem solve7030 : AffineWireTree.Solves t7030 goal := AffineWireTree.combine t7030 l7030 goal solve7031 solve7036
theorem solve7029 : AffineWireTree.Solves t7029 goal := AffineWireTree.combine t7029 l7029 goal solve7030 solve7039
theorem solve7028 : AffineWireTree.Solves t7028 goal := AffineWireTree.combine t7028 l7028 goal solve7029 solve7040
theorem solve7027 : AffineWireTree.Solves t7027 goal := N7027.conclusion
theorem solve7026 : AffineWireTree.Solves t7026 goal := N7026.conclusion
theorem solve7025 : AffineWireTree.Solves t7025 goal := N7025.conclusion
theorem solve7024 : AffineWireTree.Solves t7024 goal := AffineWireTree.combine t7024 l7024 goal solve7025 solve7026
theorem solve7023 : AffineWireTree.Solves t7023 goal := N7023.conclusion
theorem solve7022 : AffineWireTree.Solves t7022 goal := AffineWireTree.combine t7022 l7022 goal solve7023 solve7024
theorem solve7021 : AffineWireTree.Solves t7021 goal := N7021.conclusion
theorem solve7020 : AffineWireTree.Solves t7020 goal := AffineWireTree.combine t7020 l7020 goal solve7021 solve7022
theorem solve7019 : AffineWireTree.Solves t7019 goal := AffineWireTree.combine t7019 l7019 goal solve7020 solve7027
theorem solve7018 : AffineWireTree.Solves t7018 goal := AffineWireTree.combine t7018 l7018 goal solve7019 solve7028
theorem solve7017 : AffineWireTree.Solves t7017 goal := N7017.conclusion
theorem solve7016 : AffineWireTree.Solves t7016 goal := AffineWireTree.combine t7016 l7016 goal solve7017 solve7018
theorem solve7015 : AffineWireTree.Solves t7015 goal := AffineWireTree.combine t7015 l7015 goal solve7016 solve7041
theorem solve7014 : AffineWireTree.Solves t7014 goal := N7014.conclusion
theorem solve7013 : AffineWireTree.Solves t7013 goal := N7013.conclusion
theorem solve7012 : AffineWireTree.Solves t7012 goal := AffineWireTree.combine t7012 l7012 goal solve7013 solve7014
theorem solve7011 : AffineWireTree.Solves t7011 goal := AffineWireTree.combine t7011 l7011 goal solve7012 solve7015
theorem solve7010 : AffineWireTree.Solves t7010 goal := AffineWireTree.combine t7010 l7010 goal solve7011 solve7042
theorem solve7009 : AffineWireTree.Solves t7009 goal := N7009.conclusion
theorem solve7008 : AffineWireTree.Solves t7008 goal := N7008.conclusion
theorem solve7007 : AffineWireTree.Solves t7007 goal := N7007.conclusion
theorem solve7006 : AffineWireTree.Solves t7006 goal := N7006.conclusion
theorem solve7005 : AffineWireTree.Solves t7005 goal := AffineWireTree.combine t7005 l7005 goal solve7006 solve7007
theorem solve7004 : AffineWireTree.Solves t7004 goal := AffineWireTree.combine t7004 l7004 goal solve7005 solve7008
theorem solve7003 : AffineWireTree.Solves t7003 goal := N7003.conclusion
theorem solve7002 : AffineWireTree.Solves t7002 goal := N7002.conclusion
theorem solve7001 : AffineWireTree.Solves t7001 goal := AffineWireTree.combine t7001 l7001 goal solve7002 solve7003
theorem solve7000 : AffineWireTree.Solves t7000 goal := AffineWireTree.combine t7000 l7000 goal solve7001 solve7004
theorem solve6999 : AffineWireTree.Solves t6999 goal := AffineWireTree.combine t6999 l6999 goal solve7000 solve7009
theorem solve6998 : AffineWireTree.Solves t6998 goal := N6998.conclusion
theorem solve6997 : AffineWireTree.Solves t6997 goal := AffineWireTree.combine t6997 l6997 goal solve6998 solve6999
theorem solve6996 : AffineWireTree.Solves t6996 goal := N6996.conclusion
theorem solve6995 : AffineWireTree.Solves t6995 goal := AffineWireTree.combine t6995 l6995 goal solve6996 solve6997
theorem solve6994 : AffineWireTree.Solves t6994 goal := N6994.conclusion
theorem solve6993 : AffineWireTree.Solves t6993 goal := AffineWireTree.combine t6993 l6993 goal solve6994 solve6995
theorem solve6992 : AffineWireTree.Solves t6992 goal := AffineWireTree.combine t6992 l6992 goal solve6993 solve7010
theorem solve6991 : AffineWireTree.Solves t6991 goal := N6991.conclusion
theorem solve6990 : AffineWireTree.Solves t6990 goal := N6990.conclusion
theorem solve6989 : AffineWireTree.Solves t6989 goal := AffineWireTree.combine t6989 l6989 goal solve6990 solve6991
theorem solve6988 : AffineWireTree.Solves t6988 goal := N6988.conclusion
theorem solve6987 : AffineWireTree.Solves t6987 goal := N6987.conclusion
theorem solve6986 : AffineWireTree.Solves t6986 goal := N6986.conclusion
theorem solve6985 : AffineWireTree.Solves t6985 goal := AffineWireTree.combine t6985 l6985 goal solve6986 solve6987
theorem solve6984 : AffineWireTree.Solves t6984 goal := AffineWireTree.combine t6984 l6984 goal solve6985 solve6988
theorem solve6983 : AffineWireTree.Solves t6983 goal := AffineWireTree.combine t6983 l6983 goal solve6984 solve6989
theorem solve6982 : AffineWireTree.Solves t6982 goal := N6982.conclusion
theorem solve6981 : AffineWireTree.Solves t6981 goal := N6981.conclusion
theorem solve6980 : AffineWireTree.Solves t6980 goal := N6980.conclusion
theorem solve6979 : AffineWireTree.Solves t6979 goal := AffineWireTree.combine t6979 l6979 goal solve6980 solve6981
theorem solve6978 : AffineWireTree.Solves t6978 goal := N6978.conclusion
theorem solve6977 : AffineWireTree.Solves t6977 goal := AffineWireTree.combine t6977 l6977 goal solve6978 solve6979
theorem solve6976 : AffineWireTree.Solves t6976 goal := AffineWireTree.combine t6976 l6976 goal solve6977 solve6982
theorem solve6975 : AffineWireTree.Solves t6975 goal := AffineWireTree.combine t6975 l6975 goal solve6976 solve6983
theorem solve6974 : AffineWireTree.Solves t6974 goal := N6974.conclusion
theorem solve6973 : AffineWireTree.Solves t6973 goal := N6973.conclusion
theorem solve6972 : AffineWireTree.Solves t6972 goal := AffineWireTree.combine t6972 l6972 goal solve6973 solve6974
theorem solve6971 : AffineWireTree.Solves t6971 goal := N6971.conclusion
theorem solve6970 : AffineWireTree.Solves t6970 goal := N6970.conclusion
theorem solve6969 : AffineWireTree.Solves t6969 goal := AffineWireTree.combine t6969 l6969 goal solve6970 solve6971
theorem solve6968 : AffineWireTree.Solves t6968 goal := N6968.conclusion
theorem solve6967 : AffineWireTree.Solves t6967 goal := AffineWireTree.combine t6967 l6967 goal solve6968 solve6969
theorem solve6966 : AffineWireTree.Solves t6966 goal := AffineWireTree.combine t6966 l6966 goal solve6967 solve6972
theorem solve6965 : AffineWireTree.Solves t6965 goal := AffineWireTree.combine t6965 l6965 goal solve6966 solve6975
theorem solve6964 : AffineWireTree.Solves t6964 goal := AffineWireTree.combine t6964 l6964 goal solve6965 solve6992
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
    have v5985 : Valid t5985 x := by
      refine push_valid 38 t3089 ⟨negLinear l3089, true⟩ x v3089 ?_
      change 0 < evalLinear (negLinear l3089) x
      rw [evalLinear_neg, e3089]
      exact neg_pos.mpr (hneg 3406 (by decide))
    have e5985 : evalLinear l5985 x = signedMass w 4819 := eval_mask w 4819 l5985 (by decide +kernel)
    have v5986 : Valid t5986 x := by
      refine push_valid 38 t5985 ⟨l5985, false⟩ x v5985 ?_
      change 0 ≤ evalLinear l5985 x
      rw [e5985]
      exact hpos 4819 (by decide)
    have e5986 : evalLinear l5986 x = signedMass w 6739 := eval_mask w 6739 l5986 (by decide +kernel)
    have v6680 : Valid t6680 x := by
      refine push_valid 38 t5986 ⟨negLinear l5986, true⟩ x v5986 ?_
      change 0 < evalLinear (negLinear l5986) x
      rw [evalLinear_neg, e5986]
      exact neg_pos.mpr (hneg 6739 (by decide))
    have e6680 : evalLinear l6680 x = signedMass w 3207 := eval_mask w 3207 l6680 (by decide +kernel)
    have v6962 : Valid t6962 x := by
      refine push_valid 38 t6680 ⟨negLinear l6680, true⟩ x v6680 ?_
      change 0 < evalLinear (negLinear l6680) x
      rw [evalLinear_neg, e6680]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e6962 : evalLinear l6962 x = signedMass w 3409 := eval_mask w 3409 l6962 (by decide +kernel)
    have v6963 : Valid t6963 x := by
      refine push_valid 38 t6962 ⟨l6962, false⟩ x v6962 ?_
      change 0 ≤ evalLinear l6962 x
      rw [e6962]
      exact hpos 3409 (by decide)
    have e6963 : evalLinear l6963 x = signedMass w 3215 := eval_mask w 3215 l6963 (by decide +kernel)
    have v6964 : Valid t6964 x := by
      refine push_valid 38 t6963 ⟨l6963, false⟩ x v6963 ?_
      change 0 ≤ evalLinear l6963 x
      rw [e6963]
      exact hpos 3215 (by decide)
    exact solve6964 x (fun j => hw.nonneg _) (weights_mass w hw) v6964
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
