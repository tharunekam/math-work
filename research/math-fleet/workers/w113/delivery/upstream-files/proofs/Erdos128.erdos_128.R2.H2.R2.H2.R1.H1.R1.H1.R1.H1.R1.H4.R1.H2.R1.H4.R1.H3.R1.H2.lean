import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
def t7441 := AffineClosure.negative t5985 l5985
def l7441 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t8427 := AffineClosure.negative t7441 l7441
def l8427 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8428 := AffineClosure.positive t8427 l8427
def l8428 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8462 := AffineClosure.negative t8428 l8428
def l8462 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t8463 := AffineClosure.positive t8462 l8462
def l8463 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1]
def t8464 := AffineClosure.positive t8463 l8463
def l8464 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t8465 := AffineClosure.positive t8464 l8464
def l8465 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t8466 := AffineClosure.positive t8465 l8465
def l8466 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t8467 := AffineClosure.positive t8466 l8466
def t8468 := AffineClosure.negative t8466 l8466
def t8469 := AffineClosure.negative t8465 l8465
def l8469 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8470 := AffineClosure.positive t8469 l8469
def t8471 := AffineClosure.negative t8469 l8469
def l8471 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t8472 := AffineClosure.positive t8471 l8471
def l8472 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t8473 := AffineClosure.positive t8472 l8472
def t8474 := AffineClosure.negative t8472 l8472
def t8475 := AffineClosure.negative t8471 l8471
def l8475 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,1]
def t8476 := AffineClosure.positive t8475 l8475
def t8477 := AffineClosure.negative t8475 l8475
def t8478 := AffineClosure.negative t8464 l8464
def t8479 := AffineClosure.negative t8463 l8463
def l8479 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t8480 := AffineClosure.positive t8479 l8479
def l8480 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t8481 := AffineClosure.positive t8480 l8480
def l8481 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t8482 := AffineClosure.positive t8481 l8481
def l8482 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t8483 := AffineClosure.positive t8482 l8482
def t8484 := AffineClosure.negative t8482 l8482
def t8485 := AffineClosure.negative t8481 l8481
def t8486 := AffineClosure.negative t8480 l8480
def l8486 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t8487 := AffineClosure.positive t8486 l8486
def t8488 := AffineClosure.negative t8486 l8486
def l8488 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t8489 := AffineClosure.positive t8488 l8488
def l8489 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t8490 := AffineClosure.positive t8489 l8489
def l8490 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t8491 := AffineClosure.positive t8490 l8490
def t8492 := AffineClosure.negative t8490 l8490
def t8493 := AffineClosure.negative t8489 l8489
def t8494 := AffineClosure.negative t8488 l8488
def l8494 : Linear 13 := ![1,1,1,1,-1,-1,-1,-1,-1,-1,1,1,-1]
def t8495 := AffineClosure.positive t8494 l8494
def t8496 := AffineClosure.negative t8494 l8494
def l8496 : Linear 13 := ![1,-1,-1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t8497 := AffineClosure.positive t8496 l8496
def t8498 := AffineClosure.negative t8496 l8496
def l8498 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t8499 := AffineClosure.positive t8498 l8498
def l8499 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t8500 := AffineClosure.positive t8499 l8499
def t8501 := AffineClosure.negative t8499 l8499
def t8502 := AffineClosure.negative t8498 l8498
def t8503 := AffineClosure.negative t8479 l8479
def l8503 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t8504 := AffineClosure.positive t8503 l8503
def l8504 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t8505 := AffineClosure.positive t8504 l8504
def t8506 := AffineClosure.negative t8504 l8504
def l8506 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t8507 := AffineClosure.positive t8506 l8506
def l8507 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t8508 := AffineClosure.positive t8507 l8507
def l8508 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t8509 := AffineClosure.positive t8508 l8508
def l8509 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8510 := AffineClosure.positive t8509 l8509
def t8511 := AffineClosure.negative t8509 l8509
def t8512 := AffineClosure.negative t8508 l8508
def t8513 := AffineClosure.negative t8507 l8507
def l8513 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t8514 := AffineClosure.positive t8513 l8513
def l8514 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8515 := AffineClosure.positive t8514 l8514
def l8515 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t8516 := AffineClosure.positive t8515 l8515
def t8517 := AffineClosure.negative t8515 l8515
def t8518 := AffineClosure.negative t8514 l8514
def l8518 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t8519 := AffineClosure.positive t8518 l8518
def t8520 := AffineClosure.negative t8518 l8518
def t8521 := AffineClosure.negative t8513 l8513
def t8522 := AffineClosure.negative t8506 l8506
def l8522 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t8523 := AffineClosure.positive t8522 l8522
def l8523 : Linear 13 := ![-1,1,1,-1,-1,1,1,1,-1,1,-1,-1,-1]
def t8524 := AffineClosure.positive t8523 l8523
def t8525 := AffineClosure.negative t8523 l8523
def t8526 := AffineClosure.negative t8522 l8522
def t8527 := AffineClosure.negative t8503 l8503
def l8527 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,-1]
def t8528 := AffineClosure.positive t8527 l8527
def l8528 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8529 := AffineClosure.positive t8528 l8528
def l8529 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t8530 := AffineClosure.positive t8529 l8529
def l8530 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t8531 := AffineClosure.positive t8530 l8530
def t8532 := AffineClosure.negative t8530 l8530
def t8533 := AffineClosure.negative t8529 l8529
def l8533 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t8534 := AffineClosure.positive t8533 l8533
def l8534 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t8535 := AffineClosure.positive t8534 l8534
def l8535 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t8536 := AffineClosure.positive t8535 l8535
def l8536 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t8537 := AffineClosure.positive t8536 l8536
def l8537 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t8538 := AffineClosure.positive t8537 l8537
def l8538 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t8539 := AffineClosure.positive t8538 l8538
def t8540 := AffineClosure.negative t8538 l8538
def l8540 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t8541 := AffineClosure.positive t8540 l8540
def t8542 := AffineClosure.negative t8540 l8540
def t8543 := AffineClosure.negative t8537 l8537
def t8544 := AffineClosure.negative t8536 l8536
def t8545 := AffineClosure.negative t8535 l8535
def t8546 := AffineClosure.negative t8534 l8534
def t8547 := AffineClosure.negative t8533 l8533
def t8548 := AffineClosure.negative t8528 l8528
def t8549 := AffineClosure.negative t8527 l8527
def l8549 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t8550 := AffineClosure.positive t8549 l8549
def l8550 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t8551 := AffineClosure.positive t8550 l8550
def t8552 := AffineClosure.negative t8550 l8550
def t8553 := AffineClosure.negative t8549 l8549
end W113Vega13.C00

namespace W113Vega13.C00.N8467
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8467
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8467.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x16c36ca78145938,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2d801d2aafc1f86,0x110101001112,[.raw 2 0x35ddf57 10 0x1350131012b06012d02]⟩,⟨2,0xc718d31d599f58,0x11010000211,[.raw 2 0x3d77ff5 10 0x13402012b020c020606]⟩,⟨2,0x3551629d95a48e,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012b020604]⟩,⟨2,0x877bb721630a18,0x1011011200011,[.raw 2 0x1d75ff5 27 0x7d35019633012a04280a1d0a1928151e131412320c01fa15012b02]⟩,⟨2,0x3c51886045c298,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x1b3167938681e3e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x136020904012b02]⟩,⟨2,0x965162158ef892,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201350131012b06]⟩,⟨2,0x12012e9578bf97c,0x1010201110,[.raw 2 0x3f77f57 29 0x12f020f3605310a2e192d1e240c20081d0219021602150412320c2319]⟩,⟨2,0x6d55a014ebc44,0x110101201110,[.raw 2 0x35ddf57 29 0xf3619350a330f31192f192e1e240e20021d0613081128013719012d02]⟩,⟨2,0xc4032ea4e2f52c,0x1110021000011,[.raw 2 0x15fdff5 17 0x13602052f052d0220021f021d04180a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8467.length) := [(0x1d3670de6debf04,3,51),(0x201c56c04c538000,6,29),(0x6c03721043d450a,6,46),(0x2f289a7f759bf78,12,14),(0x1c4bf3bef636978,12,17),(0xe237b313bb98b60,12,25),(0xc6813819b37ca54,12,33),(0x19a4d996fb32617e,12,50),(0x24d942a0cb5d210,13,29),(0x36ca3370d3b7f16,13,43),(0x108d118c624cc,13,45),(0xff963473c2bee0,13,47),(0x3ad483a37cda266,13,53),(0x28719ccb24c8368,13,54),(0x372a946f8410380,14,36),(0x65105a5ca3fd924,14,47),(0x30eeeb9b58ee080,14,54),(0x2f7e6336cd3f272,15,43),(0x6d461607abf56,15,54),(0x2c25f3e6c401a40,16,52),(0x24b235b50431518,17,47),(0x1bd35cb714f4b2,17,49),(0x9d117bbc0626ce,22,43),(0x47f7639346005ec,22,54),(0x26f0a37783f324,23,46),(0x4609f681e39bcc,23,53),(0xa2efb95e9fe214,24,29),(0x6a84b438d32f9b8,24,46),(0x5a8b50f19703ad8,24,47),(0x2cf6cd063b13c68,24,50),(0x244ec3e08dae0c,24,51),(0x4f83b1471207142,24,53),(0xf0b3a71713f0ac,24,54),(0xad0dce4cc7b7b4,25,29),(0x58b414488f3e2f8,25,51),(0xccac9b1ccfb986,26,51),(0x1f90035cb0a2c14,26,54),(0x1aa178234a11c34,29,31),(0x1439930d0cda06,29,38),(0x3b0dfdc14e5acb6,29,43),(0x206d7028f282d48,29,44),(0x4ea4c629c06079a,29,45),(0x229ed95cd74d822,29,47),(0x569d0c21e31a4,29,48),(0xab8ec027baafd48,29,52),(0x3b4e51c1fcf0048,31,36),(0x570d6cfe99e08f8,31,46),(0x573f011440f718e,31,52),(0x7cec5be2cd91170,31,53),(0x5a05e8eb5bbdf6c,32,46),(0x3899a41837dd0fc,32,51),(0x6a2fba9afa5956c,32,53),(0x76145f5e94da14c,33,36),(0x829664c0f45ae00,33,43),(0x30f54e9c5fc37d8,33,46),(0x3218d5d28a35a2,33,50),(0x3e7835e2d91a632,33,51),(0x1ff6a3d354e0042,33,53),(0x1ca41ac9079ceb6,36,38),(0x3fa5239fa23cbc,36,39),(0x1ab7509adb20d8,36,46),(0x6e410c37735e496,36,49),(0x1ead49fe095e9ee,36,50),(0x80c5e37eda7d09,38,54),(0x1a4c679dd9d3d7,39,47),(0x21d0544f137578,39,49),(0x90d2c9edbaa7a5,40,45),(0x8964582b541fc,40,51),(0xbab9547229a6e,40,53),(0x9a0eade118b192c,43,50),(0x36d4ffb2cf04e33,43,51),(0x56e333bd82e3aa0,45,45),(0xf41cd0729848bfb,45,51),(0x8fd524c9d212ed7,45,53),(0x500dc45a1b372c5,47,50),(0x4dd4f18ae6662fd,47,51),(0x244273179739cf0,48,48),(0x1f6c994c6092a0a,49,49),(0x4f640175f652a7d,50,50),(0x37d42ef9bd130be,51,51),(0xcc0edf8baaa6b53,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8467 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8467

namespace W113Vega13.C00.N8468
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8468
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8468.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x6c0d9becf0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x5c9ac89231c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5bfd7954ed4,0x110010000211,[.raw 2 0x35f7ff5 10 0x130020136020c020606]⟩,⟨2,0x2bad4c58f0,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x414f5d59d64,0x110101001112,[.raw 2 0x35ddf57 10 0x1350131012b06012d02]⟩,⟨2,0x148e0ef2194,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201350131012b06]⟩,⟨2,0x24e4ed7478c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x35c6f52ad10,0x1011011200011,[.raw 2 0x1d75ff5 27 0x7d35019633012a04280a1d0a1928151e131412320c01fa15012b02]⟩,⟨2,0xa0ccb5d14,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x85a90796dc,0x10010200110,[.raw 2 0x3df7fd7 22 0x13302012a0228012701261421141a0a133c1201af11]⟩,⟨2,0xee7ecbc480,0x10010201110,[.raw 2 0x3df7f57 29 0x1350133012b061931232d0a250a240220021d06130a120811020d3c15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8468.length) := [(0x240c7b36564,3,29),(0xa41acbf57a0,3,33),(0x4e0de5670160,3,51),(0x83ddd0be618,4,51),(0x34c0403b626e,6,29),(0xbb3d9887348,6,46),(0x151284297650,12,12),(0x3f625492fcc0,12,13),(0x17161a51b570,12,14),(0x1a0dbc350,12,16),(0x15c67cb6a9b0,12,17),(0xed26f57b70,12,33),(0x3a76a4f4a47a,12,47),(0x454035d9972,13,29),(0x12bb5cf3050,13,43),(0x1d9e8243524,13,46),(0x24e9812dc6e,13,47),(0x32f56c0fdf4,13,51),(0x1f21f06d8c2,13,53),(0xb3a4ef53208,13,54),(0x52aef914a,14,47),(0xc25f4d76d80,15,36),(0x17d3b16be58,16,33),(0xcf35634d52c,17,47),(0xd00112de4c,18,48),(0x3cb908af746,19,48),(0xc4e0191a8b0,21,36),(0xc834871b9e8,22,36),(0x2af65a11974,22,48),(0x4cf1a7ac79e,24,29),(0xa53f380608c,24,36),(0xafee1331aa4,24,46),(0x45bcac5d300,24,51),(0x7edcf91a324,24,53),(0x4345e427572,25,29),(0x1975892df24,25,47),(0x12a743cb5f8c,25,51),(0x9a04af586c6,25,53),(0x1becfc5d840,26,36),(0xef7ecb21cc,26,43),(0xc393a1d88f8,26,53),(0x2754bf6462a,29,32),(0x67cb4272ab2,29,33),(0x19593df66ee,29,43),(0xdc84d89d97e,29,45),(0xdd45159bd6a,29,48),(0x1b33977d18c,31,53),(0x5e248c76804,32,46),(0x2d1b8dd3bd2,32,47),(0xa6a7b1c2c2c,32,51),(0xc436aaf52f8,33,36),(0xfb3b8dae6b8,33,46),(0x4ebc1949182,33,47),(0xa1417d39412,33,53),(0x9847f75ab7c,35,45),(0x1a41f552e0e,36,38),(0xdeec074bfe,36,41),(0x37f79f98a3d6,36,50),(0x1ecbad95a5a,36,52),(0x7730d94def,38,47),(0x14dd3edaab3,38,53),(0x11624f2b9ea,39,49),(0x28c3e9daa7c,39,54),(0x3e2e78f5e8,40,51),(0x1a9980b67cb,40,53),(0xd50a3ada84,41,53),(0x222d9710df5b,43,43),(0x403164556b9b,43,45),(0x39858153f26,43,51),(0xf7fddc7c204,44,52),(0x1a19b79d8c36,45,45),(0x304a0c8742,45,46),(0xf78b61a5d09,45,51),(0x12873e5ced60,46,48),(0x27bb673d1397,47,50),(0xf28d5048465,48,48),(0x68e29f921db,48,49),(0x1a06f24fe0d5,48,50),(0x2c11098a7523,48,53),(0xfbf70592231,51,51),(0xddab206a6e0,52,53)]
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
theorem conclusion : AffineWireTree.Solves t8468 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8468

namespace W113Vega13.C00.N8470
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8470
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8470.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1feb35d808bbed3e6,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0xe58bbd8f0b78adda,0x11010000211,[.raw 2 0x3d77ff5 10 0x13402012b020c020606]⟩,⟨2,0x3002f029561beb494,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012b020604]⟩,⟨2,0xef1fa2bcd1a473f0,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,0x24387f48166d7cc20,0x210010001110,[.raw 2 0x3df7f57 26 0x1360219356431642d012a04260a1d0a191e133c12320c01fa15]⟩,⟨2,0xb89ff3a0d310dd2,0x110020001110,[.raw 2 0x35fff57 26 0x1360264314b2d012a0129032632240a1d1e191418321701c815]⟩,⟨2,0xe837b6f1af1da7ca,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x684fa8e7946bb336,0x11011000211,[.raw 2 0x3d75ff5 10 0x134020604012b020c04]⟩,⟨2,0xe86df74ea0f57046,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,0x21fbcc7848eb30fdc,0x10010201110,[.raw 2 0x3df7f57 28 0x13302030419356431642d012a04260a1d0a191e133c12320c01fa15]⟩,⟨2,0x5caaa2f0402c636e,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x7a8ac53b29e18d18,0x110100201110,[.raw 2 0x35dff57 10 0x12e020104012d020604]⟩,⟨2,0x850721fe29b430,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x1ecc3aed029666ea,0x1110100201100,[.raw 2 0x15dff5f 27 0x12e020c04053605350534052f0220021f021d021c0a1902171415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8470.length) := [(0xee41b28a8f358857c,3,32),(0x1f9b2d66af5996e18,3,38),(0x36776ebe20bf88c10,3,40),(0x2334ea662a7df45ec,6,20),(0x239d53ccde5bd7e74,6,39),(0x600cdc16505cf4de,6,40),(0x8b71ccc6d5417a4e8,12,17),(0x152a4cff4f35b3fe9c,12,26),(0xed8e36092c5831138,12,33),(0x95a9b2171be153de,12,38),(0x1c646703553c0b5fe,12,42),(0x2b413f73884045fc,13,25),(0x3c817857e66518ee6,13,51),(0x4f258ad0981c407c0,14,29),(0x29ccfa734c2040bd4,14,36),(0x10a6b452b828f156,14,47),(0x18819cfbca2f74b04,14,54),(0xf26feeddf2c90172,16,54),(0x21822b5fb59049890,17,17),(0x1a09508f2c705b88e,17,47),(0x842baf50481ec16e,17,53),(0x435c61b3c24cd1fb0,18,52),(0x1b20b7615a1322472,20,49),(0xc1a30ed8e03d1526,20,51),(0x4557820475454a366,20,52),(0x1c023b6ff2ece003a,20,53),(0x14b1065a067eefa8,21,29),(0x39a29bb26279498f8,21,36),(0x2277ed460d13c23c4,22,45),(0x5bcfc126d41de77d4,22,52),(0x1e4b8453887f15ef2,22,54),(0x11ca7b50d58bf78c,23,40),(0x294db8a7a9f8afbe4,23,52),(0x197a01302602e8fc,24,25),(0x18bbc0c2080bcf374,24,29),(0x2272bac213ee1bf08,24,49),(0x1fbda3062b4e93da0,24,51),(0x17da2335f40004324,25,25),(0x1e6be68b26997f888,25,29),(0x1a66cbe733bfa93b0,25,32),(0x1a7249eeaeeb3bc72,25,50),(0x3448264e207ddae24,25,51),(0x5295ddee74970bc64,26,51),(0x83e253a94c272bc60,26,54),(0x371fef298a7b5468,28,45),(0x7b3d2ce76a8c277c,29,31),(0x2430e538d47266294,29,32),(0x1f6915159078f27d4,29,33),(0xe810c88d6149a18c,29,47),(0xd23da4d80397cf4e,29,51),(0x59d3837c3be2c43c4,29,52),(0x29bb09858ca8df536,29,53),(0x19cd96616bef45ea4,30,54),(0x37c3bec0084348b8c,31,36),(0x8ca0fd52c504a3d6c,31,50),(0x225040dbbe8b41afe,31,52),(0x676d0f31fd7a86c0,32,32),(0x135f3161391ba73754,32,36),(0x3e3ca7c62bd7cb48,32,43),(0xab7d922951aba8f20,32,51),(0x16e249869a892b404,33,33),(0x982fdaac5b1a47fbc,33,36),(0x1b57df4803d84d30c,33,46),(0x2d3b26651178a29c2,33,51),(0x8aa396e9339683a86,33,54),(0x1685e347a6d5a4f64,36,38),(0x16958fe02cbcd546e,36,39),(0xa9ea97eac04f81e,36,40),(0xe4328937cbcf782e,38,54),(0x19ca4d6f0f315c18,39,47),(0x65a8286fc082807c,39,52),(0x834f80de1be28734,39,53),(0x7960200d4e4ad721,39,54),(0x4691e63cb5513c09,40,52),(0x4345baeff243e5cb,42,54),(0x17c117a854a13fc17,46,53),(0xa751d940a119ab658,47,50),(0x983a0b84c9a791c70,51,54)]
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
theorem conclusion : AffineWireTree.Solves t8470 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8470

namespace W113Vega13.C00.N8473
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8473
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8473.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x23927bf5d9a77ec07125e,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020136020304]⟩,⟨2,0xeeb3bb10ce5981b36d44,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0x164609341d7176684a482,0x1010010200110,[.raw 2 0x1df7fd7 21 0x133020c040535052f052c0221021c021704120f0f]⟩,⟨2,0x6dffb3d82b348e2ba2b8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x15a8ae6f19fed485995ea,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x168da8250a10b5103d346,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,0x1b5f02698cfbc4d4bbee2,0x10010201110,[.raw 2 0x3df7f57 29 0x13302030401af3601af35642d0b2a0429282101b4122811460d05d513]⟩,⟨2,0x170987e33e523cb2e442,0x10010200110,[.raw 2 0x3df7fd7 22 0x13302012a01290128012701261421141a461201af11]⟩,⟨2,0x4cc5bb3c6760e650e0ac,0x110101201110,[.raw 2 0x35ddf57 12 0x1370136012e020108012d02]⟩,⟨2,0xede6c0081c8e1b5092fa,0x110100201110,[.raw 2 0x35dff57 12 0x12e02010401370136012d06]⟩,⟨2,0x18a259d970f71be43ac68,0x111021000011,[.raw 2 0x357dff5 25 0x12c0205380537052d052b14240220021906180a0c0a031415]⟩,⟨2,0x63b29343784d699bfd90,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x10de56fc3c35b3bf1c030,0x1010201110,[.raw 2 0x3f77f57 33 0x12f020196381935323302290228012732243220141d0a1946120a0d320c01961b]⟩,⟨2,0x3eb7437abf25b3e69ae60,0x1010020000111,[.raw 2 0x1dfffd5 29 0x1380264374b354b2f0428012732241e1d0a191418141714120a0d7d19]⟩,⟨2,0xb485e201cc7ea93e12b0,0x1011011200011,[.raw 2 0x1d75ff5 27 0x643832361933192c0128042732230a1d141c1e1964037d17012b02]⟩,⟨2,0x79f6b3bd56892de37be8,0x1100100110200,[.raw 2 0x17df5ff 14 0x135020c04013701360134020308]⟩,⟨2,0x16e6dd7ede1c867050c8a,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x370b4bda376f5c43010,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x13ee87fc40243db60347e,0x110101210001,[.raw 2 0x35dddfd 23 0x5380533052d052c0a240420021d04120a11012f020c04]⟩,⟨2,0x256f7d2173c47cd7fa5e,0x1110101210001,[.raw 2 0x15dddfd 33 0x196381935323302290228012732243220141d0a1946120a0d320c01961b012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8473.length) := [(0x2155041ffb144664b01e,3,38),(0x1113e9d3c21c36475afee,3,41),(0x9132da3d7fff4e9b9d40,13,13),(0xc945dbd70424ddc70830,13,17),(0x18dc568da1a36c821f808,13,18),(0x5177601fffed5aa67a80,13,29),(0xfd83804bd4f49d7fd244,14,29),(0x6e894374f180682d94464,15,43),(0x3cad37d249dc102af178,16,17),(0x53089f9b94338d9ef41c,16,24),(0x15354200da7d191ea45a8,16,33),(0x6e894374f180682d94464,16,56),(0x1592f16f6581bb2117d14,17,19),(0x7cab64953869fa790a70,17,39),(0x67589c884444c74015f34,17,53),(0x2234bdd73d859b1d9a9e0,18,18),(0x56632d0d7d0129fd6e2,18,39),(0x52a751a7e61c979d22cc,18,40),(0x171335671ef396941ba54,20,24),(0x21fc818faf09201e46e44,20,47),(0x3df8fe9c58ab6ebb050dc,20,51),(0x71139d6b300e2749323c,20,56),(0x255a9d4d14b98761471a0,21,29),(0x3b71810ef35f6f4d0c174,21,36),(0x1aeba660f56b71a45356e,21,55),(0x1b2002c2fa2d6f7ede13c,22,24),(0x14d0f582267e2581eedec,22,36),(0xb22ddb4059ecff9974cc6,22,55),(0x111e50a7eafaac4aa013c,23,23),(0x51c709178c9c0bba72f4,23,39),(0x4223f096264f84da5ae8,23,40),(0x25342d666235149aedb24,25,25),(0xf5ba39f6af4337fb288,25,29),(0x4bab5c886414ec587a028,26,56),(0x202390d3f5edad5b85b80,27,29),(0x66ddeeac818083eb48f84,28,36),(0x3ea3d1915d6a7178ac23c,28,51),(0x156dbf3a02fbbb507dc4,28,55),(0x40e84f3a1a41b58a5947c,29,30),(0x1e55c700e07593df9fe34,29,31),(0x1da1e4e1d2b62cdd16044,29,33),(0x7f5e9ee09110d5679260,29,38),(0x320f8811e42078d753b2,29,41),(0x71037382039c4968aac60,30,56),(0x4baa5cf9f84086e2d7c,31,39),(0x14ffce6ca771f6911b08,32,32),(0x103df37302ddba5c802cc,32,36),(0x5a779adfc3928400d43a,32,40),(0x3ac79fc99d88918ea4b08,32,51),(0x990c1f9898e89ae29d93e,33,55),(0x250f9d3887d4974cd3c9e,36,38),(0x962dd91f2e52bdf77e3e,36,42),(0x2e947ecd34b4d9f6cd28,38,46),(0xacb643a3fefdd07dd66b,38,47),(0x8bead8efce81a5b150eb,38,55),(0x7350b343a06e5d645f3d,38,56),(0xa525caee3b862f6eeea0,39,47),(0x1bc0277128eacf39d157,39,49),(0x20c5ab3fc754fc2ac8f5,39,52),(0xc54578dbb6325d06b21f,39,53),(0xe5d34f0a76c99f236b5b,39,55),(0x9b5b0a8c1e69207a2ee5,39,56),(0x4efaf2b17ec74b3f4f7,40,40),(0x21b5b141a733632f8ba6,40,44),(0x788bf9e7b7e3ef5ba2db,40,46),(0xa30eed0c31e48081b90a,40,52),(0x6a651ce69ba2525477c1,40,54),(0x9c2671b675c55ee87b71,40,55),(0xb9895cdeef520e33c272,41,47),(0x127118f9969c6956b1e1c,41,56),(0x5ea518327cc154879ef8,42,55),(0x1b98e265345cd70347ba,42,56)]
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
theorem conclusion : AffineWireTree.Solves t8473 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8473

namespace W113Vega13.C00.N8474
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8474
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8474.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2347b9e,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0x1d508b3,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020136020304]⟩,⟨2,0x51d770d,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,0x101100ff,0x210010000111,[.raw 2 0x3df7fd5 8 0x130020138020c04]⟩,⟨2,0xece95,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,0x2d8c4f9,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3656796,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4ee844c,0x10010201110,[.raw 2 0x3df7f57 29 0x13302030401af3601af35642d0b2a0429282101b4122811460d05d513]⟩,⟨2,0x21958da,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x8c8ff3e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x87c26fd,0x10010200110,[.raw 2 0x3df7fd7 22 0x13302012a01290128012701261421141a461201af11]⟩,⟨2,0x3c8cf1f,0x110100201110,[.raw 2 0x35dff57 12 0x12e02010401370136012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8474.length) := [(0x23d0a,0,0),(0x478b8,0,1),(0x4744b,0,2),(0x477bf,0,3),(0x47b09,0,4),(0x47aa0,0,5),(0x47b57,0,6),(0x479f2,0,7),(0x475d1,0,8),(0x475ea,0,9),(0x479f3,0,10),(0x4791f,0,11),(0x47916,0,12),(0x23c4a,1,1),(0x476e1,1,2),(0x4779b,1,3),(0x47817,1,4),(0x47798,1,5),(0x47c6f,1,6),(0x47bb0,1,7),(0x479f7,1,8),(0x479c2,1,9),(0x47aeb,1,10),(0x47577,1,11),(0x478a9,1,12),(0x23d3b,2,2),(0x4796a,2,3),(0x47704,2,4),(0x47b4f,2,5),(0x47a35,2,6),(0x478a0,2,7),(0x47a42,2,8),(0x47a86,2,9),(0x47741,2,10),(0x4792b,2,11),(0x478d8,2,12),(0x23beb,3,3),(0x4770c,3,4),(0x479bd,3,5),(0x479d0,3,6),(0x478f7,3,7),(0x47998,3,8),(0x4799b,3,9),(0x477c4,3,10),(0x47a1a,3,11),(0x478f7,3,12),(0x74a5757,3,24),(0x12e37a13,3,32),(0x56425fa,3,38),(0x33e72a3,3,40),(0xc24f4dcf,3,45),(0x1673705e,3,52),(0x330a2711,3,55),(0x23b5c,4,4),(0x47639,4,5),(0x47b94,4,6),(0x47c63,4,7),(0x47ab3,4,8),(0x47af8,4,9),(0x47ad6,4,10),(0x4756e,4,11),(0x47924,4,12),(0x23bd3,5,5),(0x47636,5,6),(0x479b7,5,7),(0x47a80,5,8),(0x47a50,5,9),(0x477c8,5,10),(0x47994,5,11),(0x478d3,5,12),(0x23ad4,6,6),(0x476ec,6,7),(0x47839,6,8),(0x4781e,6,9),(0x47a22,6,10),(0x47886,6,11),(0x478d9,6,12),(0x3c2412d0,6,29),(0x23afe,7,7),(0x475f2,7,8),(0x475bc,7,9),(0x477a4,7,10),(0x47bbc,7,11),(0x478e1,7,12),(0x23c37,8,8),(0x4788a,8,9),(0x477a6,8,10),(0x47a27,8,11),(0x478e2,8,12),(0x23c25,9,9),(0x47787,9,10),(0x47a0c,9,11),(0x478d5,9,12),(0x23dd5,10,10),(0x4783a,10,11),(0x478b5,10,12),(0x17a4742a5,10,36),(0x23c95,11,11),(0x478ce,11,12),(0x23c6f,12,12),(0x39d1439,12,16),(0x244445,12,17),(0x16e2243c,12,20),(0x3435b166,12,33),(0xa50a795c,12,50),(0x6c8a0939,12,53),(0x10820c81,13,36),(0x3613549d,13,50),(0x281677d0,13,52),(0x8737d97,13,55),(0x390d4ea,15,51),(0x159e108,15,55),(0xc8ca366,16,55),(0xbc2ac05,20,51),(0x635af39,20,55),(0x1b10c89,22,55),(0x55e68d,24,29),(0x17e663a4,24,49),(0x81d7ac2,24,50),(0x220163ba,24,51),(0x263faf1,25,46),(0x8589196,27,51),(0x4c6745,29,32),(0x10f0ae94,29,33),(0x157c7f3e,29,45),(0xdbd9fd6,29,50),(0xea8b2e,29,51),(0xfeb6bab,29,52),(0x144cb030,29,53),(0x1b500e0f,29,55),(0x3c10843,32,36),(0x1fca4b2,32,47),(0x38fc8867,33,36),(0xdb907d,33,39),(0x1ecd3c94,33,46),(0x1ce47914,33,47),(0xc4acc4e,33,51),(0x26462ee4,33,55),(0x10e2de1e,34,55),(0xa2a9a37,35,46),(0x4e62a2,36,38),(0x2c580cb,36,40),(0x2c914284,36,45),(0x5e14d467,36,48),(0xa370fe62,36,50),(0x586cbe5e,36,52),(0x2556933e,36,53),(0x1ad405be,36,54),(0x5093b98,40,52),(0x46c1041,46,47),(0xc193622,46,48),(0x99a8870,46,49),(0xc23b2b,46,53),(0x105832a6,47,49),(0x7aa2f23a,47,50),(0x3da30bd,47,51),(0x27ae49a5,47,52),(0x78a5eb2,48,51),(0x4a5e2014,50,55),(0x2f23bf2a,51,51),(0x36212690,51,52),(0xd276f86,51,53),(0x2fec9803,51,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xc84b2,![12,12,-13,2,40,10,-21,-4,-33,-33,18,2,0]),(19818,![14,-7,-33,8,10,-9,23,35,0,0,27,-40,0]),(0x17a848,![24,4,-34,0,11,0,11,40,-17,-17,-10,-10,0]),(0x46606,![19,34,5,25,40,-13,-36,-23,-16,-16,13,-2,0]),(0xd4b04,![40,-1,17,0,-28,-40,-22,23,22,22,16,-19,0]),(0x19bdc,![40,-24,-17,0,-14,16,-21,11,-26,-26,4,37,0]),(0x4d089,![30,14,-34,0,27,-21,15,17,-10,-10,40,-36,0])]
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
theorem conclusion : AffineWireTree.Solves t8474 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8474

namespace W113Vega13.C00.N8476
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8476
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8476.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4589927a483ec,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020136020304]⟩,⟨2,0x3be666ca7640,0x110010001112,[.raw 2 0x35f7f57 8 0x130020304013602]⟩,⟨2,0x6fbe55984b48,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3cedee01bf594,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1d5e1224fc588,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0x31b93e9151508,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x92934b9ba728,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020131020304]⟩,⟨2,0x2026f20b800b8,0x1010201110,[.raw 2 0x3f77f57 37 0x12f0201c83801af37193501af2e0329022803902401fa234620141d4612640d640c03901b]⟩,⟨2,0x2fdc12a9d84ec,0x1001010201110,[.raw 2 0x1f77f57 25 0x12f020c040538052e0a2d052c14240a230420041d02120f13]⟩,⟨2,0x1edf52bf43c,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0xfe20e36415c4,0x10010201110,[.raw 2 0x3df7f57 29 0x13302030401af3601af35642d0b2a0429282101b4122811460d05d513]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8476.length) := [(0x274393c5f64910,3,15),(0xfcccc96f89370,3,24),(0x3567e62d55de70,3,36),(0x1cc29bda03278,3,40),(0x104fd2864c3c,3,45),(0x146251a1b03f74,3,51),(0x472f67e7d27920,3,56),(0x58d295d6cb27c,4,51),(0x115e03ca694b9a0,12,12),(0xf505d476e2040,12,13),(0x1942fac9764920,12,24),(0x2a83e7224d9790,12,43),(0x819a426b002214,12,47),(0x6c36c39afd970,12,48),(0x2133add4e0e94,12,51),(0x6035281bdf5e84,12,53),(0x296a7e1e50163c,12,56),(0x6025b41659240,13,29),(0x160cefcb8df80,13,50),(0x59af5bdb72318,13,51),(0x6e46b676c51c0,13,55),(0xa74eaf46f85d4,13,56),(0x1850e68012dac,16,56),(0xeb3ab8159f602,17,36),(0x96e30def911a,20,36),(0x14effd68c4ad0,24,25),(0x21caabc3bba84a,24,36),(0x15294d2c01d9e0,24,44),(0x118288c6bd730,24,45),(0x15ceb16e8e608,24,47),(0x150d7fb960bd2c,24,51),(0x6285ff37ce58,24,55),(0x5dca9971354ac,25,51),(0x165ed1e54ed8c,25,55),(0x238c3e0543a286,29,36),(0x7ca3e5d52ad8,29,38),(0x2fbb6eef1004,29,39),(0x9810403c4bb84,29,44),(0x13a7abcef9bc8c,29,47),(0x671fa761ec290,29,48),(0x18f8a44a3d20c,29,53),(0x17480f9b777cc,29,56),(0x81a4b83700cb0,32,35),(0x10e8e10debfb94,32,36),(0x1f05a3ea2bf90,32,44),(0x7ce3aa836ebc0,32,46),(0x15f801df13648,32,51),(0x482891d19143c,33,36),(0x58933a4deb604,33,48),(0x4c22f27daa88c,35,53),(0x24a7d27a2564df,36,46),(0x17700e6420fecd,36,47),(0x2a0aac8a5c5f56,36,52),(0x1218b16eab76b1,36,54),(0x1134d857fca35d,36,55),(0x40d12cfc4955ee,36,56),(0xdfc2c4a2f3fc,39,47),(0x1cf44b2b13ba,39,48),(0x948afa7c5c8a,39,52),(0xf1ceb83979e2,39,56),(0xb57e8577204,40,40),(0xae450f4446f4,40,55),(0xc113e0fd0880,40,56),(0x123c4c032b1158,43,51),(0x7348143521c1e,44,46),(0x11959fdaba5b50,44,56),(0xbf010b8191eea,45,51),(0x5fff31854c9f8,45,55),(0x3e0f91e66fd54,46,46),(0x92b8b666f2554,46,48),(0x14bfa64da88a14,46,53),(0xda13aa4971778,46,56),(0xb845025e4ccf8,47,47),(0x18844e06d7319c,47,48),(0x839da0cf15ea,47,50),(0x88b47091dd470,48,48),(0x2ca33abe7583c,48,50),(0x1ad33e5a9c811a,48,56),(0x2c66252dd815a,51,51),(0x19dcbb2a71298e,51,56),(0x201c9a03f7682,53,53)]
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
theorem conclusion : AffineWireTree.Solves t8476 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8476

namespace W113Vega13.C00.N8477
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8477
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8477.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4ece4,0x210010000111,[.raw 2 0x3df7fd5 10 0x130020138020c020606]⟩,⟨2,43169,0x110010000112,[.raw 2 0x35f7fd7 8 0x130020136020304]⟩,⟨2,35601,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2e017,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1ae4e,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,9536,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,2947,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020131020304]⟩,⟨2,26908,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,0x1beaa,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x21dfa,0x1010010200110,[.raw 2 0x1df7fd7 21 0x133020c040535052f052c0221021c021704120f0f]⟩,⟨2,7362,0x10010200110,[.raw 2 0x3df7fd7 22 0x13302012a01290128012701261421141a461201af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8477.length) := [(927,0,0),(2105,0,1),(1718,0,2),(2117,0,3),(2684,0,4),(2953,0,5),(2720,0,6),(1607,0,7),(2021,0,8),(1718,0,9),(2204,0,10),(2139,0,11),(2110,0,12),(802,1,1),(1665,1,2),(2143,1,3),(2227,1,4),(2860,1,5),(2207,1,6),(2194,1,7),(2614,1,8),(2243,1,9),(1841,1,10),(1556,1,11),(2213,1,12),(1664,2,2),(0x116d79,2,3),(1141,2,4),(1977,2,5),(2171,2,6),(1789,2,7),(2977,2,8),(2890,2,9),(1566,2,10),(2197,2,11),(1670,2,12),(1093,3,3),(2156,3,4),(2199,3,5),(2142,3,6),(2155,3,7),(2198,3,8),(2165,3,9),(2167,3,10),(2162,3,11),(2178,3,12),(18928,3,21),(0x41f8f,3,23),(0x7f9e1,3,25),(0xc846c,3,26),(0x1006fb,3,33),(0x21c12,3,38),(0x22bd66,3,45),(0xf1975,3,48),(0x19593e,3,50),(0x2b3ad,3,52),(1422,4,4),(2418,4,5),(1792,4,6),(2480,4,7),(1642,4,8),(1981,4,9),(2680,4,10),(1691,4,11),(2317,4,12),(529,5,5),(1390,5,6),(3014,5,7),(1412,5,8),(2005,5,9),(2887,5,10),(2412,5,11),(2727,5,12),(852,6,6),(2694,6,7),(2455,6,8),(2194,6,9),(2316,6,10),(2275,6,11),(0x37ec57,6,12),(0x1bfbcf,6,29),(0x56661,6,56),(1008,7,7),(2266,7,8),(1593,7,9),(1811,7,10),(2032,7,11),(2739,7,12),(954,8,8),(2687,8,9),(2009,8,10),(2619,8,11),(2175,8,12),(657,9,9),(2226,9,10),(2944,9,11),(2300,9,12),(1020,10,10),(1817,10,11),(1754,10,12),(855,11,11),(1201,11,12),(0x751158,12,12),(0x23abea,12,17),(0x480da,12,25),(0x29b4ac,12,36),(0x3cb512,12,47),(0x1857e8,12,56),(2438,13,29),(0x4a51d,13,36),(0xccf19,13,50),(21738,13,51),(0xa0bf2,13,52),(0x2a5d6,14,36),(0xabdc5,14,51),(32632,15,36),(45727,15,51),(0x29fb8,20,51),(0x34355,21,36),(0x194e9,21,51),(91700,22,36),(0x1db79,24,29),(3397,24,39),(0x3b9f4,24,44),(99936,24,46),(0x5a4df,24,49),(0x1197e1,24,51),(0x2ac67,24,55),(10,25,39),(12164,25,56),(0x18fce,26,51),(36812,29,32),(0x21cb0,29,33),(0x2ed5f,29,45),(0x4c6aa,29,48),(0x237a2,29,53),(0x1e9d9,30,51),(0x3c47b,31,51),(0xff8ba,32,36),(27864,32,47),(0xe4291,33,36),(49091,33,39),(97138,33,44),(0x4fecd,33,51),(0x4f4b9,33,56),(0x4f9fd,35,36),(0x1195b5,36,45),(0xed7a3,36,48),(0x3cbdc4,36,50),(5237,38,47),(4808,38,52),(45989,39,52),(0x3e970,46,47),(0x21a8a,47,55),(45619,48,52),(0x98d2d,51,51),(0x81318,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1433,![9,5,-34,0,40,21,-5,-10,-24,-24,17,-2,1]),(699,![25,19,5,0,1,-40,-23,18,-10,-10,16,17,-2]),(902,![14,2,-28,0,-7,-6,6,40,3,3,-4,-14,0]),(207,![1,3,24,0,-25,-40,14,16,0,0,20,29,0]),(60624,![4,0,-3,0,0,-2,2,4,1,-4,2,-1,0]),(1597,![8,11,3,0,-11,-19,8,21,-23,40,-5,-9,-2]),(93,![0,7,33,0,-18,-40,7,-12,8,-8,29,35,-6]),(45693,![2,-2,-1,0,-3,-1,-2,4,3,3,-1,-3,-2]),(152,![20,-24,-12,0,-32,-12,-19,40,31,31,-10,-33,-15]),(957,![40,32,-17,0,16,-32,-1,23,-16,-17,14,-5,2]),(1960,![4,-4,12,0,-11,-19,11,-8,3,2,11,22,-40])]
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
theorem conclusion : AffineWireTree.Solves t8477 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8477

namespace W113Vega13.C00.N8478
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8478
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8478.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x52719,0x210010000111,[.raw 2 0x3df7fd5 8 0x130020134020904]⟩,⟨2,0x22ae9,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,42675,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,8623,0x110100201110,[.raw 2 0x35dff57 10 0x12e020104012d020604]⟩,⟨2,90362,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,10960,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0x234b2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1d131,0x1010201110,[.raw 2 0x3f77f57 12 0x12f0201340131012d020a08]⟩,⟨2,99925,0x1010010200110,[.raw 2 0x1df7fd7 29 0x133020c0405310a2f052d0a2c0a2b02210220021d021c041708121e17]⟩,⟨2,39,0x1110101210001,[.raw 2 0x15dddfd 12 0x1340131012d020a08012f02]⟩,⟨2,4020,0x101101211001,[.raw 2 0x375dd7d 29 0x5310a2f052d0a2c0a2b02210220021d021c041708121e170133020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8478.length) := [(2937,0,0),(6149,0,1),(6595,0,2),(6073,0,3),(5916,0,4),(6323,0,5),(6023,0,6),(6206,0,7),(6109,0,8),(6032,0,9),(6187,0,10),(6096,0,11),(6468,0,12),(2936,1,1),(6275,1,2),(5903,1,3),(6047,1,4),(6575,1,5),(5828,1,6),(6412,1,7),(6344,1,8),(5749,1,9),(6106,1,10),(5907,1,11),(6218,1,12),(2773,2,2),(39706,2,3),(6438,2,4),(5895,2,5),(6587,2,6),(6270,2,7),(6311,2,8),(6708,2,9),(6029,2,10),(6148,2,11),(6176,2,12),(0x14c9b2,2,52),(0x2c9f79,3,3),(6293,3,4),(6299,3,5),(0x69eb7b,3,6),(6034,3,7),(5928,3,8),(5961,3,9),(6089,3,10),(6488,3,11),(0x18f91e,3,12),(0x16e17f,3,24),(0x129820,3,33),(0x151991,3,36),(0x3874a9,3,45),(0x39673d,3,48),(0xcae32,3,50),(3031,4,4),(6424,4,5),(6003,4,6),(6017,4,7),(6161,4,8),(5968,4,9),(6167,4,10),(6208,4,11),(6227,4,12),(2883,5,5),(6551,5,6),(5903,5,7),(6205,5,8),(6636,5,9),(6173,5,10),(6320,5,11),(5885,5,12),(2859,6,6),(6374,6,7),(6030,6,8),(5509,6,9),(6232,6,10),(6115,6,11),(6256,6,12),(0x196eff,6,29),(14030,6,39),(0xda056,6,46),(0x1c67a,6,52),(3046,7,7),(6356,7,8),(6671,7,9),(6044,7,10),(5999,7,11),(6520,7,12),(0xd92f7,7,51),(2854,8,8),(5919,8,9),(6415,8,10),(6316,8,11),(6020,8,12),(2667,9,9),(6188,9,10),(5971,9,11),(6407,9,12),(3155,10,10),(6259,10,11),(5906,10,12),(3179,11,11),(6013,11,12),(3397,12,12),(0x9451e,12,24),(0x23c15a,12,47),(16466,13,29),(89631,13,36),(0x122053,13,50),(0x32965,14,36),(0x4f449,15,36),(76947,23,29),(14691,23,44),(94783,23,51),(26903,23,52),(33862,24,25),(0x3562d,24,29),(70101,24,44),(27965,24,47),(0x76771,24,49),(0x3976f,24,50),(0xb7a75,24,51),(7981,25,40),(0x5b33e,25,51),(13092,26,51),(94316,27,51),(0x2a3da,29,33),(0x2de84,29,45),(0xb8d62,29,48),(43294,31,44),(0x37ea0,31,50),(0x53c75,31,51),(0x447bc,32,36),(0x3dcb5,32,46),(0xbddc7,33,36),(23278,33,39),(0x3f814,33,44),(0xa8fe6,33,51),(0xa53fd,33,52),(0x141d5c,35,36),(39704,36,38),(0x5a305,36,45),(0x138e46,36,48),(0x4b21e8,36,50),(0x4f1be,36,52),(35974,38,50),(27653,38,51),(2154,40,45),(0xca5c4,44,50),(87618,45,46),(0xb6577,45,52),(15259,46,46),(33215,47,48),(0x10f2b8,47,50),(0xb4997,47,51),(0xa8bd4,48,50),(0xa8d38,48,51),(0x768b6,50,51),(0x33909,50,52),(0x5b48c,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(67910,![3,-3,-2,1,0,-1,1,4,-1,-1,3,-1,-2]),(28103,![1,-2,-2,0,3,3,-3,-4,-1,0,4,-2,3]),(1286,![33,-5,-31,5,24,-10,-6,40,-18,-20,3,2,-20]),(64118,![1,-1,2,1,-4,-3,1,2,2,-1,1,3,-1]),(1735,![11,-29,-16,5,1,13,-4,-2,40,2,-13,-14,0]),(2082,![12,3,5,-5,-9,-10,0,24,-5,12,-13,-18,40]),(482,![1,7,-3,-40,-6,0,-2,5,8,4,6,-10,-13]),(1109,![11,20,-24,7,11,-27,29,-13,11,40,-3,5,-7])]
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
theorem conclusion : AffineWireTree.Solves t8478 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8478

namespace W113Vega13.C00.N8483
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8483
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8483.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x10ae3ba157518efa114310,0x110101001112,[.raw 2 0x35ddf57 29 0x1e340a331431052f052e14240421041f021d0217061402123c19012d02]⟩,⟨2,0x107d9c24dadaf334fb2080,0x1201001010011,[.raw 2 0x1f7ddf5 22 0x137026430192f642e0428012632241e1e1e1801c811]⟩,⟨2,0x8004b5a740488562e8b50,0x110101201110,[.raw 2 0x35ddf57 27 0x5360a350f34052f142e0420081e041d0619041404132d17012d02]⟩,⟨2,0x113aaea6c2e58d81e3f320,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020135012d012c06]⟩,⟨2,0x4467b821f85f507a842d0,0x10110101120,[.raw 2 0x3dd775f 10 0x12f0224020a06013702]⟩,⟨2,0x7c9b1904b40a22525df80,0x1211011000011,[.raw 2 0x1d75ff5 10 0x135012d012c06012b02]⟩,⟨2,0x603905746ced42c3c4540,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,0x71a34e610181b6001d9e0,0x1001010201110,[.raw 2 0x1f77f57 25 0x135012f012d060a34052e0f2d052514240420041d02190f11]⟩,⟨2,0x5abf2bb8b30236319d0b0,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020136020904]⟩,⟨2,0x36c0be04156760eee9db0,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x159a1e5cd7d2c512e8c40,0x1101001010021,[.raw 2 0x177ddfd 10 0x13702012f0224020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8483.length) := [(0x1d5b6da29f70afbe05a440,3,24),(0x8b4ed3d0342d50bb68ce0,3,40),(0x6052de45100fc57a97eb0,10,40),(0x67d964e7724cad4c5780,13,40),(0x3f71c8b143cb849e39eb0,13,46),(0x1020a778360f275571ef00,13,50),(0xb0d0bec9f2de8648901a0,13,52),(0x126ef342aee45f5e9f1a20,14,29),(0x8fee79d9532493e6b73e,14,50),(0x9899cb3131338cdc04040,14,53),(0x5e1f328eea5bddb1e0b50,15,46),(0x208c065cabb3399d03e130,15,52),(0x60c55804cdd4c7953750,16,48),(0x1399d31052cbcbf18b530,16,50),(0x1f250802285cc6ec058d0,19,54),(0x218261c655994568a31700,20,48),(0x1f08a1a9251a72880a6b2e,20,50),(0x173d90da1b42c825f1210,20,52),(0x183c72c0fe647a3562b6b0,20,54),(0x238275a5f75c79d5a6360,21,29),(0xab0c8fe9f4ed5cba33970,21,47),(0x701d3db1554926eba4ce0,22,24),(0xfbf642db72c4b6558b8e0,22,36),(0x113780fd351f052202cc80,22,48),(0x8262271a3aec69fd483a0,23,29),(0x55cd4845bdd848f9bcd20,23,32),(0x23457b1d40dc178aa1800,24,40),(0xfeb3363ebd65cac9f9bd0,24,52),(0x2629ffe73c71f5f8e95ba0,24,53),(0x53bfa910253140e6e4d00,25,32),(0x455a0b937adf0d94723a0,25,46),(0x14eb1c3d0f2c457ab2440,25,50),(0x79e2a167193deb2528100,25,54),(0x147726c8939966e0c0960,26,50),(0x28b0583894d5df87317a0,27,29),(0x48bd857b6a915799cfa3c0,27,36),(0x4da79d68d4b0056c4b540,27,47),(0xd19a626c27d6bb9bffec0,28,36),(0xb874aa1dfc1aa47bcd6a0,29,29),(0x183cb9b09978c7f7c65d0,29,38),(0x17c30baaccc359823b270,29,39),(0x2260ff169e74e5b0e5f370,29,44),(0x150218d4c70c588900f6e0,29,52),(0x3f296091e592d6121be7a0,29,54),(0x4c7d3713325e55e938ca0,30,46),(0xc3039e1a347ccb3128500,30,52),(0x210c4fb37fbceb9b260400,31,36),(0xf8f888a31f60a3c642858,31,50),(0x326b1befe189ce16957c90,31,52),(0x23f5783c54274de46b500,32,32),(0x9824db8a8690c8efe90,32,40),(0xa6b60f687a967bbda80b0,32,46),(0x12c324ce013dab558e2350,32,47),(0x4246812f1905ef48ca5370,33,46),(0xc1e5fdcd716c863d5d420,36,38),(0x4b2efbb4d54f1141bd820,36,40),(0x318ef720af61650ce35d0,36,42),(0x483c34746ae05e15290cc0,36,48),(0x85e9ec3b5f3b99460f0,38,39),(0x53f8af4edc4c8de0340,38,40),(0x2788904fcc7347191d1e8,38,44),(0xbf6b83d6a726bd914ba8,38,46),(0x8ee29caf957ea834c068,38,47),(0x47802229c6be94c041c38,39,47),(0x24fe9f6c6c4949dbfe1e1,39,50),(0x2052568a1fb35d32b5670,39,54),(0x791ad5280c7b7e6ada0,40,48),(0x1ef868cfbf428239082e8,41,54),(0x252b69649ad4e0e93ee60,42,47),(0x46e2add7b7b0f4ec9ab868,43,46),(0x3875c71ba231dee5f52750,44,44),(0x1c0b44fac4cf6e8b4f18f8,45,45),(0x33f83e0ff857f267509550,46,54),(0x1d01d60b435e2ea46f1610,47,54),(0x11b95c31b38825f0be5109,50,50),(0x340cffacf7ee8b5670a5d4,50,51),(0x7357227e63900ded0578c8,50,55),(0x2b18ae1f163610235efc0,51,53),(0x33b953ac5970286fdd0628,53,53),(0x232e2482834b51763faa50,53,55),(0x481531d2cb3454fe9dc1a0,55,55)]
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
theorem conclusion : AffineWireTree.Solves t8483 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8483

namespace W113Vega13.C00.N8484
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8484
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8484.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2b7a0,0x1200100111100,[.raw 2 0x1fdf55f 10 0x135012d012b06012c02]⟩,⟨2,0x2a92a,0x110101001112,[.raw 2 0x35ddf57 29 0x1e340a331431052f052e14240421041f021d0217061402123c19012d02]⟩,⟨2,0x22850,0x1211011000011,[.raw 2 0x1d75ff5 10 0x135012d012c06012b02]⟩,⟨2,0x2b371,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,1234,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,0x2bbd7,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x1cff0,0x1001010201110,[.raw 2 0x1f77f57 25 0x135012f012d060a34052e0f2d052514240420041d02190f11]⟩,⟨2,28004,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020136020904]⟩,⟨2,1976,0x1110101210001,[.raw 2 0x15dddfd 25 0xa3605350a340f2e142d05251424041d0219040d0f15012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8484.length) := [(1145,0,0),(4049,0,1),(2968,0,2),(1240,0,3),(2374,0,4),(3142,0,5),(3132,0,6),(1532,0,7),(2821,0,8),(2857,0,9),(1541,0,10),(2674,0,11),(1559,0,12),(603,1,1),(2065,1,2),(3889,1,3),(3211,1,4),(2149,1,5),(2523,1,6),(2973,1,7),(2310,1,8),(2066,1,9),(3732,1,10),(3031,1,11),(3662,1,12),(1443,2,2),(3154,2,3),(2749,2,4),(2752,2,5),(2178,2,6),(2908,2,7),(2441,2,8),(2347,2,9),(2989,2,10),(2562,2,11),(3764,2,12),(566,3,3),(1445,3,4),(3196,3,5),(3294,3,6),(2464,3,7),(3273,3,8),(3677,3,9),(1813,3,10),(2306,3,11),(1392,3,12),(0x264b0,3,32),(0x121bdc,3,48),(0x51605,3,52),(0xb9086,3,55),(950,4,4),(3061,4,5),(3340,4,6),(1991,4,7),(3003,4,8),(3117,4,9),(2063,4,10),(2622,4,11),(1737,4,12),(1333,5,5),(2210,5,6),(2748,5,7),(2365,5,8),(2193,5,9),(2919,5,10),(2716,5,11),(3576,5,12),(1385,6,6),(2666,6,7),(2573,6,8),(2359,6,9),(2969,6,10),(3134,6,11),(2279,6,12),(1740,7,7),(3035,7,8),(3431,7,9),(2671,7,10),(2138,7,11),(2484,7,12),(1318,8,8),(2570,8,9),(3058,8,10),(2787,8,11),(2763,8,12),(1271,9,9),(3364,9,10),(2745,9,11),(3049,9,12),(1037,10,10),(2395,10,11),(1704,10,12),(1449,11,11),(1881,11,12),(1517,12,12),(0xae95d,12,24),(0x7bc42,12,54),(0x1a4417,12,55),(0x6f0e1,13,52),(97924,13,55),(0x1b463,16,55),(0xa45e4,17,53),(22979,22,53),(51646,24,25),(8219,24,29),(0xdcf7d,24,44),(0x23f58,24,47),(42743,24,53),(0x1f17b,26,53),(44092,27,46),(0x240c0,27,53),(0x6416b,29,36),(33166,29,38),(5224,29,39),(0x3e443,29,47),(0x8ef74,29,48),(0xdfbea,29,49),(0x5a403,29,51),(0x2cfd5,29,54),(0xaa83b,29,55),(0x1e9e9,31,46),(0x27fe4,32,47),(40098,32,50),(0x2ad32,33,53),(0x36366,36,38),(0x513e47,36,48),(0x12de2c,36,50),(0x1f7819,36,52),(0x6808b4,36,54),(54405,38,46),(1043,38,50),(50260,39,50),(18744,39,52),(6062,40,52),(3440,40,55),(0x13978c,43,46),(0x7c69f,43,50),(0xd56b6,44,48),(87307,44,51),(0x240f4,44,52),(0x3893b,44,55),(0x59474,45,54),(0x213ce,46,46),(0x7bd60,46,47),(0x243745,46,48),(46239,46,49),(0x130d37,46,51),(0x6e2e4,46,52),(0x289f3,46,53),(0x26e52a,46,54),(0x18f48c,46,55),(0x204cf4,47,48),(0x481bc,47,50),(0x84ca4,47,53),(0x1f999b,47,54),(0x2255f9,48,50),(0x8464b,48,51),(0xc76a7,48,53),(0x1ea07,48,55),(0x86375,50,53),(0xf0556,50,54),(0x791f7,51,53),(0x233f6,51,55),(64229,52,53),(0x4bb84,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3309,![2,-2,-1,4,3,-2,-2,1,-1,-2,2,1,2]),(638,![24,-24,-11,40,31,-15,-16,12,-12,-20,21,9,25]),(799,![24,8,21,-19,7,22,-15,-40,-16,-28,-24,0,29]),(1263,![25,3,-21,-2,16,-11,25,-29,1,-10,-2,26,-40]),(87335,![1,0,-1,0,-4,-1,3,2,4,1,-1,-2,-4]),(18148,![2,-4,-1,2,-1,-1,1,1,0,0,3,1,2]),(614,![25,-40,-14,15,-9,-7,8,8,0,-2,25,5,16]),(437,![29,9,-4,-26,-2,-20,-12,1,-1,-23,1,40,-23])]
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
theorem conclusion : AffineWireTree.Solves t8484 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8484

namespace W113Vega13.C00.N8485
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8485.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4b865,0x110101001112,[.raw 2 0x35ddf57 29 0x1e340a331431052f052e14240421041f021d0217061402123c19012d02]⟩,⟨2,11667,0x1200100111100,[.raw 2 0x1fdf55f 10 0x135012d012b06012c02]⟩,⟨2,0x3c8c7,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b020135012d012c06]⟩,⟨2,0x2e948,0x1211011000011,[.raw 2 0x1d75ff5 10 0x135012d012c06012b02]⟩,⟨2,26568,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x1be77,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,70064,0x1001010201110,[.raw 2 0x1f77f57 25 0x135012f012d060a34052e0f2d052514240420041d02190f11]⟩,⟨2,6821,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,22437,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8485.length) := [(4363,0,0),(9400,0,1),(9123,0,2),(8199,0,3),(8529,0,4),(8736,0,5),(8659,0,6),(8376,0,7),(8651,0,8),(8664,0,9),(8450,0,10),(8793,0,11),(8514,0,12),(3639,1,1),(7225,1,2),(9541,1,3),(9215,1,4),(8674,1,5),(9157,1,6),(9402,1,7),(9087,1,8),(9142,1,9),(9504,1,10),(9011,1,11),(8976,1,12),(3872,2,2),(9420,2,3),(9306,2,4),(9024,2,5),(9015,2,6),(8981,2,7),(9085,2,8),(9114,2,9),(9397,2,10),(8882,2,11),(9049,2,12),(3893,3,3),(8180,3,4),(9106,3,5),(8711,3,6),(8371,3,7),(8771,3,8),(8728,3,9),(7791,3,10),(8850,3,11),(8699,3,12),(0x2986f,3,38),(0x3c99d,3,51),(0x23c643,3,52),(4074,4,4),(8766,4,5),(8918,4,6),(8574,4,7),(8784,4,8),(8764,4,9),(8176,4,10),(8749,4,11),(8570,4,12),(4212,5,5),(8725,5,6),(8846,5,7),(8683,5,8),(8689,5,9),(9053,5,10),(8536,5,11),(8650,5,12),(4244,6,6),(8595,6,7),(8526,6,8),(8536,6,9),(0x2ead78,6,10),(8617,6,11),(8733,6,12),(0x149e98,6,29),(0x52a37,6,46),(0x1df8e9,6,53),(4378,7,7),(8579,7,8),(8602,7,9),(8360,7,10),(8825,7,11),(8848,7,12),(0x1578ff,7,50),(4297,8,8),(8582,8,9),(8750,8,10),(8589,8,11),(8713,8,12),(4300,9,9),(8733,9,10),(8568,9,11),(8722,9,12),(3879,10,10),(8739,10,11),(8604,10,12),(0x3cc7f,10,45),(0x230ab,10,51),(0x2a02d,10,52),(4297,11,11),(8675,11,12),(4367,12,12),(0x9e0cc,12,48),(26112,13,50),(0x53726,13,54),(12058,14,50),(0x6d207,14,53),(0x34634,20,48),(47887,24,29),(71564,24,36),(22683,24,39),(0x15f20a,24,46),(0x2429f,24,52),(0x1263ca,24,53),(0x5cab6,24,54),(0x4c535,25,32),(0x1e0ef,25,47),(0x37a3a,25,48),(0x271df,25,50),(0x55118,27,36),(0x6cf35,29,36),(38797,29,38),(0x2ed05,29,46),(0x42aad,29,47),(0x31c2c,29,48),(0x94a8c,29,49),(0x2a40c,29,51),(0x399e0,29,52),(0x25e36,31,36),(0xe77b1,32,36),(0xdf38b,32,46),(0x5300b,32,47),(0x513e3,32,54),(0xa765e,33,36),(0x239a6,36,38),(17197,36,40),(0x32084c,36,46),(0xf696b,36,48),(0x1ebdba,36,50),(0xf3d76,36,51),(0x16a7ec,36,52),(23542,38,46),(40241,38,54),(4498,39,50),(165,40,40),(52459,43,47),(0x16f798,43,52),(0xcd92e,44,50),(49199,45,53),(0x28710,45,54),(0x1dedc,46,47),(0xca577,46,48),(0xba334,46,49),(0x238dbf,46,52),(0x308d5,47,47),(0x5eee5,47,48),(0xc7446,47,49),(0xdd285,47,50),(0x1c009,47,53),(0xe8967,48,50),(0x1e76f,48,53),(0x1e198,48,54),(0x1513ea,49,53),(0x7c3fd,50,51),(0xced52,50,53),(0x79c52,50,54),(0x4244b,51,53),(0xae581,51,54),(0x17fae5,52,53),(0x1a2df2,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(814,![9,-33,3,4,-40,-18,36,25,23,23,-14,-6,-14]),(767,![15,-23,-13,40,21,-19,-3,13,-4,-4,38,-9,0]),(686,![9,-20,40,0,4,8,-6,-38,9,9,9,-20,-14])]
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
theorem conclusion : AffineWireTree.Solves t8485 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8485

namespace W113Vega13.C00.N8487
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8487
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8487.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x28d98,0x200100111100,[.raw 2 0x3fdf55f 25 0x12b021436053405330f320a2d0127021d0412060d0a0c2815]⟩,⟨2,42172,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1fce7,0x110101001112,[.raw 2 0x35ddf57 29 0x1e340a331431052f052e14240421041f021d0217061402123c19012d02]⟩,⟨2,47606,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x33e11,0x1211011000011,[.raw 2 0x1d75ff5 25 0x1436053405330f320a2d0127021d0412060d0a0c2815012b02]⟩,⟨2,3939,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x2acee,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,0x31149,0x1001010201110,[.raw 2 0x1f77f57 37 0x12f020c0432367d3401af3101e12e02de2d0329072802de24018c205a1d5a19640c048d19]⟩,⟨2,16706,0x110121010001,[.raw 2 0x35dddfd 23 0xf3605330532052d0a240420021d04180a11012f020c04]⟩,⟨2,3105,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8487.length) := [(11157,0,0),(21927,0,1),(22855,0,2),(22357,0,3),(21545,0,4),(22165,0,5),(22271,0,6),(22241,0,7),(22838,0,8),(22477,0,9),(22060,0,10),(22957,0,11),(22495,0,12),(11543,1,1),(22748,1,2),(22704,1,3),(22472,1,4),(22610,1,5),(22591,1,6),(22261,1,7),(22451,1,8),(22133,1,9),(22688,1,10),(22187,1,11),(22489,1,12),(11710,2,2),(22987,2,3),(22131,2,4),(22056,2,5),(22152,2,6),(21385,2,7),(22732,2,8),(21430,2,9),(23196,2,10),(22771,2,11),(22385,2,12),(11489,3,3),(21638,3,4),(21619,3,5),(22576,3,6),(22152,3,7),(23046,3,8),(22348,3,9),(22332,3,10),(22843,3,11),(22370,3,12),(68173,3,24),(0x7aa62,3,32),(0x32d8a1,3,54),(10818,4,4),(22529,4,5),(22770,4,6),(22877,4,7),(22618,4,8),(23367,4,9),(21357,4,10),(22676,4,11),(22415,4,12),(11456,5,5),(22410,5,6),(22513,5,7),(22057,5,8),(22673,5,9),(22052,5,10),(22375,5,11),(22367,5,12),(11208,6,6),(22714,6,7),(22252,6,8),(22505,6,9),(22350,6,10),(22210,6,11),(22427,6,12),(0x11eab3,6,29),(3909,6,39),(0x7b4c4,6,46),(11681,7,7),(22127,7,8),(23207,7,9),(21841,7,10),(21957,7,11),(22360,7,12),(11244,8,8),(21951,8,9),(22925,8,10),(22360,8,11),(22418,8,12),(11417,9,9),(22335,9,10),(21787,9,11),(22389,9,12),(11043,10,10),(23200,10,11),(22406,10,12),(0x5cb84,10,45),(0x23f0ef,10,51),(0x20e173,10,54),(11148,11,11),(22414,11,12),(11169,12,12),(0x24052,12,23),(0x12d5f6,12,24),(0xb6ecf,12,26),(0x19264,12,38),(4439,12,40),(0x8e82d,12,48),(0x7b1e12,12,50),(0xf1559,12,51),(0xf312e,12,52),(0x53fcb,12,53),(0x717a5,13,54),(85448,14,29),(89981,14,36),(0x32f72,14,46),(97573,15,54),(0x1b4f8,17,20),(0x672b1,20,24),(8603,20,32),(55621,20,51),(0x7709a,20,54),(0x39abd,24,29),(0x8d047,24,46),(0x2b147,24,50),(95406,24,52),(0xd8c46,24,54),(5192,25,38),(0x4bb25,25,46),(43683,26,54),(44104,27,29),(0x293d8,27,54),(0x42e50,28,54),(31173,29,38),(57563,29,47),(0x81fa7,29,49),(0xc0040,29,50),(92085,29,52),(98275,29,53),(0x1480ec,32,36),(0x133bf6,32,46),(0x98d58,32,47),(0x8c4b6,32,50),(20157,32,52),(18969,33,46),(903,33,54),(0x1ce2a,36,38),(56237,36,39),(0x10df82,36,43),(0x19aa7c,36,46),(0x83adf,36,48),(0x25f3db,36,49),(0x3c8694,36,50),(0xeec1b,36,52),(42995,39,50),(62344,39,52),(0xe0390,43,52),(0xa0bd8,46,50),(42339,46,51),(0x37389,46,52),(0xbee79,46,53),(0x36ef5c,47,50),(0xaba31,48,50),(0x744cf,48,52),(0xa92a1,50,50),(0x21ee2e,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(26356,![1,-4,0,1,-2,0,3,1,2,2,2,-2,0]),(450,![12,-40,-3,10,-21,-5,32,9,16,16,20,-19,0]),(1617,![25,-11,-11,9,40,12,-10,-1,-19,-19,29,-21,0]),(34415,![1,-1,-2,4,0,-4,-3,2,1,1,0,2,0]),(14309,![2,-4,-1,1,0,-2,0,1,1,1,0,0,0]),(1403,![25,-40,-6,10,-5,-16,-2,8,6,6,3,2,0]),(24,![25,-23,3,-40,20,40,-28,-29,-28,-27,19,4,0]),(2034,![8,8,40,21,-22,-17,-7,-34,19,-28,19,19,0])]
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
theorem conclusion : AffineWireTree.Solves t8487 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8487

namespace W113Vega13.C00.N8491
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8491
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8491.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xbaca2bd06fd746c5b796a,0x1201001010011,[.raw 2 0x1f7ddf5 22 0x139026430192f642e0428012632241e1e1e1801c811]⟩,⟨2,0x42dc76ba948882ce8ba10,0x1101001010021,[.raw 2 0x177ddfd 10 0x13902012f0224020a06]⟩,⟨2,0x1d7568ada3acfb57c6ea2,0x1001010110002,[.raw 2 0x1f775ff 21 0x12d0205360f3405310a24041f021d021402121911]⟩,⟨2,0xaedbc4c8b6c897ff718c,0x210110101100,[.raw 2 0x3dd775f 22 0x6430192f642e0428012632241e1e1e1801c811013902]⟩,⟨2,0x40f6bcd1749ab9655b1c8,0x1001010201110,[.raw 2 0x1f77f57 29 0x12f020c040f380a350a310530142e052d05250a240620041d0a191e17]⟩,⟨2,0x279e4d7c80f16de29a9be,0x1010102110,[.raw 2 0x3f777d7 6 0x12f02013802]⟩,⟨2,0xb36c43d41424c636b51fe,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x27c76a3db81f4d4acf822,0x112011000011,[.raw 2 0x35f5ff5 6 0x12c02013602]⟩,⟨2,0x35dd64f78669a1b01a854,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1891e5daa82fe3ed32e24,0x10110201110,[.raw 2 0x3dd7f57 23 0x12f0224020a060239013701350134012e012d0125020f]⟩,⟨2,0x1d3946e5adba9c4347de0,0x110101000112,[.raw 2 0x35ddfd7 10 0x131020138012f012d06]⟩,⟨2,0x20ae6167b6d992ad6b75c,0x110101201110,[.raw 2 0x35ddf57 30 0x4b377334192f642e02271020241e281d1e1910141013141001ff19012d02]⟩,⟨2,0xaa199e41ed0ba418b8386,0x110101001112,[.raw 2 0x35ddf57 21 0x5360f3405310a24041f021d021402121911012d02]⟩,⟨2,0x32f433ff7fe5e768e59c4,0x1001010111002,[.raw 2 0x1f7757f 10 0x138012f012d06013102]⟩,⟨2,0x28e801290c32ee2a5ff72,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,0x443e4f9b2df72c9813f9a,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0xb114805f256a93928ede,0x1101001210001,[.raw 2 0x177ddfd 23 0x239013701350134012e012d0125020f012f0224020a06]⟩,⟨2,0x245b782157483888e267a,0x110011000211,[.raw 2 0x35f5ff5 8 0x130020604013602]⟩,⟨2,0x2abd28130302deaae1c60,0x110001001112,[.raw 2 0x35fdf57 29 0x134021935053314324b2d012a6424121d121808170214081208107819]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8491.length) := [(0x3a8f33e33ffc9948f1de8,3,38),(0x3161fed88a9adf73ffc52,10,40),(0x732f7cbba959eb380d0,13,40),(0x98cd73e0543fa08aa19ea,13,56),(0xe84311b0e36a6d1684d2c,14,29),(0x7c9565efbcdb8719704c2,14,50),(0x87104f9ca17e63def4bf6,15,46),(0x352b953510548035dda46,15,56),(0x526c0c589df001b2c2b4,16,46),(0xbcd1bcb05674de25841aa,16,48),(0x28e658bd3776a610859ec,16,50),(0xa4337ac6f017d05d76ddc,16,52),(0x79fa8e6bbafd99b9cb82,19,50),(0x13fb8c5234b590846956a8,19,55),(0x73628a6dcf2c9c8bdd634,20,24),(0x15b8300b91ae05b871e2b8,20,50),(0x7fa9b3d3d2a3e75d1da8,20,52),(0xfcd233f9b4fd7e5086b86,20,55),(0x10a5941b65fe1572b362c,22,24),(0x340070d8bdc9c7cb1226c,22,36),(0x97e5f9e9c7b252e3a6d62,22,48),(0x19a54615dd6a7f0b53f10,22,50),(0x2f8aeae3d4a208fbf2a2c,23,29),(0xbc0052759dc0ffc6b21c,23,32),(0x5c54b0ca2b34a7705c67c,23,47),(0xab19bd786b318159ce366,24,52),(0x19675c05748dcf33520134,24,56),(0xad0ae8cfbdd677900e1ac,25,53),(0x359b33ed84d39da7f4e86,26,52),(0x462ad096995ac0e543a18,27,29),(0x2aca0891f78257449c91b4,27,36),(0x67801544323a6cc9cd9cc,28,36),(0xdb631485a51b7ee734f8,28,55),(0x5e1a26ff57e958d14a538,29,29),(0x6c6ee34950502d2a92e4,29,38),(0xcef9528e50fdd9151942,29,39),(0x1c21a79b629b803d6095dc,29,44),(0x23540f26bd704d0a7e5f72,29,55),(0x3dbd316f6b4e46d5c722e,30,46),(0x2111b21f9b5e246c17bf4,30,52),(0x24e87ec223476a8b14ba0,30,53),(0x1e2f5599697108e7d659dc,31,36),(0xce358f501f9bfcf854f8,31,46),(0x7a7e8aeec7750ec7c948e,31,50),(0x2339234b7201587ff975ca,31,52),(0x54f373124da60d3c28360,32,36),(0xfa2e6355faa4626c7df0,32,39),(0x223979fc0ad6734bb18854,32,53),(0x474e20e0a463a5669525e,32,55),(0x34dcb3dd31cc6b9f401cde,33,46),(0xe404694a7af83081dd66e,33,52),(0xa17f5ac15d3b03b5ba642,36,38),(0x3b1bebc4aa010cbfa2818,36,42),(0x12e3078d2f26114bdf57,38,39),(0x17a8295d906dd32247c4f,38,44),(0x9ec1267e9ff8f085186a,38,47),(0x2da2698a959b601185c85,38,52),(0x1aa371fea4627bc322ba9,39,47),(0x157cd78dd798165131b81,39,50),(0x104474ca973621e77ce6,39,52),(0x46a07e6d853917638ce4,40,48),(0x2b7baab29593503f5fb38,40,53),(0x3890ecfb258dd1ed1008,40,56),(0xbc2744dda8449628f841,41,52),(0xaba58485c7dba9c02e7c,41,53),(0x22655acc5b7bb77018d6e,42,47),(0x2893f398975cb474993e18,43,46),(0x26aca5723fbc73f2bb6be5,46,55),(0x45cc1d7df09c1723935f2,50,50),(0x4675943cd7f8e687ef8eec,50,57),(0x15bc91b8c062cb77ae3044,54,57),(0x282ef371e2711218e2f727,56,56),(0x24d2f59028300b351cbbe4,57,57)]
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
theorem conclusion : AffineWireTree.Solves t8491 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8491

namespace W113Vega13.C00.N8492
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8492
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8492.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x71b1df1,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x380f630,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩,⟨2,0x79d0637,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3d8cd73,0x1010102110,[.raw 2 0x3f777d7 6 0x12f02013802]⟩,⟨2,0x5a387f6,0x1110101012001,[.raw 2 0x15dddfd 6 0x13802012f02]⟩,⟨2,0x75b8c12,0x110101001112,[.raw 2 0x35ddf57 21 0x5360f3405310a24041f021d021402121911012d02]⟩,⟨2,0x6a686c9,0x1001010201110,[.raw 2 0x1f77f57 29 0x12f020c040f380a350a310530142e052d05250a240620041d0a191e17]⟩,⟨2,0x36fc9f5,0x110101000112,[.raw 2 0x35ddfd7 10 0x131020138012f012d06]⟩,⟨2,0x7be027e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1ab15c4,0x110010000211,[.raw 2 0x35f7ff5 33 0x1300202f73701af364b35323401963332327d2f04270626461d0a19281503f419]⟩,⟨2,0x50a652c,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8492.length) := [(34736,0,0),(70416,0,1),(69176,0,2),(69841,0,3),(70266,0,4),(69548,0,5),(69940,0,6),(69047,0,7),(70377,0,8),(70325,0,9),(69261,0,10),(70143,0,11),(68338,0,12),(35184,1,1),(70878,1,2),(69377,1,3),(69264,1,4),(69806,1,5),(68640,1,6),(70691,1,7),(68767,1,8),(68741,1,9),(69585,1,10),(68893,1,11),(71546,1,12),(35369,2,2),(69829,2,3),(69168,2,4),(70004,2,5),(69534,2,6),(69909,2,7),(69628,2,8),(69724,2,9),(68939,2,10),(69203,2,11),(70427,2,12),(35737,3,3),(69865,3,4),(69547,3,5),(68325,3,6),(71026,3,7),(68901,3,8),(68935,3,9),(69926,3,10),(70424,3,11),(71534,3,12),(0xa78396,3,38),(0x2f8c5430,3,48),(0x901e477d,3,55),(0x29e774c9,3,57),(35274,4,4),(69920,4,5),(69684,4,6),(69369,4,7),(69539,4,8),(69587,4,9),(69609,4,10),(69917,4,11),(69355,4,12),(35158,5,5),(70140,5,6),(69163,5,7),(69758,5,8),(69758,5,9),(69037,5,10),(69409,5,11),(69767,5,12),(36098,6,6),(68079,6,7),(70277,6,8),(70273,6,9),(70137,6,10),(69417,6,11),(68982,6,12),(35621,7,7),(69881,7,8),(69825,7,9),(69888,7,10),(70266,7,11),(69882,7,12),(34807,8,8),(69652,8,9),(70720,8,10),(69398,8,11),(69887,8,12),(34807,9,9),(70716,9,10),(69396,9,11),(69831,9,12),(35342,10,10),(70432,10,11),(68127,10,12),(0x176139b4,10,51),(35305,11,11),(70323,11,12),(35381,12,12),(0x2e8706ef,12,24),(0xb2f320cc,12,48),(0x8428c1f1,12,55),(0x17e4f24,13,47),(0xb21e529,13,51),(0x92de0e3,13,53),(0xb699b7e,14,52),(0xae72362,16,57),(0x945ef80,18,57),(0x4ad576a,24,25),(0x2a45a3e,24,36),(0x163dd79,24,39),(0x19231d31,24,46),(0x8cfe644,25,57),(0x8410d2df,29,36),(0x15b0f26,29,38),(0x1a7a315,29,39),(0x4c57f59,29,43),(0xe89f129,29,47),(0x232b4c59,29,48),(0x63b00af,29,49),(0xfb7fd0f,29,51),(0x1fb4e51d,29,52),(0x2093ee6c,29,53),(0x1d017489,29,55),(0x5ae1f7b,29,57),(0xf27f14,32,47),(0xd00e164,36,38),(0x126e2878e,36,48),(0x74f0bfb1,36,50),(0x599583f0,36,51),(0xca09a37d,36,52),(0x44bd90aa,36,53),(0x1ad4422b0,36,55),(0x3c465da,36,56),(0x5ce8058e,36,57),(0x1bc9d51,38,46),(0x12f2ad7,38,47),(0x3186e5f,38,52),(0x21f5045,39,50),(0x164e65f,39,52),(0x1a5c6fd,40,55),(0x2a62e871,43,46),(0x21da486d,43,56),(0x2611efcd,44,57),(0xecdb5d3,45,48),(0x557bbd4,45,55),(0xc8523ae,45,57),(0x4a9f69d,46,46),(0x46626f82,46,48),(0x133c33b0,46,51),(0x4eba6032,46,52),(0x54d86b77,46,55),(0xa246504,46,56),(0x3a676930,46,57),(0x7e66cea6,47,48),(0x671f3c6,47,50),(0x7dc42d13,47,55),(0xaacfb97,47,57),(0xc84346d,48,50),(0x26b0276f,48,52),(0x2a5d9a7e,50,52),(0x11ac887f,51,52),(0x41613be,51,56),(0x3e6c9dc3,52,56),(0x3617f442,53,56),(0x15452e4d,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xe28a3,![9,4,-10,-10,16,1,-10,-4,3,3,-2,-4,-40]),(0x34876,![0,9,-12,37,9,-7,-40,23,-14,-14,-11,32,22]),(0xa3212,![26,-30,11,-14,-1,8,2,5,-24,-24,16,-14,40]),(0xbc352,![7,-40,-30,14,18,-7,13,-4,6,6,24,20,-16]),(0x161afd,![7,-18,-8,-28,6,14,40,-36,3,3,-6,1,-9]),(0x157ea2,![11,-1,19,18,22,24,-8,-20,-27,-27,-40,-17,38]),(0x1291f7,![22,-40,-21,-4,4,-5,8,28,-10,-10,19,-1,27]),(76344,![9,18,24,32,-32,-36,39,-25,-16,-16,23,40,26])]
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
theorem conclusion : AffineWireTree.Solves t8492 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8492

namespace W113Vega13.C00.N8493
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8493
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8493.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x234fd,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,82959,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2af29,0x1001010200110,[.raw 2 0x1f77fd7 29 0x138020c04053705350534282e0228142414231021041d0e190a033717]⟩,⟨2,1475,0x2010100110,[.raw 2 0x3ff77d7 8 0x138020133020a04]⟩,⟨2,0x187bc,0x110101001112,[.raw 2 0x35ddf57 21 0x5360f3405310a24041f021d021402121911012d02]⟩,⟨2,0x1b6d1,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,0x2d2d1,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x195df,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,92139,0x1112101011001,[.raw 2 0x15ddd7d 8 0x133020a04013802]⟩,⟨2,1312,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8493.length) := [(1602,0,0),(1230,0,1),(3069,0,2),(3500,0,3),(3665,0,4),(4682,0,5),(2851,0,6),(3902,0,7),(2619,0,8),(2850,0,9),(4824,0,10),(4462,0,11),(3227,0,12),(2578,1,1),(4437,1,2),(4130,1,3),(2141,1,4),(3190,1,5),(4231,1,6),(2214,1,7),(5393,1,8),(5390,1,9),(2552,1,10),(2962,1,11),(2521,1,12),(1985,2,2),(3459,2,3),(3140,2,4),(2817,2,5),(4432,2,6),(2447,2,7),(4224,2,8),(4219,2,9),(2335,2,10),(2949,2,11),(4349,2,12),(0x74521,3,3),(3375,3,4),(3578,3,5),(3483,3,6),(3654,3,7),(3199,3,8),(3094,3,9),(3180,3,10),(3204,3,11),(0x6c4cda,3,12),(0x19728,3,24),(0x2d3e0,3,38),(0xd5534,3,51),(1948,4,4),(3673,4,5),(3228,4,6),(4215,4,7),(2889,4,8),(3036,4,9),(4127,4,10),(3797,4,11),(3689,4,12),(1388,5,5),(3499,5,6),(3900,5,7),(2987,5,8),(2902,5,9),(3712,5,10),(3672,5,11),(5010,5,12),(2201,6,6),(2065,6,7),(3749,6,8),(3698,6,9),(1901,6,10),(2805,6,11),(4134,6,12),(1685,7,7),(3292,7,8),(3227,7,9),(4494,7,10),(4258,7,11),(1332,7,12),(2059,8,8),(4048,8,9),(2358,8,10),(2438,8,11),(2880,8,12),(1991,9,9),(2287,9,10),(2361,9,11),(2811,9,12),(2333,10,10),(3842,10,11),(2335,10,12),(653,10,40),(0x18ec1e,10,51),(0xee50a,10,53),(1676,11,11),(3253,11,12),(0x3821f,12,12),(0x1b3ab1,12,24),(75400,12,48),(0x101b34,12,50),(99051,12,52),(0x19034d,12,55),(3143,13,39),(0x6ee13,13,50),(0x44f99,15,52),(91905,16,52),(22631,19,52),(637,20,38),(0x1b92d,20,48),(55306,22,52),(0x8f1fb,24,46),(0x2fb03,25,55),(0xf5b5d,29,36),(46257,29,38),(6852,29,39),(0x1cca6,29,46),(0x65d51,29,51),(0xa9ee2,29,52),(0x46c02,29,53),(97972,29,55),(0x39ba2,29,56),(0x8c079,32,36),(365,32,39),(0x331ca,32,46),(0x135bf8,33,36),(0x503df,33,52),(0x2f895,36,38),(0xca323,36,45),(0x30c5c3,36,46),(0xbe9d7,36,48),(0x1a5156,36,49),(0x262fa1,36,50),(0x527e7,36,51),(0x9d5fb,36,53),(0x1d9f82,36,54),(0x10ce67,36,55),(273,38,39),(68968,38,46),(34021,39,48),(30098,39,50),(1659,39,55),(1485,40,53),(77628,43,50),(0x6247d,43,52),(75087,44,50),(0x1b74e,44,55),(0x505ab,46,46),(0x2fb76,46,48),(0x7c9a0,46,50),(0x31d40,46,51),(0x1f91a2,46,52),(0x881a4,46,55),(0xfb2fe,47,55),(79074,48,50),(0x1158b1,50,52),(0xe278d,50,56),(0x42fe6,51,52),(0x5e529,52,54),(0x8938c,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(11811,![2,-4,0,-1,-2,1,4,0,1,1,1,-3,-1]),(31005,![3,-4,-3,1,2,1,-4,3,-2,-2,4,2,0]),(196,![32,-38,-26,15,17,8,-38,27,-25,-25,40,16,-2]),(65955,![0,2,2,0,1,0,-3,-2,-2,-2,-4,2,3]),(1172,![18,-40,-15,-4,8,14,15,-6,-19,-19,3,18,17]),(582,![16,7,-3,24,-4,-12,-12,40,-12,-12,11,-15,27]),(756,![2,24,12,16,15,-1,-40,1,-12,-12,-5,-9,10]),(489,![11,-28,-19,40,9,-9,-8,-6,8,8,19,20,25]),(685,![7,-13,21,-10,4,15,16,-37,-12,-12,-18,-6,40]),(521,![17,31,-13,-17,-3,-38,15,21,6,6,-3,1,40])]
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
theorem conclusion : AffineWireTree.Solves t8493 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8493

namespace W113Vega13.C00.N8495
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8495
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8495.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x63ccb6d9e5e908a1c7bf52,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x36500d9a99791fb65d57c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x36c3fe3229dbb1d6edcc64,0x110101001112,[.raw 2 0x35ddf57 25 0x193805360a34193101270a240821021f021d0a173c15012d02]⟩,⟨2,0xb6fca92fe3e0c20fe8fa8,0x110100201110,[.raw 2 0x35dff57 10 0x12e020104012d020604]⟩,⟨2,0x141dc8268874ee9e75aed6,0x110011000211,[.raw 2 0x35f5ff5 8 0x130020604013602]⟩,⟨2,0x12bef18a98d1bd5517ac6c,0x112011000011,[.raw 2 0x35f5ff5 6 0x12c02013602]⟩,⟨2,0x157a477fdb5a84b6eb871a,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020136020604]⟩,⟨2,0x2cde1a2b1cef360354ea26,0x1001010101120,[.raw 2 0x1f7775f 19 0x12f020c04053814240220041d0219020d0f0d]⟩,⟨2,0xd45f746f87e57df5c6b1c,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,0x26951c455f4aae2948a46,0x1001100111200,[.raw 2 0x1f5f57f 8 0x136020130020604]⟩,⟨2,0x1f87dd60abe72e870f97bc,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x23a9c1af8b132cce96438,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012b020604]⟩,⟨2,0xdedbba29e33ecb59db48,0x1011011000211,[.raw 2 0x1d75ff5 8 0x132020604012b02]⟩,⟨2,0x14745afac41ec94ac206c6,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0xed6d1a467852d0b95f396,0x110001001112,[.raw 2 0x35fdf57 33 0x1340201e138323706a02d0d2a072906d22401961d01f0186e171414141208b317]⟩,⟨2,0x13084cd19f01a19819d34,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩,⟨2,0x243dcdd546f25b54994f88,0x110101010021,[.raw 2 0x35dddfd 19 0x53814240220041d0219020d0f0d012f020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8495.length) := [(0x18d22c72babd9810d6d4fe,3,40),(0x22a181c606139f6be42778,10,31),(0x15fb0907639e0061aeb3aa,10,38),(0x22a4f0d385dfdd6ab5f5c,12,17),(0xb98e23caa7b450970c754,12,42),(0x3d745441b54c51ca3ace,13,40),(0x78ee70207a97fcf1aebd22,13,51),(0x54c7f33602ce2fd364d948,14,29),(0xba53a8f8956da07fc4f4a,14,39),(0x1a6e8036466914795e5b56,14,50),(0x9777c18fc754f3a0da6f86,14,56),(0x115a29ab77312118e67716,15,50),(0x91a34063e6e39a70717380,15,56),(0x5228af503d46e2f6f4164,16,32),(0x168f76d0f363f2c54fd6b4,16,50),(0x316d1213f2dc3a8e888298,16,54),(0x77f22ad296ac60eb5f0e,17,39),(0x1fccb0c3f63cf387d44630,18,32),(0x4af4d101ee5516fd251416,18,56),(0x238c508c49e6177d4df444,19,32),(0xb492992c3e5e95c2d8ffc,20,32),(0xc3007fe80e6c2b02dff6,20,38),(0x39bd09dacb3c40f764116a,20,48),(0x2903a68b147ce6b366470,21,24),(0x104599d2ff5d8af6861a28,21,25),(0x39d36245021200291ea0ea,21,47),(0x346d386077fdc6dc94fb8,22,32),(0xda1dc97657d639718adde,22,56),(0x3c3cf330d7ad786a1ff25c,24,25),(0x11497e8b4a17e2876626ca,24,39),(0x5b362942be81285a02fa2,24,40),(0x2db9a2b824b369c9beaf94,24,46),(0x360ed6896e2f898c06fdbc,25,25),(0x11f85786412870f657798,25,38),(0x113834d0a2b1fbea43772,25,39),(0x1b5e4a93eb22664eff77aa,25,53),(0xb424de9afb633f578f226,25,54),(0xceb660d85bea494a2707c,26,46),(0x8a5eb2156cccb50eb3a724,26,56),(0xd41e3d1bf73384cceeae68,27,36),(0x716c3c977269919e73b85c,28,36),(0x338d60d48b942b9c5306f0,29,29),(0x5ac7e016a598296d4e834,29,31),(0x83e3b7f7e0d8be6ea8540,29,38),(0x22f8f24cf40b1d1a3751b8,29,44),(0x37f922586c5b33cedc54e,29,51),(0x4ebd9c1582873c98e181dc,31,50),(0x46f0fb8d16d349b64192f4,31,52),(0x44b786e8781b367ea0e5d4,31,56),(0x1f1c2fd122f3a9ea766c4,32,39),(0x89ef8a6db73d397fcdc700,32,46),(0x4df4a9b1f4ea66bf2187fe,32,47),(0x1b06aa6370638d2cf55e6fc,33,36),(0x2930ad201633e7a5215ae,33,39),(0xdd8a14059bf813b1a4990,33,52),(0x45c6c130a74df8bf4a7ada,36,38),(0x7556a3bac857d9c90c10a,36,40),(0x15524df62592f74c5751e6,36,41),(0xf6ca0d7efde62dd9c2a7c,36,42),(0xf88bd8d25a3368b0d2f7,38,40),(0xbfe1c4c7f47f114cdf5b6,38,56),(0x12e0c62b566baade16e0,39,39),(0x20c4487cd7867fe19228e,39,47),(0x11881534e8e47b98452ff3,39,52),(0xb78000d90f79732c3bf35,39,54),(0x3cf6217b6b155ef77a165,40,47),(0x86ac101b4f6eef1ad0ae0,40,50),(0x2282b32d5cc24cc571b7c,40,52),(0x40c463967b9f4059ccb38,40,53),(0x364e814f7ba4c21ecccfd,40,56),(0x274d545c6a85c5bd82b5c,42,56),(0x1053c0f3f307aad5f81bc3d,43,54),(0x12ba26aab678a0c43271f7f,46,47),(0x27b9a7d04171237a22b55b,53,53)]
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
theorem conclusion : AffineWireTree.Solves t8495 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8495

namespace W113Vega13.C00.N8497
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8497
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8497.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x9c6fb26d609e5a4257680,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2c3d710e7cb14a452bce,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x551a3a2d182ca735b28f2,0x110101001112,[.raw 2 0x35ddf57 30 0x19395f3419335f31192f012732241221081f0a171214081201d219012d02]⟩,⟨2,0x2cd67acc2a51303a711b2,0x112011000011,[.raw 2 0x35f5ff5 6 0x12c02013602]⟩,⟨2,0x6e6be1447d80baa3ce98,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x3fd4d8fb2585969698bc8,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x13a15ba235647a06cdfe2,0x110101011002,[.raw 2 0x35ddd7f 14 0x1390206040131012f012d020c08]⟩,⟨2,0x2ebc6914f3fa43aeb5d80,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020136020604]⟩,⟨2,0x2eb0176fc65d2fc04686,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,0x468ba322e935ab8ded86,0x1001210111000,[.raw 2 0x1f7757f 12 0x1390138012f020c08013102]⟩,⟨2,0x520fbd4ae5b3238fc12e,0x1210111000,[.raw 2 0x3f7757f 12 0x1390138012f060131020c04]⟩,⟨2,0x1252d4aadd74f8bda596e,0x110021000111,[.raw 2 0x35fdfd5 14 0x13002060401390138012f020c08]⟩,⟨2,0x4a9bcc66f15471ae83b74,0x1001010102110,[.raw 2 0x1f777d7 10 0x12f020c040139020604]⟩,⟨2,0x241cf3caedd749685ee4a,0x110121010001,[.raw 2 0x35dddfd 14 0x13901380130020608012f020c04]⟩,⟨2,0xa162b137f68ccd1b103c,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x91a4d600af2bed9be4e,0x1020101110,[.raw 2 0x3f7f757 14 0x12f02013901380130020c02060a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8497.length) := [(0xbaa53ffb4a6c2e71f158,12,15),(0x35c07982516e519831f4c,12,17),(0xcbf352997b96a49248ea,12,38),(0x41989ad4771de20bfd248,13,29),(0x3ed6e3f5666675c0b18ae,13,51),(0x2082f201f40280447b014,14,29),(0xc64554972164cbf6ba68,14,39),(0x61ba33176823cf175190e,14,50),(0xda8c4accc658357006138,15,52),(0x2b04e89a258f0ffa4981a,16,48),(0x6bcfa70563fc79406d0e0,16,50),(0x65a3315527c0eaf4736c0,16,54),(0x2ea9d8895964b376a649c,17,29),(0x33bfcbcc7e1826e4f6a5e,17,52),(0x14f35e8accafc131af748,18,32),(0x1b387a321ec20226df738,18,50),(0x8eb1ae64edba56cee58a,19,43),(0xc68c0b7bed1bb20450c,19,48),(0x10eaaf20494604fdf9edc,19,52),(0x4b0bbf46474f05abfd310,20,24),(0x614d88eeab0d88b84a388,20,36),(0x7598ba7ee0050c336ae7a,20,47),(0x1f352cc17be65dc00d896,20,48),(0x101571cfd724123294538,21,47),(0x24ccb907ac1d50e2dfcd8,21,53),(0x265926d5a3d621cad7ac8,22,47),(0x484a41ad4d765751a9dc4,23,32),(0xcca2cfd030f489b9ef10,23,57),(0x9f5aa7e608d137e728bf0,24,25),(0x1cab12041f080837b7dd8,24,39),(0x51e4118a70fbcaf4dee92,24,46),(0x2011ae528520219fc4e58,25,25),(0x4cd4ca9229680141c75a4,25,32),(0x3fb4a2a082126d295d94,25,38),(0x46f6f8b8c2b9028b2e6,26,50),(0x17a904f769a91310d4aba,26,52),(0x7e313bd0c8582e0ae95d8,26,57),(0x2f67c4c541b9d4df91a84,27,52),(0xa130b8dd3b8b84e6873a8,28,36),(0x100ce7d024836dd297114,29,29),(0xeaa4accf4432b23ad13c,29,33),(0x2a0a8ac9415f2d1b269e,29,38),(0xb1e5a47d07bb885fe1ec,29,39),(0x3cbc9f9c14f3db8b4f110,29,47),(0x10cbafaa9edf9a17a78b2,29,48),(0x608c190e249fd758e2088,31,50),(0xe41d6396cb41c24b8fd56,31,57),(0x9dbba3c334e65687feea,32,39),(0x35d523b0b3ed0562f26c,32,42),(0x1328184dde815cef2ebf74,32,46),(0x76cb2e9c54eb226826fa2,32,53),(0x1aa3455bf0eb6a6d700ea,32,56),(0x2fb210df89c17291827000,33,36),(0xa9dfe5ff693f37620ffbc,33,52),(0x445d1648293f8146d192c,36,38),(0xbc0a5116e43412809b6c,36,39),(0x7dcf285849a8a127ab76,36,40),(0x17e744779d3bb121e7b42,36,41),(0x20e3437bd629964c66ecc,36,42),(0x1540fde77f09b279a2c3,38,39),(0x9071958d0bf0bc6336a1,38,52),(0x39e5fc5c8de9449cfa3b3,38,57),(0x28fa5f7c8b90a47e83ac,39,49),(0xd0219e09e4c31b7d15bf,39,50),(0x31aafd6354a44e9d8effe,39,52),(0xd6258c34e649113d47f0,39,56),(0x10889a465963640dfbfbb,40,50),(0x137a65091dd6d53496ad8,40,57),(0x45ca5e33e1c709ec7e31,42,47),(0xd4ceefc1072891af2349,42,52),(0x2dc16e3d87bfe7d0dac33,43,43),(0x14557f35aec2d920f93cc7,43,46),(0x11471703c6a7f6754f22fa,43,54),(0x5d8adfc146ec2afd757fd,50,55),(0x77b05a6d26f1e6dd1ee39,53,53),(0x114defa92036e1c23f24f9,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8497 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8497

namespace W113Vega13.C00.N8500
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8500
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8500.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,66691,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020136020604]⟩,⟨2,0x19758,0x110020000111,[.raw 2 0x35fffd5 8 0x130020138020304]⟩,⟨2,0x24bf4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x28153,0x110101001112,[.raw 2 0x35ddf57 21 0x5360f3405310a24041f021d021402121911012d02]⟩,⟨2,25351,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1a938,0x210010000111,[.raw 2 0x3df7fd5 10 0x13002013a0138012e06]⟩,⟨2,0x30375,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,39451,0x1001010201110,[.raw 2 0x1f77f57 23 0x12f020c040a34052e0f2d052514240420041d02190f11]⟩,⟨2,0x22f50,0x1010010201110,[.raw 2 0x1df7f57 29 0x13b0205390a3819351431052e0a2c0a2b0220041d02130a1202112d19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8500.length) := [(27763,0,0),(56664,0,1),(56332,0,2),(57027,0,3),(56492,0,4),(56930,0,5),(55976,0,6),(56055,0,7),(55990,0,8),(55999,0,9),(56855,0,10),(55715,0,11),(55394,0,12),(27683,1,1),(56170,1,2),(55175,1,3),(55754,1,4),(55842,1,5),(56572,1,6),(56037,1,7),(56432,1,8),(56431,1,9),(55527,1,10),(57363,1,11),(57174,1,12),(28160,2,2),(55857,2,3),(55974,2,4),(55930,2,5),(56294,2,6),(56237,2,7),(56409,2,8),(56336,2,9),(55895,2,10),(56547,2,11),(56498,2,12),(27916,3,3),(56117,3,4),(55613,3,5),(56795,3,6),(56610,3,7),(56406,3,8),(56377,3,9),(56192,3,10),(56468,3,11),(56841,3,12),(36333,3,40),(0x1a0b07,3,50),(0x9baa8,3,52),(0xfde71,3,55),(28201,4,4),(56330,4,5),(56380,4,6),(56227,4,7),(56086,4,8),(56161,4,9),(56253,4,10),(56279,4,11),(56458,4,12),(0x5fa27,4,59),(28048,5,5),(56270,5,6),(56071,5,7),(56088,5,8),(56071,5,9),(55765,5,10),(56651,5,11),(56902,5,12),(28067,6,6),(56479,6,7),(56232,6,8),(56239,6,9),(56657,6,10),(55653,6,11),(55800,6,12),(28290,7,7),(56395,7,8),(56400,7,9),(56690,7,10),(55842,7,11),(55889,7,12),(28194,8,8),(56362,8,9),(56353,8,10),(56053,8,11),(56018,8,12),(28194,9,9),(56342,9,10),(56048,9,11),(56025,9,12),(28213,10,10),(56106,10,11),(56531,10,12),(0x27f2e8,10,36),(28013,11,11),(55791,11,12),(27702,12,12),(0x6ae74,12,24),(0x5883f,12,43),(0x84008,12,48),(0x65988,12,53),(0x2fbe86,12,58),(0x4d4a0,13,29),(0xae9a7,13,50),(0x1c2ce,13,55),(0x54dd9,13,59),(0xb3b32,20,36),(0xc2a0e,22,36),(0x33598,24,29),(4860,24,39),(0x7ea24,24,46),(0xa2f77,24,52),(0x2512a,24,55),(0xf4a42,24,59),(1090,25,38),(0x6da8b,25,59),(0x3750e,27,36),(0x26b7a,29,32),(0x1049e5,29,36),(15436,29,38),(0xa89a6,29,47),(0x4dcb9,29,48),(0xf03bf,29,52),(1190,29,53),(0x6ba5e,29,56),(36363,29,57),(0x5f47f,32,46),(63927,32,47),(0x1cd9d,32,52),(0x27951,32,58),(0x6cd59,32,59),(0x822dd,33,36),(46089,33,52),(0x1f579,36,38),(8736,36,42),(0xaf0f5,36,46),(0x1d2f85,36,48),(0x5205c,36,50),(0xf1c4a,36,52),(0x18ee74,36,55),(43743,38,47),(30717,38,55),(1951,39,47),(80430,39,50),(90493,39,52),(34613,39,54),(10474,39,56),(72728,43,46),(0xffc75,43,52),(0x83f48,46,52),(0x52f7b,46,58),(0x110a28,47,50),(0x1d5d8,47,52),(0xa1ff1,47,56),(0x18780c,48,59),(70668,50,50),(0xe4917,50,55),(0x50077,50,58),(1873,50,59),(0x5a531,51,53),(0x1173c7,52,52),(0x24586b,52,55),(0xd80fb,52,59),(0x15868c,53,55),(0x4fd2b,55,55),(24751,57,57),(0x292e0,57,59),(0xa12b7,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(65861,![1,-3,-1,3,1,-2,3,4,1,1,4,-3,-1]),(318,![11,-33,-12,31,6,-21,25,38,10,10,40,-34,-14]),(480,![36,-18,-35,6,40,38,-2,-24,-36,-36,11,-9,7]),(259,![40,40,-3,0,12,-32,-30,23,-3,-3,-16,-27,15]),(188,![32,-40,-12,-32,-9,-23,18,7,7,7,-17,26,37])]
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
theorem conclusion : AffineWireTree.Solves t8500 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8500

namespace W113Vega13.C00.N8501
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8501
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8501.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2bcc9,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,61167,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,46529,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x2893c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x3de72,0x110101001112,[.raw 2 0x35ddf57 21 0x53b0f3405310a240221021f041402121911012d02]⟩,⟨2,0x275a2,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f020c04013b020a04]⟩,⟨2,63779,0x112101010001,[.raw 2 0x35dddfd 10 0x13b020a04012f020c04]⟩,⟨2,34027,0x1201011010011,[.raw 2 0x1f75df5 10 0x13a0138013006012e02]⟩,⟨2,29342,0x110020000111,[.raw 2 0x35fffd5 8 0x130020138020304]⟩,⟨2,4812,0x1201001011011,[.raw 2 0x1f7dd75 10 0x13a0201380130012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8501.length) := [(6219,0,0),(10488,0,1),(10619,0,2),(11586,0,3),(12043,0,4),(11153,0,5),(12358,0,6),(11660,0,7),(11415,0,8),(11461,0,9),(12310,0,10),(11018,0,11),(12063,0,12),(6466,1,1),(12147,1,2),(10276,1,3),(11463,1,4),(11793,1,5),(10956,1,6),(10408,1,7),(11254,1,8),(11298,1,9),(10430,1,10),(12218,1,11),(11779,1,12),(6249,2,2),(11332,2,3),(11092,2,4),(12120,2,5),(10258,2,6),(11026,2,7),(11310,2,8),(11277,2,9),(10883,2,10),(11497,2,11),(10654,2,12),(6188,3,3),(11137,3,4),(11304,3,5),(12205,3,6),(12497,3,7),(11837,3,8),(11793,3,9),(12668,3,10),(10440,3,11),(10603,3,12),(0x2c84b,3,13),(53036,3,32),(0x25434,3,38),(0x103327,3,48),(5961,4,4),(11402,4,5),(11327,4,6),(11023,4,7),(11229,4,8),(11223,4,9),(11335,4,10),(11667,4,11),(12058,4,12),(6017,5,5),(10470,5,6),(10972,5,7),(11186,5,8),(11191,5,9),(11093,5,10),(11431,5,11),(11030,5,12),(6066,6,6),(12317,6,7),(11607,6,8),(11583,6,9),(11314,6,10),(11850,6,11),(12323,6,12),(0x79c07,6,29),(2609,6,46),(6358,7,7),(11888,7,8),(11883,7,9),(12296,7,10),(10728,7,11),(10830,7,12),(5815,8,8),(11578,8,9),(11438,8,10),(11492,8,11),(11322,8,12),(5789,9,9),(11400,9,10),(11448,9,11),(11305,9,12),(5818,10,10),(11304,10,11),(11424,10,12),(91016,10,13),(0xe3f59,10,55),(30336,10,58),(0x6bcb9,10,59),(6011,11,11),(12042,11,12),(6393,12,12),(0x28799,12,13),(0x1e55ef,12,24),(0xc5557,12,32),(93534,12,38),(0x2ae558,12,50),(0xa735a,12,53),(14911,13,29),(0x41f29,13,50),(0x3f7ce,13,55),(0xf7dd2,14,36),(0x8246f,15,36),(97842,20,24),(0x1064fc,20,36),(7480,20,38),(0x2c871,20,52),(0x4bde1,20,59),(99720,21,36),(18446,24,39),(0x91dd3,24,46),(0x42943,24,47),(0x7b48a,24,52),(0x2e826,25,32),(0x22ce0,25,50),(86563,25,59),(0x19ef3,28,36),(0x1210db,29,36),(32300,29,38),(0x26e27,29,48),(0x2dac0,29,52),(51125,29,53),(0x76bf2,29,59),(9394,32,39),(0xc475e,32,46),(0x6e41d,32,47),(0x3890c,32,55),(0xfb3b1,33,36),(0x592d5,33,52),(0x22271,36,38),(0x38b2ea,36,46),(0x5bf7b,36,47),(0x21bd59,36,50),(0x18a4f2,36,52),(0x1b4f5,36,54),(15549,38,46),(50076,38,55),(83357,39,50),(0x1ae2d,39,52),(17636,39,54),(11543,39,57),(39062,39,59),(0x120f80,43,52),(0x22b171,46,52),(0x8173b,46,53),(89180,46,58),(0x2431d,46,59),(0x19ef08,47,50),(68760,47,57),(0x42553,50,50),(0x1f872d,50,52),(0x15eff4,50,55),(0x96b8f,50,58),(0x520c6,51,52),(0x23692,52,52),(67837,52,55),(0xd74b2,52,58),(0x2c98f,55,59),(12169,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(588,![25,-40,-25,34,-3,-18,26,36,8,8,26,-18,-2]),(554,![40,-28,4,-2,33,30,-30,-30,-25,-25,23,-20,2]),(729,![21,0,-11,32,-9,-11,-38,14,-9,-9,-40,21,10]),(1153,![19,7,-25,-19,16,-15,23,-13,-3,-3,-3,19,40])]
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
theorem conclusion : AffineWireTree.Solves t8501 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8501

namespace W113Vega13.C00.N8502
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8502
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8502.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x456814573403898,0x10110201100,[.raw 2 0x3dd7f5f 25 0x13a02030405370534052b0a23021d041902130211140c0f13]⟩,⟨2,0xe83c5bb8cd9ec8,0x10110200100,[.raw 2 0x3dd7fdf 10 0x13a0201330223020106]⟩,⟨2,0x192b60a5167dbd0,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x2220409c5bcc888,0x10210100100,[.raw 2 0x3df77df 8 0x13a020133020104]⟩,⟨2,0x4711059b1f6686a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2690c79624887be,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1bdaeeca2e38206,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,0x472cd47c18f1cac,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2d049aec14f822e,0x1001010201110,[.raw 2 0x1f77f57 27 0x12f020c04053a0534052e052d0a240220021d02190212020d0a15]⟩,⟨2,0x6d481f5489996a8,0x110101001112,[.raw 2 0x35ddf57 21 0x5360f3405310a24041f021d021402121911012d02]⟩,⟨2,0x2a9d7aefd5111d6,0x110010000211,[.raw 2 0x35f7ff5 8 0x130020136020604]⟩,⟨2,0x9a43f4e050b514,0x1110101210001,[.raw 2 0x15dddfd 27 0x53a0534052e052d0a240220021d02190212020d140c0a17012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8502.length) := [(0x264df32bdc1d9e70,3,3),(0x5404cc399670066c,3,13),(0x1c45818f90d29df0,3,24),(0x21b6a7d541037a00,3,32),(0x84c85e31900dee,3,38),(0xc526cc9634ddc6,3,40),(0x3647e7d120a236c,3,51),(0x88680d7c1f5e9cac,3,58),(0xcbc213e1eb200c,10,13),(0x52d2e50ad9a67f4,12,13),(0x198f792dbbb6ab38,12,14),(0x4704cdeb4bc7c554,12,24),(0xec9cee14ab11e94,12,25),(0x7f24c05a5cd379ba,12,43),(0x426d2c0f7822a7f0,12,48),(0x27a2dc3ffaa0e002,12,57),(0x771beb265121566,13,50),(0x81c0e3ad3cc97ba,13,55),(0x74656706450ccec,13,58),(0x12e13bf8dff165a,14,55),(0x9daf66e753845a0,16,52),(0xb43e772946d38b8,20,24),(0x3f7df2126a05448,20,36),(0xd4ca2284e520ad6,20,52),(0xfddb3ba8b253b40,22,36),(0x4cecfbe817d6bc,22,52),(0x64c10a05e4ed688,24,29),(0x51855da3f34cac4,24,36),(0x1c85e1404ae764,24,39),(0x16227166bc96cf7c,24,46),(0x1cab2327efb60e02,24,52),(0x11472cdfb6af59a4,24,55),(0x5873ee06e799c2a,24,58),(0x15aa71da9ba9d380,25,43),(0x440bd8625e8cdaa,25,45),(0x42b9d0ba927b092,25,50),(0x40d8bdd8a88e15e,25,54),(0x449a140d539def6,25,55),(0xa3153580a353cd4,27,52),(0x399422a9e28d5dc,29,29),(0x3bc181327616e8c,29,36),(0xc724bbcf23384c,29,38),(0x5e2a3bce9649f0,29,39),(0x991a213d146c068,29,43),(0x9977ebb16cc7720,29,48),(0xe5ba9842ade841c,29,49),(0x648e2e7deae4226,29,51),(0xc92915580e88fcc,29,57),(0x4b8d2e0b87bfdf8,29,58),(0x6ce17977b5057b8,31,52),(0x2ccd96c2e43c908c,32,36),(0x68b3229c5178010,33,36),(0xa90a590961db1ce,33,52),(0x2136dbf5b077bf8,36,42),(0x1b09e1d7ebbee668,36,46),(0x4f9056829fd33c4c,36,50),(0x234100a1538a7c36,36,54),(0x245dd0b5c0723da,38,58),(0x135c11ead4c074d,39,50),(0xf941f623559042,39,51),(0x5c6c309599f401,39,54),(0x3bb8f8dbaa129d,39,58),(0x153430f7c2e9089d,43,43),(0x31826c4341500c63,43,46),(0x1cdba8a1042717c6,43,47),(0xadf68d3bad379c2,43,57),(0x1462573180832b68,46,51),(0x52bb8dd3024cde4f,46,52),(0x6389fb3e29a77ce,47,49),(0x1236cbc81ed1464c,47,57),(0x22d76b35bf51e19,48,48),(0x178a956745666b72,50,52),(0x1a87a8b11f370490,50,55),(0xdfecb18e9269010,51,51),(0x90e1a6e5d4fa7de,51,52),(0x1c82dd2f85f00745,52,55),(0xc4e5c7ae1453257,53,53),(0x1f28ffda0f557360,55,58),(0x1687682aee70c078,57,57),(0x1e5d464dfa9d6b83,58,58)]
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
theorem conclusion : AffineWireTree.Solves t8502 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8502

namespace W113Vega13.C00.N8505
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8505
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8505.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x34aca,0x110101021110,[.raw 2 0x35ddf57 23 0xa360f35052f02210420021f081d021902181413012d02]⟩,⟨2,0x2aae2,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,86647,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012b020604]⟩,⟨2,0x2f5a1,0x110020000111,[.raw 2 0x35fffd5 10 0x1300201340206020306]⟩,⟨2,53737,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,70694,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,42055,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,3969,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x1d3b6,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩,⟨2,38639,0x100101111200,[.raw 2 0x37dd57f 8 0x12b020604013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8505.length) := [(17804,0,0),(33194,0,1),(34067,0,2),(34392,0,3),(33754,0,4),(33063,0,5),(33291,0,6),(34002,0,7),(34836,0,8),(33112,0,9),(33542,0,10),(34152,0,11),(34555,0,12),(0x5570b,0,46),(17301,1,1),(34217,1,2),(32974,1,3),(33780,1,4),(34777,1,5),(34163,1,6),(33546,1,7),(33420,1,8),(33958,1,9),(33754,1,10),(34324,1,11),(34057,1,12),(0x6ccc2,1,53),(0x1d788c,1,54),(17115,2,2),(33474,2,3),(33892,2,4),(34032,2,5),(33602,2,6),(33441,2,7),(33868,2,8),(33968,2,9),(33299,2,10),(34430,2,11),(34186,2,12),(0x50164c,2,53),(0x49d2b,3,3),(34455,3,4),(32570,3,5),(33677,3,6),(34633,3,7),(34677,3,8),(34963,3,9),(0x838070,3,10),(33375,3,11),(33548,3,12),(56624,3,38),(0x33842,3,46),(0x6f722,3,50),(0x1025d8,3,52),(17045,4,4),(33868,4,5),(34033,4,6),(34159,4,7),(33979,4,8),(34179,4,9),(34126,4,10),(33788,4,11),(33759,4,12),(17552,5,5),(34626,5,6),(33751,5,7),(33194,5,8),(33602,5,9),(34319,5,10),(33992,5,11),(33754,5,12),(17456,6,6),(34585,6,7),(33632,6,8),(33614,6,9),(35191,6,10),(33253,6,11),(33483,6,12),(0x893c8,6,52),(17426,7,7),(34190,7,8),(33774,7,9),(35212,7,10),(33111,7,11),(33542,7,12),(17258,8,8),(33861,8,9),(33915,8,10),(33817,8,11),(34086,8,12),(17754,9,9),(33463,9,10),(34191,9,11),(33771,9,12),(17982,10,10),(32676,10,11),(33250,10,12),(0xe4693,10,51),(17392,11,11),(34425,11,12),(17178,12,12),(0x6f00d,12,32),(0x1b3e09,12,44),(0x39239,14,29),(0x32cce,14,46),(0x34845,14,47),(13223,14,53),(0x40324,17,29),(0x1bf33,17,46),(0x53bf3,17,53),(0x245a9,21,29),(0x8d107,24,46),(81026,24,54),(0x1b92a,25,29),(0x3f022,25,49),(0x47450,25,53),(49874,26,53),(0x1ad71,27,29),(0x48eea,27,46),(0x42f15,29,29),(0x316e0,29,32),(0x430d0,29,33),(16359,29,38),(1020,29,39),(0xb56be,29,47),(0x136a9e,29,48),(0xcc63c,29,54),(0x29890,31,36),(0x2587fd,32,36),(30240,32,39),(0x1bf63,32,46),(0x74b45,32,47),(0x224b4,32,54),(0x10009e,33,46),(0x70158,33,53),(0xf9e5f,35,35),(0x90308,35,53),(12029,36,38),(0x3afd70,36,44),(0x31fd48,36,50),(0xe7f3b,36,51),(0x5f2c7,36,54),(11748,38,47),(16302,39,48),(0x1c104,39,50),(3771,39,54),(0xd81b7,43,53),(0x82121,43,54),(0x57b0f,46,46),(97568,46,47),(0x85111,46,50),(0x9ee6a,47,47),(0x9f10a,47,48),(0x2f785,47,49),(0xae1c6,47,50),(91146,47,51),(0x4f130,47,53),(0xead63,47,54),(0x11b92b,49,50),(0x23e96,49,52),(0x1910bc,49,53),(0x1b931b,49,54),(0x40ff5,50,51),(0x12c799,52,54),(0xac35e,53,53),(0xe4b3b,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(381,![2,16,17,-31,-8,9,-19,-30,-8,0,-40,29,16]),(942,![35,-23,1,37,3,-40,-29,-3,24,13,-24,8,10]),(0x2141d,![1,0,-1,1,4,1,-3,-2,-3,-1,1,0,0]),(110,![32,-6,0,-19,-8,0,3,6,10,-40,9,-4,10])]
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
theorem conclusion : AffineWireTree.Solves t8505 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8505

namespace W113Vega13.C00.N8510
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8510
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8510.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1799d68cdbdb1e598896,0x110101021110,[.raw 2 0x35ddf57 8 0x13a020104012d02]⟩,⟨2,0x29f10e496c1bd445d426,0x110101201110,[.raw 2 0x35ddf57 12 0x1380131012e020108012d02]⟩,⟨2,0x68e3d1585f6ac3fc61c6,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0x8cd218e50ea84cc8f12a,0x110101021100,[.raw 2 0x35ddf5f 8 0x13a02012d020104]⟩,⟨2,0x1b0f2cff625259c935fa,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1320201380131012b06]⟩,⟨2,0x18bdd113ddc5ff4a071e,0x110101011200,[.raw 2 0x35ddd7f 12 0x13a020131012f012d020c08]⟩,⟨2,0xd85b7042c48afdff9164,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x36f5e079feeb1f1bb832,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x689fe95906b380ec654,0x1001010120001,[.raw 2 0x1f777fd 8 0x12d02013a020104]⟩,⟨2,0x4cf82108df03910919c2,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201380132013106]⟩,⟨2,0x2f92455bd4a9c9340872,0x110201000111,[.raw 2 0x35fdfd5 8 0x131020134020304]⟩,⟨2,0xcd968d3d1ac118e09782,0x110020000111,[.raw 2 0x35fffd5 21 0x130021e38143401270a240821021d02180a173711]⟩,⟨2,0xf2a8e1b78b6d520574c,0x110102000111,[.raw 2 0x35dffd5 6 0x13102013802]⟩,⟨2,0xaa8a379a5acb2679738e,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,0x2a9a4959f136944b97f6,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x62da7dadab201d4e3e12,0x1001010120011,[.raw 2 0x1f777f5 8 0x12d020104013a02]⟩,⟨2,0xb8d044fae75e24fff6c6,0x1001010101210,[.raw 2 0x1f77777 12 0x12f020c04013a0131012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8510.length) := [(0xa895053a692216b22662,3,40),(0xb65599593076bc01cbf8,12,24),(0x448745df3b5bb726f946,12,38),(0x358422d0b9856d038668,13,53),(0x10ac6d8d75fbd43f8dacc,14,29),(0xf70098f5ffa13d855fec,14,36),(0x2d92cacf95ab2b43db808,14,53),(0xb5712abdd5cbbd888376,16,51),(0xaf1a8c8cfdfc431c8824,17,29),(0x14fefa393173efbd2c120,17,46),(0x2f8cac3c3fd6edc3f264,17,47),(0xd1f53a5adfbd9351dce4,17,53),(0x6f9137aefefd5537d596,18,53),(0x296a064366216c5ad52c,18,57),(0x71fcc068e57d7fa74cdc,19,43),(0xceaee3d84b5fee03426e,20,58),(0x2b8b9f3a651b6d3842a20,21,36),(0x30dfaabe13c2b35a549e,21,56),(0x1704e64aaab3e80357698,22,46),(0x344c47b868c91dd83dec,22,50),(0xbcd1ccc3d303ba076fe2,22,54),(0x9a9fc0ac0dc237d0ce98,22,58),(0x451c4d41b3398fbf088c,23,29),(0xa94b7f17d2ff723d6f82,23,50),(0x15e131bb8470636c9204,24,29),(0x11b2ce30f8fe41b445564,24,46),(0x11367704183b6acbc9678,25,29),(0x17468504fe0045f8d22b6,25,52),(0xba44db7174777f635396,25,56),(0x793578b9dfb8a31a4a42,26,46),(0x1734ce8c97583394142cc,26,53),(0x21091a6dd44389c86174,27,29),(0x105c9b34305769e59517e,27,46),(0x1470c025365ed4a8e84,28,46),(0x629fd96956582133e88c,29,31),(0xd528ad4b3711d60819ea,29,33),(0x1c44eab8e489938f4a65,29,38),(0x11672ff5e04c3d4289f09,29,58),(0x26f89b9dd22d8a2994de8,31,36),(0xca1bcf59813cea1fdf8,31,49),(0x503fc9cecb29cd8bfe62,31,50),(0x38805a3fe366e3bb0456,31,54),(0x2a0246e8285192ed971a8,32,36),(0x1ff9d54c582e2fe65231e,32,46),(0x243ea2220d2cfe5951974,33,36),(0x1bd3118ba4b3337156d64,33,46),(0x284ef483f0d86f40d04e0,33,53),(0xb4211453d788332a3df8,36,38),(0x372611e5d96cf9a383ac,36,40),(0x33a70933e961d8504128,36,42),(0x5853d3aa2de1cf76c229,38,46),(0x3f1964107abb802c6f96,39,47),(0x81ccb0c4bb291b64d14a,39,49),(0x84e14dac4c94b2fc3d2b,39,50),(0xebae16c084e5c6b8baa,39,52),(0x3ac0fc702eac69cce9b9,39,56),(0x38e09761b619d42ece78,39,57),(0x2ae0aa9be59c810ebda0,39,58),(0x15c9584f871f335b7001,40,50),(0x106e7cda7df1e9651ea,40,55),(0x435ca8aead28891e987d,40,56),(0xda485178ef5a8787d80,40,58),(0xa7909a8e6bd51f2018b,41,58),(0x1b05a23eac96fac583a8,42,51),(0x309c41c45cc2e43eb61d8,43,53),(0xac707637a8fb7f3337e7,47,50),(0x1cf83d892e4371c6c5b72,47,52),(0x277bd25e80bb8d6b8e824,47,57),(0x1b9580c6f97960904e44c,48,54),(0x19fb6945343b089bedaf4,50,51),(0x5b135c8ed2857a029dfc,51,52),(0x101405a4a41d7d2ca3014,51,54),(0xcbc91e687364c73ffcd5,53,57),(0x1e08890c683d4e7b61d5c,54,54),(0x32ee2716d596d4127c95a,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8510 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8510

namespace W113Vega13.C00.N8511
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8511
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8511.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x23b6257f1a2173e0d54,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1320201380131012b06]⟩,⟨2,0x19a07aa3085a07ec74c,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,0x3a8cab04b692646db0,0x1001010111200,[.raw 2 0x1f7757f 10 0x1380132012b06013102]⟩,⟨2,0x35e2f723423bb6f3254,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0x22adc8d2b964c87411a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xcef42c9ca81af0c2cc,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b02013a01380131020a08]⟩,⟨2,0x12dfc4ab86171ef8f3a,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013a02]⟩,⟨2,0x37968a76797b7a8e330,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13a02012a012901280127012614214620141a01af11]⟩,⟨2,0x1ce08878b0b1d967c7c,0x110201000111,[.raw 2 0x35fdfd5 8 0x131020134020304]⟩,⟨2,0x38add9946f3bb20e9a,0x110021000111,[.raw 2 0x35fdfd5 12 0x1370131012d060134020304]⟩,⟨2,0x1618d1f1db98f462ea,0x110021001111,[.raw 2 0x35fdf55 8 0x137020004013402]⟩,⟨2,0x6d7191a93dd857ccf0,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,0x226f173fbe5e10c8e2c,0x210010000111,[.raw 2 0x3df7fd5 23 0x13002053a0f38053505330a2e0a24041d021304111413]⟩,⟨2,0xa8aed4b23214d4672,0x110020001111,[.raw 2 0x35fff55 12 0x13002030401380134013106]⟩,⟨2,0xa663efef7ee8d1883c,0x1011010201100,[.raw 2 0x1d77f5f 27 0x1380132012e06053a053705310a2b14240a23041d041902120f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8511.length) := [(0xe920fba287039911f4,3,40),(0x3c7bf51f419ba43e280,12,17),(0x551d9e73c64aeda6468,14,29),(0x116dcf57f12411102d50,14,36),(0x6cab0f25b63ae909a5c,14,53),(0x11b4078ee729bf6bb30,14,58),(0x464fd17cdfdd2b47a0,15,56),(0x666d7a79d64f0981f0,17,17),(0x34e0bf5d322892cf12e,17,52),(0x6d4b99d673822c26dcc,17,53),(0x2bfa3d0f4a56c2e8f38,18,29),(0x171efa51c1c0ef4c614,18,51),(0x1707816aab9ed621392,18,53),(0x31262650e59baedfc16,18,58),(0x142a1b13722d52a20e,20,47),(0xcd2870635029b95ac6,20,50),(0x47bbabcb065a22b328,21,29),(0x153f839bfd09556a25a,21,53),(0x322062c36efb39ecfc0,23,29),(0x9c473bc84b6d52d93a8,23,50),(0x5587d942197f25549a,23,53),(0x5c6c2d8c211f8b8118,24,39),(0x4523ffedcee53368356,24,46),(0x1269fd381e0dd3348f4,25,25),(0x1f8d9ea31700eadea14,25,29),(0xc67e675182a58b48d62,26,53),(0x5e31d507604d766d872,26,58),(0xddd5a3714538b50f10,27,29),(0x41bf5368f79b605e942,27,53),(0x180ae0db9cbb7d3bc4,28,36),(0x1b20683fc3d067fa92c,28,46),(0x10cd9aa170a8bc4ac74,29,32),(0x6428de3d83653a5301e,29,33),(0x75789c837231b9f83,29,42),(0x85f104823d978a23e8,29,45),(0x1bdf0a9b1c88ce9fc7c,29,48),(0x1b31012f874fdc30e2d,29,49),(0x6d05a26b44c6283b854,29,57),(0xe22a4f654269ef510d8,31,36),(0x11e7f9a585e39063226,31,46),(0x50b1df90d05fc8bcf14,31,50),(0xf00c399a1beae75d02,31,56),(0x219540183b6ef736eec,32,46),(0x91dbef294305800840e,32,52),(0x51ca2c3ed1c2a425354,32,53),(0x7c281de159f9ef78f0a,32,56),(0x6db50c2048e6a292934,33,36),(0x6486d278cc7de364a,33,39),(0xf382c3bfe03f9536fb0,33,46),(0x1f3b4eb1b756ed5b40e,33,52),(0x8fa21f76389ecaa0d34,33,53),(0x4784dd105d4300bcebc,33,56),(0x2f858608367f6426b44,33,58),(0x317a424c95d46c3bc8,36,38),(0x1d5345459eef1bf6658,36,40),(0xd3d85eb0209aa43108,38,46),(0x5aced83f4eae5c998f,39,47),(0x1930ef9ed2c686ce48f,39,49),(0x3f1b0304b83bcf4637,39,50),(0x3dbd81cd5ced119c63,39,51),(0x1a1a579858717538d3,39,55),(0xb4efce0a20012fdef8,39,57),(0x6fcf6761d83df1a64f,40,46),(0x4fe8ae023f93cc4652,40,50),(0x596a147a827b17ccbc,40,54),(0xa2533b646d0c150d50,40,55),(0x14c93bc8d73c6968d79,40,56),(0x7978c532ebd6758e2e,41,56),(0x11f6837ea5339c6f3815,45,58),(0x34b5a312d6457a9544e,46,46),(0xd3ddbf5d41f3fb2ea4,47,57),(0x40da5adec181393b6b1,50,50),(0x150c9017a17b062ba831,50,54),(0x60f3f43b3c59fba34f6,51,51),(0xf67cb737ec6b7f0ec6,51,58),(0x4f97b63f5438effb3b6,54,54),(0x5075d0172ce922ed20c,55,55)]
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
theorem conclusion : AffineWireTree.Solves t8511 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8511

namespace W113Vega13.C00.N8512
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8512.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x2d696842de45c0ab2da,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0x1c5412d15e163d4ece2,0x1211011000011,[.raw 2 0x1d75ff5 21 0xa3905380a3605250219060e020d140c1e11012b02]⟩,⟨2,0x838f62bd2cef69db6,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012b020604]⟩,⟨2,0x15828780ea97dc2f10a,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b020a3905380a3605250219060e020d140c1e11]⟩,⟨2,0x8641f3fd9bde855264,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b020a390538053405320a2e04190415020d0f11]⟩,⟨2,0x47b8f28b1ece2f912a,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩,⟨2,0xc46320f0a0fa7b4784,0x1011011200011,[.raw 2 0x1d75ff5 21 0xa390538053405320a2e04190415020d0f11012b02]⟩,⟨2,0x52a3feacafda12ea52,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,0x82a6bb5046a58f22ce,0x1001010111200,[.raw 2 0x1f7757f 10 0x1380132012b06013102]⟩,⟨2,0x99bb55964d35ae5ebc,0x1001010200111,[.raw 2 0x1f77fd5 29 0x131012f012d020c080a39053805350534052e052d0620021d02190f13]⟩,⟨2,0x6a2d1f25a0bec0e3d6,0x110021000111,[.raw 2 0x35fdfd5 25 0x1300206040f390a3805350f34052d052b021d061802161913]⟩,⟨2,0x50657a0e9f28949554,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12d020f390a350f310a2f1e2e012708210a2010190414021302113719]⟩,⟨2,0xab33d8e17b2ea2f9de,0x210010000111,[.raw 2 0x3df7fd5 23 0x1300205390a3805350534052e021d0213021204111413]⟩,⟨2,0xbae4a6ed714ee9f00a,0x1001010201110,[.raw 2 0x1f77f57 27 0x12f020c04143914310f2e2d2d052514241020041d0619040d2d15]⟩,⟨2,0xe550c51950f6b8247e,0x1001210111000,[.raw 2 0x1f7757f 23 0xf390a3805350f34052d052b021d061802161913013102]⟩,⟨2,0xa145d55d1b2e45ad8e,0x110101201110,[.raw 2 0x35ddf57 29 0xf390a350f310a2f1e2e012708210a2010190414021302113719012d02]⟩,⟨2,0x73eeaa3c8ea13f9360,0x1010201110,[.raw 2 0x3f77f57 27 0x12f02143914310f2e2d2d052514241020041d0619040d5a0c2d17]⟩,⟨2,0x47bca56981fa369f64,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x36b812701f8ee367e,0x1201011010011,[.raw 2 0x1f75df5 21 0x537053505340a330a30021d061902110f11012e02]⟩,⟨2,0x2e56b5d40750819db0,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1380132012b022408012c02]⟩,⟨2,0x2c4bef23212c792f18,0x110101210001,[.raw 2 0x35dddfd 27 0x143914310f2e2d2d052514241020041d0619040d2d15012f020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8512.length) := [(0x269081ee85765152f98,12,26),(0x3b0be91919dbde81e44,12,33),(0xd99a116286eba31df8,13,50),(0x25bab36f537147c2318,14,29),(0x8648d562a51b337ec2,14,52),(0x4ab1c19e666e7b68aa4,14,53),(0x26217c58f1706d09b3c,14,57),(0x54b126d03613d6f59c,15,46),(0x1533cd2a1cf4e1d05b8,17,17),(0x5b7721ca8c3e417cd0,17,29),(0x3a4f083a6d9ca934376,17,52),(0xff8e66ddb4124d90ba,17,53),(0x69eb512cef407a0e24,18,36),(0xdb99ca3fc47a3cd408,19,43),(0x28baa81b7bdd86a0d4,20,25),(0xedff4ac00ab2b90950,20,32),(0x51e752df0f9e43c31c,20,45),(0x2419c620003d9974c2a,20,50),(0x811fb73a4ba0393478,20,56),(0x2820e41041c8e9aa920,21,25),(0x12adec7ba79ffbf39a6,21,47),(0x63b66809314838d9ec,22,32),(0x117747d43b5d043794c,22,36),(0x6d7fa3ba7a8c70e08e,22,45),(0x1b591f3a8d555dcad24,22,52),(0x3e334a2279f3eef30f4,23,50),(0x286b9ca29b343976c92,23,57),(0x223b6c63417da79b80,24,39),(0x3d4d931c27caa6dd4c8,24,46),(0x2666240471ef60f434,25,25),(0x43ac6663ba42b8b2010,25,29),(0x1aaaf2206a1337843c,25,32),(0x2157e58d35516d733fe,25,47),(0x106c3bb9c4f428061e6,26,50),(0x9079a2b1b5a5e9ab998,26,53),(0x11b71293be2dd210ec8,27,57),(0x1547376876637c1cb4c,29,33),(0xc5e1f5374e23b34836,29,51),(0x7607ba3d810ccc6872,29,55),(0x43970d15a27d1d8b2d8,31,46),(0x77ad6869a037f372b88,31,50),(0x442174456f604731b24,31,57),(0x3a8908936f7da9266d4,32,32),(0x3a133237161a098cf6,32,46),(0xb80bdd1d6f0ee6dc64,32,47),(0x1737a5f8d99e95219f8,32,54),(0x58d2f1081ab46cabd14,33,36),(0x54bcc93172954bd5124,33,46),(0x1749f75be4bb7fe3d4,33,53),(0x485001c48df3f38bbfe,33,57),(0x794f94506c85c7f1ea,36,40),(0x7878e017e4637f5408,38,50),(0xe612711ef6388d1961,38,52),(0x25621760e766b9959f,38,53),(0x3705406aa5673556b1,38,54),(0x342385aab9f2e69105,38,55),(0x1b1e1c10d00b373e055,38,57),(0xd1a1d078c919010df2,39,49),(0x32df91238ca132ea17,39,50),(0x51f0230a45cadfe127,39,55),(0xdbdb288692ee1b24c0,40,45),(0x6a54bf9ae1a343386b,40,56),(0x3a661bd4104f835914,40,57),(0x94febcf58b8574e53b,41,50),(0x2f45d995360c17dc32,41,56),(0x789d0ca3a97103b3fe,45,57),(0x2353340cacf8b344ee3,46,48),(0x4383b2856599cbe85d9,47,52),(0x13cbf28f341ebfcf99,51,51),(0x2e9a04518afc0884aaa,52,55)]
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
theorem conclusion : AffineWireTree.Solves t8512 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8512

namespace W113Vega13.C00.N8516
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8516
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8516.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2eee1debb644cda95e,0x110100201110,[.raw 2 0x35dff57 10 0x12e020104012d020604]⟩,⟨2,0x3c447fbeb4bafc7c4,0x110101021110,[.raw 2 0x35ddf57 23 0xf3b053a0a2f0a2402210220041d02190a011413012d02]⟩,⟨2,0x9dda540dbbadb3b646,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0xb71f78d8310bdd168c,0x11010000112,[.raw 2 0x3d77fd7 10 0x1390201330224022306]⟩,⟨2,0xa9f8936c6933ebf590,0x110020000111,[.raw 2 0x35fffd5 10 0x1300201340206020306]⟩,⟨2,0x289046777afd13b140,0x110021000111,[.raw 2 0x35fdfd5 10 0x1300206040134020304]⟩,⟨2,0x529f1e75d5780b25f8,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩,⟨2,0xa2fa34a0101d97913a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x69a0233510533ffe5c,0x1001010120001,[.raw 2 0x1f777fd 23 0x12d020f3b053a0a2f0a2402210220041d02190a011413]⟩,⟨2,0x2df4cd68be0779fb6,0x110201000111,[.raw 2 0x35fdfd5 8 0x131020134020304]⟩,⟨2,0x4a9085a24bf3acf266,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,0x458a09f0bee58cd250,0x1110101021100,[.raw 2 0x15ddf5f 21 0x13b02053a0a2f052e0f2d0a240221041d04190f11]⟩,⟨2,0x4dfde8c5b1ff6df39e,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0xf55c9e27e201f976c,0x210010001110,[.raw 2 0x3df7f57 19 0x13a0205340531052d022002130412020e0f0f]⟩,⟨2,0x93c947cb783ce8b7b8,0x1010101210,[.raw 2 0x3f77777 10 0x12f02013b0131012d06]⟩,⟨2,0x1e17a2144bd503fa7c,0x1010120011,[.raw 2 0x3f777f5 21 0x53a0a2f052e0f2d0a240221041d04190f11013b02]⟩,⟨2,0x342b6deacc44e1b296,0x1110101010201,[.raw 2 0x15dddfd 10 0x13b0131012d06012f02]⟩,⟨2,0x148b0434973e4b2e78,0x1110101011200,[.raw 2 0x15ddd7f 10 0x13b020131012f012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8516.length) := [(0xa1f03f9dc9ccced1c2,3,40),(0x43bf8badbd7e197850,6,39),(0x6591a60de59d56c6,6,40),(0x5f04dd2e156e764398,14,29),(0x33d3667f51d264d5e6a,14,58),(0x3f4953c91fe12036e4,15,58),(0x32fdb91b48d82eeb38,16,58),(0x133e31ade66ce41546,16,59),(0x677d9ff0d4c6f1dfb0,17,29),(0x17d89776930907fa12,17,39),(0x7468d94dacf4019c26,17,46),(0xebcdd71c6b1c216706,17,53),(0xf50ed1be9a1fad5a6,18,29),(0x906ddd7be9bc629f0,18,52),(0x2a4b4ee7b10f01e1ec,18,57),(0xa00859a5924df0f744,18,58),(0x2a9981854940281280,20,32),(0xe661fed7f264c2abc,20,56),(0x13efced0b96a9d17714,20,59),(0x392c2af965eb0fca1a4,21,36),(0x2a4b4ee7b10f01e1ec,22,57),(0xa6875faf0f3f66da06,22,58),(0x48fb042627d2353776,22,59),(0x1dd653096b4e7c5134,23,29),(0x8c746fddeef3c53060,23,36),(0x1af379b07366b0f4750,24,46),(0xe913f87567024fbfd0,24,47),(0xa5255b79b020114f5c,24,56),(0x1d5ebe4b469fe2b310,25,25),(0xa1daf3762091ca2058,25,29),(0x4800bda03262ca45c0,25,32),(0x181787952daf2b2deac,25,52),(0x782cbff6d590705014,25,59),(0x18a745202ff121b180c,26,58),(0x8a344d5cd29ad60560,27,29),(0x404189834ee840bb3e,28,58),(0x50e2c2df8f89f75434,29,31),(0x7eb622df67746b5abe,29,32),(0x9cd89dafb3a2d0eb0e,29,33),(0x1c7025672844cd2df,29,38),(0x29350939e5958f8669a,29,43),(0x44721e3b0dad005eef,29,51),(0xa77a1b2b1e10c91800,30,46),(0x2067c0e42aebe783588,31,36),(0x741d189c697e150260,31,46),(0x9cbef9c8aebe708740,31,57),(0x4f3b818a6181b17a30,32,32),(0x1dd2908848ca4483616,32,46),(0xbd4af873f172199410,32,53),(0x3ad54c3bc5c4d893080,33,36),(0x105ae735d20574a39ca,33,46),(0xf4d4c4ef714ad30682,33,53),(0x39d44993e03026a286,33,56),(0x5de1cb5b8077f962cc,33,58),(0xa5ed594a4d7608f66,33,59),(0xd4d5b477af4b251596,36,38),(0x2f1cb8a4d8385c6302,36,40),(0x7fd913ba6fe4addab,38,46),(0xaa7eb7910898cdbe6,39,47),(0x1f58eaaea8da18a0a3,39,49),(0x3a0fe0edf5e95f12f,39,52),(0x89137fea658ba55762,39,57),(0x1a623b6b4bc498a69,40,40),(0x4ef1b4c58389d7c09,40,51),(0xfd9ad85f99a4fcb73,40,57),(0x166cff09aa5fa109e0c,43,46),(0x3a9876810b722027949,43,53),(0x1ae0225bea03a7280c9,46,47),(0x12ab66691df307eb005,47,47),(0x4a13106cbff9bd1b4ad,47,52),(0x3e09726b5efbcc161c9,53,56),(0xfda627402a9ce6b509,53,59),(0x17f1513e670d403bca7,54,54),(0x220e42d9b7d7a87bda7,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8516 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8516

namespace W113Vega13.C00.N8517
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8517
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8517.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xc2321fceb1a177062e,0x110021000111,[.raw 2 0x35fdfd5 10 0x1300206040134020304]⟩,⟨2,0x325a34f7be8a3c78b98,0x11010000112,[.raw 2 0x3d77fd7 10 0x1390201330224022306]⟩,⟨2,0x17b0441c2e95b561fde,0x11010000211,[.raw 2 0x3d77ff5 10 0x13902012b020c020606]⟩,⟨2,0x29a1e69ae87fd86d686,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0x22cdd6125a40e78eb1a,0x110100211100,[.raw 2 0x35dfd5f 25 0x535052e052d0a2202210420021d02180f11013b020c020606]⟩,⟨2,0x13c24748ccfd4975494,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af11013b020c04]⟩,⟨2,0x2575233f74a2e6d80e,0x100101211100,[.raw 2 0x37ddd5f 12 0x12b020604013b020c020a06]⟩,⟨2,0x13cc2cf8d933998fd12,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3c634adeb1391de5d0,0x110100201110,[.raw 2 0x35dff57 10 0x12e020104012d020604]⟩,⟨2,0xb6f88a5104e3990c50,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0xf1d8c747e25acd05e8,0x1001010200011,[.raw 2 0x1f77ff5 24 0x13b020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x7cc6ce14008ba8c7ec,0x1010200011,[.raw 2 0x3f77ff5 29 0x13b0201271e2152200a1914150a1414120a111e0f0a0d02e80c01ff17]⟩,⟨2,0x1092ab5c7558cd0fd16,0x110020000111,[.raw 2 0x35fffd5 10 0x1300201340206020306]⟩,⟨2,0x90a8ce5045efddc664,0x110201000111,[.raw 2 0x35fdfd5 8 0x131020134020304]⟩,⟨2,0x2f1938c913b5e714,0x110021001111,[.raw 2 0x35fdf55 8 0x137020004013402]⟩,⟨2,0x153b3694a346f6671aa,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,0x315df8b33bdaf48a2,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,0x5ea622cb7d4bcd67b4,0x10010100112,[.raw 2 0x3df77d7 10 0x1390224022306013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8517.length) := [(0x23f694da6d929292132,3,40),(0xbf8280223492f6fd7c,6,39),(0xf53d887c199da1d7a,12,41),(0x23ae523a9195b1f6b12,13,53),(0xdb34a4cda5497aa154,14,29),(0x16828cc96134f693780,14,46),(0x657f749ee5a29a0d776,14,58),(0x9f8b55a12ab4ddcd9e,15,53),(0x47edcc5caf38d11b5d6,15,58),(0x2975e8c0b21ca0cc1d4,17,29),(0x46fb56b27734a1350c,17,39),(0x4b8fcd3a1ee0e6a5820,17,52),(0x16beffb4943654d0248,17,53),(0x35c8640db225dc85d94,17,58),(0x2e4255e62138d9c1a90,18,58),(0x174209d1bfce25477ba,19,53),(0xcdbe78e53b8a6aa260,20,36),(0x3fe9ea180944275a33e,20,51),(0x3276d0d7bb727069c5e,20,56),(0x1360fdf12db43a0dd0c0,21,36),(0xcb799d42134bea645a,22,58),(0x34b1166354c1394c0a,24,39),(0xdc6a8ce0a723fc4bec,24,46),(0x2cb78b932732bb5b500,24,59),(0x2d87084398e3b4b2c10,25,25),(0x5a3aab5d13807dfc9f0,25,29),(0x7a024b22915ba4148,25,39),(0x237c33c3ea0eb75908c,26,46),(0x31587e45a3114070692,26,53),(0x70896f23c56db1af00c,26,58),(0x2ceb795cb6cc27721c6,26,59),(0x1afeec088e149bb0e4,27,36),(0x462b7a0a8f009cc73b8,29,31),(0x4f48f6d3fce6564d778,29,32),(0x231716469a4129fcc9c,29,33),(0x21990b8342fcfb4620,29,38),(0x2eff8fb46908badee4c,29,45),(0x7a76295d736d62a9776,29,48),(0xa5fb92d0be20646a3a4,29,51),(0x7ec906a25d90a9f860,30,53),(0x7294ebdb41344429738,31,36),(0x1cf223f45a47e47bd60,32,32),(0x6e9b2ef930ea4bec68,32,39),(0x2f722e5434d0fac3b58,32,46),(0x24521a5e800e459dfcc,32,52),(0x3018e38b3e1d366cffe,32,53),(0xe0fb6c65c9b3bfd2f14,33,36),(0x16aeefe8c8578723d2,33,39),(0x8781e95e7ccf1e863c4,33,46),(0xe14834dbac823b593a4,33,53),(0x1d8775b8704669d0546,33,58),(0x337bb2584fbc48c2e30,33,59),(0x3145f1104fd9bc0df76,36,38),(0x83ff5aee2430bd298e,36,40),(0x41120e8fc6f996877b,38,46),(0x6bfb0af5f23473e872,38,53),(0x6e9fa87adcee1b11fa,38,58),(0x10fa77ffecd054a99e,39,47),(0xa5af6c93137f109289,39,49),(0xaeac85c012b579756b,39,50),(0x3af6ed0065e6e6299b,39,55),(0xca777a8a0e9226c392,39,57),(0x512159208ae13262d,40,40),(0x4d7953779102fe337b,42,53),(0x37db338512cf4419d9,42,58),(0x3d31b2ae41139527155,45,46),(0x419a0651b327afd70a6,46,48),(0x3d0e841be62320f8790,47,47),(0x63e17a6e9aa3a3c3932,47,56),(0x43f4d8fa776f1e3e425,51,51),(0x5b238088a9bf0b56134,51,57),(0x867da6260a04ca78254,56,56),(0xd43af453dc9993d21d9,57,57)]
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
theorem conclusion : AffineWireTree.Solves t8517 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8517

namespace W113Vega13.C00.N8519
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8519
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8519.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x33c2533dbe0ea3e1acec6,0x110020000111,[.raw 2 0x35fffd5 10 0x1300201340206020306]⟩,⟨2,0xa44457e9012666fdd3dba,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012b020604]⟩,⟨2,0x4d555dcde64bc9c99c27c,0x110021000111,[.raw 2 0x35fdfd5 10 0x1300206040134020304]⟩,⟨2,0xf4648aab9290188058c4a,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0xed643034fac6efc27c6ac,0x11010000112,[.raw 2 0x3d77fd7 10 0x1390201330224022306]⟩,⟨2,0x5a664d914a81e39724bf2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xfcbaa1e3ffcbfc25b2f4,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02013b013a012c06]⟩,⟨2,0x705b8c301eb123c410436,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x132447ef7fd7268fc452a,0x1001020110001,[.raw 2 0x1f7f5fd 21 0x12d021e37143401270a2408210a1f021d02183711]⟩,⟨2,0x3a128881ae3f192a0aa4c,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,0x1100629f65ab315b47716,0x110201000111,[.raw 2 0x35fdfd5 8 0x131020134020304]⟩,⟨2,0x3da8b70b92679d9867ca4,0x110120001110,[.raw 2 0x35dff57 25 0x53705360a35052f052e1424021f041d04181413012d020604]⟩,⟨2,0x3e3f78c7e85f17baa4062,0x110010000112,[.raw 2 0x35f7fd7 8 0x13002013a020304]⟩,⟨2,0x1fc4901fb6dc1740b8146,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x5a1cd5fb125d7fe93c0c,0x1001210111000,[.raw 2 0x1f7757f 8 0x134020304013102]⟩,⟨2,0x8bacedab7d766c41df610,0x1010010201110,[.raw 2 0x1df7f57 10 0x13b02013a012c012b06]⟩,⟨2,0x18ddb4404f0b6eae10f36,0x110101201110,[.raw 2 0x35ddf57 29 0x193b0a370a310f2f142e14240220081d04130412021128062819012d02]⟩,⟨2,0x4add214920b0588971766,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x11124be4ca5236b299a3c,0x210100101100,[.raw 2 0x3ddf75f 21 0x12e020537053505340a330a30021d061902110f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8519.length) := [(0x1ff46743e793249187a86c,2,29),(0x14092502abdd2d5be44ba6,3,40),(0x108bfd40733f145bc24178,14,29),(0x263bd89b5326decc4310de,14,53),(0xdb8c0392e039c6e22c78,17,17),(0x2e36cbeafe1c8b9e5172,17,39),(0x293c51cd8d22dde1143040,17,47),(0xdaab7de3a1e702f74c00c,17,53),(0x1610388399994d20fdb86c,17,56),(0x6fd0703c3ed0f9157395a,18,52),(0x232a29c11e27062306f62,19,56),(0xb12b5bd358127c8959fde,20,57),(0x9087ef56092a64ef1643c,21,36),(0xa7a35e60710d92e4ae420,21,53),(0x392cb1e64e7d6f57da4540,22,36),(0x64602b3d3bbb12958ad6,22,53),(0x4cdc2cf484962fcd953d0,23,29),(0xc0ec0dd4e530f1473de8a,23,57),(0x119988108886e633d3b1e,23,58),(0x62a37c5d4e93e2e8cc3d0,24,29),(0x14a73180e395ddb025b18,24,39),(0x11985cd45603877f88ff0,24,46),(0x3d715294f9f27b85da1fa,24,47),(0x1ab41b0d553da9d18e18ae,24,59),(0xbd9687308d5f8e55e6078,25,25),(0x73bcaaf82c7fd0cfe5044,25,29),(0x11a9be7c9dd1342ce593c,25,47),(0x120878c2d2732a6dbb0f2,25,56),(0x1272a95bfbd285ec6702da,25,58),(0x12e0d948ce41297f0815f6,25,59),(0x93acdd363692fb8c202fc,26,29),(0x300ea70c76264c4ab1bd20,26,53),(0x1994813ac96eb3ab27b73e,26,59),(0xf2ab61733b1c6fa347050,29,32),(0x117fa001d4d780f51d261c,29,33),(0xbe9002fde394a5071c9fc,29,45),(0x10991180480b6c524fc39a,29,48),(0x113fb937fbb2385201db62,29,55),(0x2b42808af439284094c500,31,57),(0x105f6e79b143dd643736f4,32,36),(0xccf67d52bff130ec1cf36,32,47),(0x9d6a4bd3356d9391e8fa0,32,52),(0x1ebc5c63572c424fc5eacc,32,55),(0x36f150ef39c506029f475e,32,59),(0x89b8277927831dc3e7dc54,33,36),(0x197d4626cd91c5023a92,33,39),(0x1faaf7d0b7aa30a7fb227e,33,46),(0x27da4f6365389ddf8d7050,33,53),(0xab156fc7f754678baa636,33,59),(0xb600029ff9ed310c5804e,36,38),(0x46d33b830ab2ee2e1f7ea,36,39),(0x2dc00823af72d707fc904,36,40),(0x31e1bc37b545002fe4614,36,42),(0x4744bb0171d0564ae558,38,47),(0x335e6157c5a418d8b26ec,39,49),(0x1c14e98ef34014ba84606,39,51),(0x390a1a3e43318663bf8d4,39,55),(0x14a72c4afade0ac85d195,39,56),(0x4eccd358f4dbcddcd39,40,40),(0x5798b1c04fc3c0c8b5a5,40,45),(0x58619c70ad0a372e26f5,40,46),(0x132fe434e7f74d6bdb2c4,42,53),(0x616169340bfdb6771c15a,43,43),(0x27cdbff7aa7bbb1b790898,43,46),(0x1804d53e885ac279dc1be5,45,46),(0x597ef4974b9055b4502171,47,50),(0x35737091b9cc956897e4ea,48,59),(0x18c6c5702997894205b477,51,51),(0x284e78a333064b71059c3,52,58),(0x13a1108d1f976ed3e544f3,53,56),(0x1e391c62c20c1ac7d20f5b,54,57),(0x165c03c2d4a59cdd8de703,57,57),(0x233265600148ac4bccbe45,59,59)]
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
theorem conclusion : AffineWireTree.Solves t8519 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8519

namespace W113Vega13.C00.N8520
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8520
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8520.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x5668366781511c0aa80a2,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0x500c2473abb84b56696a,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,0x27223f8e01a874169c298,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020131020304]⟩,⟨2,0x23c9300c6e440d559bdf0,0x110100201110,[.raw 2 0x35dff57 10 0x12e020104012d020604]⟩,⟨2,0xe1d4db8ea4935f599af8,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x336ea68bfe0858622d114,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012b020604]⟩,⟨2,0x607ea7ea183b9870a8fc,0x1011010000112,[.raw 2 0x1d77fd7 12 0x13202013b02240223020308]⟩,⟨2,0x6f9663edc68180a62f74e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x13d4eab3181ac8a67cc7c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x13d039675063f76ee91f8,0x110021000111,[.raw 2 0x35fdfd5 10 0x1300206040134020304]⟩,⟨2,0x8f70ea63f4999b6f3da8,0x11010000211,[.raw 2 0x3d77ff5 10 0x13902012b020c020606]⟩,⟨2,0x67929c5b4c726ad369764,0x11010000112,[.raw 2 0x3d77fd7 10 0x1390201330224022306]⟩,⟨2,0x879b9c9b82e78771c0a1c,0x1002010101110,[.raw 2 0x1ff7757 10 0x12f020c04013b020a04]⟩,⟨2,0x2283581e82cd59285e3ec,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,0x49343f04083b838d53ba,0x110201000111,[.raw 2 0x35fdfd5 8 0x131020134020304]⟩,⟨2,0x444076e9d687155b0b3c,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩,⟨2,0x5df0a1b1699ba9708528,0x1100100111200,[.raw 2 0x17df57f 10 0x12b020c040139020604]⟩,⟨2,0x1f09ad7db5be9d42d3c64,0x110101201100,[.raw 2 0x35ddf5f 25 0x12e020604053805350534052d0a22021d021a06190a031413]⟩,⟨2,0x3e5409600a5ea465f208,0x1210100101100,[.raw 2 0x1ddf75f 29 0x12e020c04143b0a370a360535052f0a2b0221021f0a190218040d1e17]⟩,⟨2,0x4bfd1c150ef35a16980c,0x1110100201100,[.raw 2 0x15dff5f 19 0x12e020c040530052f0220021d041902170a0d]⟩,⟨2,0x229d010743d2bab3f0f22,0x112101010001,[.raw 2 0x35dddfd 10 0x13b020a04012f020c04]⟩,⟨2,0x1c23ec647c7468a3630a,0x100101111002,[.raw 2 0x37dd57f 12 0x13b02240223020308013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8520.length) := [(0x1c4b6665ded07fe89a2fe,3,38),(0x3f06fc14dee489ca921bc,3,40),(0x31cf617b7d6ef4d9abdd6,12,39),(0x3ad73e8cc251e49cd1854,13,29),(0x31026b4a590c64fdaed70,14,29),(0x9ec8a3ea6ea3f194dc30,14,36),(0x582525c792b931b12910,17,20),(0x872f7abc5b9dd2073ad5c,17,36),(0xca073abcb5a6785314bc2,17,47),(0xa341a1b9175ad6452afee,17,53),(0x261f472a6d904d85e2590,19,50),(0x2746a5661b822f03269b4,20,32),(0x8c9458e5527cf868735d4,20,49),(0x47490a6af09099eedfff2,20,53),(0x1510e395fadd0ebf8558a,20,59),(0xd1b0d705d9398961bd698,21,36),(0x41caed090bea508d9dc2,21,55),(0x7103e577608b3709a23a2,22,57),(0x280deccfc930eb008c1e0,22,59),(0x1348a9a73f1217a7d8d9e,23,58),(0x5ba6cd8889425109d6870,24,25),(0x559619ab09abef5713ea,24,39),(0x1a9bce9b2ab367afaec7d8,24,46),(0xc88de7a2eead74db2fa94,24,47),(0x48a54e2658409f7250d36,24,58),(0x16f388ee65d93feaf5c40,25,25),(0x65e8d56ac4f5e53635cb8,25,29),(0x12548032ac484793061fec,25,32),(0x20cf8e45cca6d4f7e030,25,38),(0x849c141c500f935a6c0f4,25,52),(0x49f00add6f4c5efe920a0,25,57),(0x7e0389097e4f175fdb9ae,25,58),(0x49c1633a242473f688d50,25,59),(0x142dc0c7c441213e10db3a,26,53),(0xf0b721fb504dfe531b214,28,36),(0xee3d6a149e6d7fe04286c,29,32),(0x17820b28a141d6affcc91c,29,36),(0xfff3956b1b097763134e,29,48),(0xd859b8a5602d5c4048c3c,29,50),(0x407a5ce5ecbc4f27f8bb6,29,52),(0xdad3d25ee098b16a66d9e,29,53),(0x2b2b5de4e4b01e546e9812,29,59),(0x7ce9f757f27a9a6bf009a,30,57),(0x21361c4c591328d9b7d80,31,46),(0x705da511004884fb856ae,31,57),(0x4eed1d237322427a47f8,32,32),(0xd0ca9ed7fb640483198a,32,39),(0x2c7dfe2c1d840f84c817a2,32,46),(0x42f41343a10a5e3384bb04,33,36),(0x8c380ddd1c17c59a761ae,33,46),(0x215a2eb0d51614b3afa024,33,53),(0x79778d33b7feec80926,33,55),(0x943258a92b6bf6248dec6,36,38),(0x64ce1d9d5440546a36d8,36,39),(0x33f34ff8c8bd5f887aeb2,36,42),(0x202d86d7ab42484bff86b,38,53),(0x837c065eed69b4a32350,39,49),(0x1f671b95b66aedf9c6495,39,50),(0x21f4ec886e8c4a89c370d,39,55),(0x6b9a6bb14913a0d2c45c,39,58),(0x3db315bfbaf121687502a,39,59),(0x134a7c4067e797ae7953,40,40),(0x38b2199f50e424567195,40,45),(0x558b9409251dab8665b6,40,46),(0xa719d9050b020a7f0ebb,40,59),(0x1e2b0805be8325743075f,42,53),(0x4916feef60b982515479,42,57),(0x189b0647bc30e14da11397,47,50),(0xd07628e31ca11addcb0a3,55,55),(0xe6621d5b9cdd626bd283e,56,57)]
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
theorem conclusion : AffineWireTree.Solves t8520 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8520

namespace W113Vega13.C00.N8521
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8521
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8521.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5f8d94e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xef557f0,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0x201ca74,0x110101201110,[.raw 2 0x35ddf57 25 0xa3905370a31052f052e0220021d0219021602140f15012d02]⟩,⟨2,0x65778bc,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012b020604]⟩,⟨2,0x28ad8fa,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2d9908f,0x110201000111,[.raw 2 0x35fdfd5 8 0x131020134020304]⟩,⟨2,0x149bbad,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,0x663438e,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩,⟨2,0x2e70830,0x110020000111,[.raw 2 0x35fffd5 10 0x1300201340206020306]⟩,⟨2,0x55440cd,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,0x105ec03,0x11010201110,[.raw 2 0x3d77f57 12 0x12f020a0401390131012d06]⟩,⟨2,0x7db94f8,0x1010201110,[.raw 2 0x3f77f57 12 0x12f0201390131012d020a08]⟩,⟨2,0x2522d8,0x1110101210001,[.raw 2 0x15dddfd 12 0x1390131012d020a08012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8521.length) := [(0x8e42d,0,0),(0x11cbd7,0,1),(0x11cc66,0,2),(0x11c9af,0,3),(0x11cc51,0,4),(0x11cb79,0,5),(0x11c9ed,0,6),(0x11c836,0,7),(0x11c972,0,8),(0x11ca1e,0,9),(0x11ca07,0,10),(0x11ca07,0,11),(0x11cb14,0,12),(0x8e320,1,1),(0x11ca9b,1,2),(0x11ce30,1,3),(0x11c6de,1,4),(0x11c7f6,1,5),(0x11cbc4,1,6),(0x11cb09,1,7),(0x11cd77,1,8),(0x11cc2f,1,9),(0x11cca8,1,10),(0x11cad0,1,11),(0x11cb73,1,12),(0x8e208,2,2),(0x11c799,2,3),(0x11c83d,2,4),(0x11cb26,2,5),(0x11c984,2,6),(0x11d0ef,2,7),(0x11c935,2,8),(0x11c896,2,9),(0x11c799,2,10),(0x11ca74,2,11),(0x11c70e,2,12),(0xd88670fe,2,53),(0x8e2fa,3,3),(0x11cc2b,3,4),(0x11ccb1,3,5),(0x11c8ae,3,6),(0x11cca7,3,7),(0x11c713,3,8),(0x11c805,3,9),(0x11c733,3,10),(0x11c9ea,3,11),(0x11c81e,3,12),(0x32e2f767,3,32),(0xeafeb72,3,36),(0x3d446e7,3,38),(0x3668e017,3,50),(0x2a0d23d4,3,52),(0x26ef2e87,3,53),(0x466fbf43,3,55),(0x8e3fb,4,4),(0x11c93a,4,5),(0x11caec,4,6),(0x11ccd5,4,7),(0x11cc81,4,8),(0x11cae5,4,9),(0x11caa3,4,10),(0x11caa2,4,11),(0x11c9d3,4,12),(0x8e46f,5,5),(0x11cb05,5,6),(0x11c993,5,7),(0x11cc1e,5,8),(0x11cb69,5,9),(0x11cbc0,5,10),(0x11ca47,5,11),(0x11cb4e,5,12),(0x8e4fe,6,6),(0x11cb00,6,7),(0x11c939,6,8),(0x11c981,6,9),(0x11c97b,6,10),(0x11ca6c,6,11),(0x11c970,6,12),(0xc991f182,6,36),(0x2435e5a,6,39),(0xa8d23b9a,6,50),(0xb8eaad3,6,53),(0x1e1e9ac8,6,54),(0x2e4489cb,6,55),(0x8e185,7,7),(0x11caef,7,8),(0x11cbf2,7,9),(0x11cd04,7,10),(0x11ca0a,7,11),(0x11cdc5,7,12),(0x8e3df,8,8),(0x11c8d1,8,9),(0x11c861,8,10),(0x11ca0f,8,11),(0x11c8fa,8,12),(0x8e49a,9,9),(0x11c8b8,9,10),(0x11ca2b,9,11),(0x11c8fd,9,12),(0x8e41e,10,10),(0x11ca6f,10,11),(0x11c838,10,12),(0x191b3a35,10,32),(0x63b7e4,10,40),(0xc8e6377a,10,45),(0x8e547,11,11),(0x11ca38,11,12),(0x8e429,12,12),(0x5dd1d8a6,12,36),(0x5e58ee0,12,46),(0x3b82daea,12,50),(0x3c6ba505,12,51),(0x33df01f3,12,55),(0xf34268b,17,36),(0x6a59636,20,55),(0xe8477e8,24,29),(0x30e48018,24,36),(0x86cf14,24,39),(0x298ad68e,24,46),(0xe9e5408,24,57),(0x4c0ae80,25,32),(0x139d3248,25,52),(0x5c128ac,25,55),(0x63df678,25,56),(0x1bbf9bd,27,29),(0x80bbf82,29,29),(0xdabe9f,29,32),(0x95104f,29,38),(0x1e1a1ff0,29,45),(0x744189d,29,48),(0x2eafa5a9,29,49),(0x17e26e9a,29,51),(0x43747568,29,55),(0x7706aa35,32,36),(0x257e14b,32,39),(0xe27fee0,32,46),(0x10740287,32,54),(0x2c9fd523,33,46),(0x43ee4365,36,46),(0x71629300,36,49),(0xf0e032ca,36,50),(0x72e8e16e,36,51),(0xc991d65b,36,55),(0x608fcf,39,45),(0x4d84a8,39,48),(0xf645f5,39,49),(0x3ea2542,39,50),(0x1f3a3651,45,53),(0x31736572,45,57),(0x764cd96,46,50),(0x15f7fb7e,46,51),(0x1d47f73e,46,53),(0x49358bf9,47,50),(0x24d6ae3a,47,52),(0x11885a17,47,53),(0x48019d6e,47,55),(0x217fea4d,47,56),(0x2ac91035,48,53),(0xd6bfb32,50,51),(0x406271fa,50,54),(0x42c80437,50,56),(0x11ab39b,50,57),(0x42325c20,51,53),(0x2942947d,53,55),(0x93d16fc,55,56),(0x30a9686e,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xfccc0,![28,-40,-30,22,-39,-18,9,38,25,8,7,5,-7]),(0x3f6e1cb,![4,-1,-1,3,4,0,-2,0,-3,-3,3,-2,-1]),(0x37a69,![2,21,-39,-34,1,17,-12,40,-21,-19,-28,-1,-26])]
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
theorem conclusion : AffineWireTree.Solves t8521 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8521

namespace W113Vega13.C00.N8524
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8524
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8524.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xffc975c,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0x851d28a,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012b020604]⟩,⟨2,0xe9cbe4,0x110020000111,[.raw 2 0x35fffd5 10 0x1300201340206020306]⟩,⟨2,0x178a76e,0x110021000111,[.raw 2 0x35fdfd5 10 0x1300206040134020304]⟩,⟨2,0x78aab48,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x4b95f5f,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,0x190e847,0x110201000111,[.raw 2 0x35fdfd5 8 0x131020134020304]⟩,⟨2,0x53bcdd1,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,0x3931475,0x1011200110,[.raw 2 0x3f75fd7 25 0x139021e3719350a2e012814241e230821021d02190a031e15]⟩,⟨2,0x37d504e,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0xa51ddc,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0xaaf571,0x210100101100,[.raw 2 0x3ddf75f 25 0x12e020f390f3505341e330f300a2b0a24021d0a19080d2815]⟩,⟨2,0x25a7e13,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩,⟨2,0x31e35e6,0x1110100211001,[.raw 2 0x15dfd7d 25 0x1e3719350a2e012814241e230821021d02190a031e15013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8524.length) := [(0x797de,0,0),(0xf35de,0,1),(0xf38f0,0,2),(0xf3428,0,3),(0xf3154,0,4),(0xf3031,0,5),(0xf377c,0,6),(0xf32b3,0,7),(0xf3b01,0,8),(0xf3872,0,9),(0xf3164,0,10),(0xf3175,0,11),(0xf3742,0,12),(0x65e83175,0,53),(0x798d7,1,1),(0xf3034,1,2),(0xf3244,1,3),(0xf2f88,1,4),(0xf345f,1,5),(0xf3124,1,6),(0xf397f,1,7),(0xf3407,1,8),(0xf3558,1,9),(0xf35e6,1,10),(0xf3467,1,11),(0xf3002,1,12),(0x79700,2,2),(0xf3320,2,3),(0xf2e03,2,4),(0xf33e7,2,5),(0xf300b,2,6),(0xf3c56,2,7),(0xf342f,2,8),(0xf337c,2,9),(0xf367b,2,10),(0xf349c,2,11),(0xf2e5a,2,12),(0x15984bea5,2,53),(0x79ccc,3,3),(0xf386f,3,4),(0xf318f,3,5),(0xf382d,3,6),(0xf3158,3,7),(0xf35d4,3,8),(0xf2feb,3,9),(0xf324b,3,10),(0xf35e6,3,11),(0xf37d4,3,12),(0x235655c6,3,32),(0x37672fc,3,38),(0x58c3696,3,46),(0x40fde5bd,3,50),(0x362d5748,3,54),(0x3a07a03d,3,56),(0x79a74,4,4),(0xf3233,4,5),(0xf36a4,4,6),(0xf3675,4,7),(0xf3654,4,8),(0xf3444,4,9),(0xf33cb,4,10),(0xf3770,4,11),(0xf3686,4,12),(0x79a97,5,5),(0xf330d,5,6),(0xf347a,5,7),(0xf33da,5,8),(0xf37ea,5,9),(0xf34af,5,10),(0xf3432,5,11),(0xf3396,5,12),(0x79a9d,6,6),(0xf34c5,6,7),(0xf336d,6,8),(0xf2ec5,6,9),(0xf3437,6,10),(0xf3666,6,11),(0xf344c,6,12),(0x2751c307,6,29),(0x945e8e4e,6,36),(0x7968e,7,7),(0xf3329,7,8),(0xf3452,7,9),(0xf324c,7,10),(0xf30b5,7,11),(0xf35e8,7,12),(0x798b5,8,8),(0xf2d2b,8,9),(0xf33fe,8,10),(0xf3373,8,11),(0xf32bc,8,12),(0x798fc,9,9),(0xf3609,9,10),(0xf3312,9,11),(0xf2f7d,9,12),(0x799d9,10,10),(0xf333d,10,11),(0xf3469,10,12),(0x77f8605,10,49),(0xe7eec6f,10,51),(0x4843ec23,10,54),(0x79aaa,11,11),(0xf36b0,11,12),(0x799e6,12,12),(0x5aee44f,13,53),(0x5c96f5d,14,36),(0xbbcccf,18,53),(0xca8f96,20,48),(0xbf642de,20,51),(0x1d0ad97,22,50),(0x2c9e8ed4,24,46),(0xa4aa6d9,25,32),(0x6d19c93,25,50),(0x1d766e,25,53),(0x294c62c,25,56),(0x6595bd6,26,53),(0x291ab55,29,29),(0x15058ce1,29,31),(0x166968bd,29,32),(0x6df2798,29,33),(0x42d1255,29,44),(0x1a8e9f7c,29,48),(0x1a1ee3ce,29,50),(0x2ad9b630,29,51),(0x20fc1b84,29,56),(0x1ef93584,29,57),(0xb51d0f5,30,53),(0x1dd7da27,31,46),(0x1c64e8ac,31,53),(0xbbea6845,32,36),(0x18649ea,32,39),(0x3adfa88d,32,46),(0x1f4360fc,32,47),(0x34927c9,32,53),(0x17721fa9,32,55),(0x1eda10b4,33,46),(0x30dc73c,33,53),(0x13b2bef,33,55),(0x202c4f03,35,53),(0x44644247,35,55),(0x372c2efb,36,49),(0x9b691931,36,50),(0x55a928d7,36,51),(0x26a44fda,36,56),(0x8f4706f2,36,57),(0x90d1e9,39,48),(0xdcbaee,39,50),(0x35ba33b5,43,53),(0x135ca680,45,55),(0x7b9c76e,46,47),(0x623b3df,46,48),(0x5b20c797,46,50),(0x41451ac0,46,51),(0x8cc276f,46,57),(0x3a184aef,47,50),(0x395c6eea,48,55),(0x35b40d4b,49,50),(0x699d7d0,50,54),(0x12d35222,50,55),(0x143b03cf,53,57),(0x10801059,55,55),(0x33b13063,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1d05703,![1,2,2,-1,4,2,0,-4,-4,-2,0,0,1]),(0x3fdd3,![7,24,25,-8,35,18,-4,-40,-36,-20,-2,-5,6]),(0x3fcdb1d,![2,-2,-3,2,2,1,0,2,-3,-1,4,-1,-1]),(0x132c9d,![24,-6,8,10,-30,-28,8,23,40,-5,-7,-14,-5]),(0xac04f,![40,-19,-37,4,-1,10,-21,27,-26,-28,13,10,-25]),(0x9555a,![0,18,17,-40,-31,14,-27,11,-10,26,9,-18,-25])]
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
theorem conclusion : AffineWireTree.Solves t8524 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8524

namespace W113Vega13.C00.N8525
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8525
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8525.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x5a691490f5d03ea453ae,0x110100001112,[.raw 2 0x35dff57 12 0x1390131012f06012d020604]⟩,⟨2,0x28777f121eab6e3ae715a,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0x12cd9d4846342c145ab56,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012b020604]⟩,⟨2,0x757728870148741c965c,0x1011011000211,[.raw 2 0x1d75ff5 8 0x132020604012b02]⟩,⟨2,0x48a72c74b67a38703a1a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2b79bb7d276529b6f04c,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x35f50232b4c52d6320372,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2975debe6c590edc42c92,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020131020304]⟩,⟨2,0x8634bf3618c5cf71f4c2,0x1001010111200,[.raw 2 0x1f7757f 8 0x138020304013102]⟩,⟨2,0xc52334984fff6581b6d0,0x110201000111,[.raw 2 0x35fdfd5 8 0x131020134020304]⟩,⟨2,0xe423b96a920ffc36e76c,0x110021000111,[.raw 2 0x35fdfd5 10 0x1300206040134020304]⟩,⟨2,0x2d32132e19df63fbea634,0x1001010201110,[.raw 2 0x1f77f57 25 0x12f020c04053905370531052e052d0a2c0a24062004190f13]⟩,⟨2,0x95beb31370469b1050e6,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380224020306012c02]⟩,⟨2,0x9c5bd7e2c434aec67cbc,0x1010101120,[.raw 2 0x3f7775f 21 0x12f020539053505310a240220041d0419140c0f11]⟩,⟨2,0x62a4e460083faa8c34c4,0x1010102110,[.raw 2 0x3f777d7 8 0x12f020139020604]⟩,⟨2,0x2eacf0017e83320ceb48,0x1010100112,[.raw 2 0x3f777d7 12 0x131012f012d060139020604]⟩,⟨2,0x7268c97fe2853b0aca04,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x21c01e4be44ad9c812c6,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩,⟨2,0x75d614f9a942d6386572,0x1110201011001,[.raw 2 0x15fdd7d 12 0x13902060401340131012f06]⟩,⟨2,0x5cc16c3176f1e1ae9358,0x1110100011002,[.raw 2 0x15dfd7f 12 0x139020131012f012d020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8525.length) := [(0x21748590240548f2bdbb8,6,40),(0x5a748d50f91188bdaea8,14,36),(0x10c9325cc4db9549fee9c,14,53),(0x2c8d420982ec79f1fbbdc,17,29),(0x23314ad7c3cf50a126060,17,36),(0x991ac7a5acaecd37661c6,17,53),(0xa7e72d51cbacc0d8c628,17,55),(0x22157b6f65f30cb041540,20,47),(0x2e83114d9178562bf2e54,21,36),(0x1640ac3f0ae826a284406,21,47),(0x3ade63fa049184758ff14,22,36),(0xa0490cc5d9f49342bf44,22,57),(0x24166952b6642d9ef0c44,23,36),(0x27525808fd2d19dcaca26,23,46),(0x1323ba6526cac34fff3c,24,29),(0x4d86d7773c7c7f526ce6,24,39),(0xf4507266b2f4e65327a9c,24,46),(0x1618307a12dc6dc5ce6d0,24,57),(0x12f7ad25cd0103f3187c,25,25),(0xfcd96ef4f832279624cc,25,29),(0x2ad42e448f328940f2894,25,32),(0x44f05f7b741e4bf2e818,25,35),(0xef50242dcc9cb7e62bd6,25,50),(0x527116a84707a298aef40,25,55),(0x19f7963f1fa72564947fc8,25,56),(0x3e62bb1ca5bf6a34ba26c,26,53),(0x15c2dd0d837b5a0f42f60,29,29),(0x2bf1e2cf90f273397974,29,38),(0xad20b6c10880d2e536e,29,39),(0x245cbf87df186fc2e111c,29,50),(0x16f5391c4b9938360ef88,29,56),(0x31f932876dde30437068,30,50),(0x3069ce5c2ddbbe812b74,31,39),(0x4800e80bcd2fa77fa250c,31,50),(0x106300e7141b67320f770,32,32),(0xe6f6f15e4db102f6c866a,32,46),(0x45e99d3dd33193af73f4e,32,47),(0x21a46ac5862c94960b760,32,57),(0x1194bb728fe6f146634c8c,33,36),(0x8a548664a8f222beae38,33,46),(0x78d52bbafffd3e22ca282,33,53),(0x4f876abd6f48a7cb2f376,33,55),(0x1dcdb906d80130385e7bc,36,38),(0x1a46f282d7f09209322,36,39),(0xd52325d99b23cd454b874,36,51),(0x1cc9782a2c8c5803a829,38,47),(0x118e53ebbe9396e7078,39,48),(0xb41e676df942794974df,39,49),(0x38b4c5d4750c0b85ed19,39,50),(0x12c0d7af0451c9fd6ba4,39,51),(0x158a8ab9280db0df27426,39,56),(0x2ef4702c74f7649cbc9,40,40),(0x55b015c720af452bfbc7,40,44),(0xd506f8685896d1bc8d8a,40,57),(0x86461a9a6ef2cda78d51,41,47),(0x7a95bc0972f8b551ddaf2,44,44),(0x1375fc199baf15b62afc3c,45,46),(0x2eab96f6d4e76c6dafa66,45,57),(0xb36acf5514a6eaa68f982,46,48),(0xa5f5c9acd4ab4d3bd7cf6,46,56),(0x4768c7ed37d7ac0fe3ee2,47,52),(0x7d563648a9ac58cce80a8,47,53),(0xa41755bcfa72df6d67024,47,56),(0xadddd1b0d44cf34d1f3ea,49,49),(0xced9f4696016ce4672c6c,49,53),(0x962678409c9066053bdc2,50,54),(0x99307edc580e460876e9c,50,57),(0x94f150c826c65b64de93,51,52),(0x5ca14234022e214cedb86,53,53),(0xa565774f7887a57d0e0a2,55,56),(0x1673cc4cc4076da3372eb1,56,57)]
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
theorem conclusion : AffineWireTree.Solves t8525 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8525

namespace W113Vega13.C00.N8526
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8526.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xd16311f4fe519923e0,0x110020000111,[.raw 2 0x35fffd5 10 0x1300201340206020306]⟩,⟨2,0x1c3e0689a7c6931b484,0x110021000111,[.raw 2 0x35fdfd5 10 0x1300206040134020304]⟩,⟨2,0x48707873d9bb38f7652,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0x17a1f936bd4930c8a44,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012b020604]⟩,⟨2,0x120a33df917f86835e,0x1011011000211,[.raw 2 0x1d75ff5 8 0x132020604012b02]⟩,⟨2,0x13760d09718feb4a210,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x2898d247ad9d0978436,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x7349b1820a4a87ab80,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xff194cc05f59f73414,0x100100211100,[.raw 2 0x37dfd5f 14 0x12b02013801340132022302060a]⟩,⟨2,0x14b8ddf65e30bf6900,0x110101201110,[.raw 2 0x35ddf57 29 0xf380a350f310a2f1e2e012708210a2010190414021302113719012d02]⟩,⟨2,0x1deb23f575d1c7b63f2,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020131020304]⟩,⟨2,0xfe0b76ef142660eae,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,0x64c9b6a3e82093daae,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12d020f380a350f310a2f1e2e012708210a2010190414021302113719]⟩,⟨2,0x42973b406ef3b3ad50,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13801340132022302060a012b02]⟩,⟨2,0x13177b449dd82b7aaf4,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x22513915284d7fd39e,0x110021001111,[.raw 2 0x35fdf55 10 0x1300206020306013402]⟩,⟨2,0x23efcd7addcf09e6a80,0x1001010201110,[.raw 2 0x1f77f57 29 0x12f020c0419380f370a310f301e2d0a250a241420021d0619020d2d17]⟩,⟨2,0xb94c2486630a6e02ea,0x1011010000112,[.raw 2 0x1d77fd7 12 0x132020138012d012b020608]⟩,⟨2,0x4cba4b225319975c68,0x1001210110100,[.raw 2 0x1f775df 21 0xa3405320531052b022002190418020e0f11013802]⟩,⟨2,0x18cb093e5a7082d1756,0x1001210111000,[.raw 2 0x1f7757f 8 0x134020304013102]⟩,⟨2,0x1065d1b9dee364a176,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x647fd5e6289a75abda,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8526.length) := [(0x199daaff4e743b63d9e,6,39),(0x48e72da6e35999f69d0,14,29),(0xa1677eec94e6195a484,14,53),(0x2cf15e6570e89ee9d7c,15,32),(0x1fac9ac9cfdbdd1f40,15,47),(0xfd05a7dd9962793228,17,17),(0x192dabb818467fefb20,17,25),(0x1023f494c30062db7e8,17,29),(0x69569f71473af9e5f28,17,49),(0x6192769a3b4dd95cfa0,17,52),(0x61d0d51b6f6ac4a56a6,17,53),(0x1c7ac4ba66b34401a30,18,53),(0x97e647d4f64e2760f8,20,24),(0x23ada8a6332c4d84268,20,32),(0x3cfe4845a080e276990,20,50),(0x2992b8c73219e5e6cb0,21,25),(0x461ce1075a8ecde350,21,29),(0x2125c2d83a0f2bd2bc6,21,47),(0x10ae6c19da2bc8cd550,22,25),(0x6d8c4c66316a8bed52a,22,52),(0x3d4ee8c48a3927d4fa2,23,50),(0x82c5299f3e8eda15172,23,56),(0x258e4cadcd9ad1d81c,24,38),(0xadd1637b705ca45cb4,24,39),(0x15fb17850084575b6b0,24,46),(0xcc7c43a534db8ebe70,24,50),(0x203afdfd979047d451a,24,55),(0x306d4593b92199017ac,25,25),(0x4917200d5c91d328034,25,29),(0x115032b60c3279b722c,25,32),(0x247650baf0f598cc9dc,25,35),(0x1d549522b8cbf4a076,25,50),(0x2f55d764aa4a6bf2b36,25,55),(0x788d11411b4cddf474,26,29),(0xeca9463453addd50c0,26,32),(0xe9c75815ec8bf80ec0,26,50),(0x124532ac4ea367ff6114,26,53),(0x773c9d41d2a35fa9156,26,55),(0xf30838c5735e835628,28,52),(0xf33ed4219aed016380,29,29),(0x9aca50fe20c5fdafd4,29,33),(0x63eee1bbeecbf8c4f6,29,51),(0x22814e64f83e6ce9f8,29,55),(0x197792818bee414d4ee,30,50),(0xa2234395e3689dee420,31,50),(0x8a1c7282fdcbc06c982,31,56),(0x3aaff62fd0751e32734,32,32),(0x11a288b309c42440dc6,32,47),(0x13e5c7b94d51b1a4f54,33,35),(0x5aa91265cd885a2fd24,33,46),(0x5307f1b941555a0b3aa,33,53),(0x6fd79786f67f8c66522,33,55),(0xb8b6cdc40d58e37f792,33,56),(0x2eb05db8c80f4a8806,36,39),(0x85b68604037bd2ae43,38,45),(0x885466ad6abe04300c,38,52),(0x2dd285c8fb4db7468dd,38,56),(0xe9a57c52cb8ba8133e,39,48),(0x4dc6018bbaa46f9b68,39,49),(0x1459ca297f5b4bb3fb,39,51),(0x1a3c74c47c9b4d89e14,40,45),(0x44f011843d862f9704,40,50),(0x17d82c39eced0ee80d,40,56),(0x13ea96f62fb250cbb8,41,47),(0x61e82709e78c73f62f,41,50),(0x2450c1a0f901186d2f,42,47),(0x648c39ec1a44118cc4,42,53),(0x75f463c95e83fb2abd7,46,48),(0x8c4a2e4f7e03d599ba,47,55),(0x35f8bff904f50b1ed83,49,49)]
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
theorem conclusion : AffineWireTree.Solves t8526 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8526

namespace W113Vega13.C00.N8531
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8531
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8531.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xf84362899b5b0b197d0,0x1000210101100,[.raw 2 0x1ff775f 22 0x13902012a01290128012701261421461d141a01af11]⟩,⟨2,0x53839c956b463adf494,0x1000120101100,[.raw 2 0x1fdf75f 17 0x139020530052f0220021d0217040d0a0d]⟩,⟨2,0x437d5aaff3fa94db7c0,0x200100110100,[.raw 2 0x3fdf5df 10 0x13602012c020c020306]⟩,⟨2,0x161bc5478a7c2d1bd2c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x167f1d67534a7a9cc26,0x1200100110100,[.raw 2 0x1fdf5df 10 0x136020c04012c020304]⟩,⟨2,0xe52c66b6185d2d677c,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020131020304]⟩,⟨2,0x2ae44875cc6a7a7b446,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,0x92854222cbcacdfd54,0x1001010111200,[.raw 2 0x1f7757f 6 0x13702013102]⟩,⟨2,0x37b42fa152366bab41e,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x1896a578ff4e506554c,0x110010000112,[.raw 2 0x35f7fd7 10 0x130020135020c020306]⟩,⟨2,0x590aac843dc493544,0x110100201110,[.raw 2 0x35dff57 10 0x12e020104012d020604]⟩,⟨2,0x98b60c9a81c67a3e9a,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0x11a90af6730cb90b548,0x110101201110,[.raw 2 0x35ddf57 27 0x5380531052f0a2e012714241e230621041d02190a031e17012d02]⟩,⟨2,0xbc85388d63e0677a4,0x1001101111002,[.raw 2 0x1f5d57f 10 0x135020c020306013002]⟩,⟨2,0x39af8e38f29abe611ba,0x1011010001211,[.raw 2 0x1d77f75 10 0x1320203040136020604]⟩,⟨2,0xebe9da543d43c8cfb6,0x100100110200,[.raw 2 0x37df5ff 10 0x1360201320206020306]⟩,⟨2,0x99d15ba83103c2973c,0x110201000111,[.raw 2 0x35fdfd5 8 0x131020134020304]⟩,⟨2,0x79c45deeaa57266fbc,0x110201001111,[.raw 2 0x35fdf55 8 0x131020304013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8531.length) := [(0x4bf5a81fa4583f6c6f4,3,38),(0x281f1a0a2ab2353a956,3,40),(0x6ca0f1305b080685320,12,17),(0xa5903e01e4b2b424c4,12,38),(0xa588abdf796fb17b58,13,51),(0x2ddca9ba5412cc7888,14,39),(0x2553b80ff16143b55c8,14,50),(0x2e343fc0164d95232c0,14,51),(0x127e0ee02121925536ac,15,35),(0x6464e7396a350d34e68,15,46),(0x95b9c98592f403124c,16,45),(0x9c4e99fff755db45ac6,16,48),(0x1b6c54200717e681e60,16,50),(0x75b7dc27a6d1835823c,16,51),(0x1f53480ea99886a154a,16,56),(0xa95ea0a86290858e1ec,18,50),(0x6d8657a9fe4aa9ff496,19,43),(0x63872822866aeda4e02,19,47),(0xbef158017917f567b7a,19,56),(0x8e087b024ec516dcf8,20,46),(0xd9ee077ca9a1e911f90,20,47),(0xa58670deac86d9081d2,21,57),(0xbc03fe20b05a415e0dc,22,33),(0x137bc99715a89e2844e2,22,45),(0x610fb3c3a45c2e3068,22,50),(0x183078f6caae1cabe7ec,24,35),(0xca5b8728f7b95d1158c,24,46),(0x631d4b4b00dcfda158,24,50),(0x1330b1d5b0d4cfd18a24,24,57),(0x50de2ecf6ce785155c,25,32),(0x97b300ebc5b45fddac0,25,45),(0x36e1ea5a78528f5fb06,25,53),(0x320ba9bfd9e6063b4c6,26,47),(0x253bb07abcf9473e088,26,56),(0x7df3e1e173f7ac92b6,27,46),(0xce5453a465bbaa7846,27,57),(0x1f416112674ff00f39a,28,46),(0x6f8f993980d7ac255c2,28,47),(0xacf9ec5acd1c1db1854,29,29),(0x8acef73f2a25dca6bdc,29,35),(0x21cca0d7b8ef1244780e,29,46),(0x5d0502b7d4bfa28ba3a,29,47),(0x1b762f45f3758045ac28,29,53),(0x12dda70e8c84e3bb2f84,30,56),(0x4eace731cfdab0351fa,31,48),(0x1e915a5dd9ff885d9fc,31,57),(0x9d84d53966e44103e72,32,46),(0x2d80cf18d12657fd3c8,33,33),(0x98f7ff51222caa0d63a,33,46),(0x4dcb42e149c3dc14394,33,47),(0xf9a208b0318844afc,35,40),(0x2707c5f16d1f82c55f4,35,41),(0xea94c30232bcb89eb96,36,53),(0x39a44df1b949fe31f3,38,47),(0x795b5f7e71e34485fb,39,47),(0x1f40e7ed882282915b9,39,48),(0x796d84ac49c3a80cca,39,50),(0x1e34b7a26f38414287,39,51),(0x1246044d3c5b9c98bfd,39,56),(0xa8652b6e0ae5327ba,40,48),(0x277377a1aa6e6655b29,40,57),(0x1a2efa590bde6f06d31,41,46),(0xe5d4dd4abd15c49ee0,41,47),(0x26fd8fe5f335bdd9bb0,41,56),(0xcb12685dea088967b1,42,46),(0xf5bb35c69e2953f715,42,47),(0x3c0bc29056bdc0619b,42,48),(0x17663839a2c72407f0e,42,50),(0x2f2eb03b59366da0b5,42,56),(0x1302d99a6e09bd6876,42,57),(0x15461e045c4c90026fcd,44,44),(0x70acbcbf26cb9f3c4df,48,57),(0x8672426569003dad853,51,51),(0x1a84fcb6b214c5c6b090,57,57)]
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
theorem conclusion : AffineWireTree.Solves t8531 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8531

namespace W113Vega13.C00.N8532
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8532
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8532.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2ec3319b46ada7626e20,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1bd3b32bfec4b28be9a0,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0x1405612b33de3e7d4c40,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x29e6e1112f95afe5edf0,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f020c040139022404]⟩,⟨2,0xc30100d29025db06940,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0xbd99f7058866ae7ef80,0x1000110121100,[.raw 2 0x1fd775f 8 0x137022404013902]⟩,⟨2,0xa37cb1fb38e52c52950,0x110101010021,[.raw 2 0x35dddfd 10 0x139022404012f020c04]⟩,⟨2,0x1148f6d40327798e1f20,0x110010000112,[.raw 2 0x35f7fd7 10 0x130020135020c020306]⟩,⟨2,0x5e0de2e0b50712ac370,0x110020000111,[.raw 2 0x35fffd5 10 0x1300201340206020306]⟩,⟨2,0xa665e8f6f22d8d2aa50,0x111001020011,[.raw 2 0x357dff5 8 0x139020137022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8532.length) := [(0xa7bfbabb9ee3cb50c680,3,14),(0x23b041cb1c37c7dc7e30,3,16),(0x2648d3dffd2bf5b9fb18,3,22),(0x2dbe8a01e71b4e3c0a0,3,24),(0x210b86f311d969b21ee8,3,26),(0x3981dbe91f00c38ee960,3,31),(0xfc3868304082629fec8,3,40),(0x1389c2eb969dcf9a67900,3,48),(0x6268a74c4bdaeca04c8c,3,51),(0x20bdbc4b4e119f9bfd090,3,55),(0xbd7930ce821ead8910,10,40),(0xa9658151e6c34ffb4c18,12,12),(0x56a51469f7acd5865bc0,12,26),(0x6f56d276f7f6f68b5890,12,33),(0x5f08ec31af1a37d8a708,12,43),(0x2c5bfcc113a7b06c1c5c0,12,48),(0x65ff5444724020aca78,13,51),(0x58266b9ae20f6295e7b8,14,36),(0x15d27acf48ec4d289ec,14,39),(0x13c1fb83e17a0fe77df8,16,47),(0xed108d793c11c9b588,16,51),(0x1e181b8d4a87a7c07bd4,16,56),(0x2da84927301bfa8a42b0,17,46),(0x3ddc4195ff86eb475a28,18,56),(0x1b1819305eac0aea0c18,22,46),(0x28b6a51aafd7bf95138,22,47),(0x47c357f7ed6d1fb33f38,22,56),(0x4e10c11955dce3309c20,24,35),(0xf037abbcd86d0d26aa78,24,36),(0x84d3d3fe95c658394f10,25,47),(0x22c4180ec1d1b4b14c70,25,52),(0x53bb5849a7d43a1aa3f8,25,56),(0x5d767e2a4dc02ee89456,26,46),(0x2e85b1dad82e8310e3a,27,46),(0x95fabc1c737d919f376,28,46),(0x15455f0f678a77bf3a10,29,29),(0x2a3e820d67e11851dfc,29,39),(0x7e734e1cf6a13700dd50,31,36),(0xde0cf35009da396d74e,31,46),(0x5fd02d4f6f70f4c8a678,31,47),(0x946f56eb5acb666ef64,31,56),(0x186beeb1d844ac6cb8740,32,36),(0x12692e1993d892c62c0,32,39),(0x1813401b15260519f6e2,32,46),(0x8d2da89ccba984c27f0,32,51),(0x35137742ada77a064c18,33,36),(0x190370a17072e642b8ee,33,46),(0x74b2f8eabe6414969d20,35,45),(0x11b80bffae5fff75a160,35,50),(0x146aa19c014d05c4fa30,35,51),(0x8c21c2c42b00eba7de0,36,38),(0x19c4efff76135ce3afbbc,36,50),(0x194fb1797b01c6efb1744,36,51),(0xcdd93c8c0631a80cbc8c,36,53),(0x5a917ff658f499bdab98,36,56),(0x36b25042a70f1d697a,38,39),(0xf38fb62df0eadc6688,38,44),(0x51b443a5a1a55f882a3,38,46),(0x3e4dcece3497a89c935,39,46),(0x509331e5f51aac69804,39,47),(0x57f0fbbf7b8efc9c3a0,39,48),(0xb28097b315ad637bc2e,39,50),(0x85339f9c89d607253c6,39,51),(0xbaff3c72a85d05db0a0,39,56),(0x1ffaf9d57930af8162,40,40),(0x29f82496cdc8aa699d8,40,50),(0xbaf0c569f72620a2a328,44,50),(0x46752c777d845f058f50,44,56),(0x431a98eacbc285b67782,45,45),(0x8f9eb6c0be011a51a64c,45,47),(0x9ea9c71a6e3ec36f1c70,46,46),(0x15303bf2958d404f082d4,46,47),(0x2196c1e909287a9b2f62,47,47),(0x360b016286dd19b8118c,47,48),(0x6a9ff9b2fc79d0769028,47,56),(0x5c09a53c22550ef28434,48,48),(0xe743c112dcf9f5e34448,48,49),(0x3d0d6c51e40bac8e40e6,48,56),(0x48cfc36f3f0d70309dc0,51,57),(0x189698655511fc379640,52,53),(0xbe7611bd1b5e5ceea00,54,57)]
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
theorem conclusion : AffineWireTree.Solves t8532 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8532

namespace W113Vega13.C00.N8539
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8539
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8539.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x20cf024ea9c72e3ec054c8,0x1000210100100,[.raw 2 0x1ff77df 17 0x13d02012801270a21181d0a1a46033c0d]⟩,⟨2,0x7bbd0a476cf1b2d1ea8ac,0x1000120100100,[.raw 2 0x1fdf7df 25 0x13d02053a053805351e2f052c01280c210220120d28032d15]⟩,⟨2,0xa191313923b2bfabd1e76,0x1000120101100,[.raw 2 0x1fdf75f 17 0x13b02053a0a2c0220021d021a040d0f0d]⟩,⟨2,0x33fcd6d52afb626dc7db74,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x95b2bf5f0d3fb7ab05662,0x100100210100,[.raw 2 0x37dfddf 14 0x13602013e0135012c020c04030a]⟩,⟨2,0x17d23138ef4da6a4a72e2,0x110020000111,[.raw 2 0x35fffd5 10 0x1300201340206020306]⟩,⟨2,0x21e09d40c774952097aad2,0x2010010100110,[.raw 2 0x3df77d7 6 0x13e02013302]⟩,⟨2,0x59730215627f618ea4e52,0x110010000112,[.raw 2 0x35f7fd7 10 0x130020135020c020306]⟩,⟨2,0x38f20362f1cd65d4daa16,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,0x5a508017d112f762f83e,0x1010020101110,[.raw 2 0x1dff757 19 0x13e020304013c013a0133012d022c0224020d]⟩,⟨2,0xb11875d10c3732db56e9c,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020131020304]⟩,⟨2,0xf549c36a21d32031292c0,0x1001010110200,[.raw 2 0x1f775ff 8 0x139020131020304]⟩,⟨2,0x974646c6cbab8c94732ea,0x1001010210001,[.raw 2 0x1f77dfd 10 0x12d02012e0206020106]⟩,⟨2,0x111616caa18eea07cadd38,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012b020604]⟩,⟨2,0x36ba7d9c93c2918e50d68,0x1011010001211,[.raw 2 0x1d77f75 10 0x1320203040136020604]⟩,⟨2,0x1074b470d8b8e6187f3e2,0x1011011000211,[.raw 2 0x1d75ff5 8 0x132020604012b02]⟩,⟨2,0xbeb711dc5e65e440b63c6,0x10210100110,[.raw 2 0x3df77d7 29 0x233e053d0a3b0f3a05380a35052f052e041f021e0c1d02142819013302]⟩,⟨2,0x159acfe7804b4afafe54c6,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,0xbef822df9e1073b1da750,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0x2e55f4ccdb192cc03b00c,0x1001210110000,[.raw 2 0x1f775ff 8 0x134020131020304]⟩,⟨2,0x18696e546ade266c573f2,0x11010200011,[.raw 2 0x3d77ff5 16 0x13e01380135020308012b020c020606]⟩,⟨2,0xe9e8f55898a377e989c6,0x11010201011,[.raw 2 0x3d77f75 16 0x13e013801350403080136020c020606]⟩,⟨2,0x3a162aeebafe004ff2698,0x100100110200,[.raw 2 0x37df5ff 10 0x1360201320206020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8539.length) := [(0xff4946ff26d90c3285bf6,3,38),(0xbd3efb6a13a22b6ca43f4,6,39),(0x66b076e970af4fb1e1426,6,40),(0x27e50bec1a11f2d2b39b6a,14,48),(0x46d9a7671daab103f97080,14,51),(0x274a9f2087d88f8cf5cab4,14,56),(0x1c5c2fcf64af2753c5760,17,25),(0x4b0c8c14f841c04fc1e2fa,18,43),(0x37c7a82cdbb57654eca100,18,51),(0x47647d9bb68e15709a9464,18,55),(0x34438b977e65ddf2e19ca,18,57),(0x10795d687e001e3e4b4996,19,55),(0x413fa997a439a87d4a257a,19,60),(0x31368f6141c69fe28c520,20,33),(0x142a8fc327124904002a54,20,47),(0x4366d7436fb928f227caa,21,59),(0x2562e9259d1585b753f18,22,33),(0x3473274dd13a47bd77ba46,22,47),(0x11782716401c9a74dd11f2,22,48),(0x344b7bea2016c2fcb4a4c,22,50),(0x1ba8a4022a496acb186bc2,23,59),(0x28aab4a7e5c5f0377dc7f8,24,35),(0x11a64634d06397c1e3cf78,24,46),(0xa49c218f687d88e9ff8fc,25,25),(0x9a3ca34c069a5d9456b68,26,43),(0x446757d30262b769b57168,26,62),(0xc2e71820a671e2f0553e2,27,50),(0x28a10132d915d028cfa92e,28,47),(0x97fac5b8f6e1df3adfe60,29,29),(0x25be0aef7a71364d1c97dc,29,32),(0x5abc4ffd13aa96d69cae84,29,50),(0x3eb7b4ac827c56bacfd610,29,53),(0x10ff3c36fed4c6ecad4b70,29,56),(0x9d5d0da36a42f559a3c80,30,32),(0x131898d4e799bb7342f98,31,31),(0x1369d88bb72ce14107bf60,31,50),(0x4ef23a1d5de6a740d498,31,59),(0xb2fc12c4c404c027ee16a,31,61),(0x429634a7f9e8f285e4568,32,32),(0xf79dbb603e878885c7f8,32,40),(0x936f18374664b4e20ce42,32,53),(0x11d9ab9a65c1b3baa9c3b2,32,58),(0x2eaa61b12fd6ebbaa7ea7a,32,61),(0x5e5a088225fdc747fe340,33,39),(0x47d4fa0a6e83beea8951f4,33,46),(0x5ee45c143fa804cd5c8b82,33,49),(0x1659a806e12be58f586dd0,33,62),(0xecbfc521a12d283fbd2d0,35,41),(0x1f7b9f5053d57f22c729a,38,47),(0x679e2924b4a1c19c9030f,38,56),(0x451d4c07eaf8ea1d0cedd,38,59),(0x11261b3b0568c4996d3afe,38,62),(0x31b15087c791230559a92,39,48),(0x22129c2dfe134adb05f8,39,59),(0xdf56407c5cf3c5f5b14b1,39,60),(0x544ac11df7c2f2784368b,39,61),(0x6869388428d5c2c6622e9,40,53),(0x8ce0b1c19928aa6e55ca,40,61),(0x9329c48aada2e4d58fb6,41,60),(0x88351a9742cedf810052d,42,50),(0x16ca8fa48030a40ab25c36,42,59),(0x12382a21c6203776b5c51,42,61),(0x763b3cbd4a364b9d83ca8d,46,58),(0x2ca58a91e70104def58930,50,56),(0x21645d0da01e54538a335,51,51),(0xda8364736d0e4930d7a43,53,53),(0xb91bad695d9da6a490835,53,58),(0x4675d58baafcf762ecedf1,54,54),(0x2439941bf0f74fc19738f6,56,60)]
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
theorem conclusion : AffineWireTree.Solves t8539 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8539

namespace W113Vega13.C00.N8541
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8541
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8541.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x341bcc68f700b3c70e4460,0x1001010101200,[.raw 2 0x1f7777f 24 0x13f02233d19392336022948210e1d0e150a0e040d019b13]⟩,⟨2,0xa2e9279e2016a2a95233a,0x1002010101100,[.raw 2 0x1ff775f 22 0x13f02012a01290128012701261421461d141a01af11]⟩,⟨2,0x7f3694f0d397227e58c8d8,0x1001020101100,[.raw 2 0x1f7f75f 33 0x13f0202ac3a01af300329072805bc243221321f461e018c1d461901be0d068717]⟩,⟨2,0x5e14270561a4e57424f14,0x1000120101100,[.raw 2 0x1fdf75f 17 0x13b02053a0a2c0220021d021a040d0f0d]⟩,⟨2,0x4a67581ed900e811bebeb8,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x52617b45d7e52a8515a6a8,0x1000210100100,[.raw 2 0x1ff77df 17 0x13d02012801270a21181d0a1a46033c0d]⟩,⟨2,0x31b337c5914b680ab5c49a,0x1000110200100,[.raw 2 0x1fd7fdf 28 0x13d02032703ae231e214c1d281c1e1a0a190a10140d02ca03028915]⟩,⟨2,0xbbb69943f64e19949d75a,0x200100110100,[.raw 2 0x3fdf5df 10 0x13602012c020c020306]⟩,⟨2,0x1bc828e1e17c636a02bbd2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1f0627a251be373f9a8132,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020131020304]⟩,⟨2,0x245bd27e2d1fc5f69e7008,0x110101201100,[.raw 2 0x35ddf5f 10 0x12e020604012d020104]⟩,⟨2,0x53e753de96c041d48dc02c,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0x134fcc34c8b62f17c51718,0x120111100,[.raw 2 0x3fdf55f 8 0x13a02012c020c04]⟩,⟨2,0x2a2fb599cbc2ab8f29d3e,0x1001210110000,[.raw 2 0x1f775ff 8 0x134020131020304]⟩,⟨2,0x1711f0013d028bea2cd24,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,0x2429973fdce9e0dddc7932,0x112101010011,[.raw 2 0x35dddf5 22 0x12a01290128012701261421461d141a01af11013f02]⟩,⟨2,0xb5202c2c9de8a1df20bb2,0x111001010211,[.raw 2 0x357ddf5 19 0xa3c053214230421021d0216020d0f0f013b02]⟩,⟨2,0x724d02d687c441cfe1ae6,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x4d66c2acdbe340fd0a5d4,0x110021000111,[.raw 2 0x35fdfd5 10 0x1300206040134020304]⟩,⟨2,0x269800a21b4a5fc708b40,0x110010000112,[.raw 2 0x35f7fd7 10 0x130020135020c020306]⟩,⟨2,0x2e99b3cc67dc8cc888e8c,0x1110010000112,[.raw 2 0x15f7fd7 10 0x130020c040135020304]⟩,⟨2,0x6cacc2866c74bf9623ade,0x1011210011,[.raw 2 0x3f75df5 29 0x143a05350a30142f0f2c04210420041d061c021b1e194617012e020c04]⟩,⟨2,0x80132d21ed98022290f56,0x1110010000211,[.raw 2 0x15f7ff5 19 0x130020c040a3f053b02210220041d0219050d]⟩,⟨2,0x2f15330dba5ed6478fa3c,0x1101111002,[.raw 2 0x3f5d57f 10 0x1350203040130020c04]⟩,⟨2,0x5943aefbd2a7bd2eb948,0x100101111002,[.raw 2 0x37dd57f 10 0x13e0224022306013202]⟩,⟨2,0x35c5e8f4594f79c30873c,0x101201011001,[.raw 2 0x377dd7d 10 0x13e02013d020a020106]⟩,⟨2,0x169b336213a560740a5774,0x1001211010011,[.raw 2 0x1f75df5 21 0x53c193b05320221081d0619040d14030f11012e02]⟩,⟨2,0x4db3b3d13ef04325c4bb66,0x110200101100,[.raw 2 0x35ff75f 21 0x12e02053c193b05320221081d0619040d14030f11]⟩,⟨2,0x456b0c559b1285d09d04c,0x101101011002,[.raw 2 0x375dd7f 10 0x13e0201320224022306]⟩,⟨2,0x269800a21b4a5fc708b40,0x101001211001,[.raw 2 0x377dd7d 12 0x13e022304013d020a020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8541.length) := [(0x155ff261ae84a472f10b22,1,42),(0x1d95ba87fb6277259f834c,12,38),(0x1a35aa7d4b11c255e2c66,12,42),(0x82d2b97017fe7531fd3c48,13,14),(0x4d3001443694bf8e11680,13,18),(0x2316b8ec7f66f638a063e,13,40),(0x1dbb34eca15fefbab86078,14,16),(0x661974b650121cb899c8,14,39),(0x1c9340b5a1f11073f86b98,15,18),(0x1dc55cea2cc1a57a4e664,15,33),(0xec5efa9bab0abd5d37c00,16,22),(0x39ad0d8a56076066a44f0,16,26),(0xda62880821db8b299bb7b4,16,33),(0x453f6602a5367ec6e7d9d0,18,33),(0x40b27d2e3d982a8b57dd28,19,25),(0x819b563eccb84439d6f4c,19,26),(0xc0f8032a8873dee32b840,19,54),(0x2c1439bf3c535db8ee76d4,20,25),(0xccfd6c301ab31ba2b4580,20,61),(0x1fdf24ed69b1c3b63603c,21,25),(0x241f3c789ba71a175f7190,21,31),(0x28e15c88bac92207f98c,21,39),(0x2f9c5e2b8ed705f8c204c,22,26),(0x31fa4dff112f8bdc94cc4,23,25),(0x30b8590a0b07b43452a41c,23,32),(0x145e640495831fcb0b90990,24,35),(0x662873d1b118029dfa0fb8,25,25),(0x89cb99e310f9c93dc40822,25,53),(0x777c5a179a29176017138,26,26),(0x1d7bf5dfba0558872167c8,26,33),(0x1d78b64ef6e794df04f1d0,26,59),(0x6e2ca5497260909b1ff904,26,61),(0x92c669fe01e12d9cf7cc68,29,29),(0x4f47787427ed8cfcf004c0,29,32),(0x117c38a5b33fd9fdfc4c5e,29,39),(0x9f98c7f2d373678337802,29,40),(0x5c2755b76c6f80e73f2a,29,42),(0x9a1756df8a75bfc4a42768,29,53),(0xe49a05ad0f88839fc35cc,31,31),(0x3ff2f337488d99b599354,31,33),(0x251da4cd78b6dc9167dfa,31,40),(0x5cf1db70a54f8d507309c0,32,33),(0x6ac79ca8f14bb1ddfeda0,32,39),(0x3802e3eb02d324033b446,32,41),(0x63b1cc33b9da1898aaf258,33,33),(0x10e41622ee16125bde3c,33,40),(0xc0a64ace585e42f81508e,33,42),(0x27a7e4c2fb13225c743f2,35,39),(0x3f8600a3004eda02ed16c6,36,38),(0x144e5696df6367c2e54ee6,36,42),(0x18797a126aff1c8228ad30,38,46),(0x6755cac3c721f01eb0377,38,59),(0x1d8eb125e7df4fda42ee,39,39),(0x5cca1c01adc9276b83af1,39,44),(0x5b3d8b9bc1d023d589bd4,39,49),(0x1540ef1709f68d3a9828e3,39,61),(0x247540186213f128136795,39,63),(0xbcbede763d5eef4a5f8e7,41,61),(0x2ff9e4d5be41e41709c1cd,41,63),(0x10e484e989fef08a02960,42,50),(0x62478a77df63b7a868c00,42,61)]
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
theorem conclusion : AffineWireTree.Solves t8541 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8541

namespace W113Vega13.C00.N8542
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8542
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8542.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x6c6ac8654d57fdeefba8fb0,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020c04013f02]⟩,⟨2,0x13d7673a3fe4930d000f4,0x200100110100,[.raw 2 0x3fdf5df 10 0x13602012c020c020306]⟩,⟨2,0x560ebf97c58a1929a88f808,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x37bae710dec31ec688645ec,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x30109bcbea1d6ae3c7ef14e,0x1000210100100,[.raw 2 0x1ff77df 17 0x13d02012801270a21181d0a1a46033c0d]⟩,⟨2,0x743ad5491464754f86bc16,0x1000120100100,[.raw 2 0x1fdf7df 31 0x13d02053e0a3a0a380532372f0a2c022816210620021d04191e0d4603551b]⟩,⟨2,0x25ca2ee45e0060da6ccc264,0x1000120101100,[.raw 2 0x1fdf75f 17 0x13b02053a0a2c0220021d021a040d0f0d]⟩,⟨2,0x11e26e2a0e36747c9056b56,0x1001010120100,[.raw 2 0x1f777df 8 0x13902013f020304]⟩,⟨2,0x78833ae87f7aef580138ba,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,0x23f75fb5ecec28a7142c82e,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020131020304]⟩,⟨2,0x52644f235c27c1c67d50a2,0x1001010110200,[.raw 2 0x1f775ff 8 0x139020131020304]⟩,⟨2,0x18bc4284637a784b45d4d00,0x1001010100102,[.raw 2 0x1f777df 14 0x13e013d0132022308013f020304]⟩,⟨2,0xc4d7c1c6a234c4ee54ea84,0x1000110200100,[.raw 2 0x1fd7fdf 28 0x13d02032703ae231e214c1d281c1e1a0a190a10140d02ca03028915]⟩,⟨2,0xe4d8780392087e087276e4,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x12374dff3154e0ecb953ca2,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0xf93cb55a469b82a87d1a7e,0x10210100110,[.raw 2 0x3df77d7 12 0x13f013d012f020a08013302]⟩,⟨2,0x2ae3621d991d139d0cadba,0x1011010001211,[.raw 2 0x1d77f75 10 0x1320203040136020604]⟩,⟨2,0x91a2415fff602faa809472,0x1011011001211,[.raw 2 0x1d75f75 10 0x1320206020306013602]⟩,⟨2,0x77d7163a5cba0ec052747c,0x1011010000112,[.raw 2 0x1d77fd7 10 0x13202013e0224022306]⟩,⟨2,0xcbf43a6b802b60fa280b96,0x1011010001112,[.raw 2 0x1d77f57 14 0x132020304013f013e013d022308]⟩,⟨2,0x14a419a0dc7f08771d71726,0x110201010011,[.raw 2 0x35fddf5 30 0x13f02323e4b3d323b193532333232322f192e012804272818141601fa19]⟩,⟨2,0x12c0913dc6511bda22bad2a,0x110101010021,[.raw 2 0x35dddfd 8 0x13f02012f020c04]⟩,⟨2,0xfebf5f97dbd22656709974,0x111001210011,[.raw 2 0x357ddf5 25 0x530052f1e230620081d021c021904160413040d1e15013b02]⟩,⟨2,0x4e6c728a2452746f8e718e,0x111021010011,[.raw 2 0x357ddf5 17 0x53a0a2c0220021d021a040d0f0d013b02]⟩,⟨2,0x1a014e17d40d9ef217a342,0x100100110200,[.raw 2 0x37df5ff 10 0x1360201320206020306]⟩,⟨2,0x2df9c15a9ea67c876d56b22,0x110200101100,[.raw 2 0x35ff75f 21 0x12e02053c193b05320221081d0619040d14030f11]⟩,⟨2,0x5116f4db8d29ef8daab40c,0x1011210011,[.raw 2 0x3f75df5 29 0x143a05350a30142f0f2c04210420041d061c021b1e194617012e020c04]⟩,⟨2,0x23b764a73bee88f4addf3e,0x110101210001,[.raw 2 0x35dddfd 27 0x1e3f053d053514310f2e142d01281423082004193215012f020c04]⟩,⟨2,0xad70c472319c249d66ed12,0x100101210001,[.raw 2 0x37dddfd 16 0x13f013e013d022308012f020c020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8542.length) := [(0xbd9eb4ee3b4fd9d7468db8,3,38),(0x21152e07d7500ebfdf60b58,3,40),(0x14c435241946c75322c1ef2,6,39),(0x98cc7ce771f7a168c449be,10,40),(0x18b967c2e0616268d65ed14,12,17),(0x62afcb685ff48006fe9c2f0,13,14),(0x4c9a525e91e582f72583046,13,51),(0x109ca8abd9d90289368773c,14,14),(0x7757c6adc3b615c1b52ab1c,14,33),(0x43483ed901e12f96fa7f70,14,48),(0x81acaa271f6a035b719d18,16,33),(0x137b3095efc2f942fc39ef0,16,50),(0x2cf3c2c81ebe1488a667a4,16,60),(0x976f94f02c9a9cb9486170,17,18),(0xa00275f779caa2a2362f60,17,19),(0x1b1c87f5300ae3267f78b68,17,33),(0x209c14c09096dd1f25258b6,17,63),(0x78667c9a4ee36149b8b0b40,18,55),(0xb595a32d3a43b6ea10e588,19,32),(0x147186fcfaa7ae50c6e45f4,21,25),(0x21aced048f50cdce72a8da,21,61),(0x28d1eea45ae8d4466d6fcb2,22,47),(0x45da411bbc1bcc897749378,24,25),(0x4b144727f81d2f009099ab8,24,35),(0x7faec436dc2e9c777e0d392,24,46),(0x38c686eda91e95d1c3648a0,25,25),(0x1f0bdc975cb1db5e20aabe8,25,47),(0x4c715991b6eea857cbcc064,25,53),(0x2314a02286bdf06f417cbac0,26,35),(0x18988c10ac377b77c3ec9248,26,59),(0x70c75ea1c0a92bd37ff2eb0,27,35),(0x4923482be22ee8c8fb9b0e8,29,29),(0x846c213636aaa1b1bf98e,29,40),(0xf09bd773b3f014a2ac926a,30,61),(0x13f6d8cae895c57bc762cd4,31,32),(0x5779ff091ba6477dd958860,31,50),(0x2c1becd863d2e196f7fb90,32,39),(0xf1de69f6b28bceda851d8,32,49),(0x44321060cb06ba630e9b4a8,33,33),(0x8f8e61cbabc6906c173ad1e,33,59),(0x36d8b4549a0452b6301a6ae,33,61),(0x1e034805ac64c0eb76a648a,35,38),(0x2812eef2984079a099116e,35,42),(0xb9d500f23baec77bfff2ee,36,38),(0xc252d818e1cb25f2e995fa,38,46),(0x3f8f9bc973253b14ff0d8b,38,56),(0x2c352488290e3b28261adbe,38,59),(0xd605d592c802021e29552a,39,47),(0x98786916cc4472de010cd7,39,50),(0xf677c59e0456de11b63ba,39,53),(0x32a82ea060a8bf1b23861e,39,60),(0x6ed14ca9e3da6c6ca7c38,40,56),(0x3089cda5567e7342df59d2,40,62),(0x12f50723d0afbd588c1d2e,41,47),(0xce20dddf3f18b75d732afd,41,50),(0x1dfe5fed52b10422aaa6764,41,60),(0x1056005088900c9eb28629,42,47),(0x2e8dfefbddc542a84e75a6,42,50),(0x2724a2adabdbbbdbb462164,42,59),(0xdd78d36b9c26fdb3af8a4d,43,43),(0x3584bfb3dd1e41b2f802d8,47,47),(0x26ced3bd33de5235a8d56e2,48,48),(0x9360e2d6afc6585149236e7,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t8542 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8542

namespace W113Vega13.C00.N8543
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8543
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8543.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xf3eac1779dfbe74cb2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x415abdbcb78be3ad3c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x9e43b784e5ca26e87c,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x74a4e1fba5de64242e,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x676c292880a80811f8,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13b02323d1938193601293c2314200c1d0a190a160a150a136917]⟩,⟨2,0xedd863f9e40b1323a,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020131020304]⟩,⟨2,0x1ff1a095a20f6a760e,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,0xf2422561bd9c2f4146,0x1001010120100,[.raw 2 0x1f777df 8 0x13902013d022404]⟩,⟨2,0x96dd6b5b5a62c6ee74,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0x15d8d6273b71a4b78,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,0x154f3967939e038a94,0x110100201110,[.raw 2 0x35dff57 10 0x12e020104012d020604]⟩,⟨2,0x19ffbe1e251237e7a4,0x1110100201100,[.raw 2 0x15dff5f 29 0x12e020c04143a05350a30142f0f2c04210420041d061c021b1e194617]⟩,⟨2,0x354994c5d26e7eb44e,0x1011011000211,[.raw 2 0x1d75ff5 8 0x132020604012b02]⟩,⟨2,0x167c5f96a95bdc88ea,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,0x40ffeadaef484299f8,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012b020604]⟩,⟨2,0x38c7ab18f75cd378f8,0x1011010001211,[.raw 2 0x1d77f75 10 0x1320203040136020604]⟩,⟨2,0x395d1c05166facfe22,0x111001010211,[.raw 2 0x357ddf5 23 0xf3d053c0a360a320221022002190215020e1413013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8543.length) := [(0x2489b5b50ce9185b690,1,33),(0x3368e49a735ed4bbe4,3,40),(0x248b894971665ad19d4,12,13),(0x21b69e56f5abe10758,12,14),(0x382e99ae0987ea71564,12,19),(0x4602c3a0a474d1d1104,12,26),(0x51b08559ccbf3a3f604,12,33),(0x105d816a8b7bb7589e0,13,60),(0x313c033c7f3c2c8138,14,14),(0x70a00aaa07bf7357c6,14,50),(0x3596e6fc5aebc449600,15,35),(0x6be58b510106803d76,15,46),(0x770365ff4e62d4e226,16,46),(0x5f1ceff000888528c2,16,47),(0x134059d4347e8f5ce54,17,36),(0x825eb519c3c3e1aee2,18,50),(0x15f7ea4317c4aaafdc,19,32),(0x9d858c9802b1059cc6,19,47),(0x13f1248cb2468600ca0,20,46),(0x2c76d36fefa1144548,20,47),(0x5ab87fc78936901536,20,53),(0x259d2275bb8c5a0990,20,61),(0x8ceb725100c60101c8,21,49),(0x216796ed29d20b81c8,22,22),(0x51f7bb18690d87fb2a,22,47),(0x25998b67bb57383064,22,50),(0xb28894c6bc525b0b58,22,59),(0x3ef3126be6c14ff904,23,59),(0x2a4ff140bf8cb4b22bc,24,35),(0xb2b0110945d1663ac0,25,25),(0x149fd63f52923b6e85c,25,32),(0x134902f5da5feb9afc2,25,47),(0xbdebe4b0d40741b52a,25,50),(0xc6a330680e41a8c332,25,53),(0xecadcb255113446584,26,47),(0x648ba7ea02d6f36410,26,59),(0x2439591ea739306a4,29,29),(0x4154609051849f9e44,29,32),(0x1897bcec4b492cdb94,29,33),(0x3165a4478f71f846e2,29,46),(0x2f1894a9c4ecf543bac,29,53),(0x206b0d70bc26aad2b2c,29,61),(0x1586f56ccf824ca0e14,31,50),(0x3cdd0bf405c991e780,32,32),(0x83989694bdffd6ace,32,39),(0xb7928928612b0ff284,32,46),(0xb9683a5ebd6777cdd0,32,49),(0x4d5f398a8be154448,33,33),(0x101a159aed66f6a488,33,39),(0x4713e812de6e78df992,33,46),(0x5abb52a18b91f28dd0,33,47),(0x5fc7751a3d3677e5d2,33,49),(0x570d2beb37770d4736,33,53),(0xa86ca42321a9f2e5ac,33,61),(0x50470973f3bff0c798,35,54),(0x2037d58f15162d198b,38,56),(0xa253371a387a3bd0b7,38,59),(0x1cb60ec01da579e46,39,48),(0x3e50c377f70a1ae061,39,60),(0x2e262a0f1b8419c36e,39,61),(0x4876c86a8c43bb61ef,40,61),(0x1c9a5937c01cbb8932,41,46),(0x1b124bb904399eadbc,42,47),(0xd99111060b1d74568,42,50),(0x56d78270deb61e15c7,42,59),(0x423d60aac6c7060b382,44,50),(0x1074bfd459d6ba8765a,46,54),(0x1676fdb5da0c5cd0c40,46,58),(0x113a1ee0393f5abfb81,48,60),(0x8203e61423cfb11be7,50,56),(0xa14b8be05a485d9584,53,53),(0x172578f2cfaedfd119,54,54),(0x5718219a3e70db22a0,56,56),(0x55fab9bfd90e75cd8d,56,57),(0x132f5875d0b60307b49,56,60)]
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
theorem conclusion : AffineWireTree.Solves t8543 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8543

namespace W113Vega13.C00.N8544
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8544.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x107382e49b699d392102c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x4a9f168447ad969950cfa,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1486612f76de00a29812,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x244f8de44c3ae8313058,0x100100210100,[.raw 2 0x37dfddf 30 0x136024b3c19353232022803273223141d1419141601c80601c80301af17]⟩,⟨2,0x46f2bc5a96a84b7777f76,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x1008dc90c15a48ade5172,0x1000120101100,[.raw 2 0x1fdf75f 17 0x13b02053a0a2c0220021d021a040d0f0d]⟩,⟨2,0x51a76b4ff32074dbad64,0x110020000111,[.raw 2 0x35fffd5 10 0x1300201340206020306]⟩,⟨2,0x114fe8c647c21762601ee,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013102]⟩,⟨2,0x4c50e61abf8384668be0,0x110020001111,[.raw 2 0x35fff55 10 0x1300203040134020604]⟩,⟨2,0xaec8aba520e18ae29852,0x1001010110200,[.raw 2 0x1f775ff 8 0x139020131020304]⟩,⟨2,0x767d5801213ce6a61b76,0x1011011201011,[.raw 2 0x1d75f75 30 0x4b3c19353232022803273223141d1419141601c80601c80301af17013602]⟩,⟨2,0x224c00f96f238b1059366,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012b020604]⟩,⟨2,0xaa62b4ea2be50393a62c,0x110010000112,[.raw 2 0x35f7fd7 10 0x130020135020c020306]⟩,⟨2,0x123601296642d2b866c74,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,0x821b19daf8aae43d2bc0,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0x10aa67da9b9fd921657b8,0x11010201011,[.raw 2 0x3d77f75 21 0x13c01380135012f020a0203020d0136020c020606]⟩,⟨2,0x1d4307ef75bc56ed2608,0x11011201011,[.raw 2 0x3d75f75 21 0x13c0135012f012c020a02060203020f0136020c04]⟩,⟨2,0x2c419f1add38bbb03dc2,0x110201001111,[.raw 2 0x35fdf55 8 0x131020304013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8544.length) := [(0x180061c9b05db94810b78,3,31),(0xde46461eba9318db9ea4,3,38),(0x5d0d0accfe3a8073bbca,3,40),(0x878cb49c88d69452bc2c,3,41),(0x1d4ec0cdb2c3bb5ea050,3,42),(0x4edbd48f97e5ad874808,6,39),(0x1d0ab06f883192e6c38a,6,40),(0xa9376d1fb6fb46d0b2a20,12,26),(0x4815f835343e8fdcf39e8,13,51),(0x5884676ec723889aa6fc,13,60),(0xb0dac4be5af5988f3f8,14,31),(0x21b7d86a4a38991737d8,14,39),(0x27e1b8e52d55482d2b274,14,51),(0xb8a70468335dbd2c0ab8,17,17),(0x16701a5172e1455c12272,17,47),(0x65d7b9f3fefb7e6d45c00,17,54),(0x2d59a5450424e145e57d4,17,59),(0xca57918dd719ab225c58,18,24),(0x691ad7b4b7ffe16a8cc0,18,33),(0x38235932e14e20354bc,19,57),(0x993bd5b8da98a50572c0,20,35),(0x13f89e5dd5c80314af31c,20,47),(0x1e437a29d07e86d25e882,20,53),(0x1291ac36939a8f9e836c0,20,54),(0x1c6a046adcef79531efda,21,59),(0xed9aba530d143006a000,22,25),(0x130a3220b6c98248bfaa4,22,29),(0x6fc1f09e39731dddacd6,22,50),(0x5dc570fd1a3663e249106,23,59),(0x87b49541b2723508855c,25,25),(0x1cd2d984d8b9d85fb30e0,25,32),(0x435f5b1af45f5c342e16,25,53),(0x3bff46aa488a3d574bed6,25,55),(0x6f40f69d2cabaf4cbf8a2,26,47),(0x4af1f7494013d08194c0,26,50),(0xb476b931e12c2915542b0,26,60),(0x1570383fec8a97e9e37b0,29,29),(0x38882a9c1297eaf950444,29,33),(0x11779892760c02db1bcd58,29,35),(0x41034b43e97a26d73d308,29,47),(0xe840f87412e3b32a82202,29,53),(0x58584b30d7da542958,29,54),(0x1f2cdf2d0c6043c66d958,30,32),(0x838cd8a1f35c8f42df690,31,50),(0x3ecea483332d0a72b950,32,32),(0x1522e67f1e7ee11aa7cd4,32,53),(0x6362a43e900e0ed29c18,32,54),(0x623a7d5f2a810d03aa4a8,32,58),(0x92c081fd0ef2087d2690e,32,60),(0x9012e3cabb5c02e0f12c,33,33),(0x7aa2d764c9f3b8e6a63e,33,39),(0x502f7ff2623591ae137c6,33,46),(0xad7cb15f3504decaf60e,33,47),(0x37d1a8b9870a19907f49e,33,49),(0x13a6f736dbd4013849ae4,33,56),(0x3e18c7c9ec2574badb14a,33,60),(0x7056f2f2eac653a79c50,38,47),(0x2d2170394b22e644e70,38,59),(0xda296ff27385c9412d9,38,60),(0x3f25fec2e8ed07237ef,39,48),(0x765b6dd0c2dcdc33499a,39,59),(0x3d3d10883c5e4b9ca20,40,50),(0xbc77ffd6269f7f6ef7b7,40,60),(0x5d474b99821b80752583,41,47),(0x14489d087adfa487a7d0,41,50),(0x6fbce5aaab647aedcb3e,42,47),(0xb5e550fa5c3f43b3fa1b,42,50),(0xb9caca427de01c34a24c,42,59),(0x7b9a0511e91323b553956,46,54),(0x797e338b0b29d145d48da,46,58),(0xc5ef130453efe6e86e877,50,56),(0x19bb257df2c8495a3657f,53,53),(0x3657d64ff151e80e3073a,54,54),(0xbbbe1fb0891f85e49bb47,58,60)]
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
theorem conclusion : AffineWireTree.Solves t8544 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8544

namespace W113Vega13.C00.N8545
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8545
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8545.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3f4d3,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,60306,0x110121100,[.raw 2 0x3fd775f 8 0x13a02013b020c04]⟩,⟨2,32307,0x1000110121100,[.raw 2 0x1fd775f 8 0x13a020c04013b02]⟩,⟨2,45977,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020131020304]⟩,⟨2,0x2974c,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,35177,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a020c04012c02]⟩,⟨2,11301,0x1011011000211,[.raw 2 0x1d75ff5 8 0x132020604012b02]⟩,⟨2,0x39e91,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f020c04013b022404]⟩,⟨2,63240,0x110020000111,[.raw 2 0x35fffd5 10 0x1300201340206020306]⟩,⟨2,33368,0x110101010021,[.raw 2 0x35dddfd 10 0x13b022404012f020c04]⟩,⟨2,12360,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,5167,0x111001020011,[.raw 2 0x357dff5 8 0x13b02013a020c04]⟩,⟨2,559,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,4332,0x110101210001,[.raw 2 0x35dddfd 16 0x13b012e012d022402060a012f020c04]⟩,⟨2,29618,0x100100111200,[.raw 2 0x37df57f 8 0x12b020132020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8545.length) := [(3659,0,0),(6818,0,1),(5528,0,2),(6184,0,3),(8016,0,4),(6711,0,5),(6081,0,6),(6210,0,7),(6190,0,8),(7061,0,9),(7153,0,10),(6998,0,11),(6597,0,12),(2182,1,1),(5270,1,2),(6684,1,3),(8394,1,4),(7599,1,5),(5555,1,6),(7122,1,7),(7740,1,8),(7787,1,9),(6501,1,10),(5544,1,11),(6719,1,12),(2344,2,2),(6150,2,3),(8683,2,4),(7689,2,5),(5693,2,6),(6583,2,7),(7607,2,8),(7834,2,9),(7108,2,10),(6733,2,11),(6826,2,12),(0x1d1313,2,46),(3251,3,3),(7395,3,4),(6881,3,5),(0x8354f3,3,6),(6501,3,7),(6767,3,8),(7062,3,9),(7246,3,10),(7291,3,11),(0x9f74e0,3,12),(0x392ba,3,23),(0x1555b2,3,45),(0x3199b,3,46),(0x1ac95b,3,47),(0x19c4dd,3,48),(0x34d08,3,50),(0x37d062,3,55),(0x7e0df,3,57),(0x121687,3,58),(2270,4,4),(5922,4,5),(8097,4,6),(6838,4,7),(6516,4,8),(6025,4,9),(6394,4,10),(6507,4,11),(6717,4,12),(3002,5,5),(7422,5,6),(6768,5,7),(7272,5,8),(6429,5,9),(6379,5,10),(7128,5,11),(6819,5,12),(3191,6,6),(6183,6,7),(7893,6,8),(7406,6,9),(6474,6,10),(6663,6,11),(6836,6,12),(57834,6,39),(0x1dc9d5,6,46),(0x121df7,6,47),(3715,7,7),(6436,7,8),(6553,7,9),(6934,7,10),(7367,7,11),(6844,7,12),(3136,8,8),(5940,8,9),(6680,8,10),(7189,8,11),(6854,8,12),(3098,9,9),(7033,9,10),(7500,9,11),(6863,9,12),(3440,10,10),(7107,10,11),(6841,10,12),(0x1381d6,10,51),(2876,11,11),(6842,11,12),(3427,12,12),(0x4b0f7,12,33),(0x54de93,12,35),(0xf6e7b,12,43),(0x47cefc,12,46),(872,12,47),(0xb0dc4,12,48),(0x66dea,12,49),(0x3e23e,12,50),(0x6e63d,12,58),(1184,13,39),(0xe1e1b,17,36),(0x24cdc,17,46),(0x2ae39,22,36),(0x20629,24,25),(0x5e627,24,35),(0x6a7fd,24,36),(37194,24,46),(0xd0240,25,57),(1652,29,39),(22648,29,51),(0xae0d5,31,36),(0x185b0c,32,36),(0x54c10,32,46),(0x6e573,32,56),(0x703e1,33,36),(7791,33,39),(0x1a0817,35,47),(17712,36,38),(0x110523,36,47),(0x2ab2e9,36,50),(0x635da,36,51),(0xcab93,36,55),(856,38,39),(1987,39,48),(0x18ef0,39,50),(47337,39,51),(18078,39,57),(24222,39,58),(8617,45,47),(0x7d05c,46,46),(0x25c4ce,46,47),(0x6518e,46,53),(0x10a7c3,46,55),(0x123b93,46,58),(0x4e688,47,47),(0x2090d,47,48),(0x23a24,48,48),(0x76c8d,48,50),(0x1cb4b,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(370,![1,-3,-1,0,-1,3,1,1,0,0,2,-4,0]),(255,![15,-26,-10,4,-7,27,5,13,4,4,19,-40,0]),(299,![24,8,40,21,-35,4,1,22,-26,-26,-21,-3,0]),(524,![21,-13,-3,10,16,-2,-40,-10,-9,-9,5,6,0]),(1801,![1,13,6,-1,-5,-40,-1,-11,8,8,4,29,0]),(1479,![6,3,12,6,-24,-9,-24,40,-10,-10,-7,1,0]),(49,![6,-35,-31,-1,20,-8,-40,5,21,21,-7,4,0]),(170,![13,-33,8,17,-18,0,-3,22,22,19,-8,-40,0]),(47889,![2,3,3,1,-4,-4,1,1,0,-1,0,1,0]),(25,![20,29,34,9,-40,-37,11,8,3,-12,-4,11,0]),(624,![37,-17,-15,13,2,-26,-40,-4,-24,22,32,19,0])]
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
theorem conclusion : AffineWireTree.Solves t8545 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8545

namespace W113Vega13.C00.N8546
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8546
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8546.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1a7a16630418f6b16ec8,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020131020304]⟩,⟨2,0x3bc78fbcfeefd0cad41a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x3d42ba9f54b586114bb6,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xf8a0a8a36ad404e1e6e,0x200100110100,[.raw 2 0x3fdf5df 10 0x13602012c020c020306]⟩,⟨2,0xa41537f424464bc652,0x1011010200011,[.raw 2 0x1d77ff5 16 0x13a012f012d0224020a0a012b020604]⟩,⟨2,0x3ea83fba10ec3bf299e6,0x1001010200110,[.raw 2 0x1f77fd7 29 0x13a0139012f02240805350a2e012814241e230821021d02190a031e13]⟩,⟨2,0x16436bd83f92671452ae,0x110101000112,[.raw 2 0x35ddfd7 8 0x13102012d020304]⟩,⟨2,0x2babb94bdd6761a7aa30,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0x16d19693fcf2f584dd78,0x1001010110200,[.raw 2 0x1f775ff 8 0x139020131020304]⟩,⟨2,0x2b05e9944c040fa0db20,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x36ac4e8f4fc26cf7c058,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x1efa3d1af763a5a0ddba,0x1010101120,[.raw 2 0x3f7775f 10 0x12f02013a0224020406]⟩,⟨2,0xd412fddfca2bcf18058,0x110201000111,[.raw 2 0x35fdfd5 8 0x131020134020304]⟩,⟨2,0x258fa679b5b0e04ff1ca,0x110021000111,[.raw 2 0x35fdfd5 10 0x1300206040134020304]⟩,⟨2,0xbdd09a789de362d1f1c,0x110101200110,[.raw 2 0x35ddfd7 33 0x283a1936053205310a301e2f01275a241420061d0819061502143c1b012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8546.length) := [(0xc15cf753b4806ee29fc,3,15),(0x534e1022ed2c1445e5f0,3,22),(0x3ef2c343f47afd88fdec,3,26),(0x120e77322036bfe1b6fa,3,38),(0x17faea9c01d5afb50c0a,3,40),(0xe92e5d3af3c47b1688,3,42),(0x1d3c1d9fe87692a7df890,6,29),(0x1155eb73c88dc434a0cc,6,40),(0x182267ed1f753ccd6c6c8,12,33),(0xa7d08ec1adec7d72c5e6,12,54),(0xb78704b2264b9c9820d4,13,50),(0x10fe85b3cf178384bfd56,13,58),(0x287b55525c3ac5254a46c,14,36),(0x110314aabfe343262f320,14,47),(0x19a52e7207c413c80db18,14,58),(0x4535544d785612b5d1d0,16,43),(0xc233d2acccd30fa9f86,16,48),(0x70c7b41af4b00114a8c2,16,50),(0xefd83f691c4c8925b8,16,54),(0xbf612db59c304052d29c,16,57),(0x6acb9d07813f84c128b4,17,36),(0x159ab1f80d59bce23d44,17,58),(0xd27384dce488f65f8dc,18,47),(0x1b7e37b001844647c082,19,47),(0x39866b03441aea9526b8,20,24),(0x5ac138eea7e9756e5eac,20,36),(0x79147fc9d6df1654a62a,21,47),(0x88c729d689efaaf709e4,22,36),(0x4aab73d0300231040036,23,56),(0x159a5c007e0f55e0f9568,24,36),(0x39f7677c4dabd13086,24,39),(0x1c25276ed291e7fd5a2,24,52),(0x2b717d0b46b96bbf7968,24,56),(0x11dd11ffdf2934ac15222,24,58),(0x2b9fcb4b3b043374b20c,25,25),(0x2439b35e89d2e2dff206,25,50),(0x1ac9f09f6ddce217eb56,25,53),(0x8d5f639fe5f1699f256e,25,58),(0x4ec4759a2f691b537e3e,26,55),(0x255f429d26862b1ca066,27,58),(0x2f107ac007c34e59bb3e,29,57),(0x371fddb6b71ddccb9db8,31,31),(0xedd3bd19ed9d8b1fca2,31,47),(0x52abeac28ab4e3fd3cec,31,50),(0x15e4e57063a696b2684e,31,56),(0x81320897299f7c05c628,31,58),(0x2ba4d5c233b37f4d8950,32,32),(0x57bd4e423e7532588d0c,32,45),(0x63450cf45f019398bbb8,32,46),(0x7888674fe910fda4c914,32,53),(0x1d7e752484f933e5e728,32,54),(0x226a57323d67f5c0cd7a0,33,36),(0x61d2ddd68a0f4e48b77a,33,47),(0x255fcc63106d452b5ada,33,54),(0xc620441228ad4a236358,33,58),(0x1cca6f44e5575eeeaf94,36,38),(0x1c37968a859abf6d845a,36,42),(0x36f7499d3793926e501a,36,50),(0x1a93e9c0018c6e63c9,38,40),(0x877ceed39c1cbc935fd,38,46),(0xf15148a8413ff2cae7,38,53),(0x6d3e00cf17273ca705d,38,56),(0x2263d68ba75a75dab42,38,58),(0xd51eda888398c501da4,39,47),(0x2772298ad5df2cc1771,39,50),(0x282c19c7694d80e03f,39,51),(0x304313ed091ca5e2191,39,58),(0x863ac9573648cefe19,40,40),(0xe9d85a1822fd58ae099,40,50),(0x803093b6bc56eb32f01,43,43),(0x1339ab587d2ba15741cd9,45,45),(0x121253ba64a5ad92b767f,46,48),(0x1b999a362fc2255f208e,48,48),(0x7ecf9fae019aef34378a,50,52),(0xb826faec297b08d75587,52,53),(0xd193174479b2ae1125dd,54,58)]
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
theorem conclusion : AffineWireTree.Solves t8546 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8546

namespace W113Vega13.C00.N8547
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8547
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8547.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1f3e77506836239998,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xd4471c5e504ca5ec92,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x9ddd0952a33e2b797a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x257f513dec7f165d02,0x1001010201110,[.raw 2 0x1f77f57 27 0x12f020c04143914310f2e2d2d052514241020041d0619040d2d15]⟩,⟨2,0x250f8831ee1fe64614,0x1001010111200,[.raw 2 0x1f7757f 6 0x13702013102]⟩,⟨2,0xdea5ca6db5b0139a0e,0x110101001112,[.raw 2 0x35ddf57 10 0x1390137013106012d02]⟩,⟨2,0x1523a4b296dd7872a,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13901340132022302060a012b02]⟩,⟨2,0x25f7bca1b1eafbfa20,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201390137013106]⟩,⟨2,0x68822faaa6968880cc,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x217eae241f22b40764,0x110020000111,[.raw 2 0x35fffd5 12 0x13002013901370134020608]⟩,⟨2,0x561908f32f64f439c,0x110201000111,[.raw 2 0x35fdfd5 10 0x1310201390137013406]⟩,⟨2,0x2789e17558c5cab59c,0x110021000111,[.raw 2 0x35fdfd5 12 0x13002060401390137013406]⟩,⟨2,0x23fc6f5a768394a5b4,0x110101210100,[.raw 2 0x35ddddf 23 0x5360534053106200215020d0f0d0139012f012d020c08]⟩,⟨2,0x739d300e803b7616d8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x772fe1703d2bee6b16,0x1010201110,[.raw 2 0x3f77f57 27 0x12f02143914310f2e2d2d052514241020041d0619040d5a0c2d17]⟩,⟨2,0x22af9c7b3bbf46ff4a,0x110010000112,[.raw 2 0x35f7fd7 12 0x13002013901370135020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8547.length) := [(0x3e0303ef42dce0ae770,6,29),(0x661ae5123da0bf84e2,6,39),(0x4f53448886324a15f3c,6,52),(0x7ebd4d32f8cc0960e66,10,45),(0x56f016e4367108af7a2,10,55),(0x1354a74f076fd3fca64,12,26),(0x5cb3ac07e25601fa070,12,33),(0x86374d2b89a918967e0,12,43),(0x21e84aa8317b06d06a6,12,48),(0x49e488001037ba8af8,13,45),(0x1c433b848986e838a14,13,50),(0x24df7610373152731a,13,56),(0x2bc77c6670fd007104,14,14),(0x66cbcfddeaedd5a98,14,39),(0x74e9e2a58a953e1f78,15,55),(0x126b485f88b68508f4,17,36),(0x39de55691d49699ee8,20,24),(0x3b55a21c8b81ede750,20,36),(0x596b4d7c2e6137be,20,47),(0x6e30199cfe9ef6b912,21,57),(0x26b9b95e8246af54fa4,22,36),(0x19bf03d67b316e6ed2,23,50),(0x25e7a7a00cfd62adb80,24,36),(0xbfc8f50b994887c6,24,39),(0x1ad68c4624b6c99b79a,24,46),(0x143be79bb3baf48a60c,24,50),(0x9193dc7645e5647a8c,24,52),(0xcd3ae9c8f3fff0e58e,24,57),(0x6707eb4d3c5a1281a4,25,25),(0x6c4909e484f092c280,25,29),(0xa65cf06929b6de63bc,25,47),(0x8dba62de207c15b622,25,50),(0xfe725cffb1a835290,29,29),(0x2a7f96f22ec6f61ec2,29,50),(0xb1a69e57d1e4b5d97a,30,50),(0x29428b5d6fc6e352de6,31,50),(0x3268460dd196f25483c,31,57),(0x11ef9d904fc3ae10d54,32,32),(0x3282311c2be55341468,32,36),(0x10dd9472daf16db8a22,32,45),(0xf32089b7c61c4d6d9e,32,46),(0x1604d614beaf298dd64,32,47),(0x8c996e382c6522f5d4,32,52),(0x7e552e47eb66f2266e,32,53),(0x6be25bfa1b06f2b636,32,57),(0x9d322125006b24cae4,33,46),(0xd5c5e11b176737000c,33,47),(0x6c8cf36b0a47eb6fa0,33,50),(0x15fde748a2450f3167a,33,54),(0x30adf3b7718a4c7bbfc,33,57),(0x296c87fa6b92affed2e,36,46),(0x24c90df71ed78b99d08,36,47),(0x172aeef3e2be2121c3c,36,53),(0xc1805358d6c1ab38,38,38),(0x176a7eef5a16fcdfc7,38,52),(0xa0f3bfb32c7a85437e,38,57),(0x16a7f01ad517330eea,39,47),(0x64582d0c9b8f3761a5,39,50),(0x100acacf78e1c9b120,39,51),(0x2cc368b2e7d80e6101,39,54),(0x1377c463bc382a7a5e,40,45),(0x216db8cb4adc5ea855f,45,45),(0x118fca329762677dbf5,45,55),(0x1cb039d46a72c8f2b5e,45,57),(0x3cc2070334ee90666cc,46,48),(0x16901190ea9642c564b,46,55),(0x295cf28aea27cf3833f,47,47),(0x1482fd219f60d11eea1,47,49),(0x16331836d07aa2952b0,47,54),(0x38c73c8d4b417ba4bb,48,57),(0x21c0d88069e972723ac,49,54),(0x11a26b97d9521a7b23,51,52),(0x8c16ad8bc441f18b7d,52,53),(0x6cf8e5c29f6f7a954b,53,53),(0x2065df9a2e6d06c0ae3,53,57),(0x1083d8ab85dd06198d,54,54)]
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
theorem conclusion : AffineWireTree.Solves t8547 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8547

namespace W113Vega13.C00.N8548
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8548
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8548.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x945fab7100c1d8593c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x5b379c83c8a2200a30,0x110101001112,[.raw 2 0x35ddf57 8 0x131020304012d02]⟩,⟨2,0x39942102465d004454,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020131020304]⟩,⟨2,0xcd195aebcaa1b6ebdc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x317b13c637ebc17f10,0x110101010021,[.raw 2 0x35dddfd 10 0x137020404012f020c04]⟩,⟨2,0xdb5088dd768c66694,0x1210111100,[.raw 2 0x3f7755f 19 0x530052f0220021d041802170a0d0137020c04]⟩,⟨2,0x3a5fec90c56980bd12,0x1001210110100,[.raw 2 0x1f775df 26 0x4b364b344b321931022a032614211e193c1801e1130137020304]⟩,⟨2,0x5ea908f59ca67dfcdc,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f020c040137020404]⟩,⟨2,0x279dc5e6722e6962e,0x1001210110000,[.raw 2 0x1f775ff 8 0x134020131020304]⟩,⟨2,0x61548aa47a165cfd8,0x110021000111,[.raw 2 0x35fdfd5 10 0x1300206040134020304]⟩,⟨2,0x366a20ad108982b89e,0x110021001111,[.raw 2 0x35fdf55 10 0x1300206020306013402]⟩,⟨2,0x24c465db8d673f4b10,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x322ecab5971505d16e,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,0x8972302c5808b303e,0x110101201110,[.raw 2 0x35ddf57 25 0x37371e2f01270a2116200a190a160a110a100a0c5015012d02]⟩,⟨2,0x3ffdd9897a29c88e,0x1010210011,[.raw 2 0x3f77df5 16 0x137012f012d020408012e020c020606]⟩,⟨2,0x1059ecc65faba20832,0x1011210011,[.raw 2 0x3f75df5 19 0x530052f0220021d041902170a0d012e020c04]⟩,⟨2,0x16e2cf7aae066c726,0x11011200011,[.raw 2 0x3d75ff5 16 0x137012f012d020a02060a012b020c04]⟩,⟨2,0x3bdd6809a574281fc8,0x110010000112,[.raw 2 0x35f7fd7 10 0x130020135020c020306]⟩,⟨2,0x1aeb789a5fa369bb14,0x110101210001,[.raw 2 0x35dddfd 28 0x5f373236462d01290328142126200a190a160a15019115012f020c04]⟩,⟨2,0x2704d9b68f3e26672,0x1110101210001,[.raw 2 0x15dddfd 24 0x5037502d01280a2120200a150a130a0f01a00c6913012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8548.length) := [(0x1721a0c7d16f85e90f4,3,26),(0xa6c975846cfaba038e,3,38),(0x53f4c87fd4bd8551ba,3,40),(0x1f3df0608167fdd98e8,6,29),(0x485aa31f6ce14e8b0e,6,39),(0x1cfdc04e26c991bddd0,10,25),(0x45efe2db83511ad6258,10,45),(0x1947c44db96eb0210c,12,14),(0x66c68b3ef197e0bb38,12,16),(0x1e106b28c38c08b88d4,12,17),(0x24ae5c3641d235a7a90,12,26),(0x12b2723efe40d7ee390,12,33),(0x51ce41c52fbf9bd175c,12,54),(0xf9bdca291c88589bc,13,29),(0x5fd15ad007a81be20,13,38),(0x1cf3ad27d436ff4c0c8,13,50),(0x180123c211b70feccee,13,51),(0x151313691a59f641a,14,39),(0x87ce74b6063823e58c,14,47),(0x329ce2a7561801a73a,14,51),(0x903d6f12dcd81e9be6,14,55),(0x113c0d698f2243d1fc,15,32),(0xd1e256e962a25c3704,16,50),(0x137746d71692f06e68,16,54),(0xbd2013a6a3945566ce,17,47),(0x3d8077101ea61a5e0,17,54),(0x226bfcbcb28424c484,20,24),(0x4c16a53ada3d5623b8,21,47),(0x5b3c9ed0f303d52fc,22,24),(0x29bf0597f99777920d4,22,36),(0x8722191a602988d306,22,47),(0x67cf0a9c85991749fc,22,48),(0x11b8f70888632c245c,24,39),(0xc11ff56446f3a7940,24,40),(0xcf287147219f7524ea,24,46),(0x99cf088be87ddefd38,24,55),(0x3819bbc3ec65b93f70,25,25),(0x58ed42a8b1f5f8a95c,25,29),(0xc8b7bb3e94931679c8,25,53),(0x8ead29431bf5de132c,26,47),(0x3ea8633274b7e18e96,27,55),(0x4de12dd4d1f023181c,29,52),(0xd6630d5f9a0fa0867e,29,55),(0x1a04df35bf52162f7f0,31,50),(0x6dddac5eaa4ca7a77c,31,55),(0xa178b4d0caee678d20,32,32),(0xcf30749c691bae444,32,40),(0x1a33daf32fec43b213a,32,43),(0x5564092d51e7167e60,32,46),(0x1037c9f52d914c0d31a,32,47),(0x359e3ce2e2aa1a83f0,32,52),(0xca96a64303f7255a76,33,43),(0x27f5091b9b3ea5150c,33,51),(0x38d9750d0b0ac0ef6cc,33,55),(0x42a029e53fd5ec15ba,38,50),(0x102b0498dbe0325ead,38,52),(0x7852ab14e7c1083d8b,38,55),(0x2edb322e7b4bfb587,39,47),(0x12e99b90a9f53bbd7b,39,48),(0xb4c6e184b5d6ec3a1,39,50),(0x2dadfe92aca8d0e00,39,54),(0x750af4e177b0b41a3,40,50),(0xa55a4f34892fd8f7e8,43,46),(0x1664727fbf8e373abaf,45,45),(0xea6f576d3e320d606c,46,48),(0x2adebcde569fd71834,47,47),(0x168770aae5bbb2660,50,52),(0x4ac2522d3b4bc34fd4,51,55),(0x12bd45047e866fe67d9,52,52),(0xf14168e089f77675b1,52,53),(0x8451f7d532b109aab,54,54)]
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
theorem conclusion : AffineWireTree.Solves t8548 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8548

namespace W113Vega13.C00.N8551
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8551
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8551.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x13b919a3834ddc87c15c0,0x1002010101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x1ce441271b78d08ac2ada,0x1000120101100,[.raw 2 0x1fdf75f 25 0x1380224040a372330192f012801260a210e1d0a190a0d3c13]⟩,⟨2,0x47e5c2e72ab58cd12330a,0x1001010101200,[.raw 2 0x1f7777f 21 0x13802053405320a31052b042102200219020d0f11]⟩,⟨2,0x3ebc3b7b8821d04472874,0x1000210101100,[.raw 2 0x1ff775f 24 0x138022404012a01290128012701261421461d141a01af11]⟩,⟨2,0x6635b0ce8fb90d720295c,0x1001020101100,[.raw 2 0x1f7f75f 19 0x13802053705300a24021f041d0219020f0a0f]⟩,⟨2,0x52fe063605641a0616a00,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201360131012b06]⟩,⟨2,0x1ebdf01ee03e4fa6c18c2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x85e50fca3c5bd18f615e2,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x47557648d5cf5a574a3aa,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x1380224040530052f1e230620081d021c021904160413040d1e15]⟩,⟨2,0x5dcda3f4bda39e82146e,0x100200111100,[.raw 2 0x37ff55f 10 0x12b0201360134013106]⟩,⟨2,0xdedcb6182103271a1d2a,0x11011200011,[.raw 2 0x3d75ff5 23 0xa3805360530052e0a240220041d04190511012b020c04]⟩,⟨2,0x212f6b760bfc835de3b96,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x23497fcdeb2798bf97c96,0x110101201100,[.raw 2 0x35ddf5f 12 0x1370131012e06012d020104]⟩,⟨2,0xf37a11686262c308c06c,0x112101010011,[.raw 2 0x35dddf5 22 0x12a01290128012701261421461d141a01af11013802]⟩,⟨2,0x4f64863a2d228dbd8822,0x1001120110000,[.raw 2 0x1f5f5ff 14 0x134020137013601310130012b0a]⟩,⟨2,0x884ec14f087893e8751e,0x110101000112,[.raw 2 0x35ddfd7 10 0x131020136012d012b06]⟩,⟨2,0x4891a4289ea8288428f24,0x110101001112,[.raw 2 0x35ddf57 10 0x1360131012b06012d02]⟩,⟨2,0x1c4706705a265e26a8a32,0x111201010011,[.raw 2 0x357ddf5 24 0x12a01290128012701261421461d141a01af110138022404]⟩,⟨2,0x834dd710a6c7f31d4d52,0x111001010211,[.raw 2 0x357ddf5 21 0xa38053002210220041d02190a0c050f0138022404]⟩,⟨2,0x3264c4a1ac4747c92c36,0x110101000211,[.raw 2 0x35ddff5 10 0x1310201370132012b06]⟩,⟨2,0x172aecfaeb78ca0dfd93e,0x110200101100,[.raw 2 0x35ff75f 17 0x12e020f3814240221041d0219020d050d]⟩,⟨2,0xa261d3f594b4214da61a,0x110021000111,[.raw 2 0x35fdfd5 14 0x137013101300601360134012b06]⟩,⟨2,0xa307bc42284fb30bdba8,0x110201000111,[.raw 2 0x35fdfd5 10 0x1310201360134012b06]⟩,⟨2,0xff693aa06e11451af28,0x110021001111,[.raw 2 0x35fdf55 14 0x137013601310130012b0a013402]⟩,⟨2,0x13409ad9f833ddf6dba6a,0x110010000112,[.raw 2 0x35f7fd7 12 0x1300201360135012b020c08]⟩,⟨2,0xc95250d7b5e5a6920a5a,0x1110010000211,[.raw 2 0x15f7ff5 19 0x130020c040f380a2402210220041d0219050d]⟩,⟨2,0x1c43ffd824a4ff4f2c5ec,0x1211010011,[.raw 2 0x3f75df5 21 0xf380537053014240221061d0219050f012e020c04]⟩,⟨2,0x5988f6523a120a445df0,0x100100110102,[.raw 2 0x37df5df 10 0x131012d012b06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8551.length) := [(0x7b74c981200128e3e686c,13,14),(0x268135b3f067bbedb74d4,13,18),(0xf970c72ffb6be6defc24,14,14),(0x339eca01fe756f0d5cad8,14,16),(0x3c7abd64e39a88e7824c,14,33),(0x1f0a1db292c4502352814,15,18),(0xf2db97c78f9acbf9e90c,15,22),(0x9c733dfee07e2bef72e68,15,46),(0xfdc643619caa363b3f08,16,22),(0xb637b467e571249ecbe20,16,33),(0x11785155a8e96c585f668,17,17),(0x86d2d44ba9d743d7feb8,17,19),(0x11bae7e73eaeaf00055a4,18,33),(0x4e73c65917fcac17ad02,18,43),(0x19e77b210c625e073a450,19,25),(0x18d1690cb819c3d0106c4,19,32),(0x63c7dd03b802921ae3c24,20,25),(0x747fb05003e67e7d1dd0,21,25),(0xc51f104bc8aa80d5ed8,22,26),(0x2d55159c8df2fadf4d988,22,31),(0x448232d9aa8a5845dcf78,22,48),(0x2ceda5582c7e06444bfe8,23,25),(0xf53a8d956e6c85138a464,24,35),(0x692a8dd75f63b5d8b8cbe,24,56),(0x89009d3d5642c5d686774,25,25),(0x6da36fd9901fe60f023e6,25,53),(0x1cc0a9f0b552f273e61b4,26,26),(0x3134f033fc4b8c41ec780,27,47),(0x5416f60b01cee3f26cdc8,29,29),(0x83538804d7c3d408c43c,29,32),(0xbfe7864251e21b0f8f2a,29,39),(0x1d600e3691af484d7ee4,29,40),(0x177573e281ec07000016,29,41),(0x3844d7118989a9e5afdc,29,42),(0x6aa4d3cb06f0183b94806,29,44),(0x10f5970eeceff8240fcb7a,29,53),(0xaf3ba9ab40b4c54813b8,31,31),(0x4e853370778eadca92da6,31,54),(0x32fd7e26ec7f154ec9c94,32,33),(0x23df29eb11993a7d1df8,32,39),(0x35f280b6d87c92cc455e,32,41),(0x9ac33942e7a7c18be9294,33,33),(0x6376873822c3d6b27514,33,40),(0xbd4faa23cc1c5381c298,33,42),(0x43b1a496c83d3eaae846c,36,38),(0x16acd63c58ea302ab47bc,36,39),(0x52b6cd464f465d9e868e,36,40),(0x2b183a2b5c4dbd1bb94b2,36,42),(0x3238042b74d3cb41d39,38,39),(0x295e519ade10023054de1,38,46),(0xd54d8be8c11264c26206,38,54),(0x8098fb7de422e3dc2e9,38,56),(0xc8fb82d85a38d4328a52,39,49),(0xac20f2749115e24393cf,39,50),(0x595b227c79c9fc7be281,39,55),(0x2759f75ddc7e9aac0ddcc,39,56),(0x4ebb19ecc6df46cfe0c0,40,48),(0xf36ae3ef7aa68107f4de,40,54),(0x1276d25e6ea370de28422,41,46),(0x75df0863b50cfd77af80,41,53),(0x31fed2b72099970c01b9f,41,56),(0xefc20be5370dfaea5497,42,47),(0x27e4b6d1b0420add7395,42,48)]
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
theorem conclusion : AffineWireTree.Solves t8551 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8551

namespace W113Vega13.C00.N8552
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8552
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8552.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1ce8d2d6ea852ad5ddc8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x14f1c217644528fc9318,0x100100111200,[.raw 2 0x37df57f 10 0x12b0201370132013106]⟩,⟨2,0x1933822bbd3662267fe4,0x1001010121100,[.raw 2 0x1f7775f 10 0x1370132012b06013802]⟩,⟨2,0x3b8e2e0c309eec499e42,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201360131012b06]⟩,⟨2,0x298722b6d45bb9fc75b0,0x1001010101120,[.raw 2 0x1f7775f 8 0x12f020c04013802]⟩,⟨2,0xd307eb9dc14c4fe20de,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xe586e5a2beaeb02517a,0x1011011200011,[.raw 2 0x1d75ff5 19 0x5380a3605320f2e052508190215140f012b02]⟩,⟨2,0x294ca866817d2ac38258,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x133722478fcbf89fb850,0x110101001112,[.raw 2 0x35ddf57 10 0x1360131012b06012d02]⟩,⟨2,0x2c54aa46375ce4234ad8,0x110101010021,[.raw 2 0x35dddfd 8 0x13802012f020c04]⟩,⟨2,0x160e7cc98bd4561a3218,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1370132012b022408012c02]⟩,⟨2,0x3304e9043646f8826bf4,0x110020000111,[.raw 2 0x35fffd5 21 0x130021e37143401270a240821021d02180a173711]⟩,⟨2,0x1f0e9415e074f1fab478,0x110010000112,[.raw 2 0x35f7fd7 12 0x1300201360135012b020c08]⟩,⟨2,0x6f7c6132b111be7905c,0x110101020011,[.raw 2 0x35ddff5 10 0x1380201370132012b06]⟩,⟨2,0x1fc2991e76fc29c394fe,0x1010201110,[.raw 2 0x3f77f57 16 0x12f02013801370131012e012d020c0c]⟩,⟨2,0x7b8b6c1f106f3214ba,0x110201000111,[.raw 2 0x35fdfd5 10 0x1310201360134012b06]⟩,⟨2,0x309714a50d5d329b2abc,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x4f536cb82cbb4ec9e2a,0x110100201110,[.raw 2 0x35dff57 12 0x12e02010401370131012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8552.length) := [(0x1ca963c557d07bd1567c,12,17),(0x1dd2bea26702508fe42d8,12,26),(0x96d4aba656e25fc14ac0,13,51),(0x33538b50da8237aa2b8,14,29),(0x570de4e952325b38c7a,14,39),(0x49f1b3be2b0c028a5e12,16,50),(0x12e0896ed11c293ae50,17,39),(0x1d743f6a18dea44d7610,17,43),(0x314cf8ca1ca7008a7a8,18,32),(0x14820a33ff499060d4e4,20,25),(0x922cc0445603f13d1c10,20,36),(0x3cf591c56a9857cea19c,20,55),(0x22cffeaf82b6271ca808,21,36),(0x20b09557e2608702e116,21,47),(0xbe11771bd04f13170da,21,54),(0x8b5d37caa418ac521e90,22,36),(0xab590409d128b3f6213c,22,48),(0x84e7959fb780c53f0dd2,22,55),(0x34a50dbd47c4a5fc3dec,23,46),(0xdf4a7c0e61ab0b22e3be,23,54),(0x305cbcf51fc52d90e350,24,25),(0x102c9184494fbcfd72b78,24,36),(0x3afb81e0bc3de282527e,24,46),(0x1d9ff73d30aeca75d618,24,54),(0x14ab26320b0de15fc19a,25,47),(0x3682b5b4ef05fee75aa6,25,50),(0x9ce30483233d87033b18,25,53),(0x822e186e5ef881e42af4,25,55),(0x48bb7f91d5f08607071c,26,35),(0x7d488fc3ea32542ff7c6,26,46),(0x2ab6cd13e09e7176fb12,27,54),(0x415fa79bd1d675737420,28,36),(0x2a505f4d6a9eafba8078,29,29),(0x6fd19a2edd8097014118,29,36),(0x1c82d990e5325e22bf8a,29,37),(0xe2c46221b00b941fa8,29,38),(0x8ceec339b16d775c8a,29,39),(0x18e6cc0be4883727f5d0,29,49),(0x140be8d5b9da244721e2,30,47),(0x7a989d1db7cf433b036,31,46),(0x4140392e7046cb1e0a26,31,50),(0x630b5af01699cc76c06,31,54),(0x95e39772010571ec870,32,32),(0x1b539926ac4a6429cd0,32,39),(0x39fdc9a7539640dbeb9c,32,46),(0xad38690cd08b4598bd2,32,49),(0x17903fc226cde5de6d76,32,53),(0x10b1d71d85f258eff362,32,54),(0xd238adc657897463268,33,33),(0x14cdfcd098fe868276174,33,36),(0x3fac66e9c56632c256d8,35,47),(0x31c7f32caf433d24d580,36,38),(0x1407a579333ba3baae7b,38,46),(0x1e93d2bf41928150aab,38,47),(0x870311e3b9ed9275764,38,54),(0x6c998bf9a2da4343567,39,47),(0x3f036877a94dc4ed4d5,39,49),(0x131ff848cd4ad20c399f,39,50),(0x28a27de78c15e589f7d,39,52),(0x13803894133a10f764d2,40,46),(0x29483bb42cfd2fcac69,40,50),(0x1edf394fe2ebedc2f5f,40,54),(0x709ca9c58fad47f7d7a,41,50),(0x4bfc0a418e3f83dfb92c,43,43),(0x168f683057263743a7400,44,50),(0x75468773935b58229941,45,45),(0x79e56eacbfd0a3acda6f,47,47),(0x231a97ee5666752f085f,47,55),(0x19b4955ebe909d739ab1,48,50),(0x2af8c1667f32fabbc068,48,51),(0x46a6979291f4cc6542de,52,52),(0x15098924e42a0d8e71b4e,52,53),(0xec715216685bf81e1e22,53,55),(0x21a32f03ae493b414d24,53,56)]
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
theorem conclusion : AffineWireTree.Solves t8552 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8552

namespace W113Vega13.C00.N8553
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8553
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8553.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x58dc0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,39461,0x1011011200011,[.raw 2 0x1d75ff5 19 0x5370a360a2e0525081902150a0a140f012b02]⟩,⟨2,0x210ad,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,31555,0x1001010111002,[.raw 2 0x1f7757f 10 0x136012d012b06013102]⟩,⟨2,0x20778,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201360131012b06]⟩,⟨2,0x231e6,0x110101001112,[.raw 2 0x35ddf57 10 0x1360131012b06012d02]⟩,⟨2,26298,0x110101201110,[.raw 2 0x35ddf57 10 0x12e0206020106012d02]⟩,⟨2,46787,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,21555,0x110100201110,[.raw 2 0x35dff57 10 0x12e020104012d020604]⟩,⟨2,58205,0x110010000112,[.raw 2 0x35f7fd7 12 0x1300201360135012b020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8553.length) := [(10661,0,0),(21429,0,1),(21279,0,2),(21338,0,3),(21365,0,4),(21242,0,5),(21395,0,6),(21752,0,7),(21379,0,8),(21370,0,9),(21689,0,10),(21625,0,11),(21325,0,12),(10696,1,1),(21214,1,2),(21489,1,3),(21692,1,4),(21427,1,5),(21128,1,6),(21659,1,7),(21304,1,8),(21363,1,9),(21690,1,10),(21388,1,11),(21418,1,12),(0x2f33a,1,36),(63433,1,47),(10747,2,2),(21395,2,3),(21253,2,4),(21273,2,5),(21539,2,6),(21584,2,7),(21591,2,8),(21504,2,9),(21324,2,10),(21494,2,11),(21378,2,12),(10938,3,3),(21610,3,4),(21500,3,5),(21210,3,6),(21257,3,7),(21404,3,8),(21387,3,9),(21585,3,10),(21405,3,11),(21408,3,12),(10866,4,4),(21642,4,5),(21060,4,6),(21361,4,7),(21150,4,8),(21195,4,9),(21915,4,10),(21471,4,11),(21331,4,12),(0x683a3,4,25),(10673,5,5),(21179,5,6),(21668,5,7),(21359,5,8),(21369,5,9),(21714,5,10),(21592,5,11),(21368,5,12),(10839,6,6),(21672,6,7),(21665,6,8),(21631,6,9),(21112,6,10),(21490,6,11),(46951,6,12),(0x32204f,6,29),(0x14ecf9,6,46),(0x9e19b,6,47),(0x131e81,6,54),(0x238d0c,6,55),(10505,7,7),(21369,7,8),(21475,7,9),(21101,7,10),(21155,7,11),(21611,7,12),(10808,8,8),(21571,8,9),(21125,8,10),(21413,8,11),(21505,8,12),(10776,9,9),(21277,9,10),(21453,9,11),(21467,9,12),(10780,10,10),(21210,10,11),(21539,10,12),(0x478e5a,10,36),(10609,11,11),(21509,11,12),(0x6c1931,12,12),(0x1a3db,12,14),(0x1a477b,12,25),(0xe3f67,12,36),(0x2762d1,12,47),(0xb797a,12,48),(0x11d509,12,50),(0x229719,12,51),(99775,13,47),(0x73413,13,54),(0xe131a,13,55),(0x2cc6c,14,47),(0x391ff,14,54),(0x19d85,14,55),(53808,20,36),(0x1da79,20,47),(0x2c612,21,47),(0xa513b,23,54),(10030,24,39),(0x21b54,24,46),(0xc5902,24,54),(0xd2abd,24,55),(0x320db,25,45),(0x31187,25,50),(94279,25,52),(34866,29,29),(84948,29,31),(33241,29,33),(0x21018,29,47),(0x40c4b,29,48),(24698,29,51),(6033,30,47),(4850,32,32),(0x889e3,32,35),(0x92860,32,36),(49943,32,46),(0x571b3,33,46),(0x3d535,33,47),(0x26934,33,54),(0x458a7,33,55),(0x182a02,36,36),(0x2d860b,36,46),(0x2ff2b,36,47),(0x2b5f56,36,50),(31808,38,54),(41439,39,50),(7502,39,51),(31606,42,47),(0x92d37,44,50),(0xf658d,44,52),(0xf07ad,44,54),(0x292fb,45,45),(88289,45,48),(0xd1b5f,45,52),(10261,45,54),(0x155c97,46,48),(0xfcb0f,48,50),(0x1b27c9,48,54),(0xa6078,48,55),(0x2c0f0,51,52),(16748,51,54),(0x100586,51,55),(19579,52,52),(0x47cf9,52,53),(16418,53,54),(65110,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(727,![1,20,-16,21,40,17,-37,-9,-23,-17,36,-3,0]),(136,![17,-35,-20,-2,-24,32,1,0,16,-11,26,-40,-31]),(401,![25,17,10,-1,3,20,13,-40,-7,0,-20,-20,11]),(229,![22,-18,-12,-4,-7,-2,-40,-2,3,26,-13,5,17]),(1761,![5,10,-6,-40,3,8,-2,19,-15,-7,-4,-6,3])]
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
theorem conclusion : AffineWireTree.Solves t8553 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8553

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve8553 : AffineWireTree.Solves t8553 goal := N8553.conclusion
theorem solve8552 : AffineWireTree.Solves t8552 goal := N8552.conclusion
theorem solve8551 : AffineWireTree.Solves t8551 goal := N8551.conclusion
theorem solve8550 : AffineWireTree.Solves t8550 goal := AffineWireTree.combine t8550 l8550 goal solve8551 solve8552
theorem solve8549 : AffineWireTree.Solves t8549 goal := AffineWireTree.combine t8549 l8549 goal solve8550 solve8553
theorem solve8548 : AffineWireTree.Solves t8548 goal := N8548.conclusion
theorem solve8547 : AffineWireTree.Solves t8547 goal := N8547.conclusion
theorem solve8546 : AffineWireTree.Solves t8546 goal := N8546.conclusion
theorem solve8545 : AffineWireTree.Solves t8545 goal := N8545.conclusion
theorem solve8544 : AffineWireTree.Solves t8544 goal := N8544.conclusion
theorem solve8543 : AffineWireTree.Solves t8543 goal := N8543.conclusion
theorem solve8542 : AffineWireTree.Solves t8542 goal := N8542.conclusion
theorem solve8541 : AffineWireTree.Solves t8541 goal := N8541.conclusion
theorem solve8540 : AffineWireTree.Solves t8540 goal := AffineWireTree.combine t8540 l8540 goal solve8541 solve8542
theorem solve8539 : AffineWireTree.Solves t8539 goal := N8539.conclusion
theorem solve8538 : AffineWireTree.Solves t8538 goal := AffineWireTree.combine t8538 l8538 goal solve8539 solve8540
theorem solve8537 : AffineWireTree.Solves t8537 goal := AffineWireTree.combine t8537 l8537 goal solve8538 solve8543
theorem solve8536 : AffineWireTree.Solves t8536 goal := AffineWireTree.combine t8536 l8536 goal solve8537 solve8544
theorem solve8535 : AffineWireTree.Solves t8535 goal := AffineWireTree.combine t8535 l8535 goal solve8536 solve8545
theorem solve8534 : AffineWireTree.Solves t8534 goal := AffineWireTree.combine t8534 l8534 goal solve8535 solve8546
theorem solve8533 : AffineWireTree.Solves t8533 goal := AffineWireTree.combine t8533 l8533 goal solve8534 solve8547
theorem solve8532 : AffineWireTree.Solves t8532 goal := N8532.conclusion
theorem solve8531 : AffineWireTree.Solves t8531 goal := N8531.conclusion
theorem solve8530 : AffineWireTree.Solves t8530 goal := AffineWireTree.combine t8530 l8530 goal solve8531 solve8532
theorem solve8529 : AffineWireTree.Solves t8529 goal := AffineWireTree.combine t8529 l8529 goal solve8530 solve8533
theorem solve8528 : AffineWireTree.Solves t8528 goal := AffineWireTree.combine t8528 l8528 goal solve8529 solve8548
theorem solve8527 : AffineWireTree.Solves t8527 goal := AffineWireTree.combine t8527 l8527 goal solve8528 solve8549
theorem solve8526 : AffineWireTree.Solves t8526 goal := N8526.conclusion
theorem solve8525 : AffineWireTree.Solves t8525 goal := N8525.conclusion
theorem solve8524 : AffineWireTree.Solves t8524 goal := N8524.conclusion
theorem solve8523 : AffineWireTree.Solves t8523 goal := AffineWireTree.combine t8523 l8523 goal solve8524 solve8525
theorem solve8522 : AffineWireTree.Solves t8522 goal := AffineWireTree.combine t8522 l8522 goal solve8523 solve8526
theorem solve8521 : AffineWireTree.Solves t8521 goal := N8521.conclusion
theorem solve8520 : AffineWireTree.Solves t8520 goal := N8520.conclusion
theorem solve8519 : AffineWireTree.Solves t8519 goal := N8519.conclusion
theorem solve8518 : AffineWireTree.Solves t8518 goal := AffineWireTree.combine t8518 l8518 goal solve8519 solve8520
theorem solve8517 : AffineWireTree.Solves t8517 goal := N8517.conclusion
theorem solve8516 : AffineWireTree.Solves t8516 goal := N8516.conclusion
theorem solve8515 : AffineWireTree.Solves t8515 goal := AffineWireTree.combine t8515 l8515 goal solve8516 solve8517
theorem solve8514 : AffineWireTree.Solves t8514 goal := AffineWireTree.combine t8514 l8514 goal solve8515 solve8518
theorem solve8513 : AffineWireTree.Solves t8513 goal := AffineWireTree.combine t8513 l8513 goal solve8514 solve8521
theorem solve8512 : AffineWireTree.Solves t8512 goal := N8512.conclusion
theorem solve8511 : AffineWireTree.Solves t8511 goal := N8511.conclusion
theorem solve8510 : AffineWireTree.Solves t8510 goal := N8510.conclusion
theorem solve8509 : AffineWireTree.Solves t8509 goal := AffineWireTree.combine t8509 l8509 goal solve8510 solve8511
theorem solve8508 : AffineWireTree.Solves t8508 goal := AffineWireTree.combine t8508 l8508 goal solve8509 solve8512
theorem solve8507 : AffineWireTree.Solves t8507 goal := AffineWireTree.combine t8507 l8507 goal solve8508 solve8513
theorem solve8506 : AffineWireTree.Solves t8506 goal := AffineWireTree.combine t8506 l8506 goal solve8507 solve8522
theorem solve8505 : AffineWireTree.Solves t8505 goal := N8505.conclusion
theorem solve8504 : AffineWireTree.Solves t8504 goal := AffineWireTree.combine t8504 l8504 goal solve8505 solve8506
theorem solve8503 : AffineWireTree.Solves t8503 goal := AffineWireTree.combine t8503 l8503 goal solve8504 solve8527
theorem solve8502 : AffineWireTree.Solves t8502 goal := N8502.conclusion
theorem solve8501 : AffineWireTree.Solves t8501 goal := N8501.conclusion
theorem solve8500 : AffineWireTree.Solves t8500 goal := N8500.conclusion
theorem solve8499 : AffineWireTree.Solves t8499 goal := AffineWireTree.combine t8499 l8499 goal solve8500 solve8501
theorem solve8498 : AffineWireTree.Solves t8498 goal := AffineWireTree.combine t8498 l8498 goal solve8499 solve8502
theorem solve8497 : AffineWireTree.Solves t8497 goal := N8497.conclusion
theorem solve8496 : AffineWireTree.Solves t8496 goal := AffineWireTree.combine t8496 l8496 goal solve8497 solve8498
theorem solve8495 : AffineWireTree.Solves t8495 goal := N8495.conclusion
theorem solve8494 : AffineWireTree.Solves t8494 goal := AffineWireTree.combine t8494 l8494 goal solve8495 solve8496
theorem solve8493 : AffineWireTree.Solves t8493 goal := N8493.conclusion
theorem solve8492 : AffineWireTree.Solves t8492 goal := N8492.conclusion
theorem solve8491 : AffineWireTree.Solves t8491 goal := N8491.conclusion
theorem solve8490 : AffineWireTree.Solves t8490 goal := AffineWireTree.combine t8490 l8490 goal solve8491 solve8492
theorem solve8489 : AffineWireTree.Solves t8489 goal := AffineWireTree.combine t8489 l8489 goal solve8490 solve8493
theorem solve8488 : AffineWireTree.Solves t8488 goal := AffineWireTree.combine t8488 l8488 goal solve8489 solve8494
theorem solve8487 : AffineWireTree.Solves t8487 goal := N8487.conclusion
theorem solve8486 : AffineWireTree.Solves t8486 goal := AffineWireTree.combine t8486 l8486 goal solve8487 solve8488
theorem solve8485 : AffineWireTree.Solves t8485 goal := N8485.conclusion
theorem solve8484 : AffineWireTree.Solves t8484 goal := N8484.conclusion
theorem solve8483 : AffineWireTree.Solves t8483 goal := N8483.conclusion
theorem solve8482 : AffineWireTree.Solves t8482 goal := AffineWireTree.combine t8482 l8482 goal solve8483 solve8484
theorem solve8481 : AffineWireTree.Solves t8481 goal := AffineWireTree.combine t8481 l8481 goal solve8482 solve8485
theorem solve8480 : AffineWireTree.Solves t8480 goal := AffineWireTree.combine t8480 l8480 goal solve8481 solve8486
theorem solve8479 : AffineWireTree.Solves t8479 goal := AffineWireTree.combine t8479 l8479 goal solve8480 solve8503
theorem solve8478 : AffineWireTree.Solves t8478 goal := N8478.conclusion
theorem solve8477 : AffineWireTree.Solves t8477 goal := N8477.conclusion
theorem solve8476 : AffineWireTree.Solves t8476 goal := N8476.conclusion
theorem solve8475 : AffineWireTree.Solves t8475 goal := AffineWireTree.combine t8475 l8475 goal solve8476 solve8477
theorem solve8474 : AffineWireTree.Solves t8474 goal := N8474.conclusion
theorem solve8473 : AffineWireTree.Solves t8473 goal := N8473.conclusion
theorem solve8472 : AffineWireTree.Solves t8472 goal := AffineWireTree.combine t8472 l8472 goal solve8473 solve8474
theorem solve8471 : AffineWireTree.Solves t8471 goal := AffineWireTree.combine t8471 l8471 goal solve8472 solve8475
theorem solve8470 : AffineWireTree.Solves t8470 goal := N8470.conclusion
theorem solve8469 : AffineWireTree.Solves t8469 goal := AffineWireTree.combine t8469 l8469 goal solve8470 solve8471
theorem solve8468 : AffineWireTree.Solves t8468 goal := N8468.conclusion
theorem solve8467 : AffineWireTree.Solves t8467 goal := N8467.conclusion
theorem solve8466 : AffineWireTree.Solves t8466 goal := AffineWireTree.combine t8466 l8466 goal solve8467 solve8468
theorem solve8465 : AffineWireTree.Solves t8465 goal := AffineWireTree.combine t8465 l8465 goal solve8466 solve8469
theorem solve8464 : AffineWireTree.Solves t8464 goal := AffineWireTree.combine t8464 l8464 goal solve8465 solve8478
theorem solve8463 : AffineWireTree.Solves t8463 goal := AffineWireTree.combine t8463 l8463 goal solve8464 solve8479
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
    have v7441 : Valid t7441 x := by
      refine push_valid 38 t5985 ⟨negLinear l5985, true⟩ x v5985 ?_
      change 0 < evalLinear (negLinear l5985) x
      rw [evalLinear_neg, e5985]
      exact neg_pos.mpr (hneg 4819 (by decide))
    have e7441 : evalLinear l7441 x = signedMass w 7505 := eval_mask w 7505 l7441 (by decide +kernel)
    have v8427 : Valid t8427 x := by
      refine push_valid 38 t7441 ⟨negLinear l7441, true⟩ x v7441 ?_
      change 0 < evalLinear (negLinear l7441) x
      rw [evalLinear_neg, e7441]
      exact neg_pos.mpr (hneg 7505 (by decide))
    have e8427 : evalLinear l8427 x = signedMass w 3207 := eval_mask w 3207 l8427 (by decide +kernel)
    have v8428 : Valid t8428 x := by
      refine push_valid 38 t8427 ⟨l8427, false⟩ x v8427 ?_
      change 0 ≤ evalLinear l8427 x
      rw [e8427]
      exact hpos 3207 (by decide)
    have e8428 : evalLinear l8428 x = signedMass w 4792 := eval_mask w 4792 l8428 (by decide +kernel)
    have v8462 : Valid t8462 x := by
      refine push_valid 38 t8428 ⟨negLinear l8428, true⟩ x v8428 ?_
      change 0 < evalLinear (negLinear l8428) x
      rw [evalLinear_neg, e8428]
      exact neg_pos.mpr (hneg 4792 (by decide))
    have e8462 : evalLinear l8462 x = signedMass w 5767 := eval_mask w 5767 l8462 (by decide +kernel)
    have v8463 : Valid t8463 x := by
      refine push_valid 38 t8462 ⟨l8462, false⟩ x v8462 ?_
      change 0 ≤ evalLinear l8462 x
      rw [e8462]
      exact hpos 5767 (by decide)
    exact solve8463 x (fun j => hw.nonneg _) (weights_mass w hw) v8463
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
