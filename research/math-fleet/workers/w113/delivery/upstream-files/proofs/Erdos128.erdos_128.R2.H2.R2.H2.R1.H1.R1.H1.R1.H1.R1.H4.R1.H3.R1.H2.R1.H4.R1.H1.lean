import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1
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
def t10430 := AffineClosure.negative t8834 l8834
def l10430 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10580 := AffineClosure.negative t10430 l10430
def l10580 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t10656 := AffineClosure.negative t10580 l10580
def l10656 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t10657 := AffineClosure.positive t10656 l10656
def l10657 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t10658 := AffineClosure.positive t10657 l10657
def l10658 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t10659 := AffineClosure.positive t10658 l10658
def l10659 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t10660 := AffineClosure.positive t10659 l10659
def l10660 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t10661 := AffineClosure.positive t10660 l10660
def t10662 := AffineClosure.negative t10660 l10660
def l10662 : Linear 13 := ![-1,1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t10663 := AffineClosure.positive t10662 l10662
def l10663 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t10664 := AffineClosure.positive t10663 l10663
def t10665 := AffineClosure.negative t10663 l10663
def l10665 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10666 := AffineClosure.positive t10665 l10665
def t10667 := AffineClosure.negative t10665 l10665
def t10668 := AffineClosure.negative t10662 l10662
def t10669 := AffineClosure.negative t10659 l10659
def l10669 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10670 := AffineClosure.positive t10669 l10669
def t10671 := AffineClosure.negative t10669 l10669
def l10671 : Linear 13 := ![-1,1,-1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t10672 := AffineClosure.positive t10671 l10671
def l10672 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,1,-1]
def t10673 := AffineClosure.positive t10672 l10672
def l10673 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t10674 := AffineClosure.positive t10673 l10673
def t10675 := AffineClosure.negative t10673 l10673
def l10675 : Linear 13 := ![-1,-1,-1,1,-1,1,1,1,-1,1,-1,-1,1]
def t10676 := AffineClosure.positive t10675 l10675
def t10677 := AffineClosure.negative t10675 l10675
def l10677 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t10678 := AffineClosure.positive t10677 l10677
def t10679 := AffineClosure.negative t10677 l10677
def t10680 := AffineClosure.negative t10672 l10672
def l10680 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t10681 := AffineClosure.positive t10680 l10680
def l10681 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t10682 := AffineClosure.positive t10681 l10681
def t10683 := AffineClosure.negative t10681 l10681
def l10683 : Linear 13 := ![-1,-1,1,1,-1,1,1,1,-1,1,-1,-1,1]
def t10684 := AffineClosure.positive t10683 l10683
def t10685 := AffineClosure.negative t10683 l10683
def l10685 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t10686 := AffineClosure.positive t10685 l10685
def t10687 := AffineClosure.negative t10685 l10685
def t10688 := AffineClosure.negative t10680 l10680
def l10688 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t10689 := AffineClosure.positive t10688 l10688
def t10690 := AffineClosure.negative t10688 l10688
def t10691 := AffineClosure.negative t10671 l10671
def l10691 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t10692 := AffineClosure.positive t10691 l10691
def l10692 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t10693 := AffineClosure.positive t10692 l10692
def t10694 := AffineClosure.negative t10692 l10692
def l10694 : Linear 13 := ![1,-1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t10695 := AffineClosure.positive t10694 l10694
def t10696 := AffineClosure.negative t10694 l10694
def l10696 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t10697 := AffineClosure.positive t10696 l10696
def t10698 := AffineClosure.negative t10696 l10696
def t10699 := AffineClosure.negative t10691 l10691
def t10700 := AffineClosure.negative t10658 l10658
def l10700 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t10701 := AffineClosure.positive t10700 l10700
def l10701 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10702 := AffineClosure.positive t10701 l10701
def t10703 := AffineClosure.negative t10701 l10701
def l10703 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t10704 := AffineClosure.positive t10703 l10703
def l10704 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t10705 := AffineClosure.positive t10704 l10704
def t10706 := AffineClosure.negative t10704 l10704
def t10707 := AffineClosure.negative t10703 l10703
def t10708 := AffineClosure.negative t10700 l10700
def l10708 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t10709 := AffineClosure.positive t10708 l10708
def l10709 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t10710 := AffineClosure.positive t10709 l10709
def t10711 := AffineClosure.negative t10709 l10709
def t10712 := AffineClosure.negative t10708 l10708
def l10712 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t10713 := AffineClosure.positive t10712 l10712
def l10713 : Linear 13 := ![-1,-1,-1,1,-1,1,-1,1,-1,1,-1,1,1]
def t10714 := AffineClosure.positive t10713 l10713
def l10714 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10715 := AffineClosure.positive t10714 l10714
def t10716 := AffineClosure.negative t10714 l10714
def l10716 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t10717 := AffineClosure.positive t10716 l10716
def l10717 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t10718 := AffineClosure.positive t10717 l10717
def t10719 := AffineClosure.negative t10717 l10717
def l10719 : Linear 13 := ![1,1,1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t10720 := AffineClosure.positive t10719 l10719
def t10721 := AffineClosure.negative t10719 l10719
def l10721 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t10722 := AffineClosure.positive t10721 l10721
def t10723 := AffineClosure.negative t10721 l10721
def l10723 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t10724 := AffineClosure.positive t10723 l10723
def t10725 := AffineClosure.negative t10723 l10723
def t10726 := AffineClosure.negative t10716 l10716
def l10726 : Linear 13 := ![1,1,1,-1,1,-1,1,1,-1,-1,1,1,-1]
def t10727 := AffineClosure.positive t10726 l10726
def t10728 := AffineClosure.negative t10726 l10726
def l10728 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t10729 := AffineClosure.positive t10728 l10728
def t10730 := AffineClosure.negative t10728 l10728
def t10731 := AffineClosure.negative t10713 l10713
def l10731 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10732 := AffineClosure.positive t10731 l10731
def t10733 := AffineClosure.negative t10731 l10731
def l10733 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t10734 := AffineClosure.positive t10733 l10733
def t10735 := AffineClosure.negative t10733 l10733
def l10735 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t10736 := AffineClosure.positive t10735 l10735
def t10737 := AffineClosure.negative t10735 l10735
def t10738 := AffineClosure.negative t10712 l10712
def t10739 := AffineClosure.negative t10657 l10657
def l10739 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10740 := AffineClosure.positive t10739 l10739
def l10740 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t10741 := AffineClosure.positive t10740 l10740
def t10742 := AffineClosure.negative t10740 l10740
def t10743 := AffineClosure.negative t10739 l10739
def l10743 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t10744 := AffineClosure.positive t10743 l10743
def l10744 : Linear 13 := ![1,-1,1,-1,-1,1,1,-1,-1,1,-1,1,-1]
def t10745 := AffineClosure.positive t10744 l10744
def l10745 : Linear 13 := ![-1,1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t10746 := AffineClosure.positive t10745 l10745
def l10746 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t10747 := AffineClosure.positive t10746 l10746
def t10748 := AffineClosure.negative t10746 l10746
def l10748 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t10749 := AffineClosure.positive t10748 l10748
def t10750 := AffineClosure.negative t10748 l10748
def t10751 := AffineClosure.negative t10745 l10745
def l10751 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t10752 := AffineClosure.positive t10751 l10751
def l10752 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t10753 := AffineClosure.positive t10752 l10752
def l10753 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,-1,1,1]
def t10754 := AffineClosure.positive t10753 l10753
def t10755 := AffineClosure.negative t10753 l10753
def l10755 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t10756 := AffineClosure.positive t10755 l10755
def t10757 := AffineClosure.negative t10755 l10755
def t10758 := AffineClosure.negative t10752 l10752
def t10759 := AffineClosure.negative t10751 l10751
def t10760 := AffineClosure.negative t10744 l10744
def l10760 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t10761 := AffineClosure.positive t10760 l10760
def t10762 := AffineClosure.negative t10760 l10760
def t10763 := AffineClosure.negative t10743 l10743
def l10763 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,1,-1,1]
def t10764 := AffineClosure.positive t10763 l10763
def l10764 : Linear 13 := ![1,-1,1,-1,-1,1,-1,1,-1,1,1,-1,1]
def t10765 := AffineClosure.positive t10764 l10764
def l10765 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t10766 := AffineClosure.positive t10765 l10765
def t10767 := AffineClosure.negative t10765 l10765
def t10768 := AffineClosure.negative t10764 l10764
def l10768 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t10769 := AffineClosure.positive t10768 l10768
def t10770 := AffineClosure.negative t10768 l10768
def t10771 := AffineClosure.negative t10763 l10763
def l10771 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t10772 := AffineClosure.positive t10771 l10771
def l10772 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t10773 := AffineClosure.positive t10772 l10772
def l10773 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t10774 := AffineClosure.positive t10773 l10773
def t10775 := AffineClosure.negative t10773 l10773
def l10775 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t10776 := AffineClosure.positive t10775 l10775
def t10777 := AffineClosure.negative t10775 l10775
def t10778 := AffineClosure.negative t10772 l10772
def t10779 := AffineClosure.negative t10771 l10771
def l10779 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t10780 := AffineClosure.positive t10779 l10779
def t10781 := AffineClosure.negative t10779 l10779
end W113Vega13.C00

namespace W113Vega13.C00.N10661
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10661
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10661.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,30794,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,80107,0x110201000111,[.raw 2 0x35fdfd5 31 0x12f021e351e323c3123305a2e1e2c01290182240a1f0c1d0c19301801d219]⟩,⟨2,48957,0x1001210111000,[.raw 2 0x1f7757f 31 0x1e351e323c3123305a2e1e2c01290182240a1f0c1d0c19301801d219012f02]⟩,⟨2,0x1bc2c,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,22630,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013302]⟩,⟨2,94953,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013002]⟩,⟨2,81593,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x39618,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,490,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x2d2cc,0x20110101100,[.raw 2 0x3fd775f 12 0x1320201340133012b020108]⟩,⟨2,34611,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013302]⟩,⟨2,53408,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013401330132020108]⟩,⟨2,12866,0x120100111100,[.raw 2 0x37df55f 12 0x13401330132020108012b02]⟩,⟨2,5816,0x1121001010011,[.raw 2 0x177ddf5 12 0x1340133012b020108013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10661.length) := [(876,0,0),(1955,0,1),(2024,0,2),(3083,0,3),(3474,0,4),(3088,0,5),(2635,0,6),(1480,0,7),(3002,0,8),(2156,0,9),(1643,0,10),(2028,0,11),(2203,0,12),(406,1,1),(0x3e90db,1,2),(3990,1,3),(3030,1,4),(3644,1,5),(1915,1,6),(2528,1,7),(3243,1,8),(1315,1,9),(1959,1,10),(1376,1,11),(1878,1,12),(45227,1,26),(54998,1,33),(0x100995,1,35),(0x14eca2,1,36),(0x4d3b4,1,44),(38723,1,50),(0x4e3b5,1,51),(0x17d960,1,52),(35947,1,53),(854,2,2),(2697,2,3),(2097,2,4),(3245,2,5),(2695,2,6),(2649,2,7),(3106,2,8),(1974,2,9),(2376,2,10),(1531,2,11),(1175,2,12),(0x52d31,2,25),(0x18e0ec,2,36),(41873,2,39),(72927,2,44),(0x24dcd7,2,46),(787,3,3),(2012,3,4),(905,3,5),(3292,3,6),(2094,3,7),(1285,3,8),(2915,3,9),(3274,3,10),(3525,3,11),(2594,3,12),(0x63eb1,3,13),(0x60518,3,25),(0x480412,3,36),(0x104949,3,49),(793,4,4),(1449,4,5),(2615,4,6),(3109,4,7),(1439,4,8),(2200,4,9),(3404,4,10),(2829,4,11),(2294,4,12),(0xe407a,4,35),(17364,4,39),(0xcfea0,4,44),(0x91bb5,4,46),(0x3724ab,4,47),(570,5,5),(2527,5,6),(2772,5,7),(1467,5,8),(3182,5,9),(3024,5,10),(3251,5,11),(2806,5,12),(147,6,6),(3273,6,7),(2069,6,8),(1973,6,9),(2050,6,10),(2445,6,11),(4238,6,12),(529,7,7),(3066,7,8),(2880,7,9),(1732,7,10),(2253,7,11),(1836,7,12),(0x25b360,7,44),(94478,7,46),(795,8,8),(2957,8,9),(2912,8,10),(3035,8,11),(3002,8,12),(935,9,9),(2243,9,10),(1644,9,11),(1941,9,12),(0x35929,9,36),(808,10,10),(2187,10,11),(2832,10,12),(837,11,11),(1717,11,12),(30,12,12),(18746,13,33),(92636,14,44),(11740,16,26),(48149,16,31),(8457,16,33),(0x52c60,24,35),(1593,24,39),(22544,24,46),(0x45f0d,25,35),(7481,25,39),(0x198c7,25,44),(0x3e367,25,46),(64799,25,47),(0x27c3c,25,52),(0xfc176,26,35),(18199,26,44),(950,30,50),(0x8f978,31,35),(0x21793,31,50),(44758,32,48),(0x1cccb,33,35),(0x2f670,34,36),(0x5dbb3,34,50),(0x82aa1,34,53),(0x583cf7,35,36),(50838,35,44),(0x29dadb,35,49),(0x1ff9ed,35,50),(0x1f5e50,35,53),(10568,36,39),(0x1bc0f8,36,46),(0xc2e21,36,47),(0xf2d49,36,52),(7282,39,50),(0x57b2c,44,53),(38187,46,50),(0x1a03ab,46,53),(16155,47,53),(0x5201c,48,53),(0x2b934,49,50),(0x2600d,49,52),(0x49e99,50,50),(96749,50,51),(0x7cbd3,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35794,![1,0,-1,4,1,-2,2,-2,-2,-3,2,-1,4]),(666,![4,31,32,-22,2,-24,-15,-4,-19,23,-5,26,40]),(1256,![12,11,-25,40,23,-15,12,-13,-18,-20,15,14,8]),(553,![20,-9,1,9,-19,-5,-40,40,-15,-12,11,1,27]),(84,![4,32,21,-20,9,-8,-21,-37,1,-2,-2,7,40]),(1838,![31,35,1,-40,-36,-38,33,11,-27,11,37,19,-23])]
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
theorem conclusion : AffineWireTree.Solves t10661 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10661

namespace W113Vega13.C00.N10664
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10664.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xccde48be0ac64,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x5a989e148ee54,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013002]⟩,⟨2,0x1d504d7734918,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x17010a5bb13a0,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x6535e095b0638,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12b0205360a35053405320531052e0a220620021a020f1915]⟩,⟨2,0x1554891325e558,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x5664a2dc51bb4,0x110211000111,[.raw 2 0x35f5fd5 21 0x5350a240220021f021b0219020e0a070f11012e02]⟩,⟨2,0xa99d69aae0618,0x110201000111,[.raw 2 0x35fdfd5 23 0x12f020532053105300f2e0a24021f02190418020d1413]⟩,⟨2,0x8b40b11e90e5c,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0x547393e56f928,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0xd4462d0468618,0x20110101100,[.raw 2 0x3fd775f 12 0x1320201340133012b020108]⟩,⟨2,0x2c0f674d4537c,0x120100111100,[.raw 2 0x37df55f 25 0x5360a35053405320531052e0a220620021a020f1915012b02]⟩,⟨2,0x729a0856a828,0x1121001010011,[.raw 2 0x177ddf5 12 0x1340133012b020108013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10664.length) := [(0x182fc3ee25abf8,1,24),(0x3ccd861147f788,1,32),(0x1db5f5a0646388,3,25),(0x4c7e9d72eee104,3,32),(0x3efbbccc44f994,3,49),(0x6f8a603e01c834,7,53),(0xed6a305106368,13,44),(0x727a4ddb362c,14,39),(0x33660e73b3be18,14,53),(0x13ca495d3d5a98,14,54),(0x22dd3130568e50,15,35),(0x4e808e0045878,15,55),(0x185ac6429754a2,16,55),(0x1df1ddb1084988,18,36),(0x46adf8304e148,19,54),(0x10490b645b9c48,22,25),(0x17456809bca20,24,26),(0x352c77e5804968,24,35),(0x2ce31f1868dac,24,39),(0x3840634d25f0c0,24,46),(0xb634b569b66c,24,48),(0x40d45b0800648c,24,53),(0x9fdcaf1e0a210,25,26),(0x9da29dac8d3a8,25,30),(0xb93f8f6d43270,25,32),(0x35828ff134f998,25,35),(0x967318fb94f8,25,39),(0x246ba6d0939200,25,44),(0x337349dc6e90c0,25,46),(0xca08dd87ecc74,25,48),(0x1d192db45f574,25,49),(0xc265bfaaf72a0,25,50),(0x19c48b47e860d8,25,53),(0x1a8e1ac3344f8c,29,52),(0xd4921a57e1efa,29,55),(0x5d7403b56351c,30,52),(0x237c2e11b13a08,30,53),(0x5ead0432d78a88,31,35),(0x9787799439c9c,31,50),(0x40894e431c4930,32,35),(0x1f5e471bdbb660,32,36),(0x193340f921b8cc,32,44),(0x3b2fd03f7436c6,32,46),(0xb799f4acf6520,32,49),(0x9e220f11b19dc,32,53),(0xae7a88801e3e8,33,35),(0x6d2965c0ad04a0,33,36),(0x173fd4e8e8966c,33,49),(0x107e373fd88830,33,54),(0x1e78599655bbe,33,55),(0x1f01528d23122a,34,55),(0x595d66494c3d88,35,36),(0x663ff3ce9fd324,35,49),(0x134a1b91099a34,35,54),(0x8aa80483e74b6c,36,46),(0x1b6349940b1b50,36,49),(0x4f014f74aaf578,36,52),(0x15579dafda6b0,39,54),(0x28715bd50311a8,43,43),(0x496c98cefeb16e,44,44),(0x6c34c538cd11a,44,49),(0x6226b039ee9086,44,51),(0x79f20dcb4300e,44,52),(0x13e623b5d5192,44,54),(0x6427cab35c0cab,44,55),(0x116bed68e311b0,45,49),(0x103d9072f14c26,46,51),(0x1c4d6d2a0e9321,46,55),(0x47eed5caf13b1a,47,54),(0x2be4a0526256f8,48,52),(0x37dc7053d27f30,49,50),(0x27679575ea76e6,49,51),(0x1790757b883dce,49,55),(0x744b6d2742da52,50,50),(0xff5a4b51c187b,50,55),(0x12bec5ce6dc26a,52,54),(0x61e8e46ce782ae,53,53),(0x1b04196d7b0a02,53,54),(0x8a70007cbbb5d,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t10664 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10664

namespace W113Vega13.C00.N10666
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10666
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10666.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x26a3b3f669ed4e4949764,0x1001010111200,[.raw 2 0x1f7757f 6 0x13802012f02]⟩,⟨2,0x19e8cab903f6b7f6bf0f2,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x637599d8b763ed9d6100,0x1001210110000,[.raw 2 0x1f775ff 10 0x137020704012f020304]⟩,⟨2,0x16cddbc2a9c1b2ae75dc6,0x112011000011,[.raw 2 0x35f5ff5 10 0x130020138012f012e06]⟩,⟨2,0xb5db93d45b20364b9072,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13702012a01290128012701261421461f141a01af11]⟩,⟨2,0x1698b5ef8126d9c703980,0x110211000111,[.raw 2 0x35f5fd5 21 0x5350a240220021f021b0219020e0a070f11012e02]⟩,⟨2,0x15f29d4875080672715ec,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013002]⟩,⟨2,0x7e5ee4e22bde09dbbb2c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013002]⟩,⟨2,0xd26631fe9cc0f4217666,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b0205370f3505320a31052c0c20021d041a020f1e13]⟩,⟨2,0x181a575f689a20048b4,0x120100111100,[.raw 2 0x37df55f 23 0x5370f3505320a31052c0c20021d041a020f1e13012b02]⟩,⟨2,0x8bc9413f23678417eef8,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x11c9dc481648f1e666288,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0x5c6dbc5edd5d6d6ecb34,0x110101000211,[.raw 2 0x35ddff5 6 0x12f02013802]⟩,⟨2,0x2f8e49de6e7502885286,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013702]⟩,⟨2,0x67fed25483a873398ed8,0x20110101100,[.raw 2 0x3fd775f 12 0x1320201340133012b020108]⟩,⟨2,0x33e1d61409369f958118,0x1020110101100,[.raw 2 0x1fd775f 12 0x1330132012b060134020104]⟩,⟨2,0x4d424d1e0f1c6216d1b2,0x1121001010011,[.raw 2 0x177ddf5 12 0x1340133012b020108013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10666.length) := [(0xa966a5d5279443953d5c,3,13),(0x199695df3e28473c811b4,3,15),(0x4794458fdeb894dadd6a,6,39),(0x312ad09dc1f9fe1ea25ce,13,44),(0x1f2ed129a7662cba715ce,13,46),(0x2b008435bb2b79866748,14,31),(0x1c1bf66b9e3f42e5b832,14,39),(0x6dc3193b1f82962c04ed6,14,53),(0x3e52a5dcf44775dc67150,15,35),(0x3720a550792959cede0b8,15,44),(0x5629c9e5d83fd0e5564c,15,51),(0x999c23e7305bad8f463c,15,53),(0x1896ab0d9218fb253f4e8,16,51),(0x66e5cdb9c2cb744bd5648,18,36),(0x15a7e2db96410bb6f2f02,18,54),(0xc816af323b2d77dd361e,18,56),(0x467150525e45e9fa38538,22,25),(0x378005808aa75a6705d08,22,36),(0x142ae92560ca7204f1d1c,23,49),(0x3af39e52c90cf2bc673a,24,49),(0x43e8a05dad16034b1b210,24,53),(0xdd46f93241a354358c172,24,55),(0xe285052f041a0dbeb018,25,25),(0x253d3b15548f68bf99e0,25,28),(0x53a848c8d1b81110fa80,25,29),(0xe705147751b9909dbd14,25,32),(0x3b307f306b769c8ba6664,25,33),(0x37e4ca845eb73558c0b8,25,39),(0x257da60ce214a4dd8614,25,44),(0x55068b31525de2ceda0e2,25,46),(0x4baa3c0749d270292fc08,26,35),(0x4a64bdcb6d3fe7d8f1158,26,49),(0x2ea5c12c49da324bcbe68,26,50),(0x2bb51ea402a39bd768d50,26,56),(0x312c934e0563f826b64d8,28,36),(0x3f961b9b11bee113758,29,32),(0x2b6e62b29d06e5fbe2520,29,52),(0x18856aa61019b667515c,30,30),(0xbb73f39e470695286550,30,31),(0x106d8312837e6715ef984,30,50),(0x6ef3f83a0cc1688d29cbc,30,53),(0x2d161cda1005c27a8be70,31,35),(0xd407899c59888b8b8d0e,31,49),(0x8c83f3cac247cfce1e4de,31,50),(0x1f7ff9b9a24427a7be48,31,53),(0x22c76fd674c7274c9acba,32,44),(0x96aecc487eea7ef2be82c,32,46),(0x130bb08c1bbb0a7050d8c,32,49),(0x4ab539f1e64535de3701c,32,54),(0x5bcc581510c5d99853dbc,33,35),(0xa0131ec38658a59ad6bc8,33,36),(0x556f684c5cb5e8928b5e0,33,44),(0x835a35b21d9c69f7da29c,33,51),(0xd2015f2ff6d5c451d1b6,33,54),(0x1490abe7ae6a58fe5ae0e,35,38),(0xb580429bc3ace5e80e16,35,40),(0xcb8586905c8badd2ad54,35,41),(0xa4252bd97eca6c164ac,36,39),(0x249f8a30576970473d08,38,46),(0x3b381297da432ae4e090,38,55),(0x14d29ba849fea391c258,39,54),(0xb6ad4165ed580da242b,39,55),(0xd57f0ca313fd58367662,39,56),(0x12625b82dc4a4046ee6b,40,49),(0x7b24173ef2fce5f879e,40,52),(0xa8cc2db9856ec2507ef,42,50),(0x3620961d2a5f5665ee7e7,43,43),(0x2d8345c7dd167034c182b,44,44),(0x49a5ac14e09120b8a73a,44,45),(0xb898145157f1ee8235d7e,44,56),(0xf65885b97c2854717771,48,48),(0x78e5cdb626411f5233075,50,50),(0x1d197e9e8d8e9d319f1d,51,51),(0x1d68cb8b2120bf957d938,53,53),(0x77f867e22a125c809c08,55,55)]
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
theorem conclusion : AffineWireTree.Solves t10666 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10666

namespace W113Vega13.C00.N10667
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10667
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10667.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x56145953366,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x9628a16f4be,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x53a6b26a918,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0xc281dea12,0x1001210110100,[.raw 2 0x1f775df 21 0x5370535022002190418020e0a070a0f0138020304]⟩,⟨2,0x8548eb8beda,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x478c5f97888,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x493f8855670,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x61dc08738c2,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013802]⟩,⟨2,0x5b5d26e6f32,0x110201001011,[.raw 2 0x35fdf75 21 0x13802030405370535022002190418020e0a070a0f]⟩,⟨2,0x34596a149c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013002]⟩,⟨2,0x73908228818,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013702]⟩,⟨2,0x56a745c7526,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b0205370f3505320a31052c0c20021d041a020f1e13]⟩,⟨2,0x1621628230dc,0x120100111100,[.raw 2 0x37df55f 23 0x5370f3505320a31052c0c20021d041a020f1e13012b02]⟩,⟨2,0x5bbc6024e50,0x1101001210011,[.raw 2 0x177ddf5 31 0x28380537143414330a31052c2823081a0c1904130a11060e28013c1b013202]⟩,⟨2,0x38e0afc8e88,0x1121001010011,[.raw 2 0x177ddf5 29 0xa380f370a360a340a330f2c1423042104190211060e040d1e19013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10667.length) := [(0x54bb03adf62,2,39),(0x9929e8b21942,2,56),(0x80ddb4b33270,3,13),(0x5f59ffeb13c,3,25),(0x14800f081878,3,43),(0x14e471abd6a4,6,24),(0xdb438fbada4,14,14),(0x6c0d09a9a6a,14,44),(0x29d89f09555a,14,53),(0x2d8e3d552b4,15,35),(0x1ebf0a67dc74,15,49),(0xa98806ab05c,17,25),(0x1ce3376d6a00,17,54),(0xd85008e5b24,18,36),(0x5bcc134c686,18,54),(0x66fd9b9388c,24,24),(0xdb7a50796e8,24,32),(0x1feb514fb616,24,43),(0x65658ddd61e,24,55),(0xe5d7a3ad204,25,26),(0x534991312a6c,25,35),(0x22813fe0c3a,25,39),(0x54e7a117786,25,44),(0x24c0ed1a267e,25,46),(0xedf90747f74,25,49),(0x3ba6b503f830,25,52),(0x10e569a21c0a,25,53),(0x53ea17bb9fb8,25,56),(0x3d12dc7bf64,26,32),(0x4bd897a0cb00,26,35),(0x7541ebe32248,26,36),(0x1ffbba77ed24,26,49),(0x6a94fb8cd5c,28,36),(0xeefae50e590,29,52),(0xbeb32bf8f4,31,31),(0x1aad88de8f8,31,33),(0x38ae403909b4,31,35),(0x511fa275630,31,36),(0x132047b0a0c,31,43),(0x1abf8b127324,31,44),(0x22b36391af08,31,53),(0x3c71587f494,31,54),(0x42758781810,32,32),(0x3edaf8c4ad80,32,35),(0x87d96e8cd0a,32,49),(0x1b2ef60f32ce,32,50),(0x11e49cbb5ac0,32,55),(0xbdebce635ec,33,33),(0x8e7f692bc718,33,35),(0x4f7158afa668,33,36),(0x3e9dc3ea7a32,33,49),(0x149b35a6b6c2,33,52),(0x2e097023dbe,34,52),(0x32fc464aec08,35,49),(0x8f6b49687b6e,35,53),(0x5675e9f64eb4,36,53),(0x13e8cee5721fe,36,56),(0x34ca50bf2d9b,43,44),(0x1704b811edf,44,45),(0x18758bcc295,44,49),(0xa7274f08935,44,51),(0x21ffc1caabb,45,49),(0xe57e303f04f,45,52),(0x411f42eca737,46,51),(0x896b4ff74d3,46,52),(0x20a7f0ece213,49,50),(0x28ed734dd99,49,51),(0x3b6b0a84b1dc,49,52),(0x3cf3c1c2f591,50,50),(0x1a7532753b97,51,52),(0x68be8302bb1,51,55),(0xaa3f4d0b54,52,53),(0x2a12504ce573,52,55),(0xcea01e1a53aa,52,56),(0x4bc2e0e0d212,53,54),(0x9ed7afd03722,54,56)]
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
theorem conclusion : AffineWireTree.Solves t10667 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10667

namespace W113Vega13.C00.N10668
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10668
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10668.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x798b506eb1a6,0x1001010110002,[.raw 2 0x1f775ff 10 0x136020404012f020304]⟩,⟨2,0x4e0eb5154b08,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b020a3505320531052e0620021a020d0f0f]⟩,⟨2,0xc61727476590,0x1001210111000,[.raw 2 0x1f7757f 23 0x5320a310a2e052b0a24021f021d021904181413012f02]⟩,⟨2,0x5661010b37ba,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x51172f11b9da,0x110101001112,[.raw 2 0x35ddf57 10 0x12f0203040136020404]⟩,⟨2,0xf9e949ee010,0x110201000111,[.raw 2 0x35fdfd5 23 0x12f0205320a310a2e052b0a24021f021d021904181413]⟩,⟨2,0x2e7b33db806a,0x1001010200011,[.raw 2 0x1f77ff5 24 0x136020104012a012901280127012614214620141a01af11]⟩,⟨2,0x5398026f2766,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110136020104]⟩,⟨2,0x451e1c65cf48,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0xc8f0e0593e0,0x20110101100,[.raw 2 0x3fd775f 12 0x1320201340133012b020108]⟩,⟨2,0x427fe6495eac,0x1001011200011,[.raw 2 0x1f75ff5 23 0x13602060201060a3505320531052e0620021a020d0f0f]⟩,⟨2,0x38e4b77bbd26,0x120100111100,[.raw 2 0x37df55f 19 0xa3505320531052e0620021a020d0f0f012b02]⟩,⟨2,0x1653f74bcb8a,0x1121001010011,[.raw 2 0x177ddf5 12 0x1340133012b020108013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10668.length) := [(0x3c719a4e60324,1,14),(0xebd5b6a2f634,1,25),(0xde28010eee0,1,33),(0x3042b30b9d0cc,3,13),(0x1bc4ccb1bfb04,3,24),(0x10aa079ca56c8,3,36),(0x479ae5fb0500,4,39),(0x292e4e994ca6,6,38),(0x22b6402a5530,6,52),(0x2ca981e9fcb2,7,39),(0x47e2d1bc719b8,7,53),(0x45c8dafd9ad62,7,54),(0x1258bae3c24,13,39),(0x20862d2e962e2,13,46),(0xcd9dade71ea4,13,48),(0x114476167a7ba,13,52),(0xe4fed506c1ec,13,54),(0x1a5f4371c30,14,14),(0x589db44a1a28,14,43),(0xf7ed5318b09e,14,44),(0x10d5e661f8f4c,15,35),(0x1e1e50f4ec65e,15,49),(0x25e090844e18,17,24),(0x1be09bb033e0,20,25),(0x2b8f6ac9dee8,24,26),(0x133e0360e690,24,39),(0xdff71e6785ae,24,44),(0x2df0f14c76028,24,46),(0x86af330fc7a6,24,51),(0x12d7860b1ea2a,24,53),(0x1da1d146e0ca0,24,54),(0x4ea8ef74e7a0,25,25),(0x63d88cdaf44c,25,26),(0x8a3c38cb9e90,25,29),(0xc277f3be340,25,30),(0x4f912d260328,25,34),(0x1ed72d61fd6,25,39),(0x7f3141c49d74,25,44),(0x238b18cd760a4,25,46),(0xacabebfeb520,25,49),(0x2a1d02f116c2,25,53),(0x1033e15805960,25,54),(0x110d3af80bf4,26,26),(0x5d7febebc8b4,26,36),(0xa42764f76068,26,51),(0x681be61c9f5c,29,32),(0xcde788fe7f3e,31,44),(0xd488a91d6f94,31,46),(0x7e46ddc42ad2,31,50),(0x25f81ab84d3dc,32,36),(0x76780620b4e,32,39),(0x122b5ee08292a,32,46),(0xb22a498aa32e,32,52),(0x58d21da39dc0,33,33),(0x21f6eaefb2e60,33,36),(0xa2073ef8e21e,33,46),(0x3bfe7fd7b108,33,49),(0x158dceae0f6d4,33,51),(0x852640f367cc,35,49),(0x1d577df0242c4,35,50),(0x4ae43ca27eece,36,44),(0xe4b1f2837686,43,49),(0x21dd5c7aae64d,44,44),(0x43ae51ba6312,44,49),(0x25d9ac130f884,44,51),(0x8698d1ceb053,49,50),(0x1eebe0f929c22,50,50)]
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
theorem conclusion : AffineWireTree.Solves t10668 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10668

namespace W113Vega13.C00.N10670
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10670
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10670.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x16b2b6cca0f90,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x23e843db6b154,0x1001010111200,[.raw 2 0x1f7757f 6 0x13502012f02]⟩,⟨2,0x519ae815e9d6,0x110201000111,[.raw 2 0x35fdfd5 23 0x12f0205320a310a2e052b0a24021f021d021904181413]⟩,⟨2,0xab1d7a32a70a,0x110101000211,[.raw 2 0x35ddff5 6 0x12f02013502]⟩,⟨2,0x2ac5cd70e8686,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,0xfa232e1098b4,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0x4ec8ff91ba08,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013002]⟩,⟨2,0x8b304365406a,0x1002100111100,[.raw 2 0x1fdf55f 10 0x135012f012e06013002]⟩,⟨2,0x11eead12d0cda,0x112011000011,[.raw 2 0x35f5ff5 10 0x130020135012f012e06]⟩,⟨2,0x2ec4177a842e,0x112011000111,[.raw 2 0x35f5fd5 10 0x1350130012f06012e02]⟩,⟨2,0x11449de0371d6,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10670.length) := [(0x695e98da888c,1,25),(0x1dd863156d91b0,2,52),(0x1e9cbcfab6360,3,33),(0xb92055362ac78,3,44),(0x1ea8d9ced4d37e,4,46),(0x93b1472b115f0,12,33),(0xa110ae7a7510,13,32),(0x61f58fef13e0,13,33),(0x107881d049bcec,13,35),(0x4104e2d994dfc,13,44),(0x2d397eca556f4,13,46),(0x8473d4f6fe88,13,51),(0xc2b75d23a150,14,14),(0x696438bcb2440,14,35),(0x4eacb52974de,14,52),(0x5b381ba4f2a8c,16,35),(0x187e87d1cf6bc,16,51),(0x15786e22535ac,18,35),(0xbc18d94becd2,18,51),(0xbe1f554aea9c,19,51),(0x4955ee060a88,20,25),(0x70083a573f8e0,22,35),(0x74399d0e49328,23,36),(0xaba497b9408,24,24),(0x2e2a6984ac,24,27),(0xabd416298680c,24,34),(0x5c7af215bec6a,24,46),(0x64b81111ffa0,25,32),(0x115afab18b2c8,25,33),(0xe9ab7f8535f44,25,35),(0x1a26fbf62c51e,25,44),(0xb14498bb63912,25,46),(0x29f7700a602c,25,47),(0x553a315a81cc,25,50),(0x2b497d2127110,26,36),(0x8bd1d5d0e7aa,27,47),(0xa6883529b7d8,29,51),(0x5348a2ab4d154,30,35),(0x76476c55e5658,31,35),(0x34350ebed4c70,31,36),(0x2d3d02536d3c,31,44),(0x249db9f825ec8,32,33),(0xf1042751cf80,32,43),(0xd8fbb987cc8d8,32,46),(0x2cb7a8c36f6b2,32,51),(0xf212e8101757c,33,35),(0x172fd2c70e17e0,33,36),(0x4c7a0e7741d74,33,44),(0x2271c3cf2fd10,33,49),(0xbd6e558310d6,33,51),(0x4eacb52974de,33,52),(0xc776de9992d4,35,35),(0x11452625a0f5e,35,40),(0x7701fb508524,36,39),(0x14ff8aaee9a71c,36,44),(0x2d9b8cf950cb8,36,46),(0x6450d8214e08,36,52),(0x19eb7054e8ac,39,47),(0xb16b815475b,39,51),(0x62d8e20590e2,39,53),(0x2fac3e541c39,42,50),(0x6c8df893eab38,43,43),(0x22548aca108f3,43,53),(0x69349252fa4d8,44,49),(0x82c177d1f6535,44,53),(0xc4afc4e7a42b,45,46),(0xc4afc4e7a42b,45,49),(0x1a098f3c66f23,45,50),(0xb9aee141572de,46,53),(0x910b7c23b7ae3,47,48),(0x57c261923c583,48,50),(0x26dba31b8f96,49,51),(0x6b581e97ef31b,50,50),(0x3eea8427d5ba4,50,52),(0x173375aacd126,51,51),(0x77109851168c,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t10670 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10670

namespace W113Vega13.C00.N10674
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10674
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10674.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3c249c7420b74f6,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013302]⟩,⟨2,0x1ad94e9d613ba18,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013302]⟩,⟨2,0x120a0cf25797a28,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0x10cec9cd4c1446e,0x1001210111000,[.raw 2 0x1f7757f 23 0x53605320531052e0a24021d04180217020d1413012f02]⟩,⟨2,0x13987af38df6106,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x2217254e0b8394c,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0xaad69ecc7abf5e,0x1001010111120,[.raw 2 0x1f7755f 10 0x1360204020206013502]⟩,⟨2,0x323dd38f3132a52,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x1f7c2b1ab95d3b6,0x110211000111,[.raw 2 0x35f5fd5 17 0x53814240220041b0219020e0f0d012e02]⟩,⟨2,0x57da735c052bd5a,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x1e60e1ad82a85ee,0x110101000021,[.raw 2 0x35ddffd 10 0x1350201360204020206]⟩,⟨2,0x11473efb8567080,0x1001010101120,[.raw 2 0x1f7775f 10 0x1360202040135020404]⟩,⟨2,0xe3a3f4709b9a3c,0x110011002111,[.raw 2 0x35f5fd5 10 0x1380137012b06012e02]⟩,⟨2,0x9e12c91df1d81c,0x1011010200011,[.raw 2 0x1d77ff5 8 0x12b022204013702]⟩,⟨2,0x653872380522214,0x100102111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x14193f4362bde32,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13202053805350533052e0a23021d04190211020e0a13]⟩,⟨2,0x238863ef6e24d44,0x1011010002011,[.raw 2 0x1d77ff5 6 0x12c02013702]⟩,⟨2,0x3c808b88bc9b2a,0x1101001210011,[.raw 2 0x177ddf5 23 0x53805350533052e0a23021d04190211020e0a13013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10674.length) := [(0x1feec1d2a9598ee,2,39),(0xe9466d5fb12c1a,2,42),(0x6d8cbf8b15a512c,2,54),(0x10052c4b420ef5a,4,40),(0x4705c2e55eebc78,4,54),(0x45653fe9df434a0,13,13),(0xbe6321aa0dbb4f4,13,36),(0xc1034d6f7bc66cc,13,44),(0x8cbaded6ae5a09a,13,50),(0x93088bd81ca0d90,13,53),(0x177eabd7d7c8c6c,13,54),(0x7a133e4f74f490e,13,56),(0x316fd4fc1df7cb8,14,24),(0x9ef5aecad46c2d6,14,48),(0x7617bc42ec7d36,14,50),(0x3c528cbec195646,14,55),(0x197e0778c1a4ca8,15,53),(0x4009b9728cd5956,15,56),(0x11cb170888f600c,16,56),(0x1b578495bb6b3b2,17,56),(0x1a78887d4966c88,18,51),(0x16d0b60eeb9965a,21,53),(0x81566d4e13473e4,22,25),(0x204667c778de7f5c,22,36),(0x136267e402003962,22,56),(0x1583b27a1a889d4,24,46),(0xa49d3ea0560542,24,48),(0xa6251f21ec66bfe,24,49),(0x3eb7ed1ee916620,24,54),(0x8ed2697cf5de660,25,29),(0xba8ab10eb5e9414,25,32),(0xa30b646cea371e4,25,35),(0x11130bb8a4fe1460,25,43),(0x81260bd3491b45c,25,44),(0x8f1340b0dfb3dd0,25,46),(0xc0e7c82986d926c,26,35),(0x803693213b95032,26,49),(0x458a1b4872e80b2,26,51),(0x29f5879174977a0,26,53),(0x7c416689e43f24,26,54),(0x938f5b9b8cfd74,26,56),(0x1aea3335fa7e140,28,56),(0x625ac617f24c4a4,29,48),(0x1de2680125060a2,29,49),(0x7eccdadfc43303e,29,50),(0x78e5f0350f5e1d0,29,53),(0x4e72828e229b368,30,35),(0xb4cea0c6639b87c,31,35),(0x5f355c26860ea7c,32,32),(0x4e1d63f28fbf6b8,32,33),(0xa11037a624088,32,40),(0x11a6be21a53d0864,32,44),(0x2c3d1d07844f08,33,35),(0x4706c78628f2594,33,36),(0x2522d5f0b006e8c,33,45),(0x17f8f929d8e6850,33,49),(0x7d84bd59231d358,33,51),(0x191edcd225eec422,33,53),(0x4c5c1737c154840,33,54),(0x8b6992e841eff2c,33,56),(0x1e2ccadd0796932c,35,55),(0x22c213e48c3877f,38,46),(0x6c23f103a22e00,38,50),(0x46807b2be38f0d,39,56),(0x37e84e16611bbb,40,56),(0x3abcad9b9b75f0e,45,45),(0x3abcad9b9b75f0e,45,54),(0x281a0804707d73e6,50,50),(0x59b9677361aaa92,51,51),(0x422d55393780f54,51,54),(0x259beb979c967987,51,55)]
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
theorem conclusion : AffineWireTree.Solves t10674 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10674

namespace W113Vega13.C00.N10676
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10676
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10676.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,71700,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x1bf62,0x1001010111120,[.raw 2 0x1f7755f 10 0x1360204020206013502]⟩,⟨2,0x19136,0x1001210111000,[.raw 2 0x1f7757f 33 0xf394b3628323731282e0f2c032801a0240a21201d10194e180a0d02931b012f02]⟩,⟨2,6879,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,44898,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,80089,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013302]⟩,⟨2,24147,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013302]⟩,⟨2,47926,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,85255,0x110101010021,[.raw 2 0x35dddfd 10 0x1350204040136020204]⟩,⟨2,8391,0x110211000011,[.raw 2 0x35f5ff5 10 0x130022404012e020204]⟩,⟨2,0x211fe,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,26092,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,1213,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x31597,0x10110201100,[.raw 2 0x3dd7f5f 21 0x13202053905350a330a23041d021a0219020e0a11]⟩,⟨2,48356,0x100102111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10676.length) := [(2342,0,0),(4896,0,1),(4891,0,2),(4499,0,3),(4876,0,4),(4467,0,5),(4500,0,6),(5183,0,7),(4511,0,8),(5471,0,9),(4462,0,10),(5282,0,11),(3975,0,12),(2191,1,1),(4849,1,2),(4313,1,3),(4858,1,4),(4627,1,5),(4676,1,6),(4887,1,7),(4745,1,8),(5159,1,9),(4888,1,10),(4690,1,11),(4421,1,12),(2400,2,2),(4831,2,3),(4660,2,4),(4707,2,5),(4718,2,6),(4699,2,7),(4689,2,8),(4686,2,9),(4508,2,10),(4902,2,11),(4675,2,12),(83707,2,24),(0x11c184,2,25),(0x13834d,2,34),(0x2ea4b0,2,36),(0xa5f12,2,43),(0x29b21d,2,44),(0x982b7,2,50),(0x1b1383,2,52),(0xc4d96,2,56),(2340,3,3),(4827,3,4),(4467,3,5),(4424,3,6),(5283,3,7),(4452,3,8),(5134,3,9),(5715,3,10),(4641,3,11),(4569,3,12),(2302,4,4),(4923,4,5),(5021,4,6),(4294,4,7),(4923,4,8),(4378,4,9),(4301,4,10),(4559,4,11),(5026,4,12),(0x1d97b9,4,44),(0x22d010,4,45),(0x2bf637,4,46),(0xdef8c,4,48),(0x23461,4,50),(0x1a346a,4,53),(0xcdf99,4,57),(2318,5,5),(4595,5,6),(5072,5,7),(4670,5,8),(5111,5,9),(4979,5,10),(4851,5,11),(4400,5,12),(2178,6,6),(5227,6,7),(4665,6,8),(5109,6,9),(4932,6,10),(5150,6,11),(4231,6,12),(1892,7,7),(5021,7,8),(3783,7,9),(4119,7,10),(4215,7,11),(5658,7,12),(0x4b96ef,7,35),(0x2f876b,7,44),(2337,8,8),(5084,8,9),(4741,8,10),(4917,8,11),(4379,8,12),(1935,9,9),(3470,9,10),(4598,9,11),(5335,9,12),(2629,10,10),(4140,10,11),(5989,10,12),(2253,11,11),(4857,11,12),(2168,12,12),(0x6dc9b,12,57),(7602,13,45),(1581,14,26),(85360,14,31),(48103,14,33),(0x6044f,14,35),(71382,14,49),(70700,14,50),(0x4e2e5,14,55),(49659,24,35),(0x29df9,24,57),(83771,25,29),(27287,25,33),(0x8bd78,25,35),(279,25,45),(0x7a006,25,46),(85741,25,49),(0x29098,25,57),(0xc26c1,26,35),(0x26afc,26,49),(0x4a6ef,26,51),(24159,26,57),(0x2fd3a,29,36),(0xffca3,31,35),(38100,32,32),(0x699c0,32,36),(25849,32,45),(0x28dae,32,50),(0x1de00,33,33),(0x77e1d,33,35),(0xb4e21,33,36),(35443,33,54),(0x62e32,33,55),(0x55ade,34,57),(0x192b0,35,52),(8083,35,54),(0xe1070,35,55),(0xeaf05,35,57),(0x1f2a11,36,44),(0xc7eb4,36,46),(76483,36,54),(0xe7315,44,57),(52350,45,54),(39475,45,55),(0x5f11a,46,55),(0x939d9,46,57),(34715,49,49),(0xa8804,50,50),(0x56344,51,51),(65996,51,54),(0x145a88,51,55),(17816,54,57),(0xa5006,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(260,![27,18,9,13,-7,-2,-6,-5,-4,1,-40,21,-10]),(285,![9,-3,0,14,6,-7,-40,24,-9,-7,25,21,-4]),(43,![15,-39,1,-25,2,7,17,-16,15,-4,26,-40,18]),(1427,![3,3,0,-33,8,6,21,-11,14,19,-40,3,-20]),(275,![26,17,-1,27,-17,13,11,-35,9,-40,-37,-6,30])]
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
theorem conclusion : AffineWireTree.Solves t10676 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10676

namespace W113Vega13.C00.N10678
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10678
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10678.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xcc8710ccba8bac22e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013302]⟩,⟨2,0x1a9cc08103abc63db8,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x19058f1dd3223ad010,0x1001210111000,[.raw 2 0x1f7757f 29 0xa3a19360a320a310a2e01281e240221081d02191218020f4619012f02]⟩,⟨2,0x900c921b445742102,0x1001010111120,[.raw 2 0x1f7755f 19 0x53a05390a360420021a0218020e0a0f013502]⟩,⟨2,0x1146a3cbe8865ca29a,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013302]⟩,⟨2,0x3dbcf61c4eba991640,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x16d3bd285ed6fc9d4a,0x100102111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0x18e94a9faa8919d922,0x100101211100,[.raw 2 0x37ddd5f 8 0x13702012b022204]⟩,⟨2,0x351e3ca2a554432ad2,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x9c775a67b3921a482,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0133013206013002]⟩,⟨2,0x1ce18cea46bb8779b2,0x110211000111,[.raw 2 0x35f5fd5 25 0x5390537053505320a24021f021b0219040e0a071415012e02]⟩,⟨2,0x1be93e19051706a5e6,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0x165ad8a524c43ce9fe,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x4b20ac0201163aeeb0,0x110101000021,[.raw 2 0x35ddffd 19 0x13502053a05390a360420021a0218020e0a0f]⟩,⟨2,0x1c7112956ee3456b84,0x100101112100,[.raw 2 0x37dd5df 6 0x13702012c02]⟩,⟨2,0xb52f697488893a30e,0x1001010101120,[.raw 2 0x1f7775f 27 0x1360202040a3a0a39143505320531052e022104200219020d1915]⟩,⟨2,0x18e787555d72d4a304,0x111021000011,[.raw 2 0x357dff5 10 0x13002013a0133013206]⟩,⟨2,0x526a1a926b9ab44b8,0x10210101100,[.raw 2 0x3df775f 27 0x13202193a0536143519330a2e061d041b021a02120211040e2317]⟩,⟨2,0xcefaf66b3af173546,0x10120101100,[.raw 2 0x3ddf75f 23 0x13202233a05390a37143505331931021b021a060e2813]⟩,⟨2,0x766d88378e8438c92,0x10110201100,[.raw 2 0x3dd7f5f 27 0x132020f3a05360a350f333223061d021a041302120211040e2317]⟩,⟨2,0x1a28604c5b82d4296,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13a020132020b04]⟩,⟨2,0x19cf69d1f9e0aed080,0x1101201010011,[.raw 2 0x177ddf5 27 0x193a0536143519330a2e061d041b021a02120211040e2317013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10678.length) := [(0x2ab35f465f8207e1bc,13,32),(0x29b4c43fc9c24ee48,13,33),(0x49afa02140c1714852,13,58),(0x1bbd58c81d31e17c04,14,14),(0xe7d537ce61f296a94,14,27),(0x101c722ef9d5a76158,14,31),(0xa43baf39eb2cdb08e,14,48),(0x42c97bdaf3cd21bcbc,14,54),(0x324ed0e1361c5ef134,14,57),(0x262c014c874c0ee080,15,32),(0x1549b0b36ffd92f89c2,15,44),(0x5e4b1d6acb4c02c1c,16,35),(0x37b22b704aeb2448,16,45),(0x37b22b704aeb2448,16,51),(0x69702e164ee17b65da,17,55),(0x310f00c32dffa0a1a,18,49),(0x7aef4dbd3ff67bc4e6,18,58),(0xa5a0a0f8e6d9910c8,22,49),(0x18f745dfcbe4ba00e6,22,54),(0x111766cebb2bbc6b1e2,22,58),(0x229633c0fc2fc03934,24,24),(0x382b5df0e337b1b51c,24,46),(0x19543a4401604569f4,24,56),(0x4d1ada8a86eda03190,25,32),(0xedd7cdd7bc166f23de,25,44),(0x38a68e9f7d4b5bf31c,25,46),(0x23ddbbebfb6dea66f4c,26,35),(0x5044cef96da023dc9e,26,51),(0x1f34522c2ecb6808fa,26,54),(0x2827810c7b7aaf2792,27,50),(0x4590ae940b9188ded8,27,53),(0xf5dbd66f6d0340b04,28,58),(0x8067b65510d5ae7264,29,53),(0xdc876705fdea702402,29,58),(0x3486f6d10e15a213bc,31,35),(0x1b0dacee053f8bfbc0,31,44),(0x27efcee10b2fc4034a,31,51),(0x1868ae90f21b4c9b4a,31,57),(0x53f125d737a4a00864,32,33),(0x5476efa1b5ebb2070,32,40),(0x28e7a536719f57a90c,32,46),(0x1fdf93b41eac9ee82,32,49),(0x2a1b43e858bd2806c,33,33),(0x1549e04ca9a7ccb0654,33,35),(0xa7e3421ec015a30356,33,44),(0x30ea01352cd50f26b8,33,49),(0xf7ccfab7a802e87854,33,51),(0x172730ee66fdcc3d1c4,33,53),(0x3c7647236946b817c2,33,54),(0x285c6b7b9164a83872,33,58),(0x144e60c6c41834c49c,35,39),(0x18064b9e9134fec002,35,40),(0x1634175e3a5357412a,35,41),(0x672df098259551c1a,38,46),(0x13f0799cee528c65cb,38,53),(0x62ceeeceea2cd77a7,38,54),(0x3aa73c352facfb6d3,39,45),(0x3b0059477cf1a6da7,40,45),(0x591d124d44ab6d4,40,46),(0x4d44cde4099d9b399,40,49),(0x8b1b5d759639ee02f,40,57),(0x158867be5f0951320,42,50),(0x9e34a4699d17ec624,42,57),(0xbe44cb15b336b8cabd,44,45),(0x705704e68ebeb4afc3,44,58),(0x877fc421e6d1ef970,49,51),(0x1bb5554162bd3010f15,50,50),(0xd767c20841d43a15d1,51,51),(0xdfdf3d8f6670157bc,53,57),(0x130b19cdd5fde826b58,56,56)]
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
theorem conclusion : AffineWireTree.Solves t10678 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10678

namespace W113Vega13.C00.N10679
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10679
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10679.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1538742,0x100102111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0xbfd5d4,0x1001210111000,[.raw 2 0x1f7757f 23 0x53605320531052e0a24021d04180217020d1413012f02]⟩,⟨2,0x812b948,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x6afebc,0x110211000111,[.raw 2 0x35f5fd5 25 0x5390537053505320a24021f021b0219040e0a071415012e02]⟩,⟨2,0x2ae9344,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x245f36e,0x100101211100,[.raw 2 0x37ddd5f 8 0x13702012b022204]⟩,⟨2,0x20c9650,0x110201000111,[.raw 2 0x35fdfd5 23 0x12f02053605320531052e0a24021d04180217020d1413]⟩,⟨2,0x5db0ad4,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x63936d0,0x120100111100,[.raw 2 0x37df55f 19 0x53a0f3905320a31052e082002161e0f012b02]⟩,⟨2,0x610c4c8,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b02053a0f3905320a31052e082002161e0f]⟩,⟨2,0x1f825fc,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10679.length) := [(0xdea9e0,2,31),(0x14a6377c,2,51),(0x12411ad8,2,53),(0x4f7e3a34,2,54),(0x8a2c058,4,53),(0x718de55c,4,58),(0x601ddcc8,7,58),(0x19348b0,13,29),(0x2aac060,13,33),(0xb2436cc,13,44),(0x9d8bdec,13,45),(0x65c0674,13,46),(0x8ab2fb8,14,14),(0x1bdf340,14,24),(0x83ef58,14,26),(0x51c5b90,14,31),(0x562890,14,49),(0x9d8bdec,14,54),(0x8af4a44,14,57),(0x90cb3c0,24,24),(0x25d589e4,24,43),(0x16b10ec,24,44),(0x1fbba4e4,24,49),(0xb2f7e6,24,55),(0x71dbcdc,25,29),(0x31a2fd0,25,32),(0x1f8da3c,25,33),(0x104de878,25,35),(0x54c3092,25,44),(0x18c97b7a,25,46),(0x127207f6,25,48),(0x1df11a4,25,53),(0x33a08b0,25,58),(0x5ee1920,26,31),(0x2d434928,26,35),(0x390fe5e0,26,36),(0x7b46d2c,26,51),(0x3669538,31,35),(0x7073d80,32,33),(0x1985444,32,45),(0x14f9b8c,32,46),(0x4aaaf38,32,49),(0xa5fcf08,32,53),(0x1985444,32,54),(0x9bec1d0,32,55),(0x56a28b8,32,57),(0x35d3720,33,33),(0x944c290,33,35),(0xc51a160,33,45),(0x12a8a324,33,49),(0x3f035b8,33,51),(0x2ccd2e78,33,53),(0xc51a160,33,54),(0x102d4ca8,36,44),(0x1789bd42,43,45),(0x1789bd42,43,54),(0x1c1dff8,44,51),(0x1723e3a,46,55),(0x16d66a3a,49,49),(0x9d8864c,49,51),(0x539702e,50,50),(0x6021a7e,50,53),(0x7bc1ddd,50,55),(0x470c5de,50,57),(0x32d5fdd6,50,58),(0x1a7ff9f3,55,56),(0x4ec4326,55,57)]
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
theorem conclusion : AffineWireTree.Solves t10679 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10679

namespace W113Vega13.C00.N10682
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10682
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10682.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4f6b211baec0,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0xec3d0509a34,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x22fd9d79ac48,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013302]⟩,⟨2,0x1ee9a1bc9730,0x1001010111120,[.raw 2 0x1f7755f 10 0x1360204020206013502]⟩,⟨2,0x13a28394715e,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x11fbfba9b0b8,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013302]⟩,⟨2,0x8d4ebe2bd22,0x110201000111,[.raw 2 0x35fdfd5 23 0x12f02053605320531052e0a24021d04180217020d1413]⟩,⟨2,0x77cf40db960,0x1001010101120,[.raw 2 0x1f7775f 10 0x1360202040135020404]⟩,⟨2,0x335b9108472,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0x32fb047b2f6,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013002]⟩,⟨2,0x8c6f79d007c,0x110101000021,[.raw 2 0x35ddffd 10 0x1350201360204020206]⟩,⟨2,0x3107ade12772,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x2cb3a19641c2,0x120101111100,[.raw 2 0x37dd55f 22 0x12a012901280127012614214620141a01af11013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10682.length) := [(0x7f2179c5041c,2,54),(0xa64486362ec,4,40),(0x35859e2cc3516,4,53),(0x183b157c7f44c,4,54),(0x7b67aef92f4,7,29),(0xa81c532e08,13,25),(0x301b27cd0f80,13,32),(0x23f611cf5f28,13,45),(0x90da5b4243d6,13,53),(0x149a00414426,13,54),(0x898a9d1ce024,13,55),(0x153997c49e60,14,25),(0x258242fd4a64,14,35),(0x6fd27ad55ec8,14,53),(0x837b53ceac64,15,35),(0x5265a9be48f6,15,49),(0x5a18f9bcd42,15,50),(0x118bac150e2a,15,55),(0x4350940d48c0,22,25),(0x10cfe5aa0042c,22,36),(0x91810d218066,22,57),(0x408d5f7b62e,23,45),(0xe4138d3dd6c,23,56),(0x2b9753bc7150,24,24),(0x54f4047fe52,24,46),(0x195f659ffd80,25,26),(0x13f8becf5200,25,28),(0x2b369c61cbf4,25,29),(0x615b17ac8ee8,25,32),(0x1ba526216a34,25,33),(0x8b4da1cf9ca,25,44),(0x117adb3eb95a,25,45),(0xb36dc1c76d06,25,46),(0x30a5d2ae4d9c,25,56),(0x96a679ba5f48,26,35),(0x5815f0adb214,26,49),(0x16e939fb4d28,26,51),(0x310bd31800,26,57),(0x172a32e03c4c,27,35),(0xcc75116a880,27,53),(0x1108b699c080,28,36),(0x56c8fc6ad030,29,36),(0x43f72bcb9a74,29,57),(0x1470c5b84e7c,30,35),(0x92eda7bfb1c,31,32),(0x56dfadca9f34,31,51),(0xc558bf62fcea,31,55),(0x20103824c940,32,32),(0x619e4be247d4,32,33),(0x32f1685a6ca,32,40),(0x1d412565f684,32,49),(0x3cdc74e4423c,32,54),(0x1f4f6c87d306,32,57),(0xb96fd39252b4,33,36),(0x72f4c8663ec6,33,49),(0x162d06792e14,33,53),(0x7f47f9fdff96,33,57),(0xf74f42c36d72,35,57),(0x244cc0474420,36,46),(0x9d8af820,38,45),(0x9e3baa6e643,38,55),(0x22368f4625ca,43,56),(0x155a46d26bc0,44,45),(0x2db6d567e4e0,45,45),(0x154ae44030a0,45,46),(0x42f9c9d1dbb,45,49),(0x5035c9c407f3,45,56),(0x1062b61f2510a,47,47),(0x1611da6f94e19,48,48),(0x7ee7063b1a7a,48,50),(0x154ae44030a0,49,50),(0x13966a00c4f9a,50,50),(0x472409550301,50,55),(0x13ff79d59422,51,51),(0x154ae44030a0,51,52),(0x14b99af52604e,51,57),(0x1f7071b821395,55,57),(0x3c0beb82852e,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t10682 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10682

namespace W113Vega13.C00.N10684
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10684
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10684.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x6b90abbe24,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013502]⟩,⟨2,0x5c7ae6dfec,0x1001010111120,[.raw 2 0x1f7755f 10 0x1360204020206013502]⟩,⟨2,0x5e4e74d560,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x10f40f8bb70,0x1001210111000,[.raw 2 0x1f7757f 23 0x53605320531052e0a24021d04180217020d1413012f02]⟩,⟨2,0x2aff2763a4a,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0xdb0e280296,0x110201000111,[.raw 2 0x35fdfd5 23 0x12f02053605320531052e0a24021d04180217020d1413]⟩,⟨2,0x51fde713f6,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0x16098f6c448,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x212b7f1d10,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013002]⟩,⟨2,0xc5c1502e5c,0x110211000011,[.raw 2 0x35f5ff5 10 0x135020704012e020204]⟩,⟨2,0xb6cd07d8fe,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0xe4869415c,0x1020100111100,[.raw 2 0x1fdf55f 21 0x53a05390f370a3305320421042002190a11013002]⟩,⟨2,0x2022361e39e,0x1001010101120,[.raw 2 0x1f7775f 10 0x1360202040135020404]⟩,⟨2,0x1f8adba16a0,0x20110101100,[.raw 2 0x3fd775f 23 0x13202053a0a390537053505310a230621020e020d0a13]⟩,⟨2,0x65bef6adaa,0x10110201100,[.raw 2 0x3dd7f5f 23 0x1320205390a3505310a230221021a02190211020e0a13]⟩,⟨2,0x18469b5a9a4,0x120101111100,[.raw 2 0x37dd55f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,0x248f22fb7c,0x1001001210111,[.raw 2 0x1f7ddd5 25 0x53a0a39052f0a230421021a0219020e0a1101350132013106]⟩,⟨2,0x124a64a09c,0x1101001210011,[.raw 2 0x177ddf5 23 0x5390a3505310a230221021a02190211020e0a13013202]⟩,⟨2,0xa8e893a184,0x1121001010011,[.raw 2 0x177ddf5 23 0x53a0a390537053505310a230621020e020d0a13013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10684.length) := [(0x74dc74efa22,2,52),(0x36825747b872,2,53),(0x1120990f4072,2,54),(0x1fa4dc5300c,2,56),(0x575acfc22a0,9,25),(0x16259b6adc3c,9,36),(0x51a1b8c127c,13,33),(0x375726e3562,13,49),(0x8eafa627d96,13,55),(0xbc9446bea8,14,32),(0x5b1d89f85a0,14,35),(0x3b4244a78c,14,56),(0x18f53aaa238,15,35),(0xaaa8d97a80,15,49),(0x6ea78d8698,18,32),(0xb130c53294,24,51),(0x1002df14f40,24,57),(0x7dd406b231a,24,58),(0x56f3721060,25,28),(0xf3730506dc,25,32),(0x93e748b8e84,25,35),(0x4f32912fc66,25,46),(0x13d3b878880,25,47),(0x3b1efd36c52,25,57),(0x5c1930d1b46,25,58),(0xc848074d07c,26,35),(0x4a68c4f0088,26,50),(0x65ae0ebfc62,26,51),(0x4790a7a256,26,55),(0xaa91fb0ca2,26,58),(0x7684894f18,28,36),(0x1b337498484,31,31),(0x310105f22c,31,33),(0x25c64594b73c,31,35),(0x1b1164c248a,31,51),(0x75f1967870a,31,55),(0x1973a64b594,32,32),(0x671e724ea1e,32,49),(0x108d8858162,32,53),(0x64fc769d436,32,57),(0x74e612560b4,32,58),(0x1ba404ac910,33,33),(0xea900f1eae8,33,36),(0x6cb04e9478,33,45),(0x3b459cd9d7e,33,51),(0x2480803d8e0,33,53),(0x6f2ca8ddd30,33,58),(0xf39efdb56a4,35,35),(0xb5a367eb878,35,50),(0x21f7188e658,35,56),(0x172ed0a772a2,36,44),(0x2da71787654,36,47),(0x3cc03be28,38,49),(0x22883153ab7,44,49),(0x4ae5dc10371,44,58),(0x729aa5b85bc,45,45),(0x2b397348936,45,49),(0x729aa5b85bc,45,56),(0xb928e84d6f,46,49),(0x15c987dcd82,46,58),(0x10fb8c4732c,48,56),(0x169bcc753f9,49,49),(0x865abe55c59,49,55),(0x1165a462fda7,50,50),(0x800614e5881,50,51),(0x9425aba2de,50,56),(0x86eb55ef633,51,51),(0x1a3de70160a,51,54),(0x119d5911a154,51,58),(0x5cd11ddb83a,54,58),(0x585cbeb6fb2,55,56),(0x1375c418246c,55,58),(0x26c514240ae,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t10684 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10684

namespace W113Vega13.C00.N10686
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10686
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10686.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x49ae504d92650ef0088d6,0x1001010110002,[.raw 2 0x1f775ff 8 0x13b02012f020304]⟩,⟨2,0x13ab86718cf3ab5c01182,0x1001210111000,[.raw 2 0x1f7757f 23 0x53605320531052e0a24021d04180217020d1413012f02]⟩,⟨2,0x83474f390fb933458d4ec,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x376ce1a1e0debf461e71c,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x14c59145c6d22d186c6dc,0x110101000021,[.raw 2 0x35ddffd 25 0x13502053a05380a36053102210220021a0219021814020f15]⟩,⟨2,0xfbd62a98491022ecdb46,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013002]⟩,⟨2,0x1b39382bc69799e49d756,0x1001210110000,[.raw 2 0x1f775ff 10 0x139020704012f020304]⟩,⟨2,0xfae9c45cfc71933e65c,0x110211001011,[.raw 2 0x35f5f75 27 0xa3a1436193505320a31052c0620141f0817060d37150139020204]⟩,⟨2,0x49a94ac5a31ea6c0a10f6,0x110101001112,[.raw 2 0x35ddf57 8 0x12f020304013b02]⟩,⟨2,0x9659ea4523e748d1b32cc,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13902012a01290128012701261421461f141a01af11]⟩,⟨2,0x34777fda766078b0f888e,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0xd5d9824ac15b134ba86f8,0x1001010200011,[.raw 2 0x1f77ff5 26 0x13b0136012f06012a012901280127012614214620141a01af11]⟩,⟨2,0x33558de5823911185d1e2,0x1001010101120,[.raw 2 0x1f7775f 23 0x136020204053a05350a2402210220021d0219020d1411]⟩,⟨2,0x40d67dd7d213b035165ac,0x2001010110001,[.raw 2 0x3f775fd 12 0x13b02013801350133020308]⟩,⟨2,0x3edc49d44c971a6be1dfa,0x120101111100,[.raw 2 0x37dd55f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,0x9dbb191e8acce9bece00,0x110101211100,[.raw 2 0x35ddd5f 26 0x12a012901280127012614214620141a01af11013b0136012f06]⟩,⟨2,0x1b72c59bbc5923e55c42a,0x110101010021,[.raw 2 0x35dddfd 23 0x53a05350a2402210220021d0219020d14110136020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10686.length) := [(0x669d16dddc29d61598f74,13,13),(0x2a3ba128ecdd3d8088bc0,13,18),(0x44b95a4b945632a5e5d28,13,33),(0x24bb59ecdb7c9b0591e20,14,26),(0x4f40871d67d8e23cbddec,14,49),(0x7ee503267360f202f8b14,14,51),(0x6517c73a9100f3415fc4,14,58),(0x1b07c6016e1316ac008e8,15,31),(0x36133cf8692726d596a9a,15,54),(0x294be1533424629dc2fb8,16,31),(0x2975a4a6dbc79edc4bee8,16,49),(0x1531582d31d0ee27ed358,16,51),(0x2f26395d11aeadb8fea44,17,24),(0x35753b884ef689fa65828,17,51),(0xdeabae972160326326d80,17,57),(0x1f077feb53bc92fd623d0,18,24),(0x3f2415f313e627352e178,18,33),(0x34f99ba1da8b913823b36,18,56),(0x24cf14a7dcb034994730,19,58),(0x3086df1e37154f7d7cf14,21,25),(0x45d0714f83934a0c1944e,21,54),(0x6d2f91c7a37601d500bfe,21,56),(0x730dbc05997887e341f90,22,49),(0xda05f5bfb4972c8b46fb6,22,56),(0x113b9ad7d9cee7c59ae470,22,59),(0x65ff9bed76d5b42b2a4c,23,55),(0x11e116073bdeaf18212d6,23,59),(0x73acfb307bcf1a5f75c36,24,50),(0x9b3c3cc8a7aab053fd628,24,57),(0xce7f48ad875718763520,25,29),(0xcc537437a9f9daac6f4,25,32),(0x867e4aa1935640d67df2c,25,35),(0xa32ebafdcc8e38b3470a,25,55),(0x1d5b7060fb8379e76e9086,25,57),(0x1ed23d22eae17a1e1792a,25,58),(0xaf46a365e4696b061e67c,26,51),(0xf391143300dc3a09015da,26,54),(0xa20326c2d27c08bc8c5c,27,27),(0x71fd64ff433a7db398440,27,48),(0xa3989bd69e33849dedc40,28,36),(0xa134ed9780d646b2a075c,28,49),(0x2d18b53b24472fb401cf4,28,56),(0x73304f9032ff32deee18,28,59),(0x3540649bc8a0c1d6c39ac,29,53),(0x190b5cde25ce7137fd380,29,57),(0x31221e7c63ee3bc3cadc,30,30),(0x5afc092ce0a44e1a83ebc,30,35),(0x14c6a0a08b17b2456feda,30,49),(0x130fac7799caea9ac4326,30,58),(0x1697ecbebf48f393cd2e4,31,31),(0x144d722ae897212b3e14,31,42),(0x132110bd58c1cbcf676148,31,50),(0x2e93da0a46124f4283106,32,38),(0x2997c5ca01b35a8cc6146,33,51),(0xca8c85c73ef2f8caa14ac,33,53),(0xabbf9bed5d67525198c8,35,41),(0x6bd452883e35d4c54d8e,36,38),(0x828bbbaee3009b942f70,38,51),(0x1e24afda2c6f3f25e68c1,38,53),(0x1c4f236a2b1b51dfeb46e,38,54),(0x267e7f8b6a9d14953fb13,38,57),(0x3f8c7cff2a27f6807192,39,49),(0x471574d95527dc8c0981,39,51),(0x10af7b1fee625be49c70e,39,56),(0x29a87c3ef8cbf93468f7,39,58),(0x174db7551f36ce2b3f2a3,39,59),(0x5ca6c530949184462d0f,40,49),(0x123a2742151e192d7c30e,40,56),(0x1f6079f9cdf66f2f45172,40,59),(0x2606c84e1a95b199d095,41,54),(0x5222db3ba9e4390615f1,42,49),(0xf454ad0d58a4360144,42,51),(0xcb689d2688e64ce44e5a,42,56),(0x10338960cac0015103080,42,58),(0x7c3d31a64836d685efc38,50,50)]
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
theorem conclusion : AffineWireTree.Solves t10686 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10686

namespace W113Vega13.C00.N10687
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10687
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10687.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1bc8ebb5e7f1a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x1e4766e81fa0e,0x1001210111000,[.raw 2 0x1f7757f 23 0x53605320531052e0a24021d04180217020d1413012f02]⟩,⟨2,0x476be8f4e1d76,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x3e8d94313875c,0x1001010110021,[.raw 2 0x1f775fd 23 0xa3a0a37053305311422021b041a0c1902182813013b02]⟩,⟨2,0x149eb08e11fc0,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x53ff25325e8bc,0x110101001120,[.raw 2 0x35ddf5f 23 0x13b020a3a0a37053305311422021b041a0c1902182813]⟩,⟨2,0x132062987368a,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e02012f020704]⟩,⟨2,0x1d47b3a98a5e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013002]⟩,⟨2,0x2b00dce141746,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0x223a04df5c234,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x66f459503e12,0x1021010000011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩,⟨2,0x29b38fcad7708,0x120101111000,[.raw 2 0x37dd57f 23 0x53a05370a360a3505310e200417020d19110137020204]⟩,⟨2,0x163d5b4854fe6,0x1101001210011,[.raw 2 0x177ddf5 23 0x5390a3505310a230221021a02190211020e0a13013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10687.length) := [(0xfa3b80c0ab320,4,18),(0x17e6892ce9620,7,22),(0xe45743ee0d84,13,18),(0x1a55fffffc3e0,13,29),(0x1025742539b740,13,35),(0x1905970e61a4e,13,45),(0x81e0bf2799a72,13,53),(0x5c2070962b7b8,13,55),(0x2d82953602d70,14,25),(0x1695f3d3e2298,14,26),(0x2eddc841a3e56,14,49),(0xb541e377e572,14,51),(0x11ba51519605a,14,58),(0x89ab5d35a3940,15,35),(0xaa3ede728fc02,15,45),(0x14b8a003bd914,15,49),(0x19756493b4f92,15,56),(0x252044498da9a,16,49),(0xf0f6e5d8a20c,17,24),(0x3989669406910,17,36),(0x6375fcb7f4d2,17,51),(0xc61b94ac4894,18,24),(0x3be76715af9ac,22,36),(0x24fab139fdd72,22,56),(0x16312d7d1af30,23,24),(0x56e63d62f8d4,23,32),(0x1ac0dbf134d7a,24,43),(0xd0bd04f66610,24,46),(0x482bb11fa4c10,24,51),(0xacd4949632210,24,57),(0x2dbf9da77ce5c,25,25),(0x2ba7b43cb1f44,25,29),(0x49a8d89e4b190,25,32),(0x1f168c68c62d8c,25,35),(0x39b38239593dc,25,45),(0x9371c5af97a2a,25,55),(0x123d79f3cb0f68,25,57),(0x465aa9bad7a28,26,35),(0x3818bd4fc5e6a,26,45),(0x42f8c6565f52a,26,51),(0x10ddcb4d58a00,29,32),(0x22fc13158295a,31,51),(0x55e065f8cb4a0,31,55),(0x13dee3b244088,31,57),(0x16d48f9a6d280,31,58),(0x31fca250ff296,31,59),(0x1ea0f487e0ae8,32,33),(0x1ad6b2c044c8,32,40),(0x954cf097f57e,32,41),(0x92e0bc64fb6f0,32,46),(0x7eb396dbe1ce,32,53),(0x53b1f70475ca,32,54),(0x324851739afd0,32,58),(0x65dbfb2c6306,32,59),(0xc0f7a7d32ba,33,40),(0x2cc299b0a9b1c,33,43),(0x2fb6d3ad9d456,33,44),(0xa5a98375da71c,33,45),(0xcc1ac432459c4,33,51),(0x154bf8a9e3eed4,33,53),(0x194b46dff7631a,35,58),(0x463fb50867c9e,36,44),(0x938db68b3af6c,36,59),(0x5d30c7bd1681,38,56),(0x6881a70b4a19,40,49),(0xb73cfd1218ddb,44,45),(0x682ddc5f56e6f,44,51),(0x17748e0d7ec1ed,44,56),(0x7991f97c11a22,45,46),(0x6c6ef9d9fff06,45,55),(0x7991f97c11a22,48,58),(0x1859c9ec37956,49,49),(0xd1d4f506bf9d,49,55),(0x7b6aa210423f9,49,58),(0x168adc9e854e65,50,50),(0x29a74620f5ec9,50,56),(0x16e0045c74197,51,51),(0x12030d56785762,51,59)]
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
theorem conclusion : AffineWireTree.Solves t10687 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10687

namespace W113Vega13.C00.N10689
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10689
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10689.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2478e,0x1001210111000,[.raw 2 0x1f7757f 34 0x323923380187361432142e0f2c042801aa242e1d06196c180c0f100d02e31b012f02]⟩,⟨2,2574,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,47223,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013002]⟩,⟨2,9703,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,18534,0x1001010111020,[.raw 2 0x1f7757f 8 0x136020404012f02]⟩,⟨2,0x1e9fb,0x1001010111120,[.raw 2 0x1f7755f 10 0x1360204020206013502]⟩,⟨2,26105,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x1c5ad,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,25226,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013302]⟩,⟨2,64659,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,5217,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0x188b5,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,20802,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,24331,0x110211000011,[.raw 2 0x35f5ff5 10 0x130022404012e020204]⟩,⟨2,28909,0x110101010021,[.raw 2 0x35dddfd 10 0x1350204040136020204]⟩,⟨2,4870,0x1001010101020,[.raw 2 0x1f7777f 8 0x13602012f020404]⟩,⟨2,0x383cb,0x10110201100,[.raw 2 0x3dd7f5f 27 0x132020538053605350a33052e14230221041d06190211060e1417]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10689.length) := [(677,0,0),(1356,0,1),(2410,0,2),(3354,0,3),(2685,0,4),(2481,0,5),(2638,0,6),(2899,0,7),(2453,0,8),(2811,0,9),(2216,0,10),(1614,0,11),(3226,0,12),(693,1,1),(2394,1,2),(3102,1,3),(2775,1,4),(2528,1,5),(2558,1,6),(2741,1,7),(2504,1,8),(2879,1,9),(2128,1,10),(1596,1,11),(3280,1,12),(1193,2,2),(2412,2,3),(2365,2,4),(2418,2,5),(2400,2,6),(2403,2,7),(2403,2,8),(2390,2,9),(2401,2,10),(2387,2,11),(2414,2,12),(0x11fa3e,2,15),(0x44fab,2,24),(10637,2,25),(0x1356bf,2,34),(0x3b55c9,2,36),(0xba2f0,2,50),(0x6e072,2,52),(0x34ed7a,2,54),(0x64353,2,55),(778,3,3),(0x8eb846,3,4),(2323,3,5),(2879,3,6),(1789,3,7),(2345,3,8),(2550,3,9),(1620,3,10),(3044,3,11),(1860,3,12),(0xa24f13,3,36),(888,4,4),(2101,4,5),(2707,4,6),(2633,4,7),(2111,4,8),(1689,4,9),(3600,4,10),(2708,4,11),(1580,4,12),(0x4d0b5,4,50),(0xce33c,4,56),(1186,5,5),(2217,5,6),(2388,5,7),(2415,5,8),(2224,5,9),(2588,5,10),(2609,5,11),(2303,5,12),(1462,6,6),(2595,6,7),(2192,6,8),(2241,6,9),(2595,6,10),(1999,6,11),(2092,6,12),(1005,7,7),(2369,7,8),(2492,7,9),(1930,7,10),(3010,7,11),(2005,7,12),(0x3d6c34,7,35),(0x3be25,7,54),(0x6c8ade,7,55),(1209,8,8),(2221,8,9),(2582,8,10),(2603,8,11),(2302,8,12),(889,9,9),(3172,9,10),(2912,9,11),(1757,9,12),(803,10,10),(1738,10,11),(2667,10,12),(614,11,11),(3557,11,12),(860,12,12),(0x4c2aa,13,35),(6491,13,56),(70450,14,31),(0x3d2c5,14,33),(0xba4eb,14,35),(29475,14,54),(86020,17,35),(0x4eeea,17,57),(91229,19,35),(0x41941,23,35),(0x196bd,25,32),(81889,25,33),(0x2cdbd,25,35),(0x46ccd,25,46),(0x3b311,25,47),(92529,25,54),(53159,25,57),(0xe6a4e,26,35),(0x1a675,26,51),(0x3e8eb,26,57),(46180,29,36),(4509,31,31),(0x1f928,31,33),(0x191e2b,31,35),(13317,31,54),(0x1f47b,32,32),(16642,32,54),(0x2ca4c,33,36),(0x1b964,33,51),(0x18d01a,35,49),(0x57055,35,51),(0x6827a,35,52),(65757,36,46),(0x34ddc,36,54),(0x991e1,36,56),(0x9c044,45,57),(0x7687d,46,51),(0xdc696,46,57),(78888,49,55),(0x500de,50,50),(29042,50,55),(37151,51,51),(0x37c28,51,54),(11024,51,56),(0x499ef,51,57),(46257,52,56),(0x7555d,54,57),(66421,55,56),(0x95063,55,57),(23468,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(46513,![0,1,0,-3,0,1,2,-1,1,2,-4,0,-2]),(715,![5,-4,0,18,-24,-1,0,13,-1,-2,-25,40,6]),(10,![23,16,0,17,11,-13,40,0,-13,-10,11,9,-31]),(746,![10,14,0,-8,1,3,11,-32,3,-4,-40,15,32]),(1,![23,25,0,-20,17,2,-21,-4,2,-2,-1,-40,-4]),(191,![36,34,0,-10,-19,-9,9,-11,-9,-24,18,39,-40]),(1872,![14,8,0,-39,30,5,9,-27,5,19,-40,12,2]),(23088,![3,3,0,4,0,-2,-1,2,-2,1,-3,3,-1])]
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
theorem conclusion : AffineWireTree.Solves t10689 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10689

namespace W113Vega13.C00.N10690
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10690
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10690.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x89938,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b020f39053705320a31052e0c20021d041a020f1e13]⟩,⟨2,0x323fc,0x110211000111,[.raw 2 0x35f5fd5 21 0x5390a240220021f021b0219020e0a070f11012e02]⟩,⟨2,0x43bdc,0x120101111100,[.raw 2 0x37dd55f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,0x89938,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x50f44,0x120100111100,[.raw 2 0x37df55f 23 0xf39053705320a31052e0c20021d041a020f1e13012b02]⟩,⟨2,0x4f448,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,78556,0x110211000011,[.raw 2 0x35f5ff5 10 0x130022404012e020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10690.length) := [(0x16b9f8,2,53),(0x2f9cac,2,54),(0x9adbc,2,56),(0x2e1be8,2,57),(0x274048,3,13),(0x171bdc,4,32),(0x421918,4,54),(0x421918,4,56),(0x2172a8,6,24),(0xd86e4,7,56),(0x87567c,7,57),(0xa157c,9,25),(96536,13,33),(0xa8da4,13,49),(0x6ce78,14,14),(0x96620,14,24),(25068,14,25),(68524,14,31),(0xbc250,14,44),(0x2b854,14,45),(0x8217c,14,54),(0x1d704,17,25),(24300,22,25),(0x83ba0,24,24),(0x719f4,24,32),(0x19dc3c,24,43),(0x26b38,24,45),(0x1f80ec,24,49),(0x2f01c,24,50),(0x51fcc,24,54),(0x28ed6,25,28),(0x5cdc8,25,29),(0xd8ec8,25,32),(0x6429e,25,35),(0x815d8,25,44),(0x110bcf,25,48),(0x66517,25,54),(0x51fe0,25,57),(0x417e2,26,31),(0x2d4498,26,35),(0x4256a8,26,36),(0x9d2c4,26,51),(0x2b494,26,54),(0x1acd4,29,32),(97688,31,31),(0x2cb4c,31,32),(68258,31,33),(0x1ec4c2,31,35),(0x95759,31,44),(0x1b229,31,49),(0x86ec0,31,50),(0xd3838,31,57),(0xe2790,32,32),(0x57e98,32,33),(0x86024,32,36),(0x25db4,32,50),(0xd6524,32,54),(0xd6524,32,56),(0x18b258,32,57),(0x4f010,33,43),(0x4ab00,33,44),(0x154564,33,49),(0x213f68,33,53),(0x2b494,33,54),(0x6c372,44,45),(0xccfb0,49,49),(0x1ae046,49,50),(0x9c720,49,55),(0x17d7b6,50,50),(0x6c372,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t10690 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10690

namespace W113Vega13.C00.N10693
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10693
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10693.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x892f3c3ef0a8,0x110211000111,[.raw 2 0x35f5fd5 19 0x53805360a24021f021e041b0219140f012e02]⟩,⟨2,0x98ce18e8aad4,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0xfdddb4e95e3c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x7a75f849451c,0x110201000111,[.raw 2 0x35fdfd5 21 0x12f020535053205310a2e021f02190418020d0f11]⟩,⟨2,0x7a5079d2b890,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013502]⟩,⟨2,0x1d2c6a60ccb8,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x4a6269547fe8,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x63e36fb2ffc0,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x5bada2a673dc,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013002]⟩,⟨2,0x282a2390d5cc,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013302]⟩,⟨2,0x18c711ba1c80,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0x41ade6306c30,0x2110011000111,[.raw 2 0x35f5fd5 8 0x138020604012e02]⟩,⟨2,0x83a579f4dab4,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201370133013206]⟩,⟨2,0x664ce64d8050,0x120100111100,[.raw 2 0x37df55f 10 0x1370133013206012b02]⟩,⟨2,0x137fb0e51d68,0x1101001210011,[.raw 2 0x177ddf5 27 0xa3714350a330531052e1423041a061902130411040e1e17013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10693.length) := [(0x5427f3d29000,2,39),(0x4d3758bc5c370,3,25),(0x561d2bc038fe0,3,33),(0xbc4cdc7c2a5c8,6,44),(0xf72c8618b0c8,9,25),(0x2e82c80d57a90,13,35),(0x3c6bdbefbd38,13,49),(0xca91a80a780,14,39),(0x17fb6f1bf35f0,14,52),(0x37f43e16bb0,15,35),(0x677b5593f6c4,15,49),(0x87d297480d10,16,32),(0x80e18f4a882c,16,56),(0x4afb3abe2418,18,32),(0x11287560d5570,22,25),(0x4c5cd2910200,22,32),(0x1d7d3feb02bf0,22,49),(0x2a09a5b52888c,22,56),(0xc0e00658f54,24,39),(0x130ea3d16adc4,24,44),(0x2a6c07d51a018,24,46),(0x50d8b68b3190,24,53),(0x9f8b65c1d418,25,28),(0x1e2d0d5a9380,25,32),(0x40fcfe0063420,25,35),(0x2897ec1f4684,25,44),(0x4db0f79e13274,25,46),(0x367cff1ea6754,25,47),(0x4d6370d915e0,25,50),(0x1df95a36fea40,25,55),(0xe1ce2c8ede70,26,32),(0x83ab1a823f86,26,49),(0x28b7b4e12c7ec,26,52),(0x143d58d404e9c,26,56),(0xfadb4a4df208,27,50),(0xb1a0c98751b0,28,56),(0x33c961481ce20,29,48),(0x6063b8339efc,29,50),(0xe19e70d3fc98,29,56),(0x2834f68892e8,30,32),(0x513f9ef19af8,30,35),(0x676612418fbf8,31,35),(0x7a43e1e31d14,31,46),(0x131993b193b68,31,50),(0x196f54d0daeb4,31,56),(0x1885a360470f8,32,33),(0x5c7b7eb366f08,32,35),(0x6087b6af39000,32,46),(0x7b342f4e22b0,32,53),(0x17e77448e8da8,33,35),(0x1007d7ee583a8,33,36),(0x159a6a552d798,33,44),(0x1482988fcb69c,33,49),(0x16ccd378ac24,33,51),(0x73ed5241a5830,33,53),(0xf44492ed6e8c,33,56),(0x1286e3818cc0,35,38),(0x289d15d3ec28,35,52),(0x16f984add9d4,38,44),(0x779fa909abd,40,49),(0x152ef5bca1ed2,43,44),(0x131b15f7b80a2,44,44),(0x36b492a6375cc,44,45),(0x19b075945cb8d,45,49),(0xbf040ca80c8a,46,49),(0x171c5695b1764,48,50),(0xb8ea9ebd6a86,49,51),(0x1155858fe8dca,49,54),(0x57d89e00e2828,50,50),(0x230a816146298,53,55),(0x79de1197f7ca,54,55),(0x11d86d5b918a4,55,56),(0x2df43f3f2cd8,56,56)]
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
theorem conclusion : AffineWireTree.Solves t10693 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10693

namespace W113Vega13.C00.N10695
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10695
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10695.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x254a0347084c63164,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013002]⟩,⟨2,0x3a714e11a04c0032,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0x2f1e079498db3257e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x4200190a336e4ff9e,0x110201000111,[.raw 2 0x35fdfd5 27 0x12f021e380a3505322331052e1e2c01293c2402191c18020d6417]⟩,⟨2,0xb3074405283f44bc,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x56b3a20d4f6fd5d9c,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013502]⟩,⟨2,0x1b7630eacb0961d4e,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0xbed4de0f7ba278de,0x20110101100,[.raw 2 0x3fd775f 8 0x132020137020c04]⟩,⟨2,0x1f7e107e4ae5b4e1a,0x120100111100,[.raw 2 0x37df55f 10 0x1370133013206012b02]⟩,⟨2,0x237ae0a062411a106,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x191bb96af6d83638a,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x435a6896ab0f92e90,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201370133013206]⟩,⟨2,0x1249f78f307307a84,0x1121001010011,[.raw 2 0x177ddf5 8 0x137020c04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10695.length) := [(0x4fc19b3628cdc36f8,2,13),(0xec753f3f73e43058c,2,15),(0x18cd33a7be2336e00,2,25),(0xe5b32684dd411033f4,2,35),(0x26e96e05f77dac229c,2,36),(0x3291a2c51123c0d054,2,43),(0xa19082eb79b7da76,2,50),(0xbc1d5dd279b0dc2ae2,2,52),(0xd7460aab257766d58,2,57),(0xa2af567072cdfa9f98,3,4),(0x2889ac5eefaa53bf4,3,13),(0x2508b2bf7b395c090,3,25),(0x2b78679775834b9196,3,52),(0x493ca20a1a3a556cd0,4,35),(0x2dd40874cea90fa22a,4,46),(0x33ffe7bbdd43e4d67e,4,51),(0x95a75eed9fb1d40190,4,53),(0x1668c12704646922d6,4,56),(0x461bcce162bfcdce04,7,44),(0x340617ee255b0e1e86,7,53),(0xfc2553577781fe694,9,25),(0x4351e7b0b2b14bdfc,9,57),(0x2e3cea29f32d3bfc,12,49),(0xd8e6fc1b10e693624,13,35),(0x3a13beef488987ab4,13,48),(0x66b30dc6e0c6a5bc8,13,55),(0x6a7cbfe57ae1b075a,15,49),(0xbdd24768e8a83c010,24,49),(0x2345ca16f4b0c961e,24,57),(0x48e1938f9412fd518,25,34),(0x1ff55cd8a86bba23a0,25,35),(0xac263c959e1501920,25,44),(0x19c7659c6c17d0b5b8,25,46),(0x4b2bb340a0229eda4,25,49),(0x131c392489c2ce724,25,51),(0x38d2a079d6f21629e,25,55),(0x1c137ad1ea9e882d4,26,32),(0x6e039e4a209348810,26,49),(0x5173a7e016c8c6bfc,26,51),(0x7719a6dad655475a2,26,57),(0x232075dcdc4a343f70,31,35),(0x2ce2156f7c3e6865c,31,54),(0x9777f0531983cf18,32,35),(0xa6ebadcec221ab962,32,45),(0x91767f0c927165012,32,46),(0x6251f16536319d09a,32,49),(0xa57368bdb1f1c0796,32,50),(0x16c45e804c1d8ff2,32,51),(0x7851f8e110e171782,32,56),(0xcfa622c43ec6a5778,33,35),(0x61426bd404aef59b0,33,51),(0x99d672d63816a9472,33,53),(0x190af85a8bacc4fd5c,35,49),(0x1eff1034638f17a6b0,35,51),(0x5330a6d330f91a496,35,52),(0x24141c6ce50bb04d,38,49),(0xde7e872310fcd0aa1,44,49),(0x31d00321888ad0a8c,44,57),(0x4b362407eb317b911,45,52),(0xae7334e46b1f51543,46,49),(0x157c54459c5d9f336c,46,52),(0x1b074351f8e6230a64,46,57),(0x78acc7d2b718e1386,49,51),(0x577db4970a0d1de6a,49,52),(0x7f5c4108cc6a0009e,49,57),(0x3e4a5eb27fa345ed6,50,51),(0xa636a5a0c91872191,50,52),(0x2f21c09636af67ce5,51,52),(0x31f24fb95aa91a9d3,52,56),(0x33787fa1874d98575,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x84031b64971e6b8c,![3,1,-3,3,1,0,-2,2,0,-3,1,0,-4]),(0x148982e65b2c266f4,![0,2,2,1,-4,3,-2,3,-2,-1,-1,-2,2]),(0x1017b225e2dc8b754,![2,0,2,-1,-4,1,0,3,-4,1,1,-3,3]),(0x8f43ebc844c34224,![2,0,-3,-2,0,-4,3,1,0,3,-1,1,1]),(0x1b0584eb09d21c98c,![2,1,0,4,0,-1,1,-1,-1,-2,0,0,2]),(0x1aa765d997d949198,![1,2,-2,-3,2,-4,4,-3,1,3,-3,2,2]),(0x5c80da0ce1ae448,![20,22,-8,40,10,-22,-14,-32,-21,-17,22,3,38]),(0x1e630bf6a8789c820,![1,0,1,0,-3,-4,-1,4,1,2,0,-1,3])]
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
theorem conclusion : AffineWireTree.Solves t10695 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10695

namespace W113Vega13.C00.N10697
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10697
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10697.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2037d3baefd6,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0x1321ca43082cd8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013002]⟩,⟨2,0x16bcc88dce7094,0x1001210111000,[.raw 2 0x1f7757f 31 0x53a193905380f3505320a31052e052c192b012802191c18020d4b1b012f02]⟩,⟨2,0x14a5e4642a8598,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013502]⟩,⟨2,0x1de3774b424b70,0x110201000111,[.raw 2 0x35fdfd5 31 0x12f02053a193905380f3505320a31052e052c192b012802191c18020d4b1b]⟩,⟨2,0x232e159b666904,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x2593d1d2ae8954,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x71feae56285d6,0x110101000012,[.raw 2 0x35ddff7 8 0x13502012d020204]⟩,⟨2,0x106ad8cb16b222,0x120100111100,[.raw 2 0x37df55f 10 0x1370133013206012b02]⟩,⟨2,0xa5a10b72ab6ca,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013302]⟩,⟨2,0x189d5b5b8daa1e,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201370133013206]⟩,⟨2,0x1f73b52cdab5da,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x2f14f37ea7512,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x2c4bcbe4a5c0d4,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13a02013002]⟩,⟨2,0x14549280505f8a,0x20110101100,[.raw 2 0x3fd775f 10 0x1320201370133012b06]⟩,⟨2,0x6fcd40bb9b77e,0x10110201100,[.raw 2 0x3dd7f5f 29 0x1320205390a370a350a33052e1423021a0619021302120211060e1e19]⟩,⟨2,0x5037c9279d0c2,0x110211000111,[.raw 2 0x35f5fd5 23 0x53a0539053605350532021f021b0219040e0f13012e02]⟩,⟨2,0x488f5f8ff584,0x1101001210011,[.raw 2 0x177ddf5 29 0x5390a370a350a33052e1423021a0619021302120211060e1e19013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10697.length) := [(0x24fe94f6f6b0b8,2,39),(0x1a2cc0f368789c,3,13),(0x23978e073b9f5c,3,25),(0x1d05a8e5c6d2164,6,44),(0x86edf4afdc078,12,33),(0x106213c1cc20594,13,35),(0x50996a9bba5474,13,44),(0x228570035df2a8,13,51),(0xbfbaddd43ddb4,14,14),(0x16accddcfcb94,14,52),(0x79026af3e5784,15,50),(0x911ebf1feb08,16,31),(0x16e049209535cc,17,25),(0xd9ae1eafe08c,18,25),(0x1c338b35c48ec4,18,58),(0x113a5bf2384ea8,22,31),(0x4b12423ef37680,22,35),(0x548610e90ee46,22,49),(0x4077cabb984160,22,58),(0xeb7957f0b5ab0,24,24),(0x454ed86fb3d7c0,24,53),(0x3d12c78f60dfe6,24,56),(0x38b002a877cf2,24,57),(0x358ad06946c838,25,32),(0x2b22429e54d538,25,33),(0xa894789dd6a7d8,25,35),(0x21ba68482807b2,25,44),(0xfe88118bd0996c,25,46),(0x6f498245383594,25,47),(0xd529e117bb6d2,25,56),(0x135bc3502cd1958,26,35),(0x37e9a6659f70ae,26,51),(0x15cad247a541ec,27,50),(0x893735cdd4aaf8,30,35),(0x53c269714e4ec,31,31),(0x132e860264580b0,31,35),(0x167e70d6803aaa,31,44),(0x3189ba2cf662a,31,50),(0x6d3815da3e3074,31,53),(0x2213429ba81f84,32,32),(0x27b2afd1db24b4,32,33),(0x174513196eb70,32,40),(0x3f715ee384cdba,32,44),(0x76b1a28da11b4,32,45),(0x750f11b8701cf2,32,46),(0x5dfb64cbee870a,32,51),(0x2b11a191af29da,32,57),(0x44dfafb462c3ec,32,58),(0x15678c7cdc7098,33,33),(0x8b6e191375c864,33,44),(0x895247a2686800,33,51),(0x956040d35e29fa,33,53),(0x9a2a84aebd12,35,39),(0xdc1c45a241656,35,40),(0x4df99f7f21ac,38,49),(0x7c895563368cb,38,56),(0x4252bd689e447,39,49),(0x45b975e35dc6a,40,49),(0xcceb33ea9a9d,41,50),(0xf9a762f3ba6fb5,43,44),(0x1c5801543be79,44,45),(0x122ec256204699b,44,49),(0x160394a1742fab7,44,58),(0x889dd76d00fe90,46,58),(0x61a9ff9c8159c3,49,51),(0xcee1717272a70b,50,50),(0x1fc0d6a1779ac2,50,54),(0x1c35d676f01dd0,50,57),(0xef266045e6308c,51,58),(0x1d660fba63ec4c7,53,55),(0x4680dc066b64ea,57,58)]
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
theorem conclusion : AffineWireTree.Solves t10697 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10697

namespace W113Vega13.C00.N10698
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10698
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10698.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x74b6387ed8,0x110201000111,[.raw 2 0x35fdfd5 31 0x12f02193905380a3505320a31052e052c192b01280a2402191c18020d4b1b]⟩,⟨2,0xac85f5a2b2,0x120100111100,[.raw 2 0x37df55f 10 0x1370133013206012b02]⟩,⟨2,0x2aac5b052c,0x1001210111000,[.raw 2 0x1f7757f 31 0x193905380a3505320a31052e052c192b01280a2402191c18020d4b1b012f02]⟩,⟨2,0x79171b6812,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x7372d4f7bc,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x8db6d09960,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201370133013206]⟩,⟨2,0x1053494ff8,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0xe7ca7408a,0x110211000111,[.raw 2 0x35f5fd5 21 0x539053605320a24021f021b0219040e0f11012e02]⟩,⟨2,0x4eef60b2be,0x1001011210011,[.raw 2 0x1f75df5 26 0x12a01290128012701261421141a461901af11013a0133013206]⟩,⟨2,0x1d750b3516,0x110100201100,[.raw 2 0x35dff5f 26 0x13a0133013206012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10698.length) := [(0x35a87a53e4,2,39),(0x2ed01d544,2,42),(0x9827e7062,2,57),(0xfc3f127c1c,3,13),(0x178f3696a64,3,33),(0x28c2983ee6c,3,43),(0x11bf9cf574,4,18),(0x8d0e9a499e0,4,53),(0x75eb7188d38,6,44),(0x1e097a53402,6,56),(0xa4b47e6df6,13,44),(0x121be5eab88,13,45),(0x189ecd1a872,13,51),(0x1ea648d5bbc,13,58),(0x2f9642c0b4,14,14),(0x2951a64df4,14,24),(0x1bb7066b68,14,31),(0x759538b61a,14,44),(0x4445214876,14,49),(0x1024a464a5e,14,52),(0x1f7418612a,14,57),(0x10c816e2402,14,58),(0xc7aea3b5bc,15,35),(0xcb269f4038,15,49),(0x266c48efc8,16,31),(0x427d85684c,17,24),(0x1aac909350,17,25),(0x3caf66f128,18,25),(0x9853bc834,18,32),(0x3f83c39d4,22,31),(0x14fdc74b08,24,38),(0x1c2f1d6b18a,24,43),(0x2bcd993dd3c,24,49),(0x6d791b210,24,58),(0x397b51dbc8,25,26),(0x1972bdfe10,25,33),(0xf6eb1fdc94,25,47),(0x5bc0232f96,25,51),(0x37a7cb0370,25,52),(0x14e714b38e8,25,56),(0x268f0a5f8e2,25,58),(0x27e80cb8c4,26,31),(0x31fa6abbecc,26,35),(0x3cadffc9308,26,36),(0xff518f600,26,51),(0x600eb65774,26,52),(0xf8d3497ac,31,31),(0x1f86ad6c5c,31,33),(0xc30f2b92ec,31,35),(0x1b55d5a866,31,44),(0x21a382f392,31,51),(0x10dbded8b9c,31,53),(0x14cd8d88b3e,31,58),(0x17957d1b5d8,32,35),(0xdab2638bba,32,53),(0x15549046d44,32,54),(0x119397d783e,32,56),(0x1cd24d0393a,32,57),(0x8073572fc6,32,58),(0xa6e8bd224,33,33),(0x190bc146268,33,35),(0x1eede00cc,33,44),(0xc01d6caee8,33,45),(0x1bc83f1fb3a,33,51),(0xfcb65274c6,33,53),(0x2d0e452cda,33,58),(0x40c7a2587,44,49),(0xe10ff95f33,45,49),(0xa3efef2e30,49,50),(0xf14ce7b6f,49,54),(0x2a3dcf77443,50,50),(0x1fbe08e208c,50,51),(0xf024c7daa2,50,54)]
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
theorem conclusion : AffineWireTree.Solves t10698 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10698

namespace W113Vega13.C00.N10699
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10699
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10699.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x44c1e43d44e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0xf1ff9132b8e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020404013002]⟩,⟨2,0x576ce3424c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013002]⟩,⟨2,0x7b54b01634a,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013502]⟩,⟨2,0x5ae78d07676,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x11cd5626cf4,0x1001210111000,[.raw 2 0x1f7757f 21 0x535053205310a2e021f02190418020d0f11012f02]⟩,⟨2,0x2f21f3000e,0x111021000011,[.raw 2 0x357dff5 8 0x130020137020404]⟩,⟨2,0x12906268214,0x110201000111,[.raw 2 0x35fdfd5 21 0x12f020535053205310a2e021f02190418020d0f11]⟩,⟨2,0x4ffaff0246,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013302]⟩,⟨2,0x7fd935a41d8,0x110101000012,[.raw 2 0x35ddff7 8 0x13502012d020204]⟩,⟨2,0x6b8dc68b4bc,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x8aaec2903c4,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x555f6b70be,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x21d5db3236,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0xa39010ec0cc,0x1000120101100,[.raw 2 0x1fdf75f 8 0x137020130020404]⟩,⟨2,0x4f72e6bbf36,0x110211000111,[.raw 2 0x35f5fd5 10 0x1360134013006012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10699.length) := [(0x6203492414a,2,39),(0x1557d4a3ed78,4,53),(0x1cccfeb802ee,7,53),(0x49a50bb015e,12,49),(0x7f3bd599e98,13,17),(0xb39db77a440,13,32),(0x991c8a3e5798,13,35),(0x41a334b24fbc,13,44),(0xec80272e07e,13,46),(0x294d17f3c5e,13,51),(0x7ce5aa3b06c,14,14),(0xae4e10b09c4,14,25),(0x5878e618bc8,14,26),(0x1bc5a689ea4,14,48),(0xe869ca9cc08,14,49),(0x455ca7eec88,15,32),(0x27402d646a8,15,33),(0xc4a0fb2ef4,16,32),(0x294d17f3c5e,17,49),(0x43743265fd8,17,55),(0x72061dfc560,18,32),(0x90c6c08cd08,22,32),(0xf4cabc37718,22,55),(0x3807b3e3ca4,24,43),(0xcf191fe805a,24,44),(0x3ecefedab5a4,24,46),(0xb16329bb984,24,55),(0x7c0ef28a33c,25,32),(0x16ac47020d10,25,33),(0xb06fe9216a6,25,44),(0x3706fc4b74e2,25,46),(0xeba9bf0046,25,47),(0xb390520ae3bc,26,35),(0x51062394802,26,43),(0x2d63d2b69fa,26,44),(0x42e149518c,26,53),(0x327fe7d0b7c4,26,55),(0x25e4db8468a,27,48),(0xa20788356b0,27,50),(0x10e1a7d94df8,30,35),(0x2212ab27efa4,31,35),(0x1a079bcc16c4,31,44),(0x6328c89c9e2,31,50),(0xfaa1639aca4,31,55),(0xf225d8f3104,32,33),(0xa9fb3467b2,32,39),(0x734b72574,32,40),(0x3125dc8706bc,32,46),(0x7b5b702d024,33,33),(0xdc4dedb6b4e,33,43),(0x2201eda2d03a,33,44),(0x3dbcb7c99ef4,33,51),(0x7fa328727ae,33,55),(0x194848fb1fe,35,38),(0x6bc31bb8286,35,39),(0x86c5c1e0a52,35,40),(0x732ec82850,35,41),(0x4e0ffbcfa9a,38,55),(0x7f635ff278c,44,44),(0x2205882b4f8a,44,49),(0x61db9ee3c61,44,55),(0x108ff92cc11e,46,49),(0x3e58096a843f,47,48),(0x3e7c1739c6b,49,51),(0x139b466e1113,50,50)]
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
theorem conclusion : AffineWireTree.Solves t10699 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10699

namespace W113Vega13.C00.N10702
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10702
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10702.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2b4ad,0x1001010111200,[.raw 2 0x1f7757f 6 0x13502012f02]⟩,⟨2,0x3bb22,0x1001010110002,[.raw 2 0x1f775ff 8 0x13402012f020304]⟩,⟨2,0x260e2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013002]⟩,⟨2,48292,0x1100120111100,[.raw 2 0x17df55f 10 0x1350224020b06013302]⟩,⟨2,0x21f03,0x12011000011,[.raw 2 0x3df5ff5 12 0x133020135012f012e020b08]⟩,⟨2,32347,0x112011000011,[.raw 2 0x35f5ff5 10 0x130020135012f012e06]⟩,⟨2,19516,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,12833,0x112011000111,[.raw 2 0x35f5fd5 10 0x1350130012f06012e02]⟩,⟨2,195,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201350224020b06]⟩,⟨2,63324,0x1002100111000,[.raw 2 0x1fdf57f 10 0x12e0201350130012f06]⟩,⟨2,35705,0x110101000211,[.raw 2 0x35ddff5 6 0x12f02013502]⟩,⟨2,45969,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,25095,0x110101001112,[.raw 2 0x35ddf57 8 0x12f020304013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10702.length) := [(14884,0,0),(28858,0,1),(29032,0,2),(28880,0,3),(30436,0,4),(29710,0,5),(29950,0,6),(28733,0,7),(29685,0,8),(29471,0,9),(29657,0,10),(29698,0,11),(28933,0,12),(14799,1,1),(29700,1,2),(29636,1,3),(29085,1,4),(29807,1,5),(29950,1,6),(29564,1,7),(29816,1,8),(29788,1,9),(29840,1,10),(29950,1,11),(0x39be8,1,12),(40852,1,32),(0x3045b,1,46),(0xa1375,1,47),(0xbe3c3,1,53),(14693,2,2),(29146,2,3),(29014,2,4),(29795,2,5),(30149,2,6),(29404,2,7),(29854,2,8),(29877,2,9),(30114,2,10),(29360,2,11),(29316,2,12),(0xf1b1c,2,35),(0xb523d,2,46),(14286,3,3),(28716,3,4),(30019,3,5),(30451,3,6),(29208,3,7),(30026,3,8),(30111,3,9),(30256,3,10),(29078,3,11),(28912,3,12),(0xb61ee,3,36),(0xb7d58,3,49),(15269,4,4),(29563,4,5),(29642,4,6),(28950,4,7),(29524,4,8),(29430,4,9),(29495,4,10),(29104,4,11),(28822,4,12),(0x26cca9,4,35),(0x426a18,4,46),(14718,5,5),(29348,5,6),(29902,5,7),(29471,5,8),(29519,5,9),(29495,5,10),(29651,5,11),(29924,5,12),(14460,6,6),(30295,6,7),(29349,6,8),(29468,6,9),(29102,6,10),(29875,6,11),(30287,6,12),(14646,7,7),(29947,7,8),(29865,7,9),(30138,7,10),(29674,7,11),(29332,7,12),(0x3e4d62,7,35),(14720,8,8),(29530,8,9),(29516,8,10),(29660,8,11),(29955,8,12),(14763,9,9),(29544,9,10),(29891,9,11),(29975,9,12),(14610,10,10),(29942,10,11),(30146,10,12),(14394,11,11),(0x28426c,11,12),(0xe3655,11,49),(14570,12,12),(0xfb0c6,12,25),(0x175a78,12,33),(0x26db2,12,47),(0x3dc34,12,48),(0x1cf2dd,13,35),(55694,13,44),(80892,14,14),(30936,14,25),(13804,14,39),(91835,14,44),(31979,15,44),(7619,16,17),(0x22a89,16,24),(15132,16,25),(56879,16,26),(12217,16,31),(66989,17,46),(48163,17,49),(21858,18,36),(0x4c203,24,35),(19842,24,46),(28277,25,32),(0x345fc,25,34),(0x38c95,25,35),(0x11ec1b,25,46),(0x7cbb5,25,47),(22816,26,32),(90519,26,49),(0x2470a,30,35),(0x37bf2,32,35),(0xf8475,32,36),(0x4ae5f,32,44),(0xbdcc0,32,46),(0x87412,32,47),(52196,33,33),(1877,34,39),(0x3c030,34,53),(0x44a91,35,36),(0x1634f7,35,51),(0xba1c2,35,53),(0x24d0d1,36,44),(0x150a4a,36,46),(0x36f9f6,36,47),(0x8fb83,36,48),(0xc9245,36,49),(0xdb7ac,36,50),(15,39,39),(39334,39,50),(36138,39,52),(0x5d199,43,44),(0x45433,44,44),(0x7cd0b,44,51),(37414,44,52),(0x13af07,46,49),(0x194ea1,46,53),(0xc3961,47,49),(0x10a230,47,53),(0xb645c,50,52),(0x2043c,51,52),(0xc3157,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(492,![1,-3,-28,27,32,-22,26,-21,-22,-22,40,-5,13]),(445,![29,8,21,40,22,-16,-37,25,-17,-15,-26,12,29]),(402,![32,13,-10,-16,3,-7,-6,6,-7,2,1,-40,-11]),(1874,![3,7,7,-4,-8,37,4,5,-40,-12,7,6,-3])]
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
theorem conclusion : AffineWireTree.Solves t10702 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10702

namespace W113Vega13.C00.N10705
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10705
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10705.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xb7b9e4fe1a77dd6,0x1001210111000,[.raw 2 0x1f7757f 21 0x1e3705351e321e31372e01290a1f0c185511012f02]⟩,⟨2,0x109b2ad1162a0ca6,0x12011000011,[.raw 2 0x3df5ff5 12 0x133020131012f012e020208]⟩,⟨2,0x3f81933f935a936e,0x1001010110002,[.raw 2 0x1f775ff 8 0x13402012f020304]⟩,⟨2,0x12a5cbb3ff80cae4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x11dd4ead6ec3049e,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201310224020206]⟩,⟨2,0x258d4c2ea217c44,0x12011000111,[.raw 2 0x3df5fd5 12 0x1330202040131012f012e06]⟩,⟨2,0x19380ec8e5dc10bc,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0xb1d1629d53b6a98,0x110101000012,[.raw 2 0x35ddff7 8 0x13502012d020204]⟩,⟨2,0x2adbb1868a4f802,0x1100120111100,[.raw 2 0x17df55f 10 0x1310224020206013302]⟩,⟨2,0x211b39b8712ea598,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x547d607d637cf14,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x75b8b6d0f145cf6,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020c04013602]⟩,⟨2,0x48c528929181fe,0x20110101100,[.raw 2 0x3fd775f 8 0x132020136020c04]⟩,⟨2,0x118b6b8bf19e8b70,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0xd8a2ee3c29cda52,0x10120101100,[.raw 2 0x3ddf75f 10 0x1320201370131012f06]⟩,⟨2,0xdcf26d0335821b8,0x1121001010011,[.raw 2 0x177ddf5 8 0x136020c04013202]⟩,⟨2,0x11125f2734555ae,0x11201000011,[.raw 2 0x3d7dff5 14 0x133012f012e0601310224020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10705.length) := [(0x12fc2e7bb81bf56e,2,39),(0x4aad6d55e534bea8,12,32),(0xe2720ff5a22cdfec,12,33),(0x2983e152923b7878,13,14),(0x93f758aff5a36450,13,35),(0x7410de07876eab9e,13,53),(0x27decd21bd65f84,14,14),(0x101956eebe384d86,14,15),(0x225446fbab7c1da8,14,26),(0x162309f2b860b55c,14,30),(0x152f404537baadb4,14,31),(0x87beceb0aac29e,14,38),(0x52e7c5a4ca477c4,14,49),(0x7a03d82ea3e89cd4,14,55),(0x3937dfc83793a1a,15,18),(0x4563e0c5bfcb85f9,15,44),(0x1112c0d9a92d7771,15,46),(0x1a1c1a2735837ba9,15,52),(0x13f44c62e492a1b7,15,53),(0x134a6a7de1a7afcc,16,34),(0x441d49522400a20,16,46),(0x19679fdf8d5eb504,16,49),(0x2844620fa4a41988,16,50),(0x4f4e3159f92f0ca2,17,46),(0xe1cc47f16f8e7cc,17,54),(0x17595e71249abb18,18,54),(0x109dd4ee689af3c4,20,53),(0x42a239570e29f6e8,21,35),(0x14f1f961baef1368,22,35),(0x717ad4f2fd017348,22,36),(0x11744f7d486610bc,22,49),(0xa5d6196aebb10d78,22,55),(0x38dc0f72e54e802,24,42),(0x1004cfb501313c2a,24,46),(0xe3b2621c090d73c,24,53),(0x36a55eab5f6c4e5a,25,46),(0x2fa54a17e86bfdcc,25,47),(0x76ffdfd4e6d78bf8,26,35),(0x3458ff498623f09e,26,49),(0xbb376ad5997d1d2,27,52),(0x40e01b5f8d9dbba,29,49),(0x56515c55f207d0a4,29,53),(0x131789dc025ab0f8,30,46),(0x20232962495e7c58,30,53),(0x4b9a9e42725288dc,31,44),(0x3de74a798d39b1e4,31,53),(0x92ac231dd5aa678,32,32),(0x4863797a9603774,32,33),(0x17f584595242be94,32,44),(0x8ea2084ad9433c0,32,46),(0x1a135bebbac2c976,32,54),(0x4d59a2eddf9f2916,32,55),(0x26f86f483429a5c4,33,33),(0x520a2f0d9b632688,33,35),(0x1bb5a7d7b476640c,33,53),(0x124a88ee7aa7cdfa,33,54),(0x7fb67865d768790a,34,49),(0x991c724110d68be,35,39),(0x95e8216c808b3ce,35,40),(0x1a2c8d9aa567e55c,35,41),(0xcf3d5f635ad8c3c,38,46),(0x1a8320a4eb09200,38,53),(0x2238c405ca86036,39,50),(0xf6ebb97e7b9597,40,44),(0x20779f9a17985a6,41,52),(0x2028a71b69efd4e,41,53),(0xa78cad17cc2f9b,42,50),(0x460a5437c9949a0d,43,44),(0x29a8d27a6304c04,44,44),(0x2bbc085baed5822b5,46,55),(0x8814d99b07975649,50,50),(0x428392a3ec8d44d1,50,52),(0x694ea929dd613902,51,51),(0x7927b4200315e136,54,55)]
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
theorem conclusion : AffineWireTree.Solves t10705 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10705

namespace W113Vega13.C00.N10706
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10706
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10706.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2896b1b08a6,0x1001010110002,[.raw 2 0x1f775ff 8 0x13402012f020304]⟩,⟨2,0x6ea213c4fc,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x26280ac75fc,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0xef1ca1dddc,0x1001210111000,[.raw 2 0x1f7757f 26 0x1e3319323731692e01293c24141f0a1920180a0d01a015012f02]⟩,⟨2,0x34af0fb5f2,0x110101001112,[.raw 2 0x35ddf57 8 0x12f020304013402]⟩,⟨2,0x103cd0b9832,0x120100111100,[.raw 2 0x37df55f 8 0x137020404012b02]⟩,⟨2,0x1a8fde4fc9a,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020137020404]⟩,⟨2,0x6b78afea3a,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x15b44bc798,0x20110101100,[.raw 2 0x3fd775f 8 0x132020136020c04]⟩,⟨2,0x13f01ba63e2,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x537b7e624a,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0x9c4c1ba1e,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013702]⟩,⟨2,0x92948d15c0,0x110100201100,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩,⟨2,0xdb99e6d9ce,0x110101201100,[.raw 2 0x35ddf5f 10 0x1370206040134020104]⟩,⟨2,0xa0d5dd7472,0x120100101100,[.raw 2 0x37df75f 8 0x13702012b020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10706.length) := [(0x7e65cc5e1e,2,39),(0x4d7847d26d8,3,13),(0x1291c7c1f00,3,33),(0x408f46d9754,6,17),(0x1f1383ad2f0e,6,46),(0x26f4b928c9b6,7,55),(0x66243eea880,12,24),(0x6867bd23e78,12,33),(0x17a5a4722ac,13,17),(0x138983743c,13,18),(0x5278f466368,13,35),(0x32f38c7399e,13,44),(0xbad8345e2,13,51),(0x4f17532e4e6,13,53),(0x10584cae30c,14,14),(0x25ab2c47f0,14,17),(0x4e85c8f380,14,18),(0x14a3ec99298,14,31),(0x9ce5470c6,14,39),(0xb78874a0fa,14,43),(0x329c5adbc76,14,44),(0x14bcb502c70,14,53),(0x36902fbbb0c,15,49),(0x1155b163cc8,17,24),(0x78c5d53f84,17,32),(0x13d6a9c078,17,33),(0x9e97ad909a,21,49),(0x6799ef53444,22,36),(0x599108454,22,49),(0x147499389b4,24,24),(0x107b523776,24,39),(0x36d681ea0cc,24,43),(0x19c0b076a86,24,45),(0xe34f515954,24,46),(0x1298d13d0a0,24,49),(0x1c1e471a5e0,25,25),(0xcd29b546c0,25,29),(0x159d8799fc2,25,46),(0x99aa445de2,25,47),(0x1d694e7cc34,25,51),(0x5f7fcc80600,25,55),(0x6c072cdaf80,26,35),(0x1423841d018,26,36),(0x2c338120ea,29,49),(0x33f0bfad8ca,31,44),(0x1bdf4d8b1bc,31,53),(0x592dc10d6e,31,55),(0xb64dfa2d0,32,32),(0xa7c7973f94,32,33),(0x1daf7a55fb8,32,53),(0x1752e1d4044,32,54),(0x72d1c113532,32,55),(0x205e42d7d38,33,33),(0x11752f08d30,33,35),(0x52b9e9d38b0,33,53),(0x70f8301e3ea,36,55),(0x5111f414b7,38,51),(0xa0f6be430,41,51),(0x24acc4ac51,42,51),(0x273c7521ed9,44,44),(0x4ecd522b723,44,49),(0x3626ffaf5f3,46,49),(0x5c5dcd7a472,47,49),(0x41387abcc9d,50,50)]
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
theorem conclusion : AffineWireTree.Solves t10706 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10706

namespace W113Vega13.C00.N10707
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10707
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10707.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3b691d76bd8fa4260,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136020404013002]⟩,⟨2,0x811d60ed83ae59d2,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201310224020206]⟩,⟨2,0x13f1f630000b24ab8,0x12011000011,[.raw 2 0x3df5ff5 12 0x133020131012f012e020208]⟩,⟨2,0x58988dc7bf94819ee,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x1eddb297010a8dfa8,0x111021000011,[.raw 2 0x357dff5 8 0x130020136020404]⟩,⟨2,0x576ff54ee4fb42f04,0x1001010110002,[.raw 2 0x1f775ff 8 0x13402012f020304]⟩,⟨2,0x26da118a81ece5ed8,0x110101001112,[.raw 2 0x35ddf57 8 0x12f020304013402]⟩,⟨2,0x281a1d3d532ca6722,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x2f4b26cafcd93b97e,0x110101000012,[.raw 2 0x35ddff7 8 0x13502012d020204]⟩,⟨2,0x1d027ea99e676d22,0x1000210101100,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩,⟨2,0x47572d38a4c2850e6,0x1000120101100,[.raw 2 0x1fdf75f 8 0x136020130020404]⟩,⟨2,0x1dd68273b180ac79e,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x136edac70040e8de6,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0xd0e5e28b50a9fbee,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020130020204]⟩,⟨2,0x138b61ed68ae784a6,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x3899b3c393150540,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e02012f020704]⟩,⟨2,0x800bac3d4261262a,0x111201000011,[.raw 2 0x357dff5 10 0x1350209040136020404]⟩,⟨2,0xceae7c5c2cdd928a,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10707.length) := [(0x2fc901cdaef263402,2,39),(0x15b06ca5dc8fe6a52,2,42),(0x2e406c622b38b8af74,12,33),(0x5b09d9e5d5f6f693c,13,14),(0x57296d22bafe5b4cc,13,32),(0x34829cf9fb8c66a35c,13,35),(0x1503280bc201a60392,13,44),(0x106dc23e5ee4199f44,13,46),(0x39803f73d2089b694,13,52),(0x2d1579bd220d5893c,14,14),(0x6ca9f1e7d703d9dbc,14,25),(0x5407e732c9a506b14,14,26),(0x11e2e6877a73896e8,14,31),(0x201f7561c806e822,14,38),(0x24ccf568d8576db4,14,39),(0x8493b5ab7978d8c32,14,49),(0x910c7950180521aa,15,44),(0x280557058efc0d74,15,52),(0x870393fdd73cef864,15,54),(0x1409bd3128b64d270,16,33),(0x7e801c8e2deaa8ea,16,49),(0x47ff2d9645b6a850,17,29),(0x15df512e36bb742b4,18,33),(0x286538c9bb8cd2550,18,49),(0xa65f6291f72217d4,19,29),(0x313646de8be907380,19,32),(0x280557058efc0d74,20,54),(0x19cde7ce93a888bec,21,35),(0x4215dce0e14086bb4,22,32),(0x122d564f047a72188,22,33),(0x3785b7e9da9038f76,22,49),(0x136220ba0f44b3d26c,22,54),(0x432919ba651da7e0,24,29),(0x1c2fff1f6eca1f2a72,24,46),(0x430efc8a27b74bb06,24,53),(0x5b79e923ca739e938,25,34),(0x22c73957a908f41d8,25,35),(0x1bdabd622aa4b29a96,25,46),(0x2cbf6afe0c1a99608,25,47),(0x24cf0c1cc0d9cbcc24,26,35),(0x618e7a5e05261d008,26,44),(0x4b6e633009c9e0540,27,53),(0x771d7ba02d816393e,27,54),(0x7d5e454d2cf7fa18,29,29),(0xe1c1950368ef0b60,29,47),(0x6307aa3ee00f444d8,29,53),(0x280557058efc0d74,30,44),(0x7164768fbfca261e,30,53),(0x497a76bb260cd2eec,31,44),(0x4913ae0f240161244,32,33),(0x38de9fc2728d5592,32,39),(0x3744cf7a8b8d7dfe,32,40),(0x25e7b7040f611acc,32,41),(0x35fcda5e1afde80fc,32,43),(0x12b3565b4c11e1094,32,44),(0x4acab80808da05484,32,46),(0x44e37e2f5756734c8,33,33),(0x103c37887c2d063f00,33,35),(0x37f86c5bfe5963b00,33,44),(0x58f53ccd218ba722e,33,46),(0x56b3f309b904da4fc,33,53),(0x124bdf50dbb92143a,35,39),(0x124bdf50dbb92143a,35,40),(0x4c4f060e6b1a31cd8,35,41),(0x10f1c4f5a87719ee7,38,46),(0x18498db8d96738372,38,54),(0x37fc13e84f630dc9,39,49),(0x355c7407695011f,41,52),(0x65e8c641614c5c04,42,49),(0x1119a59778f983db8,42,51),(0x5bae7078394fb8f5d,50,50),(0xc37352b014c411ffe,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t10707 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10707

namespace W113Vega13.C00.N10710
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10710
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10710.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x28e84,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,85376,0x1001210111000,[.raw 2 0x1f7757f 21 0x193505331e311e2e01290a240c180a175511012f02]⟩,⟨2,17796,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013402]⟩,⟨2,45376,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201310224020206]⟩,⟨2,0x258e4,0x12011000011,[.raw 2 0x3df5ff5 12 0x133020131012f012e020208]⟩,⟨2,0x321b0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136020c04013002]⟩,⟨2,16367,0x1100120111100,[.raw 2 0x17df55f 10 0x1310224020206013302]⟩,⟨2,63808,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,57385,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,27699,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020130020204]⟩,⟨2,68025,0x110201000111,[.raw 2 0x35fdfd5 21 0x12f02193505331e311e2e01290a240c180a175511]⟩,⟨2,43935,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,47617,0x110101002110,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10710.length) := [(13553,0,0),(28063,0,1),(28017,0,2),(27695,0,3),(27561,0,4),(27630,0,5),(27939,0,6),(27395,0,7),(27630,0,8),(27558,0,9),(27582,0,10),(27146,0,11),(27640,0,12),(0x2ccef,0,36),(13056,1,1),(26846,1,2),(26962,1,3),(26262,1,4),(28052,1,5),(27402,1,6),(28774,1,7),(28028,1,8),(28115,1,9),(27955,1,10),(27447,1,11),(27611,1,12),(0x165760,1,35),(13662,2,2),(27270,2,3),(26909,2,4),(27883,2,5),(27281,2,6),(28278,2,7),(27911,2,8),(27928,2,9),(27599,2,10),(27829,2,11),(27609,2,12),(0x321b58,2,36),(0x38307,2,46),(0x1d42d,2,49),(13646,3,3),(26971,3,4),(27827,3,5),(27741,3,6),(28096,3,7),(27816,3,8),(27815,3,9),(27873,3,10),(27329,3,11),(0x296981,3,12),(0x227465,3,35),(0x1390e6,3,49),(13086,4,4),(28057,4,5),(27938,4,6),(28618,4,7),(28062,4,8),(27969,4,9),(28198,4,10),(26822,4,11),(27597,4,12),(0x1c7a2a,4,35),(0xd6351,4,46),(0x26039e,4,47),(13773,5,5),(27516,5,6),(27329,5,7),(27534,5,8),(27515,5,9),(27393,5,10),(27866,5,11),(27630,5,12),(13721,6,6),(27641,6,7),(27520,6,8),(27559,6,9),(27786,6,10),(28011,6,11),(27645,6,12),(13410,7,7),(27317,7,8),(27318,7,9),(27239,7,10),(27893,7,11),(27648,7,12),(13778,8,8),(27514,8,9),(27390,8,10),(27898,8,11),(27612,8,12),(13758,9,9),(27436,9,10),(27810,9,11),(27632,9,12),(13884,10,10),(27664,10,11),(27638,10,12),(13440,11,11),(27618,11,12),(0xaa657,12,12),(0x1168b4,12,25),(0x1c484,12,26),(0xb58dd,12,33),(0x253560,12,49),(0x6af09,12,52),(0x42dda,12,54),(0x18b14c,13,35),(0x579d6,13,44),(0x5b698,13,46),(0x4ce97,13,47),(0x28e4b,14,14),(0x1166d0,14,34),(0x61bf4,14,53),(0x58a09,17,34),(0x3c0f7,17,46),(0x1af3e,20,35),(0x6194c,22,35),(13326,23,35),(0x203a8,23,46),(0x39bad,24,34),(0x3d381,24,46),(0x45a4a,24,53),(0x1c361,25,32),(0xc53c4,25,46),(0x52ad0,25,47),(0x19d9e,25,50),(0x32852,26,35),(17473,27,46),(0x93f4d,28,35),(68929,28,36),(0x3681a,29,36),(0x1c1ad,29,47),(0xa18ee,30,35),(48666,31,53),(0x171f5b,32,36),(0x4114a,32,44),(0x2b13f,32,52),(45628,33,33),(0xa1135,33,36),(0x5213f,33,46),(12735,33,52),(0x24c90a,34,36),(0x2d4417,34,54),(0x19e260,35,44),(0x8987e,35,51),(0x4ac0f0,36,44),(0x1e752,36,49),(0x384f1,36,50),(0xf58f4,36,54),(12918,38,46),(3070,39,53),(0xe175c,44,45),(0x9715a,44,51),(0x7daa1,44,53),(0x23f64,44,54),(0x92c41,45,49),(0x11c10f,46,54),(0x44d8e,49,54),(0x1b3da,50,53),(0x1fffe,51,51),(0x31930,52,52),(35027,52,54),(4288,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(711,![1,14,36,-8,-24,14,-28,12,14,14,-40,15,0]),(670,![6,-40,-20,-19,-40,12,1,30,12,12,12,-13,-1]),(249,![32,-17,-20,5,18,-4,-27,7,-4,0,-1,40,0])]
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
theorem conclusion : AffineWireTree.Solves t10710 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10710

namespace W113Vega13.C00.N10711
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10711.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,80290,0x12011000011,[.raw 2 0x3df5ff5 12 0x133020131012f012e020208]⟩,⟨2,0x1f8ef,0x110201000111,[.raw 2 0x35fdfd5 21 0x12f02193505331e311e2e01290a240c180a175511]⟩,⟨2,0x2bccf,0x1001210111000,[.raw 2 0x1f7757f 21 0x193505331e311e2e01290a240c180a175511012f02]⟩,⟨2,4363,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201310224020206]⟩,⟨2,67826,0x1100120111100,[.raw 2 0x17df55f 10 0x1310224020206013302]⟩,⟨2,80378,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,7728,0x110101002110,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,69296,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013402]⟩,⟨2,46066,0x20110101100,[.raw 2 0x3fd775f 8 0x132020136020404]⟩,⟨2,22123,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,9296,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0x1fac7,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,33620,0x1121001010011,[.raw 2 0x177ddf5 8 0x136020404013202]⟩,⟨2,0x22541,0x20110111100,[.raw 2 0x3fd755f 8 0x132020404013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10711.length) := [(3746,0,0),(9298,0,1),(8801,0,2),(7872,0,3),(8312,0,4),(7871,0,5),(7915,0,6),(7311,0,7),(7580,0,8),(7891,0,9),(7060,0,10),(8296,0,11),(8050,0,12),(3286,1,1),(6723,1,2),(7434,1,3),(7158,1,4),(7747,1,5),(8241,1,6),(8595,1,7),(7816,1,8),(8079,1,9),(9510,1,10),(6518,1,11),(7298,1,12),(3482,2,2),(7718,2,3),(7574,2,4),(7838,2,5),(8162,2,6),(8290,2,7),(7938,2,8),(7958,2,9),(9122,2,10),(7068,2,11),(7254,2,12),(0x58e85,2,25),(0x55b2ed,2,34),(0x3c16ad,2,35),(0x238541,2,36),(0x13de4c,2,46),(0x445a85,2,49),(0x2ddd32,2,54),(3844,3,3),(7815,3,4),(7343,3,5),(7934,3,6),(8109,3,7),(8180,3,8),(8182,3,9),(8046,3,10),(8524,3,11),(8295,3,12),(12122,3,13),(0x902d0e,3,36),(3868,4,4),(7754,4,5),(7805,4,6),(8258,4,7),(8084,4,8),(7942,4,9),(8293,4,10),(7699,4,11),(8062,4,12),(0x195e5c,4,47),(3422,5,5),(8132,5,6),(8074,5,7),(8112,5,8),(8418,5,9),(8035,5,10),(8949,5,11),(8477,5,12),(3841,6,6),(7924,6,7),(7785,6,8),(7805,6,9),(7580,6,10),(7650,6,11),(8193,6,12),(3718,7,7),(7807,7,8),(7750,7,9),(7429,7,10),(8225,7,11),(7628,7,12),(0xf3acee,7,35),(0x22599,7,46),(4011,8,8),(7776,8,9),(7661,8,10),(8095,8,11),(7890,8,12),(3797,9,9),(7797,9,10),(7331,9,11),(7527,9,12),(3225,10,10),(8662,10,11),(8633,10,12),(3327,11,11),(7139,11,12),(3281,12,12),(0x34eba,12,49),(0x30f32,12,51),(0x73bf7,12,53),(0x46d7c,13,52),(35121,14,14),(0x8c809,14,53),(0x3d1b0,14,54),(42727,15,31),(0x45fb2,17,53),(12890,18,53),(0x2b84c,24,24),(0x1c3a9,24,53),(6165,25,34),(0x452e4,25,35),(0x26049,25,45),(0x15d58c,25,46),(49586,25,47),(0x7408a,25,50),(0x97f61,25,54),(15187,26,36),(20632,28,36),(0x29cb6,29,36),(0xcbc5f,31,35),(45284,32,34),(0xe46e0,32,35),(0xf1df6,32,46),(80032,32,47),(0x3bfa9,32,54),(86675,33,33),(0x824b7,33,35),(0x87435,33,36),(8817,33,54),(0x20430c,34,36),(0x199b71,35,35),(0x4e126,35,49),(0xf5898,35,53),(0x71352,36,45),(0x66dbb,36,46),(0x619e9,36,51),(3302,39,53),(0xe7291,43,45),(0x21c16,44,45),(0x50913,44,49),(0x2f3c3,44,53),(0x66591,45,46),(0x1ba317,45,49),(0x827e5,45,51),(0x3b99d,45,53),(0xc7808,45,54),(0x1375a1,46,49),(82257,47,49),(0x72a69,49,54),(0x2a7ca,50,51),(0x15b1df,50,53),(0x7be5b,51,54),(0x1db96,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(20965,![4,1,-3,2,4,-2,-2,-2,-1,-2,3,2,0]),(37721,![3,-4,-2,-1,-2,-1,-1,3,1,1,2,-2,1]),(288,![26,-40,-23,-9,-22,-5,-6,28,7,5,25,-21,13]),(274,![1,-3,-1,22,2,40,-12,-3,-4,-21,-4,-39,-19]),(0x1a79d,![3,4,1,-3,-1,-1,1,0,-3,1,1,-3,-1]),(62,![29,40,7,-26,-14,-11,14,-2,-27,10,8,-31,-8]),(52577,![1,-2,3,-4,0,2,-3,2,2,1,-2,1,-4]),(188,![18,-32,-31,0,-2,1,17,0,1,-1,40,-20,-39]),(684,![30,10,22,1,40,-4,2,-30,-4,-6,-1,-6,-11])]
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
theorem conclusion : AffineWireTree.Solves t10711 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10711

namespace W113Vega13.C00.N10715
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10715
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10715.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3fa3efe10b4731f2ac,0x1001010111200,[.raw 2 0x1f7757f 6 0x13802012f02]⟩,⟨2,0x25aef12bc69c32510,0x1001210111000,[.raw 2 0x1f7757f 26 0x1e333731372e192c01286e240a1e0a1d0a192a1801a015012f02]⟩,⟨2,0x1ddce9cf323e8cc6e2,0x11012000011,[.raw 2 0x3d77ff5 12 0x13302013801350134022408]⟩,⟨2,0x49417798903c5ac00,0x12011000011,[.raw 2 0x3df5ff5 12 0x133020138012f012e020b08]⟩,⟨2,0x9fdd4a9bce7c13d4a,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201380224020b06]⟩,⟨2,0x95d018c60f9b44ca6,0x1100120111100,[.raw 2 0x17df55f 10 0x1380224020b06013302]⟩,⟨2,0x1a0d71a9df499b092c,0x112101000011,[.raw 2 0x35ddff5 27 0x5537553301aa2f552e012a01270a1f401d0a160a1201f515013802]⟩,⟨2,0x74857db05da6b45e2,0x110101000211,[.raw 2 0x35ddff5 6 0x12f02013802]⟩,⟨2,0x1f7a437a9d81060254,0x1001010200111,[.raw 2 0x1f77fd5 17 0x136020537052c0a240620021d02190a0d]⟩,⟨2,0x8d04615abc50655e,0x110101002110,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0xa61b1663a86581ad0,0x1001012110001,[.raw 2 0x1f775fd 12 0x13801350133022408013402]⟩,⟨2,0x12befaa5230c0112d8,0x10110201100,[.raw 2 0x3dd7f5f 8 0x132020135020104]⟩,⟨2,0x29deb8515bcef5ec22,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013002]⟩,⟨2,0x9170228b7f32051fc,0x110101211000,[.raw 2 0x35ddd7f 17 0x537052c0a240620021d02190a0d013602]⟩,⟨2,0x5a63f16dc8d4c4ce2,0x110102001110,[.raw 2 0x35dff57 12 0x13402013801350133022408]⟩,⟨2,0x10e6fefe2ec07b3c0,0x11010200011,[.raw 2 0x3d77ff5 14 0x133022204013801350134022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10715.length) := [(0x1847a2d2774cc25658,12,15),(0x1a9ec25cc261c05fe80,12,33),(0x1bfde76b7c9b6ff34,13,22),(0x1cb0dbca94d1ccbfd0,13,32),(0x6821399144141cea4c,13,35),(0x3668b99145185ff5d6,13,44),(0x10df0876a410e13aca,13,45),(0x89773762b5b7d4bf40,13,46),(0x15957355ea029d54f8,13,53),(0x1f7a54e7bb4a61534c,13,55),(0x3cd0cd14392ef6c60,14,16),(0x8baeead2ded977c08,14,21),(0x42ef40a9af4dd39000,14,25),(0x58254cc76a86c889ee,14,43),(0x1db8972b625a3b82ec,14,50),(0x57599c5abcda333b66,14,55),(0x3a1dc6da82f8787c6e,15,44),(0x421f0ed609bd95a1c,16,33),(0x242b52d5ff88ff906,16,56),(0xedbbec26a69e1bf10,17,29),(0xfd91f023c35a53a40,17,53),(0x2c115e6c5ad91fad6,18,53),(0x1faaae01677316248,19,53),(0xdd18ed420aa82e22cc,22,36),(0x8d6f740cef51d002,22,55),(0x2cc835623c0443f324,23,35),(0xda1c6e26b6c0eea68,24,24),(0x13ded63868fe2b71dc,24,29),(0xd3bb5a7614d7bd78fa,24,46),(0x22ba14b7da1d456c44,25,26),(0xfd9cf2e3ac6541950,25,29),(0xb03e22e4bf78f83bb6,25,46),(0xd0e72b0c3e8d8556e,25,53),(0x1c280203e349c7bbc4,26,26),(0xb1848e67fc462b4a20,26,35),(0x2fea06f8a2ea537d38,26,55),(0x786b611d1be60ad296,27,55),(0xc882e1b55deace081c,28,36),(0x28a0d9b7ed3767170c,28,55),(0xa42346b21a823ab80,29,46),(0x1787a8bb26b4b1b736,29,53),(0x10fe3419fb90070024,29,55),(0x175a91d5f8beeea008,31,35),(0x1be9ff8fcc9a9ffcc6,31,44),(0x44c80fe429f36c1790,31,47),(0x1b832eeac0ca0f7100,32,32),(0x16c30480c7e54bf0a8,32,36),(0x8be0846cba06b73c,32,38),(0xb62b04c8f64de86c,32,40),(0x344c6187b2c11bb4d4,32,43),(0x92b3d29bf0b4f3944a,32,46),(0xf438be31298a21e50,33,33),(0x2997f948e680a8734c,33,35),(0x1dbc9473ca416009f8,33,36),(0xc9fc0ec4df5f123f8,33,52),(0xe61ca52ef5120d730,35,38),(0xe3c072f431ab4fa04,35,39),(0x96fbe8f71eb531d70,35,40),(0x1391bb8027f80df2ae,36,38),(0x1398ae875eb129aa8a,36,42),(0x14c2c4eb042f23437,38,50),(0x1ef6afac7cef86041,38,55),(0x97cd2893cb0f247e7,39,47),(0xaf7f90062c68585d9,39,56),(0x27b54e9a390194714,40,51),(0x27b677ef7fc0d7908,42,47),(0x1a9698afee5c1d7b0,42,51),(0x1ff496a55c87260df2,43,50),(0x61ddbbb2830bfc362c,44,45),(0x867cb0ed3ef19f6e6b,46,49),(0x3b464994dfe858372,46,53),(0x15a56708d53cae9e03,49,55),(0x1224f4f3dc871e2b5b,50,50),(0x4fb1d2fe6c60a7ee9c,50,51),(0xdc4a0e9ba0458e9e35,51,51),(0x2f3d16969ef18b8dc4,54,54)]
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
theorem conclusion : AffineWireTree.Solves t10715 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10715

namespace W113Vega13.C00.N10718
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10718
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10718.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1089ea0fb746bdfe9a,0x12011000011,[.raw 2 0x3df5ff5 10 0x13302012e020b020206]⟩,⟨2,0x10a13648849679fb48,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013802]⟩,⟨2,0x1dcfe0ea51481ee7f6,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x2fab4cf12714624de4,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201310224020206]⟩,⟨2,0x4286e756f3fc29b582,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x970bad70bc88f504,0x110101000012,[.raw 2 0x35ddff7 8 0x13802012d020204]⟩,⟨2,0x18c98537dc212143c0,0x1001010200111,[.raw 2 0x1f77fd5 32 0x13602193901a0381e336e31692e502c01286e2401a020141e2019140d02d919]⟩,⟨2,0x24d6d51b440acfb6e,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013402]⟩,⟨2,0x24aabf11b192a960a,0x110101002110,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x38c9f6e98718a7f5e,0x10110201100,[.raw 2 0x3dd7f5f 8 0x132020135020104]⟩,⟨2,0x67301f4df4494f5d2,0x1001210101100,[.raw 2 0x1f7775f 16 0x1370133012e022404020a0138020404]⟩,⟨2,0xc1938c9cbb7a19f46,0x110101211000,[.raw 2 0x35ddd7f 32 0x193901a0381e336e31692e502c01286e2401a020141e2019140d02d919013602]⟩,⟨2,0x38622f5c1b905a556,0x1100210101100,[.raw 2 0x17f775f 16 0x13702240202060133012f012e020408]⟩,⟨2,0x4a1b5e11cd6e7a682,0x11021010011,[.raw 2 0x3d7ddf5 12 0x13302040401370224020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10718.length) := [(0x9ce819059b6c4172,2,39),(0x8831f2545f43012810,12,33),(0x6ae1ebad05fd745f4,13,17),(0xe7198c8182f011eb0,13,18),(0x2643898cb4d6923f8,13,32),(0x1c18dc8f92a05e45f8,13,33),(0x104839bd06a59248f2,13,46),(0x2829751a0852ebee8,13,53),(0x179039ac039cab36c4,14,24),(0x52c8c0500a2f6ac7a8,14,25),(0x9a3998debfa2fab588,14,36),(0x348886fdbca3824622,14,52),(0x22f5601fc23a6ff2f4,14,55),(0xc28b1815ee7095314,14,58),(0x13dcedbb74f55e8d9c,15,15),(0x8fe09bacb53a43850,15,33),(0x30bcb38196354176b4,15,55),(0x9d05652304d5a3b0,16,32),(0x155715c0dcae5206c,17,52),(0xa8ecb9be48ca60b64,21,51),(0x1f968904b126f1a9fc,22,25),(0xd5488e90b843fc01f0,22,36),(0x1e2926d65c81c99024,22,49),(0x291e0ea77c083d828c,22,55),(0x943710f040a23d527a,22,58),(0x4208790a775ad3df0,24,24),(0x55e3a4b34db5138ea,24,38),(0x4e56c27c0c91ceb0d6,24,46),(0x197da1fa9bc3143bc8,24,55),(0x3073f5b1375996c458,25,29),(0x9e7e2808f1a907f3c,25,32),(0x7909cd2e85a7ce5f6c,25,35),(0xb5fe51d525e36e3d6a,25,46),(0x186defd382bdae12a6,25,47),(0x257e1329cbc4f48c4a,25,51),(0x110f707987615f9964,25,53),(0x56bc8a249a3e01229c,26,35),(0x220bfbf6af8fd5442c,26,52),(0x430a98e5d640c6d7ba,26,55),(0x6656327e4bb9a7e14,27,56),(0x2192e5b334189d9d8,29,36),(0x6bf021571e125bc03e,29,55),(0x6f111836a3fe05ac78,29,56),(0x2846acae93b0a16b26,29,58),(0x1470a07f0a79afdda4,30,35),(0x593f568a97afcbb25c,31,35),(0x3c0806a2f1e4dfd920,32,32),(0x28e7c58d2a6bf20e,32,39),(0x5d6832fe3b7069c6,32,41),(0xff8b2b67d7aac6f4bc,32,43),(0x2be63d6ca48b3889c,32,44),(0x53650a79a8dfec1c6e,32,46),(0x195b967361b6e858aa,32,56),(0x110c906e5f3bdae138,33,33),(0xc0944ae34878653940,33,35),(0x17bb2b855008f4ffca,33,46),(0x82477521621d100bb4,33,56),(0xefc99db180d85ce6a,34,57),(0x125899cd235f76c1,38,38),(0x4f9951408aebf4ec,38,43),(0x5eadd05eb0bb4a3b,38,51),(0x87045798554c3aa7b,38,55),(0x16f5bdd93695b6be2,39,52),(0x92aadece66ca3bfd,40,58),(0x563ba0c03813c35bc,42,55),(0x5c7523e7f2a7d9a55e,43,43),(0x9e39735fb524ac3f58,43,51),(0x33c7296d8b76f43024,44,44),(0x3c781621f6ac039ab4,44,45),(0x2105abc558bef7e091,44,58),(0x2e7021a597ad6ef3a2,46,57),(0x234c82c3cca44308ba,49,55),(0x173810d2cbd6b779d1,50,50),(0x1aacdb3113d9e6887,51,51),(0x28419d60e97ce9b8ee,53,55),(0x178c14272faa56b2d4,55,57),(0x38b58f620105c5298f,56,57),(0x158d431fba9919114a,57,57)]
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
theorem conclusion : AffineWireTree.Solves t10718 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10718

namespace W113Vega13.C00.N10720
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10720
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10720.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x242e63a3a32bc097818608,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201310224020206]⟩,⟨2,0xa89b9d100212f7b477bf8,0x12011000011,[.raw 2 0x3df5ff5 10 0x13302012e020b020206]⟩,⟨2,0x457b077da1cb0d4dc6520,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013402]⟩,⟨2,0x27a80b22d16dd6cd5ec310,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x7ef08d6e8d5225157ec80,0x1210111100,[.raw 2 0x3f7755f 21 0x53b053a05390220021b041802100f0f0138020c04]⟩,⟨2,0x4e746ced56a0415a69cf4,0x1210111000,[.raw 2 0x3f7757f 29 0x1e3b553a05371e331932323101293c240a1f0a18020f6e17012f020c04]⟩,⟨2,0xf982ba1383767a70d3548,0x1001210111000,[.raw 2 0x1f7757f 28 0x413a1931192c0128012764240a19241806170610100d019b17012f02]⟩,⟨2,0x134a625dc264014a9dcaa8,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013802]⟩,⟨2,0x18521c5dc1b9baa6facc48,0x1001010200111,[.raw 2 0x1f77fd5 30 0x136023c3a55380a37193432313c2c022846246a2022190a100e0d01e619]⟩,⟨2,0x363cfd32562b7b9cb14dc,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x54344a82de1c1f19f6cca,0x1010111102,[.raw 2 0x3f7755f 10 0x1390202040138020c04]⟩,⟨2,0x3d0a32024c725e46ec688,0x102100111100,[.raw 2 0x37df55f 10 0x13a020b020206012b02]⟩,⟨2,0x104c42eb84b5d26a36d39e,0x110101211000,[.raw 2 0x35ddd7f 30 0x3c3a55380a37193432313c2c022846246a2022190a100e0d01e619013602]⟩,⟨2,0x36e0d022e16766a820f34,0x10210101100,[.raw 2 0x3df775f 14 0x13202013b0138012e020c020b0a]⟩,⟨2,0x474d274faf8a4f0a0c7c,0x10120111100,[.raw 2 0x3ddf55f 14 0x132020404013b01380137020c08]⟩,⟨2,0xec141a50b4e110db9dce8,0x101021000011,[.raw 2 0x377dff5 14 0x13b01380137060132020c020406]⟩,⟨2,0x455aba40fb60013b7f47c,0x101021010011,[.raw 2 0x377ddf5 12 0x13b01380131060132020c04]⟩,⟨2,0x1f34a8cb6a4fa40946108c,0x1010120101100,[.raw 2 0x1ddf75f 12 0x132020c04013b0138013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10720.length) := [(0x4f61fd1e5b2df8de42a26,12,39),(0x54d4383cacc63699aacdc,13,18),(0x73fcd2c2647af460cb8ac,13,32),(0x10e561d76779f07779cb68,13,33),(0xa2186f55142f0b29f2390,13,35),(0x18466a9cd90bceaf728850,13,53),(0x37338b6d35a6546b07400,13,55),(0x87328e2f34c76dcd3a348,14,16),(0x5208b6378a2e83315fd054,14,25),(0x4c63f0bf3772ced841968,14,50),(0x1f6f72ad653922714b96e2,14,55),(0x9c09da3bc1eccc2e9fe38,15,31),(0x455fff4e3c65609304b702,15,44),(0x7977da8b9b32806eec6a8,15,52),(0x750c2f07e4470d842de04,15,55),(0x2cd0984aa585d3727e90,16,16),(0x79af9d91b3c2b7cf22c80,16,54),(0xc4cd0a905d45c336bf9e0,18,35),(0x4e2552aa894d80a1608a6,18,55),(0x6c411b0ea694fa36a592c,20,36),(0x29c8e20dbbfdec0ec0fd50,21,59),(0x110b8be684c8424468c5470,22,36),(0x24dcebe892e8fa34a4c3da,22,59),(0x5ccb8579835f24ae80364,23,32),(0x4686ef58c9fa48e8c8ba8,23,35),(0x9dcd8dc9e6c072e6d8d92,23,58),(0xff54061b3668302e6eeb0,24,24),(0x1e3239edb9ccde8dafa93c,24,46),(0x5eabb3efe5498092361bc8,24,50),(0x5c8e51057bce8acfdeadc,25,29),(0x31872ca67b8a01dd854cc8,25,33),(0x6a52e403ae4301bc6b1968,25,35),(0x6cca463facbe92410f5ad6,25,46),(0x52bb18c18223ebe4e3432,25,52),(0x329cdaea7ecf4d3097f3aa,25,53),(0x67c696e79f489d1069e50a,25,58),(0x17cac05085dc54c44cba20,26,26),(0x6aec320c811566c780d694,26,35),(0x844ff93b6cb72a1cc25d4e,26,55),(0x4453d39ca82252158681d6,27,55),(0x11dc098eed06874d1d664c,27,56),(0x271bfa579d4aa3d5ffbf54,29,36),(0xfd4ff7bf5ad0f5f0c5186,29,56),(0x9b1ed58a53093c72fa8f8c,31,35),(0x1449857bcc6ed7a95e361e,31,44),(0x5156e2f47aff253250d4c,32,38),(0x2f7656045dfa3b141f48,32,40),(0x13054f40595cfb4a5e54b8,32,43),(0x20fee3d0880ce4c3c53560,33,33),(0x2ddcbb9fb5d873b0012e7c,33,56),(0x979eb2d08fbf0fb54d60c,35,39),(0x12061ac2810bb481b6c8b4,36,42),(0x30e6f72718bc24448c4e,38,43),(0x74aaa0faac46229a5289,38,46),(0xc0c72d6772b9cf4e3be9,38,52),(0x5d5f39016add35feef97b,38,55),(0x7ac78e3b5c45a4483a4e1,38,58),(0x220a415da64f6f59192ec,39,52),(0x361e8f843cab328828f6c,39,59),(0x110d08e6b0566d351bfc4,40,44),(0xe6d90f50f14361907a59,40,51),(0x26bfa2c71a742fab1038e,40,55),(0x15aadff8f6e861d3d4834,40,56),(0x5efe3e13aa60a97cf7eea,41,55),(0x4cea03c4b0b5626fa2896,41,58),(0x1b6346c48b30d855c5586,41,59),(0x289978acf47205981bb2e,42,58),(0x4f01231463d61f8b03086,42,59),(0x9987be69f8010059fdf083,43,43),(0x1791b2da63b3076a68c1a8,44,45),(0x22a1e92c0c651101b1bb6c,46,59),(0xe521d246b02ab9ec6c2e0,49,55),(0x1db6aa919a6b10d3176151,50,50),(0xd041c4cd7c28286961ce4f,51,51)]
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
theorem conclusion : AffineWireTree.Solves t10720 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10720

namespace W113Vega13.C00.N10722
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10722
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10722.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1a589a90a5bb67cb1bf756,0x21011000011,[.raw 2 0x3f75ff5 10 0x13302013b0204020206]⟩,⟨2,0xb3efabef10bf75bccfc0a,0x110101201000,[.raw 2 0x35ddf7f 31 0x143c1e3b0a3a1e381937233414320a231220021f0e19061250190136020404]⟩,⟨2,0x3391d6f610ae06a178708,0x110101211000,[.raw 2 0x35ddd7f 17 0x53b053a0420021f0219020d0a0d013602]⟩,⟨2,0x2c5366672e41204bcd6940,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x36aa169ebda0400751ffc,0x110101011002,[.raw 2 0x35ddd7f 19 0x33c013b01350231012e04240221040f013602]⟩,⟨2,0x63071cb3e37f7ec49f622,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201310224020206]⟩,⟨2,0x1147aba4a8be0ff882ed4,0x1120100111100,[.raw 2 0x17df55f 10 0x13b0204020206013302]⟩,⟨2,0x3cf0927e39815193479ac,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x2154a55012d2cec356306,0x1001010200111,[.raw 2 0x1f77fd5 17 0x13602053b053a0420021f0219020d0a0d]⟩,⟨2,0x836ee540a0bea7ebccc0,0x1001010100112,[.raw 2 0x1f777d7 19 0x13602033c013b01350231012e04240221040f]⟩,⟨2,0xe3e27224f3d51db6d4962,0x1001210111000,[.raw 2 0x1f7757f 28 0x413a1931192c0128012764240a19241806170610100d019b17012f02]⟩,⟨2,0x991969a33ee0beb592a50,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013802]⟩,⟨2,0xebe62aa3803837e201666,0x10110201100,[.raw 2 0x3dd7f5f 8 0x132020135020104]⟩,⟨2,0x47fd3c75c94e945638e86,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013402]⟩,⟨2,0x56fb69049d06451355d2c,0x1021010100001,[.raw 2 0x1f777fd 12 0x13c0222020c060134020404]⟩,⟨2,0x937d2ab920b4510ee8182,0x1021010110001,[.raw 2 0x1f775fd 12 0x13c0222020c020408013402]⟩,⟨2,0x7d404a9f160d95e76d376,0x110102001110,[.raw 2 0x35dff57 19 0x134020a3c05350a24021a04190211020f0f0f]⟩,⟨2,0x14121406eab48e9b97efe,0x1100120111100,[.raw 2 0x17df55f 10 0x1310224020206013302]⟩,⟨2,0x4e067a9403f485464c5ac,0x1112011000011,[.raw 2 0x15f5ff5 38 0x6d23803a93703a92c082a11281927501f01aa195016501203fe0e04c40d18ce19013a020204]⟩,⟨2,0x3fce9fc85293b6e77835c,0x11201010011,[.raw 2 0x3d7ddf5 16 0x133012f012e02040801370224020206]⟩,⟨2,0x11d996faa8a78fc371ef6,0x11201000011,[.raw 2 0x3d7dff5 14 0x133012f012e0601310224020206]⟩,⟨2,0x17581ac9405991c1e4f34,0x1100210111100,[.raw 2 0x17f755f 14 0x13102240202060133012f012e06]⟩,⟨2,0x3f18aba370d7dd0573522,0x1100210101100,[.raw 2 0x17f775f 16 0x13702240202060133012f012e020408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10722.length) := [(0x71f2da78830e0e2025a18,2,41),(0x1eaca1b253565d598b7ca,4,42),(0x2a9b6ab918a2b3d864c43c,12,15),(0x3a312c25d5cd07f85ab58,12,40),(0x23ff2a54c0039ada424a4,13,14),(0xecb3e258d12a0225c6ff0,13,18),(0x79cc1403ed82a40bee5b4,13,22),(0xa6719e046b46e55c35aec,13,26),(0xa2e3a6195389efd0a5d58,13,31),(0xe5c1b56266412735da6,13,40),(0xec7bc603215e48b08096c,13,57),(0x270595ab44448bbe15fee4,14,25),(0x5f1988c8dcb09e5a56c50,14,30),(0xb64f727de6f8746f22adc,14,31),(0x76b8def5658b98d07c9d8,15,15),(0x1045adacc1d36ac059814,15,24),(0x28942d402a8be5fbcdfc64,15,44),(0xc69c0089fbbf6e3115d68,15,55),(0x46c3eb993e9704f35d69a4,15,59),(0x4e8d34745ab451afe62334,16,35),(0x3ad74147c7590a4ee0da94,16,52),(0x10f5bd1f686986e8329708,17,53),(0x2c52dab7c5dace500e9720,20,60),(0x3964d5970c9ff1938b761c,22,36),(0x96f4781665827733693dc,22,55),(0x176b194bf3dc875f67c886,22,60),(0xd371ddd73e1a79c4c468a,23,59),(0x1270dc67563db20e2e556c,24,24),(0x2c41abde3625d52300a58,24,38),(0x5a2103889837eca4294a6,24,53),(0x25a74f7eaf491ab1d3f6a8,24,55),(0x2b595bdd824a3f9aa66228,25,29),(0xb5392670d1481653459e8,25,32),(0x1c4583ca3d5a6f2ce06568,25,34),(0x8d05b626212e3325acdc78,25,35),(0x7b1e45c03ffbbe00cf42a4,25,46),(0x5281379fdd66c14af3494,25,53),(0x1133368fa3a1b07a944b78,25,54),(0x351a2fe1279fde22b4b34c,25,59),(0xa292c245baa0688c7ee7c,26,26),(0x1f3720a9df76cd533517d0,26,35),(0x1b2d1f07b97830f079344,26,55),(0x11a5a7543a8f941812827e,27,55),(0x132fb1ff9ff24019465232,27,58),(0xe162cb309532bb4cf4122,27,60),(0x6cedfaa0f0aa72ac5e0a8,29,29),(0x8c7d544bb2fdc2130465c,29,52),(0x4303824554130536e489ae,29,55),(0x3c8dc5e9a2efa58faa9876,29,56),(0x1cbfa7eda5a0282fc1f6c4,29,60),(0x8e338f0cb2983f58a17b98,31,35),(0x19a5842efd014d9f58ee06,31,59),(0x8bdddc844a084d63db754,32,32),(0x220a15ef0e5cbf328cbae,32,38),(0x2bb1df4ca4371328613b20,32,46),(0x259982bfe5a82b33b31b90,33,33),(0x3f229dad0c6af36102d69a,33,56),(0x324b24f0fc6f7921752206,33,59),(0x1c636a107a55c5fb579ae6,33,60),(0x2d1c7b4cdcf145b4ff3dc,36,38),(0x75708ef73d14b73a85de,38,60),(0x43f391de1b5fc425a1d4,39,52),(0x21a4c25d712c29f7c3079,39,60),(0x12da87b112df550fc7070,40,55),(0x2a29e9c73e86b17c01bf6,40,60),(0x19eac89ef17913d36de8,41,60),(0x566f9b22b7f127e9a5db4,44,44),(0x217381d0187f62c6d911a4,44,55),(0x27db70febb13867f408845,55,55)]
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
theorem conclusion : AffineWireTree.Solves t10722 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10722

namespace W113Vega13.C00.N10724
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10724
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10724.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x75088ff24a48b251bcc1ad6,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201310224020206]⟩,⟨2,0x1950487d13cc77e8b3fa277e,0x21011000011,[.raw 2 0x3f75ff5 10 0x13302013b0204020206]⟩,⟨2,0x2a421da79f9aabc6ab4ce9e,0x1100120111100,[.raw 2 0x17df55f 10 0x1310224020206013302]⟩,⟨2,0x28b88d0002a11554d7bd58a0,0x1001010110021,[.raw 2 0x1f775fd 8 0x13d022204013402]⟩,⟨2,0x1a9608f2b99f189f8b597b38,0x110101000012,[.raw 2 0x35ddff7 8 0x13802012d020204]⟩,⟨2,0x41abfd759cbfde84dfb57930,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x1b55a246f625066a7c89ea60,0x1001210111000,[.raw 2 0x1f7757f 26 0x553d053b553a0537053303280a2422181e10020f01aa15012f02]⟩,⟨2,0x28e5fa2edcc7226bdbc84f5c,0x1001010200111,[.raw 2 0x1f77fd5 17 0x13602053b053a0420021f0219020d0a0d]⟩,⟨2,0x162a0d078149fda48fecfcba,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x4a31d0ade5ab8905e5babbc,0x110101001120,[.raw 2 0x35ddf5f 8 0x13402013d022204]⟩,⟨2,0x419a42e50c29357ab8cc8c0,0x1001012110001,[.raw 2 0x1f775fd 10 0x13d0135013206013402]⟩,⟨2,0x6d60feb38de3568872bebfc,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013402]⟩,⟨2,0x1fb8e0177bdf98f5e90ef54e,0x110101211000,[.raw 2 0x35ddd7f 17 0x53b053a0420021f0219020d0a0d013602]⟩,⟨2,0xa365271692728c5c5efae64,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x1655e39b17c95162b82e1e26,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0xdb473a4fda92e598e769c8c,0x1110100211100,[.raw 2 0x15dfd5f 20 0x13b0204020206023d013a01370132022f02230c]⟩,⟨2,0x321e1a52f281f6305d6968a,0x2100111100,[.raw 2 0x3fdf55f 38 0x13a02020406d23803a93703a92c082911281927501f01aa195016501204ce0e03f40d18ce19]⟩,⟨2,0xd5870f73ec21688013d2fc0,0x1011200011,[.raw 2 0x3f75ff5 20 0x23d013a01370132022f02230c013b0204020206]⟩,⟨2,0x44041cecf60f673d6b9c98e,0x10210101100,[.raw 2 0x3df775f 27 0x132020a3d053c0a3805370535052f052e0221021d0418020e0f17]⟩,⟨2,0xdc76389d66960a5173a3332,0x1101021000011,[.raw 2 0x177dff5 12 0x13d0137012f060132020404]⟩,⟨2,0x16606a195502f9d1b4ff3aa8,0x1001012010011,[.raw 2 0x1f77df5 10 0x13d0201350134013206]⟩,⟨2,0x13df3ce93447065cd2c9db22,0x10120111100,[.raw 2 0x3ddf55f 12 0x132020404013d0137012f06]⟩,⟨2,0x85cd79bff44dae1eac28882,0x110102101100,[.raw 2 0x35df75f 10 0x1350134013206013d02]⟩,⟨2,0x7fda5b601cb012ce447c2e2,0x112100101100,[.raw 2 0x35df75f 19 0xf3a05370a2f02200216020f040e0a0f013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10724.length) := [(0x10c3d86dff9e7261d09d768e,2,42),(0x205fb24f677896861a5fc268,13,14),(0x4a7c718347147675fe988c0,13,40),(0x4f406782173af1364b25d12,13,43),(0x774c6d6fa79c648c91057f46,13,53),(0x1ed20eff04ca7f88f52a9bb4,14,16),(0x4f49ac5c5cd4f0918a3ff4,14,30),(0x299955f84a560e09185038a0,14,31),(0x28aa72a061df0b4130c9650,14,38),(0x1146368db42dd1e5cf549b2,14,39),(0x29cb1434aeac51d078a01f8,15,22),(0xef5f0d794914a6e5ee9a9d0,15,24),(0x25af57824b858cc5b7bdff22,15,44),(0x2783b453e7705d57fe58b51a,15,45),(0x682f4827bce3783ec87854c0,15,59),(0xb52a04ffaf68f3a464e024c,16,54),(0x342538d00492c5f394b56408,17,32),(0x4622aa991fa347dbc26c04c6,17,61),(0x295c66c88cfdfbd3475f04,18,49),(0x5b39bd57d035b9f9ac29878,18,61),(0xd9e47ed963e466e100db4fa,19,61),(0xc24bdcd0c5694772079657c,20,50),(0x6dc87687b60c1c88b7f62752,21,61),(0x2a77224f184a425122286844,22,36),(0x590897eec59def37d336b73a,22,61),(0x28cd7165cee05db50b847228,24,24),(0x5f98a08207cbfde16110fe4,24,38),(0x573663d79a80a11c83a3c5f8,25,46),(0x24ef7c0e67b98b5fc1e836b0,25,53),(0x41f9c2a75cf2eef590c6be60,25,54),(0x183c411cf3efc0918287d920,26,26),(0x6c473a144ed73d6ba5375aca,26,55),(0x42b4d0e661fc689ad5d40892,26,59),(0x104bdb71bdfd489d475a8872,27,50),(0x59cb19de72d23fa428d0b5b0,27,56),(0xa97413eba4166c5dc298328,29,32),(0x34b6c09cf9393691592f50fc,29,56),(0x5a64ada30a4772a8f84390de,29,61),(0xcd35ab1f2ec7363c1d3b6de,30,47),(0x5bd65f78f76471ca60d7142,31,44),(0x1db13f395cfb5b5347c39926,31,55),(0x3342192001d9c24a0c1922b8,31,59),(0x60bc537e2dbe680ef58751a,32,38),(0x323261bfb5f4b8822b9d125a,32,46),(0x25b68d8c41789e9090b9f3c4,33,33),(0x9585e27e5bcd3564c898c68e,33,59),(0x3a3e153c223189355c07a2a,35,39),(0x3e1efe228bea3e269587c56,35,42),(0xfbb12e0f83013e46fea1b1,38,50),(0x4f370ee8cf90ec9a520d077,38,56),(0xce12e0b6bc2b2bfe32791eb,38,58),(0x11d755e80b7d4cf20ab5e877,38,59),(0x8dbbfb8573af6f1f6c8a636,39,51),(0xc91139bd8e5c7c2b31f7cc,39,52),(0x5e052585554bd02b57241ba,39,55),(0x44cd65a46359f972258899,40,44),(0x3f1a29926000834812a8923,40,51),(0x1a6f60b5e0b04206cfb5d7b,40,57),(0x55ceadc668a27c21e87ea89,40,58),(0x8883a5988ae3e0695f929de,41,55),(0x564ccadd1c71654ae488df7,41,58),(0x556159120df5e1f2c1d06e5,42,50),(0xa6f56b4350a75f06891c039,42,58),(0x3e5c8ae204f3fc4669653e55,44,44),(0x35233699203c08a7fc12576f,50,50),(0x1f72447b8a6401f0175267e8,53,60),(0x1b8abbeda9091944f9ffadbc,55,55),(0x37f555b81f432e3fd48a19c7,57,57)]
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
theorem conclusion : AffineWireTree.Solves t10724 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10724

namespace W113Vega13.C00.N10725
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10725
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10725.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x13b9c2963dec5a0,0x120100111100,[.raw 2 0x37df55f 8 0x13d020404012b02]⟩,⟨2,0xd722eb3a811460,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013d020404]⟩,⟨2,0x1a323878c51d95c,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x1172a8fa955278c,0x1001210111000,[.raw 2 0x1f7757f 28 0x413a1931192c0128012764240a19241806170610100d019b17012f02]⟩,⟨2,0x48d6bb032c7114,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x7ebb9bea2ed888,0x1001010200111,[.raw 2 0x1f77fd5 17 0x13602053b053a0420021f0219020d0a0d]⟩,⟨2,0x327f2b6ba75880,0x110101002110,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x3052e15aa7dd2c,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013402]⟩,⟨2,0x59402a3d1a58e4,0x2100111100,[.raw 2 0x3fdf55f 38 0x13a02020406d23803a93703a92c082911281927501f01aa195016501204ce0e03f40d18ce19]⟩,⟨2,0x4a280d0298d5ee,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013d02]⟩,⟨2,0x487df56bc2028c,0x110101211000,[.raw 2 0x35ddd7f 17 0x53b053a0420021f0219020d0a0d013602]⟩,⟨2,0x615701b8a70c0,0x1112011000011,[.raw 2 0x15f5ff5 38 0x6d23803a93703a92c082911281927501f01aa195016501204ce0e03f40d18ce19013a020204]⟩,⟨2,0x8ccd3c08fc8968,0x110100201100,[.raw 2 0x35dff5f 22 0x13d02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10725.length) := [(0x71fc176ce749c8,6,17),(0x19c83eeaeb3e98,13,13),(0x506532fc6a3270,13,14),(0x1eb5c26a8e8760,13,18),(0x68b53c41eb5770,13,29),(0x3e85bafbff2c04,13,33),(0xc8baf9d56d50e4,13,44),(0x318570b2ec96dd6,13,46),(0x1022ec3b6749e14,13,53),(0x28fbca766f6a08e,13,55),(0x18049666573b932,13,56),(0xb2028f0b8a97c,14,14),(0xb55d990014e4c,14,24),(0x16ea420f083e134,14,44),(0x65f2db8fb8a5a6,14,51),(0x1570ef88cd9984c,14,52),(0x4be6d1a68c4484,14,55),(0x3c193d336a9338,15,15),(0x924601c338a0c8,15,33),(0x75585e8311fbca,15,44),(0x299412c45f2551e,15,55),(0x5f431bb38b800c,16,32),(0x51cdd3dd5fe968,16,52),(0x122e2747d56aa80,17,25),(0x6ca597f2105f44,17,51),(0x42aea7c6f1e380,22,25),(0x335753def1518e8,22,36),(0xd37b65ab6b4792,22,55),(0x51dc76b846c61c,24,38),(0x1e23512d441037a,24,46),(0x7bfd7b9bc42b52,24,53),(0x1d3cd587d7d74f4,24,55),(0x2231aec6f9cd074,24,59),(0x4cfa9d6f14e9f8,25,26),(0x113eb1252d47a84,25,33),(0x65c6fefcda3c48,25,46),(0x12ba04bff4a4ce2,25,52),(0x41d83a00f46150,25,53),(0xaf258fc186bf16,25,54),(0x22ae0da924e198c,25,58),(0x35f866384cc3a0,26,26),(0x216151477dcf358,26,35),(0x24a4f34c4ccce5c,26,36),(0xae373a5abad0ae,26,50),(0x126552e8f8a7598,28,36),(0x12e539aaadd9f78,29,32),(0xfddf63df5f5cc8,29,36),(0x1c8896d9456d9c,29,55),(0x8b10c87bc49304,29,57),(0xa7ea61b3e8103c,30,52),(0xef847ddc395778,31,35),(0x1a0f1d377befd6c,32,32),(0x1bf7fedd8dc90c,32,33),(0x2a943006551410,32,56),(0x35f385aa7c4e86,32,58),(0x12dedc8527bd6f8,32,59),(0x7c37c32910c9f8,32,61),(0x173b2dadf2ccaa0,33,33),(0x3d0eb433f0f00e,33,53),(0x17a12974003d198,33,55),(0x2acc5eaf61c40a2,33,59),(0x3975c74aacac22,33,60),(0x1248c03c2a7269,38,51),(0x1eccf462f48661,38,55),(0x5da329cb7ede8,39,51),(0x2ad6742208857,40,55),(0x182a320264f21e,40,57),(0x6aca13fbe991f,42,51),(0x74bae0113e208,42,57),(0x3dd46d71413acf5,43,43),(0x848347abd2b91e,43,44),(0x1550d733380722b,43,55),(0xd53e06c3238c27,44,45),(0x1220e2a0bfb01ab,44,55),(0x6d63787ce89de,45,45),(0x135a3f8894a2eda,50,50),(0x2605fcac2140b0,57,59)]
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
theorem conclusion : AffineWireTree.Solves t10725 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10725

namespace W113Vega13.C00.N10727
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10727
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10727.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3142857af8558216f6c,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013802]⟩,⟨2,0x30af31bddfb7851cd1c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x665698db92db24cabbc,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201310224020206]⟩,⟨2,0x5d0b72accbb3ceaa05a,0x12011000011,[.raw 2 0x3df5ff5 23 0x1330205390a370535052e0a220421021d041814020f13]⟩,⟨2,0x38b920eac33c2706250,0x1001010200111,[.raw 2 0x1f77fd5 31 0x1360201873837336e31502e372c01283c240a2178200a1e20190a0f028e19]⟩,⟨2,0x4fe500d9d6e8969bbe4,0x1001210111000,[.raw 2 0x1f7757f 24 0x37333731692e01293c24141f0a1920180a0f01a013012f02]⟩,⟨2,0x7536406a7d1edc848e,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0xa4daff919650e8cd23e,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x5088678f67666d101e,0x110101000012,[.raw 2 0x35ddff7 8 0x13802012d020204]⟩,⟨2,0x2c8449f397a596af32c,0x110101002110,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0xa0029fc65a462b986e,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013402]⟩,⟨2,0x749efa872a2ab54718,0x1100120111100,[.raw 2 0x17df55f 10 0x1310224020206013302]⟩,⟨2,0x464edd872cec1dc8a0,0x110101211000,[.raw 2 0x35ddd7f 31 0x1873837336e31502e372c01283c240a2178200a1e20190a0f028e19013602]⟩,⟨2,0x74f7f17be0ae0b30ac,0x112011000111,[.raw 2 0x35f5fd5 23 0x53a0a370a330a230221021d041b020e1e021913012e02]⟩,⟨2,0xda30010adea50c1192,0x10110201100,[.raw 2 0x3dd7f5f 23 0x132020539053705350a230221021d021a021902130f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10727.length) := [(0x2b391c05c6c0b90ff5c,12,22),(0x741e9b5f0dda116e80,13,17),(0x16ce1cca2a62eaebb74,13,33),(0x1dc9280e8520cf8dd14,13,46),(0x5d576dd0d97a2cdde40,14,15),(0x1fac4f6498f19194548,14,24),(0xc9b1aeef48cbfeb6ed8,14,25),(0x3a50bff1b6982fb5f8,14,36),(0x1a270363f63ce219308,14,50),(0x2946e4485809ecb4464,15,15),(0x341225958bfe9e99cc0,15,32),(0x24935bb7e914f695a48,15,33),(0xdfa963788d07e944,15,40),(0x4a1dbc338bc2c5065c,15,44),(0xc4de3a7f58343d6baae,15,45),(0x45b2868b82b3a690eca,15,55),(0x130a4ff12548be3d38,18,58),(0x2de542642f128bfb460,19,53),(0x86b0e8d2555a8b2c65e,20,58),(0xd86c476712cd8756f44,21,51),(0x2a7c88d272264a2f654,21,57),(0x38dbb8aa7bb8a2c155c,22,25),(0x2a5970ef105264fe8198,22,36),(0x206b13c0e20502cc7e2,22,45),(0xcb4abeab66b8ba0ac30,22,58),(0x7d2138e71fec2e5ac3c,23,35),(0x39defad662b291fc284,23,53),(0x9de5ce28ab1c628eb40,24,24),(0x32261d2fd32bb915bb4,24,29),(0x12688eb328aff975c40,24,55),(0x872ceb02a950f50ad20,25,29),(0x6f54fe226065055b4ec,25,32),(0x2742a56884abf9cb9c4,25,33),(0x845edaab0c58a1964dc,25,35),(0xab65dd61d6b092440c4,25,44),(0x1bac42b09eb543cf755e,25,46),(0x156d1767196ed368176,25,51),(0x11e99d5afe06f89df44,25,52),(0x35e76439b88467124c,26,26),(0x284136dcb22d43db94b8,26,35),(0x7dc191776ee5d56de80,26,53),(0x1d7238643b307838e95a,26,55),(0xfe4d311b5156ad31e1e,26,57),(0xc48068f21cc8ae6d7a2,27,55),(0x174ee29b770cf98a4b0,27,56),(0x7625e57ce7db5a7c29c,28,36),(0x1aac63324e2d1e8fe30,28,58),(0x583c8fecd0564509358,29,36),(0x5c982efda4f4e796648,29,53),(0x6530b83ba13554ddda6,29,55),(0xda9900cc72e12f95afa,29,56),(0x747a6f63eaffed40be2,29,58),(0x328ea3989438243a3ca,30,57),(0x9701bd66bfe6296b6c0,31,35),(0x7f69e541f3dfdefa5d8,31,44),(0x2e6f789a8b16d5dae26,31,53),(0x62e159908545c9263f8,32,32),(0x1de061b1f1e1d52f7c8a,32,43),(0x601f0ff0341165e5844,33,33),(0x1787e4c45d082fae74b4,33,35),(0x3e0434ec03d525ed236,33,56),(0xd93ad8bc613c1125ab4,33,57),(0x1c36c2d140526d1773c,35,39),(0x32d749d517f43d75cfc,38,46),(0xaf211604a934866564,38,50),(0x6a891a227214bb97b9,38,51),(0x25cc4ea4dace2a44226,38,55),(0x79f0600599297ad14c,38,57),(0x106a76ece5f3ea7bb92,39,57),(0x22ea85336d1aa4843f,40,55),(0x756d40cd1e0788ee52,41,55),(0xa20980562367574ef6,42,55),(0x819b571f797082d8b8,42,58),(0x1577dda4de90e9ed711f,43,43),(0x1269f5e2cf500a63bb85,44,44),(0x15324addeaf399e7077e,44,45),(0x82b7bd03066a70fa2f4,50,50)]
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
theorem conclusion : AffineWireTree.Solves t10727 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10727

namespace W113Vega13.C00.N10729
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10729
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10729.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x24b25def58a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x1525294e6e2,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x38428ec608,0x1001010200111,[.raw 2 0x1f77fd5 30 0x13602233b6e3823324631232e232c01290c214620021d1019020f01af19]⟩,⟨2,0xe135c44b4e,0x1001210101100,[.raw 2 0x1f7775f 30 0x53b4b3a14371e361e32012a1c1f381806150a110c0e01c3170138020404]⟩,⟨2,0x1e5d6f106a4,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201310224020206]⟩,⟨2,0xb76fbc1314,0x12011000011,[.raw 2 0x3df5ff5 23 0x1330205390a370535052e0a220421021d041814020f13]⟩,⟨2,0x19be8082a,0x10110201100,[.raw 2 0x3dd7f5f 23 0x132020539053705350a230221021d021a021902130f13]⟩,⟨2,0x26780ed9e8,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x351561998c,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0x1aefbdc17ac,0x110101211000,[.raw 2 0x35ddd7f 30 0x233b6e3823324631232e232c01290c214620021d1019020f01af19013602]⟩,⟨2,0x6f1e6f0ce6,0x110101201000,[.raw 2 0x35ddf7f 21 0xa3b053a19380a37053208200216190f0136020404]⟩,⟨2,0x1457dc1388,0x1100120101100,[.raw 2 0x17df75f 12 0x13702240202060133020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10729.length) := [(0xba9d9987a2c,2,25),(0xaad96795574,2,57),(0x1323370e660,4,17),(0x2080609a500,4,19),(0x364906ccba2,7,58),(0x1da2ac3350,13,26),(0x1df879066b0,13,32),(0x15961a03bfc,13,33),(0xe223ac672c,13,44),(0x273106191fa,13,58),(0x3d7c2930d44,13,59),(0xafa232f254,14,15),(0x1dc2976d340,14,24),(0x88ae6f890,14,25),(0x2457c092270,14,35),(0x38ae37048da,14,43),(0x19b53a45b74,14,44),(0x13367fb6512,14,50),(0x284ebcd7c02,14,55),(0xa9dda256f2,14,59),(0xc950a6e570,15,15),(0x346972e8448,15,33),(0xc917e9d1e,15,44),(0x1d5f7e9de18,15,50),(0x741012bb904,15,55),(0x4acef1836de,15,59),(0x146af2344cf4,22,36),(0x7207f6576a,22,55),(0x2f30e96eda4,24,24),(0xe3cd948a0,24,25),(0x46a5318088,24,32),(0x194c5f86be0,24,36),(0x1fcc4ce1ec8,24,55),(0xe189ff4018,24,59),(0x3389d736984,25,29),(0xbbf0c0162c,25,35),(0x6ccae32b64,25,53),(0x6ccae32b64,25,57),(0x1bacbaaec68,25,58),(0x97da9592e4,26,26),(0x7f9bd8bd468,26,35),(0x22fdc6b3100,26,36),(0x3b78f19bf0a,26,55),(0x273123e8e60,27,55),(0x5c48b2c5948,29,36),(0x1004eb5e934,29,49),(0x5c6a066b7de,29,55),(0x1cfe27927b0,29,56),(0x55cf9459434,31,35),(0x1a1b3186ea,31,44),(0x24120f09700,32,32),(0x536477b24ce,32,51),(0x2661e7c28d4,32,53),(0xa2f10e048d8,32,56),(0x2661e7c28d4,32,57),(0x31887259d40,32,58),(0x28905b1c160,32,59),(0x1420cab6bc8,33,33),(0x1b0b9a61dd0,33,44),(0x5b6837f074e,33,56),(0xf3d27b718c6,35,44),(0xdedb62c84ac,35,59),(0x6da9c2fbe0d,43,51),(0x434d1abd420,43,59),(0xea75d55ace,44,59),(0x3f19ffd01fd,49,58),(0x1fe5d960f89,50,50),(0x24b75e4559e,51,51),(0x129571df601,54,55),(0x90f6c5dc670,58,59)]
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
theorem conclusion : AffineWireTree.Solves t10729 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10729

namespace W113Vega13.C00.N10730
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10730
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10730.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xa6c002604676b492,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b020a3b05330531052e0620021a020f0f0f]⟩,⟨2,0x14e203dd1afd9142,0x110201000111,[.raw 2 0x35fdfd5 26 0x12f021e333731372e192c01286e240a1e0a1d0a192a1801a015]⟩,⟨2,0x304d738623edc08fe,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x707753a169eb8994,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x1e2ff296f7d6931c0,0x1001010200011,[.raw 2 0x1f77ff5 35 0x33b013a023701360132012c0219050f012a012901280127012614214620141a01af11]⟩,⟨2,0xce57bb5500cc0d30,0x1001010110021,[.raw 2 0x1f775fd 19 0xa3b05330531052e021a0619020f0f0f013402]⟩,⟨2,0xc2d2f67c0fbb586,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x5adb3b7ed55b31da,0x1001010100021,[.raw 2 0x1f777fd 21 0x33b013a023701360132012c0219050f0134020404]⟩,⟨2,0x513b7db00ee172ce,0x1001011210011,[.raw 2 0x1f75df5 33 0x12a01290128012701261421141a461901af110f3b053a0a37053208200216190d]⟩,⟨2,0x18d404d73a6ab5a0,0x110101011120,[.raw 2 0x35ddd5f 21 0x134020404033b013a023701360132012c0219050f]⟩,⟨2,0xefdf529001c67fce,0x110101211100,[.raw 2 0x35ddd5f 35 0x12a012901280127012614214620141a01af11033b013a023701360132012c0219050f]⟩,⟨2,0x772aa5e24a7cba86,0x110100201100,[.raw 2 0x35dff5f 33 0xf3b053a0a37053208200216190d012a01290128012701261421141a461901af11]⟩,⟨2,0x177f5a0bc65478ee4,0x1001210111000,[.raw 2 0x1f7757f 26 0x1e333731372e192c01286e240a1e0a1d0a192a1801a015012f02]⟩,⟨2,0x18f5e0e31ed5ea8b4,0x120100111100,[.raw 2 0x37df55f 19 0xa3b05330531052e0620021a020f0f0f012b02]⟩,⟨2,0x768e4afd6d1924b2,0x1021011010011,[.raw 2 0x1f75df5 19 0x12b0204040f3b053a0a37053208200216190d]⟩,⟨2,0x3b4cd5c0df611d2e,0x112010000011,[.raw 2 0x35f7ff5 25 0x13b0133013106053a052b022102200219021802110a020a11]⟩,⟨2,0x689971f9be69818e,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x14d32dda4c337a70,0x120100101100,[.raw 2 0x37df75f 19 0xf3b053a0a37053208200216190d012b020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10730.length) := [(0xfedc3ddb61fa2bd8,6,17),(0x13946aa83dc70621a,6,58),(0x12d443f67f7b97510,13,13),(0xba58f14eff85c958,13,17),(0x1a444d13755f51ef8,13,18),(0x4e5ff327959e330c,13,29),(0x70b3d10062eaa0d0,13,33),(0x107510a5d725daa6,13,40),(0x1a0b3e73c84b66ed2,13,44),(0xf3f37c6c35fdd0f8,13,58),(0x889207f61ecef2ac,14,14),(0xc96b36d54d814b2c,14,22),(0x8926d50b1421594,14,27),(0x1ee4f1f0bfebd7e0,14,39),(0x3f9c9229ae95e08,14,40),(0x1f75573b7dc5c1ce,14,44),(0x18c1b69b4359f781e,14,58),(0x6655aa1d99802240,15,15),(0x84c522a9009eadd4,15,24),(0x73fcb62c7abe4a06,15,45),(0x57736a842f98aace,15,49),(0x23ee5e68b3a1fed7a,15,55),(0x10bdb54b8c770ce2c,18,33),(0x189ea76ae600cb44e,20,55),(0xa86d93046c3f628,21,24),(0xddb3aea3236300e,21,55),(0x444b935c5ddf49c84,22,36),(0x714a459ef4426df2,22,55),(0x7f195bc740ac5ad4,24,25),(0x88ff44eb565fa178,24,38),(0xc17638033b18c86,24,40),(0x2072c2da4c5f09278,24,53),(0x170e4b28636bb85c6,24,57),(0x69c0fff5e423f107c,24,58),(0x9daaa6138e9715e0,25,25),(0x11989b1d7092eae24,25,26),(0x10777bb0d5acbb054,25,29),(0x58dcb302c1e6f65ac,25,58),(0x75e53a9c9249f628,26,36),(0x1c49032a39b8bc5c8,26,45),(0x45e915c8964652a0,26,55),(0x1ffac5293ff80ab40,28,36),(0x8ee2f4ea7c144d44,29,32),(0x2a62dc22b6e13009c,31,44),(0x9451e1763d95459a,31,58),(0x178fb1a2dcb192bce,31,59),(0x21b1339ea8f08724c,32,32),(0x3932443df595b596,32,38),(0xd768a193ec08a12,32,40),(0x172cc3b1e1c7df6a8,32,56),(0x1bb166f3f8c31ee36,32,58),(0x4204fae3e2f20154,33,33),(0x111619421719809a,33,40),(0x2ab74dafe3c38af8a,33,55),(0x11f1909eb1aa66100,33,56),(0x3d4d01515b9594872,33,57),(0x4a5d5fe47ee61fee,36,39),(0x65006163e37d72f2,38,51),(0x476beef474431380,38,55),(0x5dd5f9885f31b59,39,55),(0x14d761b0646b39b7,41,55),(0x46d21df8300781db,42,51),(0x7e1307447ff130e,42,55),(0x34970b729d201b565,43,52),(0x3a3db366336581fc2,44,44),(0x121f7c76f32dbb90f,44,57),(0x172ccb3a799f52e01,50,50)]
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
theorem conclusion : AffineWireTree.Solves t10730 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10730

namespace W113Vega13.C00.N10732
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10732
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10732.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x643012d07317afa,0x1001210111000,[.raw 2 0x1f7757f 26 0x1e333731372e192c01286e240a1e0a1d0a192a1801a015012f02]⟩,⟨2,0x1ed412be9e2fcdae,0x1001010111200,[.raw 2 0x1f7757f 6 0x13802012f02]⟩,⟨2,0x19ef9ea52380562,0x1100120111100,[.raw 2 0x17df55f 10 0x1380224020b06013302]⟩,⟨2,0x12a785e16e76ac2c,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x70db03c29ac68fe,0x110101000211,[.raw 2 0x35ddff5 6 0x12f02013802]⟩,⟨2,0x11c83e92d11c016,0x110201000111,[.raw 2 0x35fdfd5 26 0x12f021e333731372e192c01286e240a1e0a1d0a192a1801a015]⟩,⟨2,0x1652f2d60b01f16,0x112011000111,[.raw 2 0x35f5fd5 10 0x1380130012f06012e02]⟩,⟨2,0xe4672feacb695e,0x12011000011,[.raw 2 0x3df5ff5 12 0x133020138012f012e020b08]⟩,⟨2,0x179677140d403136,0x112011000011,[.raw 2 0x35f5ff5 10 0x130020138012f012e06]⟩,⟨2,0xdac412ab1570180,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201380224020b06]⟩,⟨2,0x91cc702db1cbeb4,0x1001012110001,[.raw 2 0x1f775fd 12 0x13801350133022408013402]⟩,⟨2,0x96000f1aa3f559e,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0x3bf3475d93e201c,0x1001010200111,[.raw 2 0x1f77fd5 25 0x13602053505340a330a31052e052c1e240a230820021d1415]⟩,⟨2,0x8be3065652a97f2,0x1100102111100,[.raw 2 0x17df55f 12 0x13801350134022408013302]⟩,⟨2,0x1e789770a988ae62,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013002]⟩,⟨2,0x3366cbbe09b81ce,0x110101002110,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x6d654227256e66e,0x10110201100,[.raw 2 0x3dd7f5f 8 0x132020135020104]⟩,⟨2,0x3b20ae87d190f52,0x110101211000,[.raw 2 0x35ddd7f 25 0x53505340a330a31052e052c1e240a230820021d1415013602]⟩,⟨2,0x1305a2936941b12,0x111201000011,[.raw 2 0x357dff5 12 0x130012f012e060138022404]⟩,⟨2,0x1962b846a27f92c,0x110102001110,[.raw 2 0x35dff57 12 0x13402013801350133022408]⟩,⟨2,0x11abbc4b13b823c,0x11010200011,[.raw 2 0x3d77ff5 14 0x133022204013801350134022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10732.length) := [(0x19cab4d558f10e20,12,13),(0x23f18b3e8cabcd70,12,25),(0x2e7bb0611554ea54,12,32),(0xf312966671305d44,12,33),(0x373f19eb89b429a4,12,56),(0xe7b286cf0384c0bc,13,35),(0x3a813c40146443a2,13,44),(0x14e2f5c6e5ee662a,13,45),(0x55d5d005639b751c,13,46),(0x4e79f7ea2c294ba,13,52),(0xe8d063daa235ae0,14,14),(0x5924124beaee78,14,39),(0x223fcb8067f98f48,14,43),(0x1db5435758c25450,14,50),(0x14b1af4d915b074e,14,51),(0x1ab975ce4e311788,15,36),(0x6531f97df93032e,15,49),(0x101072a66deca6c,15,50),(0x283e76aba05557ca,16,56),(0x377f4a95e6a57044,21,35),(0x7c3d364b9b4df324,22,35),(0x1443c92c693dff444,22,36),(0x46d5611d852647fe,22,49),(0x1cd2be749add987c,24,34),(0x977919db6cb4dac6,24,46),(0x403879227789b0da,24,54),(0x70ef383f7dfe3558,25,35),(0xb428771324db00ac,25,46),(0x37e9f5ceab97a75c,25,47),(0x685b1186c579a56,25,53),(0x5e174b53331e234,25,55),(0x4916adfc70c8a18,26,33),(0x2c274b6e1623198c,26,35),(0xca7021683c06d78,26,52),(0x1c3b4eebbeda9440,26,56),(0xb6cea702a609116,27,54),(0x630a4d0d7a67f1a,28,53),(0x14c9631fddb796,29,53),(0x350e457d941cf29c,31,34),(0x333da3ae6f91a320,31,35),(0x1aad2ee32be1db88,31,44),(0x5692a16cba539e2,32,44),(0x8cc6e33c2d522894,32,46),(0xe5f94d6c6cf0130,32,49),(0xd0edd65924ddbac,33,33),(0xdd4c28ba2008d130,33,35),(0xc0a95aafa7a2cf08,33,36),(0x1ea660116aeabb40,33,46),(0x1c05379a8e0360ac,33,52),(0x8bd5fe2288fa7098,34,49),(0xa221e2ed1dcdde8,35,38),(0x6b7d0b2794d5ca4,35,39),(0x45398b5d71b64b6,35,40),(0x4ff8f1a79234114,36,38),(0xc5a6cc982242138,36,40),(0x11e1c26f5005477,39,47),(0x5fd0fc71ff6be1,40,53),(0x9046c564017cf4,42,51),(0x514b8e9ac3849f20,44,45),(0x5861387c427619ec,44,56),(0xf534a7b3a860fd5,45,45),(0x3d095ab450a91bb3,46,55),(0xd682e93649cc3c02,46,56),(0xc6dfbd730e7761f,48,53),(0x44dd92c3929d2901,49,53),(0x50747a222c9e2068,50,50),(0x501c029a980d5f92,50,51),(0x5abdf0b4b9126048,51,51),(0xc6708da0c2a509b,51,53),(0x5f87a7bd9eb4f6c8,54,54),(0x4adaad76aace5dd,55,56)]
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
theorem conclusion : AffineWireTree.Solves t10732 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10732

namespace W113Vega13.C00.N10734
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10734
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10734.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x11d256b33e6e,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201310224020206]⟩,⟨2,0x1e671029106,0x12011000011,[.raw 2 0x3df5ff5 10 0x13302012e020b020206]⟩,⟨2,0x16206b9aa7e6,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0xe45d0f55688,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x10ddebdaf04,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x457d9c59b94,0x1100120111100,[.raw 2 0x17df55f 10 0x1310224020206013302]⟩,⟨2,0x555fc4efe18,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x96677807e70,0x110101000012,[.raw 2 0x35ddff7 8 0x13802012d020204]⟩,⟨2,0xb617df7282,0x110101002110,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x83cb4160212,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0xc8b13394ce,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013402]⟩,⟨2,0x97f54b91af8,0x110101211000,[.raw 2 0x35ddd7f 33 0x187381e3319326e31502e372c01283c240a2178200a1e20190a0d028e1b013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10734.length) := [(0x6bb0c9740e60,2,25),(0x6c1727c8f46,2,52),(0x1bbd14b6f53e,4,56),(0x204c056a41d8,12,13),(0x4d0fe58ebad8,12,24),(0x7e478df0e260,12,32),(0x8a4974f51660,12,44),(0x460acb0e608e,12,57),(0xfa36d74810,13,32),(0x56e3fb3102a0,13,35),(0xdcbfcdafe96,13,44),(0x5f76b8210a,13,52),(0x27813758e,13,53),(0x3ada7919ed38,13,56),(0x12792d974a60,13,57),(0x623ee0845d4,14,14),(0x1292dc79b414,14,25),(0x2bb6756af8e0,14,36),(0xc78ed53f616,14,49),(0x9610a5640c2,14,51),(0x4a55566bda0,15,36),(0x7cdbbc5a202,15,44),(0x172e1419a808,15,49),(0x15cfc93e2980,15,57),(0xa5076eca394,22,36),(0x82847b6547c,24,24),(0x9754cbb5cdc,25,29),(0x71323e4fd04,25,32),(0x7283aef4e8f0,25,35),(0x19ac22f0a536,25,44),(0x9e341b81b4a4,25,46),(0xf430758b8ea,25,47),(0x38e775d3c8a,25,52),(0x8079f0265e4,25,55),(0x2c62bd4348dc,29,36),(0x2211abda7b52,29,49),(0x38e775d3c8a,29,53),(0x145d7085476,29,56),(0x7d6ec03d00c,30,35),(0xe18551aef04,32,32),(0x13d146ab150,32,35),(0x2e97d09c10a8,32,43),(0x2e713620d2,32,44),(0x1ad844b24030,32,46),(0x1791c22fa628,32,49),(0x66619e9f3998,32,56),(0x439b89a97d4,33,33),(0x230247ab57cc,33,35),(0x12e645f48f4c,33,36),(0x139204c1ec7a,33,49),(0x1f082e025396,33,52),(0x1f652ca6ff12,33,53),(0x206f0c332ac28,34,36),(0xc833fca56ac4,34,49),(0x7969db96026c,34,57),(0x52a6769f9ede,35,50),(0x154136fd868a,35,51),(0x101ef7ab6f65e,35,57),(0x1171461979720,36,44),(0x85a002a258f0,36,55),(0x16238a42d551,43,43),(0x16ccb9ac5089,43,51),(0xe87c9bacb6,44,45),(0x40a7fe577ab0,44,49),(0x60fcd57521c2,44,57),(0x86fec1b40fe,45,45),(0x3a6ae19c5910,46,57),(0x429514a11c15,47,56),(0x3a06766c9d17,48,56),(0x4521a0af904,49,49),(0x7fbadcd6aa3,49,52),(0x2c37c39db1a7,50,50),(0x31acc1d3ae0b,51,51),(0xe87c9bacb6,51,53),(0x9cca704c40f,52,52),(0x8e42a691759,52,55),(0x743e4dd65b,53,53),(0x1e9f6bdaf6f5,54,54),(0x25ba26ec36fe,55,56),(0x4bfdc302596f,55,57)]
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
theorem conclusion : AffineWireTree.Solves t10734 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10734

namespace W113Vega13.C00.N10736
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10736
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10736.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x2729106f2be7f9c2538,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x33bbf02b3e67b707f734,0x1001210111000,[.raw 2 0x1f7757f 21 0x1e3a05381e321e31372e01290a1f0c185511012f02]⟩,⟨2,0x12b7ff0d0c5c6b14189c,0x12011000011,[.raw 2 0x3df5ff5 10 0x13302012e020b020206]⟩,⟨2,0x6e4dc5ee00227a00f2d2,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x1ad4ea706e37950b97d2,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201310224020206]⟩,⟨2,0x2de5d2b227e191859214,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013402]⟩,⟨2,0x8ea90e62931f5ca0cdfc,0x1001010110021,[.raw 2 0x1f775fd 8 0x13a022204013402]⟩,⟨2,0x1af8d828457bb6dbb178,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x15b477def861fa9caac0,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020130020204]⟩,⟨2,0x1629551db46d7b18ad54,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x1c7c5be8474a693b2e5a,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x2a6f5799bb52dc6053e,0x12011000111,[.raw 2 0x3df5fd5 10 0x133020204012e020b04]⟩,⟨2,0x1b0eb3228c08858b8be8,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e02012f020704]⟩,⟨2,0x888baad89de9e0069654,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x403c9a5ab303d975b406,0x1001010200111,[.raw 2 0x1f77fd5 33 0x136021e3a01a53819331e326e31502e372c01280a2178200a1e20190a0f028e1b]⟩,⟨2,0xb4952921f790c916706,0x110101001120,[.raw 2 0x35ddf5f 8 0x13402013a022204]⟩,⟨2,0x85acea458dea1dde1e6,0x1100120111100,[.raw 2 0x17df55f 10 0x1310224020206013302]⟩,⟨2,0x3c567cdef6f2aca339f8,0x1001012110001,[.raw 2 0x1f775fd 10 0x13a0135013206013402]⟩,⟨2,0x193a587a72298da94094,0x1001100210000,[.raw 2 0x1f5fdff 25 0x13902323501290284231420521f141e141a14160a0d01cd13]⟩,⟨2,0x2f4baccd516e9481df50,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13902012a01290128012701261421461f141a01af11]⟩,⟨2,0x5640216ed6e330d622b4,0x110101211000,[.raw 2 0x35ddd7f 33 0x1e3a01a53819331e326e31502e372c01280a2178200a1e20190a0f028e1b013602]⟩,⟨2,0x6ffccb3ea449fedc254,0x110211001110,[.raw 2 0x35f5f57 12 0x1340207040139012f012d06]⟩,⟨2,0x318c6b242e656e9d52c,0x1101001210011,[.raw 2 0x177ddf5 8 0x135020104013202]⟩,⟨2,0x3917add3bfce403748da,0x1001012010011,[.raw 2 0x1f77df5 10 0x13a0201350134013206]⟩,⟨2,0x1c5053e5e08192db5eee,0x10120101100,[.raw 2 0x3ddf75f 8 0x13202013a020b04]⟩,⟨2,0x471f4e6866332926a8b0,0x110102101100,[.raw 2 0x35df75f 10 0x1350134013206013a02]⟩,⟨2,0xf6e1741a8666a8cda6c,0x11201000011,[.raw 2 0x3d7dff5 14 0x133012f012e0601310224020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10736.length) := [(0x33919fb2599421f23abc4,12,33),(0x1e216ddfb3ab4b6a8754,12,38),(0x78351363939acfeee52c,13,14),(0x58af41f92866b50d3d06,13,44),(0xf526f6c9aac8c923c8a4,13,53),(0x1372e190f274c38c619b8,13,56),(0x3db85d06a199aa3369b0,14,15),(0x67ab4bc353abea867840,14,25),(0x2ac51268c67466d56a54,14,32),(0xcea6959752ab7044d3f4,15,44),(0x17628492f259f58836140,15,45),(0x2ff179ffc0ed1a61310,16,50),(0x21c1fc229092da655a54,17,32),(0x2633820336b14800a30c,17,57),(0x48d6f4878eb204ae019c,18,49),(0x8e2b194439c80d40fcd8,18,58),(0x1a4a27ba6dd976c43fa2,21,58),(0x622bb0e487520347381c,22,49),(0x1c4dbe0e3640407a1926e,22,58),(0xff0a364eb0015634f0ee,23,57),(0xe5d25984542ceb6c2e1c,24,57),(0x4cba03e153c6300f9a48,25,53),(0x26f80e339c221bc7d06ae,25,57),(0xb97311997f9e4105154,26,26),(0xfe5cae89efe7c793807c,26,35),(0xaf764524d05ee555ac18,26,45),(0x3a2f3eba82ad1ff0ac4c,26,53),(0xc21730ae5ccde6a04bae,26,57),(0x974dd0f097f157da7528,29,53),(0x105e5d8344a48967d313e,29,56),(0x676d4f3c59af96345d78,30,44),(0x3f53deae25f2788764d6,31,44),(0xfb9bf0e58fbe0a2fbe6e,31,50),(0x327c987dd865200c7c5e,31,56),(0xb756e474d46a5c2b73f4,32,32),(0x52232aafaca301e2750,32,38),(0x7848f393dc5f3b6551e,32,40),(0x23ed3b28fad53826bb00,32,44),(0x171feba1b8cb1c7be724,32,53),(0x26d3ea8ad47bb00dc0a8,33,33),(0x54c269408ec5b5a9f284,33,44),(0x1008d6a77c54ccb4e0680,33,53),(0x129ff0d34180282ddee94,33,56),(0x92101603435a8bc28d2,33,57),(0x24beef3efff89e410372,35,39),(0x3be81c04e1b8225e6a68,35,41),(0x1076b185443d2a4d2f6a,36,42),(0x3cb0245efee4e886a4c,38,44),(0x10e9417c930d17fed0ca,38,49),(0x8fd80db259987778c76,38,52),(0x397253d8fd27c503abd4,38,57),(0xa28f9be178ad6ad2812,39,52),(0xb23b569074ec361b712,40,44),(0xf8b57758e10a830eb7b,40,45),(0xc0480f6310082fc3687,40,49),(0x3bd375a804dbe594735,40,50),(0xf10b6efd9d5a5b543aa,40,51),(0x13c333ae74a4c6dd6da3,40,58),(0x1ad080985731b000f207,42,49),(0x2aa45ffe1456b4d287f9,42,50),(0xb53b037cecf5d19b2821,43,51),(0x63806c049794136a1b5f,50,50),(0xc0e022b4b90033e0aa46,51,51),(0x129a5a70b6ae0671b64f,52,52),(0xd3dbba47d04fafc6983d,54,54)]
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
theorem conclusion : AffineWireTree.Solves t10736 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10736

namespace W113Vega13.C00.N10737
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10737
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10737.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1bde7b1f234,0x1001210111000,[.raw 2 0x1f7757f 24 0x37333731692e01293c24141f0a1920180a0f01a013012f02]⟩,⟨2,0xca2245e1e,0x110201000111,[.raw 2 0x35fdfd5 24 0x12f0237333731692e01293c24141f0a1920180a0f01a013]⟩,⟨2,0x131ee6cf21c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0xb3ac97dcb0,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x7486caf70,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x7e4d024fa4,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x2aae0e7b8a0,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x399ea63e68,0x1001010200111,[.raw 2 0x1f77fd5 31 0x1360201873837336e31502e372c01283c240a2178200a1e20190a0f028e19]⟩,⟨2,0xd2de1e5fbc,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013a020404]⟩,⟨2,0x2d864fd4034,0x120100111100,[.raw 2 0x37df55f 8 0x13a020404012b02]⟩,⟨2,0xa8692a26dc,0x110101211000,[.raw 2 0x35ddd7f 31 0x1873837336e31502e372c01283c240a2178200a1e20190a0f028e19013602]⟩,⟨2,0x322f4d9602,0x110201001111,[.raw 2 0x35fdf55 12 0x134012f012d060139020704]⟩,⟨2,0x12f82436f28,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013902]⟩,⟨2,0x18a29561960,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10737.length) := [(0x3f9747d8f04,3,33),(0xc649c1fe3a4,7,58),(0x37ed5e51918,12,24),(0xe18f6536f8e,13,45),(0x6e64bcb6be,13,49),(0x937ff85ee5a,13,52),(0x3fd29852c38,13,56),(0x1d8c73a8e54,13,58),(0xed095afc88,14,14),(0x42772e78798,14,44),(0x1e6de3e5c12,14,49),(0x13f70abdf28,14,50),(0x60f5bd6dd58,14,52),(0x13750538a80,14,54),(0x359ce631d7c,14,57),(0x2ce8fe2cc4,14,58),(0x2af563ccf50,15,49),(0x12e65095c24,15,52),(0x1372d7a4ad0,17,49),(0x25cca12b848,18,36),(0x310d5752c3e,22,49),(0x3823ddb7b18,24,24),(0x3aafbfc1364,24,43),(0x1e8314d455c,24,44),(0x49287bc60ce,24,45),(0x26a1fd8e24,24,46),(0x5c0ecc5bcf2,24,52),(0xce185b01c0,25,26),(0x13f0e45c788,25,33),(0xc5c03852b2,25,46),(0x723ea57e850,25,51),(0x834a64c0418,25,52),(0x834a64c0418,25,53),(0x75efe67e36e,25,57),(0x33ce008bea0,25,58),(0x11b34c2bfb68,26,35),(0x142374a7a200,26,36),(0x12e65095c24,26,52),(0x20c596cc8a4,29,49),(0x1230f4f70a0,31,33),(0x1259bd729948,31,35),(0x8c1cfde9d08,31,36),(0x33630bc4a8,31,44),(0x33282e5f260,31,51),(0x1c40fa0ca88,32,32),(0x7f47ff3bc8,32,33),(0x5e15c41c312,32,46),(0x128158f468c,32,56),(0x96d206b8c76,32,57),(0x63169687fb8,32,58),(0x170e002fd78,33,33),(0x9c9a9443f00,33,35),(0x4a0e1b779e8,33,36),(0x487deda6924,33,49),(0x12e65095c24,33,52),(0x88e7b4c4520,33,56),(0x209f111e5c0,35,50),(0xea50feb8b70,36,44),(0xea50feb8b70,36,58),(0x3c4d9a7ad7,38,49),(0x260b0d4b7d,40,49),(0x1164834dfe,41,51),(0x2c2e2044f6,42,51),(0x38008922008,43,44),(0x2f3fc97665a,44,45),(0x93d8094e7ad,49,53),(0x47672089d59,49,57),(0x6d3950c0f84,50,50),(0x2c713564eb0,51,55),(0x7b7754c51ce,52,55),(0x11b80d963256,53,55),(0x955f9ec93f4,55,56)]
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
theorem conclusion : AffineWireTree.Solves t10737 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10737

namespace W113Vega13.C00.N10738
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10738
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10738.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4387505e4150,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x1693736bbbea0,0x110201000111,[.raw 2 0x35fdfd5 29 0x12f021936283319325a31018c2e192c032950241e1f14194218029817]⟩,⟨2,0x70b1713cfafc,0x12011000011,[.raw 2 0x3df5ff5 12 0x133020131012f012e020208]⟩,⟨2,0xa79faf24bd4,0x12011000111,[.raw 2 0x3df5fd5 12 0x1330202040131012f012e06]⟩,⟨2,0x1ef112a7af73c,0x1001210111000,[.raw 2 0x1f7757f 29 0x1936283319325a31018c2e192c032950241e1f14194218029817012f02]⟩,⟨2,0x1adecd9f5b09c,0x120101011000,[.raw 2 0x37ddd7f 10 0x13602012b0222020206]⟩,⟨2,0x18f3342da2824,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x11591c46f4aec,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201310224020206]⟩,⟨2,0x7c7e2c788624,0x1120100111100,[.raw 2 0x17df55f 12 0x1360222020c020208013302]⟩,⟨2,0x990001175e0c,0x110101002110,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩,⟨2,0x1f36c2d286ce0,0x10110201100,[.raw 2 0x3dd7f5f 8 0x132020135020104]⟩,⟨2,0x20d976e5e322c,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x277f9ed2b6a0,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201360222020206]⟩,⟨2,0x9b0874e89160,0x120100111100,[.raw 2 0x37df55f 10 0x1360222020206012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10738.length) := [(0x88b64d2bbc860,1,52),(0x1753c36fe5ba94,4,52),(0x386c46322e564,4,53),(0xd92e5995770,11,26),(0x1ac57c5f14710,11,29),(0x1a5e7746a76d0,12,26),(0x8d7fe667fdf10,12,31),(0x69ce93416a100,12,45),(0x13724992428e0,13,31),(0x415c5c28f6f0,13,35),(0xbd4f07a04cb0,14,24),(0x623bc19dba390,14,36),(0x3cd5e0faf004,14,39),(0x504536f854424,14,44),(0x33f999552e6c8,14,46),(0xad79502f2944,14,50),(0x2554f3152f224,14,51),(0x1a63d90fbb178,15,44),(0x22a95168d6ddc,15,49),(0x6560b73eafcb0,16,35),(0x22617b2206894,16,54),(0x11b5ed88c57f0,17,34),(0x626b19d2533e,17,46),(0x10a2f1d2d8712,19,53),(0x22624dd4f7ca0,20,35),(0x4d81c77e73270,22,35),(0x131de5d51060f8,22,36),(0x1fb8fd3f76d80,22,49),(0x801b2169d18a0,24,34),(0xc648aacc9837e,24,46),(0x42fbd77f4d860,25,35),(0x1ce623ca463e8,25,44),(0xb4a7674113ccc,25,46),(0x185a9d11b8db4,25,47),(0x59eb33e3a34b0,25,52),(0x5652b155d8432,25,53),(0xd00811d206e8,26,26),(0x3a8a8732538d0,26,35),(0xab94e72cb1b8,26,44),(0x33e82cb26d40c,26,49),(0x17cc0fe6f8ec4,26,52),(0xd0717da15904,26,53),(0x13578f05d4504,29,47),(0x1004fb5676fb4,29,52),(0x3ae96dca585c8,29,53),(0x11a1221ccada28,31,34),(0x1e3a378d8b87c,31,46),(0x84650d14b2d8,32,35),(0x245584f01a628,32,36),(0x405f81319a928,32,46),(0x1074b7433ca58,32,49),(0xa75e87119830,33,33),(0x76270ae998260,33,35),(0x7901aa3ba9e88,33,36),(0x53f9c72f7af3c,33,47),(0xf4fe67d37768,33,52),(0x41e006656123c,34,49),(0x4b0e666e6083c,34,54),(0xaf7d0a75ae04,35,40),(0x1a727f19f990,35,41),(0x3970a53f4e5a0,35,54),(0x1823f876fcbb9c,36,46),(0x6ca7a901fcd64,36,53),(0x1864a6da21115c,36,54),(0x8bf8254e5eb08,43,50),(0x1264288714f66,44,44),(0x98221706e3008,44,45),(0x1805ee8f2efea,44,50),(0x8a6a6c4c4e522,44,54),(0x3d8b4f8a6118c,45,49),(0x8ece3825dcaea,45,54),(0x5e7ea62fd222d,46,52),(0x30ff6aed64ccf,49,53),(0x76c57808ea17a,50,50),(0x4cb3da42f60c8,50,51),(0x614292be28cc2,51,51),(0x332cda4463366,52,52),(0xbe23e448a044c,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10738 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10738

namespace W113Vega13.C00.N10741
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10741
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10741.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2cf9f,0x1001010111200,[.raw 2 0x1f7757f 6 0x13302012f02]⟩,⟨2,11653,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020704012f02]⟩,⟨2,0x29418,0x112011000011,[.raw 2 0x35f5ff5 10 0x130020133012f012e06]⟩,⟨2,0x26014,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,88839,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013002]⟩,⟨2,91864,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0x3785e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133022404013002]⟩,⟨2,64683,0x110101000211,[.raw 2 0x35ddff5 6 0x12f02013302]⟩,⟨2,6664,0x111021000011,[.raw 2 0x357dff5 8 0x130020133022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10741.length) := [(2807,0,0),(5878,0,1),(5750,0,2),(6131,0,3),(5296,0,4),(5701,0,5),(5286,0,6),(6240,0,7),(5661,0,8),(5675,0,9),(6284,0,10),(6028,0,11),(5778,0,12),(2723,1,1),(5548,1,2),(5098,1,3),(6228,1,4),(6099,1,5),(5696,1,6),(5514,1,7),(6075,1,8),(6093,1,9),(5214,1,10),(5424,1,11),(0x59b1d,1,12),(0x20d4b,1,14),(36525,1,32),(51303,1,45),(0xd0e7b,1,51),(2880,2,2),(5608,2,3),(6015,2,4),(6053,2,5),(5300,2,6),(5887,2,7),(6098,2,8),(6041,2,9),(5206,2,10),(5330,2,11),(6026,2,12),(32662,2,39),(0x26c54,2,43),(0x26927,2,46),(1562,3,3),(6558,3,4),(6385,3,5),(6229,3,6),(4730,3,7),(6421,3,8),(6398,3,9),(5008,3,10),(5820,3,11),(5701,3,12),(0x762a84,3,35),(0x3d2c18,3,36),(0x94354,3,50),(0x7f29e,3,52),(2167,4,4),(5391,4,5),(4855,4,6),(6898,4,7),(5392,4,8),(5410,4,9),(7365,4,10),(6809,4,11),(5592,4,12),(0x5e757c,4,35),(0x6bf4d,4,44),(0x3512c6,4,46),(2752,5,5),(5862,5,6),(6022,5,7),(5528,5,8),(5513,5,9),(6194,5,10),(6054,5,11),(5652,5,12),(2058,6,6),(6940,6,7),(5854,6,8),(5850,6,9),(6775,6,10),(6063,6,11),(6006,6,12),(0x916cf,6,52),(2338,7,7),(6014,7,8),(6040,7,9),(4505,7,10),(5255,7,11),(5742,7,12),(0x609ef,7,44),(0xd45a5,7,46),(2757,8,8),(5491,8,9),(6162,8,10),(6032,8,11),(5645,8,12),(2764,9,9),(6161,9,10),(6033,9,11),(5669,9,12),(2144,10,10),(4700,10,11),(5994,10,12),(2402,11,11),(6080,11,12),(0x4b222d,11,35),(2815,12,12),(0x1ac0b,12,33),(0x43467,12,50),(0xb46b7,13,35),(0x63614,13,44),(41403,14,25),(0x63424,15,36),(8801,16,31),(30741,16,32),(0x53a58,17,36),(93955,20,36),(0x59075,21,35),(0x1a982,22,35),(0x79d81,22,36),(69286,24,24),(22009,24,34),(0x27430,24,36),(0x94c9e,24,46),(12472,25,43),(68064,25,44),(0xc5d41,25,46),(7325,25,52),(0xd192b,26,35),(0x621c0,26,36),(0x188fc,27,35),(0x40d64,27,36),(0x3db82,28,36),(0x1f536,30,35),(89093,30,52),(0xc0de0,31,35),(0x52e82,31,44),(0x26b2f,31,52),(0x1b347,32,44),(0xafbcc,32,46),(0xa5731,32,50),(23316,32,52),(0x24d76f,33,36),(86795,33,46),(81589,33,52),(0x59913,34,36),(0x118720,34,43),(58851,35,38),(20340,35,40),(73043,35,41),(0x86161,36,46),(4587,39,45),(11382,39,51),(0x14437a,43,47),(15652,43,48),(0x78ced,44,49),(0xdda39,44,50),(0x17ba5c,44,51),(0x10fcb4,46,51),(0xc596a,47,49),(0x754f8,47,51),(0x10e60b,50,50),(0x564b9,50,52),(0xae913,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(21927,![1,-2,-1,4,1,-2,1,0,-2,-2,1,3,1]),(0x2caba,![2,2,-1,-2,-4,-1,2,3,-1,-1,2,0,0]),(622,![5,12,9,40,10,-12,28,-8,-12,-12,-10,-11,-2]),(2456,![1,-8,-40,4,6,-3,11,-16,-3,-3,28,4,-1]),(122,![14,-14,-7,-35,38,12,26,-33,12,12,-40,-22,3]),(801,![5,12,29,-34,-15,-10,40,-17,-10,-10,17,37,-21])]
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
theorem conclusion : AffineWireTree.Solves t10741 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10741

namespace W113Vega13.C00.N10742
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10742
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10742.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x105da3ba,0x1001010111200,[.raw 2 0x1f7757f 6 0x13302012f02]⟩,⟨2,0xa34f5ab,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0xbf9da19,0x112011000011,[.raw 2 0x35f5ff5 10 0x130020133012f012e06]⟩,⟨2,0x2f2c175,0x1002100111100,[.raw 2 0x1fdf55f 10 0x133012f012e06013002]⟩,⟨2,0x8034455,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133022404013002]⟩,⟨2,0x668c325,0x111021000011,[.raw 2 0x357dff5 8 0x130020133022404]⟩,⟨2,0x19a1543,0x110201000111,[.raw 2 0x35fdfd5 8 0x12f02012e020704]⟩,⟨2,0x2157850,0x110101000211,[.raw 2 0x35ddff5 6 0x12f02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10742.length) := [(0xabebe,0,0),(0x157e54,0,1),(0x157ee3,0,2),(0x157cd9,0,3),(0x157f6f,0,4),(0x157e62,0,5),(0x157d61,0,6),(0x157f7f,0,7),(0x157e7f,0,8),(0x157df4,0,9),(0x157d7a,0,10),(0x157d31,0,11),(0x157dea,0,12),(0x9aad5697,0,36),(0xc01e5d6,0,46),(0x12c3294c,0,50),(0xabf4a,1,1),(0x157e05,1,2),(0x157c97,1,3),(0x158009,1,4),(0x157db4,1,5),(0x157cf7,1,6),(0x158051,1,7),(0x157dd1,1,8),(0x157de8,1,9),(0x157c8a,1,10),(0x157d79,1,11),(0x432c27f8,1,12),(0x71e47082,1,35),(0xabe70,2,2),(0x157de0,2,3),(0x1580a0,2,4),(0x157d05,2,5),(0x157d7c,2,6),(0x15800c,2,7),(0x157d02,2,8),(0x157d2f,2,9),(0x157c73,2,10),(0x157e3a,2,11),(0x157deb,2,12),(0x1db07ca7,2,36),(0x196d4e4e,2,46),(0x1194111b3,2,51),(0xabe83,3,3),(0x157990,3,4),(0x157fbf,3,5),(0x157d64,3,6),(0x157c2a,3,7),(0x157f91,3,8),(0x157fc8,3,9),(0x1580dd,3,10),(0x157f76,3,11),(0x157dc7,3,12),(0x175b19efc,3,35),(0xac0f7,4,4),(0x157eb8,4,5),(0x157956,4,6),(0x1580b0,4,7),(0x157e96,4,8),(0x157e1e,4,9),(0x157b2f,4,10),(0x157bf2,4,11),(0x6e764cf7,4,12),(0x227c49826,4,35),(0x148d430fc,4,46),(0xabea3,5,5),(0x157f59,5,6),(0x157dea,5,7),(0x157d19,5,8),(0x157d69,5,9),(0x157dd8,5,10),(0x157e66,5,11),(0x157e29,5,12),(0xabe95,6,6),(0x157cb6,6,7),(0x157f73,6,8),(0x157f8a,6,9),(0x158045,6,10),(0x158022,6,11),(0x157e39,6,12),(0xabfb2,7,7),(0x157deb,7,8),(0x157e19,7,9),(0x157b4f,7,10),(0x157bac,7,11),(0x157e0c,7,12),(0xae0b9a2f,7,35),(0x3181e95c,7,46),(0xabe89,8,8),(0x157d69,8,9),(0x157df2,8,10),(0x157e7f,8,11),(0x157e32,8,12),(0xabec9,9,9),(0x157e0b,9,10),(0x157e97,9,11),(0x157e5e,9,12),(0xac082,10,10),(0x158013,10,11),(0x157e69,10,12),(0x318eb94,10,52),(0xabf0a,11,11),(0x157df0,11,12),(0xabf00,12,12),(0x10d052c7,12,25),(0x681d865,12,29),(0x62efa22,12,33),(0x829d8246,12,47),(0x2ad7beb3,12,50),(0x76c81dc7,12,52),(0x2228021b,13,35),(0xb218263,13,44),(0x5e5eea,14,16),(0x43cbfc6b,14,35),(0xd01db74,14,43),(0x1f8dc5d1,15,36),(0x15c28d,15,39),(0xc07f7df,16,35),(0x108f2b0f,16,36),(0xd4848c,16,45),(0x13a35128,17,35),(0x41925184,17,36),(0x6b55c36,20,51),(0x40d98747,22,35),(0x6eccf5e9,22,36),(0xd5a1d07,22,43),(0xd40383,22,51),(0x2d21bdf,24,43),(0x30ecd5aa,24,46),(0x4d4a61b,25,44),(0x3c1a05e0,25,46),(0x14477b18,27,43),(0x271def19,28,35),(0x24ed1bc,28,43),(0x8b83fd,31,46),(0x25a24577,32,35),(0x6d866b66,32,36),(0x157f9b,32,39),(0x7e4dfe4,32,43),(0x223865d2,32,44),(0x1772feb6,32,46),(0x327b5257,32,50),(0x4f3cfa5b,33,36),(0x11ac5b0,33,44),(0x32d1ad43,34,36),(0x34380551,34,43),(0x683b353a,34,52),(0x1954c4b,35,38),(0x461e2394,35,49),(0x163e44ad6,36,44),(0xf6b64b2,36,46),(0x255c3a34,36,47),(0xc8c95,40,43),(0xb9baf3,42,43),(0x176b1bf5,43,47),(0x1cceb733,43,52),(0x3f2dfc68,44,44),(0xcbd32b,44,45),(0x288e26b1,44,49),(0x5b1a6c7a,44,50),(0x8ee57389,44,51),(0x76e28aeb,46,51),(0x1200e6c6,47,49),(0x1be7b9bf,47,50),(0x373ed04a,47,51),(0x33706470,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x224d2,![13,29,40,-40,-6,16,-35,-4,16,16,-17,-24,0]),(0x48a81,![14,22,11,40,30,-19,36,-15,-19,-19,-18,-19,5]),(0x1443b0,![7,13,23,-15,-11,10,-2,14,10,10,-40,-20,-4]),(5086,![36,10,-18,3,8,-14,-40,14,-14,-14,-24,31,14]),(0x1624b8c,![0,1,0,2,4,-1,2,-3,-1,-1,2,-2,0]),(0x255d4,![19,27,22,-32,40,-2,-32,24,-2,-2,-35,-25,0])]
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
theorem conclusion : AffineWireTree.Solves t10742 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10742

namespace W113Vega13.C00.N10747
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10747
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10747.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x88dd5668593ac18,0x1001010110002,[.raw 2 0x1f775ff 8 0x13402012f020304]⟩,⟨2,0x1b92e880b6a0988,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x51d2496504c1ff8,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x1f69873918c6014,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x1e879efe58d2528,0x110211000111,[.raw 2 0x35f5fd5 21 0x536053405330a240220041f021b020e0f11012e02]⟩,⟨2,0x8300c5f9afda0,0x12001010011,[.raw 2 0x3dfddf5 23 0x137020a350f330a31052c021f0a1802110410020e1413]⟩,⟨2,0x2ff3f655cab9ac0,0x11001020011,[.raw 2 0x3d7dff5 10 0x1370201310224020206]⟩,⟨2,0xbc31a34f396e2c,0x110201000111,[.raw 2 0x35fdfd5 27 0x12f020a3705340f3314310a2e052c052b1424041e0e1802172817]⟩,⟨2,0x134085ab073d370,0x110101211000,[.raw 2 0x35ddd7f 35 0xa370534193319310a2e0a2c052b14241620041e02190217321901360135012c022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10747.length) := [(0xa1ed98968564750,3,24),(0xcae9b1c115a0284,6,46),(0x5d787d748a8d8b8,7,16),(0x932013fa052003ac,7,51),(0xc5293569c42b140,7,53),(0x146cafc5d8f61b60,12,31),(0x1576238adcc5b0a0,12,33),(0xb2ebdb1dccd890,12,44),(0x207cbbfad5c2ff78,13,35),(0x200bd2146263eec,13,44),(0x51ced6895c0c83c,13,51),(0x5fdbd26d6496c,14,39),(0x182c6c754a39358,14,49),(0x6a3cfee315bab8c,14,50),(0x459a1acede7718,15,32),(0xdbe3c9ae98075a0,15,35),(0x5f459a2ae94ed9c,15,43),(0x15ca62164dd0494,15,44),(0xb97fe2de0fba928,17,36),(0x7239577665f490,17,50),(0x3e958002e0ef7b8,21,54),(0x1b20144b4ad7070,22,36),(0x55ab1f9a09329b0,24,24),(0x299feb0a508a7f0,24,26),(0xd7a0cd54fd73fd0,24,36),(0x81927a156872072,24,44),(0x8e98fafb9d69fe4,24,46),(0x8e637c040601c48,25,34),(0xda476bbe4256368,25,35),(0x4a4e7af7cac2aee,25,44),(0x135b791edefc6158,25,46),(0x376d1d725a471ec,25,52),(0x18d9e31c825052c,25,53),(0x47730969a768874,25,55),(0x193bb4af71b5ee4,26,44),(0x24f9b721069e0c8,28,36),(0x1162afbef66f580,29,55),(0x707b0bbf4bfcf38,30,52),(0x3b42034919e030c,30,54),(0x3d263faa000d898,30,55),(0x2deb6e044745010,31,54),(0x301f4a18d4c4f0,32,32),(0x105445d99754978,32,33),(0x12543f6b260dbc,32,38),(0x1f27d5b9d7f588,32,39),(0x2fcfdbd58b78dc,32,40),(0x18f4f860d776686,32,44),(0x13b3025f6f0ed9bc,32,46),(0x3aa7fc73303f7a0,32,50),(0x46b3f02e131dc,32,51),(0x31a5490f07b1658,33,33),(0x6b5e83105e9e000,33,44),(0x77be8fc05e2d110,33,50),(0x13b6ed9066a536c,35,38),(0xbd7c2f1b52f0f9c,35,43),(0x29a92cfc802a324,35,54),(0x5e01670113c8d4,36,38),(0xe3b3baf3cfef4,36,40),(0xcdb3c25146425c8,36,53),(0x1e65f11d1ad62c,38,49),(0x74eeb77dcee508,38,50),(0x36d1fc1e593760,39,55),(0x2732e8b724a352,41,55),(0x45e7fb2227178,42,49),(0x14acbd072410dd22,43,43),(0x9cdc176b6d91b72,43,49),(0x45671cb86b406e5,44,44),(0x5e20f555f468051,44,49),(0xba96664f379e96,44,50),(0x3c630bf6444165a,46,49),(0x258b4d3c2472e4ae,46,50),(0x2a0042d32a8a790,48,55),(0xb9e194e0889132c,49,51),(0xbdde2f9e8a76c7e,49,52),(0xd73f5fd76535a76,49,53),(0xab8f35738262a96,50,50),(0xe018ac44dc8969a,51,52),(0x2676582af976ce24,51,55),(0xefa94530f83ca3e,52,52),(0xc8b18165277a9bc,53,54),(0x5e16d15bac85dec,54,54),(0x3f9b0be158c5e8e,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t10747 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10747

namespace W113Vega13.C00.N10749
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10749
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10749.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x8fdd951907c404,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0xddd235aeef7650,0x1001010110002,[.raw 2 0x1f775ff 8 0x13402012f020304]⟩,⟨2,0xc670f52bdffc2,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0xdd55b96d5d34e6,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x29c82540279d66,0x110211000111,[.raw 2 0x35f5fd5 21 0x536053405330a240220041f021b020e0f11012e02]⟩,⟨2,0x72927310b1cc58,0x110101211000,[.raw 2 0x35ddd7f 27 0x53805340a330531052e052c0820021e0f1101360135012c022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10749.length) := [(0x1f7a5eb2ed29b06,2,56),(0x230ef4153dd7d98,3,15),(0xfa1657451faa88,7,14),(0xf6741beb1cbc78,12,33),(0x24920bd05025822,12,56),(0x3209ea372ce6b2,13,32),(0x2e163e6a18837ac,13,35),(0x2160cab09c8c58e,13,44),(0x114255bfc532b44,13,51),(0x808d7cfd9f81c4,14,24),(0x566c950e39666,14,38),(0xda244ba38968,14,39),(0x5089625a74379a,14,43),(0x1cbdd640f4268a0,14,49),(0xf8973f622824a4,14,56),(0x220536c293167c,15,25),(0x55efd4d4167f8,15,35),(0x505b4374b666c,15,39),(0x34969e7ff1f2a,15,53),(0x24515e9da41764,15,55),(0x53da4914123816,15,56),(0x3751f4065b4e00,20,52),(0x2bd7a2c12b2cc1c,22,36),(0x401fd188a93e4,22,52),(0x292d9d0459978a,23,46),(0x2fc00378697a6a,23,54),(0x579a2f4c7bd730,24,24),(0x404f78d17c7eb2,24,43),(0x257a3d27f266728,24,46),(0x5829846c78bd02,24,53),(0x9cd0ab49400300,24,54),(0x3495a283c8331e,25,32),(0x50aff3fa9764ce,25,44),(0x1ac16edc73f6b72,25,46),(0xa56cbea40631e4,25,52),(0x12594bd80f70618,25,54),(0xa463f5cb5148e2,26,44),(0x697dc38ef70ca4,27,44),(0x14064acccc50138,29,35),(0x1fad30ddbaaa18c,29,51),(0xf125594a73ff90,30,44),(0xecf99ca602ffe2,30,52),(0x84352079209eac,30,54),(0xcb15a1641d3b52,31,44),(0x76c205d03b2770,32,32),(0xfd44bf7554930,32,38),(0xb05327e190bce,32,39),(0xbe181690ee0fe,32,40),(0xb4589d3620cb,32,41),(0xc203c4d9d2e21d,32,46),(0x106a87572fc7c71,32,49),(0x2167d00c35dda91,32,50),(0x12e23b392e7ec1a,32,51),(0xde914e9375d0f8,33,36),(0x16bf38512b2eaba,33,50),(0x296edc0d0553c88,34,49),(0x3ec48614e24a8,35,38),(0xbe08798aabc6e,35,41),(0x5a59a8d2034fb32,36,47),(0xa527c78c38d922,36,53),(0x111a95e1274532,38,43),(0x1492b7507af149,38,44),(0x4d6323deebcab4,38,51),(0x5ac6ba9bb681,38,53),(0x4cb0a525feb51,38,54),(0xd633cf879d05b,39,52),(0x12e863ef0b6c17,39,54),(0xab8f5b04fd3b9,40,44),(0x3a640835adcdd,40,54),(0x1af87751dc16a95,43,53),(0x5abe5c842dc4e6,44,49),(0x62307811f63080,45,46),(0x3661be09b4932f1,46,49),(0x87b0fb4f2d694a5,46,56),(0x47ecccac7cb7028,47,56),(0x1960182ec954f5e,48,51),(0x796bd7eb0b9a7a,48,52),(0xb6348dbe6b6228,48,54),(0x2870555ba617bf7,49,51),(0x1975c4c0b184cae,49,52),(0x20a45d1a1ef2f7b,50,50),(0x27b23fd0f37c37f,52,52),(0xbaab5f0036964a,52,53),(0x15cfbbc22a51580,53,54),(0x6debe606cdf32f,53,56)]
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
theorem conclusion : AffineWireTree.Solves t10749 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10749

namespace W113Vega13.C00.N10750
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10750
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10750.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x5692951f030a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x787a7b157d86,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1340201380206020106]⟩,⟨2,0x33af3711ea5b2,0x1001010110002,[.raw 2 0x1f775ff 8 0x13402012f020304]⟩,⟨2,0x57d8cb9d8ed2,0x1001010110120,[.raw 2 0x1f775df 8 0x136020133020304]⟩,⟨2,0x654afab5363c,0x1001010210011,[.raw 2 0x1f77df5 27 0xa360a340a330531052c0a240a22021d041a04191e150138020604]⟩,⟨2,0xce3cddb2fb18,0x1201011010011,[.raw 2 0x1f75df5 8 0x132020704013802]⟩,⟨2,0x9b6379e9ef1c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x1f2fd4fe2500e,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x3467bfa8f051a,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x3f8d0fd2f16e,0x110201000111,[.raw 2 0x35fdfd5 17 0x12f020a330531052c0220021906180a0d]⟩,⟨2,0x85fbd1982d32,0x110211000111,[.raw 2 0x35f5fd5 21 0x536053405330a240220041f021b020e0f11012e02]⟩,⟨2,0x282963b7a0552,0x120100111100,[.raw 2 0x37df55f 8 0x138020404012b02]⟩,⟨2,0x10f03edeb2bba,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020138020404]⟩,⟨2,0x17ebcad8cda86,0x1001210111000,[.raw 2 0x1f7757f 17 0xa330531052c0220021906180a0d012f02]⟩,⟨2,0x16ff4f603dde,0x110101001112,[.raw 2 0x35ddf57 8 0x12f020304013402]⟩,⟨2,0xf2c9d6cf36c0,0x110201001011,[.raw 2 0x35fdf75 19 0x133020304053605340a3302200618020e0a0d]⟩,⟨2,0x247971cc98680,0x210100101100,[.raw 2 0x3ddf75f 8 0x138020132020704]⟩,⟨2,0xd5d91ab39858,0x110101201100,[.raw 2 0x35ddf5f 27 0x1380206040a360a340a330531052c0a240a22021d041a04191e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10750.length) := [(0xeb2d36ec17ac,12,33),(0xe8f7bb196a8,13,14),(0xb4d3e98cf141a,13,44),(0x72f75fec0547c,13,50),(0xa00c74e144a18,13,51),(0x3684c35421070,13,53),(0x8712806bd32e,13,55),(0x3d835641d1c42,13,56),(0x3d55d3a22cb9c,14,31),(0x267256db61b32,14,44),(0x417c5ea0629a,14,49),(0x180893bd76a90,14,50),(0x6e185a72b4c0,15,32),(0x2e139b4d63d42,15,44),(0x2e139b4d63d42,15,49),(0xe50b4b48e748,16,32),(0xcc1fa9c4bb8a,16,54),(0x27cd96f64f42a,17,50),(0x116911793afc,19,32),(0xf91ed4b9f5cc,22,25),(0xb78eab795a4e,22,50),(0xabde179982f6,24,38),(0x355f7a3fa90c,24,39),(0x25caaae50a94,24,40),(0x9d25d1a31d50,24,43),(0x2fda099aae08a,24,44),(0x1976f98a5b630,24,46),(0x14dba2b5ea518,24,53),(0x14dba2b5ea518,24,55),(0x177782fd1d13c,25,29),(0x5b3e6bedb8284,25,46),(0x25fd8770721b2,25,51),(0x2c65dcdb3f9c2,25,53),(0x30d0211c7c6e4,25,56),(0x5a1dff7073f90,26,35),(0xce2148a8109b0,26,36),(0x2a8a1cc567dcc,26,44),(0xfad6160f14b8,28,32),(0x584d8fac8750,29,32),(0xd3a436e5f20,31,31),(0x2a3c4b68d33be,31,43),(0x76807de63d3fa,31,44),(0x7c857739f01ba,31,51),(0xbf9e42cb51c22,31,56),(0x1abda1d2d61cc,32,32),(0x24f06505cac7c,32,33),(0x34a866fb732a,32,41),(0x6ea9a6ba491a,32,49),(0x93f4a5888ed80,32,56),(0x15bceaf030504,33,33),(0x2d75e88c527ac,33,36),(0x478628d4ebd0,33,44),(0x3b04a1dbbf718,33,46),(0xa500f75e9b73e,33,50),(0xfff3d4fd9d96,33,55),(0x9aab4e60008a8,35,54),(0xcec8effe4890,38,43),(0xc1e6a839323e,38,50),(0x42384b9c5827,39,43),(0x26c7ff9affb3,39,54),(0x1940855ba57,40,52),(0x6d74e85bd815,43,43),(0x4daafd228d8bb,44,50),(0x26aad3980022a,45,45),(0x1c2e91f76d762,52,52),(0x4b35265558cea,52,56),(0x43ae745583854,53,54),(0x23c981cec637b,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10750 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10750

namespace W113Vega13.C00.N10754
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10754
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10754.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x21028f96a540058,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x61aa5f75852033a,0x1001010110002,[.raw 2 0x1f775ff 25 0x134020a390a350f33052e052c0821041f021e041602142315]⟩,⟨2,0xa9930835556b6,0x1001010210001,[.raw 2 0x1f77dfd 27 0x134020a390a350f33052e052c0a230820061e0216041428012317]⟩,⟨2,0x36e6034bf6b32c4,0x110101000012,[.raw 2 0x35ddff7 17 0x13302053605340220041a0218020e0a0d]⟩,⟨2,0x3b7cb5f7faaced0,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x260eba066ec77d2,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020139022204]⟩,⟨2,0x1507c58e4fd6fb4,0x211011000011,[.raw 2 0x3d75ff5 8 0x130020139022204]⟩,⟨2,0xf98e3917e9b316,0x1200100111100,[.raw 2 0x1fdf55f 8 0x139022204013002]⟩,⟨2,0x32ae76be14392e,0x110201000111,[.raw 2 0x35fdfd5 23 0x12f02053805340a330531052e052c0220021e06180f13]⟩,⟨2,0xa62d8c488723fc,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x53067adcc2d7dc,0x1001210111000,[.raw 2 0x1f7757f 23 0x53805340a330531052e052c0220021e06180f13012f02]⟩,⟨2,0x28c1bfd79e9d6dc,0x2100100111100,[.raw 2 0x37df55f 8 0x139022204012b02]⟩,⟨2,0x1770931388889e4,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e02012f020704]⟩,⟨2,0x3b6de66f3e1466c,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10754.length) := [(0xb040c1bb4f77408,10,25),(0x6515921e862844,13,22),(0x1eef6f05fc5418,13,32),(0x146c1299293b5b0,13,34),(0xb00b2292cc1e798,13,35),(0x36e232495567fae,13,44),(0x727894bbfe028c,13,51),(0x181e961c9626eec,14,30),(0x33adc885eeaf12c,14,31),(0x30f3a54ac600a70,15,16),(0x1137ef32999e0bc,15,22),(0x13f6357afbad95c,15,26),(0x542dbd7dd1c671c,15,34),(0x62be1baf3fdb6b6,15,46),(0x7973e32f24db406,15,54),(0x15326106aaad6c,16,16),(0xe6f86ef6f51c80,16,32),(0x1bc24177fdfe8,16,33),(0x4a29515b4b28a8,16,49),(0x1d78deb8d86e81a,20,56),(0x22281d8660b74c8,21,32),(0x44ebdcdb8231f68,21,35),(0x32ea91dd30f634e,21,43),(0x16664443698509e,21,56),(0x18f474938f7534e8,22,35),(0x1382a8b7004585da,22,56),(0x4d9d198a9803a44,22,57),(0xde35c23dfb0964,24,24),(0x115df7172e1bc2,24,38),(0xaf0865cfea41c8,24,39),(0x251d91715a932a,24,42),(0x578fdb9711fb6c4,24,46),(0x36e3a339dc6ac9c,24,53),(0x5e3aa2d33965976,24,54),(0x46c9b86a63bf194,25,32),(0xefb25113bae2f6a,25,46),(0x112ef81e6a4f14e0,26,35),(0x2fa4deecb5a7b34,26,44),(0x55d7fc043431350,26,57),(0x17cd532bb9258ce,27,48),(0x722f1bb4c23780,29,29),(0x2aaeeb4d7d6de4,29,49),(0x2292a28a887ec88,30,34),(0x4a29515b4b28a8,30,44),(0x7d6c2950c642dcc,30,51),(0x4fd6af9d55c3686,30,55),(0x216345a27b0c82c,31,34),(0x7b60ad868fef840,31,44),(0x3d42443a89ef024,32,33),(0x159ac3b600bcf4,32,39),(0x1a6eb755b3f2ec,32,40),(0x864e19781e61754,32,43),(0x4647fa1dfd57316,32,44),(0x8f51c885b1136d8,32,46),(0x785a48b011c6d0e,32,57),(0xc94273830d246c0,33,35),(0x5fc2734bcfa626a,33,44),(0x11a46349a72e7d90,33,51),(0x410171eb3029e30,33,55),(0x73a70427fc2b97e,33,57),(0x789cfb0da59f844,34,49),(0x7267d2b4fd9682,35,38),(0xa6090dc25bacaa,35,39),(0x16fbb991326a6b4,35,41),(0x73a9253256d7bc,40,55),(0x2e856af32748b5,41,52),(0xc066c9804e4898,41,55),(0x384e0ccdd9109c,42,52),(0x261551df8ea27b,42,56),(0x1368b45f1d8435e9,43,43),(0x6789911f61c87c8,44,44),(0x1a4a047947cba06,46,49),(0x14bd1dd3457c9aa9,46,56),(0x357eb11c815dd47,46,57),(0x17c9e4ce714ab4b9,50,50),(0xd9b70e3d20b01a1,50,57),(0x27821453b9a7cdb,57,57)]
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
theorem conclusion : AffineWireTree.Solves t10754 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10754

namespace W113Vega13.C00.N10756
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10756
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10756.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x134c8927f708f1deb091a5a,0x2001001010011,[.raw 2 0x3f7ddf5 17 0x13a0205360535052b02180410040f0f0d]⟩,⟨2,0x146069ec853b0eed32a30c,0x1001002010011,[.raw 2 0x1f7fdf5 17 0x13a02053605340220041e0218020e0a0d]⟩,⟨2,0x11ce6f69eff99a39e838b4e,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x25b4c16aa8b6e860ce1a176,0x1001010110002,[.raw 2 0x1f775ff 19 0x13402053a053605350421021f021402100f0f]⟩,⟨2,0x98fd9fe1e48e8b5c36f196,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x1655c1a610da4b6b2f35d46,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x1f525a336eca39c4ff02ba8,0x1001001010012,[.raw 2 0x1f7ddf7 31 0x13a02373955363c352334012a0182220c21321f081a181802162e0f01b419]⟩,⟨2,0x299932457ce654175d463a,0x110201000111,[.raw 2 0x35fdfd5 37 0x12f0202ac3903a93801af3603a93104a62e7d2c0328072606d224641e321d02c0180ac619]⟩,⟨2,0x4810513efab46d2c382e4a,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0x13a9d28be9c6b72e208abc,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020130020204]⟩,⟨2,0x56c82e0db412f124603100,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0xe6258266dd2cf499210132,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e02012f020704]⟩,⟨2,0x96e62ee0c8034a5927cfbc,0x110101000012,[.raw 2 0x35ddff7 17 0x13302053605340220041a0218020e0a0d]⟩,⟨2,0x5abc58db58c4a15da22cf6,0x210101000011,[.raw 2 0x3dddff5 8 0x133020131020204]⟩,⟨2,0x7f27501ea4c13e1155c790,0x110101001112,[.raw 2 0x35ddf57 19 0x53a053605350421021f021402100f0f013402]⟩,⟨2,0x63416355ab2f2b74f7a698,0x110110101102,[.raw 2 0x35d775f 31 0x373955363c352334012a0182220c21321f081a181802162e0f01b419013a02]⟩,⟨2,0x1a0b9d7ebf77a9c76b9754,0x1100101211000,[.raw 2 0x17ddd7f 30 0x373a1936053532310127018c2428230c2002180611021046170139020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10756.length) := [(0x51b1666d385c8e2a7ede10,1,39),(0xbb9ebd48bce400a492b2c8,13,14),(0xeabab12369b3380b8f8a74,13,22),(0x10f1d5d70f82f0d0cd020dc,13,53),(0x11f1040219fff3a98c347d2,13,54),(0x12ffd96f80fdc7ff5315b4,14,14),(0x15a39aafba9ca4f5a2b1c50,14,16),(0xbe7e3a23c0e601850de1ac,14,26),(0xd2c1c634c69f978bed5a6c,14,29),(0x1e25f3f5983475457b93334,14,33),(0x1656fd7f1ce3e31a6d0e894,15,15),(0x886abfff71a8d9911e7de0,15,18),(0xe3f71e37b57860260a50d8,15,22),(0x166a45b27f16d70c33d93e4,15,28),(0x5c4ed5fcfa783f53d7d420,15,29),(0x1d83a0ed871d3124ea326e,15,49),(0x2128140bf67d6149657e58,15,53),(0x11a670f2f5b63cbb004c1de,15,54),(0xf8530cae100790207d37f4,16,16),(0x407a5cbebe7c8edd108cb8,16,22),(0x8d8c7842f62deac6101f94,16,29),(0xb021495e753affcf4a00a8,17,32),(0x13b66a5d49ef8f312d4bea2,17,50),(0x50c94302dafcad3a0927e2,18,49),(0xd250d3b07adf01a268ad30,19,58),(0x82f53f60034174790fb294,21,27),(0x1323a2b05435d55e98ebda4,22,26),(0x78cd30cff6ad068dc59ad0,22,31),(0x5d2db2399851529205ecc8,22,33),(0x245ab32c54cb04e77daab26,22,49),(0x9ca32ac44716bccc4ac318,23,32),(0x15558a69593519732933b24,24,24),(0x580aa4226c15dcd7030e9c,24,38),(0x2242f380677a467d383f14,24,39),(0x370e6efead520b3057def8,24,42),(0x490b78c67cd8da477759c18,24,54),(0x40e97e1e2f4b6460ee16ee6,25,57),(0x1e2337245fcae408d73e1f8,26,32),(0xe750df0c7ba941ef411d04,26,53),(0x1257b7591228537e5c0f338,26,58),(0xeefc230b927b44747c9008,27,32),(0x3f782e225693e3f0bb2f332,27,51),(0x473bf2fbfa2582452282cf0,28,58),(0x1ba1bf4acf1839e850331f0,29,32),(0x11dcc3942469baf36a89638,29,54),(0x136440a4f8b995e8d2491a0,30,32),(0x191199f8084d5743f1b2374,30,53),(0x2742d0054bd0c3ae6983ebe,30,54),(0x6ccf0ad3380d5b921063d0,31,31),(0x50c00d2466a3605520c90,31,39),(0x123c6777ce59c038c934d60,31,54),(0x1f37cc1df1b83daca3dfe08,31,57),(0x189a665a1b29de7093034a,32,38),(0x18c57b60b561bf9fd6d218,32,41),(0x7d0be5cf40de35e9d61d4,33,39),(0x5065477025b1221234449c4,33,54),(0x3293a41e448a4e41a0c9d6,34,38),(0x6f5531256ef89607a046d0,35,41),(0xfe81d6d28c1a577f8b1e4,38,53),(0x56d39f69669f02f32e2b81,38,57),(0x74318a4be54e815c65e04f,38,58),(0x2614f1e54291b891eeb3c8,39,48),(0x1a41d1a5c122ce85c33beb,39,56),(0xdf9c2c4ad298a0fdd87a0,39,57),(0x307b020df9dad4c5433c1a,40,49),(0x5396ce2a46ca31660ed8f6,40,55),(0x2e8b52c292743b724980f3,40,57),(0x14f12a597ed0b36b746d94,41,44),(0x1cb106eda4717d064eab82,41,53),(0x29afe615e4f04eb7de39fa,41,54),(0x3ca0e2e36e61d17691bf93,41,58),(0x54377f48fbed599ee62ccb,42,49),(0x1c8810b62277b27b8b2f17,42,55),(0x6892c691b5b7b6de8bf366,42,57),(0x315456982e82a7da838cf2f,50,50)]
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
theorem conclusion : AffineWireTree.Solves t10756 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10756

namespace W113Vega13.C00.N10757
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10757
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10757.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xddd9ded45f21c878,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x7112c5e896955182,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13802013a02]⟩,⟨2,0x192fd0caa76742e08,0x1001010110002,[.raw 2 0x1f775ff 8 0x13402012f020304]⟩,⟨2,0xb3e03b1ff539dc14,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x8c4282e2245a82fc,0x1001210111000,[.raw 2 0x1f7757f 37 0x2ac3903a93801af3603a93104a62e7d2c0328072606d224641e321d02c0180ac619012f02]⟩,⟨2,0x1328b5cf61b662344,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013a02]⟩,⟨2,0x71c20db1d2d34706,0x110101000012,[.raw 2 0x35ddff7 17 0x13302053605340220041a0218020e0a0d]⟩,⟨2,0x131fff4b4d02ce21c,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x52fced7b2c75e768,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x7106405e6260514e,0x110120101100,[.raw 2 0x35df75f 6 0x13a02013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10757.length) := [(0x13cf7a9b0579f3d78,12,26),(0x822ef7734693910,12,29),(0x6badbba81fe68d7b0,12,33),(0x165bf0d7374d5d818,13,14),(0x5f4557d282af2afc,13,32),(0xb8b90e7beb4b5676,13,43),(0x5af777cfe58998fe,13,44),(0x3eff8434ac006068c,13,46),(0x18564e72f571da34,13,53),(0x43598ea5331a909c,14,16),(0xa2bf86faf3a4a90c,14,26),(0x8a54415955a2106a,14,55),(0x4ff027e67e2097f8,15,34),(0x2d25c77f589092ec8,15,44),(0xb8607a7a9324af76,15,46),(0x2cb333704ea4b48d6,15,52),(0xa666c12ad728dd06,15,53),(0x7fb1a4d5e465d2d2,15,54),(0x8a6fdbeb7d8a421c,16,16),(0x3b27055c2602562c,16,22),(0x56629ac2e493a6fc,16,47),(0xfd22e4ea59e88ce6,16,53),(0x5cf4c0e25ff11860,16,54),(0x56895da113eb0f68,16,58),(0x7bc47a3c9edd7b34,17,32),(0x179eefed5516342c,19,32),(0x18bf37e1e424a2130,20,36),(0xe0ab8b7dafdf5260,21,24),(0x4bf47319b22cd268,21,50),(0x21467042240bbda62,21,55),(0x3080322e518c3c55c,21,56),(0x2e778727d056eb1d8,22,35),(0xe5cb141c942d6e20,22,50),(0x2f1f31e9f8702b5de,22,56),(0x1dddf5e8bc74826,24,38),(0xb47db09de48baf4,24,39),(0x18a1ff4f4197126,24,42),(0x25f27d6e5435e9d44,24,43),(0x5dc77dde6fba12cea,24,46),(0x1b7c03af935959164,24,53),(0x96d6ac007b2cb268,25,32),(0x29746ffec17ebaae4,25,44),(0x347c553aae3884752,25,46),(0x2121ca96e5c00437c,25,53),(0x8ff74048106dca70,26,32),(0x1852f7d6e4d848b24,26,35),(0x134766018ae790dba,26,43),(0x3d582fc54b1ac806,26,54),(0x3b6690a12a78afac,27,51),(0x4188ef1307bb75a0,28,35),(0xd5021b63a81fed80,29,32),(0x1e8a426fb692870ac,29,43),(0x34da607c355bc22fa,29,51),(0x1ae8c6b5518f66336,29,52),(0xaff9645ad4960f54,30,43),(0x4d12303a5b7bbcf2,30,51),(0x6e830d0c2ed4f164,30,57),(0x208ae3214abbcdcf2,31,44),(0x583a3ed9c056398c,32,32),(0xcc27d408a9d69e4c,32,33),(0x26cb6aed8c87d62,32,38),(0x2ec5c059089a3ab0,33,33),(0x5cc01eaacf6ab066,33,44),(0x25324c1989ac19f26,33,50),(0x2641f21f141a0dc76,33,54),(0x1893c179a7f640a8,35,40),(0xc1908a96ebe587b0,35,41),(0x194ee7a9f6bf88e,39,43),(0x11ec1c4ce8648189,39,57),(0x1274dc33835ff7be7,43,49),(0x939d1767cd9d6cfa,44,44),(0xf79ef441a34900f,44,49),(0x36a4291d7c3efcf8b,46,46),(0x5358787e7903d2658,46,50),(0xbd727a6ef020118e4,46,56),(0x4615219265e073343,50,50),(0x3a2e89ff38c640b6e,50,55),(0x253dd9d445b36ed7a,53,56),(0xc1c8ac0a2b8ef2f3,53,57),(0x1f732524aebb5e8bc,54,55),(0x2eae52229ad21b56c,54,57),(0xe26a36802f343432,57,58)]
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
theorem conclusion : AffineWireTree.Solves t10757 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10757

namespace W113Vega13.C00.N10758
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10758
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10758.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4a7af382fb7c6,0x1001010210011,[.raw 2 0x1f77df5 10 0x1340201040138020604]⟩,⟨2,0x483c1a1486f94,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0xc642afa285740,0x1001010110002,[.raw 2 0x1f775ff 8 0x13402012f020304]⟩,⟨2,0x13b1c5be789d8c,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0xf7f817864ffe,0x110201000111,[.raw 2 0x35fdfd5 17 0x12f020a330531052c0220021906180a0d]⟩,⟨2,0x8552592ca6f24,0x120100111100,[.raw 2 0x37df55f 8 0x138020404012b02]⟩,⟨2,0x30f81dafa1c48,0x1201011010011,[.raw 2 0x1f75df5 8 0x132020704013802]⟩,⟨2,0x2b9575e3b1f66,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020138020404]⟩,⟨2,0xf8f83d5aba02,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020138020704]⟩,⟨2,0x383c3d29af912,0x1001210111000,[.raw 2 0x1f7757f 17 0xa330531052c0220021906180a0d012f02]⟩,⟨2,0x22fca77f42c66,0x110101001102,[.raw 2 0x35ddf5f 10 0x1360202040134020104]⟩,⟨2,0x9539d60c106e2,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x1a7f269fc4e46,0x110100201100,[.raw 2 0x35dff5f 22 0x13802012a01290128012701261421141a461901af11]⟩,⟨2,0x3d0a60bea8df2,0x110101201100,[.raw 2 0x35ddf5f 10 0x1380206040134020104]⟩,⟨2,0x9c023e337459e,0x210100101100,[.raw 2 0x3ddf75f 8 0x138020132020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10758.length) := [(0xa48aec59c4a34,12,26),(0x2bae54aaff8c4,12,33),(0x69ae01b763ea4,13,14),(0x7a1f62c77b34,13,29),(0x1c0a45523058,13,39),(0x213bc66c7a7300,13,44),(0x2ba45ef22a10e,13,47),(0x21d2394eb0c1e4,13,50),(0x1257dbbbee90b6,13,51),(0x52b357bae8acc,13,53),(0x1c24f27cf1e1fe,13,54),(0x215ad10117e35c,13,56),(0x1f0b7afe8264c,14,14),(0x4b14e05061fa4,14,24),(0x1eff02f0c9ffc,14,30),(0x98db2b104d558,14,31),(0x4d9cb37c45fbe,14,44),(0x4d9cb37c45fbe,14,50),(0x2a48d05ddbf4c,15,26),(0xb364f2a659e8c,15,44),(0x65c83f2a13ece,15,49),(0x6e7cae248c9e8,16,32),(0x32ff5fdee5c70,17,24),(0x4dcd932c5a20a,17,50),(0x6c8115211ea9a,20,50),(0x3286851635bac,22,25),(0x3d8e203e0fdb2,24,38),(0x9b44f794bd50,24,39),(0xaf8564a768d3a,24,44),(0xece3c294ca8,24,50),(0x1c07638c838eee,24,54),(0x36391e7c6ad74,25,29),(0xdfbfdbcdeda0,25,33),(0x5fbfd8cb07b8e,25,44),(0x1d4c5564f303e0,25,46),(0x66249449c377c,25,51),(0xcdda75efd121e,25,53),(0x13c3403fc6a24,25,55),(0xbf289fa5a959c,26,35),(0x15a62069e35518,26,36),(0x4d9cb37c45fbe,26,44),(0x6e7cae248c9e8,29,32),(0x4d9cb37c45fbe,29,43),(0x92af6da46a32,31,39),(0x1545a02df5d020,31,43),(0x166ad1a255f8d0,31,44),(0x11467a3f87d3b6,31,51),(0x1757a56114cc4,31,54),(0x343a1283ef8ba8,31,56),(0xedf7ee6ef6a98,32,32),(0x33ecb56190e,32,39),(0xb406485d6072,32,40),(0x50d63ef473a6,32,42),(0x1e58de897b8e94,32,56),(0x70a4f5a52843c,33,33),(0x9fe229a9284d8,33,36),(0xa15c224af18,33,39),(0x8931d07e1f37e,33,43),(0x8efad9005f42,33,46),(0x334033df01edd0,33,50),(0x1ab76eb38f3d94,33,54),(0x3149a1987bc1e,38,43),(0x2c98b63e22033,38,50),(0x1495d897fb503,39,43),(0x9bc2347dea5a,39,50),(0x4cc0c4e3eb568,43,43)]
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
theorem conclusion : AffineWireTree.Solves t10758 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10758

namespace W113Vega13.C00.N10759
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10759
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10759.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xb93d700bc70cffb4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x2dd637d968264b73c,0x1001010110002,[.raw 2 0x1f775ff 23 0x134020537143605350533142f052c01270e21081a3713]⟩,⟨2,0x191027db4a8f75d40,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020404013002]⟩,⟨2,0x82bc34ea67fc653c,0x111021010011,[.raw 2 0x357ddf5 8 0x130020404013702]⟩,⟨2,0xf64e2948f5b6e4d0,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013702]⟩,⟨2,0x111963628d0897498,0x110201010011,[.raw 2 0x35fddf5 25 0x133020404323719350f2e192c01270a1b1818041404126e13]⟩,⟨2,0x2783510749d5f04f2,0x1001010101102,[.raw 2 0x1f7775f 25 0xa3705360a3505340a2c0220041a0218020e14130133020404]⟩,⟨2,0x6b71f4c21f5c0df6,0x111021000011,[.raw 2 0x357dff5 8 0x130020137020404]⟩,⟨2,0x1489fbebe38e2b96a,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x18a2a3afaaf074ac8,0x2000110101100,[.raw 2 0x3fd775f 8 0x137020132020a04]⟩,⟨2,0xf417946ea1ebcf0c,0x110201000111,[.raw 2 0x35fdfd5 21 0x12f0205310a300a2e052c14240220021906181411]⟩,⟨2,0x8501694885d03c12,0x2101001010011,[.raw 2 0x377ddf5 8 0x132020137020a04]⟩,⟨2,0x25ee58ffe145b16a,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x72d9524a3c63554a,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0x1135de6be15ac78e0,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x10662b074deda0f08,0x110101201100,[.raw 2 0x35ddf5f 36 0x4bf3705d53604bf3503a933062a31271e2107f2201e1e0284161e1318e7170134020104]⟩,⟨2,0x45392ef7e698b198,0x2010110101100,[.raw 2 0x3dd775f 8 0x137020a04013202]⟩,⟨2,0x357c095bedcf0b8,0x1011010001012,[.raw 2 0x1d77f77 10 0x12c0201350224020406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10759.length) := [(0x8e4749a0736028e4,13,14),(0x1f948fece41fc4584,13,22),(0xc224a43b02f523104,13,35),(0xc93e0136670e8fde,13,44),(0xa4145335a7d1d899a,13,50),(0x3a26a9f74cc330234,13,52),(0x11556008ec51042ce,13,53),(0x7aa9ae6a9e25aa5f4,13,54),(0x1729884c4a151e2e8,14,16),(0x2adcd519d8ff06224,14,26),(0x12b845c718cf65954,14,30),(0x128b55edde9298948,14,32),(0x7d5c560e44b3b6cc,14,33),(0xaa74fd6543dfb8ce,14,55),(0x1e8344c6a3c0d8200,15,32),(0x87d15167789f32d0,15,33),(0xd393e06bd069a99a,15,44),(0x3f4fe22e8ceba6cf8,15,55),(0xa629f1a62dc99470,16,33),(0x14871ef3b7d33b6d0,16,35),(0x440b958367c96f24,16,50),(0x1cf304308b3724fc,17,32),(0x8248b008762a74f8,17,44),(0x3a90c1d1be2710e2,17,49),(0x1b3689167ae84184e,17,50),(0x23f9e8fbfafca7f7c,18,32),(0x44c3b710ae5068,18,49),(0x1fc59884e97710d8e,20,43),(0x73e549b2fae90cf0,20,55),(0x2a26c52672b1a4eb0,22,55),(0x5f41499e1b77deec,24,24),(0x360db4c7b4816c70,24,38),(0xa9c700cc980b1b74c,24,46),(0x228982b98a512b714,24,53),(0x2056346b902a59b70,25,29),(0x16557968fbb5f3e72,25,44),(0x5dfb69cc2a2fd2cce,25,46),(0x55f79ee92ac65674,25,52),(0x30cfe597eb90572d4,25,53),(0x6340aaa286c6141c,26,32),(0x18082f1f0fd94aa57c,26,35),(0x1235042ab46e2f0a6,26,44),(0x1af993504c88ddec4,26,50),(0x4b852fa5770ad404,26,54),(0x968b1d8884b5226f8,26,55),(0xb61390a61bbe034,27,32),(0x26843dd8183e9ecc,27,55),(0x5d5eba7e337259b10,31,44),(0x11e94410765a17a3c,31,55),(0x3967ad0b6d890c24,32,39),(0x7a149f8640b57d2,32,40),(0xf507ce22746a63fc,32,49),(0x9faecd1b3f036e18,33,33),(0x138a360eea0f4940e,33,44),(0x6c9186df42449c2f8,33,50),(0x3c845cb6f2838fa94,33,54),(0x13cf3c67394934a36,35,39),(0x136cedebaa884df12,35,40),(0x8bbfe590dd1378fc,38,43),(0x226f8806582e644,38,44),(0xb91e26296ce1ae22,38,55),(0x23d5913d05f7a455,39,43),(0x8b1d1bbec7bcdf5,39,44),(0x647c557d6a45c3a6,39,48),(0x43f9e26710e28df2,39,50),(0x3f30e9fbe89297c4,39,55),(0x149c2c6bb4ccaf6d,40,44),(0x5752062150f59701,42,48),(0x282a047663738a8ba,48,53),(0x15b17191cbe8f6d5a,50,50)]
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
theorem conclusion : AffineWireTree.Solves t10759 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10759

namespace W113Vega13.C00.N10761
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10761
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10761.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x46e948c1544ea,0x1001210111000,[.raw 2 0x1f7757f 23 0x53505340533053105300a2e021e061802171913012f02]⟩,⟨2,0x104e3a29066e02,0x1001010110002,[.raw 2 0x1f775ff 8 0x13402012f020304]⟩,⟨2,0x18b71b8258354,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x3788820a1e712,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020130020204]⟩,⟨2,0x14f3fb781ac78,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x39bdb2c1bf060,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0x54f78002b7736,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x1d9bb548d9f4c,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x21bd0db24683a,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x2c82b5018c056,0x102001010011,[.raw 2 0x37fddf5 17 0x136020a33052c0a2302200618020e050d]⟩,⟨2,0x299daab05bd86,0x101001020011,[.raw 2 0x377dff5 23 0x1360205350534052b0a24042002180216020f0a020f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10761.length) := [(0x52a534cf7aafc,2,17),(0x11cc2003fbf468,2,33),(0x1d540a35ed633a,6,44),(0x2331df536b84b0,12,18),(0xa453082c0ccc0,12,31),(0x24ae06f2e78738,12,33),(0xef451fbe604e2,12,45),(0x2aface0e767030,13,35),(0x485e4e50acc40,14,14),(0x2ee32a75c0d50,14,16),(0x4e883fd9c99f0,14,20),(0x66b77a3c6fb94,14,21),(0x2a3c2f1063594,14,26),(0xe95f30bac8274,14,32),(0x1a4590f372fe,14,39),(0x11181ef8b51464,14,53),(0x643ea3327c754,14,54),(0x36016be777ca6,15,54),(0x1735885466d2c,16,54),(0xd750ef3cc3aa6,17,53),(0xb6fb0336e1d84,20,24),(0x4a864c0b18bc8,20,52),(0x2946b13631198,21,24),(0x37d44fc6aee44,21,32),(0xd0ba50335c684,21,35),(0x9965adc130cbe,21,48),(0x2e5020f6dc6c,22,32),(0xa6f9acfbb088,22,36),(0x17e44978e92d12,22,52),(0x1ad75ec1d100a8,22,53),(0xcee1d8440e934,22,54),(0x2db90d2a8a638,23,44),(0x7dc4eb35863c0,24,24),(0x9cdffc2c1f8c,24,39),(0xb1de320303a1e,24,43),(0x4f1c0268c574e,24,46),(0xb1b6b58a6ed86,24,51),(0x466b3eae0e0d0,25,35),(0x2ce655d0695ca6,25,46),(0x8d7c2599c9270,25,47),(0x89a96947a14e4,27,43),(0x21ee67fe6bfb72,27,51),(0x4a864c0b18bc8,28,52),(0x2f6cef54378d8,29,32),(0x46048165bf118,29,52),(0x4d36f43bde9d2,29,54),(0x255cf0546b60f4,30,35),(0x47f357c58f194,30,51),(0x11a90231485880,31,44),(0x4b1e349da105a,31,51),(0xc04deb7425354,32,33),(0x2514092bdd618,32,44),(0x371f05e11ee1b8,32,46),(0x4bc7e951e4e50,32,50),(0x841774440b5b4,32,53),(0x1c202eecb6e3e,33,47),(0x1cd302c7c94fa,34,54),(0x118b2b480e170,35,38),(0x35d2d726cf580,35,41),(0x35b67fbf5de56,35,42),(0x2aa28ff6836,38,44),(0x1264aa7466c1b,38,46),(0x1b00d7f1d154e,38,51),(0x183e65556f1a3,38,52),(0xe87a4958075b,41,52),(0x99532b8092a7,42,52),(0x7c69fc940673,42,54),(0x16bd86b36305cf,43,46),(0x23530908f74ecd,44,50),(0x102c060f04ce8b,44,53),(0x11d3dac4bad5ae,46,53),(0x2bca1122d8688b,46,54),(0x48b492eda221,47,53),(0x42a84eddfaf6ba,47,54),(0xdf4592287d6c4,50,50),(0x26d649883665ae,50,54),(0x643207f769e002,51,53)]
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
theorem conclusion : AffineWireTree.Solves t10761 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10761

namespace W113Vega13.C00.N10762
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10762
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10762.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x913d81d8e8,0x1001210111000,[.raw 2 0x1f7757f 23 0x53505340533053105300a2e021e061802171913012f02]⟩,⟨2,0x209341a558,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0xf002e68150,0x1001010110002,[.raw 2 0x1f775ff 8 0x13402012f020304]⟩,⟨2,0x7ebd64c80,0x110201000111,[.raw 2 0x35fdfd5 23 0x12f02053505340533053105300a2e021e061802171913]⟩,⟨2,0x2c5e1450e4,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x964607cc8c,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x50ef6b4afa,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x80b44c,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020130020204]⟩,⟨2,0x5388d9cb8c,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10762.length) := [(0x105d75779d8,1,14),(0x11b9d91820,2,21),(0x103fec7d168,2,25),(0x1dbd48bc87c,2,32),(0x1454754fd98,2,33),(0x6acef0eb864,3,50),(0xcc599f53078,4,51),(0x4242e6858e8,6,44),(0x1eefa76a9a4,7,35),(0x36347a54e4a,7,46),(0x65ad1b86e1a,7,51),(0x4a6843ba4,9,25),(0x66a6411bb4,14,14),(0xc0904d010,14,24),(0x4dcf460f00,14,25),(0x6feffa8840,14,26),(0x75d4623d98,14,29),(0x2d5ea3b8900,14,35),(0x77ef7360ba,14,48),(0x210a92450c,14,50),(0x12847a72982,14,53),(0x40252665ac8,15,35),(0x7ddf976e6,17,53),(0x9d2027b39e,18,50),(0x527bf06cca,18,53),(0x23132440c,20,24),(0x8056b7f62a,21,48),(0x176a05f0ce0,22,52),(0x15961cdaf62,22,53),(0x169e2525980,24,24),(0x423c823f420,24,35),(0x1595e9d78,24,39),(0x247928d7080,24,43),(0xce9a5d9f9e,24,46),(0x5875ec4a5c8,25,35),(0x560de0f2c08,25,46),(0x1850c5e4b00,25,47),(0xdabf6a7328,26,35),(0x5e5c6996e0,27,35),(0x27b6eb3a92,28,52),(0x2400462c64,28,53),(0x1cfb0f4c8c,29,32),(0x2400462c64,29,48),(0x8398533a74,29,52),(0x3159194f80,30,35),(0x1b5daf9afb0,31,44),(0x9a932100f6,31,54),(0x791f872d74,32,32),(0x57dd4e23ac,32,33),(0x1cd210412e0,32,35),(0xc2862f2580,32,43),(0x16a72398ff4,32,44),(0x1a69963b028,32,46),(0x1132b09b02a,32,47),(0x1efb0ef286e,32,50),(0x22201df528,32,53),(0x7fd323d0d6,33,50),(0xa0a4365dad6,35,48),(0x1447b770252,35,52),(0x223bcf61148,36,44),(0x12debd8f30,38,52),(0x1818ea2b0f,39,48),(0x41fd7557a,39,52),(0xc005edef0,40,52),(0xe7363b60a0,43,48),(0x4a9afba696,44,45),(0x2bc7be4eb4,44,49),(0x9b4087395e,44,50),(0xf2e0584615,44,52),(0xd8ecf80ee2,44,53),(0x12ef1b53ea4,45,50),(0x1b961d9a2e4,46,48),(0x1fff033fd19,46,53),(0x36c3acecd5,47,53),(0x1d3199dc27f,48,51),(0x2305ff9fdd5,48,52),(0x1e64f75ddc0,49,54),(0x1e2354908fe,50,50)]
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
theorem conclusion : AffineWireTree.Solves t10762 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10762

namespace W113Vega13.C00.N10766
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10766
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10766.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x191a16a278737fd8e76,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0xa375dab9f04596f6c,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x1313fa4c56455aed702,0x120101011100,[.raw 2 0x37ddd5f 8 0x13702012b022204]⟩,⟨2,0x3649bdcedb4eee1b92,0x110201000111,[.raw 2 0x35fdfd5 21 0x12f0205310a300a2e052c14240220021906181411]⟩,⟨2,0x6d05189cf7096eaf6e,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0x83910851a79e67980,0x110101000012,[.raw 2 0x35ddff7 8 0x13302012d020204]⟩,⟨2,0xc177aed49cd0cbc238,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0xbe8e2c3b6ea2f2e43a,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x1a1d12a3703c389ff52,0x210101000011,[.raw 2 0x3dddff5 8 0x133020131020204]⟩,⟨2,0xa7b73076f69e28ac8,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x11d58f06dce4bdcae8,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x277e856717a330d00c,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020137022204]⟩,⟨2,0x7cd8397d72244f5ee6,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013402]⟩,⟨2,0x14f5e4cfee4be99841c,0x120100111100,[.raw 2 0x37df55f 8 0x137022204012b02]⟩,⟨2,0x2a64236c713239d192,0x1021010100011,[.raw 2 0x1f777f5 8 0x12b022204013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10766.length) := [(0x233e856b9f2a71bae5e,12,44),(0x2bb7915b16458582b30,13,49),(0x436964ff9ec3d8977b0,13,51),(0x56a31ca5711457dc1c,14,14),(0xd48672eb4551fddf4,14,16),(0x3bbbec9e339e9385a,14,39),(0x25779a861239917898,14,42),(0x798b03d81a6d51841c,14,43),(0x290a5e6f779e8fed188,14,44),(0x4d742d15d56ed88d24,15,31),(0x5d89dc67f62fd1fa50,16,31),(0x18660786f533dffe8b6,16,52),(0x10f01e2405fd9ffd4a4,18,36),(0x5dc90c6766547df2bc,18,50),(0xcf8f7db0014f0ab1e8,19,55),(0x42fa26efeb4fcbab7c,22,31),(0x1178326c48877229c4c,22,35),(0x27a4b227cae526b355c,22,36),(0xd806c57dfbe203df8a,22,49),(0x2bfc2544ed9b62cc74,23,44),(0x41b65ff54fcd8f6050,23,51),(0x64b17caeeb2b702e36,23,54),(0x373f0602a8beb98364,23,55),(0x172ce30a2b752f254e4,24,24),(0x26064219c6d26e94a2,24,38),(0x97eef0e7852b6da7a,24,39),(0x8dafef403a92f9a44,24,42),(0x5c4571fce39b817e0c,25,29),(0x5a818d351b26ddca374,25,46),(0x31990e4bf564a885fbc,25,51),(0x176751d24a45d2ea9c0,25,52),(0xfe6ec5cfd3d8813e54,25,54),(0x72b7a072fb2e6a2946,25,55),(0x988c490adc57401984c,26,35),(0x1d1fe8ce18aed296888,26,49),(0x11476d67f8b73ffab6e,26,50),(0x361d4ac313316de2f0,26,55),(0x91fd134d268fd53428,27,48),(0xc9f3dc7ab432ba7fce,27,51),(0x123fa269a4d1faa6850,28,36),(0x213501f4c2d4cfaae2,28,49),(0x3108fcda11c88e0ac2,28,55),(0x2efc2f6b32123428a58,30,35),(0x16c5df4ce0c2f03f89e,30,55),(0x2aef0182514685ee24,31,33),(0x2fa412e2e0bc6401f20,31,34),(0x5e2086b217b7683734,31,35),(0xeb4d99a1d06b1e04e6,31,44),(0xa1e199ba6f4e6d8018,31,51),(0x4a483f59cb25a9363ba,31,53),(0x2cd078eda0d0cf43414,32,49),(0x585e95aca320ea63b08,33,35),(0x95eb9c3d1612d9c460,33,36),(0x2fa498de719049f6234,33,49),(0x1acf962b99f49adb87e,33,50),(0x293d283636600a6c970,33,51),(0x44b26880a567942e4ba,33,55),(0x5c163e100ccd61c872,35,39),(0x431854e29d52dc84bc,35,40),(0xd7af6ee24a4e861070,35,41),(0x258a98013008116f26,36,39),(0x7659d4ccda49f42a96,38,46),(0xb19c752883517dbd9,38,49),(0xa7f75e41c6d8747622,38,51),(0x14ccc000afea3d7ed5,39,43),(0x9e41e21292a57cad,40,44),(0xd50b76ee6079c79f5,40,45),(0xcfbe92e2dfdc1346e,40,49),(0xb9eeef0ffd5fe84c2,41,49),(0x4914b68b6bfc305734,41,55),(0xf2133a8733a104dd9,42,48),(0xd5da43c64ab4ba7269,43,44),(0x310ed2584a44be8ec08,44,45),(0x33314408c427e1b3b4a,48,54),(0x29f905974848e03520b,49,53),(0x2fb506466afbb17afa5,50,50)]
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
theorem conclusion : AffineWireTree.Solves t10766 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10766

namespace W113Vega13.C00.N10767
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10767
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10767.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1ab1b5192e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x5e764b80b4,0x1001010110021,[.raw 2 0x1f775fd 8 0x137020404013402]⟩,⟨2,0x21fff1ebce,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩,⟨2,0x85b830aa6e,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0xc6a8fb580,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x224e2ef5f2,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0x4e0f43c86e,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,0x2750a28416,0x1001210111000,[.raw 2 0x1f7757f 21 0x5310a300a2e052c14240220021906181411012f02]⟩,⟨2,0x166da6396,0x110101011120,[.raw 2 0x35ddd5f 8 0x134020404013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10767.length) := [(0x37cade9be48,2,55),(0x2da066be3a,4,55),(0x449abfdf90,6,46),(0x11bed366dc0,6,53),(0x8186ee75278,7,34),(0x30397c24802,7,54),(0x1d95a432b84,7,55),(0x630ebc1774,12,24),(0x47e46a654,12,32),(0x40868a20ca,12,50),(0x8ad050e00,12,52),(0xf4b47de160,13,35),(0x1fb58a709fe,13,51),(0x248786f654,14,15),(0x2438798400,14,35),(0x35e78ab412,14,44),(0x5156ede944,14,49),(0xe2aef3e0b2,14,52),(0x8b13e5e842,14,53),(0x5297bb0b4,15,31),(0xac3c93bf28,15,35),(0xaac3c220ea,15,45),(0x71df84d7f2,15,52),(0x38ad4ac82a,17,50),(0x319130a378,21,50),(0x2a307f7fd8,23,50),(0x4f9583bb2c,24,24),(0xe4cc77040,24,25),(0x119a2e4eadc,24,36),(0x4bd41708b6,24,43),(0x4b587e1230,24,44),(0x250ccd6a8c,24,45),(0x89673c7b66,24,46),(0xa4fea36b2,24,49),(0x353434f878,25,34),(0x14d61b91d60,25,46),(0x4a3e601a2a,25,53),(0x250ccd6a8c,25,54),(0xb8b3ba2a18,25,55),(0x2438798400,26,36),(0x161ebb22de,26,50),(0x132dfb7cb0,31,34),(0x1002ede4f7a,31,44),(0x6dea492142,31,51),(0x485d669f18,31,54),(0x3500b92154,32,32),(0x39899d5130,32,36),(0x8e200c12c,32,38),(0x857d42b36,32,40),(0xbd73e5f3d6,32,43),(0xd15717fdf8,32,49),(0x7bc0f97e00,32,50),(0xf7372e5e26,32,51),(0x162e2368ecc,33,36),(0x123e5b956e,33,49),(0xa14a7f6908,33,50),(0x81644aaffc,35,53),(0x249ab2b48ae,36,44),(0x113c82d5ed8,36,52),(0x1744f871ad,38,43),(0xcdd541444,38,50),(0x5c13e91e60,43,53),(0x358e149af6,44,44),(0xda0cd6b7cb,44,49),(0x58497f035e,44,52),(0x1d192a57921,45,50),(0x261bacb900d,45,53),(0x37702a7734,46,50),(0x104925093f2,48,53),(0x4281423696,49,49),(0x319a97ac0e,49,52),(0xc5d7eb7e20,49,53),(0xc76ca0864f,50,50),(0xd715f9c0d,50,53),(0x20a9723a48,51,53),(0x5143a5229e,53,55)]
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
theorem conclusion : AffineWireTree.Solves t10767 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10767

namespace W113Vega13.C00.N10769
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10769
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10769.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x3024b,0x1001210111000,[.raw 2 0x1f7757f 30 0x233619355f3319310f2e192c0a2b02285a23061e06195218019619012f02]⟩,⟨2,0x37479,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x4b4b4,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x24b14,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,76941,0x110201000111,[.raw 2 0x35fdfd5 30 0x12f02233619355f3319310f2e192c0a2b02285a23061e06195218019619]⟩,⟨2,40742,0x1011011000021,[.raw 2 0x1d75ffd 10 0x12b0201360222020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10769.length) := [(3048,0,0),(5144,0,1),(4893,0,2),(5542,0,3),(5749,0,4),(5443,0,5),(5185,0,6),(5098,0,7),(5429,0,8),(5482,0,9),(4762,0,10),(4525,0,11),(5346,0,12),(2335,1,1),(4835,1,2),(5398,1,3),(4877,1,4),(5554,1,5),(4993,1,6),(6106,1,7),(5542,1,8),(5608,1,9),(5320,1,10),(4857,1,11),(5516,1,12),(2635,2,2),(5901,2,3),(4992,2,4),(6085,2,5),(5066,2,6),(5417,2,7),(6081,2,8),(4149,2,9),(5429,2,10),(5528,2,11),(0xb4ef6,2,12),(0xe63643,2,36),(0x24f3b0,2,43),(0x105df7,2,44),(0x17bc64,2,50),(0x1fd002,2,51),(0x537cc,2,52),(1934,3,3),(4597,3,4),(4854,3,5),(6374,3,6),(5104,3,7),(4881,3,8),(6628,3,9),(5014,3,10),(5607,3,11),(5779,3,12),(0x15f1b7,3,53),(2148,4,4),(4646,4,5),(6333,4,6),(5425,4,7),(4667,4,8),(6777,4,9),(5275,4,10),(5760,4,11),(5721,4,12),(2431,5,5),(6474,5,6),(4765,5,7),(4850,5,8),(5812,5,9),(5093,5,10),(5745,5,11),(5352,5,12),(0xcdc15,5,35),(1821,6,6),(5798,6,7),(6474,6,8),(4143,6,9),(4607,6,10),(3932,6,11),(5303,6,12),(2300,7,7),(4770,7,8),(4738,7,9),(6308,7,10),(6651,7,11),(0x11afbe,7,12),(0xd0791,7,34),(0x4348a1,7,44),(0x12ebb0,7,46),(2425,8,8),(5806,8,9),(5082,8,10),(5742,8,11),(5350,8,12),(1513,9,9),(6431,9,10),(5908,9,11),(4039,9,12),(2477,10,10),(4569,10,11),(6273,10,12),(1906,11,11),(6562,11,12),(0x14fcda,11,35),(0x38827,11,53),(2174,12,12),(0x73481,12,25),(0x1cd1f6,12,45),(0x233880,12,54),(0x1878e2,13,35),(0x12e469,14,34),(0xaca4c,14,35),(23323,14,44),(0xa5766,14,47),(84027,14,48),(0x19075,14,52),(0x79640,14,53),(6160,15,31),(89950,15,43),(0x559a6,18,35),(0x8c9d1,22,35),(80896,22,36),(0x3c78e,24,24),(0x34940,24,44),(0x19a93,25,44),(0x1d3cc8,25,46),(0x35cc0,25,51),(43458,26,35),(0x5cfa9,27,36),(0x4da5b,28,35),(67852,28,53),(0x1bace,29,36),(0x92e6e,30,35),(0x139d3e,31,35),(15547,31,53),(0x4502e,32,35),(0x10e36b,32,36),(98582,32,44),(0x2972e,32,50),(99331,32,53),(57581,32,54),(29902,32,55),(0x1d6112,33,35),(0x6be6e,33,36),(0x419acf,34,36),(0x418d2,34,55),(98952,35,42),(0x57ef0d,36,44),(0x383d0,36,47),(0x1afac,36,55),(33672,43,50),(9011,43,54),(0x1c76b,44,53),(0x1c071,44,54),(0xd3a1b,46,54),(0xb10d7,46,55),(0x278012,47,54),(35782,47,55),(0x17916c,48,53),(65291,49,53),(0x7c431,51,54),(0x327b00,51,55),(54676,52,53),(0x212e4,52,55),(0x18c2c,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(241,![3,-12,0,40,15,-15,16,-6,-15,-5,-8,-1,39]),(166,![40,14,0,-5,23,5,10,-35,5,-10,-20,-17,-15]),(150,![7,14,9,-24,-24,-30,40,-20,-30,38,-3,29,1]),(242,![29,40,0,-32,-6,12,-16,-15,12,-21,-17,6,-34]),(92,![8,11,-3,-17,-8,-29,24,-11,-29,18,32,40,-11]),(233,![16,20,15,-25,22,-17,0,-3,-17,40,-22,-32,28]),(2061,![7,1,-1,-40,-18,10,10,2,10,3,6,1,-14]),(763,![22,29,-3,0,33,3,1,-40,3,-40,12,11,-35]),(588,![24,21,-16,-20,20,-37,9,-8,-37,40,13,2,14]),(1518,![10,22,0,-40,-14,13,-1,-1,13,-16,11,-6,-36]),(33,![17,14,0,-22,-8,-38,40,-18,-38,28,26,33,1])]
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
theorem conclusion : AffineWireTree.Solves t10769 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10769

namespace W113Vega13.C00.N10770
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10770
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10770.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1e4d13686ea0ef808,0x1001010200011,[.raw 2 0x1f77ff5 26 0x1370133012d06012a012901280127012614214620141a01af11]⟩,⟨2,0x25bf819141ae9d2c8,0x1001210111000,[.raw 2 0x1f7757f 27 0xa370f3605350f330a2c01280a230a220220021912182817012f02]⟩,⟨2,0x4392181b1f6822f70,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0xc965382c08828c78,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0x2b20068433204bcc,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x11256a615bcf2440,0x1001010100021,[.raw 2 0x1f777fd 26 0x1370133012d064b374b364b3519340227032650211e2001e111]⟩,⟨2,0xa56296d2421f2d00,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0xa4da1303453e2b34,0x110101011120,[.raw 2 0x35ddd5f 26 0x4b374b364b3519340227032650211e2001e11101370133012d06]⟩,⟨2,0x2f75aeb8221590cc,0x110101211001,[.raw 2 0x35ddd7d 15 0x1e33052d01280c200a1a1e0b013702]⟩,⟨2,0x27960b704ef819c28,0x110101211100,[.raw 2 0x35ddd5f 26 0x12a012901280127012614214620141a01af1101370133012d06]⟩,⟨2,0x43fc791b7abca620,0x1001010110021,[.raw 2 0x1f775fd 12 0x1370133012d020408013402]⟩,⟨2,0x855bdbab8780a364,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020130020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10770.length) := [(0x62c40bc0172421d8,12,38),(0x1218bd518dcddc0e8,13,14),(0xa164fcae75f326d48,13,35),(0x8ff8d07e944db9a0,13,49),(0x9ee58d4f7425fd138,13,51),(0x66fe79121e38f40,14,15),(0xf95c6599791acab0,14,16),(0x176743a996e53b438,14,29),(0x41c076a57c1c59680,14,32),(0x4f414712f18227cb4,14,44),(0x4ad557fe0f106071c,14,49),(0x64affdceacc23368,14,53),(0x110b8b74c67876bf0,15,31),(0xa4c004ea477c88,15,32),(0x43906a520ebc37a18,15,35),(0x68be544f530517e30,15,44),(0x283ac49ad636f8ace,15,45),(0x4aa70a706765f25c4,15,54),(0x1143a762a079a8958,16,35),(0x5539b947e05a51bb0,17,36),(0x13440f47287f4a1b4,17,50),(0x1266fd1afe8767950,18,45),(0x2c49a25b717267b22,20,45),(0x803ea2c70f9d65060,22,36),(0x1597014fe60b87494,22,45),(0x7837a825671d137c,22,54),(0xf4d80dbb471ef978,23,50),(0x41ad0b951fe47a27c,23,53),(0x27e92bb867d797408,24,24),(0x1fecbafad23d22160,24,36),(0x1f37281481a15da38,24,46),(0xc86b217da94ccbe58,25,46),(0x3ded7b1a648fd80cc,25,51),(0x37efcc661659b788,25,53),(0x592da4bc240d69f0,25,55),(0x61dd331981394dd78,26,35),(0x4ebb6fe727409970,26,45),(0xb8ae0de9f3208fe4,26,55),(0x2641645312082b21c,27,51),(0x2bb008c39b8f7c538,27,55),(0x943c2ee0a6082a42,29,45),(0xb9fdf7273e2dc4508,31,34),(0x13207ff932359d440,31,35),(0x38ed8cb24f878f660,31,44),(0x5beaff10d056b0ae0,31,51),(0x52d935e6b4bbb8bec,31,53),(0x240238a410e3ccc30,32,32),(0xa5ffcd9aa913c4b8,32,38),(0x12e41afdd567f980,32,40),(0x111984b7a4c3704e4,32,44),(0x7d5512f282d8f1b5c,32,49),(0x1030f71c86625fd74,32,50),(0x12dad0cf26fd9b9158,32,51),(0x125a34362b6e7d3b4,32,52),(0x160090f1e76607ecc,32,54),(0x52c9f971cda514d98,33,36),(0x395abdc6a3b305428,33,50),(0x31386955c05a8da48,33,54),(0x278f275213532cca4,35,48),(0x2f8bfaa4b6e771630,36,44),(0x72a69c43be0181a2,38,43),(0x10e85be99f467ee4,38,44),(0x5cd00c969b3d8694,38,46),(0x37451606e9d8e938,38,51),(0x571e199c2e962a9,40,45),(0x2205c3502a41bf8a,40,53),(0xcbfc180e43b0400,41,45),(0x22b736af7efdc8960,43,44),(0x4f1c478a5b7af16d6,44,54),(0x19498d58f74d3ecd2,45,46),(0x481f8cd8855357a8f,45,49),(0xdac4de2abba34f8d2,46,54),(0x98c659dea3956ea02,48,53),(0x5e2950c1b20c49db0,49,53),(0x6d2cedb08167c479a,50,50),(0x7fc375bcf422940e8,53,55),(0x5d489d20b95faf402,55,55)]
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
theorem conclusion : AffineWireTree.Solves t10770 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10770

namespace W113Vega13.C00.N10774
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10774
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10774.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x6d03b6e51f6cb0836,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x6b5ceacf6507eae2c,0x110101000012,[.raw 2 0x35ddff7 8 0x133020136020404]⟩,⟨2,0x26c5608d1c144312a,0x120101011100,[.raw 2 0x37ddd5f 8 0x13802012b022204]⟩,⟨2,0x62832c2cd86a23eca,0x110102011100,[.raw 2 0x35dfd5f 21 0x138020a350533052c052b0a2206190218020e0f11]⟩,⟨2,0xb12da00ac4fc54b50,0x210101000011,[.raw 2 0x3dddff5 8 0x133020131020204]⟩,⟨2,0xbe24c90ee0f58a444,0x120100111100,[.raw 2 0x37df55f 8 0x138022204012b02]⟩,⟨2,0x28820e44dca5a95ea,0x1001210111000,[.raw 2 0x1f7757f 17 0xa330531052c0220021906180a0d012f02]⟩,⟨2,0x3e768d4ef800c8c4c,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x6f18a5834451ba220,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x59ac8773c3e4b226,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e02012f020704]⟩,⟨2,0x581f1d3eeedb51d2c,0x100102111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,0x36f33bf761ca178c,0x1001012100011,[.raw 2 0x1f777f5 21 0xa350533052c052b0a2206190218020e0f11013802]⟩,⟨2,0x95a967ab1138203d2,0x1001011200011,[.raw 2 0x1f75ff5 23 0xa350533052c052b0a2206190218020e0f110138022204]⟩,⟨2,0x458ba3eb64404f790,0x1021010100011,[.raw 2 0x1f777f5 8 0x12b022204013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10774.length) := [(0x1d6820b3fc060d9916,13,44),(0xbe97f017216197ef6,13,48),(0xe0219e4522e4368b6,13,49),(0x1c0895f9ecbbfe2f16,13,51),(0xb20514ac4b6ec5a30,13,53),(0x59ad37dc488dc13cc,14,14),(0x81d239eedab41a84,14,20),(0x3d3e94cb8c81cd8a4,14,24),(0x1a73a454acd2f66c0,14,27),(0x1c07e8e3ac7bebee,14,39),(0x51907da0e5921386,14,42),(0xe017ca4f0b0953720,14,44),(0x401534f10fadc4c88,14,54),(0x11fbe351321b23c28,15,26),(0x33748717d50558068,15,33),(0xe1b130f6fe621acf4,15,34),(0x18661099f38235cac,15,44),(0x17b19ac51b23a61c12,15,49),(0x76a4a21416e735a28,16,44),(0x1b5a32d3e3daa24ce,19,56),(0x4cfc1bcac88ddee42,21,48),(0x9e9eb652ef15ec7b6,21,51),(0x14f61e927146d7cd3c,21,53),(0x76a4a21416e735a28,23,44),(0x20998786fca4b4660,24,38),(0x1862aede54091b5a,24,39),(0x49da1a3a9b98dca,24,40),(0x8754fd3bc3c591f0,24,42),(0x6aaec8907033f4824,24,46),(0x1601ac31ff7405a406,24,49),(0x2f9599ccd0b0a12be,24,53),(0x1ee3e4abaa1c4d310,24,54),(0x668b809da8454736c,25,25),(0x78b3b60f4b90485d0,25,29),(0x8b8dbcaea272f36e4,25,35),(0x475b21ff1c07b307e,25,44),(0x21dca82cb57d41f63a,25,46),(0x5aacd48fc652622a8,25,50),(0x456ceb8df853453784,26,35),(0x1244b552b6d1aab996,26,44),(0x1100d990b21acdd672,26,49),(0x1b9c251f4b56b783e,26,50),(0x17a03a0785d895da92,26,53),(0x6e055bb89aad306d6,28,56),(0x34ab4654ee853cb6,29,38),(0x7a60a166e0c961c3c,29,49),(0xbeaa74078f9573744,29,53),(0x6e055bb89aad306d6,30,56),(0x3a608bba4f4191c,31,32),(0x73174c4a4b65cf464,31,44),(0x1335bfed2e7360527e,31,50),(0x1159932bb1ed21e26,31,51),(0x3a608bba4f4191c,32,32),(0x23dc7cb0b6a32e838,32,48),(0x17acfe7531a8240470,32,49),(0x13a99d8777382e13aa,32,53),(0x4b52e71e21af892a0,33,33),(0x16e0a60b71b36b2060,33,49),(0xb262e96ac8d59d0a0,33,56),(0x43e4f873498180b42,34,38),(0x1da610218648f623e,35,41),(0x1c84284dc3f8bb846,38,46),(0x49435edda6b8bb4e,38,48),(0x421a52d2fe64273b4,38,51),(0x9d0bfd525ef57c13,41,48),(0x14f6fd9647cfec499,42,43),(0x34674c6e1b311b8116,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t10774 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10774

namespace W113Vega13.C00.N10776
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10776
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10776.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xea8df07add808f6,0x12011000011,[.raw 2 0x3df5ff5 10 0x13902012e020b020206]⟩,⟨2,0x72fc079f6706804c,0x11021000011,[.raw 2 0x3d7dff5 10 0x1390201310224020206]⟩,⟨2,0x149174c6545823ae,0x110201010011,[.raw 2 0x35fddf5 23 0x1330204040539053605350533052e06180210020e0f11]⟩,⟨2,0xb14579ff549dd158,0x110101000012,[.raw 2 0x35ddff7 8 0x133020136020404]⟩,⟨2,0xc6e7bd7ea8b9acb0,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0xcbaeb1dae981d44,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0xab02410dabc62bc0,0x1101002010011,[.raw 2 0x177fdf5 25 0x132020f39053605350534052b14240a2304200418020f0f15]⟩,⟨2,0x475fd3722f8b4946,0x1100120111100,[.raw 2 0x17df55f 10 0x1310224020206013902]⟩,⟨2,0x538359aaa8fe89d0,0x110101011102,[.raw 2 0x35ddd5f 6 0x13702013802]⟩,⟨2,0xdb7ca46ac4bbf9a,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013802]⟩,⟨2,0xb4d368f42003a466,0x1001210111000,[.raw 2 0x1f7757f 26 0x1e393731372e192c01286e240a1e0a1d0a192a1801a015012f02]⟩,⟨2,0x1b145ab88ec85e2e2,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13802012a012901280127012614214620141a01af11]⟩,⟨2,0xe0fbfd17241188a,0x110101211000,[.raw 2 0x35ddd7f 33 0x37390187336e31502e372c01283c240a2178200a1e20190a0f028e190138020204]⟩,⟨2,0xb1db0f5fdc68f0,0x1001010200111,[.raw 2 0x1f77fd5 33 0x13802020437390187336e31502e372c01283c240a2178200a1e20190a0f028e19]⟩,⟨2,0x4e75a945ea05009e,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x6e925b35427e907c,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x2f8e668096943708,0x11201000011,[.raw 2 0x3d7dff5 14 0x139012f012e0601310224020206]⟩,⟨2,0x8e532be74d43c51e,0x100102111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,0x6a2fdb17ade6866c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020135020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10776.length) := [(0x723e0eccbb934eae,4,40),(0x79d8a8b568bfd9d4,13,44),(0xbf4b526e56879084,13,46),(0x29760405ef9cbf1b4,13,50),(0x5b114686cf5264e0,13,51),(0x27b59c1ab2101dc8,14,16),(0x8ea99432f33b07c0,14,25),(0x6a7fe052c0957a58,14,26),(0x3b1110e91b3a3980,14,56),(0x46abcff239ee4254,15,15),(0x61b6f79ed8b4be14,15,16),(0x2508a2089d9a0bf8,15,31),(0x11930c2bbfb603fa,15,40),(0x11b43a2b9cb1395a2,15,44),(0x166d387053487c1ce,15,49),(0xbd5169bddb201a18,15,50),(0xdc0bc97984bcae94,15,51),(0x5fccbef5ddda3dc4,16,44),(0x15e659022c4eccea8,18,50),(0x610e02cc8c3b806a,19,50),(0x9b52caea29ea4670,20,50),(0x5fccbef5ddda3dc4,20,53),(0x10ba8eee7714ee7a4,22,36),(0x4e42f10223df367e,22,50),(0x3712a4666665a1de,22,53),(0x33208fe78760cf0a,24,38),(0x297a680e9e4542880,24,46),(0x1d4ba5451d2d1bf6,24,49),(0x1834039092b150126,24,53),(0x170d505ec34e19124,25,34),(0x28296abad3a1f5eb0,25,35),(0x2391bcb52fd9ff444,25,44),(0x325ce428a922e2ae2,25,46),(0xeb7f97b11d2a285e,25,51),(0x3110376970e55cf2,25,57),(0x89a172d3f41482b2,26,49),(0xbf997debbbb47b88,26,54),(0x113528c1738a032cc,26,56),(0x1ca966f6ee183190,27,35),(0x664d01897f73da9e,27,49),(0xe5c8725ba296a356,27,53),(0x464ad556b8524ba4c,29,36),(0x1da359533658686cc,29,53),(0xbf997debbbb47b88,30,35),(0x2bee1ebb959e00078,31,34),(0x137d36fe49501b24c,31,44),(0x20a2be7b80df7bd6,31,49),(0xcd92bb4fbb130f0c,32,32),(0x202a01703bad847e,32,38),(0x7a9facbfd44a8c8,32,40),(0x1f30705d2848e816a,32,53),(0x1b8c2490dce79eb58,33,44),(0x805d615eee1800a6,33,50),(0xabe9e65bc2c7ec2e,33,51),(0x14a9e72f056ae0c06,33,53),(0xf9343c4258d0c14,36,38),(0x1c96fd17adaf74ca,36,42),(0x1038d4f28bcc984,38,49),(0x3a6936d8b6ddc539,38,57),(0x1381e085a919da6c,40,57),(0x467f8f277302da3d,41,57),(0x1a4cd77f3d7536fe,42,57),(0x1358067d541c3f246,43,43),(0xc78cd76ea75f6805,44,44),(0x4717f1118c1886fa,46,50),(0x25333a29d9b094561,48,57),(0x3833ac6917423a86,49,49),(0x160afaa25712690d8,57,57)]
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
theorem conclusion : AffineWireTree.Solves t10776 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10776

namespace W113Vega13.C00.N10777
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10777
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10777.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x86ae4ec,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x82d5078,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13802012a012901280127012614214620141a01af11]⟩,⟨2,0x19f1a5c,0x1001010100012,[.raw 2 0x1f777f7 6 0x13802013702]⟩,⟨2,0x708b49c,0x1001010110021,[.raw 2 0x1f775fd 8 0x138020404013402]⟩,⟨2,0xf175c38,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0xb637f88,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x95e875a,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020704012f02]⟩,⟨2,0xb506e5e,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x12f8304,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0x1a2c852,0x110101011102,[.raw 2 0x35ddd5f 6 0x13702013802]⟩,⟨2,0xc342092,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013802]⟩,⟨2,0x546d85e,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x912db10,0x100102111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10777.length) := [(0xfd2d16c8,2,36),(0x605d9c1e,2,53),(0xafd9a33c,4,45),(0xbc1e75d2,4,46),(0x7064e1d0,4,49),(0x1b2ff0114,4,51),(0x144892b4c,7,10),(0x7f76f3c,7,29),(0x18c4ca044,7,34),(0x76dcb50,13,13),(0x115987ac,13,32),(0x1f4f2e4a,13,43),(0x14355714,13,44),(0xcfbd66c,13,46),(0x12eba548,13,48),(0x14cb52aa,13,49),(0x48c8950,14,14),(0x14899a4,14,36),(0xb5f5748,14,49),(0x28fd66,14,53),(0x1fa53736,15,44),(0x208bb7c4,15,53),(0x163c2a68,24,24),(0x47c0c3c,24,36),(0xf02a32,24,38),(0x29971e80,24,43),(0x7b5f4b2,24,46),(0x2722b010,24,49),(0xfbb1476,24,53),(0x19e3a6ac,24,57),(0xc25e388,25,29),(0xade52ec,25,35),(0x17ae8208,25,43),(0x2ed8a4c2,25,46),(0x3f3b43c4,26,35),(0x2141c64,26,36),(0x197bb948,26,57),(0x3153710,29,50),(0x1c5a4f4e,29,53),(0x1ece40b4,31,44),(0x7d4a8f8,31,57),(0x127e3944,32,32),(0x230d88a,32,38),(0x35359730,32,43),(0xa33f45a,32,44),(0x93af512,32,49),(0x2c49d780,32,51),(0xb1a74e8,32,53),(0x1ae7b80,33,33),(0xb035588,33,44),(0x5070e86,33,49),(0x9b36a74,33,50),(0x29919cb2,33,51),(0x2edfc8a6,33,57),(0x9fe516b4,35,36),(0x48ef5716,36,44),(0x1f8a6eb0,43,43),(0xa94b5b0,49,50),(0x426eec12,49,57),(0x2404163,50,50),(0x11536509,50,57),(0x1d0be8f8,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t10777 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10777

namespace W113Vega13.C00.N10778
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10778
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10778.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1f4924,0x1001210111000,[.raw 2 0x1f7757f 21 0x5370531052c0a240220021d041802170f11012f02]⟩,⟨2,0x14dcdde,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x1ce59e,0x1001010200011,[.raw 2 0x1f77ff5 26 0x137012f012d06012a012901280127012614214620141a01af11]⟩,⟨2,0x719936,0x1001010100020,[.raw 2 0x1f777ff 20 0x13702012a01290128012701265a21141a01af0f]⟩,⟨2,0x12c91a,0x1001010100120,[.raw 2 0x1f777df 27 0x1370202040a330a31052e0a2c0a2408210420021f021d04191915]⟩,⟨2,0x1adfec,0x110201000111,[.raw 2 0x35fdfd5 21 0x12f0205370531052c0a240220021d041802170f11]⟩,⟨2,0x14e6334,0x110101211100,[.raw 2 0x35ddd5f 26 0x12a012901280127012614214620141a01af110137012f012d06]⟩,⟨2,0x497b54,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0xc1c9ec,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0xaad228,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020135020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10778.length) := [(0x2e087f4,2,31),(0x18a7264c,2,36),(0x188d3f7,2,51),(0xc4fb4ea,2,55),(0x733299c,4,44),(0x104d4666,4,45),(0x6d2e226,4,49),(0x2cfe769,4,50),(0x2f2cf4af,4,51),(0x69d6f88,4,55),(0x2b759c40,7,10),(0xb80a9fc,7,34),(0x545ad94,7,44),(0x38222da,7,46),(0x5189f66,10,53),(0x86c2e8,13,13),(0x22397fc,13,24),(0x172ff50,13,32),(0x255689,13,38),(0xd541f2,13,44),(0x227838,13,45),(0xee6e61,13,50),(0x1ade264,13,55),(0xd3c21e,14,15),(0x490ad4,14,36),(0xb295d,14,38),(0x143a84,14,43),(0x1eff7c6,14,54),(0x674724,15,26),(0x15d74a0,15,33),(0x1267766,15,35),(0x3644dd7,15,44),(0x1d094d,15,50),(0x389a75d,15,53),(0x3bef8e,15,54),(0xa07d28,15,55),(0x2a175c8,24,24),(0x2f8e678,24,32),(0x5924cd0,24,36),(0x298d832,24,45),(0x35a9c33,24,50),(0x2510bba,24,54),(0x4e9e3ec,24,55),(0x1ed82ac,25,46),(0x1234cf3,25,50),(0x1db6ef0,25,51),(0x8929de,25,54),(0xedb778,25,55),(0x51950f,26,45),(0xd9acb5,26,50),(0x15ec977,26,54),(0x14bd0ec,26,55),(0x1d094d,29,50),(0x1f439d0,29,53),(0x21476f0,32,32),(0x3455e04,32,36),(0x7dc40,32,38),(0x405aa,32,40),(0x26e3767,32,50),(0xdb220c,32,51),(0x4fc1f8,33,33),(0x180c658,33,44),(0x2f847bd,33,50),(0x648d9a,33,55),(0x2ce1614,34,53),(0x1290fda,35,44),(0x7a42476,36,44),(0x1f6c402,36,54),(0xfdd090,47,53),(0xcb3e46,49,50),(0x1c1116d,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t10778 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10778

namespace W113Vega13.C00.N10780
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10780
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10780.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1088404ef73d0989976,0x110201000111,[.raw 2 0x35fdfd5 29 0x12f021e360a35283314310f2e142d1e2c01280a22061e0a192e186e19]⟩,⟨2,0x3ac5bec3d54211e56ae,0x120101011100,[.raw 2 0x37ddd5f 8 0x13702012b022204]⟩,⟨2,0x2e204f944b02fd4597a,0x110102011100,[.raw 2 0x35dfd5f 21 0x137020a350533052c052b0a2206190218020e0f11]⟩,⟨2,0x4ffc42015635d7b1966,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x487878518e3bee51e6c,0x110101000021,[.raw 2 0x35ddffd 19 0x133020a360535052c0a23041a0418020e0a0f]⟩,⟨2,0x2378a5e31b23389583a,0x1001210111000,[.raw 2 0x1f7757f 29 0x1e360a35283314310f2e142d1e2c01280a22061e0a192e186e19012f02]⟩,⟨2,0x7254145f7bb6d0d3eb8,0x210101000011,[.raw 2 0x3dddff5 8 0x133020131020204]⟩,⟨2,0x5573f9e1b40c60e4046,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0xa7702272e469e1ea38a,0x120100111100,[.raw 2 0x37df55f 8 0x137022204012b02]⟩,⟨2,0x613c02fc28eaa184a2,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0xe2735a809e618e8844,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013402]⟩,⟨2,0xc53f3ee8475a06bfb2,0x1001010121001,[.raw 2 0x1f7777d 8 0x12d020136020204]⟩,⟨2,0x87410692e7e4bfc402,0x1001010211001,[.raw 2 0x1f77d7d 21 0x12d0219361435052f1e2206150214020e0a021e11]⟩,⟨2,0x30852c4d08a504a7dd8,0x100102111000,[.raw 2 0x37df57f 12 0x1360135012d06012b020204]⟩,⟨2,0x13d32408f780f03f8,0x100102111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,0x4dae5b559b34b770c4,0x100101211000,[.raw 2 0x37ddd7f 14 0x1360135012d06012b0222020206]⟩,⟨2,0xcf9c3d25efa1b4e316,0x1001012100011,[.raw 2 0x1f777f5 21 0xa350533052c052b0a2206190218020e0f11013702]⟩,⟨2,0x45c61ff4968255d7e90,0x1001011200011,[.raw 2 0x1f75ff5 23 0xa350533052c052b0a2206190218020e0f110137022204]⟩,⟨2,0x39b091dfbb0b787442e,0x1021010100011,[.raw 2 0x1f777f5 8 0x12b022204013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10780.length) := [(0x4eb721be2fdb04c4e38,7,29),(0x82e62fb987170ea2b8a,13,44),(0xa9cb84271b429119978,13,48),(0xa07c7ab0d7f5900da7e,13,49),(0xf4f5e725f1597ced3c2,13,51),(0x653834eb750a5f0a18,13,54),(0x5710626894157b055e4,14,14),(0x289ca6fd0fb9019094c,14,24),(0xdf6e820e0a4a04b7c,14,27),(0x57a4d5db3e83c231a6,14,42),(0x127955d0bfc53da4ec36,14,44),(0xfbe39f2d65f00f42d8,15,31),(0x1e1603c34360589869c,15,33),(0x8b2b388856eaf10b338,15,34),(0x1dd517479267bd9589a,15,44),(0xe185433734c9796cb48,15,49),(0x21caa9e0f8aa073bfd0,15,51),(0x6dfef95d4c8d8ffa5aa,15,53),(0x8fa18e41fb230aef3d8,16,44),(0xb7b79af33e4873dc80,16,55),(0x3fafcd5745e78786e48,17,49),(0x51985427be2ec9aafac,18,54),(0xaacbac50e1dd666fec,19,53),(0x97ed2014e1569b81d52,21,51),(0x11f8bc50746cd15a2f02,21,53),(0x3e093a1a3cf4414442c,23,44),(0x20539af92bace30edc8,24,38),(0x2bb766e6e6b478dc30,24,39),(0x1c6846bdeb529fb980,24,40),(0x53dee790756dd6292e,24,42),(0x9c76251c56c25de6346,24,49),(0x151fc0c14be8d1a1060,25,29),(0x741fb878ec8dfb8bac0,25,35),(0x199ebc4ef9b17256eb8c,25,46),(0x6bc25a0c50746a94fca,25,50),(0x23d85ac956802153ca24,26,35),(0x5d1ce015e8628b6342a,26,44),(0x95de8ae03dea2f6f720,26,49),(0x21d6dd47a775d696fa8,26,53),(0x396a4c907d1bccdf850,27,35),(0x13b4bb1133392237348,27,43),(0xc2b4fb3ae59aba614c,29,35),(0x12c05ca8e0b2730484c,29,49),(0xa301f5734652f014f7c,29,53),(0xba279bade426a1d1858,30,35),(0x5f703f64c87dbb22446,30,54),(0x671f5f06d3e96a57fa8,31,44),(0xb7b1f92a22fb75c30b6,31,50),(0x16f751d3653e51f3020,32,32),(0xdea7171efc8f411783e,32,49),(0x301552cbb6081a3c32a,32,53),(0x4a13ec396b307e2452a,32,54),(0x30b79c2dfe7bd88bac4,33,33),(0x176b1d46bb6518e43e90,33,49),(0x1adfb75ac49ef2fad0e,33,50),(0xeb012336061ded1639e,33,51),(0xd984fcba62d933967c8,33,55),(0x2a1f33380c5ee100644,34,38),(0x10b132630ffbec048cc,35,41),(0xf6b42e46d8dd6ed82d,38,46),(0x5d729d702b4a987ac1,38,48),(0x3e68125690af8108d6f,38,51),(0x78c37624b60f1a760,39,46),(0x15ce7b80b41ccf63e9,39,54),(0xa563d170dd43841a6d,40,45),(0x7139ad404f30c74422,40,48),(0x1c7e61964521e1e3dc,40,54),(0x131c37c4b1fdfcb9b18,42,43),(0x866960bce8bfd42d1ce,43,43),(0x73f32f190f424a81eca,46,49),(0x1cb3ceee95774a6679c7,50,50)]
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
theorem conclusion : AffineWireTree.Solves t10780 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10780

namespace W113Vega13.C00.N10781
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10781
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10781.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1665fe11fec,0x1001210111000,[.raw 2 0x1f7757f 29 0x1937283605350a31142e0f2d0f2c0128041f041e1e1804175f19012f02]⟩,⟨2,0x251a6ccbba,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x5dbf1b4380,0x110201000111,[.raw 2 0x35fdfd5 29 0x12f021937283605350a31142e0f2d0f2c0128041f041e1e1804175f19]⟩,⟨2,0xeca4273d84,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩,⟨2,0x89fb0eb5b6,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x9d904cd726,0x1001010100021,[.raw 2 0x1f777fd 19 0x1370205360a3402210220021a0218020d0f0f]⟩,⟨2,0xf9cdd3b88,0x1001010110021,[.raw 2 0x1f775fd 8 0x137020404013402]⟩,⟨2,0xf75c906a2,0x110101011120,[.raw 2 0x35ddd5f 19 0x5360a3402210220021a0218020d0f0f013702]⟩,⟨2,0x7c92d14cc8,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,0x11c7fe0edf8,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x6f0bb02acc,0x110101211000,[.raw 2 0x35ddd7f 31 0x5371e36053528331431142e192d192c01282e20081e081973190137020204]⟩,⟨2,0xc0ef190638,0x100102111100,[.raw 2 0x37df55f 8 0x135020404012b02]⟩,⟨2,0xb1bedd7960,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020135020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10781.length) := [(0xcdf534a13e,2,49),(0x8144721fd1e,2,51),(0x48174d331a6,2,53),(0x14931ed99d22,4,51),(0x3d38324cfe8,7,14),(0xf8c1a50c98,7,29),(0x1c537fafa9d0,7,34),(0xd69c0dc5b2c,7,44),(0x1084fd77353e,7,46),(0x49a804d60d8,7,51),(0x2c6ca7d2718,12,24),(0x1b6e5e901f4,12,49),(0x69b6b5818c,13,13),(0x5cbc2d4660,13,15),(0x5f4026f3aa,13,43),(0x321f73d646a,13,44),(0xefd186a60c,13,45),(0x274049cca8,14,15),(0x5f754de6e2,14,43),(0xf04e3c73fc,14,48),(0x358286bdbee,14,49),(0xd15b9c34ac,14,54),(0x6dda61b084,15,31),(0xb41944655c,15,32),(0x436abfbddc,15,33),(0x57c7950064,15,43),(0x2b65ca7d0ea,15,44),(0x8953d74ad8,15,45),(0x3e2a55490e4,15,53),(0x1350ada24d4,22,45),(0x35f87ed2560,24,24),(0x6d672d43a74,24,35),(0x14af0ad1fa6,24,43),(0x293ba1a74d0,24,49),(0x132afbc3bc0,24,50),(0x251d3c9b694,25,34),(0x1fe7ea70f2a,25,46),(0xa5c8c283fa,25,51),(0x9864315c20,25,55),(0x257fc1294d0,26,36),(0x2982003a006,26,50),(0x8953d74ad8,29,45),(0x1d7b67cf7e2,29,53),(0x84eb98f308,32,32),(0x16991db390,32,33),(0x380999a8888,32,49),(0x1819bebb7c0,32,53),(0x135ff749eac,32,54),(0x7247b3202c,33,35),(0x5e3aa71064,33,49),(0x628b57bc12,33,50),(0x3858d127ee,33,53),(0x1313b31f750,33,54),(0x2974537cd26,34,53),(0x115040a6db4,35,36),(0x10f1c43841ce,36,44),(0x2ef45a87ef6,36,50),(0x34f8b2a61c,38,45),(0x69a4017a04,38,54),(0x53ecdf7186,40,54),(0x6c09e7f80,41,45),(0xff43cf6de,42,45),(0x30bbe42b4c3,43,49),(0x1e2e342c1a2,44,45),(0x300ad355c13,44,53),(0x49013d30c0,45,46),(0x6d273f030d8,45,49),(0x495528ab3a3,46,50),(0xf87b6d822d,46,53),(0x29ef3bcc87c,50,50),(0x21249ad7de,50,52),(0x219968f5974,50,53),(0x514e41591e2,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x116a2df4198,![1,4,1,2,0,-1,-4,-1,-1,-1,0,1,-1]),(0x7819172a00,![4,-3,1,4,1,-1,2,-4,1,-1,-1,2,-1])]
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
theorem conclusion : AffineWireTree.Solves t10781 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10781

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve10781 : AffineWireTree.Solves t10781 goal := N10781.conclusion
theorem solve10780 : AffineWireTree.Solves t10780 goal := N10780.conclusion
theorem solve10779 : AffineWireTree.Solves t10779 goal := AffineWireTree.combine t10779 l10779 goal solve10780 solve10781
theorem solve10778 : AffineWireTree.Solves t10778 goal := N10778.conclusion
theorem solve10777 : AffineWireTree.Solves t10777 goal := N10777.conclusion
theorem solve10776 : AffineWireTree.Solves t10776 goal := N10776.conclusion
theorem solve10775 : AffineWireTree.Solves t10775 goal := AffineWireTree.combine t10775 l10775 goal solve10776 solve10777
theorem solve10774 : AffineWireTree.Solves t10774 goal := N10774.conclusion
theorem solve10773 : AffineWireTree.Solves t10773 goal := AffineWireTree.combine t10773 l10773 goal solve10774 solve10775
theorem solve10772 : AffineWireTree.Solves t10772 goal := AffineWireTree.combine t10772 l10772 goal solve10773 solve10778
theorem solve10771 : AffineWireTree.Solves t10771 goal := AffineWireTree.combine t10771 l10771 goal solve10772 solve10779
theorem solve10770 : AffineWireTree.Solves t10770 goal := N10770.conclusion
theorem solve10769 : AffineWireTree.Solves t10769 goal := N10769.conclusion
theorem solve10768 : AffineWireTree.Solves t10768 goal := AffineWireTree.combine t10768 l10768 goal solve10769 solve10770
theorem solve10767 : AffineWireTree.Solves t10767 goal := N10767.conclusion
theorem solve10766 : AffineWireTree.Solves t10766 goal := N10766.conclusion
theorem solve10765 : AffineWireTree.Solves t10765 goal := AffineWireTree.combine t10765 l10765 goal solve10766 solve10767
theorem solve10764 : AffineWireTree.Solves t10764 goal := AffineWireTree.combine t10764 l10764 goal solve10765 solve10768
theorem solve10763 : AffineWireTree.Solves t10763 goal := AffineWireTree.combine t10763 l10763 goal solve10764 solve10771
theorem solve10762 : AffineWireTree.Solves t10762 goal := N10762.conclusion
theorem solve10761 : AffineWireTree.Solves t10761 goal := N10761.conclusion
theorem solve10760 : AffineWireTree.Solves t10760 goal := AffineWireTree.combine t10760 l10760 goal solve10761 solve10762
theorem solve10759 : AffineWireTree.Solves t10759 goal := N10759.conclusion
theorem solve10758 : AffineWireTree.Solves t10758 goal := N10758.conclusion
theorem solve10757 : AffineWireTree.Solves t10757 goal := N10757.conclusion
theorem solve10756 : AffineWireTree.Solves t10756 goal := N10756.conclusion
theorem solve10755 : AffineWireTree.Solves t10755 goal := AffineWireTree.combine t10755 l10755 goal solve10756 solve10757
theorem solve10754 : AffineWireTree.Solves t10754 goal := N10754.conclusion
theorem solve10753 : AffineWireTree.Solves t10753 goal := AffineWireTree.combine t10753 l10753 goal solve10754 solve10755
theorem solve10752 : AffineWireTree.Solves t10752 goal := AffineWireTree.combine t10752 l10752 goal solve10753 solve10758
theorem solve10751 : AffineWireTree.Solves t10751 goal := AffineWireTree.combine t10751 l10751 goal solve10752 solve10759
theorem solve10750 : AffineWireTree.Solves t10750 goal := N10750.conclusion
theorem solve10749 : AffineWireTree.Solves t10749 goal := N10749.conclusion
theorem solve10748 : AffineWireTree.Solves t10748 goal := AffineWireTree.combine t10748 l10748 goal solve10749 solve10750
theorem solve10747 : AffineWireTree.Solves t10747 goal := N10747.conclusion
theorem solve10746 : AffineWireTree.Solves t10746 goal := AffineWireTree.combine t10746 l10746 goal solve10747 solve10748
theorem solve10745 : AffineWireTree.Solves t10745 goal := AffineWireTree.combine t10745 l10745 goal solve10746 solve10751
theorem solve10744 : AffineWireTree.Solves t10744 goal := AffineWireTree.combine t10744 l10744 goal solve10745 solve10760
theorem solve10743 : AffineWireTree.Solves t10743 goal := AffineWireTree.combine t10743 l10743 goal solve10744 solve10763
theorem solve10742 : AffineWireTree.Solves t10742 goal := N10742.conclusion
theorem solve10741 : AffineWireTree.Solves t10741 goal := N10741.conclusion
theorem solve10740 : AffineWireTree.Solves t10740 goal := AffineWireTree.combine t10740 l10740 goal solve10741 solve10742
theorem solve10739 : AffineWireTree.Solves t10739 goal := AffineWireTree.combine t10739 l10739 goal solve10740 solve10743
theorem solve10738 : AffineWireTree.Solves t10738 goal := N10738.conclusion
theorem solve10737 : AffineWireTree.Solves t10737 goal := N10737.conclusion
theorem solve10736 : AffineWireTree.Solves t10736 goal := N10736.conclusion
theorem solve10735 : AffineWireTree.Solves t10735 goal := AffineWireTree.combine t10735 l10735 goal solve10736 solve10737
theorem solve10734 : AffineWireTree.Solves t10734 goal := N10734.conclusion
theorem solve10733 : AffineWireTree.Solves t10733 goal := AffineWireTree.combine t10733 l10733 goal solve10734 solve10735
theorem solve10732 : AffineWireTree.Solves t10732 goal := N10732.conclusion
theorem solve10731 : AffineWireTree.Solves t10731 goal := AffineWireTree.combine t10731 l10731 goal solve10732 solve10733
theorem solve10730 : AffineWireTree.Solves t10730 goal := N10730.conclusion
theorem solve10729 : AffineWireTree.Solves t10729 goal := N10729.conclusion
theorem solve10728 : AffineWireTree.Solves t10728 goal := AffineWireTree.combine t10728 l10728 goal solve10729 solve10730
theorem solve10727 : AffineWireTree.Solves t10727 goal := N10727.conclusion
theorem solve10726 : AffineWireTree.Solves t10726 goal := AffineWireTree.combine t10726 l10726 goal solve10727 solve10728
theorem solve10725 : AffineWireTree.Solves t10725 goal := N10725.conclusion
theorem solve10724 : AffineWireTree.Solves t10724 goal := N10724.conclusion
theorem solve10723 : AffineWireTree.Solves t10723 goal := AffineWireTree.combine t10723 l10723 goal solve10724 solve10725
theorem solve10722 : AffineWireTree.Solves t10722 goal := N10722.conclusion
theorem solve10721 : AffineWireTree.Solves t10721 goal := AffineWireTree.combine t10721 l10721 goal solve10722 solve10723
theorem solve10720 : AffineWireTree.Solves t10720 goal := N10720.conclusion
theorem solve10719 : AffineWireTree.Solves t10719 goal := AffineWireTree.combine t10719 l10719 goal solve10720 solve10721
theorem solve10718 : AffineWireTree.Solves t10718 goal := N10718.conclusion
theorem solve10717 : AffineWireTree.Solves t10717 goal := AffineWireTree.combine t10717 l10717 goal solve10718 solve10719
theorem solve10716 : AffineWireTree.Solves t10716 goal := AffineWireTree.combine t10716 l10716 goal solve10717 solve10726
theorem solve10715 : AffineWireTree.Solves t10715 goal := N10715.conclusion
theorem solve10714 : AffineWireTree.Solves t10714 goal := AffineWireTree.combine t10714 l10714 goal solve10715 solve10716
theorem solve10713 : AffineWireTree.Solves t10713 goal := AffineWireTree.combine t10713 l10713 goal solve10714 solve10731
theorem solve10712 : AffineWireTree.Solves t10712 goal := AffineWireTree.combine t10712 l10712 goal solve10713 solve10738
theorem solve10711 : AffineWireTree.Solves t10711 goal := N10711.conclusion
theorem solve10710 : AffineWireTree.Solves t10710 goal := N10710.conclusion
theorem solve10709 : AffineWireTree.Solves t10709 goal := AffineWireTree.combine t10709 l10709 goal solve10710 solve10711
theorem solve10708 : AffineWireTree.Solves t10708 goal := AffineWireTree.combine t10708 l10708 goal solve10709 solve10712
theorem solve10707 : AffineWireTree.Solves t10707 goal := N10707.conclusion
theorem solve10706 : AffineWireTree.Solves t10706 goal := N10706.conclusion
theorem solve10705 : AffineWireTree.Solves t10705 goal := N10705.conclusion
theorem solve10704 : AffineWireTree.Solves t10704 goal := AffineWireTree.combine t10704 l10704 goal solve10705 solve10706
theorem solve10703 : AffineWireTree.Solves t10703 goal := AffineWireTree.combine t10703 l10703 goal solve10704 solve10707
theorem solve10702 : AffineWireTree.Solves t10702 goal := N10702.conclusion
theorem solve10701 : AffineWireTree.Solves t10701 goal := AffineWireTree.combine t10701 l10701 goal solve10702 solve10703
theorem solve10700 : AffineWireTree.Solves t10700 goal := AffineWireTree.combine t10700 l10700 goal solve10701 solve10708
theorem solve10699 : AffineWireTree.Solves t10699 goal := N10699.conclusion
theorem solve10698 : AffineWireTree.Solves t10698 goal := N10698.conclusion
theorem solve10697 : AffineWireTree.Solves t10697 goal := N10697.conclusion
theorem solve10696 : AffineWireTree.Solves t10696 goal := AffineWireTree.combine t10696 l10696 goal solve10697 solve10698
theorem solve10695 : AffineWireTree.Solves t10695 goal := N10695.conclusion
theorem solve10694 : AffineWireTree.Solves t10694 goal := AffineWireTree.combine t10694 l10694 goal solve10695 solve10696
theorem solve10693 : AffineWireTree.Solves t10693 goal := N10693.conclusion
theorem solve10692 : AffineWireTree.Solves t10692 goal := AffineWireTree.combine t10692 l10692 goal solve10693 solve10694
theorem solve10691 : AffineWireTree.Solves t10691 goal := AffineWireTree.combine t10691 l10691 goal solve10692 solve10699
theorem solve10690 : AffineWireTree.Solves t10690 goal := N10690.conclusion
theorem solve10689 : AffineWireTree.Solves t10689 goal := N10689.conclusion
theorem solve10688 : AffineWireTree.Solves t10688 goal := AffineWireTree.combine t10688 l10688 goal solve10689 solve10690
theorem solve10687 : AffineWireTree.Solves t10687 goal := N10687.conclusion
theorem solve10686 : AffineWireTree.Solves t10686 goal := N10686.conclusion
theorem solve10685 : AffineWireTree.Solves t10685 goal := AffineWireTree.combine t10685 l10685 goal solve10686 solve10687
theorem solve10684 : AffineWireTree.Solves t10684 goal := N10684.conclusion
theorem solve10683 : AffineWireTree.Solves t10683 goal := AffineWireTree.combine t10683 l10683 goal solve10684 solve10685
theorem solve10682 : AffineWireTree.Solves t10682 goal := N10682.conclusion
theorem solve10681 : AffineWireTree.Solves t10681 goal := AffineWireTree.combine t10681 l10681 goal solve10682 solve10683
theorem solve10680 : AffineWireTree.Solves t10680 goal := AffineWireTree.combine t10680 l10680 goal solve10681 solve10688
theorem solve10679 : AffineWireTree.Solves t10679 goal := N10679.conclusion
theorem solve10678 : AffineWireTree.Solves t10678 goal := N10678.conclusion
theorem solve10677 : AffineWireTree.Solves t10677 goal := AffineWireTree.combine t10677 l10677 goal solve10678 solve10679
theorem solve10676 : AffineWireTree.Solves t10676 goal := N10676.conclusion
theorem solve10675 : AffineWireTree.Solves t10675 goal := AffineWireTree.combine t10675 l10675 goal solve10676 solve10677
theorem solve10674 : AffineWireTree.Solves t10674 goal := N10674.conclusion
theorem solve10673 : AffineWireTree.Solves t10673 goal := AffineWireTree.combine t10673 l10673 goal solve10674 solve10675
theorem solve10672 : AffineWireTree.Solves t10672 goal := AffineWireTree.combine t10672 l10672 goal solve10673 solve10680
theorem solve10671 : AffineWireTree.Solves t10671 goal := AffineWireTree.combine t10671 l10671 goal solve10672 solve10691
theorem solve10670 : AffineWireTree.Solves t10670 goal := N10670.conclusion
theorem solve10669 : AffineWireTree.Solves t10669 goal := AffineWireTree.combine t10669 l10669 goal solve10670 solve10671
theorem solve10668 : AffineWireTree.Solves t10668 goal := N10668.conclusion
theorem solve10667 : AffineWireTree.Solves t10667 goal := N10667.conclusion
theorem solve10666 : AffineWireTree.Solves t10666 goal := N10666.conclusion
theorem solve10665 : AffineWireTree.Solves t10665 goal := AffineWireTree.combine t10665 l10665 goal solve10666 solve10667
theorem solve10664 : AffineWireTree.Solves t10664 goal := N10664.conclusion
theorem solve10663 : AffineWireTree.Solves t10663 goal := AffineWireTree.combine t10663 l10663 goal solve10664 solve10665
theorem solve10662 : AffineWireTree.Solves t10662 goal := AffineWireTree.combine t10662 l10662 goal solve10663 solve10668
theorem solve10661 : AffineWireTree.Solves t10661 goal := N10661.conclusion
theorem solve10660 : AffineWireTree.Solves t10660 goal := AffineWireTree.combine t10660 l10660 goal solve10661 solve10662
theorem solve10659 : AffineWireTree.Solves t10659 goal := AffineWireTree.combine t10659 l10659 goal solve10660 solve10669
theorem solve10658 : AffineWireTree.Solves t10658 goal := AffineWireTree.combine t10658 l10658 goal solve10659 solve10700
theorem solve10657 : AffineWireTree.Solves t10657 goal := AffineWireTree.combine t10657 l10657 goal solve10658 solve10739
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
    have v10430 : Valid t10430 x := by
      refine push_valid 38 t8834 ⟨negLinear l8834, true⟩ x v8834 ?_
      change 0 < evalLinear (negLinear l8834) x
      rw [evalLinear_neg, e8834]
      exact neg_pos.mpr (hneg 3271 (by decide))
    have e10430 : evalLinear l10430 x = signedMass w 4792 := eval_mask w 4792 l10430 (by decide +kernel)
    have v10580 : Valid t10580 x := by
      refine push_valid 38 t10430 ⟨negLinear l10430, true⟩ x v10430 ?_
      change 0 < evalLinear (negLinear l10430) x
      rw [evalLinear_neg, e10430]
      exact neg_pos.mpr (hneg 4792 (by decide))
    have e10580 : evalLinear l10580 x = signedMass w 4412 := eval_mask w 4412 l10580 (by decide +kernel)
    have v10656 : Valid t10656 x := by
      refine push_valid 38 t10580 ⟨negLinear l10580, true⟩ x v10580 ?_
      change 0 < evalLinear (negLinear l10580) x
      rw [evalLinear_neg, e10580]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e10656 : evalLinear l10656 x = signedMass w 6840 := eval_mask w 6840 l10656 (by decide +kernel)
    have v10657 : Valid t10657 x := by
      refine push_valid 38 t10656 ⟨l10656, false⟩ x v10656 ?_
      change 0 ≤ evalLinear l10656 x
      rw [e10656]
      exact hpos 6840 (by decide)
    exact solve10657 x (fun j => hw.nonneg _) (weights_mass w hw) v10657
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
