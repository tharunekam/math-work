import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
def t11714 := AffineClosure.negative t8832 l8832
def l11714 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t12104 := AffineClosure.negative t11714 l11714
def l12104 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t12105 := AffineClosure.positive t12104 l12104
def l12105 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t12106 := AffineClosure.positive t12105 l12105
def l12106 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t14064 := AffineClosure.negative t12106 l12106
def l14064 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t14065 := AffineClosure.positive t14064 l14064
def l14065 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t14277 := AffineClosure.negative t14065 l14065
def l14277 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t14278 := AffineClosure.positive t14277 l14277
def l14278 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t14279 := AffineClosure.positive t14278 l14278
def l14279 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14280 := AffineClosure.positive t14279 l14279
def l14280 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14281 := AffineClosure.positive t14280 l14280
def l14281 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t14282 := AffineClosure.positive t14281 l14281
def l14282 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t14283 := AffineClosure.positive t14282 l14282
def t14284 := AffineClosure.negative t14282 l14282
def l14284 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14285 := AffineClosure.positive t14284 l14284
def t14286 := AffineClosure.negative t14284 l14284
def t14287 := AffineClosure.negative t14281 l14281
def l14287 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t14288 := AffineClosure.positive t14287 l14287
def l14288 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14289 := AffineClosure.positive t14288 l14288
def t14290 := AffineClosure.negative t14288 l14288
def t14291 := AffineClosure.negative t14287 l14287
def t14292 := AffineClosure.negative t14280 l14280
def t14293 := AffineClosure.negative t14279 l14279
def l14293 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t14294 := AffineClosure.positive t14293 l14293
def l14294 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t14295 := AffineClosure.positive t14294 l14294
def t14296 := AffineClosure.negative t14294 l14294
def t14297 := AffineClosure.negative t14293 l14293
def l14297 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t14298 := AffineClosure.positive t14297 l14297
def l14298 : Linear 13 := ![-1,1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t14299 := AffineClosure.positive t14298 l14298
def l14299 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t14300 := AffineClosure.positive t14299 l14299
def l14300 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14301 := AffineClosure.positive t14300 l14300
def t14302 := AffineClosure.negative t14300 l14300
def l14302 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t14303 := AffineClosure.positive t14302 l14302
def t14304 := AffineClosure.negative t14302 l14302
def l14304 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t14305 := AffineClosure.positive t14304 l14304
def l14305 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14306 := AffineClosure.positive t14305 l14305
def t14307 := AffineClosure.negative t14305 l14305
def t14308 := AffineClosure.negative t14304 l14304
def t14309 := AffineClosure.negative t14299 l14299
def l14309 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t14310 := AffineClosure.positive t14309 l14309
def t14311 := AffineClosure.negative t14309 l14309
def t14312 := AffineClosure.negative t14298 l14298
def l14312 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14313 := AffineClosure.positive t14312 l14312
def t14314 := AffineClosure.negative t14312 l14312
def t14315 := AffineClosure.negative t14297 l14297
def l14315 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t14316 := AffineClosure.positive t14315 l14315
def l14316 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t14317 := AffineClosure.positive t14316 l14316
def t14318 := AffineClosure.negative t14316 l14316
def t14319 := AffineClosure.negative t14315 l14315
def t14320 := AffineClosure.negative t14278 l14278
def l14320 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14321 := AffineClosure.positive t14320 l14320
def l14321 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14322 := AffineClosure.positive t14321 l14321
def l14322 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t14323 := AffineClosure.positive t14322 l14322
def t14324 := AffineClosure.negative t14322 l14322
def l14324 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14325 := AffineClosure.positive t14324 l14324
def t14326 := AffineClosure.negative t14324 l14324
def t14327 := AffineClosure.negative t14321 l14321
def t14328 := AffineClosure.negative t14320 l14320
def l14328 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14329 := AffineClosure.positive t14328 l14328
def t14330 := AffineClosure.negative t14328 l14328
def t14331 := AffineClosure.negative t14277 l14277
def l14331 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t14332 := AffineClosure.positive t14331 l14331
def l14332 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t14333 := AffineClosure.positive t14332 l14332
def l14333 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t14334 := AffineClosure.positive t14333 l14333
def l14334 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t14335 := AffineClosure.positive t14334 l14334
def l14335 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t14336 := AffineClosure.positive t14335 l14335
def t14337 := AffineClosure.negative t14335 l14335
def t14338 := AffineClosure.negative t14334 l14334
def l14338 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t14339 := AffineClosure.positive t14338 l14338
def t14340 := AffineClosure.negative t14338 l14338
def t14341 := AffineClosure.negative t14333 l14333
def l14341 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t14342 := AffineClosure.positive t14341 l14341
def t14343 := AffineClosure.negative t14341 l14341
def t14344 := AffineClosure.negative t14332 l14332
def l14344 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t14345 := AffineClosure.positive t14344 l14344
def t14346 := AffineClosure.negative t14344 l14344
def t14347 := AffineClosure.negative t14331 l14331
def l14347 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t14348 := AffineClosure.positive t14347 l14347
def l14348 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t14349 := AffineClosure.positive t14348 l14348
def l14349 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t14350 := AffineClosure.positive t14349 l14349
def t14351 := AffineClosure.negative t14349 l14349
def t14352 := AffineClosure.negative t14348 l14348
def t14353 := AffineClosure.negative t14347 l14347
end W113Vega13.C00

namespace W113Vega13.C00.N14283
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14283
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14283.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x5aa9a,0x101001020011,[.raw 2 0x377dff5 10 0x1380201360224020a06]⟩,⟨2,0x2ca13,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,64964,0x1001010121100,[.raw 2 0x1f7775f 10 0x1360201380224020a06]⟩,⟨2,0x2c2a6,0x110101020011,[.raw 2 0x35ddff5 10 0x1380224020a06013602]⟩,⟨2,0x1ac1b,0x100101211100,[.raw 2 0x37ddd5f 10 0x12c020304012b022204]⟩,⟨2,37397,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,52985,0x2001010100111,[.raw 2 0x3f777d5 6 0x13302012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14283.length) := [(19928,0,0),(40230,0,1),(40876,0,2),(40733,0,3),(40673,0,4),(39731,0,5),(41401,0,6),(41214,0,7),(41855,0,8),(41906,0,9),(39898,0,10),(40196,0,11),(41210,0,12),(20111,1,1),(40936,1,2),(40768,1,3),(40779,1,4),(39959,1,5),(40977,1,6),(41302,1,7),(41318,1,8),(41291,1,9),(39944,1,10),(40698,1,11),(41466,1,12),(0xf55cd,1,55),(0x168253,1,56),(20355,2,2),(0x8fc729,2,3),(40705,2,4),(41023,2,5),(40709,2,6),(40580,2,7),(40656,2,8),(40657,2,9),(41040,2,10),(40662,2,11),(40496,2,12),(20386,3,3),(40743,3,4),(40768,3,5),(40749,3,6),(40757,3,7),(40794,3,8),(40710,3,9),(40765,3,10),(40757,3,11),(40759,3,12),(0x27635,3,15),(0x3ce57,3,16),(0x150f62,3,24),(0x5671e,3,33),(0x7f9c09,3,34),(0x47fccb,3,36),(0x43254,3,44),(0x343685,3,46),(0x2b8085,3,56),(20370,4,4),(40700,4,5),(40894,4,6),(40695,4,7),(40885,4,8),(40946,4,9),(40749,4,10),(40615,4,11),(40661,4,12),(42833,4,55),(19635,5,5),(41369,5,6),(41607,5,7),(41969,5,8),(41935,5,9),(39415,5,10),(40470,5,11),(41769,5,12),(20127,6,6),(40513,6,7),(39920,6,8),(39914,6,9),(41167,6,10),(41269,6,11),(40611,6,12),(20115,7,7),(40269,7,8),(40302,7,9),(41622,7,10),(40644,7,11),(40022,7,12),(19656,8,8),(39267,8,9),(41617,8,10),(41649,8,11),(40411,8,12),(19634,9,9),(41582,9,10),(41663,9,11),(40416,9,12),(19714,10,10),(40774,10,11),(41892,10,12),(34656,10,50),(19917,11,11),(40354,11,12),(19822,12,12),(0x2c8313,12,45),(0x144dad,12,54),(0x11e303,13,36),(93569,14,35),(0x10e74a,14,36),(47054,22,22),(0x63cbb,22,35),(0x1511fd,22,36),(0xbe1ba,22,43),(0x3acee,22,50),(0xcfb4f,22,56),(0x194ca,24,24),(0x330e4,24,50),(0xa56dc,24,55),(87373,26,46),(0xb3f31,28,36),(0xd0431,29,36),(51919,29,55),(0x40a8a,31,35),(0x1bc4d,32,32),(12607,32,39),(0x28a4c,32,47),(0x90176,32,50),(0x38aee,32,52),(0x8cf84,33,35),(0xcdc6c,33,50),(0x235a1,33,55),(0x3969d,33,56),(0x1c2053,34,55),(30386,35,39),(0xe703c,35,52),(0x111bc5,35,56),(60270,36,38),(65084,36,39),(0xdb719,36,46),(0xed17a,36,47),(0xb69b3,36,50),(0x2feac4,36,56),(68163,39,43),(89813,39,56),(0x1e946,43,43),(0x938fd,43,46),(0x159f81,43,47),(0x1e8ac8,43,50),(0x244901,43,56),(0x4f20b,44,55),(0x53e1c,45,46),(18965,45,56),(0xb01e9,46,49),(86867,46,53),(0x7b43b,46,55),(53225,46,56),(0x47d2f,47,53),(0x5ea49,47,54),(0x226a1,49,49),(0xf9bba,49,50),(0x3b131,50,50),(0x13daab,50,53),(0x1e4192,50,54),(0x152539,51,54),(12421,53,55),(0x5b99b,54,55),(0x2000b,55,55),(0x2052d,55,56),(0x27c6f9,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(576,![10,-14,9,0,7,-12,-16,20,-24,-24,-25,40,38]),(23273,![2,-3,2,0,4,-2,-3,1,0,0,1,-2,-2]),(560,![31,21,-6,0,3,40,-20,-21,-37,-37,34,14,-23]),(0x2d482,![0,0,2,-1,-4,1,-2,4,0,0,1,-1,0]),(0x50cfe,![1,-1,-1,-4,0,-1,1,0,0,0,1,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t14283 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14283

namespace W113Vega13.C00.N14285
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14285
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14285.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5825d,0x110101020001,[.raw 2 0x35ddffd 8 0x139020136020104]⟩,⟨2,30339,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020139020104]⟩,⟨2,0x2093a,0x1001010101112,[.raw 2 0x1f77757 8 0x133020304013902]⟩,⟨2,9458,0x1001010100112,[.raw 2 0x1f777d7 8 0x133020139020304]⟩,⟨2,54179,0x110101011002,[.raw 2 0x35ddd7f 8 0x139020304013302]⟩,⟨2,0x1fb1c,0x101201010001,[.raw 2 0x377ddfd 8 0x134020138020104]⟩,⟨2,11507,0x1001120111000,[.raw 2 0x1f5f57f 10 0x1380135013406012d02]⟩,⟨2,21954,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,50168,0x1001020111010,[.raw 2 0x1f7f577 10 0x1350201380134012d06]⟩,⟨2,71376,0x110021000111,[.raw 2 0x35fdfd5 10 0x12d0201380135013406]⟩,⟨2,0x1eef8,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14285.length) := [(3838,0,0),(6477,0,1),(6745,0,2),(6610,0,3),(7514,0,4),(4604,0,5),(5872,0,6),(6050,0,7),(5072,0,8),(5281,0,9),(4493,0,10),(7157,0,11),(6931,0,12),(3187,1,1),(6340,1,2),(6439,1,3),(6519,1,4),(5445,1,5),(5933,1,6),(6191,1,7),(5528,1,8),(5533,1,9),(5412,1,10),(6654,1,11),(6630,1,12),(0x9640a,1,45),(0x1f8179,1,46),(3225,2,2),(6595,2,3),(6781,2,4),(5307,2,5),(5859,2,6),(6213,2,7),(5328,2,8),(5371,2,9),(5190,2,10),(6776,2,11),(6768,2,12),(0x3856e8,2,48),(3404,3,3),(6770,3,4),(5346,3,5),(5842,3,6),(6438,3,7),(5113,3,8),(5158,3,9),(5061,3,10),(6913,3,11),(0x127b85,3,12),(0x87ce48,3,35),(0x1a19e1,3,45),(0x23f1b6,3,46),(0x5d299,3,49),(0x129a9a,3,53),(0x42d763,3,54),(0x7c426,3,55),(3729,4,4),(4726,4,5),(5800,4,6),(6216,4,7),(4900,4,8),(5099,4,9),(4539,4,10),(7195,4,11),(7131,4,12),(3623,5,5),(6170,5,6),(5830,5,7),(6978,5,8),(6803,5,9),(7331,5,10),(4855,5,11),(4997,5,12),(3016,6,6),(5932,6,7),(6162,6,8),(6177,6,9),(6251,6,10),(5809,6,11),(5785,6,12),(3129,7,7),(5637,7,8),(5566,7,9),(5703,7,10),(6407,7,11),(6529,7,12),(3485,8,8),(6956,8,9),(7219,8,10),(4897,8,11),(4844,8,12),(3462,9,9),(7062,9,10),(4982,9,11),(4873,9,12),(3784,10,10),(4682,10,11),(4696,10,12),(3637,11,11),(7272,11,12),(0x754af,11,55),(3713,12,12),(0x2798c,13,48),(0x51d04,14,45),(73920,14,48),(84252,16,32),(3403,16,39),(0x7a145,20,36),(0x221e0,20,50),(0x39531,21,48),(0xbdde7,22,36),(0x1b7d0,22,48),(0x57a20,22,50),(0x42e89,22,55),(19158,23,48),(0x26860,24,35),(5695,24,39),(37067,24,44),(74481,24,48),(0x4e4a5,24,53),(0x293b7,28,48),(0xaca4b,29,36),(0x29254,29,43),(0x2055d,29,46),(0x3fdf1,29,48),(0x1d45d,29,50),(0x12c72b,32,36),(0x5d3eb,32,52),(18233,33,36),(0x1f9fa,33,52),(0x82a5f,34,50),(0xae3d9,34,55),(0x1a0c5d,35,46),(21201,35,50),(0x9e5e5,35,51),(0x354be,35,54),(0x3c07cd,36,46),(0x1ac8f8,36,53),(0x27ed58,36,54),(21389,39,44),(2368,39,46),(18395,39,53),(12316,39,56),(0x25dcf,43,43),(0x485ec,43,46),(68825,43,50),(0x64e5a,43,52),(0xab516,44,51),(0x5dab1,44,52),(0x77989,44,53),(0x48b47,45,45),(0x1963dc,45,51),(0x9b3f9,46,50),(0x6ecff,48,49),(0x1f9ea,48,50),(0x427fc,48,55),(0x455c5,48,57),(0x1c484,50,50),(0x2a4ae,50,55),(0x1bed5a,50,57),(0x1e4bf3,51,53),(0x9f447,51,54),(0x215d96,52,53),(82057,52,55),(0x30736,53,53),(98679,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(479,![36,17,22,26,37,-34,-6,10,-32,-29,-40,36,36]),(38931,![3,-1,-2,1,-2,2,-2,-3,-2,-1,4,2,1]),(771,![13,-40,24,11,-2,15,-2,4,-10,3,-13,-20,-5]),(1008,![40,-2,-4,-24,17,-22,3,-26,12,21,-7,-4,-25])]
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
theorem conclusion : AffineWireTree.Solves t14285 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14285

namespace W113Vega13.C00.N14286
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14286
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14286.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x4505c,0x112101010001,[.raw 2 0x35dddfd 23 0x5380a3405320531052e0220061d02160a021413013902]⟩,⟨2,0x1f9dc,0x1002010101110,[.raw 2 0x1ff7757 23 0x1390205380a3405320531052e0220061d02160a021413]⟩,⟨2,0x262b3,0x1001010201110,[.raw 2 0x1f77f57 32 0x13902783778320531052e052d0429028e24142301f0222a213020081d01f519]⟩,⟨2,59212,0x1001020111100,[.raw 2 0x1f7f55f 10 0x1360201320224020106]⟩,⟨2,36264,0x101201010011,[.raw 2 0x377ddf5 8 0x134020104013802]⟩,⟨2,0x20e69,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x311f7,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224040132020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14286.length) := [(17956,0,0),(34940,0,1),(36115,0,2),(36936,0,3),(35312,0,4),(36149,0,5),(36363,0,6),(35880,0,7),(35595,0,8),(35607,0,9),(35045,0,10),(35706,0,11),(35300,0,12),(0x1d2d81,0,45),(0x1260c3,0,46),(17274,1,1),(36225,1,2),(36844,1,3),(34856,1,4),(36419,1,5),(36931,1,6),(35676,1,7),(36151,1,8),(36127,1,9),(35361,1,10),(34902,1,11),(34700,1,12),(17779,2,2),(35333,2,3),(36125,2,4),(35483,2,5),(35299,2,6),(35773,2,7),(35616,2,8),(35612,2,9),(35928,2,10),(36151,2,11),(36157,2,12),(0x63844c,2,35),(0xb15b87,2,36),(17518,3,3),(36682,3,4),(35135,3,5),(34606,3,6),(35903,3,7),(35176,3,8),(35183,3,9),(35901,3,10),(36910,3,11),(36825,3,12),(0x7781d,3,33),(0x71ff8,3,44),(0x132265,3,45),(0x8c9d3,3,49),(0x7bc18,3,54),(17558,4,4),(36234,4,5),(36596,4,6),(35750,4,7),(35957,4,8),(35929,4,9),(35329,4,10),(35214,4,11),(35040,4,12),(0x15a3ce,4,52),(17702,5,5),(35155,5,6),(35779,5,7),(35594,5,8),(35590,5,9),(36001,5,10),(36184,5,11),(36295,5,12),(17312,6,6),(35782,6,7),(35455,6,8),(35469,6,9),(36263,6,10),(36446,6,11),(36718,6,12),(17884,7,7),(35684,7,8),(35681,7,9),(35671,7,10),(35862,7,11),(35736,7,12),(17939,8,8),(35863,8,9),(36107,8,10),(35685,8,11),(35954,8,12),(17935,9,9),(36139,9,10),(35709,9,11),(35953,9,12),(17903,10,10),(35107,10,11),(35275,10,12),(0x5eb75b,10,36),(0x278c2e,10,50),(0x20a2c3,10,52),(17778,11,11),(35208,11,12),(0xc870d,11,45),(0xa6d22,11,55),(17458,12,12),(0x36e7f7,12,45),(10768,13,55),(0x25f10,14,55),(0xe4d95,15,36),(59880,15,46),(0x3701e,16,55),(75265,17,55),(97460,18,46),(10816,18,55),(0x1fd6e,22,46),(0x18756,22,55),(0x70cb2,24,36),(67823,24,46),(65636,26,46),(0x26469,26,55),(48197,28,46),(0x220ba,29,34),(0x2497f1,29,36),(0xad4c0,29,48),(0x6b961,29,50),(0x40caa,29,51),(0x45a38,29,52),(0x3204c,31,55),(0xd60bf,32,34),(0x180557,32,36),(0x33160,32,46),(0x19357,32,48),(0x20016,32,50),(0x7ed6c,32,52),(0x8dddf,33,34),(0x7da57,33,35),(0x469d4,33,36),(23330,33,48),(0x2eb9a,33,57),(0x279f51,34,36),(0x30e8f,34,46),(0x52faaa,34,50),(0x78ff4,35,45),(0x1e1475,35,54),(0x1bcf18,35,55),(0x22c288,35,56),(0x2a8ce2,36,49),(0x23cb6f,36,50),(0xdca96,36,56),(52971,40,46),(29317,43,49),(0x6bf81,44,47),(0x6fb97,44,52),(0x9c986,44,57),(0x1d945,45,47),(0x1ca5e6,45,50),(0xe4988,45,57),(0x1bde8,46,49),(84335,46,50),(0x1b3647,47,49),(0xa09de,48,49),(25646,49,50),(0xd417e,49,52),(0xa06ec,49,53),(0x1e171a,49,57),(0xec360,50,50),(0xebbe4,50,55),(0x31dea,50,56),(0x735c0,51,53),(0x21c93,53,56),(8798,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(490,![40,-10,6,38,4,2,-2,10,-24,-24,-30,30,7]),(624,![22,40,-16,-39,29,-21,-38,1,-10,-10,17,25,33]),(71404,![1,-2,0,0,1,4,-2,-4,-1,-1,4,1,-3])]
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
theorem conclusion : AffineWireTree.Solves t14286 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14286

namespace W113Vega13.C00.N14289
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14289
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14289.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xe75d2e920a4f032051c,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020139020104]⟩,⟨2,0xeb659a0cd505b7b51ce,0x110101020001,[.raw 2 0x35ddffd 8 0x139020136020104]⟩,⟨2,0x9306b21e090a64c8758,0x110101010002,[.raw 2 0x35dddff 8 0x139020138020104]⟩,⟨2,0x12099f4e81b74ecdaede,0x110101011002,[.raw 2 0x35ddd7f 8 0x139020304013302]⟩,⟨2,0x237582bb09c7c78d6612,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020137020604]⟩,⟨2,0x19b0febdf34907c1f64,0x1001010121010,[.raw 2 0x1f77777 8 0x135020139020204]⟩,⟨2,0x6e61adda86b175dc808,0x1001010101112,[.raw 2 0x1f77757 8 0x138020104013902]⟩,⟨2,0x54751fba0cfe1d970c,0x110101020101,[.raw 2 0x35ddfdd 8 0x139020204013502]⟩,⟨2,0x98b3391cc856889d70,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xe6e224fde3608e9234,0x1011021000011,[.raw 2 0x1d7dff5 14 0x12b020139013801370135012c0a]⟩,⟨2,0x74b12eefbba76711d0e,0x201101010001,[.raw 2 0x3f5ddfd 12 0x1340201370133012e022308]⟩,⟨2,0x45d51e74bc24862da50,0x110121000101,[.raw 2 0x35ddfdd 14 0x13901380137012c012b0a013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14289.length) := [(0x7584e269962b562a7e8,11,33),(0x76c5d43e198437c5ff2,13,51),(0x4c4074e1e84d28b6bc,13,52),(0x1a759275acb1863e3a88,13,56),(0x19b12334ddec479eed80,14,36),(0x1126e233d330bc629a04,14,45),(0x9116939e2e7b18e7568,14,51),(0x136571b73e3ff5da934,14,53),(0x6aa837f178cf3809774,15,48),(0x5b9fc480c7978a68e80,16,33),(0xae31c10ebbf7b187f0e,16,55),(0x24fa3d1047237ce2524,17,35),(0x8e68ab7ef124aff0f64,17,49),(0x65b9e9df064acedd590,18,33),(0xf12b7b0c369e3025f68,18,43),(0x3fd8f1b758b76159e42a,18,46),(0x30e5a870131b5a92257c,18,55),(0x721493fb4713c29c68,19,33),(0x9ad938c507761f82f3c,19,43),(0x4d3845221422fd7e28d8,20,36),(0x2f80e304e333a0f0878,20,39),(0x12b08d97d2c1fb06d7f4,20,50),(0x49d227213e5b30f36a,21,48),(0x2a21693de620366a2096,22,46),(0xe3ab0cecdc7f48b5536,22,55),(0x660b157f64e984fa40a,23,55),(0x3f5c1910cb8b6fcc41c0,24,36),(0x21dd809d21cebea3b2,24,39),(0x284b5b9e28e833bf51ec,24,48),(0x2d916d7f6804d582f4e,24,52),(0xfe2418078f85a76f5dc,24,53),(0x22ee32757028e87f366,25,51),(0xbc8f303324fd6930aa8,25,52),(0x4802fa8a641e1f364040,26,48),(0x29d601ddf991f44dc3ee,26,51),(0x2080c71a6a64ec13f4f0,26,53),(0x124dba4fc205e152e294,29,43),(0x14a4ccc66f72a72c24d4,29,47),(0x1dbfb16ca4c42cb61454,29,52),(0x171074d6fb2da67ecfb0,29,57),(0x4bc4c84153e842f3622,31,43),(0x1e16a320828ab5a325fe,31,46),(0x1ebff05615564f4d9600,31,55),(0x8aea180cd97646aa0c0,32,36),(0xb8bf48389acc27bd6c,32,39),(0xd68fbecda2fa4b7fb3a,32,47),(0xd143a082bad6d8c8620,32,52),(0x23a67167ba4bbe44dede,32,56),(0x4abe69b7bee7914fcc7c,33,36),(0x69cf900231312a2ec7c,33,45),(0xe3a9fb79d970bc4de68,33,46),(0x36e42d50f1e8ae528ca4,33,48),(0x36be8a07b72a25c37a2a,33,51),(0x799caf9907b7cf3d75a,35,39),(0x6b0c11e6b7ff6d9fdbc,36,38),(0x10941c51b461ecda10c,36,39),(0x767f3e416e32d83de7dc,36,54),(0xfb5d9afcd5c2ee17a4,38,48),(0x20e956e51e29efb3b66,39,43),(0x7f5d9165b3444d091b4,39,44),(0x39420a6f3d949e8277,39,49),(0x4c5522053c1617f2585,39,50),(0x22c40ca2c9669ac5213,39,55),(0x12fa5785d8c31a669dd,40,43),(0x78d5c6d61e77c4131e7,41,48),(0x5172eaeca2506577ab8,42,43),(0x3c14e1d6324096aaed7,42,48),(0x178aa65be5846c7fb74,42,55),(0x774c049e7c839abaff8,44,44),(0x372489309d06d6c1152b,44,48),(0xc0306231c2e7727e909f,45,56),(0x37d2a953cbb369dc2d15,47,50),(0x5b580f54a3388e785259,47,54),(0x707f2405a2675f0e9c5,49,52),(0x10cb311baeb058beb85d,50,50),(0x70832482b2750631e8a4,51,54),(0x53eb5e3aead7875ea59d,52,54),(0x10e75bc27cb6010e1e52,53,56),(0xa12c9aa986e1263235f7,54,56)]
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
theorem conclusion : AffineWireTree.Solves t14289 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14289

namespace W113Vega13.C00.N14290
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14290
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14290.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x42489198a13a6,0x1002010101110,[.raw 2 0x1ff7757 8 0x139020134020a04]⟩,⟨2,0x357c42b322a3da,0x1001010201110,[.raw 2 0x1f77f57 30 0x139021e3219310f30052f0a2e01962446231e221620161d061546005f19]⟩,⟨2,0x381a3dd053b70a,0x112101010001,[.raw 2 0x35dddfd 8 0x134020a04013902]⟩,⟨2,0x14637f1539ef0c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x6377da6cd15db2,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020137020604]⟩,⟨2,0x1fd49cea026596,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224040132020104]⟩,⟨2,0x5fc80a4c7b3d6,0x1001020111100,[.raw 2 0x1f7f55f 10 0x1360201320224020106]⟩,⟨2,0x11749fba37d7dc,0x102101010001,[.raw 2 0x37dddfd 8 0x134020139020a04]⟩,⟨2,0xd0a856e6c59e,0x101201010001,[.raw 2 0x377ddfd 10 0x1340201390224020a06]⟩,⟨2,0x4875199b97fd8,0x100120111100,[.raw 2 0x37df55f 12 0x1370131012c020308012b02]⟩,⟨2,0x101d47dfbbf9be,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x86cc72aaa8c2a,0x201101010001,[.raw 2 0x3f5ddfd 12 0x134020139012e012d022208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14290.length) := [(0x3eff2f22d11ac14,0,46),(0x2bda6c39bd788ac,2,34),(0x26f19da8e9e9c58,2,35),(0x2450c2e2ce74566,12,45),(0x2a1e252fa44682,13,46),(0x9b812647605b0,13,48),(0x11787f5833d6f58,14,36),(0x4be8319dcb2034,14,52),(0xb125c492ff2c,16,46),(0x1136010c070dec,18,46),(0x859ceb34290d96,19,46),(0x7ecf219acc53e4,20,43),(0x48376863ae8a62,20,50),(0x74a23d5bef57e,21,48),(0x56fdab23126344,22,46),(0xa4f1421ceae580,24,35),(0x1bc6f57d30d6f6c,24,36),(0x8f36197140236a,24,47),(0x5aedf890872842,24,48),(0xfdcde161ef22c,24,57),(0x234f5380d7a2c6,25,48),(0x2a0a36c8c9a396,26,52),(0x1951f7bf6a7808,29,29),(0x837054c564dbfc,29,34),(0x11d8fb112e130e0,29,36),(0x20e8f87c61dfe,29,42),(0x322f37ba031490,29,44),(0x6e8ffd8fe8f662,29,48),(0x5ba08768cb18e4,29,49),(0x276c79f964051c,29,51),(0x37dfdb958c1864,29,52),(0x26977c4d89de0c,32,32),(0x63f3608fc42d6c,32,34),(0x119050bd8456e1c,32,36),(0x140102fb663db2,32,47),(0x4be61efbdce244,32,50),(0x219761431f390,33,33),(0x6bb4365f97b9bc,33,45),(0x78760054dc7e98,33,46),(0x2efa2a909e4b5a,33,48),(0xae025ee12b8c70,33,49),(0x72578f06431728,33,51),(0x7022aa9b0dbd52,33,52),(0x6ef716f7f15710,33,56),(0x1d8d8a496c66de2,34,46),(0x6619b112e5ace8,34,49),(0x6619b112e5ace8,34,50),(0x30075d3a707e88,35,44),(0x19bc6e5cf27948,36,38),(0x37db58070ea4b2,36,50),(0x290f748d79540c,36,54),(0x169f0a8be239386,36,55),(0x172f8840abb080,39,44),(0x4a0d6206a1de1,39,50),(0x1678d574f8fa6,40,46),(0x4bd4d069c6d1d,42,50),(0x389b7c018ebe0c,43,43),(0x509aadd4e761c1,43,48),(0x15de14287f87e97,43,57),(0xf2ff1293d1b43b,44,47),(0x878c069f7b4157,44,57),(0xc2965fbbc2ca99,45,48),(0xd2aaabeddb6309,45,51),(0x2288264ef9150ea,45,56),(0x8ca880133082a7,46,46),(0x1216aaa22f54e53,46,50),(0x5ca9432f53fc14,47,50),(0x1be5f25d3750b30,47,54),(0xebe01660bc1919,48,49),(0x184a24ddc4a96ea,48,54),(0x1a4a8f5495b663d,49,49),(0xb27c7b3afbfdda,49,51),(0x429cf00208818b,49,52),(0x15d789570d6f047,50,50),(0xba77e99210db79,51,53),(0x3ebd7fcfdcd2b4,51,55),(0x584650c21b16ef,52,55),(0x4bbcd17829f88b,53,56),(0x3e32b8e3d86613,55,56),(0x10fcf0553958cb4,57,57)]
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
theorem conclusion : AffineWireTree.Solves t14290 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14290

namespace W113Vega13.C00.N14291
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14291
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14291.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4ad74,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020137020604]⟩,⟨2,23750,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,23556,0x1001010121100,[.raw 2 0x1f7775f 10 0x136020138012f012d06]⟩,⟨2,31915,0x1001010100121,[.raw 2 0x1f777dd 8 0x133020138020304]⟩,⟨2,0x2e0fc,0x110101011020,[.raw 2 0x35ddd7f 8 0x138020304013302]⟩,⟨2,63618,0x1001010121001,[.raw 2 0x1f7777d 10 0x1310203040138020204]⟩,⟨2,42156,0x1001010101121,[.raw 2 0x1f7775d 8 0x133020304013802]⟩,⟨2,17304,0x1001120111000,[.raw 2 0x1f5f57f 34 0x1af3804f13503f432323103c22f322e01280927078424142002ac1808fe17012d02]⟩,⟨2,72597,0x110101020011,[.raw 2 0x35ddff5 10 0x138012f012d06013602]⟩,⟨2,33334,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1370130012f06012d02]⟩,⟨2,30406,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1ceff,0x201101010001,[.raw 2 0x3f5ddfd 12 0x1340201370133012e022308]⟩,⟨2,7065,0x210011000111,[.raw 2 0x3df5fd5 10 0x12d0201370130012f06]⟩,⟨2,40555,0x110021000111,[.raw 2 0x35fdfd5 34 0x12d0201af3804f13503f432323103c22f322e01280927078424142002ac1808fe17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14291.length) := [(1815,0,0),(1981,0,1),(2325,0,2),(2159,0,3),(3545,0,4),(2383,0,5),(2652,0,6),(3016,0,7),(2465,0,8),(2334,0,9),(2669,0,10),(2351,0,11),(2451,0,12),(0x254b3,0,43),(0x20792b,0,46),(1418,1,1),(2960,1,2),(2720,1,3),(2056,1,4),(3136,1,5),(2997,1,6),(2937,1,7),(3062,1,8),(2889,1,9),(3082,1,10),(2670,1,11),(2790,1,12),(1512,2,2),(2812,2,3),(2360,2,4),(3000,2,5),(2823,2,6),(2911,2,7),(2824,2,8),(2819,2,9),(2852,2,10),(2822,2,11),(2858,2,12),(0x374ef0,2,48),(1406,3,3),(2124,3,4),(2861,3,5),(2990,3,6),(3191,3,7),(2892,3,8),(2815,3,9),(3002,3,10),(2974,3,11),(3000,3,12),(0x53404,3,22),(0x3c271,3,34),(0x19a75d,3,46),(0xf6bc4,3,47),(0x28ff80,3,49),(0x4e8c6,3,51),(0x281d09,3,55),(1610,4,4),(2426,4,5),(2489,4,6),(3285,4,7),(2270,4,8),(2125,4,9),(2664,4,10),(2908,4,11),(2866,4,12),(1462,5,5),(2713,5,6),(2759,5,7),(2794,5,8),(2717,5,9),(2818,5,10),(3124,5,11),(3022,5,12),(1385,6,6),(2762,6,7),(2851,6,8),(2906,6,9),(2791,6,10),(3129,6,11),(2985,6,12),(1205,7,7),(2771,7,8),(2994,7,9),(2491,7,10),(2471,7,11),(2517,7,12),(1460,8,8),(2903,8,9),(2924,8,10),(3168,8,11),(3022,8,12),(1447,9,9),(3011,9,10),(3157,9,11),(3063,9,12),(1396,10,10),(2900,10,11),(2836,10,12),(968,11,11),(2306,11,12),(0x11e0c4,11,43),(1262,12,12),(0xbd926,12,43),(67142,14,43),(54800,14,45),(0x82344,20,36),(84884,22,46),(50780,22,52),(78214,24,36),(0x57942,24,47),(0x3838b,24,50),(91576,25,48),(92754,29,52),(0x7f3d6,31,46),(10654,32,36),(12774,32,39),(71958,32,55),(97131,33,46),(0x374f6,33,48),(99289,33,52),(0xbb0d5,34,43),(44390,35,39),(0x1be4c5,35,48),(0x170e25,35,55),(0xba60e,35,56),(16570,36,39),(0x344ff,36,46),(0x7c6c2,36,48),(0x21c571,36,54),(0xd3c1c,36,56),(2067,39,39),(8263,39,50),(31955,39,56),(6890,40,46),(91721,43,43),(45312,43,45),(0xba7f8,43,48),(0xa7b28,43,50),(0xfafef,43,51),(0xcee83,43,56),(0xb7d6e,44,48),(0xd8d4c,44,55),(55972,45,55),(0xbc5ee,46,47),(65994,46,49),(30068,46,50),(0x2471c,46,55),(0xc1b41,46,56),(0x1652f0,47,48),(0x79df0,47,50),(16276,47,53),(0x1aa106,47,54),(0x296a21,47,56),(0xa39a0,48,49),(0x1a9756,48,54),(0x161ea0,48,56),(0x74444,49,54),(0x362ed,50,51),(0xb82f8,50,52),(0x5818c,50,53),(88691,50,56),(0x79a8b,52,56),(0x25eb5,54,55),(0x6b385,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(886,![25,21,2,5,3,-15,-19,-6,-14,-7,-12,40,20]),(10,![13,-35,2,15,19,-11,-1,40,-22,-9,-22,-7,-1]),(986,![25,9,1,11,40,0,-4,-32,1,11,-13,-24,-19]),(136,![19,-10,-35,3,-8,-40,20,2,15,31,14,5,-1])]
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
theorem conclusion : AffineWireTree.Solves t14291 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14291

namespace W113Vega13.C00.N14292
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14292
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14292.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x24fdf73c03be780fa074,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x209175f61215b331a0bc,0x110101000021,[.raw 2 0x35ddffd 8 0x136020135020204]⟩,⟨2,0xc633af98cdd21b624fa,0x1001010111002,[.raw 2 0x1f7757f 10 0x1310203040136020204]⟩,⟨2,0xfa9bf0ee1f1159dfb6a,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201360203020206]⟩,⟨2,0x15ec9fe3cb98858794e2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xc7434d8202b038b6f9c,0x110101211000,[.raw 2 0x35ddd7f 25 0x283628350a32052f052e01280a240a231e2002184b15013302]⟩,⟨2,0x15fe2cc0d34a995d558,0x1001010200111,[.raw 2 0x1f77fd5 25 0x13302283628350a32052f052e01280a240a231e2002184b15]⟩,⟨2,0x1fea4235467211846002,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x3aad1c25cee4ac2b08c,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x1f95a7dd35abd8d291c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x9ab81562b77c8652dc,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14292.length) := [(0x3456fe28b93089d61ff8,3,13),(0x72cebae68fd224e08544,3,15),(0x5d5c117cbd88967098,13,22),(0xfadfe81c8ee52b5e3ba,13,53),(0x5b0a717af9830272094,13,54),(0xcc8049ff51844b5c438,14,14),(0xd3517d5388630d5624,14,16),(0x9731a39930d06ac0f14,14,26),(0x1c8d0cc2e166c7c57dc,14,31),(0x261b99fc5ba9e0b37a0,14,46),(0x17f76611546e0d385364,14,49),(0x1823511a7b6f588ac1ec,15,22),(0x6614645be808f6f2bc,15,39),(0x144afc83028f6e2c482,15,50),(0x288b0fc32233368f626,15,52),(0xc0da85fa2951abc7e4,16,39),(0x2bd16c36baa554e89e6,16,43),(0x3cd60c4624c2a4bbaa8,16,46),(0x1e25704afa4e2562fe78,18,45),(0x8ca0e11e8c79679a606,18,46),(0x71f190cc92668ec11e0,19,53),(0x3e1fdb76a07ea832b1cc,20,24),(0xb3a9d3d18396c3be3a8,20,32),(0x1fb31589e8239e1914c0,20,36),(0xf99020864fd207ee8d6,20,43),(0x58b30805d09f974b228,21,50),(0x976a77adbe62a5338ea,21,54),(0x1415234bb257888a96f0,22,25),(0x527266f8918e3ae82f0,22,26),(0x1c5a314bf48e9753e478,22,31),(0x357e8a621c1238aed4c,22,33),(0x57c3f0294ce5b1118f50,22,45),(0x4c0f60aac50474ff39cc,22,49),(0x5081af8523ff98b200b2,22,53),(0x2a775c67ce1f458551e,23,50),(0x1b5389c6ace30f21a7c4,24,24),(0x3edf62e14b19933a80a,24,38),(0xff4162aa65f70d4d60,24,39),(0x7aaf1aeb82d0396ed338,24,48),(0x8f11ea512cfb28bf0e32,24,50),(0xabb57430c0f2135fd6c,25,48),(0x53d87f0c24a7da7bea86,26,46),(0x929e0d57c792abb447ea,26,48),(0x12b8a3dc65af2c66ce02,26,50),(0x1b7f54890c47de085c6e,26,53),(0x6412b748eed993d1038,28,34),(0x55a96b8762bcbb49c22c,28,35),(0x1f3d5bf44d292dea97aa,28,53),(0x4a9f3924d9597bfea88,29,34),(0x5a6763f2db113f5c1b58,29,35),(0x2f8e22b6dd9cdd473daa,29,48),(0x5c804973de8ed1a318c,29,53),(0x96a6f9639b6a3cff276a,29,54),(0xee0016fb12b847b490c,30,48),(0x524ab51884bf08da8c0,30,50),(0x1f16b8573a6622d6f8be,31,50),(0xe957e9604b702680d14,32,32),(0x992c3295667e3ec6790,33,33),(0x676e6616b0cf1201c4,33,34),(0x23da681ef5145e20f6f6,33,46),(0x69fb4f331ecd5749a36,33,50),(0x2d1d549804ce4c8f07e,35,39),(0xa2e456338e8f96800,36,39),(0x52c6be144b8c7ea257c,38,46),(0xb0c89f6c57e4592335f,38,48),(0x5303738084335ebbd22,38,50),(0x12e2b7369e7a060d43bc,38,54),(0x12c646313eb8918f457,39,43),(0x921e4ed65a106baf112,39,45),(0x30b0f56fc40f0035837,39,46),(0x17fcf1c3290b9cdfbf7,39,49),(0x2fd21c0639e8b70862b,39,53),(0x2b2c6065d83ca6c8c54,40,46),(0x292e2419becdcd765b0,41,46),(0x3857dd6da4ddf44a694,41,48),(0x4770a8b5256edaad762,41,50),(0x12270ad17b09e87bcfa,41,54),(0x25d41008638c945bd3,42,46),(0x1dc60e6d829eeb0fed,42,50),(0x6d8b8e88d29d54458bf,43,43),(0x117115544eb1220a4be2,48,53)]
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
theorem conclusion : AffineWireTree.Solves t14292 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14292

namespace W113Vega13.C00.N14295
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14295
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14295.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x66cff235c11ec88,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201350203020106]⟩,⟨2,0xd38c33b223bf658,0x1001010111002,[.raw 2 0x1f7757f 10 0x1310203040135020104]⟩,⟨2,0xbd4bd267c970e60,0x110101011002,[.raw 2 0x35ddd7f 25 0x19360a350f320a2f052e1e240220021d06183c032315013302]⟩,⟨2,0x5e8d3710261aff0,0x110101000112,[.raw 2 0x35ddfd7 10 0x1350201040131020304]⟩,⟨2,0xf0e3427d887eb90,0x110101001112,[.raw 2 0x35ddf57 10 0x1350203020106013102]⟩,⟨2,0xe668fef026c1880,0x120001010011,[.raw 2 0x37fddf5 30 0x1360201af3532323231322e05280227032614205a184616018c14048d17]⟩,⟨2,0x43fb0c267d6a60,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14295.length) := [(0x18f45e6d9fe12080,1,34),(0xb3d6fede80a2ab00,1,53),(0xbeda14e2db597bf0,2,55),(0xd239d3f052436c0,3,3),(0xe8baffaa261a8dc0,3,16),(0x6108db6f9a6255d0,3,24),(0x2a15a9b81f65b010,3,29),(0x1a13b63dc83c43960,3,34),(0x1e2a83a40112cb948,3,46),(0x3102df06f9d36dd8,3,50),(0x2753453ecdac4510,3,52),(0x1723f0492a5d7430,14,55),(0x125c149a58eccc,15,39),(0x37cd2b5c7c873260,16,34),(0x2b2092bfaa18444,16,39),(0x13d664e164b97000,16,51),(0x6cf656abba07f7e0,16,53),(0x482957eb2044a2d0,16,54),(0x6ab3db872758900,16,55),(0x6bcba096cc709a0,18,54),(0xc217ff49ca32120,19,54),(0x26d38df79064b3a0,20,34),(0x4c8d278c7a01b0,20,39),(0x2dc3952a7375fe80,20,53),(0xb74d2c719d20c70,20,55),(0xb95dd47e88b9df00,24,34),(0x611e08a8b853f140,24,36),(0x6947adf2103e6ca,24,39),(0x8066cf55d8dbbd40,24,53),(0x555095279c6fb9f0,24,55),(0x509cf89f02060720,25,34),(0x127494b9c537f880,25,36),(0x1ed0a58d893af560,25,48),(0xaf9f88df6d1cc80,25,50),(0x509f59a7599d3d80,26,34),(0xcfc01a19e0f71a,27,39),(0x71d3c6c84262a40,27,53),(0xb0c8d71989d9910,27,55),(0x4b1fdacf3eeda4,29,39),(0x40c5e581ef7bcc0,29,48),(0x2b56506fef71ab20,29,53),(0x98947c2781414e0,29,55),(0x15ca066a08a2b4a0,31,52),(0x1f5502ebe6130e40,32,52),(0x1caf4c8c117166e0,34,46),(0x10548fd26ed2dc1b0,34,48),(0x682986c25f90e900,35,46),(0x93cca00614e26650,35,50),(0x74a82da45e0ec700,36,36),(0x7cdebb829e3b3c,36,39),(0xb2d63cf683f4b9c0,36,43),(0x4f82e8d01bf04140,36,46),(0x9350ee7f8a81e160,36,48),(0x947b726e9a6e8300,36,49),(0x760bc76f247c7090,36,50),(0xd74c6f9bde148,39,39),(0x376e94f8054944,39,41),(0x34ed64a6a27f1a0,39,43),(0x1c2999a2a491a5c,39,45),(0xf5e233e3339ee3,39,50),(0x206e69923ad281f,39,53),(0x5ac978165d27730,42,54),(0x1f03c09326de89f0,43,43),(0x1d3d527f03982130,43,47),(0x53c60aaf96e88540,43,48),(0xf3ce86eb1221d8,43,50),(0xfb1d1ea6ecbce60,43,51),(0x16712fa2d8470478,44,55),(0x6d7c411d4ec0af30,46,52),(0x16b84d7f0f8c3700,47,48),(0x67e0b87ac1bdb2c0,47,50),(0x1134c2a3c14a8bf8,47,54),(0x2213287fa6443da0,48,48),(0xc9ff6671728f8b8,48,54),(0x4ab4a41809773cc8,50,50),(0x669a0df90e42d040,50,51),(0x10cd0505c7eae598,50,54),(0x52d585466442f88,51,54),(0x2159a4bdd2e60370,51,55),(0x18e200ebb20bd850,52,52),(0x178ffc7f4a3a6750,52,54),(0x7ff2be61abf3aff0,53,53),(0x59e3d73181d9ace8,53,54),(0x100a8c6c50b04b28,53,55),(0x6536e28711c0f2a8,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t14295 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14295

namespace W113Vega13.C00.N14296
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14296
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14296.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xc2690888187505f75c,0x1001010111002,[.raw 2 0x1f7757f 10 0x1310203040135020104]⟩,⟨2,0x109d3faa64c6746191a,0x110001020011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x54b72dbd864526ed32,0x110101010002,[.raw 2 0x35dddff 28 0x23375a363c3523342331232e01283c240c1d0a18019b150133020304]⟩,⟨2,0xf8e672904a0e9f4ac0,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201350203020106]⟩,⟨2,0x1601c4af81c37a0804e,0x110101000112,[.raw 2 0x35ddfd7 10 0x1350201040131020304]⟩,⟨2,0x95cb245faec75399b4,0x120001010011,[.raw 2 0x37fddf5 30 0x13602323702c53532323230322e0b28092601961801821602841407cf15]⟩,⟨2,0x80b724ffe4889ea1cc,0x110101000102,[.raw 2 0x35ddfdf 10 0x1350201310203020106]⟩,⟨2,0x571c0fd051d510833a,0x110101001112,[.raw 2 0x35ddf57 10 0x1350203020106013102]⟩,⟨2,0x105d4089432d75d5fc4,0x110001010012,[.raw 2 0x35fddf7 29 0x13602463578333232462f01273c24081f26180817081001c80301a517]⟩,⟨2,0x49e32d73e26c81cd68,0x101201010011,[.raw 2 0x377ddf5 12 0x13402010401370133012e06]⟩,⟨2,0x12603b0ee2189768bc,0x1101201010001,[.raw 2 0x177ddfd 12 0x1340133012e060137020104]⟩,⟨2,0xa8643d3a43cbacf17e,0x1101201010011,[.raw 2 0x177ddf5 12 0x1340133012e020108013702]⟩,⟨2,0x6986f622f7632b2b4,0x1101001210001,[.raw 2 0x177ddfd 29 0x3c363c3505333c310196301e2d012a161a0c16301201f0150137020104]⟩,⟨2,0x100b1acaf4d9ebad4b8,0x101201010001,[.raw 2 0x377ddfd 12 0x1340201370133012e020108]⟩,⟨2,0xce9295bdb3ca12d73a,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x210091e8cc5083b8a,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13702323605332d30142d0127121a08161a130a127313]⟩,⟨2,0x103d68144fb3e26522,0x110101210000,[.raw 2 0x35dddff 21 0x3c371e363c3001293c240a200c1d550f0133020304]⟩,⟨2,0x20781b4b6a4c914bc0,0x101101010002,[.raw 2 0x375ddff 14 0x13402013701360233012e02030a]⟩,⟨2,0x5de6d18059a841b690,0x101101011002,[.raw 2 0x375dd7f 14 0x134020304013701360233012e08]⟩,⟨2,0x1a0ace4c5523024894,0x10110201110,[.raw 2 0x3dd7f57 29 0x1370201043c363c3505333c310196301e2d012a161a0c16301201f015]⟩,⟨2,0x26c8b7579cba0df6c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x5af3a10f8b1a139d8e,0x1001010101112,[.raw 2 0x1f77757 28 0x13302030423375a363c3523342331232e01283c240c1d0a18019b15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14296.length) := [(0xcdb1d7cad90dda8640,1,39),(0xc90f16e0c66f80787e0,3,13),(0x539ccf47b0834744804,3,26),(0x1df3da9692d050527ce,3,40),(0x1100e09721ec35120e,3,41),(0x3cbf7e05d81577a7b9a,13,51),(0x586d852bfedf048628,14,14),(0x479816c613a2349ba8,14,33),(0x22a24d63f8ed17d0fca,14,51),(0x66d227dea263371a2b2,14,53),(0x4d071e99a73bd77df5c,14,54),(0x2279b3562edac53f92,15,48),(0x14a60c8cecbb5447c0,16,25),(0x5c3c2e88e4af162624,16,26),(0xf8a2f274d70be9271c,16,31),(0x1d829339771ba942c22,16,44),(0x35d406fa5332bd83e02,16,45),(0x240dbe4b88dd2f6a650,16,46),(0x36e30d8759b539887ce,16,53),(0x12bf102ccf43e40630a,18,54),(0x36d7a8f946a235a3e98,20,48),(0x10326f61bdf83a7c07a,21,54),(0x1d5de11b61b31daf998,23,36),(0x4f90fa194ecd020842,24,39),(0xf1cf2a14756923b854,24,48),(0x1533c444ee4136d31c8,24,51),(0x29d4532ab933f6d97ec,24,52),(0xc31e6aa4773b98ce7b6,24,53),(0x18c612027d4d69f76c,25,29),(0x2e8e4c0f8df7a26dc,25,34),(0x101375fa0f9213c880,25,39),(0x12be0815c9110e4ce10,25,47),(0x108dd2a04a26b89b7f0,25,49),(0x49362b717212cc807f6,25,50),(0x264ca0a6f391d78f950,25,52),(0x173bb37719a263ace88,26,26),(0x50375433f722d3dd8fe,26,48),(0x2a3c9094c798dc28f8c,27,52),(0x3dffee912dfa6c7b5a,27,53),(0x1d913f84baec17ea566,28,48),(0x45b29bdf9aad32114de,29,43),(0x72fc6276cc547c45700,29,53),(0xd02f4aa2ee69e92a10,30,36),(0x6e9acffceb35a736ee,30,48),(0x18e04c8d00779a9c84e,31,46),(0x3ec51d98dcc230c79a,31,54),(0x147b1d07fd7c3db2a50,32,52),(0x18f90d68a512b44ea7c,33,48),(0x4c7d15b56ebc8c325ae,33,52),(0xe16721d05c81fdade0,33,53),(0x102c3b3e8e72bb6e81c,33,54),(0x7bd8a9176ceb3356ea,36,38),(0x186ba1946705372702,36,39),(0x78b72ccf36ec9e9dd4,36,40),(0x40b7e3971d5f6e44e9,38,48),(0x65b864c3cfbc48925c,39,43),(0x78cb721dc1876ecdce,39,51),(0x3fa00b7cb1d4ca7a0,39,54),(0x52049a95060b0d5e7a,39,55),(0x63d4aed48447d0ff7b,40,48),(0x7b4cb7480bf338c8f0,41,48),(0x711add45cba4e8bb2c,42,54),(0x84b0ec61feaa277103,43,43),(0x32f3b2d7a8f4d89bf9c,44,52),(0x173b4c09b54777ac4d8,47,49),(0x100428e1db8cb20cdcb,47,50),(0x73203c528e5b5299404,49,49),(0x3e8a853ab461aa6e3ea,50,50),(0x49e39d5eb56916d36ae,50,55),(0x68f874219d47aad991e,55,55)]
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
theorem conclusion : AffineWireTree.Solves t14296 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14296

namespace W113Vega13.C00.N14301
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14301
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14301.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xb5c841775f510cf0a2,0x110101000012,[.raw 2 0x35ddff7 23 0x13a023c351e3205311e2e01283c233a1a18180a037813]⟩,⟨2,0x64bb5bbde9447408d96,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0xcb436744319847070,0x110101001012,[.raw 2 0x35ddf77 12 0x13a02030401390133013106]⟩,⟨2,0x61eda5e01d0da28c58,0x110101011200,[.raw 2 0x35ddd7f 6 0x13902013302]⟩,⟨2,0xac97881ee5a87dd7f4,0x110101021100,[.raw 2 0x35ddf5f 8 0x139020131020104]⟩,⟨2,0x1c4ad9bb5213eeb5fcc,0x110201010001,[.raw 2 0x35fddfd 12 0x13a01390131060136020104]⟩,⟨2,0xdb2955dd2a4d493202,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x7110e0cd3d34e41f96,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13102013a01380136022308]⟩,⟨2,0xaf1dac87289b32f28e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x29b4501538a0dcf0afc,0x1001010110002,[.raw 2 0x1f775ff 15 0x13102013a0138013501330403020b]⟩,⟨2,0x50f6afd7486ef0102e,0x1001010111002,[.raw 2 0x1f7757f 15 0x131020304013a0138013501330209]⟩,⟨2,0x84b45c269bbad9aa3c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x9b622171ac16ce273e,0x120100111100,[.raw 2 0x37df55f 8 0x139022204012b02]⟩,⟨2,0x5f601b0c3e7226d8d2,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020139022204]⟩,⟨2,0x1bae755372a59109510,0x1001010101112,[.raw 2 0x1f77757 12 0x133020304013a0139013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14301.length) := [(0x152cebddacbc5d2ff644,3,13),(0x25d61ccc18a53b609f4,13,14),(0x22c9f5c844adc9e25c,13,26),(0x1cac78f2bc1b7c1d8e8,13,52),(0xea2fa110d2ab9b9cb36,13,58),(0x64b43de30c3585a694,14,16),(0x42f1c25c19d4e164fb4,14,45),(0x1cfd24605f92ab56202,14,46),(0x10d8b128d663c475e6,15,54),(0xc57d49c26c3f691400,16,22),(0x12d7a0bcfe08ad0aea0,16,26),(0xa33b4256421302ab1c,16,31),(0x125a23d3326b7fdf6da,16,33),(0xb3f2ed9b438eb6b5,16,38),(0x220a96bbfe5899536a,16,39),(0x99ec78de23b49a7c3d,16,57),(0x235ab31784ee853bce0,18,35),(0x52877fc6d6751aaf09c,18,45),(0x3913fc92d28a4c1202c,18,46),(0x502b4e512b5569c562,18,57),(0x1b6e6e53e0072143be4,20,24),(0x19fc2739d23f501cc2c,20,25),(0x4b7b84e2aa7158d62c,20,39),(0x5874827317bbf76399c,20,49),(0x2698411b29215469b2c,20,50),(0xeed2072a2d4ca97f10,20,58),(0x2633feb9498bed27e32,21,58),(0x1bb040493b982c1dee8,22,26),(0x82481fd2d8bb821aa8,22,31),(0x53bcf5b2a0ecc3830ae,22,45),(0x3a49727e9d01f4e603e,22,46),(0x666bccdca52b6e73c2,22,49),(0x58f695150de6fd995c,22,50),(0xfbc29ab79e85ce2072,23,46),(0x2d8a321f4d6c0905c8c,23,50),(0xf5e2581c00dfc00864,24,24),(0x74d6454d249cb34304,24,38),(0x5e7dfc1e87577d0040,24,39),(0x74125368617bbf25038,24,46),(0x4590c5f7ea2d24cd878,24,48),(0x72d542be06ec3cc431a,24,50),(0x221ace8a2cb45fdcc6e,25,48),(0xdcfa817f0efc159616,25,58),(0x654b7c46178a47a38ac,26,35),(0xd2a4dca9701983bcc2c,26,48),(0x1b71119a6cb3e10b56a,26,50),(0x1eb1380d4d80361fd24,28,35),(0x42cfe6e48b4eb2eff3c,29,48),(0x6c3a0ea3de04a32ce50,29,58),(0x1da3b032689d2151b9c,30,35),(0x9c9a97b2f2c90aba66,30,48),(0x1753d4ca7890d8c14a8,30,50),(0xbe957e4ba86868762e,31,50),(0x852fba6128fb5336cc,32,32),(0x29d22dd8a2ec858a9a,32,39),(0x164869959b46ed63ee8,33,33),(0x2ce0810d20907beaf02,33,46),(0x652ea1028be74c88f8,34,38),(0x55a827c2501a2afec,34,39),(0x716874574f4f0a1704,34,40),(0x32c10a889215726b6c,35,39),(0x939ea2981997e6272e,35,40),(0x18417e409061368882,35,42),(0x9b2c5bbc06b42d16d6,38,48),(0x4e2da67cce5f6aa3ac,39,45),(0x47ec1292e15eed8294,39,55),(0x3f9568aa577ba55397,39,56),(0x17dea9f3af120ffee7,39,57),(0x379c034e3fb1c83a5f,40,46),(0x294bee533069d6c2d9,40,50),(0xa650b4c2499327c405,41,48),(0x39e28258af46f440b,41,50),(0x35f56413fa5394e6a2,42,46),(0x6c0c6a191ffd5bed70,42,50)]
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
theorem conclusion : AffineWireTree.Solves t14301 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14301

namespace W113Vega13.C00.N14303
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14303
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14303.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3031adc3a4124a,0x110101000211,[.raw 2 0x35ddff5 8 0x135020104013a02]⟩,⟨2,0x31a4a1d3978390,0x110121000011,[.raw 2 0x35ddff5 10 0x1320224020106013a02]⟩,⟨2,0x3dec89306f5826,0x110101011200,[.raw 2 0x35ddd7f 6 0x13902013302]⟩,⟨2,0xbc90e815d390f8,0x1001010111200,[.raw 2 0x1f7757f 8 0x13a020135020104]⟩,⟨2,0xb1027ae952378a,0x111021000011,[.raw 2 0x357dff5 10 0x132020104013a022404]⟩,⟨2,0xb7ff41aa90195e,0x110101011002,[.raw 2 0x35ddd7f 10 0x13b0139013106013302]⟩,⟨2,0x32130400218b9c,0x1001010120001,[.raw 2 0x1f777fd 6 0x13102013802]⟩,⟨2,0x8dc9f2cb799134,0x1001010110002,[.raw 2 0x1f775ff 15 0x13102013b0138013501330203020b]⟩,⟨2,0x16a7592effa2e4,0x1001010111002,[.raw 2 0x1f7757f 10 0x1310203040135020104]⟩,⟨2,0x60e27fa09dc9ee,0x120100111100,[.raw 2 0x37df55f 8 0x139022204012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14303.length) := [(0xbd4e495ab244e0,13,48),(0xdd14b6e0a27ae0,13,51),(0x1bb7e421f9171b0,13,59),(0xf2aa25e915e350,14,55),(0x7ae02dead79f92,15,46),(0xb2da6bfded88d8,15,48),(0x1ebab294ec17900,15,59),(0x2f8daa860fc5e8,16,16),(0x43d33a2924b4bc,16,22),(0x395b93a6018ece,16,49),(0x553ba6be1798e6,16,50),(0x1d8afa66a76350,16,53),(0x122db251df8071e,16,58),(0xc40a4ae9946c3c,20,24),(0x347e0766b0fb50,20,25),(0x283cc51d85750a4,20,35),(0x4869e5f35cdcc5c,20,36),(0xb3021a2dc7b684,20,44),(0x252d27a5874348,21,34),(0x3cce19f6b99b08,21,48),(0x42985d8c43430,22,49),(0x1108fc9434cb118,23,34),(0x1b742951ed9ce4,24,24),(0x400fe6d0cef758,24,29),(0x2545ad62e9d348,24,32),(0x1a0cfc3f284fd5a,24,46),(0x2bddec16b33cdc,25,29),(0x17a5f1af2f0719c,25,34),(0x5c0f8a6ed9e0fe,25,43),(0x656a982066ed96,25,48),(0x13dfe53fc83b67e,25,52),(0xea86693a89b6,25,53),(0x757bf0619e6354,26,26),(0x94b9476b5e0898,26,34),(0x1ad2f5ffbdac724,26,46),(0x7eb5b92ad83624,26,48),(0x43c7dbb06d5758,27,48),(0xa71c88ac313c08,29,44),(0x16d5754dc11afac,29,48),(0x1aaeca1e565a9a8,29,54),(0x2047dcd250eedba,29,58),(0x3d75851ee7d0f00,29,59),(0xa4e73e8cc410f6,30,59),(0x1d8815343aad380,31,34),(0xab46cacfcfadaa,31,50),(0x13d2785e2086ec,31,59),(0x2ef859ff9cfa38,32,34),(0x1eee569a468e0c8,32,36),(0x1b71a5a12a8fc3e,32,48),(0x6a025601e5cbbc,33,46),(0x16af8d1fb4dad0,33,59),(0x353a284671ccbec,34,35),(0x4981c759de0f6e8,34,58),(0x3717b5069f146a,35,49),(0x1a5dc39c1f9992,36,39),(0x10a80bbcd5bb0d4,36,50),(0x70d035e5d033c70,36,53),(0x4d2b819534f596a,36,59),(0x3389d997e55e92,39,43),(0x20140c53c68ecb,41,48),(0x14cc6caf7b23816,43,43),(0x1c6f20563b4f721,43,50),(0x21cf032b863d667,43,53),(0x10ac1b7639113c8,44,48),(0x69207b7cc37bd5,45,47),(0x2924d3474797a27,45,48),(0x163c97a6ae48983,45,50),(0x37beaa46f4a6ca3,45,51),(0x26a9fadd81eb38c,45,53),(0xea2ec9513f10c2,45,55),(0x64dae1c98e6f43b,45,59),(0x17f15a90921a56e,46,47),(0x102105dcf14cd2e,46,52),(0x5f00f622b76adb7,46,59),(0xacd3556f899947,48,56),(0xb91239200dec81,49,49),(0x21c9aecf7c4e67,50,53),(0x434b773a2e7790c,50,54),(0x2f69a22137e4eb,51,55),(0x55bbcdba8b7448,52,56),(0x20d3315954caf71,56,59),(0x8c609f3dec11e2,58,58)]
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
theorem conclusion : AffineWireTree.Solves t14303 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14303

namespace W113Vega13.C00.N14306
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14306
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14306.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x3b731655d9c24f0,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201350203020106]⟩,⟨2,0x4f0f22cdbb92298,0x110101020001,[.raw 2 0x35ddffd 8 0x13d02013a020104]⟩,⟨2,0x169d4fe99313980,0x110101020011,[.raw 2 0x35ddff5 8 0x13d020104013a02]⟩,⟨2,0x34417cf36ef03c4,0x1001010120001,[.raw 2 0x1f777fd 6 0x13102013802]⟩,⟨2,0x212946d3aec3ddc,0x110101000211,[.raw 2 0x35ddff5 8 0x135020104013a02]⟩,⟨2,0x184f01fbc2b79b0,0x110101010002,[.raw 2 0x35dddff 8 0x13d020133020304]⟩,⟨2,0x1f139153b6cb350,0x1001010101112,[.raw 2 0x1f77757 8 0x133020304013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14306.length) := [(0x307540d788cf2b0,1,16),(0x246da60670434898,1,18),(0x1d0b666d10870198,1,49),(0x3e413240496e9e8,3,13),(0x2539f70bdc7558a8,3,14),(0x37ccf170cf57cc0,3,15),(0x4f8bbbe052bd320,3,16),(0x34c426eef0e18fa8,3,26),(0xcbc5a992f8e0d0,3,31),(0xcc9c73e4a36b160,3,45),(0x8cd998c9090b780,3,58),(0x17f3cf57af86caf4,3,59),(0x2a3b73e195fd458,13,36),(0x46f564bc4260f64,13,48),(0x16d024fed9b857c,13,51),(0x6f93f47d8b7677c,13,55),(0x99b6344b52650,16,16),(0x582108e638ef28,16,25),(0x24b66e841179d18,16,35),(0x2745f6a59f71784,16,49),(0x3d2d18d11c6140c,16,50),(0x22691a995bcecbc,16,51),(0x39719d8e784c050,20,34),(0xcba27d5c16eedc8,20,36),(0x64db0baa761708,20,39),(0x17219acd1159784,20,48),(0x13ca2370f803998,21,50),(0x6d57b4ad0c605d0,22,50),(0x4d9615fa6539388,22,55),(0x2226b32985eb6f4,23,50),(0x90150fe9236498,24,39),(0x1632a40cf7b7048,24,48),(0x2b0c083f8086ea8,25,34),(0xd07f1f52c1f4f0,25,36),(0x1c33b206d20e4cc,25,48),(0x943a7022b8c1b1e,26,48),(0x4713fd855e9f8bc,26,55),(0x1d95781dbb6c558,29,29),(0x1c499d8349ecc78,29,34),(0xcd33092ef75e0,29,39),(0x37641c6754b7ea8,29,43),(0x2768d3eedb3e408,29,53),(0x6a0b45fb6d45000,29,55),(0x3e94b0725b278c,29,60),(0x4f5f3ed4368f4b0,30,48),(0x78a378658a772c,30,50),(0x4486ff696212700,32,34),(0x2f0c580d75a6e8,32,39),(0x2dcb5f908a3e238,33,50),(0x180b20941522910,33,55),(0x9c23caeba96d4,34,41),(0x1062bc113b172d7c,34,46),(0x1cc29713ca106be4,34,59),(0x3c544a469e9b018,35,36),(0xd19bc5025a89744,35,43),(0xf667b16cc002fc0,35,46),(0x14abbb02a7407ac0,35,47),(0x9e5b97569ea7e64,35,55),(0x27dad4b9e6f04fc,36,39),(0x14db10cc86f55174,36,43),(0x31e918852269582c,36,46),(0x2735f02f2a911828,36,58),(0x26d60768d2d6f5f8,36,59),(0xd5fb84276ee9d5,38,48),(0x6d6f9ef4407ba6,39,46),(0x98a129aef8301e,39,48),(0x11f0e026444c9d6,40,50),(0x6e0892e503c3b8,41,50),(0x898d788f600c50,42,50),(0x39d40300ab5faca,43,43),(0xfd6c1ee72b4b32,43,55),(0x1aa73c01ccc36ce,43,60),(0x203a9e482e00c34a,45,51),(0xf566f1b070b1aca,45,55),(0x1a8fb83f31b75494,46,47),(0xa9e2b8aa65532d2,46,52),(0x21bb74f4efd27a86,46,53),(0x142a1d641f857dbe,47,59),(0x13380f7bc120a66,48,56),(0x211efc67e3c620f,48,58),(0x738ddcfc4c246fe,48,59),(0x2cac0cd079063298,51,59),(0xca5c84bbbacda56,52,58),(0x10822d48e88f27da,52,59),(0xeeb3d05763534d4,55,56)]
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
theorem conclusion : AffineWireTree.Solves t14306 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14306

namespace W113Vega13.C00.N14307
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14307
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14307.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xa3a7082db46ab7abe7682,0x1001010201110,[.raw 2 0x1f77f57 31 0x13d020293350293310829072807842407842328216e20018c1d281c06b915]⟩,⟨2,0x3895f1758d56470bce2992,0x1001010101210,[.raw 2 0x1f77777 21 0x13d02053b05390f3505310421021d0219020f1411]⟩,⟨2,0x2c852327943acdd495ded2,0x1002010101110,[.raw 2 0x1ff7757 21 0x13d02053b143a053919350532052f0128161d3c11]⟩,⟨2,0x35edc3456bf1d33d12e19e,0x112101010001,[.raw 2 0x35dddfd 21 0x53b143a053919350532052f0128161d3c11013d02]⟩,⟨2,0x160a28345a85816e29369a,0x110121010001,[.raw 2 0x35dddfd 12 0x13801320131022408013d02]⟩,⟨2,0x50e8cee79b96d8625c3ac0,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201350203020106]⟩,⟨2,0x4f6c83053c273f5d3da72c,0x1001010120001,[.raw 2 0x1f777fd 6 0x13102013802]⟩,⟨2,0x10eebc9b65d86908b66280,0x1001010111200,[.raw 2 0x1f7757f 8 0x13a020135020104]⟩,⟨2,0x133797bda1f4832e7b3a8a,0x110101021110,[.raw 2 0x35ddf57 6 0x13802013102]⟩,⟨2,0x31db0fc55f1aabc2ef6a90,0x110101000211,[.raw 2 0x35ddff5 8 0x135020104013a02]⟩,⟨2,0xb16023c1a03e1993fcee,0x120100111100,[.raw 2 0x37df55f 8 0x139022204012b02]⟩,⟨2,0x69a65bf4cd8deb7233e04,0x110101201110,[.raw 2 0x35ddf57 23 0x143d0a35052e142414230220021e061d0a030f13013102]⟩,⟨2,0x5cc668689c07795d36a60,0x1001010100201,[.raw 2 0x1f777fd 10 0x13d0135013106013802]⟩,⟨2,0x1ac1482ce079abb5373f0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0224040132020104]⟩,⟨2,0x69ecb4d9a2f6603d90148,0x102101010001,[.raw 2 0x37dddfd 8 0x13402013d020a04]⟩,⟨2,0xd23be2f7d4b7fcb0f564,0x1010210101110,[.raw 2 0x1df7757 10 0x13d0224020a06013402]⟩,⟨2,0x143ddf5b0bc0cb490b60b8,0x110110201100,[.raw 2 0x35d7f5f 16 0x13d01390132022402220a013c020104]⟩,⟨2,0x1386f3ed259ac0014e7cd8,0x1001002110001,[.raw 2 0x1f7f5fd 12 0x13c02013d01380132022408]⟩,⟨2,0x3e7f58250cbaff822bd34,0x110112001110,[.raw 2 0x35d7f57 12 0x13d01380132022408013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14307.length) := [(0x457403455c8fb7fe185f98,11,26),(0x89a70c3c2340528fb06d0,13,14),(0x3a4c5e489b87c16c825f4,13,18),(0x8d41a5acb9cca862b7a4,13,19),(0x4a4dd3c50059f210368c50,13,47),(0x748dfc9dbd262e222829c4,13,51),(0x63179feda0b8469ee8db22,13,53),(0x18a79311c3ecc53693b26c,14,16),(0x3bbf088ac99083ffbd6b20,14,26),(0x46cba3387cd6c9aed31a44,14,33),(0x5f0988326286400a5339ea,14,45),(0x15a5d01d8abaa876a22ecc,15,34),(0x5c3e882af2d982d94cdc42,15,47),(0x1a13a98382ce15d21b6b54,16,33),(0xc6e33a853ec23c78d869c,16,53),(0x3f75656dfd940aee957cf8,17,46),(0x11aaf9d589b3004e5e259c,18,45),(0x20d01e99e571796898f774,19,46),(0xb15364ec348198bd1d5d0,19,48),(0x44cc7f5b5dcd77e5c8b9fe,19,59),(0x5b370d187fa5125822910,20,43),(0x21e167c8c1885537eefaf2,20,50),(0x122d64d6351d72094e1798,21,46),(0xb0f4c069b8acba5ae5386,22,45),(0x2aff20761f265bf67d0c0,22,46),(0x22d43118b9843309cbc40,24,32),(0x49f041bbc9d387fec1b44,24,39),(0x7e1d84743bd33d189258bc,24,60),(0xd8f3e0fe2574c98f1f64,25,29),(0x53c1b14f46279d61731b8,25,52),(0x4a112354bdbc10cffec4aa,25,60),(0x5c1aef4347ec2cec6b2dc,26,26),(0xdbfea4713dfba40d3eab8,26,46),(0x26964792f972d03ebb6ab8,26,48),(0x41ac1f68b62e839f69b522,26,49),(0x345cf4a387ebf67135cbe,27,50),(0x225c8a9a550b69c878a7ea,28,46),(0x6f9266e23051efe31c41d4,28,59),(0x30fc8111a828fa27fe439c,29,29),(0x61ce97df1cf4e026930fa,29,39),(0x496b243cf588351aba30e,29,41),(0x6d4994f30d7e01c6678706,29,44),(0x57455bed30b22f132192e6,29,55),(0x895dc7599a7a6326e21d36,30,53),(0x1834ff61fae6d2e380a0de,31,50),(0x48bb890c98cb6f1c9133c,32,39),(0x33aa57d9b3eb82728448e4,32,48),(0x1c281409c6407cb77ae2222,33,46),(0x31f1efc22d4664a604771c,33,48),(0x9a146ed24774fc396a5e1e,33,53),(0x558756aaec535e0d0f6a66,34,38),(0x482f23cc6df65b8b097c5e,36,38),(0x13dc4c59281f666cb3379c,36,40),(0x2157763c8812e537d26bd4,36,42),(0x525e654a77ceb91a76005,38,46),(0xb130b61dfae5a17b09066,38,48),(0x1387d88b751d935c3341a0,38,61),(0x1b2ac910669a11b6d548e5,39,43),(0x75ca0ec8941172cf4b3b2,39,46),(0xb7cc1775f28043969fb7e,39,50),(0x208bf917b0f14c17d0c2b3,39,59),(0xca9300566a1b8f0981650,39,61),(0x11d5ac579744fd4e14faab,40,46),(0x26873d21498c662c7f3612,40,50),(0x1e9187929a8dbcb3c2648,41,43),(0xd3618a5d997217d58ff69,41,48),(0x23018d0de73a41ad14508,41,50),(0x1a238a0469c55ed2bc99f,41,52),(0x6fcaaab8d88c19213e61,41,53),(0x4a41a25db37376419dab1,41,60),(0x1008674444e9b7aa155159,42,46),(0xc53a2b196779650e31469,42,50),(0x28cb4b794b2a7074c692d4,43,43)]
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
theorem conclusion : AffineWireTree.Solves t14307 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14307

namespace W113Vega13.C00.N14308
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14308
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14308.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x23c893b9006bc88,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13102013c020604]⟩,⟨2,0x30863d8f183104,0x110101000112,[.raw 2 0x35ddfd7 10 0x1350201040131020304]⟩,⟨2,0xd839bf1ef85be8,0x110101001112,[.raw 2 0x35ddf57 10 0x1350203020106013102]⟩,⟨2,0x1e88be3f5062426,0x110101011200,[.raw 2 0x35ddd7f 6 0x13902013302]⟩,⟨2,0xdd5aa4e911e5f2,0x1001010111002,[.raw 2 0x1f7757f 10 0x1310203040135020104]⟩,⟨2,0x67b8f9d9e13830,0x1001010111200,[.raw 2 0x1f7757f 8 0x13a020135020104]⟩,⟨2,0xa4659821ab6806,0x201101010001,[.raw 2 0x3f5ddfd 12 0x13402013c0133012e022308]⟩,⟨2,0x67f4384ff5b2dc,0x1210010101110,[.raw 2 0x1df7757 12 0x13c0133012e022308013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14308.length) := [(0xfecccfe7a153dc,3,13),(0xaeb4e4bfdce6ee4,3,22),(0x688f7f553ff170,3,26),(0x2c2940a951868a4,3,29),(0x27c58e4760f7d690,3,49),(0x1bea993b522131ee,3,60),(0x794960bf89c4182,12,60),(0x17a92fc15ce142,14,53),(0x1995753753c5766,14,55),(0x3711c7e764da8ca,18,46),(0x1f9e121825d75e8,18,60),(0x17802e2771bb2ac,20,36),(0x1d95a534671b04,20,39),(0x9c869b84e61516,20,48),(0xa1b320a779e724,22,26),(0x14769cc8af36c0,22,51),(0x133e367a4da1cb2,22,52),(0x141dcf414d7643c,22,53),(0x1b76e9fb5d47d40,22,55),(0x1f0852ae59619dc,22,60),(0x7f5d358fe698c,23,48),(0xab13104c15735c,24,29),(0xa315993a6f86a0,24,34),(0x1d1d0266d892448,25,48),(0x668520706f796f8,26,47),(0x790f485110406e6,26,48),(0x29f6ab31c64a8f8,26,53),(0x16a42944bf0464a,26,55),(0x1dd599d8e1e0154,26,60),(0x2681b215279524,27,48),(0x5489bcc7f20b5e,28,48),(0xb7caf09b50830,29,29),(0x156a810d9a3d74,29,43),(0x2c52d8e12e0dcc,29,47),(0xf4ad2d2533c472,29,48),(0x2defb109c1e1692,29,52),(0x2659dc9d4db55a8,29,57),(0xc1060653944370,30,46),(0x2fc86808665dd8a,31,46),(0x732e52f5aa8932,31,50),(0x2313d9d1e1ab2f2,31,60),(0x41d3f54e8974f8,32,39),(0x2064f854a9f5548,32,46),(0x19b1f081cf9394c,33,46),(0x4701a0da68ecc8,33,47),(0x1464512dd7ff00ea,34,43),(0x148dd74a27c5211a,35,49),(0x32e4d817f2cb06c,35,59),(0x794960bf89c4182,35,60),(0x47da4db951026b4,36,36),(0xbc4304873dfe7e,36,39),(0x6051412ecdc0906,36,43),(0x4abbc1c7a69f886,36,46),(0x6824fb9c00fee,36,50),(0x85cb1dfc6781b64,36,54),(0x259217090e7ea1,38,48),(0x1dcaba7b25c4a,39,39),(0x16602ec6e75a5f,39,48),(0x3369f5d2d1ab90,39,50),(0x4ab75b6056ff3,40,48),(0x519ec04c45ba56,41,48),(0xa322896ebff8075,43,43),(0x1e2fd794ea83ff0,43,49),(0x1608b1f795dda6a,43,50),(0x38ff7bf86b7868c,43,51),(0x5a91f8f039f0401,43,52),(0x843c811b022620,43,53),(0x277357f99beb497,46,46),(0x1967054edf0718,46,52),(0x557aeb1af85824,47,52),(0xb6382407a17c3a1,47,59),(0x2b44940747da16d,49,55),(0x24223569cf91870,49,60),(0x4c50c75872af30,50,50),(0x317a755bda6c3cf,50,51),(0x5d19e4c2e3a215a,50,54),(0x1d2e50157e2b140,51,51),(0x50db6a9336cea1c,51,55),(0x171ab335099dcbd2,51,60),(0x7231283de435d16,52,53),(0xf2c7adac2fa4ee,52,55),(0x1e81d94362af05e,53,55),(0x23e0e7e83c48547,53,60),(0x7bc60cccab6eb6,55,55)]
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
theorem conclusion : AffineWireTree.Solves t14308 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14308

namespace W113Vega13.C00.N14310
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14310
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14310.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x12bfd94b4f918d2f976,0x110201010011,[.raw 2 0x35fddf5 8 0x13a022404013602]⟩,⟨2,0x6d675fe15b06bad782,0x110101001112,[.raw 2 0x35ddf57 10 0x1350203020106013102]⟩,⟨2,0x1539da29f1d199ad62,0x110101021110,[.raw 2 0x35ddf57 6 0x13802013102]⟩,⟨2,0x29cfc667a9885c7b2c,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013902]⟩,⟨2,0x176418c9de3637cce1e,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201350203020106]⟩,⟨2,0x574c126bd7dc541df8,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13902012a012901280127012614214620141a01af11]⟩,⟨2,0x22929dc5738916676c,0x110101000112,[.raw 2 0x35ddfd7 10 0x1350201040131020304]⟩,⟨2,0xa66fd305b3816928c6,0x112001010011,[.raw 2 0x35fddf5 6 0x13a02013602]⟩,⟨2,0x5836f81e6203361abc,0x1001010101012,[.raw 2 0x1f77777 10 0x1390203040135020404]⟩,⟨2,0x618bc8c50a0f1154a0,0x1002110101100,[.raw 2 0x1fd775f 6 0x13602013a02]⟩,⟨2,0x46da11066bcf0bbeae,0x1001210101100,[.raw 2 0x1f7775f 8 0x13602013a022404]⟩,⟨2,0xf1a9c24e892a88e52,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x73f23bf9160844bc46,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14310.length) := [(0x98c23d7ac173c832be8,3,13),(0x29dc0ad2e4f0f0873f8,3,15),(0x2994b3f2c9cc78d2bb8,11,26),(0x1eea65dee74d1fd878,13,26),(0x19340ed9697394fbe4,13,48),(0xe4aa5ef9985c55747c,13,52),(0x3651ce970ce44ead444,13,53),(0x459597e46ec40bf8eea,13,57),(0x12583a16b367fc0444,14,16),(0x312a5fe74fe3ce3cd30,14,45),(0xe3530bcbf1b7e00648,14,46),(0x10492bf5d6e01e2a436,14,56),(0x3401f87c287fc96617c,15,48),(0x16f60655e839b042aa,15,50),(0x206606b11b7567d56c,15,53),(0x520843848230f47f04,16,22),(0x77234bd54920eb1bf4,16,33),(0x1710ea24393e9617806,16,45),(0x33e4e2bc5ad045ce36,16,58),(0x105cca96175246591a,18,56),(0x16728a127756723dd0,20,30),(0x4d297da09672151118,20,31),(0x6ff28f1adbd7450154,20,48),(0x7f1652e44f272eaaac,20,50),(0xc30aed5f75a0f31fe8,21,36),(0x4d1c969267e752dfc8,21,50),(0x2036b548c3a84214430,21,57),(0xfe19edabefc141a452,22,45),(0xfe19edabefc141a452,22,46),(0x6d0afb3d8d2d699440,23,24),(0x3c6c3144f95234e6fc,23,46),(0x699295a1362a98b00a,23,50),(0x52b19f0e093616d714,24,32),(0x215170bcd5e2ef6a6a,24,39),(0x255ca93c254a1fc9ad6,24,48),(0x476bb1a101d0f99a6a6,24,53),(0x350ae884c85f38333da,24,54),(0x2730adef742823323f2,25,48),(0x321d64d3591ab8f7fe,25,50),(0x3717004f00af66a862,25,57),(0x7b2d0bf002e58d5910,26,26),(0x4aabc38881d00ae670,26,46),(0x1b171787447a6afd314,29,45),(0x162a6098d7e56f55e36,29,48),(0x13ae600981fb216ce8e,29,53),(0xec4f1a95e43fa925bc,29,55),(0x13eb7a578d81eced888,29,57),(0xe8fa00c38ce3edc52,30,43),(0x11f33faa2d929a5a7aa,30,50),(0xded6848c5ca9d28f4e,31,46),(0x822efdb7a6b71034b0,32,32),(0x33ece16d793266c6e,32,39),(0x4672796175350542e8,32,44),(0x187275b720b23338636,32,50),(0xace278be85fc9cd7ba,32,57),(0x2120bb6677e1b67a4c,33,33),(0x20b1825dca5c9368e4,33,45),(0x1b2d1a3c94e4d2516b8,33,46),(0x26f9ac0940626d13bba,33,52),(0xa3f134175bf3c639f2,33,55),(0x3a5bba8c1b834adc1c,35,41),(0x12af8f7589463dbe2c,38,46),(0x3920c506de5ce16772,38,57),(0x16bf38eff5cad7f85,39,39),(0x1049b0652c44baf524,39,43),(0x52ec321d1008b23de,39,46),(0x134371ffcd1f32d0c1,40,46),(0x13d0532cf1d5841a04,41,50),(0x1f6cf37bc6e5be7a7b,41,57),(0x17c5ba7c20ab1b46af,42,46),(0x22d3c2be386258d0b2d,45,47),(0x21afb18ec64431e6cb0,45,53),(0x117de65c3259a2c8352,48,48),(0x44c4be5b9641f2839a3,48,58),(0x29574ea3c38ec3d3d91,52,58),(0x20771fba5d5ca5c34cb,53,56),(0x74741ee8294bd0caf5,55,55),(0x1c42acaef37c7f2ff95,55,56)]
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
theorem conclusion : AffineWireTree.Solves t14310 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14310

namespace W113Vega13.C00.N14311
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14311
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14311.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xf3bdf2cc2d986,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0xec857defd3b4c,0x111021010011,[.raw 2 0x357ddf5 10 0x1320204020106013a02]⟩,⟨2,0x1791195c6f2b74,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201350203020106]⟩,⟨2,0x15431fdf6a57ae,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13902012a012901280127012614214620141a01af11]⟩,⟨2,0x5aeb6014be5ac,0x1001010101012,[.raw 2 0x1f77777 10 0x1390203040135020404]⟩,⟨2,0x1025a798a25260,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0204040132020104]⟩,⟨2,0x38a6e0a5f174c,0x110101001112,[.raw 2 0x35ddf57 10 0x1350203020106013102]⟩,⟨2,0x77125b3e88dfc,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x3e0a2c8dd30ec,0x110101011120,[.raw 2 0x35ddd5f 6 0x13802013902]⟩,⟨2,0x766663aea3dbc,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013902]⟩,⟨2,0x188cb5e59bff6,0x110101210100,[.raw 2 0x35ddddf 21 0x5370a31052d052c0620021d02140f0f0139020304]⟩,⟨2,0xd9d7b6304120,0x1010210101110,[.raw 2 0x1df7757 10 0x13a020a020106013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14311.length) := [(0x10327e0b6be04fc,3,13),(0x997e36e2148f8,3,15),(0x581b4364753e7c,3,24),(0x78b36eb7dd20,3,26),(0x84d38991bece18,10,58),(0x871b9baf50378,11,26),(0x2bee897553ed8,13,33),(0x3fd36f915d0188,13,48),(0xad807409ba652,13,52),(0x3da31a595228f4,13,53),(0x5154e4daa4876e,13,57),(0x55bc3ad09cef4,14,14),(0x570e1de8c3598,14,26),(0x1056bac637cdc4,14,33),(0xdd29fe70f3950,14,45),(0x11c709edd4abdc,15,35),(0x2403ba252780a6,15,46),(0x164b4c5605808a,15,48),(0x24a41c8346bd02,15,58),(0x149ddfa52e6aa8,16,35),(0x1eaf5cdecce71a,16,45),(0x73fd8c21a4090,17,29),(0x2e40fe736d30e,18,50),(0x23e6877672cf42,20,43),(0xfcdfd78e13892,20,58),(0x339aa31be1334,21,50),(0xd9a426dae446a,21,57),(0x19171b4f73564,22,31),(0x15ea956b99202,22,39),(0x23e6877672cf42,22,52),(0xd5b8a707edd9c,24,25),(0x18f4ad4d149124,24,32),(0xc9040b38b6b70,24,33),(0x120f140507e4c,24,39),(0xde0031939259c,24,47),(0x2420cc9114a29c,24,48),(0x2b5172f55e1962,24,52),(0x20efba18146b70,24,53),(0x1402816e7b5240,24,57),(0x460d50ac134890,24,58),(0x12599ff6ae5e84,25,29),(0x10d1455ba5f564,25,46),(0x3a31d3cc784fcc,25,48),(0x2d24c7d3862058,25,50),(0x11a843c4c43b16,25,57),(0x11f46f46723fe0,26,26),(0x124a3f175a5638,26,29),(0x1750d28aac202c,26,33),(0x64d44dc3fcb4e,26,46),(0xe0c87118a3664,26,52),(0x3fe0715dfc7e90,26,57),(0xb0f0b15d72458,29,33),(0x117850f5ae2f0c,29,44),(0x8d11d7e8cf030,29,48),(0x2da966826d9600,29,52),(0xf2624b0b37dc4,29,53),(0xaeee3891887e,29,55),(0x1d8e0e5ae89b6c,31,50),(0xd656930988562,32,46),(0x2b0625ea771e38,32,48),(0x2019bb6aed9b4e,32,50),(0x50dae278cdd2ce,33,46),(0x10a5c39401a64a,33,50),(0x4e70c5f9e2a3a,34,45),(0x613945c497ca6,35,38),(0x354e8eab3f5b4,35,40),(0x13f310e4823a1,39,43),(0x5a093bf6cfaef,39,56),(0x1e230c1af3d51,43,54),(0x555d1c0faaa4f,43,57),(0x1fd697e6158d61,45,46),(0x22d2643b26e78a,45,55),(0xe9294b4431cca,46,49),(0x2a17592ae56955,47,56),(0x1227ba41f392e9,48,49),(0x4207d0803c86c0,49,58),(0x1c489e5032eb1b,50,53),(0x7b76d2339fe4b0,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t14311 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14311

namespace W113Vega13.C00.N14313
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14313.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xa180b211d882c919054,0x110101000201,[.raw 2 0x35ddffd 8 0x135020139020104]⟩,⟨2,0x8852c24628078d1a824,0x1001020111100,[.raw 2 0x1f7f55f 10 0x1390201320224020106]⟩,⟨2,0x232f05b3af66d58e9a6c,0x1001010111200,[.raw 2 0x1f7757f 8 0x139020135020104]⟩,⟨2,0x2e02aff7595b6291a34,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201350203020106]⟩,⟨2,0x50f1929659fb3d1496c,0x1001010110012,[.raw 2 0x1f775f7 10 0x1310201040135020304]⟩,⟨2,0xad231fa0d909c75aec,0x110101011102,[.raw 2 0x35ddd5f 25 0x37390a3837350532052e022832210220021878130138020104]⟩,⟨2,0x5d406771a18814ed94,0x110101011112,[.raw 2 0x35ddd57 20 0x12a01290128012701265a21141a01af0f013802]⟩,⟨2,0x68575a735eba6b5bb28,0x110121000011,[.raw 2 0x35ddff5 10 0x1320224020106013902]⟩,⟨2,0x7ddec90427346bd843c,0x1001010100002,[.raw 2 0x1f777ff 20 0x13802012a01290128012701265a21141a01af0f]⟩,⟨2,0x5b164b350d798992138,0x1001010200001,[.raw 2 0x1f77ffd 21 0x1380201270a2116200a1d0a1a0a190a100a013711]⟩,⟨2,0x21a760a01be2e847d000,0x2001010100001,[.raw 2 0x3f777fd 25 0x1380205393737372e012716210a20141a0a180a0d3c016e15]⟩,⟨2,0xb65799606a0615e02d0,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110138020104]⟩,⟨2,0xe7f7adda74b3351b0d8,0x110101211110,[.raw 2 0x35ddd57 21 0x1270a2116200a1d0a1a0a190a100a013711013802]⟩,⟨2,0x132675ab99de8f0af084,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224040132020104]⟩,⟨2,0x17bbda3caa19fa332b8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xdb9ac2f2b7e7ec55970,0x1000120111110,[.raw 2 0x1fdf557 10 0x1390224020106013202]⟩,⟨2,0x162a437569fc038af02c,0x111021000011,[.raw 2 0x357dff5 10 0x1320201040139022404]⟩,⟨2,0x11f327ea5822dbdf2c7c,0x1001010101002,[.raw 2 0x1f7777f 21 0x13802030405370a31052d052c0621021d02140f0f]⟩,⟨2,0x299728b1ac75eabdc98,0x110101200011,[.raw 2 0x35ddff5 21 0x23380537052e06210620041e041d28010f11013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14313.length) := [(0x152262f8741b5b299de8,1,38),(0x159ea79d6c0015027a748,3,13),(0x16735b4819744d9bc348,3,15),(0x998ee008497a85c9dd8,3,26),(0x77674a5b34af36a8aa4,3,40),(0x519885677708e705094,3,41),(0x290aae011c1459cd778,13,22),(0x316fb418c9e22576cf5c,13,48),(0x41326c41da56e7f81120,14,55),(0x26bb852ac126229a3aa8,15,46),(0x9a132f7e41fe9ca77c8,16,22),(0x1299565114dcf6e80518,16,26),(0x1d1a171e09590d73b730,16,33),(0xe1f7f064d8d97ed578,16,39),(0x3bf4709d5435c1ed560,16,55),(0x869ab28b9b7277a7f00,18,45),(0x1c57ff33b85fd965e404,18,57),(0x3306c8f901701f7eace8,20,24),(0x9a132f7e41fe9ca77c8,20,25),(0x1796ea76dfb79731c48,20,30),(0x3bac6c69834d9226720,20,32),(0x114a1e01c9f66596558,20,39),(0x25259de0679e8f31850e,20,46),(0x12e2f09b455936b2f826,21,46),(0x3bb1f9062336e9036e4,21,50),(0x330b4360b6a20844a0dc,21,56),(0x407239a466aeed5efc34,22,45),(0x1b52fb29b343b6964ec6,23,46),(0x17101f4a0bbcfa703c28,24,24),(0x7e70e8f4f5ec8b3788,24,29),(0x21d6580951a3817125f8,24,32),(0x21398095ebd1d6b37b58,24,34),(0x288b01d081ea707c0c9c,24,47),(0x1ac158e8f09de17eb2a0,25,29),(0x7763f20c466dd206dc8,25,35),(0x168f374df120ffab3f8,25,39),(0x365d41fbc874c26f5b0,25,56),(0x3eda757f46375e7320,26,26),(0x135224b982ebf1d5d542,26,46),(0x1ccfca5099cd00fcbf48,27,56),(0x31625d1bf8f64f33d74,29,38),(0x1f9cdc43a603cd009e0,29,39),(0x2beff304b8615df9f24c,29,43),(0x55cd8a2bba616e122efc,29,44),(0x1f5ed7e23db718c4820,29,45),(0x2a7acc3496697eb91008,29,55),(0x379f3db7df6f81acbd8,30,32),(0x3cbde41f99339101010,30,39),(0x17adb2c977f39fd18de0,30,46),(0x4263d0f8bd43d35e940,31,31),(0x15b7c54b54182e4545c0,31,50),(0x7f35712a9ff6ef0b7b84,31,53),(0x1ea52ca7de0b165493d0,31,56),(0xd4515674fa2a7eee608,32,32),(0x386867a4bbc48f020d8,32,39),(0x4bf79c6c6f3b3a0ec258,32,46),(0x73b3e3fda69569300d64,33,46),(0x24ca14ad526999ef9f88,33,50),(0xcd630e1a058a170d2dc,33,55),(0x17287a98ba1f3ef1940,34,38),(0x52941c7b6fc92100428,34,39),(0x557e120215b711ae2d4,35,38),(0x3593f6d11e4b55b5c7f,38,46),(0x4805cc1ae898de1a772,38,48),(0x135650b3d0a93ba7cdd0,38,56),(0xf8b8467b87c4b0be210,39,45),(0x1b6f6a65b919169abc1,41,46),(0x1e8920813990115d4b6,41,48),(0x2b1cf550340c6616ab0,42,46),(0xbe2cf0b9a346ad0438,42,50),(0x16a7b002dd21a920abc,42,55)]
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
theorem conclusion : AffineWireTree.Solves t14313 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14313

namespace W113Vega13.C00.N14314
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14314
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14314.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x5bb87b9c2aeb25ade,0x110101010012,[.raw 2 0x35dddf7 12 0x13902040401380203020206]⟩,⟨2,0x12fe17c7cfd5b6877c,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0xa64b5e17f6a5a3896,0x110201010011,[.raw 2 0x35fddf5 8 0x139020404013602]⟩,⟨2,0xa1127d747a4de5782,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0x341519170ef59a8d0,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201350203020106]⟩,⟨2,0x8d834485c615882aa,0x1001010200001,[.raw 2 0x1f77ffd 21 0x1380201270a2116200a1d0a1a0a190a100a013711]⟩,⟨2,0x379c949ed415cf6ca,0x1001010200011,[.raw 2 0x1f77ff5 24 0x138020104012a012901280127012614214620141a01af11]⟩,⟨2,0x431b4dab57b0f81ce,0x1001010100002,[.raw 2 0x1f777ff 20 0x13802012a01290128012701265a21141a01af0f]⟩,⟨2,0x2323f73fc1aa12590,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x12e3b29bbcee77d7c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14314.length) := [(0x445208c15ea952ec8,1,39),(0x3e22a9eb3b748d4f8c,3,13),(0x7dedfc0e40e074490,3,15),(0x117e284878f2d9880,4,39),(0x34a81ea04a292f878,13,14),(0x6c926d361991490dc,13,18),(0x4c1f27ed8abf17974,13,22),(0xa6dea096344288bac,13,26),(0xed8676348488d910,13,39),(0x17c6742b2376ff0a98,13,56),(0x1dc44f15faa4db232a,13,57),(0x192f98cfa6934a750,14,16),(0x239334cda9065ee58,14,26),(0x1a76c2a86bf148799e,14,45),(0x52f9aae2619d8d904,14,46),(0x1f7b7f0390381d124,15,48),(0x1d615b403a2219444,16,22),(0x192f98cfa6934a750,16,32),(0xc97cc67d349a53a8,16,33),(0x994b9bdc670ef0b22,17,46),(0x158e7924d405cd097c,18,35),(0x12beaf7f48c8483116,18,45),(0x68a003454aff2db2c,19,35),(0xbd6f5c18750bde68,20,30),(0x11f0c98853152a546,20,39),(0x45eecd24b74f27a1a,20,56),(0x1581d0652efc732b0,21,50),(0x10c98ed866d87409c,22,25),(0x2558de8e2a7efe61c,22,31),(0xd91b31d6dafc6c320,22,45),(0x274164ac58b847f56,22,46),(0x1cc1fdb4a9a64a15ba,22,56),(0x7dedfc0e40e074490,23,35),(0x1f7b7f0390381d124,23,46),(0x9f9ae9e613ba9e74,23,50),(0xea98d5a9f0286c4c8,24,24),(0x314521c6c04757084,24,38),(0x13c251087f1cebc64,24,39),(0x175d6fa2002ada554c,24,46),(0x16f31edb72d471e81e,24,48),(0x2bd6bf2e3a1ed8a9e4,24,50),(0xd63759947e0101592,24,55),(0x1d095824ea29c64812,24,56),(0xc97cc67d349a53a8,25,29),(0x1f7b7f0390381d124,25,55),(0x2323405b29abb71a4,26,26),(0xf34cec3050060e962,26,46),(0x19c72f97d70166f1fe,26,48),(0x77fa56057987ed778,26,50),(0x10d47f6b70488558c6,29,48),(0x525173ff4c63b7b6c,29,56),(0x18d62d618bf3842892,29,57),(0x6f10b3acbbec5d218,30,35),(0x5c46c17fd5c172ab2,30,50),(0x3e1e804118344a974,31,45),(0x7c5e5a8c8802ae32,31,46),(0x16316108609153c24,32,39),(0x7367dc90f35b81a,32,50),(0xa050a68ad1d389dd8,32,56),(0x1b57dbb4be0b2c9dc8,33,46),(0xb8f4a6ffa9578a660,33,50),(0x3b8a6dec2bb975b3e,35,39),(0x4786938c6b9d3ea2,35,40),(0x10f84a565cd2d20ea,35,42),(0xbe5a4ff834bafb77,38,46),(0x18a584a83323e5d6c,38,48),(0x189c94d3f57e0e78b,38,50),(0x1c07164e86c27053c,39,45),(0x11ef0d676b92d0a75,39,46),(0x402189da028b2f64,39,55),(0x12cba307ac7f4bcda,40,46),(0x1839c98b76c6eb2a1,41,48),(0x24c03fad69bef3d8c,41,50),(0xb0db0d6aa14c9b95,41,55),(0x19ff23b33636c101e,42,46),(0x31f71b50947db62f,42,48),(0xb3281adf07b1f86e,42,50)]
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
theorem conclusion : AffineWireTree.Solves t14314 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14314

namespace W113Vega13.C00.N14317
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14317
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14317.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x24a35cc10c61c0dba60a50,0x112001010011,[.raw 2 0x35fddf5 6 0x13802013602]⟩,⟨2,0x31a29a07a51640ea7a1400,0x110201010011,[.raw 2 0x35fddf5 8 0x138022404013602]⟩,⟨2,0x67d65ecac8ad5c41f3f84,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xb3e1912da06c2047d78ec,0x110101001112,[.raw 2 0x35ddf57 10 0x1350203020106013102]⟩,⟨2,0x64dc79c856eb8b9e39a80,0x1001210101100,[.raw 2 0x1f7775f 8 0x136020138022404]⟩,⟨2,0x281ad296e73293851e3810,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201350203020106]⟩,⟨2,0x1e8a61e7cb641a439dd1c0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2059f0a050c3471ec7519c,0x110101011002,[.raw 2 0x35ddd7f 23 0xa390a3705350f2e052d0a240220041d04161913013302]⟩,⟨2,0xaecf3fe08429910bae10,0x110101000112,[.raw 2 0x35ddfd7 27 0x1350201040a390f3705360f3105300a2e052b041a041602102315]⟩,⟨2,0x183be61ddf697281f164fc,0x1002110101100,[.raw 2 0x1fd775f 6 0x13602013802]⟩,⟨2,0x485ea4061f6c6c52529ac,0x100101211100,[.raw 2 0x37ddd5f 10 0x12c020304012b022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14317.length) := [(0x23bc6efc4123cfb3793a00,1,18),(0x200a960feec40a41fb9978,1,29),(0xb844a6e5baab3891a2e18,1,42),(0xcdd47a7139191f286367d0,4,53),(0x807daccb60c288379688,13,16),(0x37a310f3c0aa115be32284,13,48),(0x3968a9616ea4c625e5398,13,50),(0x8297b3d837b111bb3abe28,13,51),(0xc24f46c2889603c8ff734,13,53),(0xbdc1dc08dae434bc3cffb8,13,57),(0x42129ca86cb58aeb63f8,14,14),(0x3a42299c100d1f4e8f1390,14,45),(0x1aaa15e21d78037de866ec,14,46),(0x32e52044425bdf2a5b0620,15,35),(0x399678b26f89c587d84c08,15,51),(0x7ccbb86fb17368dc303574,15,57),(0xf6a85e5076f6c5a35d5b8,16,16),(0x2472ab40445787ecd042d0,16,22),(0x24525f05b5a6c2c54389a0,16,45),(0x4ee2b50e183698a5d8f460,16,46),(0x2185adc312d7b9b5afdc70,16,50),(0xb5433d1780a0089ae3f164,16,56),(0x8b13c9c4d1706c24bba80,20,43),(0x2bcb7bd56e65ffc8c9a290,20,57),(0x859fc05216773568724044,22,45),(0x27108acc5a58396e8dc294,22,46),(0x2a2e644d53cfaa41dde3e8,24,35),(0x6b8f20918227327cdb8b4,24,39),(0x2868570337cfb9d1fc7402,24,48),(0x49f44cf5a0f5ba86cd1614,24,53),(0x8f2b23da1e67440244fcd0,24,54),(0x4e842e24cc37ca2c0df71c,24,57),(0x5ae36935344fdec5db57b8,25,34),(0x382d14a762d25cd141740c,25,48),(0x11b71927fdfc0f3b7fa1b8,25,50),(0x3092111c8cc21a8fbcdd90,25,53),(0x130179702f622802f0f188,26,26),(0x6a2dfea8c98230e850902a,26,48),(0x7cbd16c2ce11e9fef82920,29,35),(0x3e9573dd45e408fe6193e,29,39),(0xbaf2bf142f9cb4151c720,29,43),(0x17c0d4953e7736fa11dfea,29,45),(0x222f8503864de7d3279980,29,53),(0x1997a3eda542e511ad1f58,29,56),(0x7ad9ccc985d4b1efc0c132,29,57),(0xbb01e5bf8eeab77c33a8,30,39),(0x2fac65677ff4dd9daf9b8,30,55),(0xaca88ff4fcff7b8aabd4c0,32,34),(0x3c5cb441f55b1a390a3d4,32,39),(0x4d4a7b0ad8ec5e5f0b0f4,32,48),(0x8cfb881315f079d06e108,32,51),(0x46e9ad4935728c7cade850,32,53),(0x17e8a6269a2f5c0b6363b8,32,54),(0x6a1839b45805e02e3ada68,32,57),(0x4c950514525ed91056d7b4,33,51),(0xc79992eb8e597a9889d700,33,57),(0xf825be8287199f08997a8,35,41),(0x501248db6f5a3545e93fc,36,39),(0x7f5cd7dda3e94ffa8561,38,48),(0x93d8d0dec3ee5d4c36c0,39,43),(0x585df84f6ef9fe8d5c11a,39,45),(0x55831067470dfa9df6bb6,39,46),(0x99f0734d9def51da41ec8,41,43),(0x105bcfd15d8a0b6ed4ec2,41,50),(0x24770d1f95d6e69a5f436,42,45),(0x11427eab12eb714381b5e8,43,43),(0x498c501134cb7b8b26aa0a,43,50),(0x48e43e6ec404765bec7484,44,44),(0x3624d119c4e23b911d22a2,44,48),(0x329ff5bfd860473f8628d2,44,51),(0x23a4fc783f5d900e308482,46,50),(0x3c4d09d3b538f3a32bdb76,46,54),(0x46a74a2b40b28a26f763d4,46,57),(0x143caa665eece5a66865ee,48,49),(0x34fca953224a6ee6c1acd8,48,55),(0x7f86719d59c27c2288d01d,48,56),(0x1638f12ed7fee6a938e0fc,49,49),(0x87ecf73bea73cf688fe056,53,56),(0x512eb5f335a9bc544ec10e,55,55),(0x85e0ee5ab2371a04b39cfc,56,56),(0x360ef8c76f52074bf35b38,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t14317 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14317

namespace W113Vega13.C00.N14318
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14318
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14318.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xb0cc0c6,0x110101001112,[.raw 2 0x35ddf57 10 0x1350203020106013102]⟩,⟨2,0xc2639cc,0x110201010011,[.raw 2 0x35fddf5 8 0x138022404013602]⟩,⟨2,0x2de3ca7,0x102101010001,[.raw 2 0x37dddfd 8 0x134020139020304]⟩,⟨2,0xb1cbe29,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201350203020106]⟩,⟨2,0x39dc30a,0x1001010111002,[.raw 2 0x1f7757f 12 0x1370133012e060135020104]⟩,⟨2,0x5439136,0x1001210101100,[.raw 2 0x1f7775f 8 0x136020138022404]⟩,⟨2,0x8cdb223,0x101201010001,[.raw 2 0x377ddfd 10 0x1340201390224020306]⟩,⟨2,0x2787dbf,0x112001010011,[.raw 2 0x35fddf5 6 0x13802013602]⟩,⟨2,0x245507a,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14318.length) := [(0x4b395,0,0),(0x9642e,0,1),(0x9646f,0,2),(0x96269,0,3),(0x96560,0,4),(0x95f94,0,5),(0x95f6d,0,6),(0x95e94,0,7),(0x95a86,0,8),(0x95e9f,0,9),(0x96283,0,10),(0x96575,0,11),(0x9638c,0,12),(0x4b28d,1,1),(0x96459,1,2),(0x95e75,1,3),(0x9607c,1,4),(0x95f76,1,5),(0x961d7,1,6),(0x96260,1,7),(0x95c5a,1,8),(0x96035,1,9),(0x9622f,1,10),(0x963fb,1,11),(0x96532,1,12),(0x1aad9aea,1,43),(0x665906e3,1,45),(0x85aeba3,1,46),(0x1773e452,1,50),(0x1e5db56a,1,53),(0x4b2fd,2,2),(0x96285,2,3),(0x96717,2,4),(0x96053,2,5),(0x95d9a,2,6),(0x95985,2,7),(0x96211,2,8),(0x9613c,2,9),(0x95fc8,2,10),(0x961cc,2,11),(0x96287,2,12),(0x4b4a3,3,3),(0x9672c,3,4),(0x9616e,3,5),(0x95eba,3,6),(0x95bde,3,7),(0x96310,3,8),(0x95fdf,3,9),(0x95fc2,3,10),(0x96596,3,11),(0x95d36,3,12),(0x712e3c4b,3,24),(0x5bcf8de4,3,29),(0x196ccd538,3,45),(0x1d13a6ba1,3,46),(0x4513a8be,3,49),(0xefd1514,3,56),(0x45434dfd,3,57),(0x4b467,4,4),(0x960c2,4,5),(0x95c03,4,6),(0x95a02,4,7),(0x95ec0,4,8),(0x95e77,4,9),(0x9604b,4,10),(0x9655b,4,11),(0x96228,4,12),(0x55eb9a7c,4,48),(0x4b107,5,5),(0x96271,5,6),(0x9613e,5,7),(0x96456,5,8),(0x960a1,5,9),(0x96227,5,10),(0x960c3,5,11),(0x9606e,5,12),(0x4b225,6,6),(0x96871,6,7),(0x96059,6,8),(0x96414,6,9),(0x96214,6,10),(0x95f86,6,11),(0x960ef,6,12),(0x4b564,7,7),(0x962c4,7,8),(0x963b9,7,9),(0x96337,7,10),(0x95ecf,7,11),(0x95fae,7,12),(0x4b4de,8,8),(0x96459,8,9),(0x95e7d,8,10),(0x95cc3,8,11),(0x960c6,8,12),(0x4b02f,9,9),(0x96192,9,10),(0x96190,9,11),(0x962af,9,12),(0x4b1d0,10,10),(0x960de,10,11),(0x96151,10,12),(0x4b2ca,11,11),(0x95f27,11,12),(0x4b1dd,12,12),(0xee2e79d,13,48),(0x1cd1317b,13,53),(0x217acd8e,16,35),(0x7df29e0,16,44),(0x74eb4a6,16,55),(0x13222557,22,48),(0xfd5c23,23,48),(0x29b1526,24,35),(0x122b6d0,24,39),(0x1ce3688d,24,48),(0xb7d709a,24,51),(0x27ea4e03,24,53),(0x298b5c1e,25,34),(0x1e82c53a,25,48),(0x20c41a9,25,50),(0x5856db7,26,48),(0x10ae4124,28,48),(0x103321ae,29,43),(0x2090fc78,29,48),(0x2668a2d2,29,53),(0x9940f75,33,50),(0x32c31235,34,45),(0xde98721,34,46),(0x125cbbc7,35,50),(0x32f3f9ca,36,44),(0x2e314c0c,36,45),(0xe2798c13,36,46),(0x58616c7f,36,55),(0x53b238fc,36,56),(0x302a9da4,36,57),(0x292a76,39,44),(0x24ed7bf,39,46),(0xf17232,39,55),(0x119dfbd,39,57),(0xb6bee2,40,48),(0x2720227c,43,55),(0x6bea717,43,57),(0x871bf43,44,51),(0x10c67bcf,44,52),(0x1bd2d77f,45,47),(0x7b70b9ef,45,51),(0x376a5479,45,52),(0x38290ac6,45,53),(0xb37e2e2,46,48),(0x9ad06fb,46,50),(0x80c9ef17,46,51),(0x332b88e6,46,53),(0x349ef574,47,55),(0x31b83030,48,49),(0xb5076d5,48,55),(0x19b67031,50,55),(0x1267b864,51,55),(0x477b0e4,51,57),(0x151c651,52,53),(0x5eeb67c,52,55),(0x41781d2,52,56),(0x1c7a2442,53,56),(0x11fdfc1a,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(74880,![3,-19,-23,32,2,1,16,11,-20,-28,19,40,-27]),(0x44cd0,![36,14,22,8,37,-4,-24,-40,-34,-15,9,13,8]),(0xc8758,![11,40,-19,-23,10,-19,23,-15,21,-1,-7,2,-8]),(0x158335,![27,11,-20,-13,-5,-3,0,32,-40,22,3,-17,3]),(0x4380a,![29,36,11,18,30,-26,0,-28,-14,-4,-18,40,-6]),(0x101a6a,![17,35,-18,-40,-15,-9,22,21,-22,-1,10,-3,9]),(95832,![11,19,4,-19,11,-2,-18,-17,20,40,-22,-36,-1]),(0xc068a0,![4,4,-1,1,4,-2,1,-4,-3,-1,1,2,-2]),(0x13eb8e,![40,40,-13,8,36,-18,6,-36,-25,-10,8,25,-16]),(0x1baa28,![17,21,-5,-13,5,12,-23,9,-22,39,-11,-40,4]),(0x163970,![5,-28,4,32,40,10,-28,-29,39,3,-33,-18,-17])]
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
theorem conclusion : AffineWireTree.Solves t14318 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14318

namespace W113Vega13.C00.N14319
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14319
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14319.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1c6c47b243868,0x110101011002,[.raw 2 0x35ddd7f 12 0x1370135012e020108013302]⟩,⟨2,0x17d21c28238ee,0x1001210111000,[.raw 2 0x1f7757f 25 0xa380a370530052e052b041d041802100a010f130135020104]⟩,⟨2,0x3974805eaac68,0x1001010100112,[.raw 2 0x1f777d7 12 0x1330201370135012e020108]⟩,⟨2,0x9fb401f1fbb6,0x1001010110002,[.raw 2 0x1f775ff 10 0x1310201350203020106]⟩,⟨2,0x14000d0106348,0x1001010111002,[.raw 2 0x1f7757f 12 0x1370133012e060135020104]⟩,⟨2,0x3f727a71ab18,0x110201000111,[.raw 2 0x35fdfd5 25 0x1350201040a380a370530052e052b041d041802100a010f13]⟩,⟨2,0x1f72b501ba92a,0x110101001102,[.raw 2 0x35ddf5f 10 0x1350203040131020104]⟩,⟨2,0x3ed7753fab1e2,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1380204040132020104]⟩,⟨2,0x7a1db04af04e,0x101201010011,[.raw 2 0x377ddf5 10 0x1340201040138020a04]⟩,⟨2,0xa3287b988710,0x1001010200111,[.raw 2 0x1f77fd5 19 0x133020a3805370a2e14230220021e061d0f0f]⟩,⟨2,0x3214c1017f886,0x111021010011,[.raw 2 0x357ddf5 21 0x5370532052d0220021d0218040d14010f11013802]⟩,⟨2,0x51fefb03f7c4,0x1010210101100,[.raw 2 0x1df775f 10 0x138020a040134020104]⟩,⟨2,0x16b6d6f862eaa,0x1010210101110,[.raw 2 0x1df7757 10 0x138020a020106013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14319.length) := [(0x20e49735fe8cc0,1,14),(0x42003964647b4,1,22),(0x1a831a5c769bac,1,24),(0x17dd9f4f50148,1,32),(0x19e638912a6510,3,13),(0x59d32f539faec,3,15),(0x9ac0111bf8a34,3,16),(0x5598fcf1a2e9a,3,46),(0x84ef96ac7bd74,4,26),(0x89c993d431e8c,4,47),(0x89cce89115664,4,53),(0x62a0e05f291e48,10,56),(0x26a666079171cc,11,46),(0x8b8102a64b180,13,35),(0x56837f052b8be,13,43),(0x1fc8f760c5270,13,48),(0xf75e883a3b63c,14,35),(0x88db5f86cc7a,14,46),(0x32a00be628c48,15,35),(0x1e8b7a5202df2,15,48),(0x17b51ca6562f4,16,35),(0x7bae134b6b05c,16,45),(0x18099ee1d1d3e,18,55),(0x16bc72c66e2d8,20,35),(0x1866a2ea4a18,20,39),(0x4a55288c7ef3c,20,43),(0x3f381e98ca5de,20,48),(0x64a6eeaa8f22e,20,56),(0x6331148142200,21,48),(0x59569e5f1bd16,22,45),(0x67321cb38a43a,22,56),(0x26f20f95a9350,24,29),(0x757e662b7abe0,24,35),(0x490e5931e6bfe,24,47),(0x231245d16f418,24,48),(0x5b3b6468416aa,24,53),(0x13db6e324d8d40,24,56),(0x5af8e5d3fb2e,25,48),(0x62b1d57dd8240,26,34),(0x1b72df9c37000,26,46),(0x674e9a17eb048,26,48),(0x2baaaac924514,26,49),(0x32a0fc42a971a,28,55),(0xd3bad84c4d30,29,29),(0x499389784ec4c,29,32),(0x116070a902920,29,33),(0x5a8dd046fec8c,29,43),(0xcfa77078c48a,29,48),(0x1642cf8c6af5e,29,52),(0x96942a00730,29,55),(0x443770652ea6,32,39),(0x2a48e14bec906,32,52),(0x51a3a8a9282ac,32,56),(0x9106ea781bec,33,33),(0x20714f74ffaa0,33,34),(0x5b5e3e9012e02,33,46),(0x8a3afdc852e0,35,39),(0x160f18ef7b6ea2,35,49),(0x2002a056c87b,38,48),(0x934b6722739b,39,55),(0x13a9faa09e1e,40,55),(0x8523fdf99936,41,48),(0xb9d4e55f3d616,43,50),(0xdc321a61e1d95,44,48),(0x93831c17ce668,45,48),(0xec728f36cf6af,45,51),(0x11335b12fb6713,45,53),(0xbb4255af0b85d,45,56),(0xe911d19f0b90c,46,46),(0x170c205df7e45,46,52),(0xe2d4f0bffd053,46,55),(0xcc108a4992c60,48,49),(0x584136d4574a5,50,50),(0x79210646b9a0,50,56),(0x711d1198f5225,55,55)]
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
theorem conclusion : AffineWireTree.Solves t14319 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14319

namespace W113Vega13.C00.N14323
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14323
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14323.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x9dd373a93b1aac,0x110101020011,[.raw 2 0x35ddff5 10 0x1370224020b06013602]⟩,⟨2,0x12835b8c69e646a,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013502]⟩,⟨2,0x53a2d97484bb2a,0x1001010121100,[.raw 2 0x1f7775f 10 0x1360201370224020b06]⟩,⟨2,0x150ed6fb481a0b,0x110101000112,[.raw 2 0x35ddfd7 8 0x135020131020304]⟩,⟨2,0x6f939fdb155c91,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020135020304]⟩,⟨2,0x52a8f1972359b,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013502]⟩,⟨2,0x84abb95d92b747,0x110101001112,[.raw 2 0x35ddf57 8 0x135020304013102]⟩,⟨2,0x7e44a5696b5228,0x101101210001,[.raw 2 0x375ddfd 12 0x132012f012c020108013402]⟩,⟨2,0x7a4048263071ce,0x121101010001,[.raw 2 0x375ddfd 29 0x5370f351432053105300a2f052e02210220081d0618020f2319013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14323.length) := [(0x36facc83d488558,1,43),(0xe4a926779ee612,1,52),(0x9fcd66ffc17270,1,53),(0x6f91900ed702c02,3,11),(0x4259ada7fc18b94,3,16),(0x1b7662593e41ba,3,18),(0x16cf0a1ce4d7208,3,31),(0x617dbefd523be50,3,33),(0x109d0f85f286134,3,36),(0xae31389ec926c98,3,45),(0x675d78374a70751,3,46),(0x111fbec538150751,3,49),(0x3d1f155671186c6,4,47),(0x957a267f1a7cba8,7,47),(0x15e57dc782e50a2,11,46),(0xa125e883b85fd20,11,53),(0x696c461213cd82,13,48),(0x23434b9cd4be5a,13,50),(0x6bd4d1b4dc610a,14,50),(0x15329e115026b0,16,35),(0x3f721ae87a070d8,16,36),(0x14bcb5800f0d7c6,16,52),(0x114fbb5a11667ce,17,48),(0x21f56cb8385b030,18,36),(0x14f9698ebc22c,18,46),(0x95d14856195c6c,24,24),(0x109fb8a1a9bb54,24,32),(0x1cada687c9e3f6,24,39),(0xabe82b12d4b526,24,48),(0x15e9dc438683b9e,24,50),(0x12aed9e9a86802e,25,50),(0x4746a74118d708a,26,48),(0x8afccb1ce0dfd4,27,48),(0x19fb6e23163bbc,27,50),(0x1a95b901dc06328,29,36),(0x2877a92ee5915e8,29,48),(0x20acf6e9e550ea4,29,52),(0x1fbf7747a28e838,29,55),(0x6b159f7c435ef8,30,48),(0x629210ef06b6a8,31,48),(0x14f83f97ae2a250,31,50),(0x2829228280855e,32,46),(0x3985f8503fd6,33,46),(0xe1a1c642ad9008,34,34),(0x409d7627396f978,34,35),(0x1089f744f29aaec,34,46),(0x47ef8d5ba1ae18e,34,49),(0x28957d04ff6f29a,34,55),(0x234db7cdc683fb0,35,36),(0x28741f70ff2ee88,36,36),(0xcc66a6dea2a7c0,36,39),(0x8f9f877e948f1b4,36,53),(0x548f2a726a5411a,36,55),(0x370d153db2219,38,48),(0x7a93c2af2f02,38,50),(0x9cfb03bf81e0,39,39),(0x121f340592d230,39,44),(0x3ab3b392b7ff9,39,48),(0x326741245cfc74,39,50),(0x22a59add33c224,39,52),(0x30fe9f4ff72042,39,55),(0x2e50a41afeebee,40,48),(0x41898865c021b3,41,48),(0x2a0238689fbd84,41,50),(0x38687190ab6402,43,43),(0x269a156fbb56a26,43,52),(0x7990ac166ff852,43,55),(0x1610b76da930f17,44,46),(0x229ea8cd2e3d25b,45,47),(0x480f0e39cd8deca,45,51),(0x30d4a303fb652ff,45,53),(0xd67b4b8a2cab96,46,46),(0x28de6d54bac3112,46,47),(0x8a7eb4c0380193,46,50),(0x40ed6a533bdce57,46,53),(0x16b38c5457fe3bf,47,49),(0x3672a23e170b261,47,54),(0x41ecdb4e5fc3e3a,47,55),(0x12e76f8ea887866,49,53),(0xe235975be2a9ef,49,55),(0x119f8c7ee8eaead,50,50),(0x2097c55692ae81f,51,52),(0x5a4a58f034b8f7,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t14323 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14323

namespace W113Vega13.C00.N14325
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14325
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14325.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xa53eaa5efef55d0e54e8,0x110101000211,[.raw 2 0x35ddff5 6 0x13502013602]⟩,⟨2,0x159e1bf6afe817e90a6d8,0x110101020001,[.raw 2 0x35ddffd 8 0x138020136020104]⟩,⟨2,0x12118f1253d8cfeaff618,0x1001010100112,[.raw 2 0x1f777d7 8 0x133020138020304]⟩,⟨2,0x129061c71a474bf7a6364,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020135020304]⟩,⟨2,0xb00eb63ffb9f1fceeb78,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013502]⟩,⟨2,0x1910a2ac5335ed0f10850,0x1001010121100,[.raw 2 0x1f7775f 8 0x136020138020104]⟩,⟨2,0x1d7c001a29269095f0160,0x120101010001,[.raw 2 0x37dddfd 8 0x138020134020904]⟩,⟨2,0x1aca8cf937cd21e375e04,0x110101001112,[.raw 2 0x35ddf57 8 0x135020304013102]⟩,⟨2,0x9fe1a48d5ab2c966f774,0x101101210001,[.raw 2 0x375ddfd 12 0x132012f012c020108013402]⟩,⟨2,0xa68210244d17d10c2070,0x1010010201110,[.raw 2 0x1df7f57 12 0x134020132012f012c020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14325.length) := [(0xab8f6835faaa8a255a068,1,14),(0x192d58e96f275d5800148,1,17),(0x7975e704acbafa07196d8,3,13),(0x16611141c0c7d80262610,3,16),(0x105eea567a825ee13dc60,3,33),(0x10abe4190b0e5eadbe08,3,40),(0x270dba14209c0d7eca314,13,47),(0x1b6ecce966e603a4036d0,13,53),(0xae4a69a007970b6a4a38,14,31),(0x13d059897de3e2d03918,14,35),(0x2888180fec5f4c401b4,14,39),(0x17c7bfe76f7bcf90bb75c,14,45),(0xfeee5a5ded7c03ce5af0,14,55),(0x6f91c9e61703417a97a4,15,47),(0x46c0d5002b3d29afebc8,16,43),(0x9b32640224da390e9f04,16,50),(0x23abf9962fc5fdbf4fbc,16,53),(0x35aaf7ec83b2c67518ec,17,48),(0x1094185069cc1a50ceac4,17,55),(0x18d2aaad31a82b8b13a78,18,45),(0x46c0d5002b3d29afebc8,18,46),(0x1d8e38f600231c4ebd340,18,48),(0x7b71dea00ab79078e90c,18,50),(0x206e0b7cbf9fba3cfcd98,22,50),(0x348227b25244ed3d1a084,22,52),(0xf35932ccb1b60d4cdd50,23,36),(0x25986976578e0c7a1760,24,24),(0x4d506fc4043d64499ba0,24,25),(0x34607ea87da8602c7ae18,24,34),(0x8191b8b5181a06eb58ec,24,39),(0x684a62ea96ee12634ed4,24,44),(0x1c4d2200114baa465e50,25,25),(0xbee04ddf76aee721bab0,25,29),(0xc280b00671847b5cfefc,25,48),(0x22852ebff4989d9517434,25,49),(0x1482fadfd2b8670101f30,26,35),(0x461a381a976d0d7b4af48,26,48),(0x156e076d1f78655aa934,26,50),(0x49c041161fc72f8a2344,26,51),(0x46981aa8741df69192f3e,26,55),(0x1973f25034bdf2bef4b50,27,48),(0x21c5c7d014169821af08,29,29),(0xd1edfd7953f68d24b1d8,29,32),(0x1b21c1000459536b95c8,29,39),(0x29dd7467cc5bb16937c00,29,43),(0x53260486e192cf365f7c,29,44),(0xe6fda0132a19b42f0ec8,29,46),(0xac16f0a634fcf024c9e0,29,56),(0xbb54b7d4da29033802b8,30,43),(0x1b9bfa9f24f6793817a0,31,31),(0x117c35f819034d24d610c,31,46),(0xd674f2b8f78f3553e720,31,55),(0x84072723ad7526ca703c,32,47),(0x20103e732f2e230b64970,32,55),(0x764e615bb629fede54c0,33,33),(0x35add07ccedbe7febb76c,33,46),(0xfe485e3eee6a40d41bec,33,53),(0x35d794b1460c3f99f912c,33,55),(0x3b9bca4b0d26112066c,34,38),(0x8ceaf4af62ed3f1bacec,36,38),(0x1a750319482de0cb19e8c,36,39),(0x1ac9232e8f57f8748fe60,36,46),(0x2ad0e62102d99cd7cc6a,38,48),(0x1e1db3cf6ff47a42a183,38,55),(0x360ff3e1eb2d3748fbe,39,39),(0x2bf51b9cda09e966e4e,39,43),(0x70499dbc0f1ccc27fb2e,39,50),(0x4152b4ce73f356b5bd90,39,52),(0x4b1e177f8cdcc542c7c6,39,53),(0x8b077ee2cedae0dea8b4,40,50),(0xabb2d48efa3a4a0ef5f0,41,48),(0x46c59b10e9764015bd6e,42,48),(0x2c2a3f5ddd1d8768f6f4,42,50),(0x74a76b34af20b307b0a8,42,52),(0x7abeff4210eeac1dc3e26,45,51),(0x1ed183b7ffec363904e2a,46,46),(0x32d1d8ddd545621952aca,46,47),(0x12d30bfe55a80002751a8,47,52),(0x2f02946c4e517312df32,50,50),(0x4299d762aa4afbd8171bc,51,54),(0x1bb64daf96cf037166536,52,53),(0x42dde4a6cdc24aab344bd,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t14325 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14325

namespace W113Vega13.C00.N14326
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14326
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14326.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xbfec61862829a025a,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013502]⟩,⟨2,0x25a4287185b5fece6dc,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013502]⟩,⟨2,0x1ce7b18d3a8e654de2,0x1002010101110,[.raw 2 0x1ff7757 23 0x1380205360a350a320531052f052e0220061d02181413]⟩,⟨2,0x1b6dc9ea7d15259a9fe,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020135020304]⟩,⟨2,0x8d715c27f48a1296e2,0x1001010201110,[.raw 2 0x1f77f57 34 0x1380202ac354b3202c531322f192e0129092805ee2405bc23018c2001821d05a317]⟩,⟨2,0xd565bf4d9b27d63d18,0x112101010001,[.raw 2 0x35dddfd 23 0x5360a350a320531052f052e0220061d02181413013802]⟩,⟨2,0xd6055d34efa333256a,0x110121010001,[.raw 2 0x35dddfd 10 0x1320224020406013802]⟩,⟨2,0x35372964b70ad84a1a,0x110101000211,[.raw 2 0x35ddff5 6 0x13502013602]⟩,⟨2,0x5ecba7b663e01b0e30,0x110101001112,[.raw 2 0x35ddf57 8 0x135020304013102]⟩,⟨2,0xa4f1cacc2c12e13f8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1f0d9009c9233a839e,0x1010010201110,[.raw 2 0x1df7f57 23 0x1340205380a320a2f0f2c0a22021f041d021902121413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14326.length) := [(0x4b2f2c748d49d5b439e,13,47),(0xb56b0654f68777a7a0,13,48),(0x1245b453dce064acbb2,13,53),(0x10dfffaf82fa8c7338a,14,45),(0x1b4786013e17eb1516e,14,52),(0x1ed44dbd8dac72fee02,15,47),(0x8c687d0425ab31b68,15,48),(0x158b604c5c84633d68,16,46),(0xac5b0262e42319eb40,16,50),(0xac5b0262e42319eb40,16,53),(0x2b2c2812710ec69b4ce,18,45),(0x15fd77096605dec4224,18,46),(0x18cc3debc5059680786,18,49),(0x4201d5552008a69c44,18,52),(0x18bf63ca05e775a6f30,20,29),(0x3ec6ed1e654ed712d8,20,50),(0x8c687d0425ab31b68,21,48),(0x1ac577409b2db7788d0,22,45),(0x204065aeb248cf80f54,22,49),(0x8542167edaaccbb16c,22,52),(0xb857a38914bbf97fc8,24,29),(0x2b16c098b908c67ad0,24,34),(0x48b5fb9fc345ca1f5c,24,39),(0x32e4eb31a13bbf37b4c,24,47),(0x2d0e6dc5286e20b35e,24,56),(0x1567539c2532879402a,25,47),(0x1316346b024ac0b3a9e,25,56),(0xf64b5bbf8057597d08,26,35),(0x3bd05dc86dca34748da,26,48),(0xd402c650b584f87208,26,49),(0x1e61136568fbeeb964a,26,52),(0xbba7b55d355d744b32,26,56),(0x1f4186efc4f8ca6ad88,27,50),(0x2e5abc84c8a1a1506d8,28,36),(0x637c65ecee000831f0,28,46),(0x3324627be1a594c4b52,28,49),(0x306a32122ad9411578,29,29),(0x96cfa216879eb6add8,29,43),(0x27cb4c4466ed755aa8,29,44),(0x5e49c211e2804db283c,29,48),(0x175ab85a89a452e6db6,30,50),(0x4df2b065c454fe8ab6,30,53),(0x2caad7d404d6cdb9164,31,46),(0xb3d4992c142983e8d0,31,50),(0x442320f4d1f2a7cd0c6,31,53),(0x5b854f22dccf04af70,32,32),(0x2b16c098b908c67ad0,32,34),(0x6350b0d6c8c4005e38,32,46),(0x31d01c8c1dbb0aec166,32,47),(0xfd514dc44e974b63c,33,33),(0x53fd3b5a67b58e96554,33,46),(0x91adda520a5854cb20,33,47),(0x683e1f652bfae22cb8,33,48),(0x74646fa3c34cb2713a,33,53),(0x1c46ee64396dc240988,33,55),(0x6d3b23c4dac973e9c2,34,38),(0x4fc37279f034043fca,36,38),(0xcc7385320f710b1594,36,39),(0x9dd45f279e82502d54,36,42),(0x8f0675c3cc3669b0e9,38,48),(0xc1522f3ff6b1ab611,38,50),(0x2bd7e1bc3f2288562d,39,43),(0x17058de85ee7ef884a,39,44),(0x1313c51821a2a83967,39,46),(0x40fc3278c39e2cc9fb,39,49),(0x566565ec4427421dd1,39,50),(0x96c399b43cfaca3b34,39,52),(0x15ba48401d5d962615,40,46),(0x338b99a90bc7f4c62f,40,50),(0x12b40478860bc1609e,40,52),(0x4f25049adea678439b,41,48),(0x2589e9650aee9119d5,41,50),(0x2df60c9ff86a471f52,41,53),(0x2a0ef5f0e4e9e3db01,42,46),(0x13cd3d7d20c774b95b,42,48),(0xea10f34693bcfa974,42,50),(0x5181d5322219324eaf,44,47),(0xf1f9391aa580be7cd7,44,48),(0x4b02b1cf57cf7804b,44,53),(0x2929c03b667ee89b7cd,45,53)]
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
theorem conclusion : AffineWireTree.Solves t14326 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14326

namespace W113Vega13.C00.N14327
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14327
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14327.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xdfcce4cb9d922483118c,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0xbd47b126b7f6f8d041aa,0x110101000012,[.raw 2 0x35ddff7 10 0x1360201310203020206]⟩,⟨2,0x383058bbf3acb0a9aede,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x169c4e7a5ce8435bfa00,0x110101001112,[.raw 2 0x35ddf57 8 0x135020304013102]⟩,⟨2,0x5d7eb6a601ce2f407922,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020135020304]⟩,⟨2,0x5ae8633ee8c4da877c2,0x1001210110100,[.raw 2 0x1f775df 21 0x53605340531052c021d0618020e0a0f0136020304]⟩,⟨2,0x1377f11a975bedb5d692,0x1020010101110,[.raw 2 0x1ff7757 23 0x1340205350a320531052f052e0220061d02180a021413]⟩,⟨2,0xfbe79f6f8d030c65dee,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xf72278700420e1eae62,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14327.length) := [(0x7bcb6cc2095b8821198,3,40),(0xf6faf78ab5732d531a4,13,18),(0x7e230420954c0f9fb2d8,13,22),(0x9c086045c2a79e0be5d4,13,33),(0x1a4f06d07363fbf1744,14,30),(0x39332737e53a1078b248,14,31),(0x2db12519cf3d571da7be,14,45),(0x28be5e1dcf4cc8532b44,15,22),(0x2973e535aa547b7df500,16,33),(0x1e25bdf87be059cff80,16,39),(0x576e414a97975219279c,17,46),(0x2beb5c3946eb551c4ccc,17,48),(0x3482a6763d1dab4cb38,17,50),(0x390aeb64d6d8400ed2b4,18,33),(0x8894391e490f372da8c6,18,45),(0x1fd95806a1561c0c7ff4,19,46),(0x1e865a3bec61727045e0,20,24),(0xb29a4920392bbcb6c88,21,29),(0x214f6969ba5ef17d1b1e,21,52),(0x12220fa3726484f73144,22,25),(0x4b4371418d8e8c490914,22,26),(0x3efd17543995e3eea494,22,30),(0x4d8f8c09bb1bea79ea8,22,31),(0x47615dd126d0385725a4,22,33),(0x68ea87927c19406025a,22,45),(0x17375ac82de5b6e8d5e2,23,52),(0x33917b762f655b96d7f0,24,38),(0x3a43f3a75cabef90994,24,39),(0x7a0106af9e30f536566e,24,50),(0xb72a9e8595587908d78,25,29),(0x96bcb5da6b61c10fd80,25,49),(0x3886c431e844a865f100,25,54),(0x4699179eb7671be93840,26,46),(0x423615a004656c3dacd78,26,48),(0x27f8cb04b8d04679e548c,26,50),(0x2a8d8a5afa8f9d1f3ce4a,26,52),(0x57749775797c76803a0a,27,48),(0xb551471f6cec7cd4682,27,50),(0x86d3510dbc427d5cb40,27,54),(0x6a63bd20427055171a2,28,46),(0x2510585b9a74c0d3be64,29,29),(0x142cd22bdc76e91ab7bc,29,32),(0xdcc2ed8f7b44e64b8c,29,39),(0x1311eadc6e51792ad210,29,54),(0x2994cc093d35b7bfed94,30,50),(0x7e3bbd1e019ee9393cc,30,54),(0x4136e35c3bda0714d6,31,39),(0xb3424f5728045938596,31,50),(0x23cac91560e63d060094,32,32),(0x2d6bb83c1b47b5a626e,32,40),(0x166831b17d55dcd9846,32,41),(0x3fa792131c8ffcdbfd64,33,33),(0xef839cfa97596d2a3758,33,35),(0xaf54721487ec9406c532,33,45),(0x263e1f00edfb3abce89e,33,46),(0x8860def6ca80ce8f268,33,52),(0x89c3118aacf7885f199,38,46),(0x31bedd95907127131717,38,48),(0x1b2af1f91369833b340f,38,50),(0x20e442a1305c64af8244,38,52),(0x44cb98e817613870dcf2,38,54),(0x27456cf87faff31c08,39,39),(0xcaa332560a4d0fef9d6,39,44),(0x162880416c6e28eed871,39,45),(0x14b6a38da8de673c8d26,39,46),(0xde6b8d5ff4d2ec946c4,39,50),(0x2a6369c1e8291197b1d,39,54),(0x574de809714dc0a23e7,40,46),(0x10415afb9e5e73fe4fbc,40,50),(0x46b7eca2c2e9083fdc1,40,52),(0x356f4857264135b15121,41,48),(0x1b0d7d5f43bf1dde7720,41,50),(0x1e73eac323144d03f78b,41,52),(0x27682f2dab12b9a83eab,41,54),(0xe6bde19b9b6f381e5c,42,46),(0xec14d8d4f0861c41838,42,50),(0xd3af2015b1ee89bc952,42,52)]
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
theorem conclusion : AffineWireTree.Solves t14327 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14327

namespace W113Vega13.C00.N14329
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14329
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14329.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x287d37a8861fc19ce,0x1001020111000,[.raw 2 0x1f7f57f 21 0x135023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x94e8734df8651f5c,0x1001010121100,[.raw 2 0x1f7775f 10 0x1350202040136020104]⟩,⟨2,0x3c535b3cd4a230e8,0x1001010121000,[.raw 2 0x1f7777f 25 0x135020f360f340f330f2c0a240c21081d0418040e020d2815]⟩,⟨2,0x31ec2cc9ad1e1042,0x1001010101112,[.raw 2 0x1f77757 8 0x133020304013602]⟩,⟨2,0xa49d800798c57f12,0x110101020001,[.raw 2 0x35ddffd 10 0x1360201350202020106]⟩,⟨2,0x1ca4099179162acfc,0x120101010001,[.raw 2 0x37dddfd 8 0x136020134020904]⟩,⟨2,0x476614681ef5fc88,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xd65e68e1159a140e,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x94bca7b99b74ec04,0x1001010100112,[.raw 2 0x1f777d7 8 0x133020136020304]⟩,⟨2,0x1c7ea0d3d433c3e4,0x2001010100111,[.raw 2 0x3f777d5 6 0x13302012e02]⟩,⟨2,0x168636250cddcac0,0x110101020011,[.raw 2 0x35ddff5 10 0x1360201040135020204]⟩,⟨2,0xb7a8d810fe82b36e,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013502]⟩,⟨2,0xa8eb4518bbb31a9e,0x101101210001,[.raw 2 0x375ddfd 12 0x132012f012c020108013402]⟩,⟨2,0x4d31827e2d2500fc,0x1010010201110,[.raw 2 0x1df7f57 12 0x134020132012f012c020108]⟩,⟨2,0x9602b2265dfd76a,0x1001100211001,[.raw 2 0x1f5fd7d 12 0x12f0201340132012c020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14329.length) := [(0x4d9228d1f5ccc0ea8,1,14),(0x443638a8b1e3b787c,3,18),(0x2061958bc1829ee30,3,25),(0x4b81375570a7d9794,3,26),(0x1ad04c60b368baa8c,3,31),(0x30b2e1f00f76c2c686,3,45),(0x138f5dc11d94271cf8,3,46),(0x42f7274c42e9ddd4,3,49),(0x281857f9544031d96,11,45),(0x6ea214be785f6124,11,46),(0x252d5c55c4d04c3bc,11,54),(0x7343558f26eba64c,12,26),(0xd68a5e6322752912,13,46),(0x68a9ad78ebfd0bb4,14,36),(0xcbbd74ba03f39c4,14,43),(0x26bf33f85e662c656,14,45),(0x177ebbd4aee03eaac,14,48),(0x391e56d1d610527e0,14,51),(0x1738d5a0f9d63354,14,52),(0x140d06a71efe5f780,16,47),(0xe387ae90af613d34,16,52),(0x3a0e7e0c479f974f0,17,34),(0x6008abc6fc29b9888,17,36),(0x16149626ce2ad810,17,48),(0x16f68fa02dfbdc210,17,51),(0x6e6bba8108b559f0,18,35),(0x1db6d5a3f90533724,18,45),(0xc789a6f9b66bf672,18,46),(0x282c2c41fd2a8624c,18,48),(0x4dd10a2cc4b4c94e,18,53),(0xaf5eb98768640462,18,54),(0x903e0732482caf06,19,48),(0x42d73ec693c28bc4,20,39),(0x17b833037dbbc1a36,22,52),(0x125f729053e083f2e,23,53),(0x17f4a5e6794dcc498,24,44),(0x15e8962f58497a87c,24,53),(0x250a728eaaf74bcda,25,47),(0xecec41d18d9b7d44,25,48),(0x967c8bac9f4e4770,25,50),(0x65049468b705466f4,26,36),(0x55de664f55f790c9a,26,48),(0x37fa544e48e861a2a,26,51),(0x50d4f3659484502c,26,53),(0x184e7c378b9f65a46,27,48),(0xbe1a164062392998,28,47),(0x780c072bd7494df0,29,29),(0x2a9b5eb1920f722c8,29,36),(0x1593501ed473ff8,29,39),(0x1bc73b4b1dd56869e,29,43),(0x10eb2d5c7f21bfb82,29,44),(0x33fda7a7a0a243f08,29,48),(0x1089d87d34f019a2c,31,46),(0x12c92681bc748020,32,34),(0x1d23309c106348e06,32,47),(0x104dc427dc95dbacc,32,51),(0x78aaa6b1f20b16728,33,36),(0x3491c1aafa37f0e60,33,47),(0x4c2dd97e89d081d7c,33,48),(0x18db6bca22a75f138,36,39),(0x6d0d38b1fe05f8c8,38,48),(0x3516bde247905fa5,39,43),(0x86c19da6e096a88a,39,44),(0x34e683bc10e12dda,39,51),(0xc60c9c5b111e506,39,54),(0x318ec473a18db8bb,41,47),(0x1517fcda21fe337e,42,48),(0x99f6252d6756bdb0,42,50),(0x68ea52a472b75009,44,48),(0x12cd108be70ae3d65,46,46),(0x202b2ede5b393fdd,46,53),(0x46d4c019530602e65,47,52),(0x7e5c19b3456ae52cf,47,53),(0x2176cafd13b95e76d,49,53),(0x2ffcc041abf769209,50,52),(0x222208ecf26553b29,50,54)]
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
theorem conclusion : AffineWireTree.Solves t14329 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14329

namespace W113Vega13.C00.N14330
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14330
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14330.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x493226b1c91b4,0x1001010201110,[.raw 2 0x1f77f57 30 0x136021e3219310f30282f0a2e232d01962446231e221620161d06155f19]⟩,⟨2,0x8cc85738daf94,0x1001010121000,[.raw 2 0x1f7777f 21 0x1350205340531052c0a240421041d020e0a020f11]⟩,⟨2,0x1505710542acb0,0x1001020111000,[.raw 2 0x1f7f57f 21 0x135023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x3789494ff2f8c,0x110101210001,[.raw 2 0x35dddfd 30 0x1e3219310f30282f0a2e232d01962446231e221620161d06155f19013602]⟩,⟨2,0x418a4b6b75e84,0x110121010001,[.raw 2 0x35dddfd 25 0x53505320a31052e0a2d14240220021f041d02180f15013602]⟩,⟨2,0x3be9d1fe020e0,0x2001010100111,[.raw 2 0x3f777d5 6 0x13302012e02]⟩,⟨2,0x58a2806cffdd4,0x101101210001,[.raw 2 0x375ddfd 23 0x5360a320a2f0f2c0a22021f041d021902121413013402]⟩,⟨2,0x3122c4d40e980,0x2110101011000,[.raw 2 0x35ddd7f 6 0x12e02013302]⟩,⟨2,0x1bafc7f3ef110,0x1010010201110,[.raw 2 0x1df7f57 23 0x1340205360a320a2f0f2c0a22021f041d021902121413]⟩,⟨2,0x2b95a8acc695c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x21fa2f32811cc,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14330.length) := [(0x3885f78ad07d8,0,33),(0x289e6d69fed3f8,0,45),(0xa95124f052034,2,43),(0x66b5c82aa18e0c,3,45),(0x6c2bee180b4c64,3,49),(0x16887d84323b10,11,45),(0xd422e9192b80,13,46),(0x53e2c9e3dec40,13,47),(0x5980f07e9e900,14,35),(0x1fdda1c939a18,14,36),(0x77313d368d9d4,14,43),(0xcdc7e60255ab8,14,48),(0x9d8859a3ac9cc,15,47),(0x263e23dd5d22c,15,54),(0x52ae894042458,16,36),(0x9d27ebe60e4ec,16,46),(0x488773369f7bc0,17,36),(0x13a0187b9840d0,17,48),(0xb7d9aab977b0,18,34),(0x11a47d1d9a3eb8,18,36),(0x20990076db8898,18,45),(0xeb15fd7a514f4,18,46),(0x8e2c58ba47e64,18,49),(0x8bd060c56cae8,18,50),(0xd2066d9574898,19,46),(0x5c6e070ec2fa8,20,20),(0x78bdcd97ef9d4,20,43),(0x7e7c9aedbb5ac,21,48),(0x1ae411981a1910,22,36),(0xd42889d890754,22,52),(0x69cb8af52c5e8,24,29),(0x202b0e6c411f98,24,36),(0xa7d3df8ddc7d8,24,43),(0x288b0615a974f4,24,48),(0x98e3b2e067268,24,52),(0x5c6010665f07c,24,54),(0x38e704c3828d8,25,46),(0xa4d3b75ada5a4,25,47),(0x50f31959307a8,25,50),(0x15879469718050,26,36),(0x1e9d5a9b8ec0a4,26,48),(0x52575da8759e,28,48),(0xf447d44315a8,29,29),(0x57ca2de8acf20,29,36),(0xe1e19b50c890,29,42),(0xc9b0e6f12017c,29,43),(0x3546847223890e,29,48),(0x8a08a94b7425c,29,51),(0x15298490a01740,31,46),(0x52576c6c20330,32,32),(0xbe59ff28a89a4,32,44),(0xd1b703eaa2982,32,48),(0xc8e40046cfc6c,32,50),(0x1245b4cd107c6c,33,46),(0x35fd35204d1344,33,47),(0x8917919abe128,33,48),(0x5eb1ae64094c0,34,46),(0xeb6e59cda0614,34,53),(0x5c10400fd87e74,35,46),(0x92f82775ca9ec,36,39),(0x26ed2e86d3d2c,36,40),(0x2f2e605af7f054,36,50),(0x10c7bd1f29496,40,47),(0x24a2d114601dc,40,50),(0xf30eb41266a3,42,48),(0x3ca9f623533be,42,50),(0x41f4100da5e986,44,47),(0x272fde8e1a6094,44,50),(0x3431e21fb8de10,44,54),(0x16027309c86eac,45,45),(0x76e6cfc101880,46,46),(0x2b9b0816baa056,46,53),(0x8314dbc41f7ce,47,48),(0x54177c54abecb2,47,49),(0x10b008f3eba881,48,49),(0x194cd8b9fbca50,49,50),(0x439c8133cfe0f6,49,54),(0xdf611bc014e84,50,52),(0x470fcaa43fc094,51,54),(0x3ece0613bb277e,53,53)]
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
theorem conclusion : AffineWireTree.Solves t14330 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14330

namespace W113Vega13.C00.N14336
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14336
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14336.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x648230454f3c67d94,0x110101020101,[.raw 2 0x35ddfdd 10 0x1380202040134020104]⟩,⟨2,0x13c1312fdadb99f03b8,0x110101020001,[.raw 2 0x35ddffd 10 0x1380201340202020106]⟩,⟨2,0xafea56e37a15ac55a8,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x8fea55ae6bc6b92d18,0x1001010121100,[.raw 2 0x1f7775f 10 0x1340202040138020104]⟩,⟨2,0xc8a9ae8e3f5a808c90,0x120101011000,[.raw 2 0x37ddd7f 10 0x13302012b0222020206]⟩,⟨2,0x11a792d6bf70af844c,0x120100111100,[.raw 2 0x37df55f 10 0x1330222020206012b02]⟩,⟨2,0xef7164a0a9a919cb34,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x131020137020604]⟩,⟨2,0x143fe635856bd9843c,0x110101002111,[.raw 2 0x35ddfd5 6 0x13502013402]⟩,⟨2,0x11c3ce0d5e2711779c4,0x110101001112,[.raw 2 0x35ddf57 6 0x13502013102]⟩,⟨2,0x503542c153d8b43844,0x1021010100111,[.raw 2 0x1f777d5 10 0x12b0222020206013302]⟩,⟨2,0x2c6e8169d17d08ba54,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013402]⟩,⟨2,0x31fbb13dc3e50390d8,0x110210001110,[.raw 2 0x35f7f57 10 0x13702012f012c012b06]⟩,⟨2,0x187c9d3a2475866414,0x110120001110,[.raw 2 0x35dff57 19 0x137021e3605341e31052c052b012616193c0f]⟩,⟨2,0x667d1dc51549c9c690,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1370130012f06012d02]⟩,⟨2,0x38d969e6dfa4d84618,0x1001101210001,[.raw 2 0x1f5ddfd 12 0x12f012c012b060137022304]⟩,⟨2,0x1001818e0a39f69690,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14336.length) := [(0xc51b6149b002bb380,2,19),(0x12532ed7c43a2c76b88,10,47),(0x6f4aeb6a0e96ef5524,10,54),(0x68537b6b65678e1abf0,12,26),(0xc70df89c313f9f9b26,13,47),(0x12d1984e636be369118,13,48),(0x12d6dbdc89406176c60,14,34),(0x1a59b70cab8381c9918,14,35),(0xa3e0a9569a438af0a4,14,47),(0x4588e35f08356a59534,14,53),(0x1ee5b858c217ab169a,15,47),(0x1dd9ea7efc0774c8176,15,48),(0x147f4dbee9128bbe18c,15,54),(0x16b1a8f01dbcdaba0fc,15,55),(0x254b994630536e7c884,16,43),(0x6a6be1bdc1a35e25c4,16,50),(0x1af76b740dbd9cd95e0,16,52),(0xa7d364dc7c5bfc3e08,16,54),(0x155e3fefd26df1a99c8,16,55),(0xc3b6467833da1379c2,17,48),(0x2d5195b0895c360a0c,20,39),(0xe85a3734feba415a0,20,42),(0x384786414d822472ca,20,48),(0x1160a5fcc561a6a5fa0,20,50),(0x11a091feb1ce929344,20,54),(0x86ea170ec11c9bb9d6,21,47),(0x28f916c5988878cc1e,21,48),(0x60902d7a8327e54168,21,50),(0x709867b57ba1015d54,21,54),(0x2527e4f4c9b55ba48c0,22,34),(0x30d558d27dbdd36b8b0,22,36),(0x1b1ea6864861caab920,22,47),(0x18da1ffb79004001596,22,48),(0xac30b8b28c06cc5918,22,50),(0x111017104cdd649548,22,55),(0x8ef73aa04a7152d2cc,24,47),(0x1eebaebfbd23bbcc50,26,26),(0x4357c8046981f64f026,26,48),(0x54e9ce7c149886de190,26,55),(0x911763dad1d17996b0,28,34),(0x3f679919ed27ad6128,29,29),(0x13d37e6dc9226fdf178,29,34),(0x15d0169bba86b8bd768,29,36),(0x669e19322f8bf361a4,29,44),(0x15f64eb4554490189be,29,48),(0x63211fb7acbaf7c6d8,29,56),(0x22c461b738fbb387a4,31,55),(0x9c24da8f706a81e448,32,34),(0x40303c2d72b0a0eb328,32,36),(0x2e08a081df0476b8e18,32,47),(0x4a1f1ec49c70106194,32,54),(0x4a404f6ea3aaad46318,33,34),(0xfc0ed7c0163353e1d8,33,36),(0x669cb3ea2c9fec5bea,33,47),(0x123592841b92a74fe8,34,39),(0x323b5be0d69bea05d0,36,38),(0x25f47ab0a7fd5c5dec,36,39),(0x22911a0fc8dde57472,38,48),(0x8ff6bcdfe6a1841498,39,44),(0x6050647925e770934c,39,55),(0x4e70b3ac297a7fa41e,39,56),(0x4abb725ab75a581ffd,41,48),(0x28a3843ef7ccbb9e52,42,43),(0x1c67f09627ae31b1dc,42,48),(0x2ea06e916b9a2f33186,43,43),(0x412799bcd4b1126f3a4,43,50),(0x25b4b611662d449b19e,43,56),(0x1e7ee98ebe0657150,44,44),(0x3ffab7b8a1e4bb6b4a3,46,47),(0x579c72b9a91b17d1bc2,46,53),(0x545c0741c50594f7cee,49,52),(0x13207fba2ec66de8c72,50,50),(0x1d6c49b68819574b50a,50,56),(0x7ce8f1f6a5c12557f64,51,56),(0xeb3427790f187318b4,52,55),(0x8669883db53d0b839ec,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t14336 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14336

namespace W113Vega13.C00.N14337
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14337
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14337.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x6740bfe10655c41fee6,0x110101021100,[.raw 2 0x35ddf5f 10 0x1330202040131020104]⟩,⟨2,0x1f4fd78a58e29ceef6d5a,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0xd3fa26968498578c58b6,0x120101011000,[.raw 2 0x37ddd7f 10 0x13302012b0222020206]⟩,⟨2,0x21aa9d9eff8eaf4e2370,0x110101012001,[.raw 2 0x35dddfd 10 0x133012f012d06013802]⟩,⟨2,0x22369f3e7e686a744459c,0x112101010001,[.raw 2 0x35dddfd 33 0x1fa364b3201fa311930322e012a04261e2001dc1d32180a0e320a04bf19013802]⟩,⟨2,0x19076ca340119b91f9e30,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x131020a3823372333192d0a2c0a2b02270a210e1f0a190a185f17]⟩,⟨2,0x1138c95874fff5733faa4,0x1001010110002,[.raw 2 0x1f775ff 6 0x13102013502]⟩,⟨2,0x15aaee6ae3b6695173870,0x110101002111,[.raw 2 0x35ddfd5 6 0x13502013402]⟩,⟨2,0x6d4e774455fb760c2d46,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13402240202060132020104]⟩,⟨2,0x11ad36c5ed27926000e7a,0x1001010102101,[.raw 2 0x1f777dd 12 0x13801360131060133020104]⟩,⟨2,0x1c3acfe92e4c400bb3ba2,0x1001010102110,[.raw 2 0x1f777d7 10 0x138020133012f012d06]⟩,⟨2,0xad74b44efff1a35417fc,0x100102111100,[.raw 2 0x37df55f 23 0xf3805361433052f1e2c0a23041f041a02122313012b02]⟩,⟨2,0xa14fd276e254502d2f64,0x1001102111000,[.raw 2 0x1f5f57f 14 0x1380133012f012c012b0a012d02]⟩,⟨2,0x34afc973492c5f29d038,0x1011012000011,[.raw 2 0x1d77ff5 23 0x12b020f3805361433052f1e2c0a23041f041a02122313]⟩,⟨2,0x240f1bade0f214188452,0x1011021000011,[.raw 2 0x1d7dff5 25 0x12b02193705360f3405330f31192c0a22041f041a02121e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14337.length) := [(0x498215e32e292ab70dcd4,12,13),(0x35770325dc6e3c11e7668,12,26),(0xbb592b72ed18d228b0c8,13,14),(0x25feedb6228150908ea6a,13,47),(0xdaff35da56fafbab605c,13,48),(0x7e3592b069d922e4c33c,14,16),(0x67a3a6415fd543672e18,14,18),(0x3a5396a841dcc73a4a28,14,19),(0xf2f8e9b1d8bee4b8200,14,22),(0x1efa1afa1ffadf4861ed4,14,31),(0x2a8ae7830f5217057308,14,43),(0xd54be0d0b6ec46b20a4,14,45),(0x2011b53d62f5d9a65b732,14,50),(0x543e9a3abaf08383efd66,15,47),(0x1c8e9746a430c1e1023e0,15,54),(0x196f3736b13ad7e2c972e,15,56),(0x97e7ff4114104a148eb0,16,33),(0x2cbbd5005bcce9d1f69fe,16,45),(0x948f98d5c87dd228a7fc,16,55),(0xa22e8cd785aed7d661f4,17,34),(0xeaa4e87b0e77df7ddeb8,18,45),(0xd006186b2e95f7724c12,18,46),(0xdfee63e986b88c6b7a,18,49),(0x8102e52cb68ebf4087e8,19,33),(0x6efd32b2875173443f84,20,24),(0x3c82e9fe258411eaed1a,20,39),(0x4378526a05a6663d7702,20,48),(0x2f84087a985c1413342ea,20,50),(0xb8bd1553a15255762ed8,20,52),(0xfe2add1969dd44f0802e,21,47),(0x1fbbf18f9c3c9251ed9e,21,50),(0x588a4397e849087e7dde,21,56),(0x23bc60da6969d3eb8964,22,43),(0x36b426c277b8101dd184,24,25),(0x17ec328612f5e5015b418,24,44),(0x34c0a0df642a84e4dab84,24,56),(0x8eb37e4f3edac31b11faa,26,48),(0x10cd8808fb3ea053c7492,26,49),(0x3aca6b3d7550a2f7cccd2,26,56),(0x17be7d422a681805f4598,27,49),(0x41730eeaeaa908155cbac,28,36),(0x278f28f9403b8e812411c,28,49),(0xd130d0fa9e150cd2cd4,29,29),(0x465a5890a95bf1a8294,29,41),(0x2bb179ceb4797c8d8666,29,42),(0x18c8c1c9b789b89ed57a0,29,44),(0x362e5644945d61cdb3612,29,48),(0x11c91229c09c98b9def74,29,49),(0xd1832416c0d39b9299d2,30,55),(0x84c1f19b5e1ee6b0f004,31,55),(0x186d685bbf72959f9f5d2,32,48),(0x1a2d4e59eb5a0bc16dfb8,32,54),(0x7f1c51c6f6032442b2b74,33,36),(0x381f8e6322e1d8652aac2,33,46),(0xa26ffb5d99f77464e6fc,33,48),(0x9310a1f25cc44d9393dc,33,54),(0x1ec64df4767e28d261c62,34,38),(0x217d8dcfcea79b5115496,36,38),(0x48f1147b4ffa85e19170,36,39),(0x6593f4139c53c3cf2eb6,36,40),(0xeb8db9a59190afccf565,38,48),(0x213055f8d2f59626a7a1,38,50),(0x562ce80559217b2706b2,38,51),(0xbb7c645bb534e7d532a6,39,43),(0xec57ee43cca081a949f7,39,44),(0x17e98e2614562502e29e,40,46),(0x53ff4200625a25ad2060,40,49),(0x5ce809128ad6a03bdb4f,40,51),(0x4c8d9eb518511e910252,40,54),(0x3f576b8c7042c910c29f,41,48),(0xb57ae03d2b4b2d234cd,41,55),(0x5f7c6e8f6731032d4fbd,42,43),(0x107e2049302df159bd83,42,44),(0x1ce81a368b8e677b3988,42,50),(0x4f55dbe706976dccd20b,43,43),(0x9614b457c524a987c4889,45,54),(0x4cb4618b86f7468a8e66a,50,50)]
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
theorem conclusion : AffineWireTree.Solves t14337 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14337

namespace W113Vega13.C00.N14339
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14339
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14339.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x8cb2af2f480131bd4d6,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x24b1bbbfda89433b716,0x110101021000,[.raw 2 0x35ddf7f 10 0x1330201310202020106]⟩,⟨2,0x6528e2b9e04185f5d44,0x120101011000,[.raw 2 0x37ddd7f 10 0x13302012b0222020206]⟩,⟨2,0x3edf7ede701ba7db18,0x1001010120101,[.raw 2 0x1f777dd 10 0x1310202040133020104]⟩,⟨2,0x1b3f2cc386ce6119c0a,0x110101002111,[.raw 2 0x35ddfd5 6 0x13502013402]⟩,⟨2,0x3ce9828d45e6e11dc4,0x120100111100,[.raw 2 0x37df55f 10 0x1330222020206012b02]⟩,⟨2,0xddf04c94811adca53c,0x111021000011,[.raw 2 0x357dff5 12 0x13202010401340224020206]⟩,⟨2,0x7d86515bfa037ae60a,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13402240202060132020104]⟩,⟨2,0x38c56dab98f517971a,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201350134012c06]⟩,⟨2,0x1bca80635c23d2a95e,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013402]⟩,⟨2,0x266f58546ab3b55b09c,0x100101011002,[.raw 2 0x37ddd7f 10 0x13802012b0222020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14339.length) := [(0x1fb42c96efc336c9010,1,15),(0x6cc3d0ed5985d98d5d4,1,24),(0xc31381dc353b7401d3c,1,33),(0x1fe361d86a7d3ba8e700,12,26),(0x3cb0ebe9d92121715c8,12,32),(0x3353cff11e0a4353a8,12,33),(0x7021a3c33f5a6fe621a,13,48),(0x2b8078b2bafb3f2abd0,14,22),(0xcff503b509d35dd788,14,29),(0x193d0fbe9d730452dd4,14,39),(0x39cd89aa56ca4a27c,14,42),(0x4f9cebf2c760a499c72,14,54),(0x2b372daa386c5973572,14,56),(0x4763bff7c7e3f93e6f4,15,48),(0xf8b561f9f3141e1ccb6,15,56),(0x63589035f2a73bb0560,16,22),(0x41be29b37d42a8670f8,16,26),(0x1c2c41bfd3419efd4ba,16,51),(0x71f499c75d7e5fd04c8,16,52),(0x754a606f761bb94324e,16,56),(0x1347abf7f7586485b58,17,29),(0xddbd34a972bae38496,17,44),(0x2f64557a10899b0e950,18,29),(0xc9b3dd3108fc94af070,18,36),(0xcff5550ef2d77ff7b2,19,44),(0x40cbd2cec234abda8e8,20,24),(0x2d9603348c736893db0,20,48),(0xa98fd1da595b59b991c,20,51),(0x4a6c71c675261ddabae,20,52),(0xeb44b3c5151b844e328,22,34),(0x2e0b3ab73a5e6bd3cf0,24,24),(0xa674e0b8213760d306e,24,48),(0xe3a4e233186b4fb304,25,29),(0x45e790b417736157ff4,25,48),(0x2cf55c484062ccd8c14,26,29),(0x2092788c66bf0ce5df0,26,34),(0xb6eec6b0f7e20a7c02c,26,48),(0xcd8b2316504f715557a,26,56),(0x3f65624189a40b7dc54,28,36),(0x5621fe9a7e059b9c00,29,32),(0x5632766d877b76bfdc,29,33),(0xc15d64c2ae05edbeb8,29,39),(0x236c6fe5ed6348b2510,29,46),(0x46982884432cf853a4a,29,48),(0x21c954966c87a07faa2,29,55),(0x8bb2a68588330ac9880,29,56),(0x895ed4f5a887475df50,32,48),(0x18f1869567a26d774ed8,33,34),(0x1e3d6c218ef91b74ad6,33,56),(0x12486e0f8c78dc5ae94,34,38),(0x556932fa27380469bc2,34,39),(0xf61aa275d5b92043f6,34,40),(0x6c5bab4a2553b80c0c8,36,39),(0x1d6e4180c4c957ac6be6,36,53),(0xf4a0afda26e356164ec,36,54),(0x16f19afb72a616e62a3,39,44),(0xe14ce8e4bddd089ae6,39,45),(0xb7dbe11b1f16dc959,39,49),(0x6ead69feb6dded847,42,42),(0x137e731acc2055e1e95,42,43),(0xa4a90ac3c0cbe4ff1f,42,45),(0x1d1c820427861ed2bf,42,50),(0x4287c6d345d0a31b3a,42,54),(0x9474f6a3a7805fb795,42,55),(0x81819dba54d2243152d,44,47),(0x18ddf456cb026caefd5,44,53),(0xd24e840be4ca2764b0e,45,47),(0x265f0eaa94c3dffbf51,45,54),(0x779f2a5acb814eb055e,45,56),(0xa7cdd290bd85441b011,46,46),(0x14a81100a19e288c7496,46,51),(0x3115b10b47279af342e,46,52),(0x4d6687e83ad7672d553,47,49),(0x26ca3b51ee2b678997d,48,48),(0x3b6762939197bc0180,48,55),(0xf2946e3357025cda87,49,54),(0xd295b41a3bf0bf5ad93,49,56),(0x808e72ca1163e5ca07,56,56)]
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
theorem conclusion : AffineWireTree.Solves t14339 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14339

namespace W113Vega13.C00.N14340
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14340
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14340.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x36209,0x1001010121000,[.raw 2 0x1f7777f 19 0x1340205380531052c0a240621021d020e0f0f]⟩,⟨2,0x3a4ba,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,63664,0x110101002111,[.raw 2 0x35ddfd5 6 0x13502013402]⟩,⟨2,79346,0x110101021000,[.raw 2 0x35ddf7f 19 0x1330205380531052c0a24021d061a020e0f0f]⟩,⟨2,0x25b9a,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x3b141,0x120101011001,[.raw 2 0x37ddd7d 10 0x133012f012d06013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14340.length) := [(4291,0,0),(8592,0,1),(9549,0,2),(9544,0,3),(8377,0,4),(9451,0,5),(8861,0,6),(10523,0,7),(8696,0,8),(9225,0,9),(9143,0,10),(9908,0,11),(9553,0,12),(4939,1,1),(9362,1,2),(9521,1,3),(9894,1,4),(9308,1,5),(9290,1,6),(8250,1,7),(9962,1,8),(9214,1,9),(9227,1,10),(0xabfa6,1,11),(0x381712,1,12),(0x19c4f,1,24),(0x7221a,1,33),(0x322b13,1,34),(6632,1,46),(0x172ded,1,47),(0x52777,1,49),(4257,2,2),(8527,2,3),(9144,2,4),(9184,2,5),(9181,2,6),(9746,2,7),(9240,2,8),(9344,2,9),(9276,2,10),(8839,2,11),(9236,2,12),(4115,3,3),(9107,3,4),(9020,3,5),(9241,3,6),(9689,3,7),(9321,3,8),(9105,3,9),(9483,3,10),(9502,3,11),(0x2d73cd,3,12),(0x22d8e6,3,34),(0xb141fa,3,36),(4788,4,4),(9338,4,5),(9150,4,6),(8852,4,7),(9906,4,8),(9121,4,9),(9338,4,10),(9415,4,11),(8768,4,12),(0x342f8c,4,48),(4617,5,5),(9432,5,6),(8847,5,7),(9449,5,8),(9283,5,9),(9234,5,10),(8928,5,11),(9099,5,12),(4640,6,6),(9216,6,7),(9512,6,8),(9412,6,9),(9135,6,10),(8873,6,11),(9090,6,12),(4795,7,7),(7937,7,8),(9007,7,9),(9248,7,10),(9893,7,11),(10020,7,12),(5132,8,8),(9409,8,9),(9134,8,10),(8374,8,11),(8658,8,12),(4647,9,9),(9254,9,10),(9154,9,11),(9120,9,12),(4586,10,10),(9215,10,11),(9300,10,12),(4670,11,11),(9841,11,12),(82128,11,22),(0x1dd93,11,34),(0x246671,11,52),(4728,12,12),(0x42245e,12,53),(82686,13,48),(0x3382f,14,34),(9779,14,39),(0x5d557,14,48),(0x20b84,14,50),(0x1bbbb,16,35),(94038,16,44),(12843,16,50),(0x103a7f,16,52),(0x45059,16,54),(0x2b54e,16,55),(80633,17,34),(0x53b11,17,36),(0x1dd81,19,34),(1019,19,48),(0x207df,19,56),(0x1f5a6,20,36),(86008,21,48),(0x2fc10,23,48),(0x2c6df,25,48),(0x54649,27,48),(55696,28,48),(28611,29,34),(0x48a31,29,36),(11764,29,39),(62441,29,44),(0x44184,29,47),(48505,29,48),(0x9a1d1,29,53),(0x1ae37,29,54),(55210,29,55),(38679,32,48),(0x1e00f,33,48),(13236,34,39),(0xc741e,34,46),(0x19fba,34,47),(0x3a7c21,34,53),(0x2bbf0,36,39),(67057,36,44),(0x7bd35,36,47),(0x30c18,36,51),(0x6c371,36,53),(0x6fd72,36,54),(22826,39,44),(10513,39,45),(15733,39,49),(91348,39,56),(0x24eb5b,44,47),(0x43af0,44,48),(0x2709e,44,51),(0x38aea,45,47),(0x7fb48,46,53),(0x215a9c,47,49),(0x1b0e34,47,51),(0x206062,47,52),(0x22effc,47,56),(0xcfdf3,50,56),(0xc6388,51,51),(0x1074f5,51,52),(0x203e3,51,55),(0x40d91,52,52),(0x62e5f,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(159,![9,7,9,40,37,-17,-17,-13,-24,-16,1,29,12]),(556,![28,-26,-5,-7,-24,-6,-5,40,-34,-1,1,12,22]),(83357,![0,0,2,4,2,0,0,-3,-1,-1,0,1,1]),(1028,![1,0,24,40,25,-5,-3,-31,-8,-7,-4,8,5]),(2662,![40,0,-14,-6,10,-11,3,-5,-15,-1,2,-14,15]),(102,![7,0,40,-2,-33,-1,-8,16,-40,27,5,18,23]),(901,![22,0,21,-35,-16,-11,27,-40,17,-14,18,38,-20])]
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
theorem conclusion : AffineWireTree.Solves t14340 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14340

namespace W113Vega13.C00.N14342
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14342
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14342.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x104d7bd4bc13334d307f2,0x120101011000,[.raw 2 0x37ddd7f 10 0x13302012b0222020206]⟩,⟨2,0x3298c3872c8aee672bac,0x100101011002,[.raw 2 0x37ddd7f 10 0x13702012b0222020206]⟩,⟨2,0xe610d97b19de958b75f2,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x1a977ccba16d28fdf314,0x1001010120001,[.raw 2 0x1f777fd 10 0x1310201330202020106]⟩,⟨2,0xd322f069464dd417c1a,0x1001010120101,[.raw 2 0x1f777dd 10 0x1310202040133020104]⟩,⟨2,0xf7acd355632200a7348,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201350134012c06]⟩,⟨2,0x351b8b2a95533c7c986,0x1021010100111,[.raw 2 0x1f777d5 10 0x12b0222020206013302]⟩,⟨2,0xd658afa189269b4588c,0x100101021001,[.raw 2 0x37ddf7d 10 0x137020136020a020206]⟩,⟨2,0x366d300e776b6ed2522a,0x111021000011,[.raw 2 0x357dff5 12 0x13202010401340224020206]⟩,⟨2,0x27a6fb994bc7c50393a,0x120100111100,[.raw 2 0x37df55f 10 0x1330222020206012b02]⟩,⟨2,0x13362e2be34389eca9c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x19a02a7a92ed09d1157c,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14342.length) := [(0x5233183bc3ff83805870,2,39),(0x5c584406a40aee8bd5d4,12,13),(0x4d48bfe4c40fc160ff98,12,15),(0x2f7152e2c16d4e4712418,12,26),(0xdf09b99a2a11dfcf528,12,38),(0xc8c61a7863a8c50d778c,13,34),(0xac24d1f9bb0af093b7c,13,47),(0x7a0b874a4ee873dae36c,13,48),(0xf1faeb14f6a92243b6d8,13,55),(0x519f62dad694c355b330,14,22),(0x273bb81a3c1282d0ac68,14,39),(0x4a994a236000edc2ebf2,14,55),(0x4f9aeb4e29bb5cef3d4,15,46),(0x64630d3c31d46286bbc6,15,47),(0x9fe6fb32c56af43cb9c6,15,48),(0x17cd6af7539c1d70e1572,15,55),(0x10ea22b79239acca47b90,16,22),(0x6413ed7631c632cd27f0,16,33),(0xc5a20fe927220df1273e,16,51),(0x7526ced302aac312a08,16,52),(0x127bebd399f41288d1f76,16,55),(0x150565c6abb7929f5e20,17,24),(0x3201f8b50d52585c891c,17,29),(0x702511f34bf7cbe5de00,17,36),(0x72d5a1304195dd621136,17,44),(0xadad48551b1b076f8af2,17,54),(0x600ac34fd79d37bb9e08,19,55),(0x244e64c1ba31f42528c0,20,24),(0x32f9694d53c820e0f578,20,44),(0x10f1eac8c4cb7c447043e,20,51),(0x25f752beb2dfaf980aa,21,42),(0x9fe6fb32c56af43cb9c6,21,48),(0x74566e45f5f31972b164,22,36),(0x21439607d229cf43d38,22,42),(0x2406266248bf21f78c7c,22,49),(0x1689bc66d83ad0cc83e,22,50),(0x4c15a8a707699e07020e,24,47),(0x5b67f3da06956e3e7614,25,29),(0x3686fcc151a7f97027cc,26,29),(0x1d16e2000fe4d080a5180,26,34),(0x1631f4a7e314471dbbf4,26,36),(0x36b60ef871b76a9dfa08,26,48),(0x19672f028b256b4402a0,26,54),(0x727d55347fd28f380a3a,26,55),(0x126d551a9b861f976fdc,27,55),(0x573c1d4e89472cfee740,28,36),(0xc7d8ccfbec876c5bbcc,29,32),(0x56e4896ed918416bdfe4,29,33),(0xfd5b2a5a89277907f6e,29,39),(0x27f5ed02fc1fbf3a6928,29,47),(0xbd440ba4265f5eb5c5b2,29,48),(0x124afc7a11a2845083d4,29,52),(0xb0088c9f7ed1699e6738,29,55),(0x1200237c6eceff20c5ecc,30,34),(0xb7773483c23b0bca518,31,36),(0xaab50d7c9f50df0a2a80,32,48),(0x1f7f9c9273330222f620,33,34),(0x45620f08329e78ddaf7e,33,46),(0x42f75f2ef8207724abaa,33,47),(0xd2964ea63c4b442c6b70,33,48),(0x91ce99c52d05e2b9b96c,33,55),(0x849d5648685b3b79c2fe,34,39),(0x60576ad4aae8cda9c56,34,40),(0xa75e7e7b4dd0ef980400,36,39),(0x19d2ee812557cdbb7b4a,39,44),(0x43b384319370cbd2b78,39,45),(0x6b8d2b12728b9918cea,39,49),(0x483092084016075364a,39,50),(0x28ceeebdd4b09e14dff3,39,54),(0x19dad237a3ec548d585,42,42),(0x29f8e63f5b2125e2f2ef,42,43),(0xd9a27b74630e04c6f1b,42,50),(0x56d16d36f3b6da9f960,42,53),(0x102e02a88616bdc5853f,42,55),(0x6c9b4d2bd7045caade63,44,47),(0x18fd37ae3bb574f18a9a0,46,51),(0x1dbc5a52e4dba21c811c2,46,54),(0x2a0ffbee83713fa0aafd4,52,54)]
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
theorem conclusion : AffineWireTree.Solves t14342 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14342

namespace W113Vega13.C00.N14343
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14343.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,32341,0x110101020111,[.raw 2 0x35ddfd5 19 0x5370531052c0a240621021d020e0f0f013402]⟩,⟨2,35400,0x110101021001,[.raw 2 0x35ddf7d 12 0x133012f012d060136020204]⟩,⟨2,0x43e7b,0x1001010121000,[.raw 2 0x1f7777f 19 0x1340205370531052c0a240621021d020e0f0f]⟩,⟨2,0x2025a,0x1001020111000,[.raw 2 0x1f7f57f 21 0x134023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x489a5,0x120101011001,[.raw 2 0x37ddd7d 10 0x133012f012d06013702]⟩,⟨2,62030,0x1001120111000,[.raw 2 0x1f5f57f 29 0x7d3602c534193201962f0428062702de24321f3c1d6e1804bf15012d02]⟩,⟨2,6685,0x110101002111,[.raw 2 0x35ddfd5 6 0x13502013402]⟩,⟨2,0x1df7c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,5633,0x1001010120111,[.raw 2 0x1f777d5 19 0x5370531052c0a24021d061a020e0f0f013302]⟩,⟨2,27969,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14343.length) := [(9143,0,0),(19148,0,1),(19574,0,2),(20525,0,3),(20129,0,4),(19022,0,5),(18885,0,6),(19391,0,7),(18899,0,8),(18887,0,9),(19338,0,10),(19535,0,11),(19460,0,12),(9397,1,1),(18842,1,2),(19537,1,3),(18753,1,4),(19327,1,5),(19373,1,6),(19881,1,7),(19002,1,8),(19003,1,9),(19634,1,10),(19321,1,11),(19658,1,12),(9354,2,2),(19009,2,3),(18385,2,4),(19465,2,5),(19521,2,6),(19851,2,7),(19183,2,8),(19182,2,9),(19620,2,10),(19199,2,11),(19582,2,12),(0x1499d2,2,47),(0x221776,2,53),(9344,3,3),(19015,3,4),(19510,3,5),(19561,3,6),(19172,3,7),(19029,3,8),(19027,3,9),(19275,3,10),(19241,3,11),(19537,3,12),(0xfd780,3,34),(0x3c210e,3,36),(0x16c33d,3,54),(9224,4,4),(19625,4,5),(19488,4,6),(19996,4,7),(18694,4,8),(18808,4,9),(19639,4,10),(19183,4,11),(19933,4,12),(9581,5,5),(19194,5,6),(19162,5,7),(19361,5,8),(19333,5,9),(19206,5,10),(19331,5,11),(19164,5,12),(9601,6,6),(19212,6,7),(19361,6,8),(19371,6,9),(19256,6,10),(19350,6,11),(19210,6,12),(9298,7,7),(19548,7,8),(19513,7,9),(18939,7,10),(19332,7,11),(18917,7,12),(9865,8,8),(19728,8,9),(19376,8,10),(19130,8,11),(19085,8,12),(9865,9,9),(19327,9,10),(19156,9,11),(19068,9,12),(0x31eee,9,34),(0x2ad532,9,36),(9584,10,10),(19349,10,11),(19140,10,12),(9658,11,11),(19441,11,12),(0x3ac659,11,52),(9651,12,12),(0x30808,12,25),(0x1a61e,12,26),(0xfc4b2,12,35),(0x2031ed,12,53),(0x72fbd,13,48),(66089,14,22),(1879,14,39),(0x580e2,14,48),(22681,14,50),(19091,16,35),(44259,16,44),(19574,16,50),(0x45911,16,52),(0x6e0bd,17,34),(66202,19,55),(0x22b24,21,48),(0x4856e,22,34),(0x691f9,24,48),(98173,25,34),(0x3aa78,26,34),(0x52cb4,26,48),(0x25362,27,48),(0x4c55d,29,36),(0x1e758,29,44),(0x7254d,29,48),(0x4ffec,29,53),(0x5f3fe,32,48),(22884,33,48),(7391,34,39),(24489,34,44),(0x3e266,34,47),(0xf3090,34,50),(0x592f5d,34,53),(0x140a8e,35,36),(0xe2150,35,47),(0x9d211,35,54),(0x2716f,36,39),(0xfb87b,36,44),(0x64219,36,51),(0x4d1d4e,36,52),(688,39,42),(42080,39,44),(4403,39,49),(2834,39,50),(37603,39,54),(71019,39,55),(0x6e5a8,43,50),(0x1bd86,43,54),(0x1a1b97,44,47),(0x6c870,44,48),(0xc7910,44,51),(0xfe4af,45,48),(0xdd1c9,46,47),(66334,46,52),(0x2d2a1d,46,53),(0x1bf15,47,47),(0x1a9c52,47,49),(0x2b4a17,47,51),(0x2429e0,47,54),(0x1a092f,47,55),(0x3f3d2,48,49),(0x1d210,48,50),(0x39a66,50,50),(26877,50,54),(0xe187e,50,55),(0x893ff,51,51),(41076,51,52),(0xfb3c8,51,54),(0x15fe5f,52,52),(0x5938c,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(716,![30,9,-4,23,26,-3,-3,-3,-40,-39,3,11,25]),(480,![25,-19,-30,-19,-40,11,11,24,-8,-6,12,-6,15]),(2119,![40,24,7,-32,5,6,6,-24,7,7,-11,-4,-8])]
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
theorem conclusion : AffineWireTree.Solves t14343 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14343

namespace W113Vega13.C00.N14345
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14345
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14345.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x6820d86,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,0x10f11b4d,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x74b487b,0x1001010121000,[.raw 2 0x1f7777f 23 0x134020a35052c14240a220a21041d0215040e0a021913]⟩,⟨2,0x1f882de,0x1001010120111,[.raw 2 0x1f777d5 23 0xa35052c14240a22041d0a1a0215040e0a021913013302]⟩,⟨2,0x700116,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xadb604e,0x110101021001,[.raw 2 0x35ddf7d 14 0x133012f012d0601350202020106]⟩,⟨2,0x6e91bc2,0x110101021011,[.raw 2 0x35ddf75 14 0x133012f012d0201080135020204]⟩,⟨2,0x6cf178c,0x1021010100111,[.raw 2 0x1f777d5 21 0x5350a240a22021d04160215020e0a020f11013302]⟩,⟨2,0x1e04122,0x120101011000,[.raw 2 0x37ddd7f 21 0x1330205350a240a22021d04160215020e0a020f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14345.length) := [(0x6939c,0,0),(0xd2b5a,0,1),(0xd2734,0,2),(0xd2aa7,0,3),(0xd292e,0,4),(0xd2984,0,5),(0xd2b39,0,6),(0xd286d,0,7),(0xd2976,0,8),(0xd290d,0,9),(0xd2a40,0,10),(0xd272c,0,11),(0xd296f,0,12),(0x69204,1,1),(0xd2b88,1,2),(0xd2569,1,3),(0xd260f,1,4),(0xd2a56,1,5),(0xd2a1a,1,6),(0xd27e3,1,7),(0xd2bdb,1,8),(0xd2b11,1,9),(0xd2a40,1,10),(0xd28a0,1,11),(0x11cd973fb,1,12),(0x161cc509,1,14),(0xa0a891a3,1,47),(0x69439,2,2),(0xd2bce,2,3),(0xd2ac0,2,4),(0xd289d,2,5),(0xd29aa,2,6),(0xd29c7,2,7),(0xd2734,2,8),(0xd2845,2,9),(0xd28c4,2,10),(0xd288c,2,11),(0xd29c8,2,12),(0xa9a0a6c5,2,48),(0x6921e,3,3),(0xd258d,3,4),(0xd2b2f,3,5),(0xd2a17,3,6),(0xd27ed,3,7),(0xd2cc8,3,8),(0xd2bf0,3,9),(0xd29c6,3,10),(0xd27a4,3,11),(0xd2704,3,12),(0x83e2d0f9,3,16),(0x279e2423,3,34),(0x11c28fa00,3,36),(0x348950c6,3,51),(0x6d9369b0,3,53),(0xd9110c29,3,54),(0x693af,4,4),(0xd2a5d,4,5),(0xd2a46,4,6),(0xd27bd,4,7),(0xd2cd0,4,8),(0xd2bd5,4,9),(0xd29a0,4,10),(0xd27c6,4,11),(0xd2472,4,12),(0x69410,5,5),(0xd2806,5,6),(0xd2a5a,5,7),(0xd26d5,5,8),(0xd279d,5,9),(0xd28e1,5,10),(0xd2af6,5,11),(0xd2b01,5,12),(0x6946f,6,6),(0xd28c1,6,7),(0xd2823,6,8),(0xd2781,6,9),(0xd288c,6,10),(0xd2b13,6,11),(0xd2c31,6,12),(0x69521,7,7),(0xd2973,7,8),(0xd2a44,7,9),(0xd2955,7,10),(0xd27b5,7,11),(0xd2862,7,12),(0x69325,8,8),(0xd26f4,8,9),(0xd28ae,8,10),(0xd2c92,8,11),(0xd2a74,8,12),(0x693a0,9,9),(0xd283d,9,10),(0xd2b57,9,11),(0xd2aa7,9,12),(0xf6e3f30a,9,48),(0x69469,10,10),(0xd2a2e,10,11),(0xd2bde,10,12),(0x69310,11,11),(0xd2648,11,12),(0xb146d82,11,22),(0x148dcb72,11,43),(0x6944c,12,12),(0x78cce54,12,19),(0x2afe60b,12,25),(0x1a5d1fb5,12,31),(0x11a1c58c0,12,35),(0x693954,16,25),(0x8ee9b1a,17,34),(0xc8159fd,18,34),(0x50988b4a,18,53),(0x7243aed,20,47),(0xd6481d4,22,47),(0x4d3eed5,22,50),(0x405e886,24,34),(0x6a8ddc0,25,36),(0xa58c27a,26,48),(0x1045a561,26,53),(0xc8c0d71,27,48),(0x27b3cd8a,29,35),(0x24c60908,29,36),(0x10d2174,29,39),(0x14879fb3,29,47),(0x1ebb83,29,48),(0x133c9908,30,36),(0x1ea8d4a5,31,34),(0xf630a54,31,53),(0x15d08cc7,33,47),(0x1d47f2f,34,39),(0x202fd512,34,47),(0x429916fd,34,50),(0xe9cd67b,34,51),(0xc7d227c1,35,36),(0x8f9286b,35,39),(0xd33e693b,35,47),(0x2a877937,35,48),(0x36d7461f,35,53),(0x667c207d,35,54),(0x7684db6,36,39),(0x6b1f6690,36,44),(0x77a360ed,36,47),(0x8d909338,36,50),(0xab4ce915,36,51),(0x31a7611c,36,52),(0xe07c800b,36,54),(0x25d60a,39,44),(0x182ef9d,39,51),(0x26817fe,39,53),(0x33c6cb9,39,54),(0x799359,42,43),(0x3f35af70,43,50),(0x2830e6b,44,48),(0x3619ef0,44,51),(0x1ae33569,44,53),(0x26b8cedf,44,54),(0x4f0efa80,45,48),(0x55b11fa6,47,51),(0x4aad78c6,47,53),(0x7029addb,47,54),(0x27eca25,48,50),(0x73faa50,50,51),(0x4552ecb3,50,54),(0x234d0d57,51,51),(0x289b179f,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1d81c,![24,12,10,17,20,-19,-19,10,-29,-25,-16,32,40]),(0x1aa84b5,![3,-2,-1,-1,-4,1,1,0,0,0,3,0,3]),(0x6f5d1,![29,-19,-9,-11,-40,8,12,-2,-3,-2,28,3,31]),(0x576fa,![18,29,6,-40,4,5,-2,-7,5,13,-14,-1,6]),(0x350b35,![18,9,-16,9,15,-18,28,-40,14,-8,13,23,-14]),(0x1c2b6c,![20,4,25,5,-4,-8,7,1,-21,-17,-8,3,40]),(68211,![27,-40,24,-36,-31,10,1,-5,18,13,6,0,-5]),(0x15cfe3,![31,-20,-25,15,-3,-26,24,-15,-37,-10,39,40,-27])]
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
theorem conclusion : AffineWireTree.Solves t14345 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14345

namespace W113Vega13.C00.N14346
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14346
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14346.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3c4fb,0x110101020011,[.raw 2 0x35ddff5 23 0x53605350530052b14240a220621041d14110134020204]⟩,⟨2,63650,0x110101021001,[.raw 2 0x35ddf7d 14 0x133012f012d0601350202020106]⟩,⟨2,0x2b4c1,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x2dc57,0x1001120111000,[.raw 2 0x1f5f57f 25 0x19354634192f012732240a1f121d1218081708107315012d02]⟩,⟨2,0x28b55,0x1021010100111,[.raw 2 0x1f777d5 21 0x5350a240a22021d04160215020e0a020f11013302]⟩,⟨2,9391,0x1001010120011,[.raw 2 0x1f777f5 21 0x5360a350a24021d041a021602130f0f0133020204]⟩,⟨2,4975,0x1001010120111,[.raw 2 0x1f777d5 23 0xa35052c14240a22041d0a1a0215040e0a021913013302]⟩,⟨2,47560,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013502]⟩,⟨2,72224,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,23599,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14346.length) := [(10833,0,0),(20863,0,1),(19525,0,2),(20470,0,3),(20091,0,4),(19603,0,5),(20018,0,6),(21233,0,7),(19787,0,8),(20417,0,9),(20872,0,10),(19546,0,11),(20644,0,12),(0x239a77,0,48),(10554,1,1),(20174,1,2),(19549,1,3),(20174,1,4),(20034,1,5),(20635,1,6),(20798,1,7),(20024,1,8),(21056,1,9),(20129,1,10),(19685,1,11),(0x1ad913,1,12),(0x166658,1,47),(10468,2,2),(19937,2,3),(20489,2,4),(21005,2,5),(20805,2,6),(19846,2,7),(20749,2,8),(20682,2,9),(19995,2,10),(20628,2,11),(20487,2,12),(0x35fde7,2,36),(0x19cb9,2,48),(10990,3,3),(20715,3,4),(20360,3,5),(19763,3,6),(20065,3,7),(20754,3,8),(19198,3,9),(21544,3,10),(20974,3,11),(0x2ced22,3,12),(0x3e2e4,3,16),(0x1bb547,3,36),(10181,4,4),(20635,4,5),(20346,4,6),(20203,4,7),(20574,4,8),(20178,4,9),(20570,4,10),(20589,4,11),(20061,4,12),(10473,5,5),(20615,5,6),(19827,5,7),(20748,5,8),(20335,5,9),(20007,5,10),(21003,5,11),(20248,5,12),(10378,6,6),(20329,6,7),(20431,6,8),(20868,6,9),(19787,6,10),(20385,6,11),(21002,6,12),(10464,7,7),(19999,7,8),(20622,7,9),(20595,7,10),(19704,7,11),(20761,7,12),(10374,8,8),(20123,8,9),(20317,8,10),(20990,8,11),(20000,8,12),(10624,9,9),(19668,9,10),(19947,9,11),(21549,9,12),(0xa46cd,9,36),(10499,10,10),(20755,10,11),(19665,10,12),(10470,11,11),(19451,11,12),(0x187d5,11,22),(0x1519bf,11,35),(0x22bfc,11,53),(10912,12,12),(0x5e851,12,26),(0x91707,12,54),(0x47cc1,14,22),(802,14,43),(0xa3c3e,14,48),(0x233f6,14,54),(63644,16,22),(0x33854,16,47),(0x21316,17,36),(0x1b36b,19,22),(15960,19,48),(10216,20,39),(0x60fb8,20,47),(0x42501,20,54),(76101,21,36),(7384,21,48),(0x5eba4,22,36),(0x5edaf,22,54),(0x7cd0f,24,53),(0x2137f,25,47),(26112,25,48),(0x7948d,26,48),(0x241f7,26,53),(0x1d417,29,29),(0x2c1bb,29,34),(0x359b0,29,35),(0x94a8c,29,36),(4825,29,39),(0x3ff2c,29,48),(0x1c042,29,51),(0x5d46c,29,54),(40496,30,47),(0x47a57,31,53),(0x230ab,32,36),(7209,32,39),(0xccf07,32,47),(0x37281,33,51),(37726,34,39),(0x10d683,34,43),(0x13427e,34,44),(18682,35,39),(53793,36,39),(0x4bcf6,36,47),(0x2f04fb,36,51),(62580,39,44),(35632,39,51),(52678,39,53),(3479,42,43),(811,42,53),(1283,42,54),(0x77521,43,48),(0x82d9f,43,54),(0x2b6f4,44,47),(0xfff5e,44,51),(0x157dae,44,53),(0x3e7de,45,48),(0xdd73c,46,54),(0xff955,47,47),(0x52968,47,51),(0xf2244,47,52),(0x22632e,47,53),(0x67aeb,50,53),(55723,51,51),(0x60c35,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(470,![15,7,22,23,18,-17,-14,14,-17,-14,-39,40,22]),(507,![7,-40,7,-9,-16,6,1,25,-1,-4,-8,-3,0]),(53047,![1,3,0,-4,-1,-1,1,2,-1,3,-2,-2,4]),(256,![11,26,1,-39,-10,-8,13,15,-13,29,-20,-24,40]),(1313,![40,9,-30,17,-5,-28,-17,24,-15,-10,24,-17,-6])]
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
theorem conclusion : AffineWireTree.Solves t14346 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14346

namespace W113Vega13.C00.N14350
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14350
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14350.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0xb484677,0x110101000112,[.raw 2 0x35ddfd7 8 0x134020131020304]⟩,⟨2,0x11a27d3c,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013402]⟩,⟨2,0xada2853,0x110101021000,[.raw 2 0x35ddf7f 10 0x1330201310202020106]⟩,⟨2,0x28f33e,0x110101001112,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0xcbae2f,0x1001010120001,[.raw 2 0x1f777fd 10 0x1310201330202020106]⟩,⟨2,0x106cb65f,0x120101011000,[.raw 2 0x37ddd7f 10 0x13302012b0222020206]⟩,⟨2,0x274862e,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14350.length) := [(0x24e2a,0,0),(0x49c48,0,1),(0x49b6b,0,2),(0x49c04,0,3),(0x49ccf,0,4),(0x49b9e,0,5),(0x49b41,0,6),(0x49b24,0,7),(0x49a95,0,8),(0x49bed,0,9),(0x49b9c,0,10),(0x49c2b,0,11),(0x49afd,0,12),(0x24d98,1,1),(0x49ad3,1,2),(0x49a65,1,3),(0x49b09,1,4),(0x49b9a,1,5),(0x49cf5,1,6),(0x49c5c,1,7),(0x49c5d,1,8),(0x49b1d,1,9),(0x49c38,1,10),(0x49a6f,1,11),(0x49c01,1,12),(0x186821108,1,34),(0x10639e06,1,39),(0x2ab59181,1,48),(0xb6075f0b,1,51),(0x3589433a,1,54),(0x24de6,2,2),(0x49d6b,2,3),(0x49b5c,2,4),(0x49bf4,2,5),(0x49a5e,2,6),(0x49ccf,2,7),(0x49b4f,2,8),(0x49bdc,2,9),(0x49a5d,2,10),(0x49e26,2,11),(0x49c60,2,12),(0x76a2685f,2,36),(0x17f5928,2,39),(0x24bdf,3,3),(0x49948,3,4),(0x49aed,3,5),(0x49f33,3,6),(0x49b12,3,7),(0x49e1f,3,8),(0x49a3e,3,9),(0x49cbf,3,10),(0x49a1d,3,11),(0x49c7b,3,12),(0x9c2aa9c6,3,16),(0x1abdcfb9,3,20),(0x92e8e6b,3,24),(0x151c49d46,3,34),(0xc49c12c,3,48),(0x14c8e94bd,3,49),(0x24d99,4,4),(0x49b22,4,5),(0x49e04,4,6),(0x49baf,4,7),(0x49c9a,4,8),(0x49ae3,4,9),(0x49b9f,4,10),(0x49a94,4,11),(0x49bdc,4,12),(0x8410260e,4,36),(0xac02cd7,4,39),(0x1259c908,4,54),(0x6df3798f,4,55),(0x24dd3,5,5),(0x49c7f,5,6),(0x49b97,5,7),(0x49c70,5,8),(0x49b81,5,9),(0x49c24,5,10),(0x49b17,5,11),(0x49bf0,5,12),(0x24c4e,6,6),(0x49c37,6,7),(0x49a34,6,8),(0x49d0e,6,9),(0x49b15,6,10),(0x49c64,6,11),(0x49b1a,6,12),(0x24d6b,7,7),(0x49c31,7,8),(0x49bda,7,9),(0x49c68,7,10),(0x49add,7,11),(0x49b89,7,12),(0x24dde,8,8),(0x49cbb,8,9),(0x49ae5,8,10),(0x49bfa,8,11),(0x49bc0,8,12),(0x24d97,9,9),(0x49beb,9,10),(0x49ac4,9,11),(0x49c29,9,12),(0x24e5b,10,10),(0x49bbb,10,11),(0x49b7b,10,12),(0x24e87,11,11),(0x49c1a,11,12),(0x24de4,12,12),(0xeb3f9a,15,39),(0x126aa7e5,16,47),(0x4c42fb72,16,53),(0xf05ed12,18,51),(0x1866f76,20,39),(0xc6f2d1a,20,54),(0x6865b59c,24,34),(0x2ca2397b,24,35),(0x6b9863ef,24,36),(0xa38bc7,24,39),(0x32511fc,24,47),(0xeb7c326,24,52),(0x13628def,24,53),(0x3ff6181c,24,54),(0x2d814666,25,34),(0xfa8620c,25,36),(0xe6bca91,25,51),(0x11e95c8c,25,55),(0x3bf28ba1,26,51),(0x2f4b5226,26,55),(0x600923d,28,51),(0x1dbd472e,29,36),(0x4650820,29,47),(0x52c94f95,29,53),(0x6446f3e,29,54),(0xe0946b2,29,55),(0x306778c4,30,34),(0xbd603da,32,51),(0x3346fe8,32,55),(0x1286aa14,33,55),(0x15c568e3,34,48),(0x2cba2319,34,50),(0x61a0985c,34,51),(0x77575a90,34,55),(0x17439b7d3,35,49),(0x4c313352,36,43),(0x95a9ad0,36,44),(0x87289cbf,36,45),(0x19e0aab2,36,48),(0xf2d7341,36,49),(0x4ea17500,36,55),(0x4a585d2,39,43),(0x440fb79,39,45),(0x69ca0c2,39,48),(0x76be68c,39,49),(0x802479a,43,50),(0x64a0adcc,43,54),(0x1838c4a1,44,54),(0x2633b28,44,55),(0x503b3b9b,45,54),(0x292c8096,45,55),(0x15927d3c,46,51),(0x10775455,47,48),(0x596fe2ff,47,49),(0x31267ca6,47,51),(0x4e7020e1,48,51),(0x411db48c,48,52),(0x43ca22a8,48,54),(0xdf2ee96,49,54),(0x4f2125a6,49,55),(0x254b169b,50,53),(0x79d12ebf,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1900f4,![13,-9,-40,3,-11,4,2,28,-8,-7,6,1,5]),(0x614bf,![12,-19,23,-21,-34,-7,7,-3,-15,-19,16,40,5]),(0x118c07,![11,5,-40,-1,-6,5,5,18,-11,-4,22,-16,-3]),(0x17747b,![10,-15,13,-40,-23,-9,32,-5,14,-17,10,-9,6]),(0x11510c6,![1,-4,-1,-1,4,1,0,0,1,1,-3,-4,-2])]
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
theorem conclusion : AffineWireTree.Solves t14350 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14350

namespace W113Vega13.C00.N14351
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14351
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14351.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xbc6d63bc9f8b8344,0x110101000102,[.raw 2 0x35ddfdf 10 0x1350201310203020106]⟩,⟨2,0x126ae5f13e0eba5dc,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013402]⟩,⟨2,0x5f2de1952b44c3f2,0x110101021000,[.raw 2 0x35ddf7f 10 0x1330201310202020106]⟩,⟨2,0xce05415f65f12640,0x110101001102,[.raw 2 0x35ddf5f 10 0x1350203040131020104]⟩,⟨2,0xfbba1c8d64a800d4,0x120101011000,[.raw 2 0x37ddd7f 10 0x13302012b0222020206]⟩,⟨2,0xb0584e3e779c8fb1,0x101201010001,[.raw 2 0x377ddfd 10 0x136020137020c020106]⟩,⟨2,0x69f24d085085bdeb,0x101201010011,[.raw 2 0x377ddf5 10 0x1360201040137020c04]⟩,⟨2,0x1706d4936a408b23,0x1101201010001,[.raw 2 0x177ddfd 10 0x136020c040137020104]⟩,⟨2,0x46fff6e77b0ef893,0x1101201010011,[.raw 2 0x177ddf5 10 0x136020c020106013702]⟩,⟨2,0x27734d5fc78add2c,0x120100111100,[.raw 2 0x37df55f 10 0x1330222020206012b02]⟩,⟨2,0x5470cfd2a1e913ca,0x10110201100,[.raw 2 0x3dd7f5f 12 0x137020130012f012d020108]⟩,⟨2,0x542c9427ec0b4d3e,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14351.length) := [(0x3fa734d1a97ea540,1,25),(0x6f64dd703ac6e77c,1,33),(0xbb82978607403bda,1,39),(0x5018783b63f68cc3c,3,13),(0xab0a6028db841dfe4,3,16),(0x1588c23cc73447b88,3,26),(0x904fb4319054fab40,3,34),(0x1952b33f9b8f6c9fb0,3,49),(0x6f083cb9dfdda3fcc,11,26),(0x2f7e6f478a8162f28,14,52),(0x262fa69ab655ccba8,14,53),(0x4544d487fa321492,15,48),(0x13f313985c4b151f8,15,51),(0x4c251c376bb5a1820,16,36),(0x3010b89e0e6235522,16,45),(0xd9e775dfc1e6cc78,16,46),(0x8cf7d3f106406b04,16,48),(0x341168ae3aa8d9d3e,16,53),(0xb793444af4611fc4,18,34),(0x3aa8ff21ebb42ab26,18,51),(0xe80d5e793f13d804,20,24),(0x22a6fce5e071e512,20,44),(0x157c617bc29fcc49a,20,51),(0x822d814e9fc4033c,21,54),(0x2048a6a454fe85fb4,23,34),(0x809f5ed3ec06d54e,23,48),(0x5bd95c4e5c682554,23,51),(0x17730570a4c60c5e,24,39),(0x513db94d75178af8,24,44),(0x19a531a6db84859de,24,48),(0x1bd3766c6c891c346,24,51),(0x1a1483a927590a2fe,24,52),(0x657a6440da1fb51fc,24,53),(0x161079f6d12f82c8,25,25),(0x345384f5c70a0ac0c,25,34),(0x467257da12d588dd8,25,36),(0x15ca7851f08702b80,25,43),(0x548829a0fafcddf6,25,48),(0x1ce4551d7909d2c76,25,50),(0x3557a138b9606ab50,25,54),(0x402e2e8e95c0ebf0,26,26),(0x1316a6ce66382ffc,26,46),(0x2067afd19178efab6,26,47),(0x3b9eeaa08b290f248,26,48),(0x190ec7a61befc1a52,26,54),(0xf8830d9b043b556,29,39),(0xac2c824c13e9a9fc,29,43),(0x1e5acb59646e45ff4,29,52),(0x24de2b58f90d35ede,29,53),(0x117fd6b79861f4060,29,54),(0x2929e27e964196b0,30,36),(0x6333d0864b2d88c,30,48),(0xa8c42d7f26df3276,31,49),(0x247345f7dd6cdd9f4,32,51),(0x7eabd599f996120,32,54),(0x7b2d70403357bd18,33,46),(0x1ef9c0410a8328a26,33,51),(0x3266fe029c4872078,33,54),(0x8d9415fcec72920,36,38),(0x1cb5a2ce364cfaf0,36,39),(0x169155bb523bcd8a2,36,45),(0x11f78b99896a36d7c,36,50),(0xa553be660c4c9954,36,55),(0x171864361d4bd124,39,43),(0x9d78becd45d359e,39,44),(0x275f9ed7b2d47e7f,39,49),(0x1d4e0a0e52f7c652,39,55),(0x9c3e227dc43f04b,40,48),(0x5efeae4d2fe43d89,41,48),(0x4a6586929092701e,42,48),(0xe783d63723970cb,42,51),(0x2aaa9a0f60029f08e,43,43),(0x1ac245a6ed59078a4,48,55),(0x2792ccccc9331b9ea,50,50),(0x2c4e3833523e0ef3,50,54),(0x11aa1a65b98476b00,52,52),(0x48ee9e810fee8e431,53,53),(0x477ab395f5c239fee,53,54),(0xe343850d8d4ef9bb,54,54),(0x3d9cc95b7707fca7b,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t14351 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14351

namespace W113Vega13.C00.N14352
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14352.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x5acc90332aed4,0x110101000112,[.raw 2 0x35ddfd7 8 0x134020131020304]⟩,⟨2,0x14e26cb5d1b851,0x1001010111002,[.raw 2 0x1f7757f 8 0x131020304013402]⟩,⟨2,0x56ff5c688705f,0x1001010111012,[.raw 2 0x1f77577 10 0x1310203020106013502]⟩,⟨2,0x13e5f9045b5274,0x110101001112,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0x19db7821b9b6f0,0x120101010001,[.raw 2 0x37dddfd 12 0x13401330131060136020904]⟩,⟨2,0x1584b2bbb7c38,0x121101010001,[.raw 2 0x375ddfd 23 0x23350a3319321931192f02260621221d041a6e13013602]⟩,⟨2,0x1512103c21dfc,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xb8efd1b9f49dc,0x101101210001,[.raw 2 0x375ddfd 12 0x132012f012c020108013602]⟩,⟨2,0x15ee3b3932ae4,0x111021000001,[.raw 2 0x357dffd 21 0x13202053605330530052d1e24041a06181e011411]⟩,⟨2,0x4af0167d4a708,0x1000120111110,[.raw 2 0x1fdf557 21 0x53605330530052d1e24041a06181e011411013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14352.length) := [(0x211d9f9a8118e8,1,13),(0xb81a3fb1983ba4,1,43),(0x102816015409ba2,1,49),(0x504a5d2edfbe72,1,53),(0x6806cf0a63cdf4,1,54),(0x34e6a1c9c800b0,3,16),(0xd9935ea1ccd824,3,49),(0xbe41b99cc58e00,11,26),(0x8d2b545b9bdaf8,11,31),(0x175d12ebd6df720,11,53),(0x11e429db4fe958,12,52),(0xbadb7d21fec718,12,53),(0x403021f85aff48,14,52),(0x179ebb6fd8d566,15,51),(0x2230d8b4fae364,16,48),(0x5709f6895948,16,50),(0xf96ee809d4242,16,51),(0x2230d8b4fae364,16,54),(0x239e5f3630b234,18,48),(0x7bea608da1258,18,50),(0x73949910b3b3dc,18,51),(0x2c3d607ce8440,19,36),(0x162c9253ebbf18,19,48),(0x269593a0e74d8,19,51),(0xf463c08cf63b8,24,29),(0x20909b52565ee8,24,34),(0x49d50d2850013c,24,36),(0x3e66c580e36b0,24,39),(0x2c9052fe259820,24,47),(0xb9d06804cb3bc,24,48),(0x21d7ff31bbbb0e,24,51),(0x4f0f955998a781,24,52),(0x27b7422f2e00b3,24,53),(0x24f88cda06ac50,25,36),(0x41afaf75bf4c,25,39),(0x13457825db1d84,25,47),(0x3cdaa7e067cda8,25,50),(0x483daa955e432,26,36),(0x5057b37e3a77c4,26,47),(0x47c2459be51a4c,26,48),(0x4880ccb9ec4c4,27,48),(0x28fef386485d4,28,51),(0x8733b2181140,29,29),(0x1c90faba57b2d4,29,36),(0x8df0a25965cdc,29,44),(0x314cb78455dc28,29,48),(0x17d899606420fa,29,51),(0x649d818ade75a7,29,52),(0x1f4ca04b65fb29,29,53),(0x1b70bce18d5340,30,36),(0x204344eb4e16bc,31,36),(0x577d040e42040,31,47),(0x149ec814b86408,31,48),(0x92876a33caf14,33,51),(0x2496512cbc6f0,34,39),(0xccfac19f69d24,34,49),(0x183ea577f17fd4,34,50),(0x392aded5e66d70,35,47),(0x12660fc9a9512,36,40),(0xe4d6a4d9d0ab,36,41),(0x136973015f7535,36,49),(0xabe6798e2306a,36,50),(0x344aa895d2e8,39,39),(0x1c969fb41a250,39,50),(0x1c39b0278ce56,39,54),(0x65da270c0fe4c,41,48),(0xc992220cac,41,51),(0x26acea2b4c95da,45,47),(0x2fa67ddde817b0,46,52),(0x452e17cb53aeca,47,49),(0x87630015240f2c,47,50),(0x278ebe6a5068b8,47,51),(0xb9ca14669b3bca,47,54),(0xa3ee54b347e326,48,49),(0x2a0a0b5d0c9f9e,49,50),(0x7d7dca505eee42,50,50),(0x9b87396d8aeade,50,54),(0x75cbc649f3326,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t14352 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14352

namespace W113Vega13.C00.N14353
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t14353
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t14353.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x7163e,0x110101020001,[.raw 2 0x35ddffd 12 0x13401330131060135020204]⟩,⟨2,0x1d5dd,0x1001210111000,[.raw 2 0x1f7757f 28 0x1c8354b337d3232317d2f0129042702ac240a1d6418039015013402]⟩,⟨2,38692,0x110201000111,[.raw 2 0x35fdfd5 28 0x1340201c8354b337d3232317d2f0129042702ac240a1d6418039015]⟩,⟨2,68698,0x110101000121,[.raw 2 0x35ddfdd 6 0x13402013502]⟩,⟨2,0x1eac9,0x1001010110002,[.raw 2 0x1f775ff 8 0x131020134020304]⟩,⟨2,1287,0x110101001112,[.raw 2 0x35ddf57 8 0x134020304013102]⟩,⟨2,0x2c2d7,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t14353.length) := [(4633,0,0),(9723,0,1),(9102,0,2),(8421,0,3),(8586,0,4),(8758,0,5),(9088,0,6),(9255,0,7),(8228,0,8),(9835,0,9),(8768,0,10),(8705,0,11),(8738,0,12),(4823,1,1),(8342,1,2),(8635,1,3),(8662,1,4),(9122,1,5),(9251,1,6),(8693,1,7),(8053,1,8),(9116,1,9),(9465,1,10),(8360,1,11),(9264,1,12),(4390,2,2),(8591,2,3),(8519,2,4),(8995,2,5),(8719,2,6),(8977,2,7),(8731,2,8),(9375,2,9),(9577,2,10),(8924,2,11),(8856,2,12),(0xf96de,2,47),(0xd5cc6,2,52),(4710,3,3),(9398,3,4),(9164,3,5),(9038,3,6),(8526,3,7),(9884,3,8),(8132,3,9),(8866,3,10),(8817,3,11),(0x919d89,3,12),(0x95b57,3,43),(0x1d23cd,3,45),(0x32c163,3,53),(4571,4,4),(9165,4,5),(9066,4,6),(8462,4,7),(9759,4,8),(8143,4,9),(9205,4,10),(8748,4,11),(9043,4,12),(4491,5,5),(9021,5,6),(8912,5,7),(9118,5,8),(8674,5,9),(8627,5,10),(8972,5,11),(9016,5,12),(4557,6,6),(8746,6,7),(8870,6,8),(8669,6,9),(8958,6,10),(8727,6,11),(9095,6,12),(4563,7,7),(8422,7,8),(9546,7,9),(9392,7,10),(8967,7,11),(8863,7,12),(5165,8,8),(7411,8,9),(8776,8,10),(9224,8,11),(9178,8,12),(5116,9,9),(9297,9,10),(9119,9,11),(8913,9,12),(3977,10,10),(9235,10,11),(8735,10,12),(0x16567c,10,47),(0x147e09,10,50),(0x167a62,10,52),(4506,11,11),(8738,11,12),(0x44fd0c,11,35),(0x51333,11,44),(4399,12,12),(0x6766f,12,35),(0x126d54,12,53),(0x591e5,13,48),(0x3b983,15,48),(54382,15,50),(5409,16,24),(35674,16,25),(0x2657c,16,43),(35922,16,50),(0x1b90f,17,48),(0x56382,17,53),(0x1c96a,18,53),(0x1c58d7,20,36),(0x41559,20,48),(0x63da3,20,50),(87534,20,51),(0x6e580,20,52),(0x6d6bd,21,48),(0x6f982,22,36),(0x1da52,22,51),(0x2c829,22,52),(0x1e816,23,48),(0x3a12a,24,34),(0x7df4e,24,36),(41411,24,39),(0x97a1e,24,47),(0x35e75,24,48),(0x28271,24,51),(0x3d17a,24,53),(53353,25,53),(77340,27,48),(0x6629d,29,34),(0x4b4cf,29,48),(0x39f8d,29,52),(0x188d8,30,48),(0x1af84,32,51),(0x3476a,33,48),(74521,34,39),(0xa0287,34,43),(0x262cc,34,47),(0x58cb5,34,51),(0x7e993,34,52),(0x25502f,35,36),(6451,35,39),(0x3f9103,35,47),(0x1b1d2c,35,50),(0x156634,36,48),(0x45a946,36,51),(0x85e40,36,53),(49,38,48),(16131,39,44),(7147,39,49),(43108,39,51),(37970,39,53),(0x1bf03,43,43),(0x136bbb,43,50),(6064,43,53),(0x2eba1,44,47),(0x41c37,46,47),(0xbe324,46,50),(0x1b9caa,46,52),(0x64824,47,49),(0x2143c0,47,51),(0xc62f3,47,53),(5828,49,50),(0xb1ab5,50,51),(0xec310,51,51),(0x134523,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(463,![39,-14,19,22,16,-12,-10,4,-40,-39,-3,35,40]),(1527,![12,-22,-23,-4,-14,10,-3,-14,-3,-5,40,-10,7]),(1283,![12,40,-19,4,8,7,20,-14,-9,-14,-4,-22,10]),(40698,![2,1,2,0,1,0,-1,-4,1,1,0,0,0]),(77,![22,16,8,-24,-21,-6,-2,15,-40,38,6,-2,-3])]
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
theorem conclusion : AffineWireTree.Solves t14353 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N14353

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve14353 : AffineWireTree.Solves t14353 goal := N14353.conclusion
theorem solve14352 : AffineWireTree.Solves t14352 goal := N14352.conclusion
theorem solve14351 : AffineWireTree.Solves t14351 goal := N14351.conclusion
theorem solve14350 : AffineWireTree.Solves t14350 goal := N14350.conclusion
theorem solve14349 : AffineWireTree.Solves t14349 goal := AffineWireTree.combine t14349 l14349 goal solve14350 solve14351
theorem solve14348 : AffineWireTree.Solves t14348 goal := AffineWireTree.combine t14348 l14348 goal solve14349 solve14352
theorem solve14347 : AffineWireTree.Solves t14347 goal := AffineWireTree.combine t14347 l14347 goal solve14348 solve14353
theorem solve14346 : AffineWireTree.Solves t14346 goal := N14346.conclusion
theorem solve14345 : AffineWireTree.Solves t14345 goal := N14345.conclusion
theorem solve14344 : AffineWireTree.Solves t14344 goal := AffineWireTree.combine t14344 l14344 goal solve14345 solve14346
theorem solve14343 : AffineWireTree.Solves t14343 goal := N14343.conclusion
theorem solve14342 : AffineWireTree.Solves t14342 goal := N14342.conclusion
theorem solve14341 : AffineWireTree.Solves t14341 goal := AffineWireTree.combine t14341 l14341 goal solve14342 solve14343
theorem solve14340 : AffineWireTree.Solves t14340 goal := N14340.conclusion
theorem solve14339 : AffineWireTree.Solves t14339 goal := N14339.conclusion
theorem solve14338 : AffineWireTree.Solves t14338 goal := AffineWireTree.combine t14338 l14338 goal solve14339 solve14340
theorem solve14337 : AffineWireTree.Solves t14337 goal := N14337.conclusion
theorem solve14336 : AffineWireTree.Solves t14336 goal := N14336.conclusion
theorem solve14335 : AffineWireTree.Solves t14335 goal := AffineWireTree.combine t14335 l14335 goal solve14336 solve14337
theorem solve14334 : AffineWireTree.Solves t14334 goal := AffineWireTree.combine t14334 l14334 goal solve14335 solve14338
theorem solve14333 : AffineWireTree.Solves t14333 goal := AffineWireTree.combine t14333 l14333 goal solve14334 solve14341
theorem solve14332 : AffineWireTree.Solves t14332 goal := AffineWireTree.combine t14332 l14332 goal solve14333 solve14344
theorem solve14331 : AffineWireTree.Solves t14331 goal := AffineWireTree.combine t14331 l14331 goal solve14332 solve14347
theorem solve14330 : AffineWireTree.Solves t14330 goal := N14330.conclusion
theorem solve14329 : AffineWireTree.Solves t14329 goal := N14329.conclusion
theorem solve14328 : AffineWireTree.Solves t14328 goal := AffineWireTree.combine t14328 l14328 goal solve14329 solve14330
theorem solve14327 : AffineWireTree.Solves t14327 goal := N14327.conclusion
theorem solve14326 : AffineWireTree.Solves t14326 goal := N14326.conclusion
theorem solve14325 : AffineWireTree.Solves t14325 goal := N14325.conclusion
theorem solve14324 : AffineWireTree.Solves t14324 goal := AffineWireTree.combine t14324 l14324 goal solve14325 solve14326
theorem solve14323 : AffineWireTree.Solves t14323 goal := N14323.conclusion
theorem solve14322 : AffineWireTree.Solves t14322 goal := AffineWireTree.combine t14322 l14322 goal solve14323 solve14324
theorem solve14321 : AffineWireTree.Solves t14321 goal := AffineWireTree.combine t14321 l14321 goal solve14322 solve14327
theorem solve14320 : AffineWireTree.Solves t14320 goal := AffineWireTree.combine t14320 l14320 goal solve14321 solve14328
theorem solve14319 : AffineWireTree.Solves t14319 goal := N14319.conclusion
theorem solve14318 : AffineWireTree.Solves t14318 goal := N14318.conclusion
theorem solve14317 : AffineWireTree.Solves t14317 goal := N14317.conclusion
theorem solve14316 : AffineWireTree.Solves t14316 goal := AffineWireTree.combine t14316 l14316 goal solve14317 solve14318
theorem solve14315 : AffineWireTree.Solves t14315 goal := AffineWireTree.combine t14315 l14315 goal solve14316 solve14319
theorem solve14314 : AffineWireTree.Solves t14314 goal := N14314.conclusion
theorem solve14313 : AffineWireTree.Solves t14313 goal := N14313.conclusion
theorem solve14312 : AffineWireTree.Solves t14312 goal := AffineWireTree.combine t14312 l14312 goal solve14313 solve14314
theorem solve14311 : AffineWireTree.Solves t14311 goal := N14311.conclusion
theorem solve14310 : AffineWireTree.Solves t14310 goal := N14310.conclusion
theorem solve14309 : AffineWireTree.Solves t14309 goal := AffineWireTree.combine t14309 l14309 goal solve14310 solve14311
theorem solve14308 : AffineWireTree.Solves t14308 goal := N14308.conclusion
theorem solve14307 : AffineWireTree.Solves t14307 goal := N14307.conclusion
theorem solve14306 : AffineWireTree.Solves t14306 goal := N14306.conclusion
theorem solve14305 : AffineWireTree.Solves t14305 goal := AffineWireTree.combine t14305 l14305 goal solve14306 solve14307
theorem solve14304 : AffineWireTree.Solves t14304 goal := AffineWireTree.combine t14304 l14304 goal solve14305 solve14308
theorem solve14303 : AffineWireTree.Solves t14303 goal := N14303.conclusion
theorem solve14302 : AffineWireTree.Solves t14302 goal := AffineWireTree.combine t14302 l14302 goal solve14303 solve14304
theorem solve14301 : AffineWireTree.Solves t14301 goal := N14301.conclusion
theorem solve14300 : AffineWireTree.Solves t14300 goal := AffineWireTree.combine t14300 l14300 goal solve14301 solve14302
theorem solve14299 : AffineWireTree.Solves t14299 goal := AffineWireTree.combine t14299 l14299 goal solve14300 solve14309
theorem solve14298 : AffineWireTree.Solves t14298 goal := AffineWireTree.combine t14298 l14298 goal solve14299 solve14312
theorem solve14297 : AffineWireTree.Solves t14297 goal := AffineWireTree.combine t14297 l14297 goal solve14298 solve14315
theorem solve14296 : AffineWireTree.Solves t14296 goal := N14296.conclusion
theorem solve14295 : AffineWireTree.Solves t14295 goal := N14295.conclusion
theorem solve14294 : AffineWireTree.Solves t14294 goal := AffineWireTree.combine t14294 l14294 goal solve14295 solve14296
theorem solve14293 : AffineWireTree.Solves t14293 goal := AffineWireTree.combine t14293 l14293 goal solve14294 solve14297
theorem solve14292 : AffineWireTree.Solves t14292 goal := N14292.conclusion
theorem solve14291 : AffineWireTree.Solves t14291 goal := N14291.conclusion
theorem solve14290 : AffineWireTree.Solves t14290 goal := N14290.conclusion
theorem solve14289 : AffineWireTree.Solves t14289 goal := N14289.conclusion
theorem solve14288 : AffineWireTree.Solves t14288 goal := AffineWireTree.combine t14288 l14288 goal solve14289 solve14290
theorem solve14287 : AffineWireTree.Solves t14287 goal := AffineWireTree.combine t14287 l14287 goal solve14288 solve14291
theorem solve14286 : AffineWireTree.Solves t14286 goal := N14286.conclusion
theorem solve14285 : AffineWireTree.Solves t14285 goal := N14285.conclusion
theorem solve14284 : AffineWireTree.Solves t14284 goal := AffineWireTree.combine t14284 l14284 goal solve14285 solve14286
theorem solve14283 : AffineWireTree.Solves t14283 goal := N14283.conclusion
theorem solve14282 : AffineWireTree.Solves t14282 goal := AffineWireTree.combine t14282 l14282 goal solve14283 solve14284
theorem solve14281 : AffineWireTree.Solves t14281 goal := AffineWireTree.combine t14281 l14281 goal solve14282 solve14287
theorem solve14280 : AffineWireTree.Solves t14280 goal := AffineWireTree.combine t14280 l14280 goal solve14281 solve14292
theorem solve14279 : AffineWireTree.Solves t14279 goal := AffineWireTree.combine t14279 l14279 goal solve14280 solve14293
theorem solve14278 : AffineWireTree.Solves t14278 goal := AffineWireTree.combine t14278 l14278 goal solve14279 solve14320
theorem solve14277 : AffineWireTree.Solves t14277 goal := AffineWireTree.combine t14277 l14277 goal solve14278 solve14331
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
    have v11714 : Valid t11714 x := by
      refine push_valid 38 t8832 ⟨negLinear l8832, true⟩ x v8832 ?_
      change 0 < evalLinear (negLinear l8832) x
      rw [evalLinear_neg, e8832]
      exact neg_pos.mpr (hneg 5771 (by decide))
    have e11714 : evalLinear l11714 x = signedMass w 4920 := eval_mask w 4920 l11714 (by decide +kernel)
    have v12104 : Valid t12104 x := by
      refine push_valid 38 t11714 ⟨negLinear l11714, true⟩ x v11714 ?_
      change 0 < evalLinear (negLinear l11714) x
      rw [evalLinear_neg, e11714]
      exact neg_pos.mpr (hneg 4920 (by decide))
    have e12104 : evalLinear l12104 x = signedMass w 7512 := eval_mask w 7512 l12104 (by decide +kernel)
    have v12105 : Valid t12105 x := by
      refine push_valid 38 t12104 ⟨l12104, false⟩ x v12104 ?_
      change 0 ≤ evalLinear l12104 x
      rw [e12104]
      exact hpos 7512 (by decide)
    have e12105 : evalLinear l12105 x = signedMass w 4921 := eval_mask w 4921 l12105 (by decide +kernel)
    have v12106 : Valid t12106 x := by
      refine push_valid 38 t12105 ⟨l12105, false⟩ x v12105 ?_
      change 0 ≤ evalLinear l12105 x
      rw [e12105]
      exact hpos 4921 (by decide)
    have e12106 : evalLinear l12106 x = signedMass w 1423 := eval_mask w 1423 l12106 (by decide +kernel)
    have v14064 : Valid t14064 x := by
      refine push_valid 38 t12106 ⟨negLinear l12106, true⟩ x v12106 ?_
      change 0 < evalLinear (negLinear l12106) x
      rw [evalLinear_neg, e12106]
      exact neg_pos.mpr (hneg 1423 (by decide))
    have e14064 : evalLinear l14064 x = signedMass w 4785 := eval_mask w 4785 l14064 (by decide +kernel)
    have v14065 : Valid t14065 x := by
      refine push_valid 38 t14064 ⟨l14064, false⟩ x v14064 ?_
      change 0 ≤ evalLinear l14064 x
      rw [e14064]
      exact hpos 4785 (by decide)
    have e14065 : evalLinear l14065 x = signedMass w 4414 := eval_mask w 4414 l14065 (by decide +kernel)
    have v14277 : Valid t14277 x := by
      refine push_valid 38 t14065 ⟨negLinear l14065, true⟩ x v14065 ?_
      change 0 < evalLinear (negLinear l14065) x
      rw [evalLinear_neg, e14065]
      exact neg_pos.mpr (hneg 4414 (by decide))
    exact solve14277 x (fun j => hw.nonneg _) (weights_mass w hw) v14277
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
