import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
def t2 := AffineClosure.positive t1 l1
def l2 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t306 := AffineClosure.negative t2 l2
def l306 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t328 := AffineClosure.negative t306 l306
def l328 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,1,-1,1,1,-1]
def t329 := AffineClosure.positive t328 l328
def l329 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t359 := AffineClosure.negative t329 l329
def l359 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t360 := AffineClosure.positive t359 l359
def l360 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t440 := AffineClosure.negative t360 l360
def l440 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t441 := AffineClosure.positive t440 l440
def l441 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t442 := AffineClosure.positive t441 l441
def l442 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t443 := AffineClosure.positive t442 l442
def t444 := AffineClosure.negative t442 l442
def t445 := AffineClosure.negative t441 l441
def l445 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t446 := AffineClosure.positive t445 l445
def t447 := AffineClosure.negative t445 l445
def t448 := AffineClosure.negative t440 l440
def l448 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t449 := AffineClosure.positive t448 l448
def l449 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t450 := AffineClosure.positive t449 l449
def l450 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,1,-1,1,1]
def t451 := AffineClosure.positive t450 l450
def l451 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t452 := AffineClosure.positive t451 l451
def t453 := AffineClosure.negative t451 l451
def l453 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t454 := AffineClosure.positive t453 l453
def t455 := AffineClosure.negative t453 l453
def l455 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t456 := AffineClosure.positive t455 l455
def l456 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t457 := AffineClosure.positive t456 l456
def t458 := AffineClosure.negative t456 l456
def t459 := AffineClosure.negative t455 l455
def t460 := AffineClosure.negative t450 l450
def t461 := AffineClosure.negative t449 l449
def l461 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t462 := AffineClosure.positive t461 l461
def t463 := AffineClosure.negative t461 l461
def l463 : Linear 13 := ![1,1,-1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t464 := AffineClosure.positive t463 l463
def l464 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t465 := AffineClosure.positive t464 l464
def t466 := AffineClosure.negative t464 l464
def t467 := AffineClosure.negative t463 l463
def l467 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t468 := AffineClosure.positive t467 l467
def t469 := AffineClosure.negative t467 l467
def l469 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,1]
def t470 := AffineClosure.positive t469 l469
def l470 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t471 := AffineClosure.positive t470 l470
def l471 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t472 := AffineClosure.positive t471 l471
def l472 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t473 := AffineClosure.positive t472 l472
def l473 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t474 := AffineClosure.positive t473 l473
def t475 := AffineClosure.negative t473 l473
def t476 := AffineClosure.negative t472 l472
def t477 := AffineClosure.negative t471 l471
def l477 : Linear 13 := ![-1,1,-1,1,1,1,1,-1,1,-1,-1,1,1]
def t478 := AffineClosure.positive t477 l477
def l478 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,1,-1]
def t479 := AffineClosure.positive t478 l478
def t480 := AffineClosure.negative t478 l478
def t481 := AffineClosure.negative t477 l477
def t482 := AffineClosure.negative t470 l470
def t483 := AffineClosure.negative t469 l469
def t484 := AffineClosure.negative t448 l448
def l484 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,-1,-1,-1,1]
def t485 := AffineClosure.positive t484 l484
def l485 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t486 := AffineClosure.positive t485 l485
def l486 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t487 := AffineClosure.positive t486 l486
def t488 := AffineClosure.negative t486 l486
def t489 := AffineClosure.negative t485 l485
def t490 := AffineClosure.negative t484 l484
def l490 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t491 := AffineClosure.positive t490 l490
def l491 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t492 := AffineClosure.positive t491 l491
def t493 := AffineClosure.negative t491 l491
def t494 := AffineClosure.negative t490 l490
end W113Vega13.C08

namespace W113Vega13.C08.N443
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t443
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t443.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x318d2f1,0x112011000011,[.raw 2 0x35f5ff5 6 0x13602013102]⟩,⟨2,0x81dd016,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13102013602]⟩,⟨2,0x1c5e79e,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013102]⟩,⟨2,0x5ae77c7,0x1121001010011,[.raw 2 0x177ddf5 12 0x1340133012d020c08012f02]⟩,⟨2,0x5870f7d,0x121001010011,[.raw 2 0x377ddf5 12 0x1340133012d06012f020c04]⟩,⟨2,0x15eb444,0x20110101100,[.raw 2 0x3fd775f 12 0x12f0201340133012d020c08]⟩,⟨2,0x27446c1,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f020133012e012d020b08]⟩,⟨2,0x3c88b8d,0x1001001211001,[.raw 2 0x1f7dd7d 12 0x12e020133012f012d020b08]⟩,⟨2,0x18cffa5,0x1101001211001,[.raw 2 0x177dd7d 12 0x12e020b040133012f012d06]⟩,⟨2,0x12cc76c,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x133012e012d06012f020b04]⟩,⟨2,0x6f29e24,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,0x303a047,0x110010000112,[.raw 2 0x35f7fd7 32 0x12d0206eb3306d23206eb2e242b01261e2102f217141502f21403861215a515]⟩,⟨2,0x2560274,0x1101021010011,[.raw 2 0x177ddf5 8 0x135020b04012f02]⟩,⟨2,0x6a07b51,0x1020010000111,[.raw 2 0x1ff7fd5 12 0x12c0201340133012f020b08]⟩,⟨2,0x1dfccdd,0x10110200110,[.raw 2 0x3dd7fd7 12 0x133012f012d06012e020b04]⟩,⟨2,0x1b090c1,0x1020110101100,[.raw 2 0x1fd775f 12 0x12f020c0401340133012d06]⟩,⟨2,0x29650a7,0x1001010110012,[.raw 2 0x1f775f7 8 0x135022204013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t443.length) := [(0x439e9,0,0),(0x878e7,0,1),(0x873bf,0,2),(0x874fe,0,3),(0x8751f,0,4),(0x87796,0,5),(0x87489,0,6),(0x87601,0,7),(0x87665,0,8),(0x875fc,0,9),(0x8718f,0,10),(0x87279,0,11),(0x879db,0,12),(0x4388c,1,1),(0x87509,1,2),(0x8750c,1,3),(0x87590,1,4),(0x870ac,1,5),(0x8746a,1,6),(0x874a7,1,7),(0x87302,1,8),(0x87423,1,9),(0x878c4,1,10),(0x73b38b98,1,11),(0x1629a73f,1,12),(0xb0d0502,1,17),(0xd9e3b95,1,29),(0x43b73,2,2),(0x8751f,2,3),(0x8758a,2,4),(0x874e8,2,5),(0x875c6,2,6),(0x87536,2,7),(0x874c3,2,8),(0x87647,2,9),(0x874ea,2,10),(0x87440,2,11),(0x873ce,2,12),(0x43a85,3,3),(0x874e4,3,4),(0x87538,3,5),(0x874fd,3,6),(0x8752c,3,7),(0x87516,3,8),(0x87512,3,9),(0x87519,3,10),(0x87514,3,11),(0x48682b07,3,12),(0x32fdd4fe,3,16),(0xbc9f4ab,3,17),(0x66e9dd8,3,18),(0x79e8a09,3,29),(0x14c967a3,3,34),(0x9ed499cf,3,36),(0x34e5027,3,37),(0x2082692,3,42),(0x56836b25,3,49),(0x26b67289,3,50),(0x43af6,4,4),(0x8746d,4,5),(0x874e4,4,6),(0x87596,4,7),(0x87488,4,8),(0x8762b,4,9),(0x8741c,4,10),(0x87420,4,11),(0x875a6,4,12),(0x4397a,5,5),(0x8757f,5,6),(0x8739a,5,7),(0x87408,5,8),(0x872a4,5,9),(0x87943,5,10),(0x8794e,5,11),(0x87092,5,12),(0x43b37,6,6),(0x87430,6,7),(0x87532,6,8),(0x8749b,6,9),(0x875e4,6,10),(0x8763a,6,11),(0x872ca,6,12),(0x43aed,7,7),(0x87405,7,8),(0x875df,7,9),(0x8752e,7,10),(0x87480,7,11),(0x875a4,7,12),(0x43a74,8,8),(0x873a5,8,9),(0x87788,8,10),(0x87743,8,11),(0x872dd,8,12),(0x43b40,9,9),(0x8754b,9,10),(0x87431,9,11),(0x8746b,9,12),(0x57cecdd,9,51),(0x43941,10,10),(0x87312,10,11),(0x87764,10,12),(0x43a5d,11,11),(0x8769c,11,12),(0x415c8863,11,35),(0x45dd40a,11,43),(0x1ef69c8e,11,45),(0x43aa2,12,12),(0x1447d82,12,43),(0xcdabdcc4,12,45),(0x1f2b1c7,13,46),(0x154ab8af,14,51),(0x8b92523,16,44),(0x5ba32bf,16,45),(0x222c87a3,16,46),(0x31ea45,17,43),(0x103f27ef,17,51),(0x17a66c06,17,52),(0x11bf148c,18,35),(0x14f8de9,18,43),(0x14bc9a40,18,51),(0x12e59b16,24,35),(0x75d11e,24,43),(0x76e1677,24,44),(0x84f27e4,24,45),(0x26fcd24b,24,51),(0x8ca78fd,29,35),(0x1d7a0b70,29,36),(0xb81d70,29,39),(0x4a0e58,29,43),(0x21d53f0,29,48),(0x129d82a6,29,51),(0x6a1e28b,29,53),(0x53aca76,32,52),(0x4e87b4ff,34,44),(0x7af2c5a,34,50),(0x38d89d88,35,36),(0x2e2eaa5d,35,54),(0xc7f8f9,36,43),(0x4b609406,36,45),(0x554442e,36,49),(0xbf4f0e,37,43),(0x398b8ef,43,52),(0xa07b8b,43,54),(0x11ac32f6,44,44),(0x3b54dc75,44,53),(0xd29700a,44,54),(0x22d21243,45,51),(0x8c6ec649,45,54),(0x6f3fa019,46,53),(0x1d73dd06,46,54),(0xd08bdda,47,47),(0x10ffdd9,48,49),(0x8af54aa,48,52),(0x6d83f504,51,54),(0x272c6c69,52,53),(0x684badc1,52,54),(0x9ccd740,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x84062,![24,2,-40,0,-12,13,-13,-7,12,-29,4,19,27]),(0x5f58950,![1,0,-4,0,-1,2,0,3,0,1,2,-4,-4]),(0x99808,![28,4,-6,0,17,-36,-28,23,-21,24,-15,-27,40]),(0x5fef4,![7,-26,-7,0,23,35,6,10,-40,-5,-37,13,-7]),(0x8cd25,![34,-40,1,0,4,-40,-5,-5,-20,-9,35,27,-32])]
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
theorem conclusion : AffineWireTree.Solves t443 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N443

namespace W113Vega13.C08.N444
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t444
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t444.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,55844,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13602012d0209020606]⟩,⟨2,0x2672e,0x1000100121100,[.raw 2 0x1fdf75f 19 0x136020534052d021e021d02190218020d0a0f]⟩,⟨2,11711,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,0x1ff2e,0x1001001211001,[.raw 2 0x1f7dd7d 12 0x12e020133012f012d020b08]⟩,⟨2,21503,0x1101001210011,[.raw 2 0x177ddf5 12 0x133012e012d020b08012f02]⟩,⟨2,34754,0x1101001211001,[.raw 2 0x177dd7d 12 0x12e020b040133012f012d06]⟩,⟨2,42191,0x111001020011,[.raw 2 0x357dff5 12 0x1340133012d060136020704]⟩,⟨2,41996,0x1121001010011,[.raw 2 0x177ddf5 12 0x1340133012c020b08012f02]⟩,⟨2,40342,0x20110101100,[.raw 2 0x3fd775f 12 0x12f0201340133012c020b08]⟩,⟨2,44047,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f020133012e012d020b08]⟩,⟨2,90638,0x121001010011,[.raw 2 0x377ddf5 19 0x1340133012d060136012f012c01250203020b]⟩,⟨2,18344,0x1101021010011,[.raw 2 0x177ddf5 8 0x135020b04012f02]⟩,⟨2,3200,0x110101001102,[.raw 2 0x35ddf5f 8 0x132020135022204]⟩,⟨2,49849,0x10110200110,[.raw 2 0x3dd7fd7 12 0x133012f012d06012e020b04]⟩,⟨2,12772,0x1020110101100,[.raw 2 0x1fd775f 19 0x136012f012c01250203020b01340133012d06]⟩,⟨2,0x26224,0x110010000112,[.raw 2 0x35f7fd7 28 0x12d02053632333232372e022b0221021d181702151614181201aa17]⟩,⟨2,88267,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t444.length) := [(5646,0,0),(12370,0,1),(12347,0,2),(11433,0,3),(11229,0,4),(11407,0,5),(11517,0,6),(11349,0,7),(11440,0,8),(11466,0,9),(11376,0,10),(11523,0,11),(11447,0,12),(5608,1,1),(11166,1,2),(11438,1,3),(12317,1,4),(11421,1,5),(11451,1,6),(11446,1,7),(11415,1,8),(11460,1,9),(11452,1,10),(11453,1,11),(11456,1,12),(0x7d076,1,37),(5487,2,2),(11433,2,3),(12378,2,4),(11501,2,5),(11306,2,6),(11469,2,7),(11443,2,8),(11328,2,9),(11493,2,10),(11445,2,11),(11565,2,12),(5837,3,3),(11470,3,4),(11702,3,5),(11672,3,6),(11717,3,7),(11672,3,8),(11654,3,9),(11699,3,10),(11681,3,11),(11703,3,12),(0x493e1,3,13),(0x1334b2,3,16),(0x8f44e,3,29),(0x2889b1,3,35),(0x5a016,3,36),(0x4b58f,3,44),(0x1cd88c,3,45),(0x4860e,3,51),(63498,3,52),(5611,4,4),(11453,4,5),(11504,4,6),(11350,4,7),(11490,4,8),(11487,4,9),(11363,4,10),(11500,4,11),(11422,4,12),(5849,5,5),(11666,5,6),(11720,5,7),(11691,5,8),(11713,5,9),(11684,5,10),(11638,5,11),(11701,5,12),(5844,6,6),(11678,6,7),(11665,6,8),(11655,6,9),(11743,6,10),(11760,6,11),(11686,6,12),(5885,7,7),(11705,7,8),(11708,7,9),(11721,7,10),(11657,7,11),(11730,7,12),(5836,8,8),(11693,8,9),(11675,8,10),(11654,8,11),(11640,8,12),(0x5992b,9,9),(11738,9,10),(11665,9,11),(11740,9,12),(0x12e54e,9,44),(0x29f678,9,51),(5855,10,10),(11677,10,11),(11663,10,12),(5859,11,11),(11623,11,12),(0xa1703,11,35),(0x1b933,11,43),(0x21ec34,11,45),(0x11c645,11,46),(0x2ef0c9,11,51),(0x1ce445,11,52),(0x1862dc,11,54),(5847,12,12),(93977,12,44),(0xe5d73,12,45),(0x2b5f1,12,52),(0x54ee2,14,45),(0x1bd7f,18,35),(5018,18,43),(38417,18,44),(23967,18,46),(87696,18,51),(0x41897,18,52),(51985,20,29),(25134,23,51),(0x46405,24,35),(27384,24,46),(25077,24,52),(0x1e9d5,24,54),(86539,25,29),(33672,25,36),(0x1df06,29,29),(7660,29,37),(79048,29,45),(92744,29,47),(0x19f9b,29,53),(55964,30,51),(40852,31,51),(0x14b5b6,34,44),(0x3d6e2,35,36),(0x70071,35,37),(0x21163,35,48),(7822,36,43),(0xb551b,36,52),(0x26997,37,45),(90271,37,51),(4459,37,52),(568,40,43),(18402,40,46),(4456,40,52),(5587,43,53),(0x7cc6a,44,44),(67950,44,53),(0x6145f,45,51),(54781,45,52),(0x19b494,46,53),(0x1a86e,47,47),(45745,47,51),(0x83680,50,52),(0x9868d,52,53),(0x79389,53,53),(0x30f28,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(25860,![1,0,-4,0,1,1,-2,0,0,-2,1,1,2]),(446,![6,0,-40,0,7,7,-21,1,3,-21,14,11,17]),(44679,![4,0,-2,0,-3,3,1,0,2,0,-3,1,-2]),(0x25e2e,![0,1,2,0,0,0,0,-3,0,-1,-2,4,2]),(24609,![1,-3,-1,0,2,-2,1,-2,2,0,1,2,-4])]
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
theorem conclusion : AffineWireTree.Solves t444 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N444

namespace W113Vega13.C08.N446
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t446
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t446.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x21968,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13102013602]⟩,⟨2,53172,0x1020100111100,[.raw 2 0x1fdf55f 17 0x19351933192c012b01263203190d013602]⟩,⟨2,46004,0x112011000011,[.raw 2 0x35f5ff5 6 0x13602013102]⟩,⟨2,9001,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013102]⟩,⟨2,21309,0x110110200110,[.raw 2 0x35d7fd7 23 0xa360f350f33142d0a24021e02190418020f1413012e02]⟩,⟨2,0x33755,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,0x1be21,0x110010000112,[.raw 2 0x35f7fd7 32 0x12d0206eb3306d23206eb2e242b01261e2102f217141502f21403861215a515]⟩,⟨2,73698,0x10110200110,[.raw 2 0x3dd7fd7 12 0x133012f012d06012e020b04]⟩,⟨2,16748,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013502]⟩,⟨2,93898,0x1021011010011,[.raw 2 0x1f75df5 32 0x64344b333230192f7d2c012b01260a1d1e190a180a170a141e0d01af1b013502]⟩,⟨2,3042,0x1001011211001,[.raw 2 0x1f75d7d 12 0x12e02070401350133012d06]⟩,⟨2,0x21407,0x121001010011,[.raw 2 0x377ddf5 12 0x1340133012d06012f020c04]⟩,⟨2,35747,0x1001001211001,[.raw 2 0x1f7dd7d 23 0x12e020a360f350f33142d0a24021e02190418020f1413]⟩,⟨2,46569,0x1020110101100,[.raw 2 0x1fd775f 12 0x12f020c0401340133012d06]⟩,⟨2,2055,0x1020010000111,[.raw 2 0x1ff7fd5 23 0x12c0232364b3564346433012b0128141e14180a0f7d13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t446.length) := [(6912,0,0),(15192,0,1),(14837,0,2),(15214,0,3),(13453,0,4),(15371,0,5),(15081,0,6),(15249,0,7),(15279,0,8),(15174,0,9),(15231,0,10),(15264,0,11),(15326,0,12),(7380,1,1),(14756,1,2),(14775,1,3),(15219,1,4),(14796,1,5),(14767,1,6),(14764,1,7),(14772,1,8),(14770,1,9),(14780,1,10),(14792,1,11),(14780,1,12),(0x99e39,1,19),(0x62d6e,1,45),(7838,2,2),(14781,2,3),(15688,2,4),(14418,2,5),(15098,2,6),(14576,2,7),(14564,2,8),(14775,2,9),(14690,2,10),(14675,2,11),(14657,2,12),(7376,3,3),(15226,3,4),(14759,3,5),(14755,3,6),(0x28e8c,3,7),(14783,3,8),(14747,3,9),(14755,3,10),(14754,3,11),(14765,3,12),(50369,3,15),(0xb92da,3,16),(0x38d8e,3,19),(0x149f4a,3,24),(0x5846d,3,25),(0x671c7,3,36),(8747,3,41),(80273,3,42),(0x225e8,3,43),(0xa32c1,3,44),(14521,3,45),(0x3805af,3,48),(6949,4,4),(15058,4,5),(15382,4,6),(15118,4,7),(15108,4,8),(15185,4,9),(15174,4,10),(15133,4,11),(15221,4,12),(7429,5,5),(14648,5,6),(14832,5,7),(14843,5,8),(14797,5,9),(14805,5,10),(14817,5,11),(14762,5,12),(7498,6,6),(14592,6,7),(14620,6,8),(14725,6,9),(14748,6,10),(14857,6,11),(14861,6,12),(7471,7,7),(14916,7,8),(14907,7,9),(14810,7,10),(14593,7,11),(14575,7,12),(0xe185d,7,51),(7445,8,8),(14831,8,9),(14777,8,10),(14669,8,11),(14684,8,12),(7432,9,9),(14795,9,10),(14618,9,11),(14652,9,12),(0x20954,9,48),(7392,10,10),(14767,10,11),(14767,10,12),(7530,11,11),(15070,11,12),(94039,11,52),(0xc6999,11,53),(7498,12,12),(0x25005,12,43),(0x19677,12,52),(0x31868,13,44),(41352,13,46),(0x7ee71,14,45),(0x46afd,15,51),(0x9fc01,16,44),(0x9139b,16,46),(0x1f02a,16,53),(0x2a3f6,17,51),(0x7f7a3,18,35),(4523,18,43),(21450,24,43),(0x7cfd9,24,44),(0x4cb57,24,51),(0x35444,24,53),(0x9137c,25,44),(0x3bba4,25,47),(65851,25,53),(0x45cd4,27,51),(78940,28,51),(31283,29,35),(70003,29,45),(71218,29,48),(0x2e93a,29,51),(27245,29,52),(70713,30,51),(7615,32,51),(69712,35,49),(0x1fa71,35,50),(0x20d34,36,43),(0x11d0fc,36,44),(0x35493,36,52),(0x4b5777,36,53),(0xee64e,36,54),(0xb784e,39,54),(2853,43,43),(0x25d8b,43,54),(0xadb41,44,45),(0x1f58a,44,47),(0xf69b4,44,48),(0x101844,44,54),(0x8ad10,45,49),(0x3261b,45,51),(0x289b12,45,53),(0x91727,47,47),(0x7be5f,48,51),(0x10d807,48,53),(59553,48,54),(39957,50,52),(0x8639d,51,54),(0x7a5ce,52,52),(0x16208c,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35729,![2,0,-4,0,-2,2,-2,1,1,0,0,0,0]),(268,![17,0,-40,0,-21,15,-17,10,11,1,3,1,1]),(29201,![1,0,-1,0,0,0,1,-3,-1,-2,0,4,4]),(173,![9,0,-8,0,-4,3,12,-26,-14,-24,-3,40,40])]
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
theorem conclusion : AffineWireTree.Solves t446 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N446

namespace W113Vega13.C08.N447
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t447
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t447.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x91457b273a78aa43f37d132971b84c60e64,0x1000100121100,[.raw 2 0x1fdf75f 19 0x136020534052d021e021d02190218020d0a0f]⟩,⟨2,0x9cadaef6098ba0bb7cdb362fb8282c910,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,0x4a286cbbbd74d534975a12bc4da75fe5296,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13602012d0209020606]⟩,⟨2,0xa69c5ce36391f1507990d72f3b3f32f6fa,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013102]⟩,⟨2,0x4a16fdda4407599f6b8aa8c2f88cbbb7062,0x20110101100,[.raw 2 0x3fd775f 12 0x12f0201340133012c020b08]⟩,⟨2,0x32c922ba8107883ba9871c8dde6a8469674,0x111001020011,[.raw 2 0x357dff5 12 0x1340133012d060136020704]⟩,⟨2,0xbfc9b2b8e8578334d2e8667b6f492ad322,0x1121001010011,[.raw 2 0x177ddf5 12 0x1340133012c020b08012f02]⟩,⟨2,0x7f60c6737232c617d1e3b09044b47de79c,0x1001101111002,[.raw 2 0x1f5d57f 28 0x53632333232372e022b0221021d181702151614181201aa17012d02]⟩,⟨2,0xa20da52b615e0efc2ae503998746b66be98,0x110010000112,[.raw 2 0x35f7fd7 28 0x12d02053632333232372e022b0221021d181702151614181201aa17]⟩,⟨2,0x88a358cf4c1758ad7350aaff87287aca54,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,0x5478fb413b5759867e1bf9e502c8f3dc3c,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013502]⟩,⟨2,0x395dcd07379b6d4732d27fbfe007c84aa6,0x1021011010011,[.raw 2 0x1f75df5 32 0x64344b333230192f7d2c012b01260a1d1e190a180a170a141e0d01af1b013502]⟩,⟨2,0x4bd091e77169ba81633fa8e7c9faafaf786,0x10110200110,[.raw 2 0x3dd7fd7 12 0x133012f012d06012e020b04]⟩,⟨2,0x664ab12ea49dfddd8cf1aecc3b8a769e6f6,0x1001001211001,[.raw 2 0x1f7dd7d 12 0x12e020133012f012d020b08]⟩,⟨2,0x8687addddfcb823b154daa73e4105192e0,0x1020010000111,[.raw 2 0x1ff7fd5 12 0x12c0201340133012f020b08]⟩,⟨2,0x7aeb246845661632b16eb92c2960f324f2,0x1001001111002,[.raw 2 0x1f7d57f 19 0x12e020a2d0a24011d011b0118011401120a0f]⟩,⟨2,0x473408121f41f92995a47bdb4f1fd9b7b80,0x121001010011,[.raw 2 0x377ddf5 19 0x1340133012d060136012f012c01250203020b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t447.length) := [(0x2ef9701e6c5b4a1909715ac69ede63c06a8,1,13),(0xfb2baddb4a50c75ad826c1d9d4d5289e590,3,13),(0x9a15e05efa91fb8ec66c489072011d6a160,3,25),(0x373c4f584e9d5a8afbe02ab02e6c4a2064c,3,31),(0xd8c74f060da83cbe57e869a468416fca7c,3,33),(0x5e4750af65ea62152665a91e7fee2449400,3,41),(0x2bb568e9981e662702b7cbdd300714159fc,9,29),(0x205b13adf7ce5cfbda5a1fed8bdb4d2349b4,9,51),(0x2c6792f5b045a69f7367d1818a5f563fcac,11,43),(0x27074ad4a0f6278cd969dd22779f895ba60,13,25),(0x11b9726e19b85971abb4aab6903a8cdfe6a,13,44),(0x219e66193b083dbd535bc9173df962f48de,13,46),(0xe8c1892b10d940d70d39794affae90a9e2,13,52),(0x1bda26c86ebedd4f673161aef1df9e05854,14,53),(0xb959dfea1a8630f0a04bd43b8981e8384fc,16,35),(0x330b4d19512c623336d434f701c267a7be2,16,44),(0x2d87e47620526a3194a33ff4fbc2f1a0826,16,45),(0x45f2175692b6d767d44c7aecb226af385d8,16,51),(0xf5bbad855ccd30e1b0d11599a64f3259c8e,16,53),(0x7364227c035867f525004a2f6987224d1e4,16,54),(0xd4f83005a985cdf4b5a753d6f79113a8d90,18,35),(0x5b947a7d8ed8a8cd05ae33e41d095b387e,18,43),(0x7b05364a71bb2919d5d22cdf986edca2036,18,46),(0x57469058f2c4b74f573c7497dd99570dda,18,52),(0x27fec4a739e6be187aff1be6c27fcd62fd2,18,53),(0x288798a2beaea4dbc0b87d75164e5b27b3c,19,52),(0x19229c26a17a9047d2b047b19c1be78d203a,20,45),(0x1555b6a8bf5134ecb3750ae10a6cde4d583a,20,51),(0xa501fcecd8cc864a6d72fafb0f7c6d92992,22,48),(0x15dcdc99fee6ede78ac62ed79891ed32d1c,23,25),(0xddcf243752d372be08a0cdb4f9a864c20,23,43),(0x3055aa9218ae1edc35381ef119b41c621c4,24,35),(0x22a4d49c35963272b9ee6efa1b3c70b064,24,43),(0x449a6ddf733fb4f312869575369007842da,24,44),(0x19107c02eb3913b99cef9d5b6b86806e2468,24,46),(0x4896e6cb8846c49a870e5adcd1c35dd7328,24,47),(0x9bad97e2dc0c8dd2f20bc15284c3e5de470,24,53),(0x1f62f8c2e1241123a85ae07b17bb1715bce,24,54),(0x2666395ffb97aa25a629fd851b87c748c10,25,25),(0x251ef6b4beafcbd0dea9f472885de5ea570,25,29),(0x31be84e85abe7d6dcfa740ba9a51ee7536a,25,44),(0x8be39c3bf913bd6334c7887e3fa26c14bb0,27,51),(0x5137e206e675517796a534560b8e6c1721a,27,53),(0x55824eb3bf4b0869f701e71ca9260c24c98,29,29),(0x19df369218e99babb8935f88de23eeb59fc,33,48),(0x114a530d2d5185f8f5d5933a814d8343adc4,35,36),(0x7a028265524a2900900e348c0185b31dce,35,37),(0xe2fde06d3ef513605d245082872524cb74,36,43),(0x261ea0bc0eeea87c4ccd5d6db7db3749840a,36,46),(0x6f77adecd17e2c9262630323e1256e9d152e,36,52),(0x818c328b570bc4b48f3f16297dddfcd5b2,37,43),(0x3088b28f3c1a8b3b495dcbb74829515e91b,37,46),(0x3b253adfe20742a97e7a64c03d120fbdacf,37,53),(0x184715ae49e705c26ee458cc3083358234e,38,45),(0x3a76e859f645058cadd47b148baaadcb1e,40,44),(0x15fbf6f9f5cda8d99cb75eea8024ddfd2ec,40,51),(0xd7d80cac1b9ab63ebf3325b246a234525b,42,45),(0x389e4415ecc2eeab4443710fdd2ee8d1dcc,44,44),(0x3117833df00f75203d6b0203e6c3805df918,44,45),(0x1077e0cc219b6bfc6b9f94da2988ef8ceeea,45,50),(0x2298915f2838bc7788377e8172bbc5334778,45,51),(0x89b4632d4ed792e58d231c3211b0329cabc,45,54),(0xea93377fc42e154108e61f11db8b3a3e753,46,48),(0x84c4bab5fb7ec00a3566544d22b22b2c0b5,48,51),(0x17095dbaacc8040fc626e59b2b4f112b65b9,48,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xaa5022606851703b39df2a653dd4d12b6,![8,-1,-15,1,26,4,-40,-13,-7,-9,1,10,7]),(0x689115617bbd116e52a3eb3351323483180,![4,0,-3,0,0,-2,2,0,-4,3,2,0,1]),(0xc4e87d844303a7e517ea273af17d39cc8,![39,0,-25,-5,-3,-19,17,-1,-40,26,19,4,7]),(0xb94fc160bbe8060cd3c4314debfba702d4,![1,-2,0,0,-1,2,-1,0,-1,-1,-1,-4,4]),(0x14d3abbfdfb56250987e0ac74a88e3a588,![3,10,17,40,-14,-10,-17,19,-15,-10,14,0,0]),(0x1e8a3b0619eeb16066413ac3d042bb699f6,![4,-1,0,0,-4,3,0,-1,2,1,-1,-2,-4]),(0x1519cde35697531229c6cbaa5ced03aace4,![3,-1,-2,0,0,1,1,-3,-1,-4,-1,2,2]),(0x5bb2cab223f7008f897d4fbd4077bf11a,![14,-11,-2,-19,1,18,-6,10,-40,29,-21,-16,30]),(0xa051ea3be12b040e8db3d967b115b3ed6,![1,12,40,1,4,-16,-5,-35,-22,6,-26,35,34])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t447 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N447

namespace W113Vega13.C08.N452
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t452
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t452.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x183d0e4836799e951b26138,0x1000110121100,[.raw 2 0x1fd775f 13 0x1938012b012632241909013602]⟩,⟨2,0x610ba8b9a8c4c12da2260c,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020136020c04]⟩,⟨2,0xde432d9cab3fb83f47c48e,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f020133012e012d020b08]⟩,⟨2,0x144bf4e47e7ec9a079fa5cc,0x1001010101210,[.raw 2 0x1f77777 26 0x138020196340196320d2b012a07260a213c203c1d3c0e02c513]⟩,⟨2,0x1518550391f0b0b7e0274b0,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013602]⟩,⟨2,0x267ea04a2b97ea8dec2dde,0x1101021010011,[.raw 2 0x177ddf5 8 0x135020b04012f02]⟩,⟨2,0x126583cf678eb6d8d1c45dc,0x1001010111002,[.raw 2 0x1f7757f 15 0x1938012b0128190701330132012d06]⟩,⟨2,0x430ca9f6a5f3afa02e53e,0x1101001210011,[.raw 2 0x177ddf5 12 0x133012e012d020b08012f02]⟩,⟨2,0x21502808b22e36e0290a42,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,0x987886e07140efcb7eb1ee,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13502012f020b04]⟩,⟨2,0x192753ef40a0356b32460a,0x110101010201,[.raw 2 0x35dddfd 26 0x196340196320d2b012a07260a213c203c1d3c0e02c513013802]⟩,⟨2,0xc1472e274bbd91edbf32e,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013102]⟩,⟨2,0xd10bd7d4be5b336eab3b74,0x110010000121,[.raw 2 0x35f7fdd 8 0x12d020133020304]⟩,⟨2,0x114f623a37ce89235330450,0x110010000112,[.raw 2 0x35f7fd7 32 0x12d0206eb3306d23206eb2e242b01261e2102f217141502f21403861215a515]⟩,⟨2,0xf6712c8c9f9e16f1e89394,0x110010000211,[.raw 2 0x35f7ff5 23 0x12d02053805350a330a320531052e04200418020e1413]⟩,⟨2,0xc8e11478b8ae553da1a05a,0x121001010011,[.raw 2 0x377ddf5 8 0x13602012f020c04]⟩,⟨2,0x66eaeb87eb0301c6f824a8,0x111001020011,[.raw 2 0x357dff5 13 0x136021938012b012632241909]⟩,⟨2,0x5ce6e7c500a69a67695728,0x1001011010012,[.raw 2 0x1f75df7 8 0x135020132022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t452.length) := [(0x2251a59b8437873bbbc168,3,38),(0xa34e91eea09523f2275ae2,3,40),(0xd46bb798597e6fbe4c6be8,11,43),(0xe30eb0b212a3ae0016e928,12,43),(0xd17bf42717a0127866f4a8,13,44),(0x4c1bf871d904726acb86198,13,46),(0x22d317ae87d5e37c89cc26a,14,48),(0x1048a7a8759cb533ab73aec,15,44),(0x18f6a82079a3d4c78fb7e00,16,16),(0x14f5744e447b52817fdd830,16,17),(0x213468c9d9729834085f692,16,45),(0x354504fd74a62df5f1da730,16,46),(0x4635bc8b8a2e8a8b30d4fcc,16,50),(0x6ea39ba6318da888309244,16,56),(0xe942d3126e66aecb9d7f68,17,17),(0x73df79ff9863fb98ef61ec,17,32),(0x319ee7e4711cc4a5d87d86c,18,35),(0x493af206232f9510ad0e2a,20,56),(0x345c94a0e7d817b83caafe,21,52),(0x11fae9e5068add34e4cccbe,21,53),(0x27525943c2bbb440c7578f4,21,56),(0xb20f2e658a81e5a00551da,22,52),(0x5081c4eb9310efac512634,23,35),(0x121c34d80493c3a6c57bfcc,23,47),(0x19f220e17955b1630182350,23,56),(0x4c95a15d2361f2cd632e570,24,35),(0xd16b1e99536f28b7d407b4,24,46),(0x21beed60e89461ea7a0010,25,25),(0xcefdc4b152bc216f618040,25,47),(0x27fb91ca51ce3c9f027cd62,26,56),(0x98a8de0d97d362b4e87b82,27,47),(0x1d83ae5267878ca8282afec,28,52),(0x2fa0f3eceee47a4b49e0e14,29,29),(0x3a0add99d9e20c59ff36e6,29,37),(0x1861e962f57fe7ffb379dc,29,40),(0xe89cced181c1284eed712,29,47),(0x95d43d9bd480239135c788,29,50),(0x2e88bed1c538b25270fbb0c,30,50),(0x12de95cf7e77c3c89064406,30,53),(0x1cb1753777bc666c1072218,31,35),(0x50cc64d0c96659d3b27d3e,31,44),(0x1b48a08cca25f79ef3db5a,32,38),(0x17cc03bd71059688373522,32,43),(0x45259612fade9989ef1db0,32,45),(0x26f56e0d4edb1db606a1bda,32,48),(0xa3ee3680165daff23e6a34,32,53),(0x685eaaf0f3fe024f1c2414,32,55),(0x65dbec9a548e6235e8ec6e,34,40),(0xe8b44165249a9f8b5da98e,35,40),(0x22de513d4022d9e05c0650,35,43),(0x338f7068d4c6a52143e1b2c,35,52),(0x3ceef49b511d433b7c14d96,35,55),(0x1ead86730aeee660ac3630,36,43),(0x6becc89520486fde37432c,38,44),(0xfbbbd5aba6ae8c89d9009,38,51),(0x12696473095111d19c86e7,38,52),(0x3191bbb4b9174dd3544190,38,56),(0x921d0572ea476f32be6d,40,40),(0x40a0639adefb00e82eb4d9,40,44),(0x96adb41be4c31838717e35,40,46),(0x3435e6a6a9e71674572c14,40,47),(0x5d98851825af5e8ab0132c,41,50),(0x653deec18c525e5c7f5890,41,56),(0x26290773d1a2db03a5fadd,42,52),(0x18f3f68a1463bef14a91c3,42,56),(0x9d57bf18f990f38795ca,43,43),(0xad9786d1ab26e3e9dcad79,43,46),(0x7ad7ce9abe9b0f7a4c61c1,43,50),(0x49e9fa13286f4b450d7438,43,52),(0xa7fa1ef74fbb969f70429c2,44,45),(0x5bff248a403147e32ddb929,44,48),(0xe6d7e9db02abe4afe72bc92,46,48),(0x73df6cb5afd2c0fc1952b83,47,47),(0x2cdfc86106f95f675336a15,51,55)]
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
theorem conclusion : AffineWireTree.Solves t452 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N452

namespace W113Vega13.C08.N454
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t454
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t454.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,58409,0x1121001010011,[.raw 2 0x177ddf5 8 0x136020c04012f02]⟩,⟨2,99075,0x1101021010011,[.raw 2 0x177ddf5 8 0x135020b04012f02]⟩,⟨2,0x1cbfa,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,0x1885c,0x1001010101112,[.raw 2 0x1f77757 16 0x1390134012f012e012d02090c013802]⟩,⟨2,0x242da,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f020135020b04]⟩,⟨2,30098,0x110201010001,[.raw 2 0x35fddfd 12 0x1380201390134012f020908]⟩,⟨2,7986,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13502012f020b04]⟩,⟨2,25297,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013602]⟩,⟨2,0x1a543,0x111001020011,[.raw 2 0x357dff5 15 0x1360219391934192f012b0126190b]⟩,⟨2,27596,0x121001010011,[.raw 2 0x377ddf5 8 0x13602012f020c04]⟩,⟨2,87288,0x1001001211001,[.raw 2 0x1f7dd7d 12 0x12e0201360134012f020b08]⟩,⟨2,88815,0x110010000112,[.raw 2 0x35f7fd7 34 0x12d0206eb3306d23206eb2e242b01281e2102f217141502f21402fc120a1115a517]⟩,⟨2,0x18b5a,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t454.length) := [(10477,0,0),(19492,0,1),(21444,0,2),(21765,0,3),(21870,0,4),(20668,0,5),(20890,0,6),(21502,0,7),(20436,0,8),(20518,0,9),(21654,0,10),(21515,0,11),(21587,0,12),(0xb7634,0,57),(10113,1,1),(22610,1,2),(21031,1,3),(21868,1,4),(20432,1,5),(20522,1,6),(20956,1,7),(20878,1,8),(20356,1,9),(20904,1,10),(22017,1,11),(22339,1,12),(10178,2,2),(21377,2,3),(19370,2,4),(22138,2,5),(21660,2,6),(21442,2,7),(21368,2,8),(21930,2,9),(21086,2,10),(20511,2,11),(20225,2,12),(11054,3,3),(20943,3,4),(21227,3,5),(20657,3,6),(21531,3,7),(19859,3,8),(20719,3,9),(21395,3,10),(20874,3,11),(20812,3,12),(0x30650,3,55),(9979,4,4),(22142,4,5),(22094,4,6),(21298,4,7),(22076,4,8),(22216,4,9),(21184,4,10),(20477,4,11),(20131,4,12),(10350,5,5),(20377,5,6),(20973,5,7),(20404,5,8),(20308,5,9),(20638,5,10),(21598,5,11),(21755,5,12),(10655,6,6),(21026,6,7),(20931,6,8),(20454,6,9),(20688,6,10),(21377,6,11),(21125,6,12),(0x16aedb,6,45),(10729,7,7),(20229,7,8),(20694,7,9),(21078,7,10),(20987,7,11),(20765,7,12),(11021,8,8),(20832,8,9),(20550,8,10),(21460,8,11),(21703,8,12),(10319,9,9),(21004,9,10),(21533,9,11),(21933,9,12),(0x137ee4,9,35),(0x5bc1b,9,51),(0x1a09c3,9,52),(0xf4f07,9,53),(10836,10,10),(20775,10,11),(21029,10,12),(10357,11,11),(20518,11,12),(10327,12,12),(0x4dcb8,13,46),(77844,13,50),(0x40e49,14,51),(0x361c9,14,52),(13915,14,53),(0x2eb62,14,54),(0x5ab1b,14,57),(0x2fbbc,15,57),(4148,16,44),(0x2b336,16,57),(0x78fcb,17,35),(91070,17,52),(0x68af8,17,57),(33937,20,44),(0x1ba40,24,24),(0x2b62f,24,35),(98782,24,44),(63917,24,46),(0x1f1ed,24,52),(13767,26,57),(0x39123,29,54),(1334,30,50),(84747,31,57),(0x2ba35,32,55),(0x2be0c,32,57),(14888,35,43),(0x1b7546,35,45),(0xec26a,35,46),(0x13e5dc,35,47),(0x93ec3,35,50),(0x13adf3,35,52),(0x1653fc,35,55),(0x3457c5,35,57),(0x15558a,36,57),(0x4c0bb,37,45),(0x783df,37,47),(423,38,43),(922,40,43),(15581,40,44),(47116,43,55),(24018,43,56),(37891,43,57),(0x1c0373,44,45),(0xb0739,44,47),(0x2c45f,44,52),(0x4e31c,44,53),(0x5d017,44,55),(0xff451,44,57),(0x1fc0a,45,48),(0x51547,45,50),(0x6eafb,45,52),(0x14ab05,46,47),(0x2b1aa,46,51),(0x18d02c,46,53),(0x278cf,46,54),(0x10d21e,47,50),(0x1b21af,47,52),(0x3910f,48,50),(0x2e764,48,52),(49953,49,53),(0x186bf,50,54),(57037,51,53),(0x6b7ef,51,55),(0x49355,52,57),(0xa6651,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(19349,![0,0,1,0,1,1,4,2,0,-2,-4,1,-3]),(509,![4,-1,-13,3,-10,-10,-40,-24,5,22,39,-10,29]),(387,![21,37,-33,1,-40,26,17,4,15,26,2,-20,-27]),(1108,![25,-1,-11,11,-2,8,-13,-20,20,-40,-10,6,0]),(327,![21,-20,-16,-16,11,-40,27,2,10,-8,28,-12,-20]),(766,![21,-8,6,37,-9,4,-7,21,-40,-9,17,-7,-11])]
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
theorem conclusion : AffineWireTree.Solves t454 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N454

namespace W113Vega13.C08.N457
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t457.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,63353,0x1101021010011,[.raw 2 0x177ddf5 8 0x135020b04012f02]⟩,⟨2,81428,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013102]⟩,⟨2,78168,0x1121001010011,[.raw 2 0x177ddf5 8 0x136020c04012f02]⟩,⟨2,70951,0x1001001211001,[.raw 2 0x1f7dd7d 23 0x12e020a390a330f2d0a22041e021d02180210140b1913]⟩,⟨2,0x1fad1,0x1001010101112,[.raw 2 0x1f77757 14 0x134012e012d020902030a013802]⟩,⟨2,38227,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020136020c04]⟩,⟨2,0x2018e,0x1000110121100,[.raw 2 0x1fd775f 13 0x1934012b012632031909013602]⟩,⟨2,45615,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,9358,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013602]⟩,⟨2,28879,0x110101001102,[.raw 2 0x35ddf5f 23 0x13202193b012b3222021d021a16190a18021028015013]⟩,⟨2,0x1e202,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,84185,0x110010000112,[.raw 2 0x35f7fd7 34 0x12d0206eb3306d23206eb2e242b01281e2102f217141502f21402fc120a1115a517]⟩,⟨2,20331,0x10110200110,[.raw 2 0x3dd7fd7 15 0x1390133012d01270209012e020b04]⟩,⟨2,71049,0x121001010011,[.raw 2 0x377ddf5 8 0x13602012f020c04]⟩,⟨2,18888,0x111001020011,[.raw 2 0x357dff5 13 0x136021934012b012632031909]⟩,⟨2,4960,0x110201010001,[.raw 2 0x35fddfd 10 0x1380201340209020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t457.length) := [(2181,0,0),(4014,0,1),(2497,0,2),(3792,0,3),(1926,0,4),(2218,0,5),(4052,0,6),(3210,0,7),(4065,0,8),(1200,0,9),(4309,0,10),(3287,0,11),(2467,0,12),(1720,1,1),(3737,1,2),(3776,1,3),(2480,1,4),(3158,1,5),(2034,1,6),(3998,1,7),(2215,1,8),(2834,1,9),(2995,1,10),(4103,1,11),(2979,1,12),(35969,1,59),(2680,2,2),(3815,2,3),(3917,2,4),(1307,2,5),(3523,2,6),(3927,2,7),(2230,2,8),(2883,2,9),(3436,2,10),(4022,2,11),(2898,2,12),(0x478eeb,3,3),(2611,3,4),(2143,3,5),(3098,3,6),(3926,3,7),(2794,3,8),(2144,3,9),(3773,3,10),(3693,3,11),(2549,3,12),(0x1a357,3,14),(0xc0122,3,17),(0x1fc3c,3,38),(0x1d643e,3,44),(0x348696,3,52),(0x187486,3,58),(0x1b04a,3,59),(2124,4,4),(3688,4,5),(3496,4,6),(2958,4,7),(2835,4,8),(4748,4,9),(2283,4,10),(2809,4,11),(3581,4,12),(2041,5,5),(3754,5,6),(1292,5,7),(5251,5,8),(4032,5,9),(3083,5,10),(2593,5,11),(3907,5,12),(1284,6,6),(3896,6,7),(1503,6,8),(2596,6,9),(2679,6,10),(2703,6,11),(3535,6,12),(1899,7,7),(3165,7,8),(1742,7,9),(4579,7,10),(3349,7,11),(2617,7,12),(1216,8,8),(3887,8,9),(2032,8,10),(3174,8,11),(3754,8,12),(2736,9,9),(2393,9,10),(3421,9,11),(4545,9,12),(0x277b0,9,35),(0x1c1380,9,52),(0x70c67,9,58),(1852,10,10),(2840,10,11),(2418,10,12),(2271,11,11),(2816,11,12),(0x7abe6,11,46),(0x13ce14,11,54),(1592,12,12),(0x7962c,14,35),(511,14,43),(0x558bb,14,52),(6220,14,58),(0x3478c,16,45),(12952,17,43),(0x62de6,17,51),(91028,17,54),(0x46728,24,35),(0x20d23,24,46),(0x58314,24,52),(34279,24,58),(2902,25,53),(0x450d4,29,53),(0x26e1c,29,54),(0x21bc7,30,45),(0x10148a,35,44),(0x9bbef,35,45),(0x47d2b3,35,46),(0xefcac,35,49),(0x192cc,35,50),(0x9e01a,35,52),(72118,35,57),(0x1dfeea,36,45),(10838,38,52),(99654,43,46),(2261,43,53),(40114,43,59),(0x392d7,44,48),(0x86dfb,44,53),(0xf3a86,44,59),(96413,45,45),(0x20b0c3,45,48),(0x316e2,45,50),(0x117482,45,52),(67812,45,56),(0x2af37,45,58),(0x3bc6c5,46,48),(0xfe537,46,53),(0x1d4d1b,46,59),(0x19299,47,52),(0x81cf5,47,58),(0x28344,48,52),(0x23daa,48,54),(0xdd403,49,59),(68148,50,54),(0x20fca,50,59),(44919,52,53),(0x8d142,52,58),(0x6c8e6,53,53),(0xa08cc,53,57),(0x26e48,53,59),(0x1d460d,54,59),(0xb9130,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(686,![2,3,-5,0,-26,14,16,22,7,30,0,-27,-40]),(735,![38,6,-40,0,-29,20,-6,-16,22,-29,-4,7,0]),(43,![16,-19,6,0,6,-11,29,13,-18,-40,9,-30,-4]),(1012,![21,-24,6,0,-3,30,-33,19,-40,7,-23,0,6]),(792,![13,-5,-36,-1,-27,15,3,15,12,1,29,-40,-24]),(0x1e135,![2,-4,1,0,2,-1,-3,1,-1,-1,-1,-2,0]),(293,![24,24,25,29,-24,-40,-1,30,-15,-39,24,20,-24])]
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
theorem conclusion : AffineWireTree.Solves t457 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N457

namespace W113Vega13.C08.N458
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t458
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t458.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,31063,0x1020110100100,[.raw 2 0x1fd77df 10 0x139020c040136020304]⟩,⟨2,76963,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020136020c04]⟩,⟨2,0x1e120,0x1000110121100,[.raw 2 0x1fd775f 13 0x1934012b012632031909013602]⟩,⟨2,50819,0x20110100100,[.raw 2 0x3fd77df 10 0x139020136020c020306]⟩,⟨2,2275,0x10110200100,[.raw 2 0x3dd7fdf 10 0x13902012e020b020106]⟩,⟨2,2180,0x1000110120100,[.raw 2 0x1fd77df 13 0x1934012b012619070136020304]⟩,⟨2,73858,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f020135020b04]⟩,⟨2,29996,0x110110200110,[.raw 2 0x35d7fd7 23 0xa390a330f2d0a22041e021d02180210140b1913012e02]⟩,⟨2,18398,0x10110200110,[.raw 2 0x3dd7fd7 15 0x1390133012d01270209012e020b04]⟩,⟨2,37202,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12c020904013b020b04]⟩,⟨2,68830,0x1010010000211,[.raw 2 0x1df7ff5 10 0x12c02013b020b020906]⟩,⟨2,49942,0x1121001010011,[.raw 2 0x177ddf5 8 0x136020c04012f02]⟩,⟨2,9409,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013102]⟩,⟨2,66363,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,520,0x1101001210011,[.raw 2 0x177ddf5 12 0x133012e012d020b08012f02]⟩,⟨2,6118,0x1001010100112,[.raw 2 0x1f777d7 14 0x134012e012d0209080138020304]⟩,⟨2,68831,0x120101010001,[.raw 2 0x37dddfd 8 0x13802013a020904]⟩,⟨2,43837,0x1101001211001,[.raw 2 0x177dd7d 15 0x12e020b0401390133012d01270209]⟩,⟨2,23171,0x121001011011,[.raw 2 0x377dd75 10 0x1360203040139020c04]⟩,⟨2,43040,0x111001020011,[.raw 2 0x357dff5 13 0x136021934012b012632031909]⟩,⟨2,0x23da0,0x110010000112,[.raw 2 0x35f7fd7 34 0x12d0206eb3306d23206eb2e242b01281e2102f217141502f21402fc120a1115a517]⟩,⟨2,27168,0x110010001112,[.raw 2 0x35f7f57 42 0x12d02030402de39193801963701af3502f73301af3202f72e01af2c082b032a461d141801961206871b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t458.length) := [(13671,0,0),(27672,0,1),(27960,0,2),(27642,0,3),(27759,0,4),(27570,0,5),(27675,0,6),(27695,0,7),(27617,0,8),(28028,0,9),(27623,0,10),(27691,0,11),(27498,0,12),(13924,1,1),(27536,1,2),(27586,1,3),(27565,1,4),(27708,1,5),(27543,1,6),(27455,1,7),(27761,1,8),(27578,1,9),(27769,1,10),(27797,1,11),(27628,1,12),(0x2f4fc,1,48),(0x9d243,1,50),(13663,2,2),(27660,2,3),(27581,2,4),(27704,2,5),(27723,2,6),(27669,2,7),(27595,2,8),(27328,2,9),(27671,2,10),(27617,2,11),(27818,2,12),(13840,3,3),(27666,3,4),(27685,3,5),(27637,3,6),(27656,3,7),(27665,3,8),(27644,3,9),(27627,3,10),(27639,3,11),(27685,3,12),(0x6a779,3,15),(0x67839,3,25),(0x4aa60,3,32),(11008,3,38),(2135,3,40),(0xe444d,3,44),(0x1d5ab4,3,58),(13826,4,4),(27695,4,5),(27698,4,6),(27678,4,7),(27662,4,8),(27549,4,9),(27614,4,10),(27606,4,11),(27651,4,12),(13802,5,5),(27605,5,6),(27547,5,7),(27725,5,8),(27776,5,9),(27651,5,10),(27713,5,11),(27592,5,12),(13878,6,6),(27792,6,7),(27526,6,8),(27721,6,9),(27602,6,10),(27596,6,11),(27641,6,12),(0x14ff73,6,45),(13973,7,7),(27402,7,8),(27593,7,9),(27560,7,10),(27450,7,11),(27707,7,12),(0xd48ad,7,45),(0x1439fa,7,46),(0x31b07,7,59),(13932,8,8),(27667,8,9),(27724,8,10),(27794,8,11),(27637,8,12),(13554,9,9),(27611,9,10),(27565,9,11),(27794,9,12),(0x1b54fd,9,52),(13860,10,10),(27710,10,11),(27653,10,12),(13881,11,11),(27629,11,12),(0x9e8f4,11,17),(0x1b1d48,11,45),(0x1f3405,11,46),(0x31cff1,11,59),(13765,12,12),(0x14c23f,12,45),(85575,14,45),(0x6503b,16,45),(67326,16,59),(14611,17,17),(94786,24,44),(32168,24,46),(0x1ae02,25,44),(32499,25,58),(0x23fd8,27,58),(83857,29,29),(62414,29,56),(0x26501,31,45),(0x2694e,31,58),(15490,35,40),(0xad71e,35,48),(0x3e3e4,35,50),(0x229392,35,52),(0x233506,35,53),(0xdd1ba,36,59),(10925,38,45),(15989,38,59),(6704,40,45),(16404,40,46),(852,40,59),(0xedc30,44,45),(0x1938f,44,53),(24565,44,55),(76256,45,52),(0x22e1f,46,52),(0x87801,46,53),(0x1c787,47,47),(76542,47,52),(0x2331e,47,58),(0xaef2f,47,59),(0x56101,48,54),(0x40c24,48,59),(0xa8192,49,53),(22737,50,54),(0x609a6,52,55),(0x64078,52,57),(0x97ff0,52,59),(0x3067e,53,53),(24986,53,58),(0xd000f,55,58),(0x44197,57,59),(0x1aa79,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(74234,![1,0,-1,0,-4,2,1,1,1,2,2,-3,-4]),(685,![30,-6,-30,0,-8,10,6,-4,1,-40,-1,-5,15]),(1129,![4,-26,7,0,5,-10,19,40,-31,1,-12,-23,7]),(98575,![1,-4,0,0,1,4,-3,-1,-2,0,0,1,-3])]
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
theorem conclusion : AffineWireTree.Solves t458 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N458

namespace W113Vega13.C08.N459
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t459
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t459.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,70356,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,0x1d3fc,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13502012f020b04]⟩,⟨2,38501,0x1101001210001,[.raw 2 0x177ddfd 10 0x13a0223020c06012702]⟩,⟨2,0x1ca6b,0x121001010011,[.raw 2 0x377ddf5 8 0x13602012f020c04]⟩,⟨2,11458,0x121001011011,[.raw 2 0x377dd75 10 0x1360203040139020c04]⟩,⟨2,8281,0x20110100100,[.raw 2 0x3fd77df 10 0x139020136020c020306]⟩,⟨2,0x1d9d7,0x20110101100,[.raw 2 0x3fd775f 8 0x12f020136020c04]⟩,⟨2,74949,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f020135020b04]⟩,⟨2,50137,0x110201011001,[.raw 2 0x35fdd7d 10 0x1380203040134020904]⟩,⟨2,4550,0x111001010021,[.raw 2 0x357ddfd 8 0x136020134020304]⟩,⟨2,0x198cc,0x1010010000211,[.raw 2 0x1df7ff5 12 0x12c02013a01310130022308]⟩,⟨2,69706,0x1010010000112,[.raw 2 0x1df7fd7 21 0x12c020f3a05270a23021e021c021a04120a031411]⟩,⟨2,48826,0x1001010100112,[.raw 2 0x1f777d7 14 0x134012e012d0209080138020304]⟩,⟨2,26466,0x1101201010011,[.raw 2 0x177ddf5 10 0x13a020c020106012f02]⟩,⟨2,14139,0x1101201010001,[.raw 2 0x177ddfd 8 0x13a020c04012702]⟩,⟨2,21189,0x1001101110002,[.raw 2 0x1f5d5ff 30 0x1e3a1e39193837331931372e1e2c012b022a0a170c12018717012d020304]⟩,⟨2,9482,0x110010000112,[.raw 2 0x35f7fd7 32 0x12d0206eb3306d23206eb2e242b01261e2102f217141502f21403861215a515]⟩,⟨2,72952,0x110010001112,[.raw 2 0x35f7f57 30 0x12d0203041e3a1e39193837331931372e1e2c012b022a0a170c12018717]⟩,⟨2,15895,0x1001010110012,[.raw 2 0x1f775f7 8 0x135022204013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t459.length) := [(1705,0,0),(4639,0,1),(4039,0,2),(4761,0,3),(4455,0,4),(5880,0,5),(4914,0,6),(5125,0,7),(5895,0,8),(4504,0,9),(5410,0,10),(3893,0,11),(4724,0,12),(2337,1,1),(4594,1,2),(4861,1,3),(5006,1,4),(4937,1,5),(4647,1,6),(4976,1,7),(4866,1,8),(4911,1,9),(4867,1,10),(4640,1,11),(4629,1,12),(2943,2,2),(4838,2,3),(6052,2,4),(3895,2,5),(4135,2,6),(5328,2,7),(3804,2,8),(6281,2,9),(4687,2,10),(5044,2,11),(4785,2,12),(2427,3,3),(4751,3,4),(4828,3,5),(4841,3,6),(4822,3,7),(4819,3,8),(4805,3,9),(4823,3,10),(4813,3,11),(4818,3,12),(0x2551c,3,13),(0x806bb,3,14),(0x1750a9,3,16),(0x7fcf2,3,17),(0x377d9,3,19),(0x1a1fb1,3,35),(0xd3351,3,37),(0x22d101,3,44),(0xd6e75,3,46),(0x5947a,3,56),(2478,4,4),(4710,4,5),(4535,4,6),(3868,4,7),(4779,4,8),(4379,4,9),(4255,4,10),(6062,4,11),(6073,4,12),(2127,5,5),(5372,5,6),(5472,5,7),(4304,5,8),(4755,5,9),(5081,5,10),(4490,5,11),(4255,5,12),(2325,6,6),(5835,6,7),(4931,6,8),(4666,6,9),(4728,6,10),(3931,6,11),(3778,6,12),(0x40f4b,6,53),(2534,7,7),(4871,7,8),(4091,7,9),(3787,7,10),(5468,7,11),(4313,7,12),(2329,8,8),(4906,8,9),(5494,8,10),(4087,8,11),(4374,8,12),(2873,9,9),(4870,9,10),(4625,9,11),(4810,9,12),(0x1261e4,9,51),(2590,10,10),(4325,10,11),(4526,10,12),(2898,11,11),(5867,11,12),(0x129ae5,11,44),(2964,12,12),(2441,12,43),(0x296f66,12,45),(0x1b36e4,12,52),(0xd3d6c,13,46),(0x6f1a2,13,58),(4782,14,43),(15743,14,49),(0x3e4e5,14,51),(56008,14,53),(0x5611e,14,54),(36490,16,35),(30933,16,46),(0x819b1,16,58),(25303,17,53),(38294,20,51),(0x52f7b,24,35),(0x633a9,25,35),(20771,25,51),(0x30ab4,30,35),(0x6fadb,35,39),(0xc02f6,35,45),(0x15f500,35,52),(0x3fac3,35,53),(0x1788a3,35,55),(0xd268a,35,58),(11944,37,43),(0x72631,37,45),(0x86fde,37,52),(17008,40,44),(45686,43,46),(33348,43,58),(0x1b4064,44,45),(0x212b3,44,48),(0xabbd1,44,52),(0x7c66e,44,53),(0x20e09,44,55),(33627,44,58),(0xb70c9,45,48),(0x542c1,45,54),(16605,47,51),(0x59eaf,48,53),(0x7d542,48,54),(0x11f916,49,53),(0x7299c,50,52),(0x8a5d5,51,52),(0xc9855,51,58),(0x3a165,52,52),(0x4844e,53,53),(0xb3de3,53,54),(0x1d7fc,54,58),(0x8c78b,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(598,![5,1,-2,0,-24,8,25,12,8,13,12,-40,-39]),(540,![26,1,-31,0,-9,12,8,-6,11,-40,-7,3,0]),(550,![3,-2,-10,0,3,0,-26,-40,24,10,27,-23,10]),(586,![14,4,-40,0,-37,18,15,16,18,-1,20,-19,-21]),(821,![16,-7,-16,0,11,8,-40,-9,8,-6,-6,-3,-3]),(115,![40,10,14,0,-30,10,19,-38,10,-38,-25,31,9]),(805,![40,2,-13,0,11,-31,7,15,-31,6,0,6,-9]),(166,![12,20,35,0,-35,-15,-32,27,-15,-34,25,-40,40])]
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
theorem conclusion : AffineWireTree.Solves t459 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N459

namespace W113Vega13.C08.N460
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t460
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t460.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x22363,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f0201360134012e020b08]⟩,⟨2,0x1edef,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,29422,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f020135020b04]⟩,⟨2,96252,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013602]⟩,⟨2,79685,0x1121001010011,[.raw 2 0x177ddf5 8 0x136020c04012f02]⟩,⟨2,6087,0x1000110121100,[.raw 2 0x1fd775f 13 0x1934012b012632031909013602]⟩,⟨2,0x22210,0x111001020011,[.raw 2 0x357dff5 13 0x136021934012b012632031909]⟩,⟨2,11840,0x1101021010011,[.raw 2 0x177ddf5 8 0x135020b04012f02]⟩,⟨2,52867,0x110110200110,[.raw 2 0x35d7fd7 12 0x1360134012f020b08012e02]⟩,⟨2,15157,0x1001001211001,[.raw 2 0x1f7dd7d 12 0x12e0201360134012f020b08]⟩,⟨2,39080,0x1101001211001,[.raw 2 0x177dd7d 12 0x12e020b0401360134012f06]⟩,⟨2,0x26073,0x110010000112,[.raw 2 0x35f7fd7 25 0x12d020537193319320531142e012b0c1702150a140e125515]⟩,⟨2,0x1a3d4,0x110010000211,[.raw 2 0x35f7ff5 17 0x12d020537053305320418021504110f0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t460.length) := [(36091,0,0),(73745,0,1),(74270,0,2),(73270,0,3),(74091,0,4),(72646,0,5),(73126,0,6),(73036,0,7),(72964,0,8),(74024,0,9),(74128,0,10),(73396,0,11),(73973,0,12),(35912,1,1),(73161,1,2),(73329,1,3),(73578,1,4),(73429,1,5),(72949,1,6),(73879,1,7),(73049,1,8),(73489,1,9),(74173,1,10),(73010,1,11),(73118,1,12),(36302,2,2),(73554,2,3),(72987,2,4),(73886,2,5),(73124,2,6),(73320,2,7),(73812,2,8),(72806,2,9),(73360,2,10),(73529,2,11),(73429,2,12),(36645,3,3),(73535,3,4),(73512,3,5),(73277,3,6),(73294,3,7),(73461,3,8),(73793,3,9),(73502,3,10),(73422,3,11),(0xab197,3,12),(0x3096e,3,13),(0x2aea6b,3,34),(0x35e90f,3,35),(0x503b9,3,37),(689,3,38),(643,3,40),(51046,3,43),(0x1be908,3,44),(0x1366d6,3,51),(0x5ea55,3,55),(36543,4,4),(73811,4,5),(73639,4,6),(73561,4,7),(73687,4,8),(72958,4,9),(72735,4,10),(73541,4,11),(73282,4,12),(36292,5,5),(73420,5,6),(73428,5,7),(72820,5,8),(73455,5,9),(73972,5,10),(73244,5,11),(74481,5,12),(36058,6,6),(72472,6,7),(73600,6,8),(73612,6,9),(74862,6,10),(73554,6,11),(73889,6,12),(36158,7,7),(73818,7,8),(73616,7,9),(74208,7,10),(73785,7,11),(73811,7,12),(36420,8,8),(73505,8,9),(73716,8,10),(73104,8,11),(73945,8,12),(0x4b59a,9,9),(73146,9,10),(73430,9,11),(74321,9,12),(0x5e12b,9,14),(14112,9,20),(0x2df64,9,35),(876,9,38),(0x11df10,9,51),(0x64897,9,52),(0xa2551,9,53),(0x182c1d,9,55),(35852,10,10),(73427,10,11),(72453,10,12),(36603,11,11),(73497,11,12),(0x1ee9ae,11,17),(0x4e79d,11,18),(0x221cf6,11,45),(0x2319d3,11,46),(0x1f75e,11,49),(0x38e7d8,11,50),(0x1e2549,11,52),(0x38ef26,11,55),(35438,12,12),(0xeac05,12,45),(0x7e93b,14,45),(51983,14,52),(0x46aac,16,45),(0x1f96b,17,37),(47242,17,48),(8616,18,29),(0x1c10a,18,34),(0x2b33c,20,48),(0x2b37c,24,35),(8520,24,38),(0x2e17e,24,44),(9871,24,49),(90505,29,29),(0x4177d,29,45),(29655,29,50),(71046,29,52),(30809,30,50),(33242,35,40),(0x1237c4,35,45),(0x54cf0,35,47),(0xc0940,35,48),(0x224957,35,52),(0x137ecd,35,53),(0xbc999,37,45),(0x30b48,37,52),(0x5e72c,37,55),(1582,38,49),(15103,40,46),(20446,40,55),(0x55bb0,44,53),(0x8f4ff,45,45),(0x32dd1,45,50),(0x67df8,45,52),(0xf1624,45,55),(0x11a888,46,53),(0x363f3,47,47),(0xda814,47,50),(0xd8dab,48,55),(0x1fdad,49,53),(0x97116,50,52),(0x1075a4,50,55),(0x309ec,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1630,![3,0,-1,0,-2,2,3,2,1,0,-4,0,-4]),(443,![27,5,-9,0,-16,23,26,19,12,-4,-40,1,-38]),(500,![34,-24,-40,2,-14,24,-36,-18,20,-20,21,7,4]),(1108,![8,-40,-1,3,3,-8,7,29,-20,-5,5,-17,3]),(928,![16,-3,5,1,40,-5,-29,-4,-14,-4,-37,16,4]),(548,![9,18,-9,13,-12,-10,15,7,-3,-32,-14,0,40]),(16958,![2,1,-2,0,3,-4,2,-2,0,-1,1,-3,-2])]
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
theorem conclusion : AffineWireTree.Solves t460 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N460

namespace W113Vega13.C08.N462
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t462
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t462.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x24342f4d57823de831874a,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013102]⟩,⟨2,0x2e52195b15e7173ff0788e6,0x1000210101100,[.raw 2 0x1ff775f 26 0x13602012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x7bd5f383ce33ccc6ba816a,0x11021001011,[.raw 2 0x3d7df75 13 0x137021934012b0126320b1909]⟩,⟨2,0x47bcaa3aacd7fd825102b4,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,0x25b9d52ce8b4f168dd61c4,0x1100120110100,[.raw 2 0x17df5df 13 0x1934012b0126320b1909013702]⟩,⟨2,0xa1c4fc1b2ae1adddca1ca8,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13502012f020b04]⟩,⟨2,0xef752a2ec8f59a4c11c6ba,0x1101021010011,[.raw 2 0x177ddf5 8 0x135020b04012f02]⟩,⟨2,0x3994caa37332518e1dadfa,0x110010001112,[.raw 2 0x35f7f57 25 0x12d02030464361933322e022b012a01263223281d0a0e4b13]⟩,⟨2,0x1839f03a27ec681f63c7670,0x11011001012,[.raw 2 0x3d75f77 31 0x1370237360f340f2d2d2c022b0525322314220420181d081214113c0b371b]⟩,⟨2,0xf65caf5e60aaa9be7277dc,0x1010010000112,[.raw 2 0x1df7fd7 27 0x12c0219372d36052d012b3223021e141d021804120a11280b1e17]⟩,⟨2,0x25f54ae0f697fa7573f844a,0x110010000121,[.raw 2 0x35f7fdd 8 0x12d020133020304]⟩,⟨2,0xe3b8129ed3c24dc4017a34,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013602]⟩,⟨2,0x55862ac4a0e7efc74aef06,0x1100100110102,[.raw 2 0x17df5df 31 0x37360f340f2d2d2c022b0525322314220420181d081214113c0b371b013702]⟩,⟨2,0x691b8e03f6ce4850b23d0,0x1001010110012,[.raw 2 0x1f775f7 8 0x135022204013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t462.length) := [(0x14cf1f6cdbd864889922c4,1,42),(0x60d30327477e99d68ec0da,3,40),(0xdde89a8b483d5d1a494da2,3,41),(0xf1e979e3344c4bb0266956,12,43),(0x1ceaf84e221faa689a22140,13,17),(0x24f61520aab0dbc17d3220,13,26),(0x44031faec2993b34e2d930,13,43),(0x18152a927c980c8c493d352,13,44),(0x363c53e653375e73a01f474,13,46),(0x28929fa08740caf7fbf254,14,35),(0x171d9b434838ea3295acb2,14,45),(0xc310806b6d4aaadec0d7c0,15,44),(0x816a82254ab7aa47ca2f6,15,54),(0x12b317a87b3cf780fc560c4,16,16),(0x135bb9e3be7924b66b5d7c,16,17),(0x30a64d8de7509cf982a6704,16,50),(0x124a9382136d473b13bc4c0,17,17),(0xa46f6da445ec26f130a0,17,26),(0x51661d8d731cc2de0659a8,17,32),(0x14fdd7cc825047ad23458c0,17,35),(0x40eb2bcbd7cbd3d87904dc,17,45),(0x11647a67bf50e191233d6b4,17,51),(0x25bbab3018893c0253447d8,18,29),(0x2b55789d4b5c1651d1594,18,43),(0x6f2a55cb72de14a0a36a4a,18,45),(0x237d3065878a7041233864,19,35),(0x1258cb33abc50af745d8f46,20,45),(0xfd0a2dd36d2f3f3455afb4,20,52),(0x419d4f20c3a3d84c9620f50,20,54),(0x66c30e98129f2706cb0796,22,52),(0x3a1b984904c9e050a98900,23,35),(0x362f0cb0166ba87f2088cc,24,24),(0xc0ebd64fdf2ebe2ef5dc0,24,43),(0x1f2d783de2bb50663b30100,24,45),(0x219002b7bebe37092a17b8a,24,49),(0xe6523c36b761ea8347006c,25,44),(0x3532456f718146270f9c140,25,49),(0xd6683530b82bd6cde62eae,25,51),(0x41b3ec955c3d2d376c053d4,26,35),(0xbdef9e6a7d3ba4e80efee6,26,44),(0x138ee599b65f00efee4f2ac,26,51),(0x10120734adac96d2c93a044,27,29),(0x22ef5d65b5c5678b8829498,27,51),(0x28e04f498c6af233f2833f4,28,29),(0x1f77d801e9c367c3bedd27c,29,29),(0x154d13274c02441f99d1af0,29,30),(0xe3ca7cccb85a0348595bcc,29,32),(0x659283643ee9d8d4a09778,29,43),(0x129bdc5cd11f141cc3c5c76,29,54),(0x186726080653c45623914c0,30,44),(0x187b609064a38bc0c60407a,30,46),(0x21971424d7c29b65ce05cf2,30,49),(0x2efbdaccd0738195689ab74,31,44),(0xa2a02dd2624c0d70e1770,32,32),(0x67b6ea986b5dfcf19dc8,32,38),(0x17b46af988ea067875702c8,32,50),(0x1f86b3eb442ee192c6c056,32,55),(0xb67f10d7c30322462cc3fa4,33,35),(0x8f430f5773e3d9c66bd164,34,43),(0x1762ae795d798e9914e9aac,35,40),(0xe8b29128597093bb3c1162,35,41),(0x81c65c57f2ad52883cb8d4,35,42),(0x3f51ffdca312c952afd518,37,43),(0x5559209b6e490010164aef,38,44),(0x40f693ccfc614b7e195a1d,38,49),(0x5e371d0bd7dba2e9bc93ed,38,52),(0x1cc0fe9a2b669bb899e655,38,54),(0x20f5e10548bcfb6a18f2c3,38,55),(0xdb64ccc199eea3fad92ba,40,45),(0x15937ceeb53f81cb153ca26,40,54),(0x30ba6b6ad5c15c29e4dd82,40,55),(0x17026aab430e4f8bc34b9,41,49),(0xdbb42fb20ca1909ef099c1,42,45),(0xffb8a9f8054d99ec49292c,42,51),(0xb1da00ceb826e3c9772e,43,43),(0x73b24c02880ec80faff40,43,51),(0xfae93119955595cb5bddfa,43,54),(0x663a9d92a9623ff41f7ec77,55,55)]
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
theorem conclusion : AffineWireTree.Solves t462 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N462

namespace W113Vega13.C08.N465
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t465
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t465.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x33718,0x1000210101100,[.raw 2 0x1ff775f 26 0x13602012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x18f99,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f020135020b04]⟩,⟨2,26225,0x1100100111200,[.raw 2 0x17df57f 10 0x1370203040139020604]⟩,⟨2,17048,0x1101021010011,[.raw 2 0x177ddf5 8 0x135020b04012f02]⟩,⟨2,0x2b641,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13502012f020b04]⟩,⟨2,68548,0x11011000211,[.raw 2 0x3d75ff5 10 0x1390206040137020304]⟩,⟨2,0x29f70,0x110010000211,[.raw 2 0x35f7ff5 23 0x12d0205390a33053205300a2e052c0220041804111413]⟩,⟨2,46215,0x110010000112,[.raw 2 0x35f7fd7 34 0x12d0206eb3306d23206eb2e242b01281e2102f217141502f21402fc120a1115a517]⟩,⟨2,4725,0x110010001112,[.raw 2 0x35f7f57 32 0x12d02030419391937643632331932642e032b022a01261925281d0a19019619]⟩,⟨2,77729,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013602]⟩,⟨2,96883,0x1001010201011,[.raw 2 0x1f77f75 28 0x13802193932371934192d192c012b032a032664201e1d1e1901e117]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t465.length) := [(4423,0,0),(8008,0,1),(7470,0,2),(8381,0,3),(7581,0,4),(8478,0,5),(7713,0,6),(8180,0,7),(8406,0,8),(7440,0,9),(9317,0,10),(8557,0,11),(7445,0,12),(4274,1,1),(8728,1,2),(8241,1,3),(8076,1,4),(7595,1,5),(8735,1,6),(8738,1,7),(7589,1,8),(8084,1,9),(7965,1,10),(9045,1,11),(8597,1,12),(0x10c597,1,14),(0x95c4e,1,29),(4408,2,2),(8213,2,3),(9037,2,4),(7806,2,5),(8993,2,6),(8044,2,7),(7842,2,8),(9698,2,9),(6917,2,10),(9085,2,11),(8951,2,12),(4095,3,3),(8259,3,4),(8137,3,5),(8156,3,6),(8176,3,7),(8151,3,8),(8141,3,9),(8189,3,10),(8190,3,11),(8138,3,12),(0x75265,3,13),(0xf12c9,3,14),(0x4006d,3,18),(46136,3,38),(0x86e74,3,46),(0x625f5,3,48),(0x139131,3,50),(0x9841e,3,51),(0x8f955,3,53),(0x2e6fcc,3,54),(4022,4,4),(8355,4,5),(7608,4,6),(8303,4,7),(8313,4,8),(8961,4,9),(8330,4,10),(8542,4,11),(8256,4,12),(4263,5,5),(7867,5,6),(8072,5,7),(8562,5,8),(7636,5,9),(8525,5,10),(6877,5,11),(8165,5,12),(4790,6,6),(9147,6,7),(7861,6,8),(8505,6,9),(7446,6,10),(8624,6,11),(7886,6,12),(0x2f066f,6,57),(4112,7,7),(8102,7,8),(8554,7,9),(7575,7,10),(8675,7,11),(8095,7,12),(4293,8,8),(7636,8,9),(8539,8,10),(6843,8,11),(8211,8,12),(5282,9,9),(6819,9,10),(8485,9,11),(8165,9,12),(0x2a92e8,9,35),(4563,10,10),(7616,10,11),(8068,10,12),(5247,11,11),(8510,11,12),(0x21279d,11,57),(4712,12,12),(0x27c898,12,45),(0x1925f,13,45),(0xd9190,13,46),(0x530e9,13,54),(0x2a90d,14,51),(39546,17,29),(0x9488a,17,35),(26275,17,53),(3022,24,49),(14517,29,29),(0x2d98a,29,35),(0x77a28,29,45),(0xd525a,29,50),(0x31ec3,29,51),(0x3a0ec,29,56),(0xe20d5,29,57),(0x38385,32,56),(0xfea69,34,56),(7160,35,43),(0x18845,35,45),(0x9fb08,35,48),(0x1e9ca3,35,50),(0x13238b,35,53),(0xc7752,35,56),(0x5b2d7,35,57),(338,38,43),(54002,38,44),(4174,38,51),(8098,38,52),(33000,38,54),(9491,38,55),(0x52a90,39,56),(19343,40,57),(23938,43,56),(10112,43,57),(0x18825a,44,45),(0x1d8a9,44,47),(0x3be3c,44,48),(0x168e3c,44,54),(0x9247b,44,56),(0x75e33,45,45),(0x1480fe,45,46),(0x6f2dc,45,56),(0x4b80b,46,48),(0xb2c9e,46,51),(0xf9177,46,53),(0x3d328,47,49),(0x80ae0,47,50),(0xa4464,47,56),(0x21c3a,48,50),(0x90f76,48,51),(0x5d79e,48,57),(0xba904,50,56),(0x629cd,51,53),(0xda927,52,56),(0x18ecd7,53,57),(0xd5f5b,56,56),(0x7daa5,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1021,![1,0,-8,0,-16,3,40,19,3,-3,-10,-14,-27]),(293,![25,-14,-35,0,-8,18,-23,-13,18,-40,32,-33,-12]),(560,![13,-40,10,0,32,-28,7,22,-28,-18,-3,-21,11]),(81,![24,-11,-3,0,10,-5,-17,-6,-6,36,-3,0,-40]),(1626,![27,17,-9,0,-6,-18,4,4,-19,-24,9,40,-9]),(3884,![8,4,-40,2,33,3,24,-25,4,8,-17,4,15]),(0x28d05,![0,0,0,4,0,-1,0,0,1,0,0,0,0])]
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
theorem conclusion : AffineWireTree.Solves t465 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N465

namespace W113Vega13.C08.N466
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t466
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t466.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1a673,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,32165,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013102]⟩,⟨2,0x2f09c,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13502012f020b04]⟩,⟨2,99287,0x1001010101102,[.raw 2 0x1f7775f 28 0x136012e012d02090801963901962c062b01290a213c1e781d02c50f]⟩,⟨2,10245,0x1101201010011,[.raw 2 0x177ddf5 21 0x539053805360535052d052c061d04110a11012f02]⟩,⟨2,0x2164d,0x1000210101100,[.raw 2 0x1ff775f 26 0x13602012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,25823,0x10210101100,[.raw 2 0x3df775f 21 0x12f020539053805360535052d052c061d04110a11]⟩,⟨2,46764,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f020135020b04]⟩,⟨2,34708,0x1001010111002,[.raw 2 0x1f7757f 15 0x1938012b0126190701330132012d06]⟩,⟨2,0x1b5d2,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013602]⟩,⟨2,50453,0x110010000112,[.raw 2 0x35f7fd7 34 0x12d0206eb3306d23206eb2e242b01281e2102f217141502f21402fc120a1115a517]⟩,⟨2,0x24d5d,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c020139020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t466.length) := [(8398,0,0),(17667,0,1),(18212,0,2),(18295,0,3),(17532,0,4),(18516,0,5),(18073,0,6),(17953,0,7),(18470,0,8),(18508,0,9),(18373,0,10),(18434,0,11),(17790,0,12),(9267,1,1),(17945,1,2),(18078,1,3),(17357,1,4),(18395,1,5),(17678,1,6),(17620,1,7),(18335,1,8),(18283,1,9),(18068,1,10),(18277,1,11),(17423,1,12),(0x106654,1,14),(0xf9eae,1,46),(8985,2,2),(17844,2,3),(18032,2,4),(17590,2,5),(18143,2,6),(18241,2,7),(17690,2,8),(17568,2,9),(17843,2,10),(17816,2,11),(18372,2,12),(8937,3,3),(18092,3,4),(17885,3,5),(17882,3,6),(17881,3,7),(17890,3,8),(17885,3,9),(17848,3,10),(17859,3,11),(17920,3,12),(0x2a67b,3,14),(21659,3,29),(39498,3,35),(0x1864aa,3,44),(0x125f78,3,45),(0x1f0049,3,46),(0x18493e,3,50),(0x2028e,3,52),(0x2b5502,3,54),(0x1902db,3,57),(9134,4,4),(18150,4,5),(18071,4,6),(17979,4,7),(18124,4,8),(18124,4,9),(18125,4,10),(18162,4,11),(17964,4,12),(9168,5,5),(17406,5,6),(17256,5,7),(18236,5,8),(18181,5,9),(17757,5,10),(18149,5,11),(17168,5,12),(9153,6,6),(18534,6,7),(17492,6,8),(17561,6,9),(17920,6,10),(17455,6,11),(18695,6,12),(9397,7,7),(17366,7,8),(17427,7,9),(17944,7,10),(17449,7,11),(19019,7,12),(9070,8,8),(18139,8,9),(17793,8,10),(18043,8,11),(17270,8,12),(8944,9,9),(17687,9,10),(18160,9,11),(17446,9,12),(0x340fa5,9,35),(18235,9,43),(0x8dd9a,9,47),(2476,9,51),(0x13a43b,9,53),(8887,10,10),(17849,10,11),(18031,10,12),(8931,11,11),(17288,11,12),(9605,12,12),(0x8c77c,13,46),(0x5f850,14,35),(88653,14,39),(61276,14,44),(16413,14,45),(38343,14,53),(61008,15,56),(0x1b80f,16,56),(40338,17,29),(0x7a877,17,35),(0x2c7af,17,51),(11074,20,56),(82227,22,56),(97617,24,35),(5159,24,43),(0x69b74,24,46),(42942,26,56),(82507,27,56),(73750,28,56),(0x2a3a7,29,29),(0x78226,29,46),(0x1b857,29,48),(0x4c5c9,29,50),(0x1f7ff,30,56),(0x28a32,32,56),(0x19eaff,34,56),(8866,35,38),(0x41387,35,45),(0x182a6c,35,46),(0x5f5c1,35,48),(0x19d74e,35,50),(87880,35,53),(0x8ddd2,35,54),(0xa591f,37,45),(434,38,43),(5388,38,44),(43919,38,45),(47314,38,49),(80502,38,54),(0x5ab8b,39,56),(4409,40,45),(3659,41,56),(4083,43,57),(0x3bbc5,44,44),(0x168601,44,45),(0x870be,44,47),(0x8ae61,45,46),(0x51d63,45,50),(0x28315,45,56),(0x16ac12,45,57),(0x17057d,46,53),(0x115295,46,57),(0x23149,48,48),(0x20ff2,48,50),(48689,48,51),(0x51448,49,57),(55692,50,57),(0xd1c98,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(94283,![1,0,-2,0,-2,1,4,1,1,-2,1,-3,-3]),(47044,![2,-4,-1,0,0,0,-4,-1,1,-3,3,-2,1]),(513,![12,17,-13,0,3,23,-25,-33,18,15,-4,15,-40]),(362,![16,9,-31,0,-2,-2,11,-5,9,-40,-27,37,20])]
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
theorem conclusion : AffineWireTree.Solves t466 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N466

namespace W113Vega13.C08.N468
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t468
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t468.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2626e,0x1101021010011,[.raw 2 0x177ddf5 8 0x135020b04012f02]⟩,⟨2,49800,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13502012f020b04]⟩,⟨2,0x2e8b9,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,0x1f82b,0x1000210101100,[.raw 2 0x1ff775f 26 0x13602012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,59672,0x10210101100,[.raw 2 0x3df775f 31 0x12f0219390a370f360a351434052c021f141d021808120211040e020d371b]⟩,⟨2,38952,0x1101001211001,[.raw 2 0x177dd7d 12 0x12e020b040133012f012d06]⟩,⟨2,9838,0x110101021100,[.raw 2 0x35ddf5f 12 0x1390138012f060135022204]⟩,⟨2,1739,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,0x27b4e,0x110010000112,[.raw 2 0x35f7fd7 34 0x12d0206eb3306d23206eb2e242b01281e2102f217141502f21402fc120a1115a517]⟩,⟨2,0x1c5ca,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215013602]⟩,⟨2,51814,0x1001010100211,[.raw 2 0x1f777f5 16 0x134012e012d02090801390138012f06]⟩,⟨2,33391,0x1001010120011,[.raw 2 0x1f777f5 12 0x13502220401390138012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t468.length) := [(986,0,0),(2309,0,1),(1818,0,2),(1316,0,3),(1792,0,4),(1901,0,5),(2379,0,6),(2125,0,7),(1864,0,8),(1981,0,9),(1654,0,10),(1807,0,11),(1977,0,12),(483,1,1),(2085,1,2),(1485,1,3),(2803,1,4),(2045,1,5),(2094,1,6),(1352,1,7),(2024,1,8),(286,1,9),(893,1,10),(2716,1,11),(1408,1,12),(892,2,2),(2688,2,3),(1508,2,4),(1820,2,5),(1361,2,6),(1893,2,7),(1845,2,8),(2532,2,9),(2732,2,10),(1609,2,11),(2021,2,12),(231,3,3),(3112,3,4),(1530,3,5),(1671,3,6),(2419,3,7),(1497,3,8),(2724,3,9),(1018,3,10),(1737,3,11),(2121,3,12),(0x47a32,3,29),(0x75b01,3,44),(0x226633,3,45),(0x3a8451,3,46),(0x31cb49,3,54),(399,4,4),(1725,4,5),(1321,4,6),(2175,4,7),(1740,4,8),(3435,4,9),(3522,4,10),(1187,4,11),(2285,4,12),(1062,5,5),(2502,5,6),(1911,5,7),(2123,5,8),(1385,5,9),(1450,5,10),(2027,5,11),(1843,5,12),(1550,6,6),(1626,6,7),(2509,6,8),(274,6,9),(1151,6,10),(2452,6,11),(1578,6,12),(0x1b4cba,6,45),(742,7,7),(1946,7,8),(1281,7,9),(1947,7,10),(2246,7,11),(1652,7,12),(1060,8,8),(1409,8,9),(1435,8,10),(2030,8,11),(1854,8,12),(943,9,9),(2191,9,10),(2398,9,11),(1609,9,12),(75835,9,29),(92013,9,43),(0x45d3e7,9,51),(55656,9,53),(545,10,10),(2089,10,11),(1865,10,12),(18111,10,45),(737,11,11),(2120,11,12),(888,12,12),(0x57c67,12,57),(1754,13,43),(0x7cf5c,13,46),(77726,13,49),(0x54916,13,54),(0x78c88,14,35),(12407,14,45),(0x773d3,16,35),(76162,16,45),(0x6948a,16,54),(0xe302c,17,35),(0x290d8,20,45),(19949,20,46),(0x3ed33,21,45),(17097,24,44),(0x52604,24,46),(27882,29,29),(0x147700,29,35),(0x60ab1,29,39),(0x29535,29,48),(0xbf634,29,50),(0xb8c92,29,56),(0x20572,30,35),(0x2be9f,31,45),(0x8505f,31,57),(0x2f423,32,57),(0x220d0,33,57),(69297,34,43),(0xb1500,35,35),(0xe3b11,35,37),(0x1ed42b,35,50),(0x11b2e9,35,54),(74513,35,56),(0x32c97,36,57),(0x2602c,37,39),(48795,37,43),(0xb9170,37,47),(56114,37,56),(24200,38,44),(3303,38,45),(0x4c181,39,46),(55107,39,54),(20229,40,51),(2625,40,56),(15771,40,57),(36556,41,57),(0xfdaae,44,45),(0x95223,44,54),(61749,44,57),(0x31a54,45,50),(0x39cb2,46,47),(0x13df8e,46,53),(0x2dd0f8,47,54),(0x3d155,48,50),(86334,50,53),(48788,50,57),(0x2b1ff9,54,56),(0x15cd5d,55,57),(4827,56,56),(41203,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(42424,![1,1,-1,0,-2,1,4,3,1,-1,-3,0,-3]),(58434,![0,1,-1,1,-2,1,2,-1,1,-4,1,0,2]),(654,![10,-35,9,-9,34,0,-8,-15,0,-40,-29,26,-13]),(21506,![4,0,-3,4,0,1,-3,-1,1,0,1,-1,-3]),(754,![10,12,-14,-15,-18,16,38,-3,16,-40,-23,10,-6]),(767,![11,1,-14,40,-21,5,-8,-13,6,-13,26,5,-5]),(1951,![1,40,-13,-9,-36,2,-4,21,3,27,3,-14,11]),(65771,![4,-1,-3,-2,2,1,-3,-1,2,0,-2,-3,-1])]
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
theorem conclusion : AffineWireTree.Solves t468 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N468

namespace W113Vega13.C08.N474
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t474
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t474.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2d336,0x110010000112,[.raw 2 0x35f7fd7 34 0x12d0206eb3306d23206eb2e242b01281e2102f217141502f21402fc120a1115a517]⟩,⟨2,0x2005b,0x110010001112,[.raw 2 0x35f7f57 28 0x12d020304193a19394b3632334b2e032b032a1e1d0a170a11019615]⟩,⟨2,4760,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,0x22d70,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,0x20011,0x1101021010011,[.raw 2 0x177ddf5 8 0x135020b04012f02]⟩,⟨2,5110,0x2000110101100,[.raw 2 0x3fd775f 15 0x13602013c013a0133012d020c020b]⟩,⟨2,0x25c16,0x1000210101100,[.raw 2 0x1ff775f 23 0x1360201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x1a52a,0x1121001010011,[.raw 2 0x177ddf5 15 0x13c013a0133012d020c020b012f02]⟩,⟨2,51934,0x1101201011011,[.raw 2 0x177dd75 10 0x13d0135013206013902]⟩,⟨2,12386,0x110101021100,[.raw 2 0x35ddf5f 34 0x1380203044b3e01963d19394b367d2d192c062b0128141d6e190a1401fa0902ac19]⟩,⟨2,61330,0x1001010120011,[.raw 2 0x1f777f5 34 0x4b3e01963d19394b367d2d192c062b0128141d6e190a1401fa0902ac190138020304]⟩,⟨2,10164,0x1001010100211,[.raw 2 0x1f777f5 14 0x134012e012d0209080138020304]⟩,⟨2,1756,0x111021010011,[.raw 2 0x357ddf5 12 0x13c01390135020b08013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t474.length) := [(1640,0,0),(4975,0,1),(4205,0,2),(3793,0,3),(2971,0,4),(4489,0,5),(5367,0,6),(4125,0,7),(3859,0,8),(3691,0,9),(3924,0,10),(3612,0,11),(3187,0,12),(1477,1,1),(3162,1,2),(4008,1,3),(4346,1,4),(3432,1,5),(3154,1,6),(3746,1,7),(4294,1,8),(3530,1,9),(4121,1,10),(0x321fbb,1,11),(3726,1,12),(0x1acf95,1,45),(0x21801,1,61),(1837,2,2),(3640,2,3),(4674,2,4),(3208,2,5),(2764,2,6),(3184,2,7),(4116,2,8),(3580,2,9),(4331,2,10),(4093,2,11),(4544,2,12),(2112,3,3),(3184,3,4),(4160,3,5),(4746,3,6),(3874,3,7),(4544,3,8),(3078,3,9),(4283,3,10),(3735,3,11),(3360,3,12),(2169,4,4),(3140,4,5),(3664,4,6),(3776,4,7),(3432,4,8),(4764,4,9),(4023,4,10),(3985,4,11),(4700,4,12),(2007,5,5),(5168,5,6),(4212,5,7),(4516,5,8),(2759,5,9),(4297,5,10),(3078,5,11),(3052,5,12),(1471,6,6),(3004,6,7),(4482,6,8),(2344,6,9),(3641,6,10),(4409,6,11),(3072,6,12),(0x2bb3a0,6,45),(1761,7,7),(4416,7,8),(3738,7,9),(4499,7,10),(3787,7,11),(3830,7,12),(1858,8,8),(3945,8,9),(3121,8,10),(4152,8,11),(3414,8,12),(2537,9,9),(4709,9,10),(3591,9,11),(5028,9,12),(48303,9,35),(37346,9,43),(0x20ecad,9,51),(0xe7895,9,53),(0x2a4195,9,62),(1388,10,10),(4342,10,11),(3987,10,12),(1913,11,11),(4237,11,12),(0x6d291,11,35),(0x24fa9,11,43),(0x26f322,11,51),(0x1237f6,11,60),(2461,12,12),(0xb9309,13,54),(8949,13,60),(0x39db2,14,35),(0x6fe69,14,45),(0x47dae,14,60),(0x43bcb,16,45),(0x4d3dd,16,60),(0x4894b,17,60),(0x687f9,20,45),(0x206f1,28,60),(1462,29,43),(0x8ee13,29,46),(91233,29,60),(46275,30,60),(11459,35,38),(16211,35,40),(0x4b365,35,50),(0xd0f91,35,53),(0xe2400,35,58),(65785,35,60),(2359,37,43),(0x1294b5,37,51),(64509,37,60),(8869,38,60),(1184,40,43),(17699,40,46),(25641,40,54),(25982,43,58),(91069,44,45),(0x1b1fa7,44,53),(0x1640c7,44,61),(27493,45,46),(0xd8561,45,50),(0x4d538,45,51),(0x59041,45,54),(0x12fa2c,45,62),(0xf1b07,46,48),(0x2d6f08,46,53),(0xc78e4,46,57),(0x220938,46,61),(0x1db3c0,46,62),(0x34935,47,62),(0x59f29,48,54),(0x58b70,49,53),(0x901a2,49,61),(0x5e18a,49,62),(8584,50,61),(0xa8765,50,62),(0x200a1,51,53),(0x8d283,54,61),(0x21ae4a,54,62),(45941,56,62),(0x1441d4,58,60),(0x3b752,60,61),(0x99b80,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(618,![21,13,-40,0,-20,17,-9,20,15,9,15,-37,-21]),(32925,![2,-2,0,0,-3,4,2,-3,0,-3,0,2,-2]),(681,![19,-40,-2,0,14,-24,-6,-3,8,-12,8,-11,-8]),(129,![12,-8,-19,0,6,12,-40,-25,13,-10,13,9,0]),(579,![26,-6,-14,20,-20,29,27,0,6,-40,-13,-2,-30]),(1071,![3,8,-18,-11,-10,-1,0,10,14,13,25,-40,-17]),(915,![6,20,-3,4,-4,-7,12,37,-7,22,-11,-40,-12]),(177,![40,-21,-31,8,0,-7,-13,2,11,-24,2,-18,-1]),(979,![8,-19,-3,-40,29,-4,-14,-2,-38,20,2,-11,22]),(390,![18,-2,8,20,5,23,-14,6,-20,4,-40,19,-8])]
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
theorem conclusion : AffineWireTree.Solves t474 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N474

namespace W113Vega13.C08.N475
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t475
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t475.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,31500,0x1010010000112,[.raw 2 0x1df7fd7 12 0x12c02013e012f012e020b08]⟩,⟨2,0x26167,0x1010010001112,[.raw 2 0x1df7f57 14 0x12c020304013e0139012e020b08]⟩,⟨2,56591,0x1010010000211,[.raw 2 0x1df7ff5 16 0x12c02013e013801360223020902030c]⟩,⟨2,75082,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,95523,0x110010000112,[.raw 2 0x35f7fd7 34 0x12d0206eb3306d23206eb2e242b01281e2102f217141502f21402fc120a1115a517]⟩,⟨2,0x1bc4f,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13502012f020b04]⟩,⟨2,33861,0x100101110200,[.raw 2 0x37dd5ff 16 0x13e01380136022308012c0209020306]⟩,⟨2,33327,0x1101001210001,[.raw 2 0x177ddfd 12 0x13e013a0136022308012702]⟩,⟨2,65194,0x2000110101100,[.raw 2 0x3fd775f 15 0x13602013c013a0133012d020c020b]⟩,⟨2,18011,0x1000210101100,[.raw 2 0x1ff775f 23 0x1360201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x21842,0x1000110201100,[.raw 2 0x1fd7f5f 19 0x13602193c012a012978230a20181d0a1a550f]⟩,⟨2,4164,0x1000110120100,[.raw 2 0x1fd77df 11 0x1934012b01261907013c02]⟩,⟨2,14363,0x1101201010011,[.raw 2 0x177ddf5 8 0x13e020c04012f02]⟩,⟨2,66275,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913013602]⟩,⟨2,8288,0x2111001010001,[.raw 2 0x357ddfd 8 0x13a020134020304]⟩,⟨2,3641,0x111021010011,[.raw 2 0x357ddf5 28 0x4b3e193d7d3c64397d351930642d0228032664230a0d01c817013602]⟩,⟨2,12982,0x1001010110012,[.raw 2 0x1f775f7 8 0x135022204013202]⟩,⟨2,74167,0x110101020100,[.raw 2 0x35ddfdf 14 0x13802013d0135012f012e012d0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t475.length) := [(5204,0,0),(10024,0,1),(8933,0,2),(9687,0,3),(9212,0,4),(10095,0,5),(9934,0,6),(9748,0,7),(10082,0,8),(9276,0,9),(9994,0,10),(9400,0,11),(9610,0,12),(5520,1,1),(9225,1,2),(9791,1,3),(8834,1,4),(10489,1,5),(8806,1,6),(8998,1,7),(10468,1,8),(10482,1,9),(9344,1,10),(10460,1,11),(10272,1,12),(5507,2,2),(9784,2,3),(10705,2,4),(9118,2,5),(9695,2,6),(9905,2,7),(9133,2,8),(10347,2,9),(9539,2,10),(10189,2,11),(9961,2,12),(4890,3,3),(9731,3,4),(9792,3,5),(9783,3,6),(9781,3,7),(9787,3,8),(9749,3,9),(9783,3,10),(9783,3,11),(9755,3,12),(0x659f8,3,15),(3964,3,40),(0x35c56,3,45),(0x30158,3,47),(0x54ddd,3,61),(5348,4,4),(9024,4,5),(10258,4,6),(10208,4,7),(9063,4,8),(9704,4,9),(9970,4,10),(9638,4,11),(9644,4,12),(5166,5,5),(9411,5,6),(9457,5,7),(10284,5,8),(9805,5,9),(9694,5,10),(9878,5,11),(9880,5,12),(5342,6,6),(10436,6,7),(9446,6,8),(8806,6,9),(10158,6,10),(8846,6,11),(9232,6,12),(5129,7,7),(9454,7,8),(9232,7,9),(10056,7,10),(9244,7,11),(9432,7,12),(5131,8,8),(9812,8,9),(9695,8,10),(9897,8,11),(9847,8,12),(5399,9,9),(9336,9,10),(10678,9,11),(10306,9,12),(0x42871,9,53),(0x2db6c2,9,59),(4977,10,10),(9322,10,11),(9482,10,12),(5286,11,11),(10254,11,12),(5033,12,12),(0x28bd9,13,35),(0x96c4b,13,62),(3486,14,43),(0x2546c,14,45),(0x41a09,14,60),(0x54e8a,16,45),(0x37f09,17,59),(0x1e6da,20,60),(0x284ce,22,60),(50819,24,53),(0x40995,24,54),(0x20841,24,60),(0x67bed,25,35),(0x2fcf9,25,54),(0x14789c,29,35),(0x64258,29,46),(0xa9c5d,29,47),(0x4378a,29,54),(0x5b1e3,29,57),(0x148c9a,29,62),(0x1a0cd,31,35),(0x113901,34,54),(0x10b2b3,35,36),(0x1e50b,35,40),(48439,35,44),(0xf6a40,35,45),(0x76efd,35,53),(0x1bae2d,35,59),(0x1e919,36,46),(74246,37,62),(15680,38,60),(6734,40,46),(1210,40,54),(7817,40,62),(112,43,53),(5587,43,54),(32400,43,58),(0x161c64,44,45),(0xa12b3,44,48),(0xb73f6,45,46),(0x32952,45,48),(0x40feb,45,50),(0x94ea1,45,51),(0x3a471,45,52),(0x376ae,45,59),(0x5d8d1,45,61),(0x338fa,46,48),(0x17ee87,46,53),(0x14bc01,46,61),(0x42eba,47,47),(0xb3988,49,59),(16658,49,61),(0x86dd2,50,60),(0x2798b,52,59),(0x523cd,53,53),(0x243e0,53,57),(0x22d45,54,61),(0x1a97f,56,56),(0x3dff0,56,61),(79039,58,62),(0xb2f93,59,62),(0xccb73,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(772,![28,6,-40,0,-23,17,13,3,16,-27,10,-22,-11]),(40552,![1,0,0,0,1,0,1,-1,-1,-4,-2,3,2]),(98463,![2,-3,-2,0,2,0,-4,0,0,1,-1,0,0]),(371,![3,40,-11,0,-27,20,-33,-24,19,25,-13,25,16])]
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
theorem conclusion : AffineWireTree.Solves t475 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N475

namespace W113Vega13.C08.N476
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t476
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t476.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xb35e9b2,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f020133012e012d020b08]⟩,⟨2,0x18a956a,0x1000210101100,[.raw 2 0x1ff775f 23 0x1360201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x1c6901e,0x2000110101100,[.raw 2 0x3fd775f 8 0x13602013a020104]⟩,⟨2,0x1ab6f8b,0x1100100110200,[.raw 2 0x17df5ff 14 0x13702013d013c0136020902010a]⟩,⟨2,0x1ac8ab3,0x1100100111200,[.raw 2 0x17df57f 14 0x13c0137013606013d0209020106]⟩,⟨2,0x5593043,0x1020010100110,[.raw 2 0x1ff77d7 21 0x13b02053d0f3c053a1436061d021c02180a0b0f11]⟩,⟨2,0xfe3d27,0x1020010101110,[.raw 2 0x1ff7757 23 0x13c013b013606053d053a0536061d021c02180a0b0f0f]⟩,⟨2,0x1953b49,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,0x1cab9da,0x11011020011,[.raw 2 0x3d75ff5 14 0x13c0139013506013c0137013606]⟩,⟨2,0x128c9a5,0x1101021010011,[.raw 2 0x177ddf5 8 0x135020b04012f02]⟩,⟨2,0x24eca02,0x1121001010011,[.raw 2 0x177ddf5 8 0x13a020104012f02]⟩,⟨2,0x5fd9eb,0x111001021011,[.raw 2 0x357df75 11 0x13c021934012b01261907]⟩,⟨2,0x35f6c03,0x1001010120011,[.raw 2 0x1f777f5 12 0x135022204013c0138013606]⟩,⟨2,0x3f4e635,0x111201010001,[.raw 2 0x357ddfd 21 0x53d053a0536061d021c02180a0b0f0f0136020104]⟩,⟨2,0x9ea266,0x2111001010001,[.raw 2 0x357ddfd 8 0x13a020136020104]⟩,⟨2,0x102ced0,0x111001210011,[.raw 2 0x357ddf5 19 0x193c012a012978230a20181d0a1a550f013602]⟩,⟨2,0x4ce604f,0x2111001010011,[.raw 2 0x357ddf5 8 0x13a020104013602]⟩,⟨2,0x4f1c4cd,0x110010000211,[.raw 2 0x35f7ff5 19 0x12d02053d0533052e02210218021404110f0f]⟩,⟨2,0x97707de,0x110010000112,[.raw 2 0x35f7fd7 32 0x12d0206eb3306d23206eb2e242b01261e2102f217141502f21403861215a515]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t476.length) := [(0x11cd02,0,0),(0x239ca9,0,1),(0x239a4d,0,2),(0x239a9b,0,3),(0x239bbf,0,4),(0x239bbd,0,5),(0x239961,0,6),(0x239aa4,0,7),(0x23985b,0,8),(0x239a26,0,9),(0x2398ba,0,10),(0x239c7e,0,11),(0x239e5b,0,12),(0x11cd03,1,1),(0x239a98,1,2),(0x239a6e,1,3),(0x239a7c,1,4),(0x239bbe,1,5),(0x239b1a,1,6),(0x239b6f,1,7),(0x2399ec,1,8),(0x239b07,1,9),(0x2396f7,1,10),(0x239b75,1,11),(0x2398bc,1,12),(0x11ce23,2,2),(0x239a74,2,3),(0x23997a,2,4),(0x239b6e,2,5),(0x239c48,2,6),(0x239b33,2,7),(0x239bbe,2,8),(0x239c4d,2,9),(0x239847,2,10),(0x239b0f,2,11),(0x23962c,2,12),(0x11cd41,3,3),(0x239a9e,3,4),(0x239a86,3,5),(0x239a76,3,6),(0x239a75,3,7),(0x239a74,3,8),(0x239a81,3,9),(0x239aa7,3,10),(0x239a91,3,11),(0x239a8c,3,12),(0x4cf85eac,3,37),(0x4c9ce6d,3,38),(0x273a4e3,3,40),(0xb3881e7,3,56),(0x11cdd9,4,4),(0x2399a2,4,5),(0x2398de,4,6),(0x239b73,4,7),(0x23991a,4,8),(0x239abf,4,9),(0x239a81,4,10),(0x2398ef,4,11),(0x239c94,4,12),(0x11cf6c,5,5),(0x239cf8,5,6),(0x239981,5,7),(0x239ad8,5,8),(0x2398f7,5,9),(0x23944d,5,10),(0x23a039,5,11),(0x23977a,5,12),(0x11ce78,6,6),(0x2399ad,6,7),(0x239cf8,6,8),(0x239a31,6,9),(0x23981b,6,10),(0x239d5f,6,11),(0x2395e8,6,12),(0x11ce43,7,7),(0x239851,7,8),(0x239dc0,7,9),(0x2399b0,7,10),(0x23990a,7,11),(0x239bd9,7,12),(0x11ceb2,8,8),(0x2398b9,8,9),(0x239c89,8,10),(0x239ca5,8,11),(0x239822,8,12),(0x11cf7f,9,9),(0x239976,9,10),(0x2397da,9,11),(0x239a3f,9,12),(0x7ccdba90,9,35),(0x7c3214a7,9,51),(0x11d32e,10,10),(0x239304,10,11),(0x239e03,10,12),(0x11d05e,11,11),(0x2394f5,11,12),(0x728acfe,11,43),(0x14bc01bf4,11,51),(0x468b02,11,59),(0x9d63f1ae,11,61),(0x11cfde,12,12),(0x5c86273,13,60),(0x13e87e57,13,61),(0xa1fdc,14,43),(0x1dff6abc,14,45),(0x94a4fb1,14,60),(0x62bda18,15,60),(0x1a1fe1e6,16,45),(0x736fc07,17,59),(0x917e804,20,45),(0x77cb614,20,54),(0x4de22c8,21,45),(0x8124c9,21,54),(0x4d41138,24,61),(0x482c1c5,25,61),(0x3565f9a,27,60),(0xa82aee1,28,54),(0xf7f57bb,29,61),(0x1db6e68,30,61),(0x1fcda11f,31,60),(0x607629d,32,54),(0x62f5c2b,33,45),(0xfce6e85,34,61),(0x3133592a,35,35),(0x13cec37,35,40),(0x11d6437,35,43),(0xdf78561,35,46),(0x87da77,35,53),(0x2d6c2ed7,35,58),(0x3bfd9021,35,59),(0x517905b,37,51),(0x27d093a2,37,52),(0x35364433,37,60),(0x186728b2,37,61),(0x847fd84,44,45),(0x2e8099b,44,48),(0x1f36caff,45,46),(0x63bebc03,45,48),(0x4ecbb48,45,51),(0x17819587,45,60),(0x5dbec728,46,48),(0x411d74df,46,53),(0xe265512,47,61),(0x1dc1053a,48,49),(0x2011f8ed,48,52),(0x1d429d7c,49,53),(0xd162eae,50,60),(0x1ec7c961,51,53),(0xca86243,52,53),(0x2f1e25d4,53,59),(0x82baf021,54,59),(0x3623e537,57,61),(0x4a760cd,58,59),(0xc21e46,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1f0b3,![8,-3,-15,0,8,0,2,-15,1,-40,5,13,22]),(0x68e16,![35,1,-40,0,-13,20,-20,0,19,-7,6,-33,-30]),(0x1c4bf,![1,-16,-7,0,13,-37,-20,11,-13,11,37,-40,32]),(0x268bc9,![29,3,-8,0,15,6,-14,17,-30,9,-40,2,19]),(0xac53057,![2,0,-1,0,0,-1,-1,2,-1,2,0,-4,0]),(0x7c45d,![15,4,-13,0,-4,-8,-7,21,-11,20,4,-40,3]),(0x6aeb7,![17,-3,-40,0,-2,8,-23,-20,8,-35,33,-9,23]),(0x1c7b98,![7,-40,10,0,19,0,-21,-17,0,-5,-9,33,-8]),(0x2b17f,![40,-25,-12,0,8,-19,-8,25,-19,12,-17,-34,2])]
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
theorem conclusion : AffineWireTree.Solves t476 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N476

namespace W113Vega13.C08.N479
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t479
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t479.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x6a1a561,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,0x3e6bb2,0x1121001010011,[.raw 2 0x177ddf5 8 0x13a020104012f02]⟩,⟨2,0x1350c08,0x1121001011011,[.raw 2 0x177dd75 10 0x13a0203020106013902]⟩,⟨2,0xac35d0b,0x1010010000211,[.raw 2 0x1df7ff5 8 0x12c02013e020604]⟩,⟨2,0x8ee0c54,0x2000110101100,[.raw 2 0x3fd775f 8 0x13602013a020104]⟩,⟨2,0xb6bf53,0x1000210100100,[.raw 2 0x1ff77df 23 0x13c0205300221081d021c021a02140212020d1e031913]⟩,⟨2,0x3c9a098,0x1000210101100,[.raw 2 0x1ff775f 23 0x1360201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x21dfd5b,0x1101001210011,[.raw 2 0x177ddf5 12 0x133012e012d020b08012f02]⟩,⟨2,0xa9cc8d,0x1101001211001,[.raw 2 0x177dd7d 15 0x12e020b0401390133012d01270209]⟩,⟨2,0x329d79d,0x110101001102,[.raw 2 0x35ddf5f 8 0x132020135022204]⟩,⟨2,0x4fd87d6,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13502012f020b04]⟩,⟨2,0x1e74efc,0x1001021011011,[.raw 2 0x1f7dd75 10 0x1350203040139020b04]⟩,⟨2,0x5d8f63f,0x110010000112,[.raw 2 0x35f7fd7 34 0x12d0206eb3306d23206eb2e242b01281e2102f217141502f21402fc120a1115a517]⟩,⟨2,0x1749f7c,0x110010001112,[.raw 2 0x35f7f57 31 0x12d020304733c7d333232323101a52e062b062a022801262e1d141702d417]⟩,⟨2,0x35e70c1,0x2111001010001,[.raw 2 0x357ddfd 8 0x13a020134020304]⟩,⟨2,0x20f1609,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913013602]⟩,⟨2,0x1c24ebf,0x1001010121011,[.raw 2 0x1f77775 10 0x1350222020306013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t479.length) := [(0x28de9,0,0),(0x5167f,0,1),(0x50e60,0,2),(0x51331,0,3),(0x511a2,0,4),(0x51249,0,5),(0x50d19,0,6),(0x5130e,0,7),(0x51261,0,8),(0x50f2b,0,9),(0x510d2,0,10),(0x5131f,0,11),(0x515d7,0,12),(0x28d09,1,1),(0x5111d,1,2),(0x51336,1,3),(0x50f87,1,4),(0x51004,1,5),(0x51496,1,6),(0x516c3,1,7),(0x50ffe,1,8),(0x51156,1,9),(0x51153,1,10),(0x511bc,1,11),(0x516f2,1,12),(0x1ad51928,1,37),(0x28b8b,2,2),(0x512eb,2,3),(0x512d8,2,4),(0x51165,2,5),(0x5166f,2,6),(0x51386,2,7),(0x51157,2,8),(0x5140f,2,9),(0x5141e,2,10),(0x51467,2,11),(0x51203,2,12),(0x2894e,3,3),(0x512ef,3,4),(0x512b9,3,5),(0x512c0,3,6),(0x512bb,3,7),(0x512af,3,8),(0x512c8,3,9),(0x5129f,3,10),(0x5129c,3,11),(0x512b2,3,12),(0x254e5070,3,15),(0xefa1f90,3,22),(0x10f4839,3,40),(0x589aa96c,3,45),(0x6cfb5274,3,50),(0x109bfaa0,3,54),(0x4f577c0a,3,55),(0x2895b,4,4),(0x5136a,4,5),(0x515b3,4,6),(0x5131a,4,7),(0x51382,4,8),(0x513fb,4,9),(0x514b0,4,10),(0x51257,4,11),(0x510bf,4,12),(0x28b41,5,5),(0x50fc6,5,6),(0x50ed7,5,7),(0x5167e,5,8),(0x511ab,5,9),(0x511ef,5,10),(0x51316,5,11),(0x5122a,5,12),(0x28ace,6,6),(0x51553,6,7),(0x50fc4,6,8),(0x517b4,6,9),(0x512e3,6,10),(0x51388,6,11),(0x51396,6,12),(0x28c12,7,7),(0x50ec1,7,8),(0x5145b,7,9),(0x513e0,7,10),(0x510eb,7,11),(0x5133d,7,12),(0x28b37,8,8),(0x511b9,8,9),(0x511e3,8,10),(0x5130e,8,11),(0x51224,8,12),(0x2894a,9,9),(0x51523,9,10),(0x51216,9,11),(0x510be,9,12),(0xaa3143c1,9,35),(0x368315b,9,43),(0x31eed230,9,51),(0x54dd383a,9,59),(0x289a1,10,10),(0x511e7,10,11),(0x51209,10,12),(0x289fd,11,11),(0x512c8,11,12),(0x129f4dd,11,43),(0x79987574,11,51),(0x289f8,12,12),(0x2d6c4830,13,46),(0x1b5e392,13,51),(0x2f4d2cb,13,62),(0x1627737,14,35),(0xb1e9ba1,14,45),(0xdee8095,25,59),(0x1c6a4710,29,35),(0x2a9b662b,29,45),(0xfb78dbd,29,46),(0x14b7e724,29,50),(0x1bedd96a,29,51),(0x7743919,29,56),(0x3059e26,29,57),(0x148db37f,29,59),(0x34be31,34,43),(0x60123202,34,46),(0x2191105d,34,54),(0x1b5350ac,35,35),(0x7e15e67,35,37),(0x889fcfd4,35,45),(0x17fd0e67,35,47),(0x55ad9b4a,35,48),(0x780a93f1,35,58),(0x1e36b56a,35,59),(0x459a797c,37,45),(0x745c7,40,43),(67206,43,53),(0x10e58be,43,54),(0xae4557,43,58),(0xb321f4c1,44,45),(0x11d12b33,44,53),(0x21962b06,45,45),(0xdf9c007,45,46),(0x252cd83,45,58),(0x6b03a7fa,45,61),(0x4c6c917a,46,53),(0x4c19c610,46,59),(0x4809788e,46,61),(0x111263cc,51,53),(0xd287b48,53,53),(0x4ef9846,54,54),(0x4dcba3c,54,55),(0x78a8a3e3,54,59),(0xef0923b,54,61),(0xb4c2437,58,62),(0x9ff56f3,59,60),(0x222806ac,59,62),(0x6ff30ef,60,61),(0x4ee5784,60,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6259ab,![2,0,-2,0,-4,1,3,1,1,0,2,-3,-2]),(0x81e9c,![22,0,-15,0,-40,14,32,10,14,1,18,-34,-24]),(0x3a827,![5,1,-13,0,13,5,-40,16,5,26,-1,-19,-21]),(0x581a4,![40,19,-19,0,-14,11,-28,-20,11,-30,-16,8,15]),(0x16787d,![16,-40,0,0,3,-7,-2,7,-7,-9,-7,-9,6]),(0x5e9b8,![29,35,7,0,-5,-39,5,40,-39,5,-3,-7,16]),(0xa9261,![34,-3,-39,0,-13,13,-21,17,13,-3,9,-40,-10]),(0xd2b7d6,![2,1,-2,0,1,0,-1,0,0,-2,-4,3,3]),(80827,![22,7,-18,0,5,-2,-14,3,-2,-18,-40,25,31]),(0xd52d8,![0,4,11,0,5,-9,-23,14,-9,40,-11,-7,7]),(0xd4a3d,![9,-40,12,0,8,0,-20,-9,0,-6,-1,5,-8])]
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
theorem conclusion : AffineWireTree.Solves t479 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N479

namespace W113Vega13.C08.N480
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t480
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t480.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,55148,0x2011011000011,[.raw 2 0x3d75ff5 10 0x13e0209040137020304]⟩,⟨2,41641,0x2110011000011,[.raw 2 0x35f5ff5 8 0x13e020b04013102]⟩,⟨2,88512,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,44119,0x1121001010011,[.raw 2 0x177ddf5 8 0x13a020104012f02]⟩,⟨2,0x19e97,0x1001010100102,[.raw 2 0x1f777df 35 0x13c012e012d0209084b3e4b3d062b012814211420141f0a1e5a1d1e1003c20302c517]⟩,⟨2,197,0x1001010101102,[.raw 2 0x1f7775f 37 0x136012e012d02090801c83e01af3d4b381937122b032a2820281f281e01e61d461005ee17]⟩,⟨2,54938,0x1101021010011,[.raw 2 0x177ddf5 8 0x135020b04012f02]⟩,⟨2,12095,0x1101021011011,[.raw 2 0x177dd75 10 0x135020b020306013902]⟩,⟨2,32395,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13502012f020b04]⟩,⟨2,18478,0x10110200110,[.raw 2 0x3dd7fd7 15 0x1390133012d01270209012e020b04]⟩,⟨2,77754,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f020133012e012d020b08]⟩,⟨2,0x22197,0x1000210101100,[.raw 2 0x1ff775f 23 0x1360201290a21201d051c051b051a05140511050d6913]⟩,⟨2,4835,0x1101001211001,[.raw 2 0x177dd7d 15 0x12e020b0401390133012d01270209]⟩,⟨2,3250,0x1001001211001,[.raw 2 0x1f7dd7d 23 0x12e020a390a330f2d0a22041e021d02180210140b1913]⟩,⟨2,0x1ef2b,0x110201010011,[.raw 2 0x35fddf5 33 0x1c83e01af3d4b381937122b032a2820281f281e01e61d461005ee170136020904]⟩,⟨2,85263,0x120010000111,[.raw 2 0x37f7fd5 12 0x12d02013a0133012f020308]⟩,⟨2,0x19b58,0x110010000112,[.raw 2 0x35f7fd7 34 0x12d0206eb3306d23206eb2e242b01281e2102f217141502f21402fc120a1115a517]⟩,⟨2,3503,0x110010001121,[.raw 2 0x35f7f5d 8 0x12d020304013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t480.length) := [(2905,0,0),(5884,0,1),(6954,0,2),(6449,0,3),(5662,0,4),(6801,0,5),(5990,0,6),(7006,0,7),(6816,0,8),(5803,0,9),(6309,0,10),(5937,0,11),(6906,0,12),(2991,1,1),(6920,1,2),(6394,1,3),(5758,1,4),(6729,1,5),(6052,1,6),(6964,1,7),(6734,1,8),(5861,1,9),(6329,1,10),(0x736e5f,1,11),(6868,1,12),(2946,2,2),(6411,2,3),(7126,2,4),(6071,2,5),(6796,2,6),(5838,2,7),(6054,2,8),(6991,2,9),(6511,2,10),(6879,2,11),(5960,2,12),(0x1a8902,2,35),(3218,3,3),(6436,3,4),(6428,3,5),(6383,3,6),(6429,3,7),(6389,3,8),(6410,3,9),(6392,3,10),(6388,3,11),(6429,3,12),(0x465b9,3,15),(0x7b49f,3,16),(0x2c774,3,18),(4569,3,40),(0x19d11f,3,50),(0x33a2c,3,54),(0x1b7417,3,57),(2729,4,4),(6891,4,5),(5832,4,6),(7158,4,7),(6898,4,8),(5611,4,9),(6263,4,10),(5869,4,11),(7094,4,12),(3095,5,5),(6682,5,6),(6061,5,7),(6165,5,8),(6824,5,9),(6474,5,10),(6678,5,11),(6069,5,12),(3034,6,6),(6828,6,7),(6691,6,8),(5895,6,9),(6309,6,10),(6089,6,11),(6912,6,12),(0x11847f,6,35),(2890,7,7),(6034,7,8),(7029,7,9),(6531,7,10),(6901,7,11),(5960,7,12),(0xfa91d,7,46),(3088,8,8),(6825,8,9),(6505,8,10),(6693,8,11),(6056,8,12),(2832,9,9),(6254,9,10),(5994,9,11),(7075,9,12),(0x3c98e8,9,35),(0x1b99f3,9,39),(12890,9,43),(0x2019cb,9,57),(0x26d57b,9,59),(0xc3568,9,62),(3207,10,10),(6324,10,11),(6555,10,12),(2987,11,11),(6767,11,12),(33903,11,43),(0x1ba820,11,46),(0xe120f,11,49),(0x8bd02,11,51),(2898,12,12),(0x5dbe2,13,45),(0xb4b96,13,46),(80769,14,45),(5659,17,61),(82673,21,45),(64439,24,46),(0x647c3,24,54),(67775,25,45),(11652,29,29),(0x53921,29,50),(0x3a116,29,51),(0x46cd5,30,45),(0x2f66a,32,45),(0x520e3,35,44),(0x1325e5,35,46),(0xfe14a,35,50),(0x124893,35,52),(0x92bab,35,57),(0x2d6b2,35,59),(0x101a1b,35,60),(2052,38,54),(12607,38,60),(0x167f61,39,62),(6897,40,46),(10793,43,53),(25993,43,54),(0x69d9b,45,45),(0xfddcd,45,55),(89443,45,59),(0x8f7e0,45,61),(0xf5c59,45,62),(0xb35e7,46,53),(0xc8d55,46,61),(0x1877f,47,54),(353,48,50),(0x63c70,48,62),(0xbc601,49,53),(0x2e03b,50,62),(0x37251,51,51),(36426,51,62),(0x2bbd4,53,53),(0x54492,54,54),(0x4bbd1,54,55),(0x19446e,54,59),(0x9fc12,56,60),(63738,57,62),(0x43325,58,60),(0x9c114,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(343,![12,9,-18,0,0,4,-24,-28,4,-26,-11,34,40]),(0x1bf07,![1,-3,-1,0,2,-1,-4,1,-1,1,1,-2,1]),(74542,![3,-1,-3,0,-1,3,-1,-2,3,-3,1,-2,-4]),(3,![31,28,-30,0,40,-20,25,-32,-20,35,7,25,-30])]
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
theorem conclusion : AffineWireTree.Solves t480 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N480

namespace W113Vega13.C08.N481
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t481
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t481.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,29109,0x10110200100,[.raw 2 0x3dd7fdf 10 0x13902012e020b020106]⟩,⟨2,0x1a16a,0x1100100111200,[.raw 2 0x17df57f 16 0x137020304013d01330130012e012d0a]⟩,⟨2,0x1d0a7,0x20110100100,[.raw 2 0x3fd77df 10 0x13902013a0203020106]⟩,⟨2,28350,0x2000110100100,[.raw 2 0x3fd77df 10 0x13c02013a0203020106]⟩,⟨2,50040,0x1000210100100,[.raw 2 0x1ff77df 23 0x13c0205300221081d021c021a02140212020d1e031913]⟩,⟨2,0x1ab9f,0x1020010100110,[.raw 2 0x1ff77d7 26 0x13b027d3d3232022b052807261e21018c1d321205bc0303db13]⟩,⟨2,7990,0x1101001211011,[.raw 2 0x177dd75 10 0x12e020b020106013902]⟩,⟨2,24075,0x11011000211,[.raw 2 0x3d75ff5 16 0x13d01330130012e012d0a0137020304]⟩,⟨2,0x278da,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13502012f020b04]⟩,⟨2,17399,0x1001021011011,[.raw 2 0x1f7dd75 10 0x1350203040139020b04]⟩,⟨2,64139,0x2111001010011,[.raw 2 0x357ddf5 8 0x13a020104013602]⟩,⟨2,37741,0x110010000211,[.raw 2 0x35f7ff5 29 0x12d02143d053b0a380f361e330f30282e0a2108180215041410114b19]⟩,⟨2,70793,0x110010000112,[.raw 2 0x35f7fd7 32 0x12d0206eb3306d23206eb2e242b01261e2102f217141502f21403861215a515]⟩,⟨2,87451,0x110010001211,[.raw 2 0x35f7f75 31 0x12d020304553d553c5a3801b4330532282e022b102114182615481102bb17]⟩,⟨2,23941,0x110010001112,[.raw 2 0x35f7f57 39 0x12d02030404bf3d04bf3c12ae3306b93201fa3106b92e4c2b352a21280526641701e6121ae119]⟩,⟨2,61682,0x1001010120011,[.raw 2 0x1f777f5 10 0x1350222040138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t481.length) := [(1129,0,0),(2429,0,1),(2420,0,2),(2201,0,3),(2022,0,4),(2442,0,5),(1987,0,6),(2169,0,7),(2484,0,8),(2653,0,9),(1861,0,10),(2456,0,11),(2010,0,12),(1262,1,1),(2375,1,2),(2189,1,3),(2025,1,4),(2597,1,5),(1462,1,6),(2142,1,7),(2579,1,8),(2806,1,9),(1562,1,10),(2503,1,11),(2027,1,12),(0x9b058,1,29),(0x244d2,1,30),(0x245071,1,37),(0x304b0,1,45),(0x28a30d,1,52),(1050,2,2),(2209,2,3),(2404,2,4),(2180,2,5),(2081,2,6),(2399,2,7),(2130,2,8),(2255,2,9),(1947,2,10),(2068,2,11),(2488,2,12),(1109,3,3),(2243,3,4),(2225,3,5),(2232,3,6),(2209,3,7),(2255,3,8),(2191,3,9),(2223,3,10),(2249,3,11),(2242,3,12),(0x39321,3,13),(0x103ea4,3,14),(0xaccb6,3,16),(0xb002f,3,20),(1166,4,4),(2086,4,5),(2531,4,6),(2081,4,7),(2114,4,8),(2215,4,9),(2511,4,10),(2334,4,11),(2206,4,12),(1121,5,5),(2150,5,6),(2609,5,7),(2204,5,8),(2371,5,9),(1687,5,10),(2006,5,11),(2406,5,12),(1208,6,6),(1586,6,7),(2178,6,8),(1562,6,9),(3362,6,10),(2283,6,11),(1987,6,12),(0x11fb41,6,35),(914,7,7),(2599,7,8),(2544,7,9),(2170,7,10),(2685,7,11),(1869,7,12),(1103,8,8),(2399,8,9),(1717,8,10),(2028,8,11),(2410,8,12),(1378,9,9),(1248,9,10),(2191,9,11),(2339,9,12),(0x37f9e,9,45),(0x2ede75,9,51),(0xeb5ed,9,61),(1779,10,10),(1871,10,11),(2437,10,12),(961,11,11),(2578,11,12),(98444,11,43),(996,12,12),(20266,12,59),(9815,13,46),(0x9249d,14,45),(55560,17,59),(22228,19,45),(0x560eb,20,45),(5886,20,54),(0x2520d,20,61),(0x60c7c,22,45),(0x1a319,24,44),(0x9ffad,24,46),(0x19617,24,54),(83731,24,60),(23505,24,61),(0x6677c,25,35),(0x1a55f,27,45),(57057,27,61),(0x8aedd,29,45),(0x13147e,29,46),(0x18dc7,29,52),(0x4bd2d,29,56),(92092,29,61),(0x66c74,30,45),(0x77d7c,30,61),(0x1287f6,34,54),(0x1b109f,34,60),(15923,35,40),(0x30b5e,35,44),(0x263637,35,46),(0x1d44d6,35,54),(0x4df46,35,59),(5768,37,43),(0xcb4a6,37,51),(34633,37,61),(30843,40,61),(22445,41,61),(19968,43,53),(0x9932e,44,53),(0x356d5,45,51),(0x14026d,46,48),(0x1ac5d7,46,53),(0xe6a4d,46,59),(0x5aa85,47,54),(0x1701f9,48,51),(0x2278b,48,61),(0x7716e,51,52),(49231,51,53),(0xa4320,52,53),(0x1b3c0,53,53),(27,53,59),(0x6ec0f,53,61),(95760,54,59),(0x6c5f1,54,61),(0x400dd,55,59),(0xbd88e,58,59),(0x33b76,59,59),(0x1118b3,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(896,![21,7,-34,0,-40,23,14,2,23,-13,7,-20,-26]),(1052,![22,-8,-23,0,24,1,-40,-9,1,-21,4,-13,8]),(35,![12,22,5,0,-8,11,-27,9,11,26,-40,4,-1]),(391,![17,23,-17,0,8,-24,30,40,-24,-11,-20,-33,31])]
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
theorem conclusion : AffineWireTree.Solves t481 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N481

namespace W113Vega13.C08.N482
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t482
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t482.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,45922,0x1101201010001,[.raw 2 0x177ddfd 10 0x13b013a013406012702]⟩,⟨2,56086,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,25615,0x111201010001,[.raw 2 0x357ddfd 32 0x3c3b553a3c391932022b012a01280226401d0a1c0a1b0a18028e190134020304]⟩,⟨2,41427,0x2111001010001,[.raw 2 0x357ddfd 8 0x13a020134020304]⟩,⟨2,89528,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913013602]⟩,⟨2,52861,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13502012f020b04]⟩,⟨2,46502,0x1001021011011,[.raw 2 0x1f7dd75 10 0x1350203040139020b04]⟩,⟨2,0x1dfa1,0x1010010000211,[.raw 2 0x1df7ff5 19 0x12c02023b013801340131013004230209020f]⟩,⟨2,0x18dfc,0x1010010000112,[.raw 2 0x1df7fd7 21 0x12c020f3b05390a23021e021c021a021302121411]⟩,⟨2,7598,0x1010010001211,[.raw 2 0x1df7f75 16 0x12c020304013b01380134022302090a]⟩,⟨2,13163,0x1010010001112,[.raw 2 0x1df7f57 30 0x12c020304783b46391937142d012a64230a1d081c121912130811018c17]⟩,⟨2,61590,0x20110101100,[.raw 2 0x3fd775f 8 0x12f02013a020104]⟩,⟨2,0x1d163,0x2000110101100,[.raw 2 0x3fd775f 8 0x13602013a020104]⟩,⟨2,2559,0x10210101100,[.raw 2 0x3df775f 12 0x12f02013b0133012d020c08]⟩,⟨2,42317,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f020135020b04]⟩,⟨2,55400,0x100101111200,[.raw 2 0x37dd57f 16 0x13b01380134022302030a012c020904]⟩,⟨2,7083,0x110101021100,[.raw 2 0x35ddf5f 10 0x1380203040135022204]⟩,⟨2,47604,0x1001010120011,[.raw 2 0x1f777f5 10 0x1350222040138020304]⟩,⟨2,60935,0x1001010110012,[.raw 2 0x1f775f7 8 0x135022204013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t482.length) := [(2510,0,0),(5005,0,1),(4754,0,2),(4980,0,3),(4549,0,4),(5093,0,5),(5096,0,6),(5219,0,7),(5176,0,8),(4950,0,9),(5006,0,10),(4536,0,11),(4556,0,12),(2731,1,1),(5021,1,2),(4975,1,3),(4726,1,4),(4735,1,5),(4873,1,6),(5506,1,7),(4756,1,8),(4793,1,9),(4861,1,10),(4771,1,11),(5073,1,12),(0x57cf1,1,44),(0x22cc3a,1,53),(0x7d2b8,1,58),(2714,2,2),(4894,2,3),(5457,2,4),(4532,2,5),(4636,2,6),(4729,2,7),(4497,2,8),(4852,2,9),(4604,2,10),(5596,2,11),(5726,2,12),(2451,3,3),(4923,3,4),(4937,3,5),(4916,3,6),(4925,3,7),(4900,3,8),(4946,3,9),(4934,3,10),(4916,3,11),(4910,3,12),(0x1cc72,3,14),(0x81c1a,3,18),(63531,3,44),(0x2b0178,3,45),(0xb13c2,3,46),(0x16c6d0,3,50),(0x22b09,3,55),(16685,3,58),(2699,4,4),(4653,4,5),(4755,4,6),(4430,4,7),(4718,4,8),(5019,4,9),(4697,4,10),(5701,4,11),(5661,4,12),(2619,5,5),(5124,5,6),(4914,5,7),(5223,5,8),(4982,5,9),(5188,5,10),(4522,5,11),(4327,5,12),(2512,6,6),(5007,6,7),(5089,6,8),(4956,6,9),(5092,6,10),(4520,6,11),(4480,6,12),(2852,7,7),(4907,7,8),(4795,7,9),(5041,7,10),(4361,7,11),(4605,7,12),(2583,8,8),(4987,8,9),(5155,8,10),(4489,8,11),(4340,8,12),(2403,9,9),(4958,9,10),(4974,9,11),(4906,9,12),(0x610b3,9,35),(0xe6fe5,9,51),(0x10133a,9,53),(2565,10,10),(4526,10,11),(4460,10,12),(2943,11,11),(5960,11,12),(0x20261,11,51),(3102,12,12),(0x1d004f,13,35),(0x47cb6,13,45),(0x4743c,13,46),(0x82afd,13,54),(0x13334f,13,59),(977,14,43),(0x52248,14,44),(0x358d2,14,51),(19863,14,53),(3196,17,43),(45684,17,56),(0x21894,24,35),(0x46b52,24,46),(0x5c73a,25,35),(30166,26,35),(0x265eb,27,35),(0x2652c,28,35),(0x2dd03,29,29),(0x67d59,29,35),(0x26fec,29,44),(0x61a38,29,45),(0x495cd,29,46),(0x247cf,29,50),(22105,30,35),(0x1284ba,34,54),(1031,35,38),(0xb50ae,35,45),(0xad251,37,45),(5250,39,58),(20927,43,46),(48966,43,54),(18107,43,58),(5492,43,59),(0x1b1da4,44,45),(0x5e85a,44,53),(0x569ee,44,58),(0x89027,44,59),(69791,45,48),(51747,45,53),(0x5482d,45,58),(0x1f105,46,56),(72652,47,59),(0x29cc7,49,53),(55362,51,52),(0x711ba,51,53),(0x295d1,51,54),(0x60c09,51,59),(0x1025aa,53,58),(0x350d9,54,55),(94763,56,56),(29274,56,58),(0x69b61,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(813,![15,1,-26,0,-25,17,13,16,17,0,15,-36,-40]),(1105,![8,1,-14,0,3,3,16,-2,3,-40,-7,10,6]),(99392,![3,1,-2,0,0,1,-4,-1,1,0,-1,0,0]),(71105,![1,4,1,0,-2,-1,-1,4,-1,-1,-1,-1,1]),(260,![6,39,9,0,-15,-15,-5,40,-15,-8,-6,-8,13])]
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
theorem conclusion : AffineWireTree.Solves t482 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N482

namespace W113Vega13.C08.N483
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t483
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t483.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2f673953f2b3d99f65eee,0x1000210101100,[.raw 2 0x1ff775f 23 0x1360201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x291f6d9f370777d0558ee,0x1000120101100,[.raw 2 0x1fdf75f 30 0x136024b3a01c83501c82d0228082601fa23641d0a1c0a0d01fa03029315]⟩,⟨2,0xdf43822027cb1cb7c1e8,0x10120101100,[.raw 2 0x3ddf75f 8 0x12f020135020b04]⟩,⟨2,0xd9e9a29350a2c75f65f4,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,0x7babccec0c4809c909a8,0x1110010000211,[.raw 2 0x15f7ff5 14 0x12c020b04013a0138012e020908]⟩,⟨2,0x247ccc3479ddc23c0ed6,0x10120100100,[.raw 2 0x3ddf7df 10 0x139020135020b020306]⟩,⟨2,0x1a6cd156272c793037694,0x1010010000211,[.raw 2 0x1df7ff5 14 0x12c02013a0138012e020b02090a]⟩,⟨2,0x1ba9e37638b277ae69fa2,0x110010001211,[.raw 2 0x35f7f75 14 0x12d02030401380134012e020908]⟩,⟨2,0x210830eaf081cf157210,0x101111200,[.raw 2 0x3fdd57f 14 0x13a0138012e06012c020b020906]⟩,⟨2,0x108ce797412c264a5877e,0x110020000111,[.raw 2 0x35fffd5 23 0x12d02323a193632351933192e022803260a1d32036413]⟩,⟨2,0xac87e159bbdb27048ac,0x110010001121,[.raw 2 0x35f7f5d 8 0x12d020304013302]⟩,⟨2,0x1b3866d976ed415612ca2,0x110100120100,[.raw 2 0x35df7df 10 0x1380222040135020304]⟩,⟨2,0x703827393f3c8002dfc8,0x110120100100,[.raw 2 0x35df7df 10 0x139020b040135020304]⟩,⟨2,0xe02ae67173cf58ce8c0,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013102]⟩,⟨2,0xcc253aedd34d54a0d9a0,0x1011010000211,[.raw 2 0x1d77ff5 14 0x12c020904013a0138012e020b08]⟩,⟨2,0x35311ad5cc000d28d090,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13502012f020b04]⟩,⟨2,0x16e09de44648554944f10,0x111021010011,[.raw 2 0x357ddf5 30 0x4b3a01c83501c82d0228082601fa23641d0a1c0a0d01fa03029315013602]⟩,⟨2,0xce00767a3c1fb8187dc8,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913013602]⟩,⟨2,0x77af9942c5dfb59ca334,0x1001010120011,[.raw 2 0x1f777f5 10 0x1350222040138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t483.length) := [(0x281ac7e20b7c8c906b6fc,3,30),(0x5a89980b7524f5d26ca04,3,31),(0x1076bee528a741ffc0508,3,38),(0x3778aae39be4b91988e,3,40),(0xa427a1da63b2b574d966,3,41),(0x160bba1a33cc6aa8be8f8,3,42),(0x1dc5cd514cbef7deda33e,3,43),(0x3763898c4ffe7d36072e4,9,20),(0x5479f511b0d8430ef5dc,9,38),(0x114475436586b7562be14,13,14),(0x3b1688a4e211cdb88ea0,13,17),(0x149713c6ff8d105ebe49bc,13,35),(0x4c34f3e973f7096e498a4,13,46),(0x2e1bc0e9919376712232,13,53),(0x96d1d230d71018369870,14,14),(0xb2607a52f8586565928,16,17),(0x5a1b42639b8737a4d64e2,16,45),(0x78e596ae0b8b3d99efaae,16,50),(0x14ea58451b67ebd43f612,16,54),(0x1aa9d11c6f9deaad44eec,16,58),(0x43bca63b9bcb8e8b8260,17,17),(0x27e7fbfb0a01b2a7caec4,17,20),(0x14163a1df6546e8b886a0,17,29),(0xbb53636cbaa8c5161c20,17,32),(0x466abfcb986d162aec838,17,35),(0x6e760afbbbb00f5cc1472,17,51),(0x29b2b8197e542fd769a46,17,56),(0x225d707a5efd54e86cd0,18,44),(0xadda5b2b17f3d6b62491c,19,35),(0x3b07da386d57072fe6cc6,19,45),(0x98e3bca886432a997a48,20,35),(0x3136bd3987d66020067ec,20,45),(0x22e7c495f691fa8acce1c,20,46),(0x11a718af586716599ae2,20,49),(0x648d44a332f4bee21fe1c,20,58),(0x6c5dc0b3049c8bd30f9ea,21,58),(0x861ad15cf8cd3066671c,24,24),(0x14a11067b9642cb042144,26,35),(0xb41c393700bdf21337de8,27,35),(0x1837d9411effbab4d9628,28,29),(0x4ed44344d4b92db5f0c14,29,29),(0x3871e74a26c013d9ee58,29,42),(0x8bff614930d53133b50,29,43),(0x5354ff0dd4af387851f74,29,50),(0x36735fc319c60fdff4952,29,57),(0x2c7da5d068dbbeb46dbd2,30,46),(0x3119d99f16fc9d1b8ce26,30,56),(0x6dd1da3ff471e399c98,32,48),(0x2a36bcd6ddeb78b727c5c,32,50),(0x7c97bc96dd99de5e165b4,33,35),(0x4b04f4cba374485f867fc,33,45),(0x1966468b0237a21bf720e,33,58),(0xa246106addf73def2a1a,35,38),(0x16e625d301530c5311c7,38,46),(0x6dc6f180b36864f6b40,38,53),(0x810095fd234cf7af3922,38,56),(0xdde433affacca9e7d116,40,44),(0xb7916a6527cf2eb38df3,40,46),(0x6ef35f63ed64aad7f01a,40,54),(0xfed60e4b22d708643e18,40,58),(0x789c1f138f6ae9b9908,41,45),(0x54d2293f2d7b7d532f13,41,46),(0x289a8d673134880e499e,41,58),(0xfa52d0a79513c8581074,42,44),(0x23aefdb02dcd423d41b9,43,44),(0x381bfeb6513a90245048,43,45),(0xceb036cdf5c64563b78c,44,58),(0x92c1b6e9725ae84b0bbd,48,48),(0x392f9bac3d53ec90a523,49,49),(0x11ce0f0fcb61656d7d02d2,51,58),(0x4f80b08615891daa8e5c7,53,53),(0x39251a36e0f96ded8e9bf,55,55),(0xab2db54df38d4040f7bba,57,57)]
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
theorem conclusion : AffineWireTree.Solves t483 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N483

namespace W113Vega13.C08.N487
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t487
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t487.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1c66de68d88,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,0x1032f9158b0,0x1001010121100,[.raw 2 0x1f7775f 31 0x13602090203060f3705350a330530012b0a2402210220021e0a1d02102817]⟩,⟨2,0x20c324858e2,0x1000210101100,[.raw 2 0x1ff775f 23 0x1380201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x56ad90afc0,0x1001010120100,[.raw 2 0x1f777df 31 0x1360209040f3705350a330530012b0a2402210220021e0a1d021050032819]⟩,⟨2,0x62e35bffd6,0x110100201100,[.raw 2 0x35dff5f 23 0x1350201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xa09f5ae183,0x110101020011,[.raw 2 0x35ddff5 31 0xf3705350a330530012b0a2402210220021e0a1d0210281701360209020306]⟩,⟨2,0x30ef2666d5,0x110101021011,[.raw 2 0x35ddf75 31 0xf3705350a330530012b0a2402210220021e0a1d0210500328190136020904]⟩,⟨2,0x50cafd6900,0x1101001211001,[.raw 2 0x177dd7d 12 0x12e020b040133012f012d06]⟩,⟨2,0x1ad7e77d8a0,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,0x2da372d7d0,0x110010001112,[.raw 2 0x35f7f57 26 0x12d02030401fa381936643301fa2e082b092a04266e1d02de11]⟩,⟨2,0x27e439ebd8,0x1001001211001,[.raw 2 0x1f7dd7d 27 0x12e020a360a350a340a33232d0a251e220c1e0a1d061802103717]⟩,⟨2,0x100fdd814f0,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t487.length) := [(0x3bfc7777128,1,17),(0x195f9118c18a,1,55),(0xf54cd50263a,3,16),(0x3ce3fd66ac6,3,17),(0xb233c4019be,3,18),(0x9966acc227a,3,32),(0x22017bc73c8,3,33),(0x195b73bc763,3,43),(0x16910f9875db,3,44),(0x35d2f89c38c,3,55),(0xb200f6697ae,6,48),(0xf4968528df0,9,9),(0x5d19ea03ff0,9,44),(0x1135bd4ac5c8,9,54),(0x4af45218e98,11,44),(0x1a546307ed98,11,46),(0x12d4aded0b4,11,51),(0x10779b98dc58,11,54),(0x21740ced7a0,13,46),(0x6421236506,13,51),(0x44109b8134a,13,56),(0x2696854dfc,14,35),(0x7bb1639915c,16,35),(0x14b81b6869a,16,51),(0xadc177184c,16,53),(0x64fdbcc340,17,17),(0x91d347f38c,17,35),(0x4038278022e,17,53),(0x21ed3d69978,17,54),(0x1404f8c3a1c,19,45),(0x12c5e97064a,19,53),(0x7281185187c,20,35),(0x61905f6bac,24,51),(0x4950c47f4,25,25),(0xcd7bc6e2bc,25,29),(0x12468a04e4,25,43),(0x621eb4b2b6c,25,46),(0x5da171b3cc,26,35),(0x30f96c201c,26,51),(0x5d86b7f6720,27,35),(0x1b48b605e0,29,29),(0x4493accbfc,29,43),(0x29ff702be46,29,45),(0x1ad86775904,29,46),(0x7fc1d0f14ca,29,51),(0x29a056b73c,29,52),(0x9b4792a38fc,29,53),(0x1c27792f258,30,46),(0x1e33a08466,32,56),(0x45c0937328c,33,35),(0x28eb9e0868a,33,53),(0x952c34102c,35,42),(0x867910442e,35,43),(0xc9fb79868,37,44),(0xb90099caf,38,56),(0x54948149ec,43,45),(0x6cb6483c71,43,53),(0x54071e0e744,44,55),(0x15ffa27a2e4,44,56),(0x346ed536e70,45,45),(0x13221242fda,45,50),(0x614e9358780,45,52),(0x88fc0c43864,45,55),(0x1a72d8a13f,46,48),(0xc8c650d05b8,46,54),(0x57c370cfc5c,46,55),(0x3d25a14a37c,47,47),(0xc28e53d4af4,47,56),(0x78b8f22f75,48,50),(0x1ef149d45db,48,51),(0x5b20c083cc0,48,52),(0x5f75b585919,48,56),(0x74c56241c20,49,54),(0xa1edc76f28c,50,55),(0x3599947d835,53,53),(0xe728fa7994a,53,55),(0x4c88490bf68,54,54),(0x84280a0380c,54,55),(0x17b1e0130813,54,56),(0x2366690d7d0,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t487 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N487

namespace W113Vega13.C08.N488
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t488.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x28018,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,64852,0x1001010120100,[.raw 2 0x1f777df 31 0x1360209040f3705350a330530012b0a2402210220021e0a1d021050032819]⟩,⟨2,6533,0x1001010121100,[.raw 2 0x1f7775f 31 0x13602090203060f3705350a330530012b0a2402210220021e0a1d02102817]⟩,⟨2,33556,0x1121001010011,[.raw 2 0x177ddf5 10 0x1380137013106012f02]⟩,⟨2,0x191cd,0x110101020011,[.raw 2 0x35ddff5 31 0xf3705350a330530012b0a2402210220021e0a1d0210281701360209020306]⟩,⟨2,42535,0x110101021011,[.raw 2 0x35ddf75 31 0xf3705350a330530012b0a2402210220021e0a1d0210500328190136020904]⟩,⟨2,58579,0x20110101100,[.raw 2 0x3fd775f 10 0x12f0201380137013106]⟩,⟨2,4631,0x110110200110,[.raw 2 0x35d7fd7 27 0xa360a350a340a33232d0a251e220c1e0a1d061802103717012e02]⟩,⟨2,0x29b10,0x1020110101100,[.raw 2 0x1fd775f 37 0x1af3701af354b33193201af2f642e01af2c0128042601962450181e14640303a91b013802]⟩,⟨2,38788,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013502]⟩,⟨2,10547,0x1101001210011,[.raw 2 0x177ddf5 12 0x133012e012d020b08012f02]⟩,⟨2,84502,0x1101001211001,[.raw 2 0x177dd7d 12 0x12e020b040133012f012d06]⟩,⟨2,3364,0x110010000112,[.raw 2 0x35f7fd7 32 0x12d0206eb3306d23206eb2e242b01261e2102f217141502f21403861215a515]⟩,⟨2,26972,0x111001020011,[.raw 2 0x357dff5 23 0x138021e361930192e012b32240221161802170c105513]⟩,⟨2,0x2b078,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,11401,0x110010001211,[.raw 2 0x35f7f75 14 0x12d020304013601330132020908]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t488.length) := [(14016,0,0),(27866,0,1),(27601,0,2),(27728,0,3),(28102,0,4),(27708,0,5),(27085,0,6),(27462,0,7),(27672,0,8),(27237,0,9),(27404,0,10),(28107,0,11),(28048,0,12),(14275,1,1),(27447,1,2),(27738,1,3),(28018,1,4),(27606,1,5),(27891,1,6),(27068,1,7),(28202,1,8),(27383,1,9),(27482,1,10),(28349,1,11),(27592,1,12),(0x25689f,1,55),(14158,2,2),(27728,2,3),(27419,2,4),(27920,2,5),(28696,2,6),(28283,2,7),(27470,2,8),(27438,2,9),(27285,2,10),(27752,2,11),(27235,2,12),(13866,3,3),(27737,3,4),(27728,3,5),(27724,3,6),(27726,3,7),(27728,3,8),(27690,3,9),(27742,3,10),(27755,3,11),(0x6224b2,3,12),(0x93c59,3,16),(0x426c7,3,17),(61295,3,18),(0x446f8,3,32),(0x2eb3d5,3,35),(85084,3,43),(0x8be44,3,46),(76046,3,54),(0xdff9c,3,55),(14116,4,4),(27699,4,5),(26979,4,6),(27362,4,7),(27803,4,8),(27187,4,9),(27400,4,10),(28091,4,11),(28048,4,12),(13870,5,5),(27807,5,6),(27857,5,7),(27582,5,8),(27739,5,9),(27614,5,10),(27773,5,11),(27725,5,12),(14976,6,6),(28125,6,7),(27827,6,8),(28064,6,9),(27267,6,10),(28152,6,11),(26897,6,12),(0x23137,6,55),(14184,7,7),(27297,7,8),(27963,7,9),(27714,7,10),(27415,7,11),(27634,7,12),(0x214cf,7,46),(14040,8,8),(27945,8,9),(27910,8,10),(27909,8,11),(27687,8,12),(14411,9,9),(28803,9,10),(26726,9,11),(27529,9,12),(0x170163,9,35),(0x2aa37,9,45),(0xfc849,9,46),(0x1b0ee2,9,52),(0x1ded8b,9,54),(14453,10,10),(26875,10,11),(27968,10,12),(14255,11,11),(27413,11,12),(89942,11,44),(0x58248,11,45),(0x42b5ec,11,46),(0x122562,11,53),(0x16006f,11,56),(13970,12,12),(0x169ed7,12,54),(0x69ed4,13,46),(7312,14,54),(0x1e674,16,53),(0x30c8b,17,54),(50946,17,56),(62652,18,53),(0x4590c,18,54),(0x1e42e,18,56),(56721,19,53),(38255,20,52),(0x3825c,23,35),(0x6c173,24,35),(43630,24,46),(0x19805,24,53),(0x3ee4b,24,54),(0x215ab,25,44),(0x4d4d8,25,46),(11717,29,53),(0x4bba5,29,56),(42674,30,53),(55851,31,53),(0x28f0c,33,53),(0x4ae68,34,44),(0x25afe,34,46),(18860,34,53),(0x14163d,35,47),(0x131b6c,35,50),(0x2a38a3,35,52),(0xd208b,35,55),(0x178163,36,53),(5268,43,56),(13439,44,52),(0x4b730,44,55),(0xad11b,45,45),(0x87432,45,46),(37960,45,52),(0x1ab7ab,45,55),(0x7c666,46,55),(64586,47,47),(0x67482,48,51),(0x187f2,50,51),(0x28884,50,54),(0xb6e30,50,55),(0xa0941,52,54),(0x7955f,52,55),(0x1b470,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(406,![18,-3,-34,0,3,16,14,13,14,-40,10,-39,-38]),(611,![7,18,17,0,7,2,30,-4,0,-32,-40,35,-13]),(671,![18,11,-19,0,22,-3,-40,-18,3,-20,-5,10,15]),(22507,![3,2,1,0,-1,2,-3,0,0,4,-2,-1,-4]),(1074,![8,-40,22,0,1,10,-20,33,-34,-22,-18,-9,10])]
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
theorem conclusion : AffineWireTree.Solves t488 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N488

namespace W113Vega13.C08.N489
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t489
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t489.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xec948a8,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,0x12b6bea2,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f020133012e012d020b08]⟩,⟨2,0x4be0cf,0x10110200110,[.raw 2 0x3dd7fd7 12 0x133012f012d06012e020b04]⟩,⟨2,0x15772ab,0x1001010110200,[.raw 2 0x1f775ff 10 0x1360209040132020104]⟩,⟨2,0x71dbd89,0x1010010000211,[.raw 2 0x1df7ff5 10 0x12c020137020b020606]⟩,⟨2,0x3c0f7f3,0x110100200110,[.raw 2 0x35dffd7 12 0x1350133012d06012e020704]⟩,⟨2,0x23afc2e,0x110100201100,[.raw 2 0x35dff5f 26 0x13502012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0xaad964,0x1000110200110,[.raw 2 0x1fd7fd7 28 0x13402193719324b2e4b2d0228032601fa23321d0a1c01c80301af15]⟩,⟨2,0x3bf52ec,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013502]⟩,⟨2,0x6f39142,0x110010000112,[.raw 2 0x35f7fd7 34 0x12d0206eb3306d23206eb2e242b01281e2102f217141502f21402fc120a1115a517]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t489.length) := [(0x624bf,0,0),(0xc4af2,0,1),(0xc502a,0,2),(0xc4dbe,0,3),(0xc4aee,0,4),(0xc4f06,0,5),(0xc4f5e,0,6),(0xc4b4a,0,7),(0xc5152,0,8),(0xc4aaa,0,9),(0xc4ed1,0,10),(0xc555d,0,11),(0xc4811,0,12),(0x62b8e,1,1),(0xc4a29,1,2),(0xc4dbe,1,3),(0xc5272,1,4),(0xc4da1,1,5),(0xc53c8,1,6),(0xc5057,1,7),(0xc4e88,1,8),(0xc5524,1,9),(0xc4505,1,10),(0xc477b,1,11),(0xc51c0,1,12),(0x12bd9a2c,1,48),(0x2a11b1f4,1,50),(0x62775,2,2),(0xc4db0,2,3),(0xc4d45,2,4),(0xc4f3b,2,5),(0xc492f,2,6),(0xc4e4a,2,7),(0xc4c81,2,8),(0xc481e,2,9),(0xc4f0e,2,10),(0xc4ad1,2,11),(0xc4dc3,2,12),(0x626ca,3,3),(0xc4db0,3,4),(0xc4da8,3,5),(0xc4d9a,3,6),(0xc4da4,3,7),(0xc4d94,3,8),(0xc4d94,3,9),(0xc4d94,3,10),(0xc4d8e,3,11),(0xc4dad,3,12),(0x51f5fe6,3,13),(0x217fa95f,3,15),(0x21b3873f,3,20),(0x2656b190,3,21),(0x388922c9,3,23),(0x2bf2473d,3,26),(0x141d7221,3,28),(0x901b4e9,3,33),(0x9b08798,3,38),(0x7bed451,3,43),(0x2871824c,3,46),(0x23b1d1b1,3,49),(0x79f9015,3,50),(0x6275f,4,4),(0xc4b42,4,5),(0xc4dc4,4,6),(0xc4c53,4,7),(0xc549d,4,8),(0xc531e,4,9),(0xc5039,4,10),(0xc47b3,4,11),(0xc483c,4,12),(0x626d7,5,5),(0xc4cc5,5,6),(0xc4f65,5,7),(0xc49ba,5,8),(0xc4bfd,5,9),(0xc4d86,5,10),(0xc5087,5,11),(0xc4fde,5,12),(0x62aa3,6,6),(0xc4d8d,6,7),(0xc4b18,6,8),(0xc525e,6,9),(0xc46e7,6,10),(0xc5331,6,11),(0xc5530,6,12),(0x19cd0877,6,52),(0x6272a,7,7),(0xc4a6b,7,8),(0xc501e,7,9),(0xc4a5c,7,10),(0xc53eb,7,11),(0xc52b3,7,12),(0x62854,8,8),(0xc4c83,8,9),(0xc4cd3,8,10),(0xc453b,8,11),(0xc4f8a,8,12),(0x62cde,9,9),(0xc4a1d,9,10),(0xc4969,9,11),(0xc525d,9,12),(0xee93be35,9,54),(0x62963,10,10),(0xc4ebc,10,11),(0xc4d21,10,12),(0x62679,11,11),(0xc4d18,11,12),(0x62529,12,12),(0xdeea75e,12,45),(0x42c1cf6e,12,54),(0x27880f6b,13,55),(0x17e5f26,16,29),(0x3d40310,16,55),(0x41b761d,17,29),(0x44052b7,18,29),(0x5eb2d1f,18,54),(0x82b533b,20,29),(0x6a99829,23,29),(0x2f6a8d15,24,35),(0x7d77258,24,44),(0x2d535fa3,24,51),(0x2ce2a3f6,24,53),(0x156cd00b,24,54),(0x204b1b7,25,50),(0x2052daf,29,39),(0xfa3c992,29,46),(0xfa7220,29,49),(0x559b2e2,29,50),(0xca39621,29,51),(0x12a13679,29,52),(0x1a5ff003,29,53),(0xd2de83,35,40),(0x2dc242c1,35,50),(0x6633a44d,35,52),(0x94ea3f1,36,44),(0x996a883,37,45),(0x33f9375,40,44),(0x20fd7c,40,54),(0x108b804,40,55),(0x6f17759d,44,45),(0x21c38826,44,47),(0x7e6fcd43,44,48),(0x31491e7f,44,52),(0x4708eaee,45,51),(0x30c8e919,45,52),(0x94492780,46,52),(0x167cf92b,47,53),(0xb646915,48,51),(0x99f43fe1,48,53),(0x507994e,50,51),(0x11d1fb4b,50,54),(0x1dd69750,52,54),(0x2b7dc8cd,52,55),(0x150c4dca,53,53),(0x14471640,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x45fe6,![9,-13,-31,0,-4,13,40,33,3,-33,14,-32,-25]),(0x608fd,![26,20,0,0,-10,11,3,-18,13,-40,-38,14,2]),(0x11aba9,![7,-31,10,0,14,-4,-40,-23,17,-31,27,0,-33]),(0x79860,![1,23,7,0,14,-5,12,-15,-8,-27,-33,40,28]),(0x283aa,![5,-7,-4,0,-16,0,40,12,9,-21,1,-5,-5]),(0x11ff77,![40,10,-6,0,-7,-18,-3,21,-40,1,6,-20,29]),(0x74074,![29,30,3,0,-17,18,-27,-33,-18,31,-40,30,24]),(0x24157a5,![0,3,-1,0,-1,0,4,2,0,-3,-2,2,1]),(0xc88c8,![2,-32,8,0,7,-1,-40,-18,1,29,22,-17,-7]),(0xb495d,![29,-40,-10,0,-19,7,9,-5,-21,-22,14,31,-4]),(0xc95cd,![24,-20,-29,0,40,0,20,3,-22,10,-25,-32,24]),(0x1a91b7e,![2,0,-1,0,3,0,-4,-3,-1,-1,-2,3,4]),(23170,![16,0,-10,0,29,-1,-40,-32,-7,-14,-17,32,36]),(0x582c6,![40,-1,-19,0,-20,15,9,-6,5,-22,-9,-11,-4]),(0x124b92,![17,-40,-7,0,6,-1,-7,-6,-25,22,20,-6,-8]),(0x1031cd,![4,12,-4,0,-17,11,12,25,-40,13,-15,25,14]),(0x308d3,![9,18,-37,0,37,-13,34,-11,8,40,-23,-18,7])]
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
theorem conclusion : AffineWireTree.Solves t489 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N489

namespace W113Vega13.C08.N492
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t492
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t492.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x12b4af709f6405a8fe928,0x112011000011,[.raw 2 0x35f5ff5 6 0x13802013102]⟩,⟨2,0x4eb81cb4e181e0d03cd6,0x1000120111100,[.raw 2 0x1fdf55f 23 0x143714340530052e012b0820121802101e032d13013802]⟩,⟨2,0x17b316adbdfda1a0bcc28,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13102013802]⟩,⟨2,0xcf786cf4d3b408bc43c,0x111021001011,[.raw 2 0x357df75 13 0x1380203041934012b01261907]⟩,⟨2,0x3140fd5117624a1a2d520,0x1000120110100,[.raw 2 0x1fdf5df 13 0x1934012b012619070138020304]⟩,⟨2,0x6596036eeb0f036bd3aa,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013102]⟩,⟨2,0xe0f2f0095327bb795c8,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,0x1473874b4341c325eaf84,0x1021011010011,[.raw 2 0x1f75df5 17 0x19381933192c012b01263203190d013502]⟩,⟨2,0xed5f28c855353ad3948,0x110100200110,[.raw 2 0x35dffd7 36 0x1350133012d0601af3801af3702f72e072b012801260a1f461e0a1a0a19018c18039017]⟩,⟨2,0x14b556ebfaa38af1314d0,0x10110200110,[.raw 2 0x3dd7fd7 12 0x133012f012d06012e020b04]⟩,⟨2,0x8d6c7c272802301b5376,0x111021010001,[.raw 2 0x357ddfd 13 0x1938012b012619070134020304]⟩,⟨2,0x42f58f269843d324e620,0x111021011001,[.raw 2 0x357dd7d 13 0x1938012b012632031909013402]⟩,⟨2,0x29780fc4243d06788228,0x111201011001,[.raw 2 0x357dd7d 11 0x1936012b01261907013402]⟩,⟨2,0xa8aaf56c9ffccee9bcf6,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,0x21ecdc89fcf3b1b1c720e,0x110010000112,[.raw 2 0x35f7fd7 32 0x12d0206eb3306d23206eb2e242b01261e2102f217141502f21403861215a515]⟩,⟨2,0x44f2cbcd16e185cbb4e,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013502]⟩,⟨2,0x160b018410e315457bf94,0x120100101100,[.raw 2 0x37df75f 17 0x1350219381933192c012b01263203190d]⟩,⟨2,0x44e47417aff5d6666558,0x1001011210001,[.raw 2 0x1f75dfd 17 0x19381934192e012b0126190b0135020104]⟩,⟨2,0x20640fe85cd63c8e9d2ae,0x1020010000111,[.raw 2 0x1ff7fd5 17 0x12c02193819351933012b01263203190d]⟩,⟨2,0x2def80a19c686aa41768,0x1020010001111,[.raw 2 0x1ff7f55 17 0x12c020304193819351933012b0126190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t492.length) := [(0x55a932c22439a3bb77f14,3,22),(0x6fdfd9980238a7e0d0a50,3,26),(0x5c2dc40f63123832f5b8,3,38),(0x12030b3f1001050dd5250,3,40),(0x883fe11131a6ebeebcd6e,13,44),(0x30f62e2d1e9d08801cb12,13,46),(0x33cfa6724f6088f9550c,14,55),(0x1e27fa529a1da5d44000,16,43),(0x3d29a787cf47747b764c0,16,44),(0x47eda33c6d944eb6c140,17,17),(0xc76f05f4f681985e227e,17,44),(0x2d9c207c16d42ddf38a14,17,52),(0x4ff281e40d8cad103f2,17,53),(0x2a86c19e80abc4399f6ec,18,35),(0x336dd6aca0443f5b4fcb0,18,53),(0x269797ee79c5d98a1cd76,19,53),(0x8d9a1484bf3cc46306e52,20,52),(0x1217733a91fc09a2b36b2,21,45),(0x2e16584c0a07ae407d422,21,52),(0x256487f8c94c69c5a95c0,21,56),(0xc904d4f3d2de26577c2c,22,52),(0x4c879c57a39ac6da40e0,24,43),(0x3fb4c25c898d5db2770f8,24,47),(0x185d0910963690bef5668,24,49),(0x97788198cc10a25d6ebf2,24,51),(0x45dc5d5ffd714b93a2f8,25,29),(0x2d9a7148e4154e65cf858,25,46),(0x4fe94aa4f67522764598e,25,54),(0x1dadabbae5555c2666c26,26,44),(0x8ddb5172276b8dcb578a,26,46),(0x896ae8eb35f7f6f2b092,26,55),(0x1fc70f46b3221b65e0064,27,53),(0x10120cc7334a9bb9fea88,29,29),(0x5f5675fbb58efe2415d4,29,30),(0x1933e020568dc90cfabd4,29,32),(0x38b529bf55ea669a194c,29,43),(0x191f14218467919abb78a,29,47),(0x2568394e352219f3c109c,29,51),(0x7b83b3af8e41b85f6884,29,52),(0x1ad44a95a193078536e80,30,44),(0x1d1da4fa7a7b752dfa074,30,46),(0x8fdbc98b92829477bebd6,30,51),(0xc8faed65e108c20603894,30,53),(0x5070e721d047e9e53a78,31,35),(0x1327c3e4e8f09e1b1d828,31,46),(0x36347f78d8127397d0694,31,51),(0x5c78ddfeca16a4a6a6cce,31,53),(0x58ec0c8b459560942bf0,32,45),(0x145d4540f53d666b46964,33,48),(0x2b75367bc79b6661f2bc,35,40),(0x6da05d418f9a1fde5c6,35,42),(0x990ae2761a26361779ac4,35,55),(0xca4f4681d5c4948cb9b2,36,43),(0x67b9df4d406a37a6b825,38,51),(0xee243012e4df42e4665,40,43),(0x13a62635d163cdc380cb,40,56),(0x6cdc1cbf565796836d19,41,51),(0x6e4d4223fd599605686,42,45),(0x4d67127bc8118b4615e,43,43),(0x399b45c018b81c6a52f3,43,47),(0x11505ff8eeaa5ba3a035a,43,51),(0x1428275ca0c08cc343677,43,52),(0xa3fcbd529a31014c51fd,43,53),(0x3848c2093a440a02adfd,43,55),(0x1bb2afe2881262a2cfe9f,44,45),(0xa3ee5578eda1589405e60,44,48),(0x275034b93a5e53d1b62b,44,55),(0x19b53fe0133db370b1dbf,45,55),(0x5c70755c10d521c2caa7c,46,56),(0x105eb43b068b299d63a293,47,47),(0xb5984ce23590b9231b934,47,56),(0xecaa4dbf5ac6a467b2274,56,56)]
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
theorem conclusion : AffineWireTree.Solves t492 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N492

namespace W113Vega13.C08.N493
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t493
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t493.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2e117,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13802012d0209020606]⟩,⟨2,0x27e9f,0x2000100111100,[.raw 2 0x3fdf55f 8 0x138020137020904]⟩,⟨2,26969,0x2111011000011,[.raw 2 0x3575ff5 8 0x137020904013802]⟩,⟨2,41779,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013102]⟩,⟨2,35499,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f020133012e012d020b08]⟩,⟨2,93630,0x110100201100,[.raw 2 0x35dff5f 23 0x1350201290521051e0a1a2019051705150511050d6913]⟩,⟨2,677,0x110110200110,[.raw 2 0x35d7fd7 21 0xa350534052d021e021d02190218020d0a11012e02]⟩,⟨2,0x19bad,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013502]⟩,⟨2,27950,0x10110200110,[.raw 2 0x3dd7fd7 12 0x133012f012d06012e020b04]⟩,⟨2,35205,0x1101001210011,[.raw 2 0x177ddf5 12 0x133012e012d020b08012f02]⟩,⟨2,96828,0x111201011001,[.raw 2 0x357dd7d 11 0x1936012b01261907013402]⟩,⟨2,55930,0x110010000211,[.raw 2 0x35f7ff5 8 0x12d020131020604]⟩,⟨2,0x1b114,0x110010000112,[.raw 2 0x35f7fd7 28 0x12d02053832333232372e022b0221021d181702151614181201aa17]⟩,⟨2,17094,0x110100200110,[.raw 2 0x35dffd7 12 0x1350133012d06012e020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t493.length) := [(797,0,0),(1769,0,1),(2285,0,2),(1536,0,3),(1313,0,4),(1662,0,5),(1109,0,6),(1186,0,7),(1318,0,8),(1647,0,9),(1479,0,10),(2245,0,11),(1717,0,12),(810,1,1),(1293,1,2),(1680,1,3),(1986,1,4),(1540,1,5),(1926,1,6),(1912,1,7),(1827,1,8),(1594,1,9),(1690,1,10),(1142,1,11),(1493,1,12),(0x2a835,1,55),(813,2,2),(1440,2,3),(1924,2,4),(1672,2,5),(1377,2,6),(1439,2,7),(1333,2,8),(1730,2,9),(1369,2,10),(1818,2,11),(1543,2,12),(0x5a684,3,3),(1704,3,4),(1627,3,5),(1865,3,6),(1801,3,7),(1807,3,8),(1584,3,9),(1756,3,10),(1457,3,11),(1653,3,12),(0x1e09b3,3,24),(0xd8cdd,3,29),(0x612355,3,34),(0x2517c,3,43),(0x39c1e,3,44),(40790,3,46),(0x49b3b5,3,55),(0x3ce10f,3,56),(750,4,4),(1515,4,5),(1538,4,6),(1651,4,7),(1809,4,8),(1556,4,9),(1734,4,10),(1418,4,11),(1498,4,12),(875,5,5),(1580,5,6),(1572,5,7),(1542,5,8),(1719,5,9),(1612,5,10),(1932,5,11),(1773,5,12),(1303,6,6),(2367,6,7),(2279,6,8),(1656,6,9),(1877,6,10),(785,6,11),(1346,6,12),(0x10082f,6,25),(0x19960c,6,54),(938,7,7),(1997,7,8),(1397,7,9),(1776,7,10),(1373,7,11),(1728,7,12),(0x6705d,7,44),(1034,8,8),(1445,8,9),(1781,8,10),(1066,8,11),(1577,8,12),(787,9,9),(1522,9,10),(2132,9,11),(1880,9,12),(0x1c2d2d,9,46),(0x27267f,9,54),(907,10,10),(1502,10,11),(1751,10,12),(1139,11,11),(1704,11,12),(10800,11,43),(0x15e98d,11,46),(0x18b2a1,11,56),(841,12,12),(0x59e74,13,53),(0x1d7e9,13,54),(37268,14,35),(0x9f667,14,45),(0x2f05b,14,54),(0x6f76b,17,35),(97593,18,29),(0x618bb,24,35),(5420,24,43),(0x4e658,24,44),(77459,24,47),(0x6f049,24,51),(0x5f2a6,24,52),(0x214e5,24,53),(9762,25,43),(0x3a13f,25,44),(0x7eef5,25,46),(61587,25,56),(0x28124,29,36),(34500,29,43),(0x1cd74,29,46),(0xa7416,29,52),(0x67007,29,53),(0x2c5fc,29,54),(0x4a7e0,29,55),(16325,35,50),(0x29bcea,35,52),(0x2dca3a,35,54),(0x2c02f7,35,55),(0x7f465,36,51),(41275,38,53),(75303,39,55),(2281,40,43),(1842,43,51),(26974,43,52),(24930,43,53),(0x33dc3,44,48),(0xaa9c6,44,55),(0x47c3c,45,45),(0x1491bd,45,46),(0x13329d,45,52),(0xea223,45,53),(0x7130d,45,54),(0x4df2c,45,55),(0x4136d,46,48),(0x572ca,46,54),(0xac9bb,47,47),(0xb67ba,48,52),(0x1da194,48,54),(0x18b3c,49,55),(73858,51,51),(0x4c7a2,51,52),(0xa3a6a,53,53),(0x105ae2,53,56),(0xc145a,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(251,![9,-4,35,-10,-21,7,40,7,-2,14,-34,7,-24]),(439,![18,23,-8,0,22,16,-22,-6,28,-26,-40,-3,-24]),(454,![23,-17,-7,-1,-8,8,-30,31,3,40,10,-37,-31]),(34,![24,-17,14,-10,-7,9,-40,-23,-28,12,-10,38,8])]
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
theorem conclusion : AffineWireTree.Solves t493 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N493

namespace W113Vega13.C08.N494
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t494
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t494.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5dd5870,0x110100201100,[.raw 2 0x35dff5f 26 0x13502012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x8591305,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f020133012e012d020b08]⟩,⟨2,0xc29689,0x10110200110,[.raw 2 0x3dd7fd7 12 0x133012f012d06012e020b04]⟩,⟨2,0x3c5b7d4,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020604013102]⟩,⟨2,0x208f60b,0x1110010000211,[.raw 2 0x15f7ff5 10 0x12c020b040137020604]⟩,⟨2,0x9f09469,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13102012d020604]⟩,⟨2,0x153b5e7,0x110100200110,[.raw 2 0x35dffd7 12 0x1350133012d06012e020704]⟩,⟨2,0x11ba1f1,0x1010010000211,[.raw 2 0x1df7ff5 10 0x12c020137020b020606]⟩,⟨2,0x8012692,0x1000210100110,[.raw 2 0x1ff77d7 11 0x134021936012b01261907]⟩,⟨2,0x30d2418,0x110110200110,[.raw 2 0x35d7fd7 21 0xa350534052d021e021d02190218020d0a11012e02]⟩,⟨2,0x6063b79,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013502]⟩,⟨2,0x124e203,0x1001011211001,[.raw 2 0x1f75d7d 12 0x12e02070401350133012d06]⟩,⟨2,0x2d96c5d,0x110010000112,[.raw 2 0x35f7fd7 34 0x12d0206eb3306d23206eb2e242b01281e2102f217141502f21402fc120a1115a517]⟩,⟨2,0x560595f,0x110010000211,[.raw 2 0x35f7ff5 29 0x12d022837323319321930322e282c012604210e18041514111e067d19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t494.length) := [(0x5102e,0,0),(0xa1cc2,0,1),(0xa1312,0,2),(0xa1742,0,3),(0xa17fa,0,4),(0xa1977,0,5),(0xa1903,0,6),(0xa17c8,0,7),(0xa10ad,0,8),(0xa1548,0,9),(0xa1186,0,10),(0xa1734,0,11),(0xa1ba8,0,12),(0x50f39,1,1),(0xa14b6,1,2),(0xa1850,1,3),(0xa1834,1,4),(0xa19ef,1,5),(0xa20b5,1,6),(0xa1a74,1,7),(0xa153b,1,8),(0xa134e,1,9),(0xa0f9a,1,10),(0xa1596,1,11),(0xa18e8,1,12),(0x50d1b,2,2),(0xa1736,2,3),(0xa17d2,2,4),(0xa14c5,2,5),(0xa18ed,2,6),(0xa182a,2,7),(0xa1bbf,2,8),(0xa18aa,2,9),(0xa1daa,2,10),(0xa1802,2,11),(0xa12a8,2,12),(0x1fcc2047,3,3),(0xa16d4,3,4),(0xa1838,3,5),(0xa190b,3,6),(0xa1939,3,7),(0xa1839,3,8),(0xa17d8,3,9),(0xa170a,3,10),(0xa16f6,3,11),(0xa1839,3,12),(0xa8bc85d,3,13),(0x3322c146,3,24),(0x6e7f489,3,29),(0x572ac4ae,3,36),(0x2b2753b,3,38),(0x6ac196,3,43),(0x108972bf2,3,44),(0x252ec77f,3,47),(0x2863addd,3,48),(0x5def96f,3,51),(0x50b53,4,4),(0xa172c,4,5),(0xa1a63,4,6),(0xa19b0,4,7),(0xa14c2,4,8),(0xa17c2,4,9),(0xa1890,4,10),(0xa16d8,4,11),(0xa1664,4,12),(0x50bd9,5,5),(0xa195a,5,6),(0xa17d5,5,7),(0xa1606,5,8),(0xa194f,5,9),(0xa16ff,5,10),(0xa1939,5,11),(0xa19d3,5,12),(0x509e2,6,6),(0xa1391,6,7),(0xa19ce,6,8),(0xa1265,6,9),(0xa0d65,6,10),(0xa1b4b,6,11),(0xa203d,6,12),(0x50aa2,7,7),(0xa18fd,7,8),(0xa162e,7,9),(0xa145a,7,10),(0xa1966,7,11),(0xa1d0a,7,12),(0xc8d0a90f,7,44),(0x50dd6,8,8),(0xa190b,8,9),(0xa1da9,8,10),(0xa1895,8,11),(0xa13b3,8,12),(0x50cda,9,9),(0xa19da,9,10),(0xa173a,9,11),(0xa1816,9,12),(0x50e61,10,10),(0xa1758,10,11),(0xa14ce,10,12),(0x50a99,11,11),(0xa147a,11,12),(0x13b5eb58,11,44),(0x19d64904,11,45),(0x50ba6,12,12),(0x3e65191f,12,45),(0x15ed2512,13,44),(0x104f4269,13,46),(0xa769487,13,52),(0x35bf6656,13,55),(0x4d0be61,14,35),(0x3092296,14,45),(0x3c3dea3,14,51),(0x54d6aa28,24,35),(0x13b8f5,24,43),(0x1937c19c,24,51),(0x1c3c049a,24,53),(0x1ba80430,24,55),(0xc03d0ca,25,44),(0x224885e,25,52),(0x1289b3c,29,48),(0x318bd0e,29,50),(0xa72ea81,29,53),(0xf83949a,32,54),(0x5a793e8,35,44),(0x165e434e,35,48),(0x3a555256,35,50),(0x251f53e9,35,52),(0x38fac675,36,55),(0x10bce657,37,44),(0x119556e,38,44),(0x244d8c9,38,53),(0x43abb3,38,55),(22413,40,43),(0x13373ae,43,47),(0x2055680,43,50),(0xd5f7db,43,52),(0x5b5a4a,43,53),(0xa8ab13,43,54),(0x58e2798e,44,45),(0x332acb06,44,48),(0x55bbf2c9,44,52),(0x149ead4c,45,46),(0x104a6b4c,45,51),(0x4eca5c4,45,52),(0x340293cb,45,53),(0x3102c538,45,54),(0x38c3eb5,46,48),(0x189a1d4c,48,51),(0x4826ee51,48,53),(0xba88116,50,51),(0x6b57abc,51,52),(0x1106b234,52,55),(0x33c8efa4,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x14c47b6,![0,2,0,0,1,-1,-4,-3,1,1,-1,3,3]),(75509,![4,-25,-3,2,-7,10,40,30,-10,-15,8,-32,-25]),(0x552f6,![1,32,-8,2,-26,30,12,31,-34,14,-40,24,6]),(0x325dd,![5,-33,-20,3,-1,0,-22,7,21,-14,40,-20,-24]),(0x615f2,![34,4,-20,8,4,2,40,31,-12,-37,-17,-29,-3]),(0x55a69,![31,-14,-12,-40,13,-2,2,-27,-14,-7,-2,22,-9]),(0x30a6bb1,![0,2,1,-2,-4,-2,1,2,-1,-2,4,3,-1]),(0xca747,![24,6,-22,-5,-19,1,40,25,-5,14,-7,-24,-30]),(0x10f795,![11,-40,-9,-1,-5,1,-32,-3,7,10,29,-19,-22]),(0xb11fb,![40,-6,-28,-2,22,18,-23,-2,-34,6,-33,-10,30]),(0xd90ed,![25,-6,-14,-1,1,-9,12,-18,-10,-19,14,40,-13]),(0xec494,![30,40,-21,2,-16,12,28,5,-15,0,-36,-1,7]),(0x13b333f,![3,-4,-2,1,-1,1,1,2,-3,-2,2,-2,-1]),(0x33b5f,![15,-11,4,-2,16,19,-40,-12,3,-9,-34,-19,13])]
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
theorem conclusion : AffineWireTree.Solves t494 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N494

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve494 : AffineWireTree.Solves t494 goal := N494.conclusion
theorem solve493 : AffineWireTree.Solves t493 goal := N493.conclusion
theorem solve492 : AffineWireTree.Solves t492 goal := N492.conclusion
theorem solve491 : AffineWireTree.Solves t491 goal := AffineWireTree.combine t491 l491 goal solve492 solve493
theorem solve490 : AffineWireTree.Solves t490 goal := AffineWireTree.combine t490 l490 goal solve491 solve494
theorem solve489 : AffineWireTree.Solves t489 goal := N489.conclusion
theorem solve488 : AffineWireTree.Solves t488 goal := N488.conclusion
theorem solve487 : AffineWireTree.Solves t487 goal := N487.conclusion
theorem solve486 : AffineWireTree.Solves t486 goal := AffineWireTree.combine t486 l486 goal solve487 solve488
theorem solve485 : AffineWireTree.Solves t485 goal := AffineWireTree.combine t485 l485 goal solve486 solve489
theorem solve484 : AffineWireTree.Solves t484 goal := AffineWireTree.combine t484 l484 goal solve485 solve490
theorem solve483 : AffineWireTree.Solves t483 goal := N483.conclusion
theorem solve482 : AffineWireTree.Solves t482 goal := N482.conclusion
theorem solve481 : AffineWireTree.Solves t481 goal := N481.conclusion
theorem solve480 : AffineWireTree.Solves t480 goal := N480.conclusion
theorem solve479 : AffineWireTree.Solves t479 goal := N479.conclusion
theorem solve478 : AffineWireTree.Solves t478 goal := AffineWireTree.combine t478 l478 goal solve479 solve480
theorem solve477 : AffineWireTree.Solves t477 goal := AffineWireTree.combine t477 l477 goal solve478 solve481
theorem solve476 : AffineWireTree.Solves t476 goal := N476.conclusion
theorem solve475 : AffineWireTree.Solves t475 goal := N475.conclusion
theorem solve474 : AffineWireTree.Solves t474 goal := N474.conclusion
theorem solve473 : AffineWireTree.Solves t473 goal := AffineWireTree.combine t473 l473 goal solve474 solve475
theorem solve472 : AffineWireTree.Solves t472 goal := AffineWireTree.combine t472 l472 goal solve473 solve476
theorem solve471 : AffineWireTree.Solves t471 goal := AffineWireTree.combine t471 l471 goal solve472 solve477
theorem solve470 : AffineWireTree.Solves t470 goal := AffineWireTree.combine t470 l470 goal solve471 solve482
theorem solve469 : AffineWireTree.Solves t469 goal := AffineWireTree.combine t469 l469 goal solve470 solve483
theorem solve468 : AffineWireTree.Solves t468 goal := N468.conclusion
theorem solve467 : AffineWireTree.Solves t467 goal := AffineWireTree.combine t467 l467 goal solve468 solve469
theorem solve466 : AffineWireTree.Solves t466 goal := N466.conclusion
theorem solve465 : AffineWireTree.Solves t465 goal := N465.conclusion
theorem solve464 : AffineWireTree.Solves t464 goal := AffineWireTree.combine t464 l464 goal solve465 solve466
theorem solve463 : AffineWireTree.Solves t463 goal := AffineWireTree.combine t463 l463 goal solve464 solve467
theorem solve462 : AffineWireTree.Solves t462 goal := N462.conclusion
theorem solve461 : AffineWireTree.Solves t461 goal := AffineWireTree.combine t461 l461 goal solve462 solve463
theorem solve460 : AffineWireTree.Solves t460 goal := N460.conclusion
theorem solve459 : AffineWireTree.Solves t459 goal := N459.conclusion
theorem solve458 : AffineWireTree.Solves t458 goal := N458.conclusion
theorem solve457 : AffineWireTree.Solves t457 goal := N457.conclusion
theorem solve456 : AffineWireTree.Solves t456 goal := AffineWireTree.combine t456 l456 goal solve457 solve458
theorem solve455 : AffineWireTree.Solves t455 goal := AffineWireTree.combine t455 l455 goal solve456 solve459
theorem solve454 : AffineWireTree.Solves t454 goal := N454.conclusion
theorem solve453 : AffineWireTree.Solves t453 goal := AffineWireTree.combine t453 l453 goal solve454 solve455
theorem solve452 : AffineWireTree.Solves t452 goal := N452.conclusion
theorem solve451 : AffineWireTree.Solves t451 goal := AffineWireTree.combine t451 l451 goal solve452 solve453
theorem solve450 : AffineWireTree.Solves t450 goal := AffineWireTree.combine t450 l450 goal solve451 solve460
theorem solve449 : AffineWireTree.Solves t449 goal := AffineWireTree.combine t449 l449 goal solve450 solve461
theorem solve448 : AffineWireTree.Solves t448 goal := AffineWireTree.combine t448 l448 goal solve449 solve484
theorem solve447 : AffineWireTree.Solves t447 goal := N447.conclusion
theorem solve446 : AffineWireTree.Solves t446 goal := N446.conclusion
theorem solve445 : AffineWireTree.Solves t445 goal := AffineWireTree.combine t445 l445 goal solve446 solve447
theorem solve444 : AffineWireTree.Solves t444 goal := N444.conclusion
theorem solve443 : AffineWireTree.Solves t443 goal := N443.conclusion
theorem solve442 : AffineWireTree.Solves t442 goal := AffineWireTree.combine t442 l442 goal solve443 solve444
theorem solve441 : AffineWireTree.Solves t441 goal := AffineWireTree.combine t441 l441 goal solve442 solve445
theorem solve440 : AffineWireTree.Solves t440 goal := AffineWireTree.combine t440 l440 goal solve441 solve448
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
    have v2 : Valid t2 x := by
      refine push_valid 38 t1 ⟨l1, false⟩ x v1 ?_
      change 0 ≤ evalLinear l1 x
      rw [e1]
      exact hpos 3207 (by decide)
    have e2 : evalLinear l2 x = signedMass w 3462 := eval_mask w 3462 l2 (by decide +kernel)
    have v306 : Valid t306 x := by
      refine push_valid 38 t2 ⟨negLinear l2, true⟩ x v2 ?_
      change 0 < evalLinear (negLinear l2) x
      rw [evalLinear_neg, e2]
      exact neg_pos.mpr (hneg 3462 (by decide))
    have e306 : evalLinear l306 x = signedMass w 6739 := eval_mask w 6739 l306 (by decide +kernel)
    have v328 : Valid t328 x := by
      refine push_valid 38 t306 ⟨negLinear l306, true⟩ x v306 ?_
      change 0 < evalLinear (negLinear l306) x
      rw [evalLinear_neg, e306]
      exact neg_pos.mpr (hneg 6739 (by decide))
    have e328 : evalLinear l328 x = signedMass w 3534 := eval_mask w 3534 l328 (by decide +kernel)
    have v329 : Valid t329 x := by
      refine push_valid 38 t328 ⟨l328, false⟩ x v328 ?_
      change 0 ≤ evalLinear l328 x
      rw [e328]
      exact hpos 3534 (by decide)
    have e329 : evalLinear l329 x = signedMass w 3267 := eval_mask w 3267 l329 (by decide +kernel)
    have v359 : Valid t359 x := by
      refine push_valid 38 t329 ⟨negLinear l329, true⟩ x v329 ?_
      change 0 < evalLinear (negLinear l329) x
      rw [evalLinear_neg, e329]
      exact neg_pos.mpr (hneg 3267 (by decide))
    have e359 : evalLinear l359 x = signedMass w 3405 := eval_mask w 3405 l359 (by decide +kernel)
    have v360 : Valid t360 x := by
      refine push_valid 38 t359 ⟨l359, false⟩ x v359 ?_
      change 0 ≤ evalLinear l359 x
      rw [e359]
      exact hpos 3405 (by decide)
    have e360 : evalLinear l360 x = signedMass w 3213 := eval_mask w 3213 l360 (by decide +kernel)
    have v440 : Valid t440 x := by
      refine push_valid 38 t360 ⟨negLinear l360, true⟩ x v360 ?_
      change 0 < evalLinear (negLinear l360) x
      rw [evalLinear_neg, e360]
      exact neg_pos.mpr (hneg 3213 (by decide))
    exact solve440 x (fun j => hw.nonneg _) (weights_mass w hw) v440
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
