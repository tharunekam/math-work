import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1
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
def t10833 := AffineClosure.negative t8833 l8833
def l10833 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t11409 := AffineClosure.negative t10833 l10833
def l11409 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t11551 := AffineClosure.negative t11409 l11409
def l11551 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11569 := AffineClosure.negative t11551 l11551
def l11569 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11570 := AffineClosure.positive t11569 l11569
def l11570 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t11571 := AffineClosure.positive t11570 l11570
def l11571 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t11572 := AffineClosure.positive t11571 l11571
def l11572 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t11573 := AffineClosure.positive t11572 l11572
def t11574 := AffineClosure.negative t11572 l11572
def l11574 : Linear 13 := ![-1,1,-1,-1,1,-1,1,1,-1,1,1,1,-1]
def t11575 := AffineClosure.positive t11574 l11574
def l11575 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t11576 := AffineClosure.positive t11575 l11575
def l11576 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11577 := AffineClosure.positive t11576 l11576
def t11578 := AffineClosure.negative t11576 l11576
def t11579 := AffineClosure.negative t11575 l11575
def l11579 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t11580 := AffineClosure.positive t11579 l11579
def l11580 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11581 := AffineClosure.positive t11580 l11580
def t11582 := AffineClosure.negative t11580 l11580
def t11583 := AffineClosure.negative t11579 l11579
def l11583 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,1,1]
def t11584 := AffineClosure.positive t11583 l11583
def t11585 := AffineClosure.negative t11583 l11583
def t11586 := AffineClosure.negative t11574 l11574
def l11586 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,1,1]
def t11587 := AffineClosure.positive t11586 l11586
def l11587 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,1,1]
def t11588 := AffineClosure.positive t11587 l11587
def t11589 := AffineClosure.negative t11587 l11587
def l11589 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t11590 := AffineClosure.positive t11589 l11589
def t11591 := AffineClosure.negative t11589 l11589
def t11592 := AffineClosure.negative t11586 l11586
def l11592 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,1,1]
def t11593 := AffineClosure.positive t11592 l11592
def t11594 := AffineClosure.negative t11592 l11592
def t11595 := AffineClosure.negative t11571 l11571
def l11595 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t11596 := AffineClosure.positive t11595 l11595
def t11597 := AffineClosure.negative t11595 l11595
def l11597 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t11598 := AffineClosure.positive t11597 l11597
def l11598 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,-1,-1,1]
def t11599 := AffineClosure.positive t11598 l11598
def t11600 := AffineClosure.negative t11598 l11598
def l11600 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t11601 := AffineClosure.positive t11600 l11600
def t11602 := AffineClosure.negative t11600 l11600
def t11603 := AffineClosure.negative t11597 l11597
def l11603 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t11604 := AffineClosure.positive t11603 l11603
def l11604 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t11605 := AffineClosure.positive t11604 l11604
def t11606 := AffineClosure.negative t11604 l11604
def t11607 := AffineClosure.negative t11603 l11603
def t11608 := AffineClosure.negative t11570 l11570
def l11608 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11609 := AffineClosure.positive t11608 l11608
def t11610 := AffineClosure.negative t11608 l11608
def l11610 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t11611 := AffineClosure.positive t11610 l11610
def t11612 := AffineClosure.negative t11610 l11610
def l11612 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,-1,1,-1,1]
def t11613 := AffineClosure.positive t11612 l11612
def l11613 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,1,-1,1,1]
def t11614 := AffineClosure.positive t11613 l11613
def l11614 : Linear 13 := ![1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t11615 := AffineClosure.positive t11614 l11614
def t11616 := AffineClosure.negative t11614 l11614
def l11616 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,1,1]
def t11617 := AffineClosure.positive t11616 l11616
def l11617 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t11618 := AffineClosure.positive t11617 l11617
def t11619 := AffineClosure.negative t11617 l11617
def t11620 := AffineClosure.negative t11616 l11616
def l11620 : Linear 13 := ![-1,-1,1,1,1,-1,1,1,1,-1,1,1,-1]
def t11621 := AffineClosure.positive t11620 l11620
def t11622 := AffineClosure.negative t11620 l11620
def t11623 := AffineClosure.negative t11613 l11613
def l11623 : Linear 13 := ![1,-1,1,-1,1,1,-1,1,-1,1,-1,1,1]
def t11624 := AffineClosure.positive t11623 l11623
def t11625 := AffineClosure.negative t11623 l11623
def t11626 := AffineClosure.negative t11612 l11612
def l11626 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t11627 := AffineClosure.positive t11626 l11626
def t11628 := AffineClosure.negative t11626 l11626
def l11628 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,1]
def t11629 := AffineClosure.positive t11628 l11628
def t11630 := AffineClosure.negative t11628 l11628
def l11630 : Linear 13 := ![1,1,1,-1,1,-1,1,1,-1,-1,1,1,-1]
def t11631 := AffineClosure.positive t11630 l11630
def t11632 := AffineClosure.negative t11630 l11630
def l11632 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,1,1]
def t11633 := AffineClosure.positive t11632 l11632
def l11633 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,1,-1]
def t11634 := AffineClosure.positive t11633 l11633
def t11635 := AffineClosure.negative t11633 l11633
def t11636 := AffineClosure.negative t11632 l11632
def l11636 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t11637 := AffineClosure.positive t11636 l11636
def t11638 := AffineClosure.negative t11636 l11636
end W113Vega13.C00

namespace W113Vega13.C00.N11573
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11573
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11573.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x27ae1,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x1d2c2,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013002]⟩,⟨2,0x33ca9,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x54977,0x110201000110,[.raw 2 0x35fdfd7 12 0x12d0201310130012e020708]⟩,⟨2,4620,0x110211000011,[.raw 2 0x35f5ff5 10 0x130022404012e020204]⟩,⟨2,1349,0x110201000111,[.raw 2 0x35fdfd5 12 0x1310130012d06012e020704]⟩,⟨2,64779,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,44106,0x1001200111100,[.raw 2 0x1f7f55f 10 0x12e0202040130022404]⟩,⟨2,44503,0x1001210111001,[.raw 2 0x1f7757d 12 0x1310130012e020708012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11573.length) := [(12046,0,0),(23532,0,1),(24503,0,2),(23511,0,3),(23597,0,4),(24351,0,5),(22885,0,6),(24599,0,7),(24355,0,8),(24037,0,9),(24238,0,10),(23636,0,11),(22912,0,12),(12495,1,1),(23349,1,2),(23065,1,3),(24313,1,4),(23304,1,5),(23823,1,6),(23267,1,7),(23302,1,8),(23349,1,9),(24270,1,10),(24808,1,11),(24998,1,12),(0x1d2543,1,35),(0x131328,1,47),(12203,2,2),(23978,2,3),(23702,2,4),(24389,2,5),(23660,2,6),(24256,2,7),(24367,2,8),(24358,2,9),(23549,2,10),(23655,2,11),(22867,2,12),(0x12a43a,2,36),(0x1504a3,2,44),(0x318a4,2,51),(13050,3,3),(0x511fa,3,4),(23909,3,5),(25745,3,6),(23677,3,7),(23895,3,8),(24624,3,9),(22573,3,10),(22869,3,11),(24088,3,12),(0xd6077,3,13),(0x5c869,3,29),(0xc5a9d,3,47),(0xa6501,3,49),(12033,4,4),(23730,4,5),(23403,4,6),(23910,4,7),(23710,4,8),(23505,4,9),(24447,4,10),(24187,4,11),(24279,4,12),(66648,4,18),(0x1f2f2d,4,36),(65407,4,40),(72258,4,44),(0x2ce02c,4,48),(0x92837,4,52),(12191,5,5),(23471,5,6),(24366,5,7),(24379,5,8),(24167,5,9),(23836,5,10),(23560,5,11),(22910,5,12),(12852,6,6),(23344,6,7),(23469,6,8),(24266,6,9),(22803,6,10),(23307,6,11),(24973,6,12),(12212,7,7),(24385,7,8),(24054,7,9),(24116,7,10),(23622,7,11),(22849,7,12),(12191,8,8),(24220,8,9),(23849,8,10),(23565,8,11),(22919,8,12),(12174,9,9),(23288,9,10),(23472,9,11),(23261,9,12),(12531,10,10),(24354,10,11),(23939,10,12),(12334,11,11),(24511,11,12),(12983,12,12),(0x2c11b6,12,35),(23225,13,33),(0x5085f,13,35),(0x24368,13,36),(7272,13,44),(0x2a4eb,13,46),(0x7e67d,14,34),(74914,14,35),(0x3f728,14,50),(0x19036,14,51),(49670,17,34),(77886,17,46),(0x3a76b,19,35),(0x50c4b,21,35),(0x1c274,22,35),(0x134c88,24,34),(0x39fcc,24,44),(0x49a53,24,49),(0x32758,25,29),(0x1b076,25,32),(29795,25,33),(0xebce5,25,35),(0xb70ae,25,44),(44000,25,46),(852,26,40),(0x6d76a,26,47),(0x5c86d,26,50),(75664,29,36),(0x42872,29,48),(0x24d12,29,52),(0xf9296,32,35),(0x1f277c,32,36),(0x7a99d,32,44),(0xf9bb7,32,46),(0xa2c9d,32,48),(0x74591,32,52),(0x7aafc,33,35),(0xb119d,33,45),(0x27146,33,47),(0xeff53,33,50),(0x105c39,34,47),(0x38144d,34,52),(0x27e32f,35,45),(0x557494,35,50),(0x2978e,35,51),(67552,40,49),(0x155317,44,52),(0xe3543,45,47),(79680,46,47),(0xa02d3,46,49),(0xf36ba,46,50),(0x39992,47,47),(0x1d1cca,47,50),(0x30944,47,51),(0x6581b,49,49),(0x59671,49,50),(0x6a686,49,51),(0xddf7d,50,50),(0x63afc,51,51),(0x223b8,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1003,![24,-13,16,-27,1,18,-39,22,18,2,16,-1,-40]),(503,![2,-24,-25,15,12,-2,3,18,-2,-18,40,-30,10]),(7870,![0,3,-2,-4,2,-1,-2,-1,-1,-2,3,3,2]),(775,![5,-30,16,40,-17,13,22,9,13,22,-27,-27,-24]),(399,![40,-9,-16,-4,24,2,21,-16,2,-1,-7,12,-6]),(16903,![4,0,0,2,-1,-1,-3,3,-1,1,-2,1,4])]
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
theorem conclusion : AffineWireTree.Solves t11573 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11573

namespace W113Vega13.C00.N11577
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11577
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11577.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1ab189eb6be7c7e2d5ae28,0x1001010111200,[.raw 2 0x1f7757f 10 0x1370201310130012d06]⟩,⟨2,0x1397ce5ae2aebb8eca008,0x1001010111201,[.raw 2 0x1f7757d 10 0x1370131013006012d02]⟩,⟨2,0x6237f78c6de7433e2a4a0,0x110211000111,[.raw 2 0x35f5fd5 12 0x1310130012d020708012e02]⟩,⟨2,0x48557701cbfc601f8fcce,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0xc9103ece821a6a7e6790a,0x110201000110,[.raw 2 0x35fdfd7 12 0x12d0201310130012e020708]⟩,⟨2,0x19360f0c21dba7b4a912ee,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404013002]⟩,⟨2,0x193cde16704652bf1a0b4,0x2110010001110,[.raw 2 0x35f7f57 23 0x136020a340a310a30052f0220021902170212020e0f13]⟩,⟨2,0x4bf1fc122ee0670aa7c34,0x110101000211,[.raw 2 0x35ddff5 10 0x1310130012d06013702]⟩,⟨2,0x8ff0a408153148c67d80c,0x1001200111000,[.raw 2 0x1f7f57f 12 0x12e0201310130012d020708]⟩,⟨2,0x39628635f3a8f803e8036,0x1001210111001,[.raw 2 0x1f7757d 12 0x1310130012e020708012d02]⟩,⟨2,0xf4dd3436f09cd4eed21c,0x110211000011,[.raw 2 0x35f5ff5 19 0x130022404013701320131012f012e0409030d]⟩,⟨2,0x18e92016487aef8fbcc4e,0x110121000011,[.raw 2 0x35ddff5 8 0x130022404013702]⟩,⟨2,0x4cd87d05526423315cc76,0x112101000011,[.raw 2 0x35ddff5 12 0x1310230012e012d08013702]⟩,⟨2,0x524450b5519b83744fae8,0x111201000011,[.raw 2 0x357dff5 14 0x1310230012e012d080137022404]⟩,⟨2,0xf2df7dc32b7fd2012110,0x11011200011,[.raw 2 0x3d75ff5 25 0x53119300f2f052c1423142202200219021804171415013202]⟩,⟨2,0x1d0941a1f767524f890bc,0x1100100111200,[.raw 2 0x17df57f 12 0x13202013701310230012f08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11577.length) := [(0x10e0627cfc53f8e0127d1c,13,18),(0x4db4c918a607c81bab58f4,13,35),(0x3687645a43d6ae6cccac7a,13,44),(0x38e24777f32d99fca0718e,13,46),(0xad3f276c35502def1207a,13,54),(0x64d992af1c6cfbf82be0,14,48),(0x19327decea77fc467cb464,14,54),(0x5b694d62726178273edb8,16,32),(0x17e48905ff13d3b0daa3aa,16,49),(0x13ad55ad8437992ecf246,17,50),(0x123bee5f26adfe1d3ea4fa,17,52),(0x13d6ea45a40ef6b11958a,17,54),(0x1120bceedcbb0d9e98a0a0,18,25),(0x270845f87c7645d855400,18,32),(0x3838819f796058718b30a,19,50),(0x147e188c32ed7fabf41e9c,22,36),(0x4cfa455adf3f867f7ff38,22,49),(0x1b3376ccaff78d302271d4,24,24),(0x817a7b6d6ff1e569b290,24,40),(0xe463d40d20716b0d9749e,24,44),(0x1e86ab2d888d988f8d7be,24,46),(0x3b9b01704eb8caa1478a86,24,52),(0x586eb7a80f4edb936586c,25,25),(0x181bf0fba3beb4ff642314,25,32),(0x1a221a3676ec5470f79914,25,33),(0x2466759b2f6e2ee50d3f66,25,44),(0x254fa170cf90a36b2b5e8a,25,46),(0x9ec518a6dfe02d66461f0,25,47),(0xcb3a18c8d4267a5abe0c6,25,53),(0xdeefdf3f1cb201033127a,25,54),(0x79df3c859d020088a7734c,26,35),(0x178cc322d7c9f33eae29de,26,54),(0xddbbf33ce63a923b1e4d4,27,34),(0x2aad6633552ae4a27a6b10,27,35),(0x6d3b973f5c61db43274d2,28,49),(0x8c3f4dba4374cd1beb982,29,52),(0xb1b98c6f4c146a9b1816e,30,47),(0x19ec34f6a6e6161e58e6f0,30,54),(0x14a9f97e63b6a63178db4c,31,31),(0x17ec82a9be26695d7c54d0,31,32),(0x2df2136bb716ed209419e,31,40),(0x1baafcd69e71cb0993e3a,31,42),(0x1b9e6530ad3b17dfd3c50a,31,47),(0x264329f01818ffdd06e5a0,32,33),(0xf43bdce42105ed05fb4e,32,40),(0x616b1a551750511a8aebc,32,44),(0x682b3f820b8d436e5529fa,32,46),(0x16834c28ba9cf234e7db82,32,54),(0x35a7caa97710ceaa2f1f14,33,35),(0xb30a586fd59929ce55d60,33,36),(0xe777e338f32799fe98f6,33,40),(0xf6424f90e6e1d454ef24e,33,46),(0x9ed9988613320182758ae,33,49),(0x186f242cff706bdb4a864a,33,50),(0x341b24e2390e140521a956,33,52),(0x50cab772cd1d8dc2e0323a,33,54),(0x11602dd31a02c81681d798,35,38),(0x6118185e6001b173d6b70,35,39),(0xaae16bac83393dc01554a,35,41),(0x7115a0d834f272fbed3c4,35,42),(0x30eec4cbf5b5e37d23bec,36,38),(0x3a733de6435d876f96253,38,48),(0x9f8285ffcb98341fcf904,38,52),(0x37af2fc94a2b379ab1013,38,54),(0xd730c9d6fcdb171111fe,39,47),(0x158a491883e17c621dcdc,39,50),(0x172596b8e51d8f66427f,40,40),(0x2ba1db7438bf841c62420,40,49),(0x29528c610a53726241f37,40,55),(0x2ed1fdaa8f3bf6d922d50,41,47),(0xfadb2d94aca626ae0279,41,49),(0x55cacb1b3b031ed2ed6c6,42,48),(0x42f6c8873e0ee9e354a6b1,44,55),(0xe8c71b0dda28e09ee4470,49,49),(0x70ee66fb2dca9b14b86c8,54,54)]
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
theorem conclusion : AffineWireTree.Solves t11577 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11577

namespace W113Vega13.C00.N11578
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11578
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11578.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xa7e82a9fc478e,0x1001010111120,[.raw 2 0x1f7755f 31 0x143623350f32142f142e01270a230420021e281a061908180211691b013702]⟩,⟨2,0xb1e517d9761fa,0x110201000111,[.raw 2 0x35fdfd5 12 0x1310130012d06012e020704]⟩,⟨2,0xe4330b7ca380,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x5dbbbd344b28e,0x121011000011,[.raw 2 0x3775ff5 34 0x130022d36018c3401a531782f782c01260a235c200a1a08191a16260f1c0d02b11b]⟩,⟨2,0x8cd0585f4c5ee,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x42a09f45d52b0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013002]⟩,⟨2,0x987f8faec3dd8,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x1e5be74f50810,0x1001210111001,[.raw 2 0x1f7757d 12 0x1310130012e020708012d02]⟩,⟨2,0x50dea092fd8ce,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020130020204]⟩,⟨2,0x8229c1206120,0x110211001110,[.raw 2 0x35f5f57 29 0xa360a35052f052e052d0a1f041e021802170211231501340131013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11578.length) := [(0x5413a848209358,2,47),(0x18689024c65e83e,2,55),(0x1610ab94a49b54,3,13),(0xab8b8bd475dcc,3,24),(0x7a1232a5f7350,4,18),(0x1d4fb7b0dca58,7,40),(0x12e417c60b1894,7,44),(0x5f6b2780e311b6,7,47),(0x3db35cee421d0,13,13),(0x95478e886c7c,13,18),(0x2934a7e37f9c,13,40),(0x1245ee25f52cae,13,44),(0x4c0bef9ca5f76,13,48),(0x5b1f55defe3a2c,14,35),(0x10d0bb41a01d78,14,50),(0xf7a56cb9b8506,14,52),(0x3f951a63b4696c,15,35),(0x6ac4784d0b834,16,32),(0xdb0b6bcb90380,17,25),(0x18fc47f9ef1676,17,54),(0x989708cc0bdd8,18,32),(0x176caa08997b3c,18,49),(0xde87cb5c53a0,22,32),(0xf39fb86aef7c,22,49),(0x4caa08ed7956c,22,54),(0x38ac0a1cc5d90,23,32),(0x5697f4f8ecbe,23,40),(0x4e0c896a4dea6,23,54),(0x1bb18afd515d88,24,24),(0x4ad4c648da8684,24,35),(0x13bf062d39026,24,38),(0x5c979e1b060a,24,40),(0x6a5d79d056e98,25,32),(0xe304305ed2660,25,33),(0x6ced4f22a0f714,25,35),(0x21f8842750544a,25,44),(0x1b01045d53b1f0,25,46),(0x4144b07e3476,25,47),(0x2be943a80b7ce,25,52),(0xd74434fd66398,26,32),(0x2bf6ec68d2491c,26,35),(0x1279e1be363d6,26,47),(0x3b9c3fc457586,26,49),(0x1279e1be363d6,26,50),(0x2093858c7034ea,26,54),(0x210df94d668954,27,35),(0x41f42f8fadc60,29,53),(0x13f062d930ef4,30,32),(0x8d255c7a18216,30,49),(0x4ebd11b17ce9c,31,35),(0xd6dd4de05bea4,31,47),(0x81ca703725d84,31,49),(0xfa950e8e6807e,31,51),(0x17fcd95e5a4c8,31,54),(0x141a1aecdbd230,32,32),(0x15ab45e37b098c,32,44),(0x36e0762dae50d2,32,46),(0x94286afbd2eec,32,49),(0x26df01eb88b8a8,32,54),(0x2c10e560042040,33,35),(0x58c8e47798602,33,49),(0xd6dd4de05bea4,33,50),(0x121c2bebbb0220,33,52),(0x4970411c1cab8,33,54),(0x512b70c29575e,33,55),(0x1a76ea38f5fd8,35,42),(0x111e32af91c06,38,54),(0xe05a6e690687,40,53),(0x3940c5c469c072,44,49),(0x241ffaa92f5309,44,54),(0x1122bfbf56312,47,53),(0xe5c27e28b6f90,47,54),(0x1a36ba39202dfa,48,48),(0x3e871aa3589e3,48,53),(0xc0f295f7f8ab6,49,49),(0x2ee0b9ec34befc,49,54),(0x2cdf069f9745f3,53,55),(0x19eaf1a1ec1908,54,54)]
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
theorem conclusion : AffineWireTree.Solves t11578 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11578

namespace W113Vega13.C00.N11581
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11581
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11581.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x206ac5aa17d3298ab83fa,0x1001010110201,[.raw 2 0x1f775fd 12 0x1380137013606012d020304]⟩,⟨2,0x15fcc43e724a9d39881dc,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013002]⟩,⟨2,0x259bc0b8f6f0880b37c02,0x1001010111200,[.raw 2 0x1f7757f 10 0x1380201360133012d06]⟩,⟨2,0x1dee8fd93e026ee3859d2,0x1002100111100,[.raw 2 0x1fdf55f 15 0x1380131012e012d0209020b013002]⟩,⟨2,0x5154f2fb8a8fb4677380,0x110201000110,[.raw 2 0x35fdfd7 17 0x12d0201360131012e012c020b0407020d]⟩,⟨2,0x5e62ffe5e142ba5acc62,0x110201000111,[.raw 2 0x35fdfd5 12 0x1360133012d06012e020704]⟩,⟨2,0x28f85ddb9594f91dd921a,0x110201001110,[.raw 2 0x35fdf57 21 0x12d0203040137023602340131012c020b0607030f]⟩,⟨2,0xf88d439ac42cefe56c0e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013002]⟩,⟨2,0x886553dffa18851227c6,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0xf7601f0b57361e10ab84,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13702012e020604]⟩,⟨2,0x14bfa776a65647bf9683e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x3325ba8e098d11efbd54,0x112011000011,[.raw 2 0x35f5ff5 15 0x1300201380131012e012d0209020b]⟩,⟨2,0x17fdf2f2451306f226a42,0x110101000211,[.raw 2 0x35ddff5 10 0x1360133012d06013802]⟩,⟨2,0xfb08299c50ee74c29084,0x110211000011,[.raw 2 0x35f5ff5 17 0x13002240401380131012e012d0209020b]⟩,⟨2,0x1d601b366aa240099b62,0x110211001011,[.raw 2 0x35f5f75 12 0x13002240203060134020204]⟩,⟨2,0x1c10980b500fedc7f780c,0x1110010000112,[.raw 2 0x15f7fd7 8 0x137020136020304]⟩,⟨2,0xb0b775690a2f4f10bc36,0x112101000011,[.raw 2 0x35ddff5 12 0x136012d012c020b08013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11581.length) := [(0x163b479d8a7dba0900bc,13,13),(0x2e12a6ead004053562440,13,25),(0xe996657654dab86b19a0,13,33),(0x7f75924ddf5755ddb923c,13,44),(0x189040b7921fe218ca074,15,44),(0x2d91255d2d1e95e8bf238,16,31),(0x18202957739eaebe7ddec,16,32),(0x3f580eb554b7ff4cf1f00,16,56),(0x3fb653c6e1de9091d1504,17,35),(0x5c20b40f37b40f4d6f846,17,50),(0x1c34bffd4f1bc6412486c,18,25),(0x186dfae6a3ed13732574,18,50),(0x20837b6f1debbe3a50a92,18,53),(0x1674aa908c5750df9c0c0,19,50),(0x78c846a73c49d73c9ba0,20,55),(0x165eb8bb6e73a5ddc143c,22,31),(0x2f922a633fd446a570374,22,55),(0x1571d6690a5abd1f382f4,22,56),(0x1a9ff76393ac6d926194a,23,47),(0x3f12497e550f71b16a02c,24,24),(0x8f25c446239c055b3011c,24,34),(0x12a2db51b40714a4335e,24,40),(0x1b286e9986a95b0ab0b5e,24,44),(0x7a575249c4be261d60c00,24,52),(0x48e4c5cb003d4c6fa9b02,25,44),(0x507483d7824112b41ccd2,25,46),(0xa6ca509e25dead3711ec4,25,47),(0x1252cc21c7240de107ef2c,26,35),(0x48d29bbada6bed41d8c02,27,48),(0x1e569e74aa342bb591054,27,52),(0x2494b2e750a03e29e4f06,27,55),(0x6a7576208aa7425272f3c,28,36),(0x3e257bedfaea3ecea6c56,28,53),(0xe18546b11fc1f834b460,29,32),(0x1058343e3d32d5beb1cb8,29,53),(0x5380958086e48750ba7c0,30,47),(0x93847b8090b428244a88,31,31),(0x9459343c1f14dad0c56,31,39),(0x7cf09b5e51bc941e5388,31,40),(0x16bf2e50ecc574c653c,31,42),(0x59c315e309d0a594550d0,31,47),(0xa2fc047316cd7049d9a8,32,33),(0x82eed57e7cfafaef21412,32,44),(0x11ff24e71dd2a03e0794a,32,46),(0x18437247325a7787c2d58,32,53),(0x13f842667d8d9ad5f30360,33,35),(0x117890d3b72e5f7f9925d4,33,36),(0x8f465f195cb87104264d4,33,46),(0x45076a81ddbabfbb88698,33,50),(0x454d19674c0cbe4ab45f4,33,52),(0x58cc9860a81a9b725e418,33,55),(0x17a41878adf75bf68c962,35,38),(0x11745dbebd857483d3dd8,35,39),(0x37726ef3c9bd27c93bcca,35,41),(0xc7624c789169db78a8c8,36,38),(0x7a9588f94c22b2735830,36,40),(0x10a983e4423979bba937b,38,52),(0x5474ccb8bc581d5a2b04,39,45),(0x50555a10740ddf63e865,39,47),(0x3c61e46d5986a3d6bebf,39,50),(0x190aa092636c485170a7,39,55),(0x253ae113f92212c44d8e,39,56),(0x97ef9190d41f9e2a0f44,40,44),(0x2121d8cd42a7fb9f6bd5,40,49),(0x1a00364384607f080933f,40,54),(0x2e4622952e03d93980cd,40,55),(0x6eef0e4bd2da6a27c480,40,56),(0x71468b2f87dfb959a9f,42,47),(0x2f6fd44a9ab161ae8f01,42,55),(0x9c890607a9e306bc72f0,44,49),(0xeecb29848f016d75ff3b7,44,56),(0x4ba43b0ea6e02d566dc01,47,47),(0x9b95fa8bd549789ba416,52,54),(0x286c31fa31ce45350d2a1,53,53)]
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
theorem conclusion : AffineWireTree.Solves t11581 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11581

namespace W113Vega13.C00.N11582
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11582
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11582.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4f66379a0eb5184,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x3f3c7bfbf0e3cb4,0x110201000111,[.raw 2 0x35fdfd5 12 0x1360133012d06012e020704]⟩,⟨2,0x23a77c8deb0e764,0x110201001111,[.raw 2 0x35fdf55 14 0x1360133012d0203080134020704]⟩,⟨2,0x418bd913dbd3cc8,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x426275ea3c052c0,0x2110011000111,[.raw 2 0x35f5fd5 8 0x137020604012e02]⟩,⟨2,0x22fdb032a77cae0,0x1001010110120,[.raw 2 0x1f775df 23 0x537053505340a2d0a23041a021904180f110138020304]⟩,⟨2,0x186c1048b3c2ec0,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x483df564449e6a4,0x110101001021,[.raw 2 0x35ddf7d 23 0x1380203040537053505340a2d0a23041a021904180f11]⟩,⟨2,0x11f03e42edea50,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13702012e020604]⟩,⟨2,0x193fffedd9dcddc,0x1120010000111,[.raw 2 0x17f7fd5 25 0x1370237361935142f192e4b2c01272820061c081908185f15]⟩,⟨2,0x1173e7defbc1278,0x1001210111001,[.raw 2 0x1f7757d 17 0x1360131012e012c020b0407020d012d02]⟩,⟨2,0x2fb34004e560c94,0x1001210111000,[.raw 2 0x1f7757f 12 0x12e02070401360133012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11582.length) := [(0xcb34bf232e0cda8,2,47),(0x9b547868bdb979fc,2,56),(0x8dfa7d3149a6a10,3,33),(0x36b811c685c30068,6,50),(0x25e8a3c1a8e4950,7,40),(0x4247e832151b270,13,13),(0x1ec9268e8fe1200,14,25),(0xc99ef1f223e4690,14,35),(0x172f0b84ba3e7a70,14,36),(0x87090ca833cc768,14,47),(0xe283bd0ab4ec198,14,50),(0x2e352a0de58d7a4,14,52),(0xae3164f9405cafc,14,53),(0x7787bdf4a1a01d8,15,35),(0x12ff920f1e56c10,16,32),(0x45ff8149252aa4,18,25),(0xcc2ebb4b8316b04,22,53),(0xd662d4efa1b0104,22,55),(0xe121cfd251028,23,40),(0x123ffc7f1e91e2cc,23,44),(0x12d2e67038ad48f8,24,24),(0x4d8e441f93f6ab8,24,35),(0x1340129d95cb0b4,24,44),(0xe81b8f1a16ea290,24,47),(0x63a11a2a95024ac,24,51),(0x23cba1306199918,25,29),(0x2799cec5f367dd44,25,35),(0x7fa081e9042675c,25,44),(0x53d481d9d1a6bda,25,47),(0x61984c7119f6434,25,49),(0xc2cab26ae359270,25,52),(0x126b9869f680f86,25,54),(0x4ac9b472a0bfdde,25,56),(0x276e5045a8f4f618,26,35),(0x6d9dc7941171214,26,47),(0x5432827fef15cc0,26,50),(0x163549e76f65f40,26,53),(0x8406bf5cb7d32e4,26,55),(0x1821b9af33e84880,27,35),(0xa21938906fa9c6,27,53),(0x2e936fefd9244fa,29,53),(0x164da165f5cba80,30,32),(0x105fcf4474fa648,30,55),(0x90c0cc4b22cd768,31,34),(0x4a55c76c51ae680,31,36),(0x1fd2e6e1e1ed38,31,40),(0x11838ae56aeb4974,31,44),(0x10722bb52e71ec9c,31,47),(0x6a943992e34afac,31,52),(0xf00f2287099e978,31,56),(0x84d9918ecb6f3c0,32,34),(0x28102d19c0b80940,32,36),(0xe1f05ca38a59df0,32,44),(0x1c24436e296af34,32,46),(0x6f3627e6ddbf946,32,53),(0x4accb63c027c888,32,56),(0x29673657294c1980,33,35),(0x486095449906fc4,33,46),(0x13d6b0d060b79820,33,50),(0x536c5dd66de92da,33,53),(0xd1f4010d99aa320,33,56),(0x50770565ca7a1f4,35,38),(0x2ff0f8c043879f8,35,42),(0x22e36c8203240e,38,55),(0x3729204057d236,39,55),(0xbbc8ff3e30529c,40,48),(0xa60b5b284fed7e,40,54),(0x14120b8ea5e5bf18,44,55),(0x11b16cc5254f70c6,47,53),(0x3f8c2cb255e4552,47,54),(0xf11e9f18a6c8ebf,48,53),(0x1d21abb133f68532,48,55),(0x8497d07cadaf75a,51,51),(0x13bca4ce889ce7aa,53,54),(0x318a8afbabe3033,53,55),(0x1732ed7654f28c24,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t11582 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11582

namespace W113Vega13.C00.N11584
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11584.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x128fcd96c127294bd249cf2,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x2877836579589154c38790a,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x1bab6886453bc313dff8e58,0x112011000011,[.raw 2 0x35f5ff5 15 0x1300201380131012f012e0209020b]⟩,⟨2,0x96a247e8d68aca15296a90c,0x110201000110,[.raw 2 0x35fdfd7 17 0x12d0201360131012e012c020b0407020d]⟩,⟨2,0x8e05fa6afb42b327b923666,0x1002100111100,[.raw 2 0x1fdf55f 15 0x1380131012f012e0209020b013002]⟩,⟨2,0xb8c63c0143ac37522d817c,0x1020100111100,[.raw 2 0x1fdf55f 32 0x5f342d334b314b2f4b2c01260a2338200a1a08190816140f0a0d01aa1b013002]⟩,⟨2,0x22da7f446c841e58a5c7298,0x1001210111001,[.raw 2 0x1f7757d 17 0x1360131012e012c020b0407020d012d02]⟩,⟨2,0x38c88dfca24e99311dd39c8,0x1001200111100,[.raw 2 0x1f7f55f 17 0x1380131012f012e0209020b0130022404]⟩,⟨2,0x7e06a00c809e65d00616e2,0x110201001110,[.raw 2 0x35fdf57 16 0x1370133012d06013601340133020708]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11584.length) := [(0xb1da91f1141d73de15b7018,4,31),(0x5e99980c82be499fd1fc614,13,35),(0x9d824c8ba0b28d8fc632698,13,44),(0x83577d4c4c648da06a24c82,13,55),(0x24da59a172b4e2f28f5735ec,14,35),(0x1f308ecf65c5d51c463cb84,14,50),(0xe042e701aadc27e4f07e942,14,51),(0x4171322adc06fb4f0cecab0,14,52),(0x201f59069b9efc784ea16cf0,15,35),(0x2d5bf61054ed7f4993d05bc,16,32),(0x328cdc8ea98b44f474bfe3e,16,47),(0x16a0221657b122c2f48cc644,17,35),(0x22e7f2431e4e6da6a845ef2,17,51),(0x645144e6cfac83d5e5ef7e4,18,49),(0x7a8a67dc1fe2441d7a067f8,18,53),(0x1210329c37a9870c4d70fb7c,19,35),(0x50091fc1ed135ea03ac1ff6,23,55),(0x34b9f3916448d865ce74c40,24,24),(0x75259adb0c0ccb32fa4fd90,24,31),(0x7da64c3db330bee6351e778,24,44),(0x1108b23db255aa799f088bc4,24,49),(0x6ef97eb820d3a682b2c8496,24,51),(0x474f3a44689b2b5d9e01bd4,25,32),(0x2b3d4df9c79274c6dbf78c0,25,33),(0x14230ca30a76005fe297756c,25,35),(0xeb3a2565115ebf27545b972,25,44),(0x5512b2fce0c38ae993c4bd0,25,46),(0x1147ace4e278d3a5beb17bdc,25,52),(0x166585accdb6c27ab06eff8,25,53),(0x21879f63033c7dd11fb11d8,26,32),(0x57a2a3ff694335f1b549bac,26,35),(0x817c05c7a93322993acf240,26,47),(0x141d139946b963de46d0844e,26,51),(0x65c8fc0e1164c98fa5c55d2,27,49),(0x1722907ef64f77a10b73dae,28,49),(0xcd19be11a6ae37203af92c,29,33),(0x11e78a15a67fdbbd9f45a130,30,35),(0x4fbea6d8dbeb5bfb633aec8,31,32),(0xcfbbce9bf75ced0abe32b94,31,35),(0x3abe613424492ea345169a,31,49),(0x90a0a7f49b3cbb272b492a6,31,50),(0x4ce24fea2e3c6aaa5a9f00e,31,52),(0xa005f8ef069bf7d541c7080,32,36),(0x13375b403e947f94adba6b14,32,44),(0x12c68a95ca24b8c678d66e6c,32,46),(0x236dc3bb2f5626705648576,32,47),(0x2c668362b74af1fb6bbb2154,33,35),(0x306c3e2d8539ab7fb1a13b70,33,36),(0xb0d4c1b7fe150ae895786a4,33,45),(0x722286e024a8ae6a4fd1b38,33,47),(0x18d34b827be1282a7ed22e12,33,50),(0x3a4f2bc7d0fc2cdac82f6f6,33,52),(0x35ea933e927907dd04146cb6,34,47),(0x1e209f47ebfec12f2a50a52,34,49),(0x11ba01724348a3ca15e89b32,34,56),(0x2bc09f852219f13c10a2ec36,35,50),(0x22f8ee711a9ca9046a26bb9c,35,56),(0x3c8e7a5f3cd10f1e4e4f454c,36,56),(0xab08acc86a665d2d9505e,38,51),(0x227e378485ee86e9449272c,40,49),(0xd914dcd666f59a6572befa8,44,49),(0xd24e663d4add08870a8a139,45,47),(0x135297ed4a49b872c6a6276c,45,53),(0x497fca896c9ce3c92551e804,46,47),(0x2a7dcd6f3e1c73b25e344f27,46,49),(0x4f6a4ed37c364bdb76865e44,46,56),(0x5cdca30a71c5785077b2026,47,47),(0x379749778c62af2e664d6f5d,47,50),(0x90cd6026765108779367e84,47,51),(0x6800163ff9c53460bbce59,47,53),(0x235215073f70367b9897cac6,48,49),(0x3eef4366d9239909e4451b11,48,53),(0x16945bc3f1c4781bbaded80b,50,56),(0x2df7cd7c77bba78b5478f67,51,56),(0x10e7354ab5db5c8148bd121f,52,54),(0x45d8abcceff3c45f28a0e3fa,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xdbf091891aecb84ee3f5a8,![2,-1,2,-2,0,1,-4,2,1,1,1,0,-4]),(0x1f2a6d7e4744e99d016f254,![1,-1,-4,1,3,0,1,1,0,-2,2,1,1]),(0x7961c9f31756b20c41338,![15,-35,17,40,28,9,-26,-25,9,14,-39,19,40]),(0x133ddab1a0c6bbad5e36b30,![3,3,4,4,-3,-3,-3,3,-3,-4,3,4,3]),(0x6f9749a5c6438a6584964,![17,-32,11,-19,-21,22,-22,40,22,-4,7,-2,-25]),(0xbb26bda2514b609a1cf14,![7,-25,-40,12,33,-4,-1,18,-4,8,22,30,6])]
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
theorem conclusion : AffineWireTree.Solves t11584 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11584

namespace W113Vega13.C00.N11585
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11585
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11585.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x26b6cc1ec128238,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0xc0b9cd6b2e60b8,0x110201000111,[.raw 2 0x35fdfd5 12 0x1360133012d06012e020704]⟩,⟨2,0x1c56ce282eafe78,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x770d6054377f60,0x110201000110,[.raw 2 0x35fdfd7 17 0x12d0201360131012e012c020b0407020d]⟩,⟨2,0x102512b50e51cb0,0x1001210111000,[.raw 2 0x1f7757f 12 0x12e02070401360133012d06]⟩,⟨2,0x12226806623b600,0x1001010111120,[.raw 2 0x1f7755f 25 0x53705350a33052e0a2d0a23041a021904180f130138020b04]⟩,⟨2,0xa833e17fd3f3a0,0x110201000011,[.raw 2 0x35fdff5 24 0x138020b04012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11585.length) := [(0x8b128e3aef29bc0,2,11),(0x19f0ac8623e00,2,30),(0x3888b2e7d4b5ee80,2,50),(0x770e3d15974488,2,55),(0x3ff8a1088b178780,2,56),(0x1f7078bbc9cd8ba0,3,49),(0x46df3aa0548e80,4,18),(0x29c13be9f0d614,4,39),(0x93e54bef4063c,4,40),(0x17232e9dbb0bee8,4,48),(0x15779a596e86ab48,4,56),(0x8b3f0094f2f6160,6,24),(0x2b774714cd94900,7,22),(0x1941c990063aab0,7,29),(0x4efb967faf4ffa0,7,32),(0x4f8220e5f05be0,7,33),(0x3b923bca5ba9720,7,34),(0xbcf4adc2fbc3c58,7,44),(0x1f5f183d6054108,7,45),(0xdc74f0d92fa8b10,7,48),(0x678f4868c2a1710,7,55),(0x6104872018186d0,11,32),(0x3ee0f75bbb63f0,13,13),(0x1df2bff6203d004,13,53),(0x13b430d4ff259f5f,14,35),(0x9e4522f961a8a0,14,50),(0x60e417895346ff3,15,35),(0x21e161289968ff8,15,51),(0x737c4aafe2d120,18,25),(0x21ab332266146f8,18,53),(0x58c0c79e1dbc970,23,51),(0x5f91aecd21eeff0,24,24),(0xb1ae62cbca78759,24,35),(0x13a6b7005834c50,24,51),(0x14bea90a1508a48,24,55),(0xb2608bca6f3600,25,26),(0x16ecb577b13a020,25,28),(0x90cde3e1c8633e3,25,35),(0x1befbddb118b370,25,44),(0x678b038c8445a18,25,46),(0x95b0809d02a670,25,48),(0xbe29c7ba85036c,25,53),(0x166844c42be8ac8,25,55),(0x684b4a1703e7c71,26,35),(0x4946e6b64d08d98,26,47),(0x4946e6b64d08d98,26,50),(0x528040f2b78b5c0,26,51),(0x37f5cb68a4f4ce9,27,35),(0x10797fc6bdf6760,28,53),(0x4b6e77d7e8e47fe,30,35),(0x14dbdff2621926f,31,35),(0x69596d2e81f54f8,31,47),(0x2111e5469491c38,31,50),(0x12df27140d9ed60,31,52),(0x8a44c889f1f19a1,32,35),(0x79d065997c8d250,32,36),(0xa64a655d92a90,32,39),(0xe860c3ab7a730,32,40),(0x5ff34d6ad4a11a0,32,44),(0x493e7bf2efbf208,32,46),(0x258cb7ab327a598,32,50),(0x7186df375ab130,32,53),(0x42453f2d6282798,32,55),(0x896c0329c898f54,33,35),(0x522bda17837e160,33,50),(0xa52b119c374514,35,45),(0x31759aedee84b20,35,50),(0x270079602a1f8e9,35,53),(0x51956988e2b2a,39,49),(0x2f6d6de879bdee,40,49),(0x1a96678dbf7674,40,51),(0x273a3f03db20fec,44,51),(0x55206e10732ed26,44,53),(0xa3b5bea1363b34,47,48),(0xe7f718ce3dea5c,47,54),(0x61a683dc2aa67b0,48,49),(0xbab80dd16d6f184,49,55),(0x3b331c448ef3504,51,51),(0x1b426cddbe4552c,51,55),(0xd8b03526fe2ea2,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1fc5028efebd0,![33,-18,6,3,-8,15,-17,-10,15,-8,-28,-28,40]),(0xdc3da8babf3ec0,![4,-1,-1,-2,-1,1,-2,2,1,0,1,1,-4])]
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
theorem conclusion : AffineWireTree.Solves t11585 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11585

namespace W113Vega13.C00.N11588
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11588
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11588.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1ccf21ca59a7eee,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,0x7c4873b4875dc0,0x112011000011,[.raw 2 0x35f5ff5 25 0x13002053705350534052f052c0220021d021a021802110f15]⟩,⟨2,0x3ea3ae9afca234a,0x1002100111100,[.raw 2 0x1fdf55f 25 0x53705350534052f052c0220021d021a021802110f15013002]⟩,⟨2,0x979c79d524684a,0x1020100111100,[.raw 2 0x1fdf55f 32 0x5f342d334b314b2f4b2c01260a2338200a1a08190816140f0a0d01aa1b013002]⟩,⟨2,0x12c5633b70fd830,0x1001210111001,[.raw 2 0x1f7757d 12 0x1310130012e020708012d02]⟩,⟨2,0x3db6b047fad2b3e,0x110201000110,[.raw 2 0x35fdfd7 12 0x12d0201310130012e020708]⟩,⟨2,0x1855d5bb196c3fa,0x1001200111100,[.raw 2 0x1f7f55f 27 0x53705350534052f052c0220021d021a021802110f150130022404]⟩,⟨2,0x647b3b0f841522,0x110201000111,[.raw 2 0x35fdfd5 12 0x1310130012d06012e020704]⟩,⟨2,0xaa6a2304420ab0,0x110201001110,[.raw 2 0x35fdf57 14 0x12d020304013401310130020708]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11588.length) := [(0x218aa6fd1057aca,1,47),(0x6fa250c8fb15852,2,50),(0x214c735e56da698,3,13),(0x3056d82d2d0b2e8,3,14),(0x8ea7bbf3c4945c,3,32),(0x1f43f37ccf9f266,3,47),(0x78795fb793a2764,4,18),(0x226fa422360b728,4,28),(0x40307464e85f99c,4,30),(0x14f83518ce5144a,4,40),(0xe2eff0504b5e376,4,48),(0x34e6725f7ec0ee8,13,35),(0x4a4cb49b3fbb03c,13,44),(0x12256b1e9da3d014,14,35),(0x1be7abee72b4b62,14,46),(0x7eef6bcff16e99c,15,35),(0x2fa16e4c836dbf0,15,55),(0x4c3af8c8b4dc20,16,33),(0x43f27edd669c36c,16,35),(0xd3fd1086a9ea058,17,35),(0xcdde5e6983d730,19,35),(0xcf805cc75b458c,23,24),(0x1d396385416aa18,24,24),(0x1e3e613d757c250,24,31),(0x390ec700f2b57b4,24,44),(0x74731d18923a78c,24,53),(0x35e65515bd5510,25,26),(0x1cd6f4161222408,25,32),(0x32b6094b8507718,25,33),(0xc6e672b916456b0,25,35),(0x4cf8461b0aa56ee,25,44),(0x2fac6adb0462cfc,25,46),(0x8bf406073cf9474,25,52),(0x224aad1e9f62e76,25,55),(0xcc38ec98fef7d8,26,35),(0x7528560a2c942a8,26,47),(0x8c005666a2f44b6,26,51),(0x33ea3934de614c,30,32),(0xbc71b486b6ccfe0,30,35),(0x2c21e7629a26468,31,32),(0x38dbf4c40d8d434,31,36),(0x1c09024c8de9f60,31,50),(0x1363bada81b961c,31,51),(0x38391764539f0ac,32,34),(0x24f7f47788a58,32,35),(0x11722608a2b2c3e4,32,36),(0xb0faa61c9c34804,32,44),(0xb9f3c90a3c1b040,32,46),(0xcb8f884458eaa80,33,35),(0x1d42969dbee7a48,33,36),(0x6c9c917b80fcbc,33,46),(0x752fb36c9b15f6c,33,47),(0x1790c9f8ae11e69e,33,50),(0x300d23317c3fa58,33,52),(0x2366cdbb9fa23372,34,47),(0x95988f823334846,34,55),(0x1cd2fb77cb96b788,35,50),(0x50bd8257b873848,36,55),(0xd090fce623a925,40,49),(0xc611e924247a82d,44,47),(0xc62c5b481af4fd7,44,49),(0x2ca607e10828929,44,54),(0x5bf98380da2c595,45,47),(0xbdb596f38f1d19,45,51),(0xbe3142b7b502388,46,47),(0xd9c5cf8607a97bb,46,49),(0x1c8504208b6ff09e,46,55),(0xeefdad09c376897,47,47),(0x2d3c3a27729cc641,47,50),(0xbaa3ca8a2126564,48,49),(0x12453cc4ead8737f,49,53),(0x2c0795193b10b27,50,53),(0x12c884d1412922ec,50,55),(0x7a01423b2122aa0,51,51),(0x19ebbaa680521c0,51,53),(0xc51c561bff39965,51,55),(0x8bb958797e53c88,52,53),(0x21c0277dca1e3fce,52,55),(0xd7a3c71f083c888,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x46644fa387a30,![22,-9,20,-15,4,12,-24,27,12,5,7,-2,-40]),(0xb390a9275515f8,![1,-4,-4,1,2,1,-1,2,1,-1,3,0,2]),(0x10769b89d14d1c0,![1,-2,1,0,-4,1,-2,-1,1,0,-1,-1,2])]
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
theorem conclusion : AffineWireTree.Solves t11588 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11588

namespace W113Vega13.C00.N11590
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11590
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11590.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0xce92c47,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0xed9d192,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0xad26286,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110137020b04]⟩,⟨2,0x1574749,0x1001210111000,[.raw 2 0x1f7757f 12 0x12e02070401310130012d06]⟩,⟨2,0xd15b5f4,0x110201000111,[.raw 2 0x35fdfd5 12 0x1310130012d06012e020704]⟩,⟨2,0x37c8396,0x1001210111001,[.raw 2 0x1f7757d 12 0x1310130012e020708012d02]⟩,⟨2,0x31be8cf,0x110201000011,[.raw 2 0x35fdff5 24 0x137020b04012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11590.length) := [(0x318ee,0,0),(0x632e0,0,1),(0x63100,0,2),(0x62f42,0,3),(0x630aa,0,4),(0x63021,0,5),(0x63203,0,6),(0x63187,0,7),(0x6300f,0,8),(0x633b0,0,9),(0x63296,0,10),(0x632b0,0,11),(0x6301e,0,12),(0x111d8b272,0,35),(0x31921,1,1),(0x62f98,1,2),(0x62f94,1,3),(0x630e4,1,4),(0x62fe0,1,5),(0x63267,1,6),(0x63191,1,7),(0x62fd6,1,8),(0x6334a,1,9),(0x633bc,1,10),(0x63232,1,11),(0x6307a,1,12),(0x319ea,2,2),(0x635c9,2,3),(0x6328b,2,4),(0x634ce,2,5),(0x62f89,2,6),(0x6317b,2,7),(0x63502,2,8),(0x62c90,2,9),(0x62e11,2,10),(0x62ffb,2,11),(0x63378,2,12),(0x285e9be8c,2,35),(0x1b81b87a,2,36),(0x28281e56,2,46),(0x7b9c01a4,2,47),(0x165acf43f,2,50),(0x9eccbe29,2,52),(0x445e899f,2,54),(0x1150abaf9,2,55),(0x31b77,3,3),(0x632ea,3,4),(0x635a9,3,5),(0x62f00,3,6),(0x6316a,3,7),(0x635ab,3,8),(0x62bee,3,9),(0x62c60,3,10),(0x62f98,3,11),(0x63464,3,12),(0x38dd0342,3,25),(0x41b0945f,3,32),(0x562cb5e,3,51),(0xc266b30,3,53),(0x318ff,4,4),(0x63289,4,5),(0x6310b,4,6),(0x63181,4,7),(0x6325d,4,8),(0x6304b,4,9),(0x63047,4,10),(0x7fa48423,4,11),(0x6326d,4,12),(0x2b01f6e,4,40),(0x5fc87bcf,4,45),(0x16541a613,4,48),(0x406c2caf,4,52),(0x5ee02873,4,54),(0x11a9fd4fa,4,55),(0x31a8f,5,5),(0x62f5e,5,6),(0x63183,5,7),(0x63521,5,8),(0x62cde,5,9),(0x62d34,5,10),(0x63043,5,11),(0x6334d,5,12),(0x31970,6,6),(0x6316b,6,7),(0x62f63,6,8),(0x63476,6,9),(0x63407,6,10),(0x63245,6,11),(0x6307a,6,12),(0x318b9,7,7),(0x6317a,7,8),(0x63177,7,9),(0x63183,7,10),(0x63166,7,11),(0x63171,7,12),(0x29d665df,7,14),(0x2a413ede,7,29),(0xd00878a4,7,32),(0x7ed107c4,7,44),(0x14c8e0ba,7,47),(0x9a962469,7,48),(0x148ba942,7,52),(0x8d810a36,7,53),(0x31a96,8,8),(0x62cd5,8,9),(0x62d41,8,10),(0x6304f,8,11),(0x6334a,8,12),(0x31bc5,9,9),(0x6373c,9,10),(0x6330d,9,11),(0x62ee2,9,12),(0x31b19,10,10),(0x63338,10,11),(0x62f32,10,12),(0x31930,11,11),(0x63029,11,12),(0x6eb0474,11,25),(0x11c463a1,11,33),(0x8ce40134,11,51),(0x319b9,12,12),(0x76e54332,13,35),(0xf4535e4,13,54),(0x856affa,14,56),(0x10709dea,15,51),(0x15efcf97,16,35),(0x932ab80,19,35),(0x5b0baf5,23,51),(0x2e0a7541,24,24),(0x1983de17,24,25),(0x580d829,24,32),(0x1499b4e,24,47),(0x2abe4636,24,51),(0x21f4b09,24,54),(0x562e5bcd,25,35),(0x12320914,25,44),(0x471d8b73,25,46),(0x1f38033b,25,48),(0x53c918d,26,32),(0xac4c5b4,26,47),(0x34afbbac,26,51),(0x1944481,30,51),(0x4dbd406a,31,35),(0x2ec3c859,31,47),(0x6c177b0,32,34),(0x4194a6ec,32,35),(0xa62a318,32,44),(0x63871e3d,32,46),(0x12e0056a,32,50),(0x3b568989,33,50),(0x3aab6652,33,55),(0x15cf902,35,41),(0xbcef3a,35,42),(0xf3bdaf21,35,45),(0x580a838a,35,49),(0xe071bc1,35,55),(0x1bdb8c1,38,51),(0x9adcdd,40,51),(0x38da8e7,44,53),(0x1fd5d27f,47,50),(0x6669f69,47,54),(0x4124fa25,49,54),(0x105f2d47,49,55),(0x24d2da59,50,54),(0x1c49f8c9,50,56),(0x2cffa561,51,56),(0x45e1c73,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x35e5cad,![0,3,-2,-3,1,-2,4,-1,-2,0,3,3,-3]),(0x799140,![4,0,0,-2,-2,2,-1,0,2,-1,-1,2,-4]),(0xa0591,![36,2,-3,-18,-16,17,-14,1,17,-12,-11,23,-40]),(0x17304e7,![0,2,2,2,0,0,2,-3,0,0,-4,1,1]),(0x1d66898,![1,3,1,-2,-2,1,1,0,1,-2,-1,1,-4]),(0x53096,![40,-22,-38,10,5,8,2,0,8,-24,19,-9,-2]),(0x4be3c,![12,14,-28,-37,-9,-30,18,0,-30,40,35,12,-18])]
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
theorem conclusion : AffineWireTree.Solves t11590 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11590

namespace W113Vega13.C00.N11591
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11591
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11591.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1d1e1830cdbf8,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x292a4eb7aca68,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x1984d7cd43420,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110137020b04]⟩,⟨2,0x52356cd8c7c4,0x110211000011,[.raw 2 0x35f5ff5 10 0x130022404012e020204]⟩,⟨2,0x730493b1547c,0x110201000011,[.raw 2 0x35fdff5 24 0x137020b04012a01290128012701261421141a461801af11]⟩,⟨2,0x1dc9380157880,0x110201000111,[.raw 2 0x35fdfd5 28 0x3c383c373c353c303c2d012a3c232e21181b0c0e01eb15012e020704]⟩,⟨2,0x48bc9b5d7230,0x1001210111000,[.raw 2 0x1f7757f 28 0x12e0207043c383c373c353c303c2d012a3c232e21181b0c0e01eb15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11591.length) := [(0x2289d173ba1f30,2,3),(0x250de726e226c0,2,36),(0x13ee78d2892158,2,46),(0x16ad3d8a58e798,2,47),(0x2f84f772172d98,2,50),(0xdcea3ebdc29c0,2,55),(0x2d1ba475215928,3,4),(0x5cecf3cc8a8e0,3,32),(0x10c66b200cbae0,3,49),(0xb3a5d804d0fee,3,51),(0x118212fe38f910,4,11),(0x10aa3c81889c8,4,32),(0x3f104d8157e4,4,40),(0xe1f3b8155638,4,45),(0xbd8a9daa3088c,4,46),(0x16e3f4bf15f668,4,48),(0x5799ffe1ac8f0,7,13),(0x40f80162ffb8,7,26),(0x315fe79834100,7,28),(0x18f6b6df35bd8,7,29),(0x111282934af090,7,32),(0x126a9a98223260,7,44),(0xb2a84743d605c,7,52),(0x9efaaa2637e0,13,54),(0xe0457988a5b04,14,35),(0x217cdaf513998,14,47),(0x18f496b3f4f40,14,51),(0x1e54ad4b0bb88,14,54),(0x5e5639776993c,15,35),(0x4bcae9b7f3b8,17,51),(0x1c488f43f29e,23,51),(0x2eea017d62f88,24,24),(0x905e5641f236a,24,47),(0x440b935812364,24,51),(0x557ad32f1cd90,24,53),(0x896ebcaf13204,24,54),(0xf43e4953e525c,25,35),(0x489bd7a2b3728,25,44),(0x724e138f51230,25,46),(0x41655575936e0,25,48),(0x2405140032d60,25,52),(0x1855c062ea5a2,26,47),(0x26254de086906,26,51),(0x42043b41978c,26,54),(0x575e9c56f660,26,55),(0x1581b0a6468,27,35),(0x12800a53b7b34,30,35),(0xfb3021a10cc8,31,31),(0xf1854c19b3330,31,35),(0x8141c059bcac,31,47),(0x346272314c72c,31,55),(0x43f339a8d9008,31,56),(0x61e7228796eb8,32,35),(0x518b849628ad0,32,44),(0xd74ce6cd5db78,32,46),(0x1a9657c31d6de,32,47),(0x164f7ec81d2ca,32,51),(0x24919b3c5bf44,32,54),(0x1985f96e43a808,33,35),(0xa63fa303625e8,33,36),(0x25d63e404c066,33,45),(0x7ac24379f7b3a,33,48),(0x3c9b1cd957076,33,50),(0x2570eec3c4b74,33,54),(0xd6dba248f9220,33,55),(0x6128edaab7850,33,56),(0x84540e69f72,35,41),(0x14d694e462436,35,42),(0xfdfc79035542a,35,56),(0x9ea9c3b5a647f,44,51),(0x18037cb84fe70,44,54),(0x4b84fc622491c,47,48),(0x181bb97800ecd,47,51),(0x7b366e62e696,47,53),(0x26b357aff8b66,47,54),(0x5fd107d470f0a,48,51),(0xbd7b484be14c,48,56),(0x2e75f6ccadd88,49,54),(0x3af2543598a1a,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1044e369950,![21,17,2,13,-16,3,-10,0,3,14,-18,-2,-40]),(0x1b39f02c422b8,![1,0,-1,-4,-1,-1,-1,2,-1,2,2,1,-1]),(0x48d177c35a0,![25,22,-29,0,17,-21,29,-40,-21,7,0,27,6])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t11591 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11591

namespace W113Vega13.C00.N11593
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11593
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11593.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x27855031929250,0x121011000011,[.raw 2 0x3775ff5 35 0x1300237365a346432018c31018c2f01c32c02265e20141a14191016240f260d02ca1b]⟩,⟨2,0x11696d42ee756,0x112011000011,[.raw 2 0x35f5ff5 19 0x1300205360534052c0221021a021804110f0f]⟩,⟨2,0x1b82953a8bec2,0x1002100110100,[.raw 2 0x1fdf5df 27 0xa37053605350a34052f0221021d02190218020e0f150130020304]⟩,⟨2,0x6d68ba607732ca,0x1002100111100,[.raw 2 0x1fdf55f 19 0x5360534052c0221021a021804110f0f013002]⟩,⟨2,0x56e56c310ed76,0x1020100111100,[.raw 2 0x1fdf55f 35 0x37365a346432018c31018c2f01c32c02265e20141a14191016240f260d02ca1b013002]⟩,⟨2,0x1a9e68bbebc0ec,0x110201000110,[.raw 2 0x35fdfd7 12 0x12d0201310130012e020708]⟩,⟨2,0x176d6d7c283204,0x110201001110,[.raw 2 0x35fdf57 14 0x12d020304013401310130020708]⟩,⟨2,0x2befd14c14a1ec,0x110211000011,[.raw 2 0x35f5ff5 21 0x13002240405360534052c0221021a021804110f0f]⟩,⟨2,0x20178e8c84a234,0x1001210110001,[.raw 2 0x1f775fd 14 0x13401310130020708012d020304]⟩,⟨2,0x5cb49ace0fe360,0x110100201100,[.raw 2 0x35dff5f 28 0x13601320130020308012a01290128012701261421141a461901af11]⟩,⟨2,0x3f818d7dd4ecfc,0x110201001111,[.raw 2 0x35fdf55 19 0x1e351e30052d012716210a033c0d0134020704]⟩,⟨2,0x562bb65a14648,0x1001210110000,[.raw 2 0x1f775ff 19 0x1340207041e351e30052d012716210a033c0d]⟩,⟨2,0x1b7e79e305aa36,0x1001011210011,[.raw 2 0x1f75df5 28 0x12a01290128012701261421141a461901af11013601320130020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11593.length) := [(0x1045e0f3d2b4800,1,47),(0x7d3c603a17c920,3,13),(0xff86559d177f04,3,15),(0x9626b96ea3f950,3,25),(0x3200d31a55193a,4,40),(0x44cf0476d4b460,11,14),(0xd3cd5c169978,13,33),(0x691bbf2d5ff908,13,44),(0x8882f506a5a36e,13,48),(0x706fdc0b7ab65c,13,53),(0xd3268c7dfe30f4,14,35),(0x2e98c0712b6dc8,14,46),(0x65a42748221f0e,14,50),(0x2051d0f25c597e,14,51),(0x6f20a4a0e197ca,14,52),(0x97a8203a3f385c,15,54),(0x3babc26c47ac80,16,33),(0x1c125e7bdf8ccc,16,35),(0x89400df4b8ac92,16,55),(0x199fa64a173fb0,18,33),(0x2ac3b9d8265b94,18,53),(0x29f4263bca6488,19,33),(0x29bca14e9a170a,19,53),(0x2b169c9780cdfa,22,54),(0x51280e3b98fa80,24,24),(0x52c7ec1c2cabd2,24,44),(0x7b486ebfe9b1d6,24,53),(0x6d175e01f98d7c,25,25),(0x39715bfa404f8,25,26),(0x3b5f3b656d594,25,31),(0x2324da2e101ef4,25,33),(0x17837f54d6aa74,25,46),(0xea88882c48dc,26,26),(0x1620bbe3d43414,26,31),(0x75c18e83639cc0,26,35),(0x10df683b9ef625c,26,47),(0x2cb8c1735417b6,26,51),(0xa7d8544c58a41e,26,53),(0x4d08727816fd92,26,55),(0x3484db128afdbc,27,48),(0x10ff2350d26940,27,54),(0x13cecc5b1f1a98,29,32),(0x2da0e7710f5786,29,47),(0xebe86a98c521a,29,48),(0x94c9329dc33cf4,29,55),(0xf28cce70593d0,30,54),(0x74e2ac3f1c1284,31,34),(0xac51adbb569b74,31,36),(0x100b31d99ca1b72,31,54),(0x1d4c20d9f05d9ae,32,46),(0x7316ac3992e0d6,32,50),(0xb48956667ea9be,32,51),(0x109beede70b92a,32,52),(0x40c51a32929d74,33,33),(0x880cffecf8056c,33,35),(0x1b058a1c415f70,33,44),(0x51a0cdcda0789a,33,45),(0x29c17cc7ddaf84,33,50),(0x148d8a61e14910,33,51),(0xbab2dfa7246644,34,55),(0xa937bcbd9ce5e,35,39),(0x818b24a758966,35,42),(0x3b7ad21d7fd4cae,35,45),(0x85af295f9e5ec,38,54),(0x71d3a5671e8b9,40,49),(0x82def10b1b135,40,54),(0x672bdd1c16cd,41,54),(0x2caa8b8114c1e6,44,49),(0x9e1bcccfc23039,44,55),(0x263c760ed5e053f,45,47),(0x137ccfae567db45,46,47),(0xd69e599f2d1789,46,53),(0x18b10c704c2e2b5,46,55),(0x1cac3d93711c9b1,47,50),(0x3bed938eebcfdf,50,53),(0x1e3aafe9bddb119,50,55),(0x14dcf9f0cd5a5b5,51,51),(0x197c1ff03445e0,55,55)]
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
theorem conclusion : AffineWireTree.Solves t11593 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11593

namespace W113Vega13.C00.N11594
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11594
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11594.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x18eafb6206,0x1002100111100,[.raw 2 0x1fdf55f 19 0x5360534052c0221021a021804110f0f013002]⟩,⟨2,0x52a89e06e,0x1020100111100,[.raw 2 0x1fdf55f 35 0x37365a346432018c31018c2f01c32c02265e20141a14191016240f260d02ca1b013002]⟩,⟨2,0x24b4c0ad96,0x112011000011,[.raw 2 0x35f5ff5 19 0x1300205360534052c0221021a021804110f0f]⟩,⟨2,0x67861ef52,0x110201001111,[.raw 2 0x35fdf55 19 0x1e351e30052d012716210a033c0d0134020704]⟩,⟨2,0x789870962,0x110211000111,[.raw 2 0x35f5fd5 17 0x5360532041f021b0219020d0a0d012e02]⟩,⟨2,0x8633beb6c,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,0x16e951f74e,0x110100201100,[.raw 2 0x35dff5f 28 0x13601320130020308012a01290128012701261421141a461901af11]⟩,⟨2,0xd97813222,0x1001210111100,[.raw 2 0x1f7755f 26 0x12a01290128012701261421141a461801af1101370132013006]⟩,⟨2,0x1ea8bb69e,0x110201000011,[.raw 2 0x35fdff5 26 0x1370132013006012a01290128012701261421141a461801af11]⟩,⟨2,0x151f11b3fe,0x110201001011,[.raw 2 0x35fdf75 23 0x1370132013002030805360532021b02190418020d0a0d]⟩,⟨2,0xd8ba32cc2,0x1001210111000,[.raw 2 0x1f7757f 27 0x12e0207040536053505320530052d0221021f021d0219020e0f15]⟩,⟨2,0x40aa14c1a,0x120100111100,[.raw 2 0x37df55f 14 0x13601320130020402030a012b02]⟩,⟨2,0x133739ec08,0x1001011210011,[.raw 2 0x1f75df5 28 0x12a01290128012701261421141a461901af11013601320130020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11594.length) := [(0x169c436f0ae,2,45),(0x9423d3d698,2,55),(0x55704bbf0c,3,14),(0x9d97804e10,3,24),(0x72f538cff8,3,25),(0x92e4300ee0,3,33),(0x889702ebf6,3,49),(0x6b482c53f4,3,50),(0x10c1404e2c,4,40),(0x47aee170a8,6,26),(0x68aad4f93c,6,33),(0x889702ebf6,6,47),(0x22e79732dba,7,44),(0x1cb745444f8,7,54),(0x5a898d1d8,13,26),(0x3777775c,13,33),(0x2262127710,13,35),(0x77e55df3f6,13,48),(0xc4de0154c,13,53),(0x1162063e5c,14,35),(0xc4de0154c,14,47),(0x3f6379b768,14,50),(0x456fec773c,15,35),(0x2ef4b1bf2,15,51),(0x2d881563ac,17,25),(0x64f27e318,18,25),(0x975430e44,22,51),(0x3d8af32114,24,24),(0x1404719ba8,24,36),(0x275c76fee8,24,47),(0x275c76fee8,24,53),(0x487f7ddd88,25,26),(0x86ff70f9c,25,33),(0x723ed59c0,25,46),(0x2dfb598f02,25,48),(0xb8b834442,25,53),(0x9381ba856e,25,55),(0xa6f899e44,26,31),(0x4804ac32c,26,36),(0x1b5166fbfe,26,47),(0x331599a21c,26,50),(0x35d3e16730,26,51),(0x3009a3ca58,27,35),(0x207e77f00,29,31),(0x6622bdf64,29,32),(0x2767b314b8,29,35),(0x9fae88d1c,29,51),(0x75087f688,31,31),(0x35cc072cc,31,33),(0x8c16398468,31,34),(0x63b44201b8,31,48),(0x36794158fc,31,50),(0x44d1d683e4,31,54),(0x8ad9d6a78,32,33),(0x433fba9b54,32,35),(0x5590bf52da,32,44),(0x18ffa933e2,32,46),(0x6e6eb548c,32,48),(0x7f5ad7d7e4,32,50),(0x1d6400c6da,32,54),(0x689866c96,32,55),(0x8817d5696c,33,48),(0xbceff044d2,33,50),(0xa8bac9c850,33,55),(0x9bb3809c2,35,42),(0x10d4da662,38,51),(0x5ccbfb90c3,44,51),(0x710e94c945,48,54),(0x3628e6b28,50,51),(0x4ece36a520,51,51)]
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
theorem conclusion : AffineWireTree.Solves t11594 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11594

namespace W113Vega13.C00.N11596
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11596
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11596.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2bbf6,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x1d218,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013002]⟩,⟨2,0x50d18,0x110201000110,[.raw 2 0x35fdfd7 12 0x12d0201310130012e020708]⟩,⟨2,64099,0x1001210111001,[.raw 2 0x1f7757d 12 0x1310130012e020708012d02]⟩,⟨2,0x27d83,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013202]⟩,⟨2,48912,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,27426,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,43485,0x110211000011,[.raw 2 0x35f5ff5 10 0x130022404012e020204]⟩,⟨2,23332,0x1112010001111,[.raw 2 0x15f7f55 12 0x1320130012c020208013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11596.length) := [(16203,0,0),(32041,0,1),(32273,0,2),(33619,0,3),(33076,0,4),(32701,0,5),(33218,0,6),(33353,0,7),(32676,0,8),(32501,0,9),(33396,0,10),(32341,0,11),(33193,0,12),(0xe47fd,0,44),(16206,1,1),(31474,1,2),(32922,1,3),(34329,1,4),(32366,1,5),(33223,1,6),(33164,1,7),(32365,1,8),(31912,1,9),(34545,1,10),(32968,1,11),(33276,1,12),(0x17c618,1,47),(15938,2,2),(34149,2,3),(33426,2,4),(32554,2,5),(33487,2,6),(33689,2,7),(32633,2,8),(32272,2,9),(33827,2,10),(32138,2,11),(33489,2,12),(0x3ee0a,2,36),(0xc7f85,2,44),(0xe8009,2,50),(0x6571c,2,52),(16522,3,3),(31226,3,4),(33238,3,5),(32462,3,6),(32635,3,7),(33293,3,8),(33688,3,9),(31064,3,10),(32461,3,11),(32449,3,12),(0x75267,3,14),(0x1db0e5,3,32),(0x3165e,3,49),(16372,4,4),(32841,4,5),(32177,4,6),(31859,4,7),(32836,4,8),(33035,4,9),(32369,4,10),(0x1ccb0,4,11),(32145,4,12),(0x77d90,4,18),(23744,4,25),(0x27601d,4,36),(10578,4,40),(11264,4,44),(0x36e982,4,48),(16392,5,5),(33031,5,6),(33109,5,7),(32783,5,8),(32751,5,9),(32994,5,10),(32555,5,11),(32986,5,12),(16248,6,6),(32518,6,7),(33002,6,8),(33229,6,9),(31981,6,10),(32900,6,11),(32520,6,12),(16254,7,7),(33102,7,8),(33377,7,9),(31645,7,10),(32774,7,11),(32494,7,12),(16380,8,8),(32734,8,9),(32973,8,10),(32530,8,11),(33011,8,12),(16279,9,9),(33302,9,10),(32337,9,11),(33225,9,12),(15909,10,10),(33785,10,11),(32017,10,12),(16561,11,11),(32918,11,12),(32178,11,32),(22970,11,33),(77325,11,44),(16232,12,12),(75899,13,33),(0xee483,13,35),(0x656ef,13,36),(0x77675,13,44),(0x2fcbe,13,51),(0x71b58,14,34),(66876,14,52),(33088,15,44),(0x5ec23,19,35),(0x45765,22,35),(0x11ffc3,24,34),(0x411bd,24,44),(0x205eb,24,46),(0x6d7f8,24,49),(6193,24,51),(52244,25,29),(0x2cbf9,25,32),(49466,25,33),(0xaacc5,25,35),(0xb6564,25,44),(0x2d177,26,47),(0x584c9,26,50),(57735,28,51),(0x525df,29,36),(0x1dbaa,29,48),(0x73610,29,50),(0x2a4c8,29,52),(0xa5224,32,35),(0x16c4ad,32,36),(0x8e8a4,32,44),(0x4953a,32,46),(0x29b96,33,35),(2056,33,40),(0xbd57e,33,45),(0x344a7,33,50),(0x1c3b16,34,47),(0x3f4350,34,52),(0x917f3,35,35),(59450,35,41),(0x690b3,35,44),(0x37bb87,35,45),(78479,35,47),(0xfacf7,35,49),(0x484120,35,50),(53507,36,49),(59037,40,49),(806,40,51),(0x693fd,44,50),(0x14feef,44,52),(0x70bd7,46,49),(7418,46,50),(0xba7fe,47,47),(0x1d440c,47,50),(0x53bdd,47,52),(0x119a67,48,51),(0x8a5c2,49,49),(66361,49,50),(0x18c0a4,50,50),(0xbf215,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(82354,![2,-3,1,-2,0,2,-4,4,2,0,3,0,-4]),(303,![21,33,35,-29,-28,9,-19,-23,9,20,-40,13,-19]),(487,![11,-31,15,40,-33,9,7,18,9,14,-28,-28,7]),(841,![40,-14,-13,-4,16,0,9,1,0,1,-13,19,10])]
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
theorem conclusion : AffineWireTree.Solves t11596 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11596

namespace W113Vega13.C00.N11599
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11599
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11599.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4ced80f9a5db74dc6,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0xa56d07c244c46dea,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x4244dad9e0c75049a,0x121011000011,[.raw 2 0x3775ff5 32 0x13002553419326e316e2f732c01263c2338200c1a0816220f020e140d01dc1b]⟩,⟨2,0x305c3b7c814ce7662,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x2437fa9e21153d74,0x110201000110,[.raw 2 0x35fdfd7 12 0x12d0201310130012e020708]⟩,⟨2,0x692de38797d37c9d6,0x110101000120,[.raw 2 0x35ddfdf 10 0x12d0201360222020406]⟩,⟨2,0x10399813f77ed167c,0x110201000111,[.raw 2 0x35fdfd5 12 0x1310130012d06012e020704]⟩,⟨2,0x3017da9521e1d4d16,0x1001210111000,[.raw 2 0x1f7757f 12 0x12e02070401310130012d06]⟩,⟨2,0x270159d77664e38da,0x1001010101021,[.raw 2 0x1f7777d 10 0x136022204012d020404]⟩,⟨2,0x1cbc222333698766,0x110211000011,[.raw 2 0x35f5ff5 10 0x130022404012e020204]⟩,⟨2,0x3d5d8e2051c3b7f0,0x1001200111001,[.raw 2 0x1f7f57d 12 0x1310130012e06012d020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11599.length) := [(0x244e0c10ff9e15108,4,16),(0x3500466effc685a1aa,4,44),(0x272d745498bc74c80,7,22),(0x310830b95766761c,7,40),(0x4edd9d18e6578eccde,7,44),(0x1c633eeaee7bd7340,13,13),(0x30369f692d421cf40,13,29),(0x22a6f6a1bf6d197b0,13,32),(0x156e56cb3666ff0158,13,35),(0x13ea8853fe4b13564,13,36),(0x6e610201fdda1f4,13,40),(0x16d1f62ea290140c4,13,44),(0x5cddfa8b82747fffa,13,54),(0x37fa82c6412ade670,14,36),(0x5b5e0fbfd277c9cd4,14,50),(0x5ce2a88c42025263a,14,51),(0x29d649eaf597c9a0,15,31),(0x168ad06f42be95682,16,47),(0xa32919e50bd61196,16,49),(0x211f7cffc97756e34,16,53),(0x240e9c36c717c796e,17,47),(0x62ff2e2b1779f8fba,17,50),(0x4b17740bc365cd20c,18,35),(0xb3e7f879ae4cf0ba,19,47),(0x4e57ee8bb8280b76,19,49),(0xa9f1c6cc5bd6c38a,19,53),(0x6b88f1c7ddb887ce0,24,24),(0x1635fbcbd9d12684c,24,31),(0x61c7eed5599276e38,24,34),(0x5137e36db9772e580,24,47),(0xb72ffb48c6580a402,24,52),(0x12fba462a291b36cf0,25,35),(0x8502f8580e2d87cc6,25,44),(0x6b8957c4c5d47c438,25,50),(0x245839e267786d22c,25,52),(0x16abce5959c24736e0,26,35),(0x15076153b27be8d4c,26,47),(0x41998853cc117d854,26,49),(0xaa885b67e6c2f2f4,26,50),(0x375ca305eb801504,27,31),(0x2b1be25df82ef3ed2,27,47),(0x65f4c552016a2fa98,27,48),(0x656df7b6f3d0acfc,29,32),(0x1331e59c3623fff5ee,29,51),(0xc5f0420790f260288,29,53),(0x9f10cf4fd99599e9c,31,34),(0x9dd67e8e5f414bd26,31,47),(0x6b39957b55d5693a8,31,49),(0x580f5c2da50c1294c,31,52),(0xf7b0de51901a810a0,32,35),(0x2e7feb6548927b9bb4,32,36),(0x32f1ed42247caafe,32,40),(0x938c506d7cade2cb8,32,44),(0xf26520683f56ee144,32,46),(0xae86223f379df4df6,32,54),(0x1d7253e9810e6005c,33,33),(0xff9029d13d3c89260,33,35),(0xa485d7574fe4929e0,33,36),(0x176837a92fb9b98e,33,45),(0x1d1bc0dc4b66ca940,33,47),(0xec891b9e59000e9aa,33,50),(0x1203a5ab650e87558,33,52),(0x2a0e7243a7659afe2,34,53),(0x1a0e009efdfe33c4a,35,38),(0x317537613852fae4c,35,39),(0x13e6a51bf4ebbeb56,35,40),(0x28e9e4fdcbe40e394,36,38),(0x1e3faf045fa9eab9,38,54),(0x68bd50e35efd15a7,42,49),(0x15f05594831d8fcf6f,44,53),(0x79e825b5b7b74e8cf,44,54),(0x2456ca4e0ae56f6a2,45,47),(0xddfd4f297d7e6f158,46,53),(0x1fdfd153dc63501af9,46,54),(0x9096b7c61d10d872,49,49),(0xd5134b1ee6f51dd6,49,50),(0x4b266b0bc32e3406f,49,54),(0xa9ddc247592bbb0c9,51,51),(0x2e1dc9bdb85e77d0,52,53),(0x72e78441964e5dfa2,52,54),(0x11c91d04a81fd66ff5,54,54)]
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
theorem conclusion : AffineWireTree.Solves t11599 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11599

namespace W113Vega13.C00.N11601
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11601
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11601.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x7b742533a734,0x110201000110,[.raw 2 0x35fdfd7 12 0x12d0201310130012e020708]⟩,⟨2,0x6339d5fae950,0x1002100111100,[.raw 2 0x1fdf55f 23 0x53705360534052f052e052c041a021804111413013002]⟩,⟨2,0x20d26f0cbc70,0x110201001110,[.raw 2 0x35fdf57 14 0x12d020304013401310130020708]⟩,⟨2,0x304e92ecc838,0x1020100111100,[.raw 2 0x1fdf55f 32 0x553419326e316e2f732c01263c2338200c1a0816220f020e140d01dc1b013002]⟩,⟨2,0x2b5b96168e0e,0x110211001011,[.raw 2 0x35f5f75 27 0x1300224020306053705360f3405330532052f041a0218040e1413]⟩,⟨2,0x3707f6d025e,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x163578bc2ae4,0x112011000011,[.raw 2 0x35f5ff5 23 0x13002053705360534052f052e052c041a021804111413]⟩,⟨2,0x1b6455cce858,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x363ff7d47d6,0x110201000111,[.raw 2 0x35fdfd5 12 0x1310130012d06012e020704]⟩,⟨2,0xbeadc37e0be,0x110201001101,[.raw 2 0x35fdf5d 10 0x1370201340207020106]⟩,⟨2,0x17158e6904fe,0x1001210110010,[.raw 2 0x1f775f7 10 0x1340207020106013702]⟩,⟨2,0x58a01f954ee,0x121011010011,[.raw 2 0x3775df5 20 0x130020404013701340132012f012c022302070e]⟩,⟨2,0x112985bfd052,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11601.length) := [(0x3f97dddfabc2c,1,47),(0xce3e81dd26c2,2,52),(0x1760d00b5edb4,3,13),(0x1d5dd45c9028,4,29),(0x9734ef1239c74,4,36),(0x15beacb0557e,4,40),(0x2df37fa0b912c,4,46),(0x20c5712e9e22a,4,52),(0x6e88d0a7b6ac,7,31),(0x2c625dbda9a0c,7,36),(0x31e2c195f57ec,7,49),(0x396b369c3d7d0,7,54),(0x14f5d9d57b3c,13,13),(0x1f6335ac88b0,13,25),(0x2adcfcba0c54,13,29),(0xafcab7f9368,13,33),(0x165f61ccbf8e4,13,35),(0xe4f3f7e5a134,13,36),(0x2537c21daf64,13,46),(0x27627e75d426,13,50),(0xb2ac6cd69748,14,35),(0x13f8f870a5080,16,35),(0x9e2eb0892556,17,50),(0x57105b251634,19,35),(0x107fbae8cd1e4,21,35),(0x24d08de40ed0,22,35),(0x34af63dde450,24,24),(0x779cbdb7d00,24,26),(0x247591be7a4ec,24,34),(0x1c8e33c184a4a,24,44),(0x7e4831835124,24,51),(0x7e9d95c222aa,24,55),(0x725bab18a01e,25,44),(0x1c23872675e8,25,47),(0x692e18da0ebc,26,34),(0x768c7d450f6c,26,45),(0x986e4201b168,26,47),(0x2188a20acbf24,26,50),(0x20185ea483fa,26,54),(0x568b184f166e,29,48),(0x5411f1194cb6,29,50),(0x36390ab9d344,31,31),(0x27dde54d7570,31,44),(0xa3bda6ec16fe,31,54),(0x1c737aa0509c,32,33),(0xb134bbcd56a8,32,35),(0x1d0cd1b9eb0dc,32,36),(0xa20448cabfcc,32,44),(0xd51fe313fa46,32,46),(0x3f2bb56a6e8e,32,50),(0x3922d11b7b64,32,52),(0x2626cf199fe04,33,35),(0xb96dd93551a0,33,44),(0x83e8312c24a8,33,45),(0xa7168cbbf9a0,33,48),(0x22082879c2008,34,55),(0x27343e703a84,35,41),(0x14be6fe2271c6,36,55),(0x89c90422b35,40,51),(0x7848409b81f,40,55),(0x28bf541ef40e2,44,53),(0x33c089cac52c7,45,45),(0x3d27a7591224,45,50),(0xb0135abd11e5,46,47),(0x20dd07cb2f19,46,50),(0x1bf9747a44bf2,47,50),(0x2736bbb92648,47,51),(0x9198ceded97b,48,48),(0xca208f07da35,49,51),(0x3623f0163694c,49,55),(0x1b586f7a1647e,50,50),(0x3863fddc0b38,50,52),(0x11de52bbd904b,51,51),(0x9d6813b54758,51,52),(0x913fa7b257ff,51,55),(0x22bed6a2a9b37,52,53),(0xd9a95506b2a5,52,55),(0xb4d97bc90d51,54,55)]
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
theorem conclusion : AffineWireTree.Solves t11601 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11601

namespace W113Vega13.C00.N11602
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11602
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11602.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xb9c869a1be8,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x333d1e4cf0,0x110201001111,[.raw 2 0x35fdf55 14 0x1310130012d0203080134020704]⟩,⟨2,0x1236d43803a,0x1020100111100,[.raw 2 0x1fdf55f 32 0x553419326e316e2f732c01263c2338200c1a0816220f020e140d01dc1b013002]⟩,⟨2,0x33f3f1e0e9c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013002]⟩,⟨2,0x137a08e4d9d8,0x110101001120,[.raw 2 0x35ddf5f 12 0x12d02030401370131013006]⟩,⟨2,0xb23ab2908ac,0x1001210111000,[.raw 2 0x1f7757f 12 0x12e02070401310130012d06]⟩,⟨2,0x29e8b301eb4,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13402012a01290128012701261421461f141a01af11]⟩,⟨2,0x54abc4b97a8,0x2110011000111,[.raw 2 0x35f5fd5 6 0x13502012e02]⟩,⟨2,0xa5f97ae5472,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0xd6d8b383b10,0x1001010110020,[.raw 2 0x1f775ff 12 0x1370201310130012d020308]⟩,⟨2,0x13e0e4f18f6,0x1001010111020,[.raw 2 0x1f7757f 12 0x13702030401310130012d06]⟩,⟨2,0x63806bd6800,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11602.length) := [(0x173b59e52b48,3,17),(0x16453314169c,3,18),(0xdc0977ad4,3,50),(0x14152021acc0,7,22),(0x607736107c6,7,49),(0x19232b9158fe,7,54),(0xc1254b3bda4,13,13),(0x21377fef358,13,18),(0x2f1739b1894,13,25),(0xf0545f097c,13,29),(0x5fa0f1a73068,13,35),(0x32b6b93339c8,13,44),(0x3b346bdbcb0,13,51),(0x6b9612006e,13,52),(0x5f81e14af08,14,25),(0xf69464dd90,14,31),(0x82730069488,14,36),(0x1da8c0698e4,14,45),(0x109307fce626,14,47),(0x27560e97d2dc,14,50),(0x314c8b603e8,14,51),(0x2a2ee639604,14,55),(0x3ffa7af2e0b8,15,35),(0x7b79decd6c,16,24),(0x65c2a77bdde,18,53),(0x646ee207a70,21,35),(0xd50d55e078,22,53),(0x11d1ac201ac0,24,24),(0x414a8dc7b64,24,31),(0x3c9f34afdc7c,24,34),(0x17bd2fea6178,24,36),(0x833df5976e,24,42),(0x3e53529f1ef4,24,44),(0x246cd4f3f506,24,50),(0x4486b9948b9c,24,52),(0x527388f19a3e,25,52),(0x7daa33f9a9c4,26,35),(0x139f8f8aaf7e,26,47),(0x34c4a0343d4,26,49),(0x437f6266952,26,54),(0x151b7348188,28,32),(0x19c560c777c,29,32),(0x828f2913fc,29,51),(0xe7de9022880,31,31),(0xf2faacbdd4,31,32),(0x3e5726441b30,31,44),(0x5f1ed8caaf2,31,47),(0xa4c8ba1f8ba,31,54),(0x5e44dadbcc,32,32),(0x130421f92364,32,34),(0x897750cfeabc,32,36),(0x2ed936d4d2e2,32,46),(0x139f8f8aaf7e,32,47),(0x54a1ad62860,32,51),(0x4dc246e9078,33,33),(0x82f14cdee84,33,36),(0x2a6296259c34,33,50),(0x36c6b395b310,33,52),(0x6c9066834a1a,34,53),(0x22b65c3cdc2,35,38),(0x109bbff79ac,35,40),(0x643b3d17e76,35,41),(0x9d4bc1946ba,35,54),(0x297e28ced9,39,53),(0x7952e32a8a,40,48),(0xdd1c8d4a97f,44,53),(0x1ca88c051daf,46,53),(0x8e61f8f65813,48,51),(0x58d6f4199096,48,53),(0x78343ddf1b16,48,54),(0xe8c942a36f2,52,53)]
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
theorem conclusion : AffineWireTree.Solves t11602 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11602

namespace W113Vega13.C00.N11605
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11605
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11605.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x603de7ddbaca4697d7539c,0x1002100111100,[.raw 2 0x1fdf55f 31 0xa37143519340a320a310a2f052c0421041a081808160a11060e461b013002]⟩,⟨2,0x2f09591408aae923714bc6,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x558e443df918707aa99568,0x120100111100,[.raw 2 0x37df55f 8 0x137022204012b02]⟩,⟨2,0x8ff97c9bfc0241d599affa,0x110101000120,[.raw 2 0x35ddfdf 32 0x12d021e365a3541320530412c01283c23181f2e1a26190a10020f160d01b41b]⟩,⟨2,0x224dea46f3f4eedf7846da,0x1001210111001,[.raw 2 0x1f7757d 29 0x535143405320a310f30052c01280a24081f081a021904182319012d02]⟩,⟨2,0x5e3681a83c0a0535a711ce,0x112011000011,[.raw 2 0x35f5ff5 31 0x130020a37143519340a320a310a2f052c0421041a081808160a11060e461b]⟩,⟨2,0xa0d7e55e0cd51181768e2,0x110201000111,[.raw 2 0x35fdfd5 12 0x1310130012d06012e020704]⟩,⟨2,0x80a19ffe2d233990706e0,0x1100210111100,[.raw 2 0x17f755f 31 0x1320207040a360a350a330a310a300f2f0f2c021d021b02150212020e1e19]⟩,⟨2,0x1720cc293bd111fabd86d4,0x1001010111021,[.raw 2 0x1f7757d 32 0x1e365a3541320530412c01283c23181f2e1a26190a10020f160d01b41b012d02]⟩,⟨2,0x334f73b1f2b19431f718e2,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020137022204]⟩,⟨2,0x7b5ea5aeaf5b58a9b69b7e,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x249f89589d6b8fe8fe7c3e,0x2100111000,[.raw 2 0x3fdf57f 22 0x13502022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x12f37f2d4edcc631fb1258,0x2110111000,[.raw 2 0x3fd757f 29 0x13502070405360f350a3205310a2f052c1423022102120e0e020d1417]⟩,⟨2,0x21fe46630f17a529b094e8,0x110201001011,[.raw 2 0x35fdf75 12 0x13602030401340207020206]⟩,⟨2,0x302eab77783f235e118368,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013402]⟩,⟨2,0x1eb15a87efc737444e19a6,0x11201000011,[.raw 2 0x3d7dff5 31 0xa360a350a330a310a300f2f0f2c021d021b02150212020e1e190132020704]⟩,⟨2,0x2558b89424e5d8af5370cc,0x120101011100,[.raw 2 0x37ddd5f 8 0x13702012b022204]⟩,⟨2,0x16380480c6b2798aafe7d8,0x1112001000111,[.raw 2 0x15fdfd5 29 0x5360f350a3205310a2f052c1423022102120e0e020d14170135020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11605.length) := [(0x267b8222570064a9a655210,3,13),(0xda7f16a78bea879874410,7,40),(0x95814c34bc275b9cc53964,13,13),(0xc9eceb580894b97fc78b4,13,18),(0x281c00ba9f49e4c688cf18,13,25),(0xf479af03c7c7db6a65169c,13,35),(0x1d20f87d302ed27a571886,13,53),(0x6f72cc071d19c556750628,14,14),(0x7b44302a8498f9688a204,14,42),(0x5ebecb194cea9714465c0a,14,44),(0x2d5b69da07bc20baeb0742,14,52),(0x25cf9ee71c5d7b2015e04c,15,15),(0x109f8ff739b4b2e39855934,15,31),(0x1095298e0d2409acbb1298,16,31),(0x6bb7a4b19373247e5c2d44,16,35),(0x2225609217e8b92508fda4,16,47),(0x327aa1a70c387bab7d9810,16,49),(0xf641de34d283598a81fde6,16,55),(0x88c7118778ba76e5f87532,17,50),(0x488e7b68a41f1ad8dcc674,18,25),(0x6e1785b18ab976528b2fda,18,55),(0x476df247a3a65c0c3d1e12,19,50),(0xad2f4a0f4e72e3025d426,19,55),(0x7ea186cab6dc9ca114c744,22,31),(0xe45f566dd0d5b9ba5dbf38,22,35),(0x2196384f0b184383f2b2b8,22,49),(0x71356a49c853dfaab49f00,23,47),(0x4fb83a06bd85abd24f1744,24,24),(0x14c6c42162aaa6dbe1ec8,24,42),(0xec6b2e480f39e8052002ba,24,52),(0x4439207b8961d79ef4b808,25,32),(0x13c91f589a9b16ee091b58,25,33),(0x16c7ca1c7242ee508b3b13e,25,44),(0x14d02e0255d119e70791958,25,53),(0x20996ca23ce152b44c3140e,25,54),(0xc09bd3da40c504096a664,26,31),(0x2f96a903ea9a04af3766cf0,26,35),(0x1043e485caca6e00a99266,26,44),(0x154bacc901ed92f9225aae,26,50),(0x60f38d4feea8f5fe0457c8,27,48),(0x403f37c9b1ce1819e25a04,27,52),(0x16a8760b89911f4a0e0d80e,27,54),(0x63510f57488da832e3c4c8,29,31),(0x6de39bfc58cdc2826326bc,29,50),(0x1547b974f86b4ba352a8482,29,54),(0x2b2810462f2ef4b6454040,30,47),(0xb3a4d3d9f4648742f14766,31,53),(0x146f0788c4246c7f4bcb80,33,33),(0x339b42e2427dd83c24c88c4,33,35),(0xe3280fc60ac5b8280de7b4,33,50),(0x15121f8ce062501bc646d00,33,53),(0x1daf12039526a2055d4f252,33,54),(0x6fd3247666795408dba19a,33,55),(0x34ac30dc551802a06b5f80,35,39),(0x11248eb660a07f4db3a596,35,40),(0x9cc8f90e071a802cd27be0,35,41),(0x1b21b4749102d46cc05090,36,38),(0x84daed2416dd85631bf4c,36,41),(0xdcd8684b6c4df1bcc9efb,38,52),(0x40d155108a3afdc09f0b5a,38,53),(0xdb0ceeeeb96a753c9be3b,39,47),(0x7e9646fb645ab0e5c1d57,39,49),(0x58f05ab43eeb9b0fb116,40,40),(0x1db46c7853dd046aa2908,40,43),(0x1d38815950e96241acd33,40,44),(0xe6282c9af1ebf8c58e31f,40,49),(0x21ac36151252f2bc76a485,41,55),(0xaec9d7fc33b46399cf80c,42,47),(0xa2b54d5c5762710165ce7,42,52),(0x43704ff4a56652dd824301,44,44),(0x5d25d15c2e1c7a4244e087,44,55),(0xdb570273b2ec8571fecd03,46,55),(0x4c76855c116d317118d66e,47,49),(0x99fb200ac20440645265ea,51,51)]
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
theorem conclusion : AffineWireTree.Solves t11605 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11605

namespace W113Vega13.C00.N11606
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11606
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11606.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x40d1c3326e45d,0x1002100111100,[.raw 2 0x1fdf55f 31 0xa350a3405320531052f052c02210220021a041802160411040e1e1b013002]⟩,⟨2,0x2ce32674e44da,0x1001210111000,[.raw 2 0x1f7757f 12 0x12e02070401310130012d06]⟩,⟨2,0x474445c0ec3a6,0x112011000011,[.raw 2 0x35f5ff5 31 0x130020a350a3405320531052f052c02210220021a041802160411040e1e1b]⟩,⟨2,0x27822c25b91bd,0x1001010110021,[.raw 2 0x1f775fd 10 0x137020404012d020304]⟩,⟨2,0xfa1fd3489e0d,0x2100111100,[.raw 2 0x3fdf55f 12 0x13502020401320130012b06]⟩,⟨2,0x4b51b49777018,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0203040137020404]⟩,⟨2,0xd2b4d1fd252e,0x1112011000011,[.raw 2 0x15f5ff5 12 0x1320130012b060135020204]⟩,⟨2,0x1de3573283e43,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,0x179c5b1333eb0,0x1112001000111,[.raw 2 0x15fdfd5 29 0x5360f350a3205310a2f052c1423022102120e0e020d14170135020704]⟩,⟨2,0x30365ca196442,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11606.length) := [(0x2272030cb8aed1,2,55),(0xb748e5c43511,3,38),(0xc33f558dde351,3,44),(0x14dac121f08ed6,3,47),(0x166d37b595873b,3,49),(0x3660f39dbe51a4,3,50),(0x11076b98c7e9,4,40),(0xcacadca0db70,6,15),(0x3dc9555a58f96,7,21),(0x4a52d0085a77e,7,22),(0x550d418525976,7,27),(0x11da150e0c7ab,7,40),(0xd797fce247208,7,48),(0x1934ea0e685745,7,55),(0x2bb63402f883c,13,13),(0x24c9c9e6358ce,13,25),(0x17af9d6dc84ca,13,33),(0x197e37b77305c4,13,35),(0x451d72ff6ade,13,40),(0x516feb93d9ea,13,43),(0x835dbbbff4c48,13,44),(0x1adff8cc6314f,13,48),(0xc8db00d8e06,14,26),(0xf98ace792e514,14,34),(0x175a4276ad9d8,14,35),(0x6b49c02689cab,14,45),(0x267360234f246,14,47),(0x20b73ac24ba62,14,49),(0x6aadbd5fe855f,14,50),(0x4c90297156ece,15,31),(0x1687546c642914,15,35),(0x40c4359a3968c,16,35),(0x14bcf840448e0,18,33),(0x3dc84172564be,24,24),(0x2ff2cb7e5d4f,24,40),(0xdd749943e367d,24,44),(0xe0a421b4381e3,24,47),(0x704ec71933505,24,49),(0x179de5dbb82547,24,50),(0xaa7b1c762d5d8,24,53),(0x10b06828852a4,24,55),(0x288ef8ecf8b0,25,25),(0xa8bea4320012,25,35),(0x27d9cdaabccdb,25,48),(0x117a5c72d3f423,25,52),(0x9662d23969433,25,53),(0x46593eb257063,25,55),(0xd0d505451d2ea,26,35),(0x443a5d3c99319,26,47),(0x5f9496313f97e,26,49),(0x49811a1042901,26,55),(0xadf6a4f0d39c,27,35),(0xc017aaa6494e8,31,44),(0xa208210c15bb2,31,47),(0x48c5b7c5d755b,31,49),(0xcdf4ec3967c8,31,52),(0xb28918d7c2d3b,31,53),(0x8ce0c2182128,31,55),(0x3c9481165610,32,39),(0x99ccb04fed05,32,40),(0x32133398bc46f,32,45),(0x1f41ef23b2af7,32,46),(0x443a5d3c99319,32,47),(0x4caf95975de1b,32,51),(0x4924338b1e59c,32,52),(0x11f8741b88975,32,53),(0x860ea3ce1775d,32,54),(0xea0d01d51a751,33,50),(0x8271772325b3c,33,54),(0x9d04aa85169,35,42)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t11606 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11606

namespace W113Vega13.C00.N11607
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11607
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11607.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xeaf5dc2e105cbf9a7c8a,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x4c21c540fcfd2168beff6,0x1002100111100,[.raw 2 0x1fdf55f 29 0xa36143519340a320a310a2f052c0821081808160a11060e4619013002]⟩,⟨2,0x377419870a339e247631e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013002]⟩,⟨2,0x51bcd7f7cdb2e2767322,0x1100200111100,[.raw 2 0x17ff55f 31 0x13202643532314b3001962f642c0129042832240a1f3c1b2819640701fa19]⟩,⟨2,0x39f33385e1833e3fb0d4e,0x1001010111201,[.raw 2 0x1f7757d 10 0x1360131013006012d02]⟩,⟨2,0x4434407dd4436b2340ee,0x1100100211100,[.raw 2 0x17dfd5f 31 0x1320219350a313230232f012828231e220220061f0c19061606151407411b]⟩,⟨2,0xbe4c7ce3f74182cdf896,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e0201300224020206]⟩,⟨2,0x6a89bc760c0949e28936,0x1001010111021,[.raw 2 0x1f7757d 38 0x2893501d73201f02c012801a02301a0220a21601f5e1a018a190a1214104a0d04ab1b012d02]⟩,⟨2,0x33f1b1a3e5c0ce23b75c,0x112011000011,[.raw 2 0x35f5ff5 29 0x130020a36143519340a320a310a2f052c0821081808160a11060e4619]⟩,⟨2,0xcf1e28e74eba218568df,0x11211000011,[.raw 2 0x3d75ff5 31 0x643532314b3001962f642c0129042832240a1f3c1b2819640701fa19013202]⟩,⟨2,0x2f2e60a83fd6ac190a2c,0x1001010111200,[.raw 2 0x1f7757f 10 0x1360201310130012d06]⟩,⟨2,0x21e6633aae29b70845686,0x110201000111,[.raw 2 0x35fdfd5 12 0x1310130012d06012e020704]⟩,⟨2,0x172a776fd30e430eb2976,0x110101000120,[.raw 2 0x35ddfdf 38 0x12d0202893501d73201f02c012801a02301a0220a21601f5e1a018a190a1214104a0d04ab1b]⟩,⟨2,0x586c1bf90cc95e85c215,0x11011200011,[.raw 2 0x3d75ff5 31 0x19350a313230232f012828231e220220061f0c19061606151407411b013202]⟩,⟨2,0x11cd4dbfecf8dcf1083e0,0x110101000211,[.raw 2 0x35ddff5 10 0x1310130012d06013602]⟩,⟨2,0x2d696ed3996086aabee,0x1012011000111,[.raw 2 0x1df5fd5 23 0xa360531052f0f2b0221021b0215040e19110135020b04]⟩,⟨2,0x8558d665ad745e5ebaa8,0x1112011000111,[.raw 2 0x15f5fd5 22 0x12a01290128012701261421141a460e01af11013502]⟩,⟨2,0x11b2605d5f19b14c6ff18,0x111201000011,[.raw 2 0x357dff5 25 0x1e35053423314630412d1e2c012a0a1d0c125a130136022404]⟩,⟨2,0x9b9c7c841c28fdb25ff6,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013402]⟩,⟨2,0x386bc69e3f453f68ac10,0x1110210001111,[.raw 2 0x15f7f55 25 0xa320a2c0f240522031f011d011b011a010f030e0f15013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11607.length) := [(0xccf0b95a0f463f68aeb8,0,42),(0x1140205b905bc4c6eaa4,7,40),(0x327450f974de8dff50e28,13,13),(0x553fae91fc3a0340bbdf4,13,18),(0x898ed20efc769ccde4cc,13,25),(0x145e5ba8cace345220118,13,32),(0x1fe1630d9c516a4b260150,13,35),(0x1512dc14066e57f983961c,13,44),(0x1b706531428d4216e5d40,14,14),(0xf57ce0803d6558b1efe0,15,15),(0xdf99d1fd70ca178ce10,15,44),(0x16fc79ef12aa758287489,15,50),(0x46578ab384b3050ae1788,16,31),(0x16f0bedef570feaabcab6,16,54),(0x7b4200ddad6fdd866d967,17,50),(0x9fdda2b614f3e96b7f30,18,25),(0x177c8515996746a541cd0,18,32),(0x915ee0fac2a988f167fe0,22,49),(0xa533b228402d1e9717f26,22,54),(0x330fe1fac0a18c64e2320,23,53),(0xc86acc4f7d0e915cd4dd2,24,52),(0x31f6151ede4a494c59be,24,54),(0x18692eacf945dfcf813d0,25,25),(0x2d4c8678c8140a249d06c,25,32),(0x29067e66d6c0c5fc16618,25,33),(0x4fdf76b84571112ef4,25,40),(0x7d3cb302e97d6bf2e9540,25,44),(0x31a60d81e726ab7f11798,25,53),(0xee7321befc81c877f810,26,35),(0x49dc13d2a017a4966f082,26,44),(0x1fac7ab188da801f064aa,26,49),(0x41fe2fb105cced3adf0d2,26,50),(0x48b9d9ea5dfcbd5750970,26,53),(0x3c88270f5a58188805200,27,48),(0x3beec5ce5a62644ee2a3a,27,53),(0x399fc0cf1da0225cdf0e,31,40),(0x4de7899019d5c3eab5f9e,31,44),(0x265b79dd471f159fe1610,31,47),(0x3134ad9320c0054423ed8,32,33),(0xd050dd06e01e8ed88c2ec,32,44),(0x336c39708a0f18437c2de,32,46),(0x34eea20d4c7d7d0ea80c,33,33),(0x17358d335ac5d083798b74,33,35),(0x275cb307807cb0c79fd2ac,33,36),(0xcb8ff750fee3202b9df18,33,46),(0x14603aeaca2d0b8193bca,33,47),(0x390497b96749af9ffbd0e,33,50),(0x1a1092db47af64bb5f4e2,33,53),(0xb7753dcddb0a15a9acee,35,38),(0x3d43160e001ec4c8e1960,35,39),(0x35411d027251299b6edca,35,41),(0x46c7f4f91bfec605fc9e0,36,38),(0x7080e33d15d8ba326714,36,41),(0x6d0e851c541b9be0209e,36,42),(0x41697bd9bda104c63c4e,38,44),(0xf6f92023e9d61f1b6069,38,50),(0x12268748804aaab868cb4,38,53),(0x1d1c32089184ff96d67a4,39,47),(0xb8ba3ad71d6b8a1afb5d,39,50),(0x19f908625de9b03cac6c9,39,54),(0xeb1d075bdcad5a5b39,40,40),(0x30711753f6a1fa9cf917,40,47),(0x33f721a952454bdf7c0a,40,48),(0xbfd8b707b257dfaf9e02,40,51),(0x13d6d73907d6d6aab9114,40,54),(0x6c26541df1f2f37c2965,41,47),(0x532e9dbbb2d2c84e9686,41,49),(0xbd282d1fb2528b4d5af4,41,53),(0x3347ae4130380307a505,42,47),(0x16a1de96b648c3c14d1de,42,48),(0x246fb7b709ec785cea461,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t11607 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11607

namespace W113Vega13.C00.N11609
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11609
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11609.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x86c843b78,0x1001010111201,[.raw 2 0x1f7757d 10 0x1330131013006012d02]⟩,⟨2,0x3ad39714a,0x1001210111001,[.raw 2 0x1f7757d 12 0x1310130012e020708012d02]⟩,⟨2,0xbb7670,0x1001010111200,[.raw 2 0x1f7757f 10 0x1330201310130012d06]⟩,⟨2,0x10aad53992,0x1000120111100,[.raw 2 0x1fdf55f 8 0x133022404013002]⟩,⟨2,0x6cd62d7c,0x1100120111100,[.raw 2 0x17df55f 10 0x1330224020b06013202]⟩,⟨2,0x8170519a8,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x75a143cc2,0x110101000210,[.raw 2 0x35ddff7 10 0x12d0201330131013006]⟩,⟨2,0x866f15b32,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x3eefd4a34,0x11021000011,[.raw 2 0x3d7dff5 10 0x1320201330224020b06]⟩,⟨2,0x30f5d442a,0x111021000011,[.raw 2 0x357dff5 8 0x130020133022404]⟩,⟨2,0x32a314a48,0x1001210111000,[.raw 2 0x1f7757f 12 0x12e02070401310130012d06]⟩,⟨2,0x7216d54c,0x10201000111,[.raw 2 0x3dfdfd5 14 0x1310130012f06012e020b020706]⟩,⟨2,0x45e8f784,0x12011000111,[.raw 2 0x3df5fd5 10 0x132020204012e020b04]⟩,⟨2,0x79920d782,0x110201000111,[.raw 2 0x35fdfd5 12 0x1310130012d06012e020704]⟩,⟨2,0x5d0fbbaac,0x110211000111,[.raw 2 0x35f5fd5 10 0x1300224020206012e02]⟩,⟨2,0x6d6ad42,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11609.length) := [(0xcb0ebc634c,0,34),(0x696879c224,3,3),(0x79d626050c,3,12),(0x349eeb41a0,3,13),(0x16170ae2a4,3,17),(0x35703bcce8,3,33),(0x11faa301e14,3,45),(0x32d07b34b6,3,47),(0x62768451d8,4,49),(0x96cf3e9318,7,34),(0x9775815bc,7,49),(0x22fe4cb050,11,26),(0x880bb8db0,11,29),(0x9879ea404,11,47),(0x9b80456c4,13,13),(0x82a1146b0,13,18),(0x9d7de44c4,13,33),(0xa1c4d8af0c,13,35),(0x1cd6478c70,13,44),(0x235ac8f28,13,46),(0x25c7b6f8e,13,49),(0x3b28cef28,14,34),(0x4f89512b78,14,35),(0x868514418,14,36),(0x1d9467794,14,44),(0x345fbd8254,15,36),(0x6b69152be,16,51),(0xbd4f6308,18,18),(0x10da38b770,22,35),(0xf7a5c3dc8,22,36),(0x1221e32fe4,24,24),(0x99b6a35dc,24,31),(0x202a2c32d4,24,34),(0x1d9467794,25,44),(0x482943c2ec,25,46),(0x1426ac1504,25,47),(0x14116a4b02,26,45),(0x2838166006,26,49),(0x876891434,27,35),(0x2285b55804,27,36),(0xff88b544,29,36),(0x40b2848ee,29,49),(0x8abc11fef8,30,35),(0x9e371c80,31,31),(0x51c6495e4,31,34),(0x44b88cddc,31,35),(0x149cfc7140,31,44),(0x891b6c738,31,47),(0x6595399d4c,32,36),(0x1d9467794,32,44),(0x63be70306a,32,46),(0x69bbb311d4,33,35),(0x78c2e232a0,33,36),(0x11b5ca9218,33,46),(0x9f68ac852,34,48),(0x7af26d3bee,34,51),(0x169153348,35,39),(0xbe02fa3668,36,44),(0x330fca20c8,36,47),(0x485ef58736,36,50),(0x2ddcd732,40,50),(0x9a41010267,44,51),(0x92a292c487,45,45),(0x25473cefa8,45,51),(0x2bb9ade393,46,49),(0x5cc052fb26,46,51),(0x249e33a780,47,51),(0x412e1a1cc3,48,49),(0x518965ced2,48,50),(0x8def47590,50,50)]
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
theorem conclusion : AffineWireTree.Solves t11609 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11609

namespace W113Vega13.C00.N11611
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11611
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11611.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x21a1f,0x12011000011,[.raw 2 0x3df5ff5 10 0x13202012e020b020206]⟩,⟨2,0x3ae36,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x1dc59,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x2e0a1,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x31753,0x110201000110,[.raw 2 0x35fdfd7 12 0x12d0201310130012e020708]⟩,⟨2,40473,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204012e02]⟩,⟨2,46280,0x110201000111,[.raw 2 0x35fdfd5 12 0x1310130012d06012e020704]⟩,⟨2,21183,0x1001210111000,[.raw 2 0x1f7757f 12 0x12e02070401310130012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11611.length) := [(22519,0,0),(41961,0,1),(41738,0,2),(41473,0,3),(42904,0,4),(43237,0,5),(42460,0,6),(42750,0,7),(43233,0,8),(42439,0,9),(43346,0,10),(43155,0,11),(40872,0,12),(21607,1,1),(43029,1,2),(43324,1,3),(42705,1,4),(42418,1,5),(43327,1,6),(42029,1,7),(42410,1,8),(42932,1,9),(42177,1,10),(42844,1,11),(43569,1,12),(0x164978,1,47),(21700,2,2),(43017,2,3),(42392,2,4),(42605,2,5),(42332,2,6),(43117,2,7),(42611,2,8),(42763,2,9),(42517,2,10),(42379,2,11),(43461,2,12),(0x74cb24,2,35),(0x653643,2,36),(0x158e9b,2,46),(21879,3,3),(42855,3,4),(42253,3,5),(43665,3,6),(41804,3,7),(42275,3,8),(42954,3,9),(42042,3,10),(42788,3,11),(43872,3,12),(0xc1da4,3,32),(0x2a62d5,3,49),(21479,4,4),(42645,4,5),(43166,4,6),(42276,4,7),(42658,4,8),(42727,4,9),(42671,4,10),(0xd351a,4,11),(0x7462c,4,12),(14862,4,39),(0x4e015,4,45),(0x974b6,4,52),(21472,5,5),(42235,5,6),(43205,5,7),(42957,5,8),(42578,5,9),(43039,5,10),(42627,5,11),(42163,5,12),(22292,6,6),(40628,6,7),(42216,6,8),(43088,6,9),(41824,6,10),(43428,6,11),(43432,6,12),(22550,7,7),(43192,7,8),(42328,7,9),(43828,7,10),(41877,7,11),(42088,7,12),(0x1fa2ef,7,35),(0x327ca5,7,44),(21469,8,8),(42563,8,9),(43016,8,10),(42603,8,11),(42148,8,12),(21435,9,9),(42408,9,10),(42825,9,11),(43072,9,12),(21748,10,10),(42458,10,11),(41908,10,12),(21566,11,11),(42609,11,12),(0x4934b,11,13),(0x8358f,11,26),(0x7bef0,11,33),(0xecdc1,11,35),(0x269c4c,11,36),(0x1a2ad4,11,45),(0x14b1f7,11,46),(22171,12,12),(0x26496,12,26),(0x14042a,12,49),(66421,13,13),(25367,13,15),(0xfe5d0,13,35),(0x33373,13,44),(71776,13,45),(0x69e5c,13,48),(0x5b21f,13,51),(0x3c9f2,13,52),(0x6a01b,14,35),(0x38f01,14,36),(678,14,44),(97435,15,36),(0x42c4e,15,50),(0x220b1,15,52),(0x2c215,17,35),(2203,17,46),(24486,18,49),(0x42197,24,24),(0x93566,24,49),(0x2c3b2,25,29),(0x293a9,25,32),(0x22605,25,34),(0x67db6,25,35),(0x73c41,25,44),(0xe1c50,25,46),(0x6d569,25,49),(0xb5e49,26,45),(0xb371c,29,36),(0x7a926,30,35),(0x192a3,32,35),(0xbe944,32,36),(0x38e7f,32,44),(0x854f1,32,46),(0x107cc1,32,51),(0x14d52d,34,36),(0x2216af,34,52),(84814,35,41),(0x24f90,35,45),(19473,35,48),(0x23b8d1,35,52),(80701,36,44),(0x8c48e,36,45),(0xc3166,36,49),(1534,40,49),(41729,44,47),(0xa51b8,44,49),(0x49819,44,50),(0x3ec94,44,51),(0xeef07,44,52),(85088,45,45),(0x1b40ac,45,52),(0xa6d36,46,52),(0x62b39,47,47),(0x4a158,47,48),(0x86f1e,47,51),(0x1780db,49,52),(0x1dfde,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(803,![35,-23,-8,-33,-4,16,-38,40,16,-11,27,-8,-38]),(631,![21,23,30,-31,-40,6,-16,-12,6,16,-35,12,6]),(90463,![4,0,-2,-1,1,0,3,-4,0,0,-1,2,-2]),(345,![40,-5,-25,-6,12,2,28,-36,2,1,-5,20,-23])]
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
theorem conclusion : AffineWireTree.Solves t11611 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11611

namespace W113Vega13.C00.N11615
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11615
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11615.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x30ee98efcddb780,0x12011000011,[.raw 2 0x3df5ff5 21 0x132020a3605340a220220021d0418020f0a0b0f11]⟩,⟨2,0x249ec337f4eab4d4,0x112011000011,[.raw 2 0x35f5ff5 17 0x1300205360a3402210220041802160f0d]⟩,⟨2,0x8ea8da0bcb2001c,0x10201000110,[.raw 2 0x3dfdfd7 14 0x12f0201310130012e020b02070a]⟩,⟨2,0x24bad498a3c50478,0x110201000110,[.raw 2 0x35fdfd7 12 0x12d0201310130012e020708]⟩,⟨2,0x2376f85e8611ed84,0x1002100111100,[.raw 2 0x1fdf55f 17 0x5360a3402210220041802160f0d013002]⟩,⟨2,0x20eab658f8f9e9c,0x1020100111100,[.raw 2 0x1fdf55f 29 0x5350f340a310a2f0a2c0a2302210620021a0216060f020d1e19013002]⟩,⟨2,0x26b98ca241d5c188,0x110101000210,[.raw 2 0x35ddff7 8 0x12d020137020304]⟩,⟨2,0x245417ee1b5b9dc0,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x8bd65b52c550004,0x110201000111,[.raw 2 0x35fdfd5 27 0xf37053619330531142d02210220021f021b02162815012e020704]⟩,⟨2,0x1f3e67e2f7681c,0x10211000111,[.raw 2 0x3df5fd5 29 0x73377332323101a52f03295024561f0a190a180a0f029815012e020b04]⟩,⟨2,0x633d06031d7d3e0,0x110211000111,[.raw 2 0x35f5fd5 17 0x1e3705301e2d01290a24161f3c0d012e02]⟩,⟨2,0x119c9d28a87792f4,0x21011010011,[.raw 2 0x3f75df5 12 0x13202040401350222020b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11615.length) := [(0xdff8df01ad327b18,3,13),(0x48c7072ba9dc3340,3,32),(0x98860c641ae21db0,3,33),(0xd60e5673dbfd6c7e,3,53),(0xff5403aaaf7acb8,4,33),(0x1d7ff1ae627aea50,7,27),(0x2535938c5511c0590,7,34),(0x1db60b7617b1f346c,7,44),(0x21f423d909cca6e8,11,21),(0x2cbc56e2d4aa6350,11,26),(0xccd0dcee472f0e8,11,38),(0x23d41773ce947d98,13,13),(0x760270cccf05998,13,33),(0x121221aaf21e34c14,13,35),(0x14154485a9384c16,13,44),(0x5b3747013efb3038,13,45),(0x3306fd4d8b47a67a,13,46),(0x5a20a57fae8f271e,13,51),(0x17178d2b2f2b1a40,14,35),(0x12c3bc0965a83b7c,15,24),(0x12c847d219b94504,15,26),(0x2bbc310e09742c58,15,31),(0x147f06648e571bb0,15,55),(0x134feaa860f29bac0,16,35),(0x53d337d713b9adf4,16,53),(0x3533322142c79718,24,24),(0x22083f1a366acf0c,24,36),(0x4ccf701cb464639e,24,53),(0x9f4f3f04bef1874,24,55),(0x4cd1129c3a22ccd8,25,32),(0x2eae249e4ce733e4,25,35),(0x4c46c78b61cb8daa,25,44),(0x1eb26d1b1aa14212,25,46),(0x6cc60901be3a218,25,48),(0x613ddde7de6604c0,25,50),(0xeaa5543488df6e6,25,51),(0x8ab234011c77cd68,25,52),(0x32aac2cf26202340,25,54),(0x7e60ade62de2f5f4,26,35),(0x2df07236da9a7da0,26,45),(0x37fcae3af87e97f6,26,54),(0x25ef979daed6364,30,53),(0x134577bfa96ef49a0,31,34),(0x367f359910198ae0,31,47),(0x6527c84ac977ccd4,31,51),(0x127378c31b011238,31,52),(0x181a36ce4f013566,31,53),(0x62f025a01e8ceac4,32,35),(0x63ff228d1657046c,32,36),(0x1e2ddb8d7655844,32,40),(0x1046fa9adf8d5150,32,44),(0xd0b692d5ab4c2a0c,32,46),(0x10826c42cb850f5a4,32,51),(0x34d15c93419416,32,53),(0xe170d2a08a68fccc,33,35),(0x4ce8e9831d35afec,33,36),(0x37469897c4f1884,33,45),(0x1a1eee3bd2f5593a,33,53),(0x2571d80a4a1b88f84,34,55),(0xef8caf6a61fd780,35,39),(0x16dfacfed5ed4f6a4,35,45),(0x73139f2ea3df7ae4,35,54),(0x2c4da8ca297f09d4,36,50),(0x2143097dc66cc74f2,36,54),(0x8d55c6ff00d59388,36,55),(0x3ab7bb36bfef8a,40,40),(0x388a6a3f33fa38,40,50),(0x80abb1792bf378c,40,55),(0x1466cca122594835,44,53),(0x76ed7b1abe3e99f6,44,55),(0x8de02f49d7f68b14,45,45),(0x22bf010d905caba4,45,47),(0x5803cadb81c7d84,45,54),(0x240dbf65fe0b4528,46,54),(0x8d555d60bdeceb0,47,54),(0x318d4617ce3845ec,49,49),(0x11db34c6acb9717c,52,54),(0x8e68da55190f7a4,53,53),(0x3d27bfc5824b4d0,53,54),(0x40060bd6952c8a09,54,54)]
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
theorem conclusion : AffineWireTree.Solves t11615 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11615

namespace W113Vega13.C00.N11618
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11618
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11618.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x124afae63ba9f5f0153c95a,0x21011000011,[.raw 2 0x3f75ff5 29 0x132021436053528340a330a2c1e2314220c2108200216180f040e4119]⟩,⟨2,0x152d9376568273c81b78128,0x121011000011,[.raw 2 0x3775ff5 29 0x1300205350f340a310a2f0a2c0a2302210620021a0216060f020d1e19]⟩,⟨2,0x4fc9c98ea5912d0590c169,0x12011000011,[.raw 2 0x3df5ff5 21 0x132020a3605340a220220021d0418020f0a0b0f11]⟩,⟨2,0x151cd5e0f6c66bbe7dc2d3d,0x112011000011,[.raw 2 0x35f5ff5 17 0x1300205360a3402210220041802160f0d]⟩,⟨2,0x37fc882905e557af2a4004,0x110201000111,[.raw 2 0x35fdfd5 12 0x1380133012f06012e020704]⟩,⟨2,0x443555c3d13bff1c404ac8,0x110101000120,[.raw 2 0x35ddfdf 10 0x12d0201390222020306]⟩,⟨2,0x3351abf6f3c70342438d728,0x1002100111100,[.raw 2 0x1fdf55f 17 0x5360a3402210220041802160f0d013002]⟩,⟨2,0x335d750d891298c024bf5,0x12011000111,[.raw 2 0x3df5fd5 12 0x1380132012f06012e020b04]⟩,⟨2,0x6208eff9da8ab9c889032d,0x112011000111,[.raw 2 0x35f5fd5 10 0x1380132012d06012e02]⟩,⟨2,0x847fe37ea52107814393be,0x10201000111,[.raw 2 0x3dfdfd5 19 0x138013301320131022f020b012e020b020706]⟩,⟨2,0x11388e58175e640c30fd3e,0x10101000210,[.raw 2 0x3dddff7 6 0x12f02013802]⟩,⟨2,0x3b1212360d5d67480009042,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0xab463eea93ec63a10c694e,0x110101000021,[.raw 2 0x35ddffd 17 0x133020537052d0a23041a0418020d0a0d]⟩,⟨2,0x31300882765f8e73e8bcbf4,0x1001010110021,[.raw 2 0x1f775fd 23 0x1390222040a3705360f2d052c0420021f021a02181911]⟩,⟨2,0x4f058de59a4cfa169d927e,0x1101010110021,[.raw 2 0x17775fd 12 0x1390222020b06012f020304]⟩,⟨2,0x93b47360a58e0ae210fc7e,0x110101001120,[.raw 2 0x35ddf5f 23 0xa3705360f2d052c0420021f021a021819110139022204]⟩,⟨2,0x91d54d2d24bf0df9032efc,0x1001200111000,[.raw 2 0x1f7f57f 12 0x12e0201380133012f020708]⟩,⟨2,0xac14097ad20967f254cca,0x1101010111021,[.raw 2 0x177757d 12 0x13901380137022208012f02]⟩,⟨2,0x9f881c5a4e74e67da94488,0x2001011010011,[.raw 2 0x3f75df5 10 0x1390201350222020b06]⟩,⟨2,0x2bbd4dca51d636b5755714,0x2101011010011,[.raw 2 0x3775df5 10 0x139020b040135022204]⟩,⟨2,0x8235ce2460cbb221c19580,0x1001200111001,[.raw 2 0x1f7f57d 17 0x138013301320131022e020b012d020704]⟩,⟨2,0x9e9218a1cdf31451bfea20,0x2010100101100,[.raw 2 0x3ddf75f 10 0x1350222040139020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11618.length) := [(0x81f383800a90db758d012,11,39),(0x25a2b63d65e2e784328ab2c,13,13),(0xf2a3c5e0d32b87aefd4a40,13,33),(0xec82b8606ee94027f01726c,13,35),(0x38c627bd796e7499d014244,13,44),(0x3fd89131977ba30b7e00aee,13,49),(0x5b4c0a95fcc9c2b82e05a8e,13,51),(0x89136d4923ea728cd35fbc,14,15),(0x76cd684d08c13866d15bac,14,55),(0x3ac280bac84249d8a7dc98,15,15),(0xb35818c9935435f170f740,15,22),(0x3f92701e2c21b31f06b00,15,40),(0x2a3596b6d21cbc7b19a130,15,44),(0x40175315c357412cd58efe4,15,49),(0x5947360a6ab84b0adc0aba,15,56),(0x85e9b598c897b8371a1b94,16,31),(0x50c759bb99bcf7d831f728,16,45),(0x292d86ce902d1c7e0a3b34,17,54),(0x236a533e0a75e13015a4720,18,32),(0x1480a3be80787d21a9c0a98,18,33),(0x1c628b7a0abb31d10c356c,20,32),(0x3484b10c26c1c07514c6b8,22,31),(0x64dc73c272596683fb9cd0,22,32),(0x41fdcabef095b75d28cc10,22,57),(0x5975e0513a0209eb479cf76,23,52),(0x7793b9eb39bd046b4cf7cc,23,53),(0x3199718845bd00b6594cb80,24,24),(0x12219ac26850753ab75e3c,24,40),(0x12f1e0ace9c91422bfee6ac,25,29),(0x10814dfd8c14c6cb917eff8,25,35),(0x3c6cff5d63960ed4ca0d978,25,44),(0x6224a9eca360584973dfabc,25,52),(0x4777f91f478e49dc7fd8e48,25,54),(0x198009d0a2152383ad611118,26,35),(0xf68a6ec5d5e9645788a78,26,49),(0x93e92a2aa8b5bd5b126c484,26,53),(0x5b14ee60b1fc1d186c53e4e,27,50),(0x1c59b4fc714a38b5f253d90,27,51),(0x2eb8c58537aff5650c6a06a,27,52),(0x6bdfca4daa07bb32ccceb88,28,57),(0x14240b9ac64fe6efb6f650,30,47),(0x157977f0001241b37258988,30,53),(0xbb51e7980057ea7aaad5cd8,31,34),(0x49e892f81e16b920935aeb0,31,44),(0x289199399976d31041b42be,31,45),(0x518a9687be5d7d59a60d00,31,51),(0x19c7eaa9a1d82c774eac6ca,31,53),(0x9d24053f2b05a541564c90,32,32),(0x37f0288b5dfa50fe6f6760,32,39),(0x2e7bbcd86b0ec6ccb861fc,32,40),(0x1698f63efbbc68ceafb21a,32,46),(0x188df5e934a0c166a04e41c,32,53),(0x133e4b50f27028e816ac090,33,35),(0x728a07636596e77fdef5146,33,49),(0x83d087a78510c4361edcee2,33,51),(0x116a768c31817d92f0ef6c8,33,52),(0x5053b8f20f6434fd288cba,34,38),(0x32e44c66779a3140b5bd030,35,41),(0x183024b17e53ba8245cd42,38,44),(0x288a66079c508145691305,38,49),(0x6b69a48f69b0cc194aa435,38,52),(0x71ba10f5a62990eb3aff1,38,55),(0x37035ceff397c2c9afe634,39,45),(0x219f50bfb9856ebf06a61a,39,53),(0x43e15b2c1764c28dba0a54,40,44),(0x15b3699500392788e8ff75,40,50),(0x5280559407a0d8f89a88d26,53,53),(0x37a1b0927565bbcad3510da,53,55),(0x85f64b0ec53830d3105b4f9,54,54),(0x196469d0d170e31e26139d5,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t11618 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11618

namespace W113Vega13.C00.N11619
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11619
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11619.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x75ef3546a48d4c38616,0x12011000011,[.raw 2 0x3df5ff5 23 0x13202053905360534021d021a02180211020f0a0b0f13]⟩,⟨2,0x39cb8b133795550e8fa,0x112011000011,[.raw 2 0x35f5ff5 17 0x1300205360a3402210220041802160f0d]⟩,⟨2,0xb70a66d3a6d3719c798,0x110201000110,[.raw 2 0x35fdfd7 17 0x12d020138013301320131022e0407020d]⟩,⟨2,0x2c42a25c5d30ee7fa4c,0x110201000111,[.raw 2 0x35fdfd5 12 0x1380133012f06012e020704]⟩,⟨2,0xd5e3432fb20b8ee346e,0x120100101100,[.raw 2 0x37df75f 25 0x13902053205311e2f052c012802200a1a02190218100d2815]⟩,⟨2,0xfdb7e154b3cf8fa5b66,0x110100201100,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩,⟨2,0x1ef8bc0aac18936b714c,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x64b6c6de9fb383cbc34,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x14dac7c298cdd5b90e38,0x1002100111100,[.raw 2 0x1fdf55f 17 0x5360a3402210220041802160f0d013002]⟩,⟨2,0x573b73712f70bfa562e,0x1001010111120,[.raw 2 0x1f7755f 17 0x537052d0a23041a0418020d0a0d013302]⟩,⟨2,0x5ab6cf6a1494d0d2340,0x110101000021,[.raw 2 0x35ddffd 17 0x133020537052d0a23041a0418020d0a0d]⟩,⟨2,0xa5d842ac334aa79f1a,0x1020100111100,[.raw 2 0x1fdf55f 29 0x5350f340a310a2f0a2c0a2302210620021a0216060f020d1e19013002]⟩,⟨2,0x5325508418b8e56626c,0x1001001210011,[.raw 2 0x1f7ddf5 27 0xf360a351e34053332230a21041d1419041602133c150139020704]⟩,⟨2,0x35edf38221ebb3b233e,0x1021001010011,[.raw 2 0x1f7ddf5 29 0x5360a3519340f320531052f052c1e230821021a0a0d1e170139020704]⟩,⟨2,0xf0850b5f65e1543e3b0,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013902]⟩,⟨2,0x2e8325945367640c44c,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020139020404]⟩,⟨2,0x1478fa8db2473e86998,0x1001011200011,[.raw 2 0x1f75ff5 18 0x136013401320224022302070c0139020404]⟩,⟨2,0x1951cb76732213139f8,0x1001200111000,[.raw 2 0x1f7f57f 12 0x12e0201380130012f022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11619.length) := [(0x440e4bc16867240681c,4,40),(0xa298e5e5cf22e636304,13,13),(0x1112d419e36eff97ec44,13,33),(0x32ae26754bf705603b90,13,44),(0x977a352242b62dda6b2,13,48),(0x190ea3274468193e6c70,13,54),(0xb8812302531f7a86500,13,56),(0x3d0a1e4211ac93c4cb8,14,44),(0x404b330fdba51af2b034,14,57),(0x3a1d0a7f2a167bdd76,15,44),(0x815469242ed6ab7abf2,15,56),(0x27a54026fe306387c998,15,57),(0x16cb7fe6f04debe20bb8,16,35),(0x33d394d5d0075461b82,16,54),(0x18e461672eab826f938,17,54),(0xba9745b3572ad1ea820,18,25),(0x2a083924e539d01dbf0,18,32),(0x1a72dee498aa0b3cf458,19,54),(0x2991e95a4cf52698316,20,53),(0x3d0a1e4211ac93c4cb8,21,47),(0x81aae333f0d5aab65bc,23,32),(0x8d8aebbcfa0a502c680,23,49),(0x30a7161415d9ee5723a,23,52),(0x1dc24ba0aa2015d30f8c,24,24),(0x20edd3ba463241ce2768,24,35),(0x172d3e5f15f8dc0a448,24,38),(0x1b85ca8f60d654bfeb4,24,40),(0x2865daca4765959d272,24,53),(0x181229e6593a15df3d1e,24,54),(0x452d6a4d38df81a2c9c,24,55),(0xd33f53d1add3aa5facc,25,25),(0x23565b57691a75d6e8c,25,26),(0xcba85c9028f2eeefa30,25,29),(0xe3abed85ca4c8ae0144,25,33),(0x1253acfea3739cad3bd4,25,47),(0x13ae521d2492103d83a6,25,49),(0x53f3c6b90ea20ba9466e,25,50),(0x73affb19215b5808982,25,51),(0x3c07b091e2c0c6e42718,25,54),(0xf42a2213fb25446bba0,26,31),(0x85d8e2636eace3dfc868,26,35),(0x42528e771ab77f673edc,26,36),(0x3864afae1723d7427022,26,53),(0x21f4204030f83673f462,26,54),(0xc00b3a9e573e2304210,27,51),(0xa6722afcfb05a96b5a0,28,32),(0xb78e7d24fcddb4f56a,28,49),(0x7b863868c10f3e54848,29,32),(0x3f4c7ca81fd52fb10ec,29,50),(0x20f136a0316bb8aa6610,30,35),(0xdf53cc5a062681b4b1a,30,47),(0xa351a57060d33247c2c,31,51),(0xa5bbfb70bd9680cc540,31,55),(0x31d8cef65cf03ede260e,31,57),(0x10d80f639b11db9bf8c,32,32),(0x50f5b972552cec74a6c,32,33),(0x3aed8031035d33489136,32,46),(0xe082479776da7cf52e8,32,55),(0x1887e0b13f2500d79178,33,35),(0x1b53b28de9f639989e1e,33,49),(0x3bedf141a3d46faa1ca4,33,51),(0x27bcd73ed75928226c0a,33,53),(0x26c2d4d35e4bdb5e4b3a,33,54),(0x19906e0134caf93b698,38,53),(0x1391d0bfe672434383d,39,47),(0x108aab56931306e0efe,39,54),(0x6c1c9fec3660d2b364,40,49),(0x1dafee590c973c131ba,40,50),(0x2060f440c6b2bb5d30,40,52),(0x1b8f3be0a1918a41111,40,56),(0x1f221e18fadc7930ab92,44,53),(0x190a7a1dd60b433cf8ea,44,56),(0x13320357ac3ec9785c3b,45,54),(0x531c5096af8141c16407,50,51)]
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
theorem conclusion : AffineWireTree.Solves t11619 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11619

namespace W113Vega13.C00.N11621
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11621
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11621.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3105f755a0a789d4828,0x10201000011,[.raw 2 0x3dfdff5 36 0x13801330132013102090530021e021d041b061a1218041204110210060f020d460b3719]⟩,⟨2,0x23674b916cb26189870,0x110201000010,[.raw 2 0x35fdff7 23 0x138020b0401af31042a0b282821461b6e1a6e1803c20f]⟩,⟨2,0x6f006137b427104b0e,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x36383f684f740c3233e,0x110201000111,[.raw 2 0x35fdfd5 12 0x1310130012d06012e020704]⟩,⟨2,0x1fe91de746637f6ffa0,0x10101000020,[.raw 2 0x3dddfff 23 0x138020536021e021c021b101a0213040f020d320b2313]⟩,⟨2,0x238db0c16aaec4b8646,0x110101000020,[.raw 2 0x35ddfff 22 0x138020b04012a012901280127012614215a1a01af0f]⟩,⟨2,0x38e41e93c36c1f51f36,0x21011000011,[.raw 2 0x3f75ff5 29 0x132021436053528340a330a2c1e2314220c2108200216180f040e4119]⟩,⟨2,0x24b641c7ecb8fd55a28,0x12011000011,[.raw 2 0x3df5ff5 21 0x132020a3605340a220220021d0418020f0a0b0f11]⟩,⟨2,0x222e0873927d41c224,0x12011000111,[.raw 2 0x3df5fd5 10 0x132020204012e020b04]⟩,⟨2,0x1639157e54c104083c0,0x112011000011,[.raw 2 0x35f5ff5 17 0x1300205360a3402210220041802160f0d]⟩,⟨2,0x6b169c22f8d9570daf4,0x1002100111100,[.raw 2 0x1fdf55f 17 0x5360a3402210220041802160f0d013002]⟩,⟨2,0x182b4bfb437db56bab2,0x20101000010,[.raw 2 0x3fddff7 20 0x138020139013401310130012c0223020b020210]⟩,⟨2,0x2a3b8c2f35d1899b2c8,0x1001210111000,[.raw 2 0x1f7757f 12 0x12e02070401310130012d06]⟩,⟨2,0x5e7dc3804088caab86,0x1001010111121,[.raw 2 0x1f7755d 22 0x12a012901280127012614215a1a01af0f0138020b04]⟩,⟨2,0x200e2e68a2b67814e40,0x1021010111101,[.raw 2 0x1f7755d 20 0x139013401310130012c022302020e0138020b04]⟩,⟨2,0x301f20c2e75cf201f6,0x1001001200011,[.raw 2 0x1f7dff5 16 0x13601340132022402230a0139022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11621.length) := [(0x416167d379d75634cc,0,40),(0x1c0c14ae6dd53c7038c,11,38),(0x2a7473537b94a9771a0,13,13),(0x33fa8ab3c3242e5e770,13,26),(0x5b790a3609fea81fb4,13,33),(0xcb0dac9d79a3babc854,13,35),(0x57cdd55a26611eb86c,13,40),(0x7cfbacc13e29a3b33c0,13,44),(0xd91fc7be0a20f2889c,14,31),(0x49fa7d839387e70ae4,14,50),(0x1237a06135fb1c5abe4,15,15),(0x173ae32d17eb82fa32c,15,26),(0x26a80bd911e435f3010,15,31),(0x1a5104c9818b862e8c8,15,33),(0x3a40310b5b412aa2d64,15,54),(0x5e179abf55d02383ac2,16,53),(0x63f84b83197afb26e52,16,57),(0x5333a56d1cce1aefb98,17,54),(0x152034964aacc5bfd62,18,49),(0x1732b9b7980dff57c8c,18,53),(0xad1aea986f59ab8358,18,54),(0x99948a071017682bef4,20,35),(0x1c663603203ae2d42d0,20,56),(0x2488310c696ad8fdf16,20,57),(0x19e40db449e846c7b18,21,49),(0x7e1d6b7394a3b599ac,22,31),(0x3c581942f1dd434c38a,22,49),(0x10d17ff800cbe90bd96,22,53),(0x3901e92277acd44c6b4,23,35),(0x141590a689007ebb3bbe,23,52),(0x6e511534620fca806cc,24,24),(0x37e40b7040684a87bf0,25,29),(0x779218c3549bbd994dc,25,32),(0x37b4834bd6474e03ba8,25,33),(0x119a453a841dceb5c246,25,44),(0x2593f3a5900c054be1c,25,52),(0xc8c0c2be8135784d8f2,25,54),(0x30594dd41de797c68534,26,35),(0xeb2aad2e1304c3c1008,26,53),(0x1d390543ea4e91a2c74,26,54),(0x5bea0bcb5af66e7e770,27,48),(0x25cefb023a583ee700a,27,52),(0x90636c28d6cb091afc0,27,56),(0x83862b07dc166f2f21c,28,57),(0x8cd399a55008bfc77ce,29,51),(0x37fe78f6b05f253782c,29,56),(0x18a5cc4abe17999f4fe,30,53),(0x328d735e81c78b34dbc,31,44),(0x4a4ef62fc8d1efad3c4,31,49),(0xdddfefa1dbc7a60d4,31,52),(0x871c101d245544cb000,32,36),(0x48eb5be929d05d81ecc,32,49),(0x5868b67a308abd989bc,32,53),(0x540e6c8bba898742cea,32,54),(0x2f254d403ba80bd4284,33,33),(0x1f435819129136dbd028,33,35),(0xe9225569f8a6f236fda,33,49),(0x795ad7e8d8a078d441e,33,55),(0x6cf3aadc3cd27e29c96,33,56),(0x3a614716ac423784aa6,35,39),(0x15994e5d50f10436518,35,40),(0x5ab2036a91c45868e0e,35,41),(0xe6c6daffa5405fe1cd,38,52),(0x83d795dd45382ac964,39,49),(0xbe29662614618147ab,39,57),(0x11e0cc2e9466176fa1f,40,49),(0x1116835f6b6c153dee3,40,50),(0x12a77a6237d885434ed,40,57),(0x2b7e81d2fdd095ea61,41,57),(0x4e39561b898ca29336,42,49),(0x8924328c8c796b28cc,42,50),(0x1905e274a5b0b78b10ae,46,57),(0x1ab3f69a4a71db5fac2,47,47),(0x8443b37cbf75a943e55,53,53),(0x80aad1099b3b7bb1b59,53,55),(0x2488b9e4dfbb6ff21a6,54,54)]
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
theorem conclusion : AffineWireTree.Solves t11621 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11621

namespace W113Vega13.C00.N11622
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11622
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11622.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x270cc4ff7b65a806ef7ea,0x21011000011,[.raw 2 0x3f75ff5 25 0x1320214390f3605350f3406210a20041d0416180f020d3715]⟩,⟨2,0x51b699496b4dcc2c3faf6,0x112011000011,[.raw 2 0x35f5ff5 17 0x1300205360a3402210220041802160f0d]⟩,⟨2,0x4ddff4fa6b14ca9ea9514,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0xe1a4fb7b10f0607a70d8,0x110201000111,[.raw 2 0x35fdfd5 12 0x1310130012d06012e020704]⟩,⟨2,0x524480a47a9f5875b64e2,0x1002100111100,[.raw 2 0x1fdf55f 17 0x5360a3402210220041802160f0d013002]⟩,⟨2,0x11cd0bcbe4cfae6f924e,0x1020100111100,[.raw 2 0x1fdf55f 27 0x53905350f340f310f2f0f2c0c20041a0216080f040d2817013002]⟩,⟨2,0x2b954b1e89bae9470a83a,0x1001010110021,[.raw 2 0x1f775fd 25 0x13902070204060a3705360f2d052c0420021f021a02181911]⟩,⟨2,0x5ef98501890435287a1ba,0x1001010200011,[.raw 2 0x1f77ff5 24 0x139020704012a012901280127012614214620141a01af11]⟩,⟨2,0xbb09751f1709e9af75e,0x1001010111120,[.raw 2 0x1f7755f 17 0x537052d0a23041a0418020d0a0d013302]⟩,⟨2,0x1faa5d0fd3e05be6352aa,0x1001210111000,[.raw 2 0x1f7757f 12 0x12e02070401310130012d06]⟩,⟨2,0x234a9a5f42bb519e19d2,0x1101200111000,[.raw 2 0x177f57f 19 0x12e020b04013301320131012f04070202020d]⟩,⟨2,0xa6afe4fd5368a52f1af8,0x1101210111000,[.raw 2 0x177757f 14 0x12e020b02070601310130012f06]⟩,⟨2,0x234fef0283fb5365ab4cc,0x110101001120,[.raw 2 0x35ddf5f 25 0xa3705360f2d052c0420021f021a0218191101390207020406]⟩,⟨2,0x3d58dcd3289311b0076c,0x1101200110000,[.raw 2 0x177f5ff 33 0x134020b040a38053528320a312d2f08210220261f0e1a0218121708160a0f781b]⟩,⟨2,0x26f489716723f57d8622c,0x10101201100,[.raw 2 0x3dddf5f 27 0x5390535053305320a230420021f04180a110139020b0207020408]⟩,⟨2,0x3698344863a630c204fc2,0x110101201100,[.raw 2 0x35ddf5f 27 0x5390535053405300a230420041f02180a0b0a1301390207020406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11622.length) := [(0x1f93f3fc5e7da761f98e6c,7,22),(0x1b7b1cd29b7c7dd032000,7,28),(0x16d364cd685aaa21d04bc,7,40),(0x101ce06ec84edf77e68ea,11,38),(0x8d3a767a9af5b5e8fbf8,11,39),(0x314a0d67e809587429924,13,13),(0xf0f50dd53d28c6e298fc0,13,35),(0x69bde7c54bf221078e18,13,40),(0x4025c0a5b01c66a5e468e,13,44),(0x28fffed9f3e718f51dfca,13,55),(0x8c16f09d5ad0c7f7e9c2,13,57),(0x97086a7d205c779a1cdc,14,32),(0x8da381e22c3d4e2ea700,14,55),(0x67fd60e37a9a929bf8466,14,57),(0x1857d275de21b76ecb04c,15,15),(0x48624812a09da709f9d00,15,26),(0x7550a9c23089c96c41d80,15,31),(0x90a0db3afbf08718c26f4,15,35),(0x4e8ac4c8e87d6665cca18,15,54),(0xf8e3c2f59fa4b952bdb6,17,54),(0xec6dcff507f5eb04bb0,18,18),(0x10bd585983d5162c1f8f4,18,54),(0x203ca0bea3140da705e4c,19,54),(0x585232dcd7b14b0c3ee3c,22,53),(0x3f2202957ab81751f12cc,23,52),(0x2d02043949212ac03159e,23,53),(0x2bee0f373a0132f63a56,23,56),(0xb12fb270e64523ed82fa0,24,24),(0x24f6a4c9e96a4c06ef8a,24,40),(0x1e6f80899bd7a5c1b66bc,25,29),(0x3128112d284e3a630c0d4,25,44),(0x1e4e7e30312e116af2ab2,25,50),(0xdda715e9b4a1136ad8222,25,52),(0x103e8928a3e5075098d06,25,56),(0x8b7c08d1cd22c37475616,25,57),(0xe14dadb4b7fcd323b5ee,26,44),(0x2d2c42c095c03c06b2f8,26,49),(0xecf0930a27757828d8514,26,57),(0x645729fbae9db9dd0cfe8,27,48),(0x2cd136c8699a3a66edfc0,27,56),(0x30bd1b4c400979071ac74,29,31),(0x3f0c618d43095605c7e48,31,44),(0x494d1e2a196fdb0e00a4,31,52),(0x25c13228ff1d25c5bc70c,31,56),(0xac137fc850b147be8a498,31,57),(0x90d200b5aa03036af684,32,36),(0xa0878430337a586026b2,32,38),(0xab080990c6d343eb6902,32,40),(0x40e4127373f6224785b2,32,42),(0x601155ab5d226d9f9b344,32,52),(0x4744923a7d1225dffce80,32,53),(0x9ae8480dde73bf831b09e,32,56),(0xe54c5aab0975ac180034,33,36),(0x85e0d3860081ad7b3337c,33,49),(0xcbf595d8f04224a9c158,33,51),(0x4bef568e45e45aa269d4c,33,53),(0x373a9a81f9abc829b0854,33,54),(0x2e31eba852c86c8d11db0,33,55),(0x15ab2964f50db7ebceafa,35,38),(0x133c41689a203c2e0a28,35,39),(0x49a0d1f17b6f4e057a1c,35,41),(0xad538f73560ac03072dd,38,52),(0x89a7377fd7cff87caee7,38,53),(0x718916fa0e1ceb209da7,38,56),(0xab6b556b735391aa9fe4,39,53),(0x6b359b060729dca1b4,40,40),(0x8a81c99a4bef8ef5a9d,40,50),(0x245b139bfa19e8c1c85e,40,53),(0x9c558444b6c691f3e11,40,56),(0xf279365d1e9af4a870c,41,50),(0x37f5d1143d8aa2952a72,42,48),(0x194f3d3ec0ef173f7a54,42,50),(0x13fac2ec6f6710efc102c,44,49),(0xe0f92ab69bb99c7ae218,49,54),(0x1d19304ced18dcf21ab52,50,50),(0x45efd30e03430c8eabecb,53,53)]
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
theorem conclusion : AffineWireTree.Solves t11622 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11622

namespace W113Vega13.C00.N11624
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11624
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11624.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2a97240e79d90104e4,0x10201000110,[.raw 2 0x3dfdfd7 25 0x12f020a3714360f34142c0c1f061a021906180e12500b2d15]⟩,⟨2,0x7a1039a4a90c83440,0x10201001110,[.raw 2 0x3dfdf57 23 0x12f0203040a3705360f34052c061f02190212140b0f11]⟩,⟨2,0x5354aa2e2ea4836c6,0x110201001110,[.raw 2 0x35fdf57 29 0x12d02030423370f3637340a33053205310f2c101f021a041908173c17]⟩,⟨2,0x16caf6fa7a48066888,0x10101000210,[.raw 2 0x3dddff7 8 0x12f020137020304]⟩,⟨2,0x6379f5ac201a26804c,0x110101000120,[.raw 2 0x35ddfdf 21 0x12d0205360533052e052c061a0419140b14031411]⟩,⟨2,0xfc14d0234acb5d6ba,0x12011000011,[.raw 2 0x3df5ff5 10 0x13202012e020b020206]⟩,⟨2,0x6e7e6c332baf7dfeb0,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x2bb3d4fbadd37caf2,0x10201001111,[.raw 2 0x3dfdf55 16 0x1310130012f0203080134020b020706]⟩,⟨2,0x4959307dc877481fbe,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x25c23efb90a2d42d52,0x1001010111021,[.raw 2 0x1f7757d 21 0x5360533052e052c061a0419140b14031411012d02]⟩,⟨2,0xb010e0cd2cf1c13ea,0x1001210111001,[.raw 2 0x1f7757d 23 0x5370a360a340a2c061f041a0218021706121913012d02]⟩,⟨2,0x1ba4ec81f20222eea,0x1101010110201,[.raw 2 0x17775fd 8 0x13702012f020304]⟩,⟨2,0x5c0c3275371d9547c4,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x30d85aa63f520a3590,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x1e9cff744c8a3fe3e,0x1020100111100,[.raw 2 0x1fdf55f 21 0x5360f35143414230821021a0416060f1e11013002]⟩,⟨2,0x5d49af3289a81355e,0x1001200111001,[.raw 2 0x1f7f57d 12 0x1310130012e06012d020704]⟩,⟨2,0x37ec16df674bd3d52,0x12101001010,[.raw 2 0x3dddf77 12 0x130012f012e020308013702]⟩,⟨2,0x1ce239c5e24673e6aa,0x1020100101100,[.raw 2 0x1fdf75f 10 0x1350222040130020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11624.length) := [(0x1dc3c7d5d423405d2bc,3,13),(0x826e3ce5e8bb71e7f8,3,25),(0x67337d7cecf9b2c14c,7,22),(0x44d056888bea3a5277a,7,44),(0xa317af689e5331640,11,13),(0x64783098749dc91af0,11,27),(0x6f346c21ad64105ef8,11,33),(0xf7200624e422ed794,11,38),(0x40a8a1c51fec6da7a8,13,13),(0x30eae04b2523730e3f0,13,35),(0xc184f22058402fc1fe,13,44),(0xcdb60fb60f1c603f0e,13,51),(0x26eb68e6d9f63d5874,14,51),(0x2b555e5999c3f38ec4,14,54),(0x1ccd4453945ebb01d4,15,26),(0x2ca7da6e3f304aecac,15,31),(0x468c5ad6c33683cfd4,16,32),(0x1bd19e3d0fe9ed10298,16,35),(0x891948b04d2c89bf60,16,53),(0x771b4f09f61b45618,18,25),(0x46bc6e110e5c7f19c,18,53),(0x10dcda93dbfcda35de,20,53),(0xfc4aeae3ed87ace14,22,53),(0xd9a1722100efeb1780,23,53),(0x8a3d0724926786abe0,24,24),(0xa151da415334f9f61e,24,54),(0x3cc525f9b14eb7bd0c,25,29),(0x3e6891b52049b395b4,25,32),(0x169e9bd70c4a8082fd8,25,35),(0x129c44598e7442d73c,25,44),(0x19e839cc194917e543a,25,46),(0xa4b38849dc6ccab408,25,48),(0x1b9599a5f50e33cfc2,25,51),(0x166bfcb0c428026954,26,26),(0x308a2a65959ef8cb350,26,35),(0x2f6256a96137ae4c8a,26,49),(0xfbf749f43478becf74,26,53),(0x28837eb401f4839918,27,55),(0x935a798cf602159950,30,35),(0x135e5bdac9d1873686,30,53),(0x24bfda639ef0bee9a14,31,34),(0x45827e9cbc45f4710a,31,51),(0x527c9b53d2f43544d8,31,52),(0xe5fbc2083729aa7d4,32,40),(0x276390e94de7ec59ca,32,44),(0x18271e4294d32b68f3c,32,46),(0x171bbedbc3fa43656ac,32,51),(0x40968a233788b2df42,32,54),(0x3abe9b8f22d22c0350,33,33),(0x133bfde9afc0406264c,33,35),(0x12249e0713dbd697e2c,33,36),(0x15cd6b0f129d705032,33,53),(0xa7294f426e37b97ca8,34,55),(0x10fac21a16a9c8b5d0,35,39),(0x5e8d65cfdefc6dcfe,35,40),(0x3a0de7ed1062d6f50,35,41),(0x121de5794743baa22,38,48),(0xc87c822e8195a7bc7,39,47),(0x469d9547be8fc8f14,39,53),(0x90dedb5577d65c477,40,55),(0xf52088e49fac5c0b7,42,55),(0x7f83c2a35c16fbfb4a,44,55),(0x18140ebd8c19bed0f50,45,47),(0x1a010881252201b503,45,50),(0x1089c48481a060967de,47,51),(0x11e7e1147738749ac82,48,54),(0x2a374403a74d524ee4,49,53),(0x2680ad953a61264f938,50,51),(0x18c410ff87fd99f3a,50,52),(0x17644ef229f231ac4a4,50,54),(0xc35c955bac755dcea5,51,55),(0xf402d87c3ce92a7d36,52,55),(0x4ca6ddf7c0c0e0fc9b,54,55)]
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
theorem conclusion : AffineWireTree.Solves t11624 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11624

namespace W113Vega13.C00.N11625
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11625
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11625.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x71b2ebf4e0,0x12011000011,[.raw 2 0x3df5ff5 10 0x13202012e020b020206]⟩,⟨2,0x813dcd7f24,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x78c8e181ce,0x110201000111,[.raw 2 0x35fdfd5 25 0x1310130012d0605370536052e052c0219061802171e0b1411]⟩,⟨2,0xef0abc4b3a,0x110101000120,[.raw 2 0x35ddfdf 19 0x12d0205370536052c061a02190212140b0f0f]⟩,⟨2,0x19e84d20652,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0x8cc5b32186,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x13dd7e5e06,0x110211000111,[.raw 2 0x35f5fd5 21 0x5360531052d041f021b0219020e0a0b0f11012e02]⟩,⟨2,0x2b401e0484,0x10101001020,[.raw 2 0x3dddf7f 25 0x137020536053405310530052d061a0219020e280b0a020f15]⟩,⟨2,0xf5159e655a,0x110101001020,[.raw 2 0x35ddf7f 27 0x137020b040536053405310530052d061a0219020e0a0b0a020f15]⟩,⟨2,0x8937a4004,0x1020100111100,[.raw 2 0x1fdf55f 21 0x5360f35143414230821021a0416060f1e11013002]⟩,⟨2,0x935f6ab212,0x1001010110121,[.raw 2 0x1f775dd 27 0x536053405310530052d061a0219020e0a0b0a020f150137020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11625.length) := [(0x26c79d77bf74,2,36),(0xfce80f7b40e,2,45),(0x6a62df2001a,4,44),(0x136a5e4994a0,7,34),(0x3cfc3fffc58,7,44),(0x8620055a842,7,46),(0x212419ad85a,7,49),(0x1dfb71e6f8e,7,52),(0x3894b4e732,11,21),(0x4946cea7e46,11,26),(0x514f1793d2a,11,27),(0x68027cea718,11,31),(0x609f3005ce6,11,33),(0x98523e8385,11,38),(0x5add5f2e67,11,50),(0xfa3f21d7e0,13,13),(0x4406a00330,13,18),(0x27c3a2cbcc,13,33),(0x1007c87a3c,13,40),(0x81bf2b1222,13,44),(0x3bfcd28a74,13,49),(0x99437dd2b4,13,53),(0xce7d31162c4,14,35),(0x191c603c0b0,14,36),(0xa84d7586ae,14,45),(0x1d0123a3372,14,47),(0x18fb937d8,14,49),(0x64e3f87558,14,53),(0x1c8c8dec5f0,14,54),(0xb632ea80a4,15,26),(0x5e5a2d3a0f8,15,35),(0x6c6ec74c70,16,32),(0x922636f3f4,18,32),(0x14368a58a46,18,53),(0x3953d7000,23,53),(0x18a617f37a8,24,24),(0x155f72938,24,35),(0x18306863e42,24,45),(0x1473c8c388e,24,49),(0x2856c2d9166,24,53),(0x5a90565852,24,54),(0xd374f88488,25,29),(0x1b8b50f08,25,32),(0x7aeaf4a89a8,25,35),(0xe558997fe4,25,48),(0x2a1b28204,25,51),(0x2ab6d7f76bc,25,52),(0xb4063f0cc5c,26,35),(0x3bc9fa05b4,26,49),(0x2643e158714,26,53),(0x19800fcdf98,27,35),(0x259c5b0ee8,30,35),(0x53d6af365e,31,49),(0x31cc2a8a5a2,31,53),(0x2707828a7ae,31,54),(0xbde3ce2e70,31,55),(0x23716bfc42c,32,34),(0x138d1af6b5c,32,35),(0x547e0d71b6c,32,36),(0x1a8e02c7e0,32,40),(0x19fc022afea,32,46),(0x21e370de8a8,32,51),(0x4f635d439da,32,52),(0x16d4b7ba94e,32,54),(0x2ba5ee2a1f6,32,55),(0x5cfaa324144,33,35),(0x2988e7dfdce,33,49),(0x26a4b590b70,33,55),(0x8336f58020,35,38),(0xcceafe7740,35,45),(0x20b2fd1907,39,53),(0x2449cb1ae21,44,53),(0x265c30eb5f2,50,51),(0x67a1a8b387e,50,54),(0x6b33782032,53,53)]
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
theorem conclusion : AffineWireTree.Solves t11625 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11625

namespace W113Vega13.C00.N11627
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11627
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11627.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1b60a5edc74019ccbde,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002012e020204]⟩,⟨2,0x12aa659ad8eb193118,0x12011000011,[.raw 2 0x3df5ff5 10 0x13202012e020b020206]⟩,⟨2,0xb24dee91a9ae8600fe,0x21011000011,[.raw 2 0x3f75ff5 27 0x132020f340a310a2d0f2c1423042104200211080f020e140b1e17]⟩,⟨2,0x1b447915bede2ed90d2,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13602013002]⟩,⟨2,0x53ad461637d7de4aac,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013402]⟩,⟨2,0xc9b5c82aa473cd37e4,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013002]⟩,⟨2,0xa0f1a5fb41b934e9b6,0x11021000011,[.raw 2 0x3d7dff5 8 0x132020136020b04]⟩,⟨2,0x1d55101e272eee2720,0x111021000011,[.raw 2 0x357dff5 6 0x13002013602]⟩,⟨2,0x672b5bb1bb2b2023f0,0x12011000111,[.raw 2 0x3df5fd5 10 0x132020204012e020b04]⟩,⟨2,0x16000b225e7492ff918,0x1001210111000,[.raw 2 0x1f7757f 14 0x1360130012e0601310130012d06]⟩,⟨2,0x2a9c70947fb03bb23d8,0x1001010110021,[.raw 2 0x1f775fd 31 0x5360f350a340531052f0a2c0a240a23021a0419020e020d1e19012d020304]⟩,⟨2,0x1b7479be35154c218e,0x1100120111100,[.raw 2 0x17df55f 8 0x136020b04013202]⟩,⟨2,0x519538e69208a34646,0x111201000011,[.raw 2 0x357dff5 8 0x133020904013602]⟩,⟨2,0x4007677fbc3f4275e8,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x1f748df29fcdf282424,0x110101001120,[.raw 2 0x35ddf5f 31 0x12d02030405360f350a340531052f0a2c0a240a23021a0419020e020d1e19]⟩,⟨2,0x327de69173681266cc,0x1100100111102,[.raw 2 0x17df55f 8 0x131020b04013202]⟩,⟨2,0x4fafa09f94696fb9e2,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020130020204]⟩,⟨2,0xfd97025f60c06af3a2,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13402012a01290128012701261421461f141a01af11]⟩,⟨2,0xb8d6461fa2bb712d66,0x110201001011,[.raw 2 0x35fdf75 27 0x1330203041e360f351e340a320531052f0620041b08180c0e2d15]⟩,⟨2,0x229d7dbbab367b3f3a,0x11201000011,[.raw 2 0x3d7dff5 19 0x23302320131012f012e0409030d0136020b04]⟩,⟨2,0x76081b1bf3817cfa2,0x1102100111000,[.raw 2 0x17df57f 10 0x12e020b040132020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11627.length) := [(0xb4f9bd42aa25a66de,3,39),(0x22df7f9f5dd23f657b0,13,13),(0x10965b791e29e72951c,13,18),(0x1a7c357b3c34e136d4,13,33),(0x1a17519ede5197073e90,13,35),(0x7a9bd5ecc04c53372a6,13,44),(0x538a868a0745271840e,13,49),(0x343fcc4f423958a7798,13,51),(0x3d5aff6a01ba9f90094,13,52),(0x11d651d2be5e598ea04,14,25),(0x41937c3261539876b8,14,26),(0x195bfeb695e89d4ce,14,39),(0x3b729760f49ff466344,14,45),(0x1447b11b8e58fdc6680,14,52),(0xad1d3950d5b294238e,14,53),(0x15e81861c56c50556e4,15,32),(0x4f01d063c6021949dc,15,53),(0x50f512205a769bc2580,15,54),(0xb4cdc09e13ba00a794,16,31),(0x79182335fa436f45b8,16,32),(0x9baf87d01151ab8560,17,17),(0x15faefce653217579c2,17,44),(0x249d9a9602bcf64f134,17,46),(0x9a117da7765787f138,17,47),(0x47edc9edc2b3da3b78,18,33),(0x6f90745064b25b12c00,21,35),(0x665ae0fcbfad4bbd48c,22,54),(0x92b33b2b2a004a8b00,24,24),(0x832e7453918f632a24,24,31),(0x37b328bd3c08e3e26,24,40),(0x228e27c723dadb0e316,24,49),(0xa69ac30d7fa1b5f414e,24,52),(0x1c0b487f31e59ce1630,25,32),(0x1bf5ea46b8fc9615d48,25,33),(0x2587d6a1d82ab753ae,25,44),(0x9a117da7765787f138,25,49),(0xffe236ebfea30fae946,25,52),(0xd6ceb4f060b0165b1cc,26,35),(0xb4b3a0d8d11b46df42,26,49),(0x1c711050202a148b410,28,54),(0x305f8cdea452dbdd07c,31,34),(0x2d9db700c0ed58d0172,31,44),(0x15abb952919cf8636f2,31,47),(0xeb984e97f8ef5d392,32,40),(0x3b4cd3979f78304d7c,32,44),(0x36afe9a35430e8c5932,32,46),(0x29cc27713e9b5a74276,32,49),(0x9f29efd388d1c9b7f9c,32,51),(0x369402a7b553fdf1ca4,32,52),(0x10111fa55ad4cb34ba4,33,33),(0x450c46c545982f348cc,33,49),(0x3ebf3e48b4fef38a512,33,51),(0x4a35e1bf891088e7476,33,52),(0x83f8e8cb3d13237b8c,35,38),(0x18d45123ff2fe6f8fc,35,39),(0x12bdab1bf2fc4478f96,35,41),(0x2bd66fc16aef0f6898,35,42),(0x2cc366e593f8caa2a,39,50),(0x2027530b08ac693f94,40,50),(0x19e7050bc46f1cb9f6,40,53),(0x12f5f2011503f8b876,40,54),(0x573165c435bbc211f6,42,50),(0x2441958db3b31a6a6f,42,53),(0x6986220140689dc58a1,44,54),(0x78a4110e6b93b4a209,47,50),(0x15eddf63b2f0edba757,49,53),(0x636826817efdf92ef6a,50,50),(0x21a87df9c58d9efe622,53,53)]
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
theorem conclusion : AffineWireTree.Solves t11627 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11627

namespace W113Vega13.C00.N11629
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11629
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11629.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x771b011ee659ef2cc4,0x12011000011,[.raw 2 0x3df5ff5 23 0x132020a360531052e052d021a04180211020f140b0f13]⟩,⟨2,0x4d5085311ac6d2cc94,0x110101000120,[.raw 2 0x35ddfdf 25 0x12d020f3505310a2e0f2c0221041a0a190210020f28032d15]⟩,⟨2,0xeefbebbfaa5fc0e4aa,0x21011000011,[.raw 2 0x3f75ff5 23 0x13202053605340531052d052c0a2302210211060f0f13]⟩,⟨2,0x57d99eab9cf40bcfea,0x1002100111100,[.raw 2 0x1fdf55f 21 0xa360531052f052e021a04180211020f0f11013002]⟩,⟨2,0x65685aed0e304d54fa,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x425b8334b6b471d048,0x1020110111100,[.raw 2 0x1fd755f 25 0x53205311e2f052c012802200a1a02190218100f2815013602]⟩,⟨2,0x1b9a3697ac5d7b7a5e0,0x112001000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x1e022e2e0559339340,0x10201000111,[.raw 2 0x3dfdfd5 29 0xa370f3605350a3314322d312d2f0220021f061b4615012e020b020706]⟩,⟨2,0x187ed93861feeef7e2,0x2010011000111,[.raw 2 0x3df5fd5 8 0x13702012e020b04]⟩,⟨2,0xa1556d27df480164aa,0x2110011000111,[.raw 2 0x35f5fd5 8 0x137020b04012e02]⟩,⟨2,0x10f9f298349765bd60c,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x19064db77089a88499c,0x1001010110021,[.raw 2 0x1f775fd 23 0x5370a350a340533052c041a0419020f1911012d020304]⟩,⟨2,0x4288fabe35f4eb7b62,0x10101001120,[.raw 2 0x3dddf5f 10 0x12f0203040135020c04]⟩,⟨2,0x1f4bd4d8db2a257719e,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d02030405370a350a340533052c041a0419020f1911]⟩,⟨2,0x98a3b7ae0db66586da,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13402012a01290128012701261421461f141a01af11]⟩,⟨2,0x560f1ff74b2053e7a0,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e020537053514240220021f041b020e140f]⟩,⟨2,0xc8ec72b0185d7fd52,0x1020100111100,[.raw 2 0x1fdf55f 29 0xa3723341431142f232c142304211020041a02110c0f020e3c19013002]⟩,⟨2,0x113e10f1e6f34e792a,0x1100111020,[.raw 2 0x3f5f57f 14 0x135012f012e0203080137020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11629.length) := [(0x94787a6d0ed488284a,11,39),(0x1a1fa2e40f192cdbe88,13,13),(0x344f880b373ff61f5c,13,18),(0x8f83bea877bffc82b0,13,25),(0xacbb9f1590749e65fe8,13,35),(0x766669aaa038e1761a,13,44),(0x5564986b32005514de4,13,49),(0x37e631f6e224d49837e,13,51),(0x4e3ddf0a283d3ff51d0,13,54),(0x85c8fc9b812173bcdc,14,25),(0xf9ce0829df1f1eff16,14,45),(0x2f75e6b97ec05fd456,14,51),(0x1041783d4e8173ca0cc,14,53),(0x4e96cc454a44e886b0,15,26),(0x2444f25011f5203ef94,15,35),(0x1515cbc0ec8c0d84638,16,32),(0x3e0f9f20dde602b512a,16,55),(0xfdf0434eb51302564,17,36),(0x351e9636fa4177c83ba,17,46),(0x1a1e01407c90484ed4e,17,47),(0x143735835fc45eb17c0,17,51),(0xdb9422cf69404cd04,18,33),(0x57f3ae012a90525494,21,35),(0xe5f8bbe5eb4be73012,21,53),(0x146d27946a66057bf8,22,55),(0x17a90a0870f77374370,24,24),(0x89ad55468f053297ec,24,36),(0x303e2f4e48b88b7710,24,47),(0x369c18c058c000a1c6,24,49),(0xc86e12d89a9edd7aa6,24,52),(0xdff52ac9191ce42a9c,25,32),(0x4f112b46e94b5a19904,25,35),(0x16eb3d762e82eff3a,25,38),(0x10b70b0a8d2924097e,25,40),(0x2860bb66914c4e446,25,42),(0x879ee1f5c8dff95c26a,25,52),(0xbd74033680c12bbce2,25,54),(0x5e58434c587acdfdb10,26,35),(0x2784a088df7f42bc4aa,26,55),(0x2ac9d444e8e091948a,29,54),(0x148c6db48e3b9f5ce1e,30,54),(0x30aa6ebf0abf9c14b8,31,31),(0x1315a62bbce37a968a,31,39),(0xf9a7478b06a14fdf6,31,40),(0x12747830867adbbbf92,31,44),(0x1dd22ab01f0a3129408,31,46),(0x41d710a2529c9b9c5da,31,51),(0x27f7fe1060d1c503b44,32,34),(0x1d488bd02de26acd1e,32,40),(0x250bb5d20db8e2c70e,32,41),(0x2ee5c70c6db556c808,32,44),(0x2113242d843ca3394ec,32,49),(0x3cb6b60bca3a901c904,32,51),(0xb0e7449dd1661ed90,32,53),(0x752d78d0a0f8b643bc,33,33),(0x1d698c913986d64d338,33,49),(0xaf53d1f2e66643f962,33,51),(0x49a319af72ca76c954,35,41),(0x7158428b9df087886,39,54),(0x2e15bdd26612c45f9e,40,50),(0x105bf858093ca8a9ba,40,55),(0x23446795f66e31992f,41,54),(0x4e9991d21cc3b28f0a,41,55),(0xd2c89a625e5492f13,42,53),(0xf74e007c7a033ade3d,45,54),(0x7bb3c1968e2bd2be78f,47,50),(0x2aa0a5d47a7659ab79f,50,50),(0x4c68fe2a87e4ee6b31c,53,53),(0x208460b36c750d3f4ab,53,55)]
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
theorem conclusion : AffineWireTree.Solves t11629 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11629

namespace W113Vega13.C00.N11631
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11631
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11631.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xffa0a0d2a6496d592ae,0x112011000011,[.raw 2 0x35f5ff5 25 0x13002053705340531052f052c0220021a02180211020e0f15]⟩,⟨2,0xf07c2a0b462fc1857a0,0x12011000011,[.raw 2 0x3df5ff5 23 0x13202143705340a310a2d052c041a0611040f060e1e13]⟩,⟨2,0xe2b723065865aaaf2ee,0x112011000111,[.raw 2 0x35f5fd5 19 0x5380a360a23021f021b0418020e0f0f012e02]⟩,⟨2,0xfb937f1e4235a35144c,0x1012011000111,[.raw 2 0x1df5fd5 25 0x19321931192f2d2b012608210a1a081808151c0e7315013702]⟩,⟨2,0xfd8b2cc2332eca85e28,0x110101000120,[.raw 2 0x35ddfdf 25 0x12d020a37053505310f2c0221041a0a190210020f14032315]⟩,⟨2,0x3cc493ccf410818e400e,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d02030405380a350f340a2c14240a23041a0419020e1e13]⟩,⟨2,0x449b49ce90c6ec7c6ec,0x21011000011,[.raw 2 0x3f75ff5 23 0x13202053605340531052d052c0a2302210211060f0f13]⟩,⟨2,0x161cf7ece13c477adae,0x1020110111100,[.raw 2 0x1fd755f 25 0x53205311e2f052c012802200a1a02190218100f2815013602]⟩,⟨2,0x12b198542e995779a118,0x1002100111100,[.raw 2 0x1fdf55f 25 0x53705340531052f052c0220021a02180211020e0f15013002]⟩,⟨2,0x96727d17134b7590594,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013402]⟩,⟨2,0x118edc2a0a3af1986376,0x1120100111100,[.raw 2 0x17df55f 23 0x53605340531052d052c0a2302210211060f0f13013202]⟩,⟨2,0xe15da273626d6440cde,0x2110111100,[.raw 2 0x3fd755f 29 0x5380a37053605350a320531052f0a230220041f0e1819170136020c04]⟩,⟨2,0x4e73f7f83eccc2abbb82,0x1001010110021,[.raw 2 0x1f775fd 25 0x5380a350f340a2c14240a23041a0419020e1e13012d020304]⟩,⟨2,0xa9e4fd2f17d13c21644,0x110201001111,[.raw 2 0x35fdf55 21 0x1e361e31052d01270a210c1f0a033c0f0134020704]⟩,⟨2,0x4d656d62bcd9e314cb6,0x102100111100,[.raw 2 0x37df55f 8 0x137020204012b02]⟩,⟨2,0x3baa061065ca9e00cfc2,0x112001000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x391f0c9be4b596ffdc4,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0xa755e82dc26b31da92e,0x110201001011,[.raw 2 0x35fdf75 21 0x13302030405380a340a240a23021b0618020e0f0f]⟩,⟨2,0x8d80d33a1d3cc533e38,0x1112001000011,[.raw 2 0x15fdff5 29 0x136020c0405380a37053605350a320531052f0a230220041f0e181917]⟩,⟨2,0x2885d2b1c59cb98f5a46,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13402012a01290128012701261421461f141a01af11]⟩,⟨2,0x9b303b4571daf5db5a,0x1001200110001,[.raw 2 0x1f7f5fd 14 0x1340131013006012d0207020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11631.length) := [(0x3b4690e50a4e101385c,12,33),(0x40d214d55bce825fcc74,13,13),(0x1c3d544d1e2e7ef4b444,13,18),(0xc37cf04fb97e49b5030,13,32),(0xa5148d39031518e2e400,13,35),(0xdd3a5e7f87cd4924a3d0,13,49),(0xd7ac57b0b035adbfaff2,13,54),(0x2672b8a2111be50ed174,14,16),(0x5d7504f642caad9c410,14,25),(0x39c203b2b450e76ab622,14,53),(0x613c7aaeebc4534ad18,15,25),(0x9700bac743c4b849287c,15,35),(0x30fa215bda40556de04e,15,49),(0x54a175d18d10fe0f680,16,31),(0x3b9a20217246f754d68,16,47),(0xf497786779f41536d4,16,56),(0x5b1f609a395c9d18080,17,18),(0xd5ac6719a8ee5ed2e58,17,46),(0x9cac6ee271f39cc35b8,17,51),(0x7497eac6b694da9739be,17,52),(0x1c7f9f6fab0665a6b1ae,17,55),(0x61d1a14b267b632c98,18,18),(0xbc62edc6521be05f0c4,18,32),(0x4a0351408fb8c4716236,18,55),(0x11256bd3ff0ebbee58d8,20,47),(0x4e8e56007c7fc568d64e,22,56),(0x5bf5a863cde68fbebfc6,23,52),(0x57187a18d7d3d7e2cc80,24,24),(0x104242b434206001e9e4,24,47),(0x18d12b3efef8b1e3d7a6,24,49),(0x852d855712b9c014938c,25,35),(0x7a71737ceef8a98b46,25,40),(0xf9da2aca50a00a0a45f0,25,52),(0x7fb41eb6ae9180e3bba,25,54),(0x1434496982b8ea55508cc,26,35),(0x5e19899b1692e765787c,26,49),(0xaccb81d5a1d6e87f540,27,47),(0x207ad04dca6a674a9de0,28,36),(0x13c9400a4eeadd0dd2dc,29,51),(0x32e364e9f46265f5851c,31,31),(0x8b7274ad8c30bee6ce4,31,44),(0x46a0c2bd8bf448724c0c,31,55),(0xc67af7f3328acb5d4c,32,40),(0xb1da371661c1c83e592,32,44),(0x1c48cbbc89a35c1fe8d6,32,46),(0x1a2def56974cfa4531ea,32,51),(0xc23b9fbe3319e3ea8e4,32,55),(0x74044844416457b84fc8,33,36),(0x43df74247756ab406304,33,49),(0x5f4eff18fb1ab0f43954,33,51),(0x13fa1630faa069ea45e8,35,38),(0x9d59bc40c1e376f8d4e,35,40),(0x2f3120ea867964e6fd42,35,41),(0x10ac4cbd41e63e8da9c,36,38),(0x1d47095eec68ed985270,36,40),(0x4e8104535ce031fdf0a,36,42),(0x610fad5252c635017f7,38,44),(0x2b4aafdc42cb4442744,38,49),(0x11745754a64b4e4f69da,38,51),(0xfbf1bca0ff9a8e80a6,38,52),(0x1e12a79b24902816e19,40,47),(0xcb3d4bb372e17cb237b,40,50),(0x1c39e30ca7ef293116d,40,55),(0x35bd55e6acdb75e43bf,41,47),(0xc4e13ed0e4a6638b764,41,56),(0x67c38cebc0cacd30c64,42,47),(0x8ab71e4faa51390e3a6e,50,50),(0x325f78fe6d6cbbbef390,50,53),(0x7bcff6929ad1932d15e8,52,56),(0x136b4d1574998347735f,53,53),(0x558656da494b0c5075dc,53,56)]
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
theorem conclusion : AffineWireTree.Solves t11631 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11631

namespace W113Vega13.C00.N11634
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11634
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11634.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x95e1525ba7b7133cd4,0x110101000120,[.raw 2 0x35ddfdf 27 0x12d02053914370531192c0a230421021f061a0e190210020f2d17]⟩,⟨2,0x36e09e012e37ebe0e4,0x12011000011,[.raw 2 0x3df5ff5 25 0x1320205380f3705340531052d0221041a0411040f060e1915]⟩,⟨2,0x1be2e20ef674b0c372,0x112011000011,[.raw 2 0x35f5ff5 19 0x130020538053402210220021a0218020e0a0f]⟩,⟨2,0x181f421942d9707aa4,0x1002100111100,[.raw 2 0x1fdf55f 19 0x538053402210220021a0218020e0a0f013002]⟩,⟨2,0x1bad4677454750c2b0,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x51cee17469403bf748,0x1200110111100,[.raw 2 0x1fd755f 6 0x13902013602]⟩,⟨2,0x36b40faac19648d6,0x1001210111001,[.raw 2 0x1f7757d 26 0x19384b3564314b2c02290328141f0a1d32181e1701fa15012d02]⟩,⟨2,0x25822cc973a5724cb8,0x1001210111000,[.raw 2 0x1f7757f 27 0x12e020704053605350a330f31052f0a2d0220021f021b040e1e15]⟩,⟨2,0x171c4e6765a33b0706,0x100102111100,[.raw 2 0x37df55f 6 0x13a02012b02]⟩,⟨2,0x32e223f7f9eeb45d18,0x100101112100,[.raw 2 0x37dd5df 6 0x13a02012c02]⟩,⟨2,0x1c82a503814ad01a36,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013402]⟩,⟨2,0x482c117cbcbd18479a,0x112001000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0xa0c7ef143f7db69b0,0x121001000011,[.raw 2 0x377dff5 25 0x13602053205311e2f052c012802200a1a02190218100f2815]⟩,⟨2,0x63dbe978c66a16bf94,0x11021000011,[.raw 2 0x3d7dff5 6 0x13202013902]⟩,⟨2,0x13879611d75f83a74e,0x1101010110021,[.raw 2 0x17775fd 12 0x135020c04013a012f012c06]⟩,⟨2,0x515b2dc4b2a133d71e,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11634.length) := [(0x16f5446aabe6d69974,12,33),(0x11dc631309a9e50286c,13,13),(0xd7e0dcd300376a934,13,25),(0x6c3a2f45c693af775c,13,33),(0x1ee9a41db402ca82294,13,35),(0x6c98e4c831bb0ad094,13,44),(0xb4d3cc027719788b0a,13,51),(0x2aca68fa0f69bd750ec,13,56),(0xb248a5f5a161078dc,14,14),(0x472054ec603c92e248,14,31),(0x1d219c7bf4d906e1ca,14,45),(0x107e5267edd7e94bda0,14,53),(0xa24108abc8fc2ec6ee,14,56),(0xff8552a6bba7c84ec,14,57),(0x705d6188e678f2bf6c,15,15),(0x5ef5bc027779643fd0,15,31),(0x12716b1995e1b0adcac,15,35),(0x185d7324a0eda7d154,15,44),(0x89b34c4adb2376b24,15,57),(0x1df7a4f8533294ff78,16,31),(0x1d23c862668d7a71384,16,35),(0x409f7352ea413edee8,16,49),(0x3dd46223e190c96fbc,17,58),(0x4e3dca2eed3455c692,18,58),(0x5a918de3dd80d639d4,19,49),(0x12f530275e58e6e39c,20,47),(0x28ff4a370a48018c58,22,31),(0xcbb7367633a9029ba,22,49),(0x11e57cc8ecbc73483c,24,24),(0xed3d7e4644021266b0,24,56),(0x387d4a8d8ae159dd5c,25,25),(0xc8ed7fbbfbc8e81c04,25,32),(0x1ee3302063cd93ca2e4,25,35),(0x14c2799d7a96b00be1e,25,44),(0xb5e3931b55d7fa558,26,26),(0x15064df2c1614d750a0,26,35),(0xa9b48511d7df9f3a2e,26,44),(0x15e94a95ac73ccba948,26,57),(0x51682a7101fdf87a8,27,31),(0x3506ea6338196dfc7e,27,51),(0x217144cab5f5a75a2e,27,53),(0x325d4e4bd027d9744,27,54),(0x9453a1c488b17a386,29,47),(0x1acc30976f8fd340e8,29,51),(0x1a472a3d532097c4418,29,58),(0x687c4ca5b27a65706c,31,44),(0x6e7ed29bdd80f459de,31,45),(0x142b5798cd35ecc9238,32,44),(0x121a76bcdbb57932a68,32,51),(0x2d792ed5b910294774,33,33),(0x31fb4f185bebe1cd344,33,35),(0x7250a71300280b1454,33,44),(0x7158f873983eb09afc,33,49),(0x2086befffdeef515e6c,33,51),(0x2ecde4424d469260e2,35,40),(0xb6ac552d6039a9eaa,35,41),(0x204b24f17f05d5c3b4,36,38),(0x286af64c44d72e8330,36,40),(0x90e8e3062f3489f62,38,49),(0x12b771169ed4b4b883,38,58),(0x8b9c247a94aa8179f,39,47),(0x40d618845ec3a8d46,39,49),(0xb0a902662c1d395f0,39,58),(0x11156c3a4a26df1179,40,50),(0x18948df130eb5391c5,41,47),(0x8f2776f9fe20644e9,41,49),(0xb281efc87cc8a8b7c,41,50),(0xa86cea025179978b3,42,47),(0x9ce52dcc941d7b08e,42,49),(0x2e80491f2c6e2383f93,46,58),(0x29f96999c5d144e92d,50,50),(0x2191f3afee8182859a,50,51),(0x9cd4df8a7ec478b53a,50,56),(0x1214fcf4dd4f0e0ae8a,51,53),(0x8168c553f3aaee11d1,53,53),(0x750320ef9773c23f5b,55,58)]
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
theorem conclusion : AffineWireTree.Solves t11634 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11634

namespace W113Vega13.C00.N11635
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11635
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11635.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x22ffe1f4917454,0x112011000011,[.raw 2 0x35f5ff5 19 0x130020538053402210220021a0218020e0a0f]⟩,⟨2,0x1a91adfff7d138,0x1002100111100,[.raw 2 0x1fdf55f 19 0x538053402210220021a0218020e0a0f013002]⟩,⟨2,0x15ae4260d4dbb2,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x2fddba8e5fee74,0x1001010110021,[.raw 2 0x1f775fd 25 0xf3a0f350a3405310221041a0a190210020f2d13012d020304]⟩,⟨2,0x6f3aa02a04e5c,0x1001200110100,[.raw 2 0x1f7f5df 23 0x13402020405380537053214240a23061f040d0a030f11]⟩,⟨2,0x272a19cc475ee4,0x112001000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0xddb61293ace0c,0x1001010210011,[.raw 2 0x1f77df5 36 0xf3a0f350a3405310221041a0a190210020f2d130f380a2414230a20041f021b040e190f]⟩,⟨2,0x830dc6f53cb06,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x4bc0cb418741c,0x120101111000,[.raw 2 0x37dd57f 23 0x5380537053214240a230620040d0a030f11013a020204]⟩,⟨2,0xfef94e0a6f8ba,0x1001210110000,[.raw 2 0x1f775ff 25 0x1340207040a3837363731052d02270a231a211a1f020e7d13]⟩,⟨2,0x153873aec64758,0x110101201100,[.raw 2 0x35ddf5f 36 0xf380a2414230a20041f021b040e190f0f3a0f350a3405310221041a0a190210020f2d13]⟩,⟨2,0x2cee2c4b94c50e,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d0203040f3a0f350a3405310221041a0a190210020f2d13]⟩,⟨2,0xe6d00b442a15e,0x1021010000111,[.raw 2 0x1f77fd5 23 0x13a02020405380537053214240a230620040d0a030f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11635.length) := [(0x20de98a6e1c704,3,13),(0xa108f96f06492,3,38),(0x10f3e5f12bdaa50,3,47),(0x88046c15264ea,6,38),(0x6a5e6dcf6f7b0a,6,47),(0x7b47931c593fe,6,56),(0x2bc0a95caf8490,13,13),(0xaf4598ef6c7d48,13,35),(0x105d8088ed8f2,13,40),(0x43c66d0437660,13,44),(0xb05459e055ba56,13,49),(0xaff9d3900441e8,13,54),(0xa69107fc7a4c8,14,14),(0x13ad2b844f5728,14,16),(0x3c06cf768f2a4,14,25),(0x1fe96182c3adec,14,36),(0x4d2fc357dfef02,14,47),(0x280654785d1812,14,51),(0x30f6bff9f9e8e6,14,56),(0x328f32fda94d58,14,57),(0x12cda14bbfb0d6,14,58),(0x23f007335d7d04,15,31),(0x89d53ec6effe8,15,32),(0xd829d2a4c10510,15,35),(0x315f7310f9d81e,15,50),(0x14ff740f570872,17,57),(0x130c43858a17c6,18,57),(0xba50b47ecbd60,21,25),(0x3156deadd933d4,21,35),(0x2873ec2ea604f8,22,57),(0x24f340682a50e0,24,24),(0x6f7a42b3039d70,24,47),(0xbb000546a63e82,24,49),(0x8ca1d0eed4dbd4,24,56),(0x5f1bb3d112df8,25,32),(0x20273cf8ad024c,25,35),(0x1567625846ba0,25,42),(0x154615f6497f02,25,49),(0x2268f05d4d06a6,25,50),(0xcfb474f1ff7f86,25,52),(0x23d46410316bba,25,53),(0xcf2853fc8e258,26,26),(0x3d80459b4df8c0,26,35),(0x363fac9d592210,26,49),(0x1ab00c8826ef76,26,57),(0xd2c258df5763e,27,57),(0x92f69807a13b4,28,57),(0x138b89097a0d4c,31,31),(0x2ce83695eb2590,31,36),(0x1f31554c1a2376,31,47),(0x52dfde63e30386,31,56),(0x5b44da34f52ae,31,57),(0x327f995df28412,31,58),(0x9ff15e5b9d7c8,32,32),(0x16e089aff44694,32,36),(0x30559b3fc43e2,32,40),(0xc9556ea1b5427e,32,51),(0x4b37a6de672c82,32,52),(0x1adf16ab4e86b0,32,56),(0x17c3f1760cc580,33,33),(0x6ab717dfbcc488,33,49),(0x3dc1b0c69b1268,33,51),(0x11cf5edbf6db8,33,55),(0x69d425ee0d146e,33,56),(0x11a0e473497a78,33,57),(0x1c6270ff4033c,35,41),(0x39e91a067d008,38,57),(0x31e88879c36bf,40,50),(0x27eba7abe3961,42,50),(0x76624af36ebf6,49,57),(0x5678f20fde6289,50,50),(0x55746e8f7226a9,50,53)]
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
theorem conclusion : AffineWireTree.Solves t11635 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11635

namespace W113Vega13.C00.N11637
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11637
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11637.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x2f4ddf2d01338bd73fac2,0x112001000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0xe12cdbb00a88f14280e6,0x1101011010021,[.raw 2 0x1775dfd 29 0x13a020538053705350531142f0a2c0a230a220420021f021a02101419]⟩,⟨2,0x6c69a4633742a86b2376,0x21001000011,[.raw 2 0x3f7dff5 22 0x13902012a0129012802261421141a0a103c0f01af11]⟩,⟨2,0x41ee70db5cf935ca73b4,0x21011000011,[.raw 2 0x3f75ff5 17 0x13202053805340a230421040f020e0a0d]⟩,⟨2,0x3e21e43bfbb61fe92784,0x12001000011,[.raw 2 0x3dfdff5 33 0x13902503a01873737350126161f2a1b2a1a6218201236112010560f2c0e03e51b]⟩,⟨2,0xdcd8b53c537b5958b932,0x12011000011,[.raw 2 0x3df5ff5 25 0x1320205380f3705340531052d0221041a0411040f060e1915]⟩,⟨2,0x18c2f792cf7bb3f7a9f86,0x1002100111100,[.raw 2 0x1fdf55f 19 0x538053402210220021a0218020e0a0f013002]⟩,⟨2,0x306ac35c95e96679437c8,0x1001010110021,[.raw 2 0x1f775fd 23 0x13a013501340131012f012c022302070211012d020304]⟩,⟨2,0x149552ff7600d130f00e,0x11001000021,[.raw 2 0x3d7dffd 25 0x139020a3a05370a2d14240a23041a02180210020f0a030f15]⟩,⟨2,0x16a1badb8bb9eee2a6ed6,0x110201000111,[.raw 2 0x35fdfd5 27 0x53605350a330f31052f0a2d0220021f021b040e1e15012e020704]⟩,⟨2,0x8e8b5baae0bdcd243dbc,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0xaed8de96c029911fdd3a,0x120110111100,[.raw 2 0x37d755f 19 0x53905350220021f0218040f0a0d0139020c04]⟩,⟨2,0x494341eb9f7412dfca2,0x1001210110100,[.raw 2 0x1f775df 23 0x5350a340531052f02200418040e14070f110133020304]⟩,⟨2,0x802982f20fb534a1a438,0x2110111100,[.raw 2 0x3fd755f 17 0x53905350220021f06180a0b0136020c04]⟩,⟨2,0x1146230f80641c0e4e366,0x110101001120,[.raw 2 0x35ddf5f 23 0x12d020304013a013501340131012f012c022302070211]⟩,⟨2,0x1526e0d1f4e02ce4abd54,0x110101201100,[.raw 2 0x35ddf5f 34 0xf380a2414230a20041f021b040e190f013a013501340131012f012c022302070211]⟩,⟨2,0x6d0b1fa3315d8289c956,0x1001001200011,[.raw 2 0x1f7dff5 36 0x53a0f380a360a31052f052d1423021f0619020e1415053905350220021f0218040f0a0d]⟩,⟨2,0x5f2a81f102c431e8eafa,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013402]⟩,⟨2,0x129e9d58e8f08577915dc,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13402012a01290128012701261421461f141a01af11]⟩,⟨2,0xaf581956cf0a9612329c,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x561b8ddb15860a891da6,0x12100101100,[.raw 2 0x3ddf75f 25 0x19390a38053714220420041f0618040f020e14021415013a02]⟩,⟨2,0x418993cdd5dd644b9f1c,0x1001200110001,[.raw 2 0x1f7f5fd 12 0x134020004012d0207020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11637.length) := [(0x33b6be7cb9c35a21d0f0c,13,13),(0x1a99e5ac261ec946a234c,13,32),(0x5403f58ed18ce1db10ffc,13,49),(0x4e9ba5f05f2c18d312b36,13,54),(0xba15f2dc85ba811da9f0,13,57),(0x102488ffff290b4892278,14,16),(0x61a79fc98690a377ef84,14,33),(0x1d5aa9920d4d589f72172,14,44),(0x202c88ca414de0bef49c,15,31),(0x1333c90d4c6f066fcade8,15,32),(0x6374a25c02ccbc32ff84,15,35),(0x18ee63de991bd35b82550,16,31),(0xaefc6579c12d1c16ff90,17,52),(0x10973dcd3198bf22868cc,17,55),(0xff11be8e6452bb45a60c,18,45),(0x10445e752d697953a38d2,18,52),(0x34b82a078835506406b36,19,58),(0x58f86e3e1f68568859ce,20,47),(0x26b1679092d7e4a928410,20,49),(0x479694414c1e2e49eac,23,24),(0x16702f4fb6950b35ebcb2,23,52),(0x4b1d939c6e0a93077520,23,55),(0x182aa00f747f7bae4fe7e,23,57),(0x3c43c086c0158dbed5c30,24,24),(0x27aad430ce1cc3299d52c,24,25),(0xe4f6c9cc293a7d59850,24,42),(0x22224ba91d249174799e8,24,49),(0x33397735050af5ee7e448,24,56),(0x4af295da37a45cf84c548,25,52),(0x11995e5433f4924144cf6,25,53),(0x90afe3eb8496a5275e2fc,26,35),(0x36914f2e344dde487e232,26,49),(0x8d0120eaea05f18f5cc,27,31),(0x24f55ef4db56901807c22,27,47),(0x16477542088fbce24418c,27,55),(0x367fb2d35a4c03d6e01c,28,47),(0x3112fc9597268af4fd04e,28,58),(0x1600348423feda757df28,29,32),(0x1df925ed0dc47df06272c,29,47),(0xe8a358c9aff151f29986,29,58),(0xa51662d1df17003702d0,30,31),(0x1019d186877fd3a85f668,31,31),(0x874c45004694ba8ea3a,31,38),(0x107c954678419e9945f88,31,50),(0x1abe027fddd0b547c3450,32,33),(0x3e656b76f2329ca7581e,32,40),(0x3500e5946d8f9d9a9be8,32,55),(0x2672237f7c8e7ef08588,33,33),(0x5c8b2a7d8d9d0b024b2e,33,45),(0x7fb2dc920ab4395b86a34,33,49),(0x2dd122246b8492ae3cd22,33,51),(0x29638334784da47670b46,33,54),(0x7e79995bfa1b7ab1a6566,33,56),(0x10ce57818bb92abfaa9e2,35,38),(0x966f156ee1b4f29078fc,35,39),(0x21b87db70bcad4f49e8f0,35,41),(0xa1234541b600cb2e0a36,36,38),(0xa926bec8f8f21b1e09b6,36,40),(0xf494b3ea44354557f2b,38,49),(0xd0da6a4a9345508eec0,38,51),(0x10d0ed638f9dcb1734e6c,38,56),(0x74bcbcb8329a5da9adff,39,47),(0x14137841462bce116c0c,39,57),(0x6d1b0994a9e47cd04bad,40,50),(0x650e453d4702065df36e,41,49),(0x6d80f70e3f3d87689b6d,41,57),(0x21b34f45cf632d8e966b,42,47),(0x1472dc7dc7ae1ff475f1,42,53),(0x14a9ce77d2dc7d3cb3b47,44,44),(0x50822b73ce676d6433daf,50,50)]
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
theorem conclusion : AffineWireTree.Solves t11637 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11637

namespace W113Vega13.C00.N11638
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11638
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11638.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xeccde7ae,0x120100111100,[.raw 2 0x37df55f 10 0x13a020b020406012b02]⟩,⟨2,0x1617d8e8a,0x1002100111100,[.raw 2 0x1fdf55f 21 0x53a0534052e0221021a02180211020e0f11013002]⟩,⟨2,0x14efafc1b,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0xfe201c9a,0x110201000111,[.raw 2 0x35fdfd5 27 0x53605350a330f31052f0a2d0220021f021b040e1e15012e020704]⟩,⟨2,0x445e0f77,0x110100201100,[.raw 2 0x35dff5f 24 0x13a020b04012a01290128012701261421141a461901af11]⟩,⟨2,0xf69fc703,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b02013a020b020406]⟩,⟨2,0x87186706,0x1121011000011,[.raw 2 0x1775ff5 29 0x233814360533053001280a230c1f0a190a10180e1a0d7817013a020404]⟩,⟨2,0xcc4d2448,0x1001210111000,[.raw 2 0x1f7757f 27 0x12e020704053605350a330f31052f0a2d0220021f021b040e1e15]⟩,⟨2,0x1fb9ae91,0x110201001111,[.raw 2 0x35fdf55 25 0xa3837363731052d02270a231a211a1f020e7d130134020704]⟩,⟨2,0xb0ee32e9,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013402]⟩,⟨2,0x2a21019c9,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af11013a020b04]⟩,⟨2,0x111e63dad,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11638.length) := [(0x1a9f11e563,2,45),(0x9ff57095f,2,56),(0x97a4cf4e0,3,13),(0x21177a200,3,17),(0x286310956,3,24),(0x6570f5921,3,49),(0x314287dfc,4,32),(0x1e55a4c0cc,4,49),(0xcae1eb242,6,47),(0x6679d5ea,7,40),(0x92829c49,7,49),(0x1131c58ddd,7,58),(0x26df594b0,11,14),(0x77c1b4da,11,24),(0x11690a9a86,12,26),(0xe57ccb9e,13,13),(0xb9a3585e,13,18),(0x956bbd7,13,40),(0xfd53ad33,13,49),(0x15fc1a30d,13,54),(0x15856a811,13,57),(0x7cc5bca,14,14),(0x1709dd816,14,26),(0x2e7240353,14,44),(0x27247b6b0,14,45),(0x1311dc5f4,14,53),(0x187c74407,14,55),(0x16a00b403,14,56),(0x9051c7d6,15,24),(0xbb8ec36fa,15,35),(0x246106b7e,17,25),(0x17f38a92,17,26),(0x4f304270,17,33),(0x17dc92596,18,33),(0x35501f656,24,24),(0x9fe770f8a,24,35),(0x7ebd2265a,24,56),(0x386cbe702,25,25),(0x22e1ce0ec,25,26),(0x2d2890a6a,25,31),(0xdef2c7e0,25,33),(0x2657cd2c6,25,45),(0x4eeb629a0,25,49),(0xcdcdaf0af,25,54),(0x4c56a7515,25,55),(0x1300c6f3a,25,56),(0x7eb5a2af6,25,57),(0x48f138fe0,26,31),(0x5bdc203c2,26,35),(0x33488ace8,26,36),(0x8de4ca30,31,31),(0x118eef854,31,35),(0x423d60a2a,31,36),(0x31e4abc0,31,44),(0x21dae8007,31,47),(0x2981b086,31,51),(0x22f38578a,31,53),(0x2876b7775,31,58),(0x17f38a92,32,32),(0x9c8acfa2,32,33),(0x18a0e1088,32,47),(0x413476762,32,49),(0x95947b64a,32,55),(0x50a1f747b,32,57),(0xa0b5fde0,33,33),(0x30c338c18,33,36),(0x19cc85df0,33,47),(0x3cf7ef7bb,33,56),(0x6570f5921,35,47)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11638 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11638

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve11638 : AffineWireTree.Solves t11638 goal := N11638.conclusion
theorem solve11637 : AffineWireTree.Solves t11637 goal := N11637.conclusion
theorem solve11636 : AffineWireTree.Solves t11636 goal := AffineWireTree.combine t11636 l11636 goal solve11637 solve11638
theorem solve11635 : AffineWireTree.Solves t11635 goal := N11635.conclusion
theorem solve11634 : AffineWireTree.Solves t11634 goal := N11634.conclusion
theorem solve11633 : AffineWireTree.Solves t11633 goal := AffineWireTree.combine t11633 l11633 goal solve11634 solve11635
theorem solve11632 : AffineWireTree.Solves t11632 goal := AffineWireTree.combine t11632 l11632 goal solve11633 solve11636
theorem solve11631 : AffineWireTree.Solves t11631 goal := N11631.conclusion
theorem solve11630 : AffineWireTree.Solves t11630 goal := AffineWireTree.combine t11630 l11630 goal solve11631 solve11632
theorem solve11629 : AffineWireTree.Solves t11629 goal := N11629.conclusion
theorem solve11628 : AffineWireTree.Solves t11628 goal := AffineWireTree.combine t11628 l11628 goal solve11629 solve11630
theorem solve11627 : AffineWireTree.Solves t11627 goal := N11627.conclusion
theorem solve11626 : AffineWireTree.Solves t11626 goal := AffineWireTree.combine t11626 l11626 goal solve11627 solve11628
theorem solve11625 : AffineWireTree.Solves t11625 goal := N11625.conclusion
theorem solve11624 : AffineWireTree.Solves t11624 goal := N11624.conclusion
theorem solve11623 : AffineWireTree.Solves t11623 goal := AffineWireTree.combine t11623 l11623 goal solve11624 solve11625
theorem solve11622 : AffineWireTree.Solves t11622 goal := N11622.conclusion
theorem solve11621 : AffineWireTree.Solves t11621 goal := N11621.conclusion
theorem solve11620 : AffineWireTree.Solves t11620 goal := AffineWireTree.combine t11620 l11620 goal solve11621 solve11622
theorem solve11619 : AffineWireTree.Solves t11619 goal := N11619.conclusion
theorem solve11618 : AffineWireTree.Solves t11618 goal := N11618.conclusion
theorem solve11617 : AffineWireTree.Solves t11617 goal := AffineWireTree.combine t11617 l11617 goal solve11618 solve11619
theorem solve11616 : AffineWireTree.Solves t11616 goal := AffineWireTree.combine t11616 l11616 goal solve11617 solve11620
theorem solve11615 : AffineWireTree.Solves t11615 goal := N11615.conclusion
theorem solve11614 : AffineWireTree.Solves t11614 goal := AffineWireTree.combine t11614 l11614 goal solve11615 solve11616
theorem solve11613 : AffineWireTree.Solves t11613 goal := AffineWireTree.combine t11613 l11613 goal solve11614 solve11623
theorem solve11612 : AffineWireTree.Solves t11612 goal := AffineWireTree.combine t11612 l11612 goal solve11613 solve11626
theorem solve11611 : AffineWireTree.Solves t11611 goal := N11611.conclusion
theorem solve11610 : AffineWireTree.Solves t11610 goal := AffineWireTree.combine t11610 l11610 goal solve11611 solve11612
theorem solve11609 : AffineWireTree.Solves t11609 goal := N11609.conclusion
theorem solve11608 : AffineWireTree.Solves t11608 goal := AffineWireTree.combine t11608 l11608 goal solve11609 solve11610
theorem solve11607 : AffineWireTree.Solves t11607 goal := N11607.conclusion
theorem solve11606 : AffineWireTree.Solves t11606 goal := N11606.conclusion
theorem solve11605 : AffineWireTree.Solves t11605 goal := N11605.conclusion
theorem solve11604 : AffineWireTree.Solves t11604 goal := AffineWireTree.combine t11604 l11604 goal solve11605 solve11606
theorem solve11603 : AffineWireTree.Solves t11603 goal := AffineWireTree.combine t11603 l11603 goal solve11604 solve11607
theorem solve11602 : AffineWireTree.Solves t11602 goal := N11602.conclusion
theorem solve11601 : AffineWireTree.Solves t11601 goal := N11601.conclusion
theorem solve11600 : AffineWireTree.Solves t11600 goal := AffineWireTree.combine t11600 l11600 goal solve11601 solve11602
theorem solve11599 : AffineWireTree.Solves t11599 goal := N11599.conclusion
theorem solve11598 : AffineWireTree.Solves t11598 goal := AffineWireTree.combine t11598 l11598 goal solve11599 solve11600
theorem solve11597 : AffineWireTree.Solves t11597 goal := AffineWireTree.combine t11597 l11597 goal solve11598 solve11603
theorem solve11596 : AffineWireTree.Solves t11596 goal := N11596.conclusion
theorem solve11595 : AffineWireTree.Solves t11595 goal := AffineWireTree.combine t11595 l11595 goal solve11596 solve11597
theorem solve11594 : AffineWireTree.Solves t11594 goal := N11594.conclusion
theorem solve11593 : AffineWireTree.Solves t11593 goal := N11593.conclusion
theorem solve11592 : AffineWireTree.Solves t11592 goal := AffineWireTree.combine t11592 l11592 goal solve11593 solve11594
theorem solve11591 : AffineWireTree.Solves t11591 goal := N11591.conclusion
theorem solve11590 : AffineWireTree.Solves t11590 goal := N11590.conclusion
theorem solve11589 : AffineWireTree.Solves t11589 goal := AffineWireTree.combine t11589 l11589 goal solve11590 solve11591
theorem solve11588 : AffineWireTree.Solves t11588 goal := N11588.conclusion
theorem solve11587 : AffineWireTree.Solves t11587 goal := AffineWireTree.combine t11587 l11587 goal solve11588 solve11589
theorem solve11586 : AffineWireTree.Solves t11586 goal := AffineWireTree.combine t11586 l11586 goal solve11587 solve11592
theorem solve11585 : AffineWireTree.Solves t11585 goal := N11585.conclusion
theorem solve11584 : AffineWireTree.Solves t11584 goal := N11584.conclusion
theorem solve11583 : AffineWireTree.Solves t11583 goal := AffineWireTree.combine t11583 l11583 goal solve11584 solve11585
theorem solve11582 : AffineWireTree.Solves t11582 goal := N11582.conclusion
theorem solve11581 : AffineWireTree.Solves t11581 goal := N11581.conclusion
theorem solve11580 : AffineWireTree.Solves t11580 goal := AffineWireTree.combine t11580 l11580 goal solve11581 solve11582
theorem solve11579 : AffineWireTree.Solves t11579 goal := AffineWireTree.combine t11579 l11579 goal solve11580 solve11583
theorem solve11578 : AffineWireTree.Solves t11578 goal := N11578.conclusion
theorem solve11577 : AffineWireTree.Solves t11577 goal := N11577.conclusion
theorem solve11576 : AffineWireTree.Solves t11576 goal := AffineWireTree.combine t11576 l11576 goal solve11577 solve11578
theorem solve11575 : AffineWireTree.Solves t11575 goal := AffineWireTree.combine t11575 l11575 goal solve11576 solve11579
theorem solve11574 : AffineWireTree.Solves t11574 goal := AffineWireTree.combine t11574 l11574 goal solve11575 solve11586
theorem solve11573 : AffineWireTree.Solves t11573 goal := N11573.conclusion
theorem solve11572 : AffineWireTree.Solves t11572 goal := AffineWireTree.combine t11572 l11572 goal solve11573 solve11574
theorem solve11571 : AffineWireTree.Solves t11571 goal := AffineWireTree.combine t11571 l11571 goal solve11572 solve11595
theorem solve11570 : AffineWireTree.Solves t11570 goal := AffineWireTree.combine t11570 l11570 goal solve11571 solve11608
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
    have v10833 : Valid t10833 x := by
      refine push_valid 38 t8833 ⟨negLinear l8833, true⟩ x v8833 ?_
      change 0 < evalLinear (negLinear l8833) x
      rw [evalLinear_neg, e8833]
      exact neg_pos.mpr (hneg 4793 (by decide))
    have e10833 : evalLinear l10833 x = signedMass w 3271 := eval_mask w 3271 l10833 (by decide +kernel)
    have v11409 : Valid t11409 x := by
      refine push_valid 38 t10833 ⟨negLinear l10833, true⟩ x v10833 ?_
      change 0 < evalLinear (negLinear l10833) x
      rw [evalLinear_neg, e10833]
      exact neg_pos.mpr (hneg 3271 (by decide))
    have e11409 : evalLinear l11409 x = signedMass w 6841 := eval_mask w 6841 l11409 (by decide +kernel)
    have v11551 : Valid t11551 x := by
      refine push_valid 38 t11409 ⟨negLinear l11409, true⟩ x v11409 ?_
      change 0 < evalLinear (negLinear l11409) x
      rw [evalLinear_neg, e11409]
      exact neg_pos.mpr (hneg 6841 (by decide))
    have e11551 : evalLinear l11551 x = signedMass w 4412 := eval_mask w 4412 l11551 (by decide +kernel)
    have v11569 : Valid t11569 x := by
      refine push_valid 38 t11551 ⟨negLinear l11551, true⟩ x v11551 ?_
      change 0 < evalLinear (negLinear l11551) x
      rw [evalLinear_neg, e11551]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e11569 : evalLinear l11569 x = signedMass w 4413 := eval_mask w 4413 l11569 (by decide +kernel)
    have v11570 : Valid t11570 x := by
      refine push_valid 38 t11569 ⟨l11569, false⟩ x v11569 ?_
      change 0 ≤ evalLinear l11569 x
      rw [e11569]
      exact hpos 4413 (by decide)
    exact solve11570 x (fun j => hw.nonneg _) (weights_mass w hw) v11570
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
