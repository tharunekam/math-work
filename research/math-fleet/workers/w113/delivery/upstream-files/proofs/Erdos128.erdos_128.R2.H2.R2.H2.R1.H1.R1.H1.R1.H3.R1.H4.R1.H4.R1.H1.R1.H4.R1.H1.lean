import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
def t1212 := AffineClosure.negative t0 l0
def l1212 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t3354 := AffineClosure.negative t1212 l1212
def l3354 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3355 := AffineClosure.positive t3354 l3354
def l3355 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,1]
def t3356 := AffineClosure.positive t3355 l3355
def l3356 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t3596 := AffineClosure.negative t3356 l3356
def l3596 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3706 := AffineClosure.negative t3596 l3596
def l3706 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t3707 := AffineClosure.positive t3706 l3706
def l3707 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3708 := AffineClosure.positive t3707 l3707
def l3708 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,1,-1,-1]
def t3709 := AffineClosure.positive t3708 l3708
def l3709 : Linear 13 := ![-1,1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3710 := AffineClosure.positive t3709 l3709
def l3710 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3711 := AffineClosure.positive t3710 l3710
def t3712 := AffineClosure.negative t3710 l3710
def t3713 := AffineClosure.negative t3709 l3709
def l3713 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t3714 := AffineClosure.positive t3713 l3713
def t3715 := AffineClosure.negative t3713 l3713
def l3715 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t3716 := AffineClosure.positive t3715 l3715
def l3716 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3717 := AffineClosure.positive t3716 l3716
def t3718 := AffineClosure.negative t3716 l3716
def t3719 := AffineClosure.negative t3715 l3715
def l3719 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t3720 := AffineClosure.positive t3719 l3719
def t3721 := AffineClosure.negative t3719 l3719
def t3722 := AffineClosure.negative t3708 l3708
def l3722 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3723 := AffineClosure.positive t3722 l3722
def t3724 := AffineClosure.negative t3722 l3722
def t3725 := AffineClosure.negative t3707 l3707
def l3725 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,1,-1,-1]
def t3726 := AffineClosure.positive t3725 l3725
def l3726 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3727 := AffineClosure.positive t3726 l3726
def l3727 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3728 := AffineClosure.positive t3727 l3727
def l3728 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3729 := AffineClosure.positive t3728 l3728
def l3729 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t3730 := AffineClosure.positive t3729 l3729
def l3730 : Linear 13 := ![1,1,1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3731 := AffineClosure.positive t3730 l3730
def l3731 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3732 := AffineClosure.positive t3731 l3731
def l3732 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t3733 := AffineClosure.positive t3732 l3732
def t3734 := AffineClosure.negative t3732 l3732
def l3734 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t3735 := AffineClosure.positive t3734 l3734
def t3736 := AffineClosure.negative t3734 l3734
def l3736 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t3737 := AffineClosure.positive t3736 l3736
def t3738 := AffineClosure.negative t3736 l3736
def t3739 := AffineClosure.negative t3731 l3731
def t3740 := AffineClosure.negative t3730 l3730
def l3740 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t3741 := AffineClosure.positive t3740 l3740
def t3742 := AffineClosure.negative t3740 l3740
def t3743 := AffineClosure.negative t3729 l3729
def t3744 := AffineClosure.negative t3728 l3728
def l3744 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t3745 := AffineClosure.positive t3744 l3744
def l3745 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t3746 := AffineClosure.positive t3745 l3745
def t3747 := AffineClosure.negative t3745 l3745
def l3747 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3748 := AffineClosure.positive t3747 l3747
def l3748 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t3749 := AffineClosure.positive t3748 l3748
def l3749 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3750 := AffineClosure.positive t3749 l3749
def t3751 := AffineClosure.negative t3749 l3749
def t3752 := AffineClosure.negative t3748 l3748
def l3752 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3753 := AffineClosure.positive t3752 l3752
def t3754 := AffineClosure.negative t3752 l3752
def t3755 := AffineClosure.negative t3747 l3747
def l3755 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3756 := AffineClosure.positive t3755 l3755
def t3757 := AffineClosure.negative t3755 l3755
def t3758 := AffineClosure.negative t3744 l3744
def t3759 := AffineClosure.negative t3727 l3727
def t3760 := AffineClosure.negative t3726 l3726
def l3760 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t3761 := AffineClosure.positive t3760 l3760
def l3761 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t3762 := AffineClosure.positive t3761 l3761
def l3762 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3763 := AffineClosure.positive t3762 l3762
def t3764 := AffineClosure.negative t3762 l3762
def t3765 := AffineClosure.negative t3761 l3761
def l3765 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,1]
def t3766 := AffineClosure.positive t3765 l3765
def l3766 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3767 := AffineClosure.positive t3766 l3766
def t3768 := AffineClosure.negative t3766 l3766
def t3769 := AffineClosure.negative t3765 l3765
def l3769 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t3770 := AffineClosure.positive t3769 l3769
def l3770 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t3771 := AffineClosure.positive t3770 l3770
def t3772 := AffineClosure.negative t3770 l3770
def t3773 := AffineClosure.negative t3769 l3769
def t3774 := AffineClosure.negative t3760 l3760
def l3774 : Linear 13 := ![-1,-1,1,-1,1,1,1,-1,1,-1,-1,-1,1]
def t3775 := AffineClosure.positive t3774 l3774
def l3775 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3776 := AffineClosure.positive t3775 l3775
def l3776 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t3777 := AffineClosure.positive t3776 l3776
def t3778 := AffineClosure.negative t3776 l3776
def l3778 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3779 := AffineClosure.positive t3778 l3778
def l3779 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t3780 := AffineClosure.positive t3779 l3779
def t3781 := AffineClosure.negative t3779 l3779
def l3781 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t3782 := AffineClosure.positive t3781 l3781
def t3783 := AffineClosure.negative t3781 l3781
def l3783 : Linear 13 := ![1,1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t3784 := AffineClosure.positive t3783 l3783
def t3785 := AffineClosure.negative t3783 l3783
def t3786 := AffineClosure.negative t3778 l3778
def t3787 := AffineClosure.negative t3775 l3775
def t3788 := AffineClosure.negative t3774 l3774
def l3788 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t3789 := AffineClosure.positive t3788 l3788
def l3789 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3790 := AffineClosure.positive t3789 l3789
def t3791 := AffineClosure.negative t3789 l3789
def l3791 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3792 := AffineClosure.positive t3791 l3791
def l3792 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t3793 := AffineClosure.positive t3792 l3792
def t3794 := AffineClosure.negative t3792 l3792
def t3795 := AffineClosure.negative t3791 l3791
def t3796 := AffineClosure.negative t3788 l3788
def t3797 := AffineClosure.negative t3725 l3725
end W113Vega13.C08

namespace W113Vega13.C08.N3711
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3711
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3711.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xb0115a5e1b7c5d810,0x1101210000,[.raw 2 0x3f5ddff 36 0x132024b33212b032808cc231e20018c1f1e1a018c166e1203d61001dc0e039003099719]⟩,⟨2,0x36bc4af841b72fec,0x1101001210001,[.raw 2 0x177ddfd 12 0x1330131012d022308012702]⟩,⟨2,0x3e6301072d5aa16cc,0x2101001010011,[.raw 2 0x377ddf5 6 0x13302013102]⟩,⟨2,0x1464b0ce65e500d64,0x1101001020011,[.raw 2 0x177dff5 11 0x13302012b192701261907]⟩,⟨2,0xa853a55564c42e4f8,0x1101001010021,[.raw 2 0x177ddfd 6 0x13302012702]⟩,⟨2,0x89a452d3689b90404,0x101201010001,[.raw 2 0x377ddfd 10 0x12d0201330131012706]⟩,⟨2,0x250df5df09f348814,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x42d2847a6dd04af54,0x1001010120001,[.raw 2 0x1f777fd 10 0x1360222040135020204]⟩,⟨2,0x28f26e5caad6e8b68,0x1001010120101,[.raw 2 0x1f777dd 21 0xd2b072a012602ac230a1a78183c0e02c50f013502]⟩,⟨2,0x3d12eddfb1212e4ec,0x1101211000,[.raw 2 0x3f5dd7f 35 0x132020304492b242a012901280dd62314200a1e141a0a160a1305da1002fc0e0ea119]⟩,⟨2,0x3f76f128ea8d075d8,0x1101120000,[.raw 2 0x3f5d7ff 19 0x132020a35012b0a2304180610080e14030f0f]⟩,⟨2,0x21c2e81a51e29a590,0x1110010021111,[.raw 2 0x15f7f55 19 0xa35012b0a2304180610080e14030f0f013202]⟩,⟨2,0x337998b7b110426f8,0x11010020111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3711.length) := [(0x169fb0a8c44b7cea10,2,14),(0x1c1746367629c45500,2,17),(0x9077728f5aef1e240,2,22),(0x108bf5b65bad62268,2,33),(0x511b87fdf3f611030,3,22),(0x28bde63c3f5db5068,3,24),(0x7186202ecc69f14d8,3,26),(0x378c0b7095459aece,3,43),(0x1cccb6e2b77f120958,6,24),(0x1f90dc2aad21c8570,11,31),(0x9768fcd80d7fb24668,11,35),(0x65b8563dfd57a4630,11,43),(0x40b00f7e6e10e30c4,13,51),(0x51ac6d08d8cfe9ae0,14,14),(0x62514423d586b398,14,16),(0x90aba112c982d3068,14,26),(0x6014fd540a3c9b390,14,30),(0x6463b5476a55e2b60,14,32),(0x10ccbe3c38dc9fb68,14,33),(0x951d82274f264429c,14,39),(0x1470efa593b683602,14,43),(0x1a347beed7487c18ec,14,52),(0x1d39c2ccd45b13b2a,15,43),(0x173a9edc89a3e0cbe0,16,16),(0x72c4b5291f0ccac60,16,31),(0xe35ab366646558d78,16,36),(0x29968c20fc16472a2,16,43),(0x89dfaf970f146d58c,17,51),(0x13fe09e45b1b97178,17,53),(0x10a52e2d9d21282c,18,43),(0x33bfca8a2237a2160,18,51),(0x4cef8d898b20283a8,18,53),(0xff90460e099f57084,20,54),(0x85e5aa788ac3db5d8,21,52),(0x8e173d77d1997d80,22,22),(0x247e6540316b6fee8,22,24),(0xb7d5b1f804ed4518,22,32),(0x18bae0322ff28a2a2,22,43),(0x183a7881af6294bd7c,22,52),(0x165d6d5eca46823ad4,22,53),(0x2400c3f9353721108,23,54),(0x414ee4e0f78c0dcd0,24,31),(0x431846b9859b72d310,24,35),(0xc670cc767bf50fc44,24,49),(0x19adfb40a4a6a039c8,24,54),(0x2dec200cd0cdb4048,25,45),(0x3ff9b941238b7d18,26,43),(0x3198c58cf45485948,26,51),(0xbefde479f6571548c,29,51),(0x185eeaec2b0c5e1ed0,29,54),(0x29e2e8da4259db57e8,30,45),(0x1e52216712dac216,31,43),(0x7078750b241c9f890,31,45),(0x11b31f0617a24194a4,31,48),(0x14f2ac3136db65d78,32,32),(0x1f8dbcdd714572e90,32,52),(0xeb188e6d6baea2430,32,53),(0xad2ba8810ad75ac,33,43),(0xffd882ac5dc1be254,33,50),(0xeeabf50e941f38930,33,53),(0x7169c6391e3bea824,33,54),(0x1e7cac3af35bac64,35,38),(0x3ea759d1b750e1ab68,35,44),(0x33c07b3b438386c128,35,45),(0x51046f9e270c68ec8c,35,48),(0x32fc57af42622e351c,35,52),(0x13c265f349db1e8f,43,43),(0x7aca1170d189eaf98,43,45),(0x139830bfdc1e32d7f,43,51),(0xab336debcb6d676e4,44,51),(0x38812fd60c2c97602e,45,53),(0x500dcde796886454ba,45,54),(0x21a9b954e874d275cc,47,52),(0x7338b39f5dc43e1ea,50,50),(0x48495194e5adf0310,50,53),(0x29e1a9255d3181340,50,54),(0xdd515b2715702856e,53,54),(0x18a43322af9adf2058,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3711 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3711

namespace W113Vega13.C08.N3712
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3712.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x120d3312,0x1101210000,[.raw 2 0x3f5ddff 36 0x132024b33212b032808cc231e20018c1f1e1a018c166e1203d61001dc0e039003099719]⟩,⟨2,0xb45d030,0x1101001010021,[.raw 2 0x177ddfd 6 0x13302012702]⟩,⟨2,0xbfd98e0,0x2101001010011,[.raw 2 0x377ddf5 6 0x13302013102]⟩,⟨2,0x2bec0b5,0x1101001210001,[.raw 2 0x177ddfd 12 0x1330131012d022308012702]⟩,⟨2,0x1688ecc,0x1101201010001,[.raw 2 0x177ddfd 10 0x1330131012d06012702]⟩,⟨2,0x8c9a1,0x1101120000,[.raw 2 0x3f5d7ff 19 0x132020a35012b0a2304180610080e14030f0f]⟩,⟨2,0x5768dd9,0x1110010021111,[.raw 2 0x15f7f55 19 0xa35012b0a2304180610080e14030f0f013202]⟩,⟨2,0x4f6f7d7,0x110101021010,[.raw 2 0x35ddf77 21 0x135020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x3ac8f0c,0x1100101121000,[.raw 2 0x17dd77f 8 0x12f020134020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3712.length) := [(0xa8c12,0,0),(0x151805,0,1),(0x15180c,0,2),(0x151943,0,3),(0x15179e,0,4),(0x151801,0,5),(0x1515ee,0,6),(0x1516d3,0,7),(0x1514f5,0,8),(0x15164c,0,9),(0x151758,0,10),(0x1518f2,0,11),(0x15178f,0,12),(0xa8bc1,1,1),(0x15195f,1,2),(0x1516ee,1,3),(0x1515d3,1,4),(0x151666,1,5),(0x1515e1,1,6),(0x151808,1,7),(0x15192a,1,8),(0x151415,1,9),(0x151959,1,10),(0x151825,1,11),(0x151606,1,12),(0x63b7ebd2,1,14),(0xa8c13,2,2),(0x1518d5,2,3),(0x151637,2,4),(0x151967,2,5),(0x1514e8,2,6),(0x151737,2,7),(0x15155c,2,8),(0x1518ff,2,9),(0x151412,2,10),(0x1517e2,2,11),(0x1518f6,2,12),(0x1b39332f,2,45),(0x100d1f33,2,47),(0x52a19449,2,48),(0xa89b0,3,3),(0x151462,3,4),(0x151783,3,5),(0x1513b5,3,6),(0x1519bc,3,7),(0x151ba0,3,8),(0x1517f2,3,9),(0x1513a3,3,10),(0x15136b,3,11),(0x1518c3,3,12),(0x7a3bb8ca,3,16),(0x7c2abfe,3,24),(0xbc0aa882,3,35),(0x75716658,3,50),(0x100aa0445,3,52),(0xa8b68,4,4),(0x15162f,4,5),(0x151772,4,6),(0x1518c4,4,7),(0x151a0e,4,8),(0x1517bf,4,9),(0x151681,4,10),(0x15147f,4,11),(0x15178d,4,12),(0xa8c17,5,5),(0x1514bb,5,6),(0x151868,5,7),(0x151779,5,8),(0x1516ab,5,9),(0x1517dc,5,10),(0x1515ae,5,11),(0x151925,5,12),(0xa8db9,6,6),(0x15185b,6,7),(0x151b49,6,8),(0x1517ec,6,9),(0x151746,6,10),(0x1515de,6,11),(0x151531,6,12),(0xfb87a74,6,24),(0xc63b7adb,6,45),(0xd53267,6,52),(0xa8acc,7,7),(0x1513bb,7,8),(0x151858,7,9),(0x1516bf,7,10),(0x15199d,7,11),(0x151731,7,12),(0xa893d,8,8),(0x1517d1,8,9),(0x1518ed,8,10),(0x151cf9,8,11),(0x151530,8,12),(0xa8b87,9,9),(0x151947,9,10),(0x1515ef,9,11),(0x1518c6,9,12),(0xa8a90,10,10),(0x151548,10,11),(0x151768,10,12),(0xa8ad8,11,11),(0x1514dc,11,12),(0x118aac6e,11,14),(0x616f024,11,31),(0x8831b29,11,43),(0xa8d60,12,12),(0x1de3528c,12,52),(0x1f5a6f7,13,43),(0x2b15a50,14,15),(0x33b61ba,14,24),(0x75e7d8e,14,26),(0x7504342,14,30),(0x67c8b4,14,32),(0xa1f5e8f,14,35),(0xc6c2c11,14,44),(0xcffe595,14,51),(0x2377248e,14,52),(0x103e4dc9,14,53),(0x1b7925,15,31),(0x44418a,15,43),(0x691beb,16,43),(0x7f2e514,16,49),(0x480b32,17,43),(0x1e74495,18,43),(0x1a7197,19,43),(0x1e6288,22,49),(0x10e451d7,24,35),(0x21f4c62,24,43),(0x1aa6009b,24,47),(0x10777e7,24,51),(0xa54be02,25,45),(0x5bec43b,25,50),(0x80316eb,25,54),(0x11dd4257,26,49),(0x4a8f56,27,43),(0xfcee9a,29,43),(0x65f720,31,38),(0x314e76,31,43),(0x1aa36a7a,31,45),(0x31bbd94,31,51),(0xdee3b28,31,52),(0x5308bb7,31,53),(0xa8f62dd,31,54),(0xcec9a6e,32,51),(0x91afc37,32,53),(0x1445d03f,35,35),(0xe2feb780,35,45),(0xde40c25,35,50),(0x30d7ad9f,35,51),(0xa482938e,35,52),(0x6da35774,35,54),(0x3e0cccb2,36,48),(0x68313a8,36,54),(0x26050c25,39,47),(0x2e3a90,43,45),(0x567b38,43,51),(0x63bd42f4,45,53),(0x27908d2,47,53),(0x7af8008,49,51),(0x63eb4d42,49,52),(0x68ab861c,49,54),(0x4a1c2a4,50,51),(0x19af9057,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x195fda,![16,-20,40,14,-10,11,-40,17,-4,-5,-3,-22,34]),(0x850fa,![1,-7,-5,1,-2,-7,19,6,5,29,4,-40,-10]),(0xb0d4d,![8,40,-40,1,-9,1,-30,6,5,-3,11,-22,27]),(0xcb533,![14,-31,40,-1,-13,-12,-31,28,28,-27,20,-27,19]),(0x9d19d,![12,27,5,24,-6,-6,-40,-12,-1,13,7,-20,23]),(0x24db84,![6,26,-5,-20,-13,8,-24,2,11,-40,8,21,-14]),(0x87263,![5,-2,-8,-40,-18,0,-7,15,34,15,-25,-34,6]),(0x201c7,![4,21,-9,-14,-8,38,2,-7,-40,22,-20,2,-10]),(0x27824,![4,26,-24,-5,-8,15,-40,-8,-7,-10,31,-26,36]),(0x1bba88,![11,21,17,20,-6,3,-24,-5,-8,-30,0,40,-14])]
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
theorem conclusion : AffineWireTree.Solves t3712 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3712

namespace W113Vega13.C08.N3714
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3714
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3714.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x7ed45,0x1101001010021,[.raw 2 0x177ddfd 6 0x13302012702]⟩,⟨2,90624,0x2101001010011,[.raw 2 0x377ddf5 6 0x13302013102]⟩,⟨2,46427,0x1101001020011,[.raw 2 0x177dff5 11 0x13302012b192701261907]⟩,⟨2,43055,0x1101201010001,[.raw 2 0x177ddfd 10 0x1330131012d06012702]⟩,⟨2,8613,0x101201010001,[.raw 2 0x377ddfd 10 0x12d0201330131012706]⟩,⟨2,88021,0x1101001210001,[.raw 2 0x177ddfd 10 0x135012f012e06012702]⟩,⟨2,30289,0x1100101211000,[.raw 2 0x17ddd7f 10 0x12f020135012e012706]⟩,⟨2,66592,0x1101210000,[.raw 2 0x3f5ddff 36 0x132024b33212b032808cc231e20018c1f1e1a018c166e1203d61001dc0e039003099719]⟩,⟨2,18647,0x11010020111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,17119,0x1110010201111,[.raw 2 0x15f7f55 36 0x4b33212b032808cc231e20018c1f1e1a018c166e1203d61001dc0e039003099719013202]⟩,⟨2,8919,0x110101011012,[.raw 2 0x35ddd77 10 0x12e0224020306013502]⟩,⟨2,19263,0x11010020011,[.raw 2 0x3d77ff5 8 0x13402012f020204]⟩,⟨2,42937,0x1001010200101,[.raw 2 0x1f77fdd 10 0x13502012f012e012706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3714.length) := [(833,0,0),(1355,0,1),(2218,0,2),(2388,0,3),(2303,0,4),(1485,0,5),(1291,0,6),(2001,0,7),(2611,0,8),(1236,0,9),(2160,0,10),(2543,0,11),(2479,0,12),(1324,1,1),(1422,1,2),(0x1f6940,1,3),(1237,1,4),(2249,1,5),(2933,1,6),(1540,1,7),(1675,1,8),(2235,1,9),(2218,1,10),(2193,1,11),(1424,1,12),(0x9f0fb,1,14),(633,2,2),(2214,2,3),(2256,2,4),(2613,2,5),(1870,2,6),(1891,2,7),(1085,2,8),(2561,2,9),(1983,2,10),(410,2,11),(1472,2,12),(86300,2,47),(0x30b0d,2,49),(0x2aa548,2,54),(845,3,3),(2106,3,4),(1126,3,5),(0x7bc877,3,6),(1726,3,7),(2219,3,8),(1419,3,9),(1639,3,10),(2698,3,11),(0x84ff8,3,12),(0x527980,3,36),(39319,3,43),(0xab68e,3,49),(0x161a71,3,54),(1417,4,4),(1191,4,5),(661,4,6),(2095,4,7),(2796,4,8),(792,4,9),(1897,4,10),(2404,4,11),(2597,4,12),(1032,5,5),(2652,5,6),(2067,5,7),(1722,5,8),(2497,5,9),(1544,5,10),(2373,5,11),(1822,5,12),(1314,6,6),(2086,6,7),(1926,6,8),(2222,6,9),(1959,6,10),(0x3573b6,6,11),(1217,6,12),(0x23780e,6,35),(0x876a84,6,45),(0x3dee77,6,46),(0xe35a4,6,53),(931,7,7),(1421,7,8),(2505,7,9),(1785,7,10),(1376,7,11),(1862,7,12),(702,8,8),(1953,8,9),(1990,8,10),(1477,8,11),(1652,8,12),(1214,9,9),(1615,9,10),(1770,9,11),(1765,9,12),(26618,9,43),(919,10,10),(2385,10,11),(1880,10,12),(283,11,11),(1263,11,12),(0x56862,11,43),(1150,12,12),(0x33b01,12,43),(0x5642e,12,50),(0x2b54ea,12,53),(46805,14,25),(74483,14,30),(0x3d0a2,14,39),(1966,14,43),(0x3be7d,14,50),(0x33087,14,52),(3860,17,43),(0x835fb,20,54),(0x30b1d,24,32),(0x816ae,24,50),(0xb8c6e,24,51),(0x45279,24,53),(0x5ace7,24,54),(26400,25,32),(0x25004,25,45),(0x277b9,30,32),(25592,31,32),(0x2d7c5,31,35),(38047,31,52),(28365,32,39),(0x4d311,32,52),(59936,33,35),(23827,33,47),(0x404d8,34,54),(0xa7125,35,50),(0x102581,35,51),(0x4332c,35,54),(0x1ab42,36,48),(0x19997f,36,52),(3961,38,43),(0x18541a,39,45),(0x85a65,39,47),(0x31a827,39,53),(89698,43,45),(84283,43,46),(0x1ab59,43,51),(0x1bea9,43,53),(0x7289b,47,52),(0x7abfd,48,51),(21293,49,53),(0x26f76,50,51),(0x6e07a,50,54),(41896,51,51),(0x61106,51,54),(0x53971,52,53),(0x1b4ecd,52,54),(0x8fb90,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(75421,![0,1,2,0,1,-1,-2,-2,2,1,1,-4,4]),(736,![9,-21,-27,22,23,19,4,-9,-30,20,7,-40,-13]),(1679,![9,-40,7,-1,31,-12,-30,7,1,12,-11,-25,33]),(243,![17,14,-15,9,9,-20,-24,-6,23,-40,8,16,8]),(3329,![3,-1,7,8,-1,-5,8,7,-10,-21,-2,40,-12]),(397,![37,-27,-4,27,40,-4,-31,-6,-33,-12,2,-9,18]),(1467,![5,26,-22,22,-15,7,-29,8,26,-40,14,-11,-8]),(0x19870,![0,1,0,0,1,1,-3,-2,0,0,1,-2,4]),(308,![5,-23,18,-40,-1,3,-7,12,-12,7,0,-4,4]),(216,![40,-16,-3,7,37,-24,-24,-4,0,-26,6,-6,-23])]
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
theorem conclusion : AffineWireTree.Solves t3714 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3714

namespace W113Vega13.C08.N3717
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3717
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3717.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x797be8a97e3d593dd7ea0fe,0x1101201010001,[.raw 2 0x177ddfd 10 0x1330131012d06012702]⟩,⟨2,0x8e63f3219f0aa7b346522ea,0x100100121100,[.raw 2 0x37df75f 12 0x13701360131060138020a04]⟩,⟨2,0xaf7d73014aec69c33dfc114,0x200100111100,[.raw 2 0x3fdf55f 14 0x137013601310601330131013006]⟩,⟨2,0x6e3d425fba40695a3b59096,0x1101001010021,[.raw 2 0x177ddfd 6 0x13302012702]⟩,⟨2,0x19ab65653e70dc86ad984050,0x1101210000,[.raw 2 0x3f5ddff 40 0x1320202f737643502f72f512b0b281198236e2002ca1f461a03e01601b41208f41004a60e16a21b]⟩,⟨2,0x89811cdc32b7ad093f2cf4,0x1101211000,[.raw 2 0x3f5dd7f 35 0x1370132013106492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨2,0x2bfe94dc72763ca1a47188e,0x101001021011,[.raw 2 0x377df75 23 0x137020f3814360a340a3328310420021d0215020d1913]⟩,⟨2,0x1b374b7cccaa1ddcca5cd95a,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x36898113b7f9b3ab674771c,0x2101001010011,[.raw 2 0x377ddf5 6 0x13302013102]⟩,⟨2,0x1230fc38c09d2a6335dd12c2,0x1100101211000,[.raw 2 0x17ddd7f 19 0x12f020a36053405320530021f061602150f0f]⟩,⟨2,0xcc21d5ea626760bd2d855de,0x101201010001,[.raw 2 0x377ddfd 10 0x12d0201330131012706]⟩,⟨2,0x731ea29a2c52ae2e9df5ba0,0x1000120110100,[.raw 2 0x1fdf5df 14 0x138013601310601370131013006]⟩,⟨2,0x861207e600b68e10c6eb7a6,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13801370136023108013002]⟩,⟨2,0x5e7cd863cd524de6450f888,0x1001011020011,[.raw 2 0x1f75ff5 12 0x13802013701360131020a08]⟩,⟨2,0x4d6b44faf829c4c5bd1e552,0x110101010012,[.raw 2 0x35dddf7 12 0x12e02240401370135013106]⟩,⟨2,0x5d8f455f9fa36950a37de4c,0x11010020111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0x3390ad491efd3da7ac8cf24,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x13802013701360231013008]⟩,⟨2,0x711bec789ffddee9344a88,0x1110010200111,[.raw 2 0x15f7fd5 35 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea11701370132013106]⟩,⟨2,0x593cfb3e083dce63e1dcbd0,0x1001010200101,[.raw 2 0x1f77fdd 10 0x13502012f012e012706]⟩,⟨2,0x1ce10b15575c4d4c5820fee,0x1001010101102,[.raw 2 0x1f7775f 12 0x1370135013106012e022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3717.length) := [(0x14f9b7932c27bbbff7a5f5d0,6,24),(0x60f37733304b987fac2abc98,6,29),(0x3b36b5fc1ecb46a0f115950,6,38),(0xa241f6d71cf107d46ff8924,13,48),(0x21685c331b2bdc9b939961e4,13,55),(0xaba60851c5f256e8ded7640,14,14),(0x1adbac4a9863e8a61283d1c,14,43),(0x6561e45086cbc3a7ed74778,14,52),(0x5147b18cff51fec5b9c11e6,15,43),(0x136e3b9bfe71b1315e7e83b2,15,47),(0x91fbbab10e89d9fbde4eb2e,15,49),(0xd4b48c4228a3ecb8dd9ab1c,16,16),(0x3d68ee6a4908d1f47667970,16,35),(0x6302b3691863fbbe41fc4f50,16,36),(0x1f687bb149fa5f5ca2f9856,16,43),(0x5e981dbbb61b7dc975ec244,16,49),(0x5e81cf951ee20d202f55062,17,50),(0x3bccb454ea24246a1beaf50,18,43),(0x62eb58c44e52d5eb742c884,18,55),(0x2b52033618210f84e676e6b0,19,55),(0x85d21af70cb7a396c0ea0b4,20,21),(0x11245e37366151bc0ef2e47c,20,35),(0x15d3383696d7f2ec4ac4dd4,20,43),(0x7a22491dfce9281ae06d850,21,24),(0x18b588cf69bbe3838ce62028,21,50),(0x85cfc9b789b1b57eca27db0,22,22),(0x5f076b8f5f165abd426cbc,22,43),(0x15027089752adc39f7be532,23,50),(0x2df7f79810b534bdf129c8e,23,55),(0x574a7dd83511c7ae7701910,23,56),(0x2f1d0f04eea899111848092c,24,35),(0xff21de024c189ac75a841a2,24,50),(0x1817d38d293d2bf9c64890d0,25,50),(0x108b39128ff1d8e396a5457c,26,53),(0x1f64b5eba1ac421cd9d3b26e,26,55),(0x1a50784477ff762e148fffd2,27,50),(0x428698c68ee3f91d0e63e38,27,55),(0x227a2e44e7e5bdf9b7695658,29,35),(0x405504a0bba781585830ed8,29,43),(0x22f4dad7fdd75790b0c4616,29,56),(0x4dc5c10dfb582165bf35ef4,30,31),(0x13bcdbfaffcf47c393e27a10,30,36),(0x2e36916299681844054a9f0,30,54),(0x10e7ba4d0cbde825c1f51bf0,31,31),(0x159ea09ef33ccb6b41810e34,31,44),(0x28320aa9a53c7957536d3ee,31,50),(0x322c29b8b5743805507a6e2e,31,54),(0x4c1b0c012ef1fc61aded869a,32,45),(0xbba6d73a938a516fb458db0,32,47),(0x359fb41f7c9af21008e88a94,33,50),(0xc04fb0ddc90bdfe6d1324f4,33,53),(0xc0920b256f334709408f8ac,33,55),(0x2ab25ee37b67c4e2eaef486,36,42),(0x4a8d9a3db685f3077eaa3fb,38,47),(0x83a1b1d8ee989a7d90ef3,38,50),(0x25957e0cd3e9a05b15506c7,38,55),(0x26f99a60ed8acac00eb89cc8,39,53),(0x12b20b1689d5f80b7d5685,40,43),(0x1cd84c081f8d7f4de5e6471,40,55),(0x2a53f2798266fb4c132a72d,40,56),(0x336bcfebe4399f870fbea06,41,49),(0xb122e92a60c0fa51b53a3,43,43),(0x184402bcff2d40c0ee1fe27,43,51),(0x7444c92af17925e7d455dd0,43,53),(0xcbad89cbc02a5106384bd158,45,56),(0x64982d26c8ea195c92b1cd47,47,54),(0x1999f55cccc2deb24bcdac4b,48,52),(0x610ba64c97c5e92ba0803159,50,50),(0x65d3acf4cc3615549ae8ac1,51,51),(0x297d93fe1f5b49433de04ab1,53,54),(0x7d5389f532116c5b8b20a12,55,55),(0x36548c8a2f54681a570d41df,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3717 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3717

namespace W113Vega13.C08.N3718
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3718
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3718.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x907f157536a6bc8e09836,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x91c70b744ce0e460c6db8,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x133020138020704]⟩,⟨2,0x8886d05155a84177be248,0x1102001010011,[.raw 2 0x17fddf5 25 0x133020a38053705340a320a310530021f04180216020e0f15]⟩,⟨2,0x52b2d289d1a14d454d438,0x1101001020011,[.raw 2 0x177dff5 11 0x13302012b192701261907]⟩,⟨2,0xc8dc8907604af0e8a73e,0x2101111000,[.raw 2 0x3fdd57f 27 0x13701320131060a3805350a340f330531021f02180210040e0f13]⟩,⟨2,0xb73c39c023171cd734b54,0x1101001010012,[.raw 2 0x177ddf7 39 0x1330206a038068735068732068731422b032a212806b9271420058a1f14180a1702d41613921b]⟩,⟨2,0xe1e9881a302b419048ac6,0x2101110000,[.raw 2 0x3fdd5ff 25 0x132020a380f3705350a340f331431021f02180210040e0f15]⟩,⟨2,0x17ec6e0bcbf3f78d9d1e04,0x1201110000,[.raw 2 0x3f7d5ff 25 0x132020a38053705350a34193314310a24061f021802100f15]⟩,⟨2,0x1ffa81ffcb8c6bb8dae7c0,0x200100111100,[.raw 2 0x3fdf55f 14 0x137013601310601330131013006]⟩,⟨2,0x18b5cf8bc87175a6b14de0,0x1001010210001,[.raw 2 0x1f77dfd 16 0x1350134012f06013801330127020608]⟩,⟨2,0xa562555c37b2e6cfd352c,0x1101201010001,[.raw 2 0x177ddfd 10 0x1330131012d06012702]⟩,⟨2,0xcfd26b27a1664704d4f8e,0x1011011020011,[.raw 2 0x1d75ff5 16 0x1340133013102060801370136013106]⟩,⟨2,0x118e374bffda1674916f90,0x1100101211000,[.raw 2 0x17ddd7f 32 0x12f0214381437463614352d3419322d30012b2827021e0a1b28161a1501a01b]⟩,⟨2,0x3b19d8e6e0834b0d2cf4e,0x1101000210001,[.raw 2 0x177fdfd 16 0x138013501340133012f0a0127020604]⟩,⟨2,0xe922238f18eed5b8f8e4,0x1021011010011,[.raw 2 0x1f75df5 12 0x13401330131020608013802]⟩,⟨2,0xa3f509988c89301dcf640,0x101201010001,[.raw 2 0x377ddfd 10 0x12d0201330131012706]⟩,⟨2,0xb1348ad592cb9c42bba48,0x110210001111,[.raw 2 0x35f7f55 29 0xa38053705350a340a3305310a24061f021802100f1501330132013106]⟩,⟨2,0xe3d6b43740dd19faf7d4,0x112010001111,[.raw 2 0x35f7f55 27 0xa380f3705350a340531021f02180210040e0f1301330132013106]⟩,⟨2,0x52fddb53f4241fac27b96,0x1112010000111,[.raw 2 0x15f7fd5 27 0xa3805350a340f330531021f02180210040e0f1301370132013106]⟩,⟨2,0x132e50d7450edf0139498,0x1110210001111,[.raw 2 0x15f7f55 25 0xa38053705350a34193314310a24061f021802100f15013202]⟩,⟨2,0xe49f76ff68f713fc647e2,0x1112010001111,[.raw 2 0x15f7f55 25 0xa380f3705350a340f331431021f02180210040e0f15013202]⟩,⟨2,0x430fbeeb69fee7b43ad0c,0x100100121100,[.raw 2 0x37df75f 16 0x1370136013106013401330131020608]⟩,⟨2,0x7cf374375a90db1819ad2,0x110100010012,[.raw 2 0x35dfdf7 18 0x13801340133022408013701350131020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3718.length) := [(0x23967f577b90ccbb7e4c7e,3,38),(0x659d0818ca5fdbbe39b740,6,27),(0x8ebcda2c158b9228455d0,6,38),(0x5055ea395f14e217ec2c,13,31),(0xb93108c6dd322f1fe956c,13,33),(0x1b0032289ddd7b9a6f61a,13,43),(0x26e6dadd364e1f3b4ac,14,32),(0x482425b88292e5b87b40,14,38),(0x238b359bcf2b5081802ae,14,43),(0x465ccc0e5ea02ba0b2e010,16,35),(0x5c43669df460c9d74c46f0,16,36),(0xea156d7c9c3be284d8878,16,39),(0x37d58331cee791eee2948,16,43),(0x942717480e5e4b74e794a,16,49),(0x31b9aaa3193161a0c438f0,16,56),(0x3df9be6256329872f34c9c,17,51),(0x52e537d742b20762f4e7a,18,43),(0x176a9bce2bf09995d2fa,19,43),(0x15033208658d467cee4b54,20,25),(0x2a1d9ca1efa644f61078de,20,49),(0x1e6a2989d70fb3b7e27de4,21,24),(0x326e0833fe79e0b3fc51b4,21,51),(0x776354bfc77e2fcdfeb29e,21,52),(0x106d2a9a2d8a5d03048af8,22,24),(0x8d681b309c47eac587b24,22,26),(0x5fd11bd85096eaf7e13a4,22,52),(0x2db75e2f687ce029b1952,24,43),(0x3dfde740fcaf5992486cf4,24,47),(0x3b4fdf86e40226a9a3e100,24,50),(0x49f629e7c65d0322eae58,24,56),(0x3b0a2de6d8938c2b95d8,25,31),(0x84abe8775063079cd2a4,25,43),(0x867de75d7f06f216c55e4,25,53),(0x5567a965cf437f97406f00,25,56),(0x91f8b0e9d0f0985ab72f8,26,35),(0x157b031a64627bfaf8198,26,43),(0xe48f34a07d10da897e212,26,51),(0x873a4c00d0be0a7b0d8f4,26,55),(0x30edb1ba6d9c489688d132,26,56),(0x26687aee90957a4ddd974,27,47),(0x529b28e81f10ca0340190,28,51),(0x207f674133453ea94c10,28,55),(0xb1cb417a539ba14de96b2,29,50),(0xdece21a56d6e2f46cb17c,29,52),(0x1ec237fd710047fbdbbb5c,30,31),(0xaf2c09a316688e4fefdb4,30,36),(0x387aa868a2c12e3a48810,31,32),(0x217fb8af3d81c8ebc83d0,31,38),(0x26bde37e1c7f5aed36586,31,43),(0x102496f6dfa3db90500a4e,31,52),(0x3ffae55ceb1594c56ecee,31,54),(0x357e951557e467a76be50,32,48),(0xda9ea3cf62dfd822dc5da,32,51),(0x828cdf48e155293e8b98a6,32,56),(0x5913b9e3fa4e9e248dac0,33,47),(0x2c8b76e3459c1be071dc12,33,48),(0xd7373c80874038c3429de,36,41),(0x41fa94a9c318193abfa,38,49),(0x257d5eaca3b7d8502508a,38,50),(0x8c3349574a2ea8a5b964,40,43),(0x732944df612792a240627,40,52),(0x66631508ef682a264653e,41,55),(0x34567f72b0b5b6c90c80,43,43),(0x4c865a96cbbd2c07f2794,43,54),(0x137b1f5adf261a052d70f3,44,55),(0x35b8f90ab24393a876d71,47,54),(0x113ef4bfd9be54a1e5fd03e,50,50),(0x7202c67b5e169f8c907b6f,54,56),(0x40349cf362852eb6b89152,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3718 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3718

namespace W113Vega13.C08.N3720
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3720
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3720.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xba275aeb5db9c9b4c7c7da,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13601330131060130020304]⟩,⟨2,0xa9b79901f607ffa3709d86,0x1200100111100,[.raw 2 0x1fdf55f 12 0x13601330131020308013002]⟩,⟨2,0xa8aa097a3a5415560cc544,0x200100111100,[.raw 2 0x3fdf55f 12 0x13602030401330131013006]⟩,⟨2,0xecf334206c4e1159cec4bc,0x100100120100,[.raw 2 0x37df7df 14 0x13602013801330131020a02030a]⟩,⟨2,0x790a00eba6e09bad5ce712,0x100100121100,[.raw 2 0x37df75f 14 0x136020304013801330131020a08]⟩,⟨2,0x175915026adaa31acea4bc4,0x1101001010021,[.raw 2 0x177ddfd 6 0x13302012702]⟩,⟨2,0x540973d1a34daee78440f2,0x1101001021011,[.raw 2 0x177df75 41 0x13302030405bc380baa3705ee3605d5343f2b21260a21028e2002c01e0a1d0a190a1502b61411b11b]⟩,⟨2,0x1b3ea52b4851c05689dee4,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x13302013601310130020308]⟩,⟨2,0xc0862dec9120434a459de0,0x2101001010011,[.raw 2 0x377ddf5 6 0x13302013102]⟩,⟨2,0x3d1a224006fcdd1642edd94,0x1101210000,[.raw 2 0x3f5ddff 36 0x132024b33212b032808cc231e20018c1f1e1a018c166e1203d61001dc0e039003099719]⟩,⟨2,0x2e97d27807c1fc76ccb529c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x151bc3cac8ad4ff9169bfc,0x1101201010001,[.raw 2 0x177ddfd 10 0x1330131012d06012702]⟩,⟨2,0x2e2663f0cd18975b7233e5c,0x101201010001,[.raw 2 0x377ddfd 10 0x12d0201330131012706]⟩,⟨2,0x1ecd946c02b703b0b19ea50,0x1100101211000,[.raw 2 0x17ddd7f 19 0x12f020a36053405320530021f061602150f0f]⟩,⟨2,0x113ef34fb47c51dcd09bbd2,0x1000120110100,[.raw 2 0x1fdf5df 14 0x138013601330231080130020304]⟩,⟨2,0x7dda57a95287951fc24a10,0x1000120111100,[.raw 2 0x1fdf55f 14 0x13801360133023102030a013002]⟩,⟨2,0x868eb194ee764d33c868a6,0x1001011020011,[.raw 2 0x1f75ff5 14 0x13801330131060136020a020306]⟩,⟨2,0x996ab17c783cfee08cba6a,0x110101011012,[.raw 2 0x35ddd77 10 0x12e0224020306013502]⟩,⟨2,0xb29cb634bd547e588a7be,0x1110010200111,[.raw 2 0x15f7fd5 33 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea1170132020304]⟩,⟨2,0xe57f8f17c5352c1a458934,0x11010020111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩,⟨2,0x75bddbde7277e168b3cd52,0x1001010200101,[.raw 2 0x1f77fdd 10 0x13502012f012e012706]⟩,⟨2,0x1215a0e29c75506da401ba2,0x1001010101102,[.raw 2 0x1f7775f 10 0x135020304012e022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3720.length) := [(0x12c1abc4330b82c40d6bfcc,3,40),(0xbaa41f4e4aa1a0294b2bc0,3,41),(0xc260391471751880c01fbc0,6,24),(0xc520552b51626c13edc26c8,6,29),(0x54b64e5c5cc2efc39ecac2,6,38),(0x468e21c4bffaf5a063e5c1c,13,48),(0x17cb53961a93a8b7aac8ee4,13,51),(0x2cc4e882bb07979123c77c,13,52),(0x199e71e6c7cd76cc1a300,14,43),(0x3064127394660ee1b76b6ae,14,48),(0x9b23c3c7cd7976ebc2d82,14,52),(0x1591af53205e5f4c14b3c08,14,56),(0x3a8ebbc60399a9d2c4c426,15,43),(0x2c18810363ffc07e6a544e0,16,16),(0x17ac67035b517b089efe798,16,35),(0xa4c893443d3b98a189caf2c,16,36),(0x9656e22512dc57bb54b96c,16,43),(0x1a9c81917cb1b5c7880b952,16,47),(0xa8b8ab30d49ebc39382de,17,43),(0x285e955d632623052f3e59e,17,51),(0x2ade74fc88b3a55f85eb4d8,20,35),(0x121ebc2acd91cb2752f0896,20,50),(0x5c2b1bcd0d4ba6892a49606,21,50),(0x1dc3138ab6e0e7a61389c4e,21,54),(0x1740df7a1ef66070ab2b820,22,22),(0x902dcbd07e68bda3b77f2e,22,43),(0x1188345894e4d987dc1bb7e,23,50),(0x4c8abfe40ee1a9059748e70,23,56),(0xc62ddd69d34246f8eb711ac,24,35),(0x126a9fc38c1516784b28860,24,47),(0x6d61c50c6886267ab27b42,24,50),(0x1b56f6685e5c111a73bad9a,24,56),(0x22f32bf360e769578e42636,25,51),(0x423de94dc0eb8be8a2d9a38,26,53),(0x54ddf397da0839ea9aefa6,27,50),(0x4309410e727469adacd76c,29,43),(0x2d0163e67a2a4fbe149ac1a,29,47),(0x99dd1f858db8dd0c4c510c,29,50),(0x4e0140b471bf8fd0099325e,29,56),(0xc773dd03948c9cce18a47c,30,31),(0x203714f478fb1e6b7235d88,31,31),(0x81228f67ab144853d152e6e,31,54),(0x99f412c25fd21fbde97c9dc,32,45),(0x4f3d37858b7b7cf7cab678,33,35),(0x312bd30f9a4a68d769e754a,33,47),(0x1c2058e7a024116d329b7f2,33,48),(0x39a5513c24308ee39040682,33,50),(0x3d987d05f031ef750f9eba8,33,53),(0x8b8e5fa6093f5183dda33c,35,54),(0x22e54f6fbf9a688d66af8c,36,40),(0xc078d2ff09f1dfd828658,36,41),(0x47d8b35795dcc5bb950e9,38,43),(0xc351c87ba26ec41c36e3ae,38,47),(0x90230e9e3cdbcebbc6324,38,55),(0x114f2b51b6add94b9fba58,38,56),(0xf3375c244ff9921c7803e,40,43),(0x337167a7f02a72674f246b,40,56),(0x4b15e3c18a5d126a846029,42,50),(0x10210a0b16889389aa5cc1d,43,45),(0xb61e55c35185aad400c839,43,49),(0x1c5c3e4117b8239f54f32f3,43,51),(0xd50f1c176da6e8aed135e9,43,54),(0x7081e077cd20545838e7af,45,47),(0x15e418dabb77ec78234d53f7,45,56),(0x1cd0c60cdbc0fb6780e4f85,46,46),(0x72ea7da566c07192a635b86,47,47),(0xf430fd6a613ff26f6cfe531,47,54),(0x69b2b573481dd5122576aea,50,50),(0x7fee8672877c759b5cd92eb,53,54),(0xb0c06890505f14b1af1faec,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3720 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3720

namespace W113Vega13.C08.N3721
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3721
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3721.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1fb9cd78cfb926def2,0x1201110000,[.raw 2 0x3f7d5ff 25 0x132020a3805350a340f3305310a24061f021802100a030f15]⟩,⟨2,0x7ac48d59a8265dc6,0x1101001020011,[.raw 2 0x177dff5 11 0x13302012b192701261907]⟩,⟨2,0x19096a8a71d9bf5e02,0x1101001010021,[.raw 2 0x177ddfd 6 0x13302012702]⟩,⟨2,0x3f1ba7fafcf89e8de,0x1101001010012,[.raw 2 0x177ddf7 25 0x133020a380f350a320f310a30012b0f27061f021c14031e15]⟩,⟨2,0x219241035d4fef854,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13601330131060130020304]⟩,⟨2,0x808c761f24694f9e,0x200100110100,[.raw 2 0x3fdf5df 12 0x13602013301310130020308]⟩,⟨2,0x14cf5941413e889cf0,0x200100111100,[.raw 2 0x3fdf55f 12 0x13602030401330131013006]⟩,⟨2,0xa1138caa651e51918,0x1101201010001,[.raw 2 0x177ddfd 10 0x1330131012d06012702]⟩,⟨2,0x2202840ad9567eb20,0x110101010012,[.raw 2 0x35dddf7 10 0x12e0224040135020304]⟩,⟨2,0x7fdcb13cd2fd7be6a,0x110101011012,[.raw 2 0x35ddd77 10 0x12e0224020306013502]⟩,⟨2,0xe85dfea5232b68bda,0x1110210001111,[.raw 2 0x15f7f55 25 0xa3805350a340f3305310a24061f021802100a030f15013202]⟩,⟨2,0x6a48114fc9a8f818,0x1101210000,[.raw 2 0x3f5ddff 35 0x1320201c83801e133132b09280784230a2001b41f5a1a64160a1202a210640e079d19]⟩,⟨2,0x234dd7d94939a879c,0x11011020011,[.raw 2 0x3d75ff5 14 0x134020604013601330131020308]⟩,⟨2,0x6d4464fd2d56129fc,0x1011011020011,[.raw 2 0x1d75ff5 14 0x134013301310206080136020304]⟩,⟨2,0x18e44ca5edd8564e,0x11010020111,[.raw 2 0x3d77fd5 8 0x134020204012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3721.length) := [(0x7e5e315741f6c26422,2,50),(0x2b99e09ba126b93df0,3,15),(0x43dd4f234e59c7032c,3,20),(0xea2ba7c20fe8bb0d0,3,22),(0x1021cd25f67990079ac,3,25),(0x8bf9da9afc98de4f3c,3,32),(0x147c345b51d2f34d84,3,38),(0x54ec0eca297730baf0,3,47),(0x42c98be4670ad9a6f0,6,14),(0x423d742673f3c037f4,6,20),(0x149021dfbf1d462ecc,6,24),(0x2d1c04eb6b184eed34,6,31),(0x790db1dc26bd27c43e,6,45),(0xe901e31f24422b8f00,6,52),(0x2cb1e3f5d1d5db124e,6,54),(0x25234a6d44b27896e0,12,24),(0x838466b2b48d15898,13,31),(0xdf133fb5ce2a8a08,13,43),(0x1c5393d9d3bca20cc,14,14),(0x13e634116a2c9df640,14,25),(0x2ddf6c7e750f5aad1c,14,36),(0xbf41487a1cfb671a,14,43),(0x13df24c94117aa11c4,14,51),(0x2342f8186624f1c966,14,55),(0x85f4cf0df5ce06ccc,16,25),(0x10052432d948287bdf8,16,36),(0x55ea01d0ab4d8226e,16,43),(0x2a858aa065ab09b28,18,43),(0x358b4ab9cdafd06ed8,20,35),(0x1ad88aa65040aa0ca8,20,49),(0x4d2c82d22410c988,21,24),(0x5cc845365e2077c44,21,52),(0xc9c980eeae426e48,22,25),(0x287e4a4f49b42a01dc,22,35),(0x13d0e53460e467f9e,23,43),(0x19ee50ed9ff9953e38,23,51),(0xd7cb448204f5393dc,24,36),(0x14557cb9ffe922f5e,24,43),(0x100d3af23b23530c66,24,48),(0x2235feb2818f003826,24,50),(0x1578f637c001a0c404,24,51),(0xdb1b18d319de38cd6,24,53),(0x241b6c5aeea6124a44,24,55),(0x4072a111fa492c1588,25,52),(0x81efe94c7726e3a22,25,53),(0x252796e1fdeb76ee1e,25,56),(0xed06c3a7248407870,26,51),(0x1f1eb41a7765212bfc,30,31),(0x31253a026bd2c9b48,31,43),(0x386cf9272184bbdb2,31,47),(0x243d2c4fa91bf7d04,31,51),(0x346abcf7e8c50f972,31,55),(0x4738b696986da01e82,32,45),(0x2efcacede64dc847a0,32,48),(0x1c0b43cd5ca3fd57cc,32,50),(0x9661aaa4710d12366,32,53),(0x18bd016a4bebf64a8c,32,56),(0xe81b81794d9eb706,33,43),(0x766e8116b8152a9e6,33,48),(0x1e5440fe681d767ea24,35,54),(0x19d86d2e570080e285,39,47),(0x87f897d905990a1212,39,48),(0x646038aacd9aa53c90,39,53),(0xc78bf4ea7502c78e54,39,56),(0x436c002718176420,40,43),(0x406c2b0e9fe71a2f3,42,51),(0x3ef575bc2fa41ca0,43,43),(0xf454caae3f82b52,43,47),(0x92c68d52440054eac,43,51),(0x6bee210d2d2d8d099,43,55),(0x1c931d7f9d5a571c7a,47,52),(0x2892892d8bda8b1ef6,47,54),(0x76d71704246de0ead4,48,52),(0x2e65c155c7e6eb6c76,49,52),(0xba85650399365ab932,50,50),(0x358bc8f676e4a00e84,50,52),(0xdc55419dc21891799,50,54)]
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
theorem conclusion : AffineWireTree.Solves t3721 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3721

namespace W113Vega13.C08.N3723
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3723
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3723.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x48ea8,0x2101001010011,[.raw 2 0x377ddf5 6 0x13302013102]⟩,⟨2,0x1dc07,0x1101001010021,[.raw 2 0x177ddfd 6 0x13302012702]⟩,⟨2,80581,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x37310,0x200100111100,[.raw 2 0x3fdf55f 10 0x1350201330131013006]⟩,⟨2,0x271fd,0x1101201010001,[.raw 2 0x177ddfd 10 0x1330131012d06012702]⟩,⟨2,16131,0x211011000011,[.raw 2 0x3d75ff5 10 0x1300201350133013106]⟩,⟨2,55499,0x1101210000,[.raw 2 0x3f5ddff 34 0x13202323519346433192f092b042802ac230a203c1f0a1a5016018210320e02f71b]⟩,⟨2,14368,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1330131013006013502]⟩,⟨2,26577,0x11010210011,[.raw 2 0x3d77df5 37 0x1e13202c530642e1a2b02c527012603902303c2220a1a1e1801821401820d058a19013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3723.length) := [(1503,0,0),(3211,0,1),(2349,0,2),(2365,0,3),(3441,0,4),(3485,0,5),(3678,0,6),(3320,0,7),(3232,0,8),(3277,0,9),(3201,0,10),(3671,0,11),(2665,0,12),(1757,1,1),(3048,1,2),(3328,1,3),(3478,1,4),(2920,1,5),(2359,1,6),(2881,1,7),(3509,1,8),(2350,1,9),(3142,1,10),(3374,1,11),(4090,1,12),(76881,1,43),(0x6c7f8a,1,48),(0x1949ee,1,49),(0x249e48,1,50),(0x4cb9a2,1,52),(1629,2,2),(3566,2,3),(2564,2,4),(3263,2,5),(3513,2,6),(3511,2,7),(3118,2,8),(3145,2,9),(3376,2,10),(3751,2,11),(2915,2,12),(0x25ead0,2,36),(1805,3,3),(2328,3,4),(3359,3,5),(3280,3,6),(3322,3,7),(3321,3,8),(3324,3,9),(3343,3,10),(3287,3,11),(3306,3,12),(0x1e882,3,13),(0x2d461,3,16),(0x552b1,3,20),(0x71d40,3,21),(0x128deb,3,24),(0x267b6,3,25),(0x9dead,3,32),(0x97556,3,33),(0x7a4f5,3,36),(0x17b863,3,39),(0x1936fb,3,49),(0x80b1e9,3,51),(1707,4,4),(3191,4,5),(3182,4,6),(3234,4,7),(3442,4,8),(3118,4,9),(3165,4,10),(3398,4,11),(3492,4,12),(1181,5,5),(2954,5,6),(3465,5,7),(3316,5,8),(2616,5,9),(3335,5,10),(3452,5,11),(4074,5,12),(1928,6,6),(3318,6,7),(2482,6,8),(0x68b9ee,6,9),(3067,6,10),(2637,6,11),(2190,6,12),(0xbc56c,6,22),(90761,6,24),(0x6345a,6,34),(0x11a37e,6,35),(3303,6,38),(0x460668,6,45),(0x57f8fc,6,48),(0x128c33,6,50),(0x413943,6,53),(1393,7,7),(2842,7,8),(3882,7,9),(3077,7,10),(2054,7,11),(2668,7,12),(25033,7,33),(1557,8,8),(2694,8,9),(2903,8,10),(3318,8,11),(3116,8,12),(1446,9,9),(3007,9,10),(4102,9,11),(1998,9,12),(1351,10,10),(3372,10,11),(2139,10,12),(69820,10,24),(353,11,11),(4390,11,12),(0x1f047,11,43),(645,12,12),(0x65dc0,12,24),(0x125778,12,50),(0x313aef,12,51),(23829,13,43),(0x36d27,13,52),(42139,14,50),(0xe442a,14,51),(21109,15,43),(31099,17,43),(16672,18,43),(5619,19,43),(0x43113,22,24),(0x34469,22,39),(4634,22,43),(0xb0936,24,36),(0x8e18d,24,48),(0xafdce,24,50),(92511,24,51),(0x27899,24,52),(33646,25,33),(9023,26,43),(7986,27,43),(19396,28,43),(0x5f5b6,29,39),(5290,29,43),(64133,30,52),(9523,31,32),(0x288bc,32,36),(0x4c59c,32,50),(0x339e4,32,52),(0x4e47b,33,35),(0x2660d,33,47),(0xc9b40,33,48),(0x1d2b0,33,52),(6792,33,53),(0x577ae,35,50),(0x11314f,39,52),(3972,40,51),(189,41,43),(0xf9445,45,51),(0x20abe,49,51),(0x17049d,50,51),(0xd8ab0,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(729,![11,22,37,0,-13,18,-17,-27,-5,-40,-27,28,5]),(2161,![14,-2,16,0,-6,-15,-3,-5,15,10,8,-35,40]),(525,![12,-36,8,0,-10,-16,40,23,-23,30,9,-7,-17]),(49819,![1,0,2,0,-1,1,0,-1,-1,3,0,-4,0]),(1064,![13,4,20,0,-11,13,0,-11,-15,35,-4,-40,4]),(656,![5,2,6,0,-10,-10,0,16,-3,-22,-17,40,-26]),(313,![17,-32,-3,0,-4,-40,24,32,-12,6,22,12,38]),(95206,![1,2,1,0,-1,-1,-4,2,1,-2,2,-1,1])]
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
theorem conclusion : AffineWireTree.Solves t3723 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3723

namespace W113Vega13.C08.N3724
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3724
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3724.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x2961b,0x2101001010011,[.raw 2 0x377ddf5 6 0x13302013102]⟩,⟨2,0x87b6e,0x1101001010021,[.raw 2 0x177ddfd 6 0x13302012702]⟩,⟨2,0x21193,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,63880,0x1101201010001,[.raw 2 0x177ddfd 10 0x1330131012d06012702]⟩,⟨2,39844,0x1101210000,[.raw 2 0x3f5ddff 34 0x13202373464330b2b042802ca2312203e1f121a54160196102c0e6e0b140303ae1b]⟩,⟨2,35320,0x1110010201111,[.raw 2 0x15f7f55 34 0x373464330b2b042802ca2312203e1f121a54160196102c0e6e0b140303ae1b013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3724.length) := [(15662,0,0),(33450,0,1),(33404,0,2),(32419,0,3),(31296,0,4),(32435,0,5),(32578,0,6),(32424,0,7),(32432,0,8),(32493,0,9),(32463,0,10),(32559,0,11),(32495,0,12),(15985,1,1),(31942,1,2),(32199,1,3),(33418,1,4),(32209,1,5),(32192,1,6),(32233,1,7),(32197,1,8),(32216,1,9),(32209,1,10),(32197,1,11),(32222,1,12),(15976,2,2),(32228,2,3),(33411,2,4),(32236,2,5),(32185,2,6),(32238,2,7),(32220,2,8),(32219,2,9),(32217,2,10),(32175,2,11),(32215,2,12),(0xcffa6,2,24),(47349,2,38),(0x164a54,2,45),(67979,2,47),(0x70928,2,51),(0xdd92b,2,52),(63090,2,53),(0x1e0dd,3,3),(32444,3,4),(32513,3,5),(32469,3,6),(32508,3,7),(32502,3,8),(32489,3,9),(32497,3,10),(32459,3,11),(32485,3,12),(64407,3,14),(0xcfa6a,3,17),(0xf942d,3,24),(24407,3,26),(0x3ee36,3,31),(0x75fc2,3,32),(15479,3,38),(0x2fa4f,3,46),(0x8d285,3,48),(0x1376da,3,50),(0x3b2790,3,51),(15653,4,4),(32442,4,5),(32567,4,6),(32420,4,7),(32457,4,8),(32489,4,9),(32467,4,10),(32549,4,11),(32469,4,12),(16259,5,5),(32467,5,6),(32504,5,7),(32503,5,8),(32464,5,9),(32488,5,10),(32462,5,11),(32473,5,12),(16215,6,6),(32458,6,7),(32451,6,8),(32443,6,9),(32469,6,10),(32466,6,11),(32449,6,12),(0x8d3033,6,45),(0x3d7a7c,6,46),(0x37596,6,48),(16270,7,7),(32491,7,8),(32510,7,9),(32495,7,10),(32452,7,11),(32509,7,12),(16250,8,8),(32506,8,9),(32489,8,10),(32463,8,11),(32490,8,12),(16257,9,9),(32474,9,10),(32435,9,11),(32489,9,12),(0x1ceded,9,51),(0x3a1c54,9,53),(16243,10,10),(32467,10,11),(32478,10,12),(16234,11,11),(32445,11,12),(58761,11,32),(0x4e71e,11,43),(0x57ab3,11,52),(16247,12,12),(53588,13,43),(70776,14,24),(0x18f3c,14,32),(0x7596a,14,39),(8831,14,43),(66932,14,50),(0x121751,14,51),(13520,15,43),(36889,16,33),(0x7500a,16,52),(56789,17,43),(0x4ec89,22,24),(16712,22,32),(0x1a8540,22,39),(65136,22,43),(0x4d750,22,51),(0x128dbd,22,53),(4342,24,24),(0x2bdd9,24,32),(26473,24,35),(709,24,43),(0xc2270,24,50),(0x5f221,24,51),(0x249f9,24,52),(0xccc3f,24,53),(47293,26,32),(0x557e5,26,52),(0x6aabb,30,35),(0xaa082,30,48),(95678,31,31),(0xb10fd,31,35),(0x8aec6,32,35),(0x83827,32,48),(73889,32,51),(18028,34,43),(87684,34,52),(0x5983e,35,35),(0xae37c,35,48),(0x2b47bb,35,51),(0xdfa64,35,52),(0x2e1f9f,39,45),(0x34107,39,46),(0x28989c,39,48),(0x3c6566,39,52),(1113,40,43),(933,43,43),(97780,43,45),(8990,43,46),(25602,43,51),(0x14124f,45,51),(0xdc469,46,52),(37087,46,53),(0x16e933,48,51),(0x3c715,50,50),(0xf4662,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2062d,![1,1,0,0,-1,0,-1,-4,1,1,2,-3,2]),(87786,![1,3,-2,0,-1,-2,-4,2,3,-4,-1,1,3]),(42663,![0,1,0,0,-1,4,0,-2,-1,-2,-2,1,0])]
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
theorem conclusion : AffineWireTree.Solves t3724 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3724

namespace W113Vega13.C08.N3733
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3733
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3733.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x478800adcf136b7a00,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0xa4a6f96d52b79fe950,0x1001210111000,[.raw 2 0x1f7757f 10 0x1380135013306013602]⟩,⟨2,0x93f3cbf74163664690,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x8192f39760c6b1aaf0,0x1101021010011,[.raw 2 0x177ddf5 8 0x135020b04013302]⟩,⟨2,0x19a12a0e42d1486230,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013302]⟩,⟨2,0x235c5613487668260c4,0x1101210000,[.raw 2 0x3f5ddff 23 0x13202053b012b2823061f061604120e10020f060e2813]⟩,⟨2,0x1c46d74f36062b6318c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x6edd8befb570d9308,0x110101021100,[.raw 2 0x35ddf5f 8 0x137020135022204]⟩,⟨2,0x461b778cd1f4dc704,0x20110101100,[.raw 2 0x3fd775f 8 0x13302012e020c04]⟩,⟨2,0x17109880732f952f80,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x135020133020b04]⟩,⟨2,0x8ec115a03e3efc328,0x1001011020011,[.raw 2 0x1f75ff5 8 0x135020137022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3733.length) := [(0xe277801dfd7bb9d4f0,1,14),(0xbe287931d50176b228,1,22),(0x5b59aaef0e9aa792a0,1,31),(0x9ac1731995f4f6131a4,1,45),(0x48ae56e6b3ac485e218,1,54),(0x1a1b7c96f88f4f320684,3,50),(0x32940c8d39fdcb0e41c,6,50),(0xf9107e6edfd9330b5c,6,58),(0x975af54878cd52b2cf0,11,11),(0x334aa8c4e2bfb54c8e0,11,14),(0x14d9d20d24b3eb5cfa8,11,31),(0x5eaeb41fa3b50e43c4,11,43),(0x31acdc492315628278c,11,47),(0x86d25c0eced6e2ff40,12,24),(0x271e68947748968ca8,13,14),(0x17dbd10203ce9e8fd90,14,24),(0x615d7cb9bc2a8fa238,14,35),(0x332bcc4872ff77cc468,14,46),(0x5a0e2ecf2e42494bf8,14,48),(0x76defbed6a21d59009c,14,50),(0x11dd853f117955262a8,14,53),(0x335d0650bfcaa5d7804,14,55),(0x91ddadd4d2099737cc,14,56),(0x1ec7180a8108eb1748,16,31),(0x1c469d84d8d31784718,16,36),(0x130aaa1a7f471e3f68,16,45),(0x4a56e7943566d854a10,16,47),(0x559830f7ddb9f6405c,16,54),(0x1a73c70db777b039b6,17,43),(0xf2add8e7744f98984,17,55),(0x1296fef27ec1952112c,17,59),(0x860e2d9abe5a7ed428,22,53),(0x3ce9dbf81c1b807410,22,59),(0x17ac1db79da2998d3ac,23,53),(0x603329efdade5f7cd38,24,35),(0x1b3be6c650c9043420c,24,53),(0x2cc884f823422e75138,24,59),(0x21a94100bfc42377660,26,35),(0x64f0aacfd4eb8a9e9b0,27,35),(0x1a5aeed782b5cf6a48,27,43),(0xc831c9e1b1450316e,28,43),(0x4d33ec9ca960bf2bd8,29,35),(0x8a3c1d4d53e7a2a3e8,29,59),(0x2d4b2e52a89a44f9db4,30,45),(0x41d8cdd0d4fc7f726,31,43),(0x21b49703b3b5b8bfd0,31,57),(0x1de9c3ec7623ffe582,32,43),(0x1349af161c0e0112988,33,59),(0x133b6b71c41ac70c26d8,35,46),(0xe900643c9c80cb6df4c,35,56),(0xb7341e104994cbba04,35,57),(0x2a773255632411488,38,43),(0x44ffd709985c15ac9,42,43),(0x4f30541a115713420,43,43),(0x28676c60786a9cad71,43,45),(0x84b5bddf4d73cc9866,43,56),(0x263885fdcc2435c17c,43,58),(0x4421de194197fdc26ee,45,47),(0x90a7d5db695a5f3e3e8,45,53),(0x64caf0a68c0d5bc5d1c,45,55),(0x5443798941464ddf88,45,57),(0x2e584fa51719de07be,46,51),(0x23437f1a21fa310d438,47,47),(0x5443798941464ddf88,47,48),(0xde73eeba358ffe5f68,47,55),(0x120f6b40a916f1a51c1a,50,50),(0x30c169270d0d6e020c0,50,53),(0xaf13f40ea78379a361e,50,55),(0x285273a8a28c2a29834,50,59),(0x1293cfa92adf35f58c6,51,53),(0x50ab5191d79bc5b62fc,51,55),(0x8fe29394c40c64870f8,52,59),(0x41b70e518753c384d54,53,58),(0x2ca08f5cab96a5bc854,54,54),(0x32da51db6f759a817e,54,55),(0x1fa9805d40be44966f6,55,55),(0x259ca06263d422e311a,55,59),(0x4ae6ad3b1f24f00c6a4,57,59),(0x46bf03d72c7760f39a0,58,59),(0x11cd41ed926598e3596,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3733 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3733

namespace W113Vega13.C08.N3735
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3735
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3735.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,9425,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013302]⟩,⟨2,91789,0x1101021010011,[.raw 2 0x177ddf5 8 0x135020b04013302]⟩,⟨2,20,0x1101201010011,[.raw 2 0x177ddf5 10 0x1380136013506013302]⟩,⟨2,32253,0x1101001210001,[.raw 2 0x177ddfd 29 0x1af3c01c83801c832192f092b042a04d8230a1201820e03a913012702]⟩,⟨2,12975,0x1101021011011,[.raw 2 0x177dd75 10 0x135020b020306013b02]⟩,⟨2,0x37e77,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x5f838,0x1101210000,[.raw 2 0x3f5ddff 31 0x13202143c143a032b018c230220141f0a1a14160c123a10140e020d019119]⟩,⟨2,96650,0x110101021100,[.raw 2 0x35ddf5f 8 0x137020135022204]⟩,⟨2,0x1878a,0x1001210111000,[.raw 2 0x1f7757f 10 0x1380135013306013602]⟩,⟨2,25990,0x20110101100,[.raw 2 0x3fd775f 8 0x13302012e020c04]⟩,⟨2,10457,0x1101200111000,[.raw 2 0x177f57f 10 0x1380201360135013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3735.length) := [(3259,0,0),(6625,0,1),(6667,0,2),(6748,0,3),(6646,0,4),(6822,0,5),(6598,0,6),(6447,0,7),(6853,0,8),(6509,0,9),(6797,0,10),(6635,0,11),(6698,0,12),(3361,1,1),(6576,1,2),(6755,1,3),(6492,1,4),(6657,1,5),(6610,1,6),(6762,1,7),(6676,1,8),(6677,1,9),(6809,1,10),(6606,1,11),(6878,1,12),(0x202c5,1,26),(0x5873b,1,31),(0x122c42,1,34),(0x46d3cd,1,35),(0x27007d,1,45),(0x192004,1,51),(0x18b0e4,1,54),(0x290fdd,1,60),(3005,2,2),(7261,2,3),(6603,2,4),(6234,2,5),(6687,2,6),(7596,2,7),(6335,2,8),(7330,2,9),(6298,2,10),(6259,2,11),(7843,2,12),(3735,3,3),(7183,3,4),(6297,3,5),(6192,3,6),(7213,3,7),(6066,3,8),(7427,3,9),(5863,3,10),(6997,3,11),(0x36f014,3,12),(0x37cc7,3,14),(53531,3,43),(0x167100,3,46),(0x215481,3,53),(0x22a20b,3,56),(0x303b0,3,57),(0x53fe0,3,58),(3526,4,4),(6437,4,5),(6554,4,6),(7121,4,7),(6428,4,8),(7201,4,9),(6015,4,10),(6590,4,11),(7146,4,12),(3358,5,5),(6832,5,6),(6562,5,7),(6852,5,8),(6321,5,9),(7081,5,10),(6427,5,11),(6731,5,12),(3541,6,6),(6335,6,7),(6875,6,8),(6455,6,9),(6839,6,10),(6599,6,11),(6076,6,12),(2744,7,7),(6235,7,8),(7030,7,9),(7638,7,10),(6455,7,11),(6609,7,12),(3486,8,8),(6016,8,9),(7258,8,10),(6496,8,11),(6364,8,12),(3840,9,9),(5928,9,10),(6904,9,11),(6851,9,12),(2896,10,10),(7419,10,11),(6041,10,12),(0x194990,11,11),(7510,11,12),(0x21775,11,14),(0x6cbbf,11,16),(0x28c8a,11,43),(31611,11,48),(2978,12,12),(0x33fe6,13,57),(72335,14,35),(31387,14,43),(0x2d2a8,14,56),(12840,14,57),(59914,16,45),(7273,16,56),(0x66fb4,16,60),(788,17,43),(41,18,43),(28298,22,43),(0xe864c,24,35),(1457,24,43),(0x1cf4b,24,60),(0x7f9a9,29,35),(0x198d5,35,43),(0xebf93,35,45),(0x1b074e,35,48),(0x50ffb,35,53),(0x7df4e,35,55),(0x415a9e,35,56),(0xd96aa,35,59),(0xd6249,36,60),(96033,43,45),(45933,43,51),(14913,43,56),(2223,43,58),(62059,43,60),(0x13f822,45,47),(0xdb5c5,45,53),(0xf360b,45,55),(0x27d77,45,60),(0xaa361,46,57),(0x7d0e2,48,48),(51562,48,57),(0x47a37,50,50),(0x148de7,50,53),(0xc782e,50,54),(0x1c9dd,50,55),(0xafdbe,50,58),(0x7db83,50,60),(0x106a2d,53,53),(0x1935ba,53,56),(0x636f1,53,57),(0xff1d2,53,58),(0x526ad,54,55),(0x39748,55,56),(0x10ad5e,55,58),(0xc7a95,55,60),(0x225a9,56,57),(0x3cb27,56,60),(0x1d082,57,57),(42434,58,58),(0xfc3d8,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(237,![4,3,7,-11,-3,7,-2,28,7,-8,-40,29,-23]),(378,![4,0,-24,-40,-24,17,17,-13,27,-39,23,-4,-20]),(4034,![12,10,1,10,-6,5,-40,5,5,-24,10,11,17]),(31956,![0,0,4,0,1,1,-1,-4,0,0,1,1,-3]),(584,![3,-5,-40,0,-15,-7,10,36,4,4,-12,-14,33])]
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
theorem conclusion : AffineWireTree.Solves t3735 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3735

namespace W113Vega13.C08.N3737
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3737
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3737.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2eb5e13df00c4287531a5a,0x1102110000,[.raw 2 0x3f5f5ff 8 0x13202013d020c04]⟩,⟨2,0x295142725bc76fc2d45a6,0x1101210000,[.raw 2 0x3f5ddff 28 0x13202373d052b6e230220041e021a1a161a1248101a0e020d01b417]⟩,⟨2,0x530dbb5b7131942a7db76,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x869878edb7dea8463e1ba,0x120101010001,[.raw 2 0x37dddfd 12 0x13a022404013c020c020306]⟩,⟨2,0x17f1c9373bc2dfc3658be,0x1101001211001,[.raw 2 0x177dd7d 14 0x12d0223020c020308013b020104]⟩,⟨2,0x503d84d6890f758931756,0x1101021010011,[.raw 2 0x177ddf5 8 0x135020b04013302]⟩,⟨2,0xa22652930487607d9caa,0x1001120110000,[.raw 2 0x1f5f5ff 10 0x13b0138013506013d02]⟩,⟨2,0x529836d2863ec0183c5e6,0x1001210111000,[.raw 2 0x1f7757f 10 0x1380135013306013602]⟩,⟨2,0x1496fea9dcee8f0c7e4ff4,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x342a039136daac6866508,0x110101021100,[.raw 2 0x35ddf5f 8 0x137020135022204]⟩,⟨2,0x2e30da6896387501b5248,0x20110101100,[.raw 2 0x3fd775f 8 0x13302012e020c04]⟩,⟨2,0x312600989cde1d0f348ae,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x4e51b80a54b6b3003e8c,0x1101200111000,[.raw 2 0x177f57f 10 0x1380201360135013306]⟩,⟨2,0x9dcd76fe6a7b89455a24a,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13502013d013b013806]⟩,⟨2,0x7e1577145b8dbfffa93e,0x1001011020011,[.raw 2 0x1f75ff5 29 0x13502053d193c2d3819370f360f33022b0a230c2002160a10020e4619]⟩,⟨2,0x1ee3f82d0f04b86e08a4,0x110012001111,[.raw 2 0x35f7f55 8 0x13d020132020c04]⟩,⟨2,0x8043f279777e3384617fa,0x1110010201111,[.raw 2 0x15f7f55 28 0x373d052b6e230220041e021a1a161a1248101a0e020d01b417013202]⟩,⟨2,0x13507b5c7b2dd6a7c772e,0x1110012001111,[.raw 2 0x15f7f55 8 0x13d020c04013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3737.length) := [(0x1635e258cddee1a98ea6c0,1,16),(0x7066530f3e8ea93f60c40,1,18),(0xfe0629a5b002aedf9d19c,1,19),(0x89e46a231203d9e7b796c,1,42),(0x16ef2b20e8fe2f681501a0,3,26),(0x1958eb19e569644ee1c1db8,3,53),(0xaa9be1fb808bb1d91a46d4,3,55),(0x3087c3b2239bb098e18c06,3,57),(0x126b53ba6fc2bc671a86ca8,3,58),(0x53415e9303b86417f277a,13,45),(0x3dff02f6db365d04d46080,14,53),(0x81ce309394a9213e33ac,14,55),(0x7d86ca5e3f7108231b4a,15,43),(0xe42587cb55a13d6c3f98c,16,45),(0x114ba2a8ac84550e81d788,16,47),(0x1aeaa7ea699c03199a26a8,16,54),(0x103ec7f6df753a14b1782,17,43),(0x13ad43f7fb46a0a9e44e12,17,53),(0x13d463982705087314c36,18,43),(0x7392a00063911b9654be4,18,60),(0x25aa129e79eb4f8b1b3dd2,20,47),(0x4e82b670a1c5d4b43fbf4,21,50),(0x15a0ef37254035e20643b6,22,56),(0x28f8258878058fda1d1e18,22,60),(0x2e970101a5d318655c8adc,24,35),(0x3dd718639c85ff4cd42c,24,43),(0x13cc3ad7a2e0401d965eba,24,47),(0x2276f23f2147a1913cbd54,25,50),(0xfa39ddc4a3df85c6d2cb6,25,56),(0x1ee60c89ecbfffa57fa534,26,53),(0xb92e7aa6da6433498e052,26,57),(0x4979aef64288748ff00a,27,43),(0x3339f892b3ff6cb0e5a6,28,43),(0x14d2b1544a76c9fa1e2504,29,35),(0xbf08bf13a2520667a23d0,29,47),(0x4c9ebbc08c549c05aaad4,31,47),(0x4e9a3bef6a4188c35e90,32,43),(0x536fd2265033f6861d5c2e,35,45),(0x990ece14f99fb4561f1e52,35,50),(0x1ba3ee5ab407fd029660036,35,56),(0xd96e9a113b6d9de66dd550,35,60),(0xadb1dfd23f319e19dffa86,36,47),(0xc90a8202964951f412,40,43),(0x4a8bb7245a41e736f668,41,43),(0x3dccb501d5618b1dd155,42,43),(0xb86fe520605a97b0549d,42,50),(0x2dfc925ce597760350cc,43,43),(0x169dec0bd7d566f12f8e4,43,44),(0x439731021a533ba52d945,43,45),(0x1369b351f90d7db154b273,44,57),(0x5019f70fd9c31f4a3eb7a6,45,46),(0x13569ecfdbca8e4dc6fd388,45,47),(0x2f3fcdd4ab83a33ebe70b8,45,55),(0x3331d8e25c2275181582f0,45,57),(0xbc4d711c0bee9c810f7aa3,45,60),(0x1016ea0fe790174fe527b7,45,61),(0x1a40b88e696a6aea310b71,46,57),(0x3fe3843de2399b75bd3212,46,61),(0x12b7ccf7a62f7ae02618e8,48,48),(0xb30074c1b3bace0b96e6,48,55),(0x8a3395943e17fc0eebf1ed,50,50),(0x4b498f5ffd49763ec86575,50,60),(0x3a3cc1420f47de7eb3ad93,53,53),(0x18146522805060734589ce,53,57),(0x6ba96dc04558ba60566aed,53,58),(0x2b4ec725fcb39ccdfcdde9,54,60),(0x5a061432cd3b36b0672145,55,57),(0x39a6b477ef73cfdf0db1ae,55,58),(0x126db7051db6657f45d847,57,57),(0x41cab1344d8c730209e15b,57,58),(0x1c8ae8bea0b54f0298e8b,57,61),(0x19f6a29be0f1558950cad0,58,58),(0x1d1c24f0e0be97c4fcdd1c,58,60),(0x1e2473646b32fb3a8f63a6,58,61)]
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
theorem conclusion : AffineWireTree.Solves t3737 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3737

namespace W113Vega13.C08.N3738
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3738
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3738.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x22e2d18f94b4078d2e6c80,0x1002100110000,[.raw 2 0x1fdf5ff 19 0x13d02053c053a052c041f021a040e14030f0f]⟩,⟨2,0x10ec97ed359937182df550,0x1002100111000,[.raw 2 0x1fdf57f 25 0x13d020304193c053a192c012b0a1f021e021b021a160e3c13]⟩,⟨2,0xd3ae5d2291bcc37ce738ea,0x1001200110000,[.raw 2 0x1f7f5ff 20 0x13d02022901260a214c1f0a1a0a160a1101a50f]⟩,⟨2,0x23c09a6fff403e2aaedf80,0x1001100210000,[.raw 2 0x1f5fdff 27 0x13d02032b01dc230a202c1f321e0a1a14161412140e0a0d01b915]⟩,⟨2,0x26e2567a5569ae0d5ca432,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13d0203020206013002]⟩,⟨2,0x6d92b172ac00c007e26ec,0x1101001210001,[.raw 2 0x177ddfd 36 0x3db3d323a3238048d2f03db2d172b032a108223141901d2121411039a0e0cd919012702]⟩,⟨2,0x16301c97246fc236e3fd06,0x1101001211001,[.raw 2 0x177dd7d 34 0x283d053a053805352d2f282d022b01c8231a120211260e02980301a019013b020104]⟩,⟨2,0x39699e21759d4f662ed044,0x120101010001,[.raw 2 0x37dddfd 12 0x13a022404013c020c020306]⟩,⟨2,0x1521b2e9f3fe229435080,0x1101021010011,[.raw 2 0x177ddf5 8 0x135020b04013302]⟩,⟨2,0x60901337bed9f1981e114,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x13d01360135022302030a0133020b04]⟩,⟨2,0x19c492376c3ec791c26b6c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x20c72a1f4608d0864e87a8,0x110101021100,[.raw 2 0x35ddf5f 22 0x1370201963d019630062b0129461a3c193c1002c50f]⟩,⟨2,0x13ab3cab547f7485dba906,0x112011000011,[.raw 2 0x35f5ff5 10 0x13002013d0203020206]⟩,⟨2,0x13f0c0bed8bc57f2f1aeb0,0x112011001011,[.raw 2 0x35f5f75 10 0x130020304013d020204]⟩,⟨2,0xba38222524bd9bd7aa9d0,0x20110100100,[.raw 2 0x3fd77df 10 0x13b02012e020c020306]⟩,⟨2,0x19db661f7811235a2a5d60,0x20110101100,[.raw 2 0x3fd775f 8 0x13302012e020c04]⟩,⟨2,0x1e51d85e791b6f9d8e8a76,0x1001010120011,[.raw 2 0x1f777f5 22 0x1963d019630062b0129461a3c193c1002c50f013702]⟩,⟨2,0x5d40c961e31993d1fcca8,0x10110200110,[.raw 2 0x3dd7fd7 34 0x13b020104283d053a053805352d2f282d022b01c8231a120211260e02980301a019]⟩,⟨2,0x131e24d34625de4ecb41a4,0x10110201110,[.raw 2 0x3dd7f57 36 0x1270203db3d323a3238048d2f03db2d172b032a108223141901d2121411039a0e0cd919]⟩,⟨2,0x4c550e0dc664b958bc1eda,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x135020133020b04]⟩,⟨2,0x19b866c59156dd8dbc81c,0x1001011020011,[.raw 2 0x1f75ff5 27 0x13502193c28381e370f360f33022b0a230c2004160a10140b4b17]⟩,⟨2,0x2028cbf15018c2692f135a,0x110011020111,[.raw 2 0x35f5fd5 31 0x373c053937373735192f072b261e0a10020f220e020d320b7819013d020304]⟩,⟨2,0x62a1c3ed8512ee15a298,0x1110210000111,[.raw 2 0x15f7fd5 32 0x3db3d152b012a0a2101be1f0a1d0a180a1701dc1001d20e048d150132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3738.length) := [(0x1ca3981f5fa86d151b07e0,1,21),(0x258510e605b968c18f040,1,40),(0x3ae096d047b3559b0f742c,3,38),(0x230f348bd21be82088e210,13,14),(0x2402fa3689b7999cb3550,13,43),(0x6ac0b8db9cfc67d0ac20c4,13,46),(0x6580bd2581c6de73e5f912,13,58),(0x947b5d2cf98f5b59d9cd8,14,43),(0x18091d0a1d422b8963c3f4,14,46),(0x4a755c49e3fc777969a5c8,14,58),(0x2475dcd348e5f6bddb42a,15,43),(0x1ea81d5654e2f56927c1f0,16,16),(0x230583e68fafbf0ba7f32c,16,31),(0x12a9b82e46dbd1cf2489fa,16,49),(0xa060e96ccc3464c92ee8a8,17,57),(0x9b35d657c7dd2141ea0edc,18,47),(0xb25052aa692151ac47512,19,43),(0x30c8eac3296994da395180,19,47),(0x85fa921d59f113bcc2671c,21,55),(0xbee119813088b40854938,21,56),(0x4ea08504ca556cb85ae6ba,21,57),(0x42635a985873965424ed26,21,61),(0x185ea4f970f2c85f17c320,22,53),(0x2b2d174bdc6a4b26074a4,22,60),(0x16955d8f94f45265b74416,22,61),(0x658736932afb3cbd3db8c4,23,60),(0x2f09ce92b2b229f2cc89c0,23,61),(0x26418f7d60e1714c5edb60,24,35),(0xdbe26ad3ec09b100a013c,24,43),(0x1107d7b3b3d0d4099a48076,24,61),(0x231951cf9074e3df36dac8,25,46),(0xee9ee8114e172fb6f41e74,25,53),(0x988819d0db4b0a06d2a04,26,26),(0x22b9fc5e69e4e2877be6b48,26,35),(0x2b46cc0a297215f33eb150,26,61),(0xceba3a3f53722ff2c334a4,27,35),(0x7ff3497e197eb49b429794,27,47),(0x375515b9ea072450513ab2,28,47),(0x6bf7db63231247294a9d2,28,53),(0x697db9fc084485c314eb36,29,50),(0x39edd6c30be7bef4ebc766,29,53),(0x1302df9b03215ad6a36c550,30,31),(0x2e47eb8607619329c0968c,31,43),(0x2ea85dabbe000e03d343ca,31,47),(0x1b89cac5b503d0a2fff530,31,59),(0xf1730f0750f5430baa2d36,31,60),(0x3b0c73333cd0424d5c85c,32,33),(0x6db899780864ad5631fc1a,32,55),(0xb5909a3697d99fe831888,33,43),(0x29e69b494d6e0c3c0616a4,33,46),(0x18e5eec8965aab0556070a,33,47),(0x89feddc06b6afea7599e96,33,50),(0xffaa1c30d4f14fed832de,33,61),(0x1101a00b91f0b187a31e60,35,38),(0x2d831b222494e87e4b29fa,35,40),(0xf6814776979779c8c09b6,35,41),(0xc74c363c5c1749080647,38,43),(0xf69ce2201f5a8abf1b297,38,61),(0xf12b2886b02403e4d5ec,40,43),(0x634ece797d57d149c3da4,41,47),(0x3494d1637984cd5a6618,42,43),(0x13f30792413489a92cf9ea,42,47),(0x364e24ab862845479f4b3,42,55),(0x31af69ef9ff2f9d192aceb,42,60),(0x128a54d9e136c0b2346a,43,43),(0x54a438dbe0659ad95b0d7,43,45),(0x65c744d9bf08b89178dfe,43,47),(0xbdeb3e77bad38317cade0,45,50),(0x10f42ef2516d6389ab96ded,50,50)]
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
theorem conclusion : AffineWireTree.Solves t3738 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3738

namespace W113Vega13.C08.N3739
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3739
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3739.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1d252905a387c5a79340,0x1101210000,[.raw 2 0x3f5ddff 29 0x132021438142f032b64230220141f021a141604122210140e020d6919]⟩,⟨2,0x127cc66378b23ff21840,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x39e2f1acaa6a6c43e40,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x152a1fa479799da2e980,0x1000120111100,[.raw 2 0x1fdf55f 11 0x193a012b01261907013002]⟩,⟨2,0x137540dcdd5ec2e8900,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0x755ca24aa6fcb0ac400,0x1101211000,[.raw 2 0x3f5dd7f 33 0x132020304492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨2,0x24dc7ad59fcdd9fae40,0x111021000011,[.raw 2 0x357dff5 11 0x13002193a012b01261907]⟩,⟨2,0x2465d04457085d17880,0x1110010201111,[.raw 2 0x15f7f55 29 0x1438142f032b64230220141f021a141604122210140e020d6919013202]⟩,⟨2,0x11a14102f02972e9c0,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x14e39f79f63b6333e40,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩,⟨2,0x20e701c00b5ddc1c700,0x1001010120011,[.raw 2 0x1f777f5 8 0x135022204013702]⟩,⟨2,0xe6d9286a5833abac0,0x10011200111,[.raw 2 0x3df5fd5 12 0x13601350133022308013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3739.length) := [(0x5d5118384edbdb59ec00,3,13),(0x28746b0a2089fa793680,3,24),(0x13d05d9475681dfca280,3,26),(0x4fd5fc5cc5c1acb9bb00,3,29),(0x950a4a27f2acdb4af880,6,50),(0xefedb86d8d0a2080f00,12,13),(0x107f354ba09a424eba00,12,24),(0x2d1669e4c53a1787980,12,53),(0x51208710a0225883440,13,47),(0x14ddef9e30986327edc0,14,46),(0x6f24d2a9f8a2991aa00,14,56),(0x1f7c2e9694d0279f15e,15,43),(0x1e083866c447d25dba80,16,16),(0x49cc032c966e0e47fe0,16,43),(0x13b981642e5c94853640,16,47),(0x21c7de50d0fcae8a1080,16,54),(0x9bce488ec95e8dabe40,16,56),(0x9eb6782950a19e81d80,16,58),(0x81bf9624f531ce69e00,17,46),(0x7d41d33855e82cc62c0,17,53),(0xebae67b380d58f255e,18,43),(0x2811b89a5b38bbf51f00,18,55),(0x287ff587c5216c10d740,18,58),(0x141fe54fcfa027602e0,19,43),(0x431960fa05f336621b00,20,35),(0xad71b27300d906d8c0,20,43),(0x3c3b95690d4bd10c940,20,57),(0x12203d6453a5b4dce5c0,20,58),(0x215bcbe30a70cb987480,22,35),(0x119b1d02c62e50ec3900,22,57),(0x90bf34ea18b0333e40,24,43),(0x2752e72c8091685c9880,24,47),(0x1e2ccb2efb6414373940,24,58),(0x1078062fecb8085effe,26,43),(0x3e314d8e87f7ee45ab00,27,35),(0x180a3e692698cdb6540,28,43),(0x2b60619ad2fe4ff6b00,29,35),(0x52eb216da7499e997e,29,43),(0xe651dc49c690fb43ec0,29,47),(0x7614b73bacb1f430900,29,57),(0x174a5018862f92d52d40,29,58),(0x2ff89a7d1c15bda580,31,45),(0x7336741777e7e1a4440,31,58),(0xf55585456be67d22ac0,33,45),(0x154f4e986f640ab8d980,33,55),(0x60e082ca14c670f3280,33,56),(0x4568dfc0dc9f9366cc0,33,58),(0x26033efe775bdf99c0,35,40),(0x3cd03929cb3e6d7aa440,35,45),(0x7acb155af574a473d240,35,48),(0x18209605150e7ce676c0,35,51),(0x18c661ab3fab6fda17900,35,56),(0x51bb00e51f21a7500980,36,47),(0xb90b378c0f9cbb4e0,41,43),(0xbf474217d195de450,42,43),(0x290bb7919382e96acd,43,43),(0xb5b31d308a1b2d4905,43,56),(0x2aa482f1585233de9600,45,54),(0x9100028e86ff3b080a0,45,57),(0xbf9698b6a685cf848e0,46,56),(0xa36be541812f65bcb00,47,47),(0x1043b1d85b0930b50a0,47,49),(0x1bf059c59058ef6979a0,47,50),(0x4d731ef74081203b0c0,47,55),(0x25b727d6d1c989259680,49,55),(0x46dbeae640451eef3200,50,50),(0x7b16eee79ef403807ec0,50,53),(0x1f5d1eee26dc9ff3b2a0,50,54),(0x7fd466284ab9a91f3e80,50,55),(0x27f635004744211a9a00,51,54),(0x13822a0583f6a1e24920,51,55),(0x6473cf5944f575e060e0,51,58),(0x4a1293352e2c8cbed00,53,53),(0x27189e83bcf113addb80,53,57),(0x142c40e419f08b40ce0,54,55),(0x2b85bfe7989f5c26dd00,54,58),(0x3b236c4f3fa6f61ecc0,55,55),(0xe5bf5c87d81e162a580,56,57),(0x475011ac4d5dd800680,56,58),(0x1582f85ef44852f30380,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3739 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3739

namespace W113Vega13.C08.N3741
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3741
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3741.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2a112,0x110101021100,[.raw 2 0x35ddf5f 8 0x137020135022204]⟩,⟨2,0x4b6c7,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13202013a020c020206]⟩,⟨2,17372,0x1101210000,[.raw 2 0x3f5ddff 27 0x13202323a042b012a32230620061a141606120e112e10100e7317]⟩,⟨2,0x38084,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,53107,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013302]⟩,⟨2,77005,0x1001210111000,[.raw 2 0x1f7757f 32 0x323a64397d384b35192f012b01290a1d0a195a180a1714140a0d02c51b013602]⟩,⟨2,593,0x110012001011,[.raw 2 0x35f7f75 10 0x13a020132020c020206]⟩,⟨2,33865,0x1101021010011,[.raw 2 0x177ddf5 8 0x135020b04013302]⟩,⟨2,34995,0x1110010201111,[.raw 2 0x15f7f55 27 0x323a042b012a32230620061a141606120e112e10100e7317013202]⟩,⟨2,71345,0x1101200111000,[.raw 2 0x177f57f 10 0x1380201360135013306]⟩,⟨2,969,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3741.length) := [(4355,0,0),(8608,0,1),(8132,0,2),(8129,0,3),(8307,0,4),(8182,0,5),(8559,0,6),(8199,0,7),(8624,0,8),(7907,0,9),(8849,0,10),(7886,0,11),(8633,0,12),(4085,1,1),(8340,1,2),(0xd6093,1,3),(8365,1,4),(8436,1,5),(8408,1,6),(8171,1,7),(8773,1,8),(7761,1,9),(8521,1,10),(7997,1,11),(0xbd4cd,1,12),(0x6d0eb,1,14),(0x2b13f,1,22),(0x3f89b3,1,35),(0x3d2389,1,45),(0xf1355,1,54),(0xedcfd,1,58),(4279,2,2),(8770,2,3),(8614,2,4),(8400,2,5),(8266,2,6),(8715,2,7),(7900,2,8),(9242,2,9),(7907,2,10),(9083,2,11),(8084,2,12),(4347,3,3),(8577,3,4),(8560,3,5),(8175,3,6),(8737,3,7),(7930,3,8),(9017,3,9),(7911,3,10),(9253,3,11),(7632,3,12),(0x128e0b,3,16),(4241,4,4),(8337,4,5),(8304,4,6),(8822,4,7),(7937,4,8),(8844,4,9),(8180,4,10),(9253,4,11),(7486,4,12),(4092,5,5),(8666,5,6),(8009,5,7),(8427,5,8),(8527,5,9),(8859,5,10),(8009,5,11),(8928,5,12),(4109,6,6),(8630,6,7),(8646,6,8),(8078,6,9),(8006,6,10),(8409,6,11),(8400,6,12),(3843,7,7),(7863,7,8),(8830,7,9),(9128,7,10),(8279,7,11),(8202,7,12),(4646,8,8),(7417,8,9),(9045,8,10),(6953,8,11),(9736,8,12),(4707,9,9),(7838,9,10),(10053,9,11),(6668,9,12),(49761,9,43),(0xaff5b,9,50),(3638,10,10),(8365,10,11),(8822,10,12),(4803,11,11),(7181,11,12),(49339,11,43),(4601,12,12),(0x4169f,12,45),(0x2801a,12,58),(20259,13,17),(19406,13,43),(41898,14,17),(0x1d55a,14,46),(0x559bf,14,53),(0x4448a,14,55),(0xa7e1c,14,58),(0x2f92f,16,45),(0x8b8da,16,47),(0xa339e,16,54),(0x3b994,16,58),(6138,17,43),(0xb1a0f,17,46),(0x358a5,17,55),(26092,18,43),(0x18d32,19,50),(0x266bb,20,58),(32991,22,50),(40043,24,35),(0x6719c,24,47),(0x71cd8,25,50),(0x261fc,28,50),(0x3b451,29,35),(9704,29,43),(32146,29,50),(0x42a4c,29,58),(18554,31,43),(5806,33,43),(0x1fa4e7,35,45),(0x228c17,35,53),(0x360fc9,35,56),(0x110bfc,35,57),(23518,42,50),(7699,43,44),(15479,43,45),(8220,43,55),(275,43,56),(30129,43,58),(29284,45,46),(0x99440,45,47),(0xe37c0,45,53),(0x14aa81,45,55),(0x70f78,46,54),(0x92b7f,47,54),(0x301f5,47,55),(0x10621f,47,57),(0x1d3a9,48,50),(0x57895,50,50),(46930,50,57),(0x530d0,50,58),(0x275f9,53,53),(0x141c33,53,56),(0x1220e3,53,58),(88928,54,54),(0x1f9f7,54,55),(89754,54,56),(0xbdea8,54,57),(0x100e79,55,58),(0xda0a6,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(519,![8,1,-6,-12,-11,20,-16,33,15,-14,-40,19,-9]),(60,![12,11,-18,-20,-18,5,4,-7,34,-39,10,-40,38]),(1135,![3,40,-17,-3,4,9,-6,4,-15,24,-7,-12,7]),(561,![18,11,-14,-15,-27,22,-17,29,40,-39,-30,-23,3]),(63991,![0,0,3,-1,1,-3,3,-3,4,-3,0,1,3]),(0x42611,![0,1,-2,1,1,-1,0,1,0,2,-2,0,4]),(1250,![3,10,-21,5,7,-11,4,10,-1,24,-21,-4,40])]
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
theorem conclusion : AffineWireTree.Solves t3741 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3741

namespace W113Vega13.C08.N3742
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3742
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3742.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2e966,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13a020304013002]⟩,⟨2,46205,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x53e40,0x1101210000,[.raw 2 0x3f5ddff 29 0x132021438142f032b64230220141f021a141604122210140e020d6919]⟩,⟨2,37867,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,77721,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002013a020304]⟩,⟨2,0x18ebe,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013302]⟩,⟨2,43126,0x1001210111000,[.raw 2 0x1f7757f 31 0x2d39323823350221021e021d021a02191818061702140210060d6e1b013602]⟩,⟨2,25114,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x2094b,0x110101021100,[.raw 2 0x35ddf5f 8 0x137020135022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3742.length) := [(8953,0,0),(16173,0,1),(16415,0,2),(16105,0,3),(18106,0,4),(16093,0,5),(16539,0,6),(16039,0,7),(16243,0,8),(16337,0,9),(16433,0,10),(15883,0,11),(16370,0,12),(8416,1,1),(16737,1,2),(16596,1,3),(16556,1,4),(16908,1,5),(17300,1,6),(16251,1,7),(16851,1,8),(16917,1,9),(16827,1,10),(0x2cf023,1,11),(16605,1,12),(0x12162e,1,14),(0x708e5,1,16),(0xa8978,1,17),(0x3ff79,1,31),(0x2421aa,1,35),(0xbd984,1,45),(0x2b8896,1,54),(0x29a436,1,56),(0x4147e9,1,57),(8934,2,2),(16803,2,3),(15973,2,4),(17258,2,5),(16238,2,6),(16642,2,7),(17242,2,8),(16404,2,9),(16088,2,10),(16610,2,11),(16977,2,12),(8300,3,3),(16071,3,4),(16811,3,5),(16844,3,6),(16809,3,7),(16781,3,8),(16688,3,9),(16963,3,10),(17175,3,11),(0x54f82,3,12),(0xeb28d,3,16),(0x3a94e8,3,35),(0x79791,3,53),(0x4d0670,3,55),(0xed8f5,3,56),(0x5563c0,3,58),(8990,4,4),(16107,4,5),(16253,4,6),(16409,4,7),(16263,4,8),(16171,4,9),(16215,4,10),(16721,4,11),(15996,4,12),(8539,5,5),(16862,5,6),(16524,5,7),(17048,5,8),(16788,5,9),(16590,5,10),(16234,5,11),(16835,5,12),(8252,6,6),(17070,6,7),(16812,6,8),(16714,6,9),(16282,6,10),(17260,6,11),(16379,6,12),(8356,7,7),(16466,7,8),(16982,7,9),(17386,7,10),(16596,7,11),(17025,7,12),(8510,8,8),(16712,8,9),(16504,8,10),(16178,8,11),(16799,8,12),(8361,9,9),(16742,9,10),(17310,9,11),(16511,9,12),(8381,10,10),(17814,10,11),(16695,10,12),(7940,11,11),(17591,11,12),(0x2ca46,11,54),(0x9c4f8,11,57),(8340,12,12),(0x2aca4,12,56),(8337,13,43),(4179,14,43),(0x751ee,14,46),(0x786fb,14,56),(4795,15,43),(0x37f92,16,16),(48023,16,43),(92147,16,47),(19544,18,43),(64375,18,47),(2848,20,47),(9011,22,43),(0xa8ea8,24,47),(93293,24,58),(14711,26,43),(665,27,43),(2842,28,43),(21442,29,43),(0x9e454,29,47),(0x41d36,30,57),(30206,31,43),(29688,31,47),(26426,31,56),(43112,31,57),(0xd9a07,35,45),(0x14c540,35,46),(0xa7b98,35,48),(0xa825a,35,53),(0x1184a3,35,54),(0x4d7192,35,56),(0x1ad161,35,57),(0x6470f,36,47),(0x597d6,36,58),(2181,40,47),(493,43,43),(54488,43,56),(0xbf9a8,45,47),(96561,45,53),(0xd87c2,45,57),(0x195bd,46,46),(0x165cb1,46,53),(0x89649,47,53),(76709,47,56),(0x25279,47,57),(0x1a513,50,50),(0x18f7b1,50,53),(0x220fd,50,54),(0x1271f8,50,55),(0x3fe0a,53,53),(0x3c069,53,56),(0x1f15b3,54,55),(0xbbcdf,54,56),(0x362dc,54,57),(0x90fab,55,56),(0x712a3,55,57),(0x6381d,57,57),(0x38c7e,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16015,![1,2,-1,0,-1,1,-2,2,1,-1,-2,4,-2]),(241,![12,18,-7,-4,-11,7,-21,16,7,-13,-22,40,-17]),(1653,![5,13,40,-7,-7,23,-5,-18,24,-11,-31,-28,-4]),(974,![7,-40,38,5,-4,-8,-27,8,-6,-13,7,18,28]),(3630,![6,19,-10,40,6,-3,-23,17,-4,12,-17,-18,27])]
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
theorem conclusion : AffineWireTree.Solves t3742 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3742

namespace W113Vega13.C08.N3743
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3743
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3743.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,15929,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x26f3d,0x1102110000,[.raw 2 0x3f5f5ff 29 0x132024b380537552f032b041f021a04161e103e0e020d02a20301a017]⟩,⟨2,0x2b643,0x1101210000,[.raw 2 0x3f5ddff 27 0x13202032b642302200c1f021a0c160c122a10140e020d28036917]⟩,⟨2,0x3f3e2,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,51564,0x1102111000,[.raw 2 0x3f5f57f 28 0x1320203045f38642f042b0221021f021902152810020f520e01cd15]⟩,⟨2,532,0x111001020011,[.raw 2 0x357dff5 26 0x12e0264385f2f042b022102195018021702112a10020f01cd15]⟩,⟨2,76743,0x1000120111100,[.raw 2 0x1fdf55f 26 0x64385f2f042b022102195018021702112a10020f01cd15013002]⟩,⟨2,21325,0x1101021010011,[.raw 2 0x177ddf5 8 0x135020b04013302]⟩,⟨2,14215,0x110012001111,[.raw 2 0x35f7f55 12 0x138020b0203060132020c04]⟩,⟨2,75995,0x1110012001111,[.raw 2 0x15f7f55 29 0x4b380537552f032b041f021a04161e103e0e020d02a20301a017013202]⟩,⟨2,66054,0x111021000011,[.raw 2 0x357dff5 26 0x1300264385f2f042b022102195018021702112a10020f01cd15]⟩,⟨2,57955,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013302]⟩,⟨2,18729,0x1110010201111,[.raw 2 0x15f7f55 27 0x32b642302200c1f021a0c160c122a10140e020d28036917013202]⟩,⟨2,4637,0x1001010120011,[.raw 2 0x1f777f5 8 0x135022204013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3743.length) := [(5052,0,0),(11142,0,1),(11549,0,2),(11272,0,3),(10055,0,4),(10727,0,5),(11191,0,6),(11044,0,7),(11285,0,8),(10982,0,9),(11209,0,10),(11272,0,11),(11221,0,12),(5330,1,1),(10957,1,2),(10495,1,3),(11006,1,4),(10036,1,5),(11424,1,6),(10905,1,7),(11498,1,8),(0x3f33aa,1,9),(11143,1,10),(11303,1,11),(0x3fa6a7,1,12),(0x324b0,1,13),(0xeec57,1,14),(71503,1,17),(0x529ce,1,19),(33627,1,24),(0x5c968,1,29),(0x1145fc,1,34),(0x5935f,1,37),(0x239696,1,45),(0x135a81,1,50),(5376,2,2),(10859,2,3),(10806,2,4),(10885,2,5),(10098,2,6),(11019,2,7),(11759,2,8),(9541,2,9),(11416,2,10),(11771,2,11),(9396,2,12),(0x1bb87,3,3),(11313,3,4),(10316,3,5),(11359,3,6),(10722,3,7),(10932,3,8),(10320,3,9),(11165,3,10),(11326,3,11),(10947,3,12),(0x117744,3,16),(0x4be72,3,29),(0x6fc1c,3,47),(0xbb2f1,3,50),(0x39cf6c,3,53),(0x1dc5d7,3,55),(4839,4,4),(11326,4,5),(11088,4,6),(11451,4,7),(11272,4,8),(10757,4,9),(11346,4,10),(11037,4,11),(10786,4,12),(5116,5,5),(12288,5,6),(10800,5,7),(10463,5,8),(10557,5,9),(11244,5,10),(10563,5,11),(11705,5,12),(5029,6,6),(11175,6,7),(10244,6,8),(12233,6,9),(10132,6,10),(9991,6,11),(10866,6,12),(5297,7,7),(10428,7,8),(11584,7,9),(10527,7,10),(10750,7,11),(11717,7,12),(5683,8,8),(11073,8,9),(10626,8,10),(11537,8,11),(10935,8,12),(84907,8,43),(5193,9,9),(10919,9,10),(10170,9,11),(11581,9,12),(5553,10,10),(11345,10,11),(9958,10,12),(5844,11,11),(9463,11,12),(0x1e470,11,43),(0x86f90,11,54),(5754,12,12),(0x8b2e6,12,35),(0x11791a,12,45),(0x5dc16,12,50),(22372,13,43),(0x6fde5,14,53),(12107,15,43),(0x20435,16,16),(0x97664,16,47),(0x3c568,16,54),(0x692e9,16,56),(41217,17,45),(5461,17,50),(0x349e0,17,53),(20926,18,43),(1438,19,43),(14186,20,43),(0x22bf7,20,47),(0xb1cb8,24,35),(15663,24,43),(0x1d893,24,47),(0x1e183,24,54),(0x31993,24,56),(5712,26,43),(65048,26,46),(0xb72d3,29,35),(983,29,43),(0x4691a,29,47),(0xa9cf2,29,56),(0x103aeb,34,47),(0xa948c,35,45),(0x23a2f0,35,46),(0xa41d5,35,50),(32586,35,53),(46239,36,43),(19,41,43),(44,43,43),(0x1ddb2b,45,46),(0x15dd6c,45,47),(0x833cb,45,50),(0x7eb89,45,53),(0xcc295,45,55),(0xb9d7f,45,56),(0x30cb4,47,50),(0x5016b,47,55),(0x19e54,48,55),(0x1215a7,50,50),(0x22032,53,56),(80580,54,55),(27056,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(130,![6,-8,-40,-1,-23,21,-10,27,23,-37,10,-10,-35]),(624,![10,21,-10,-1,-3,39,-40,-14,-7,23,-11,32,-8]),(709,![8,9,26,-3,-2,-28,-11,-11,28,-26,11,40,-15]),(1470,![2,-1,-11,-18,-16,21,-23,10,40,-37,-9,-24,3]),(495,![5,7,-13,-6,1,-14,14,6,8,20,-25,-16,40]),(682,![1,-18,5,-25,-2,-40,33,-7,18,-36,18,31,15])]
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
theorem conclusion : AffineWireTree.Solves t3743 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3743

namespace W113Vega13.C08.N3746
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3746
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3746.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1b3ab63bfefdb3b930,0x1101021010011,[.raw 2 0x177ddf5 8 0x135020b04013302]⟩,⟨2,0x1b921f1c6f4bf3e6f4,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013302]⟩,⟨2,0x9a312f3bfafa6e8738,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x19ab4f6a6bac7e818c,0x1001010111002,[.raw 2 0x1f7757f 15 0x193919371933012b0126190b013602]⟩,⟨2,0x2e0ee0665dccf0048,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x8cd3211567bdc81c8c,0x1101210000,[.raw 2 0x3f5ddff 23 0x132020539012b2823061f061604120e10020f060e2813]⟩,⟨2,0x3d06b9ba11d90a4cac,0x1001010110002,[.raw 2 0x1f775ff 15 0x1937012b0126190701390136013306]⟩,⟨2,0x5d4490147e6717eb8,0x110101011002,[.raw 2 0x35ddd7f 10 0x1380224040137020204]⟩,⟨2,0x94adf504fa2dfad34,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x135020133020b04]⟩,⟨2,0x2364a99bcf2e2d4298,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0x3b3167289bb685c20,0x1110010201111,[.raw 2 0x15f7f55 23 0x539012b2823061f061604120e10020f060e2813013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3746.length) := [(0x187da1ac7560a7db090,1,14),(0xbe1c860ba1c494c924,1,54),(0xf58b928da5a10d7210,11,11),(0x129b39d0a4f73592278,11,35),(0x271216ed5e4f259be,12,43),(0x1cc324df92bd1c4ba,13,43),(0x94dbc2cde74542724,13,47),(0xa944ffc5b99e592a34,13,54),(0x5fafdcf298dd59d788,14,14),(0x8ebc5ed0c439ef0588,14,16),(0xbf25e5721ccd896d0,14,17),(0x653f60e112c4af7450,14,24),(0x3023f4a61a647491f0,14,29),(0x101063fb84aab90b4a,14,43),(0x41e4772d2c7bb61b0c,14,46),(0x1c185d0b2be37720c38,14,50),(0xdb15dd3459b52d1de4,14,53),(0x101ea4f57233bcaa0c0,14,57),(0x9ded4338413238d928,15,35),(0x104b908fb87a19e6f0,15,43),(0x94c0d91722c9eb62c,15,47),(0x199c7191fd465409f0,16,31),(0x6a7b8bb5d1b24c93c,16,43),(0x5b2b4b57c301ee69c8,16,45),(0x1dd86ba7f17b4b1f754,16,47),(0x2326a79ca80219d10,16,54),(0x152a3ac9028ed0f8cec,16,55),(0x3481c77d8c003cdb88,17,32),(0x132fd902fea880650e,17,43),(0x3a4ada0ccf006ef330,17,46),(0x6e5cd44878bac9f7dc,17,53),(0x597f0c6920a0e5664,17,57),(0x11e4efbbdd5c4059e,18,43),(0x43fcccf6e563dba270,22,50),(0x3d7d9d9491b4c3462c0,24,35),(0x732dbd607e8a0c8bf0,24,50),(0xb2a2da73e54e75fa80,24,54),(0x192501436be6fda5b68,24,57),(0x2ec2c8c3fbc45c01a0,26,55),(0x7c4509e346425f4448,26,57),(0x9d0c13fe932fa47ce,29,43),(0xf4859844f08c31dc4,29,54),(0x9115eb80790be2b674,29,57),(0xccafc3fef0ec925870,30,45),(0x8dce2ee435662a868,31,31),(0x127f703cb0a909cca0,31,48),(0x94f6f045ffd153c58,32,32),(0x12f63b3a4326f34d838,32,45),(0x10ca63da7f21c8e7cc,33,45),(0x19fb0fa31212ddbbc0,33,54),(0x125ec798c6751084b8,34,35),(0x5922c3ff54165757c,35,38),(0x7dd063e0748d49a101c,35,46),(0x216a504a311f1e4fcc4,35,48),(0x33dccb2b47af815a60c,35,55),(0x9000945ce59623343c,35,56),(0x36d5a0d9eaed6db050,39,55),(0x959c4c06d6d86891,43,43),(0x20ff78d5cc06885b17,43,45),(0x3180a89b057c4bbd48,43,55),(0xef47fdcc3af858ca7,43,56),(0x5b19d9aa79b939383,43,57),(0x478b5cda17bef224144,45,53),(0x9a333a78d946480026,46,54),(0x91bb21200581155ff8,46,56),(0x26f41f58a541c33a178,46,57),(0x9702995c232da56db2,47,47),(0x1b3a3db161d6bc4b3a,48,55),(0x1cffa01c59528952b94,49,53),(0x39677157de2238e83f8,50,50),(0x3aedba36de252f7f8f4,50,53),(0xa5798ec162fadc5fba,50,56),(0x261ca14e4f7592c2658,50,57),(0x26b6e4c5f60a99fade4,51,53),(0xdc662d16f136ec49e8,53,55),(0x1602244cd4d8aa36a34,53,56),(0x316b9531e2539370f8a,53,57),(0x24eb977ab2c3d56e,55,55),(0xaf7a6b55c478e1bbc6,56,57),(0x71fc8dfdf9b439e8a8,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3746 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3746

namespace W113Vega13.C08.N3750
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3750
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3750.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4aa016c1e49cf722ae0c,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013302]⟩,⟨2,0x746a6befd94a72335f416,0x11012000011,[.raw 2 0x3d77ff5 8 0x13c02012f020204]⟩,⟨2,0x39275e284024238f8b828,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x126dbe4c6d810bf45910e,0x110101011002,[.raw 2 0x35ddd7f 10 0x1380224040137020204]⟩,⟨2,0x1279c1718123dc6d7d278,0x1101021010011,[.raw 2 0x177ddf5 8 0x135020b04013302]⟩,⟨2,0x20e4c83cf12169eae61e2,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x2b2dd52bf2dd9165c84a8,0x1100102111100,[.raw 2 0x17df55f 8 0x12f020204013c02]⟩,⟨2,0x1c6dfea5de5dfc9ff9f9a,0x1001010111002,[.raw 2 0x1f7757f 31 0x1963a02ac3802ac3701963301962f062b0128461a3c183c1003db15013602]⟩,⟨2,0xf7c528f716fb88e26ee,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x4fd98209d01bc41c96b28,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x135020133020b04]⟩,⟨2,0x3559b468ec1a46017edd4,0x1001010110002,[.raw 2 0x1f775ff 13 0x1937012b012619070136020304]⟩,⟨2,0xec41ed89c045e3292888,0x1101211000,[.raw 2 0x3f5dd7f 33 0x132020304492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea117]⟩,⟨2,0xec6f94230403991f3d6c,0x1110010200111,[.raw 2 0x15f7fd5 33 0x492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea1170132020304]⟩,⟨2,0x9b1313424b359afaa07c,0x1100101211000,[.raw 2 0x17ddd7f 10 0x12f02013c0222020206]⟩,⟨2,0x42dce1f03eea4a811932,0x1001010201011,[.raw 2 0x1f77f75 25 0x13702030405391432012b0c20021d021902110a100a0e1e13]⟩,⟨2,0xddafa954dfb1ee563522,0x11010200111,[.raw 2 0x3d77fd5 10 0x13c0222020206012f02]⟩,⟨2,0x5e7cc1fa99595cc40734,0x110101210100,[.raw 2 0x35ddddf 25 0x5391432012b0c20021d021902110a100a0e1e130137020304]⟩,⟨2,0x8b056a5e10e799108520,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3750.length) := [(0x106b388f54b1defb5d8f1c,1,17),(0xc34661844b2b54a4d2668,1,18),(0xc3b0c5caf3f4c540564d4,1,31),(0xbd9a26b9ae67bbfcdfe10,3,13),(0x31138c797cff62458366c,3,16),(0x118f681528e093245a8578,3,24),(0xcd18b550ef180beae2290,3,26),(0x6786742f38acb5d32454,3,38),(0x18d4f31608d98a88fb5fe0,12,17),(0x8a9c70b13f322af798814,12,43),(0x12e60fc7ac27da64692516,12,47),(0x882321e525e42c53ab2fc,13,55),(0x1f4723035dd36895d4ad8,14,14),(0x24d08ac719f749652185c,14,16),(0x1a4af15c440db1d3ae2fc,14,19),(0xaa1caab4affe18e704e0,14,20),(0x13b564eb426e17feaada4,14,25),(0x2916cd4ec57a30b2cfc78,14,26),(0x6e0dacb3360a7575b264,14,53),(0x56d041e999f5a6716f730,14,54),(0x713f5db1a7184deb55d30,14,59),(0x8bed7538da656c2b9cbe0,16,22),(0xdc054650fbe546a45149c,16,47),(0x1325dfa47de30f3570da98,16,54),(0x4038e0dd295d2470c2bf8,16,56),(0xe761a07d11ae1b87237e8,17,17),(0x18115940a3fd7d33c12e0,17,43),(0x2ec10e0278f7445f7a7ba,17,47),(0x32b7206b1bf5585517d48,17,53),(0x13d00cd439604e9a8e6b46,17,59),(0x1de1191a5cdb55b0b03e,18,43),(0x37be40c9dd0a29a42e062,19,55),(0x5d3fd603f8970ccf4bd24,20,47),(0x7187cebdf4fd9b2b20dd4,20,58),(0x237a4a48fc2b31ef91dec,24,31),(0x8b2c45f277f83e422171a,24,54),(0x1604bcd09d057d47b8cb30,24,55),(0x3e53fe92c40a183fc8a3e,24,60),(0x92bfd93b9a584196b9c8a,25,55),(0x13c2da2a1400eef1de73e2,25,59),(0x7dc203e239c178e2107b2,26,45),(0xb648f6121a87f106f5aea,26,55),(0x119b7218d3880b7b9758,29,43),(0x255b79a42eb9fa3afaa76,29,53),(0x3ea4647d6ae470091b246,29,54),(0x25a65d731c72a3c23f66a,29,58),(0x36695e721f94a12a6d82c,30,45),(0xb5e48cd91d98f0b4a178c,30,55),(0x6ec815fdd2f65b4066bde,30,56),(0xbcb574d210ba3ea251f76,31,45),(0x3f0bda02d1a7908c047aa,31,59),(0x54a6cd5ae46d6acda8c48,31,60),(0x1291073873a6d9cf3892c,33,33),(0x6a5fa6b4beaa7054be64c,33,59),(0x21c0096754adf90bf720c,34,43),(0x12c7db8a1c62dadadf051,38,55),(0x27f7f54e95ee9abeb80b,38,58),(0x56b4a599d85880c8edf,40,43),(0xba21f30c09693416071,41,55),(0xdf5cdbf68a93f033fbd,42,43),(0xb4153337b52a3b078fe,43,43),(0x33eb2647ca343d26145c,43,55),(0x229c7ecea18ef0038d849,43,56),(0x5865c6c6efdd7315c813,43,59),(0x2b89264eeeff34b2b78a96,45,48),(0x96a831a6b51ecaf0796fc,45,53),(0xad357a37a9147d7a06276,47,56),(0x29eebb2f8e76f23160294,48,48),(0x100ca1af035e15d087f55f,50,50),(0xcfc71904df72be9e18cae,53,54),(0x16e5f2faeae2dac96e0eb3,53,56),(0x6d1190a31862bce8c2c40,53,59),(0x342264b822596dc918481,54,59),(0xd31bc4a3344b0cc1e728a,58,59)]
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
theorem conclusion : AffineWireTree.Solves t3750 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3750

namespace W113Vega13.C08.N3751
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3751
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3751.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0xe427141a55e97d8dda23104,0x1101021010011,[.raw 2 0x177ddf5 10 0x13c0135013006013302]⟩,⟨2,0x137aa281652321fe9c8874ac,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013c02]⟩,⟨2,0x1dbf21bbcb671f73d520f260,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13c02013002]⟩,⟨2,0x9d7cbb6857d869c9e7c03f8,0x1100100121100,[.raw 2 0x17df75f 6 0x13c02013402]⟩,⟨2,0x268b52b1debbda34b5aaaa18,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xb84c590cb5e2688647c41ec,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1141145ab5b73981b4115984,0x1100100211100,[.raw 2 0x17dfd5f 25 0x13c02323b19384b37193319321930012b01281e1e14157d15]⟩,⟨2,0x1cea8d2bbf9a0893f14bbc14,0x110101011002,[.raw 2 0x35ddd7f 10 0x1380224040137020204]⟩,⟨2,0x8cb066af25231152df01638,0x1101001210001,[.raw 2 0x177ddfd 37 0x3f43c048d3804a63703f43204a62f192e172b0c2a012604a623141102b60e08cc19012702]⟩,⟨2,0x149619cfafc0988b4439398,0x1101001211001,[.raw 2 0x177dd7d 30 0x55384b37552f022b46230a1f041a0a1608121e110e0e019b170139020104]⟩,⟨2,0x20a17bc26d9b9271017568c8,0x11011200011,[.raw 2 0x3d75ff5 25 0x323b19384b37193319321930012b01281e1e14157d15013c02]⟩,⟨2,0x7c8aadbf529d2c8817d0be4,0x1101210000,[.raw 2 0x3f5ddff 29 0x132021938192f062b01be231c1f021e0a1a1e1614125810280e01dc17]⟩,⟨2,0x7480b9578ab5af877921150,0x1001010110002,[.raw 2 0x1f775ff 13 0x1937012b012619070136020304]⟩,⟨2,0x17e04404c5ee35db72464de4,0x1001010111002,[.raw 2 0x1f7757f 31 0x1963a02ac3802ac3701963301962f062b0128461a3c183c1003db15013602]⟩,⟨2,0x537b8bc53725f842ccb778,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13502013c0133013006]⟩,⟨2,0x350a387831ee19ec3421260,0x20110101100,[.raw 2 0x3fd775f 8 0x13302012e020c04]⟩,⟨2,0x1136694fc8ec12073e0fc0c8,0x1000120110100,[.raw 2 0x1fdf5df 12 0x13c01390135060130020304]⟩,⟨2,0x61fb681ea25d9a485a093b4,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0135013306013002]⟩,⟨2,0xcb174c0c02a7e363a036598,0x110101001112,[.raw 2 0x35ddf57 13 0x1360203041937012b01261907]⟩,⟨2,0x1391d41f64880802bb49311c,0x1001010200011,[.raw 2 0x1f77ff5 26 0x13702012a0129012803261e2166200a1e141a0a160a13029815]⟩,⟨2,0x96d42836b45586a93e65260,0x1001010100112,[.raw 2 0x1f777d7 10 0x1370202040138022404]⟩,⟨2,0x34d39fde48178aa143e9c00,0x1001010101012,[.raw 2 0x1f77777 13 0x1370203041936012b01261907]⟩,⟨2,0x131ebfc4f2ca9322fa592a94,0x1110010200111,[.raw 2 0x15f7fd5 33 0x492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea1170132020304]⟩,⟨2,0xbd3482596ebfcb63f740ccc,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xe6cad6adfafb5709ac191c4,0x1001011020011,[.raw 2 0x1f75ff5 10 0x13502013c0133012e06]⟩,⟨2,0x34171c6ad3be12703a919d0,0x1001021010001,[.raw 2 0x1f7ddfd 10 0x13a02013c0130012706]⟩,⟨2,0x7c21cfad89e8683375712c0,0x1001011020001,[.raw 2 0x1f75ffd 10 0x13a02013c012e012706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3751.length) := [(0x17b46be1ca32f13747a0e8e0,3,38),(0xf49b08011b8d2204cb201dc,3,40),(0x1920bbe3b1594d2e86c15f08,12,43),(0x1a0afbff8613a973233c2ef0,13,55),(0x2b64759f90fa1ec7120e03bc,13,56),(0x2ab66046dc28cbd480eba714,14,14),(0x29faa5dd126fdf818d82d1e8,14,17),(0x3fca94f2849d7f6a84d10d0,14,42),(0x96821db2f37ddd13d6bc5d8,14,43),(0x2c055e6e53d29d2e5ed83c88,14,55),(0x2dd23b1093e645cde1a95b54,16,16),(0x7a018f8ab9c6fa6952d0cb0,16,32),(0xcf26b06665fce7ee091f17a,16,43),(0x1062c143f0363f45d3b5238,16,51),(0x2af5192e2949a4746011c378,17,17),(0x12e6341252479dd2e5075bf0,20,31),(0x8e496af86590bda548a3548,20,47),(0x486a8cdd19599b527b1d94c8,20,58),(0x6f9256131f5b41d812c4a6c8,21,59),(0x13546b7293842bc10dec50c,22,49),(0x4fa234b5b35746cca4228e9c,22,58),(0x5f70d774109ce5691be4e5d4,23,59),(0x1997da9c0fb25899e3dc7ae8,24,31),(0x31defe7622bb5a2d137651a8,24,47),(0x1f4603b639ac796da2492cd8,24,58),(0x3c264de891632a06c9e2770,25,50),(0x802c55dbf3043ab94ab1e054,25,55),(0x94aa38aead5e4eb70f7f930,25,59),(0x983edf08c77dce2640224dd4,26,55),(0x4c81bec8f9da14d3621a5f8,26,58),(0xcdffdea17920e91d03a9b4,27,45),(0x3eb925803d16eea85f4a74f4,27,50),(0x26f8269b9a4d4268cd587460,28,58),(0x1cd231be66a45c58269b90c8,29,31),(0x56eaa2a00cc8a24d0297f220,29,53),(0x25f5e0b01acc9383adbfd760,29,58),(0x4c5491889fa1f19e4fef31e4,30,45),(0x7198ab9ef696660726fedb0,31,31),(0xd71d8afc0c1531a445d02970,31,48),(0x12c1f6c2151a84cbdf73f5f4,32,57),(0x1a40c5ecc26b022cd7e49b70,32,60),(0x350b5220065db510f05d05e4,33,59),(0x5c18831313022b331ee3458,35,40),(0x28a2ad6d54deedf903370b,38,43),(0x9fed5ab3cabae72f7f1d472,38,47),(0x7f65f1ec83863bcb0bc3b60,38,50),(0x18d2fa71dd8dca1452e31cc,38,54),(0x164319be4cad2e34ca9d6388,38,55),(0x68fbfe64704bf8ab3647406,41,59),(0x3fe4ef43b540c880afe36a2,42,55),(0x35e5ae68a336b1620eb1c64,42,60),(0x1c1a09f4fcc0137b0b63ca2d,43,45),(0x10e4d6cf2f10dfe109373309,43,47),(0x1e0047db4c99b88efaf6289,43,49),(0x10b68d079d7b51604c441327,43,55),(0x10ac05e4c1c8e11e78240361,43,56),(0xbb2148a0236c21e461b60aa,43,58),(0xe05cfa640cf8c2cc279025b,43,60),(0x8d20b18c31037342de17fc8c,45,45),(0x52d15e46bfe9ceeb7218b1f0,48,48),(0x45e10530042c562bcbe1b872,49,49),(0x8f283f2d6dbf80fa6d3a722d,50,50),(0x33e2e724ef9ebf3a90228f77,51,51),(0x6fc5fd5fd6cfcbb6972c9a09,57,57),(0x18ef9d9f7fbe761e8b8ebf86,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3751 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3751

namespace W113Vega13.C08.N3753
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3753
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3753.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x5168d466739dc029b5aa0,0x11012000011,[.raw 2 0x3d77ff5 8 0x13c02012f020204]⟩,⟨2,0x183688b573232eabfd4d8,0x11021000011,[.raw 2 0x3d7dff5 23 0x13c02233b012b0620021e081802110210080d1e012813]⟩,⟨2,0x100dcea5d8fcc4845f798,0x1101021010011,[.raw 2 0x177ddf5 10 0x13b0135012e06013302]⟩,⟨2,0x1dce03463b66978596700,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x2b2e302d14ee85b5754a0,0x1001010111002,[.raw 2 0x1f7757f 31 0x1963a02ac3802ac3701963301962f062b0128461a3c183c1003db15013602]⟩,⟨2,0x29038e1474a291e64278,0x1101021010001,[.raw 2 0x177ddfd 10 0x13b013a012e06012702]⟩,⟨2,0x291fe491ef2c74c5fb620,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x261530a30520030af4c68,0x110101011002,[.raw 2 0x35ddd7f 10 0x1380224040137020204]⟩,⟨2,0x89ccfbdddb46755da2d8,0x1001010110002,[.raw 2 0x1f775ff 13 0x1937012b012619070136020304]⟩,⟨2,0x180f5187e668d0bf7dae8,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x13502013b0133012e06]⟩,⟨2,0x8aaa4fcc10118c917e0,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x25e6748de8ae71a477ab8,0x1100120111100,[.raw 2 0x17df55f 23 0x233b012b0620021e081802110210080d1e012813013c02]⟩,⟨2,0x85d762d91e06333451e8,0x1101001211001,[.raw 2 0x177dd7d 30 0x55384b37552f022b46230a1f041a0a1608121e110e0e019b170139020104]⟩,⟨2,0x1f7cec7dbb3963c4ad20,0x1001010101012,[.raw 2 0x1f77777 13 0x1370203041936012b01261907]⟩,⟨2,0x13f09401a27c9a1be7978,0x1001010200011,[.raw 2 0x1f77ff5 26 0x13702012a0129012803261e2166200a1e141a0a160a13029815]⟩,⟨2,0x2b255fc88e94dcea4660,0x1110010201111,[.raw 2 0x15f7f55 29 0x1938192f062b01be231c1f021e0a1a1e1614125810280e01dc17013202]⟩,⟨2,0x16b1d73780e41aa1f1bb0,0x1001010201011,[.raw 2 0x1f77f75 25 0x13702030405391432012b0c20021d021902110a100a0e1e13]⟩,⟨2,0x95f229c5f1d867e36940,0x11010200111,[.raw 2 0x3d77fd5 10 0x13c0222020206012f02]⟩,⟨2,0x4b11c3b722b71f33d08,0x11010200101,[.raw 2 0x3d77fdd 14 0x13901380137020208012f020104]⟩,⟨2,0xb39160f89eb0a8e12238,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0xb4cd440befc72a78e048,0x1010210100110,[.raw 2 0x1df77d7 12 0x139020c020106012d020304]⟩,⟨2,0x32f534a02b74dfd17d98,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3753.length) := [(0xf4747b0c6aa0b34eeae40,1,14),(0x234fcd9855f9a06fccbe0,1,18),(0x199ac5a5449300b0287b0,1,27),(0xd131c55d6a7383ed26640,1,29),(0x11223252c4fb245de86300,3,13),(0x7325d89c27f3e3f50bab0,3,24),(0x923a92594085e785a280,3,38),(0x191cc68e4e33cc1786ef80,12,12),(0x68c20cf39e058609f97a0,12,21),(0x1e8f06488eca9657d042e,12,43),(0x19df0affe2b854b96cdde0,12,47),(0x4da66e1481148aea736,13,43),(0x3114e541da301d90abf20,13,54),(0x1c03d73586f99e19dcf50,13,55),(0x55a0edecda1a604497fd0,14,14),(0x8b49aed511b153d73740,14,20),(0xcda42585762b4bc3f4c4,14,43),(0xf66e192ede93129dd5600,14,50),(0x5f12948ab8cedc0cb05d0,14,54),(0x154f9b8ea77418b226730,14,55),(0x619c7266f1b0a6b37a20,15,43),(0x9f7ce397d968c6a2aa8,16,54),(0x7ad59911889586c1f64a8,16,59),(0x5d43509975d33747d4600,17,17),(0x637ada7b9f113060aa30,17,24),(0x95c0bf9837a357ac8b8c,17,43),(0xdbe1084f0e5ac919420a8,17,46),(0x86e64ef74f0e4f01a1020,17,53),(0x267d144c08cf2ccff0,20,33),(0x705048eb44c9e949b0028,20,47),(0x49b013c14fef8a0c20d88,20,54),(0x357fc30f03f74125b9238,22,53),(0xa278849f68ee01ac4a9b8,22,58),(0x1c8335e30fcda533fa000,24,31),(0x5cb086a0cdba19848840,24,45),(0x7a266e65a2f5417e5c68,24,54),(0x2387802457c182ce52738,24,59),(0x4a0a691abb634122651a8,25,55),(0xd6a26e56ea4f2323c670,26,26),(0x46a555f6eddd21e14b0a8,26,45),(0x106475c82c75b98e1bce10,26,55),(0x2f8413adc395a8f9f440,26,56),(0x15652ae97ff4e7512f260,29,33),(0x845e5e2dd5b8a04612f0,29,43),(0x95865437f170a66d6b918,29,53),(0xb9fae73472b032f7f5be0,29,59),(0x1edfefea99abb190abc38,30,55),(0x896bbcef92d1b3ea22200,30,56),(0x1d2a39c71937334217968,31,46),(0x6132b03ba7f24e637d70,33,56),(0x553bc27f85e2d24287c8,35,38),(0x1209bf4dc2dcfc9c2fc,38,43),(0xe437f3dba082f677ac1c,38,55),(0x1007247ae2ef1b41bde,43,43),(0xa8b0555450e085c3f63b,43,45),(0xd3b55b6667b25ebbe85b,43,47),(0xd7154b10bd5033a00f8f,43,55),(0x191a8b97c96b51b7ab33f,43,56),(0x10a4d21430bd3b33b82bc4,45,45),(0x4c05c7ce903bbe3eef168,45,48),(0x11111e9a887cb3cabafd20,46,53),(0x10b8790885ed0838a66398,47,56),(0x81a94cd600a38160ed854,48,48),(0x11035cca76d0700f725180,48,59),(0x17f67126eeca932a4928e4,50,50),(0x2849bea979590fb8023b8,50,58),(0x81c88034959569e1b9864,52,55),(0x9e42adc13ade7990bea0,53,53),(0x21eb618cd14b2a902b174,53,56),(0x1723411211c18d703d7bac,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3753 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3753

namespace W113Vega13.C08.N3754
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3754
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3754.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x16f19c3f6dcacfedbb8,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x17afdd95447889aa1ea,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13c02013002]⟩,⟨2,0x1d4cccb0444f59cabdc,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x4246df6c573e045c06,0x1100100211100,[.raw 2 0x17dfd5f 25 0x13c0201380237013601340132013101300127022302060315]⟩,⟨2,0x7b27401c8725dcdc46,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013c02]⟩,⟨2,0x11dcde0e70b36b0db94,0x11011200011,[.raw 2 0x3d75ff5 25 0x1380237013601340132013101300127022302060315013c02]⟩,⟨2,0x8fbc3f7b67e2388a04,0x1101021010011,[.raw 2 0x177ddf5 10 0x13b0135012e06013302]⟩,⟨2,0x6cce225aa83e54103c,0x1101211000,[.raw 2 0x3f5dd7f 33 0x132020304492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea117]⟩,⟨2,0x22eac1cdd2cfec9da00,0x110101011002,[.raw 2 0x35ddd7f 10 0x1380224040137020204]⟩,⟨2,0x16c6a279cc15c79535c,0x1001010111002,[.raw 2 0x1f7757f 31 0x1963a02ac3802ac3701963301962f062b0128461a3c183c1003db15013602]⟩,⟨2,0x333ab03d597b7ce5b2,0x20110101100,[.raw 2 0x3fd775f 8 0x13302012e020c04]⟩,⟨2,0xe77821dd2526d5a798,0x1000120110100,[.raw 2 0x1fdf5df 12 0x13c01390135060130020304]⟩,⟨2,0x115cd04e229468e3f9a,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0135013306013002]⟩,⟨2,0x1e09269a34a8d46c24,0x10120101100,[.raw 2 0x3ddf75f 10 0x13302013b0135012e06]⟩,⟨2,0x147f74cd32b6a2d028e,0x1001010200011,[.raw 2 0x1f77ff5 26 0x13702012a0129012803261e2166200a1e141a0a160a13029815]⟩,⟨2,0x69cde164ac16f5420e,0x1001011020011,[.raw 2 0x1f75ff5 10 0x13502013c0133012e06]⟩,⟨2,0xca820380322f3c4de0,0x1001010201011,[.raw 2 0x1f77f75 19 0x137020304053c05390420021d0219020e0a0d]⟩,⟨2,0x13002549c1885bd0f8,0x1110010200111,[.raw 2 0x15f7fd5 33 0x492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea1170132020304]⟩,⟨2,0x16159d135aef11bb5d2,0x1110010201111,[.raw 2 0x15f7f55 29 0x1938192f062b01be231c1f021e0a1a1e1614125810280e01dc17013202]⟩,⟨2,0x1ffcdb08b04d8eb76c,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0xae5893d47625043b26,0x1001011020001,[.raw 2 0x1f75ffd 10 0x13a02013c012e012706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3754.length) := [(0x1029f60b23cb7406b974,3,13),(0x25eb84bd4619698ea94,3,38),(0x10b5b1bb57d44244ae,3,40),(0x1973b30fe7aa4adc34,3,43),(0xab2f59fc3030b097f80,12,22),(0x11bb10a0a45fc827228,12,43),(0x3ba15e6062eaa34482,13,43),(0xaedabf51f616e806dc,13,47),(0x1795ca2d953b1361584,13,54),(0x82c3fe688ae3da3452a,13,55),(0x59924bd5fba56d47814,14,14),(0xf410c07fad48376640,14,35),(0x4a4de86c7ec16d9910,14,43),(0x3fcbef65c7c5afe773c,14,46),(0xcc8fc8108dc3ca4a316,14,50),(0x186e7af2f858711846e,14,54),(0x41bc05f19f7fc5b2712,14,55),(0x214e5db46f9fea79df8,14,60),(0x11fd4e062e62416fb46,15,47),(0x3782a36ab2d66ebe6a,16,43),(0x100959360d77c387c30,16,54),(0x3028b71450a4437718,16,59),(0x526a800deca8bf6a730,17,46),(0x2fa50f948ccba550bce,17,50),(0x25c10a4c1fcb57bc8fc,17,53),(0x6046c5980c6c033bc88,17,58),(0x391221f79b4e2907658,17,60),(0x2220c58b2e134c822c,18,43),(0x4678795911d198f73c,20,33),(0x941d73c232effc802,20,43),(0x28f5794494e15d6973a,20,47),(0xfdb2d650bb252058c4,20,53),(0x1e5702b2677dd6803be,20,54),(0x71a33abbf2199d0ea24,20,58),(0x2277d6a88e81c061960,22,35),(0x2d98404aad312d06ff2,24,50),(0x336bdf078fa18d2dcdc,24,54),(0x2a64c7f423a8c9dc06,25,50),(0xa6f9937855f727985a,25,55),(0xa1326b98229e8e026bc,26,55),(0x2ee126b79e3bc2f58e,26,58),(0x9ef84892f621c071ac,29,31),(0x170285d5f89c98d2c10,29,33),(0x11d2480bdaa1eda202,29,43),(0x362a02f406644a55256,29,53),(0x1b0b5c3414459720b1e,30,45),(0x10921df7774ca5f7028,30,56),(0x16405971c6fc3b85a0,30,57),(0x60e8b7a84b57111266c,31,48),(0x1b773da3abd50d044d2,32,55),(0x6146ff4aa0be620984,35,38),(0x12b344d0b1ce5541f22,35,56),(0x35dea78bfdf475b5fe,38,47),(0xc1e0e4911ea4344ef6,43,45),(0x85831b6db30dec8b03,43,47),(0x56af5c2c80dbe39811,43,55),(0x7198d34fb28498c33f,43,56),(0xfe19241e6913081859,43,58),(0x270cd020bdccc411927,45,46),(0x36cb2278db85264b1a3,46,55),(0x8753239a76495de96,46,58),(0xba515d47ff06429792,48,48),(0x145e475601d1ac79eeb2,50,50),(0x929c78275bb7889555,50,53),(0x355bd589edda1f7e009,50,58),(0x3177c79dbd38f63d275,51,51),(0x160e0fbb1b4cbe8c1e9,52,55),(0x1a9951b216d6731384f,56,56),(0x3c9b9399fd1bffe6aa0,57,57),(0xb67148371af645599e,57,59),(0xf8675b65b55e5ae62f5,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3754 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3754

namespace W113Vega13.C08.N3756
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3756
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3756.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x2b7b957b70737431b0e0,0x11012000011,[.raw 2 0x3d77ff5 8 0x13b02012f020204]⟩,⟨2,0x512c7680ad4e6cb04a0,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013302]⟩,⟨2,0xcd3a1db112ba1898970,0x1101021010011,[.raw 2 0x177ddf5 8 0x135020b04013302]⟩,⟨2,0x19c363fd6c92f5619210,0x1100102111100,[.raw 2 0x17df55f 8 0x12f020204013b02]⟩,⟨2,0x330ef02549684698cb10,0x1021011000011,[.raw 2 0x1f75ff5 13 0x13b020c04193a012b01261907]⟩,⟨2,0x109e73db1148599c88c0,0x110101011002,[.raw 2 0x35ddd7f 10 0x1380224040137020204]⟩,⟨2,0x14e3fcb52b9828a29540,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x2877f35da294eb46eb0,0x1101210000,[.raw 2 0x3f5ddff 29 0x132021938192f062b01be231c1f021e0a1a1e1614125810280e01dc17]⟩,⟨2,0xccec469100124b4b6b0,0x120100111100,[.raw 2 0x37df55f 13 0x193a012b01261907013b020c04]⟩,⟨2,0x15aed881549ed807a0,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x188c51408f267aceb150,0x1001010110002,[.raw 2 0x1f775ff 13 0x1937012b012619070136020304]⟩,⟨2,0x168b6d8e1727b9940cb0,0x1001010111002,[.raw 2 0x1f7757f 13 0x1937012b012632031909013602]⟩,⟨2,0x599ca7df202e94fdf60,0x1101211000,[.raw 2 0x3f5dd7f 33 0x132020304492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea117]⟩,⟨2,0x18765c106a840354ed30,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x46397d3129c305896f0,0x110101000112,[.raw 2 0x35ddfd7 13 0x136021937012b012632031909]⟩,⟨2,0xc4dbeaf7ff433e5f410,0x110101001112,[.raw 2 0x35ddf57 13 0x1360203041937012b01261907]⟩,⟨2,0xdebe8dd9b5c8948a30,0x110101010102,[.raw 2 0x35ddddf 13 0x1936012b012619070137020304]⟩,⟨2,0xd6345109ad06f9f060,0x1110010201111,[.raw 2 0x15f7f55 29 0x1938192f062b01be231c1f021e0a1a1e1614125810280e01dc17013202]⟩,⟨2,0x3a10ac9eea07e76f8f0,0x1110010200111,[.raw 2 0x15f7fd5 33 0x492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea1170132020304]⟩,⟨2,0xf10b7a72d0143218a00,0x1001011020011,[.raw 2 0x1f75ff5 11 0x13502193a012b01261907]⟩,⟨2,0xb8e6728039f8aa375e0,0x11010200111,[.raw 2 0x3d77fd5 30 0x323a4139053732322d300f2e022b1423081b181a1a16120e018219012f02]⟩,⟨2,0x696855c10b12165d810,0x1001011210001,[.raw 2 0x1f75dfd 31 0x4b3b3239323732327d2f082b032601c8231e191e183217500e02c519013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3756.length) := [(0xdf96764b79ad3def83e0,1,17),(0x5f1ad704914b03283e0,3,38),(0x578d24fedf6987108f0,3,40),(0x169d190e0088e436ef0,3,41),(0x725cfe3009732b93076,11,43),(0x9da23cc066959b32300,12,33),(0x4d18a0cadd2a60dd240,13,43),(0x8f6a5fa2b645a35f6400,13,55),(0xd772df2eeb8e0004c40,14,20),(0x1354379386eb72b87060,14,24),(0x27c2d40b3cd05cc0642,14,43),(0x1a82fbebe474b818a380,14,50),(0x60c1fff81340ccf1e740,14,53),(0x86a0ebee47290bfc8be0,14,54),(0x1f5226b303ef055aac60,14,58),(0x2f9b2126d6a7fa342660,15,47),(0x49b9ffc4d73b92830c30,15,58),(0x50a1cc9c0f3cedbc9f0,16,16),(0xf288664c0c5f6737fe0,16,31),(0x54238ae529a9d041a02,16,43),(0x524576f83608062de5b0,17,17),(0x7c5021753e200647120,17,43),(0x8e9f1db6365680931570,17,46),(0x11a42d8f66277a3e87b0,17,47),(0xec5cc0e38c360b3b4f0,17,50),(0x3eb7078394c72aad8520,17,53),(0x1d3c23afac22c583860,19,43),(0x514ce105f9ba302b0ca0,20,47),(0x1004551b7927dc1fc320,21,58),(0x559907872c817f8d4b90,22,53),(0x4ed4cf7eabb7296e80e0,24,31),(0xa29b8c399b25f78ddb70,24,55),(0x374a3a7b7c80e19bd910,24,56),(0x5ac8b23547e3e7c64a80,25,55),(0x69d41c0eb7ba46bba0a0,25,58),(0x7846e7f78a3e0b6a2c10,26,55),(0x15902dd4e372414f7150,27,55),(0x539ee4a4bd2c3dd4658,28,43),(0x3c538a54748d4ae281e0,29,31),(0xc7f184cad2d11ca1f300,29,53),(0x8d3f761609ac6f58510,29,54),(0x5ecb9e2b843ecc939d0,30,55),(0x5f5f5d3b68a59ca76e60,30,56),(0x4522a8b854eb46922f80,30,58),(0x37cffba206bff07e7b90,31,45),(0xa0b94b34e6418b42d00,31,56),(0x3b2a6af8aa8f2fb24940,31,58),(0x4dcdc071dc81106ef40,32,43),(0x483ff55c68f4e558c1f0,32,58),(0x914561b0c19a39cd40,33,33),(0x23f4a5e48a819c57fa80,33,58),(0x1c5048ab9b5d8db9690,35,38),(0x60fa2a750baa3aad378,35,43),(0x44e1803c457a77033e40,35,50),(0xac3ed3192004d97e768,38,55),(0x33ffcd06248b55198,38,58),(0xbc7c61dcae0bc1e2c0,41,55),(0x2ea47e3eb0b0ea236a0,42,58),(0x76ab481651c12c3e69,43,43),(0x4bfd6b940f759ab1ea5,43,44),(0xca724a0e7189884e20,43,46),(0x56c6c86a62beb70598c,43,56),(0x4503a90fad725364c598,45,48),(0x8b87f51510dfd93c34e8,45,59),(0x512f62581bdb7c258808,47,56),(0x11a7b5c431dba344c91f8,48,48),(0x13474de1e35e967e3e540,50,50),(0x8b54a43a2fea90d1e6d8,53,56),(0x4520c44b172d0bd19498,57,57),(0x14243a899cdb15cd8884,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3756 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3756

namespace W113Vega13.C08.N3757
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3757
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3757.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x40c3bc4f8e229550d8b2,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13b02013002]⟩,⟨2,0x60642a274428db849294,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x2c758c4e6c9811fbaf8a,0x1000120110100,[.raw 2 0x1fdf5df 12 0x13b01390135060130020304]⟩,⟨2,0x72a1c31a9f1e2a5d6c16,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13b0135013306013002]⟩,⟨2,0x5793198d5198aafc6022,0x110101011002,[.raw 2 0x35ddd7f 10 0x1380224040137020204]⟩,⟨2,0xade58426f7e40d59344,0x1101210000,[.raw 2 0x3f5ddff 29 0x132021938192f062b01be231c1f021e0a1a1e1614125810280e01dc17]⟩,⟨2,0x1cb82808b268ab05bc4a,0x1101211000,[.raw 2 0x3f5dd7f 33 0x132020304492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea117]⟩,⟨2,0x3c78826d5565156ea2a2,0x211011000011,[.raw 2 0x3d75ff5 6 0x13002013b02]⟩,⟨2,0x6b2b861d6f5fd7af50a6,0x1001010111002,[.raw 2 0x1f7757f 13 0x1937012b012632031909013602]⟩,⟨2,0x6d314b938ca7d64866dc,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x9740b28b290ed2cd2ce,0x1001010110002,[.raw 2 0x1f775ff 13 0x1937012b012619070136020304]⟩,⟨2,0x9b8ab557b97cbc81dd2,0x1101001211001,[.raw 2 0x177dd7d 30 0x55384b37552f022b46230a1f041a0a1608121e110e0e019b170139020104]⟩,⟨2,0x28b16ec135fcd6fe08e0,0x1100100211100,[.raw 2 0x17dfd5f 25 0x13b0201380237013601340132013101300127022302060315]⟩,⟨2,0x62454ba3212f2ba3784,0x20110101100,[.raw 2 0x3fd775f 8 0x13302012e020c04]⟩,⟨2,0x35a9f282c3ad614aa16a,0x11011200011,[.raw 2 0x3d75ff5 25 0x1380237013601340132013101300127022302060315013b02]⟩,⟨2,0x11155cbbb91c3b282e5a,0x110101211100,[.raw 2 0x35ddd5f 26 0x12a0229012802261e2166200a1e141a0a160a11029815013702]⟩,⟨2,0x377165ecbd9b1c38f99e,0x1001010100112,[.raw 2 0x1f777d7 10 0x1370202040138022404]⟩,⟨2,0x337154f57f7647c63d8e,0x1001011020011,[.raw 2 0x1f75ff5 11 0x13502193a012b01261907]⟩,⟨2,0x57e841012b71f65b8b4e,0x1110010201111,[.raw 2 0x15f7f55 29 0x1938192f062b01be231c1f021e0a1a1e1614125810280e01dc17013202]⟩,⟨2,0x19df237d868381abb92,0x1001011210001,[.raw 2 0x1f75dfd 29 0x7d3764357d337d327d2f0b2b062601fa2314193c176e0e03a917013a02]⟩,⟨2,0x3684e063e23521a37c8e,0x1001010200011,[.raw 2 0x1f77ff5 26 0x13702012a0229012802261e2166200a1e141a0a160a11029815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3757.length) := [(0x357f64185397935d2a118,3,13),(0x5e84274833a0cddc4bc0,3,24),(0xc93d88cba2561e448b22,3,38),(0x163e7dad30c1aeb75ba4,3,40),(0x102b84e5dd3652b4990a,3,43),(0xd2710162d75e85003d00,12,14),(0xfe02cb3173c207683a4,12,21),(0x1e36b098279248a9c9754,12,22),(0x2384473f00463f33ba0e0,12,32),(0x59920dd20006cb771c9c,12,43),(0x1105e2cf7e4246b6a5628,12,49),(0x13a6a143e9b1b34be81c,13,43),(0x22108c8915ed20713836,13,47),(0x83f9efbd8fefcfa6f390,13,54),(0x110c512516def964617d8,13,55),(0x1800e9b8b8514988cd190,14,14),(0x3c8f497b957aed23f5e4,14,22),(0xe3b1a072d5c80ed5dd6,14,43),(0x3cd40ef7cec65de3da1ae,14,50),(0x72ffaccc200f1e2617fc,14,55),(0xa8c08eb48495e3cb5d7c,14,58),(0x758dbfdf56d1896150ea,14,59),(0x86bbcbafbecd01579194,17,50),(0x2403c75f949bebf308e4,17,53),(0x16f88940b7ba5d23ddd8,17,59),(0xcf805a04c70d087e3c4,18,43),(0x891f3bdee02ca2993424,18,53),(0x6813e80f04cdd4ad5664,20,35),(0x86f47b7020886529516,20,43),(0x11749df32e0d3f6bda762,20,47),(0x2173c48ffcf56a3491e9a,20,53),(0x6f09145fdaecf94e273c,22,35),(0x1fac1122d974f5408a6,24,43),(0xc833bad6d636b261dc6,24,47),(0x137e4b72e840ca717222c,24,50),(0x108dd6ada3847abd72ede,24,54),(0x282155565240c3583dbc8,26,55),(0x3f8e731538f0e654c2c8,29,31),(0xba5d2a8d1ca9b055140,31,39),(0x17181a822fe375c75b27c,31,48),(0xce96b6dba2422abb633e,31,58),(0x9ad667752e99cc148704,32,50),(0x8f5004f72ffe1c8d99da,32,59),(0x6ffc75fb431a42defe86,33,53),(0x2b661f49780cd7b0d88e,35,38),(0x3c57c79b144f8423bd41e,35,55),(0x1458bbb0b682092332b7a,35,56),(0x13ed3c711b06dc12b29d,38,47),(0x267ecf2050f1db87cae1,38,55),(0x983a85395e23615e3a,40,43),(0x1fa053b74b9755db719b,43,45),(0x220ca95a3e3e0c28e672,43,47),(0x95dca6ab79adf41f8fc,43,53),(0x73046540e38b2c819a8,43,55),(0x25980d8982b907597c6,43,56),(0x9e5806cbea79c32a6598,44,56),(0x57b828e007ad4631d1c,45,46),(0x7e1c9a73033715762f3,45,50),(0x96a21436a07cbc5d666b,45,53),(0xa10717d9407b5b02b380,46,47),(0xf722acd387635ab68507,46,56),(0x15bcbd8d797e397ce5d1,49,49),(0x50f5295a2a529392b0380,50,50),(0x1b0a2eadaafc1d344809f,50,53),(0x23e936004c8deb34c8f2c,51,51),(0x8559923b75cc933ba2e,53,53),(0x402d1f8f22219ac025ed,53,54),(0x233e35800df2a77f792,56,56),(0x12063eca4e1a69323dd8b,57,57),(0xde8a7f15975052535d5d,57,58),(0x42111ea247c75b2e4eaaf,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3757 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3757

namespace W113Vega13.C08.N3758
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3758
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3758.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x38223,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,39271,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013302]⟩,⟨2,32861,0x1101021010011,[.raw 2 0x177ddf5 8 0x135020b04013302]⟩,⟨2,0x29be8,0x1000120111100,[.raw 2 0x1fdf55f 13 0x1938012b012632031909013002]⟩,⟨2,0x26ef3,0x1101210000,[.raw 2 0x3f5ddff 27 0x13202032b642302200c1f021a0c160c122a10140e020d28036917]⟩,⟨2,84095,0x1101211000,[.raw 2 0x3f5dd7f 33 0x132020304492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨2,20335,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,51508,0x1000120110100,[.raw 2 0x1fdf5df 13 0x1938012b012619070130020304]⟩,⟨2,35284,0x111021000011,[.raw 2 0x357dff5 13 0x130021938012b012632031909]⟩,⟨2,1339,0x111021001011,[.raw 2 0x357df75 13 0x1300203041938012b01261907]⟩,⟨2,65849,0x11010200111,[.raw 2 0x3d77fd5 12 0x1370133012e020208012f02]⟩,⟨2,79167,0x1001010201011,[.raw 2 0x1f77f75 23 0x13702030419381932192e012b012a1e200a0f0a0e4b11]⟩,⟨2,17694,0x1001010101012,[.raw 2 0x1f77777 13 0x1370203041936012b01261907]⟩,⟨2,12216,0x1001010110002,[.raw 2 0x1f775ff 13 0x1937012b012619070136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3758.length) := [(151,0,0),(2488,0,1),(2852,0,2),(2763,0,3),(2067,0,4),(2909,0,5),(3414,0,6),(1928,0,7),(3656,0,8),(2667,0,9),(2137,0,10),(3750,0,11),(3081,0,12),(336,1,1),(1278,1,2),(2332,1,3),(4197,1,4),(2724,1,5),(3394,1,6),(1714,1,7),(2159,1,8),(3315,1,9),(1619,1,10),(3596,1,11),(2517,1,12),(0x2813a6,1,55),(893,2,2),(2313,2,3),(3800,2,4),(2290,2,5),(3124,2,6),(2050,2,7),(2627,2,8),(2361,2,9),(2221,2,10),(2616,2,11),(0x5692d,2,12),(0x257f2,2,55),(1230,3,3),(2726,3,4),(2469,3,5),(2535,3,6),(2518,3,7),(2483,3,8),(2472,3,9),(2517,3,10),(2560,3,11),(2484,3,12),(0x202cb,3,19),(0xa054b,3,20),(32507,3,25),(76123,3,41),(0x113733,3,46),(0x9b5a9,3,50),(707,3,53),(0x1210f3,3,55),(52254,3,56),(309,4,4),(2759,4,5),(1921,4,6),(3406,4,7),(1834,4,8),(3477,4,9),(2968,4,10),(1737,4,11),(2647,4,12),(1569,5,5),(1503,5,6),(2250,5,7),(2189,5,8),(1883,5,9),(2849,5,10),(3057,5,11),(2587,5,12),(1302,6,6),(3304,6,7),(2812,6,8),(2533,6,9),(2615,6,10),(1060,6,11),(2229,6,12),(894,7,7),(3861,7,8),(1815,7,9),(2095,7,10),(3186,7,11),(2647,7,12),(482,8,8),(3488,8,9),(2982,8,10),(1060,8,11),(1900,8,12),(1238,9,9),(1512,9,10),(3105,9,11),(3276,9,12),(1698,10,10),(2309,10,11),(2226,10,12),(1514,11,11),(2525,11,12),(0x6d49f,11,47),(0x247da,11,56),(1220,12,12),(0x54978,12,14),(0xe3f0e,12,35),(37228,12,43),(44067,12,48),(0x99a9f,12,56),(0x348ae,13,35),(20951,13,43),(10718,14,20),(58107,14,24),(0xe05cc,14,46),(0x52055,14,50),(39229,14,53),(0x71d6a,14,55),(7441,15,43),(0xd9da4,16,35),(3085,16,43),(0x4245b,16,54),(0x27429,16,56),(0x3cf5c,17,46),(0x50d09,17,53),(18970,18,43),(3188,19,43),(0x6af25,20,35),(17129,20,43),(0x6e7ff,20,56),(911,22,43),(15189,22,56),(0x505f7,24,35),(22780,24,43),(0xa6b36,24,47),(0x1d48b,24,54),(20373,29,43),(66765,32,45),(0x22e7a,32,47),(0x73cf3,33,45),(84948,34,43),(0x8e491,34,56),(0x32cb84,35,45),(0x28b61,35,48),(0x31fd5,35,55),(2714,38,47),(21,40,43),(651,43,43),(0xb9ddc,45,53),(0x1e4cfe,45,56),(0x761a2,46,47),(0x119ddd,46,50),(0x88daa,46,55),(0x73d06,47,51),(0x108827,49,56),(0x11ca18,50,50),(0x67640,50,53),(0xcf8eb,51,54),(0x35391,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(364,![5,-19,9,0,-12,-35,40,18,35,-3,-15,-29,-26]),(286,![7,35,16,0,-5,-7,-26,-8,35,-40,2,-2,0]),(943,![38,28,20,0,-39,-3,-26,38,-40,22,13,-39,-17]),(27891,![1,-1,-2,0,-2,1,-2,2,-1,-4,2,2,0]),(706,![7,-11,-23,0,-15,15,-22,20,-6,-40,19,21,-2]),(0x1dae0,![1,2,0,0,1,-4,3,-2,2,-2,1,4,0]),(428,![9,4,-3,0,-11,17,-24,0,1,-18,-16,40,-8]),(163,![5,12,-4,0,5,-10,9,1,-9,40,-33,16,15]),(500,![10,40,6,0,2,3,-23,6,-36,-6,24,-7,34])]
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
theorem conclusion : AffineWireTree.Solves t3758 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3758

namespace W113Vega13.C08.N3759
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3759
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3759.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x25f5b,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x4d74e,0x1101210000,[.raw 2 0x3f5ddff 25 0x132020f36032b6e2306210e1f0e160e122c10160e0a036e15]⟩,⟨2,4576,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013302]⟩,⟨2,838,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,29294,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020206013002]⟩,⟨2,26048,0x1110010201111,[.raw 2 0x15f7f55 25 0xf36032b6e2306210e1f0e160e122c10160e0a036e15013202]⟩,⟨2,71066,0x1001010121100,[.raw 2 0x1f7775f 10 0x136020204012e022404]⟩,⟨2,10060,0x1110010021111,[.raw 2 0x15f7f55 28 0x48d36152b012801e621141a01dc100a0f01dc0e0a0d04bf13013202]⟩,⟨2,99106,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,40978,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,6324,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x135020133020b04]⟩,⟨2,18462,0x1010210101110,[.raw 2 0x1df7757 8 0x131020104012d02]⟩,⟨2,0x21db2,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1360219350c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,81830,0x1001010121000,[.raw 2 0x1f7777f 27 0x1360201fa320b2b012a78210a200a1d0a190a186e106e0e02ac15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3759.length) := [(1483,0,0),(2599,0,1),(3725,0,2),(2789,0,3),(3306,0,4),(3715,0,5),(3532,0,6),(3386,0,7),(3167,0,8),(3694,0,9),(3032,0,10),(2273,0,11),(2942,0,12),(826,1,1),(4219,1,2),(0x2cbe0a,1,3),(2948,1,4),(4259,1,5),(3655,1,6),(3874,1,7),(3163,1,8),(4125,1,9),(2504,1,10),(94543,1,11),(0x2da12a,1,12),(0x6b0c3,1,14),(0x62895,1,16),(0x4dbc6,1,22),(13996,1,43),(0x4b5de,1,45),(0x691df,1,46),(0x20475,1,49),(1142,2,2),(4360,2,3),(3128,2,4),(2387,2,5),(3443,2,6),(3913,2,7),(3013,2,8),(3181,2,9),(3411,2,10),(4086,2,11),(2587,2,12),(0x137d75,2,54),(1125,3,3),(3324,3,4),(3497,3,5),(3353,3,6),(3169,3,7),(3779,3,8),(4148,3,9),(2760,3,10),(2108,3,11),(4547,3,12),(0x1739e8,3,14),(0x18b7c2,3,16),(0x8ea15,3,32),(0x35eca,3,43),(0x2bb2df,3,47),(0x40d84f,3,50),(0xcd224,3,54),(1590,4,4),(2883,4,5),(3455,4,6),(3628,4,7),(3815,4,8),(2923,4,9),(3124,4,10),(3268,4,11),(3184,4,12),(796,5,5),(3946,5,6),(3983,5,7),(3231,5,8),(4010,5,9),(3424,5,10),(3995,5,11),(3923,5,12),(981,6,6),(2954,6,7),(3340,6,8),(2248,6,9),(3688,6,10),(4503,6,11),(4216,6,12),(1151,7,7),(2831,7,8),(3332,7,9),(3756,7,10),(3413,7,11),(3136,7,12),(1910,8,8),(2936,8,9),(3194,8,10),(3589,8,11),(3129,8,12),(877,9,9),(4020,9,10),(4773,9,11),(2748,9,12),(95647,9,43),(1398,10,10),(2253,10,11),(3478,10,12),(300,11,11),(0x2bb105,11,12),(0x23a78d,11,35),(336,12,12),(0xc5d35,12,14),(0x47f88,12,17),(0x2b483,12,43),(0x9b3ef,12,54),(85815,14,17),(0x70e80,14,22),(0x101998,14,45),(0x8172c,14,50),(0x2da56,14,54),(27878,16,16),(0x104b09,16,35),(88170,17,32),(0x3fd9a,17,35),(11906,17,43),(0x19283,17,50),(0x57861,17,53),(30243,18,43),(0x914bc,20,47),(11501,22,43),(85324,22,47),(0x40dc9,22,54),(0x9fd90,24,35),(8502,24,47),(0xdd475,29,35),(10816,29,43),(0x195f2,32,35),(46172,34,43),(0x34021,34,47),(0x23077d,35,45),(0x250e0,35,50),(0x13dce2,35,54),(0x36563,36,47),(7878,43,45),(43238,43,46),(27824,43,54),(0x24d62,45,46),(0x197949,45,47),(65143,45,50),(75094,45,53),(0x52d54,47,51),(0x83df7,49,54),(0xd02aa,50,50),(0xd5fcf,50,53),(0xb3929,53,54),(0x3f284,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(903,![3,-9,40,24,-7,9,-37,21,11,-36,-12,-4,-19]),(391,![0,16,12,-23,20,4,-9,-40,-6,20,19,2,33]),(87370,![1,0,1,-1,-2,2,-4,1,2,-4,0,0,2]),(200,![8,0,12,-12,-17,22,-37,8,25,-40,-4,2,25]),(126,![14,37,-11,24,3,0,-7,-19,-7,-26,22,40,-23]),(867,![11,8,-6,-2,-10,-40,8,12,15,2,0,14,25]),(1896,![15,9,5,0,-10,-1,-20,26,-40,11,9,-5,6]),(1320,![8,8,9,5,-1,7,-40,7,-1,-25,6,29,26]),(582,![1,9,12,-30,10,-3,4,-21,-1,26,0,-4,40]),(345,![12,25,-40,11,5,-31,8,11,-10,14,3,21,8]),(895,![4,27,8,-9,-14,23,-6,6,-40,14,13,-1,-16])]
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
theorem conclusion : AffineWireTree.Solves t3759 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3759

namespace W113Vega13.C08.N3763
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3763
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3763.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xd26096c8ba482549eb556,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013002]⟩,⟨2,0x262929989b7c9f94a2e92,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013302]⟩,⟨2,0x6354b090aeb8178f31072,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x130c79dd6945f528102e1a,0x1101210000,[.raw 2 0x3f5ddff 34 0x1320232361935192f0c2b02280390230a203c1f141a3c161e1201aa10500e03c21b]⟩,⟨2,0xf27b06b3fe340054483a,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013802]⟩,⟨2,0xb323c0736e964209a5310,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xfcbba6c4d5eed8dc88ec,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x7cbe7b7f93e26f8cbdc6,0x1001010121100,[.raw 2 0x1f7775f 8 0x13802012e022404]⟩,⟨2,0x46b38304a6229f246014a,0x1001020111100,[.raw 2 0x1f7f55f 8 0x138020130022404]⟩,⟨2,0x7ad443418975607bae8e,0x1110010200111,[.raw 2 0x15f7fd5 35 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea11701360133013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3763.length) := [(0x1304b88cac5ca771326418,6,45),(0x1a530f163e98fa95c421e6c,6,50),(0xc0a9db53592d42ff749fc,13,49),(0xe6435bfe8b54b43741780,13,53),(0x2a68cbafb71cadf7479a3c,13,54),(0x23b95cf6752b668f17e50,13,56),(0x665c2d2e239992fd7eb9c,14,14),(0x91e94878bb294cbde9ff4,14,18),(0xeae4d6fe558b55b392b0,14,21),(0x43dc6cdbda30d18ef98ac,14,22),(0xf9efb37dd3b94049144ec,14,35),(0x329b5d6eb9a0b854d59b6,14,49),(0x12553a54046cbcb0e5dca,14,50),(0x176af8d0b0260104c9d0c,15,43),(0x8fe0e7671474977618794,15,47),(0x757d1d28e5042c6866cb94,16,35),(0x672e681423f2600ccc4e00,16,36),(0x53737a24263471aae7b4a,16,53),(0x1d5cb8373024d51a2c576,16,55),(0x115776eaff3d8f527919c,17,43),(0x98da2e927a8299c109a74,17,54),(0x14cc5b7002f5b6da7106c,18,43),(0x2894cc1183fbe8fb7415e,18,54),(0x14b835e8b0ac485c953930,18,55),(0x72a79a3143e09db20942,19,43),(0xc06a5f5062c4f5b9c07e,19,54),(0x302cda3713837053e8a094,20,35),(0x8fe7925e457c4f26dcd76,20,55),(0x126a6f57e116701b5c622,22,43),(0x16f17438a816a54783a27e,22,54),(0x18da608d1379db3e60ea,22,55),(0x5a80be7cb802178fd5530,24,31),(0x1e871391d09ed4286b128,24,32),(0x21759ac1f2165f3b10ffcc,24,35),(0x1cd1acafece671cbf776a4,24,47),(0x3f64e833eba164b4526a,24,52),(0xb48c7520d040bde4bce5a,24,55),(0x198993a6148493986d0,25,31),(0xe980580f933cda96bd5c,25,43),(0x17421a474849c032a94fe,25,53),(0x18d6d48a6ac32063676146,25,54),(0xd655c3e3ef7dd58e06de2,25,56),(0x78311eb847d702dc6bc,26,43),(0x19409c4d9fadb9f2870b8,26,54),(0xd530f0f76b8272f93176,28,54),(0x10789651b7ed8a9a66135a,29,47),(0xc8a34660af8841dcab68,29,51),(0xa3e1829eba3a40679fab8,31,31),(0x9d2f9ab2a64b9256afc54,31,36),(0x3a40f3ed40d589d2d97a0,31,45),(0x11362c43cff41ffddb158a,31,47),(0x13d01a062210c0d1f48ac6,31,53),(0xad10cd9fe97382d4771c,31,55),(0xc00ac4027421274acf10,32,43),(0x4ed6aa3fcc040b993b1a8,32,49),(0xb276adf3cdef80d19400e,32,50),(0x1f0d19e879d7eb505ce9b2,32,54),(0x179f55fc8ad0de4d38afa,35,40),(0x45f5d1318256d0ab107a,35,43),(0x76d96216f869abb4bb9d98,35,45),(0xac64306b4ee7b11952696e,35,48),(0x8f342a0e608aaf60b1e15c,35,53),(0x8c272090ec4673f2947c,38,47),(0x735ecab8b1f9f095d8e0,38,49),(0x46a446ae961b472f6dda,38,51),(0x1d3b726937bbf7b65688,40,54),(0x4f1535924da151379305,40,56),(0x19daffb30c979c8cca70,41,43),(0x184868f7f2087611330,42,43),(0x7cee73edd1d018b68cdf,42,51),(0x4b4e814dc7e91dc00d4b,42,55),(0xd6ecc6f2bfc4167462a,43,43),(0x11f5f32e07709e57b3c7c,43,53),(0x129f98aa59ac68b71bf3c1,45,47),(0x39603cd282e23a87e30ba,45,55),(0x19052a8c6637b9c4be5b09,47,53),(0x928aa384b261b6b5d226,48,56),(0x12f8d26ffe43ad3eadcb38,49,49),(0x181b20ebdfac3341e97740,50,52),(0x23656e42b295c93e8bb0a8,53,55),(0x4376c38367af8f200fe93,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3763 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3763

namespace W113Vega13.C08.N3764
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3764
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3764.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x300d3,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013302]⟩,⟨2,31153,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x2a0d2,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x326a3,0x1201110000,[.raw 2 0x3f7d5ff 27 0x132020f380f3605350a310530012b041f081802140810060e1917]⟩,⟨2,0x2b759,0x1101210000,[.raw 2 0x3f5ddff 34 0x1320232361935192f0c2b02280390230a203c1f141a3c161e1201aa10500e03c21b]⟩,⟨2,20275,0x20110101100,[.raw 2 0x3fd775f 8 0x13302012e020c04]⟩,⟨2,19588,0x110201000011,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,10332,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,60610,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013802]⟩,⟨2,71775,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13702013002]⟩,⟨2,32697,0x110110201100,[.raw 2 0x35d7f5f 40 0x133020b0401a53801af3701b93602d4320a2e072b02d423461942160e1506133c0e02de0c04a61b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3764.length) := [(1120,0,0),(2087,0,1),(2271,0,2),(2203,0,3),(2264,0,4),(2052,0,5),(2367,0,6),(2317,0,7),(2151,0,8),(2297,0,9),(2325,0,10),(2224,0,11),(2057,0,12),(845,1,1),(2634,1,2),(2369,1,3),(2544,1,4),(1889,1,5),(2722,1,6),(2310,1,7),(2310,1,8),(2322,1,9),(2138,1,10),(2487,1,11),(2126,1,12),(966,2,2),(2170,2,3),(1982,2,4),(2520,2,5),(1871,2,6),(2129,2,7),(2246,2,8),(2141,2,9),(2219,2,10),(2088,2,11),(2381,2,12),(1138,3,3),(2120,3,4),(2347,3,5),(2082,3,6),(2180,3,7),(2259,3,8),(2168,3,9),(2166,3,10),(2160,3,11),(2282,3,12),(0x1a0db1,3,50),(942,4,4),(2360,4,5),(1997,4,6),(2236,4,7),(2092,4,8),(2266,4,9),(2385,4,10),(2063,4,11),(2206,4,12),(1016,5,5),(2577,5,6),(2280,5,7),(2300,5,8),(2281,5,9),(2206,5,10),(2400,5,11),(2150,5,12),(882,6,6),(2125,6,7),(2164,6,8),(2139,6,9),(2242,6,10),(2041,6,11),(2433,6,12),(0xd993d,6,24),(0x879ec,6,53),(1089,7,7),(2254,7,8),(2192,7,9),(2179,7,10),(2192,7,11),(2288,7,12),(1118,8,8),(2223,8,9),(2229,8,10),(2227,8,11),(2320,8,12),(1112,9,9),(2181,9,10),(2212,9,11),(2290,9,12),(0x28a86,9,14),(1071,10,10),(2235,10,11),(2217,10,12),(1074,11,11),(2368,11,12),(0x21304e,11,47),(1122,12,12),(0x43aa8,12,52),(0x188483,12,54),(0x753de,12,55),(88238,13,24),(25447,13,43),(7544,13,51),(57068,13,54),(54909,14,20),(13370,14,22),(0x359ed,14,25),(67699,14,26),(6187,14,38),(5229,14,41),(0xc27cb,14,46),(0x75ecc,14,50),(22412,14,52),(0x70f9c,14,54),(0x57d8d,14,55),(8780,15,43),(20962,16,31),(0xd1c19,16,35),(11621,16,43),(0x39965,16,47),(14630,17,43),(8551,18,43),(0x325a6,18,55),(16951,19,43),(0x675ee,20,35),(0x4f81c,22,55),(0x18ebb,24,25),(0x233f99,24,35),(0x30d9d,24,47),(0x20df5,24,50),(28314,24,52),(0x5ff6f,24,54),(0xef240,24,55),(0x51c0c,25,51),(28269,25,53),(0x744fd,25,55),(8403,26,43),(15600,28,43),(21946,29,35),(998,30,43),(0x3b2aa,30,53),(0x4062d,30,56),(0x25072,31,31),(0x19457,31,47),(0x3165a,32,45),(10359,33,43),(24331,33,47),(27541,34,43),(0x1d18b,35,43),(0x3e3c65,35,48),(0x26b70b,35,53),(0x25356f,35,54),(0x17b761,35,56),(4446,38,50),(7481,38,54),(0xd6f06,46,47),(0x45bca,46,54),(0x55f62,47,53),(0x8438b,47,55),(0x57d90,48,55),(0x18c12c,50,50),(0x1a2a22,50,52),(0x20c4e8,50,54),(0x9f895,52,53),(0x1da355,52,54),(0x1f735a,53,55),(0xe2ace,54,54),(0xfcc45,54,55),(0x1b58ee,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(15551,![0,1,1,-2,0,1,-1,2,1,-2,-4,4,-1]),(827,![13,40,-28,-9,-21,23,-35,-7,-7,-6,3,-15,13]),(0x1d00e,![1,0,0,2,0,-2,-1,2,2,-4,1,1,3])]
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
theorem conclusion : AffineWireTree.Solves t3764 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3764

namespace W113Vega13.C08.N3767
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3767
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3767.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6d9395c936a3e318a1fa,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380136013306013002]⟩,⟨2,0x4aee49987cfbb6dd5a14,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x31854c3107152cb3535e,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013302]⟩,⟨2,0x117087775c0637cb642e,0x1101001210011,[.raw 2 0x177ddf5 25 0xa3819360a2e50230220021a04191813060e020d5f15013302]⟩,⟨2,0x77f34da3f7890d0d56de,0x1101210000,[.raw 2 0x3f5ddff 34 0x1320232361935192f0c2b02280390230a203c1f141a3c161e1201aa10500e03c21b]⟩,⟨2,0x10480ed524d85487ad10,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x5b162ff6bd13fc3cfd6,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x197b0fa7d0395c2ced52,0x1001010121100,[.raw 2 0x1f7775f 8 0x13902012e022404]⟩,⟨2,0x152d80895512a3f28bc,0x20110101100,[.raw 2 0x3fd775f 8 0x13302012e020c04]⟩,⟨2,0x3bc60908a734bf34e05a,0x1001011210001,[.raw 2 0x1f75dfd 31 0x193919380196376431192f062b01266e1914171415281102de170135020104]⟩,⟨2,0x1d597bdb8c7808c2515c,0x1110010201111,[.raw 2 0x15f7f55 34 0x32361935192f0c2b02280390230a203c1f141a3c161e1201aa10500e03c21b013202]⟩,⟨2,0x17cd754b49d1beef4b90,0x1001020111100,[.raw 2 0x1f7f55f 8 0x139020130022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3767.length) := [(0x18a979337ad29a490fc54,1,22),(0xa517caaa125334f10d8,1,29),(0x304f82a4edb9eda038cc,1,41),(0x48d8705859f32e2db878,6,20),(0x13a6a3e050144f1470728,6,24),(0x7cebadffbc9d1145e94,6,42),(0x8faa9b6ac74e4472735f2,6,50),(0xa787d42c6607cf381eb4,12,17),(0x9ff9f0a578c9fbfc0490,12,21),(0x1782b1d46b1ae98c31d78,12,22),(0x7d025523552980db17e8,12,32),(0x932cb4349a44aa42cc28,13,53),(0x15b51ae1f766437fdb690,13,54),(0x11ad1290393ad5e18db8,14,14),(0x4d835e6ccfc91591678,14,22),(0x1e5f5ab11128c3e9dd84,14,26),(0x2950c509b1d76e5e0ac,14,42),(0xc72879969c46aec3cbc,14,43),(0xcfcf628307c85eae7b4,14,50),(0x2fb2583ce2a415bda796,14,53),(0x5d263c41d233f642290,14,55),(0x3b5e1178246b843cbdec,15,36),(0x121c5efda83c77eba5f0,15,54),(0x64bbd1c655bfdc6ca534,16,16),(0xadfc869ff565f7eb2840,16,36),(0xfede36b2e08b452d898,16,43),(0x11b7e440d64ad4d3578ac,16,53),(0x9f40de88758f826d030c,17,36),(0x636ba8dcf03c264f72,18,43),(0x8e002e6f5c3e0ba105a,19,43),(0x57440b0213366c8ec46c,19,54),(0x189f39006ee8f3ad01984,20,35),(0x17ee6bd933c54399465c,20,54),(0xd19767373f4adf4e4b4,21,54),(0xb9d61a38f0e497902a4,22,33),(0xa02721c7f823fc3ac2c,22,43),(0x5894aeb77812afc16866,22,54),(0x5266b51d469c381a4da6,22,56),(0x7844790f387b746d1132,22,57),(0x91b34ab59ac19fc19210,24,25),(0xc00d7df6d9f4bb37dea4,24,35),(0x16570a94170a73a30a48,24,36),(0x39131aa3c89a202689e0,25,31),(0x15958c63ff13a762408,25,33),(0x68fc98a9ae1054bbc8a2,25,54),(0xd88db19374e6d85dd358,26,36),(0xe12d66bd7e05fa5e4b86,26,54),(0x2ff48100449c2ac35c98,27,35),(0x7a9e774edba429bc2f4,29,35),(0x15cab2e096056a51452c,29,52),(0x144fce73ef7d638a0add8,30,53),(0xaf2e56479137d7b35274,30,55),(0x577d5853dfb8ffbc7a28,31,31),(0x63ea6f4e2dcf34a2548,32,36),(0x8e678f93d09ca37c3a6,32,43),(0xaced73da0d7e389a612a,32,50),(0x11b6e8b2bec986030f2a6,32,54),(0x4fe3b408d63a9836caec,33,50),(0x7c0a8d6f4103c84772e2,33,54),(0x41c38de2eaf788d0bfca,33,55),(0x436a89c436277360e88,35,42),(0x14645fa5871cc9f3b034,35,43),(0x17e080cd1f51ffc899b18,35,56),(0x1267d17ec052013279a3,38,54),(0x27cd31dc73d7300d099,40,43),(0xe4d41e26dd610f2192,41,54),(0x381c15ce8a6c1209e,42,43),(0x22f9ddbba55832587e7,42,57),(0x651430304d6188e8ab,43,43),(0x1429c47a489c2039b17,43,47),(0xdb856afb836662fcc47,43,53),(0xf4f5c2a586bfa9f4635,43,56),(0x6bab1e85f055e1e84d32,47,49),(0xef1d8d92a27d8cfcd3fa,47,56),(0xe6ccf42d24f1ea2f1cb,48,52),(0x1846a42159c241e7da52f,49,49),(0x7dc4e316ce0e60785a0e,50,52),(0x20e5a40cf0a6b0e704d44,52,55),(0x247afe4664cc978e5d931,53,57),(0x114bf8b91a8fab6acd57c,55,57)]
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
theorem conclusion : AffineWireTree.Solves t3767 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3767

namespace W113Vega13.C08.N3768
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3768.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x56da488b7225feafbe104,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380136013306013002]⟩,⟨2,0x39154afdd366375c3302c,0x11011020011,[.raw 2 0x3d75ff5 10 0x1340201380136013306]⟩,⟨2,0x5441282d49d0c202d5d8,0x1101001210001,[.raw 2 0x177ddfd 39 0x2d3903fe3803bd3703903601f532082b05c623121912165815018412080d02e80c07cf1b012702]⟩,⟨2,0x5624156bcd2be2b1f3290,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013302]⟩,⟨2,0x4f603a033ceb3c73b3b40,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x16619cb6d8059a93232f4,0x1201110000,[.raw 2 0x3f7d5ff 39 0x13202058a397d37058a3601af3502ac312f2b022801d21f02ca18018c1403901002980e099719]⟩,⟨2,0x56b544b9a4b7ce3565d8c,0x1001011210001,[.raw 2 0x1f75dfd 33 0x193802ac3701fa31192f0c2b02260a1a01e619141714156411058a170135020104]⟩,⟨2,0x2ec285053b7c2e041dbcc,0x1201111000,[.raw 2 0x3f7d57f 32 0x136013301320603db39152b012a0a210a1d01c8180a1701dc1001d20e048d13]⟩,⟨2,0x3480e6f806f79895ca614,0x110101001012,[.raw 2 0x35ddf77 28 0x1390136013306019638019637072b012a0126461a3c183c1502c511]⟩,⟨2,0x307b2567a7a0b248ea030,0x110201000011,[.raw 2 0x35fdff5 26 0x13902012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x151aefca9cfae27343c24,0x1100100211100,[.raw 2 0x17dfd5f 35 0x13801360133067d3964374b3419330196321930012b01296423321e3219641602de19]⟩,⟨2,0x2f9ee1a651f05d0bc5084,0x1001210111100,[.raw 2 0x1f7755f 26 0x12a01290128032614210a1f1e1a66180a140a13029815013902]⟩,⟨2,0x3041c434c1ae3aad98770,0x1110210001111,[.raw 2 0x15f7f55 39 0x58a397d37058a3601af3502ac312f2b022801d21f02ca18018c1403901002980e099719013202]⟩,⟨2,0x228d6e0396412f341c2d0,0x1021011010011,[.raw 2 0x1f75df5 8 0x134020c04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3768.length) := [(0xb9a3b8a65aba58f850578,1,22),(0xb5e3c4ce5bba45404150,1,40),(0x361cbcf5ed96dec8f68c,1,41),(0x13b75e619bb454e89f5ac,1,42),(0x46a02aedced87e4e4919c,1,57),(0xaafbff58ee502d7ffb730,6,17),(0x1308117db0b3fc5b440a00,6,22),(0x65e7cf42e738e8c2ff98,6,24),(0x198a4e40497fb24e6d4b0,12,32),(0x6c1fe650129d95b112f70,12,33),(0x46edefbca2bcc3735bf0,13,43),(0xaf7e160eaf4e4855b3bb2,13,54),(0x8d37dda4cb6c7f85ca74,13,57),(0x33aeab6d7cf87d237cd38,14,14),(0x5ccd020ff8f0ab6041c18,14,21),(0x6fa04976677846a54cc48,14,25),(0x40b62ce39a42cc6a5fd0,14,27),(0x24b66f0793d67c79e3268,14,32),(0x89b194440e33293aa718,14,33),(0x5251a015d20e3b56afc,14,38),(0x12580b721fde387bb874c,14,43),(0x175243d3e148e265667630,14,50),(0xfbccfebeede9d1ecd378,16,16),(0x13a0f2dbaeff29c770bbc0,16,35),(0xae404c5fbf83f2a66607c,17,54),(0x2f9f794c37fd7b5001d20,17,56),(0x446b3fb2541b5c46c130,18,43),(0x8ef267d76398599a061c,18,56),(0x54b09c4d400d4147c2f0,19,43),(0x6357d78c1cf774795d4c8,20,25),(0x54eaa9cc7898b3759cb2c,20,54),(0xb2863f84679db334d504,21,43),(0x786bd72fcb9447d7d0178,21,54),(0x4d3d606115d95d65acd84,21,56),(0x355054ce655e7ce7ff368,22,25),(0x8fe698d892f3ea52146d0,22,47),(0x117987d64654c643191c4c,22,52),(0x321bab4f63084bb9cef3c,22,56),(0x56b092545f7f2b1f87d90,24,25),(0xdf250a2d74af7fa4345d8,24,35),(0x5a1a38b3ca3d49c8238f0,24,50),(0x17220366b4984e55f5d780,24,55),(0x167be7f471ccb07e5ac90,25,26),(0xe13a043576bfd4e31c18,25,33),(0x7291c76228355780061a4,25,53),(0xd27d931063ff113a71d52,25,54),(0x2092d47c1a51b08481868,26,49),(0xe87e854f286b9b5e18b0e,29,54),(0xe834da9cfd620434050a0,30,53),(0x144595f3f4541c663650e8,30,55),(0x1ad39cfe6660762fc9697c,30,57),(0x2b4931708e3001136c848,31,31),(0x3f285a6b32ac9dba66d28,31,51),(0x3920e919df61d4dde3080,31,55),(0x16d2bf8eb0c0c0f0691d4c,32,50),(0x72ee0e9411377cf3a5124,32,53),(0x72e45b91fafe8bdc735e0,33,54),(0x10a432f33415cd031ab04,33,55),(0x11e7b83270c3cee0c8d44,35,43),(0x722e35f63100b18c43a94,35,56),(0x54bfbf4b519710d3bf36,38,50),(0x2c597073cbdb889eebfc7,38,54),(0x1417fe9844c9c9da31bc,40,43),(0xe6eefb10de285371c7c,43,43),(0x117af8bc137219f4b5822,43,46),(0x3d01bcac6e92d08d30d52,43,47),(0xf8855d66605a9edbd3f0,43,55),(0x113be7ac37a7b638f18c0,43,57),(0x1393b675e1ed40de4f0e86,46,52),(0x4c26e8d83c3fed741831e,47,54),(0xd9ddbe568079371741f04,47,56),(0x2989df4e8da23bf21a114a,49,49),(0x415e16204d8eadfbe30246,50,50),(0x24694cb9e45e837978a09a,50,52),(0x11a48cd7d63c8c53c4b343,50,54),(0x26ecbbe76c7fc1aa39ab48,52,55),(0x231b421bbd7b720b16f826,52,57),(0x645e32b79c9bf7244aa6e,53,56)]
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
theorem conclusion : AffineWireTree.Solves t3768 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3768

namespace W113Vega13.C08.N3771
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3771
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3771.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2c5f424e488df2ea30,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xcafdd3d853dc1926c,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013302]⟩,⟨2,0x1222cd6f7638b95b70,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x634f23c75e027fa7e4,0x1101210000,[.raw 2 0x3f5ddff 34 0x1320232361935192f0c2b02280390230a203c1f141a3c161e1201aa10500e03c21b]⟩,⟨2,0x21e97c4310bbe63980,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x6937943a43f3529a80,0x120100111100,[.raw 2 0x37df55f 23 0x1e35192e012b0c20021d021a0a180a10020f3c13013902]⟩,⟨2,0x2f5c3ed2de6701d474,0x1001011210001,[.raw 2 0x1f75dfd 27 0x193a0196377d31062b012678190a150a12321102c5130135020104]⟩,⟨2,0x291812a52dc8e3a99c,0x1000210111100,[.raw 2 0x1ff755f 12 0x13a0201390135012d020108]⟩,⟨2,0x249201c69a7479d0,0x1000110121100,[.raw 2 0x1fd775f 6 0x13a02012e02]⟩,⟨2,0x5ab99e305eac3b4a0,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,0x46ba8ff85d5bcd3934,0x1021011010011,[.raw 2 0x1f75df5 23 0x3239012b02210a2002190a1802140c0d28013713013502]⟩,⟨2,0x1caa6b2507d43a5894,0x1110010201111,[.raw 2 0x15f7f55 34 0x32361935192f0c2b02280390230a203c1f141a3c161e1201aa10500e03c21b013202]⟩,⟨2,0x1982c788d58a654374,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0x2000e8a7127c19ac,0x1000120111110,[.raw 2 0x1fdf557 8 0x13a020104013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3771.length) := [(0x8a40624e55dc42fd30,1,18),(0x95df0daa1700773a0,1,22),(0xa5be501e4c1129db98,1,25),(0x394cbecadb5ba9c6d0,1,26),(0x42bb8b19f7e9e4dc0,1,42),(0xc293ca260726d8f38c,1,47),(0x4e1b4c1c6bed09c290,2,21),(0x1ac5f826c458bfc16c,2,42),(0x147a5279193770cf790,6,45),(0x59c53393d162bb6ae,13,43),(0x7eebb0c4088ebb77ec,13,53),(0x18c012e24feb8d4ccc,14,14),(0x21afb7212eff7bf598,14,22),(0xea5d526a945b53738,14,31),(0x3b075a514b0565e82,14,43),(0x128cb10dfc60c851b0c,14,45),(0x11dcc428a2d7656a030,14,50),(0x81238658734d014cdc,14,53),(0x21aef337fed4429356,14,54),(0xb1a878551af7ab8c92,14,56),(0x6da7aad20a6061b9d8,14,57),(0x6c92340a557a219a2,15,43),(0x68e9628a0d437d34f0,16,16),(0x28efa18a09a26e54e8,16,36),(0xac4ab2da6e5b76304,16,43),(0x4de6e33132c98df94,17,43),(0x36b8c0447343eaa380,17,50),(0x7ed888fa607f37dd8a,17,54),(0xdb7b8f13a4a416eb6,17,56),(0xb39055206380b107e,18,43),(0x6fc8de7ff4d48ef8c,19,43),(0x1bc3009757f3645d18,20,36),(0x3ef411ae7056a7d35c,20,58),(0x18c2e683019775ff20,21,24),(0x2410748b9d26880296,21,54),(0x2663871558112676d8,24,25),(0x2044ae7c00d68ce56d0,24,35),(0x77c1beb860efc5f228,24,47),(0x1286429c48928256d5e,24,49),(0x5b5002ba0b7ecf67e,24,56),(0x59e36e000f3a1dff66,24,57),(0x1b691b0bd17ba7c98c,25,45),(0x8194d205e78093de46,25,54),(0x18c128323cb098cb20,26,26),(0x3de2e47d97b97dfbd0,26,46),(0x6513b41d57205f2316,26,54),(0x888d7f98d48bb5a692,27,54),(0xa3bcb9da4abc18bca,28,43),(0x53c2342bc79df1deea,28,54),(0xdf45b32dc2845a8938,29,54),(0x228620726c7ea4045f4,30,53),(0x192db982a3b030f24c,31,31),(0xbed9f10dbd29add0,31,38),(0xc91a65c91bbeda4034,31,50),(0x544016520f549aa258,31,55),(0x1d012e1b6e3952cc7c,31,57),(0x385cd6298f6554980c,31,58),(0x321951299465fcb6c,32,43),(0x128a8c68422eb9d0208,32,50),(0x6e36658d69c5d88800,32,53),(0x3668c29b694519e3fc,33,50),(0x750a7dc7867cfa31fc,33,54),(0x34f34443f5781eb9a,35,43),(0x1099159ec949288d9e4,35,45),(0x108d7a4602af9bcaa34,35,53),(0x580c6b7e97aafdc77c,36,36),(0xa819ea44854d5b4a78,36,57),(0x283783673176b17e6f,38,54),(0x2fdc85332f584cc4,43,43),(0x1174ac0396d60977ff,43,53),(0xbc006817b38b93abe,43,55),(0x352662205c12d8f56e8,45,58),(0x3b5abd9ac29b0a9477c,50,50),(0x1fe417fe839bd592699,50,56),(0xc700f87add71940194,52,53),(0x2bd3d6520198c52e04,54,56),(0x77aee36dd759ef5666,56,56),(0x9b629f70a4c77f97c3,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3771 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3771

namespace W113Vega13.C08.N3772
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3772
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3772.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xb88bb919a758f2c43d6fc,0x1001011210001,[.raw 2 0x1f75dfd 31 0x293370293310d2b012a0226322301f01914176e110a0e058a150135020104]⟩,⟨2,0x887648390e3a7cb3b9d19e,0x110201000011,[.raw 2 0x35fdff5 26 0x13a022404012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x8db05bdccd8c340bdc860,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x144a2dce4385133f0a7a9c,0x2101111000,[.raw 2 0x3fdd57f 32 0x136013301320603f43a1935152b0128141d141a01d21801dc1001f00e04bf13]⟩,⟨2,0x1efda94a5d3c4a76e5966e,0x1101001210001,[.raw 2 0x177ddfd 30 0x3f43a03f42f152b0a2a012904a62301c8180a120a116e0e04a615012702]⟩,⟨2,0x37483be6e140f83f3d986,0x1201110000,[.raw 2 0x3f7d5ff 29 0x132020a3a053905360535052d012b081f061802140a10020e1e0c1919]⟩,⟨2,0x70940e9486d75a8c80b0be,0x120100111100,[.raw 2 0x37df55f 23 0x1e35192e012b0c20021d021a0a180a10020f3c13013902]⟩,⟨2,0x262899f1ffc987c03da9c8,0x1021011000011,[.raw 2 0x1f75ff5 23 0x139021e35192e012b0c20021d021a0a180a10020f3c13]⟩,⟨2,0x10115f918aa5191d8945ea,0x112001000011,[.raw 2 0x35fdff5 24 0x13a02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x2531f617d50adab517cada,0x1001210110100,[.raw 2 0x1f775df 35 0x1fa320b2b012a0a200a1d0a190182186e106e0e02ac13013a0138013601350424020b]⟩,⟨2,0x4fc788938ed9f73b8243c,0x1001010111102,[.raw 2 0x1f7755f 32 0x3a93703a931132b012a03260a1f02f21a0a160a1201aa11079d15013a022404]⟩,⟨2,0x107d400dbd8fb02fc0bc66,0x110101001012,[.raw 2 0x35ddf77 30 0x13a0138013601350424020b0d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x2af5320b8e37e0b2e34b88,0x1002110111100,[.raw 2 0x1fd755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013a02]⟩,⟨2,0x1b50fd36ab5d86ace526f4,0x1112010000111,[.raw 2 0x15f7fd5 32 0x3f43a1935152b0128141d141a01d21801dc1001f00e04bf1301360133013206]⟩,⟨2,0x1adfbcc8d09c5ae0744334,0x1110010201111,[.raw 2 0x15f7f55 34 0x32361935192f0c2b02280390230a203c1f141a3c161e1201aa10500e03c21b013202]⟩,⟨2,0x3f8ca6cefc16aad69fb50c,0x1001010210011,[.raw 2 0x1f77df5 23 0x1963a062b01290a1a3c193c183c1001af0f0135020604]⟩,⟨2,0x1ccbd2cfaf379d5a7b42ce,0x21011010011,[.raw 2 0x3f75df5 8 0x134020135020c04]⟩,⟨2,0x2e3c9bc3b2e63e766239ba,0x1021011010011,[.raw 2 0x1f75df5 23 0x3239012b02210a2002190a1802140c0d28013713013502]⟩,⟨2,0x190592e35febe0a3cae5e0,0x1100201111000,[.raw 2 0x17fd57f 21 0x12f02283a012b14272824021b10180214080e1911]⟩,⟨2,0x525bdd9242b2e22332fdc,0x1100101211000,[.raw 2 0x17ddd7f 27 0x12f02323a37333232052e022b32276e22021b161a0215280e6e17]⟩,⟨2,0x5a265b688b1e00325707e,0x110210001111,[.raw 2 0x35f7f55 31 0x553a053705360535042b2a1f041d021b021a261802162a106e190132020c04]⟩,⟨2,0x8435733287691f73b1692,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0xe6257a79ff8e86370c91c,0x20110101110,[.raw 2 0x3fd7757 13 0x12702193a012b0126320c1909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3772.length) := [(0x2abea43556572c3b8a6448,1,42),(0x152bff9dabcfdc7baf850,13,22),(0x8c6b3e5eb90ae627029192,13,53),(0x9f7a886e00155599e40966,13,54),(0x17d06a3b4731bbba7373aec,13,58),(0x4b6f9415373863d5be90a8,14,14),(0x2177d26760528897b013dc,14,31),(0x25e404d618515e9f3b4b0,14,40),(0x6a67b426197e871462ebe,14,42),(0x3c21eb61269509514a5a4,14,43),(0x26990fdb614176bc1ad328,14,55),(0x5adc132b2460785f68516,15,43),(0x583d1e439aa9d98b4b9df8,16,16),(0x21f5319f68c714554c206c,16,22),(0x155e5cf1e7d30dfedcc88,16,26),(0x1e84cd06ae04cbc4fb055e,16,43),(0xf02e58fb87acaf0d2826c,17,32),(0x830591fea2bca472969bf2,17,47),(0x6d49594b21efad97a649e,18,43),(0x20d0a3fbd901b9f6ae9932,18,52),(0x312cfdd41b420bc112412,19,43),(0xfe37d2d73c085b6896530,20,25),(0x2fa2d589c28b1a13e092a8,20,56),(0x22d94024fabf566db34a0a,20,57),(0x174cbcbb285b021843aafc,21,24),(0x3e8159943175121ac3ac,22,43),(0x6aa44fa842188e3d3cdac,23,56),(0x57e21ee03a3dc4ba5f33c4,24,35),(0x1571efeb9a8b592f9d2a54,24,38),(0x2fc91942f2c6e8b4fa414,24,40),(0x31b85f0df177a287544392,24,47),(0x3a71f4a280c572edfa5994,24,55),(0x51cbd638c71e180eaaa0b8,24,56),(0x27467c164b76bebe7992a0,25,26),(0x9c6e4cdb5a241daecfeb8,25,27),(0xb29739083d9dae1d23d16,25,45),(0x37d14837e1fae63a244470,25,53),(0x1e9a9ecc2cc159b949be3c,26,47),(0x41d5150e0975751cea107e,26,54),(0xaf9c65ccd48de466d544a,28,43),(0xcef0d6775a388b0182104,29,31),(0xc5ab8d97c98d88f9a3f0,29,32),(0x38723a72d1d353c872650,29,33),(0x5972e2c7583522ae9ed336,29,47),(0xdd12457aa9f5492fe7cc6,29,54),(0x2a513fa0fc802587130ba2,29,56),(0xf81dcc656007648b535f8,30,33),(0x108c60815d5405a8c52be,30,42),(0x294a3a89a66651800ee8ec6,30,53),(0xe43771ea3622b815ca19e6,30,58),(0x6063a0fe8baab29af11df0,31,56),(0xeb6701efc1c328aaa999c,32,33),(0xc184edc3ccf6053c15a70,32,43),(0x1f52a370bca5bb9c84b102,32,50),(0x174a3dd4f89559de6cb44,33,33),(0xd4d927a868282c59e46440,33,47),(0xacc606545a631127ec33e4,33,58),(0x69020cbf8338b97bc850a,36,42),(0xc780b6323421fc3e037bb,38,47),(0x14f453194da1643e9dae43,38,53),(0x37c57e7b2db5d16c71341,38,56),(0x1d11ca0149f09af51f850,40,56),(0x8216dd4c45ed897a4a778,41,54),(0x9586b8c863c81e3aa284c,41,56),(0x3b32e576e6cf61546935,42,43),(0x1679672627a531f009fbf,43,43),(0x2d0dee0ee08c958e0df16,43,53),(0x28c16af21d1ec937d6c715,43,58),(0x188f1c8887c6adac15e3bde,50,50)]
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
theorem conclusion : AffineWireTree.Solves t3772 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3772

namespace W113Vega13.C08.N3773
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3773
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3773.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,73769,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x5b3df,0x200100111100,[.raw 2 0x3fdf55f 8 0x139020130020c04]⟩,⟨2,0x3f1e8,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013302]⟩,⟨2,9553,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,87181,0x211011000011,[.raw 2 0x3d75ff5 8 0x130020139020c04]⟩,⟨2,35001,0x1101210000,[.raw 2 0x3f5ddff 34 0x1320219393236192f0c2b02280390230a203c1f0a1a46161e1201aa10500e03c21b]⟩,⟨2,0x1e52a,0x1001011210001,[.raw 2 0x1f75dfd 33 0x2ac37029331192f0d2b012a02260a1a01f0190a170a156e11058a170135020104]⟩,⟨2,38031,0x1110010201111,[.raw 2 0x15f7f55 34 0x19393236192f0c2b02280390230a203c1f0a1a46161e1201aa10500e03c21b013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3773.length) := [(2746,0,0),(6157,0,1),(6157,0,2),(5608,0,3),(5567,0,4),(5556,0,5),(5613,0,6),(5526,0,7),(5546,0,8),(5530,0,9),(5437,0,10),(5427,0,11),(5570,0,12),(2461,1,1),(5408,1,2),(5401,1,3),(6129,1,4),(5297,1,5),(5933,1,6),(5855,1,7),(5724,1,8),(5713,1,9),(5276,1,10),(5849,1,11),(0x838c03,1,12),(0x8e234,1,14),(0x45f6f,1,22),(0x11fd1a,1,25),(0x481d02,1,36),(5557,1,42),(0x137d97,1,45),(0xdbba0,1,50),(0x51e6a9,1,53),(0x126246,1,54),(0x185459,1,56),(2747,2,2),(5659,2,3),(6002,2,4),(5707,2,5),(5578,2,6),(5674,2,7),(5489,2,8),(5502,2,9),(5510,2,10),(5668,2,11),(5560,2,12),(22156,2,22),(0x5c9b1,2,25),(2704,3,3),(5477,3,4),(5485,3,5),(6121,3,6),(5580,3,7),(6019,3,8),(6033,3,9),(5720,3,10),(5578,3,11),(5755,3,12),(2783,4,4),(5484,4,5),(5618,4,6),(5576,4,7),(5514,4,8),(5511,4,9),(5499,4,10),(5631,4,11),(5469,4,12),(2757,5,5),(6103,5,6),(5713,5,7),(6026,5,8),(6020,5,9),(5614,5,10),(5666,5,11),(5698,5,12),(2645,6,6),(5669,6,7),(5411,6,8),(5415,6,9),(5882,6,10),(5684,6,11),(5835,6,12),(0x4f9b0,6,22),(0x164f9a,6,34),(0x32b189,6,45),(0x3bf664,6,50),(0x50a93f,6,53),(0xdef37,6,56),(2626,7,7),(5978,7,8),(5980,7,9),(6048,7,10),(5170,7,11),(6056,7,12),(2713,8,8),(5471,8,9),(5776,8,10),(6048,8,11),(5679,8,12),(2712,9,9),(5770,9,10),(6046,9,11),(5690,9,12),(2791,10,10),(6076,10,11),(5570,10,12),(2529,11,11),(6110,11,12),(0x8b8430,12,12),(0x2849f,12,14),(0xc97e0,12,24),(0x20e33,12,43),(0x1dc364,12,50),(0x3c655b,12,54),(0xce528,13,36),(8279,13,43),(77375,13,54),(0x1e248,13,56),(0x53a0c,14,14),(0x1e86f,14,29),(0x157f22,14,36),(30557,14,43),(42994,14,45),(0x2d90b,14,50),(0x9c972,14,54),(0xfa8e4,14,56),(0x59384,16,36),(4008,18,43),(12034,20,43),(994,21,43),(6606,22,43),(21343,23,43),(62475,24,25),(0x64992,24,36),(50063,24,42),(0x56183,24,50),(0x6650d,24,53),(0x15ae91,24,54),(0xd0112,24,56),(0x40232,25,33),(0x2622f,25,50),(0x2111a,25,56),(0x31088,29,36),(6565,29,43),(0x2a8e8,29,54),(0x81398,30,56),(0x5d100,31,36),(0x2daac,33,34),(0x9940c,33,36),(0xc21b1,33,53),(0x794a9,33,54),(0x58515,33,55),(0x2982e8,35,57),(0x5df1b,36,52),(0x15ac6d,36,56),(0x40e625,36,57),(3603,40,43),(35936,43,50),(28357,43,54),(5737,43,56),(0x17b5ee,46,54),(0xc721b,47,56),(0x2d331,50,50),(0x986cf,50,52),(0x9bb88,50,54),(0xc77ec,52,54),(0x6d2b6,54,54),(0x8b4e2,56,56),(0x4c131,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(742,![25,-2,40,15,-19,23,25,-8,-11,-11,-31,-20,0]),(392,![2,-7,-8,20,-3,13,-11,33,-25,-25,-13,40,-18]),(14,![0,40,-2,23,5,28,-38,-19,-19,-19,23,-18,17])]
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
theorem conclusion : AffineWireTree.Solves t3773 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3773

namespace W113Vega13.C08.N3777
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3777
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3777.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x274a9,0x1000102111100,[.raw 2 0x1fdf55f 8 0x137020304013002]⟩,⟨2,52289,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13302012d0223020c020108]⟩,⟨2,0x1f124,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013002]⟩,⟨2,37989,0x20110101100,[.raw 2 0x3fd775f 8 0x13302012e020c04]⟩,⟨2,0x369c2,0x1101210000,[.raw 2 0x3f5ddff 29 0x1320219350a30232f032b5023101f0a1a141606122410140e060d7319]⟩,⟨2,75961,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,576,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013302]⟩,⟨2,37299,0x1101001211011,[.raw 2 0x177dd75 14 0x12d0223020c020302010a013602]⟩,⟨2,80474,0x1101211000,[.raw 2 0x3f5dd7f 33 0x132020304492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea117]⟩,⟨2,25965,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x22927,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013302]⟩,⟨2,33536,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013802]⟩,⟨2,2415,0x111021000011,[.raw 2 0x357dff5 8 0x130020138022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3777.length) := [(12195,0,0),(25822,0,1),(25710,0,2),(25631,0,3),(24608,0,4),(25534,0,5),(25822,0,6),(25568,0,7),(25741,0,8),(25809,0,9),(25678,0,10),(25717,0,11),(25557,0,12),(12500,1,1),(25502,1,2),(25352,1,3),(25546,1,4),(25478,1,5),(24972,1,6),(25574,1,7),(25207,1,8),(25077,1,9),(25604,1,10),(25207,1,11),(25521,1,12),(0x1788d8,1,47),(12667,2,2),(25337,2,3),(25784,2,4),(25207,2,5),(25788,2,6),(25002,2,7),(25480,2,8),(25603,2,9),(25018,2,10),(25601,2,11),(25231,2,12),(12686,3,3),(25553,3,4),(25379,3,5),(25431,3,6),(25377,3,7),(25359,3,8),(25388,3,9),(25353,3,10),(25402,3,11),(25363,3,12),(0x732c5,3,28),(0x4f481,3,29),(0x589a8,3,32),(35582,3,38),(83862,3,43),(0x32d7d3,3,45),(0x66b5a,3,50),(0x52917,3,53),(0x287115,3,55),(12277,4,4),(25611,4,5),(25322,4,6),(25856,4,7),(25408,4,8),(25585,4,9),(25968,4,10),(25495,4,11),(25674,4,12),(12671,5,5),(25626,5,6),(25301,5,7),(25491,5,8),(25418,5,9),(25241,5,10),(25492,5,11),(25301,5,12),(12302,6,6),(25778,6,7),(24999,6,8),(25073,6,9),(25798,6,10),(25033,6,11),(25685,6,12),(12571,7,7),(25634,7,8),(25373,7,9),(25104,7,10),(25633,7,11),(25219,7,12),(12566,8,8),(25249,8,9),(25608,8,10),(25195,8,11),(25530,8,12),(12639,9,9),(25467,9,10),(25306,9,11),(25524,9,12),(12497,10,10),(25519,10,11),(25139,10,12),(12519,11,11),(25496,11,12),(34477,11,43),(12639,12,12),(0x126bdd,12,14),(0x1a2ab6,12,35),(90502,12,43),(0x190adc,12,46),(0x285700,12,56),(0x6e1c98,12,57),(24894,13,43),(2015,13,45),(0x6bd31,13,47),(83199,13,50),(58834,14,22),(0x32bc8,14,34),(0x5c3e4,14,45),(78638,16,31),(29640,16,43),(0x2f1ab,16,47),(0x23a4e,16,53),(22866,18,43),(16980,19,43),(0x5b545,22,56),(0x7eb6d,22,57),(33048,24,31),(0xbf199,24,35),(27492,24,43),(0x7c968,24,47),(0x57078,24,57),(0x1e5fb,25,46),(0x62c62,25,57),(0x1be07,26,35),(72446,26,57),(2865,29,43),(6361,31,43),(90857,31,47),(0x281d1,31,50),(38696,31,53),(0x79288,31,57),(0x2a357,32,45),(7608,33,43),(87346,33,45),(92959,34,35),(0x279bb7,35,45),(0x23cb53,35,53),(33934,36,43),(0x19fc2,36,51),(0x44873c,36,53),(88970,36,57),(910,43,43),(0x536a8,45,46),(0x190403,45,55),(0x22928,47,47),(0x8cedd,47,56),(0x28197,47,57),(88540,49,53),(0x24b32,49,57),(0x6f9c5,50,52),(0x1908c3,50,55),(11899,51,51),(67376,51,53),(0x60c22,53,56),(0x1d211b,53,57),(87406,54,54),(0x53bd7,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68444,![1,0,1,0,-1,1,-1,3,1,-1,-4,2,-2]),(651,![13,-10,40,0,-9,-8,5,-23,-9,24,-13,4,6]),(754,![13,40,-16,0,-5,25,-30,-21,-33,13,7,35,8]),(1638,![10,-24,21,0,-17,11,-40,24,-22,-16,27,-20,15]),(535,![2,28,1,0,0,1,1,20,-14,30,-10,-40,-12])]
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
theorem conclusion : AffineWireTree.Solves t3777 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3777

namespace W113Vega13.C08.N3780
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3780
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3780.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1232c6719c1cc43a47160,0x1201110000,[.raw 2 0x3f7d5ff 25 0x13202079d3b182b0d2a01280a21781f0a1a78167812079d13]⟩,⟨2,0x209f794db7cbf434aa4a0,0x1101210000,[.raw 2 0x3f5ddff 29 0x132020f350f2f032b6423101f061a10160a122810140e060d14037319]⟩,⟨2,0x8aaa5821e92d28b00840,0x1201111000,[.raw 2 0x3f7d57f 13 0x132020304193b012b012a1907]⟩,⟨2,0x7e670c29d2af81b20e70,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1883c5517340a268485f0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013002]⟩,⟨2,0xa34ea5dadcf8b13a6020,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013802]⟩,⟨2,0xc9018eb974705e8b9560,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x304c9b8328c407fcd750,0x1000102111100,[.raw 2 0x1fdf55f 8 0x137020304013002]⟩,⟨2,0x7b1cb3eb85763eca410,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013302]⟩,⟨2,0x12d4485e6dab828b2b20,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13a0224040130020304]⟩,⟨2,0x124acab32fa8e12d6b50,0x1110010021111,[.raw 2 0x15f7f55 23 0xa3b0a38012b0a2304210610040e040d14031913013202]⟩,⟨2,0xcc96f1c8bd72c1553b50,0x1110210001111,[.raw 2 0x15f7f55 25 0x79d3b182b0d2a01280a21781f0a1a78167812079d13013202]⟩,⟨2,0x229398aed44640717c0,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013502]⟩,⟨2,0x11a8ae6dc998a2848b10,0x1021011010011,[.raw 2 0x1f75df5 8 0x134020c04013502]⟩,⟨2,0x26f15257f36154eb9bd0,0x1001010120100,[.raw 2 0x1f777df 10 0x13a02012e0224020306]⟩,⟨2,0x3aa9e2911ecd9bed4010,0x1001010121100,[.raw 2 0x1f7775f 8 0x13802012e022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3780.length) := [(0x3c5f6161124434fc1ce40,1,16),(0x2bfd7bec929dba51181a0,1,18),(0x184bfee89acb1c05276a0,1,20),(0x23fdd0039a2f68bba8100,1,22),(0x1980605ec15296b985540,1,29),(0xea6dffdfe4d0953ee30,1,40),(0x2432936007252e3e3d9e0,3,17),(0x14b9023df332f96197b60,3,38),(0x26446dd3b2e619cceb70,3,41),(0x15f3292920b00d1ba8d0,3,42),(0x9edabe37719b4bd8d020,12,25),(0x8b46c38d2b7def9358b70,12,55),(0x25d3c226f36946feb2,13,43),(0xdb33c5db52a584fdbd8,14,43),(0x44051d64de43b46a850,14,55),(0x27cad196bc040d68db2,15,43),(0xb16facbb313304d4b2540,16,35),(0xd47418e80051d4bdd7c2,16,43),(0x5d8b304bc2a1dc2c4f750,16,53),(0x6f6308bc1a2776f77be70,16,59),(0x304dbfaadfc0a483833a0,18,35),(0x3c15b0ffc2bbfdbae1da,18,43),(0x7794a1c030eb12c202a80,19,35),(0xed4e05321a477b80c00,19,47),(0x1cbcd60e19e2cb79c2340,19,59),(0x3d4637cacb3723db00b40,20,35),(0xe034d0282cee6cfbf8c0,20,47),(0x35cea6c5044eb0e14970,20,50),(0x7a2ffd4a87e102664e660,22,35),(0x2354284728243efbeb60,22,43),(0xd554add1e7b8d35c18e0,22,58),(0x683e86b2b13497b3a1d40,22,59),(0x8dbb3555f2e85932f6a,23,43),(0x2c445454d87046762980,23,47),(0xa34a2d70ba68f6cb5b10,23,55),(0x11523ab889265aaafb260,24,35),(0x38a8b5305fd6ccd6c5760,24,47),(0x144adcb9c043682a5cef0,24,50),(0x84f730bc94af499d1420,24,55),(0xa98189b8dfea70980,25,25),(0xbc2aa0118dba6a796df0,25,49),(0x1e227ae112d3afef998a0,25,59),(0x10f167df051366f0f6a0,26,43),(0x1154562ec0215e46fd190,26,58),(0x2ce991acde5d9d3b573f0,29,47),(0x12b4d1fd971dc8acfb5c0,30,53),(0x17e67045fadeefbb865e0,30,59),(0x5998286e457207bb840,31,31),(0x143d8f9ef6d48ff3a4f0,31,47),(0x5cb86bc6d46ca58045c00,31,59),(0x3e979b97f83ea2d184d50,32,50),(0x3630e24f796f80964e5a,33,43),(0x15fb5d511ca1fbfabb70,33,47),(0x24a019b10effc3ffefa90,33,50),(0xaa8afe5b1689106f3170,33,55),(0x24083a5c7556e748be00,35,42),(0x151744cc5774a75aaf9f00,35,45),(0x3341194af8aa706bb0980,35,57),(0x960788ed0fa243c664670,36,39),(0x425675c1a84407a3663,40,43),(0x300b86fa1d5fb038e570,42,59),(0x4fbbeb24c44ba4a614f,43,43),(0x3047a4297c77a418ef6f,43,47),(0x2fefa965f8b83c2a226f,43,59),(0x11f92d3d47afb1ab5d768,44,53),(0x823beb9960c1004b04bb8,45,55),(0x150e859a467342c66b70,45,56),(0x5c1b1696a191eee082ec0,46,46),(0xfe697b1341cf59c539888,47,59),(0x3cf3472de26e6d5ccf2a0,50,50),(0x16ec8a40f52a23beacb0,50,51),(0x9ce1c12cfa7b846391d0,53,53),(0x26b9e44249c7d4637d2a8,54,54),(0x1ac7795d6d08f27c75e48,55,55),(0x969451424f163373257e0,55,59),(0x3a96856124866c4d92628,56,58)]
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
theorem conclusion : AffineWireTree.Solves t3780 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3780

namespace W113Vega13.C08.N3782
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3782
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3782.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xfda3693c2727e693b704e,0x1200100111100,[.raw 2 0x1fdf55f 12 0x13c013a0135020108013002]⟩,⟨2,0x4eb79bc93b9e2092230e8,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1756576e978b87c25a104a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013002]⟩,⟨2,0x83c98ef39b5046c818a8,0x1200100111110,[.raw 2 0x1fdf557 12 0x13c013a0135040108013902]⟩,⟨2,0x1ae332184019acb6b10c12,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0xfadbb853788038e8a5e20,0x1101211000,[.raw 2 0x3f5dd7f 33 0x132020304492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea117]⟩,⟨2,0x2be524b4ae88639455b56,0x1101001211001,[.raw 2 0x177dd7d 12 0x13c02230209060136020104]⟩,⟨2,0x39e2dcd2d5122e0c6aba0,0x20110101100,[.raw 2 0x3fd775f 8 0x13302012e020c04]⟩,⟨2,0xdacd84080d0bdf2cc5ae,0x1101021011001,[.raw 2 0x177dd7d 12 0x13c01380130060136020104]⟩,⟨2,0x2d931234451faf6dd9b98,0x1101021011011,[.raw 2 0x177dd75 12 0x13c01380130020108013602]⟩,⟨2,0x91fda9512025a3c87b26e,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013802]⟩,⟨2,0x1134381562f1ce49b9904,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0x298e75b264b0450d28fc0,0x211011000011,[.raw 2 0x3d75ff5 12 0x13002013c013a0135020108]⟩,⟨2,0x249f3c442f0612e22d49e,0x1001001211001,[.raw 2 0x1f7dd7d 14 0x13b020c0203060136020b020106]⟩,⟨2,0x628b1d86b5c859cbdb9ca,0x1001011210001,[.raw 2 0x1f75dfd 28 0x323932381937192f022b012a01281e190a170a150196150135020104]⟩,⟨2,0x344e9144f0b0f6ffdf7f0,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013502]⟩,⟨2,0x2cf12e869d90530d4081a,0x1001010121100,[.raw 2 0x1f7775f 8 0x13802012e022404]⟩,⟨2,0x35e8b2aa716fbecf7dc72,0x1001010121110,[.raw 2 0x1f77757 12 0x138020104013c0136012e06]⟩,⟨2,0x340c7e31214dee105d852,0x1110010201101,[.raw 2 0x15f7f5d 43 0x6b93c04bf3904d83804d83502de312b2b0c2a01280c8e23641f01be1602fc1001dc0e0c8e1b0132020104]⟩,⟨2,0x1d56a653b713ca76895f6,0x1110010201111,[.raw 2 0x15f7f55 31 0x143c1435032b018c230220141f0a1a14160c123210140e0a0d019119013202]⟩,⟨2,0x346d01b3a5d6770102e02,0x110121000001,[.raw 2 0x35ddffd 10 0x1390224040138020104]⟩,⟨2,0x31368c1d4fe361680f3aa,0x110121001011,[.raw 2 0x35ddf75 10 0x13c0130012706013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3782.length) := [(0x4e979cdd65e3819fe9ac8,1,17),(0x44eff8f40b9a760a2c6e40,1,18),(0x150a4bb89275ed2f5d9010,1,19),(0xe3cbd501f0c2007375398,3,41),(0x120dff946347a8d0b35650,12,43),(0xed6c08caa5f26303b2e40,13,53),(0x197cc3bdefde7ed125315a,13,60),(0x8e87f5eb3f6d8f888f408,14,14),(0x752c472082ad74763fdb8,14,19),(0x7b332589d68c95102bdc4,14,22),(0x1debbddb3f9a6971f2684,14,26),(0x4cbabd1ee52c9ee1d34f8a,14,59),(0x7474c3c07328852bed5e4,15,53),(0xd25180021596df0fdbf92,15,60),(0xd24deeb85630e721d4d18,16,16),(0x15e60a2e9672345f9b7f3c,16,35),(0x4783f22d679ac9b701cdfe,16,53),(0x864455a6def571c9f86c0,16,55),(0xe2bb3481fae40ad7cdbde,17,59),(0x17ee6bc335ed1b4115f2a2,17,60),(0x450c311ae853fd1d4503b4,18,35),(0x1fcc82bb2329409197534,19,35),(0x14a2d9d7884a71cf2e5c4e,19,55),(0xc688c7aca6cc0a0941e66,19,56),(0x389737b65806f945e467e4,20,35),(0x21bfc5821f94bceed9ce8,20,43),(0x380a07a6800732b964d42c,20,55),(0xbb0eb109589697b055a6c,20,60),(0xf8853cf37848c3e9f2d9c,22,55),(0x28eb4f43e7077bb32101b4,24,35),(0x3eee671b7dd34938656a8,24,55),(0x1782d236ab01c42aa0860e,26,56),(0x166ca7f99ddc229baf892e,26,60),(0x187a8251eff0d605605068,30,53),(0x9564c4dd3302ca041fd90,31,31),(0x1251e0779a297cb77a2d4a,31,45),(0x171a1596e85815a776608,31,50),(0x27e5a4c1e1d7c3b090259e,31,59),(0x797c540fd07bf6f23aec8,32,53),(0x2d226fa7eeb2f3383cb1ec,32,60),(0x9845d0aa54b4da3f5d968,33,45),(0x17b389c0c6507105ece68e,33,50),(0x185409aa9f6886265b3a22,33,59),(0x10524d3a451e0fc6a96c94,33,60),(0x197050bb308393c8ceaa22,34,43),(0x2678a03840227b99365bfc,34,55),(0x1bd2b807835d311813a92,35,41),(0x40aee2fffd392fb5c5367,38,59),(0x5073f1db50c55bfad38cc,38,60),(0x1b2854f6c494f6c7a43bb,43,46),(0x75c12b063af7d7c4fc6d9,43,47),(0x1829a61c8a778524b647c,43,50),(0x157481a72a300771c847b,43,53),(0x202553c7dd8eed8f524f,43,56),(0x49e81fd6ea71bc5111b01,43,57),(0x4e54bdd8eb9b21dfba8e9,43,59),(0x84fcb7516501fe1515f91,43,60),(0x1106dad20363bf2d60bb08,45,59),(0x76515fc6ff7ca875a58092,46,46),(0x12c42f7dc07a8cf0b6fcf6,47,47),(0x1cf362ae137eba475a72e7,49,53),(0xcaa1044fdfa3ddf6a80ac6,50,50),(0xf0fc044aa97938fef8679,50,59),(0x1f37029c118a99df843c21,51,51),(0x3294c030900436d502c38c,53,55),(0x9262d062cea5b25095c50,53,56),(0x4ecc0257636cb89a1d2904,55,60),(0x113c410494a68ecf8eae3c,56,59),(0x45ab6c9be2b5f980e36dc,58,58),(0x3fefbc87df716e4cefe113,58,59)]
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
theorem conclusion : AffineWireTree.Solves t3782 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3782

namespace W113Vega13.C08.N3784
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3784
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3784.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4a4d2853044b00b5072,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013302]⟩,⟨2,0x305203b9e096f658eb2,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13a0224040130020304]⟩,⟨2,0x2762d001faa8226eeb66,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013002]⟩,⟨2,0x150c3d5e30c7c82edf6e,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x205ef0bab2f30260a098,0x1101210000,[.raw 2 0x3f5ddff 33 0x13202323d32390535372f082b01c8231220281f141a2816121276103c0e02ac1b]⟩,⟨2,0x58ad21901eff0d4b9e6,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013802]⟩,⟨2,0x667d2749ef082d3c1a0,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x353cf985d53c1090242,0x1001010121100,[.raw 2 0x1f7775f 8 0x13802012e022404]⟩,⟨2,0x5c3871c2d8d84cb97a8,0x1001020111100,[.raw 2 0x1f7f55f 8 0x138020130022404]⟩,⟨2,0x7a8a7b4399ee6070a84,0x1001010210001,[.raw 2 0x1f77dfd 16 0x13d013a013902240801350206020106]⟩,⟨2,0x954532349c63dcffdf2,0x1001010211001,[.raw 2 0x1f77d7d 18 0x13d01390138022408013701350130020108]⟩,⟨2,0x10256759a34c3e71910,0x1101001211011,[.raw 2 0x177dd75 23 0x373d1e2f052e192c012b0c1e021a0212160e3c13013602]⟩,⟨2,0xaa84d66b1a888c0d2b6,0x1001001211001,[.raw 2 0x1f7dd7d 16 0x13d013901370203080136020b020106]⟩,⟨2,0x1c5d74a8b610e4c8be,0x111012001011,[.raw 2 0x3577f75 8 0x130020304013702]⟩,⟨2,0x77069177ddd964b8cf2,0x1100101211000,[.raw 2 0x17ddd7f 23 0x12f0202ac3c642c0d2b082a1e1f0a1e0a1b5a1603a911]⟩,⟨2,0x4d5fb27e440baeb50b6,0x1110010201111,[.raw 2 0x15f7f55 33 0x323d32390535372f082b01c8231220281f141a2816121276103c0e02ac1b013202]⟩,⟨2,0x9d46d212a26f1a57134,0x110121000011,[.raw 2 0x35ddff5 8 0x130022404013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3784.length) := [(0x6123a3de8a56887d35be,1,45),(0xbb64db14fbc074ab3baa,1,53),(0x3aff923c9571fc763b14,3,20),(0x5978d3733f43daf05bc4,3,29),(0x17a97873a360acf8514,3,40),(0x1772863750a10c651d2,3,42),(0x1176b1a316adc84aff1c,3,43),(0xa4da2d248ed0b45868,3,50),(0x2119432ce5c598f253f8,12,13),(0x342ed2e2410705167e9c,12,14),(0x45609af3d60363b21f44,12,32),(0x1cbfa72680a7cf8a9afc0,12,35),(0x21142f511a88cb235f4a,12,43),(0x2810b5f431f1712836c0,12,56),(0x184969a3f351faea1830,13,47),(0x1a64d56b045ec7a55a52,13,53),(0x514be4553038813d39fa,13,61),(0x1a3aee156f7da5e4b01c,14,14),(0x19c6205da06bb1a0026,14,43),(0xb3fb52e057fd2f76388,14,45),(0x456018a95f0ab7b27d6a,14,61),(0x24063beeb5733d2bfa58,16,16),(0x5475a1c011f975ce216,16,43),(0x5eb40cfd6b8fe0147190,16,53),(0x39397ac60602fbf2326e,16,61),(0xb982d7ee5a03717b490,17,47),(0x31f28bddc78ff614b0e,18,43),(0x2d97a2421e3150d707e,20,43),(0x22ecd73ef6b1681b7a34,20,55),(0x12c71bcd16979f6b606,22,61),(0x1e0801edf44a363d9278,24,35),(0x1c78ffef4cd8035eeb0,24,43),(0x3165857645bfab35c9ae,24,47),(0x4ac689e3f539866d9a96,24,55),(0x7fa27044d6cd8704c56,24,56),(0xdbf870c3b3db507502e,26,61),(0xb1994db7fc85da99fa,29,43),(0x1737793b0a6f835b8060,29,47),(0x3c129fd1a8a872092602,29,55),(0x1a47f916714dede1f00,31,36),(0x89e36191e51dfeb3ecc,31,53),(0x6f17883314ef970a360,31,55),(0xf6082eb4aff2f800bb8,32,61),(0x5b9ef4ee2a39a5910,33,43),(0xf21ab66d562f8fc6c8c,33,45),(0x4d65fcc0dc8d32b19dd0,33,47),(0x25d3470548a69070f304,33,50),(0x1019039737b8d53d364e,33,53),(0x1c7266bbeb10946aa2c,33,55),(0x86eb9cb36c3564850480,35,36),(0xccd7e6f049f02bbacc3c,35,45),(0x76ff81ad48bf2f4cbd82,35,57),(0x1716be4b7df3c1e7fe5e,35,61),(0xbdc1f1581293fa50f36,36,55),(0x4b160c4d80746113617a,36,56),(0x781be86b2740ef5ceb,38,47),(0xaf2b2448ba9656893c,43,43),(0x4770f0b3d3665d8301f,43,45),(0x80fddfa15948988fa3b,43,53),(0xc8f5edf8df3d981355,43,61),(0x6921d5c50860001d7179,46,46),(0x2767ff00cc833405d440,46,50),(0x4c9de8a66ed4ddbdd7b1,47,47),(0x24dd79d918e7f88d8058,47,50),(0x1ed1bb34d0d7fcf20e6a,50,50),(0x338fbedad5c4b1664803,50,55),(0x3602baf6ed2ccec14337,50,59),(0x3672db20ae7002fb881f,53,56),(0x3272a0444fd38bb7312a,53,60),(0x5b2380c4e3589675c7d6,56,61),(0x16ae3cb65fc819ff7de3,57,57),(0x49a4580ac254badd21b1,57,58),(0x5e7a0ca4a761fecd4ce5,58,61),(0x3b202aad037aa61b7f77,60,61),(0x57b3df3fcd0f634cae13,61,61)]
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
theorem conclusion : AffineWireTree.Solves t3784 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3784

namespace W113Vega13.C08.N3785
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3785
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3785.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x911b509,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013002]⟩,⟨2,0x2addd12,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x10efcff1,0x1101210000,[.raw 2 0x3f5ddff 29 0x132020f390f2f032b642306210a1f061a10160a122e10140e14037319]⟩,⟨2,0x7d294be,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x40e08f7,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013302]⟩,⟨2,0x3b170cf,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013802]⟩,⟨2,0x1557b05,0x110101021011,[.raw 2 0x35ddf75 10 0x12e0224020306013a02]⟩,⟨2,0x11caae7,0x1101001210001,[.raw 2 0x177ddfd 10 0x13b020c020b06012702]⟩,⟨2,0x170cba1,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13a0224040130020304]⟩,⟨2,0xd3e490,0x1000102110100,[.raw 2 0x1fdf5df 8 0x137020130020304]⟩,⟨2,0x3f99a93,0x1100101211000,[.raw 2 0x17ddd7f 23 0x12f0202ac3c642c0d2b082a1e1f0a1e0a1b5a1603a911]⟩,⟨2,0x1e76b74,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013502]⟩,⟨2,0x2f6ddc3,0x1001010120100,[.raw 2 0x1f777df 10 0x13a02012e0224020306]⟩,⟨2,0x1ca9f8a,0x1001010121100,[.raw 2 0x1f7775f 8 0x13802012e022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3785.length) := [(0x1817ed,0,0),(0x303516,0,1),(0x3033e1,0,2),(0x30363f,0,3),(0x30329b,0,4),(0x303697,0,5),(0x3037d0,0,6),(0x30377d,0,7),(0x303716,0,8),(0x303785,0,9),(0x30343a,0,10),(0x3035ae,0,11),(0x3035c0,0,12),(0x181aa8,1,1),(0x30352f,1,2),(0x3034d3,1,3),(0x3034c8,1,4),(0x3034eb,1,5),(0x3034d9,1,6),(0x3034e7,1,7),(0x3034a9,1,8),(0x13289c47,1,9),(0x3034bc,1,10),(0x72d0313f,1,11),(0x1b470fb80,1,12),(0x211ab50,1,14),(0x38f2dae,1,17),(0x310d9020,1,18),(0x1175790f,1,22),(0x1b08e866,1,29),(0x6088a462,1,46),(0x27db77c0,1,53),(0x1c0ad250,1,57),(0x181a45,2,2),(0x3034f8,2,3),(0x303530,2,4),(0x3033dd,2,5),(0x3039f1,2,6),(0x30321c,2,7),(0x3039d8,2,8),(0x303434,2,9),(0x3032e9,2,10),(0x303499,2,11),(0x302e7d,2,12),(0x181a44,3,3),(0x303609,3,4),(0x30348d,3,5),(0x303470,3,6),(0x303494,3,7),(0x30346d,3,8),(0x303439,3,9),(0x303468,3,10),(0x303487,3,11),(0x303494,3,12),(0xbb0403d,3,19),(0x9554b8d,3,24),(0x7993a48f,3,34),(0x31e4f96,3,43),(0x307b2909,3,44),(0x6f213321,3,45),(0xccde86ed,3,47),(0x60724bb6,3,53),(0x10448d5a,3,55),(0x92ccc3b5,3,58),(0x18180a,4,4),(0x303503,4,5),(0x30371b,4,6),(0x303428,4,7),(0x30363a,4,8),(0x30376a,4,9),(0x303847,4,10),(0x3036e7,4,11),(0x30334f,4,12),(0x181ae2,5,5),(0x303299,5,6),(0x30347f,5,7),(0x303407,5,8),(0x303271,5,9),(0x303707,5,10),(0x3033a9,5,11),(0x30342e,5,12),(0x18182f,6,6),(0x30371f,6,7),(0x302fda,6,8),(0x3036fb,6,9),(0x3032f6,6,10),(0x3035da,6,11),(0x303c44,6,12),(0x1816ae,7,7),(0x30376e,7,8),(0x3030e8,7,9),(0x303981,7,10),(0x3036cd,7,11),(0x303277,7,12),(0x1818e7,8,8),(0x3034c6,8,9),(0x30339c,8,10),(0x303394,8,11),(0x30373d,8,12),(0x181a1f,9,9),(0x30346d,9,10),(0x303803,9,11),(0x303933,9,12),(0x1818b0,10,10),(0x30319e,10,11),(0x303506,10,12),(0x1819f8,11,11),(0x303380,11,12),(0x384f04f,11,43),(0x18120d,12,12),(0x1c369d008,12,35),(0xd446789,12,43),(0xae0e9c79,12,53),(0x5c8311f6,12,58),(0x4e5b78a,13,47),(0x39804b0,13,53),(0x16eee42,14,24),(0x12d61b,14,43),(0x1764a0be,14,50),(0x14e1b9e8,16,35),(0x6f5967,16,43),(0x451f3fb,16,47),(0x23d0365e,16,53),(0x1e4d5c3,18,43),(0x504e2,20,47),(0x1a9c5b43,24,35),(0xe68c10,24,43),(0x149f2a6d,24,47),(0x9193931,24,55),(0x2af8310,25,53),(0x22f5ec5,29,43),(0x27b33543,29,47),(0x2293af12,35,36),(0xc25d09c3,35,45),(0x130983f1,35,53),(0xf107221,36,47),(0x2b9a1e5f,36,55),(0x427e56c7,36,56),(0x46629,40,43),(0x5038e,43,43),(0x3a1499,43,45),(0x31351bd,43,53),(0xfea522,43,57),(0x3eed147d,45,55),(0x190dd8d5,45,56),(0x42d511d1,45,61),(0x407cd8e6,46,59),(0x30a7ff58,47,50),(0x324ab08c,47,61),(0x2e95530f,50,55),(0x266e97c5,53,61),(0x4e9bc8f3,56,59),(0x2114bca1,59,60),(0x60ee15d,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x8c31f,![17,0,32,0,-13,12,-39,6,-22,-22,13,-4,40]),(0x1dafe39,![1,0,-3,0,0,-3,3,-4,-2,4,4,2,2]),(0xd613d,![4,-5,3,0,4,15,-22,13,-38,7,-10,40,24]),(0x3a293,![5,0,-20,0,-11,18,-22,-10,-6,-29,40,-5,11]),(0x42bf1f,![0,0,13,0,8,-3,-16,20,-8,-5,-10,-3,40]),(60157,![14,0,6,0,-11,2,-24,-26,-8,-26,40,11,37]),(0x7c271,![10,0,-36,0,-3,1,9,5,-40,35,2,34,14]),(0x397c2,![8,0,-22,0,-17,-3,21,-25,13,-6,25,6,-40]),(0x2bb1bd,![9,0,-14,0,3,-33,32,-9,-10,40,1,11,28]),(80885,![13,0,3,0,-6,0,-24,-2,-19,-24,24,27,40]),(0xa05c5,![15,0,27,0,-17,-8,-31,31,-40,37,5,-10,-18])]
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
theorem conclusion : AffineWireTree.Solves t3785 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3785

namespace W113Vega13.C08.N3786
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3786
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3786.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x19cba,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013002]⟩,⟨2,74459,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,79271,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013302]⟩,⟨2,0x2cc26,0x1000102111100,[.raw 2 0x1fdf55f 10 0x13a0138013706013002]⟩,⟨2,5706,0x111021000011,[.raw 2 0x357dff5 8 0x130020138022404]⟩,⟨2,38532,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,11839,0x111012000011,[.raw 2 0x3577ff5 10 0x13002013a0138013706]⟩,⟨2,0x22e5a,0x1201110000,[.raw 2 0x3f7d5ff 25 0x132026e3a052b0221041f2e18041404123210300e020d7d15]⟩,⟨2,17566,0x1001010121100,[.raw 2 0x1f7775f 8 0x13802012e022404]⟩,⟨2,38474,0x110201001011,[.raw 2 0x35fdf75 29 0x13a020a3805370a362d32022b021d021b1a1804131410140e020d4619]⟩,⟨2,38288,0x110101001012,[.raw 2 0x35ddf77 11 0x13a021938012b012a1907]⟩,⟨2,28714,0x110102001011,[.raw 2 0x35dff75 10 0x13a0201380137013006]⟩,⟨2,67748,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013802]⟩,⟨2,49532,0x1110210001111,[.raw 2 0x15f7f55 25 0x6e3a052b0221041f2e18041404123210300e020d7d15013202]⟩,⟨2,1461,0x1110010201111,[.raw 2 0x15f7f55 33 0x323a32390535372f082b01c8231220141f281a2816121276103c0e02ac1b013202]⟩,⟨2,52126,0x1001011210001,[.raw 2 0x1f75dfd 28 0x323932381937192f022b012a01281e190a170a150196150135020104]⟩,⟨2,63713,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013502]⟩,⟨2,641,0x1021011010011,[.raw 2 0x1f75df5 8 0x134020c04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3786.length) := [(11731,0,0),(23448,0,1),(23544,0,2),(23463,0,3),(23553,0,4),(23465,0,5),(23693,0,6),(23572,0,7),(23432,0,8),(23833,0,9),(23071,0,10),(23701,0,11),(23199,0,12),(11741,1,1),(23509,1,2),(23480,1,3),(23445,1,4),(23492,1,5),(23522,1,6),(23452,1,7),(23491,1,8),(23481,1,9),(23420,1,10),(23552,1,11),(0x99f395,1,12),(0x18a68,1,16),(14811,1,25),(0x3e700,1,26),(0x57ba7,1,34),(0x52857c,1,35),(57509,1,53),(11963,2,2),(23465,2,3),(23441,2,4),(23531,2,5),(24019,2,6),(23696,2,7),(23344,2,8),(23963,2,9),(22315,2,10),(24231,2,11),(22367,2,12),(11736,3,3),(23450,3,4),(23485,3,5),(23450,3,6),(23463,3,7),(23478,3,8),(23440,3,9),(23494,3,10),(23498,3,11),(23436,3,12),(85372,3,43),(0x63e76,3,45),(0xc5699,3,47),(0x11fea2,3,50),(0x2ec349,3,56),(11797,4,4),(23398,4,5),(23380,4,6),(23461,4,7),(23475,4,8),(23440,4,9),(23648,4,10),(23184,4,11),(23812,4,12),(11736,5,5),(23430,5,6),(23461,5,7),(23512,5,8),(23305,5,9),(23618,5,10),(23342,5,11),(23627,5,12),(11947,6,6),(23613,6,7),(23507,6,8),(23606,6,9),(22686,6,10),(23784,6,11),(22868,6,12),(11735,7,7),(23506,7,8),(23421,7,9),(23197,7,10),(23545,7,11),(23271,7,12),(11712,8,8),(23588,8,9),(23417,8,10),(23701,8,11),(23274,8,12),(11560,9,9),(23312,9,10),(23166,9,11),(23608,9,12),(12513,10,10),(23090,10,11),(24470,10,12),(11635,11,11),(23464,11,12),(0x302986,12,12),(0x4e3ca3,12,35),(0x1a7bf,12,43),(0x212d76,12,46),(0x1f4318,12,47),(0x104120,12,55),(0x6d806a,12,56),(23408,13,43),(0x46348,13,58),(0xa35a9,14,35),(82085,14,50),(14308,15,43),(19646,15,58),(7533,16,43),(0x2d813,16,47),(0x39c81,16,53),(27745,16,55),(1703,17,43),(0x28ff8,17,58),(23652,18,43),(0x329d4,20,35),(984,20,43),(0x1d3e1,20,47),(0x29f01,24,35),(637,24,43),(0x5bcb6,24,55),(0x27d37,24,56),(0x68806,24,58),(71274,25,33),(0x43c63,26,55),(0x40fa6,26,56),(13637,29,35),(0x55f9e,29,58),(0x30d48,33,47),(0x5488c,33,58),(30341,34,43),(79311,34,55),(0x1a2f3,35,43),(0x675ab,35,45),(0x31ff7,35,53),(0x15dcb3,39,53),(986,43,47),(28434,43,53),(0xba0f0,45,46),(0x1c66e,45,50),(0x10ebe0,45,55),(0x12deeb,45,56),(0x17ccc9,46,50),(0x43130,47,49),(0x14bf3a,47,53),(99187,47,55),(28986,47,56),(0xe78db,50,50),(0x172481,50,56),(0x5d690,53,53),(0xd1b38,53,55),(0x170805,53,56),(50828,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(164,![9,2,30,0,-6,-3,21,7,2,5,-40,12,-27]),(0x1ed49,![0,0,2,0,1,-1,1,-4,-1,2,1,1,2]),(1050,![17,2,40,0,-14,-12,5,-3,16,-36,3,-39,30])]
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
theorem conclusion : AffineWireTree.Solves t3786 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3786

namespace W113Vega13.C08.N3787
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3787
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3787.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,93476,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013302]⟩,⟨2,0x1daa9,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x22399,0x1000102111100,[.raw 2 0x1fdf55f 8 0x137020304013002]⟩,⟨2,8479,0x1101210000,[.raw 2 0x3f5ddff 29 0x1320219350a30232f032b5023101f0a1a141606122410140e060d7319]⟩,⟨2,96681,0x1000102110100,[.raw 2 0x1fdf5df 8 0x137020130020304]⟩,⟨2,0x1b894,0x1201110000,[.raw 2 0x3f7d5ff 25 0x132020f38052d012b021f061802140a10080e0a0c28031915]⟩,⟨2,0x2591d,0x110201000011,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,93059,0x111012000011,[.raw 2 0x3577ff5 8 0x130020137020304]⟩,⟨2,14589,0x111012001011,[.raw 2 0x3577f75 8 0x130020304013702]⟩,⟨2,45270,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,2958,0x1101001211001,[.raw 2 0x177dd7d 14 0x12d0223020c0203080136020104]⟩,⟨2,35761,0x1110210001111,[.raw 2 0x15f7f55 25 0xf38052d012b021f061802140a10080e0a0c28031915013202]⟩,⟨2,69865,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013502]⟩,⟨2,11491,0x1021011010011,[.raw 2 0x1f75df5 8 0x134020c04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3787.length) := [(1428,0,0),(3273,0,1),(4957,0,2),(5408,0,3),(6742,0,4),(6857,0,5),(5264,0,6),(4233,0,7),(7136,0,8),(5266,0,9),(4037,0,10),(5056,0,11),(5329,0,12),(1787,1,1),(5170,1,2),(0x484037,1,3),(6782,1,4),(6934,1,5),(5114,1,6),(3898,1,7),(6778,1,8),(5499,1,9),(3992,1,10),(4770,1,11),(0x82c240,1,12),(0x108590,1,14),(0x76dbd,1,22),(0x5b349d,1,35),(0x326511,1,45),(63980,1,49),(0x115564,1,50),(17353,1,53),(0x2db2fb,1,56),(2006,2,2),(5294,2,3),(6041,2,4),(4450,2,5),(6853,2,6),(4894,2,7),(5889,2,8),(6637,2,9),(4396,2,10),(6385,2,11),(5684,2,12),(2645,3,3),(5385,3,4),(5295,3,5),(5304,3,6),(5290,3,7),(5268,3,8),(5325,3,9),(5301,3,10),(5248,3,11),(5302,3,12),(0x5fd9e,3,16),(0x1666fd,3,24),(0x45fb6,3,29),(37522,3,43),(0xf0f78,3,46),(0x2f0ef9,3,47),(0x8c929,3,50),(0x143194,3,53),(0x9ff27,3,55),(2034,4,4),(4667,4,5),(4790,4,6),(6133,4,7),(4144,4,8),(4712,4,9),(6311,4,10),(5330,4,11),(5245,4,12),(1554,5,5),(6789,5,6),(5979,5,7),(4198,5,8),(6819,5,9),(5743,5,10),(6612,5,11),(5492,5,12),(1745,6,6),(5231,6,7),(5184,6,8),(3676,6,9),(5789,6,10),(4026,6,11),(5093,6,12),(2585,7,7),(6206,7,8),(4993,7,9),(4988,7,10),(5047,7,11),(5200,7,12),(1881,8,8),(5380,8,9),(6460,8,10),(5357,8,11),(5027,8,12),(1766,9,9),(5487,9,10),(4260,9,11),(5525,9,12),(2298,10,10),(5477,10,11),(5448,10,12),(2042,11,11),(4933,11,12),(2550,12,12),(0x337ae1,12,35),(0x3c0779,12,55),(12975,13,43),(0x2d5cd,13,50),(79025,13,56),(12171,14,35),(25389,14,43),(0x408b4,14,47),(0x6e13f,14,50),(0x30281,14,55),(0x1fd11,14,56),(0x1eea1,16,35),(3455,16,43),(24752,18,43),(454,21,43),(1507,22,43),(0x10ab23,24,35),(0x2250d,24,47),(0x3dcf6,24,55),(0x42453,24,56),(0x4a1e1,25,46),(0xa03dc,26,55),(13413,28,43),(3089,30,43),(0x1ceee,30,53),(0xb26f9,30,56),(0x1a236,32,56),(0x2f2a1,33,35),(32771,33,47),(0xe163a,35,53),(16943,35,56),(12909,37,43),(42973,43,46),(22103,43,47),(37974,43,56),(0x33fa6,45,46),(0x1034ab,45,55),(0xff05a,46,47),(61962,46,48),(0x62533,46,50),(66788,47,52),(0x3f1a2,47,53),(0x18e18,47,55),(0xb72f6,50,50),(0x22caee,53,55),(0x1edff,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35,![12,22,40,0,-8,6,14,-36,-5,13,-29,-4,-7]),(1956,![14,13,10,0,-16,11,-18,4,2,-40,5,-6,9]),(0x1c1d4,![0,2,0,0,1,0,0,2,-1,2,-2,-4,4]),(2420,![37,33,-3,0,-25,-40,7,21,-30,19,27,17,-7]),(0x1d6e1,![0,0,2,0,0,0,2,-4,-1,2,0,-1,2]),(41553,![0,1,0,0,0,-1,2,1,1,3,-1,-4,-4]),(893,![1,-5,-2,0,5,9,-15,-12,-14,-28,10,37,40]),(31,![0,4,-40,0,12,-31,38,2,11,25,-15,34,14]),(294,![40,39,10,0,-28,-27,4,20,-33,2,21,6,0]),(306,![1,-35,-9,0,-6,-17,11,40,9,-26,23,6,-18]),(1755,![3,6,13,0,-7,16,-40,7,0,-31,8,-6,14]),(0x1d454,![2,1,1,0,0,-2,2,0,-2,-1,1,1,4])]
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
theorem conclusion : AffineWireTree.Solves t3787 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3787

namespace W113Vega13.C08.N3790
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3790
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3790.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x9b87c27300e3e928858e290,0x110021000011,[.raw 2 0x35fdff5 26 0x13902012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x52c254fd222d627b4122878,0x110012000011,[.raw 2 0x35f7ff5 12 0x139020132020c0203020208]⟩,⟨2,0xb3532e37b1c37a9070ce60,0x1102111100,[.raw 2 0x3f5f55f 12 0x13202030202060139020c04]⟩,⟨2,0x1780fae7425550ca0ce7318,0x1001120111100,[.raw 2 0x1f5f55f 26 0x12a01290128032614210a1f1e1a66180a140a13029815013902]⟩,⟨2,0xfd8f4d7fd5b1129a1ea6c0,0x2101110000,[.raw 2 0x3fdd5ff 19 0x132020a3705350221021a0218040e140c0f0f]⟩,⟨2,0x4fb964db13d46de7d87e090,0x1102110000,[.raw 2 0x3f5f5ff 12 0x132020139020c0203020208]⟩,⟨2,0xa7337fb77afae55a7d1410,0x1102111000,[.raw 2 0x3f5f57f 12 0x1320203040139020c020206]⟩,⟨2,0x679c40ecaa0a22acc3d48a0,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x18ecc95655225fc302c1900,0x110012001111,[.raw 2 0x35f7f55 12 0x13902030202060132020c04]⟩,⟨2,0x1374d5186085df8dad84758,0x1001102111000,[.raw 2 0x1f5f57f 12 0x132020c0203060139020204]⟩,⟨2,0x43e1432bbc18916b6458268,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013302]⟩,⟨2,0x18208c548a4e2b159c51b48,0x1001120110100,[.raw 2 0x1f5f5df 27 0x5362d32022b0220021d02191a1802131410160e3c150139020304]⟩,⟨2,0x25e0ff35d6daf68771afbb8,0x1001120111000,[.raw 2 0x1f5f57f 34 0x7d3901af3802ac3703a93201af2f0c2b0229028418781003f40c058a150139020204]⟩,⟨2,0x73688d368a4c15d7319760,0x20110101100,[.raw 2 0x3fd775f 8 0x13302012e020c04]⟩,⟨2,0x3a2f1c956dec061c70d0630,0x11010200111,[.raw 2 0x3d77fd5 21 0x539053605350532021d041a0216020e0a11012f02]⟩,⟨2,0x754db8d81efd20067066fb0,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020131020104]⟩,⟨2,0xa3a7c06d343b4b63fa05e0,0x1101210010,[.raw 2 0x3f5ddf7 31 0x13202010401963901af35193101962f062b0128141a32183216460e01af15]⟩,⟨2,0x22a98402284055ff24f6d90,0x1101211010,[.raw 2 0x3f5dd77 40 0x132020302010605a33905bc351931192f1f2b0f2a012805ee23029818141001aa0e0a940c05ee19]⟩,⟨2,0x7e87df81d8f85a68df3058,0x1110010201101,[.raw 2 0x15f7f5d 31 0x1963901af35193101962f062b0128141a32183216460e01af150132020104]⟩,⟨2,0x5d8c0a0f00165b8dfb4af8,0x1100101211000,[.raw 2 0x17ddd7f 21 0x12f020539053605350532021d041a0216020e0a11]⟩,⟨2,0x199825b14450ea70c171180,0x11010200101,[.raw 2 0x3d77fdd 31 0xa3905370a360f350a3314320a2d012b142306180a160c0e2319012f020104]⟩,⟨2,0x954711183aa27e580cb818,0x1001211010001,[.raw 2 0x1f75dfd 42 0x5a33906b938068732192f06a02d202b02280e8824141905801802e80e140d0a940c0cf21b0135020104]⟩,⟨2,0x212a5c95cc5a9da2caf29f8,0x1100101211010,[.raw 2 0x17ddd77 31 0x12f0201040a3905370a360f350a3314320a2d012b142306180a160c0e2319]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3790.length) := [(0xd929bbe683395963e0c3aa0,1,27),(0x142f3fe618278fb93fc81c8,1,38),(0x287436a80e0e7f7dc64b770,1,41),(0xda85368a0ccf8e50fbdef8,1,42),(0x4dcd6201f88d775f4fd80d8,12,38),(0x818ac6bde69dcc537bff90,12,42),(0xcc64a1abbb15f39979a0428,13,56),(0x258aacfb3be5648eec96c90,14,22),(0x12990c8d3ac4a36628103d0,14,43),(0x22a63c3efd3c88b591628020,14,46),(0xebd23b085f0a19abbe6b64,15,43),(0x756f698acad7fd3fd3a4fb0,15,53),(0x30662261761fd4fbafc8c00,16,16),(0xa1b8b63f0e9949e3928090,16,33),(0x966b5eaa39fd4693cb97490,16,47),(0x1b31e640b0f5be5d627aede,17,43),(0x1997829c4bd6d88ae73f6870,17,46),(0x78a5556dd32967696a89378,17,47),(0x83ac76241e0cd14b8818fc0,17,50),(0x188e4607aaff9bcf99977ae,20,43),(0x535c3e8a99323617e37eca0,20,56),(0x408f98e3370cd51dc4630,21,55),(0x3d52826e303cc45729aafa0,22,22),(0x8ea46989bccb46cce632e80,24,39),(0x76633c3d7b96b9b12f0ea6,24,43),(0x44b2be1031fe959977d2b8,24,49),(0x3c7e6105e5a4786e14534c0,24,54),(0x12332e816d200ac824b10f48,24,56),(0x19489190a3a6a603a0eba10,25,29),(0x6a9112609a30dc555423b58,25,46),(0x7faadd97c05ceb76d8956a8,25,50),(0x9c27dfe16e1c1a105e4a90,26,43),(0x12893a94334b47896cd752c8,26,50),(0x2fbf4e0c7e1aa87906546a,27,43),(0x3835a40c87f62b8bbc34958,27,50),(0x8c2c8020800529a4e3ba730,27,56),(0xdb60e138313e63d4785b5d8,27,57),(0x1557331e2abfcf0ef584adc0,28,50),(0x15f98622038038e4fc449530,29,35),(0xce2beb00aed534e76593ee,29,43),(0x14bd0647ec3d8fff54328a48,29,50),(0x1bcc449f992bd6f7bb37788,29,56),(0x7e8a68ffc00ae92e71bae80,30,53),(0x16cae27112e2be1de3cca80,31,33),(0xbeb1cac419038caa98af848,31,53),(0x17a6fd6e89b35f9a5af866d0,31,57),(0x51ce8724aa222948152aed0,33,33),(0x386bcaaad5cd3bb323df948,33,47),(0x7b0ceeb370183be3470ef10,33,57),(0x1e3f34a5307067e5bccdc8,35,40),(0x91173090cb7fd21c823d60,35,41),(0x261ad279f42f8babde6330,35,42),(0x3f132e6c39763d1a03760b50,35,55),(0xd2413f892fee3673cb195,38,43),(0x971585d6fa35b45ee33194,38,53),(0x76e8198cfdce2a353eb9e0,38,56),(0x32fd062fa68f532fa4874c,38,57),(0x34ac91b2b2dd9c6a00e281,40,43),(0x13057007e3063ff6595b62c,40,53),(0x1ecb79105a47294e7eb5418,40,57),(0x11a7d690565e4ba9a44a9c,41,56),(0x170f440e49e8dd326f60b2,42,43),(0x3717bd6426d707b86d41ce,43,43),(0x36ed96a3dbea56880b93ca6,43,55),(0x1dc4f46f46c5251e45bd7d8,46,46),(0xe56de80eeb5731f26465638,46,55),(0xab57386630302a8baa7e808,51,54),(0x1d642d01bf9e6e96f175ebe4,54,54),(0xfea27aab8ccd0c5b970dc20,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3790 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3790

namespace W113Vega13.C08.N3793
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3793
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3793.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x6a4925509092c30a4910,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13902013002]⟩,⟨2,0x342b7e693a04ed6697c0,0x112011000011,[.raw 2 0x35f5ff5 6 0x13002013902]⟩,⟨2,0x6fd2ae3eeeb21c400910,0x1021011000011,[.raw 2 0x1f75ff5 23 0x13b021e35192e012b0c20021d021a0a180a10020f3c13]⟩,⟨2,0x27842e2c8c11c68c7430,0x2101110000,[.raw 2 0x3fdd5ff 27 0x13202283905383237022b02210218021604111410240e46035f17]⟩,⟨2,0x462e5a3a7c2af5952bd0,0x1201110000,[.raw 2 0x3f7d5ff 25 0x132020f390f37052d012b14240a1f02140a10060e320c2815]⟩,⟨2,0x816697fdc8e7c067040,0x1112010001111,[.raw 2 0x15f7f55 27 0x283905383237022b02210218021604111410240e46035f17013202]⟩,⟨2,0xbc077eadeb9a98f25350,0x120100111100,[.raw 2 0x37df55f 23 0x1e35192e012b0c20021d021a0a180a10020f3c13013b02]⟩,⟨2,0x676ef619799084c57c80,0x110201000101,[.raw 2 0x35fdfdd 27 0x13a02143b053819371932192f012b021d021916180c1064013717]⟩,⟨2,0x267e9ef03adff3b975c0,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013302]⟩,⟨2,0x8301d25ad3c927a1b00,0x110101000102,[.raw 2 0x35ddfdf 29 0x13a0203c23703c22f112b012901280a2101c81a01b41901b414079d13]⟩,⟨2,0x316e9232d0ef231fea30,0x1001010111012,[.raw 2 0x1f77577 29 0x3c23703c22f112b012901280a2101c81a01b41901b414079d13013a02]⟩,⟨2,0x1e67817247ef3a72570,0x1001210111010,[.raw 2 0x1f77577 27 0x143b053819371932192f012b021d021916180c1064013717013a02]⟩,⟨2,0x572f2f79a18cfcfd9030,0x110210001111,[.raw 2 0x35f7f55 25 0xf3a05391437012b0a1f021b06180a101e012d130132020c04]⟩,⟨2,0xe46c9be1037afc946d0,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x15b028094578ebb305b0,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x2009d3077aeddbd175c0,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x24cb9295ddb97ed41b50,0x1021011010011,[.raw 2 0x1f75df5 23 0x323b012b02210a2002190a1802140c0d28013713013502]⟩,⟨2,0xe7245c52a205de4e200,0x1001011210001,[.raw 2 0x1f75dfd 25 0x193b323a1937192f012b012632231e1914184b130135020104]⟩,⟨2,0x1c67e6adb28fe01993e0,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3793.length) := [(0xb824b057cd5493030e40,1,19),(0x56db51e33da779b96f200,1,30),(0xc8b11397f39de74d29e0,1,33),(0x5791e018dbfd148e5d30,1,38),(0x140f6b837ddf72e3f710,1,41),(0x16bb9478ea2f2b932370,1,42),(0x296ecb87feb5b241b6b0,3,38),(0xebf9b324971ccf5f8fc0,13,55),(0x1753b37e963c69dd5760,14,14),(0xa9070ec84a9b32691cd0,14,50),(0xab122616119487f1b5e0,14,55),(0xe00f0caaa18dd10567f0,14,58),(0x330fb1d024381a3e1e68,14,59),(0xe83c55411c2e7d62c18,15,43),(0x2f604a473084a536440,15,47),(0x5e7d2f12d9066cee4d00,16,16),(0x2220dbbee03e1e15a9e0,16,26),(0xcdc5498ac8d728e108a,16,43),(0x5ea1443a1e2f140b5b0,17,47),(0x2e9e6bfec715b5696120,17,50),(0xc0f5c1fd67e022d13b80,17,57),(0x127e490c8db3013baaca,18,43),(0x92dcb1a6529408c94f8,19,43),(0x87692e2757e4264f80,20,25),(0x2664b45a641fc43ba600,24,26),(0x52f7815470c8ff854040,24,35),(0x163fab3993a1371b0d950,24,39),(0x3c55c37c379df44f2270,24,47),(0x781b9e3d381c9460c270,24,53),(0x23d738c674e7ccfd1ab0,24,57),(0x47582f5f1adebdfab510,25,50),(0x1aa45bf599c1612553600,25,55),(0xd90ee1e6feda1933ec50,25,57),(0xb13e0a54e9d09f0fe800,26,35),(0xc13232b8955876c227f0,26,47),(0x79828ddbfa06723e20f0,26,57),(0x787d3c8e2d6e3dfc730,28,47),(0x4d995efd71746ee27650,29,47),(0x20e8ef0746a21ef3e18c,30,43),(0x451412e22d38343774170,30,53),(0xcbe8764fbf59c0d89f10,30,55),(0x3e210e01481dd05f5ba0,31,36),(0x31f1d48d0f6011bb34f0,31,56),(0x3e511cbe8973a2975158,31,59),(0xf5f40bbeae74b65d60a,32,43),(0x2cdef7cbb1e28947e400,32,45),(0xb56ec2ebf2d1ac2decb0,32,47),(0xcbaf01f5833ab675d870,32,50),(0xc7ea159b31b53fbb0240,32,55),(0x7ed8134c294eac94360,33,33),(0x2e2aa795f4b318b32580,33,45),(0xa765d353801a03ab5320,33,47),(0x6216e53a251484781120,33,50),(0x601f791aa8d0ae1e470,35,43),(0x31d663faea82bcc133e8,38,47),(0xfbe0072e0a196c8c130,38,50),(0x19c9f8961a2c2cd41d60,38,53),(0x17366885ca0ed89a3480,38,55),(0xe2737d073e9d20cc7c,41,43),(0x26b177ad268f154d066,43,43),(0xdf914e39d92af82b16,43,44),(0x1ac7851e6c3e128faf1,43,47),(0x3d8d631b646c9dea1b1f,43,53),(0x2b23647fc6020bc6b190,43,55),(0x7ced079d34149e2b8f68,44,47),(0xeeac0c8b2682449bd9c4,45,59),(0x31b82d65ef5a51d8be618,50,50),(0x210d2bbcea8c93bf6909c,51,51),(0x233518f2a3c070aed0fc,54,54),(0x15ffa1b0ee88d9c51e40,55,56),(0x2e83206c7b1b6119d3b4,55,59),(0xce82bfd4f6315ca12984,56,56),(0x228419fba29112bc8778,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3793 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3793

namespace W113Vega13.C08.N3794
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3794
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3794.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1a4e9f9e9e99c720ba9de,0x200100111100,[.raw 2 0x3fdf55f 8 0x13b020130020c04]⟩,⟨2,0x28c860dbec76efa3b4cc,0x100100211100,[.raw 2 0x37dfd5f 26 0x13b020196381936019635192e012a042946192815320c029313]⟩,⟨2,0xb4a6c047e55fcd4d80e8,0x100200111100,[.raw 2 0x37ff55f 30 0x13b022d3819370a3632320f2d012b018224041d04191014180e460c5019]⟩,⟨2,0x155ff34716b032a866570,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13902013002]⟩,⟨2,0x65dbf9d41f2c474be388,0x2101110000,[.raw 2 0x3fdd5ff 27 0x13202283905383237022b02210218021604111410240e46035f17]⟩,⟨2,0x8b743a4508b9ac7cb8a0,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x671d4245d04eefc99e04,0x1201110000,[.raw 2 0x3f7d5ff 25 0x132020f390f37052d012b14240a1f02140a10060e320c2815]⟩,⟨2,0x8605741e928dca7fdb32,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x22a63b9822c5e8537cfe,0x1112010001111,[.raw 2 0x15f7f55 27 0x283905383237022b02210218021604111410240e46035f17013202]⟩,⟨2,0x6dc6dd91b6af9f4b5024,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xad7ae2f602d14b6aa2e0,0x112010001111,[.raw 2 0x35f7f55 10 0x1370202040132020c04]⟩,⟨2,0x66d22ae206a2c8698f22,0x1001010111012,[.raw 2 0x1f77577 29 0x3c23703c22f112b012901280a2101c81a01b41901b414079d13013a02]⟩,⟨2,0x5347b4ce6066fec0754,0x1020110101100,[.raw 2 0x1fd775f 6 0x13102012e02]⟩,⟨2,0x52b54b4b0343d01a666,0x1100101211000,[.raw 2 0x17ddd7f 38 0x12f0202ac3b02c53602933202ac30322e0b2b012a0a1b141a01f0160a15640e04a601058a1b]⟩,⟨2,0xf0de8b8ac1cab8df1d14,0x110210001111,[.raw 2 0x35f7f55 25 0xf3b0f37052d012b14240a1f08140410060e28130132020c04]⟩,⟨2,0x40e1ed5d6e4565461992,0x1110210001111,[.raw 2 0x15f7f55 25 0xf390f37052d012b14240a1f02140a10060e320c2815013202]⟩,⟨2,0x242a87575976c5479cfe,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x147676da8b84772e5db6,0x101201010011,[.raw 2 0x377ddf5 8 0x12d020104013102]⟩,⟨2,0xb74430270bf37691320a,0x1021011010011,[.raw 2 0x1f75df5 8 0x134020c04013502]⟩,⟨2,0x3665d750cf533686a91c,0x1011011200001,[.raw 2 0x1d75ffd 33 0x1e3a2d38233732362832142f012b50230619061804120c0e6e0c411b013b020104]⟩,⟨2,0x27025541344a4d060302,0x11010200101,[.raw 2 0x3d77fdd 37 0x1963a01963701af36019632192d062b012602ac230a1a321846163c0e02c519012f020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3794.length) := [(0x53820e08960e5bcac3d0,1,40),(0xa69c3efdd086ba4ff8bc,1,41),(0x7bb1159752c9166cb40,1,42),(0x2941b9c5d83d9788c46d8,3,26),(0xf848cb79e4cd72892a0,13,43),(0x8b85ff8d041622223f5a,13,50),(0x36b896695529071748fc2,13,55),(0x225dd62f65a8acdc17044,13,56),(0x99dd6543b8389bbdf89c,14,14),(0xbcd7b0b5471909cd73b4,14,29),(0x11bdca1aaa74090054a2,14,45),(0xd46fa202dfa940b01032,14,58),(0x327e73488d0904c7a66c,15,47),(0x77643165aa2f936aa2b8,16,16),(0x5d60b0823e7f16a647d4,16,31),(0xe44487abf442fde9c816,16,39),(0x99542a4fdb0c9251c2a,16,43),(0xcaad7384cb5a422b2a86,16,51),(0xf01269a7e133436fb622,16,59),(0x410fd99f904a6145352,17,43),(0x18660461bf039a398f2c6,17,59),(0x34a93bf51b4ff48f95e4,19,33),(0x8a8f8493d118152980c,19,43),(0x118b93727e2d1ed91b8f0,20,25),(0xa1ce5987f8408af49344,20,36),(0x95a993a69599b6bf4c94,22,24),(0x3f12328ee75cd467a48c,22,26),(0xfb474c53cacf10e80f2,22,43),(0x129469f9afdc42519a464,24,36),(0x6bd0a591022e94a9a19a,24,47),(0xc78f93b7cbb5fea926ee,24,53),(0x89b7ddfe3c101f531d24,24,56),(0x1d1c5d3689d100f634502,24,57),(0x3be4ebe1bb4c16e07822,24,58),(0x9f855ae52e58a4c913b0,25,55),(0x11bd0a60c6f8d241fa2aa,25,57),(0xa7f8a69f4bcfb99eef10,26,53),(0xf844862715d159ec045c,26,56),(0xdd484b044d813d57dfb0,27,56),(0x167ee5ad71a793dfcc25e,29,50),(0x108bb6a375ca82960272,30,43),(0x1e5cbc6a56b7aaac29e1c,30,53),(0x130012ee8fdfb13c09fd0,30,55),(0x63351bf71a71e1e6f0,31,31),(0x5ad336f60d25d8cbaf3c,31,33),(0x3234838c27cb5f82be14,31,39),(0x559c7263eded57330482,31,54),(0x1740f5f43dcd1b90d898e,32,53),(0x26ea0d25753cce33289c8,32,55),(0x7f4b31f500be18e36098,32,59),(0x920f05c5bc4a0c7f6898,33,36),(0x14b9c969e1602f903d39e,33,47),(0x375dc6f4f600161b0492,33,58),(0x319a8dfb8d38f0f378,36,38),(0xefa174d07706c802d33,37,43),(0x6cd926251779829322b4,38,47),(0x3ea4f188c588eaf2b845,38,50),(0x2775b935d3bc255f2c15,38,53),(0xc3ed5c26d27b406719ad,38,56),(0x5becf408de9f150087630,39,51),(0x9a4bb19ae6dc352d5ba,40,43),(0x8a412c99f84713b050b,40,56),(0x4e697bb1840b8f2344e,41,43),(0x198e1340dac7bdef8331,43,46),(0x3423244348e19734860b,43,47),(0x2dff90568833ed738b02,43,55),(0x624cade928281b65f2,43,56),(0x347ca32ed4569a7754b77,47,57),(0xb1bcce27dda74fddf1510,50,50),(0x348cd966626b9b0048638,51,51),(0x81b32ff5123de4a43402,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3794 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3794

namespace W113Vega13.C08.N3795
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3795
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3795.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x128636c4c6e6f9467dfd58,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13902013002]⟩,⟨2,0x83a73b1c3f13e21d7c838,0x2101110000,[.raw 2 0x3fdd5ff 29 0x1320228390a3832370535022b0221021a021804111410240e3c035f19]⟩,⟨2,0x7ce3d3c55a9e26a720740,0x1201110000,[.raw 2 0x3f7d5ff 25 0x132020f390f37052d012b14240a1f02140a10060e320c2815]⟩,⟨2,0x10e0635fe5e2150129990,0x112011000011,[.raw 2 0x35f5ff5 6 0x13002013902]⟩,⟨2,0xa6de88177841247f21f0c,0x1100101211000,[.raw 2 0x17ddd7f 42 0x12f02029337058a3602933504a632642e162b022a058a2301961b01961a02841601c80e08cc010a941b]⟩,⟨2,0x2296238f7e3438d2d93cc,0x112010001111,[.raw 2 0x35f7f55 10 0x1370202040132020c04]⟩,⟨2,0xef0d5478003ab2861558,0x1112010001111,[.raw 2 0x15f7f55 29 0x28390a3832370535022b0221021a021804111410240e3c035f19013202]⟩,⟨2,0x1b1c78f376aa8d0bd6210,0x20110101100,[.raw 2 0x3fd775f 8 0x13302012e020c04]⟩,⟨2,0x6d4f175fcd8d23245eb5c,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x40aed0ab3577d7f365e08,0x1110210001111,[.raw 2 0x15f7f55 25 0xf390f37052d012b14240a1f02140a10060e320c2815013202]⟩,⟨2,0x5dde69cc3d1511223bb6c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1c9a7f4da5a1d44cc8ca8,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013302]⟩,⟨2,0x88124e67542e69ce25f98,0x1001020111010,[.raw 2 0x1f7f577 27 0x13a0201af3619354b337d2f7d2d062b0126461f0a176e0e02ac15]⟩,⟨2,0x206c2a5567b804549ae00,0x1001010121010,[.raw 2 0x1f77777 27 0x13a0214360531052f0f2d012b08210620021d02110a0e140c2817]⟩,⟨2,0x26e1cf8b4fc49ac4d141c,0x110101020101,[.raw 2 0x35ddfdd 27 0x14360531052f0f2d012b08210620021d02110a0e140c2817013a02]⟩,⟨2,0x136bd4c3293244211e9ec,0x110101200101,[.raw 2 0x35ddfdd 29 0x4bf3502933202932f182b0e2a1420781f78150a126e0e04f115013a02]⟩,⟨2,0x6f39b9ed939530f63118c,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3795.length) := [(0x26e21dcfbdccabba7c718,1,42),(0x2372e7a662c2e20bc0e1d0,1,45),(0x7423e35686f9b5ff99a860,2,57),(0x52acbb85340c64b95e8fc8,3,24),(0x9ef866776789944d94780,3,32),(0x1d8d72ae05a0e8248ad620,12,21),(0x2282a6fc02fadd0cb4b610,12,22),(0x32e58f7ca3b9fd16f2beb8,12,26),(0x19b5e9aac5f5cbdcfd739b8,12,35),(0x28e4cb9e8b942065e179a,13,43),(0x16030002f0b5c4f419e134,13,47),(0xdf2986d3c7a28f1f67c60,13,55),(0xa78a0343db0dd9508698,13,56),(0x50973723534126e95f640,14,14),(0xa468eb85c481db5c52858,14,35),(0x25774fdbe8b9e4598e3098,14,46),(0x3b6d32373ca4ce8837d30,14,50),(0x1cc583f61064bae42df418,14,56),(0xe6c7d80b3ba1245909a,15,43),(0x1c204b33cd8cfb8b57ddd8,15,53),(0x60116f2b4a66a61e34f40,16,35),(0x55f44b0190c69117074e,16,43),(0x10c94d5ecf27ddfcb3dec0,16,58),(0x12959938394106a74f4420,17,47),(0x2c47b1c009c6b822f4944,18,43),(0x18bce851c14172032008,19,43),(0x16e3e6192eb40b6a7b2b2,20,43),(0x20425979669fca5a49164,21,53),(0x1992e917aeb9ece521e7a,22,43),(0x14b4f7270fe9d695217bc0,22,54),(0x7cbaba452f1d47c943a78,22,58),(0x45a9c325f7e274b47d268,24,33),(0xc5a19e419f84f83568fd0,24,35),(0xc195b06bb2aa132b23384,24,50),(0x104df3920bee0eca9ef1b8,25,45),(0x2855cba4a2c80fe6d7077c,25,54),(0x26261b69fe9ba5ac620bd4,25,58),(0xb7ac95189621bf085ea4c,26,53),(0x10e2afb68661fc7d3da908,27,50),(0x47321c3a7d21c511cb44,28,43),(0x2ba08035a8dd4b296821a4,29,50),(0x16f974ab11565be2c1be54,30,53),(0x49ffa0f92539529a210cf8,31,36),(0x1086dc33242f9dc845532,32,43),(0xe8f166489edda00f09410,32,53),(0xc7ea70d15e64f0552bd60,32,56),(0x75600d51928df970d174,33,43),(0x1cad81870106c673cb938c,33,47),(0xa5481fd1e6acfc8e7438,33,57),(0xa69919ee1c9633ac83a3a8,35,45),(0x882d461225bca2c8ac37c0,35,55),(0x6246d1f1f9d42af9f88,38,43),(0x28c46c540c28775e84ed8,38,47),(0x227b33cde977912abdc5c,38,50),(0x14a47a14c19ca5c2828ee,38,53),(0x12a85b1b3525bb4b14a36,38,56),(0xde2f610a7a422325a5d,40,43),(0x95d6db6fad8db2aaa262,41,58),(0x7cdf1d8b93ea1707ae7d,43,58),(0x111de88a4e5590ac9e45ee,45,47),(0x152e3e7e34b53e313f49c8,46,46),(0x3911f811179a7ec4fea468,46,55),(0x104a9706280b374cfefcaa,46,56),(0x8fd771d3092f35a58c536,47,47),(0x431a68424b7b15ed94b43a,47,55),(0x6d2d0ce1f08ac56198668,48,55),(0x36a1d147d2b6b499fe7f0e,50,50),(0x5ae5c5b355a06845d5f68,50,52),(0x3062e7fc41fff818922e2,50,54),(0x4919b822019d0f5aa511ae,53,54),(0x1a28ca0bd63aa06d01c656,53,58),(0x60811bca01f3765419942,54,54),(0x39be792ec47017c146efc6,54,55),(0x2e71aa94db0ad00524f79e,56,58),(0x30cc14168a2a47c4ba9176,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3795 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3795

namespace W113Vega13.C08.N3796
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3796
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3796.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x10333a0f,0x200100111100,[.raw 2 0x3fdf55f 10 0x1380203040130020c04]⟩,⟨2,0xaa232ba,0x2101110000,[.raw 2 0x3fdd5ff 19 0x132020a3705350221021a0218040e140c0f0f]⟩,⟨2,0x3c3f840,0x1002101110000,[.raw 2 0x1fdd5ff 10 0x132020c040137020204]⟩,⟨2,0x186c371,0x1201110000,[.raw 2 0x3f7d5ff 33 0x132022d38373705350f2d032b0221301f021a021818140c10040e02de0c01871b]⟩,⟨2,0x202fdae,0x20110101100,[.raw 2 0x3fd775f 8 0x13302012e020c04]⟩,⟨2,0x3484cf7,0x110210001111,[.raw 2 0x35f7f55 34 0x2d38373705350f2d032b0221301f021a021818140c10040e500c01871b0132020c04]⟩,⟨2,0x18df479,0x1110210001111,[.raw 2 0x15f7f55 33 0x2d38373705350f2d032b0221301f021a021818140c10040e02de0c01871b013202]⟩,⟨2,0x307fb50,0x1112010001111,[.raw 2 0x15f7f55 19 0xa3705350221021a0218040e140c0f0f013202]⟩,⟨2,0x680d2ef,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x6ce750c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x6ff7d3,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013302]⟩,⟨2,0xc5ae10,0x1011011020011,[.raw 2 0x1d75ff5 10 0x134020c040138020304]⟩,⟨2,0x15fbb2a,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013502]⟩,⟨2,0x1b4be10,0x1021011010011,[.raw 2 0x1f75df5 8 0x134020c04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3796.length) := [(0xc14ae,0,0),(0x1829f9,0,1),(0x1828e5,0,2),(0x182ab6,0,3),(0x182b61,0,4),(0x182aad,0,5),(0x182afa,0,6),(0x182a5b,0,7),(0x182c42,0,8),(0x1829af,0,9),(0x1828cb,0,10),(0x182a6f,0,11),(0x182b00,0,12),(0xc1548,1,1),(0x182a6a,1,2),(0x182a53,1,3),(0x1829e8,1,4),(0x182a6d,1,5),(0x182a71,1,6),(0x182a78,1,7),(0x182a8b,1,8),(0x182a81,1,9),(0x182a9f,1,10),(0x182a66,1,11),(0x182a66,1,12),(0x1e8e02cf,1,14),(0x2674993b,1,20),(0xb4aa106,1,22),(0xacba085,1,27),(0x45bdff,1,28),(0x38199528,1,37),(0x1d543de,1,42),(0x375c8af7,1,46),(0x1e3ae2c3,1,50),(0x2955f112,1,54),(0xb8c0ea78,1,55),(0x6e264b4a,1,56),(0xc1635,2,2),(0x182b80,2,3),(0x182939,2,4),(0x183259,2,5),(0x181f8b,2,6),(0x182aec,2,7),(0x182bb0,2,8),(0x182651,2,9),(0x1824c4,2,10),(0x182829,2,11),(0x182a43,2,12),(0xc1506,3,3),(0x182a77,3,4),(0x182ac2,3,5),(0x1829d4,3,6),(0x18296f,3,7),(0x1829af,3,8),(0x182a73,3,9),(0x182a78,3,10),(0x182a4d,3,11),(0x5e24f60,3,12),(0x178a8c31,3,13),(0x43682eb9,3,16),(0x3f13e550,3,24),(0x91f65b8,3,25),(0xf5cc4171,3,35),(0xa7d1f8f,3,50),(0x1849cc28,3,54),(0x25d8e1f5,3,55),(0x5211a8a7,3,56),(0xc150b,4,4),(0x1828aa,4,5),(0x182b41,4,6),(0x182bab,4,7),(0x18288d,4,8),(0x182b16,4,9),(0x182c5e,4,10),(0x182ad3,4,11),(0x1828e8,4,12),(0xc18a0,5,5),(0x182194,5,6),(0x1827b2,5,7),(0x182732,5,8),(0x18298f,5,9),(0x182726,5,10),(0x18286f,5,11),(0x182989,5,12),(0xc1a25,6,6),(0x183002,6,7),(0x182dfa,6,8),(0x182996,6,9),(0x1831ab,6,10),(0x182a69,6,11),(0x1828d9,6,12),(0x8891a00,6,20),(0x1ed3c2b6,6,24),(0x79d62d2d,6,33),(0x4bc905a,6,46),(0x885c335f,6,55),(0xc144b,7,7),(0x182c3b,7,8),(0x182ae1,7,9),(0x182b54,7,10),(0x182a15,7,11),(0x182b65,7,12),(0xc1433,8,8),(0x182a42,8,9),(0x1830f1,8,10),(0x182854,8,11),(0x1827d4,8,12),(0xc15f4,9,9),(0x182804,9,10),(0x182d9b,9,11),(0x182bac,9,12),(0xc1619,10,10),(0x1828ae,10,11),(0x182b99,10,12),(0xc174d,11,11),(0x182c12,11,12),(0xfa33df3,12,12),(0x229e7556,12,24),(0x3e6ebc8,12,25),(0x5d740e42,12,50),(0x1b932e1,13,43),(0xacd478,15,43),(0xa6cd0b,17,43),(0x15d49db,18,43),(0xca8bcb,19,43),(0xf9379f,20,43),(0x17df34aa,20,47),(0x3d7f945,21,24),(0x30b3a1a,22,56),(0x2b304c4d,24,35),(0x1abd71b,24,36),(0xa4b37,24,43),(0x1336e623,24,48),(0x1bb7873e,24,50),(0x79fb61b,24,53),(0x7a58488,25,33),(0x377d82,26,43),(0xf4955,28,43),(0x6d35b6,29,43),(0x268cfbdc,32,36),(0xffc1bd9,32,53),(0x23ec1575,32,55),(0x2fd7f81,33,35),(0x10899f2a,33,47),(0xd24f97a,33,50),(0x10056b1,34,43),(0x18f20de5,35,55),(0x9c9c3141,35,56),(0xca12e67f,36,56),(0x9de40b,43,47),(0x35ee715,43,55),(0x6f32d3a,45,50),(0x1470d4c4,47,50),(0x63c16528,50,50),(0x1413fc37,50,56),(0x79ff796,52,55),(0x26c2310,53,54),(0x1e24d911,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4376c,![3,0,0,0,8,-38,31,-14,7,40,-23,28,10]),(94689,![0,0,31,0,-5,22,-40,-15,-23,16,-35,18,11]),(0xc3f88,![19,0,12,0,-17,-18,-3,14,-40,17,32,5,-13]),(0x35f5c,![5,0,35,-4,9,-9,25,-40,-27,35,-7,21,23]),(0x1017af,![5,0,-28,-6,2,-40,36,18,7,10,12,14,1]),(0x16157d,![2,0,16,-12,-9,-4,2,-2,-9,3,18,1,-40]),(0x1dfe88,![3,0,-7,0,9,-24,26,-20,-24,40,-3,35,19]),(0xdf0c88,![1,0,-1,0,-1,-3,3,2,0,1,4,-2,-3])]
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
theorem conclusion : AffineWireTree.Solves t3796 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3796

namespace W113Vega13.C08.N3797
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3797
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3797.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x370ec,0x1200100111100,[.raw 2 0x1fdf55f 21 0x2834012b0820081802110210080d28012d11013002]⟩,⟨2,0x22dc1,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013102]⟩,⟨2,0x1a8cc,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013302]⟩,⟨2,0x19fb2,0x1201110000,[.raw 2 0x3f7d5ff 25 0x132026e34052b0221301f0218301404120610040e2e0d7d15]⟩,⟨2,90802,0x20110101100,[.raw 2 0x3fd775f 8 0x13302012e020c04]⟩,⟨2,14023,0x211011010001,[.raw 2 0x3d75dfd 13 0x1930012b012619070134020104]⟩,⟨2,64819,0x1001011210011,[.raw 2 0x1f75df5 30 0x12901260a210a1e141a40190a170a150a130a0d01d21501340133012e06]⟩,⟨2,0x3c46a,0x1001011210001,[.raw 2 0x1f75dfd 27 0x193419331932022b012801261e19140e32034b130134012e012706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3797.length) := [(1286,0,0),(1830,0,1),(1027,0,2),(838,0,3),(1394,0,4),(777,0,5),(1102,0,6),(946,0,7),(760,0,8),(1196,0,9),(522,0,10),(685,0,11),(1189,0,12),(393,1,1),(1037,1,2),(1043,1,3),(2030,1,4),(1040,1,5),(1058,1,6),(1038,1,7),(993,1,8),(0x16ccd3,1,9),(1040,1,10),(1031,1,11),(0x9a5aa,1,12),(0x34c94,1,13),(0x525fb,1,18),(0x100bc5,1,20),(0x79d0a,1,22),(0xf2013,1,45),(0x1b5024,1,46),(0x105672,1,48),(0x33460c,1,50),(0x4eb36c,1,52),(758,2,2),(0x328c59,2,3),(943,2,4),(1292,2,5),(1507,2,6),(1421,2,7),(1112,2,8),(1513,2,9),(960,2,10),(1065,2,11),(1689,2,12),(0x4664f,2,25),(649,3,3),(1053,3,4),(1310,3,5),(0x112f329,3,6),(1310,3,7),(1271,3,8),(1264,3,9),(1293,3,10),(1280,3,11),(1318,3,12),(0x155a8e,3,13),(0xd8c3d,3,24),(0x102d59,3,25),(64004,3,27),(0x36499,3,31),(0xcb50d,3,33),(54994,3,38),(0x35aa1,3,45),(0x1055d7,3,48),(0x20ee56,3,50),(384,4,4),(1041,4,5),(981,4,6),(960,4,7),(1272,4,8),(1052,4,9),(1254,4,10),(1289,4,11),(770,4,12),(655,5,5),(1270,5,6),(1297,5,7),(1310,5,8),(1270,5,9),(1361,5,10),(1328,5,11),(1246,5,12),(763,6,6),(1398,6,7),(1108,6,8),(1529,6,9),(980,6,10),(1083,6,11),(1655,6,12),(0x2d3305,6,14),(0x1e04ce,6,20),(0x96204,6,29),(0x49170,6,43),(88452,6,46),(0x243c7b,6,48),(0x7a16bc,6,50),(0x28db8d,6,52),(679,7,7),(1212,7,8),(1382,7,9),(1182,7,10),(1199,7,11),(1537,7,12),(677,8,8),(1081,8,9),(1513,8,10),(1410,8,11),(1095,8,12),(757,9,9),(879,9,10),(1010,9,11),(1679,9,12),(924,10,10),(1653,10,11),(769,10,12),(757,11,11),(948,11,12),(824,12,12),(0x3998a,12,14),(0x145ddc,12,24),(0x147f54,12,26),(0x7fe86,12,35),(3994,12,43),(0x542ba,12,52),(0x2ae65,13,14),(39461,13,31),(32254,13,33),(33630,13,43),(0x509e8,13,46),(0x8286c,13,50),(0x834ed,13,52),(0x1c4a7,14,14),(39042,14,25),(0x21165,14,31),(0xd72ed,14,50),(47898,17,43),(22699,21,43),(0x6d4ec,22,24),(4224,22,43),(33546,23,43),(43214,24,25),(32174,24,35),(0xa2c9e,24,36),(11632,24,43),(0xb75e0,24,46),(0x111675,24,48),(0x12891a,24,50),(0x18e49f,24,52),(41506,25,33),(0x26fad,25,52),(27334,29,43),(0x24bcb,32,36),(0x4863b,32,50),(0xed7bf,32,52),(0x23e02,33,48),(61256,35,49),(328,38,43),(558,43,43),(8820,43,50),(71016,47,52),(0xd92b4,49,52),(0x120137,50,50),(0x50d48,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(26355,![1,0,-1,0,-2,-1,0,2,1,1,-4,2,-4]),(0x1ee37,![1,0,0,0,-2,2,-2,4,0,-4,0,-2,0]),(536,![26,0,25,0,-15,-3,23,12,-18,26,-40,-26,39]),(37599,![0,0,0,0,1,0,0,-1,0,-1,0,0,4]),(3772,![3,0,4,0,-8,-4,5,13,5,10,-3,-4,-40]),(965,![21,0,18,0,-28,8,-16,21,8,-40,-25,-5,6])]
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
theorem conclusion : AffineWireTree.Solves t3797 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3797

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve3797 : AffineWireTree.Solves t3797 goal := N3797.conclusion
theorem solve3796 : AffineWireTree.Solves t3796 goal := N3796.conclusion
theorem solve3795 : AffineWireTree.Solves t3795 goal := N3795.conclusion
theorem solve3794 : AffineWireTree.Solves t3794 goal := N3794.conclusion
theorem solve3793 : AffineWireTree.Solves t3793 goal := N3793.conclusion
theorem solve3792 : AffineWireTree.Solves t3792 goal := AffineWireTree.combine t3792 l3792 goal solve3793 solve3794
theorem solve3791 : AffineWireTree.Solves t3791 goal := AffineWireTree.combine t3791 l3791 goal solve3792 solve3795
theorem solve3790 : AffineWireTree.Solves t3790 goal := N3790.conclusion
theorem solve3789 : AffineWireTree.Solves t3789 goal := AffineWireTree.combine t3789 l3789 goal solve3790 solve3791
theorem solve3788 : AffineWireTree.Solves t3788 goal := AffineWireTree.combine t3788 l3788 goal solve3789 solve3796
theorem solve3787 : AffineWireTree.Solves t3787 goal := N3787.conclusion
theorem solve3786 : AffineWireTree.Solves t3786 goal := N3786.conclusion
theorem solve3785 : AffineWireTree.Solves t3785 goal := N3785.conclusion
theorem solve3784 : AffineWireTree.Solves t3784 goal := N3784.conclusion
theorem solve3783 : AffineWireTree.Solves t3783 goal := AffineWireTree.combine t3783 l3783 goal solve3784 solve3785
theorem solve3782 : AffineWireTree.Solves t3782 goal := N3782.conclusion
theorem solve3781 : AffineWireTree.Solves t3781 goal := AffineWireTree.combine t3781 l3781 goal solve3782 solve3783
theorem solve3780 : AffineWireTree.Solves t3780 goal := N3780.conclusion
theorem solve3779 : AffineWireTree.Solves t3779 goal := AffineWireTree.combine t3779 l3779 goal solve3780 solve3781
theorem solve3778 : AffineWireTree.Solves t3778 goal := AffineWireTree.combine t3778 l3778 goal solve3779 solve3786
theorem solve3777 : AffineWireTree.Solves t3777 goal := N3777.conclusion
theorem solve3776 : AffineWireTree.Solves t3776 goal := AffineWireTree.combine t3776 l3776 goal solve3777 solve3778
theorem solve3775 : AffineWireTree.Solves t3775 goal := AffineWireTree.combine t3775 l3775 goal solve3776 solve3787
theorem solve3774 : AffineWireTree.Solves t3774 goal := AffineWireTree.combine t3774 l3774 goal solve3775 solve3788
theorem solve3773 : AffineWireTree.Solves t3773 goal := N3773.conclusion
theorem solve3772 : AffineWireTree.Solves t3772 goal := N3772.conclusion
theorem solve3771 : AffineWireTree.Solves t3771 goal := N3771.conclusion
theorem solve3770 : AffineWireTree.Solves t3770 goal := AffineWireTree.combine t3770 l3770 goal solve3771 solve3772
theorem solve3769 : AffineWireTree.Solves t3769 goal := AffineWireTree.combine t3769 l3769 goal solve3770 solve3773
theorem solve3768 : AffineWireTree.Solves t3768 goal := N3768.conclusion
theorem solve3767 : AffineWireTree.Solves t3767 goal := N3767.conclusion
theorem solve3766 : AffineWireTree.Solves t3766 goal := AffineWireTree.combine t3766 l3766 goal solve3767 solve3768
theorem solve3765 : AffineWireTree.Solves t3765 goal := AffineWireTree.combine t3765 l3765 goal solve3766 solve3769
theorem solve3764 : AffineWireTree.Solves t3764 goal := N3764.conclusion
theorem solve3763 : AffineWireTree.Solves t3763 goal := N3763.conclusion
theorem solve3762 : AffineWireTree.Solves t3762 goal := AffineWireTree.combine t3762 l3762 goal solve3763 solve3764
theorem solve3761 : AffineWireTree.Solves t3761 goal := AffineWireTree.combine t3761 l3761 goal solve3762 solve3765
theorem solve3760 : AffineWireTree.Solves t3760 goal := AffineWireTree.combine t3760 l3760 goal solve3761 solve3774
theorem solve3759 : AffineWireTree.Solves t3759 goal := N3759.conclusion
theorem solve3758 : AffineWireTree.Solves t3758 goal := N3758.conclusion
theorem solve3757 : AffineWireTree.Solves t3757 goal := N3757.conclusion
theorem solve3756 : AffineWireTree.Solves t3756 goal := N3756.conclusion
theorem solve3755 : AffineWireTree.Solves t3755 goal := AffineWireTree.combine t3755 l3755 goal solve3756 solve3757
theorem solve3754 : AffineWireTree.Solves t3754 goal := N3754.conclusion
theorem solve3753 : AffineWireTree.Solves t3753 goal := N3753.conclusion
theorem solve3752 : AffineWireTree.Solves t3752 goal := AffineWireTree.combine t3752 l3752 goal solve3753 solve3754
theorem solve3751 : AffineWireTree.Solves t3751 goal := N3751.conclusion
theorem solve3750 : AffineWireTree.Solves t3750 goal := N3750.conclusion
theorem solve3749 : AffineWireTree.Solves t3749 goal := AffineWireTree.combine t3749 l3749 goal solve3750 solve3751
theorem solve3748 : AffineWireTree.Solves t3748 goal := AffineWireTree.combine t3748 l3748 goal solve3749 solve3752
theorem solve3747 : AffineWireTree.Solves t3747 goal := AffineWireTree.combine t3747 l3747 goal solve3748 solve3755
theorem solve3746 : AffineWireTree.Solves t3746 goal := N3746.conclusion
theorem solve3745 : AffineWireTree.Solves t3745 goal := AffineWireTree.combine t3745 l3745 goal solve3746 solve3747
theorem solve3744 : AffineWireTree.Solves t3744 goal := AffineWireTree.combine t3744 l3744 goal solve3745 solve3758
theorem solve3743 : AffineWireTree.Solves t3743 goal := N3743.conclusion
theorem solve3742 : AffineWireTree.Solves t3742 goal := N3742.conclusion
theorem solve3741 : AffineWireTree.Solves t3741 goal := N3741.conclusion
theorem solve3740 : AffineWireTree.Solves t3740 goal := AffineWireTree.combine t3740 l3740 goal solve3741 solve3742
theorem solve3739 : AffineWireTree.Solves t3739 goal := N3739.conclusion
theorem solve3738 : AffineWireTree.Solves t3738 goal := N3738.conclusion
theorem solve3737 : AffineWireTree.Solves t3737 goal := N3737.conclusion
theorem solve3736 : AffineWireTree.Solves t3736 goal := AffineWireTree.combine t3736 l3736 goal solve3737 solve3738
theorem solve3735 : AffineWireTree.Solves t3735 goal := N3735.conclusion
theorem solve3734 : AffineWireTree.Solves t3734 goal := AffineWireTree.combine t3734 l3734 goal solve3735 solve3736
theorem solve3733 : AffineWireTree.Solves t3733 goal := N3733.conclusion
theorem solve3732 : AffineWireTree.Solves t3732 goal := AffineWireTree.combine t3732 l3732 goal solve3733 solve3734
theorem solve3731 : AffineWireTree.Solves t3731 goal := AffineWireTree.combine t3731 l3731 goal solve3732 solve3739
theorem solve3730 : AffineWireTree.Solves t3730 goal := AffineWireTree.combine t3730 l3730 goal solve3731 solve3740
theorem solve3729 : AffineWireTree.Solves t3729 goal := AffineWireTree.combine t3729 l3729 goal solve3730 solve3743
theorem solve3728 : AffineWireTree.Solves t3728 goal := AffineWireTree.combine t3728 l3728 goal solve3729 solve3744
theorem solve3727 : AffineWireTree.Solves t3727 goal := AffineWireTree.combine t3727 l3727 goal solve3728 solve3759
theorem solve3726 : AffineWireTree.Solves t3726 goal := AffineWireTree.combine t3726 l3726 goal solve3727 solve3760
theorem solve3725 : AffineWireTree.Solves t3725 goal := AffineWireTree.combine t3725 l3725 goal solve3726 solve3797
theorem solve3724 : AffineWireTree.Solves t3724 goal := N3724.conclusion
theorem solve3723 : AffineWireTree.Solves t3723 goal := N3723.conclusion
theorem solve3722 : AffineWireTree.Solves t3722 goal := AffineWireTree.combine t3722 l3722 goal solve3723 solve3724
theorem solve3721 : AffineWireTree.Solves t3721 goal := N3721.conclusion
theorem solve3720 : AffineWireTree.Solves t3720 goal := N3720.conclusion
theorem solve3719 : AffineWireTree.Solves t3719 goal := AffineWireTree.combine t3719 l3719 goal solve3720 solve3721
theorem solve3718 : AffineWireTree.Solves t3718 goal := N3718.conclusion
theorem solve3717 : AffineWireTree.Solves t3717 goal := N3717.conclusion
theorem solve3716 : AffineWireTree.Solves t3716 goal := AffineWireTree.combine t3716 l3716 goal solve3717 solve3718
theorem solve3715 : AffineWireTree.Solves t3715 goal := AffineWireTree.combine t3715 l3715 goal solve3716 solve3719
theorem solve3714 : AffineWireTree.Solves t3714 goal := N3714.conclusion
theorem solve3713 : AffineWireTree.Solves t3713 goal := AffineWireTree.combine t3713 l3713 goal solve3714 solve3715
theorem solve3712 : AffineWireTree.Solves t3712 goal := N3712.conclusion
theorem solve3711 : AffineWireTree.Solves t3711 goal := N3711.conclusion
theorem solve3710 : AffineWireTree.Solves t3710 goal := AffineWireTree.combine t3710 l3710 goal solve3711 solve3712
theorem solve3709 : AffineWireTree.Solves t3709 goal := AffineWireTree.combine t3709 l3709 goal solve3710 solve3713
theorem solve3708 : AffineWireTree.Solves t3708 goal := AffineWireTree.combine t3708 l3708 goal solve3709 solve3722
theorem solve3707 : AffineWireTree.Solves t3707 goal := AffineWireTree.combine t3707 l3707 goal solve3708 solve3725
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
    have v1212 : Valid t1212 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 5255 (by decide))
    have e1212 : evalLinear l1212 x = signedMass w 5294 := eval_mask w 5294 l1212 (by decide +kernel)
    have v3354 : Valid t3354 x := by
      refine push_valid 38 t1212 ⟨negLinear l1212, true⟩ x v1212 ?_
      change 0 < evalLinear (negLinear l1212) x
      rw [evalLinear_neg, e1212]
      exact neg_pos.mpr (hneg 5294 (by decide))
    have e3354 : evalLinear l3354 x = signedMass w 3667 := eval_mask w 3667 l3354 (by decide +kernel)
    have v3355 : Valid t3355 x := by
      refine push_valid 38 t3354 ⟨l3354, false⟩ x v3354 ?_
      change 0 ≤ evalLinear l3354 x
      rw [e3354]
      exact hpos 3667 (by decide)
    have e3355 : evalLinear l3355 x = signedMass w 6520 := eval_mask w 6520 l3355 (by decide +kernel)
    have v3356 : Valid t3356 x := by
      refine push_valid 38 t3355 ⟨l3355, false⟩ x v3355 ?_
      change 0 ≤ evalLinear l3355 x
      rw [e3355]
      exact hpos 6520 (by decide)
    have e3356 : evalLinear l3356 x = signedMass w 4412 := eval_mask w 4412 l3356 (by decide +kernel)
    have v3596 : Valid t3596 x := by
      refine push_valid 38 t3356 ⟨negLinear l3356, true⟩ x v3356 ?_
      change 0 < evalLinear (negLinear l3356) x
      rw [evalLinear_neg, e3356]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e3596 : evalLinear l3596 x = signedMass w 2643 := eval_mask w 2643 l3596 (by decide +kernel)
    have v3706 : Valid t3706 x := by
      refine push_valid 38 t3596 ⟨negLinear l3596, true⟩ x v3596 ?_
      change 0 < evalLinear (negLinear l3596) x
      rw [evalLinear_neg, e3596]
      exact neg_pos.mpr (hneg 2643 (by decide))
    have e3706 : evalLinear l3706 x = signedMass w 880 := eval_mask w 880 l3706 (by decide +kernel)
    have v3707 : Valid t3707 x := by
      refine push_valid 38 t3706 ⟨l3706, false⟩ x v3706 ?_
      change 0 ≤ evalLinear l3706 x
      rw [e3706]
      exact hpos 880 (by decide)
    exact solve3707 x (fun j => hw.nonneg _) (weights_mass w hw) v3707
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
