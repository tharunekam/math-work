import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
def t14847 := AffineClosure.negative t12105 l12105
def l14847 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t14848 := AffineClosure.positive t14847 l14847
def l14848 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t15196 := AffineClosure.negative t14848 l14848
def l15196 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15600 := AffineClosure.negative t15196 l15196
def l15600 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t15601 := AffineClosure.positive t15600 l15600
def l15601 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15602 := AffineClosure.positive t15601 l15601
def l15602 : Linear 13 := ![-1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15603 := AffineClosure.positive t15602 l15602
def l15603 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15604 := AffineClosure.positive t15603 l15603
def t15605 := AffineClosure.negative t15603 l15603
def t15606 := AffineClosure.negative t15602 l15602
def l15606 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t15607 := AffineClosure.positive t15606 l15606
def t15608 := AffineClosure.negative t15606 l15606
def t15609 := AffineClosure.negative t15601 l15601
def l15609 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t15610 := AffineClosure.positive t15609 l15609
def t15611 := AffineClosure.negative t15609 l15609
def l15611 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t15612 := AffineClosure.positive t15611 l15611
def l15612 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t15613 := AffineClosure.positive t15612 l15612
def t15614 := AffineClosure.negative t15612 l15612
def l15614 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15615 := AffineClosure.positive t15614 l15614
def t15616 := AffineClosure.negative t15614 l15614
def l15616 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t15617 := AffineClosure.positive t15616 l15616
def t15618 := AffineClosure.negative t15616 l15616
def t15619 := AffineClosure.negative t15611 l15611
def l15619 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t15620 := AffineClosure.positive t15619 l15619
def t15621 := AffineClosure.negative t15619 l15619
def t15622 := AffineClosure.negative t15600 l15600
def l15622 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t15623 := AffineClosure.positive t15622 l15622
def l15623 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,1,1]
def t15624 := AffineClosure.positive t15623 l15623
def l15624 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15625 := AffineClosure.positive t15624 l15624
def l15625 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t15626 := AffineClosure.positive t15625 l15625
def t15627 := AffineClosure.negative t15625 l15625
def l15627 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t15628 := AffineClosure.positive t15627 l15627
def t15629 := AffineClosure.negative t15627 l15627
def t15630 := AffineClosure.negative t15624 l15624
def l15630 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t15631 := AffineClosure.positive t15630 l15630
def t15632 := AffineClosure.negative t15630 l15630
def l15632 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t15633 := AffineClosure.positive t15632 l15632
def t15634 := AffineClosure.negative t15632 l15632
def l15634 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t15635 := AffineClosure.positive t15634 l15634
def t15636 := AffineClosure.negative t15634 l15634
def t15637 := AffineClosure.negative t15623 l15623
def l15637 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t15638 := AffineClosure.positive t15637 l15637
def l15638 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15639 := AffineClosure.positive t15638 l15638
def t15640 := AffineClosure.negative t15638 l15638
def l15640 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t15641 := AffineClosure.positive t15640 l15640
def t15642 := AffineClosure.negative t15640 l15640
def t15643 := AffineClosure.negative t15637 l15637
def t15644 := AffineClosure.negative t15622 l15622
def l15644 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t15645 := AffineClosure.positive t15644 l15644
def t15646 := AffineClosure.negative t15644 l15644
def l15646 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t15647 := AffineClosure.positive t15646 l15646
def t15648 := AffineClosure.negative t15646 l15646
def l15648 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t15649 := AffineClosure.positive t15648 l15648
def t15650 := AffineClosure.negative t15648 l15648
def l15650 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t15651 := AffineClosure.positive t15650 l15650
def t15652 := AffineClosure.negative t15650 l15650
def l15652 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,1]
def t15653 := AffineClosure.positive t15652 l15652
def t15654 := AffineClosure.negative t15652 l15652
end W113Vega13.C00

namespace W113Vega13.C00.N15604
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15604
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15604.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x10094755353b07939d6,0x110101002111,[.raw 2 0x35ddfd5 6 0x13002013202]⟩,⟨2,0xfa1b69f0c2ab7392ac,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013202]⟩,⟨2,0x4d980272a16b5b2e,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x21c3b3d0faca43b19d2,0x120101011000,[.raw 2 0x37ddd7f 10 0x13302012b0222020206]⟩,⟨2,0x8280bf2a70626cf1dc,0x1001020111000,[.raw 2 0x1f7f57f 21 0x132023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x68f624b68b6e27c098,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012b02]⟩,⟨2,0x763a679f1b124c3882,0x1001020111001,[.raw 2 0x1f7f57d 30 0x13202000408812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x12242841a5a5a957942,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013102]⟩,⟨2,0x16bd96e4b6a7e560ac,0x1021010100111,[.raw 2 0x1f777d5 10 0x12b0222020206013302]⟩,⟨2,0x8b85a5b70d21184c18,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩,⟨2,0xadecb9f15b28d2f9a,0x1001010112000,[.raw 2 0x1f775ff 6 0x13202013002]⟩,⟨2,0xaf4a4289b16e4444be,0x110020001110,[.raw 2 0x35fff57 33 0x1360201962c7d2b032a072801c824281d4619641828170a150a0e02ac0003a919]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15604.length) := [(0xfc0cafacb4ef1a3c6ee,0,49),(0x5aa3b1b5c5de2c4ee90,2,19),(0x58614e53d267a7a158,2,39),(0x8e0578c370eba485e78,12,17),(0x3e6d73e693bc68a053c,12,18),(0x7dd45e61e186c6c328,12,26),(0x8af6bb2bb40c9e17364,12,31),(0x2707f6e359ead3d68,12,39),(0x56fa52930c6a8a3e16,13,51),(0xba8d91cf89cca41dd4,14,19),(0x1245fadafa058e6a304,14,29),(0x6c1d77de8d2004c7704,14,36),(0x18e888644499906d18a,14,48),(0x50a1948e96a4dbcad6a,14,54),(0x138ede699b110376478,17,29),(0x20d1743abb445476fa8,17,34),(0xf441dc0486fc8822ec,17,36),(0x75e93a7e8892667406,17,44),(0x32516d4dd36bfda7b54,17,54),(0xe46ef87b0d3983f190,18,29),(0x8b4f83f4bd22124a48,18,50),(0x7848f24204b2092c96,18,52),(0x8b626762bebb6647ca,20,43),(0x1275bba28c740031650,20,53),(0x64bbfae4a393d547858,22,34),(0x270afb3e08e8b18283a,22,54),(0x1dcae456ccdf55c4ac,23,34),(0x4868a24d4cf643dd00,24,24),(0x5e167e4a093b789660,24,34),(0xe5dee8a7138cfb7f6,24,39),(0x273ba3b42958ae332,24,42),(0x139b44a2053a9a45d02,24,44),(0x408e409d6ba3ccdcfe,24,50),(0x1099d23113d7eaa30b0,24,53),(0xfe38c234cbf498378c,25,29),(0x23f3e67605f824aa50,25,33),(0x12fcb37e0a2257985c,26,29),(0x2de9f47380a4d87ec84,26,34),(0x4b7536ac71a7ba5c6f8,26,46),(0x174bf68a37561bfe70e,26,54),(0x1a52e705a66ff78590,28,29),(0x3bdbf31b76f874c9b8,28,34),(0x839e831c402fd59bd0,28,36),(0xcb0a5bc7d7a84fbe3c,29,31),(0x851b9c219ac80764c8,29,32),(0x126ce207ca4ad91d0f4,29,33),(0x9d636ca2269e6d6ba,29,39),(0xe7964fed4b1192278,29,40),(0xc7cbce4b7839d071e0,29,54),(0x301dde53750cf620074,31,34),(0x709ff647b473116e208,32,36),(0x30234dc1149e1f39e5c,33,36),(0xdf309db20d09d9111c,33,43),(0x26d894c13ce204f960,33,51),(0x2f6cf48f6f6e8f075ac,33,54),(0x948f15cc23c4eea564,34,39),(0x89296a404ba1664b2b6,34,48),(0x2d5af79e9c4fa3bbaa,36,38),(0x7ed249455f2e33884aa,36,43),(0x852427bb3f703e949d8,36,48),(0x234d0b0036a0a016998,36,51),(0xa432f50133963aece6,39,44),(0x28cf5f5b6d2d57b497,39,53),(0x68a52d7d207067e87,40,51),(0x1a87e177568957edfd,40,53),(0xfd058f10a8515ade66,42,43),(0x7b580093b7f23b55a8,42,48),(0x4c8a24935e1817499b9,43,43),(0x23f495a165dd8fffede,44,44),(0x4a116bb49f7cf57fd9a,44,49),(0xdea601b4fe850a3ba0,46,50),(0x66c2ec7ce6c73138ff,46,51),(0x46a975230c71bb3b03a,47,48),(0x2e2655165f22007b7c8,49,53),(0x5f06c15991624ba2025,51,51),(0xd7981975d82a5011e7,51,52),(0xf03f49a28c5523a142,51,53),(0x2a3a07071859d351943,52,52),(0x1481b237e42dad6de22,53,53)]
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
theorem conclusion : AffineWireTree.Solves t15604 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15604

namespace W113Vega13.C00.N15605
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15605
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15605.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2e72e,0x110101002111,[.raw 2 0x35ddfd5 6 0x13002013202]⟩,⟨2,34291,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩,⟨2,88515,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013102]⟩,⟨2,5285,0x100101211000,[.raw 2 0x37ddd7f 10 0x13102012b0222020206]⟩,⟨2,0x51c4a,0x120101011000,[.raw 2 0x37ddd7f 10 0x13302012b0222020206]⟩,⟨2,0x1cf42,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012b02]⟩,⟨2,23919,0x120100111100,[.raw 2 0x37df55f 10 0x1330222020206012b02]⟩,⟨2,21295,0x110020001111,[.raw 2 0x35fff55 25 0x1340214330a3205310a2c0f2b012a0a24021d08190c182315]⟩,⟨2,0x2c10a,0x110010001112,[.raw 2 0x35f7f57 6 0x13402013602]⟩,⟨2,2434,0x110010201110,[.raw 2 0x35f7f57 25 0x1e34053305320f31192f1e232822081402110a013215013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15605.length) := [(906,0,0),(3509,0,1),(3069,0,2),(2881,0,3),(4407,0,4),(3710,0,5),(3072,0,6),(3967,0,7),(4097,0,8),(4228,0,9),(2912,0,10),(2998,0,11),(3284,0,12),(1109,1,1),(0xc25f56,1,2),(3648,1,3),(3756,1,4),(4115,1,5),(3505,1,6),(3202,1,7),(3914,1,8),(3907,1,9),(3255,1,10),(3219,1,11),(3334,1,12),(0x9196e,1,44),(0x126043,1,54),(1700,2,2),(3896,2,3),(3484,2,4),(3918,2,5),(3492,2,6),(3624,2,7),(3947,2,8),(3020,2,9),(3241,2,10),(3223,2,11),(3308,2,12),(0x127308,2,19),(43391,2,39),(0x3ef6d,2,47),(0x241cff,2,49),(1399,3,3),(2710,3,4),(4103,3,5),(3267,3,6),(4296,3,7),(3718,3,8),(3339,3,9),(3587,3,10),(2721,3,11),(3040,3,12),(0x458f5f,3,34),(0x73ed5,3,36),(0x1910e5,3,53),(1175,4,4),(3916,4,5),(3766,4,6),(3444,4,7),(3183,4,8),(3758,4,9),(4119,4,10),(3247,4,11),(2877,4,12),(14903,4,39),(0x1d15db,4,49),(1441,5,5),(3213,5,6),(3282,5,7),(3188,5,8),(3159,5,9),(3350,5,10),(4098,5,11),(3936,5,12),(2098,6,6),(3298,6,7),(3549,6,8),(3244,6,9),(3438,6,10),(3588,6,11),(3125,6,12),(87596,6,29),(1703,7,7),(3288,7,8),(3141,7,9),(3477,7,10),(3749,7,11),(4146,7,12),(1698,8,8),(2863,8,9),(3698,8,10),(3884,8,11),(3322,8,12),(2354,9,9),(3667,9,10),(3747,9,11),(0xd8007,9,12),(1577,10,10),(3484,10,11),(3699,10,12),(1457,11,11),(2798,11,12),(2030,12,12),(88193,12,20),(0x101ac7,12,43),(0x29d7e9,12,48),(0x37c07b,12,49),(0x5fb81,14,43),(39326,14,53),(0x4f018,17,53),(69138,18,29),(0x32250,18,34),(0x20dfa,19,51),(13351,19,54),(0x4948c,20,34),(0x2b67f,20,47),(92833,20,52),(0x2d556,20,53),(0x39260,21,53),(4782,22,53),(0x8bbc3,24,34),(0x52295,24,46),(0x28e02,24,47),(0x25e1d,24,51),(0x8f540,24,53),(51776,25,29),(0xcdfc8,25,36),(0x1fdee,26,29),(0x29d09,26,51),(0x19646,29,33),(0x12d08c,29,43),(0x19ef1,29,45),(0x6b1ab,29,46),(0x3491d,29,48),(0x1020c9,29,49),(98528,29,54),(0x3db35,32,36),(0x117e5f,33,53),(28900,34,39),(0xc01a0,34,43),(0x3890d4,34,48),(0x219c87,35,36),(0x3b1458,36,43),(0xb9343,36,44),(0x7d6c1,36,45),(0x28c05,36,49),(0x347dc,36,50),(0x18da5f,36,51),(0x1b334f,36,54),(8632,39,44),(23291,39,54),(0x77074,43,43),(0x573b8,43,53),(0x10ac75,44,51),(0x1248c9,47,48),(30986,47,53),(0x88c5b,48,52),(0x3327a,49,54),(0x68174,50,50),(0x82b58,50,51),(0x5d08f,50,53),(0x14868f,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(622,![22,-23,-10,-15,-40,33,9,3,1,1,18,-20,-25]),(408,![40,-13,0,27,-6,-9,4,-19,-10,-10,5,18,16]),(1566,![14,7,-4,5,7,16,-40,-1,9,9,-7,2,-6]),(451,![25,20,-1,-40,-28,-40,-10,14,29,38,25,2,40]),(1010,![9,5,-3,40,33,-21,-1,-20,-15,-15,-5,27,12]),(2703,![26,40,24,-11,-24,-15,2,2,-20,-8,18,9,1]),(691,![7,6,-16,-9,8,-3,-8,-2,-16,40,2,-2,24]),(1186,![6,12,-17,-27,21,-5,25,-29,6,11,1,12,-40])]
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
theorem conclusion : AffineWireTree.Solves t15605 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15605

namespace W113Vega13.C00.N15607
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15607
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15607.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x432bca05e162ef042,0x110101020011,[.raw 2 0x35ddff5 25 0xa360a3505340533052f1424061d021a021019130132020204]⟩,⟨2,0x13e1525d849867c110,0x110101020001,[.raw 2 0x35ddffd 10 0x1360201320202020106]⟩,⟨2,0xbebb4831adfbcd076,0x110101002111,[.raw 2 0x35ddfd5 6 0x13002013202]⟩,⟨2,0x1d76ac04ba2caa282,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩,⟨2,0x690b1d1eebb0e7e40,0x100101211000,[.raw 2 0x37ddd7f 10 0x13102012b0222020206]⟩,⟨2,0x875b4788b21a74110,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012b02]⟩,⟨2,0x50cf9f6901d782d0,0x120100111100,[.raw 2 0x37df55f 10 0x1330222020206012b02]⟩,⟨2,0x11025ff402b7522b52,0x110020001111,[.raw 2 0x35fff55 25 0x1340214330a3205310a2c0f2b012a0a24021d08190c182315]⟩,⟨2,0x3c63d94483b23546e,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x71d9b5a3717b531c4,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013102]⟩,⟨2,0x5ea58091dcabe9c5c,0x1001020111000,[.raw 2 0x1f7f57f 21 0x132023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0xa2d9dfc5e4c8e5edc,0x1001010121100,[.raw 2 0x1f7775f 25 0x1320202040a360a3505340533052f1424061d021a02101913]⟩,⟨2,0xca1a393cbfe6fd92,0x1001120111000,[.raw 2 0x1f5f57f 19 0xa320a24011d011b0118011401120a0f012d02]⟩,⟨2,0x239885f67e8615e68,0x120101011000,[.raw 2 0x37ddd7f 10 0x13302012b0222020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15607.length) := [(0xd2997bbb0b450ea58,1,14),(0xaa348fa244f2df7bac,11,52),(0x24a010efb29e0c844,12,12),(0x24b4dfdff8cce57780,12,17),(0x1e74c3e3bad2999630,12,19),(0x41f7d03da14065c45c,12,24),(0x282ca247682b9e148,12,33),(0x2c1041719d7475778a,12,48),(0xff95dc579823fe25ce,12,52),(0x80a6787a13e47adfc,14,19),(0x8897e2054b999c0da,14,52),(0xd216269729dcf9d24,17,19),(0x2e60817066e54e4590,17,36),(0x3ae223ec02b55c0a,17,39),(0x1413b1672ae31fb46,17,52),(0xeb9a55268eca3a132,18,50),(0x29f1a192bbf9916b6c,18,51),(0x14c1c1d7f5004bfdf6,18,52),(0x7fd0d8f5aed537bc4,19,29),(0x16b81a2a74337ce812,19,52),(0x21fd18f0b5cbfb0078,19,53),(0x2de3fa9b6bea49a4c8,20,36),(0x97ce6e541c46cd2b8,20,43),(0x25d2d72bf077bdabd8,20,54),(0x869b907c08b3b841c,21,34),(0x3447fb84eba0e0aff0,21,36),(0xab0b074e446d3f760,21,49),(0x5804bcc254d846bc08,22,34),(0x11f64ca6b3b95b74e,22,42),(0xa392e0a88b22e3a2c,22,49),(0x172c8a1b70765c3b0c,22,54),(0x5378c470a48b0b0f0,24,24),(0x27a583db83b486f024,24,36),(0x416f617439362a058,24,39),(0x1062e56be609b8b772,24,44),(0x131a42957d4078f74,24,46),(0x15b5bb80518c2c7308,24,47),(0x3ae8df527568688124,24,50),(0xfe4bb6c2fecbb9ab2,26,47),(0xa4ec078a80eaa5d50,26,50),(0x17b5d171c479728514,27,34),(0x2a8934bcb29aff54a,27,47),(0x852883cd67bf0aa16,27,50),(0xad0814a388ba7d860,28,34),(0xee8f3e4c32dd10176,28,49),(0x3b6a74efa5d29b4c4,29,29),(0x1141b47ce53916e28c,29,34),(0x1a9b7728aa5750f364,29,36),(0xcfbc8f6fcab2c12a,29,39),(0x2001fd4725f03c02,29,42),(0x8534a5bdbda9f9176,29,43),(0x8823b30d2fb1bfb24,31,34),(0x23b458870a8979cdb8,32,36),(0x6be5538e6927640c8,32,49),(0xbaf6be884773dec3e,34,43),(0x2605bcf7be4c1b1a80,34,45),(0xb60be878fa3e70fa6a,34,48),(0x67527aa409c924806e,34,54),(0x3df9fa634ee86bf22,35,52),(0x12f47e02f2b8d0a8c6,36,46),(0x83ee9b1b2a9894beac,36,53),(0x22fbdc197211e8516,39,44),(0x26286ce389c3b66f7,39,47),(0x3b60512311e180068,39,48),(0x4dabaac76ca894432,42,43),(0x29d7637641629dd63,42,51),(0x3c98796c6b1a03ad,42,53),(0x7305d6a649c08ba7c2,43,43),(0x8cca84c7d47ef21862,43,54),(0x27cb1efeeb3264761,44,49),(0x3013fa466cc7e19778,46,48),(0x2f7028e964ee92ccb4,46,52),(0xb60d7a29c632b8ba63,47,48),(0x94686c37e9be0fa7a,48,50),(0x34d38d1d21e8c95178,49,54),(0x8097d76ce109904c9f,51,54),(0x1cd96e30a8a331132b,52,52),(0x22efefca51e98d1f7d,54,54)]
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
theorem conclusion : AffineWireTree.Solves t15607 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15607

namespace W113Vega13.C00.N15608
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15608
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15608.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,39512,0x110101002111,[.raw 2 0x35ddfd5 6 0x13002013202]⟩,⟨2,0x2e62b,0x1001020111000,[.raw 2 0x1f7f57f 21 0x132023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x1a153,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013102]⟩,⟨2,43622,0x1001010102110,[.raw 2 0x1f777d7 8 0x136020133020004]⟩,⟨2,44149,0x120101011000,[.raw 2 0x37ddd7f 10 0x13302012b0222020206]⟩,⟨2,0x2988d,0x110101012001,[.raw 2 0x35dddfd 8 0x133020004013602]⟩,⟨2,0x20ea5,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,46273,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012b02]⟩,⟨2,9134,0x100101211000,[.raw 2 0x37ddd7f 10 0x13102012b0222020206]⟩,⟨2,30878,0x1001120111000,[.raw 2 0x1f5f57f 19 0xa320a24011d011b0118011401120a0f012d02]⟩,⟨2,86084,0x110020001111,[.raw 2 0x35fff55 25 0x1340214330a3205310a2c0f2b012a0a24021d08190c182315]⟩,⟨2,27259,0x120100111100,[.raw 2 0x37df55f 10 0x1330222020206012b02]⟩,⟨2,71313,0x100120111100,[.raw 2 0x37df55f 26 0x2933432327d3101962c012a042932240a1d6418029313012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15608.length) := [(13530,0,0),(26425,0,1),(26179,0,2),(24999,0,3),(25906,0,4),(24778,0,5),(26519,0,6),(26133,0,7),(27007,0,8),(26318,0,9),(25873,0,10),(26694,0,11),(0x9df89,0,12),(0x57b73,0,18),(0x6c3cf4,0,34),(0x42311f,0,43),(0x2cee9b,0,46),(0x3c195,0,50),(13041,1,1),(26022,1,2),(25829,1,3),(26148,1,4),(25536,1,5),(26173,1,6),(25980,1,7),(26346,1,8),(26097,1,9),(25884,1,10),(26352,1,11),(26305,1,12),(12927,2,2),(25975,2,3),(26416,2,4),(26259,2,5),(26156,2,6),(25522,2,7),(25992,2,8),(25927,2,9),(25792,2,10),(26158,2,11),(25801,2,12),(0x1ec40a,2,34),(0x4a58c2,2,36),(16017,2,42),(50705,2,49),(0x7ea93,2,50),(13079,3,3),(25579,3,4),(26645,3,5),(25606,3,6),(26855,3,7),(25528,3,8),(26367,3,9),(26197,3,10),(24811,3,11),(26214,3,12),(0x12e214,3,34),(12515,4,4),(25804,4,5),(26121,4,6),(26560,4,7),(26443,4,8),(26004,4,9),(26600,4,10),(26074,4,11),(25759,4,12),(13106,5,5),(25724,5,6),(26266,5,7),(26098,5,8),(25933,5,9),(26451,5,10),(25996,5,11),(25371,5,12),(13230,6,6),(25415,6,7),(26627,6,8),(25752,6,9),(26102,6,10),(26895,6,11),(25560,6,12),(13270,7,7),(24867,7,8),(26396,7,9),(25462,7,10),(24890,7,11),(27259,7,12),(13148,8,8),(25564,8,9),(25830,8,10),(27045,8,11),(25528,8,12),(13073,9,9),(25981,9,10),(25616,9,11),(26653,9,12),(0x44289,9,34),(12851,10,10),(26112,10,11),(25817,10,12),(13579,11,11),(24967,11,12),(0xc6107,11,52),(13894,12,12),(0xbcf58,12,24),(0x1ae6c,12,25),(0xcb0ed,12,45),(0xc00c5,12,52),(0x482ccb,12,54),(9552,14,42),(0x40d65,14,54),(0x28d71,17,36),(0x2c380,18,29),(57333,18,34),(0x44a6d,18,36),(0x5227b,18,44),(0x3951d,18,51),(99570,18,52),(0x12b9c1,22,36),(0x60e72,22,47),(14963,22,50),(0xaf835,24,34),(0xaae36,24,36),(0x2499c,24,43),(0x46682,24,47),(0x8071b,24,49),(0x5c5f8,24,50),(0xa82b0,24,54),(69978,25,29),(0x1eee0,26,34),(18601,27,34),(0x2b655,28,34),(0xdff35,29,36),(13229,29,42),(34204,29,49),(0x6e651,29,50),(9486,29,53),(0x7910d,29,54),(0x78888,32,36),(0x7fc43,33,34),(0x531c0,34,49),(0x4e4d6,34,52),(0x2fdad1,34,54),(34875,36,42),(0xabd81,36,46),(0x5483a,36,48),(0xd22e5,36,51),(3638,39,52),(12498,42,52),(0x34ec3,43,43),(0x1cfed,44,46),(0x59479,44,51),(0x59fe4,44,54),(0x19d08,46,52),(0x326cd,46,54),(0x13fb66,47,48),(0x20eec,48,50),(0x21bb4,48,51),(0x54946,49,51),(0x2d7bb,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(204,![24,8,-16,14,25,40,1,-36,-39,-19,-14,-4,-11]),(0x2725b,![4,-3,-3,1,0,2,1,0,-1,-1,0,-1,0]),(2432,![0,11,5,-26,-40,9,4,18,9,-2,22,-18,-14]),(24978,![4,2,0,-2,0,-4,1,1,1,1,-1,1,4]),(615,![40,15,1,-21,-3,-35,7,12,14,12,-9,7,38]),(548,![14,-3,18,40,-21,-24,-14,13,-7,-21,24,24,-7]),(48010,![2,2,-1,0,1,0,-4,0,-1,3,0,1,-3]),(551,![13,4,6,-23,5,-3,22,-35,27,-16,3,40,-34])]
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
theorem conclusion : AffineWireTree.Solves t15608 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15608

namespace W113Vega13.C00.N15610
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15610
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15610.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x38b18,0x120101011000,[.raw 2 0x37ddd7f 10 0x13302012b0222020206]⟩,⟨2,61510,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩,⟨2,55561,0x100101211000,[.raw 2 0x37ddd7f 10 0x13102012b0222020206]⟩,⟨2,60207,0x1001020111000,[.raw 2 0x1f7f57f 21 0x132023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x243db,0x110101002111,[.raw 2 0x35ddfd5 6 0x13002013202]⟩,⟨2,3192,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013202]⟩,⟨2,0x29b47,0x1001020111001,[.raw 2 0x1f7f57d 30 0x13202000408812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,7337,0x1021010100111,[.raw 2 0x1f777d5 10 0x12b0222020206013302]⟩,⟨2,39115,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013102]⟩,⟨2,12404,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,30866,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013402]⟩,⟨2,0x2b897,0x1201101010001,[.raw 2 0x1f5ddfd 10 0x13502012f0222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15610.length) := [(2906,0,0),(0x461cf8,0,1),(4132,0,2),(4651,0,3),(4239,0,4),(4180,0,5),(4205,0,6),(4154,0,7),(3304,0,8),(4335,0,9),(4380,0,10),(4653,0,11),(4713,0,12),(0x7cd08,0,47),(2461,1,1),(0x29587b,1,2),(4856,1,3),(5014,1,4),(4197,1,5),(4176,1,6),(3949,1,7),(3599,1,8),(4345,1,9),(3610,1,10),(4682,1,11),(4610,1,12),(0x30a5f,1,22),(2945,2,2),(5143,2,3),(4795,2,4),(4131,2,5),(3802,2,6),(4416,2,7),(4235,2,8),(4054,2,9),(3240,2,10),(4346,2,11),(5154,2,12),(0x11c605,2,34),(0x234da3,2,53),(3104,3,3),(5462,3,4),(3498,3,5),(3529,3,6),(4129,3,7),(3844,3,8),(3473,3,9),(4003,3,10),(5351,3,11),(4529,3,12),(0xb4ea35,3,34),(0xef8d1,3,51),(3191,4,4),(3812,4,5),(4193,4,6),(3369,4,7),(3765,4,8),(4052,4,9),(3249,4,10),(5412,4,11),(3944,4,12),(0x1ee81,4,49),(2388,5,5),(4648,5,6),(4385,5,7),(4492,5,8),(4766,5,9),(4317,5,10),(3873,5,11),(4359,5,12),(2377,6,6),(4176,6,7),(4448,6,8),(4724,6,9),(4366,6,10),(4065,6,11),(4011,6,12),(2453,7,7),(4761,7,8),(4210,7,9),(4870,7,10),(3904,7,11),(4620,7,12),(2617,8,8),(4254,8,9),(4758,8,10),(3799,8,11),(4092,8,12),(2454,9,9),(4131,9,10),(3950,9,11),(4325,9,12),(0x30e991,9,36),(2892,10,10),(4081,10,11),(3929,10,12),(23783,10,49),(2551,11,11),(4071,11,12),(2565,12,12),(0x24afb,14,29),(209,17,29),(56610,17,50),(38619,17,53),(70427,18,29),(0x3b844,18,47),(0x2f2d7,20,47),(95499,21,29),(2244,21,53),(0x8057f,22,47),(0x29b41,22,53),(0x3b796,23,34),(0x33ffc,24,34),(7748,24,39),(0x36068,24,50),(0x47db7,24,51),(17109,25,29),(0x2707c,26,34),(0x24992,26,50),(0xe69a6,26,51),(0x44ae9,26,53),(2897,27,29),(0x4ee36,27,47),(70455,28,53),(0x34a31,29,35),(565,29,42),(0x52f5a,29,48),(0x63fcc,29,49),(0x4714b,29,52),(0x58d1b,31,47),(81503,31,51),(0x36555,32,34),(0x2ba62,33,50),(0x553c2,34,44),(0x5a98b,34,46),(0x4ef23,34,50),(9115,34,51),(0x77dfb,34,52),(0x14ee0e,35,36),(82646,35,53),(32662,36,39),(0x2131db,36,48),(0x19e044,36,49),(0x8ed3f,36,51),(20825,39,44),(13132,39,52),(0x2e179,43,47),(0x1aa56,43,48),(0xcbf4d,43,53),(0xa8e18,44,49),(0x50141,44,50),(0x397df,45,49),(0xb619e,47,48),(0x177361,47,49),(36539,47,52),(0x48ef9,49,50),(0x776a0,49,51),(0x192f9,50,50),(0xc516c,50,53),(0x13e23c,51,51),(0x123c58,51,53),(0xe8723,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(11810,![1,-4,-3,-3,-4,2,2,4,3,1,0,-2,-4]),(20413,![4,0,-4,2,-1,-1,-1,3,-1,-3,1,2,1]),(836,![11,21,25,40,40,-15,-14,-14,-21,-12,-27,24,7]),(687,![40,7,-26,10,-13,-6,-4,1,-22,-3,27,12,-1]),(408,![25,25,-7,-40,9,24,24,-25,-28,39,-36,-7,6]),(1048,![20,8,35,3,-33,3,-14,21,-4,-1,-9,-21,40])]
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
theorem conclusion : AffineWireTree.Solves t15610 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15610

namespace W113Vega13.C00.N15613
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15613
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15613.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x151581ce568828,0x110101020111,[.raw 2 0x35ddfd5 32 0x18c36018c2f192c022a01293221421d0a1a0a180a150a0f0a0d01f019013202]⟩,⟨2,0xeece614e616684,0x1001010121000,[.raw 2 0x1f7777f 32 0x13202018c36018c2f192c022a01293221421d0a1a0a180a150a0f0a0d01f019]⟩,⟨2,0x17ad86f91cd1ff8,0x101102111000,[.raw 2 0x375f57f 12 0x1310209040136012f012b06]⟩,⟨2,0xb9bbecdb8e1736,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1340132013006012d02]⟩,⟨2,0x73630e4efd4334,0x1001020111001,[.raw 2 0x1f7f57d 30 0x13202000408812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x1b5686eea95ae2c,0x1001120111001,[.raw 2 0x1f5f57d 27 0x5370a361432052b0a240a22021f021d041b02170a001417012f02]⟩,⟨2,0x159fc97cdac27c8,0x110101002111,[.raw 2 0x35ddfd5 6 0x13002013202]⟩,⟨2,0xab69cc82ad1eb4,0x110121000111,[.raw 2 0x35ddfd5 19 0x1936192f052d01290a240a1f0c1b3c0f013202]⟩,⟨2,0x15cdad6905cc06e,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1340201320130012d06]⟩,⟨2,0xfa429fa6580fc6,0x100102111100,[.raw 2 0x37df55f 10 0x1320130012c06012b02]⟩,⟨2,0xcb7b43b137b15a,0x2100100111100,[.raw 2 0x37df55f 10 0x1370136012f06012b02]⟩,⟨2,0x76141b99b60204,0x101101211000,[.raw 2 0x375dd7f 14 0x1310209040136012f012b022208]⟩,⟨2,0x97e1e5af0a0c08,0x111101020011,[.raw 2 0x355dff5 26 0x12a01290128012701261421461d141a01af1101360132012f06]⟩,⟨2,0x295a4039f1a0900,0x1001010112000,[.raw 2 0x1f775ff 6 0x13202013002]⟩,⟨2,0xbeada461bd2ba8,0x1001010120111,[.raw 2 0x1f777d5 21 0x536052f0a22021d021a02190218020e0a11013302]⟩,⟨2,0x3ecac563c0f2754,0x120101011000,[.raw 2 0x37ddd7f 23 0x133020536052f052b1422021d021802160215020e0f13]⟩,⟨2,0x5d36c76587e6b8,0x110101200111,[.raw 2 0x35ddfd5 27 0x2d361e35143119300f2f0a2d032a28230420121d04135017013202]⟩,⟨2,0xdb52bb457a625e,0x1021010100111,[.raw 2 0x1f777d5 23 0x536052f052b1422021d021802160215020e0f13013302]⟩,⟨2,0x897ceebbac8c24,0x1101101210001,[.raw 2 0x175ddfd 23 0x5340532052c0a240a22021d0412040e0a000f13013502]⟩,⟨2,0x1cf489eefcefaf6,0x110012001111,[.raw 2 0x35f7f55 10 0x1320130012d06013402]⟩,⟨2,0x9d7a21dbcb8420,0x110010201111,[.raw 2 0x35f7f55 12 0x1320130012d022208013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15613.length) := [(0x1f14587931d876c,1,14),(0x888f7f50aad8706,1,54),(0x2a1707e8cc62e3c,12,26),(0x6a75a74e321b9b0,13,48),(0xcc0842a2479136,13,55),(0xa461591b6bea066,14,43),(0xfa138f7c5f456e,14,47),(0x7bad975c9166130,14,55),(0x1ef42a95977ff7a,16,50),(0x8b6e86716d43a80,17,47),(0x4443335f31012de,17,55),(0x5847516004187a4,18,34),(0x105035122390be4,18,51),(0x19190f770569a64,19,29),(0x2b690a50acdce42,19,54),(0x31f5c6e09ad6cea,20,51),(0x84d52a31e8bbb4,20,52),(0x1084b3a385559e4,20,53),(0x63b727580d6a8b8,22,34),(0x79faa7582c6b12,22,43),(0x2fc799361cddc88,22,53),(0xdb74820be06aa4,23,34),(0x96fac8a7cdfab98,24,34),(0x4a3b92ebcef1dd8,24,49),(0x7ff43991fbb010e,24,53),(0xcc13bec2515b90,25,29),(0xbe106323e1dd04,25,55),(0x9720b111cd5c592,26,47),(0x40d1db660d24c28,26,54),(0xdcbabb1941a4c88,26,55),(0x85fd9fba631d5c,27,27),(0x4b1a27497fdac0,27,36),(0x16a3c7ef60d7ac4,28,34),(0x8904377632aa68c,28,36),(0x11a089fab5107c0,28,53),(0x39a7e98d9e24c4,29,29),(0x34127e1ea3c7350,29,33),(0x16713b12e5c40274,29,35),(0x5cc06148a5efe4a,29,43),(0x365d6a8dd45645e,29,46),(0x5bd61f26ab09394,29,49),(0xfb5945f358852f0,31,36),(0x5622397a3a78440,31,51),(0x61eadccaac0d390,32,55),(0x457638489d3e8a8,33,54),(0x4df390a388d3588,33,55),(0x2f781334cbd9a70,34,39),(0x2ef747bc033a0502,34,48),(0x56e5cd9cdb6d38a,34,52),(0x18667c58d138cc44,36,48),(0x4b8a3334228e2d8,36,49),(0x1179ac52eb37332,39,47),(0x94bf31d2985a19,39,54),(0x666463456eb7fc,40,50),(0xec15a474bcf280,42,52),(0x68a018c798790,42,53),(0x9a5aeb2fabb35e,46,50),(0xee303127efabf42,46,54),(0x62472308b341ce8,46,55),(0x41def1ee1d0c5265,47,48),(0x14b0fd099dba7f89,48,54),(0x9c7bff6227e5f64,49,51),(0x520465345165bc6,49,54),(0x94f7a86c5bca1b4,51,51),(0xd2265e4e24f6099,51,55),(0x194eca417c0af1e1,52,52),(0xb818d7d99fc9163,52,53),(0x20a25c4c9fa3dd0,52,55),(0x82bb241518d6f3,53,53),(0x222bd67c5057c79,53,54),(0xe8b7cfd65c45b84,54,55)]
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
theorem conclusion : AffineWireTree.Solves t15613 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15613

namespace W113Vega13.C00.N15615
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15615
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15615.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,59113,0x101102111000,[.raw 2 0x375f57f 12 0x1310209040136012f012b06]⟩,⟨2,0x1c113,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1340132013006012d02]⟩,⟨2,64801,0x1101102111000,[.raw 2 0x175f57f 24 0x2933301af3204290b27281a46136e126e1105d511013702]⟩,⟨2,63482,0x110101002111,[.raw 2 0x35ddfd5 6 0x13002013202]⟩,⟨2,35755,0x110101020111,[.raw 2 0x35ddfd5 32 0x18c36018c2f192c022a01293221421d0a1a0a180a150a0f0a0d01f019013202]⟩,⟨2,48955,0x110121000111,[.raw 2 0x35ddfd5 19 0x1936192f052d01290a240a1f0c1b3c0f013202]⟩,⟨2,0x1e15c,0x110101021000,[.raw 2 0x35ddf7f 21 0x133020536052f0a22021d021a02190218020e0a11]⟩,⟨2,22897,0x120101011000,[.raw 2 0x37ddd7f 27 0x133020a37053605342822021d0218041602150214060e020d1e17]⟩,⟨2,48796,0x111101020011,[.raw 2 0x355dff5 26 0x12a01290128012701261421461d141a01af1101360132012f06]⟩,⟨2,28347,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012b02]⟩,⟨2,16035,0x1101101210001,[.raw 2 0x175ddfd 23 0x5340532052c0a240a22021d0412040e0a000f13013502]⟩,⟨2,0x1fcc7,0x10010201110,[.raw 2 0x3df7f57 23 0x1350205340532052c0a240a22021d0412040e0a000f13]⟩,⟨2,15888,0x110010201111,[.raw 2 0x35f7f55 10 0x135020b020006013402]⟩,⟨2,66680,0x1001020111000,[.raw 2 0x1f7f57f 19 0x132021936192f052d01290a240a1f0c1b3c0f]⟩,⟨2,44323,0x1001010121000,[.raw 2 0x1f7777f 32 0x13202018c36018c2f192c022a01293221421d0a1a0a180a150a0f0a0d01f019]⟩,⟨2,18102,0x1011012000111,[.raw 2 0x1d77fd5 19 0x5370534052b022102180216040e0f0f013102]⟩,⟨2,92910,0x110012001111,[.raw 2 0x35f7f55 10 0x1320130012d06013402]⟩,⟨2,5479,0x110210001111,[.raw 2 0x35f7f55 8 0x138020004013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15615.length) := [(27470,0,0),(55348,0,1),(55180,0,2),(55058,0,3),(55214,0,4),(54918,0,5),(54994,0,6),(54812,0,7),(54829,0,8),(55045,0,9),(55064,0,10),(55138,0,11),(55232,0,12),(0xe87f8,0,50),(27050,1,1),(55425,1,2),(55313,1,3),(54411,1,4),(55513,1,5),(55342,1,6),(55257,1,7),(55270,1,8),(54230,1,9),(54832,1,10),(54910,1,11),(55149,1,12),(0x4f33a,1,14),(87617,1,24),(27071,2,2),(54512,2,3),(55288,2,4),(54707,2,5),(54750,2,6),(55432,2,7),(55238,2,8),(55831,2,9),(55264,2,10),(55040,2,11),(54256,2,12),(27387,3,3),(55206,3,4),(54847,3,5),(54870,3,6),(55224,3,7),(55122,3,8),(55511,3,9),(55182,3,10),(55048,3,11),(54680,3,12),(0x4c6926,3,51),(0xf554c,3,54),(27250,4,4),(55421,4,5),(55207,4,6),(55262,4,7),(55199,4,8),(54559,4,9),(54902,4,10),(54876,4,11),(55128,4,12),(27384,5,5),(54825,5,6),(54978,5,7),(54945,5,8),(55538,5,9),(55152,5,10),(55083,5,11),(54885,5,12),(27461,6,6),(55059,6,7),(55044,6,8),(55376,6,9),(55148,6,10),(55085,6,11),(54792,6,12),(27319,7,7),(54768,7,8),(54877,7,9),(54996,7,10),(55108,7,11),(55482,7,12),(27445,8,8),(55046,8,9),(55045,8,10),(55119,8,11),(55244,8,12),(0xddb79,8,51),(27031,9,9),(54769,9,10),(54951,9,11),(0x1fe123,9,12),(0x39f6e,9,34),(0x38d8ac,9,47),(0xa1b42,9,54),(27496,10,10),(55050,10,11),(55182,10,12),(27520,11,11),(54950,11,12),(0x150a34,11,54),(27181,12,12),(0x7c09e,12,56),(0x41629,14,49),(11170,14,53),(0x9f989,14,56),(25857,17,34),(0x2485c,17,54),(0x25eac,18,51),(77762,24,34),(88211,24,49),(0x1e6e9,24,51),(0x36224,24,53),(0x1d053,24,56),(54147,29,29),(0xec891,29,34),(0x4d9bb,29,35),(72464,29,45),(0x6051a,29,47),(0x4f2f3,29,48),(0x20373,29,49),(0x6699f,29,55),(0x22e62,31,51),(0x77fc60,34,48),(0x17848e,34,49),(0x6a54d8,34,50),(0x2be0f7,34,52),(0x12ed7f,34,53),(0xb644a,34,54),(0x2c60a3,34,56),(0x8897a,35,54),(9655,36,42),(0x188e4,36,43),(0x180ce9,36,48),(0x1684ef,36,49),(0x7b87b,36,51),(0xffdd4,36,55),(12669,39,51),(6062,39,54),(35218,43,51),(0x6a005,43,55),(0x35892,46,51),(0x109795,47,48),(33546,47,52),(0x95a1a,47,53),(0xfa5ac,47,56),(3286,49,52),(27459,49,54),(0x75059,50,50),(0x52a9e,50,54),(0x3b790,50,55),(0xda137,50,56),(0x6c5cf,51,51),(0x86220,51,52),(0xeaa4c,51,56),(0x5abc7,52,52),(0x98dab,53,56),(0x18baff,54,56),(0x11fe40,55,56),(0x3c0cc,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(498,![27,-40,-28,-10,-31,15,3,40,27,-3,-1,-12,-36]),(59182,![4,0,0,2,2,-2,0,2,-2,-1,-4,4,0]),(0x1a2be,![3,0,-2,2,-1,-1,-1,0,-2,0,4,0,2]),(224,![0,31,-34,-21,20,-20,-15,8,0,40,11,3,-26])]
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
theorem conclusion : AffineWireTree.Solves t15615 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15615

namespace W113Vega13.C00.N15617
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15617
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15617.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2d17278aad20e,0x1001120111000,[.raw 2 0x1f5f57f 19 0xa320a24011d011b0118011401120a0f012d02]⟩,⟨2,0x505d6ca4dd682,0x1001020111000,[.raw 2 0x1f7f57f 19 0x132021936192f052d01290a240a1f0c1b3c0f]⟩,⟨2,0x83b2605e746e4,0x1001010121100,[.raw 2 0x1f7775f 10 0x1320202040139020104]⟩,⟨2,0x15e859d395534,0x101102111000,[.raw 2 0x375f57f 10 0x1310209040137020c04]⟩,⟨2,0xee439dac91e5c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1340132013006012d02]⟩,⟨2,0xdd1d10559f082,0x120101010001,[.raw 2 0x37dddfd 21 0x1390205350532052f021d0416021402110a0c0f11]⟩,⟨2,0x3cb66738a2576,0x110101020111,[.raw 2 0x35ddfd5 32 0x18c36018c2f192c022a01293221421d0a1a0a180a150a0f0a0d01f019013202]⟩,⟨2,0x501f6bc6fd98a,0x110121000111,[.raw 2 0x35ddfd5 19 0x1936192f052d01290a240a1f0c1b3c0f013202]⟩,⟨2,0x53f507c033d0,0x1021010101110,[.raw 2 0x1f77757 21 0x5350532052f021d0416021402110a0c0f11013902]⟩,⟨2,0x62d9be4151dca,0x121101010001,[.raw 2 0x375ddfd 10 0x1390209040135020c04]⟩,⟨2,0x178893d4a3188,0x1011012000111,[.raw 2 0x1d77fd5 19 0x5370534052b022102180216040e0f0f013102]⟩,⟨2,0x19e82ea6bea12,0x1011010200111,[.raw 2 0x1d77fd5 27 0xa37053605342822021d0218041602150214060e020d1e17013102]⟩,⟨2,0x13c733315218e,0x1101101210001,[.raw 2 0x175ddfd 32 0x5f393738372c052a5022061d061a261826135812060f100e160d02f21b013502]⟩,⟨2,0x69162e5fb1e14,0x10010201110,[.raw 2 0x3df7f57 32 0x135025f393738372c052a5022061d061a261826135812060f100e160d02f21b]⟩,⟨2,0x13fc4e76565e8,0x10012001111,[.raw 2 0x3df7f55 12 0x13701320130060134020b04]⟩,⟨2,0x46814ebf64102,0x110012001111,[.raw 2 0x35f7f55 10 0x1320130012d06013402]⟩,⟨2,0x2793b351fd422,0x1010012000111,[.raw 2 0x1df7fd5 10 0x137020c040131020904]⟩,⟨2,0xf3f5c75e5888,0x110110201110,[.raw 2 0x35d7f57 29 0x283519311e22061f081d021c0c1b041a06181410020f1e0b5519013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15617.length) := [(0xdd32202b34ac0,0,26),(0x3b98a7648abd0,0,31),(0x2dbb8f0b68a0,9,42),(0x199125dd80719c,11,11),(0x13814141eead24,11,14),(0x19bb7145d7dea4,11,26),(0x4251b1f88d875c,11,33),(0x149df25ee69e90,12,19),(0x12884edc8dc53c,13,50),(0x940b392947584,14,14),(0x28364db6c9474,14,26),(0xe21d3e326f14,16,16),(0x1e330b5a78c394,16,48),(0x650ef4139b606,16,49),(0x101b90b089c68e,16,54),(0x22c68e2516253c,17,36),(0xf5f5c1fd44f38,18,47),(0x1fdd7b7f448c82,18,49),(0x1cebb7205870c,18,51),(0x24614e582e2594,18,56),(0xb0efd30e66846,18,57),(0xc1f608d0e7248,20,34),(0xa79689eb64da,20,39),(0x3201ca8c9d528,20,47),(0xef0a2e2bcfb22,20,49),(0xc1165a83e19dc,20,52),(0x620836d2dbc9a,20,53),(0x1067e0b217044,22,22),(0xf52f4e7980a38,22,43),(0x12ac0a4eb3b584,24,44),(0x1e4af1fce24bc0,24,47),(0x12d1e0447e3944,24,57),(0x7b5a821ff9f8c,25,29),(0x5bb2d7843e78,26,29),(0x90395e8e0e93c,26,34),(0x121154d50e08a6,26,54),(0x1a2004ae8f7270,27,34),(0x19428c8d5a1e4e,27,47),(0xe1cbd355fb67c,28,34),(0xaee90f23f2430,29,29),(0x47d01ad25b8b0,29,34),(0x99e9d04b38096,29,44),(0x237a14b3a6b00c,29,47),(0xd07411b946af4,29,49),(0xb6583c990d266,29,50),(0xe803ddf18bbd0,29,54),(0x1a7b8211f756ba,29,56),(0x21091c12b59a5c,29,57),(0x2507a8a8a1d9c,31,31),(0x294e6853c4fe0e,31,50),(0x17487e03e4fda,31,54),(0x1db712c3f9dd8c,31,55),(0x1a0fc5c8d507d4,31,57),(0xc8523b7fe2330,33,36),(0x5b2caa03d9f28,33,54),(0x54f17ac8d784,34,38),(0x2094b583b3dbc,34,39),(0x1bb491e267706,34,40),(0x2afce6ef98ff0,36,39),(0x53cd77139bf36a,36,51),(0x3b5cf19056621e,36,53),(0x3ed19508ab8e4,40,50),(0x90cb1135d92bd,43,53),(0x383b24f01a6d5e,46,48),(0x16c7715979f44d,46,50),(0x1e48f100b55cc2,46,54),(0xeed84504581c2,47,48),(0x3019a27c31cb45,48,53),(0x4f96285ad94e10,48,57),(0xc55229e5d27f4,50,50),(0x7ba1da8fa6dcef,50,54)]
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
theorem conclusion : AffineWireTree.Solves t15617 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15617

namespace W113Vega13.C00.N15618
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15618
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15618.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x206a267d0dcc82,0x1001120111000,[.raw 2 0x1f5f57f 19 0xa320a24011d011b0118011401120a0f012d02]⟩,⟨2,0x36ba98e2bda228,0x1001102111000,[.raw 2 0x1f5f57f 25 0x193905380536193419330530021d0417021602122815012d02]⟩,⟨2,0x14d1b0e48ef750,0x1001020111000,[.raw 2 0x1f7f57f 19 0x132021936192f052d01290a240a1f0c1b3c0f]⟩,⟨2,0x4ceb02b76761a,0x1001010121000,[.raw 2 0x1f7777f 28 0x13202193773361934732f192c032a3221421d141a140f0a0d01f017]⟩,⟨2,0x1ec19b0cae9bc,0x101102111000,[.raw 2 0x375f57f 10 0x1310209040137020c04]⟩,⟨2,0x51dd7bb348b12,0x110101020111,[.raw 2 0x35ddfd5 28 0x193773361934732f192c032a3221421d141a140f0a0d01f017013202]⟩,⟨2,0x41df59a3bc68e,0x100102111100,[.raw 2 0x37df55f 10 0x1320130012c06012b02]⟩,⟨2,0x31c7af244b9a22,0x110101012001,[.raw 2 0x35dddfd 8 0x133020004013902]⟩,⟨2,0x73868a6ac89a,0x110101002111,[.raw 2 0x35ddfd5 6 0x13002013202]⟩,⟨2,0x8ac51afbb5246,0x110121000111,[.raw 2 0x35ddfd5 19 0x1936192f052d01290a240a1f0c1b3c0f013202]⟩,⟨2,0x45dce7ee3961c,0x111101020011,[.raw 2 0x355dff5 26 0x12a01290128012701261421461d141a01af1101360132012f06]⟩,⟨2,0x10fab8d3b3925c,0x1000010121100,[.raw 2 0x1ff775f 26 0x1360132012f06012a01290128012701261421461d141a01af11]⟩,⟨2,0x8c151820cc3d4,0x110012001111,[.raw 2 0x35f7f55 10 0x1320130012d06013402]⟩,⟨2,0x152572d2d75d24,0x1011012000111,[.raw 2 0x1d77fd5 19 0x5370534052b022102180216040e0f0f013102]⟩,⟨2,0x16138c8e5a2740,0x10010201110,[.raw 2 0x3df7f57 33 0x1350201fa386436642c0b2a0428019624461d461828136e12280d03f40b05d519]⟩,⟨2,0xe55ef6a2afaa8,0x110110201110,[.raw 2 0x35d7f57 29 0x283519311e22061f081d021c0c1b041a06181410020f1e0b5519013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15618.length) := [(0x198051c712e7c6,0,40),(0x9bc913da2756c0,11,14),(0x3b7cd089f4bac0,11,26),(0x3373179a4b4d78,13,50),(0x5290e65bac8ae4,13,54),(0x3bd4867dc62b7c,13,57),(0x322baa814e86e8,14,14),(0x20c23ad77139b0,14,45),(0x25609a5f47278a,14,50),(0xe9cba163404ce,15,54),(0x473755cac247de,15,57),(0x33504a4797f1de,16,50),(0x7f2960fbcde42a,16,51),(0xa9a950f618c9a6,16,54),(0xca40e2138e5d7c,16,57),(0x49d12cc3126e6,17,54),(0x40348c5058f434,18,34),(0x46977d2c8614b0,18,47),(0x1e2ff49559b24e,18,50),(0x2952e2ebd96ca6,18,51),(0xe49035e4edf398,18,56),(0x3f712b8759e47c,19,29),(0xc9bd3f7c3c6c0,20,34),(0x4b4f43174668de,20,47),(0x4459cef387552c,20,56),(0x8100dbc26ceb64,22,34),(0x5f22293fa6f92,22,43),(0x21b6199771a7b8,23,34),(0xdd65ab81df960,23,51),(0x2a2bf8a3e66bc,24,36),(0x9eede178fed76,24,44),(0xbbafce5be601a,24,49),(0x528d9b174f889a,24,52),(0x3250baeed3e1d2,24,56),(0x5db7b73600a4a8,24,57),(0x10b6f6db0c108,26,29),(0xe6c1ba894bf220,26,34),(0x63d5e6e4c55472,26,50),(0x33bd831ff0b980,26,54),(0x2c6b30af23b10e,26,57),(0xaeef91d93c77c4,27,34),(0x31d209579103d4,27,36),(0x75bdf65df66d3c,27,47),(0x20ce4e9d8f5f18,27,55),(0xbe825cd1f96d10,28,36),(0xc4560f9daae4e4,29,34),(0x623ac1391c5948,29,35),(0x44655b6f5cc1cc,29,46),(0x7bed541235526c,29,47),(0x8eb8a924cbdee0,29,57),(0x1ef0fc099ed670,31,34),(0x3e8e213a563b8c,31,36),(0x1e2a5858cfdad4,31,51),(0x1b24bbe4d2796,33,46),(0xa2d5b649939a40,33,51),(0x4a97704a3c9b86,33,54),(0x338de82a59af46,34,39),(0x45a75dcd00b1e,34,40),(0xbee36de82e446,36,39),(0x51ce23982e200,36,40),(0x6d14bad3ab897,39,51),(0x1237bde188b8f5,40,51),(0x82c4d7d71b896,41,51),(0x65217ac2fb9a1,42,51),(0x374a5df6a57415,43,43),(0x27c135d50d84d9,43,53),(0xa60b72b5c1dac5,43,55),(0x1cf332a12da62f,44,57),(0xab7c8ab94ed79,46,46),(0xcffec591bce23,46,51),(0x19c2ae345fe5281,46,57),(0x4d9c9f23452ca0,47,48),(0x108d441bfbd8d3a,47,57),(0x753e978e11b6d6,49,54),(0x56805b4cc918e0,52,57)]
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
theorem conclusion : AffineWireTree.Solves t15618 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15618

namespace W113Vega13.C00.N15620
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15620
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15620.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xb4e55bd6c63d9ae,0x110101020111,[.raw 2 0x35ddfd5 27 0xa370a2f052c14240a220621081d041a0215140c1e022317013202]⟩,⟨2,0x353ba12c546dcfc2,0x120101010001,[.raw 2 0x37dddfd 21 0x1370205350532052f021d0416021402110a0c0f11]⟩,⟨2,0x2c7ef5fe5a021e52,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1340132013006012d02]⟩,⟨2,0x911344f9da32ba8,0x110101002111,[.raw 2 0x35ddfd5 6 0x13002013202]⟩,⟨2,0xe5c5ca2322f9564,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013202]⟩,⟨2,0xc9856b826b14b72,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1340201320130012d06]⟩,⟨2,0x37895eb7385bb02a,0x1001120111000,[.raw 2 0x1f5f57f 19 0xa320a24011d011b0118011401120a0f012d02]⟩,⟨2,0xab0508689419764,0x1021010101110,[.raw 2 0x1f77757 21 0x5350532052f021d0416021402110a0c0f11013702]⟩,⟨2,0x13397177ac4f0326,0x110101020011,[.raw 2 0x35ddff5 10 0x1370201040132020204]⟩,⟨2,0x744a28761b3a03c,0x1001020111000,[.raw 2 0x1f7f57f 21 0x132023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x27ab5886e404766,0x1001010121000,[.raw 2 0x1f7777f 27 0x132020a370a2f052c14240a220621081d041a0215140c1e022317]⟩,⟨2,0x153377d2eea548c8,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013102]⟩,⟨2,0x1143f06e5ebd214,0x110012001111,[.raw 2 0x35f7f55 10 0x1320130012d06013402]⟩,⟨2,0xa0c66da75084418,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x75ae1e21b6e5cfa,0x121101010001,[.raw 2 0x375ddfd 10 0x1370209040135020c04]⟩,⟨2,0x25a8599a45043996,0x10010201110,[.raw 2 0x3df7f57 29 0x135023c370a3419320a2c022a14220a1a04180e1316120611080e7319]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15620.length) := [(0x578b26905cb05978,0,26),(0x485e4e37e65dc338c,0,50),(0x449b608b9edfef8e,0,55),(0x2f99de2b59557da88,3,55),(0x16a2d028877cd581c,9,47),(0xfe7b5d65f890c12c,11,12),(0x157eecd8a718caa8,11,14),(0x85ba82fdbbe41c0,11,17),(0x3c19ccbee9f0600c,11,26),(0x4f9e1fdb6736c5a4,11,33),(0x3eda2eb3b7286cd6,11,47),(0x908799db36cd30fc,12,17),(0x167480b4857670a9c,12,26),(0xdf008a224b0a947a,12,48),(0x8906cc38d118644,14,54),(0xa1cc402a997ef28,16,34),(0x3cbc1db03457f44,17,34),(0x68f72e9d67c5f060,18,35),(0x1b732976b5394426,18,44),(0xadcb3bc40eef7b8,18,46),(0x696606029ed9df2a,18,49),(0x39bef61c2dfc352c,18,52),(0x133032a33409384e,18,55),(0x1b8391d313bd7ef2,20,52),(0x395c45db45d78812,20,53),(0x1637838b0e52c2a8,21,34),(0x7caa033bfbd9da08,22,34),(0x4ae81cd83804974,22,36),(0x34d2ccd2d9eacb64,22,43),(0x3131ca4e431ef820,22,50),(0x99ca137016d2f05c,24,34),(0x102943589d3b3e564,24,36),(0x8d9214f007e3c868,24,44),(0x1e0ce65f74f83006,24,46),(0x820e71ed7e899d74,24,49),(0x8744380b125c9baa,24,50),(0x1815826351603c68,24,52),(0x9ce352d92aaf8b4,25,29),(0x2e5f4caf25743e1c,26,29),(0x4755081f03e2e2aa,27,47),(0x37bdc86ea072c4,29,33),(0x4db9b8532fd724a8,29,35),(0x459894da6afe85f0,29,36),(0x4cc7a9d70a4a9f26,29,44),(0x5d165f8f21e5fa0,29,47),(0x62c0f6a74b5d964,29,53),(0xaa7eab074146390e,29,55),(0x3c19ccbee9f0600c,31,55),(0x3c19ccbee9f0600c,32,34),(0x30e9a14543e484fc,32,36),(0xd5965df6b50b4368,34,36),(0x93fb2fd6e38b9f6,34,39),(0xde023c36512004,34,42),(0x349a387de3840874,34,44),(0x3d7bc2cf5a7653d6,34,48),(0x15e5e63955a2e8e3c,36,48),(0x39e2c88e4f99f3e2e,36,51),(0x15c95e7e05c1e1e88,36,52),(0x265ad5dbf397560f0,36,53),(0x442e560c0652dac,42,54),(0x394a328a98a006e4,43,53),(0x1f2c5053c35a9288,46,48),(0xcfda9ef65b95bacd,47,48),(0x194bd9291fa1843f,47,54),(0x189dbfdaccf124531,48,53),(0x82b5e0d319f97e54,48,55),(0x51bf28dbf6acacd6,50,50),(0x113393f0a0fcbb290,50,51),(0x9962fcd69ac3ec85,52,54),(0x3ac6fe68b62d64cc,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1071a5a236692940,![4,-1,0,0,-3,1,1,4,-3,-1,-1,2,0]),(0x4e5c9c7f906c64,![7,-2,11,40,-16,8,8,-7,-6,-10,-2,-4,37]),(0x5c70f989fb99498,![4,-2,-2,-3,1,1,2,-2,-1,2,-2,2,4])]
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
theorem conclusion : AffineWireTree.Solves t15620 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15620

namespace W113Vega13.C00.N15621
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15621
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15621.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1e127ebca555660108,0x1001020111000,[.raw 2 0x1f7f57f 21 0x132023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x1e1a7bbad56bd64f76,0x110101012001,[.raw 2 0x35dddfd 8 0x133020004013702]⟩,⟨2,0x33b016befa3f21dba,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013202]⟩,⟨2,0x35afa855f72b65b94,0x1001010102110,[.raw 2 0x1f777d7 8 0x137020133020004]⟩,⟨2,0x8ceaad8a5b40d821e,0x120101011000,[.raw 2 0x37ddd7f 10 0x13302012b0222020206]⟩,⟨2,0x1029d9e547fb16458c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1340132013006012d02]⟩,⟨2,0xe35e0c5853ddff90a,0x110101002111,[.raw 2 0x35ddfd5 6 0x13002013202]⟩,⟨2,0x73a7174f9bca9fa18,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13202240202060136020004]⟩,⟨2,0x4627136ce10b2e1ee,0x100102111100,[.raw 2 0x37df55f 10 0x1320130012c06012b02]⟩,⟨2,0x5de2c12de9248a68a,0x1011010200111,[.raw 2 0x1d77fd5 10 0x12b0222020206013102]⟩,⟨2,0x5e6475de4da1b8ee0,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩,⟨2,0x78cd68710fa3c0196,0x10010201110,[.raw 2 0x3df7f57 23 0x1350205340532052c0a240a22021d0412040e0a000f13]⟩,⟨2,0x8952e4a5dd437c124,0x110010201111,[.raw 2 0x35f7f55 12 0x1320130012d022208013402]⟩,⟨2,0x31d0e59cb9c5f814,0x110012001111,[.raw 2 0x35f7f55 10 0x1320130012d06013402]⟩,⟨2,0xc34626d58b432ae22,0x111021000011,[.raw 2 0x357dff5 12 0x13602000401320224020206]⟩,⟨2,0xbb5a92e2a778772ec,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15621.length) := [(0x3ae930c5b7a5cd0d1c,0,18),(0x386d9aad7108a2f1fe0,0,36),(0x16397cb003c772e42fa,0,43),(0x2279b5ace976c80243c,0,51),(0x338c65edbfd3a6f92c,0,52),(0xcdc3fdb9f59d1b3884,0,54),(0x91324b397a87f0aad8,2,36),(0xa6344cee150b2d2626,2,55),(0x1a47b27d1e957062fb0,3,34),(0x111ec8ca2f176fc4a4,11,22),(0x38cbd126b59c5b3076,11,43),(0x240252b26450f880b0,12,24),(0x4ae9bf317b6a821170,12,33),(0x159b4a5a3ab1335bca6,12,55),(0x6fb036b8e960368,14,18),(0x3752cb13dd2d42638,14,29),(0x160b81d92b717306a,14,42),(0x20af4db57f9c375282,14,43),(0x25cdb172585f37b1ac,14,54),(0x3925367ef954061e34,17,34),(0x1d3748e6d574c45648,18,29),(0x28b4494c1d05dd8c38,18,34),(0xaae918af3c71ebf78,18,43),(0x4927a627bc4441c460,18,44),(0x343114c698b1eea36,18,52),(0x374c19f76c17d8a0e,19,29),(0x1ba336a9033611a422,20,47),(0x3147c88ffa5d78e12c,22,34),(0xe0ee4cbae684a77fa0,22,36),(0x70af7a1593b63fde6,22,50),(0x1d33be5b9b51d6ec9e,22,51),(0x58c9c8caa76c67f6,22,55),(0x522f0982c8e9f3a18c,24,34),(0x27f16009341c2dacda,24,46),(0x1ae86ae102512fbe9c,24,47),(0x316164c2134642b158,24,55),(0x2f3f114dbe99bd4078,26,34),(0x4aa442f58f9451b0f8,27,36),(0xa062dbf1fd21e03fd6,29,35),(0x3b35e3645e06f05f74,29,36),(0x4a7c5ea432c54873,29,44),(0x1d76d0a11fb1469494,29,45),(0x1254fe5b9c552b3c63,29,47),(0x2b12d46e1329e9eaaf,29,48),(0x12454a410947d09cb9,29,55),(0x57f330a15db6b88d60,31,34),(0x52878e4743bade00b4,32,36),(0x68d36ee088e9b88f0,32,51),(0x25ebcd74e33b6c454a,33,55),(0x2d05b3b8ba632fa384,34,44),(0x1fd24e955b34574300,34,50),(0xc77a70a9973a89cfa0,34,53),(0x2207df2d7ac0a0485be,34,55),(0x1731680517220d3420,36,36),(0x6cf38758b217d767c,36,42),(0x7a043e2b8c0315528,36,43),(0x5707553ea37486213a,36,48),(0x1f588d9c15146c9bba4,36,51),(0xb43676a1d6a04d2522,36,52),(0xe00b790ef74a4738c,43,54),(0x4757573d626627e60,46,48),(0x241c6ec7a312e2360b,46,49),(0x5ef7bbe62c624cccaf,46,51),(0x566fb686fc6e920d1,46,53),(0xdf44fa83fe4d10ad30,46,55),(0x101109e68e94a430aba,47,48),(0x9ce7e58cd9636cd75,48,51),(0x8a1e3474423df87d90,49,51),(0x18a09d96d7f417599e,50,52),(0x7753253ebd33f37ea,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x872c747198cee460,![1,-4,2,3,2,3,-3,0,2,-3,-2,0,1]),(0x175444946ab8300324,![4,0,-1,2,0,0,0,0,-2,-1,1,1,0]),(0x235a74794f45a168,![20,-30,-16,-2,-40,25,26,-6,-1,-1,30,-3,-14]),(0x69a823298149f568,![40,-13,-8,21,18,2,-3,-15,-11,-11,2,17,26]),(0x19ef70f3fee7a5ee08,![3,3,3,-1,-4,-1,0,1,-2,-2,3,3,-1])]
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
theorem conclusion : AffineWireTree.Solves t15621 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15621

namespace W113Vega13.C00.N15626
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15626
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15626.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,15578,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013202]⟩,⟨2,0x2d248,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5370a22021d0218021604150f0d013102]⟩,⟨2,76743,0x110101002111,[.raw 2 0x35ddfd5 6 0x13002013202]⟩,⟨2,87291,0x1001010121000,[.raw 2 0x1f7777f 23 0x132020f370a2c0a240a210220081d0219041804152313]⟩,⟨2,0x205c3,0x1001020111000,[.raw 2 0x1f7f57f 21 0x132023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,19160,0x100120111100,[.raw 2 0x37df55f 28 0x5377d3614324131462c022914240a22021d041b3018018717012b02]⟩,⟨2,0x49160,0x110101011002,[.raw 2 0x35ddd7f 6 0x13402013302]⟩,⟨2,0x1ad44,0x1211010000111,[.raw 2 0x1d77fd5 8 0x137020904013102]⟩,⟨2,40701,0x110020001111,[.raw 2 0x35fff55 26 0x1360232327d3101962c02932b012a042932240a1d6418029313]⟩,⟨2,33824,0x1210010000111,[.raw 2 0x1df7fd5 8 0x137020131020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15626.length) := [(3641,0,0),(7350,0,1),(6593,0,2),(7051,0,3),(6510,0,4),(7312,0,5),(6086,0,6),(6335,0,7),(6023,0,8),(6512,0,9),(7071,0,10),(6374,0,11),(5986,0,12),(0x1ec066,0,43),(3471,1,1),(6598,1,2),(7210,1,3),(6756,1,4),(6315,1,5),(5988,1,6),(6666,1,7),(6174,1,8),(6493,1,9),(6711,1,10),(7166,1,11),(6697,1,12),(0xdeaf0,1,55),(3402,2,2),(6545,2,3),(6490,2,4),(6373,2,5),(6968,2,6),(6852,2,7),(6738,2,8),(6479,2,9),(6727,2,10),(6835,2,11),(6881,2,12),(0x1cfd2e,2,53),(3583,3,3),(6778,3,4),(7024,3,5),(5848,3,6),(6487,3,7),(6294,3,8),(6901,3,9),(6935,3,10),(6485,3,11),(6200,3,12),(3504,4,4),(7135,4,5),(6236,4,6),(6464,4,7),(6854,4,8),(7181,4,9),(6543,4,10),(6328,4,11),(6439,4,12),(3274,5,5),(6207,5,6),(6437,5,7),(6415,5,8),(6800,5,9),(5764,5,10),(7740,5,11),(7198,5,12),(4069,6,6),(7028,6,7),(7100,6,8),(6199,6,9),(6483,6,10),(6892,6,11),(7339,6,12),(3479,7,7),(6886,7,8),(6587,7,9),(7021,7,10),(6299,7,11),(6665,7,12),(3649,8,8),(6897,8,9),(6415,8,10),(6596,8,11),(7049,8,12),(3580,9,9),(6382,9,10),(6535,9,11),(6658,9,12),(0x53a825,9,36),(3382,10,10),(7291,10,11),(7098,10,12),(2881,11,11),(5722,11,12),(3111,12,12),(0x1e38a7,12,50),(0x7f6f8b,12,51),(73597,14,29),(0x4dd0e,14,53),(0x3dc89,17,29),(0x6b956,17,36),(0x3b16e,17,53),(0x2f982,18,29),(0x5ecac,18,50),(59520,20,27),(34075,20,36),(0x2ad77,20,43),(12248,20,47),(6171,20,49),(0x5b77b,22,36),(39681,23,29),(0x2011a,24,36),(508,24,39),(0x22903,24,46),(53836,24,47),(0x724b0,24,50),(0x88ec7,24,53),(0x1b9b2,26,29),(59515,27,29),(0x402b4,27,43),(60169,29,35),(5695,29,39),(0x465a7,29,43),(35173,29,47),(0x1dee8,29,48),(0x5dfdd,29,51),(0x21245,29,54),(0xa0a1e,31,34),(0x46884,31,46),(0x94d7a,32,36),(17498,32,39),(5496,33,53),(0x2cd11,33,55),(0xa4ad9,34,43),(0x5553d,34,48),(0x3dd15d,34,51),(0x271823,34,54),(0x8d1bc,36,43),(0x128a84,36,46),(0x1bacff,36,48),(0x1bd92a,36,52),(23170,39,47),(30545,39,52),(11452,39,54),(16786,40,43),(654,41,43),(6524,42,43),(0x7da6b,43,43),(0x1f0098,43,51),(0x1272eb,43,54),(0xb7673,43,55),(0x145cbc,44,51),(0x9fce1,46,48),(0x38f0c,46,53),(1097,46,54),(0x7005f,47,48),(0x2864a2,47,51),(0x3dd16,48,50),(0x130dae,48,55),(0x71f5c,49,55),(0x96ec6,50,51),(49458,50,53),(0x50636,50,54),(0xdfbfc,50,55),(0x33cd4,51,51),(0xbc1f2,52,53),(0x3a52e,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(70991,![2,-4,-2,1,-3,1,-1,2,2,1,2,1,-2]),(543,![17,-15,-5,8,9,-33,-8,8,-4,-1,-23,40,31]),(1278,![25,19,-8,26,9,13,-40,-12,-21,6,2,4,-16]),(740,![17,-10,-5,-13,-6,40,26,-26,-17,-16,-26,21,-2]),(266,![26,25,14,-1,-38,-22,16,13,-28,-40,33,8,-3])]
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
theorem conclusion : AffineWireTree.Solves t15626 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15626

namespace W113Vega13.C00.N15628
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15628
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15628.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x61edb0375c0e,0x1001010102110,[.raw 2 0x1f777d7 10 0x1380133013206013402]⟩,⟨2,0xd441c875444e,0x100102111100,[.raw 2 0x37df55f 15 0x13701350134012c0202020b012b02]⟩,⟨2,0x9e2bb7b4993a,0x110101002111,[.raw 2 0x35ddfd5 6 0x13002013202]⟩,⟨2,0x15eade6513a34,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x5a67dad598f0,0x100120111100,[.raw 2 0x37df55f 26 0x2933632327d3101962c012a042932240a1d6418029313012b02]⟩,⟨2,0x367f00d145b22,0x1001020111000,[.raw 2 0x1f7f57f 21 0x132023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x1ff2b1d97b37a,0x110101012001,[.raw 2 0x35dddfd 10 0x1340201380133013206]⟩,⟨2,0x161034b902152,0x110101011002,[.raw 2 0x35ddd7f 6 0x13402013302]⟩,⟨2,0x136ca65ce1018,0x1011010200111,[.raw 2 0x1d77fd5 8 0x133020a04013102]⟩,⟨2,0x93de64393f24,0x1011012000011,[.raw 2 0x1d77ff5 15 0x12b02013701350134012c0202020b]⟩,⟨2,0xd5529e1b046,0x1001120111000,[.raw 2 0x1f5f57f 19 0xa320a24011d011b0118011401120a0f012d02]⟩,⟨2,0x2940e680ab00,0x1001010112000,[.raw 2 0x1f775ff 6 0x13202013002]⟩,⟨2,0x1e38503e9816,0x110020001111,[.raw 2 0x35fff55 26 0x1360232327d3101962c02932b012a042932240a1d6418029313]⟩,⟨2,0x1411fd2f89796,0x110010002111,[.raw 2 0x35f7fd5 10 0x1360201370133012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15628.length) := [(0x15a3f3b29dc420,2,51),(0x1b68c3fa3a3dd2,2,53),(0x78d0f04273c18,9,36),(0x11543d35c5cc2c,12,50),(0x611cb4d9739e0,12,54),(0x115933af1bf04,14,29),(0x7248e51cadae0,14,36),(0x255d89347f98c,14,56),(0x1e278245baa88,18,29),(0x4734ede38fc1c,18,34),(0x54f02c5c9f02e,18,44),(0x4754d1c98c802,18,46),(0xd11506e6f6ee,18,50),(0x4407fcf202db0,18,54),(0x9326045e0d7fc,22,34),(0x1062b558c60874,22,36),(0x6d99ee71d97f8,22,47),(0x320ed2a0b9114,22,54),(0x90e4f35cb188,23,34),(0x1f442fb6e0,24,24),(0x2c800e4eaacdc,24,29),(0x3847625d1358,24,34),(0x9f9a6921493bc,24,36),(0x3a2d65e412ae,24,39),(0x547cedc4684ce,24,46),(0x20745619e9e36,24,47),(0x8755ad3fcab74,24,50),(0x81e033e2d656,24,53),(0x5ae1e1bf4e22c,24,56),(0xfd8139576580,26,29),(0x4944726df0114,26,34),(0x7af4492e0a898,26,46),(0x1281e7178efc,26,50),(0x71e564bd07034,26,51),(0x11b6ffa6ce52c,27,36),(0x2eb96b3d718,28,34),(0x221cc32e11bac,29,29),(0x33d85ff829a54,29,43),(0xc101118c43ac,29,46),(0x5108859bebc38,29,50),(0xa46e3a622880c,29,51),(0x9bfa9507349f8,29,53),(0x31fdb1f944e82,29,56),(0x3c973aa9d70ac,31,34),(0x39cfc156503a4,32,34),(0x2f2a57a4c8000,32,36),(0x86d8931b4d068,34,44),(0x162f115f12ac72,34,48),(0x182c222d930cd6,34,54),(0x20f81d08739126,34,55),(0x659904afab60,36,42),(0x6bc2b6dad321a,36,52),(0x6dcdabcedd594,36,54),(0x1269664e1511d6,36,56),(0x7077756ca15,42,42),(0xd9a99b51e946,42,43),(0x6516d3984e871,43,43),(0x240a140eeafe20,43,52),(0x7f120bb2260e4,43,54),(0xf48f07e854a0,44,51),(0x5946fb699128a,44,55),(0x1956348c6d7c4,44,56),(0x2301e1b1f6388c,46,51),(0x129f7f27e65d36,46,53),(0x26b81b6d47a92,46,55),(0x6927472fc0056,46,56),(0x280136bddf0b2,47,48),(0x123f82eaa61936,47,51),(0x4440f297644b5,47,55),(0xe94358494f992,47,56),(0x739e3276f0185,49,52),(0x9aec1ac39aadc,50,50),(0x2f0b234036f298,50,51),(0x2caa4f1e31d8d9,51,51),(0x9825df31afcb1,51,54),(0xf298088074892,52,52),(0xa19bcd49fe22d,53,54),(0x284e4651e1b23,54,54)]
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
theorem conclusion : AffineWireTree.Solves t15628 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15628

namespace W113Vega13.C00.N15629
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15629
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15629.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,54417,0x1001020111000,[.raw 2 0x1f7f57f 21 0x132023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,29875,0x100102111100,[.raw 2 0x37df55f 15 0x13701350134012c0202020b012b02]⟩,⟨2,0x2a0d0,0x1001010121000,[.raw 2 0x1f7777f 25 0x1320205380a33052f052e052c0a240621041d0a0a0a021415]⟩,⟨2,22117,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,73924,0x1011010200111,[.raw 2 0x1d77fd5 8 0x133020a04013102]⟩,⟨2,45200,0x100120111100,[.raw 2 0x37df55f 29 0x193801c83673310a2f642c03290a24061d021b5218061001d717012b02]⟩,⟨2,0x451f9,0x110101011002,[.raw 2 0x35ddd7f 6 0x13402013302]⟩,⟨2,39617,0x110101020111,[.raw 2 0x35ddfd5 25 0x5380a33052f052e052c0a240621041d0a0a0a021415013202]⟩,⟨2,17825,0x1011012000011,[.raw 2 0x1d77ff5 15 0x12b02013701350134012c0202020b]⟩,⟨2,29945,0x110020001111,[.raw 2 0x35fff55 32 0x13602323832374b31322f322e322c7d2b032a022932240a1d1419501801e11b]⟩,⟨2,0x26a4b,0x110010002111,[.raw 2 0x35f7fd5 10 0x1360201370133012e06]⟩,⟨2,73426,0x1110010002111,[.raw 2 0x15f7fd5 10 0x1360133012e06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15629.length) := [(6734,0,0),(13971,0,1),(13898,0,2),(13290,0,3),(13593,0,4),(12805,0,5),(13330,0,6),(13359,0,7),(13228,0,8),(13978,0,9),(13376,0,10),(13419,0,11),(14148,0,12),(0x1cdce5,0,34),(6484,1,1),(12800,1,2),(13588,1,3),(12337,1,4),(13604,1,5),(13662,1,6),(13887,1,7),(13466,1,8),(13170,1,9),(14799,1,10),(12812,1,11),(12992,1,12),(6350,2,2),(13787,2,3),(12379,2,4),(13829,2,5),(13684,2,6),(13802,2,7),(13505,2,8),(12763,2,9),(14698,2,10),(13051,2,11),(12500,2,12),(40,2,39),(0x22bf4d,2,51),(0x31a7b9,2,53),(6848,3,3),(13341,3,4),(13472,3,5),(13318,3,6),(13269,3,7),(13343,3,8),(12709,3,9),(13266,3,10),(14129,3,11),(12983,3,12),(6386,4,4),(14083,4,5),(13820,4,6),(14004,4,7),(13954,4,8),(13314,4,9),(14118,4,10),(12212,4,11),(12725,4,12),(6480,5,5),(13398,5,6),(13379,5,7),(13909,5,8),(14007,5,9),(12670,5,10),(13161,5,11),(13553,5,12),(6636,6,6),(13177,6,7),(13265,6,8),(13479,6,9),(12921,6,10),(13806,6,11),(13682,6,12),(6467,7,7),(12896,7,8),(13410,7,9),(12735,7,10),(14288,7,11),(13962,7,12),(6594,8,8),(12856,8,9),(12505,8,10),(14405,8,11),(13124,8,12),(6832,9,9),(13655,9,10),(13333,9,11),(14138,9,12),(6270,10,10),(14923,10,11),(14676,10,12),(95726,10,39),(5991,11,11),(12225,11,12),(7147,12,12),(0xfbabd,12,36),(0x25f63d,12,51),(0x688e7,12,54),(0x21c08,13,36),(9940,14,20),(0x19493,14,29),(0x67dd8,14,36),(25279,15,29),(78012,15,36),(54935,17,29),(33616,18,29),(0x998e2,18,34),(35693,18,56),(40062,19,29),(82639,20,24),(0x3d9d8,20,36),(0x278c9,20,44),(0x25b20,20,47),(0x2c94f,20,54),(0x253c6,20,56),(91810,22,29),(0xfb61a,22,36),(8274,22,42),(0x1a191,22,53),(62296,22,54),(0x29e6c,23,36),(5031,24,39),(0x9bba8,24,46),(0xd01b4,24,55),(0x52b26,27,46),(0x1a576,29,33),(0x3d752,29,34),(5185,29,42),(88274,29,44),(0x59892,29,48),(0x5cf03,29,51),(0x2e860,29,54),(0x909fc,33,34),(0x33fea,33,36),(0x107575,34,48),(0x32572a,34,51),(0x2b5310,34,54),(0x1e6fe6,34,55),(6417,36,41),(0x2ec6f,36,43),(0x108aa0,36,46),(0x1b7b36,36,54),(3491,39,56),(3509,42,43),(244,42,50),(58837,42,55),(0x80785,43,43),(0xd832d,43,54),(0x117cc9,43,56),(0x1dfb0,44,46),(0xde7a2,46,48),(0x147db7,46,49),(0x514b6,46,51),(0x9528b,46,53),(0x2b495,46,54),(0xddcd1,46,55),(0x128259,47,48),(0x386dad,47,51),(0x16264f,47,55),(0x115893,50,54),(0x1920d1,51,56),(0xd8c62,53,56),(0x782a5,54,55),(0xfd9eb,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(751,![10,-27,-28,6,-31,10,12,21,16,-3,40,-38,-23]),(90204,![4,0,-3,4,2,-2,-3,2,-1,0,-1,0,0]),(28,![25,-13,-27,-15,-6,40,-2,-13,-32,-32,3,33,-2]),(2413,![13,31,32,21,-36,-27,-5,4,-14,-22,40,27,-7]),(2321,![17,7,-7,-17,-6,-5,0,5,-19,22,14,-11,40])]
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
theorem conclusion : AffineWireTree.Solves t15629 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15629

namespace W113Vega13.C00.N15631
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15631
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15631.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1d62f552c6cbf00,0x1001010101112,[.raw 2 0x1f77757 10 0x1330132013006013702]⟩,⟨2,0x6bb8176b3de94b4,0x110101020001,[.raw 2 0x35ddffd 23 0x13702053605350532052f0221021d021a021802160a13]⟩,⟨2,0x41c782599a494be,0x1001010121100,[.raw 2 0x1f7775f 10 0x1320202040137020104]⟩,⟨2,0x194740b7eb2c920,0x110101020011,[.raw 2 0x35ddff5 10 0x1370201040132020204]⟩,⟨2,0x120521d31df8668,0x110101002111,[.raw 2 0x35ddfd5 6 0x13002013202]⟩,⟨2,0x1362ac40f50b98a,0x100101211000,[.raw 2 0x37ddd7f 19 0x13102053705360a33052f021d0616020f0f0f]⟩,⟨2,0x1d76d4b0f8697c,0x1001020111000,[.raw 2 0x1f7f57f 21 0x132023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x1aa849c3910f998,0x110101001112,[.raw 2 0x35ddf57 10 0x1300201370133013206]⟩,⟨2,0x1e3ac4bf48d0876,0x1001120111000,[.raw 2 0x1f5f57f 19 0xa320a24011d011b0118011401120a0f012d02]⟩,⟨2,0xcfc5d18739c670,0x110012001111,[.raw 2 0x35f7f55 10 0x1320130012d06013602]⟩,⟨2,0x1bfe9bf8c2163be,0x110101010002,[.raw 2 0x35dddff 10 0x1370201330132013006]⟩,⟨2,0xaa5a72f7ff7a9a,0x1011010200111,[.raw 2 0x1d77fd5 19 0x53705360a33052f021d0616020f0f0f013102]⟩,⟨2,0x17e22b637f04d40,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x1f891fe30eb4974,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1360132013006012d02]⟩,⟨2,0xabbd9bff0b78fa,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1360201320130012d06]⟩,⟨2,0xc12d1dd3332e50,0x100102111100,[.raw 2 0x37df55f 10 0x1320130012c06012b02]⟩,⟨2,0x37677efd432c914,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201360132013006]⟩,⟨2,0xcfc268a98571b8,0x110010201110,[.raw 2 0x35f7f57 16 0x1320130012f02220801360134013306]⟩,⟨2,0x94346cfe84a2d8,0x111021000111,[.raw 2 0x357dfd5 10 0x12d0209040132022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15631.length) := [(0x7e3bedc99d3e80,9,42),(0x719038e2a1b77b4,12,14),(0x2c187b6bc9d5666,13,51),(0x2b4877877756d76,14,46),(0x90a51effac97918,14,53),(0x2707e8e9eb258fe,14,55),(0x49e9d1173a33058,16,52),(0xe33d8c92200126,16,55),(0xd7c18a9e933e570,17,53),(0x386af273f06fdf8,18,29),(0x171957ae9d6ebcc4,18,35),(0x3979de628799dd8,18,46),(0x18f705ffd8d2120,18,47),(0x3fa3e0fb5607f24,18,50),(0xaa830cb30b590a8,18,54),(0x4d97cd185f32648,19,29),(0x2d3e7deb87e54c8,19,43),(0x120dfeaef2a3884,20,32),(0x2f5d5a2acd002e,20,39),(0x8c56f9db8274154,20,54),(0x3c5091a617ff308,20,55),(0x3e88bc801391468,22,22),(0x39a52c828a26788,22,27),(0x50e34deb90dd25c,22,31),(0x3928ef9f11e75e8,22,34),(0x12729c78e3ff30c,22,50),(0x92182ae86d1c630,22,51),(0xf19c0375ece7790,22,53),(0x22f9de420437ce5e,22,55),(0x4c9efa230206bb8,24,24),(0x2225f057bf0c6f0,24,31),(0x474559e273a4b0,24,33),(0x56e39950729510,24,36),(0x41a8db2bca8c7b0,24,47),(0x94b1e67d76de4d8,24,53),(0xc8813d31f941b6,24,55),(0x4319feaf602bc8,25,51),(0x194c0c5e960a6d4,26,29),(0x3e6791222af356,26,43),(0x15b84a9fc71febc,26,50),(0x98f40201b532eb0,26,51),(0x9e892cb03933b7e,26,53),(0x170447a57c1249e8,27,47),(0x6ef45b1f43eb098,27,55),(0x10b5d943e8d4708,28,34),(0x5679c66c0bf274,29,29),(0xe134b940fca490,29,33),(0xd830700e1dde22,29,46),(0x3d1bffa542a3620,29,54),(0x8e99c945a9e03c2,29,55),(0x11fe32d1ec3bd8e,31,46),(0xa2d3b4e39adcb5a,31,50),(0xe59b91f4f22634,31,52),(0xfd26e137a2093dc,32,36),(0x9a99b5e3abbb9bc,33,36),(0x13b5625bf9bdca6,33,46),(0x10e6f896b58d766,33,48),(0x129158aaa222cf1a,33,53),(0x28f99a7867061e4,34,39),(0x750fa9e70b60a,34,40),(0x175984402b00446,36,39),(0xc8e961f2342702,36,47),(0x948dabdb989037,39,48),(0x5dc26837ddfbfb,39,55),(0xa89e996d686eb7,40,50),(0x46ae76ca3e3269,40,55),(0xb2699c25dc30876,43,43),(0x1019ba616befafa,43,53),(0xb820ccddc8b1232,47,48),(0x142501811e7fe3b8,47,51),(0x2bc2b648936282b8,50,51),(0x1bed7869849adfa2,52,52)]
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
theorem conclusion : AffineWireTree.Solves t15631 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15631

namespace W113Vega13.C00.N15633
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15633
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15633.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x91332a41c5c920a4c236,0x110101012001,[.raw 2 0x35dddfd 6 0x13402013702]⟩,⟨2,0x5844ad9ae635e13707a2,0x110101211000,[.raw 2 0x35ddd7f 21 0x53405320a310a2b0a220620021d02101411013302]⟩,⟨2,0xb400a4febe6bf0b06350,0x100101211000,[.raw 2 0x37ddd7f 8 0x131020133020a04]⟩,⟨2,0x69dec1e92b01acbfa82,0x1001020111001,[.raw 2 0x1f7f57d 32 0x134013301320608812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0xc910646c3bb2db7e4324,0x100102111100,[.raw 2 0x37df55f 10 0x1370134012c06012b02]⟩,⟨2,0x1a600fa3a9f9de9f44116,0x1001020111000,[.raw 2 0x1f7f57f 21 0x132023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x47f732782e67099959d4,0x2001010100111,[.raw 2 0x3f777d5 6 0x13302012e02]⟩,⟨2,0x2158b476e74942e0759d8,0x1001010100112,[.raw 2 0x1f777d7 6 0x13302013402]⟩,⟨2,0xa614bc6e0c71905cadfc,0x110101002111,[.raw 2 0x35ddfd5 6 0x13002013202]⟩,⟨2,0x96a3bc53fa8d11ae69f4,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩,⟨2,0x101d90bf5bfc885ad62a,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0xe2a1f3961842a7044c62,0x112101010001,[.raw 2 0x35dddfd 8 0x138020a04013702]⟩,⟨2,0x2f5edd3d590416e13478,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013202]⟩,⟨2,0xe2bb22c56b98dd37f042,0x1001010211000,[.raw 2 0x1f77d7f 12 0x1320201360130012d022208]⟩,⟨2,0xd31fe92ace2cb5220bc,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b02220401370134012c06]⟩,⟨2,0x5250579626816b89583e,0x101201010001,[.raw 2 0x377ddfd 21 0x1380205360532052f142402210416021402100f11]⟩,⟨2,0xcdae7992f1b14f7d75b4,0x201101010001,[.raw 2 0x3f5ddfd 21 0x138020a35052f052e0a23021d04160210020f1411]⟩,⟨2,0x1846bfeee24c9f201026,0x110010201110,[.raw 2 0x35f7f57 16 0x1370134012f02220801360134013306]⟩,⟨2,0x2122f4610dd03e8d1dea,0x1011021000011,[.raw 2 0x1d7dff5 27 0x12b020f380a3514340a31192f052d0a243222021f041a0e182317]⟩,⟨2,0x378681d63dd1f1e3d656,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370134012c06]⟩,⟨2,0x309d4fc0c8ca7d371dda,0x111021000011,[.raw 2 0x357dff5 20 0x13801370134012f012b02220c01320224020206]⟩,⟨2,0x4a8a541ad97c9bf8fd9c,0x100120111100,[.raw 2 0x37df55f 27 0xf380a3514340a31192f052d0a243222021f041a0e182317012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15633.length) := [(0x1834c4c99056b61b0ab0c,13,43),(0x557046835037ff1fdd104,13,46),(0x1314e07c6e5a8809b459e,13,55),(0x6433fec24814c40c63e76,13,56),(0x11a2fb9efd71b4c936362,14,43),(0x13abb3dc10f611383396,14,53),(0x5ec42afa4168053ae444,15,48),(0x27d686e955c20ea7d2532,15,53),(0x34c205de20f6d47137b94,15,55),(0xb7fa5880aded55ff3c38,16,22),(0x23ec42cff6ddea0c9985c,16,46),(0x313c0d39270aa6af8ce0c,17,44),(0x6eff4b14ad2dfccf94fa,17,54),(0x6c407a461a86e9361dd2,17,56),(0xd3136cb83a39cb2a4626,18,47),(0x144a38e936a2683846a6a,18,56),(0x23ebfcc8856c59490398,19,33),(0x760bf9f162a0e0363200,19,56),(0x2cc9faa907f8d02c0694,20,24),(0x2dd7123b108c19f54f3f0,20,54),(0x236d633842597aa9ac4d6,21,51),(0x6f2da501bf0c1a77100e,21,54),(0x25f6bb40e1381f0d8d90,22,41),(0x256ee522af7a98912ee2,22,42),(0x27021d3eba38f7e30a8f4,22,47),(0x30632ed1189d2c528e838,23,34),(0x1380d50db6737665231a0,23,46),(0x101bda0f9ff4e9aae5784,23,47),(0x990fa130829232f85400,24,29),(0x53c6b79664170d22effc,24,50),(0xf2e3dacb56e39098fa74,24,53),(0x128a97a6dec77142af6d8,24,55),(0x4f788656de010665c4b4,25,29),(0x12a478d0799bbbddf1938,25,54),(0xa5221b61a0f1275e8578,26,26),(0x3f6fe8d009f8ec66cb80,26,29),(0x4b47440c2a3276b103e,26,46),(0x43e32a8281f17b4e1b808,26,53),(0x1e6283fdd563622927b34,26,54),(0x16914e72337b4e7f5a4ee,27,47),(0xe3cd7a38aefe1bdb482c,27,56),(0x1988030a2ef26b0149d2c,29,33),(0x7086614ec017b28713ac,29,54),(0x2434394a292d5870502f8,31,46),(0x13e42cf22e82c6d6a0f36,31,47),(0x1448b5a3e2aaf630aa90a,31,52),(0x4f136a60e5a9e1e24b6a,31,56),(0x2016a0c6134d5b89269c,32,32),(0xb11ebad7d4d2090dbe8,33,33),(0x56d1b0e806e6b221cb64c,33,36),(0x341afab4ab8557b9ca5a4,33,46),(0x5ae02698324091df3fb64,33,53),(0x16d513c187e7470bac648,34,38),(0xddfc402bf2f66f3200ce,36,38),(0xf2317c221a365e2dd004,36,39),(0x39e4f13685f351886d8,36,40),(0xd44933e8658f1980599c,36,42),(0x8881893b3ba300ccba7,38,50),(0x6e4f0208c75b6fbbdf4b,38,54),(0x1ac3e6753d3232f5650f,39,43),(0x20c5b9aa595f0e3bb521,39,46),(0x98a1333c03a73eb93e7a,39,47),(0x1e86fd126275f7ddfe26,39,50),(0xa077500c1b4ddfd67bf0,39,56),(0x942630d02d48cd6657e3,40,52),(0xa4369474fdc071c47bb,41,46),(0x5815e6367a66ee6a4e60,41,56),(0xf61d6b4a8493effde9,42,43),(0x7103fec2a9d1994916b9,42,47),(0xbde914c66f4eea4ab66,42,51)]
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
theorem conclusion : AffineWireTree.Solves t15633 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15633

namespace W113Vega13.C00.N15635
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15635
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15635.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xe549c0ec99351da7b2a13500f6,0x110101012001,[.raw 2 0x35dddfd 6 0x13402013702]⟩,⟨2,0x10f9687169316f59b4beda0ccc,0x1001010102110,[.raw 2 0x1f777d7 6 0x13702013402]⟩,⟨2,0x1094dd7611b32cfe3117210008,0x100102111100,[.raw 2 0x37df55f 10 0x1320130012c06012b02]⟩,⟨2,0x10ffa959ef994dd8899c50c18c,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩,⟨2,0x40fb70e3055531ac1a7b6fc3fa,0x110101002111,[.raw 2 0x35ddfd5 6 0x13002013202]⟩,⟨2,0x984e9e7d8eb755223ddc87430,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013202]⟩,⟨2,0xd32859d9ff8717199496fbbce4,0x1001020111000,[.raw 2 0x1f7f57f 21 0x132023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x4bb9a94d87737778402fac01d8,0x1011010200111,[.raw 2 0x1d77fd5 8 0x133020a04013102]⟩,⟨2,0x43f53aa49c4939bc7cc0c9da16,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x627950096bb064ceaabc518cea,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1360132013006012d02]⟩,⟨2,0xfed474afbfa9310590afeb794,0x111021000111,[.raw 2 0x357dfd5 10 0x12d0209040132022404]⟩,⟨2,0x1a0718a9bcffbaabf1a92427b8,0x110012001111,[.raw 2 0x35f7f55 10 0x1320130012d06013602]⟩,⟨2,0x13cca7e301993cfb399c901ee2,0x1000120111000,[.raw 2 0x1fdf57f 10 0x132022404012d020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15635.length) := [(0x4d27870bab74c300bd29145ae5c,0,43),(0x3030e973db458a9588b83b444,13,51),(0x24be12cf6b8a197765e77b9fb0,14,14),(0x4a05546703167571af8a29a7f8,14,27),(0x35a7e57ab3e5e979388740962,14,39),(0x9312ba6a7501aea19ba76c58e8,14,43),(0xa1c5e680913143a34a399259e,14,47),(0x32ca7b127a8179961d2b5c26e4,14,48),(0x6bf1a0c3b20cbfac04976bc046,14,53),(0x2b755bfb1bdebb44092299e2fc,14,55),(0x2bf0272c9f58b52425d49086724,17,34),(0x26f565cd767158a75b2180f8780,17,36),(0x2511cbd06e5964251a0afeef294,18,34),(0xa00384291fda917e37d1aa1a0e,18,44),(0x1b298c2bcb06f9f19bfad3be1e4,18,47),(0x26b96a7aadef418a503c212c764,18,52),(0x1aeabb47aeacc4dfa06b7d18c22,18,54),(0x61b125717b775a3903ed468a86,18,57),(0x34aa1606f998f895401cb81244,19,46),(0x6c3d058d77bcf86f11f722197e,20,47),(0x84b5480c8218f36af797396a4,20,51),(0x4ad17731f889e60fef3862547b4,22,34),(0x31bda3da0c4af246f66a5fcdca4,22,36),(0x496e8c1493e122f12f3f1f93d4,22,51),(0x8305538f6dac4afb63d899eed8,22,53),(0x1f8ee0891dbd6e0b2cb41a52a64,22,57),(0x142dfb5a3e5e28c8d49e29b2cc0,23,34),(0xd902aaadcb0eab539727a8aa4,24,24),(0x18c2bb983647960d6b8c79548a,24,46),(0x12c66614d2d2a3adea6b6f3eba6,24,50),(0x13bafcbff87a85621799aa88e8c,24,53),(0x63fc38d650863b51aae928f822,24,54),(0xf415ca95f34834fa95434acc4e,24,55),(0x11b778e776e31813ef79affc45a,24,56),(0x17d82b8230d9a6f126ab508c908,24,57),(0x29754772c7e481c478b11efcd8,25,29),(0xe6d1161b011bec523bfc6cd0b8,26,34),(0x9ad03115ce863e3690a3b67d26,26,46),(0xac7f6717cb85a287a11f566170,26,57),(0xeaaae1fba7bcf390aa05dea4c,27,43),(0x7bad35ffe1025cd3085e293564,28,34),(0xa04d7ad728ef88c54f8c2e8c40,28,36),(0x3c13ecbb3476052046dac7a78,29,40),(0x1dd650fc833d6e4004f3ca31a,29,42),(0x5b247126394d359616411e6d54,29,43),(0x74b32e2d948332ca12bb292db6,29,44),(0x660981a78ad447bcdd0c471e28,29,49),(0x181aa29d11b7ea601cc6f293e5c,29,51),(0x1897b8dc7c15ba2af8a433c9a36,29,53),(0x140f41003ce435de7a9ac840584,29,54),(0x25400d74304622a105a7870eccc,31,34),(0xcf207f3e37f3c1fe28fe6a6204,31,36),(0x23bd1573b68dea78ab63a59fd6,31,46),(0x4a37af24724702afb65043bae4,33,34),(0x1dac7187951e1f7e4e0779f130,33,46),(0x7ea85ae3576df3cab0c51de89dc,34,55),(0x92367afa560e0cffe7b9a28d2,36,38),(0x12a8b81e37e752a2372cdd8156,36,39),(0x40f38791f927d10ab693b207f16,36,48),(0x1f0e0c6525a1765b571a691a7e,42,43),(0x5a79c5b23f0b4a921da66a0a176,43,52),(0x1c00d580fade7e3b905f1c6afdd,44,46),(0xdb140de9296f783de0373dc73a,46,53),(0x688314740fc5761afa5fe9f1edc,46,55),(0x4223a1825d5bf6a6e713dff90f,46,57),(0x496d211535c0fef19642c1f168f,47,48),(0x34607bdfb0aee3b4f955a8bcb03,47,51),(0x226e3e90c31c7cef4fb12c946eb,50,51),(0x7e64ede0c046e6546459999303,50,57),(0x4a696a8ee82d0239b26f163d974,52,52),(0xb6999e5e004450592c0e636125,52,57),(0x2284ad48592189454d7f6b648c5,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2d1e82b9462676ca47df02b384,![3,0,0,2,1,0,0,0,-3,-3,-2,4,0]),(0x5a876d06b670ae482909d72f1c,![2,1,-1,1,-2,0,0,0,-1,-1,4,-1,0]),(0x723d1b192aef2709c0e891dc,![16,12,9,-6,-21,-5,-5,32,-15,12,9,-40,17]),(0x521aa893cfa46c8107375228,![32,37,-4,-31,-6,2,2,-21,-40,32,-8,27,-21]),(0x2cad0ca91a399694e24fca8a74,![2,-4,-1,-3,-1,1,1,2,0,0,1,1,-1]),(0xdb55dd7060c754846ef04fbc,![40,-14,-11,21,17,5,2,-14,-22,-17,-9,-6,36])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15635 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15635

namespace W113Vega13.C00.N15636
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15636
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15636.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x513723463764a980,0x1001020111000,[.raw 2 0x1f7f57f 21 0x132023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x1a7d1e4de69bfa70,0x110101002111,[.raw 2 0x35ddfd5 6 0x13002013202]⟩,⟨2,0x9683cda22d91f80,0x1001010102110,[.raw 2 0x1f777d7 6 0x13702013402]⟩,⟨2,0x77afc19f8111b70,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013202]⟩,⟨2,0x4cc2d7818b912010,0x110101012001,[.raw 2 0x35dddfd 6 0x13402013702]⟩,⟨2,0xd9ef0321d3f6210,0x100102111100,[.raw 2 0x37df55f 10 0x1320130012c06012b02]⟩,⟨2,0x1db1b1bb479787e0,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1360132013006012d02]⟩,⟨2,0x2622b797aa8530a0,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x1e375fb8b49da490,0x1011010200111,[.raw 2 0x1d77fd5 8 0x133020a04013102]⟩,⟨2,0x98188ab9a7f3e0,0x110010201111,[.raw 2 0x35f7f55 12 0x1320130012d022208013602]⟩,⟨2,0xf6e3c3e30f8cc10,0x110012001111,[.raw 2 0x35f7f55 10 0x1320130012d06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15636.length) := [(0x31aebcbf1c585c190,0,43),(0xed24609903f8fc50,2,43),(0x72206a552c4f7940,2,50),(0x5d9a9078a0e26e80,12,24),(0x898034fe01a6f520,12,26),(0x219b69f6deae147d0,12,50),(0x17e6f075ec066e2b0,12,55),(0x3cfae8bfa65ff7c0,14,14),(0x7293715476fc0c0,14,18),(0x1d7914f0612727c,14,29),(0xd77a6fb62531bf1c,14,34),(0x1a7fe464ab8c10e30,14,36),(0xa2f10a069847a0,14,42),(0xa93dfd0917246940,14,43),(0x5aa63f1bebaaecd0,14,48),(0x2fb728be1223be70,14,51),(0x354524e6f8f69450,14,53),(0x69400bb1bde9d134,17,34),(0x6d22a7e26cbab220,17,36),(0x4324310918d6a72e,18,29),(0x44ebd44c5a269f70,18,36),(0x7da4019715f88070,18,44),(0x14377ed4571897a0,18,46),(0x1cf0bf1ea2503e20,18,52),(0x1b7a3892f75fe896,21,34),(0x55c54352fc6d9a54,22,34),(0x166fecd21f5eefed0,22,36),(0x2eb57ce8ad4b3a10,22,53),(0x1d5240cbce883ada,23,29),(0x292ca2966fb65640,23,46),(0xde957c5816d6e70,24,36),(0x871a7373bca4ed0,24,43),(0x6e6c64e617559870,24,47),(0x6407f295b7118fe0,24,50),(0x125127ab7c88dd00,24,51),(0xc433cea5852b94d0,24,53),(0xf71a7c956d6c50e,25,29),(0x1e3b19971f156f20,25,34),(0xade92535b99b8254,26,34),(0x44f43aa13f6938f0,26,46),(0x5fd1be2d4fff7f4,27,29),(0xd671f736380da3e6,28,34),(0x4f28a401b0907455,29,43),(0x5d0f2b8423c9efc5,29,47),(0x672492a5dcf0717,29,50),(0xdb0db21ab72515ee,29,51),(0x83fd3d55b44ab762,29,53),(0x70a45a93ab7d6c44,29,54),(0x156a5142a3961d1d,29,55),(0x889cc4eb5d49e340,31,34),(0xa1baaef4949af30,31,46),(0x4700516059f15af2,33,34),(0x153c69f0eb426ac0,33,53),(0x6cd52f67acc87659,34,43),(0x66aef7345fb0612,34,47),(0x1d45e86c80b84c9aa,34,48),(0x21811a82dadc8071d,34,55),(0xecdbbc96b11888,36,39),(0x59e3755c63d314a0,36,43),(0x4a04b55c4c1c00,36,46),(0x30dbc8b658b2fff00,36,48),(0xd5972dd9c462ebc8,36,54),(0x1cb6b6337fac85af0,36,57),(0x17ec4e08242033d58,43,52),(0xa70847d4877e678,43,57),(0x10cdd0ace2e0db050,46,49),(0x125c4b4eecfadda00,46,55),(0x2a5011ab7485a3f08,47,48),(0xca7f2e8fa8fe6a18,47,51),(0x11d18c1a466ea580,47,55),(0x249062a3e0159a118,50,51),(0x14f41bb1258d45f0,51,54),(0x8912b48965ef7790,51,56),(0x17337a57a8f03d74c,52,52),(0x24a0948540fd914c,53,53),(0x4d6588c16cd4b70,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x33cce4808d2a9250,![4,0,-1,2,2,0,0,-1,-2,-1,-2,0,0]),(0x3c0e18ffa55430,![21,-34,-40,-13,-36,27,26,28,-3,-14,12,-2,-23]),(0x1f1ddcacca1ac0d0,![4,-1,-1,2,1,1,1,-3,-1,-2,-1,2,3]),(0x2b979a5a55119b00,![1,1,0,1,0,-1,-1,2,-4,1,1,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t15636 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15636

namespace W113Vega13.C00.N15639
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15639
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15639.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,48472,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013202]⟩,⟨2,50274,0x110101002111,[.raw 2 0x35ddfd5 6 0x13002013202]⟩,⟨2,45122,0x110101001112,[.raw 2 0x35ddf57 10 0x1300201360133013206]⟩,⟨2,81042,0x110101020001,[.raw 2 0x35ddffd 10 0x1360201320202020106]⟩,⟨2,64264,0x110101010002,[.raw 2 0x35dddff 10 0x1360201330132013006]⟩,⟨2,0x24f79,0x1001010101112,[.raw 2 0x1f77757 10 0x1330132013006013602]⟩,⟨2,24484,0x1001020111000,[.raw 2 0x1f7f57f 21 0x132023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x233e9,0x1101210001,[.raw 2 0x3f5ddfd 16 0x135013301310601370133012e022308]⟩,⟨2,35166,0x1001120111000,[.raw 2 0x1f5f57f 32 0x7d371935193304d832042a012703f4245a1d5a1828172814321205bc19012d02]⟩,⟨2,54585,0x110101020011,[.raw 2 0x35ddff5 10 0x1360201040132020204]⟩,⟨2,40402,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩,⟨2,23216,0x1100102111000,[.raw 2 0x17df57f 18 0x1330131012e060135013301320130012f0a]⟩,⟨2,35860,0x100101211000,[.raw 2 0x37ddd7f 23 0x1310205350f33052f052e0a22021d04160215020f1413]⟩,⟨2,60452,0x1011010200111,[.raw 2 0x1d77fd5 23 0x5350f33052f052e0a22021d04160215020f1413013102]⟩,⟨2,13740,0x110210001110,[.raw 2 0x35f7f57 12 0x13702013502330131012e08]⟩,⟨2,32301,0x110120001110,[.raw 2 0x35dff57 14 0x13702013401330132012c012b0a]⟩,⟨2,94841,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201320130012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15639.length) := [(9060,0,0),(18254,0,1),(18158,0,2),(18105,0,3),(18142,0,4),(17993,0,5),(18095,0,6),(18084,0,7),(18038,0,8),(18059,0,9),(18080,0,10),(18127,0,11),(18145,0,12),(9231,1,1),(18212,1,2),(18231,1,3),(18528,1,4),(17789,1,5),(18089,1,6),(17978,1,7),(17911,1,8),(18038,1,9),(17800,1,10),(0xab4b5,1,11),(18287,1,12),(0xb528c,1,14),(0xa3f05,1,51),(0xc9437,1,54),(9053,2,2),(18120,2,3),(18292,2,4),(17973,2,5),(18101,2,6),(18056,2,7),(17974,2,8),(18074,2,9),(17943,2,10),(18137,2,11),(18192,2,12),(0x34df04,2,51),(0xa96f8,2,55),(9047,3,3),(18265,3,4),(17941,3,5),(18118,3,6),(18056,3,7),(18011,3,8),(18089,3,9),(17950,3,10),(18144,3,11),(18136,3,12),(9289,4,4),(17666,4,5),(18102,4,6),(18016,4,7),(17905,4,8),(17986,4,9),(17726,4,10),(18321,4,11),(18279,4,12),(9178,5,5),(18111,5,6),(18159,5,7),(18234,5,8),(18143,5,9),(18332,5,10),(17979,5,11),(17893,5,12),(9029,6,6),(18095,6,7),(18075,6,8),(18087,6,9),(18081,6,10),(18065,6,11),(18110,6,12),(9038,7,7),(18145,7,8),(18093,7,9),(18133,7,10),(18059,7,11),(18054,7,12),(9062,8,8),(18149,8,9),(18213,8,10),(18002,8,11),(18031,8,12),(9047,9,9),(18142,9,10),(18069,9,11),(18053,9,12),(0x55756,9,50),(9173,10,10),(17933,10,11),(17936,10,12),(9055,11,11),(18202,11,12),(0x116706,11,46),(9071,12,12),(0x1dde3,13,50),(0x19c51,14,29),(0x3dec5,14,43),(30929,14,50),(0x33f1f,17,36),(11774,17,46),(0x5e8e0,17,49),(88221,18,47),(12911,19,29),(46296,19,46),(57554,19,50),(0x22773,20,36),(41365,20,51),(0x314e2,20,55),(0x198e9,22,34),(3352,22,50),(55105,22,51),(18101,24,29),(4272,24,39),(0x1d607,24,47),(0x2011c,24,49),(82574,24,50),(57207,25,50),(46194,26,50),(50740,27,50),(66012,29,29),(0x1b896,29,44),(0x4d501,29,47),(94663,29,49),(0x9e9af,29,51),(0x47b5e,29,54),(25321,32,55),(8715,33,46),(0xdffbc,34,34),(0x4d35b,34,50),(0x1c117e,34,55),(0x2e847,35,55),(21935,36,39),(10988,36,46),(0x5e446,36,47),(0x111730,36,53),(6727,39,44),(1084,39,47),(12325,40,50),(0x7c474,43,43),(20310,43,47),(0x2b036,43,53),(0x1a5afa,43,54),(0xa55de,44,46),(0x4d17c,44,55),(0x25b97,46,46),(0x10931c,46,51),(0x1a6ea0,46,55),(0x6160e,47,48),(0x115b92,47,49),(0x24a19c,47,51),(0xc3f79,47,53),(0x1bbe55,47,55),(0x14fb08,49,53),(0x1886b6,50,51),(0x70d65,51,51),(0x66265,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(648,![8,33,14,13,40,-29,0,-7,-15,-6,-27,15,17]),(80824,![4,-1,-1,3,-1,0,-1,1,-3,-1,0,3,-2]),(39649,![0,1,2,2,0,1,-2,0,-1,-4,2,-3,0]),(1071,![10,20,25,-11,-21,40,3,-8,-19,8,-29,-1,1])]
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
theorem conclusion : AffineWireTree.Solves t15639 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15639

namespace W113Vega13.C00.N15641
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15641
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15641.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xb928c70ae656,0x1001010121100,[.raw 2 0x1f7775f 10 0x1320202040136020104]⟩,⟨2,0x95c1d196cbec,0x120101010001,[.raw 2 0x37dddfd 21 0x1360205380532052f021d0416021402110a010f11]⟩,⟨2,0xcb14b0a87fec,0x1001120111000,[.raw 2 0x1f5f57f 19 0xa320a24011d011b0118011401120a0f012d02]⟩,⟨2,0x63b43f3e60a,0x1001010101112,[.raw 2 0x1f77757 10 0x1330132013006013602]⟩,⟨2,0x257a70688868,0x1021010101110,[.raw 2 0x1f77757 21 0x5380532052f021d0416021402110a010f11013602]⟩,⟨2,0x94ae10e665ba,0x110101001112,[.raw 2 0x35ddf57 10 0x1300201360133013206]⟩,⟨2,0x9bd19d168f4,0x110101002111,[.raw 2 0x35ddfd5 6 0x13002013202]⟩,⟨2,0x1ba4d7d49c06,0x1101210001,[.raw 2 0x3f5ddfd 14 0x13501330131060138020b020106]⟩,⟨2,0x95c5adcd2ea,0x110101020011,[.raw 2 0x35ddff5 10 0x1360201040132020204]⟩,⟨2,0x75f5be9cfeb2,0x121101010001,[.raw 2 0x375ddfd 10 0x135020b040138020104]⟩,⟨2,0x71108a6d3902,0x1010010201110,[.raw 2 0x1df7f57 14 0x138020104013501330131020b08]⟩,⟨2,0x42e5c45ae230,0x1001102111001,[.raw 2 0x1f5f57d 27 0xa370535053205310a30052b0a24021a0218021404121417012f02]⟩,⟨2,0x1f5e423b0d34,0x101101210011,[.raw 2 0x375ddf5 28 0x19b3301b431192c0129141e521d141c141b281a281302b115013802]⟩,⟨2,0x34731eed420a,0x121101010011,[.raw 2 0x375ddf5 22 0x12a01290128012701261421461d141a01af11013802]⟩,⟨2,0x1a30cc70b36a,0x1020010101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x65bf2929e2,0x11012000111,[.raw 2 0x3d77fd5 18 0x135013301320130012f0a01330131012e06]⟩,⟨2,0x1582dfe27bc0,0x110110201110,[.raw 2 0x35d7f57 30 0x193205311e2f012701a0220a21161f081e0a1d0a1802140a106919013702]⟩,⟨2,0x1074c3ae941a,0x110112001110,[.raw 2 0x35d7f57 32 0x32322331782f232e04271a21521f141d061922180e140610280102a21b013702]⟩,⟨2,0x9419be9865c2,0x1011012000111,[.raw 2 0x1d77fd5 27 0x5380a3705350a3305300a2f142b062106180214060e2317013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15641.length) := [(0x33347cd6753cc,3,54),(0x56876065c6770,9,49),(0x91a9bef7fda24,11,11),(0xdd211b26ea20,11,14),(0xc6c83b8eed7c,11,18),(0x5768bb6d6f41c,11,26),(0x7f22c5f679cb2,11,48),(0x19b41ade85752,11,55),(0xe4f4acd04dc4,12,26),(0x249390f8f2d64,12,33),(0x66a1ab71bfc,13,51),(0x5938231e60cc,14,14),(0x70c147a85b82,14,47),(0x100484adab716,14,50),(0x2e807c7bd45e8,14,51),(0x14e585a2e318,16,36),(0x43c6d120c334c,17,36),(0x5a61726e6792,17,46),(0x2c803c04e9e48,18,47),(0x1886b974bd750,18,49),(0xa65efa1c479c,18,50),(0x47d947fa23e2,18,54),(0x1f734d97cc9ee,18,55),(0x9cd8a1b08dc8,20,36),(0x81d5f425dae,20,39),(0x160ea391cecf8,20,47),(0xd36b791433b4,20,49),(0x876bd939a3b0,22,50),(0x2e94faa1eb924,22,51),(0xfa8222f49f80,24,24),(0x3f9d34e3e0c0,24,46),(0xfcdc0cf5b0a,24,47),(0x17c9213fd3ea,25,50),(0x1a6bc530f23e8,26,46),(0x3b85dd89ddcc,26,48),(0xe3c9b4411e70,26,50),(0x28b5987d7b68a,27,47),(0x1419065ba0e86,27,55),(0x248f751330c,29,39),(0x54834bef4ac,29,42),(0x53302cb7c37a,29,49),(0x482af08a06a2,29,50),(0x1099e843a1f6a,29,53),(0x1acac8ca1c9da,29,54),(0xdca56f590f78,29,55),(0x2b1198af72798,31,56),(0x187733e86a062,33,51),(0x94e1c8d008420,34,36),(0x21ff5b15c63e,34,39),(0x43374af8dfd46,34,49),(0x1c5195aee2c32,34,56),(0x397267d54946,36,39),(0x782e54ca813a6,36,48),(0x1c8a93b8fabca,36,56),(0x578d942393c,39,56),(0x3e76fcaa0fa9,40,50),(0x250c6374302f,42,50),(0xed6a5384de4b,43,43),(0x2067e47a73e10,46,46),(0x9e0e70a58aa3,46,48),(0x24c2ff50b0969,46,51),(0x3a6b4c0088cd3,48,52),(0x3fe0d3d03f8b7,48,56),(0x2e0259ce01691,49,53),(0x68b9736e6861f,50,51),(0x5219b5124dbb,50,53),(0x829cd078407c8,50,54),(0x2bb9bf0e5d347,50,55),(0x1e28ff42e1ee1,51,52),(0x5f1a1f7159b0a,51,55),(0x3d4aff764fb89,52,52),(0x3fc82b5b4ed7f,56,56)]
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
theorem conclusion : AffineWireTree.Solves t15641 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15641

namespace W113Vega13.C00.N15642
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15642
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15642.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2c6648dc4e0090278791048f861e,0x1001010101112,[.raw 2 0x1f77757 10 0x1330132013006013602]⟩,⟨2,0x8a40ad737f67b9eb54ec19af1858,0x1101210001,[.raw 2 0x3f5ddfd 20 0x1350133013106013301320130012f012e02220c]⟩,⟨2,0x12a42cf4d0cc454ce1e301669658,0x100101211000,[.raw 2 0x37ddd7f 21 0x13102053705350a33052f021d04160210020f0f11]⟩,⟨2,0x6fd092568c7d9dcbaa67c964e41c,0x110101020001,[.raw 2 0x35ddffd 10 0x1360201320202020106]⟩,⟨2,0x18ea1224d51e529a37372862d178,0x1001010121000,[.raw 2 0x1f7777f 25 0x132020537053514330a2f052e052c0a240a21061d040f1e15]⟩,⟨2,0x336e253607a188a1ab3ffe627e22,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013202]⟩,⟨2,0x4897a46f5999fa50ce59cd9da6b0,0x1001120111000,[.raw 2 0x1f5f57f 19 0xa320a24011d011b0118011401120a0f012d02]⟩,⟨2,0x65cd90102cffd08b8588da21753a,0x110101020011,[.raw 2 0x35ddff5 10 0x1360201040132020204]⟩,⟨2,0xae4701089f403f3fa223c1a5266,0x1100102111000,[.raw 2 0x17df57f 18 0x1330131012e060135013301320130012f0a]⟩,⟨2,0x6bca55da827997331308e6933f8,0x1011010200111,[.raw 2 0x1d77fd5 21 0x53705350a33052f021d04160210020f0f11013102]⟩,⟨2,0x313e781f1f5954088a0a14112b4,0x21101010001,[.raw 2 0x3f5ddfd 16 0x13502013301320130012f012e02220c]⟩,⟨2,0x4a9c5a353c54e24396f9b85d356,0x1001102111001,[.raw 2 0x1f5f57d 27 0x5381e370535143219301424022102180417061406122d17012f02]⟩,⟨2,0x2af9ea393679a531bd7658a8c5d4,0x11012000111,[.raw 2 0x3d77fd5 18 0x135013301320130012f0a01330131012e06]⟩,⟨2,0x330083c3d8b0a60e198007f172be,0x1011012000111,[.raw 2 0x1d77fd5 27 0x53705350a3305300a2f052e0a2b022104180216020e1417013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15642.length) := [(0x1c1f349d233063fdf892d5ea0376,3,51),(0xc0483bef37b64ecd5d363a57bf8c,11,29),(0x731b4ffaa8bd58a60164aae072cc,11,48),(0x1302fce9b627ebb026dc179e87c0,14,14),(0x19b186055eafe4df015ffe1678ac,14,22),(0x3bfb292bd729c850dd8bc51bf452,14,43),(0xcfbfc1f2da3c14d1afe2455fbb80,14,50),(0x10be2ad2ba2e20b259c6aa170d278,14,51),(0xad1110c010ccd32e88ea7b0d4dde,16,46),(0x5f5f1a8815b701c0e927469842d8,16,47),(0x2c8d02632ed9317c33458c4e28f0,16,50),(0x63824384265d42248268544d08c4,17,36),(0x6a20a85cd60d5bfdcb3ba4c18702,17,56),(0x126e86cedd561d5c3ad05b0b5a2ae,18,47),(0x6c4e57a275dd218ba95b08483214,18,49),(0x12a9d5d8dda0b4642579f47e5a4ec,18,50),(0x11e7e0a8d357f34907e45984ca4d6,18,55),(0xa73f82acd3dbae170db141e17c84,20,36),(0xc4d59646f0a1f0cb4e5233a43fa4,20,47),(0x90c97eaec89911ec7c1c877aa24e,20,49),(0x5890147f3c80b28b765043fbb748,20,54),(0x86e09f66df4b7d4a00ad27030c3e,22,51),(0xfadde6199426b17d927f9bb7140a,22,54),(0x916732b0c7c2e6c2a016251955dc,24,36),(0x15c23bde5b1ca1e40f651297d7ce,24,47),(0x14e9353c6f38e07d2d0f1e27d2e00,24,50),(0x1b813b41e852810b027cde7bff00,26,50),(0xeb8d5aff77d946b9ebad28494ecc,27,47),(0x1d3934578f1c298fc9bbf0b22cfa,27,49),(0x16442358be305b32f7db63347b594,29,36),(0xe8dc19fc681fd761ebffcd11f8c2,29,43),(0x156e3734c03ac2e7196c5982280f0,29,51),(0x297fbb9b7d02587925bf673c87698,29,54),(0x1da0bcb741a01ac6caff2b82c2e,31,39),(0x220f0b8645586d86468d4d1a4058,31,50),(0x68d8b8928f7625bee6a29156b0bc,31,55),(0x10960646aa85ce2d897fc49356c2c,32,36),(0xee71814ced6796aef7953db4df5a,33,46),(0x3ec75a87769ae9369fd70a59da68,33,50),(0x1c0b015f169bd622d8b60b0e830b0,33,51),(0xb93b00b48a5ead8b37e20a3a54ea,33,56),(0x1e7c3b46f9f7af0668b43927e9ac,34,39),(0x6454a73d97f16016164b1552c790,34,43),(0x5a0375d626e40f1bf5edc140fb44,34,46),(0x565d30cf152a99126cf250f32890,35,56),(0x2553f738150b10f489d9ce96b004,36,39),(0xee82c6650ce33dbbf36c89643f5a,36,50),(0xa5291e036c6d5fb89bcf65cf2d0,36,53),(0x6cfe618da5f01c4e340226a133f,39,43),(0xa5755c215a5e5bbcc610331696d,39,53),(0x5d5a54dcf5a77cedd8b3d5e166a,39,54),(0x56c06ec0ae7cd82c9378a7b0386,42,53),(0x5491b4ea24e47e3886b7df881ec8,43,43),(0x1833768c1edf5856274b631c1925c,43,53),(0x553ff44960833c10300075b24fa5,43,55),(0x118b20b3c30a9087dc1a77fda187,46,46),(0x1af958375a8984d3ec68ea11fb97e,46,52),(0x2b1de1e1ba9c7b36c5b7c76e0d98,46,54),(0x1a49c7060d28d02a1552f3de5a316,47,48),(0x22633110b8d868cee6dbe2decb34,47,51),(0x3865e0ff962b8d0f51831a96b30d5,47,56),(0xebd65ba8a71dd473131522c8e6aa,48,55),(0x41f317ec4a3a44925765746cec720,48,56),(0x49152b4f6fce4e681cac151c1e245,49,53),(0x526b34c4bb98026741c1f87457e24,50,51),(0x6cdbd1561988f4756f76dba34baf,50,54),(0x69228d3d84f563980bf16011ec3d9,50,56),(0x1317ff409aafd2f41995714428d1c,51,55),(0x55281211b2e4956c287ef28c9d3e,53,54),(0x6d6aa2135d5609b5163e9c14179d,53,55),(0x2f4c814c8314f6f2f12bb2c8417ae,55,56),(0x76e40b9d677e1494c05bed847b3b,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x53d0e62211d5c990c17e055f85a8,![3,-1,-2,2,0,0,0,1,-4,-1,2,2,-2]),(0x1b82593b76f646f04069f093dc,![34,13,3,40,-5,-9,30,-16,-6,-4,-32,-11,28]),(0xd2a02d13b49812acac3569a0cc,![22,-40,10,-30,9,-31,23,23,-17,-4,5,-38,2]),(0xdad4af87413e450ba4d0807894,![40,2,-25,21,0,-4,7,1,-23,-12,16,-23,-12]),(0x101ffdc857715394db9bc3e72c,![8,23,-38,-36,-13,18,0,-18,-37,30,23,40,33])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15642 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15642

namespace W113Vega13.C00.N15643
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15643
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15643.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x179b6c4d715047f0ff5523e6a4,0x110101011002,[.raw 2 0x35ddd7f 6 0x13402013302]⟩,⟨2,0xfa40ce159f7ea41a8961f16ff4,0x1001010102110,[.raw 2 0x1f777d7 6 0x13602013402]⟩,⟨2,0xaee3b596a7b313334e82da3ad2,0x120101011001,[.raw 2 0x37ddd7d 16 0x13402013601350133012f012e02220c]⟩,⟨2,0x63a6d5dff4fae615014e4983e,0x110101211000,[.raw 2 0x35ddd7f 21 0x53405320a310a2b0a220620021d02101411013302]⟩,⟨2,0xb63ad43409440e7a07c274d70,0x1001010121000,[.raw 2 0x1f7777f 27 0x132020a3519330a2f0a2e0a2c0a240a220c21041d020f020d2317]⟩,⟨2,0x167c54e280321abde53b126aa98,0x1001020111000,[.raw 2 0x1f7f57f 21 0x132023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0xba97ab7fd114b48c20502b5f12,0x110101020111,[.raw 2 0x35ddfd5 27 0xa3519330a2f0a2e0a2c0a240a220c21041d020f020d2317013202]⟩,⟨2,0x6e0f2e3810b75ef3cd3086fd50,0x112101010001,[.raw 2 0x35dddfd 8 0x135020b04013602]⟩,⟨2,0x939d3a45deb5f9fe6624c0162,0x1001120111000,[.raw 2 0x1f5f57f 19 0xa320a24011d011b0118011401120a0f012d02]⟩,⟨2,0x65c8d8cd6357343562ff6cc196,0x110101002111,[.raw 2 0x35ddfd5 6 0x13002013202]⟩,⟨2,0x7701941a5ef123060b2878504,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013202]⟩,⟨2,0x1637166cbc3e7930883c84be64,0x1002010101110,[.raw 2 0x1ff7757 8 0x136020135020b04]⟩,⟨2,0x277669267b296d4deb54ce6e32,0x1102111000,[.raw 2 0x3f5f57f 14 0x13601350131060133012e012d06]⟩,⟨2,0xd925b2d0f16b3a621841e8dc26,0x1001102111000,[.raw 2 0x1f5f57f 14 0x136013501330131012e0a012d02]⟩,⟨2,0x41bb6cdd75d0dc253356f3c7de,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012b02]⟩,⟨2,0x85bcfe599e14209653a71f636,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020131020204]⟩,⟨2,0x8dfbc3727a50012c02f3deacf8,0x1110010201110,[.raw 2 0x15f7f57 16 0x136012e012d02220801350133013106]⟩,⟨2,0x75525fe5f687c274cbacfaf3e8,0x11012000111,[.raw 2 0x3d77fd5 14 0x1360135012d0601330131012e06]⟩,⟨2,0x945f298e034e8b58edcf7bdfbc,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x11b958c93e1325d833bbdaf410,0x1100120111000,[.raw 2 0x17df57f 14 0x1320224020b0601360135012d06]⟩,⟨2,0x28c0bf35c1b8f5663c5bf79eae,0x110010201110,[.raw 2 0x35f7f57 18 0x1360134012f022208013502330131012e08]⟩,⟨2,0x8a5b4e62f0474dec6c357725c,0x110012001110,[.raw 2 0x35f7f57 16 0x1360134012f06013502330131012e08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15643.length) := [(0x43642f1b2e58e7fa1bc76de0988,11,34),(0x51a0d8fdaf30632177b47c3ed48,11,35),(0x82aab6af96835c50a0fc4064d8,14,14),(0xfa90f5a9640b2d1cd47b5769b8,14,29),(0x4c32356a492d324a87102bf7d18,14,34),(0x3274240920d695d7c3022596a3c,14,36),(0x4f96368f70b41617d699634b43e,14,43),(0x23e71875f940a2a6c2791782414,14,47),(0xf102a5ffc5eb68bbd5b878f070,16,34),(0x12a145451e5d3e6f5950785c632,16,46),(0x68200dec2870342dea32dd94080,17,34),(0x148eb71775f3416599781f1ac9a,17,51),(0x1b8468fcc7a197935bbf30173c4,18,34),(0xa32dcbf94d35e70ed9d50cd712,18,44),(0x33e7e3ec32896df90d376d833c2,18,46),(0x205758502cbccc8e53532d67498,18,50),(0xe56912912586d28887f96ed9f0,18,53),(0x55b660eeece3fdde1cff2988f6,20,47),(0x4662a332149a3bd1fb56f31d3c8,22,34),(0x7e9893ac4b1af0cde665e0a9f58,22,36),(0xbfa67be1ea4f135c332418e4a2,24,43),(0x12fe34113a6146d181d853cc832,24,46),(0x467455e3f3922e9cb44fa6be93e,24,47),(0x5b695062398c1f642e887fb94a,25,51),(0x87d3860c3d75d534b26a850224,26,34),(0xbd0d263b6cc30181d250334f30,26,46),(0x124293f034e211006562e93c566,27,47),(0x66e31c1bc617416570835395e,27,53),(0xe050664bc650ce9ffc092bc34,29,29),(0x1e98bc7f83735a5145c78266600,29,35),(0x18669c7ed39bbbe6c63d09d9b1c,29,47),(0x231d43dcc9a44de09112227f5e,29,48),(0x28beea2790ec728c6fab7955ce4,29,49),(0x4d172617605f3032bf642575c58,29,51),(0x92a91cf937e3203c33389136e7c,31,34),(0x2872090c59866df069d1fb68554,31,36),(0x7b51bb236b7ab7e4413526ddc,31,46),(0x44eae4eaebb82998002a1557ec8,32,34),(0x23a3fba7fc56bcf29930cf1598,32,51),(0x21654de79fe8c64f0cea6c14128,33,34),(0x6d76c585c48603426d6ff2bda76,33,46),(0x337eee200bd0da75a47bb6ecf22,33,51),(0x71b5cc86fd6026eb785576f21a,36,38),(0x5f44637c91c10fa28768682d42,36,39),(0xf12c20d87053dd1fad7d2b0b6c,36,48),(0xdb304669df404c4f40265df0542,36,53),(0x1cd972effd6f06242004f8980d,40,50),(0x1d4d5eea8b14c6ac6710ddb4db,42,50),(0x4961d943b1cc6d07c27eee4b1f,42,53),(0xaee003d8a761f8fc6bfaa299e3,43,53),(0x5a5897b0b7e0918b49edfceed10,44,54),(0x57b0d9b1c38a25ff5c53f5c610e,46,49),(0xc840187c0be3d2e9e41ae47a224,46,54),(0x1363f8fc58a547821b55f98028ae,47,48),(0xfc0989833124dce268ca7375ca,47,51),(0x61523e0b71b25f7775354709cc9,49,53),(0x5ddf9b0fba1a071c3c39b421b01,50,50),(0x5c0e08ac964a1616d139d065551,50,51),(0x400801915d4de68adc7a7900696,50,53),(0x145dad1c5bf49c0fa5f2f81cd784,51,54),(0xde7cdbb4961aa7eea570ab157d,53,53),(0x329403a4b226dd1e89aa6de7c36,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3422e8b6a9f81280f2be854454,![4,1,-3,0,1,0,0,1,-2,0,-1,4,1]),(0x34c04576e67b93e009848d777c,![4,-3,2,1,1,-1,-2,2,-1,-2,3,-2,0]),(0xa24696be6fbc8b172f52531144,![4,0,-3,0,1,1,1,-2,-1,1,-1,0,1]),(0xe6af18da2edd0e669ef5ea58,![7,10,21,-30,-18,1,-8,-7,-4,1,26,40,28]),(0xdb9f0202c1904f7d22c6044e1c,![2,-2,0,0,0,2,2,-2,3,-1,-4,-1,1]),(0x17981cc44ea2cfba0647c1b70,![8,30,23,11,40,-26,-24,-15,-2,0,-18,1,12]),(0xb36736a15d95ab56896122ce64,![4,-1,0,3,0,0,0,0,-2,-3,1,-1,-1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15643 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15643

namespace W113Vega13.C00.N15645
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15645
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15645.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,72715,0x1001010100120,[.raw 2 0x1f777df 23 0x134020a3514320a31052d0a240821021f061d04161913]⟩,⟨2,21581,0x1001010200110,[.raw 2 0x1f77fd7 21 0x134020532052e052d1e2414230221081c0a001911]⟩,⟨2,0x34f38,0x1001020111000,[.raw 2 0x1f7f57f 21 0x132023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,78469,0x110101002111,[.raw 2 0x35ddfd5 6 0x13002013202]⟩,⟨2,1340,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩,⟨2,0x1a69a,0x110101011021,[.raw 2 0x35ddd7d 23 0xa3514320a31052d0a240821021f061d04161913013402]⟩,⟨2,61423,0x110101211001,[.raw 2 0x35ddd7d 21 0x532052e052d1e2414230221081c0a001911013402]⟩,⟨2,45177,0x1011010200111,[.raw 2 0x1d77fd5 8 0x133020a04013102]⟩,⟨2,25296,0x110101211000,[.raw 2 0x35ddd7f 23 0x5350a320531052f0a240420021d021c02160f13013302]⟩,⟨2,0x1d306,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,11360,0x111021000111,[.raw 2 0x357dfd5 10 0x12d0209040132022404]⟩,⟨2,70667,0x110021000111,[.raw 2 0x35fdfd5 27 0x12d020a351e3205310a240a22021f041d021b0818021702142317]⟩,⟨2,74736,0x1001120111000,[.raw 2 0x1f5f57f 27 0xa351e3205310a240a22021f041d021b0818021702142317012d02]⟩,⟨2,73031,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,19573,0x1000120111000,[.raw 2 0x1fdf57f 10 0x132022404012d020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15645.length) := [(0x2d3628,0,0),(27185,0,1),(27131,0,2),(26653,0,3),(26523,0,4),(26955,0,5),(26183,0,6),(27230,0,7),(25760,0,8),(27303,0,9),(26762,0,10),(26327,0,11),(27483,0,12),(35633,0,18),(48773,0,29),(0x1beeef,0,35),(0xf13e6,0,43),(0x208510,0,46),(0x1987ca,0,48),(0x7ba6f,0,49),(0x4cf4fb,0,50),(0xa82af,0,53),(13617,1,1),(27062,1,2),(27707,1,3),(27805,1,4),(26410,1,5),(25829,1,6),(26915,1,7),(25143,1,8),(27289,1,9),(25635,1,10),(27843,1,11),(27403,1,12),(12941,2,2),(27108,2,3),(27756,2,4),(25733,2,5),(27155,2,6),(26230,2,7),(26654,2,8),(27273,2,9),(26159,2,10),(27690,2,11),(26549,2,12),(0x76b1d,2,33),(0x1158ce,2,36),(0x2be506,2,50),(0x2b922c,2,52),(0xad485,2,53),(13484,3,3),(27247,3,4),(25949,3,5),(26827,3,6),(25723,3,7),(27227,3,8),(26053,3,9),(26390,3,10),(27565,3,11),(27318,3,12),(0x2d4d1,3,34),(0x364328,3,46),(13621,4,4),(26093,4,5),(26571,4,6),(25637,4,7),(27076,4,8),(25452,4,9),(26138,4,10),(28102,4,11),(27625,4,12),(13189,5,5),(27928,5,6),(26858,5,7),(27433,5,8),(26922,5,9),(27542,5,10),(26635,5,11),(26243,5,12),(13232,6,6),(27171,6,7),(27321,6,8),(26614,6,9),(27051,6,10),(25722,6,11),(26101,6,12),(13680,7,7),(26627,7,8),(27469,7,9),(27674,7,10),(25598,7,11),(26981,7,12),(14149,8,8),(25815,8,9),(26880,8,10),(27116,8,11),(25137,8,12),(13384,9,9),(27452,9,10),(26593,9,11),(27837,9,12),(0x6c6d53,9,36),(0x274997,9,47),(13734,10,10),(25763,10,11),(25940,10,12),(13190,11,11),(27298,11,12),(0xf366a,11,22),(0x308d7,11,24),(0x46ae1,11,32),(0x418d7,11,43),(13702,12,12),(0x18a73,14,14),(25110,14,18),(0x3fa55,14,53),(27251,17,44),(0x62dfd,18,29),(0x8c0f2,18,34),(0x40209,18,44),(84228,18,50),(14720,22,29),(59390,22,33),(0x6ccd2,22,34),(0xbea66,22,36),(37780,22,44),(36921,22,50),(35175,24,24),(0xc7b72,24,34),(0x42d63,24,46),(0x45ae5,24,50),(0x7310d,24,53),(9383,27,27),(41716,28,45),(0x2b088,28,47),(86425,29,29),(0x294a9,29,43),(0x32e58,29,48),(0xc8f9b,29,50),(51718,29,51),(20784,29,53),(0x387fd,32,34),(0x7ec24,33,34),(0x610da,33,46),(0x147129,34,43),(0x1c49d3,34,48),(0xce585,34,49),(0x100063,36,46),(0x15945b,36,48),(0xe8f85,43,53),(0x87618,44,53),(0x147c8a,45,48),(0xf74dd,45,53),(51321,46,46),(0xc0693,46,49),(0x14a5d9,46,50),(0xaa9d3,50,50),(0x1cbde3,50,51),(0x4a278,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(11606,![1,4,2,2,4,-3,-2,-2,-3,0,-4,3,3]),(428,![7,40,19,25,36,-26,-24,-25,-25,-3,-36,34,32]),(30096,![1,0,0,-2,0,4,3,-4,-3,0,-3,0,0]),(738,![1,-21,12,6,-16,9,3,20,-19,-22,3,40,1]),(2145,![24,13,-5,-14,-19,-1,-8,25,-40,29,9,-14,23]),(196,![13,-15,-40,6,20,-21,19,5,-9,25,-7,23,-23]),(552,![13,32,-13,-33,-31,-40,39,-21,20,-22,24,24,22])]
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
theorem conclusion : AffineWireTree.Solves t15645 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15645

namespace W113Vega13.C00.N15647
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15647
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15647.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3255b,0x1001020111000,[.raw 2 0x1f7f57f 21 0x132023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,14091,0x1001020111001,[.raw 2 0x1f7f57d 30 0x13202000408812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x2d7fd,0x1001010200110,[.raw 2 0x1f77fd7 21 0x134020532052e052d1e2414230221081c0a001911]⟩,⟨2,50851,0x1001010200111,[.raw 2 0x1f77fd5 8 0x133020131020a04]⟩,⟨2,46353,0x110101211001,[.raw 2 0x35ddd7d 21 0x532052e052d1e2414230221081c0a001911013402]⟩,⟨2,48109,0x100120111100,[.raw 2 0x37df55f 10 0x1350224020b06012b02]⟩,⟨2,31051,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩,⟨2,65513,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012b02]⟩,⟨2,0x24b84,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x1b2db,0x110101002111,[.raw 2 0x35ddfd5 6 0x13002013202]⟩,⟨2,60625,0x1001120111000,[.raw 2 0x1f5f57f 19 0xa320a24011d011b0118011401120a0f012d02]⟩,⟨2,21325,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13602013102]⟩,⟨2,7819,0x120111100,[.raw 2 0x3fdf55f 10 0x135022404012b020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15647.length) := [(13429,0,0),(26780,0,1),(26981,0,2),(27128,0,3),(26844,0,4),(27077,0,5),(27060,0,6),(26915,0,7),(26577,0,8),(26887,0,9),(27117,0,10),(27322,0,11),(26863,0,12),(0x2fd5e,0,14),(0xebea9,0,18),(0x518e8e,0,34),(9559,0,40),(0x11a2e6,0,46),(0x2cf9b8,0,50),(13348,1,1),(27056,1,2),(27273,1,3),(26758,1,4),(27177,1,5),(27074,1,6),(26968,1,7),(26321,1,8),(26788,1,9),(27157,1,10),(27479,1,11),(26899,1,12),(13491,2,2),(26912,2,3),(26993,2,4),(26903,2,5),(26866,2,6),(26980,2,7),(27079,2,8),(26936,2,9),(26789,2,10),(26698,2,11),(27034,2,12),(26903,2,36),(0x1f8ac,2,46),(0xeca73,2,52),(13303,3,3),(27140,3,4),(26703,3,5),(26732,3,6),(26986,3,7),(27640,3,8),(27108,3,9),(26608,3,10),(26268,3,11),(27085,3,12),(0x8c6c5,3,34),(0xd58be,3,44),(13453,4,4),(27064,4,5),(27061,4,6),(26895,4,7),(26602,4,8),(26826,4,9),(27133,4,10),(27402,4,11),(26827,4,12),(13385,5,5),(26829,5,6),(26971,5,7),(27418,5,8),(27081,5,9),(26736,5,10),(26458,5,11),(27046,5,12),(13400,6,6),(27022,6,7),(27401,6,8),(27116,6,9),(26753,6,10),(26461,6,11),(27087,6,12),(13450,7,7),(26789,7,8),(26918,7,9),(27023,7,10),(27096,7,11),(26870,7,12),(12761,8,8),(26530,8,9),(27641,8,10),(28504,8,11),(26549,8,12),(13446,9,9),(27200,9,10),(27394,9,11),(26853,9,12),(13338,10,10),(26234,10,11),(27142,10,12),(12707,11,11),(27341,11,12),(0x2f2da,11,17),(0x2e536,11,29),(0x169f9c,11,46),(0x17857c,11,52),(0x166627,11,54),(13424,12,12),(6995,12,50),(0x174855,12,52),(0x1961a,13,54),(13888,14,14),(18707,14,18),(0x45a51,14,36),(0x399bc,15,34),(6190,15,46),(0x4d4b2,17,34),(0xe5398,17,36),(0x24f47,17,46),(71824,17,47),(0x1a657,17,50),(0x362bb,18,29),(0x2f756,18,43),(0x2d0d2,18,45),(73944,18,50),(0x20b72,22,46),(0x33531,23,34),(0x77079,24,34),(0x1b073,24,36),(0x843ef,24,46),(0x4adc1,24,49),(0x52e0a,24,50),(0x88a1c,24,52),(0x58c22,26,46),(0x69eaf,26,52),(0x6a3f2,26,54),(92618,28,46),(78574,29,29),(0x5392e,29,36),(330,29,40),(73918,29,43),(0x64a58,29,50),(0xbad04,29,52),(17860,31,34),(88877,31,46),(0x5491a,32,34),(0x7c26d,32,36),(0x2b484,32,46),(0x1aa7b,32,49),(0x69e77,33,34),(20051,33,46),(0xaf644,34,36),(0xc4112,34,49),(0x221b88,34,53),(74096,36,42),(0x4e3fab,36,54),(17989,42,43),(40800,42,45),(63481,44,48),(0x7982d,44,49),(0x154d5e,45,54),(0x3df5e,46,53),(0x5ed6d,47,48),(0x4cd9b,47,54),(0x13e15c,52,52),(0xb8548,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(61218,![0,4,2,2,3,-2,-1,-3,-2,-1,-4,2,3]),(57819,![0,0,1,0,2,1,1,-2,-2,-3,1,-4,0]),(358,![10,15,-5,-18,10,-12,-12,4,39,11,-18,-40,10]),(0x1edee,![1,2,3,-1,-3,1,1,-1,3,-4,-1,1,-3])]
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
theorem conclusion : AffineWireTree.Solves t15647 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15647

namespace W113Vega13.C00.N15649
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15649
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15649.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x22828,0x1001010200110,[.raw 2 0x1f77fd7 21 0x134020532052e052d1e2414230221081c0a001911]⟩,⟨2,58790,0x1001010200111,[.raw 2 0x1f77fd5 19 0x133020a360532052e0220021f021d04160a0f]⟩,⟨2,0x18d5e,0x110101211001,[.raw 2 0x35ddd7d 21 0x532052e052d1e2414230221081c0a001911013402]⟩,⟨2,0x28da7,0x1001020111000,[.raw 2 0x1f7f57f 21 0x132023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x201de,0x110101002111,[.raw 2 0x35ddfd5 6 0x13002013202]⟩,⟨2,756,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩,⟨2,0x1c5c6,0x100101211000,[.raw 2 0x37ddd7f 8 0x131020133020a04]⟩,⟨2,95691,0x1001120111000,[.raw 2 0x1f5f57f 19 0xa320a24011d011b0118011401120a0f012d02]⟩,⟨2,8990,0x1001120111001,[.raw 2 0x1f5f57d 21 0xf321424021d021b02180216021214000f11012f02]⟩,⟨2,16021,0x100120111100,[.raw 2 0x37df55f 10 0x1350224020b06012b02]⟩,⟨2,56738,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,7050,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13702013102]⟩,⟨2,70429,0x1211010001111,[.raw 2 0x1d77f55 10 0x1370132013006013602]⟩,⟨2,27406,0x100102111100,[.raw 2 0x37df55f 10 0x1320130012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15649.length) := [(22492,0,0),(44181,0,1),(44616,0,2),(44671,0,3),(42951,0,4),(43760,0,5),(44452,0,6),(44036,0,7),(43773,0,8),(42550,0,9),(43937,0,10),(43677,0,11),(44542,0,12),(0x7f576,0,18),(25606,0,22),(0x6e0172,0,34),(0xb1a08,0,35),(0x2884ed,0,43),(0x9fb37,0,50),(22408,1,1),(44316,1,2),(44133,1,3),(44676,1,4),(43581,1,5),(43909,1,6),(43017,1,7),(43618,1,8),(43776,1,9),(42764,1,10),(44116,1,11),(44373,1,12),(0x56610,1,24),(22013,2,2),(44244,2,3),(44210,2,4),(44288,2,5),(43767,2,6),(43194,2,7),(43635,2,8),(43335,2,9),(44052,2,10),(43851,2,11),(43853,2,12),(0x1e541f,2,36),(22007,3,3),(43949,3,4),(43815,3,5),(44330,3,6),(43413,3,7),(44006,3,8),(43417,3,9),(43211,3,10),(44338,3,11),(43706,3,12),(0x53210f,3,55),(22244,4,4),(42992,4,5),(43742,4,6),(43931,4,7),(43673,4,8),(44631,4,9),(42666,4,10),(43884,4,11),(45049,4,12),(21598,5,5),(44581,5,6),(44815,5,7),(44341,5,8),(43860,5,9),(43287,5,10),(44069,5,11),(44239,5,12),(21804,6,6),(43731,6,7),(43604,6,8),(43237,6,9),(45137,6,10),(43451,6,11),(43889,6,12),(21950,7,7),(44209,7,8),(44119,7,9),(45079,7,10),(44071,7,11),(42488,7,12),(21903,8,8),(43866,8,9),(44994,8,10),(43548,8,11),(43835,8,12),(22650,9,9),(44070,9,10),(43789,9,11),(43826,9,12),(0x2788f,9,29),(0x3c1121,9,36),(0x2278e8,9,54),(21634,10,10),(44670,10,11),(43143,10,12),(21662,11,11),(44555,11,12),(21560,12,12),(0x3ad53,14,36),(0x1ed7e,14,43),(0x2cd33,14,55),(0x3e7e7,15,46),(0x5a84a,17,36),(0x46f1e,17,50),(0x2cf11,18,29),(11323,18,33),(0x5648d,18,45),(0x7bf37,18,46),(9519,18,50),(0x1a7df,18,54),(66624,19,46),(53144,22,29),(0x9d784,22,36),(36063,22,54),(0x1ad81,23,46),(96147,24,29),(57281,24,33),(0x88bab,24,34),(0x67596,24,36),(0x1a7dc,24,46),(0xb779c,24,50),(0x70c1d,24,52),(0x26e5d,26,55),(0x23a1a,27,46),(34084,28,46),(50928,29,29),(0x51a0e,29,43),(85175,29,50),(0x7b9a1,29,52),(0x1ffd4,29,55),(0x1cb4c,31,46),(26698,31,55),(0x23d1c,32,34),(25326,32,36),(0x20ce6,32,48),(0x5fc89,33,46),(0x6cd47,33,52),(3213,33,55),(0x1a780c,34,46),(0x858fb,34,48),(0x266aea,34,53),(15645,36,42),(0x2cd470,36,48),(0xa4ff9,36,52),(2824,42,47),(26632,43,43),(0x5745a,43,55),(0x3fcee,44,46),(0xf3805,46,53),(0x49ce9,46,54),(0x1029e0,47,48),(0x63413,48,53),(0x9dbee,48,54),(58866,50,55),(0x1a8a19,52,52),(0x8f7d6,52,55),(0x57ce1,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(19991,![1,4,1,1,3,-1,-1,-4,-2,0,-4,0,3]),(688,![5,40,14,13,33,-11,-8,-35,-18,-4,-37,1,27]),(269,![7,5,-15,8,20,31,-26,-22,-16,-5,40,-14,-10]),(21619,![1,-1,0,3,1,-2,2,1,-4,2,0,0,-2]),(224,![38,2,15,16,-22,5,16,-5,0,-40,4,0,1]),(1900,![17,-8,-6,-17,17,9,11,-23,12,3,-18,26,-40])]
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
theorem conclusion : AffineWireTree.Solves t15649 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15649

namespace W113Vega13.C00.N15651
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15651
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15651.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x558e523f5b3ff8ef3279f8,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1340205371936052e052d01280a220a21021c0a160a002315]⟩,⟨2,0x593eda608d94cf7de23f5e,0x1001020111000,[.raw 2 0x1f7f57f 21 0x132023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0xcc571f7bcb99d48f3f334,0x1001020111001,[.raw 2 0x1f7f57d 30 0x13202000408812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0xc6d5817bd2fe1fe5cfbb6,0x110101211000,[.raw 2 0x35ddd7f 30 0x5a371932282f282e032864231e220a211e201e1d101c1e1001e619013302]⟩,⟨2,0x154ea4d5598df06a079012,0x110101211001,[.raw 2 0x35ddd7d 25 0x5371936052e052d01280a220a21021c0a160a002315013402]⟩,⟨2,0x3495a537634d6cb3af5d4,0x100120111100,[.raw 2 0x37df55f 10 0x1350224020b06012b02]⟩,⟨2,0x47628ff4cc84f355dc1a8,0x100102111000,[.raw 2 0x37df57f 10 0x131020138012d012b06]⟩,⟨2,0x362eaca67d2a4ad3f1d600,0x110101002111,[.raw 2 0x35ddfd5 6 0x13002013202]⟩,⟨2,0x14b62fdd3d666efc9d5466,0x1001010211000,[.raw 2 0x1f77d7f 21 0x132020a361430052c0a241e22021d0615020e1911]⟩,⟨2,0x689e23fdaeb3892625b8c,0x120111100,[.raw 2 0x3fdf55f 10 0x135022404012b020b04]⟩,⟨2,0xb14cebf39e6fdf3bb49d4,0x1000120111001,[.raw 2 0x1fdf57d 12 0x1320224020006012f020904]⟩,⟨2,0x258705119ec93976cfa706,0x1011010200110,[.raw 2 0x1d77fd7 10 0x134020a040131020004]⟩,⟨2,0xe1d059de4250408ad204,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13802012d02]⟩,⟨2,0x1169dff9df81d204c2b88c,0x1102111000,[.raw 2 0x3f5f57f 12 0x1370209040133012e012d06]⟩,⟨2,0x4abac457e92e35c485890e,0x1001102111000,[.raw 2 0x1f5f57f 28 0x413850371432142e3c2b0127081d0819061410120e1101a017012d02]⟩,⟨2,0x29d15c3a0b21cd790bf500,0x100101211000,[.raw 2 0x37ddd7f 8 0x131020133020a04]⟩,⟨2,0xea8628bed690530853a00,0x1111012000111,[.raw 2 0x1577fd5 22 0x12a01290128012701261421141a460e01af11013702]⟩,⟨2,0xdca83611bfdc558f5622,0x110101200111,[.raw 2 0x35ddfd5 21 0xa361430052c0a241e22021d0615020e1911013202]⟩,⟨2,0x181841d4a11bf1ca8ff6ec,0x110121000111,[.raw 2 0x35ddfd5 21 0x3c2d012a012946240a210a1f0e1b0a187811013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15651.length) := [(0x3c77d14f4c57e0cb368c4,11,14),(0x19bf2c20e0aba3ef96073c,13,22),(0xccacf18cb4643e0ccd0dc,13,29),(0x3c30cd199255eabb8337ea,13,50),(0x38660404af34763332f724,13,56),(0x20a9f95df57fd8d81d0810,14,16),(0xaeb26ed213318f7006ce10,14,29),(0x89ce6b68e0fcf5f8c252dc,14,31),(0xdef0d75b4f24dcfbc7048,14,48),(0x28a0511948052cbc229caa,14,51),(0x1c1b70f03f97535b4f4a1c4,14,52),(0x4a8ed109e227c8516d59a2,15,46),(0x2eb32fcb53bf587db968cc,15,48),(0x73f8df83fb96fe3b80236a,16,56),(0x96c7f4e9fab9afdb5fb98c,17,34),(0xcea6f881d4c8579c3b30c2,17,46),(0xf34eb123eb6d27aaaa2a2,18,43),(0x3e4ff40528c153e9112494,18,47),(0x193e70adb1f186f3fdc512,18,50),(0x134c6d477646743249e62a6,18,54),(0x14c077c16af43c775fe53a,19,50),(0xc2d2ed9d4ec78fec7402a8,20,34),(0xe98bbd2ff2d45320e52c,22,29),(0xd07e56716dc4bf435327d4,22,34),(0xc72e9c0b130296991f60ac,22,36),(0x46e19285fd4f2de27ca0fe,22,46),(0x4ab76764c5a9539d9572ec,22,52),(0x1fec882b676ea71c94ee0,22,54),(0x325eb03ef406d21822d138,23,34),(0x170799d61d341061812fa6c,24,34),(0x1da6af150cc39e6b5f2848,24,55),(0xaac3ad951759b87682dc04,25,56),(0x2e586ccd71502f8d99e988,26,29),(0x12a1adc1d3d599cfc4bfa18,26,46),(0x14212a02c6e2946e9f14ca,26,50),(0x118527c4932b15a343fc8b8,26,52),(0x9bb6859924bbab95a3d58a,26,56),(0x476b911fefd789daba6424,27,36),(0x501ea7ae04b68adc98ede2,27,47),(0xc6485b77353aa219dd662c,27,54),(0x8a41e3e5e4de10f77c80ec,27,55),(0x14936616ff385f6b5c74fc,28,29),(0x2fe4c727c07da751125004,28,34),(0x541b49e8d16762c8e37a14,28,36),(0x52f9aec535336f8739036c,28,46),(0x1d0cee3e8beea2a8a9ab4,29,30),(0xa23cad4ef379013a582e50,29,35),(0x633d4e351ea1ce753e720,29,42),(0x304afcf7ef7fb5321b2abc,29,45),(0x182bc70d739b1d18e7dc98,29,47),(0x97ef88b7460e640a82f05c,31,36),(0xdb97c7fbe18f225a85334,31,47),(0x5edde75249b4398c547498,32,36),(0x29f45da4ef269a7e7fb058,32,46),(0xab036043cebed79c5ce5dc,33,34),(0x267d532bd8cf80a37bafc,34,38),(0xf7e1ed56eddc99a2a8890,34,39),(0x459f8dba58d76d9cebcbbe4,34,53),(0x7f45f471192f675660e362,34,55),(0x25fac04aa6bf80fab5c11c,36,39),(0x2e02ea25d3730d8e7747f3c,36,48),(0x6d974f3895a4b0342432d0,36,53),(0xae194b3f312541fab2a68,38,46),(0x7b528dd49a6f38e7c7d9c,40,43),(0x6d3aa44398088306fc990,41,50),(0x15a9f2e53e9c4696e0f72,42,43),(0x2be1f1d9d7bd1a57efe27,43,54),(0x1e9a1c9b99110c280703ba,50,56),(0xdd4de5145825ea9ca7a3a3,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x451d272bbf8f7a9574afa4,![0,4,0,1,2,-1,-1,-2,-1,-1,-2,0,1]),(0x47a8c66ac377acbce07c,![3,13,-40,-31,4,8,8,-37,4,35,24,-28,5]),(0x2636a070ee08909a72ff8,![40,-13,-8,9,9,1,1,-3,-7,3,2,11,7])]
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
theorem conclusion : AffineWireTree.Solves t15651 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15651

namespace W113Vega13.C00.N15653
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15653
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15653.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xe73a14f254aec,0x110101010021,[.raw 2 0x35dddfd 29 0x5390a3805370533052e0a240a220221061d021a141501340132013006]⟩,⟨2,0x7fb8ab8b514e6,0x110101011021,[.raw 2 0x35ddd7d 29 0xa3805370a320530052e0a240621061d021a0216021202101919013402]⟩,⟨2,0xd41ad2387de,0x110101211001,[.raw 2 0x35ddd7d 29 0x5390a380a3728360228142214210220021c121602120a004119013402]⟩,⟨2,0x2c58c62d6b884,0x1001010101120,[.raw 2 0x1f7775f 29 0x134013201300605390a3805370533052e0a240a220221061d021a1415]⟩,⟨2,0x5e98eb42ee364,0x1001120111000,[.raw 2 0x1f5f57f 19 0x5380a320a24021d0418021402120f0f012d02]⟩,⟨2,0xe717976d99062,0x1001102111000,[.raw 2 0x1f5f57f 23 0xa370534052e052b021d02180216021202110f13012d02]⟩,⟨2,0x11187594693b6e,0x1001010121100,[.raw 2 0x1f7775f 34 0x1390135013302320130020b05390a3805370533052e0a240a220221061d021a1415]⟩,⟨2,0x5679525e6e61c,0x110101020111,[.raw 2 0x35ddfd5 29 0xf3905350f330a2d052c14240a220e210a1d02190215020f3219013202]⟩,⟨2,0xb2f294d00456,0x110101002111,[.raw 2 0x35ddfd5 6 0x13002013202]⟩,⟨2,0x75a2a30885860,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013602]⟩,⟨2,0x8eb534b5c4156,0x1011010200110,[.raw 2 0x1d77fd7 10 0x134020a040131020004]⟩,⟨2,0x5fe9b8a9c386c,0x1011010200111,[.raw 2 0x1d77fd5 21 0x539053805330a22021d0218041602150f11013102]⟩,⟨2,0x7f49010645766,0x1000120111100,[.raw 2 0x1fdf55f 19 0x13901350133023201300424020d0138020904]⟩,⟨2,0x2c28164694c44,0x110101020110,[.raw 2 0x35ddfd7 21 0x53905370a34052f0421041d020f0f0f0132020004]⟩,⟨2,0x80b18c275c24a,0x111021000011,[.raw 2 0x357dff5 19 0x138020904013901350133023201300424020d]⟩,⟨2,0x5d5c305959d2e,0x1011012000111,[.raw 2 0x1d77fd5 15 0x139013501330130022b020b013102]⟩,⟨2,0xf66ade15af9e,0x100101211000,[.raw 2 0x37ddd7f 21 0x131020539053805330a22021d0218041602150f11]⟩,⟨2,0x67fba2eb14a,0x100101211001,[.raw 2 0x37ddd7d 10 0x1310200040134020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15653.length) := [(0x6107bc5659d708,0,26),(0x406ab77fdb81c,9,42),(0xc6e345616f4de2,9,56),(0x6e465bfce55350,12,26),(0x17c8600825c3b0,12,29),(0x4a54a53bffb638,12,33),(0x41d0af4c33b4,13,46),(0xb913291d98c14,14,14),(0x1547c8fb5e141c,14,51),(0x26f101c3578154,14,52),(0x4be36755f22d8a,14,56),(0x84f89a298fedc,15,24),(0x19b6e1992f27b8,15,48),(0x7e63563a5be54,16,22),(0x5bf14d447ec0,16,57),(0xdb9118c073078,17,51),(0x39a3f307cd2814,17,52),(0xc134db73aab7c,18,18),(0x5379f9c4ceb8,18,40),(0xe7ecbe8e4ed0,18,43),(0x5372b72cc2d5d6,18,50),(0x23b4ba815381da,18,54),(0x5c04a308f9ee6,18,55),(0xd7dec9bc30132,18,57),(0x1967242e94212c,19,46),(0x14c6d8167e7d26,20,55),(0xd7dec9bc30132,20,57),(0x1242d8b14e87a0,22,22),(0x804caa7b6d0338,22,36),(0x5a0e451bdcc62,22,43),(0x31d85ced3fe3e2,22,52),(0x2204d25e02afe2,22,56),(0x5bf14d447ec0,23,46),(0x17a89c1ec12c98,24,24),(0x2ab09c8742756c,24,36),(0x7fbebdc05a412,24,53),(0x6084fcc667c1b0,24,56),(0x202f19ab19170c,24,57),(0x33835bb289050,25,29),(0x7b7956d970b00,26,34),(0x167f0f5ade126a,26,50),(0x538a9cb19c366,26,51),(0x24518e6ef67eb8,27,34),(0xe17fca71130f4,27,54),(0x29dc68f059ff88,27,55),(0x1be480f769fd0c,27,56),(0xae37af0906150,28,56),(0x144395a92fb760,29,29),(0x3c5d5f40603fb8,29,36),(0x3326847190fde,29,43),(0x3df8dfcbfa672,29,50),(0x4801e3c06e79fc,29,51),(0x544eb786f92a0,29,55),(0x2216d59381a4ec,31,34),(0x15be1d5f9d32d0,31,46),(0x3045759f6c766,31,57),(0x3594d619abd3a8,32,36),(0x17e1bcbef1a10c,33,34),(0x23247526297b28,33,46),(0x14d0a8b13fadba,33,48),(0x32dd68700ad32,34,38),(0x6aa5723b56fe,34,39),(0x1d887b2ea44b8,34,41),(0x707b4cc6565c12,36,53),(0x43c125b67a76a6,36,57),(0x13423cad262d9,40,43),(0x14e8cf3f17460,41,46),(0xc182b343cbcb5,45,48),(0x130aeaeb9c5132,47,48),(0x20e319a694fbbf,48,56),(0x34d00eddd497ed,48,57),(0x3319e6ecee0cc6,52,52)]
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
theorem conclusion : AffineWireTree.Solves t15653 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15653

namespace W113Vega13.C00.N15654
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15654
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15654.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,63020,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13402053805373236052e02280a2214210220021c141614004117]⟩,⟨2,8141,0x1001010100120,[.raw 2 0x1f777df 24 0x134025a3905385f2e03290a240a224621041d021901b913]⟩,⟨2,92433,0x1001020111000,[.raw 2 0x1f7f57f 21 0x132023c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x2e0ff,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,75370,0x110101011020,[.raw 2 0x35ddd7f 23 0x539053705340532052f0a2e0421041d02100f13013302]⟩,⟨2,0x35277,0x110101011021,[.raw 2 0x35ddd7d 24 0x5a3905385f2e03290a240a224621041d021901b913013402]⟩,⟨2,2503,0x100102111100,[.raw 2 0x37df55f 10 0x1320130012c06012b02]⟩,⟨2,1234,0x1011010200111,[.raw 2 0x1d77fd5 8 0x133020a04013102]⟩,⟨2,98107,0x1000120111100,[.raw 2 0x1fdf55f 14 0x1350133012e0224080138020904]⟩,⟨2,71016,0x111021000011,[.raw 2 0x357dff5 14 0x13802090401350133012e022408]⟩,⟨2,95847,0x1001120111000,[.raw 2 0x1f5f57f 22 0x7d3932327d2e012a042932240a1d6418029311012d02]⟩,⟨2,25392,0x100120111100,[.raw 2 0x37df55f 10 0x1350224020b06012b02]⟩,⟨2,60547,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15654.length) := [(26995,0,0),(54004,0,1),(53950,0,2),(53929,0,3),(53893,0,4),(53935,0,5),(53943,0,6),(53987,0,7),(53930,0,8),(53960,0,9),(53992,0,10),(53944,0,11),(53973,0,12),(0xa990c,0,13),(10768,0,15),(0x12314e,0,26),(0x118047,0,34),(0x9632c,0,36),(0x1eb6e0,0,46),(0x168009,0,50),(26055,1,1),(53119,1,2),(52860,1,3),(53289,1,4),(54538,1,5),(55027,1,6),(54636,1,7),(54990,1,8),(54436,1,9),(54656,1,10),(52912,1,11),(52966,1,12),(26388,2,2),(52863,2,3),(54893,2,4),(53808,2,5),(54639,2,6),(53979,2,7),(54745,2,8),(54933,2,9),(52945,2,10),(53308,2,11),(53266,2,12),(47063,2,33),(0xfb5c8,2,36),(0x347d0,2,52),(26451,3,3),(54516,3,4),(53988,3,5),(54686,3,6),(54115,3,7),(54808,3,8),(54869,3,9),(53296,3,10),(53175,3,11),(53190,3,12),(0x63e27,3,29),(25916,4,4),(54762,4,5),(53983,4,6),(54625,4,7),(53776,4,8),(52859,4,9),(56237,4,10),(53815,4,11),(54029,4,12),(26783,5,5),(53715,5,6),(53575,5,7),(53752,5,8),(54194,5,9),(53054,5,10),(54216,5,11),(54147,5,12),(26653,6,6),(53636,6,7),(53253,6,8),(53472,6,9),(53891,6,10),(54598,6,11),(54583,6,12),(26812,7,7),(53716,7,8),(54085,7,9),(53258,7,10),(54271,7,11),(54211,7,12),(26604,8,8),(53320,8,9),(54155,8,10),(54595,8,11),(54592,8,12),(26506,9,9),(55115,9,10),(54385,9,11),(54483,9,12),(0x10a2e2,9,54),(0x24539,9,56),(25733,10,10),(54024,10,11),(53800,10,12),(0xc8c81,10,48),(0x28f66,10,57),(26667,11,11),(53331,11,12),(0x14ddfb,11,46),(26673,12,12),(0x1798de,12,29),(0x31fe2d,12,50),(0x25918,14,14),(0x49bdb,14,34),(0x489d9,14,43),(0x41d1b,14,52),(0x22804,14,57),(0x227c1,15,46),(89831,18,29),(0xa2589,18,34),(0x19fca,18,46),(29905,18,50),(0x1a34c,18,53),(70514,18,54),(0x2dd98,18,56),(0x134b2c,22,36),(8918,22,52),(0x53a62,22,56),(7954,24,24),(6446,24,26),(0x52b9f,24,33),(0x77c7b,24,34),(0xb86e4,24,36),(0x1279c1,24,46),(0x2bdd2,24,50),(0x51a93,24,52),(54599,24,55),(0x379a3,26,46),(0x47500,28,36),(93352,29,33),(0x4f5f3,29,34),(0x5d230,29,36),(9112,29,46),(98777,29,48),(0xa006d,29,49),(0x19b4c,29,55),(0x7a714,29,57),(0xa9372,31,34),(0x73bbd,32,36),(6859,32,48),(0xf4c74,33,46),(0x2e69e,34,48),(0x19106a,34,53),(0xf02eb,34,55),(0x1643f8,34,57),(0x63d45,36,46),(0x17baa2,36,48),(0x43843,36,53),(17128,42,56),(0x64ffb,46,50),(0xb0a7d,46,54),(0x5397f,46,56),(0x1b86e2,46,57),(0x267bb,47,48),(0xe5108,48,56),(0xf2f07,51,51),(0x75189,51,52),(0x57b56,52,52),(0x18a06e,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(626,![0,40,6,14,33,-19,-20,-19,-17,2,-35,20,17]),(55738,![0,1,-1,3,1,-4,-4,4,3,0,2,-2,-3]),(1644,![0,20,36,32,-36,7,-18,3,-23,-33,40,17,20])]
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
theorem conclusion : AffineWireTree.Solves t15654 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15654

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve15654 : AffineWireTree.Solves t15654 goal := N15654.conclusion
theorem solve15653 : AffineWireTree.Solves t15653 goal := N15653.conclusion
theorem solve15652 : AffineWireTree.Solves t15652 goal := AffineWireTree.combine t15652 l15652 goal solve15653 solve15654
theorem solve15651 : AffineWireTree.Solves t15651 goal := N15651.conclusion
theorem solve15650 : AffineWireTree.Solves t15650 goal := AffineWireTree.combine t15650 l15650 goal solve15651 solve15652
theorem solve15649 : AffineWireTree.Solves t15649 goal := N15649.conclusion
theorem solve15648 : AffineWireTree.Solves t15648 goal := AffineWireTree.combine t15648 l15648 goal solve15649 solve15650
theorem solve15647 : AffineWireTree.Solves t15647 goal := N15647.conclusion
theorem solve15646 : AffineWireTree.Solves t15646 goal := AffineWireTree.combine t15646 l15646 goal solve15647 solve15648
theorem solve15645 : AffineWireTree.Solves t15645 goal := N15645.conclusion
theorem solve15644 : AffineWireTree.Solves t15644 goal := AffineWireTree.combine t15644 l15644 goal solve15645 solve15646
theorem solve15643 : AffineWireTree.Solves t15643 goal := N15643.conclusion
theorem solve15642 : AffineWireTree.Solves t15642 goal := N15642.conclusion
theorem solve15641 : AffineWireTree.Solves t15641 goal := N15641.conclusion
theorem solve15640 : AffineWireTree.Solves t15640 goal := AffineWireTree.combine t15640 l15640 goal solve15641 solve15642
theorem solve15639 : AffineWireTree.Solves t15639 goal := N15639.conclusion
theorem solve15638 : AffineWireTree.Solves t15638 goal := AffineWireTree.combine t15638 l15638 goal solve15639 solve15640
theorem solve15637 : AffineWireTree.Solves t15637 goal := AffineWireTree.combine t15637 l15637 goal solve15638 solve15643
theorem solve15636 : AffineWireTree.Solves t15636 goal := N15636.conclusion
theorem solve15635 : AffineWireTree.Solves t15635 goal := N15635.conclusion
theorem solve15634 : AffineWireTree.Solves t15634 goal := AffineWireTree.combine t15634 l15634 goal solve15635 solve15636
theorem solve15633 : AffineWireTree.Solves t15633 goal := N15633.conclusion
theorem solve15632 : AffineWireTree.Solves t15632 goal := AffineWireTree.combine t15632 l15632 goal solve15633 solve15634
theorem solve15631 : AffineWireTree.Solves t15631 goal := N15631.conclusion
theorem solve15630 : AffineWireTree.Solves t15630 goal := AffineWireTree.combine t15630 l15630 goal solve15631 solve15632
theorem solve15629 : AffineWireTree.Solves t15629 goal := N15629.conclusion
theorem solve15628 : AffineWireTree.Solves t15628 goal := N15628.conclusion
theorem solve15627 : AffineWireTree.Solves t15627 goal := AffineWireTree.combine t15627 l15627 goal solve15628 solve15629
theorem solve15626 : AffineWireTree.Solves t15626 goal := N15626.conclusion
theorem solve15625 : AffineWireTree.Solves t15625 goal := AffineWireTree.combine t15625 l15625 goal solve15626 solve15627
theorem solve15624 : AffineWireTree.Solves t15624 goal := AffineWireTree.combine t15624 l15624 goal solve15625 solve15630
theorem solve15623 : AffineWireTree.Solves t15623 goal := AffineWireTree.combine t15623 l15623 goal solve15624 solve15637
theorem solve15622 : AffineWireTree.Solves t15622 goal := AffineWireTree.combine t15622 l15622 goal solve15623 solve15644
theorem solve15621 : AffineWireTree.Solves t15621 goal := N15621.conclusion
theorem solve15620 : AffineWireTree.Solves t15620 goal := N15620.conclusion
theorem solve15619 : AffineWireTree.Solves t15619 goal := AffineWireTree.combine t15619 l15619 goal solve15620 solve15621
theorem solve15618 : AffineWireTree.Solves t15618 goal := N15618.conclusion
theorem solve15617 : AffineWireTree.Solves t15617 goal := N15617.conclusion
theorem solve15616 : AffineWireTree.Solves t15616 goal := AffineWireTree.combine t15616 l15616 goal solve15617 solve15618
theorem solve15615 : AffineWireTree.Solves t15615 goal := N15615.conclusion
theorem solve15614 : AffineWireTree.Solves t15614 goal := AffineWireTree.combine t15614 l15614 goal solve15615 solve15616
theorem solve15613 : AffineWireTree.Solves t15613 goal := N15613.conclusion
theorem solve15612 : AffineWireTree.Solves t15612 goal := AffineWireTree.combine t15612 l15612 goal solve15613 solve15614
theorem solve15611 : AffineWireTree.Solves t15611 goal := AffineWireTree.combine t15611 l15611 goal solve15612 solve15619
theorem solve15610 : AffineWireTree.Solves t15610 goal := N15610.conclusion
theorem solve15609 : AffineWireTree.Solves t15609 goal := AffineWireTree.combine t15609 l15609 goal solve15610 solve15611
theorem solve15608 : AffineWireTree.Solves t15608 goal := N15608.conclusion
theorem solve15607 : AffineWireTree.Solves t15607 goal := N15607.conclusion
theorem solve15606 : AffineWireTree.Solves t15606 goal := AffineWireTree.combine t15606 l15606 goal solve15607 solve15608
theorem solve15605 : AffineWireTree.Solves t15605 goal := N15605.conclusion
theorem solve15604 : AffineWireTree.Solves t15604 goal := N15604.conclusion
theorem solve15603 : AffineWireTree.Solves t15603 goal := AffineWireTree.combine t15603 l15603 goal solve15604 solve15605
theorem solve15602 : AffineWireTree.Solves t15602 goal := AffineWireTree.combine t15602 l15602 goal solve15603 solve15606
theorem solve15601 : AffineWireTree.Solves t15601 goal := AffineWireTree.combine t15601 l15601 goal solve15602 solve15609
theorem solve15600 : AffineWireTree.Solves t15600 goal := AffineWireTree.combine t15600 l15600 goal solve15601 solve15622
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
    have v14847 : Valid t14847 x := by
      refine push_valid 38 t12105 ⟨negLinear l12105, true⟩ x v12105 ?_
      change 0 < evalLinear (negLinear l12105) x
      rw [evalLinear_neg, e12105]
      exact neg_pos.mpr (hneg 4921 (by decide))
    have e14847 : evalLinear l14847 x = signedMass w 3407 := eval_mask w 3407 l14847 (by decide +kernel)
    have v14848 : Valid t14848 x := by
      refine push_valid 38 t14847 ⟨l14847, false⟩ x v14847 ?_
      change 0 ≤ evalLinear l14847 x
      rw [e14847]
      exact hpos 3407 (by decide)
    have e14848 : evalLinear l14848 x = signedMass w 5767 := eval_mask w 5767 l14848 (by decide +kernel)
    have v15196 : Valid t15196 x := by
      refine push_valid 38 t14848 ⟨negLinear l14848, true⟩ x v14848 ?_
      change 0 < evalLinear (negLinear l14848) x
      rw [evalLinear_neg, e14848]
      exact neg_pos.mpr (hneg 5767 (by decide))
    have e15196 : evalLinear l15196 x = signedMass w 3399 := eval_mask w 3399 l15196 (by decide +kernel)
    have v15600 : Valid t15600 x := by
      refine push_valid 38 t15196 ⟨negLinear l15196, true⟩ x v15196 ?_
      change 0 < evalLinear (negLinear l15196) x
      rw [evalLinear_neg, e15196]
      exact neg_pos.mpr (hneg 3399 (by decide))
    exact solve15600 x (fun j => hw.nonneg _) (weights_mass w hw) v15600
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H4 := W113Vega13.PhysicalCase.solution
