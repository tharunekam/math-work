import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
def t1213 := AffineClosure.positive t1212 l1212
def l1213 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t1214 := AffineClosure.positive t1213 l1213
def l1214 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1215 := AffineClosure.positive t1214 l1214
def l1215 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1216 := AffineClosure.positive t1215 l1215
def l1216 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1217 := AffineClosure.positive t1216 l1216
def l1217 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t1327 := AffineClosure.negative t1217 l1217
def l1327 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1431 := AffineClosure.negative t1327 l1327
def l1431 : Linear 13 := ![-1,-1,-1,-1,1,1,1,1,1,-1,-1,-1,1]
def t1432 := AffineClosure.positive t1431 l1431
def l1432 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1433 := AffineClosure.positive t1432 l1432
def l1433 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1434 := AffineClosure.positive t1433 l1433
def l1434 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t1435 := AffineClosure.positive t1434 l1434
def t1436 := AffineClosure.negative t1434 l1434
def t1437 := AffineClosure.negative t1433 l1433
def l1437 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1438 := AffineClosure.positive t1437 l1437
def t1439 := AffineClosure.negative t1437 l1437
def t1440 := AffineClosure.negative t1432 l1432
def l1440 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t1441 := AffineClosure.positive t1440 l1440
def l1441 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1442 := AffineClosure.positive t1441 l1441
def t1443 := AffineClosure.negative t1441 l1441
def t1444 := AffineClosure.negative t1440 l1440
def l1444 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t1445 := AffineClosure.positive t1444 l1444
def t1446 := AffineClosure.negative t1444 l1444
def l1446 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1447 := AffineClosure.positive t1446 l1446
def t1448 := AffineClosure.negative t1446 l1446
def t1449 := AffineClosure.negative t1431 l1431
def l1449 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,1,1]
def t1450 := AffineClosure.positive t1449 l1449
def l1450 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t1451 := AffineClosure.positive t1450 l1450
def l1451 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1452 := AffineClosure.positive t1451 l1451
def t1453 := AffineClosure.negative t1451 l1451
def t1454 := AffineClosure.negative t1450 l1450
def l1454 : Linear 13 := ![1,1,-1,1,1,-1,-1,1,-1,1,-1,1,-1]
def t1455 := AffineClosure.positive t1454 l1454
def l1455 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1456 := AffineClosure.positive t1455 l1455
def l1456 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1457 := AffineClosure.positive t1456 l1456
def t1458 := AffineClosure.negative t1456 l1456
def t1459 := AffineClosure.negative t1455 l1455
def t1460 := AffineClosure.negative t1454 l1454
def l1460 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1461 := AffineClosure.positive t1460 l1460
def t1462 := AffineClosure.negative t1460 l1460
def l1462 : Linear 13 := ![-1,1,1,-1,1,-1,-1,1,-1,-1,1,1,-1]
def t1463 := AffineClosure.positive t1462 l1462
def l1463 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1464 := AffineClosure.positive t1463 l1463
def l1464 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1465 := AffineClosure.positive t1464 l1464
def t1466 := AffineClosure.negative t1464 l1464
def t1467 := AffineClosure.negative t1463 l1463
def t1468 := AffineClosure.negative t1462 l1462
def t1469 := AffineClosure.negative t1449 l1449
def l1469 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1470 := AffineClosure.positive t1469 l1469
def t1471 := AffineClosure.negative t1469 l1469
end W113Vega13.C08

namespace W113Vega13.C08.N1435
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1435
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1435.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,47656,0x1101102111000,[.raw 2 0x175f57f 8 0x12c020c04013202]⟩,⟨2,4382,0x111011000211,[.raw 2 0x3575ff5 26 0x7d377d2c052b0220021e021c361b041a680e020d028915013102]⟩,⟨2,49684,0x1000100121100,[.raw 2 0x1fdf75f 30 0x1310204f13704f12c1a2b0126141e0a1d0a1c02841b141a04920d0aad15]⟩,⟨2,0x2190f,0x1000100111200,[.raw 2 0x1fdf57f 26 0x131027d377d2c052b0220021e021c361b041a680e020d028915]⟩,⟨2,0x28761,0x111011020011,[.raw 2 0x3575ff5 30 0x4f13704f12c1a2b0126141e0a1d0a1c02841b141a04920d0aad15013102]⟩,⟨2,13335,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩,⟨2,0x1b64a,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,38275,0x1010012000111,[.raw 2 0x1df7fd5 8 0x132020c04012c02]⟩,⟨2,17787,0x1010010001112,[.raw 2 0x1df7f57 11 0x13602192c012b012a1907]⟩,⟨2,0x2398c,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13602012c02]⟩,⟨2,0x35243,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,49994,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a01261925141314120a117d0f013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1435.length) := [(1059,0,0),(2876,0,1),(3046,0,2),(3338,0,3),(3388,0,4),(2586,0,5),(3454,0,6),(2768,0,7),(3048,0,8),(2855,0,9),(3870,0,10),(2697,0,11),(2756,0,12),(1476,1,1),(2776,1,2),(3352,1,3),(3296,1,4),(3238,1,5),(2594,1,6),(3042,1,7),(2754,1,8),(2883,1,9),(2884,1,10),(3317,1,11),(3156,1,12),(0x352d7f,1,54),(1502,2,2),(2954,2,3),(2800,2,4),(2960,2,5),(2588,2,6),(3370,2,7),(3323,2,8),(3368,2,9),(3098,2,10),(2578,2,11),(2724,2,12),(1167,3,3),(2750,3,4),(3086,3,5),(2786,3,6),(3150,3,7),(3021,3,8),(3068,3,9),(2764,3,10),(2950,3,11),(3084,3,12),(1515,4,4),(3198,4,5),(3124,4,6),(2752,4,7),(2656,4,8),(2633,4,9),(2426,4,10),(3537,4,11),(3336,4,12),(1397,5,5),(2958,5,6),(2918,5,7),(3213,5,8),(2688,5,9),(3338,5,10),(3160,5,11),(2932,5,12),(976,6,6),(3644,6,7),(3502,6,8),(3481,6,9),(3082,6,10),(2455,6,11),(2306,6,12),(0x519c2,6,53),(1327,7,7),(2814,7,8),(2779,7,9),(3012,7,10),(3106,7,11),(3294,7,12),(1195,8,8),(3436,8,9),(2842,8,10),(2499,8,11),(3150,8,12),(1414,9,9),(3117,9,10),(2942,9,11),(2935,9,12),(0x2171c6,9,53),(1026,10,10),(3265,10,11),(3288,10,12),(1559,11,11),(3020,11,12),(0x18f8d,11,29),(0x1849a8,11,49),(0xcc239,11,52),(0x93ca6,11,54),(1368,12,12),(6676,12,43),(0xc2dd1,12,44),(0x15ff09,12,46),(0xa78cf,12,52),(0xd5363,12,53),(0x2c501,13,36),(1134,13,40),(96843,13,54),(70158,14,51),(0x5fc5b,14,53),(0x18d60,16,50),(23342,16,51),(0x1f04a,16,55),(20004,18,24),(0x38ff0,18,52),(7022,20,43),(13821,24,40),(0x9cb11,24,55),(6786,25,25),(0x386c6,25,47),(0x1c03a,25,53),(0x2aa6b,25,54),(0x334b2,27,55),(0x4977c,29,36),(11459,29,43),(0xb43b3,29,46),(0xab37c,29,47),(0x574d3,29,48),(0x118b36,29,51),(0xb0d36,29,52),(0x9a878,29,55),(9691,31,55),(0x25545,34,51),(0x15a6ad,34,52),(0x17264f,35,54),(0xbbd2e,36,46),(0x3a434f,36,55),(0x3ce78,37,46),(0xbefa7,37,50),(0x2436d2,37,51),(30340,38,53),(17875,38,55),(2715,40,43),(9377,40,46),(27479,40,50),(17465,40,53),(6733,42,51),(14251,43,47),(51541,43,51),(28505,43,52),(30114,43,53),(2297,43,54),(0xeb442,44,44),(62577,44,49),(0x723e1,44,52),(0xc7a0a,45,51),(0x47bfb,46,49),(0xdadbf,46,54),(0x543e3,47,51),(0x17dd35,47,53),(0x888db,48,54),(0x141cef,51,54),(0x6c926,51,55),(0xf6be0,52,53),(0x8ada8,54,54),(0x136a0b,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(4613,![1,-3,2,0,-3,-1,2,0,3,2,0,-4,-2]),(715,![10,-29,24,-2,-28,-13,22,2,25,25,2,-40,-17]),(597,![20,-4,-18,-11,5,5,-40,23,13,13,-6,-6,-16]),(822,![36,3,5,-15,-24,14,11,-4,-12,2,-40,12,18]),(2029,![7,15,3,-11,-6,-21,3,-3,40,-26,-1,19,-6]),(3082,![8,-29,1,40,6,2,-5,-4,9,-9,-14,15,-3])]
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
theorem conclusion : AffineWireTree.Solves t1435 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1435

namespace W113Vega13.C08.N1436
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1436
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1436.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1abcb,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x20da6,0x111011020011,[.raw 2 0x3575ff5 21 0x5330a32052e052c0a22021d0218060d0f11013102]⟩,⟨2,84899,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13602012c02]⟩,⟨2,18572,0x1010010001112,[.raw 2 0x1df7f57 11 0x13602192c012b012a1907]⟩,⟨2,65113,0x1010012000111,[.raw 2 0x1df7fd5 8 0x132020c04012c02]⟩,⟨2,0x24f68,0x1000100111200,[.raw 2 0x1fdf57f 21 0x1310205330532052e0a23021d021b0218040e0f11]⟩,⟨2,48165,0x1000100121100,[.raw 2 0x1fdf75f 21 0x1310205330a32052e052c0a22021d0218060d0f11]⟩,⟨2,80048,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020137022304]⟩,⟨2,0x22310,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,45511,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,78179,0x1101201010001,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,43984,0x2101101010001,[.raw 2 0x375ddfd 6 0x13702012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1436.length) := [(3226,0,0),(7902,0,1),(8718,0,2),(6829,0,3),(6263,0,4),(6926,0,5),(7553,0,6),(7868,0,7),(8395,0,8),(7350,0,9),(8335,0,10),(6868,0,11),(6842,0,12),(3112,1,1),(6730,1,2),(8805,1,3),(9445,1,4),(8128,1,5),(6641,1,6),(7562,1,7),(6653,1,8),(7410,1,9),(8105,1,10),(6252,1,11),(5486,1,12),(3037,2,2),(7963,2,3),(9275,2,4),(7123,2,5),(6761,2,6),(7062,2,7),(7322,2,8),(7578,2,9),(7197,2,10),(8126,2,11),(7814,2,12),(3011,3,3),(5818,3,4),(7340,3,5),(8006,3,6),(7873,3,7),(8143,3,8),(7693,3,9),(7536,3,10),(7835,3,11),(8515,3,12),(2666,4,4),(7652,4,5),(8154,4,6),(7963,4,7),(7531,4,8),(7423,4,9),(7728,4,10),(6535,4,11),(7151,4,12),(3812,5,5),(7277,5,6),(7593,5,7),(7757,5,8),(6805,5,9),(8205,5,10),(7762,5,11),(7323,5,12),(3406,6,6),(7641,6,7),(8030,6,8),(7971,6,9),(7788,6,10),(7721,6,11),(7551,6,12),(3465,7,7),(7006,7,8),(7156,7,9),(6901,7,10),(8278,7,11),(8210,7,12),(3346,8,8),(8236,8,9),(6032,8,10),(7983,8,11),(8652,8,12),(2956,9,9),(7931,9,10),(8532,9,11),(7698,9,12),(0xc2cad,9,52),(2852,10,10),(7979,10,11),(8821,10,12),(0x182f8a,10,51),(3155,11,11),(6680,11,12),(4542,11,43),(2907,12,12),(2988,13,43),(0x406bd,13,53),(0x6faed,13,54),(7121,16,43),(0x47463,16,51),(2422,18,50),(0x1d4f5,19,52),(35925,20,50),(83984,24,29),(0x5fb0b,24,35),(0x281d0,24,36),(0x28b54,24,44),(0x36fe5,24,45),(43097,24,49),(0x64e48,25,54),(0x1bdf8,25,55),(2783,29,43),(0x7eac4,29,46),(0xc1ae7,29,50),(0x72fe5,29,51),(91797,29,52),(0x1cb31,29,53),(0x3c336,29,54),(0x114c72,34,50),(0x603a6,34,51),(0xc6e49,34,52),(1146,35,43),(0x2551d,35,44),(0x38fa7,35,52),(43729,36,45),(0x26e990,36,46),(0xea6d6,36,50),(1766,36,51),(15225,37,43),(0xb5c09,37,50),(0x4a07a,37,51),(23023,38,53),(42745,39,45),(0x39e69,39,51),(2077,40,43),(301,40,46),(29552,40,51),(34217,40,53),(21057,41,51),(653,42,51),(22805,43,52),(14977,43,55),(0x7e18d,44,52),(0x135cd7,45,46),(0x1e01bd,45,50),(0x39916,45,51),(0x8d416,45,53),(0xd1555,45,54),(0x70c52,46,49),(0x1f4a7,46,52),(0x182ad3,46,54),(0x2d933,47,51),(0x13ca63,47,53),(0xde7ef,47,54),(0xdd3e5,50,51),(0x537bc,50,53),(0xdea7d,50,54),(0x19cf9,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(289,![16,-11,26,9,-24,0,40,-19,-20,-8,-35,13,23]),(132,![24,-40,12,11,-20,8,11,8,-8,12,-23,-5,7]),(185,![21,34,-5,-25,-6,-2,2,-10,-9,6,-38,27,40]),(831,![6,-12,-16,40,24,-3,-22,-16,-4,1,0,21,15]),(599,![25,-40,18,18,-22,-27,31,-13,15,-3,-30,27,31]),(829,![5,17,-9,-16,9,2,-4,-5,-10,-38,0,40,9]),(27267,![3,1,0,-4,0,-1,0,0,-1,2,-2,-1,1]),(940,![29,12,-4,-40,-2,-9,-5,1,-7,20,-17,-11,12]),(53007,![2,-2,-3,2,4,1,-2,-1,-2,2,-1,0,0]),(151,![19,-20,-26,24,40,9,-15,-11,-22,15,-14,5,1]),(1890,![27,-20,4,18,-1,5,9,-3,-21,17,-40,-6,17]),(3,![14,-3,-11,14,19,-22,6,-19,9,-40,-4,38,18]),(955,![2,-39,10,33,4,-3,4,6,11,-10,10,-8,-40])]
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
theorem conclusion : AffineWireTree.Solves t1436 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1436

namespace W113Vega13.C08.N1438
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1438
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1438.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x5791ea,0x110010001211,[.raw 2 0x35f7f75 12 0x1370201360131012f020608]⟩,⟨2,0x8be81a2,0x210010001111,[.raw 2 0x3df7f55 8 0x137020136020c04]⟩,⟨2,0x2b98107,0x110020001111,[.raw 2 0x35fff55 10 0x137020134012f012c06]⟩,⟨2,0x2831720,0x1210010001111,[.raw 2 0x1df7f55 8 0x137020c04013602]⟩,⟨2,0x511614c,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x7720ae2,0x111011020011,[.raw 2 0x3575ff5 25 0x1937323619331932012b192701260a1d0a1a1e0d6415013102]⟩,⟨2,0x47bf3e6,0x1000100121100,[.raw 2 0x1fdf75f 25 0x131021937323619331932012b192701260a1d0a1a1e0d6415]⟩,⟨2,0x916dc3a,0x1000100111200,[.raw 2 0x1fdf57f 23 0x1310205370a3605330532052f0220021b021a040e1413]⟩,⟨2,0xdb3b80a,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x57e29f4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1438.length) := [(0x2d066,0,0),(0x59f77,0,1),(0x5a14f,0,2),(0x59ed0,0,3),(0x59fe3,0,4),(0x59cf1,0,5),(0x59fcd,0,6),(0x59f6f,0,7),(0x59ea5,0,8),(0x59f73,0,9),(0x59d78,0,10),(0x59a6f,0,11),(0x59fb5,0,12),(0x2d123,1,1),(0x59a92,1,2),(0x59dcb,1,3),(0x5a446,1,4),(0x59f6c,1,5),(0x59a44,1,6),(0x5a0d0,1,7),(0x59df2,1,8),(0x59e10,1,9),(0x5a23d,1,10),(0x59e2e,1,11),(0x5a00a,1,12),(0x1833aee,1,29),(0x2d0f6,2,2),(0x59ffe,2,3),(0x59cb2,2,4),(0x59eae,2,5),(0x5a278,2,6),(0x59ed3,2,7),(0x5a1a5,2,8),(0x5a0d4,2,9),(0x59df9,2,10),(0x59d84,2,11),(0x59acb,2,12),(0x2d0ca,3,3),(0x59dec,3,4),(0x59fdc,3,5),(0x5a061,3,6),(0x59e45,3,7),(0x59f7f,3,8),(0x59ea8,3,9),(0x59f02,3,10),(0x5a25d,3,11),(0x59f49,3,12),(0x2a6f8b23,3,24),(0x3dbbcb0,3,29),(0x53459123,3,37),(0x74a5078,3,38),(0x4d35c3fd,3,52),(0x65521d6e,3,54),(0x2d173,4,4),(0x59fa4,4,5),(0x59aaa,4,6),(0x59f24,4,7),(0x59be9,4,8),(0x59cc3,4,9),(0x59e3d,4,10),(0x5a160,4,11),(0x5a38e,4,12),(0x2cff7,5,5),(0x59f32,5,6),(0x59f99,5,7),(0x59f5f,5,8),(0x59fa0,5,9),(0x5a0bd,5,10),(0x59fbc,5,11),(0x59de9,5,12),(0x2d135,6,6),(0x5a04c,6,7),(0x5a304,6,8),(0x5a232,6,9),(0x59ea7,6,10),(0x59cc0,6,11),(0x599d2,6,12),(0x2cef4,7,7),(0x59ddc,7,8),(0x59f05,7,9),(0x59dc1,7,10),(0x5a1a0,7,11),(0x5a2c2,7,12),(0x2d018,8,8),(0x59fe7,8,9),(0x59e6d,8,10),(0x5a0da,8,11),(0x59faa,8,12),(0x2d098,9,9),(0x59d53,9,10),(0x59f0e,9,11),(0x59e93,9,12),(0x2d08f,10,10),(0x5a549,10,11),(0x5a407,10,12),(0x2f95291e,10,51),(0x2cef8,11,11),(0x59a74,11,12),(0x2cf9d,12,12),(0x216e9636,12,44),(0x1b9e1588,12,49),(0x9abfc1e,12,54),(0x67ed9d1,13,29),(0x5f89387,13,36),(0xa2c8909,13,45),(0x9f1e2f0,13,53),(0x1a95824c,16,50),(0x738439d,18,52),(0x16ecae77,18,54),(0x137ee017,20,50),(0xcb809a,20,55),(0xcebc0bb,22,52),(0x14885166,24,34),(0xe271e11,24,36),(0x159a3bea,24,45),(0x93e048c,24,49),(0xd3117a,25,29),(0x135ff0f,25,47),(0xde54604,29,45),(0x17fe6eac,29,46),(0x793b32a,29,48),(0xfc08eec,29,50),(0x52316e2,29,51),(0x1909d6ff,29,52),(0x1426f15f,29,53),(0x180c94d2,29,55),(0x23b0fd2d,34,52),(0x1b0aa5f5,34,55),(0xa2fc7fd,35,47),(0x7346f50,35,52),(0xce243,36,43),(0x100fb4de,36,51),(0xc0654fa2,36,54),(0xa7cd5386,36,55),(0x1449677,37,43),(0x141dc485,37,53),(0x21077ce,38,53),(0x7c05386,39,51),(0x120f8d,40,43),(0x2602af3,40,50),(0x3196870,40,51),(0x7b9467,40,53),(0x21790ee,40,54),(0x95bfff,43,47),(0xabbdd9,43,51),(0x183dd6a,43,52),(0x221921e5,45,45),(0x2a63bc8,45,47),(0x170b5133,45,53),(0x470a9cc8,45,55),(0x7dd5154,47,50),(0x61b02135,47,51),(0x3ddabef0,47,53),(0x1dc69a65,47,54),(0x23533386,49,49),(0x12df9e35,49,52),(0x19791231,49,54),(0x13d5f3f8,50,51),(0x32f4addd,50,52),(0x118d7569,51,55),(0x2fc51159,52,53),(0xd78d1b1,52,55),(0x28db9dee,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(62979,![12,-24,34,0,-37,-13,40,-11,17,8,-10,-13,1]),(0x92266,![39,5,-6,-14,-12,10,-9,-4,-8,-1,-40,28,27]),(0x46079af,![0,1,2,-1,-2,0,4,-3,-1,-1,-2,3,4]),(0x3158b,![3,-12,-19,7,16,2,-36,29,13,7,19,-30,-40]),(0x1d5ca4,![27,-16,7,-6,-5,0,10,3,-2,16,-40,-14,-12]),(0x9dbad0,![3,2,-2,-2,2,-1,-2,1,-1,-1,-1,-1,4]),(0x1373d9,![30,19,-22,-17,21,-10,-24,7,-14,-9,-7,-14,40]),(0xe58f49,![2,-3,0,4,1,-1,-1,0,-1,-2,0,2,0]),(0x2e892a,![15,-26,1,40,12,-8,-9,-4,-6,-22,-5,17,4])]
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
theorem conclusion : AffineWireTree.Solves t1438 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1438

namespace W113Vega13.C08.N1439
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1439
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1439.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2d7634b,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1370133013106013002]⟩,⟨2,0x595aada,0x1000100111200,[.raw 2 0x1fdf57f 30 0x1310237363733373219301e2f372e01260a1d0a1b0a1a0a16200e01a019]⟩,⟨2,0x10164b96,0x1000100121100,[.raw 2 0x1fdf75f 36 0x1310203903603903301fa3219307d2f01fa2e0b2b02932706263c1d3c1a02c00d07b619]⟩,⟨2,0x30504ce,0x1011011000211,[.raw 2 0x1d75ff5 23 0xa3705330a320f2f052d022102170211040e1913012e02]⟩,⟨2,0x7ea8b0,0x100100111200,[.raw 2 0x37df57f 23 0x12e020a3705330a320f2f052d022102170211040e1913]⟩,⟨2,0x6f743f,0x111011000211,[.raw 2 0x3575ff5 30 0x37363733373219301e2f372e01260a1d0a1b0a1a0a16200e01a019013102]⟩,⟨2,0x7ee18b1,0x110012000111,[.raw 2 0x35f7fd5 10 0x1300201370133013106]⟩,⟨2,0x85fad4b,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x14b66e9,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013602]⟩,⟨2,0x2da24cc,0x110012001111,[.raw 2 0x35f7f55 10 0x1330131013006013702]⟩,⟨2,0xa1774c2,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x998815,0x110210001111,[.raw 2 0x35f7f55 12 0x133012f012e022408013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1439.length) := [(0x2f30e,0,0),(0x5e906,0,1),(0x5ed8d,0,2),(0x5ea61,0,3),(0x5e0e4,0,4),(0x5e7c7,0,5),(0x5e909,0,6),(0x5e4b4,0,7),(0x5e571,0,8),(0x5e90f,0,9),(0x5e285,0,10),(0x5e92b,0,11),(0x5e980,0,12),(0x2f470,1,1),(0x5e677,1,2),(0x5e67b,1,3),(0x5e83a,1,4),(0x5e71b,1,5),(0x5e793,1,6),(0x5e59c,1,7),(0x5e6cd,1,8),(0x5e72d,1,9),(0x5e6a7,1,10),(0x5e7e9,1,11),(0x5e832,1,12),(0x75654f,1,40),(0x2f308,2,2),(0x5e750,2,3),(0x5eb35,2,4),(0x5e6bf,2,5),(0x5e7fa,2,6),(0x5e33d,2,7),(0x5e419,2,8),(0x5e674,2,9),(0x5e322,2,10),(0x5e9a2,2,11),(0x5e9f3,2,12),(0x2f2d0,3,3),(0x5e98f,3,4),(0x5e637,3,5),(0x5e76e,3,6),(0x5e54f,3,7),(0x5e707,3,8),(0x5e64a,3,9),(0x5e5ba,3,10),(0x5e8fc,3,11),(0x5e611,3,12),(0x2f1bd,4,4),(0x5e6d5,4,5),(0x5e5c0,4,6),(0x5e9b0,4,7),(0x5e8c1,4,8),(0x5e6b0,4,9),(0x5eb13,4,10),(0x5e501,4,11),(0x5e4b2,4,12),(0x2f3f1,5,5),(0x5e7ca,5,6),(0x5e731,5,7),(0x5e7ea,5,8),(0x5e7f8,5,9),(0x5e5fa,5,10),(0x5e908,5,11),(0x5e7e9,5,12),(0x2f512,6,6),(0x5e526,6,7),(0x5e62e,6,8),(0x5e871,6,9),(0x5e4ba,6,10),(0x5e828,6,11),(0x5e96a,6,12),(0x2f651,7,7),(0x5ea36,7,8),(0x5e715,7,9),(0x5ec6f,7,10),(0x5e3af,7,11),(0x5e3fa,7,12),(0x2f416,8,8),(0x5e6e5,8,9),(0x5ea66,8,10),(0x5e632,8,11),(0x5e7be,8,12),(0x2f430,9,9),(0x5e46c,9,10),(0x5e9a8,9,11),(0x5e979,9,12),(0x2f847,10,10),(0x5e3b0,10,11),(0x5e38b,10,12),(0x6639ca14,10,51),(0x2f457,11,11),(0x5e769,11,12),(0x2f2eb,12,12),(0x3e953ef,12,43),(0xe1fa750,12,49),(0x863ab,12,55),(0xa371235,13,34),(0x461640,13,43),(0x1a83e656,13,53),(0x2d404,14,43),(0x1ddd6143,15,51),(0x18bf0b,16,43),(0xad21b24,16,45),(0x200f383e,16,46),(0x276fddd2,16,50),(0x1335bda8,18,54),(0x1089552,19,51),(0x1048d10b,20,45),(0x49f0b21,20,51),(0xeb4317a,23,51),(0xcfaa7fb,24,34),(0x2db3c0b,24,35),(0x21efaa81,24,36),(0x228f717a,24,45),(0x2419270,24,50),(0x674cfc,27,51),(0xae6d0fa,28,51),(0x15de0f9,29,36),(0xf5b8bca,29,45),(0xe7aaa16,29,46),(0xaeb8def,29,50),(0x253a0b5,29,51),(0x13af7847,29,52),(0xcaa3103,29,53),(0x132926d,31,51),(0x565a7c4,34,46),(0x4d10babe,34,52),(0x25598dc3,35,49),(0x2a4590,36,43),(0xe4fbb7e8,36,46),(0x8096cf75,36,50),(0x8effca08,36,51),(0x1e92580e,36,52),(0x37d217e,36,53),(0x4bc71469,36,54),(0x7c257d,38,53),(0x278ade,40,43),(0x106be3d,40,46),(0x554271,40,50),(0x82971,40,51),(0x1b1dfa9,40,53),(0x10b9fac,40,54),(0xac52f,41,43),(0xeea5b4,41,51),(0x97f5a,43,43),(0x167b2b6,43,47),(0x6ac836,43,50),(0x291560b,43,51),(0xaa2454,43,52),(0xcbd4e8,45,45),(0x2a1164cc,45,47),(0x15d8605c,45,49),(0x1c28b9b0,45,53),(0x97be5e0,46,46),(0x555f72e0,46,47),(0x91f1b6e7,46,49),(0x1fefab9b,47,50),(0x2577612f,47,53),(0x1e94c1e,48,49),(0x18fc2355,49,49),(0x2fbae7ec,49,52),(0x12e8f5e4,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(95850,![22,15,22,7,-17,1,24,-40,-21,2,-40,30,35]),(0x114d57,![7,5,-9,1,4,-1,7,-5,-13,-9,-14,30,40]),(0x17bc02,![8,-40,15,13,-12,3,26,1,-7,12,-24,-2,-4]),(0x83ed0,![8,3,15,-40,-8,-19,11,-5,22,-9,-12,31,-22]),(0x38074d3,![2,1,-2,-3,-1,0,2,2,0,1,-2,-4,2]),(0x201e7,![16,11,-23,-35,-6,-4,23,22,4,10,-16,-40,18]),(0x164666,![21,-3,1,-2,-10,11,-2,-5,-4,18,-40,22,11]),(0x25956d,![2,-4,16,-7,-7,-3,-4,11,15,-3,-13,-1,-40])]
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
theorem conclusion : AffineWireTree.Solves t1439 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1439

namespace W113Vega13.C08.N1442
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1442
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1442.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x41af4,0x110120001110,[.raw 2 0x35dff57 12 0x1370201360134012f022308]⟩,⟨2,91445,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02012f02]⟩,⟨2,34243,0x1100100111200,[.raw 2 0x17df57f 12 0x131020b040132012f012c06]⟩,⟨2,33957,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,93910,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,9453,0x100100121100,[.raw 2 0x37df75f 27 0x12e020a360535053405320531052f0a2d021d02190214040d0f17]⟩,⟨2,24154,0x121101010001,[.raw 2 0x375ddfd 27 0x193601c8356431012a04286424321d281b0a180a1402ac15012d02]⟩,⟨2,41449,0x101101012001,[.raw 2 0x375ddfd 6 0x13602012d02]⟩,⟨2,65682,0x120101010001,[.raw 2 0x37dddfd 12 0x135022404012f012d012c06]⟩,⟨2,0x18a11,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,27771,0x1000110121100,[.raw 2 0x1fd775f 29 0xf3628340f310f2e282d022b0a1f1a1804110a10060e69170135020104]⟩,⟨2,0x188de,0x1000100111200,[.raw 2 0x1fdf57f 21 0x13102053705350532052c0a23041b021a040e1411]⟩,⟨2,96865,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,10572,0x1001021110001,[.raw 2 0x1f7d5fd 12 0x1360134012f022308013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1442.length) := [(30333,0,0),(62318,0,1),(61727,0,2),(61935,0,3),(60966,0,4),(62236,0,5),(61908,0,6),(62143,0,7),(61984,0,8),(61864,0,9),(62006,0,10),(61885,0,11),(61796,0,12),(30558,1,1),(61987,1,2),(62283,1,3),(61590,1,4),(61342,1,5),(62058,1,6),(61733,1,7),(61610,1,8),(61822,1,9),(61604,1,10),(61905,1,11),(61978,1,12),(0x873c0,1,36),(0x38c4f,1,37),(0xc7735,1,52),(0x12b787,1,53),(30767,2,2),(60948,2,3),(62247,2,4),(61811,2,5),(61383,2,6),(61408,2,7),(61883,2,8),(61833,2,9),(61843,2,10),(61624,2,11),(61515,2,12),(30518,3,3),(62777,3,4),(62123,3,5),(61241,3,6),(61754,3,7),(61624,3,8),(61372,3,9),(61655,3,10),(61310,3,11),(61179,3,12),(0x217ee,3,40),(30147,4,4),(61846,4,5),(62446,4,6),(62249,4,7),(61885,4,8),(62119,4,9),(61958,4,10),(62249,4,11),(62270,4,12),(30773,5,5),(61898,5,6),(61809,5,7),(61597,5,8),(61641,5,9),(61572,5,10),(61777,5,11),(61852,5,12),(30672,6,6),(61617,6,7),(61692,6,8),(61500,6,9),(61650,6,10),(61405,6,11),(61396,6,12),(30914,7,7),(61587,7,8),(61465,7,9),(61547,7,10),(61542,7,11),(61579,7,12),(30860,8,8),(61745,8,9),(61708,8,10),(61725,8,11),(61800,8,12),(30844,9,9),(61716,9,10),(61603,9,11),(61646,9,12),(30842,10,10),(61675,10,11),(61762,10,12),(30747,11,11),(61537,11,12),(0xbbf6d,11,55),(30761,12,12),(0x2d402,12,14),(0x139c3a,12,53),(22253,14,36),(0x1f31b,14,50),(0x3163c,14,51),(0x3a020,14,54),(0x1a562,14,55),(0x960f9,15,49),(19938,15,55),(0x3a287,16,53),(0x121c63,16,55),(22322,18,50),(0x30781,18,55),(8498,20,35),(0x30ce5,20,50),(0x4483f,20,53),(0x58b28,21,45),(50425,22,50),(0x429d1,24,45),(80852,24,49),(0x1a7ab,24,54),(94492,25,45),(42090,25,52),(6689,25,53),(0x41718,26,49),(0x3b1cb,27,50),(70341,28,50),(0x9196f,29,46),(0x2b0ce,29,55),(0x30908,30,49),(12006,31,50),(21330,31,53),(0x450c1,32,55),(0x205e36,34,45),(0xea0f3,35,47),(0x23cdde,36,53),(0x113c41,36,55),(27075,37,51),(52474,37,54),(49374,37,55),(18586,38,50),(57364,40,44),(16568,40,49),(35295,40,50),(30733,40,54),(18400,41,53),(36864,42,49),(15701,42,50),(716,43,43),(65017,43,45),(29062,43,52),(59526,43,53),(0x36620,44,47),(0x5b65c,44,52),(0x7e2af,45,46),(0x72ef9,45,52),(0x4145b,46,51),(0x27bb6c,46,54),(0xcf206,47,51),(0x39648,47,53),(0x7e80c,48,49),(0x228e8,48,55),(0x1e3f5,50,51),(7803,51,52),(0xfc004,51,53),(0x1da91,52,54),(0x1e8a4,52,55),(40574,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(74054,![0,4,1,0,2,-1,2,-2,-2,-3,-2,4,3]),(251,![16,-33,23,40,-28,-19,24,5,-5,7,-4,15,20]),(375,![30,-4,-40,36,26,15,7,31,-21,-28,-21,-12,-14])]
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
theorem conclusion : AffineWireTree.Solves t1442 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1442

namespace W113Vega13.C08.N1443
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1443
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1443.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,7639,0x101102111000,[.raw 2 0x375f57f 8 0x12c020132020c04]⟩,⟨2,90551,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x35651,0x1000100111200,[.raw 2 0x1fdf57f 21 0x1310205330532052e0a23021d021b0218040e0f11]⟩,⟨2,89186,0x111011020011,[.raw 2 0x3575ff5 23 0x53505330530052e0527021d02190218040d0f13013102]⟩,⟨2,2128,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020137020b04]⟩,⟨2,34117,0x1121001010001,[.raw 2 0x177ddfd 8 0x135020c04012702]⟩,⟨2,72258,0x120101010001,[.raw 2 0x37dddfd 12 0x135022404012f012d012c06]⟩,⟨2,34246,0x110110201110,[.raw 2 0x35d7f57 21 0x5330a2e0a270a22021e021b0410020d1911013702]⟩,⟨2,37933,0x1000110121100,[.raw 2 0x1fd775f 29 0xf3628340f310f2e282d022b0a1f1a1804110a10060e69170135020104]⟩,⟨2,72985,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1b3b4,0x1020110101110,[.raw 2 0x1fd7757 24 0x1934642d012b012a642414210a173214141001e113013502]⟩,⟨2,60733,0x110110001112,[.raw 2 0x35d7f57 12 0x133012f012e022408013702]⟩,⟨2,44950,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x1e097,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x1370205330a2e0a270a22021e021b0410020d1911]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1443.length) := [(3775,0,0),(6762,0,1),(6695,0,2),(6642,0,3),(8055,0,4),(7284,0,5),(6974,0,6),(6403,0,7),(6805,0,8),(6592,0,9),(6743,0,10),(7125,0,11),(5858,0,12),(3441,1,1),(7135,1,2),(7152,1,3),(6651,1,4),(7218,1,5),(6816,1,6),(7215,1,7),(6963,1,8),(7206,1,9),(6951,1,10),(7015,1,11),(7186,1,12),(11998,1,40),(0x194256,1,53),(3407,2,2),(7181,2,3),(6898,2,4),(7283,2,5),(6601,2,6),(7438,2,7),(6967,2,8),(7140,2,9),(6856,2,10),(7140,2,11),(7225,2,12),(3540,3,3),(6593,3,4),(7062,3,5),(7104,3,6),(7135,3,7),(7106,3,8),(7069,3,9),(7143,3,10),(7095,3,11),(7060,3,12),(0x18ef1,3,40),(67131,3,43),(0x66bd0,3,52),(0xb9b7a,3,53),(0x446bc,3,54),(3974,4,4),(6731,4,5),(6967,4,6),(6516,4,7),(6736,4,8),(6677,4,9),(6806,4,10),(6696,4,11),(6449,4,12),(2897,5,5),(7412,5,6),(6961,5,7),(7396,5,8),(6945,5,9),(7585,5,10),(6149,5,11),(8082,5,12),(3278,6,6),(7559,6,7),(6765,6,8),(7428,6,9),(6597,6,10),(7357,6,11),(7210,6,12),(3317,7,7),(7333,7,8),(6870,7,9),(7410,7,10),(7026,7,11),(6821,7,12),(3398,8,8),(7241,8,9),(6710,8,10),(7454,8,11),(7134,8,12),(3492,9,9),(7295,9,10),(7093,9,11),(7063,9,12),(3293,10,10),(7514,10,11),(7085,10,12),(3162,11,11),(7739,11,12),(0x1a23e4,11,45),(0xc6853,11,49),(0x76a08,11,53),(2933,12,12),(0x1b6d4,12,43),(0x3e29a,12,51),(11705,13,51),(0x3cad6,14,49),(0x22627,14,55),(0x8f2cd,16,45),(0x1ab1f,16,46),(0x33ce4,16,49),(0x6c0fd,17,54),(0x6caf2,20,46),(0x6c710,20,50),(0x7941f,24,45),(0x5d8bc,24,49),(11020,24,50),(0x67ee4,24,55),(82341,25,55),(0x1c057,29,36),(53235,29,52),(0x44c06,34,51),(0x8768e,35,54),(0x640de,36,44),(0x38e3ce,36,46),(22208,36,50),(0x2e562,36,52),(0x31a3ff,36,53),(42392,37,50),(2252,38,54),(33091,39,52),(4844,40,45),(976,40,46),(12268,40,50),(3083,40,51),(15066,42,50),(1317,43,43),(27931,43,45),(488,43,47),(22535,43,49),(27830,43,52),(12328,43,53),(2085,43,55),(0x8eeb8,44,52),(0x49922,45,47),(14244,45,52),(0x852e8,46,53),(0x1378f0,46,54),(0x2392e,47,50),(0x10d9dd,47,51),(0x1ea0f,47,55),(0x6a5c6,48,54),(0x57fed,50,50),(0x1bf34,50,52),(0xabe11,50,54),(0x53847,51,52),(0x46481,51,53),(0x8cf75,51,54),(28181,52,53),(37052,52,55),(0x5385b,53,53),(0x6fbbe,53,54),(28025,54,54),(0xa32ba,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(24597,![0,3,1,0,1,-1,2,-2,-2,-3,-2,4,3]),(640,![1,32,10,0,14,-6,19,-20,-22,-25,-19,40,31]),(411,![18,-29,40,0,-32,2,8,-11,-20,16,-11,5,5]),(6779,![3,-1,-2,0,2,1,-4,3,-3,2,-3,1,3]),(209,![26,-12,-25,0,16,11,-40,34,-26,17,-32,9,26]),(132,![23,0,2,0,4,-40,6,0,7,-2,12,-30,35])]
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
theorem conclusion : AffineWireTree.Solves t1443 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1443

namespace W113Vega13.C08.N1445
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1445
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1445.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,23374,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,11675,0x1100100111200,[.raw 2 0x17df57f 12 0x131020b040132012f012c06]⟩,⟨2,30297,0x1101102111000,[.raw 2 0x175f57f 13 0x1370131012c01250209013202]⟩,⟨2,49751,0x121101010001,[.raw 2 0x375ddfd 19 0xa350a24011d011b0118011401120a0f012d02]⟩,⟨2,72451,0x101102111000,[.raw 2 0x375f57f 8 0x12c020132020c04]⟩,⟨2,28990,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,98157,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩,⟨2,0x2f6ee,0x120101010001,[.raw 2 0x37dddfd 12 0x135022404012f012d012c06]⟩,⟨2,11238,0x110101020001,[.raw 2 0x35ddffd 25 0x1350224040a370f3605330532052e052c021d021a06180f13]⟩,⟨2,70853,0x1101001021011,[.raw 2 0x177df75 37 0x1370204a63606873502933402932e0e2b012a04bf27032603f4240a1d6e1b01d21806d219]⟩,⟨2,66352,0x1010012000111,[.raw 2 0x1df7fd5 8 0x132020c04012c02]⟩,⟨2,0x1c5f1,0x1000100111200,[.raw 2 0x1fdf57f 23 0x131020536053505330532052e052c041b021a040e1413]⟩,⟨2,61719,0x1000100121100,[.raw 2 0x1fdf75f 32 0x131022d3632355a3328302d2e022b161e241d021b021a12192418280d01be1b]⟩,⟨2,14667,0x111011020011,[.raw 2 0x3575ff5 32 0x2d3632355a3328302d2e022b161e241d021b021a12192418280d01be1b013102]⟩,⟨2,0x249df,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1445.length) := [(3105,0,0),(4949,0,1),(4253,0,2),(6145,0,3),(7305,0,4),(5126,0,5),(5621,0,6),(5395,0,7),(6965,0,8),(6840,0,9),(6253,0,10),(5467,0,11),(4086,0,12),(2878,1,1),(6340,1,2),(5232,1,3),(4818,1,4),(6341,1,5),(6968,1,6),(6318,1,7),(5718,1,8),(5977,1,9),(5918,1,10),(5246,1,11),(6123,1,12),(3240,2,2),(5244,2,3),(4524,2,4),(6499,2,5),(5706,2,6),(6662,2,7),(6102,2,8),(6143,2,9),(6856,2,10),(4708,2,11),(5413,2,12),(2629,3,3),(5854,3,4),(6615,3,5),(5942,3,6),(4832,3,7),(6264,3,8),(7549,3,9),(5562,3,10),(6644,3,11),(3607,3,12),(2501,3,51),(0xe0ccc,3,53),(0x1fc815,3,54),(3822,4,4),(6027,4,5),(5986,4,6),(4362,4,7),(5983,4,8),(6606,4,9),(4254,4,10),(6616,4,11),(5203,4,12),(2263,5,5),(5259,5,6),(6435,5,7),(6205,5,8),(3964,5,9),(6523,5,10),(5687,5,11),(7248,5,12),(2776,6,6),(5798,6,7),(5720,6,8),(5277,6,9),(6362,6,10),(5668,6,11),(6307,6,12),(3667,7,7),(5481,7,8),(5510,7,9),(6016,7,10),(4506,7,11),(6615,7,12),(2346,8,8),(5256,8,9),(4596,8,10),(6638,8,11),(7076,8,12),(2030,9,9),(5933,9,10),(7413,9,11),(7203,9,12),(2707,10,10),(6784,10,11),(6219,10,12),(3302,11,11),(3285,11,12),(46820,11,43),(0x1cc1b9,11,50),(0x16b244,11,55),(2319,12,12),(0x48759,12,51),(0x76e2d,13,36),(284,14,43),(94732,14,50),(6804,18,43),(0x69aad,18,46),(0x1acee,18,51),(0x6f160,18,52),(0x359ff,18,54),(8038,18,55),(0x45a80,20,46),(0x48af6,20,52),(0x24961,22,51),(50665,23,46),(21712,23,52),(0x8fab9,24,36),(12116,24,43),(0x26f6b,24,46),(0x1bb43,24,54),(11781,25,53),(214,27,43),(0x1b1e0,27,52),(0x4e154,28,51),(50788,29,36),(34153,29,46),(0x3acf0,29,52),(4848,33,51),(32222,36,43),(0x8d1ef3,36,46),(0x365131,36,50),(0x5377ba,36,51),(0x1b05bd,36,52),(0x24f8e3,36,53),(0x4dad68,36,54),(0x1c2c73,36,55),(15980,40,46),(10172,40,51),(4892,40,54),(33159,42,50),(21209,42,55),(6400,43,47),(16901,43,51),(39167,43,52),(59926,43,53),(30467,43,55),(22058,44,44),(0x26385,44,46),(20374,44,52),(0xb6e3a,44,53),(0x2780c,45,51),(0xb44fb,46,49),(0xf8fd7,46,53),(0x5f5bc,47,50),(0xe1ffe,47,54),(38954,49,51),(0x1cc8c,50,51),(70417,50,52),(0xbc3e6,50,53),(4298,51,53),(0x4c15c,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(13383,![2,0,2,-2,-2,2,2,-1,-3,0,-4,3,2]),(18,![24,-1,17,-17,-20,24,24,-11,-32,2,-40,28,22]),(280,![12,-14,11,34,10,-33,-2,12,-7,-40,1,11,39]),(194,![7,-30,-5,40,-6,39,-25,17,-35,21,6,-28,6]),(1913,![13,-15,4,-7,1,24,-6,6,-40,18,-16,4,5]),(309,![12,-38,-1,37,-2,-9,-38,40,5,-4,22,-23,-3]),(405,![21,40,12,21,6,-18,-34,-6,-26,-38,-2,26,40]),(797,![19,-7,-24,-23,37,-5,8,11,15,-17,-34,-40,34]),(55,![30,-20,-29,23,40,-17,-4,-34,7,14,-10,33,-26]),(61,![40,13,-13,-15,-15,-38,31,22,-23,6,22,-6,-13])]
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
theorem conclusion : AffineWireTree.Solves t1445 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1445

namespace W113Vega13.C08.N1447
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1447
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1447.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xa046b6a6fc43b5558,0x210010000111,[.raw 2 0x3df7fd5 8 0x13802012c020c04]⟩,⟨2,0x892c7b4b012f33f7c,0x110010000211,[.raw 2 0x35f7ff5 12 0x138020131012f012c020608]⟩,⟨2,0x11d9e242ab26ae724,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013802]⟩,⟨2,0x7cb9e47139ed29074,0x1020110101100,[.raw 2 0x1fd775f 14 0x13701330131020c080135020104]⟩,⟨2,0x12bc0cbe502fd0e7e,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0xd735b62373f97b48,0x1110010000211,[.raw 2 0x15f7ff5 14 0x138020c0401320131012f022c08]⟩,⟨2,0x507a9cd6a0edc8274,0x20110101100,[.raw 2 0x3fd775f 14 0x13701330131060135020c020106]⟩,⟨2,0x49db46c0572d409b0,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12f020604012e02]⟩,⟨2,0x7224e84a135d49694,0x1000100121100,[.raw 2 0x1fdf75f 31 0x1310219380a361e3519330a32142c012b121e101d061a061910181a0d691b]⟩,⟨2,0x52952ea4129799e90,0x120101010001,[.raw 2 0x37dddfd 12 0x135022404012f012d012c06]⟩,⟨2,0xb041fbf47573fc56,0x100100121100,[.raw 2 0x37df75f 25 0x12e02053505340a3305320f31052f021d02190214040d0f15]⟩,⟨2,0xf61cfd996f2dae76,0x1000110120100,[.raw 2 0x1fd77df 29 0x4b3819364b343231012b012a0a1d1e180a117d13013501330131020108]⟩,⟨2,0x310e0cbb6c4ecfc2e,0x1000110121100,[.raw 2 0x1fd775f 27 0xf3828340f331e31192d022b0a1f1a180a110a1069150135020104]⟩,⟨2,0x6a9c47f1e61e5053c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1447.length) := [(0x7d75811ffe89ac1e0,1,14),(0x3707f8e4cd4441900,1,29),(0x14cc171b9dc5510380,1,31),(0x273f255ddb0dc8d08,1,38),(0xb067d76070aea7a8,3,38),(0x4ceab5acb0e7c1d8e,3,41),(0x30d2936228ed07f6c,13,51),(0x23ec3c678a4511948,14,14),(0xafcbdddd7511e1768,14,50),(0x2bcc69a5f7a2681356,15,49),(0xfa4e6e0b6bedb039e,16,50),(0x1913d4bc675dd5278a,16,56),(0x1cc4ef4c720089d88,17,17),(0x10d1f9cbbe74fce920,17,44),(0x36c37a1da8eae5668,18,18),(0x633d5705b35e5850,18,25),(0x358815f1d23026fd0,18,35),(0xcff5eb7a7aaf1f314,18,54),(0xab282a7b47fbfd07c,19,36),(0xec1c41b280fe1b2a2,19,49),(0xcc696ca233916068,19,52),(0x42ada6b3ae3891a4c,19,54),(0x3a0643e43207a34a8,20,25),(0x23f1aa2e454f35f688,20,44),(0x1e8c0b332ee4212cca,20,45),(0xcbd2aa8a0858828d2,20,50),(0x9d7758c545dbb60e,21,51),(0x168cec69bcc55c8188,22,51),(0x533da4269c2863568,22,52),(0x26deb8e59813eac3c,23,44),(0x3a2e12f22dce58e38,24,25),(0xfd4717cad4caa4fd0,24,45),(0xea73797f5c61fe47e,24,49),(0x16b7614c26bf5e22e6,24,50),(0x136ec225c267e72226,24,54),(0x921954886021e408,25,25),(0x1932ef9f50d9a7ac60,25,34),(0x5bac8b552bbf1d5a0,25,52),(0x270145b65af785978,25,55),(0x6e89af23c64664a0,27,51),(0x91a045501638d6a4,28,36),(0xd509e38a03dc56048,29,29),(0xc611e3cae07315768,29,36),(0x6ccea42ecba51de1e,29,44),(0x16a497cb81513ff552,29,46),(0x1bd235e8d8ea5c306c,29,49),(0x10404d26e57f3022fc,29,50),(0x125a15051fc02ce1ae,29,51),(0xf154201948b9c66fc,29,52),(0xed6babe0d29b3b2b4,30,36),(0x295d2232cf9f4cd35e,31,44),(0x11c5e0223b185ffe06,31,45),(0xe2600d0bf12db54c6,31,50),(0x10792cefe6fcec3da6,31,54),(0xb76f280eccbadd3c6,33,51),(0x382485f1881e0c6898,34,34),(0x7c5b1aa8928c72694c,35,36),(0x3136eb627d0f9996d8,35,52),(0x1140bbd227de6bc7a,36,43),(0x3178257d61e4435cc8,36,46),(0x11ec5e94599534448,38,44),(0x102623a1e19cc576d,38,51),(0x12862cf182ea4b657,40,51),(0x1ff3de63c1de4c486,40,56),(0x157744c2837842b00,41,51),(0x3f93a4b97e69d83,42,44),(0x148160cb6a87ef546,42,51),(0x761ea69e9c63b6d,43,43),(0x331eb4685194e8ce,43,49),(0x7b61889a060e31b9e,43,51),(0x2bb86f358e60a16db,43,52),(0x36cf8e7670fbe1dac,43,56),(0x19df7ad5caea87524,44,55),(0x1981e1769ef5cbd86,45,47),(0x1b3382497ec4503dfb,46,49),(0x21b072962a67c7355a,50,52),(0x23c96705c8ad08636a,52,53),(0x213069c57d009df15e,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1447 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1447

namespace W113Vega13.C08.N1448
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1448.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2de06,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013802]⟩,⟨2,0x19b9a,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13802013002]⟩,⟨2,0x1adb2,0x1020110101100,[.raw 2 0x1fd775f 14 0x13701330131020c080135020104]⟩,⟨2,93732,0x20110101100,[.raw 2 0x3fd775f 14 0x13701330131060135020c020106]⟩,⟨2,23260,0x1001100111200,[.raw 2 0x1f5f57f 10 0x131012f012c06013002]⟩,⟨2,1027,0x111011020011,[.raw 2 0x3575ff5 27 0x53705350a3305320a2e021e041d021a02190218080d1917013102]⟩,⟨2,0x35886,0x1000100121100,[.raw 2 0x1fdf75f 27 0x13102053705350a3305320a2e021e041d021a02190218080d1917]⟩,⟨2,21953,0x1000110121100,[.raw 2 0x1fd775f 29 0x28340f331e310f2e192d022b0a1f1a1804110a10060e69170135020104]⟩,⟨2,39506,0x120101010001,[.raw 2 0x37dddfd 12 0x135022404012f012d012c06]⟩,⟨2,0x20388,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,11291,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,13673,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,20231,0x110010200111,[.raw 2 0x35f7fd5 8 0x130022204013802]⟩,⟨2,20798,0x1000110121110,[.raw 2 0x1fd7757 31 0x37343231192e192d012b0221141f0c1a20180c100a0d02840101a019013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1448.length) := [(12790,0,0),(28685,0,1),(28586,0,2),(29736,0,3),(26747,0,4),(29609,0,5),(30004,0,6),(28427,0,7),(29359,0,8),(29915,0,9),(29404,0,10),(29208,0,11),(30133,0,12),(14162,1,1),(28585,1,2),(27869,1,3),(28522,1,4),(28676,1,5),(29275,1,6),(28414,1,7),(28823,1,8),(28561,1,9),(28393,1,10),(28983,1,11),(28280,1,12),(0x84cfc,1,16),(0xf1671,1,36),(0x50eef,1,52),(0x4a941,1,53),(0xc56c8,1,55),(14807,2,2),(27330,2,3),(27905,2,4),(28820,2,5),(29683,2,6),(28793,2,7),(28532,2,8),(28500,2,9),(27670,2,10),(29338,2,11),(28123,2,12),(13899,3,3),(29807,3,4),(28006,3,5),(28581,3,6),(27997,3,7),(29104,3,8),(28064,3,9),(29144,3,10),(28698,3,11),(27869,3,12),(0x1aa02,3,56),(13551,4,4),(29736,4,5),(29101,4,6),(28348,4,7),(29614,4,8),(29700,4,9),(29561,4,10),(28465,4,11),(29436,4,12),(13843,5,5),(28225,5,6),(28766,5,7),(28102,5,8),(27883,5,9),(28376,5,10),(28794,5,11),(28236,5,12),(13674,6,6),(29437,6,7),(27638,6,8),(27963,6,9),(27805,6,10),(28059,6,11),(28115,6,12),(14212,7,7),(28711,7,8),(28719,7,9),(28271,7,10),(29093,7,11),(28524,7,12),(14064,8,8),(28330,8,9),(28651,8,10),(28117,8,11),(28645,8,12),(13965,9,9),(28471,9,10),(28473,9,11),(27997,9,12),(14542,10,10),(27998,10,11),(28553,10,12),(14117,11,11),(28381,11,12),(46993,11,43),(0x8bad5,11,50),(13860,12,12),(16406,12,43),(0x215b29,12,49),(0x53c55,13,51),(2987,14,14),(0x434d7,14,46),(17597,16,43),(0x39f6a,16,45),(0x66ef1,16,46),(0x6786d,16,49),(0x25394,16,50),(45017,18,45),(0x68a08,18,46),(2926,18,54),(4929,19,52),(21137,19,54),(0x91524,20,46),(0x32691,20,51),(94788,21,51),(0x58569,22,51),(0x1ce28,23,51),(0xe7e90,24,35),(10650,24,43),(0x7cbe5,24,45),(0x5f5a3,24,50),(58453,24,54),(0x1e099,25,34),(50999,25,49),(0x3758a,25,51),(0x2ab2f,27,46),(80752,27,50),(8299,29,29),(0x42179,29,36),(4950,29,43),(82251,29,44),(0x30ff3,29,46),(0x59bd5,29,51),(0x60b62,31,46),(26579,31,53),(0x19ad4,33,51),(0x829ac,34,45),(0xbb0de,34,52),(0x2f3a3,34,54),(0x222b9a,34,56),(64678,36,43),(0x3bc4a8,36,44),(0x359673,36,50),(0x21a264,36,51),(0x743ab,36,53),(0x2bd356,36,54),(27630,40,51),(13720,42,46),(1746,43,43),(45653,43,44),(4321,43,52),(0x83447,46,46),(0x21fb9,46,47),(0x785fb,46,55),(0x3ecd3,47,50),(0x1895f6,47,54),(0xb4069,49,56),(33658,50,51),(0xec28f,51,54),(0x6b458,55,55),(0x9a2c2,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(400,![26,-6,-10,-1,-36,40,-11,1,19,10,-8,-27,-28]),(598,![30,-38,-16,5,-11,26,-4,10,-28,-16,-12,35,40]),(577,![6,-11,-40,22,23,-4,-16,-17,11,3,27,-15,7]),(827,![40,8,10,-9,24,-20,-32,15,-15,-23,-9,-10,-19]),(56,![10,-19,-18,-40,7,-9,24,-11,18,-11,5,19,-21])]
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
theorem conclusion : AffineWireTree.Solves t1448 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1448

namespace W113Vega13.C08.N1452
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1452
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1452.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3af9e6dc596412802a90980,0x1101001010021,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,0x26fd0548fd4cb3946e808c8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x251ceb3cf3a3885a3c713b6,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩,⟨2,0x736b6fdc0f0a1f6d2078fa,0x1100100111200,[.raw 2 0x17df57f 12 0x131020b040132012f012c06]⟩,⟨2,0x1b55cf61be7c64afdff27c6,0x100100111200,[.raw 2 0x37df57f 19 0x12e02053705360a32053102170414040e0f0f]⟩,⟨2,0x26f53f28c5a41f05049b760,0x110101020001,[.raw 2 0x35ddffd 29 0x13602240423371e352332052e462d232c012b0e1d041a1c18020d4b17]⟩,⟨2,0xe04a911daf18c0ff056dbc,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013702]⟩,⟨2,0x10613dc9f14d8f680b1894c,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013702]⟩,⟨2,0xdd4f22ffdadc595b5c65fa,0x111011020011,[.raw 2 0x3575ff5 23 0x53605330530052e0527021d02190218040d0f13013102]⟩,⟨2,0x6e0e9d6e0f9f0a40419dea,0x1101100111200,[.raw 2 0x175f57f 30 0x323764365f343231322e012a4e181c130a1226113210080f02a219013202]⟩,⟨2,0xfeb2c726747cc3d1a0229e,0x1000100111200,[.raw 2 0x1fdf57f 21 0x131020536053519340532193001260c1b0a193c11]⟩,⟨2,0x1a962d147d3bec6fa5c0ee8,0x1000100121100,[.raw 2 0x1fdf75f 23 0x13102053605330530052e0527021d02190218040d0f13]⟩,⟨2,0xae499dc5fe576092eba358,0x1010012000111,[.raw 2 0x1df7fd5 8 0x132020c04012c02]⟩,⟨2,0x201abd7db5115b9c2dcdb2a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x2a7c6bef9192c176e55728,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x114e2989b34bc1ad820517e,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1452.length) := [(0x4a19907dcda33d114c77650,15,36),(0x1d5ae59794d59165641594,15,43),(0xf5931157356bf97f455298,16,16),(0x801a16bc229f674f2d1ce4,18,25),(0x83e651d4fba7aec04220f4,18,35),(0x2738ecdc3fd6f0b73ba3246,18,44),(0x4512fa1756afde6660526ec,18,46),(0x14d5b7aea1c1d5d35c4f790,20,20),(0x39fb984fcf5698093b3b68,20,24),(0x131fb7014616902b9d0a32,20,45),(0x12ef728698ce63ac0fcee38,22,45),(0x16cf47f976192b90dc31e62,22,50),(0x2494927685ffecc8bf352c0,23,25),(0x28c9ff915f03a24257fad58,23,34),(0x36b6c6fa46157b40d48641c,23,51),(0xf222c45e1d56c616e519a0,24,24),(0x1a27caf9a43361ae40a6ee,24,40),(0x74464362c79f382f1b542c8,24,45),(0x1adae138f981066162d2e7a,24,49),(0x12fda92b4e34fc2b8f4ac8,25,25),(0x2006171e26a458f64a018,25,42),(0x3e89bc861466f4c8d6d4afc,25,53),(0x4940e2324a8db7088200380,27,49),(0xf99f102c69efcfdb42e728,27,50),(0x61250e5efda4f4bfdc9316c,28,50),(0x27c5d3beb51224ad18a8e90,30,51),(0x1a48d7c95dd7a05e8ea74ec,30,55),(0x41b5848a7a58f59e8da16da,31,45),(0x3d9cf564bb54cd60f4c1cc0,31,46),(0x34dfc69af01cb247b881ac6,31,48),(0x35e47bd8d741f1a58b1ca20,31,51),(0x68fe11eb73137989b46d04,31,52),(0x4fd75c5ca20333b177e362,31,54),(0x38db55f87501cb51041e2e,31,55),(0x179411732f3cae69d18a1ef4,32,36),(0x623bba7ab55b30cb0a2f58c,33,51),(0x16aa7fe68ec31bdae9e9b0c,33,55),(0x37c36f40eb39a280fcdd1e,34,40),(0x97ef58210cda8ea9276ada,36,38),(0x16597bb396ba34d5c1dd4da,36,41),(0x565bb30cdd0a319fb51088,36,42),(0xfb889b4bd4764f2cdb3152,36,43),(0x59e4f37013dfe3b7a0f2b8,36,52),(0x5da880b4d3675331c4fd286,36,53),(0x34fc943bf4b22e4741996,38,43),(0x647289aeea9a896964e155,38,49),(0x432101fbc71e13dc22fb41,38,52),(0x363dd78c3f420376ef86cf,38,54),(0x35e68252772c132df4ba9e,39,40),(0xffbc37adb1b9b4ae7f2bc,40,43),(0xbe6c815f12b26808bb14d,40,44),(0x6b6718a9f5f20d424a5642,40,50),(0x968d460ee5c3ac5139badc,40,51),(0x6f3c2f52f4011befa9e82b,40,52),(0x88701e75919c1d4a6474e6,40,54),(0xa365ec3d5597d8076b9df1,41,51),(0x78441fc89085f5968531cf,42,44),(0x198aaa1b9f282acb79ec8b,42,45),(0x14a91099e10dd7942098471,42,50),(0x6440fd943a160b5f0e4975,42,51),(0x7c01b2b4939444ebbcf9,43,43),(0x7fe876c1e660ecf302d1f4,43,45),(0x725262d90b4381cb358125,43,46),(0x54a0f219e28bfac4d9f20e,43,48),(0x1c37591d155fd54e50f377,43,49),(0x3e9f259bf93215d733f76d,43,53),(0x1a2775a6a633c964422f74f,43,55),(0xf8856afe437bd964987661a,44,44),(0x936afc2bc28118b000669ad,45,47),(0x6b5412a11cb59a81c838e53,45,52),(0x3599ea1558130d086995444,46,46),(0x9b0b510d4c5815f4ad18577,46,55),(0x7a3df648efaec885cc73f9,49,52),(0xaf522d2d74c6fba6cccab3c,49,53),(0xb23e2f902f37861cc8a1ce8,50,52),(0xe605dc12fae3daae14044e1,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1452 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1452

namespace W113Vega13.C08.N1453
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1453
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1453.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,71505,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x41bc5,0x20110101100,[.raw 2 0x3fd775f 10 0x137020136020c020106]⟩,⟨2,0x1b2c1,0x1020110101100,[.raw 2 0x1fd775f 10 0x137020c040136020104]⟩,⟨2,0x19617,0x1000110121100,[.raw 2 0x1fd775f 10 0x1310207040136020104]⟩,⟨2,39250,0x1000100121100,[.raw 2 0x1fdf75f 29 0x131020f37143614350f330f320a2e012b0a1e0e1d06190818140d4619]⟩,⟨2,0x46d7d,0x110011000211,[.raw 2 0x35f5ff5 10 0x130020131012f012c06]⟩,⟨2,10626,0x1101102111000,[.raw 2 0x175f57f 8 0x12c020c04013202]⟩,⟨2,3537,0x1010012000111,[.raw 2 0x1df7fd5 8 0x132020c04012c02]⟩,⟨2,8764,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,6943,0x1010210000111,[.raw 2 0x1df7fd5 8 0x12f022404012c02]⟩,⟨2,48310,0x1121001010011,[.raw 2 0x177ddf5 10 0x136020c020106013702]⟩,⟨2,36383,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1453.length) := [(5515,0,0),(10603,0,1),(10610,0,2),(10994,0,3),(10801,0,4),(10674,0,5),(10282,0,6),(11181,0,7),(10658,0,8),(10677,0,9),(11091,0,10),(11109,0,11),(10756,0,12),(5553,1,1),(10897,1,2),(10715,1,3),(10352,1,4),(10689,1,5),(11467,1,6),(10520,1,7),(10914,1,8),(10939,1,9),(10940,1,10),(10796,1,11),(10567,1,12),(5305,2,2),(10604,2,3),(10688,2,4),(10681,2,5),(11584,2,6),(10558,2,7),(10962,2,8),(11018,2,9),(10826,2,10),(10812,2,11),(10661,2,12),(5233,3,3),(11050,3,4),(10731,3,5),(11142,3,6),(10646,3,7),(10850,3,8),(10858,3,9),(10648,3,10),(10666,3,11),(10677,3,12),(0x11c20d,3,54),(5269,4,4),(11479,4,5),(10379,4,6),(11010,4,7),(10919,4,8),(10811,4,9),(10715,4,10),(10827,4,11),(11047,4,12),(5279,5,5),(10702,5,6),(10783,5,7),(10760,5,8),(10748,5,9),(10608,5,10),(10708,5,11),(10978,5,12),(5755,6,6),(10077,6,7),(10808,6,8),(10787,6,9),(10877,6,10),(10617,6,11),(11192,6,12),(5603,7,7),(10679,7,8),(10691,7,9),(10707,7,10),(10879,7,11),(10405,7,12),(0x17e5d4,7,49),(5390,8,8),(10773,8,9),(10722,8,10),(10736,8,11),(10931,8,12),(5367,9,9),(10717,9,10),(10701,9,11),(10901,9,12),(5430,10,10),(10730,10,11),(10522,10,12),(5387,11,11),(10622,11,12),(0x2b86f6,11,49),(5378,12,12),(25723,12,43),(0x122a2a,12,50),(0x18fe6f,12,51),(0x26552,13,49),(0x5e1c5,14,51),(0xb3dc4,16,49),(0x67e0e,18,36),(0x51934,18,45),(45604,18,46),(89893,18,50),(0x2c88e,18,53),(0xd6772,19,36),(0x33bc4,21,36),(0x6bb89,23,46),(0x22a75,24,25),(0x48698,24,35),(522,24,43),(0xf17cb,24,45),(0x5f5e6,24,52),(44518,25,31),(5761,25,40),(13827,25,50),(0xf1010,25,51),(0x3927b,25,53),(0x78751,25,55),(0x479a0,28,36),(7078,29,29),(0x2b78a,29,44),(0x718b0,29,49),(0x92600,29,52),(0x90181,30,36),(0x4860d,30,52),(0x5233d,31,52),(0x6e4b3,32,36),(0x4067a3,35,36),(0x38fed5,35,50),(0x5a85e,35,51),(0x1f8aab,35,53),(0x7453f,35,55),(0x115e09,36,44),(0xe9367,36,45),(0x4b5c1a,36,50),(0x5bd2c4,36,51),(0x21c030,36,52),(44058,38,52),(238,40,43),(7974,41,49),(19209,42,50),(17595,42,51),(1063,43,43),(1273,43,50),(12457,43,51),(7926,43,53),(0xd3530,44,44),(0x396fe,44,52),(0x3d9f5,44,55),(0x1b3f54,45,51),(0x9138b,46,55),(0x39350,47,49),(0x22477,49,53),(0x1c934,50,50),(0x63dd3,50,51),(54383,50,52),(91700,50,53),(0xc465b,51,51),(0x117672,51,52),(0x2216eb,51,54),(0xdeb62,52,53),(0x873ea,53,55),(0x147d94,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(854,![20,-12,-1,-6,-37,40,4,-6,9,9,-11,-9,-16]),(41199,![2,-4,1,1,-1,0,2,0,-3,-3,0,4,3]),(628,![15,-15,-12,-4,9,3,-40,27,-5,-5,-3,5,-9]),(197,![30,33,6,-13,-37,-35,9,17,-10,-10,40,17,-36]),(75245,![2,-2,-4,-3,3,-1,4,-1,1,1,-1,0,-2]),(187,![24,-22,-40,-30,32,-14,37,-7,7,7,-7,-2,-22])]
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
theorem conclusion : AffineWireTree.Solves t1453 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1453

namespace W113Vega13.C08.N1457
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1457.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x8e6cee929bea515521620,0x110010001210,[.raw 2 0x35f7f77 23 0x1390219321931012b012a0a1d0a180a150a120a113213]⟩,⟨2,0x6487df6856bb4fe3738ec,0x110020001110,[.raw 2 0x35fff57 28 0x139021931062b092a0129062664240a1f1e1d3c191e185a1702f717]⟩,⟨2,0xa501550c0e977523f02a8,0x210010001110,[.raw 2 0x3df7f57 19 0x13902032b022a0128192514130a1214117d0f]⟩,⟨2,0xca3012eb46eee03651a8c,0x210010000111,[.raw 2 0x3df7fd5 8 0x13802012c020c04]⟩,⟨2,0x60aa3b5080c5e1529e398,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x12b8fd137f4b27bf0e346c,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x147e1de97bd0cf8c90442,0x1100100111200,[.raw 2 0x17df57f 25 0xa39053819310a2e052502130412020e020d19130132020904]⟩,⟨2,0xda17c5ad3cb4d88bf7016,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x9c2b2f5205a7794d9c182,0x1110010001210,[.raw 2 0x15f7f77 19 0x139020c0419321931192c012b012a3209190d]⟩,⟨2,0x1ea198a7c8c60ccd0be96,0x11011000211,[.raw 2 0x3d75ff5 25 0x1320209040a39053819310a2e052502130412020e020d1913]⟩,⟨2,0x7b97e65ea4ced288b2d6e,0x10021000111,[.raw 2 0x3dfdfd5 10 0x1320201370131012506]⟩,⟨2,0xb5e5dcdecfbbc20c0e298,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x152249441d0912f4436222,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x131024b3919331932192c042a0128322332220a1d141c1e197d17]⟩,⟨2,0x39263c8ff6c13d1a150f0,0x201101110001,[.raw 2 0x3f5d5fd 13 0x192c012b012a19070139020c04]⟩,⟨2,0x114aff80349037cfa292a,0x1101110201,[.raw 2 0x3f5d5fd 19 0x19321931192c012b012a3209190d0139020c04]⟩,⟨2,0x1e199d42bc3803fa06c3e,0x101121100,[.raw 2 0x3fdd75f 31 0x1320131012c06323919373231322f012b0128192532220a1d0a131e0d6417]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1457.length) := [(0xa054450e6c2c388e8362e,3,38),(0x52f5a15e86d96d0bfb24,3,42),(0x724c791fed827a342a1e0,13,13),(0x9ed0b3fb52b863e76e6b6,13,52),(0x6600e86ab403be95673d4,14,29),(0x19e34a15afca783f1abe70,15,57),(0x4b64a90aa6c2f1ee97d94,16,16),(0x270c5b55046ea8666d0a,16,43),(0x1a27e400d43af557986a20,17,18),(0x1f990eda6cd671ea95ec,18,32),(0x63f351a8954d81c02136,18,42),(0x15692f8bff53d504a65e8,19,19),(0x28fc3bd2f7a19f1920884,19,29),(0xc319a73214da92d92977c,20,22),(0x169f8b168f3e3924c5a274,20,25),(0x15fc846cf5db8b8fd593d8,20,30),(0x139e2237e1568da9e8934,20,38),(0x28f48f2576993c51af618e,20,39),(0x255317818dc69cb138c058,20,57),(0x1951c2d711dfb99513174,21,23),(0x8738298bd660865ed7880,21,25),(0xd07d0707116ea70ca54c6,21,50),(0x8d958369e054bb6878b4,22,40),(0x1b756dca98357d70bdabee,22,47),(0x1f43cc6e2dc1c5af530,23,32),(0x1547f7d4f9f759ce4e97e,23,40),(0x93b7b7b6e8c3db7791078,23,50),(0x20201889a8eea6853872,24,40),(0x864a714ebc1c4db6acf4,25,40),(0x2261dbc809d754dafcd5e,25,41),(0xa1f2aca5e14650811eec,25,42),(0xa0a9302f566e01b999f24,26,29),(0x1227f46d6f9668e5744826,26,49),(0x1210ff9951e94646d01122,26,50),(0x86c10065416c117eef3cc,28,29),(0x13d34c543f061a439fe730,29,30),(0x1a077396832fb2005a088,29,32),(0x1cb3367664f2659c320ca,29,38),(0x3c697c26cd288159a669e,29,41),(0x11e9e5421578189938bdc,29,42),(0x291779b99c5ffdd2590e8,29,43),(0x3340421ddc24b777f780c,30,31),(0x7b30baf8855a48df43550,30,49),(0x197106a3800d7b5ac26a4,31,31),(0x29ba9f5eaa2f48a584b288,31,50),(0x182ae209c7d12ac9a1512e,33,57),(0x685afce3c709ddc4baf92,38,39),(0x24abc80a8d2fca9ffa76b,38,44),(0x343bd64c77277edc78d20,38,45),(0x139263158051d29ca6d1f,38,50),(0x26a688d4e2ff43a6ebbd,38,51),(0x13a424a901dfb04b2433,38,52),(0x277631292c15fb2b6770e,38,54),(0x480bb6b214899c2d7918e,39,43),(0x234241e7fbef01512466,40,40),(0x84343a7ce4f1d768d8ca,40,43),(0x56d6bb56a8f3523a8a3fa,40,44),(0x4381bb3dcc79be4feaffd,40,50),(0x1e9281f4fcd49972927ed,40,51),(0x37ef86c99e368093a083d,40,52),(0xdd99dfcc1d1df63863b,41,43),(0x46074fa67878ac1d9594,41,45),(0xb96fb8b88927b25a0ea12,41,49),(0x4d24957f077ca64bb1a93,41,50),(0x20bcf4485dee84d50e4a,41,52),(0x525600bf3660b47318df9,41,54),(0x7ce8c2f377de659feeb93,41,57),(0x3614a17e4beb2dc754b14,42,44),(0x2552ce14c537b960c0500,42,51),(0x2fc804c9fd9945552b64,42,54),(0x2edb86eba0968bd07d5,43,43),(0x8fd89e87b334141960a38,43,44),(0x7c0af0ca2b814d29306f0,43,45),(0x5d94be95d4c0bef9b2761,43,54),(0x3be49289bfeac82259868,43,55),(0x6557ffdf44e18d384f9b,43,57)]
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
theorem conclusion : AffineWireTree.Solves t1457 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1457

namespace W113Vega13.C08.N1458
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1458
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1458.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,18676,0x1210010000111,[.raw 2 0x1df7fd5 8 0x138020c04012c02]⟩,⟨2,22641,0x110010000211,[.raw 2 0x35f7ff5 10 0x1380201310209020606]⟩,⟨2,0x3a39c,0x110010000112,[.raw 2 0x35f7fd7 10 0x1380201390133013106]⟩,⟨2,7175,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,60355,0x1100100111200,[.raw 2 0x17df57f 10 0x12e020c040132020904]⟩,⟨2,96082,0x111011020011,[.raw 2 0x3575ff5 36 0x1fa3802ac377d337d32072b16263220461e01dc1d01961932161415780d07cf1b013102]⟩,⟨2,0x336aa,0x1000100121100,[.raw 2 0x1fdf75f 36 0x1310201fa3802ac377d337d32072b16263220461e01dc1d01961932161415780d07cf1b]⟩,⟨2,48270,0x1000100111200,[.raw 2 0x1fdf57f 23 0x131020538193405321430052c01260a1b0a19020e3713]⟩,⟨2,0x39602,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,39361,0x1001101111002,[.raw 2 0x1f5d57f 10 0x1390133013106013802]⟩,⟨2,23336,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1458.length) := [(4855,0,0),(7014,0,1),(8026,0,2),(8803,0,3),(7512,0,4),(9432,0,5),(8085,0,6),(8849,0,7),(8187,0,8),(8783,0,9),(8067,0,10),(8437,0,11),(8852,0,12),(5038,1,1),(7630,1,2),(7907,1,3),(9426,1,4),(8034,1,5),(9123,1,6),(8689,1,7),(9031,1,8),(9065,1,9),(8859,1,10),(8377,1,11),(9136,1,12),(0x2591f6,1,36),(4284,2,2),(8893,2,3),(8374,2,4),(8454,2,5),(8361,2,6),(8862,2,7),(9135,2,8),(8340,2,9),(9531,2,10),(8247,2,11),(7215,2,12),(4776,3,3),(9015,3,4),(7939,3,5),(7758,3,6),(8637,3,7),(7894,3,8),(7805,3,9),(8982,3,10),(8128,3,11),(8098,3,12),(13476,3,40),(0x9b046,3,44),(5207,4,4),(7330,4,5),(8561,4,6),(8405,4,7),(7933,4,8),(8195,4,9),(8787,4,10),(8485,4,11),(9416,4,12),(4625,5,5),(8457,5,6),(8302,5,7),(8395,5,8),(8712,5,9),(7689,5,10),(8599,5,11),(8517,5,12),(4241,6,6),(8496,6,7),(8978,6,8),(8762,6,9),(8566,6,10),(7984,6,11),(7991,6,12),(4073,7,7),(7856,7,8),(8131,7,9),(8010,7,10),(8874,7,11),(9003,7,12),(4383,8,8),(8274,8,9),(8200,8,10),(9056,8,11),(8051,8,12),(4362,9,9),(7606,9,10),(8732,9,11),(9172,9,12),(4371,10,10),(8966,10,11),(8043,10,12),(3744,11,11),(7425,11,12),(0x54667,11,52),(4839,12,12),(0x14ce05,12,44),(0x3cf4cc,12,45),(0x45aa0,12,55),(25433,13,29),(0x1d6c8,13,45),(0x57b18,20,44),(0x7838f,20,50),(81651,20,51),(0x398e3,20,55),(164,23,40),(0x8a4e1,24,54),(1010,25,40),(71919,25,51),(0x3d6ae,25,55),(0x16bb37,29,36),(16470,29,38),(0x1320b2,29,45),(0x39f85,29,51),(0x97211,29,55),(7357,34,38),(0x148a19,34,51),(0x4e568,34,54),(0x118664,35,54),(0xd1abd,36,44),(0xcfb8c,36,45),(0x77475,36,46),(0x30ee14,36,50),(31949,36,52),(0xda6d7,36,53),(0xcae60,36,55),(30484,36,56),(0x6af4a,37,39),(0x19d77,37,44),(0x10cbe6,37,50),(0x79341,37,55),(7188,38,39),(78,38,43),(59653,38,45),(29329,38,52),(8859,38,54),(0x5e8ce,39,50),(1826,40,40),(2168,40,43),(72022,40,44),(25814,40,49),(24952,40,50),(75554,40,54),(7354,43,54),(0x23f082,44,49),(0x51108,44,52),(0x1b39a2,45,45),(0xa1fee,45,47),(0xa6559,45,49),(0xf4ca0,45,50),(0x57c96,45,54),(0xdcd55,45,55),(22822,45,56),(0x2de23,46,49),(0x5174d,47,54),(0x18ae1f,49,54),(0x22e52a,49,56),(0x23ea1,50,50),(0x461c0,50,51),(0xa245d,50,54),(0xbba2e,50,55),(0x2f73a,50,56),(0x9c796,51,51),(3271,51,57),(0xb93e5,52,54),(0x10082e,52,56),(0x2f818,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1083,![2,8,24,7,-10,-6,19,-24,-19,-17,-21,40,24]),(114,![35,-38,1,0,-40,27,-7,2,-1,3,-12,3,-10]),(78211,![1,1,-3,-2,1,1,0,0,-1,2,-2,-1,4]),(807,![14,14,-32,-18,5,13,2,5,-9,22,-24,-7,40]),(1287,![21,-18,-3,40,24,-13,-24,10,-32,-15,6,-10,18])]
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
theorem conclusion : AffineWireTree.Solves t1458 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1458

namespace W113Vega13.C08.N1459
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1459
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1459.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2810d,0x1000100121100,[.raw 2 0x1fdf75f 30 0x1310203a93701fa32072b0529112601fa23461e01aa1d4615780d06d215]⟩,⟨2,0x1b309,0x1000100111200,[.raw 2 0x1fdf57f 30 0x131020a372d3414322330052e052c02261e23021d1a1b10190a0e018219]⟩,⟨2,94323,0x111011020011,[.raw 2 0x3575ff5 30 0x3a93701fa32072b0529112601fa23461e01aa1d4615780d06d215013102]⟩,⟨2,26552,0x1100100111200,[.raw 2 0x17df57f 12 0x131020b040132012f012c06]⟩,⟨2,0x2b7e2,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013802]⟩,⟨2,97094,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13802013002]⟩,⟨2,20178,0x1011011000211,[.raw 2 0x1d75ff5 26 0x7d387d32052b04210218021704153414680e020d028915012e02]⟩,⟨2,0x38299,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,28811,0x1011011020011,[.raw 2 0x1d75ff5 30 0x4f13804f1321a2b012614210a190a170a15028e1404920d0aad15012e02]⟩,⟨2,49377,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1459.length) := [(4051,0,0),(6821,0,1),(6893,0,2),(7354,0,3),(7242,0,4),(7801,0,5),(7623,0,6),(7610,0,7),(7569,0,8),(7565,0,9),(6884,0,10),(7326,0,11),(7313,0,12),(3740,1,1),(7330,1,2),(7299,1,3),(7171,1,4),(7434,1,5),(7448,1,6),(7679,1,7),(7612,1,8),(7496,1,9),(7723,1,10),(7277,1,11),(7226,1,12),(4057,2,2),(7705,2,3),(6677,2,4),(7478,2,5),(7304,2,6),(7429,2,7),(7408,2,8),(7606,2,9),(7389,2,10),(7643,2,11),(7256,2,12),(3772,3,3),(7442,3,4),(7249,3,5),(7161,3,6),(7258,3,7),(7243,3,8),(7377,3,9),(7432,3,10),(7420,3,11),(7207,3,12),(3965,4,4),(7263,4,5),(7359,4,6),(7578,4,7),(7500,4,8),(7408,4,9),(7910,4,10),(7330,4,11),(7417,4,12),(3721,5,5),(7482,5,6),(7221,5,7),(7274,5,8),(7302,5,9),(6971,5,10),(7397,5,11),(7463,5,12),(3681,6,6),(7467,6,7),(7443,6,8),(7321,6,9),(7201,6,10),(7111,6,11),(7214,6,12),(3506,7,7),(7124,7,8),(7068,7,9),(7144,7,10),(7510,7,11),(7785,7,12),(3603,8,8),(7217,8,9),(7182,8,10),(7434,8,11),(7662,8,12),(3595,9,9),(7102,9,10),(7490,9,11),(7543,9,12),(3941,10,10),(7466,10,11),(7693,10,12),(3562,11,11),(6863,11,12),(0x6846c,11,54),(3295,12,12),(0x2946d9,12,35),(0x3f2ad,12,56),(86691,13,51),(0x3853d,16,50),(0x449fe,16,55),(0x18adf,20,45),(0x2eecf,20,55),(0x68664,22,55),(20216,24,45),(0x1abe5,25,55),(0x6c701,29,36),(0xad333,29,45),(0x1ffa8,29,50),(0x39703,29,51),(0x40d8e,29,54),(0x1b354,29,55),(0x879fd,32,36),(0xdba02,34,36),(0x18940e,34,37),(58460,34,38),(0x4528b,34,54),(0x958cc,35,47),(0x227419,35,49),(0xd3367,35,52),(0x10f16d,35,56),(0x1a950,36,38),(0x1101bb,36,39),(35371,36,43),(0x106f18,36,44),(0x94c4d,36,45),(8242,36,46),(0x136bfe,36,50),(0x1fa65e,36,52),(0x17f520,36,55),(0x17f81c,37,50),(0x9cfc7,37,51),(46457,37,52),(0xc9231,37,54),(22178,38,45),(5776,38,50),(6962,38,51),(31283,38,52),(0x15a3b1,39,50),(1364,40,43),(30001,40,44),(14230,40,45),(10109,40,46),(719,40,52),(14995,40,55),(39676,40,56),(16797,41,55),(22150,43,51),(7196,43,54),(20190,43,55),(16799,44,47),(0x817b2,44,52),(0x18777e,45,45),(0xe21a9,45,47),(6170,45,49),(0x956bc,45,51),(0x52c96,45,55),(0x47839,45,56),(68674,46,54),(0xd8d78,47,50),(0x52eb2,47,54),(0x41e89,47,55),(0x4a10c,49,49),(0x19cfb1,49,54),(0x30ddb,50,50),(0x613b8,50,52),(0xb0c36,50,55),(33513,51,55),(28464,52,54),(0x37718,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1035,![36,-12,10,-4,-29,20,10,0,2,7,-40,0,-5]),(1204,![6,15,4,2,6,-9,9,-25,-17,-15,-14,22,40]),(74830,![2,-2,-1,4,-1,0,1,0,-1,-1,2,-2,1]),(2187,![15,9,-40,-25,13,5,19,9,9,-5,0,-14,9]),(55681,![1,-4,-1,1,3,1,-2,-1,2,-3,-1,2,-1]),(0x1f29b,![2,1,2,-1,-1,-1,-2,3,-1,-4,1,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t1459 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1459

namespace W113Vega13.C08.N1461
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1461
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1461.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3ba13a7b6c08dcc8781afc,0x1000100121100,[.raw 2 0x1fdf75f 21 0x1310205330532052e0a23041d0218040d0a070f11]⟩,⟨2,0x29beac522db17ceeca877c,0x100100111200,[.raw 2 0x37df57f 30 0x12e0201b4383737373401eb327d2f052606213217061532141c0e02f717]⟩,⟨2,0x730f000f7710a33b513bee,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0xa5eace78a0627eb32e330,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013802]⟩,⟨2,0xf859cbdca644ee0743a22,0x111011020011,[.raw 2 0x3575ff5 21 0x5330532052e0a23041d0218040d0a070f11013102]⟩,⟨2,0x14a5ada57cfdd0bb066ac6,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x14d9ce96a17c71776e38d6,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013802]⟩,⟨2,0x2e0cdac069c830bbabd044,0x110011000211,[.raw 2 0x35f5ff5 23 0x130021438143714341431142c012b10180a1402114113]⟩,⟨2,0xce20efc82b851d72f11de,0x1010012000111,[.raw 2 0x1df7fd5 8 0x132020c04012c02]⟩,⟨2,0x1803bb9c72c85f0abb4898,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0xf4cca84d35bb64a43a7b2,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x242a30756adbe821bfaca4,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1461.length) := [(0x20ad3f74cae36c101f0462,13,49),(0x1eb1f1b7d2850c1175de30,13,56),(0xc456ad499fe5b21bca48a,14,43),(0x4bd9980751ce9bad1834a8,14,45),(0x42b44d8080f3cc8c7d50e0,15,36),(0x1d338b85e16e8cfd1208e,15,43),(0x3b6b4d88311c5e3ff04634,15,49),(0xa337ecbdc9ec2d7ab59bc,16,31),(0x730ca2f6edbe5a9b92ee90,16,36),(0x7375c55e73c4ddadc1ec8,16,43),(0x5412437e8aa96e2a8f919e,16,45),(0xa07e05c7221a72567b3ae,16,49),(0x91bf63f6c0c240ca0b380,16,52),(0x5b88a2e1424b56b221f486,16,56),(0xadfa82b374db685dce286e,18,44),(0x2063a80ba77d39f580c52e,18,46),(0x3d28196e25d98f11aad98,20,20),(0x90440b56c895a53b145e4,20,23),(0x242012c93744028cace480,20,24),(0x9aa49a1a30d29f2e0d3832,20,47),(0x158cabee16cd446033571a,20,51),(0x390aa74e5fab4ccfa9d624,20,52),(0x1ad7e5ac6892300abed2f0,21,51),(0x2b2e3a39e83b9b64dbd1f2,21,54),(0x552b33842dab107349f9e6,22,50),(0x3c06bd382548d6bf4bbb6c,22,54),(0x244ccbe745c1261dc62794,23,25),(0x57474000f4fdcd72c3b24,23,44),(0x6333ed4f03287b0129939a,23,52),(0x45c7b5a6d434801b4ae80,24,40),(0x3599e859bd6dded3f1e70,24,43),(0x55d075f3a25b064034613c,24,49),(0x2ccdf2ea9f26b41834a282,24,55),(0x3e3c7890f400ac9657434,25,25),(0x14c2d37fd55d8595184a66,25,44),(0x19264ffaa851e5b6322d08,26,54),(0x4643a6434f122878372c22,27,55),(0xb5c2d93b1d95d3da9aa116,28,50),(0x275a63dc7de6d75f4a409a,29,56),(0xab7a122806f789d0465754,30,36),(0x5ce68f7bc84823a6c18bc,30,50),(0xb01b83bcc5fbe8618580,31,43),(0x9b972d6a6201af77da282,31,45),(0x55c707a64cdb30b2656b72,31,46),(0x440ed05ae152415212de06,31,50),(0xa0239f383fd6d7d08cc6b6,31,51),(0x48d65c5f3ed0dde13f2baa,31,52),(0x2e8a7706a7a9b009736ba8,32,36),(0x1bcd2435bc3171f8840392,32,46),(0x20b9d9a571729a9c031686,33,51),(0xb574101478d83ddb09b10,33,52),(0xa7fe1e691a11552865c3a,34,40),(0x347981c0882ce884ab8da0,34,55),(0x1bd0a0bb623f08e384a41a,36,42),(0x126c2492d2f22c7ea48012,36,43),(0xa621f30f570861307799b,38,51),(0x4c6c2233c37d125322dd,38,52),(0x1279e6f5b828c5545b223d,39,40),(0x451e6148cee26ec32bac,40,40),(0x1a4ee266a6d70a8404887,40,43),(0x6dab180ab9ab1d3f6aa1b,40,50),(0x4cef253c50c76ae779966,40,51),(0x3e401d930c306225337b9,40,52),(0x1a1d3f96603f87dee9f530,41,51),(0xfc8ec88bee6d1b13ba5d,41,54),(0x262c345785172d2450e3,42,43),(0x573c00f5b2544c7f4ebfe,42,44),(0xdafcef263a421c885d2b4,42,50),(0xacf4392d6f31ef28fb78c,42,54),(0x166a17b1b4ca8ca71aa43,42,55),(0x73fbf312272344ada6e5,43,43),(0x32e07f09bc5457dc5d071,43,46),(0x15e614ec3dcf86d364622,43,54),(0x284b07453dbc4603fcfe92,43,56),(0xdb112ac12fa7a8edf168d2,45,47),(0xc14f1cb659f08a8cbc8721,45,52),(0x631bb5e45a8ff1d65c9105,46,46),(0x3a36e8bbad6508ff32967f,52,55),(0x289bbc1f82950cd64e9117,53,55),(0x2d4fbfec5ff4c50e7b31c5,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1461 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1461

namespace W113Vega13.C08.N1465
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1465
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1465.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x244f4598cd0acaddfdc7f4,0x110010000211,[.raw 2 0x35f7ff5 23 0x13b020f3705340a320531061d061908180a1132032313]⟩,⟨2,0xd9eae0b097a4dfa6e8941e,0x110010000112,[.raw 2 0x35f7fd7 21 0x13b02053705340531021d0219041702120a030f11]⟩,⟨2,0x2b7c0e2a9398e0898d2040,0x100100111200,[.raw 2 0x37df57f 8 0x12e02012f020604]⟩,⟨2,0x3808a26d266cf393405294,0x111011020011,[.raw 2 0x3575ff5 28 0x7d397d33032b03260a1e1e1d1e1c1e1b0a1a3219280d02de17013102]⟩,⟨2,0xfd0c0de9e07ba488d3376a,0x1000100121100,[.raw 2 0x1fdf75f 28 0x131027d397d33032b03260a1e1e1d1e1c1e1b0a1a3219280d02de17]⟩,⟨2,0x243f9fc6061f40fa34b938,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13b020c04012c02]⟩,⟨2,0x523961f3eeff7c3362f05a,0x210010000111,[.raw 2 0x3df7fd5 8 0x13b02012c020c04]⟩,⟨2,0x269427dca0378f78d85ce,0x100101111200,[.raw 2 0x37dd57f 8 0x12e020604012f02]⟩,⟨2,0x5fbc05787609281e5f28a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x253928a5de1bba01c8e038,0x1100100111200,[.raw 2 0x17df57f 12 0x12e020c040132012f012c06]⟩,⟨2,0xfa1aadac03c89bf351d4,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12f020604012e02]⟩,⟨2,0x23c4b7b93595a6d7a37382,0x101102111000,[.raw 2 0x375f57f 8 0x12c020132020c04]⟩,⟨2,0xff0bc5c47575c5531b30ca,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1465.length) := [(0xebd3827bd29ccdeb46a14,3,40),(0x43ec9ab3b63d909f950d6a,3,41),(0x1701344e9ece3fb72b4360,13,25),(0x316cdde99b98aff4cd7c310,13,45),(0x136d12481f445463a4b4e2,14,53),(0x16b3a03230440396783502,14,59),(0x288f0d0b785784407e41e,16,51),(0xb3d563bc2172e1942efb68,16,52),(0x2f661de36e8bb68391c8ee,17,46),(0x60f80018bb5511c67f7b28,17,53),(0x5fd978205c79732925bed2,17,55),(0x2c5ad1fc76ed3e95cce7e0,18,18),(0xd4683a55343cfb89a8dde8,18,44),(0x34071e09d1085734a49ee,18,46),(0x10cdde22f80633fbb09a5c0,20,25),(0x3b75dba2997efb62a02986,20,44),(0x98079a8ff8243d33757824,20,45),(0x4c46021d95ab53829c1fbc,20,50),(0x138eb67b5d56ea135e28b02,20,51),(0xe49c584063ff5bebcf3c98,20,56),(0x1e813d27139ae18f280294,20,57),(0x1cd61c15f9abfcc46c732ec,20,58),(0x200f2b583269dca32843de,21,51),(0xe4262ba706834750b310c4,21,58),(0x30cce15540db08bb205f62,22,45),(0x177ae34b6f060485631e00,23,25),(0x5262945b42204c1a8631d0,23,45),(0x1865c90e834c7deb337c9e,23,56),(0xc67224229a37d159b2be8,24,29),(0xa5deffdc89507bb9c2a824,24,56),(0x1447f9d39976e91cb7d8f8,25,25),(0x8c182e234ae69ab8d00d84,25,29),(0xc2630d5812bc0e47de1ba,25,40),(0xed9ca471f7cb3ff18d720,25,43),(0xc2204eb61c95e887120eb2,25,54),(0x75b9eed3e07a5cf2adec1e,26,58),(0x223d72648ca22ff2b0e6ea,27,55),(0x2698e0615f21852718ae74,28,49),(0x1b416ce0b10fd2e200ba48,28,55),(0x2506944d18c59e8ce973a0,29,29),(0x160e5164d5c3010405c472,29,40),(0xfc843f499ae531babb7ef4,29,44),(0x7028518882dbd339bb6484,29,56),(0x1adb49d786a8227595b217e,29,57),(0xa0b1f0c285cf75a6160cc0,29,58),(0x90882a10dbd1b1a55e77ae,30,50),(0x126bedb0256737fad66016,30,51),(0x2817f5b829749e8ffbb0c6,30,58),(0x15c002561e38ba6d69bd676,32,49),(0x18e50b24517e0b2021f92a6,33,45),(0x78850535d935d095b13886,33,51),(0x1dffe8d293dd33142ac7162,33,58),(0x14474d460d35d8efe37a2a,36,43),(0x1b25ab8f4cfaf36116c723,38,45),(0x1b41b16969a546383dd38,38,49),(0x22b23e409cb41dca1742b0,38,54),(0x19a695e6254bb0db4603f,38,55),(0x9e6241528d00ee733ef60,38,58),(0x48597b21755c0673400cc,40,43),(0x31a86500ceaf25dd2bd8ef,40,44),(0x6f19c314c80854b923f66,40,50),(0x3cf8536dc5728c993f06fc,40,51),(0x52a1dafe231359efc15ff,40,56),(0x5239a1a9cb48caa4667b,41,49),(0x24caa6438ae49fcadd08e9,41,50),(0x1d2d474e4499a72af44f9f,41,54),(0x1af979e73b2d16141da305,42,54),(0x72b480031d530e3223a72,43,45),(0x30e3a32aba3b5e75db7d19,43,54),(0x1ae20fa2587f5ce46d4472,43,58),(0xddedaf3e6b07175ed9bd8a,44,55),(0x28e2cb9cdac1897b2ee72cd,45,45),(0x73867e967b1eeea0aca93,45,51),(0x15114d586dab3cfaefdf98d,46,49),(0x3aed0b68979c41938393120,49,53),(0x6ed8df673820a034f384cb,51,55),(0x119f00ac8c4aabaf0834c5,52,55),(0x7ae2a40f45e9d791749e89,53,55),(0x3843645b66a5551bf0e2f15,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1465 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1465

namespace W113Vega13.C08.N1466
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1466
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1466.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xd51a15dc0cfa6a48db776e0c,0x1000100121100,[.raw 2 0x1fdf75f 28 0x131027d397d33032b03260a1e1e1d1e1c1e1b0a1a3219280d02de17]⟩,⟨2,0x10c97915eeedea68ef8d1f6e2,0x1100100111200,[.raw 2 0x17df57f 12 0x12e020c040132012f012c06]⟩,⟨2,0xcc68069f8ac0c2894d52f5b6,0x1000100111200,[.raw 2 0x1fdf57f 33 0x131021939193501af3419334b327d30322c022b072664236e1b3c19280e048d1b]⟩,⟨2,0x15f72f3563c9e9058db308ef2,0x110210001110,[.raw 2 0x35f7f57 11 0x13a02193b012b012a1907]⟩,⟨2,0xd7d8de486efede90246adb90,0x100100121100,[.raw 2 0x37df75f 30 0x12e0204f13b04f1321a2b012614210a190a170a15028e1404920d0aad15]⟩,⟨2,0x65b9dc7fb3fd1e710036a2e2,0x101102111000,[.raw 2 0x375f57f 8 0x12c020132020c04]⟩,⟨2,0x253a2c7949007af0c42d543c,0x1001101211000,[.raw 2 0x1f5dd7f 8 0x13b020130022204]⟩,⟨2,0x3f23f8b3304257923ecb021a,0x1001201111000,[.raw 2 0x1f7d57f 11 0x13b02193a012b012a1907]⟩,⟨2,0x57dec4cf98f8379647b9b3da,0x110010200111,[.raw 2 0x35f7fd5 8 0x130022204013b02]⟩,⟨2,0x115fa75268906b96cf29e8144,0x110110001210,[.raw 2 0x35d7f77 25 0x13a02053b0f370a35053405320a2c012b02190218040e0f15]⟩,⟨2,0x1b95a93f52814465b790823b6,0x110012000111,[.raw 2 0x35f7fd5 6 0x13002013b02]⟩,⟨2,0x317b2a19784ef0585d297202,0x101111200,[.raw 2 0x3fdd57f 12 0x13b0132012e06012f020b04]⟩,⟨2,0x43cf76bcea2b00b9526978e2,0x1011011000211,[.raw 2 0x1d75ff5 26 0x7d3b7d32052b04210218021704153414680e020d028915012e02]⟩,⟨2,0x17fde6f1b1cdd76f1a6d78122,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0xd8b5835b1a59b95109c23608,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xb032094bc44c4d407dd9e29a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x36db71e97307d8c5ebf413ee,0x1001001110201,[.raw 2 0x1f7d5fd 25 0x53b0f370a35053405320a2c012b02190218040e0f15013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1466.length) := [(0x6b4397f4aad710183a718bfce,13,45),(0x41a3de7228c322ece31f1c14,13,51),(0x12b8d7968f6f64a6b4476678,13,53),(0x49898b3624ce03fcd0d45a8c,14,14),(0x2e460d60e858c1fb1334a7f8,14,52),(0x59fed17f5b80ee868fa7378c,14,53),(0x38970e32cd118be1a23a346a,14,58),(0x4b42a4d7b3d01179a9bfdd90,15,45),(0x4c141cf11217810b0114ee3c,16,43),(0x39dd979c4f485c5f8a96ff2c,16,45),(0x30109550b08486a9f978b1294,16,57),(0x146b5cb2c9499943123023d0,17,18),(0x814b156afbc71fd078c57d30,17,49),(0x1de478338b2bac056acccb3ac,18,18),(0x1a95f9ff15369164d91fb1e8e,18,46),(0xd867c1b46f5c54d8001aec62,18,52),(0x2a6111459784b9b40910fd0c2,18,55),(0x5ef2f702d6e8662878ea32f30,20,35),(0x67a8d41c087ad939403ad1e28,20,45),(0x2cf76d2494150d12c471e0092,20,56),(0x19f0cefc924e05cd38a7c6098,20,57),(0x338da5747e047e87dc4b3f8a,22,47),(0x14e7f1971243b0b8c18fce3c0,22,58),(0x2480913ecdf4c8f7d90b098d0,23,56),(0x7ac24111f6ed9a3507ce944c,23,57),(0x21e504780a6454d0f62556a6c,24,35),(0xef4792b81b9048b14d7b064,24,52),(0x7892b89849b1ea62e6045cb4,25,25),(0xc94ca81bc1f1ad10ebc348a8,25,29),(0x21a8532b5cbccd377765ebc7e,25,50),(0x1ac0e1cf0da1e4d6face28d0,26,43),(0x201ed7ea2edbb6d3a68b2de70,26,45),(0x108deb0a0146f61280bb30078,27,50),(0x426829600d71bbd0db3060f4,29,35),(0x8e652f5521d227638a551d2,29,40),(0xf796b41e8a141f1b1dd087a,29,41),(0xa46d4a3edc0971bcee0ce34a,29,44),(0x1da6a1daa188f29994e7a8b6,30,43),(0x28387449161931a87769887cc,30,55),(0x57e2cb2134f470e433518c9c2,30,58),(0x1550ec9dc780b822d540efc80,31,50),(0x24401ce0ff0b0617e7f5594b8,31,52),(0xa72a6d863649f983a7f31fa,31,57),(0x58ca9af6f090c0d599d7b426,31,58),(0x2ac5eedc9ec7f3c3bc6fb4e82,32,49),(0x6e93c8a60c8a1514770a732,32,54),(0xdfae8c7e8f210c8f6aa5a578,33,52),(0x4b56fac81261822d5f93e7948,33,57),(0xb36927ced3e846f8d91494,38,40),(0x215b02eed34127099a47e3f,38,51),(0x2e214e6fb32f9f96dd999f45,38,52),(0x4f73920759085ad1cb7576ea,38,54),(0xd5fe2d2e22512dbdb420007,40,43),(0x3897f00c340b416389149abc,40,44),(0x9fc46550c9bad3cc4bc13ffb,40,50),(0x804608886dfc50e163c4e53f,40,51),(0x3ce569a08116568fc4eef93a,40,52),(0x3ee9565470467374d3bb7e35,40,58),(0xc654411bbb2a7fb747108b83,40,59),(0x38ca8fc4f8eb553a5ae8e6a,41,50),(0x6a7bb9a150c54c14ca66049,41,51),(0x1da8b14751a3a9ef99f4a759,41,56),(0x1dcb70e0558c35c914bf2dac,41,59),(0x519af60b3fd36225458995fe,42,50),(0x501a5b22fad3de6fef84dfe7,42,52),(0x20a2165cc0fc7f4b0a84886c,42,58),(0x1a7ee80b5b86bd0804e5eca,43,43),(0x2779e4b607b6e47e5ad055bd,43,45),(0x857e666adc8d5d03e548bdb,43,51),(0x14b38e716ebbb93147ac6e1b,43,57),(0x16dedac288efe11f3c994de4,43,58),(0x2e7e1d0bf2dd4aef755f9600f,44,55),(0x18bd8d3cf595331de036c34a,49,53),(0x43a865956f57fd070e3723314,50,56),(0x32bf79e29e3d46398697bbe1e,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1466 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1466

namespace W113Vega13.C08.N1467
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1467
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1467.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x207097b4fe250ca19925402,0x110110001112,[.raw 2 0x35d7f57 33 0x3239193864367d343233192f032b032801fa24141f141b0a18640b01e11b013a02]⟩,⟨2,0xfdd47bbb8e5dcf2c9a001e,0x1000100121100,[.raw 2 0x1fdf75f 28 0x131027d397d33032b03260a1e1e1d1e1c1e1b0a1a3219280d02de17]⟩,⟨2,0x2c1a0347c17540d50a4f154,0x1000100111200,[.raw 2 0x1fdf57f 33 0x131021939193501af3419334b327d30322c022b072664236e1b3c19280e048d1b]⟩,⟨2,0x29cc63cdcce60aa4e16b588,0x10110201100,[.raw 2 0x3dd7f5f 10 0x13802013a020b020106]⟩,⟨2,0x175ee9040f0094d774ffd2c,0x111011020011,[.raw 2 0x3575ff5 28 0x7d397d33032b03260a1e1e1d1e1c1e1b0a1a3219280d02de17013102]⟩,⟨2,0x12e0456d21be8668a0fa518,0x1100100111200,[.raw 2 0x17df57f 12 0x12e020c040132012f012c06]⟩,⟨2,0x513da636f608da2cefa166,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x1258e58e2e57a11781bdc6,0x1010210000111,[.raw 2 0x1df7fd5 8 0x12f022404012c02]⟩,⟨2,0x53516efbd755bc72a7d7ba,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12f020604012e02]⟩,⟨2,0x1c39f3ebb8b18b6c068672,0x1000100110102,[.raw 2 0x1fdf5df 11 0x1931012b012a1907013302]⟩,⟨2,0x2aff1aa052074cfa3f7d40,0x101102111000,[.raw 2 0x375f57f 8 0x12c020132020c04]⟩,⟨2,0x8febc9a99f9305909ab75a,0x1010012000111,[.raw 2 0x1df7fd5 8 0x132020c04012c02]⟩,⟨2,0xc70d2ddeac4cd6d6d424f2,0x1001001210001,[.raw 2 0x1f7ddfd 39 0x13a027d394b3801fa3501fa3401c83304bf2e0a2b1229072805ee2701c81e641b0298100eec1b]⟩,⟨2,0x22ecbd5c832c5c9e16226c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x5fd27dd54b09e2f1d7e4e4,0x1000110201110,[.raw 2 0x1fd7f57 39 0x1360204bf3a02933901af380293347d30192e01962c012b082a122804a6233c20018c1d06871b]⟩,⟨2,0x5f346f312fd1229774f42a,0x111001210001,[.raw 2 0x357ddfd 39 0x4bf3a02933901af380293347d30192e01962c012b082a122804a6233c20018c1d06871b013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1467.length) := [(0x50f0e89bd77f979709663c8,3,15),(0x2d32fa2d87af392149a9b66,3,38),(0xdf2cfc69b9179d2ea2dce4,3,40),(0x104ce2b7cf2d75e97567ca,3,42),(0xe76e7e8ea10b3498a8ba6a,3,43),(0xaaf59518f4cb3483df5130,12,43),(0x2e9c8c0d772ef54b2b41be,13,43),(0x50b31adcdbc64ec4a355240,13,45),(0xe1285ac3c6492ef6d0246c,14,45),(0x23f079fbaa3fe9d765748b6,14,52),(0x15aae943a83dca5b6843f6a,14,54),(0x13e0031173a4d12eb03df88,14,55),(0xf8c29997f7f3f212fa2b74,14,58),(0x319c0c625b32e807c0bb3bc,15,49),(0x2e054bea105a693ef0fce06,16,52),(0x282cead8980a7daf9f0a294,16,57),(0x1404772e6388374888134,17,18),(0x203a79af63a1fd86f2c4400,17,52),(0x2b0ff3044bf7cfaba76f34,17,54),(0x773707ab81d21311c42dc,18,18),(0x3b4e9e745b4880c51291cc4,18,44),(0x11f8ae2a8c892de5f9d4b6,18,46),(0x1d0af911d45f7e93ae67b7a,18,58),(0x84dcee8f29ba20a3c76280,19,44),(0x1ce4ab0ee4f1748fb66803c,20,50),(0x321c30f0e173ef5846d09c8,20,51),(0x51a4fdb2d8ebd4b64fca6ca,20,56),(0x50c482be18bf75153a8d7a,21,51),(0x7b6dd523fc74f3f741c816,21,54),(0x333cc655c7b9f20ec3f452a,23,52),(0xef4e7730876b76e92bfd20,24,29),(0x1a5d584147246ec88efdf2e,24,52),(0x14297f89b6ea3c3d49a14a,24,55),(0x18d67c1b6c47c3a68246574,24,56),(0x12d5f2c674e6c4411b2c510,25,25),(0x63141a74436ee8466bd744,25,58),(0x96c295a94a1af259e101e2,26,52),(0x6252751a1133fc562640888,26,54),(0x28669f0d740f7cf1008de28,27,55),(0x1b03349689b2ed6046b9d20,29,29),(0x108dedca159a6ea00db22ec,29,31),(0xc9b131b4433e6e6b6a57e,29,43),(0x13fd51de415100cc08e3942,29,44),(0x62de6e3ff459e5dc17e3348,29,46),(0x56d3689b17569bd2c66e34a,29,56),(0x349dfc6a96138842723929a,31,50),(0x17c25284587fdfbd9ee5f00,31,51),(0x9abff4ca064e9f494823f24,31,52),(0xdab5fafae997f4a1474318,31,55),(0xcf121522beb9b8228614a58,32,36),(0x133eb8a2d7155b1cd1437aa,32,54),(0x15040ec586397e6208bd99e,33,51),(0x14306325420570679e0bd8a,33,52),(0x3a757cbbc59b748fdebfeba,33,54),(0x3991b864087bd12470df80,36,38),(0x3eafd85194a079760b6f66,38,45),(0x2185fd603359e09e4fd925,38,51),(0x2da9c01b9592b45aaecbe6,38,55),(0x3c7feab5dd279c58f59eb,38,56),(0xaa14c6119b1e1c59992ed,40,43),(0x10420c2f9467373523596f,40,44),(0x929fcbf87efe37f831b4b6,40,50),(0x3e167b86c486ad53f76127,40,51),(0x278d9da2bd2374314fb994,40,55),(0x24678e29b3835c0267a88f,40,56),(0x49fad751ab83c0b15bfb1c,40,57),(0x43cff0bcb6cbe38193aaaf,41,49),(0xa469ec2bffc3364965881c,41,51),(0x11721e93dce11e45b980f,42,52),(0x2870e7208d4313b7fad6d3,42,58),(0x3f8d900516a68c5eb22e1a,43,45),(0x364718a7f68341d84c19eb,43,49),(0x13346afad201f48c9cc5b68,45,57),(0x10234f3b38799845cc1e6b25,46,49),(0x14ac149c9c59fd2cdf1a51,47,50),(0xa05cf5b0d8f50656d7d55b0,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1467 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1467

namespace W113Vega13.C08.N1468
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1468
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1468.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1511470ee73ca73be490102,0x1000100121100,[.raw 2 0x1fdf75f 25 0x131021938193519331932192e012b0126141d0a19140d4b15]⟩,⟨2,0x27f7a11ee55586744ad3b8,0x1000100111200,[.raw 2 0x1fdf57f 25 0x13102193519343232192c012b012632231e1b0a0e0a0d7d15]⟩,⟨2,0x394995fa29d459c4148578,0x111011020011,[.raw 2 0x3575ff5 25 0x1938193519331932192e012b0126141d0a19140d4b15013102]⟩,⟨2,0x5bd6c2cce789dfc2c4a9a2,0x100100111200,[.raw 2 0x37df57f 17 0x12e0205390f320a2f02140411040d140d]⟩,⟨2,0x209d22f4d332c99882e514,0x111011000211,[.raw 2 0x3575ff5 25 0x193519343232192c012b012632231e1b0a0e0a0d7d15013102]⟩,⟨2,0x342cf1564ffd15346a81b6,0x1011011000211,[.raw 2 0x1d75ff5 17 0x5390f320a2f02140411040d140d012e02]⟩,⟨2,0x99d0bb7029a4e193e2c370,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x50070fe4d8f6c68b1ee16,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x1181764f68068c87c1f87e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1468.length) := [(0xf37ee92cf2fd7016dd3060,12,35),(0x1f3053fbc18ba40dc6762,13,43),(0x20d8a0ae055d9a909bb45d4,13,45),(0x889558b2694db11d64f3c6,13,51),(0x1b27f60593971fd0c9e4b56,14,46),(0x147c97432a2c1a7f9903044,14,57),(0x64c65d102d936f4c887a56,16,46),(0x16e99b152784b77ed8fff30,16,50),(0x1989fd8e3ab6c758c3b06ea,17,57),(0xf715c720f11e9b9da79ff2,20,51),(0x1004e3ca32cd09a608afe2c,22,54),(0x28cf13e6b00e4d15709938,23,56),(0xdb21d0ab7d15376d9b0e14,24,35),(0x74d6d1fcaf39948eb84ea,24,43),(0x1411502ae333de791cae986,24,54),(0xac7279adaaba14713c8fda,24,56),(0xe974b8638b2d501a81a0f4,24,57),(0x286cd3b39f174c0f438bbc,25,25),(0x8067763405c3b23f961408,25,29),(0x114387cd3123e5d3803fba0,25,36),(0x36109113397952603e1a2,25,40),(0x55638b582c1a011968680,25,43),(0x5c3408a340251afd692c24,25,54),(0xb2464b9881cbfa650cb4fa,25,56),(0xb874741b7a6b85521c000,26,54),(0x14834b4b32c2561f5ddacd2,27,54),(0x11e0ea27e267b978faccd3c,28,54),(0x8297311d531bd0a7fcc98,29,29),(0x1baf732f86ff3a0439fd884,29,36),(0x9717a0a31d9cee32a7382,29,43),(0x1b4fa43a005caf5a41532c8,29,44),(0x27abc63a6b70858deed26c,29,50),(0xaf2da7df72250adf9fc7ee,29,51),(0x2630dd7104bc10394338818,29,56),(0x74bab9470d7a2dc8c9aed4,30,36),(0xe0f623d89f74bfe84b1938,31,46),(0x16211610e9f1558a62a520,31,50),(0x832c229cd198bd4c0a5d1a,31,52),(0xe813e0ab3ab96ada9b02f0,32,36),(0xeac44af6d6931917c806fa,33,45),(0xb96943e40ee940dac5572a,33,51),(0x15e685f5c25cbfe136a97e,35,40),(0x2ac2fc99bf1143e01f2e206,35,49),(0x2969f79dfbcb62c624ae41a,35,57),(0x2ee19b568e2839b0df217a,36,43),(0xd160642f3358fa66cae0a6,36,44),(0x1266dcf517fad22c8e3b9d,37,43),(0x73f75278949fc3b8b0167,38,45),(0x251885f000b455ddbcd40,38,46),(0x6b6b5cb02427b417d0d59,38,51),(0x3afe4afcf209c7556d86e,38,54),(0x1d60b65fcb5bdcdbb064e5,38,57),(0xa3de06d2805cf0fba91abc,39,51),(0x191296fe8a8d02f273b25,40,43),(0xbecd387b50300dc667860,40,44),(0x2ae07e23da6b8fd38dd9b5,40,46),(0x3d177eca75c1331ed3d9f9,40,51),(0x2a0c016b5cac38b4bde0a0,41,51),(0xde36a59ba8995283af014,41,54),(0x1cf1f8536369cbb6c99f1,42,54),(0x7c459228bb3927b84eb3,43,43),(0x87c07efe606f4060f4ab6,43,47),(0x18c698930f45b21eb8855f,43,51),(0x2422732b35af5b1357af7a,43,57),(0x10449e8f3040a75776ec0f0,44,56),(0x32bf6162ccf48b8d3ae9357,45,45),(0x1b5eab4ea0be0ba0eae5727,45,49),(0xac61328248c22c230ff92d2,46,49),(0xd8f190154f126edfac75e0,49,52),(0xb04998fb1782b9f4d945f,50,50),(0x2a9dd2a6136b2118b71c826,50,52),(0x1b301cda8939de458445ec2,50,55),(0xfe20719b6c7665aeed8109,50,56),(0x67ebc28e16ab0d210f95f0d,50,57),(0x38a7664f1da4d8725ce75a,52,52),(0x13aace492176886b858a25,52,54),(0x3198ee37e469e58c3f63bb,52,55),(0x14d8ffafdbb51e4f842e65b,52,57),(0x4161aa00a1431345a7bf22,53,53),(0x20ac7bc41451029ba378ab0,53,57),(0x692d62c38ee7b465aee145,55,57),(0x376d442374851df2dd4477f,56,56),(0x13beebce51e3d86e64cbb2a,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1468 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1468

namespace W113Vega13.C08.N1470
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1470
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1470.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1d8daa486cb173e3620,0x1000100111200,[.raw 2 0x1fdf57f 23 0x13102053405320530052c0a23041b0218020e020d1413]⟩,⟨2,0x84220d4c77b56a3506,0x10012000111,[.raw 2 0x3df7fd5 8 0x13202012c020c04]⟩,⟨2,0x15e0091a4d5e494f090,0x1010012000111,[.raw 2 0x1df7fd5 8 0x132020c04012c02]⟩,⟨2,0x152e0671631d1b46e04,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02012f02]⟩,⟨2,0x144f950869eb803b866,0x1101102111000,[.raw 2 0x175f57f 8 0x12c020c04013202]⟩,⟨2,0x1f211a4348a331ae910,0x1000100121100,[.raw 2 0x1fdf75f 29 0x13102193605340a330532052c012b01261e23081d041b0a19080d3219]⟩,⟨2,0xf487d6bdca2b2d13b4,0x10011000211,[.raw 2 0x3df5ff5 23 0x132020a340a31052e0525041802130211020d0a0b1413]⟩,⟨2,0xc11d231073c0f3e954,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x2df4003db5638e99e9c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x12f02012c02]⟩,⟨2,0x6737db6198907ae6090,0x120110001110,[.raw 2 0x37d7f57 12 0x1360201350223020c020908]⟩,⟨2,0x13565981b31f7c78b8a,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x5beaf08b12426060cc,0x1011011020011,[.raw 2 0x1d75ff5 25 0xf3505340a330a320f3106190218061402110e0d2315012e02]⟩,⟨2,0x3f7e522418efec8e88c,0x100100121100,[.raw 2 0x37df75f 25 0x12e020f3505340a330a320f3106190218061402110e0d2315]⟩,⟨2,0x2c575c1d16ec71891ba,0x121101010001,[.raw 2 0x375ddfd 25 0x32351934192e192c012b01281925141d0a18140e6415012d02]⟩,⟨2,0x7bf62950889f431576,0x1020010101110,[.raw 2 0x1ff7757 25 0x12d0232351934192e192c012b01281925141d0a18140e6415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1470.length) := [(0xa61354015bf9eb5ebf0,1,13),(0x5ecbe6ee4e68cc5a57c,3,14),(0x1ccad4ae6ff3666aee4,3,35),(0x43de530062e0a96c5dc,3,40),(0x27f7b75d86f227f12c,3,42),(0xd6ea2a75d02cc1486dc,12,13),(0x8e8907430796fbf4e6,12,43),(0x1db9a90ba52cefcb3eee,12,48),(0x3da8c3ecb574ea830ac,13,25),(0x41029344d5dbcfa1a58,13,36),(0x1c44d76ae4a774742a,13,43),(0x120167928bf1b7be55e,14,45),(0x60d23286eb8ff1a619a,14,49),(0x5647f989d28f34520c8,14,50),(0x428bb6b513ede4123d4,14,54),(0xa14f99a0d9e32e53ea,15,52),(0xcb0c10bc7771793ae92,16,45),(0x81c462e0b13736c04e2,16,49),(0x62c796ec4e4b4898ab4,17,36),(0x4a1a0bb38bd5e07c05a,17,49),(0xc569199af6b8b07ccb6,18,49),(0x39db8231bcf1eece720,20,24),(0x1f253fe6530f94f6b3f8,20,35),(0x705ead5811dcc00f3ce,20,50),(0x22c59da2acbb98a254,22,24),(0x930a0e3306df804b9c,22,45),(0xc075582d40fb05204ac,23,35),(0x235f845117d1ce77cb4,24,24),(0x1681830f1ead4116338,24,25),(0x36687d1d6a58ddafa62,24,45),(0x14c14fb5d188c1f20c,24,47),(0xca892f2d2edd594b3c8,24,53),(0x44cdfe70d6781b91e8,25,25),(0x5e45367b9ba4e87d84c,25,34),(0xe089c6a77c4c8825b00,25,35),(0x4f0414345cbcb702348,25,37),(0x149c0a515373770d94,25,40),(0x2abc967e57f5a5c1568,25,49),(0x13ca9d81f7553a82a62,26,45),(0x3875b6767a213acbc40,27,53),(0x12d5c531353ec5a3c7c,29,29),(0x4d1995576bac3dbf650,29,35),(0xa49097fc75a819aea,29,46),(0x6b4bf43a66425c9f4a8,30,53),(0x90953573a81b63c3ba4,31,35),(0x618c633184bcf065126,32,54),(0x68c297e9e6e4284deb8,33,35),(0x36db3de0c638dc7a6a0,35,49),(0xb10709478a8abb420c,36,38),(0xbcf0d494ddad25033,37,50),(0x2b3b63cd2b7d067a3f,37,51),(0xc8b396ac51ab98991b,38,52),(0x173fc58872ec7f3d7f74,39,53),(0xa7cef0742b4668d214,40,51),(0xa0bf874faf63c78dcc,40,53),(0x58d89a3179dd31ddd8,41,52),(0xe8115d884b8594f51c,41,53),(0x909b56ceaaf7438ccd,42,45),(0x8486c3771f0c7d526,42,49),(0x74e2544aacf3f6ef14,42,50),(0xbbfa041b0e09d7d387,42,52),(0x381a116e6074ea9bae,42,53),(0x7251523443353f477,43,43),(0x1c2e4e2d9975ece07f6,43,45),(0xc35f4b08a9f4fc28ed,43,51),(0x7391574eb7ba630969,43,52),(0x10f753ab76900b42729,43,53),(0xc7294a2281e6de0acef,45,47),(0x13df785afd97bccfcfac,45,50),(0x87cb9aa86b6a9f4b3af,45,54),(0x167cf1a32c8a19524da9,46,49),(0x4cbbcb582e2a2c1675,47,47),(0xf6ca359b0bf03a761c9,48,49),(0x392d28f0993c60ddcce,48,54),(0x69bfd9103f3c6b65b90,50,50),(0xa26964632dadc65b79b,52,54),(0xb5d80f9da3cbdef035,53,54)]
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
theorem conclusion : AffineWireTree.Solves t1470 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1470

namespace W113Vega13.C08.N1471
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1471
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1471.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,89917,0x111011020011,[.raw 2 0x3575ff5 21 0x5330a32052e052c0a22021d0218060d0f11013102]⟩,⟨2,0x31197,0x1000100111200,[.raw 2 0x1fdf57f 23 0x13102053405320530052c0a23041b0218020e020d1413]⟩,⟨2,0x1c3c5,0x1000100121100,[.raw 2 0x1fdf75f 21 0x1310205330a32052e052c0a22021d0218060d0f11]⟩,⟨2,32999,0x1101102111000,[.raw 2 0x175f57f 8 0x12c020c04013202]⟩,⟨2,45913,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020136020b04]⟩,⟨2,64426,0x101102111000,[.raw 2 0x375f57f 8 0x12c020132020c04]⟩,⟨2,0x23c2c,0x110110201110,[.raw 2 0x35d7f57 21 0x5330a2e0a270a22021e021b0410020d1911013602]⟩,⟨2,14822,0x1011011000211,[.raw 2 0x1d75ff5 23 0x535053305320531052f021902140211040e0f13012e02]⟩,⟨2,8532,0x1011011020011,[.raw 2 0x1d75ff5 25 0xf3505340a330a320f3106190218061402110e0d2315012e02]⟩,⟨2,22111,0x1101001210001,[.raw 2 0x177ddfd 8 0x136020b04012702]⟩,⟨2,35426,0x120101010001,[.raw 2 0x37dddfd 10 0x135020b04012d020904]⟩,⟨2,29472,0x1010012000111,[.raw 2 0x1df7fd5 8 0x132020c04012c02]⟩,⟨2,0x196aa,0x110110001112,[.raw 2 0x35d7f57 12 0x133012f012e022408013602]⟩,⟨2,89036,0x121101010001,[.raw 2 0x375ddfd 25 0x32351934192e192c012b01281925141d0a18140e6415012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1471.length) := [(10557,0,0),(20403,0,1),(20492,0,2),(20923,0,3),(20903,0,4),(20874,0,5),(20691,0,6),(20898,0,7),(20410,0,8),(20806,0,9),(20596,0,10),(20485,0,11),(20934,0,12),(10772,1,1),(20447,1,2),(20402,1,3),(21226,1,4),(20506,1,5),(20287,1,6),(20765,1,7),(21009,1,8),(20495,1,9),(21133,1,10),(21212,1,11),(20707,1,12),(0x80891,1,34),(0xa3293,1,37),(0x2c3432,1,46),(10891,2,2),(20667,2,3),(19651,2,4),(20820,2,5),(21715,2,6),(20534,2,7),(21155,2,8),(21023,2,9),(20526,2,10),(20589,2,11),(20406,2,12),(10502,3,3),(20808,3,4),(20837,3,5),(20674,3,6),(20855,3,7),(20532,3,8),(20810,3,9),(20705,3,10),(20608,3,11),(20843,3,12),(57097,3,38),(0x10e146,3,46),(10980,4,4),(20677,4,5),(19622,4,6),(21033,4,7),(20323,4,8),(20433,4,9),(21075,4,10),(20954,4,11),(21151,4,12),(10389,5,5),(20851,5,6),(20742,5,7),(20649,5,8),(20801,5,9),(20644,5,10),(20635,5,11),(20735,5,12),(10878,6,6),(20499,6,7),(21035,6,8),(21033,6,9),(20413,6,10),(20460,6,11),(20377,6,12),(10405,7,7),(20550,7,8),(20700,7,9),(20798,7,10),(20707,7,11),(20866,7,12),(0xc9024,7,45),(0x271dd1,7,53),(10582,8,8),(20775,8,9),(20842,8,10),(20963,8,11),(20543,8,12),(10403,9,9),(20620,9,10),(20647,9,11),(20684,9,12),(10483,10,10),(20981,10,11),(20780,10,12),(10528,11,11),(20717,11,12),(0x17fb37,11,45),(0x7dd42,11,52),(0x655ce,11,53),(10437,12,12),(0xbe0ed,12,35),(0x267697,12,46),(0x9945b,13,36),(0x246be,13,45),(0x839ed,13,51),(39600,13,53),(41344,13,54),(40728,15,51),(65450,16,16),(0x47976,16,45),(67360,16,50),(0x1e57e,16,53),(0x216f1,20,46),(0x8c8a5,20,50),(23828,21,51),(39727,22,51),(10709,23,51),(0x1c4de,24,24),(0x579a6,24,44),(0x6d22d,24,45),(0x1e6e3,24,52),(0x3f054,24,53),(79268,24,54),(4368,25,43),(816,25,51),(76651,25,54),(39751,26,51),(0x19254,27,45),(39399,27,53),(0x41cea,28,51),(0x32a52,29,45),(0x3de5f,29,53),(0x2812e,30,51),(0x41e03,31,52),(0x9346d,34,44),(0x5a5ca,34,50),(0x149ac9,35,49),(0x259a5,36,38),(0x26d063,36,45),(0x588179,36,46),(0x10dd60,36,48),(0x94631,36,50),(0x434ca3,36,52),(0x346419,36,53),(0xac14a,37,44),(0x36c48,37,45),(0x54ab1,37,49),(0x338b5,37,50),(70358,37,53),(26633,38,49),(66211,38,52),(0x9c874,39,51),(9989,40,44),(35584,40,49),(22506,41,51),(28057,43,49),(4081,43,54),(0x148876,44,46),(0x2dc2f,44,52),(0x11250c,44,53),(0x47741,45,47),(0x6ef65,45,51),(0xaccee,46,52),(0xa84f0,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(75642,![1,0,1,1,1,-3,3,-1,-1,-3,-1,3,4]),(834,![3,17,-35,2,40,-4,-37,8,-10,-11,12,10,12]),(1418,![29,-40,-9,25,4,12,-2,9,-30,7,-14,-24,14])]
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
theorem conclusion : AffineWireTree.Solves t1471 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1471

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve1471 : AffineWireTree.Solves t1471 goal := N1471.conclusion
theorem solve1470 : AffineWireTree.Solves t1470 goal := N1470.conclusion
theorem solve1469 : AffineWireTree.Solves t1469 goal := AffineWireTree.combine t1469 l1469 goal solve1470 solve1471
theorem solve1468 : AffineWireTree.Solves t1468 goal := N1468.conclusion
theorem solve1467 : AffineWireTree.Solves t1467 goal := N1467.conclusion
theorem solve1466 : AffineWireTree.Solves t1466 goal := N1466.conclusion
theorem solve1465 : AffineWireTree.Solves t1465 goal := N1465.conclusion
theorem solve1464 : AffineWireTree.Solves t1464 goal := AffineWireTree.combine t1464 l1464 goal solve1465 solve1466
theorem solve1463 : AffineWireTree.Solves t1463 goal := AffineWireTree.combine t1463 l1463 goal solve1464 solve1467
theorem solve1462 : AffineWireTree.Solves t1462 goal := AffineWireTree.combine t1462 l1462 goal solve1463 solve1468
theorem solve1461 : AffineWireTree.Solves t1461 goal := N1461.conclusion
theorem solve1460 : AffineWireTree.Solves t1460 goal := AffineWireTree.combine t1460 l1460 goal solve1461 solve1462
theorem solve1459 : AffineWireTree.Solves t1459 goal := N1459.conclusion
theorem solve1458 : AffineWireTree.Solves t1458 goal := N1458.conclusion
theorem solve1457 : AffineWireTree.Solves t1457 goal := N1457.conclusion
theorem solve1456 : AffineWireTree.Solves t1456 goal := AffineWireTree.combine t1456 l1456 goal solve1457 solve1458
theorem solve1455 : AffineWireTree.Solves t1455 goal := AffineWireTree.combine t1455 l1455 goal solve1456 solve1459
theorem solve1454 : AffineWireTree.Solves t1454 goal := AffineWireTree.combine t1454 l1454 goal solve1455 solve1460
theorem solve1453 : AffineWireTree.Solves t1453 goal := N1453.conclusion
theorem solve1452 : AffineWireTree.Solves t1452 goal := N1452.conclusion
theorem solve1451 : AffineWireTree.Solves t1451 goal := AffineWireTree.combine t1451 l1451 goal solve1452 solve1453
theorem solve1450 : AffineWireTree.Solves t1450 goal := AffineWireTree.combine t1450 l1450 goal solve1451 solve1454
theorem solve1449 : AffineWireTree.Solves t1449 goal := AffineWireTree.combine t1449 l1449 goal solve1450 solve1469
theorem solve1448 : AffineWireTree.Solves t1448 goal := N1448.conclusion
theorem solve1447 : AffineWireTree.Solves t1447 goal := N1447.conclusion
theorem solve1446 : AffineWireTree.Solves t1446 goal := AffineWireTree.combine t1446 l1446 goal solve1447 solve1448
theorem solve1445 : AffineWireTree.Solves t1445 goal := N1445.conclusion
theorem solve1444 : AffineWireTree.Solves t1444 goal := AffineWireTree.combine t1444 l1444 goal solve1445 solve1446
theorem solve1443 : AffineWireTree.Solves t1443 goal := N1443.conclusion
theorem solve1442 : AffineWireTree.Solves t1442 goal := N1442.conclusion
theorem solve1441 : AffineWireTree.Solves t1441 goal := AffineWireTree.combine t1441 l1441 goal solve1442 solve1443
theorem solve1440 : AffineWireTree.Solves t1440 goal := AffineWireTree.combine t1440 l1440 goal solve1441 solve1444
theorem solve1439 : AffineWireTree.Solves t1439 goal := N1439.conclusion
theorem solve1438 : AffineWireTree.Solves t1438 goal := N1438.conclusion
theorem solve1437 : AffineWireTree.Solves t1437 goal := AffineWireTree.combine t1437 l1437 goal solve1438 solve1439
theorem solve1436 : AffineWireTree.Solves t1436 goal := N1436.conclusion
theorem solve1435 : AffineWireTree.Solves t1435 goal := N1435.conclusion
theorem solve1434 : AffineWireTree.Solves t1434 goal := AffineWireTree.combine t1434 l1434 goal solve1435 solve1436
theorem solve1433 : AffineWireTree.Solves t1433 goal := AffineWireTree.combine t1433 l1433 goal solve1434 solve1437
theorem solve1432 : AffineWireTree.Solves t1432 goal := AffineWireTree.combine t1432 l1432 goal solve1433 solve1440
theorem solve1431 : AffineWireTree.Solves t1431 goal := AffineWireTree.combine t1431 l1431 goal solve1432 solve1449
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
    have v1213 : Valid t1213 x := by
      refine push_valid 38 t1212 ⟨l1212, false⟩ x v1212 ?_
      change 0 ≤ evalLinear l1212 x
      rw [e1212]
      exact hpos 5294 (by decide)
    have e1213 : evalLinear l1213 x = signedMass w 2364 := eval_mask w 2364 l1213 (by decide +kernel)
    have v1214 : Valid t1214 x := by
      refine push_valid 38 t1213 ⟨l1213, false⟩ x v1213 ?_
      change 0 ≤ evalLinear l1213 x
      rw [e1213]
      exact hpos 2364 (by decide)
    have e1214 : evalLinear l1214 x = signedMass w 5767 := eval_mask w 5767 l1214 (by decide +kernel)
    have v1215 : Valid t1215 x := by
      refine push_valid 38 t1214 ⟨l1214, false⟩ x v1214 ?_
      change 0 ≤ evalLinear l1214 x
      rw [e1214]
      exact hpos 5767 (by decide)
    have e1215 : evalLinear l1215 x = signedMass w 3271 := eval_mask w 3271 l1215 (by decide +kernel)
    have v1216 : Valid t1216 x := by
      refine push_valid 38 t1215 ⟨l1215, false⟩ x v1215 ?_
      change 0 ≤ evalLinear l1215 x
      rw [e1215]
      exact hpos 3271 (by decide)
    have e1216 : evalLinear l1216 x = signedMass w 4412 := eval_mask w 4412 l1216 (by decide +kernel)
    have v1217 : Valid t1217 x := by
      refine push_valid 38 t1216 ⟨l1216, false⟩ x v1216 ?_
      change 0 ≤ evalLinear l1216 x
      rw [e1216]
      exact hpos 4412 (by decide)
    have e1217 : evalLinear l1217 x = signedMass w 6968 := eval_mask w 6968 l1217 (by decide +kernel)
    have v1327 : Valid t1327 x := by
      refine push_valid 38 t1217 ⟨negLinear l1217, true⟩ x v1217 ?_
      change 0 < evalLinear (negLinear l1217) x
      rw [evalLinear_neg, e1217]
      exact neg_pos.mpr (hneg 6968 (by decide))
    have e1327 : evalLinear l1327 x = signedMass w 4404 := eval_mask w 4404 l1327 (by decide +kernel)
    have v1431 : Valid t1431 x := by
      refine push_valid 38 t1327 ⟨negLinear l1327, true⟩ x v1327 ?_
      change 0 < evalLinear (negLinear l1327) x
      rw [evalLinear_neg, e1327]
      exact neg_pos.mpr (hneg 4404 (by decide))
    exact solve1431 x (fun j => hw.nonneg _) (weights_mass w hw) v1431
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := W113Vega13.PhysicalCase.solution
