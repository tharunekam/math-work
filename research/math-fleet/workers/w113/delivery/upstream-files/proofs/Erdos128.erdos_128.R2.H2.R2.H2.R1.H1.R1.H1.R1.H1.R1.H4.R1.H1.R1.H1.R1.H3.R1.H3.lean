import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
def t2 := AffineClosure.positive t1 l1
def l2 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3 := AffineClosure.positive t2 l2
def l3 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,-1]
def t4 := AffineClosure.positive t3 l3
def l4 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1082 := AffineClosure.negative t4 l4
def l1082 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t1083 := AffineClosure.positive t1082 l1082
def l1083 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1303 := AffineClosure.negative t1083 l1083
def l1303 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t1304 := AffineClosure.positive t1303 l1303
def l1304 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1305 := AffineClosure.positive t1304 l1304
def l1305 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t1306 := AffineClosure.positive t1305 l1305
def l1306 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t1307 := AffineClosure.positive t1306 l1306
def l1307 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t1308 := AffineClosure.positive t1307 l1307
def l1308 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1309 := AffineClosure.positive t1308 l1308
def t1310 := AffineClosure.negative t1308 l1308
def t1311 := AffineClosure.negative t1307 l1307
def t1312 := AffineClosure.negative t1306 l1306
def l1312 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1313 := AffineClosure.positive t1312 l1312
def t1314 := AffineClosure.negative t1312 l1312
def t1315 := AffineClosure.negative t1305 l1305
def l1315 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t1316 := AffineClosure.positive t1315 l1315
def t1317 := AffineClosure.negative t1315 l1315
def l1317 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1318 := AffineClosure.positive t1317 l1317
def l1318 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t1319 := AffineClosure.positive t1318 l1318
def l1319 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t1320 := AffineClosure.positive t1319 l1319
def l1320 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,-1]
def t1321 := AffineClosure.positive t1320 l1320
def l1321 : Linear 13 := ![1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t1322 := AffineClosure.positive t1321 l1321
def t1323 := AffineClosure.negative t1321 l1321
def t1324 := AffineClosure.negative t1320 l1320
def t1325 := AffineClosure.negative t1319 l1319
def l1325 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t1326 := AffineClosure.positive t1325 l1325
def l1326 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1327 := AffineClosure.positive t1326 l1326
def t1328 := AffineClosure.negative t1326 l1326
def l1328 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1329 := AffineClosure.positive t1328 l1328
def t1330 := AffineClosure.negative t1328 l1328
def t1331 := AffineClosure.negative t1325 l1325
def t1332 := AffineClosure.negative t1318 l1318
def l1332 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1333 := AffineClosure.positive t1332 l1332
def l1333 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t1334 := AffineClosure.positive t1333 l1333
def t1335 := AffineClosure.negative t1333 l1333
def t1336 := AffineClosure.negative t1332 l1332
def l1336 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1337 := AffineClosure.positive t1336 l1336
def t1338 := AffineClosure.negative t1336 l1336
def t1339 := AffineClosure.negative t1317 l1317
def l1339 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1340 := AffineClosure.positive t1339 l1339
def t1341 := AffineClosure.negative t1339 l1339
def l1341 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1342 := AffineClosure.positive t1341 l1341
def t1343 := AffineClosure.negative t1341 l1341
def t1344 := AffineClosure.negative t1304 l1304
def l1344 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1345 := AffineClosure.positive t1344 l1344
def t1346 := AffineClosure.negative t1344 l1344
def t1347 := AffineClosure.negative t1303 l1303
def l1347 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1348 := AffineClosure.positive t1347 l1347
def l1348 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t1349 := AffineClosure.positive t1348 l1348
def l1349 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t1350 := AffineClosure.positive t1349 l1349
def l1350 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1351 := AffineClosure.positive t1350 l1350
def l1351 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t1352 := AffineClosure.positive t1351 l1351
def l1352 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t1353 := AffineClosure.positive t1352 l1352
def t1354 := AffineClosure.negative t1352 l1352
def l1354 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t1355 := AffineClosure.positive t1354 l1354
def t1356 := AffineClosure.negative t1354 l1354
def t1357 := AffineClosure.negative t1351 l1351
def l1357 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1358 := AffineClosure.positive t1357 l1357
def t1359 := AffineClosure.negative t1357 l1357
def l1359 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1360 := AffineClosure.positive t1359 l1359
def t1361 := AffineClosure.negative t1359 l1359
def t1362 := AffineClosure.negative t1350 l1350
def t1363 := AffineClosure.negative t1349 l1349
def t1364 := AffineClosure.negative t1348 l1348
def l1364 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1365 := AffineClosure.positive t1364 l1364
def l1365 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1366 := AffineClosure.positive t1365 l1365
def t1367 := AffineClosure.negative t1365 l1365
def l1367 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,-1]
def t1368 := AffineClosure.positive t1367 l1367
def t1369 := AffineClosure.negative t1367 l1367
def t1370 := AffineClosure.negative t1364 l1364
def t1371 := AffineClosure.negative t1347 l1347
def l1371 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1372 := AffineClosure.positive t1371 l1371
def l1372 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t1373 := AffineClosure.positive t1372 l1372
def l1373 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1374 := AffineClosure.positive t1373 l1373
def t1375 := AffineClosure.negative t1373 l1373
def t1376 := AffineClosure.negative t1372 l1372
def l1376 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t1377 := AffineClosure.positive t1376 l1376
def t1378 := AffineClosure.negative t1376 l1376
def l1378 : Linear 13 := ![-1,-1,1,-1,-1,-1,1,1,1,-1,1,1,-1]
def t1379 := AffineClosure.positive t1378 l1378
def t1380 := AffineClosure.negative t1378 l1378
def t1381 := AffineClosure.negative t1371 l1371
def l1381 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t1382 := AffineClosure.positive t1381 l1381
def l1382 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1383 := AffineClosure.positive t1382 l1382
def t1384 := AffineClosure.negative t1382 l1382
def l1384 : Linear 13 := ![-1,1,1,-1,-1,1,1,1,-1,1,-1,-1,-1]
def t1385 := AffineClosure.positive t1384 l1384
def l1385 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t1386 := AffineClosure.positive t1385 l1385
def t1387 := AffineClosure.negative t1385 l1385
def t1388 := AffineClosure.negative t1384 l1384
def l1388 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t1389 := AffineClosure.positive t1388 l1388
def t1390 := AffineClosure.negative t1388 l1388
def t1391 := AffineClosure.negative t1381 l1381
def l1391 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t1392 := AffineClosure.positive t1391 l1391
def l1392 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t1393 := AffineClosure.positive t1392 l1392
def t1394 := AffineClosure.negative t1392 l1392
def t1395 := AffineClosure.negative t1391 l1391
def l1395 : Linear 13 := ![-1,-1,1,-1,-1,-1,1,1,1,-1,1,1,-1]
def t1396 := AffineClosure.positive t1395 l1395
def l1396 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t1397 := AffineClosure.positive t1396 l1396
def t1398 := AffineClosure.negative t1396 l1396
def t1399 := AffineClosure.negative t1395 l1395
end W113Vega13.C00

namespace W113Vega13.C00.N1309
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1309
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1309.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xbe4f8967a1ae7bf9f1116,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12c020a35052f0a23061d021b020d0a070f0f]⟩,⟨2,0xbebe776f774a3767694a0,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13702053514240a23021f021d041b020e0f0f]⟩,⟨2,0x161e7ba77ed6de81a9bc96,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x3f07c1960178433332814,0x1001100112000,[.raw 2 0x1f5f5ff 12 0x1370201320130012d022308]⟩,⟨2,0xc7975e91acf22ff9568a2,0x1001010112001,[.raw 2 0x1f775fd 12 0x1370130012d022308013202]⟩,⟨2,0x833052058d67cb7125e26,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0x1eeeec127a7aeb68121420,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x13702053514242823021f021d041b020e0f0f]⟩,⟨2,0x6061ab1d4287bf5fc90cc,0x1000010121100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,0xfa1a730cda5eb5a5e8db8,0x1001010110021,[.raw 2 0x1f775fd 8 0x130022204013202]⟩,⟨2,0x1053ac05f6a20858ce456e,0x110101001120,[.raw 2 0x35ddf5f 8 0x132020130022204]⟩,⟨2,0x4fabad0749e53eb0313bc,0x110100101120,[.raw 2 0x35df75f 8 0x132022204013002]⟩,⟨2,0x1279e531df41e6432f9f2a,0x10100121100,[.raw 2 0x3ddf75f 21 0x12e020a360f30052f0a2b021b0219040e020d1411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1309.length) := [(0x1172e954858ea98faa78,10,40),(0xac5b2424b14eb92cb3db8,13,13),(0x114b79b04a5ef5cb898e74,13,22),(0x64377db2fd17348a58a364,13,35),(0x16a42860cf2403beabf4,13,40),(0x16b2a7d573421a00a1e8a0,13,54),(0x38d1110cd28b33eedfa618,13,55),(0x8c9ba101631073f291e48,14,14),(0x1b55734962803415756df0,14,22),(0x4cbf7b701ffc7acf6f1536,14,54),(0x228699574c67c6e5c9ec72,15,52),(0xa42e24029521fa0e38a78,16,47),(0xe33c976df3da5d0c33c9a,16,50),(0xdc43312b1ae5476e16558,17,35),(0x1544ea572efd599d9c8f42,18,53),(0x62f49b9dc95f78b90fe358,19,35),(0x5fa14d41a44d81c5d62888,20,35),(0x24ddbf78c9cf9fa3f7d55c,20,46),(0xba2470ed39eeec0cad8a0,21,54),(0x837eb392658ba8992c10c,22,22),(0x42c9a55e456c5ae2e3eb4,22,32),(0xe1a520483eb35e269e348,22,33),(0xfea13c73c949ed6c1e984,22,44),(0x147f5f62b3c69d45796e1a,22,46),(0x45c35d54d2fdb08399d4a4,22,53),(0xa0f1d9e8186922e55328,23,35),(0x35ab223978a78ebc96e36,23,45),(0x80d56eea849f5954388ffc,24,34),(0x72116546ea809cc444eef8,24,35),(0x44ad431355d92e4b0c606,24,42),(0x18e0836e333e6dedcf7f1c,24,43),(0x2011279ab7725b1bf102,24,45),(0xa7f9b5e6cee206d1d00d0,25,25),(0x1b8e01265c856257911d0,25,41),(0xf02e12b2cfa733fe485fc,26,34),(0x4198334cca73cda1136e4,26,35),(0x120e018bc05a31329b965c,26,43),(0x22f4231353d1b00210f8e,26,44),(0x3253098806f9363b8b08ca,26,52),(0x2f6dd01a450bf7ec3a14c,27,42),(0x85cfff3c5b125d1dd7cca,27,45),(0xa755b8b429bd6e0826c42,28,44),(0x849b2515e5f2f66f595e4,29,29),(0x17e488764890158c1e7d6,29,42),(0x75753cef1c011378056364,30,36),(0x1327ee17c99e3aa110cb40,31,31),(0x35ab223978a78ebc96e36,31,45),(0xb289088861755fff7b054,31,50),(0xdf7d9a6579890003358f0,31,52),(0x6c3d26b2425a3d6733ae,32,45),(0x1b8a00fca0b3e4930ad4c,33,35),(0x2b0659f80dd9b143f4a4fc,33,46),(0x7133aa8867b520a0cf00c,33,52),(0x3e796c13f1aab7e5d7c686,33,54),(0x93a4565f03e89ac7ea92,35,38),(0xe7e7aed0e126d7cbbc19c,35,42),(0x1b8f55767ddcec46d1a75,38,52),(0x28deab1a5dfac84b87e18,38,55),(0xc212899e2e182f429916,39,45),(0x546a753dddc16218cab49,39,50),(0x6e4dc18dbfdf9ff607161,39,53),(0x3a70ce436b8623b9dc01a,40,46),(0x10aba95152528ab3b97fa,40,47),(0x1463573398951860adee6,40,48),(0x195abed2aa223333ce14d,40,50),(0xe86ad11c073e883f585e,40,51),(0x22d392a3817fdcd66d44e,40,53),(0x6f7a9b6db5ecd90f5926c,41,47),(0x14a23c0641c349054096f,41,48),(0x1b7a8fb359b5b47e20470,41,52),(0x28fae7e61a1bfd8694ba5,41,55),(0x2560ab7b17a6299ee632,42,43),(0x634c86ee8b47496fc313a,42,46),(0x2553b623546b391208e19,42,47),(0x106e21cbab98b9311a5a5,42,52),(0xf4eac674e3002bb1c4af,42,53),(0x67ca8337037e49fb6043b2,43,44),(0x4143174a8e22ed065e03eb,46,46),(0x1c251c101ce8c77a8293fd,48,54),(0x1002e0dcdb4b70acf2893d,51,51)]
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
theorem conclusion : AffineWireTree.Solves t1309 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1309

namespace W113Vega13.C00.N1310
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1310
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1310.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1718a9ce8bd104970,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c0205372835142f05250a230a22121d061b0219040d2815]⟩,⟨2,0x221e8ef21307d123e8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020137020904]⟩,⟨2,0x1a5fbe7350b62306b0,0x110101001120,[.raw 2 0x35ddf5f 8 0x132020130022204]⟩,⟨2,0xb36d801f9dca2f728,0x110100121100,[.raw 2 0x35df75f 23 0x536052f0f2e0a2b0a220220021d020f040e1913013002]⟩,⟨2,0xe33a228afe88e7480,0x1200100111000,[.raw 2 0x1fdf57f 8 0x136020137020904]⟩,⟨2,0xfb3325d6c12f2c80,0x1201100111000,[.raw 2 0x1f5f57f 8 0x136020904013702]⟩,⟨2,0x187ffcb673df10290,0x1000010121100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,0x1c78dbd3060522b60,0x111101020011,[.raw 2 0x355dff5 22 0x12a01290128012701261421461d141a01af11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1310.length) := [(0x1830cee31e550d5840,3,29),(0x283cc58e1f58566dc0,9,20),(0x25abebc4c1ee0de350,9,29),(0x3aba5312f7bd328100,9,45),(0x7f90db2efcf3cba88,13,50),(0x4a760f68f8bb0fd6c8,13,54),(0x2f79515c78973e85d0,14,22),(0x3037992155fc985340,14,54),(0x26cc3c7a9b53299332,16,46),(0x3aa16c2ed72e5fa88,16,50),(0x157e7827516f619218,16,52),(0x106e4068163c15aaf8,17,54),(0xe88302391149a7fec,19,46),(0xc9eaad6a0ed64310,20,32),(0x68f8afe1735ac2cd40,20,35),(0x367cff1595e1951d68,20,43),(0x2b877343f0457a8f7e,20,46),(0x1ec0fff5bb0e4a5b48,20,47),(0x36e25a997d31a35c8,20,49),(0x1eabb8d8c6bae373f8,20,50),(0xb4fdbaac1ea5c71b8,20,52),(0x818552e3d8e4f73f0,20,53),(0x235f06742145b3520,22,22),(0x365a279545672edc0,22,29),(0x161c0c87f2d5be6480,22,35),(0x1a493e11aa78d5d2e0,22,43),(0xc3358ee188cd78a5e,22,46),(0xe096e7702f2d18250,22,47),(0x19dcbe76478f97480,22,50),(0x2aa653d4f1cf6a4b8,22,53),(0x2c0a72687e995a2c00,22,54),(0x174e2b6bdbc774e3bc,23,46),(0xbd43a4c5f257bee0,24,29),(0x1bd4f4119f019924b0,24,34),(0x6a738950b24eb618,24,39),(0xdb295b3f4dc6217b0,24,45),(0xf07f3008550f808b0,25,25),(0x15ec9d79d036bafe80,25,36),(0x14b39c2be069b9b70,27,27),(0x4466b6c635943f64b0,27,34),(0xee0e22cc9da7a2e0,27,39),(0x22809bb2392b2d9c18,27,45),(0x2305c18cf6d22e910,29,29),(0xb6ad43b26b8f5aa0,29,39),(0xa0723d9cf1d9ef1d8,29,44),(0x2a5e35c03fc6e58038,29,49),(0x22a69d87a32e361388,29,50),(0xd9f88c0f666919a44,33,46),(0x1afe1c6003b6ee48b0,34,43),(0xfc7ca5243d1806890,34,52),(0x33233446456c90e070,35,36),(0x1643d7a5486d5b22848,35,54),(0x517241d50ec6ffe600,36,47),(0x1c3ebe60e27e26d740,36,49),(0xfeebf28eaddadaf8,38,54),(0x41997f9486aa4110,39,39),(0x3219633ae39e39a4c,39,45),(0x4d7df0691d6de662c,39,48),(0x3f90ae1066d279dd4,39,52),(0x1458a3791bd76ac,40,40),(0x3b6c5b1a5020fb7c9,40,46),(0x1cb8634a52159d1f4,40,47),(0x1ea3cfeed8544d564,40,48),(0x246348eb194b79b10,40,52),(0x16b66328793d9042a,41,46),(0x126bed3a332a948d3,42,46),(0x5b38d2d3b25ea18ec,42,49),(0x3bdf9ee205362bf8e0,43,44),(0xd844997cab07da87a8,43,52),(0xda6688b46d8391cae3,44,46),(0x7be14bafaf1016db14,44,47),(0xb23f66c2582e647a70,44,54),(0x12593b45033aa06ca1,45,46),(0x5ba6b6307aef392f6c,45,50),(0xfae0a2fa8b12e6c64,45,52),(0xd7f0e3001db772458,46,48),(0x194324f02d3c805680,46,54),(0x3dd4f1242867e093b0,47,51),(0x2cd348cf402a3ea530,47,52),(0x6b70bcf34315855aa4,48,54),(0x4154c92dafbe5f5b04,50,54),(0x1da208b3c560e0fce4,51,51),(0xddd5910a977ca1e9c,51,54),(0x7816fb22d46d3c483c,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1310 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1310

namespace W113Vega13.C00.N1311
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1311
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1311.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1878c3aa00baa667682,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x1a4beec5ce28d5f55b4,0x100100111200,[.raw 2 0x37df57f 8 0x12b020136020c04]⟩,⟨2,0x27bb015360f40d42eca,0x1000100111200,[.raw 2 0x1fdf57f 19 0x12c020a36052f0a2b0a23041b040e020d190f]⟩,⟨2,0x172f206ea512a30af02,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0x14c68ca2d1bc0ff030,0x1000010121100,[.raw 2 0x1ff775f 22 0x13502012a01290128012701261421461d141a01af11]⟩,⟨2,0x57deef3ff55f6c83be,0x111011020011,[.raw 2 0x3575ff5 21 0x5360a350531052f0a22041d021b040d0f11012c02]⟩,⟨2,0x357eac543bb873a8298,0x100101011002,[.raw 2 0x37ddd7f 10 0x1340201360222020c06]⟩,⟨2,0x74a441978d1537f804,0x111101020011,[.raw 2 0x355dff5 22 0x12a01290128012701261421461d141a01af11013502]⟩,⟨2,0xddce2950f7482b5186,0x110100101120,[.raw 2 0x35df75f 8 0x132022204013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1311.length) := [(0xc1786c37b1497c15ef0,12,13),(0x10fbf8963f7bfc1be9c,13,13),(0x60616bec1196cc9f2c,13,16),(0xb6c9315f2e1a00eebc,13,29),(0x1631b46e47916e9225a,13,44),(0x3d6d1a821387987566e,13,47),(0x3099e913d7b32e5b16e,13,52),(0x3f6e431c5b554b5024,14,14),(0x9e221753e61a9839a0c,14,34),(0x4aff6b199e4bcc161f4,14,35),(0x7ad48d14b502ac61ac,14,39),(0x4468c50414f354efa60,14,44),(0x123deaf938da5d0e98,16,16),(0x896fee4fe12ae9201c,16,20),(0x1ccfc175b3291f201c4,16,29),(0xe35a594bc89bc5b362,16,47),(0x2d9dcd59db5e63f386,16,50),(0x4e8fd261ea585c96e7c,16,53),(0xf422b31c64bf2e3942,17,44),(0xa3c1149de750b1000e,17,50),(0x8a81a0504ec0eb150c,18,50),(0xfa5abcfd64716f78e6,18,53),(0xc4f046ed6de2edffc8,20,24),(0x34d0c4920967ed9b888,20,29),(0x173b0813aa266ba1cf8,20,34),(0x58e813ac09a674a0396,20,43),(0x19bc9e7b0a3a9d0a52e,20,46),(0x6cdbed20afc0f2e25e0,20,47),(0xacd1aa0d9d5253c886a,20,49),(0x4976d4e633d80fdc528,20,53),(0x8067b7f016f9edf9b8,21,34),(0x37a4485695e1b296434,21,35),(0x1613dd134d185c40228,23,34),(0x1ae052ebf6d637141f2,23,49),(0xbaa502c06f886a31f8,24,24),(0x294c32dc7855cf71f6c,24,49),(0x1bb96d5a3c4fd0fe5da,24,52),(0x13017df04f9417e8a9e,25,37),(0x15d1755b9515bab55dc,25,46),(0x44261eec3683c915a42,25,49),(0x681b1625487d7b7ef90,26,34),(0x1de57db5baf2b8366a,27,39),(0xf475b542a409b5dadc,27,49),(0x5309032cf1330bfea4,27,52),(0x1a197544f73b027a586,28,50),(0x687f69f62d85eb96f0,29,30),(0x28f808866c712698ac,29,39),(0x52ce47c660b23ef94,29,40),(0x1e8d13d62c0195796,29,41),(0x4d38a2221360f0a4d4,29,47),(0x1b4637f55fcae9804d8,29,48),(0x2d3a8491b61cd8b7880,29,49),(0x25055a5f1978f448c28,29,52),(0x21c40a98ba7278d7658,30,36),(0x2a643c9663fb9750426,31,52),(0x1866ff246cc3be0b2e8,32,44),(0xa8de1ac8fd616134014,33,34),(0x8f65b3266b8917bebc4,33,52),(0xf532be9b7f15144652,34,38),(0x5a0e8ed80db09fae74,35,42),(0x186e27e8d8d167c11526,35,44),(0x137ddd1642c59d2969c,36,46),(0xe8fb0d13322cf76ad0,38,52),(0x134ee08fbf91714ba7,39,43),(0xc5240477ef7ba9818b,39,44),(0x8757154654857391fa,39,45),(0x1de551f7bf6a8bc1af,39,46),(0x8ac1e17c8586f12d02,39,50),(0x6517665a8290187b80,39,53),(0x3367b2d3db3ac88831,39,54),(0xd0a2d572c1c6cd2a0,40,48),(0xacf8ab8376a55b559,40,50),(0x1a465372597020eaf5,40,53),(0x8b77cda2b375196d46,41,46),(0xb0f958df9c7a796653,41,49),(0x1eb48b184cff13ced,42,42),(0x119f37a72c4b6820f70,42,54),(0x60879bcee741b1fffb9,43,44),(0x4e94ac950248540692d,43,50),(0x1f20a45f41f3b2165dde,43,52),(0x1e80beed87f4ad8dfa2,45,45),(0x5bee882868a04b0632f,46,46),(0x70601e7fb5b65e4e5e1,47,52)]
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
theorem conclusion : AffineWireTree.Solves t1311 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1311

namespace W113Vega13.C00.N1313
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1313.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x29bcb980817546000c,0x110101021000,[.raw 2 0x35ddf7f 23 0x136020a30052e052c052b1422021b021a0219040e0f13]⟩,⟨2,0x166b8e183611db3da4,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x7729f465c39a1f910,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020135020704]⟩,⟨2,0x236d64bb7ca9b043e4,0x1000100211100,[.raw 2 0x1fdfd5f 10 0x12c0201350223020706]⟩,⟨2,0x1516ba8d0ef307538a,0x110101001120,[.raw 2 0x35ddf5f 8 0x132020130022204]⟩,⟨2,0x93d53a78ff35ce17a,0x110100121100,[.raw 2 0x35df75f 23 0x536052e0a2b0a220220021d0216020f020e1413013002]⟩,⟨2,0x47bf6af4e07823748,0x111101000012,[.raw 2 0x355dff7 12 0x135020130012d012c022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1313.length) := [(0x32d4b446dee7b0cd4,1,39),(0x2029f7521519c8ac64,11,22),(0x6f7c770011396c3498,12,22),(0x1d21015a615ebac44,13,47),(0x53520c5b2be28a8354,13,48),(0x18b2c87e88b5c8fdc0,14,14),(0x1f2ceecc870acd218c,14,16),(0x3c1231a1271f50ac0,14,22),(0x90db577f35e770bc90,14,34),(0xb1ae1a029cf2521fc,14,39),(0xca18728737fddd3bde,14,52),(0x20c8abb464527205ba,15,52),(0x2a603ce1a1bd1ee710,16,47),(0xd974461f346b2eaa6,16,50),(0x352b28e37e13f0d52c,16,54),(0x6be7bfb862f51d208,20,43),(0x48a4710924025666ba,20,47),(0xc8fba7780efc63ca,21,42),(0x2c324cf747d30a9354,21,45),(0x11c4d17eeb71f8ccac,21,53),(0x806347a5af44921ac,22,24),(0x10bfd0dcb6030b1b48,22,44),(0xb84a626834038618c,22,45),(0x18c584e768e8feb97e,22,52),(0xe012ed704e807182,22,53),(0x51c357cf10a174d5d6,22,54),(0x57e11ef2cf5bbf96c,24,25),(0x13ae1a27d51014b48,24,27),(0xc543ac66c410a45b0,24,31),(0x2ed60238baa60f794,24,39),(0xf70e01c17a71a82e,24,42),(0x3e2b41c0b56b0adf8e,24,43),(0x2746957fda6eb50b5a,24,45),(0xfe8eba1b3ac4ddfa6,24,47),(0x67fda0824874c1cc4,24,52),(0x26fc07742860536764,25,25),(0xfee3a3cae57ac7054,25,27),(0x215e84a4511f88c070,25,37),(0x4902220cde4f04152,25,39),(0x76d671eba4a9b456,25,42),(0xf4754e45f0fffeba5c,26,34),(0x744e05335d333508,26,39),(0x9934cf73f94408b52,26,43),(0x69895975d4def80a78,26,52),(0xdd972cb2c904fe74,27,39),(0x52cea6fcd760a7704,27,45),(0x3374d27ca3a4e73e40,27,52),(0x2eaafd076cd48f5c86,27,53),(0x2967537e6bb053b82,28,45),(0x70be3a972b91ccc96,28,53),(0x2a1095e2f9565c002,29,39),(0x19e678908f4f9c9b44,29,47),(0x6499ad3a4d8e28102e,29,52),(0x22769d1c36b7cd8724,30,36),(0x201031efffaa1f664c,30,45),(0x27f58decc5007cc510,30,53),(0xdcb6102e203a0f5e2,31,53),(0x5ea8b9725ba105930,32,36),(0x41c26ef16c37e09d6,32,53),(0xb7b4c0beaef0e36e18,33,34),(0x106082a070a870cdc4,33,52),(0xba17ba7b63dc3b2a2,34,38),(0x8863c0142ccf2e10a,34,39),(0x1c9ebff23f11a7112,35,40),(0x7cedb4bc4b1b4a9eac,36,46),(0x15ee294b20a1fbe1af6,36,49),(0x14bc9f680ab87d07d,38,52),(0x3ed755995d7dee789,38,53),(0xc3e4c33fe8eba61c8,39,43),(0x7be6cb6c9f44c523c,39,44),(0xe44f021974036c66c,39,46),(0x400260ea7914732c4,39,48),(0x99961549710652fa7,40,54),(0x2b39aea01e474d6a7,41,54),(0x296e95b3c592fe4,42,42),(0x779b3af21be257f1,42,45),(0x563771daabc5917d0,42,46),(0x1dafd00ddb408315f,42,49),(0x25699b2e17f06c7540,43,44),(0x306ee86ff7fac6b8af,43,45),(0xb598569bc0c5358e8e,43,48),(0x840f36202c20f78dda,43,52),(0xd10bec23c03f3598e,46,52),(0x64ce501f85e73eec0b,46,53),(0xe6881b2b26a351e1de,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1313 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1313

namespace W113Vega13.C00.N1314
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1314
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1314.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x43277,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x2815d,0x110101011002,[.raw 2 0x35ddd7f 6 0x13302013602]⟩,⟨2,0x1a324,0x110100121100,[.raw 2 0x35df75f 8 0x12b020a04013002]⟩,⟨2,0x43096,0x1000200111100,[.raw 2 0x1fff55f 8 0x12c020135020704]⟩,⟨2,0x245f1,0x100101011002,[.raw 2 0x37ddd7f 8 0x134020136020a04]⟩,⟨2,26847,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13002012b020a04]⟩,⟨2,3042,0x111211000011,[.raw 2 0x3575ff5 8 0x135020704012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1314.length) := [(65376,0,0),(0x1ff06,0,1),(0x1ff56,0,2),(0x1ff81,0,3),(0x1fedf,0,4),(0x1ff2e,0,5),(0x1ff3e,0,6),(0x1ff2e,0,7),(0x1ff65,0,8),(0x1ff66,0,9),(0x1ff99,0,10),(0x1ffc7,0,11),(0x1ffd2,0,12),(65412,1,1),(0x1ff85,1,2),(0x1fed0,1,3),(0x1fea8,1,4),(0x1ffdf,1,5),(0x1fffe,1,6),(0x2002f,1,7),(0x1ffea,1,8),(0x1fecf,1,9),(0x1ff25,1,10),(0x1feff,1,11),(0x1fe67,1,12),(40415,1,39),(65459,2,2),(0x1ffd9,2,3),(0x1ffa2,2,4),(0x1feee,2,5),(0x1fe7a,2,6),(0x1fe6c,2,7),(0x1fee7,2,8),(0x1ff69,2,9),(0x1ff46,2,10),(0x1ffe0,2,11),(0x20012,2,12),(65240,3,3),(0x1fe3f,3,4),(0x20063,3,5),(0x20107,3,6),(0x200c1,3,7),(0x20007,3,8),(0x1fecf,3,9),(0x1fec5,3,10),(0x1fdc7,3,11),(0x1fd29,3,12),(17112,3,40),(65369,4,4),(0x1ffde,4,5),(0x20045,4,6),(0x2001e,4,7),(0x1ffde,4,8),(0x1ff4a,4,9),(0x1ff21,4,10),(0x1fe1d,4,11),(0x1fe52,4,12),(65351,5,5),(0x1fe3c,5,6),(0x1fe4c,5,7),(0x1feb6,5,8),(0x1ff9e,5,9),(0x1ff96,5,10),(0x2003a,5,11),(0x20096,5,12),(65228,6,6),(0x1fde4,6,7),(0x1fe5f,6,8),(0x1ffe0,6,9),(0x1ffdd,6,10),(0x200cd,6,11),(0x20164,6,12),(65317,7,7),(0x1fe9d,7,8),(0x1ffcb,7,9),(0x1ffd0,7,10),(0x20076,7,11),(0x200fa,7,12),(19280,7,39),(0x9ac7e,7,44),(0x16aa48,7,52),(65371,8,8),(0x1ff77,8,9),(0x1ff7f,8,10),(0x1ffe7,8,11),(0x2002f,8,12),(65444,9,9),(0x1ff12,9,10),(0x1fece,9,11),(0x1fe9d,9,12),(0x14aa9f,9,45),(0x1dc077,9,49),(65431,10,10),(0x1feba,10,11),(0x1fe6a,10,12),(65269,11,11),(0x1fd38,11,12),(65089,12,12),(0x358f8,13,20),(24172,13,24),(12462,13,39),(2977,13,40),(0x3091d,13,48),(0xf7bcb,13,52),(0xa7e74,14,34),(0x47651,14,36),(24639,14,39),(4679,14,45),(51185,16,24),(348,16,38),(4814,16,39),(0xc5c52,16,52),(11325,20,38),(87786,20,46),(0x1ecc3,21,49),(45078,24,29),(7922,24,39),(987,24,40),(0x29529,24,47),(0x3d6c4,24,49),(43206,24,50),(0xbdadb,24,52),(0x37fdd,24,53),(0x5b88b,25,53),(7050,26,39),(0x46cc5,27,53),(42370,29,47),(0x9bc44,29,52),(0x2f3f6,30,53),(8976,34,38),(0x66c62f,34,46),(0x1a98e8,34,47),(0x65499a,34,48),(0xcb895,34,50),(0x42cb76,35,36),(0x1183a1,35,43),(0x477f1,35,44),(0x3ae03,35,54),(16340,36,38),(0x68cd9,36,44),(0x80ba7,36,50),(38,38,45),(85228,39,43),(1534,39,45),(0x21dda,39,46),(38381,39,48),(36509,39,50),(1042,40,47),(0x126f79,43,45),(0x487eb,43,52),(0xc9f6f,43,54),(0x1be6a1,44,44),(0x3051a,44,45),(0x113af3,44,49),(0x2b01d,45,45),(0x8640c,45,50),(0x2b0f0,46,46),(0x2b2871,46,52),(0x10a1c3,46,53),(0x8a72b,47,52),(0x2ce29,47,53),(0x9c92a,48,48),(0x206e59,48,49),(0x88f1b,48,52),(28113,48,53),(37336,49,50),(0x3eba6,49,52),(0xf3743,49,53),(0x1510c4,50,52),(0xb1396,50,53),(0x13e4c0,52,52),(0x2e320,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1164,![5,-14,12,-31,-16,20,31,26,15,-10,-11,-29,-40]),(1496,![15,-23,40,-13,-21,7,5,-34,-17,6,-14,21,7]),(37544,![1,-3,-2,1,0,2,2,-1,-1,-2,4,-2,2])]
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
theorem conclusion : AffineWireTree.Solves t1314 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1314

namespace W113Vega13.C00.N1316
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1316
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1316.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,76602,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201340133013006]⟩,⟨2,0x223a7,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020a350534052f052e052d0220021d0219040d14071415]⟩,⟨2,22081,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c0201350134012d020608]⟩,⟨2,93391,0x110101001120,[.raw 2 0x35ddf5f 8 0x132020130022204]⟩,⟨2,50708,0x101001010021,[.raw 2 0x377ddfd 10 0x1350201340224020306]⟩,⟨2,0x1a88f,0x201001010011,[.raw 2 0x3f7ddf5 12 0x1350201340131012d020c08]⟩,⟨2,36180,0x110120101100,[.raw 2 0x35df75f 10 0x1340131012d06013002]⟩,⟨2,0x1cce3,0x210110101100,[.raw 2 0x3dd775f 12 0x1340131012d060135020c04]⟩,⟨2,99155,0x100101211000,[.raw 2 0x37ddd7f 23 0x131020534052d052c0a22021d021902160215020e0f13]⟩,⟨2,61798,0x100101211001,[.raw 2 0x37ddd7d 8 0x131020004013402]⟩,⟨2,0x19d93,0x120101011001,[.raw 2 0x37ddd7d 6 0x13302013402]⟩,⟨2,87336,0x1211010000111,[.raw 2 0x1d77fd5 12 0x1350134012d020c08013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1316.length) := [(21178,0,0),(42185,0,1),(42324,0,2),(42104,0,3),(42088,0,4),(42356,0,5),(42280,0,6),(42217,0,7),(42526,0,8),(42444,0,9),(42212,0,10),(42063,0,11),(42024,0,12),(21145,1,1),(42175,1,2),(42333,1,3),(42386,1,4),(42177,1,5),(42242,1,6),(42270,1,7),(42036,1,8),(42099,1,9),(42293,1,10),(42387,1,11),(42467,1,12),(21079,2,2),(42086,2,3),(42219,2,4),(42388,2,5),(42337,2,6),(42257,2,7),(42427,2,8),(42496,2,9),(42198,2,10),(42072,2,11),(42094,2,12),(21287,3,3),(42511,3,4),(42008,3,5),(42197,3,6),(42323,3,7),(41743,3,8),(41794,3,9),(42370,3,10),(42678,3,11),(42744,3,12),(94922,3,13),(0xa3989,3,44),(0x9f432,3,45),(0xf8568,3,53),(21244,4,4),(42035,4,5),(42134,4,6),(42274,4,7),(41791,4,8),(41804,4,9),(42325,4,10),(42568,4,11),(42673,4,12),(21219,5,5),(42291,5,6),(42187,5,7),(42703,5,8),(42620,5,9),(42126,5,10),(41898,5,11),(41791,5,12),(21138,6,6),(42216,6,7),(42393,6,8),(42360,6,9),(42207,6,10),(42142,6,11),(42065,6,12),(0x7592ec,6,36),(21145,7,7),(42160,7,8),(42165,7,9),(42305,7,10),(42329,7,11),(42373,7,12),(21566,8,8),(43032,8,9),(42035,8,10),(41575,8,11),(41370,8,12),(21436,9,9),(42080,9,10),(41687,9,11),(41506,9,12),(21176,10,10),(42442,10,11),(42476,10,12),(21395,11,11),(42886,11,12),(21554,12,12),(0x15f715,12,35),(0x12b980,12,44),(0x9411a,12,45),(0x25d97,12,48),(0x19b13,13,44),(4088,13,45),(53569,13,50),(27013,13,53),(0x26efd,15,44),(0x4e7ce,15,45),(23075,16,22),(0x381bc,16,45),(91545,16,47),(0x5fbc2,16,50),(0x5da06,17,44),(0x2dbc9,17,53),(0x2ecb0,18,44),(0x3ba33,18,53),(9724,20,45),(0x30266,20,46),(89942,21,36),(0x1c497,21,49),(0x19b70,22,24),(22982,23,29),(30750,23,43),(0x6d892,23,45),(57131,23,46),(0x3686f,23,49),(0xfb9cd,23,52),(0x44344,23,53),(0x300f2,24,49),(0x4346c,24,50),(18334,24,51),(8787,24,53),(0x455ca,25,49),(0x46244,29,50),(0x3fd1f,31,44),(75074,32,45),(37127,33,44),(0x4cf15,33,45),(0x74f7b,34,47),(0x31b144,35,36),(2602,35,39),(0x13f83b,36,46),(0x6d383,36,50),(0x3597c,36,51),(0x1f640,37,47),(69515,37,48),(23261,38,49),(8377,39,47),(26783,39,50),(17954,39,51),(23798,40,45),(0x1bfad,40,48),(16077,40,49),(41475,40,50),(53200,40,51),(26262,42,49),(0x20b22,44,49),(0x23ec5,44,51),(0x512bb,44,53),(0x11cf95,45,49),(0x20bdf,45,51),(0xf1372,46,49),(0x60cbc,47,52),(0x11a1d7,48,53),(0xd2efd,49,49),(0x705bb,49,53),(0x139815,50,53),(0x1fad97,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(504,![11,-9,9,-23,-20,20,7,-5,40,34,-10,-30,-39]),(37018,![1,-3,1,-4,0,2,2,1,-1,-3,-1,1,0]),(35863,![3,-3,-4,2,3,4,-3,1,-4,1,3,-2,-3]),(36308,![1,4,2,-1,-3,2,-3,2,-3,0,-3,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t1316 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1316

namespace W113Vega13.C00.N1322
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1322
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1322.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,10002,0x100111200,[.raw 2 0x3fdf57f 22 0x13802012a01290128012701261421141a460e01af11]⟩,⟨2,69856,0x1000100111200,[.raw 2 0x1fdf57f 17 0x12c020a38052f0a23041b040e020d0f0d]⟩,⟨2,43136,0x100121100,[.raw 2 0x3fdf75f 22 0x1380202290128012701261421141a0a0e3c0d01af11]⟩,⟨2,70462,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c020539143805310a2f052d1423041d061b02190218100d2317]⟩,⟨2,36401,0x110100121100,[.raw 2 0x35df75f 8 0x12e020b04013002]⟩,⟨2,0x3dd1b,0x110120101100,[.raw 2 0x35df75f 13 0x139012d012b01250209013002]⟩,⟨2,0x28eb0,0x120101011001,[.raw 2 0x37ddd7d 6 0x13302013402]⟩,⟨2,49386,0x111011000211,[.raw 2 0x3575ff5 17 0xa38052f0a23041b040e020d0f0d012c02]⟩,⟨2,42812,0x1111011000211,[.raw 2 0x1575ff5 22 0x12a01290128012701261421141a460e01af11013802]⟩,⟨2,83578,0x1011010200111,[.raw 2 0x1d77fd5 23 0x53a05370534052d0a22021902160415020d1413013102]⟩,⟨2,0x2a298,0x110101001210,[.raw 2 0x35ddf77 12 0x1320201370130012d022308]⟩,⟨2,860,0x110200001111,[.raw 2 0x35fff55 10 0x13a0201380130012506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1322.length) := [(4266,0,0),(8840,0,1),(9110,0,2),(7762,0,3),(8611,0,4),(8510,0,5),(9711,0,6),(8913,0,7),(9375,0,8),(8410,0,9),(8955,0,10),(9069,0,11),(9107,0,12),(4290,1,1),(8607,1,2),(8757,1,3),(9611,1,4),(8473,1,5),(9101,1,6),(8572,1,7),(8811,1,8),(8614,1,9),(8641,1,10),(8771,1,11),(8780,1,12),(4241,2,2),(8661,2,3),(9461,2,4),(8635,2,5),(8985,2,6),(8658,2,7),(8838,2,8),(8781,2,9),(8692,2,10),(8712,2,11),(8562,2,12),(4041,3,3),(9001,3,4),(9046,3,5),(9839,3,6),(8585,3,7),(9594,3,8),(8783,3,9),(8524,3,10),(8662,3,11),(8503,3,12),(2663,4,4),(9115,4,5),(8706,4,6),(10668,4,7),(9150,4,8),(9843,4,9),(10658,4,10),(9784,4,11),(8720,4,12),(3756,5,5),(9575,5,6),(9150,5,7),(9124,5,8),(8243,5,9),(9560,5,10),(9493,5,11),(8757,5,12),(3647,6,6),(8747,6,7),(7904,6,8),(9155,6,9),(8576,6,10),(8425,6,11),(9052,6,12),(3799,7,7),(8625,7,8),(8558,7,9),(7497,7,10),(8089,7,11),(8980,7,12),(4117,8,8),(8939,8,9),(8546,8,10),(8640,8,11),(9059,8,12),(3968,9,9),(8519,9,10),(8931,9,11),(9154,9,12),(3635,10,10),(7850,10,11),(9111,10,12),(4064,11,11),(8649,11,12),(0x1822b4,11,58),(3999,12,12),(79342,12,24),(0x114135,12,45),(0x791d4,12,48),(0x173b2c,12,56),(0xbeab3,12,57),(87042,13,18),(0x19dc7,13,45),(35197,13,48),(0x72532,13,58),(0x1fc4e2,14,36),(24864,14,39),(0x851ff,14,58),(0x1ebd1,18,34),(42061,18,54),(0x4d54c,18,55),(53007,18,56),(40853,23,29),(21475,23,34),(98790,24,58),(0x4a475,29,36),(4025,29,39),(0x5de41,29,45),(0x201e0,29,48),(0x64ca6,29,49),(0x58d9e,29,50),(0x1b9e1,29,51),(53785,34,39),(39522,34,40),(0x1cbacd,34,44),(0x15a849,34,45),(0x192577,34,48),(0x17d76d,34,56),(0x3a47a2,35,36),(0x746bb,35,48),(0x3a670,35,58),(13077,36,38),(0x2146c,36,49),(0x19ba8d,36,50),(0xc00d7,36,51),(0x3f9217,36,56),(33219,37,39),(0x4fb4c,37,50),(3098,38,58),(208,39,42),(26108,39,45),(43416,39,49),(4148,39,54),(51332,39,57),(70230,40,45),(62227,40,48),(26287,40,49),(65954,40,54),(0x43a7f,43,58),(0x97370,44,45),(0x169edb,44,49),(0x707fb,44,54),(0x48336,45,49),(0x56935,45,54),(0xbf37f,45,57),(0xe5121,45,58),(0x71f83,47,55),(0x15e518,48,52),(0x10167d,48,57),(3574,49,49),(65168,49,51),(97267,49,56),(0x190427,52,58),(0x116e4f,53,55),(0x26d745,54,56),(0x42ddb,55,56),(0x842ba,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(112,![12,-4,-4,-40,-21,32,25,-6,13,-13,17,-33,-14]),(195,![21,6,0,15,-17,19,-21,-4,-12,40,0,-10,-16]),(279,![40,-28,-35,-6,33,-4,7,-11,-2,4,-3,11,-6]),(1334,![17,9,-5,-31,-26,40,-8,9,6,13,0,-24,-26]),(672,![16,8,8,28,-6,16,-40,2,-24,2,-7,-2,19]),(0x1c52a,![3,2,-4,-2,2,-2,1,3,-2,-1,2,-3,2]),(433,![3,4,1,14,-40,-19,0,33,2,6,39,22,-8])]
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
theorem conclusion : AffineWireTree.Solves t1322 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1322

namespace W113Vega13.C00.N1323
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1323
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1323.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xb5178b224eeaa773cc71c,0x10010201110,[.raw 2 0x3df7f57 23 0x13902053a0537052d0a240a23021d02130412020e0f13]⟩,⟨2,0x80bec3a625788cecef810,0x100101211000,[.raw 2 0x37ddd7f 23 0x131020534052d052c0a22021d021902160215020e0f13]⟩,⟨2,0x3e47dc63be36023ce38ac,0x110101021001,[.raw 2 0x35ddf7d 10 0x1330201340130012b06]⟩,⟨2,0x54e8b040c05c1a292056a,0x120101011001,[.raw 2 0x37ddd7d 6 0x13302013402]⟩,⟨2,0x7968fbfdab9dc24203c8,0x1100100121100,[.raw 2 0x17df75f 25 0x12c020b040a3a0a39053805330a30052d061d0216020e0f13]⟩,⟨2,0xb1d27c3115ebfa698fb78,0x100111200,[.raw 2 0x3fdf57f 22 0x13802012a01290128012701261421141a460e01af11]⟩,⟨2,0x5a76d9b88fb58ec9edd22,0x110100121100,[.raw 2 0x35df75f 8 0x12e020b04013002]⟩,⟨2,0x4727654b6c95e032f3302,0x110120101100,[.raw 2 0x35df75f 13 0x139012d012b01250209013002]⟩,⟨2,0x1a5cfb939d3230b077a0e0,0x100211100,[.raw 2 0x3fdfd5f 27 0x138021933192f012a0329012764230a190a160a120a10140e7d17]⟩,⟨2,0xd71b335004e1a8833b2ee,0x1101101210001,[.raw 2 0x175ddfd 23 0x53a0537052d0a240a23021d02130412020e0f13013902]⟩,⟨2,0x25be4f4d9475f07109a0,0x110101001120,[.raw 2 0x35ddf5f 8 0x132020130022204]⟩,⟨2,0x9cb1f8079fa439b74565e,0x1021010100110,[.raw 2 0x1f777d7 6 0x13402013302]⟩,⟨2,0x2ba19b945dbc6f0276894,0x1001010120110,[.raw 2 0x1f777d7 10 0x1340130012b06013302]⟩,⟨2,0x19c47d20509189f2adc594,0x110120001110,[.raw 2 0x35dff57 8 0x13602013a020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1323.length) := [(0xf2688f86d5b6f5e4dc90,13,44),(0x4e2443305c8bf3229a36a,13,47),(0x19b49cf5716811758abf9a,13,54),(0x23cad5c9ec70af773b4b94,14,18),(0x36a39fdf30fe553d87364,14,22),(0x84e02d053f16e4b2a938d0,14,36),(0xf1b31f15c288b749b826,14,39),(0x3bc1a56923bc3d1f58316,14,42),(0x406706cb5a0e621bc704a2,14,47),(0x7fa8ce12d9c9f9dfa5768,15,44),(0x49252210cf252d5731834,16,45),(0x2eb3b88056ad8247f885d4,16,54),(0x4003980aa45ca3899a467e,18,43),(0x18da717ff54d59cab7a818,18,45),(0x1b55acd595d9add637974,18,55),(0x3c66066efe47474c645a,18,58),(0x53643d40ce547e7d12468,19,49),(0x1b7d3bdfc6a9e86f3d4c5e,20,57),(0xbf319ee0e41f5822bcdd8,22,22),(0x1f89de216769a3cab8a21c,22,45),(0x14de97879564c37d99aafa,22,52),(0x1603eb4a1df8aeaae8e946,22,55),(0x27a2612ad0a3c4d18b8994,22,58),(0x29ef08faab6c1de78f028a,23,58),(0x704b72f136e51cb9292ea,24,44),(0x2e655db65b740f3319384,24,51),(0x45f0b80aec3ecbe56987c,25,25),(0xa02435bd327736910d592,25,58),(0x8d253600ae3e705a17714,26,44),(0x1e9622f9fbd6b519e19480,27,49),(0x17cb4ee2479b2e39f392ac,29,36),(0xe8eb3b582e16f0fd95d8,29,39),(0x13bf875c67c8daffe0756,29,40),(0x3eb1a8ff630f77eff71ee,29,47),(0x12cf1d281d8d354c7edb3e,29,48),(0x6de8eafe39cad51f7b028,29,49),(0x1434a372856b95161e915a,29,51),(0x227f763b2f17ff0c58e6a2,29,54),(0xdcc70105d9e88be62b00e,29,57),(0x15c9dbd2ecccc2f9659362,30,56),(0xeb583464dec9186ba6712,31,45),(0xd64dd079c62f77844756c,31,56),(0x128407f0b127f1f9b2d164,32,36),(0x9bbe69b42442b99053f6a,32,45),(0xde620526ac598b16fd21e,33,45),(0x22462d593c955bf3d57a4,34,39),(0xfe95aa41a3f2bfa35512,35,39),(0xbfdf75e6e8aff650be8d32,35,48),(0x73f0d10773b26567bd21a,36,38),(0x50784c9ac31d7472e46c,36,42),(0x3e958894f72705a422795,38,47),(0x261f395e596d1d2e51574,38,50),(0x15c28e12d8a8555d6bb28,38,57),(0xc7911a7258391ab06de,39,39),(0x27817b5a6143dba514623,39,45),(0x573375ef404da847923a7,39,55),(0x1c002861c80c13b03adac,39,58),(0x197cbf8e41b9a091868d,40,40),(0x90819bd04b6e667df8ca7,40,44),(0x2d0129d1526c70da18c8,40,45),(0x6d10eb71d811dddc7334b,40,47),(0x167df2583b4b3558a3c94,40,51),(0x41f83ec08afa1253eb54,40,54),(0x60fd8ba5b6b9b3f8c3904,40,56),(0x7e4a3407fa24014f0dd4,41,56),(0x56fd6482237b6d2e04d,42,42),(0x31d99d8b4f84c15b2cd1,42,45),(0xb6db5a2145a1f95fcfa5,42,49),(0x129f284aa879ed074f976,42,50),(0x7a50021447290887a9921,42,56),(0x353703b1e1b2ec356f443d,43,44),(0x1041df28db07407393cfde,43,49),(0x23b33fd42e4fe216ec7c94,43,50),(0x30eec993dee4a1ce576b0a,43,54),(0x164cc7c4403ab879b864fb,47,55),(0x1935363b4950d3454d8646,49,49),(0x2b63b8530342a9fa38d7e8,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1323 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1323

namespace W113Vega13.C00.N1324
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1324
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1324.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xcb3bb08fd8c88491bdc,0x100101211000,[.raw 2 0x37ddd7f 23 0x131020534052d052c0a22021d021902160215020e0f13]⟩,⟨2,0x5f31813a5a424deee18,0x110100121100,[.raw 2 0x35df75f 10 0x1340133012b06013002]⟩,⟨2,0x9463017b6cbd4e087d6,0x110120101100,[.raw 2 0x35df75f 10 0x1340131012d06013002]⟩,⟨2,0x311be1c7908cca62eca,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201340133013006]⟩,⟨2,0x1471381758244852c012,0x200111100,[.raw 2 0x3fff55f 12 0x1380201390134012f022408]⟩,⟨2,0x12b724408764cda0af4,0x110100101120,[.raw 2 0x35df75f 8 0x132022204013002]⟩,⟨2,0x55575418e1f0d50bea2,0x120101011001,[.raw 2 0x37ddd7d 6 0x13302013402]⟩,⟨2,0x759f240d17f4c38a186,0x1102101010001,[.raw 2 0x17dddfd 10 0x1390201380134012f06]⟩,⟨2,0x40afc658cb4810ebc3e,0x1101201010001,[.raw 2 0x177ddfd 12 0x1390201380134012f022408]⟩,⟨2,0x16fd051a70afc17c636,0x101201011001,[.raw 2 0x377dd7d 12 0x1390138012f060134022404]⟩,⟨2,0x76ed1a2ebf5f9386812,0x210110001110,[.raw 2 0x3dd7f57 8 0x136020139022304]⟩,⟨2,0x2170a0a2e5f8fa27106,0x1021010100110,[.raw 2 0x1f777d7 6 0x13402013302]⟩,⟨2,0x4c28d19b9a46eaa8e32,0x1012010100110,[.raw 2 0x1df77d7 10 0x1340201390138012f06]⟩,⟨2,0x26399e28dff2f41bf4c,0x12010101110,[.raw 2 0x3df7757 10 0x1380134012f06013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1324.length) := [(0x2296b43f038f3680f104,13,44),(0x1642be08294806bcddb0,13,47),(0x13ee4a48ebb668a78a88,13,50),(0x774dbc1cde42caec638,13,54),(0x7e4d47a14ad92e80,14,22),(0x23d4a33b9898d1e7d40,14,29),(0x2d6a1770c3a67f80a788,14,36),(0x278748ab7a779491ba8,14,39),(0x131ea3643ce97e2b95c,14,42),(0x1375f7ca249915192e40,14,47),(0xb6edc884db565d91862,15,47),(0x7c9016bae43fed946e8,16,44),(0x336adb7293d69bff518,16,45),(0x1be48a697b1d67cbcaa2,16,54),(0x9a7ce76cf95d33c9fd6,16,57),(0x8d4c641f55966648bc,18,43),(0x4bd5b2e3f3c333fe68,18,45),(0x1dc0f56015ac9bfd701e,18,57),(0x195c9902b3225f5f7d0,20,52),(0xf330335b6190a58e00e,20,56),(0x38de08dbced39ed2,21,42),(0x1a4f0347a0ef02b6637c,21,56),(0x7e23b62496b5b7f5a70,22,22),(0x34cfc507a8f3e343d40,22,24),(0x6cbd7c6bba069f92f00,22,44),(0x1524ba5aec62941d8864,23,35),(0x401c58752edb7b757e2,23,56),(0x1e2e5f8e05081a3ce54,24,47),(0x61b1688c57355ef8fc8,25,25),(0x101d8f61f80b150c8c08,25,47),(0x530effed73c2b18d07c,25,53),(0xeba2d88b7a541406916,26,47),(0xd0127e8919b34ea6ac6,26,56),(0xd965b00077feab4350a,27,49),(0xb0c8ab1ec845beb16d8,27,50),(0x1a8bfd0cce3bbb3db60,29,29),(0xf4750a92ec23e0f670,29,39),(0x8552e19b35ff6ebf42,29,50),(0x9d08da0b3250cd35b52,29,51),(0x2247763828d65d88756,29,53),(0x29c7cef251f6af99544e,30,56),(0x23e088199ad2031c1220,31,35),(0xba626451a618958e5ea,31,45),(0x178a67a8e9af2aa4e1b8,31,49),(0x16336b133eb27b746bdc,33,45),(0x45cc7631c5c766329cb0,35,57),(0x82e0c2e7ab1e5522ee8,36,38),(0x9c2ae533bf2a323943,37,39),(0x4a32effe393858100ec,38,47),(0x4d824a266bb43b4335,38,56),(0xe44d4b6130128a6e1,39,39),(0x10b614330cc1cd87fbf,39,48),(0x66d542f497c4cb833b,39,55),(0x7e5d88f25ecef56ffed,39,56),(0x191e283f2566f86036,39,57),(0x1339953f779f3f4682,40,40),(0x170ba11de64dae920e,40,45),(0x85a8bb9122991f84bb,40,52),(0x300824ce0998df95234,40,54),(0x327bd710b6b46c6857f,40,55),(0x74a6922ccc3d11a3df,40,56),(0x63e9d162513283c4ce7,41,48),(0x288378525beca103358,41,50),(0x1ef38dd886de969c8e6,41,51),(0x1dc12a9ffbc3d0f388e,41,56),(0x18a7bac63afda7b56e,42,42),(0x38bb96ca89a70471982,42,56),(0x530bf1428cde0ae7937c,43,44),(0x10daaada8ac15b641852,43,50),(0x4cebc7fe479bf6e0541a,43,57),(0x1610cb63fc76fa21f093,44,44),(0xd1c71e9a1c14849257a,45,49),(0x129d9528299a09017a45,47,54),(0x4886e501262e00d809a0,49,49),(0x42e15157e85b5d72097,49,54),(0x299e35e5b7d66f9f96e3,51,54),(0x1457dcbd7e385ffd3c77,51,55),(0x3d9520f3726545eafb51,52,53)]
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
theorem conclusion : AffineWireTree.Solves t1324 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1324

namespace W113Vega13.C00.N1327
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1327
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1327.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x63adf338a64e9305c8c07e,0x110101001120,[.raw 2 0x35ddf5f 8 0x132020130022204]⟩,⟨2,0x1205b3dacde5b36b9c34656,0x120101011001,[.raw 2 0x37ddd7d 6 0x13302013402]⟩,⟨2,0x5225d5a1139fc0665fc4b8,0x110101021001,[.raw 2 0x35ddf7d 10 0x1330201340130012b06]⟩,⟨2,0xa78bebebaee6cb4f1c20da,0x200101111000,[.raw 2 0x3fdd57f 12 0x13102013a0137012f020008]⟩,⟨2,0x44af269d8f5c11bfdfd36e,0x100101211000,[.raw 2 0x37ddd7f 26 0x131021e3a1e371e2d01293c220c1d0a1a021918162215019115]⟩,⟨2,0x110293b9eac715278ea34c,0x1011010200111,[.raw 2 0x1d77fd5 26 0x1e3a1e371e2d01293c220c1d0a1a021918162215019115013102]⟩,⟨2,0x209f823a60911c92814b2a,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0x7b9ba8472b881870f9fb3a,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013802]⟩,⟨2,0xf057a844547781fc24cf0,0x1000100121100,[.raw 2 0x1fdf75f 32 0x12c02193a03db3901fa2f192d0429012601fa2301d21d5a1b1419280d03f417]⟩,⟨2,0x364ed6346c115781bea5a6,0x1021010100110,[.raw 2 0x1f777d7 6 0x13402013302]⟩,⟨2,0xcf4e32de11d48f3b77b2f0,0x1001010121100,[.raw 2 0x1f7775f 23 0x1390137012f06053a053314240a230221061d0219140f]⟩,⟨2,0x44799ae59c19615f950646,0x110120101100,[.raw 2 0x35df75f 10 0x1340131012d06013002]⟩,⟨2,0x34d87d7eef7546c9868796,0x1001010120110,[.raw 2 0x1f777d7 10 0x1340130012b06013302]⟩,⟨2,0x4f767a3709b918cb9a867a,0x110101020011,[.raw 2 0x35ddff5 23 0x53a053314240a230221061d0219140f01390137012f06]⟩,⟨2,0xc915c26a3e2c146c35536c,0x110101001210,[.raw 2 0x35ddf77 12 0x1320201370130012d022308]⟩,⟨2,0x32964ec8b7f96ce9891d26,0x110120001101,[.raw 2 0x35dff5d 10 0x12d0201340131013006]⟩,⟨2,0x649d39997de1c2ec057678,0x1210010000110,[.raw 2 0x1df7fd7 12 0x13a0201370131012f020008]⟩,⟨2,0xe2a157d8ae6c96fd895134,0x1210010000111,[.raw 2 0x1df7fd5 12 0x13a02000401370131012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1327.length) := [(0x4206056045bbbd4e176852,0,40),(0x456dfb0a4f4f1eef218b3e,13,45),(0x14fe1a4115b065c9b1e3174,13,48),(0x1d5775bd536db6a4d9b430,13,58),(0x6cdaeef326e00fbf6b58,14,18),(0x707a4aa1c46d72c7b4a760,14,25),(0x153aa45a0b506bc3d60e0ec,14,36),(0x16b437ea0a6fcb5ef49990a,14,58),(0x799726c657c68aa43a535e,15,48),(0x13b8ab2006b6aca4fd124aa,16,57),(0x6f9d4ebdc234f2518bec60,18,26),(0xc5d3241b8cd5a85f6e0364,18,29),(0x763908f6d372c4195a6d88,18,35),(0x1bf11a7c72b7f104e750fa4,18,43),(0xf8b55b9c8b544827c20a9c,18,57),(0x3fb6a19b174520654041dc0,18,58),(0x7db339c0853bc2dfa90180,19,51),(0x117c1a2bd5919b5abfc7e62,19,57),(0xef99e333c4ba5da3b57e6e,20,45),(0x1bc9f3ba77e97aac1055312,20,57),(0xdad2c908ac15293745654,21,23),(0x13093dc56d15583a1697618,21,25),(0x1092131bf42f61a30d2504,21,42),(0x2d98db5b9b34a4734689a0,22,24),(0x7ff806018fb3de152867c8,22,29),(0x42c2cebca85313859d93194,22,34),(0x7c973ea93e81b0f9f8554,22,40),(0x12990411c8cf4dc94cbe02,22,43),(0x23aad4a46af261c8ad98a90,22,45),(0x1dafc0d42530dfb2b96ebaa,22,47),(0x12fd81fe1e263c294449b8c,22,58),(0xf69983396b99cc1f4f0c98,23,55),(0x4678c199702e8768d6a558,24,26),(0x6985e7189a956b99a86866,24,43),(0x9fcd85ed2afb10f78466c4,24,57),(0x9570b15eb11e048ac279a4,25,55),(0x20c19296f77c09c64963068,26,43),(0x60a738d13e7fcf149e5bfc,26,47),(0x21458e150ebdd921defdde0,26,58),(0xf8af9b9a3c4c64dab8ea4,27,39),(0x13c907ecef7987ca96cc5a6,27,49),(0x1cdf45a34a3cf2d26a6b0d0,28,29),(0x20fc54184ef6eb3b2baaafc,28,34),(0x381a230233f01c77730da,28,47),(0x2ffbea2d58039831e3b6868,28,49),(0x1629f0aeec16bfff1fb214,29,33),(0xd9eace9e73064f7c0d80a,29,47),(0xf72dcdeda2c187cb970b6,29,49),(0x23287dbe3edff37b6cda13e,29,50),(0x1318156277896225664d832,31,46),(0x42e718ce0831945f867a728,31,58),(0x394b6dec6995536a01534c0,32,36),(0x151c4ce7ff4444f41e2d5ea,32,49),(0x75335925bc8d4bb71b2ad2,33,44),(0x164de2ba089324415b7a384,33,58),(0xe299e3707f17c17ab284c,35,39),(0x19a6b3c20835bfa40dd7d4,36,38),(0x67dea6e08b8b117391f744,38,45),(0x1179a5438cd47c6446b4d6,38,54),(0x211ce47f3d8094457abf0,39,39),(0xf19843c0db1b691aa099d,39,46),(0x3344652966ffe03e432c2d,39,50),(0xa8a35913b058f25a23a78,39,52),(0x6987db2f4e3c62c4a52424,39,55),(0x12f298c0635b0a6117655,39,58),(0xba4da0fda4d1fb4d4e23a,40,48),(0xa48c603b2606289a621a4,40,50),(0xe4b98562c08c8110e68f1,41,47),(0x2144cd60bcfdba52982f91,41,48),(0x2f1e03c407657f762b61a1,41,50),(0x12761acbbb08946d19512a,42,55),(0x23881113b0c965cae2faf61,48,58),(0x173ab638803630f104ffcef,58,58)]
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
theorem conclusion : AffineWireTree.Solves t1327 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1327

namespace W113Vega13.C00.N1329
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1329
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1329.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1b56458a286e8ea49c72e,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201380130012e06]⟩,⟨2,0x74a81ccaacac913a978802,0x100101211000,[.raw 2 0x37ddd7f 27 0x1310205370534052e052d0a241422021d041906160215060e1e17]⟩,⟨2,0x6c2f989c266274ea49d938,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013802]⟩,⟨2,0x69aa79b8aef2794490bfe6,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013802]⟩,⟨2,0x236be60f788edfad9a5eac,0x1000100211100,[.raw 2 0x1fdfd5f 25 0x12c02143b053805360a2f052d052546230c1d041b04191e15]⟩,⟨2,0xf23bd9528453093cfdba2a,0x1000210101100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x1ca41119a6c7149d4aac12,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13b02012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x20f7d65f6b8ecb3d6da0,0x110120101100,[.raw 2 0x35df75f 10 0x1340131012d06013002]⟩,⟨2,0x4afc61930404c188e6432e,0x120101011001,[.raw 2 0x37ddd7d 6 0x13302013402]⟩,⟨2,0x540b4df8d5f42e061d494,0x1001010110201,[.raw 2 0x1f775fd 12 0x1370130012d022308013202]⟩,⟨2,0x452886b7e83eb9b88e658,0x1001010120110,[.raw 2 0x1f777d7 10 0x1340130012b06013302]⟩,⟨2,0x1fd400b6968580eaec1094,0x1021010100110,[.raw 2 0x1f777d7 6 0x13402013302]⟩,⟨2,0x567c011cdeeb45a68e15b0,0x1001010110021,[.raw 2 0x1f775fd 8 0x130022204013202]⟩,⟨2,0xd6bd23ee51fc2f6411728,0x110101001120,[.raw 2 0x35ddf5f 8 0x132020130022204]⟩,⟨2,0x4fa18744bd0d8a26edb146,0x110101001210,[.raw 2 0x35ddf77 12 0x1320201370130012d022308]⟩,⟨2,0x57eeb6d6269f2cd35b0a6,0x111021010011,[.raw 2 0x357ddf5 19 0xa39052f0a23061d021b020d0a070f0f013b02]⟩,⟨2,0x16325a25688198b4116c24,0x1011010020111,[.raw 2 0x1d77fd5 21 0xa3905340530052d052c061d0216020e0a11013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1329.length) := [(0x27e505800a5bfb5d4f5a14,3,40),(0x392ed84c89dc346e7e93d0,13,18),(0x77b7076049f866540c3562,13,47),(0x13f250c76c844825eacce4,14,16),(0x3937a85c2da93c60de62e,14,39),(0x1c9f55fd09e76cb2916f5a8,14,56),(0x3c57b7f485c5c7c5327b84,15,22),(0x14adf41b2353858d86d084,16,45),(0x22f1d38a7a2df9ccb5bffe,16,47),(0x1400bc4a07a10b237df237c,16,57),(0x325e18938a29afa6d90724,17,18),(0x5628f4614674f0b6883b0,18,24),(0xebcf434ce795ee952d6944,18,43),(0x8b59d100fffbce8e04e326,18,47),(0x80fe60933e6586a1d7b722,18,54),(0x12440a339779a5c83c780e2,18,57),(0x66d5784040d37e3f226d18,19,55),(0xbafa15030c64e4b20d4ac8,19,57),(0xead799c317911596f784,20,43),(0x6a1cb18ee7ed1eca0678,21,42),(0x3ce8ef0e03eeb2f2d5d968,21,59),(0x9e0bd5a1d12221df28ebe4,22,22),(0x77de5b5bfcb8a72ead4c68,22,24),(0x70c237ecf9e34689714e2c,22,43),(0x4373ecf6329d5d157a5206,22,45),(0x29a008b0271bdc6273c540,22,46),(0x1a6a93343aedf2f75709c2,22,55),(0x155e3db0025ccdaacf992c,22,57),(0x202c84500adb031d512fc6,23,43),(0x25b78ce0fa452776606c114,24,34),(0x46f61e1af6ab8a517152de,24,47),(0x1e742e463eec4067eca430,24,49),(0x4daf6284ea6e969989af4,25,25),(0x58c2193d33c43a658827b0,25,55),(0x532b554317da90649532f8,25,57),(0x1787b1da76657c8c6ecada4,26,34),(0x6378c6357a62cf4b847bbc,27,59),(0x19a373b180672e86d5317a0,28,29),(0x497f58876d832ae8ab4c1a,28,43),(0x30808d06db8758fbdef69c,29,32),(0xc3e076e96e722bfc905d4,29,39),(0x3e6bb281719ccbdaff086,29,42),(0x9128eb6cbb0701568f7e0c,29,55),(0x507b29f0d19fe74598065a,31,43),(0x27977be324259fcf9b9b56,31,45),(0x1bc42a107fbedad0b822f8,33,34),(0xbc9165c2ed58863ca74070,33,43),(0x11b9d6f032707bdf3a0742,33,44),(0x618b36f64ffbac240736,33,45),(0x12cb8af3b72d05ba9db3bc,33,59),(0x78cef8d4ff75ed12569c,34,38),(0x23b331ecf58d079bbc0316,35,38),(0x55b41526bf97a38fbfdf22,35,41),(0x21f10d20bed26015102a60,35,42),(0xaaaf2ad56fca84ef6a50a,38,47),(0xdcbb3c99ea52e605e8bd3,38,49),(0x25fea76ac6ce10a236f87,38,50),(0x535f9535b150edaf7d2225,38,59),(0x16b65ef1d3fdb3a984199d,39,43),(0xace2e9ad5e60f8e600f12,39,47),(0x8c3d81814df8d33d36ab9,39,48),(0x13c140b6f61db20f7ed16d,39,50),(0xbeab2d8af03ca82afab3c,39,55),(0x6ce9ff9215183520343da,40,43),(0x8ef5798593466f27691dd,40,44),(0x3cbbc63b9ca8dbc86d1170,40,57),(0x1490bd5d6d6f38b2e214d1,41,58),(0xcb8b5c96a113b1120d56c,42,46),(0x16ef4edbc4da66a0013fa2,42,50),(0x4f5fbb9b21520f1496bb2,42,55),(0x16a85ed4e41af1a890c028,42,58),(0x2cefe69c25b63ba9f13f41,42,59),(0x97d03606329c2c486184b9,43,47),(0x17af26c3c1ddce443576d7,46,46),(0x630e92e13abc56acbe6b91,55,58)]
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
theorem conclusion : AffineWireTree.Solves t1329 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1329

namespace W113Vega13.C00.N1330
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1330
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1330.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xa7659e4a1245359f4c,0x100101211000,[.raw 2 0x37ddd7f 27 0x1310205370534052e052d0a241422021d041906160215060e1e17]⟩,⟨2,0x14959812d57b23879f6,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502013b02]⟩,⟨2,0x76d700d7de26d6b6a6,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c02013b020704]⟩,⟨2,0x3880de81873d1b8e0,0x110101001120,[.raw 2 0x35ddf5f 8 0x132020130022204]⟩,⟨2,0x7c8de6ee819089a444,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013802]⟩,⟨2,0x17defe7b330fb4f746,0x200100111100,[.raw 2 0x3fdf55f 6 0x12b02013802]⟩,⟨2,0x86aa284375e3bc1ec0,0x120101011001,[.raw 2 0x37ddd7d 6 0x13302013402]⟩,⟨2,0x94ba14fd0194d69a6,0x110101021001,[.raw 2 0x35ddf7d 10 0x1330201340130012b06]⟩,⟨2,0x53f44915be4b84bf42,0x110101020011,[.raw 2 0x35ddff5 10 0x13b0224040139020904]⟩,⟨2,0xa20dd7b61ecbb805ba,0x110101001210,[.raw 2 0x35ddf77 12 0x1320201370130012d022308]⟩,⟨2,0x293d60b3007530e018,0x100101121000,[.raw 2 0x37dd77f 21 0x131020a3905340530052d052c061d0216020e0a11]⟩,⟨2,0x22dcfb2ccb2f1ed4c2,0x2111011000011,[.raw 2 0x3575ff5 6 0x13802012c02]⟩,⟨2,0x18a9a323f6341f23aa,0x1011010200111,[.raw 2 0x1d77fd5 27 0x5370534052e052d0a241422021d041906160215060e1e17013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1330.length) := [(0x22d5896c504c5bffa88,11,18),(0x10be54d619f3f963fc8,12,14),(0x754274015ee352cb04,13,45),(0xca316b9d83a332141a,13,47),(0x63cacac2a721febe2c,14,44),(0x6b349a08715dc31fc,15,45),(0x18301e631ca980e028,16,44),(0x28d3a504f391791fe60,16,57),(0x6902da3df4fc9808b2,17,45),(0x13311b2de3ab129b004,18,43),(0x5b8cea9c1edcd079e6,18,44),(0x4223fbed21dabd6bd6,18,50),(0x36b925dbcd2dc56bd26,18,57),(0x48d52e395d5918e778,19,57),(0x10c1a1b40cd045ba492,20,45),(0x195bae106dcf0c4bc18,21,36),(0x382e45cce5b0ebd368,22,22),(0x4ad8f83f1cc0a0e10cc,22,34),(0x4caa12ab655f6b6e2,22,39),(0xe2fa787d31592241de,22,45),(0x6f504cb8384e27c658,22,55),(0xfca6b244566654d830,24,34),(0xba1f8b464ceb3de26,24,43),(0x1bdf1e2e55ad63b268,24,47),(0x4dbed32c1bff68cd7a,25,53),(0x84a457ac2e898d3fe4,26,45),(0x1de836c90f8c6854bb4,27,49),(0x7b6b336dd2d3620dc6,28,45),(0x75d5e8c3e79a4e4a9c,29,29),(0x5abc7d31ff15cfe7d6,29,45),(0x13fa99b86714b79c3e,29,47),(0x1bbd9f8713591ede2e4,29,49),(0x1dc87776a3b197f0b66,29,50),(0x4c63d80cfb756eca16,29,51),(0x15b3ec5b38e73f1dfc2,29,58),(0x271a6b6aa1166bf0750,32,36),(0x83e84c3c735a7f3286,33,45),(0x1bf76bd92357dd9f1e,34,57),(0x47ef2e8f545f827e506,34,58),(0x14c5590500aeedee5190,35,36),(0x2869002b5886344e82,35,39),(0x61a6e712dc27142c3ac,35,48),(0x46ce84329c8d1eae678,36,46),(0x7d4ed970fc4733770,38,45),(0x111e4d1784bd8392e1,38,49),(0x142722eb35d6703d4,39,39),(0x9b940a0207183b3d,39,42),(0x1aac5175d3ec3720a,39,43),(0x2e026a11d782fc760e,39,44),(0x197732f24f5befc882,39,50),(0x76a4c1604fa2b0cf,39,55),(0xae556d21df5f67e04,39,58),(0x16043a5870fb8271c,40,43),(0x947819b31eec20fa0,40,44),(0x265a784825ccc62d60,40,47),(0x113a46c06d94247003,40,49),(0x1201b54a8e35d74a4,42,42),(0x2a23882af872f8eb5a,42,50),(0x23d97079c1a15b98954,43,44),(0x14eb01e04f7d1b93408,43,47),(0x329bc5474ec207bd3e7,43,54),(0x1eceaaab6a1931db09,44,45),(0x7911df1df89c52c0b1,45,46),(0x16038887085028e7a69,45,59),(0x30a9982fcd64134d8a,47,47),(0xfcbe990340491727d,47,54),(0x3777af814028ed869a3,47,59),(0x19ffff196c03761b801,48,49),(0xb1aed1d5b4492bebce,48,57),(0x46ad51552b046a4d47f,48,59),(0x2494281fcf5a8c96a85,49,49),(0x134a2a4e00688c15ec1,49,51),(0x17564f1bcd90580b9f3,52,58),(0xa75833a12b7be9f74d,53,58),(0x1ac69aa1c6d4a629888,54,57),(0xfb03180b9adb0e5e5a,54,58),(0x4b91b1a3a1e72886e6e,54,59),(0x5b9ca9f6c3a2de342aa,55,58),(0xdeddeff3a686a5c652,56,57)]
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
theorem conclusion : AffineWireTree.Solves t1330 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1330

namespace W113Vega13.C00.N1331
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1331
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1331.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x451e3,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013802]⟩,⟨2,34132,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201340133013006]⟩,⟨2,0x24e62,0x100101211000,[.raw 2 0x37ddd7f 23 0x131020534052d052c0a22021d021902160215020e0f13]⟩,⟨2,88996,0x110101001120,[.raw 2 0x35ddf5f 8 0x132020130022204]⟩,⟨2,43232,0x110120101100,[.raw 2 0x35df75f 10 0x1340131012d06013002]⟩,⟨2,0x2dae2,0x120101011001,[.raw 2 0x37ddd7d 6 0x13302013402]⟩,⟨2,2268,0x110101001210,[.raw 2 0x35ddf77 12 0x1320201370130012d022308]⟩,⟨2,42840,0x110110201100,[.raw 2 0x35d7f5f 16 0x1340131012d0601390130012c022308]⟩,⟨2,26683,0x101201010011,[.raw 2 0x377ddf5 10 0x1390130012b06013502]⟩,⟨2,38100,0x110110001120,[.raw 2 0x35d7f5f 12 0x1360201390130012c022308]⟩,⟨2,27436,0x1010210101100,[.raw 2 0x1df775f 10 0x1350201390130012b06]⟩,⟨2,74961,0x1211011000011,[.raw 2 0x1d75ff5 6 0x13802012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1331.length) := [(21007,0,0),(41785,0,1),(42055,0,2),(42071,0,3),(41426,0,4),(41981,0,5),(41545,0,6),(41771,0,7),(41731,0,8),(42408,0,9),(41925,0,10),(41572,0,11),(41833,0,12),(20899,1,1),(41872,1,2),(41962,1,3),(41749,1,4),(41854,1,5),(41716,1,6),(41810,1,7),(41890,1,8),(42135,1,9),(41838,1,10),(41659,1,11),(41806,1,12),(21284,2,2),(42295,2,3),(41096,2,4),(41962,2,5),(41509,2,6),(41226,2,7),(41909,2,8),(43243,2,9),(41364,2,10),(41788,2,11),(41700,2,12),(20759,3,3),(41626,3,4),(41837,3,5),(42001,3,6),(41484,3,7),(41752,3,8),(41607,3,9),(41218,3,10),(42536,3,11),(41958,3,12),(0x11160d,3,13),(0x182518,3,34),(0x1aa089,3,43),(1743,3,45),(0x391951,3,54),(0x4a4b1,3,55),(21262,4,4),(41660,4,5),(42066,4,6),(42336,4,7),(41915,4,8),(40905,4,9),(42247,4,10),(41615,4,11),(41780,4,12),(20948,5,5),(41693,5,6),(41796,5,7),(41672,5,8),(41960,5,9),(41924,5,10),(41738,5,11),(41864,5,12),(20983,6,6),(41863,6,7),(42079,6,8),(41776,6,9),(41906,6,10),(41797,6,11),(41673,6,12),(21204,7,7),(41597,7,8),(40849,7,9),(42436,7,10),(41518,7,11),(41964,7,12),(21010,8,8),(41647,8,9),(41426,8,10),(42326,8,11),(41775,8,12),(21244,9,9),(40541,9,10),(42941,9,11),(42015,9,12),(21150,10,10),(41789,10,11),(42198,10,12),(20754,11,11),(41422,11,12),(20876,12,12),(0x6706a,12,48),(0x7a767,13,45),(29662,13,47),(0x75dea,13,49),(50976,13,51),(0x4dc8f,14,57),(24159,22,24),(0x4c04c,22,55),(0x1eea3,23,54),(47028,23,55),(2363,24,39),(0x58278,24,44),(99057,24,53),(58502,24,57),(93569,29,45),(0x11a1ea,29,48),(0x3da92,29,49),(0x90979,32,49),(0x362708,34,35),(0x18f261,34,46),(0x1827c8,34,47),(0x11352a,34,48),(0xb90cd,34,50),(0xb68c5,35,36),(2557,35,40),(0xcf2fc,35,44),(0x5118c,35,45),(0x2c33c6,35,48),(0x1571af,35,57),(0x1b045f,36,46),(0x9888b,36,50),(0xf94d5,36,55),(3868,38,49),(9634,39,50),(7987,39,55),(5834,40,46),(31137,40,48),(23231,40,50),(15390,40,51),(0x20fa05,43,44),(0x124662,43,45),(0xd9e44,43,49),(0x288858,43,57),(0x4307f,44,46),(0xf666b,44,48),(0x5d3b3,44,54),(0xb1023,45,46),(0x39bfa,45,47),(0x1d685,45,49),(0x592f1,45,52),(67750,45,55),(0x22179,46,49),(16504,46,53),(0x17f9d9,46,57),(0x31ab4,47,55),(0xc2808,48,49),(0x25a7e,48,52),(51942,48,57),(0x2bf30,49,49),(0x26c27,49,54),(0xd85fc,49,55),(0x813e2,50,54),(0x2a315,50,56),(0x12a171,50,57),(31394,51,51),(0x2f40e,53,54),(0x4408f,53,55),(0xe8709,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(49543,![0,0,2,-3,-3,2,3,2,3,-1,-2,-4,-3]),(575,![14,9,18,-32,0,2,9,-5,-15,-40,-25,38,17]),(281,![10,4,31,10,-26,3,-5,-26,3,40,-26,14,-3]),(19062,![3,0,2,-1,-3,2,-3,2,-4,0,3,-2,2]),(121,![33,3,16,-10,-30,22,-29,20,-40,3,30,-24,22])]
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
theorem conclusion : AffineWireTree.Solves t1331 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1331

namespace W113Vega13.C00.N1334
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1334
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1334.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x15a12fcc4151d620,0x100101211000,[.raw 2 0x37ddd7f 17 0x1310205381422021d02180415020e0f0d]⟩,⟨2,0xf7a3bfd008d3154c0,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020a390a30052f0a2b0a23041d020e040d0f11]⟩,⟨2,0x781a0e303aa185208,0x111011002011,[.raw 2 0x3575ff5 6 0x12f02012c02]⟩,⟨2,0x85adf191463e8171e,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201340133013006]⟩,⟨2,0x10c290b9cf7dd8afee,0x10120101100,[.raw 2 0x3ddf75f 8 0x139020130020b04]⟩,⟨2,0xcb928a991a1d4c5f4,0x1010010002111,[.raw 2 0x1df7fd5 8 0x138020131020904]⟩,⟨2,0x75ec76ffda638f20c,0x111011020011,[.raw 2 0x3575ff5 21 0xa390a30052f0a2b0a23041d020e040d0f11012c02]⟩,⟨2,0x9f630a692381471f6,0x120101011001,[.raw 2 0x37ddd7d 6 0x13302013402]⟩,⟨2,0x85adf191463e8171e,0x110101001120,[.raw 2 0x35ddf5f 8 0x132020130022204]⟩,⟨2,0x225f23d3059e5654c,0x1011010200110,[.raw 2 0x1d77fd7 8 0x134020131020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1334.length) := [(0x5e62e3638dbfa023aa,0,54),(0x2b31cda1a625984800,9,24),(0x70f85ea05aa7766dc,9,39),(0xe1c2ef5af07793edea,12,43),(0x536433edbcbb8694c,13,29),(0x625a4b56f64a65172,13,47),(0x3e19af443dd2fb0d6e,13,55),(0x187c3bcd0f2bf8320c,13,56),(0x91d197a21d0b2bc6c,14,18),(0x107ea694d0a2de8888,14,19),(0x14e7ec291e730ef846,14,44),(0x1f138de8f23da5b88c,14,56),(0x115be3fbaef8f41f16,16,43),(0x687e2e8d29ee3b28,16,48),(0x74658aee924b77d86,16,56),(0x11c4b41835db69a60,18,43),(0x1e7e887f409441d1a0,18,46),(0x5974c320a9ee94a65c,19,35),(0xf529b2cb4fc6ed9a,19,43),(0x718438c20f3c4dc2e,20,57),(0x125ec85a0aca2195a4,21,34),(0xb5ff6649b14020de4,21,36),(0x42afccc3aa005d9c6,22,45),(0xe249929ac5950c17a,22,48),(0x130fe4ae35a4641d1c,22,55),(0x1602e576ffa3432f66,22,57),(0x407e8184df6a9b0fa,23,57),(0x16d4275eb53de5584,24,29),(0x17d7a9879f66812920,24,49),(0x6836eecf187eee644,25,25),(0xa7c2b786b54999adc,25,29),(0xbae4b82cc4fd83bc,25,42),(0x69f6abe1d028ea268,25,45),(0x812425c040f9b7550,25,55),(0x5adc7bd76700a9e38,26,54),(0x311b91b078e359fac,26,55),(0x13739098752fb7d974,26,56),(0x2d0593af3adacc8190,27,34),(0xeaf96112a0cff78a,27,39),(0x715d1f19e2220e7c,27,42),(0x2ed0cad818e6b614c,28,48),(0xc1a51801078b40b74,29,29),(0x10ff9b2b4a5aeb7668,29,31),(0x1a32a70919984ecb0,29,32),(0x225b2eacb880238e,29,38),(0xc83276daed1ec45e,29,40),(0x7224d08a91dfafb64,29,46),(0x190ff8b13febc76d2c,29,48),(0xe0bfd8dcba03c526,29,55),(0x1c3b138de9196bbb6a,29,57),(0x80055b85f79e9e3ac,33,36),(0x3bcb52e7e31fc5140,33,54),(0x2ca7429877c261397c,34,35),(0x1907806bc44080d160,34,45),(0x70295d678c68ab6136,34,48),(0xa8dda3d47fb6a4ff8,35,36),(0x152b15886232e72e68,35,45),(0x3195b5a5b8739bc316,36,46),(0x2d6c83973009a5d8c0,36,50),(0x1f8cf3257ce08a08f,38,49),(0x495a66b6411f5a57,39,48),(0x28911822b86402cb3,39,50),(0x3aab52cb8187846ef,40,48),(0x183ca16943a21ae29,41,55),(0x2394160a5d97445bc,42,50),(0x2b9d6eed6830d390b,42,56),(0x2980d83a34d3085b5,42,57),(0x26d8dc3feffa2994e1,43,44),(0x18d4666a58c4700627,43,56),(0x6f7f736c609bdf4e7,44,45),(0x17cb8311e79ca1cf56,45,46),(0x18263835574b541539,45,49),(0x622442ea48d9e572c2,46,54),(0x9dc27659c6b5a1fed,46,55),(0x300ed09e6f078cbe63,47,54),(0x62eea85100b4950808,48,52),(0x25e4332af72c90bebb,49,51),(0xaa90ff863273f2690,50,54),(0x89b90077589842e5e,52,55),(0x12bf857853c47cbf81,54,56),(0xf6556314416309c73,55,56),(0x3309e390399ff9081a,57,57)]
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
theorem conclusion : AffineWireTree.Solves t1334 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1334

namespace W113Vega13.C00.N1335
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1335
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1335.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1be08,0x200101111000,[.raw 2 0x3fdd57f 10 0x1310201390134012d06]⟩,⟨2,0x1b999,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,87702,0x1010010002111,[.raw 2 0x1df7fd5 8 0x138020131020904]⟩,⟨2,0x1dae1,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201340133013006]⟩,⟨2,52670,0x2101001010011,[.raw 2 0x377ddf5 6 0x13902013502]⟩,⟨2,18695,0x1211010000111,[.raw 2 0x1d77fd5 10 0x1390134012d06013102]⟩,⟨2,0x1bbf0,0x120101011001,[.raw 2 0x37ddd7d 6 0x13302013402]⟩,⟨2,72845,0x111011002011,[.raw 2 0x3575ff5 6 0x12f02012c02]⟩,⟨2,72475,0x210110101100,[.raw 2 0x3dd775f 10 0x1340131012d06013902]⟩,⟨2,0x20474,0x110101001120,[.raw 2 0x35ddf5f 8 0x132020130022204]⟩,⟨2,0x18a57,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1335.length) := [(961,0,0),(819,0,1),(1061,0,2),(1251,0,3),(2385,0,4),(1051,0,5),(1822,0,6),(1318,0,7),(2256,0,8),(762,0,9),(1200,0,10),(1562,0,11),(1134,0,12),(0xb93f6,0,54),(534,1,1),(2188,1,2),(2458,1,3),(780,1,4),(2186,1,5),(679,1,6),(1695,1,7),(1463,1,8),(1273,1,9),(1757,1,10),(1553,1,11),(1455,1,12),(890,2,2),(1562,2,3),(825,2,4),(1893,2,5),(1271,2,6),(1659,2,7),(612,2,8),(2250,2,9),(1515,2,10),(1329,2,11),(1973,2,12),(0x159e17,2,34),(615,3,3),(815,3,4),(1615,3,5),(1521,3,6),(1575,3,7),(514,3,8),(2636,3,9),(1677,3,10),(1269,3,11),(2015,3,12),(0xa7fdb,3,45),(1357,4,4),(606,4,5),(2172,4,6),(1248,4,7),(2709,4,8),(519,4,9),(1139,4,10),(1635,4,11),(856,4,12),(961,5,5),(1192,5,6),(1667,5,7),(648,5,8),(2131,5,9),(1629,5,10),(1393,5,11),(1892,5,12),(781,6,6),(1337,6,7),(2385,6,8),(556,6,9),(1360,6,10),(1642,6,11),(992,6,12),(0x145d8d,6,29),(751,7,7),(1137,7,8),(1581,7,9),(1492,7,10),(1458,7,11),(1568,7,12),(979,8,8),(1249,8,9),(988,8,10),(1428,8,11),(1339,8,12),(744,9,9),(2132,9,10),(1528,9,11),(1421,9,12),(0x1d316,9,29),(0xc63b7,9,45),(0x23ea50,9,54),(887,10,10),(1364,10,11),(1756,10,12),(749,11,11),(1548,11,12),(727,12,12),(0x5732c,13,45),(66535,13,48),(0x54e51,13,55),(39144,14,23),(58996,14,45),(15823,14,56),(45955,17,45),(58016,20,45),(71153,23,45),(0x7c4c0,23,52),(5591,24,29),(94534,24,35),(7702,24,38),(3624,24,40),(0x815e0,24,46),(0x287e2,24,49),(0x3f54d,25,45),(62034,25,55),(170,26,45),(0x62879,27,34),(5526,27,39),(1598,27,42),(4981,29,38),(0x1e4cb,29,46),(50743,29,48),(24772,29,50),(0x40262,29,51),(0x363a3,33,45),(0x1ac2f1,34,35),(0x1f33bb,34,46),(0x50bde,34,47),(0x16626d,34,48),(0x116459,34,55),(0x286b4b,35,36),(0x7ea29,35,48),(0x1f9f0d,36,46),(16646,36,50),(0x2f191,36,55),(13026,37,44),(0xa7516,37,48),(0x8bc1c,37,50),(0x63fe6,37,56),(1021,38,45),(17432,38,49),(39044,39,43),(3127,39,46),(10147,40,43),(13133,40,48),(11558,40,49),(23436,42,50),(0x21f83,43,55),(0x14be2e,43,57),(0x59c44,44,54),(25832,44,55),(45462,45,48),(0x36dc8,45,54),(0x55e52,46,54),(0x11b2c4,46,55),(0x3569e,48,49),(0xf688c,48,55),(0xcd191,48,57),(0x44b84,49,49),(0x7a3c0,49,51),(0xfeea1,50,54),(0x2a008,50,57),(0x3ab46,52,55),(0xddd22,54,56),(0x1ccc8,55,56),(0x82564,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(58389,![1,0,1,3,3,-4,-2,-3,-3,-1,-2,3,4]),(480,![4,16,25,-29,-12,18,1,16,-10,-38,-40,18,3]),(540,![24,-19,-22,-20,40,-23,21,-8,31,-25,-14,3,-14]),(2465,![9,38,-22,-39,12,-14,28,-4,-32,40,-14,-11,23])]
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
theorem conclusion : AffineWireTree.Solves t1335 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1335

namespace W113Vega13.C00.N1337
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1337
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1337.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xe985d08,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020a390a380530052f0a2e021b0219060d1411]⟩,⟨2,0x8225d85,0x100101211000,[.raw 2 0x37ddd7f 23 0x131020534052d052c0a22021d021902160215020e0f13]⟩,⟨2,0x5d9a16,0x111011002011,[.raw 2 0x3575ff5 6 0x12f02012c02]⟩,⟨2,0x8e8854f,0x111011020011,[.raw 2 0x3575ff5 21 0xa390a380530052f0a2e021b0219060d1411012c02]⟩,⟨2,0x90458c7,0x1010010201110,[.raw 2 0x1df7f57 12 0x1370134012c060138020004]⟩,⟨2,0xac1743,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201340133013006]⟩,⟨2,0x58667d2,0x120101011001,[.raw 2 0x37ddd7d 6 0x13302013402]⟩,⟨2,0x6351619,0x210010001111,[.raw 2 0x3df7f55 8 0x139020138020c04]⟩,⟨2,0x485bddc,0x110120101100,[.raw 2 0x35df75f 10 0x1340131012d06013002]⟩,⟨2,0x1a8443e,0x110101001120,[.raw 2 0x35ddf5f 8 0x132020130022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1337.length) := [(0x22e48,0,0),(0x45bf1,0,1),(0x45ca0,0,2),(0x45999,0,3),(0x45b81,0,4),(0x4598b,0,5),(0x45615,0,6),(0x4596f,0,7),(0x45acc,0,8),(0x45a6c,0,9),(0x45b83,0,10),(0x45dba,0,11),(0x45880,0,12),(0x22d63,1,1),(0x45a6b,1,2),(0x45b0f,1,3),(0x45d01,1,4),(0x459d9,1,5),(0x456ae,1,6),(0x459ce,1,7),(0x45a84,1,8),(0x45af7,1,9),(0x45c4c,1,10),(0x45bd1,1,11),(0x4592b,1,12),(0x22b71,2,2),(0x45ae5,2,3),(0x45ebd,2,4),(0x45a77,2,5),(0x45883,2,6),(0x45b2d,2,7),(0x45a07,2,8),(0x45bef,2,9),(0x45d81,2,10),(0x457c2,2,11),(0x45970,2,12),(0x22c44,3,3),(0x456b5,3,4),(0x45d44,3,5),(0x46168,3,6),(0x45d44,3,7),(0x45bff,3,8),(0x45ad6,3,9),(0x4583d,3,10),(0x457ad,3,11),(0x45c66,3,12),(0x22af4,4,4),(0x45c73,4,5),(0x45b1c,4,6),(0x45cbe,4,7),(0x45d31,4,8),(0x45a0b,4,9),(0x45901,4,10),(0x45b03,4,11),(0x457fa,4,12),(0x22c9c,5,5),(0x45bac,5,6),(0x45884,5,7),(0x458ac,5,8),(0x45a9d,5,9),(0x45a29,5,10),(0x45ccb,5,11),(0x45e3e,5,12),(0x22f7f,6,6),(0x45b0e,6,7),(0x45bcd,6,8),(0x45a2f,6,9),(0x45a64,6,10),(0x45867,6,11),(0x45d2b,6,12),(0x22bbe,7,7),(0x457d8,7,8),(0x45a6a,7,9),(0x45a0e,7,10),(0x45f07,7,11),(0x45f23,7,12),(0x22bc3,8,8),(0x45ab5,8,9),(0x459ea,8,10),(0x45d66,8,11),(0x45f00,8,12),(0x22d30,9,9),(0x45a69,9,10),(0x45bf2,9,11),(0x45adf,9,12),(0x22ca6,10,10),(0x45db9,10,11),(0x45b9f,10,12),(0x22a12,11,11),(0x454a6,11,12),(0x22b9c,12,12),(0x131faf32,12,48),(0x7e5f65f3,12,50),(0x7d4a5eea,12,57),(0x286a316,13,29),(0x150ee5d8,13,44),(0x48d19985,13,55),(0x150249b,14,18),(0x52c3615,14,29),(0x4bcba0,14,39),(0x430d4d35,14,44),(0x7357686,18,35),(0x49c9d6,18,38),(0x1315a025,18,44),(0x27e1e87,18,46),(0x1bf2b68a,18,56),(0xc7125,20,45),(0x15d5a72e,20,46),(0xeac98b2,20,48),(0x1bdd005f,20,52),(0x8062960,20,56),(0x19610404,20,57),(0x195c3d8e,22,45),(0x2be9b7e,22,48),(0x48c7923,22,52),(0x42777e7,22,54),(0x1f46475,23,56),(0x71051be,24,24),(0x2fcb6f6,24,44),(0x167d6dae,24,45),(0x30c55f8,24,55),(0x25d090e,25,34),(0x326bc43,25,37),(0x41b9f2,25,40),(0x13cc16c7,25,48),(0xb482904,25,52),(0x233645ea,27,36),(0x3c2126,27,39),(0x1b64cb19,29,36),(0xb4de34,29,38),(0x1b388ab7,29,45),(0x65f90be,29,46),(0x30c68d9f,29,48),(0x18ed1936,29,52),(0x14439e8,29,54),(0x1412142e,29,55),(0x30adc7c8,29,56),(0x4e5fef9,29,57),(0x12ff6b2,34,45),(0x45698924,34,48),(0x96056673,35,36),(0x60c1eab9,36,46),(0x47ef336,36,56),(0x6c3c14e3,36,57),(0x439299,39,46),(0xde6fd2,39,56),(0xc95542,40,48),(0x1ea5ea6,40,57),(0x29f5c6fc,43,44),(0x2cd097fa,44,44),(0x1b5287e2,44,49),(0x390a0e2f,44,51),(0x621bb20a,44,56),(0x142923af,45,49),(0x4bc7b51c,45,55),(0x33c59e14,45,56),(0x166c77d8,46,54),(0x28ed372f,46,55),(0x1394e847,48,52),(0x15871cdd,48,53),(0xc6c06c9,48,55),(0x27c48881,50,54),(0x26de55b0,50,56),(0x265af257,52,55),(0x2c4edeac,54,55),(0x4c68f3de,55,56),(0x37ed812,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7da1a,![6,3,-7,-16,-16,21,3,30,25,3,7,-40,-34]),(0x84207,![2,-16,-36,30,40,-7,-20,-3,-4,6,26,-21,-8]),(0x1c5fc4c,![3,2,1,-2,1,-1,-4,0,-1,0,1,1,-2]),(0x5a6ba,![25,18,10,-25,8,-9,-40,-4,-6,2,10,15,-20]),(51123,![26,22,-31,-40,15,-5,30,-2,-28,14,-3,-23,28])]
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
theorem conclusion : AffineWireTree.Solves t1337 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1337

namespace W113Vega13.C00.N1338
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1338
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1338.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x199e7de59d7a966,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c020a380a370a341430052f0a2e0a2d0a2b0a23041d020e040d1919]⟩,⟨2,0x6c1878f8483aa8,0x100101211000,[.raw 2 0x37ddd7f 23 0x131020534052d052c0a22021d021902160215020e0f13]⟩,⟨2,0x5c9c1f2b96b05a,0x110101001120,[.raw 2 0x35ddf5f 8 0x132020130022204]⟩,⟨2,0x79ab7b0867ff92,0x1011010200111,[.raw 2 0x1d77fd5 23 0x534052d052c0a22021d021902160215020e0f13013102]⟩,⟨2,0x1264381ebf99134,0x100100121100,[.raw 2 0x37df75f 23 0x12b020539053705350f300a2e021d0216020e040d1413]⟩,⟨2,0x84f431bb71aa70,0x110012001111,[.raw 2 0x35f7f55 8 0x137020204013902]⟩,⟨2,0x8973d2f460b660,0x120101011001,[.raw 2 0x37ddd7d 6 0x13302013402]⟩,⟨2,0x327ef6487cc58a,0x1010010201111,[.raw 2 0x1df7f55 21 0xa37052e0a2c0a240a2202190416040e0f11013802]⟩,⟨2,0x9219e1d5b09ffc,0x101101210001,[.raw 2 0x375ddfd 12 0x13802000401370134012c06]⟩,⟨2,0x926360a7d6e120,0x111011020011,[.raw 2 0x3575ff5 29 0xa380a370a341430052f0a2e0a2d0a2b0a23041d020e040d1919012c02]⟩,⟨2,0x60568b648c015a,0x110120001110,[.raw 2 0x35dff57 12 0x1360201390130012d022308]⟩,⟨2,0x3aa0994d928f06,0x1010010201110,[.raw 2 0x1df7f57 12 0x1370134012c060138020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1338.length) := [(0x46b111422b206,9,40),(0xcd25c9d469e7e0,12,14),(0x69226df1b3c260,13,18),(0x1fe94784d6269aa,13,29),(0x45cf85dfdb7d342,13,44),(0x98f07d0c1fd9a8,13,47),(0x7727fdf8b9077e8,13,55),(0xc0d082d57ad63c,14,18),(0x36b7dba133f448,14,19),(0x250cd7788cc8bdc,14,34),(0x20004689b6782,14,39),(0x6cd7df48fb9a7c8,14,44),(0x3765d0559919ea4,14,54),(0x1783a225bcd626,15,29),(0x6ba04c8b8ca1f2,16,48),(0x2f1c3ce74296242,18,43),(0x387f855a45e03c6,20,46),(0xfa67f6fcae42fe,22,45),(0x259c6b9c1e9c576,22,52),(0x78845d474e4a02,22,55),(0x166145c47afd7b0,24,24),(0xdd4826df2429f0,24,29),(0xe5adbff993ba5a,24,44),(0x625eef5143b8462,24,55),(0x15513e4c0c04ba6,25,29),(0x93b26d223c8054,26,55),(0x71ec461719d398,27,34),(0x3bc6a9ca4d39404,27,36),(0xd9cba84416654,27,42),(0x779152e27e3810,27,54),(0x8b90cc6b8ac650,27,55),(0x42e1a204d037e6,29,34),(0x62013c86e36b4,29,41),(0xd07114e1641729,29,43),(0x25aa12b9c69d861,29,45),(0xbf477ae71ecd5f,29,46),(0x50324fa62d9dc1,29,47),(0x8d556cc817da0f,29,54),(0x57cbeef9df00af,29,55),(0x8fa3cdeecb2998,29,56),(0x24319f2f85d35a,30,54),(0x213c153bb60b86,31,55),(0x134db963a035585e,34,46),(0x12bfc6c3affd7648,34,48),(0xb4b99ff82e725e4,34,52),(0xa3c612bbc18fa08,35,36),(0x36fe1b5d0d01efe,35,45),(0x164be2c6188b2b8,35,54),(0xb265bbc61523a6e,36,46),(0xe2a0a78e26b1c8,36,52),(0x11e461945620f2,38,44),(0x8cad85175b66,40,47),(0x14d3c5b1be97cd,40,48),(0x292b20bee3a8d5,41,48),(0x62ed4ba7f60c58,41,55),(0xccee47463fe9b,42,52),(0x12d5a5ceb2fe928c,43,44),(0x573d3ac85fee682,43,45),(0x2b64d9b1932eb2c,43,50),(0x2c57310f6a1cee3,43,54),(0xc3695e7786bf66,43,57),(0xde1b4e6fdc460c,44,46),(0x470ee145837a805,45,46),(0x26914434079215d,45,47),(0x240c421fd08e979,45,49),(0x2aea404bdf2919b,45,55),(0x3b6aeea9c31462,45,56),(0xa6ae9da4a0054e6,46,55),(0x873b2674a7a1e4b,46,57),(0x1714c661c176524,47,47),(0x55e9c50c1709f92,48,52),(0x2683fc5fc9ad500,48,53),(0x3c5f62a293edb9b,48,57),(0x31e8d54a57bd970,50,50),(0x120fa30117d44b8,50,54),(0x3d7d8100210cf00,50,56),(0x17fbd0a1ba48dc4,52,54),(0x3e55a666f5b8f4c,54,54),(0x19d9849295f5bf0,56,56),(0x52571e9f0decf12,56,57)]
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
theorem conclusion : AffineWireTree.Solves t1338 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1338

namespace W113Vega13.C00.N1340
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1340
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1340.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3ea515132f5a05c62ea340,0x100100111200,[.raw 2 0x37df57f 14 0x12b020136013401320130012d0a]⟩,⟨2,0x276ca666688113cb513272,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201340133013006]⟩,⟨2,0xac46c93eee00554fbb46d8,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0x43de25c9497cfa9022378a,0x110110201100,[.raw 2 0x35d7f5f 12 0x1340131012d060136020104]⟩,⟨2,0x274d5fd23df131bb9723a,0x110120101100,[.raw 2 0x35df75f 10 0x1340131012d06013002]⟩,⟨2,0x678273219effbf8d0051a8,0x1001010112001,[.raw 2 0x1f775fd 8 0x137020704013202]⟩,⟨2,0x1fcc3016f2a66bff8b3210,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x1300201340131012d06]⟩,⟨2,0x28f159ad85b39d97685f9e,0x1001012010011,[.raw 2 0x1f77df5 14 0x130020136013401320131012d0a]⟩,⟨2,0x2500d56e1590c10b9920f6,0x1001012110001,[.raw 2 0x1f775fd 8 0x136020704013202]⟩,⟨2,0xc672de45825633dbaf10a,0x1001000112001,[.raw 2 0x1f7f5fd 8 0x137020132020704]⟩,⟨2,0x266852c69404a5e99e1630,0x120101011001,[.raw 2 0x37ddd7d 6 0x13302013402]⟩,⟨2,0x116fbdc75bcb598b493b3c,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013602]⟩,⟨2,0x422c6e5b807c3426f238e,0x10100121100,[.raw 2 0x3ddf75f 8 0x12e020130020b04]⟩,⟨2,0x229cddc4356da38f93f148,0x110102001110,[.raw 2 0x35dff57 8 0x132020136020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1340.length) := [(0x544aebbb195d68731e895ba,12,43),(0x77ed91356165f9b36040c8,13,13),(0x1f9627fe6035df27217b4,13,29),(0x8bdd5145832b7d2ebc82fc,13,45),(0x11b51b22c28ebd6a03246d2,13,50),(0x1c065bb27386f3203fd20f0,13,55),(0xb40093207e118e0297b84,14,14),(0x1d3c5df0f98e835eec2374,14,16),(0x5d1b976b3c251f8c9d6d8,14,36),(0x12728aa6188d42cd19b7e6,14,39),(0x98b0466e455e15d20c151e,14,45),(0xe7f1d6e3f4377769bb0fc,14,55),(0x7602d5c1cd9bdf518f5a20,15,55),(0xa0a1b9916ffcd9a708b44,16,43),(0x299fed28bbde7b76f765c8,16,50),(0x6c18336a97407732fb6f6e,19,48),(0xeef81684e5e43d6f630ac,20,35),(0x70c3fb5f34519f57a14ba2,20,46),(0xe84c86e10c3c66ab8b28e,20,47),(0x1bf44f6e1424d9ba447876,22,45),(0x26e325f89749ee8db1f6c2,23,52),(0xc49984ec5ef876e188890,24,29),(0x18509476e93a76ed4bab9f4,24,34),(0x1cbed2f04d24fb758487cc,24,35),(0x2f4e7b6e8f0cabf2001a6,24,40),(0xa600c3a6ec706f22caa76,24,42),(0x76a2b07c7ab51dc38d6f42,24,47),(0xaf583e3d2a9900f6df0eba,24,49),(0x1cc251a2b590fe7112ddcc,25,25),(0xfd1aea83b3d1859b79a40,25,27),(0xc90871c201c8323105ab8,25,29),(0x63676f38b076f44fbca100,25,46),(0x23de3090bac4f81da3104e,25,47),(0xd665b8be2bc86a22abf7f0,25,48),(0xb22881bc637418a9fb1190,25,54),(0x4ab4bce83890ff1e3f5364,26,29),(0xd5ac0a7bd28cbe2bf71060,26,45),(0x22e9961add38faf721a28f0,26,55),(0x6465d88d19152ebaff4514,27,27),(0x2bba4a073c35f10bf23a6,27,39),(0x13518e8c3920a5ae462275e,27,55),(0x1eb073b28fda9014ffbe10,29,29),(0x6af9fb641865549af52090,29,32),(0xd09980fcba4c599c088ec,29,40),(0xd21e838789e39166adda8e,29,43),(0xfebeb067235ef42002172,29,46),(0x432fe0d0aaced37a7b2848,29,55),(0x3d4ec76403e70fd376b47c,32,36),(0x43540ac55fad87ec4e596,32,55),(0x15e7708c22a65040744f16,33,55),(0x3902791c7a19c9d0ec7b0c,35,39),(0x21727f71892b2c54e840ae,36,38),(0xe08e454e15aeac521d8aba,36,46),(0x42b07b2f9ea0642654fdeba,36,47),(0x23f64fef9b2b1ab774431f0,36,52),(0x9ddb36d60bef89d6c7da,38,39),(0x1952a4a91b1758e6ab8cf6,38,45),(0xb8a09e39f43814dd4ae57,38,49),(0x3504fcbfc1df7e068fd2db,38,55),(0x3253eac935ae6634c613db,39,43),(0x2de2edde0ae9f787727cd4,39,46),(0x21fe2f82eb0e045148dc55,39,47),(0x561e51f7987a362a02b05d,39,48),(0xff62b4f60e90baddd64fd,39,50),(0x23974f4cbff8287b1071cb,39,52),(0x8b6e6c7e9d99ceb08ccb7,40,52),(0xafc7495faf69cc87ea62c,41,47),(0x443107b41a4a9bb73fbb8,42,48),(0x110cf2c2c5ab37e8503147,42,52),(0x312a38785524da58f7146b7,43,50),(0x3fb0ddac5edc6addc0fd70,45,45),(0x36f76d91ee978d902514f9,45,47),(0x16e4339cb80344163701d39,46,49),(0xb3a23370e29815a1c9e4c,47,48),(0x11dc78310ead7476151e444,47,53),(0x118d1ac33b4611bf98452c4,50,50),(0x880bfb94f9c93bc6ca1c93,52,53),(0x1a997138c2e186bc53e045,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1340 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1340

namespace W113Vega13.C00.N1342
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1342
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1342.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x64328477aea8658896,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x16092a89f264d5fd7e,0x110120101100,[.raw 2 0x35df75f 10 0x1340131012d06013002]⟩,⟨2,0x137336d485f41ddbea8,0x1000210101100,[.raw 2 0x1ff775f 22 0x13802012a01290128012701261421461d141a01af11]⟩,⟨2,0x403ac5c735b5112cc8,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x12c02143805370f2f052d05253c230a220c1d021b0419020e1e17]⟩,⟨2,0x59e00551676c95a8ae,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x13802012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x5db4b82ccdaced6524,0x100100211100,[.raw 2 0x37dfd5f 12 0x12b0201360134012f022408]⟩,⟨2,0x31453c99a31dfacde2,0x10100121100,[.raw 2 0x3ddf75f 8 0x12e020130020b04]⟩,⟨2,0xb4c59ac85e96249990,0x100102111000,[.raw 2 0x37df57f 14 0x131020136013401320130012d0a]⟩,⟨2,0x40c8555ee4870e1e00,0x100101211000,[.raw 2 0x37ddd7f 23 0x131020534052d052c0a22021d021902160215020e0f13]⟩,⟨2,0x675be61fafbe7cd55e,0x120101011001,[.raw 2 0x37ddd7d 6 0x13302013402]⟩,⟨2,0x282382f3c940e141ae,0x1021010100110,[.raw 2 0x1f777d7 6 0x13402013302]⟩,⟨2,0x20805fa8e26714a6f0,0x110102001110,[.raw 2 0x35dff57 8 0x132020136020704]⟩,⟨2,0x2eb2a7aa15c3bc2f0,0x110101001120,[.raw 2 0x35ddf5f 8 0x132020130022204]⟩,⟨2,0x85393d9fc9ce87062c,0x110101001210,[.raw 2 0x35ddf77 14 0x13202013601340130012d012b0a]⟩,⟨2,0x47af1209085c498a44,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013802]⟩,⟨2,0x71000624ce98dd304,0x111001210011,[.raw 2 0x357ddf5 27 0x12a02b62314200a1e481d0a1c141a0a160a13140d01cd15013802]⟩,⟨2,0x5868358dbae24f3dc4,0x1001010110021,[.raw 2 0x1f775fd 8 0x130022204013202]⟩,⟨2,0x2563d2f450f638c2c2,0x1011012000111,[.raw 2 0x1d77fd5 14 0x136013401320130012d0a013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1342.length) := [(0x85b8475116f8c6539b0,3,13),(0xb60d3cd556d7bd548,3,40),(0x6669c1eb3a15d4bbe8,9,26),(0xeeb6a629c63d925b98,9,29),(0x48e326ad50d94937b4,13,13),(0x11204669ca47d6f2dc2,13,43),(0x145066161fe04f800ea,13,44),(0x431e97a5d62c8d4a68,13,51),(0xfc41b349e27e738508,14,14),(0x73ba921d97028a5eea,14,43),(0x1f465faf019af5f5fe,14,44),(0x335adae9043dd7fd00,14,56),(0x4aa8bf77f7eb689224,15,45),(0x11566cc44b8b5d79924,16,45),(0x623ad2b0287116b19c,17,43),(0x4e6efa633676b43b70,18,24),(0x325f4ff7b181c6c484c,18,43),(0x22c90240d42e358c8c,19,24),(0x7f43fff43e2962d800,19,47),(0x1035473f507a3f16370,20,43),(0xc52f1f7f716182b138,20,54),(0x21565a5e21d605d9ee,21,54),(0x2a1199d0bd933b864b6,21,56),(0xa6492a5af98951e654,22,22),(0x17d07a4bb39119072c,22,24),(0xcc820a9833a96d600,22,26),(0x472f8cdc872bca426,22,44),(0xbf316fa3973ccca43e,22,46),(0xd5146a93bd5f73c2b0,23,35),(0x4cb87785dc4b1a6ad58,24,34),(0x50d30b71f9e5d28f0e,24,43),(0x156ba741c4319f6b8e2,24,47),(0x1a6b03011316766cc8,25,25),(0xa728c60ba97e118856,25,52),(0xe410e545a54882303a,26,43),(0x1b4cf953f41f2a6b42,26,47),(0x1a374ea0e6852c77224,27,29),(0x127f96ab9c7c6d17246,28,46),(0x9152cb7eb4e0c67ad2,28,50),(0x3ddafe70e49b77f050,29,29),(0x175128118fd15516410,29,35),(0x1f67d217b6418b986f4,29,46),(0x24fc96443e2a45cc8ae,29,47),(0x2086542d46a7af33b38,29,50),(0xa9b3c346e1f1a801c0,29,52),(0x3d307598fc4b3245088,29,54),(0x1949341f19a6eccb004,31,35),(0x22141634a27a016f362,33,43),(0x83546fc201287cb522,35,41),(0x40aa3f06f3a6f90b2,38,47),(0x513770c21ed9935c7,38,50),(0x790cd139e807c34d78,38,56),(0x707f102c5ad149f81,39,43),(0xf17aadfd977626ae5,39,47),(0x246effb3430813b13a,39,50),(0x11bafda30597faf7ba,40,47),(0x2f0a1f2f4865470479,40,48),(0xb99ea417a5292492f,41,47),(0x6d07f4ac625adfa17,41,48),(0x2fbc47263eb6ff764,41,50),(0x3090cc647016595d08,41,54),(0x336942a815a289de03,42,46),(0x37e63be56446c72b69,42,48),(0x2097e1dee4c1ab1d8c,42,50),(0x6a66fcc5520a56893,42,52),(0x294a4ce63dc68aa2bbd,43,47),(0x13e29ffe29b67771c00,45,45),(0xc6705ff41ea5b99570,46,46),(0x2dadd0c7a941f5e12f9,46,49),(0xbc084cdc5c1b49849,46,54),(0xd71b4ebd8aa07f1807,47,49),(0x8932ecbe4df765e94a,50,52),(0xb791e504b8438898ff,51,51),(0x1c72ef46201e5d42d8c,55,56)]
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
theorem conclusion : AffineWireTree.Solves t1342 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1342

namespace W113Vega13.C00.N1343
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1343.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x226d6,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020138020704]⟩,⟨2,49471,0x100100111200,[.raw 2 0x37df57f 14 0x12b020136013401320130012d0a]⟩,⟨2,35996,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x2331b,0x110110201100,[.raw 2 0x35d7f5f 12 0x1340131012d060136020104]⟩,⟨2,18479,0x110110201110,[.raw 2 0x35d7f57 23 0xa370a2f052e0a2b1422021f0219021404101913013602]⟩,⟨2,0x19f78,0x120101011001,[.raw 2 0x37ddd7d 6 0x13302013402]⟩,⟨2,3439,0x110101021001,[.raw 2 0x35ddf7d 10 0x1330201340130012b06]⟩,⟨2,88250,0x121001010011,[.raw 2 0x377ddf5 6 0x13802013502]⟩,⟨2,0x1bed4,0x100102111000,[.raw 2 0x37df57f 14 0x131020136013401320130012d0a]⟩,⟨2,70924,0x1020110101100,[.raw 2 0x1fd775f 6 0x13502013802]⟩,⟨2,36101,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013602]⟩,⟨2,0x1d262,0x110102001110,[.raw 2 0x35dff57 8 0x132020136020704]⟩,⟨2,51012,0x111001020011,[.raw 2 0x357dff5 10 0x1380201350130012b06]⟩,⟨2,21016,0x1011012000111,[.raw 2 0x1d77fd5 14 0x136013401320130012d0a013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1343.length) := [(18413,0,0),(36737,0,1),(36822,0,2),(36539,0,3),(36993,0,4),(36408,0,5),(36653,0,6),(36521,0,7),(36436,0,8),(36492,0,9),(36547,0,10),(37180,0,11),(36991,0,12),(18476,1,1),(37172,1,2),(36501,1,3),(36705,1,4),(36680,1,5),(36566,1,6),(36527,1,7),(36408,1,8),(36626,1,9),(36418,1,10),(36979,1,11),(36941,1,12),(18804,2,2),(36252,2,3),(36770,2,4),(36510,2,5),(36444,2,6),(36403,2,7),(36071,2,8),(36513,2,9),(36248,2,10),(37456,2,11),(37224,2,12),(18453,3,3),(36160,3,4),(37270,3,5),(36937,3,6),(37033,3,7),(37338,3,8),(37228,3,9),(36923,3,10),(35609,3,11),(36018,3,12),(19936,3,24),(0x519e30,3,43),(0x7ac16,3,49),(11483,3,55),(18109,4,4),(37092,4,5),(36895,4,6),(36715,4,7),(37396,4,8),(37146,4,9),(36471,4,10),(35877,4,11),(35770,4,12),(18173,5,5),(36470,5,6),(36751,5,7),(36071,5,8),(36315,5,9),(36956,5,10),(37352,5,11),(37520,5,12),(18345,6,6),(36717,6,7),(36594,6,8),(36480,6,9),(36900,6,10),(36933,6,11),(36901,6,12),(18429,7,7),(36740,7,8),(36694,7,9),(36939,7,10),(36531,7,11),(36725,7,12),(18062,8,8),(36176,8,9),(37188,8,10),(37564,8,11),(37599,8,12),(18173,9,9),(36910,9,10),(37316,9,11),(37363,9,12),(0x3e502,9,48),(18485,10,10),(36061,10,11),(36239,10,12),(17855,11,11),(35393,11,12),(0xd61db,11,45),(17721,12,12),(0x177507,12,45),(0xa5675,12,48),(0x65286,13,47),(0x346e8,13,49),(0x39a3b,14,36),(0x8f81c,14,44),(0x72e40,14,50),(0x2f104,15,45),(0x1bef9,16,45),(0x496fa,16,50),(5782,17,45),(37287,18,24),(0x1cb51,18,46),(46577,20,45),(0x37da4,22,45),(0x19edc,24,29),(0x32315,24,34),(81860,24,36),(0x42656,24,44),(0x31895,24,50),(93681,24,54),(0x95b7f,29,43),(26825,29,46),(0x43846,29,47),(70939,29,48),(0xcafea,29,50),(0x5aead,29,54),(18204,29,55),(0x289b9,29,56),(0xb60e9,34,46),(10460,34,47),(0xa9e02,34,50),(0x14c26d,34,54),(0x471cdb,35,36),(46302,35,39),(0x40ac4,35,44),(0x168805,36,46),(36663,36,47),(0x12a92f,36,54),(24346,38,45),(6186,39,46),(14912,39,48),(56939,39,50),(43707,39,54),(4637,42,50),(0x128c59,43,44),(66419,43,45),(0x2397b,43,49),(80771,43,50),(0x31b1e,43,51),(0x21397,44,49),(0x14140a,44,50),(0xcdf50,44,54),(0x732fd,44,55),(0x2179d,45,46),(0x15a76b,45,50),(73579,45,52),(0x960b8,45,56),(0x900e7,46,47),(0xa9f39,46,49),(0x1a286,47,48),(0x5a8a3,48,49),(0x23bee,48,50),(0xcabad,48,54),(0x8be45,48,56),(0x3d5b6,49,49),(0x285d2,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(730,![9,4,10,-21,-26,23,9,1,30,21,-11,-39,-40]),(804,![13,19,40,-29,-2,-3,-7,-15,-13,-3,-25,20,5]),(228,![1,-3,-4,-19,-17,14,16,15,-2,-40,2,-9,17]),(1187,![35,-19,-27,-40,32,-38,22,-15,26,-15,6,17,-24])]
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
theorem conclusion : AffineWireTree.Solves t1343 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1343

namespace W113Vega13.C00.N1345
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1345
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1345.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x32d107bf777df735cee,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x14c2a4bd09d01f89d4c,0x1000100211100,[.raw 2 0x1fdfd5f 23 0x12c0205340533052f052d05251e23021f061d02190f13]⟩,⟨2,0x5cbc8f8da9f2c118212,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020a3305310a30052f052e0a2d0a230220041d040d0f15]⟩,⟨2,0x25bce628c0d64264506,0x1001020100110,[.raw 2 0x1f7f7d7 12 0x1330201310130012d020a08]⟩,⟨2,0x681773bb5231ada0b9a,0x100101211000,[.raw 2 0x37ddd7f 21 0x131020533052d052c0a22021d02160415020d0f11]⟩,⟨2,0x6b75cbbee4e5532b866,0x1000210101100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,0x1674a87991102f00d24,0x110101211001,[.raw 2 0x35ddd7d 25 0x5320531052e01281e2428230621021d041c14002815013302]⟩,⟨2,0x20fd03848677e9566d8,0x1001010110021,[.raw 2 0x1f775fd 8 0x130022204013202]⟩,⟨2,0x1f539e5b768ed155e0,0x110121011001,[.raw 2 0x35ddd7d 12 0x1310130012d020a08013302]⟩,⟨2,0x29fa727d07c16f6290a,0x110101001120,[.raw 2 0x35ddf5f 8 0x132020130022204]⟩,⟨2,0x1f41e6f681de0b6af0a,0x1011010200111,[.raw 2 0x1d77fd5 21 0x533052d052c0a22021d02160415020d0f11013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1345.length) := [(0x1475503564c1147795a4,12,14),(0x40fc79233668faae448,12,17),(0x936c319f1d942e9d20,12,38),(0x7538471aa70eb9612a0,13,35),(0x65d2bb08dd8b20bf178,13,44),(0x13f370f78a9fd42fcb3c,13,47),(0x19afe8def624c8c1ef8,14,16),(0x16bc2be95bafc4a9c18,14,18),(0xfa3788f0ba7c6f46a,14,40),(0x14a99d0e1749534fcaa,14,45),(0x22349d9194c0fafee7c,14,49),(0xb843a124105e89e7ff4,15,44),(0x763af593d89c3442322,16,44),(0x5de706bf07b5e26fc7a,16,45),(0x1107411634806323fbea,16,47),(0x170d4632c9f59662974,16,48),(0x1785cb295e1009513c,17,18),(0x65397dd66f934debd0,17,44),(0x47b5a2a5bdd9f53980a,17,49),(0x2b9b48b5d55573cfe0,17,50),(0xa89e773dcc7d9d6f566,18,43),(0x2e1220bdaa12b99044a,18,45),(0x44fed6a8e418d44b408,18,47),(0x409a257d42257ec21ec,18,50),(0x64e818defb87a3972d2,19,48),(0x3eb1d465d1fe6473ea6,20,51),(0x16969d2a32110b00048,21,29),(0x97626c2352cd10489fe,21,52),(0x411bf4ccbb44aa6501c,22,22),(0xea6ae71f554be0a660,22,26),(0x3b2d2ba5fd03220f58a,22,45),(0x10df7dfd74f18df20468,22,46),(0x369b53767e059159154,23,49),(0x1a867596273206183ba0,24,34),(0x1140077fd1ff97eee314,24,47),(0x3eba13f5ecd9c4624c,25,52),(0x218c6ee72d1fb98660,26,29),(0x31ff1d8288ca0468a60,26,34),(0x134d0a047ef23ee9dd38,26,44),(0x42d81b432eff9d0b4d8,26,45),(0x486152f65080948df6c,27,29),(0x4a526f3e5f6ba2e5396,27,49),(0x520d3072e666ee611a,27,50),(0x10f124fa6e9796f2e33e,27,52),(0xaf2bf9e01740f3047e8,28,29),(0xc76954b216f939c32f4,29,46),(0x9f7384f4bd9bb02f3be,29,47),(0xa30f539d5c3f481a784,29,50),(0x825615b9a14217c994e,29,51),(0x2fdd3c4a6a0295fa2f4,30,45),(0x16a63d870103fd4ddb8,31,47),(0xa6df711f85deea4f25c,32,36),(0x24b1af582a89f03750,32,45),(0x7c783af2000534f8f10,32,52),(0xaa068c603c322bc6e8,33,35),(0x32dc88e6cba0287e050,33,43),(0x4ffcc4403eabd68cd68,33,45),(0x52c4c553cd78c5d002,33,50),(0x16240c2bd34c17c41f1e,34,48),(0x2a9162c93110009099a,35,40),(0x2b21b03f213810a909e,35,41),(0xfa71c1e785040888ca,38,44),(0x20c8f79d41f9bfda529,38,49),(0x14e081e6488f4160a24,38,52),(0x58a95043ff75e7c436,39,45),(0x20438f1fe59d4b22fa,39,47),(0x449511890b8ccd02f9,39,48),(0x1d8f854e085762cee,40,40),(0x122e3d686fa707991fa,40,45),(0x3571b279c0bd1bec6f,40,46),(0x13b6813b34d6857683,40,47),(0x1350fe63a3ee97ef063,40,48),(0x12111478e9ef6cd0be0,41,46),(0x15f139ebb36c7c2aa7e,41,48),(0x1417876ba9a8e0bd101,42,46),(0x5023c8d2172baa0993,42,48),(0x19eed1a2d602f0852942,43,50),(0x524e38329abf146486,45,47),(0x4a073a70cb7c9c367b4,50,50),(0x3e8649baaac8f22af65,51,51),(0x71c77d22f689d80998e,51,52)]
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
theorem conclusion : AffineWireTree.Solves t1345 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1345

namespace W113Vega13.C00.N1346
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1346
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1346.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,44892,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c0201340133012d020608]⟩,⟨2,0x26bcf,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12c020134020704]⟩,⟨2,15900,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,75443,0x110101001120,[.raw 2 0x35ddf5f 8 0x132020130022204]⟩,⟨2,21581,0x110101011021,[.raw 2 0x35ddd7d 10 0x1340224020306013302]⟩,⟨2,0x2abcc,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1330205320531052e01281e2428230621021d041c14002815]⟩,⟨2,34264,0x1001010100120,[.raw 2 0x1f777df 10 0x1330201340224020306]⟩,⟨2,41753,0x1000110101120,[.raw 2 0x1fd775f 10 0x1330224020306013402]⟩,⟨2,59570,0x110120101100,[.raw 2 0x35df75f 12 0x1330131012d020a08013002]⟩,⟨2,12155,0x1001010101120,[.raw 2 0x1f7775f 10 0x1330203040134022404]⟩,⟨2,0x1f846,0x200101111000,[.raw 2 0x3fdd57f 12 0x1310201340133012d020c08]⟩,⟨2,23936,0x100101211000,[.raw 2 0x37ddd7f 21 0x131020533052d052c0a22021d02160415020d0f11]⟩,⟨2,0x1cec5,0x110101010021,[.raw 2 0x35dddfd 10 0x1340224040133020304]⟩,⟨2,27328,0x110121100,[.raw 2 0x3fd775f 16 0x13301310130012e012d0a0134020c04]⟩,⟨2,35853,0x111011000211,[.raw 2 0x3575ff5 12 0x1340133012d020608012c02]⟩,⟨2,4404,0x111011020011,[.raw 2 0x3575ff5 8 0x134020704012c02]⟩,⟨2,21635,0x1211010000111,[.raw 2 0x1d77fd5 12 0x1340133012d020c08013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1346.length) := [(9375,0,0),(19166,0,1),(19003,0,2),(19403,0,3),(19164,0,4),(19045,0,5),(18953,0,6),(18951,0,7),(19663,0,8),(19827,0,9),(19520,0,10),(19047,0,11),(18908,0,12),(25795,0,40),(9649,1,1),(19279,1,2),(18997,1,3),(19390,1,4),(18943,1,5),(19077,1,6),(19253,1,7),(19147,1,8),(19005,1,9),(18824,1,10),(19347,1,11),(19306,1,12),(9574,2,2),(19100,2,3),(19223,2,4),(19072,2,5),(19140,2,6),(19160,2,7),(19267,2,8),(19267,2,9),(19231,2,10),(19146,2,11),(19141,2,12),(10163,3,3),(18629,3,4),(19982,3,5),(19512,3,6),(19000,3,7),(17832,3,8),(18910,3,9),(19789,3,10),(19418,3,11),(0x1384e5,3,12),(0x9e5b6,3,13),(0x39c371,3,44),(0x13b55c,3,45),(0x12eeb0,3,50),(0x5b868,3,52),(9803,4,4),(18597,4,5),(18917,4,6),(19287,4,7),(19662,4,8),(19136,4,9),(18706,4,10),(19307,4,11),(18978,4,12),(9928,5,5),(19374,5,6),(18946,5,7),(18710,5,8),(19446,5,9),(19913,5,10),(18946,5,11),(19291,5,12),(9590,6,6),(19024,6,7),(19215,6,8),(19501,6,9),(19617,6,10),(18980,6,11),(19055,6,12),(0x16db14,6,36),(4930,6,40),(9584,7,7),(19578,7,8),(19434,7,9),(19127,7,10),(19152,7,11),(19039,7,12),(9897,8,8),(18696,8,9),(18290,8,10),(18997,8,11),(18895,8,12),(9532,8,45),(9190,9,9),(18786,9,10),(19199,9,11),(19447,9,12),(72029,9,40),(9783,10,10),(19131,10,11),(19544,10,12),(0x92659,10,45),(9784,11,11),(19309,11,12),(0xc6ad8,11,44),(9669,12,12),(0x13df3e,12,14),(58474,13,18),(0x3bc94,13,48),(0xc7d57,14,36),(25397,14,44),(33145,14,49),(0x2cbf1,16,45),(812,18,38),(0x3a5f5,18,45),(0x45782,18,46),(0x343dd,18,49),(6331,19,49),(6297,20,49),(51754,20,51),(0x6ebd8,22,45),(0xe9fcc,22,51),(7772,23,29),(53351,23,51),(0x1201db,24,36),(0x4617f,24,49),(3333,28,40),(0x6a18d,29,36),(35423,29,49),(0x4d034,29,50),(0x125ca9,32,36),(0x33e13,32,45),(0x15f068,34,48),(0xb9def,34,49),(0x6a5aa,34,50),(33853,35,40),(0x303f07,35,44),(0x58c6f,35,48),(16398,36,38),(0x126f96,36,45),(0x1d7455,36,46),(0x10e27f,36,48),(0x2ea36,37,49),(2289,39,51),(40556,40,46),(32840,40,47),(22917,40,52),(36186,42,49),(0x18b0c,43,44),(0x7eef3,43,45),(0x2412f,43,50),(0x8c114,44,44),(0x27ae5,44,45),(11407,44,48),(0x3f9b4,44,50),(0x7815b,44,52),(41855,45,45),(0x4474a,45,50),(0x50093,46,51),(0x6cefa,47,47),(0xf6a2e,49,51),(0x475c1,50,50),(0xe15d8,50,51),(0x20cb1,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(457,![11,-23,0,-19,-19,25,20,1,21,4,14,-40,-20]),(546,![32,-8,7,-15,2,10,17,12,-24,-40,-22,3,13]),(337,![1,7,2,-40,21,-27,-10,9,33,-1,-28,-2,-14])]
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
theorem conclusion : AffineWireTree.Solves t1346 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1346

namespace W113Vega13.C00.N1353
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1353
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1353.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2dee2b4ee11b999e904,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020f34053305320a2f0a230220081d041b0219040d1915]⟩,⟨2,0xcd461aa3c695afd13c,0x100101211000,[.raw 2 0x37ddd7f 23 0x131020537053405320a22021d021602150214020e0f13]⟩,⟨2,0x1df50b538a585c40c44,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x33b166f9c97a36b7b6e,0x100101011002,[.raw 2 0x37ddd7f 23 0x138020537053405320a22021d021602150214020e0f13]⟩,⟨2,0x73b61c47e59381a0cc,0x110100121100,[.raw 2 0x35df75f 8 0x12b020a04013002]⟩,⟨2,0x7d6c73835c0e98567a,0x1000010121100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,0x66f425a285a88afc72,0x110120001110,[.raw 2 0x35dff57 8 0x133020132020604]⟩,⟨2,0x926cdb035be555586,0x1011010020111,[.raw 2 0x1d77fd5 23 0x534053305320530052e052c041d0216040e0a13013102]⟩,⟨2,0xe7490d731b9b4e5d14,0x1011010200111,[.raw 2 0x1d77fd5 23 0x537053405320a22021d021602150214020e0f13013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1353.length) := [(0x1ce521ddf3d57ab6bbc,9,22),(0x7b9434ab000e19a4ee0,12,13),(0x1955fb0a1cff4af2d156,12,47),(0xa4c8d2a04bdbb63908,13,29),(0x8943f156bb7e534a4,13,35),(0x2cd5a6b37133ba79d90,13,47),(0x220be9d623ee6caacb4,13,56),(0x8c701247ae88db47928,14,34),(0x33dff5979ce73167060,14,35),(0x29598ab53fe4dd1ba2,14,39),(0x87629653c8a9392c31a,14,44),(0x55f92d6b2cdc2901490,16,29),(0x3eefe007509705acdc0,16,47),(0xe82948c41911b859c8e,16,52),(0x2f744093851cc920386,17,44),(0x524760dc8511fa28b50,17,56),(0x91f8957b0a498809b6,18,51),(0x1bd631ff0ebcbb0f2f4,20,29),(0x860445e635298306ac,20,35),(0x1d405900dab39ae652,20,39),(0x200616e8a3ca6bb6478,20,43),(0x12c85097d7e7ae376,21,39),(0x2714574d1739b5a5092,21,50),(0xaac6f760851588a04,22,22),(0x68986fd3421bb267f94,22,34),(0x10b7055d109880705b4,22,47),(0x1f474825f5b78d57aa8,22,51),(0x233bf0ae81c66524972,22,52),(0x6208590cb0f0e33c690,23,49),(0x2e6c7ab2c19d1d6290,24,29),(0x31abc34570106a080b8,24,34),(0x9d6198fe622720f290,24,43),(0x53425152e19f23a298,24,50),(0x21e2bb1054d0ea6d63e,24,51),(0x46cc4c0bbd20c9398d4,24,56),(0xcde84b450b5115f8e4,25,25),(0x7c9ea7c82e4c18dd04,25,36),(0x1b7f244cf589d1be08,25,39),(0x233540f72fc1a2c4828,25,46),(0x5ee90a7e4576abadd8,26,29),(0x441d6232f5759ebed52,26,44),(0xf0d41df8535009f090,26,51),(0x18eee71469c121d39a6,26,56),(0x135a01a1b41b7b0f54,27,27),(0x4d4fa5d2e66adb6f80,27,39),(0x1cff688a6943ca53cba,27,49),(0x21e5be4ac5c986c31a6,27,50),(0x1612d427992b6508040,28,51),(0xe1ec5f11e20df880c0,29,29),(0x4ff42262d5ed0e7cc,29,40),(0x7012b27915cff561772,29,47),(0x6fae7d6d2ac962350d4,29,49),(0x170de16397f4a2a7736,29,50),(0x11dcfb8562570c78f52,31,51),(0x93218f47bb79220798,33,51),(0x283eba2e2cebfbeffca,35,44),(0x13100c86b48d8e62efea,36,46),(0x3a6c7954109fc8a329,38,49),(0x2f0c0fbcf7bf5f3a5,39,39),(0x9ae4331a759394dd,39,42),(0x799a04c78a8d22e5aa,39,43),(0x47eac723dd252ec71c,39,44),(0x6201d13ae140a48c5b,39,51),(0x7ae15b64c84a74bfdd,39,52),(0x660fb52aff57b522d,40,52),(0x848270fa41b482aec,41,46),(0x63a6dece5cf15d621c,41,48),(0x119d1892cfe61bfa25,42,46),(0x9b9bd3a5f371b09ddc,42,52),(0x9f092ae96b8b6992f5,42,55),(0x124de4bed4c59b04dd5d,43,44),(0x30e633d109c264e0cb2,43,56),(0x3b088d9e12087d69aee,44,47),(0x61fcab1b2a53a79bac9,46,46),(0x92afd01169fa25ca753,46,50),(0xe7b3876cc93c1ecf2d4,47,50),(0x71acfe68c6a20030cf7,47,51),(0x471aa0c17487f371819,47,56),(0xb664e2c1faed9e77aa,48,49),(0xae354676ced1b1814f0,48,50),(0x177c96ff0febf15e5599,51,56),(0x520cad816e2cd9d60bd,55,55),(0x4784b4ab882a420e8c3,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1353 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1353

namespace W113Vega13.C00.N1355
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1355
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1355.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x90c0e51fc31ef97d64,0x100101211000,[.raw 2 0x37ddd7f 17 0x131021e3805371e32012a0a210c163c0d]⟩,⟨2,0x14b9efddb8c87723570,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020f34053305320a2f0a230220081d041b0219040d1915]⟩,⟨2,0x1f714ca301a348da08,0x100100121100,[.raw 2 0x37df75f 10 0x12b0201380136013006]⟩,⟨2,0xce52ea63f792ad3b4,0x100101210001,[.raw 2 0x37dddfd 14 0x13701320131060138012f012c06]⟩,⟨2,0x1024f0f0e9ae45cfb22,0x120101011001,[.raw 2 0x37ddd7d 6 0x13602013802]⟩,⟨2,0x1188591d263b8a6c4c,0x1000010121100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,0x3bba861be244fb004,0x1001010111002,[.raw 2 0x1f7757f 10 0x132012f012c06013702]⟩,⟨2,0x10b080662967daf858,0x1001010111200,[.raw 2 0x1f7757f 8 0x134020904013702]⟩,⟨2,0x1efd35e5c7027dc8f4,0x110120101100,[.raw 2 0x35df75f 10 0x1380131012d06013002]⟩,⟨2,0x40253e22905fa88e40,0x110120001110,[.raw 2 0x35dff57 8 0x133020132020604]⟩,⟨2,0x151df87b0d85a89c4,0x111011002011,[.raw 2 0x3575ff5 6 0x12f02012c02]⟩,⟨2,0x47a6a294fb08fd5de4,0x1011010020111,[.raw 2 0x1d77fd5 23 0x534053305320530052e052c041d0216040e0a13013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1355.length) := [(0x1c7b9c863f4e76c4f36,1,57),(0x3df70a04598bc165826,3,51),(0x19809078b5b5fa91b5a,3,57),(0x5fdb055fce93a423fe,9,39),(0x27bca4f5686aa2b18b6,13,47),(0x152afdfc185a96d4966,13,57),(0xd3b5f75df5be61f268,14,36),(0x1693c6e4bba13ab4e,14,39),(0x27d95348ede32768fde,14,44),(0x5ccb70a39a1b459b82,14,57),(0x619b2dc46cf937b9f0,20,29),(0x1290487c15db72efe5a,20,43),(0xb1d5b987b0aa5180e6,20,46),(0xe5a6774bf05598fe32,20,52),(0xb46ec7471edb47aa50,22,29),(0x12aeccc0b07c180dd20,22,44),(0x85c2b68dd73ae7358,22,51),(0x1195af521309f8a123a,22,52),(0x2a598a84c84c1596624,22,56),(0x587e87a27ef52420,23,29),(0x352cc1747f5886ec2c,24,24),(0x2f434ab9791bdef56,24,39),(0xcba6aceb4165d190f0,25,29),(0x1941e6ba816e9f1816a,25,49),(0xd0d16ab34e33fa9c76,25,50),(0x21a6b521220aaa44,25,52),(0x144fe3953abac967f5c,25,56),(0x1a5180c356b246257c,26,29),(0x3cb1d2b6a44f040b6c,26,50),(0x19010489d27bcd72880,27,36),(0x44a2eea8f99949fdc,27,39),(0x3acf1504a9fba93404,27,46),(0x12580077334752dc7f4,27,49),(0x327046d4bab554177a,27,50),(0x498baa870faba324bc,28,51),(0x671a7587bd34dda05c,29,29),(0xd0e45380343dce6788,29,44),(0x2c3fac0d5ce351ca51a,29,49),(0x12e2b0f91c1fa626788,29,50),(0x2f358d235adcef17106,29,51),(0x223e66c523fca507b28,29,54),(0x345f22f21551fb6d1f4,29,57),(0x2aac16a7bab5d85ce8,31,56),(0x6fb0284bca06cb0804,32,36),(0x5535acd423168ba426,32,49),(0x3ed20abadcf871fdf9e,34,43),(0xbb92d8dd91457bc9fc0,34,47),(0x37da3f40583a7e3c3d2,34,52),(0x74ca8d2b09ed6661b98,35,57),(0x62302c3a400122ac484,36,46),(0x3a7ced4704d996f5978,36,48),(0xbb4e648c223b96c5d8e,36,52),(0x78476c6d21abfb701e,36,55),(0x4c41f01ace563690954,36,56),(0x211423efd15056a2bf,37,48),(0x29cc1c549913f37e02,38,49),(0x26bf95bdffe71ffb,39,39),(0x102ffa5a7e776e462,39,43),(0x9f305a67cebe44ef7,39,48),(0x2f8994dc27baf4f603,39,51),(0x22ef2f508317634c1,39,53),(0x6afff1ce878341830,39,55),(0x1676890668d4ba7436,39,57),(0x4a9963260b35049ef,40,47),(0x252c125c8e0785437d,42,55),(0xa7cf65360daf2d3af87,43,44),(0x20c0032afe7b3bf915,43,45),(0x1f953429396d87cf211,43,51),(0x48d1655e8034bb43f1e,43,57),(0x50d50b87b0799754fae,44,47),(0x211423efd15056a2bf,45,46),(0x948b0ed2c733966715,45,51),(0x363a4b2dba45765fed8,46,50),(0x1634e568cac33a13ea,46,51),(0x5d40a13ec60be040e9f,47,50),(0x5d9cd14d80dc7582b63,47,51),(0x161076b2fcd617942ca,47,57),(0x1051787438a5799b1b8,48,50),(0x1311ff05a43cf3b0678,49,49),(0xa4d2bac31d03a14f5da,52,57)]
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
theorem conclusion : AffineWireTree.Solves t1355 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1355

namespace W113Vega13.C00.N1356
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1356
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1356.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3997d,0x100101211000,[.raw 2 0x37ddd7f 17 0x131021e3805371e32012a0a210c163c0d]⟩,⟨2,73153,0x1000100211100,[.raw 2 0x1fdfd5f 35 0x12c020196397d327d3102c52f192b0c2a0829058a233c1f321d0a1c0a1b0a19058a1b]⟩,⟨2,0x34fc1,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c0205390a3405320a2f052b0220021f061d021b0219060d1917]⟩,⟨2,0x24b5f,0x120101011001,[.raw 2 0x37ddd7d 6 0x13602013802]⟩,⟨2,0x29246,0x1021010100110,[.raw 2 0x1f777d7 6 0x13802013602]⟩,⟨2,15094,0x111011002011,[.raw 2 0x3575ff5 6 0x12f02012c02]⟩,⟨2,13074,0x110120101100,[.raw 2 0x35df75f 10 0x1380131012d06013002]⟩,⟨2,0x1ef95,0x110120001110,[.raw 2 0x35dff57 8 0x133020132020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1356.length) := [(3939,0,0),(9495,0,1),(9316,0,2),(9989,0,3),(8168,0,4),(9351,0,5),(9397,0,6),(9760,0,7),(9285,0,8),(9719,0,9),(9758,0,10),(9698,0,11),(9703,0,12),(4708,1,1),(8519,1,2),(9774,1,3),(10173,1,4),(8990,1,5),(8426,1,6),(8937,1,7),(8248,1,8),(9208,1,9),(9537,1,10),(9755,1,11),(9680,1,12),(21233,1,39),(4275,2,2),(9341,2,3),(9766,2,4),(9211,2,5),(9349,2,6),(9920,2,7),(8924,2,8),(9598,2,9),(8888,2,10),(8520,2,11),(9196,2,12),(3959,3,3),(9485,3,4),(9826,3,5),(8984,3,6),(8661,3,7),(8687,3,8),(8503,3,9),(8589,3,10),(9179,3,11),(0x57d9d,3,12),(79945,3,37),(0x4f9f2e,3,50),(0x5fbf2e,3,51),(0xe5294,3,52),(0x23764,3,56),(3993,4,4),(9663,4,5),(8891,4,6),(8766,4,7),(9225,4,8),(9395,4,9),(9956,4,10),(10228,4,11),(9729,4,12),(4101,5,5),(9466,5,6),(9153,5,7),(9609,5,8),(8549,5,9),(9387,5,10),(9633,5,11),(9103,5,12),(4732,6,6),(9427,6,7),(9922,6,8),(10158,6,9),(9057,6,10),(8097,6,11),(8252,6,12),(4296,7,7),(10358,7,8),(9282,7,9),(9284,7,10),(8662,7,11),(8116,7,12),(4694,8,8),(9800,8,9),(8271,8,10),(7711,8,11),(8775,8,12),(3956,9,9),(8541,9,10),(8997,9,11),(8935,9,12),(18914,9,39),(0xaa3c7,9,51),(4193,10,10),(9314,10,11),(9805,10,12),(0x3a466,10,48),(4846,11,11),(10003,11,12),(4657,12,12),(698,12,14),(9561,12,29),(0x1c873d,12,43),(0x13cc6a,12,48),(0x825f3,12,49),(0x3069f,13,47),(65484,13,49),(79380,14,18),(29058,14,34),(0x194984,14,36),(5608,14,39),(0x459f4,14,44),(0x6fec4,14,47),(0x360cf,14,49),(31053,17,44),(95714,18,29),(0x9605f,18,44),(0x41bb8,18,51),(0x53ba4,18,52),(0x31a22,18,57),(35159,20,57),(0x4738f,22,50),(64795,23,50),(47930,23,57),(0x681da,24,34),(0x20ea0,25,44),(25876,25,50),(0x13cb23,29,36),(12981,29,39),(1568,29,40),(5712,29,45),(0x80871,29,47),(0x727d0,29,48),(0xfd1df,29,49),(0x45e72,29,50),(0x64f70,29,51),(0x94a3d,30,44),(9826,31,44),(0x23d50,32,36),(0x542c3,34,45),(42464,34,48),(34301,36,38),(0x1e373,36,43),(0x1c218d,36,45),(0x2b1d6,36,46),(0x2611ea,36,52),(0x420f9b,36,57),(0x49311,37,47),(0x5236e,37,48),(365,39,39),(60026,39,43),(26098,39,51),(47254,39,57),(0x25a3a4,45,49),(0x4505d,45,51),(62426,46,50),(0x4aaaa,47,50),(75240,47,51),(0x6c6dd,47,56),(0x202ce,47,57),(0x1da6d0,48,49),(0x67446,48,50),(0x2a4cb,48,56),(0x25ac6f,49,49),(0x763c1,49,54),(0x2817c,50,55),(0x1265e9,50,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(354,![1,22,-14,22,23,-5,-33,-19,-36,-9,16,40,28]),(511,![5,10,29,11,-12,-33,6,-34,40,-25,25,26,-21]),(352,![6,17,15,0,-2,0,-17,-15,-10,6,-25,40,9]),(356,![12,9,16,-40,-13,15,13,-7,10,-15,-18,-14,-8]),(1249,![2,-1,8,-1,-17,25,-27,-24,7,40,22,-10,-20]),(0x261e4,![3,1,1,0,3,-4,-3,-1,2,-3,2,0,-4])]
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
theorem conclusion : AffineWireTree.Solves t1356 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1356

namespace W113Vega13.C00.N1358
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1358
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1358.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1f7548fb4d8228b1364c,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020f34053305320a2f0a230220081d041b0219040d1915]⟩,⟨2,0x282335f224aef9829840,0x100101211000,[.raw 2 0x37ddd7f 27 0x131020a380a32052e052c3222041d021b021a0a150414080e3217]⟩,⟨2,0x10a0cd92105cfe22a598,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0x9d091c583d2d26081f0,0x100101112000,[.raw 2 0x37dd5ff 8 0x131020138020904]⟩,⟨2,0xa43fb32ac4c44b16346,0x1000010121100,[.raw 2 0x1ff775f 22 0x13402012a01290128012701261421461d141a01af11]⟩,⟨2,0xb719729e0f97318629a,0x1001010121100,[.raw 2 0x1f7775f 21 0x13702020405380534053114240a23081d020e0f0f]⟩,⟨2,0x36f2fbb16b240eb2560,0x100101121000,[.raw 2 0x37dd77f 29 0x131020a38143405330a32052e052c0e1d021a021802150214080e1919]⟩,⟨2,0x766e22e1bb34f7c7a58,0x1001020111000,[.raw 2 0x1f7f57f 19 0x13702053414240a23021f021d041b020e0f0f]⟩,⟨2,0x27886c6a0702013d302,0x1001010121000,[.raw 2 0x1f7777f 19 0x137020534052b0a240221041d0215020e0a0f]⟩,⟨2,0x17f0a6f84a115e53d70,0x1011010200111,[.raw 2 0x1d77fd5 27 0xa380a32052e052c3222041d021b021a0a150414080e3217013102]⟩,⟨2,0x14c9700dda794ee35ab4,0x1010010002111,[.raw 2 0x1df7fd5 8 0x138020131020904]⟩,⟨2,0xe6da15d48a947d49af0,0x110120001110,[.raw 2 0x35dff57 8 0x133020132020604]⟩,⟨2,0x75b39f32cebaa62d4c6,0x111011002011,[.raw 2 0x3575ff5 6 0x12f02012c02]⟩,⟨2,0x106dbc6e244df4fd5d4,0x110101002111,[.raw 2 0x35ddfd5 6 0x13502013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1358.length) := [(0x2f2409aa843d0a8cc8c8,13,29),(0x4a62b236eeecd3825330,13,49),(0x2395cea6a22584be6ea8,13,55),(0x666451a5c2552e9d06e0,13,56),(0xa68b2b3a0f584962744,14,14),(0xa4d0dff56f86b09ef10,14,18),(0x10f473cd6cf7edfacc68,14,19),(0x68f5047bc497780291a,14,39),(0x814bb5ddb81d0dafaa8,14,43),(0x769de3b50e1762ed625c,14,44),(0x3b807c7bda61328fa030,14,55),(0x38385c0c37a157283f30,14,56),(0x52cdee2e6e598e42c8c,16,29),(0x3288f74367385cafad10,16,43),(0x25c8bee52277f26aeffe,16,47),(0x48983763e4194a164f68,16,56),(0x3f4be5bd66304bb9c034,18,43),(0x2016f7427bf0d9b56f6,18,49),(0x18dd517f3f23c33d89f6,18,51),(0x25972263df2e74a82ce8,19,35),(0x10b229d654567cae6412,19,43),(0x608439e1f8465701dba,19,56),(0x6e97242823fd1a35e048,20,34),(0x5daa5010de29b4137ade,20,46),(0x1277207fb8ec50c9aff8,20,50),(0x207abba760886f91af90,21,50),(0x10a3b7a643a200578a08,22,29),(0x18ffdbfcabf8fe2c864,22,34),(0x4a55673e4452c1907f20,22,36),(0x27ba15a13b588562d64,22,42),(0x1dc98b45eb978587e608,22,46),(0x5d22b1408007d8a2d632,22,50),(0x16961f64e7f65b8f273e,22,51),(0x8c02b27c20da2d86e08,22,56),(0x4e905b8afbf8dc8f58e,23,46),(0x13ba5ae05c4de29f3ac2,23,55),(0x16a3091541869026880,25,39),(0xe05d7a48afbcfd7f722,25,46),(0x90797d304a239e7024c,25,55),(0x1d419981582a22aff7d0,26,29),(0x7bb0b0042fd097d63cc4,26,36),(0x8fa80e3b6916a33bdde2,26,55),(0x81e3d073e9e93ec37ea2,26,56),(0xeb35806709c6aa3ba14,27,36),(0x544da689c0005063d78,27,39),(0x38fb7b1b54ec7e29c6,27,42),(0x215d089bf5bd1817f230,27,45),(0x1c39959749395b3a16b8,27,46),(0x15287b8d9afaa0473840,27,50),(0x144b02c4409c64d0efb4,28,29),(0x31c5438b8c52d238f8de,28,56),(0x1787bb766ff5bbccd480,29,34),(0x4468f3a6d9c9517416,29,40),(0x223397a78e1fd0e5644,29,41),(0x1b476ff21588b06426b2,29,47),(0x1e1ae6abbaaf5f51c1da,30,44),(0x2bd4a338ccd0aac008e0,32,44),(0x1d62b605509a8e35660a,32,56),(0x2a92cc2a5689e2fd55a4,33,49),(0x730f1a82f9017e34e962,35,56),(0x1de7f42bdb1654003122,36,47),(0x12f55bca2ec1928e763b,37,48),(0xe082268e4d5a4034521,38,49),(0x92359649f7a3b2ce455,38,55),(0x7e29864c0258a894df4,39,43),(0x22c203e65329a8e633b,39,51),(0x6451d55b1d58526ea1,39,56),(0x15dca75d9a8c70c695b,40,47),(0x34c311ec5dcfa194376,40,49),(0x24df47accbdbd465882,41,47),(0x787d21d417f24823d41,41,49),(0x93a10c68b68d15f0214,42,46),(0x1787ad7edb750220841,42,47),(0x10362c7e28541d9f9063,42,48),(0x9bc9068d830c70d315,42,53),(0x73b6423e124a435125a8,43,44),(0x3603f6e58a371a2a6010,45,45),(0x196e709657a5884f09e8,46,50)]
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
theorem conclusion : AffineWireTree.Solves t1358 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1358

namespace W113Vega13.C00.N1360
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1360
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1360.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x55349,0x100101211000,[.raw 2 0x37ddd7f 21 0x1310205330532052c0a22021d02160415020e0f11]⟩,⟨2,0x2c8ed,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020f34053305320a2f0a230220081d041b0219040d1915]⟩,⟨2,0x1df4e,0x120101011000,[.raw 2 0x37ddd7f 21 0x1390205330532052c0a22021d02160415020e0f11]⟩,⟨2,20887,0x110101021000,[.raw 2 0x35ddf7f 21 0x139020534052c0a22021d021b021a0219020e0a11]⟩,⟨2,90563,0x110101020111,[.raw 2 0x35ddfd5 19 0x534052b0a240221041d0215020e0a0f013702]⟩,⟨2,16356,0x1021010100111,[.raw 2 0x1f777d5 21 0x5330532052c0a22021d02160415020e0f11013902]⟩,⟨2,10001,0x1001021110001,[.raw 2 0x1f7d5fd 8 0x132020604013302]⟩,⟨2,0x32c6d,0x110120001110,[.raw 2 0x35dff57 8 0x133020132020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1360.length) := [(23364,0,0),(45422,0,1),(45203,0,2),(44804,0,3),(47283,0,4),(45133,0,5),(45546,0,6),(45507,0,7),(45076,0,8),(44893,0,9),(44835,0,10),(45036,0,11),(45215,0,12),(22685,1,1),(45875,1,2),(46007,1,3),(45006,1,4),(45572,1,5),(45582,1,6),(45677,1,7),(45927,1,8),(46089,1,9),(45675,1,10),(45952,1,11),(45793,1,12),(0x46e05,1,14),(22814,2,2),(45677,2,3),(45277,2,4),(45861,2,5),(45626,2,6),(45579,2,7),(45565,2,8),(45530,2,9),(45924,2,10),(45632,2,11),(45639,2,12),(0x104703,2,36),(22662,3,3),(45402,3,4),(45620,3,5),(46095,3,6),(46016,3,7),(45737,3,8),(45330,3,9),(45307,3,10),(45625,3,11),(45640,3,12),(0xbc86e,3,14),(0x38b952,3,34),(23410,4,4),(45161,4,5),(45065,4,6),(45077,4,7),(45243,4,8),(45532,4,9),(45384,4,10),(45271,4,11),(45285,4,12),(22664,5,5),(45966,5,6),(46030,5,7),(46074,5,8),(45885,5,9),(45126,5,10),(45916,5,11),(45750,5,12),(22651,6,6),(45326,6,7),(45564,6,8),(45911,6,9),(46301,6,10),(45690,6,11),(45718,6,12),(22657,7,7),(45464,7,8),(45793,7,9),(46318,7,10),(45656,7,11),(45696,7,12),(22720,8,8),(45446,8,9),(46227,8,10),(45546,8,11),(45622,8,12),(22594,9,9),(45700,9,10),(45479,9,11),(45595,9,12),(0x17ba69,9,36),(0x238ba1,9,44),(13424,9,45),(22353,10,10),(45937,10,11),(45710,10,12),(22793,11,11),(45664,11,12),(0xb0192,11,48),(0x49168,11,53),(22835,12,12),(0x24f877,12,48),(26784,14,29),(16443,14,39),(0xe2e85,14,44),(51455,14,48),(0xb9854,14,49),(0x83cec,14,51),(0x67e5e,14,53),(0xe4efd,14,57),(62974,17,29),(0x7a611,18,43),(0x2ba3d,18,51),(0x858ad,18,57),(0x32a37,22,29),(5881,22,39),(0x68c59,22,44),(0x6b712,22,45),(14255,22,51),(51029,22,55),(9284,27,29),(47639,29,29),(0x2b058,29,32),(30147,29,33),(10374,29,38),(0x2afa2,29,43),(0x2880d,29,46),(0x56d89,29,47),(0x683e5,29,51),(14379,29,53),(28668,34,39),(0x977e7,34,47),(0x158711,34,48),(0x1663c0,34,51),(0x6ddbc,34,53),(0x1f0423,35,44),(0x59d0c,35,51),(0x10fff3,36,43),(0x318aa9,36,46),(0xca7f8,36,57),(946,39,39),(39263,39,43),(22037,39,45),(27108,39,46),(15118,39,51),(938,42,53),(0x1fa7c9,43,44),(0x6960d,43,47),(0xbb1ed,43,49),(0x165be7,43,51),(64599,43,53),(0xf9c61,44,45),(0xf47c6,44,46),(87177,44,55),(0x57a32,44,57),(0xa2afc,45,51),(0x1a1ec,45,53),(0xcfa80,45,55),(0xa4158,45,57),(0xe3dac,46,55),(0x18db8e,47,50),(0x62894,47,51),(0xbe7f3,48,49),(0x1851b8,48,57),(0xd6163,49,49),(0x2a7e74,49,57),(0x102b96,50,53),(0x108b59,51,53),(0x195778,51,57),(0x65d57,53,57),(0xf0506,55,55),(0x1c8b3,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(74420,![0,3,0,2,1,-1,-2,-1,-2,-1,-2,4,2]),(466,![20,-32,15,22,-19,-23,-6,3,28,40,-16,22,8]),(1359,![20,-5,-6,21,-9,19,-25,-26,-14,8,40,-3,0])]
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
theorem conclusion : AffineWireTree.Solves t1360 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1360

namespace W113Vega13.C00.N1361
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1361
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1361.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x5725e,0x100101211000,[.raw 2 0x37ddd7f 21 0x1310205390532052e021d021602150210020e0f11]⟩,⟨2,0x45177,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020f34053305320a2f0a230220081d041b0219040d1915]⟩,⟨2,6028,0x1001021110001,[.raw 2 0x1f7d5fd 8 0x132020604013302]⟩,⟨2,30523,0x110101011002,[.raw 2 0x35ddd7f 6 0x13602013902]⟩,⟨2,0x2aa75,0x1001010100112,[.raw 2 0x1f777d7 6 0x13902013602]⟩,⟨2,0x21a94,0x110120001110,[.raw 2 0x35dff57 8 0x133020132020604]⟩,⟨2,10908,0x110101002111,[.raw 2 0x35ddfd5 6 0x13502013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1361.length) := [(7372,0,0),(15993,0,1),(15580,0,2),(14415,0,3),(15843,0,4),(15524,0,5),(16519,0,6),(16263,0,7),(15811,0,8),(15312,0,9),(14654,0,10),(15168,0,11),(15515,0,12),(7418,1,1),(15613,1,2),(15868,1,3),(15452,1,4),(15631,1,5),(15692,1,6),(15684,1,7),(15800,1,8),(15753,1,9),(16207,1,10),(14995,1,11),(15444,1,12),(0x4727a,1,14),(7874,2,2),(15697,2,3),(15501,2,4),(15687,2,5),(15477,2,6),(15563,2,7),(15498,2,8),(15550,2,9),(15723,2,10),(15507,2,11),(15747,2,12),(0x5e098a,2,36),(7208,3,3),(16092,3,4),(15108,3,5),(17094,3,6),(16572,3,7),(15945,3,8),(14933,3,9),(14122,3,10),(15370,3,11),(15524,3,12),(0x366df,3,29),(0x5796f,3,45),(0x1d130e,3,50),(0x65d46,3,56),(7805,4,4),(15363,4,5),(15352,4,6),(15668,4,7),(15706,4,8),(15633,4,9),(15659,4,10),(15917,4,11),(15420,4,12),(7983,5,5),(15773,5,6),(15356,5,7),(15520,5,8),(15794,5,9),(16121,5,10),(14931,5,11),(15796,5,12),(7193,6,6),(14518,6,7),(15110,6,8),(16059,6,9),(16059,6,10),(17151,6,11),(15968,6,12),(7632,7,7),(15297,7,8),(15543,7,9),(16350,7,10),(16062,7,11),(15622,7,12),(7671,8,8),(15515,8,9),(16143,8,10),(15749,8,11),(15803,8,12),(7807,9,9),(15582,9,10),(15192,9,11),(15861,9,12),(6910,10,10),(15530,10,11),(14774,10,12),(0x1d63ac,10,55),(7531,11,11),(16104,11,12),(7678,12,12),(0x9b56a,12,46),(0x2d4042,12,47),(0x3d181,12,51),(0x3cf59,12,53),(0x1c7fd,13,55),(14912,14,20),(0x187b0,14,22),(0xd41ea,14,36),(0xc33f5,14,44),(0x9895a,14,49),(0x6a7db,14,53),(68376,14,57),(0x2ea42,15,55),(0x1cb0b,16,29),(42456,18,44),(0x6e499,18,51),(46449,21,55),(0x7c79a,22,44),(0x7e363,22,45),(0x8563b,22,55),(0x30de4,25,55),(0x2df7a,26,55),(89,27,39),(28665,28,29),(0x4d4cb,28,44),(0x21f01,28,55),(66968,29,32),(3705,29,39),(14792,29,40),(0x47501,29,43),(41335,29,45),(0x9f9b0,29,47),(0x4ecf1,29,49),(0x427a6,29,51),(0x92a90,29,54),(408,31,39),(4221,32,39),(0x3530a,32,55),(0x461a5,33,55),(0x49928,34,47),(0xcb27a,34,48),(0x10a8e6,34,51),(0x1a351,34,53),(0x68deb,34,57),(0x3e457,35,44),(78029,35,57),(0x480890,36,46),(0x27ef68,36,48),(0x7c2b7,36,52),(40928,39,43),(14158,39,45),(19401,39,46),(34503,39,51),(52327,39,52),(45425,39,56),(0x2f6062,43,44),(10251,44,45),(0x42011,44,47),(0x8df49,44,54),(0x1bcbab,45,49),(0xb1f36,45,51),(0x165ab9,46,57),(0x7e3b3,47,50),(0xcb449,47,51),(0x117f47,48,56),(0x1d45ba,49,49),(0x3100b,50,57),(0x3d9f8,51,51),(0x83398,51,53),(0x5dedf,54,55),(0x487b4,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(4,![6,-30,2,-10,-13,10,16,7,18,13,21,-40,-15]),(287,![3,1,6,-5,-16,27,-22,5,20,21,-34,18,-40]),(185,![32,-9,-2,38,-10,5,-40,-22,-7,13,39,10,-1]),(0x3324d,![0,4,2,-2,0,1,-2,-1,-1,2,1,-3,1]),(1246,![12,-12,4,-16,-23,34,-21,-4,16,25,28,-40,-28]),(803,![9,7,-2,18,16,-23,-40,25,6,-21,10,-2,-27])]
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
theorem conclusion : AffineWireTree.Solves t1361 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1361

namespace W113Vega13.C00.N1362
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1362
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1362.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x51ea2,0x1001010200110,[.raw 2 0x1f77fd7 25 0x136020a3505320531052e01281e2428230621021d041c2815]⟩,⟨2,0x1f8d1,0x100101211000,[.raw 2 0x37ddd7f 29 0x131021e3637321e2e012a0a240a220a210c1d18160c150a100e0e7819]⟩,⟨2,0x1fa27,0x110101211001,[.raw 2 0x35ddd7d 25 0xa3505320531052e01281e2428230621021d041c2815013602]⟩,⟨2,0x2da16,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c02143405320a2f0a23021e0a1d041b040d1911]⟩,⟨2,0x1ee77,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x12c020a36053205310a2f052d05250a241e23021f061d02151417]⟩,⟨2,31337,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,57043,0x110120001110,[.raw 2 0x35dff57 8 0x133020132020604]⟩,⟨2,3805,0x110101001112,[.raw 2 0x35ddf57 6 0x13502013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1362.length) := [(1212,0,0),(2724,0,1),(2441,0,2),(1085,0,3),(1427,0,4),(2274,0,5),(2249,0,6),(2118,0,7),(1886,0,8),(2075,0,9),(1716,0,10),(266,0,11),(2179,0,12),(54037,0,40),(234,1,1),(2133,1,2),(2193,1,3),(2487,1,4),(1528,1,5),(795,1,6),(2022,1,7),(1476,1,8),(1807,1,9),(2886,1,10),(2736,1,11),(2079,1,12),(1003,2,2),(1326,2,3),(1918,2,4),(2143,2,5),(2360,2,6),(1573,2,7),(2179,2,8),(2272,2,9),(1779,2,10),(983,2,11),(2337,2,12),(530,3,3),(2308,3,4),(2467,3,5),(1886,3,6),(2131,3,7),(2440,3,8),(1799,3,9),(1721,3,10),(1633,3,11),(963,3,12),(0x21eb23,3,45),(0x2889a4,3,51),(0x248c04,3,54),(977,4,4),(1695,4,5),(784,4,6),(2987,4,7),(1653,4,8),(2104,4,9),(1879,4,10),(1919,4,11),(1702,4,12),(885,5,5),(3015,5,6),(1062,5,7),(2025,5,8),(1692,5,9),(1992,5,10),(2756,5,11),(2366,5,12),(1539,6,6),(1089,6,7),(2503,6,8),(2170,6,9),(3131,6,10),(1573,6,11),(1648,6,12),(86675,6,40),(0x302e91,6,49),(1024,7,7),(1586,7,8),(2099,7,9),(1546,7,10),(2664,7,11),(2328,7,12),(827,8,8),(1514,8,9),(2156,8,10),(2778,8,11),(1991,8,12),(391,9,9),(1791,9,10),(2401,9,11),(0x178938,9,12),(0x5fefc4,9,36),(4136,9,40),(0x3ccf3,9,47),(488,10,10),(1630,10,11),(2179,10,12),(0xb9b02,10,45),(0x1a52c1,10,47),(44321,10,49),(683,11,11),(643,11,12),(0x23d67,11,47),(833,12,12),(0x99122,12,14),(0x14efc3,12,29),(47967,12,38),(0x1a8908,12,47),(0x74bde,12,48),(0x3fab73,12,49),(0x3a5a41,12,52),(0x38364,13,44),(0x47502,13,47),(0x3397fb,14,36),(0x7e6e8,14,47),(0x3972b,18,46),(0x1cff6,18,51),(0x3b55a,18,52),(84165,21,44),(96861,22,48),(0x91167,24,36),(19006,25,44),(0x1053f9,29,36),(8657,29,39),(15169,29,40),(0x2a89e,29,45),(0x6a79d,29,47),(0x27dd3,29,48),(0xc8fe8,29,49),(0x3317b,30,44),(23333,32,44),(23035,34,39),(0x70a39,34,45),(0xfad76,34,48),(17101,35,39),(66631,35,40),(0x2c10eb,35,44),(0xd4e9d,35,45),(0xd06e4,35,48),(20481,36,38),(0xfb95e,36,44),(0x3b077f,36,45),(0x31ca91,36,46),(0xb64cc,36,48),(0x21d8e0,36,52),(51444,38,47),(18056,38,49),(8169,39,46),(50848,40,46),(25744,40,48),(24821,40,49),(23137,40,50),(12893,40,54),(0x32ca2,44,46),(20073,44,52),(0xce296,44,54),(0x78578,45,46),(0x85b3f,45,47),(0x2e1397,45,49),(0x148354,47,50),(0x84074,48,49),(0x1c534,48,50),(0x1216ee,49,49),(57052,50,51),(0x10c43c,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(275,![30,-29,25,-11,-25,16,40,-28,0,-15,23,-9,7]),(754,![31,-40,25,1,-3,-3,21,-24,-25,-30,20,29,11]),(1866,![6,-19,-8,20,3,-1,-24,-7,-1,40,19,9,12]),(585,![1,29,-10,30,19,-35,17,-14,-8,4,-40,33,34]),(404,![40,13,22,-21,11,-21,-29,15,-23,1,-6,-37,29]),(286,![16,-15,-30,-39,40,-2,9,-26,19,7,-7,-2,-5]),(1869,![31,-40,13,17,-6,-14,0,-12,5,-8,31,23,10]),(4903,![3,-3,-3,0,3,1,-4,3,-1,1,-1,-1,-3])]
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
theorem conclusion : AffineWireTree.Solves t1362 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1362

namespace W113Vega13.C00.N1363
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1363
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1363.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x7da3a,0x100101211000,[.raw 2 0x37ddd7f 21 0x1310205330532052c0a22021d02160415020e0f11]⟩,⟨2,97371,0x1000100211100,[.raw 2 0x1fdfd5f 29 0x12c020f35193205312d2f052e022a5a230a22061f0a1e101d02195519]⟩,⟨2,0x1f1b4,0x1001010121000,[.raw 2 0x1f7777f 21 0x1350203040535052b0a240421021d0215020e0a0f]⟩,⟨2,52448,0x1001021110001,[.raw 2 0x1f7d5fd 8 0x132020604013302]⟩,⟨2,48760,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13502012a01290128012701261421461f141a01af11]⟩,⟨2,12671,0x1001010120000,[.raw 2 0x1f777ff 20 0x13502012a01290128012701265a21141a01af0f]⟩,⟨2,39173,0x1011010200111,[.raw 2 0x1d77fd5 21 0x5330532052c0a22021d02160415020e0f11013102]⟩,⟨2,38252,0x110120001110,[.raw 2 0x35dff57 8 0x133020132020604]⟩,⟨2,65550,0x110121000111,[.raw 2 0x35ddfd5 21 0x535052b0a24041f021d0215020e0a0f0135020304]⟩,⟨2,3744,0x110120001111,[.raw 2 0x35dff55 10 0x1330200040135020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1363.length) := [(3470,0,0),(8638,0,1),(9051,0,2),(7758,0,3),(7915,0,4),(8649,0,5),(8025,0,6),(8303,0,7),(8505,0,8),(8507,0,9),(8738,0,10),(8904,0,11),(7757,0,12),(0x51a125,0,44),(0xe61d5,0,53),(4651,1,1),(8305,1,2),(8378,1,3),(8845,1,4),(8455,1,5),(7705,1,6),(8299,1,7),(7921,1,8),(7929,1,9),(8882,1,10),(7862,1,11),(8083,1,12),(0x803be,1,45),(3918,2,2),(8850,2,3),(9021,2,4),(8334,2,5),(8683,2,6),(8503,2,7),(8039,2,8),(7883,2,9),(8116,2,10),(8324,2,11),(8234,2,12),(0xedc67,2,36),(3909,3,3),(7972,3,4),(8508,3,5),(8300,3,6),(8268,3,7),(8744,3,8),(8761,3,9),(8641,3,10),(8585,3,11),(8483,3,12),(0xba7eb,3,13),(0x587ca0,3,35),(0xe2fbc,3,45),(3931,4,4),(8343,4,5),(7914,4,6),(8263,4,7),(8676,4,8),(8822,4,9),(8851,4,10),(8433,4,11),(8648,4,12),(4269,5,5),(8303,5,6),(8425,5,7),(8534,5,8),(8562,5,9),(8648,5,10),(8046,5,11),(8393,5,12),(4444,6,6),(8391,6,7),(8990,6,8),(9086,6,9),(8063,6,10),(8885,6,11),(8813,6,12),(0x69211,6,49),(0x1ce34d,6,53),(4203,7,7),(8594,7,8),(8626,7,9),(8464,7,10),(8460,7,11),(8515,7,12),(4108,8,8),(8125,8,9),(7874,8,10),(8551,8,11),(8137,8,12),(3861,9,9),(7814,9,10),(8713,9,11),(7926,9,12),(0x10f496,9,36),(4314,10,10),(7832,10,11),(7958,10,12),(4309,11,11),(9256,11,12),(0x8e03b6,11,44),(0x20fffd,11,47),(3994,12,12),(0x74b67,12,31),(0x1b8e1d,12,47),(0x1f8acd,12,48),(0x198100,12,49),(0x2c949,12,51),(0xce781,14,29),(0x3a2fe,14,36),(0x83c5b,14,44),(0x6d8b0,14,47),(0x4a35a,15,53),(0x4d70b,17,36),(0x255d4,17,44),(92186,17,53),(82143,18,44),(0x1d305,18,46),(0x79f7d,18,51),(0x46df3,19,47),(19127,19,53),(0x862c0,20,53),(0x2329c,22,45),(51124,22,48),(0x34ae1,22,51),(0x583c2,22,53),(0x2c22a,26,29),(0x4dcd0,26,53),(82805,27,29),(0x34cfd,28,53),(30856,29,31),(0x20e73,29,32),(0x2cf78,29,33),(19665,29,40),(0x2e11b,29,43),(46165,29,47),(57482,29,48),(0x21408b,29,49),(0x59f0c,29,50),(3542,30,53),(12545,31,39),(0x5efad,32,36),(0x89bab,32,44),(22562,33,39),(0x845ee,34,47),(0x9bdee,35,45),(0xf9a5d,36,43),(0xf8d94,36,45),(0xbad26,36,46),(16888,39,43),(170,39,46),(10767,39,48),(41949,39,49),(29034,39,51),(2698,39,52),(4905,41,47),(424,42,47),(0x196b3a,43,44),(0x26b32b,43,47),(0x196e66,45,47),(26911,45,49),(0x88b8e,45,51),(0x47340,47,50),(0xe7b51,48,49),(9213,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1855,![10,40,5,0,9,-3,-40,-6,-15,-3,25,-23,5]),(610,![19,8,-2,-1,-9,18,-9,-1,10,8,25,-40,-6]),(935,![40,0,-29,35,29,-5,7,8,-20,-21,-15,-10,-2]),(90184,![1,3,1,0,0,0,-3,0,1,1,2,-4,-1]),(2133,![14,29,9,0,-5,3,-34,0,6,15,22,-40,-7]),(2269,![30,26,11,0,-11,-4,-32,-6,12,28,28,-40,27]),(352,![40,-20,-15,0,2,7,28,6,6,-14,-9,-19,11])]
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
theorem conclusion : AffineWireTree.Solves t1363 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1363

namespace W113Vega13.C00.N1366
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1366
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1366.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x4b09e640f8563e8ca6,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020a330a320a30052f0a230420041d020e0f11]⟩,⟨2,0x2ef31de2f0a64bcada,0x1000200111100,[.raw 2 0x1fff55f 27 0x12c0219340f330f3205310a30052f052e0a25041f041b02192817]⟩,⟨2,0xf9e8f55673705c3ce,0x1000100211100,[.raw 2 0x1fdfd5f 19 0x12c020f340f32052f1e23061e021b020d190f]⟩,⟨2,0x2f4bd713ce202b4bee,0x1001010210001,[.raw 2 0x1f77dfd 14 0x1320201340133012c022302060a]⟩,⟨2,0x9278cfe8a896d16a8e,0x100101211000,[.raw 2 0x37ddd7f 21 0x1310205330532052c0a22021d02160415020e0f11]⟩,⟨2,0x4051b90c112ff8aa4c,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x88060ec0f3d92ade08,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x132020133020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1366.length) := [(0x579e524755982fd4b0,1,13),(0x29f3d2b44ad27387c,12,14),(0x2b11e23bb477e2230,13,13),(0x2930fa7e6c9575c5a90,13,35),(0x25aebff49c9778f2f0,13,47),(0x14a1f95a4039b5f5468,13,53),(0x119d0161553964d5878,13,54),(0x2a84d616b6fc203100,14,14),(0x2b1e1756a032050cc4,14,16),(0x51472645eb8b4056ac,14,18),(0x50a2fc3de6ab18ff0,14,22),(0x19ba30f693f3163d0c,14,26),(0xe0dc592baef893c04e,14,44),(0x69ad176b727a40ff2a,14,45),(0x8daf165ba2eca6a1e2,15,54),(0x883ecdeb25a7a10534,16,48),(0x53c977b82776a67134,16,51),(0x98083d6600f5389426,17,44),(0xdc281920338e75a10c,18,43),(0x971893e308992bc140,18,48),(0x976c18c0b71977b610,19,47),(0xd603ab94a1bbd88a2a,19,48),(0x66a07112435138fe2c,19,51),(0x332fd1f641db59a0b8,20,35),(0xdb959644012ca8bd2,20,50),(0x224d068e67772cfe74,22,22),(0xec32aad2723956a246,22,44),(0x130d170d7970ada548e,22,46),(0xc2a8be7025402a4496,22,48),(0x83623b85202306c428,22,50),(0x11e5ba45510851693d8,22,51),(0x123e8bf06ff6590deb2,22,54),(0x4441972a827cdf205a,24,45),(0x2d6dcd9a5fae4751e2,24,49),(0x80e6ec58ee2e383adc,24,50),(0x1619b5b266c052f946e,24,52),(0x1482d7b6bc7fa4a5c,25,39),(0xe395f8c645b77a197c,25,46),(0x2be1cedad8c7cce2bc,25,52),(0x473d2d40496b479158,26,45),(0x2456d9cf67962e1c84,26,51),(0xfdbba94331300a5d4a,26,54),(0x28d6d518ea816bcb10,27,31),(0x94dbe8322dad04014,27,39),(0x63c4fef0506be9c45a,27,49),(0x5ff5bc18f0ca13ea30,27,52),(0x71efa13ca982961778,28,51),(0x2aaeadf7e6ecf4f2d4,28,54),(0x63aa6b1f92286323a8,29,34),(0x133717669e0decd7338,29,35),(0x7ada8ee873046815c,29,47),(0x831c30673b45208ab6,29,52),(0x80bdc9c8cd109a1650,29,53),(0x30357c6047e6bf34c8,30,51),(0xd8477ac09200615f24,32,36),(0x966bcf73245a5b2a8e,32,44),(0xe31aca0da2ee301f08,32,54),(0x149fc2dd0763e7c52a,33,43),(0x3ced323f3852ca744,33,44),(0x4bde535aa0809af08,33,51),(0x1e7f2fa146a21212a2,33,53),(0xc121d92d309c0eaf2c,33,54),(0x1d3ccd40cc2f2189628,34,46),(0x26f63fa7f54c65f680,35,39),(0x4031d76a79fe58d0,36,38),(0x13401dd6f0c8ec7c4a,36,46),(0x1401e81c16eece097c,38,49),(0x2b644b25302cd16f3,38,52),(0x96def9517c5c12c9,39,39),(0xfe58494cb454a7b43,39,49),(0xe175b47e88878fba2,41,48),(0x11b510d0dd917f5b90,41,54),(0x25e048a604c66dee43,42,46),(0xbcb5d45251d841b6d,42,48),(0x2a6e390dd3d94462982,43,44),(0x7705c3ffdab272b7a3,43,53),(0x8325577f7b7a727200,45,45),(0x14efff25946e02d8cc4,45,47),(0x1708f1c28124d716ef3,46,50),(0xa9214ad7e8c7eee9fc,46,52),(0x7871257993046d3038,46,54),(0x2d01563139a3697004d,48,50),(0x56f94cd7854bccc5aa,48,52),(0x13014e4f6ba35189799,49,49),(0x50e15a9d5606d45fa9,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1366 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1366

namespace W113Vega13.C00.N1368
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1368.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x6f65ba0,0x1000200111100,[.raw 2 0x1fff55f 31 0x12c02193601963464334b3219313230192e032802270a1f1e1b141901e119]⟩,⟨2,0x84ccf69,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,0x975753e,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x115eaa22,0x100101211000,[.raw 2 0x37ddd7f 25 0x13102053705360a32052c041d0616041502140210020e1915]⟩,⟨2,0xe2559a9,0x110101001112,[.raw 2 0x35ddf57 12 0x1360134012f022c08013202]⟩,⟨2,0xb3663a,0x110101201110,[.raw 2 0x35ddf57 27 0x53614340531052e142c012728230621021f041e0a012817013202]⟩,⟨2,0xc218f0,0x111011000211,[.raw 2 0x3575ff5 8 0x136020904012c02]⟩,⟨2,0xd04eef,0x111011200011,[.raw 2 0x3575ff5 26 0x1936323401af327d2f042a012702ac233c1e321d02ac13012c02]⟩,⟨2,0x11857d5,0x110100121100,[.raw 2 0x35df75f 8 0x12b020a04013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1368.length) := [(0x38ae6,0,0),(0x71516,0,1),(0x71281,0,2),(0x718c0,0,3),(0x7144d,0,4),(0x710d8,0,5),(0x71695,0,6),(0x71261,0,7),(0x715aa,0,8),(0x714e0,0,9),(0x711da,0,10),(0x719ba,0,11),(0x717c3,0,12),(0x38c02,1,1),(0x715ef,1,2),(0x7134c,1,3),(0x71715,1,4),(0x7139a,1,5),(0x71041,1,6),(0x711b9,1,7),(0x714a4,1,8),(0x714d2,1,9),(0x71568,1,10),(0x71342,1,11),(0x70fa1,1,12),(0x387c6,2,2),(0x714a3,2,3),(0x7152c,2,4),(0x71331,2,5),(0x7187c,2,6),(0x71484,2,7),(0x71a05,2,8),(0x7115b,2,9),(0x712c7,2,10),(0x717d5,2,11),(0x71752,2,12),(0x252ccc2,2,39),(0x15bac13c5,2,51),(0x38e18,3,3),(0x712fd,3,4),(0x711be,3,5),(0x710bf,3,6),(0x71263,3,7),(0x70fd4,3,8),(0x71d74,3,9),(0x71832,3,10),(0x71520,3,11),(0x720a5,3,12),(0x1054c737c,3,51),(0xb07b6290,3,55),(0x38981,4,4),(0x715a9,4,5),(0x712a4,4,6),(0x710dc,4,7),(0x71587,4,8),(0x718f9,4,9),(0x71485,4,10),(0x71375,4,11),(0x713a4,4,12),(0x38b74,5,5),(0x71817,5,6),(0x71707,5,7),(0x71588,5,8),(0x70f0c,5,9),(0x71114,5,10),(0x71652,5,11),(0x70f41,5,12),(0x389ad,6,6),(0x71a3a,6,7),(0x71017,6,8),(0x71473,6,9),(0x71a07,6,10),(0x70c43,6,11),(0x715e2,6,12),(0xbee881,6,39),(0x534be32a,6,51),(0x134fbe4ff,6,52),(0x38a3d,7,7),(0x7163f,7,8),(0x713a9,7,9),(0x70f79,7,10),(0x71729,7,11),(0x71440,7,12),(0x3893e,8,8),(0x71250,8,9),(0x716a4,8,10),(0x70f14,8,11),(0x70caf,8,12),(0x38a31,9,9),(0x7134a,9,10),(0x71b4a,9,11),(0x71775,9,12),(0x2748ffa,9,39),(0x69b71a71,9,51),(0xb9c59dfd,9,52),(0x385af,10,10),(0x71f4a,10,11),(0x71313,10,12),(0x38517,11,11),(0x71add,11,12),(0x35c623fe,11,44),(0x1812e963,11,53),(0x38dc7,12,12),(0x2d3912c3,12,47),(0x6103d39,13,53),(0x105bfd16,14,44),(0x7d47185,14,51),(0x12beadc,15,53),(0x5d6bb42,16,47),(0x422ae9f,16,48),(0x255d9823,17,44),(0xa21a89d,17,53),(0x13d8502e,18,53),(0x4537abb,20,50),(0xf0e1348,22,44),(0x29519610,22,46),(0xdd35141,22,50),(0x1228bdf4,24,52),(0xcf63253,26,44),(0x10b7372a,29,49),(0x10e832d7,31,52),(0x2478d42c,32,44),(0x48e14c1,33,44),(0x1124999,33,52),(0x345fd1c,34,46),(0x4df21ad1,34,47),(0x1035a3c6,35,46),(0x91e21055,35,48),(0xc4ef8d0,35,51),(0xc6fd9694,36,46),(0x4549c6d,36,50),(0x54968a2,38,49),(0x7cf8f1,38,53),(0xb4b603,39,43),(0xb6e845,39,45),(0x1657da8,39,46),(0x13ec65,39,47),(0xf97de9,40,46),(0x1baf67b,40,47),(0x30ad89e,40,48),(0x16dfb927,43,44),(0x4009a86b,43,52),(0x58a07c6,43,53),(0x12a8e505,44,47),(0x2634e812,44,54),(0x61b5207,45,46),(0x1b0bbc69,45,51),(0x7141792,46,46),(0x12b11d2e,46,49),(0x5201b3d9,46,50),(0x48f936c6,46,52),(0x6ac70e3,47,52),(0xdaa7009,47,53),(0x3e1b13d5,48,49),(0x2c02b7d8,48,50),(0x212248f8,48,52),(0x367b308,49,52),(0xc808cdb,49,53),(0x3df193a3,49,54),(0x1cd6e716,49,55),(0x3044788b,51,53),(0x61bf7bfe,52,54),(0x5bf960a,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x21b20,![14,-14,25,-4,13,4,-29,29,-40,-3,34,-38,-7]),(0x4ee3d,![6,9,-12,40,12,-8,-29,-14,-15,37,15,9,17]),(0x9ae3a,![30,-23,27,20,-40,15,-9,-14,-9,7,-24,17,-28]),(0x60ce3,![8,-1,12,-35,-22,26,-18,-5,1,34,20,-40,16]),(0x2f95a,![5,37,3,-14,11,-14,-27,-33,32,0,-2,-2,-40]),(0xa6c02,![3,-40,26,-2,-24,-2,11,6,6,11,-11,7,-17]),(0x6a6d8,![18,-6,3,38,-4,-32,5,-7,-7,8,-3,22,40]),(0x64075,![21,6,19,27,-16,14,-40,-13,-13,37,40,-32,-12]),(68663,![7,-18,40,7,-24,-1,6,-22,-17,6,-40,27,-39]),(0x83223,![17,5,9,40,-3,-8,-22,-23,-23,32,25,0,19])]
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
theorem conclusion : AffineWireTree.Solves t1368 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1368

namespace W113Vega13.C00.N1369
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1369
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1369.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xb32f545cae13ec,0x1000200111100,[.raw 2 0x1fff55f 29 0x12c0214370536373437331e32143101280a250a24041d181b0e197819]⟩,⟨2,0x3a6867ef03d588,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12c022836193319321e30282f142e142b012632231a1d061906180e0d691b]⟩,⟨2,0x1499a56bf533e0c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020136020904]⟩,⟨2,0xcde2525dc7ce8c,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x1ff9a06a6891758,0x100101211000,[.raw 2 0x37ddd7f 23 0x1310205360532052c0a22021d021602150214020e0f13]⟩,⟨2,0x1525a75d136aa0,0x1001010210001,[.raw 2 0x1f77dfd 27 0x13202053614340531052e142c012728230621021f041e0a012817]⟩,⟨2,0x12fa76da178d53c,0x110101001112,[.raw 2 0x35ddf57 12 0x1360134012f022c08013202]⟩,⟨2,0x2e8c7fd5e97e80,0x111011000211,[.raw 2 0x3575ff5 8 0x136020904012c02]⟩,⟨2,0x2581f7b18c3c88,0x1011010200111,[.raw 2 0x1d77fd5 23 0x5360532052c0a22021d021602150214020e0f13013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1369.length) := [(0xa88c96b2bcd0c24,2,52),(0x4796cdf3be3274,9,55),(0x36e10c69eda1010,12,29),(0x12b3ee63da22ed34,12,43),(0x33af7e0c3a02254,12,47),(0xf84d8550286ba8,13,13),(0x55931d2db9f3c0,13,29),(0x736ebe8a005d61c,13,44),(0x934a633108abc,13,51),(0x5e38b015b48d1d8,13,55),(0x374e7afaf57e3e2,14,49),(0x14e1b5c8be36154,14,51),(0xcc2fcee595ea10,14,55),(0x29394cda30171c4,17,44),(0x42c2e29f8a41264,20,46),(0xe164b9d4f80078,20,50),(0x2ac1a4e94c5460,22,22),(0x4641b1821efa634,22,44),(0x15a8b23e602f594,22,46),(0x1b96ccca4de9674,22,55),(0xbac8f298422c0,24,39),(0x2115ae9bc00dcc8,24,45),(0x1c89be96302424,24,50),(0x41f200814d35e00,24,52),(0x589ecfc986f47d8,25,36),(0x3d8e04c781b08,25,39),(0x2c2d4e7e3ccd908,25,46),(0x5a68da700d8e6b4,26,51),(0x30a15b5ec4f38e,27,49),(0x3af3c769f50f4ec,27,52),(0x17a13639a0c475c,28,44),(0x426e4be810a6848,29,34),(0x2925345f1d50f10,29,35),(0x5fbd73049ad3b56,29,49),(0x1178fdb05bb37e8,29,50),(0x1600148a298580,31,39),(0x1fc645ddafdf1c,32,44),(0x2b79e7b5a77663a,32,51),(0x2050698d0f9f08,32,52),(0x196ec896adbee94,33,44),(0x104d741fac1fc78,33,52),(0x139ef1abcdee170,34,35),(0x106c96b7748d644c,34,47),(0xbe2c6697dcb340,34,48),(0x8c0524a1520ea84,35,44),(0x1850a0808ce1281c,35,50),(0x115cd879b666ca08,36,46),(0xb4d610104b5950,36,48),(0x2ac0a3188984640,36,54),(0x9f6ab33b3a2e94,38,49),(0x3974ea90bdd9d5,38,51),(0x425f10b2584da,38,55),(0x2fa3a6e45a9ea8,39,48),(0x12ff34ada2fa9772,43,44),(0xb1e3a00ac8a6c94,43,47),(0x6a889629aaab65,43,49),(0x2c0f699ec5abbb3,43,51),(0x23858fd4bcae514,43,53),(0x28139433feb7b54,43,55),(0x1f99a27ae488210,44,47),(0x26d9cbf75d30f7c,45,45),(0x2fcf6297d4a1aef,45,49),(0x8c52040f697de0,46,46),(0x9387bb3d0980c88,46,50),(0x940b5288ca91fec,46,52),(0x3d805832ef897dc,47,50),(0xfbd32bd0a90c60,47,51),(0xd61703d41e41bac,47,52),(0x5ff2bc0661c866,47,53),(0x20776e5d39a82b8,47,55),(0xc5ca71669252215,48,49),(0x107cae544aafca60,48,50),(0x24e43e2d653f63b,48,51),(0x6cf1409a5bfa46c,48,52),(0x92ea30b58f6cf19,49,49),(0x466e40c85f7c7af,49,54),(0x29c452e8c31edce,50,50),(0x119b984de04f975,50,51),(0x176d47165506496,50,55),(0x4a17b6cb864df11,51,53),(0x27c81c93898d3fa,51,54),(0x64023a172b80696,52,54),(0x3ed258034439138,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1369 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1369

namespace W113Vega13.C00.N1370
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1370
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1370.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,35302,0x1000100211100,[.raw 2 0x1fdfd5f 19 0x12c020a340f32052f1423061e021d020e140f]⟩,⟨2,0x21b1d,0x1000200111100,[.raw 2 0x1fff55f 27 0x12c0219340f33053205310a30052f052e0a2d0a25041b06192817]⟩,⟨2,0x3db1b,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020a330a320a30052f0a230420041d020e0f11]⟩,⟨2,0x195e8,0x100101211000,[.raw 2 0x37ddd7f 29 0x131021e3537321e2e012a0a240a220a210c1d18160c150a100e0e7819]⟩,⟨2,0x1a0e9,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x27efa,0x110101211001,[.raw 2 0x35ddd7d 23 0x5340531052e01281e2428230821041c0a002813013502]⟩,⟨2,41892,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1350205340531052e01281e2428230821041c0a002813]⟩,⟨2,58030,0x110121001110,[.raw 2 0x35ddf57 8 0x133020604013202]⟩,⟨2,37946,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x132020133020604]⟩,⟨2,19162,0x100201111000,[.raw 2 0x37fd57f 16 0x13102013501340130012d012c020a0c]⟩,⟨2,42737,0x1001021110001,[.raw 2 0x1f7d5fd 8 0x132020604013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1370.length) := [(16623,0,0),(33634,0,1),(33588,0,2),(33126,0,3),(33256,0,4),(33157,0,5),(33217,0,6),(33139,0,7),(33141,0,8),(33151,0,9),(33147,0,10),(33200,0,11),(33177,0,12),(15958,1,1),(31996,1,2),(33708,1,3),(33720,1,4),(33673,1,5),(33621,1,6),(33593,1,7),(33721,1,8),(33599,1,9),(33629,1,10),(33648,1,11),(33575,1,12),(16024,2,2),(33703,2,3),(33572,2,4),(33663,2,5),(33617,2,6),(33657,2,7),(33695,2,8),(33671,2,9),(33679,2,10),(33652,2,11),(33611,2,12),(0x11a0a0,2,52),(16595,3,3),(33114,3,4),(33194,3,5),(33163,3,6),(33193,3,7),(33184,3,8),(33191,3,9),(33183,3,10),(33168,3,11),(33199,3,12),(0x112f5d,3,13),(37761,3,38),(11455,3,40),(0x49d36,3,45),(16571,4,4),(33155,4,5),(33225,4,6),(33181,4,7),(33107,4,8),(33201,4,9),(33195,4,10),(33220,4,11),(33205,4,12),(16596,5,5),(33168,5,6),(33196,5,7),(33188,5,8),(33186,5,9),(33190,5,10),(33153,5,11),(33194,5,12),(16592,6,6),(33188,6,7),(33160,6,8),(33188,6,9),(33156,6,10),(33163,6,11),(33194,6,12),(0x99cdf,6,45),(16599,7,7),(33213,7,8),(33201,7,9),(33200,7,10),(33179,7,11),(33196,7,12),(16586,8,8),(33199,8,9),(33170,8,10),(33155,8,11),(33211,8,12),(16600,9,9),(33196,9,10),(33179,9,11),(33195,9,12),(0x1415a4,9,52),(16593,10,10),(33155,10,11),(33212,10,12),(16580,11,11),(33195,11,12),(0x21d3bd,11,47),(16600,12,12),(0xc25b9,12,45),(0x14563c,12,47),(0x28d233,12,48),(0x6d7f7,13,36),(7330,13,40),(0x73cda,13,49),(0x1f84e,14,36),(6684,14,40),(0x44063,14,44),(0x36815,14,45),(0xa4c9e,14,52),(0x4fe75,15,44),(0x42b9a,15,47),(74815,16,48),(50632,20,50),(0xddaae,22,44),(0x2a58c,22,46),(0x3e496,22,48),(0x561f0,23,51),(7289,24,39),(23859,24,52),(0xaf764,27,49),(25435,27,52),(0x52747,28,47),(0x107fef,29,36),(28000,29,40),(0x9e864,29,47),(0x36988,29,49),(0xfc610,32,36),(7475,32,40),(0x4f585,32,44),(37129,32,45),(16667,32,49),(0x3e929,32,52),(0x35fac,33,36),(2950,33,40),(0x2236fa,34,47),(0x1bb35,35,40),(0x151ba9,35,44),(0x74397,35,45),(0x29b3e7,36,46),(55086,38,44),(27609,38,49),(42397,39,46),(12076,39,50),(2481,39,51),(547,40,40),(17167,40,45),(663,40,47),(0x42aeeb,43,44),(0x13d851,43,52),(0x4c80d,44,47),(0xf71be,45,45),(0x7be43,45,49),(0x52c2c,45,52),(0x22f1b,46,46),(0x12918f,46,47),(0x268533,46,50),(0x2a1ae5,46,52),(0x65c26,46,53),(0x114fe9,47,51),(0x179c5c,48,49),(0x233995,48,50),(0x1a80f3,48,52),(0xa5464,49,49),(0x53801,50,50),(0x8d9a8,50,53),(0x1f6d41,51,53),(0xdf9eb,52,53),(92567,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(81437,![1,0,0,0,3,-2,-1,-3,-3,-2,3,4,3]),(99245,![0,2,-2,0,2,-1,-4,1,1,1,-1,0,-2])]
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
theorem conclusion : AffineWireTree.Solves t1370 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1370

namespace W113Vega13.C00.N1374
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1374
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1374.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x6a6b9cfd11cd80778ad8,0x110101021000,[.raw 2 0x35ddf7f 23 0x136020a30052e052c052b1422021b021a0219040e0f13]⟩,⟨2,0x32246982c15c99b84a8,0x110101021110,[.raw 2 0x35ddf57 10 0x1360202020106013202]⟩,⟨2,0x5f2c149c6a9830e4f24,0x110101021100,[.raw 2 0x35ddf5f 10 0x1360202040130022204]⟩,⟨2,0x3447dadbd224464ec5e,0x110101021010,[.raw 2 0x35ddf77 10 0x1360201040132020204]⟩,⟨2,0x397a6cd90cbc748ecfc4,0x1001010120001,[.raw 2 0x1f777fd 10 0x1320201360202020106]⟩,⟨2,0x361c161a6d766619a3e4,0x100100121100,[.raw 2 0x37df75f 27 0x12b020f36053219300a2e0a24021d041604150214020e060d2317]⟩,⟨2,0x53643325e504bdd43f34,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0x3d6873b0b2c4ac6e990,0x110110001102,[.raw 2 0x35d7f5f 8 0x12d020133020104]⟩,⟨2,0xc453e1099cfe9d96528,0x110100121100,[.raw 2 0x35df75f 23 0x536052e0a2b0a220220021d0216020f020e1413013002]⟩,⟨2,0x19445b0b10a44ef27c38,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x13302012d020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1374.length) := [(0x11f1555f10dd68fb87b18,1,19),(0x11edd331f45d49df07394,1,26),(0x1744ef31e4204f46532c,13,16),(0xa32154b18f0a51e528b4,13,47),(0x922d89b2b1db56c84242,13,53),(0x578f7e2750f21ebdb760,14,14),(0x358a8cb249d1cb1634e8,14,16),(0xd4e4ca02e4235aecbd8,14,19),(0x4453545ef9da94fc46b8,14,22),(0x108a41ad472402ac0f14,14,39),(0x18e8c6a4fa8f9c19f68,14,42),(0xd65ad52ec970dfddccf6,14,43),(0x6bf7f46cbb2b67033b90,14,52),(0xc3427053ef7abb1ed8fa,14,53),(0x52dfdee87c7bb098f61e,15,52),(0x5a6887fe4e77d34208d2,15,53),(0x435623bac2fa4283b090,16,47),(0x62e3f2c9c4d19f33318,19,29),(0x36a76fad33b068fbe414,20,34),(0x6f33d795a3d32cc439a,20,39),(0x973213d2fe8c5e8f6954,20,47),(0x36e00c439d93eb09e704,22,29),(0x351f25b544f556348fcc,22,43),(0xb544ade6a75084240d78,22,45),(0x1100c76e6a72a90b5615c,22,54),(0x5586297c72dc3d7afc70,23,34),(0x975d0fc382c8408d7e0,24,27),(0x1cd2ecd104877ba699a9c,24,34),(0x395bbae16d5d7c629a4,24,39),(0x19e396097b0c26abffc,24,42),(0xcfbcd382bd9443cd55a,24,45),(0x8f94db38718321d21538,24,53),(0x12a0bd64b8ccff31d29c,25,25),(0x28171d1075e94deae0e8,25,27),(0xab7df91d5853cbaad52,25,39),(0x40efb5fad45ae9d801cc,25,50),(0xff016993a8d4609fb10,26,27),(0x3a8214a942e706d4dfa0,26,43),(0xb2e5a467cbac02ce7c90,26,52),(0x90b2346367035789def0,26,53),(0x3aa4acb885b97e5cdbd4,27,27),(0x2df1427b025af480726,27,39),(0x50e7db5e77cff41d046,27,42),(0x4121491a13d049abf912,27,43),(0x1683b16e95edf3667fd4,27,52),(0x13ac679d966485225a778,27,53),(0x1a3c8e7cdefb50ad264,29,29),(0x54371f52a30cdb68816,29,39),(0x408cc1400b959a72bfe6,29,51),(0x2fb9358dc28a54821908,29,53),(0xb9426d444b1eb8a8c49a,29,54),(0x1f71800850bfd1244aa,30,52),(0x1eaf6836bbe6eb40383c,31,50),(0x473be40eea71bdc3d978,32,52),(0xc728bab67f3e7998b4b0,33,34),(0x4decf22c5604bf260426,33,52),(0x5f53f0f433c62b8dfe6,34,38),(0x16bb7f01849e20ee7362,34,48),(0x171bbd85915b8a6c90fc,35,42),(0x2f662c519fbb1aeea8d,38,53),(0x76ec248bf8fdcb84ca,39,42),(0x1258cc57d01d08795c19,39,43),(0x886bd9237cda402431e,39,44),(0x1f574d1c60da4f75b187,39,46),(0x1c81c211eebac450da6d,39,50),(0x2a8dca513ba7bd191a3,40,50),(0xdd0e64f95aa01127cee,41,54),(0x1efbb14ecd7a0e4480c,42,43),(0x16033df7675aaf403052,42,46),(0x124ea617d9ef57eac664,42,48),(0x15dfaacd5fb927ca1e69,42,54),(0xa0b8a5e80f124177ce0b,43,44),(0x5db778a8f2cb40a01d8,43,52),(0x112e400d30878a9d5dfc2,43,53),(0xd06d85d7236fdafec776,44,47),(0x1d8d3a6cee1225990ee,45,45),(0x8e16228ddc1352527844,46,53),(0x4a58036f5c05cebb8d5d,47,48),(0x62bd8dbb2bc7c3f13c2a,47,52),(0x250123df3b4ab7f6a43b4,48,50),(0x121f7a743ef71ba3b8e7e,50,50),(0x2d248839459fe40c275ae,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1374 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1374

namespace W113Vega13.C00.N1375
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1375
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1375.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x4818b366ca776a3c72e80,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0x4c5c1360381c5bd634d76,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x2ae62638a7f384a6e47ec,0x100101211000,[.raw 2 0x37ddd7f 21 0x1310205360532052e021d021602150210020e0f11]⟩,⟨2,0x3bf338efe6d3bac912a0c,0x110101011002,[.raw 2 0x35ddd7f 8 0x135020a04013602]⟩,⟨2,0x255317d1bbf5af6e114e6,0x1001011020011,[.raw 2 0x1f75ff5 25 0x1300205340a2e052d0a2b0a230220021d0210020e020d1415]⟩,⟨2,0x18a0b8f22910e610e3410,0x100101011002,[.raw 2 0x37ddd7f 21 0x1350205360532052e021d021602150210020e0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1375.length) := [(0x1ea9d077ed19c94143c84,1,16),(0x2bc93c245040d354f6532,1,43),(0x3917ce8dfddc9711926c8,13,16),(0xbaffe26df91aa9d16384,13,45),(0x3798efd0cc4fbb388bb1e,13,47),(0xb9d33d7468105ff3ae460,13,52),(0x704c815b77003df1092a0,13,53),(0x297879cd7cb22aa4e126c,14,14),(0x1e69107883cafbe2d09cf0,14,34),(0x6fa06208741c1a66583a,14,39),(0x779ad5c12b5f8d184458c,14,43),(0x257bc3395c0e4835e2a92,15,45),(0xcfa23a2de7f9f95b0134,15,52),(0x45e42b156dcde63d5cf98,15,53),(0x3a27287ab41327c44c60,16,16),(0xbaad87095686bdc3efcde,16,47),(0xcc6cebac9f4dff3180ada,16,48),(0xb200103a15598e40ad4aa,16,52),(0x35249d5a5c6376990d9e6,20,49),(0x949b800d0321f00edbac,21,29),(0x3edc8eab31fc3db0709ec,21,35),(0x2fba46b47ed70dd8f0ac,21,50),(0x2aa50ef9a7d5dc418005c,22,45),(0x1f07d5d7235dd5123a4a8,23,29),(0x25971319595480268b334,23,49),(0x9cfb19262f21a2505184,23,50),(0x2a1709c03f09b5e88c860,24,34),(0x2560834ee426656635024,24,52),(0x100a6ba14188a86da0440,24,53),(0x239410602fb31f660ea20,25,25),(0xb1a38a1316d5fd8f3680,25,27),(0xe398aea71c12bfc90840,25,29),(0xd9d122cf7adab9198,25,39),(0x2e3888e0e9bbb8caaa534,25,48),(0x50013ee72b939c2234d38,25,50),(0x257dd74de74e8d6254464,26,43),(0x1dcaffa070a984df0eb80,26,45),(0x107a1512bb308371d2748,26,47),(0x2323bd117a6b687f28428,27,27),(0x2a12e3e9ac0dd1a02a18,27,39),(0x4a2bf201b94748c1c3ac2,27,49),(0x203aecc2490066de9a770,29,32),(0x135ae42065c48cdd26f50,29,33),(0x4e91e8e0d01f2992ef24,29,39),(0xb967616551f797edbca,29,40),(0x59be100a78573a4f5f38a,29,47),(0xd48673109c7bbe8e37962,29,48),(0x20b6175bbf8c0e19b8530,29,51),(0x94537732f0494671a5c8e,29,53),(0x85566b6ddf0cfd58ad024,30,36),(0x36ab0a9dd461c233eb19e,31,49),(0x718d141144ef8dd1140c,32,39),(0x6f216c986bf313c213108,33,34),(0x23c380a8b76bd4f1e6074,33,47),(0x8214e1b353e45fbbb69ac,33,53),(0x481b2aa05aae336aa576c8,34,46),(0x8ebe7049c5b9214824a82,34,48),(0xcb22ea5b85ce4a44ec10,35,51),(0x10f7ad5668222b0636ac,36,38),(0x1043c14f0217811e794c54,36,46),(0xed5ac63cc5e1578633,38,39),(0x1300282c5792ab24908dc,38,53),(0x1c3e0e594268cf53e5e,39,42),(0x16afc356aea27dda5adb4,39,43),(0x5ad6c09fc2a461c7ee0d,39,46),(0xe3ef60575d9c3c4e949c,39,48),(0x4fc3db8536732713c0b9,39,50),(0x175562b987d617008c9d,41,47),(0x1872e3b21b417660afd85,42,46),(0x5908da3d533097bfdc709,43,43),(0xc34a01f625afe5119931e,43,44),(0x11472c30d4660e0c152a5c,43,52),(0x261f654c20328579b1b488,43,53),(0xac90093e09d409eea8c8c,43,54),(0x9e396138e3cd37a38f4f,45,46),(0x10829e8a79904dad1e65f2,45,47),(0x63866e20605182d4083f5,46,46),(0x1024b65caeb39888382965,46,47),(0x816d35f99c4dcf8a35bc1,46,49),(0x20c6eeec326f72d0e32824,46,52),(0x15eac18c9705b145ba1f94,47,48),(0x2545ad36f2d998a8601dad,47,52),(0xaf6f34ac5573f0e0bbdfb,48,49),(0x1285388bc9d52a3cbbfa15,48,50),(0x270f3aac56fef4980dd4a,51,51),(0x4982526e00766e0152077,52,52)]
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
theorem conclusion : AffineWireTree.Solves t1375 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1375

namespace W113Vega13.C00.N1377
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1377
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1377.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3dd08412dd8d204f97904,0x1000200111100,[.raw 2 0x1fff55f 12 0x12c0201360135012f022408]⟩,⟨2,0x143f222ab425aae01357c,0x1000100211100,[.raw 2 0x1fdfd5f 14 0x12c0201360135012f022402230a]⟩,⟨2,0x2d9c279e91806e697bb8c,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0xa18a8dca8310bf441bd0,0x1002100110100,[.raw 2 0x1fdf5df 10 0x1360135012c06012f02]⟩,⟨2,0x26feba9ac7b669f03e6d0,0x100101211000,[.raw 2 0x37ddd7f 27 0x131020a350532052d052c0a241422041d021a04160615040e2317]⟩,⟨2,0x2384d126f2386599845e8,0x102101010001,[.raw 2 0x37dddfd 10 0x136020135012f012c06]⟩,⟨2,0xba3cc40501e107a869c,0x102101011001,[.raw 2 0x37ddd7d 10 0x136012f012c06013502]⟩,⟨2,0x8240a11341d7b3099744,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x133020135012f012b022408]⟩,⟨2,0x16c1c299953caaf8765c,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x13302010401350131012d06]⟩,⟨2,0x1d9c983d222eed7a421d8,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x13302012d020104]⟩,⟨2,0xb1bccd2fc279969f1d0,0x1012010101110,[.raw 2 0x1df7757 10 0x135012f012c06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1377.length) := [(0x816d840aeda89951b3840,7,29),(0x1ef67a79d44d19e8540664,12,43),(0x876dea515c56dc2b48da0,13,36),(0x2eb51ecd679247c6441ec,13,45),(0x8d171b2497feb10f919e8,13,47),(0x40a4b08bb9db3360c97d0,13,48),(0x4394ae3c4f37849bfd084,13,49),(0x2f090e7560a922199f2bc,13,50),(0xa384872757f0dca8ee2ec,13,52),(0x43423f51a6a619f4ddcb8,14,44),(0xea6c5b65960284c83e00,14,45),(0x176a38a0cf58bce6ddc90,15,47),(0x8782c6fbfc8a3d5a4628,15,49),(0x9a49821bfa25605bb45c,16,43),(0x1017bf147e5ee2def6f10,16,45),(0x3622f85dc6eb60a21d088,16,46),(0x7c2320a910a4824fb59ec,16,48),(0x3cdc91553d9086f377914,18,43),(0x100d5d43dfb3fa7981774,22,22),(0x4a7bb451ee38e465a8772,22,46),(0xbe76651147d9155d7d48,24,36),(0x81844c867c7eb26e5e0c,24,47),(0xc6e87db56c982de68c7c,24,49),(0x57c6e84dc8f321c2fc98,25,29),(0xded09d4ab88cb420201a,25,46),(0x22493971c021271ba6240,25,52),(0x4098c204e03776ee22e94,26,47),(0x2ad3a62b65a303adcf8d0,26,51),(0x8ae80cb34f9b8d3a71da0,26,52),(0x71bc99961e510efb2f8,27,29),(0x11415e1ce9b490ae1d460,29,29),(0x1c8d1bcea33f6a2cecfec,29,43),(0x1514f3308337d033a9f68,29,47),(0x3aa68455e6de95dcebfd0,29,48),(0x9513b12d8e9dbfbaca6ec,29,49),(0x413b295d5773fc8a0dbd8,29,53),(0x298b18c0ecf3847a642a4,29,54),(0x150a3848aeddecc18d70,31,39),(0x409908417d9db85281760,31,43),(0x575fb19199386a64c3358,31,47),(0x7dd9499c72bb22ba3eb8c,31,54),(0x16be0c83571dcdd77dec8,32,52),(0x11ebf1311a1a9b47066d0,33,47),(0x11fbfc6b557a9bda6c70da,34,46),(0x590a4650eea6b0807efe8,34,48),(0x256c04a6abef692fe81e4c,35,48),(0x1fc35bf223b3646585558,35,51),(0x27d4178a51d207a438e18c,36,43),(0x277241a98bdefd571c51ee,36,46),(0x3d45b91687dd73d3525630,36,48),(0xa3a6a5192a31201a9c1a,38,49),(0x195f577012d69b76782e,38,52),(0x50420c85995b00c01246,39,43),(0x264cbc5aa7ac9dcb9c8a,39,44),(0x16de67896eb69ae4fd36,39,45),(0x39a4d8eaebf36739bc6c,39,54),(0x4c51593e2e481da3f3a8,40,48),(0x882c2661cf513d86dbcb,41,46),(0x38aadc01ae8e64459950,41,47),(0x54f620723f5fdcd30754,41,48),(0x535903d64a6cec2cb2ba,42,46),(0xab249d193c4b50f40000c,43,45),(0x27b78047775345ac3f9e0,43,49),(0x8d95cde43801bd851eee,43,52),(0x5320cdd7062c026662e40,44,44),(0x3ef0dc880a2c019ed50f6,44,51),(0x161959278006ffe2326ec3,46,47),(0xa51bbcb2dfc35466fc6,46,50),(0x2cd948340145d8479a9dc,46,51),(0xf8ea77d675430488e1583,46,52),(0xecc73350a6b946c4b0a10,47,48),(0x631833657664f4f4b9cc,48,51),(0x617cf5a82dc434a0dce40,49,49),(0x1c14a8bfeecaba9e9d156,50,50),(0x43b1c82b71f4d798a7de5,51,51),(0x30998e4392f2ed941e02,52,53),(0x9c616231332c314bb501e,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x125054a88e762568028e0,![1,0,-1,1,2,-2,-1,-2,-2,-2,1,3,4]),(0x2d04db80cdc86c57d24,![12,2,-6,13,15,-19,-11,-22,-17,-19,6,33,40]),(0x1aa63a272595fbad6dcdc,![0,1,2,1,-1,0,0,1,0,1,-4,1,0])]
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
theorem conclusion : AffineWireTree.Solves t1377 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1377

namespace W113Vega13.C00.N1379
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1379
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1379.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x52eefc122e8a6fbb3fc,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c020f370536053205300f2f052e0a2b0a23081d041a0219060d1e19]⟩,⟨2,0x125dcb165c17398ebcf8,0x1001200111000,[.raw 2 0x1f7f57f 21 0x1340205370a240a220221021f021b0219020e0f11]⟩,⟨2,0x8ae21b206b17e5294ea,0x100101211000,[.raw 2 0x37ddd7f 27 0x131020a350a32052c0a2414220221021d021b06160415040e2317]⟩,⟨2,0xcf1c99d370d9efc18a,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b024b3701963632347d33642f042a01286424281d28191e1601e117]⟩,⟨2,0xc16b04c68c830b1bc66,0x100100121100,[.raw 2 0x37df75f 31 0x12b020a374b360a340f33018230052f3c2e0a2d02281c1d160e040d018719]⟩,⟨2,0x1637ce08e341a217efca,0x1001020110001,[.raw 2 0x1f7f5fd 12 0x132020137012f012c020108]⟩,⟨2,0x1a8a4cf0a79339c5028,0x1001100211000,[.raw 2 0x1f5fd7f 27 0x134020a37052b0a24282314220221061f021d04190215040e1917]⟩,⟨2,0x55aa63cf9b6d7b03ae4,0x1020010101110,[.raw 2 0x1ff7757 27 0x136020a370a342833052f052e232d052b01261c1d020e020d4b17]⟩,⟨2,0x2a49b4fee98f64d97b0,0x1010010201110,[.raw 2 0x1df7f57 29 0x1360205342d3328323731052f2d2b012a021f101d161b061606126419]⟩,⟨2,0x7e1e62e5e0a1ccd8c38,0x101101210001,[.raw 2 0x375ddfd 29 0x5342d3328323731052f2d2b012a021f101d161b061606126419013602]⟩,⟨2,0x1ebfb8f878ddb854d26,0x1011010200111,[.raw 2 0x1d77fd5 27 0xa350a32052c0a2414220221021d021b06160415040e2317013102]⟩,⟨2,0xdcf1336040440849f8,0x1000010121110,[.raw 2 0x1ff7757 31 0x1360130012b060a370a342833052f052e232d052b01261c1d020e020d4b17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1379.length) := [(0x7d70ec669c0048040da,1,39),(0xced247d34f415ed2900,13,13),(0x2bb9ca11bc2c01366212,13,44),(0x169fd45fdbf23271a422,13,45),(0x294c9d04b293e939753c,13,47),(0x2b879aa410a92b87fd1c,13,51),(0x1b46fe674d98ab8871f2,14,43),(0x354e997df098a069b94,14,51),(0x6b5336b3300bb6b92fe,14,52),(0x2046320f0c31e489a3a4,15,43),(0x15c63690fbf8719c4b1e,15,52),(0xdc168e75d36efbf5002,16,54),(0xef0d4b775459badb24a,17,51),(0x248d1751b444ec8a1e84,18,43),(0x18b491cc6fbf8908d6e2,18,44),(0xb0c7f62a05ff817bfa0,18,47),(0xc2b01fa268a4a5fe32,19,43),(0x467302aef9279d68ca44,19,48),(0x185291b95e85f1e09d0,19,54),(0x2100a80f5958a9269538,20,54),(0x125d2a278d04f60b498,21,52),(0x6c29e519494067e87a8,22,44),(0xcad85cc7ea07dda9d02,22,46),(0x1df2d8854c9344cad770,22,48),(0x440a6b7efb9f46258a4,22,52),(0x267c5faaf0f652e452a,22,53),(0x2cfde520d07dbcdd2954,24,35),(0x79b3ddd7021f23ec1fe,24,43),(0x702c61cc2eb38167738,25,29),(0x1e9abe8e1ca8dd47287e,25,46),(0x173bc526cbd1b815879c,25,55),(0x1433d6d6a1bb80070bac,26,44),(0xa14b322ff18a7cf12e4,29,29),(0xde85416fb533e9c9ae4,29,34),(0x869cca155a331396098,29,43),(0xe7b0e552f4cfc0508c4,29,46),(0xc1948970908a924fed6,30,55),(0x7acf575394c0e7f8c94,31,31),(0xcfefb896ffb4d8af446,31,48),(0x41a3107a0293553dda6,31,49),(0x21ab1f4dc61bbad7d5fe,31,55),(0x32f1c9d78f699df4b08,32,52),(0xeedd6ce5bd0a08d284a,33,43),(0x11eee8ea5cd4e9c8fe58,33,44),(0x19ca01f48eb73104c10c,33,45),(0x16820f899a37fa575cb2,33,49),(0xdd099b4c9eec9c5a4f0,33,51),(0x128a9776c68f427bb234,33,54),(0x32b8b4cd8e18ed7c192c,34,46),(0x8d252f4596f42e464bba,34,48),(0x1a43ae0178164470be0,35,39),(0x5812bbb9a1ea387651c,36,47),(0x90c9d629585f88d5e6,38,51),(0x49d0d964ff661d36617,38,52),(0xbc72a6f8b32b47c2,39,39),(0x3506a35cd6a2852459f,39,51),(0x573346db3d8fec7677,39,54),(0xe6f53dc6b15384feee,40,47),(0x2703e0b95ec8285f9b1,40,48),(0x7ef7795f86c1591506,40,52),(0x1d3432d78474a3f6a96,41,47),(0x166e434421b799964d,41,48),(0xce2fc8706c6f4959e,41,52),(0x2f16bf9c342a55c158a,41,54),(0x55f0cd5e8a51e86c723,42,43),(0x2908f9e7529ae956a6f,42,46),(0x22b39e0c73eb6e5c06d,42,47),(0xdb6a159004d6f16236,42,48),(0x320b8f6ebc0c23a53c2,42,52),(0x49ecf19e7dd8a8b9bc5,42,55),(0x1bb7320524e6964deb66,44,47),(0x2981b9dc649bb3f29d16,45,47),(0x1cc0f36a031b9ba110ef,46,46),(0x4bb98169bb96b9446078,46,50),(0x139006344295f40c5eae,47,51),(0x1fe5a3429418d63eee3c,48,49),(0x4ee1842944e828ee6e83,48,50),(0x23c245084c72fecdd331,49,49),(0x3f4139ff3f71eef85c51,49,55),(0x177a548aa6fe1bdac8d,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1379 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1379

namespace W113Vega13.C00.N1380
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1380
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1380.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x410c3,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x52585,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0x26618,0x100101211000,[.raw 2 0x37ddd7f 27 0x131020a350a32052c0a2414220221021d021b06160415040e2317]⟩,⟨2,8604,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x13302010401350131012d06]⟩,⟨2,86653,0x101101210001,[.raw 2 0x375ddfd 36 0x2d370a34019b3301873201be310a2f0a2d01912b042a281d0e1c5a1b0e1202f21b013602]⟩,⟨2,89932,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x1330201350131012d020108]⟩,⟨2,53884,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1380.length) := [(3051,0,0),(4104,0,1),(5110,0,2),(4051,0,3),(4127,0,4),(3458,0,5),(3014,0,6),(3973,0,7),(3926,0,8),(5354,0,9),(4489,0,10),(3879,0,11),(5327,0,12),(2300,1,1),(4358,1,2),(3685,1,3),(3933,1,4),(4308,1,5),(4638,1,6),(4833,1,7),(4592,1,8),(4998,1,9),(4685,1,10),(3593,1,11),(4659,1,12),(2284,2,2),(4487,2,3),(4331,2,4),(3818,2,5),(4026,2,6),(3895,2,7),(3996,2,8),(4506,2,9),(3943,2,10),(4823,2,11),(5147,2,12),(2614,3,3),(4482,3,4),(4995,3,5),(5513,3,6),(3706,3,7),(4357,3,8),(3621,3,9),(3370,3,10),(5458,3,11),(3388,3,12),(2194,4,4),(4911,4,5),(4845,4,6),(4414,4,7),(4597,4,8),(4165,4,9),(4244,4,10),(4218,4,11),(3424,4,12),(0x1fcd10,4,52),(2198,5,5),(4934,5,6),(4205,5,7),(4276,5,8),(3206,5,9),(3595,5,10),(5939,5,11),(4271,5,12),(2544,6,6),(3633,6,7),(4200,6,8),(2810,6,9),(3665,6,10),(6243,6,11),(3599,6,12),(2645,7,7),(4549,7,8),(4541,7,9),(5768,7,10),(3136,7,11),(4612,7,12),(2125,8,8),(4016,8,9),(4873,8,10),(4277,8,11),(4627,8,12),(2607,9,9),(4937,9,10),(3715,9,11),(6109,9,12),(1951,10,10),(4076,10,11),(5138,10,12),(0x1cd103,10,47),(2246,11,11),(2342,11,12),(2265,12,12),(0x20264,13,29),(0x3aa1c,13,52),(0x1c9c5,14,43),(0x6b3f9,14,45),(0xee478,14,49),(0x3b724,14,55),(0x35e07,15,47),(0x4742c,16,48),(0x5254c,20,47),(0x21e16,24,49),(46632,24,52),(0x46063,25,52),(9502,27,29),(49850,27,31),(0x2e38a,29,31),(29416,29,32),(7009,29,40),(0x19fd4,29,43),(0x1aa89,29,45),(44580,29,47),(0x9da64,29,48),(0x9a1b7,29,49),(0x22aa0,29,50),(0x5925c,29,51),(36109,30,52),(2177,31,39),(0xa5621,31,43),(0x3a42a,31,50),(0x1c99b,31,53),(0x3ce68,32,49),(0x55a47,33,47),(26064,33,50),(0x3dbce2,34,46),(0xada45,34,48),(0x1b8d43,35,52),(0x1bc030,36,43),(0x412d11,36,46),(0x52d80,36,47),(0x178b4e,36,48),(13421,39,43),(53612,39,45),(41086,39,46),(26225,41,47),(18586,42,46),(41508,42,48),(0x181530,43,45),(0x43043,43,49),(0x24c93,43,51),(0x19b1ba,43,52),(83965,43,55),(0xbbd62,44,47),(0xf3cd5,45,47),(0xc6df9,45,48),(0xedea9,45,49),(0x57227,45,55),(0x9ea38,46,47),(0x10455b,46,52),(65655,46,55),(0x22f87b,47,48),(0xc4f2c,47,52),(0x2cdea,47,55),(0x2c5835,48,49),(0x137c8a,48,50),(0x94d50,48,51),(0x26bdd,48,52),(0x14aad0,48,54),(0x68316,49,49),(0x37ecd,49,51),(0xaa93d,49,52),(0x2699a,50,52),(0xba790,50,54),(0x42b48,50,55),(26404,51,55),(0x371d6,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(768,![13,1,11,-8,-19,30,13,5,16,18,-8,-38,-40]),(32589,![3,0,4,1,-2,-1,0,-4,-1,2,-4,3,1]),(192,![27,-3,36,13,-18,-7,2,-38,-6,23,-40,27,6]),(1797,![40,-40,-7,3,17,-4,-1,1,-13,-11,5,-9,-4]),(528,![0,13,-36,4,29,-13,-24,12,-15,-40,12,15,27]),(171,![2,-16,-8,2,8,15,10,-1,-9,-10,40,-33,-13]),(999,![28,-40,-15,-13,8,-8,25,20,-2,-2,-23,-2,10]),(1394,![29,12,8,-30,-12,-26,-40,18,1,38,19,-38,36])]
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
theorem conclusion : AffineWireTree.Solves t1380 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1380

namespace W113Vega13.C00.N1383
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1383
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1383.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x110ed9e284f9aa01cc,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020134020904]⟩,⟨2,0x99951bbffd42e0700,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12c0201350207020106]⟩,⟨2,0xb91baa84489dcfc8,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013402]⟩,⟨2,0x1b0771e06e79863c4,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0x597c3fd9f8521e340,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x407559741e8b77858,0x100101211000,[.raw 2 0x37ddd7f 23 0x1310205340532052c0a22021d021602150214020e0f13]⟩,⟨2,0x46c753061d8fff604,0x111001020001,[.raw 2 0x357dffd 23 0x135021430052e052c0a2b0a24021e021a021404101413]⟩,⟨2,0x8931d24a331d35548,0x1001011020011,[.raw 2 0x1f75ff5 21 0x130020535052e0a2b0220021d02160210020f1411]⟩,⟨2,0xf0c883acc68c424e0,0x1001000211001,[.raw 2 0x1f7fd7d 28 0x1360201c83419327d2e7d2b04290b270196240a1d141b321901fa15]⟩,⟨2,0x1a190a8f86cc32cec,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1383.length) := [(0x5c9eaab259631c1a0,1,18),(0x1dee106b3507bdc888,1,31),(0x6ff4e3f416bbd94e0,1,33),(0x9e08dbd46222dee0,1,39),(0xf6405d5eb1652224,1,40),(0x1386bd4b7bd98ba2e8,3,16),(0x4cb93217f57bbfe58,13,13),(0xf99d1fb646cc9b890,13,16),(0x67827cec4553fdc50,13,36),(0x2bc930d80472c15c,13,39),(0x1ef5438edfa4985624,13,44),(0xee4f23d7696d81d98,13,47),(0x1887775086d47ac264,13,49),(0xa2b0bb332aa33264,14,39),(0x5a8b2ac35bfd13498,14,52),(0x44946412e63a7b34a8,14,54),(0x2146e4389e534794,16,39),(0xc65d0f4a17adf8c04,16,47),(0x2140260bf64d823ecc,16,48),(0xef1264320bcea31e8,16,53),(0x238f6bed505238c30,20,20),(0x887df92728c3d6d90,20,24),(0x5255785829142e8c8,20,25),(0x11b402a208646170c,20,50),(0x248351a869fd1d340,24,24),(0x499c419e1f622a750,24,25),(0x3de4235b2dac21050,24,29),(0x152ec74c3b75d7f0ac,24,49),(0xe4fab2b6dfc202a8,25,25),(0xdba2ece7d60b6c68,25,27),(0x10cff741465a39d500,25,29),(0x16d01b5eafede8a14,25,39),(0x1cf5f70ee7c422e09c,25,48),(0x24a80e32310406ae4,25,51),(0x49dfcf6d11c5722cb0,26,36),(0x31c95418e591100c,26,39),(0x36df0a12fa93ed2c84,26,54),(0xdb89aba8d798f6908,27,27),(0x29ea8ba17c7abda78,27,29),(0x1991302db1b6c622ec,27,43),(0x21c4afc7621c7c9f8,29,29),(0x194fe533a7cce32c0,29,39),(0xf4b1facdffdd5edce,29,46),(0x8193bc8407fc33a7c,29,47),(0xc98bebbbfadc39c18,29,49),(0x4303e87dadf16d794,29,51),(0x112611650e41f5592c,29,54),(0x547e11be6266ff760,31,48),(0x8bff8f48d8477ae4,32,39),(0x152e86b74b1e3e0a7c,32,54),(0x1f5a4dcd787303b864,33,44),(0xfd29acbecfa1112ac,33,53),(0xae3e7c8e52be01d48,35,36),(0x5431921c11ec7e6ad0,35,44),(0x12245e56a560d42b64,35,51),(0xa3e6ce2b2f1dd98de0,36,43),(0xcd3adf126e1219a45e,36,46),(0x5e28055a8a3a038ae0,36,47),(0x99f94e71fe3ebc1958,36,53),(0x298ddb9afca6f4db4,38,54),(0x41e920c40fdd2b58,39,39),(0x636dc54da518adfc4,39,43),(0x44198b0b4def8b610,39,44),(0x5ea4a22316aa9943d,39,46),(0x9557938d6f49706f4,39,52),(0xabb582d6d22cf5b9,40,46),(0x135b0d2b30adf2ae2,41,46),(0x1a079aad37428e1d8,41,54),(0x433cd62f452eb84e,42,54),(0xaf02dfb86d3327c1a4,43,44),(0x5a6cf313f4f5d53aa,43,51),(0x1cfc259fac06b436d4,43,54),(0x55c1c70df437c05072,44,52),(0x11d65f9d77643e6cf3,46,46),(0x119b04f03a84193ffb,46,49),(0x12dfaea668a1570bd8,46,51),(0x409784dff72fa48f4a,46,54),(0x29e018509b1fc6a82c,47,49),(0x50ee3951507ae234e,48,48),(0x2d624277995ddbe710,48,49),(0x243c4d0cc79cb20728,49,49),(0x38d8c43a1d5d9d0686,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1383 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1383

namespace W113Vega13.C00.N1386
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1386
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1386.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2477d,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c020537053623351e34052f052b01270e1b0c1a0216040e5017]⟩,⟨2,4355,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c020537052f052e052d052b021d0219060d0f11]⟩,⟨2,65102,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040135020104]⟩,⟨2,19598,0x1000110121110,[.raw 2 0x1fd7757 29 0x53705311e300a2e052c0a2b14240221041a021802140a102319013502]⟩,⟨2,57832,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x133020537052f052e052d052b021d021906100f11]⟩,⟨2,57297,0x110101021110,[.raw 2 0x35ddf57 14 0x1360135012f022c02010a013202]⟩,⟨2,0x19ed5,0x110102010001,[.raw 2 0x35dfdfd 31 0x1350224042d3873375030692f01af2c052746230420041a12160e0e01c317]⟩,⟨2,41350,0x110110201110,[.raw 2 0x35d7f57 21 0x537052f052e052d052b021d021906100f11013302]⟩,⟨2,0x2775c,0x111001020001,[.raw 2 0x357dffd 29 0x13502053705311e300a2e052c0a2b14240221041a021802140a102319]⟩,⟨2,33383,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x132020136012f012c06]⟩,⟨2,0x218ff,0x100101211000,[.raw 2 0x37ddd7f 21 0x1310205360532052c0a22021d04160215020e0f11]⟩,⟨2,61576,0x1001020111001,[.raw 2 0x1f7f57d 10 0x132012f012c06013602]⟩,⟨2,96685,0x1100102011001,[.raw 2 0x17dfd7d 8 0x138020137020a04]⟩,⟨2,8155,0x110121001110,[.raw 2 0x35ddf57 10 0x136012f012c06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1386.length) := [(1590,0,0),(3515,0,1),(3144,0,2),(3417,0,3),(3205,0,4),(3852,0,5),(3405,0,6),(3360,0,7),(3402,0,8),(3146,0,9),(3327,0,10),(3675,0,11),(3445,0,12),(1494,1,1),(4417,1,2),(3484,1,3),(3584,1,4),(1945,1,5),(3618,1,6),(3365,1,7),(3749,1,8),(4049,1,9),(3572,1,10),(2696,1,11),(3066,1,12),(46609,1,39),(0x118a50,1,49),(1017,2,2),(3135,2,3),(4903,2,4),(3568,2,5),(3673,2,6),(2482,2,7),(3586,2,8),(4372,2,9),(2811,2,10),(3011,2,11),(3397,2,12),(1552,3,3),(3774,3,4),(3525,3,5),(3522,3,6),(2857,3,7),(3347,3,8),(3635,3,9),(3502,3,10),(3220,3,11),(3332,3,12),(64954,3,16),(68184,3,39),(1493,4,4),(2007,4,5),(3200,4,6),(3319,4,7),(4323,4,8),(3635,4,9),(4008,4,10),(2920,4,11),(2912,4,12),(2277,5,5),(3083,5,6),(4848,5,7),(2284,5,8),(1846,5,9),(3277,5,10),(4381,5,11),(3943,5,12),(1622,6,6),(3471,6,7),(3585,6,8),(3469,6,9),(3612,6,10),(3336,6,11),(3376,6,12),(1423,7,7),(2786,7,8),(2984,7,9),(3533,7,10),(3759,7,11),(3647,7,12),(1935,8,8),(4454,8,9),(3431,8,10),(2585,8,11),(3051,8,12),(2081,9,9),(3759,9,10),(2749,9,11),(2807,9,12),(1374,10,10),(3354,10,11),(3448,10,12),(1937,11,11),(3802,11,12),(0x2a3594,11,44),(1744,12,12),(7094,13,49),(0x2ca6f,14,47),(0x1cd85,14,49),(0x1c73c,14,55),(0x1f9f7,16,47),(11999,16,49),(0x4501f,20,43),(0x32a74,24,34),(0x3daed,24,44),(0x61c3c,24,55),(0x31458,24,56),(0x239e7,26,44),(2201,29,39),(0x1aad8,29,43),(0x35b53,29,46),(55558,29,47),(54576,29,49),(0x351d9,29,53),(0xa83ed,29,55),(14316,31,39),(0x26de8a,34,43),(0x8cb84,34,46),(0x45a94c,34,48),(0x29f93,34,49),(0x3511d9,34,53),(0x142642,34,54),(0x1102ea,35,44),(0x3c0d07,36,43),(42037,36,47),(0x27fa0,36,53),(33273,39,43),(11444,39,45),(21921,39,46),(43616,39,49),(0x2ea4e8,43,44),(0x83156,43,45),(0x235889,43,47),(0x63e23,43,49),(0x444b9,43,55),(0x95e5d,43,56),(77643,44,45),(0x2baeb,44,47),(0x181356,44,48),(0x24f3c4,44,50),(0x12d1fa,44,55),(0x20f7d8,44,56),(80274,45,48),(0x68d8f,45,53),(0x7cff0,45,55),(0x8af5b,46,56),(0x9f5a6,47,48),(0x1c2e36,47,50),(0x81831,47,54),(0x11315f,47,56),(0xc1c5c,48,55),(0x298cf6,48,56),(0xd68c9,49,53),(0x11fc9b,50,55),(0xf3e65,53,55),(0x2d8df9,53,56),(0x14e949,54,55),(0x1a5936,54,56),(0xc1f23,55,55),(0x295fc,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(134,![17,-22,-40,-16,35,20,7,-9,-32,16,-18,-11,14]),(0x1980f,![0,4,3,1,-1,0,-1,-1,-1,-3,-1,3,1]),(672,![1,-10,35,-17,-15,-10,4,-36,6,3,40,-16,-13]),(37,![13,-40,27,9,-22,-14,-2,35,-12,-16,-4,4,3]),(493,![10,-31,-15,-1,-23,40,-4,29,-32,-33,-10,25,17]),(57241,![2,2,-1,2,3,-1,-2,1,-2,3,-4,1,1]),(18284,![2,-4,-1,-2,1,0,-1,3,1,2,-1,-3,-2]),(1183,![17,8,29,14,-23,-12,-40,17,-4,0,30,-11,15])]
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
theorem conclusion : AffineWireTree.Solves t1386 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1386

namespace W113Vega13.C00.N1387
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1387
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1387.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x71a3722754183ae9b8,0x120101010001,[.raw 2 0x37dddfd 14 0x1350224040138012f012c020c08]⟩,⟨2,0x1ea6b6cf755bea3dee,0x1000100211100,[.raw 2 0x1fdfd5f 41 0x12c0204bf3804bf3401af3204a6310ac62f192b2e2a182908fe2305ee22461d01a01c01a01913c41b]⟩,⟨2,0x167817260778a65538,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020f380a350f31052d061f041d041a021902180c0d2315]⟩,⟨2,0x3c519717d1545ed8ae,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12c02053805370f350a340a2f052b0220021e0a1b061a0a0e3c17]⟩,⟨2,0x1c11daaf5a8887a1f4,0x20110101110,[.raw 2 0x3fd7757 14 0x138012f012c0224080135020c04]⟩,⟨2,0x243eebefc483987188,0x10110201110,[.raw 2 0x3dd7f57 14 0x138012f012c0224080133020b04]⟩,⟨2,0x12e71de5c7f6759646,0x100101211000,[.raw 2 0x37ddd7f 23 0x1310219380a341932232c022a0621041d18160a0d5513]⟩,⟨2,0x1e0270c9f8154abee,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12c020904013402]⟩,⟨2,0x218dcd022730fa864,0x1001010121110,[.raw 2 0x1f77757 16 0x1380130012f022c020b0a0135022404]⟩,⟨2,0x11dea32428573aaa50,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040135020104]⟩,⟨2,0x13f66434bcdb65e122,0x120101011001,[.raw 2 0x37ddd7d 14 0x135012f012c0224080138020c04]⟩,⟨2,0x12aafead2a4c72924e,0x1001010120110,[.raw 2 0x1f777d7 18 0x1380130012c020b080135012f012c022408]⟩,⟨2,0x45951f21ed9c5559c,0x110101021110,[.raw 2 0x35ddf57 14 0x1360135012f022c02010a013202]⟩,⟨2,0x1022ec50857aa893bc,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x1330205380531052d021e021d021a04100f0f]⟩,⟨2,0x1a2a9cb59933c1a6b4,0x110110201100,[.raw 2 0x35d7f5f 31 0x7d38193519344b327d3101c82d322c012804271420281002ac170133020104]⟩,⟨2,0x9eb9dbaa2b44ef3fc,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x132020136012f012c06]⟩,⟨2,0x1c042116f164e2825e,0x1001020111001,[.raw 2 0x1f7f57d 10 0x132012f012c06013602]⟩,⟨2,0x28725d1f2a71c1d76,0x121001010001,[.raw 2 0x377ddfd 14 0x135020138012f012c0224020c0a]⟩,⟨2,0x340722e2a20bb27d14,0x110112000110,[.raw 2 0x35d7fd7 10 0x136020133012f012c06]⟩,⟨2,0xe04764d6e68ca7b6e,0x110112001110,[.raw 2 0x35d7f57 10 0x136012f012c06013302]⟩,⟨2,0x31a250f54af7ee228,0x111001020011,[.raw 2 0x357dff5 10 0x135020104012c020704]⟩,⟨2,0xcc0f2bd48024ffc40,0x100101121000,[.raw 2 0x37dd77f 25 0x131020a3805350a300a2d142c021d0216020e040d0a010f15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1387.length) := [(0xf27e029c39b683be2,3,42),(0x53bacdf80177fa92c,11,14),(0xcc09afac567939088,12,16),(0x2b66205fbc2df1962c,13,48),(0xb5ecd93755f8071e56,13,49),(0x2d88a39b1d52cae4a,13,50),(0x50fe1602eee5697094,14,14),(0x6c0e337eaec5e48e94,14,16),(0x152da915d39ed335a4,14,18),(0x6e86c29860d187594,14,19),(0x5114cbd405b845c7d4,14,45),(0x7ba55c7c92d24413b2,14,47),(0x9669bb0065e1fecbf0,15,44),(0x61b96723336e175f4,16,16),(0x12e69287f44dfeaaee8,16,44),(0x11b89270441c99ac7b2,16,47),(0x716319178f55cd2f0,17,49),(0x1b6d2e3eeba546ef48,18,43),(0x16a7b66d93ab4d14082,18,44),(0x17a025bc94cbbdf1cf4,18,53),(0x61f4799dd7056601b2,19,43),(0x74555b4a80dad1b490,20,53),(0x4541f80987be10f88c,20,56),(0x637cc45c807bd2954,22,39),(0xe318b15ab94afc506,22,50),(0x1d0dba2e56e8a30fa0,23,53),(0x593b0df00b3bf5b6f2,24,49),(0xcda06c81c44ac5ef3e,27,44),(0x18143029393048ca68,29,29),(0xed7e24048010d19c8,29,39),(0x2eafa413972ed4abf6,29,44),(0x1c4c95bcbc0f7a3218,29,49),(0xffb298a9926f626f46,29,53),(0xf94e869c310533166,29,54),(0x2d1a3d1ae51565778e,29,55),(0x6f81337fd8754ccb5a,31,43),(0x11d61f6bc58fd7dc718,32,36),(0x36995d30d1cbd97380,32,45),(0x26856054e65d58103e,33,45),(0x111ced3e83f4e124154,35,50),(0xe7d29fdfaec43b864,36,38),(0x394c8a66611b871b3b2,36,53),(0x277454cc4df686102f2,36,56),(0x9232948c8d488dc3d,38,45),(0x49ca8b84403d26a9e,38,49),(0x113eae1f31d73adfd,39,39),(0x4868954661a7dd555,39,43),(0x13e194dd6027627748,39,44),(0x191d7fc983e78bfcd1,39,45),(0xc67f5c21016f92154,39,49),(0x15fb2c0cb0ce3b4ee9,39,51),(0xbd1fca503e861480f,39,55),(0x1636577d6496f94a4a,39,56),(0xbba4ff4e23df6d0cf,40,44),(0x16f873ffb1ff8f7725,40,47),(0x8095b0c39f608c396,41,44),(0xbeca0b1f1dc0168fe,42,55),(0x6992d3c490ecff47dd,43,43),(0xab9b313439ffe9d2d5,45,53),(0x1d9f61ae10319f2553c,45,56),(0x32a3b050056abc94ef,48,49),(0xe757f88dff389663df,48,51),(0x764a714b69ca369708,48,52),(0x67976f451c868bbcc,48,53),(0x4f781b7d629d6d428b,49,49),(0x21e2828d1a3069bf96,50,50),(0x704400bd930b6d1922,50,53),(0x77bb4cccacc9e0f174,50,56),(0x611d4509865d46c5ca,51,55),(0x3894b326a8ea5247bd,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1387 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1387

namespace W113Vega13.C00.N1389
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1389
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1389.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3b966f1e5e216ec6bce8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020134020904]⟩,⟨2,0x109b51628154c00d7c8,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020a36053505320a2f052e052b021d021a0219040d1415]⟩,⟨2,0x78c3c459e16a42c3418,0x110101021110,[.raw 2 0x35ddf57 14 0x1360135012f022c02010a013202]⟩,⟨2,0x11a231df5a82cd28e9ec,0x111001020001,[.raw 2 0x357dffd 23 0x135021430052e052c0a2b0a24021e021a021404101413]⟩,⟨2,0xeed74d2329614291344,0x111001020011,[.raw 2 0x357dff5 10 0x135020104012c020704]⟩,⟨2,0x7c70ca9a06593782148,0x110101021100,[.raw 2 0x35ddf5f 14 0x1360135012f022c080132020104]⟩,⟨2,0x1dc3a4af5f3e16c13a48,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x13d2941351a390a4f048,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x132020136012f012c06]⟩,⟨2,0x4899869efe2c142ada,0x100101211000,[.raw 2 0x37ddd7f 21 0x1310205360532052c0a22021d04160215020e0f11]⟩,⟨2,0x34bc263b47907b562642,0x100201011001,[.raw 2 0x37fdd7d 21 0x138020a3605330532052c0a22021d0614020e0f11]⟩,⟨2,0xab8e9a36fff71528bdc,0x100101011002,[.raw 2 0x37ddd7f 21 0x1380205360532052c0a22021d04160215020e0f11]⟩,⟨2,0x601b6e49485ca94d428,0x1001002110001,[.raw 2 0x1f7f5fd 10 0x133020136012f012c06]⟩,⟨2,0x25b2ff2ee73173b5bc,0x110112001110,[.raw 2 0x35d7f57 10 0x136012f012c06013302]⟩,⟨2,0x16d84fb8fed2ae8fd28,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013302]⟩,⟨2,0x960fadb0a6fc140e950,0x110110201110,[.raw 2 0x35d7f57 23 0xa360a2f052e0a2b1422021f0219021404101913013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1389.length) := [(0x5377358b7af4a6485520,1,13),(0x11b5f7802af92cf9c830,1,14),(0x77c1ee6b180a3637a28,3,16),(0x9d8fab62c03011533670,13,35),(0x20b44ec281b77bb93e4,13,39),(0x31aa1271f082cf96c6b4,13,44),(0x7caf50c9e136e83d6c78,13,55),(0x215658f693549ce3b4b2,13,56),(0x20fbeba178c7ca6b7a60,14,16),(0x57fb9e15f1fb0217d80,14,26),(0x152e2907d673ef107ae,14,39),(0x4a6e83feeccf8aa7ddc,14,43),(0x2d312d8af5c93828b762,14,56),(0x2d1bae39fea1eca279f8,15,56),(0x77e9c3d1eea60ccd58,16,16),(0x16ea5d3eb9344d1d8b70,16,35),(0x3c3266c806ab479dbd7c,16,44),(0x49a6a627f7c125ac9274,17,44),(0x9cc3275291c903957ee,17,56),(0x36a3b14668190273ed44,18,43),(0x2d47882d01ba5ea7a208,19,43),(0x561fff797ad887629340,19,48),(0x118632c60872ec3758c8,20,24),(0xd614ce9ee0204cb388,20,29),(0xc9be55b8818be39629e,20,39),(0x62bc552ea0364c53e54c,20,43),(0x1c423298ffa76b77f4ac,20,53),(0x40aff8e655d6f36d03a4,21,53),(0x13d424518a97a4528b6c,22,43),(0x3ba9914c3d312a4afab4,22,48),(0x20cc61a695d6cd435e98,22,54),(0x9ac328dd1f2734dbe78,24,25),(0x51dd9247efef46933b20,24,50),(0x1472668a9b6a13d82f26,24,56),(0x124a0bf242f0dc750548,25,25),(0x1356d9a2da113fadd7a,25,39),(0x2b1e759b289841cfc2d4,25,50),(0xf0ef1e2ee7da7184830,25,53),(0x99584361bf9e1105c5c,25,54),(0x529cc54b7f266825aea,26,39),(0x348bc83e837ddc7ebfcc,26,43),(0x36a82a9eac76b4f6480,27,27),(0x178f1e8ac4d2280f488,27,29),(0x8d2ed731d3b88de20066,27,56),(0x2e0d0421c8b235379f4,28,44),(0xc345adfa7c687a2dd78,29,29),(0xe4c7f9516470c497158,29,31),(0x544ecf2fec4c6c248a0,29,39),(0x10f6250b506de89d1ec0,29,46),(0x9ef24f7074ce85ca9a8,29,47),(0x3830d10d4a165d73122,29,56),(0x4cd1257f1f0a3c2fd00,30,54),(0x60f4eb219ed172110a04,31,43),(0x334596624148e54a674,31,50),(0x4af37be8edf4f4ae78a4,32,44),(0x913804ad0d65da171740,33,34),(0x18fd18b7a754688178fc,35,39),(0x10197205659c1cd1e7fb4,35,55),(0x68f695d0f492fe0ccd2,38,56),(0x7f8e40e921d45d78,39,39),(0x6d6f722ee2c4d0a821,39,42),(0xc0d25946ce1141ebbf,39,43),(0xa532708053374906044,39,50),(0xa500ca6ae431b2ef1c0,39,53),(0x1a2038dc4096747cdb9e,39,54),(0x10d47d00515bcde83c58,41,46),(0xc3a84667c89751e2f2e,41,48),(0xa414faf66e7a00381ba,41,49),(0x1641f1543b65ad74a7c,42,48),(0x760f8848152707ba90c,42,51),(0x1185bcdb211a80aef642,42,52),(0x978e2cb5a46f56c3a60,42,53),(0xbfdbbff720d8b7659de4,43,44),(0x8955c8038bb4eba509de,44,53),(0x19aa210dbf142547ef60,46,46),(0x8c8e5246b8c887dc5f20,47,55),(0x4a84019246297c055c0,48,50)]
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
theorem conclusion : AffineWireTree.Solves t1389 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1389

namespace W113Vega13.C00.N1390
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1390
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1390.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1bc660cf157728a10d724,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020a36053505320a2f052e052b021d021a0219040d1415]⟩,⟨2,0x1e743de3ee476a285d6ad4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020134020904]⟩,⟨2,0x18be6febec6d2b5cb769e8,0x120101010001,[.raw 2 0x37dddfd 12 0x1350224040138012f012c06]⟩,⟨2,0xb47469c0dd31d7db28184,0x110101021110,[.raw 2 0x35ddf57 14 0x1360135012f022c02010a013202]⟩,⟨2,0x5fbbf0bcde23431bc7fa0,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x132020136012f012c06]⟩,⟨2,0xb6d31c5843d77a3fbf346,0x100101211000,[.raw 2 0x37ddd7f 28 0x131023738143723342332142e0f2c032a0e1d101a1c16081501a517]⟩,⟨2,0x990842d363ef97dc0b2f0,0x1001010121110,[.raw 2 0x1f77757 16 0x1380130012f012c012b0a0135022404]⟩,⟨2,0x2fa8b3774cf3cd99c7a56,0x100101211001,[.raw 2 0x37ddd7d 8 0x131020004013802]⟩,⟨2,0x5c57d6103ea30d9486d58,0x1001020111001,[.raw 2 0x1f7f57d 10 0x132012f012c06013602]⟩,⟨2,0xa868f9bd9bcd6130a0d20,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x133020a360a2f052e0a2b1422021f0219021404101913]⟩,⟨2,0x56f0ea30b67bbe4fe5518,0x121001010001,[.raw 2 0x377ddfd 12 0x135020138012f012c022408]⟩,⟨2,0x8fbe8c33135fac58442c,0x121001011001,[.raw 2 0x377dd7d 12 0x135012f012c060138022404]⟩,⟨2,0x8cbaa4f2b10e3dad81b94,0x110112000110,[.raw 2 0x35d7fd7 10 0x136020133012f012c06]⟩,⟨2,0x44cf6cfef093c1142b118,0x110112001110,[.raw 2 0x35d7f57 10 0x136012f012c06013302]⟩,⟨2,0x8149f6709a65872419f54,0x110110201100,[.raw 2 0x35d7f5f 12 0x1380131012d060133020104]⟩,⟨2,0xa529b109cab917ab2e10,0x110110201110,[.raw 2 0x35d7f57 23 0xa360a2f052e0a2b1422021f0219021404101913013302]⟩,⟨2,0xfb4252c0b80ba28ffc98,0x1011010200111,[.raw 2 0x1d77fd5 28 0x3738143723342332142e0f2c032a0e1d101a1c16081501a517013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1390.length) := [(0xa2486f1b62b6f834fa8af0,1,14),(0x1a232645fce0dd4d805708,1,19),(0x5fbbf1aa9e474827450ff8,1,43),(0x64ff58f2c73732f1cb98,3,40),(0x75d9b1772f03f3deb47300,3,55),(0x20a148d110742d87166d94,13,55),(0x3f031731f767e753b7fc8,14,14),(0xa11d7a58fdfa04bf4b4f8,14,31),(0xd1b2715f97c18b80713d0,14,43),(0x227bc7e3980fc0d7019ef4,15,44),(0xe0c5eb8ddf6f78bb98a3c,16,43),(0x7c27c284590c296bb33ce4,16,44),(0x5402b76e75ef123cc66594,16,47),(0x295c2536fac04e1203341c,18,44),(0x1fc8a930fcb908bcc0d70c,18,48),(0x830d2202d6bf617d9209d0,18,53),(0x190e18ec2dd7bfdf3c22f8,19,43),(0x246caea7aff7a7240a84a8,19,44),(0x1557becd7b810585d287d4,19,48),(0xfea92602667ffe0bffeb8,20,24),(0xe0457012d6659879fe3d4,20,49),(0xa7bd329ff87e609ab7f30,20,50),(0x48a140594c5e817031f68,20,53),(0x1aee1834de88a0be1510a,22,39),(0x66659f4f712056ff720cc,23,48),(0x87c59c8c33e7128f78e0,24,24),(0xeabed1e9e0e273fae1784,24,45),(0x1d427a84213925c7038dec,24,49),(0x2ef926d4779038afa48f4,25,48),(0x20f86bf078e43dd0465240,25,49),(0x66a1f8eb5afdb27a60e10,29,29),(0x3609359f61f8bf5a9d16a,29,39),(0xcae936f622acc2160b78c,29,44),(0x2a0131559805b5408f63b8,29,46),(0x1ea0cbbaa54b5e8988944c,29,49),(0x182975e033cd2ce3fee39c,29,53),(0x47d6b15b7bb4250844e20,29,54),(0x502f7b022946db9d1cc10,31,31),(0x28e428c2fc30f90cd5bd8c,31,43),(0x3bb85881de1e3f518e48,31,48),(0x13a39eb5aad56bf5cf75a0,32,36),(0x6421460ab948df1450fc,33,43),(0x190b472afa1a1d63deb2c0,33,44),(0x669c095ca3c2dee800bcc,34,39),(0x6f037a887026c2d70a2034,35,55),(0x9af362ce8641a8e262e4,36,38),(0x4464809627930dc90aa1bc,36,46),(0x12c81d270019b78f0c418e4,36,53),(0x58eb969d4c3ac874ab36,38,45),(0x3752e6b376980371786c0,38,49),(0x815dd1073e618c6b303a,38,55),(0x5a6a62ca712c75616d4d,39,39),(0x346b6ea7b2982c53f464,39,42),(0x295b98c7d796d4205bf34,39,43),(0x3f55e926c8ed5c495a45f,39,45),(0x1f1f318d709bcfa708a36,39,46),(0x2b6da4999647acb36721d,39,49),(0x7c5a5abe5f091dd7d758a,39,52),(0x16cc36cb3258b832b4604,39,53),(0x10f97ac54d16caa154249,39,55),(0x1f2b86a84d594234df5f2,40,44),(0x20d78ff72feb09ec38b54,42,47),(0x6d2de28934d6c8ca82a,42,48),(0x50e4ecacd97028f9d8fac8,43,43),(0x5c73e6c604320db6e76cd4,43,55),(0x25b81be2772997e75d22e8,45,46),(0x1afa0eadbfc76b15832fc4,45,47),(0x3b52f53ec29ee193611adc,45,53),(0x180557f37f42025b22649c,47,50),(0x27006251919729c4b2c752,47,55),(0x6309bd8482a1d41f8235ae,48,49),(0x53d825ec378fb8bd1996e8,49,49),(0x138a57f6ed513e63f067bc,50,50),(0x3ae431a35aabdc42a4d53a,52,55),(0x8d5c5926fd69728a1e1e0,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1390 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1390

namespace W113Vega13.C00.N1393
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1393
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1393.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x805ab29f4b9e00866c2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020134020904]⟩,⟨2,0xc18b0535210a48eda1c,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x74482210eca6825a034,0x111201010001,[.raw 2 0x357ddfd 8 0x136020a04013502]⟩,⟨2,0x38abca796c6cbf4c8a4,0x1000100112100,[.raw 2 0x1fdf5df 6 0x12c02012f02]⟩,⟨2,0x2b966e8e6272bfa1de6,0x101201010001,[.raw 2 0x377ddfd 8 0x136020135020a04]⟩,⟨2,0xe287e42ac14eda1bd4,0x1001010210001,[.raw 2 0x1f77dfd 33 0x1320201e1377d3501c8347d2e01c82c012a132703f423142101821d281602f717]⟩,⟨2,0x2c62e0840c511ff1ec4,0x100101211000,[.raw 2 0x37ddd7f 23 0x1310205340532052c0a22021d021602150214020e0f13]⟩,⟨2,0x7e4a2f15687eedfea6,0x10100121100,[.raw 2 0x3ddf75f 8 0x12e020130020b04]⟩,⟨2,0x3ad15769dc0a33b86,0x1000210101110,[.raw 2 0x1ff7757 8 0x135020136020a04]⟩,⟨2,0x9fcb32d05358cd9f1cc,0x100101011002,[.raw 2 0x37ddd7f 23 0x1370205340532052c0a22021d021602150214020e0f13]⟩,⟨2,0x74300c929196232540,0x1010210101110,[.raw 2 0x1df7757 8 0x135020a04013602]⟩,⟨2,0x9275b495f9cf14513e,0x110100121100,[.raw 2 0x35df75f 8 0x12b020a04013002]⟩,⟨2,0x3abb4fce735f0147e98,0x1011010200111,[.raw 2 0x1d77fd5 23 0x5340532052c0a22021d021602150214020e0f13013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1393.length) := [(0x2dd0c6c3a065ba1ec9d8,12,13),(0x8b0759e5228d4aab5ec,13,16),(0x68e94e0fc1c293c356a,13,47),(0xf8bd21cc7c1f23e4332,13,53),(0x308b8906e8b46ae79c32,13,55),(0x1abfda4cbb062cf4718c,14,34),(0x21d84665a037347affc4,14,35),(0xa44aa46bace661994,14,51),(0x17803ed2cbea526da8ba,16,48),(0x10ac6716a65327d3b6ec,19,48),(0x41adc549a2c1cd52fa,20,43),(0x94afdf6b1d1a5b804b8,20,46),(0x5d483d42dc9ecc0ebc4,20,49),(0x592c5098bbd65819970,21,50),(0x19f62d8cb40472d0b20,22,29),(0x670926cfe4be45caf36,22,43),(0x70c52750625d4b0e868,22,47),(0x5f9cfeee2bd03f589c4,22,54),(0x979c4a84c5d75acde6,23,46),(0x1440928fe30775cf82e,24,43),(0x103f48cb2298fb67afe2,24,47),(0x12ae2591401603ceaa9c,24,49),(0x2eadc7bbed770457e9a,24,53),(0x59e26912700cd94c73a,24,54),(0x56a89e1f4ec0c16db04,25,29),(0xce4e134698d4aa1cf32,25,46),(0xdf9e3e608560502ffbe,25,48),(0x652cf8cd8ba3d7af17c,26,43),(0x27a70cd0ae5111e6afc,27,54),(0x7657ab0ad88e0c315a,27,55),(0x72cc6979696fc10420,29,31),(0x2f665576557370f524,29,39),(0x1acb0997f8ad47548ed0,29,47),(0x51cf3afd397f23ec9c,29,49),(0x12f74ac5e9ddb0a618e,29,52),(0x2e55642d71d1a0b24d2,29,55),(0x2a8a2ae6c57189c08e2,30,46),(0x379529988992adf992c,30,53),(0xbc380f3e57645fa9ec2,30,55),(0xb4c78285d3281e82f0c,31,43),(0xe10d8783c71e12879aa,31,55),(0x6e22fba253144f1bf68,33,43),(0xf73b5bafc8672dacdaa,33,55),(0xc595eccd45f5497f18,34,38),(0xf4e8bc43c11d3d5d8c8,34,52),(0x17aa4b4cee0e6653156,35,40),(0xe4fc9916d0c3105e4c,35,42),(0x21905ce078f41d5bc0e,36,39),(0xce0dca1c8746984b5e,36,49),(0x3b3a02ec0d397fd6d6,38,51),(0xbb6697117b81790f49,38,53),(0x20b84149db8b9f48c19,38,55),(0x297ae590000ba4f1c4,39,39),(0x25d5bedc5e043c86905,39,43),(0x1db8e31a8d52b8c6c09,39,44),(0x354676f974b5c6e1b07,39,48),(0x3e8a1415a999d6fb926,39,52),(0x2a9a18c31e5335395f0,39,54),(0xb533d01b227a73a4e5,40,47),(0x39e6ca8f15ab314ddc7,41,46),(0x119692926054da5479b,41,48),(0x1a5d8cfa132fc68b779,41,49),(0x1f2fc3f11e7426b23a3,42,46),(0x3703f9eca7270b2238b,42,52),(0x7d353a9f78bc9555f83c,43,44),(0x375548d14a83e3d71b37,43,55),(0x15db3bc72dc425bbfbc4,44,47),(0x1f4a788bb2e9bceaab2,44,52),(0x1902d3b837fffd36ead4,46,49),(0xc973189ceb5599c75de,46,53),(0x14381e38a17d04115b87,47,50),(0x16565509f0afcd1236e7,47,55),(0xd2f3a01dd4c29982fb3,48,49),(0x336bba4114578c02ea44,48,50),(0x28dd06125ff2222538ba,49,53),(0x17cfe34fe8f2c18aa676,51,51),(0x189765a7c015a8ba1d01,51,54),(0x4f6db6f08d71c0d90d36,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1393 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1393

namespace W113Vega13.C00.N1394
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1394
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1394.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x21188d4e84468296,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c0205370a340532053105300a2f052e052b041d0218040d1417]⟩,⟨2,0x19a9e962c37e6d3c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020134020904]⟩,⟨2,0x1400e132d67d1d1e,0x1000200111100,[.raw 2 0x1fff55f 12 0x12c0201370136012f022408]⟩,⟨2,0x1525b284c2d98260,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x3a984acb3e4c1d0,0x1002100110100,[.raw 2 0x1fdf5df 10 0x1370136012c06012f02]⟩,⟨2,0x23888d00a75ebcae,0x102101010001,[.raw 2 0x37dddfd 10 0x136020137012f012c06]⟩,⟨2,0x1159c2865d7d6f08,0x101201010001,[.raw 2 0x377ddfd 8 0x136020135020a04]⟩,⟨2,0x8aa6bf753ea096a,0x102101011001,[.raw 2 0x37ddd7d 10 0x136012f012c06013702]⟩,⟨2,0x1ee87ef44c7d8c20,0x100101211000,[.raw 2 0x37ddd7f 21 0x13102193705341932052c012a0821021d0c163711]⟩,⟨2,0x791db3fd3e38338,0x1010210101110,[.raw 2 0x1df7757 8 0x135020a04013602]⟩,⟨2,0x27682a1ff396f48,0x1012010100110,[.raw 2 0x1df77d7 10 0x137020136012f012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1394.length) := [(0x9e7f71afb41d1408,3,13),(0x28c0e0fa76782950,3,26),(0x161ae672487ec14bc,3,43),(0x372dff4406a7b5c60,12,48),(0x3321aa8e88703940,13,36),(0x1369d6b09de97220,13,45),(0xa1e8374839bd9a50,13,49),(0x252e3c492ba4c8e8,13,51),(0x7dae05b8a71b74d4,14,44),(0x924e9fa55f5eaf8,14,49),(0x4ecdf947b99953b0,15,47),(0x2efe4d03141fb6e8,16,49),(0x4d746cbd5f4c0cc0,18,49),(0x392511bd8991a08,19,47),(0x4e46c6e2c2d35878,20,46),(0x37327fdfca0e9be0,24,49),(0x3a16b486372e4704,26,47),(0x204864474bfba5e0,26,51),(0x15dbee796a0154a0,29,45),(0x6f8a4465d53ae2dc,29,46),(0x6a5c10ac2f5c9420,29,48),(0x376d104a9055bc04,29,49),(0x2a832532c54ab30,29,50),(0x3a6f559dd64b604,29,52),(0x384c7f0c7fa31558,29,54),(0x3b9f5b0daa4f35d8,30,54),(0x1a5857ba4c6d8c08,31,49),(0x38d42c1b6e1647f8,33,47),(0x3547ceaaf4b0a424,33,49),(0x111c972b2c63f8ac8,34,46),(0x204bcd2c0938f7340,34,48),(0x884e818a1c86e878,34,52),(0x400b3e59c29d0f8,34,54),(0x2fa708373a038680,35,36),(0x2697491f31b72310e,35,44),(0x6ecfacf191d9d230,35,51),(0x749c96469a395c0,36,38),(0x462aab2f0a6649640,36,43),(0xd52fef6afe8f9ae0,36,48),(0x278403750cf1d79ac,36,52),(0x7775b922fe75c0c,38,44),(0xa6e232b30eee84,38,51),(0x28fffe4b5789b88,39,45),(0x7546c1c80b6b9e,39,46),(0x3222cf722058870,39,48),(0xaa1a1077a19386c,39,49),(0x9deef7ad44cd59e,39,52),(0xcb2e319eabd348,39,54),(0xa30d69ed38062c0,40,46),(0x7af35d115c78d50,40,48),(0x2d92c337c4b3f68,40,49),(0x2c88279bcdf0fd2,40,52),(0x68afcc95d86c96,41,47),(0x6f2d670eb4459d,42,47),(0xd3748d71464e3b70,43,44),(0x4cc36a2a92e84ae0,43,45),(0x14abb5f0fb76ba80,43,50),(0x4aad392559a37708,43,51),(0x705edfe73bfd87a8,43,53),(0x6f922f2b781d7a84,43,54),(0x1329372740345fcb7,44,44),(0x1a96d16569719944,44,48),(0x26651bf5e857d6b0,44,52),(0x12bd1ddb1463342c,45,49),(0x114a67778416dca8,45,51),(0x1d5321de78812660,45,54),(0x1d9286b3a3e18cd6,46,50),(0x9c9ea6f56746a688,46,51),(0x14a0238f935a7b278,46,53),(0xa94f43fdf4ce5e1c,47,50),(0x265cf327fd23d7dc,47,52),(0xd246cba69283e938,48,53),(0xb88a3177c2436db4,49,54),(0x392f5672e1f71d78,50,50),(0x21b8eb2d543b9704,50,51),(0x3f4e4bb10a3e896c,50,54),(0x8d3f8c1cff9c9260,51,52),(0x9e691a3166af954c,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x106bee32577f8840,![1,0,-2,0,4,-2,-3,-1,-2,-3,3,3,3]),(0x141fe149d737fec0,![3,-3,4,1,-2,-1,-1,-3,-1,1,-1,4,0])]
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
theorem conclusion : AffineWireTree.Solves t1394 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1394

namespace W113Vega13.C00.N1397
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1397
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1397.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x141e0252d145b3432e,0x120101010001,[.raw 2 0x37dddfd 8 0x138020136020904]⟩,⟨2,0x9a0af3e1d8151b126,0x100100121100,[.raw 2 0x37df75f 23 0x12b020a38053605331430052f0a2e0414020e040d1913]⟩,⟨2,0x693c187829211e624,0x101101210001,[.raw 2 0x375ddfd 21 0xa3305320a31052b0a22021d061b02121411013602]⟩,⟨2,0x226bfbacef60e07eca,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020134020904]⟩,⟨2,0x3a3e8d0a1c636627c,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12c020f370536053205300f2f052e0a2b0a23081d041a0219060d1e19]⟩,⟨2,0xc039cc2707be93ae8,0x1021010101110,[.raw 2 0x1f77757 8 0x136020904013802]⟩,⟨2,0x9aabdf188d358634a,0x1001010121110,[.raw 2 0x1f77757 12 0x1360130012b020908013802]⟩,⟨2,0x16c263789a6dfac036,0x110201010001,[.raw 2 0x35fddfd 8 0x138020135020904]⟩,⟨2,0x13c44eb2c80fc9ee48,0x100101211000,[.raw 2 0x37ddd7f 23 0x1310205360532052c0a22021d021b02160215020e0f13]⟩,⟨2,0x8bab79781495eeeb8,0x1010010201110,[.raw 2 0x1df7f57 21 0x136020a3305320a31052b0a22021d061b02121411]⟩,⟨2,0x93977960ecbdaea0,0x110121000110,[.raw 2 0x35ddfd7 12 0x1370201040132012f012c06]⟩,⟨2,0x3e8a238ffb4ca01ee,0x110121001110,[.raw 2 0x35ddf57 12 0x137012f012c020108013202]⟩,⟨2,0x4110afdce9919db08,0x1011010200111,[.raw 2 0x1d77fd5 23 0x5360532052c0a22021d021b02160215020e0f13013102]⟩,⟨2,0x20a872203db0965cc,0x110120101100,[.raw 2 0x35df75f 31 0x6437323632321931322f322e642d4b2b0128042701c8220a1e029319013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1397.length) := [(0x6bbaeec02878800a4,3,13),(0x4c9beac6639e94f9c6,3,45),(0x142230d30a0fe11858,9,39),(0x7c554ae576dbef2276,11,48),(0x1b1cae719af3d4b030,12,14),(0x12e07f8d79ef5168f0,12,43),(0x8c320d89b7f0ba042a,12,47),(0xa9b806c47b8bd5434e,13,44),(0x1581872fbb7bfceb38,13,45),(0x2f7d3a44abb2a0d80c,13,48),(0x242013e9b66ad945e2,13,49),(0x1ff1ae90ad3a784208,14,14),(0x1ef483ee5063e63640,14,45),(0x255059990b5e8d4fd8,14,47),(0x1d83438985f099cf6c,14,49),(0x601cb5ec9066f92f66,14,53),(0x23700e213c3c51ab4,16,48),(0x50b981c0f2a455332a,17,49),(0xad80cdc02232778614,18,43),(0x2e8f4dedf9fb8219c,18,47),(0x305b71d30794754722,18,48),(0x3c3e920931800a8fa8,18,54),(0x4c50a3f5c3d82787e2,19,48),(0x1b76096213ee4ed46,20,46),(0x131ba41a6736d8bf96,22,51),(0x78ff135781cfbca40,24,29),(0x357b7b5eb286091118,24,50),(0x5347bbca023064359a,24,53),(0xecc2a771b7d43ad0e,24,55),(0x7676fcfb225031778,25,29),(0x12111187972152074,25,39),(0x9dcfc6fe016949f5a,27,55),(0x6a391ee2b2e6a629c,29,29),(0x1e3f2634a571c20ee,29,39),(0x1ac9fabc90e19d8d12,29,46),(0x1c28d42ae474aa2ea8,29,49),(0x7693429145f012656,29,50),(0x3caca2985888f821fe,29,55),(0x347bf74e237f67097e,32,44),(0x5ffa08c9a5026f193a,32,45),(0x9fff2e92fc4e98dc2,32,51),(0x21de3efcbefb35a20,33,44),(0x1defc30c40e328eb54,33,49),(0x695d3bb520d54026a,35,39),(0x783c59d38f06bcd1cc,35,53),(0x9468face3e490ffade,36,47),(0x148fd3c80a2286672,38,53),(0x3d28699f5e61dc11,39,39),(0x2a138e8a3dadd96c5,39,46),(0x158c79419c8d00d8b,39,51),(0x39835133cfd654de1,39,53),(0x757c0bc3070a403bb,40,47),(0x3553badd2bdd7ca08,40,51),(0x47010b44750e9a8f3,41,47),(0xe750686c656e9ec38,43,44),(0xec9d6bd203f8d3a58,43,45),(0xd3a35a1904f9c811dd,43,53),(0x68e95949dbf6ba848f,43,56),(0x32ca33626c17d99ecb,44,49),(0x1df330ef2e0fb3efb1,44,52),(0x46f98468f687e643d4,45,47),(0x65c9cdc8a44667876f,45,51),(0x548cdcaae0ebc2134,45,55),(0x50b9484d681b93ad50,46,50),(0x51c6560d862922520b,46,51),(0x1436c890382e696b94a,46,53),(0x1de8d362c9ab0e1986,47,48),(0x4cc3c2452e3a2bd317,47,50),(0x3b2b4febbf0e9614db,47,56),(0xb2bad45b15c0832b51,48,49),(0x98fdf4df6347895b69,48,53),(0xf81627d769af520e32,49,55),(0xb437b7dca11034198a,51,51),(0x4806177e1881853fb8,51,55),(0x27f09910a2c47a399b,51,56),(0x66cf341b6d3acc1735,53,54),(0x924ddf074ba29e4904,53,55),(0x21aff6b5f53839cd2a,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1397 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1397

namespace W113Vega13.C00.N1398
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1398
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1398.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x22fde78294b3a187b2e,0x1000100111200,[.raw 2 0x1fdf57f 29 0x12c020f380a370f340a3305320f2f0a2e0a2b061d041b021a080e2819]⟩,⟨2,0x2eab7e228adf85f19a2,0x1000100121100,[.raw 2 0x1fdf75f 27 0x12c0205380a37053405320f2f0a2e0a2b061d021a0419080d1e17]⟩,⟨2,0x2595c38a674721abe9a,0x1001010101210,[.raw 2 0x1f77777 29 0x138020f370a3414330532052e0a2d0f2c052b0621081d020f040e2319]⟩,⟨2,0xb28cd199756500485e,0x1000200111100,[.raw 2 0x1fff55f 33 0x12c0202de3703db3502de3204d82f7d2d0e2a0129052702fc1d0a1b321708cc17]⟩,⟨2,0x19875a686760e0d2b06,0x110101210001,[.raw 2 0x35dddfd 35 0x143723367334028933018731642e01822d04291e243222401d2810040f02841b013802]⟩,⟨2,0x26f0c67bfdbdb3b2e98,0x1001010201110,[.raw 2 0x1f77f57 35 0x13802143723367334028933018731642e01822d04291e243222401d2810040f02841b]⟩,⟨2,0x441f6d703e5ef0e26fa,0x1010010201110,[.raw 2 0x1df7f57 27 0x13602053832332d324631052d2d2b012a141d1a1b081608127317]⟩,⟨2,0x1de2d8357cca2879f4a,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x6f90bac35723d1a19e,0x110101010201,[.raw 2 0x35dddfd 29 0xf370a3414330532052e0a2d0f2c052b0621081d020f040e2319013802]⟩,⟨2,0x16a980ce684412c7dce,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x132020a38143705360535053105300f2f0a2c0421041d02101917]⟩,⟨2,0x439c508730ba7aaf94,0x110121010001,[.raw 2 0x35dddfd 33 0x5f37233637341933553264315530412e6e2d0228018c242a1d200d01eb1b013802]⟩,⟨2,0x8ec346e9c9c542e856,0x110120101100,[.raw 2 0x35df75f 31 0x6437323632321931322f322e642d4b2b0128042701c8220a1e029319013002]⟩,⟨2,0x183f7e17027ffb0bd5e,0x101101210001,[.raw 2 0x375ddfd 27 0x53832332d324631052d2d2b012a141d1a1b081608127317013602]⟩,⟨2,0x14592737de93b263a6a,0x110121001110,[.raw 2 0x35ddf57 27 0xa38143705360535053105300f2f0a2c0421041d02101917013202]⟩,⟨2,0x7c523689a82c830fe6,0x110112001110,[.raw 2 0x35d7f57 27 0xa38143705360535053105300f2f0a2c0421041d02101917013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1398.length) := [(0x20e1f8a9c882d9aaa04,3,40),(0x1141fbe96529efc4eb0c,12,13),(0x18c6d53b6404e8256fc0,12,14),(0xf59881c02e44c542a28,12,33),(0x1601d0a1452ba484b842,12,43),(0x2438262f7fe9ebad6f4,13,36),(0x25f0250a405e821a02a,13,47),(0x2f5678f822d789457b6,13,49),(0x3b71d0fe9f64f6e5b42,13,54),(0x107a847cd323b69ec20,14,14),(0x1d5e0df46fe556c5238,14,31),(0x90564f6a2262a595c70,14,49),(0x1ed20122f6fb3804454,15,44),(0x5437e27a7d516ba596,16,47),(0x883576353df65799526,16,48),(0x1e00f98facbe5219e1e,17,45),(0x3f41699634632a005cc,17,49),(0x11246cb7a9a4d1993be8,18,43),(0x4fbe8894807eca9d856,18,45),(0xd9e4bcc203b7a39893a,18,51),(0x4e778629dfb149e68fc,18,55),(0x936da6544f319ead870,22,55),(0x8698f5e6b17f1ea6e64,24,50),(0x330317059d5394610d8,25,29),(0x45ff0f3221c75286aee,25,48),(0x3046d7f057fbf9b336c,26,36),(0x6aa8e5b6bf6eaf4bbee,26,44),(0x589713d2fe148b96ea0,28,55),(0x1121b2ffdc1028185c4,29,29),(0x2558df7d880d9ade66,29,39),(0x5df8af2a8037c8b1d36,29,49),(0xfa13d07a8cec388e34,29,50),(0xc8ef902a3239cb524e,29,54),(0xb3568fe3134848e95b8,29,55),(0x671532c8764aa5bb46c,30,44),(0x5e70d1f3404fa89b34e,31,45),(0x61f537b56a5944bbb74,31,51),(0x10c454fc4d43fc88b22,31,55),(0x7b7582e6342f2dcaa18,32,36),(0x6cb8ede2a4c003bd214,32,45),(0xa338bd85af2354f1388,33,36),(0x376156fb41a72d8fec0,33,45),(0x18d8c87e4be308d0d26,33,49),(0x2359f253c965afd9ea8,33,51),(0x130f8e9fafde56c699ec,35,44),(0x2735ab85f2c8710b986,36,38),(0xc16b1baafbf181e3f82,36,43),(0x26e7d9d368bba7514,36,47),(0x502a577003269efc3,38,49),(0x162189bb426c7700b7,39,43),(0xb2a3338c037698fbc2,39,46),(0x3f50736e742eecec09,39,55),(0x17048d0e3d0ef185c0e,39,56),(0xcd29cc87312801f474,40,46),(0x1723aad974d78cbea98,40,47),(0x26aa1f7b2a6e7fffa4,40,49),(0x5834ee9e036badcb35,40,50),(0xc4d596e706b0171eff,40,51),(0x9137118f3c5f1fd3d2,41,47),(0xccc22273dd6439401,41,48),(0x2df9694df75fd3caef,42,48),(0xfc66bbd8d095177b09,42,55),(0x86331564c4dc1a9a7e,42,56),(0x26cce7888fcc7f08ddd,43,45),(0x21c2d1795bca819eb2,43,53),(0xef7602dd11c9bcf62ba,44,49),(0x6c73505fe5a26fa0ebf,45,49),(0x11f303e95e7a2959d3f2,45,52),(0x136cdfb70a629dc3020a,46,54),(0x1206f98ec08d97a656c7,48,49),(0xdf887a9e014a2b5cbf,48,53),(0xa29bf9bdb081c6bd477,49,51),(0x300d01ec492dffdd3299,49,55),(0x2c7b1f6839e08a3e67e,50,50),(0xee43a965dc4b29eb3e2,51,51),(0x8a72c3de6e227c0e563,51,52),(0xc4f1e659986a99e08f1,53,55)]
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
theorem conclusion : AffineWireTree.Solves t1398 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1398

namespace W113Vega13.C00.N1399
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1399
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1399.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1ebb5c88,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12c020134020904]⟩,⟨2,0x1e328e6,0x100100121100,[.raw 2 0x37df75f 8 0x12b020130020a04]⟩,⟨2,0x4638786,0x110011000211,[.raw 2 0x35f5ff5 8 0x13402012c020904]⟩,⟨2,0xa62d8ad,0x101101210001,[.raw 2 0x375ddfd 35 0x7d3702f73302c53203c231322d02c52b082a0227641d1e1c01d21b1e1206d219013602]⟩,⟨2,0x63e0942,0x1010010201110,[.raw 2 0x1df7f57 35 0x136027d3702f73302c53203c231322d02c52b082a0227641d1e1c01d21b1e1206d219]⟩,⟨2,0x18a5476,0x1011010200111,[.raw 2 0x1d77fd5 23 0x5360532052c0a22021d021b02160215020e0f13013102]⟩,⟨2,0xcbd678,0x110110001112,[.raw 2 0x35d7f57 8 0x12d020104013302]⟩,⟨2,0x3a1b02d,0x110110201110,[.raw 2 0x35d7f57 29 0x283614350f3423320f2f142d322b01270c1e161d041404105019013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1399.length) := [(0x3e136,0,0),(0x7c79c,0,1),(0x7c9b1,0,2),(0x7c458,0,3),(0x7be0f,0,4),(0x7c915,0,5),(0x7c73f,0,6),(0x7c3e0,0,7),(0x7c640,0,8),(0x7c897,0,9),(0x7c64b,0,10),(0x7c8f4,0,11),(0x7c830,0,12),(0x3e0f4,1,1),(0x7c441,1,2),(0x7cbb8,1,3),(0x7ca5f,1,4),(0x7c55f,1,5),(0x7c527,1,6),(0x7ca66,1,7),(0x7c4b4,1,8),(0x7c371,1,9),(0x7c27b,1,10),(0x7c73a,1,11),(0x7c72a,1,12),(0x3e38f,2,2),(0x7c35b,2,3),(0x7c550,2,4),(0x7c58a,2,5),(0x7c88a,2,6),(0x7c1e5,2,7),(0x7c763,2,8),(0x7c830,2,9),(0x7c3e8,2,10),(0x7c789,2,11),(0x7c35d,2,12),(0x3e2f9,3,3),(0x7c863,3,4),(0x7c6a9,3,5),(0x7c4c9,3,6),(0x7c94e,3,7),(0x7c640,3,8),(0x7c4ad,3,9),(0x7c5af,3,10),(0x7c31a,3,11),(0x7c66a,3,12),(0x36392b36,3,49),(0x3e1c7,4,4),(0x7c95c,4,5),(0x7c460,4,6),(0x7cdaf,4,7),(0x7c5ef,4,8),(0x7c464,4,9),(0x7c882,4,10),(0x7c38f,4,11),(0x7c933,4,12),(0x3e20c,5,5),(0x7c56c,5,6),(0x7c49d,5,7),(0x7c529,5,8),(0x7c58a,5,9),(0x7c5ee,5,10),(0x7c665,5,11),(0x7c605,5,12),(0x3e36d,6,6),(0x7c3a1,6,7),(0x7c6af,6,8),(0x7c800,6,9),(0x7c6be,6,10),(0x7c651,6,11),(0x7c583,6,12),(0x3e403,7,7),(0x7c6f8,7,8),(0x7c3df,7,9),(0x7c981,7,10),(0x7c176,7,11),(0x7c4d8,7,12),(0x3e3c6,8,8),(0x7c75f,8,9),(0x7c777,8,10),(0x7c400,8,11),(0x7c494,8,12),(0x3e44e,9,9),(0x7c49a,9,10),(0x7c6ab,9,11),(0x7c47f,9,12),(0x3e454,10,10),(0x7c47b,10,11),(0x7c443,10,12),(0x3e4ca,11,11),(0x7c7b0,11,12),(0x3e36f,12,12),(0x62d328ce,12,47),(0x1a549f36,13,44),(0x10187f7e,14,47),(0xd313398,14,49),(0x909cd61,14,51),(0x461beb2,18,47),(0xc5d0fcc,24,49),(0x700cc03,29,44),(0x869677e,29,45),(0x6532569,29,47),(0x2cb21ea8,29,49),(0xf70fa1f,29,51),(0x18400ba2,29,52),(0xa93b82e,29,53),(0x85c3fda,29,54),(0x1e2d9de,29,55),(0x36c4e21,32,45),(0x1f04ee8a,35,36),(0x415fffc,35,39),(0x9ab37a0e,35,44),(0x2c70dd5e,35,45),(0x5bab1bff,35,55),(0x18dd5f913,36,43),(0x76988a4a,36,46),(0x8ae209,36,47),(0x9c6feb71,36,48),(0xa0e385df,36,52),(0x4d731ca,38,44),(0x298a52,38,45),(0x2d363f1,38,49),(0x2693247,38,55),(0x3740a19,39,43),(0x5d10bbc,39,46),(0x2b98747,39,47),(0x33bc935,39,48),(0x57b9b9,39,50),(0x6019182,39,52),(0x44d2f7,40,43),(0x1fcb18,40,46),(0x100ea11,40,48),(0x8aa1c1,40,52),(0x3b17309,42,47),(0x109f95de,43,44),(0x623cc832,43,45),(0x18e8a375,43,49),(0x45276613,43,51),(0x4c1ba005,43,55),(0x12186682,44,46),(0xf414850,44,50),(0x55d920df,45,46),(0x8816eda5,45,47),(0x5a677349,45,48),(0xbf72543,45,49),(0x4910ffcf,45,51),(0x39ab14f5,45,52),(0x1485003d,46,50),(0x5e87d479,46,55),(0x17deb246,47,49),(0x31b9a86b,47,51),(0x13b23018,47,55),(0x3fd13cca,48,49),(0x5aa9f7eb,48,51),(0x27a8c1ed,48,54),(0x77f4801b,48,55),(0x47bbb769,49,51),(0x13df6267,50,51),(0xfc8c644,50,54),(0x24f8ad2b,51,51),(0x510ef185,51,52),(0x17871b32,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2413fd3,![2,0,2,0,-1,-1,1,-3,-2,-1,-2,4,2]),(0x13efd5,![13,-32,-40,9,39,4,27,-31,21,2,-21,23,-35]),(0xc347a,![16,-13,30,-17,-40,3,23,-23,12,33,-38,13,-10]),(0x1a03718,![4,-1,-1,-2,0,0,1,0,-4,-4,-2,3,2]),(0x1023c0d,![1,-3,0,-4,-4,2,3,3,2,1,-1,-1,-3]),(0x56004,![12,-32,4,-40,-35,18,29,27,23,13,-15,-11,-26]),(0x7c9fa,![24,-7,7,-21,-16,0,3,-37,-18,0,-12,40,15]),(0x5f9c3,![22,-40,0,21,19,-12,-1,12,-7,-7,-10,4,0]),(0xcbb38,![20,-15,10,-17,-16,-6,7,-7,-10,4,-37,40,18]),(0xf3609,![1,-4,1,-4,-2,0,2,0,3,2,2,-1,-3]),(0x55137,![12,-40,12,-38,-24,3,25,-3,26,17,24,-12,-33]),(0xad884,![40,6,-16,-19,38,-19,-5,-21,-4,-5,-1,-9,-12])]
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
theorem conclusion : AffineWireTree.Solves t1399 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N1399

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve1399 : AffineWireTree.Solves t1399 goal := N1399.conclusion
theorem solve1398 : AffineWireTree.Solves t1398 goal := N1398.conclusion
theorem solve1397 : AffineWireTree.Solves t1397 goal := N1397.conclusion
theorem solve1396 : AffineWireTree.Solves t1396 goal := AffineWireTree.combine t1396 l1396 goal solve1397 solve1398
theorem solve1395 : AffineWireTree.Solves t1395 goal := AffineWireTree.combine t1395 l1395 goal solve1396 solve1399
theorem solve1394 : AffineWireTree.Solves t1394 goal := N1394.conclusion
theorem solve1393 : AffineWireTree.Solves t1393 goal := N1393.conclusion
theorem solve1392 : AffineWireTree.Solves t1392 goal := AffineWireTree.combine t1392 l1392 goal solve1393 solve1394
theorem solve1391 : AffineWireTree.Solves t1391 goal := AffineWireTree.combine t1391 l1391 goal solve1392 solve1395
theorem solve1390 : AffineWireTree.Solves t1390 goal := N1390.conclusion
theorem solve1389 : AffineWireTree.Solves t1389 goal := N1389.conclusion
theorem solve1388 : AffineWireTree.Solves t1388 goal := AffineWireTree.combine t1388 l1388 goal solve1389 solve1390
theorem solve1387 : AffineWireTree.Solves t1387 goal := N1387.conclusion
theorem solve1386 : AffineWireTree.Solves t1386 goal := N1386.conclusion
theorem solve1385 : AffineWireTree.Solves t1385 goal := AffineWireTree.combine t1385 l1385 goal solve1386 solve1387
theorem solve1384 : AffineWireTree.Solves t1384 goal := AffineWireTree.combine t1384 l1384 goal solve1385 solve1388
theorem solve1383 : AffineWireTree.Solves t1383 goal := N1383.conclusion
theorem solve1382 : AffineWireTree.Solves t1382 goal := AffineWireTree.combine t1382 l1382 goal solve1383 solve1384
theorem solve1381 : AffineWireTree.Solves t1381 goal := AffineWireTree.combine t1381 l1381 goal solve1382 solve1391
theorem solve1380 : AffineWireTree.Solves t1380 goal := N1380.conclusion
theorem solve1379 : AffineWireTree.Solves t1379 goal := N1379.conclusion
theorem solve1378 : AffineWireTree.Solves t1378 goal := AffineWireTree.combine t1378 l1378 goal solve1379 solve1380
theorem solve1377 : AffineWireTree.Solves t1377 goal := N1377.conclusion
theorem solve1376 : AffineWireTree.Solves t1376 goal := AffineWireTree.combine t1376 l1376 goal solve1377 solve1378
theorem solve1375 : AffineWireTree.Solves t1375 goal := N1375.conclusion
theorem solve1374 : AffineWireTree.Solves t1374 goal := N1374.conclusion
theorem solve1373 : AffineWireTree.Solves t1373 goal := AffineWireTree.combine t1373 l1373 goal solve1374 solve1375
theorem solve1372 : AffineWireTree.Solves t1372 goal := AffineWireTree.combine t1372 l1372 goal solve1373 solve1376
theorem solve1371 : AffineWireTree.Solves t1371 goal := AffineWireTree.combine t1371 l1371 goal solve1372 solve1381
theorem solve1370 : AffineWireTree.Solves t1370 goal := N1370.conclusion
theorem solve1369 : AffineWireTree.Solves t1369 goal := N1369.conclusion
theorem solve1368 : AffineWireTree.Solves t1368 goal := N1368.conclusion
theorem solve1367 : AffineWireTree.Solves t1367 goal := AffineWireTree.combine t1367 l1367 goal solve1368 solve1369
theorem solve1366 : AffineWireTree.Solves t1366 goal := N1366.conclusion
theorem solve1365 : AffineWireTree.Solves t1365 goal := AffineWireTree.combine t1365 l1365 goal solve1366 solve1367
theorem solve1364 : AffineWireTree.Solves t1364 goal := AffineWireTree.combine t1364 l1364 goal solve1365 solve1370
theorem solve1363 : AffineWireTree.Solves t1363 goal := N1363.conclusion
theorem solve1362 : AffineWireTree.Solves t1362 goal := N1362.conclusion
theorem solve1361 : AffineWireTree.Solves t1361 goal := N1361.conclusion
theorem solve1360 : AffineWireTree.Solves t1360 goal := N1360.conclusion
theorem solve1359 : AffineWireTree.Solves t1359 goal := AffineWireTree.combine t1359 l1359 goal solve1360 solve1361
theorem solve1358 : AffineWireTree.Solves t1358 goal := N1358.conclusion
theorem solve1357 : AffineWireTree.Solves t1357 goal := AffineWireTree.combine t1357 l1357 goal solve1358 solve1359
theorem solve1356 : AffineWireTree.Solves t1356 goal := N1356.conclusion
theorem solve1355 : AffineWireTree.Solves t1355 goal := N1355.conclusion
theorem solve1354 : AffineWireTree.Solves t1354 goal := AffineWireTree.combine t1354 l1354 goal solve1355 solve1356
theorem solve1353 : AffineWireTree.Solves t1353 goal := N1353.conclusion
theorem solve1352 : AffineWireTree.Solves t1352 goal := AffineWireTree.combine t1352 l1352 goal solve1353 solve1354
theorem solve1351 : AffineWireTree.Solves t1351 goal := AffineWireTree.combine t1351 l1351 goal solve1352 solve1357
theorem solve1350 : AffineWireTree.Solves t1350 goal := AffineWireTree.combine t1350 l1350 goal solve1351 solve1362
theorem solve1349 : AffineWireTree.Solves t1349 goal := AffineWireTree.combine t1349 l1349 goal solve1350 solve1363
theorem solve1348 : AffineWireTree.Solves t1348 goal := AffineWireTree.combine t1348 l1348 goal solve1349 solve1364
theorem solve1347 : AffineWireTree.Solves t1347 goal := AffineWireTree.combine t1347 l1347 goal solve1348 solve1371
theorem solve1346 : AffineWireTree.Solves t1346 goal := N1346.conclusion
theorem solve1345 : AffineWireTree.Solves t1345 goal := N1345.conclusion
theorem solve1344 : AffineWireTree.Solves t1344 goal := AffineWireTree.combine t1344 l1344 goal solve1345 solve1346
theorem solve1343 : AffineWireTree.Solves t1343 goal := N1343.conclusion
theorem solve1342 : AffineWireTree.Solves t1342 goal := N1342.conclusion
theorem solve1341 : AffineWireTree.Solves t1341 goal := AffineWireTree.combine t1341 l1341 goal solve1342 solve1343
theorem solve1340 : AffineWireTree.Solves t1340 goal := N1340.conclusion
theorem solve1339 : AffineWireTree.Solves t1339 goal := AffineWireTree.combine t1339 l1339 goal solve1340 solve1341
theorem solve1338 : AffineWireTree.Solves t1338 goal := N1338.conclusion
theorem solve1337 : AffineWireTree.Solves t1337 goal := N1337.conclusion
theorem solve1336 : AffineWireTree.Solves t1336 goal := AffineWireTree.combine t1336 l1336 goal solve1337 solve1338
theorem solve1335 : AffineWireTree.Solves t1335 goal := N1335.conclusion
theorem solve1334 : AffineWireTree.Solves t1334 goal := N1334.conclusion
theorem solve1333 : AffineWireTree.Solves t1333 goal := AffineWireTree.combine t1333 l1333 goal solve1334 solve1335
theorem solve1332 : AffineWireTree.Solves t1332 goal := AffineWireTree.combine t1332 l1332 goal solve1333 solve1336
theorem solve1331 : AffineWireTree.Solves t1331 goal := N1331.conclusion
theorem solve1330 : AffineWireTree.Solves t1330 goal := N1330.conclusion
theorem solve1329 : AffineWireTree.Solves t1329 goal := N1329.conclusion
theorem solve1328 : AffineWireTree.Solves t1328 goal := AffineWireTree.combine t1328 l1328 goal solve1329 solve1330
theorem solve1327 : AffineWireTree.Solves t1327 goal := N1327.conclusion
theorem solve1326 : AffineWireTree.Solves t1326 goal := AffineWireTree.combine t1326 l1326 goal solve1327 solve1328
theorem solve1325 : AffineWireTree.Solves t1325 goal := AffineWireTree.combine t1325 l1325 goal solve1326 solve1331
theorem solve1324 : AffineWireTree.Solves t1324 goal := N1324.conclusion
theorem solve1323 : AffineWireTree.Solves t1323 goal := N1323.conclusion
theorem solve1322 : AffineWireTree.Solves t1322 goal := N1322.conclusion
theorem solve1321 : AffineWireTree.Solves t1321 goal := AffineWireTree.combine t1321 l1321 goal solve1322 solve1323
theorem solve1320 : AffineWireTree.Solves t1320 goal := AffineWireTree.combine t1320 l1320 goal solve1321 solve1324
theorem solve1319 : AffineWireTree.Solves t1319 goal := AffineWireTree.combine t1319 l1319 goal solve1320 solve1325
theorem solve1318 : AffineWireTree.Solves t1318 goal := AffineWireTree.combine t1318 l1318 goal solve1319 solve1332
theorem solve1317 : AffineWireTree.Solves t1317 goal := AffineWireTree.combine t1317 l1317 goal solve1318 solve1339
theorem solve1316 : AffineWireTree.Solves t1316 goal := N1316.conclusion
theorem solve1315 : AffineWireTree.Solves t1315 goal := AffineWireTree.combine t1315 l1315 goal solve1316 solve1317
theorem solve1314 : AffineWireTree.Solves t1314 goal := N1314.conclusion
theorem solve1313 : AffineWireTree.Solves t1313 goal := N1313.conclusion
theorem solve1312 : AffineWireTree.Solves t1312 goal := AffineWireTree.combine t1312 l1312 goal solve1313 solve1314
theorem solve1311 : AffineWireTree.Solves t1311 goal := N1311.conclusion
theorem solve1310 : AffineWireTree.Solves t1310 goal := N1310.conclusion
theorem solve1309 : AffineWireTree.Solves t1309 goal := N1309.conclusion
theorem solve1308 : AffineWireTree.Solves t1308 goal := AffineWireTree.combine t1308 l1308 goal solve1309 solve1310
theorem solve1307 : AffineWireTree.Solves t1307 goal := AffineWireTree.combine t1307 l1307 goal solve1308 solve1311
theorem solve1306 : AffineWireTree.Solves t1306 goal := AffineWireTree.combine t1306 l1306 goal solve1307 solve1312
theorem solve1305 : AffineWireTree.Solves t1305 goal := AffineWireTree.combine t1305 l1305 goal solve1306 solve1315
theorem solve1304 : AffineWireTree.Solves t1304 goal := AffineWireTree.combine t1304 l1304 goal solve1305 solve1344
theorem solve1303 : AffineWireTree.Solves t1303 goal := AffineWireTree.combine t1303 l1303 goal solve1304 solve1347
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
    have v2 : Valid t2 x := by
      refine push_valid 38 t1 ⟨l1, false⟩ x v1 ?_
      change 0 ≤ evalLinear l1 x
      rw [e1]
      exact hpos 4412 (by decide)
    have e2 : evalLinear l2 x = signedMass w 3469 := eval_mask w 3469 l2 (by decide +kernel)
    have v3 : Valid t3 x := by
      refine push_valid 38 t2 ⟨l2, false⟩ x v2 ?_
      change 0 ≤ evalLinear l2 x
      rw [e2]
      exact hpos 3469 (by decide)
    have e3 : evalLinear l3 x = signedMass w 1340 := eval_mask w 1340 l3 (by decide +kernel)
    have v4 : Valid t4 x := by
      refine push_valid 38 t3 ⟨l3, false⟩ x v3 ?_
      change 0 ≤ evalLinear l3 x
      rw [e3]
      exact hpos 1340 (by decide)
    have e4 : evalLinear l4 x = signedMass w 4404 := eval_mask w 4404 l4 (by decide +kernel)
    have v1082 : Valid t1082 x := by
      refine push_valid 38 t4 ⟨negLinear l4, true⟩ x v4 ?_
      change 0 < evalLinear (negLinear l4) x
      rw [evalLinear_neg, e4]
      exact neg_pos.mpr (hneg 4404 (by decide))
    have e1082 : evalLinear l1082 x = signedMass w 4819 := eval_mask w 4819 l1082 (by decide +kernel)
    have v1083 : Valid t1083 x := by
      refine push_valid 38 t1082 ⟨l1082, false⟩ x v1082 ?_
      change 0 ≤ evalLinear l1082 x
      rw [e1082]
      exact hpos 4819 (by decide)
    have e1083 : evalLinear l1083 x = signedMass w 5767 := eval_mask w 5767 l1083 (by decide +kernel)
    have v1303 : Valid t1303 x := by
      refine push_valid 38 t1083 ⟨negLinear l1083, true⟩ x v1083 ?_
      change 0 < evalLinear (negLinear l1083) x
      rw [evalLinear_neg, e1083]
      exact neg_pos.mpr (hneg 5767 (by decide))
    exact solve1303 x (fun j => hw.nonneg _) (weights_mass w hw) v1303
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := W113Vega13.PhysicalCase.solution
