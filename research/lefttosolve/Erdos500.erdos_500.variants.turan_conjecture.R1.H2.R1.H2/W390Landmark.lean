import Mathlib.Tactic
import W390LocalStructure

/-! Uniform sampling with replacement for the two-stage link predictor. -/
namespace W390Landmark

variable {V : Type*}

def force (w : ℕ) : Option Bool :=
  if w = 2 then none else some (decide (w = 1))

/-- Three of four face values determine the last one unless their sum is two. -/
theorem force_correct {w : ℕ} (hw : w ≤ 3) (edge : Bool)
    (h1 : w + edge.toNat ≠ 1) (h4 : w + edge.toNat ≠ 4) {bit : Bool}
    (h : force w = some bit) : bit = edge := by
  cases edge <;> cases bit <;> interval_cases w <;> simp_all [force, Bool.toNat]

def firstForce (w : V → ℕ) : List V → Option Bool
  | [] => none
  | x :: xs => (force (w x)).orElse (fun _ => firstForce w xs)

theorem firstForce_none_iff (w : V → ℕ) (xs : List V) :
    firstForce w xs = none ↔ ∀ x ∈ xs, w x = 2 := by
  induction xs with
  | nil => simp [firstForce]
  | cons y ys ih =>
    by_cases h : w y = 2
    · simp [firstForce, force, h, ih]
    · simp [firstForce, force, h]

/-- A mistaken forced prediction points to a forbidden four-face total at an
actual sampled pivot. -/
theorem wrong_firstForce {w : V → ℕ} (xs : List V) (edge bit : Bool)
    (hw : ∀ x ∈ xs, w x ≤ 3) (h : firstForce w xs = some bit) (hne : bit ≠ edge) :
    ∃ x ∈ xs, w x + edge.toNat = 1 ∨ w x + edge.toNat = 4 := by
  induction xs with
  | nil => simp [firstForce] at h
  | cons y ys ih =>
    cases hy : force (w y) with
    | none =>
      have hr : firstForce w ys = some bit := by simpa [firstForce, hy] using h
      obtain ⟨x, hx, hb⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hr
      exact ⟨x, List.mem_cons_of_mem _ hx, hb⟩
    | some b =>
      have hb : b = bit := by simpa [firstForce, hy] using h
      subst b
      refine ⟨y, List.mem_cons_self, ?_⟩
      by_contra! hc
      exact hne (force_correct (hw y List.mem_cons_self) edge hc.1 hc.2 hy)

private theorem indicator_card {α : Type*} [Fintype α] [DecidableEq α] (T : Finset α) :
    (∑ x : α, if x ∈ T then 1 else 0) = T.card := by
  rw [← Finset.sum_filter]
  simp

private theorem opposite_of_different (u v : Bool) (different : u ≠ v) : v = !u := by
  cases u <;> cases v <;> simp_all

section Fallback

variable [DecidableEq V] [Fintype V]

/-- Return the color of the first sampled point in either eligible class.
The empty sample and samples missing both classes use the fixed default. -/
def firstColor (zero one : Finset V) (dflt : Bool) :
    (l : ℕ) → (Fin l → V) → Bool
  | 0, _ => dflt
  | l+1, s => if s 0 ∈ zero then false else
      if s 0 ∈ one then true else firstColor zero one dflt l (Fin.tail s)

def loss (zeros ones : ℕ) (bit : Bool) : ℕ := if bit then zeros else ones

/-- Number of mismatched pairs (unresolved query, auxiliary sample). -/
def errorSum (zero one : Finset V) (dflt : Bool) (l : ℕ) : ℕ :=
  ∑ s : Fin l → V, loss zero.card one.card (firstColor zero one dflt l s)

private theorem three_sums (A B : Finset V) (hd : Disjoint A B) (a b c : ℕ) :
    (∑ x : V, if x ∈ A then a else if x ∈ B then b else c) =
      A.card * a + B.card * b + (Finset.univ \ (A ∪ B)).card * c := by
  classical
  have separate (x : V) :
      (if x ∈ A then a else if x ∈ B then b else c) =
        (if x ∈ A then a else 0) + (if x ∈ B then b else 0) +
          (if x ∈ Finset.univ \ (A ∪ B) then c else 0) := by
    by_cases ha : x ∈ A
    · have hb : x ∉ B := fun h => (Finset.disjoint_left.mp hd) ha h
      simp [ha, hb]
    · by_cases hb : x ∈ B <;> simp [ha, hb]
  have sumI (S : Finset V) (z : ℕ) : (∑ x : V, if x ∈ S then z else 0) = S.card * z := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [separate, Finset.sum_add_distrib]
  rw [sumI, sumI, sumI]

theorem errorSum_succ (A B : Finset V) (hd : Disjoint A B) (dflt : Bool) (l : ℕ) :
    errorSum A B dflt (l+1) = 2 * A.card * B.card * (Fintype.card V)^l +
      (Finset.univ \ (A ∪ B)).card * errorSum A B dflt l := by
  classical
  let f (s : Fin (l + 1) → V) := loss A.card B.card (firstColor A B dflt (l + 1) s)
  have reindex : (∑ s, f s) = ∑ x : V, ∑ t : Fin l → V, f (Fin.cons x t) := by
    calc
      _ = ∑ p : V × (Fin l → V), f (Fin.cons p.1 p.2) :=
        (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (l + 1) => V)) f).symm
      _ = _ := Fintype.sum_prod_type _
  have hinner (x : V) : (∑ t : Fin l → V, f (Fin.cons x t)) =
      if x ∈ A then (Fintype.card V)^l * B.card
      else if x ∈ B then (Fintype.card V)^l * A.card else errorSum A B dflt l := by
    by_cases ha : x ∈ A
    · simp [f, firstColor, ha, loss]
    · by_cases hb : x ∈ B
      · simp [f, firstColor, ha, hb, loss]
      · simp [f, firstColor, ha, hb, errorSum]
  change (∑ s, f s) = _
  rw [reindex]
  simp_rw [hinner]
  rw [three_sums A B hd]
  ring

private theorem two_min (a b : ℕ) : a * b ≤ min a b * (a + b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    nlinarith

/-- Exact geometric miss bound before division by the number of samples.
The two classes are the unresolved zero and one extensions at a fixed pair. -/
theorem fallback_count (A B : Finset V) (hd : Disjoint A B) (dflt : Bool) (l : ℕ) :
    errorSum A B dflt l ≤ 2 * min A.card B.card * (Fintype.card V)^l +
      (A.card + B.card) * (Finset.univ \ (A ∪ B)).card^l := by
  let N := Fintype.card V
  let u := (Finset.univ \ (A ∪ B)).card
  have hN : N = A.card + B.card + u := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A ∪ B))
    rw [Finset.card_union_of_disjoint hd, Finset.card_univ] at h
    change _ = _ + (Finset.univ \ (A ∪ B)).card
    omega
  change errorSum A B dflt l ≤ 2 * min A.card B.card * N^l + (A.card + B.card) * u^l
  induction l with
  | zero =>
    cases dflt <;> simp [errorSum, firstColor, loss] <;> omega
  | succ l ih =>
    rw [errorSum_succ A B hd]
    change 2 * A.card * B.card * N^l + u * errorSum A B dflt l ≤ _
    have hh := Nat.mul_le_mul_left u ih
    have hab := Nat.mul_le_mul_right (2 * N^l) (two_min A.card B.card)
    have hn := congrArg (fun t => 2 * min A.card B.card * N^l * t) hN
    simp only [pow_succ]
    nlinarith only [hh, hab, hn]

private theorem binomial_first (u d l : ℕ) :
    u^(l+1) + (l+1) * d * u^l ≤ (u+d)^(l+1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h := Nat.mul_le_mul_right (u+d) ih
    simp only [pow_succ] at h ⊢
    nlinarith only [h, Nat.zero_le ((l + 1) * d * d * u^l)]

/-- A distribution-free error bound: after normalizing by |V|^(l+1), the
minority term is twice its vertex proportion and the miss term is 1/(l+1). -/
theorem fallback_count_uniform (A B : Finset V) (hd : Disjoint A B) (dflt : Bool) (l : ℕ) :
    (l+1) * errorSum A B dflt l ≤
      ((l+1) * 2 * min A.card B.card + Fintype.card V) * (Fintype.card V)^l := by
  let u := (Finset.univ \ (A ∪ B)).card
  have hn : u + (A.card + B.card) = Fintype.card V := by
    simpa only [u, ← Finset.card_union_of_disjoint hd, Finset.card_univ] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A ∪ B))
  have hc := Nat.mul_le_mul_left (l+1) (fallback_count A B hd dflt l)
  have hb := binomial_first u (A.card + B.card) l
  rw [hn, pow_succ (Fintype.card V)] at hb
  change (l + 1) * errorSum A B dflt l ≤
    (l + 1) * (2 * min A.card B.card * (Fintype.card V)^l + (A.card + B.card) * u^l) at hc
  have miss : (l+1) * (A.card + B.card) * u^l ≤ (Fintype.card V)^l * Fintype.card V := by
    omega
  calc
    _ ≤ _ := hc
    _ = (l+1)*2*min A.card B.card*(Fintype.card V)^l + (l+1)*(A.card+B.card)*u^l := by ring
    _ ≤ (l+1)*2*min A.card B.card*(Fintype.card V)^l + (Fintype.card V)^l*Fintype.card V :=
      Nat.add_le_add_left miss _
    _ = _ := by ring

end Fallback

section Residual

variable [Fintype V] [DecidableEq V]

def forceSet (w : V → V → ℕ) (c : V) : Finset V :=
  Finset.univ.filter (fun d => w c d ≠ 2)

def unresolved (color : V → Bool) (w : V → V → ℕ) {k : ℕ} (s : Fin k → V)
    (b : Bool) : Finset V :=
  Finset.univ.filter (fun c => color c = b ∧ ∀ i, w c (s i) = 2)

def missedHigh (w : V → V → ℕ) (r : ℕ) {k : ℕ} (s : Fin k → V) : Finset V :=
  Finset.univ.filter (fun c => r < (forceSet w c).card ∧ ∀ i, w c (s i) = 2)

omit [DecidableEq V] in
theorem unresolved_disjoint (color : V → Bool) (w : V → V → ℕ) {k : ℕ} (s : Fin k → V) :
    Disjoint (unresolved color w s false) (unresolved color w s true) := by
  apply Finset.disjoint_left.mpr
  intro c hc0 hc1
  have h := (Finset.mem_filter.mp hc0).2.1.symm.trans (Finset.mem_filter.mp hc1).2.1
  contradiction

omit [Fintype V] in
private theorem card_le_eraseFamily (A E : Finset V) : A.card ≤ (A \ E).card + E.card := by
  have h : A ⊆ (A \ E) ∪ E := by
    intro x hx
    by_cases he : x ∈ E
    · exact Finset.mem_union_right _ he
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, he⟩)
  exact (Finset.card_le_card h).trans (Finset.card_union_le _ _)

/-- Among unresolved extensions, the minority consists of at most twice the
allowed number of forcing pivots, plus high-force extensions missed by the sample. -/
theorem unresolved_minority (color : V → Bool) (shared : V → V → ℕ)
    (hsymm : ∀ x y, shared x y = shared y x) (w : V → V → ℕ)
    (hw : ∀ x y, w x y = (color y).toNat + shared x y) (r : ℕ) {k : ℕ} (s : Fin k → V) :
    min (unresolved color w s false).card (unresolved color w s true).card ≤
      2 * r + (missedHigh w r s).card := by
  classical
  let E := missedHigh w r s
  let C (b : Bool) := unresolved color w s b
  have low (b : Bool) (x : V) (hx : x ∈ C b \ E) : (forceSet w x).card ≤ r := by
    obtain ⟨hcol, hne⟩ := Finset.mem_sdiff.mp hx
    have hp := (Finset.mem_filter.mp hcol).2.2
    by_contra! hbad
    exact hne (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad, hp⟩)
  have bound (b : Bool) (T : Finset V) (x : V) (hx : x ∈ C b \ E) :
      (T.filter (fun y => (color y).toNat + shared x y ≠ 2)).card ≤ r := by
    apply (Finset.card_le_card (show T.filter _ ⊆ forceSet w x from ?_)).trans (low b x hx)
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, by rw [hw]; exact (Finset.mem_filter.mp hy).2⟩
  have hsmall := W390Structure.flexible_extension_minority (C false \ E) (C true \ E)
    (fun y => (color y).toNat) shared hsymm r
    (fun _ hy => congrArg Bool.toNat (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2.1)
    (fun _ hy => congrArg Bool.toNat (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2.1)
    (bound false _) (bound true _)
  have hz := card_le_eraseFamily (C false) E
  have ho := card_le_eraseFamily (C true) E
  change min (C false).card (C true).card ≤ 2 * r + E.card
  omega

/-- Independent primary samples miss every forcing pivot for only a geometrically
small total number of high-force queries. -/
theorem sum_missedHigh_le (w : V → V → ℕ) (r k : ℕ) :
    (∑ s : Fin k → V, (missedHigh w r s).card) ≤
      Fintype.card V * (Fintype.card V - r)^k := by
  classical
  have oneQuery (c : V) :
      (∑ s : Fin k → V, if c ∈ missedHigh w r s then 1 else 0) ≤ (Fintype.card V-r)^k := by
    by_cases large : r < (forceSet w c).card
    · let samples := Fintype.piFinset (fun _ : Fin k => Finset.univ \ forceSet w c)
      have mem (s : Fin k → V) : c ∈ missedHigh w r s ↔ s ∈ samples := by
        constructor
        · intro h
          apply Fintype.mem_piFinset.mpr
          intro i
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          intro hforce
          exact (Finset.mem_filter.mp hforce).2 ((Finset.mem_filter.mp h).2.2 i)
        · intro h
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, large, ?_⟩
          intro i
          have absent : s i ∉ forceSet w c :=
            (Finset.mem_sdiff.mp ((Fintype.mem_piFinset.mp h) i)).2
          by_contra neq
          exact absent (Finset.mem_filter.mpr ⟨Finset.mem_univ _, neq⟩)
      simp_rw [mem]
      rw [indicator_card samples, show samples.card = (Finset.univ \ forceSet w c).card^k by
        simp [samples, Fintype.card_piFinset_const]]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      exact Nat.pow_le_pow_left (by omega) k
    · simp [missedHigh, large]
  calc
    (∑ s : Fin k → V, (missedHigh w r s).card) =
        ∑ s : Fin k → V, ∑ c : V, if c ∈ missedHigh w r s then 1 else 0 :=
      Finset.sum_congr rfl (fun s _ => (indicator_card (missedHigh w r s)).symm)
    _ = ∑ c : V, ∑ s : Fin k → V, if c ∈ missedHigh w r s then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _c : V, (Fintype.card V-r)^k := Finset.sum_le_sum (fun c _ => oneQuery c)
    _ = _ := by simp

end Residual

/-- Arithmetic for a single primary sample, with the finite sums treated as parameters. -/
private theorem sample_loss_bound (a u n r f e z loss minority : ℕ)
    (hz : z ≤ u*f + loss) (hloss : a*loss ≤ (a*2*minority+n)*u)
    (hminority : minority ≤ 2*r+e) :
    a*z ≤ a*u*f + (a*4*r+n)*u + a*2*u*e := by
  calc
    a*z ≤ a*(u*f + loss) := Nat.mul_le_mul_left a hz
    _ = a*u*f + a*loss := by ring
    _ ≤ a*u*f + (a*2*minority+n)*u := Nat.add_le_add_left hloss _
    _ ≤ a*u*f + (a*2*(2*r+e)+n)*u :=
      Nat.add_le_add_left (Nat.mul_le_mul_right u
        (Nat.add_le_add_right (Nat.mul_le_mul_left (a*2) hminority) n)) _
    _ = _ := by ring

section Prediction

variable [Fintype V] [DecidableEq V]

def badPivots (color : V → Bool) (w : V → V → ℕ) (c : V) : Finset V :=
  Finset.univ.filter (fun d => w c d + (color c).toNat = 1 ∨ w c d + (color c).toNat = 4)

def forcedWrong (color : V → Bool) (w : V → V → ℕ) {k : ℕ} (s : Fin k → V) : Finset V :=
  Finset.univ.filter (fun c => ∃ b : Bool, firstForce (w c) (List.ofFn s) = some b ∧ b ≠ color c)

private theorem power_hit (u d k : ℕ) :
    (u+d)^k ≤ u^k + k*d*(u+d)^(k-1) := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one]
    induction k with
    | zero => simp
    | succ k ih =>
      have h := Nat.mul_le_mul_right (u+d) ih
      have hu := Nat.mul_le_mul_right d
        (Nat.pow_le_pow_left (show u ≤ u+d by omega) (k+1))
      simp only [pow_succ] at h hu ⊢
      nlinarith only [h, hu]

/-- At least half of all ordered tuples avoid a small exceptional vertex set. -/
theorem half_avoids (n B k : ℕ) (hB : B ≤ n) (hrare : 2*k*B ≤ n) :
    n^k ≤ 2*(n-B)^k := by
  let u := n-B
  have hn : u+B=n := Nat.sub_add_cancel hB
  cases k with
  | zero => simp
  | succ k =>
    have hp := power_hit u B (k+1)
    rw [hn, Nat.succ_sub_one] at hp
    have hs := Nat.mul_le_mul_right (n^k) hrare
    change n^(k+1) ≤ 2*u^(k+1)
    rw [pow_succ n] at hp ⊢
    nlinarith only [hp, hs]

private def hits (B : Finset V) (k : ℕ) : Finset (Fin k → V) :=
  Finset.univ.filter (fun s => ∃ i, s i ∈ B)

private theorem hits_card_le (B : Finset V) (k : ℕ) :
    (hits B k).card ≤ k * B.card * (Fintype.card V)^(k-1) := by
  classical
  let u := Fintype.card V - B.card
  have hn : u + B.card = Fintype.card V := Nat.sub_add_cancel (Finset.card_le_univ B)
  have hc : Finset.univ \ hits B k = Fintype.piFinset (fun _ : Fin k => Finset.univ \ B) := by
    ext s
    simp [hits, Fintype.mem_piFinset]
  have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (hits B k))
  rw [hc, Fintype.card_piFinset_const, Finset.card_sdiff_of_subset (Finset.subset_univ B)] at hsum
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hsum
  have hh := power_hit u B.card k
  rw [hn] at hh
  change u^k + (hits B k).card = (Fintype.card V)^k at hsum
  omega

private theorem sum_fiber_card {I : Type*} [Fintype I] [DecidableEq I] (F : I → Finset V) :
    (∑ i : I, (F i).card) = ∑ v : V, (Finset.univ.filter (fun i : I => v ∈ F i)).card := by
  classical
  calc
    _ = ∑ i : I, ∑ v : V, if v ∈ F i then 1 else 0 :=
      Finset.sum_congr rfl (fun i _ => (indicator_card (F i)).symm)
    _ = ∑ v : V, ∑ i : I, if v ∈ F i then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.sum_filter]
      simp

/-- A wrong primary output has a bad pivot in at least one sample slot. -/
theorem sum_forcedWrong_le (color : V → Bool) (w : V → V → ℕ)
    (hw : ∀ c d, w c d ≤ 3) (k : ℕ) :
    (∑ s : Fin k → V, (forcedWrong color w s).card) ≤
      k * (Fintype.card V)^(k-1) * (∑ c : V, (badPivots color w c).card) := by
  classical
  rw [sum_fiber_card, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro c _
  have hsub : (Finset.univ.filter (fun s : Fin k → V => c ∈ forcedWrong color w s)) ⊆
      hits (badPivots color w c) k := by
    intro s hs
    obtain ⟨b, hb, hne⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).2).2
    obtain ⟨d, hd, hbad⟩ := wrong_firstForce (List.ofFn s) (color c) b
      (fun x _ => hw c x) hb hne
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩⟩
  exact (Finset.card_le_card hsub).trans ((hits_card_le _ k).trans_eq (by ring))

def fallback (color : V → Bool) (w : V → V → ℕ) (dflt : Bool)
    {k l : ℕ} (s : Fin k → V) (t : Fin l → V) : Bool :=
  firstColor (unresolved color w s false) (unresolved color w s true) dflt l t

def predict (color : V → Bool) (w : V → V → ℕ) (dflt : Bool) {k l : ℕ}
    (s : Fin k → V) (t : Fin l → V) (c : V) : Bool :=
  (firstForce (w c) (List.ofFn s)).getD (fallback color w dflt s t)

def mistakes (color : V → Bool) (w : V → V → ℕ) (dflt : Bool) {k l : ℕ}
    (s : Fin k → V) (t : Fin l → V) : Finset V :=
  Finset.univ.filter (fun c => predict color w dflt s t c ≠ color c)

private theorem mistakes_le (color : V → Bool) (w : V → V → ℕ) (dflt : Bool)
    {k l : ℕ} (s : Fin k → V) (t : Fin l → V) :
    (mistakes color w dflt s t).card ≤ (forcedWrong color w s).card +
      loss (unresolved color w s false).card (unresolved color w s true).card
        (fallback color w dflt s t) := by
  let b := fallback color w dflt s t
  have sub : mistakes color w dflt s t ⊆ forcedWrong color w s ∪ unresolved color w s (!b) := by
    intro c hc
    have hwrong := (Finset.mem_filter.mp hc).2
    cases hf : firstForce (w c) (List.ofFn s) with
    | none =>
      have hneq : b ≠ color c := by simpa only [predict, hf, Option.getD, b] using hwrong
      have hcolor : color c = !b := opposite_of_different b (color c) hneq
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcolor, ?_⟩)
      intro i
      exact (firstForce_none_iff (w c) (List.ofFn s)).mp hf (s i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    | some bit =>
      have hneq : bit ≠ color c := by simpa only [predict, hf, Option.getD] using hwrong
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, bit, hf, hneq⟩)
  apply ((Finset.card_le_card sub).trans (Finset.card_union_le _ _)).trans_eq
  change _ = _ + loss _ _ b
  cases b <;> rfl

/-- The signed predictor at a fixed pair. Its primary and auxiliary samples are
independent ordered tuples. The first term counts forbidden extensions, the
second controls flexible minority and fallback misses, and the last bounds the
high-force queries missed by every primary pivot. -/
theorem landmark_error_count (color : V → Bool) (shared : V → V → ℕ)
    (hsymm : ∀ x y, shared x y = shared y x) (w : V → V → ℕ)
    (hdecomp : ∀ x y, w x y = (color y).toNat + shared x y) (hthree : ∀ x y, w x y ≤ 3)
    (dflt : Bool) (r k l : ℕ) :
    (l+1) * (∑ s : Fin k → V, ∑ t : Fin l → V, (mistakes color w dflt s t).card) ≤
      (l+1) * (Fintype.card V)^l * (k * (Fintype.card V)^(k-1) *
        (∑ c : V, (badPivots color w c).card)) +
      ((l+1) * 4 * r + Fintype.card V) * (Fintype.card V)^l * (Fintype.card V)^k +
      ((l+1) * 2 * (Fintype.card V)^l) * (Fintype.card V * (Fintype.card V-r)^k) := by
  classical
  let n := Fintype.card V
  let F (s : Fin k → V) := (forcedWrong color w s).card
  let E (s : Fin k → V) := (missedHigh w r s).card
  have term (s : Fin k → V) :
      (l+1) * (∑ t : Fin l → V, (mistakes color w dflt s t).card) ≤
        (l+1) * n^l * F s + ((l+1)*4*r+n)*n^l + ((l+1)*2*n^l) * E s := by
    let A := unresolved color w s false
    let B := unresolved color w s true
    have hd := unresolved_disjoint color w s
    have point := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin l → V)))
      (fun t _ => mistakes_le color w dflt s t)
    have summ : (∑ t : Fin l → V, (mistakes color w dflt s t).card) ≤
        n^l * F s + errorSum A B dflt l := by
      simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, F, A, B, fallback, errorSum, n] using point
    have hf := fallback_count_uniform A B hd dflt l
    have hm := unresolved_minority color shared hsymm w hdecomp r s
    change min A.card B.card ≤ 2*r + E s at hm
    change (l+1)*errorSum A B dflt l ≤ ((l+1)*2*min A.card B.card+n)*n^l at hf
    exact sample_loss_bound _ _ _ _ _ _ _ _ _ summ hf hm
  have total_const (a : ℕ) : (∑ _s : Fin k → V, a) = a*n^k := by
    change _ = a * (Fintype.card V)^k
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    exact Nat.mul_comm _ _
  have sum_scaled (a : ℕ) (g : (Fin k → V) → ℕ) :
      (∑ s, a*g s) = a * ∑ s, g s := (Finset.mul_sum _ _ _).symm
  have ha : (l+1) * (∑ s : Fin k → V, ∑ t : Fin l → V, (mistakes color w dflt s t).card) ≤
      (l+1)*n^l*(∑ s : Fin k → V, F s) + ((l+1)*4*r+n)*n^l*n^k +
        (l+1)*2*n^l*(∑ s : Fin k → V, E s) := by
    calc
      _ = ∑ s : Fin k → V, (l+1) * (∑ t : Fin l → V, (mistakes color w dflt s t).card) :=
        Finset.mul_sum _ _ _
      _ ≤ ∑ s : Fin k → V, ((l+1)*n^l*F s + ((l+1)*4*r+n)*n^l + (l+1)*2*n^l*E s) :=
        Finset.sum_le_sum (fun s _ => term s)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_scaled _ F,
          total_const (((l+1)*4*r+n)*n^l), sum_scaled _ E]
  have hf := Nat.mul_le_mul_left ((l+1)*n^l) (sum_forcedWrong_le color w hthree k)
  have he := Nat.mul_le_mul_left ((l+1)*2*n^l) (sum_missedHigh_le w r k)
  exact ha.trans (Nat.add_le_add (Nat.add_le_add_right hf _) he)

end Prediction

end W390Landmark
