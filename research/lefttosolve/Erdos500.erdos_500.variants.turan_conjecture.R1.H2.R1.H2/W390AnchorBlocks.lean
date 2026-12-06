import W390Landmark
import W390PackingDensity

/-! Center-based approximations to link graphs and finite labels for the landmark predictor. -/
namespace W390AnchorBlocks

variable {V : Type*}

def disagreement (x y : Bool) : ℕ := if x = y then 0 else 1

def pairError [Fintype V] (A B : V → V → Bool) : ℕ :=
  ∑ a : V, ∑ b : V, disagreement (A a b) (B a b)

abbrev RowLabel (m : ℕ) := Option (Fin m) × (Fin m → Bool)

def readRow {m : ℕ} (a b : RowLabel m) : Bool :=
  match a.1 with
  | none => false
  | some i => b.2 i

private theorem rowError_card [Fintype V] [DecidableEq V] (a b : V → Bool) :
    (∑ v : V, disagreement (a v) (b v)) =
      (Finset.univ.filter (fun v : V => a v ≠ b v)).card := by
  have term (v : V) : disagreement (a v) (b v) =
      if a v ≠ b v then 1 else 0 := by by_cases h : a v = b v <;> simp [disagreement, h]
  simp_rw [term]
  rw [← Finset.sum_filter]
  simp

/-- A cover by m row centers gives a binary vertex block function. At most L
uncovered rows pay their full size, and every covered row pays at most d. -/
theorem block_of_centers {n m d L : ℕ} (rows : Fin n → Finset (Fin n))
    (C : Finset (Fin n)) (hC : C.card ≤ m)
    (hbad : (W390Packing.uncovered rows d C).card ≤ L) :
    ∃ lab : Fin n → RowLabel m,
      pairError (fun a b => decide (b ∈ rows a)) (fun a b => readRow (lab a) (lab b)) ≤ n*(d+L) := by
  classical
  let code : C ≃ Fin C.card := Fintype.equivFinOfCardEq (by simp)
  let idx (c : C) : Fin m := ⟨(code c).val, lt_of_lt_of_le (code c).isLt hC⟩
  have idx_inj : Function.Injective idx := by
    intro c c' h
    have hval : (idx c).val = (idx c').val := congrArg (fun i : Fin m => i.val) h
    exact code.injective (Fin.ext hval)
  let profile (b : Fin n) (i : Fin m) := decide (∃ c : C, idx c = i ∧ b ∈ rows c)
  have profile_idx (b : Fin n) (c : C) : profile b (idx c) = decide (b ∈ rows c) := by
    have iff' : (∃ z : C, idx z = idx c ∧ b ∈ rows z) ↔ b ∈ rows c := by
      constructor
      · rintro ⟨z, h, hb⟩
        exact idx_inj h ▸ hb
      · exact fun hb => ⟨c, rfl, hb⟩
    simp only [profile, iff']
  let Near (a : Fin n) := ∃ c : C, W390Packing.hamming (rows a) (rows c) < d
  let pick (a : Fin n) := if h : Near a then some (idx (Classical.choose h)) else none
  let lab (a : Fin n) : RowLabel m := (pick a, profile a)
  let U := W390Packing.uncovered rows d C
  have hrow (a : Fin n) :
      (∑ b : Fin n, disagreement (decide (b ∈ rows a)) (readRow (lab a) (lab b))) ≤
        d + if a ∈ U then n else 0 := by
    rw [rowError_card]
    by_cases h : Near a
    · let p : C := Classical.choose h
      have near : W390Packing.hamming (rows a) (rows p) < d := Classical.choose_spec h
      have hb (b : Fin n) : readRow (lab a) (lab b) = decide (b ∈ rows p) := by
        simpa only [lab, readRow, pick, dif_pos h, p] using profile_idx b p
      have same : (Finset.univ.filter (fun b : Fin n =>
          decide (b ∈ rows a) ≠ readRow (lab a) (lab b))) =
          Finset.univ \ W390Packing.agreements (rows a) (rows p) := by
        ext b
        simp [hb, W390Packing.agreements]
      rw [same]
      change W390Packing.hamming (rows a) (rows p) ≤ _
      omega
    · have hU : a ∈ U := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        intro c hc
        exact Nat.le_of_not_gt (fun hx => h ⟨⟨c, hc⟩, hx⟩)
      rw [if_pos hU]
      have cnt := Finset.card_le_univ (Finset.univ.filter (fun b : Fin n =>
        decide (b ∈ rows a) ≠ readRow (lab a) (lab b)))
      rw [Fintype.card_fin] at cnt
      omega
  refine ⟨lab, ?_⟩
  unfold pairError
  calc
    _ ≤ ∑ a : Fin n, (d + if a ∈ U then n else 0) :=
      Finset.sum_le_sum (fun a _ => hrow a)
    _ = n*d + U.card*n := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp
    _ ≤ _ := by
      have h := Nat.mul_le_mul_right n (show U.card ≤ L from hbad)
      nlinarith only [h]

private theorem primary_congr {X Y : Type*} (f : X → ℕ) (g : Y → ℕ) (k : ℕ) :
    ∀ (s : Fin k → X) (t : Fin k → Y), (∀ i, f (s i) = g (t i)) →
      W390Landmark.firstForce f (List.ofFn s) = W390Landmark.firstForce g (List.ofFn t) := by
  induction k with
  | zero => intro s t _; simp [W390Landmark.firstForce]
  | succ k ih =>
    intro s t he
    have tail := ih (fun i => s i.succ) (fun i => t i.succ) (fun i => he i.succ)
    simp only [List.ofFn_succ, W390Landmark.firstForce, he 0, tail]

private theorem secondary_congr {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (A B : Finset X) (C D : Finset Y) (dflt : Bool) (l : ℕ) :
    ∀ (s : Fin l → X) (t : Fin l → Y),
      (∀ i, s i ∈ A ↔ t i ∈ C) → (∀ i, s i ∈ B ↔ t i ∈ D) →
      W390Landmark.firstColor A B dflt l s = W390Landmark.firstColor C D dflt l t := by
  induction l with
  | zero => intro s t _ _; rfl
  | succ l ih =>
    intro s t ha hb
    have tail := ih (Fin.tail s) (Fin.tail t) (fun i => ha i.succ) (fun i => hb i.succ)
    simp only [W390Landmark.firstColor, ha 0, hb 0, tail]

/-- All arguments are bounded tables: the primary counts, the auxiliary edge
labels, and the tests deciding which auxiliary samples remain unresolved. -/
def table {k l : ℕ} (dflt : Bool) (primary : Fin k → ℕ) (labels : Fin l → Bool)
    (tests : Fin l → Fin k → ℕ) : Bool :=
  (W390Landmark.firstForce primary (List.ofFn id)).getD
    (W390Landmark.firstColor
      (Finset.univ.filter (fun j => labels j = false ∧ ∀ i, tests j i = 2))
      (Finset.univ.filter (fun j => labels j = true ∧ ∀ i, tests j i = 2)) dflt l id)

theorem predict_eq_table [Fintype V] [DecidableEq V] (color : V → Bool) (w : V → V → ℕ)
    (dflt : Bool) {k l : ℕ} (s : Fin k → V) (t : Fin l → V) (c : V) :
    W390Landmark.predict color w dflt s t c =
      table dflt (fun i => w c (s i)) (fun j => color (t j)) (fun j i => w (t j) (s i)) := by
  have hp := primary_congr (w c) (fun i => w c (s i)) k s id (fun _ => rfl)
  unfold W390Landmark.predict W390Landmark.fallback table
  rw [hp]
  congr 1
  apply secondary_congr
  · intro j
    simp [W390Landmark.unresolved]
  · intro j
    simp [W390Landmark.unresolved]

abbrev AnchorLabel (k l m : ℕ) :=
  (Fin k → RowLabel m) × (Fin l → RowLabel m) × (Fin l → Fin k → Bool)

def vertexRule {k l m : ℕ} (dflt : Bool) (a b c : AnchorLabel k l m) : Bool :=
  table dflt
    (fun i => (readRow (a.1 i) (b.1 i)).toNat + (readRow (a.1 i) (c.1 i)).toNat +
      (readRow (b.1 i) (c.1 i)).toNat)
    (fun j => readRow (a.2.1 j) (b.2.1 j))
    (fun j i => (readRow (a.1 i) (b.1 i)).toNat + (a.2.2 j i).toNat + (b.2.2 j i).toNat)

def graphPredict {k l : ℕ} (dflt : Bool) (P : Fin k → V → V → Bool)
    (Q : Fin l → V → V → Bool) (u : Fin l → Fin k → V → Bool) (a b c : V) : Bool :=
  table dflt (fun i => (P i a b).toNat + (P i a c).toNat + (P i b c).toNat)
    (fun j => Q j a b)
    (fun j i => (P i a b).toNat + (u j i a).toNat + (u j i b).toNat)

/-- Sampling a triple edge relation reads only the primary and auxiliary pivot
link graphs and the unary colors at pairs of pivots. -/
theorem predict_edges [Fintype V] [DecidableEq V] (e : V → V → V → Bool) (dflt : Bool)
    {k l : ℕ} (s : Fin k → V) (t : Fin l → V) (a b c : V) :
    W390Landmark.predict (e a b)
      (fun x y => (e a b y).toNat + (e a x y).toNat + (e b x y).toNat) dflt s t c =
    graphPredict dflt (fun i x y => e x y (s i)) (fun j x y => e x y (t j))
      (fun j i x => e x (t j) (s i)) a b c :=
  predict_eq_table _ _ _ _ _ _

private theorem agree_if_zero {ι : Type*} [Fintype ι] (f g : ι → Bool)
    (h : ∑ i, disagreement (f i) (g i) = 0) : f = g := by
  funext i
  have hle := Finset.single_le_sum (f := fun j => disagreement (f j) (g j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [h] at hle
  by_contra hne
  simp [disagreement, hne] at hle

def tripleError [Fintype V] (F G : V → V → V → Bool) : ℕ :=
  ∑ a : V, ∑ b : V, ∑ c : V, disagreement (F a b c) (G a b c)

theorem triple_triangle [Fintype V] (F G H : V → V → V → Bool) :
    tripleError F H ≤ tripleError F G + tripleError G H := by
  unfold tripleError
  simp_rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    Finset.sum_le_sum fun c _ => by
      cases F a b c <;> cases G a b c <;> cases H a b c <;> decide

private theorem sum_ab [Fintype V] (f : V → V → ℕ) :
    (∑ a : V, ∑ b : V, ∑ _c : V, f a b) = Fintype.card V * (∑ a, ∑ b, f a b) := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, ← Finset.mul_sum]

private theorem sum_ac [Fintype V] (f : V → V → ℕ) :
    (∑ a : V, ∑ _b : V, ∑ c : V, f a c) = Fintype.card V * (∑ a, ∑ b, f a b) := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, ← Finset.mul_sum]

private theorem sum_bc [Fintype V] (f : V → V → ℕ) :
    (∑ _a : V, ∑ b : V, ∑ c : V, f b c) = Fintype.card V * (∑ a, ∑ b, f a b) := by simp

private theorem sum_anchor [Fintype V] {I : Type*} [Fintype I] (f : I → V → V → ℕ) :
    (∑ a : V, ∑ b : V, ∑ i : I, f i a b) = ∑ i : I, ∑ a : V, ∑ b : V, f i a b := by
  calc
    _ = ∑ a : V, ∑ i : I, ∑ b : V, f i a b :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

/-- Replacing the primary link graphs uses three pair lookups per pivot. A
fallback link uses one; the two-pivot unary labels are kept exactly. -/
theorem graphPredict_coupling [Fintype V] {k l : ℕ} (dflt : Bool)
    (P P' : Fin k → V → V → Bool) (Q Q' : Fin l → V → V → Bool)
    (u : Fin l → Fin k → V → Bool) :
    tripleError (graphPredict dflt P Q u) (graphPredict dflt P' Q' u) ≤
      Fintype.card V * (3 * (∑ i, pairError (P i) (P' i)) + ∑ j, pairError (Q j) (Q' j)) := by
  let X (a b : V) := ∑ i, disagreement (P i a b) (P' i a b)
  let Y (a b : V) := ∑ j, disagreement (Q j a b) (Q' j a b)
  have single (a b c : V) :
      disagreement (graphPredict dflt P Q u a b c) (graphPredict dflt P' Q' u a b c) ≤
        X a b + X a c + X b c + Y a b := by
    by_cases h : graphPredict dflt P Q u a b c = graphPredict dflt P' Q' u a b c
    · simp [disagreement, h]
    · rw [disagreement, if_neg h]
      by_contra! hsmall
      have hab := agree_if_zero (fun i => P i a b) (fun i => P' i a b)
        (show X a b = 0 by omega)
      have hac := agree_if_zero (fun i => P i a c) (fun i => P' i a c)
        (show X a c = 0 by omega)
      have hbc := agree_if_zero (fun i => P i b c) (fun i => P' i b c)
        (show X b c = 0 by omega)
      have hq := agree_if_zero (fun j => Q j a b) (fun j => Q' j a b)
        (show Y a b = 0 by omega)
      apply h
      simp only [graphPredict, congrFun hab, congrFun hac, congrFun hbc, congrFun hq]
  calc
    _ ≤ ∑ a : V, ∑ b : V, ∑ c : V, (X a b + X a c + X b c + Y a b) :=
      Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ =>
        Finset.sum_le_sum (fun c _ => single a b c)))
    _ = _ := by
      simp_rw [Finset.sum_add_distrib]
      rw [sum_ab, sum_ac, sum_bc, sum_ab]
      rw [show (∑ a, ∑ b, X a b) = ∑ i, pairError (P i) (P' i) from
            sum_anchor (fun i a b => disagreement (P i a b) (P' i a b)),
          show (∑ a, ∑ b, Y a b) = ∑ i, pairError (Q i) (Q' i) from
            sum_anchor (fun i a b => disagreement (Q i a b) (Q' i a b))]
      ring

/-- Good primary and secondary pivot covers yield a bounded vertex-label model
for the actual graph predictor. The label type depends only on k, l and m. -/
theorem bounded_vertex_predictor {n k l m d L : ℕ} (dflt : Bool)
    (P : Fin k → Fin n → Finset (Fin n)) (Q : Fin l → Fin n → Finset (Fin n))
    (u : Fin l → Fin k → Fin n → Bool)
    (hP : ∀ i, ∃ C : Finset (Fin n), C.card ≤ m ∧ (W390Packing.uncovered (P i) d C).card ≤ L)
    (hQ : ∀ j, ∃ C : Finset (Fin n), C.card ≤ m ∧ (W390Packing.uncovered (Q j) d C).card ≤ L) :
    ∃ lab : Fin n → AnchorLabel k l m,
      tripleError (graphPredict dflt (fun i a b => decide (b ∈ P i a))
        (fun j a b => decide (b ∈ Q j a)) u)
        (fun a b c => vertexRule dflt (lab a) (lab b) (lab c)) ≤
          n^2 * (3*k+l) * (d+L) := by
  classical
  have hp (i : Fin k) : ∃ lab : Fin n → RowLabel m,
      pairError (fun a b => decide (b ∈ P i a)) (fun a b => readRow (lab a) (lab b)) ≤ n*(d+L) := by
    obtain ⟨C, hc, hbad⟩ := hP i
    exact block_of_centers (P i) C hc hbad
  have hq (j : Fin l) : ∃ lab : Fin n → RowLabel m,
      pairError (fun a b => decide (b ∈ Q j a)) (fun a b => readRow (lab a) (lab b)) ≤ n*(d+L) := by
    obtain ⟨C, hc, hbad⟩ := hQ j
    exact block_of_centers (Q j) C hc hbad
  choose pl hp using hp
  choose ql hq using hq
  let lab (a : Fin n) : AnchorLabel k l m :=
    (fun i => pl i a, fun j => ql j a, fun j i => u j i a)
  refine ⟨lab, ?_⟩
  have core := graphPredict_coupling dflt (fun i a b => decide (b ∈ P i a))
    (fun i a b => readRow (pl i a) (pl i b)) (fun j a b => decide (b ∈ Q j a))
    (fun j a b => readRow (ql j a) (ql j b)) u
  have hsp := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) (fun i _ => hp i)
  have hsq := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin l))) (fun j _ => hq j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at hsp hsq
  rw [Fintype.card_fin] at core
  apply core.trans
  have h := Nat.mul_le_mul_left n (Nat.add_le_add (Nat.mul_le_mul_left 3 hsp) hsq)
  exact h.trans_eq (by ring)

def pivotSum (e : V → V → V → Bool) (a b c d : V) : ℕ :=
  (e a b d).toNat + (e a c d).toNat + (e b c d).toNat

def sampledRule {k l : ℕ} (e : V → V → V → Bool) (dflt : Bool)
    (s : Fin k → V) (t : Fin l → V) : V → V → V → Bool :=
  graphPredict dflt (fun i x y => e x y (s i)) (fun j x y => e x y (t j))
    (fun j i x => e x (t j) (s i))

def badOrdered [Fintype V] [DecidableEq V] (e : V → V → V → Bool) : ℕ :=
  ∑ a : V, ∑ b : V, ∑ c : V, (W390Landmark.badPivots (e a b) (pivotSum e a b) c).card

private theorem move_last {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℕ) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c := by
  calc
    _ = ∑ a, ∑ c, ∑ b, f a b c := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

private theorem swap_pairs {S T A B : Type*} [Fintype S] [Fintype T] [Fintype A] [Fintype B]
    (f : S → T → A → B → ℕ) :
    (∑ s, ∑ t, ∑ a, ∑ b, f s t a b) = ∑ a, ∑ b, ∑ s, ∑ t, f s t a b := by
  calc
    _ = ∑ a, ∑ s, ∑ t, ∑ b, f s t a b := move_last (fun s t a => ∑ b, f s t a b)
    _ = _ := Finset.sum_congr rfl (fun a _ => move_last (fun s t b => f s t a b))

/-- Total error over all primary and auxiliary tuples. Dividing by the number of
draws and ordered queries gives the three terms from the pairwise estimate. -/
theorem expected_graphPredict_error [Fintype V] [DecidableEq V]
    (e : V → V → V → Bool) (he : ∀ a x y, e a x y = e a y x)
    (dflt : Bool) (r k l : ℕ) :
    (l+1) * (∑ s : Fin k → V, ∑ t : Fin l → V, tripleError e (sampledRule e dflt s t)) ≤
      (l+1) * (Fintype.card V)^l * (k * (Fintype.card V)^(k-1) * badOrdered e) +
      (Fintype.card V)^2 * (((l+1)*4*r+Fintype.card V) * (Fintype.card V)^l * (Fintype.card V)^k +
        ((l+1)*2*(Fintype.card V)^l) * (Fintype.card V*(Fintype.card V-r)^k)) := by
  classical
  let M (s : Fin k → V) (t : Fin l → V) (a b : V) :=
    (W390Landmark.mistakes (e a b) (pivotSum e a b) dflt s t).card
  have row (s : Fin k → V) (t : Fin l → V) (a b : V) :
      (∑ c, disagreement (e a b c) (sampledRule e dflt s t a b c)) = M s t a b := by
    rw [rowError_card]
    apply congrArg Finset.card
    ext c
    simp only [W390Landmark.mistakes, Finset.mem_filter, Finset.mem_univ, true_and]
    change e a b c ≠ graphPredict _ _ _ _ a b c ↔ _ ≠ e a b c
    rw [← predict_edges e dflt s t a b c]
    exact ne_comm
  have total : (∑ s : Fin k → V, ∑ t : Fin l → V, tripleError e (sampledRule e dflt s t)) =
      ∑ a : V, ∑ b : V, ∑ s : Fin k → V, ∑ t : Fin l → V, M s t a b := by
    simp only [tripleError, row]
    exact swap_pairs M
  let n := Fintype.card V
  let D (a b : V) := ∑ c : V, (W390Landmark.badPivots (e a b) (pivotSum e a b) c).card
  let offset := ((l+1)*4*r+n)*n^l*n^k + ((l+1)*2*n^l)*(n*(n-r)^k)
  have per (a b : V) :
      (l+1)*(∑ s : Fin k → V, ∑ t : Fin l → V, M s t a b) ≤
        ((l+1)*n^l*(k*n^(k-1))) * D a b + offset := by
    have h := W390Landmark.landmark_error_count (e a b)
      (fun x y => (e a x y).toNat + (e b x y).toNat)
      (fun x y => by rw [he a x y, he b x y]) (pivotSum e a b)
      (fun _ _ => by simp only [pivotSum, Nat.add_assoc])
      (fun x y => by unfold pivotSum; cases e a b y <;> cases e a x y <;> cases e b x y <;> decide)
      dflt r k l
    simpa only [M, D, offset, n, Nat.mul_assoc, Nat.add_assoc] using h
  rw [total, Finset.mul_sum]
  have hagg := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun a _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun b _ => per a b))
  simp only [← Finset.mul_sum] at hagg
  simp only [← Finset.mul_sum]
  apply hagg.trans_eq
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id, pow_two, badOrdered, D, n, offset]
  ring

end W390AnchorBlocks
