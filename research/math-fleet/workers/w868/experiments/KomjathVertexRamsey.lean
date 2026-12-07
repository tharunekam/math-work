import W868Draft.CofinalCardinalLayouts
import W868Draft.KomjathInducedRow

set_option autoImplicit false
set_option warningAsError true

namespace W868.KomjathClique
open W868.CofinalBlocks

universe u v

private theorem same_history_entries {X : Type u} {n : ℕ} (f g : Fin n → X) (j : ℕ)
    (hj : j ≤ n) (eq : history f j hj = history g j hj) (k : Fin n) (hk : k.val < j) :
    f k = g k := by
  induction j generalizing k with
  | zero => omega
  | succ j ih =>
    change f ⟨j, by omega⟩ :: history f j (by omega) =
      g ⟨j, by omega⟩ :: history g j (by omega) at eq
    obtain ⟨last, rest⟩ := List.cons.inj eq
    by_cases top : k.val = j
    · have equal : k = ⟨j, by omega⟩ := Fin.ext top
      simpa only [equal] using last
    · exact ih (by omega) rest k (by omega)

private theorem row_history_injective {X : Type u} [LinearOrder X] {t : ℕ} :
    Function.Injective (fun r : FiniteRow t X => history r.val (t+1) (le_refl _)) := by
  intro f g eq
  apply Subtype.ext
  funext k
  exact same_history_entries f.val g.val (t+1) (le_refl _) eq k k.isLt

private noncomputable def historyPaint {X : Type u} [LinearOrder X] {K : Type v} {t : ℕ}
    (paint : FiniteRow t X → K) (defaultColour : K) (word : List X) : K := by
  classical
  exact if h : ∃ r : FiniteRow t X, history r.val (t+1) (le_refl _) = word then
    paint h.choose else defaultColour

private theorem historyPaint_row {X : Type u} [LinearOrder X] {K : Type v} {t : ℕ}
    (paint : FiniteRow t X → K) (k : K) (r : FiniteRow t X) :
    historyPaint paint k (history r.val (t+1) (le_refl _)) = paint r := by
  classical
  unfold historyPaint
  split
  next h => exact congrArg paint (row_history_injective h.choose_spec)
  next h => exact (h ⟨r, rfl⟩).elim

private structure Event (n t : ℕ) where
  row : Fin n
  col : Fin (t+1)
  deriving Fintype

private def eventEquiv (n t : ℕ) : (Σ _ : Fin n, Fin (t+1)) ≃ Event n t where
  toFun p := ⟨p.1,p.2⟩
  invFun p := ⟨p.row,p.col⟩
  left_inv := by rintro ⟨i,j⟩; rfl
  right_inv := by rintro ⟨i,j⟩; rfl

private def slot {n t : ℕ} (B : ℕ) (p : Event n t) : ℕ := (canonicalRow B t p.1).val p.2

/-- The natural-number layout has disjoint coordinates in all canonical rows. -/
private theorem slot_injective (B n t : ℕ) : Function.Injective (slot (n := n) (t := t) B) := by
  rintro ⟨i,j⟩ ⟨a,b⟩ eq
  change (weight B i.val+j.val)*n+i.val = (weight B a.val+b.val)*n+a.val at eq
  have mods := congrArg (fun z : ℕ => z % n) eq
  have ia : i.val = a.val := by
    simpa [Nat.add_mod, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt a.isLt] using mods
  obtain rfl : i = a := Fin.ext ia
  have pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have same := Nat.eq_of_mul_eq_mul_right pos (Nat.add_right_cancel eq)
  obtain rfl : j = b := Fin.ext (Nat.add_left_cancel same)
  rfl

theorem interlaces_of_comparisons {X : Type u} {Y : Type v} [LT X] [LT Y]
    {x y : ℕ → X} {x' y' : ℕ → Y} {t d : ℕ}
    (xy : ∀ i j, x i < y j ↔ x' i < y' j) (yx : ∀ i j, y i < x j ↔ y' i < x' j) :
    Interlaces t d x y ↔ Interlaces t d x' y' := by
  constructor
  · rintro ⟨room, a, b⟩
    exact ⟨room, fun k hk => (xy _ _).mp (a k hk), fun k hk => (yx _ _).mp (b k hk)⟩
  · rintro ⟨room, a, b⟩
    exact ⟨room, fun k hk => (xy _ _).mpr (a k hk), fun k hk => (yx _ _).mpr (b k hk)⟩

/-- A monochromatic induced copy with the full numerical role of each ordered pair. -/
def HomogeneousRoleCopy {X : Type u} [LinearOrder X] {K : Type v} {n t : ℕ}
    (G : SimpleGraph (Fin n)) (B : ℕ) (paint : FiniteRow t X → K) : Prop :=
  ∃ k : K, ∃ rows : Fin n → FiniteRow t X, Function.Injective rows ∧ (∀ i, paint (rows i) = k) ∧
    (∀ i j, (tupleGraph G Fin.valEmbedding B t).Adj (rows i) (rows j) ↔ G.Adj i j) ∧
    ∀ i j d, Interlaces (t+1) d (entry (rows i)) (entry (rows j)) ↔
      Interlaces (t+1) d (entry (canonicalRow B t i)) (entry (canonicalRow B t j))

/-- The cofinal colour theorem produces the same complete finite pattern as the numerical rows. -/
theorem vertex_ramsey_at {X : Type u} [LinearOrder X] [Nonempty X] [NoMaxOrder X]
    {K : Type v} [Nonempty K] (bounded : ∀ f : K → X, ∃ b, ∀ k, f k ≤ b)
    {n t B M : ℕ} (G : SimpleGraph (Fin n)) (base : 4 ≤ B)
    (upper : ∀ i : Fin n, weight B i.val ≤ M) (long : 2*M ≤ t+1)
    (paint : FiniteRow t X → K) : HomogeneousRoleCopy G B paint := by
  classical
  let D := Event n t
  let _ : LinearOrder D := LinearOrder.lift' (slot B) (slot_injective B n t)
  have wf : WellFounded ((· < ·) : D → D → Prop) := wellFounded_lt
  have boundD (i : D) (g : ∀ j : D, j < i → X) : ∃ b, ∀ j h, g j h ≤ b := by
    let points := fun j : {j : D // j < i} => g j.val j.property
    obtain ⟨b, hb⟩ := (Set.finite_range points).bddAbove
    exact ⟨b, fun j h => hb (Set.mem_range_self (⟨j,h⟩ : {j : D // j < i}))⟩
  let defaultColour : K := Classical.choice inferInstance
  obtain ⟨k, layout⟩ := homogeneous_layout.{u,v,0,0} bounded (historyPaint paint defaultColour) (t+1)
  have inRow (i : Fin n) : StrictMono (fun j : Fin (t+1) => (⟨i,j⟩ : D)) :=
    (canonicalRow B t i).property
  obtain ⟨f, mono, monoColour⟩ := layout (Fin n) D wf boundD (eventEquiv n t) inRow
  let rows (i : Fin n) : FiniteRow t X := ⟨fun j => f ⟨i,j⟩, mono.comp (inRow i)⟩
  have inj : Function.Injective rows := by
    intro i j eq
    have z := congrArg (fun r : FiniteRow t X => r.val 0) eq
    exact congrArg Event.row (mono.injective z)
  have compare (i j : Fin n) (a b : ℕ) : entry (rows i) a < entry (rows j) b ↔
      entry (canonicalRow B t i) a < entry (canonicalRow B t j) b := by
    let atIndex (l : ℕ) : Fin (t+1) := ⟨min l t, Nat.lt_succ_of_le (Nat.min_le_right l t)⟩
    change f (⟨i,atIndex a⟩ : D) < f (⟨j,atIndex b⟩ : D) ↔
      slot B (⟨i,atIndex a⟩ : D) < slot B (⟨j,atIndex b⟩ : D)
    exact mono.lt_iff_lt
  have roles (i j : Fin n) (d : ℕ) : Interlaces (t+1) d (entry (rows i)) (entry (rows j)) ↔
      Interlaces (t+1) d (entry (canonicalRow B t i)) (entry (canonicalRow B t j)) :=
    interlaces_of_comparisons (compare i j) (compare j i)
  have fw (i j : Fin n) : Forward G Fin.valEmbedding B (rows i) (rows j) ↔
      Forward G Fin.valEmbedding B (canonicalRow B t i) (canonicalRow B t j) := by
    constructor
    · rintro ⟨d, a, b, ab, eq, rel⟩
      exact ⟨d, a, b, ab, eq, (roles i j d).mp rel⟩
    · rintro ⟨d, a, b, ab, eq, rel⟩
      exact ⟨d, a, b, ab, eq, (roles i j d).mpr rel⟩
  obtain ⟨originalInj, originalAdj⟩ := canonical_induced base G upper long
  refine ⟨k, rows, inj, ?_, ?_, roles⟩
  · intro i
    have h : historyPaint paint defaultColour (history (rows i).val (t+1) (le_refl _)) = k :=
      monoColour i
    exact (historyPaint_row paint defaultColour (rows i)).symm.trans h
  · intro i j
    rw [← originalAdj i j]
    change (rows i ≠ rows j ∧ _) ↔ (canonicalRow B t i ≠ canonicalRow B t j ∧ _)
    exact and_congr (not_congr (inj.eq_iff.trans originalInj.eq_iff.symm))
      (or_congr (fw i j) (fw j i))

/-- The concrete successor cardinal used in the paper, with no cofinality premise on the layout. -/
theorem vertex_ramsey_successor {K : Type u} (infiniteK : Cardinal.aleph0 ≤ Cardinal.mk K)
    {n t B M : ℕ} (G : SimpleGraph (Fin n)) (base : 4 ≤ B)
    (upper : ∀ i : Fin n, weight B i.val ≤ M) (long : 2*M ≤ t+1)
    (paint : FiniteRow t (Order.succ (Cardinal.mk K)).ord.ToType → K) :
    HomogeneousRoleCopy G B paint := by
  let κ := Order.succ (Cardinal.mk K)
  have reg : κ.IsRegular := Cardinal.isRegular_succ infiniteK
  have hcof : Order.cof κ.ord.ToType = κ := by
    rw [Ordinal.cof_toType]
    exact le_antisymm (Ordinal.cof_ord_le _) reg.le_cof_ord
  have inf : Cardinal.aleph0 ≤ Order.cof κ.ord.ToType := reg.aleph0_le.trans_eq hcof.symm
  let _ : NoMaxOrder κ.ord.ToType :=
    (noTopOrder_iff_noMaxOrder _).1 (Order.cof_ne_one_iff.mp
      ((Order.aleph0_le_cof_iff.mp inf).ne'))
  let _ : Nonempty κ.ord.ToType := Order.cof_ne_zero_iff.mp
    (ne_of_gt (lt_trans zero_lt_one (Order.aleph0_le_cof_iff.mp inf)))
  let _ : Nonempty K := Cardinal.mk_ne_zero_iff.mp (Cardinal.aleph0_pos.trans_le infiniteK).ne'
  exact vertex_ramsey_at (bounded_small ((Order.lt_succ (Cardinal.mk K)).trans_eq hcof.symm))
    G base upper long paint

#print axioms interlaces_of_comparisons
#print axioms vertex_ramsey_at
#print axioms vertex_ramsey_successor

end W868.KomjathClique
