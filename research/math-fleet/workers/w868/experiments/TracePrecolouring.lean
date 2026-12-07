import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Choose

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

namespace W868.TracePrecolouring
open SimpleGraph
variable {V : Type*}

/-- Colours are symmetric on ordered endpoint pairs; values on nonedges are irrelevant. -/
structure Good (G : SimpleGraph V) (c : V → V → ℕ) : Prop where
  sym : ∀ x y, c x y = c y x
  noTri : ∀ x y z n, G.Adj x y → G.Adj x z → G.Adj y z →
    c x y = n → c x z = n → c y z = n → False

def Covered (G : SimpleGraph V) : Prop := ∃ c, Good G c

private noncomputable def firstLayer (P : ℕ → Prop) : ℕ := by
  classical
  exact if h : ∃ n, P n then Nat.find h else 0

private theorem firstLayer_spec {P : ℕ → Prop} (h : ∃ n, P n) :
    P (firstLayer P) := by
  classical
  dsimp only [firstLayer]
  rw [dite_eq_left h]
  exact Nat.find_spec h

theorem covered_of_layers (G : SimpleGraph V) (L : ℕ → SimpleGraph V)
    (safe : ∀ n, (L n).CliqueFree 3)
    (cover : ∀ x y, G.Adj x y → ∃ n, (L n).Adj x y) : Covered G := by
  let c x y := firstLayer fun n => (L n).Adj x y
  refine ⟨c, ⟨?_, ?_⟩⟩
  · intro x y
    exact congrArg firstLayer (funext fun n => propext ((L n).adj_comm x y))
  · intro x y z n xy xz yz ax bx cx
    have h₁ : (L (c x y)).Adj x y := firstLayer_spec (cover x y xy)
    have h₂ : (L (c x z)).Adj x z := firstLayer_spec (cover x z xz)
    have h₃ : (L (c y z)).Adj y z := firstLayer_spec (cover y z yz)
    rw [ax] at h₁
    rw [bx] at h₂
    rw [cx] at h₃
    classical
    exact safe n {x,y,z} (is3Clique_triple_iff.mpr ⟨h₁,h₂,h₃⟩)

/-- Finite codegree is only required for distinct centres. -/
def FiniteCommon (M : SimpleGraph V) : Prop :=
  ∀ x y : V, x ≠ y → {z : V | M.Adj x z ∧ M.Adj y z}.Finite

def Sides (M : SimpleGraph V) (side : V → Bool) : Prop :=
  ∀ x y : V, M.Adj x y → side x ≠ side y

/-- All preassigned edge colours are retained as natural numbers. -/
theorem extend (G M : SimpleGraph V) (side : V → Bool) (bip : Sides M side)
    (fin : FiniteCommon M) (old : Covered G) (d : V → V → ℕ)
    (dsym : ∀ x y, d x y = d y x) :
    ∃ c, Good G c ∧ ∀ x y, M.Adj x y → c x y = d x y := by
  classical
  obtain ⟨o, ho⟩ := old
  have bounded (x y : V) : ∃ t : ℕ, ∀ z, x ≠ y → M.Adj x z → M.Adj y z → d x z ≤ t := by
    by_cases eq : x = y
    · exact ⟨0, fun _ ne => (ne eq).elim⟩
    · obtain ⟨t, ht⟩ := ((fin x y eq).image (d x)).bddAbove
      exact ⟨t, fun z _ hx hy => ht ⟨z, ⟨hx,hy⟩, rfl⟩⟩
  choose height hheight using bounded
  let limit x y := max (height x y) (height y x)
  let c x y := if side x = side y then Nat.pair (o x y) (limit x y) + 1
    else if M.Adj x y then d x y else 0
  have csym (x y : V) : c x y = c y x := by
    by_cases s : side x = side y
    · simp only [c, ite_eq_left s, ite_eq_left s.symm, limit, ho.sym x y, max_comm (height x y)]
    · by_cases e : M.Adj x y
      · simp only [c, ite_eq_right s, ite_eq_right (Ne.symm s), ite_eq_left e, ite_eq_left e.symm, dsym x y]
      · have f : ¬ M.Adj y x := fun h => e h.symm
        simp only [c, ite_eq_right s, ite_eq_right (Ne.symm s), ite_eq_right e, ite_eq_right f]
  have mark (x y : V) (e : M.Adj x y) : c x y = d x y := by
    simp only [c, ite_eq_right (bip x y e), ite_eq_left e]
  have mixed (x y z : V) (n : ℕ) (xy : G.Adj x y)
      (s : side x = side y) (u : side x ≠ side z)
      (a : c x y = n) (b : c x z = n) (f : c y z = n) : False := by
    have v : side y ≠ side z := fun h => u (s.trans h)
    have pos : 0 < n := by rw [← a]; simp [c,s]
    have mx : M.Adj x z := by
      by_contra h
      have : 0 = n := by simpa only [c, ite_eq_right u, ite_eq_right h] using b
      omega
    have my : M.Adj y z := by
      by_contra h
      have : 0 = n := by simpa only [c, ite_eq_right v, ite_eq_right h] using f
      omega
    have value : d x z = n := (mark x z mx).symm.trans b
    have small := hheight x y z xy.ne mx my
    have middle : height x y ≤ limit x y := le_max_left _ _
    have large := Nat.right_le_pair (o x y) (limit x y)
    have encoded : Nat.pair (o x y) (limit x y) + 1 = n := by simpa only [c,ite_eq_left s] using a
    omega
  refine ⟨c, ⟨csym, ?_⟩, mark⟩
  intro x y z n xy xz yz a b f
  by_cases s : side x = side y
  · by_cases u : side x = side z
    · have v := s.symm.trans u
      have dec (p q : V) (same : side p = side q) (val : c p q = n) :
          o p q = (Nat.unpair n.pred).1 := by
        rw [← val]
        simp [c, same]
      exact ho.noTri x y z _ xy xz yz (dec x y s a) (dec x z u b) (dec y z v f)
    · exact mixed x y z n xy s u a b f
  · by_cases u : side x = side z
    · exact mixed x z y n xz u s b a ((csym z y).trans f)
    · have v : side y = side z := by
        cases hx : side x <;> cases hy : side y <;> cases hz : side z <;> simp_all
      exact mixed y z x n yz v (Ne.symm s) f ((csym y x).trans a) ((csym z x).trans b)

private theorem triangleFree_of_sides (M : SimpleGraph V) (side : V → Bool)
    (bip : Sides M side) : M.CliqueFree 3 := by
  classical
  intro t ht
  obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp ht
  have a := bip x y xy
  have b := bip x z xz
  have c := bip y z yz
  cases hx : side x <;> cases hy : side y <;> cases hz : side z <;> simp_all

/-- Universal extension is tested only on K4-free supergraphs on the same vertices. -/
def Universal (M : SimpleGraph V) : Prop :=
  ∀ (G : SimpleGraph V), M ≤ G → G.CliqueFree 4 → Covered G →
    ∀ d : V → V → ℕ, (∀ x y, d x y = d y x) →
      ∃ c, Good G c ∧ ∀ x y, M.Adj x y → c x y = d x y

theorem universal_iff (M : SimpleGraph V) (side : V → Bool) (bip : Sides M side) :
    Universal M ↔ FiniteCommon M := by
  classical
  refine ⟨?_, fun fin G _ _ covered d dsym => extend G M side bip fin covered d dsym⟩
  intro extAll a b ne
  by_contra notFin
  let S : Set V := {w | M.Adj a w ∧ M.Adj b w}
  have inf : S.Infinite := notFin
  let seq : ℕ ↪ S := Set.Infinite.natEmbedding S inf
  let w (n : ℕ) : V := (seq n).val
  have inject : Function.Injective w := fun _ _ eq => seq.injective (Subtype.ext eq)
  have left (n : ℕ) : M.Adj a (w n) := (seq n).property.1
  have right (n : ℕ) : M.Adj b (w n) := (seq n).property.2
  let lab (x : V) := if x = a ∨ x = b then 0 else Function.invFun w x
  have zeros : lab a = 0 ∧ lab b = 0 := by simp [lab]
  have label (n : ℕ) : lab (w n) = n := by
    have ha := (left n).ne.symm
    have hb := (right n).ne.symm
    have no : ¬ (w n = a ∨ w n = b) := fun q => q.elim ha hb
    simpa only [lab, ite_eq_right no] using Function.leftInverse_invFun inject n
  let d (x y : V) := lab x + lab y
  let G := M ⊔ edge a b
  have bound : M ≤ G := le_sup_left
  have free := triangleFree_of_sides M side bip
  have cov : Covered G := by
    have b2 : (⊥ : SimpleGraph V).CliqueFree 2 := by simp
    have e3 : (edge a b).CliqueFree 3 := by simpa using b2.sup_edge a b
    let L (n : ℕ) := if n = 0 then M else edge a b
    apply covered_of_layers G L
    · intro n
      by_cases h : n = 0
      · simpa only [L,ite_eq_left h] using free
      · simpa only [L,ite_eq_right h] using e3
    · intro x y h
      rcases h with m | e
      · exact ⟨0, by simpa only [L,ite_eq_left rfl] using m⟩
      · exact ⟨1, by simpa [L] using e⟩
  obtain ⟨c,hc,kept⟩ := extAll G bound (free.sup_edge a b) cov d (fun x y => Nat.add_comm _ _)
  let n := c a b
  have ab : G.Adj a b := Or.inr ((edge_adj a b a b).2 ⟨Or.inl ⟨rfl,rfl⟩,ne⟩)
  apply hc.noTri a b (w n) n ab (bound (left n)) (bound (right n)) rfl
  · rw [kept a _ (left n)]
    simp [d, zeros.1, label]
  · rw [kept b _ (right n)]
    simp [d, zeros.2, label]

end W868.TracePrecolouring

#print axioms W868.TracePrecolouring.covered_of_layers
#print axioms W868.TracePrecolouring.extend
#print axioms W868.TracePrecolouring.universal_iff
