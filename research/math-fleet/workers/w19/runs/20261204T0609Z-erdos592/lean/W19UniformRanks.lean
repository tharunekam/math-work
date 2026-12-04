/-
SPDX-License-Identifier: Apache-2.0
The avoidance and transversal proofs are universe-generalized from the accepted
Erdos591 proof by @aliuyar1234, commit 618a8ba165fb9d0097808c5bf546444d1790f289,
proofs/Erdos591.erdos_591.lean. The cofinal-neighborhood specialization below
targets all countable principal limit exponents, including the mixed family.
-/
import W19PrincipalPartition
import Mathlib.SetTheory.Ordinal.Principal

namespace W19UniformRanks
open Ordinal Set W19PrincipalPartition
open scoped Classical
universe u v

private theorem lexProductType {X Y : Type u} [LinearOrder X] [WellFoundedLT X]
    [LinearOrder Y] [WellFoundedLT Y] : typeLT (X ×ₗ Y) = (typeLT Y) * (typeLT X) := by
  let e : ((· < ·) : (X ×ₗ Y) → _ → Prop) ≃r Prod.Lex ((· < ·) : X → _ → Prop)
      ((· < ·) : Y → _ → Prop) := ⟨ofLex, Iff.rfl⟩
  rw [e.ordinalType_congr, type_prod_lex]

private theorem fit {X Y : Type u} [LinearOrder X] [WellFoundedLT X]
    [LinearOrder Y] [WellFoundedLT Y] (h : typeLT X ≤ typeLT Y) :
    ∃ f : X → Y, StrictMono f := by
  obtain ⟨f⟩ := type_le_iff'.mp h
  exact ⟨f, fun _ _ => f.map_rel_iff.mpr⟩

private theorem monoBound {X Y : Type u} [LinearOrder X] [WellFoundedLT X]
    [LinearOrder Y] [WellFoundedLT Y] {f : X → Y} (hf : StrictMono f) :
    typeLT X ≤ typeLT Y :=
  type_le_iff'.mpr ⟨⟨⟨f, hf.injective⟩, hf.lt_iff_lt⟩⟩

private theorem avoidOne {a : Ordinal.{u}} {X Y : Type u} [LinearOrder X] [WellFoundedLT X]
    [LinearOrder Y] [WellFoundedLT Y] (e : X → Y) (he : StrictMono e)
    (hX : typeLT X = ω ^ a) (s : Set Y) (hs : typeLT s < ω ^ a) :
    ∃ f : X → X, StrictMono f ∧ ∀ x, e (f x) ∉ s := by
  classical
  let col (x : X) : Bool := decide (e x ∈ s)
  obtain ⟨b, hb⟩ := vertexPartition a col hX.ge
  obtain ⟨f, hf⟩ := fit (hX.le.trans hb)
  cases b with
  | false =>
    refine ⟨fun x => (f x).val, fun _ _ h => hf h, fun x => ?_⟩
    simpa [col] using (f x).property
  | true =>
    let g (x : X) : s := ⟨e (f x).val, by simpa [col] using (f x).property⟩
    have hg : StrictMono g := fun _ _ h => he (hf h)
    exact ((not_le_of_gt hs) (hX.ge.trans (monoBound hg))).elim

theorem avoidFinite {a : Ordinal.{u}} {X Y : Type u} {I : Type v} [LinearOrder X] [WellFoundedLT X]
    [LinearOrder Y] [WellFoundedLT Y] (e : X → Y) (he : StrictMono e)
    (hX : typeLT X = ω ^ a) (s : I → Set Y) (hs : ∀ i, typeLT (s i) < ω ^ a)
    (t : Finset I) : ∃ f : X → X, StrictMono f ∧ ∀ x i, i ∈ t → e (f x) ∉ s i := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert i t hi ih =>
    obtain ⟨f, hf, hft⟩ := ih
    obtain ⟨g, hg, hgi⟩ := avoidOne (e ∘ f) (he.comp hf) hX (s i) (hs i)
    refine ⟨f ∘ g, hf.comp hg, fun x j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | h
    · exact hgi x
    · exact hft _ _ h

-- Pick one vertex from each row. Enumerating the rows by natural numbers
-- ensures that each decision has only finitely many earlier vertices to avoid.
theorem independentRows {a : Ordinal.{u}} {X I Y : Type u} [LinearOrder X] [WellFoundedLT X]
    [LinearOrder I] [Countable I] [Nonempty I] [LinearOrder Y] [WellFoundedLT Y]
    (row : I ×ₗ X → Y) (hrow : StrictMono row) (hX : typeLT X = ω ^ a)
    (G : SimpleGraph Y) (small : ∀ y, typeLT (G.neighborSet y) < ω ^ a) :
    ∃ f : I → Y, StrictMono f ∧ ∀ i j, ¬ G.Adj (f i) (f j) := by
  classical
  let := Encodable.ofCountable I
  let atRow (n : ℕ) := (Encodable.decode (α := I) n).getD (Classical.choice ‹Nonempty I›)
  have hx : Nonempty X := (type_ne_zero_iff_nonempty (r := LT.lt)).mp (by rw [hX]; exact opow_ne_zero _ omega0_ne_zero)
  let point (n : ℕ) (x : X) := row (toLex (atRow n,x))
  have step (n : ℕ) (past : ∀ k : ℕ, k < n → X) :
      ∃ x : X, ∀ k (hk : k < n), ¬ G.Adj (point k (past k hk)) (point n x) := by
    let N (k : Fin n) := G.neighborSet (point k.val (past k.val k.isLt))
    have hmono : StrictMono (point n) := fun _ _ h =>
      hrow (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, h⟩))
    obtain ⟨f, _, hf⟩ := avoidFinite (point n) hmono hX N (fun _ => small _) Finset.univ
    exact ⟨f (Classical.choice hx), fun k hk => hf _ ⟨k,hk⟩ (Finset.mem_univ _)⟩
  choose choosePoint good using step
  let pts : ℕ → X := Nat.lt_wfRel.wf.fix choosePoint
  have good' (k n : ℕ) (hk : k < n) : ¬ G.Adj (point k (pts k)) (point n (pts n)) := by
    have eqn : pts n = choosePoint n (fun j _ => pts j) := WellFounded.fix_eq _ _ n
    rw [eqn]
    exact good n (fun j _ => pts j) k hk
  let f (i : I) := row (toLex (i, pts (Encodable.encode i)))
  have hf (i : I) : f i = point (Encodable.encode i) (pts (Encodable.encode i)) := by
    simp [f, point, atRow]
  refine ⟨f, fun _ _ h => hrow (Prod.Lex.lt_iff.mpr (Or.inl h)), ?_⟩
  intro i j hij
  rw [hf i, hf j] at hij
  rcases lt_trichotomy (Encodable.encode i) (Encodable.encode j) with h | h | h
  · exact good' _ _ h hij
  · rw [h] at hij
    exact G.loopless.irrefl _ hij
  · exact good' _ _ h hij.symm

/-- A uniform proper bound on neighborhood order types produces a whole
independent copy at every double omega power with positive inner parameter,
without assuming triangle-freeness. -/
theorem independent_of_uniform {V : Type u} [LinearOrder V] [WellFoundedLT V]
    [Countable V] [Nonempty V] {γ θ : Ordinal.{u}} (hγ : γ ≠ 0)
    (hV : typeLT V = ω ^ (ω ^ γ)) (hθ : θ < ω ^ (ω ^ γ))
    (g : SimpleGraph V) (bound : ∀ v, typeLT (g.neighborSet v) ≤ θ) :
    ∃ I : Set V, g.IsIndepSet I ∧ typeLT I = typeLT V := by
  have lim : Order.IsSuccLimit ((ω : Ordinal.{u}) ^ γ) :=
    isSuccLimit_opow_left isSuccLimit_omega0 hγ
  obtain ⟨κ,hκ,hθκ⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero lim).mp hθ
  let X := ((ω : Ordinal.{u}) ^ κ).ToType
  have hX : typeLT X = (ω : Ordinal.{u}) ^ κ := type_toType _
  have absorb : κ + ω ^ γ = ω ^ γ :=
    (isPrincipal_add_iff_add_left_eq_self.mp (isPrincipal_add_omega0_opow γ)) _ hκ
  have hroom : typeLT (V ×ₗ X) = typeLT V := by
    rw [lexProductType, hX, hV, ← opow_add, absorb]
  obtain ⟨e,he⟩ := fit hroom.le
  obtain ⟨f,hf,hi⟩ := independentRows e he hX g (fun v => (bound v).trans_lt hθκ)
  refine ⟨Set.range f, ?_, le_antisymm (type_set_le _) ?_⟩
  · intro x hx y hy hn
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hy
    exact hi i j
  · let e' (v : V) : Set.range f := ⟨f v,⟨v,rfl⟩⟩
    exact monoBound (f:=e') (fun _ _ h => hf h)

/-- Thus the neighborhoods must have cofinal ranks in any genuine graph
with no independent copy of this entire order type. -/
theorem cofinal_neighborhoods {V : Type u} [LinearOrder V] [WellFoundedLT V]
    [Countable V] [Nonempty V] {γ : Ordinal.{u}} (hγ : γ ≠ 0)
    (hV : typeLT V = ω ^ (ω ^ γ)) (g : SimpleGraph V)
    (noFull : ∀ I : Set V, g.IsIndepSet I → typeLT I ≠ typeLT V)
    (θ : Ordinal.{u}) (hθ : θ < typeLT V) : ∃ v, θ < typeLT (g.neighborSet v) := by
  by_contra! h
  obtain ⟨I,hi,he⟩ := independent_of_uniform hγ hV (hθ.trans_eq hV) g h
  exact noFull I hi he

end W19UniformRanks
