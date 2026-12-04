/- SPDX-License-Identifier: Apache-2.0 -/
import W19NeighborhoodFusion
import W19UniformRanks
import W19OrdinalFrontier
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Order.ULift

/-! Finite joint-neighborhood cofinality at a countable double omega power,
with the source, host and ordinal allowed at every universe level. -/
namespace W19UniverseGuardRanks
open Ordinal Set W19NeighborhoodPruning
universe u v

def common {V : Type u} (g : SimpleGraph V) (S : Set V) {k : ℕ} (c : Fin k → V) :
    Set V := {y | y ∈ S ∧ ∀ t, g.Adj (c t) y}

def Rich {V : Type u} [LinearOrder V] [WellFoundedLT V] (g : SimpleGraph V)
    (S : Set V) (k : ℕ) (a : Ordinal.{u}) : Prop :=
  ∃ c : Fin k ↪ V, (∀ t, c t ∈ S) ∧ a < typeLT (common g S c)

def LawAt (α : Ordinal.{u}) (k : ℕ) : Prop :=
  ∀ {W : Type u} [LinearOrder W] [WellFoundedLT W] (g : SimpleGraph W) (S : Set W),
    α ≤ typeLT S → (∀ I ⊆ S, g.IsIndepSet I → typeLT I ≠ α) →
    ∀ a < α, Rich g S k a

theorem transfer {V : Type u} [LinearOrder V] [WellFoundedLT V] (k : ℕ)
    (core : ∀ g : SimpleGraph V, (∀ I : Set V, g.IsIndepSet I → typeLT I ≠ typeLT V) →
      ∀ a < typeLT V, Rich g univ k a) : LawAt (typeLT V) k := by
  intro W _ _ g S room no a ha
  obtain ⟨f⟩ := type_le_iff'.mp room
  let into : V ↪o S := OrderEmbedding.ofStrictMono f (fun _ _ h => f.map_rel_iff.mpr h)
  let e : V ↪o W := into.trans (OrderEmbedding.subtype (· ∈ S))
  let graph := g.comap e
  have noPull (J : Set V) (ind : graph.IsIndepSet J) : typeLT J ≠ typeLT V := by
    obtain ⟨hi,ht⟩ := W19OrdinalCoreNarrow.independent_image_of_comap e g ind
    intro eq
    apply no (e '' J) _ hi (ht.trans eq)
    rintro _ ⟨x,_,rfl⟩
    exact (into x).property
  obtain ⟨c,_,large⟩ := core graph noPull a ha
  let d := c.trans e.toEmbedding
  let embed (v : common graph univ c) : common g S d := ⟨e v.val,(into v.val).property,
    fun t => v.property.2 t⟩
  exact ⟨d,fun t => (into (c t)).property,
    large.trans_le (W19NeighborhoodPruning.monoBound embed (fun _ _ h => e.strictMono h))⟩

theorem zero (α : Ordinal.{u}) : LawAt α 0 := by
  intro V _ _ g S room _ a ha
  let c : Fin 0 ↪ V := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  let emb (v : S) : common g S c := ⟨v.val,v.property,fun t => t.elim0⟩
  exact ⟨c,fun t => t.elim0,ha.trans_le (room.trans (W19NeighborhoodPruning.monoBound emb
    (fun _ _ h => h)))⟩

theorem separated {V : Type u} [LinearOrder V] [WellFoundedLT V] [Nonempty V]
    {a : Ordinal.{u}} (hV : typeLT V = ω^a) [NoMaxOrder V] (k : ℕ) (previous : LawAt (typeLT V) k)
    (g : SimpleGraph V) (noFull : ∀ I : Set V, g.IsIndepSet I → typeLT I ≠ typeLT V)
    (need : ℕ → Ordinal.{u}) (fits : ∀ i, need i < typeLT V) :
    ∃ c : ℕ → Fin k ↪ V, (∀ t, StrictMono (fun i => c i t)) ∧
      ∀ i, need i ≤ typeLT (common g univ (c i)) := by
  classical
  have total : typeLT (univ : Set V) = ω^a := (OrderIso.Set.univ (α := V)).ordinalType_congr.trans hV
  have pick (i : ℕ) (z : V) :
      ∃ c : Fin k ↪ V, (∀ t, z < c t) ∧ need i ≤ typeLT (common g univ c) := by
    let S := (univ : Set V) \ Set.Iic z
    have full : typeLT S = ω^a := W19NeighborhoodPruning.delete_small hV _ total _
      ((W19NeighborhoodPruning.bounded_prefix_small z).trans_eq hV)
    obtain ⟨c,after,large⟩ := previous g S (hV.le.trans_eq full.symm) (fun I _ => noFull I) _ (fits i)
    let incl (v : common g S c) : common g univ c := ⟨v.val,mem_univ _,v.property.2⟩
    exact ⟨c,fun t => lt_of_not_ge (after t).2,large.le.trans
      (W19NeighborhoodPruning.monoBound incl (fun _ _ h => h))⟩
  choose chooseGuard after cap using pick
  have top (i : ℕ) (z : V) : ∃ b, ∀ t, chooseGuard i z t ≤ b := by
    obtain ⟨b,hb⟩ := (Set.finite_range (chooseGuard i z)).bddAbove
    exact ⟨b,fun t => hb (mem_range_self t)⟩
  choose bound high using top
  let cuts : ℕ → V := Nat.rec (Classical.choice ‹Nonempty V›) bound
  let c (i : ℕ) := chooseGuard i (cuts i)
  refine ⟨c,?_,fun i => cap i (cuts i)⟩
  intro t
  exact strictMono_nat_of_lt_succ (fun i => (high i (cuts i) t).trans_lt (after (i+1) (cuts (i+1)) t))
theorem select {V X : Type u} {I : Type v} [LinearOrder V] [WellFoundedLT V] [LinearOrder X] [WellFoundedLT X]
    [Countable I] [Nonempty I] (k : ℕ) {a : Ordinal.{u}} (hX : typeLT X = ω^a)
    (g : SimpleGraph V) (c : I → Fin k ↪ V) (p : I → X → V) (inc : ∀ i, StrictMono (p i))
    (linked : ∀ i x t, g.Adj (c i t) (p i x))
    (off : ∀ i j x t, p j x ≠ c i t)
    (small : ∀ d : Fin (k+1) ↪ V, typeLT (common g univ d) < ω^a) :
    ∃ f : I → X, ∀ i j, ¬g.Adj (p i (f i)) (p j (f j)) := by
  classical
  let := Encodable.ofCountable I
  let index (n : ℕ) := (Encodable.decode (α := I) n).getD (Classical.choice ‹Nonempty I›)
  have dec (i : I) : index (Encodable.encode i) = i := by simp [index]
  have someX : Nonempty X := (type_ne_zero_iff_nonempty (r := LT.lt)).mp
    (by rw [hX]; exact opow_ne_zero _ omega0_ne_zero)
  let guard (i j : I) (x : X) := Fin.Embedding.cons (c i) (a := p j x)
    (fun ⟨t,eq⟩ => off i j x t eq.symm)
  have next (n : ℕ) (old : ∀ j : ℕ, j<n → X) :
      ∃ x : X, ∀ j (h : j<n), ¬g.Adj (p (index j) (old j h)) (p (index n) x) := by
    let avoids (j : Fin n) := common g univ (guard (index n) (index j.val) (old j.val j.isLt))
    obtain ⟨f,_,miss⟩ := W19UniformRanks.avoidFinite (p (index n)) (inc _) hX avoids
      (fun _ => small _) Finset.univ
    let x := f (Classical.choice someX)
    refine ⟨x,fun j h adj => ?_⟩
    apply miss _ ⟨j,h⟩ (Finset.mem_univ _)
    exact ⟨mem_univ _,fun t => Fin.cases adj (fun t => linked (index n) x t) t⟩
  choose pick works using next
  let chosen : ℕ → X := Nat.lt_wfRel.wf.fix pick
  have cut {i j : ℕ} (h : i<j) :
      ¬g.Adj (p (index i) (chosen i)) (p (index j) (chosen j)) := by
    have eq : chosen j = pick j (fun i _ => chosen i) := WellFounded.fix_eq _ _ j
    rw [eq]
    exact works j (fun t _ => chosen t) i h
  have all (i j : ℕ) : ¬g.Adj (p (index i) (chosen i)) (p (index j) (chosen j)) := by
    rcases lt_trichotomy i j with h|rfl|h
    · exact cut h
    · exact g.loopless.irrefl _
    · exact fun adj => cut h adj.symm
  refine ⟨fun i => chosen (Encodable.encode i),fun i j => ?_⟩
  simpa only [dec] using all (Encodable.encode i) (Encodable.encode j)
theorem successor {V : Type u} [LinearOrder V] [WellFoundedLT V] [Countable V] [Nonempty V]
    {γ : Ordinal.{u}} (nonzero : γ ≠ 0) (hV : typeLT V = ω^(ω^γ))
    (k : ℕ) (previous : LawAt (typeLT V) k) : LawAt (typeLT V) (k+1) := by
  classical
  apply transfer
  intro g no θ small
  by_contra stop
  have bound (d : Fin (k+1) ↪ V) : typeLT (common g univ d) ≤ θ :=
    le_of_not_gt (fun high => stop ⟨d,fun _ => mem_univ _,high⟩)
  have lim : Order.IsSuccLimit ((ω : Ordinal.{u})^γ) :=
    isSuccLimit_opow_left isSuccLimit_omega0 nonzero
  have wide : ω < typeLT V := by
    rw [hV]
    simpa only [opow_one] using
      ((isNormal_opow one_lt_omega0).strictMono (one_lt_opow.mpr ⟨one_lt_omega0,nonzero⟩))
  obtain ⟨κ,hκ,big⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero lim).mp
    ((max_lt small wide).trans_eq hV)
  let X := ((ω : Ordinal.{u})^κ).ToType
  have hX : typeLT X = ω^κ := type_toType _
  let : NoMaxOrder V := isSuccPrelimit_type_lt_iff.mp (hV ▸
    (isSuccLimit_opow_left isSuccLimit_omega0 (opow_ne_zero _ omega0_ne_zero)).isSuccPrelimit)
  obtain ⟨z,surj⟩ := exists_surjective_nat V
  let A (n : ℕ) := Set.Iic (z n)
  let need (n : ℕ) := (ω : Ordinal.{u})^κ * typeLT (A n)
  have fits (n : ℕ) : need n < typeLT V := by
    apply lt_of_lt_of_eq _ hV.symm
    exact isPrincipal_mul_omega0_opow_opow γ ((isNormal_opow one_lt_omega0).strictMono hκ)
      ((bounded_prefix_small _).trans_eq hV)
  obtain ⟨c,asc,large⟩ := separated hV k previous g no need fits
  let C (t : Fin k) := range (fun n => c n t)
  have thin (t : Fin k) : typeLT (C t) = ω := by
    let liftIndex (n : ULift.{u} ℕ) : C t := ⟨c n.down t,mem_range_self n.down⟩
    have increasing : StrictMono liftIndex := fun _ _ h => asc t h
    have onto : Function.Surjective liftIndex := by
      rintro ⟨_,n,rfl⟩
      exact ⟨ULift.up n,rfl⟩
    rw [← (increasing.orderIsoOfSurjective liftIndex onto).ordinalType_congr]
    change Ordinal.type (ULift.down ⁻¹'o ((· < ·) : ℕ → ℕ → Prop)) = _
    rw [Ordinal.type_ulift, Ordinal.type_nat_lt, Ordinal.lift_omega0]
  have place (n : ℕ) : ∃ e : (A n) ×ₗ X → V, StrictMono e ∧ ∀ p t, g.Adj (c n t) (e p) := by
    let P := (A n) ×ₗ X
    let a : ((·<·) : P → P → Prop) ≃r
      Prod.Lex ((·<·) : A n → _ → Prop) ((·<·) : X → _ → Prop) := ⟨ofLex,Iff.rfl⟩
    have order : typeLT P = need n := by rw [a.ordinalType_congr,type_prod_lex,hX]
    obtain ⟨e⟩ := type_le_iff'.mp (order.le.trans (large n))
    exact ⟨fun p => (e p).val,fun _ _ h => e.map_rel_iff.mpr h,fun p => (e p).property.2⟩
  choose e mono linked using place
  let J := Σ n : ℕ, A n
  have : Nonempty J := ⟨⟨0,⟨z 0,le_rfl⟩⟩⟩
  let p (j : J) (x : X) := e j.1 (toLex (j.2,x))
  have inc (j : J) : StrictMono (p j) := fun _ _ h =>
    mono _ (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl,h⟩))
  have trim (j : J) : ∃ s : X → X, StrictMono s ∧ ∀ x t, p j (s x) ∉ C t := by
    obtain ⟨s,hs,out⟩ := W19UniformRanks.avoidFinite (p j) (inc j) hX C
      (fun t => (thin t).trans_lt ((le_max_right _ _).trans_lt big)) Finset.univ
    exact ⟨s,hs,fun x t => out x t (Finset.mem_univ _)⟩
  choose s hs off using trim
  let point (j : J) (x : X) := p j (s j x)
  obtain ⟨f,hf⟩ := select k hX g (fun j : J => c j.1) point
    (fun j => (inc j).comp (hs j)) (fun j x => linked j.1 _)
    (fun i j x t eq => off j x t ⟨i.1,eq.symm⟩)
    (fun d => (bound d).trans_lt ((le_max_left _ _).trans_lt big))
  let I := range (fun j : J => point j (f j))
  apply no I _ (le_antisymm (type_set_le _) ?_)
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact hf i j
  · by_contra! low
    obtain ⟨w,eq⟩ := typein_surj ((·<·) : V → _ → Prop) low
    obtain ⟨v,gt⟩ := exists_gt w
    obtain ⟨n,eqn⟩ := surj v
    let embed (x : Set.Iio v) : I :=
      let i : J := ⟨n,x.val,by simpa only [A,eqn,Set.mem_Iic] using x.property.le⟩
      ⟨point i (f i),i,rfl⟩
    have increasing : StrictMono embed := fun _ _ h => mono n (Prod.Lex.lt_iff.mpr (Or.inl h))
    have mass := monoBound embed increasing
    rw [Ordinal.type_Iio_lt,←eq] at mass
    exact (not_le_of_gt ((typein_lt_typein _).mpr gt)) mass

/-- The same countable source and exponent work for all finite arities,
all proper ordinal thresholds and every larger well-ordered host. -/
theorem all_arities {V : Type u} [LinearOrder V] [WellFoundedLT V] [Countable V] [Nonempty V]
    {γ : Ordinal.{u}} (nonzero : γ ≠ 0) (hV : typeLT V = ω^(ω^γ)) (k : ℕ) :
    LawAt (typeLT V) k := by
  induction k with
  | zero => exact zero _
  | succ k ih => exact successor nonzero hV k ih

/-- Canonical ordinal version with the cardinal countability hypothesis of
Erdős 592. All quantifiers over graphs and suborders are internal to LawAt. -/
theorem countable_exponent (γ : Ordinal.{u}) (count : γ.card ≤ Cardinal.aleph0) (nonzero : γ ≠ 0)
    (k : ℕ) : LawAt ((ω : Ordinal.{u})^(ω^γ)) k := by
  let α := (ω : Ordinal.{u})^(ω^γ)
  have small : α.card ≤ Cardinal.aleph0 := (W19OrdinalFrontier.countable_omega_power_iff _).mpr
    ((W19OrdinalFrontier.countable_omega_power_iff _).mpr count)
  have : Countable α.ToType := Cardinal.mk_le_aleph0_iff.mp (by simpa using small)
  have : Nonempty α.ToType := (type_ne_zero_iff_nonempty (r := LT.lt)).mp
    (by rw [type_toType]; exact opow_ne_zero _ omega0_ne_zero)
  have law : LawAt (typeLT α.ToType) k := all_arities nonzero (type_toType α) k
  intro W _ _ g S room no a ha
  exact law g S ((type_toType α).le.trans room)
    (fun I hI ind eq => no I hI ind (eq.trans (type_toType α))) a (ha.trans_eq (type_toType α).symm)

end W19UniverseGuardRanks
