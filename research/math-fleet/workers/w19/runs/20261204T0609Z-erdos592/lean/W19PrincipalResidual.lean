/- SPDX-License-Identifier: Apache-2.0 -/
import W19NeighborhoodFusion
import W19UniformRanks

/-! Full independent block fusion, a single localized obstruction threshold,
and smallness of the low-neighborhood centers on a countable double omega power. -/
namespace W19PrincipalResidual
open Ordinal Set
universe u
variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

def residual (g : SimpleGraph V) (R B : Set V) : Set V :=
  {y | y ∈ R ∧ ∀ x ∈ B, ¬g.Adj x y}

def high (g : SimpleGraph V) (R : Set V) (θ : Ordinal.{u}) : Set V :=
  {v | v ∈ R ∧ θ ≤ typeLT (R ∩ g.neighborSet v : Set V)}

private theorem sub_le {S T : Set V} (h : S ⊆ T) : typeLT S ≤ typeLT T :=
  W19NeighborhoodPruning.monoBound (fun x : S => (⟨x.val,h x.property⟩ : T)) (fun _ _ p => p)

/-- The closed prefixes ending at a surjective enumerator have cofinal
order types. This holds even when the ambient order has a last point. -/
theorem prefixes_cofinal (z : ℕ → V) (onto : Function.Surjective z) (a : Ordinal.{u})
    (h : ∀ n, typeLT (Set.Iic (z n)) ≤ a) : typeLT V ≤ a := by
  by_contra! low
  obtain ⟨v,eq⟩ := typein_surj ((·<·) : V → _ → Prop) low
  obtain ⟨n,rfl⟩ := onto v
  let last : Set.Iic (z n) := ⟨z n,le_rfl⟩
  let before (x : Set.Iio (z n)) : Set.Iio last := ⟨⟨x.val,x.property.le⟩,x.property⟩
  have le := W19NeighborhoodPruning.monoBound before (fun _ _ hlt => hlt)
  rw [type_Iio_lt,type_Iio_lt,eq] at le
  exact (not_lt_of_ge (h n)) (le.trans_lt (typein_lt_type _ last))

theorem fuse_prefixes (z : ℕ → V) (onto : Function.Surjective z) (g : SimpleGraph V)
    (S : Set V) (full : typeLT S = typeLT V)
    (step : ∀ R ⊆ S, typeLT R = typeLT V → ∀ n : ℕ, ∃ B ⊆ R,
      g.IsIndepSet B ∧ typeLT (Set.Iic (z n)) ≤ typeLT B ∧ typeLT (residual g R B) = typeLT V) :
    ∃ I ⊆ S, g.IsIndepSet I ∧ typeLT I = typeLT V := by
  classical
  let Q := {R : Set V // R ⊆ S ∧ typeLT R = typeLT V}
  have next (n : ℕ) (q : Q) := step q.val q.property.1 q.property.2 n
  choose block inside independent mass remaining using next
  let nextQ (n : ℕ) (q : Q) : Q :=
    ⟨residual g q.val (block n q),fun _ hy => q.property.1 hy.1,remaining n q⟩
  let q : ℕ → Q := Nat.rec ⟨S,Set.Subset.rfl,full⟩ nextQ
  let B (n : ℕ) := block n (q n)
  have dec : Antitone (fun n => (q n).val) := antitone_nat_of_succ_le (fun _ _ h => h.1)
  have cross {i j : ℕ} (lt : i < j) {x y : V} (hx : x ∈ B i) (hy : y ∈ B j) :
      ¬g.Adj x y := by
    have hnext : y ∈ (q (i+1)).val := dec lt (inside j (q j) hy)
    exact hnext.2 x hx
  let I := ⋃ n, B n
  refine ⟨I,?_,?_,le_antisymm (type_set_le I) (prefixes_cofinal z onto _ ?_)⟩
  · intro x hx
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact (q n).property.1 (inside n (q n) hn)
  · intro x hx y hy hne
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    rcases lt_trichotomy i j with h|rfl|h
    · exact cross h hi hj
    · exact independent i (q i) hi hj hne
    · exact fun adj => cross h hj hi adj.symm
  · intro n
    exact (mass n (q n)).trans (sub_le (Set.subset_iUnion B n))

theorem localize_prefixes (z : ℕ → V) (onto : Function.Surjective z) (g : SimpleGraph V)
    (S : Set V) (full : typeLT S = typeLT V)
    (noFull : ∀ I ⊆ S, g.IsIndepSet I → typeLT I ≠ typeLT V) :
    ∃ R ⊆ S, typeLT R = typeLT V ∧ ∃ n : ℕ, ∀ B ⊆ R,
      g.IsIndepSet B → typeLT (Set.Iic (z n)) ≤ typeLT B → typeLT (residual g R B) < typeLT V := by
  by_contra! bad
  obtain ⟨I,hI,hi,ht⟩ := fuse_prefixes z onto g S full (by
    intro R hR hr n
    obtain ⟨B,hB,ind,mass,rest⟩ := bad R hR hr n
    exact ⟨B,hB,ind,mass,le_antisymm (type_set_le _) rest⟩)
  exact noFull I hI hi ht

private theorem no_last {γ : Ordinal.{u}} (hV : typeLT V = ω^(ω^γ)) : NoMaxOrder V :=
  isSuccPrelimit_type_lt_iff.mp (hV ▸
    (isSuccLimit_opow_left isSuccLimit_omega0 (opow_ne_zero _ omega0_ne_zero)).isSuccPrelimit)

theorem fuse [Countable V] [Nonempty V] {γ : Ordinal.{u}} (hV : typeLT V = ω^(ω^γ))
    (g : SimpleGraph V) (S : Set V) (full : typeLT S = typeLT V)
    (step : ∀ R ⊆ S, typeLT R = typeLT V → ∀ θ < typeLT V, ∃ B ⊆ R,
      g.IsIndepSet B ∧ θ ≤ typeLT B ∧ typeLT (residual g R B) = typeLT V) :
    ∃ I ⊆ S, g.IsIndepSet I ∧ typeLT I = typeLT V := by
  have : NoMaxOrder V := no_last hV
  obtain ⟨z,onto⟩ := exists_surjective_nat V
  exact fuse_prefixes z onto g S full (fun R hR hr n =>
    step R hR hr _ (W19NeighborhoodPruning.bounded_prefix_small (z n)))

theorem localize [Countable V] [Nonempty V] {γ : Ordinal.{u}} (hV : typeLT V = ω^(ω^γ))
    (g : SimpleGraph V) (S : Set V) (full : typeLT S = typeLT V)
    (noFull : ∀ I ⊆ S, g.IsIndepSet I → typeLT I ≠ typeLT V) :
    ∃ R ⊆ S, typeLT R = typeLT V ∧ ∃ θ < typeLT V, ∀ B ⊆ R,
      g.IsIndepSet B → θ ≤ typeLT B → typeLT (residual g R B) < typeLT V := by
  have : NoMaxOrder V := no_last hV
  obtain ⟨z,onto⟩ := exists_surjective_nat V
  obtain ⟨R,hR,hr,n,stop⟩ := localize_prefixes z onto g S full noFull
  exact ⟨R,hR,hr,_,W19NeighborhoodPruning.bounded_prefix_small (z n),stop⟩

theorem low_small [Countable V] {γ θ : Ordinal.{u}} (nonzero : γ ≠ 0)
    (hV : typeLT V = ω^(ω^γ)) (small : θ < typeLT V) (g : SimpleGraph V) (R : Set V)
    (noFull : ∀ I ⊆ R, g.IsIndepSet I → typeLT I ≠ typeLT V) :
    typeLT (R \ high g R θ : Set V) < typeLT V := by
  classical
  let L := R \ high g R θ
  by_contra! large
  have full : typeLT L = typeLT V := le_antisymm (type_set_le _) large
  have : Nonempty L := (type_ne_zero_iff_nonempty (r := LT.lt)).mp
    (by rw [full,hV]; exact opow_ne_zero _ omega0_ne_zero)
  let e : L ↪o V := OrderEmbedding.subtype (· ∈ L)
  let graph := g.comap e
  have bound (v : L) : typeLT (graph.neighborSet v) ≤ θ := by
    have hlow : ¬θ ≤ typeLT (R ∩ g.neighborSet v.val : Set V) :=
      fun highRank => v.property.2 ⟨v.property.1,highRank⟩
    let toAmbient (x : graph.neighborSet v) : (R ∩ g.neighborSet v.val : Set V) :=
      ⟨x.val.val,x.val.property.1,x.property⟩
    exact (W19NeighborhoodPruning.monoBound toAmbient (fun _ _ p => p)).trans (le_of_not_ge hlow)
  obtain ⟨I,ind,mass⟩ := W19UniformRanks.independent_of_uniform nonzero (full.trans hV)
    (small.trans_eq hV) graph bound
  obtain ⟨hImage,hType⟩ := W19OrdinalCoreNarrow.independent_image_of_comap e g ind
  apply noFull (e '' I) _ hImage (hType.trans (mass.trans full))
  rintro _ ⟨v,_,rfl⟩
  exact v.property.1
end W19PrincipalResidual
