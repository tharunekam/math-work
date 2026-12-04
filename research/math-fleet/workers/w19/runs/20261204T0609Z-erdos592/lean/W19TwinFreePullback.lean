/- SPDX-License-Identifier: Apache-2.0 -/
import W19WagnerTemplates

/-! Passing induced copies through arbitrary vertex maps. Identifying two
vertices in an adjacency-preserving and reflecting map makes their open
neighborhoods identical, so a twin-free source survives the identification. -/
namespace W19TwinFreePullback
universe u v w
variable {U : Type u} {X : Type v} {V : Type w}

/-- Distinct vertices have distinct open neighborhoods. -/
def TwinFree (H : SimpleGraph U) : Prop :=
  ∀ i j, (∀ k, H.Adj i k ↔ H.Adj j k) → i=j

theorem twinFree_iff (H : SimpleGraph U) :
    TwinFree H ↔ Function.Injective H.neighborSet := by
  constructor
  · intro sep i j eq
    apply sep i j
    intro k
    change k ∈ H.neighborSet i ↔ k ∈ H.neighborSet j
    rw [eq]
  · intro inj i j same
    exact inj (Set.ext (same ·))

theorem strong_injective {H : SimpleGraph U} {G : SimpleGraph V}
    (sep : TwinFree H) (f : U → V)
    (adj : ∀ i j, G.Adj (f i) (f j) ↔ H.Adj i j) : Function.Injective f := by
  intro i j eq
  apply sep i j
  intro k
  rw [←adj,←adj,eq]

/-- Turn a map preserving and reflecting adjacency into an induced embedding. -/
def ofStrong {H : SimpleGraph U} {G : SimpleGraph V}
    (sep : TwinFree H) (f : U → V)
    (adj : ∀ i j, G.Adj (f i) (f j) ↔ H.Adj i j) : H ↪g G where
  toFun := f
  inj' := strong_injective sep f adj
  map_rel_iff' := fun {i j} => adj i j

/-- A copy in a pullback gives a copy in the original graph on its actual
vertex images, even if the indexing function repeats elsewhere. -/
def pullback {H : SimpleGraph U} {G : SimpleGraph V}
    (sep : TwinFree H) (f : X → V) (e : H ↪g G.comap f) : H ↪g G :=
  ofStrong sep (fun i => f (e i)) (fun _ _ => e.map_rel_iff)

@[simp] theorem pullback_apply {H : SimpleGraph U} {G : SimpleGraph V}
    (sep : TwinFree H) (f : X → V) (e : H ↪g G.comap f) (i : U) :
    pullback sep f e i = f (e i) := rfl

theorem pullback_range {H : SimpleGraph U} {G : SimpleGraph V}
    (sep : TwinFree H) (f : X → V) (e : H ↪g G.comap f) :
    Set.range (pullback sep f e) = f '' Set.range e := by
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨e i,⟨i,rfl⟩,rfl⟩
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩

theorem cycle6_twinFree : TwinFree (SimpleGraph.cycleGraph 6) := by
  unfold TwinFree
  decide

theorem wagner_twinFree : TwinFree W19WagnerTemplates.wagner := by
  unfold TwinFree
  decide

def cycle6 {G : SimpleGraph V} (f : X → V)
    (e : SimpleGraph.cycleGraph 6 ↪g G.comap f) : SimpleGraph.cycleGraph 6 ↪g G :=
  pullback cycle6_twinFree f e

@[simp] theorem cycle6_apply {G : SimpleGraph V} (f : X → V)
    (e : SimpleGraph.cycleGraph 6 ↪g G.comap f) (i : Fin 6) :
    cycle6 f e i = f (e i) := rfl

def wagner {G : SimpleGraph V} (f : X → V)
    (e : W19WagnerTemplates.wagner ↪g G.comap f) : W19WagnerTemplates.wagner ↪g G :=
  pullback wagner_twinFree f e

end W19TwinFreePullback
