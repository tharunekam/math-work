import GhostStatistic

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace WastlundGhostRelabel
open WastlundGhostDeletion WastlundGhostStatistic WastlundGhostEdge

variable {R C : Type*} [Fintype R] [Fintype C]

def edge (e : C ≃ C) : (Option R × C) ≃ (Option R × C) := (Equiv.refl _).prodCongr e

def changeSupport (e : C ≃ C) : Finset (Option R × C) ≃ Finset (Option R × C) :=
  (edge e).finsetCongr

theorem transportPrice (e : C ≃ C) (w : R → C → ℝ) (x : C → ℝ) (s : Finset (Edge R C)) :
    amount (fun r c => w r (e.symm c)) (fun c => x (e.symm c)) (changeSupport e s) =
      amount w x s := by
  classical
  unfold amount
  change (∑ a ∈ s.map (edge e).toEmbedding, _) = _
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  rintro ⟨o,c⟩ _
  cases o <;> simp [edge]

theorem transportLegal [DecidableEq R] [DecidableEq C] (e : C ≃ C) (s : Finset (Edge R C))
    (hs : Legal s) : Legal (changeSupport e s) := by
  classical
  constructor
  · intro a b ha hb hc
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hb
    exact congrArg (edge e) (hs.col hv hu (e.injective hc))
  · intro a b ha hb hn hr
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hb
    exact congrArg (edge e) (hs.row hv hu hn hr)

theorem transportGhosts (e : C ≃ C) (s : Finset (Edge R C)) :
    ghostColumns (changeSupport e s) = (ghostColumns s).map e.toEmbedding := by
  classical
  ext j
  change j ∈ ghostColumns (s.map (edge e).toEmbedding) ↔ _
  simp only [ghostColumns,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map_equiv]
  rfl

theorem transportBest (e : C ≃ C) (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ)
    (s : Finset (Edge R C)) :
    best (changeSupport e '' F) (fun r c => w r (e.symm c)) (fun c => x (e.symm c))
      (changeSupport e s) ↔ best F w x s := by
  constructor
  · rintro ⟨⟨a,ha,he⟩,hmin⟩
    have eq := (changeSupport e).injective he
    refine ⟨eq ▸ ha,fun t ht => ?_⟩
    simpa only [transportPrice] using hmin (changeSupport e t) ⟨t,ht,rfl⟩
  · rintro ⟨hs,hmin⟩
    refine ⟨⟨s,hs,rfl⟩,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    simpa only [transportPrice] using hmin t ht

theorem transportUnique (e : C ≃ C) (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ)
    (s : Finset (Edge R C)) :
    uniqueBest (changeSupport e '' F) (fun r c => w r (e.symm c)) (fun c => x (e.symm c))
      (changeSupport e s) ↔ uniqueBest F w x s := by
  constructor
  · rintro ⟨hs,hu⟩
    refine ⟨(transportBest e F w x s).mp hs,fun t ht => ?_⟩
    exact (changeSupport e).injective (hu _ ((transportBest e F w x t).mpr ht))
  · rintro ⟨hs,hu⟩
    refine ⟨(transportBest e F w x s).mpr hs,fun t ht => ?_⟩
    obtain ⟨a,rfl⟩ := (changeSupport e).surjective t
    exact congrArg (changeSupport e) (hu a ((transportBest e F w x a).mp ht))

theorem transportRecorded (e : C ≃ C) (F : Set (Finset (Edge R C))) (w : R → C → ℝ) (x : C → ℝ)
    (z : ℂ) (d : ℕ) :
    recorded (changeSupport e '' F) (fun r c => w r (e.symm c)) (fun c => x (e.symm c)) z d =
      recorded F w x z d := by
  classical
  unfold recorded
  rw [← (changeSupport e).sum_comp]
  simp only [transportUnique,transportGhosts,Finset.card_map,transportPrice]

end WastlundGhostRelabel
