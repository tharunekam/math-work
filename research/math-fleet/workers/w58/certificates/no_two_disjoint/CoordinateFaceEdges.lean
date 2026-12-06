import CoordinateFaceGraph

/-! Square sizes and emptiness are determined by the undirected cube edges,
counted at their endpoint with bit zero. -/

namespace MathFleet.W58.CoordinateFaceGraph

open FaceLocalization SimpleGraph

@[simp] theorem flip_same {I : Type*} [DecidableEq I] (v : Vertex I) (i : I) :
    flip v i i = !(v i) := by simp [flip]

theorem flip_twice {I : Type*} [DecidableEq I] (v : Vertex I) (i : I) :
    flip (flip v i) i = v := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [flip,Function.update_of_ne h]

theorem through_flip {I : Type*} [DecidableEq I] (f : Face I) (v : Vertex I)
    (hv : Through f v) (i : I) (hi : f i = none) : Through f (flip v i) := by
  intro j
  by_cases h : j = i
  · subst j
    exact Or.inl hi
  · simpa [flip,Function.update_of_ne h] using hv j

noncomputable def used {I : Type*} [Fintype I] [DecidableEq I]
    (H : SimpleGraph (Vertex I)) (f : Face I) : Finset (Vertex I × I) := by
  classical
  exact Finset.univ.filter fun t =>
    Through f t.1 ∧ f t.2 = none ∧ t.1 t.2 = false ∧ H.Adj t.1 (flip t.1 t.2)

theorem mem_used {I : Type*} [Fintype I] [DecidableEq I] (H : SimpleGraph (Vertex I))
    (f : Face I) (v : Vertex I) (i : I) :
    (v,i) ∈ used H f ↔ Through f v ∧ f i = none ∧ v i = false ∧ H.Adj v (flip v i) := by
  classical
  simp only [used,Finset.mem_filter,Finset.mem_univ,true_and]

theorem empty_iff_no_used {I : Type*} [Fintype I] [DecidableEq I]
    (H : SimpleGraph (Vertex I)) (f : Face I) : Empty H f ↔ used H f = ∅ := by
  constructor
  · intro hempty
    apply Finset.eq_empty_iff_forall_notMem.mpr
    rintro ⟨v,i⟩ hm
    obtain ⟨hv,hi,_,he⟩ := (mem_used H f v i).mp hm
    exact hempty v hv i hi he
  · intro h v hv i hi he
    have hn (w : Vertex I) : (w,i) ∉ used H f := by simp [h]
    cases hbit : v i with
    | false => exact hn v ((mem_used H f v i).mpr ⟨hv,hi,hbit,he⟩)
    | true =>
      apply hn (flip v i)
      apply (mem_used H f _ _).mpr
      exact ⟨through_flip f v hv i hi,hi,by simp [hbit],by rw [flip_twice]; exact he.symm⟩

noncomputable def Frame.edgeEmbedding {J I : Type*} (p : Frame J I) :
    (Vertex J × J) ↪ (Vertex I × I) where
  toFun q := (p.point q.1,p.axis q.2)
  inj' := by
    intro q r he
    exact Prod.ext (p.point_injective (congrArg Prod.fst he)) (p.axis.injective (congrArg Prod.snd he))

theorem Frame.used {J I : Type*} [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I]
    (p : Frame J I) (H : SimpleGraph (Vertex I)) (f : Face J) :
    (used (p.graph H) f).map p.edgeEmbedding = used H (p.cell f) := by
  ext t
  rcases t with ⟨v,i⟩
  constructor
  · intro h
    obtain ⟨⟨w,j⟩,hw,he⟩ := Finset.mem_map.mp h
    change (p.point w,p.axis j) = (v,i) at he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change p.point w = v at h1
    change p.axis j = i at h2
    subst v
    subst i
    obtain ⟨hwf,hj,hb,ha⟩ := (mem_used (p.graph H) f w j).mp hw
    exact (mem_used H (p.cell f) _ _).mpr ⟨(p.through f w).mpr hwf,(p.cell_axis f j).trans hj,
      (p.point_axis w j).trans hb,by rw [←p.flip]; exact ha⟩
  · intro h
    obtain ⟨hv,hi,hb,ha⟩ := (mem_used H (p.cell f) v i).mp h
    have hax : ∃ j, p.axis j = i := by
      by_contra hn
      rw [p.cell_fixed f hn] at hi
      contradiction
    obtain ⟨j,he⟩ := hax
    subst i
    let w := v ∘ p.axis
    have hw : p.point w = v := p.recover f v hv
    apply Finset.mem_map.mpr
    refine ⟨(w,j),(mem_used (p.graph H) f w j).mpr ⟨(p.through f w).mp (hw.symm ▸ hv),
      (p.cell_axis f j).symm.trans hi,hb,?_⟩,Prod.ext hw rfl⟩
    change H.Adj (p.point w) (p.point (MathFleet.W58.CoordinateFaceGraph.flip w j))
    rwa [p.flip,hw]

def AllowedCount (k : Nat) : Prop := k = 0 ∨ k = 1 ∨ k = 3

def AllowedSquares {I : Type*} [Fintype I] [DecidableEq I] (H : SimpleGraph (Vertex I)) : Prop :=
  ∀ f : Face I, (moving f).card = 2 → AllowedCount (used H f).card

theorem Frame.allowed {J I : Type*} [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I]
    (p : Frame J I) (H : SimpleGraph (Vertex I)) (ha : AllowedSquares H) :
    AllowedSquares (p.graph H) := by
  intro f hf
  have hm : (MathFleet.W58.FaceLocalization.moving (p.cell f)).card = 2 := by rwa [←p.moving,Finset.card_map]
  have h := ha (p.cell f) hm
  rwa [←p.used,Finset.card_map] at h

#print axioms empty_iff_no_used
#print axioms Frame.used
#print axioms Frame.allowed

end MathFleet.W58.CoordinateFaceGraph
