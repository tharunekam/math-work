import GhostPhysical

noncomputable section
open Set
open scoped BigOperators

namespace WastlundGhostOrdinary

open WastlundGhostEdge WastlundGhostDeletion WastlundGhostPhysical

variable {R C : Type*} [DecidableEq R] [DecidableEq C]

lemma rowExists (s : Finset (Option R × C)) (hn : enabled (∅ : Set C) s) (e : s) :
    ∃ r, e.val.1 = some r := by
  rcases e with ⟨⟨o,c⟩,hc⟩
  cases o with
  | none => exact (hn c hc).elim
  | some r => exact ⟨r,rfl⟩

def ordinaryRows (s : Finset (Option R × C)) (hs : Legal s) (hn : enabled (∅ : Set C) s) : s ↪ R :=
  ⟨fun e => (rowExists s hn e).choose, by
    intro p q h
    have he := (rowExists s hn p).choose_spec.trans
      ((congrArg some h).trans (rowExists s hn q).choose_spec.symm)
    have hu : p.val.1 ≠ none := by rw [(rowExists s hn p).choose_spec]; simp
    exact Subtype.ext (hs.row p.property q.property hu he)⟩

theorem ordinaryValues (k : ℕ) (w : R → C → ℝ) (x : C → ℝ) :
    values k (fun e => e.1.elim (x e.2) (fun r => w r e.2)) (enabled (∅ : Set C)) =
      {v | ∃ (r : Fin k ↪ R) (c : Fin k ↪ C), v = ∑ i, w (r i) (c i)} := by
  classical
  ext v
  constructor
  · rintro ⟨s,hs,hn,hE,rfl⟩
    let E : Fin k ≃ ↥s := Fintype.equivOfCardEq (by simpa using hn.symm)
    let r := E.toEmbedding.trans (ordinaryRows s hs hE)
    let c := E.toEmbedding.trans (cols s hs)
    refine ⟨r,c,?_⟩
    have q (j : s) : j.val.1.elim (x j.val.2) (fun row => w row j.val.2) =
        w (ordinaryRows s hs hE j) (cols s hs j) := by
      rw [(rowExists s hE j).choose_spec]
      rfl
    calc
      _ = ∑ j : s, j.val.1.elim (x j.val.2) (fun row => w row j.val.2) :=
        (Finset.sum_attach s (fun e => e.1.elim (x e.2) (fun row => w row e.2))).symm
      _ = ∑ j : s, w (ordinaryRows s hs hE j) (cols s hs j) :=
        Finset.sum_congr rfl (fun j _ => q j)
      _ = _ := (Equiv.sum_comp E (fun j : s => w (ordinaryRows s hs hE j) (cols s hs j))).symm
  · rintro ⟨r,c,rfl⟩
    let lift : Fin k ↪ R ⊕ C := r.trans ⟨Sum.inl,Sum.inl_injective⟩
    have hresp : respects lift c := by
      intro i d e
      cases e
    have hE : enabled (∅ : Set C) (edges lift c) := by
      intro b hb
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hb
      have h₁ := congrArg Prod.fst hi
      change some (r i) = none at h₁
      cases h₁
    refine ⟨edges lift c,edges_legal lift c hresp,by simp [edgesCard],hE,?_⟩
    exact (price lift c w x).symm

theorem ordinaryMinimum (k m n : ℕ) (w : Fin m → Fin n → ℝ) (x : Fin n → ℝ) :
    sInf (values k (fun e => e.1.elim (x e.2) (fun r => w r e.2)) (enabled (∅ : Set (Fin n)))) =
      sInf {v | ∃ (r : Fin k ↪ Fin m) (c : Fin k ↪ Fin n), v = ∑ i, w (r i) (c i)} :=
  congrArg sInf (ordinaryValues k w x)

end WastlundGhostOrdinary
