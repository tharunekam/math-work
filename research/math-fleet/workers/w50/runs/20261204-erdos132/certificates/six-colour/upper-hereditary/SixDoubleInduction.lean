import SixPaletteCompletion

namespace Erdos132.SixHereditary
open Erdos132.PatternRestriction (Colouring Embedding Realizable label restrict_realization)
open Erdos132.PhysicalPrimaryCatalogue (Key)

/-- The second deletion retains the newest vertex and omits the old last vertex. -/
def oppositeIndex {n : ℕ} (i : Fin (n+1)) : Fin (n+2) :=
  Fin.lastCases (Fin.last (n+1)) (fun a : Fin n => a.castSucc.castSucc) i

private theorem opposite_injective {n : ℕ} : Function.Injective (@oppositeIndex n) := by
  intro i
  refine Fin.lastCases ?_ (fun a => ?_) i
  · intro j
    refine Fin.lastCases ?_ (fun b => ?_) j
    · exact fun _ => rfl
    · intro e
      change oppositeIndex (Fin.last n) = oppositeIndex b.castSucc at e
      simp only [oppositeIndex,Fin.lastCases_last,Fin.lastCases_castSucc] at e
      exact ((Fin.castSucc_lt_last b.castSucc).ne' e).elim
  · intro j
    refine Fin.lastCases ?_ (fun b => ?_) j
    · intro e
      change oppositeIndex a.castSucc = oppositeIndex (Fin.last n) at e
      simp only [oppositeIndex,Fin.lastCases_last,Fin.lastCases_castSucc] at e
      exact ((Fin.castSucc_lt_last a.castSucc).ne e).elim
    · intro e
      change oppositeIndex a.castSucc = oppositeIndex b.castSucc at e
      simp only [oppositeIndex,Fin.lastCases_castSucc] at e
      exact Fin.castSucc_inj.mp e

def opposite {n : ℕ} (d : Colouring (n+2) 6) : Colouring (n+1) 6 :=
  fun i j => label d (oppositeIndex i) (oppositeIndex j)

private theorem symmetric_label {n : ℕ} (d : Colouring n 6) (i j : Fin n) :
    label d i j = label d j i := by rw [label,label,min_comm i j,max_comm i j]

private theorem opposite_label {n : ℕ} (d : Colouring (n+2) 6) (i j : Fin (n+1)) :
    label (opposite d) i j = label d (oppositeIndex i) (oppositeIndex j) := by
  rcases le_total i j with le|le
  · change opposite d (min i j) (max i j) = _
    simp only [min_eq_left le,max_eq_right le,opposite]
  · change opposite d (min i j) (max i j) = _
    simpa only [min_eq_right le,max_eq_left le,opposite] using
      symmetric_label d (oppositeIndex j) (oppositeIndex i)

def oppositeEmbedding {n : ℕ} (d : Colouring (n+2) 6) : Embedding (opposite d) d where
  site := ⟨oppositeIndex,opposite_injective⟩
  colour := Function.Embedding.refl _
  edges i j _ := (opposite_label d i j).symm

private noncomputable def permFor {n : ℕ} (f : Fin n ↪ Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective f ⟨f.injective,Finite.surjective_of_injective f.injective⟩

/-- A pair of catalogued parents fixes all but one of the new spoke hues. -/
def joinedRow {n : ℕ} (q : Colouring (n+1) 6) (v : Equiv.Perm (Fin (n+1)))
    (u : Equiv.Perm (Fin 6)) (lastHue : Fin 6) : Fin (n+1) → Fin 6 :=
  Fin.lastCases lastHue (fun i : Fin n => u (label q (v i.castSucc) (v (Fin.last n))))

def compatible {n : ℕ} (c q : Colouring (n+1) 6) (v : Equiv.Perm (Fin (n+1)))
    (u : Equiv.Perm (Fin 6)) : Prop :=
  ∀ i j : Fin n, i≠j →
    label c i.castSucc j.castSucc = u (label q (v i.castSucc) (v j.castSucc))

private theorem old_edge {n : ℕ} (c : Colouring (n+1) 6) (r : Fin (n+1) → Fin 6)
    (i j : Fin n) :
    label (opposite (addRow c r)) i.castSucc j.castSucc = label c i.castSucc j.castSucc := by
  rw [opposite_label]
  simp only [oppositeIndex,Fin.lastCases_castSucc]
  rcases le_total i j with le|le
  · have old : i.castSucc ≤ j.castSucc := le
    have lifted : i.castSucc.castSucc ≤ j.castSucc.castSucc := le
    simp only [label,min_eq_left lifted,max_eq_right lifted,min_eq_left old,max_eq_right old,
      addRow,Fin.lastCases_castSucc]
  · have old : j.castSucc ≤ i.castSucc := le
    have lifted : j.castSucc.castSucc ≤ i.castSucc.castSucc := le
    rw [symmetric_label (addRow c r) i.castSucc.castSucc j.castSucc.castSucc]
    simp only [label,min_eq_left lifted,max_eq_right lifted,min_eq_right old,max_eq_left old,min_eq_left old,max_eq_right old,
      addRow,Fin.lastCases_castSucc]

private theorem new_edge {n : ℕ} (c : Colouring (n+1) 6) (r : Fin (n+1) → Fin 6)
    (i : Fin n) : label (opposite (addRow c r)) i.castSucc (Fin.last n) = r i.castSucc := by
  rw [opposite_label]
  have le := (Fin.castSucc_lt_last i.castSucc).le
  simp only [oppositeIndex,Fin.lastCases_last,Fin.lastCases_castSucc,label,min_eq_left le,
    max_eq_right le,addRow]

theorem recover_join {n : ℕ} (c q : Colouring (n+1) 6) (r : Fin (n+1) → Fin 6)
    (e : Embedding q (opposite (addRow c r))) :
    ∃ v : Equiv.Perm (Fin (n+1)), ∃ u : Equiv.Perm (Fin 6),
      compatible c q v u ∧ r = joinedRow q v u (r (Fin.last n)) := by
  let v := (permFor e.site).symm
  let u := permFor e.colour
  have isom (i j : Fin (n+1)) (ne : i≠j) :
      label (opposite (addRow c r)) i j = u (label q (v i) (v j)) := by
    have lifts (a : Fin (n+1)) : e.site (v a)=a := (permFor e.site).apply_symm_apply a
    have t := e.edges (v i) (v j) (v.injective.ne ne)
    simpa only [lifts] using t
  refine ⟨v,u,?_,?_⟩
  · intro i j ne
    exact (old_edge c r i j).symm.trans (isom i.castSucc j.castSucc
      (fun eqn=>ne (Fin.castSucc_inj.mp eqn)))
  · funext i
    refine Fin.lastCases ?_ (fun a => ?_) i
    · simp [joinedRow]
    · rw [joinedRow,Fin.lastCases_castSucc]
      exact (new_edge c r a).symm.trans (isom a.castSucc (Fin.last n) (Fin.castSucc_lt_last a).ne)

/-- Euclidean hereditary coverage from a checked bank of common-face gluings.
Only site permutations identifying the shared n-point face, palette
permutations agreeing on its labels, and the six last-edge hues can be used. -/
theorem double_step {n : ℕ} {old fresh : List Key} (base : Complete (n+1) old)
    (joins : ∀ k∈old, ∀ q∈old, ∀ bk : 0<k.1 ∧ k.1≤6, ∀ bq : 0<q.1 ∧ q.1≤6,
      ∀ v : Equiv.Perm (Fin (n+1)), ∀ u : Equiv.Perm (Fin 6),
      compatible (Padded (n+1) k bk) (Padded (n+1) q bq) v u →
      ∀ h : Fin 6,
      let d := addRow (Padded (n+1) k bk) (joinedRow (Padded (n+1) q bq) v u h)
      Realizable d → Has fresh d) : Complete (n+2) fresh := by
  apply step base
  intro k hk bk r live
  let c := Padded (n+1) k bk
  let obs := addRow c r
  obtain ⟨q,hq,bq,⟨bridge⟩⟩ := base (opposite obs)
    (restrict_realization (oppositeEmbedding obs) live)
  obtain ⟨v,u,agree,eqn⟩ := recover_join c (Padded (n+1) q bq) r bridge
  let h := r (Fin.last n)
  have eqr : r = joinedRow (Padded (n+1) q bq) v u h := eqn
  have realized : Realizable (addRow c (joinedRow (Padded (n+1) q bq) v u h)) :=
    (congrArg (fun rr => Realizable (addRow c rr)) eqr).mp live
  have accepted := joins k hk q hq bk bq v u agree h realized
  exact (congrArg (fun rr => Has fresh (addRow c rr)) eqr).mpr accepted

end Erdos132.SixHereditary
#print axioms Erdos132.SixHereditary.recover_join
#print axioms Erdos132.SixHereditary.double_step
