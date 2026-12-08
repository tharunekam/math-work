import SaturatedStarError

noncomputable section
namespace Erdos132.SaturatedDiameterStar
open Finset

private theorem rank_lower {k n : ℕ} (a : Fin k→Fin n) (h : StrictMono a) (i : Fin k) :
    i.val≤(a i).val := by
  suffices ∀ j (hj:j<k), j≤(a ⟨j,hj⟩).val from this i.val i.isLt
  intro j
  induction j with
  | zero => intro hj; exact Nat.zero_le _
  | succ j ih =>
    intro hj
    have prev : j<k := by omega
    have hp := ih prev
    have hs : (a ⟨j,prev⟩).val<(a ⟨j+1,hj⟩).val := h (show (⟨j,prev⟩:Fin k)<⟨j+1,hj⟩ from Nat.lt_succ_self j)
    omega

private theorem rank_upper {k n e : ℕ} (a : Fin k→Fin n) (h : StrictMono a)
    (cap : n≤k+e) (i : Fin k) : (a i).val≤i.val+e := by
  let b (j : Fin k) := (a j.rev).rev
  have hb : StrictMono b := fun _ _ lt=> Fin.rev_lt_rev.mpr (h (Fin.rev_lt_rev.mpr lt))
  have t := rank_lower b hb i.rev
  change i.rev.val≤(a i.rev.rev).rev.val at t
  rw [Fin.rev_rev] at t
  simp only [Fin.rev] at t
  have a1 := i.isLt
  have a2 := (a i).isLt
  omega

/-- Sorted equal-size subsets of one real palette match with total absolute
discrepancy bounded by its width times the number of unused values per row. -/
theorem subpalette_error {k e : ℕ} (P : Finset ℝ) (cap : P.card≤k+e) (D : ℝ)
    (d0 : 0≤D) (bounds : ∀w∈P,0≤w ∧ w≤D)
    (a b : Fin k→ℝ) (am : StrictMono a) (bm : StrictMono b)
    (ac : ∀i,a i∈P) (bc : ∀i,b i∈P) : (∑i, |a i-b i|)≤e*D := by
  classical
  let E := P.orderIsoOfFin rfl
  let A (i : Fin k) := E.symm ⟨a i,ac i⟩
  let B (i : Fin k) := E.symm ⟨b i,bc i⟩
  have aMono : StrictMono A := fun _ _ h=>E.symm.strictMono (am h)
  have bMono : StrictMono B := fun _ _ h=>E.symm.strictMono (bm h)
  let w (j : ℕ) : ℝ := if hj : j<P.card then (E ⟨j,hj⟩).val else D
  have wb (j) : 0≤w j ∧ w j≤D := by
    dsimp only [w]
    split
    · exact bounds _ (E _).property
    · exact ⟨d0,le_rfl⟩
  have wm : Monotone w := by
    intro i j h
    by_cases hj : j<P.card
    · have hi : i<P.card := h.trans_lt hj
      simp only [w,hi,hj,↓reduceDIte]
      exact E.monotone (show (⟨i,hi⟩:Fin P.card)≤⟨j,hj⟩ from h)
    · simpa only [w,hj,↓reduceDIte] using (wb i).2
  have wa (i : Fin k) : w (A i).val=a i := by
    dsimp only [w]
    rw [dif_pos (A i).isLt]
    exact congrArg Subtype.val (E.apply_symm_apply ⟨a i,ac i⟩)
  have wb' (i : Fin k) : w (B i).val=b i := by
    dsimp only [w]
    rw [dif_pos (B i).isLt]
    exact congrArg Subtype.val (E.apply_symm_apply ⟨b i,bc i⟩)
  let an (i : ℕ) := if hi : i<k then (A ⟨i,hi⟩).val else 0
  let bn (i : ℕ) := if hi : i<k then (B ⟨i,hi⟩).val else 0
  have aa (i : ℕ) (hi : i<k) : an i=(A ⟨i,hi⟩).val := dif_pos hi
  have bb (i : ℕ) (hi : i<k) : bn i=(B ⟨i,hi⟩).val := dif_pos hi
  have err := range_error k e w an bn wm (fun i=>(wb i).1) D (fun i=>(wb i).2)
    (fun i hi=>by rw [aa i hi]; exact rank_lower A aMono ⟨i,hi⟩)
    (fun i hi=>by rw [aa i hi]; exact rank_upper A aMono cap ⟨i,hi⟩)
    (fun i hi=>by rw [bb i hi]; exact rank_lower B bMono ⟨i,hi⟩)
    (fun i hi=>by rw [bb i hi]; exact rank_upper B bMono cap ⟨i,hi⟩)
  rw [←Fin.sum_univ_eq_sum_range] at err
  apply le_trans (le_of_eq ?_) err
  apply sum_congr rfl
  intro i _
  rw [aa i.val i.isLt,bb i.val i.isLt,wa,wb']

/-- Reindex an injective list into strictly increasing order. -/
theorem sorted {k : ℕ} (f : Fin k→ℝ) (fi : Function.Injective f) :
    ∃ e : Fin k ≃ Fin k, StrictMono (fun i=> f (e i)) := by
  classical
  let P := univ.image f
  have sz : P.card=k := by simp [P,card_image_of_injective _ fi]
  let F (i : Fin k) : P := ⟨f i,mem_image.mpr ⟨i,mem_univ i,rfl⟩⟩
  have bij : Function.Bijective F := by
    constructor
    · intro i j h; exact fi (congrArg Subtype.val h)
    · intro p
      obtain ⟨i,_,hit⟩ := mem_image.mp p.property
      exact ⟨i,Subtype.ext hit⟩
  let G := Equiv.ofBijective F bij
  let J := P.orderIsoOfFin sz
  refine ⟨J.toEquiv.trans G.symm,?_⟩
  have eval (i : Fin k) : f ((J.toEquiv.trans G.symm) i)=(J i).val :=
    congrArg Subtype.val (G.apply_symm_apply (J i))
  intro i j lt
  rw [eval,eval]
  exact J.strictMono lt

end Erdos132.SaturatedDiameterStar
#print axioms Erdos132.SaturatedDiameterStar.subpalette_error
