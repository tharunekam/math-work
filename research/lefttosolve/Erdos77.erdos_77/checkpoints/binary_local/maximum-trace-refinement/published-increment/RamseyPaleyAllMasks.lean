prelude
import RamseyPaleyRimLists
import Init.Data.List.Nat.Pairwise

namespace Erdos77PaleyAllMasks

open Erdos77PaleyBase Erdos77PaleyCompression Erdos77PaleyQuotient
open Erdos77PaleyRimLists Erdos77PaleyPatternUnion Erdos77PaleyPerfectHash

def rim {s} (p : Pattern s) := (List.finRange s).filter (fun i => p i == 0)
def pairs {s} (p : Pattern s) := (rim p).length/2

private def offset {t} : Fin t ⊕ Fin t → Nat
  | .inl j => j.val
  | .inr j => t+j.val

private theorem offset_inj (t) : Function.Injective (@offset t) := by
  intro a b h
  cases a with
  | inl i =>
    cases b with
    | inl j => exact congrArg Sum.inl (Fin.ext h)
    | inr j => simp [offset] at h; omega
  | inr i =>
    cases b with
    | inl j => simp [offset] at h; omega
    | inr j => apply congrArg Sum.inr; apply Fin.ext; simpa [offset] using h

private theorem fits {s} (p : Pattern s) (c : Fin (pairs p) ⊕ Fin (pairs p)) :
    offset c < (rim p).length := by
  cases c with
  | inl j => have h := j.isLt; dsimp [pairs] at h; simp [offset]; omega
  | inr j => have h := j.isLt; dsimp [pairs] at h; simp [offset,pairs]; omega

private def place {s} (p : Pattern s) (c : Fin (pairs p) ⊕ Fin (pairs p)) : Fin s :=
  (rim p)[offset c]'(fits p c)

private theorem place_inj {s} (p : Pattern s) : Function.Injective (place p) := by
  intro a b h
  exact offset_inj _ ((List.getElem_inj ((List.nodup_finRange s).filter _)).mp h)

private theorem place_active {s} (p : Pattern s) (c) : p (place p c)=0 := by
  have h : place p c ∈ rim p := List.getElem_mem (fits p c)
  exact beq_iff_eq.mp (List.mem_filter.mp h).2

private noncomputable def extract {s} (p : Pattern s) (i : Fin s) :
    Option (Fin (pairs p) ⊕ Fin (pairs p)) := by
  classical
  exact if h : ∃ c, place p c=i then some (Classical.choose h) else none

private theorem extract_place {s} (p : Pattern s) (c) : extract p (place p c)=some c := by
  classical
  have ex : ∃ u, place p u=place p c := ⟨c,rfl⟩
  exact (dif_pos ex).trans (congrArg some (place_inj p (Classical.choose_spec ex)))

private theorem extract_active {s} (p : Pattern s) (i) (c)
    (h : extract p i=some c) : p i=0 := by
  classical
  by_cases ex : ∃ u, place p u=i
  · obtain ⟨u,rfl⟩ := ex
    exact place_active p u
  · simp [extract,ex] at h

private def filler (b : Fin 3) : Fin 7 := if b=0 then 0 else if b=1 then 5 else 6
private theorem filler_tag : ∀ b : Fin 3, mark (filler b)=b := by decide +kernel
private def rimLetter (a : Fin 5) : Fin 7 := ⟨a.val,by omega⟩
private theorem rim_tag : ∀ a : Fin 5, mark (rimLetter a)=0 := by decide +kernel

private noncomputable def extend {s} (p : Pattern s) {m}
    (H : Fin m → Fin (pairs p) → Fin 5) (x : Message m (pairs p)) (i : Fin s) : Fin 7 :=
  match extract p i with
  | some u => rimLetter (encode H x u)
  | none => filler (p i)

private theorem at_place {s} (p : Pattern s) {m}
    (H : Fin m → Fin (pairs p) → Fin 5) (x : Message m (pairs p)) (c) :
    extend p H x (place p c)=rimLetter (encode H x c) := by
  simp [extend,extract_place]

/-- Combine independent four-list rim codes over every isolate pattern, with no
loss in the list bound. The encoder uses actual vertices of the fixed graph. -/
theorem all_masks {s : Nat} (m : Pattern s → Nat)
    (H : (p : Pattern s) → Fin (m p) → Fin (pairs p) → Fin 5)
    (perfect : ∀ p, FivePerfect (H p)) (inj : ∀ p, Function.Injective (encode (H p))) :
    ∃ W : ((p : Pattern s) × Message (m p) (pairs p)) → Fin s → Nat,
      Function.Injective W ∧ (∀ x i, W x i∈outside) ∧
      ∀ I : Fin s → Fin 10, ∀ f : Fin 5 → _, Function.Injective f →
        ¬ (∀ a i, old (I i) (W (f a) i)) := by
  have tags (p : Pattern s) (x : Message (m p) (pairs p)) (i : Fin s) :
      mark (extend p (H p) x i)=p i := by
    cases h : extract p i with
    | none => simpa only [extend,h] using filler_tag (p i)
    | some c => simpa only [extend,h,extract_active p i c h] using rim_tag (encode (H p) x c)
  have each (p : Pattern s) : Function.Injective (extend p (H p)) := by
    intro x y eq
    apply inj p
    funext c
    have h := congrFun eq (place p c)
    rw [at_place,at_place] at h
    exact Fin.ext (congrArg (fun b : Fin 7 => b.val) h)
  have boxes (p : Pattern s) : bounded (K:=4) (extend p (H p)) := by
    intro I f hf box
    apply rim_four (H p) (perfect p) (fun c => I (place p c)) f hf
    intro a c
    have h := box a (place p c)
    rw [at_place] at h
    exact h
  have full := assemble _ (fun p => extend p (H p)) tags each boxes
  let E := fun z : (p : Pattern s) × Message (m p) (pairs p) => extend z.1 (H z.1) z.2
  refine ⟨fun z i => point (E z i).val,?_,fun z i => (valid_section _).1,?_⟩
  · intro x y h
    apply full.1
    funext i
    apply Fin.ext
    exact (valid_section (E x i)).2.symm.trans
      ((congrArg project (congrFun h i)).trans (valid_section (E y i)).2)
  · intro I f hf box
    apply full.2 (fun i => smallCover (I i)) f hf
    intro a i
    exact cover_section _ _ (box a i)

end Erdos77PaleyAllMasks

#print axioms Erdos77PaleyAllMasks.all_masks
