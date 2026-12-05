import CanonicalGeometry
import RootedEmbedding

namespace Erdos132.Coverage.CanonicalInduction
open Erdos132.PatternRestriction
open CanonicalScope CanonicalInterval CanonicalGeometry Catalogue

abbrev Known (n lower upper : Nat) :=
  ∀ d : Colouring n 4, Realizable d → ∃ i : Id, lower ≤ i.val ∧ i.val ≤ upper ∧
    sites i = n ∧ Nonempty (Embedding (packed n (codes i)) d)

private noncomputable def permutation {n : Nat} (e : Fin n ↪ Fin n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective e (Finite.injective_iff_bijective.mp e.injective)

private def oldSites (n : Nat) : Fin n ↪ Fin (n+1) :=
  ⟨Fin.castSucc, fun _ _ h => Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) h)⟩

private def initial {n : Nat} (d : Colouring (n+1) 4) : Colouring n 4 :=
  fun a b => d a.castSucc b.castSucc

private theorem initialLabel {n : Nat} (d : Colouring (n+1) 4) (a b : Fin n) :
    label (initial d) a b = label d a.castSucc b.castSucc := by
  by_cases h : a ≤ b
  · have h' : a.castSucc ≤ b.castSucc := h
    simp only [label, initial, min_eq_left h,max_eq_right h,min_eq_left h',max_eq_right h']
  · have h' := (lt_of_not_ge h).le
    have h'' : b.castSucc ≤ a.castSucc := h'
    simp only [label, initial, min_eq_right h',max_eq_left h',min_eq_right h'',max_eq_left h'']

private def prefixEmbedding {n : Nat} (d : Colouring (n+1) 4) : Embedding (initial d) d :=
  ⟨oldSites n, Function.Embedding.refl _, fun a b _ => (initialLabel d a b).symm⟩

/-- Extend a classified initial segment by a real point. Every five-old-plus-new mask
used by the finite certificate is valid on the same realization. -/
theorem advance {n a b c e : Nat} (known : Known n a b) (six : SixMasks)
    (rows : Range (fun i => Step n (codes i) c e) a b) : Known (n+1) c e := by
  intro d realized
  obtain ⟨i,lo,hi,_,⟨emb⟩⟩ := known (initial d) (restrict_realization (prefixEmbedding d) realized)
  let v := permutation emb.site
  let u := permutation emb.colour
  have onParent (x y : Fin n) (ne : x ≠ y) :
      label d (v x).castSucc (v y).castSucc = u (label (packed n (codes i)) x y) := by
    rw [← initialLabel]
    exact emb.edges x y ne
  obtain ⟨row,⟨lifted⟩⟩ := extend_parent (packed n (codes i)) d v u onParent
  let f : Fin n → Fin 4 := fun x => digit row.val x.val
  have actual : Realizable (addRow (packed n (codes i)) f) := restrict_realization lifted realized
  obtain ⟨j,w,low,high,size,word⟩ := rows i lo hi f (safe f actual six)
  have result := rootedEmbedding word
  have same : (fun x : Fin n => digit (encodeRow n f) x.val) = f := funext (digit_encodeRow n f)
  rw [same] at result
  exact ⟨j,low,high,size,⟨lifted.comp result⟩⟩

/-- The single seven-site failed representative may satisfy the six-site tests. Its own
checked geometric obstruction removes it before the seven-to-eight step. -/
theorem seven_known (h : Known 7 5470 5506) (reject : ¬ Realizable (packed 7 (codes (5470 : Id)))) :
    Known 7 5471 5506 := by
  intro d actual
  obtain ⟨i,lo,hi,size,⟨emb⟩⟩ := h d actual
  by_cases first : i.val = 5470
  · have same : i = (5470 : Id) := Fin.ext first
    subst i
    exact (reject (restrict_realization emb actual)).elim
  · exact ⟨i,by omega,hi,size,⟨emb⟩⟩

theorem nine_known (roots : RetainedSix)
    (exclude : ¬ Realizable (packed 7 (codes (5470 : Id)))) (models : Range Model 5359 5469)
    (sixRows : Range (fun i => Step 6 (codes i) 5470 5506) 5359 5469)
    (sevenRows : Range (fun i => Step 7 (codes i) 5507 5520) 5471 5506)
    (eightRows : Range (fun i => Step 8 (codes i) 5521 5524) 5507 5520) :
    Known 9 5521 5524 := by
  have six := six_masks roots models
  have seven := seven_known (advance roots six sixRows) exclude
  have eight := advance seven six sevenRows
  exact advance eight six eightRows

end Erdos132.Coverage.CanonicalInduction
#print axioms Erdos132.Coverage.CanonicalInduction.advance
#print axioms Erdos132.Coverage.CanonicalInduction.nine_known
