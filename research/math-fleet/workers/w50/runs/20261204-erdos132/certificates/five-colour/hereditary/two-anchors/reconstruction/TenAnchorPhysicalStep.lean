import AnchorSortedFace
import PackedChartWitness
import AnchorDeckClosure
import AnchorPhysicalRelabelling
import TenHereditaryCoverage

namespace Erdos132.FiveColourAnchor
open Erdos132.PatternRestriction (Colouring label)
open Erdos132.FiveColourEmbedding (hue)
open Erdos132.FiveHereditary (FramedBy)
open Erdos132.AnchorFields (Fields Agrees readCard deleted erase)

def physicalFields {V : Type} (g : V → V → Fin 5) (v : Frame V) (o : Fin 6 → V) : Fields :=
  ⟨fun i => signature g v (o (Fin.ofNat 6 i)),
   fun i j => digit (palette g v) (g (o (Fin.ofNat 6 i)) (o (Fin.ofNat 6 j)))⟩

def omit (d : Fin 6) (i : Fin 5) : Fin 6 := ⟨erase d.val i.val,Erdos132.AnchorFields.erase_lt i.isLt⟩

private theorem ofNat_omit (d : Fin 6) (i : Fin 5) :
    Fin.ofNat 6 (erase d.val i.val) = omit d i :=
  Fin.ext (Nat.mod_eq_of_lt (Erdos132.AnchorFields.erase_lt i.isLt))

private theorem own_idx (i : Fin 6) : Fin.ofNat 6 i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem deleted_physical_fields {V : Type} {w : Nat} (g : V → V → Fin 5) (v : Frame V)
    (o : Fin 6 → V) (d : Fin 6) (record : Describes w g v (fun i => o (omit d i))) :
    Agrees 5 (readCard w) (deleted (physicalFields g v o) d.val) := by
  constructor
  · intro i hi
    let k : Fin 5 := ⟨i,hi⟩
    change Erdos132.AnchoredDeck.signature w k.val = signature g v (o (Fin.ofNat 6 (erase d.val k.val)))
    rw [ofNat_omit]
    exact record.keys k
  · intro i j ij hj
    let k : Fin 5 := ⟨i,by omega⟩
    let l : Fin 5 := ⟨j,hj⟩
    change Erdos132.AnchoredDeck.edge w k.val l.val = digit (palette g v)
      (g (o (Fin.ofNat 6 (erase d.val k.val))) (o (Fin.ofNat 6 (erase d.val l.val))))
    rw [ofNat_omit,ofNat_omit]
    exact record.rims k l ij

abbrev stored := targetView

/-- Physical ten-site hereditary step from six ordered, genuine nine-point face
records, a checked finite extension table and the target table's actual maps. -/
theorem physical_from_six_faces (old fresh targets : List Nat) (c : Colouring 10 5)
    (v : Frame (Fin 10)) (o : Fin 6 → Fin 10)
    (loc_inj : ∀ {i j}, locate v o i = locate v o j → i=j) (alt : Bool)
    (anchors : shape (label c) v = shapeWord alt)
    (inc : Increasing (label c) v o)
    (oldReads : ∀ w ∈ old, Erdos132.AnchorFields.CanonicalOld w)
    (joins : ∀ a ∈ old, ∀ b ∈ old, Erdos132.AnchoredDeck.prefixCard a = Erdos132.AnchoredDeck.prefixCard b →
      Erdos132.AnchoredDeck.signature a 4 < Erdos132.AnchoredDeck.signature b 4 →
      ∀ h, h<5 → Erdos132.AnchorFields.GoodJoin a b h)
    (closed : Erdos132.AnchorFields.Closed old fresh)
    (faces : ∀ d : Fin 6, ∃ w ∈ old, Describes w (label c) v (fun i => o (omit d i)))
    (maps : ∀ z ∈ fresh, ∃ w ∈ targets,
      Nonempty (Relabelling (label (hue (n:=10) (k:=5) w)) (stored alt z))) : FramedBy targets c := by
  let g := label c
  let f := physicalFields g v o
  have sorted : f.key 4 < f.key 5 := inc 4 5 (by decide)
  have cap : f.hue 4 5 < 5 := digit_bounded _ _
  have allFaces (d : Nat) (hd : d<6) : ∃ w ∈ old, Agrees 5 (readCard w) (deleted f d) := by
    obtain ⟨w,hw,record⟩ := faces ⟨d,hd⟩
    exact ⟨w,hw,deleted_physical_fields g v o ⟨d,hd⟩ record⟩
  obtain ⟨z,hz,data⟩ := Erdos132.AnchorFields.six_from_five old fresh f sorted cap oldReads joins closed allFaces
  obtain ⟨w,hw,⟨repr⟩⟩ := maps z hz
  have sym (a b : Fin 10) : g a b = g b a := by
    simp only [g,label,min_comm a b,max_comm a b]
  have keys (i : Fin 6) : Erdos132.AnchoredDeck.signature z i.val = signature g v (o i) := by
    have h := data.1 i.val i.isLt
    change Erdos132.AnchoredDeck.signature z i.val = signature g v (o (Fin.ofNat 6 i.val)) at h
    simpa only [own_idx] using h
  have ordered_rim (i j : Fin 6) (ij : i.val<j.val) :
      Fin.ofNat 5 (Erdos132.AnchoredDeck.edge z i.val j.val) =
        encodeHue (palette g v) (g (o i) (o j)) := by
    have h := data.2 i.val j.val ij j.isLt
    change Erdos132.AnchoredDeck.edge z i.val j.val =
      digit (palette g v) (g (o (Fin.ofNat 6 i.val)) (o (Fin.ofNat 6 j.val))) at h
    rw [own_idx,own_idx] at h
    exact congrArg (Fin.ofNat 5) h
  -- Unordered exterior labels use the increasing-rank slot of the pair.
  let rim := fun i j : Fin 6 =>
    Fin.ofNat 5 (Erdos132.AnchoredDeck.edge z (min i.val j.val) (max i.val j.val))
  have rims (i j : Fin 6) (ne : i≠j) : rim i j = encodeHue (palette g v) (g (o i) (o j)) := by
    rcases lt_trichotomy i.val j.val with ij|eq|ji
    · simpa only [rim,min_eq_left ij.le,max_eq_right ij.le] using ordered_rim i j ij
    · exact False.elim (ne (Fin.ext eq))
    · simpa only [rim,min_eq_right ji.le,max_eq_left ji.le,sym (o j) (o i)] using ordered_rim j i ji
  exact ⟨w,hw,⟨asPhysicalEmbedding (reconstruct _ g sym v o loc_inj alt _ rim anchors keys rims repr)⟩⟩

end Erdos132.FiveColourAnchor
#print axioms Erdos132.FiveColourAnchor.deleted_physical_fields
#print axioms Erdos132.FiveColourAnchor.physical_from_six_faces
