import MatchingNormalization
import ThirteenEdgeCodes
import Mathlib.Data.Finset.Sort

namespace Erdos132.MatchingNormalization

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)
open Erdos132.ScarceColourCover (Plane)
open Erdos132.OddScarceCore (MatchingOn)
open Erdos132.ThirteenMatchings

/-- A sorted representation of the second distance class in a labeling
which already sends every edge of the first colour to a fixed pair. -/
structure SecondColour (f : Vertex ↪ Plane) (t : ℝ) where
  code : Fin 4 ↪o ℕ
  allowed : ∀ k, code k ∈ edges
  apart : ∀ k l, k ≠ l → disjoint (code k) (code l) = true
  realizes : ∀ i j, i ≠ j →
    (dist (f i) (f j)=t ↔ ∃ k, edgeCode (i,j)=code k)

theorem number_second {A : Finset Plane} {u t : ℝ} {f : Vertex ↪ Plane}
    (full : univ.map f=A) (neUT : u≠t)
    (first : ∀ i j : Vertex, i ≠ j → (dist (f i) (f j)=u ↔ edgeCode (i,j) ∈ fixed))
    (matching : MatchingOn A t) (mass : pairMultiplicity A t=4) :
    Nonempty (SecondColour f t) := by
  classical
  obtain ⟨g,inA,pair,cover⟩ := Erdos132.MatchingLabels.number_edges matching mass
  have access (p : Fin 4 × Bool) : ∃ i : Vertex, f i=g p := by
    have mem := inA p
    rw [← full] at mem
    obtain ⟨i,_,eq⟩ := mem_map.mp mem
    exact ⟨i,eq⟩
  choose idx value using access
  have inject : Function.Injective idx := by
    intro p q eq
    exact g.injective ((value p).symm.trans ((congrArg f eq).trans (value q)))
  let raw (k : Fin 4) := vertexCode (idx (k,false)) (idx (k,true))
  have raw_inj : Function.Injective raw := by
    intro k l eq
    rcases (pair_laws _ _ _ _).1.mp eq with ⟨h,_⟩|⟨h,_⟩
    · exact congrArg Prod.fst (inject h)
    · exact congrArg Prod.fst (inject h)
  let C := univ.image raw
  have four : C.card=4 := by rw [show C=univ.image raw from rfl,card_image_of_injective _ raw_inj]; decide
  let s := C.orderIsoOfFin four
  let sorted := C.orderEmbOfFin four
  have entry (k : Fin 4) : ∃ l, raw l = sorted k := by
    obtain ⟨l,_,eq⟩ := mem_image.mp (C.orderEmbOfFin_mem four k)
    exact ⟨l,eq⟩
  have lookup {e : ℕ} : e ∈ C ↔ ∃ k, e=sorted k := by
    constructor
    · intro he
      obtain ⟨k,eq⟩ := s.surjective ⟨e,he⟩
      exact ⟨k,(congrArg Subtype.val eq).symm⟩
    · rintro ⟨k,rfl⟩
      exact C.orderEmbOfFin_mem four k
  have different (k : Fin 4) : idx (k,false) ≠ idx (k,true) := by
    intro eq
    have h := congrArg Prod.snd (inject eq)
    contradiction
  have allowedRaw (k : Fin 4) : raw k ∈ edges := by
    apply Erdos132.ThirteenMatchings.allowed (different k)
    intro fixed_edge
    have h := (first _ _ (different k)).mpr fixed_edge
    rw [value,value] at h
    exact neUT (h.symm.trans (pair k))
  have apartRaw {k l : Fin 4} (ne : k≠l) : disjoint (raw k) (raw l)=true := by
    have diff (b c : Bool) : idx (k,b)≠idx (l,c) := fun eq => ne (congrArg Prod.fst (inject eq))
    exact (pair_laws _ _ _ _).2.mpr ⟨diff _ _,diff _ _,diff _ _,diff _ _⟩
  have fA (i : Vertex) : f i ∈ A := full ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  refine ⟨⟨sorted,?_,?_,?_⟩⟩
  · intro k
    obtain ⟨l,eq⟩ := entry k
    exact eq ▸ allowedRaw l
  · intro k l ne
    obtain ⟨i,hi⟩ := entry k
    obtain ⟨j,hj⟩ := entry l
    rw [← hi,← hj]
    apply apartRaw
    exact fun eq => ne (sorted.injective (hi.symm.trans ((congrArg raw eq).trans hj)))
  · intro i j ne
    rw [← lookup,cover _ (fA i) _ (fA j) (f.injective.ne ne)]
    constructor
    · rintro ⟨k,hk|hk⟩
      · apply mem_image.mpr
        refine ⟨k,mem_univ _,(pair_laws _ _ _ _).1.mpr (Or.inl ⟨?_,?_⟩)⟩
        · exact f.injective ((value _).trans hk.1)
        · exact f.injective ((value _).trans hk.2)
      · apply mem_image.mpr
        refine ⟨k,mem_univ _,(pair_laws _ _ _ _).1.mpr (Or.inr ⟨?_,?_⟩)⟩
        · exact f.injective ((value _).trans hk.1)
        · exact f.injective ((value _).trans hk.2)
    · intro h
      obtain ⟨k,_,eq⟩ := mem_image.mp h
      have translate {p : Fin 4 × Bool} {a : Vertex} (h : idx p=a) : g p=f a :=
        (value p).symm.trans (congrArg f h)
      rcases (pair_laws _ _ _ _).1.mp eq with hk|hk
      · exact ⟨k,Or.inl ⟨translate hk.1,translate hk.2⟩⟩
      · exact ⟨k,Or.inr ⟨translate hk.1,translate hk.2⟩⟩

end Erdos132.MatchingNormalization
#print axioms Erdos132.MatchingNormalization.number_second
