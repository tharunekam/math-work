import ThreeSpokeNineHistogram

namespace Erdos132.ThreeSpokeSixSlots
open Finset Erdos132.PlanarGram Erdos132.QuadraticPalette Erdos132.ThreeSpokeProfiles
open OMA.S_erdos_132 (pairMultiplicity)

/-- A statement on the actual union of three anchors and six outsiders;
no list of profiles, decoding function or labelled graph is an input. -/
theorem canonical_physical_histogram (Y : Finset Plane) (six : Y.card=6)
    (pin : Fin 3→Plane) (pin_inj : Function.Injective pin) (absent : ∀i,pin i∉Y)
    {s : ℝ} (pos : 0<s) {h : Shape} {q : Bool}
    (F : Pins s h q (pin 0) (pin 1) (pin 2))
    (spokes : ∀x∈Y,∃p:Code,Spoke s q (pin 0) (pin 1) (pin 2) x p)
    (pairs : ∀x∈Y,∀y∈Y,x≠y→∃d∈five q,lengthSq s x y=ev d) :
    (five q).map (fun d=>pairMultiplicity (((univ : Finset (Fin 3)).image pin) ∪ Y)
      (Real.sqrt (ev d/s))) ∈ publishedRows q := by
  classical
  choose f spec using (fun x : Y=>spokes x x.property)
  have inj : Function.Injective f := by
    intro x y eq
    by_contra ne
    obtain ⟨d,mem,sq⟩ := pairs _ x.property _ y.property (fun w=>ne (Subtype.ext w))
    have no := slot_check h q (f x) (f y) (Spoke.valid F (spec x)) (Spoke.valid F (spec y))
      (Spoke.compatible F (spec x) (spec y) mem sq)
    exact no (congrArg (bucket h q) eq)
  let T := (univ : Finset Y).image f
  have tc : T.card=6 := by
    rw [show T.card=(univ : Finset Y).card from card_image_of_injective _ inj]
    simpa only [card_univ,Fintype.card_coe] using six
  let decode (p : Code) : Plane :=
    if hp : ∃y:Y,f y=p then (Classical.choose hp).val else pin 0
  have left (y : Y) : decode (f y)=y.val := by
    have ex : ∃z:Y,f z=f y := ⟨y,rfl⟩
    simp only [decode,dif_pos ex]
    exact congrArg Subtype.val (inj (Classical.choose_spec ex))
  have pre {p : Code} (hp : p∈T) : ∃y:Y,f y=p := by
    obtain ⟨y,_,eq⟩ := mem_image.mp hp
    exact ⟨y,eq⟩
  have seen {p : Code} (hp : p∈T) : decode p∈Y := by
    obtain ⟨y,rfl⟩ := pre hp
    rw [left]
    exact y.property
  have decode_inj {p z : Code} (hp : p∈T) (hz : z∈T) (eq : decode p=decode z) : p=z := by
    obtain ⟨x,rfl⟩ := pre hp
    obtain ⟨y,rfl⟩ := pre hz
    rw [left,left] at eq
    exact congrArg f (Subtype.ext eq)
  let loc : Node→Plane := Sum.elim pin decode
  have inr {p : Code} (mem : (Sum.inr p : Node)∈nodes T) : p∈T := by simpa [nodes] using mem
  have locinj : Set.InjOn loc ↑(nodes T) := by
    intro u hu v hv eq
    cases u with
    | inl i =>
      cases v with
      | inl j => exact congrArg Sum.inl (pin_inj eq)
      | inr z => exact (absent i (by have hh := seen (inr hv); change pin i=decode z at eq; simpa only [eq] using hh)).elim
    | inr p =>
      cases v with
      | inl j => exact (absent j (by have hh := seen (inr hu); change decode p=pin j at eq; simpa only [←eq] using hh)).elim
      | inr z => exact congrArg Sum.inr (decode_inj (inr hu) (inr hv) eq)
  have actual : (nodes T).image loc=((univ : Finset (Fin 3)).image pin) ∪ Y := by
    ext x
    constructor
    · intro hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      cases v with
      | inl i => exact mem_union_left _ (mem_image_of_mem pin (mem_univ i))
      | inr p => exact mem_union_right _ (seen (inr hv))
    · intro hx
      rcases mem_union.mp hx with hp|hy
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
        exact mem_image.mpr ⟨.inl i,mem_union_left _ (mem_image_of_mem _ hi),rfl⟩
      · let y : Y := ⟨x,hy⟩
        have mem : f y∈T := mem_image_of_mem f (mem_univ y)
        exact mem_image.mpr ⟨.inr (f y),mem_union_right _ (mem_image_of_mem _ mem),left y⟩
  have allSpoke (p : Code) (hp : p∈T) :
      Spoke s q (loc (.inl 0)) (loc (.inl 1)) (loc (.inl 2)) (loc (.inr p)) p := by
    obtain ⟨y,rfl⟩ := pre hp
    change Spoke s q (pin 0) (pin 1) (pin 2) (decode (f y)) (f y)
    rw [left]
    exact spec y
  have allPairs (p : Code) (hp : p∈T) (z : Code) (hz : z∈T) (ne : p≠z) :
      ∃d∈five q,lengthSq s (loc (.inr p)) (loc (.inr z))=ev d :=
    pairs _ (seen hp) _ (seen hz) (fun eq=>ne (decode_inj hp hz eq))
  have row := canonical_nine_histogram T tc pos loc locinj F allSpoke allPairs
  rwa [actual] at row

#print axioms canonical_physical_histogram
end Erdos132.ThreeSpokeSixSlots
