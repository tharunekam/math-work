import ProjectedCornerEdges
namespace PentominoPhysicalZones
open OMA.S_oeis_a214294
open PentominoHoleExclusions PentominoPhysical
open PentominoNineHoles (locate)

private theorem transported_card {α : Type} [DecidableEq α] {A B : Finset α}
    (f : α→α) (inv : Function.Involutive f) (agree : ∀ p, p∈A ↔ f p∈B) : A.card=B.card := by
  have img : A.image f=B := by
    ext p
    constructor
    · intro h
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      exact (agree q).mp hq
    · intro h
      exact Finset.mem_image.mpr ⟨f p,(agree (f p)).mpr (by simpa only [inv p] using h),inv p⟩
  rw [←Finset.card_image_of_injective A inv.injective,img]

theorem mirror_holes {n : Nat} (large : 30≤n) (F : Finset (Finset (Nat × Nat))) :
    let G := mapPacking (frame n false true) F
    (BoardHoles n G).card=(BoardHoles n F).card ∧
    (∀ s t, cornerCount n (BoardHoles n G) s t=cornerCount n (BoardHoles n F) s (!t)) ∧
    (zoneHoles n (BoardHoles n G) .nw).card=(zoneHoles n (BoardHoles n F) .ne).card := by
  classical
  intro G
  let f := frame n false true
  have holes (p : Nat × Nat) : p∈BoardHoles n G ↔ f p∈BoardHoles n F := framed_defect false true F p
  refine ⟨transported_card f (frame_inv n false true) holes,?_,?_⟩
  · intro s t
    apply congrArg Finset.card
    ext i
    change (i∈Finset.univ.filter (fun j : Fin 81 => cornerPoint n s t j∈BoardHoles n G)) ↔
      (i∈Finset.univ.filter (fun j : Fin 81 => cornerPoint n s (!t) j∈BoardHoles n F))
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rw [holes]
    have hi := i.isLt
    have b : i.val%9<n := by omega
    have r : n-1-i.val%9<n := by omega
    have inv : n-1-(n-1-i.val%9)=i.val%9 := by omega
    cases t <;> simp [f,frame,coordinate,cornerPoint,b,r,inv]
  · apply transported_card f (frame_inv n false true)
    intro p
    simp only [zoneHoles,Finset.mem_filter]
    have zone (hp : p∈BoardHoles n G) : locate n p=.nw ↔ locate n (f p)=.ne := by
      obtain ⟨x,y⟩ := p
      have bounds := Finset.mem_product.mp (Finset.mem_sdiff.mp hp).1
      have yb := Finset.mem_range.mp bounds.2
      simp [f,frame,coordinate,yb,locate] <;> split_ifs <;> simp_all <;> omega
    constructor
    · rintro ⟨h,z⟩
      exact ⟨(holes p).mp h,(zone h).mp z⟩
    · rintro ⟨h,z⟩
      exact ⟨(holes p).mpr h,(zone ((holes p).mpr h)).mpr z⟩

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.mirror_holes
