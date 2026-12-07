import SignedOneRare

open Finset
open scoped Classical
namespace Erdos132.SignedFrequencyMap
open SignedColorCapacity SignedOneRare
variable {I J D : Type*}

theorem unordered (S : Finset I) (f : I ↪ J) (a : I→I→D) (b : J→J→D)
    (preserves : ∀x y,b (f x) (f y)=a x y) (d : D) :
    pairCount (S.map f) b d=pairCount S a d := by
  classical
  apply congrArg (fun n : ℕ => n/2)
  symm
  apply card_bij (fun p _ => (f p.1,f p.2))
  · rintro ⟨x,y⟩ h
    obtain ⟨off,co⟩ := mem_filter.mp h
    obtain ⟨mx,my,ne⟩ := mem_offDiag.mp off
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_map_of_mem f mx,mem_map_of_mem f my,f.injective.ne ne⟩,
      (preserves x y).trans co⟩
  · intro p _ q _ h
    exact Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))
  · rintro ⟨x,y⟩ h
    obtain ⟨off,co⟩ := mem_filter.mp h
    obtain ⟨mx,my,ne⟩ := mem_offDiag.mp off
    obtain ⟨p,mp,rfl⟩ := mem_map.mp mx
    obtain ⟨q,mq,rfl⟩ := mem_map.mp my
    exact ⟨(p,q),mem_filter.mpr ⟨mem_offDiag.mpr ⟨mp,mq,fun eq => ne (congrArg f eq)⟩,
      (preserves p q).symm.trans co⟩,rfl⟩

theorem labels (S : Finset I) (f : I ↪ J) (a : I→I→D) (b : J→J→D)
    (preserves : ∀x y,b (f x) (f y)=a x y) : observed (S.map f) b=observed S a := by
  classical
  ext d
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,off,eq⟩ := mem_image.mp h
    obtain ⟨mx,my,ne⟩ := mem_offDiag.mp off
    obtain ⟨p,mp,rfl⟩ := mem_map.mp mx
    obtain ⟨q,mq,rfl⟩ := mem_map.mp my
    exact mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨mp,mq,fun h => ne (congrArg f h)⟩,
      (preserves p q).symm.trans eq⟩
  · intro h
    obtain ⟨⟨x,y⟩,off,eq⟩ := mem_image.mp h
    obtain ⟨mx,my,ne⟩ := mem_offDiag.mp off
    exact mem_image.mpr ⟨(f x,f y),mem_offDiag.mpr
      ⟨mem_map_of_mem f mx,mem_map_of_mem f my,f.injective.ne ne⟩,(preserves x y).trans eq⟩

theorem rarity (S : Finset I) (f : I ↪ J) (a : I→I→D) (b : J→J→D)
    (preserves : ∀x y,b (f x) (f y)=a x y) : rare (S.map f) b=rare S a := by
  classical
  unfold rare
  simp only [labels S f a b preserves,unordered S f a b preserves,card_map]

end Erdos132.SignedFrequencyMap
#print axioms Erdos132.SignedFrequencyMap.unordered
#print axioms Erdos132.SignedFrequencyMap.rarity
