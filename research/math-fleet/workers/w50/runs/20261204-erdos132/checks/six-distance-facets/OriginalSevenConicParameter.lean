import PhysicalConicParameterSoundness

namespace Erdos132.ConicGram
open Erdos132.ReflectedPattern (digit)
open Erdos132.PlanarGram (Plane sqDist)

def PhysicalParameter (F : Family) : Prop :=
  ∀ (sites : Nat → Plane) (r : Nat → ℝ),
    (∀ i,i<5 → 0<r i) → (∀ i j,i<5 → j<5 → i≠j → r i≠r j) →
    (∀ i j,i<7 → j<7 → i≠j → sqDist (sites i) (sites j)=r (digit 7 F.sourceWord i j)) →
    ∃ t,denominator F t≠0 ∧ ratio F r F.first=chartU F t ∧ ratio F r F.second=chartV F t ∧
      (∀ i,i<5 → F.scale*ratio F r i=linearValue (line F i) (chartU F t) (chartV F t)) ∧
      quadValue F.quad (chartU F t) (chartV F t)=0

theorem physicalParameter_of_certificates (F : Family) (P : PositiveGramPacket.Packet)
    (gg : PositiveGramPacket.valid P=true) (sh : checked F P=true) (rel : reindexed F P)
    (regular : properParam F=true) : PhysicalParameter F := by
  intro sites r pos distinct edges
  obtain ⟨affine,conic⟩:=original_family F P gg sh rel sites r pos distinct edges
  obtain ⟨_,_,_,_,bounded,inj,_⟩:=rel
  have inRange (i : Nat) (h : i<5) : originalHue F i<5:=bounded ⟨i,h⟩
  have invPos:=inv_pos.mpr (pos (originalHue F 0) (inRange 0 (by decide)))
  have normPos (i : Nat) (h : i<5) : 0<ratio F r i := mul_pos invPos (pos _ (inRange i h))
  have diff (i j : Nat) (hi : i<5) (hj : j<5) (ne : i≠j) : ratio F r i≠ratio F r j := by
    intro eq
    have huesNe:=inj ⟨i,hi⟩ ⟨j,hj⟩ (fun e=>ne (congrArg Fin.val e))
    exact distinct _ _ (inRange _ hi) (inRange _ hj) huesNe (mul_left_cancel₀ (ne_of_gt invPos) eq)
  obtain ⟨t,den,u,v⟩:=finite_slope F regular (ratio F r) _ _ conic normPos diff affine
  refine ⟨t,den,u,v,?_,?_⟩
  · intro i hi
    simpa only [←u,←v] using affine i hi
  · simpa only [←u,←v] using conic

end Erdos132.ConicGram
#print axioms Erdos132.ConicGram.physicalParameter_of_certificates
