import Vieta
import SquareInputs

namespace SixInputs.PrimitiveChords
open SixInputs.Vieta

def Primitive (a b c : Int) : Prop := ∀ g : Int, 0<g → g∣a → g∣b → g∣c → g=1

def Two (a b c : Int) : Prop :=
  (Same 1 a ∧ Same 1 b) ∨ (Same 1 a ∧ Same 1 c) ∨ (Same 1 b ∧ Same 1 c)

inductive Generated (k : Int) : Int → Int → Int → Prop where
  | root : Generated k 1 1 (k+4)
  | swapLeft {a b c} : Generated k a b c → Generated k b a c
  | swapRight {a b c} : Generated k a b c → Generated k a c b
  | jumpLast {a b c} : Generated k a b c → Generated k a b (2*(a+b)+k*a*b-c)

private theorem descend (N : Nat) : ∀ a b c k : Int, 0<a → a≤b → b≤c →
    Invariant a b c k → Primitive a b c → (a+b+c).toNat≤N → Generated k a b c ∧ Two a b c := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro a b c k ha hab hbc h prim hN
    by_cases eq : a=b
    · subst b
      have cval : c=a*(4+k*a) := by
        apply Int.eq_of_mul_eq_mul_left (show c≠0 by omega)
        unfold Invariant at h
        grind only
      have one := prim a ha (Int.dvd_refl _) (Int.dvd_refl _) ⟨_,cval⟩
      subst a
      have ec : c=k+4 := by grind only
      rw [ec]
      exact ⟨Generated.root,Or.inl ⟨same_refl 1,same_refl 1⟩⟩
    obtain ⟨d,hd,lt,inv,sc⟩ := SixInputs.Vieta.jump ha (by omega : a<b) hbc h
    have dj : d=2*(a+b)+k*a*b-c := by
      apply Int.eq_of_mul_eq_mul_left (show c-d≠0 by omega)
      unfold Invariant at inv h
      grind only
    have prim' : Primitive a b d := by
      intro g hg ga gb gd
      apply prim g hg ga gb
      obtain ⟨A,hA⟩ := ga
      obtain ⟨B,hB⟩ := gb
      obtain ⟨D,hD⟩ := gd
      refine ⟨2*(A+B)+k*g*A*B-D,?_⟩
      rw [hA,hB,hD] at dj
      grind only
    have M : (a+b+d).toNat<N := by omega
    have prev : Generated k a b d ∧ Two a b d := by
      by_cases left : d≤a
      · have iv : Invariant d a b k := by unfold Invariant at *;grind only
        have pp : Primitive d a b := fun g hg gd ga gb => prim' g hg ga gb gd
        obtain ⟨gen,p⟩:=ih (a+b+d).toNat M d a b k hd left hab iv pp (by omega)
        exact ⟨gen.swapLeft.swapRight, by unfold Two at *;grind only⟩
      · have iv : Invariant a d b k := by unfold Invariant at *;grind only
        have pp : Primitive a d b := fun g hg ga gd gb => prim' g hg ga gb gd
        obtain ⟨gen,p⟩:=ih (a+b+d).toNat M a d b k ha (by omega) (by omega) iv pp (by omega)
        exact ⟨gen.swapRight,by unfold Two at *;grind only⟩
    obtain ⟨gen,p⟩:=prev
    have eq' : 2*(a+b)+k*a*b-d=c := by omega
    have gen' := gen.jumpLast
    rw [eq'] at gen'
    refine ⟨gen',?_⟩
    rcases p with ab|ac|bc
    · exact Or.inl ab
    · exact Or.inr (Or.inl ⟨ac.1,same_trans ac.2 sc⟩)
    · exact Or.inr (Or.inr ⟨bc.1,same_trans bc.2 sc⟩)

private theorem to_square {a : Int} (h : Same 1 a) : ∃ s : Int, a=s^2 := by
  obtain ⟨u,v,hu,hv,e⟩:=h
  apply SixInputs.PolynomialFour.integer_root v.toNat u.toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega : 0≤u),Int.toNat_of_nonneg (by omega : 0≤v)]
  grind only

theorem primitive_orbit {a b c k : Int} (ha : 0<a) (hab : a≤b) (hbc : b≤c)
    (h : Invariant a b c k) (p : Primitive a b c) :
    Generated k a b c ∧
      ((∃ u v : Int, a=u^2 ∧ b=v^2) ∨ (∃ u v : Int, a=u^2 ∧ c=v^2) ∨
       (∃ u v : Int, b=u^2 ∧ c=v^2)) := by
  obtain ⟨gen, pair⟩:=descend _ a b c k ha hab hbc h p (Nat.le_refl _)
  refine ⟨gen,?_⟩
  rcases pair with x|x|x
  · obtain ⟨u,hu⟩:=to_square x.1;obtain ⟨v,hv⟩:=to_square x.2;exact Or.inl ⟨u,v,hu,hv⟩
  · obtain ⟨u,hu⟩:=to_square x.1;obtain ⟨v,hv⟩:=to_square x.2;exact Or.inr (Or.inl ⟨u,v,hu,hv⟩)
  · obtain ⟨u,hu⟩:=to_square x.1;obtain ⟨v,hv⟩:=to_square x.2;exact Or.inr (Or.inr ⟨u,v,hu,hv⟩)

#print axioms primitive_orbit
end SixInputs.PrimitiveChords
