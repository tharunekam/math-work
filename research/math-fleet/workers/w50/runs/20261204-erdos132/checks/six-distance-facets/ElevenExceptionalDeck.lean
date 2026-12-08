import CappedOddAverages
import Mathlib.Data.Matrix.Notation

namespace Erdos132.ElevenExceptionalDeck
open Finset
open Erdos132.CappedOddAverages

def eRow : Fin 5 → Nat := ![3, 8, 9, 12, 13]

def Exceptional (r : Fin 5 → Nat) : Prop :=
  ∃ s : Equiv.Perm (Fin 5), ∀ c, r (s c)=eRow c

private theorem small_value {r : Fin 5 → Nat} (h : Exceptional r) (c : Fin 5)
    (low : r c≤8) : r c=3 ∨ r c=8 := by
  obtain ⟨s,table⟩ := h
  obtain ⟨j,rfl⟩ := s.surjective c
  rw [table] at low ⊢
  fin_cases j <;> norm_num [eRow] at low ⊢

private theorem two_values {n : Nat} {v : Fin n → Nat} (a b : Nat) (ab : a≤b)
    (two : ∀ i,v i=a ∨ v i=b) : ∃ j : Nat, (∑ i,v i)=n*a+j*(b-a) := by
  classical
  have count (s : Finset (Fin n)) : ∃ j : Nat,(∑ i∈s,v i)=s.card*a+j*(b-a) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨j,eq⟩ := ih
      rcases two i with l|h
      · refine ⟨j,?_⟩
        simp only [sum_insert hi,card_insert_of_notMem hi,eq,l,Nat.add_mul,Nat.one_mul]
        omega
      · refine ⟨j+1,?_⟩
        simp only [sum_insert hi,card_insert_of_notMem hi,eq,h,Nat.add_mul,Nat.one_mul]
        omega
  simpa using count univ

private theorem sum5 (g : Fin 5 → Nat) : ∑ c,g c=g 0+g 1+g 2+g 3+g 4 := by
  simp [Fin.sum_univ_succ,Nat.add_assoc]

private theorem remaining_small (f : Fin 5 → Nat) (mass : ∑ c,f c=55)
    (low : ∀ c,9≤f c) {p q r : Fin 5} (pq : p≠q) (rp : r≠p) (rq : r≠q)
    (hp : f p=13) (hq : f q=13) : f r≤11 := by
  let T : Finset (Fin 5) := {p,q,r}
  have size : T.card=3 := by simp [T,pq,rp.symm,rq.symm]
  have a : (∑ c∈T,f c) = f p+f q+f r := by simp [T,pq,rp.symm,rq.symm,Nat.add_assoc]
  have b : (∑ _c∈Tᶜ,(9:Nat))≤∑ c∈Tᶜ,f c := sum_le_sum (fun c _=>low c)
  have sc : Tᶜ.card=2 := by simp [card_compl,size]
  simp only [sum_const,nsmul_eq_mul,sc] at b
  have split := sum_add_sum_compl T f
  rw [a,mass,hp,hq] at split
  omega

/-- Among the capped ten-site patterns, the row [3,8,9,12,13] never
occurs as a deletion of a capped eleven-site planar configuration. The
only geometric inequality required is the star bound from a regular
decagon deletion. The remaining hypotheses hold for literal pair counts. -/
theorem exclude (f : Fin 5 → Nat) (t : Fin 11 → Fin 5 → Nat)
    (profiles : ∀ i,Uniform 5 (t i) ∨ EvenPolygon 5 (t i) ∨ Exceptional (t i))
    (cap : ∀ c,f c≤13) (survives : ∀ i c,t i c≤f c)
    (mass : ∑ c,f c=55) (mean : ∀ c,∑ i,t i c=9*f c)
    (decagon : ∀ x,EvenPolygon 5 (t x) → ∀ y, y≠x → ∀ c,f c≤t y c+3) :
    ∀ i, ¬ Exceptional (t i) := by
  classical
  intro i hE
  obtain ⟨s,tab⟩ := hE
  have source (j : Fin 5) : t i (s j)=eRow j := tab j
  have high : f (s 4)=13 := by
    have hi := survives i (s 4)
    rw [source] at hi
    change 13≤_ at hi
    exact Nat.le_antisymm (cap _) hi
  by_cases existsD : ∃ x,EvenPolygon 5 (t x)
  · obtain ⟨x,model⟩ := existsD
    have apart : i≠x := by
      intro eq
      subst x
      obtain ⟨d,hh⟩ := model
      have l := hh (s 0)
      rw [source] at l
      change 3=(if s 0=d then 5 else 10) at l
      split at l <;> omega
    have bound (c : Fin 5) : f (s c)≤eRow c+3 := by
      simpa only [source] using decagon x model i apart (s c)
    have b0 : f (s 0)≤6 := bound 0
    have b1 : f (s 1)≤11 := bound 1
    have b2 : f (s 2)≤12 := bound 2
    have b3 := cap (s 3)
    have hsum := (sum5 (fun c => f (s c))).symm.trans ((s.sum_comp f).trans mass)
    have six : f (s 0)=6 := by omega
    have vals (y : Fin 11) : t y (s 0)=3 ∨ t y (s 0)=5 := by
      have maximum := survives y (s 0)
      rw [six] at maximum
      rcases profiles y with u|d|e
      · have full : t y (s 0)=9 := u (s 0)
        omega
      · obtain ⟨short,h⟩ := d
        have z := h (s 0)
        change t y (s 0)=(if s 0=short then 5 else 10) at z
        split at z <;> omega
      · rcases small_value e (s 0) (by omega) with h|h <;> omega
    obtain ⟨j,h⟩ := two_values 3 5 (by decide) vals
    rw [mean,six] at h
    omega
  · have noD (j : Fin 11) : Uniform 5 (t j) ∨ Exceptional (t j) := by
      rcases profiles j with u|d|e
      · exact Or.inl u
      · exact False.elim (existsD ⟨j,d⟩)
      · exact Or.inr e
    let p := s 4
    have hp : f p=13 := high
    by_cases second : ∃ q,q≠p ∧ f q=13
    · obtain ⟨q,qp,hq⟩ := second
      have low (c : Fin 5) : 9≤f c := by
        by_contra! low
        have onlyE (y : Fin 11) : Exceptional (t y) := by
          rcases noD y with u|e
          · have nine : t y c=9 := u c
            have limit := survives y c
            omega
          · exact e
        have vals (y : Fin 11) : t y c=3 ∨ t y c=8 :=
          small_value (onlyE y) c ((survives y c).trans (by omega))
        by_cases eight : f c=8
        · obtain ⟨j,h⟩ := two_values 3 8 (by decide) vals
          rw [mean,eight] at h
          omega
        · have three (y : Fin 11) : t y c=3 := by
            have v := vals y
            have hi := survives y c
            omega
          obtain ⟨j,h⟩ := two_values 3 3 (by decide) (fun y => Or.inl (three y))
          rw [mean] at h
          omega
      have whereHigh (r : Fin 5) (large : 12≤f r) : r=p ∨ r=q := by
        by_contra! neg
        have small := remaining_small f mass low qp.symm neg.1 neg.2 hp hq
        omega
      have paired (y : Fin 11) : t y p+t y q=18 ∨ t y p+t y q=25 := by
        rcases noD y with u|⟨h,card⟩
        · left
          have pp : t y p=9 := u p
          have qq : t y q=9 := u q
          omega
        · right
          have a : t y (h 3)=12 := card 3
          have b : t y (h 4)=13 := card 4
          have distinct : h 3≠h 4 := h.injective.ne (by decide)
          have aa := whereHigh (h 3) (by have := survives y (h 3); omega)
          have bb := whereHigh (h 4) (by have := survives y (h 4); omega)
          rcases aa with l|l <;> rcases bb with r|r <;> rw [l] at a <;> rw [r] at b <;> grind
      obtain ⟨j,h⟩ := two_values 18 25 (by decide) paired
      rw [sum_add_distrib,mean,mean,hp,hq] at h
      omega
    · have fixed (y : Fin 11) : t y p=9 ∨ t y p=13 := by
        rcases noD y with u|⟨h,card⟩
        · exact Or.inl (u p)
        · right
          have top : t y (h 4)=13 := card 4
          have upper := cap (h 4)
          have lower := survives y (h 4)
          have eq : h 4=p := by
            by_contra diff
            exact second ⟨h 4,diff,by omega⟩
          simpa only [eq] using top
      obtain ⟨j,h⟩ := two_values 9 13 (by decide) fixed
      rw [mean,hp] at h
      omega

end Erdos132.ElevenExceptionalDeck
#print axioms Erdos132.ElevenExceptionalDeck.exclude
