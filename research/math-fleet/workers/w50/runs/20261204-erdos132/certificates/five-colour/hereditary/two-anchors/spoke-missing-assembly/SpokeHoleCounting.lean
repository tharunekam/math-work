import ObserverHoleNormalization
import ExplicitOldSpoke
import TwoMissingOrders
import FourMissingOrders

namespace Erdos132.SpokeHoleCounting
open Erdos132.SpokeHoleCover Erdos132.ObserverHoleNormalization Erdos132.CompactSpokeChart
open Erdos132.IntegerPolynomialTape
open scoped Classical

private theorem classify {m i : ℕ} (z w p : ℂ) (hi : i<m) (old : IsOld m z w p i) :
    i∈ExplicitOldSpoke.hits m z p ∨ ∃b<m,dist p (z^i)=dist 1 (w*z^b) := by
  obtain ⟨h,hb,eq⟩:=old
  by_cases inner : h<m/2
  · left
    exact ExplicitOldSpoke.member (e:=h+1) hi (by omega) (by omega) (by simpa [FourSpokeChart.old,inner] using eq)
  · exact Or.inr ⟨h-m/2,by omega,by simpa [FourSpokeChart.old,inner] using eq⟩

theorem count (m : ℕ) (z w p : ℂ) (H : Finset ℕ)
    (marked : ∀t<m,¬IsOld m z w p t→t∈H) (allowed : ℕ→Bool)
    (cross : ∀i<m,i∉H→∀b<m,dist p (z^i)=dist 1 (w*z^b)→allowed i=true) :
    m≤H.card+(ExplicitOldSpoke.hits m z p).card+((List.range m).filter allowed).length := by
  classical
  let T:=((List.range m).filter allowed).toFinset
  have subset : Finset.range m⊆(H∪ExplicitOldSpoke.hits m z p)∪T := by
    intro i hi
    have sm:=Finset.mem_range.mp hi
    by_cases hole : i∈H
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hole)
    · have seen : IsOld m z w p i := by by_contra h;exact hole (marked i sm h)
      rcases classify z w p sm seen with inner|⟨b,bb,eq⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ inner)
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr
          (List.mem_filter.mpr ⟨List.mem_range.mpr sm,cross i sm hole b bb eq⟩))
  have size : T.card=((List.range m).filter allowed).length:=List.toFinset_card_of_nodup
    (List.nodup_range.filter _)
  have c:=Finset.card_le_card subset
  rw [Finset.card_range] at c
  have ab:=Finset.card_union_le H (ExplicitOldSpoke.hits m z p)
  have abc:=Finset.card_union_le (H∪ExplicitOldSpoke.hits m z p) T
  omega

theorem two_order {m : ℕ} (hm : 7≤m) (within : m∈TwoMissingOrders.orders)
    {z w p : ℂ} (root : IsPrimitiveRoot z m) (wu : ‖w‖=1) (away : w^(2*m)≠1)
    (nc : p≠0) (oc : ‖p‖≠1) (modulus : Row)
    (vanish : ∀g:ℂ,IsPrimitiveRoot g m→val g modulus=0)
    (all : ∀j<m+m/2,∀k<m+m/2,cover m modulus 2 (TwoMissingOrders.vulnerable m) j k)
    (internal : ∀q:ℂ,q≠0→‖q‖≠1→(ExplicitOldSpoke.hits m z q).card≤TwoMissingOrders.internalCap m) :
    2≤(newLengths m z w p).card := by
  classical
  by_contra! few
  obtain ⟨q,qn,qo,H,zero,ins,sz,marked⟩:=mark (w:=w) (by omega) root nc oc 1 (by decide) (by omega) (by omega)
  obtain ⟨a,pa,sa,eqH⟩:=two_marks H zero ins (by omega)
  have valid (i : ℕ) (_ : i<m) (outside : i∉H) (b : ℕ) (_ : b<m)
      (cross : dist q (z^i)=dist 1 (w*z^b)) : TwoMissingOrders.possibleCross m a i=true := by
    have no : (i==0 || i==a)=false := by simpa [eqH] using outside
    apply Bool.and_eq_true_iff.mpr
    refine ⟨by simp [no],List.all_eq_true.mpr ?_⟩
    intro d _
    by_cases cp : Nat.Coprime d m
    · have g : Nat.gcd d m=1:=cp
      have iff (t : ℕ) : TwoMissingOrders.atHole m a i d t=true ↔ (i+d*t)%m∈H := by
        simp [TwoMissingOrders.atHole,eqH]
      by_cases first : TwoMissingOrders.atHole m a i d 1=true
      · simp [g,first]
      by_cases second : TwoMissingOrders.atHole m a i d 2=true
      · simp [g,second]
      have one : (i+d)%m∉H:=by simpa using mt (iff 1).mpr first
      obtain ⟨S,mem,allSites⟩:=force_shape (by omega) root wu away qn qo modulus vanish 2
        (TwoMissingOrders.vulnerable m) all H (by omega) marked i b d cp cross one (mt (iff 2).mpr second)
      have found : (TwoMissingOrders.vulnerable m).any
          (fun S=>S.all (TwoMissingOrders.atHole m a i d))=true :=
        List.any_eq_true.mpr ⟨S,mem,List.all_eq_true.mpr (fun t ht=>(iff t).mpr (allSites t ht))⟩
      simp [g,found]
    · have g : Nat.gcd d m≠1:=cp
      simp [g]
  have sum:=count m z w q H marked (TwoMissingOrders.possibleCross m a) valid
  have cap:=internal q qn qo
  have strict:=TwoMissingOrders.strict m within a pa sa
  unfold TwoMissingOrders.bound at strict
  omega

theorem three_order {m : ℕ} (hm : 13≤m) (within : m∈FourMissingGrid.orders)
    {z w p : ℂ} (root : IsPrimitiveRoot z m) (wu : ‖w‖=1) (away : w^(2*m)≠1)
    (nc : p≠0) (oc : ‖p‖≠1) (modulus : Row)
    (vanish : ∀g:ℂ,IsPrimitiveRoot g m→val g modulus=0)
    (all : ∀j<m+m/2,∀k<m+m/2,cover m modulus 4 (FourMissingGrid.vulnerable m) j k)
    (internal : ∀q:ℂ,q≠0→‖q‖≠1→(ExplicitOldSpoke.hits m z q).card≤FourMissingGrid.internalCap m) :
    3≤(newLengths m z w p).card := by
  classical
  by_contra! few
  obtain ⟨q,qn,qo,H,zero,ins,sz,marked⟩:=mark (w:=w) (by omega) root nc oc 2 (by decide) (by omega) (by omega)
  obtain ⟨a,b,c,pa,ab,bc,sc,eqH⟩:=four_marks H zero ins (by omega)
  have holes (v : ℕ) : FourMissingGrid.hole a b c v=true ↔ v∈H:=by
    simp [FourMissingGrid.hole,eqH,or_assoc]
  have valid (i : ℕ) (_ : i<m) (outside : i∉H) (e : ℕ) (_ : e<m)
      (cross : dist q (z^i)=dist 1 (w*z^e)) : FourMissingGrid.eligible m a b c i=true := by
    have no : FourMissingGrid.hole a b c i=false:=Bool.eq_false_iff.mpr (mt (holes i).mp outside)
    apply Bool.and_eq_true_iff.mpr
    refine ⟨by simp [no],List.all_eq_true.mpr ?_⟩
    intro d _
    by_cases cp : Nat.Coprime d m
    · have g : Nat.gcd d m=1:=cp
      let hit:=fun t=>FourMissingGrid.hole a b c ((i+d*t)%m)
      have iff (t : ℕ) : hit t=true ↔ (i+d*t)%m∈H:=holes _
      change (!(Nat.gcd d m==1) || hit 1 || hit 2 || (FourMissingGrid.vulnerable m).any (fun S=>S.all hit))=true
      by_cases first : hit 1=true
      · simp [g,first]
      by_cases second : hit 2=true
      · simp [g,second]
      have one : (i+d)%m∉H:=by simpa using mt (iff 1).mpr first
      obtain ⟨S,mem,allSites⟩:=force_shape (by omega) root wu away qn qo modulus vanish 4
        (FourMissingGrid.vulnerable m) all H (by omega) marked i e d cp cross one (mt (iff 2).mpr second)
      have found : (FourMissingGrid.vulnerable m).any (fun S=>S.all hit)=true :=
        List.any_eq_true.mpr ⟨S,mem,List.all_eq_true.mpr (fun t ht=>(iff t).mpr (allSites t ht))⟩
      change (!(Nat.gcd d m==1) || hit 1 || hit 2 || (FourMissingGrid.vulnerable m).any (fun S=>S.all hit))=true
      simp [g,found]
    · have g : Nat.gcd d m≠1:=cp
      simp [g]
  have sum:=count m z w q H marked (FourMissingGrid.eligible m a b c) valid
  have cap:=internal q qn qo
  have strict:=FourMissingGrid.strict within pa ab bc sc
  unfold FourMissingGrid.bound at strict
  omega

end Erdos132.SpokeHoleCounting
#print axioms Erdos132.SpokeHoleCounting.count
#print axioms Erdos132.SpokeHoleCounting.two_order
#print axioms Erdos132.SpokeHoleCounting.three_order
