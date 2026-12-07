import ArbitraryFieldRows

namespace Erdos132.ConstructibleRows
open Finset CircleFieldStep ArbitraryFieldRows
open scoped ComplexConjugate Classical

def FreeRow (K:IntermediateField ℚ ℂ) (B:Finset ℂ) (p:ℂ) : Prop :=
  (∀x∈B,value p x∉K) ∧ (↑B:Set ℂ).InjOn (value p)
noncomputable def weight (K:IntermediateField ℚ ℂ) (B:Finset ℂ) (p:ℂ) : ℕ :=
  if FreeRow K B p then 2 else 1

private theorem nonmember {K:IntermediateField ℚ ℂ} {p:ℂ} (no:OutsideQuadratics K p) : p∉K := by
  intro pk
  apply no
  refine ⟨0,⟨-p^2,K.neg_mem (K.pow_mem pk 2)⟩,?_⟩
  change p^2+0*p+(-p^2)=0
  ring

/-- Each weighted generator consumes half a full row of new realized
squared distances, even for algebraic points of degree above two. -/
theorem cost (K:IntermediateField ℚ ℂ) (B:Finset ℂ) (p:ℂ)
    (two:2≤B.card) (no:OutsideQuadratics K p) (bk:∀x∈B,x∈K) (ck:∀x∈B,conj x∈K) :
    weight K B p*B.card≤2*(fresh K B p).card := by
  classical
  let T := B.filter (fun x => value p x∉K)
  have sub : T⊆B := filter_subset _ _
  have out := nonmember no
  by_cases old : ∃x∈B,value p x∈K
  · obtain ⟨z,zb,dz⟩ := old
    have inj := old_injective K B p no bk ck zb dz
    have noFree : ¬FreeRow K B p := fun h => (h.1 z zb) dz
    have oldcap := old_one K B p no bk ck
    have total : (B.filter (fun x => value p x∈K)).card+T.card=B.card :=
      card_filter_add_card_filter_not (s:=B) _
    have imageCard : (fresh K B p).card=T.card := card_image_of_injOn
      (show (↑T:Set ℂ).InjOn (value p) from fun _ hx _ hy eq => inj (sub hx) (sub hy) eq)
    rw [weight,if_neg noFree,one_mul,imageCard]
    omega
  · have allNew : ∀x∈B,value p x∉K := fun x hx inK => old ⟨x,hx,inK⟩
    have base : T=B := by
      ext x
      exact ⟨fun h => (mem_filter.mp h).1,fun hx => mem_filter.mpr ⟨hx,allNew x hx⟩⟩
    have imageEq : fresh K B p=B.image (value p) := by
      change T.image (value p)=_
      rw [base]
    rw [imageEq]
    by_cases inj : (↑B:Set ℂ).InjOn (value p)
    · rw [weight,if_pos ⟨allNew,inj⟩,card_image_of_injOn inj]
    · have noFree : ¬FreeRow K B p := fun h => inj h.2
      rw [weight,if_neg noFree,one_mul]
      calc
        _=∑d∈B.image (value p),(B.filter (fun x => value p x=d)).card :=
          card_eq_sum_card_fiberwise (fun x hx => mem_image_of_mem (value p) (show x∈B from hx))
        _≤∑_∈B.image (value p),2 := sum_le_sum
          (fun d _ => ArbitraryFieldRows.row_two K B p d out bk ck)
        _=_ := by simp [Nat.mul_comm]

/-- Weight one gives an explicit generator for the conjugate in every
extension containing the site. No algebraic-closure assumption is used. -/
theorem one_generator (K L:IntermediateField ℚ ℂ) (B:Finset ℂ) (p:ℂ) (inc:K≤L)
    (pm:p∈L) (no:OutsideQuadratics K p) (bk:∀x∈B,x∈K) (ck:∀x∈B,conj x∈K)
    (one:weight K B p=1) : conj p∈L := by
  classical
  by_cases old : ∃x∈B,value p x∈K
  · obtain ⟨x,xb,dx⟩ := old
    exact old_generator inc (nonmember no) (bk x xb) (ck x xb) dx pm
  · by_cases collision : ∃x∈B,∃y∈B,x≠y ∧ value p x=value p y
    · obtain ⟨x,xb,y,yb,ne,hit⟩ := collision
      obtain ⟨u,v,_,formula⟩ := ArbitraryFieldSpokes.bisector K p x y ne
        (bk x xb) (bk y yb) (ck x xb) (ck y yb) hit
      rw [formula]
      exact L.add_mem (L.mul_mem (inc u.property) pm) (inc v.property)
    · have free : FreeRow K B p := by
        refine ⟨fun x hx dx => old ⟨x,hx,dx⟩,?_⟩
        intro x hx y hy hit
        by_contra ne
        exact collision ⟨x,hx,y,hy,ne,hit⟩
      simp only [weight,if_pos free] at one
      omega

end Erdos132.ConstructibleRows
#print axioms Erdos132.ConstructibleRows.cost
#print axioms Erdos132.ConstructibleRows.one_generator
