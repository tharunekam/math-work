module
prelude
public import WideDyadicHarmonic

@[expose] public section
namespace Erdos41.WideEmptyStarts
open CrossingBoxes CrossingScaleGeometry WideScaleIntegral WideCubicModel WideCubicScaleMass WideDyadicHarmonic
open CubicDeletionBox (pick pick_mem pick_nodup)

def upper (h M : Nat) := 35*h*U (levels h) M
def lower (h M : Nat) := 4*h*base (levels h) M
def empty (A : Nat → Prop) (h k : Nat) := ∀x,A x → k^3≤x → (k+h)^3≤x
noncomputable def starts (A : Nat → Prop) (h M : Nat) :=
  pick (fun k => lower h M≤k ∧ empty A h k) (List.range (upper h M+1))

theorem starts_mem {A : Nat → Prop} {h M k : Nat} :
    k∈starts A h M ↔ lower h M≤k ∧ k≤upper h M ∧ empty A h k := by
  rw [starts,pick_mem,List.mem_range]
  change (k<upper h M+1 ∧ lower h M≤k ∧ empty A h k) ↔ _
  constructor
  · rintro ⟨hi,lo,clear⟩; exact ⟨lo,by omega,clear⟩
  · rintro ⟨lo,hi,clear⟩; exact ⟨by omega,lo,clear⟩

/-- Finite integer harmonic lower bound on the actual starts of empty
h-long cube runs. Once divided by the upper cutoff, the constant is
absolute and does not depend on the run length. -/
theorem block_mass (A : Nat → Prop) (valid : ListTripleBridge.Unique A) {h M : Nat}
    (hp : 0<h) (mp : 0<M) :
    levels h*upper h M≤34440*measure (starts A h M) (fun k => upper h M/k) := by
  let L := levels h
  let V := U L M
  let P := 7*V
  let T := upper h M
  let bs := globalBad A h M
  let es := starts A h M
  let source := family bs (fun i => family (List.range h) (fun _ => List.range (P/i)))
  let dest := family es (fun k => List.range (T/k))
  let code := fun z : Triple => (start h z.1+z.2.1,z.2.2)
  have nd : source.Nodup := distinct_family (pick_nodup _ List.nodup_range)
    (fun i _ => distinct_family List.nodup_range (fun _ _ => List.nodup_range))
  have index {i e t : Nat} (hz : (i,e,t)∈source) : i∈bs ∧ e<h ∧ t<P/i := by
    obtain ⟨hi,inner⟩ := mem_family.mp hz
    obtain ⟨he,ht⟩ := mem_family.mp inner
    exact ⟨hi,List.mem_range.mp he,List.mem_range.mp ht⟩
  have included (z : Triple) (hz : z∈source) : code z∈dest := by
    obtain ⟨i,e,t⟩ := z
    obtain ⟨bi,eh,tp⟩ := index hz
    obtain ⟨lo,top,miss⟩ := global_mem.mp bi
    let k := start h i+e
    have ip : 0<i := Nat.lt_of_lt_of_le (base_pos mp) lo
    have hi := Nat.le_mul_of_pos_right h ip
    have startPos : 0<start h i := Nat.mul_pos (Nat.mul_pos (by decide) hp) ip
    have kp : 0<k := by dsimp [k]; omega
    have a : 4*h*i=4*(h*i) := Nat.mul_assoc _ _ _
    have cap : k≤5*h*i := by dsimp only [k,start]; rw [a,Nat.mul_assoc]; omega
    have Tdef : 5*h*P=T := by dsimp only [P,T,upper,V,L]; grind only
    have destination : k∈es := by
      apply starts_mem.mpr
      have bottom := Nat.mul_le_mul_left (4*h) lo
      have ceil_ := Nat.mul_le_mul_left (5*h) top
      change 5*h*i≤5*h*P at ceil_
      rw [Tdef] at ceil_
      refine ⟨Nat.le_trans bottom (Nat.le_add_right (start h i) e),Nat.le_trans cap ceil_,?_⟩
      intro x hx above
      have lower_ : (start h i)^3≤x := Nat.le_trans (Nat.pow_le_pow_left (Nat.le_add_right _ e) 3) above
      have cut : (start h i+2*h)^3≤x :=
        Nat.le_of_not_gt (fun tooSmall => miss ⟨x,hx,lower_,tooSmall⟩)
      have hi_ : k+h≤start h i+2*h := by dsimp only [k]; omega
      exact Nat.le_trans (Nat.pow_le_pow_left hi_ 3) cut
    have direct := Nat.mul_le_mul_left (P/i) cap
    have div := Nat.div_mul_le_self P i
    have scaled := Nat.mul_le_mul_left (5*h) div
    have reord : (P/i)*(5*h*i)=5*h*((P/i)*i) := by ac_rfl
    rw [reord] at direct
    rw [Tdef] at scaled
    have room := (Nat.le_div_iff_mul_le kp).2 (Nat.le_trans direct scaled)
    exact mem_family.mpr ⟨destination,List.mem_range.mpr (Nat.lt_of_lt_of_le tp room)⟩
  have inject (z w : Triple) (hz : z∈source) (hw : w∈source) (same : code z=code w) : z=w := by
    obtain ⟨i,e,t⟩ := z
    obtain ⟨j,v,u⟩ := w
    obtain ⟨_,eh,_⟩ := index hz
    obtain ⟨_,vh,_⟩ := index hw
    have first := congrArg Prod.fst same
    have last := congrArg Prod.snd same
    change 4*h*i+e=4*h*j+v at first
    change t=u at last
    have ij : i=j := by
      by_cases lt : i<j
      · have sep := Nat.mul_le_mul_left (4*h) (show i+1≤j by omega)
        rw [Nat.mul_succ] at sep; omega
      by_cases gt : j<i
      · have sep := Nat.mul_le_mul_left (4*h) (show j+1≤i by omega)
        rw [Nat.mul_succ] at sep; omega
      omega
    subst j; subst u
    have ev : e=v := by omega
    subst v; rfl
  have count := CubicDeletionCode.injection source dest code nd included inject
  have src : source.length=h*measure bs (fun i => P/i) := by
    rw [family_measure,←measure_mul]
    apply measure_congr
    intro i hi
    simpa only [List.length_range] using
      length_family (List.range h) (fun _ => List.range (P/i)) (P/i) (fun _ _ => List.length_range)
  have target : dest.length=measure es (fun k => T/k) := by
    rw [family_measure]
    exact measure_congr _ _ _ (fun _ _ => List.length_range)
  rw [src,target] at count
  have old := harmonic_mass A valid hp mp
  change L*V≤984*measure bs (fun i => P/i) at old
  have mul := Nat.mul_le_mul_left (35*h) old
  have left : (35*h)*(L*V)=L*T := by dsimp [T,upper,V,L]; ac_rfl
  have right : 35*h*(984*measure bs (fun i => P/i))=34440*(h*measure bs (fun i => P/i)) := by grind only
  rw [left,right] at mul
  exact Nat.le_trans mul (Nat.mul_le_mul_left 34440 count)

end Erdos41.WideEmptyStarts
#print axioms Erdos41.WideEmptyStarts.block_mass
