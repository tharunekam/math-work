module

public import EndpointPairBlockMass
public import EquitableClassWedges
import all ExteriorClassBalance
import all UniqueExteriorDegreePair

@[expose] public section

namespace Erdos552.ExteriorGraph

set_option synthInstance.maxSize 4096
set_option maxRecDepth 5000

private theorem small_table : ∀ (k : Fin 6) (a b : Fin 20), let q:=6+2*k.val
    let m:=q*q+2*q+4
    0<a.val → a.val<b.val → a.val+b.val=q+3 → a.val∣m → b.val∣m → b.val≤m/(q+1) →
    q=8 ∧ a.val=4 ∧ b.val=7 := by dsimp only; decide

private theorem eight_impossible (F : Family 21 s 8)
    (classes : ∀ w,coreNeighbors F w=0 ∨ coreNeighbors F w=4 ∨ coreNeighbors F w=7) : False := by
  have eq (w : Fin s) : 4*classNeighbors F 4 w+7*classNeighbors F 7 w+9*coreNeighbors F w=84 := by
    have row (v : Fin s) : exteriorAdj F w v*coreNeighbors F v=
        4*(exteriorAdj F w v*weightGroup F 4 v)+7*(exteriorAdj F w v*weightGroup F 7 v) := by
      rcases classes v with h|h|h <;> simp [weightGroup,h] <;> grind only
    have original := exterior_neighbor_equation F w
    unfold exteriorApply at original
    rw [sum_congr row,sum_add,sum_scale,sum_scale] at original
    change 9*coreNeighbors F w+(4*classNeighbors F 4 w+7*classNeighbors F 7 w)=84 at original
    omega
  have seventy (w : Fin s) (hw : coreNeighbors F w=7) : classNeighbors F 4 w=0 := by
    have h := eq w
    omega
  have no (w v : Fin s) (hw : coreNeighbors F w=4) (hv : coreNeighbors F v=7) :
      exteriorAdj F w v=0 := by
    have l := term_bound (fun z => exteriorAdj F v z*weightGroup F 4 z) w
    change exteriorAdj F v w*weightGroup F 4 w≤classNeighbors F 4 v at l
    rw [show weightGroup F 4 w=1 from if_pos hw,seventy v hv,Nat.mul_one] at l
    have sym : exteriorAdj F w v=exteriorAdj F v w := congrArg Bool.toNat (F.symmetric _ _)
    omega
  have fourSeven (w : Fin s) (hw : coreNeighbors F w=4) : classNeighbors F 7 w=0 := by
    have zero (v : Fin s) : exteriorAdj F w v*weightGroup F 7 v=0 := by
      by_cases hv : coreNeighbors F v=7
      · simp [no w v hw hv]
      · simp [weightGroup,hv]
    exact (sum_congr zero).trans (by rw [sum_const,Nat.mul_zero])
  have fourFour (w : Fin s) (hw : coreNeighbors F w=4) : classNeighbors F 4 w=12 := by
    have h := eq w
    have := fourSeven w hw
    omega
  obtain ⟨u,v,_,row,mass⟩ := core_gives_pair F ⟨0,by decide⟩
  change coreNeighbors F u+coreNeighbors F v=11 at mass
  have low : ∃ x,coreNeighbors F x=4 := by
    rcases classes u with hu|hu|hu <;> rcases classes v with hv|hv|hv <;>
      first | exact ⟨u,hu⟩ | exact ⟨v,hv⟩ | omega
  obtain ⟨x,hx⟩ := low
  have wedges := class_wedge_bound F (by decide : (4:Nat)≠7) x hx fourFour (fourSeven x hx) seventy
  have counts := endpoint_pair_block_mass F (by decide : 8<4*21-(8*8+8+1)) (by decide : 4<7)
    (by decide : 4+7=4*21-(8*8+8+1))
  omega

/-- In the six small even degrees from six to sixteen, an original host
cannot realize a principal value λ=q+3. -/
theorem small_principal_top_excluded {p s q : Nat} (F : Family p s q) (hp : 0<p)
    (even : q%2=0) (lo : 6≤q) (hi : q≤16)
    (top : 4*p-(q*q+q+1)=q+3) : False := by
  let k : Fin 6 := ⟨(q-6)/2,by omega⟩
  have kq : 6+2*k.val=q := by dsimp [k]; omega
  have mass : 4*p=q*q+2*q+4 := by omega
  have gap : q<4*p-(q*q+q+1) := by omega
  have type (u : Fin (4*p)) :
      q=8 ∧ ∀ w,F.adjacent (.inl u) (.inr w)=true → coreNeighbors F w=4 ∨ coreNeighbors F w=7 := by
    obtain ⟨a,b,hpab,hab,sum,da,db,cap,spec⟩ := pair_divides_core_count F even gap u
    rw [top] at sum
    let a' : Fin 20 := ⟨a,by omega⟩
    let b' : Fin 20 := ⟨b,by omega⟩
    have t := small_table k a' b'
    dsimp only at t
    rw [kq,←mass] at t
    obtain ⟨hq,ha,hb⟩ := t hpab hab sum da db cap
    change a=4 at ha
    change b=7 at hb
    exact ⟨hq,fun w hw => by rw [←ha,←hb]; exact spec w hw⟩
  obtain ⟨hq,_⟩ := type ⟨0,by omega⟩
  clear kq k
  subst q
  have h : p=21 := by omega
  subst p
  apply eight_impossible F
  intro w
  by_cases zero : coreNeighbors F w=0
  · exact .inl zero
  · obtain ⟨u,edge⟩ := positive_at F w (by omega)
    exact .inr ((type u).2 w edge)

#print axioms small_principal_top_excluded

end Erdos552.ExteriorGraph
