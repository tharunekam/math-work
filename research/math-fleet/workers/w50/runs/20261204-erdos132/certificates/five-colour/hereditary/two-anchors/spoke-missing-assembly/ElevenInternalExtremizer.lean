import ExplicitOldSpoke

namespace Erdos132.ExplicitOldSpoke.Order11
open scoped ComplexConjugate
open Erdos132.ExplicitOldSpoke
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem relation {z : ℂ} (prim : IsPrimitiveRoot z 11) : ((1:ℂ)+z+z^2+z^3+z^4+z^5+z^6+z^7+z^8+z^9+z^10)=0 := by
  have nz0 : z^1-1≠0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt (by decide) (by decide))
  have ident : ((1:ℂ)+z+z^2+z^3+z^4+z^5+z^6+z^7+z^8+z^9+z^10)*((z^1-1))=(z^11-1)*((1:ℂ)) := by ring
  rw [prim.pow_eq_one,sub_self,zero_mul] at ident
  exact (mul_eq_zero.mp ident).resolve_right (nz0)

theorem witness {z : ℂ} (prim : IsPrimitiveRoot z 11) :
    let p:=1+z^1-z^2
    p≠0 ∧ ‖p‖≠1 ∧ 2≤(hits 11 z p).card := by
  classical
  let p : ℂ:=1+z^1-z^2
  let q : ℂ:=1+z^10-z^9
  change p≠0 ∧ ‖p‖≠1 ∧ 2≤(hits 11 z p).card
  have van:=relation prim
  have barred : conj p=q := by
    dsimp only [p,q]
    rw [map_sub,map_add,map_one,conjugate (by decide) prim 1 (by decide),conjugate (by decide) prim 2 (by decide)]
  have good0 : p*q≠0 := by
    have identity : (p*q-0)*((17512:ℂ)+(6567:ℂ)*z^2+(199:ℂ)*z^3+(2388:ℂ)*z^4+(796:ℂ)*z^5+(796:ℂ)*z^6+(2388:ℂ)*z^7+(199:ℂ)*z^8+(6567:ℂ)*z^9)-(39601:ℂ)=((-22089:ℂ)+(39601:ℂ)*z+(-28457:ℂ)*z^2+(17711:ℂ)*z^3+(-10746:ℂ)*z^4+(6965:ℂ)*z^5+(-3781:ℂ)*z^6+(3184:ℂ)*z^7+(-597:ℂ)*z^8+(-14925:ℂ)*z^9+(19502:ℂ)*z^10+(-6567:ℂ)*z^11)*((1:ℂ)+z+z^2+z^3+z^4+z^5+z^6+z^7+z^8+z^9+z^10) := by dsimp only [p,q];ring
    intro bad
    rw [bad,sub_self,zero_mul,van,mul_zero] at identity
    norm_num at identity
  have good1 : p*q≠1 := by
    have identity : (p*q-1)*((165:ℂ)+(110:ℂ)*z^2+(11:ℂ)*z^3+(66:ℂ)*z^4+(33:ℂ)*z^5+(33:ℂ)*z^6+(66:ℂ)*z^7+(11:ℂ)*z^8+(110:ℂ)*z^9)-(121:ℂ)=((-121:ℂ)+(286:ℂ)*z+(-330:ℂ)*z^2+(275:ℂ)*z^3+(-209:ℂ)*z^4+(154:ℂ)*z^5+(-88:ℂ)*z^6+(33:ℂ)*z^7+(33:ℂ)*z^8+(-253:ℂ)*z^9+(319:ℂ)*z^10+(-110:ℂ)*z^11)*((1:ℂ)+z+z^2+z^3+z^4+z^5+z^6+z^7+z^8+z^9+z^10) := by dsimp only [p,q];ring
    intro bad
    rw [bad,sub_self,zero_mul,van,mul_zero] at identity
    norm_num at identity
  obtain ⟨pn,off⟩:=admissible barred good0 good1
  refine ⟨pn,off,?_⟩
  have hit0 : 0∈hits 11 z p := by
    apply member (e:=1) (by decide) (by decide) (by decide)
    apply equal_distance (by decide) prim barred 0 1 (by decide) (by decide)
    dsimp only [p,q]
    change (1+z^1-z^2-z^0)*(1+z^10-z^9-z^11)=(1-z^1)*(1-z^10)
    linear_combination ((-1:ℂ)+(3:ℂ)*z+(-3:ℂ)*z^2+z^3)*van
  have hit1 : 1∈hits 11 z p := by
    apply member (e:=2) (by decide) (by decide) (by decide)
    apply equal_distance (by decide) prim barred 1 2 (by decide) (by decide)
    dsimp only [p,q]
    change (1+z^1-z^2-z^1)*(1+z^10-z^9-z^10)=(1-z^2)*(1-z^9)
    linear_combination (0)*van
  let S : Finset ℕ:={0,1}
  have count : S.card=2 := by decide +kernel
  have sub : S⊆hits 11 z p := by
    intro j hj
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl
    · exact hit0
    · exact hit1
  exact count ▸ Finset.card_le_card sub

end Erdos132.ExplicitOldSpoke.Order11
#print axioms Erdos132.ExplicitOldSpoke.Order11.witness
