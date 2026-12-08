module

public import IncidenceSquareAverages
public import UniqueExteriorDegreePair
public import ComponentBoundary
public import ExteriorWeightProfile
import all ExteriorClassBalance

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

noncomputable def endpointFlag (F : Family p s q) (a : Nat) (u : Fin (4*p)) : Nat := by
  classical exact if smallEndpointWeight F u=a then 1 else 0

private theorem flag_mass (F : Family p s q) {a b : Nat} (less : a<b)
    (sumAB : a+b=4*p-(q*q+q+1)) :
    finiteSum (endpointFlag F a)=a*weightCount F a ∧
    finiteSum (endpointFlag F a)=b*weightCount F b := by
  have row (u : Fin (4*p)) :
      finiteSum (fun w => crossAdj F u w*weightGroup F a w)=endpointFlag F a u ∧
      finiteSum (fun w => crossAdj F u w*weightGroup F b w)=endpointFlag F a u := by
    obtain ⟨x,y,ne,pair,mass⟩ := core_gives_pair F u
    have first := (pair x).mpr (.inl rfl)
    have small : smallEndpointWeight F u=min (coreNeighbors F x) (coreNeighbors F y) := by
      rw [small_weight_at_endpoint F first,show 4*p-(q*q+q+1)-coreNeighbors F x=coreNeighbors F y by omega]
    rw [endpoints F ne pair,endpoints F ne pair]
    simp only [endpointFlag,small,weightGroup]
    split <;> split <;> split <;> split <;> split <;> omega
  exact ⟨(sum_congr (fun u => (row u).1)).symm.trans (class_mass F a),
    (sum_congr (fun u => (row u).2)).symm.trans (class_mass F b)⟩

/-- For λ>q the number of cores in each occupied complementary endpoint
degree pair is exactly 2p or 4p. The count vanishes on unoccupied pairs. -/
theorem endpoint_pair_block_mass (F : Family p s q) (gap : q<4*p-(q*q+q+1)) {a b : Nat}
    (less : a<b) (sumAB : a+b=4*p-(q*q+q+1)) :
    a*weightCount F a=b*weightCount F b ∧
      (a*weightCount F a=0 ∨ a*weightCount F a=2*p ∨ a*weightCount F a=4*p) := by
  let f := endpointFlag F a
  have inc : IncidenceConstant F (fun u => (f u:Int)) := by
    intro u v w hu hv
    dsimp only [f,endpointFlag]
    rw [small_weight_at_endpoint F hu,small_weight_at_endpoint F hv]
  have same (i j : Fin p) : finiteSum (fun t => f (F.label i t))=finiteSum (fun t => f (F.label j t)) := by
    have e := incidence_square_sums F gap (fun u => (f u:Int)) inc i j
    exact Int.ofNat.inj (((isum_cast _).trans e).trans (isum_cast _).symm)
  have mass := flag_mass F less sumAB
  change finiteSum f=a*weightCount F a ∧ finiteSum f=b*weightCount F b at mass
  refine ⟨mass.1.symm.trans mass.2,?_⟩
  by_cases hp : 0<p
  · let i : Fin p := ⟨0,hp⟩
    obtain ⟨frame⟩ := six_boundary_exists F i
    have equal (t u : Fin 4) (h : hubIndex t=hubIndex u) : f (F.label i t)=f (F.label i u) := by
      let w := frame.point (hubIndex t)
      have tr := (frame.incidence t w).mpr (.inl rfl)
      have ur := (frame.incidence u w).mpr (.inl (congrArg frame.point h))
      exact Int.ofNat.inj (inc _ _ _ tr ur)
    have e₀ : f (F.label i 0)=f (F.label i 2) := equal 0 2 rfl
    have e₁ : f (F.label i 1)=f (F.label i 3) := equal 1 3 rfl
    have bit (t : Fin 4) : f (F.label i t)=0 ∨ f (F.label i t)=1 := by
      dsimp only [f,endpointFlag]; split <;> simp
    have sum := (core_label_reindex F f).symm
    rw [sum_congr (fun j => same j i),sum_const] at sum
    change finiteSum f=p*(f (F.label i 0)+(f (F.label i 1)+(f (F.label i 2)+(f (F.label i 3)+0)))) at sum
    rw [←e₀,←e₁] at sum
    rcases bit 0 with z|z <;> rcases bit 1 with o|o <;> rw [z,o] at sum <;> omega
  · have idx (i : Fin p) : f (F.label i 0)=0 := by have := i.isLt; omega
    have no : p=0 := by omega
    subst p
    have zero : finiteSum f=0 := rfl
    exact .inl (mass.1.symm.trans zero)

private theorem present (F : Family p s q) {a : Nat} {w : Fin s} (h : coreNeighbors F w=a) :
    0<weightCount F a := by
  have e := term_bound (weightGroup F a) w
  rw [show weightGroup F a w=1 from if_pos h] at e
  exact e

/-- The smaller and larger endpoint degrees of every actual exterior
incidence edge both divide 4p as soon as λ exceeds q. -/
theorem pair_divides_core_count (F : Family p s q) (even : q%2=0) (gap : q<4*p-(q*q+q+1))
    (u : Fin (4*p)) :
    ∃ a b : Nat, 0<a ∧ a<b ∧ a+b=4*p-(q*q+q+1) ∧ a∣4*p ∧ b∣4*p ∧
      b≤4*p/(q+1) ∧ ∀ w, F.adjacent (.inl u) (.inr w)=true → coreNeighbors F w=a ∨ coreNeighbors F w=b := by
  obtain ⟨x,y,_,spec,mass⟩ := core_gives_pair F u
  have xp := positive_at_edge F ((spec x).mpr (.inl rfl))
  have yp := positive_at_edge F ((spec y).mpr (.inr rfl))
  let a := min (coreNeighbors F x) (coreNeighbors F y)
  let b := max (coreNeighbors F x) (coreNeighbors F y)
  have parity : (q*q)%2=0 := by rw [Nat.mul_mod,even]
  have par : (q*q+q+1)%2=1 := by omega
  have less : a<b := by dsimp [a,b]; omega
  have head : 0<a := by dsimp [a]; omega
  have eq : a+b=4*p-(q*q+q+1) := by dsimp [a,b]; omega
  have nonempty : 0<weightCount F a := by
    by_cases lo : coreNeighbors F x≤coreNeighbors F y
    · exact present F (Nat.min_eq_left lo).symm
    · exact present F (Nat.min_eq_right (by omega : coreNeighbors F y≤coreNeighbors F x)).symm
  obtain ⟨balance,choice⟩ := endpoint_pair_block_mass F gap less eq
  have divisors : a∣4*p ∧ b∣4*p := by
    rcases choice with h|h|h
    · have pos := Nat.mul_pos head nonempty
      omega
    · have ha := congrArg (fun k => 2*k) h
      have hb := congrArg (fun k => 2*k) (balance.symm.trans h)
      refine ⟨⟨2*weightCount F a,?_⟩,⟨2*weightCount F b,?_⟩⟩ <;> grind only
    · exact ⟨⟨_,h.symm⟩,⟨_,(balance.symm.trans h).symm⟩⟩
  have cap : b≤4*p/(q+1) := by dsimp [b]; exact Nat.max_le.mpr ⟨exterior_degree_cap F x,exterior_degree_cap F y⟩
  refine ⟨a,b,head,less,eq,divisors.1,divisors.2,cap,?_⟩
  intro w hw
  rcases (spec w).mp hw with rfl|rfl <;> dsimp [a,b] <;> omega

#print axioms endpoint_pair_block_mass
#print axioms pair_divides_core_count

end Erdos552.ExteriorGraph
