module

public import UniqueExteriorDegreePair
public import EquitableClassWedges
import all LowExteriorHosts

@[expose] public section

namespace Erdos552.ExteriorGraph

variable {p s q : Nat}

/-- Oriented exterior pair, first endpoint of weight a and second of weight b. -/
def OrderedPairRow (F : Family p s q) (a b : Nat) (u : Fin (4*p)) (v : Fin s × Fin s) : Prop :=
  coreNeighbors F v.1=a ∧ coreNeighbors F v.2=b ∧
    ∀ w, F.adjacent (.inl u) (.inr w)=true ↔ w=v.1 ∨ w=v.2

private theorem order_rows (F : Family p s q) (a b : Nat) (pos : 0<a) (lt : a<b)
    (mass : a+b=4*p-(q*q+q+1)) (kinds : ∀ w, coreNeighbors F w=0 ∨ coreNeighbors F w=a ∨ coreNeighbors F w=b)
    (u : Fin (4*p)) : ∃ v, OrderedPairRow F a b u v := by
  obtain ⟨x,y,_,row,h⟩ := core_gives_pair F u
  have kx := kinds x
  have ky := kinds y
  have orient : (coreNeighbors F x=a ∧ coreNeighbors F y=b) ∨
      (coreNeighbors F x=b ∧ coreNeighbors F y=a) := by omega
  rcases orient with ⟨hx,hy⟩|⟨hx,hy⟩
  · exact ⟨(x,y),hx,hy,row⟩
  · exact ⟨(y,x),hy,hx,fun w => (row w).trans or_comm⟩

private theorem nat_pick {n : Nat} (w : Fin n) (k : Nat) : finiteSum (fun v => if v=w then k else 0)=k := by
  calc _ = finiteSum (fun v => k*(if v=w then 1 else 0)) := by
             exact sum_congr (fun v => by by_cases eq : v=w <;> simp [eq])
       _ = _ := by rw [sum_scale,sum_delta,Nat.mul_one]

private theorem pair_sum (F : Family p s q) {a b : Nat} (different : a≠b) (u : Fin (4*p))
    {v : Fin s × Fin s} (row : OrderedPairRow F a b u v) (T : Fin s → Nat) :
    finiteSum (fun w => crossAdj F u w*T w)=T v.1+T v.2 := by
  have ne : v.1≠v.2 := fun e => different (row.1.symm.trans ((congrArg (coreNeighbors F) e).trans row.2.1))
  have term (w : Fin s) : crossAdj F u w*T w=(if w=v.1 then T v.1 else 0)+(if w=v.2 then T v.2 else 0) := by
    by_cases x : w=v.1
    · rw [x]
      simp [crossAdj,ne,(row.2.2 _).mpr (.inl rfl)]
    by_cases y : w=v.2
    · rw [y]
      simp [crossAdj,Ne.symm ne,(row.2.2 _).mpr (.inr rfl)]
    have ab := Bool.eq_false_iff.mpr (fun h => ((row.2.2 _).mp h).elim x y)
    simp [crossAdj,ab,x,y]
  rw [sum_congr term,sum_add,nat_pick,nat_pick]

private theorem incidence_class_sum (F : Family p s q) {a b : Nat} (lt : a<b) {t : Nat}
    (which : t=a ∨ t=b) (u : Fin (4*p)) {v : Fin s × Fin s} (row : OrderedPairRow F a b u v) :
    finiteSum (fun w => crossAdj F u w*weightGroup F t w)=1 := by
  rw [pair_sum F (Nat.ne_of_lt lt) u row]
  have ab : a≠b := by omega
  have ba : b≠a := by omega
  rcases which with e|e <;> rw [e] <;> simp [weightGroup,row.1,row.2.1,ab,ba]

/-- For any positive class t, both pair endpoints' exterior t-neighbor counts
sum to the size of class t minus the common core degree. -/
private theorem edge_neighbor_sum (F : Family p s q) {a b t : Nat} (lt : a<b) (which : t=a ∨ t=b)
    (P : Fin (4*p)→Fin s × Fin s) (rows : ∀ u, OrderedPairRow F a b u (P u)) (u : Fin (4*p)) :
    q+1+groupNeighbors F t (P u).1+groupNeighbors F t (P u).2=weightCount F t := by
  let B := crossAdj F
  let C := coreAdj F
  let E := exteriorAdj F
  let g := weightGroup F t
  have h (w : Fin s) : finiteSum (fun v => C u v*B v w)*g w+
      finiteSum (fun v => B u v*E v w)*g w=g w := by
    have e := cross_block_identity F u w
    change finiteSum (fun v => C u v*B v w)+finiteSum (fun v => B u v*E v w)=1 at e
    rw [←Nat.add_mul,e,Nat.one_mul]
  have z := sum_congr h
  rw [sum_add] at z
  have assoc {m n : Nat} (c : Fin m→Nat) (d : Fin m→Fin n→Nat) (w : Fin n→Nat) :
      finiteSum (fun j => finiteSum (fun i => c i*d i j)*w j)=
      finiteSum (fun i => c i*finiteSum (fun j => d i j*w j)) := by
    calc _ = finiteSum (fun j => finiteSum (fun i => c i*(d i j*w j))) := by
               apply sum_congr
               intro j
               rw [Nat.mul_comm,←sum_scale]
               exact sum_congr (fun _ => by ac_rfl)
         _ = _ := by rw [sum_swap]; exact sum_congr (fun _ => sum_scale _ _)
  rw [assoc,assoc] at z
  have core (v) : finiteSum (fun w => B v w*g w)=1 := incidence_class_sum F lt which v (rows v)
  simp only [core,Nat.mul_one] at z
  change finiteSum (coreAdj F u)+finiteSum (fun w => crossAdj F u w*groupNeighbors F t w)=weightCount F t at z
  rw [core_degree,pair_sum F (Nat.ne_of_lt lt) u (rows u)] at z
  omega

private theorem class_positive_has_edge (F : Family p s q) (w : Fin s) (pos : 0<coreNeighbors F w) :
    ∃ u : Fin (4*p), F.adjacent (.inl u) (.inr w)=true := by
  apply Classical.byContradiction
  intro none
  have z := sum_congr (fun u => show crossAdj F u w=0 by
    simp [crossAdj,Bool.eq_false_iff.mpr (fun e => none ⟨u,e⟩)])
  rw [sum_const,Nat.mul_zero] at z
  change coreNeighbors F w=0 at z
  omega

private theorem uniform_count (F : Family p s q) (gap : q+4<4*p-(q*q+q+1)) {a b t : Nat}
    (pos : 0<a) (lt : a<b) (which : t=a ∨ t=b)
    (P : Fin (4*p)→Fin s × Fin s) (rows : ∀ u, OrderedPairRow F a b u (P u)) :
    ∃ low high : Nat, q+1+low+high=weightCount F t ∧
      (∀ w, coreNeighbors F w=a → groupNeighbors F t w=low) ∧
      (∀ w, coreNeighbors F w=b → groupNeighbors F t w=high) := by
  have sums := edge_neighbor_sum F lt which P rows
  let f := fun u => (groupNeighbors F t (P u).1 : Int)
  have sharing : IncidenceConstant F f := by
    intro i j w ei ej
    have ir := rows i
    have jr := rows j
    rcases (ir.2.2 w).mp ei with hi|hi <;> rcases (jr.2.2 w).mp ej with hj|hj
    · dsimp [f]; rw [←hi,←hj]
    · have no := ir.1.symm.trans ((congrArg (coreNeighbors F) (hi.symm.trans hj)).trans jr.2.1)
      omega
    · have no := ir.2.1.symm.trans ((congrArg (coreNeighbors F) (hi.symm.trans hj)).trans jr.1)
      omega
    · have si := sums i
      have sj := sums j
      rw [←hi] at si
      rw [←hj] at sj
      dsimp [f]; omega
  let base : Fin (4*p) := ⟨0,by omega⟩
  have low (u) : groupNeighbors F t (P u).1=groupNeighbors F t (P base).1 :=
    Int.ofNat.inj (incidence_constants_are_constant F gap f sharing u base)
  have high (u) : groupNeighbors F t (P u).2=groupNeighbors F t (P base).2 := by
    have i := sums u; have j := sums base; rw [low u] at i; omega
  refine ⟨_,_,sums base,?_,?_⟩
  · intro w hw
    obtain ⟨u,ed⟩ := class_positive_has_edge F w (by omega)
    rcases ((rows u).2.2 w).mp ed with e|e
    · rw [e]; exact low u
    · rw [e,(rows u).2.1] at hw; omega
  · intro w hw
    obtain ⟨u,ed⟩ := class_positive_has_edge F w (by omega)
    rcases ((rows u).2.2 w).mp ed with e|e
    · rw [e,(rows u).1] at hw; omega
    · rw [e]; exact high u

private theorem cross_class_balance (F : Family p s q) {a b beta gamma : Nat}
    (low : ∀ u, coreNeighbors F u=a → groupNeighbors F b u=beta)
    (high : ∀ u, coreNeighbors F u=b → groupNeighbors F a u=gamma) :
    weightCount F a*beta=weightCount F b*gamma := by
  have restrict (i t z : Nat) (h : ∀ u, coreNeighbors F u=i → groupNeighbors F t u=z) :
      finiteSum (fun u => weightGroup F i u*groupNeighbors F t u)=weightCount F i*z := by
    rw [show weightCount F i*z=z*weightCount F i from Nat.mul_comm ..]
    change _=z*finiteSum (weightGroup F i)
    rw [←sum_scale]
    apply sum_congr
    intro u
    by_cases hw : coreNeighbors F u=i
    · simp [weightGroup,hw,h u hw]
    · simp [weightGroup,hw]
  rw [←restrict a b beta low,←restrict b a gamma high]
  unfold groupNeighbors
  simp only [←sum_scale]
  rw [sum_swap]
  apply sum_congr
  intro v
  apply sum_congr
  intro u
  have e : exteriorAdj F u v=exteriorAdj F v u := congrArg Bool.toNat (F.symmetric _ _)
  rw [e]
  ac_rfl

/-- All positive exterior classes are equitable once the actual principal
Gram eigenvalue exceeds the centered bound. The indicated counts and
nonreturning wedges apply with arbitrary additional exterior vertices of weight zero. -/
theorem equitable_exterior_counts (F : Family p s q) (even : q%2=0) (gap : q+4<4*p-(q*q+q+1)) :
    ∃ a b alpha beta gamma delta : Nat, 0<a ∧ a<b ∧ a+b=4*p-(q*q+q+1) ∧
      a*weightCount F a=4*p ∧ b*weightCount F b=4*p ∧
      a*gamma=b*beta ∧ weightCount F a=q+1+alpha+gamma ∧ weightCount F b=q+1+beta+delta ∧
      alpha*alpha+beta*gamma+1≤weightCount F a+alpha+beta ∧
      delta*delta+gamma*beta+1≤weightCount F b+delta+gamma ∧
      (∀ w, coreNeighbors F w=a → groupNeighbors F a w=alpha ∧ groupNeighbors F b w=beta) ∧
      (∀ w, coreNeighbors F w=b → groupNeighbors F a w=gamma ∧ groupNeighbors F b w=delta) := by
  obtain ⟨a,b,pos,lt,mass,kinds,ca,cb⟩ := exterior_pair_divisors F even gap
  let P (u) := (order_rows F a b pos lt mass kinds u).choose
  have rows (u) : OrderedPairRow F a b u (P u) := (order_rows F a b pos lt mass kinds u).choose_spec
  obtain ⟨alpha,gamma,As,aa,ba⟩ := uniform_count F gap pos lt (.inl rfl) P rows
  obtain ⟨beta,delta,Bs,ab,bb⟩ := uniform_count F gap pos lt (.inr rfl) P rows
  let u : Fin (4*p) := ⟨0,by omega⟩
  have w := rows u
  have lw := class_wedge_bound F (Nat.ne_of_lt lt) (P u).1 w.1 aa (ab _ w.1) ba
  have hw := class_wedge_bound F (Nat.ne_of_gt lt) (P u).2 w.2.1 bb (ba _ w.2.1) ab
  have balanced := cross_class_balance F ab ba
  change a*weightCount F a=4*p at ca
  change b*weightCount F b=4*p at cb
  have eql : a*weightCount F a=b*weightCount F b := ca.trans cb.symm
  have byM : weightCount F b*(a*gamma)=weightCount F b*(b*beta) := by
    calc
      _ = a*(weightCount F b*gamma) := by ac_rfl
      _ = a*(weightCount F a*beta) := by rw [balanced]
      _ = (a*weightCount F a)*beta := by ac_rfl
      _ = (b*weightCount F b)*beta := by rw [eql]
      _ = _ := by ac_rfl
  exact ⟨a,b,alpha,beta,gamma,delta,pos,lt,mass,ca,cb,Nat.eq_of_mul_eq_mul_left (by omega) byM,
    As.symm,Bs.symm,lw,hw,fun w h => ⟨aa w h,ab w h⟩,fun w h => ⟨ba w h,bb w h⟩⟩

#print axioms equitable_exterior_counts

end Erdos552.ExteriorGraph
