prelude
import Support26407FirstValues

namespace Support26407FirstBatched
open Support26407FirstValues Support26407FirstCheck Support26407ZeroSorted Support26407SieveBox
open Support26407DirectMasks Support26407PackingRows Support26407PackingMass
open Support26407PackingDP Force8191Euler Support26407ChainGeometry Support26407ForestAnchors

def tile (f : Nat) (A ban : List Nat) (r : Row) (s : Nat) :=
  s==0 || Support26407ZeroCheck.plane f (ban ++ keys r) r.divisors (charges r.prices s) (2*(choose s A).prod) 16

def special (A : List Nat) (r : Row) :=
  (keys r).all fun q => mask A q == 0 || decide (rate r q ≤ charges r.prices (mask A q))

def cost (f : Nat) (A ban : List Nat) (r : Row) :=
  1217+((Support26407ZeroMass.filtered Support26407ZeroFree.freeRoots f ban).map (rate r)).sum+
    charges r.prices (2^A.length-1)

def edgeReject (rn rd f : Nat) (ban ds : List Nat) (q k : Nat) :=
  let p := k*q-1
  decide (k<2 ∨ k%2≠0) || Support26407ZeroCheck.reject f ban ds (p+1) ||
    decide (2*(rd*q)*p ≤ (p+1)*(rn*(q+1)))

def edgeOK (rn rd f : Nat) (ban : List Nat) (r : Row) :=
  r.trials.all fun (q,n) => decide (2≤n) && (List.range n).all (edgeReject rn rd f ban r.divisors q)

theorem of_parts {arm : Arm} {r : Row} {rn rd f : Nat} {A ban : List Nat}
    (num : eulerNum (core arm r.mask)=rn) (den : (core arm r.mask).prod=rd)
    (floor : minPrime (core arm r.mask)=f) (anchors : fastAnchors (core arm r.mask)=A)
    (banned : Support26407ZeroCheck.banned arm=ban)
    (edge : edgeOK rn rd f ban r=true) (all : (List.range (2^A.length)).all (tile f A ban r)=true)
    (ex : special A r=true)
    (shortfall : rn*((exceptionalFloor+1)*(exceptionalFloor+1))*L <
      (2*rd*(exceptionalFloor*exceptionalFloor))*(L-cost f A ban r)) :
    valid arm r=true := by
  subst rn; subst rd; subst f; subst A; subst ban
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨edge,all⟩,ex⟩,
    decide_eq_true shortfall⟩

theorem all_blocks (p : Nat → Bool) {N : Nat} (blocks : List (List Nat))
    (eq : List.range N = blocks.flatten) (checked : blocks.all (fun b => b.all p) = true) :
    (List.range N).all p = true := by
  rw [eq]
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨b,hb,mem⟩ := List.mem_flatten.mp hx
  exact List.all_eq_true.mp (List.all_eq_true.mp checked b hb) x mem

#print axioms of_parts
end Support26407FirstBatched
