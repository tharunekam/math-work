import QPath
import Raw48

namespace MO316208Lift.Q
open MO316208Caps

theorem raw_cost_zero (t : ℚ) : (raw.map (relCost t)).sum=0 := by
  simp only [raw,relCost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,translated_weight]
  norm_num
  ring

theorem packet_cost_zero (t : ℚ) (j : Int) : ((packet j).map (relCost t)).sum=0 := by
  have h : (relCost t ∘ trans (8*j))=relCost (t+8*(j:ℚ)) := by
    funext e
    simp [relCost,trans,add_assoc]
  rw [packet,List.map_map,h,raw_cost_zero]

theorem bulk_cost_zero (t : ℚ) (k : Nat) : ((bulk k).map (relCost t)).sum=0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bulk,ih,packet_cost_zero]

/-- Recover a natural-number zero-sum witness from an exact signed graph and cap sum. -/
theorem witness_of_capped (n extra : Nat) (t : Int) (caps : List Edge)
    (path : CappedPath (1-t) n extra caps) (cost : (caps.map (relCost t)).sum=0) :
    NaturalWitness n := by
  obtain ⟨a,xs,dom,edges⟩ := path
  refine ⟨(a::xs).map (natLabel t),?_,?_⟩
  · simpa only [labels_interval] using dom.map (natLabel t)
  · have hpos : ∀ z∈a::xs,0≤t+z := by
      intro z hz
      have lo := ((mem_intRange _ _ _).mp (dom.mem_iff.mp hz)).1
      omega
    rw [natural_walk_cost _ _ _ hpos,(edges.map (relCost t)).sum_eq]
    simp [cost,bulk_cost_zero]

/-- Convert a relative cap edge at base n to its high/low endpoint description.
Two fixed ends instead contribute one constant rational. -/
def poleEdge (t : Int) (n : Nat) (e : Edge) : Option MO316208Caps.Edge :=
  let x : ℚ := (t:ℚ)+(e.1:ℚ)
  let y : ℚ := (t:ℚ)+(e.2:ℚ)
  if e.1<threshold e.1 then
    if e.2<threshold e.2 then none else some (.backward x ((n:ℚ)-y))
  else
    if e.2<threshold e.2 then some (.forward ((n:ℚ)-x) y)
    else some (.high ((n:ℚ)-x) ((n:ℚ)-y))

def constPart (t : Int) (e : Edge) : ℚ :=
  if e.1<threshold e.1 ∧ e.2<threshold e.2 then relCost t e else 0

def poleEdges (t : Int) (n : Nat) (caps : List Edge) : List MO316208Caps.Edge :=
  caps.filterMap (poleEdge t n)

theorem relocated_edge_cost (t : Int) (n i : Nat) (e : Edge) :
    relCost t (onEdge (moveN i) e) = constPart t e +
      ((poleEdge t n e).map (MO316208Caps.edgeCost ((n:ℚ)+48*(i:ℚ)))).getD 0 := by
  obtain ⟨x,y⟩:=e
  by_cases hx : x<threshold x <;> by_cases hy : y<threshold y <;>
    simp [onEdge,moveN,relCost,constPart,poleEdge,hx,hy,MO316208Caps.edgeCost] <;>
    congr 1 <;> ring

theorem relocated_cap_cost (t : Int) (n i : Nat) (caps : List Edge) :
    ((capsAt caps i).map (relCost t)).sum = (caps.map (constPart t)).sum +
      ((poleEdges t n caps).map (MO316208Caps.edgeCost ((n:ℚ)+48*(i:ℚ)))).sum := by
  induction caps with
  | nil => simp [capsAt,poleEdges]
  | cons e es ih =>
    change relCost t (onEdge (moveN i) e) + ((capsAt es i).map (relCost t)).sum =
      (constPart t e + (es.map (constPart t)).sum) +
      ((poleEdges t n (e::es)).map (MO316208Caps.edgeCost ((n:ℚ)+48*(i:ℚ)))).sum
    rw [relocated_edge_cost,ih]
    cases h : poleEdge t n e <;> simp [poleEdges,h] <;> ring

theorem capCost_of_checks (t : Int) (n : Nat) (caps : List Edge)
    (fixedZero : (caps.map (constPart t)).sum=0)
    (valid : ∀ e∈poleEdges t n caps, MO316208Caps.edgeValid n e)
    (poles : MO316208Caps.checkTerms ((poleEdges t n caps).flatMap MO316208Caps.edgeTerms)=true)
    (i : Nat) : ((capsAt caps i).map (relCost t)).sum=0 := by
  rw [relocated_cap_cost t n i caps, fixedZero, zero_add]
  apply MO316208Caps.cap_zero_of_check _ _ _ poles
  intro e he
  exact validity_monotone n _ e (le_add_of_nonneg_right (by positivity)) (valid e he)

/-- Check a concrete Q Hamiltonian base and its finite rational cap conditions.
The data type and natural-label target are the same as for P. -/
def checkOrbit (n : Nat) (d : RawOrbit) : Bool :=
  decide (3≤d.t) && decide (18≤1-d.t+(n:Int)) &&
  d.caps.all (fun e => (word e).isEmpty) &&
  decide ((d.first::d.rest).Perm (intRange (1-d.t) n)) &&
  decide ((walkEdges d.first d.rest).Perm (d.caps ++ bulk (3+d.extra))) &&
  decide ((d.caps.map (constPart d.t)).sum=0) &&
  (poleEdges d.t n d.caps).all (validB n) &&
  MO316208Caps.checkTerms ((poleEdges d.t n d.caps).flatMap MO316208Caps.edgeTerms)

theorem verified_orbit (n : Nat) (d : RawOrbit) (h : checkOrbit n d=true) (i : Nat) :
    NaturalWitness (n+48*i) := by
  simp only [checkOrbit,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ht,hs⟩,hc⟩,hd⟩,he⟩,hz⟩,hv⟩,hp⟩ := h
  have base : CappedPath (1-d.t) n d.extra d.caps := ⟨d.first,d.rest,hd,he⟩
  have seamFree : ∀ e∈d.caps, word e=[] := fun e hem => List.isEmpty_iff.mp (List.all_eq_true.mp hc e hem)
  have valid : ∀ e∈poleEdges d.t n d.caps, MO316208Caps.edgeValid n e :=
    fun e hem => valid_of_bool n e (List.all_eq_true.mp hv e hem)
  exact witness_of_capped _ _ d.t _ (cappedPath_all _ _ _ _ (by omega) hs seamFree base i)
    (capCost_of_checks _ _ _ hz valid hp i)

theorem checked_all {start : Nat} (data : Fin 48 → RawOrbit)
    (small : ∀ n : Nat, 7<n → n<start → NaturalWitness n)
    (orbitCheck : (List.finRange 48).all (fun r => checkOrbit (start+r.val) (data r))=true) :
    ∀ n : Nat, 7<n → NaturalWitness n := by
  intro n hn
  by_cases h : n<start
  · exact small n hn h
  · let r : Fin 48 := ⟨(n-start)%48,Nat.mod_lt _ (by decide)⟩
    have eqn : start+r.val+48*((n-start)/48)=n := by dsimp [r]; omega
    exact eqn ▸ verified_orbit _ (data r) (List.all_eq_true.mp orbitCheck r (by simp)) ((n-start)/48)

#print axioms raw_cost_zero
#print axioms bulk_cost_zero
#print axioms witness_of_capped
#print axioms capCost_of_checks
#print axioms verified_orbit
#print axioms checked_all

end MO316208Lift.Q
