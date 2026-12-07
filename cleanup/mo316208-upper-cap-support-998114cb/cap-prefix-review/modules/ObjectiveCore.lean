import Path48
import CapIdentities
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace MO316208Lift
open MO316208Caps

def relCost (t : ℚ) (e : Edge) : ℚ := weight (t+(e.1:ℚ)) (t+(e.2:ℚ))

theorem translated_weight (x a b : ℚ) :
    weight (x+a) (x+b)=(1/(a-b))*(1/(2*x+(a+b))) := by
  unfold weight
  rw [show (x+a)^2-(x+b)^2 = (a-b)*(2*x+(a+b)) by ring]
  simp [mul_comm]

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

/-- The literal expression in the official natural-number adjacent sum. -/
def naturalSum (xs : List Nat) : ℚ :=
  (List.zipWith (fun x y : ℕ => 1 / ((x : ℚ) ^ 2 - (y : ℚ) ^ 2)) xs xs.tail).sum

def natLabel (t z : Int) : Nat := (t+z).toNat

theorem labels_interval (t : Int) (n : Nat) :
    (intRange (1-t) n).map (natLabel t)=List.range' 1 n := by
  have funEq : natLabel t ∘ (fun (i : Nat) => (1-t)+(i:Int)) = (1+·) := by
    funext i
    change (t+(1-t+(i:Int))).toNat=1+i
    omega
  rw [intRange,List.map_map,funEq,List.range_eq_range',List.map_add_range']

theorem label_cast (t z : Int) (h : 0≤t+z) : ((natLabel t z : Nat):ℚ)=(t:ℚ)+(z:ℚ) := by
  have he : (((t+z).toNat):Int)=t+z := Int.toNat_of_nonneg h
  change ((t+z).toNat:ℚ)=(t:ℚ)+(z:ℚ)
  rw [←Int.cast_add]
  exact_mod_cast he

private theorem sum_cons_cons (a b : Nat) (xs : List Nat) :
    naturalSum (a::b::xs)=weight a b+naturalSum (b::xs) := by
  simp [naturalSum,weight]

theorem natural_walk_cost (t : Int) (a : Int) (xs : List Int)
    (hpos : ∀ z∈a::xs,0≤t+z) :
    naturalSum ((a::xs).map (natLabel t))=((walkEdges a xs).map (relCost t)).sum := by
  induction xs generalizing a with
  | nil => simp [naturalSum,walkEdges]
  | cons b xs ih =>
    have ha : 0≤t+a := hpos a (by simp)
    have hb : 0≤t+b := hpos b (by simp)
    have rest := ih b (by intro z hz; exact hpos z (List.mem_cons_of_mem a hz))
    simp only [List.map_cons] at rest ⊢
    rw [sum_cons_cons,rest]
    simp [walkEdges,relCost,label_cast t a ha,label_cast t b hb]

def NaturalWitness (n : Nat) : Prop :=
  ∃ xs : List Nat, xs.Perm (List.range' 1 n) ∧ naturalSum xs=0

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

/-- One residue class of lengths uses a fixed phase, base graph and symbolic cap identity. -/
structure OrbitCertificate (n : Nat) where
  t : Int
  extra : Nat
  caps : List Edge
  phaseBound : 1≤t
  sizeBound : 16≤1-t+(n:Int)
  seamFree : ∀ e∈caps, word e=[]
  base : CappedPath (1-t) n extra caps
  capCost : ∀ i : Nat, ((capsAt caps i).map (relCost t)).sum=0

theorem orbit_witness {n : Nat} (cert : OrbitCertificate n) (i : Nat) : NaturalWitness (n+48*i) := by
  exact witness_of_capped _ _ _ _ (cappedPath_all _ _ _ _ (by have := cert.phaseBound; omega)
    cert.sizeBound cert.seamFree cert.base i) (cert.capCost i)

theorem all_witnesses {start : Nat}
    (small : ∀ n : Nat, 7<n → n<start → NaturalWitness n)
    (orbits : ∀ r : Fin 48, OrbitCertificate (start+r.val)) :
    ∀ n : Nat, 7<n → NaturalWitness n := by
  intro n hn
  by_cases h : n<start
  · exact small n hn h
  · let r : Fin 48 := ⟨(n-start)%48,Nat.mod_lt _ (by decide)⟩
    have eqn : start+r.val+48*((n-start)/48)=n := by dsimp [r]; omega
    exact eqn ▸ orbit_witness (orbits r) ((n-start)/48)

#print axioms raw_cost_zero
#print axioms bulk_cost_zero
#print axioms witness_of_capped
#print axioms orbit_witness
#print axioms all_witnesses

end MO316208Lift
