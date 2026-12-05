import ColumnEmbeddings

namespace VegaC00Sharp

def fromFlat (i : Fin 13) : VegaColumns.Vertex 2 :=
  if h : i.val<5 then .inl ⟨i.val,h⟩ else .inr ⟨i.val-5,by omega⟩
private instance (x y : VegaColumns.Vertex 2) : Decidable (VegaColumns.registeredAdj 2 x y) := by
  cases x <;> cases y <;> unfold VegaColumns.registeredAdj <;> infer_instance

def adj : Array Nat := #[300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392]
def base : Array (Array Int) := #[#[1,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1,0,0,0,0,0,0,0,0,0,0,0],#[0,0,1,0,0,0,0,0,0,0,0,0,0],#[0,0,0,1,0,0,0,0,0,0,0,0,0],#[0,0,0,0,1,0,0,0,0,0,0,0,0],#[0,0,0,0,0,1,0,0,0,0,0,0,0],#[0,0,0,0,0,0,1,0,0,0,0,0,0],#[0,0,0,0,0,0,0,1,0,0,0,0,0],#[0,0,0,0,0,0,0,0,1,0,0,0,0],#[0,0,0,0,0,0,0,0,0,1,0,0,0],#[0,0,0,0,0,0,0,0,0,0,1,0,0],#[0,0,0,0,0,0,0,0,0,0,0,1,0],#[0,0,0,0,0,0,0,0,0,0,0,0,1],#[2,2,-3,-3,2,-3,2,2,-3,2,2,2,2],#[2,2,2,-3,-3,-3,2,2,-3,2,2,2,2],#[-3,-3,2,2,2,2,-3,2,2,-3,2,2,2],#[-3,2,2,2,-3,2,-3,2,2,-3,2,2,2],#[-3,-3,2,2,2,2,2,-3,2,2,-3,2,2],#[2,-3,-3,2,2,2,2,-3,2,2,-3,2,2],#[2,2,-3,-3,2,2,2,-3,2,2,-3,2,2],#[-3,2,2,2,-3,2,-3,2,2,2,2,-3,2],#[2,2,2,-3,-3,2,2,2,-3,2,2,-3,2],#[2,2,2,2,-3,2,-3,2,-3,2,2,-3,2],#[2,-3,-3,2,2,2,2,2,2,2,-3,-3,2],#[-3,-3,2,2,2,2,-3,2,2,2,-3,-3,2],#[2,2,-3,-3,2,2,2,2,-3,2,-3,-3,2],#[2,2,2,2,2,2,-3,2,-3,2,-3,-3,2],#[2,2,2,-3,-3,-3,2,2,2,2,2,2,-3],#[2,-3,-3,2,2,2,2,-3,2,2,2,2,-3],#[2,2,-3,-3,2,-3,2,-3,2,2,2,2,-3],#[-3,2,2,2,-3,2,2,2,2,-3,2,2,-3],#[2,2,2,2,-3,-3,2,2,2,-3,2,2,-3],#[-3,-3,2,2,2,2,2,-3,2,-3,2,2,-3],#[2,2,2,2,2,-3,2,-3,2,-3,2,2,-3],#[0,0,0,0,0,1,-1,0,0,0,0,0,0],#[0,0,0,0,0,1,0,0,-1,0,0,0,0],#[0,0,0,0,0,0,0,0,1,-1,0,0,0],#[-1,-1,-1,-1,-1,1,1,1,1,1,1,1,1]]
def strict : Array Bool := #[false,false,false,false,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false]
def low : Array (Array Int) := #[#[-39,-39,11,11,11,11,11,11,11,11,11,11,11],#[-39,11,11,11,-39,11,11,11,11,11,11,11,11],#[11,-39,-39,11,11,11,11,11,11,11,11,11,11],#[11,11,-39,-39,11,11,11,11,11,11,11,11,11],#[11,11,11,-39,-39,11,11,11,11,11,11,11,11]]
def c : Array Nat := #[1,0,0,0,0,1,1,1,1,0,0,0,0]
def u : Array Nat := #[1,1,1,1,1,1,1,1,1,1,1,1,1]
def s0 : Array Nat := #[2,0,0,0,0,0,2,0,1,0,0,0,0]
def su : Array Nat := #[2,2,0,0,2,0,2,0,1,0,2,2,0]
def maximal : Array Nat := #[300,312,579,593,1155,1158,1164,2129,2328,2384,3078,3139,3340,3392,4152,4230,4268,4625,4656,4739,4768]

def dot (r : Array Int) (w : Array Nat) : Int :=
  ((List.range 13).map (fun i => r[i]! * Int.ofNat w[i]!)).sum

def energy (w z : Array Nat) : Nat :=
  ((List.range 13).map (fun i => ((List.range 13).map
    (fun j => if (adj[i]!).testBit j then w[i]!*z[j]! else 0)).sum)).sum

def maskMass (w : Array Nat) (m : Nat) : Nat :=
  ((List.range 13).map (fun i => if m.testBit i then w[i]! else 0)).sum

def indep (m : Nat) : Bool := (List.range 13).all
  (fun i => !(m.testBit i) || (adj[i]! &&& m)==0)

theorem literal_adjacency : ∀ i j : Fin 13,
    (adj[i.val]!).testBit j.val=true ↔ VegaColumns.registeredAdj 2 (fromFlat i) (fromFlat j) := by decide

theorem base_endpoint_numerators : ∀ i : Fin 38,
    0≤dot (base[i.val]!) c ∧ (if strict[i.val]! then 0<dot (base[i.val]!) u else 0≤dot (base[i.val]!) u) := by decide

theorem strict_low_endpoint_numerators : ∀ i : Fin 5,
    0<dot (low[i.val]!) c ∧ 0<dot (low[i.val]!) u := by decide

theorem half_capacities : ∀ i : Fin 13, s0[i.val]! ≤ 2*c[i.val]! ∧ su[i.val]! ≤ 2*u[i.val]! := by decide

theorem masses : c.toList.sum=5 ∧ u.toList.sum=13 ∧ s0.toList.sum=5 ∧ su.toList.sum=13 := by decide

theorem ordered_mixed_terms :
    energy c c=10 ∧ energy c u=23 ∧ energy u c=23 ∧ energy u u=56 ∧
    energy s0 s0=4 ∧ energy s0 su=6 ∧ energy su s0=6 ∧ energy su su=24 := by decide

theorem maximal_bounds : ∀ i : Fin 21, indep maximal[i.val]!
    ∧ maskMass c maximal[i.val]!≤2 ∧ maskMass u maximal[i.val]!≤5 := by decide

end VegaC00Sharp
#print axioms VegaC00Sharp.literal_adjacency
#print axioms VegaC00Sharp.base_endpoint_numerators
#print axioms VegaC00Sharp.strict_low_endpoint_numerators
#print axioms VegaC00Sharp.half_capacities
#print axioms VegaC00Sharp.masses
#print axioms VegaC00Sharp.ordered_mixed_terms
#print axioms VegaC00Sharp.maximal_bounds
