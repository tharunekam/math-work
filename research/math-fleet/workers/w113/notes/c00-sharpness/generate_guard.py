"""Compare the finite endpoint data with the registered Vega graph and C00 branch."""
import argparse, ast, base64, hashlib, json, lzma, re
from pathlib import Path
here=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--bridge',type=Path,default=here.parents[1]/'bridge'/'H1Bridge.lean.xz.b64',
                    help='Raw Lean source or its registered .xz.b64 archive')
arg=parser.parse_args()
bridge_bytes=arg.bridge.read_bytes()
if arg.bridge.name.endswith('.xz.b64'):
    bridge_bytes=lzma.decompress(base64.b64decode(bridge_bytes))
assert hashlib.sha256(bridge_bytes).hexdigest()=='779ef99bcc022f339b1dd5bc6d901f0b261ee99d01c5e7ddc65dfcdd4fbad4c3'
bridge=bridge_bytes.decode()
extract=lambda expr: ast.literal_eval(re.search(expr+r' := (!\[[^\n]+)',bridge).group(1).replace('!','').replace('false','False').replace('true','True'))
adj=extract(r'def masks : Fin 13 → ℕ')
base=extract(r'def base : Fin 38 → Linear 13')
strict=extract(r'def strict : Fin 38 → Bool')
low=extract(r'def low : Fin 5 → Linear 13')
c=[1,0,0,0,0,1,1,1,1,0,0,0,0]; u=[1]*13
s0=[2,0,0,0,0,0,2,0,1,0,0,0,0];su=[2,2,0,0,2,0,2,0,1,0,2,2,0]
def mass(w,m): return sum(w[i] for i in range(13) if m&(1<<i))
def independent(m): return all(not(m & (1<<i) and m & adj[i]) for i in range(13))
fam=[m for m in range(8192) if independent(m)]
maxs=sorted(m for m in fam if not any(m!=n and m&n==m for n in fam))
masks=[sum((a<0)<<i for i,a in enumerate(row)) for row in base[13:34]]
assert sorted(masks)==maxs and len(fam)==177
dot=lambda a,b:sum(x*y for x,y in zip(a,b,strict=True))
E=lambda x,y:sum(x[i]*y[j] for i in range(13) for j in range(13) if adj[i]>>j&1)
ratio=[[E(c,c),25],[E(c,u),65],[E(u,u),169],[E(s0,s0),100],[E(s0,su),260],[E(su,su),676]]
assert ratio==[[10,25],[23,65],[56,169],[4,100],[6,260],[24,676]]
assert all(dot(r,c)>=0 and (dot(r,u)>0 if t else dot(r,u)>=0) for r,t in zip(base,strict,strict=True))
assert all(dot(r,c)>0 and dot(r,u)>0 for r in low)
assert all(s0[k] <= 2*c[k] and su[k]<=2*u[k] for k in range(13))
assert sum(s0)==5 and sum(su)==13
def bounds(w):return max(mass(w,m) for m in fam)
assert (bounds(c),bounds(u))==(2,5)
notes={'ordered_mixed_numerators_and_denominators':ratio,'original_masks':adj,'independent_subsets':len(fam),
'maximal_original_independent_masks':masks,'maximum_masses':[[2,5],[5,13]],'base_c_numerators':[dot(r,c) for r in base],
'base_u_numerators':[dot(r,u) for r in base],'base_strict':strict,'low_c_numerators':[dot(r,c) for r in low],
'low_u_numerators':[dot(r,u) for r in low],'reference_flat_bridge_sha256':hashlib.sha256(bridge.encode()).hexdigest(),
'canonical_low_pairs':[[i for i,a in enumerate(r) if a==-39] for r in low],'fractional_half_numerators':[s0,su]}
(here/'endpoint-check.json').write_text(json.dumps(notes,indent=2)+'\n')
lean=lambda a:'#['+','.join(lean(x) if isinstance(x,list) else str(x).lower() for x in a)+']'
source='''import ColumnEmbeddings

namespace VegaC00Sharp

def fromFlat (i : Fin 13) : VegaColumns.Vertex 2 :=
  if h : i.val<5 then .inl ⟨i.val,h⟩ else .inr ⟨i.val-5,by omega⟩
private instance (x y : VegaColumns.Vertex 2) : Decidable (VegaColumns.registeredAdj 2 x y) := by
  cases x <;> cases y <;> unfold VegaColumns.registeredAdj <;> infer_instance

'''
for name,typ,v in [('adj','Array Nat',adj),('base','Array (Array Int)',base),('strict','Array Bool',strict),('low','Array (Array Int)',low),('c','Array Nat',c),('u','Array Nat',u),('s0','Array Nat',s0),('su','Array Nat',su),('maximal','Array Nat',masks)]:
 source+=f'def {name} : {typ} := {lean(v)}\n'
source+='''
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
'''
(here/'C00SharpGuard.lean').write_text(source)
print(notes['low_c_numerators'],notes['low_u_numerators'], notes['reference_flat_bridge_sha256'])
