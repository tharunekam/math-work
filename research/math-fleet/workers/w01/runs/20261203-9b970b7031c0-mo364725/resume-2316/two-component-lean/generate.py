"""Emit data and small kernel certificates for the two-component incidence lemma."""
from itertools import combinations, product
from pathlib import Path
from math import gcd,lcm
from functools import reduce
import sympy as sp

out=Path(__file__).parent
V=[(i,j) for i in range(4) for j in range(-3,4) if 0<abs(i)+abs(j)<=3 and (i>0 or j>0)]
ED=[(0,0),(1,0),(-1,0),(0,1),(0,-1)]
def code(v):
    if v==(0,0): return 0
    if v in V: return V.index(v)+1
    return -V.index(tuple(-x for x in v))-1
def fc(a,b,c):
    return code(tuple(a[i]-b[i]+c[i] for i in range(2)))
def raw(edge):
    ab,ac,ad,bc,bd,cd=[ED[i] for i in edge]
    return [fc(bc,bd,cd),-fc(ac,ad,cd),fc(ab,ad,bd),-fc(ab,ac,bc)]
def net(p):
    return tuple(p.count(i)-p.count(-i) for i in range(1,13))
def sig(p):
    return sum(1<<(abs(x)-1) for x in {abs(x) for x in p if x})
allp={}
for edge in product(range(5),repeat=6):
    r=tuple(sorted(raw(edge)))
    allp.setdefault(r,edge)
records=sorted(allp)
def vec(t):return '['+','.join(map(str,t))+']'
def val(x):return f'({x})' if x<0 else str(x)
def cases(name,title,rows,default):
    return f'def {name} : {title}\n'+''.join('  | '+', '.join(map(str,a))+f' => {b}\n' for a,b in rows)+f'  | {default}\n\n'
def array(name,typ,it):
    return f'def {name} : Array ({typ}) := #[\n'+',\n'.join(it)+'\n]\n\n'
pre='namespace W01MO364725.TwoComponent\n\n'
end='\nend W01MO364725.TwoComponent\n'
s='import Mathlib.Data.Fintype.Basic\nimport Mathlib.Tactic.FinCases\nimport Mathlib.Data.List.Sort\n'+pre+'set_option maxRecDepth 20000\nset_option maxHeartbeats 0\n'
s+=array('types','Int × Int',(f'({x},{y})' for x,y in V))
s+=array('labels','Int × Int',(f'({x},{y})' for x,y in ED))
s+=cases('signedType','Int → Int → Int',[((x,y),str(code((x,y)))) for x in range(-3,4) for y in range(-3,4) if abs(x)+abs(y)<=3], '_, _ => 0')
s+='''
def decode (c : Int) : Int × Int :=
  if c = 0 then (0,0) else
    let v := types[c.natAbs-1]!
    if c > 0 then v else (-v.1,-v.2)

def face (a b c : Fin 5) : Int × Int :=
  let x := labels[a.val]!
  let y := labels[b.val]!
  let z := labels[c.val]!
  (x.1-y.1+z.1, x.2-y.2+z.2)

def faceCode (a b c : Fin 5) : Int :=
  let v := face a b c
  signedType v.1 v.2

theorem face_exact : ∀ a b c : Fin 5, decode (faceCode a b c) = face a b c := by decide

/-- Edges ab, ac, ad, bc, bd, cd. Entries are in the actual omitted-vertex order. -/
def tetra (a b c d e f : Fin 5) : List Int :=
  [faceCode d e f,-faceCode b c f,faceCode a c e,-faceCode a b d]

def ordered (a b c d e f : Fin 5) := List.insertionSort (· ≤ ·) (tetra a b c d e f)

'''
s+=array('patterns','List Int',(vec(x) for x in records))
s+=cases('patternId','List Int → Nat',[((vec(p),),str(i)) for i,p in enumerate(records)],'_ => 0')
s+='''
def selected (m : Nat) (i : Nat) : Bool := m.testBit i

/-- Every face, even one which cancels in the projected relation, must be present. -/
def fits (m : Nat) (p : List Int) : Bool :=
  p.all (fun x => x == 0 || selected m (x.natAbs-1))

def coeff (p : List Int) (i : Fin 12) : Int :=
  let j : Int := i.val + 1
  (p.count j : Int) - (p.count (-j) : Int)

def term (w : Array Int) (c : Int) : Int :=
  if c > 0 then w[c.natAbs-1]! else if c < 0 then -w[c.natAbs-1]! else 0

def evalW (w : Array Int) (p : List Int) : Int := (p.map (term w)).sum

def lookupOK (a b c d e f : Fin 5) : Bool :=
  let t := ordered a b c d e f
  patternId t < patterns.size && patterns[patternId t]! == t

#print axioms face_exact
'''
(out/'DuoBase.lean').write_text(s+end)
print('actual sorted patterns',len(records))
def det(v,w):return v[0]*w[1]-v[1]*w[0]
def primitive(x):
    den=lcm(*[int(z.q) for z in x])
    y=[int(den*z) for z in x]
    g=reduce(gcd,y,0)
    return [v//abs(g) for v in y]
surv=sum(1<<i for i in [1,3,7,8,9,10])
weights=[]; obstacles=[]; bymask={}; eligible=[]
for m in range(4096):
    ids=[i for i in range(12) if m>>i&1]
    ds=[abs(det(V[a],V[b])) for a,b in combinations(ids,2)]
    if reduce(gcd,ds,0)!=1 or 1 in ds:continue
    eligible.append(m)
    if m==surv:continue
    rs=sorted({tuple(net(p)[i] for i in ids) for p in records if sig(p)&~m==0})
    mat=sp.Matrix(rs)
    found=False
    for w0 in mat.nullspace():
        w=primitive(w0)
        w=tuple(w[ids.index(j)] if j in ids else 0 for j in range(12))
        for a,b,c in combinations(ids,3):
            u=tuple({a:det(V[b],V[c]),b:det(V[c],V[a]),c:det(V[a],V[b])}.get(i,0) for i in range(12))
            if sum(x*y for x,y in zip(w,u)):
                if w not in weights:weights.append(w)
                if u not in obstacles:obstacles.append(u)
                bymask[m]=(weights.index(w),obstacles.index(u));found=True;break
        if found:break
    assert found,m
print('survivor',surv,'candidates',len(eligible),'excluded',len(bymask),'weights',len(weights),'obstacles',len(obstacles))
# The table gives all and only the row support masks on which a given functional
# can detect a real face pattern. Computing this once per distinct weight avoids
# multiplying the tetra enumeration by the number of eligible masks.
def dot(w,p):return sum(i*j for i,j in zip(w,net(p)))
bad=[sorted({sig(p) for p in records if dot(w,p)}) for w in weights]
# Every smaller mask in such a list renders all supersets redundant.
bad=[[x for x in l if not any(y!=x and y & ~x == 0 for y in l)] for l in bad]
s='import DuoBase\n'+pre+'set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
s+=array('weights','Array Int',('#'+vec(w) for w in weights))
s+=array('violations','Array Int',('#'+vec(w) for w in obstacles))
s+=array('badMasks','List Nat',(vec(w) for w in bad))
s+=cases('witnessId','Nat → Nat × Nat',[((m,),f'({i},{j})') for m,(i,j) in bymask.items()],'_ => (0,0)')
s+=f'def survivor : Nat := {surv}\n\n'
s+='''
def indices := List.range 12
def tvec (i : Nat) := types[i]!
def minor (i j : Nat) : Int := (tvec i).1*(tvec j).2-(tvec i).2*(tvec j).1
def dets (m : Nat) : List Nat :=
  let inds := indices.filter (selected m)
  inds.flatMap (fun i => (inds.filter (fun j => i<j)).map (fun j => (minor i j).natAbs))
def candidate (m : Nat) : Bool :=
  let ds := dets m
  ds.foldl Nat.gcd 0 == 1 && !(ds.contains 1)
def supported (m : Nat) (z : Array Int) : Bool :=
  indices.all (fun i => z[i]! == 0 || selected m i)
def vectorDot (a b : Array Int) : Int := (indices.map (fun i => a[i]!*b[i]!)).sum
def physical (z : Array Int) : Int × Int :=
  ((indices.map (fun i => z[i]!*(tvec i).1)).sum,
   (indices.map (fun i => z[i]!*(tvec i).2)).sum)
def blocked (m : Nat) (i : Nat) : Bool :=
  badMasks[i]!.any (fun bad => bad &&& m == bad)
def witnessOK (m : Nat) : Bool :=
  let (wi,zi) := witnessId m
  let w := weights[wi]!
  let z := violations[zi]!
  wi < weights.size && zi < violations.size && !blocked m wi &&
    supported m z && physical z == (0,0) && vectorDot w z != 0
def maskOK (m : Nat) := !candidate m || m == survivor || witnessOK m
def singleMask (v : Int) : Nat := if v = 0 then 0 else (1 <<< (v.natAbs-1))
def faceMask : List Int → Nat
  | [] => 0
  | v :: vs => singleMask v ||| faceMask vs
/-- If a pattern is detected by this weight, then a listed forbidden mask is
contained in its *actual* face support. -/
def badOK (i : Nat) (t : List Int) : Bool :=
  evalW weights[i]! t == 0 || blocked (faceMask t) i

'''
(out/'DuoData.lean').write_text(s+end)
