"""Generate kernel-checkable tables for the frozen six integer similarities."""
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
here = Path(__file__).resolve().parent
original = here.parent / 'planar'
source = (original / 'six-lists.json').read_bytes()
assert sha256(source).hexdigest() == 'c8058bd660642b37af55814dc715e2ec24e98fcfc754900a601f0e978bec0cea'
config = json.loads(source)

def put(name, text):
    (here / (name+'.lean')).write_text(text.rstrip()+'\n')

pairs = sorted(combinations(range(15),2), key=lambda t:t[::-1])
triples = sorted(combinations(range(15),3), key=lambda t:t[::-1])
index = {p:i for i,p in enumerate(pairs)}
tables = {s:[0]*105 for s in ['cup3','cup4','cap4','cap5','depth3','depth4','depth5']}
tables['signs'] = [0]*455
caps = []
perms = []
inverse_perms = []
for j,pts in enumerate(config['coordinates']):
    v = config['maps'][j]
    a,b,c,d = (v[k] for k in 'ABCD')
    unordered = [(a*x+b*y,c*x+d*y) for x,y in config['seed']]
    order = sorted(range(15),key=lambda i:unordered[i][0])
    assert [unordered[i] for i in order] == list(map(tuple,pts))
    perms.append(order); inverse_perms.append([order.index(i) for i in range(15)])
    def area(s):
        (x,y),(u,v),(a,b)=(pts[i] for i in s)
        return (u-x)*(b-y)-(v-y)*(a-x)
    turns = {t:area(t)>0 for t in triples}
    assert all(area(t)!=0 for t in triples)
    for i,t in enumerate(triples):
        if turns[t]: tables['signs'][i]|=1<<j
    negative_fives=[]
    for length in (3,4,5):
        for t in combinations(range(15),length):
            signs=[turns[q] for q in zip(t,t[1:],t[2:])]
            endpoint=index[t[0],t[-1]]
            if all(signs) and length<5: tables['cup'+str(length)][endpoint]|=1<<j
            if not any(signs):
                tables['depth'+str(length)][index[t[-2:]]]|=1<<j
                if length>=4: tables['cap'+str(length)][endpoint]|=1<<j
                if length==5 and not any(turns[q] for q in combinations(t,3)): negative_fives.append(t)
    caps.append(negative_fives[0])

def pack(v,width):
    assert all(0<=k<1<<width for k in v)
    return hex(sum(k<<(width*i) for i,k in enumerate(v)))

def lookup(v,index):
    parts=[pack(v[i:i+16],6) for i in range(0,len(v),16)]
    def tree(lo,hi):
        if hi-lo==1:return parts[lo]
        mid=(lo+hi)//2
        return f'(if q < {mid} then {tree(lo,mid)} else {tree(mid,hi)})'
    return f'  let j := {index}\n  let q := j >>> 4\n  let word : Nat := {tree(0,len(parts))}\n  (word >>> (6*(j &&& 15))) &&& 63\n'

s='import Init\nnamespace W386SixCover.Data\n\n'
for k,v in tables.items():
    s+=f'def {k} (i : Nat) : Nat :=\n'+lookup(v,'i')+'\n'
put('SixData',s+'end W386SixCover.Data')
s=(original/'PlanarBits.lean').read_text().split('def pair ',1)[1]
s='''import SixData
import PlanarWitness
namespace W386SixCover
abbrev Point := W386Planar.Point
abbrev Model := Fin 6
abbrev Coloring := W386Planar.Coloring
abbrev Packet := W386Planar.Packet
abbrev Outcome := W386Planar.Outcome
def pair '''+s.replace('2^48','2^6').replace('W386Planar','W386SixCover')
put('SixBits',s)
for name in ['Mask2','Mask3','Mask4',*[f'Five{i}' for i in range(5)],'Mask5','Mask6','Sound']:
    s=(original/f'Planar{name}.lean').read_text().replace('W386Planar','W386SixCover').replace('import Planar','import Six')
    if name=='Mask6':
        s=s.replace('import SixDepthData','import SixBits')
        s=s.replace('private def depthBad', ''.join(f'def depth{k} (a b : Point) := Data.depth{k} (pair a b)\n' for k in (3,4,5))+'\nprivate def depthBad')
    put('Six'+name,s)

def split_counts():
    s4=''.join(f'import SixFour{i}\n' for i in range(5))+'namespace W386SixCover\n'
    for group in range(5):
        text='import SixBits\nnamespace W386SixCover\n'
        for a in range(3*group,3*group+3):
            text+=f'theorem fourAt{a} : ∀ b : Point, ({a} : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → fourBad {a} b c d = 0 := by decide +kernel\n'
        put('SixFour'+str(group),text+'end W386SixCover')
    s4+='theorem fourOK : ∀ a b : Point, a < b → ∀ c : Point, b < c → ∀ d : Point, c < d → fourBad a b c d = 0 := by\n  intro a\n  match a with\n'
    s4+=''.join(f'  | ⟨{a},_⟩ => exact fourAt{a}\n' for a in range(15))
    put('SixMask4',s4+'  | ⟨n+15,h⟩ => omega\nend W386SixCover')
    for a in range(15):
        statement=f'theorem fiveAt{a} : ∀ b : Point, ({a} : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad {a} b c d e = 0 := by decide +kernel'
        put('SixFive'+str(a),'import SixBits\nnamespace W386SixCover\n'+statement+'\nend W386SixCover')
    s5=(here/'SixMask5.lean').read_text()
    s5=''.join(f'import SixFive{i}\n' for i in range(15))+s5[s5.index('namespace W386SixCover'):]
    put('SixMask5',s5)
split_counts()

def flat(name,typ,dom,values):
    return f'def {name} (i : {dom}) : {typ} :=\n  match i.val with\n'+''.join(f'  | {i} => {v}\n' for i,v in enumerate(values[:-1]))+f'  | _ => {values[-1]}\n\n'
def nested(name,typ,rows):
    s=''
    for i,v in enumerate(rows):s+=flat(name+str(i),typ,'Point',v)
    s+=f'def {name} (j : Model) (p : Point) : {typ} :=\n  match j.val with\n'+''.join(f'  | {i} => {name}{i} p\n' for i in range(5))+f'  | _ => {name}5 p\n\n'
    return s
s='import SixBits\nimport PlanarGeometry\nnamespace W386SixCover\n\n'
for name,i in [('seedX',0),('seedY',1)]:
    s+=flat(name,'Int','Point',[v[i] for v in config['seed']])
for name in 'ABCD':
    s+=flat('matrix'+name,'Int','Model',[v[name] for v in config['maps']])
s+=nested('reindex','Point',perms)+nested('unindex','Point',inverse_perms)
s+=nested('X','Int',[[p[0] for p in row] for row in config['coordinates']])
s+=nested('Y','Int',[[p[1] for p in row] for row in config['coordinates']])
for i in range(5):
    s+=flat('cap'+str(i),'Point','Model',[c[i] for c in caps])
s+='''def view (j : Model) : Coloring := W386Planar.oriented (X j) (Y j)

theorem seed_transform : ∀ (j : Model) (p : Point),
    X j p = matrixA j * seedX (reindex j p) + matrixB j * seedY (reindex j p) ∧
    Y j p = matrixC j * seedX (reindex j p) + matrixD j * seedY (reindex j p) := by decide +kernel

theorem reindex_inverse : ∀ (j : Model) (p : Point),
    unindex j (reindex j p) = p ∧ reindex j (unindex j p) = p := by decide +kernel

theorem similarity : ∀ j : Model,
    matrixA j * matrixC j + matrixB j * matrixD j = 0 ∧
    matrixA j ^ 2 + matrixB j ^ 2 = matrixC j ^ 2 + matrixD j ^ 2 ∧
    matrixA j * matrixD j - matrixB j * matrixC j ≠ 0 := by decide +kernel

def Checked (j : Model) : Prop :=
  ∀ a b : Point, a < b → ∀ c : Point, b < c →
    W386Planar.det (X j) (Y j) a b c ≠ 0 ∧ model j a b c = view j a b c
instance (j : Model) : Decidable (Checked j) := inferInstanceAs (Decidable (∀ a b : Point, a < b → ∀ c : Point, b < c →
    W386Planar.det (X j) (Y j) a b c ≠ 0 ∧ model j a b c = view j a b c))

end W386SixCover
'''
put('SixViews',s)
for i in range(6):
    put('SixView'+str(i),f'import SixViews\nnamespace W386SixCover\ntheorem checked{i} : Checked {i} := by decide +kernel\nend W386SixCover')
s='import SixMask2\nimport SixMask3\nimport SixMask4\nimport SixMask5\nimport SixMask6\nimport SixSound\nimport PlanarTransfer\n'+''.join(f'import SixView{i}\n' for i in range(6))+'namespace W386SixCover\n\n'
s+='''private theorem viewChecks : Checks := ⟨pairOK,threeOK,fourOK,fiveOK,noNegativeSix⟩

private theorem checked (j : Model) : Checked j := by
  match j with
'''+''.join(f'  | ⟨{i},_⟩ => exact checked{i}\n' for i in range(6))+'''  | ⟨n+6,h⟩ => omega

private theorem growing : ∀ j : Model, ∀ a b : Point, a < b → X j a < X j b := by decide +kernel
private theorem capCertified : ∀ j : Model, W386Planar.NegativeFive (view j)
    (cap0 j) (cap1 j) (cap2 j) (cap3 j) (cap4 j) := by decide +kernel

theorem six_cover : ∀ k : Fin 3, ∀ d : Fin 16,
    ∃ j : Fin 6, W386Planar.FixedSigns (view j) k d := by decide +kernel

theorem view_properties (j : Fin 6) :
    (∀ a b : Point, a < b → X j a < X j b) ∧
    (∀ a b c : Point, a < b → b < c → W386Planar.det (X j) (Y j) a b c ≠ 0) ∧
    W386Planar.Packet (view j) ∧
    (∃ a b c d e, W386Planar.NegativeFive (view j) a b c d e) ∧ ¬ W386Planar.Outcome (view j) ∧
    ∀ q : Fin 6 → Point, (∀ a b, a < b → q a < q b) →
      ∃ a b c d : Fin 6, a < b ∧ b < c ∧ c < d ∧
        (W386Planar.StrictInterior (X j) (Y j) (q b) (q a) (q c) (q d) ∨
         W386Planar.StrictInterior (X j) (Y j) (q c) (q a) (q b) (q d)) := by
  have gp : ∀ a b c : Point, a < b → b < c → W386Planar.det (X j) (Y j) a b c ≠ 0 :=
    fun a b c ab bc => (checked j a b ab c bc).1
  have agree : W386Planar.Agree (model j) (view j) := fun a b c ab bc => (checked j a b ab c bc).2
  have pk := W386Planar.transferPacket agree (packet viewChecks j)
  have av := W386Planar.transferAvoids agree (avoids viewChecks j)
  exact ⟨growing j,gp,pk,⟨_,_,_,_,_,capCertified j⟩,av,W386Planar.sixHasInterior (X j) (Y j) gp pk av⟩
end W386SixCover
'''
put('SixCover',s)
put('SixAudit','import SixCover\n'+''.join('#print axioms W386SixCover.'+k+'\n' for k in ['six_cover','view_properties','seed_transform','reindex_inverse','similarity']))
