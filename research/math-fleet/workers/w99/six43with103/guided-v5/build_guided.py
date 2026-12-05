"""Generate the H3 proof's untrusted traversal hints; all closing Lean obligations stay in Checked."""
from pathlib import Path
import json,ast,re,sys,math,hashlib
b=Path(__file__).resolve().parent
# Reuse the numerical signed-row coverage test with no side effects from candidate experiments.
base=(b/'merge_boards.py').read_text().split('\ns={}\n')[0]
scope={'__file__':str(b/'merge_boards.py')};exec(compile(base,'merge_boards.py','exec'),scope)
data,kid,key,where,keys,cuts,board=[scope[x] for x in ('data','kid','key','where','keys','cut','board')]
here=b.parent/'w99fixed17/frontier/dual/mixed/after103';orig=next((b.parent/'local99/research/math-fleet/workers/w99/six43with103/candidate').glob('*.lean'));s=orig.read_text()
sha=lambda v:hashlib.sha256(v.encode()).hexdigest()
assert sha(s)=='466c3227ac6e862c23ae9c0e9c4e907bcf8c205ccd94820ac6d2ea4389274c2b'
out=b/'candidate';out.mkdir(exist_ok=True)
q={'boards':0,'board_rows':0,'states':0,'guided_nodes':0,'encoded_bits':0,'source_sha256':sha(s),'roots':[]}
tapes=[]
for ix in sorted(keys):
 start=where[keys[ix]];cut=cuts[ix];join={};visited=[]
 def emit(a):
  ok,num=board(a);assert ok,(ix,a);q['boards']+=1;q['board_rows']+=num;q['states']+=len(a)
 def arrange(i):
  visited.append(i);xs=[i];du=len(set(data[i][3]))!=len(data[i][3])
  for c in kid[i]:
   if key(c) in cut:continue
   ys=arrange(c);other=len(set(data[c][3]))!=len(data[c][3]);ag=False
   if len(xs)+len(ys)<=240:ag=(du==other) or board(xs+ys)[0]
   join[c]=ag
   if ag:xs=ys+xs
   else:emit(ys)
  return xs
 emit(arrange(start));join[start]=False
 z=0;bits=0
 for i in reversed(visited):
  deg=len(kid[i]);z=((z<<(deg+1))|((1<<deg)-1))<<1|int(join[i]);bits+=deg+2
 test=z
 for i in visited:
  assert test%2==join[i];test>>=1;d=(test^(test+1)).bit_length()-1;assert d==len(kid[i]);test>>=1+d
 assert test==0
 q['guided_nodes']+=len(visited);q['encoded_bits']+=bits;q['roots'].append([ix,len(visited),bits]);tapes.append(z)
print('all corrected boards and tape',q['boards'],q['board_rows'],q['states'],q['encoded_bits'],flush=True)
tab=json.loads((here/'budget47-table.json').read_text())['exceptions']
a=s.index('def extraJump ');end=s.index('\ndef findHint',a)
text='def extraEntries : Array (Nat × Nat) := #['
text+=',\n'.join(','.join('('+str(p)+','+str(d)+')' for p,d in tab[i:i+24]) for i in range(0,len(tab),24))+']\n'
text+='''def extraFind (p : Nat) : Nat → Nat → Nat → Option Nat
  | 0,_,_ => none
  | f+1,lo,hi =>
    if hi ≤ lo then none else
      let q := (lo+hi)/2
      let entry := extraEntries[q]?.getD (0,0)
      if p < entry.1 then extraFind p f lo q else
      if entry.1 < p then extraFind p f (q+1) hi else some entry.2
def extraJump (p : Nat) : Option Nat := extraFind p 16 0 extraEntries.size
'''
assert sorted(tab)==tab and len(tab)<2**16
s=s[:a]+text+s[end:]
# The original arithmetic and route kernels still determine admissibility. Only the untrusted constructor consumes this guide.
pos=s.index('namespace BudgetWalk.Market.Rebate\nopen Ambient Mask Book Lanes Prices Loss\nstructure Trace')
s=s[:pos]+s[pos:].replace('  picks : List Nat\n','  picks : List Nat\n  joinParent : Bool\n',1)
a=s.index('def explore (pool',pos);en=s.index('\ninductive Draft',a)
s=s[:a]+'''/- Each preorder node supplies one board-join bit and a unary child count.
The subsequent Checked proof verifies every row, bound, and outgoing child. -/
def exploreGuided (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) :
    Nat → Nat → Nat → List Nat → Nat → TreeTrace × Nat
  | 0,N,t,O,z => (.node ⟨⟨N,t,O⟩,N,0,N,false,[],[],false⟩ [],z)
  | k+1,N,t,O,z =>
    let attach := z%2 == 1
    let bits := z >>> 1
    let count := (bits ^^^ (bits+1)).log2
    let rest := bits >>> (count+1)
    let A := 3*O.prod
    let B := 2^t
    let U := BudgetWalk.cutoff A B O.length
    let L := max N (B/(A-B)+1)
    let H := 8*U
    if U≤L then (.node ⟨⟨N,t,O⟩,L,0,L,false,[],[],attach⟩ [],rest) else
      let xs := (collect pool L H O).getD []
      let ranked := (xs.filter (fun e => decide (e.p<U))).mergeSort (fun a b => decide (a.p≤b.p))
      let V := ((ranked[count]?).map Entry.p).getD U
      let children := (ranked.take count).reverse
      let window := xs.filter (fun e => decide (V≤e.p))
      let total := window.foldl (fun f e => f+fee e.j e.p) (bigFee O.length H)
      let delta := (2^256*A)-(2^256+1)*B
      let hard := (V<U) && decide (Loss.scale*delta ≤ 2^256*A*total)
      let bills := if hard then (choose ((2^256*A*total-Loss.scale*delta)/(2^256*A)+1)
        (options O window)).getD [] else []
      let sub := children.foldl (fun (a : List TreeTrace × Nat) e =>
        let T := t+((e.p+1)/e.w).log2
        let os := e.p::e.kept
        if cut (e.p+1) T os then a else
          let child := exploreGuided pool cut k (e.p+1) T os a.2
          (child.1::a.1,child.2)) ([],rest)
      (.node ⟨⟨N,t,O⟩,L,H,V,hard,bills,children.map Entry.p,attach⟩ sub.1.reverse,sub.2)
''' + s[en:]
s=s.replace('if acc.count+child.count ≤ cap && (decide child.row.key.O.Nodup == decide row.key.O.Nodup) then','if acc.count+child.count ≤ cap && child.row.joinParent then')
s=s.replace('(cap N t : Nat) (O : List Nat) : Parts :=\n  emit pool (arrange pool cap 48 (explore pool cut 48 N t O)) .nil','(cap N t : Nat) (O : List Nat) (guide : Nat) : Parts :=\n  emit pool (arrange pool cap 48 (exploreGuided pool cut 48 N t O guide).1) .nil')
s=s.replace('def proposeParts (k : Key) (cs : List Key) := Market.Rebate.certificate pool (cache cs) 240 k.N k.t k.O','def proposeParts (k : Key) (cs : List Key) (guide : Nat) := Market.Rebate.certificate pool (cache cs) 240 k.N k.t k.O guide')
s,n=re.subn(r'eval% proposeParts ck(\d+) cl(\d+)',lambda m:m.group(0)+' '+hex(tapes[int(m[1])]) if m[1]==m[2] else (_ for _ in ()).throw(ValueError()),s);assert n==len(tapes)==155
s=s.replace('(List.range (3*n)).all (fun i => seen.testBit i) &&','(seen == 2^(3*n)-1) &&')
s=s.replace('  simp only [Packet.ok,Bool.and_eq_true,List.all_eq_true] at ok\n  have mem := marked p.order (ok.1 i (List.mem_range.mpr hi))','  simp only [Packet.ok,Bool.and_eq_true,beq_iff_eq] at ok\n  have bit : (marks p.order).testBit i = true := by rw [ok.1,Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi\n  have mem := marked p.order bit')
assert 'mark' in s and 'ok.1 i (List.mem_range.mpr hi)' not in s
q['new_sha256']=sha(s);q['new_bytes']=len(s.encode());q['source_file']=orig.name
(out/orig.name).write_text(s);(b/'guide-statistics.json').write_text(json.dumps(q,indent=2)+'\n')
print(q['new_sha256'],q['new_bytes'],flush=True)
