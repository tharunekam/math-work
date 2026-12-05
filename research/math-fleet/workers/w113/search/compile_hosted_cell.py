"""Lower a complete hosted Vega endpoint partition, with a separate exact integer replay.

The source solver appends both signs of each branch. Lean's context suppresses
repeated rows after row 37. Each Farkas witness is reindexed and checked under
the actual target context before its affine selector and Lean literals are emitted.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement
from math import lcm,gcd
from pathlib import Path
import argparse, hashlib, json, os, re, shutil, sys, time

ROOT=Path(__file__).resolve().parent
from itertools import combinations

def bit(mask,i):return mask>>i&1

def indicator(a):return [int(x in a) for x in range(13)]

def getbase(c):
 R=[[int(j==i) for j in range(13)] for i in range(13)]
 indep={m for m in range(8192) if not any(bit(m,i)*bit(m,j) for i,j in EDGES)}
 R.extend([2-5*bit(m,j) for j in range(13)] for m in sorted(indep) if all(m|1<<i not in indep for i in range(13) if not bit(m,i)))
 R.extend([int(j==a)-int(j==b) for j in range(13)] for a,b in [(5,6),(5,8),(8,9)])
 R.append([-1]*5+[1]*8);extra=[]
 for (a,b),code in zip([x for x in combinations(range(5),2) if x not in set(EDGES)],format(c,'05b')):
  core=indicator([a,b]);h=[50*x-11 for x in core]
  if code=='1':
   avail={a,b}|{j for j in range(5,13) if (a,j) not in EDGES and (b,j) not in EDGES}
   R.append([1-2*x for x in indicator(avail)]);extra.append(h)
  else:R.append([-x for x in h])
 return R+extra

def nat(i):
    assert i >= 0
    return str(i) if i < 100000 else hex(i)

def vec(v):
    return '![' + ','.join(str(i) for i in v) + ']'

class WireWriter:
    def __init__(self):self.buf=bytearray()
    def u(self,x):
        assert type(x)is int and x>=0
        while x>=128:self.buf.append((x&127)|128);x>>=7
        self.buf.append(x)
    def z(self,x):self.u(2*x if x>=0 else -2*x-1)
    def vector(self,v):
        m=sum(1<<j for j,x in enumerate(v)if x);self.u(m)
        for x in v:
            if x:self.z(x)
    def decomp(self,terms):
        ts=[(int(i),Fraction(v))for i,v in terms if Fraction(v)];assert all(v>0 for _,v in ts)
        common=lcm(*(v.denominator for _,v in ts))if ts else 1
        self.u(2*len(ts)+int(common!=1))
        if common!=1:self.u(common)
        for i,v in ts:self.u(i);self.u(int(v*common))

def row_cache(p):
    D = p['denominator']
    tags, extras = 0, []
    for i, row in enumerate(p['coefficients']):
        if all(j == i or z == 0 for j, z in enumerate(row)) and 0 <= row[i] <= D:
            value = row[i]
            if value == 0:
                tag = 0
            elif value == D:
                tag = 1
            else:
                tag = 2 + len(extras)
                extras.append('.diag ' + nat(value))
        else:
            bits = 1 + max(abs(v).bit_length() for v in row)
            bias = 2 ** (bits - 1)
            packed = sum((v + bias) << (bits * j) for j, v in enumerate(row))
            assert [((packed >> (bits*j)) % (2**bits)) - bias for j in range(13)] == row
            writer = WireWriter()
            for direction in p['row_capacity_identities'][i]:
                writer.decomp(direction)
            tag = 2 + len(extras)
            extras.append(f'.raw {bits} {nat(packed)} {len(writer.buf)} {nat(int.from_bytes(writer.buf, "little"))}')
        assert tag < 16
        tags += tag << (4*i)
    return f'⟨{D},{nat(p["numerator"])},{nat(tags)},[' + ','.join(extras) + ']⟩'

def emit_cell(data, numeric=None):
    code, root = data['outer_cell'], data['root']
    nodes = {n['id']: n for n in data['nodes']}
    assert numeric is not None
    assert len(nodes) == len(data['nodes'])
    ns = f'W113Vega13.C{code:02}'
    out = [f'namespace {ns}', 'open QuadraticCertificate FlatCases', f'def t{root} := roots {code} true']
    postorder = []
    def walk(i):
        n = nodes[i]
        if n['kind'] == 'split':
            a, b = n['nonnegative'], n['negative']
            out.extend([f'def l{i} : Linear 13 := {vec(n["coefficients"])}',
                f'def t{a} := AffineClosure.positive t{i} l{i}',
                f'def t{b} := AffineClosure.negative t{i} l{i}'])
            walk(a)
            walk(b)
        else:
            assert n['kind'] in ['affine_selector', 'linear_contradiction']
        postorder.append(i)
    walk(root)
    assert len(postorder) == len(set(postorder)) == len(nodes)
    out.extend([f'end {ns}', ''])
    for i in postorder:
        n = nodes[i]
        if n['kind'] == 'split':
            continue
        if n['kind'] == 'linear_contradiction':
            terms = [(int(j), Fraction(v)) for j,v in n['terms']]
            den = lcm(*(v.denominator for _,v in terms))
            assert all(v > 0 for _,v in terms)
            pairs = ','.join(f'({int(v*den)},{j+1})' for j,v in terms)
            kind = 'negativeTotal' if n['contradiction'] == 'negative_total' else 'strictPositiveZero'
            out.extend([f'namespace {ns}.N{i}', 'open AffineClosure AffineCapacity FlatCases',
                f'local instance : NeZero (withTotal t{i}).length := ⟨by decide +kernel⟩',
                f'def witness : Implication (withTotal t{i}).length := ⟨{den},[{pairs}]⟩',
                f'theorem certificate : check t{i} .{kind} witness = true := by decide +kernel',
                f'theorem conclusion : AffineWireTree.Solves t{i} goal := by', '  intro x hx hs hc',
                f'  exact (checkClosure_sound t{i} .{kind} witness x hx hs hc certificate).elim',
                f'end {ns}.N{i}', ''])
            continue
        c = n['certificate']
        ps, pts, sqs = c['policies'], [], []
        for g in c['nonnegative_terms']:
            weight = nat(g['numerator'])
            if g['kind'] == 'linear_product':
                j, k = g['indices']
                pts.append(f'({weight},{j},{k})')
            else:
                assert g['kind'] == 'square'
                sqs.append(f'({weight},{vec(g["linear_coefficients"])})')
        sc = int(numeric[i]['minimal_scale'])
        assert all(p['numerator'] * sc % (p['denominator']**2) == 0 for p in ps)
        out.extend([f'namespace {ns}.N{i}', 'open QuadraticCertificate FlatCases CachedLeaf',
            f'abbrev f := form t{i}', f'local instance : NeZero t{i}.length := ⟨by decide +kernel⟩',
            f'def p : Fin {len(ps)} → CachedRows.Data := ![' + ','.join(map(row_cache, ps)) + ']',
            f'def pts : List (ProductTerm t{i}.length) := [' + ','.join(pts) + ']',
            'def sqs : List (SquareTerm 13) := [' + ','.join(sqs) + ']',
            f'def scale : ℕ := {nat(sc)}', f'def width : ℕ := {numeric[i]["minimal_guard_bits"]}',
            'theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel',
            'theorem caps : capOK f p = true := by decide +kernel',
            'theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel',
            'theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel',
            f'theorem conclusion : AffineWireTree.Solves t{i} goal := by',
            '  intro x hx hs hc',
            '  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)',
            f'end {ns}.N{i}', ''])
    out.extend([f'namespace {ns}', 'open FlatCases'])
    for i in postorder:
        n = nodes[i]
        proof = f'AffineWireTree.combine t{i} l{i} goal solve{n["nonnegative"]} solve{n["negative"]}' if n['kind'] == 'split' else f'N{i}.conclusion'
        out.append(f'theorem solve{i} : AffineWireTree.Solves t{i} goal := {proof}')
    out.extend([f'theorem solved : ChildRouter.SolvesCell {code} := CanonicalCaseTable.transfer {code} true solve{root}',
                f'end {ns}', '', f'#print axioms {ns}.solved', ''])
    return '\n'.join(out), len(numeric), sum(len(n.get('certificate', {}).get('policies', [])) for n in nodes.values())


N=13; MON=tuple(combinations_with_replacement(range(N),2));UNIT=(1,)*N
EDGES=((0,2),(0,3),(1,3),(1,4),(2,4),(0,5),(0,8),(1,5),(1,8),(2,6),(2,9),(3,6),(3,9),(4,7),(4,10),(5,6),(6,7),(7,8),(8,9),(9,10),(5,10),(5,11),(7,11),(9,11),(11,12),(6,12),(8,12),(10,12))
S2=tuple(1+(i!=j) for i,j in MON);DEN=tuple(50*int((i,j) in EDGES)-4*s for (i,j),s in zip(MON,S2))
@lru_cache(48000)
def rational(x):return Fraction(x)
@lru_cache(6000)
def product(r,s):return tuple(r[i]*s[j]+(r[j]*s[i] if i!=j else 0) for i,j in MON)
@lru_cache(3000)
def matrix_and_margin(mask,pivot):
 assert 0<=mask<8192 and 0<=pivot<N and not mask>>pivot&1
 mat=tuple(tuple(1-2*(mask>>j&1) if i==pivot else 2*int((i==j) and (mask>>i&1)) for j in range(N)) for i in range(N));assert all(sum(r[i] for r in mat)==1 for i in range(N))
 q=[4*t for t in S2]
 for i,j in EDGES:
  if not any(mat[i]) or not any(mat[j]):continue
  ab=product(mat[i],mat[j]);q=[x-50*y for x,y in zip(q,ab)]
 return mat,tuple(q)
def form(n):return tuple(n['form']) if 'form' in n else tuple(2*(n['mask']>>j&1)-1 for j in range(N))
def checked_projection(items,mapping,rows,target):
 sums=defaultdict(Fraction)
 for ix,q in items:
  v=rational(q);assert type(ix) is int and 0<=ix<len(mapping) and v>=0
  if v:sums[mapping[ix]]+=v
 den=lcm(*(v.denominator for v in sums.values()));total=[0]*N
 for i,v in sums.items():
  a=v.numerator*(den//v.denominator)
  for j,r in enumerate(rows[i]):total[j]+=a*r
 assert total==[den*x for x in target]
 return [[i,str(v)] for i,v in sorted(sums.items())]
def coefs(C):return [{'coefficients':r} for r in C]
def digest(f):
 h=hashlib.sha256()
 with f.open('rb') as fp:
  for b in iter(lambda:fp.read(1048576),b''):h.update(b)
 return h.hexdigest()
def integer(q,sc):return q.numerator*(sc//q.denominator)
def aff(n,rows,mapping):
 w=[rational(t[2]) for t in n['policies']];z=[rational(t[-1]) for t in n['terms']];assert sum(w)==1 and min(w)>0 and all(k>=0 for k in z)
 sc=lcm(*(k.denominator for k in w+z));res=[0]*len(MON);ps=[];terms=[];pairs=defaultdict(int)
 for (mask,piv,_,low,high),weight in zip(n['policies'],w):
  a=integer(weight,sc);M,g=matrix_and_margin(mask,piv);cap=[]
  for i in range(N):
   r=M[i]
   if i==piv:
    lo=checked_projection(low,mapping,rows,r);hi=checked_projection(high,mapping,rows,[2*int(i==j)-x for j,x in enumerate(r)]);cap.append([lo,hi])
   else:cap.append([[[i,'2']] if r[i] else [],[] if r[i] else [[i,'2']]])
  ps.append({'coefficients':list(map(list,M)),'denominator':2,'numerator':a,'row_capacity_identities':cap})
  for k,gk in enumerate(g):res[k]+=a*gk
 for t,v in zip(n['terms'],z):
  if not v:continue
  a=integer(v,sc)
  if t[0]=='density':g=DEN;terms.append({'kind':'density','numerator':a})
  elif t[0]=='square':h=tuple(t[1]);assert len(h)==13 and all(type(k) is int for k in h);g=product(h,h);terms.append({'kind':'square','linear_coefficients':h,'numerator':a})
  else:
   i,j=t[:2];assert 0<=i<=j<len(mapping);i,j=sorted([mapping[i],mapping[j]]);g=product(rows[i],rows[j]);pairs[i,j]+=a
  for k,gk in enumerate(g):res[k]-=4*a*gk
 assert not any(res),'quadratic coefficient mismatch'
 terms.extend({'kind':'linear_product','indices':[i,j],'numerator':a} for (i,j),a in sorted(pairs.items()));return {'policies':ps,'nonnegative_terms':terms}

class IndexedNodes:
 """Index one registered JSON proof without retaining its large leaf objects."""
 def __init__(self,path):
  import mmap
  self.handle=path.open('rb');self.data=mmap.mmap(self.handle.fileno(),0,access=mmap.ACCESS_READ)
  self.offsets={};self.splits={};self.metadata={};self.buffer='';self.base=0;self.at=0;self.eof=False;self.decoder=json.JSONDecoder()
  self.expect('{')
  while self.peek()!='}':
   name=self.read();assert type(name) is str and name not in self.metadata;self.expect(':')
   if name=='nodes':
    self.metadata[name]=self;self.expect('{')
    while self.peek()!='}':
     key=self.read();self.expect(':');self.peek();start=self.base+self.at;n=self.read();end=self.base+self.at
     assert type(key) is str and all(k in '01' for k in key) and key not in self.offsets and n['kind'] in ('split','empty','endpoint_mixture')
     self.offsets[key]=(start,end)
     if n['kind']=='split':self.splits[key]=n
     if self.peek()!='}':self.expect(',');assert self.peek()!='}'
    self.expect('}')
   else:self.metadata[name]=self.read()
   if self.peek()!='}':self.expect(',');assert self.peek()!='}'
  self.expect('}');assert not self.peek();self.buffer='';self.decoder=None
 def fill(self):
  self.base+=self.at;self.buffer=self.buffer[self.at:];self.at=0
  b=self.handle.read(1<<16)
  if b:self.buffer+=b.decode('ascii');return True
  self.eof=True;return False
 def peek(self):
  while True:
   while self.at<len(self.buffer) and self.buffer[self.at].isspace():self.at+=1
   if self.at<len(self.buffer):return self.buffer[self.at]
   if self.eof or not self.fill():return ''
 def expect(self,s):
  if self.peek()!=s:raise ValueError(f'expected {s!r} at {self.base+self.at}')
  self.at+=1
 def read(self):
  self.peek()
  while True:
   try:value,end=self.decoder.raw_decode(self.buffer,self.at)
   except json.JSONDecodeError:
    if self.eof or not self.fill():raise
    continue
   if end==len(self.buffer) and not self.eof:
    self.fill();continue
   self.at=end;return value
 def __len__(self):return len(self.offsets)
 def __iter__(self):return iter(self.offsets)
 def __getitem__(self,k):
  if k in self.splits:return self.splits[k]
  a,b=self.offsets[k];return json.loads(self.data[a:b])
 def close(self):self.data.close();self.handle.close()

class CanonicalSink:
 def __init__(self,path,compressed):
  import lzma
  self.stream=lzma.open(path,'wb',preset=2) if compressed else path.open('wb')
  self.sha=hashlib.sha256();self.size=0
 def __enter__(self):return self
 def write(self,text):
  data=text.encode();self.stream.write(data);self.sha.update(data);self.size+=len(data)
 def __exit__(self,*args):self.stream.close()

def compile_packet(file,target,receipt=None,compress_canonical=False,mapped_input=False):
 if sys.flags.optimize:raise RuntimeError('exact certificate replay requires Python assertions enabled')
 indexed=IndexedNodes(file) if mapped_input else None
 d=indexed.metadata if indexed is not None else json.loads(file.read_bytes());cs=d['cell'];assert d['pending']==[];raw=d['nodes'];base=tuple(map(tuple,getbase(cs)));assert d['base']==list(map(list,base));ns=f'W113Vega13.C{cs:02}';label=f'H1Cell{cs:02}';target.mkdir(parents=True,exist_ok=True)
 if receipt:
  auth=json.loads(receipt.read_bytes());assert auth['cell']==cs and auth['whole_cell']
  open_count=auth['open_leaves'] if 'open_leaves' in auth else auth['unresolved_paths']
  expected=auth['packet_sha256'] if 'packet_sha256' in auth else auth['sha256']
  assert open_count==0 and expected==digest(file),'receipt does not verify this exact complete packet'
 else:auth=None
 total={}
 def size(p):
  split=p in indexed.splits if indexed is not None else raw[p]['kind']=='split';total[p]=1+(size(p+'1')+size(p+'0') if split else 0);return total[p]
 assert size('')==len(raw) and set(total)==set(raw)
 split_nodes=indexed.splits.values() if indexed is not None else (n for n in raw.values() if n['kind']=='split')
 largest=max(sum(map(abs,r)) for r in base+tuple(form(n) for n in split_nodes))
 cf=target/(f'{label}-canonical.json'+('.xz' if compress_canonical else ''));lf=target/f'{label}.lean';registry={};stats=Counter();struct=target/'contexts.tmp';leaves=target/'leaves.tmp';joins=target/'joins.tmp';nodes=0
 with CanonicalSink(cf,compress_canonical) as canonical,struct.open('w') as ctx,leaves.open('w') as leavesout,joins.open('w') as proofs:
  head={'schema':'vega13-affine-cover-strong-v2','outer_cell':cs,'root':0,'base_forms':coefs(base[:38]),'cell_forms':coefs(base[38:])};canonical.write(json.dumps(head,separators=(',',':'))[:-1]+',"nodes":[')
  ctx.write(f'namespace {ns}\nopen QuadraticCertificate FlatCases\ndef t0 := roots {cs} true\n');proofs.write(f'namespace {ns}\nopen FlatCases\n')
  def canonical_node(e):
   nonlocal nodes
   assert e['id']==nodes;canonical.write((',' if nodes else '')+json.dumps(e,separators=(',',':')));nodes+=1
  def walk(p,i,rows,mapping):
   n=raw[p];k=n['kind'];stats[k]+=1
   if k=='split':
    r=form(n);assert len(r)==13 and all(type(t) is int for t in r) and any(r);a=i+1;b=a+total[p+'1'];canonical_node({'id':i,'kind':'split','coefficients':r,'nonnegative':a,'negative':b});ctx.write(f'def l{i} : Linear 13 := {vec(r)}\ndef t{a} := AffineClosure.positive t{i} l{i}\ndef t{b} := AffineClosure.negative t{i} l{i}\n');
    for suffix,j,v in [('1',a,r),('0',b,tuple(-h for h in r))]:
     if v in rows[38:]:nrows=rows;ix=rows.index(v,38)
     else:ix=len(rows);nrows=rows+(v,)
     walk(p+suffix,j,nrows,mapping+(ix,))
    how=f'AffineWireTree.combine t{i} l{i} goal solve{a} solve{b}'
   else:
    if k=='empty':
     e={'id':i,'kind':'linear_contradiction','contradiction':'negative_total','terms':checked_projection(n['dual'],mapping,rows,[-1]*N)};num={}
    else:
     assert k=='endpoint_mixture';c=aff(n,rows,mapping);e={'id':i,'kind':'affine_selector','certificate':c};P=c['policies'];T=c['nonnegative_terms'];ks=Counter(z['kind'] for z in T);stats.update(ks);stats['policies']+=len(P)
     scale=lcm(*(4//gcd(4,z['numerator']) for z in P));lim=sum((scale*z['numerator']//4)*(4+25*sum(sum(map(abs,row)) for row in z['coefficients'])**2) for z in P)
     for z in T:
      if z['kind']=='density':raise RuntimeError(f'density handler required at path {p}')
      lim+=scale*z['numerator']*(largest if z['kind']=='linear_product' else sum(map(abs,z['linear_coefficients'])))**2
     num={i:{'minimal_scale':scale,'minimal_guard_bits':(2*lim+1).bit_length()}};stats['quadratic_identities']+=91
    canonical_node(e);frag=emit_cell({'outer_cell':cs,'root':i,'nodes':[e]},num)[0];begin=f'namespace {ns}.N{i}\n';end=f'end {ns}.N{i}\n';z=frag.index(begin);w=frag.index(end,z)+len(end);leavesout.write(frag[z:w]+'\n');how=f'N{i}.conclusion'
    if stats['endpoint_mixture'] and stats['endpoint_mixture']%250==0:print('lowered',cs,stats['endpoint_mixture'],stats['policies'],flush=True)
   proofs.write(f'theorem solve{i} : AffineWireTree.Solves t{i} goal := {how}\n')
  walk('',0,base,tuple(range(len(base))));canonical.write(']}\n');ctx.write(f'end {ns}\n\n');proofs.write(f'theorem solved : ChildRouter.SolvesCell {cs} := CanonicalCaseTable.transfer {cs} true solve0\nend {ns}\n\n#print axioms {ns}.solved\n');assert nodes==len(raw)
 with lf.open('wb') as ff:
  ff.write(b'import H1Bridge\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n')
  for tmp in [struct,leaves,joins]:
   with tmp.open('rb') as part:shutil.copyfileobj(part,ff)
   tmp.unlink()
 report={'cell':cs,'input_sha256':digest(file),'source_commit_receipt':str(receipt) if receipt else None,'whole_cell':True,'open_leaves':0,'reachable_nodes':nodes,'exact':dict(stats),'canonical_sha256':canonical.sha.hexdigest(),'lean_sha256':digest(lf),'canonical_bytes':canonical.size,'lean_bytes':lf.stat().st_size}
 if compress_canonical:report['canonical_xz']={'bytes':cf.stat().st_size,'sha256':digest(cf)}
 if auth:
  closed=auth['closed_leaves'] if 'closed_leaves' in auth else auth['verified_endpoint_leaves']+auth['verified_empty_leaves']
  policies=auth['exact_endpoint_policies'] if 'exact_endpoint_policies' in auth else auth['policies']
  assert closed==stats['endpoint_mixture']+stats['empty'] and policies==stats['policies']
  report['provenance']={'receipt_sha256':digest(receipt),'branch_head':auth.get('branch_head')}
 if indexed is not None:indexed.close()
 (target/f'{label}-compilation-receipt.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report),flush=True);return report
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('packet',type=Path);ap.add_argument('output',type=Path);ap.add_argument('--receipt',type=Path);ap.add_argument('--compress-canonical',action='store_true',help='write an XZ archive of canonical JSON while hashing its original bytes');ap.add_argument('--mapped-input',action='store_true',help='index source JSON offsets and decode each leaf on demand');a=ap.parse_args();compile_packet(a.packet,a.output,a.receipt,a.compress_canonical,a.mapped_input)
