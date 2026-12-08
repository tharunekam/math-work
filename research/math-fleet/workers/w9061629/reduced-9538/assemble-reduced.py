"""Re-encode the certified reduced-case search with the original canonical Huffman interpreter."""
import collections,gzip,hashlib,heapq,json,struct
from pathlib import Path
d=Path(__file__).resolve().parent; r=d.parent
f=next((r/'e107-followon/proofs').glob('*.lean'));src=f.read_text()
assert hashlib.sha256(f.read_bytes()).hexdigest()=='6db022f48550741c16b145526c2b0fbfd37cc6edebc65a6498e50d41c7457f84'
receipt=json.loads((d/'reduced-all.json').read_text()); raw=gzip.decompress((d/'reduced-all.i16le.gz').read_bytes())
assert hashlib.sha256(raw).hexdigest()==receipt['source_sha256']
vals=[2*abs(x)+(x<0)for x, in struct.iter_unpack('<h',raw)]
freq=collections.Counter(vals);heap=[(v,x,[x])for x,v in freq.items()];heapq.heapify(heap);length={x:0 for x in freq}
while len(heap)>1:
 w1,min1,x=heapq.heappop(heap);w2,min2,y=heapq.heappop(heap)
 for z in x+y:length[z]+=1
 heapq.heappush(heap,(w1+w2,min(min1,min2),x+y))
M=max(length.values());syms=sorted(freq,key=lambda x:(length[x],x)); lo=[0]*(M+1);hi=lo[:];off=lo[:]
for i in range(1,M+1):
 lo[i]=2*hi[i-1];hi[i]=lo[i]+sum(length[x]==i for x in syms)
 off[i]=off[i-1]+(hi[i-1]-lo[i-1])
codes={s:lo[length[s]]+idx-off[length[s]]for idx,s in enumerate(syms)}
lens=[x['decisions']for x in receipt['results']]
assert len(lens)==990 and sum(lens)==len(vals)
words=[];k=0;bits=0
for count in lens:
 ls=vals[k:k+count];k+=count;n=1
 for x in reversed(ls):
  code=codes[x]
  for j in range(length[x]):n=2*n+((code>>j)&1)
 words.append(n); check=n
 for x in ls:
  prefix=0
  for i in range(1,M+1):
   prefix=2*prefix+(check&1);check>>=1
   if lo[i]<=prefix<hi[i]:break
  assert syms[off[i]+prefix-lo[i]]==x
 assert check==1;bits+=n.bit_length()-1
def array(name,xs):return 'private def '+name+' : Array Nat := #['+','.join(map(str,xs))+']\n'
data=''.join(array(name,vs) for name,vs in [('first',lo),('after',hi),('offset',off),('symbols',syms),('lengths',lens)])
data+='private def words : Array Nat := #[\n'+',\n'.join(map(hex,words)) +']\n\n'
a=src.index('private def first : Array Nat');b=src.index('private def symbol : Nat',a)
src=src[:a]+data+src[b:];src=src.replace('let pair := symbol 17 1 0 x',f'let pair := symbol {M} 1 0 x')
ref=json.loads((d/'refined-core-verification.json').read_text())[-1]['output']
mask=int.from_bytes(bytes.fromhex(ref['selection_little_endian_hex']),'little')
assert mask.bit_count()==9538
defs=(d/'E107CaseSelection.lean').read_text().removeprefix('import Init\n')
defs='\n'.join(line for line in defs.splitlines()if not line.startswith('#print axioms'))+'\n'
marker='namespace OMA.E107CompactProof\n'
src=src.replace(marker,defs+'\n'+marker,1)
a=src.index('private def complete (')
src=src[:a]+f'private def selectedMask : Nat := {hex(mask)}\nprivate def selectedBase := E107VerifiedSelection.select selectedMask base\nprivate def selectedRaw := E107VerifiedSelection.select selectedMask raw\n\n'+src[a:]
src=src.replace('caseResult base raw (unitsAt i.val)','caseResult selectedBase selectedRaw (unitsAt i.val)').replace('(v := valuation h) base raw (unitsAt i.val)','(v := valuation h) selectedBase selectedRaw (unitsAt i.val)').replace('change Valid (valuation h) (caseDB base (unitsAt (choicesFor b)))','change Valid (valuation h) (caseDB selectedBase (unitsAt (choicesFor b)))').replace('  exact table_units h L\n\nset_option','  exact E107VerifiedSelection.all_selected_append (table_units h L) selectedMask\n\nset_option')
out=d/'reduced-candidate/proofs'/f.name;out.parent.mkdir(parents=True,exist_ok=True);out.write_text(src)
meta=dict(source_sha256=hashlib.sha256(out.read_bytes()).hexdigest(),bytes=out.stat().st_size,registered_parent=src.splitlines()[0],core_clauses=9538,unreduced_clauses=26849,decision_count=len(vals),huffman_bits=bits,max_code_length=M,cases=len(lens),traces_sha256=receipt['source_sha256'],stock_native='pending')
(d/'reduced-candidate/manifest.json').write_text(json.dumps(meta,indent=2)+'\n');print(meta)
