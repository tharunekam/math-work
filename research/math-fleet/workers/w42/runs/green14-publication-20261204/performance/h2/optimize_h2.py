"""Create a separate H2 alternative from exact launch bytes and verified search profiles."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import hashlib
import json
import re

here=Path(__file__).resolve().parent
source=next((here.parent/'green14_h2_direct/proofs').glob('*.lean'))
old=source.read_text()
sha=lambda x:hashlib.sha256(x).hexdigest()
assert sha(source.read_bytes())=='384fb48cb19932700fbc94b0a0820e20256df47235a2209847d87dc771441100'
weights=Counter()
report={'source_sha256':sha(source.read_bytes()),'heaps':{}}
heap_ranges={}
def hints(match):
    heap=int(match[1]); original=match[2]
    pattern=r'if (\d+) ≤ i ∧ i < (\d+) then \((0x[0-9a-f]+) >>> \(8\*\(i-(\d+)\)\)\) % 256 else'
    table=[(int(a),int(b),bits) for a,b,bits,start in re.findall(pattern,original) if a==start]
    assert len(table)==original.count(' ≤ i ∧ i < ') and 'if 131072 ≤ i then 0 else' in original
    assert table==sorted(table) and table[-1][1]<=131072
    profile=json.loads((here/f'profile-{heap}.json').read_text())
    weights.update({int(k):v for k,v in profile['row_counts'].items()})
    frequency={int(i):n for i,n in profile['hint_keys'].items()}
    segments=[]; end=0
    for a,b,bits in table:
        assert end<=a
        if end<a:segments.append((end,a,None))
        segments.append((a,b,bits));end=b
    segments.append((end,None,None))
    W=[0]*len(segments)
    def index(i):
        return next(j for j,(a,b,_) in enumerate(segments) if i>=a and (b is None or i<b))
    for i,n in frequency.items():W[index(i)]+=n
    # Minimize observed key-comparison cost subject to a hard height bound.
    @lru_cache(None)
    def tree(lo,hi,levels):
        if hi-lo==1:return 0,0,lo
        if hi-lo>2**levels:return float('inf'),100,None
        options=[]
        for mid in range(lo+1,hi):
            x,xh,l=tree(lo,mid,levels-1);y,yh,r=tree(mid,hi,levels-1)
            options.append((sum(W[lo:hi])+x+y,1+max(xh,yh),mid,l,r))
        cost,height,m,l,r=min(options,key=lambda z:(z[0],z[1],abs(z[2]-(lo+hi)/2)))
        return cost,height,(m,l,r)
    cost,height,t=tree(0,len(segments),8)
    def code(node,indent):
        prefix=' '*indent
        if isinstance(node,int):
            a,b,bits=segments[node]
            if bits is None:return prefix+'0'
            return prefix+'('+bits+' >>> (8*(i-'+str(a)+'))) % 256'
        mid,l,r=node
        return (prefix+'bif Nat.ble '+str(segments[mid][0])+' i then\n'+code(r,indent+2)+'\n'+prefix+'else\n'+code(l,indent+2))
    # Parse the generated Lean thresholds, branches and numeric payloads before evaluation.
    emitted=code(t,2)
    tokens=[line.strip() for line in emitted.splitlines()]
    def parse(it):
        line=next(it)
        if line=='0':return ('zero',)
        m=re.fullmatch(r'bif Nat.ble (\d+) i then',line)
        if m:
            high=parse(it);assert next(it)=='else';low=parse(it)
            return ('if',int(m[1]),high,low)
        m=re.fullmatch(r'\((0x[0-9a-f]+) >>> \(8\*\(i-(\d+)\)\)\) % 256',line)
        assert m;return ('lut',int(m[2]),int(m[1],16))
    it=iter(tokens); emitted_tree=parse(it); assert next(it,None) is None
    baseline=[0]*131072
    for a,b,hexbytes in table:
        n=int(hexbytes,16)
        for i in range(a,b):baseline[i]=(n>>(8*(i-a)))&255
    old_cost=new_cost=0;depth_hist=Counter()
    for i in range(131073):
        node=emitted_tree; count=0
        while node[0]=='if':
            node=node[2] if i>=node[1] else node[3];count+=1
        value=0 if node[0]=='zero' else (node[2]>>(8*(i-node[1])))&255
        assert value==(baseline[i] if i<131072 else 0)
    for i,n in frequency.items():
        steps=1
        if i<131072:
            for a,b,_ in table:
                steps+=1
                if a<=i:
                    steps+=1
                    if i<b:break
        node=emitted_tree; new_steps=0
        while node[0]=='if':node=node[2] if i>=node[1] else node[3];new_steps+=1
        depth_hist[new_steps]+=n
        old_cost+=steps*n;new_cost+=new_steps*n
    assert new_cost==cost
    report['heaps'][heap]={'intervals':len(table),'max_emitted_comparisons':height,'hint_calls':sum(W),
        'in_range_calls':sum(n for i,n in frequency.items() if i<131072),'old_integer_comparisons':old_cost,
        'new_integer_comparisons':new_cost,'observed_new_comparison_counts':dict(depth_hist),'exhaustive_finite_keys_checked':131072,
        'tail':'All emitted thresholds and the final nonzero payload end at or below 131072. Both implementations return zero for every larger natural.'}
    heap_ranges[heap]=(table,t)
    return 'namespace Heap'+str(heap)+'\n\nprivate def splitHint (i : Nat) : Nat :=\n'+emitted+'\n\nprivate def fallback'
new,n=re.subn(r'namespace Heap(\d+)\n\nprivate def splitHint \(i : Nat\) : Nat :=\n(.*?)\n\nprivate def fallback',hints,old,flags=re.S)
assert n==4
start=new.index('private def selectRows ');end=new.index('\nnamespace Heap',start)
old_rows=new[start:end]
assert all(f'let at{i} :=' in old_rows for i in range(15))
selector="""private def selectRows (s : State) : Nat :=
  let counts := s.candidates * kernel
  let b0 := counts
  let b1 := counts >>> 1
  let b2 := counts >>> 2
  let b3 := counts >>> 3
  let live := rails ^^^ (rails &&& s.marked)
  let clear := fun (rows bits : Nat) => rows ^^^ (rows &&& bits)
  let preferZero := fun (rows bits : Nat) =>
    let z := clear rows bits
    bif Nat.beq z 0 then rows else z
  let highPair := b3 ||| b2
  let firstPair := clear live (highPair ||| b1)
  bif Nat.beq firstPair 0 then
    let firstFour := clear live highPair
    bif Nat.beq firstFour 0 then
      let firstEight := clear live b3
      bif Nat.beq firstEight 0 then
        preferZero (preferZero (preferZero live b2) b1) b0
      else
        preferZero (preferZero firstEight b1) b0
    else
      preferZero firstFour b0
  else
    preferZero firstPair b0
"""
new=new[:start]+selector+new[end:]
# Independent exhaustive all support patterns. Each bit index represents one row of that
# population. Copying a representative row multiplies identical inputs/outputs componentwise.
bs=[sum(1<<n for n in range(16) if n & (1<<k)) for k in range(4)]
b0,b1,b2,b3=bs
old_terms=[line.split('good ',1)[1] for line in old_rows.splitlines() if ':= good ' in line]
bad_masks=[eval(term.replace('|||','|').replace('&&&','&'),{'__builtins__': {}},dict(b0=b0,b1=b1,b2=b2,b3=b3)) for term in old_terms]
for present in range(65536):
    old_select=next((present & ~mask for mask in bad_masks if present & ~mask),present)
    clear=lambda rows,plane: rows ^ (rows&plane)
    prefer=lambda rows,plane:clear(rows,plane) or rows
    hi=b3|b2;first=clear(present,hi|b1)
    if first:selected=prefer(first,b0)
    else:
        f=clear(present,hi)
        if f:selected=prefer(f,b0)
        else:
            e=clear(present,b3)
            selected=prefer(prefer(e,b1),b0) if e else prefer(prefer(prefer(present,b2),b1),b0)
    assert selected==old_select==(present&-present)
assert all(weights[n]==0 for n in range(8,16))
# Count concrete arithmetic/bitwise/comparison expressions forced along the paths,
# assuming each local let is shared and no automatic cross-expression simplification.
# The cost includes shifts, OR/AND/XOR plus comparisons, excluding the common product and live mask.
old_ops=[];new_ops=[]
terms=[line.split('good ',1)[1] for line in old_rows.splitlines() if ':= good ' in line]
for minimum in range(16):
    trials=terms[:min(minimum+1,15)]
    shifts=len({'b'+str(k) for t in trials for k in [1,2,3] if 'b'+str(k) in t})
    old_ops.append(shifts + sum(t.count('|||')+t.count('&&&')+3 for t in trials))
    # Three shifts, one highPair OR, one firstPair OR, clear (2) and Nat.beq (1).
    calls=3+1+1+3
    if minimum<2:calls+=3
    else:
        calls+=3
        if minimum<4:calls+=3
        else:
            calls+=3
            if minimum<8:calls+=6
            else:calls+=9
    new_ops.append(calls)
report.update({'total_profiled_states':sum(weights.values()),'row_population_histogram':dict(sorted(weights.items())),
               'row_equivalence':'All 65536 possible live supports of nibble counts 0..15, including empty and all ties; selects precisely all live rows in the minimum class.',
               'row_ops_model':{'original_by_min_count':old_ops,'alternative_by_min_count':new_ops,
                    'original_weighted':sum(v*old_ops[k] for k,v in weights.items()),'alternative_weighted':sum(v*new_ops[k] for k,v in weights.items()),
                    'units':'Nat bit shifts, OR/AND/XOR and tests. Local lets shared; excludes identical initial multiplication and live mask. Static operation count, not wall time.'}})
out=here/'alternative'/source.name;out.parent.mkdir(exist_ok=True)
out.write_text(new)
b=out.read_bytes()
report.update(bytes=len(b),candidate_sha256=sha(b),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
assert len(b)<=524288
(here/'equivalence.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'bytes':len(b),'sha256':sha(b),'git_blob':report['git_blob'],'row_ops':report['row_ops_model'],
                  'hint_ops':[sum(v[k] for v in report['heaps'].values()) for k in ['old_integer_comparisons','new_integer_comparisons']]},indent=2))
