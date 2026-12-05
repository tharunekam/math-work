"""Direct W245 pure-color H2: exact in-memory measurement of witness encodings."""
import sys, gzip, json, hashlib, math
from pathlib import Path
from collections import Counter
here=Path(__file__).resolve().parent; root=here.parent
sys.path[:0]=[str(root/'render'),str(root/'render/support'),str(root/'render1040/w140/alternatives/rule-pool-8/reproduce')]
import generate_proof as gen
import build,encoding
from finite_case import generate
from case_spec import CaseSpec
from render_h2 import select_core,serial_rows
import contextlib, io
class Mem:
    def __init__(self):self.m={}
    def __truediv__(self,k):return Slot(self.m,k)
class Slot:
    def __init__(self,m,k):self.m=m;self.k=k
    @contextlib.contextmanager
    def open(self,mode):
        stream=io.StringIO()
        yield stream
        self.m[self.k]=stream.getvalue()
    def read_text(self):return self.m[self.k]
from math import ceil
def make():
    trace=here/'w116-direct-best.lrat.gz';case=CaseSpec.load(root/'render/H2.json');mem=Mem()
    stats=select_core(trace,case,mem,generate)
    template=gen.read_template(root/'render/support/sibling.lean')
    originals=[json.loads(s) for s in mem.m['original_core.jsonl'].splitlines()]
    labels=[gen.canonical_orig(r,[a.key for a in case.anchors]) for r in originals]
    ids={r['id']:j for j,r in enumerate(originals)}
    hs=[];ls=[]
    for raw in mem.m['trim.lrat'].splitlines():
        a=list(map(int,raw.split()));k=a.index(0);ls.append([2*(abs(x)-1)+int(x>0) for x in a[1:k]])
        hs.append([ids[h] for h in a[k+1:-1]]);ids[a[0]]=len(ids)
    return case,template,mem,labels,ls,hs,originals
def ef(vals):
    maximum=vals[-1];width=max(0,(maximum//len(vals)).bit_length()-1)
    low=sum((v%2**width)<<(i*width) for i,v in enumerate(vals))
    hi=sum(1<<((v>>width)+j) for j,v in enumerate(vals))
    word=hi<<(width*len(vals))|low
    return ((word<<10)+len(vals))<<4|width
def readEF(word):
    width=word%16;count=(word>>4)%1024;word>>=14
    low=word%(1<<(count*width));hi=word>>(count*width);q=0;ret=[]
    while hi:
        if hi%2:ret.append((q<<width)+(low%2**width));low>>=width
        else:q+=1
        hi>>=1
    return ret
def coverage(text,case,template,mem):
    old=gen.ttree; gen.ttree=lambda n,v : (f'--@@{n}@@--',0)
    try:s=gen.make_data(mem,case)
    finally:gen.ttree=old
    s=serial_rows(s)
    remove=sum(len(f'--@@{n}@@--') for n in ['originalTable','learnedTable','hintTable'])
    return len((gen.preamble(template,case)+s+gen.endmatter(template,case)).encode())-remove
if __name__=='__main__':
 c,tp,m,labels,ls,hs,o=make();header=coverage('',c,tp,m)
 lbytes='\n'.join(build.numeric_literals(ls))
 print('core',len(labels),len(ls),sum(map(len,hs)),'header',header,'learned',len(lbytes),'originals',len(gen.ttree('originalTable',labels)[0]),flush=True)
 for group in (4,6,8,10,12,16,24):
  pools=[sorted(set(j for h in hs[i:i+group] for j in h)) for i in range(0,len(hs),group)]
  words=[ef(p) for p in pools]
  assert all(readEF(w)==p for w,p in zip(words,pools))
  buf='\n'.join(encoding.table('antecedents',words,32))
  print(group,'pool',len(buf),'precode_total',header+len(lbytes)+len(gen.ttree('originalTable',labels)[0])+len(buf),flush=True)
