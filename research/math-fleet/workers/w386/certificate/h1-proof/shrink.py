"""Delete whole group visits that do not contribute to a replayed contradiction."""
from pathlib import Path
import sys,json,hashlib
Q=Path(__file__).resolve().parent;N=Q.parent/'native'
sys.path.insert(0,str(N))
from reason_codec import trace,compress,code_stream
from ordered_groups import orders,replay
from array_tables import convert
from render import table

def witness(rows,db,i,plan,width):
    f=db[i];why={};init=f
    for z,group in enumerate(plan):
        for c in range(group*width,min(i,(group+1)*width)):
            free=db[c]&~f
            if not free:
                need=1<<z
                for lit in rows[c]:need|=why.get(lit,0)
                return [v for k,v in enumerate(plan) if (need>>k)&1]
            if free&(free-1)==0:
                u=free.bit_length()-1;other=u^1
                if (f>>other)&1:continue
                need=1<<z
                for lit in rows[c]:
                    if lit!=u:need|=why.get(lit,0)
                why[other]=need;f|=1<<other
    raise ValueError(('plan did not refute the row',i))

def go(mode,width,full=None):
    rows,n,ng,hs=full or trace(mode);ho=orders(mode,hs);seen={};db=[sum(1<<l for l in set(row)) for row in rows]
    plans=[]
    for k,hs in enumerate(ho):
        original=[j//width for j in hs];plan=original
        for _ in range(3):
            p=witness(rows,db,n+k,plan,width)
            if p==plan:break
            plan=p
        plans.append(plan)
    total,peak=replay(rows,n,plans,width)
    stream,first,rules,depth=compress(plans);code=None
    for low in (5,6,7):
        src,stat=code_stream(stream,first,rules,depth,low,7)
        st=convert('import Init\nnamespace W386Pools\n'+src+'end W386Pools\n')
        if code is None or len(st.encode())<len(code.encode()):code=st
    out=Q/'whole'/(mode+'-pruned'+str(width));out.mkdir(exist_ok=True,parents=True)
    (out/'FlatHints.lean').write_text(code)
    rec=dict(mode=mode,width=width,base=n,source_geometric=ng,full_original_hints=sum(map(len,ho)),kept_groups=sum(map(len,plans)),bytes=len(code.encode()),maxvisits=peak,totalvisits=total,sha256=hashlib.sha256(code.encode()).hexdigest())
    (out/'pruned-checked.json').write_text(json.dumps(rec,indent=2)+'\n');print(rec,flush=True)
    return rec
if __name__=='__main__':
    mode=sys.argv[1];full=trace(mode)
    for w in map(int,sys.argv[2:]):go(mode,w,full)
