"""Specialize the W386 pooled flat RUP checker to canonical H1's own source and hints."""
from pathlib import Path
import json,hashlib,sys
Q=Path(__file__).resolve().parent;N=Q.parent/'native';O=Q/'whole';O.mkdir(exist_ok=True)
sys.path.insert(0,str(N))
import ordered_groups as g
import render_flat,compact_checks
from reason_codec import trace,compress,code_stream
MODE='H1-f16'
def main():
    rows,n,ng,hs=trace(MODE)
    ho=g.orders(MODE,hs)
    result={}
    for width in [32,64,16,8]:
        plan=[[v//width for v in h] for h in ho]
        visits,worst=g.replay(rows,n,plan,width)
        streams,first,rules,depth=compress(plan)
        out=[]
        for low in (5,6,7):
            st,_=code_stream(streams,first,rules,depth,low,7)
            s='import Init\nnamespace W386Pools\n'+st+'end W386Pools\n';out.append((len(s.encode()),s))
        size,s=min(out,key=lambda t:t[0])
        key=f'{MODE}-groups{width}.lean'; (O/key).write_text(s)
        result[width]=dict(sha256=hashlib.sha256(s.encode()).hexdigest(),bytes=size,total_visits=visits,max_visits=worst,base=n,geom=ng,end=len(rows))
        (O/(MODE+'-ordered-groups.json')).write_text(json.dumps(result,indent=2)+'\n')
        render_flat.HERE=O;render_flat.trace=lambda _: (rows,n,ng,hs)
        render_flat.generate(MODE,width)
        sub=O/(MODE+'-flat'+str(width));(sub/'FlatCompact.lean').write_text(compact_checks.compact(sub))
        print(width,size,visits,worst,flush=True)
if __name__=='__main__':main()
